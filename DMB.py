"""
Haldiram's Digital Signage CMS  -  Enterprise Edition
=====================================================
Features
  * Role based access: Super Admin (all stores) and Store Managers (own store only)
  * Store-wise username / password provisioning (auto-generated password option)
  * User management: create, reset password, delete, change own password
  * Offline mode on TV players: playlist + media are saved inside the TV browser
    (IndexedDB / localStorage). If internet or LAN drops, the slideshow keeps running.
  * Flash message (ticker) colour settings: background, text colour, speed, size, presets,
    live preview. Text-announcement slides also have colour settings.
  * Screen heartbeat monitoring (Live / Offline status for every TV)
  * Activity log, CSRF protection, login lock-out, persistent secret key,
    remote media URLs are downloaded to the server so they also work offline.

Run:  python haldiram_signage_cms.py          (then open http://127.0.0.1:5000)
"""
import os
import re
import sys
import time
import socket
import sqlite3
import secrets
import ipaddress
import threading
import subprocess
import webbrowser
import unicodedata
import urllib.error
import urllib.request
from datetime import datetime, timedelta
from functools import wraps
from urllib.parse import urlparse

# ---------------------------------------------------------------- dependencies
for package in ["flask", "werkzeug"]:
    try:
        __import__(package)
    except ImportError:
        print(f"[*] Installing dependency '{package}'...")
        subprocess.check_call([sys.executable, "-m", "pip", "install", package, "--quiet"])

from flask import (Flask, request, jsonify, render_template, redirect, url_for,
                   session, send_from_directory, flash, abort)
from jinja2 import DictLoader
from markupsafe import Markup
from werkzeug.security import generate_password_hash, check_password_hash

# ---------------------------------------------------------------- configuration
DEFAULT_ADMIN_USERNAME = os.environ.get("SIGNAGE_ADMIN_USER", "superadmin")
DEFAULT_ADMIN_PASSWORD = os.environ.get("SIGNAGE_ADMIN_PASSWORD", "admin@2026")
PORT = int(os.environ.get("SIGNAGE_PORT", "5000"))

if getattr(sys, "frozen", False):
    BASE_DIR = os.path.dirname(sys.executable)
else:
    BASE_DIR = os.path.abspath(os.path.dirname(__file__))

DB_PATH = os.path.join(BASE_DIR, "signage_enterprise.db")
UPLOAD_DIR = os.path.join(BASE_DIR, "uploads")
os.makedirs(UPLOAD_DIR, exist_ok=True)

IMAGE_EXT = {"png", "jpg", "jpeg", "gif", "webp"}
VIDEO_EXT = {"mp4", "webm", "mov", "mkv", "avi", "m4v"}
ALLOWED_EXTENSIONS = IMAGE_EXT | VIDEO_EXT
EXT_BY_MIME = {
    "image/jpeg": "jpg", "image/png": "png", "image/gif": "gif", "image/webp": "webp",
    "video/mp4": "mp4", "video/webm": "webm", "video/quicktime": "mov", "video/x-matroska": "mkv",
}
MAX_REMOTE_BYTES = 300 * 1024 * 1024
HEARTBEAT_LIVE_SECONDS = 45

DEFAULT_TICKER_BG = "#dc2626"
DEFAULT_TICKER_FG = "#ffffff"
DEFAULT_MSG_BG = "#7f1d1d"
DEFAULT_MSG_TITLE = "#fde047"
DEFAULT_MSG_TEXT = "#ffffff"


def load_secret_key():
    path = os.path.join(BASE_DIR, ".secret_key")
    if os.path.exists(path):
        with open(path, "rb") as fh:
            return fh.read()
    key = os.urandom(32)
    with open(path, "wb") as fh:
        fh.write(key)
    return key


app = Flask(__name__)
app.secret_key = load_secret_key()
app.config.update(
    UPLOAD_FOLDER=UPLOAD_DIR,
    MAX_CONTENT_LENGTH=500 * 1024 * 1024,
    SESSION_COOKIE_HTTPONLY=True,
    SESSION_COOKIE_SAMESITE="Lax",
    PERMANENT_SESSION_LIFETIME=timedelta(hours=12),
)


# ---------------------------------------------------------------- small helpers
def safe_filename(filename):
    filename = unicodedata.normalize("NFKD", filename).encode("ascii", "ignore").decode("ascii")
    filename = re.sub(r"[^\w.-]", "_", filename)
    return filename.strip("._")


def valid_id(value):
    return bool(re.fullmatch(r"[A-Za-z0-9_-]{2,30}", value or ""))


def valid_username(value):
    return bool(re.fullmatch(r"[A-Za-z0-9_.@-]{3,40}", value or ""))


def valid_color(value, default):
    return value if re.fullmatch(r"#[0-9a-fA-F]{6}", value or "") else default


def safe_int(value, default, lo, hi):
    try:
        n = int(value)
    except (TypeError, ValueError):
        return default
    return max(lo, min(hi, n))


def pw_error(pw):
    if len(pw or "") < 8:
        return "Password must be at least 8 characters long."
    return None


# On-screen items of the TV player that can be shown / hidden per screen: (column, label, default)
DISPLAY_OPTIONS = [
    ("opt_topbar", "Top bar (header strip)", 1),
    ("opt_logo", "Haldiram's logo", 1),
    ("opt_name", "Store & screen name", 1),
    ("opt_clock", "Clock", 1),
    ("opt_status", "LIVE / OFFLINE status badge", 0),
    ("opt_cache", "Saved-offline count (e.g. 4/4 saved offline)", 0),
    ("opt_audio", "\"Click anywhere to enable video sound\" prompt", 1),
]


def ext_of(filename):
    return filename.rsplit(".", 1)[1].lower() if "." in filename else ""


def type_from_ext(ext):
    return "video" if ext in VIDEO_EXT else "photo"


def now_str():
    return datetime.now().strftime("%Y-%m-%d %H:%M")


def ago_text(ts):
    if not ts:
        return "Never connected"
    d = max(0, int(time.time() - ts))
    if d < 60:
        return f"{d}s ago"
    if d < 3600:
        return f"{d // 60}m ago"
    if d < 86400:
        return f"{d // 3600}h ago"
    return f"{d // 86400}d ago"


def is_live(ts):
    return bool(ts) and (time.time() - ts) < HEARTBEAT_LIVE_SECONDS


def get_lan_ip():
    try:
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        s.connect(("10.255.255.255", 1))
        ip = s.getsockname()[0]
        s.close()
        return ip
    except Exception:
        try:
            return socket.gethostbyname(socket.gethostname())
        except Exception:
            return "127.0.0.1"


# ---------------------------------------------------------------- database
def get_conn():
    conn = sqlite3.connect(DB_PATH, timeout=15)
    conn.row_factory = sqlite3.Row
    conn.execute("PRAGMA foreign_keys = ON")
    return conn


def query_db(query, args=(), one=False, commit=False):
    conn = get_conn()
    try:
        cur = conn.execute(query, args)
        if commit:
            conn.commit()
            return cur.lastrowid
        rows = cur.fetchall()
        return (rows[0] if rows else None) if one else rows
    finally:
        conn.close()


def add_column(conn, table, col, ddl):
    cols = [r[1] for r in conn.execute(f"PRAGMA table_info({table})")]
    if col not in cols:
        conn.execute(f"ALTER TABLE {table} ADD COLUMN {col} {ddl}")


def init_db():
    conn = get_conn()
    conn.execute("PRAGMA journal_mode = WAL")
    conn.executescript("""
        CREATE TABLE IF NOT EXISTS stores (
            id TEXT PRIMARY KEY,
            name TEXT NOT NULL
        );
        CREATE TABLE IF NOT EXISTS dmbs (
            id TEXT NOT NULL,
            store_id TEXT NOT NULL,
            name TEXT NOT NULL,
            ticker TEXT DEFAULT '',
            PRIMARY KEY (id, store_id),
            FOREIGN KEY (store_id) REFERENCES stores(id) ON DELETE CASCADE
        );
        CREATE TABLE IF NOT EXISTS users (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            username TEXT UNIQUE NOT NULL,
            password_hash TEXT NOT NULL,
            role TEXT NOT NULL CHECK(role IN ('admin', 'manager')),
            assigned_store_id TEXT,
            FOREIGN KEY (assigned_store_id) REFERENCES stores(id) ON DELETE SET NULL
        );
        CREATE TABLE IF NOT EXISTS slides (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            store_id TEXT NOT NULL,
            dmb_id TEXT NOT NULL,
            type TEXT NOT NULL,
            src TEXT,
            title TEXT,
            content TEXT,
            duration INTEGER DEFAULT 10,
            FOREIGN KEY (dmb_id, store_id) REFERENCES dmbs(id, store_id) ON DELETE CASCADE
        );
        CREATE TABLE IF NOT EXISTS activity (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            ts TEXT NOT NULL,
            username TEXT,
            detail TEXT
        );
    """)
    # --- migrations for databases created by the older version
    add_column(conn, "stores", "created_at", "TEXT DEFAULT ''")
    add_column(conn, "dmbs", "ticker_enabled", "INTEGER DEFAULT 1")
    add_column(conn, "dmbs", "ticker_bg", f"TEXT DEFAULT '{DEFAULT_TICKER_BG}'")
    add_column(conn, "dmbs", "ticker_fg", f"TEXT DEFAULT '{DEFAULT_TICKER_FG}'")
    add_column(conn, "dmbs", "ticker_speed", "INTEGER DEFAULT 22")
    add_column(conn, "dmbs", "ticker_size", "INTEGER DEFAULT 24")
    add_column(conn, "dmbs", "last_seen", "REAL")
    for _key, _label, _default in DISPLAY_OPTIONS:
        add_column(conn, "dmbs", _key, f"INTEGER DEFAULT {_default}")
    add_column(conn, "users", "created_at", "TEXT DEFAULT ''")
    add_column(conn, "users", "last_login", "TEXT DEFAULT ''")
    add_column(conn, "slides", "bg_color", f"TEXT DEFAULT '{DEFAULT_MSG_BG}'")
    add_column(conn, "slides", "title_color", f"TEXT DEFAULT '{DEFAULT_MSG_TITLE}'")
    add_column(conn, "slides", "text_color", f"TEXT DEFAULT '{DEFAULT_MSG_TEXT}'")

    if conn.execute("SELECT COUNT(*) FROM stores").fetchone()[0] == 0:
        conn.execute("INSERT INTO stores (id, name, created_at) VALUES ('NAG-AJNI', 'AJNI Store', ?)", (now_str(),))
        conn.execute("INSERT INTO dmbs (id, store_id, name, ticker) VALUES ('DMB01', 'NAG-AJNI', 'Sweet & Savory Board', "
                     "'Welcome to Haldirams Nagpur! Fresh Sweets & Savouries')")
        conn.execute("INSERT INTO dmbs (id, store_id, name, ticker) VALUES ('DMB02', 'NAG-AJNI', 'Beverages & Thali', "
                     "'Try our Special Raj Kachori & Gulab Jamun.')")

    if not conn.execute("SELECT id FROM users WHERE username = ?", (DEFAULT_ADMIN_USERNAME,)).fetchone():
        conn.execute("INSERT INTO users (username, password_hash, role, created_at) VALUES (?, ?, 'admin', ?)",
                     (DEFAULT_ADMIN_USERNAME, generate_password_hash(DEFAULT_ADMIN_PASSWORD), now_str()))
    conn.commit()
    conn.close()


def log_action(detail, username=None):
    query_db("INSERT INTO activity (ts, username, detail) VALUES (?, ?, ?)",
             (now_str(), username or session.get("username", "system"), detail), commit=True)


def remove_media_files(slide_rows):
    for s in slide_rows:
        src = s["src"] or ""
        if src.startswith("/uploads/"):
            path = os.path.join(UPLOAD_DIR, os.path.basename(src))
            try:
                if os.path.isfile(path):
                    os.remove(path)
            except OSError:
                pass


# ---------------------------------------------------------------- auth helpers
def login_required(f):
    @wraps(f)
    def wrapper(*args, **kwargs):
        if "user_id" not in session:
            return redirect(url_for("login"))
        return f(*args, **kwargs)
    return wrapper


def admin_required(f):
    @wraps(f)
    def wrapper(*args, **kwargs):
        if session.get("role") != "admin":
            return "Unauthorized: Super Admin privilege required", 403
        return f(*args, **kwargs)
    return wrapper


def can_access(store_id):
    return session.get("role") == "admin" or session.get("assigned_store_id") == store_id


LOGIN_FAILS = {}
MAX_FAILS, LOCK_SECONDS = 5, 300


def lock_remaining(key):
    rec = LOGIN_FAILS.get(key)
    if rec and rec["until"] > time.time():
        return int(rec["until"] - time.time())
    return 0


def register_fail(key):
    rec = LOGIN_FAILS.setdefault(key, {"n": 0, "until": 0})
    if rec["until"] and rec["until"] <= time.time():
        rec["n"], rec["until"] = 0, 0
    rec["n"] += 1
    if rec["n"] >= MAX_FAILS:
        rec["until"] = time.time() + LOCK_SECONDS
        rec["n"] = 0


# ---------------------------------------------------------------- remote media
class SafeRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        p = urlparse(newurl)
        if p.scheme not in ("http", "https") or not is_public_host(p.hostname or ""):
            raise urllib.error.URLError("blocked redirect")
        return super().redirect_request(req, fp, code, msg, headers, newurl)


def is_public_host(host):
    try:
        infos = socket.getaddrinfo(host, None)
    except OSError:
        return False
    for info in infos:
        ip = ipaddress.ip_address(info[4][0])
        if ip.is_private or ip.is_loopback or ip.is_link_local or ip.is_reserved or ip.is_multicast:
            return False
    return True


def download_remote(url, s_id, d_id):
    """Download a web image/video to the server so it keeps working offline.
    Returns (local_src, media_type) or (None, None)."""
    path = None
    try:
        p = urlparse(url)
        if p.scheme not in ("http", "https") or not p.hostname or not is_public_host(p.hostname):
            return None, None
        opener = urllib.request.build_opener(SafeRedirect())
        req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0 HaldiramSignage"})
        too_big = False
        with opener.open(req, timeout=20) as r:
            ctype = (r.headers.get("Content-Type") or "").split(";")[0].strip().lower()
            ext = EXT_BY_MIME.get(ctype)
            if not ext:
                e = os.path.splitext(p.path)[1].lstrip(".").lower()
                ext = e if e in ALLOWED_EXTENSIONS else None
            if not ext:
                return None, None
            name = f"{s_id}_{d_id}_{os.urandom(3).hex()}_remote.{ext}"
            path = os.path.join(UPLOAD_DIR, name)
            total = 0
            with open(path, "wb") as fh:
                while True:
                    chunk = r.read(256 * 1024)
                    if not chunk:
                        break
                    total += len(chunk)
                    if total > MAX_REMOTE_BYTES:
                        too_big = True
                        break
                    fh.write(chunk)
        if too_big:
            os.remove(path)
            return None, None
        return f"/uploads/{name}", type_from_ext(ext)
    except Exception:
        if path and os.path.exists(path):
            try:
                os.remove(path)
            except OSError:
                pass
        return None, None


# ---------------------------------------------------------------- brand + app hooks
HALDIRAM_LOGO = Markup("""
<svg width="170" height="48" viewBox="0 0 240 68" xmlns="http://www.w3.org/2000/svg" style="display:inline-block; vertical-align:middle;">
    <ellipse cx="120" cy="34" rx="114" ry="30" fill="#dc2626" stroke="#fbbf24" stroke-width="3"/>
    <text x="120" y="42" font-family="'Georgia', serif" font-weight="900" font-size="34" fill="#ffffff" text-anchor="middle" letter-spacing="1.5">Haldiram's</text>
</svg>
""")


@app.context_processor
def inject_globals():
    if request.endpoint == "tv_display":
        # TV page: no session / cookies, so the browser can keep it in its cache for offline restarts
        return dict(logo=HALDIRAM_LOGO)
    if "csrf_token" not in session:
        session["csrf_token"] = secrets.token_hex(16)
    return dict(
        csrf=Markup(f'<input type="hidden" name="csrf_token" value="{session["csrf_token"]}">'),
        logo=HALDIRAM_LOGO,
        me=session,
    )


@app.before_request
def csrf_protect():
    if request.method == "POST":
        token = session.get("csrf_token")
        if not token or token != request.form.get("csrf_token", ""):
            abort(400, "Invalid or missing security token. Please reload the page and try again.")


@app.after_request
def security_headers(resp):
    resp.headers["X-Content-Type-Options"] = "nosniff"
    resp.headers["X-Frame-Options"] = "SAMEORIGIN"
    resp.headers["Referrer-Policy"] = "same-origin"
    return resp


def dmb_payload(dmb, slides):
    return {
        "dmb_id": dmb["id"],
        "player_version": PLAYER_VERSION,
        "ticker": dmb["ticker"] or "",
        "ticker_enabled": 1 if dmb["ticker_enabled"] is None else int(dmb["ticker_enabled"]),
        "ticker_bg": dmb["ticker_bg"] or DEFAULT_TICKER_BG,
        "ticker_fg": dmb["ticker_fg"] or DEFAULT_TICKER_FG,
        "ticker_speed": dmb["ticker_speed"] or 22,
        "ticker_size": dmb["ticker_size"] or 24,
        "display": {k: (d if dmb[k] is None else int(dmb[k])) for k, _l, d in DISPLAY_OPTIONS},
        "slides": [dict(s) for s in slides],
    }


PLAYER_VERSION = "3"   # bump when the TV player code changes; TVs reload themselves once when online

SLIDE_COLUMNS = "id, type, src, title, content, duration, bg_color, title_color, text_color"


# ================================================================ TEMPLATES
BASE_HTML = """
<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="UTF-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{% block title %}{% endblock %} | Haldiram's Signage CMS</title>
<style>
:root{--red:#c8102e;--red-d:#9f0d25;--gold:#f5b800;--ink:#111827;--mut:#6b7280;--line:#e5e7eb;--bg:#f3f4f6;--ok:#059669;--warn:#d97706}
*{box-sizing:border-box}
body{margin:0;font-family:"Segoe UI",system-ui,-apple-system,Roboto,sans-serif;background:var(--bg);color:var(--ink);display:flex;min-height:100vh;font-size:14px}
a{color:var(--red)}
.side{width:250px;background:#111827;color:#e5e7eb;display:flex;flex-direction:column;padding:20px 14px;position:sticky;top:0;height:100vh;flex-shrink:0}
.side .brand{text-align:center;padding-bottom:16px;border-bottom:1px solid #1f2937;margin-bottom:14px}
.side .tag{font-size:11px;letter-spacing:.12em;text-transform:uppercase;color:#9ca3af;margin-top:6px}
.side nav a{display:block;padding:10px 12px;border-radius:8px;color:#cbd5e1;text-decoration:none;margin-bottom:4px;font-weight:500}
.side nav a:hover{background:#1f2937;color:#fff}
.side nav a.on{background:var(--red);color:#fff}
.side .me{margin-top:auto;border-top:1px solid #1f2937;padding-top:14px;font-size:13px}
.side .me a{color:#fca5a5;text-decoration:none;font-weight:600}
.main{flex:1;min-width:0;padding:26px 32px}
.head{display:flex;align-items:baseline;gap:14px;margin-bottom:18px;flex-wrap:wrap}
.head h1{margin:0;font-size:24px}
.sub{color:var(--mut)}
.card{background:#fff;border:1px solid var(--line);border-radius:12px;padding:20px;margin-bottom:20px;box-shadow:0 1px 2px rgba(0,0,0,.04)}
.card h2{margin:0 0 14px;font-size:17px}
.stats{display:grid;grid-template-columns:repeat(auto-fit,minmax(150px,1fr));gap:14px;margin-bottom:20px}
.stat{background:#fff;border:1px solid var(--line);border-radius:12px;padding:16px 18px;border-top:4px solid var(--red)}
.stat b{display:block;font-size:30px}.stat span{color:var(--mut);font-size:12px;text-transform:uppercase;letter-spacing:.06em}
table{width:100%;border-collapse:collapse}
th{text-align:left;font-size:11px;text-transform:uppercase;letter-spacing:.06em;color:var(--mut);padding:8px 10px;border-bottom:1px solid var(--line)}
td{padding:10px;border-bottom:1px solid #f1f5f9;vertical-align:middle}
.pill{display:inline-block;font-size:11px;font-weight:700;padding:3px 9px;border-radius:999px;background:#e5e7eb;color:#374151;text-transform:uppercase}
.pill.live{background:#d1fae5;color:#065f46}.pill.off{background:#fee2e2;color:#991b1b}.pill.red{background:var(--red);color:#fff}
label{display:block;font-size:12px;font-weight:600;color:var(--mut);margin:10px 0 4px}
input,select,textarea{padding:9px 10px;border:1px solid #d1d5db;border-radius:8px;width:100%;font:inherit;background:#fff}
input[type=color]{padding:2px;height:38px;cursor:pointer}
input[type=checkbox]{width:auto}
.btn{background:var(--red);color:#fff;border:0;padding:9px 16px;border-radius:8px;font-weight:600;cursor:pointer;text-decoration:none;display:inline-block;font:inherit;font-weight:600}
.btn:hover{background:var(--red-d)}
.btn.sec{background:#374151}.btn.ghost{background:#fff;color:#111;border:1px solid #d1d5db}
.btn.danger{background:#b91c1c}.btn.ok{background:var(--ok)}
.btn.sm{padding:6px 12px;font-size:12px}
.grid{display:grid;gap:14px}.g2{grid-template-columns:1fr 1fr}.g3{grid-template-columns:repeat(3,1fr)}.g4{grid-template-columns:repeat(4,1fr)}
.row{display:flex;gap:10px;align-items:center;flex-wrap:wrap}
.between{justify-content:space-between}
.banner{padding:12px 16px;border-radius:10px;margin-bottom:16px;font-weight:500;display:flex;justify-content:space-between;gap:12px}
.banner.warn{background:#fef3c7;color:#92400e;border:1px solid #fcd34d}
.banner.success{background:#d1fae5;color:#065f46;border:1px solid #6ee7b7}
.banner.error{background:#fee2e2;color:#991b1b;border:1px solid #fca5a5}
.banner button{background:none;border:0;font-size:18px;cursor:pointer;color:inherit}
.screen{border:1px solid var(--line);border-radius:12px;padding:18px;margin-top:18px;background:#fcfcfd}
.sec-title{font-size:12px;text-transform:uppercase;letter-spacing:.08em;color:var(--mut);font-weight:700;margin:18px 0 6px}
.tick-prev{border-radius:8px;padding:12px 16px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;font-weight:700;margin-top:10px;border-top:2px solid var(--gold)}
.chip{border:2px solid #fff;outline:1px solid #d1d5db;border-radius:999px;width:34px;height:34px;cursor:pointer;font-weight:700;font-size:13px;padding:0}
.slides{display:grid;grid-template-columns:repeat(auto-fill,minmax(250px,1fr));gap:14px;margin-top:12px}
.slide{background:#fff;border:1px solid var(--line);border-radius:10px;padding:12px}
.thumb{height:140px;background:#000;border-radius:6px;display:flex;align-items:center;justify-content:center;overflow:hidden;margin-bottom:8px}
.thumb img,.thumb video{max-width:100%;max-height:100%;object-fit:contain}
details>summary{cursor:pointer;font-weight:600;color:var(--red)}
.mono{font-family:Consolas,monospace;font-size:12px;color:var(--mut);word-break:break-all}
@media(max-width:900px){body{flex-direction:column}.side{width:100%;height:auto;position:static}.g2,.g3,.g4{grid-template-columns:1fr}.main{padding:16px}}
</style>
</head>
<body>
<aside class="side">
  <div class="brand">{{ logo }}<div class="tag">Signage CMS &bull; Enterprise</div></div>
  <nav>
    {% if me['role']=='admin' %}
      <a href="/" class="{{ 'on' if active=='dash' }}">📊 Dashboard</a>
      <a href="/stores" class="{{ 'on' if active=='stores' }}">🏬 Stores</a>
      <a href="/users" class="{{ 'on' if active=='users' }}">👥 Users &amp; Logins</a>
    {% else %}
      <a href="/" class="{{ 'on' if active=='store' }}">📺 My Store Screens</a>
    {% endif %}
    <a href="/account" class="{{ 'on' if active=='account' }}">🔐 My Account</a>
  </nav>
  <div class="me">
    <div><strong>{{ me['username'] }}</strong></div>
    <div style="margin:4px 0 10px"><span class="pill red">{{ 'Super Admin' if me['role']=='admin' else 'Store Manager' }}</span></div>
    <a href="/logout">🚪 Sign out</a>
  </div>
</aside>
<main class="main">
  {% with msgs = get_flashed_messages(with_categories=true) %}
    {% for cat, m in msgs %}
      <div class="banner {{ cat }}"><span>{{ m }}</span><button type="button" onclick="this.parentElement.remove()">&times;</button></div>
    {% endfor %}
  {% endwith %}
  {% block content %}{% endblock %}
</main>
<script>
document.querySelectorAll('.flash-form').forEach(function(f){
  var prev=f.querySelector('.tick-prev');
  function upd(){
    prev.style.background=f.ticker_bg.value; prev.style.color=f.ticker_fg.value;
    prev.style.fontSize=(f.ticker_size.value*0.65)+'px';
    prev.textContent=f.ticker.value||'Your flash message preview';
  }
  f.addEventListener('input',upd);
  f.querySelectorAll('.chip').forEach(function(c){c.addEventListener('click',function(){
    f.ticker_bg.value=c.dataset.bg; f.ticker_fg.value=c.dataset.fg; upd();});});
  upd();
});
</script>
</body>
</html>
"""

LOGIN_HTML = """
<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="UTF-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>Haldiram's CMS - Sign In</title>
<style>
*{box-sizing:border-box;font-family:"Segoe UI",system-ui,-apple-system,Roboto,sans-serif}
body{margin:0;min-height:100vh;display:flex;align-items:center;justify-content:center;background:linear-gradient(135deg,#0b1329,#1f0a10);color:#f8fafc}
.box{background:#1e293b;padding:36px;border-radius:14px;width:390px;border:1px solid #334155;box-shadow:0 20px 50px rgba(0,0,0,.55);text-align:center}
label{font-size:13px;color:#94a3b8;display:block;margin-top:14px;text-align:left}
input{width:100%;padding:11px;margin-top:6px;border-radius:8px;background:#0f172a;border:1px solid #475569;color:#fff}
button{width:100%;padding:12px;background:#dc2626;color:#fff;border:2px solid #fbbf24;border-radius:8px;font-weight:bold;margin-top:22px;cursor:pointer;font-size:15px}
button:hover{background:#b91c1c}
.err{background:#dc2626;color:#fff;padding:9px 12px;border-radius:8px;font-size:13px;margin-bottom:12px}
small{display:block;margin-top:18px;color:#64748b}
</style>
</head>
<body>
<div class="box">
  <div style="margin-bottom:18px">{{ logo }}</div>
  <h3 style="margin:0 0 6px">Digital Signage CMS</h3>
  <div style="color:#94a3b8;font-size:13px;margin-bottom:10px">Sign in with your store or admin login</div>
  {% if error %}<div class="err">{{ error }}</div>{% endif %}
  <form method="POST">
    {{ csrf }}
    <label>Username</label><input type="text" name="username" required autofocus autocomplete="username">
    <label>Password</label><input type="password" name="password" required autocomplete="current-password">
    <button type="submit">Sign In</button>
  </form>
  <small>Authorised Haldiram's personnel only</small>
</div>
</body>
</html>
"""

DASHBOARD_HTML = """
{% extends "base.html" %}
{% block title %}Dashboard{% endblock %}
{% block content %}
<div class="head"><h1>Dashboard</h1><span class="sub">Network overview &bull; {{ now }}</span></div>
{% if default_pw %}
<div class="banner warn"><span>⚠ The default Super Admin password is still in use. Please change it in <a href="/account">My Account</a>.</span></div>
{% endif %}
<div class="stats">
  <div class="stat"><b>{{ stats.stores }}</b><span>Stores</span></div>
  <div class="stat"><b>{{ stats.screens }}</b><span>Screens</span></div>
  <div class="stat"><b style="color:var(--ok)">{{ stats.online }}</b><span>Screens live</span></div>
  <div class="stat"><b>{{ stats.slides }}</b><span>Slides</span></div>
  <div class="stat"><b>{{ stats.managers }}</b><span>Store managers</span></div>
</div>
<div class="card">
  <h2>Screen status</h2>
  <table>
    <tr><th>Store</th><th>Screen</th><th>Status</th><th>Last seen</th><th>Slides</th><th>Flash message</th><th></th></tr>
    {% for s in screens %}
    <tr>
      <td>{{ s.store_name }}</td>
      <td>{{ s.name }} <span class="pill">{{ s.id }}</span></td>
      <td><span class="pill {{ 'live' if s.online else 'off' }}">{{ 'Live' if s.online else 'Offline' }}</span></td>
      <td>{{ s.ago }}</td>
      <td>{{ s.slide_count }}</td>
      <td>{% if s.ticker and s.ticker_enabled %}<span class="pill" style="background:{{ s.ticker_bg }};color:{{ s.ticker_fg }};text-transform:none;max-width:260px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap">{{ s.ticker }}</span>{% else %}<span class="sub">off</span>{% endif %}</td>
      <td><a href="/store/{{ s.store_id }}#dmb-{{ s.id }}">Manage</a></td>
    </tr>
    {% else %}<tr><td colspan="7" class="sub">No screens yet.</td></tr>{% endfor %}
  </table>
  <p class="sub" style="margin-bottom:0">“Offline” means the TV has not contacted the server recently. TVs keep playing saved content while offline.</p>
</div>
<div class="card">
  <h2>Recent activity</h2>
  <table>
    <tr><th>Time</th><th>User</th><th>Action</th></tr>
    {% for a in activity %}<tr><td>{{ a['ts'] }}</td><td>{{ a['username'] }}</td><td>{{ a['detail'] }}</td></tr>
    {% else %}<tr><td colspan="3" class="sub">No activity yet.</td></tr>{% endfor %}
  </table>
</div>
{% endblock %}
"""

STORES_HTML = """
{% extends "base.html" %}
{% block title %}Stores{% endblock %}
{% block content %}
<div class="head"><h1>Stores</h1><span class="sub">Create a store and issue its login in one step</span></div>
<div class="card">
  <h2>➕ Add store with manager login</h2>
  <form action="/admin/create-store" method="POST">
    {{ csrf }}
    <div class="grid g2">
      <div><label>Store ID (letters / numbers / - _)</label><input name="store_id" placeholder="NAG-SADAR" required></div>
      <div><label>Store name</label><input name="store_name" placeholder="Sadar Branch" required></div>
      <div><label>Manager username (optional)</label><input name="username" placeholder="sadar.manager"></div>
      <div><label>Manager password (blank = auto-generate)</label><input type="text" name="password" placeholder="min 8 characters"></div>
    </div>
    <div style="margin-top:14px"><button class="btn">Create store</button></div>
  </form>
</div>
<div class="card">
  <h2>All stores</h2>
  <table>
    <tr><th>ID</th><th>Name</th><th>Screens</th><th>Store logins</th><th></th></tr>
    {% for s in stores %}
    <tr>
      <td><span class="pill">{{ s['id'] }}</span></td>
      <td><strong>{{ s['name'] }}</strong></td>
      <td>{{ s['screens'] }}</td>
      <td>{{ s['manager_names'] or '—' }}</td>
      <td class="row" style="justify-content:flex-end">
        <a class="btn sm ghost" href="/store/{{ s['id'] }}">Open screens</a>
        <form action="/admin/delete-store/{{ s['id'] }}" method="POST" onsubmit="return confirm('Delete store {{ s['name'] }} with all screens, slides, media and manager logins?')">
          {{ csrf }}<button class="btn sm danger">Delete</button>
        </form>
      </td>
    </tr>
    {% endfor %}
  </table>
</div>
{% endblock %}
"""

USERS_HTML = """
{% extends "base.html" %}
{% block title %}Users{% endblock %}
{% block content %}
<div class="head"><h1>Users &amp; Logins</h1><span class="sub">Store-wise credentials</span></div>
<div class="card">
  <h2>👤 Create login</h2>
  <form action="/admin/create-user" method="POST">
    {{ csrf }}
    <div class="grid g4">
      <div><label>Username</label><input name="username" required></div>
      <div><label>Password (blank = auto)</label><input type="text" name="password"></div>
      <div><label>Role</label><select name="role"><option value="manager">Store Manager</option><option value="admin">Super Admin</option></select></div>
      <div><label>Store (required for managers)</label>
        <select name="store_id"><option value="">— none —</option>{% for s in stores %}<option value="{{ s['id'] }}">{{ s['name'] }} ({{ s['id'] }})</option>{% endfor %}</select></div>
    </div>
    <div style="margin-top:14px"><button class="btn">Create login</button></div>
  </form>
</div>
<div class="card">
  <h2>All logins</h2>
  <table>
    <tr><th>Username</th><th>Role</th><th>Store</th><th>Last login</th><th>Reset password</th><th></th></tr>
    {% for u in users %}
    <tr>
      <td><strong>{{ u['username'] }}</strong></td>
      <td><span class="pill {{ 'red' if u['role']=='admin' }}">{{ u['role'] }}</span></td>
      <td>{{ u['store_name'] or '—' }}</td>
      <td>{{ u['last_login'] or '—' }}</td>
      <td>
        <form action="/admin/reset-password/{{ u['id'] }}" method="POST" class="row" style="flex-wrap:nowrap">
          {{ csrf }}<input name="password" placeholder="new password / blank = auto" style="min-width:190px">
          <button class="btn sm sec">Reset</button>
        </form>
      </td>
      <td>
        {% if u['id'] != me['user_id'] %}
        <form action="/admin/delete-user/{{ u['id'] }}" method="POST" onsubmit="return confirm('Delete login {{ u['username'] }}?')">
          {{ csrf }}<button class="btn sm danger">Delete</button></form>
        {% else %}<span class="sub">you</span>{% endif %}
      </td>
    </tr>
    {% endfor %}
  </table>
</div>
{% endblock %}
"""

ACCOUNT_HTML = """
{% extends "base.html" %}
{% block title %}My Account{% endblock %}
{% block content %}
<div class="head"><h1>My Account</h1><span class="sub">{{ me['username'] }}</span></div>
<div class="card" style="max-width:480px">
  <h2>Change password</h2>
  <form action="/account/password" method="POST">
    {{ csrf }}
    <label>Current password</label><input type="password" name="current" required>
    <label>New password (min 8 characters)</label><input type="password" name="new" required>
    <label>Confirm new password</label><input type="password" name="confirm" required>
    <div style="margin-top:14px"><button class="btn">Update password</button></div>
  </form>
</div>
{% endblock %}
"""

STORE_HTML = """
{% extends "base.html" %}
{% block title %}{{ store['name'] }}{% endblock %}
{% block content %}
<div class="head"><h1>🏬 {{ store['name'] }}</h1><span class="pill">{{ store['id'] }}</span>
  {% if me['role']=='admin' %}<a href="/stores" class="sub">&larr; all stores</a>{% endif %}</div>

{% if me['role']=='admin' %}
<div class="card">
  <h2>➕ Add screen (DMB)</h2>
  <form action="/admin/create-dmb" method="POST" class="row" style="align-items:flex-end">
    {{ csrf }}<input type="hidden" name="store_id" value="{{ store['id'] }}">
    <div style="flex:1;min-width:160px"><label>Screen ID</label><input name="dmb_id" placeholder="DMB03" required></div>
    <div style="flex:2;min-width:220px"><label>Screen name</label><input name="dmb_name" placeholder="Sweets Display" required></div>
    <button class="btn">Create screen</button>
  </form>
</div>
{% endif %}

{% for b in boards %}{% set d = b.dmb %}
<div class="card" id="dmb-{{ d['id'] }}">
  <div class="row between">
    <div>
      <h2 style="margin:0">📺 {{ d['name'] }} <span class="pill">{{ d['id'] }}</span>
        <span class="pill {{ 'live' if b.online else 'off' }}">{{ 'Live' if b.online else 'Offline' }}</span>
        <span class="sub" style="font-weight:400;font-size:12px">{{ b.ago }}</span></h2>
      <div class="mono" style="margin-top:6px">TV URL: {{ request.host_url }}tv/{{ store['id'] }}/{{ d['id'] }}</div>
    </div>
    <div class="row">
      <a class="btn ok sm" href="/tv/{{ store['id'] }}/{{ d['id'] }}" target="_blank">🖥️ Launch TV</a>
      {% if me['role']=='admin' %}
      <form action="/admin/delete-dmb" method="POST" onsubmit="return confirm('Delete this screen and its slides?')">
        {{ csrf }}<input type="hidden" name="store_id" value="{{ store['id'] }}"><input type="hidden" name="dmb_id" value="{{ d['id'] }}">
        <button class="btn sm danger">Delete screen</button></form>
      {% endif %}
    </div>
  </div>

  <div class="sec-title">📢 Flash message (scrolling ticker)</div>
  <form action="/update-flash" method="POST" class="flash-form">
    {{ csrf }}<input type="hidden" name="store_id" value="{{ store['id'] }}"><input type="hidden" name="dmb_id" value="{{ d['id'] }}">
    <label>Message text</label>
    <input name="ticker" maxlength="300" value="{{ d['ticker'] or '' }}" placeholder="Welcome to Haldiram's! Fresh sweets &amp; savouries">
    <div class="grid g4">
      <div><label>Background colour</label><input type="color" name="ticker_bg" value="{{ d['ticker_bg'] or '#dc2626' }}"></div>
      <div><label>Text colour</label><input type="color" name="ticker_fg" value="{{ d['ticker_fg'] or '#ffffff' }}"></div>
      <div><label>Scroll time (sec, lower = faster)</label><input type="number" name="ticker_speed" min="5" max="120" value="{{ d['ticker_speed'] or 22 }}"></div>
      <div><label>Font size (px)</label><input type="number" name="ticker_size" min="14" max="60" value="{{ d['ticker_size'] or 24 }}"></div>
    </div>
    <div class="row" style="margin-top:10px">
      <span class="sub">Presets:</span>
      <button type="button" class="chip" data-bg="#dc2626" data-fg="#ffffff" style="background:#dc2626;color:#fff" title="Haldiram red">A</button>
      <button type="button" class="chip" data-bg="#16a34a" data-fg="#ffffff" style="background:#16a34a;color:#fff" title="Green">A</button>
      <button type="button" class="chip" data-bg="#1d4ed8" data-fg="#ffffff" style="background:#1d4ed8;color:#fff" title="Blue">A</button>
      <button type="button" class="chip" data-bg="#fbbf24" data-fg="#111827" style="background:#fbbf24;color:#111" title="Amber">A</button>
      <button type="button" class="chip" data-bg="#111827" data-fg="#fde047" style="background:#111827;color:#fde047" title="Black + gold">A</button>
      <button type="button" class="chip" data-bg="#ffffff" data-fg="#c8102e" style="background:#fff;color:#c8102e" title="White + red">A</button>
      <label style="margin:0 0 0 14px;display:flex;gap:6px;align-items:center"><input type="checkbox" name="ticker_enabled" value="1" {{ 'checked' if d['ticker_enabled'] is none or d['ticker_enabled'] }}> Show ticker</label>
      <button class="btn sm" style="margin-left:auto">Save flash message</button>
    </div>
    <div class="tick-prev"></div>
  </form>

  <details class="opt-box" style="margin-top:18px">
  <summary class="sec-title" style="margin:0;cursor:pointer;color:var(--red)">🖥️ Screen display options <span class="sub" style="text-transform:none;letter-spacing:0;font-weight:400">(click to open)</span></summary>
  <form action="/update-display" method="POST" style="margin-top:10px">
    {{ csrf }}<input type="hidden" name="store_id" value="{{ store['id'] }}"><input type="hidden" name="dmb_id" value="{{ d['id'] }}">
    <div class="sub" style="margin-bottom:8px">Tick only what you want to show on this TV. Updates within 10 seconds.</div>
    <div class="grid g3">
      {% for key, label, default in display_options %}
      <label style="margin:0;display:flex;gap:8px;align-items:center;font-size:13px;color:var(--ink);font-weight:500">
        <input type="checkbox" name="{{ key }}" value="1" {{ 'checked' if (default if d[key] is none else d[key]) }}> {{ label }}</label>
      {% endfor %}
    </div>
    <div style="margin-top:12px"><button class="btn sm">Save display options</button></div>
  </form>
  </details>

  <div class="sec-title">🎞️ Slides</div>
  <details>
    <summary>+ Add slide to this screen</summary>
    <form action="/add-slide" method="POST" enctype="multipart/form-data" style="margin-top:12px;background:#f9fafb;border:1px solid var(--line);padding:14px;border-radius:10px">
      {{ csrf }}<input type="hidden" name="store_id" value="{{ store['id'] }}"><input type="hidden" name="dmb_id" value="{{ d['id'] }}">
      <div class="grid g2">
        <div><label>Slide type</label><select name="type"><option value="photo">Photo / Graphic</option><option value="video">Promotional video</option><option value="message">Text announcement</option></select></div>
        <div><label>Duration (sec, photos &amp; text)</label><input type="number" name="duration" value="10" min="2"></div>
      </div>
      <div class="grid g2">
        <div><label>Upload photo or video</label><input type="file" name="file"></div>
        <div><label>…or web media URL (saved on server for offline use)</label><input name="media_url" placeholder="https://example.com/banner.jpg"></div>
      </div>
      <div class="grid g2">
        <div><label>Headline (text announcement)</label><input name="title"></div>
        <div><label>Body text</label><input name="content"></div>
      </div>
      <div class="grid g3">
        <div><label>Announcement background</label><input type="color" name="bg_color" value="#7f1d1d"></div>
        <div><label>Headline colour</label><input type="color" name="title_color" value="#fde047"></div>
        <div><label>Body text colour</label><input type="color" name="text_color" value="#ffffff"></div>
      </div>
      <div style="margin-top:14px"><button class="btn">Push slide</button></div>
    </form>
  </details>

  <div class="slides">
    {% for s in b.slides %}
    <div class="slide">
      <div class="thumb">
        {% if s['type']=='photo' %}<img src="{{ s['src'] }}" alt="">
        {% elif s['type']=='video' %}<video src="{{ s['src'] }}" muted preload="metadata"></video>
        {% else %}<div style="background:{{ s['bg_color'] or '#7f1d1d' }};width:100%;height:100%;display:flex;flex-direction:column;align-items:center;justify-content:center;text-align:center;padding:8px">
          <strong style="color:{{ s['title_color'] or '#fde047' }}">{{ s['title'] or 'Announcement' }}</strong>
          <span style="color:{{ s['text_color'] or '#fff' }};font-size:12px">{{ s['content'] }}</span></div>{% endif %}
      </div>
      <div class="row between"><span class="pill">{{ s['type'] }}</span>
        <span class="sub">{{ 'plays till end' if s['type']=='video' else (s['duration']|string + 's') }}</span></div>
      <details style="margin-top:8px"><summary>Edit</summary>
        <form action="/update-slide" method="POST">
          {{ csrf }}<input type="hidden" name="slide_id" value="{{ s['id'] }}">
          {% if s['type']!='video' %}<label>Duration (sec)</label><input type="number" name="duration" min="2" value="{{ s['duration'] }}">{% endif %}
          {% if s['type']=='message' %}
            <label>Headline</label><input name="title" value="{{ s['title'] or '' }}">
            <label>Body</label><textarea name="content" rows="2">{{ s['content'] or '' }}</textarea>
            <div class="grid g3">
              <div><label>Background</label><input type="color" name="bg_color" value="{{ s['bg_color'] or '#7f1d1d' }}"></div>
              <div><label>Headline</label><input type="color" name="title_color" value="{{ s['title_color'] or '#fde047' }}"></div>
              <div><label>Body</label><input type="color" name="text_color" value="{{ s['text_color'] or '#ffffff' }}"></div>
            </div>
          {% endif %}
          {% if s['type']!='video' %}<div style="margin-top:10px"><button class="btn sm">Save</button></div>{% endif %}
        </form>
      </details>
      <form action="/delete-slide/{{ s['id'] }}" method="POST" style="margin-top:8px" onsubmit="return confirm('Delete this slide?')">
        {{ csrf }}<button class="btn sm danger" style="width:100%">Delete</button></form>
    </div>
    {% else %}<div class="sub">No slides yet. Add a photo, video or text announcement.</div>{% endfor %}
  </div>
</div>
{% else %}
<div class="card sub">This store has no screens yet.{% if me['role']!='admin' %} Ask the Super Admin to create one.{% endif %}</div>
{% endfor %}
{% endblock %}
"""

TV_HTML = """
<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="UTF-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{{ dmb['name'] }} - Haldiram's Screen</title>
<style>
*{box-sizing:border-box;margin:0;padding:0}
body{background:#000;overflow:hidden;height:100vh;display:flex;flex-direction:column;font-family:"Segoe UI",system-ui,-apple-system,Roboto,sans-serif;cursor:none}
.topbar{height:64px;background:#0f172a;color:#fff;display:flex;align-items:center;justify-content:space-between;padding:0 24px;font-size:20px;border-bottom:3px solid #dc2626;z-index:10;flex-shrink:0}
.brand-wrap{display:flex;align-items:center;gap:16px}
.right{display:flex;align-items:center;gap:18px}
.net{font-size:13px;font-weight:700;padding:5px 12px;border-radius:999px}
.net.live{background:#065f46;color:#d1fae5}
.net.off{background:#b45309;color:#fff}
#cache{font-size:12px;color:#94a3b8}
#stage{flex:1;position:relative;background:#000;display:flex;align-items:center;justify-content:center;min-height:0}
.media-item{position:absolute;width:100%;height:100%;object-fit:contain;animation:fade .6s}
@keyframes fade{from{opacity:0}to{opacity:1}}
.msg-view{width:100%;height:100%;display:flex;flex-direction:column;align-items:center;justify-content:center;padding:40px;text-align:center;animation:fade .6s;background-image:radial-gradient(circle at 50% 40%,rgba(255,255,255,.12),rgba(0,0,0,.28))}
.msg-view h1{font-size:3.8rem;margin-bottom:20px}
.msg-view p{font-size:2.2rem;max-width:80%;line-height:1.4;white-space:pre-line}
.note{color:#64748b;font-size:2rem;text-align:center;padding:20px}
.ticker-wrap{height:50px;overflow:hidden;display:flex;align-items:center;font-weight:bold;border-top:2px solid #fbbf24;flex-shrink:0}
.ticker-text{white-space:nowrap;padding-left:100%}
@keyframes scroll{0%{transform:translate3d(0,0,0)}100%{transform:translate3d(-100%,0,0)}}
#audio-prompt{position:fixed;top:74px;right:20px;background:#dc2626;color:#fff;padding:10px 18px;border-radius:8px;font-size:14px;font-weight:bold;box-shadow:0 4px 15px rgba(0,0,0,.6);z-index:9999;border:1px solid #fbbf24}
</style>
</head>
<body onclick="unlockAudio()" ondblclick="toggleFullscreen()">
<div id="audio-prompt">🔊 Click anywhere on screen to enable video sound</div>
<div class="topbar" id="topbar">
  <div class="brand-wrap"><span id="opt-logo">{{ logo }}</span><span id="opt-name" style="font-weight:bold">{{ store['name'] }} &bull; {{ dmb['name'] }}</span></div>
  <div class="right">
    <span id="cache"></span>
    <span id="net" class="net live">● LIVE</span>
    <span id="clock" style="font-family:monospace;font-size:22px;color:#fbbf24">00:00:00</span>
  </div>
</div>
<div id="stage"></div>
<div class="ticker-wrap" id="ticker-wrap"><div class="ticker-text" id="ticker-text"></div></div>

<script>
const STORE = {{ store['id']|tojson }};
const DMB = {{ dmb['id']|tojson }};
const INITIAL = {{ initial|tojson }};
const PLAYER_VERSION = {{ player_version|tojson }};
const LS_KEY = 'signage-playlist:' + STORE + ':' + DMB;

let slides = [], curIdx = 0, slideTimer = null, renderToken = 0;
let isAudioUnlocked = false, objUrl = null, tickerSig = '', caching = false;

/* ---------------- offline storage (IndexedDB works on plain http:// too) ---------------- */
const dbp = new Promise(function(resolve){
  try{
    const r = indexedDB.open('haldiram-signage', 1);
    r.onupgradeneeded = function(){ r.result.createObjectStore('media'); };
    r.onsuccess = function(){ resolve(r.result); };
    r.onerror = function(){ resolve(null); };
  }catch(e){ resolve(null); }
});
async function idbOp(mode, fn){
  const db = await dbp; if(!db) return null;
  return new Promise(function(resolve){
    try{
      const tx = db.transaction('media', mode), req = fn(tx.objectStore('media'));
      tx.oncomplete = function(){ resolve(req ? req.result : null); };
      tx.onerror = tx.onabort = function(){ resolve(null); };
    }catch(e){ resolve(null); }
  });
}
const idbGet = function(k){ return idbOp('readonly', function(s){ return s.get(k); }); };
const idbPut = function(k, v){ return idbOp('readwrite', function(s){ return s.put(v, k); }); };
const idbDel = function(k){ return idbOp('readwrite', function(s){ return s.delete(k); }); };
async function idbKeys(){ return (await idbOp('readonly', function(s){ return s.getAllKeys(); })) || []; }

if (navigator.storage && navigator.storage.persist) { navigator.storage.persist().catch(function(){}); }
if ('serviceWorker' in navigator) { navigator.serviceWorker.register('/sw.js').catch(function(){}); }
(async function(){ try{ if(navigator.wakeLock) await navigator.wakeLock.request('screen'); }catch(e){} })();

/* ---------------- UI helpers ---------------- */
function unlockAudio(){
  isAudioUnlocked = true;
  const p = document.getElementById('audio-prompt'); if(p) p.remove();
  const v = document.querySelector('video');
  if(v){ v.muted = false; v.volume = 1.0; v.play().catch(function(){}); }
}
function toggleFullscreen(){
  if(!document.fullscreenElement) document.documentElement.requestFullscreen().catch(function(){});
  else document.exitFullscreen();
}
setInterval(function(){ document.getElementById('clock').innerText = new Date().toLocaleTimeString(); }, 1000);

function setNet(online){
  const el = document.getElementById('net');
  el.className = 'net ' + (online ? 'live' : 'off');
  el.textContent = online ? '● LIVE' : '● OFFLINE – playing saved content';
}
async function updateCacheBadge(){
  const wanted = slides.filter(function(s){ return s.src && s.src.indexOf('/uploads/') === 0; }).map(function(s){ return s.src; });
  const have = new Set(await idbKeys());
  const n = wanted.filter(function(w){ return have.has(w); }).length;
  document.getElementById('cache').textContent = wanted.length ? ('💾 ' + n + '/' + wanted.length + ' saved offline') : '';
}

function applyTicker(c){
  const sig = JSON.stringify([c.ticker, c.ticker_enabled, c.ticker_bg, c.ticker_fg, c.ticker_speed, c.ticker_size]);
  if(sig === tickerSig) return;
  tickerSig = sig;
  const wrap = document.getElementById('ticker-wrap'), txt = document.getElementById('ticker-text');
  if(!c.ticker_enabled || !c.ticker){ wrap.style.display = 'none'; return; }
  wrap.style.display = 'flex';
  wrap.style.background = c.ticker_bg; wrap.style.color = c.ticker_fg;
  wrap.style.fontSize = c.ticker_size + 'px';
  wrap.style.height = Math.max(50, Math.round(c.ticker_size * 2.1)) + 'px';
  txt.textContent = c.ticker;
  txt.style.animation = 'none'; void txt.offsetWidth;
  txt.style.animation = 'scroll ' + c.ticker_speed + 's linear infinite';
}
function applyDisplay(d){
  d = d || {};
  const on = function(k, def){ return d[k] === undefined ? def : !!d[k]; };
  const show = function(id, flag, disp){ const el = document.getElementById(id); if(el) el.style.display = flag ? (disp || '') : 'none'; };
  show('topbar', on('opt_topbar', true), 'flex');
  show('opt-logo', on('opt_logo', true), 'inline-block');
  show('opt-name', on('opt_name', true), 'inline');
  show('clock', on('opt_clock', true));
  show('net', on('opt_status', false));
  show('cache', on('opt_cache', false));
  show('audio-prompt', on('opt_audio', true));
}
function applyConfig(c){
  slides = c.slides || [];
  applyTicker(c);
  applyDisplay(c.display);
}

/* ---------------- sync with server + offline media cache ---------------- */
async function cacheMedia(list){
  if(caching) return; caching = true;
  try{
    const wanted = list.filter(function(s){ return s.src && s.src.indexOf('/uploads/') === 0; }).map(function(s){ return s.src; });
    const have = new Set(await idbKeys());
    for(const src of wanted){
      if(have.has(src)) continue;
      try{
        const r = await fetch(src, {cache:'no-store'});
        if(!r.ok) continue;
        const blob = await r.blob();
        await idbPut(src, {blob: blob, saved: Date.now()});
        updateCacheBadge();
      }catch(e){ break; }            // connection lost - try again at next sync
    }
    for(const k of have){ if(wanted.indexOf(k) === -1) await idbDel(k); }
    updateCacheBadge();
  } finally { caching = false; }
}

async function syncData(){
  const ctl = new AbortController();
  const t = setTimeout(function(){ ctl.abort(); }, 6000);
  try{
    const res = await fetch('/api/dmb/' + encodeURIComponent(STORE) + '/' + encodeURIComponent(DMB) + '?t=' + Date.now(), {cache:'no-store', signal: ctl.signal});
    if(!res.ok) throw new Error('HTTP ' + res.status);
    const data = await res.json();
    clearTimeout(t);
    setNet(true);
    if(data.player_version && data.player_version !== PLAYER_VERSION){
      // new player code on the server: reload once (at most every 5 min) to refresh the cached page
      let last = 0; try{ last = parseInt(localStorage.getItem('signage-reload-ts') || '0', 10); }catch(e){}
      if(Date.now() - last > 300000){
        try{ localStorage.setItem('signage-reload-ts', String(Date.now())); }catch(e){}
        location.reload(); return;
      }
    }
    try{ localStorage.setItem(LS_KEY, JSON.stringify(data)); }catch(e){}
    applyConfig(data);
    cacheMedia(data.slides || []);
  }catch(err){
    clearTimeout(t);
    setNet(false);                   // keep playing what we already have
  }
}
window.addEventListener('online', syncData);
window.addEventListener('offline', function(){ setNet(false); });

/* ---------------- playback ---------------- */
function clearCurrentTimer(){ if(slideTimer){ clearTimeout(slideTimer); slideTimer = null; } }

async function mediaUrl(slide){
  if(slide.src && slide.src.indexOf('/uploads/') === 0){
    const rec = await idbGet(slide.src);
    if(rec && rec.blob) return {url: URL.createObjectURL(rec.blob), local: true};
  }
  return {url: slide.src, local: false};
}

function showNote(stage, text, ms){
  stage.innerHTML = '';
  const d = document.createElement('div'); d.className = 'note'; d.textContent = text; stage.appendChild(d);
  slideTimer = setTimeout(displayNext, ms);
}

async function displayNext(){
  clearCurrentTimer();
  const token = ++renderToken;
  const stage = document.getElementById('stage');

  if(!slides || slides.length === 0){
    showNote(stage, 'No media slides found for this screen.', 4000);
    return;
  }
  if(curIdx >= slides.length) curIdx = 0;
  const slide = slides[curIdx];
  curIdx = (curIdx + 1) % slides.length;

  let m = {url: slide.src, local: false};
  if(slide.type !== 'message') m = await mediaUrl(slide);
  if(token !== renderToken){ if(m.local) URL.revokeObjectURL(m.url); return; }

  stage.innerHTML = '';
  if(objUrl){ URL.revokeObjectURL(objUrl); objUrl = null; }
  if(m.local) objUrl = m.url;

  if(slide.type === 'photo'){
    const img = document.createElement('img');
    img.className = 'media-item';
    img.onerror = function(){ showNote(stage, 'Image unavailable (not saved for offline yet)', 3000); };
    img.src = m.url;
    stage.appendChild(img);
    slideTimer = setTimeout(displayNext, (slide.duration || 10) * 1000);

  } else if(slide.type === 'video'){
    const vid = document.createElement('video');
    vid.className = 'media-item';
    vid.playsInline = true; vid.setAttribute('playsinline', ''); vid.preload = 'auto';
    vid.muted = !isAudioUnlocked; if(vid.muted) vid.setAttribute('muted', ''); else vid.volume = 1.0;
    vid.onended = displayNext;
    vid.onerror = function(){ showNote(stage, 'Video unavailable (not saved for offline yet)', 3000); };
    vid.onloadedmetadata = function(){
      clearCurrentTimer();
      slideTimer = setTimeout(displayNext, ((vid.duration || 0) * 1000) + 5000);   // safety net
    };
    slideTimer = setTimeout(displayNext, 20000);                                  // never loaded
    vid.src = m.url;
    stage.appendChild(vid);
    const p = vid.play();
    if(p !== undefined){ p.catch(function(){
      vid.muted = true; vid.setAttribute('muted', '');
      vid.play().catch(function(){ displayNext(); });
    }); }

  } else if(slide.type === 'message'){
    const box = document.createElement('div');
    box.className = 'msg-view';
    box.style.backgroundColor = slide.bg_color || '#7f1d1d';
    const h = document.createElement('h1'); h.textContent = slide.title || '';
    h.style.color = slide.title_color || '#fde047';
    const p = document.createElement('p'); p.textContent = slide.content || '';
    p.style.color = slide.text_color || '#ffffff';
    box.appendChild(h); box.appendChild(p); stage.appendChild(box);
    slideTimer = setTimeout(displayNext, (slide.duration || 10) * 1000);

  } else { displayNext(); }
}

async function start(){
  // show the last saved playlist immediately (works with no network at all)
  let saved = null;
  try{ saved = JSON.parse(localStorage.getItem(LS_KEY) || 'null'); }catch(e){}
  applyConfig(saved || INITIAL);
  updateCacheBadge();
  displayNext();
  syncData();
  setInterval(syncData, 10000);
}
start();
</script>
</body>
</html>
"""

SW_JS = """
const SHELL = 'signage-shell-v1';
self.addEventListener('install', function(e){ self.skipWaiting(); });
self.addEventListener('activate', function(e){ e.waitUntil(self.clients.claim()); });
// Keeps the TV page itself available if the server is unreachable when the TV browser restarts.
// (Service workers need HTTPS or http://localhost; media + playlist are stored separately and work everywhere.)
self.addEventListener('fetch', function(e){
  const req = e.request, url = new URL(req.url);
  if(req.method !== 'GET' || url.origin !== location.origin || url.pathname.indexOf('/tv/') !== 0) return;
  e.respondWith(
    fetch(req).then(function(r){
      if(r && r.ok){ const copy = r.clone(); caches.open(SHELL).then(function(c){ c.put(req, copy); }); }
      return r;
    }).catch(function(){ return caches.match(req); })
  );
});
"""

app.jinja_env.loader = DictLoader({
    "base.html": BASE_HTML,
    "login.html": LOGIN_HTML,
    "dashboard.html": DASHBOARD_HTML,
    "stores.html": STORES_HTML,
    "users.html": USERS_HTML,
    "account.html": ACCOUNT_HTML,
    "store.html": STORE_HTML,
    "tv.html": TV_HTML,
})


# ================================================================ ROUTES
@app.route("/login", methods=["GET", "POST"])
def login():
    if request.method == "POST":
        username = (request.form.get("username") or "").strip()
        password = request.form.get("password") or ""
        key = f"{request.remote_addr}|{username.lower()}"
        wait = lock_remaining(key)
        if wait:
            return render_template("login.html", error=f"Too many failed attempts. Try again in {wait // 60 + 1} min.")
        user = query_db("SELECT * FROM users WHERE username = ?", (username,), one=True)
        if user and check_password_hash(user["password_hash"], password):
            LOGIN_FAILS.pop(key, None)
            session.clear()
            session.permanent = True
            session["user_id"] = user["id"]
            session["username"] = user["username"]
            session["role"] = user["role"]
            session["assigned_store_id"] = user["assigned_store_id"]
            query_db("UPDATE users SET last_login = ? WHERE id = ?", (now_str(), user["id"]), commit=True)
            log_action("Signed in")
            return redirect(url_for("portal"))
        register_fail(key)
        return render_template("login.html", error="Invalid username or password.")
    return render_template("login.html")


@app.route("/logout")
def logout():
    session.clear()
    return redirect(url_for("login"))


@app.route("/")
@login_required
def portal():
    if session["role"] != "admin":
        sid = session.get("assigned_store_id")
        if not sid:
            return "No store is assigned to your login. Please contact the Super Admin.", 403
        return redirect(url_for("store_page", store_id=sid))

    rows = query_db("""SELECT d.*, s.name AS store_name,
                        (SELECT COUNT(*) FROM slides sl WHERE sl.store_id = d.store_id AND sl.dmb_id = d.id) AS slide_count
                       FROM dmbs d JOIN stores s ON s.id = d.store_id ORDER BY s.name, d.id""")
    screens = []
    for r in rows:
        item = dict(r)
        item["online"] = is_live(r["last_seen"])
        item["ago"] = ago_text(r["last_seen"])
        screens.append(item)
    stats = {
        "stores": query_db("SELECT COUNT(*) c FROM stores", one=True)["c"],
        "screens": len(screens),
        "online": sum(1 for s in screens if s["online"]),
        "slides": query_db("SELECT COUNT(*) c FROM slides", one=True)["c"],
        "managers": query_db("SELECT COUNT(*) c FROM users WHERE role='manager'", one=True)["c"],
    }
    admin = query_db("SELECT password_hash FROM users WHERE username = ?", (DEFAULT_ADMIN_USERNAME,), one=True)
    default_pw = bool(admin and check_password_hash(admin["password_hash"], "admin@2026"))
    activity = query_db("SELECT * FROM activity ORDER BY id DESC LIMIT 15")
    return render_template("dashboard.html", active="dash", screens=screens, stats=stats,
                           activity=activity, default_pw=default_pw, now=now_str())


@app.route("/store/<store_id>")
@login_required
def store_page(store_id):
    if not can_access(store_id):
        return "Unauthorized: you do not have access to this store", 403
    store = query_db("SELECT * FROM stores WHERE id = ?", (store_id,), one=True)
    if not store:
        abort(404)
    boards = []
    for d in query_db("SELECT * FROM dmbs WHERE store_id = ? ORDER BY id", (store_id,)):
        slides = query_db(f"SELECT {SLIDE_COLUMNS} FROM slides WHERE store_id = ? AND dmb_id = ? ORDER BY id", (store_id, d["id"]))
        boards.append({"dmb": d, "slides": slides, "online": is_live(d["last_seen"]), "ago": ago_text(d["last_seen"])})
    return render_template("store.html", active="store", store=store, boards=boards, display_options=DISPLAY_OPTIONS)


# ---------------------------------------------------------------- admin: stores
@app.route("/stores")
@login_required
@admin_required
def stores_page():
    stores = query_db("""SELECT s.*,
        (SELECT COUNT(*) FROM dmbs d WHERE d.store_id = s.id) AS screens,
        (SELECT group_concat(username, ', ') FROM users u WHERE u.assigned_store_id = s.id) AS manager_names
        FROM stores s ORDER BY s.name""")
    return render_template("stores.html", active="stores", stores=stores)


@app.route("/admin/create-store", methods=["POST"])
@login_required
@admin_required
def create_store():
    s_id = request.form.get("store_id", "").strip()
    s_name = request.form.get("store_name", "").strip()
    username = request.form.get("username", "").strip()
    password = request.form.get("password", "").strip()

    if not valid_id(s_id):
        flash("Store ID must be 2-30 characters: letters, numbers, - or _.", "error")
        return redirect(url_for("stores_page"))
    if not s_name:
        flash("Store name is required.", "error")
        return redirect(url_for("stores_page"))
    if query_db("SELECT id FROM stores WHERE id = ?", (s_id,), one=True):
        flash(f"Store ID '{s_id}' already exists.", "error")
        return redirect(url_for("stores_page"))
    if username:
        if not valid_username(username):
            flash("Manager username must be 3-40 characters (letters, numbers, . _ - @).", "error")
            return redirect(url_for("stores_page"))
        if query_db("SELECT id FROM users WHERE username = ?", (username,), one=True):
            flash(f"Username '{username}' is already taken.", "error")
            return redirect(url_for("stores_page"))
        if password and pw_error(password):
            flash(pw_error(password), "error")
            return redirect(url_for("stores_page"))

    query_db("INSERT INTO stores (id, name, created_at) VALUES (?, ?, ?)", (s_id, s_name, now_str()), commit=True)
    log_action(f"Created store {s_name} ({s_id})")
    msg = f"Store '{s_name}' created."
    if username:
        generated = not password
        password = password or secrets.token_urlsafe(8)
        query_db("INSERT INTO users (username, password_hash, role, assigned_store_id, created_at) VALUES (?, ?, 'manager', ?, ?)",
                 (username, generate_password_hash(password), s_id, now_str()), commit=True)
        log_action(f"Created manager login {username} for store {s_id}")
        msg += f" Login -> username: {username}   password: {password}"
        if generated:
            msg += "   (auto-generated - copy it now, it will not be shown again)"
    flash(msg, "success")
    return redirect(url_for("stores_page"))


@app.route("/admin/delete-store/<store_id>", methods=["POST"])
@login_required
@admin_required
def delete_store(store_id):
    store = query_db("SELECT * FROM stores WHERE id = ?", (store_id,), one=True)
    if store:
        remove_media_files(query_db("SELECT src FROM slides WHERE store_id = ?", (store_id,)))
        query_db("DELETE FROM users WHERE assigned_store_id = ? AND role = 'manager'", (store_id,), commit=True)
        query_db("DELETE FROM stores WHERE id = ?", (store_id,), commit=True)
        log_action(f"Deleted store {store['name']} ({store_id})")
        flash(f"Store '{store['name']}' deleted.", "success")
    return redirect(url_for("stores_page"))


@app.route("/admin/create-dmb", methods=["POST"])
@login_required
@admin_required
def create_dmb():
    s_id = request.form.get("store_id", "")
    d_id = request.form.get("dmb_id", "").strip()
    name = request.form.get("dmb_name", "").strip()
    if not query_db("SELECT id FROM stores WHERE id = ?", (s_id,), one=True):
        abort(404)
    if not valid_id(d_id) or not name:
        flash("Screen ID (2-30 letters/numbers/-/_) and name are required.", "error")
    elif query_db("SELECT id FROM dmbs WHERE id = ? AND store_id = ?", (d_id, s_id), one=True):
        flash(f"Screen '{d_id}' already exists in this store.", "error")
    else:
        query_db("INSERT INTO dmbs (id, store_id, name, ticker) VALUES (?, ?, ?, '')", (d_id, s_id, name), commit=True)
        log_action(f"Created screen {name} ({d_id}) in {s_id}")
        flash(f"Screen '{name}' created.", "success")
    return redirect(url_for("store_page", store_id=s_id))


@app.route("/admin/delete-dmb", methods=["POST"])
@login_required
@admin_required
def delete_dmb():
    s_id = request.form.get("store_id", "")
    d_id = request.form.get("dmb_id", "")
    remove_media_files(query_db("SELECT src FROM slides WHERE store_id = ? AND dmb_id = ?", (s_id, d_id)))
    query_db("DELETE FROM dmbs WHERE id = ? AND store_id = ?", (d_id, s_id), commit=True)
    log_action(f"Deleted screen {d_id} in {s_id}")
    flash("Screen deleted.", "success")
    return redirect(url_for("store_page", store_id=s_id))


# ---------------------------------------------------------------- admin: users
@app.route("/users")
@login_required
@admin_required
def users_page():
    users = query_db("""SELECT u.*, s.name AS store_name FROM users u
                        LEFT JOIN stores s ON s.id = u.assigned_store_id ORDER BY u.role, u.username""")
    stores = query_db("SELECT * FROM stores ORDER BY name")
    return render_template("users.html", active="users", users=users, stores=stores)


@app.route("/admin/create-user", methods=["POST"])
@login_required
@admin_required
def create_user():
    username = request.form.get("username", "").strip()
    password = request.form.get("password", "").strip()
    role = request.form.get("role", "manager")
    store_id = request.form.get("store_id", "") or None

    if not valid_username(username):
        flash("Username must be 3-40 characters (letters, numbers, . _ - @).", "error")
    elif role not in ("admin", "manager"):
        flash("Invalid role.", "error")
    elif role == "manager" and (not store_id or not query_db("SELECT id FROM stores WHERE id = ?", (store_id,), one=True)):
        flash("Select a store for the manager login.", "error")
    elif query_db("SELECT id FROM users WHERE username = ?", (username,), one=True):
        flash(f"Username '{username}' is already taken.", "error")
    elif password and pw_error(password):
        flash(pw_error(password), "error")
    else:
        generated = not password
        password = password or secrets.token_urlsafe(8)
        query_db("INSERT INTO users (username, password_hash, role, assigned_store_id, created_at) VALUES (?, ?, ?, ?, ?)",
                 (username, generate_password_hash(password), role, store_id if role == "manager" else None, now_str()), commit=True)
        log_action(f"Created {role} login {username}" + (f" for store {store_id}" if role == "manager" else ""))
        msg = f"Login created -> username: {username}   password: {password}"
        if generated:
            msg += "   (auto-generated - copy it now, it will not be shown again)"
        flash(msg, "success")
    return redirect(url_for("users_page"))


@app.route("/admin/reset-password/<int:uid>", methods=["POST"])
@login_required
@admin_required
def reset_password(uid):
    user = query_db("SELECT * FROM users WHERE id = ?", (uid,), one=True)
    if not user:
        abort(404)
    password = request.form.get("password", "").strip()
    if password and pw_error(password):
        flash(pw_error(password), "error")
        return redirect(url_for("users_page"))
    generated = not password
    password = password or secrets.token_urlsafe(8)
    query_db("UPDATE users SET password_hash = ? WHERE id = ?", (generate_password_hash(password), uid), commit=True)
    log_action(f"Reset password for {user['username']}")
    msg = f"Password for '{user['username']}' reset -> {password}"
    if generated:
        msg += "   (auto-generated - copy it now)"
    flash(msg, "success")
    return redirect(url_for("users_page"))


@app.route("/admin/delete-user/<int:uid>", methods=["POST"])
@login_required
@admin_required
def delete_user(uid):
    if uid == session.get("user_id"):
        flash("You cannot delete your own login.", "error")
        return redirect(url_for("users_page"))
    user = query_db("SELECT * FROM users WHERE id = ?", (uid,), one=True)
    if user:
        query_db("DELETE FROM users WHERE id = ?", (uid,), commit=True)
        log_action(f"Deleted login {user['username']}")
        flash(f"Login '{user['username']}' deleted.", "success")
    return redirect(url_for("users_page"))


@app.route("/account")
@login_required
def account():
    return render_template("account.html", active="account")


@app.route("/account/password", methods=["POST"])
@login_required
def change_password():
    user = query_db("SELECT * FROM users WHERE id = ?", (session["user_id"],), one=True)
    current = request.form.get("current", "")
    new = request.form.get("new", "")
    confirm = request.form.get("confirm", "")
    if not user or not check_password_hash(user["password_hash"], current):
        flash("Current password is incorrect.", "error")
    elif new != confirm:
        flash("New password and confirmation do not match.", "error")
    elif pw_error(new):
        flash(pw_error(new), "error")
    else:
        query_db("UPDATE users SET password_hash = ? WHERE id = ?", (generate_password_hash(new), user["id"]), commit=True)
        log_action("Changed own password")
        flash("Password updated.", "success")
    return redirect(url_for("account"))


# ---------------------------------------------------------------- screens: flash message + slides
def back_to(s_id, d_id=None):
    url = url_for("store_page", store_id=s_id)
    return redirect(url + (f"#dmb-{d_id}" if d_id else ""))


@app.route("/update-flash", methods=["POST"])
@login_required
def update_flash():
    s_id = request.form.get("store_id", "")
    d_id = request.form.get("dmb_id", "")
    if not can_access(s_id):
        return "Unauthorized", 403
    if not query_db("SELECT id FROM dmbs WHERE id = ? AND store_id = ?", (d_id, s_id), one=True):
        abort(404)
    query_db("""UPDATE dmbs SET ticker = ?, ticker_enabled = ?, ticker_bg = ?, ticker_fg = ?,
                ticker_speed = ?, ticker_size = ? WHERE id = ? AND store_id = ?""",
             (request.form.get("ticker", "").strip()[:300],
              1 if request.form.get("ticker_enabled") else 0,
              valid_color(request.form.get("ticker_bg"), DEFAULT_TICKER_BG),
              valid_color(request.form.get("ticker_fg"), DEFAULT_TICKER_FG),
              safe_int(request.form.get("ticker_speed"), 22, 5, 120),
              safe_int(request.form.get("ticker_size"), 24, 14, 60),
              d_id, s_id), commit=True)
    log_action(f"Updated flash message on {s_id}/{d_id}")
    flash("Flash message saved. Screens update within 10 seconds.", "success")
    return back_to(s_id, d_id)


@app.route("/update-display", methods=["POST"])
@login_required
def update_display():
    s_id = request.form.get("store_id", "")
    d_id = request.form.get("dmb_id", "")
    if not can_access(s_id):
        return "Unauthorized", 403
    if not query_db("SELECT id FROM dmbs WHERE id = ? AND store_id = ?", (d_id, s_id), one=True):
        abort(404)
    sets = ", ".join(f"{k} = ?" for k, _l, _d in DISPLAY_OPTIONS)
    vals = [1 if request.form.get(k) else 0 for k, _l, _d in DISPLAY_OPTIONS]
    query_db(f"UPDATE dmbs SET {sets} WHERE id = ? AND store_id = ?", (*vals, d_id, s_id), commit=True)
    log_action(f"Updated display options on {s_id}/{d_id}")
    flash("Display options saved. The TV updates within 10 seconds.", "success")
    return back_to(s_id, d_id)


@app.route("/add-slide", methods=["POST"])
@login_required
def add_slide():
    s_id = request.form.get("store_id", "")
    d_id = request.form.get("dmb_id", "")
    if not can_access(s_id):
        return "Unauthorized: You do not have permission for this store", 403
    if not query_db("SELECT id FROM dmbs WHERE id = ? AND store_id = ?", (d_id, s_id), one=True):
        abort(404)

    stype = request.form.get("type", "photo")
    if stype not in ("photo", "video", "message"):
        stype = "photo"
    duration = safe_int(request.form.get("duration"), 10, 2, 3600)
    title = request.form.get("title", "").strip()[:200]
    content = request.form.get("content", "").strip()[:1000]
    src = request.form.get("media_url", "").strip()
    bg = valid_color(request.form.get("bg_color"), DEFAULT_MSG_BG)
    tcol = valid_color(request.form.get("title_color"), DEFAULT_MSG_TITLE)
    bcol = valid_color(request.form.get("text_color"), DEFAULT_MSG_TEXT)

    file = request.files.get("file")
    if file and file.filename:
        ext = ext_of(file.filename)
        if ext not in ALLOWED_EXTENSIONS:
            flash(f"Disallowed file format. Allowed: {', '.join(sorted(ALLOWED_EXTENSIONS))}", "error")
            return back_to(s_id, d_id)
        fname = safe_filename(file.filename) or f"upload.{ext}"
        save_name = f"{s_id}_{d_id}_{os.urandom(3).hex()}_{fname}"
        file.save(os.path.join(UPLOAD_DIR, save_name))
        src = f"/uploads/{save_name}"
        stype = type_from_ext(ext)
    elif src and stype in ("photo", "video"):
        local, mtype = download_remote(src, s_id, d_id)
        if local:
            src, stype = local, mtype
            flash("Web media was downloaded to the server, so it will also play offline.", "success")
        else:
            flash("Could not download that URL to the server - it will play from the web only and "
                  "will NOT be available offline. Upload the file instead for offline safety.", "warn")

    if stype in ("photo", "video") and not src:
        flash("Please upload a media file or provide a direct media URL.", "error")
        return back_to(s_id, d_id)
    if stype == "message":
        if not title and not content:
            flash("Enter a headline or body text for the announcement.", "error")
            return back_to(s_id, d_id)
        src = ""

    query_db("""INSERT INTO slides (store_id, dmb_id, type, src, title, content, duration, bg_color, title_color, text_color)
                VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)""",
             (s_id, d_id, stype, src, title, content, duration, bg, tcol, bcol), commit=True)
    log_action(f"Added {stype} slide to {s_id}/{d_id}")
    flash("Slide added.", "success")
    return back_to(s_id, d_id)


@app.route("/update-slide", methods=["POST"])
@login_required
def update_slide():
    slide = query_db("SELECT * FROM slides WHERE id = ?", (request.form.get("slide_id"),), one=True)
    if not slide:
        abort(404)
    if not can_access(slide["store_id"]):
        return "Unauthorized", 403
    duration = safe_int(request.form.get("duration"), slide["duration"] or 10, 2, 3600)
    if slide["type"] == "message":
        query_db("""UPDATE slides SET duration = ?, title = ?, content = ?, bg_color = ?, title_color = ?, text_color = ? WHERE id = ?""",
                 (duration, request.form.get("title", "").strip()[:200], request.form.get("content", "").strip()[:1000],
                  valid_color(request.form.get("bg_color"), DEFAULT_MSG_BG),
                  valid_color(request.form.get("title_color"), DEFAULT_MSG_TITLE),
                  valid_color(request.form.get("text_color"), DEFAULT_MSG_TEXT), slide["id"]), commit=True)
    else:
        query_db("UPDATE slides SET duration = ? WHERE id = ?", (duration, slide["id"]), commit=True)
    log_action(f"Updated slide #{slide['id']} on {slide['store_id']}/{slide['dmb_id']}")
    flash("Slide updated.", "success")
    return back_to(slide["store_id"], slide["dmb_id"])


@app.route("/delete-slide/<int:slide_id>", methods=["POST"])
@login_required
def delete_slide(slide_id):
    slide = query_db("SELECT * FROM slides WHERE id = ?", (slide_id,), one=True)
    if not slide:
        return redirect(url_for("portal"))
    if not can_access(slide["store_id"]):
        return "Unauthorized", 403
    remove_media_files([slide])
    query_db("DELETE FROM slides WHERE id = ?", (slide_id,), commit=True)
    log_action(f"Deleted slide #{slide_id} from {slide['store_id']}/{slide['dmb_id']}")
    flash("Slide deleted.", "success")
    return back_to(slide["store_id"], slide["dmb_id"])


# ---------------------------------------------------------------- TV player + API
@app.route("/tv/<store_id>/<dmb_id>")
def tv_display(store_id, dmb_id):
    store = query_db("SELECT * FROM stores WHERE id = ?", (store_id,), one=True)
    dmb = query_db("SELECT * FROM dmbs WHERE id = ? AND store_id = ?", (dmb_id, store_id), one=True)
    if not store or not dmb:
        return "Display screen target not found", 404
    slides = query_db(f"SELECT {SLIDE_COLUMNS} FROM slides WHERE store_id = ? AND dmb_id = ? ORDER BY id", (store_id, dmb_id))
    resp = app.make_response(render_template("tv.html", store=store, dmb=dmb, initial=dmb_payload(dmb, slides),
                                                   player_version=PLAYER_VERSION))
    # Fresh for 7 days: when the TV browser is re-opened with no network it loads this page
    # straight from its own cache (works on plain http:// - no HTTPS / service worker needed).
    resp.headers["Cache-Control"] = "public, max-age=604800"
    return resp


@app.route("/api/dmb/<store_id>/<dmb_id>")
def api_dmb(store_id, dmb_id):
    dmb = query_db("SELECT * FROM dmbs WHERE id = ? AND store_id = ?", (dmb_id, store_id), one=True)
    if not dmb:
        return jsonify({"error": "Board not found"}), 404
    query_db("UPDATE dmbs SET last_seen = ? WHERE id = ? AND store_id = ?", (time.time(), dmb_id, store_id), commit=True)
    slides = query_db(f"SELECT {SLIDE_COLUMNS} FROM slides WHERE store_id = ? AND dmb_id = ? ORDER BY id", (store_id, dmb_id))
    resp = jsonify(dmb_payload(dmb, slides))
    resp.headers["Cache-Control"] = "no-store"
    return resp


@app.route("/sw.js")
def service_worker():
    resp = app.response_class(SW_JS, mimetype="application/javascript")
    resp.headers["Service-Worker-Allowed"] = "/"
    resp.headers["Cache-Control"] = "no-cache"
    return resp


@app.route("/uploads/<path:filename>")
def serve_upload(filename):
    # send_from_directory blocks path traversal and supports HTTP Range (video seeking / streaming)
    return send_from_directory(UPLOAD_DIR, filename, conditional=True, max_age=86400)


# ---------------------------------------------------------------- main
if __name__ == "__main__":
    init_db()
    ip = get_lan_ip()
    print("=" * 62)
    print(" Haldiram's Signage CMS - Enterprise Edition")
    print(f" Admin portal : http://127.0.0.1:{PORT}/login")
    print(f" TV base URL  : http://{ip}:{PORT}/tv/<STORE_ID>/<SCREEN_ID>")
    print(f" Super Admin  : {DEFAULT_ADMIN_USERNAME}  (change the password after first login)")
    print("=" * 62)
    threading.Timer(1.2, lambda: webbrowser.open_new(f"http://127.0.0.1:{PORT}/login")).start()
    app.run(host="0.0.0.0", port=PORT, debug=False, threaded=True)
