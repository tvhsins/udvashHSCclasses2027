#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Udvash-Unmesh Class Grabber
===========================
Scan every past class of every subject on your own Udvash-Unmesh account, collect the
MP4 / YouTube / note-PDF links, and download everything into a clean folder layout.

    python udvash_grabber.py                 -> opens the GUI
    python udvash_grabber.py cli --help      -> command-line mode (scan / fetch / download / export / status)

Requires:  pip install requests beautifulsoup4
Optional:  pip install keyring               (remember password in Windows Credential Manager)
YouTube lectures are never downloaded - only their links are saved (see the 'What to save' switch).

Everything the program remembers lives in the "udvash_data" folder next to this file
(secrets.json, library.sqlite, session.json, logs, debug dumps), while non-secret
settings live in "config.json" next to this file so they can be synced safely.
For personal offline study use with your own account only.
"""
from __future__ import annotations

import argparse
import base64
import csv
import errno
import getpass
import hashlib
import html as htmllib
import json
import logging
import mimetypes
import os
import queue
import random
import re
import shutil
import sqlite3
import subprocess
import sys
import threading
import time
import unicodedata
import webbrowser
from collections import deque
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field, fields, asdict
from datetime import datetime, timedelta, timezone
from logging.handlers import RotatingFileHandler
from pathlib import Path
from urllib.parse import urlparse, urlunparse, parse_qsl, urlencode, urljoin, quote

import requests
from requests.adapters import HTTPAdapter
from bs4 import BeautifulSoup, NavigableString

APP_NAME = "Udvash Class Grabber"
VERSION = "1.0"

try:
    APP_DIR = Path(__file__).resolve().parent
except NameError:
    APP_DIR = Path.cwd()
DEFAULT_OUT_REL = os.path.join("Udvash Project", "Udvash")


def _pick_data_dir() -> Path:
    cands = []
    if os.environ.get("UDVASH_DATA"):
        cands.append(Path(os.environ["UDVASH_DATA"]))
    try:
        cands.append(Path(__file__).resolve().parent / "udvash_data")
    except NameError:
        pass
    cands.append(Path.home() / ".udvash_grabber")
    for c in cands:
        try:
            c.mkdir(parents=True, exist_ok=True)
            t = c / ".w"
            t.write_text("x")
            t.unlink()
            return c
        except Exception:
            continue
    raise SystemExit("No writable folder for program data.")


DATA_DIR = _pick_data_dir()


def resolve_out_dir(val: str | None, base_dir: Path | None = None) -> Path:
    base = (base_dir or APP_DIR).resolve()
    s = (val or "").strip()
    if not s:
        return (base / DEFAULT_OUT_REL).resolve()
    raw = Path(os.path.expanduser(s))
    return (base / raw).resolve() if not raw.is_absolute() else raw


def portable_out_dir(val: str | None, base_dir: Path | None = None) -> str:
    s = (val or "").strip()
    if not s:
        return DEFAULT_OUT_REL
    base = (base_dir or APP_DIR).resolve()
    p = resolve_out_dir(s, base)
    try:
        return str(p.relative_to(base))
    except ValueError:
        return s


def resolve_stored_path(lp: str | None, out_dir: Path) -> Path | None:
    s = (lp or "").strip()
    if not s:
        return None
    p = Path(s)
    if not p.is_absolute():
        return out_dir / p
    if p.exists():
        return p
    norm = s.replace("\\", "/")
    for pat in (r"(?i)(?:^|/)udvash project/udvash/(.+)$", r"(?i)(?:^|/)udvash/(.+)$"):
        m = re.search(pat, norm)
        if m:
            cand = out_dir / m.group(1)
            if cand.exists():
                return cand
    return p


def to_stored_path(p: Path, out_dir: Path) -> str:
    try:
        return p.resolve().relative_to(out_dir.resolve()).as_posix()
    except (ValueError, OSError):
        return str(p)

DEFAULT_SUBJECTS = [("54", "Bangla"), ("55", "English"), ("60", "ICT"), ("70", "Biology"),
                    ("71", "Physics"), ("72", "Chemistry"), ("73", "Higher Mathematics")]
UNSORTED_SUBJECT = "Orientation & Guideline"
DEFAULT_USERNAME = os.environ.get("UDVASH_USER", "")
DEFAULT_PASSWORD = os.environ.get("UDVASH_PASS", "")
DEFAULT_USERNAME_2 = os.environ.get("UDVASH_USER_2", "")
DEFAULT_PASSWORD_2 = os.environ.get("UDVASH_PASS_2", "")
DEFAULT_ACCOUNTS = [
    {"username": DEFAULT_USERNAME, "password": DEFAULT_PASSWORD, "label": f"1st Year ({DEFAULT_USERNAME})", "enabled": True},
    {"username": DEFAULT_USERNAME_2, "password": DEFAULT_PASSWORD_2, "label": f"2nd Year ({DEFAULT_USERNAME_2})", "enabled": True},
]

POLITENESS = {"Fast (0.2-0.6 s)": (0.2, 0.6), "Normal (0.8-2 s)": (0.8, 2.0),
              "Careful (2-5 s)": (2.0, 5.0)}

CATBOX_API = "https://catbox.moe/user/api.php"
CATBOX_MAX_BYTES = 200 * 1024 * 1024
CATBOX_ALBUM_LIMIT = 500
DEFAULT_CATBOX_USERHASH = os.environ.get("UDVASH_CATBOX_HASH", "")
DEFAULT_CATBOX_ALBUM = os.environ.get("UDVASH_CATBOX_ALBUM", "tmi1je, yykgqr")
CATBOX_OVERFLOW_MAP = {"tmi1je": ["yykgqr"]}


def _parse_catbox_album_token(val: str) -> str:
    s = (val or "").strip()
    if not s:
        return ""
    if "://" in s or "catbox.moe" in s.lower():
        p = urlparse(s if "://" in s else "https://" + s).path.strip("/")
        parts = [x for x in p.split("/") if x]
        if len(parts) >= 2 and parts[-2].lower() == "c":
            return parts[-1]
        return parts[-1] if parts else ""
    return s.strip("/")


def _catbox_album_shorts(val: str) -> list[str]:
    out = []
    for tok in re.split(r"[,;\s]+", (val or "").strip()):
        s = _parse_catbox_album_token(tok)
        if s and s not in out:
            out.append(s)
    if len(out) == 1 and out[0] in CATBOX_OVERFLOW_MAP:
        for nxt in CATBOX_OVERFLOW_MAP[out[0]]:
            if nxt not in out:
                out.append(nxt)
    return out


def _catbox_album_short(val: str) -> str:
    shorts = _catbox_album_shorts(val)
    return shorts[0] if shorts else ""


def _catbox_filename(url: str) -> str:
    return (urlparse((url or "").strip()).path or "").rsplit("/", 1)[-1]


def _parse_github_repo(raw: str) -> tuple[str, str] | None:
    s = (raw or "").strip().rstrip("/")
    if not s:
        return None
    m = re.match(r"^(?:https?://)?(?:www\.)?github\.com/([A-Za-z0-9_.-]+)/([A-Za-z0-9_.-]+?)(?:\.git)?(?:/.*)?$", s, re.I)
    if m:
        return m.group(1), m.group(2)
    m = re.match(r"^([A-Za-z0-9_.-]+)/([A-Za-z0-9_.-]+?)(?:\.git)?$", s)
    if m:
        return m.group(1), m.group(2)
    return None

VIDEO_MODES = {
    "both": "Raw MP4  +  YouTube link",
    "mp4": "Raw MP4 only",
    "youtube": "YouTube link only (no video files - tiny)",
}

LAYOUTS = {
    "subject_class": ("By subject, one folder per class",
                      "{subject}/{date} - {title}", "{asset}"),
    "subject_chapter_class": ("By subject > chapter, one folder per class",
                              "{subject}/{chapter}/{date} - {title}", "{asset}"),
    "subject_flat": ("By subject, flat files with sortable names",
                     "{subject}", "{date} - {title} - {asset}"),
    "type_subject": ("Videos/ and Notes/ trees, then subject",
                     "{kind_folder}/{subject}", "{date} - {title} - {asset}"),
    "course_subject_class": ("By course > subject, one folder per class",
                             "{course}/{subject}/{date} - {title}", "{asset}"),
    "custom": ("Custom (use the two boxes below)", "", ""),
}


# --------------------------------------------------------------------------- config
SECRET_CONFIG_KEYS = frozenset({
    "username",
    "password",
    "username_2",
    "password_2",
    "cookie_header",
    "catbox_userhash",
    "ga_measurement_id",
    "github_token",
    "proxy",
})


@dataclass
class Config:
    base_url: str = "https://online.udvash-unmesh.com"
    username: str = DEFAULT_USERNAME
    password: str = DEFAULT_PASSWORD
    username_2: str = DEFAULT_USERNAME_2
    password_2: str = DEFAULT_PASSWORD_2
    enable_acc_1: bool = True
    enable_acc_2: bool = True
    use_cookie_login: bool = False
    cookie_header: str = ""
    remember_password: bool = True
    auto_relogin: bool = True
    max_relogins_per_hour: int = 6
    # scan
    subject_ids: list = field(default_factory=lambda: [s for s, _ in DEFAULT_SUBJECTS])
    course_id: str = "0"
    lecture_type: str = "0"
    languages: list = field(default_factory=lambda: ["Bn"])
    crosscheck_all: bool = True
    # endpoints / parameter names (change here if the site ever changes)
    login_path: str = "/Account/Login"
    past_classes_path: str = "/Routine/PastClasses"
    list_endpoint: str = "/Routine/LoadCalssRoutineAjax"
    p_course: str = "courseId"
    p_subject: str = "subjectId"
    p_lecture: str = "lectureType"
    p_page: str = "pageNumber"
    p_search: str = "searchKeyword"
    max_pages: int = 400
    # download
    out_dir: str = DEFAULT_OUT_REL
    layout: str = "subject_class"
    custom_dir: str = "{subject}/{date} - {title}"
    custom_file: str = "{asset}"
    video_mode: str = "both"             # both = MP4 + YouTube link | mp4 = MP4 only | youtube = YouTube link only | none
    want_mp4: bool = True
    want_youtube: bool = True
    want_notes: bool = True
    quality: str = "720"                 # highest | lowest | all | 1080 | 720 | 480 | 360
    write_info: bool = True
    workers: int = 1
    speed_limit_kbps: int = 0
    delay_min: float = 0.8
    delay_max: float = 2.0
    retries: int = 5
    connect_timeout: int = 20
    read_timeout: int = 60
    verify_files: bool = True
    existing: str = "skip"               # skip | verify | overwrite
    min_free_gb: float = 2.0
    window_enabled: bool = False
    window_start: str = "01:00"
    window_end: str = "07:00"
    after_finish: str = "none"           # none | quit | shutdown
    # catbox proxy hosting
    catbox_userhash: str = DEFAULT_CATBOX_USERHASH
    catbox_album: str = DEFAULT_CATBOX_ALBUM
    catbox_notes: bool = True
    catbox_videos: bool = False
    catbox_auto_upload: bool = False
    catbox_verify_existing: bool = False
    skip_proxied: bool = True
    cloud_only: bool = False
    ga_measurement_id: str = field(default_factory=lambda: os.environ.get("UDVASH_GA_ID", ""))
    # github auto-update (optional)
    github_repo: str = ""
    github_branch: str = "main"
    github_path: str = "index.html"
    github_token: str = ""
    github_auto_push: bool = False
    # network
    user_agent: str = ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
                       "(KHTML, like Gecko) Chrome/124.0.0.0 Safari/537.36")
    proxy: str = ""
    verify_ssl: bool = True
    send_referer_to_storage: bool = True

    def out_path(self, base_dir: Path | None = None) -> Path:
        return resolve_out_dir(self.out_dir, base_dir)

    @staticmethod
    def _resolve_config_paths(path: Path | None = None) -> tuple[Path, Path, Path, Path]:
        data_dir = Path(path).resolve().parent if path else DATA_DIR.resolve()
        base_dir = APP_DIR.resolve()
        public_path = base_dir / "config.json"
        secrets_path = data_dir / "secrets.json"
        legacy_path = data_dir / "config.json"
        return base_dir, public_path, secrets_path, legacy_path

    @classmethod
    def load(cls, path: Path | None = None) -> "Config":
        base_dir, public_path, secrets_path, legacy_path = cls._resolve_config_paths(path)
        cfg = cls()
        known = {f.name for f in fields(cls)}
        data = {}

        def _read_json(p: Path) -> dict:
            try:
                raw = json.loads(p.read_text(encoding="utf-8"))
                return raw if isinstance(raw, dict) else {}
            except FileNotFoundError:
                return {}
            except Exception as e:  # corrupt config must never stop the program
                logging.getLogger("udvash").warning("Ignoring unreadable %s: %s", p.name, e)
                return {}

        pub_data = _read_json(public_path)
        for k, v in pub_data.items():
            if k in known and k not in SECRET_CONFIG_KEYS:
                setattr(cfg, k, v)
                data[k] = v

        sec_data = _read_json(secrets_path)
        if legacy_path != public_path and legacy_path.exists():
            leg_data = _read_json(legacy_path)
            if not pub_data:
                for k, v in leg_data.items():
                    if k in known and k not in SECRET_CONFIG_KEYS:
                        setattr(cfg, k, v)
                        data[k] = v
            if not sec_data:
                for k, v in leg_data.items():
                    if k in known and k in SECRET_CONFIG_KEYS:
                        setattr(cfg, k, v)
                        data[k] = v

        for k, v in sec_data.items():
            if k in known and k in SECRET_CONFIG_KEYS:
                setattr(cfg, k, v)
                data[k] = v

        cfg.subject_ids = [str(s) for s in (cfg.subject_ids or []) if str(s) not in ("", "0", "-1")] or [s for s, _ in DEFAULT_SUBJECTS]
        cfg.username = cfg.username or os.environ.get("UDVASH_USER", "").strip() or DEFAULT_USERNAME
        cfg.password = cfg.password or os.environ.get("UDVASH_PASS", "") or DEFAULT_PASSWORD
        cfg.username_2 = cfg.username_2 or os.environ.get("UDVASH_USER_2", "").strip() or DEFAULT_USERNAME_2
        cfg.password_2 = cfg.password_2 or os.environ.get("UDVASH_PASS_2", "") or DEFAULT_PASSWORD_2
        cfg.catbox_userhash = cfg.catbox_userhash or os.environ.get("UDVASH_CATBOX_HASH", "").strip() or DEFAULT_CATBOX_USERHASH
        cfg.ga_measurement_id = (cfg.ga_measurement_id or "").strip() or os.environ.get("UDVASH_GA_ID", "").strip()
        cfg.github_token = (cfg.github_token or "").strip() or os.environ.get("UDVASH_GITHUB_TOKEN", "").strip()
        if os.environ.get("UDVASH_CATBOX_ALBUM", "").strip():
            cfg.catbox_album = os.environ["UDVASH_CATBOX_ALBUM"].strip()
        if "want_mp4" not in data:
            cfg.want_mp4 = cfg.video_mode in ("both", "mp4")
        if "want_youtube" not in data:
            cfg.want_youtube = cfg.video_mode in ("both", "youtube")
        local_out = base_dir / DEFAULT_OUT_REL
        raw_out = (cfg.out_dir or "").strip()
        if not raw_out or (raw_out == str(Path.home() / "Udvash") and not Path(raw_out).exists()):
            cfg.out_dir = DEFAULT_OUT_REL
        else:
            p_out = Path(os.path.expanduser(raw_out))
            if p_out.is_absolute():
                try:
                    cfg.out_dir = str(p_out.resolve().relative_to(base_dir.resolve()))
                except ValueError:
                    if not p_out.exists() and local_out.exists():
                        cfg.out_dir = DEFAULT_OUT_REL
        if _catbox_album_shorts(cfg.catbox_album) == ["tmi1je", "yykgqr"] and "yykgqr" not in (cfg.catbox_album or ""):
            cfg.catbox_album = "tmi1je, yykgqr"
        return cfg

    def save(self, path: Path | None = None) -> None:
        base_dir, public_path, secrets_path, legacy_path = self._resolve_config_paths(path)
        secrets_path.parent.mkdir(parents=True, exist_ok=True)
        d = asdict(self)
        d["out_dir"] = portable_out_dir(self.out_dir, base_dir)
        pub = {k: v for k, v in d.items() if k not in SECRET_CONFIG_KEYS}
        sec = {k: v for k, v in d.items() if k in SECRET_CONFIG_KEYS}
        if not self.remember_password:
            sec["password"] = ""
            sec["password_2"] = ""
            sec["github_token"] = ""
        # Write public non-secret config to APP_DIR/config.json (fallback to data_dir if unwritable)
        try:
            tmp_pub = public_path.with_suffix(".tmp")
            tmp_pub.write_text(json.dumps(pub, indent=2, ensure_ascii=False), encoding="utf-8")
            os.replace(tmp_pub, public_path)
        except OSError:
            tmp_leg = legacy_path.with_suffix(".tmp")
            tmp_leg.write_text(json.dumps(pub, indent=2, ensure_ascii=False), encoding="utf-8")
            os.replace(tmp_leg, legacy_path)
        # Write private secrets to DATA_DIR/secrets.json (never tracked in git)
        tmp_sec = secrets_path.with_suffix(".tmp")
        tmp_sec.write_text(json.dumps(sec, indent=2, ensure_ascii=False), encoding="utf-8")
        os.replace(tmp_sec, secrets_path)

    def all_accounts(self) -> list[tuple[str, str, str]]:
        out = []
        if (self.username or "").strip():
            out.append((self.username.strip(), self.password, f"1st Year ({self.username.strip()})"))
        if (self.username_2 or "").strip() and self.username_2.strip() != self.username.strip():
            out.append((self.username_2.strip(), self.password_2, f"2nd Year ({self.username_2.strip()})"))
        return out

    def active_accounts(self) -> list[tuple[str, str, str]]:
        out = []
        if self.enable_acc_1 and (self.username or "").strip():
            out.append((self.username.strip(), self.password, f"1st Year ({self.username.strip()})"))
        if self.enable_acc_2 and (self.username_2 or "").strip() and self.username_2.strip() != self.username.strip():
            out.append((self.username_2.strip(), self.password_2, f"2nd Year ({self.username_2.strip()})"))
        return out

    def password_for(self, user: str) -> str:
        u = (user or "").strip()
        if u and u == (self.username_2 or "").strip():
            return self.password_2
        return self.password

    def account_label(self, user: str) -> str:
        u = (user or "").strip()
        if u and u == (self.username_2 or DEFAULT_USERNAME_2).strip():
            return f"2nd Year ({u})"
        u1 = u or (self.username or DEFAULT_USERNAME).strip()
        return f"1st Year ({u1})"

    @property
    def base(self) -> str:
        return self.base_url.rstrip("/")


# --------------------------------------------------------------------------- errors / control
class Cancelled(Exception):
    pass


class PortalError(Exception):
    pass


class AuthError(PortalError):
    pass


class ExpiredURL(Exception):
    pass


class FatalAsset(Exception):
    pass


class DiskFull(Exception):
    pass


def in_time_window(cfg: Config, now: datetime | None = None) -> bool:
    if not cfg.window_enabled:
        return True
    try:
        sh, sm = map(int, cfg.window_start.split(":"))
        eh, em = map(int, cfg.window_end.split(":"))
    except Exception:
        return True
    now = now or datetime.now()
    cur, s, e = now.hour * 60 + now.minute, sh * 60 + sm, eh * 60 + em
    return (s <= cur < e) if s <= e else (cur >= s or cur < e)


class Control:
    """Pause / resume / stop shared by every worker thread."""

    def __init__(self, cfg: Config):
        self.cfg = cfg
        self.stop_ev = threading.Event()
        self.run_ev = threading.Event()
        self.run_ev.set()
        self.note = ""

    def reset(self):
        self.stop_ev.clear()
        self.run_ev.set()
        self.note = ""

    def stop(self):
        self.stop_ev.set()
        self.run_ev.set()

    def pause(self):
        self.run_ev.clear()

    def resume(self):
        self.run_ev.set()

    @property
    def paused(self) -> bool:
        return not self.run_ev.is_set()

    def check(self, window: bool = False):
        while True:
            if self.stop_ev.is_set():
                raise Cancelled()
            if not self.run_ev.is_set():
                self.note = "paused"
                self.run_ev.wait(0.4)
                continue
            if window and not in_time_window(self.cfg):
                self.note = f"waiting for time window {self.cfg.window_start}-{self.cfg.window_end}"
                self.stop_ev.wait(3)
                continue
            self.note = ""
            return

    def sleep(self, seconds: float, window: bool = False):
        end = time.time() + max(0.0, seconds)
        while True:
            self.check(window)
            rem = end - time.time()
            if rem <= 0:
                return
            self.stop_ev.wait(min(0.4, rem))


class TokenBucket:
    """Shared download speed limiter (reads the limit live from the config)."""

    def __init__(self, cfg: Config, ctl: Control):
        self.cfg, self.ctl = cfg, ctl
        self.lock = threading.Lock()
        self.next_t = time.time()

    def consume(self, n: int):
        rate = self.cfg.speed_limit_kbps * 1024
        if rate <= 0:
            return
        with self.lock:
            now = time.time()
            self.next_t = max(self.next_t, now) + n / rate
            wait = self.next_t - now - 0.5      # allow a half-second burst
        if wait > 0:
            self.ctl.sleep(wait)


# --------------------------------------------------------------------------- logging
log = logging.getLogger("udvash")


class QueueLogHandler(logging.Handler):
    def __init__(self, q: queue.Queue):
        super().__init__()
        self.q = q

    def emit(self, record):
        try:
            self.q.put(("log", record.levelno, self.format(record)))
        except Exception:
            pass


def setup_logging(events: queue.Queue | None = None, data_dir: Path = DATA_DIR, console: bool = False):
    log.setLevel(logging.DEBUG)
    for h in list(log.handlers):
        log.removeHandler(h)
    fmt = logging.Formatter("%(asctime)s  %(levelname)-7s %(message)s", "%H:%M:%S")
    fh = RotatingFileHandler(data_dir / "udvash_grabber.log", maxBytes=2_000_000, backupCount=3,
                             encoding="utf-8")
    fh.setFormatter(fmt)
    fh.setLevel(logging.DEBUG)
    log.addHandler(fh)
    if events is not None:
        qh = QueueLogHandler(events)
        qh.setFormatter(fmt)
        qh.setLevel(logging.INFO)
        log.addHandler(qh)
    if console:
        ch = logging.StreamHandler(sys.stdout)
        ch.setFormatter(fmt)
        ch.setLevel(logging.INFO)
        log.addHandler(ch)


# --------------------------------------------------------------------------- small utils
_BAD = re.compile(r'[<>:"/\\|?*\x00-\x1f]')
_RESERVED = {"CON", "PRN", "AUX", "NUL", *(f"COM{i}" for i in range(1, 10)),
             *(f"LPT{i}" for i in range(1, 10))}


def sanitize(s, maxlen: int = 100) -> str:
    """Safe file/folder name on Windows, macOS and Linux (keeps Bangla text)."""
    s = unicodedata.normalize("NFC", str(s or ""))
    s = _BAD.sub(" ", s)
    s = re.sub(r"\s+", " ", s).strip(" .")
    if s.upper().split(".")[0] in _RESERVED:
        s = "_" + s
    if len(s) > maxlen:
        s = s[:maxlen].rstrip(" .")
    return s or "_"


def human_size(n) -> str:
    n = float(n or 0)
    for u in ("B", "KB", "MB", "GB", "TB"):
        if n < 1024 or u == "TB":
            return f"{n:.0f} {u}" if u == "B" else f"{n:.1f} {u}"
        n /= 1024


def human_time(sec) -> str:
    if sec is None or sec != sec or sec < 0 or sec == float("inf"):
        return "--:--"
    sec = int(sec)
    h, r = divmod(sec, 3600)
    m, s = divmod(r, 60)
    return f"{h}:{m:02d}:{s:02d}" if h else f"{m:02d}:{s:02d}"


def now_iso() -> str:
    return datetime.now().isoformat(timespec="seconds")


def set_query(url: str, **kv) -> str:
    p = urlparse(url)
    q = parse_qsl(p.query, keep_blank_values=True)
    kv = {k: str(v) for k, v in kv.items()}
    out, seen = [], set()
    for k, v in q:
        if k in kv:
            if k not in seen:
                out.append((k, kv[k]))
                seen.add(k)
        else:
            out.append((k, v))
    for k, v in kv.items():
        if k not in seen:
            out.append((k, v))
    return urlunparse(p._replace(query=urlencode(out), fragment=""))


def qget(url: str, key: str, default: str = "") -> str:
    for k, v in parse_qsl(urlparse(url).query, keep_blank_values=True):
        if k.lower() == key.lower():
            return v
    return default


def signed_expiry(url: str):
    """Epoch seconds when a pre-signed (S3/R2) URL stops working, or None."""
    try:
        q = {k.lower(): v for k, v in parse_qsl(urlparse(url).query)}
        if "x-amz-date" in q and "x-amz-expires" in q:
            t = datetime.strptime(q["x-amz-date"], "%Y%m%dT%H%M%SZ").replace(tzinfo=timezone.utc)
            return t.timestamp() + int(q["x-amz-expires"])
        if "expires" in q and q["expires"].isdigit():
            return float(q["expires"])
    except Exception:
        pass
    return None


def url_key(url: str) -> str:
    p = urlparse(url)
    return f"{p.netloc}{p.path}"


def body(r: requests.Response) -> str:
    return r.content.decode("utf-8", errors="replace")


_MONTHS = {m: i for i, m in enumerate(
    ["jan", "feb", "mar", "apr", "may", "jun", "jul", "aug", "sep", "oct", "nov", "dec"], 1)}
_T = r"(\d{1,2}):(\d{2})\s*([AP]M)"
_RE_A = re.compile(r"(\d{1,2})\s+([A-Za-z]+)\.?,?\s+(\d{4}),?\s+" + _T + r"(?:\s*(?:to|-|–)\s*" + _T + ")?", re.I)
_RE_B = re.compile(r"([A-Za-z]+)\.?\s+(\d{1,2}),?\s+(\d{4}),?\s+" + _T + r"(?:\s*(?:to|-|–)\s*" + _T + ")?", re.I)


def _h24(h, ap):
    return int(h) % 12 + (12 if ap.upper() == "PM" else 0)


def parse_when(text: str):
    """'10 Jan, 2026 06:30 PM to 08:15 PM' or 'Mar 8, 2026, 3:30 PM to 5:15 PM' -> (start_iso, end_iso)."""
    text = text or ""
    try:
        m = _RE_A.search(text)
        if m:
            d, mon, y, h, mi, ap, h2, mi2, ap2 = m.groups()
        else:
            m = _RE_B.search(text)
            if not m:
                return "", ""
            mon, d, y, h, mi, ap, h2, mi2, ap2 = m.groups()
        mo = _MONTHS.get(mon[:3].lower())
        if not mo:
            return "", ""
        start = datetime(int(y), mo, int(d), _h24(h, ap), int(mi))
        end = ""
        if h2:
            e = datetime(int(y), mo, int(d), _h24(h2, ap2), int(mi2))
            if e < start:
                e = e + timedelta(days=1)
            end = e.isoformat(timespec="minutes")
        return start.isoformat(timespec="minutes"), end
    except Exception:
        return "", ""


def lecture_number(title: str):
    m = re.search(r"(?:lecture|class|lec)\s*[-:#]?\s*0*(\d+)\s*$", title or "", re.I)
    if not m:
        m = re.search(r"0*(\d+)\s*$", title or "")
    return int(m.group(1)) if m else None


_BN_DIGITS = str.maketrans("০১২৩৪৫৬৭৮৯", "0123456789")
_CH_EN_RE = re.compile(r"(?i)^(?:chapter|chap|ch)\s*[-:.]?\s*0*(\d+)\s*[-:.]?\s*(.*)$")
_CH_BN_RE = re.compile(r"^(?:অধ্যায়|অধ্যায়)\s*[-:.]?\s*([0-9০-৯]+)\s*[-:.]?\s*(.*)$")
_SPECIAL_CHAPTERS = (
    (re.compile(r"(?i)\bproblem\s+solving\s+class\b"), "Problem Solving Class"),
    (re.compile(r"(?i)\bguideline\s+seminar\b"), "Guideline Seminar"),
    (re.compile(r"(?i)\borientation\b"), "Orientation Class"),
    (re.compile(r"(?i)\b(?:question\s+)?solve\s+class\b"), "Question Solve Class"),
    (re.compile(r"(?i)\bmaster\s+class\b"), "Master Class"),
)


_LEC_CODE_ONLY_RE = re.compile(r"(?i)^[A-Za-z]{1,5}\s*[-:]?\s*\d+\s*$")
_LEC_CODE_LINE_RE = re.compile(r"(?i)^[A-Za-z]{1,5}\s*-\s*\d+\b\s*[-:–—.]?\s*(.+)$")


def _normalize_syllabus_lines(lines) -> list:
    cleaned = [re.sub(r"\s+", " ", (ln or "").replace("\xa0", " ")).strip() for ln in (lines or [])]
    cleaned = [ln for ln in cleaned if ln]
    merged, i = [], 0
    while i < len(cleaned):
        ln = cleaned[i]
        if len(ln) == 1 and ln.islower() and merged:
            merged[-1] = f"{merged[-1]}{ln}"
            i += 1
        elif ln.endswith(":") and len(ln) <= 30 and i + 1 < len(cleaned):
            merged.append(f"{ln} {cleaned[i + 1]}")
            i += 2
        else:
            merged.append(ln)
            i += 1
    return merged


def _match_numbered_chapter(ln: str):
    m = _CH_EN_RE.match(ln)
    if m:
        return m.group(2).strip(" -–—:.,;"), int(m.group(1))
    m = _CH_BN_RE.match(ln)
    if m:
        return m.group(2).strip(" -–—:.,;"), int(m.group(1).translate(_BN_DIGITS))
    return None


def _clean_chapter_name(s: str) -> str:
    return (s or "").strip().rstrip(" ,;:")


def chapter_of(syllabus_lines, title: str = ""):
    """(chapter_text, chapter_number|None) extracted from syllabus lines and title."""
    norm_lines = _normalize_syllabus_lines(syllabus_lines)
    for idx, ln in enumerate(norm_lines):
        hit = _match_numbered_chapter(ln)
        if hit:
            ch_name, ch_no = hit
            if not ch_name and idx + 1 < len(norm_lines):
                nxt = norm_lines[idx + 1]
                if not _LEC_CODE_ONLY_RE.match(nxt) and not _LEC_CODE_LINE_RE.match(nxt) and not _match_numbered_chapter(nxt):
                    ch_name = nxt
            return _clean_chapter_name(ch_name), ch_no
    for text in [title or ""] + norm_lines:
        for pat, label in _SPECIAL_CHAPTERS:
            if pat.search(text):
                return label, None
    code_fallback = ""
    title_fallback = ""
    t_low = (title or "").strip().lower()
    for ln in norm_lines:
        if _LEC_CODE_ONLY_RE.match(ln):
            continue
        mc = _LEC_CODE_LINE_RE.match(ln)
        if mc:
            rest = mc.group(1).strip()
            hit = _match_numbered_chapter(rest)
            if hit:
                return _clean_chapter_name(hit[0]), hit[1]
            if rest and not code_fallback:
                code_fallback = rest
            continue
        if ln.lower() == t_low:
            if not title_fallback:
                stripped = re.sub(r"(?i)\s*[-:#]?\s*0*\d+\s*$", "", ln).strip()
                if stripped:
                    title_fallback = stripped
            continue
        return _clean_chapter_name(ln), None
    if code_fallback:
        return _clean_chapter_name(code_fallback), None
    if title_fallback:
        return _clean_chapter_name(title_fallback), None
    return "", None


def slug(s: str) -> str:
    return re.sub(r"[^A-Za-z0-9]+", "_", s or "").strip("_").lower()


# --------------------------------------------------------------------------- SQLite store
SCHEMA = """
CREATE TABLE IF NOT EXISTS classes(
  routine_id INTEGER PRIMARY KEY, account TEXT DEFAULT '', course_id TEXT, program_id TEXT,
  subject_id TEXT, subject TEXT, subjects_json TEXT DEFAULT '[]',
  platform TEXT, title TEXT, syllabus TEXT, chapter TEXT, chapter_no INTEGER,
  date_text TEXT, start_iso TEXT, end_iso TEXT, lecture_no INTEGER,
  courses_json TEXT DEFAULT '[]', video_href TEXT, notes_href TEXT,
  resolved_at TEXT, resolve_error TEXT, resolved_langs TEXT DEFAULT '',
  first_seen TEXT, last_seen TEXT);
CREATE TABLE IF NOT EXISTS assets(
  id INTEGER PRIMARY KEY AUTOINCREMENT, routine_id INTEGER, key TEXT, kind TEXT,
  lang TEXT, idx INTEGER DEFAULT 1, label TEXT, res INTEGER DEFAULT 0, size_hint REAL,
  media_id TEXT, ext TEXT, signed_url TEXT, expires_at REAL,
  status TEXT DEFAULT 'pending', bytes_done INTEGER DEFAULT 0, bytes_total INTEGER DEFAULT 0,
  local_path TEXT, proxy_url TEXT DEFAULT '', proxy_album TEXT DEFAULT '', error TEXT, attempts INTEGER DEFAULT 0, updated_at TEXT,
  UNIQUE(routine_id, key));
CREATE INDEX IF NOT EXISTS ix_assets_rid ON assets(routine_id);
"""

CLASS_COLS = ["account", "course_id", "program_id", "subject_id", "subject", "subjects_json", "platform", "title",
              "syllabus", "chapter", "chapter_no", "date_text", "start_iso", "end_iso", "lecture_no",
              "courses_json", "video_href", "notes_href", "resolved_at", "resolve_error",
              "resolved_langs", "first_seen", "last_seen"]
ASSET_COLS = ["kind", "lang", "idx", "label", "res", "size_hint", "media_id", "ext", "signed_url",
              "expires_at", "status", "bytes_done", "bytes_total", "local_path", "proxy_url", "proxy_album",
              "error", "attempts", "updated_at"]


class Store:
    def __init__(self, path: Path):
        self.path = path
        self.lock = threading.RLock()
        self.db = sqlite3.connect(str(path), check_same_thread=False, timeout=30)
        self.db.row_factory = sqlite3.Row
        with self.lock:
            self.db.execute("PRAGMA journal_mode=WAL")
            self.db.execute("PRAGMA synchronous=NORMAL")
            self.db.executescript(SCHEMA)
            # anything left "downloading" by a crash simply becomes pending again
            self.db.execute("UPDATE assets SET status='pending' WHERE status='downloading'")
            self.db.commit()
        self._migrate()

    def _migrate(self):
        with self.lock:
            acols = {r["name"] for r in self.db.execute("PRAGMA table_info(assets)").fetchall()}
            added_asset_col = False
            if "proxy_url" not in acols:
                self.db.execute("ALTER TABLE assets ADD COLUMN proxy_url TEXT DEFAULT ''")
                added_asset_col = True
            if "proxy_album" not in acols:
                self.db.execute("ALTER TABLE assets ADD COLUMN proxy_album TEXT DEFAULT ''")
                added_asset_col = True
            if added_asset_col:
                self.db.commit()
            cols = {r["name"] for r in self.db.execute("PRAGMA table_info(classes)").fetchall()}
            if "account" not in cols:
                self.db.execute("ALTER TABLE classes ADD COLUMN account TEXT DEFAULT ''")
                self.db.commit()
            rows = self.db.execute(
                "SELECT routine_id, account, course_id, program_id, subject_id, subject, subjects_json, title, syllabus, chapter, chapter_no FROM classes"
            ).fetchall()
            changed = False
            for r in rows:
                upd = {}
                if not (r["account"] or "").strip():
                    upd["account"] = (DEFAULT_USERNAME_2
                                      if str(r["course_id"] or "") == "2769"
                                      else DEFAULT_USERNAME)
                sid = str(r["subject_id"] or "").strip()
                subj = (r["subject"] or "").strip()
                is_unsorted = sid in ("0", "-1", "") or subj.lower() in ("combined", "unsorted", "")
                if is_unsorted:
                    if sid != "0":
                        upd["subject_id"] = "0"
                    if subj != UNSORTED_SUBJECT:
                        upd["subject"] = UNSORTED_SUBJECT
                        subj = UNSORTED_SUBJECT
                try:
                    subs = json.loads(r["subjects_json"] or "[]")
                    if is_unsorted:
                        new_subs = [UNSORTED_SUBJECT]
                    else:
                        bad = {"combined", "unsorted", UNSORTED_SUBJECT.lower()}
                        new_subs = [s for s in subs if (s or "").strip().lower() not in bad]
                        if subj and subj not in new_subs:
                            new_subs.insert(0, subj)
                    if new_subs != subs:
                        upd["subjects_json"] = json.dumps(new_subs, ensure_ascii=False)
                except Exception:
                    pass
                syl_lines = _normalize_syllabus_lines((r["syllabus"] or "").splitlines())
                new_syl = "\n".join(syl_lines)
                ch, chn = chapter_of(syl_lines, r["title"] or "")
                if new_syl != (r["syllabus"] or ""):
                    upd["syllabus"] = new_syl
                if ch != (r["chapter"] or "") or chn != r["chapter_no"]:
                    upd["chapter"] = ch
                    upd["chapter_no"] = chn
                if upd:
                    sets = ",".join(f"{k}=?" for k in upd)
                    self.db.execute(f"UPDATE classes SET {sets} WHERE routine_id=?", list(upd.values()) + [r["routine_id"]])
                    changed = True
            if changed:
                self.db.commit()

    def close(self):
        with self.lock:
            self.db.commit()
            self.db.close()

    # -- classes
    def upsert_class(self, c: dict, subject_id: str, subject: str, account: str = ""):
        acct = (account or c.get("account") or "").strip()
        with self.lock:
            row = self.db.execute("SELECT * FROM classes WHERE routine_id=?", (c["routine_id"],)).fetchone()
            now = now_iso()
            if row is None:
                vals = {k: c.get(k) for k in CLASS_COLS if k in c}
                vals.update(account=acct, subject_id=subject_id, subject=subject,
                            subjects_json=json.dumps([subject], ensure_ascii=False),
                            first_seen=now, last_seen=now)
                for k in ("courses_json",):
                    if isinstance(vals.get(k), list):
                        vals[k] = json.dumps(vals[k], ensure_ascii=False)
                cols = ["routine_id"] + list(vals)
                self.db.execute(f"INSERT INTO classes({','.join(cols)}) VALUES({','.join('?' * len(cols))})",
                                [c["routine_id"]] + list(vals.values()))
            else:
                upd = {"last_seen": now}
                if acct:
                    upd["account"] = acct
                for k in ("course_id", "program_id", "platform", "title", "syllabus",
                          "date_text", "start_iso", "end_iso", "lecture_no",
                          "video_href", "notes_href"):
                    if c.get(k) not in (None, ""):
                        upd[k] = c[k]
                if c.get("chapter") not in (None, "") or c.get("chapter_no") is not None:
                    upd["chapter"] = c.get("chapter") or ""
                    upd["chapter_no"] = c.get("chapter_no")
                if c.get("courses_json"):
                    upd["courses_json"] = (json.dumps(c["courses_json"], ensure_ascii=False)
                                           if isinstance(c["courses_json"], list) else c["courses_json"])
                subs = json.loads(row["subjects_json"] or "[]")
                row_has_real = row["subject_id"] not in (None, "", "0", "-1")
                incoming_real = subject_id not in ("0", "-1", "")
                if incoming_real and (not row_has_real or row["subject_id"] == subject_id):
                    upd.update(subject_id=subject_id, subject=subject)
                if not row_has_real and incoming_real:
                    subs = [s for s in subs if (s or "").strip().lower() not in ("unsorted", UNSORTED_SUBJECT.lower())]
                if subject not in subs and not (not incoming_real and row_has_real):
                    subs.append(subject)
                upd["subjects_json"] = json.dumps(subs, ensure_ascii=False)
                sets = ",".join(f"{k}=?" for k in upd)
                self.db.execute(f"UPDATE classes SET {sets} WHERE routine_id=?", list(upd.values()) + [c["routine_id"]])
            self.db.commit()

    def update_class(self, rid: int, **kw):
        if not kw:
            return
        with self.lock:
            self.db.execute(f"UPDATE classes SET {','.join(k + '=?' for k in kw)} WHERE routine_id=?",
                            list(kw.values()) + [rid])
            self.db.commit()

    def get_class(self, rid: int):
        with self.lock:
            r = self.db.execute("SELECT * FROM classes WHERE routine_id=?", (rid,)).fetchone()
            return dict(r) if r else None

    def classes(self):
        with self.lock:
            rows = self.db.execute(
                "SELECT * FROM classes ORDER BY subject, COALESCE(start_iso,''), routine_id").fetchall()
            return [dict(r) for r in rows]

    def delete_all(self):
        with self.lock:
            self.db.executescript("DELETE FROM assets; DELETE FROM classes;")
            self.db.commit()

    # -- assets
    def upsert_asset(self, rid: int, key: str, **kw) -> int:
        with self.lock:
            row = self.db.execute("SELECT id FROM assets WHERE routine_id=? AND key=?", (rid, key)).fetchone()
            kw["updated_at"] = now_iso()
            if row is None:
                cols = ["routine_id", "key"] + list(kw)
                cur = self.db.execute(f"INSERT INTO assets({','.join(cols)}) VALUES({','.join('?' * len(cols))})",
                                      [rid, key] + list(kw.values()))
                aid = cur.lastrowid
            else:
                aid = row["id"]
                kw.pop("lang", None)                  # keep first-seen language
                self.db.execute(f"UPDATE assets SET {','.join(k + '=?' for k in kw)} WHERE id=?",
                                list(kw.values()) + [aid])
            self.db.commit()
            return aid

    def prune_assets(self, rid: int, keep_ids: set):
        if not keep_ids:
            return
        with self.lock:
            ph = ",".join("?" * len(keep_ids))
            self.db.execute(
                f"DELETE FROM assets WHERE routine_id=? AND status NOT IN ('done','downloading') AND COALESCE(proxy_url,'')='' AND id NOT IN ({ph})",
                [rid] + list(keep_ids))
            self.db.commit()

    def update_asset(self, aid: int, **kw):
        if not kw:
            return
        kw["updated_at"] = now_iso()
        with self.lock:
            self.db.execute(f"UPDATE assets SET {','.join(k + '=?' for k in kw)} WHERE id=?",
                            list(kw.values()) + [aid])
            self.db.commit()

    def assets(self, rid: int):
        with self.lock:
            return [dict(r) for r in self.db.execute(
                "SELECT * FROM assets WHERE routine_id=? ORDER BY kind DESC, idx, res DESC, id", (rid,))]

    def all_assets(self):
        with self.lock:
            return [dict(r) for r in self.db.execute("SELECT * FROM assets")]

    def asset(self, aid: int):
        with self.lock:
            r = self.db.execute("SELECT * FROM assets WHERE id=?", (aid,)).fetchone()
            return dict(r) if r else None

    def migrate_local_paths(self, out_dir: Path) -> int:
        out_res = out_dir.resolve()
        updates = []
        with self.lock:
            rows = self.db.execute(
                "SELECT id, local_path FROM assets WHERE local_path IS NOT NULL AND local_path != ''"
            ).fetchall()
            for r in rows:
                lp = r["local_path"]
                if not Path(lp).is_absolute():
                    continue
                rp = resolve_stored_path(lp, out_dir)
                if rp is None:
                    continue
                try:
                    rel = rp.resolve().relative_to(out_res).as_posix()
                except (ValueError, OSError):
                    continue
                if rel != lp:
                    updates.append((rel, r["id"]))
            if updates:
                self.db.executemany("UPDATE assets SET local_path=? WHERE id=?", updates)
                self.db.commit()
        return len(updates)


# --------------------------------------------------------------------------- HTML parsers
def _norm(s: str) -> str:
    return re.sub(r"\s+", " ", (s or "").replace("\xa0", " ")).strip()


def _soup(text: str) -> BeautifulSoup:
    return BeautifulSoup(text, "html.parser")


def parse_filters(text: str) -> dict:
    """Course / Subject / LectureType dropdowns of the Past Classes page."""
    soup = _soup(text)
    out = {}
    for key, ids in (("course", ("Course",)), ("subject", ("Subject",)), ("lecture", ("LectureType",))):
        sel = None
        for i in ids:
            sel = soup.find("select", id=i) or soup.find("select", attrs={"name": i})
            if sel:
                break
        opts = [(o.get("value", ""), _norm(o.get_text())) for o in sel.find_all("option")] if sel else []
        if key == "subject":
            opts = [(v, t) for v, t in opts if v != "-1" and t.lower() != "combined"]
        out[key] = opts
    return out


_BLOCK_TAGS = {"div", "p", "li", "h1", "h2", "h3", "h4", "h5", "h6", "tr", "blockquote", "section", "article"}


def _extract_syllabus(syl_box) -> list:
    if not syl_box:
        return []
    lines, buf = [], []

    def flush():
        s = _norm("".join(buf))
        buf.clear()
        if s:
            lines.append(s)

    def walk(node):
        if isinstance(node, NavigableString):
            buf.append(str(node))
            return
        name = getattr(node, "name", None)
        if not name:
            return
        name = name.lower()
        if name == "br":
            flush()
            return
        if name in _BLOCK_TAGS:
            flush()
            for ch in node.children:
                walk(ch)
            flush()
        else:
            for ch in node.children:
                walk(ch)

    walk(syl_box)
    flush()
    return _normalize_syllabus_lines(lines)


def _fallback_cards(soup):
    groups = {}
    for a in soup.find_all("a", href=True):
        m = re.search(r"routineid=(\d+)", a["href"], re.I)
        if m:
            groups.setdefault(m.group(1), []).append(a)
    cards = []
    for rid, anchors in groups.items():
        node = anchors[0]
        for _ in range(8):
            node = node.parent
            if node is None:
                break
            if re.search(r"date\s*&\s*time", node.get_text(" ", strip=True), re.I):
                ids = {re.search(r"routineid=(\d+)", x["href"], re.I).group(1)
                       for x in node.find_all("a", href=True) if re.search(r"routineid=(\d+)", x["href"], re.I)}
                if ids == {rid}:
                    cards.append(node)
                    break
    return cards


def _parse_card(card, base: str):
    anchors = [a for a in card.find_all("a", href=True) if re.search(r"routineid=\d+", a["href"], re.I)]
    if not anchors:
        return None
    first = urljoin(base + "/", anchors[0]["href"])
    try:
        rid = int(qget(first, "routineId"))
    except ValueError:
        return None
    video_href = notes_href = None
    for a in anchors:
        href = urljoin(base + "/", a["href"])
        if qget(href, "isNotes").lower() == "true":
            notes_href = notes_href or href
        else:
            video_href = video_href or href
    lines = [_norm(s) for s in card.stripped_strings if _norm(s)]
    t = card.select_one("h2, h3, .uu-routine-title")
    title = _norm(t.get_text()) if t else (lines[1] if len(lines) > 1 else (lines[0] if lines else ""))
    low = [x.lower() for x in lines]

    def find(pred):
        for i, x in enumerate(low):
            if pred(x):
                return i
        return -1

    si = find(lambda x: x == "syllabus")
    di = find(lambda x: x.startswith("date"))
    ci = find(lambda x: x == "course")
    stops = {_norm(a.get_text()).lower() for a in card.find_all("a")} | {"video", "notes"}
    syl = _extract_syllabus(card.select_one(".syllabus-content")) or \
          _normalize_syllabus_lines(lines[si + 1: di] if si >= 0 and di > si else [])
    date_text = lines[di + 1] if di >= 0 and di + 1 < len(lines) else ""
    if not _RE_A.search(date_text) and not _RE_B.search(date_text):
        m = _RE_A.search(" ".join(lines)) or _RE_B.search(" ".join(lines))
        date_text = m.group(0) if m else date_text
    courses = []
    if ci >= 0:
        for x in lines[ci + 1:]:
            if x.lower() in stops:
                break
            courses.append(x)
    platform_ = lines[0] if lines and lines[0] != title and len(lines[0]) < 30 else ""
    start, end = parse_when(date_text)
    ch, chn = chapter_of(syl, title)
    return dict(routine_id=rid, course_id=qget(first, "courseId"), program_id=qget(first, "studentProgramId"),
                platform=platform_, title=title, syllabus="\n".join(syl), chapter=ch, chapter_no=chn,
                date_text=date_text, start_iso=start, end_iso=end, lecture_no=lecture_number(title),
                courses_json=courses, video_href=video_href, notes_href=notes_href)


def parse_list_cards(text: str, base: str) -> list:
    soup = _soup(text)
    cards = soup.select(".uu-past-class-card") or _fallback_cards(soup)
    out, seen = [], set()
    for c in cards:
        d = _parse_card(c, base)
        if d and d["routine_id"] not in seen:
            seen.add(d["routine_id"])
            out.append(d)
    return out


_YT = re.compile(r"^[\w-]{11}$")


def _split_urls(s: str):
    return [u.strip() for u in re.split(r",(?=https?://)", s or "") if u.strip()]


def _csv(s: str):
    return [x.strip() for x in (s or "").split(",")]


def _res_from_url(u: str) -> int:
    m = re.search(r"[_/\-](\d{3,4})[pP](?:[_.\-]|$)", urlparse(u).path)
    return int(m.group(1)) if m else 0


def parse_class_page(text: str, page_url: str = "") -> dict:
    soup = _soup(text)
    t = soup.select_one("h5.card-title") or soup.select_one(".card-title")
    d = soup.select_one("h6.lectureNo")
    syl = _extract_syllabus(soup.select_one(".syllabus-content"))
    info = dict(title=_norm(t.get_text()) if t else "", date_text=_norm(d.get_text()) if d else "",
                syllabus=syl)
    videos, yts = [], []
    for n, li in enumerate(soup.select("li[data-all-video-source], li[data-youtube-video]"), 1):
        urls = _split_urls(li.get("data-all-video-source", ""))
        if li.get("data-ums-video", "").startswith("http"):
            urls.append(li["data-ums-video"])
        res = _csv(li.get("data-all-resolution", ""))
        size = _csv(li.get("data-all-size", ""))
        variants = []
        for i, u in enumerate(urls):
            try:
                r = int(float(res[i])) if i < len(res) and res[i] else _res_from_url(u)
            except ValueError:
                r = _res_from_url(u)
            try:
                sz = float(size[i]) if i < len(size) and size[i] else None
            except ValueError:
                sz = None
            variants.append(dict(url=u, res=r, size_mb=sz))
        try:
            idx = int(li.get("data-id") or n)
        except ValueError:
            idx = n
        yid = (li.get("data-youtube-video") or "").strip()
        if yid and _YT.match(yid) and yid not in yts:
            yts.append(yid)
        videos.append(dict(idx=idx, variants=variants, youtube=yid, media_id=li.get("data-mediaid", ""),
                           version=li.get("data-version", ""), primary=li.get("data-primary-video-source", "")))
    if not any(v["variants"] for v in videos):                         # fallback: any media URL in the page
        raw = htmllib.unescape(text)
        found, seen = [], set()
        for m in re.finditer(r"https?://[^\s\"'<>\\]+?\.(?:mp4|m3u8)(?:\?[^\s\"'<>\\]*)?", raw, re.I):
            k = url_key(m.group(0))
            if k not in seen:
                seen.add(k)
                found.append(dict(url=m.group(0), res=_res_from_url(m.group(0)), size_mb=None))
        if found:
            videos = [dict(idx=1, variants=found, youtube="", media_id="", version="", primary="")]
    for m in re.finditer(r"let\s+videoId\s*=\s*'([\w-]{11})'", text):
        if m.group(1) not in yts:
            yts.append(m.group(1))
    for m in re.finditer(r"youtube(?:-nocookie)?\.com/embed/([\w-]{11})", text):
        if m.group(1) not in yts:
            yts.append(m.group(1))
    ids = {}
    for k, el in (("routine", "ClassRoutineId"), ("lecture", "LectureId"), ("course", "CourseId"),
                  ("program", "StudentProgramId")):
        e = soup.find(id=el)
        ids[k] = e.get("value", "") if e else ""
    info.update(videos=videos, youtube_ids=yts, ids=ids)
    return info


_FD = re.compile(r"forceDownload\(\s*(['\"])(.*?)\1\s*,\s*(['\"])(.*?)\3\s*\)", re.S)


def parse_notes_page(text: str, page_url: str = "") -> list:
    soup = _soup(text)
    out, seen = [], set()

    def add(url, name, label):
        url = htmllib.unescape(url or "").strip()
        if not url:
            return
        k = url_key(url) if url.startswith("http") else url
        if k in seen:
            return
        seen.add(k)
        out.append(dict(url=url, name=name or "", label=label or "", signed=url.startswith("http")))

    for blk in soup.select(".note-content"):
        hs = [_norm(h.get_text()) for h in blk.select("h6")]
        label = next((h for h in hs if h), "")
        for a in blk.select("a[onclick*='forceDownload']"):
            m = _FD.search(a.get("onclick", ""))
            if m:
                add(m.group(2), m.group(4), label)
        for e in blk.select("embed[src], iframe[src], object[data]"):
            u = (e.get("src") or e.get("data") or "").split("#")[0]
            if ".pdf" in u.lower():
                add(u, "", label)
    if not out:                                                          # fallback: anywhere in the page
        for m in _FD.finditer(htmllib.unescape(text)):
            add(m.group(2), m.group(4), "")
        for m in re.finditer(r"https?://[^\s\"'<>\\]+?\.pdf(?:\?[^\s\"'<>\\#]*)?", htmllib.unescape(text), re.I):
            add(m.group(0), "", "")
    return out


# =========================================================================== PORTAL (session / login)
class Portal:
    """All traffic to the Udvash portal goes through here: rate limiting, retries, logout detection,
    automatic re-login (multi-account aware), cookie import and raw-page debug dumps."""

    def __init__(self, eng: "Engine"):
        self.e = eng
        self.cfg: Config = eng.cfg
        self.ctl: Control = eng.ctl
        self._sessions: dict[str, requests.Session] = {}
        self.logged_in_users: set[str] = set()
        self.last_login_by_user: dict[str, float] = {}
        self.relogins_by_user: dict[str, deque] = {}
        self.active_user = (self.cfg.username or DEFAULT_USERNAME).strip()
        self.s = self._get_session(self.active_user)
        self.password = self.cfg.password or DEFAULT_PASSWORD
        self.login_lock = threading.RLock()
        self.rate_lock = threading.Lock()
        self.next_ok = 0.0
        self.relogins: deque = deque()
        self.last_login = 0.0
        self.logged_in = False
        self.auth_ok = threading.Event()
        self.interactive = False
        self.filters: dict = {}
        self._dumps = 0
        self.apply_net()

    def _new_session(self) -> requests.Session:
        s = requests.Session()
        ad = HTTPAdapter(pool_connections=8, pool_maxsize=16)
        s.mount("https://", ad)
        s.mount("http://", ad)
        s.headers.update({"User-Agent": self.cfg.user_agent, "Accept-Language": "en-US,en;q=0.9"})
        s.verify = self.cfg.verify_ssl
        s.proxies = ({"http": self.cfg.proxy, "https": self.cfg.proxy} if self.cfg.proxy else {})
        return s

    def _get_session(self, user: str | None = None) -> requests.Session:
        u = (user or self.active_user or self.cfg.username or DEFAULT_USERNAME).strip()
        if u not in self._sessions:
            self._sessions[u] = self._new_session()
        return self._sessions[u]

    def switch_user(self, user: str | None = None) -> str:
        u = (user or self.cfg.username or DEFAULT_USERNAME).strip()
        self.active_user = u
        self.s = self._get_session(u)
        self.password = self.cfg.password_for(u)
        self.logged_in = u in self.logged_in_users
        return u

    # -- plumbing
    def apply_net(self):
        proxies = ({"http": self.cfg.proxy, "https": self.cfg.proxy} if self.cfg.proxy else {})
        for s in self._sessions.values():
            s.headers.update({"User-Agent": self.cfg.user_agent, "Accept-Language": "en-US,en;q=0.9"})
            s.verify = self.cfg.verify_ssl
            s.proxies = proxies

    def _tmo(self):
        return (self.cfg.connect_timeout, self.cfg.read_timeout)

    def _raw(self, method, url, *, user: str | None = None, **kw):
        kw.setdefault("timeout", self._tmo())
        sess = self._get_session(user)
        try:
            return sess.request(method, url, **kw)
        except requests.RequestException as ex:
            raise PortalError(f"network error: {ex}") from ex

    def _wait_rate(self):
        with self.rate_lock:
            now = time.time()
            wait = max(0.0, self.next_ok - now)
            lo, hi = sorted((max(0.0, self.cfg.delay_min), max(0.0, self.cfg.delay_max)))
            self.next_ok = max(now, self.next_ok) + random.uniform(lo, hi)
        if wait:
            self.ctl.sleep(wait)

    def _backoff(self, attempt, why, delay=None):
        d = delay if delay is not None else min(60.0, 2 ** attempt + random.random() * 2)
        log.warning("%s - retrying in %.0fs (attempt %d/%d)", why, d, attempt, self.cfg.retries)
        self.ctl.sleep(d)

    def dump_debug(self, name: str, text: str):
        if self._dumps >= 6:
            return None
        self._dumps += 1
        d = self.e.data_dir / "debug"
        d.mkdir(exist_ok=True)
        p = d / f"{datetime.now():%Y%m%d_%H%M%S}_{sanitize(name, 40)}.html"
        p.write_text(text, encoding="utf-8")
        log.warning("Saved the raw page so it can be inspected: %s", p)
        return p

    # -- logout detection
    def logged_out(self, r: requests.Response) -> bool:
        hdr = r.headers.get("X-Responded-JSON")
        if hdr:
            try:
                if int(json.loads(hdr).get("status", 0)) == 401:
                    return True
            except Exception:
                pass
        if r.status_code == 401:
            return True
        if self.cfg.login_path.lower() in urlparse(r.url).path.lower():
            return True
        if "html" in r.headers.get("Content-Type", "").lower():
            head = r.content[:300000].decode("utf-8", errors="ignore")
            if re.search(r"""id=["']loginForm["']""", head):
                return True
        return False

    # -- requests
    def request(self, method: str, url: str, *, ajax: bool = False, user: str | None = None, **kw) -> requests.Response:
        cfg = self.cfg
        u = (user or self.active_user or cfg.username or DEFAULT_USERNAME).strip()
        headers = dict(kw.pop("headers", {}) or {})
        ref = cfg.base + cfg.past_classes_path
        if ajax:
            headers.setdefault("X-Requested-With", "XMLHttpRequest")
            headers.setdefault("Accept", "*/*")
            headers.setdefault("Origin", cfg.base)
        else:
            headers.setdefault("Accept", "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8")
        headers.setdefault("Referer", ref)
        attempt = relog = 0
        while True:
            self.ctl.check()
            self._wait_rate()
            try:
                r = self._get_session(u).request(method, url, headers=headers, timeout=self._tmo(), **kw)
            except requests.RequestException as ex:
                attempt += 1
                if attempt > cfg.retries:
                    raise PortalError(f"network error: {ex}") from ex
                self._backoff(attempt, f"Network problem ({type(ex).__name__})")
                continue
            if r.status_code in (429, 500, 502, 503, 504):
                attempt += 1
                if attempt > cfg.retries:
                    raise PortalError(f"HTTP {r.status_code} from {urlparse(url).path}")
                ra = r.headers.get("Retry-After", "")
                self._backoff(attempt, f"HTTP {r.status_code}", float(ra) if ra.isdigit() else None)
                continue
            if self.logged_out(r):
                relog += 1
                if relog > 3:
                    raise AuthError(f"Still logged out right after logging in again ({u}).")
                self._relogin(u)
                continue
            return r

    # -- login
    def set_credentials(self, user: str | None = None, password: str | None = None):
        if user is not None:
            u = user.strip()
            if u == (self.cfg.username_2 or "").strip():
                if password is not None:
                    self.cfg.password_2 = password
            else:
                self.cfg.username = u
                if password is not None:
                    self.password = password
                    self.cfg.password = password
        elif password is not None:
            self.password = password
            self.cfg.password = password

    @staticmethod
    def _form_errors(text: str) -> str:
        soup = _soup(text)
        msgs = [_norm(e.get_text()) for e in soup.select(
            ".text-danger, .field-validation-error, .validation-summary-errors, .alert-danger, "
            ".alert-error, #errorMessage, .error-message, .invalid-feedback")]
        return " | ".join(dict.fromkeys(m for m in msgs if m))[:300]

    def _verify_session(self, user: str | None = None):
        u = (user or self.active_user or self.cfg.username).strip()
        r = self._raw("GET", self.cfg.base + self.cfg.past_classes_path, user=u)
        if r.status_code != 200 or self.logged_out(r):
            return None
        self.filters = parse_filters(body(r))
        return self.filters

    def _mark_logged_in(self, user: str | None = None):
        u = (user or self.active_user or self.cfg.username).strip()
        self.logged_in_users.add(u)
        now = time.time()
        self.last_login_by_user[u] = now
        self.logged_in = True
        self.last_login = now
        self.auth_ok.set()
        self.save_session(u)

    def is_logged_in(self, user: str | None = None) -> bool:
        if user is None:
            return bool(self.logged_in_users) or self.logged_in
        return user.strip() in self.logged_in_users

    def _session_file(self, user: str) -> Path:
        return self.e.data_dir / f"session_{sanitize(user, 40)}.json"

    def login(self, username: str | None = None, password: str | None = None):
        cfg = self.cfg
        user = (username if username is not None else self.active_user or cfg.username).strip()
        pw = password if password is not None else cfg.password_for(user)
        if not user or not pw:
            raise AuthError("Enter your registration number and password first.")
        with self.login_lock:
            self.ctl.check()
            self.switch_user(user)
            sess = self._get_session(user)
            sess.cookies.clear()
            login_url = cfg.base + cfg.login_path
            r = self._raw("GET", login_url, user=user)
            text = body(r)
            soup = _soup(text)
            form = soup.select_one("form#loginForm")
            if form is None:
                for f in soup.find_all("form"):
                    if f.find("input", attrs={"type": "password"}):
                        form = f
                        break
            if form is None:
                if self._verify_session(user):                      # already logged in somehow
                    self._mark_logged_in(user)
                    return
                self.dump_debug("login_page_no_form", text)
                raise AuthError("Could not find the login form on the login page (raw page saved in the debug folder).")
            data, user_field, pass_field, cands = {}, None, None, []
            for el in form.find_all(["input", "select", "textarea"]):
                name = el.get("name")
                if not name:
                    continue
                typ = (el.get("type") or "text").lower() if el.name == "input" else el.name
                if typ in ("submit", "button", "image", "reset", "file"):
                    continue
                if typ in ("checkbox", "radio"):
                    if el.has_attr("checked"):
                        data[name] = el.get("value", "on")
                    continue
                if typ == "password":
                    pass_field = name
                    data[name] = ""
                    continue
                if typ == "hidden":
                    data[name] = el.get("value", "")
                    continue
                if el.name == "select":
                    opt = el.find("option", selected=True) or el.find("option")
                    data[name] = opt.get("value", "") if opt else ""
                    continue
                data[name] = el.get("value", "")
                cands.append((name, el))
            for name, el in cands:
                hint = " ".join([name, el.get("id", ""), el.get("placeholder", "")]).lower()
                if re.search(r"reg|user|login|roll|mobile|phone|\bid\b", hint) and "captcha" not in hint:
                    user_field = name
                    break
            if user_field is None and cands:
                user_field = cands[0][0]
            if not user_field or not pass_field:
                self.dump_debug("login_form_fields", text)
                raise AuthError("Login form has no recognisable user/password fields (page saved in debug folder). "
                                "Use the 'browser cookies' option instead.")
            data[user_field], data[pass_field] = user, pw
            btn = form.find(["button", "input"], attrs={"type": "submit"})
            if btn is not None and btn.get("name"):
                data[btn["name"]] = btn.get("value", "")
            if any("captcha" in k.lower() for k in data) or form.select(".g-recaptcha"):
                log.warning("The login form seems to contain a CAPTCHA - if login fails, use the browser-cookie option.")
            action = urljoin(r.url, form.get("action") or r.url)
            log.info("Logging in as %s ...", user)
            r2 = self._raw((form.get("method") or "post").upper(), action, user=user, data=data,
                           headers={"Referer": r.url, "Origin": cfg.base})
            t2 = body(r2)
            if self.logged_out(r2):
                err = self._form_errors(t2)
                self.dump_debug("login_failed", t2)
                raise AuthError(f"Login failed ({user})" + (f": {err}" if err else " (wrong number/password, or CAPTCHA?)"))
            if not self._verify_session(user):
                self.dump_debug("login_unverified", t2)
                raise AuthError(f"Login request was accepted ({user}) but the session is not valid "
                                f"(server said: {t2[:120]!r}). Try the browser-cookie option.")
            self._mark_logged_in(user)
            log.info("Logged in (%s).", user)

    def import_cookies(self, text: str, user: str | None = None):
        text = (text or "").strip()
        if not text:
            raise AuthError("Paste your cookies first.")
        u = (user or self.cfg.username).strip()
        pairs = {}
        if text.startswith("["):                                           # JSON export from a cookie extension
            for c in json.loads(text):
                pairs[c["name"]] = c["value"]
        else:
            text = re.sub(r"(?i)^cookie:\s*", "", text)
            for part in re.split(r";|\n", text):
                if "=" in part:
                    k, v = part.strip().split("=", 1)
                elif "\t" in part:
                    k, v = part.strip().split("\t")[:2]
                else:
                    continue
                pairs[k.strip()] = v.strip()
        if not pairs:
            raise AuthError("Could not read any cookies from that text.")
        host = urlparse(self.cfg.base).hostname
        self.switch_user(u)
        sess = self._get_session(u)
        sess.cookies.clear()
        for k, v in pairs.items():
            sess.cookies.set(k, v, domain=host, path="/")
        if not self._verify_session(u):
            raise AuthError("Those cookies are not a logged-in session (expired or from another device login).")
        self._mark_logged_in(u)
        log.info("Session accepted from pasted cookies (%s, %d cookies).", u, len(pairs))

    def save_session(self, user: str | None = None):
        u = (user or self.active_user or self.cfg.username).strip()
        try:
            data = json.dumps(requests.utils.dict_from_cookiejar(self._get_session(u).cookies))
            p = self._session_file(u)
            p.write_text(data, encoding="utf-8")
            try:
                os.chmod(p, 0o600)
            except Exception:
                pass
            if u == (self.cfg.username or "").strip():
                p0 = self.e.data_dir / "session.json"
                p0.write_text(data, encoding="utf-8")
        except Exception as ex:
            log.debug("could not save session: %s", ex)

    def load_session(self, user: str | None = None) -> bool:
        """Reuse the last session if it is still valid (avoids kicking your browser off the account)."""
        u = (user or self.cfg.username).strip()
        sess = self._get_session(u)
        try:
            cands = [self._session_file(u)]
            if u == (self.cfg.username or "").strip():
                cands.append(self.e.data_dir / "session.json")
            p = next((x for x in cands if x.exists()), None)
            if p is None:
                return False
            host = urlparse(self.cfg.base).hostname
            sess.cookies.clear()
            for k, v in json.loads(p.read_text(encoding="utf-8")).items():
                sess.cookies.set(k, v, domain=host, path="/")
            if self._verify_session(u):
                self._mark_logged_in(u)
                return True
        except Exception as ex:
            log.debug("saved session unusable (%s): %s", u, ex)
        sess.cookies.clear()
        return False

    def ensure_session(self, user: str | None = None):
        u = (user or self.active_user or self.cfg.username).strip()
        with self.login_lock:
            self.switch_user(u)
            if u in self.logged_in_users and self._verify_session(u):
                return
            if self.load_session(u):
                log.info("Re-using the saved session (%s).", u)
                return
            if self.cfg.use_cookie_login and self.cfg.cookie_header and u == (self.cfg.username or "").strip():
                self.import_cookies(self.cfg.cookie_header, u)
            else:
                self.login(u, self.cfg.password_for(u))

    def logout(self, user: str | None = None):
        targets = [user.strip()] if user else list(self._sessions) or [u for u, _, _ in self.cfg.all_accounts()]
        for u in targets:
            self.logged_in_users.discard(u)
            self._get_session(u).cookies.clear()
            for p in ([self._session_file(u)] + ([self.e.data_dir / "session.json"] if u == self.cfg.username else [])):
                try:
                    p.unlink()
                except Exception:
                    pass
        if not user:
            self.logged_in = False
            self.auth_ok.clear()

    def _relogin(self, user: str | None = None):
        u = (user or self.active_user or self.cfg.username).strip()
        msg = None
        with self.login_lock:
            last = self.last_login_by_user.get(u, 0.0)
            if u in self.logged_in_users and time.time() - last < 10:
                return                                           # another thread just logged in
            self.logged_in_users.discard(u)
            if u == self.active_user:
                self.logged_in = False
            self.auth_ok.clear()
            cfg = self.cfg
            now = time.time()
            dq = self.relogins_by_user.setdefault(u, deque())
            while dq and now - dq[0] > 3600:
                dq.popleft()
            pw = cfg.password_for(u)
            can_auto = bool(cfg.auto_relogin and not (cfg.use_cookie_login and u == cfg.username) and u and pw)
            if can_auto and len(dq) >= cfg.max_relogins_per_hour:
                can_auto = False
                msg = (f"Logged out %d times in the last hour ({u}) - the account is probably being used on another "
                       "device (only one session is allowed). Close the other session, then log in again."
                       % len(dq))
            if can_auto:
                dq.append(now)
                log.warning("Session expired / logged out (%s) - logging in again ...", u)
                self.login(u, pw)
                return
            msg = msg or f"You were logged out ({u}). Log in again (or paste fresh cookies) to continue."
        self._need_user(msg)

    def _need_user(self, msg: str):
        if not self.interactive:
            raise AuthError(msg)
        log.error(msg)
        self.e.emit("need_login", msg)
        while not self.auth_ok.wait(0.5):                        # wait (outside the lock) for the GUI login
            self.ctl.check()


# =========================================================================== SCANNER
def ext_of(url: str, default: str) -> str:
    e = Path(urlparse(url).path).suffix.lower().lstrip(".")
    return e if 1 <= len(e) <= 5 else default


class Scanner:
    def __init__(self, eng: "Engine"):
        self.e = eng

    def account_for_class(self, cls: dict) -> str:
        acct = (cls.get("account") or "").strip()
        if acct:
            return acct
        if str(cls.get("course_id") or "") == "2769":
            return self.e.cfg.username_2 or DEFAULT_USERNAME_2
        return self.e.cfg.username or DEFAULT_USERNAME

    def load_filters(self, user: str | None = None) -> dict:
        e = self.e
        u = (user or e.portal.active_user or e.cfg.username or DEFAULT_USERNAME).strip()
        r = e.portal.request("GET", e.cfg.base + e.cfg.past_classes_path, user=u)
        f = parse_filters(body(r))
        if not f.get("subject"):
            e.portal.dump_debug("pastclasses_no_filters", body(r))
        else:
            found_subs = {v: t for v, t in f["subject"] if v not in ("", "0", "-1") and t.lower() != "combined"}
            if found_subs:
                merged = dict(e.subject_names)
                merged.update(found_subs)
                e.subject_names = merged
        e.filters = f
        return f

    def _list_page(self, subject_id: str, page: int, user: str | None = None) -> list:
        e, cfg = self.e, self.e.cfg
        data = {cfg.p_course: cfg.course_id or "0", cfg.p_subject: subject_id,
                cfg.p_lecture: cfg.lecture_type or "0", cfg.p_page: str(page), cfg.p_search: ""}
        r = e.portal.request("POST", cfg.base + cfg.list_endpoint, ajax=True, user=user, data=data)
        if r.status_code != 200:
            raise PortalError(f"List request returned HTTP {r.status_code}")
        text = body(r)
        cards = parse_list_cards(text, cfg.base)
        if not cards and page == 0 and len(text.strip()) > 400:
            e.portal.dump_debug(f"list_subject{subject_id}_page0_unparsed", text)
        return cards

    def scan_lists(self, subjects: list, crosscheck: bool | None = None, progress=None) -> dict:
        """subjects: [(id, name), ...]. Walks every page of every enabled account until a page brings nothing new."""
        e, cfg = self.e, self.e.cfg
        crosscheck = cfg.crosscheck_all if crosscheck is None else crosscheck
        accts = cfg.active_accounts()
        if not accts:
            raise PortalError("Enable at least one account on the Connect tab first.")
        before = {c["routine_id"] for c in e.store.classes()}
        per_subject, found = {}, set()
        acct_passes = []
        for user, _pw, label in accts:
            e.portal.ensure_session(user)
            f = self.load_filters(user)
            avail = {v for v, _ in f.get("subject", []) if v not in ("", "0", "-1")}
            sub_list = [(sid, sname) for sid, sname in subjects if not avail or sid in avail]
            passes = list(sub_list) + ([("0", UNSORTED_SUBJECT)] if crosscheck else [])
            for sid, sname in passes:
                acct_passes.append((user, label, sid, sname))
        total_passes = len(acct_passes)
        multi = len(accts) > 1
        for si, (user, label, sid, sname) in enumerate(acct_passes):
            ids, page = set(), 0
            while page < cfg.max_pages:
                e.ctl.check()
                cards = self._list_page(sid, page, user=user)
                if not cards and sid == "0" and page == 0:
                    cards = self._list_page("", 0, user=user)     # some servers want '' for "all subjects"
                if not cards:
                    break
                fresh = [c for c in cards if c["routine_id"] not in ids]
                if not fresh:
                    log.warning("%s: page %d repeats earlier results - stopping this subject.", sname, page)
                    break
                for c in fresh:
                    ids.add(c["routine_id"])
                    e.store.upsert_class(c, sid, sname, account=user)
                page += 1
                if progress:
                    prefix = f"[{user}] " if multi else ""
                    progress(si, total_passes, f"{prefix}{sname}: {len(ids)} classes (page {page})")
            per_subject[sname] = per_subject.get(sname, 0) + len(ids)
            found |= ids
            log.info("[%s] %-20s %3d classes", user, sname, len(ids))
            e.emit("library_dirty")
        unsorted = len([c for c in e.store.classes() if c["subject"] == UNSORTED_SUBJECT and c["routine_id"] in found])
        if crosscheck and unsorted:
            log.warning("%d classes appear only under 'All subjects' - filed under '%s'.", unsorted, UNSORTED_SUBJECT)
        if progress:
            progress(total_passes, max(1, total_passes), "List scan finished")
        return dict(per_subject=per_subject, total=len(found), new=len(found - before), unsorted=unsorted)

    @staticmethod
    def _href(cls: dict, cfg: Config) -> str:
        return (f"{cfg.base}/Routine/ClassDetails?courseId={cls.get('course_id') or 0}&routineId={cls['routine_id']}"
                f"&studentProgramId={cls.get('program_id') or 0}&filterCourseId=0&filterSubjectId={cls.get('subject_id') or 0}"
                f"&filterLectureType=0&filterSearchKeyword=&filter=&ln=Bn&isNotes=false&videoId=1")

    def resolve_class(self, rid: int, langs=None) -> dict:
        """Open the class page (+ notes page) for each language and record every video / YouTube / PDF."""
        e, cfg = self.e, self.e.cfg
        cls = e.store.get_class(rid)
        if not cls:
            raise PortalError(f"class {rid} is not in the library")
        acct = self.account_for_class(cls)
        e.portal.ensure_session(acct)
        langs = list(langs or cfg.languages or ["Bn"])
        base_v = cls.get("video_href") or cls.get("notes_href") or self._href(cls, cfg)
        n_assets = n_videos = n_notes = 0
        seen_aids = set()

        def fetch_lang(lang: str):
            nonlocal n_assets, n_videos, n_notes
            vurl = set_query(base_v, ln=lang, isNotes="false", videoId="1")
            r = e.portal.request("GET", vurl, user=acct)
            if r.status_code != 200:
                raise PortalError(f"class page returned HTTP {r.status_code}")
            text = body(r)
            page = parse_class_page(text, vurl)
            upd = {}
            if page["title"]:
                upd["title"] = page["title"]
            if page["date_text"]:
                s, en = parse_when(page["date_text"])
                upd["date_text"] = page["date_text"]
                if s:
                    upd["start_iso"] = s
                if en:
                    upd["end_iso"] = en
            if page["syllabus"]:
                upd["syllabus"] = "\n".join(page["syllabus"])
                ch, chn = chapter_of(page["syllabus"], upd.get("title") or cls.get("title") or "")
                if ch or chn is not None:
                    upd["chapter"] = ch
                    upd["chapter_no"] = chn
            if upd:
                e.store.update_class(rid, **upd)
                cls.update(upd)
            for v in page["videos"]:
                for var in v["variants"]:
                    seen_aids.add(e.store.upsert_asset(
                        rid, url_key(var["url"]), kind="video", lang=lang, idx=v["idx"],
                        label=f"{var['res']}p" if var["res"] else "video", res=var["res"],
                        size_hint=var["size_mb"], media_id=v["media_id"], ext=ext_of(var["url"], "mp4"),
                        signed_url=var["url"], expires_at=signed_expiry(var["url"])))
                    n_assets += 1
                    n_videos += 1
            for yid in page["youtube_ids"]:
                seen_aids.add(e.store.upsert_asset(rid, "yt:" + yid, kind="youtube", lang=lang, idx=1, label="YouTube",
                                     ext="url", signed_url="https://www.youtube.com/watch?v=" + yid,
                                     expires_at=None))
                n_assets += 1
                n_videos += 1
            nurl = set_query(vurl, isNotes="true", videoId="")
            notes = []
            for attempt in range(2):
                nr = e.portal.request("GET", nurl, user=acct)
                notes = parse_notes_page(body(nr), nurl)
                if any(n["signed"] for n in notes) or not notes:
                    break
                log.debug("note link not signed yet, retrying once")
                e.ctl.sleep(2)
            for i, n in enumerate(notes, 1):
                if not n["signed"]:
                    log.warning("Class %s: note link is not a full URL (%s) - skipped.", rid, n["url"][:60])
                    continue
                seen_aids.add(e.store.upsert_asset(rid, url_key(n["url"]), kind="note", lang=lang, idx=i,
                                     label=n["label"] or n["name"], ext=ext_of(n["url"], "pdf"),
                                     signed_url=n["url"], expires_at=signed_expiry(n["url"])))
                n_assets += 1
                n_notes += 1
            if n_assets == 0 and lang == langs[0]:
                e.portal.dump_debug(f"class{rid}_no_assets", text)

        for lang in langs:
            fetch_lang(lang)
        if "Bn" not in langs and (n_videos == 0 or (cfg.want_notes and n_notes == 0)):
            fetch_lang("Bn")
        if seen_aids:
            e.store.prune_assets(rid, seen_aids)
        e.store.update_class(rid, resolved_at=now_iso(),
                             resolved_langs=",".join(dict.fromkeys(list(langs) + list(cfg.languages or ["Bn"]))),
                             resolve_error=None if n_assets else "no downloadable content found on the page")
        return dict(assets=n_assets)

    def unread_rids(self, rids) -> list[int]:
        e = self.e
        want = set(e.cfg.languages or ["Bn"])
        todo = []
        for rid in rids:
            c = e.store.get_class(rid)
            if not c:
                continue
            have = set(filter(None, (c.get("resolved_langs") or "").split(",")))
            if not c.get("resolved_at") or not want <= have:
                todo.append(rid)
        return todo

    def resolve(self, rids, force: bool = False, progress=None) -> dict:
        e = self.e
        if force:
            todo = [rid for rid in rids if e.store.get_class(rid)]
        else:
            todo = self.unread_rids(rids)
        ok = bad = 0
        for i, rid in enumerate(todo, 1):
            e.ctl.check()
            c = e.store.get_class(rid)
            try:
                self.resolve_class(rid)
                ok += 1
            except (Cancelled, AuthError):
                raise
            except Exception as ex:
                bad += 1
                e.store.update_class(rid, resolve_error=str(ex)[:300])
                log.error("Could not read class %s (%s): %s", rid, c.get("title"), ex)
            if progress:
                progress(i, len(todo), f"{c.get('subject')}: {c.get('title')}")
            if i % 5 == 0 or i == len(todo):
                e.emit("library_dirty")
        e.emit("library_dirty")
        return dict(checked=len(todo), ok=ok, failed=bad)


# =========================================================================== PLANNER (folders & names)
def pick_quality(vids: list, q: str) -> list:
    if q == "all":
        return list(vids)
    groups = {}
    for v in vids:
        groups.setdefault((v["lang"], v["idx"]), []).append(v)
    out = []
    for g in groups.values():
        g = sorted(g, key=lambda v: v["res"] or 0)
        if q == "lowest":
            out.append(g[0])
        elif q == "highest" or not q.isdigit():
            out.append(g[-1])
        else:
            target = int(q)
            exact = [v for v in g if v["res"] == target]
            below = [v for v in g if 0 < (v["res"] or 0) < target]
            above = [v for v in g if (v["res"] or 0) > target]
            out.append(exact[0] if exact else below[-1] if below else above[0] if above else g[-1])
    return out


def select_assets(cfg: Config, assets: list) -> list:
    """What the current 'What to save' settings want for one class."""
    langs = {l.lower() for l in (cfg.languages or ["Bn"])}
    all_vids = [a for a in assets if a["kind"] == "video"]
    all_notes = [a for a in assets if a["kind"] == "note"]
    vids = [a for a in all_vids if (a["lang"] or "").lower() in langs] or all_vids
    notes = [a for a in all_notes if (a["lang"] or "").lower() in langs] or all_notes
    yts = [a for a in assets if a["kind"] == "youtube"]
    out = []
    if cfg.want_notes:
        out += notes
    if cfg.want_mp4:
        out += pick_quality(vids, cfg.quality)
    if cfg.want_youtube:
        out += yts                                   # a YouTube "download" only writes a tiny link file
    return out


_PAPER_1_RE = re.compile(r"(?i)\b(?:1st\s+paper|first\s+paper)\b|প্রথম\s+পত্র|১ম\s+পত্র")
_PAPER_2_RE = re.compile(r"(?i)\b(?:2nd\s+paper|second\s+paper)\b|দ্বিতীয়\s+পত্র|দ্বিতীয়\s+পত্র|২য়\s+পত্র|২য়\s+পত্র")
_EXERCISE_CH_RE = re.compile(r"(?i)\bExercise\s*[-:–—]?\s*(\d{1,2})(?:\.\d+)?\b")


def _paper_of(c: dict) -> str:
    txt = f"{c.get('title') or ''}\n{c.get('syllabus') or ''}"
    if _PAPER_1_RE.search(txt):
        return "1st"
    if _PAPER_2_RE.search(txt):
        return "2nd"
    return ""


def _class_cohort(c: dict) -> str:
    return str(c.get("account") or c.get("course_id") or "").strip()


def chapter_labels(classes: list) -> dict:
    """Uniform chapter folder names, e.g. 'Chapter 02 - Qualitative Chemistry Introduction'."""
    def key(subject, paper, name):
        s = "".join(ch for ch in (name or "")
                    if ch.isalnum() or unicodedata.category(ch).startswith(("L", "N", "M")))
        return subject, paper, s.lower()
    by_key, names, by_lec = {}, {}, {}
    for c in classes:
        paper = _paper_of(c)
        cohort = _class_cohort(c)
        cno = c.get("chapter_no")
        ch = _norm(c.get("chapter") or "")
        if cno is not None and ch:
            by_key.setdefault(key(c["subject"], paper, ch), cno)
            by_key.setdefault(key(c["subject"], "", ch), cno)
        if cno is not None:
            names.setdefault((c["subject"], paper, cno), {})
            if ch and not _CH_EN_RE.match(ch) and not _CH_BN_RE.match(ch):
                names[(c["subject"], paper, cno)][ch] = names[(c["subject"], paper, cno)].get(ch, 0) + 1
            if c.get("lecture_no") is not None:
                by_lec[(c["subject"], cohort, paper, c["lecture_no"])] = cno
    out = {}
    for c in classes:
        paper = _paper_of(c)
        cohort = _class_cohort(c)
        no, name = c.get("chapter_no"), _norm(c.get("chapter") or "")
        if no is None and name:
            no = by_key.get(key(c["subject"], paper, name)) or by_key.get(key(c["subject"], "", name))
        if no is None and "regular class" in (c.get("title") or "").lower():
            ex_m = _EXERCISE_CH_RE.search(f"{name}\n{c.get('syllabus') or ''}")
            if ex_m:
                ex_no = int(ex_m.group(1))
                if (c["subject"], paper, ex_no) in names:
                    no = ex_no
            if no is None and c.get("lecture_no") is not None:
                lec = c["lecture_no"]
                prev_no = by_lec.get((c["subject"], cohort, paper, lec - 1))
                next_no = by_lec.get((c["subject"], cohort, paper, lec + 1))
                if prev_no is not None and prev_no == next_no:
                    no = prev_no
        if no is None:
            out[c["routine_id"]] = name if name else "General"
            continue
        pool = names.get((c["subject"], paper, no)) or {"": 1}
        cn = max(pool.items(), key=lambda kv: (kv[1], len(kv[0])))[0]
        out[c["routine_id"]] = f"Chapter {no:02d} - {cn}" if cn else f"Chapter {no:02d}"
    return out


def chapter_extra_lines(c: dict, chap_label: str) -> list[str]:
    """Return syllabus lines not already duplicated by chap_label or title."""
    syl_lines = _normalize_syllabus_lines((c.get("syllabus") or "").splitlines())
    chap_low = _clean_chapter_name(chap_label).lower()
    raw_ch_low = _clean_chapter_name(c.get("chapter") or "").lower()
    title_low = _norm(c.get("title") or "").lower()
    has_ch_no = c.get("chapter_no") is not None or chap_label.startswith("Chapter ")
    out, skip_next_name = [], False
    for ln in syl_lines:
        if skip_next_name:
            skip_next_name = False
            if raw_ch_low and _clean_chapter_name(ln).lower() == raw_ch_low:
                continue
        if has_ch_no:
            hit = _match_numbered_chapter(ln)
            if hit:
                if not hit[0]:
                    skip_next_name = True
                continue
        ln_clean = _clean_chapter_name(ln).lower()
        if ln_clean == chap_low or ln.lower() == title_low:
            continue
        if has_ch_no and raw_ch_low and ln_clean == raw_ch_low:
            continue
        out.append(ln)
    return out


def chapter_with_syllabus(c: dict, chap_label: str) -> str:
    """Format chapter label followed immediately by all remaining syllabus lines."""
    extra = chapter_extra_lines(c, chap_label)
    return f"{chap_label} — {' · '.join(extra)}" if extra else chap_label


_KIND_FOLDER = {"video": "Videos", "note": "Notes", "youtube": "YouTube", "info": "Info"}


class Planner:
    def __init__(self, cfg: Config, base_dir: Path | None = None):
        self.cfg = cfg
        self.base_dir = base_dir
        self.used: dict = {}

    def templates(self):
        if self.cfg.layout == "custom":
            return self.cfg.custom_dir, self.cfg.custom_file
        _, d, f = LAYOUTS.get(self.cfg.layout, LAYOUTS["subject_class"])
        return d, f

    @staticmethod
    def ctx_for(assets: list) -> dict:
        v = [a for a in assets if a["kind"] == "video"]
        return dict(n_idx=len({a["idx"] for a in v}), n_lang=len({a["lang"] for a in v}),
                    n_res=len({(a["lang"], a["idx"], a["res"]) for a in v}))

    @staticmethod
    def stem(a: dict, ctx: dict, same: dict) -> str:
        k = a["kind"]
        if k == "video":
            s = "video" + (str(a["idx"]) if ctx["n_idx"] > 1 else "")
            if a.get("res"):
                s += f"_{a['res']}p"
            if ctx["n_lang"] > 1:
                s += f"_{(a['lang'] or '').lower()}"
        elif k == "note":
            lab = slug(re.sub(r"(?i)\bversion\b", "", a.get("label") or ""))
            s = "note" + (f"_{lab}" if lab else "")
        elif k == "youtube":
            s = "youtube"
        else:
            s = k
        n = same.get(s, 0)
        same[s] = n + 1
        return s if n == 0 else f"{s}_{n + 1}"

    def tokens(self, cls: dict, a: dict, stem: str, chapter: str, max_title: int) -> dict:
        try:
            dt = datetime.fromisoformat(cls["start_iso"]) if cls.get("start_iso") else None
        except ValueError:
            dt = None
        no = cls.get("lecture_no")
        courses = json.loads(cls.get("courses_json") or "[]")
        return {
            "subject": sanitize(cls.get("subject") or UNSORTED_SUBJECT, 60),
            "course": sanitize(courses[0] if courses else "Course", 60),
            "chapter": sanitize(chapter or "General", 80),
            "date": dt.strftime("%Y-%m-%d") if dt else "undated",
            "time": dt.strftime("%H%M") if dt else "",
            "year": dt.strftime("%Y") if dt else "", "month": dt.strftime("%m") if dt else "",
            "month_name": dt.strftime("%B") if dt else "",
            "title": sanitize(cls.get("title") or f"class {cls['routine_id']}", max_title),
            "lecture": f"L{no:03d}" if no is not None else "", "lecture_no": f"{no:03d}" if no is not None else "",
            "routine_id": str(cls["routine_id"]), "asset": stem, "kind": a["kind"],
            "kind_folder": _KIND_FOLDER.get(a["kind"], "Other"),
            "lang": (a.get("lang") or "").lower(), "quality": f"{a['res']}p" if a.get("res") else "",
            "platform": sanitize(cls.get("platform") or "", 30),
        }

    @staticmethod
    def _fill(tpl: str, tok: dict) -> str:
        s = re.sub(r"\{(\w+)\}", lambda m: tok.get(m.group(1), ""), tpl)
        s = re.sub(r"(\s-\s+){2,}", " - ", s)
        return re.sub(r"^[\s-]+|[\s-]+$", "", s) if "/" not in s else s

    def dest(self, cls: dict, a: dict, ctx: dict, same: dict, chapter: str) -> Path:
        cfg = self.cfg
        dtpl, ftpl = self.templates()
        stem = self.stem(a, ctx, same)
        ext = a.get("ext") or {"video": "mp4", "note": "pdf", "info": "txt"}.get(a["kind"], "bin")
        root = cfg.out_path(self.base_dir)
        for max_title in (110, 80, 60, 40, 25):
            tok = self.tokens(cls, a, stem, chapter, max_title)
            parts = [sanitize(self._fill(p, tok), 120) for p in self._fill(dtpl, tok).split("/") if p.strip()]
            fname = sanitize(self._fill(ftpl or "{asset}", tok), 150)
            p = root.joinpath(*parts) / f"{fname}.{ext}"
            if len(str(p)) < 235 or os.name != "nt":
                break
        return self._unique(p, cls["routine_id"], ftpl)

    def _unique(self, p: Path, rid: int, ftpl: str) -> Path:
        k = str(p).lower()
        owner = self.used.get(k)
        if owner is not None and owner != rid:
            if "{title}" in (ftpl or ""):
                p = p.with_name(f"{p.stem} [{rid}]{p.suffix}")
            else:
                p = p.parent.with_name(f"{p.parent.name} [{rid}]") / p.name
            k = str(p).lower()
        self.used[k] = rid
        return p


# =========================================================================== VERIFY / HELPERS
def verify_file(path: Path, kind: str, expected: int = 0) -> bool:
    try:
        size = path.stat().st_size
        if size <= 0 or (expected and size != expected):
            return False
        with open(path, "rb") as f:
            head = f.read(16)
            suf = path.suffix.lower()
            if suf == ".pdf" or kind == "note":
                if not head.startswith(b"%PDF"):
                    return False
                f.seek(max(0, size - 2048))
                return b"%%EOF" in f.read(2048)
        if suf in (".mp4", ".m4v", ".mov") and kind == "video":
            return head[4:8] in (b"ftyp", b"moov", b"free", b"mdat", b"wide", b"skip")
        return True
    except OSError:
        return False


def winpath(p: Path) -> str:
    s = str(p)
    if os.name == "nt" and len(s) > 240 and not s.startswith("\\\\?\\"):
        return "\\\\?\\" + os.path.abspath(s)
    return s


def _total_from_range(h: str | None):
    m = re.search(r"/(\d+)\s*$", h or "")
    return int(m.group(1)) if m else None


def _file_sha256(path: Path | str | None) -> str | None:
    if not path:
        return None
    p = Path(path)
    try:
        if not p.exists() or p.stat().st_size <= 0:
            return None
        h = hashlib.sha256()
        with open(winpath(p), "rb") as f:
            for chunk in iter(lambda: f.read(1 << 16), b""):
                h.update(chunk)
        return h.hexdigest()
    except OSError:
        return None


# =========================================================================== DOWNLOAD MANAGER
class DownloadManager:
    def __init__(self, eng: "Engine"):
        self.e = eng
        self.lock = threading.Lock()
        self.album_lock = threading.Lock()
        self.active: dict = {}
        self.totals = self._zero()
        self.samples: deque = deque()
        self.running = False
        self.fatal: Exception | None = None
        self.bucket = TokenBucket(eng.cfg, eng.ctl)
        self._item_est: dict[int, int] = {}
        self._item_done: dict[int, int] = {}
        self._unknown_notes: set[int] = set()
        self._measured_notes: list[int] = []
        self._upload_q: queue.Queue | None = None
        self._upload_thread: threading.Thread | None = None
        self._upload_aid_lock = threading.Lock()
        self._uploading_aids: set[int] = set()
        self._auto_upload_queued: set[int] = set()
        self._auto_upload_consec_fail: int = 0
        self._auto_upload_tripped: bool = False
        self._draining_catbox: bool = False
        self._album_files_cache: dict[str, set[str]] = {}
        self._album_full_shorts: set[str] = set()
        self.catbox_stop_ev = threading.Event()
        self._manual_catbox_running = False
        self.http = requests.Session()
        ad = HTTPAdapter(pool_connections=8, pool_maxsize=16)
        self.http.mount("https://", ad)
        self.http.mount("http://", ad)
        self.catbox_http = requests.Session()
        cb_ad = HTTPAdapter(pool_connections=8, pool_maxsize=16)
        self.catbox_http.mount("https://", cb_ad)
        self.catbox_http.mount("http://", cb_ad)
        self._logged_catbox_proxy = ""
        self.apply_net()

    @staticmethod
    def _zero():
        return dict(files=0, done=0, failed=0, skipped=0, bytes_total=0, bytes_done=0,
                    catbox_queued=0, catbox_uploaded=0, catbox_failed=0, catbox_skipped=0, t0=None)

    def apply_net(self):
        cfg = self.e.cfg
        self.http.headers.update({"User-Agent": cfg.user_agent, "Accept-Encoding": "identity"})
        if cfg.send_referer_to_storage:
            self.http.headers["Referer"] = cfg.base + "/"
        else:
            self.http.headers.pop("Referer", None)
        self.http.verify = cfg.verify_ssl
        self.http.proxies = ({"http": cfg.proxy, "https": cfg.proxy} if cfg.proxy else {})

        # Dedicated Catbox session: honors UDVASH_CATBOX_PROXY env var without affecting Udvash portal/R2 traffic
        self.catbox_http.headers.update({"User-Agent": cfg.user_agent, "Accept-Encoding": "identity"})
        self.catbox_http.headers.pop("Referer", None)
        self.catbox_http.verify = cfg.verify_ssl
        cb_env_proxy = (os.environ.get("UDVASH_CATBOX_PROXY") or "").strip()
        cb_proxy = cb_env_proxy or cfg.proxy
        self.catbox_http.proxies = ({"http": cb_proxy, "https": cb_proxy} if cb_proxy else {})
        if cb_env_proxy and self._logged_catbox_proxy != cb_env_proxy:
            self._logged_catbox_proxy = cb_env_proxy
            p_disp = urlparse(cb_env_proxy)
            safe_disp = f"{p_disp.scheme}://{p_disp.hostname}:{p_disp.port}" if p_disp.hostname else "configured"
            log.info("☁ Catbox requests routed via UDVASH_CATBOX_PROXY (%s)", safe_disp)

    # -- planning
    def plan(self, rids):
        e = self.e
        allc = e.store.classes()
        byid = {c["routine_id"]: c for c in allc}
        chap = chapter_labels(allc)
        planner = Planner(e.cfg, e.base_dir)
        jobs = []
        for rid in rids:
            cls = byid.get(rid)
            if not cls:
                continue
            assets = e.store.assets(rid)
            sel = select_assets(e.cfg, assets)
            ctx = Planner.ctx_for(sel)
            same: dict = {}
            items = []
            for a in sel:
                rp = e.asset_path(a)
                planned = planner.dest(cls, a, ctx, same, chap[rid])
                if a["status"] == "done" and rp and rp.exists():
                    planner.used[str(rp).lower()] = rid
                    items.append((a, rp))
                else:
                    if planned.exists():
                        planner.used[str(planned).lower()] = rid
                    items.append((a, planned))
            jobs.append(dict(cls=cls, items=items, ctx=ctx, chapter=chap[rid], same=same))
        return jobs, planner

    def resolve_local_path(self, a: dict, cls: dict | None = None, dest: Path | None = None) -> Path | None:
        """Return existing local_path, or self-heal from current out_dir planned path if moved."""
        p = self.e.asset_path(a)
        if p and p.exists() and p.stat().st_size > 0:
            return p
        if dest is not None and dest.exists() and dest.stat().st_size > 0:
            rel = self.e.store_path(dest)
            self.e.store.update_asset(a["id"], local_path=rel)
            a["local_path"] = rel
            return dest
        rid = a.get("routine_id")
        if cls is None and rid:
            cls = self.e.store.get_class(rid)
        if cls is not None and rid:
            allc = self.e.store.classes()
            chap = chapter_labels(allc).get(rid, "Misc")
            planner = Planner(self.e.cfg, self.e.base_dir)
            assets = self.e.store.assets(rid)
            ctx = Planner.ctx_for(assets)
            same: dict = {}
            for x in assets:
                d = planner.dest(cls, x, ctx, same, chap)
                if x["id"] == a["id"]:
                    if d.exists() and d.stat().st_size > 0:
                        rel = self.e.store_path(d)
                        self.e.store.update_asset(a["id"], local_path=rel)
                        a["local_path"] = rel
                        return d
                    if dest is None:
                        dest = d
                    break
        return p if p is not None else dest

    @staticmethod
    def _default_item_est(a: dict) -> int:
        if a["kind"] == "youtube":
            return 0
        if a.get("bytes_total"):
            return int(a["bytes_total"])
        if a.get("size_hint"):
            return int(float(a["size_hint"]) * 1_000_000)
        return 8_000_000 if a["kind"] == "note" else 150_000_000

    def _is_proxied_skip(self, a: dict) -> bool:
        cfg = self.e.cfg
        if cfg.existing == "overwrite":
            return False
        if not (cfg.skip_proxied or cfg.cloud_only):
            return False
        if a["kind"] not in ("note", "video"):
            return False
        return (a.get("proxy_url") or "").strip().startswith(("https://", "http://"))

    def summarize(self, jobs) -> dict:
        n = size = skip = 0
        for j in jobs:
            for a, dest in j["items"]:
                if self._is_proxied_skip(a) or (self.e.cfg.cloud_only and a["kind"] == "youtube"):
                    skip += 1
                    continue
                p = self.resolve_local_path(a, cls=j["cls"], dest=dest)
                if a["status"] == "done" and p and p.exists() and self.e.cfg.existing != "overwrite":
                    skip += 1
                    continue
                n += 1
                size += self._default_item_est(a)
        try:
            out = self.e.out_dir()
            out.mkdir(parents=True, exist_ok=True)
            free = shutil.disk_usage(out).free
        except Exception:
            free = 0
        return dict(files=n, bytes=size, skipped=skip, free=free, classes=len(jobs))

    def _drop_item_est(self, aid: int):
        with self.lock:
            self._item_est.pop(aid, None)
            self._item_done.pop(aid, None)
            self._unknown_notes.discard(aid)
            self.totals["bytes_total"] = sum(self._item_est.values())
            self.totals["bytes_done"] = sum(self._item_done.values())

    def _set_item_total(self, aid: int, size: int, kind: str = "", measured: bool = False):
        if size <= 0 or kind == "youtube":
            return
        with self.lock:
            self._item_est[aid] = max(int(size), self._item_done.get(aid, 0))
            if measured and kind == "note":
                if aid in self._unknown_notes:
                    self._unknown_notes.discard(aid)
                    self._measured_notes.append(int(size))
                    if len(self._measured_notes) >= 4 and self._unknown_notes:
                        avg = max(500_000, sum(self._measured_notes) // len(self._measured_notes))
                        for uaid in self._unknown_notes:
                            self._item_est[uaid] = max(avg, self._item_done.get(uaid, 0))
            self.totals["bytes_total"] = sum(self._item_est.values())

    def _set_item_done(self, aid: int, done: int, total: int | None = None):
        with self.lock:
            if done < 0:
                done = 0
            self._item_done[aid] = int(done)
            if total and total > 0:
                self._item_est[aid] = max(int(total), int(done))
            elif aid in self._item_est and done > self._item_est[aid]:
                self._item_est[aid] = int(done)
            self.totals["bytes_done"] = sum(self._item_done.values())
            self.totals["bytes_total"] = sum(self._item_est.values())

    # -- state for the GUI
    def snapshot(self) -> dict:
        with self.lock:
            t = dict(self.totals)
            now = time.time()
            self.samples.append((now, t["bytes_done"]))
            while self.samples and now - self.samples[0][0] > 6:
                self.samples.popleft()
            speed = 0.0
            if len(self.samples) > 1 and self.samples[-1][0] > self.samples[0][0]:
                speed = max(0.0, (self.samples[-1][1] - self.samples[0][1]) / (self.samples[-1][0] - self.samples[0][0]))
            remain = max(0, t["bytes_total"] - t["bytes_done"])
            eta = remain / speed if speed > 1 else None
            act = [dict(id=k, **v) for k, v in self.active.items()]
        return dict(totals=t, speed=speed, eta=eta, active=act, running=self.running, note=self.e.ctl.note)

    def _add_done(self, n):
        with self.lock:
            self.totals["bytes_done"] += n

    def _count(self, what):
        with self.lock:
            self.totals[what] += 1

    # -- run
    def run(self, rids) -> dict:
        e = self.e
        jobs, _ = self.plan(rids)
        jobs = [j for j in jobs if j["items"]]
        summ = self.summarize(jobs)
        est_map: dict[int, int] = {}
        done_map: dict[int, int] = {}
        unk_notes: set[int] = set()
        for j in jobs:
            for a, _dest in j["items"]:
                if self._is_proxied_skip(a) or (e.cfg.cloud_only and a["kind"] == "youtube"):
                    continue
                if a["status"] == "done" and (lp := e.asset_path(a)) and lp.exists() \
                        and e.cfg.existing != "overwrite":
                    continue
                if a["kind"] != "youtube":
                    aid = a["id"]
                    est_map[aid] = self._default_item_est(a)
                    done_map[aid] = 0
                    if a["kind"] == "note" and not a.get("bytes_total") and not a.get("size_hint"):
                        unk_notes.add(aid)
        with self.lock:
            self.totals = self._zero()
            self._item_est = est_map
            self._item_done = done_map
            self._unknown_notes = unk_notes
            self._measured_notes = []
            self.totals.update(files=sum(len(j["items"]) for j in jobs), bytes_total=sum(est_map.values()), t0=time.time())
            self.samples.clear()
            self.active.clear()
        self.fatal = None
        self.running = True
        self.catbox_stop_ev.clear()
        self._auto_upload_queued.clear()
        self._auto_upload_consec_fail = 0
        self._auto_upload_tripped = False
        self._draining_catbox = False
        self._upload_q = queue.Queue()
        self._upload_thread = None
        for acct in sorted({e.scanner.account_for_class(j["cls"]) for j in jobs}) or [e.cfg.username]:
            e.portal.ensure_session(acct)
        q: queue.Queue = queue.Queue()
        for j in jobs:
            q.put(j)
        n = max(1, min(int(e.cfg.workers), 6))
        log.info("Starting: %d classes, %d files to fetch, ~%s, %d worker(s).",
                 len(jobs), summ["files"], human_size(summ["bytes"]), n)

        def worker():
            while True:
                try:
                    j = q.get_nowait()
                except queue.Empty:
                    return
                try:
                    self._process(j)
                except Cancelled:
                    return
                except (AuthError, DiskFull) as ex:
                    self.fatal = ex
                    e.ctl.stop()
                    return
                except Exception as ex:                       # one class must never kill the run
                    log.exception("Unexpected error in class %s: %s", j["cls"]["routine_id"], ex)

        threads = [threading.Thread(target=worker, daemon=True, name=f"dl{i}") for i in range(n)]
        for t in threads:
            t.start()
        try:
            while any(t.is_alive() for t in threads):
                for t in threads:
                    t.join(0.3)
            if self._upload_thread and self._upload_thread.is_alive():
                assert self._upload_q is not None
                self._draining_catbox = True
                if not e.ctl.stop_ev.is_set() and not self.catbox_stop_ev.is_set() and not self.fatal:
                    with self.lock:
                        done_cb = self.totals["catbox_uploaded"] + self.totals["catbox_failed"] + self.totals["catbox_skipped"]
                        tot_cb = self.totals["catbox_queued"]
                    e.ctl.note = f"☁ Finishing Catbox uploads ({done_cb}/{tot_cb}) …"
                self._upload_q.put(None)
                while self._upload_thread.is_alive():
                    self._upload_thread.join(0.3)
        except BaseException:
            e.ctl.stop()
            if self._upload_q is not None:
                self._upload_q.put(None)
            raise
        finally:
            self._draining_catbox = False
            e.ctl.note = ""
            self._upload_q = None
            self._upload_thread = None
            self.running = False
        e.emit("library_dirty")
        if self.fatal:
            raise self.fatal
        if e.ctl.stop_ev.is_set():
            raise Cancelled()
        t = dict(self.totals)
        if e.cfg.want_youtube and not e.cfg.cloud_only:
            try:
                p = e.out_dir() / "YouTube links.txt"
                e.exporter.youtube_txt(p, set(rids))
                log.info("YouTube link list written: %s", p)
            except OSError as ex:
                log.warning("Could not write the YouTube link list: %s", ex)
        log.info("Finished: %d saved, %d already present, %d failed.", t["done"], t["skipped"], t["failed"])
        return t

    # -- per class
    @staticmethod
    def _needs_refresh(a: dict) -> bool:
        if a["kind"] == "youtube":
            return False
        if (a.get("proxy_url") or "").strip().startswith(("https://", "http://")):
            return False
        return (not a.get("signed_url")) or bool(a.get("expires_at") and a["expires_at"] - time.time() < 25 * 60)

    def _already_ok(self, a: dict, dest: Path) -> bool:
        cfg = self.e.cfg
        if cfg.existing == "overwrite":
            return False
        if self._is_proxied_skip(a) or (cfg.cloud_only and a["kind"] == "youtube"):
            if a["status"] != "done":
                self.e.store.update_asset(a["id"], status="done")
            return True
        path = (self.resolve_local_path(a, dest=dest) if a["status"] == "done" else dest) or dest
        if not path.exists() or path.stat().st_size <= 0:
            return False
        if a["status"] == "done" and cfg.existing == "skip":
            return True
        ok = verify_file(path, a["kind"], a.get("bytes_total") or 0) if (cfg.verify_files or cfg.existing == "verify") else True
        if ok:
            sz = path.stat().st_size
            self.e.store.update_asset(a["id"], status="done", local_path=self.e.store_path(path), bytes_done=sz, bytes_total=sz)
            return True
        log.warning("Existing file failed verification, will re-download: %s", path.name)
        try:
            path.unlink()
        except OSError:
            pass
        return False

    def _process(self, job: dict):
        e = self.e
        cls, items = job["cls"], job["items"]
        rid = cls["routine_id"]
        e.ctl.check(window=True)
        todo = []
        shorts = _catbox_album_shorts(e.cfg.catbox_album)
        for a, dest in items:
            if self._already_ok(a, dest):
                self._count("skipped")
                self._drop_item_est(a["id"])
                if e.cfg.catbox_auto_upload and not self._manual_catbox_running and not self.catbox_stop_ev.is_set():
                    cur = e.store.asset(a["id"]) or a
                    need_proxy = not (cur.get("proxy_url") or "").strip().startswith(("https://", "http://"))
                    need_album = bool(shorts) and ((cur.get("proxy_album") or "").strip() not in shorts)
                    if need_proxy or need_album:
                        self._enqueue_auto_upload(cur, cls)
                continue
            todo.append((a, dest))
        if todo and any(self._needs_refresh(a) for a, _ in todo):
            try:
                e.scanner.resolve_class(rid)
                todo = [(self._refreshed_asset(e.store, rid, a) or a, d) for a, d in todo]
            except (Cancelled, AuthError):
                raise
            except Exception as ex:
                log.warning("Could not refresh links for class %s (%s); trying the stored ones.", rid, ex)
        for a, dest in todo:
            e.ctl.check(window=True)
            if self._download_one(a, dest, cls) and e.cfg.catbox_auto_upload:
                self._enqueue_auto_upload(self._refreshed_asset(e.store, rid, a) or a, cls)
        self._sidecars(job)
        e.emit("library_dirty")

    def _refreshed_asset(self, store: "Store", rid: int, old: dict) -> dict | None:
        cur = store.asset(old["id"])
        if cur is not None and not self._needs_refresh(cur):
            return cur
        cands = [x for x in store.assets(rid) if x.get("kind") == old.get("kind")]
        exact = [x for x in cands if x.get("lang") == old.get("lang") and x.get("idx") == old.get("idx")]
        by_lbl = [x for x in cands if (x.get("label") or "") == (old.get("label") or "")]
        best = (exact or by_lbl or cands)
        if best:
            fresh = next((x for x in best if not self._needs_refresh(x)), best[0])
            return fresh
        return cur

    def _act(self, aid, name, total):
        with self.lock:
            self.active[aid] = dict(name=name, done=0, total=total, state="starting", t=time.time(), last=0)

    def _download_one(self, a: dict, dest: Path, cls: dict) -> bool:
        e, store = self.e, self.e.store
        orig_aid = aid = a["id"]
        name = f"{cls.get('subject', '')} · {cls.get('title', '')} · {dest.name}"
        self._act(orig_aid, name, int(a.get("bytes_total") or (a.get("size_hint") or 0) * 1_000_000))
        store.update_asset(aid, status="downloading", error=None, attempts=(a.get("attempts") or 0) + 1)
        try:
            if a["kind"] == "youtube":
                path = self._write_link(a, dest)          # link only - the video itself is never downloaded
            else:
                path = None
                skip_proxy = False
                for attempt in range(4):
                    cur = self._refreshed_asset(store, cls["routine_id"], a)
                    if cur is None:
                        raise FatalAsset("file link is no longer listed on the class page")
                    if cur["id"] != aid:
                        aid = cur["id"]
                        store.update_asset(aid, status="downloading", error=None)
                    proxy = (cur.get("proxy_url") or "").strip()
                    use_proxy = (not skip_proxy) and proxy.startswith(("https://", "http://"))
                    url = proxy if use_proxy else cur["signed_url"]
                    try:
                        path = self._fetch(url, dest, dict(cur, id=orig_aid))
                        break
                    except (ExpiredURL, FatalAsset, IOError, requests.RequestException) as ex:
                        if use_proxy:
                            skip_proxy = True
                            log.warning("Proxy link failed for %s (%s) - trying original portal link ...", dest.name, ex)
                            if self._needs_refresh(dict(cur, proxy_url="")):
                                try:
                                    e.scanner.resolve_class(cls["routine_id"])
                                except (Cancelled, AuthError):
                                    raise
                                except Exception as rex:
                                    log.warning("Could not refresh fallback link for class %s: %s", cls["routine_id"], rex)
                            continue
                        if isinstance(ex, ExpiredURL):
                            if attempt == 3:
                                raise FatalAsset(f"the download link was rejected repeatedly ({ex})")
                            log.info("Link rejected (%s) - fetching a fresh one ...", ex)
                            e.scanner.resolve_class(cls["routine_id"])
                        else:
                            raise
            size = Path(path).stat().st_size
            if a["kind"] != "youtube":
                self._set_item_total(orig_aid, size, a["kind"], measured=True)
                self._set_item_done(orig_aid, size, total=size)
            store.update_asset(aid, status="done", local_path=self.e.store_path(path), bytes_done=size, bytes_total=size, error=None)
            self._count("done")
            log.info("✔ %s  (%s)", Path(path).name, human_size(size))
            return True
        except Cancelled:
            store.update_asset(aid, status="pending")
            raise
        except DiskFull as ex:
            store.update_asset(aid, status="pending", error=str(ex))
            raise
        except AuthError:
            store.update_asset(aid, status="pending")
            raise
        except Exception as ex:
            self._set_item_total(orig_aid, self._item_done.get(orig_aid, 0), a["kind"], measured=False)
            store.update_asset(aid, status="failed", error=str(ex)[:300])
            self._count("failed")
            log.error("✘ %s: %s", name, ex)
            return False
        finally:
            with self.lock:
                self.active.pop(orig_aid, None)
                self.active.pop(aid, None)

    def _fetch(self, url: str, dest: Path, a: dict) -> Path:
        cfg, ctl = self.e.cfg, self.e.ctl
        if not url or not url.startswith("http"):
            raise FatalAsset("no valid download link stored for this file")
        dest.parent.mkdir(parents=True, exist_ok=True)
        part = dest.with_name(dest.name + ".part")
        aid, attempt, announced = a["id"], 0, False
        total = None
        while True:
            ctl.check(window=True)
            pos = part.stat().st_size if part.exists() else 0
            headers = {"Range": f"bytes={pos}-"} if pos else {}
            is_catbox = "catbox.moe" in (urlparse(url).netloc or "").lower()
            if is_catbox:
                headers["Referer"] = None
            sess = self.catbox_http if is_catbox else self.http
            try:
                with sess.get(url, stream=True, headers=headers, allow_redirects=True,
                              timeout=(cfg.connect_timeout, cfg.read_timeout)) as r:
                    sc = r.status_code
                    if sc in (401, 403):
                        raise ExpiredURL(f"HTTP {sc}")
                    if sc == 404:
                        raise FatalAsset("file not found on the server (HTTP 404)")
                    if sc == 416:
                        total = _total_from_range(r.headers.get("Content-Range"))
                        if total and pos == total:
                            break
                        part.unlink(missing_ok=True)
                        continue
                    if sc >= 400:
                        raise requests.HTTPError(f"HTTP {sc}")
                    if sc == 206:
                        total = _total_from_range(r.headers.get("Content-Range"))
                        m = re.match(r"bytes (\d+)-", r.headers.get("Content-Range", ""))
                        if m and int(m.group(1)) != pos:
                            part.unlink(missing_ok=True)
                            continue
                        mode = "ab"
                    else:
                        if pos:
                            pos = 0                             # server ignored Range -> start over
                        mode = "wb"
                        cl = r.headers.get("Content-Length")
                        total = int(cl) if cl and cl.isdigit() else None
                    if total:
                        self._set_item_total(aid, total, a["kind"], measured=True)
                        free = shutil.disk_usage(dest.parent).free
                        if free < (total - pos) + cfg.min_free_gb * 1e9:
                            raise DiskFull(f"only {human_size(free)} free in {dest.parent} "
                                           f"(need {human_size(total - pos)} + {cfg.min_free_gb:g} GB reserve)")
                    with self.lock:
                        if aid in self.active:
                            self.active[aid].update(total=total or 0, done=pos, state="downloading")
                    if not announced:
                        self._set_item_done(aid, pos, total=total)
                        announced = True
                    with open(winpath(part), mode) as f:
                        for chunk in r.iter_content(256 * 1024):
                            ctl.check(window=True)
                            if not chunk:
                                continue
                            f.write(chunk)
                            pos += len(chunk)
                            self._set_item_done(aid, pos, total=total)
                            self.bucket.consume(len(chunk))
                            with self.lock:
                                if aid in self.active:
                                    self.active[aid]["done"] = pos
            except (Cancelled, ExpiredURL, FatalAsset, DiskFull):
                raise
            except OSError as ex:
                if getattr(ex, "errno", None) == errno.ENOSPC:
                    raise DiskFull("the disk is full")
                if isinstance(ex, (PermissionError, FileNotFoundError, IsADirectoryError)):
                    raise FatalAsset(f"cannot write {dest}: {ex}")
                attempt += 1
                if attempt > cfg.retries:
                    raise
                self.e.portal._backoff(attempt, f"Download interrupted ({type(ex).__name__})")
                continue
            except requests.RequestException as ex:
                attempt += 1
                if attempt > cfg.retries:
                    raise
                self.e.portal._backoff(attempt, f"Download interrupted ({type(ex).__name__})")
                continue
            size = part.stat().st_size
            if total and size < total:
                attempt += 1
                if attempt > cfg.retries:
                    raise IOError(f"incomplete download ({size}/{total} bytes)")
                self.e.portal._backoff(attempt, f"Connection closed early at {human_size(size)}/{human_size(total)}")
                continue
            if total and size > total:
                part.unlink(missing_ok=True)
                attempt += 1
                continue
            break
        if cfg.verify_files and not verify_file(part, a["kind"], total or 0):
            bad = part.with_name(part.name + ".bad")
            os.replace(part, bad)
            raise IOError(f"downloaded file failed the integrity check (kept as {bad.name})")
        hint = a.get("size_hint")
        sz = part.stat().st_size
        if hint and a["kind"] == "video" and abs(sz / 1e6 - hint) / hint > 0.08 and abs(sz / 1048576 - hint) / hint > 0.08:
            log.debug("size differs from the page's hint (%.1f MB vs %.1f)", sz / 1e6, hint)
        os.replace(part, dest)
        return dest

    # -- YouTube: only the link is saved (a Windows-style .url shortcut), never the video
    @staticmethod
    def _write_link(a: dict, dest: Path) -> Path:
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_text(f"[InternetShortcut]\nURL={a['signed_url']}\n", encoding="utf-8")
        return dest

    # -- catbox.moe proxy hosting
    def _catbox_kind_enabled(self, kind: str) -> bool:
        cfg = self.e.cfg
        return (kind == "note" and bool(cfg.catbox_notes)) or (kind == "video" and bool(cfg.catbox_videos))

    def _check_catbox(self, stop_ev: threading.Event | None = None, ignore_stop: bool = False):
        if ignore_stop:
            return
        if self.catbox_stop_ev.is_set():
            raise Cancelled("Stopped by user")
        if stop_ev is not None:
            if stop_ev.is_set():
                raise Cancelled("Stopped by user")
        else:
            self.e.ctl.check(window=True)

    def _catbox_sleep(self, delay: float, stop_ev: threading.Event | None = None, ignore_stop: bool = False):
        if ignore_stop:
            time.sleep(min(delay, 1.5))
            return
        if stop_ev is not None:
            end = time.monotonic() + delay
            while True:
                if stop_ev.is_set() or self.catbox_stop_ev.is_set():
                    raise Cancelled("Stopped by user")
                rem = end - time.monotonic()
                if rem <= 0:
                    return
                if stop_ev.wait(min(rem, 0.25)):
                    raise Cancelled("Stopped by user")
        else:
            if self.catbox_stop_ev.is_set():
                raise Cancelled("Stopped by user")
            self.e.ctl.sleep(delay)

    def _verify_catbox_remote(self, url: str, path: Path, stop_ev: threading.Event | None = None,
                              settle: bool = False) -> tuple[bool | None, int, str]:
        """Verify that Catbox stored the full file (exact byte length + tail match)."""
        try:
            sz = path.stat().st_size
            if sz <= 0:
                return False, 0, "local file is empty"
            n = min(32, sz)
            with open(winpath(path), "rb") as f:
                f.seek(sz - n)
                local_tail = f.read(n)
        except OSError as ex:
            return False, -1, str(ex)

        delays = (0.5, 1.5, 3.0, 5.0) if settle else (0.0,)
        last_res: tuple[bool | None, int, str] = (None, -1, "unchecked")
        timeout = (self.e.cfg.connect_timeout, 30)
        for i, d in enumerate(delays):
            if d:
                self._catbox_sleep(d, stop_ev)
            self._check_catbox(stop_ev, ignore_stop=(settle and i == 0))
            try:
                with self.catbox_http.get(
                    url,
                    headers={"Referer": None, "Connection": "close", "Range": f"bytes={sz - n}-{sz - 1}"},
                    stream=True,
                    timeout=timeout,
                ) as r:
                    sc = r.status_code
                    if sc == 206:
                        total = _total_from_range(r.headers.get("Content-Range"))
                        tail = r.content
                        if total == sz and tail == local_tail:
                            return True, sz, "ok"
                        last_res = (False, total if total is not None else len(tail),
                                    f"truncated ({total or len(tail)}/{sz} bytes)")
                        if not settle or i + 1 >= len(delays):
                            return last_res
                        continue
                    if sc == 416:
                        total = _total_from_range(r.headers.get("Content-Range"))
                        last_res = (False, total if total is not None else -1,
                                    f"truncated ({total if total is not None else '?'}/{sz} bytes)")
                        if not settle or i + 1 >= len(delays):
                            return last_res
                        continue
                    if sc == 200:
                        cl = r.headers.get("Content-Length")
                        if cl and cl.isdigit() and int(cl) != sz:
                            return False, int(cl), f"wrong size ({cl}/{sz} bytes)"
                        if sz <= 8192:
                            body_bytes = r.content
                            if len(body_bytes) == sz and body_bytes.endswith(local_tail):
                                return True, sz, "ok"
                            return False, len(body_bytes), f"wrong size ({len(body_bytes)}/{sz} bytes)"
                        if cl and cl.isdigit() and int(cl) == sz:
                            return True, sz, "ok"
                        return False, -1, "could not verify remote length"
                    if sc in (404, 410):
                        last_res = (False, -1, f"HTTP {sc}")
                        if not settle or i + 1 >= len(delays):
                            return last_res
                        continue
                    last_res = (None, -1, f"HTTP {sc}")
                    if i + 1 >= len(delays):
                        return last_res
            except Cancelled:
                raise
            except (requests.RequestException, OSError) as ex:
                last_res = (None, -1, f"{type(ex).__name__}: {ex}")
                if i + 1 >= len(delays):
                    return last_res
        return last_res

    def _delete_catbox_files(self, names: list[str], uh: str | None = None):
        uh = (uh if uh is not None else (self.e.cfg.catbox_userhash or "")).strip()
        clean = [n for n in dict.fromkeys(names) if n]
        if not uh or not clean:
            return
        with self.album_lock:
            for start in range(0, len(clean), 25):
                chunk = clean[start:start + 25]
                try:
                    self.catbox_http.post(
                        CATBOX_API,
                        files={
                            "reqtype": (None, "deletefiles"),
                            "userhash": (None, uh),
                            "files": (None, " ".join(chunk)),
                        },
                        headers={"Referer": None, "Connection": "close"},
                        timeout=(self.e.cfg.connect_timeout, 30),
                    )
                    log.info("☁ Removed %d truncated file(s) from Catbox", len(chunk))
                except Exception as ex:
                    log.debug("Could not delete replaced Catbox file(s): %s", ex)

    def _remove_from_catbox_album(self, short: str, names: list[str], uh: str | None = None):
        uh = (uh if uh is not None else (self.e.cfg.catbox_userhash or "")).strip()
        clean = [n for n in dict.fromkeys(names) if n]
        if not uh or not short or not clean:
            return
        with self.album_lock:
            for start in range(0, len(clean), 25):
                chunk = clean[start:start + 25]
                try:
                    self.catbox_http.post(
                        CATBOX_API,
                        files={
                            "reqtype": (None, "removefromalbum"),
                            "userhash": (None, uh),
                            "short": (None, short),
                            "files": (None, " ".join(chunk)),
                        },
                        headers={"Referer": None, "Connection": "close"},
                        timeout=(self.e.cfg.connect_timeout, 30),
                    )
                    if short in self._album_files_cache:
                        self._album_files_cache[short].difference_update(chunk)
                        if len(self._album_files_cache[short]) < CATBOX_ALBUM_LIMIT:
                            self._album_full_shorts.discard(short)
                except Exception as ex:
                    log.debug("Could not remove stale file(s) from album %s: %s", short, ex)

    def _get_catbox_album_files(self, short: str, refresh: bool = False,
                                stop_ev: threading.Event | None = None,
                                ignore_stop: bool = False) -> set[str] | None:
        """Query the live Catbox album page to get exact files currently in the album."""
        if not short:
            return None
        if not refresh and short in self._album_files_cache:
            return self._album_files_cache[short]
        self._check_catbox(stop_ev, ignore_stop=ignore_stop)
        try:
            r = self.catbox_http.get(
                f"https://catbox.moe/c/{short}",
                headers={"Referer": None, "Connection": "close"},
                timeout=(self.e.cfg.connect_timeout, 30),
            )
            if getattr(r, "status_code", 0) != 200:
                return self._album_files_cache.get(short)
            txt = getattr(r, "text", None)
            if not isinstance(txt, str) or ("catbox.moe" not in txt.lower() and "album" not in txt.lower() and "files.catbox.moe" not in txt.lower() and "<html" not in txt.lower()):
                return self._album_files_cache.get(short)
            files = set(re.findall(r"https://files\.catbox\.moe/([A-Za-z0-9._-]+)", txt))
            self._album_files_cache[short] = files
            if len(files) < CATBOX_ALBUM_LIMIT:
                self._album_full_shorts.discard(short)
            return files
        except Cancelled:
            raise
        except Exception as ex:
            log.debug("Could not inspect live album https://catbox.moe/c/%s: %s", short, ex)
            return self._album_files_cache.get(short)

    def _upload_catbox_file(self, path: Path, stop_ev: threading.Event | None = None,
                            max_tries: int | None = None, max_backoff: float = 60.0, on_status=None) -> str:
        cfg = self.e.cfg
        sz = path.stat().st_size
        if sz <= 0:
            raise FatalAsset("file is empty")
        if sz > CATBOX_MAX_BYTES:
            raise FatalAsset(f"exceeds Catbox 200 MB limit ({human_size(sz)})")
        mime = mimetypes.guess_type(path.name)[0] or (
            "application/pdf" if path.suffix.lower() == ".pdf"
            else "video/mp4" if path.suffix.lower() == ".mp4"
            else "application/octet-stream"
        )
        uh = (cfg.catbox_userhash or "").strip()
        data = {"reqtype": "fileupload"}
        if uh:
            data["userhash"] = uh
        timeout = (cfg.connect_timeout, max(300, cfg.read_timeout))
        tries = max(1, int(max_tries)) if max_tries is not None else max(3, min(8, int(cfg.retries) + 2))
        for attempt in range(tries):
            self._check_catbox(stop_ev)
            if on_status:
                on_status(f"☁ Uploading ({attempt + 1}/{tries})" if attempt else "☁ Uploading")
            try:
                with open(winpath(path), "rb") as f:
                    r = self.catbox_http.post(
                        CATBOX_API,
                        data=data,
                        files={"fileToUpload": (path.name, f, mime)},
                        headers={"Referer": None, "Connection": "close"},
                        timeout=timeout,
                    )
                sc = r.status_code
                txt = (r.text or "").strip()
                if sc == 413:
                    raise FatalAsset(f"exceeds Catbox 200 MB limit (HTTP 413)")
                if 400 <= sc < 500 and sc not in (408, 429):
                    raise FatalAsset(f"Catbox rejected upload (HTTP {sc}): {txt[:160]}")
                if sc >= 400:
                    raise requests.HTTPError(f"HTTP {sc}: {txt[:120]}")
                if not txt or txt.startswith("<"):
                    raise requests.HTTPError("empty or HTML response from Catbox")
                if not txt.startswith(("https://", "http://")) or any(ch.isspace() for ch in txt) or len(txt) >= 300:
                    raise FatalAsset(f"Unexpected Catbox response: {txt[:160]}")
                if on_status:
                    on_status("☁ Verifying")
                ok, _rsz, reason = self._verify_catbox_remote(txt, path, stop_ev=stop_ev, settle=True)
                if ok is True:
                    return txt
                if ok is False:
                    fn = _catbox_filename(txt)
                    if uh and fn:
                        self._delete_catbox_files([fn], uh)
                    raise requests.HTTPError(f"Catbox saved incomplete upload ({reason})")
                raise requests.HTTPError(f"Could not verify Catbox upload ({reason})")
            except (Cancelled, FatalAsset):
                raise
            except requests.RequestException as ex:
                if attempt + 1 >= tries:
                    raise
                delay = min(max_backoff, 2.0 * (2 ** attempt) + random.uniform(0, 1.5))
                if on_status:
                    on_status(f"☁ Retry {attempt + 2}/{tries} in {delay:.0f}s")
                log.warning("Catbox upload interrupted (%s); waiting %.1f s …", str(ex)[:120] or type(ex).__name__, delay)
                self._catbox_sleep(delay, stop_ev)
        raise FatalAsset("Catbox upload failed")

    def _find_sibling_note_proxy(self, a: dict, path: Path) -> tuple[str, str] | None:
        if a.get("kind") != "note":
            return None
        try:
            sz = path.stat().st_size
        except OSError:
            return None
        my_sha = None
        for sib in self.e.store.assets(a["routine_id"]):
            if sib["id"] == a["id"] or sib["kind"] != "note":
                continue
            sib_proxy = (sib.get("proxy_url") or "").strip()
            if not sib_proxy.startswith(("https://", "http://")):
                continue
            sib_p = self.resolve_local_path(sib)
            try:
                if not sib_p or not sib_p.exists() or sib_p.stat().st_size != sz:
                    continue
            except OSError:
                continue
            if my_sha is None:
                my_sha = _file_sha256(path)
                if not my_sha:
                    return None
            if _file_sha256(sib_p) == my_sha:
                return sib_proxy, (sib.get("proxy_album") or "").strip()
        return None

    def upload_asset_catbox(self, a: dict, force: bool = False, add_album: bool = True,
                            stop_ev: threading.Event | None = None, max_tries: int | None = None,
                            max_backoff: float = 60.0, on_status=None) -> tuple[str, str]:
        """Upload one downloaded note/video asset to catbox.moe, persist proxy_url, and optionally add to album."""
        if a["kind"] not in ("note", "video"):
            return "skipped", "unsupported kind"
        aid = a["id"]
        with self._upload_aid_lock:
            if aid in self._uploading_aids:
                return "already_proxied", "in_progress"
            cur_row = self.e.store.asset(aid) or a
            cur_proxy = (cur_row.get("proxy_url") or "").strip()
            if cur_proxy.startswith(("https://", "http://")) and not force:
                if add_album:
                    shorts = _catbox_album_shorts(self.e.cfg.catbox_album)
                    if shorts and (cur_row.get("proxy_album") or "").strip() not in shorts:
                        self.add_to_catbox_album([cur_row], self.e.cfg.catbox_album, stop_ev=stop_ev)
                return "already_proxied", cur_proxy
            self._uploading_aids.add(aid)
        try:
            path = self.resolve_local_path(cur_row)
            if not path or not path.exists() or path.stat().st_size <= 0:
                return "missing", "local file not found"
            if path.stat().st_size > CATBOX_MAX_BYTES:
                return "too_large", f"exceeds Catbox 200 MB limit ({human_size(path.stat().st_size)})"
            if not force and cur_row["kind"] == "note":
                sib = self._find_sibling_note_proxy(cur_row, path)
                if sib:
                    sib_proxy, sib_album = sib
                    self.e.store.update_asset(aid, proxy_url=sib_proxy, proxy_album=sib_album)
                    self.e.emit("library_dirty")
                    log.info("☁ Reused identical sibling Catbox link for %s -> %s", path.name, sib_proxy)
                    return "already_proxied", sib_proxy
            url = self._upload_catbox_file(path, stop_ev=stop_ev, max_tries=max_tries,
                                           max_backoff=max_backoff, on_status=on_status)
            self.e.store.update_asset(aid, proxy_url=url, proxy_album="")
            self.e.emit("library_dirty")
            log.info("☁ %s -> %s", path.name, url)
            if add_album and _catbox_album_shorts(self.e.cfg.catbox_album):
                self.add_to_catbox_album([self.e.store.asset(aid) or dict(cur_row, proxy_url=url, proxy_album="")],
                                         stop_ev=stop_ev)
            if cur_row["kind"] == "note":
                updated = self.e.store.asset(aid) or {}
                shared_proxy = (updated.get("proxy_url") or url).strip()
                shared_album = (updated.get("proxy_album") or "").strip()
                try:
                    sz = path.stat().st_size
                except OSError:
                    sz = -1
                my_sha = None
                for sib in self.e.store.assets(cur_row["routine_id"]):
                    if sib["id"] == aid or sib["kind"] != "note" or (sib.get("proxy_url") or "").strip():
                        continue
                    sib_p = self.resolve_local_path(sib)
                    try:
                        if not sib_p or not sib_p.exists() or sib_p.stat().st_size != sz:
                            continue
                    except OSError:
                        continue
                    if my_sha is None:
                        my_sha = _file_sha256(path)
                    if my_sha and _file_sha256(sib_p) == my_sha:
                        self.e.store.update_asset(sib["id"], proxy_url=shared_proxy, proxy_album=shared_album)
            return "uploaded", url
        finally:
            with self._upload_aid_lock:
                self._uploading_aids.discard(aid)

    def _post_catbox_album(self, short: str, names: list[str], uh: str, stop_ev: threading.Event | None = None,
                           ignore_stop: bool = False):
        cfg = self.e.cfg
        fields = {"reqtype": "addtoalbum", "userhash": uh, "short": short, "files": " ".join(names)}
        timeout = (cfg.connect_timeout, 20 if ignore_stop else max(60, cfg.read_timeout))
        tries = 2 if ignore_stop else max(1, min(3, int(cfg.retries) + 1))
        for attempt in range(tries):
            self._check_catbox(stop_ev, ignore_stop=ignore_stop)
            try:
                r = self.catbox_http.post(
                    CATBOX_API,
                    files={k: (None, v) for k, v in fields.items()},
                    headers={"Referer": None},
                    timeout=timeout,
                )
                sc = r.status_code
                txt = (r.text or "").strip()
                if 400 <= sc < 500 and sc not in (408, 429):
                    raise FatalAsset(f"Catbox album rejected request (HTTP {sc}): {txt[:160]}")
                if sc >= 400:
                    raise requests.HTTPError(f"HTTP {sc}: {txt[:120]}")
                low = txt.lower()
                if low and not txt.startswith(("https://", "http://")) and any(
                    w in low for w in ("error", "fail", "invalid", "limit", "full", "max", "must ", "not found", "does not belong", "couldn't", "too many", "more than")
                ):
                    raise FatalAsset(txt[:160])
                return txt
            except (Cancelled, FatalAsset):
                raise
            except requests.RequestException as ex:
                if attempt + 1 >= tries:
                    raise
                delay = min(60.0, 2.0 * (2 ** attempt) + random.uniform(0, 1.5))
                self._catbox_sleep(delay, stop_ev, ignore_stop=ignore_stop)
        raise FatalAsset("Catbox album update failed")

    @staticmethod
    def _is_catbox_album_limit_error(msg: str) -> bool:
        low = (msg or "").lower()
        return any(w in low for w in (str(CATBOX_ALBUM_LIMIT), "limit", "full", "max", "too many", "more than"))

    def add_to_catbox_album(self, assets: list[dict], album: str | None = None,
                            stop_ev: threading.Event | None = None, ignore_stop: bool = False) -> dict:
        """Add uploaded Catbox files across configured Catbox album(s), checking live counts and spilling past 500."""
        shorts = _catbox_album_shorts(album if album is not None else self.e.cfg.catbox_album)
        uh = (self.e.cfg.catbox_userhash or "").strip()
        if not shorts:
            return dict(added=0, failed=0, skipped=len(assets), full=False, albums=[])
        short_set = set(shorts)
        items = []
        seen_ids = set()
        for a in assets:
            aid = a["id"]
            if aid in seen_ids:
                continue
            url = (a.get("proxy_url") or "").strip()
            fn = _catbox_filename(url)
            if url.startswith(("https://", "http://")) and fn and (a.get("proxy_album") or "").strip() not in short_set:
                seen_ids.add(aid)
                items.append((a, fn))
        skipped_initial = len(assets) - len(items)
        if not items:
            return dict(added=0, failed=0, skipped=skipped_initial, full=False, albums=[])
        if not uh:
            log.warning("☁ Catbox album '%s' skipped: userhash is required to add files to an album.", ", ".join(shorts))
            return dict(added=0, failed=len(items), skipped=skipped_initial, full=False, albums=[])

        added = failed = synced = 0
        used_albums: list[str] = []
        pending = list(items)
        with self.album_lock:
            for s in shorts:
                if not pending:
                    break
                if s in self._album_full_shorts:
                    continue
                live = self._get_catbox_album_files(s, stop_ev=stop_ev, ignore_stop=ignore_stop)
                if live is not None:
                    still_pending = []
                    for a, fn in pending:
                        if fn in live:
                            self.e.store.update_asset(a["id"], proxy_album=s)
                            a["proxy_album"] = s
                            synced += 1
                            if s not in used_albums:
                                used_albums.append(s)
                        else:
                            still_pending.append((a, fn))
                    pending = still_pending
                    if not pending:
                        break
                    rem = CATBOX_ALBUM_LIMIT - len(live)
                    if rem <= 0:
                        self._album_full_shorts.add(s)
                        log.info("☁ Catbox album https://catbox.moe/c/%s is full (%d/%d files); using next album …",
                                 s, len(live), CATBOX_ALBUM_LIMIT)
                        continue
                    target_batch = pending[:rem]
                    overflow_rest = pending[rem:]
                else:
                    target_batch = list(pending)
                    overflow_rest = []

                chunks = [target_batch[i:i + 25] for i in range(0, len(target_batch), 25)]
                added_here = 0
                hit_limit = False
                for ci, chunk in enumerate(chunks):
                    if hit_limit:
                        break
                    try:
                        self._post_catbox_album(s, [fn for _, fn in chunk], uh, stop_ev=stop_ev, ignore_stop=ignore_stop)
                        for a, fn in chunk:
                            self.e.store.update_asset(a["id"], proxy_album=s)
                            a["proxy_album"] = s
                            if live is not None:
                                live.add(fn)
                        added += len(chunk)
                        added_here += len(chunk)
                        if s not in used_albums:
                            used_albums.append(s)
                        self.e.emit("library_dirty")
                    except Cancelled:
                        raise
                    except Exception as ex:
                        msg = str(ex)
                        if len(chunk) > 1:
                            for j, (a, fn) in enumerate(chunk):
                                try:
                                    self._post_catbox_album(s, [fn], uh, stop_ev=stop_ev, ignore_stop=ignore_stop)
                                    self.e.store.update_asset(a["id"], proxy_album=s)
                                    a["proxy_album"] = s
                                    if live is not None:
                                        live.add(fn)
                                    added += 1
                                    added_here += 1
                                    if s not in used_albums:
                                        used_albums.append(s)
                                    self.e.emit("library_dirty")
                                except Cancelled:
                                    raise
                                except Exception as ex1:
                                    m1 = str(ex1)
                                    if self._is_catbox_album_limit_error(m1):
                                        self._album_full_shorts.add(s)
                                        rest_chunks = [it for rc in chunks[ci + 1:] for it in rc]
                                        overflow_rest = chunk[j:] + rest_chunks + overflow_rest
                                        log.warning("☁ Catbox album https://catbox.moe/c/%s reached its %d-file limit (%s); spilling %d file(s) to next album if configured.",
                                                    s, CATBOX_ALBUM_LIMIT, m1, len(overflow_rest))
                                        hit_limit = True
                                        break
                                    failed += 1
                                    log.warning("☁ Could not add %s to album %s: %s", fn, s, m1)
                        else:
                            if self._is_catbox_album_limit_error(msg):
                                self._album_full_shorts.add(s)
                                rest_chunks = [it for rc in chunks[ci + 1:] for it in rc]
                                overflow_rest = chunk + rest_chunks + overflow_rest
                                log.warning("☁ Catbox album https://catbox.moe/c/%s reached its %d-file limit (%s); spilling %d file(s) to next album if configured.",
                                            s, CATBOX_ALBUM_LIMIT, msg, len(overflow_rest))
                                hit_limit = True
                                break
                            failed += 1
                            log.warning("☁ Could not add %s to album %s: %s", chunk[0][1], s, msg)

                if added_here:
                    log.info("☁ Added %d file(s) to Catbox album https://catbox.moe/c/%s", added_here, s)
                    self.e.emit("library_dirty")
                if live is not None and len(live) >= CATBOX_ALBUM_LIMIT and overflow_rest:
                    self._album_full_shorts.add(s)
                    log.info("☁ Catbox album https://catbox.moe/c/%s reached %d/%d files; overflowing %d file(s) to next album …",
                             s, len(live), CATBOX_ALBUM_LIMIT, len(overflow_rest))
                pending = overflow_rest

            if synced:
                log.info("☁ Synced %d already-listed file(s) with Catbox album metadata", synced)
                self.e.emit("library_dirty")
            full = bool(pending)
            if pending:
                failed += len(pending)
                log.warning("☁ All configured Catbox album(s) (%s) reached their %d-file limit; %d remaining file(s) kept via direct proxy_url.",
                            ", ".join(shorts), CATBOX_ALBUM_LIMIT, len(pending))
        return dict(added=added, failed=failed, skipped=skipped_initial + synced, full=full, albums=used_albums)

    def _enqueue_auto_upload(self, a: dict, cls: dict):
        if not a or not self._catbox_kind_enabled(a["kind"]):
            return
        if self.catbox_stop_ev.is_set() or self._manual_catbox_running:
            return
        if self._upload_q is None:
            self._maybe_auto_upload(a, cls)
            return
        aid = a["id"]
        with self.lock:
            if aid in self._auto_upload_queued:
                return
            self._auto_upload_queued.add(aid)
            if self._auto_upload_tripped:
                self.totals["catbox_skipped"] += 1
                return
            self.totals["catbox_queued"] += 1
            if self._upload_thread is None:
                def bg():
                    q = self._upload_q
                    while q is not None:
                        item = q.get()
                        if item is None:
                            return
                        if self.e.ctl.stop_ev.is_set() or self.catbox_stop_ev.is_set() or self._manual_catbox_running or self.fatal:
                            continue
                        if self._auto_upload_tripped:
                            self._count("catbox_skipped")
                            continue
                        asset, class_row = item
                        try:
                            if self.e.cfg.catbox_auto_upload:
                                self._maybe_auto_upload(asset, class_row)
                        except Cancelled:
                            return
                th = threading.Thread(target=bg, daemon=True, name="catbox-bg")
                self._upload_thread = th
                th.start()
        self._upload_q.put((a, cls))

    def _maybe_auto_upload(self, a: dict, cls: dict):
        if not a or not self._catbox_kind_enabled(a["kind"]):
            return
        if self._auto_upload_tripped:
            self._count("catbox_skipped")
            return
        p = self.resolve_local_path(a, cls=cls)
        fname = p.name if p else (a.get("label") or a["kind"])
        sz = p.stat().st_size if (p and p.exists()) else 0
        cb_key = f"cb:{a['id']}"
        disp = f"☁ {cls.get('subject', '')} · {cls.get('title', '')} · {fname}"

        def set_cb_status(st_text: str):
            with self.lock:
                self.active[cb_key] = dict(name=disp, state=st_text, done=0, total=sz)
                if self._draining_catbox and not self.e.ctl.stop_ev.is_set() and not self.catbox_stop_ev.is_set():
                    done_cb = self.totals["catbox_uploaded"] + self.totals["catbox_failed"] + self.totals["catbox_skipped"]
                    tot_cb = self.totals["catbox_queued"]
                    self.e.ctl.note = f"{st_text} ({done_cb}/{tot_cb}): {cls.get('title', '')}"

        max_tries = max(2, min(3, int(self.e.cfg.retries) or 2))
        set_cb_status("☁ Uploading")
        try:
            state, info = self.upload_asset_catbox(
                a, force=False, add_album=True,
                max_tries=max_tries, max_backoff=12.0, on_status=set_cb_status,
            )
            if state == "uploaded":
                self._auto_upload_consec_fail = 0
                self._count("catbox_uploaded")
            elif state == "too_large":
                log.warning("☁ Skipped %s (%s): %s", cls.get("title", ""), Path(a.get("local_path") or "").name, info)
            if self.e.cfg.cloud_only and state in ("uploaded", "already_proxied") and p and p.exists():
                try:
                    p.unlink()
                except OSError:
                    pass
        except Cancelled:
            raise
        except Exception as ex:
            self._count("catbox_failed")
            self._auto_upload_consec_fail += 1
            log.warning("☁ Auto-upload to Catbox failed for %s: %s", cls.get("title", ""), ex)
            if self._auto_upload_consec_fail >= 3 and not self._auto_upload_tripped:
                self._auto_upload_tripped = True
                log.warning("☁ Catbox failed 3 times in a row — skipping remaining auto-uploads for this run. Files are saved locally; upload later via 'Upload downloaded'.")
        finally:
            with self.lock:
                self.active.pop(cb_key, None)

    def upload_catbox(self, rids, kinds: set[str] | None = None, force: bool = False, progress=None,
                      stop_ev: threading.Event | None = None, verify_existing: bool = True) -> dict:
        """Upload downloaded PDFs and/or direct videos to catbox.moe, keep proxy URLs, and repair truncated ones."""
        e = self.e
        cfg = e.cfg
        if kinds is None:
            kinds = {k for k, ok in (("note", cfg.catbox_notes), ("video", cfg.catbox_videos)) if ok}
        shorts = _catbox_album_shorts(cfg.catbox_album)
        short_set = set(shorts)
        alb_disp = ", ".join(shorts)
        uh = (cfg.catbox_userhash or "").strip()
        stats = dict(total=0, uploaded=0, already_proxied=0, repaired=0, missing=0, too_large=0, failed=0,
                     album_added=0, album_failed=0, album_full=False, albums=[])
        if not kinds:
            return stats
        self._album_files_cache.clear()
        self._album_full_shorts.clear()
        rset = set(rids)
        todo = []
        album_pending = []
        verify_queue = []
        for c in e.store.classes():
            if c["routine_id"] not in rset:
                continue
            for a in e.store.assets(c["routine_id"]):
                if a["kind"] not in kinds:
                    continue
                p = self.resolve_local_path(a, cls=c)
                cur_proxy = (a.get("proxy_url") or "").strip()
                if cur_proxy.startswith(("https://", "http://")) and not force:
                    if verify_existing and p and p.exists() and p.stat().st_size > 0 and a["status"] == "done":
                        verify_queue.append((c, a, p, cur_proxy))
                    else:
                        stats["already_proxied"] += 1
                        if shorts and (a.get("proxy_album") or "").strip() not in short_set:
                            album_pending.append(a)
                    continue
                if a["status"] != "done" or not p or not p.exists() or p.stat().st_size <= 0:
                    stats["missing"] += 1
                    continue
                if p.stat().st_size > CATBOX_MAX_BYTES:
                    stats["too_large"] += 1
                    log.warning("☁ Skipped >200 MB file %s (%s)", p.name, human_size(p.stat().st_size))
                    continue
                todo.append((c, a, p))

        def flush_album(final: bool = False):
            if not album_pending or not shorts:
                return
            ar = self.add_to_catbox_album(list(album_pending), cfg.catbox_album,
                                          stop_ev=None if final else stop_ev, ignore_stop=final)
            album_pending.clear()
            stats["album_added"] += ar["added"]
            stats["album_failed"] += ar["failed"]
            for s in ar.get("albums") or ():
                if s not in stats["albums"]:
                    stats["albums"].append(s)
            if ar["full"]:
                stats["album_full"] = True

        stopped = False
        self._manual_catbox_running = True
        try:
            self._check_catbox(stop_ev)
            if verify_queue:
                stale_remote = []
                stale_album: dict[str, list[str]] = {}
                if progress:
                    progress(0, len(verify_queue), f"☁ Verifying {len(verify_queue)} existing Catbox link(s)…")

                def _vwork(item):
                    c, a, p, cur_proxy = item
                    return c, a, p, cur_proxy, self._verify_catbox_remote(cur_proxy, p, stop_ev=stop_ev, settle=False)

                with ThreadPoolExecutor(max_workers=4) as pool:
                    for vi, (c, a, p, cur_proxy, (ok, _rsz, reason)) in enumerate(pool.map(_vwork, verify_queue), 1):
                        if progress:
                            progress(vi, len(verify_queue), f"☁ Verifying existing Catbox links… ({vi}/{len(verify_queue)})")
                        if ok is False:
                            log.warning("☁ Existing Catbox file %s (%s) is %s — replacing …", cur_proxy, p.name, reason)
                            fn = _catbox_filename(cur_proxy)
                            if fn:
                                stale_remote.append(fn)
                                prev_alb = (a.get("proxy_album") or "").strip()
                                if prev_alb:
                                    stale_album.setdefault(prev_alb, []).append(fn)
                            e.store.update_asset(a["id"], proxy_url="", proxy_album="")
                            stats["repaired"] += 1
                            fixed_a = dict(a, proxy_url="", proxy_album="")
                            if p.stat().st_size <= CATBOX_MAX_BYTES:
                                todo.append((c, fixed_a, p))
                            else:
                                stats["too_large"] += 1
                        else:
                            stats["already_proxied"] += 1
                            if shorts and (a.get("proxy_album") or "").strip() not in short_set:
                                album_pending.append(a)
                for alb_s, fns in stale_album.items():
                    if uh and fns:
                        self._remove_from_catbox_album(alb_s, fns, uh)
                if stale_remote and uh:
                    self._delete_catbox_files(stale_remote, uh)
                if stale_remote:
                    e.emit("library_dirty")

            stats["total"] = len(todo)
            log.info("Catbox upload: %d to upload (%d verified/proxied, %d truncated replaced, %d needing album '%s', %d not downloaded yet, %d over 200 MB).",
                     len(todo), stats["already_proxied"], stats["repaired"], len(album_pending), alb_disp or "-", stats["missing"], stats["too_large"])

            for i, (c, a, p) in enumerate(todo, 1):
                self._check_catbox(stop_ev)
                if progress:
                    progress(i, len(todo), f"☁ {c.get('subject', '')} · {p.name}")
                try:
                    state, info = self.upload_asset_catbox(a, force=force, add_album=False, stop_ev=stop_ev)
                    if state == "uploaded":
                        stats["uploaded"] += 1
                        if shorts:
                            album_pending.append(e.store.asset(a["id"]) or dict(a, proxy_url=info, proxy_album=""))
                            if len(album_pending) >= 20 and not stats["album_full"]:
                                flush_album()
                    elif state == "too_large":
                        stats["too_large"] += 1
                        log.warning("☁ Skipped %s: %s", p.name, info)
                    elif state == "missing":
                        stats["missing"] += 1
                    elif state == "already_proxied":
                        stats["already_proxied"] += 1
                except Cancelled:
                    raise
                except Exception as ex:
                    stats["failed"] += 1
                    log.error("☁ Failed uploading %s: %s", p.name, ex)
        except Cancelled:
            stopped = True
            log.info("Catbox upload stopped by user.")
        finally:
            self._manual_catbox_running = False
            if album_pending and shorts and not stats["album_full"]:
                try:
                    flush_album(final=True)
                except Exception as ex:
                    log.debug("Could not flush pending Catbox album additions: %s", ex)
        log.info("Catbox upload %s: %d uploaded, %d already had proxy, %d added to album, %d over 200 MB, %d not downloaded, %d failed.",
                 "stopped" if stopped else "finished", stats["uploaded"], stats["already_proxied"], stats["album_added"],
                 stats["too_large"], stats["missing"], stats["failed"])
        return stats

    # -- info.txt / youtube.url next to the downloads
    def _sidecars(self, job: dict):
        cfg, e = self.e.cfg, self.e
        if not cfg.write_info or cfg.cloud_only:
            return
        cls = job["cls"]
        rid = cls["routine_id"]
        assets = e.store.assets(rid)
        if not any(a["status"] == "done" and (p := e.asset_path(a)) and p.exists() for a in assets):
            return
        planner = Planner(cfg, e.base_dir)
        planner.used = {}
        done = next(p for a in assets
                    if a["status"] == "done" and (p := e.asset_path(a)) and p.exists())
        yts = [a for a in assets if a["kind"] == "youtube"]

        def target(kind, ext):
            pseudo = dict(kind=kind, lang="", idx=1, res=0, label="", ext=ext)
            p = planner.dest(cls, pseudo, dict(n_idx=1, n_lang=1, n_res=1), {}, job["chapter"])
            return p if p.parent.exists() else done.parent / p.name

        try:
            if cfg.write_info:
                acct_lbl = cfg.account_label(e.scanner.account_for_class(cls))
                courses = ", ".join(json.loads(cls.get("courses_json") or "[]"))
                lines = [f"Title:      {cls.get('title', '')}", f"Account:    {acct_lbl}",
                         f"Subject:    {cls.get('subject', '')}",
                         f"Chapter:    {job['chapter']}", f"Summary:    {chapter_with_syllabus(cls, job['chapter'])}",
                         f"Date:       {cls.get('date_text', '')}",
                         f"Platform:   {cls.get('platform', '')}", f"Course:     {courses}",
                         f"Routine ID: {rid}", f"Class page: {e.scanner._href(cls, cfg)}"]
                if cfg.want_youtube:
                    lines += [f"YouTube:    {a['signed_url']}" for a in yts]
                lines += ["", "Syllabus:", cls.get("syllabus") or ""]
                target("info", "txt").write_text("\n".join(lines) + "\n", encoding="utf-8")
        except OSError as ex:
            log.debug("sidecar write failed: %s", ex)

    # -- tidy-up tools
    def reorganize(self, rids, dry_run: bool = False) -> dict:
        """Move already-downloaded files to where the CURRENT layout would put them."""
        jobs, planner = self.plan(rids)
        moved = missing = same = 0
        for j in jobs:
            same_ctr: dict = {}
            for a in self.e.store.assets(j["cls"]["routine_id"]):
                if a["status"] != "done" or not a.get("local_path"):
                    continue
                cur = self.e.asset_path(a)
                if not cur or not cur.exists():
                    missing += 1
                    continue
                planner.used.pop(str(cur).lower(), None)
                new = planner.dest(j["cls"], a, j["ctx"], same_ctr, j["chapter"])
                if new.suffix != cur.suffix:
                    new = new.with_suffix(cur.suffix)
                if new == cur:
                    same += 1
                    continue
                if not dry_run:
                    new.parent.mkdir(parents=True, exist_ok=True)
                    if new.exists():
                        new = new.with_name(f"{new.stem} [{a['id']}]{new.suffix}")
                    shutil.move(str(cur), str(new))
                    self.e.store.update_asset(a["id"], local_path=self.e.store_path(new))
                moved += 1
        return dict(moved=moved, unchanged=same, missing=missing)

    def relink(self, rids) -> dict:
        """Find files that already exist at their planned path (e.g. after moving the folder) and mark them done."""
        jobs, _ = self.plan(rids)
        linked = 0
        for j in jobs:
            for a, dest in j["items"]:
                cur_p = self.e.asset_path(a)
                cur_exists = bool(cur_p and cur_p.exists())
                if (a["status"] != "done" or not cur_exists) and dest.exists() and verify_file(dest, a["kind"]):
                    sz = dest.stat().st_size
                    self.e.store.update_asset(a["id"], status="done", local_path=self.e.store_path(dest), bytes_done=sz, bytes_total=sz)
                    linked += 1
        self.e.emit("library_dirty")
        return dict(linked=linked)


INDEX_TEMPLATE = r'''<!doctype html>
<html lang="en">
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1,viewport-fit=cover">
<meta name="robots" content="noindex">
<title>Course Archive</title>
<style>
:root{
  color-scheme:light;
  --bg:#f6f7f9;--surf:#ffffff;--well:#f9fafb;--soft:#f2f4f7;
  --bd:#eaecf0;--bd-in:#d0d5dd;--bd-div:#f2f4f7;
  --sh:0 1px 2px rgba(16,24,40,.04);
  --fg:#101828;--fg2:#344054;--mut:#667085;
  --ink:#101828;--ink-fg:#ffffff;
  --blue:#1570ef;--blue-top:#2e90fa;--blue-soft:#eff4ff;
  --r:14px;--font:"Inter",system-ui,-apple-system,"Segoe UI",Roboto,"Helvetica Neue",Arial,sans-serif
}
:root[data-theme="dark"]{
  color-scheme:dark;
  --bg:#090a0d;--surf:#111318;--well:#171a21;--soft:#1e222b;
  --bd:#222630;--bd-in:#323846;--bd-div:#1b1e27;
  --sh:0 1px 3px rgba(0,0,0,.45);
  --fg:#f8fafc;--fg2:#cbd5e1;--mut:#94a3b8;
  --ink:#f8fafc;--ink-fg:#090a0d;
  --blue:#3b82f6;--blue-top:#60a5fa;--blue-soft:rgba(59,130,246,.14)
}
*{box-sizing:border-box;-webkit-tap-highlight-color:transparent}
html{scroll-behavior:smooth}
body{margin:0;background:var(--bg);color:var(--fg);font:14px/1.55 var(--font);-webkit-font-smoothing:antialiased}
button,input,select{font:inherit;color:inherit}
:root[data-theme="dark"] select option,:root[data-theme="dark"] select optgroup{background:var(--surf);color:var(--fg)}
button{cursor:pointer;border:none;background:none;padding:0}
svg{display:block;flex-shrink:0}

/* App Frame: Slim Utility Rail + Crisp White Workspace */
.app{max-width:1360px;margin:16px auto;padding:0 16px;min-width:0}
.frame{background:var(--surf);border:1px solid var(--bd);border-radius:18px;box-shadow:0 4px 20px rgba(16,24,40,.04);display:grid;grid-template-columns:56px minmax(0,1fr);min-height:calc(100vh - 32px);overflow:hidden}
.rail{border-right:1px solid var(--bd);padding:14px 0;display:flex;flex-direction:column;align-items:center;gap:6px;background:var(--surf)}
.rail-logo{width:32px;height:32px;border-radius:9px;background:var(--ink);color:var(--ink-fg);display:grid;place-items:center;margin-bottom:10px}
.rbtn{width:36px;height:36px;border-radius:9px;color:var(--mut);display:grid;place-items:center;transition:color .12s}
.rbtn:hover{background:var(--soft);color:var(--fg)}
.rbtn.on{background:var(--soft);color:var(--fg)}
.rail-sep{width:24px;height:1px;background:var(--bd);margin:4px 0}
.rail-bot{margin-top:auto;display:grid;gap:6px}
.main{padding:20px 24px 28px;min-width:0}

/* Page Header */
.phead{display:flex;align-items:center;justify-content:space-between;gap:14px;flex-wrap:wrap;margin-bottom:16px}
.phead-l{display:flex;align-items:center;gap:10px;min-width:0}
.m-logo{display:none;width:30px;height:30px;border-radius:8px;background:var(--ink);color:var(--ink-fg);place-items:center;flex-shrink:0}
.phead h1{margin:0;font-size:18px;font-weight:600;letter-spacing:-.02em;line-height:1.25;color:var(--fg)}
.phead .sub{margin-top:2px;font-size:12.5px;color:var(--mut);font-variant-numeric:tabular-nums}
.phead-r{display:flex;align-items:center;gap:8px;flex-wrap:wrap}
.pill-btn{height:34px;padding:0 12px;border:1px solid var(--bd-in);border-radius:8px;background:var(--surf);font-size:13px;font-weight:500;color:var(--fg2);box-shadow:var(--sh);display:inline-flex;align-items:center;gap:6px;white-space:nowrap;transition:border-color .12s,color .12s}
.pill-btn:hover{background:var(--well);color:var(--fg)}
.pill-btn.on{background:var(--blue-soft);border-color:var(--blue);color:var(--blue)}
.icon-btn{width:34px;height:34px;padding:0;justify-content:center}

/* Modular Bento Control Row: Subjects + Courses */
.bento{display:grid;grid-template-columns:minmax(0,1.25fr) minmax(0,.95fr);gap:16px;margin-bottom:16px;align-items:stretch}
.card-box{background:var(--surf);border:1px solid var(--bd);border-radius:var(--r);padding:16px 18px;box-shadow:var(--sh);display:flex;flex-direction:column;min-width:0}
.box-h{display:flex;align-items:center;justify-content:space-between;gap:10px;margin-bottom:10px}
.box-h h2{margin:0;font-size:14.5px;font-weight:600;color:var(--fg);letter-spacing:-.01em}
.box-trig{display:flex;align-items:center;gap:8px;flex:1;min-width:0;text-align:left;pointer-events:none;cursor:default}
.mob-meta,.chev{display:none}
.box-h .links{display:flex;align-items:center;gap:10px;font-size:12.5px;font-weight:500}
.box-h .links button{color:var(--blue)}
.box-h .links button:hover{text-decoration:underline}

/* Subjects Breakdown Card */
.stat-lbl{font-size:12px;color:var(--mut)}
.stat-val{font-size:26px;font-weight:650;letter-spacing:-.025em;line-height:1.15;font-variant-numeric:tabular-nums;color:var(--fg);margin:2px 0 12px}
.segbar{height:9px;border-radius:999px;background:var(--soft);display:flex;overflow:hidden;gap:2px;margin-bottom:14px}
.segbar i{display:block;height:100%;min-width:4px;border-radius:999px;transition:opacity .15s,width .25s}
.segbar i.dim{opacity:.25}
.subj-grid{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:6px 10px;margin-bottom:14px}
.schip{display:flex;align-items:center;justify-content:space-between;gap:8px;padding:6px 10px;border:1px solid var(--bd);border-radius:9px;background:var(--surf);font-size:12.5px;color:var(--fg2);text-align:left;transition:border-color .12s;min-width:0}
.schip:hover{background:var(--well);border-color:var(--bd-in)}
.schip.on{border-color:var(--blue);background:var(--blue-soft);color:var(--fg);font-weight:600}
.schip-l{display:flex;align-items:center;gap:7px;min-width:0}
.schip-l span{overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.schip i{width:7px;height:7px;border-radius:50%;flex-shrink:0}
.schip .scnt{font-size:12px;color:var(--mut);font-variant-numeric:tabular-nums;flex-shrink:0}
.wide-btn{margin-top:auto;width:100%;height:34px;border:1px solid var(--bd-in);border-radius:8px;background:var(--surf);font-size:12.5px;font-weight:550;color:var(--fg);display:inline-flex;align-items:center;justify-content:center;gap:6px;box-shadow:var(--sh);transition:border-color .12s}
.wide-btn:hover{background:var(--well)}

/* Courses List Card */
.crs-stack{display:grid;gap:7px}
.crs-row{display:flex;align-items:center;gap:11px;padding:9px 11px;border:1px solid var(--bd);border-radius:10px;background:var(--surf);cursor:pointer;user-select:none;transition:border-color .12s}
.crs-row:hover{background:var(--well);border-color:var(--bd-in)}
.crs-row input{appearance:none;-webkit-appearance:none;width:17px;height:17px;border:1.5px solid var(--bd-in);border-radius:5px;background:var(--surf);display:grid;place-items:center;flex-shrink:0;cursor:pointer;transition:.12s}
.crs-row input:checked{background:var(--blue);border-color:var(--blue)}
.crs-row input:checked::after{content:"";width:8px;height:5px;border-left:1.9px solid #fff;border-bottom:1.9px solid #fff;transform:rotate(-45deg) translate(.5px,-.5px)}
.crs-info{flex:1;min-width:0}
.crs-name{font-size:13px;font-weight:550;color:var(--fg);line-height:1.35}
.crs-row.off .crs-name{color:var(--mut)}
.crs-cnt{font-size:12px;color:var(--mut);font-variant-numeric:tabular-nums;margin-top:1px}

/* Lectures Table Card */
.tbl-card{background:var(--surf);border:1px solid var(--bd);border-radius:var(--r);box-shadow:var(--sh);overflow:hidden}
.tbl-bar{padding:14px 18px;display:flex;align-items:center;justify-content:space-between;gap:12px;flex-wrap:wrap}
.tbl-bar-l{display:flex;align-items:center;gap:10px;min-width:0}
.tbl-bar-l h2{margin:0;font-size:15px;font-weight:600;color:var(--fg)}
.count-pill{padding:2px 9px;border-radius:999px;background:var(--soft);font-size:12px;font-weight:550;color:var(--fg2);font-variant-numeric:tabular-nums}
.tbl-bar-r{display:flex;align-items:center;gap:8px;flex-wrap:wrap;flex:1;justify-content:flex-end;min-width:240px}
.search{position:relative;flex:1;min-width:190px;max-width:340px;display:flex;align-items:center}
.search .ico{position:absolute;left:10px;color:var(--mut);pointer-events:none}
#q{width:100%;height:34px;padding:0 30px 0 32px;border:1px solid var(--bd-in);border-radius:8px;background:var(--surf);color:var(--fg);font-size:13px;outline:none;box-shadow:var(--sh);transition:border-color .15s,box-shadow .15s}
#q::placeholder{color:var(--mut)}
#q:focus{border-color:var(--blue);box-shadow:0 0 0 3px rgba(21,112,239,.12)}
#q::-webkit-search-cancel-button{-webkit-appearance:none}
.clr{position:absolute;right:5px;width:22px;height:22px;border-radius:50%;color:var(--mut);display:none;place-items:center}
.clr.on{display:grid}.clr:hover{background:var(--soft);color:var(--fg)}
.chap-sel,.flt-sel{height:34px;padding:0 10px;border:1px solid var(--bd-in);border-radius:8px;background:var(--surf);color:var(--fg);font-size:12.5px;font-weight:550;box-shadow:var(--sh);cursor:pointer;text-overflow:ellipsis;outline:none;transition:border-color .15s,background .15s,color .15s}
.chap-sel{max-width:230px}
.flt-sel{max-width:190px;min-width:0}
.chap-sel:focus,.flt-sel:focus{border-color:var(--blue)}
.chap-sel.on,.flt-sel.on{border-color:var(--blue);background:var(--blue-soft);color:var(--blue);font-weight:600}
.chap-sel:disabled,.flt-sel:disabled{opacity:.52;cursor:not-allowed}
.flt-sel[hidden],.qbar-pills[hidden]{display:none}
#bm-btn.on{border-color:var(--blue);background:var(--blue-soft);color:var(--blue)}
.qbar{padding:0 18px 12px;display:flex;align-items:center;justify-content:space-between;gap:8px;flex-wrap:wrap}
.qbar-pills{display:flex;align-items:center;gap:8px;flex-wrap:nowrap;min-width:0}
.qtokens{display:flex;align-items:center;gap:6px;flex-wrap:wrap;font-size:11.5px;color:var(--mut)}
.ptok{display:inline-flex;align-items:center;gap:4px;padding:2px 8px;border-radius:6px;background:var(--blue-soft);color:var(--blue);font-weight:600;font-size:11.5px}
.qhint{font-size:11.5px;color:var(--mut)}
.qhint code{font-family:ui-monospace,SFMono-Regular,Menlo,monospace;font-size:11px;background:var(--soft);padding:1px 5px;border-radius:4px;color:var(--fg2)}
mark.hl{background:#fef08a;color:#101828;border-radius:3px;padding:0 2px;font-weight:inherit}
:root[data-theme="dark"] mark.hl{background:rgba(250,204,21,.28);color:#fef08a}

/* Table Header & Rows */
.thead{display:grid;grid-template-columns:62px minmax(0,1fr) 168px 210px 132px;gap:14px;padding:10px 18px;background:var(--well);border-top:1px solid var(--bd);border-bottom:1px solid var(--bd);font-size:12px;font-weight:550;color:var(--mut)}
.thead .r{text-align:right}
.tbody{display:block}
.trow{display:grid;grid-template-columns:62px minmax(0,1fr) 168px 210px 132px;gap:14px;padding:14px 18px;border-bottom:1px solid var(--bd-div);align-items:start;content-visibility:auto;contain-intrinsic-size:auto 110px}
.trow:last-child{border-bottom:none}
.trow:hover{background:var(--well)}
.c-no{display:flex;align-items:center;gap:4px;font-size:12.5px;color:var(--mut);font-variant-numeric:tabular-nums;padding-top:1px}
.bm-star{display:inline-grid;place-items:center;width:24px;height:24px;border-radius:6px;color:var(--mut);font-size:14px;line-height:1;flex-shrink:0;transition:background .12s,color .12s}
.bm-star:hover{background:var(--soft);color:#f59e0b}
.bm-star.on{color:#f59e0b}
.c-main{min-width:0;overflow-wrap:anywhere}
.mob-top{display:none;align-items:center;justify-content:space-between;gap:8px;margin-bottom:6px;flex-wrap:wrap}
.mob-top-r{display:inline-flex;align-items:center;gap:6px;flex-shrink:0}
.c-title{margin:0;font-size:14.5px;font-weight:600;line-height:1.38;color:var(--fg)}
.c-chap{margin-top:3px;font-size:13px;font-weight:500;color:var(--fg2);cursor:pointer;display:inline-block;border-radius:4px;transition:color .12s}
.c-chap:hover,.c-chap.on{color:var(--blue);text-decoration:underline}
.syl{margin-top:6px;padding:2px 0 2px 10px;border-left:2px solid var(--bd-in);font-size:12.5px;line-height:1.55;color:var(--mut)}
.syl p{margin:0}.syl p+p{margin-top:3px}
.c-cat{padding-top:2px;min-width:0}
.badge{display:inline-flex;align-items:center;gap:6px;padding:3px 10px 3px 8px;border-radius:999px;font-size:12px;font-weight:550;line-height:1.35;max-width:100%}
.badge i{width:5.5px;height:5.5px;border-radius:50%;flex-shrink:0}
.badge span{overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.b-phy{background:#eef4ff;color:#1d4ed8}.b-phy i{background:#1570ef}
.b-che{background:#ecfdf3;color:#027a48}.b-che i{background:#12b76a}
.b-mat{background:#f4f3ff;color:#5925dc}.b-mat i{background:#7a5af8}
.b-bio{background:#f0fdfa;color:#0f766e}.b-bio i{background:#14b8a6}
.b-ict{background:#f0f9ff;color:#0369a1}.b-ict i{background:#0ea5e9}
.b-ban{background:#fffaeb;color:#b54708}.b-ban i{background:#f59e0b}
.b-eng{background:#fff1f3;color:#c01048}.b-eng i{background:#f04438}
.b-oth{background:var(--soft);color:var(--fg2)}.b-oth i{background:var(--mut)}
:root[data-theme="dark"] .b-phy{background:rgba(21,112,239,.18);color:#93c5fd}
:root[data-theme="dark"] .b-che{background:rgba(18,183,106,.18);color:#6ee7b7}
:root[data-theme="dark"] .b-mat{background:rgba(122,90,248,.18);color:#c4b5fd}
:root[data-theme="dark"] .b-bio{background:rgba(20,184,166,.18);color:#5eead4}
:root[data-theme="dark"] .b-ict{background:rgba(14,165,233,.18);color:#7dd3fc}
:root[data-theme="dark"] .b-ban{background:rgba(245,158,11,.18);color:#fcd34d}
:root[data-theme="dark"] .b-eng{background:rgba(240,68,56,.18);color:#fda4af}
.c-meta{min-width:0;font-variant-numeric:tabular-nums}
.c-meta .d1{font-size:13px;font-weight:550;color:var(--fg);line-height:1.35}
.c-meta .d2{font-size:12px;color:var(--mut);line-height:1.35;margin-top:2px;overflow-wrap:anywhere}
.c-acts{display:flex;flex-direction:column;align-items:flex-end;gap:6px}
.act{min-height:32px;padding:5px 11px;border-radius:8px;font-size:12.5px;font-weight:550;text-decoration:none;display:inline-flex;align-items:center;gap:6px;border:1px solid var(--bd-in);color:var(--fg);background:var(--surf);box-shadow:var(--sh);white-space:nowrap;transition:border-color .12s}
.act:hover{background:var(--well)}
.act.primary svg{color:var(--blue)}
.no-link{font-size:12px;color:var(--mut);font-style:italic}
.dup-note{font-size:11px;line-height:1.25;color:var(--mut);text-align:right;max-width:132px;white-space:normal}

.empty{padding:46px 20px;text-align:center;color:var(--mut)}
.empty button{margin-top:12px}
#top{position:fixed;right:18px;bottom:18px;z-index:25;width:40px;height:40px;border-radius:50%;background:var(--surf);border:1px solid var(--bd-in);color:var(--fg);box-shadow:0 4px 14px rgba(16,24,40,.12);display:none;place-items:center}
#top.on{display:grid}
footer{padding:16px 24px 0;display:flex;justify-content:space-between;align-items:center;flex-wrap:wrap;gap:8px;font-size:12px;color:var(--mut)}

/* First-visit Joke Checkout Modal */
.pw-bg{position:fixed;inset:0;z-index:60;background:rgba(9,10,13,.66);backdrop-filter:blur(6px);-webkit-backdrop-filter:blur(6px);display:none;place-items:center;padding:16px;opacity:0;transition:opacity .35s ease}
.pw-bg.on{display:grid;opacity:1}
.pw-bg.fade{opacity:0;pointer-events:none}
.pw-card{width:100%;max-width:440px;background:var(--surf);border:1px solid var(--bd);border-radius:16px;padding:22px;box-shadow:0 20px 55px rgba(0,0,0,.32);color:var(--fg)}
@keyframes pwShake{0%,100%{transform:translateX(0)}18%{transform:translateX(-8px) rotate(-1deg)}36%{transform:translateX(8px) rotate(1deg)}54%{transform:translateX(-6px) rotate(-.6deg)}72%{transform:translateX(5px) rotate(.6deg)}90%{transform:translateX(-2px)}}
.pw-card.shake{animation:pwShake .45s ease}
.pw-tag{display:inline-flex;align-items:center;gap:6px;padding:3px 9px;border-radius:999px;background:var(--blue-soft);color:var(--blue);font-size:11.5px;font-weight:650;margin-bottom:10px}
.pw-title{margin:0;font-size:18px;font-weight:650;letter-spacing:-.02em}
.pw-sub{margin:4px 0 14px;font-size:13px;color:var(--mut)}
.pw-rows{border:1px solid var(--bd);border-radius:11px;background:var(--well);padding:8px 12px;margin-bottom:14px;display:grid;gap:7px}
.pw-row{display:flex;justify-content:space-between;align-items:center;gap:12px;font-size:12.5px;color:var(--fg2)}
.pw-row span:last-child{font-variant-numeric:tabular-nums;font-weight:600;color:var(--fg);white-space:nowrap}
.pw-tot{border-top:1px dashed var(--bd-in);margin-top:2px;padding-top:8px;display:flex;justify-content:space-between;align-items:center;font-size:14px;font-weight:700;color:var(--fg)}
.pw-msg{display:none;padding:12px 14px;border-radius:10px;background:var(--soft);border:1px solid var(--bd);font-size:14px;font-weight:600;text-align:center;color:var(--fg);margin-bottom:14px;line-height:1.45}
.pw-msg.on{display:block}
.pw-acts{display:grid;gap:8px}
.pw-btn-pay{height:40px;border-radius:10px;background:var(--blue);color:#fff;font-size:13.5px;font-weight:650;transition:opacity .15s}
.pw-btn-pay:hover{opacity:.92}
.pw-btn-skip{height:38px;border-radius:10px;border:1px solid var(--bd-in);background:var(--surf);color:var(--fg2);font-size:13px;font-weight:550;transition:background .15s,color .15s}
.pw-btn-skip:hover{background:var(--well);color:var(--fg)}
.pw-btn-pay:disabled,.pw-btn-skip:disabled,.pw-btn-udv:disabled{opacity:.55;cursor:default}
.pw-btn-udv{margin-top:2px;padding:6px 8px;border-radius:8px;font-size:12px;color:var(--mut);text-align:center;transition:color .12s,background .12s}
.pw-btn-udv:hover:not(:disabled){color:var(--blue);text-decoration:underline;background:var(--well)}

.m-pay{display:none}
/* Tablet & Android Mobile Responsive Rules */
@media(max-width:899px){
  .m-pay{display:inline-flex}
  .app{margin:0;padding:0}
  .frame{border:none;border-radius:0;box-shadow:none;grid-template-columns:minmax(0,1fr);min-height:100vh;background:var(--bg);overflow:visible}
  .rail{display:none}
  .main{padding:0 0 64px}
  .m-logo{display:grid}
  .phead{position:sticky;top:0;z-index:25;background:var(--surf);border-bottom:1px solid var(--bd);padding:10px 12px;margin:0 0 12px;gap:8px;flex-wrap:nowrap}
  .phead-l{min-width:0;flex:1;gap:8px}
  .phead-l>div:last-child{min-width:0;overflow:hidden}
  .phead h1{font-size:15px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
  .phead .sub{font-size:11px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
  .phead-r{flex-wrap:nowrap;flex-shrink:0;gap:5px}
  .pill-btn{height:32px;padding:0 9px;font-size:12px}
  .icon-btn{width:32px;padding:0}
  .bento{grid-template-columns:minmax(0,1fr);gap:10px;margin:0 12px 10px}
  .card-box{padding:12px 14px}
  .box-h{margin-bottom:0}
  .box-trig{pointer-events:auto;cursor:pointer;width:100%;justify-content:space-between}
  .mob-meta{display:inline-flex;align-items:center;margin-left:auto;padding:2px 8px;border-radius:999px;background:var(--soft);font-size:12px;font-weight:550;color:var(--fg2);white-space:nowrap}
  .mob-meta.on{background:var(--blue-soft);color:var(--blue)}
  .chev{display:block;color:var(--mut);transition:transform .16s;flex-shrink:0}
  .mob-acc.open .chev{transform:rotate(180deg)}
  #subj-card .stat-lbl,#subj-card .stat-val,#subj-active{display:none}
  #subj-card .segbar{margin:10px 0 0}
  #subj-card.open .segbar{margin-bottom:12px}
  .acc-body{display:none;margin-top:12px}
  .mob-acc.open .acc-body{display:block}
  #crs-card .box-h{flex-wrap:wrap}
  #crs-card .acc-links{display:none;width:100%;padding-top:8px;justify-content:flex-end}
  #crs-card.open .acc-links{display:flex}
  .subj-grid{grid-template-columns:repeat(2,minmax(0,1fr))}
  .tbl-card{margin:0 12px}
  .tbl-bar{padding:12px 14px;gap:10px}
  .qbar{padding:0 14px 12px;gap:0}
  .qbar.mob-empty{display:none}
  .qbar-pills{width:100%;gap:8px}
  .qtokens{display:none}
  .qtokens.has-tok{display:flex;margin-top:8px}
  .qhint{display:none}
  .tbl-bar-l{flex:1;min-width:0}
  .tbl-bar-r{flex:1 1 100%;min-width:0;display:flex;gap:8px;justify-content:stretch;flex-wrap:wrap}
  .search{flex:1 1 200px;max-width:none;min-width:0}
  #q{height:38px;font-size:16px}
  .chap-sel,.flt-sel,#bm-btn{height:38px;flex-shrink:0}
  .chap-sel{flex:1;max-width:none;min-width:140px}
  .flt-sel{flex:1 1 0;max-width:none;min-width:0}
  .thead{display:none}
  .trow{display:flex;flex-wrap:wrap;align-items:center;justify-content:space-between;gap:10px 12px;padding:14px}
  .c-no,.c-cat{display:none}
  .c-main{flex:1 1 100%;min-width:0}
  .mob-top{display:flex;align-items:center;justify-content:space-between;gap:8px;margin-bottom:6px;flex-wrap:nowrap}
  .mob-date{font-size:12px;color:var(--mut);font-variant-numeric:tabular-nums;white-space:nowrap;flex-shrink:0}
  .c-title{font-size:15px}
  .c-meta{flex:1 1 150px;min-width:0}
  .c-meta .d1{display:none}
  .c-meta .d2{margin-top:0}
  .c-acts{flex:0 0 auto;max-width:100%;flex-direction:row;flex-wrap:wrap;align-items:center;justify-content:flex-end;margin-left:auto}
  .act{min-height:34px;padding:5px 12px}
  .dup-note{flex:1 0 100%;max-width:100%;text-align:right;font-size:11.5px;margin-top:-2px}
  footer{margin:0 12px;padding:14px 2px 0}
}
</style>

<div class="app">
  <div class="frame">
    <aside class="rail" aria-label="Quick Navigation">
      <div class="rail-logo" aria-hidden="true">
        <svg width="16" height="16" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.1" stroke-linecap="round" stroke-linejoin="round"><path d="M4 19.5v-15A2.5 2.5 0 0 1 6.5 2H20v20H6.5a2.5 2.5 0 0 1 0-5H20"/></svg>
      </div>
      <button class="rbtn on" id="r-all" title="Show all classes">
        <svg width="17" height="17" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.9" stroke-linecap="round" stroke-linejoin="round"><path d="M3 10.5 12 3l9 7.5V20a1 1 0 0 1-1 1h-5v-6H9v6H4a1 1 0 0 1-1-1z"/></svg>
      </button>
      <button class="rbtn" id="r-subj" title="Jump to Subjects">
        <svg width="17" height="17" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.9" stroke-linecap="round" stroke-linejoin="round"><rect width="7" height="7" x="3" y="3" rx="1.5"/><rect width="7" height="7" x="14" y="3" rx="1.5"/><rect width="7" height="7" x="14" y="14" rx="1.5"/><rect width="7" height="7" x="3" y="14" rx="1.5"/></svg>
      </button>
      <button class="rbtn" id="r-crs" title="Jump to Courses">
        <svg width="17" height="17" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.9" stroke-linecap="round" stroke-linejoin="round"><path d="M9 11l3 3L22 4"/><path d="M21 12v7a2 2 0 0 1-2 2H5a2 2 0 0 1-2-2V5a2 2 0 0 1 2-2h11"/></svg>
      </button>
      <button class="rbtn" id="r-search" title="Search (/)">
        <svg width="17" height="17" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.9" stroke-linecap="round" stroke-linejoin="round"><circle cx="11" cy="11" r="8"/><path d="m21 21-4.3-4.3"/></svg>
      </button>
      <button class="rbtn" id="r-pay" title="Enrollment Checkout (৳58,500)">
        <svg width="17" height="17" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.9" stroke-linecap="round" stroke-linejoin="round"><rect width="20" height="12" x="2" y="6" rx="2"/><circle cx="12" cy="12" r="2.5"/><path d="M6 12h.01M18 12h.01"/></svg>
      </button>
      <div class="rail-bot">
        <div class="rail-sep"></div>
        <button class="rbtn" id="r-thm" title="Toggle theme"></button>
      </div>
    </aside>

    <div class="main">
      <header class="phead">
        <div class="phead-l">
          <div class="m-logo" aria-hidden="true">
            <svg width="15" height="15" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.1" stroke-linecap="round" stroke-linejoin="round"><path d="M4 19.5v-15A2.5 2.5 0 0 1 6.5 2H20v20H6.5a2.5 2.5 0 0 1 0-5H20"/></svg>
          </div>
          <div>
            <h1>Course Archive</h1>
            <div class="sub" id="sub"></div>
          </div>
        </div>
        <div class="phead-r">
          <button class="pill-btn" id="srt" title="Change sort order">Newest</button>
          <button class="pill-btn icon-btn m-pay" id="m-pay" title="Enrollment Checkout (৳58,500)" aria-label="Enrollment Checkout">
            <svg width="15" height="15" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.9" stroke-linecap="round" stroke-linejoin="round"><rect width="20" height="12" x="2" y="6" rx="2"/><circle cx="12" cy="12" r="2.5"/><path d="M6 12h.01M18 12h.01"/></svg>
          </button>
          <button class="pill-btn icon-btn" id="thm" title="Toggle theme" aria-label="Toggle theme"></button>
        </div>
      </header>

      <section class="bento" id="bento" aria-label="Course and Subject Filters">
        <div class="card-box mob-acc open" id="subj-card">
          <div class="box-h">
            <button class="box-trig" id="subj-trig" type="button" aria-expanded="true">
              <h2>Subjects</h2>
              <span class="mob-meta" id="mob-subj-lbl">All (0)</span>
              <svg class="chev" width="15" height="15" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="m6 9 6 6 6-6"/></svg>
            </button>
            <div class="links" id="subj-active"></div>
          </div>
          <div class="stat-lbl">Total Lectures</div>
          <div class="stat-val" id="stat-total">0</div>
          <div class="segbar" id="segbar" aria-hidden="true"></div>
          <div class="acc-body">
            <div class="subj-grid" id="subj-grid"></div>
            <button class="wide-btn" id="all-subj">All Subjects</button>
          </div>
        </div>

        <div class="card-box mob-acc" id="crs-card">
          <div class="box-h">
            <button class="box-trig" id="crs-trig" type="button" aria-expanded="false">
              <h2 id="c-title">Courses</h2>
              <span class="mob-meta" id="mob-crs-lbl">All active</span>
              <svg class="chev" width="15" height="15" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="m6 9 6 6 6-6"/></svg>
            </button>
            <div class="links acc-links"><button id="c-all">All</button><button id="c-none">None</button></div>
          </div>
          <div class="acc-body">
            <div class="crs-stack" id="courses"></div>
          </div>
        </div>
      </section>

      <section class="tbl-card" id="lectures" aria-label="Lecture list">
        <div class="tbl-bar">
          <div class="tbl-bar-l">
            <h2>Lectures</h2>
            <span class="count-pill" id="count-pill"></span>
          </div>
          <div class="tbl-bar-r">
            <div class="search">
              <svg class="ico" width="14" height="14" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><circle cx="11" cy="11" r="8"/><path d="m21 21-4.3-4.3"/></svg>
              <input id="q" type="search" placeholder="Search title, ch 4, lec 2, hm-39, 1st paper, ex 3.1… (/)" autocomplete="off">
              <button class="clr" id="clr" title="Clear search" aria-label="Clear search">
                <svg width="13" height="13" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round"><path d="M18 6 6 18M6 6l12 12"/></svg>
              </button>
            </div>
            <select class="chap-sel" id="chap-sel" aria-label="Filter by chapter"><option value="">All Chapters</option></select>
            <button class="pill-btn" id="bm-btn" type="button" title="Filter to starred lectures">&#9733; Starred</button>
          </div>
        </div>

        <div class="qbar" id="qbar">
          <div class="qbar-pills" id="qbar-filters">
            <select class="flt-sel" id="paper-sel" aria-label="Filter by paper"><option value="0">All Papers</option></select>
            <select class="flt-sel" id="kind-sel" aria-label="Filter by class type"><option value="">All Types</option></select>
          </div>
          <div class="qtokens" id="qtokens"></div>
        </div>

        <div class="thead" aria-hidden="true">
          <div>No</div>
          <div>Class Details &amp; Syllabus</div>
          <div>Subject</div>
          <div>Date &amp; Course</div>
          <div class="r">Resources</div>
        </div>
        <div class="tbody" id="list"></div>
      </section>

      <footer>
        <span id="foot-info">Offline archive &middot; Press / to search</span>
        <span id="foot-range"></span>
      </footer>
    </div>
  </div>
</div>

<button id="top" title="Back to top" aria-label="Back to top">
  <svg width="16" height="16" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="m18 15-6-6-6 6"/></svg>
</button>

<div class="pw-bg" id="pw" role="dialog" aria-modal="true" aria-labelledby="pw-title">
  <div class="pw-card" id="pw-card">
    <div class="pw-tag">ENROLLMENT CHECKOUT</div>
    <h2 class="pw-title" id="pw-title">Unlock Full Course Archive</h2>
    <p class="pw-sub" id="pw-sub">Complete payment for all 4 courses to access the full library:</p>
    <div class="pw-rows" id="pw-rows">
      <div class="pw-row"><span>Class 11 Prime Batch [Combo]</span><span>&#2547;22,000</span></div>
      <div class="pw-row"><span>HSC&#39;27 2nd Year Progressive Batch [Combo]</span><span>&#2547;18,000</span></div>
      <div class="pw-row"><span>HSC Bangla-English Full Course Combo With Books</span><span>&#2547;13,000</span></div>
      <div class="pw-row"><span>HSC ICT Full Course Combo With Books</span><span>&#2547;5,500</span></div>
      <div class="pw-tot"><span>Total Due</span><span>&#2547;58,500</span></div>
    </div>
    <div class="pw-msg" id="pw-msg" aria-live="polite"></div>
    <div class="pw-acts" id="pw-acts">
      <button class="pw-btn-pay" id="pw-pay" type="button">Pay &#2547;58,500</button>
      <button class="pw-btn-skip" id="pw-skip" type="button">I don&#39;t wanna pay</button>
      <button class="pw-btn-udv" id="pw-udv" type="button">Actually buy from udvash.com &#8599;</button>
    </div>
  </div>
</div>

<script>
const DATA = __DATA__;
const $ = id => document.getElementById(id);
const esc = s => String(s).replace(/[&<>"']/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const escRe = s => String(s).replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
const THM_KEY = 'class-shelf-theme';
const BM_KEY = 'class-shelf-bm';
const GA_ID = __GA_ID__;
const BY_K = new Map(DATA.map(c => [c.k, c]));
let bmSet = new Set();
try { bmSet = new Set(JSON.parse(localStorage.getItem(BM_KEY) || '[]')); } catch (e) {}
function saveBm() { try { localStorage.setItem(BM_KEY, JSON.stringify([...bmSet])); } catch (e) {} }

const isHosted = /^https?:$/i.test(location.protocol || '') &&
  !/^(localhost|127\.0\.0\.1|0\.0\.0\.0|\[::1\])$/i.test(location.hostname || '');
const clip = (v, n = 100) => {
  const s = v == null ? '' : String(v).trim();
  return s.length > n ? s.slice(0, n) : s;
};
let track = () => {};
const SESS = {
  loadedAt: Date.now(),
  visSince: (typeof document !== 'undefined' && document.visibilityState === 'hidden') ? null : Date.now(),
  activeMs: 0,
  lecturesOpened: 0,
  notesOpened: 0,
  videosOpened: 0,
  searchesCount: 0,
  filtersUsed: 0,
  starsAdded: 0,
  maxScroll: 0,
  scrollSent: new Set(),
  summarySent: false,
  pwShownAt: 0,
  pwTrigger: '',
};
if (GA_ID && isHosted) {
  window.dataLayer = window.dataLayer || [];
  window.gtag = function(){ window.dataLayer.push(arguments); };
  window.gtag('js', new Date());
  window.gtag('config', GA_ID, { page_title: document.title, page_path: location.pathname || '/' });
  const s = document.createElement('script');
  s.async = true;
  s.src = 'https://www.googletagmanager.com/gtag/js?id=' + encodeURIComponent(GA_ID);
  if (document.head) document.head.appendChild(s);
  track = (name, params = {}) => {
    try {
      const clean = {};
      for (const [k, v] of Object.entries(params)) {
        clean[k] = typeof v === 'string' ? clip(v, 100) : v;
      }
      window.gtag('event', name, clean);
    } catch (e) {}
  };
  try {
    const vc = (parseInt(localStorage.getItem('class-shelf-vc') || '0', 10) || 0) + 1;
    localStorage.setItem('class-shelf-vc', String(vc));
    const prevTs = parseInt(localStorage.getItem('class-shelf-last') || '0', 10) || 0;
    const nowTs = Date.now();
    localStorage.setItem('class-shelf-last', String(nowTs));
    const daysSinceLast = prevTs ? Math.floor((nowTs - prevTs) / 86400000) : -1;
    const now = new Date(nowTs);
    const hr = now.getHours();
    const studyPeriod = hr < 6 ? 'late_night' : hr < 12 ? 'morning' : hr < 18 ? 'afternoon' : 'evening';
    const vw = typeof window !== 'undefined' && window.innerWidth ? window.innerWidth : 0;
    const vh = typeof window !== 'undefined' && window.innerHeight ? window.innerHeight : 0;
    const deviceForm = !vw ? 'unknown' : vw < 768 ? 'mobile' : vw <= 1024 ? 'tablet' : 'desktop';
    const conn = typeof navigator !== 'undefined' ? (navigator.connection || navigator.mozConnection || navigator.webkitConnection) : null;
    let refHost = 'direct';
    try { if (document.referrer) refHost = new URL(document.referrer).hostname || 'direct'; } catch (e) {}
    let shareTag = '';
    try {
      const sp = new URLSearchParams(location.search || '');
      shareTag = sp.get('ref') || sp.get('utm_source') || sp.get('from') || '';
    } catch (e) {}
    const sysDark = typeof matchMedia === 'function' && matchMedia('(prefers-color-scheme: dark)').matches;
    const pwStatus = localStorage.getItem('class-shelf-pw') || 'first_visit';
    const curTheme = localStorage.getItem(THM_KEY) || (sysDark ? 'dark' : 'light');
    window.gtag('set', 'user_properties', {
      favorite_theme: curTheme,
      device_form: deviceForm,
      visit_tier: vc === 1 ? '1st' : vc <= 5 ? '2-5' : '6+',
      paywall_status: pwStatus,
    });
    track('visitor_profile', {
      visit_count: vc,
      is_returning: vc > 1,
      days_since_last: daysSinceLast,
      paywall_status: pwStatus,
      starred_count: bmSet.size,
      theme: curTheme,
      system_theme: sysDark ? 'dark' : 'light',
      device_form: deviceForm,
      viewport: vw && vh ? `${vw}x${vh}` : '',
      screen_res: typeof screen !== 'undefined' && screen.width ? `${screen.width}x${screen.height}` : '',
      dpr: typeof devicePixelRatio === 'number' ? Number(devicePixelRatio.toFixed(2)) : 1,
      touch_support: typeof navigator !== 'undefined' ? (navigator.maxTouchPoints || 0) > 0 : false,
      timezone: (() => { try { return Intl.DateTimeFormat().resolvedOptions().timeZone || ''; } catch (e) { return ''; } })(),
      local_hour: hr,
      local_day: ['Sun','Mon','Tue','Wed','Thu','Fri','Sat'][now.getDay()],
      study_period: studyPeriod,
      net_type: conn && conn.effectiveType ? conn.effectiveType : 'unknown',
      downlink_mbps: conn && typeof conn.downlink === 'number' ? conn.downlink : -1,
      cpu_cores: typeof navigator !== 'undefined' && navigator.hardwareConcurrency ? navigator.hardwareConcurrency : 0,
      ram_gb: typeof navigator !== 'undefined' && navigator.deviceMemory ? navigator.deviceMemory : 0,
      ui_lang: typeof navigator !== 'undefined' && navigator.language ? navigator.language : '',
      referrer_host: refHost,
      share_tag: shareTag || 'none',
    });
  } catch (e) {}
}
let _searchTimer = null, _lastSearchTracked = '';
function queryKind(pq) {
  if (!pq) return 'text';
  if (pq.codes && pq.codes.length) return 'code';
  if ((pq.lecs && pq.lecs.length) || (pq.lecRanges && pq.lecRanges.length)) return 'lecture';
  if ((pq.chaps && pq.chaps.length) || (pq.chapRanges && pq.chapRanges.length)) return 'chapter';
  if (pq.phrases && pq.phrases.length) return 'phrase';
  return 'text';
}
function scheduleSearchTrack(qRaw, resultCount, pq) {
  clearTimeout(_searchTimer);
  const q = (qRaw || '').trim();
  if (q.length < 2) { if (!q) _lastSearchTracked = ''; return; }
  if (q === _lastSearchTracked) return;
  _searchTimer = setTimeout(() => {
    _lastSearchTracked = q;
    SESS.searchesCount++;
    const params = {
      search_term: q,
      results_count: resultCount,
      had_results: resultCount > 0,
      query_kind: queryKind(pq),
      used_fuzzy: !!(pq && pq.fuzzyMatched && pq.fuzzyMatched.size),
      used_negation: !!(pq && pq.neg && pq.neg.length),
      subject: st.subj || 'All',
      paper: st.paper ? String(st.paper) : 'All',
      class_kind: st.kind || 'All',
    };
    track('search', params);
    if (resultCount === 0 && q.length >= 3) {
      track('search_zero_results', {
        search_term: q,
        subject: st.subj || 'All',
        chapter: st.chap || 'All',
        paper: st.paper ? String(st.paper) : 'All',
      });
    }
  }, 850);
}

const BN_DIG = {'\u09e6':'0','\u09e7':'1','\u09e8':'2','\u09e9':'3','\u09ea':'4','\u09eb':'5','\u09ec':'6','\u09ed':'7','\u09ee':'8','\u09ef':'9'};
const EN_TO_BN_DIG = '০১২৩৪৫৬৭৮৯';
const MONTHS = ['january','february','march','april','may','june','july','august','september','october','november','december'];
const MON_SHORT = ['jan','feb','mar','apr','may','jun','jul','aug','sep','oct','nov','dec'];

function norm(s) {
  return String(s || '')
    .normalize('NFC')
    .replace(/[\u09e6-\u09ef]/g, ch => BN_DIG[ch] || ch)
    .replace(/\u09af\u09bc/g, '\u09df')
    .replace(/\u09a1\u09bc/g, '\u09dc')
    .replace(/\u09a2\u09bc/g, '\u09dd')
    .replace(/([a-z])([A-Z])/g, '$1 $2')
    .replace(/[\u2013\u2014]/g, '-')
    .replace(/\s+/g, ' ')
    .toLowerCase()
    .trim();
}

const SUBJ_ALIASES = {
  'higher mathematics': 'higher math h.math hmath math hm',
  'physics': 'phy p',
  'chemistry': 'che chem c',
  'biology': 'bio b',
  'bangla': 'ban \u09ac\u09be\u0982\u09b2\u09be ba',
  'english': 'eng e',
  'ict': 'information communication technology',
};

function dateWords(d) {
  const m = /^(\d{4})-(\d{2})-(\d{2})/.exec(d || '');
  if (!m) return '';
  const mo = parseInt(m[2], 10) - 1;
  return `${m[0]} ${m[1]} ${MONTHS[mo] || ''} ${MON_SHORT[mo] || ''}`;
}

DATA.forEach(c => {
  c.co = c.co || 'Other';
  c._t = norm(c.t);
  c._c = norm(c.c);
  c._x = norm((c.x || []).join(' '));
  const sn = norm(c.s);
  c._s = sn + (SUBJ_ALIASES[sn] ? ' ' + SUBJ_ALIASES[sn] : '');
  c._co = norm(c.co);
  c._d = norm(dateWords(c.d));
  c._tcx = [c._t, c._c, c._x].filter(Boolean).join(' ');
  c._all = [c._t, c._c, c._x, c._s, c._co, c._d].filter(Boolean).join(' ');

  let lec = c.l != null ? Number(c.l) : null;
  if (lec == null || Number.isNaN(lec)) {
    const lm = /\b(?:lecture|class|seminar)\s*[-:#.]?\s*0*(\d+)\b/.exec(c._t);
    lec = lm ? parseInt(lm[1], 10) : null;
  }
  c._lec = lec;

  let chap = c.cn != null ? Number(c.cn) : null;
  if (chap == null || Number.isNaN(chap)) {
    const cm = /(?:^|[\s,(/-])(?:chapter|chap|ch|\u0985\u09a7\u09cd\u09af\u09be\u09df|\u0985\u09a7\u09cd\u09af\u09be\u09af\u09bc)\s*[-:#.]?\s*0*(\d+)(?![0-9.])/.exec(c._tcx);
    chap = cm ? parseInt(cm[1], 10) : null;
  }
  c._chap = chap;

  const p1 = /\b(?:1st|first)\s*paper\b|1\u09ae\s*\u09aa\u09a4\u09cd\u09b0|\u09aa\u09cd\u09b0\u09a5\u09ae\s*\u09aa\u09a4\u09cd\u09b0/.test(c._tcx);
  const p2 = /\b(?:2nd|second)\s*paper\b|2\u09df\s*\u09aa\u09a4\u09cd\u09b0|\u09a6\u09cd\u09ac\u09bf\u09a4\u09c0\u09df\s*\u09aa\u09a4\u09cd\u09b0|\u09a6\u09cd\u09ac\u09bf\u09a4\u09c0\u09af\u09bc\s*\u09aa\u09a4\u09cd\u09b0/.test(c._tcx);
  c._paper = (p1 && p2) ? 3 : p1 ? 1 : p2 ? 2 : 0;

  c._codes = new Set();
  const codeRe = /\b(hm|ict|ba|phy|che|bio|eng|p|c|b|e)\s*[-:]\s*0*(\d+)\b/g;
  let cm;
  while ((cm = codeRe.exec(c._tcx))) c._codes.add(`${cm[1]}-${parseInt(cm[2], 10)}`);

  const wset = new Set();
  const wsrc = [c._t, c._c, c._x, c._s].join(' ');
  const wre = /[a-z]{3,}/g;
  let wm;
  while ((wm = wre.exec(wsrc))) wset.add(wm[0]);
  c._words = Array.from(wset);

  const isPs = /\bproblem\s*solving\b/i.test(c.t + ' ' + c.c);
  const isOther = !isPs && (/\b(?:free\s*class|orientation|guideline|seminar)\b|\u09ab\u09cd\u09b0\u09bf\s*\u0995\u09cd\u09b2\u09be\u09b8/i.test(c.t + ' ' + c.c + ' ' + c.s));
  c._kind = isPs ? 'ps' : isOther ? 'other' : 'reg';
});

const SUBJ_META = [
  ['physics', 'b-phy', '#1570ef'],
  ['chemistry', 'b-che', '#12b76a'],
  ['math', 'b-mat', '#7a5af8'],
  ['biology', 'b-bio', '#14b8a6'],
  ['ict', 'b-ict', '#0ea5e9'],
  ['bangla', 'b-ban', '#f59e0b'],
  ['english', 'b-eng', '#f04438'],
];
function subjInfo(s) {
  const l = (s || '').toLowerCase();
  for (const [k, cls, dot] of SUBJ_META) if (l.includes(k)) return { cls, dot };
  return { cls: 'b-oth', dot: '#98a2b3' };
}

const courseCounts = {};
DATA.forEach(c => { courseCounts[c.co] = (courseCounts[c.co] || 0) + 1; });
const courses = Object.keys(courseCounts).sort((a, b) => (courseCounts[b] - courseCounts[a]) || a.localeCompare(b));

const st = {
  q: '',
  courses: new Set(courses),
  subj: '',
  chap: '',
  paper: 0,
  kind: '',
  bmOnly: false,
  sort: 'newest',
  manualSort: false,
};

const ICON_SUN = '<svg width="15" height="15" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.9" stroke-linecap="round"><circle cx="12" cy="12" r="4"/><path d="M12 2v2m0 16v2M4.93 4.93l1.41 1.41m11.32 11.32 1.41 1.41M2 12h2m16 0h2M6.34 17.66l-1.41 1.41M19.07 4.93l-1.41 1.41"/></svg>';
const ICON_MOON = '<svg width="15" height="15" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.9" stroke-linecap="round" stroke-linejoin="round"><path d="M12 3a6 6 0 0 0 9 9 9 9 0 1 1-9-9Z"/></svg>';
const ICON_PLAY = '<svg width="12" height="12" viewBox="0 0 24 24" fill="currentColor"><path d="M7 4.5l13 7.5-13 7.5V4.5z"/></svg>';
const ICON_DOC = '<svg width="12" height="12" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M14 2H6a2 2 0 0 0-2 2v16a2 2 0 0 0 2 2h12a2 2 0 0 0 2-2V8Z"/><path d="M14 2v6h6"/></svg>';

function applyTheme(t) {
  const next = t === 'dark' ? 'dark' : 'light';
  document.documentElement.setAttribute('data-theme', next);
  const ico = next === 'dark' ? ICON_SUN : ICON_MOON;
  $('thm').innerHTML = ico;
  $('r-thm').innerHTML = ico;
}
try { applyTheme(localStorage.getItem(THM_KEY)); } catch (e) { applyTheme('light'); }
function toggleTheme(src = 'header') {
  const prev = document.documentElement.getAttribute('data-theme') === 'dark' ? 'dark' : 'light';
  const next = prev === 'dark' ? 'light' : 'dark';
  try { localStorage.setItem(THM_KEY, next); } catch (e) {}
  applyTheme(next);
  track('theme_toggle', { from_theme: prev, to_theme: next, source: src });
}
$('thm').onclick = () => toggleTheme('header');
$('r-thm').onclick = () => toggleTheme('rail');

function numRe(n) {
  return '[0\\u09e6]*' + String(n).replace(/[0-9]/g, d => `[${d}${EN_TO_BN_DIG[d]}]`);
}
function strToHlPat(s) {
  return escRe(s).replace(/[0-9]/g, d => `[${d}${EN_TO_BN_DIG[d]}]`).replace(/\\-/g, '[\\s\\u2013\\u2014:-]*');
}

function parseQuery(raw) {
  const q0 = norm(raw);
  const pq = {
    raw: q0,
    lecs: [],
    lecRanges: [],
    chaps: [],
    chapRanges: [],
    paper: 0,
    codes: [],
    exercises: [],
    units: [],
    phrases: [],
    neg: [],
    terms: [],
    chips: [],
    hlPats: [],
    fuzzyMatched: new Set(),
  };
  if (!q0) return pq;

  let work = q0.replace(/"([^"]+)"/g, (_, ph) => {
    const p = ph.trim();
    if (p) {
      pq.phrases.push(p);
      pq.chips.push(`"${p}"`);
      pq.hlPats.push(strToHlPat(p));
    }
    return ' ';
  });

  // Lecture ranges e.g. "lec 1-5", "lecture 2 to 4"
  work = work.replace(/(?:^|[\s,;(/])(?:lecture|lec|lect|l|\u09b2\u09c7\u0995\u099a\u09be\u09b0|\u0995\u09cd\u09b2\u09be\u09b8)\s*[-:#.]?\s*0*(\d+)\s*(?:-|\.\.|to)\s*0*(\d+)(?![0-9.])/g, (_, a, b) => {
    const x = parseInt(a, 10), y = parseInt(b, 10);
    const lo = Math.min(x, y), hi = Math.max(x, y);
    pq.lecRanges.push([lo, hi]);
    pq.chips.push(`Lecture #${lo}\u2013${hi}`);
    return ' ';
  });

  // Single lecture number e.g. "lecture 2", "lec-05", "l2", "লেকচার ২"
  work = work.replace(/(?:^|[\s,;(/])(?:lecture|lec|lect|\u09b2\u09c7\u0995\u099a\u09be\u09b0|\u0995\u09cd\u09b2\u09be\u09b8)\s*[-:#.]?\s*0*(\d+)(?![0-9.])/g, (_, a) => {
    const n = parseInt(a, 10);
    pq.lecs.push(n);
    pq.chips.push(`Lecture #${n}`);
    pq.hlPats.push(`(?:lecture|lec|class|seminar)\\s*[-:#.]?\\s*${numRe(n)}(?![0-9\\u09e6-\\u09ef])`);
    return ' ';
  });
  work = work.replace(/\bl\s*[-:#.]?\s*0*(\d+)\b/g, (_, a) => {
    const n = parseInt(a, 10);
    pq.lecs.push(n);
    pq.chips.push(`Lecture #${n}`);
    pq.hlPats.push(`(?:lecture|lec|class|seminar)\\s*[-:#.]?\\s*${numRe(n)}(?![0-9\\u09e6-\\u09ef])`);
    return ' ';
  });

  // Chapter ranges & single chapter number e.g. "ch 4", "chapter 2-3", "অধ্যায় ৪"
  work = work.replace(/(?:^|[\s,;(/])(?:chapter|chap|ch|\u0985\u09a7\u09cd\u09af\u09be\u09df|\u0985\u09a7\u09cd\u09af\u09be\u09af\u09bc)\s*[-:#.]?\s*0*(\d+)\s*(?:-|\.\.|to)\s*0*(\d+)(?![0-9.])/g, (_, a, b) => {
    const x = parseInt(a, 10), y = parseInt(b, 10);
    const lo = Math.min(x, y), hi = Math.max(x, y);
    pq.chapRanges.push([lo, hi]);
    pq.chips.push(`Chapter #${lo}\u2013${hi}`);
    return ' ';
  });
  work = work.replace(/(?:^|[\s,;(/])(?:chapter|chap|ch|\u0985\u09a7\u09cd\u09af\u09be\u09df|\u0985\u09a7\u09cd\u09af\u09be\u09af\u09bc)\s*[-:#.]?\s*0*(\d+)(?![0-9.])/g, (_, a) => {
    const n = parseInt(a, 10);
    pq.chaps.push(n);
    pq.chips.push(`Chapter #${n}`);
    pq.hlPats.push(`(?:chapter|chap|ch|\\u0985\\u09a7\\u09cd\\u09af\\u09be\\u09df|\\u0985\\u09a7\\u09cd\\u09af\\u09be\\u09af\\u09bc)\\s*[-:#.]?\\s*${numRe(n)}(?![0-9\\u09e6-\\u09ef])`);
    return ' ';
  });

  // Paper detection before short codes so "p1"/"p2" maps cleanly to 1st/2nd paper
  work = work.replace(/(?:^|[\s,;(/])(?:1st\s*paper|first\s*paper|paper\s*[-:]?\s*1|1st\s*p|p1|1\u09ae\s*\u09aa\u09a4\u09cd\u09b0|\u09aa\u09cd\u09b0\u09a5\u09ae\s*\u09aa\u09a4\u09cd\u09b0)(?=$|[\s,.;:)/])/g, () => {
    pq.paper = pq.paper && pq.paper !== 1 ? 3 : 1;
    pq.chips.push('1st Paper');
    pq.hlPats.push('(?:1st|first|[1\\u09e7]\\u09ae|\\u09aa\\u09cd\\u09b0\\u09a5\\u09ae)\\s*(?:paper|\\u09aa\\u09a4\\u09cd\\u09b0)');
    return ' ';
  });
  work = work.replace(/(?:^|[\s,;(/])(?:2nd\s*paper|second\s*paper|paper\s*[-:]?\s*2|2nd\s*p|p2|2\u09df\s*\u09aa\u09a4\u09cd\u09b0|\u09a6\u09cd\u09ac\u09bf\u09a4\u09c0\u09df\s*\u09aa\u09a4\u09cd\u09b0|\u09a6\u09cd\u09ac\u09bf\u09a4\u09c0\u09af\u09bc\s*\u09aa\u09a4\u09cd\u09b0)(?=$|[\s,.;:)/])/g, () => {
    pq.paper = pq.paper && pq.paper !== 2 ? 3 : 2;
    pq.chips.push('2nd Paper');
    pq.hlPats.push('(?:2nd|second|[2\\u09e8]\\u09df|\\u09a6\\u09cd\\u09ac\\u09bf\\u09a4\\u09c0[\\u09df\\u09af\\u09bc])\\s*(?:paper|\\u09aa\\u09a4\\u09cd\\u09b0)');
    return ' ';
  });

  // Syllabus codes: "hm-39", "hm 39", "hm39", "p-02", "c-11", "ict-17", "ba-03", "e-01", "b-06"
  work = work.replace(/\b(hm|ict|ba|phy|che|bio|eng)\s*[-:]?\s*0*(\d+)\b/g, (_, pr, num) => {
    const n = parseInt(num, 10);
    const code = `${pr}-${n}`;
    pq.codes.push([pr, n]);
    pq.chips.push(code.toUpperCase());
    pq.hlPats.push(`\\b${escRe(pr)}\\s*[-:]?\\s*${numRe(n)}(?![0-9\\u09e6-\\u09ef])`);
    return ' ';
  });
  work = work.replace(/\b([pcbe])(?:\s*[-:]\s*0*(\d+)|(0\d+))\b/g, (_, pr, n1, n2) => {
    const n = parseInt(n1 || n2, 10);
    const code = `${pr}-${n}`;
    pq.codes.push([pr, n]);
    pq.chips.push(code.toUpperCase());
    pq.hlPats.push(`\\b${escRe(pr)}\\s*[-:]?\\s*${numRe(n)}(?![0-9\\u09e6-\\u09ef])`);
    return ' ';
  });

  // Exercises e.g. "ex 3.1", "exercise 7.1"
  work = work.replace(/\b(?:exercise|ex)\s*[-:#.]?\s*(\d+(?:\.\d+)?)\b/g, (_, val) => {
    pq.exercises.push(val);
    pq.chips.push(`Ex ${val}`);
    pq.hlPats.push(`(?:exercise|ex)\\s*[-:\\u2013#.]?\\s*${strToHlPat(val)}(?![0-9.])`);
    return ' ';
  });

  // Unit / Lesson e.g. "unit 1", "lesson 2"
  work = work.replace(/\b(unit|lesson)\s*[-:#.]?\s*0*(\d+)\b/g, (_, kind, val) => {
    const n = parseInt(val, 10);
    pq.units.push([kind, n]);
    pq.chips.push(`${kind[0].toUpperCase() + kind.slice(1)} ${n}`);
    pq.hlPats.push(`\\b${kind}\\s*[-:#.]?\\s*${numRe(n)}(?![0-9])`);
    return ' ';
  });

  // Remaining words & negative exclusions
  for (const rawTok of work.split(/\s+/).filter(Boolean)) {
    if (rawTok.startsWith('-') && rawTok.length > 1) {
      const neg = rawTok.slice(1).replace(/^[,.;:!?()[\]]+|[,.;:!?()[\]]+$/g, '');
      if (neg) {
        pq.neg.push(neg);
        pq.chips.push(`-${neg}`);
      }
      continue;
    }
    const tok = rawTok.replace(/^[,.;:!?()[\]]+|[,.;:!?()[\]]+$/g, '');
    if (!tok) continue;
    pq.terms.push(tok);
    if (!/^\d{1,3}$/.test(tok)) pq.hlPats.push(strToHlPat(tok));
  }
  return pq;
}

function editWithin(a, b, maxD) {
  const la = a.length, lb = b.length;
  if (Math.abs(la - lb) > maxD) return false;
  if (a === b) return true;
  const dp = Array.from({ length: lb + 1 }, (_, j) => j);
  let prevRow = null;
  for (let i = 1; i <= la; i++) {
    const cur = [i];
    let rowMin = cur[0];
    for (let j = 1; j <= lb; j++) {
      const cost = a[i - 1] === b[j - 1] ? 0 : 1;
      let val = Math.min(cur[j - 1] + 1, dp[j] + 1, dp[j - 1] + cost);
      if (i > 1 && j > 1 && prevRow && a[i - 1] === b[j - 2] && a[i - 2] === b[j - 1]) {
        val = Math.min(val, prevRow[j - 2] + 1);
      }
      cur.push(val);
      if (val < rowMin) rowMin = val;
    }
    if (rowMin > maxD + 1) return false;
    prevRow = dp.slice();
    for (let j = 0; j <= lb; j++) dp[j] = cur[j];
  }
  return dp[lb] <= maxD;
}

function matchAndScore(c, pq) {
  if (!pq.raw) return 1;
  let score = 0;

  if (pq.paper) {
    if (pq.paper === 3) {
      if (c._paper !== 3) return 0;
    } else if (c._paper !== pq.paper && c._paper !== 3) return 0;
    score += 40;
  }
  for (const n of pq.lecs) {
    const ok = c._lec === n || new RegExp(`\\b(?:lecture|class|seminar)\\s*[-:#.]?\\s*0*${n}(?![0-9.])`).test(c._t);
    if (!ok) return 0;
    score += 100;
  }
  for (const [lo, hi] of pq.lecRanges) {
    if (c._lec == null || c._lec < lo || c._lec > hi) return 0;
    score += 80;
  }
  for (const n of pq.chaps) {
    const ok = c._chap === n || new RegExp(`(?:^|[\\s,(/-])(?:chapter|chap|ch|\\u0985\\u09a7\\u09cd\\u09af\\u09be\\u09df|\\u0985\\u09a7\\u09cd\\u09af\\u09be\\u09af\\u09bc)\\s*[-:#.]?\\s*0*${n}(?![0-9.])`).test(c._tcx);
    if (!ok) return 0;
    score += 90;
  }
  for (const [lo, hi] of pq.chapRanges) {
    if (c._chap == null || c._chap < lo || c._chap > hi) return 0;
    score += 75;
  }
  for (const [pr, n] of pq.codes) {
    const key = `${pr}-${n}`;
    if (!c._codes.has(key) && !new RegExp(`\\b${escRe(pr)}\\s*[-:]?\\s*0*${n}(?![0-9.])`).test(c._tcx)) return 0;
    score += 95;
  }
  for (const ex of pq.exercises) {
    if (!new RegExp(`\\b(?:exercise|ex)\\b[^\\d\\n]{0,6}${escRe(ex)}(?![0-9.])`).test(c._tcx)) return 0;
    score += 70;
  }
  for (const [kind, n] of pq.units) {
    if (!new RegExp(`\\b${kind}\\s*[-:#.]?\\s*0*${n}(?![0-9])`).test(c._tcx)) return 0;
    score += 65;
  }
  for (const ph of pq.phrases) {
    if (!c._all.includes(ph)) return 0;
    score += c._t.includes(ph) ? 60 : c._c.includes(ph) ? 50 : 35;
  }
  for (const neg of pq.neg) {
    if (c._all.includes(neg)) return 0;
  }

  for (const term of pq.terms) {
    if (/^\d{1,3}$/.test(term)) {
      const n = parseInt(term, 10);
      if (c._lec === n) { score += 100; continue; }
      if (c._chap === n) { score += 85; continue; }
      const nRe = new RegExp(`(?:^|[^0-9a-z.-])0*${n}(?![0-9a-z.])`);
      if (nRe.test(c._tcx)) { score += 45; continue; }
      return 0;
    }
    let ts = 0;
    if (c._t.includes(term)) ts = Math.max(ts, 55);
    if (c._c.includes(term)) ts = Math.max(ts, 48);
    if (c._s.includes(term)) ts = Math.max(ts, 42);
    if (c._x.includes(term)) ts = Math.max(ts, 28);
    if (c._co.includes(term) || c._d.includes(term)) ts = Math.max(ts, 16);
    if (!ts && /^[a-z]+$/.test(term) && term.length >= 4) {
      const maxD = term.length >= 8 ? 2 : (term.length >= 5 ? 1 : 0);
      for (const w of c._words) {
        if ((w.length >= 4 && term.startsWith(w) && term.length - w.length <= 2) ||
            (maxD > 0 && editWithin(term, w, maxD))) {
          ts = Math.max(ts, c._t.includes(w) ? 32 : c._c.includes(w) ? 26 : c._s.includes(w) ? 20 : 12);
          pq.fuzzyMatched.add(w);
        }
      }
    }
    if (!ts) return 0;
    if (/^[a-z]+$/.test(term) && new RegExp(`\\b${escRe(term)}\\b`).test(c._tcx)) ts += 15;
    score += ts;
  }
  return Math.max(1, score);
}

const kindOk = c => !st.kind || c._kind === st.kind;
const bmOk = c => !st.bmOnly || bmSet.has(c.k);
const chapOk = c => !st.chap || c.c === st.chap;
function paperOk(c, pq) {
  if (!st.paper) return true;
  if (pq && pq.paper) return true;
  return c._paper === st.paper || c._paper === 3;
}

function basePool(pq) {
  return DATA.filter(c =>
    st.courses.has(c.co) &&
    bmOk(c) &&
    kindOk(c) &&
    paperOk(c, pq) &&
    chapOk(c) &&
    matchAndScore(c, pq) > 0
  );
}

function chapPool(pq) {
  return DATA.filter(c =>
    st.courses.has(c.co) &&
    (!st.subj || c.s === st.subj) &&
    bmOk(c) &&
    kindOk(c) &&
    paperOk(c, pq) &&
    matchAndScore(c, pq) > 0
  );
}

function visible(pq) {
  const scored = [];
  for (const c of DATA) {
    if (!st.courses.has(c.co) || !bmOk(c) || !kindOk(c) || !paperOk(c, pq) || !chapOk(c)) continue;
    if (st.subj && c.s !== st.subj) continue;
    const sc = matchAndScore(c, pq);
    if (sc > 0) scored.push([c, sc]);
  }
  const hasQ = !!pq.raw;
  const mode = (hasQ && !st.manualSort) ? 'relevance' : st.sort;
  scored.sort((A, B) => {
    const a = A[0], b = B[0];
    if (mode === 'relevance' && A[1] !== B[1]) return B[1] - A[1];
    if (mode === 'lecture') {
      const la = a._lec ?? 99999, lb = b._lec ?? 99999;
      if (la !== lb) return la - lb;
    }
    const cmpD = a.d < b.d ? -1 : a.d > b.d ? 1 : 0;
    if (mode === 'oldest') return cmpD || ((a._lec ?? 9999) - (b._lec ?? 9999));
    return -cmpD || ((a._lec ?? 9999) - (b._lec ?? 9999));
  });
  return scored.map(p => p[0]);
}

function makeHlRe(pq) {
  const pats = [...pq.hlPats];
  for (const fw of pq.fuzzyMatched) pats.push(`\\b${escRe(fw)}\\b`);
  if (!pats.length) return null;
  try {
    return new RegExp('(' + pats.join('|') + ')', 'gi');
  } catch (e) {
    return null;
  }
}

function hi(text, re) {
  const raw = String(text || '');
  if (!re || !raw) return esc(raw);
  re.lastIndex = 0;
  let out = '', last = 0, m, guard = 0;
  while ((m = re.exec(raw)) && guard++ < 64) {
    if (!m[0]) { re.lastIndex++; continue; }
    out += esc(raw.slice(last, m.index)) + '<mark class="hl">' + esc(m[0]) + '</mark>';
    last = re.lastIndex;
  }
  return out + esc(raw.slice(last));
}

function drawCourses() {
  const nOn = st.courses.size;
  $('c-title').textContent = `Courses (${nOn}/${courses.length})`;
  const crsLbl = $('mob-crs-lbl');
  crsLbl.textContent = nOn === courses.length ? 'All enabled' : `${nOn} enabled`;
  crsLbl.classList.toggle('on', nOn < courses.length);
  $('courses').innerHTML = courses.map(co => {
    const on = st.courses.has(co);
    return `<label class="crs-row${on ? '' : ' off'}">
      <input type="checkbox" data-co="${esc(co)}"${on ? ' checked' : ''}>
      <div class="crs-info">
        <div class="crs-name">${esc(co)}</div>
        <div class="crs-cnt">${courseCounts[co]} classes</div>
      </div>
    </label>`;
  }).join('');
}

function drawSubjects(pool) {
  const sc = {};
  pool.forEach(c => { sc[c.s] = (sc[c.s] || 0) + 1; });
  if (st.subj && !sc[st.subj]) st.subj = '';
  const subjs = Object.keys(sc).sort();
  $('stat-total').textContent = pool.length;

  $('segbar').innerHTML = pool.length ? subjs.map(s => {
    const info = subjInfo(s);
    const dim = st.subj && st.subj !== s ? ' class="dim"' : '';
    const w = (100 * sc[s] / pool.length).toFixed(2);
    return `<i${dim} style="width:${w}%;background:${info.dot}" title="${esc(s)}: ${sc[s]}"></i>`;
  }).join('') : '';

  $('subj-grid').innerHTML = subjs.map(s => {
    const info = subjInfo(s);
    return `<button class="schip${st.subj === s ? ' on' : ''}" data-v="${esc(s)}">
      <span class="schip-l"><i style="background:${info.dot}"></i><span>${esc(s)}</span></span>
      <span class="scnt">${sc[s]}</span>
    </button>`;
  }).join('');

  $('subj-active').innerHTML = st.subj ? `<button id="clr-subj">${esc(st.subj)} &times;</button>` : '';
  const cs = $('clr-subj'); if (cs) cs.onclick = () => { st.subj = ''; draw(); };
  $('all-subj').textContent = st.subj ? `Show All Subjects (${pool.length})` : `All Subjects (${pool.length})`;

  const subjLbl = $('mob-subj-lbl');
  subjLbl.textContent = st.subj ? `${st.subj} (${sc[st.subj] || 0})` : `All (${pool.length})`;
  subjLbl.classList.toggle('on', !!st.subj);
}

function scopePool(pq) {
  return DATA.filter(c =>
    st.courses.has(c.co) &&
    (!st.subj || c.s === st.subj) &&
    bmOk(c) &&
    matchAndScore(c, pq) > 0
  );
}

function drawPaperFilter(scope, pq) {
  const sel = $('paper-sel');
  let scopeHasPapers = false;
  let cnt1 = 0, cnt2 = 0;
  for (const c of scope) {
    if (c._paper === 1 || c._paper === 2 || c._paper === 3) scopeHasPapers = true;
    if (!kindOk(c)) continue;
    if (c._paper === 1 || c._paper === 3) cnt1++;
    if (c._paper === 2 || c._paper === 3) cnt2++;
  }
  if (!scopeHasPapers) {
    st.paper = 0;
    sel.hidden = true;
    sel.disabled = false;
    sel.innerHTML = '<option value="0">All Papers</option>';
    sel.value = '0';
    sel.classList.remove('on');
    return;
  }
  sel.hidden = false;
  if ((st.paper === 1 && !cnt1) || (st.paper === 2 && !cnt2)) st.paper = 0;
  const noSplit = !cnt1 && !cnt2;
  const lockedBySearch = !!(pq && pq.paper);
  sel.disabled = noSplit || lockedBySearch;
  sel.title = lockedBySearch ? 'Paper set in search query' : noSplit ? 'No 1st/2nd paper split in this filter' : 'Filter by paper';
  sel.innerHTML = '<option value="0">All Papers</option>' +
    (cnt1 ? `<option value="1">1st Paper (${cnt1})</option>` : '') +
    (cnt2 ? `<option value="2">2nd Paper (${cnt2})</option>` : '');
  sel.value = String(st.paper);
  sel.classList.toggle('on', st.paper !== 0);
}

function drawKindFilter(scope, pq) {
  const sel = $('kind-sel');
  const scopeKinds = new Set();
  const counts = { reg: 0, ps: 0, other: 0 };
  for (const c of scope) {
    scopeKinds.add(c._kind);
    if (!paperOk(c, pq)) continue;
    counts[c._kind]++;
  }
  if (scopeKinds.size <= 1) {
    st.kind = '';
    sel.hidden = true;
    sel.disabled = false;
    sel.innerHTML = '<option value="">All Types</option>';
    sel.value = '';
    sel.classList.remove('on');
    return;
  }
  sel.hidden = false;
  const activeKinds = ['reg', 'ps', 'other'].filter(k => counts[k] > 0);
  const singleKind = activeKinds.length <= 1;
  if (singleKind || (st.kind && !counts[st.kind])) st.kind = '';
  sel.disabled = singleKind;
  sel.title = singleKind ? 'Only one class type in this filter' : 'Filter by class type';
  const labels = { reg: 'Regular', ps: 'Problem Solving', other: 'Free & Guideline' };
  sel.innerHTML = '<option value="">All Types</option>' +
    (singleKind ? '' : activeKinds.map(k => `<option value="${k}">${labels[k]} (${counts[k]})</option>`).join(''));
  sel.value = st.kind;
  sel.classList.toggle('on', !!st.kind);
}

function drawChapters(pq) {
  const pool = chapPool(pq);
  const map = new Map();
  for (const c of pool) {
    const ch = (c.c || '').trim();
    if (!ch) continue;
    const sp = c._kind !== 'reg' || /\b(?:problem\s*solving|free\s*class|orientation|guideline|seminar)\b|\u09ab\u09cd\u09b0\u09bf\s*\u0995\u09cd\u09b2\u09be\u09b8/i.test(ch);
    const p = (c._paper === 1 || c._paper === 2) ? c._paper : 0;
    const num = c._chap != null ? c._chap : 9999;
    const cur = map.get(ch);
    if (cur) {
      cur.cnt++;
      cur.min = Math.min(cur.min, num);
      cur.special = cur.special || sp;
      if (p && !cur.paper) cur.paper = p;
      else if (p && cur.paper && cur.paper !== p) cur.paper = 3;
    } else {
      map.set(ch, { cnt: 1, min: num, special: sp, paper: p });
    }
  }
  if (st.chap && !map.has(st.chap)) st.chap = '';
  const sortFn = (a, b) => (a[1].min - b[1].min) || a[0].localeCompare(b[0]);
  const groups = { p1: [], p2: [], gen: [], sp: [] };
  for (const entry of map.entries()) {
    const info = entry[1];
    if (info.special) groups.sp.push(entry);
    else if (info.paper === 1) groups.p1.push(entry);
    else if (info.paper === 2) groups.p2.push(entry);
    else groups.gen.push(entry);
  }
  Object.values(groups).forEach(arr => arr.sort(sortFn));
  const sel = $('chap-sel');
  const clip = s => s.length > 48 ? s.slice(0, 47) + '\u2026' : s;
  const optHtml = ([ch, info]) => `<option value="${esc(ch)}">${esc(clip(ch))} (${info.cnt})</option>`;
  const sections = [
    ['1st Paper Chapters', groups.p1],
    ['2nd Paper Chapters', groups.p2],
    ['Chapters', groups.gen],
    ['Other Sessions', groups.sp],
  ].filter(([, arr]) => arr.length > 0);
  const useGroups = sections.length > 1 || (sections.length === 1 && sections[0][0] === 'Other Sessions');
  const body = sections.map(([lbl, arr]) => {
    const opts = arr.map(optHtml).join('');
    return useGroups ? `<optgroup label="${lbl}">${opts}</optgroup>` : opts;
  }).join('');
  sel.innerHTML = `<option value="">All Chapters</option>${body}`;
  sel.disabled = map.size === 0;
  sel.value = st.chap;
  sel.classList.toggle('on', !!st.chap);
}

function drawQbar(pq) {
  const filtersHidden = $('paper-sel').hidden && $('kind-sel').hidden;
  $('qbar-filters').hidden = filtersHidden;
  $('qbar').classList.toggle('mob-empty', filtersHidden && !pq.chips.length);
  const bmBtn = $('bm-btn');
  bmBtn.textContent = bmSet.size ? `\u2605 Starred (${bmSet.size})` : '\u2605 Starred';
  bmBtn.classList.toggle('on', st.bmOnly);
  const tokEl = $('qtokens');
  tokEl.classList.toggle('has-tok', pq.chips.length > 0);
  if (pq.chips.length) {
    tokEl.innerHTML = '<span>Parsed:</span>' + pq.chips.map(ch => `<span class="ptok">${esc(ch)}</span>`).join('');
  } else {
    tokEl.innerHTML = '<span class="qhint">Try <code>ch 4</code> <code>lec 2</code> <code>hm-39</code> <code>ex 3.1</code> <code>-free</code></span>';
  }
}

function rowHtml(c, idx, hlRe) {
  const links = [];
  const extAttr = u => /^https?:\/\//i.test(u) ? ' target="_blank" rel="noopener noreferrer"' : '';
  (c.yt || []).forEach((u, i) => {
    const lbl = 'Watch' + (c.yt.length > 1 ? ' ' + (i + 1) : '');
    links.push(`<a class="act primary" data-rtype="youtube" data-rlabel="${esc(lbl)}" href="${esc(u)}" target="_blank" rel="noopener noreferrer">${ICON_PLAY}${lbl}</a>`);
  });
  (c.v || []).forEach(([u, l]) => links.push(`<a class="act" data-rtype="video" data-rlabel="${esc(l)}" href="${esc(u)}"${extAttr(u)}>${ICON_PLAY}${esc(l)}</a>`));
  (c.n || []).forEach(([u, l]) => links.push(`<a class="act" data-rtype="notes" data-rlabel="${esc(l)}" href="${esc(u)}" target="_blank" rel="noopener noreferrer">${ICON_DOC}${esc(l)}</a>`));
  if (c.nd) links.push(`<span class="dup-note">(Udvash uploaded twice)</span>`);
  if (!links.length) links.push(`<span class="no-link">${c.r ? 'No files' : 'Pending'}</span>`);

  const si = subjInfo(c.s);
  const badge = `<span class="badge ${si.cls}"><i></i><span>${esc(c.s)}</span></span>`;
  const x = c.x || [];
  const syl = x.length ? `<div class="syl">${x.map(ln => `<p>${hi(ln, hlRe)}</p>`).join('')}</div>` : '';
  const dTop = [c.d, c.l != null ? `Lecture ${c.l}` : ''].filter(Boolean).join(' \u00b7 ') || '\u2014';
  const starred = bmSet.has(c.k);
  const starBtn = `<button class="bm-star${starred ? ' on' : ''}" data-k="${esc(c.k)}" title="${starred ? 'Remove star' : 'Star lecture'}" aria-label="${starred ? 'Remove star' : 'Star lecture'}">${starred ? '\u2605' : '\u2606'}</button>`;
  const chVal = (c.c || '').trim();

  return `<article class="trow" data-k="${esc(c.k)}" data-idx="${idx + 1}">
    <div class="c-no">${starBtn}<span>${idx + 1}</span></div>
    <div class="c-main">
      <div class="mob-top">
        ${badge}
        <span class="mob-top-r">${starBtn}<span class="mob-date">${hi(dTop, hlRe)}</span></span>
      </div>
      <h3 class="c-title">${hi(c.t, hlRe)}</h3>
      ${chVal ? `<div class="c-chap${st.chap === chVal ? ' on' : ''}" data-chap="${esc(chVal)}" title="Click to filter by this chapter">${hi(chVal, hlRe)}</div>` : ''}
      ${syl}
    </div>
    <div class="c-cat">${badge}</div>
    <div class="c-meta">
      <div class="d1">${hi(dTop, hlRe)}</div>
      <div class="d2">${hi(c.co, hlRe)}</div>
    </div>
    <div class="c-acts">${links.join('')}</div>
  </article>`;
}

function sortLabel(hasQ) {
  const mode = (hasQ && !st.manualSort) ? 'relevance' : st.sort;
  return { relevance: 'Relevant', newest: 'Newest', oldest: 'Oldest', lecture: 'Lecture #' }[mode] || 'Newest';
}

function updateSummary(pool, shownCount, pq) {
  const nOn = st.courses.size;
  const filtered = nOn < courses.length || !!st.subj || !!st.chap || !!st.paper || !!st.kind || st.bmOnly || !!pq.raw;
  $('sub').textContent = `${pool.length} classes across ${nOn} course${nOn === 1 ? '' : 's'}`;
  $('count-pill').textContent = shownCount === pool.length ? `${shownCount}` : `${shownCount} / ${pool.length}`;
  $('srt').textContent = sortLabel(!!pq.raw);
  $('r-all').classList.toggle('on', !filtered);
  $('foot-range').textContent = `Showing ${shownCount} of ${pool.length} classes`;
}

function draw(pref = '') {
  const pq = parseQuery(st.q);
  if (st.subj && !DATA.some(c => st.courses.has(c.co) && bmOk(c) && matchAndScore(c, pq) > 0 && c.s === st.subj)) {
    st.subj = '';
  }
  const scope = scopePool(pq);
  if (pref === 'paper') {
    drawKindFilter(scope, pq);
    drawPaperFilter(scope, pq);
  } else {
    drawPaperFilter(scope, pq);
    drawKindFilter(scope, pq);
  }
  drawChapters(pq);
  const pool = basePool(pq);
  drawCourses();
  drawSubjects(pool);
  drawQbar(pq);
  const v = visible(pq);
  const hlRe = makeHlRe(pq);
  $('clr').classList.toggle('on', !!st.q);
  if (!st.courses.size) {
    $('list').innerHTML = `<div class="empty">No courses selected.<br><button class="pill-btn" id="re-on">Enable all courses</button></div>`;
    const b = $('re-on'); if (b) b.onclick = () => { st.courses = new Set(courses); draw(); };
  } else if (!v.length) {
    $('list').innerHTML = `<div class="empty">No classes match your current filters.<br><button class="pill-btn" id="re-flt">Clear filters</button></div>`;
    const b = $('re-flt'); if (b) b.onclick = resetFilters;
  } else {
    $('list').innerHTML = v.map((c, idx) => rowHtml(c, idx, hlRe)).join('');
  }
  updateSummary(pool, v.length, pq);
  scheduleSearchTrack(st.q, v.length, pq);
}

function resetFilters(src = '') {
  if (src) {
    SESS.filtersUsed++;
    track('filter_change', { filter_type: 'reset_all', filter_value: src });
  }
  st.q = ''; $('q').value = '';
  st.courses = new Set(courses);
  st.subj = '';
  st.chap = '';
  st.paper = 0;
  st.kind = '';
  st.bmOnly = false;
  st.manualSort = false;
  draw();
}

$('courses').onchange = e => {
  const cb = e.target; if (!cb || cb.tagName !== 'INPUT') return;
  const co = cb.dataset.co;
  if (cb.checked) st.courses.add(co); else st.courses.delete(co);
  SESS.filtersUsed++;
  track('filter_change', { filter_type: cb.checked ? 'course_on' : 'course_off', filter_value: co });
  draw();
};
$('c-all').onclick = () => {
  st.courses = new Set(courses);
  SESS.filtersUsed++;
  track('filter_change', { filter_type: 'course_bulk', filter_value: 'all' });
  draw();
};
$('c-none').onclick = () => {
  st.courses.clear();
  SESS.filtersUsed++;
  track('filter_change', { filter_type: 'course_bulk', filter_value: 'none' });
  draw();
};
$('subj-grid').onclick = e => {
  const b = e.target.closest('.schip'); if (!b) return;
  const v = b.dataset.v;
  st.subj = st.subj === v ? '' : v;
  SESS.filtersUsed++;
  track('filter_change', { filter_type: 'subject', filter_value: st.subj || 'All' });
  draw();
};
$('all-subj').onclick = () => {
  if (st.subj) {
    SESS.filtersUsed++;
    track('filter_change', { filter_type: 'subject', filter_value: 'All' });
  }
  st.subj = '';
  draw();
};
$('chap-sel').onchange = e => {
  st.chap = e.target.value;
  SESS.filtersUsed++;
  track('filter_change', { filter_type: 'chapter', filter_value: st.chap || 'All' });
  draw();
};
$('bm-btn').onclick = () => {
  st.bmOnly = !st.bmOnly;
  SESS.filtersUsed++;
  track('filter_change', { filter_type: 'starred_only', filter_value: st.bmOnly ? 'on' : 'off' });
  draw();
};
$('paper-sel').onchange = e => {
  st.paper = Number(e.target.value) || 0;
  SESS.filtersUsed++;
  track('filter_change', { filter_type: 'paper', filter_value: st.paper ? String(st.paper) : 'All' });
  draw('paper');
};
$('kind-sel').onchange = e => {
  st.kind = e.target.value || '';
  SESS.filtersUsed++;
  track('filter_change', { filter_type: 'class_kind', filter_value: st.kind || 'All' });
  draw('kind');
};
$('list').onclick = e => {
  const act = e.target.closest('a.act');
  if (act) {
    const row = act.closest('article.trow');
    const item = row && BY_K.get(row.dataset.k);
    const rtype = act.dataset.rtype || 'link';
    SESS.lecturesOpened++;
    if (rtype === 'notes') SESS.notesOpened++;
    else SESS.videosOpened++;
    const via = st.q.trim() ? 'search' : st.bmOnly ? 'starred' : st.chap ? 'chapter_filter' : st.subj ? 'subject_filter' : 'browse';
    track('lecture_open', {
      resource_type: rtype,
      resource_label: act.dataset.rlabel || '',
      lecture_key: item ? item.k : '',
      lecture_title: item ? item.t : '',
      subject: item ? item.s : '',
      chapter: item ? (item.c || '') : '',
      course: item ? (item.co || '') : '',
      lecture_no: item && item.l != null ? item.l : '',
      link_url: act.getAttribute('href') || '',
      rank_position: row && row.dataset && row.dataset.idx ? Number(row.dataset.idx) : 0,
      opened_via: via,
      active_query: st.q.trim() || '(none)',
      sec_since_load: Math.round((Date.now() - SESS.loadedAt) / 1000),
      clicks_in_session: SESS.lecturesOpened,
    });
    return;
  }
  const sb = e.target.closest('.bm-star');
  if (sb) {
    const k = sb.dataset.k;
    if (bmSet.has(k)) bmSet.delete(k); else { bmSet.add(k); SESS.starsAdded++; }
    saveBm();
    const item = BY_K.get(k);
    track('bookmark_toggle', {
      action: bmSet.has(k) ? 'star' : 'unstar',
      lecture_key: k,
      lecture_title: item ? item.t : '',
      subject: item ? item.s : '',
      total_starred: bmSet.size,
    });
    draw();
    return;
  }
  const ch = e.target.closest('.c-chap');
  if (ch && ch.dataset.chap) {
    st.chap = st.chap === ch.dataset.chap ? '' : ch.dataset.chap;
    SESS.filtersUsed++;
    track('filter_change', { filter_type: 'chapter', filter_value: st.chap || 'All' });
    draw();
  }
};
$('subj-trig').onclick = () => {
  const open = $('subj-card').classList.toggle('open');
  $('subj-trig').setAttribute('aria-expanded', String(open));
};
$('crs-trig').onclick = () => {
  const open = $('crs-card').classList.toggle('open');
  $('crs-trig').setAttribute('aria-expanded', String(open));
};
$('q').addEventListener('input', e => {
  st.q = e.target.value;
  if (!st.q.trim()) st.manualSort = false;
  draw();
});
$('clr').onclick = () => { st.q = ''; st.manualSort = false; $('q').value = ''; $('q').focus(); draw(); };
$('srt').onclick = () => {
  const hasQ = !!st.q.trim();
  const order = hasQ ? ['relevance', 'newest', 'oldest', 'lecture'] : ['newest', 'oldest', 'lecture'];
  const cur = (hasQ && !st.manualSort) ? 'relevance' : st.sort;
  const nxt = order[(order.indexOf(cur) + 1) % order.length];
  st.sort = nxt === 'relevance' ? 'newest' : nxt;
  st.manualSort = hasQ && nxt !== 'relevance';
  SESS.filtersUsed++;
  track('filter_change', { filter_type: 'sort', filter_value: nxt });
  draw();
};
$('r-all').onclick = () => resetFilters('rail');
$('r-subj').onclick = () => $('subj-card').scrollIntoView({ behavior: 'smooth', block: 'start' });
$('r-crs').onclick = () => $('crs-card').scrollIntoView({ behavior: 'smooth', block: 'start' });
$('r-search').onclick = () => { $('q').focus(); $('lectures').scrollIntoView({ behavior: 'smooth', block: 'start' }); };
$('top').onclick = () => window.scrollTo({ top: 0, behavior: 'smooth' });
window.addEventListener('scroll', () => {
  const sy = window.scrollY || 0;
  $('top').classList.toggle('on', sy > 420);
  if (!GA_ID || !isHosted) return;
  try {
    const docEl = document.documentElement;
    const maxScrollable = Math.max(1, (docEl.scrollHeight || 0) - (window.innerHeight || 0));
    const pct = Math.min(100, Math.round((sy / maxScrollable) * 100));
    if (pct > SESS.maxScroll) SESS.maxScroll = pct;
    for (const m of [25, 50, 75, 90]) {
      if (pct >= m && !SESS.scrollSent.has(m)) {
        SESS.scrollSent.add(m);
        track('scroll_milestone', {
          percent: m,
          sec_since_load: Math.round((Date.now() - SESS.loadedAt) / 1000),
          subject: st.subj || 'All',
        });
      }
    }
  } catch (e) {}
}, { passive: true });
document.addEventListener('keydown', e => {
  if (e.key === '/' && document.activeElement !== $('q')) { e.preventDefault(); $('q').focus(); }
  else if (e.key === 'Escape' && document.activeElement === $('q')) { $('q').value = ''; st.q = ''; st.manualSort = false; $('q').blur(); draw(); }
});
if (GA_ID && isHosted) {
  const flushActive = () => {
    if (SESS.visSince != null) {
      SESS.activeMs += Math.max(0, Date.now() - SESS.visSince);
      SESS.visSince = null;
    }
  };
  const sendSummary = (exitType) => {
    flushActive();
    if (SESS.summarySent) return;
    const activeSec = Math.round(SESS.activeMs / 1000);
    if (activeSec < 3 && SESS.lecturesOpened === 0) return;
    SESS.summarySent = true;
    track('study_session_summary', {
      exit_type: exitType,
      active_seconds: activeSec,
      total_seconds: Math.round((Date.now() - SESS.loadedAt) / 1000),
      lectures_opened: SESS.lecturesOpened,
      notes_opened: SESS.notesOpened,
      videos_opened: SESS.videosOpened,
      searches_count: SESS.searchesCount,
      filters_used: SESS.filtersUsed,
      stars_added: SESS.starsAdded,
      max_scroll_pct: SESS.maxScroll,
      last_subject: st.subj || 'All',
      transport_type: 'beacon',
    });
  };
  document.addEventListener('visibilitychange', () => {
    if (document.visibilityState === 'hidden') sendSummary('visibility_hidden');
    else if (SESS.visSince == null) { SESS.visSince = Date.now(); SESS.summarySent = false; }
  });
  window.addEventListener('pagehide', () => sendSummary('pagehide'));
}
draw();

const PW_KEY = 'class-shelf-pw';
(function initPaywall() {
  const pw = $('pw');
  if (!pw) return;
  let busy = false;
  const openPaywall = (trigger = 'unknown') => {
    busy = false;
    $('pw-pay').disabled = false;
    $('pw-skip').disabled = false;
    $('pw-udv').disabled = false;
    $('pw-msg').classList.remove('on');
    $('pw-msg').textContent = '';
    $('pw-card').classList.remove('shake');
    $('pw-sub').textContent = `Complete payment for all 4 courses to unlock ${DATA.length} classes:`;
    pw.classList.remove('fade');
    pw.classList.add('on');
    SESS.pwShownAt = Date.now();
    SESS.pwTrigger = trigger;
    track('paywall_open', { trigger });
  };
  const pwReaction = (choice) => {
    const hesitationSec = SESS.pwShownAt ? Number(((Date.now() - SESS.pwShownAt) / 1000).toFixed(1)) : 0;
    track('paywall_reaction', {
      choice,
      trigger: SESS.pwTrigger || 'unknown',
      hesitation_sec: hesitationSec,
    });
  };
  const finish = (choice) => {
    try { localStorage.setItem(PW_KEY, choice); } catch (e) {}
    pw.classList.add('fade');
    setTimeout(() => { pw.classList.remove('on', 'fade'); }, 360);
  };
  const lockBtns = () => {
    busy = true;
    $('pw-pay').disabled = true;
    $('pw-skip').disabled = true;
    $('pw-udv').disabled = true;
  };
  $('pw-skip').onclick = () => {
    if (busy) return;
    lockBtns();
    pwReaction('refused');
    const msg = $('pw-msg'), card = $('pw-card');
    msg.textContent = 'Fine \u{1F620} have it your way.';
    msg.classList.add('on');
    card.classList.add('shake');
    setTimeout(() => {
      card.classList.remove('shake');
      msg.textContent = 'Just kidding, you can have it for free anyway lmao';
      setTimeout(() => finish('skipped'), 1450);
    }, 1350);
  };
  $('pw-pay').onclick = () => {
    if (busy) return;
    lockBtns();
    pwReaction('tried_to_pay');
    const msg = $('pw-msg');
    msg.textContent = 'Lmao keep your money, you can have it for free!';
    msg.classList.add('on');
    setTimeout(() => finish('paid_attempt'), 1600);
  };
  $('pw-udv').onclick = () => {
    if (busy) return;
    lockBtns();
    pwReaction('udvash_redirect');
    const msg = $('pw-msg');
    msg.textContent = 'Whoa, alright\u2026 taking you to udvash.com';
    msg.classList.add('on');
    try { localStorage.setItem(PW_KEY, 'udvash'); } catch (e) {}
    setTimeout(() => { location.assign('https://udvash.com/'); }, 1900);
  };
  const rPay = $('r-pay');
  if (rPay) rPay.onclick = () => openPaywall('sidebar_rail');
  const mPay = $('m-pay');
  if (mPay) mPay.onclick = () => openPaywall('mobile_header');
  let seen = false;
  try { seen = !!localStorage.getItem(PW_KEY); } catch (e) {}
  if (!seen) openPaywall('auto_first_visit');
})();
</script>
'''


# =========================================================================== EXPORTER
class Exporter:
    def __init__(self, eng: "Engine"):
        self.e = eng

    def _class_context(self, rids=None):
        e = self.e
        all_classes = e.store.classes()
        chap = chapter_labels(all_classes)
        by: dict = {}
        for a in e.store.all_assets():
            by.setdefault(a["routine_id"], []).append(a)
        for c in all_classes:
            rid = c["routine_id"]
            if rids is not None and rid not in rids:
                continue
            ch_lbl = chap[rid]
            disp_ch = chapter_with_syllabus(c, ch_lbl)
            extra_lines = chapter_extra_lines(c, ch_lbl)
            acct = e.scanner.account_for_class(c)
            acct_label = e.cfg.account_label(acct)
            courses = ", ".join(json.loads(c.get("courses_json") or "[]"))
            al = by.get(rid, [])
            st = e.class_status(c, al)
            yield c, ch_lbl, disp_ch, extra_lines, acct, acct_label, courses, al, st

    def _rows(self, rids=None):
        for c, ch_lbl, disp_ch, _extra, acct, acct_label, courses, al, _st in self._class_context(rids):
            for a in al:
                yield c, ch_lbl, disp_ch, acct, acct_label, courses, a

    def _class_url(self, c):
        return self.e.scanner._href(c, self.e.cfg)

    def assets_csv(self, path, rids=None):
        with open(path, "w", newline="", encoding="utf-8-sig") as f:
            w = csv.writer(f)
            w.writerow(["account", "account_label", "subject", "date", "title", "chapter", "chapter_and_syllabus",
                        "syllabus", "lecture_no", "platform", "courses", "routine_id", "kind", "lang", "label",
                        "quality", "size_mb_hint", "stable_url", "youtube_url", "proxy_url", "proxy_album", "signed_url_current",
                        "signed_url_expires", "status", "local_path", "class_page"])
            for c, ch_lbl, disp_ch, acct, acct_label, courses, a in self._rows(rids):
                exp = datetime.fromtimestamp(a["expires_at"]).isoformat(timespec="minutes") if a.get("expires_at") else ""
                yt = a["signed_url"] if a["kind"] == "youtube" else ""
                stable = "" if a["kind"] == "youtube" else "https://" + a["key"]
                w.writerow([acct, acct_label, c["subject"], (c.get("start_iso") or "")[:16], c["title"],
                            ch_lbl, disp_ch, (c.get("syllabus") or "").replace("\n", " | "),
                            c.get("lecture_no") or "", c.get("platform") or "", courses,
                            c["routine_id"], a["kind"], a["lang"], a["label"], a["res"] or "",
                            a["size_hint"] or "", stable, yt, a.get("proxy_url") or "", a.get("proxy_album") or "",
                            "" if a["kind"] == "youtube" else a["signed_url"], exp, a["status"],
                            str(self.e.asset_path(a) or ""), self._class_url(c)])

    def classes_csv(self, path, rids=None):
        with open(path, "w", newline="", encoding="utf-8-sig") as f:
            w = csv.writer(f)
            w.writerow(["account", "account_label", "subject", "date", "title", "chapter", "chapter_and_syllabus",
                        "syllabus", "lecture_no", "platform", "courses", "routine_id", "status", "video_info",
                        "notes_info", "yt_info", "youtube", "videos", "notes", "proxy_urls", "note_urls", "video_urls",
                        "class_page"])
            for c, ch_lbl, disp_ch, _extra, acct, acct_label, courses, al, st in self._class_context(rids):
                vids = [a for a in al if a["kind"] == "video"]
                notes = [a for a in al if a["kind"] == "note"]
                yts = [a for a in al if a["kind"] == "youtube"]
                proxies = [p for a in notes + vids for p in ((a.get("proxy_url") or "").strip(),) if p]
                w.writerow([acct, acct_label, c["subject"], (c.get("start_iso") or "")[:16], c["title"],
                            ch_lbl, disp_ch, (c.get("syllabus") or "").replace("\n", " | "),
                            c.get("lecture_no") or "", c.get("platform") or "", courses,
                            c["routine_id"], st["status"], st["video"], st["notes"], st["yt"],
                            " ".join(a["signed_url"] for a in yts), len(vids), len(notes),
                            " ".join(proxies),
                            " ".join((a.get("proxy_url") or "").strip() or a["signed_url"]
                                     for a in notes if (a.get("proxy_url") or a.get("signed_url"))),
                            " ".join((a.get("proxy_url") or "").strip() or a["signed_url"]
                                     for a in vids if (a.get("proxy_url") or a.get("signed_url"))),
                            self._class_url(c)])

    def json_dump(self, path, rids=None):
        out = []
        for c, ch_lbl, disp_ch, extra_lines, acct, acct_label, _courses, al, st in self._class_context(rids):
            cd = dict(c)
            cd["account"] = acct
            cd["account_label"] = acct_label
            cd["courses"] = json.loads(cd.pop("courses_json") or "[]")
            cd["subjects"] = json.loads(cd.pop("subjects_json") or "[]")
            cd["chapter_label"] = ch_lbl
            cd["chapter_with_syllabus"] = disp_ch
            cd["syllabus_extra_lines"] = extra_lines
            cd["status_info"] = st
            cd["class_page"] = self._class_url(c)
            cd["assets"] = [{k: v for k, v in a.items() if k not in ("id",)} for a in al]
            out.append(cd)
        Path(path).write_text(json.dumps(out, indent=2, ensure_ascii=False), encoding="utf-8")

    def youtube_txt(self, path, rids=None):
        by = {}
        for c, _ch_lbl, disp_ch, _acct, _acct_label, _courses, a in self._rows(rids):
            if a["kind"] == "youtube":
                raw_courses = json.loads(c.get("courses_json") or "[]")
                course = (raw_courses[0] if raw_courses else "").strip() or "Other"
                by.setdefault(c["subject"], []).append(
                    f"{(c.get('start_iso') or '')[:10]}  [{course}]  {c['title']}\n"
                    f"    Chapter/Syllabus: {disp_ch}\n"
                    f"    {a['signed_url']}"
                )
        lines = []
        for s in sorted(by):
            lines += [f"=== {s} ({len(by[s])}) ===", *by[s], ""]
        Path(path).write_text("\n".join(lines), encoding="utf-8")

    def aria2_input(self, path, rids=None):
        """aria2c -i file : uses permanent proxy links when present, else links valid for 20+ minutes."""
        jobs, _ = self.e.dm.plan(sorted(rids) if rids is not None else [c["routine_id"] for c in self.e.store.classes()])
        n = skipped = 0
        with open(path, "w", encoding="utf-8") as f:
            for j in jobs:
                for a, dest in j["items"]:
                    proxy = (a.get("proxy_url") or "").strip()
                    url = proxy if proxy.startswith(("https://", "http://")) else a.get("signed_url")
                    if a["kind"] == "youtube" or not url:
                        continue
                    if url != proxy and a.get("expires_at") and a["expires_at"] - time.time() < 20 * 60:
                        skipped += 1
                        continue
                    f.write(f"{url}\n  dir={dest.parent}\n  out={dest.name}\n")
                    n += 1
        return dict(written=n, expired=skipped)

    def html_index(self, path=None, rids=None):
        """A small, shareable page. Deliberately leaves out account numbers, passwords, routine/program IDs,
        Catbox userhashes, class-page URLs and expiring signed links - hardcodes proxy links when available,
        else relative links to locally saved files alongside YouTube links, titles and syllabi."""
        e = self.e
        out_dir = e.out_dir()
        path = Path(path or out_dir / "index.html")
        base = path.parent.resolve()

        def rel(p):
            try:
                if not p or not Path(p).exists():
                    return None
                return quote(Path(p).resolve().relative_to(base).as_posix())
            except (ValueError, OSError):
                return None                                    # outside the page's folder: never expose absolute paths

        data = []
        for c, ch_lbl, _disp, extra, _acct, _acct_label, _courses, al, st in self._class_context(rids):
            vids, note_cands = [], []
            for a in al:
                proxy = (a.get("proxy_url") or "").strip()
                is_proxy = proxy.startswith(("https://", "http://"))
                lp = e.asset_path(a)
                if is_proxy:
                    u = proxy
                elif a["status"] == "done":
                    u = rel(lp)
                else:
                    u = None
                if not u:
                    continue
                if a["kind"] == "video":
                    vids.append([u, f"Video {a['res']}p" if a.get("res") else "Video"])
                elif a["kind"] == "note":
                    note_cands.append((u, is_proxy, lp))
            notes_dup = False
            if len(note_cands) <= 1:
                notes = [[u, "Notes"] for u, _p, _lp in note_cands]
            else:
                sizes = []
                size_counts: dict[int, int] = {}
                for _u, _p, lp in note_cands:
                    sz = None
                    if lp:
                        try:
                            p = Path(lp)
                            if p.exists() and p.stat().st_size > 0:
                                sz = p.stat().st_size
                        except OSError:
                            sz = None
                    sizes.append(sz)
                    if sz is not None:
                        size_counts[sz] = size_counts.get(sz, 0) + 1
                shas: list[str | None] = []
                best_url_for_sha: dict[str, tuple[bool, str]] = {}
                for (u, is_proxy, lp), sz in zip(note_cands, sizes):
                    sha = _file_sha256(lp) if (sz is not None and size_counts.get(sz, 0) > 1) else None
                    shas.append(sha)
                    if sha:
                        prev = best_url_for_sha.get(sha)
                        if prev is None or (not prev[0] and is_proxy):
                            best_url_for_sha[sha] = (is_proxy, u)
                notes = []
                seen_urls: set[str] = set()
                seen_shas: set[str] = set()
                for (u, _is_proxy, _lp), sha in zip(note_cands, shas):
                    if sha:
                        if sha in seen_shas:
                            notes_dup = True
                        else:
                            seen_shas.add(sha)
                        u = best_url_for_sha[sha][1]
                    if u in seen_urls:
                        notes_dup = True
                    seen_urls.add(u)
                    notes.append([u, "Notes"])
                if len(notes) > 1:
                    notes = [[u, f"Notes {i}"] for i, (u, _l) in enumerate(notes, 1)]
            yts = [a["signed_url"] for a in al if a["kind"] == "youtube" and a.get("signed_url")]
            lines = list(extra or []) or [s.strip() for s in (c.get("syllabus") or "").splitlines()
                                          if s.strip() and s.strip() != ch_lbl]
            raw_courses = json.loads(c.get("courses_json") or "[]")
            course = (raw_courses[0] if raw_courses else "").strip() or "Other"
            item = dict(
                k=hashlib.md5(str(c["routine_id"]).encode()).hexdigest()[:8],
                s=c.get("subject") or "Other", d=(c.get("start_iso") or "")[:10], co=course,
                t=c.get("title") or "", c=ch_lbl or "", x=lines, yt=yts, v=vids, n=notes,
                r=1 if c.get("resolved_at") else 0)
            if notes_dup:
                item["nd"] = 1
            if c.get("lecture_no") is not None:
                item["l"] = int(c["lecture_no"])
            if c.get("chapter_no") is not None:
                item["cn"] = int(c["chapter_no"])
            data.append(item)
        blob = json.dumps(data, ensure_ascii=False, separators=(",", ":"))
        blob = blob.replace("</", "<\\/").replace("<!--", "<\\!--")
        ga_id = re.sub(r"[^A-Za-z0-9_-]", "", (getattr(e.cfg, "ga_measurement_id", "") or "").strip())
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(INDEX_TEMPLATE.replace("__DATA__", blob).replace("__GA_ID__", json.dumps(ga_id)), encoding="utf-8")
        return path

    def push_github(self, path=None, commit_message: str | None = None) -> dict:
        """Upload/update index.html directly in a GitHub repository via the Contents API."""
        cfg = self.e.cfg
        parsed = _parse_github_repo(cfg.github_repo)
        if not parsed:
            raise PortalError("Set a GitHub repository first (e.g. username/repo).")
        token = (cfg.github_token or "").strip()
        if not token:
            raise PortalError("Enter a GitHub Personal Access Token (with Contents: Read & Write) first.")
        owner, repo = parsed
        branch = (cfg.github_branch or "main").strip() or "main"
        remote_path = (cfg.github_path or "index.html").strip().lstrip("/") or "index.html"
        local_path = Path(path or (self.e.out_dir() / "index.html"))
        if not local_path.exists():
            raise PortalError(f"File not found: {local_path}")
        raw = local_path.read_bytes()
        local_sha = hashlib.sha1(f"blob {len(raw)}\0".encode("ascii") + raw).hexdigest()
        api_url = f"https://api.github.com/repos/{owner}/{repo}/contents/{quote(remote_path, safe='/')}"
        headers = {
            "Authorization": f"Bearer {token}",
            "Accept": "application/vnd.github+json",
            "X-GitHub-Api-Version": "2022-11-28",
            "User-Agent": "UdvashClassGrabber",
        }
        timeout = (cfg.connect_timeout, max(60, cfg.read_timeout))
        proxies = ({"http": cfg.proxy, "https": cfg.proxy} if cfg.proxy else {})

        def _gh_err(resp) -> str:
            try:
                j = resp.json()
                if isinstance(j, dict) and j.get("message"):
                    return str(j["message"])[:200]
            except Exception:
                pass
            return (resp.text or "").strip()[:200] or "unknown error"

        with requests.Session() as sess:
            sess.verify = cfg.verify_ssl
            if proxies:
                sess.proxies.update(proxies)
            r = sess.get(api_url, headers=headers, params={"ref": branch}, timeout=timeout)
            if r.status_code == 200:
                remote_sha = (r.json() or {}).get("sha")
                if remote_sha == local_sha:
                    log.info("GitHub %s/%s:%s (%s) is already up to date.", owner, repo, remote_path, branch)
                    return dict(changed=False, repo=f"{owner}/{repo}", branch=branch, path=remote_path, sha=remote_sha)
            elif r.status_code == 404:
                remote_sha = None
            else:
                raise PortalError(f"GitHub read failed (HTTP {r.status_code}): {_gh_err(r)}")

            payload: dict = {
                "message": commit_message or f"Update {remote_path} ({datetime.now().strftime('%Y-%m-%d %H:%M')})",
                "content": base64.b64encode(raw).decode("ascii"),
                "branch": branch,
            }
            if remote_sha:
                payload["sha"] = remote_sha
            r2 = sess.put(api_url, headers=headers, json=payload, timeout=timeout)
            if r2.status_code in (200, 201):
                body_j = r2.json() or {}
                commit_sha = ((body_j.get("commit") or {}).get("sha") or "")[:7]
                html_url = (body_j.get("content") or {}).get("html_url") or ""
                log.info("Pushed %s to GitHub %s/%s (%s) @ %s", remote_path, owner, repo, branch, commit_sha or "ok")
                return dict(changed=True, repo=f"{owner}/{repo}", branch=branch, path=remote_path,
                            commit=commit_sha, html_url=html_url)
            raise PortalError(f"GitHub push failed (HTTP {r2.status_code}): {_gh_err(r2)}")


# =========================================================================== ENGINE (glue)
class Engine:
    def __init__(self, cfg: Config | None = None, events: queue.Queue | None = None, data_dir: Path = DATA_DIR,
                 save_config_on_close: bool = True):
        self.data_dir = Path(data_dir)
        self.data_dir.mkdir(parents=True, exist_ok=True)
        self.base_dir = self.data_dir.resolve().parent if self.data_dir.resolve().name == "udvash_data" else APP_DIR
        self.save_config_on_close = save_config_on_close
        self.cfg = cfg or Config.load(self.data_dir / "config.json")
        self.events = events if events is not None else queue.Queue()
        self.ctl = Control(self.cfg)
        db_path = self.data_dir / "library.sqlite"
        seed_db = APP_DIR / "library.sqlite"
        if not db_path.exists() and seed_db.exists() and seed_db.resolve() != db_path.resolve():
            try:
                shutil.copy2(seed_db, db_path)
            except OSError:
                pass
        self.store = Store(db_path)
        self.subject_names = dict(DEFAULT_SUBJECTS)
        self.filters: dict = {}
        self.portal = Portal(self)
        self.scanner = Scanner(self)
        self.dm = DownloadManager(self)
        self.exporter = Exporter(self)
        migrated = self.store.migrate_local_paths(self.out_dir())
        if migrated:
            log.info("Normalized %d saved file path(s) to portable relative paths.", migrated)

    def out_dir(self) -> Path:
        return self.cfg.out_path(self.base_dir)

    def asset_path(self, a_or_lp) -> Path | None:
        lp = a_or_lp.get("local_path") if isinstance(a_or_lp, dict) else a_or_lp
        return resolve_stored_path(lp, self.out_dir())

    def store_path(self, p: Path) -> str:
        return to_stored_path(p, self.out_dir())

    def emit(self, *args):
        self.events.put(args)

    def apply_net(self):
        self.portal.apply_net()
        self.dm.apply_net()

    def all_rids(self):
        return [c["routine_id"] for c in self.store.classes()]

    def selected_subjects(self):
        names = self.subject_names
        return [(sid, names.get(sid, sid)) for sid in self.cfg.subject_ids]

    def class_status(self, cls: dict, assets: list | None = None) -> dict:
        """Compact per-class summary used by the GUI table and the CLI."""
        assets = self.store.assets(cls["routine_id"]) if assets is None else assets
        sel = select_assets(self.cfg, assets)
        vids = [a for a in assets if a["kind"] == "video"]
        notes = [a for a in assets if a["kind"] == "note"]
        yts = [a for a in assets if a["kind"] == "youtube"]
        done = [a for a in sel if a["status"] == "done"]
        failed = [a for a in sel if a["status"] == "failed"]
        if not cls.get("resolved_at"):
            st = "not scanned yet" if not cls.get("resolve_error") else "scan failed"
        elif not assets:
            st = "no content"
        elif not sel:
            st = "nothing selected"
        elif len(done) == len(sel):
            st = "complete"
            if self.cfg.want_mp4 and not vids:
                st += " · no MP4"
            if self.cfg.want_youtube and not yts:
                st += " · no YT link"
        elif failed:
            st = f"failed {len(failed)}"
        elif done:
            st = f"partial {len(done)}/{len(sel)}"
        else:
            st = "ready"
        vt = " ".join(f"{('✓' if a['status'] == 'done' else '✗' if a['status'] == 'failed' else '')}{a['res'] or '?'}p"
                      + ("☁" if (a.get("proxy_url") or "").strip().startswith("http") else "")
                      + (f"·{a['size_hint']:.0f}MB" if a.get("size_hint") else "") for a in vids)
        notes_proxied = bool(notes and all((a.get("proxy_url") or "").strip().startswith("http") for a in notes))
        notes_any_proxied = any((a.get("proxy_url") or "").strip().startswith("http") for a in notes)
        notes_tag = ("✓" if notes and all(a["status"] == "done" for a in notes) else "") + (str(len(notes)) if notes else "")
        if notes_proxied:
            notes_tag += "☁"
        elif notes_any_proxied:
            notes_tag += "·☁"
        return dict(status=st, video=vt, notes=notes_tag,
                    yt="yes" if yts else "", n_assets=len(assets))

    def close(self):
        if self.save_config_on_close:
            try:
                self.cfg.save(self.data_dir / "config.json")
            except Exception:
                pass
        self.store.close()


# =========================================================================== DIAGNOSTICS
def diagnose(eng: "Engine") -> Path:
    """Save the raw HTML of the key pages (no cookies/passwords) so any layout change can be inspected."""
    eng.portal._dumps = 0
    d = eng.data_dir / "debug"
    d.mkdir(exist_ok=True)
    eng.portal.ensure_session()
    r = eng.portal.request("GET", eng.cfg.base + eng.cfg.past_classes_path)
    eng.portal.dump_debug("diag_pastclasses", body(r))
    sid = (eng.cfg.subject_ids or ["0"])[0]
    r = eng.portal.request("POST", eng.cfg.base + eng.cfg.list_endpoint, ajax=True,
                           data={eng.cfg.p_course: "0", eng.cfg.p_subject: sid, eng.cfg.p_lecture: "0",
                                 eng.cfg.p_page: "0", eng.cfg.p_search: ""})
    eng.portal.dump_debug("diag_list_page0", body(r))
    cards = parse_list_cards(body(r), eng.cfg.base)
    log.info("Diagnostics: list page 0 of subject %s parsed into %d cards.", sid, len(cards))
    if cards:
        vurl = cards[0]["video_href"] or cards[0]["notes_href"]
        r = eng.portal.request("GET", set_query(vurl, isNotes="false", videoId="1"))
        eng.portal.dump_debug("diag_class_page", body(r))
        r = eng.portal.request("GET", set_query(vurl, isNotes="true", videoId=""))
        eng.portal.dump_debug("diag_notes_page", body(r))
    return d


def open_path(p):
    p = str(p)
    try:
        if sys.platform.startswith("win"):
            os.startfile(p)                                    # type: ignore[attr-defined]
        elif sys.platform == "darwin":
            subprocess.Popen(["open", p])
        else:
            subprocess.Popen(["xdg-open", p])
    except Exception as ex:
        log.warning("Could not open %s: %s", p, ex)


def _kr_get(user):
    try:
        import keyring
        return keyring.get_password(APP_NAME, user) or ""
    except Exception:
        return ""


def _kr_set(user, pw):
    try:
        import keyring
        keyring.set_password(APP_NAME, user, pw)
        return True
    except Exception:
        return False


def _kr_del(user):
    try:
        import keyring
        keyring.delete_password(APP_NAME, user)
    except Exception:
        pass


def _have_keyring():
    try:
        import keyring  # noqa: F401
        return True
    except Exception:
        return False


# =========================================================================== GUI
try:
    import tkinter as tk
    from tkinter import ttk, filedialog, messagebox
except Exception:                                              # Tk missing / headless
    tk = None


class Tip:
    """Tiny hover tooltip."""

    def __init__(self, w, text):
        self.w, self.text, self.tw = w, text, None
        w.bind("<Enter>", self.show, add="+")
        w.bind("<Leave>", self.hide, add="+")
        w.bind("<ButtonPress>", self.hide, add="+")

    def show(self, _=None):
        if self.tw or not self.text:
            return
        x, y = self.w.winfo_rootx() + 12, self.w.winfo_rooty() + self.w.winfo_height() + 4
        self.tw = tk.Toplevel(self.w)
        self.tw.wm_overrideredirect(True)
        self.tw.wm_geometry(f"+{x}+{y}")
        tk.Label(self.tw, text=self.text, justify="left", background="#fffbe6", foreground="#222",
                 relief="solid", borderwidth=1, wraplength=380, padx=6, pady=4).pack()

    def hide(self, _=None):
        if self.tw:
            self.tw.destroy()
            self.tw = None


STATUS_FILTERS = ["All", "Not scanned yet", "Ready", "Complete", "Partial", "Failed", "No content"]
QUALITIES = ["highest", "1080", "720", "480", "360", "lowest", "all"]
EXISTING = {"skip": "Skip if the file is already there", "verify": "Check them, re-download damaged ones",
            "overwrite": "Download everything again"}
AFTER = {"none": "Do nothing", "quit": "Close this program", "shutdown": "Shut down the computer (90 s warning)"}
SCOPES = {"selected": "Rows selected in the Library", "shown": "All rows currently shown", "all": "Every class"}


class App(tk.Tk if tk else object):
    def __init__(self, data_dir: Path = DATA_DIR):
        super().__init__()
        self.title(f"{APP_NAME} {VERSION}")
        self.geometry("1260x820")
        self.minsize(1040, 700)
        self.events: queue.Queue = queue.Queue()
        setup_logging(self.events, data_dir)
        self.cfg = Config.load(data_dir / "config.json")
        self.eng = Engine(self.cfg, self.events, data_dir)
        self.eng.portal.interactive = True
        self.vars, self.subject_vars = {}, {}
        self.job = None
        self.job_name = ""
        self.catbox_job = None
        self.catbox_stop = threading.Event()
        self.catbox_buttons = []
        self._pending_after_finish = False
        self._loading = True
        self._dirty = True
        self._last_refresh = 0.0
        self._cfg_timer = None
        self._need_login_shown = False
        self.sort = ("subject", False)
        self.busy_buttons = []
        self.scope_var = tk.StringVar(value="shown")
        self._style()
        self._build()
        self._loading = False
        self.push_vars()
        self.refresh_library()
        self.after(150, self._poll)
        self.after(500, self.try_resume_session)
        self.protocol("WM_DELETE_WINDOW", self.on_close)

    # ------------------------------------------------------------------ helpers
    def _style(self):
        st = ttk.Style(self)
        if not sys.platform.startswith("win"):
            try:
                st.theme_use("clam")
            except tk.TclError:
                pass
        st.configure("Treeview", rowheight=24)
        st.configure("Big.TLabel", font=("TkDefaultFont", 11, "bold"))
        st.configure("Go.TButton", font=("TkDefaultFont", 10, "bold"))
        st.configure("TLabelframe.Label", font=("TkDefaultFont", 10, "bold"))

    def V(self, name, kind=str):
        cls = {str: tk.StringVar, int: tk.IntVar, float: tk.DoubleVar, bool: tk.BooleanVar}[kind]
        v = cls(value=getattr(self.cfg, name))
        v.trace_add("write", lambda *_: self._cfg_changed())
        self.vars[name] = (v, kind)
        return v

    def _cfg_changed(self):
        if self._loading:
            return
        if self._cfg_timer:
            self.after_cancel(self._cfg_timer)
        self._cfg_timer = self.after(350, self.push_vars)

    def tip(self, w, text):
        Tip(w, text)
        return w

    def push_vars(self):
        cfg = self.cfg
        for name, (v, kind) in self.vars.items():
            try:
                val = v.get()
            except (tk.TclError, ValueError):
                continue
            setattr(cfg, name, kind(val))
        cfg.workers = max(1, min(4, int(cfg.workers)))
        cfg.retries = max(0, int(cfg.retries))
        cfg.speed_limit_kbps = max(0, int(cfg.speed_limit_kbps))
        cfg.languages = [l for l, v in (("Bn", self.lang_bn), ("En", self.lang_en)) if v.get()] or ["Bn"]
        cfg.subject_ids = [sid for sid, v in self.subject_vars.items() if v.get()]
        cfg.course_id = self._combo_id(self.course_cb.get(), "0")
        cfg.lecture_type = self._combo_id(self.lecture_cb.get(), "0")
        cfg.base_url = cfg.base_url.strip() or "https://online.udvash-unmesh.com"
        cfg.video_mode = ("both" if (cfg.want_mp4 and cfg.want_youtube)
                          else "mp4" if cfg.want_mp4
                          else "youtube" if cfg.want_youtube
                          else "none")
        self.eng.portal.set_credentials(cfg.username, cfg.password)
        if cfg.username_2.strip() and cfg.password_2:
            self.eng.portal.set_credentials(cfg.username_2.strip(), cfg.password_2)
        try:
            cfg.save(self.eng.data_dir / "config.json")
        except OSError:
            pass
        self.eng.apply_net()
        self.update_preview()
        self._dirty = True

    @staticmethod
    def _combo_id(text, default):
        m = re.search(r"\[(-?\d+)\]\s*$", text or "")
        return m.group(1) if m else default

    def open_url(self, url):
        webbrowser.open(url)

    # ------------------------------------------------------------------ layout
    def _build(self):
        top = ttk.Frame(self, padding=(10, 8, 10, 2))
        top.pack(side="top", fill="x")
        self.sync_btn = ttk.Button(top, text="⚡  Sync & Export", style="Go.TButton", command=self.do_sync_all)
        self.sync_btn.pack(side="left")
        self.tip(self.sync_btn,
                 "1-click full update:\n"
                 "1. Ensure login on enabled accounts\n"
                 "2. Scan class lists for new classes\n"
                 "3. Read links of any newly found / unread classes\n"
                 "4. Download new files (+ auto-upload to Catbox if ticked)\n"
                 "5. Export full browsable index.html (and push to GitHub if ticked)")
        self.top_stop_btn = ttk.Button(top, text="⏹  Stop", command=self.do_stop, state="disabled")
        self.top_stop_btn.pack(side="left", padx=6)
        gh_chk = ttk.Checkbutton(top, text="Also push index.html to GitHub", variable=self.V("github_auto_push", bool))
        gh_chk.pack(side="left", padx=(10, 6))
        self.tip(gh_chk, "When ticked, ⚡ Sync & Export also commits & pushes index.html to your GitHub repo (configure it on the 4 · Export tab).")
        ttk.Button(top, text="📂 Output folder", command=lambda: open_path(self.eng.out_dir())).pack(side="left", padx=(4, 0))
        self.top_pbar = ttk.Progressbar(top, length=180, mode="determinate")
        self.top_pbar.pack(side="right")
        self.top_status = ttk.Label(top, text="1-click: Login → Scan → Read new → Download → Export", foreground="#57606a")
        self.top_status.pack(side="right", padx=(10, 8))
        self.busy_buttons.append(self.sync_btn)

        bar = ttk.Frame(self, padding=(10, 4))
        bar.pack(side="bottom", fill="x")
        self.status = ttk.Label(bar, text="Ready.")
        self.status.pack(side="left")
        self.pbar = ttk.Progressbar(bar, length=300, mode="determinate")
        self.pbar.pack(side="right")

        nb = self.nb = ttk.Notebook(self)
        nb.pack(side="top", fill="both", expand=True, padx=8, pady=(4, 0))
        self.t_conn, self.t_lib, self.t_dl, self.t_exp, self.t_log, self.t_adv = [ttk.Frame(nb, padding=10) for _ in range(6)]
        for f, n in ((self.t_conn, "1 · Connect"), (self.t_lib, "2 · Library"), (self.t_dl, "3 · Download"),
                     (self.t_exp, "4 · Export"), (self.t_log, "Log"), (self.t_adv, "Advanced")):
            nb.add(f, text=f"  {n}  ")
        self._tab_connect()
        self._tab_library()
        self._tab_download()
        self._tab_export()
        self._tab_log()
        self._tab_advanced()

    def _lf(self, parent, text, **kw):
        f = ttk.LabelFrame(parent, text=text, padding=8)
        return f

    # -- Connect
    def _tab_connect(self):
        t = self.t_conn
        t.columnconfigure(0, weight=1)
        acc = self._lf(t, "Accounts")
        acc.grid(sticky="ew")
        acc.columnconfigure(2, weight=1)
        ttk.Label(acc, text="Website").grid(row=0, column=0, sticky="w", pady=3)
        ttk.Entry(acc, textvariable=self.V("base_url")).grid(row=0, column=1, columnspan=4, sticky="ew", pady=3)

        # Account 1 (1st Year + common courses)
        ttk.Checkbutton(acc, text="1st Year", variable=self.V("enable_acc_1", bool)).grid(row=1, column=0, sticky="w", pady=3, padx=(0, 8))
        ttk.Label(acc, text="Reg no.").grid(row=1, column=1, sticky="w", pady=3, padx=(0, 4))
        ttk.Entry(acc, textvariable=self.V("username"), width=18).grid(row=1, column=2, sticky="w", pady=3)
        ttk.Label(acc, text="Password").grid(row=1, column=3, sticky="w", pady=3, padx=(10, 4))
        pw1_f = ttk.Frame(acc)
        pw1_f.grid(row=1, column=4, sticky="w", pady=3)
        self.pw_var = self.V("password")
        self.pw_entry = ttk.Entry(pw1_f, textvariable=self.pw_var, show="•", width=22)
        self.pw_entry.pack(side="left")
        self.show_pw = tk.BooleanVar(value=False)
        ttk.Checkbutton(pw1_f, text="Show", variable=self.show_pw,
                        command=lambda: self.pw_entry.configure(show="" if self.show_pw.get() else "•")).pack(side="left", padx=4)

        # Account 2 (2nd Year)
        ttk.Checkbutton(acc, text="2nd Year", variable=self.V("enable_acc_2", bool)).grid(row=2, column=0, sticky="w", pady=3, padx=(0, 8))
        ttk.Label(acc, text="Reg no.").grid(row=2, column=1, sticky="w", pady=3, padx=(0, 4))
        ttk.Entry(acc, textvariable=self.V("username_2"), width=18).grid(row=2, column=2, sticky="w", pady=3)
        ttk.Label(acc, text="Password").grid(row=2, column=3, sticky="w", pady=3, padx=(10, 4))
        pw2_f = ttk.Frame(acc)
        pw2_f.grid(row=2, column=4, sticky="w", pady=3)
        self.pw2_var = self.V("password_2")
        self.pw2_entry = ttk.Entry(pw2_f, textvariable=self.pw2_var, show="•", width=22)
        self.pw2_entry.pack(side="left")
        self.show_pw2 = tk.BooleanVar(value=False)
        ttk.Checkbutton(pw2_f, text="Show", variable=self.show_pw2,
                        command=lambda: self.pw2_entry.configure(show="" if self.show_pw2.get() else "•")).pack(side="left", padx=4)

        kr = ttk.Checkbutton(acc, text="Remember passwords (saved in udvash_data/secrets.json)", variable=self.V("remember_password", bool))
        kr.grid(row=3, column=0, columnspan=5, sticky="w", pady=(4, 0))
        ttk.Checkbutton(acc, text="Log in again automatically if the session expires",
                        variable=self.V("auto_relogin", bool)).grid(row=4, column=0, columnspan=5, sticky="w")
        r = ttk.Frame(acc)
        r.grid(row=5, column=0, columnspan=5, sticky="w", pady=(4, 0))
        ttk.Label(r, text="but at most").pack(side="left")
        ttk.Spinbox(r, from_=1, to=30, width=4, textvariable=self.V("max_relogins_per_hour", int)).pack(side="left", padx=4)
        ttk.Label(r, text="times per hour (stops fights with your browser session)").pack(side="left")
        btn = ttk.Frame(acc)
        btn.grid(row=6, column=0, columnspan=5, sticky="w", pady=(10, 2))
        ttk.Button(btn, text="Log in (enabled accounts)", style="Go.TButton", command=self.do_login).pack(side="left")
        ttk.Button(btn, text="Check saved sessions", command=self.try_resume_session).pack(side="left", padx=6)
        ttk.Button(btn, text="Log out all", command=self.do_logout).pack(side="left")
        self.conn_label = ttk.Label(acc, text="●  Not logged in", style="Big.TLabel", foreground="#cf222e")
        self.conn_label.grid(row=7, column=0, columnspan=5, sticky="w", pady=(8, 0))

        ck = self._lf(t, "Alternative: use cookies copied from your browser (if login fails or has a CAPTCHA)")
        ck.grid(sticky="ew", pady=(10, 0))
        ck.columnconfigure(0, weight=1)
        self.cookie_text = tk.Text(ck, height=4, wrap="char")
        self.cookie_text.grid(row=0, column=0, columnspan=2, sticky="ew")
        self.cookie_text.insert("1.0", self.cfg.cookie_header)
        ttk.Checkbutton(ck, text="Use these cookies instead of the password", variable=self.V("use_cookie_login", bool)).grid(row=1, column=0, sticky="w")
        ttk.Button(ck, text="Use these cookies", command=self.do_cookies).grid(row=1, column=1, sticky="e", pady=4)
        ttk.Label(ck, wraplength=1000, foreground="#57606a", justify="left",
                  text="How: log in normally in Chrome/Edge → press F12 (or ⋮ → More tools → Developer tools) → Network tab → reload → click any "
                       "request to online.udvash-unmesh.com → Headers → Request Headers → copy the whole value of “cookie”. Paste it above.").grid(row=2, column=0, columnspan=2, sticky="w")
        ttk.Label(t, wraplength=1000, foreground="#9a6700", justify="left",
                  text="⚠ The portal allows ONE login at a time. While this program is working, don't use the same account in your browser or phone – "
                       "each login kicks the other one out. The program re-uses its saved session when it can so your browser isn't logged out needlessly."
                  ).grid(sticky="w", pady=(12, 0))

    # -- Library
    def _tab_library(self):
        t = self.t_lib
        t.columnconfigure(0, weight=1)
        t.rowconfigure(2, weight=1)
        sc = self._lf(t, "What to scan")
        sc.grid(sticky="ew")
        sc.columnconfigure(0, weight=1)
        self.subj_frame = ttk.Frame(sc)
        self.subj_frame.grid(row=0, column=0, sticky="w")
        self._build_subjects([(s, n) for s, n in DEFAULT_SUBJECTS])
        side = ttk.Frame(sc)
        side.grid(row=0, column=1, sticky="ne")
        ttk.Button(side, text="All", width=5, command=lambda: self._set_subjects(True)).pack(side="left")
        ttk.Button(side, text="None", width=5, command=lambda: self._set_subjects(False)).pack(side="left", padx=3)
        b = ttk.Button(side, text="Reload list from site", command=self.do_filters)
        b.pack(side="left")
        self.tip(b, "Reads the Subject / Course dropdowns from the Past Classes page (needs login).")
        o = ttk.Frame(sc)
        o.grid(row=1, column=0, columnspan=2, sticky="w", pady=(6, 0))
        ttk.Label(o, text="Course").pack(side="left")
        self.course_cb = ttk.Combobox(o, width=34, state="readonly", values=["All courses [0]"])
        self.course_cb.set("All courses [0]")
        self.course_cb.pack(side="left", padx=(4, 12))
        self.course_cb.bind("<<ComboboxSelected>>", lambda e: self._cfg_changed())
        ttk.Label(o, text="Class type").pack(side="left")
        self.lecture_cb = ttk.Combobox(o, width=16, state="readonly", values=["All [0]"])
        self.lecture_cb.set("All [0]")
        self.lecture_cb.pack(side="left", padx=(4, 12))
        self.lecture_cb.bind("<<ComboboxSelected>>", lambda e: self._cfg_changed())
        self.lang_bn = tk.BooleanVar(value="Bn" in self.cfg.languages)
        self.lang_en = tk.BooleanVar(value="En" in self.cfg.languages)
        for txt, var in (("Bangla version", self.lang_bn), ("English version", self.lang_en)):
            c = ttk.Checkbutton(o, text=txt, variable=var, command=self._cfg_changed)
            c.pack(side="left", padx=4)
        self.tip(c, "Also look at the English page of every class. Files shared by both versions are not duplicated.")
        c = ttk.Checkbutton(o, text="Cross-check with “all subjects”", variable=self.V("crosscheck_all", bool))
        c.pack(side="left", padx=(12, 0))
        self.tip(c, f"Also scans the all-subjects list and files anything missing from the per-subject lists under “{UNSORTED_SUBJECT}”, so no class is silently missed.")
        a = ttk.Frame(sc)
        a.grid(row=2, column=0, columnspan=2, sticky="w", pady=(8, 0))
        b1 = ttk.Button(a, text="①  Scan class lists", style="Go.TButton", command=self.do_scan)
        b2 = ttk.Button(a, text="②  Read the links of every class", style="Go.TButton", command=lambda: self.do_resolve("all"))
        b3 = ttk.Button(a, text="Re-read selected", command=lambda: self.do_resolve("selected"))
        b4 = ttk.Button(a, text="Re-read failed / unscanned", command=lambda: self.do_resolve("failed"))
        b5 = ttk.Button(a, text="🗑  Reset library…", command=self.do_reset)
        for b in (b1, b2, b3, b4, b5):
            b.pack(side="left", padx=(0, 6))
            self.busy_buttons.append(b)
        self.tip(b1, "Fast: walks the “Load more” pages for each subject. Finds every class title, date, syllabus.")
        self.tip(b2, "Opens each class page (and notes page) once to record the MP4, YouTube and PDF links. Paced politely; takes a while for hundreds of classes.")
        self.tip(b5, "Clears all scanned classes and links so you can refetch from scratch. Downloaded files on disk are kept.")

        fb = ttk.Frame(t)
        fb.grid(row=1, column=0, sticky="ew", pady=(10, 4))
        ttk.Label(fb, text="Search").pack(side="left")
        self.search_var = tk.StringVar()
        self.search_var.trace_add("write", lambda *_: setattr(self, "_dirty", True))
        ttk.Entry(fb, textvariable=self.search_var, width=22).pack(side="left", padx=(4, 10))
        ttk.Label(fb, text="Account").pack(side="left")
        self.acc_filter = ttk.Combobox(fb, width=20, state="readonly", values=self._acc_filter_values())
        self.acc_filter.set("All")
        self.acc_filter.pack(side="left", padx=(4, 10))
        self.acc_filter.bind("<<ComboboxSelected>>", lambda e: setattr(self, "_dirty", True))
        ttk.Label(fb, text="Subject").pack(side="left")
        self.subj_filter = ttk.Combobox(fb, width=18, state="readonly", values=["All"])
        self.subj_filter.set("All")
        self.subj_filter.pack(side="left", padx=(4, 10))
        self.subj_filter.bind("<<ComboboxSelected>>", lambda e: setattr(self, "_dirty", True))
        self._sync_subject_filter()
        ttk.Label(fb, text="Status").pack(side="left")
        self.status_filter = ttk.Combobox(fb, width=15, state="readonly", values=STATUS_FILTERS)
        self.status_filter.set("All")
        self.status_filter.pack(side="left", padx=(4, 10))
        self.status_filter.bind("<<ComboboxSelected>>", lambda e: setattr(self, "_dirty", True))
        ttk.Button(fb, text="Select all shown", command=self.select_all).pack(side="left")
        ttk.Button(fb, text="Select none", command=lambda: self.tree.selection_set(())).pack(side="left", padx=4)
        ttk.Button(fb, text="Invert", command=self.invert_sel).pack(side="left")
        self.count_label = ttk.Label(fb, text="")
        self.count_label.pack(side="right")

        wrap = ttk.Frame(t)
        wrap.grid(row=2, column=0, sticky="nsew")
        wrap.columnconfigure(0, weight=1)
        wrap.rowconfigure(0, weight=1)
        cols = (("subject", "Subject", 150), ("date", "Date", 95), ("title", "Class", 285), ("chapter", "Chapter", 330),
                ("video", "MP4 (✓ = saved)", 150), ("notes", "PDF", 58), ("yt", "YT", 40), ("status", "Status", 130))
        self.tree = ttk.Treeview(wrap, columns=[c[0] for c in cols], show="headings", selectmode="extended")
        self._tree_tip_win = None
        self._tree_tip_iid = None
        self._tree_tip_map = {}
        for key, title, w in cols:
            self.tree.heading(key, text=title, command=lambda k=key: self.sort_by(k))
            self.tree.column(key, width=w, minwidth=36, anchor="w")
        sb = ttk.Scrollbar(wrap, orient="vertical", command=self.tree.yview)
        self.tree.configure(yscrollcommand=sb.set)
        self.tree.grid(row=0, column=0, sticky="nsew")
        sb.grid(row=0, column=1, sticky="ns")
        for tag, col in (("ok", "#1a7f37"), ("bad", "#cf222e"), ("warn", "#b35900"), ("dim", "#6e7781")):
            self.tree.tag_configure(tag, foreground=col)
        self.tree.bind("<Control-a>", lambda e: (self.select_all(), "break")[1])
        self.tree.bind("<Button-3>", self.popup)
        self.tree.bind("<Button-2>", self.popup)
        self.tree.bind("<Double-1>", lambda e: self.ctx_open_page())
        self.tree.bind("<Motion>", self._on_tree_motion, add="+")
        self.tree.bind("<Leave>", self._hide_tree_tip, add="+")
        self.tree.bind("<ButtonPress>", self._hide_tree_tip, add="+")
        self.tree.bind("<MouseWheel>", self._hide_tree_tip, add="+")
        self.menu = tk.Menu(self, tearoff=0)
        for label, fn in (("Open class page in browser", self.ctx_open_page), ("Copy YouTube link", self.ctx_copy_yt),
                          ("Copy Catbox proxy link(s)", self.ctx_copy_proxy),
                          ("Copy MP4 / proxy link", self.ctx_copy_mp4), ("Open its folder", self.ctx_open_folder),
                          (None, None), ("Re-read links of selected", lambda: self.do_resolve("selected"))):
            self.menu.add_separator() if label is None else self.menu.add_command(label=label, command=fn)

    def _build_subjects(self, subjects):
        for w in self.subj_frame.winfo_children():
            w.destroy()
        old = {k: v.get() for k, v in self.subject_vars.items()}
        self.subject_vars = {}
        for i, (sid, name) in enumerate(subjects):
            on = old.get(sid, sid in self.cfg.subject_ids)
            v = tk.BooleanVar(value=on)
            self.subject_vars[sid] = v
            ttk.Checkbutton(self.subj_frame, text=name, variable=v, command=self._cfg_changed).grid(row=i // 4, column=i % 4, sticky="w", padx=(0, 14), pady=1)
        self._subject_list = subjects
        self._sync_subject_filter()

    def _sync_subject_filter(self):
        sf = getattr(self, "subj_filter", None)
        if sf is not None:
            sf.configure(values=["All"] + [n for _, n in getattr(self, "_subject_list", [])] + [UNSORTED_SUBJECT])

    def _set_subjects(self, on):
        for v in self.subject_vars.values():
            v.set(on)
        self._cfg_changed()

    # -- Download
    def _tab_download(self):
        t = self.t_dl
        t.columnconfigure(0, weight=3)
        t.columnconfigure(1, weight=2)
        t.rowconfigure(3, weight=1)
        w = self._lf(t, "Where to save")
        w.grid(row=0, column=0, sticky="ew", padx=(0, 8))
        w.columnconfigure(0, weight=1)
        out_e = ttk.Entry(w, textvariable=self.V("out_dir"))
        out_e.grid(row=0, column=0, sticky="ew")
        self.tip(out_e, "Relative paths (e.g. Udvash Project\\Udvash) are resolved inside this program's folder so everything stays portable wherever you move the folder.")
        ttk.Button(w, text="Browse…", command=self.browse_out).grid(row=0, column=1, padx=4)
        ttk.Button(w, text="Open", command=lambda: open_path(self.eng.out_dir())).grid(row=0, column=2)

        s = self._lf(t, "What to save")
        s.grid(row=1, column=0, sticky="ew", padx=(0, 8), pady=(8, 0))
        ttk.Checkbutton(s, text="Class videos (MP4)", variable=self.V("want_mp4", bool)).grid(row=0, column=0, sticky="w", pady=2)
        ttk.Label(s, text="MP4 quality").grid(row=0, column=1, sticky="e", padx=(14, 4), pady=2)
        q = ttk.Combobox(s, width=9, state="readonly", values=QUALITIES, textvariable=self.V("quality"))
        q.grid(row=0, column=2, sticky="w", pady=2)
        self.tip(q, "720 ≈ 170 MB per 1h45 class, 480 ≈ 110 MB. If the exact size is missing, the nearest available is used.")
        yt_chk = ttk.Checkbutton(s, text="YouTube links (.url + YouTube links.txt)", variable=self.V("want_youtube", bool))
        yt_chk.grid(row=1, column=0, columnspan=3, sticky="w", pady=2)
        self.tip(s, "Tick only what you want saved. Untick Notes (PDF) to skip PDFs.\n"
                    "YouTube lectures are NEVER downloaded as video - only their link is saved (youtube.url shortcut, info.txt, and 'YouTube links.txt').")
        ttk.Checkbutton(s, text="Notes (PDF)", variable=self.V("want_notes", bool)).grid(row=2, column=0, sticky="w", pady=2)
        ttk.Checkbutton(s, text="Class info (info.txt)", variable=self.V("write_info", bool)).grid(row=3, column=0, columnspan=2, sticky="w", pady=2)

        lay = self._lf(t, "Folder layout")
        lay.grid(row=2, column=0, sticky="ew", padx=(0, 8), pady=(8, 0))
        lay.columnconfigure(1, weight=1)
        self.layout_names = {k: v[0] for k, v in LAYOUTS.items()}
        self.layout_cb = ttk.Combobox(lay, state="readonly", values=list(self.layout_names.values()), width=48)
        self.layout_cb.set(self.layout_names.get(self.cfg.layout, self.layout_names["subject_class"]))
        self.layout_cb.grid(row=0, column=0, columnspan=2, sticky="w")
        self.layout_cb.bind("<<ComboboxSelected>>", self.layout_changed)
        ttk.Label(lay, text="Folder").grid(row=1, column=0, sticky="w", pady=(6, 0))
        self.custom_dir_e = ttk.Entry(lay, textvariable=self.V("custom_dir"))
        self.custom_dir_e.grid(row=1, column=1, sticky="ew", pady=(6, 0))
        ttk.Label(lay, text="File name").grid(row=2, column=0, sticky="w")
        self.custom_file_e = ttk.Entry(lay, textvariable=self.V("custom_file"))
        self.custom_file_e.grid(row=2, column=1, sticky="ew")
        self.tip(self.custom_dir_e, "Tokens: {subject} {course} {chapter} {date} {time} {year} {month} {month_name} {title} {lecture} {lecture_no} "
                                    "{routine_id} {kind_folder} {lang} {quality}  - use / to nest folders. File name also has {asset} (video_720p, note_bangla ...).")
        ttk.Label(lay, text="Example").grid(row=3, column=0, sticky="nw", pady=(6, 0))
        self.preview = ttk.Label(lay, text="", wraplength=520, foreground="#0550ae", justify="left")
        self.preview.grid(row=3, column=1, sticky="w", pady=(6, 0))

        sc = self._lf(t, "Which classes")
        sc.grid(row=3, column=0, sticky="new", padx=(0, 8), pady=(8, 0))
        for i, (k, label) in enumerate(SCOPES.items()):
            ttk.Radiobutton(sc, text=label, value=k, variable=self.scope_var).grid(row=0, column=i, sticky="w", padx=(0, 14))

        sp = self._lf(t, "Speed & safety")
        sp.grid(row=0, column=1, rowspan=2, sticky="new")
        sp.columnconfigure(1, weight=1)
        r = 0

        def row(label, widget, tip=None):
            nonlocal r
            ttk.Label(sp, text=label).grid(row=r, column=0, sticky="w", pady=2)
            widget.grid(row=r, column=1, sticky="w", pady=2)
            if tip:
                self.tip(widget, tip)
            r += 1
        row("Parallel downloads", ttk.Spinbox(sp, from_=1, to=4, width=5, textvariable=self.V("workers", int)),
            "Files downloaded at the same time (1–4). Higher is faster but looks less like a person.")
        row("Speed limit (KB/s, 0 = none)", ttk.Spinbox(sp, from_=0, to=100000, increment=250, width=8, textvariable=self.V("speed_limit_kbps", int)),
            "Total limit across all downloads. Can be changed while running.")
        self.pace_cb = ttk.Combobox(sp, width=18, state="readonly", values=list(POLITENESS))
        self.pace_cb.bind("<<ComboboxSelected>>", self.pace_changed)
        row("Pause between page requests", self.pace_cb, "Random wait before every request to the portal (not to the video storage).")
        f = ttk.Frame(sp)
        ttk.Spinbox(f, from_=0, to=60, increment=0.2, width=5, textvariable=self.V("delay_min", float)).pack(side="left")
        ttk.Label(f, text=" to ").pack(side="left")
        ttk.Spinbox(f, from_=0, to=60, increment=0.2, width=5, textvariable=self.V("delay_max", float)).pack(side="left")
        ttk.Label(f, text=" seconds").pack(side="left")
        row("   custom", f)
        row("Retries per file", ttk.Spinbox(sp, from_=0, to=20, width=5, textvariable=self.V("retries", int)))
        ex = ttk.Combobox(sp, width=34, state="readonly", values=list(EXISTING.values()))
        ex.set(EXISTING[self.cfg.existing])
        ex.bind("<<ComboboxSelected>>", lambda e: (setattr(self.cfg, "existing", {v: k for k, v in EXISTING.items()}[ex.get()]), self._cfg_changed()))
        row("Files already on disk", ex)
        row("", ttk.Checkbutton(sp, text="Integrity check after download", variable=self.V("verify_files", bool)))
        row("Keep free (GB)", ttk.Spinbox(sp, from_=0, to=500, increment=1, width=6, textvariable=self.V("min_free_gb", float)),
            "Stops safely instead of filling the disk.")
        sch = self._lf(t, "Schedule")
        sch.grid(row=2, column=1, sticky="new", pady=(6, 0))
        f = ttk.Frame(sch)
        f.grid(sticky="w")
        ttk.Checkbutton(f, text="Only run between", variable=self.V("window_enabled", bool)).pack(side="left")
        ttk.Entry(f, width=6, textvariable=self.V("window_start")).pack(side="left", padx=4)
        ttk.Label(f, text="and").pack(side="left")
        ttk.Entry(f, width=6, textvariable=self.V("window_end")).pack(side="left", padx=4)
        ttk.Label(sch, text="(24h HH:MM; downloads wait outside the window and resume)", foreground="#57606a").grid(sticky="w")
        f = ttk.Frame(sch)
        f.grid(sticky="w", pady=(6, 0))
        ttk.Label(f, text="When finished").pack(side="left")
        af = ttk.Combobox(f, width=34, state="readonly", values=list(AFTER.values()))
        af.set(AFTER[self.cfg.after_finish])
        af.bind("<<ComboboxSelected>>", lambda e: (setattr(self.cfg, "after_finish", {v: k for k, v in AFTER.items()}[af.get()]), self._cfg_changed()))
        af.pack(side="left", padx=6)
        self.pace_cb.set(next((k for k, (a, b) in POLITENESS.items() if (a, b) == (self.cfg.delay_min, self.cfg.delay_max)), ""))

        cbx = self._lf(t, "Catbox.moe proxy links (optional)")
        cbx.grid(row=3, column=1, sticky="new", pady=(6, 0))
        cbx.columnconfigure(1, weight=1)
        ttk.Label(cbx, text="Userhash").grid(row=0, column=0, sticky="w", pady=2)
        cf0 = ttk.Frame(cbx)
        cf0.grid(row=0, column=1, sticky="ew", padx=(6, 0), pady=2)
        cf0.columnconfigure(0, weight=1)
        cb_e = ttk.Entry(cf0, textvariable=self.V("catbox_userhash"), width=24)
        cb_e.grid(row=0, column=0, sticky="ew")
        self.tip(cb_e, "Your catbox.moe userhash (required for albums; leave blank for anonymous upload). Never written into index.html.")
        ttk.Label(cf0, text="Album").grid(row=0, column=1, sticky="w", padx=(8, 4))
        cb_alb = ttk.Entry(cf0, textvariable=self.V("catbox_album"), width=18)
        cb_alb.grid(row=0, column=2, sticky="w")
        self.tip(cb_alb, "Catbox album short code(s) or URLs separated by commas (e.g. tmi1je, yykgqr).\nEach Catbox album holds up to 500 files; once an album reaches 500, remaining files automatically spill into the next listed album.")
        cf1 = ttk.Frame(cbx)
        cf1.grid(row=1, column=0, columnspan=2, sticky="w", pady=2)
        ttk.Checkbutton(cf1, text="PDFs (Notes)", variable=self.V("catbox_notes", bool)).pack(side="left")
        cb_vid = ttk.Checkbutton(cf1, text="Direct videos (MP4, ≤ 200 MB)", variable=self.V("catbox_videos", bool))
        cb_vid.pack(side="left", padx=(14, 0))
        self.tip(cb_vid, "Catbox allows up to 200 MB per file. Larger MP4s are skipped safely.")
        cf2 = ttk.Frame(cbx)
        cf2.grid(row=2, column=0, columnspan=2, sticky="ew", pady=(4, 0))
        ttk.Checkbutton(cf2, text="Auto-upload after download", variable=self.V("catbox_auto_upload", bool)).pack(side="left")
        ub = ttk.Button(cf2, text="☁  Upload downloaded", command=self.do_upload_catbox)
        ub.pack(side="right")
        self.catbox_buttons.append((ub, "☁  Upload downloaded"))
        self.tip(ub, "Uploads downloaded PDFs (and/or direct MP4s if ticked) in scope to catbox.moe and keeps permanent proxy links.\nVerifies existing links first only when the checkbox below is ticked.\nCan run alongside active downloads; click again to stop.")
        cb_ver = ttk.Checkbutton(cbx, text="Verify existing Catbox links before uploading (slower)",
                                 variable=self.V("catbox_verify_existing", bool))
        cb_ver.grid(row=3, column=0, columnspan=2, sticky="w", pady=(2, 0))
        self.tip(cb_ver, "When unticked (default), already-proxied files are trusted immediately instead of sending an HTTP check per file.\nTick only if you want to check every existing Catbox link for truncated/404 files.")
        cb_sp = ttk.Checkbutton(cbx, text="Skip downloading files already on Catbox",
                                variable=self.V("skip_proxied", bool))
        cb_sp.grid(row=4, column=0, columnspan=2, sticky="w", pady=(2, 0))
        self.tip(cb_sp, "When ticked, PDFs/videos that already have a Catbox link are skipped even if missing on disk (avoids re-downloading 9 GB).\nUntick if you want local copies re-downloaded.")

        ctl = ttk.Frame(t)
        ctl.grid(row=4, column=0, columnspan=2, sticky="ew", pady=(8, 4))
        self.start_btn = ttk.Button(ctl, text="▶  Start", style="Go.TButton", command=self.do_download)
        self.start_btn.pack(side="left")
        self.pause_btn = ttk.Button(ctl, text="⏸  Pause", command=self.toggle_pause, state="disabled")
        self.pause_btn.pack(side="left", padx=6)
        self.stop_btn = ttk.Button(ctl, text="⏹  Stop", command=self.do_stop, state="disabled")
        self.stop_btn.pack(side="left")
        ttk.Button(ctl, text="🔎  Check the plan", command=self.show_plan).pack(side="left", padx=(18, 6))
        b = ttk.Button(ctl, text="↻  Retry failed", command=self.retry_failed)
        b.pack(side="left")
        self.busy_buttons += [self.start_btn, b]
        self.overall = ttk.Label(ctl, text="")
        self.overall.pack(side="right")
        self.dl_bar = ttk.Progressbar(t, mode="determinate")
        self.dl_bar.grid(row=5, column=0, columnspan=2, sticky="ew")
        self.active = ttk.Treeview(t, columns=("file", "state", "pct", "size"), show="headings", height=3)
        for k, tt, wd in (("file", "Now downloading", 700), ("state", "State", 90), ("pct", "%", 60), ("size", "Size", 170)):
            self.active.heading(k, text=tt)
            self.active.column(k, width=wd, anchor="w")
        self.active.grid(row=6, column=0, columnspan=2, sticky="ew", pady=(6, 0))
        t.rowconfigure(6, weight=0)

    # -- Export
    def _tab_export(self):
        t = self.t_exp
        t.columnconfigure(1, weight=1)
        ttk.Label(t, text="Exports cover:").grid(row=0, column=0, sticky="w")
        f = ttk.Frame(t)
        f.grid(row=0, column=1, sticky="w")
        for i, (k, label) in enumerate(SCOPES.items()):
            ttk.Radiobutton(f, text=label, value=k, variable=self.scope_var).grid(row=0, column=i, padx=(0, 14))
        items = [
            ("Every file as a table (CSV)", "One row per MP4 / PDF / YouTube link with Account, Chapter+Syllabus, status & local path.", self.export_assets),
            ("Class list (CSV)", "One row per class with Account, Chapter+Syllabus, status, video/note/YouTube details & URLs.", self.export_classes),
            ("Everything (JSON)", "Full library incl. Account, Chapter+Syllabus, status summary & all assets, for scripts.", self.export_json),
            ("YouTube links (text)", "Grouped by subject with Course and Chapter/Syllabus (no account IDs).", self.export_youtube),
            ("Download list for aria2c", "Uses permanent proxy links when saved, else signed links valid for 20+ minutes.", self.export_aria),
            ("Browsable index.html", "Shareable page for Android & PC. Hardcodes Catbox proxy links when uploaded (no expiring Udvash links).", self.export_index),
        ]
        for i, (title, desc, fn) in enumerate(items, 2):
            ttk.Button(t, text=title, width=30, command=fn).grid(row=i, column=0, sticky="w", pady=4)
            ttk.Label(t, text=desc, foreground="#57606a").grid(row=i, column=1, sticky="w", padx=10)
        cbx_btn = ttk.Button(t, text="☁  Upload downloaded to Catbox…", width=30, command=self.do_upload_catbox)
        cbx_btn.grid(row=8, column=0, sticky="w", pady=3)
        self.catbox_buttons.append((cbx_btn, "☁  Upload downloaded to Catbox…"))
        cbx_f = ttk.Frame(t)
        cbx_f.grid(row=8, column=1, sticky="w", padx=10, pady=3)
        ttk.Label(cbx_f, text="Uploads downloaded PDFs / ticked MP4s (≤ 200 MB) in scope to catbox.moe & keeps permanent proxy links.",
                  foreground="#57606a").pack(anchor="w")
        cbx_v2 = ttk.Checkbutton(cbx_f, text="Verify existing Catbox links first (slower)",
                                 variable=self.vars["catbox_verify_existing"][0])
        cbx_v2.pack(anchor="w")
        self.tip(cbx_v2, "Synced with the Download tab setting. Unticked = skip checking already-proxied files and only upload missing ones.")
        ttk.Label(t, text="GA4 Measurement ID").grid(row=9, column=0, sticky="w", pady=3)
        gf = ttk.Frame(t)
        gf.grid(row=9, column=1, sticky="ew", pady=3)
        ge = ttk.Entry(gf, textvariable=self.V("ga_measurement_id"), width=22)
        ge.pack(side="left")
        ttk.Label(gf, text="Optional (e.g. G-XXXXXXXXXX) — tracks visits, searches & clicks only when hosted online (GitHub Pages).",
                  foreground="#57606a").pack(side="left", padx=(10, 0))
        self.tip(ge, "Paste your Google Analytics 4 Measurement ID (G-XXXXXXXXXX).\nTracks visits, geography, devices, searches, and Watch/PDF clicks only when hosted over http/https (never from local file://).")

        gh = self._lf(t, "GitHub Repo Auto-Update (optional — pushes index.html directly via GitHub API)")
        gh.grid(row=10, column=0, columnspan=2, sticky="ew", pady=(8, 4))
        gh.columnconfigure(1, weight=1)
        ttk.Label(gh, text="Repository").grid(row=0, column=0, sticky="w", pady=2)
        gh_r0 = ttk.Frame(gh)
        gh_r0.grid(row=0, column=1, sticky="ew", padx=(6, 0), pady=2)
        gh_r0.columnconfigure(0, weight=1)
        gh_re = ttk.Entry(gh_r0, textvariable=self.V("github_repo"), width=34)
        gh_re.grid(row=0, column=0, sticky="ew")
        self.tip(gh_re, "GitHub repository as owner/repo or https://github.com/owner/repo")
        ttk.Label(gh_r0, text="Branch").grid(row=0, column=1, sticky="w", padx=(10, 4))
        ttk.Entry(gh_r0, textvariable=self.V("github_branch"), width=12).grid(row=0, column=2, sticky="w")
        ttk.Label(gh_r0, text="File path").grid(row=0, column=3, sticky="w", padx=(10, 4))
        ttk.Entry(gh_r0, textvariable=self.V("github_path"), width=18).grid(row=0, column=4, sticky="w")

        ttk.Label(gh, text="GitHub Token").grid(row=1, column=0, sticky="w", pady=2)
        gh_r1 = ttk.Frame(gh)
        gh_r1.grid(row=1, column=1, sticky="ew", padx=(6, 0), pady=2)
        gh_r1.columnconfigure(0, weight=1)
        self.gh_tok_entry = ttk.Entry(gh_r1, textvariable=self.V("github_token"), show="•", width=40)
        self.gh_tok_entry.grid(row=0, column=0, sticky="ew")
        self.tip(self.gh_tok_entry, "Fine-grained GitHub Personal Access Token with Contents: Read & Write on this repo (saved in udvash_data/secrets.json only if 'Remember passwords' is ticked).")
        self.show_gh_tok = tk.BooleanVar(value=False)
        ttk.Checkbutton(gh_r1, text="Show", variable=self.show_gh_tok,
                        command=lambda: self.gh_tok_entry.configure(show="" if self.show_gh_tok.get() else "•")).grid(row=0, column=1, padx=(6, 0))

        gh_r2 = ttk.Frame(gh)
        gh_r2.grid(row=2, column=0, columnspan=2, sticky="ew", pady=(4, 0))
        ttk.Checkbutton(gh_r2, text="Auto-push index.html during ⚡ Sync & Export",
                        variable=self.vars["github_auto_push"][0]).pack(side="left")
        gh_btn = ttk.Button(gh_r2, text="⬆  Export & Push to GitHub", style="Go.TButton", command=self.do_push_github)
        gh_btn.pack(side="right")
        self.busy_buttons.append(gh_btn)

        ttk.Separator(t).grid(row=11, column=0, columnspan=2, sticky="ew", pady=8)
        f_dirs = ttk.Frame(t)
        f_dirs.grid(row=12, column=0, columnspan=2, sticky="w")
        ttk.Button(f_dirs, text="Open output folder", width=30, command=lambda: open_path(self.eng.out_dir())).pack(side="left")
        ttk.Button(f_dirs, text="Open program data folder", width=30, command=lambda: open_path(self.eng.data_dir)).pack(side="left", padx=(8, 0))

    # -- Log
    def _tab_log(self):
        t = self.t_log
        t.columnconfigure(0, weight=1)
        t.rowconfigure(0, weight=1)
        self.log_text = tk.Text(t, wrap="word", state="disabled", font=("Courier New" if sys.platform.startswith("win") else "TkFixedFont", 9))
        sb = ttk.Scrollbar(t, command=self.log_text.yview)
        self.log_text.configure(yscrollcommand=sb.set)
        self.log_text.grid(row=0, column=0, sticky="nsew")
        sb.grid(row=0, column=1, sticky="ns")
        self.log_text.tag_configure("WARNING", foreground="#9a6700")
        self.log_text.tag_configure("ERROR", foreground="#cf222e")
        self.log_text.tag_configure("INFO", foreground="#1f2328")
        f = ttk.Frame(t)
        f.grid(row=1, column=0, sticky="w", pady=(6, 0))
        ttk.Button(f, text="Clear", command=lambda: (self.log_text.configure(state="normal"), self.log_text.delete("1.0", "end"), self.log_text.configure(state="disabled"))).pack(side="left")
        ttk.Button(f, text="Save…", command=self.save_log).pack(side="left", padx=6)
        ttk.Button(f, text="Open log file", command=lambda: open_path(self.eng.data_dir / "udvash_grabber.log")).pack(side="left")

    # -- Advanced
    def _tab_advanced(self):
        t = self.t_adv
        t.columnconfigure(0, weight=1)
        ep = self._lf(t, "Site addresses & field names (change only if the website changes)")
        ep.grid(sticky="ew")
        ep.columnconfigure(1, weight=1)
        for i, (lab, name) in enumerate([("Login page", "login_path"), ("Past classes page", "past_classes_path"),
                                         ("“Load more” endpoint", "list_endpoint"), ("Field: course", "p_course"),
                                         ("Field: subject", "p_subject"), ("Field: class type", "p_lecture"),
                                         ("Field: page number", "p_page"), ("Field: search", "p_search")]):
            ttk.Label(ep, text=lab).grid(row=i, column=0, sticky="w", pady=1)
            ttk.Entry(ep, textvariable=self.V(name), width=44).grid(row=i, column=1, sticky="w", pady=1)
        nw = self._lf(t, "Network")
        nw.grid(sticky="ew", pady=(8, 0))
        nw.columnconfigure(1, weight=1)
        for i, (lab, name, kind) in enumerate([("Browser identity (User-Agent)", "user_agent", str), ("Proxy (http://host:port)", "proxy", str)]):
            ttk.Label(nw, text=lab).grid(row=i, column=0, sticky="w", pady=1)
            ttk.Entry(nw, textvariable=self.V(name)).grid(row=i, column=1, sticky="ew", pady=1)
        f = ttk.Frame(nw)
        f.grid(row=2, column=0, columnspan=2, sticky="w", pady=2)
        ttk.Label(f, text="Timeouts (connect / read, s)").pack(side="left")
        ttk.Spinbox(f, from_=5, to=300, width=5, textvariable=self.V("connect_timeout", int)).pack(side="left", padx=4)
        ttk.Spinbox(f, from_=10, to=600, width=5, textvariable=self.V("read_timeout", int)).pack(side="left")
        ttk.Checkbutton(f, text="Verify HTTPS certificates", variable=self.V("verify_ssl", bool)).pack(side="left", padx=14)
        ttk.Checkbutton(f, text="Send Referer to video storage", variable=self.V("send_referer_to_storage", bool)).pack(side="left")
        tools = self._lf(t, "Tools")
        tools.grid(sticky="ew", pady=(8, 0))
        for i, (label, fn, tp) in enumerate([
            ("Reorganise saved files to the current layout…", self.do_reorganize, "Moves files you already downloaded into the folder structure chosen on the Download tab."),
            ("Find files already on disk", self.do_relink, "Marks files that already exist at their planned path as done (e.g. after copying the folder from another PC)."),
            ("Save diagnostic pages", self.do_diagnose, "Saves the raw HTML of the key pages into the data folder - handy if something stops parsing."),
            ("Forget everything scanned (reset library)…", self.do_reset, "Deletes the database of classes/links. Downloaded files are not touched.")]):
            b = ttk.Button(tools, text=label, width=48, command=fn)
            b.grid(row=i, column=0, sticky="w", pady=3)
            self.tip(b, tp)

    # ------------------------------------------------------------------ small UI actions
    def browse_out(self):
        d = filedialog.askdirectory(initialdir=str(self.eng.out_dir()), title="Choose the download folder")
        if d:
            self.vars["out_dir"][0].set(portable_out_dir(d, self.eng.base_dir))

    def layout_changed(self, _=None):
        inv = {v: k for k, v in self.layout_names.items()}
        self.cfg.layout = inv.get(self.layout_cb.get(), "subject_class")
        self._cfg_changed()

    def pace_changed(self, _=None):
        lo, hi = POLITENESS[self.pace_cb.get()]
        self.vars["delay_min"][0].set(lo)
        self.vars["delay_max"][0].set(hi)

    def update_preview(self):
        try:
            classes = self.eng.store.classes()
            sample = (next((c for c in classes if c.get("resolved_at") and c.get("chapter_no") is not None), None)
                      or next((c for c in classes if c.get("resolved_at")), classes[0] if classes else None))
            if sample is None:
                sample = dict(routine_id=1, subject="Chemistry", title="Regular Class Chemistry 1st Paper Lecture-12",
                              start_iso="2026-03-08T15:30", lecture_no=12, courses_json='["Class 11 Prime Batch [Combo]"]',
                              platform="Online", chapter="", chapter_no=None)
            chap = chapter_labels(classes or [sample]).get(sample["routine_id"], "General")
            ctx = dict(n_idx=1, n_lang=1, n_res=1)
            lines = []
            for kind, ext, res, label in (("video", "mp4", 720, "720p"), ("note", "pdf", 0, "Bangla Version")):
                a = dict(kind=kind, lang="Bn", idx=1, res=res, ext=ext, label=label)
                p = Planner(self.cfg, self.eng.base_dir).dest(sample, a, ctx, {}, chap)
                try:
                    p = p.relative_to(self.eng.out_dir())
                except ValueError:
                    pass
                lines.append(str(p))
            self.preview.configure(text="\n".join(lines))
        except Exception as ex:
            self.preview.configure(text=f"(preview unavailable: {ex})")
        is_custom = self.cfg.layout == "custom"
        for e in (self.custom_dir_e, self.custom_file_e):
            e.state(["!disabled"] if is_custom else ["disabled"])

    def save_log(self):
        p = filedialog.asksaveasfilename(defaultextension=".txt", initialfile="udvash_log.txt")
        if p:
            Path(p).write_text(self.log_text.get("1.0", "end"), encoding="utf-8")

    def _acc_filter_values(self):
        vals = ["All"]
        for u, _, label in self.cfg.all_accounts():
            if u:
                vals.append(label)
        return vals

    def set_conn(self, ok: bool, text: str = ""):
        if not text:
            logged = [lbl for u, _, lbl in self.cfg.active_accounts() if self.eng.portal.is_logged_in(u)]
            if logged:
                text = "Logged in: " + ", ".join(logged)
                ok = True
            else:
                text = "Logged in" if ok else "Not logged in"
        self.conn_label.configure(text=("●  " + text),
                                  foreground="#1a7f37" if ok else "#cf222e")

    # ------------------------------------------------------------------ library table
    def sort_by(self, col):
        rev = (not self.sort[1]) if self.sort[0] == col else False
        self.sort = (col, rev)
        self._dirty = True
        self.refresh_library()

    def refresh_library(self):
        self._last_refresh = time.time()
        self._dirty = False
        e = self.eng
        classes = e.store.classes()
        by = {}
        for a in e.store.all_assets():
            by.setdefault(a["routine_id"], []).append(a)
        chap = chapter_labels(classes)
        q = self.search_var.get().strip().lower()
        af = self.acc_filter.get() if hasattr(self, "acc_filter") else "All"
        want_acc = af.rsplit("(", 1)[-1].rstrip(")") if "(" in af and af.endswith(")") else ""
        sf, stf = self.subj_filter.get(), self.status_filter.get()
        rows = []
        for c in classes:
            st = e.class_status(c, by.get(c["routine_id"], []))
            if want_acc and (c.get("account") or self.cfg.username or DEFAULT_USERNAME).strip() != want_acc:
                continue
            if sf not in ("All", "") and c["subject"] != sf:
                continue
            s = st["status"].lower()
            if stf == "Not scanned yet" and not s.startswith(("not scanned", "scan failed")):
                continue
            if stf == "Ready" and s != "ready":
                continue
            if stf == "Complete" and not s.startswith("complete"):
                continue
            if stf == "Partial" and not s.startswith("partial"):
                continue
            if stf == "Failed" and not s.startswith(("failed", "scan failed")):
                continue
            if stf == "No content" and s != "no content":
                continue
            if q and q not in " ".join([c["title"] or "", c["subject"] or "", chap[c["routine_id"]], c.get("syllabus") or ""]).lower():
                continue
            disp_ch = chapter_with_syllabus(c, chap[c["routine_id"]])
            rows.append((c, st, chap[c["routine_id"]], disp_ch))
        key = {"subject": lambda r: (r[0]["subject"] or "", r[0].get("start_iso") or ""), "date": lambda r: r[0].get("start_iso") or "",
               "title": lambda r: r[0]["title"] or "", "chapter": lambda r: r[3], "video": lambda r: r[1]["video"],
               "notes": lambda r: r[1]["notes"], "yt": lambda r: r[1]["yt"], "status": lambda r: r[1]["status"]}[self.sort[0]]
        rows.sort(key=key, reverse=self.sort[1])
        keep = set(self.tree.selection())
        self._hide_tree_tip()
        self._tree_tip_map = {}
        self.tree.delete(*self.tree.get_children())
        for c, st, ch_lbl, disp_ch in rows:
            s = st["status"]
            tag = ("ok" if s.startswith("complete") else "bad" if s.startswith(("failed", "scan failed")) else
                   "warn" if s.startswith("partial") else "dim" if s in ("not scanned yet", "no content", "nothing selected") else "")
            iid = str(c["routine_id"])
            extra = chapter_extra_lines(c, ch_lbl)
            self._tree_tip_map[iid] = "\n".join([ch_lbl, *extra]) if extra else (c.get("syllabus") or ch_lbl)
            self.tree.insert("", "end", iid=iid, tags=(tag,) if tag else (), values=(
                c["subject"], (c.get("start_iso") or "")[:10], c["title"], disp_ch, st["video"], st["notes"], st["yt"], s))
            if iid in keep:
                self.tree.selection_add(iid)
        done = sum(1 for _, st, _, _ in rows if st["status"].startswith("complete"))
        self.count_label.configure(text=f"{len(rows)} of {len(classes)} classes shown · {done} complete")

    def _on_tree_motion(self, ev):
        iid = self.tree.identify_row(ev.y)
        text = self._tree_tip_map.get(iid) if iid else None
        if not text:
            self._hide_tree_tip()
            return
        x, y = ev.x_root + 16, ev.y_root + 16
        if self._tree_tip_win is not None and self._tree_tip_iid == iid:
            self._tree_tip_win.wm_geometry(f"+{x}+{y}")
            return
        self._hide_tree_tip()
        self._tree_tip_iid = iid
        tw = self._tree_tip_win = tk.Toplevel(self.tree)
        tw.wm_overrideredirect(True)
        tw.wm_geometry(f"+{x}+{y}")
        tk.Label(tw, text=text, justify="left", background="#fffbe6", foreground="#222",
                 relief="solid", borderwidth=1, wraplength=540, padx=8, pady=5).pack()

    def _hide_tree_tip(self, _=None):
        if self._tree_tip_win is not None:
            self._tree_tip_win.destroy()
            self._tree_tip_win = None
        self._tree_tip_iid = None

    def select_all(self):
        self.tree.selection_set(self.tree.get_children())

    def invert_sel(self):
        cur = set(self.tree.selection())
        self.tree.selection_set([i for i in self.tree.get_children() if i not in cur])

    def popup(self, ev):
        iid = self.tree.identify_row(ev.y)
        if iid and iid not in self.tree.selection():
            self.tree.selection_set(iid)
        self.menu.tk_popup(ev.x_root, ev.y_root)

    def _sel_classes(self):
        return [self.eng.store.get_class(int(i)) for i in self.tree.selection()]

    def ctx_open_page(self):
        for c in self._sel_classes()[:3]:
            self.open_url(c.get("video_href") or Scanner._href(c, self.cfg))

    def ctx_copy_yt(self):
        links = [a["signed_url"] for c in self._sel_classes() for a in self.eng.store.assets(c["routine_id"]) if a["kind"] == "youtube"]
        self.clipboard_clear()
        self.clipboard_append("\n".join(links))
        self.status.configure(text=f"Copied {len(links)} YouTube link(s).")

    def ctx_copy_proxy(self):
        links = [a["proxy_url"] for c in self._sel_classes()
                 for a in self.eng.store.assets(c["routine_id"])
                 if (a.get("proxy_url") or "").strip().startswith("http")]
        self.clipboard_clear()
        self.clipboard_append("\n".join(links))
        self.status.configure(text=f"Copied {len(links)} Catbox proxy link(s).")

    def ctx_copy_mp4(self):
        links = []
        used_proxy = False
        for c in self._sel_classes():
            v = [a for a in self.eng.store.assets(c["routine_id"])
                 if a["kind"] == "video" and ((a.get("proxy_url") or "").strip() or a.get("signed_url"))]
            if v:
                best = max(v, key=lambda a: a["res"] or 0)
                p = (best.get("proxy_url") or "").strip()
                if p.startswith("http"):
                    links.append(p)
                    used_proxy = True
                elif best.get("signed_url"):
                    links.append(best["signed_url"])
        self.clipboard_clear()
        self.clipboard_append("\n".join(links))
        self.status.configure(
            text=f"Copied {len(links)} MP4 link(s)" + (" (proxy links used where available)." if used_proxy else " - they stop working after 1-3 hours."))

    def ctx_open_folder(self):
        for c in self._sel_classes()[:1]:
            for a in self.eng.store.assets(c["routine_id"]):
                p = self.eng.asset_path(a)
                if p and p.exists():
                    return open_path(p.parent)
        messagebox.showinfo(APP_NAME, "Nothing has been saved for that class yet.")

    # ------------------------------------------------------------------ jobs
    def _set_busy(self, busy: bool):
        for b in self.busy_buttons:
            b.state(["disabled"] if busy else ["!disabled"])
        self.pause_btn.state(["!disabled"] if busy else ["disabled"])
        self.stop_btn.state(["!disabled"] if busy else ["disabled"])
        self.top_stop_btn.state(["!disabled"] if busy else ["disabled"])
        if not busy:
            self.pause_btn.configure(text="⏸  Pause")
            if not (self.catbox_job and self.catbox_job.is_alive()):
                self.pbar.configure(value=0)
                self.top_pbar.configure(value=0)

    def _set_catbox_busy(self, busy: bool):
        for b, label in self.catbox_buttons:
            b.state(["!disabled"])
            b.configure(text="⏹  Stop Catbox upload" if busy else label)
        if not busy and not (self.job and self.job.is_alive()):
            self.pbar.configure(value=0)
            self.top_pbar.configure(value=0)

    def start_job(self, name, fn, exclusive=True):
        if exclusive and self.job and self.job.is_alive():
            messagebox.showinfo(APP_NAME, f"“{self.job_name}” is still running. Wait for it, or press Stop.")
            return
        self.push_vars()
        if exclusive:
            self.eng.ctl.reset()
            self.job_name = name
            self._set_busy(True)
            self.status.configure(text=f"Starting {name} …")
            self.top_status.configure(text=f"Starting {name} …", foreground="#0550ae")
        events = self.events

        def runner():
            try:
                res = fn()
                events.put(("job_done", name, True, res, exclusive))
            except Cancelled:
                events.put(("job_done", name, False, "Stopped.", exclusive))
            except AuthError as ex:
                events.put(("auth", False, str(ex)))
                events.put(("job_done", name, False, str(ex), exclusive))
            except Exception as ex:
                log.exception("%s failed", name)
                events.put(("job_done", name, False, f"{type(ex).__name__}: {ex}", exclusive))
        th = threading.Thread(target=runner, daemon=True, name=name)
        if exclusive:
            self.job = th
        th.start()

    def _progress(self, done, total, text):
        self.events.put(("progress", done, total, text))

    def do_login(self):
        self.push_vars()
        accounts = self.cfg.active_accounts()
        if not accounts:
            return messagebox.showwarning(APP_NAME, "Enable at least one account and enter its registration number.")
        cookies = self.cookie_text.get("1.0", "end").strip()
        self.cfg.cookie_header = cookies
        try:
            self.cfg.save(self.eng.data_dir / "config.json")
        except OSError:
            pass
        if not self.cfg.use_cookie_login:
            missing = [lbl for u, pw, lbl in accounts if not pw]
            if missing:
                return messagebox.showwarning(APP_NAME, f"Enter password for: {', '.join(missing)}")

        def work():
            p = self.eng.portal
            logged = []
            merged = {}
            if self.cfg.use_cookie_login:
                u0 = accounts[0][0]
                p.import_cookies(cookies, user=u0)
                logged.append(u0)
                merged = self.eng.scanner.load_filters(u0)
            else:
                for u, pw, lbl in accounts:
                    p.set_credentials(u, pw)
                    p.login(u)
                    logged.append(lbl)
                    merged = self.eng.scanner.load_filters(u)
            self.events.put(("auth", True, "Logged in: " + ", ".join(logged)))
            if merged:
                self.events.put(("filters", merged))
            return "Logged in: " + ", ".join(logged)
        self.start_job("login", work, exclusive=False)

    def do_cookies(self):
        self.vars["use_cookie_login"][0].set(True)
        self.do_login()

    def do_logout(self):
        self.eng.portal.logout()
        self.set_conn(False)

    def try_resume_session(self):
        def work():
            logged = []
            merged = {}
            for u, _, lbl in self.cfg.active_accounts():
                if self.eng.portal.load_session(u):
                    logged.append(lbl)
                    merged = self.eng.scanner.load_filters(u)
            if logged:
                self.events.put(("auth", True, "Logged in (saved): " + ", ".join(logged)))
                if merged:
                    self.events.put(("filters", merged))
            return None
        self.start_job("resume", work, exclusive=False)

    def do_filters(self):
        def work():
            merged = {}
            for u, _, _ in self.cfg.active_accounts():
                self.eng.portal.ensure_session(u)
                merged = self.eng.scanner.load_filters(u)
            if merged:
                self.events.put(("filters", merged))
        self.start_job("reload filters", work)

    def do_scan(self):
        subs = self.eng.selected_subjects()
        if not subs:
            return messagebox.showwarning(APP_NAME, "Tick at least one subject.")
        accounts = self.cfg.active_accounts()
        if not accounts:
            return messagebox.showwarning(APP_NAME, "Enable at least one account on the Connect tab.")

        def work():
            for u, _, _ in accounts:
                self.eng.portal.ensure_session(u)
            r = self.eng.scanner.scan_lists(subs, progress=self._progress)
            return (f"Scan finished: {r['total']} classes found ({r['new']} new)."
                    + (f"\n{r['unsorted']} class(es) were only in the all-subjects list → filed under “{UNSORTED_SUBJECT}”." if r["unsorted"] else "")
                    + "\n\nNext: press “② Read the links of every class”.")
        self.start_job("scan", work)

    def _rids_for(self, which):
        if which == "selected":
            return [int(i) for i in self.tree.selection()]
        if which == "failed":
            return [c["routine_id"] for c in self.eng.store.classes() if not c.get("resolved_at") or c.get("resolve_error")]
        return self.eng.all_rids()

    def do_resolve(self, which):
        rids = self._rids_for(which)
        if not rids:
            return messagebox.showinfo(APP_NAME, "Nothing to do here – " + ("select rows first." if which == "selected" else "everything is already read."))
        force = which == "selected"
        if which == "all":
            want = set(self.cfg.languages or ["Bn"])
            unread = [r for r in rids
                      for c in (self.eng.store.get_class(r),)
                      if c and (not c.get("resolved_at")
                                or not want <= set(filter(None, (c.get("resolved_langs") or "").split(","))))]
            if not unread:
                if not messagebox.askyesno(
                    APP_NAME,
                    f"All {len(rids)} classes have already had their links read.\n"
                    "Re-read all of them anyway (refreshes expired MP4/PDF links)?"
                ):
                    return
                force = True

        def work():
            needed = {self.eng.scanner.account_for_class(c)
                      for r in rids for c in (self.eng.store.get_class(r),) if c} or {self.cfg.username.strip()}
            for u in sorted(u for u in needed if u):
                self.eng.portal.ensure_session(u)
            r = self.eng.scanner.resolve(rids, force=force, progress=self._progress)
            return f"Read {r['ok']} class page(s), {r['failed']} failed (see Log)."
        self.start_job("read links", work)

    def scope_rids(self):
        sc = self.scope_var.get()
        if sc == "selected":
            ids = [int(i) for i in self.tree.selection()]
            if not ids:
                messagebox.showinfo(APP_NAME, "Select some rows in the Library tab first (or change “Which classes”).")
                return None
            return ids
        if sc == "shown":
            return [int(i) for i in self.tree.get_children()]
        return self.eng.all_rids()

    def show_plan(self):
        rids = self.scope_rids()
        if rids is None:
            return
        self.push_vars()
        jobs, planner = self.eng.dm.plan(rids)
        s = self.eng.dm.summarize(jobs)
        unread = len(self.eng.scanner.unread_rids(rids))
        sample = next((it[1] for j in jobs for it in j["items"]), None)
        want_str = ", ".join(x for x, ok in (
            (f"MP4 ({self.cfg.quality}p)", self.cfg.want_mp4),
            ("YouTube links", self.cfg.want_youtube),
            ("Notes (PDF)", self.cfg.want_notes),
            ("info.txt", self.cfg.write_info),
        ) if ok) or "Nothing selected"
        msg = (f"Classes in scope: {len(jobs)}\nFiles to fetch: {s['files']}  (already present: {s['skipped']})\n"
               f"Estimated size: {human_size(s['bytes'])}\nFree space in output folder: {human_size(s['free'])}\n"
               f"Saving: {want_str}\n")
        if unread:
            msg += f"\nℹ {unread} class(es) haven't had their links read yet – pressing Start will read their links automatically before downloading.\n"
        if s["bytes"] * 1.02 + self.cfg.min_free_gb * 1e9 > s["free"] > 0:
            msg += "\n⚠ This may not fit on the disk – use a lower quality, untick Class videos (MP4), or another folder.\n"
        if sample:
            msg += f"\nExample target:\n{sample}"
        messagebox.showinfo(APP_NAME, msg)

    def do_download(self):
        rids = self.scope_rids()
        if not rids:
            return
        self.push_vars()
        if not any((self.cfg.want_mp4, self.cfg.want_youtube, self.cfg.want_notes, self.cfg.write_info)):
            return messagebox.showinfo(APP_NAME, "Nothing is ticked under “What to save”. Tick at least one option first.")

        def work():
            unread = self.eng.scanner.unread_rids(rids)
            needed = {self.eng.scanner.account_for_class(c)
                      for r in rids for c in (self.eng.store.get_class(r),) if c} or {self.cfg.username.strip()}
            for u in sorted(u for u in needed if u):
                self.eng.portal.ensure_session(u)
            r_res = None
            if unread:
                log.info("Reading links for %d unread class(es) before downloading …", len(unread))
                r_res = self.eng.scanner.resolve(unread, force=False, progress=self._progress)
            t = self.eng.dm.run(rids)
            parts = []
            if r_res:
                parts.append(f"Read links for {r_res['ok']} new class(es)" + (f" ({r_res['failed']} failed)" if r_res["failed"] else "") + ".")
            parts.append(f"Finished: {t['done']} saved, {t['skipped']} already present, {t['failed']} failed.")
            if t.get("catbox_queued") or t.get("catbox_uploaded") or t.get("catbox_failed"):
                cb_s = f"Catbox auto-upload: {t['catbox_uploaded']} uploaded, {t['catbox_failed']} failed"
                if t.get("catbox_skipped"):
                    cb_s += f", {t['catbox_skipped']} skipped"
                parts.append(cb_s + ".")
            return "\n".join(parts)
        self.start_job("download", work)

    def retry_failed(self):
        rids = sorted({a["routine_id"] for a in self.eng.store.all_assets() if a["status"] == "failed"})
        if not rids:
            return messagebox.showinfo(APP_NAME, "No failed files.")
        self.scope_var.set("all")

        def work():
            needed = {self.eng.scanner.account_for_class(c)
                      for r in rids for c in (self.eng.store.get_class(r),) if c} or {self.cfg.username.strip()}
            for u in sorted(u for u in needed if u):
                self.eng.portal.ensure_session(u)
            self.eng.scanner.resolve(rids, force=True)
            t = self.eng.dm.run(rids)
            return f"Retry finished: {t['done']} saved, {t['failed']} still failing."
        self.start_job("download", work)

    def do_upload_catbox(self):
        if self.catbox_job and self.catbox_job.is_alive():
            self.catbox_stop.set()
            self.eng.dm.catbox_stop_ev.set()
            for b, _ in self.catbox_buttons:
                b.configure(text="Stopping Catbox…")
                b.state(["disabled"])
            self.status.configure(text="Stopping Catbox upload …")
            return
        self.push_vars()
        if not self.cfg.catbox_notes and not self.cfg.catbox_videos:
            return messagebox.showinfo(APP_NAME, "Tick at least one file type under “Catbox.moe proxy links” (PDFs or Direct videos).")
        rids = self.scope_rids()
        if not rids:
            return

        verify_existing = bool(self.cfg.catbox_verify_existing)

        def work():
            r = self.eng.dm.upload_catbox(rids, progress=self._progress, stop_ev=self.catbox_stop,
                                          verify_existing=verify_existing)
            shorts = r.get("albums") or _catbox_album_shorts(self.cfg.catbox_album)
            alb_label = ", ".join(shorts)
            alb_note = (f"\nAlbum {alb_label}: {r['album_added']} added"
                        + (f", {r['album_failed']} skipped" if r["album_failed"] else "")
                        + (" (all configured albums reached 500-file limit)" if r.get("album_full") else "")
                        if alb_label and (r["album_added"] or r["album_failed"]) else "")
            verb = "stopped" if self.catbox_stop.is_set() else "finished"
            rep_note = f", {r['repaired']} truncated replaced" if r.get("repaired") else ""
            prox_lbl = "verified already proxied" if verify_existing else "already proxied (skipped verify)"
            return (f"Catbox upload {verb}: {r['uploaded']} uploaded, {r['already_proxied']} {prox_lbl}{rep_note}, "
                    f"{r['too_large']} over 200 MB, {r['missing']} not downloaded yet, {r['failed']} failed." + alb_note)

        events = self.events

        def run():
            ok, res = True, None
            try:
                res = work()
            except Exception as ex:
                ok, res = False, str(ex)
                log.exception("job catbox upload failed")
            events.put(("job_done", "catbox upload", ok, res, False))

        self.catbox_stop.clear()
        self.eng.dm.catbox_stop_ev.clear()
        self._set_catbox_busy(True)
        self.catbox_job = threading.Thread(target=run, daemon=True, name="job-catbox-upload")
        self.catbox_job.start()

    def toggle_pause(self):
        if self.eng.ctl.paused:
            self.eng.ctl.resume()
            self.pause_btn.configure(text="⏸  Pause")
        else:
            self.eng.ctl.pause()
            self.pause_btn.configure(text="▶  Resume")

    def do_stop(self):
        self._pending_after_finish = False
        self.eng.ctl.stop()
        self.eng.dm.catbox_stop_ev.set()
        self.status.configure(text="Stopping … (partial files are kept and resumed next time)")

    def do_reorganize(self):
        rids = self.eng.all_rids()
        self.push_vars()
        dry = self.eng.dm.reorganize(rids, dry_run=True)
        if not dry["moved"]:
            return messagebox.showinfo(APP_NAME, f"Nothing to move ({dry['unchanged']} files already in place, {dry['missing']} missing).")
        if messagebox.askyesno(APP_NAME, f"Move {dry['moved']} files into the current layout?\n({dry['unchanged']} already in place, {dry['missing']} missing)"):
            r = self.eng.dm.reorganize(rids)
            messagebox.showinfo(APP_NAME, f"Moved {r['moved']} files.")
            self._dirty = True

    def do_relink(self):
        self.push_vars()
        r = self.eng.dm.relink(self.eng.all_rids())
        messagebox.showinfo(APP_NAME, f"Recognised {r['linked']} files that were already on disk.")

    def do_diagnose(self):
        def work():
            d = diagnose(self.eng)
            open_path(d)
            return f"Saved raw pages to {d}"
        self.start_job("diagnostics", work)

    def do_reset(self):
        if self.job and self.job.is_alive():
            return messagebox.showinfo(APP_NAME, f"“{self.job_name}” is still running. Stop it first.")
        if self.catbox_job and self.catbox_job.is_alive():
            return messagebox.showinfo(APP_NAME, "“catbox upload” is still running. Stop it first.")
        if messagebox.askyesno(APP_NAME, "Delete the scanned library (classes and links)?\nDownloaded files on disk stay where they are."):
            self.eng.store.delete_all()
            self.refresh_library()
            self.update_preview()
            self.status.configure(text="Library cleared — click “① Scan class lists” to refetch from scratch.")
            log.info("Library reset by user.")

    # ------------------------------------------------------------------ exports
    def _export(self, name, ext, fn):
        rids = self.scope_rids()
        if rids is None:
            return
        scope = None if self.scope_var.get() == "all" else set(rids)
        cur_out = self.eng.out_dir()
        p = filedialog.asksaveasfilename(initialdir=str(cur_out) if cur_out.exists() else None,
                                         initialfile=name, defaultextension=ext)
        if not p:
            return
        try:
            res = fn(p, scope)
        except Exception as ex:
            return messagebox.showerror(APP_NAME, f"Export failed: {ex}")
        messagebox.showinfo(APP_NAME, f"Saved {p}" + (f"\n{res}" if isinstance(res, dict) else ""))

    def export_assets(self): self._export("udvash_files.csv", ".csv", self.eng.exporter.assets_csv)
    def export_classes(self): self._export("udvash_classes.csv", ".csv", self.eng.exporter.classes_csv)
    def export_json(self): self._export("udvash_library.json", ".json", self.eng.exporter.json_dump)
    def export_youtube(self): self._export("YouTube links.txt", ".txt", self.eng.exporter.youtube_txt)
    def export_aria(self): self._export("aria2_input.txt", ".txt", self.eng.exporter.aria2_input)

    def export_index(self):
        self.push_vars()
        rids = self.scope_rids()
        if rids is None:
            return
        p = self.eng.exporter.html_index(rids=None if self.scope_var.get() == "all" else set(rids))
        open_path(p)

    def do_push_github(self):
        self.push_vars()
        if not _parse_github_repo(self.cfg.github_repo):
            return messagebox.showwarning(APP_NAME, "Enter a GitHub repository first (e.g. username/repo).")
        if not (self.cfg.github_token or "").strip():
            return messagebox.showwarning(APP_NAME, "Enter a GitHub Personal Access Token (with Contents: Read & Write) first.")
        rids = self.scope_rids()
        if rids is None:
            return
        scope = None if self.scope_var.get() == "all" else set(rids)

        def work():
            self._progress(0, 2, "Exporting index.html …")
            p = self.eng.exporter.html_index(rids=scope)
            self._progress(1, 2, "Pushing index.html to GitHub …")
            res = self.eng.exporter.push_github(p)
            self._progress(2, 2, "Done.")
            if res.get("changed"):
                return f"Exported {p}\nPushed to {res['repo']} ({res['branch']}) @ {res.get('commit') or 'ok'}."
            return f"Exported {p}\nGitHub ({res['repo']} · {res['branch']}) is already up to date."
        self.start_job("push github", work)

    def do_sync_all(self):
        self.push_vars()
        subs = self.eng.selected_subjects()
        if not subs:
            return messagebox.showwarning(APP_NAME, "Tick at least one subject on the Library tab.")
        accounts = self.cfg.active_accounts()
        if not accounts:
            return messagebox.showwarning(APP_NAME, "Enable at least one account on the Connect tab.")
        push_gh = bool(self.cfg.github_auto_push)
        if push_gh and (not _parse_github_repo(self.cfg.github_repo) or not (self.cfg.github_token or "").strip()):
            self.nb.select(self.t_exp)
            return messagebox.showwarning(
                APP_NAME,
                "To push index.html automatically, fill in Repository and GitHub Token on the Export tab\n"
                "(or untick “Also push index.html to GitHub”).",
            )

        def work():
            def step_prog(lbl):
                return lambda d, tot, txt: self._progress(d, tot, f"{lbl} · {txt}")

            logged = []
            merged = {}
            for i, (u, _, lbl) in enumerate(accounts, 1):
                self._progress(i - 1, len(accounts), f"Step 1/5: Checking login ({lbl}) …")
                self.eng.portal.ensure_session(u)
                merged = self.eng.scanner.load_filters(u)
                logged.append(lbl)
            self.events.put(("auth", True, "Logged in: " + ", ".join(logged)))
            if merged:
                self.events.put(("filters", merged))

            self._progress(0, max(1, len(subs)), "Step 2/5: Scanning class lists …")
            r_scan = self.eng.scanner.scan_lists(subs, progress=step_prog("Step 2/5: Scanning"))
            self.events.put(("library_dirty",))

            all_rids = self.eng.all_rids()
            unread = self.eng.scanner.unread_rids(all_rids)
            r_res = None
            if unread:
                r_res = self.eng.scanner.resolve(unread, force=False, progress=step_prog(f"Step 3/5: Reading {len(unread)} new"))

            t_dl = None
            if any((self.cfg.want_mp4, self.cfg.want_youtube, self.cfg.want_notes, self.cfg.write_info)):
                self._progress(0, max(1, len(all_rids)), "Step 4/5: Downloading new files …")
                t_dl = self.eng.dm.run(all_rids)

            self._progress(0, 1, "Step 5/5: Exporting index.html …")
            idx_path = self.eng.exporter.html_index(rids=None)

            gh_res = None
            if push_gh:
                self._progress(0, 1, "Pushing index.html to GitHub …")
                gh_res = self.eng.exporter.push_github(idx_path)

            lines = [
                f"Scan: {r_scan['total']} classes ({r_scan['new']} new).",
                (f"New links read: {r_res['ok']} ok, {r_res['failed']} failed."
                 if r_res else "New links read: 0 (all classes already up to date)."),
            ]
            if t_dl is not None:
                lines.append(f"Downloads: {t_dl['done']} saved, {t_dl['skipped']} already present, {t_dl['failed']} failed.")
                if t_dl.get("catbox_queued") or t_dl.get("catbox_uploaded") or t_dl.get("catbox_failed"):
                    cb_s = f"Catbox auto-upload: {t_dl['catbox_uploaded']} uploaded, {t_dl['catbox_failed']} failed"
                    if t_dl.get("catbox_skipped"):
                        cb_s += f", {t_dl['catbox_skipped']} skipped"
                    lines.append(cb_s + ".")
            lines.append(f"Exported: {idx_path}")
            if gh_res is not None:
                if gh_res.get("changed"):
                    lines.append(f"GitHub: pushed to {gh_res['repo']} ({gh_res['branch']}) @ {gh_res.get('commit') or 'ok'}.")
                else:
                    lines.append(f"GitHub: {gh_res['repo']} ({gh_res['branch']}) already up to date.")
            return "\n".join(lines)

        self.start_job("sync & export", work)

    # ------------------------------------------------------------------ event loop
    def _handle(self, ev):
        k = ev[0]
        if k == "log":
            lvl = logging.getLevelName(ev[1])
            self.log_text.configure(state="normal")
            self.log_text.insert("end", ev[2] + "\n", lvl)
            self.log_text.see("end")
            if int(float(self.log_text.index("end"))) > 6000:
                self.log_text.delete("1.0", "1000.0")
            self.log_text.configure(state="disabled")
        elif k == "progress":
            _, d, t, text = ev
            mx = max(1, t)
            msg = f"{text}   ({d}/{t})"
            self.pbar.configure(maximum=mx, value=d)
            self.status.configure(text=msg)
            self.top_pbar.configure(maximum=mx, value=d)
            self.top_status.configure(text=msg, foreground="#0550ae")
            if not self.eng.dm.running:
                self.dl_bar.configure(maximum=mx, value=d)
                self.overall.configure(text=msg)
        elif k == "library_dirty":
            self._dirty = True
        elif k == "auth":
            self.set_conn(ev[1], ev[2] if ev[1] else "Not logged in – " + ev[2][:90])
            if ev[1]:
                self._need_login_shown = False
        elif k == "filters":
            f = ev[1]
            # Preserve merged subject list across all accounts (don't let a smaller 2nd-year list drop Bangla/English/ICT)
            subs = sorted(
                [(v, t) for v, t in self.eng.subject_names.items() if v not in ("", "0", "-1") and t.lower() != "combined"],
                key=lambda kv: (kv[0] not in DEFAULT_SUBJECTS, int(kv[0]) if kv[0].isdigit() else 999999, kv[1]),
            )
            if subs:
                self._build_subjects(subs)
            if f.get("course"):
                self.course_cb.configure(values=[(f"{t} [{v or 0}]" if v not in ("", "0") else "All courses [0]") for v, t in f["course"]])
            if f.get("lecture"):
                self.lecture_cb.configure(values=[(f"{t} [{v or 0}]") for v, t in f["lecture"]])
            if hasattr(self, "acc_filter"):
                self.acc_filter.configure(values=self._acc_filter_values())
            self._cfg_changed()
        elif k == "need_login":
            self.set_conn(False, "Logged out – log in again to continue")
            self.nb.select(self.t_conn)
            if not self._need_login_shown:
                self._need_login_shown = True
                messagebox.showwarning(APP_NAME, ev[1] + "\n\nThe job is paused – log in on the Connect tab and it will carry on.")
        elif k == "job_done":
            _, name, ok, res, excl = ev
            if excl:
                self._set_busy(False)
                self.job_name = ""
            elif name == "catbox upload":
                self._set_catbox_busy(False)
            self.refresh_library()
            first_line = (res if isinstance(res, str) else "Done.").splitlines()[0] if res else "Ready."
            self.status.configure(text=first_line)
            self.top_status.configure(text=first_line, foreground="#1a7f37" if ok else "#cf222e")
            self.top_pbar.configure(value=0)
            if not self.eng.dm.running:
                self.dl_bar.configure(value=0)
                self.overall.configure(text=first_line if excl else "")
            if name == "login" and ok:
                self.set_conn(True)
            elif name == "login" and not ok:
                messagebox.showerror(APP_NAME, str(res))
            elif (excl or name == "catbox upload") and res and name not in ("reload filters",):
                (messagebox.showinfo if ok else messagebox.showwarning)(APP_NAME, str(res))
            if excl and name in ("download", "sync & export"):
                if ok:
                    if self.catbox_job and self.catbox_job.is_alive():
                        self._pending_after_finish = True
                    else:
                        self.after_finish()
                else:
                    self._pending_after_finish = False
            elif not excl and name == "catbox upload" and self._pending_after_finish:
                self._pending_after_finish = False
                if ok and not (self.job and self.job.is_alive()):
                    self.after_finish()

    def after_finish(self):
        act = self.cfg.after_finish
        if act == "quit":
            self.after(500, self.on_close)
        elif act == "shutdown":
            cmds = {"win": (["shutdown", "/s", "/t", "90"], ["shutdown", "/a"]),
                    "linux": (["shutdown", "-h", "+2"], ["shutdown", "-c"])}
            key = "win" if sys.platform.startswith("win") else "linux" if sys.platform.startswith("linux") else None
            if not key:
                return log.warning("Automatic shutdown is not supported on this system.")
            subprocess.Popen(cmds[key][0])
            if messagebox.showwarning(APP_NAME, "The computer will shut down shortly.\nClick OK to CANCEL the shutdown.") is not None:
                subprocess.Popen(cmds[key][1])

    def _tick_downloads(self):
        dm = self.eng.dm
        if not dm.running:
            if self.active.get_children():
                self.active.delete(*self.active.get_children())
            return
        s = dm.snapshot()
        t = s["totals"]
        finished = t["done"] + t["skipped"] + t["failed"]
        if t["bytes_total"] > 0:
            bar_max = t["bytes_total"]
            bar_val = min(t["bytes_done"], t["bytes_total"])
            pct = 100.0 * bar_val / bar_max
            size_part = f" · {human_size(t['bytes_done'])} of ≈{human_size(t['bytes_total'])}"
        else:
            bar_max = max(1, t["files"])
            bar_val = min(finished, bar_max)
            pct = 100.0 * bar_val / bar_max
            size_part = ""
        self.dl_bar.configure(maximum=bar_max, value=bar_val)
        cb_part = ""
        if t.get("catbox_queued") or t.get("catbox_uploaded") or t.get("catbox_failed"):
            cb_part = f" · ☁ {t['catbox_uploaded']}/{t.get('catbox_queued') or t['catbox_uploaded']}"
            if t.get("catbox_failed"):
                cb_part += f" ({t['catbox_failed']} err)"
        txt = (f"{pct:.0f}% · {finished}/{t['files']} files{size_part} · "
               f"{human_size(s['speed'])}/s · ETA {human_time(s['eta'])}"
               + cb_part
               + (f" · {t['failed']} failed" if t["failed"] else ""))
        self.overall.configure(text=txt)
        top_msg = s["note"] if s["note"] else f"Downloading: {txt}"
        self.top_status.configure(text=top_msg, foreground="#0550ae")
        if not (self.catbox_job and self.catbox_job.is_alive()):
            self.top_pbar.configure(maximum=bar_max, value=bar_val)
            self.pbar.configure(maximum=bar_max, value=bar_val)
            if s["note"]:
                self.status.configure(text=s["note"])
        ids = {str(a["id"]) for a in s["active"]}
        for iid in self.active.get_children():
            if iid not in ids:
                self.active.delete(iid)
        for a in s["active"]:
            pct = f"{100 * a['done'] / a['total']:.0f}%" if a["total"] else "…"
            vals = (a["name"], a["state"], pct, f"{human_size(a['done'])} / {human_size(a['total'])}" if a["total"] else human_size(a["done"]))
            iid = str(a["id"])
            if self.active.exists(iid):
                self.active.item(iid, values=vals)
            else:
                self.active.insert("", "end", iid=iid, values=vals)

    def _poll(self):
        try:
            for _ in range(400):
                self._handle(self.events.get_nowait())
        except queue.Empty:
            pass
        except Exception:
            log.exception("GUI event error")
        try:
            self._tick_downloads()
            if self._dirty and time.time() - self._last_refresh > 1.5:
                self.refresh_library()
        except Exception:
            log.exception("GUI refresh error")
        self.after(250, self._poll)

    def on_close(self):
        job_alive = bool(self.job and self.job.is_alive())
        cat_alive = bool(self.catbox_job and self.catbox_job.is_alive())
        if job_alive or cat_alive:
            if not messagebox.askyesno(APP_NAME, "A job is still running. Stop it and quit?\n(Partial files are kept and any half-uploaded Catbox files are safely discarded.)"):
                return
            if job_alive:
                self.eng.ctl.stop()
                self.eng.dm.catbox_stop_ev.set()
            if cat_alive:
                self.catbox_stop.set()
            if job_alive:
                self.job.join(6)
            if cat_alive:
                self.catbox_job.join(6)
        try:
            self.push_vars()
            self.cfg.cookie_header = self.cookie_text.get("1.0", "end").strip()
            self.eng.close()
        finally:
            self.destroy()


def run_gui():
    if tk is None:
        print("Tkinter is not available on this Python. Use the command line:  python udvash_grabber.py cli --help")
        return 2
    if sys.platform.startswith("win"):
        try:
            import ctypes
            ctypes.windll.shcore.SetProcessDpiAwareness(1)
        except Exception:
            pass
    App().mainloop()
    return 0


# =========================================================================== COMMAND LINE
def _print_status(eng: "Engine"):
    classes = eng.store.classes()
    by = {}
    for a in eng.store.all_assets():
        by.setdefault(a["routine_id"], []).append(a)
    rows = {}
    for c in classes:
        r = rows.setdefault(c["subject"] or "?", dict(n=0, read=0, mp4=0, yt=0, pdf=0, done=0, proxy=0, failed=0, size=0.0))
        al = by.get(c["routine_id"], [])
        r["n"] += 1
        r["read"] += 1 if c.get("resolved_at") else 0
        r["mp4"] += 1 if any(a["kind"] == "video" for a in al) else 0
        r["yt"] += 1 if any(a["kind"] == "youtube" for a in al) else 0
        r["pdf"] += 1 if any(a["kind"] == "note" for a in al) else 0
        sel = select_assets(eng.cfg, al)
        r["done"] += sum(1 for a in sel if a["status"] == "done")
        r["proxy"] += sum(1 for a in al if (a.get("proxy_url") or "").strip().startswith("http"))
        r["failed"] += sum(1 for a in sel if a["status"] == "failed")
        r["size"] += sum((a.get("size_hint") or 0) for a in pick_quality([a for a in al if a["kind"] == "video"], eng.cfg.quality))
    print(f"{'Subject':<25}{'classes':>8}{'read':>6}{'MP4':>6}{'YT':>6}{'PDF':>6}{'saved':>7}{'proxy':>7}{'failed':>7}{'≈MB':>9}")
    for k in sorted(rows):
        r = rows[k]
        print(f"{k:<25}{r['n']:>8}{r['read']:>6}{r['mp4']:>6}{r['yt']:>6}{r['pdf']:>6}{r['done']:>7}{r['proxy']:>7}{r['failed']:>7}{r['size']:>9.0f}")
    print(f"{'TOTAL':<25}{len(classes):>8}")


def cli_main(argv):
    ap = argparse.ArgumentParser(prog="udvash_grabber.py cli", description="Udvash class grabber - command line mode")
    ap.add_argument("command", choices=["login", "scan", "fetch", "download", "sync", "catbox", "export", "status", "diagnose"],
                    help="login | scan | fetch | download | sync (full update + export) | catbox (upload downloaded to catbox.moe) | export | status | diagnose")
    ap.add_argument("--user", help="registration number (default: saved setting / $UDVASH_USER)")
    ap.add_argument("--cookies", help="Cookie header text, or @file with it (instead of a password)")
    ap.add_argument("--subjects", help="comma-separated subject ids, e.g. 71,72 (default: the saved selection)")
    ap.add_argument("--lang", help="Bn, En or Bn,En")
    ap.add_argument("--mode", choices=list(VIDEO_MODES), help="both = MP4 + YouTube link | mp4 = MP4 only | youtube = link only")
    ap.add_argument("--quality", choices=QUALITIES)
    ap.add_argument("--notes", choices=["yes", "no"], help="download the note PDFs")
    ap.add_argument("--out", help="output folder")
    ap.add_argument("--layout", choices=list(LAYOUTS))
    ap.add_argument("--workers", type=int)
    ap.add_argument("--speed", type=int, help="speed limit KB/s")
    ap.add_argument("--delay", help="pause between portal requests, 'min,max' seconds, e.g. 1,3")
    ap.add_argument("--existing", choices=["skip", "verify", "overwrite"])
    ap.add_argument("--userhash", help="catbox.moe userhash (empty string for anonymous)")
    ap.add_argument("--album", help="catbox.moe album short code or URL (empty string to skip)")
    ap.add_argument("--catbox-notes", choices=["yes", "no"], help="upload PDF notes to catbox.moe")
    ap.add_argument("--catbox-videos", choices=["yes", "no"], help="upload direct MP4 videos (≤ 200 MB) to catbox.moe")
    ap.add_argument("--catbox-auto", action="store_true", help="during 'download', auto-upload matching files to catbox.moe")
    ap.add_argument("--verify-existing", dest="verify_existing", action="store_true", default=None,
                    help="for 'catbox': HTTP-verify already-proxied links first")
    ap.add_argument("--no-verify-existing", dest="verify_existing", action="store_false",
                    help="for 'catbox': skip HTTP-verifying already-proxied links")
    ap.add_argument("--skip-proxied", dest="skip_proxied", action="store_true", default=None,
                    help="skip downloading files that already have a Catbox proxy URL")
    ap.add_argument("--no-skip-proxied", dest="skip_proxied", action="store_false",
                    help="re-download files missing on disk even if they have a Catbox proxy URL")
    ap.add_argument("--cloud-only", action="store_true",
                    help="headless/cloud mode: skip YouTube files/sidecars/already-proxied PDFs, upload new PDFs to Catbox, and clean up temp files")
    ap.add_argument("--out-index", help="for 'sync'/'export': custom output path for index.html")
    ap.add_argument("--push-github", action="store_true", help="for 'sync'/'export': push index.html to configured GitHub repo")
    ap.add_argument("--what", choices=["assets", "classes", "json", "youtube", "aria2", "index"], default="youtube",
                    help="for 'export'")
    ap.add_argument("--file", help="for 'export': output file")
    ap.add_argument("--force", action="store_true", help="for 'fetch' / 'catbox': re-read links or re-upload already proxied files")
    a = ap.parse_args(argv)

    cfg = Config.load()
    if a.user: cfg.username = a.user
    if a.subjects: cfg.subject_ids = [s.strip() for s in a.subjects.split(",") if s.strip()]
    if a.lang: cfg.languages = [x.strip().capitalize() for x in a.lang.split(",") if x.strip()]
    if a.mode:
        cfg.video_mode = a.mode
        cfg.want_mp4 = a.mode in ("both", "mp4")
        cfg.want_youtube = a.mode in ("both", "youtube")
    if a.quality: cfg.quality = a.quality
    if a.notes: cfg.want_notes = a.notes == "yes"
    if a.out: cfg.out_dir = a.out
    if a.layout: cfg.layout = a.layout
    if a.workers: cfg.workers = max(1, min(4, a.workers))
    if a.speed is not None: cfg.speed_limit_kbps = a.speed
    if a.existing: cfg.existing = a.existing
    if a.userhash is not None: cfg.catbox_userhash = a.userhash
    if a.album is not None: cfg.catbox_album = a.album
    if a.catbox_notes: cfg.catbox_notes = a.catbox_notes == "yes"
    if a.catbox_videos: cfg.catbox_videos = a.catbox_videos == "yes"
    if a.catbox_auto: cfg.catbox_auto_upload = True
    if a.skip_proxied is not None: cfg.skip_proxied = a.skip_proxied
    if a.cloud_only:
        cfg.cloud_only = True
        cfg.skip_proxied = True
        cfg.want_mp4 = False
        cfg.want_youtube = True
        cfg.want_notes = True
        cfg.write_info = False
        cfg.catbox_notes = True
        cfg.catbox_auto_upload = True
        cfg.catbox_verify_existing = False
        cfg.github_auto_push = False
    if a.delay:
        lo, hi = (float(x) for x in a.delay.split(","))
        cfg.delay_min, cfg.delay_max = lo, hi
    setup_logging(None, DATA_DIR, console=True)
    eng = Engine(cfg, save_config_on_close=False)
    eng.portal.interactive = False
    if a.cookies:
        txt = Path(a.cookies[1:]).read_text(encoding="utf-8") if a.cookies.startswith("@") else a.cookies
        cfg.use_cookie_login, cfg.cookie_header = True, txt
    elif not cfg.password_for(cfg.username) and a.command not in ("status", "export", "catbox"):
        if not cfg.username:
            cfg.username = input("Registration number: ").strip()
        if not os.environ.get("UDVASH_PASS") and not (DATA_DIR / "session.json").exists() and not (DATA_DIR / f"session_{cfg.username}.json").exists():
            pw = getpass.getpass("Password (hidden): ")
            cfg.password = pw
            eng.portal.set_credentials(cfg.username, pw)

    def progress(d, t, text):
        print(f"\r[{d}/{t}] {text[:90]:<90}", end="", flush=True)

    try:
        if a.command in ("scan", "fetch", "download", "sync", "login", "diagnose"):
            accts = cfg.active_accounts()
            if not accts and not cfg.use_cookie_login:
                raise AuthError("No accounts configured. Set UDVASH_USER / UDVASH_PASS env vars or udvash_data/secrets.json.")
            for u, pw, _ in accts:
                if pw:
                    eng.portal.set_credentials(u, pw)
                eng.portal.ensure_session(u)
                eng.scanner.load_filters(u)
        if a.command == "login":
            print("Logged in.")
        elif a.command == "scan":
            r = eng.scanner.scan_lists(eng.selected_subjects(), progress=progress)
            print(f"\n{r['total']} classes ({r['new']} new). Per subject: {r['per_subject']}")
        elif a.command == "fetch":
            r = eng.scanner.resolve(eng.all_rids(), force=a.force, progress=progress)
            print(f"\nchecked {r['checked']}, ok {r['ok']}, failed {r['failed']}")
        elif a.command == "download":
            subj = set(cfg.subject_ids) if a.subjects else None
            names = {n for s, n in eng.selected_subjects()} | {UNSORTED_SUBJECT} if subj else None
            rids = [c["routine_id"] for c in eng.store.classes() if names is None or c["subject"] in names]
            unread = eng.scanner.unread_rids(rids)
            if unread:
                r_res = eng.scanner.resolve(unread, force=False, progress=progress)
                print(f"\nResolved {r_res['ok']} unread class(es) ({r_res['failed']} failed).")
            stop = threading.Event()

            def reporter():
                while not stop.wait(3):
                    s = eng.dm.snapshot()
                    t = s["totals"]
                    print(f"\r{t['done'] + t['skipped'] + t['failed']}/{t['files']} files · {human_size(t['bytes_done'])} · "
                          f"{human_size(s['speed'])}/s · ETA {human_time(s['eta'])}   ", end="", flush=True)
            threading.Thread(target=reporter, daemon=True).start()
            try:
                t = eng.dm.run(rids)
            finally:
                stop.set()
            print(f"\nDone: {t['done']} saved, {t['skipped']} already present, {t['failed']} failed.")
            if t.get("catbox_queued") or t.get("catbox_uploaded") or t.get("catbox_failed"):
                print(f"Catbox auto-upload: {t['catbox_uploaded']} uploaded, {t['catbox_failed']} failed, {t.get('catbox_skipped', 0)} skipped.")
        elif a.command == "sync":
            r_scan = eng.scanner.scan_lists(eng.selected_subjects(), progress=progress)
            all_rids = eng.all_rids()
            unread = eng.scanner.unread_rids(all_rids)
            r_res = eng.scanner.resolve(unread, force=False, progress=progress) if unread else None
            t_dl = eng.dm.run(all_rids)
            idx_path = eng.exporter.html_index(path=a.out_index, rids=None)
            print(f"\nScan: {r_scan['total']} ({r_scan['new']} new) | Read new: {(r_res['ok'] if r_res else 0)} | "
                  f"Downloads: {t_dl['done']} saved, {t_dl['skipped']} present, {t_dl['failed']} failed | "
                  f"Catbox: {t_dl.get('catbox_uploaded', 0)} uploaded, {t_dl.get('catbox_failed', 0)} failed | Index: {idx_path}")
            if a.push_github or cfg.github_auto_push:
                gh = eng.exporter.push_github(idx_path)
                print("GitHub:", f"pushed {gh.get('commit') or 'ok'}" if gh.get("changed") else "already up to date")
        elif a.command == "catbox":
            subj = set(cfg.subject_ids) if a.subjects else None
            names = {n for _, n in eng.selected_subjects()} | {UNSORTED_SUBJECT} if subj else None
            rids = [c["routine_id"] for c in eng.store.classes() if names is None or c["subject"] in names]
            verify_ex = cfg.catbox_verify_existing if a.verify_existing is None else a.verify_existing
            res = eng.dm.upload_catbox(rids, force=a.force, progress=progress, verify_existing=verify_ex)
            rep = f", {res['repaired']} truncated replaced" if res.get("repaired") else ""
            prox_lbl = "verified already proxied" if verify_ex else "already proxied (skipped verify)"
            print(f"\nCatbox: {res['uploaded']} uploaded, {res['already_proxied']} {prox_lbl}{rep}, "
                  f"{res['album_added']} added to album, {res['too_large']} over 200 MB, "
                  f"{res['missing']} not downloaded, {res['failed']} failed.")
        elif a.command == "export":
            ex = eng.exporter
            fn = {"assets": (ex.assets_csv, "udvash_files.csv"), "classes": (ex.classes_csv, "udvash_classes.csv"),
                  "json": (ex.json_dump, "udvash_library.json"), "youtube": (ex.youtube_txt, "YouTube links.txt"),
                  "aria2": (ex.aria2_input, "aria2_input.txt")}
            if a.what == "index":
                idx_path = ex.html_index(path=a.out_index)
                print("Wrote", idx_path)
                if a.push_github:
                    gh = ex.push_github(idx_path)
                    print("GitHub:", f"pushed {gh.get('commit') or 'ok'}" if gh.get("changed") else "already up to date")
            else:
                f, default = fn[a.what]
                p = a.file or default
                res = f(p)
                print("Wrote", p, res or "")
        elif a.command == "status":
            _print_status(eng)
        elif a.command == "diagnose":
            print("Saved raw pages in", diagnose(eng))
    except KeyboardInterrupt:
        eng.ctl.stop()
        print("\nInterrupted - partial files are kept and will resume next time.")
        return 130
    except AuthError as ex:
        print("\nLogin problem:", ex)
        return 3
    except Cancelled:
        print("\nStopped.")
        return 130
    except PortalError as ex:
        print("\nError:", ex)
        return 1
    finally:
        eng.close()
    return 0


def main():
    if len(sys.argv) > 1 and sys.argv[1] in ("cli", "--cli"):
        sys.exit(cli_main(sys.argv[2:]))
    sys.exit(run_gui())


if __name__ == "__main__":
    main()
