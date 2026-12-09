#!/usr/bin/env python3
"""Sanitize and fingerprint library.sqlite for public GitHub storage and Actions sync."""
from __future__ import annotations

import hashlib
import os
import sqlite3
import sys
from pathlib import Path


def sanitize_db(src_sqlite: Path, dst_sqlite: Path) -> None:
    """Create a clean, unencrypted copy of library.sqlite stripped of personal IDs and expired URLs."""
    if not src_sqlite.exists():
        raise SystemExit(f"Source SQLite file not found: {src_sqlite}")

    dst_sqlite.parent.mkdir(parents=True, exist_ok=True)
    tmp = dst_sqlite.with_suffix(dst_sqlite.suffix + ".tmp")
    if tmp.exists():
        tmp.unlink()

    # Use SQLite online backup API so WAL-mode sources snapshot safely
    src_conn = sqlite3.connect(str(src_sqlite), timeout=30)
    dst_conn = sqlite3.connect(str(tmp))
    try:
        src_conn.backup(dst_conn)
        dst_conn.commit()
    finally:
        src_conn.close()

    try:
        # Strip personal account IDs, studentProgramIds, and portal links containing studentProgramId
        dst_conn.execute(
            "UPDATE classes SET account = '', program_id = '', video_href = '', notes_href = ''"
        )
        # Strip expired presigned R2 URLs while preserving YouTube URLs and Catbox proxy_url links
        dst_conn.execute(
            "UPDATE assets SET signed_url = '', expires_at = '' WHERE kind != 'youtube'"
        )
        dst_conn.commit()
        # Switch out of WAL mode and VACUUM so scrubbed values are purged from free pages
        dst_conn.execute("PRAGMA journal_mode=DELETE;")
        dst_conn.execute("VACUUM;")
        res = dst_conn.execute("PRAGMA integrity_check;").fetchone()[0]
        if res != "ok":
            raise SystemExit(f"Sanitized SQLite integrity check failed: {res}")
    finally:
        dst_conn.close()

    for suffix in ("-wal", "-shm"):
        p = tmp.with_name(tmp.name + suffix)
        if p.exists():
            p.unlink()

    os.replace(tmp, dst_sqlite)


def fingerprint_db(src_sqlite: Path) -> str:
    """Stable content hash of non-personal class & asset data (matches across pre/post sanitize)."""
    if not src_sqlite.exists():
        return ""
    conn = sqlite3.connect(f"file:{src_sqlite}?mode=ro", uri=True)
    try:
        h = hashlib.sha256()
        for row in conn.execute(
            "SELECT routine_id, course_id, subject_id, subject, title, syllabus, chapter, "
            "date_text, resolved_at, resolve_error, resolved_langs "
            "FROM classes ORDER BY routine_id"
        ):
            h.update((repr(row) + "\n").encode("utf-8"))
        for row in conn.execute(
            "SELECT routine_id, key, kind, lang, idx, label, res, status, "
            "CASE WHEN kind = 'youtube' THEN signed_url ELSE '' END, proxy_url, proxy_album "
            "FROM assets ORDER BY routine_id, kind, lang, idx, key"
        ):
            h.update((repr(row) + "\n").encode("utf-8"))
        return h.hexdigest()
    finally:
        conn.close()


def main(argv: list[str]) -> int:
    if len(argv) < 2:
        print("Usage: sanitize_db.py [sanitize <src.sqlite> <dst.sqlite> | fingerprint <src.sqlite>]")
        return 2
    cmd = argv[0]
    if cmd == "sanitize" and len(argv) == 3:
        sanitize_db(Path(argv[1]), Path(argv[2]))
        return 0
    if cmd == "fingerprint" and len(argv) == 2:
        print(fingerprint_db(Path(argv[1])))
        return 0
    print("Invalid arguments.")
    return 2


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
