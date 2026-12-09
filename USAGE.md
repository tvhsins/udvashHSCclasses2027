# Udvash Class Grabber — Usage Guide

A lightweight desktop (GUI) and command-line (CLI) tool for indexing and archiving past classes (MP4 lectures, YouTube links, and note PDFs) from your own Udvash-Unmesh student account.

> [!NOTE]
> **Included library & privacy:** The bundled `library.sqlite` is pre-sanitized (zero personal account IDs, passwords, or tokens). Any credentials you enter locally are stored only in `udvash_data/secrets.json` (gitignored) and are never written to `config.json`.

---

## 1. Quick Start

1. **Download the repository:**
   ```bash
   git clone https://github.com/tvhsins/udvashHSCclasses2027.git
   cd udvashHSCclasses2027
   ```
   *(Or click **Code → Download ZIP** and extract it anywhere.)*

2. **Install dependencies** *(Python 3.10+ required)*:
   ```bash
   pip install requests beautifulsoup4
   ```

3. **Launch the app:**
   - **GUI:** Double-click `udvash_grabber.pyw` or run `python udvash_grabber.pyw`
   - **CLI:** `python udvash_grabber.pyw cli <command> [options]`

   On first launch, `udvash_data/library.sqlite` is automatically seeded from the bundled `library.sqlite`, so all indexed classes, YouTube links, and hosted PDF links are immediately browsable without logging in. To scan new classes or download MP4 videos, sign in with your own Udvash account.

---

## 2. Downloading MP4 Videos (GUI)

> [!IMPORTANT]
> **Disk space:** `720p` recordings average ~170 MB per class (`480p` ≈ 110 MB). Point **Where to save** to a drive with sufficient free space and keep **Keep free (GB)** above `0` to stop safely before filling your disk.

1. **Account tab:**
   - Enter your Udvash registration number and password (supports 1st & 2nd Year accounts), keep **Remember passwords** checked if you want them saved locally in `udvash_data/secrets.json`, and click **Log in (enabled accounts)**.
   - *Single-session limit:* Udvash allows only one active login per account at a time — avoid browsing the portal in a web browser or phone while the tool is actively running.
2. **Library tab:**
   - Browse the pre-loaded library, or click **① Scan class lists** → **② Read the links of every class** to fetch newly posted classes.
   - Filter by **Search**, **Account**, **Subject**, or **Status**, and select specific rows if you only want to download a subset.
3. **Download tab:**
   - **Where to save:** Click **Browse…** to pick an output folder (default: `Udvash Project/Udvash` next to the script).
   - **What to save:**
     - Check **Class videos (MP4)** and pick **MP4 quality** (`720`, `480`, `360`, `1080`, `highest`, `lowest`, or `all`).
     - Toggle **Notes (PDF)**, **YouTube links**, and **Class info (`info.txt`)** as desired.
   - **Which classes:** Choose **Selected**, **Shown** (filtered), or **All**.
   - **Skip already-hosted PDFs (optional):** Leave **Skip downloading files already on Catbox** checked to avoid downloading PDFs that already have hosted links (MP4s still download normally).
4. **Start:**
   - Click **🔎 Check the plan** to preview file count and estimated size.
   - Click **▶ Start**. Downloads support **⏸ Pause**, **⏹ Stop**, **↻ Retry failed**, `.part` resume, and automatic refresh of expired portal video URLs.

---

## 3. GUI Overview

- **Top bar:** **⚡ Sync & Export** (scan → fetch new links → download → export `index.html`), **⏹ Stop**, and **📂 Output folder**.

| Tab | Key Features |
| --- | --- |
| **Account** | Up to two Udvash accounts (toggleable); local credential storage (`udvash_data/secrets.json`); automatic re-login with hourly cap; browser **Cookie** fallback (paste the `cookie` request header from DevTools if login encounters a CAPTCHA). |
| **Library** | Subject, Course, Class type, and Bangla/English version filters; cross-check against "all subjects"; **① Scan class lists**; **② Read the links of every class**; **Re-read selected / failed**; **Reset library** (clears DB only, keeps downloaded files); right-click menu to open class pages, copy YouTube / hosted / MP4 links, or open the class folder. |
| **Download** | Folder layout presets or custom path templates (`{subject}`, `{course}`, `{chapter}`, `{date}`, `{title}`, `{asset}`, etc.); parallel workers (`1–4`), KB/s speed cap, request delay window, retries, existing-file handling (`skip` / `verify` / `overwrite`), integrity verification, disk free-space guard; time-window scheduling and post-finish action (`quit` / `shutdown`); optional Catbox.moe uploader for PDFs or MP4s ≤ 200 MB. |
| **Export** | Export **Every file (CSV)**, **Class list (CSV)**, **Everything (JSON)**, **YouTube links (txt)**, **aria2c download list**, or a self-contained browsable **`index.html`**; optional manual Catbox upload, GA4 Measurement ID, and GitHub API push for `index.html`. |

---

## 4. CLI Reference

### Commands

| Command | Description |
| --- | --- |
| `status` | Display per-subject counts of classes, MP4s, YouTube links, PDFs, local files, hosted links, and estimated MB. |
| `login` | Authenticate and store session cookies in `udvash_data/session_*.json`. |
| `scan` | Fetch class lists for selected subjects and record new entries. |
| `fetch` | Visit class pages to collect MP4, YouTube, and PDF URLs (`--force` re-fetches already resolved classes). |
| `download` | Download selected assets (auto-resolves unread classes and refreshes expired signed URLs). |
| `sync` | End-to-end update: `scan` → `fetch` unread → `download` → export `index.html` (add `--push-github` to push). |
| `catbox` | Upload already-downloaded PDFs / MP4s (≤ 200 MB) to `catbox.moe` (`--force` re-uploads). |
| `export` | Export data (`--what assets\|classes\|json\|youtube\|aria2\|index`). |
| `diagnose` | Save sanitized portal HTML pages to `udvash_data/debug/` for troubleshooting. |

### Examples

```bash
# View library summary
python udvash_grabber.pyw cli status

# Download 720p MP4s only for Physics (71) and Chemistry (72)
python udvash_grabber.pyw cli download --subjects 71,72 --mode mp4 --quality 720 --notes no --out "./downloads"

# Download 480p MP4s + YouTube links, skipping PDFs that already have hosted links, capped at 2 MB/s
python udvash_grabber.pyw cli download --mode both --quality 480 --skip-proxied --workers 2 --speed 2000 --out "./downloads"

# Force local download of PDFs even if hosted links already exist
python udvash_grabber.pyw cli download --mode youtube --notes yes --no-skip-proxied --out "./pdfs"

# Generate a standalone browsable index.html
python udvash_grabber.pyw cli export --what index --out-index index.html
```

### Options

- **Selection:** `--mode both|mp4|youtube`, `--quality highest|1080|720|480|360|lowest|all`, `--notes yes|no`, `--subjects 54,55,...`, `--lang Bn|En|Bn,En`
- **Output & transfer:** `--out <dir>`, `--layout subject_class|subject_chapter_class|subject_flat|type_subject|course_subject_class|custom`, `--existing skip|verify|overwrite`, `--workers 1..4`, `--speed <KB/s>`, `--delay <min,max>`
- **Hosting / cloud mode:** `--catbox-notes yes|no`, `--catbox-videos yes|no`, `--catbox-auto`, `--skip-proxied` / `--no-skip-proxied`, `--verify-existing` / `--no-verify-existing`, `--cloud-only`, `--userhash <hash>`, `--album <codes>`
- **Auth & export:** `--user <regno>`, `--cookies <header|@file>`, `--what <format>`, `--file <path>`, `--out-index <path>`, `--push-github`, `--force`

### Subject IDs

| ID | Subject | ID | Subject |
| --- | --- | --- | --- |
| `54` | Bangla | `71` | Physics |
| `55` | English | `72` | Chemistry |
| `60` | ICT | `73` | Higher Mathematics |
| `70` | Biology | | |

### Local Files & Environment Variables

- `config.json` — non-secret app settings.
- `udvash_data/secrets.json` — local-only credentials (ignored by Git).
- `udvash_data/library.sqlite` — local working database (seeded from root `library.sqlite` on first run).
- Optional environment variables (for headless/CI runs): `UDVASH_DATA`, `UDVASH_USER`, `UDVASH_PASS`, `UDVASH_USER_2`, `UDVASH_PASS_2`, `UDVASH_CATBOX_HASH`, `UDVASH_CATBOX_ALBUM`, `UDVASH_GA_ID`, `UDVASH_GITHUB_TOKEN`.
