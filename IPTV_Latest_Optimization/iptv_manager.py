import gzip
import logging
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import time
import uuid
import random

from urllib.error import HTTPError, URLError
from datetime import datetime, timezone
from pathlib import Path
from urllib.parse import urlparse, parse_qs, unquote
from urllib.request import Request, urlopen

from playwright.sync_api import sync_playwright


# ============================================================
# CONFIGURATION
# ============================================================

BASE_DIR = Path(__file__).resolve().parent

# Source playlist: never modified
SOURCE_M3U = BASE_DIR / "bg.m3u"

# Generated IPTV files and Git repository
IPTV_DIR = BASE_DIR / "iptv"
M3U_FILE = IPTV_DIR / "bg.m3u"
EPG_DIR = IPTV_DIR / "epg"
EPG_FILE = EPG_DIR / "bulgaria.xml"

# EPG
EPG_URL = "https://www.open-epg.com/files/bulgaria.xml.gz"

# Stream refresh
SITES = [
    "https://www.seirsanduk.us/{channel_id}"
]

MAX_ATTEMPTS = 3
RETRY_DELAY = 3
PAGE_TIMEOUT = 15000
LINK_WAIT = 10
EPG_MAX_ATTEMPTS = 5
EPG_RETRY_BASE_DELAY = 30
EPG_RETRY_MAX_DELAY = 300
EPG_TIMEOUT = 120

# Scheduler
INTERVAL = 3600
EPG_REFRESH_INTERVAL = 6 * INTERVAL  # Download EPG every 6 hours

# Git
GIT_REPO = IPTV_DIR
GIT_REMOTE = "origin"
GIT_BRANCH = None  # None = use the currently checked-out branch

# Logging
LOG_DIR = Path(r"D:\IPTV\logs")
LOG_PREFIX = "iptv_"
LOG_SUFFIX = ".log"
MAX_LOG_FILES = 100
LOG_LEVEL = logging.DEBUG  # Detailed diagnostics in per-run log files


# ============================================================
# LOGGING (PER-RUN FILE + TIMESTAMP RETENTION)
# ============================================================

LOG_DIR.mkdir(parents=True, exist_ok=True)
IPTV_DIR.mkdir(parents=True, exist_ok=True)

LOG_NAME_RE = re.compile(
    rf"^{re.escape(LOG_PREFIX)}(\d{{8}}_\d{6}(?:_\d{{3}})?){re.escape(LOG_SUFFIX)}$"
)

logger = logging.getLogger("iptv")
logger.setLevel(logging.DEBUG)  # Handlers control their own thresholds
logger.propagate = False

_CONSOLE_FORMATTER = logging.Formatter(
    "%(asctime)s | %(levelname)-7s | %(message)s",
    "%Y-%m-%d %H:%M:%S"
)
_FILE_FORMATTER = logging.Formatter(
    "%(asctime)s.%(msecs)03d | %(levelname)-7s | %(threadName)s | %(funcName)s:%(lineno)d | %(message)s",
    "%Y-%m-%d %H:%M:%S"
)

# Persistent console handler (INFO+ so terminal stays readable)
if not any(isinstance(h, logging.StreamHandler) and not isinstance(h, logging.FileHandler) for h in logger.handlers):
    console_handler = logging.StreamHandler()
    console_handler.setLevel(logging.INFO)
    console_handler.setFormatter(_CONSOLE_FORMATTER)
    logger.addHandler(console_handler)


def prune_old_logs(log_dir: Path, max_files: int = MAX_LOG_FILES) -> list[Path]:
    """Keep up to `max_files` newest timestamped logs; delete oldest by filename timestamp."""
    if max_files < 1 or not log_dir.exists():
        return []

    timestamped_logs: list[tuple[str, Path]] = []
    for entry in log_dir.iterdir():
        if not entry.is_file():
            continue
        match = LOG_NAME_RE.match(entry.name)
        if match:
            timestamped_logs.append((match.group(1), entry))

    # Sort ascending by timestamp string (YYYYMMDD_HHMMSS or YYYYMMDD_HHMMSS_mmm)
    timestamped_logs.sort(key=lambda item: item[0])

    excess = len(timestamped_logs) - max_files
    deleted: list[Path] = []
    if excess > 0:
        for _, path in timestamped_logs[:excess]:
            try:
                path.unlink()
                deleted.append(path)
            except OSError as exc:
                logger.warning(f"[LOG] Failed to delete old log {path}: {exc}")

    return deleted


class RunLogSession:
    """Context manager that opens a fresh timestamped log file per update run."""

    def __init__(self, run_id: str):
        self.run_id = run_id
        self.log_path: Path | None = None
        self._handler: logging.FileHandler | None = None

    def __enter__(self) -> Path:
        now = datetime.now()
        stamp = now.strftime("%Y%m%d_%H%M%S") + f"_{now.microsecond // 1000:03d}"
        self.log_path = LOG_DIR / f"{LOG_PREFIX}{stamp}{LOG_SUFFIX}"

        handler = logging.FileHandler(self.log_path, mode="w", encoding="utf-8")
        handler.setLevel(LOG_LEVEL)
        handler.setFormatter(_FILE_FORMATTER)

        logger.addHandler(handler)
        self._handler = handler

        deleted = prune_old_logs(LOG_DIR, MAX_LOG_FILES)
        logger.info(f"[LOG] Opened run log: {self.log_path} (run_id={self.run_id})")
        if deleted:
            logger.info(
                f"[LOG] Pruned {len(deleted)} old log(s) to keep <= {MAX_LOG_FILES}: "
                f"{[p.name for p in deleted[:5]]}{'...' if len(deleted) > 5 else ''}"
            )
        return self.log_path

    def __exit__(self, exc_type, exc_val, exc_tb) -> bool:
        if exc_type is not None:
            logger.exception(f"[LOG] Unhandled exception during run_id={self.run_id}")
        if self._handler is not None:
            try:
                self._handler.flush()
                logger.removeHandler(self._handler)
                self._handler.close()
            except Exception:
                pass
            self._handler = None
        return False


# ============================================================
# REGEX
# ============================================================

CHANNEL_ID_RE = re.compile(
    r"/(hls|hlsfhd)/([^/?]+?)(?:/index\.m3u8|\.m3u8)",
    re.IGNORECASE
)


# ============================================================
# GENERAL HELPERS
# ============================================================

def extract_expiry(url: str | None):
    if not url:
        return None

    qs = parse_qs(urlparse(url).query)
    expiry = qs.get("e")

    if expiry and expiry[0].isdigit():
        return int(expiry[0])

    return None


def extract_glebul_from_mu(url: str) -> str | None:
    if "jwpltx.com" not in url:
        return None

    qs = parse_qs(urlparse(url).query)
    mu = qs.get("mu")

    if not mu:
        return None

    real = unquote(mu[0])

    if ".m3u8" in real and "glebul" in real:
        return real

    return None


def atomic_write_text(destination: Path, content: str):
    """Write a file safely, replacing the destination after completion."""
    temp_file = None
    t0 = time.monotonic()

    try:
        with tempfile.NamedTemporaryFile(
            mode="w",
            encoding="utf-8",
            newline="",
            dir=destination.parent,
            prefix=destination.stem + "_",
            suffix=".tmp",
            delete=False
        ) as staged:
            temp_file = Path(staged.name)
            staged.write(content)

        os.replace(temp_file, destination)
        logger.debug(
            f"[IO] Atomic write OK: {destination} "
            f"({len(content.encode('utf-8')):,} bytes, {(time.monotonic() - t0)*1000:.1f} ms)"
        )
        temp_file = None

    finally:
        if temp_file and temp_file.exists():
            temp_file.unlink(missing_ok=True)


# ============================================================
# PLAYLIST REFRESH
# ============================================================

def refresh_channel(channel_id: str, browser, context) -> str | None:
    logger.info(f"[CHANNEL] {channel_id}")

    for site in SITES:
        url = site.format(channel_id=channel_id)

        for attempt in range(1, MAX_ATTEMPTS + 1):
            attempt_start = time.monotonic()
            logger.info(f"[TRY] {url} | Attempt {attempt}/{MAX_ATTEMPTS}")

            found_url = None
            page = None
            seen_responses: list[tuple[int, str]] = []
            failed_requests: list[str] = []
            console_errors: list[str] = []
            page_errors: list[str] = []

            try:
                page = context.new_page()
                page.set_default_timeout(PAGE_TIMEOUT)

                def on_response(resp):
                    nonlocal found_url
                    u = resp.url
                    status = resp.status

                    if ".m3u8" in u or "jwpltx.com" in u or "glebul" in u or status >= 400:
                        seen_responses.append((status, u))
                        logger.debug(f"[NET][RESP] {channel_id} | {status} | {u}")

                    if found_url:
                        return

                    if "jwpltx.com" in u:
                        real = extract_glebul_from_mu(u)
                        if real:
                            found_url = real
                            logger.info(f"[FOUND][jwpltx] {real} (status={status})")
                            return

                    if ".m3u8" in u and "glebul" in u:
                        found_url = u
                        logger.info(f"[FOUND][direct] {u} (status={status})")

                def on_request_failed(req):
                    failure = req.failure or "unknown"
                    msg = f"{req.method} {req.url} -> {failure}"
                    failed_requests.append(msg)
                    logger.debug(f"[NET][FAIL] {channel_id} | {msg}")

                def on_console(msg):
                    if msg.type in ("error", "warning"):
                        entry = f"[{msg.type}] {msg.text}"
                        console_errors.append(entry)
                        logger.debug(f"[BROWSER][CONSOLE] {channel_id} | {entry}")

                def on_page_error(err):
                    entry = str(err)
                    page_errors.append(entry)
                    logger.debug(f"[BROWSER][PAGEERROR] {channel_id} | {entry}")

                page.on("response", on_response)
                page.on("requestfailed", on_request_failed)
                page.on("console", on_console)
                page.on("pageerror", on_page_error)

                nav_resp = page.goto(
                    url,
                    timeout=PAGE_TIMEOUT,
                    wait_until="domcontentloaded"
                )
                nav_status = nav_resp.status if nav_resp else None
                logger.debug(
                    f"[NAV] {channel_id} | status={nav_status} | final_url={page.url}"
                )

                deadline = time.monotonic() + LINK_WAIT
                while not found_url and time.monotonic() < deadline:
                    page.wait_for_timeout(250)

            except Exception as e:
                elapsed_ms = (time.monotonic() - attempt_start) * 1000
                if found_url:
                    logger.warning(
                        f"[IGNORED ERROR] {channel_id} | {elapsed_ms:.0f} ms | {e!r}"
                    )
                else:
                    logger.error(
                        f"[ERROR] {url} | Attempt {attempt} | {elapsed_ms:.0f} ms | {e!r}"
                    )
                    logger.debug(f"[ERROR_DETAIL] {channel_id}", exc_info=True)

            finally:
                if page:
                    try:
                        page.close()
                    except Exception as close_err:
                        logger.debug(f"[PAGE_CLOSE_ERR] {channel_id}: {close_err!r}")

            elapsed = time.monotonic() - attempt_start
            if found_url:
                if attempt > 1:
                    logger.info(f"[RETRY SUCCESS] {channel_id} on attempt {attempt} ({elapsed:.2f}s)")
                else:
                    logger.debug(f"[OK] {channel_id} in {elapsed:.2f}s")
                return found_url

            logger.warning(
                f"[MISS] {channel_id} | Attempt {attempt}/{MAX_ATTEMPTS} | {elapsed:.2f}s | "
                f"interesting_resps={len(seen_responses)} | req_fails={len(failed_requests)} | "
                f"console_err={len(console_errors)} | page_err={len(page_errors)}"
            )
            if failed_requests:
                logger.debug(f"[MISS_REQ_FAILS] {channel_id}: {failed_requests[:10]}")
            if page_errors:
                logger.debug(f"[MISS_PAGE_ERRS] {channel_id}: {page_errors[:5]}")
            if seen_responses:
                logger.debug(f"[MISS_RESPS] {channel_id}: {seen_responses[:15]}")

            if attempt < MAX_ATTEMPTS:
                logger.info(f"[RETRY] Retrying {channel_id} in {RETRY_DELAY} seconds")
                time.sleep(RETRY_DELAY)

    logger.error(f"[FAILED] {channel_id} | No M3U link after {MAX_ATTEMPTS} attempts")
    return None


def refresh_playlist():
    t0 = time.monotonic()
    logger.info("[MU] Starting playlist refresh")

    if not SOURCE_M3U.exists():
        raise FileNotFoundError(f"Source playlist not found: {SOURCE_M3U}")

    content = SOURCE_M3U.read_text(encoding="utf-8")
    lines = content.splitlines()
    logger.debug(f"[M3U] Source {SOURCE_M3U}: {len(lines)} lines, {len(content)} chars")

    targets = []
    for i, line in enumerate(lines):
        if ".m3u8" not in line:
            continue
        if "glebul" not in line:
            logger.debug(f"[SKIP non-glebul] line={i + 1}: {line}")
            continue
        match = CHANNEL_ID_RE.search(line)
        if not match:
            logger.warning(f"[NO MATCH] line={i + 1}: {line}")
            continue
        targets.append((i, match.group(2)))

    logger.info(f"[M3U] Channels to process: {len(targets)} -> {[cid for _, cid in targets]}")

    updated = False
    changed_count = 0
    successful = 0
    failed = 0

    if targets:
        with sync_playwright() as p:
            browser = p.chromium.launch(
                headless=True,
                args=["--autoplay-policy=no-user-gesture-required"]
            )
            context = browser.new_context()
            logger.debug(f"[PW] Chromium launched (version={browser.version})")

            try:
                for i, channel_id in targets:
                    old_url = lines[i]
                    old_exp = extract_expiry(old_url)
                    logger.info(f"[UPDATE] {channel_id} (line={i + 1}, old_expiry={old_exp})")

                    new_url = refresh_channel(channel_id, browser, context)
                    if not new_url:
                        failed += 1
                        logger.warning(f"[NO UPDATE] {channel_id} (keeping old URL)")
                        continue

                    successful += 1
                    if new_url == old_url:
                        logger.info(f"[UNCHANGED] {channel_id}")
                        continue

                    lines[i] = new_url
                    updated = True
                    changed_count += 1

                    expiry = extract_expiry(new_url)
                    if expiry:
                        exp_dt = datetime.fromtimestamp(expiry, tz=timezone.utc).isoformat()
                        logger.info(f"[EXPIRY] {channel_id} -> {time.ctime(expiry)} (UTC: {exp_dt})")
                    else:
                        logger.info(f"[EXPIRY] {channel_id} -> none")
                    logger.debug(f"[URL_DIFF] {channel_id} | old={old_url} | new={new_url}")

            finally:
                context.close()
                browser.close()
                logger.debug("[PW] Chromium closed")

    output_content = "\n".join(lines)
    if content.endswith(("\n", "\r")):
        output_content += "\n"

    atomic_write_text(M3U_FILE, output_content)
    logger.info(f"[M3U] Generated: {M3U_FILE}")

    if updated:
        logger.info(f"[M3U] Playlist updated ({changed_count} stream URL(s) changed)")
    else:
        logger.info("[M3U] No stream URL changes")

    logger.info(
        f"[M3U SUMMARY] Total: {len(targets)} | Successful: {successful} | "
        f"Failed: {failed} | Elapsed: {time.monotonic() - t0:.1f}s"
    )
    return M3U_FILE


# ============================================================
# EPG UPDATE
# ============================================================


def download_and_install_epg():
    t0 = time.monotonic()

    logger.info("[EPG] Starting EPG download")

    EPG_DIR.mkdir(parents=True, exist_ok=True)

    # --------------------------------------------------------
    # 1. Check whether an existing EPG can be reused
    # --------------------------------------------------------

    if EPG_FILE.exists():
        age = time.time() - EPG_FILE.stat().st_mtime

        if age < EPG_REFRESH_INTERVAL:
            logger.info(
                f"[EPG] Existing EPG is still fresh "
                f"({age / 3600:.1f} hours old). Skipping download."
            )
            return True

        logger.info(
            f"[EPG] Existing EPG is stale ({age / 3600:.1f} hours old)"
        )

    # --------------------------------------------------------
    # 2. Retry helper
    # --------------------------------------------------------

    def get_retry_delay(attempt, retry_after=None):
        if retry_after:
            try:
                return min(float(retry_after), EPG_RETRY_MAX_DELAY)
            except (ValueError, TypeError):
                try:
                    retry_date = parsedate_to_datetime(retry_after)
                    if retry_date.tzinfo is None:
                        retry_date = retry_date.replace(tzinfo=timezone.utc)

                    seconds = (
                        retry_date - datetime.now(timezone.utc)
                    ).total_seconds()

                    return min(max(0, seconds), EPG_RETRY_MAX_DELAY)

                except (ValueError, TypeError, OverflowError):
                    pass

        delay = min(
            EPG_RETRY_BASE_DELAY * (2 ** (attempt - 1)),
            EPG_RETRY_MAX_DELAY
        )

        return delay + random.uniform(0, 5)

    # --------------------------------------------------------
    # 3. Download, validate and install
    # --------------------------------------------------------

    for attempt in range(1, EPG_MAX_ATTEMPTS + 1):

        try:
            logger.info(
                f"[EPG] Downloading {EPG_URL} "
                f"(attempt {attempt}/{EPG_MAX_ATTEMPTS})"
            )

            with tempfile.TemporaryDirectory(
                prefix="iptv_epg_"
            ) as temp_dir:

                temp_dir = Path(temp_dir)

                archive_file = temp_dir / "bulgaria.xml.gz"
                extracted_file = temp_dir / "bulgaria.xml"

                req = Request(
                    EPG_URL,
                    headers={
                        "User-Agent": "IPTV-Manager/2.0 (EPG downloader)",
                        "Accept": "application/gzip, application/octet-stream",
                    }
                )

                with urlopen(req, timeout=EPG_TIMEOUT) as response:

                    logger.debug(
                        f"[EPG] HTTP status={response.status}"
                    )

                    with archive_file.open("wb") as output:
                        shutil.copyfileobj(response, output)

                downloaded_size = archive_file.stat().st_size

                if downloaded_size == 0:
                    raise RuntimeError("Downloaded EPG archive is empty")

                logger.info(
                    f"[EPG] Downloaded {downloaded_size:,} bytes"
                )

                # Extract gzip archive.
                logger.info("[EPG] Extracting archive")

                with gzip.open(archive_file, "rb") as compressed:
                    with extracted_file.open("wb") as output:
                        shutil.copyfileobj(compressed, output)

                extracted_size = extracted_file.stat().st_size

                if extracted_size == 0:
                    raise RuntimeError("Extracted EPG XML is empty")

                logger.info(
                    f"[EPG] Extracted {extracted_size:,} bytes"
                )

                # Atomic installation: existing EPG remains untouched
                # until the new download has been fully extracted.
                staged_file = None

                try:
                    with tempfile.NamedTemporaryFile(
                        dir=EPG_DIR,
                        prefix="bulgaria_",
                        suffix=".tmp",
                        delete=False
                    ) as staged:

                        staged_file = Path(staged.name)

                    shutil.copyfile(extracted_file, staged_file)

                    os.replace(staged_file, EPG_FILE)
                    staged_file = None

                finally:
                    if staged_file and staged_file.exists():
                        staged_file.unlink(missing_ok=True)

                logger.info(
                    f"[EPG] Successfully installed: {EPG_FILE} "
                    f"({time.monotonic() - t0:.1f}s)"
                )

                return True

        except HTTPError as exc:

            status = exc.code

            if status == 429:
                retry_after = exc.headers.get("Retry-After")

                if attempt < EPG_MAX_ATTEMPTS:

                    delay = get_retry_delay(
                        attempt,
                        retry_after
                    )

                    logger.warning(
                        f"[EPG] HTTP 429: Server rate limit reached. "
                        f"Retrying in {delay:.1f} seconds."
                    )

                    time.sleep(delay)
                    continue

                logger.error(
                    "[EPG] HTTP 429: Maximum retry attempts reached."
                )

            elif status in (500, 502, 503, 504):

                if attempt < EPG_MAX_ATTEMPTS:
                    delay = get_retry_delay(attempt)

                    logger.warning(
                        f"[EPG] HTTP {status}: Server error. "
                        f"Retrying in {delay:.1f} seconds."
                    )

                    time.sleep(delay)
                    continue

                logger.error(
                    f"[EPG] HTTP {status}: Maximum retry attempts reached."
                )

            else:
                logger.error(
                    f"[EPG] HTTP error {status}: {exc}"
                )

            break

        except (URLError, TimeoutError, OSError, gzip.BadGzipFile) as exc:

            if attempt < EPG_MAX_ATTEMPTS:

                delay = get_retry_delay(attempt)

                logger.warning(
                    f"[EPG] Download error: {exc!r}. "
                    f"Retrying in {delay:.1f} seconds."
                )

                time.sleep(delay)
                continue

            logger.error(
                f"[EPG] Download failed after {attempt} attempts: {exc!r}"
            )

        except Exception:
            logger.exception("[EPG] Unexpected download/installation error")
            break

    # --------------------------------------------------------
    # 4. Preserve old EPG and continue the update cycle
    # --------------------------------------------------------

    if EPG_FILE.exists():
        logger.warning(
            f"[EPG] Keeping existing EPG: {EPG_FILE}"
        )
    else:
        logger.warning(
            "[EPG] No existing EPG available."
        )

    logger.warning(
        f"[EPG] Update unsuccessful. "
        f"Elapsed: {time.monotonic() - t0:.1f}s"
    )

    return False


# ============================================================
# GITHUB
# ============================================================

def run_git_command(args):
    t0 = time.monotonic()
    cmd = ["git", "-C", str(GIT_REPO)] + args
    logger.debug(f"[GIT][CMD] {' '.join(cmd)}")
    proc = subprocess.run(
        cmd,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=120
    )
    elapsed_ms = (time.monotonic() - t0) * 1000
    logger.debug(
        f"[GIT][RES] args={args} | rc={proc.returncode} | {elapsed_ms:.0f} ms | "
        f"stdout={proc.stdout.strip()!r} | stderr={proc.stderr.strip()!r}"
    )
    return proc


def push_to_github():
    t0 = time.monotonic()
    logger.info("[GIT] Checking repository changes")

    if not GIT_REPO.exists():
        raise FileNotFoundError(f"Git repository folder not found: {GIT_REPO}")

    status_before = run_git_command(["status", "--short"])
    if status_before.stdout.strip():
        logger.debug(f"[GIT] Dirty entries:\n{status_before.stdout.strip()}")

    add = run_git_command(["add", "-A"])
    if add.returncode != 0:
        raise RuntimeError(f"Git add failed (rc={add.returncode}): {add.stderr.strip()}")

    diff = run_git_command(["diff", "--cached", "--quiet"])
    if diff.returncode == 1:
        staged_names = run_git_command(["diff", "--cached", "--name-only"])
        logger.info(f"[GIT] Staged files: {staged_names.stdout.strip().splitlines()}")

        commit_msg = f"IPTV update {time.strftime('%Y-%m-%d %H:%M:%S')}"
        logger.info(f"[GIT] Creating commit: {commit_msg}")

        commit = run_git_command(["commit", "-m", commit_msg])
        if commit.returncode != 0:
            raise RuntimeError(f"Git commit failed (rc={commit.returncode}): {commit.stderr.strip()}")
    elif diff.returncode != 0:
        raise RuntimeError(f"Git diff failed (rc={diff.returncode}): {diff.stderr.strip()}")
    else:
        logger.info("[GIT] No new changes to commit")

    push_args = ["push", GIT_REMOTE]
    if GIT_BRANCH:
        push_args.append(GIT_BRANCH)

    logger.info(f"[GIT] Pushing to GitHub ({' '.join(push_args)})")
    push = run_git_command(push_args)
    if push.returncode != 0:
        raise RuntimeError(f"Git push failed (rc={push.returncode}): {push.stderr.strip()}")

    logger.info(f"[GIT] Successfully pushed to GitHub ({time.monotonic() - t0:.1f}s)")


# ============================================================
# COMPLETE UPDATE CYCLE
# ============================================================

def run_update(expected_sleep_interval: float | None = None, slept_seconds: float | None = None):
    run_id = uuid.uuid4().hex[:8]
    start_time = time.monotonic()

    with RunLogSession(run_id) as log_path:
        logger.info("=" * 65)
        logger.info(
            f"[SERVICE] Starting update cycle | pid={os.getpid()} | "
            f"python={sys.version.split()[0]} | os={platform.platform()}"
        )
        if slept_seconds is not None and expected_sleep_interval is not None:
            drift = slept_seconds - expected_sleep_interval
            logger.info(
                f"[WAKE] Slept {slept_seconds:.1f}s (expected {expected_sleep_interval:.1f}s, "
                f"drift={drift:+.1f}s)"
            )
            if drift > 15:
                logger.warning(
                    f"[WAKE] Large sleep/clock drift detected ({drift:+.1f}s) — possible OS sleep/hibernate"
                )

        # 1. Refresh playlist from source template
        refresh_playlist()
        
        # 2. Download and install EPG
        epg_ok = download_and_install_epg()
        
        # 3. Commit and push generated files
        push_to_github()
        
        elapsed = time.monotonic() - start_time
        
        if epg_ok:
            logger.info(
                f"[SERVICE] Update completed successfully in {elapsed:.1f} seconds"
            )
        else:
            logger.warning(
                f"[SERVICE] Update completed with EPG unavailable "
                f"(playlist processed, existing EPG preserved) in {elapsed:.1f}s"
            )
        
        logger.info("=" * 65)
        return log_path


# ============================================================
# HOURLY SERVICE
# ============================================================

def main():
    logger.info(f"[SERVICE] IPTV manager started (pid={os.getpid()}, max_logs={MAX_LOG_FILES})")

    slept_seconds: float | None = None

    try:
        while True:
            try:
                run_update(
                    expected_sleep_interval=float(INTERVAL) if slept_seconds is not None else None,
                    slept_seconds=slept_seconds,
                )
            except Exception:
                # Already logged to the per-run log file via RunLogSession.__exit__
                logger.error("[SERVICE] Update cycle failed (see latest run log for full traceback)")

            logger.info(f"[SERVICE] Next update in {INTERVAL} seconds")
            sleep_start_mono = time.monotonic()
            sleep_start_wall = time.time()
            time.sleep(INTERVAL)

            # Use wall-clock delta so OS sleep/hibernate is visible even if monotonic pauses
            wall_elapsed = time.time() - sleep_start_wall
            mono_elapsed = time.monotonic() - sleep_start_mono
            slept_seconds = max(wall_elapsed, mono_elapsed)

    except KeyboardInterrupt:
        logger.info("[SERVICE] Stopped by user")


if __name__ == "__main__":
    main()