from __future__ import annotations

import configparser
import io
import json
import logging
import os
import random
import re
import struct
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
from datetime import datetime, timedelta, timezone
from typing import Dict, List, Optional, Sequence, Set, Tuple

try:
    import exifread
    logging.getLogger("exifread").setLevel(logging.CRITICAL)
except ImportError:
    exifread = None

CAMERA_IMAGE_EXTS = {
    ".jpg", ".jpeg", ".heic", ".heif", ".dng", ".cr2", ".cr3", ".nef", ".arw", ".raf", ".orf", ".rw2"
}
VIDEO_EXTS = {".mp4", ".mov", ".m4v", ".3gp", ".avi", ".mkv", ".webm"}
DESKTOP_ONLY_VIDEO_EXTS = {".mkv", ".webm", ".flv"}
SCREENSHOT_EXTS = {".png"}
WEB_DOWNLOAD_EXTS = {".webp", ".gif"}
MEDIA_EXTS = CAMERA_IMAGE_EXTS | VIDEO_EXTS | SCREENSHOT_EXTS | WEB_DOWNLOAD_EXTS

ALREADY_NAMED_RE = re.compile(
    r"^(Image|Video)\s+(January|February|March|April|May|June|July|August|September|October|November|December)\s+\d{1,2}\s+\d{4}\s+\d{1,2}\.\d{2}\.\d{2}\s+(AM|PM)",
    re.IGNORECASE,
)

DROPBOX_DEFAULT_RE = re.compile(
    r"^(\d{4})-(\d{2})-(\d{2})\s+(\d{2})\.(\d{2})\.(\d{2})(?:-\d+)?(?:\s+\d{4}-\d{2}-\d{2})?$"
)

DROPBOX_OLD_AUTO_RE = re.compile(
    r"^(\d{4})-(\d{2})-(\d{2})-\d{2}\.\d{2}\s*-\s*(\d{2})\.(\d{2})\.(\d{2})(?:-\d+)?(?:\s+\d{4}-\d{2}-\d{2})?$"
)

DROPBOX_DASH_TIME_RE = re.compile(
    r"^(\d{4})-(\d{2})-(\d{2})\s*-\s*(\d{2})\.(\d{2})\.(\d{2})(?:-\d+)?$"
)

IOS_MANUAL_RE = re.compile(
    r"^(?:Photo|Video|Image)\s+(\d{1,2})-(\d{1,2})-(\d{2,4}),?\s+(\d{1,2})\s+(\d{2})\s+(\d{2})\s+(AM|PM)$",
    re.IGNORECASE,
)

COMPACT_PHONE_RE = re.compile(
    r"(?:^|[_-])?(20\d{2})(\d{2})(\d{2})[_-]?(\d{2})(\d{2})(\d{2})(?:$|[_-])"
)

DESKTOP_CAPTURE_KEYWORDS = (
    "snipping",
    "sharex",
    "greenshot",
    "lightshot",
    "obs",
    "bandicam",
    "shadowplay",
    "geforce",
    "screencapture",
    "desktop",
    "xbox game bar",
)

DESKTOP_RESOLUTIONS = {
    (1280, 720), (1280, 800), (1366, 768), (1440, 900), (1536, 864),
    (1600, 900), (1680, 1050), (1920, 1080), (1920, 1200), (2048, 1152),
    (2560, 1080), (2560, 1440), (2560, 1600), (2880, 1800), (3000, 2000),
    (3440, 1440), (3840, 1080), (3840, 2160), (5120, 1440),
}

KNOWN_SOFTWARE_FOLDERS = {
    "whatsapp": "WhatsApp",
    "messenger": "Messenger",
    "facebook": "Facebook",
    "instagram": "Instagram",
    "telegram": "Telegram",
    "viber": "Viber",
    "tiktok": "TikTok",
    "snapchat": "Snapchat",
    "photoshop": "Photoshop",
    "lightroom": "Lightroom",
    "snapseed": "Snapseed",
    "canva": "Canva",
    "gimp": "GIMP",
    "capcut": "CapCut",
}

MANAGED_SUBFOLDERS = {
    "desktop captures",
    "mobile screenshots",
    "screenshots",
    "web downloads",
    "non-camera downloads",
    "duplicates",
    "other files",
} | {v.lower() for v in KNOWN_SOFTWARE_FOLDERS.values()}

EXIF_READ_BYTES = 65536


def log_safe(message: str) -> None:
    print(f"[sync] {message}", flush=True)


def _sleep_backoff(attempt: int, retry_after: Optional[str] = None) -> None:
    if retry_after is not None:
        try:
            delay = float(retry_after.strip())
            if delay > 0:
                time.sleep(min(60.0, delay))
                return
        except (ValueError, TypeError):
            pass
    time.sleep(min(30.0, (2 ** attempt) + random.uniform(0.2, 0.8)))


def get_env_bool(name: str, default: bool = False) -> bool:
    val = os.environ.get(name, "").strip().lower()
    if not val:
        return default
    return val in {"1", "true", "yes", "on"}


def parse_tz_offset(offset_str: str) -> timezone:
    m = re.match(r"^([+-])(\d{2}):?(\d{2})$", offset_str.strip())
    if not m:
        return timezone(timedelta(hours=0))
    sign = 1 if m.group(1) == "+" else -1
    hours, mins = int(m.group(2)), int(m.group(3))
    return timezone(timedelta(minutes=sign * (hours * 60 + mins)))


class DropboxClient:
    def __init__(
        self,
        app_key: str = "",
        app_secret: str = "",
        refresh_token: str = "",
        root_namespace_id: Optional[str] = None,
        access_token: Optional[str] = None,
    ) -> None:
        self.app_key = app_key
        self.app_secret = app_secret
        self.refresh_token = refresh_token
        self.root_namespace_id = root_namespace_id.strip() if root_namespace_id else None
        if access_token and access_token.strip():
            self.access_token = access_token.strip()
        else:
            self.access_token = self._refresh_access_token()

    def _refresh_access_token(self) -> str:
        data = urllib.parse.urlencode({
            "grant_type": "refresh_token",
            "refresh_token": self.refresh_token,
            "client_id": self.app_key,
            "client_secret": self.app_secret,
        }).encode("utf-8")
        req = urllib.request.Request(
            "https://api.dropboxapi.com/oauth2/token",
            data=data,
            headers={"Content-Type": "application/x-www-form-urlencoded"},
            method="POST",
        )
        with urllib.request.urlopen(req, timeout=30) as resp:
            payload = json.loads(resp.read().decode("utf-8"))
        token = payload.get("access_token")
        if not token:
            raise RuntimeError("TokenRefreshFailed")
        return token

    def _base_headers(self) -> Dict[str, str]:
        headers = {"Authorization": f"Bearer {self.access_token}"}
        if self.root_namespace_id:
            headers["Dropbox-API-Path-Root"] = json.dumps({
                ".tag": "root",
                "root": self.root_namespace_id,
            })
        return headers

    def rpc(self, endpoint: str, body: Dict) -> Dict:
        headers = self._base_headers()
        headers["Content-Type"] = "application/json"
        payload = json.dumps(body).encode("utf-8")
        retryable_409 = ("too_many_write_operations", "rate_limit", "lock_conflict", "too_many_requests")
        max_attempts = 6
        for attempt in range(max_attempts):
            req = urllib.request.Request(
                f"https://api.dropboxapi.com/2/{endpoint}",
                data=payload,
                headers=headers,
                method="POST",
            )
            try:
                with urllib.request.urlopen(req, timeout=60) as resp:
                    return json.loads(resp.read().decode("utf-8"))
            except urllib.error.HTTPError as exc:
                err_body = ""
                try:
                    err_body = exc.read().decode("utf-8", errors="ignore").lower()
                except Exception:
                    err_body = ""
                is_retryable = exc.code in (429, 500, 502, 503, 504) or (
                    exc.code == 409 and any(k in err_body for k in retryable_409)
                )
                if is_retryable and attempt < max_attempts - 1:
                    retry_after = exc.headers.get("Retry-After") if exc.headers else None
                    _sleep_backoff(attempt, retry_after)
                    continue
                setattr(exc, "_parsed_body", err_body)
                raise
            except (urllib.error.URLError, TimeoutError, ConnectionResetError, OSError):
                if attempt < max_attempts - 1:
                    _sleep_backoff(attempt)
                    continue
                raise
        raise RuntimeError("RpcRetryExhausted")

    def download_header_bytes(self, file_id_or_path: str, num_bytes: int = EXIF_READ_BYTES) -> bytes:
        headers = self._base_headers()
        headers["Dropbox-API-Arg"] = json.dumps({"path": file_id_or_path})
        headers["Range"] = f"bytes=0-{num_bytes - 1}"
        max_attempts = 5
        for attempt in range(max_attempts):
            req = urllib.request.Request(
                "https://content.dropboxapi.com/2/files/download",
                headers=headers,
                method="POST",
            )
            try:
                with urllib.request.urlopen(req, timeout=30) as resp:
                    return resp.read(num_bytes)
            except urllib.error.HTTPError as exc:
                if exc.code == 416:
                    return b""
                if exc.code in (429, 500, 502, 503, 504) and attempt < max_attempts - 1:
                    retry_after = exc.headers.get("Retry-After") if exc.headers else None
                    _sleep_backoff(attempt, retry_after)
                    continue
                raise
            except (urllib.error.URLError, TimeoutError, ConnectionResetError, OSError):
                if attempt < max_attempts - 1:
                    _sleep_backoff(attempt)
                    continue
                raise
        return b""

    def list_folder(self, folder_path: str, recursive: bool = False) -> List[Dict]:
        entries: List[Dict] = []
        resp = self.rpc("files/list_folder", {
            "path": folder_path,
            "recursive": recursive,
            "include_deleted": False,
            "limit": 2000,
        })
        entries.extend(resp.get("entries", []))
        while resp.get("has_more"):
            resp = self.rpc("files/list_folder/continue", {"cursor": resp["cursor"]})
            entries.extend(resp.get("entries", []))
        return entries

    def ensure_folder(self, folder_path: str) -> None:
        try:
            self.rpc("files/create_folder_v2", {"path": folder_path, "autorename": False})
        except urllib.error.HTTPError as exc:
            if exc.code != 409:
                raise

    def move_file(self, from_path: str, to_path: str) -> None:
        self.rpc("files/move_v2", {
            "from_path": from_path,
            "to_path": to_path,
            "autorename": True,
            "allow_ownership_transfer": False,
        })
        time.sleep(0.15)


def parse_png_dimensions(raw_bytes: bytes) -> Optional[Tuple[int, int]]:
    if len(raw_bytes) >= 24 and raw_bytes[:8] == b"\x89PNG\r\n\x1a\n":
        w, h = struct.unpack(">II", raw_bytes[16:24])
        if w > 0 and h > 0:
            return (w, h)
    return None


def parse_jpeg_dimensions(raw_bytes: bytes) -> Optional[Tuple[int, int]]:
    if len(raw_bytes) < 4 or not raw_bytes.startswith(b"\xff\xd8"):
        return None
    i = 2
    n = len(raw_bytes)
    while i + 9 < n:
        if raw_bytes[i] != 0xFF:
            i += 1
            continue
        marker = raw_bytes[i + 1]
        if marker in (0xC0, 0xC1, 0xC2):
            h, w = struct.unpack(">HH", raw_bytes[i + 5:i + 9])
            if w > 0 and h > 0:
                return (w, h)
            return None
        if marker in (0xD8, 0xD9, 0x01) or (0xD0 <= marker <= 0xD7):
            i += 2
            continue
        if i + 4 > n:
            break
        seg_len = struct.unpack(">H", raw_bytes[i + 2:i + 4])[0]
        if seg_len < 2:
            break
        i += 2 + seg_len
    return None


def parse_exif_from_bytes(raw_bytes: bytes) -> Dict[str, str]:
    result: Dict[str, str] = {}
    if not raw_bytes:
        return result

    dims = parse_png_dimensions(raw_bytes) or parse_jpeg_dimensions(raw_bytes)
    if dims:
        result["width"] = str(dims[0])
        result["height"] = str(dims[1])

    if raw_bytes.startswith(b"\x89PNG"):
        lower_head = raw_bytes[:4096].lower()
        for kw in (b"snipping", b"sharex", b"greenshot", b"lightshot", b"screencapture", b"windows"):
            if kw in lower_head:
                result["desktop_hint"] = kw.decode("ascii", errors="ignore")
                break

    if exifread is None:
        return result

    buf = raw_bytes
    exif_idx = raw_bytes.find(b"Exif\x00\x00")
    if exif_idx != -1 and not raw_bytes.startswith(b"\xff\xd8"):
        exif_payload = raw_bytes[exif_idx:]
        length = len(exif_payload) + 2
        if length <= 65535:
            buf = b"\xff\xd8\xff\xe1" + length.to_bytes(2, "big") + exif_payload + b"\xff\xd9"

    try:
        tags = exifread.process_file(io.BytesIO(buf), details=False)
    except Exception:
        return result

    for key, out_key in (
        ("Image Make", "make"),
        ("Image Model", "model"),
        ("Image Software", "software"),
        ("EXIF DateTimeOriginal", "datetime_original"),
        ("Image DateTime", "datetime"),
    ):
        val = tags.get(key)
        if val is not None:
            text = str(val).strip()
            if text:
                result[out_key] = text
    return result


def parse_datetime_from_filename(stem: str) -> Optional[datetime]:
    for pattern in (DROPBOX_DEFAULT_RE, DROPBOX_OLD_AUTO_RE, DROPBOX_DASH_TIME_RE):
        m = pattern.match(stem)
        if m:
            y, mo, d, hh, mm, ss = map(int, m.groups())
            try:
                return datetime(y, mo, d, hh, mm, ss)
            except ValueError:
                return None

    m = IOS_MANUAL_RE.match(stem)
    if m:
        mo, d, y_raw, hh, mm, ss = (
            int(m.group(1)),
            int(m.group(2)),
            int(m.group(3)),
            int(m.group(4)),
            int(m.group(5)),
            int(m.group(6)),
        )
        y = 2000 + y_raw if y_raw < 100 else y_raw
        ampm = m.group(7).upper()
        if ampm == "PM" and hh != 12:
            hh += 12
        elif ampm == "AM" and hh == 12:
            hh = 0
        try:
            return datetime(y, mo, d, hh, mm, ss)
        except ValueError:
            return None

    m = COMPACT_PHONE_RE.search(stem)
    if m:
        y, mo, d, hh, mm, ss = map(int, m.groups())
        try:
            return datetime(y, mo, d, hh, mm, ss)
        except ValueError:
            return None

    return None


def parse_exif_datetime(exif_dt: str) -> Optional[datetime]:
    try:
        return datetime.strptime(exif_dt.strip(), "%Y:%m:%d %H:%M:%S")
    except ValueError:
        return None


def parse_dropbox_iso_datetime(iso_str: str, tz: timezone) -> Optional[datetime]:
    if not iso_str:
        return None
    try:
        dt = datetime.fromisoformat(iso_str.replace("Z", "+00:00"))
        return dt.astimezone(tz).replace(tzinfo=None)
    except ValueError:
        return None


def format_camera_filename(kind: str, dt: datetime, ext: str) -> str:
    month_name = dt.strftime("%B")
    hour_12 = dt.hour % 12 or 12
    ampm = "AM" if dt.hour < 12 else "PM"
    return f"{kind} {month_name} {dt.day} {dt.year} {hour_12}.{dt.minute:02d}.{dt.second:02d} {ampm}{ext.lower()}"


def is_desktop_capture(
    ext_l: str,
    src_path_lower: str,
    exif_info: Dict[str, str],
    extra_keywords: Sequence[str] = (),
) -> bool:
    software = exif_info.get("software", "").lower()
    if exif_info.get("desktop_hint"):
        return True
    keywords = (*DESKTOP_CAPTURE_KEYWORDS, *extra_keywords)
    if any(kw in src_path_lower or kw in software for kw in keywords):
        return True
    if ext_l in DESKTOP_ONLY_VIDEO_EXTS:
        return True
    if ext_l in SCREENSHOT_EXTS:
        w = int(exif_info.get("width", "0") or 0)
        h = int(exif_info.get("height", "0") or 0)
        if (w, h) in DESKTOP_RESOLUTIONS:
            return True
        if w >= 1280 and h >= 600 and w > h:
            return True
    return False


def classify_non_camera_folder(
    ext: str,
    exif_info: Dict[str, str],
    src_path_lower: str = "",
    extra_keywords: Sequence[str] = (),
) -> Optional[str]:
    ext_l = ext.lower()

    if is_desktop_capture(ext_l, src_path_lower, exif_info, extra_keywords=extra_keywords):
        return "Desktop Captures"

    if ext_l in SCREENSHOT_EXTS:
        return "Mobile Screenshots"

    if ext_l in WEB_DOWNLOAD_EXTS:
        return "Web Downloads"

    if ext_l in VIDEO_EXTS:
        return None

    if ext_l in CAMERA_IMAGE_EXTS:
        if exif_info.get("make") or exif_info.get("model"):
            return None
        software = exif_info.get("software", "").lower()
        for keyword, folder_name in KNOWN_SOFTWARE_FOLDERS.items():
            if keyword in software:
                return folder_name
        return "Non-Camera Downloads"

    return "Other Files"


def resolve_unique_name(target_name: str, existing_lower: Set[str]) -> str:
    if target_name.lower() not in existing_lower:
        return target_name
    stem, ext = os.path.splitext(target_name)
    idx = 1
    while True:
        candidate = f"{stem} ({idx}){ext}"
        if candidate.lower() not in existing_lower:
            return candidate
        idx += 1


def is_inside_managed_subfolder(entry_path_lower: str, target_root_lower: str) -> bool:
    prefix = target_root_lower + "/"
    if not entry_path_lower.startswith(prefix):
        return False
    rel = entry_path_lower[len(prefix):]
    if "/" not in rel:
        return False
    top_sub = rel.split("/", 1)[0]
    return top_sub in MANAGED_SUBFOLDERS


def read_access_token_from_rclone_conf(conf_path: str) -> Optional[str]:
    if not conf_path or not os.path.isfile(conf_path):
        return None
    cp = configparser.ConfigParser(interpolation=None)
    try:
        cp.read(conf_path, encoding="utf-8")
    except Exception:
        return None
    sec = None
    for name in cp.sections():
        if name.lower() == "dropbox" or cp.get(name, "type", fallback="").strip().lower() == "dropbox":
            sec = cp[name]
            break
    if sec is None:
        return None
    tok_raw = sec.get("token", "").strip()
    if not tok_raw:
        return None
    try:
        tok = json.loads(tok_raw)
        token = str(tok.get("access_token", "")).strip()
        return token or None
    except Exception:
        return None


def parse_extra_keywords(raw: str) -> Tuple[str, ...]:
    return tuple(k.strip().lower() for k in raw.split(",") if k.strip())


def run() -> int:
    rclone_conf_path = os.environ.get("RCLONE_CONF_PATH", "").strip()
    app_key = os.environ.get("DROPBOX_APP_KEY", "").strip()
    app_secret = os.environ.get("DROPBOX_APP_SECRET", "").strip()
    refresh_token = os.environ.get("DROPBOX_REFRESH_TOKEN", "").strip()
    camera_path = os.environ.get("DROPBOX_CAMERA_PATH", "/Camera Uploads").strip().rstrip("/")
    extra_sources_raw = os.environ.get("DROPBOX_EXTRA_SOURCES", "").strip()
    root_ns_id = os.environ.get("DROPBOX_ROOT_NAMESPACE_ID", "").strip() or None
    tz = parse_tz_offset(os.environ.get("TIMEZONE_OFFSET", "+00:00"))
    extra_keywords = parse_extra_keywords(os.environ.get("DESKTOP_KEYWORDS", ""))
    dry_run = get_env_bool("DRY_RUN", default=True)
    max_ops = int(os.environ.get("MAX_FILES_PER_RUN", "250"))

    access_token = read_access_token_from_rclone_conf(rclone_conf_path) if rclone_conf_path else None
    if not access_token and not (app_key and app_secret and refresh_token):
        log_safe("Missing required auth configuration.")
        return 1

    extra_sources = [p.strip().rstrip("/") for p in extra_sources_raw.split(",") if p.strip()]
    camera_path_lower = camera_path.lower()

    try:
        client = DropboxClient(
            app_key=app_key,
            app_secret=app_secret,
            refresh_token=refresh_token,
            root_namespace_id=root_ns_id,
            access_token=access_token,
        )
        target_entries = client.list_folder(camera_path, recursive=True)
    except Exception as exc:
        log_safe(f"Startup failed ({type(exc).__name__}).")
        return 1

    target_files = [e for e in target_entries if e.get(".tag") == "file"]
    existing_names_lower: Set[str] = set()
    seen_hashes: Set[str] = set()
    work_queue: List[Dict] = []

    for e in target_files:
        p_low = e["path_lower"]
        if e.get("content_hash"):
            seen_hashes.add(e["content_hash"])
        if is_inside_managed_subfolder(p_low, camera_path_lower):
            continue
        if os.path.dirname(p_low) == camera_path_lower:
            existing_names_lower.add(e["name"].lower())
        work_queue.append(e)

    for src_dir in extra_sources:
        if src_dir.lower() == camera_path_lower:
            continue
        try:
            src_entries = client.list_folder(src_dir, recursive=True)
        except Exception as exc:
            log_safe(f"Source scan skipped ({type(exc).__name__}).")
            continue
        for e in src_entries:
            if e.get(".tag") != "file":
                continue
            ext_l = os.path.splitext(e["name"])[1].lower()
            if ext_l in MEDIA_EXTS:
                work_queue.append(e)

    created_folders: Set[str] = set()
    stats = {
        "scanned": len(work_queue),
        "skipped_already_named": 0,
        "duplicates_moved": 0,
        "renamed_images": 0,
        "renamed_videos": 0,
        "desktop_captures_moved": 0,
        "moved_non_camera": 0,
        "errors": 0,
    }

    ops_done = 0
    for entry in work_queue:
        if ops_done >= max_ops:
            break

        name = entry["name"]
        stem, ext = os.path.splitext(name)
        ext_l = ext.lower()
        src_path = entry["path_lower"]
        in_target_flat = os.path.dirname(src_path) == camera_path_lower

        if in_target_flat and ALREADY_NAMED_RE.match(stem):
            stats["skipped_already_named"] += 1
            continue

        chash = entry.get("content_hash")
        if not in_target_flat and chash and chash in seen_hashes:
            dup_dir = f"{camera_path}/Duplicates"
            dup_path = f"{dup_dir}/{name}"
            if not dry_run:
                try:
                    if dup_dir not in created_folders:
                        client.ensure_folder(dup_dir)
                        created_folders.add(dup_dir)
                    client.move_file(src_path, dup_path)
                except urllib.error.HTTPError as exc:
                    if exc.code == 409 and "not_found" in getattr(exc, "_parsed_body", ""):
                        stats["skipped_already_named"] += 1
                        continue
                    stats["errors"] += 1
                    log_safe(f"Duplicate move error ({type(exc).__name__}).")
                    continue
                except Exception as exc:
                    stats["errors"] += 1
                    log_safe(f"Duplicate move error ({type(exc).__name__}).")
                    continue
            stats["duplicates_moved"] += 1
            ops_done += 1
            continue

        file_id = entry["id"]
        exif_info: Dict[str, str] = {}
        if ext_l in (CAMERA_IMAGE_EXTS | SCREENSHOT_EXTS) and entry.get("size", 0) != 0:
            try:
                raw_head = client.download_header_bytes(file_id)
                exif_info = parse_exif_from_bytes(raw_head)
            except Exception as exc:
                stats["errors"] += 1
                log_safe(f"Header read skipped ({type(exc).__name__}).")
                continue

        non_camera_folder = classify_non_camera_folder(
            ext_l,
            exif_info,
            src_path,
            extra_keywords=extra_keywords,
        )
        if non_camera_folder is not None:
            dest_dir = f"{camera_path}/{non_camera_folder}"
            dest_path = f"{dest_dir}/{name}"
            if not dry_run:
                try:
                    if dest_dir not in created_folders:
                        client.ensure_folder(dest_dir)
                        created_folders.add(dest_dir)
                    client.move_file(src_path, dest_path)
                except urllib.error.HTTPError as exc:
                    if exc.code == 409 and "not_found" in getattr(exc, "_parsed_body", ""):
                        stats["skipped_already_named"] += 1
                        continue
                    stats["errors"] += 1
                    log_safe(f"Move error ({type(exc).__name__}).")
                    continue
                except Exception as exc:
                    stats["errors"] += 1
                    log_safe(f"Move error ({type(exc).__name__}).")
                    continue
            if chash:
                seen_hashes.add(chash)
            if non_camera_folder == "Desktop Captures":
                stats["desktop_captures_moved"] += 1
            else:
                stats["moved_non_camera"] += 1
            ops_done += 1
            continue

        dt = (
            parse_datetime_from_filename(stem)
            or (parse_exif_datetime(exif_info["datetime_original"]) if "datetime_original" in exif_info else None)
            or parse_dropbox_iso_datetime(entry.get("client_modified", ""), tz)
            or parse_dropbox_iso_datetime(entry.get("server_modified", ""), tz)
        )
        if dt is None:
            stats["errors"] += 1
            continue

        kind = "Video" if ext_l in VIDEO_EXTS else "Image"
        new_name = resolve_unique_name(format_camera_filename(kind, dt, ext_l), existing_names_lower)
        dest_path = f"{camera_path}/{new_name}"

        if not dry_run:
            try:
                client.move_file(src_path, dest_path)
            except urllib.error.HTTPError as exc:
                if exc.code == 409 and "not_found" in getattr(exc, "_parsed_body", ""):
                    stats["skipped_already_named"] += 1
                    continue
                stats["errors"] += 1
                log_safe(f"Rename error ({type(exc).__name__}).")
                continue
            except Exception as exc:
                stats["errors"] += 1
                log_safe(f"Rename error ({type(exc).__name__}).")
                continue

        if in_target_flat:
            existing_names_lower.discard(name.lower())
        existing_names_lower.add(new_name.lower())
        if chash:
            seen_hashes.add(chash)
        if kind == "Video":
            stats["renamed_videos"] += 1
        else:
            stats["renamed_images"] += 1
        ops_done += 1

    mode = "DRY_RUN" if dry_run else "LIVE"
    log_safe(
        f"Done [{mode}] scanned={stats['scanned']} "
        f"renamed_images={stats['renamed_images']} "
        f"renamed_videos={stats['renamed_videos']} "
        f"desktop_captures_moved={stats['desktop_captures_moved']} "
        f"moved_non_camera={stats['moved_non_camera']} "
        f"duplicates_moved={stats['duplicates_moved']} "
        f"skipped={stats['skipped_already_named']} "
        f"errors={stats['errors']}"
    )
    return 0 if stats["errors"] == 0 else 2


if __name__ == "__main__":
    try:
        sys.exit(run())
    except Exception as exc:
        log_safe(f"Fatal ({type(exc).__name__}).")
        sys.exit(1)
