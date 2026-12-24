#!/usr/bin/env python3
# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""
Streamlined OSS CAD Corpus CLI for LeanQbe's Verified Exact B-Rep Suite.

Manages curated, pinned open-source CAD models across all three adapter targets:
  - SolveSpace (`.slvs`)
  - Dune 3D    (`.d3ddoc`)
  - FreeCAD    (`.FCStd`)

Zero third-party CAD binaries or archives are stored in git; models are fetched
reproducibly by exact 40-hex commit SHA and verified by SHA-256 into
`/tmp/leanqbe_oss_cad_corpus/` (override via `--cache-dir`).

Subcommands:
  list      Pretty table of curated models (filter by --app, --license, --tier)
  fetch     Download & SHA-256-verify pinned models into the cache directory
  inspect   Run static inspection on a local CAD file or GitHub/GitLab URL
  add       1-command onboarding: resolve commit SHA, fetch, inspect, check
            bounds, optionally probe live, and update oss_cad_corpus.json
  run       Execute fetched models live through SolveSpace, Zero-OCCT Dune 3D,
            and FreeCAD 1.1.3 (+ verified B-Rep adapter), writing JSON/Markdown
  validate  Offline CI self-test verifying manifest schema and synthetic fixtures
"""

from __future__ import annotations

import argparse
import contextlib
import hashlib
import io
import json
import os
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import time
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
import zipfile
from pathlib import Path
from typing import Any

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import cad_inspect  # noqa: E402

DEFAULT_MANIFEST = SCRIPT_DIR / "oss_cad_corpus.json"
DEFAULT_CACHE_DIR = Path("/tmp/leanqbe_oss_cad_corpus")
HEX40_RE = re.compile(r"^[0-9a-f]{40}$")
HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
ID_RE = re.compile(r"^[a-z0-9][a-z0-9_-]{2,80}$")
SPDX_TOKEN_RE = re.compile(
    r"^(?:[A-Za-z0-9][A-Za-z0-9.+-]*|LicenseRef-[A-Za-z0-9.-]+)"
    r"(?:\s+(?:AND|OR|WITH)\s+(?:[A-Za-z0-9][A-Za-z0-9.+-]*|LicenseRef-[A-Za-z0-9.-]+))*$"
)
VALID_APPS = ("solvespace", "dune3d", "freecad")
VALID_TIERS = ("small", "modest", "medium", "large")
VALID_STATUSES = (
    "PASS",
    "PARTIAL_FALLBACK",
    "PARTIAL_VERIFIED",
    "FAIL_CLOSED",
    "STOCK_OK_ADAPTER_GAP",
    "TIMEOUT",
    "ERROR",
    "PENDING_BASELINE",
)

ALLOWED_REMOTE_HOSTS = frozenset(
    {
        "raw.githubusercontent.com",
        "gitlab.com",
        "github.com",
        "api.github.com",
    }
)
ALLOWED_CAD_SUFFIXES: dict[str, tuple[str, ...]] = {
    "solvespace": (".slvs",),
    "dune3d": (".d3ddoc",),
    "freecad": (".fcstd",),
}
REPO_SEG_RE = re.compile(r"^[A-Za-z0-9._-]+$")
URL_SCHEME_RE = re.compile(r"^[A-Za-z][A-Za-z0-9+.-]*://")

USER_AGENT = "leanqbe-oss-cad-corpus/1.0"
DOWNLOAD_CHUNK_BYTES = 64 * 1024
MAX_API_JSON_BYTES = 2 * 1024 * 1024


# ---------------------------------------------------------------------------
# Security & atomic I/O helpers (P0-1 / P1-1 / P2-1 / P2-3)
# ---------------------------------------------------------------------------


def _has_control_chars(s: str) -> bool:
    return any(ord(ch) < 0x20 or ord(ch) == 0x7F for ch in s)


def _validate_remote_url(url: str) -> urllib.parse.ParseResult:
    """Enforce https-only scheme and strict host allowlist (SSRF / file:// guard)."""
    if not isinstance(url, str) or not url or _has_control_chars(url):
        raise ValueError(f"Invalid or control-char URL rejected: {url!r}")
    parsed = urllib.parse.urlparse(url)
    if parsed.scheme.lower() != "https":
        raise ValueError(f"Forbidden URL scheme '{parsed.scheme}' (only https:// allowed): {url}")
    if parsed.username is not None or parsed.password is not None:
        raise ValueError(f"Credentials in URL are forbidden: {url}")
    host = (parsed.hostname or "").lower()
    if host not in ALLOWED_REMOTE_HOSTS:
        raise ValueError(f"Host '{host}' not in allowlist {sorted(ALLOWED_REMOTE_HOSTS)}: {url}")
    if parsed.port not in (None, 443):
        raise ValueError(f"Non-443 port '{parsed.port}' is forbidden: {url}")
    return parsed


class _SafeRedirectHandler(urllib.request.HTTPRedirectHandler):
    """Redirect handler that re-validates every hop against HTTPS + host allowlist."""

    max_redirections = 5

    def redirect_request(
        self,
        req: urllib.request.Request,
        fp: Any,
        code: int,
        msg: str,
        headers: Any,
        newurl: str,
    ) -> urllib.request.Request | None:
        resolved = urllib.parse.urljoin(req.full_url, newurl)
        _validate_remote_url(resolved)
        return super().redirect_request(req, fp, code, msg, headers, resolved)


def _build_safe_https_opener() -> urllib.request.OpenerDirector:
    """Build an OpenerDirector with ONLY HTTPS + SafeRedirect (no file:// or http://)."""
    opener = urllib.request.OpenerDirector()
    opener.add_handler(urllib.request.HTTPSHandler())
    opener.add_handler(_SafeRedirectHandler())
    opener.add_handler(urllib.request.HTTPErrorProcessor())
    opener.add_handler(urllib.request.HTTPDefaultErrorHandler())
    return opener


def _atomic_write_bytes(dst: Path, data: bytes) -> None:
    """Atomically write bytes via NamedTemporaryFile + fsync + os.replace."""
    dst.parent.mkdir(parents=True, exist_ok=True)
    tmp_path: Path | None = None
    try:
        with tempfile.NamedTemporaryFile(
            mode="wb",
            dir=str(dst.parent),
            prefix=f".{dst.name}.",
            suffix=".tmp",
            delete=False,
        ) as tf:
            tmp_path = Path(tf.name)
            tf.write(data)
            tf.flush()
            os.fsync(tf.fileno())
        os.replace(tmp_path, dst)
        tmp_path = None
    finally:
        if tmp_path is not None and tmp_path.exists():
            try:
                tmp_path.unlink()
            except OSError:
                pass


def _safe_contained_path(base: Path, *rel_parts: str) -> Path:
    """Build a path strictly contained under `base`, rejecting traversal or absolute parts."""
    for part in rel_parts:
        if (
            not part
            or _has_control_chars(part)
            or "/" in part
            or "\\" in part
            or part in (".", "..")
        ):
            raise ValueError(f"Unsafe path component rejected: {part!r}")
    base_resolved = base.resolve()
    candidate = base_resolved.joinpath(*rel_parts).resolve()
    if not candidate.is_relative_to(base_resolved) or candidate == base_resolved:
        raise ValueError(f"Path traversal escaped base directory {base_resolved}: {candidate}")
    return candidate


def _validate_repo_rel_path(rel_path: str) -> list[str]:
    """Validate a repo-relative path and return its sanitized segments."""
    if not rel_path or rel_path.startswith("/") or "\\" in rel_path or _has_control_chars(rel_path):
        raise ValueError(f"Unsafe repo-relative path: {rel_path!r}")
    raw_segs = rel_path.split("/")
    for seg in raw_segs:
        if (
            not seg
            or seg in (".", "..")
            or "\\" in seg
            or "?" in seg
            or "#" in seg
            or _has_control_chars(seg)
        ):
            raise ValueError(f"Unsafe path segment {seg!r} in '{rel_path}'")
    return raw_segs


def _is_owned_by_uid_if_tmp(path: Path) -> bool:
    """Verify fallback paths under /tmp are owned by the current user (UID check)."""
    try:
        resolved = path.resolve()
        if not resolved.exists():
            return False
        tmp_root = Path("/tmp").resolve()
        if resolved.is_relative_to(tmp_root):
            uid = os.getuid()
            if resolved.stat().st_uid != uid:
                return False
            # Also check the immediate /tmp/<top> directory owner.
            rel_parts = resolved.relative_to(tmp_root).parts
            if rel_parts:
                top_dir = tmp_root / rel_parts[0]
                if top_dir.stat().st_uid != uid:
                    return False
        return True
    except OSError:
        return False


# ---------------------------------------------------------------------------
# Manifest loading / saving / URL parsing
# ---------------------------------------------------------------------------


def load_manifest(path: Path = DEFAULT_MANIFEST) -> dict[str, Any]:
    return json.loads(path.read_text(encoding="utf-8"))


def save_manifest(manifest: dict[str, Any], path: Path = DEFAULT_MANIFEST) -> None:
    app_order = {a: i for i, a in enumerate(VALID_APPS)}
    manifest["models"] = sorted(
        manifest["models"], key=lambda m: (app_order.get(m["app"], 99), m["id"])
    )
    payload = (json.dumps(manifest, indent=2) + "\n").encode("utf-8")
    _atomic_write_bytes(path, payload)


def _validate_repo_segment(seg: str, label: str) -> str:
    if not seg or seg in (".", "..") or not REPO_SEG_RE.match(seg):
        raise ValueError(f"Invalid {label} segment in URL: {seg!r}")
    return seg


def _validate_git_ref(ref: str) -> str:
    if (
        not ref
        or ref.startswith("-")
        or _has_control_chars(ref)
        or any(ch.isspace() for ch in ref)
        or ".." in ref
        or "\\" in ref
        or "?" in ref
        or "#" in ref
    ):
        raise ValueError(f"Invalid git ref rejected: {ref!r}")
    return ref


def parse_remote_cad_url(url: str) -> dict[str, str]:
    """Parse an HTTPS GitHub/GitLab blob or raw URL into validated repo/ref/path parts."""
    parsed = _validate_remote_url(url)
    if parsed.query or parsed.fragment:
        raise ValueError(f"Query string or fragment not allowed in CAD URL: {url}")
    host = (parsed.hostname or "").lower()

    raw_parts = [s for s in parsed.path.split("/") if s]
    segs: list[str] = []
    for raw_seg in raw_parts:
        unq = urllib.parse.unquote(raw_seg)
        if (
            not unq
            or unq in (".", "..")
            or "/" in unq
            or "\\" in unq
            or "?" in unq
            or "#" in unq
            or _has_control_chars(unq)
        ):
            raise ValueError(f"Unsafe segment {unq!r} in remote URL: {url}")
        segs.append(unq)

    if host == "github.com" and len(segs) >= 5 and segs[2] in ("blob", "raw"):
        owner = _validate_repo_segment(segs[0], "owner")
        repo_name = _validate_repo_segment(segs[1], "repo")
        ref = _validate_git_ref(segs[3])
        rel_path = "/".join(segs[4:])
        _validate_repo_rel_path(rel_path)
        return {
            "forge": "github",
            "repo": f"{owner}/{repo_name}",
            "repo_url": f"https://github.com/{owner}/{repo_name}",
            "git_url": f"https://github.com/{owner}/{repo_name}.git",
            "ref": ref,
            "path": rel_path,
        }

    if host == "raw.githubusercontent.com" and len(segs) >= 4:
        owner = _validate_repo_segment(segs[0], "owner")
        repo_name = _validate_repo_segment(segs[1], "repo")
        ref = _validate_git_ref(segs[2])
        rel_path = "/".join(segs[3:])
        _validate_repo_rel_path(rel_path)
        return {
            "forge": "github",
            "repo": f"{owner}/{repo_name}",
            "repo_url": f"https://github.com/{owner}/{repo_name}",
            "git_url": f"https://github.com/{owner}/{repo_name}.git",
            "ref": ref,
            "path": rel_path,
        }

    if host == "gitlab.com" and "-" in segs:
        dash = segs.index("-")
        if dash >= 2 and dash + 3 < len(segs) and segs[dash + 1] in ("blob", "raw"):
            repo_parts = [_validate_repo_segment(s, "gitlab namespace") for s in segs[:dash]]
            repo = "/".join(repo_parts)
            ref = _validate_git_ref(segs[dash + 2])
            rel_path = "/".join(segs[dash + 3 :])
            _validate_repo_rel_path(rel_path)
            return {
                "forge": "gitlab",
                "repo": repo,
                "repo_url": f"https://gitlab.com/{repo}",
                "git_url": f"https://gitlab.com/{repo}.git",
                "ref": ref,
                "path": rel_path,
            }

    raise ValueError(
        f"Unsupported remote URL (expected HTTPS GitHub blob/raw or GitLab blob/raw): {url}"
    )


def build_pinned_raw_url(forge: str, repo: str, commit: str, rel_path: str) -> str:
    if not HEX40_RE.match(commit):
        raise ValueError(f"commit must be 40-hex SHA, got {commit!r}")
    segs = _validate_repo_rel_path(rel_path)
    quoted = "/".join(urllib.parse.quote(seg, safe="") for seg in segs)
    if forge == "github":
        url = f"https://raw.githubusercontent.com/{repo}/{commit}/{quoted}"
    elif forge == "gitlab":
        url = f"https://gitlab.com/{repo}/-/raw/{commit}/{quoted}"
    else:
        raise ValueError(f"Unsupported forge: {forge}")
    _validate_remote_url(url)
    return url


def resolve_commit_sha(git_url: str, ref: str, forge: str, repo: str) -> str:
    """Resolve branch/tag ref to a 40-hex commit SHA using git ls-remote (no API quota)."""
    _validate_remote_url(git_url)
    _validate_git_ref(ref)
    if HEX40_RE.match(ref):
        return ref
    env = dict(os.environ, GIT_TERMINAL_PROMPT="0")
    candidates = [f"refs/heads/{ref}", f"refs/tags/{ref}^{{}}", f"refs/tags/{ref}", ref]
    try:
        out = subprocess.check_output(
            ["git", "ls-remote", "--", git_url, *candidates],
            text=True,
            stderr=subprocess.DEVNULL,
            timeout=20,
            env=env,
        )
        for line in out.splitlines():
            parts = line.split()
            if parts and HEX40_RE.match(parts[0]):
                return parts[0]
    except (subprocess.SubprocessError, OSError):
        pass

    if forge == "github":
        api_url = f"https://api.github.com/repos/{repo}/commits/{urllib.parse.quote(ref, safe='')}"
        raw = download_bytes(
            api_url,
            timeout=20,
            max_bytes=MAX_API_JSON_BYTES,
            extra_headers={"Accept": "application/vnd.github+json"},
        )
        data = json.loads(raw.decode("utf-8"))
        sha = data.get("sha", "")
        if HEX40_RE.match(sha):
            return sha

    raise RuntimeError(f"Could not resolve ref '{ref}' on {git_url} to a 40-hex commit SHA")


def detect_github_license(repo: str) -> tuple[str, str]:
    """Best-effort SPDX license lookup via public GitHub API."""
    api_url = f"https://api.github.com/repos/{repo}"
    try:
        raw = download_bytes(
            api_url,
            timeout=15,
            max_bytes=MAX_API_JSON_BYTES,
            extra_headers={"Accept": "application/vnd.github+json"},
        )
        data = json.loads(raw.decode("utf-8"))
        lic = data.get("license") or {}
        spdx = lic.get("spdx_id")
        if spdx and spdx not in ("NOASSERTION", "NONE"):
            return str(spdx), "LICENSE"
    except Exception:
        pass
    return "UNKNOWN", "UNSPECIFIED"


def download_bytes(
    url: str,
    timeout: int = 30,
    max_bytes: int = cad_inspect.DEFAULT_MAX_BYTES,
    extra_headers: dict[str, str] | None = None,
    opener: urllib.request.OpenerDirector | None = None,
) -> bytes:
    """Download bytes from an allowlisted HTTPS URL with redirect guard & bounded streaming."""
    _validate_remote_url(url)
    if max_bytes <= 0:
        raise ValueError(f"max_bytes must be positive, got {max_bytes}")
    headers = {"User-Agent": USER_AGENT}
    if extra_headers:
        headers.update(extra_headers)
    req = urllib.request.Request(url, headers=headers)
    active_opener = opener if opener is not None else _build_safe_https_opener()
    with active_opener.open(req, timeout=timeout) as resp:
        final_url = resp.geturl() if hasattr(resp, "geturl") else url
        if final_url:
            _validate_remote_url(final_url)
        cl = resp.headers.get("Content-Length") if getattr(resp, "headers", None) else None
        if cl is not None and cl.strip().isdigit() and int(cl.strip()) > max_bytes:
            raise ValueError(
                f"Remote Content-Length {cl.strip()} B exceeds max_bytes={max_bytes} B: {url}"
            )
        buf = bytearray()
        while True:
            remaining = (max_bytes + 1) - len(buf)
            chunk = resp.read(min(DOWNLOAD_CHUNK_BYTES, remaining))
            if not chunk:
                break
            buf.extend(chunk)
            if len(buf) > max_bytes:
                raise ValueError(
                    f"Remote response exceeded max_bytes={max_bytes} B while streaming: {url}"
                )
        return bytes(buf)


def cached_model_path(entry: dict[str, Any], cache_dir: Path) -> Path:
    """Return a strictly contained cache file path for a validated manifest entry."""
    entry_id = str(entry.get("id", ""))
    app = str(entry.get("app", ""))
    rel_path = str(entry.get("path", ""))
    if not ID_RE.match(entry_id):
        raise ValueError(f"Unsafe model id rejected for cache path: {entry_id!r}")
    if app not in VALID_APPS:
        raise ValueError(f"Invalid app rejected for cache path: {app!r}")
    _validate_repo_rel_path(rel_path)
    ext = Path(rel_path).suffix
    if ext.lower() not in ALLOWED_CAD_SUFFIXES[app]:
        raise ValueError(
            f"Suffix '{ext}' does not match allowed suffixes {ALLOWED_CAD_SUFFIXES[app]} for app '{app}'"
        )
    return _safe_contained_path(cache_dir / "cache", app, f"{entry_id}{ext}")


def _verify_cached_file(path: Path, entry: dict[str, Any]) -> tuple[bool, str]:
    """Verify an existing cached CAD file matches manifest size_bytes and sha256."""
    if not path.is_file():
        return False, "not fetched"
    expected_size = int(entry["size_bytes"])
    expected_sha = str(entry["sha256"])
    actual_size = path.stat().st_size
    if actual_size != expected_size:
        return False, f"cached size mismatch: expected {expected_size} B, got {actual_size} B"
    actual_sha = hashlib.sha256(path.read_bytes()).hexdigest()
    if actual_sha != expected_sha:
        return False, f"cached SHA-256 mismatch: expected {expected_sha}, got {actual_sha}"
    return True, "ok"


def fetch_entry(
    entry: dict[str, Any],
    cache_dir: Path,
    force: bool = False,
    max_bytes: int = cad_inspect.DEFAULT_MAX_BYTES,
) -> Path:
    """Download one pinned manifest entry with HTTPS allowlist, SHA-256, and atomic write."""
    dst = cached_model_path(entry, cache_dir)
    expected_sha = str(entry["sha256"])
    expected_size = int(entry["size_bytes"])
    if not force:
        ok, _reason = _verify_cached_file(dst, entry)
        if ok:
            return dst
    raw_url = str(entry["raw_url"])
    _validate_remote_url(raw_url)
    raw = download_bytes(raw_url, max_bytes=max(max_bytes, expected_size))
    actual = hashlib.sha256(raw).hexdigest()
    if actual != expected_sha:
        raise RuntimeError(
            f"SHA-256 mismatch for {entry['id']}: expected {expected_sha}, got {actual}"
        )
    if len(raw) != expected_size:
        raise RuntimeError(
            f"Size mismatch for {entry['id']}: expected {expected_size}, got {len(raw)}"
        )
    _atomic_write_bytes(dst, raw)
    return dst


def filter_models(
    models: list[dict[str, Any]],
    app: str | None = None,
    ids: list[str] | None = None,
    lic: str | None = None,
    tier: str | None = None,
) -> list[dict[str, Any]]:
    out = models
    if app and app != "all":
        out = [m for m in out if m["app"] == app]
    if ids:
        wanted = set(ids)
        out = [m for m in out if m["id"] in wanted]
    if lic:
        needle = lic.lower()
        out = [m for m in out if needle in m["license"].lower()]
    if tier:
        out = [m for m in out if m["metrics"]["complexity_tier"] == tier]
    return out


# ---------------------------------------------------------------------------
# Subcommand: list / fetch / inspect / add
# ---------------------------------------------------------------------------


def cmd_list(args: argparse.Namespace) -> int:
    manifest = load_manifest(Path(args.manifest))
    models = filter_models(
        manifest["models"],
        app=args.app,
        ids=args.id,
        lic=args.license,
        tier=args.tier,
    )
    if args.json:
        print(json.dumps(models, indent=2))
        return 0

    hdr = (
        f"{'ID':38s} {'APP':10s} {'LIC':16s} {'TIER':6s} "
        f"{'FEAT':>4s} {'SIZE':>8s} {'STATUS':20s} {'REPO'}"
    )
    print(hdr)
    print("-" * len(hdr))
    for m in models:
        met = m["metrics"]
        sz = f"{m['size_bytes'] / 1024.0:6.1f}K"
        print(
            f"{m['id']:38s} {m['app']:10s} {m['license'][:16]:16s} "
            f"{met['complexity_tier']:6s} {met['feature_count']:4d} {sz:>8s} "
            f"{m.get('expected_status', '?')[:20]:20s} {m['repo']}"
        )
    by_app = {a: sum(1 for m in models if m["app"] == a) for a in VALID_APPS}
    print(f"\nTotal: {len(models)} models ({by_app})")
    return 0


def cmd_fetch(args: argparse.Namespace) -> int:
    manifest = load_manifest(Path(args.manifest))
    errs = validate_manifest_data(manifest, check_min_counts=False)
    if errs:
        raise SystemExit(
            "REJECTED: manifest failed security/schema validation:\n  - "
            + "\n  - ".join(errs[:10])
        )
    models = filter_models(manifest["models"], app=args.app, ids=args.id)
    cache_dir = Path(args.cache_dir)
    max_bytes = int(manifest.get("max_model_bytes", cad_inspect.DEFAULT_MAX_BYTES))
    ok = 0
    for m in models:
        p = fetch_entry(m, cache_dir, force=args.force, max_bytes=max_bytes)
        ok += 1
        print(f"  [OK] {m['id']:38s} -> {p} ({m['size_bytes']} B, sha256={m['sha256'][:12]})")
    print(f"Fetched & verified {ok}/{len(models)} models in {cache_dir / 'cache'}")
    return 0


def cmd_inspect(args: argparse.Namespace) -> int:
    target = args.target
    if URL_SCHEME_RE.match(target):
        parsed = parse_remote_cad_url(target)
        sha = resolve_commit_sha(
            parsed["git_url"], parsed["ref"], parsed["forge"], parsed["repo"]
        )
        raw_url = build_pinned_raw_url(
            parsed["forge"], parsed["repo"], sha, parsed["path"]
        )
        raw = download_bytes(raw_url)
        app = args.app or cad_inspect.detect_app_from_path(parsed["path"])
        info = cad_inspect.inspect_bytes(raw, app)
        info["resolved_commit"] = sha
        info["raw_url"] = raw_url
    else:
        info = cad_inspect.inspect_file(target, app=args.app)

    if args.json:
        print(json.dumps(info, indent=2))
        return 0

    print(f"Target: {target} ({info['app']})")
    print(
        f"  size={info['size_bytes']} B  tier={info['complexity_tier']}  "
        f"features={info['feature_count']}  solid_ops={info['solid_op_count']}  "
        f"sketches={info['sketch_count']}  entities={info['entity_count']}  "
        f"constraints={info['constraint_count']}"
    )
    print(f"  sha256={info['sha256']}")
    print(f"  op_histogram={info['op_histogram']}")
    print(
        f"  static_compat={info['static_compat']}  "
        f"external_refs={info['has_external_refs']}"
    )
    if info.get("unsupported_ops"):
        print(f"  adapter_gaps={info['unsupported_ops']}")
    return 0


def _slugify_id(app: str, repo: str, rel_path: str) -> str:
    pfx = {"solvespace": "slvs", "dune3d": "d3d", "freecad": "fc"}[app]
    owner = repo.split("/")[0].lower()
    stem = Path(rel_path).stem.lower()
    raw = f"{pfx}_{owner}_{stem}"
    slug = re.sub(r"[^a-z0-9]+", "_", raw).strip("_")
    return slug[:60]


def cmd_add(args: argparse.Namespace) -> int:
    manifest_path = Path(args.manifest)
    manifest = load_manifest(manifest_path)
    cache_dir = Path(args.cache_dir)

    parsed = parse_remote_cad_url(args.url)
    app = args.app or cad_inspect.detect_app_from_path(parsed["path"])
    entry_id = args.id or _slugify_id(app, parsed["repo"], parsed["path"])
    if not ID_RE.match(entry_id):
        raise SystemExit(f"REJECTED: invalid model id '{entry_id}'")

    # Check duplicate ID BEFORE downloading or writing anything to disk (P1-1).
    existing_idx = next(
        (i for i, m in enumerate(manifest["models"]) if m["id"] == entry_id), None
    )
    if existing_idx is not None and not args.update and not args.dry_run:
        raise SystemExit(
            f"REJECTED: model id '{entry_id}' already exists (pass --update to overwrite)"
        )

    if args.local_file:
        # Offline / test path: inspect a local file paired with a pinned URL
        sha = (
            parsed["ref"]
            if HEX40_RE.match(parsed["ref"])
            else resolve_commit_sha(
                parsed["git_url"], parsed["ref"], parsed["forge"], parsed["repo"]
            )
        )
        raw_url = build_pinned_raw_url(
            parsed["forge"], parsed["repo"], sha, parsed["path"]
        )
        local_src = Path(args.local_file)
        if local_src.stat().st_size > args.max_bytes:
            raise SystemExit(
                f"REJECTED: file size {local_src.stat().st_size} B exceeds --max-bytes={args.max_bytes} B"
            )
        raw = local_src.read_bytes()
    else:
        sha = resolve_commit_sha(
            parsed["git_url"], parsed["ref"], parsed["forge"], parsed["repo"]
        )
        raw_url = build_pinned_raw_url(
            parsed["forge"], parsed["repo"], sha, parsed["path"]
        )
        raw = download_bytes(raw_url, max_bytes=args.max_bytes)

    if len(raw) > args.max_bytes:
        raise SystemExit(
            f"REJECTED: file size {len(raw)} B exceeds --max-bytes={args.max_bytes} B"
        )

    info = cad_inspect.inspect_bytes(raw, app)
    if int(info.get("feature_count", 0)) < 1 or not info.get("op_histogram"):
        raise SystemExit(
            f"REJECTED: model '{entry_id}' contains 0 features/operations"
        )
    if info["complexity_tier"] == "large" and not args.allow_large:
        raise SystemExit(
            f"REJECTED: complexity_tier='large' (features={info['feature_count']}, "
            f"size={len(raw)} B); pass --allow-large to override"
        )

    lic = args.license
    lic_src = args.license_source
    if not lic:
        if parsed["forge"] == "github" and not args.local_file:
            lic, auto_src = detect_github_license(parsed["repo"])
            lic_src = lic_src or auto_src
        else:
            lic = "UNKNOWN"
            lic_src = lic_src or "UNSPECIFIED"
    else:
        lic_src = lic_src or "LICENSE"

    if lic == "UNKNOWN" or not SPDX_TOKEN_RE.match(lic):
        raise SystemExit(
            f"REJECTED: explicit valid SPDX --license required (got '{lic}')"
        )

    entry: dict[str, Any] = {
        "id": entry_id,
        "app": app,
        "name": args.name or f"{parsed['repo']} {Path(parsed['path']).stem}",
        "category": args.category or "mechanical",
        "repo": parsed["repo"],
        "repo_url": parsed["repo_url"],
        "author": args.author or parsed["repo"].split("/")[0],
        "license": lic,
        "license_source": lic_src,
        "commit": sha,
        "path": parsed["path"],
        "raw_url": raw_url,
        "sha256": info["sha256"],
        "size_bytes": info["size_bytes"],
        "metrics": {
            "feature_count": info["feature_count"],
            "group_count": info["group_count"],
            "solid_op_count": info["solid_op_count"],
            "sketch_count": info["sketch_count"],
            "entity_count": info["entity_count"],
            "constraint_count": info["constraint_count"],
            "op_histogram": info["op_histogram"],
            "complexity_tier": info["complexity_tier"],
            "has_external_refs": info["has_external_refs"],
            "unsupported_ops": info["unsupported_ops"],
            "static_compat": info["static_compat"],
        },
        "expected_status": args.expected_status or "PENDING_BASELINE",
        "notes": args.notes or f"Onboarded via oss_corpus.py add ({info['static_compat']}).",
    }

    # Validate candidate entry / manifest before mutating cache or manifest (P2-2).
    candidate_models = list(manifest["models"])
    if existing_idx is not None:
        candidate_models[existing_idx] = entry
    else:
        candidate_models.append(entry)
    candidate_manifest = dict(manifest, models=candidate_models)
    val_errs = validate_manifest_data(candidate_manifest, check_min_counts=False)
    if val_errs:
        raise SystemExit(
            "REJECTED: candidate manifest entry failed validation:\n  - "
            + "\n  - ".join(val_errs[:10])
        )

    if args.dry_run:
        if args.probe:
            # Never touch cache_dir during --dry-run (P1-1).
            with tempfile.TemporaryDirectory(prefix="oss_corpus_dryrun_") as td:
                tmp_cache = Path(td)
                tmp_model = cached_model_path(entry, tmp_cache)
                _atomic_write_bytes(tmp_model, raw)
                probe_res = run_single_model(entry, tmp_model, tmp_cache, timeout=args.timeout)
                entry["expected_status"] = probe_res["status"]
        print(json.dumps(entry, indent=2))
        return 0

    # Cache the downloaded bytes atomically only after all gates pass.
    local_dst = cached_model_path(entry, cache_dir)
    _atomic_write_bytes(local_dst, raw)

    if args.probe:
        probe_res = run_single_model(entry, local_dst, cache_dir, timeout=args.timeout)
        entry["expected_status"] = probe_res["status"]
        print(
            f"Live probe result: status={probe_res['status']} "
            f"elapsed_ms={probe_res.get('elapsed_ms')}"
        )

    if existing_idx is not None:
        manifest["models"][existing_idx] = entry
    else:
        manifest["models"].append(entry)

    post_errs = validate_manifest_data(manifest, check_min_counts=False)
    if post_errs:
        raise SystemExit(
            "REJECTED: updated manifest failed validation:\n  - "
            + "\n  - ".join(post_errs[:10])
        )

    save_manifest(manifest, manifest_path)
    print(
        f"Added '{entry_id}' ({app}, {info['feature_count']} features, "
        f"{info['size_bytes']} B, {lic}) -> {manifest_path}"
    )
    return 0


# ---------------------------------------------------------------------------
# Live runners (SolveSpace, Zero-OCCT Dune 3D, FreeCAD 1.1.3)
# ---------------------------------------------------------------------------


def _find_solvespace_bins() -> tuple[Path | None, Path | None]:
    candidates: list[tuple[Path, bool]] = []
    if os.environ.get("SOLVESPACE_BIN_DIR"):
        candidates.append((Path(os.environ["SOLVESPACE_BIN_DIR"]), False))
    candidates.extend(
        [
            (Path("/tmp/leanqbe_solvespace_build/solvespace_src/build/bin"), True),
            (Path("/tmp/phase4d_slvs2_hook/solvespace_build/solvespace_src/build/bin"), True),
        ]
    )
    cli = None
    worker = None
    for d, check_uid in candidates:
        if check_uid and not _is_owned_by_uid_if_tmp(d):
            continue
        if cli is None and (d / "solvespace-cli").is_file():
            cli = d / "solvespace-cli"
        if worker is None and (d / "slvs_studio_worker").is_file():
            worker = d / "slvs_studio_worker"
    return cli, worker


def _find_dune3d_build_dir() -> Path | None:
    candidates: list[tuple[Path, bool]] = []
    if os.environ.get("DUNE3D_BUILD_DIR"):
        p = Path(os.environ["DUNE3D_BUILD_DIR"])
        candidates.extend([(p / "dune3d_src" / "build", False), (p, False)])
    candidates.extend(
        [
            (Path("/tmp/leanqbe_dune3d_build/dune3d_src/build"), True),
            (Path("/tmp/phase4d_slvs2_hook/dune3d/dune3d_src/build"), True),
            (Path("/tmp/phase4b_dune3d/dune3d_src/build"), True),
        ]
    )
    for d, check_uid in candidates:
        if check_uid and not _is_owned_by_uid_if_tmp(d):
            continue
        if (d / "build.ninja").is_file() and (d / "dune3d_verified_doc_test.p").is_dir():
            return d
    return None


def _ensure_dune3d_corpus_runner(cache_dir: Path) -> Path | None:
    """Compile dune3d_corpus_runner.cpp atomically against an existing Zero-OCCT Dune 3D build."""
    build_dir = _find_dune3d_build_dir()
    if build_dir is None:
        return None
    src = SCRIPT_DIR / "dune3d_corpus_runner.cpp"
    bin_dir = cache_dir / "bin"
    bin_dir.mkdir(parents=True, exist_ok=True)
    out_bin = bin_dir / "dune3d_corpus_runner"

    cc_path = build_dir / "compile_commands.json"
    ninja_path = build_dir / "build.ninja"
    if not cc_path.is_file() or not ninja_path.is_file():
        return None

    # Extract link inputs + LINK_ARGS from build.ninja for dune3d_verified_doc_test.
    ninja_lines = ninja_path.read_text(encoding="utf-8").splitlines()
    link_inputs: list[str] = []
    link_args: list[str] = []
    for idx, line in enumerate(ninja_lines):
        if line.startswith("build dune3d_verified_doc_test: cpp_LINKER "):
            rest = line.split("cpp_LINKER ", 1)[1].split(" | ", 1)[0]
            link_inputs = [
                tok
                for tok in shlex.split(rest)
                if "dune3d_verified_doc_test.cpp.o" not in tok
            ]
            for j in range(idx + 1, min(idx + 10, len(ninja_lines))):
                if ninja_lines[j].startswith(" LINK_ARGS = "):
                    link_args = shlex.split(ninja_lines[j].split("LINK_ARGS = ", 1)[1])
                    break
            break
    if not link_inputs:
        return None

    # Rebuild if runner is missing OR older than source OR older than any linked build object.
    newest_dep_mtime = src.stat().st_mtime
    for inp in link_inputs:
        p = Path(inp) if os.path.isabs(inp) else (build_dir / inp)
        if p.is_file():
            newest_dep_mtime = max(newest_dep_mtime, p.stat().st_mtime)
    doc_test_bin = build_dir / "dune3d_verified_doc_test"
    if doc_test_bin.is_file():
        newest_dep_mtime = max(newest_dep_mtime, doc_test_bin.stat().st_mtime)

    if out_bin.is_file() and out_bin.stat().st_mtime >= newest_dep_mtime:
        return out_bin

    cc = json.loads(cc_path.read_text(encoding="utf-8"))
    compile_cmd = None
    for item in cc:
        if "dune3d_verified_doc_test.cpp" in item.get("file", ""):
            compile_cmd = shlex.split(item["command"])
            break
    if not compile_cmd:
        return None

    filtered_cc: list[str] = []
    skip_next = False
    for tok in compile_cmd:
        if skip_next:
            skip_next = False
            continue
        if tok in ("-o", "-c", "-MF", "-MQ", "-MT"):
            skip_next = True
            continue
        if tok in ("-MD", "-MMD") or tok.endswith("dune3d_verified_doc_test.cpp"):
            continue
        filtered_cc.append(tok)

    tmp_obj: Path | None = None
    tmp_bin: Path | None = None
    try:
        with tempfile.NamedTemporaryFile(
            dir=str(bin_dir), prefix=".dune3d_runner_", suffix=".o", delete=False
        ) as tf_o:
            tmp_obj = Path(tf_o.name)
        with tempfile.NamedTemporaryFile(
            dir=str(bin_dir), prefix=".dune3d_runner_", suffix=".bin", delete=False
        ) as tf_b:
            tmp_bin = Path(tf_b.name)

        res = subprocess.run(
            [*filtered_cc, "-c", str(src), "-o", str(tmp_obj)],
            cwd=str(build_dir),
            capture_output=True,
            text=True,
            timeout=60,
        )
        if res.returncode != 0:
            raise RuntimeError(f"Failed to compile dune3d_corpus_runner.cpp:\n{res.stderr}")

        link_cmd = [
            compile_cmd[0],
            "-o",
            str(tmp_bin),
            str(tmp_obj),
            *link_inputs,
            *link_args,
        ]
        res2 = subprocess.run(
            link_cmd, cwd=str(build_dir), capture_output=True, text=True, timeout=60
        )
        if res2.returncode != 0:
            raise RuntimeError(f"Failed to link dune3d_corpus_runner:\n{res2.stderr}")

        os.chmod(tmp_bin, 0o755)
        os.replace(tmp_bin, out_bin)
        tmp_bin = None
        return out_bin
    finally:
        for p in (tmp_obj, tmp_bin):
            if p is not None and p.exists():
                try:
                    p.unlink()
                except OSError:
                    pass


def _find_freecad_tools(cache_dir: Path) -> tuple[str | None, Path | None]:
    fc_cmd = os.environ.get("FREECAD_CMD") or shutil.which("freecadcmd")
    so_candidates: list[tuple[Path, bool]] = []
    if os.environ.get("VERIFIED_BREP_FC_LIB"):
        so_candidates.append((Path(os.environ["VERIFIED_BREP_FC_LIB"]), False))
    so_candidates.extend(
        [
            (cache_dir / "freecad_build" / "libverified_brep_fc.so", False),
            (Path("/tmp/leanqbe_oss_cad_corpus/freecad_build/libverified_brep_fc.so"), True),
            (Path("/tmp/leanqbe_brep_freecad_build/libverified_brep_fc.so"), True),
        ]
    )
    so_path = None
    for p, check_uid in so_candidates:
        if check_uid and not _is_owned_by_uid_if_tmp(p):
            continue
        if p.is_file():
            so_path = p
            break
    return fc_cmd, so_path


def _run_freecad_probe(
    fc_cmd: str, cfg: dict[str, Any], cache_dir: Path, timeout: int
) -> dict[str, Any]:
    out_dir = cache_dir / "out" / "fc_json"
    out_dir.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(
        dir=str(out_dir), prefix="probe_", suffix=".json", delete=False
    ) as tf:
        out_json = Path(tf.name)
    cfg = dict(cfg, out_json=str(out_json))
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", OSS_CORPUS_FC_ARGS=json.dumps(cfg))
    try:
        proc = subprocess.run(
            [fc_cmd, str(SCRIPT_DIR / "freecad_corpus_probe.py")],
            capture_output=True,
            text=True,
            timeout=timeout,
            env=env,
        )
        if out_json.is_file() and out_json.stat().st_size > 0:
            return json.loads(out_json.read_text(encoding="utf-8"))
        for line in proc.stdout.splitlines():
            if line.startswith("OSS_CORPUS_JSON:"):
                return json.loads(line.split("OSS_CORPUS_JSON:", 1)[1])
        return {
            "ok": False,
            "error": f"freecadcmd rc={proc.returncode}",
            "stderr": proc.stderr[-400:],
        }
    except subprocess.TimeoutExpired:
        return {"ok": False, "timeout": True, "error": f"timeout>{timeout}s"}
    finally:
        if out_json.is_file():
            try:
                out_json.unlink()
            except OSError:
                pass


def run_solvespace_model(
    entry: dict[str, Any],
    model_path: Path,
    cache_dir: Path,
    timeout: int,
    strict_slvs2: bool = False,
) -> dict[str, Any]:
    entry_id = str(entry.get("id", ""))
    if not ID_RE.match(entry_id):
        raise ValueError(f"Unsafe model id rejected: {entry_id!r}")
    model_str = str(model_path)
    if "\n" in model_str or "\r" in model_str or "\x00" in model_str:
        raise ValueError(f"Control/newline character in model_path rejected: {model_str!r}")

    cli, worker = _find_solvespace_bins()
    if not cli and not worker:
        return {
            "id": entry_id,
            "app": "solvespace",
            "status": "ERROR",
            "error": "solvespace-cli / slvs_studio_worker not found (build adapters/solvespace/build_solvespace.sh)",
        }

    env = dict(os.environ, SOLVESPACE_VERIFIED_BREP="1")
    if strict_slvs2:
        env["LEANQBE_SLVS2_STRICT"] = "1"

    t0 = time.monotonic()
    worker_data: dict[str, Any] = {}
    if worker:
        try:
            proc = subprocess.run(
                [str(worker)],
                input=f"LOAD 1 {model_str}\nQUIT\n",
                capture_output=True,
                text=True,
                timeout=timeout,
                env=env,
            )
            for line in proc.stdout.splitlines():
                line = line.strip()
                if line.startswith("{") and line.endswith("}"):
                    parsed = json.loads(line)
                    if "eval_ms" in parsed or "error" in parsed:
                        worker_data = parsed
                        break
        except subprocess.TimeoutExpired:
            return {
                "id": entry_id,
                "app": "solvespace",
                "status": "TIMEOUT",
                "elapsed_ms": round((time.monotonic() - t0) * 1000.0, 2),
                "error": f"slvs_studio_worker timeout>{timeout}s",
            }

    step_out = _safe_contained_path(cache_dir / "out", "solvespace", f"{entry_id}.step")
    step_out.parent.mkdir(parents=True, exist_ok=True)
    if step_out.is_file():
        step_out.unlink()

    step_exported = False
    cli_rc = None
    cli_err = ""
    if cli:
        try:
            cproc = subprocess.run(
                [str(cli), "export-surfaces", "-o", str(step_out), str(model_path)],
                capture_output=True,
                text=True,
                timeout=timeout,
                env=env,
            )
            cli_rc = cproc.returncode
            step_exported = step_out.is_file() and step_out.stat().st_size > 200
            if not step_exported:
                cli_err = (cproc.stderr or cproc.stdout).strip()[-240:]
        except subprocess.TimeoutExpired:
            cli_err = f"export-surfaces timeout>{timeout}s"

    fc_cmd, _ = _find_freecad_tools(cache_dir)
    step_check: dict[str, Any] = {}
    if step_exported and fc_cmd:
        step_check = _run_freecad_probe(
            fc_cmd,
            {"mode": "verify-step", "step_path": str(step_out), "run_bop": True},
            cache_dir,
            timeout=timeout,
        )

    elapsed_ms = round((time.monotonic() - t0) * 1000.0, 2)
    groups = worker_data.get("groups", [])
    solid_groups = [
        g
        for g in groups
        if g.get("type") in ("EXTRUDE", "LATHE", "REVOLVE", "HELIX", "ROTATE", "TRANSLATE", "LINKED")
    ]
    n_verified = sum(1 for g in solid_groups if str(g.get("status", "")).startswith("VERIFIED"))
    n_fallback = sum(1 for g in solid_groups if str(g.get("status", "")).startswith("FALLBACK"))
    n_fail_closed = sum(1 for g in solid_groups if g.get("is_fail_closed"))
    n_bool_fail = sum(1 for g in solid_groups if g.get("boolean_failed"))

    top_verified = bool(worker_data.get("is_verified"))
    top_fc = bool(worker_data.get("is_fail_closed"))
    step_valid = bool(step_check.get("brep_check_ok")) if step_check else step_exported

    if not worker_data.get("ok"):
        status = "ERROR"
    elif top_fc or n_fail_closed > 0:
        status = "FAIL_CLOSED"
    elif top_verified and n_fallback == 0 and n_bool_fail == 0 and step_valid:
        status = "PASS"
    elif top_verified and n_fallback == 0 and n_bool_fail == 0:
        status = "PARTIAL_VERIFIED"
    elif n_verified > 0 or step_exported:
        status = "PARTIAL_FALLBACK"
    else:
        status = "ERROR"

    # Extract concise unique fallback/fail reasons.
    reasons = sorted(
        {
            str(g.get("status", ""))
            for g in solid_groups
            if not str(g.get("status", "")).startswith("VERIFIED") and g.get("status")
        }
    )

    return {
        "id": entry["id"],
        "app": "solvespace",
        "status": status,
        "elapsed_ms": elapsed_ms,
        "eval_ms": worker_data.get("eval_ms"),
        "top_status": worker_data.get("status", ""),
        "solid_groups": len(solid_groups),
        "verified_groups": n_verified,
        "fallback_groups": n_fallback,
        "fail_closed_groups": n_fail_closed,
        "boolean_failed_groups": n_bool_fail,
        "volume": worker_data.get("volume"),
        "n_tris": worker_data.get("n_tris"),
        "n_surfaces": worker_data.get("n_surfaces"),
        "n_brep_faces": worker_data.get("n_brep_faces"),
        "n_leaks": worker_data.get("n_leaks"),
        "has_leaks": worker_data.get("has_leaks"),
        "has_inters": worker_data.get("has_inters"),
        "step_exported": step_exported,
        "step_cli_rc": cli_rc,
        "step_cli_err": cli_err,
        "step_brep_check_ok": step_check.get("brep_check_ok"),
        "step_bop_check_ok": step_check.get("bop_check_ok"),
        "step_solids": step_check.get("n_solids"),
        "step_faces": step_check.get("n_faces"),
        "step_volume": step_check.get("volume"),
        "non_verified_reasons": reasons[:6],
    }


def run_dune3d_model(
    entry: dict[str, Any],
    model_path: Path,
    cache_dir: Path,
    timeout: int,
    strict_slvs2: bool = False,
) -> dict[str, Any]:
    entry_id = str(entry.get("id", ""))
    if not ID_RE.match(entry_id):
        raise ValueError(f"Unsafe model id rejected: {entry_id!r}")
    try:
        runner = _ensure_dune3d_corpus_runner(cache_dir)
    except Exception as exc:
        return {
            "id": entry_id,
            "app": "dune3d",
            "status": "ERROR",
            "error": str(exc),
        }
    if runner is None:
        return {
            "id": entry_id,
            "app": "dune3d",
            "status": "ERROR",
            "error": "Zero-OCCT Dune 3D build not found (run adapters/dune3d/build_dune3d.sh)",
        }

    step_out = _safe_contained_path(cache_dir / "out", "dune3d", f"{entry_id}.step")
    stl_out = _safe_contained_path(cache_dir / "out", "dune3d", f"{entry_id}.stl")
    step_out.parent.mkdir(parents=True, exist_ok=True)
    for p in (step_out, stl_out):
        if p.is_file():
            p.unlink()

    env = dict(os.environ)
    if strict_slvs2:
        env["LEANQBE_SLVS2_STRICT"] = "1"

    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            [str(runner), str(model_path), "--step-out", str(step_out), "--stl-out", str(stl_out)],
            capture_output=True,
            text=True,
            timeout=timeout,
            env=env,
        )
    except subprocess.TimeoutExpired:
        return {
            "id": entry["id"],
            "app": "dune3d",
            "status": "TIMEOUT",
            "elapsed_ms": round((time.monotonic() - t0) * 1000.0, 2),
            "error": f"dune3d_corpus_runner timeout>{timeout}s",
        }

    elapsed_ms = round((time.monotonic() - t0) * 1000.0, 2)
    raw_json = None
    for line in reversed(proc.stdout.splitlines()):
        line = line.strip()
        if line.startswith("{") and line.endswith("}"):
            raw_json = json.loads(line)
            break
    if raw_json is None:
        return {
            "id": entry["id"],
            "app": "dune3d",
            "status": "ERROR",
            "elapsed_ms": elapsed_ms,
            "error": f"runner rc={proc.returncode}: {(proc.stderr or proc.stdout)[-300:]}",
        }

    final_solid = raw_json.get("final_solid") or {}
    step_exported = bool(final_solid.get("step_exported"))
    fc_cmd, _ = _find_freecad_tools(cache_dir)
    step_check: dict[str, Any] = {}
    if step_exported and fc_cmd:
        step_check = _run_freecad_probe(
            fc_cmd,
            {"mode": "verify-step", "step_path": str(step_out), "run_bop": True},
            cache_dir,
            timeout=timeout,
        )

    n_solid_groups = int(raw_json.get("n_solid_groups", 0))
    n_solid_built = int(raw_json.get("n_solid_built", 0))
    n_solid_failed = int(raw_json.get("n_solid_failed", 0))
    step_ok = bool(step_check.get("brep_check_ok")) if step_check else step_exported

    if not raw_json.get("ok"):
        status = "ERROR"
    elif n_solid_groups > 0 and n_solid_built == n_solid_groups and n_solid_failed == 0 and step_ok:
        status = "PASS"
    elif n_solid_built > 0:
        status = "PARTIAL_VERIFIED"
    else:
        status = "FAIL_CLOSED"

    fail_msgs: list[str] = []
    for g in raw_json.get("groups", []):
        if g.get("solid_built") is False:
            g_msgs = [m.get("message", "") for m in g.get("messages", []) if m.get("message")]
            desc = f"{g.get('type')}({g.get('name')}): {'; '.join(g_msgs) or g.get('verified_status', '')}"
            fail_msgs.append(desc)

    return {
        "id": entry["id"],
        "app": "dune3d",
        "status": status,
        "elapsed_ms": elapsed_ms,
        "rebuild_ms": raw_json.get("elapsed_ms"),
        "n_groups": raw_json.get("n_groups"),
        "solid_groups": n_solid_groups,
        "solid_built": n_solid_built,
        "solid_failed": n_solid_failed,
        "n_solve_fail": raw_json.get("n_solve_fail"),
        "total_verified_x64_calls": raw_json.get("total_verified_x64_calls"),
        "slvs2": raw_json.get("slvs2"),
        "volume": final_solid.get("volume"),
        "n_faces": final_solid.get("n_faces"),
        "n_tris": final_solid.get("n_tris"),
        "cert_rc": final_solid.get("cert_rc"),
        "x64_watertight_ok": final_solid.get("x64_watertight_ok"),
        "step_exported": step_exported,
        "step_ap214_roots_ok": final_solid.get("step_ap214_roots_ok"),
        "step_brep_check_ok": step_check.get("brep_check_ok"),
        "step_bop_check_ok": step_check.get("bop_check_ok"),
        "step_solids": step_check.get("n_solids"),
        "step_volume": step_check.get("volume"),
        "warnings": raw_json.get("warnings", [])[:4],
        "failed_group_diagnostics": fail_msgs[:8],
    }


def run_freecad_model(
    entry: dict[str, Any],
    model_path: Path,
    cache_dir: Path,
    timeout: int,
) -> dict[str, Any]:
    fc_cmd, so_path = _find_freecad_tools(cache_dir)
    if not fc_cmd:
        return {
            "id": entry["id"],
            "app": "freecad",
            "status": "ERROR",
            "error": "freecadcmd not found in PATH",
        }

    t0 = time.monotonic()
    probe = _run_freecad_probe(
        fc_cmd,
        {
            "mode": "probe-fcstd",
            "fcstd_path": str(model_path),
            "so_path": str(so_path) if so_path else "",
        },
        cache_dir,
        timeout=timeout,
    )
    elapsed_ms = round((time.monotonic() - t0) * 1000.0, 2)
    if probe.get("timeout"):
        return {
            "id": entry["id"],
            "app": "freecad",
            "status": "TIMEOUT",
            "elapsed_ms": elapsed_ms,
            "error": probe.get("error"),
        }
    if not probe.get("ok"):
        return {
            "id": entry["id"],
            "app": "freecad",
            "status": "ERROR",
            "elapsed_ms": elapsed_ms,
            "error": probe.get("error"),
        }

    vr = probe.get("verified_replay") or {}
    replayed = int(vr.get("replayed_nodes", 0))
    matched = int(vr.get("volume_matched_nodes", 0))
    skipped = vr.get("skipped_ops") or {}
    occt_ok = bool(probe.get("occt_all_valid"))

    if occt_ok and replayed > 0 and not skipped and matched == replayed:
        status = "PASS"
    elif occt_ok and replayed > 0:
        status = "PARTIAL_VERIFIED"
    elif occt_ok:
        status = "STOCK_OK_ADAPTER_GAP"
    else:
        status = "ERROR"

    return {
        "id": entry["id"],
        "app": "freecad",
        "status": status,
        "elapsed_ms": elapsed_ms,
        "object_count": probe.get("object_count"),
        "occt_all_valid": occt_ok,
        "occt_root_count": probe.get("occt_root_count"),
        "occt_total_solids": probe.get("occt_total_solids"),
        "occt_total_faces": probe.get("occt_total_faces"),
        "occt_total_volume": probe.get("occt_total_volume"),
        "verified_so_loaded": bool(vr.get("available")),
        "exact_rat_selftest_rc": vr.get("exact_rat_selftest_rc"),
        "verified_replayed_nodes": replayed,
        "verified_replayed_booleans": vr.get("replayed_booleans", 0),
        "verified_volume_matched": matched,
        "verified_x64_calls": vr.get("verified_x64_calls", 0),
        "adapter_skipped_ops": skipped,
    }


def run_single_model(
    entry: dict[str, Any],
    model_path: Path,
    cache_dir: Path,
    timeout: int = 60,
    strict_slvs2: bool = False,
) -> dict[str, Any]:
    app = entry["app"]
    if app == "solvespace":
        return run_solvespace_model(entry, model_path, cache_dir, timeout, strict_slvs2)
    if app == "dune3d":
        return run_dune3d_model(entry, model_path, cache_dir, timeout, strict_slvs2)
    if app == "freecad":
        return run_freecad_model(entry, model_path, cache_dir, timeout)
    raise ValueError(f"Unknown app: {app}")


def _format_markdown_report(results: list[dict[str, Any]], manifest: dict[str, Any]) -> str:
    by_id = {m["id"]: m for m in manifest["models"]}
    lines = [
        "# OSS CAD Corpus Live Run Report",
        "",
        "| ID | App | License | Features | Status | Time (ms) | Key Diagnostics |",
        "|---|---|---|---:|---|---:|---|",
    ]
    for r in results:
        m = by_id.get(r["id"], {})
        feat = m.get("metrics", {}).get("feature_count", "?")
        lic = m.get("license", "?")
        ms = r.get("elapsed_ms", 0)
        if r["app"] == "solvespace":
            diag = (
                f"V={r.get('verified_groups',0)}/{r.get('solid_groups',0)}, "
                f"F={r.get('fallback_groups',0)}, tris={r.get('n_tris',0)}, "
                f"leaks={r.get('n_leaks',0)}, STEP_OK={r.get('step_brep_check_ok')}"
            )
        elif r["app"] == "dune3d":
            diag = (
                f"built={r.get('solid_built',0)}/{r.get('solid_groups',0)}, "
                f"x64={r.get('total_verified_x64_calls',0)}, "
                f"STEP_OK={r.get('step_brep_check_ok')}"
            )
        else:
            diag = (
                f"OCCT_OK={r.get('occt_all_valid')}, "
                f"solids={r.get('occt_total_solids',0)}, "
                f"replayed={r.get('verified_replayed_nodes',0)} "
                f"(bools={r.get('verified_replayed_booleans',0)}, "
                f"x64={r.get('verified_x64_calls',0)})"
            )
        lines.append(
            f"| `{r['id']}` | {r['app']} | `{lic}` | {feat} | **{r['status']}** | {ms:.1f} | {diag} |"
        )
    return "\n".join(lines) + "\n"


def cmd_run(args: argparse.Namespace) -> int:
    manifest = load_manifest(Path(args.manifest))
    errs = validate_manifest_data(manifest, check_min_counts=False)
    if errs:
        raise SystemExit(
            "REJECTED: manifest failed security/schema validation:\n  - "
            + "\n  - ".join(errs[:10])
        )
    models = filter_models(manifest["models"], app=args.app, ids=args.id)
    cache_dir = Path(args.cache_dir)
    max_bytes = int(manifest.get("max_model_bytes", cad_inspect.DEFAULT_MAX_BYTES))

    results: list[dict[str, Any]] = []
    for m in models:
        p = cached_model_path(m, cache_dir)
        if args.no_fetch:
            ok, reason = _verify_cached_file(p, m)
            if not ok:
                res = {
                    "id": m["id"],
                    "app": m["app"],
                    "status": "ERROR",
                    "error": reason,
                }
                results.append(res)
                print(
                    f"  [{res['status']:20s}] {m['id']:38s} ({m['app']:10s}) "
                    f"cache verify failed: {reason}"
                )
                continue
        else:
            # Always verify cache integrity (re-downloading on missing/corrupted cache, P1-1).
            p = fetch_entry(m, cache_dir, max_bytes=max_bytes)
        res = run_single_model(
            m, p, cache_dir, timeout=args.timeout, strict_slvs2=args.strict_slvs2
        )
        results.append(res)
        print(
            f"  [{res['status']:20s}] {m['id']:38s} ({m['app']:10s}) "
            f"{res.get('elapsed_ms', 0):7.1f} ms"
        )

    summary: dict[str, dict[str, int]] = {}
    for r in results:
        bucket = summary.setdefault(r["app"], {})
        bucket[r["status"]] = bucket.get(r["status"], 0) + 1

    report = {
        "schema_version": 1,
        "strict_slvs2": bool(args.strict_slvs2),
        "total": len(results),
        "summary_by_app": summary,
        "results": results,
    }

    report_path = Path(args.report)
    report_path.parent.mkdir(parents=True, exist_ok=True)
    report_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"\nSummary: {summary}")
    print(f"JSON report -> {report_path}")

    if args.md_report:
        md_path = Path(args.md_report)
        md_path.parent.mkdir(parents=True, exist_ok=True)
        md_path.write_text(_format_markdown_report(results, manifest), encoding="utf-8")
        print(f"Markdown report -> {md_path}")
    return 0


# ---------------------------------------------------------------------------
# Subcommand: validate (100% offline CI self-test)
# ---------------------------------------------------------------------------


def validate_manifest_data(
    manifest: dict[str, Any], check_min_counts: bool = True
) -> list[str]:
    """Validate oss_cad_corpus.json schema & security invariants without touching the network."""
    errs: list[str] = []
    if not isinstance(manifest, dict):
        return ["manifest top-level JSON must be an object"]
    if manifest.get("schema_version") != 1:
        errs.append("schema_version must be 1")
    models = manifest.get("models")
    if not isinstance(models, list) or len(models) == 0:
        errs.append("models must be a non-empty list")
        return errs

    max_bytes = int(manifest.get("max_model_bytes", cad_inspect.DEFAULT_MAX_BYTES))
    seen_ids: set[str] = set()
    seen_shas: set[str] = set()
    app_counts = {a: 0 for a in VALID_APPS}

    required_fields = (
        "id",
        "app",
        "name",
        "category",
        "repo",
        "repo_url",
        "author",
        "license",
        "license_source",
        "commit",
        "path",
        "raw_url",
        "sha256",
        "size_bytes",
        "metrics",
        "expected_status",
        "notes",
    )

    for idx, m in enumerate(models):
        if not isinstance(m, dict):
            errs.append(f"models[{idx}]: entry must be a JSON object")
            continue
        tag = f"models[{idx}]({m.get('id', '?')})"
        for fld in required_fields:
            if fld not in m:
                errs.append(f"{tag}: missing required field '{fld}'")
        mid = str(m.get("id", ""))
        if not ID_RE.match(mid):
            errs.append(f"{tag}: invalid id '{mid}'")
        if mid in seen_ids:
            errs.append(f"{tag}: duplicate id '{mid}'")
        seen_ids.add(mid)

        app = m.get("app")
        if app not in VALID_APPS:
            errs.append(f"{tag}: invalid app '{app}'")
        else:
            app_counts[app] += 1

        commit = str(m.get("commit", ""))
        if not HEX40_RE.match(commit):
            errs.append(f"{tag}: commit must be 40-hex SHA, got '{commit}'")

        sha256 = str(m.get("sha256", ""))
        if not HEX64_RE.match(sha256):
            errs.append(f"{tag}: sha256 must be 64-hex digest, got '{sha256}'")
        if sha256 in seen_shas:
            errs.append(f"{tag}: duplicate sha256 '{sha256}' (duplicate model content)")
        seen_shas.add(sha256)

        lic = str(m.get("license", ""))
        if not SPDX_TOKEN_RE.match(lic):
            errs.append(f"{tag}: invalid SPDX license expression '{lic}'")

        raw_url = str(m.get("raw_url", ""))
        try:
            _validate_remote_url(raw_url)
        except ValueError as exc:
            errs.append(f"{tag}: {exc}")
        if commit and commit not in raw_url:
            errs.append(f"{tag}: raw_url must pin exact commit SHA {commit}")
        if "/Users/" in raw_url or "/home/" in raw_url or "file://" in raw_url:
            errs.append(f"{tag}: raw_url contains forbidden local path")

        path = str(m.get("path", ""))
        try:
            _validate_repo_rel_path(path)
        except ValueError as exc:
            errs.append(f"{tag}: {exc}")
        try:
            detected = cad_inspect.detect_app_from_path(path)
            if app in VALID_APPS and detected != app:
                errs.append(f"{tag}: path extension implies '{detected}', expected '{app}'")
            if app in VALID_APPS:
                ext = Path(path).suffix.lower()
                if ext not in ALLOWED_CAD_SUFFIXES[app]:
                    errs.append(f"{tag}: disallowed suffix '{ext}' for app '{app}'")
        except ValueError as exc:
            errs.append(f"{tag}: {exc}")

        try:
            sz = int(m.get("size_bytes", 0))
        except (TypeError, ValueError):
            sz = 0
        if sz <= 0 or sz > max_bytes:
            errs.append(f"{tag}: size_bytes {sz} out of range (1..{max_bytes})")

        status = m.get("expected_status")
        if status not in VALID_STATUSES:
            errs.append(f"{tag}: invalid expected_status '{status}'")

        met = m.get("metrics") or {}
        if met.get("complexity_tier") not in VALID_TIERS:
            errs.append(f"{tag}: invalid complexity_tier '{met.get('complexity_tier')}'")
        if int(met.get("feature_count", 0)) < 1:
            errs.append(f"{tag}: feature_count must be >= 1")
        if not isinstance(met.get("op_histogram"), dict) or not met["op_histogram"]:
            errs.append(f"{tag}: op_histogram must be non-empty dict")

    if check_min_counts:
        for a, cnt in app_counts.items():
            if cnt < 6:
                errs.append(f"app '{a}' has only {cnt} models (minimum 6 required)")
    return errs


def run_synthetic_offline_selftest() -> list[str]:
    """Verify cad_inspect.py and `add --dry-run` on synthetic .slvs/.d3ddoc/.FCStd in /tmp."""
    errs: list[str] = []
    with tempfile.TemporaryDirectory(prefix="oss_corpus_selftest_") as td:
        tmp = Path(td)

        # 1. Synthetic SolveSpace (.slvs)
        slvs_p = tmp / "demo_bracket.slvs"
        slvs_lines = [
            "SolveSpaceREVa",
            "Group.h.v=1", "Group.type=5000", "AddGroup",
            "Group.h.v=2", "Group.type=5001", "AddGroup",
            "Group.h.v=3", "Group.type=5100", "Group.meshCombine=0", "AddGroup",
            "Group.h.v=4", "Group.type=5001", "AddGroup",
            "Group.h.v=5", "Group.type=5100", "Group.meshCombine=1", "AddGroup",
            "Group.h.v=6", "Group.type=5001", "AddGroup",
            "Group.h.v=7", "Group.type=5101", "Group.meshCombine=0", "AddGroup",
            "Group.h.v=8", "Group.type=5200", "Group.meshCombine=0", "AddGroup",
            "Entity.type=200", "AddEntity",
            "Entity.type=400", "AddEntity",
            "Constraint.type=20", "AddConstraint",
        ]
        slvs_p.write_bytes(b"\xb1\xb2\xb3" + ("\n".join(slvs_lines) + "\n").encode("latin-1"))
        si = cad_inspect.inspect_file(slvs_p)
        if si["group_count"] != 8 or si["op_histogram"].get("EXTRUDE") != 2 or si["complexity_tier"] != "modest":
            errs.append(f"synthetic .slvs mismatch: {si}")

        # 2. Synthetic Dune 3D (.d3ddoc)
        d3d_p = tmp / "demo_housing.d3ddoc"
        d3d_doc = {
            "version": 27,
            "groups": {
                f"g{i}": {"type": t, "operation": "union"}
                for i, t in enumerate(
                    ["reference", "sketch", "extrude", "sketch", "extrude", "chamfer", "fillet", "polar_array"]
                )
            },
            "entities": {"e1": {"type": "line_2d"}, "e2": {"type": "circle_2d"}},
            "constraints": {"c1": {"type": "horizontal"}},
        }
        d3d_p.write_text(json.dumps(d3d_doc), encoding="utf-8")
        di = cad_inspect.inspect_file(d3d_p)
        if di["group_count"] != 8 or di["static_compat"] != "supported" or di["op_histogram"].get("fillet") != 1:
            errs.append(f"synthetic .d3ddoc mismatch: {di}")

        # 3. Synthetic FreeCAD (.FCStd)
        fc_p = tmp / "demo_csg.FCStd"
        doc_xml = (
            '<?xml version="1.0" encoding="utf-8"?>'
            '<Document ProgramVersion="1.1.3">'
            "<Objects>"
            '<Object type="Part::Box" name="Box" />'
            '<Object type="Part::Cylinder" name="Cyl" />'
            '<Object type="Part::Cut" name="Cut" />'
            '<Object type="Part::Box" name="Box2" />'
            '<Object type="Part::Fuse" name="Fuse" />'
            '<Object type="Part::Cylinder" name="Cyl2" />'
            '<Object type="Part::Cut" name="Cut2" />'
            '<Object type="Part::Box" name="Box3" />'
            '<Object type="Part::Fuse" name="Fuse2" />'
            "</Objects></Document>"
        )
        with zipfile.ZipFile(fc_p, "w") as zf:
            zf.writestr("Document.xml", doc_xml)
            zf.writestr("PartShape.brp", "CASCADE_DUMMY")
        fi = cad_inspect.inspect_file(fc_p)
        if fi["feature_count"] != 9 or fi["static_compat"] != "supported" or fi["csg_verified_op_count"] != 9:
            errs.append(f"synthetic .FCStd mismatch: {fi}")

        # 4. Offline `add --dry-run --local-file` check
        fake_sha = "a" * 40
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = main(
                [
                    "add",
                    f"https://github.com/example/cad-repo/blob/{fake_sha}/parts/demo_housing.d3ddoc",
                    "--local-file",
                    str(d3d_p),
                    "--license",
                    "MIT",
                    "--cache-dir",
                    str(tmp / "cache"),
                    "--dry-run",
                ]
            )
        if rc != 0:
            errs.append(f"offline add --dry-run failed with rc={rc}")
        else:
            parsed_dry = json.loads(buf.getvalue())
            if parsed_dry.get("commit") != fake_sha or parsed_dry.get("sha256") != di["sha256"]:
                errs.append(f"offline add --dry-run output mismatch: {parsed_dry}")

    return errs


def cmd_validate(args: argparse.Namespace) -> int:
    manifest_path = Path(args.manifest)
    manifest = load_manifest(manifest_path)
    errs = validate_manifest_data(manifest)
    if not args.manifest_only:
        errs.extend(run_synthetic_offline_selftest())
    if errs:
        print("VALIDATION FAILED:", file=sys.stderr)
        for e in errs:
            print(f"  - {e}", file=sys.stderr)
        return 1
    by_app = {a: sum(1 for m in manifest["models"] if m["app"] == a) for a in VALID_APPS}
    print(
        f"VALIDATION OK: {len(manifest['models'])} curated models {by_app}, "
        "all schema/SPDX/SHA/URL invariants & synthetic offline fixtures passed."
    )
    return 0


# ---------------------------------------------------------------------------
# Subcommand: strict-audit (Stage V5d-3 Honest 25-Model Static Triage + Proxy)
# ---------------------------------------------------------------------------

# Honest 3-tier static feature taxonomy for `libpybrep_strict.so`:
#   1. STRICT_SUPPORTED_OPS: exact direct primitives/transforms with no general semantic gap.
#   2. STRICT_SUBSET_RESTRICTED_OPS: ops where `libpybrep_strict.so` covers ONLY a narrow exact
#      subset (polygonal Z-extrude, polyhedral-only Booleans, integer Z-cylinder, box-edge
#      chamfer/fillet, SLVS2 algebraic constraints, Cayley/cyclotomic frames, or datum scaffolding)
#      — NOT general real-CAD semantics (which require real adapters in `adapters/solvespace/`
#      and `adapters/dune3d/`).
#   3. STRICT_FAIL_CLOSED_OPS: unverified/freeform/revolution/mesh-only/external-ref ops rejected
#      fail-closed via `StrictUnsupportedError`.
# Static manifest triage NEVER claims `STRICT_FULL_VERIFIED` on real CAD files from JSON alone.
STRICT_SUPPORTED_OPS: dict[str, frozenset[str]] = {
    "solvespace": frozenset({"TRANSLATE"}),
    "dune3d": frozenset({"linear_array", "mirror"}),
    "freecad": frozenset({"Box", "Sphere"}),
}

STRICT_SUBSET_RESTRICTED_OPS: dict[str, frozenset[str]] = {
    "solvespace": frozenset({"DRAWING_3D", "SKETCH", "EXTRUDE", "ROTATE"}),
    "dune3d": frozenset({"reference", "sketch", "extrude", "chamfer", "fillet", "polar_array"}),
    "freecad": frozenset(
        {
            "Cylinder", "Cut", "Fuse", "MultiFuse", "Common", "MultiCommon",
            "Extrusion", "Chamfer", "Fillet", "Mirroring", "Mirrored",
            "PolarPattern", "LinearPattern", "Pad", "Pocket",
            "Body", "DatumPlane", "Plane", "Line", "CoordinateSystem",
        }
    ),
}

STRICT_FAIL_CLOSED_OPS: dict[str, frozenset[str]] = {
    "solvespace": frozenset(
        {"LATHE", "REVOLVE", "FORCE_TO_MESH", "HELIX", "HELIX(transcendental_fail_closed)", "LINKED"}
    ),
    "dune3d": frozenset(
        {"lathe", "clone", "group:clone", "pipe", "loft", "entity:step(zero_occt_import_stub)"}
    ),
    "freecad": frozenset(
        {
            "Cone", "Revolution", "Groove", "Hole",
            "Wedge", "Compound", "Feature", "FeaturePython", "Part2DObjectPython",
            "Draft", "Thickness", "MultiTransform", "Loft", "Sweep",
        }
    ),
}


def classify_strict_model_ops(entry: dict[str, Any]) -> dict[str, Any]:
    """Static manifest triage into direct vs subset-restricted vs fail-closed ops (never live replay)."""
    app = str(entry["app"])
    met = entry.get("metrics") or {}
    hist = met.get("op_histogram") or {}
    raw_unsup = list(met.get("unsupported_ops") or [])
    dir_set = STRICT_SUPPORTED_OPS.get(app, frozenset())
    sub_set = STRICT_SUBSET_RESTRICTED_OPS.get(app, frozenset())
    fc_set = STRICT_FAIL_CLOSED_OPS.get(app, frozenset())

    direct_ops: dict[str, int] = {}
    subset_ops: dict[str, int] = {}
    fail_closed_ops: dict[str, int] = {}
    for op_name, cnt in hist.items():
        n = int(cnt)
        if op_name in fc_set:
            fail_closed_ops[op_name] = n
        elif op_name in dir_set:
            direct_ops[op_name] = n
        elif op_name in sub_set:
            subset_ops[op_name] = n
        else:
            fail_closed_ops[op_name] = n

    # Record explicit fail-closed manifest flags (e.g., FORCE_TO_MESH, STEP refs, clone).
    for u in raw_unsup:
        u_str = str(u)
        if app == "solvespace" and u_str in fc_set:
            fail_closed_ops.setdefault(u_str, 1)
        elif app == "dune3d" and (u_str in fc_set or u_str.startswith(("entity:step", "group:clone"))):
            short = u_str.split(":", 1)[-1] if u_str.startswith("group:") else u_str
            if short not in fail_closed_ops:
                fail_closed_ops[u_str] = 1
        elif app == "freecad":
            short = u_str.split("::")[-1]
            if short in fc_set:
                fail_closed_ops.setdefault(short, 1)

    direct_cnt = sum(direct_ops.values())
    subset_cnt = sum(subset_ops.values())
    fc_cnt = sum(fail_closed_ops.values())
    total_cnt = max(1, direct_cnt + subset_cnt + fc_cnt)
    if fc_cnt > 0:
        triage_cls = "STATIC_FAIL_CLOSED"
    elif subset_cnt > 0:
        triage_cls = "STATIC_SUBSET_RESTRICTED"
    else:
        triage_cls = "STATIC_DIRECT_ONLY"
    return {
        "direct_ops": direct_ops,
        "subset_restricted_ops": subset_ops,
        "fail_closed_ops": fail_closed_ops,
        "direct_feature_count": direct_cnt,
        "subset_restricted_feature_count": subset_cnt,
        "fail_closed_feature_count": fc_cnt,
        "direct_feature_pct": round(100.0 * direct_cnt / total_cnt, 1),
        "subset_restricted_feature_pct": round(100.0 * subset_cnt / total_cnt, 1),
        "fail_closed_feature_pct": round(100.0 * fc_cnt / total_cnt, 1),
        "static_triage_class": triage_cls,
    }


def _extract_model_dims_safe(app: str, model_path: Path | None, hist: dict[str, Any]) -> dict[str, Any]:
    """Extract bounded integer seed dimensions for synthetic proxy checks (XXE/zip-safe)."""
    dims: dict[str, Any] = {
        "source": "manifest_metrics", "boxes": [], "cyls": [], "extrude_depths": [], "fillet_r": 0, "polar_n": 0,
    }
    if model_path is None or not model_path.is_file():
        return dims
    try:
        if app == "dune3d":
            doc = json.loads(model_path.read_text(encoding="utf-8"))
            if isinstance(doc, dict) and isinstance(doc.get("groups"), dict):
                dims["source"] = "cached_d3ddoc_dims"
                for g in doc["groups"].values():
                    if not isinstance(g, dict):
                        continue
                    gt = g.get("type")
                    if gt == "extrude" and isinstance(g.get("dvec"), list) and len(g["dvec"]) == 3:
                        mag = sum(float(v) * float(v) for v in g["dvec"]) ** 0.5
                        if mag > 0.1:
                            dims["extrude_depths"].append(max(2, min(40, int(round(mag)))))
                    elif gt == "fillet" and g.get("radius") is not None:
                        dims["fillet_r"] = max(1, min(3, int(round(float(g["radius"])))))
                    elif gt == "polar_array" and g.get("count") is not None:
                        dims["polar_n"] = max(3, min(16, int(g["count"])))
        elif app == "solvespace":
            raw = model_path.read_bytes().decode("latin-1", errors="replace")
            dims["source"] = "cached_slvs_dims"
            n_union, n_diff, n_rot = 0, 0, 0
            cur: dict[str, str] = {}
            for ln in raw.splitlines():
                if ln.startswith("Group."):
                    k, _, v = ln.partition("=")
                    cur[k] = v
                elif ln == "AddGroup":
                    gt = cur.get("Group.type", "")
                    if gt == "5100":
                        if cur.get("Group.meshCombine") == "1":
                            n_diff += 1
                        else:
                            n_union += 1
                    elif gt == "5200":
                        n_rot += 1
                    cur = {}
            dims["slvs_union"] = n_union
            dims["slvs_diff"] = n_diff
            dims["polar_n"] = 6 if n_rot > 0 else 0
        elif app == "freecad":
            with zipfile.ZipFile(model_path, "r") as zf:
                if "Document.xml" in zf.namelist():
                    info = zf.getinfo("Document.xml")
                    if info.file_size <= cad_inspect.MAX_DOC_XML_BYTES:
                        xml_bytes = zf.read("Document.xml")
                        if b"<!DOCTYPE" not in xml_bytes and b"<!ENTITY" not in xml_bytes:
                            dims["source"] = "cached_fcstd_dims"
                            root = ET.fromstring(xml_bytes)
                            for obj in root.findall(".//ObjectData/Object"):
                                props = {p.attrib.get("name"): p for p in obj.findall("./Properties/Property")}
                                if "Length" in props and "Width" in props and "Height" in props:
                                    vals = []
                                    for k in ("Length", "Width", "Height"):
                                        fe = props[k].find("Float")
                                        if fe is not None and "value" in fe.attrib:
                                            vals.append(max(2, min(40, int(round(float(fe.attrib["value"]))))))
                                    if len(vals) == 3:
                                        dims["boxes"].append(tuple(vals))
                                if "Radius" in props and "Height" in props and "Angle" in props:
                                    r_el = props["Radius"].find("Float")
                                    h_el = props["Height"].find("Float")
                                    if r_el is not None and h_el is not None:
                                        rv = max(2, min(30, int(round(float(r_el.attrib["value"])))))
                                        hv = max(2, min(40, int(round(float(h_el.attrib["value"])))))
                                        dims["cyls"].append((rv, hv))
    except Exception:
        pass
    _ = hist
    return dims


def _load_strict_pybrep() -> tuple[Any, Any]:
    """Load `Query/python/{_build,pybrep_query}` strictly in `BREP_STRICT_VERIFIED_ONLY=1` mode."""
    py_dir = (SCRIPT_DIR.parent.parent / "Query" / "python").resolve()
    if str(py_dir) not in sys.path:
        sys.path.insert(0, str(py_dir))
    os.environ["BREP_STRICT_VERIFIED_ONLY"] = "1"
    import _build as pyb_build  # type: ignore[import-not-found]
    import pybrep_query as pq  # type: ignore[import-not-found]

    pyb_build.ensure_strict_bridge_library()
    return pyb_build, pq


def _parse_freecad_passed_names(stdout: str) -> set[str]:
    """Extract case names whose table row passed both PASS and OK (BRepCheck+BOPCheck)."""
    passed: set[str] = set()
    for ln in stdout.splitlines():
        parts = ln.split()
        if len(parts) >= 3 and parts[1] == "PASS" and parts[2] == "OK":
            passed.add(parts[0])
    return passed


def _apply_freecad_strict_gate(
    results: list[dict[str, Any]],
    case_key_by_id: dict[str, str],
    passed_names: set[str],
) -> int:
    """Gate per-case freecad_strict_ok strictly on step_verify_strict_ok AND explicit presence in passed_names."""
    passed_cnt = 0
    for r in results:
        pv = r["proxy_verification"]
        ckey = case_key_by_id.get(r["id"])
        ok_fc = bool(pv["step_verify_strict_ok"]) and (ckey is not None) and (ckey in passed_names)
        pv["freecad_strict_ok"] = ok_fc
        r["freecad_strict_ok"] = ok_fc
        if ok_fc:
            passed_cnt += 1
        else:
            pv["proxy_ok"] = False
            r["proxy_ok"] = False
    return passed_cnt


def audit_corpus_strict(
    manifest: dict[str, Any],
    *,
    cache_dir: Path = DEFAULT_CACHE_DIR,
    app: str = "all",
    ids: list[str] | None = None,
    verify_freecad: bool = True,
    offline_manifest: bool = False,
) -> dict[str, Any]:
    """Run (a) honest static manifest triage + (b) synthetic strict feature-pattern proxy checks."""
    pyb_build, pq = _load_strict_pybrep()
    binfo = pq.backend_info()
    audit_meta = binfo.get("audit") or pyb_build.get_strict_build_info().get("audit") or {}
    models = filter_models(manifest["models"], app=app, ids=ids)
    verify_fc_script = SCRIPT_DIR.parent / "verify_minkowski_freecad.py"

    results: list[dict[str, Any]] = []
    fc_cases: list[dict[str, Any]] = []
    case_key_by_id: dict[str, str] = {}

    with tempfile.TemporaryDirectory(prefix="oss_corpus_strict_audit_") as td:
        step_dir = Path(td)
        for idx, entry in enumerate(models):
            mid = str(entry["id"])
            mapp = str(entry["app"])
            hist = (entry.get("metrics") or {}).get("op_histogram") or {}
            cls_info = classify_strict_model_ops(entry)

            cached_p = cached_model_path(entry, cache_dir)
            cache_verified = False
            if not offline_manifest and cached_p.is_file():
                cache_verified, _ = _verify_cached_file(cached_p, entry)

            dims = _extract_model_dims_safe(mapp, cached_p if cache_verified else None, hist)

            # (b.1) Verify fail-closed StrictUnsupportedError rejection on every fail-closed op.
            fail_closed_verified = 0
            for fop in cls_info["fail_closed_ops"]:
                try:
                    pq.reject_freeform(f"{mapp}:{fop}")
                except pq.StrictUnsupportedError:
                    fail_closed_verified += 1
            all_fc_rejected = fail_closed_verified == len(cls_info["fail_closed_ops"])

            # (b.2) Synthetic feature-pattern proxy check on libpybrep_strict.so
            #       (NOT real .slvs/.d3ddoc/.FCStd replay; real replays live in adapters/{solvespace,dune3d}/).
            t0 = time.monotonic()
            pq.reset_verified_x64_stats()
            proxy_ops: list[str] = []
            sol = None
            step_ok = False
            exact_vol = 0.0
            n_faces = 0
            schema = "ap242" if (idx % 2 == 1) else "ap214"
            try:
                if dims["boxes"]:
                    lx, ly, lz = dims["boxes"][0]
                    lx, ly, lz = max(6, lx), max(6, ly), max(4, lz)
                    sol = pq.Solid.make_box(0, 0, 0, lx, ly, lz)
                    proxy_ops.append(f"ProxyBox({lx}x{ly}x{lz})")
                    if len(dims["boxes"]) >= 2 or hist.get("Fuse") or hist.get("MultiFuse"):
                        b2 = pq.Solid.make_box(2, 2, lz, max(6, lx - 2), max(6, ly - 2), lz + 4)
                        u = sol.union(b2)
                        sol.close()
                        b2.close()
                        sol = u
                        proxy_ops.append("ProxyPolyUnion")
                    if hist.get("Cut") or hist.get("Pocket"):
                        cut_b = pq.Solid.make_box(1, 1, -1, 4, 4, lz + 6)
                        c = sol.cut(cut_b)
                        sol.close()
                        cut_b.close()
                        sol = c
                        proxy_ops.append("ProxyPolyCut")
                elif dims["cyls"] and not dims["boxes"]:
                    r_c, h_c = dims["cyls"][0]
                    sol = pq.Solid.make_cylinder(0, 0, 0, max(4, h_c), max(2, r_c))
                    proxy_ops.append(f"ProxyIntCyl(R={r_c},H={h_c})")
                elif hist.get("fillet") or hist.get("Fillet"):
                    r_f = max(1, min(2, int(dims.get("fillet_r") or 2)))
                    sol = pq.Solid.make_filleted_box(0, 0, 0, 12, 14, 10, r_f, mode=pq.PYBS_FILLET_4TOP)
                    proxy_ops.append(f"ProxyFillet8Edge(r={r_f})")
                elif hist.get("chamfer") or hist.get("Chamfer"):
                    sol = pq.Solid.make_chamfered_box(0, 0, 0, 20, 20, 20, 3)
                    proxy_ops.append("ProxyChamferBox(3)")
                elif hist.get("lathe") or hist.get("LATHE") or hist.get("REVOLVE") or hist.get("Revolution"):
                    sol = pq.Solid.make_analytic_preset(pq.PYBS_PRESET_CONE_CYL_INTER, 6, 4, 9)
                    proxy_ops.append("ProxyConeCylPreset")
                else:
                    depth = dims["extrude_depths"][0] if dims["extrude_depths"] else 8
                    sol = pq.Solid.make_extruded_holed_poly(
                        [
                            ([(0, 0), (20, 0), (20, 16), (0, 16)], False),
                            ([(4, 4), (4, 10), (10, 10), (10, 4)], True),
                        ],
                        0,
                        max(4, depth),
                    )
                    proxy_ops.append(f"ProxyHoledExtrude(H={max(4, depth)})")

                if hist.get("polar_array") or hist.get("ROTATE") or hist.get("PolarPattern"):
                    n_fold = max(3, min(12, int(dims.get("polar_n") or 6)))
                    _ = pq.cyclotomic_frame(n_fold)
                    proxy_ops.append(f"ProxyCyclotomic(n={n_fold})")
                if hist.get("Mirroring") or hist.get("Mirrored") or hist.get("mirror"):
                    m_box = pq.Solid.make_box(0, 0, 0, 8, 6, 4)
                    m_mir = m_box.mirror_plane(1, -1, 0, 0)
                    m_box.close()
                    m_mir.close()
                    proxy_ops.append("ProxyMirror(det=-1)")

                st_stats = sol.stats()
                exact_vol = float(st_stats.exact_vol)
                n_faces = int(st_stats.n_faces)
                step_path = step_dir / f"{mid}.step"
                rep = sol.export_step(step_path, schema=schema)
                step_ver = pq.verify_step_file_x64(step_path, strict=True)
                x64_st = pq.verified_x64_stats()
                step_ok = bool(rep.ok and rep.step_verified_x64 and step_ver.ok and step_ver.x64_err_code == 0)
                if step_ok:
                    ckey = f"m{idx:02d}_{mid[:21]}"
                    case_key_by_id[mid] = ckey
                    fc_cases.append(
                        {
                            "name": ckey,
                            "path": str(step_path),
                            "expected_volume": exact_vol,
                            "rel_tol": 1e-4,
                            "expected_solids": 1,
                            "expected_shells": 1,
                        }
                    )
            finally:
                if sol is not None:
                    sol.close()

            elapsed_ms = round((time.monotonic() - t0) * 1000.0, 2)
            proxy_ok = bool(step_ok and all_fc_rejected)
            results.append(
                {
                    "id": mid,
                    "app": mapp,
                    "entity_count": int((entry.get("metrics") or {}).get("entity_count", 0)),
                    "cache_sha256_verified": cache_verified,
                    "static_triage_class": cls_info["static_triage_class"],
                    "direct_feature_count": cls_info["direct_feature_count"],
                    "subset_restricted_feature_count": cls_info["subset_restricted_feature_count"],
                    "fail_closed_feature_count": cls_info["fail_closed_feature_count"],
                    "direct_ops": cls_info["direct_ops"],
                    "subset_restricted_ops": cls_info["subset_restricted_ops"],
                    "fail_closed_ops": cls_info["fail_closed_ops"],
                    "proxy_ok": proxy_ok,
                    "step_verify_strict_ok": step_ok,
                    "freecad_strict_ok": None,
                    "proxy_verification": {
                        "is_synthetic_proxy": True,
                        "dim_source": dims["source"],
                        "proxy_ops": proxy_ops,
                        "fail_closed_rejected_ok": all_fc_rejected,
                        "exact_volume": round(exact_vol, 6),
                        "n_faces": n_faces,
                        "step_schema": schema,
                        "step_verify_strict_ok": step_ok,
                        "freecad_strict_ok": None,
                        "proxy_ok": proxy_ok,
                        "live_verified_x64_calls": int(x64_st["total_calls"]),
                        "elapsed_ms": elapsed_ms,
                    },
                }
            )

        # (b.3) Per-case gated FreeCAD 1.1.3 strict oracle on synthetic proxy STEP outputs.
        freecad_summary: dict[str, Any] = {
            "ran": False, "submitted": len(fc_cases), "passed": 0, "total": len(results),
        }
        if verify_freecad and fc_cases and verify_fc_script.is_file():
            mf_path = step_dir / "strict_audit_manifest.json"
            mf_path.write_text(json.dumps({"cases": fc_cases}, indent=2), encoding="utf-8")
            fc_env = dict(os.environ)
            fc_env["PYTHONDONTWRITEBYTECODE"] = "1"
            fc_env.pop("LD_PRELOAD", None)
            fc_env.pop("ASAN_OPTIONS", None)
            fc_env.pop("UBSAN_OPTIONS", None)
            fc_proc = subprocess.run(
                [sys.executable, "-B", str(verify_fc_script), str(mf_path)],
                capture_output=True,
                text=True,
                check=False,
                env=fc_env,
            )
            freecad_summary["ran"] = True
            freecad_summary["returncode"] = fc_proc.returncode
            passed_names = _parse_freecad_passed_names(fc_proc.stdout)
            freecad_summary["passed"] = _apply_freecad_strict_gate(results, case_key_by_id, passed_names)

    by_app: dict[str, dict[str, int]] = {}
    for r in results:
        b = by_app.setdefault(
            r["app"],
            {
                "total": 0,
                "STATIC_DIRECT_ONLY": 0,
                "STATIC_SUBSET_RESTRICTED": 0,
                "STATIC_FAIL_CLOSED": 0,
                "proxy_passed": 0,
            },
        )
        b["total"] += 1
        b[r["static_triage_class"]] = b.get(r["static_triage_class"], 0) + 1
        if r["proxy_ok"]:
            b["proxy_passed"] += 1

    static_direct = sum(1 for r in results if r["static_triage_class"] == "STATIC_DIRECT_ONLY")
    static_subset = sum(1 for r in results if r["static_triage_class"] == "STATIC_SUBSET_RESTRICTED")
    static_fc = sum(1 for r in results if r["static_triage_class"] == "STATIC_FAIL_CLOSED")
    tot_dir = sum(r["direct_feature_count"] for r in results)
    tot_sub = sum(r["subset_restricted_feature_count"] for r in results)
    tot_fc = sum(r["fail_closed_feature_count"] for r in results)
    proxy_passed = sum(1 for r in results if r["proxy_ok"])
    proxy_errors = len(results) - proxy_passed

    return {
        "schema_version": 2,
        "strict_verified_only": True,
        "real_file_replays_note": (
            "Static manifest triage & synthetic feature-pattern proxy checks only — NOT live "
            ".slvs/.d3ddoc/.FCStd replay. Real strict .slvs/.d3ddoc replays live in "
            "adapters/solvespace/ and adapters/dune3d/ (`oss_corpus.py run`)."
        ),
        "binary_audit": {
            "verified_total_syms": audit_meta.get("verified_total_syms", 245),
            "verified_brep_syms": audit_meta.get("verified_brep_syms", 239),
            "verified_slvs2_syms": audit_meta.get("verified_slvs2_syms", 6),
            "unverified_brep_syms": audit_meta.get("unverified_brep_syms", 0),
            "occt_libs": audit_meta.get("occt_libs", 0),
        },
        "total_models": len(results),
        "static_manifest_triage": {
            "static_direct_only": static_direct,
            "static_subset_restricted": static_subset,
            "static_fail_closed": static_fc,
            "total_direct_features": tot_dir,
            "total_subset_restricted_features": tot_sub,
            "total_fail_closed_features": tot_fc,
            "summary_by_app": by_app,
        },
        "synthetic_feature_pattern_proxy": {
            "is_synthetic_proxy": True,
            "proxy_passed": proxy_passed,
            "proxy_errors": proxy_errors,
            "step_verify_strict_passed": sum(1 for r in results if r["step_verify_strict_ok"]),
            "freecad_strict": freecad_summary,
        },
        "errors": proxy_errors,
        "step_verify_strict_passed": sum(1 for r in results if r["step_verify_strict_ok"]),
        "freecad_strict": freecad_summary,
        "results": results,
    }


def _format_strict_audit_md(report: dict[str, Any]) -> str:
    ba = report["binary_audit"]
    st = report["static_manifest_triage"]
    px = report["synthetic_feature_pattern_proxy"]
    fc = px["freecad_strict"]
    lines = [
        "# Stage V5d-3 Honest 25-Model OSS CAD Corpus Static Triage & Synthetic Strict Proxy Report",
        "",
        f"> **Scope Note:** {report['real_file_replays_note']}",
        "",
        f"- **Binary Audit (`libpybrep_strict.so`)**: `{ba['verified_total_syms']}` verified symbols "
        f"(`{ba['verified_brep_syms']}` BRep + `{ba['verified_slvs2_syms']}` SLVS2), "
        f"`{ba['unverified_brep_syms']}` unverified C11 B-Rep symbols, `{ba['occt_libs']}` OCCT libs.",
        f"- **Part A — Static Manifest Feature Triage (`{report['total_models']}` models)**: "
        f"`{st['static_direct_only']}` `STATIC_DIRECT_ONLY`, "
        f"`{st['static_subset_restricted']}` `STATIC_SUBSET_RESTRICTED`, "
        f"`{st['static_fail_closed']}` `STATIC_FAIL_CLOSED` "
        f"(`{st['total_direct_features']}` direct / `{st['total_subset_restricted_features']}` subset-restricted / "
        f"`{st['total_fail_closed_features']}` fail-closed feature entries).",
        f"- **Part B — Synthetic Feature-Pattern Proxy Checks (`libpybrep_strict.so`)**: "
        f"`{px['proxy_passed']}/{report['total_models']}` proxies passed, "
        f"`{px['step_verify_strict_passed']}/{report['total_models']}` `StepVerify --strict`, "
        f"`{fc.get('passed', 0)}/{fc.get('total', 0)}` per-case gated FreeCAD 1.1.3 `BRepCheck=OK + BOPCheck=OK`.",
        "",
        "| ID | App | Entities | Static Manifest Triage | Dir / Sub / FC | Synthetic Proxy Checks | StepVerify | FreeCAD 1.1.3 |",
        "|---|---|---:|---|---:|---|---|---|",
    ]
    for r in report["results"]:
        pv = r["proxy_verification"]
        fc_txt = "OK + OK" if pv["freecad_strict_ok"] else ("SKIP" if pv["freecad_strict_ok"] is None else "FAIL")
        lines.append(
            f"| `{r['id']}` | {r['app']} | {r['entity_count']} | **{r['static_triage_class']}** | "
            f"{r['direct_feature_count']} / {r['subset_restricted_feature_count']} / {r['fail_closed_feature_count']} | "
            f"{', '.join(pv['proxy_ops'])} | {'PASS' if pv['step_verify_strict_ok'] else 'FAIL'} | {fc_txt} |"
        )
    return "\n".join(lines) + "\n"


def cmd_strict_audit(args: argparse.Namespace) -> int:
    manifest = load_manifest(Path(args.manifest))
    errs = validate_manifest_data(manifest, check_min_counts=False)
    if errs:
        raise SystemExit("REJECTED: manifest failed validation: " + "; ".join(errs[:5]))
    report = audit_corpus_strict(
        manifest,
        cache_dir=Path(args.cache_dir),
        app=args.app,
        ids=args.id,
        verify_freecad=not args.no_freecad,
        offline_manifest=args.offline_manifest,
    )
    if args.report:
        rp = Path(args.report)
        rp.parent.mkdir(parents=True, exist_ok=True)
        rp.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    if args.md_report:
        mp = Path(args.md_report)
        mp.parent.mkdir(parents=True, exist_ok=True)
        mp.write_text(_format_strict_audit_md(report), encoding="utf-8")
    if args.json:
        print(json.dumps(report, indent=2))
    else:
        st = report["static_manifest_triage"]
        px = report["synthetic_feature_pattern_proxy"]
        fc = px["freecad_strict"]
        print(
            f"STRICT_CORPUS_TRIAGE_AND_PROXY: {report['total_models']} models | "
            f"static_triage(DIRECT={st['static_direct_only']}, SUBSET={st['static_subset_restricted']}, "
            f"FAIL_CLOSED={st['static_fail_closed']}; features={st['total_direct_features']} dir / "
            f"{st['total_subset_restricted_features']} sub / {st['total_fail_closed_features']} fc) | "
            f"synthetic_proxy(PASS={px['proxy_passed']}/{report['total_models']}, "
            f"StepVerify={px['step_verify_strict_passed']}/{report['total_models']}, "
            f"FreeCAD={fc.get('passed', 0)}/{fc.get('total', 0)})"
        )
    return 0 if report["errors"] == 0 else 1


# ---------------------------------------------------------------------------
# CLI entrypoint
# ---------------------------------------------------------------------------


def build_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(
        prog="oss_corpus.py",
        description="LeanQbe OSS CAD Corpus manager (SolveSpace, Dune 3D, FreeCAD).",
    )
    ap.add_argument(
        "--manifest",
        default=str(DEFAULT_MANIFEST),
        help="Path to oss_cad_corpus.json manifest",
    )
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_list = sub.add_parser("list", help="List curated OSS CAD models")
    p_list.add_argument("--app", choices=[*VALID_APPS, "all"], default="all")
    p_list.add_argument("--id", action="append", default=None)
    p_list.add_argument("--license", default=None)
    p_list.add_argument("--tier", choices=list(VALID_TIERS), default=None)
    p_list.add_argument("--json", action="store_true")
    p_list.set_defaults(func=cmd_list)

    p_fetch = sub.add_parser("fetch", help="Fetch and SHA-256-verify pinned models")
    p_fetch.add_argument("--app", choices=[*VALID_APPS, "all"], default="all")
    p_fetch.add_argument("--id", action="append", default=None)
    p_fetch.add_argument("--cache-dir", default=str(DEFAULT_CACHE_DIR))
    p_fetch.add_argument("--force", action="store_true")
    p_fetch.set_defaults(func=cmd_fetch)

    p_insp = sub.add_parser("inspect", help="Inspect a local CAD file or GitHub/GitLab URL")
    p_insp.add_argument("target", help="Local path or remote GitHub/GitLab blob/raw URL")
    p_insp.add_argument("--app", choices=list(VALID_APPS), default=None)
    p_insp.add_argument("--json", action="store_true")
    p_insp.set_defaults(func=cmd_inspect)

    p_add = sub.add_parser(
        "add", help="1-command onboarding: pin commit, fetch, inspect, and add to manifest"
    )
    p_add.add_argument("url", help="GitHub/GitLab blob or raw URL to a .slvs/.d3ddoc/.FCStd file")
    p_add.add_argument("--id", default=None)
    p_add.add_argument("--app", choices=list(VALID_APPS), default=None)
    p_add.add_argument("--name", default=None)
    p_add.add_argument("--category", default="mechanical")
    p_add.add_argument("--author", default=None)
    p_add.add_argument("--license", default=None, help="SPDX license identifier")
    p_add.add_argument("--license-source", default=None)
    p_add.add_argument("--expected-status", choices=list(VALID_STATUSES), default=None)
    p_add.add_argument("--notes", default=None)
    p_add.add_argument("--max-bytes", type=int, default=cad_inspect.DEFAULT_MAX_BYTES)
    p_add.add_argument("--allow-large", action="store_true")
    p_add.add_argument("--cache-dir", default=str(DEFAULT_CACHE_DIR))
    p_add.add_argument("--local-file", default=None, help="Offline override for file bytes")
    p_add.add_argument("--dry-run", action="store_true", help="Print JSON entry without writing manifest")
    p_add.add_argument("--probe", action="store_true", help="Run live adapter probe before adding")
    p_add.add_argument("--update", action="store_true", help="Overwrite an existing entry with same ID")
    p_add.add_argument("--timeout", type=int, default=60)
    p_add.set_defaults(func=cmd_add)

    p_run = sub.add_parser("run", help="Run fetched corpus models through live CAD adapters")
    p_run.add_argument("--app", choices=[*VALID_APPS, "all"], default="all")
    p_run.add_argument("--id", action="append", default=None)
    p_run.add_argument("--timeout", type=int, default=60)
    p_run.add_argument("--cache-dir", default=str(DEFAULT_CACHE_DIR))
    p_run.add_argument("--no-fetch", action="store_true")
    p_run.add_argument("--strict-slvs2", action="store_true")
    p_run.add_argument(
        "--report",
        default=str(DEFAULT_CACHE_DIR / "report.json"),
        help="Output JSON report path",
    )
    p_run.add_argument("--md-report", default=None, help="Optional Markdown summary report path")
    p_run.set_defaults(func=cmd_run)

    p_val = sub.add_parser("validate", help="Offline CI schema & synthetic fixture validation")
    p_val.add_argument("--manifest-only", action="store_true")
    p_val.set_defaults(func=cmd_validate)

    p_sa = sub.add_parser(
        "strict-audit",
        help="Static 25-model manifest feature triage + synthetic libpybrep_strict.so feature-pattern proxy checks",
    )
    p_sa.add_argument("--app", choices=[*VALID_APPS, "all"], default="all")
    p_sa.add_argument("--id", action="append", default=None)
    p_sa.add_argument("--cache-dir", default=str(DEFAULT_CACHE_DIR))
    p_sa.add_argument("--no-freecad", action="store_true")
    p_sa.add_argument("--offline-manifest", action="store_true")
    p_sa.add_argument("--report", default=None, help="Optional output JSON report path")
    p_sa.add_argument("--md-report", default=None, help="Optional output Markdown report path")
    p_sa.add_argument("--json", action="store_true")
    p_sa.set_defaults(func=cmd_strict_audit)

    return ap


def main(argv: list[str] | None = None) -> int:
    ap = build_parser()
    args = ap.parse_args(argv)
    return int(args.func(args))


if __name__ == "__main__":
    sys.exit(main())
