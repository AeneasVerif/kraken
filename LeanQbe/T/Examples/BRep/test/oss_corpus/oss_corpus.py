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

USER_AGENT = "leanqbe-oss-cad-corpus/1.0"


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
    tmp = path.with_suffix(".json.tmp")
    tmp.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    os.replace(tmp, path)


def parse_remote_cad_url(url: str) -> dict[str, str]:
    """Parse a GitHub/GitLab blob or raw URL into structured repo/ref/path parts."""
    parsed = urllib.parse.urlparse(url)
    host = parsed.netloc.lower()
    segs = [urllib.parse.unquote(s) for s in parsed.path.split("/") if s]

    if host == "github.com" and len(segs) >= 5 and segs[2] in ("blob", "raw"):
        owner, repo, _kind, ref = segs[0], segs[1], segs[2], segs[3]
        rel_path = "/".join(segs[4:])
        return {
            "forge": "github",
            "repo": f"{owner}/{repo}",
            "repo_url": f"https://github.com/{owner}/{repo}",
            "git_url": f"https://github.com/{owner}/{repo}.git",
            "ref": ref,
            "path": rel_path,
        }

    if host == "raw.githubusercontent.com" and len(segs) >= 4:
        owner, repo, ref = segs[0], segs[1], segs[2]
        rel_path = "/".join(segs[3:])
        return {
            "forge": "github",
            "repo": f"{owner}/{repo}",
            "repo_url": f"https://github.com/{owner}/{repo}",
            "git_url": f"https://github.com/{owner}/{repo}.git",
            "ref": ref,
            "path": rel_path,
        }

    if host == "gitlab.com" and "-" in segs:
        dash = segs.index("-")
        if dash >= 2 and dash + 3 < len(segs) and segs[dash + 1] in ("blob", "raw"):
            repo = "/".join(segs[:dash])
            ref = segs[dash + 2]
            rel_path = "/".join(segs[dash + 3 :])
            return {
                "forge": "gitlab",
                "repo": repo,
                "repo_url": f"https://gitlab.com/{repo}",
                "git_url": f"https://gitlab.com/{repo}.git",
                "ref": ref,
                "path": rel_path,
            }

    raise ValueError(
        f"Unsupported remote URL (expected GitHub blob/raw or GitLab blob/raw): {url}"
    )


def build_pinned_raw_url(forge: str, repo: str, commit: str, rel_path: str) -> str:
    quoted = "/".join(urllib.parse.quote(seg, safe="") for seg in rel_path.split("/"))
    if forge == "github":
        return f"https://raw.githubusercontent.com/{repo}/{commit}/{quoted}"
    if forge == "gitlab":
        return f"https://gitlab.com/{repo}/-/raw/{commit}/{quoted}"
    raise ValueError(f"Unsupported forge: {forge}")


def resolve_commit_sha(git_url: str, ref: str, forge: str, repo: str) -> str:
    """Resolve branch/tag ref to a 40-hex commit SHA using git ls-remote (no API quota)."""
    if HEX40_RE.match(ref):
        return ref
    env = dict(os.environ, GIT_TERMINAL_PROMPT="0")
    candidates = [f"refs/heads/{ref}", f"refs/tags/{ref}^{{}}", f"refs/tags/{ref}", ref]
    try:
        out = subprocess.check_output(
            ["git", "ls-remote", git_url, *candidates],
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
        req = urllib.request.Request(
            api_url,
            headers={"User-Agent": USER_AGENT, "Accept": "application/vnd.github+json"},
        )
        with urllib.request.urlopen(req, timeout=20) as resp:
            data = json.loads(resp.read().decode("utf-8"))
        sha = data.get("sha", "")
        if HEX40_RE.match(sha):
            return sha

    raise RuntimeError(f"Could not resolve ref '{ref}' on {git_url} to a 40-hex commit SHA")


def detect_github_license(repo: str) -> tuple[str, str]:
    """Best-effort SPDX license lookup via public GitHub API."""
    api_url = f"https://api.github.com/repos/{repo}"
    req = urllib.request.Request(
        api_url,
        headers={"User-Agent": USER_AGENT, "Accept": "application/vnd.github+json"},
    )
    try:
        with urllib.request.urlopen(req, timeout=15) as resp:
            data = json.loads(resp.read().decode("utf-8"))
        lic = data.get("license") or {}
        spdx = lic.get("spdx_id")
        if spdx and spdx not in ("NOASSERTION", "NONE"):
            return str(spdx), "LICENSE"
    except Exception:
        pass
    return "UNKNOWN", "UNSPECIFIED"


def download_bytes(url: str, timeout: int = 30) -> bytes:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return resp.read()


def cached_model_path(entry: dict[str, Any], cache_dir: Path) -> Path:
    ext = Path(entry["path"]).suffix
    return cache_dir / "cache" / entry["app"] / f"{entry['id']}{ext}"


def fetch_entry(entry: dict[str, Any], cache_dir: Path, force: bool = False) -> Path:
    """Download one pinned manifest entry with SHA-256 verification."""
    dst = cached_model_path(entry, cache_dir)
    expected_sha = entry["sha256"]
    if dst.is_file() and not force:
        actual = hashlib.sha256(dst.read_bytes()).hexdigest()
        if actual == expected_sha:
            return dst
    dst.parent.mkdir(parents=True, exist_ok=True)
    raw = download_bytes(entry["raw_url"])
    actual = hashlib.sha256(raw).hexdigest()
    if actual != expected_sha:
        raise RuntimeError(
            f"SHA-256 mismatch for {entry['id']}: expected {expected_sha}, got {actual}"
        )
    if len(raw) != int(entry["size_bytes"]):
        raise RuntimeError(
            f"Size mismatch for {entry['id']}: expected {entry['size_bytes']}, got {len(raw)}"
        )
    tmp = dst.with_suffix(dst.suffix + ".tmp")
    tmp.write_bytes(raw)
    os.replace(tmp, dst)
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
    models = filter_models(manifest["models"], app=args.app, ids=args.id)
    cache_dir = Path(args.cache_dir)
    ok = 0
    for m in models:
        p = fetch_entry(m, cache_dir, force=args.force)
        ok += 1
        print(f"  [OK] {m['id']:38s} -> {p} ({m['size_bytes']} B, sha256={m['sha256'][:12]})")
    print(f"Fetched & verified {ok}/{len(models)} models in {cache_dir / 'cache'}")
    return 0


def cmd_inspect(args: argparse.Namespace) -> int:
    target = args.target
    if target.startswith(("http://", "https://")):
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

    if args.local_file:
        # Offline / test path: inspect a local file paired with a pinned URL
        parsed = parse_remote_cad_url(args.url)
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
        raw = Path(args.local_file).read_bytes()
    else:
        parsed = parse_remote_cad_url(args.url)
        sha = resolve_commit_sha(
            parsed["git_url"], parsed["ref"], parsed["forge"], parsed["repo"]
        )
        raw_url = build_pinned_raw_url(
            parsed["forge"], parsed["repo"], sha, parsed["path"]
        )
        raw = download_bytes(raw_url)

    app = args.app or cad_inspect.detect_app_from_path(parsed["path"])
    if len(raw) > args.max_bytes:
        raise SystemExit(
            f"REJECTED: file size {len(raw)} B exceeds --max-bytes={args.max_bytes} B"
        )

    info = cad_inspect.inspect_bytes(raw, app)
    if info["complexity_tier"] == "large" and not args.allow_large:
        raise SystemExit(
            f"REJECTED: complexity_tier='large' (features={info['feature_count']}, "
            f"size={len(raw)} B); pass --allow-large to override"
        )

    entry_id = args.id or _slugify_id(app, parsed["repo"], parsed["path"])
    if not ID_RE.match(entry_id):
        raise SystemExit(f"REJECTED: invalid model id '{entry_id}'")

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

    # Cache the downloaded bytes immediately.
    local_dst = cached_model_path(entry, cache_dir)
    local_dst.parent.mkdir(parents=True, exist_ok=True)
    local_dst.write_bytes(raw)

    if args.probe:
        probe_res = run_single_model(entry, local_dst, cache_dir, timeout=args.timeout)
        entry["expected_status"] = probe_res["status"]
        print(
            f"Live probe result: status={probe_res['status']} "
            f"elapsed_ms={probe_res.get('elapsed_ms')}"
        )

    if args.dry_run:
        print(json.dumps(entry, indent=2))
        return 0

    existing_idx = next(
        (i for i, m in enumerate(manifest["models"]) if m["id"] == entry_id), None
    )
    if existing_idx is not None:
        if not args.update:
            raise SystemExit(
                f"REJECTED: model id '{entry_id}' already exists (pass --update to overwrite)"
            )
        manifest["models"][existing_idx] = entry
    else:
        manifest["models"].append(entry)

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
    candidates: list[Path] = []
    if os.environ.get("SOLVESPACE_BIN_DIR"):
        candidates.append(Path(os.environ["SOLVESPACE_BIN_DIR"]))
    candidates.extend(
        [
            Path("/tmp/leanqbe_solvespace_build/solvespace_src/build/bin"),
            Path("/tmp/phase4d_slvs2_hook/solvespace_build/solvespace_src/build/bin"),
        ]
    )
    cli = None
    worker = None
    for d in candidates:
        if cli is None and (d / "solvespace-cli").is_file():
            cli = d / "solvespace-cli"
        if worker is None and (d / "slvs_studio_worker").is_file():
            worker = d / "slvs_studio_worker"
    return cli, worker


def _find_dune3d_build_dir() -> Path | None:
    candidates: list[Path] = []
    if os.environ.get("DUNE3D_BUILD_DIR"):
        p = Path(os.environ["DUNE3D_BUILD_DIR"])
        candidates.extend([p / "dune3d_src" / "build", p])
    candidates.extend(
        [
            Path("/tmp/leanqbe_dune3d_build/dune3d_src/build"),
            Path("/tmp/phase4d_slvs2_hook/dune3d/dune3d_src/build"),
            Path("/tmp/phase4b_dune3d/dune3d_src/build"),
        ]
    )
    for d in candidates:
        if (d / "build.ninja").is_file() and (d / "dune3d_verified_doc_test.p").is_dir():
            return d
    return None


def _ensure_dune3d_corpus_runner(cache_dir: Path) -> Path | None:
    """Compile dune3d_corpus_runner.cpp against an existing Zero-OCCT Dune 3D build."""
    build_dir = _find_dune3d_build_dir()
    if build_dir is None:
        return None
    src = SCRIPT_DIR / "dune3d_corpus_runner.cpp"
    out_bin = cache_dir / "bin" / "dune3d_corpus_runner"
    out_bin.parent.mkdir(parents=True, exist_ok=True)
    if out_bin.is_file() and out_bin.stat().st_mtime >= src.stat().st_mtime:
        return out_bin

    cc_path = build_dir / "compile_commands.json"
    ninja_path = build_dir / "build.ninja"
    if not cc_path.is_file() or not ninja_path.is_file():
        return None

    cc = json.loads(cc_path.read_text(encoding="utf-8"))
    compile_cmd = None
    for item in cc:
        if "dune3d_verified_doc_test.cpp" in item.get("file", ""):
            compile_cmd = shlex.split(item["command"])
            break
    if not compile_cmd:
        return None

    # Build object file from dune3d_corpus_runner.cpp using the exact Dune 3D flags.
    obj_path = cache_dir / "bin" / "dune3d_corpus_runner.o"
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

    filtered_cc.extend(["-c", str(src), "-o", str(obj_path)])
    res = subprocess.run(
        filtered_cc, cwd=str(build_dir), capture_output=True, text=True, timeout=60
    )
    if res.returncode != 0:
        raise RuntimeError(f"Failed to compile dune3d_corpus_runner.cpp:\n{res.stderr}")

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

    link_cmd = [
        compile_cmd[0],
        "-o",
        str(out_bin),
        str(obj_path),
        *link_inputs,
        *link_args,
    ]
    res2 = subprocess.run(
        link_cmd, cwd=str(build_dir), capture_output=True, text=True, timeout=60
    )
    if res2.returncode != 0:
        raise RuntimeError(f"Failed to link dune3d_corpus_runner:\n{res2.stderr}")
    return out_bin


def _find_freecad_tools(cache_dir: Path) -> tuple[str | None, Path | None]:
    fc_cmd = os.environ.get("FREECAD_CMD") or shutil.which("freecadcmd")
    so_candidates: list[Path] = []
    if os.environ.get("VERIFIED_BREP_FC_LIB"):
        so_candidates.append(Path(os.environ["VERIFIED_BREP_FC_LIB"]))
    so_candidates.extend(
        [
            cache_dir / "freecad_build" / "libverified_brep_fc.so",
            Path("/tmp/leanqbe_oss_cad_corpus/freecad_build/libverified_brep_fc.so"),
            Path("/tmp/leanqbe_brep_freecad_build/libverified_brep_fc.so"),
        ]
    )
    so_path = next((p for p in so_candidates if p.is_file()), None)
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
    cli, worker = _find_solvespace_bins()
    if not cli and not worker:
        return {
            "id": entry["id"],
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
                input=f"LOAD 1 {model_path}\nQUIT\n",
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
                "id": entry["id"],
                "app": "solvespace",
                "status": "TIMEOUT",
                "elapsed_ms": round((time.monotonic() - t0) * 1000.0, 2),
                "error": f"slvs_studio_worker timeout>{timeout}s",
            }

    step_out = cache_dir / "out" / "solvespace" / f"{entry['id']}.step"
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
    try:
        runner = _ensure_dune3d_corpus_runner(cache_dir)
    except Exception as exc:
        return {
            "id": entry["id"],
            "app": "dune3d",
            "status": "ERROR",
            "error": str(exc),
        }
    if runner is None:
        return {
            "id": entry["id"],
            "app": "dune3d",
            "status": "ERROR",
            "error": "Zero-OCCT Dune 3D build not found (run adapters/dune3d/build_dune3d.sh)",
        }

    step_out = cache_dir / "out" / "dune3d" / f"{entry['id']}.step"
    stl_out = cache_dir / "out" / "dune3d" / f"{entry['id']}.stl"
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
    models = filter_models(manifest["models"], app=args.app, ids=args.id)
    cache_dir = Path(args.cache_dir)

    results: list[dict[str, Any]] = []
    for m in models:
        p = cached_model_path(m, cache_dir)
        if not p.is_file():
            if args.no_fetch:
                results.append(
                    {"id": m["id"], "app": m["app"], "status": "ERROR", "error": "not fetched"}
                )
                continue
            p = fetch_entry(m, cache_dir)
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


def validate_manifest_data(manifest: dict[str, Any]) -> list[str]:
    """Validate oss_cad_corpus.json schema without touching the network."""
    errs: list[str] = []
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
        if not raw_url.startswith("https://"):
            errs.append(f"{tag}: raw_url must use https://")
        if commit and commit not in raw_url:
            errs.append(f"{tag}: raw_url must pin exact commit SHA {commit}")
        if "/Users/" in raw_url or "/home/" in raw_url or "file://" in raw_url:
            errs.append(f"{tag}: raw_url contains forbidden local path")

        path = str(m.get("path", ""))
        if path.startswith("/") or ".." in path.split("/"):
            errs.append(f"{tag}: path must be repo-relative without '..'")
        try:
            detected = cad_inspect.detect_app_from_path(path)
            if app in VALID_APPS and detected != app:
                errs.append(f"{tag}: path extension implies '{detected}', expected '{app}'")
        except ValueError as exc:
            errs.append(f"{tag}: {exc}")

        sz = int(m.get("size_bytes", 0))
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

    return ap


def main(argv: list[str] | None = None) -> int:
    ap = build_parser()
    args = ap.parse_args(argv)
    return int(args.func(args))


if __name__ == "__main__":
    sys.exit(main())
