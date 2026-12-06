#!/usr/bin/env python3
"""Size-capped LRU garbage collector for the unified Lake artifact cache.

Safety invariants:
  - NEVER deletes any file with hardlink count `st_nlink > 1` (safe while live
    `lake` builds and active worktrees hold hardlinks into the cache).
  - Re-checks `os.lstat(path).st_nlink == 1` immediately before unlinking to
    protect against concurrent `lake` restores.
  - Never follows symlinks and skips `*.tmp` staging files.
  - Cleans up dangling `outputs/<pkg>/*.json` mappings whose referenced
    artifacts were pruned (also only when `st_nlink == 1`).
"""

from __future__ import annotations

import argparse
import json
import os
import sys
import time
from dataclasses import dataclass
from pathlib import Path

GIB = 1024 * 1024 * 1024


@dataclass(frozen=True)
class CacheEntry:
    path: Path
    size: int
    lru_ts: float
    nlink: int
    kind: str  # "artifact" | "output" | "other"


def _toolchain_candidates(tc: str) -> list[str]:
    tc_dir = tc.replace("/", "--").replace(":", "---")
    cands = [tc_dir]
    if ":nightly-" in tc:
        lhs, rhs = tc.split(":", 1)
        if not lhs.endswith("-nightly"):
            alt = f"{lhs}-nightly:{rhs}".replace("/", "--").replace(":", "---")
            cands.append(alt)
    return cands


def resolve_lake_cache_dir(
    root: Path | None = None,
    *,
    env: dict[str, str] | None = None,
    home: Path | None = None,
) -> Path:
    """Resolve the canonical unified `LAKE_CACHE_DIR` matching `common.sh`."""
    cur_env = os.environ if env is None else env
    explicit = cur_env.get("LAKE_CACHE_DIR", "").strip()
    if explicit:
        return Path(explicit)

    eff_home = Path.home() if home is None else home
    elan_home = Path(cur_env.get("ELAN_HOME") or (eff_home / ".elan"))
    repo_root = Path(__file__).resolve().parent.parent if root is None else root
    tc_file = repo_root / "lean-toolchain"
    if tc_file.is_file():
        lines = [ln.strip() for ln in tc_file.read_text(encoding="utf-8").splitlines() if ln.strip()]
        if lines:
            cands = _toolchain_candidates(lines[0])
            for cand in cands:
                cache_path = elan_home / "toolchains" / cand / "lake" / "cache"
                if cache_path.is_dir():
                    return cache_path
            for cand in cands:
                tc_path = elan_home / "toolchains" / cand
                if tc_path.is_dir():
                    return tc_path / "lake" / "cache"

    xdg = Path(cur_env.get("XDG_CACHE_HOME") or (eff_home / ".cache"))
    return xdg / "lake"


def _is_tmp_file(name: str) -> bool:
    return name.endswith(".tmp") or ".tmp." in name


def _extract_output_artifacts(output_json: Path) -> set[str]:
    """Return artifact basenames referenced by a Lake `outputs/<pkg>/*.json` file."""
    try:
        raw = json.loads(output_json.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError, UnicodeDecodeError):
        return set()
    data = raw.get("data") if isinstance(raw, dict) else None
    if not isinstance(data, dict):
        return set()
    names: set[str] = set()
    for val in data.values():
        if isinstance(val, str) and val:
            names.add(val)
        elif isinstance(val, list):
            for item in val:
                if isinstance(item, str) and item:
                    names.add(item)
    return names


def _scan_cache(cache_dir: Path) -> list[CacheEntry]:
    entries: list[CacheEntry] = []
    if not cache_dir.is_dir():
        return entries

    artifacts_dir = cache_dir / "artifacts"
    outputs_dir = cache_dir / "outputs"
    structured = artifacts_dir.is_dir() or outputs_dir.is_dir()

    def _walk_dir(base: Path, kind: str) -> None:
        if not base.is_dir():
            return
        for dirpath, _dirnames, filenames in os.walk(base, followlinks=False):
            dp = Path(dirpath)
            for fn in filenames:
                if _is_tmp_file(fn):
                    continue
                fp = dp / fn
                try:
                    st = os.lstat(fp)
                except OSError:
                    continue
                if not os.path.isfile(fp) or os.path.islink(fp):
                    continue
                entries.append(
                    CacheEntry(
                        path=fp,
                        size=st.st_size,
                        lru_ts=max(st.st_atime, st.st_mtime),
                        nlink=st.st_nlink,
                        kind=kind,
                    )
                )

    if structured:
        _walk_dir(artifacts_dir, "artifact")
        _walk_dir(outputs_dir, "output")
    else:
        _walk_dir(cache_dir, "artifact")
    return entries


def _safe_unlink_if_unlinked(path: Path) -> tuple[bool, int]:
    """Unlink `path` ONLY if its current `st_nlink == 1`. Returns `(deleted, size)`."""
    try:
        st = os.lstat(path)
    except FileNotFoundError:
        return False, 0
    except OSError:
        return False, 0
    if st.st_nlink != 1:
        return False, 0
    try:
        path.unlink()
        return True, st.st_size
    except OSError:
        return False, 0


def run_gc(
    cache_dir: Path,
    *,
    max_bytes: int,
    dry_run: bool = False,
    min_age_seconds: float = 0.0,
    prune_dangling_outputs: bool = True,
    now: float | None = None,
) -> dict[str, object]:
    """Prune unreferenced (`st_nlink == 1`) LRU entries until `<= max_bytes`."""
    cur_now = time.time() if now is None else now
    entries = _scan_cache(cache_dir)

    total_bytes = sum(e.size for e in entries)
    pinned = [e for e in entries if e.nlink > 1]
    pinned_bytes = sum(e.size for e in pinned)

    artifacts_evictable = sorted(
        (
            e
            for e in entries
            if e.kind == "artifact"
            and e.nlink == 1
            and (min_age_seconds <= 0.0 or (cur_now - e.lru_ts) >= min_age_seconds)
        ),
        key=lambda e: (e.lru_ts, str(e.path)),
    )
    outputs_entries = [e for e in entries if e.kind == "output"]

    remaining_bytes = total_bytes
    deleted_artifacts: list[str] = []
    deleted_artifact_names: set[str] = set()
    deleted_outputs: list[str] = []
    skipped_hardlinked_race = 0
    reclaimed_bytes = 0

    for entry in artifacts_evictable:
        if remaining_bytes <= max_bytes:
            break
        if dry_run:
            deleted_artifacts.append(str(entry.path))
            deleted_artifact_names.add(entry.path.name)
            remaining_bytes -= entry.size
            reclaimed_bytes += entry.size
        else:
            ok, sz = _safe_unlink_if_unlinked(entry.path)
            if ok:
                deleted_artifacts.append(str(entry.path))
                deleted_artifact_names.add(entry.path.name)
                remaining_bytes -= sz
                reclaimed_bytes += sz
            else:
                skipped_hardlinked_race += 1

    # Prune output mappings that reference removed artifacts (only st_nlink == 1).
    removed_output_paths: set[Path] = set()
    if prune_dangling_outputs and deleted_artifact_names and outputs_entries:
        for out_entry in outputs_entries:
            if out_entry.nlink != 1:
                continue
            refs = _extract_output_artifacts(out_entry.path)
            if refs and (refs & deleted_artifact_names):
                if dry_run:
                    deleted_outputs.append(str(out_entry.path))
                    removed_output_paths.add(out_entry.path)
                    remaining_bytes -= out_entry.size
                    reclaimed_bytes += out_entry.size
                else:
                    ok, sz = _safe_unlink_if_unlinked(out_entry.path)
                    if ok:
                        deleted_outputs.append(str(out_entry.path))
                        removed_output_paths.add(out_entry.path)
                        remaining_bytes -= sz
                        reclaimed_bytes += sz
                    else:
                        skipped_hardlinked_race += 1

    # If still over budget after pruning all evictable artifacts, prune oldest unlinked outputs.
    if remaining_bytes > max_bytes:
        outputs_evictable = sorted(
            (
                e
                for e in outputs_entries
                if e.nlink == 1
                and e.path not in removed_output_paths
                and (min_age_seconds <= 0.0 or (cur_now - e.lru_ts) >= min_age_seconds)
            ),
            key=lambda e: (e.lru_ts, str(e.path)),
        )
        for out_entry in outputs_evictable:
            if remaining_bytes <= max_bytes:
                break
            if dry_run:
                deleted_outputs.append(str(out_entry.path))
                remaining_bytes -= out_entry.size
                reclaimed_bytes += out_entry.size
            else:
                ok, sz = _safe_unlink_if_unlinked(out_entry.path)
                if ok:
                    deleted_outputs.append(str(out_entry.path))
                    remaining_bytes -= sz
                    reclaimed_bytes += sz
                else:
                    skipped_hardlinked_race += 1

    return {
        "cache_dir": str(cache_dir),
        "dry_run": dry_run,
        "max_bytes": max_bytes,
        "total_files": len(entries),
        "total_bytes": total_bytes,
        "pinned_files": len(pinned),
        "pinned_bytes": pinned_bytes,
        "deleted_artifact_count": len(deleted_artifacts),
        "deleted_output_count": len(deleted_outputs),
        "deleted_artifacts": deleted_artifacts,
        "deleted_outputs": deleted_outputs,
        "skipped_hardlinked_race": skipped_hardlinked_race,
        "reclaimed_bytes": reclaimed_bytes,
        "remaining_bytes": max(0, remaining_bytes),
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Size-capped LRU pruner for Lake artifact cache (skips st_nlink > 1)."
    )
    parser.add_argument(
        "--cache-dir",
        type=Path,
        default=None,
        help="Lake cache directory (defaults to unified LAKE_CACHE_DIR).",
    )
    parser.add_argument(
        "--max-gib",
        type=float,
        default=50.0,
        help="Target maximum cache size in GiB (default: 50.0).",
    )
    parser.add_argument(
        "--max-bytes",
        type=int,
        default=None,
        help="Optional exact byte cap overriding --max-gib.",
    )
    parser.add_argument(
        "--min-age-hours",
        type=float,
        default=0.0,
        help="Only evict unlinked entries older than this many hours (default: 0).",
    )
    parser.add_argument(
        "--no-prune-dangling-outputs",
        action="store_true",
        help="Do not prune outputs/*.json referencing removed artifacts.",
    )
    parser.add_argument(
        "--dry-run",
        action="store_true",
        help="Report planned deletions without removing any files.",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Emit machine-readable JSON report.",
    )
    args = parser.parse_args(argv)

    if args.max_bytes is not None:
        if args.max_bytes < 0:
            parser.error("--max-bytes must be >= 0")
        max_bytes = args.max_bytes
    else:
        if args.max_gib < 0:
            parser.error("--max-gib must be >= 0")
        max_bytes = int(args.max_gib * GIB)

    cache_dir = args.cache_dir if args.cache_dir is not None else resolve_lake_cache_dir()
    report = run_gc(
        cache_dir,
        max_bytes=max_bytes,
        dry_run=args.dry_run,
        min_age_seconds=max(0.0, args.min_age_hours * 3600.0),
        prune_dangling_outputs=not args.no_prune_dangling_outputs,
    )

    if args.json:
        print(json.dumps(report, indent=2))
    else:
        mode = "dry-run" if args.dry_run else "apply"
        print(
            f"lake_cache_gc [{mode}] dir={report['cache_dir']}\n"
            f"  total:     {report['total_bytes'] / GIB:.2f} GiB ({report['total_files']} files)\n"
            f"  pinned:    {report['pinned_bytes'] / GIB:.2f} GiB "
            f"({report['pinned_files']} files with st_nlink > 1)\n"
            f"  cap:       {report['max_bytes'] / GIB:.2f} GiB\n"
            f"  reclaimed: {report['reclaimed_bytes'] / GIB:.2f} GiB "
            f"({report['deleted_artifact_count']} artifacts, "
            f"{report['deleted_output_count']} outputs)\n"
            f"  remaining: {report['remaining_bytes'] / GIB:.2f} GiB"
        )
    return 0


if __name__ == "__main__":
    sys.exit(main())
