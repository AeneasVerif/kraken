#!/usr/bin/env python3
"""Git-diff rdep regression checks and helpers for `scripts/audit_olean_bloat.py`."""

from __future__ import annotations

import bisect
import json
import re
import subprocess
import sys
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

from lean_imports import (  # noqa: E402
    classify_git_edit_kinds,
    collect_lean_rdeps,
    list_lean_files,
    rel_path_to_mod,
)

GIT_SUBPROCESS_TIMEOUT_SEC: float = 30.0
KRAKEN_EXCLUDE_DIRS: frozenset[str] = frozenset({"Kraken", "archive", "bugfinders"})


def _is_excluded_kraken_rel(rel_posix: str) -> bool:
    """Return True for Kraken/ or archive/ paths excluded from LeanQbe bomb checks."""
    norm = rel_posix.lstrip("./")
    if not norm:
        return False
    parts = norm.split("/")
    top = parts[0]
    return top in KRAKEN_EXCLUDE_DIRS or (len(parts) == 1 and top.startswith("Kraken"))


def _reg_item_dict(
    mod: str, cur_b: int, base_b: int | None, delta: int, src: str, k: str
) -> dict[str, object]:
    return {
        "module": mod,
        f"cur_{k}_bytes": cur_b,
        f"base_{k}_bytes": base_b,
        "delta_bytes": delta,
        "delta_mb": round(delta / 1_000_000.0, 3),
        "source": src,
    }


@dataclass(frozen=True)
class PubRegressionItem:
    module: str
    cur_pub_bytes: int
    base_pub_bytes: int | None
    delta_bytes: int
    source: str

    def to_dict(self) -> dict[str, object]:
        return _reg_item_dict(
            self.module, self.cur_pub_bytes, self.base_pub_bytes, self.delta_bytes, self.source, "pub"
        )


@dataclass(frozen=True)
class PrivRegressionItem:
    """Per-module `.olean.private` delta for `check_priv_regression`."""

    module: str
    cur_priv_bytes: int
    base_priv_bytes: int | None
    delta_bytes: int
    source: str

    def to_dict(self) -> dict[str, object]:
        return _reg_item_dict(
            self.module, self.cur_priv_bytes, self.base_priv_bytes, self.delta_bytes, self.source, "priv"
        )


@dataclass(frozen=True)
class _RegressionReportBase:
    base_ref: str
    threshold_mb: float
    rdeps_count: int
    checked_count: int
    unbaselined_count: int
    baseline_kind: str
    total_delta_bytes: int
    max_delta_bytes: int
    exceeded: bool

    @property
    def total_delta_mb(self) -> float:
        return self.total_delta_bytes / 1_000_000.0

    @property
    def new_modules_mb(self) -> float:
        return getattr(self, "new_modules_bytes", 0) / 1_000_000.0

    def to_dict(self, *, top_n: int = 20) -> dict[str, object]:
        shown = self.items if top_n <= 0 else self.items[:top_n]
        new_list = getattr(self, "new_items", [])
        shown_new = new_list if top_n <= 0 else new_list[:top_n]
        del_bytes = int(getattr(self, "deleted_credit_bytes", 0))
        unbuilt = list(getattr(self, "unbuilt_rdeps", []))
        return {
            "base_ref": self.base_ref,
            "threshold_mb": self.threshold_mb,
            "rdeps_count": self.rdeps_count,
            "checked_count": self.checked_count,
            "unbaselined_count": self.unbaselined_count,
            "unbuilt_rdeps_count": int(getattr(self, "unbuilt_rdeps_count", len(unbuilt))),
            "unbuilt_rdeps": unbuilt if top_n <= 0 else unbuilt[:top_n],
            "new_modules_count": int(getattr(self, "new_modules_count", 0)),
            "new_modules_bytes": int(getattr(self, "new_modules_bytes", 0)),
            "new_modules_mb": round(self.new_modules_mb, 3),
            "deleted_modules_count": int(getattr(self, "deleted_modules_count", 0)),
            "deleted_credit_bytes": del_bytes,
            "deleted_credit_mb": round(del_bytes / 1_000_000.0, 3),
            "baseline_kind": self.baseline_kind,
            "total_delta_bytes": self.total_delta_bytes,
            "total_delta_mb": round(self.total_delta_mb, 3),
            "max_delta_mb": round(self.max_delta_bytes / 1_000_000.0, 3),
            "exceeded": self.exceeded,
            "items": [it.to_dict() for it in shown],
            "new_modules": [it.to_dict() for it in shown_new],
        }


@dataclass(frozen=True)
class PubRegressionReport(_RegressionReportBase):
    items: list[PubRegressionItem] = field(default_factory=list)
    new_modules_count: int = 0
    new_modules_bytes: int = 0
    deleted_modules_count: int = 0
    deleted_credit_bytes: int = 0
    new_items: list[PubRegressionItem] = field(default_factory=list)
    unbuilt_rdeps_count: int = 0
    unbuilt_rdeps: list[str] = field(default_factory=list)


@dataclass(frozen=True)
class PrivRegressionReport(_RegressionReportBase):
    """Aggregate `.olean.private` size ratchet report across changed Lean rdeps."""

    items: list[PrivRegressionItem] = field(default_factory=list)
    new_modules_count: int = 0
    new_modules_bytes: int = 0
    deleted_modules_count: int = 0
    deleted_credit_bytes: int = 0
    new_items: list[PrivRegressionItem] = field(default_factory=list)
    unbuilt_rdeps_count: int = 0
    unbuilt_rdeps: list[str] = field(default_factory=list)


def list_changed_lean_files(
    root: Path,
    base_ref: str,
    *,
    exclude_kraken: bool = False,
) -> list[Path]:
    """Return `.lean` files added/copied/modified/renamed relative to `base_ref` (incl. untracked)."""
    cmd = [
        "git",
        "-C",
        str(root),
        "-c",
        "core.quotepath=false",
        "diff",
        "--name-only",
        "--diff-filter=ACMR",
        base_ref,
        "--",
        "*.lean",
    ]
    proc = subprocess.run(
        cmd,
        capture_output=True,
        text=True,
        check=False,
        timeout=GIT_SUBPROCESS_TIMEOUT_SEC,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"git diff against '{base_ref}' failed (exit {proc.returncode}): {proc.stderr.strip()}"
        )
    rel_paths: set[str] = {
        line.strip() for line in proc.stdout.splitlines() if line.strip().endswith(".lean")
    }
    untracked = subprocess.run(
        [
            "git",
            "-C",
            str(root),
            "-c",
            "core.quotepath=false",
            "ls-files",
            "--others",
            "--exclude-standard",
            "--",
            "*.lean",
        ],
        capture_output=True,
        text=True,
        check=False,
        timeout=GIT_SUBPROCESS_TIMEOUT_SEC,
    )
    if untracked.returncode == 0:
        for line in untracked.stdout.splitlines():
            p = line.strip()
            if p.endswith(".lean"):
                rel_paths.add(p)
    result: list[Path] = []
    for rel in sorted(rel_paths):
        if exclude_kraken and _is_excluded_kraken_rel(rel):
            continue
        full = root / rel
        if full.is_file():
            result.append(full)
    return result


def compute_changed_module_rdeps(root: Path, base_ref: str) -> list[str]:
    """Compute Lean reverse-dependency module closure of `.lean` files changed since `base_ref`."""
    changed_files = list_changed_lean_files(root, base_ref)
    if not changed_files:
        return []
    root_resolved = root.resolve()
    seeds: list[str] = []
    rel_by_mod: list[tuple[str, str]] = []
    for p in changed_files:
        try:
            rel = p.resolve().relative_to(root_resolved)
        except ValueError:
            rel = p
        mod = rel_path_to_mod(rel)
        seeds.append(mod)
        rel_by_mod.append((mod, rel.as_posix()))
    kinds_by_rel = classify_git_edit_kinds(
        root_resolved, [rel_s for _, rel_s in rel_by_mod], base_ref
    )
    seed_edit_kinds: dict[str, str] = {
        mod: kinds_by_rel.get(rel_s, "olean") for mod, rel_s in rel_by_mod
    }
    lean_rels = list_lean_files(root_resolved)
    # Include all local modules (empty `barrels`) so hub/barrel edits also propagate to `.olean` rdeps.
    rdeps = collect_lean_rdeps(
        root_resolved,
        seeds,
        lean_rel_paths=lean_rels,
        barrels=frozenset(),
        max_rdeps=None,
        trace_mode="lake",
        edit_kind="olean",
        seed_edit_kinds=seed_edit_kinds,
    )
    return rdeps if rdeps is not None else sorted(set(seeds))


def _load_base_bytes_from_json(json_path: Path, byte_field: str) -> dict[str, int]:
    """Load per-module byte sizes from a prior `audit_olean_bloat.py --json` report."""
    data = json.loads(json_path.read_text(encoding="utf-8"))
    out: dict[str, int] = {}
    for row in data.get("top_oleans", []):
        if (
            isinstance(row, dict)
            and isinstance(row.get("module"), str)
            and isinstance(row.get(byte_field), int)
        ):
            out[row["module"]] = row[byte_field]
    return out


def _load_base_pub_bytes_from_json(json_path: Path) -> dict[str, int]:
    return _load_base_bytes_from_json(json_path, "pub_bytes")


def _load_base_priv_bytes_from_json(json_path: Path) -> dict[str, int]:
    return _load_base_bytes_from_json(json_path, "priv_bytes")


def _module_existed_at_git_ref(root: Path, ref: str, module: str) -> bool:
    rel = module.replace(".", "/") + ".lean"
    proc = subprocess.run(
        ["git", "-C", str(root), "cat-file", "-e", f"{ref}:{rel}"],
        capture_output=True,
        check=False,
        timeout=GIT_SUBPROCESS_TIMEOUT_SEC,
    )
    return proc.returncode == 0


def _collect_deleted_and_renamed_lean_modules(
    root: Path, base_ref: str
) -> tuple[set[str], dict[str, str]]:
    """Return `(deleted_mods, renamed_from_map)` for `.lean` files relative to merge-base."""
    try:
        mb_proc = subprocess.run(
            ["git", "-C", str(root), "merge-base", base_ref, "HEAD"],
            capture_output=True,
            text=True,
            check=False,
            timeout=GIT_SUBPROCESS_TIMEOUT_SEC,
        )
    except (subprocess.TimeoutExpired, OSError):
        return (set(), {})
    diff_base = (
        mb_proc.stdout.strip()
        if mb_proc.returncode == 0 and mb_proc.stdout.strip()
        else base_ref
    )
    proc = subprocess.run(
        [
            "git",
            "-C",
            str(root),
            "-c",
            "core.quotepath=false",
            "diff",
            "-M",
            "--name-status",
            "--diff-filter=DR",
            diff_base,
            "--",
            "*.lean",
        ],
        capture_output=True,
        text=True,
        check=False,
        timeout=GIT_SUBPROCESS_TIMEOUT_SEC,
    )
    if proc.returncode != 0:
        return (set(), {})
    deleted_mods: set[str] = set()
    renamed_from: dict[str, str] = {}
    for raw_line in proc.stdout.splitlines():
        parts = raw_line.strip().split("\t")
        if len(parts) < 2:
            continue
        status = parts[0]
        if status.startswith("R") and len(parts) >= 3:
            old_rel, new_rel = parts[1].strip(), parts[2].strip()
            if old_rel.endswith(".lean") and new_rel.endswith(".lean"):
                old_mod = rel_path_to_mod(Path(old_rel))
                new_mod = rel_path_to_mod(Path(new_rel))
                if (root / new_rel).is_file():
                    renamed_from[new_mod] = old_mod
                elif not (root / old_rel).is_file():
                    deleted_mods.add(old_mod)
        elif status.startswith("D"):
            old_rel = parts[1].strip()
            if old_rel.endswith(".lean") and not (root / old_rel).is_file():
                deleted_mods.add(rel_path_to_mod(Path(old_rel)))
    return (deleted_mods, renamed_from)


def _scan_dir_base_bytes(
    d: Path,
    rdep_set: set[str],
    byte_field: str,
    *,
    source_root: Path | None = None,
    fresh_only: bool = False,
    scan_olean_dirs_fn: Callable[..., Sequence[Any]] | None = None,
) -> dict[str, int]:
    if scan_olean_dirs_fn is None:
        from audit_olean_bloat import scan_olean_dirs as scan_olean_dirs_fn
    require_priv = byte_field == "priv_bytes"
    return {
        s.module: int(getattr(s, byte_field))
        for s in scan_olean_dirs_fn(
            [("explicit", d)],
            source_root=source_root,
            fresh_only=fresh_only,
            module_filter=rdep_set,
        )
        if not (require_priv and not getattr(s, "has_private", True))
    }


def _resolve_warm_root(warm_d: Path) -> Path | None:
    """Strictly resolve `<wt>/.lake/build/lib/lean` to its git worktree root `<wt>` or `None`."""
    try:
        cur = warm_d
        for _ in range(4):
            if cur.is_symlink():
                return None
            cur = cur.parent
        warm_res = warm_d.resolve(strict=True)
    except (OSError, RuntimeError):
        return None
    if not warm_res.is_dir():
        return None
    if len(warm_res.parts) < 5 or warm_res.parts[-4:] != (".lake", "build", "lib", "lean"):
        return None
    warm_root = warm_res.parent.parent.parent.parent
    try:
        git_res = (warm_root / ".git").resolve(strict=True)
    except (OSError, RuntimeError):
        return None
    if not (git_res.is_dir() or git_res.is_file()):
        return None
    return warm_root


def _check_warm_root_stale(root: Path, warm_d: Path, base_ref: str) -> bool:
    """Return True if `warm_d` is invalid, dirty, mismatches `base_ref`, or cannot be verified."""
    warm_root = _resolve_warm_root(warm_d)
    if warm_root is None:
        return True
    try:
        w_proc = subprocess.run(
            ["git", "-C", str(warm_root), "rev-parse", "HEAD"],
            capture_output=True,
            text=True,
            check=False,
            timeout=5,
        )
        b_proc = subprocess.run(
            ["git", "-C", str(root), "rev-parse", f"{base_ref}^{{commit}}"],
            capture_output=True,
            text=True,
            check=False,
            timeout=5,
        )
        st_proc = subprocess.run(
            ["git", "-C", str(warm_root), "status", "--porcelain"],
            capture_output=True,
            text=True,
            check=False,
            timeout=5,
        )
    except (subprocess.TimeoutExpired, OSError):
        return True
    w_sha = w_proc.stdout.strip() if w_proc.returncode == 0 else ""
    b_sha = b_proc.stdout.strip() if b_proc.returncode == 0 else ""
    if not w_sha or not b_sha or w_sha != b_sha:
        return True
    if st_proc.returncode != 0 or st_proc.stdout.strip():
        return True
    return False


def _evaluate_regression(
    root: Path,
    base_ref: str,
    threshold_mb: float,
    cur_stats: Sequence[Any],
    *,
    metric: str,
    report_cls,
    item_cls,
    olean_dirs: Sequence[tuple[str, Path]] = (),
    base_olean_dir: Path | None = None,
    base_json: Path | None = None,
    rdeps: Sequence[str] | None = None,
    missing_existing_base_zero: bool = True,
    scan_olean_dirs_fn: Callable[..., Sequence[Any]] | None = None,
):
    """Shared implementation for `pub` and `priv` rdep regression checks."""
    if scan_olean_dirs_fn is None:
        from audit_olean_bloat import scan_olean_dirs as scan_olean_dirs_fn

    eff_rdeps = list(compute_changed_module_rdeps(root, base_ref) if rdeps is None else rdeps)
    if not eff_rdeps:
        return report_cls(base_ref, threshold_mb, 0, 0, 0, "none", 0, 0, False, [])

    rdep_set = set(eff_rdeps)
    deleted_mods, renamed_from = _collect_deleted_and_renamed_lean_modules(root, base_ref)
    base_lookup_mods = rdep_set | deleted_mods | set(renamed_from.values())
    byte_field = f"{metric}_bytes"

    dirs = {lbl: d for lbl, d in olean_dirs}
    local_d, warm_d = dirs.get("local"), dirs.get("warm")
    bkind, base_map = "none", {}
    if base_json is not None and base_json.is_file():
        bkind, base_map = f"json:{base_json}", _load_base_bytes_from_json(base_json, byte_field)
    elif base_olean_dir is not None and base_olean_dir.is_dir():
        bkind, base_map = (
            f"dir:{base_olean_dir}",
            _scan_dir_base_bytes(
                base_olean_dir, base_lookup_mods, byte_field, scan_olean_dirs_fn=scan_olean_dirs_fn
            ),
        )
    elif local_d is not None and warm_d is not None:
        try:
            same_dir = local_d.resolve(strict=True) == warm_d.resolve(strict=True)
        except (OSError, RuntimeError):
            same_dir = False
        if not same_dir:
            # Trust implicit warm-main-wt only if clean, HEAD == base_ref, and artifacts are fresh.
            warm_root = _resolve_warm_root(warm_d)
            if warm_root is not None and not _check_warm_root_stale(root, warm_d, base_ref):
                bkind, base_map = (
                    f"warm:{warm_d}",
                    _scan_dir_base_bytes(
                        warm_d,
                        base_lookup_mods,
                        byte_field,
                        source_root=warm_root,
                        fresh_only=True,
                        scan_olean_dirs_fn=scan_olean_dirs_fn,
                    ),
                )
            else:
                bkind = f"warm-stale:{warm_d}"

    # Never pull `warm` cache artifacts into `cur_by_mod` (even under explicit `--base-json`/dir).
    cur_by_mod = {
        s.module: s
        for s in cur_stats
        if s.module in rdep_set and s.source != "warm"
    }
    if local_d is not None and local_d.is_dir():
        missing_local = rdep_set - set(cur_by_mod)
        if missing_local:
            for s in scan_olean_dirs_fn(
                [("local", local_d)],
                source_root=root,
                fresh_only=True,
                module_filter=missing_local,
            ):
                cur_by_mod[s.module] = s

    has_baseline = bkind.startswith(("json:", "dir:", "warm:"))
    raw_items: list[tuple[str, int, int | None, int, str]] = []
    new_raw_items: list[tuple[str, int, int | None, int, str]] = []
    unbuilt_rdeps: list[str] = sorted(rdep_set - set(cur_by_mod))
    unbaselined = len(unbuilt_rdeps)
    existing_delta = existing_shrink_credit = max_delta = 0
    new_modules_bytes = deleted_credit_bytes = deleted_modules_count = 0
    consumed_renamed_sources: set[str] = set()
    overwrite_deleted_mods: set[str] = set()
    for mod in sorted(cur_by_mod):
        cur = cur_by_mod[mod]
        if getattr(cur, "stale", False):
            unbuilt_rdeps.append(mod)
            unbaselined += 1
            continue
        if metric == "priv" and not getattr(cur, "has_private", True):
            # Missing `.olean.private` must never yield fake `-base_priv_bytes` negative credit.
            unbuilt_rdeps.append(mod)
            unbaselined += 1
            continue
        cur_bytes = int(getattr(cur, byte_field))
        orig_mod = renamed_from.get(mod)
        base_bytes: int | None = None
        if mod in base_map:
            base_bytes = base_map[mod]
            if orig_mod is not None and orig_mod != mod:
                overwrite_deleted_mods.add(orig_mod)
        elif orig_mod is not None:
            if orig_mod in base_map:
                base_bytes = base_map[orig_mod]
                consumed_renamed_sources.add(orig_mod)
            elif missing_existing_base_zero and bkind.startswith(("dir:", "warm:")):
                base_bytes = 0
                consumed_renamed_sources.add(orig_mod)
        elif has_baseline and not _module_existed_at_git_ref(root, base_ref, mod):
            new_modules_bytes += cur_bytes
            new_raw_items.append((mod, cur_bytes, None, cur_bytes, cur.source))
            continue
        elif missing_existing_base_zero and bkind.startswith(("dir:", "warm:")):
            base_bytes = 0
        if base_bytes is None:
            unbaselined += 1
            continue
        delta = cur_bytes - base_bytes
        existing_delta += delta
        if delta < 0:
            existing_shrink_credit += -delta
        max_delta = max(max_delta, delta)
        raw_items.append((mod, cur_bytes, base_bytes, delta, cur.source))

    if has_baseline:
        skip_renamed = (
            set(renamed_from.values()) - overwrite_deleted_mods
        ) | consumed_renamed_sources
        for dmod in sorted(deleted_mods | overwrite_deleted_mods):
            if dmod not in cur_by_mod and dmod not in skip_renamed and dmod in base_map:
                d_base = base_map[dmod]
                deleted_credit_bytes += d_base
                deleted_modules_count += 1
                raw_items.append((dmod, 0, d_base, -d_base, "deleted"))

    total_credit = existing_shrink_credit + deleted_credit_bytes
    if total_credit > 0:
        # Charge new modules against combined shrink + deleted credit (unclamped) so splitting
        # or delete+recreate cannot manufacture phantom negative credit or hide net growth.
        total_delta = existing_delta - deleted_credit_bytes + new_modules_bytes
        if new_raw_items:
            max_delta = max(max_delta, *(it[3] for it in new_raw_items))
    else:
        total_delta = existing_delta

    unbuilt_rdeps.sort()
    raw_items.sort(key=lambda it: (-it[3], -it[1], it[0]))
    new_raw_items.sort(key=lambda it: (-it[1], it[0]))
    items = [item_cls(m, cb, bb, d, s) for m, cb, bb, d, s in raw_items]
    new_items = [item_cls(m, cb, bb, d, s) for m, cb, bb, d, s in new_raw_items]
    return report_cls(
        base_ref,
        threshold_mb,
        len(eff_rdeps),
        len(items),
        unbaselined,
        bkind,
        total_delta,
        max_delta,
        (total_delta / 1_000_000.0) > threshold_mb,
        items,
        new_modules_count=len(new_items),
        new_modules_bytes=new_modules_bytes,
        deleted_modules_count=deleted_modules_count,
        deleted_credit_bytes=deleted_credit_bytes,
        new_items=new_items,
        unbuilt_rdeps_count=len(unbuilt_rdeps),
        unbuilt_rdeps=unbuilt_rdeps,
    )


def check_pub_regression(
    root: Path,
    base_ref: str,
    threshold_mb: float,
    cur_stats: Sequence[Any],
    *,
    olean_dirs: Sequence[tuple[str, Path]] = (),
    base_olean_dir: Path | None = None,
    base_json: Path | None = None,
    warm_dir: Path | None = None,
    rdeps: Sequence[str] | None = None,
    scan_olean_dirs_fn: Callable[..., Sequence[Any]] | None = None,
) -> PubRegressionReport:
    """Measure public `.olean` byte regression over `git diff` rdeps against `base_ref`."""
    del warm_dir  # Kept in signature for caller compatibility.
    return _evaluate_regression(
        root,
        base_ref,
        threshold_mb,
        cur_stats,
        metric="pub",
        report_cls=PubRegressionReport,
        item_cls=PubRegressionItem,
        olean_dirs=olean_dirs,
        base_olean_dir=base_olean_dir,
        base_json=base_json,
        rdeps=rdeps,
        missing_existing_base_zero=True,
        scan_olean_dirs_fn=scan_olean_dirs_fn,
    )


def check_priv_regression(
    root: Path,
    base_ref: str,
    threshold_mb: float,
    cur_stats: Sequence[Any],
    *,
    olean_dirs: Sequence[tuple[str, Path]] = (),
    base_olean_dir: Path | None = None,
    base_json: Path | None = None,
    warm_dir: Path | None = None,
    rdeps: Sequence[str] | None = None,
    scan_olean_dirs_fn: Callable[..., Sequence[Any]] | None = None,
) -> PrivRegressionReport:
    """Measure `.olean.private` byte regression over `git diff` rdeps against `base_ref`."""
    del warm_dir
    return _evaluate_regression(
        root,
        base_ref,
        threshold_mb,
        cur_stats,
        metric="priv",
        report_cls=PrivRegressionReport,
        item_cls=PrivRegressionItem,
        olean_dirs=olean_dirs,
        base_olean_dir=base_olean_dir,
        base_json=base_json,
        rdeps=rdeps,
        missing_existing_base_zero=False,
        scan_olean_dirs_fn=scan_olean_dirs_fn,
    )


def _print_regression_report(kind: str, report: _RegressionReportBase) -> None:
    status = "FAIL" if report.exceeded else "OK"
    new_cnt = int(getattr(report, "new_modules_count", 0))
    new_part = f"new={new_cnt} (+{report.new_modules_mb:.2f} MB), " if new_cnt > 0 else ""
    unbuilt_cnt = int(getattr(report, "unbuilt_rdeps_count", 0))
    unbuilt_part = f"unbuilt={unbuilt_cnt}, " if unbuilt_cnt > 0 else ""
    print(
        f"{kind} regression check (base={report.base_ref}, "
        f"rdeps={report.rdeps_count}, checked={report.checked_count}, "
        f"{new_part}{unbuilt_part}unbaselined={report.unbaselined_count}, "
        f"baseline={report.baseline_kind}): {status} "
        f"(delta={report.total_delta_mb:+.2f} MB, limit={report.threshold_mb:.2f} MB)"
    )
    for it in report.items[:15]:
        cv = getattr(it, f"cur_{kind}_bytes")
        bv = getattr(it, f"base_{kind}_bytes")
        b_desc = "new" if bv is None else f"{bv / 1e6:.2f}"
        print(f"  {it.delta_bytes / 1e6:+7.2f} MB (cur={cv / 1e6:.2f}, base={b_desc})  {it.module}")


GUILLEMET_RE = re.compile(r"«([^»\n]+)»")
ATTR_CMD_RE = re.compile(r"(?<![A-Za-z0-9_.'])attribute\s*\[")
OPEN_IN_RE = re.compile(
    r"(?<![A-Za-z0-9_.'])open(?:\s+scoped)?\s+([^\n;]*?)\bin(?![A-Za-z0-9_'])"
)
DECL_START_RE = re.compile(
    r"(?m)^(?:@[A-Za-z0-9_.\[\] ,:=]+\s+)*"
    r"(?:(?:public|private|protected|noncomputable|partial|unsafe|local|scoped|meta)\s+)*"
    r"(?:theorem|lemma|def|abbrev|instance|example)\b"
    r"(?:\s+([A-Za-z_][A-Za-z0-9_.'?!]*))?"
)
SIMPLE_IDENT_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_'?!]*")
LOCAL_LET_RE = re.compile(
    r"(?<![A-Za-z0-9_.'])(?:let(?:\s+rec)?|let_fun|letI)\s+([A-Za-z_][A-Za-z0-9_'?!]*)(?![A-Za-z0-9_.'])"
)
LOCAL_TUPLE_BINDER_RE = re.compile(
    r"(?<![A-Za-z0-9_.'])(?:let|obtain|rcases)\s+[^:=\n]*?⟨([^⟩\n]+)⟩"
)
LOCAL_HAVE_RE = re.compile(
    r"(?<![A-Za-z0-9_.'])(?:have|haveI|suffices)\s+([A-Za-z_][A-Za-z0-9_'?!]*)\s*(?::|:=|←)"
)
LOCAL_INTRO_RE = re.compile(
    r"(?<![A-Za-z0-9_.'])(?:intro|intros)\s+([^\n;·⊢:=]+)"
)
LOCAL_PARAM_RE = re.compile(
    r"[\(\{]\s*([A-Za-z_][A-Za-z0-9_'?!]*(?:\s+[A-Za-z_][A-Za-z0-9_'?!]*)*)\s*:"
)
LOCAL_FUN_RE = re.compile(
    r"(?<![A-Za-z0-9_.'])(?:fun|λ)\s+([A-Za-z_][A-Za-z0-9_'?!]*(?:\s+[A-Za-z_][A-Za-z0-9_'?!]*)*)\s*=>"
)
_ATTR_STOP_KW_RE = re.compile(
    r"^(?:theorem|lemma|def|abbrev|instance|example|structure|inductive|class|"
    r"attribute|section|namespace|end|open|export|private|public|protected|"
    r"noncomputable|partial|unsafe|set_option|variable|universe|#|@)\b"
)


def _skip_ws(text: str, pos: int) -> int:
    n = len(text)
    while pos < n and text[pos] in " \t\r\n":
        pos += 1
    return pos


def _skip_balanced(text: str, pos: int, open_ch: str, close_ch: str) -> int:
    """Given `text[pos] == open_ch`, return index just after matching `close_ch` (or len)."""
    n = len(text)
    depth = 0
    while pos < n:
        c = text[pos]
        if c == open_ch:
            depth += 1
        elif c == close_ch:
            depth -= 1
            if depth == 0:
                return pos + 1
        pos += 1
    return n


def _strip_guillemets(s: str) -> str:
    return GUILLEMET_RE.sub(r"\1", s) if "«" in s else s


def _parse_open_clause(clause: str) -> list[tuple[str, frozenset[str] | None, frozenset[str]]]:
    """Parse Lean `open` targets into `(namespace, only_names_or_None, hidden_names)`."""
    s = _strip_guillemets(clause).strip()
    m_hide = re.match(r"^([A-Za-z_][A-Za-z0-9_.]*)\s+hiding\s+(.+)$", s)
    if m_hide:
        return [(m_hide.group(1), None, frozenset(SIMPLE_IDENT_RE.findall(m_hide.group(2))))]
    if re.match(r"^[A-Za-z_][A-Za-z0-9_.]*\s+renaming\b", s):
        return []
    out: list[tuple[str, frozenset[str] | None, frozenset[str]]] = []
    pos, n = 0, len(s)
    while pos < n:
        pos = _skip_ws(s, pos)
        if pos >= n:
            break
        m_id = re.match(r"[A-Za-z_][A-Za-z0-9_.]*", s[pos:])
        if not m_id:
            pos += 1
            continue
        ns = m_id.group(0)
        pos += len(ns)
        pos = _skip_ws(s, pos)
        if pos < n and s[pos] == "(":
            end = _skip_balanced(s, pos, "(", ")")
            out.append((ns, frozenset(SIMPLE_IDENT_RE.findall(s[pos + 1 : end - 1])), frozenset()))
            pos = end
        else:
            out.append((ns, None, frozenset()))
    return out


def _collect_open_in_spans(
    stripped: str,
) -> list[tuple[int, int, list[tuple[str, frozenset[str] | None, frozenset[str]]]]]:
    """Collect `(start, end, parsed_opens)` spans for `open ... in` constructs."""
    if "open" not in stripped:
        return []
    spans: list[tuple[int, int, list[tuple[str, frozenset[str] | None, frozenset[str]]]]] = []
    n = len(stripped)
    for m in OPEN_IN_RE.finditer(stripped):
        parsed = _parse_open_clause(m.group(1))
        if not parsed:
            continue
        line_start = stripped.rfind("\n", 0, m.start()) + 1
        open_col = m.start() - line_start
        line_end = stripped.find("\n", m.end())
        if line_end == -1:
            line_end = n
        after_in = stripped[m.end() : line_end].strip()
        end_pos = line_end
        cur = line_end + 1
        if after_in:
            while cur < n:
                nxt = stripped.find("\n", cur)
                if nxt == -1:
                    nxt = n
                ln = stripped[cur:nxt]
                if not ln.strip():
                    cur = nxt + 1
                    continue
                if len(ln) - len(ln.lstrip(" \t")) > open_col:
                    end_pos = nxt
                    cur = nxt + 1
                else:
                    break
        else:
            saw_head = False
            while cur < n:
                nxt = stripped.find("\n", cur)
                if nxt == -1:
                    nxt = n
                ln = stripped[cur:nxt]
                if not ln.strip():
                    cur = nxt + 1
                    continue
                indent = len(ln) - len(ln.lstrip(" \t"))
                if open_col == 0:
                    if not saw_head:
                        saw_head = True
                        end_pos = nxt
                        cur = nxt + 1
                    elif indent > 0:
                        end_pos = nxt
                        cur = nxt + 1
                    else:
                        break
                elif indent >= open_col:
                    end_pos = nxt
                    cur = nxt + 1
                else:
                    break
        spans.append((m.end(), end_pos, parsed))
    return spans


def _attr_adds_simp(attr_body: str) -> bool:
    """Return True if an `attribute [...]` list adds `simp` (not `-simp` or `t_step_simp`)."""
    depth = 0
    start = 0
    parts: list[str] = []
    for i, ch in enumerate(attr_body):
        if ch in "([{⟨«":
            depth += 1
        elif ch in ")]}⟩»" and depth > 0:
            depth -= 1
        elif ch == "," and depth == 0:
            parts.append(attr_body[start:i])
            start = i + 1
    parts.append(attr_body[start:])
    for raw in parts:
        toks = _strip_guillemets(raw).strip().split()
        idx = 0
        while idx < len(toks) and toks[idx] in ("local", "scoped"):
            idx += 1
        if idx < len(toks) and toks[idx] == "simp":
            return True
    return False


def _iter_attr_simp_targets(stripped: str) -> Iterable[tuple[int, int, str]]:
    """Yield `(attr_pos, targets_offset, targets_text)` for `attribute [... simp ...] ...`."""
    if "attribute" not in stripped:
        return
    n = len(stripped)
    for m in ATTR_CMD_RE.finditer(stripped):
        b_start = m.end() - 1
        b_end = _skip_balanced(stripped, b_start, "[", "]")
        if not _attr_adds_simp(stripped[b_start + 1 : b_end - 1]):
            continue
        attr_col = m.start() - (stripped.rfind("\n", 0, m.start()) + 1)
        line_end = stripped.find("\n", b_end)
        if line_end == -1:
            line_end = n
        end_pos = line_end
        semi = stripped.find(";", b_end, line_end)
        if semi != -1:
            yield (m.start(), b_end, stripped[b_end:semi])
            continue
        cur = line_end + 1
        while cur < n:
            nxt = stripped.find("\n", cur)
            if nxt == -1:
                nxt = n
            ln = stripped[cur:nxt]
            s_ln = ln.strip()
            if not s_ln or _ATTR_STOP_KW_RE.match(s_ln):
                break
            if len(ln) - len(ln.lstrip(" \t")) <= attr_col:
                break
            semi = stripped.find(";", cur, nxt)
            if semi != -1:
                end_pos = semi
                break
            end_pos = nxt
            cur = nxt + 1
        yield (m.start(), b_end, stripped[b_end:end_pos])


def _build_detailed_scope_index(
    stripped: str,
) -> tuple[list[int], list[list[tuple[str, frozenset[str] | None, frozenset[str]]]]]:
    """Track non-`in` `namespace`/`open` scopes with optional `(only)` / `hiding` filters."""
    offsets: list[int] = [0]
    snapshots: list[list[tuple[str, frozenset[str] | None, frozenset[str]]]] = [[]]
    ns_stack: list[str] = []
    block_stack: list[tuple[str, list[str]]] = []
    open_stack: list[list[tuple[str, frozenset[str] | None, frozenset[str]]]] = [[]]

    def _snap() -> list[tuple[str, frozenset[str] | None, frozenset[str]]]:
        active: list[tuple[str, frozenset[str] | None, frozenset[str]]] = [
            (".".join(ns_stack[:i]), None, frozenset()) for i in range(1, len(ns_stack) + 1)
        ]
        for frame in open_stack:
            active.extend(frame)
        return active

    pos = 0
    for raw_line in stripped.splitlines(keepends=True):
        s = raw_line.strip()
        changed = False
        if s:
            m_ns = re.match(r"^namespace\s+([A-Za-z_«][A-Za-z0-9_.«»]*)\b", s)
            if m_ns:
                parts = _strip_guillemets(m_ns.group(1)).split(".")
                block_stack.append(("namespace", parts))
                ns_stack.extend(parts)
                open_stack.append([])
                changed = True
            elif (
                m_sec := re.match(
                    r"^(?:@\[[^\]]*\]\s*)*(?:(?:public|private|noncomputable|meta)\s+)*"
                    r"section(?:\s+([A-Za-z_][A-Za-z0-9_.]*))?\s*$",
                    s,
                )
            ) is not None:
                sec_parts = m_sec.group(1).split(".") if m_sec.group(1) else []
                block_stack.append(("section", sec_parts))
                open_stack.append([])
                changed = True
            elif re.match(
                r"^(?:@\[[^\]]*\]\s*)*(?:(?:public|private|noncomputable|meta)\s+)*mutual\s*$",
                s,
            ):
                block_stack.append(("mutual", []))
                open_stack.append([])
                changed = True
            elif (m_end := re.match(r"^end(?:\s+([A-Za-z_«][A-Za-z0-9_.«»]*))?\s*$", s)) is not None:
                if block_stack:
                    end_name = _strip_guillemets(m_end.group(1)) if m_end.group(1) else None
                    if end_name is None:
                        kind, parts = block_stack.pop()
                        if kind == "namespace" and parts:
                            del ns_stack[-len(parts) :]
                        if len(open_stack) > 1:
                            open_stack.pop()
                        changed = True
                    else:
                        ep = end_name.split(".")
                        kind, parts = block_stack[-1]
                        if kind == "section" and parts == ep:
                            block_stack.pop()
                            if len(open_stack) > 1:
                                open_stack.pop()
                            changed = True
                        elif kind == "namespace" and len(ep) <= len(ns_stack) and ns_stack[-len(ep) :] == ep:
                            del ns_stack[-len(ep) :]
                            if parts == ep:
                                block_stack.pop()
                                if len(open_stack) > 1:
                                    open_stack.pop()
                            elif len(ep) < len(parts) and parts[-len(ep) :] == ep:
                                block_stack[-1] = ("namespace", parts[: -len(ep)])
                            else:
                                rem = len(ep)
                                while rem > 0 and block_stack and block_stack[-1][0] == "namespace":
                                    _, bparts = block_stack.pop()
                                    if len(open_stack) > 1:
                                        open_stack.pop()
                                    rem -= len(bparts)
                            changed = True
            elif (m_op := re.match(r"^(?:open(?:\s+scoped)?|export)\s+(.+)$", s)) is not None:
                # `open ... in` is handled by `_collect_open_in_spans` so it never leaks.
                if not re.search(r"\bin(?![A-Za-z0-9_'])", m_op.group(1)):
                    for ns, only, hidden in _parse_open_clause(m_op.group(1)):
                        open_stack[-1].append((ns, only, hidden))
                        for i in range(1, len(ns_stack) + 1):
                            open_stack[-1].append((".".join(ns_stack[:i]) + "." + ns, only, hidden))
                    changed = True
        if changed:
            offsets.append(pos)
            snapshots.append(_snap())
        pos += len(raw_line)
    return offsets, snapshots


def _build_scope_index(stripped: str) -> tuple[list[int], list[frozenset[str]]]:
    """Build per-offset active Lean namespace/`open` scope snapshots from stripped source."""
    offsets, detailed = _build_detailed_scope_index(stripped)
    return offsets, [frozenset(ns for ns, _, _ in snap) for snap in detailed]


def _match_open_bomb(
    pos: int,
    tok: str,
    open_map: Mapping[str, tuple[str, ...]],
    open_in_spans: Sequence[tuple[int, int, list[tuple[str, frozenset[str] | None, frozenset[str]]]]],
    detailed_scopes: tuple[list[int], list[list[tuple[str, frozenset[str] | None, frozenset[str]]]]],
) -> str | None:
    s_offs, s_snaps = detailed_scopes
    s_idx = bisect.bisect_right(s_offs, pos) - 1
    active: list[tuple[str, frozenset[str] | None, frozenset[str]]] = (
        list(s_snaps[s_idx]) if s_idx >= 0 else []
    )
    for sp_start, sp_end, opens in open_in_spans:
        if sp_start <= pos <= sp_end:
            active.extend(opens)
    for ns, only, hidden in active:
        tail = ns.rsplit(".", 1)[-1]
        members = open_map.get(tail)
        if members is not None and tok in members:
            if (only is None or tok in only) and tok not in hidden:
                return f"{tail}.{tok}"
    return None


def _build_decl_index(stripped: str) -> tuple[list[int], list[str]]:
    """Index top-level declaration start offsets and names in stripped Lean source."""
    starts: list[int] = []
    names: list[str] = []
    for m in DECL_START_RE.finditer(stripped):
        starts.append(m.start())
        names.append(m.group(1) or "")
    return starts, names


def _collect_local_binders_before(
    stripped: str,
    decl_start: int,
    pos: int,
) -> set[str]:
    """Collect unqualified local binder names (`let`, `have`, `intro`, params, `fun`) before `pos`."""
    if pos <= decl_start:
        return set()
    seg = stripped[decl_start:pos]
    binders: set[str] = set()
    for m in LOCAL_LET_RE.finditer(seg):
        binders.add(m.group(1))
    for m in LOCAL_TUPLE_BINDER_RE.finditer(seg):
        for ident in SIMPLE_IDENT_RE.findall(m.group(1)):
            if ident not in ("_", "rfl"):
                binders.add(ident)
    for m in LOCAL_HAVE_RE.finditer(seg):
        binders.add(m.group(1))
    for m in LOCAL_INTRO_RE.finditer(seg):
        for tok in m.group(1).split():
            if SIMPLE_IDENT_RE.fullmatch(tok) and tok != "_":
                binders.add(tok)
            else:
                break
    for m in LOCAL_FUN_RE.finditer(seg):
        for ident in SIMPLE_IDENT_RE.findall(m.group(1)):
            if ident != "_":
                binders.add(ident)
    sig_end = seg.find(":=")
    sig = seg if sig_end == -1 else seg[:sig_end]
    for m in LOCAL_PARAM_RE.finditer(sig):
        for ident in SIMPLE_IDENT_RE.findall(m.group(1)):
            if ident != "_":
                binders.add(ident)
    return binders
