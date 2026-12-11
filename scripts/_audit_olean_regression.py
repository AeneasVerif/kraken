#!/usr/bin/env python3
"""Git-diff rdep regression checks and helpers for `scripts/audit_olean_bloat.py`."""

from __future__ import annotations

import json
import subprocess
import sys
from collections.abc import Callable, Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

from lean_imports import (  # noqa: E402
    classify_git_edit_kind,
    collect_lean_rdeps,
    list_lean_files,
    rel_path_to_mod,
)

GIT_SUBPROCESS_TIMEOUT_SEC: float = 30.0
KRAKEN_EXCLUDE_DIRS: frozenset[str] = frozenset({"Kraken", "archive"})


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
        return {
            "base_ref": self.base_ref,
            "threshold_mb": self.threshold_mb,
            "rdeps_count": self.rdeps_count,
            "checked_count": self.checked_count,
            "unbaselined_count": self.unbaselined_count,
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


@dataclass(frozen=True)
class PrivRegressionReport(_RegressionReportBase):
    """Aggregate `.olean.private` size ratchet report across changed Lean rdeps."""

    items: list[PrivRegressionItem] = field(default_factory=list)
    new_modules_count: int = 0
    new_modules_bytes: int = 0
    deleted_modules_count: int = 0
    deleted_credit_bytes: int = 0
    new_items: list[PrivRegressionItem] = field(default_factory=list)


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
        ["git", "-C", str(root), "ls-files", "--others", "--exclude-standard", "--", "*.lean"],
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
    seed_edit_kinds: dict[str, str] = {}
    for p in changed_files:
        try:
            rel = p.resolve().relative_to(root_resolved)
        except ValueError:
            rel = p
        mod = rel_path_to_mod(rel)
        seeds.append(mod)
        seed_edit_kinds[mod] = classify_git_edit_kind(root_resolved, rel.as_posix(), base_ref)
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
    """Return `(deleted_mods, renamed_from_map)` for `.lean` files relative to `base_ref`."""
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
            base_ref,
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
    scan_olean_dirs_fn: Callable[..., Sequence[Any]] | None = None,
) -> dict[str, int]:
    if scan_olean_dirs_fn is None:
        from audit_olean_bloat import scan_olean_dirs as scan_olean_dirs_fn
    return {
        s.module: int(getattr(s, byte_field))
        for s in scan_olean_dirs_fn(
            [("explicit", d)], source_root=None, fresh_only=False, module_filter=rdep_set
        )
    }


def _check_warm_root_stale(root: Path, warm_d: Path, base_ref: str) -> bool:
    """Return True if `warm_d` sits in a git worktree whose HEAD mismatches `base_ref` or cannot be verified."""
    warm_root = warm_d.resolve().parent.parent.parent.parent  # <wt>/.lake/build/lib/lean -> <wt>
    if not (warm_root / ".git").exists():
        return False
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
    except (subprocess.TimeoutExpired, OSError):
        return True
    w_sha = w_proc.stdout.strip() if w_proc.returncode == 0 else ""
    b_sha = b_proc.stdout.strip() if b_proc.returncode == 0 else ""
    return not w_sha or not b_sha or w_sha != b_sha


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
    elif local_d is not None and warm_d is not None and local_d.resolve() != warm_d.resolve():
        # Only trust an implicit warm-main-wt git worktree as baseline if its HEAD matches base_ref.
        if not _check_warm_root_stale(root, warm_d, base_ref):
            bkind, base_map = (
                f"warm:{warm_d}",
                _scan_dir_base_bytes(
                    warm_d, base_lookup_mods, byte_field, scan_olean_dirs_fn=scan_olean_dirs_fn
                ),
            )
        else:
            bkind = f"warm-stale:{warm_d}"

    warm_stale_active = bkind.startswith("warm-stale:")
    comparing_against_warm = bkind.startswith("warm:") or (
        warm_d is not None
        and base_olean_dir is not None
        and base_olean_dir.is_dir()
        and base_olean_dir.resolve() == warm_d.resolve()
    )
    cur_by_mod = {
        s.module: s
        for s in cur_stats
        if s.module in rdep_set
        and not ((comparing_against_warm or warm_stale_active) and s.source == "warm")
    }
    if (comparing_against_warm or warm_stale_active) and local_d is not None and local_d.is_dir():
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
    unbaselined = existing_delta = max_delta = 0
    new_modules_bytes = deleted_credit_bytes = deleted_modules_count = 0
    for mod in sorted(cur_by_mod):
        cur = cur_by_mod[mod]
        cur_bytes = int(getattr(cur, byte_field))
        orig_mod = renamed_from.get(mod)
        base_bytes: int | None = None
        if mod in base_map:
            base_bytes = base_map[mod]
        elif orig_mod is not None:
            if orig_mod in base_map:
                base_bytes = base_map[orig_mod]
            elif missing_existing_base_zero and bkind.startswith(("dir:", "warm:")):
                base_bytes = 0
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
        max_delta = max(max_delta, delta)
        raw_items.append((mod, cur_bytes, base_bytes, delta, cur.source))

    if has_baseline:
        renamed_sources = set(renamed_from.values())
        for dmod in sorted(deleted_mods):
            if dmod not in cur_by_mod and dmod not in renamed_sources and dmod in base_map:
                d_base = base_map[dmod]
                deleted_credit_bytes += d_base
                deleted_modules_count += 1
                raw_items.append((dmod, 0, d_base, -d_base, "deleted"))

    net_deleted_credit = max(0, deleted_credit_bytes - new_modules_bytes)
    total_delta = existing_delta - net_deleted_credit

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
    print(
        f"{kind} regression check (base={report.base_ref}, "
        f"rdeps={report.rdeps_count}, checked={report.checked_count}, "
        f"{new_part}unbaselined={report.unbaselined_count}, "
        f"baseline={report.baseline_kind}): {status} "
        f"(delta={report.total_delta_mb:+.2f} MB, limit={report.threshold_mb:.2f} MB)"
    )
    for it in report.items[:15]:
        cv = getattr(it, f"cur_{kind}_bytes")
        bv = getattr(it, f"base_{kind}_bytes")
        b_desc = "new" if bv is None else f"{bv / 1e6:.2f}"
        print(f"  {it.delta_bytes / 1e6:+7.2f} MB (cur={cv / 1e6:.2f}, base={b_desc})  {it.module}")
