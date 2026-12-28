"""BioCrypto per-LOC and per-file `.olean.private` budget checker for `audit_olean_bloat.py`."""

from __future__ import annotations

import argparse
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Callable, Sequence

BIOCRYPTO_REL_PREFIX = "LeanQbe/T/Examples/Quartz/Bao1x/Verify/BioCrypto/"
DEFAULT_BIOCRYPTO_MAX_KB_PER_LOC = 4.0
DEFAULT_BIOCRYPTO_MAX_MB = 5.0


@dataclass(frozen=True)
class BioCryptoBudgetItem:
    module: str
    file: str
    loc: int
    priv_bytes: int
    priv_mb: float
    kb_per_loc: float
    exceeds_kb_per_loc: bool
    exceeds_mb: bool
    exceeded: bool
    source: str

    def to_dict(self) -> dict[str, object]:
        return {
            "module": self.module,
            "file": self.file,
            "loc": self.loc,
            "priv_bytes": self.priv_bytes,
            "priv_mb": round(self.priv_mb, 3),
            "kb_per_loc": round(self.kb_per_loc, 3),
            "exceeds_kb_per_loc": self.exceeds_kb_per_loc,
            "exceeds_mb": self.exceeds_mb,
            "exceeded": self.exceeded,
            "source": self.source,
        }


@dataclass(frozen=True)
class BioCryptoBudgetReport:
    base_ref: str | None
    max_kb_per_loc: float
    max_mb: float
    scanned_count: int
    checked_count: int
    unbuilt_count: int
    exceeded_count: int
    exceeded: bool
    items: list[BioCryptoBudgetItem] = field(default_factory=list)
    unbuilt_modules: list[str] = field(default_factory=list)

    def to_dict(self, *, top_n: int = 20) -> dict[str, object]:
        shown = self.items if top_n <= 0 else self.items[:top_n]
        return {
            "base_ref": self.base_ref,
            "max_kb_per_loc": self.max_kb_per_loc,
            "max_mb": self.max_mb,
            "scanned_count": self.scanned_count,
            "checked_count": self.checked_count,
            "unbuilt_count": self.unbuilt_count,
            "exceeded_count": self.exceeded_count,
            "exceeded": self.exceeded,
            "items": [it.to_dict() for it in shown],
            "unbuilt_modules": self.unbuilt_modules if top_n <= 0 else self.unbuilt_modules[:top_n],
        }


def add_biocrypto_args(p: argparse.ArgumentParser) -> None:
    p.add_argument("--check-biocrypto-budget", action="store_true")
    p.add_argument("--fail-on-biocrypto-budget", action="store_true")
    p.add_argument("--fail-on-biocrypto-unbuilt", action="store_true")
    p.add_argument(
        "--biocrypto-max-kb-per-loc",
        type=float,
        default=DEFAULT_BIOCRYPTO_MAX_KB_PER_LOC,
        metavar="KB",
    )
    p.add_argument(
        "--biocrypto-max-mb",
        type=float,
        default=DEFAULT_BIOCRYPTO_MAX_MB,
        metavar="MB",
    )


def wants_biocrypto_check(args: argparse.Namespace) -> bool:
    return bool(
        args.check_biocrypto_budget
        or args.fail_on_biocrypto_budget
        or args.fail_on_biocrypto_unbuilt
    )


def should_fail_biocrypto(args: argparse.Namespace, rep: BioCryptoBudgetReport | None) -> bool:
    return rep is not None and (
        (args.fail_on_biocrypto_budget and rep.exceeded)
        or (args.fail_on_biocrypto_unbuilt and rep.unbuilt_count > 0)
    )


def check_biocrypto_budget(
    root: Path,
    *,
    collect_static_files: Callable[..., list[Path]],
    list_changed_lean_files: Callable[[Path, str], list[Path]],
    iter_lean_files: Callable[[Path], list[Path]],
    scan_and_census_olean_dirs: Callable[..., Any],
    base_ref: str | None = None,
    paths: Sequence[Path] = (),
    max_kb_per_loc: float = DEFAULT_BIOCRYPTO_MAX_KB_PER_LOC,
    max_mb: float = DEFAULT_BIOCRYPTO_MAX_MB,
    olean_dirs: Sequence[tuple[str, Path]] = (),
    fresh_only: bool = True,
) -> BioCryptoBudgetReport:
    """Audit `.olean.private` KB/LOC and MB budgets on changed/selected `BioCrypto/` modules."""
    root_resolved = root.resolve()
    if paths:
        cand_files = collect_static_files(root_resolved, None, paths)
    elif base_ref is not None:
        cand_files = list_changed_lean_files(root_resolved, base_ref)
    else:
        bio_dir = root_resolved / BIOCRYPTO_REL_PREFIX
        cand_files = iter_lean_files(bio_dir) if bio_dir.is_dir() else []

    targets: list[tuple[str, str, int]] = []
    for f in cand_files:
        try:
            rel = f.resolve().relative_to(root_resolved).as_posix()
        except ValueError:
            rel = f.as_posix()
        if not (rel.startswith(BIOCRYPTO_REL_PREFIX) and rel.endswith(".lean")):
            continue
        mod = rel[:-5].replace("/", ".")
        try:
            loc = len(f.read_text(encoding="utf-8", errors="replace").splitlines())
        except OSError:
            continue
        targets.append((mod, rel, loc))

    target_mods = {mod for mod, _, _ in targets}
    stat_by_mod: dict[str, Any] = {}
    if target_mods and olean_dirs:
        stats, _, _, _ = scan_and_census_olean_dirs(
            olean_dirs,
            source_root=root_resolved,
            fresh_only=fresh_only,
            run_census=False,
            count_objs=False,
            collect_matchers=False,
            module_filter=target_mods,
            prefer_local=True,
        )
        stat_by_mod = {s.module: s for s in stats}

    items: list[BioCryptoBudgetItem] = []
    unbuilt: list[str] = []
    for mod, rel, loc in targets:
        st = stat_by_mod.get(mod)
        if st is None or (fresh_only and st.stale) or not st.has_private:
            unbuilt.append(mod)
            continue
        priv_bytes = st.priv_bytes
        priv_mb = priv_bytes / 1_000_000.0
        kb_per_loc = (priv_bytes / 1_000.0) / max(loc, 1)
        ex_kb = kb_per_loc > max_kb_per_loc
        ex_mb = priv_mb > max_mb
        items.append(
            BioCryptoBudgetItem(
                module=mod,
                file=rel,
                loc=loc,
                priv_bytes=priv_bytes,
                priv_mb=priv_mb,
                kb_per_loc=kb_per_loc,
                exceeds_kb_per_loc=ex_kb,
                exceeds_mb=ex_mb,
                exceeded=ex_kb or ex_mb,
                source=st.source,
            )
        )

    items.sort(key=lambda it: (-int(it.exceeded), -it.kb_per_loc, -it.priv_bytes, it.module))
    unbuilt.sort()
    exceeded_count = sum(1 for it in items if it.exceeded)
    return BioCryptoBudgetReport(
        base_ref=base_ref,
        max_kb_per_loc=max_kb_per_loc,
        max_mb=max_mb,
        scanned_count=len(targets),
        checked_count=len(items),
        unbuilt_count=len(unbuilt),
        exceeded_count=exceeded_count,
        exceeded=exceeded_count > 0,
        items=items,
        unbuilt_modules=unbuilt,
    )


def print_biocrypto_budget_report(
    rep: BioCryptoBudgetReport, *, fail_on_unbuilt: bool = False
) -> None:
    failed = rep.exceeded or (fail_on_unbuilt and rep.unbuilt_count > 0)
    status = "FAIL" if failed else "OK"
    scope = f"base={rep.base_ref}" if rep.base_ref else "all"
    print(
        f"biocrypto budget check ({scope}, files={rep.scanned_count}, "
        f"checked={rep.checked_count}, unbuilt={rep.unbuilt_count}, "
        f"limits={rep.max_kb_per_loc:.2f} KB/LOC, {rep.max_mb:.2f} MB): "
        f"{status} (exceeded={rep.exceeded_count})"
    )
    if rep.items:
        print(f"  {'Status':<6} {'Priv MB':>8} {'LOC':>6} {'KB/LOC':>8}  Module")
        for it in rep.items:
            tag = "FAIL" if it.exceeded else "OK"
            reasons: list[str] = []
            if it.exceeds_kb_per_loc:
                reasons.append(f">{rep.max_kb_per_loc:.1f}KB/LOC")
            if it.exceeds_mb:
                reasons.append(f">{rep.max_mb:.1f}MB")
            suffix = f" [{' '.join(reasons)}]" if reasons else ""
            print(
                f"  {tag:<6} {it.priv_mb:8.2f} {it.loc:6d} {it.kb_per_loc:8.2f}  "
                f"{it.module}{suffix}"
            )
    if rep.unbuilt_modules:
        preview = ", ".join(rep.unbuilt_modules[:5])
        more = f" (+{len(rep.unbuilt_modules) - 5} more)" if len(rep.unbuilt_modules) > 5 else ""
        print(f"  unbuilt ({len(rep.unbuilt_modules)}): {preview}{more}")
        if rep.checked_count == 0:
            print(
                "  hint: 0 modules checked (all unbuilt/stale); build targets with "
                "`lake build` or pass `--include-stale` after a rebase."
            )
