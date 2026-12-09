"""Audit orchestration, human/JSON formatting, and CLI runner for `check_firewall.py`."""

from __future__ import annotations

import argparse
import json
import os
import time
from collections.abc import Mapping, Set as AbstractSet
from pathlib import Path

from lean_imports import (
    ImportStmt,
    _map_fork_or_inline,
    list_lean_file_strs,
    parse_imports,
    rel_path_to_mod,
)

from .allowlists import (
    M5_KRAKEN_READONLY_ALLOWLIST,
    MODSYS_ROOTS,
    PURITY_REF_PATH_RE,
    PURITY_SPEC_PATH_RE,
    SCOPES,
)
from .models import LeakGroupReport, Violation, load_imports, root_prefix
from .rules_boundaries import (
    check_boundary_files,
    check_direct_lemmas,
    check_l5_param_and_guards,
)
from .rules_data_purity import (
    check_data_proof_files,
    check_purity_ref_files,
    check_purity_spec_files,
    discover_data_proof_files,
    discover_purity_ref_files,
    discover_purity_spec_files,
)
from .rules_jit_tier import check_j1_jit_tier_firewall
from .rules_modsys import (
    _discover_modsys_files,
    check_h1_hints_firewall,
    check_m1_exec_meta_firewall,
    check_m2_build_cert_imports,
    check_m3_public_meta_allowlist,
    check_m4_proof_public_imports,
    check_m5_import_all_repo_wide,
    check_m6_hub_and_leaf_tests,
    check_rb64_a7_firewall,
)


_DEFAULT_DISCOVER_PURITY_REF = discover_purity_ref_files
_DEFAULT_DISCOVER_PURITY_SPEC = discover_purity_spec_files
_DEFAULT_CHECK_M5 = check_m5_import_all_repo_wide
_MODSYS_EXCLUDED_DIRS = frozenset(
    {
        "Kraken",
        "bv_decide_qbe",
        "sundance_tactic",
        "tier1",
        "native",
        "archive",
        ".lake",
        ".git",
    }
)
_M5_EXTRA_DIRS = (
    "LeanQbe/T/Examples/Quartz/Bao1x/Netlist",
    "bv_decide_qbe",
    "sundance_tactic",
    "tier1",
    "attest",
    "examples",
    "bench/grind_checkers",
)
_M5_EXTRA_EXCLUDES = ("native", "archive", "third_party", ".lake", ".git")


def _discover_m5_extra_files(
    root: Path, pfx: str, seen: Mapping[str, str]
) -> list[str]:
    """List `.lean` files in modsys-excluded Tier-1/subpackage dirs for M5."""
    present = tuple(d for d in _M5_EXTRA_DIRS if os.path.isdir(pfx + d))
    if not present:
        return []
    rels = list_lean_file_strs(root, *present, excludes=_M5_EXTRA_EXCLUDES)
    return [
        r
        for r in rels
        if r not in seen
        and not any(part in (".lake", ".git", "archive", "third_party") for part in r.split("/"))
    ]


_PREWARM_ROOT_PFX: str = ""


def _parse_imports_worker(rel: str) -> list[ImportStmt]:
    """Worker: parse header imports for `rel` under `_PREWARM_ROOT_PFX`."""
    _, imps = parse_imports(_PREWARM_ROOT_PFX + rel)
    return imps


def _prewarm_import_cache(
    root: Path,
    rel_files: list[str],
    cache: dict[str, list[ImportStmt]],
) -> None:
    """Populate `cache` in parallel via `_map_fork_or_inline` when many files are uncached."""
    global _PREWARM_ROOT_PFX
    pfx = root_prefix(root)
    missing = [rel for rel in rel_files if (pfx + rel) not in cache]
    if not missing:
        return
    if len(missing) < 256:
        for rel in missing:
            load_imports(pfx + rel, cache)
        return
    prev_pfx = _PREWARM_ROOT_PFX
    _PREWARM_ROOT_PFX = pfx
    try:
        imps_list = _map_fork_or_inline(
            _parse_imports_worker, missing, threshold=256, chunksize=128
        )
    finally:
        _PREWARM_ROOT_PFX = prev_pfx
    for rel, imps in zip(missing, imps_list):
        cache[pfx + rel] = imps


def _all_scopes_under_modsys_roots() -> bool:
    """Return True iff every C0 scope root is covered by `_discover_modsys_files`."""
    for scope in SCOPES:
        parts = [p for p in scope.root.split("/") if p]
        if not parts or parts[0] not in MODSYS_ROOTS:
            return False
        if any(part in _MODSYS_EXCLUDED_DIRS for part in parts):
            return False
    return True


def _check_m5_from_cache(
    root: Path,
    all_files: list[str],
    cache: dict[str, list[ImportStmt]],
    allowlist: AbstractSet[str] | Mapping[str, AbstractSet[str]] | None = None,
) -> list[Violation]:
    """M5: Reuse cached header imports across `all_files` instead of rescanning disk."""
    eff_allowlist = M5_KRAKEN_READONLY_ALLOWLIST if allowlist is None else allowlist
    pfx = root_prefix(root)
    violations: list[Violation] = []
    for rel in all_files:
        for imp in load_imports(pfx + rel, cache):
            if not imp.is_all:
                continue
            if not imp.is_public and not imp.is_meta:
                if isinstance(eff_allowlist, Mapping):
                    if imp.module in eff_allowlist.get(rel, ()):
                        continue
                elif rel in eff_allowlist:
                    continue
            is_bad = imp.is_public or imp.is_meta or imp.module.startswith("LeanQbe")
            kind = "bad-import-all" if is_bad else "import-all"
            prefix = f"{'public ' if imp.is_public else ''}{'meta ' if imp.is_meta else ''}"
            detail = (
                f"forbidden `{prefix}import all {imp.module}`"
                + (" (BAD_IMPORT_ALL)" if is_bad else " (M5 repo-wide ban)")
            )
            violations.append(
                Violation(
                    leak_id="M5",
                    file=rel,
                    line=imp.line,
                    module=imp.module,
                    kind=kind,
                    detail=detail,
                )
            )
    return violations


def run_audit(
    root: Path,
    require_isa: bool = False,
    data_proof: bool = False,
    purity_ref: bool = False,
    purity_spec: bool = False,
    modsys: bool = False,
    modsys_report_only: bool = False,
    m5_allowlist: AbstractSet[str] | Mapping[str, AbstractSet[str]] | None = None,
    ref_gf_theorems: Mapping[str, AbstractSet[str]] | None = None,
    hints_gf_claims: AbstractSet[str] | None = None,
    j1_excluded_subdirs: tuple[str, ...] | None = None,
    j1_native_decide_allowlist: AbstractSet[str] | None = None,
) -> list[LeakGroupReport]:
    """Run firewall checks (`L1-L5`, optional `D1-D2`, `P-Ref`, `P-Spec`, `M1-M6`, `J1`) against `root`."""
    cache: dict[str, list[ImportStmt]] = {}
    path_exists: dict[str, bool] = {}
    pfx = root_prefix(root)
    all_modsys_files = _discover_modsys_files(root)
    _prewarm_import_cache(root, all_modsys_files, cache)
    mod_by_rel = {rel: rel_path_to_mod(rel) for rel in all_modsys_files}

    l1_files = ["LeanQbe/T/MainLemmas.lean"]
    l2_files = ["LeanQbe/T/Amd64/Targ.lean", "LeanQbe/T/Arm64/Targ.lean"]
    l3_files = ["LeanQbe/T/Amd64/TargLemmas.lean", "LeanQbe/T/Arm64/TargLemmas.lean"]
    l4_files = [
        "Main.lean",
        "MainArm64.lean",
        "LeanQbe/T/Amd64/Isa.lean",
        "LeanQbe/T/Arm64/Isa.lean",
    ]

    # Post-P2A, `{Amd64,Arm64}/TargLemmas.lean` must still publicly import the
    # type-only firewall interface `LeanQbe.T.MainLemmas` (`TargetLayout`,
    # `TargetInit`).
    l3_allowlist = {
        "LeanQbe/T/Amd64/TargLemmas.lean": {"LeanQbe.T.MainLemmas"},
        "LeanQbe/T/Arm64/TargLemmas.lean": {"LeanQbe.T.MainLemmas"},
    }

    l1_missing = [f for f in l1_files if (pfx + f) not in cache and not os.path.isfile(pfx + f)]
    l2_missing = [f for f in l2_files if (pfx + f) not in cache and not os.path.isfile(pfx + f)]
    l3_missing = [f for f in l3_files if (pfx + f) not in cache and not os.path.isfile(pfx + f)]

    l1_viols = check_direct_lemmas(root, "L1", l1_files, {}, cache)
    l2_viols = check_direct_lemmas(root, "L2", l2_files, {}, cache)
    l3_viols = check_direct_lemmas(root, "L3", l3_files, l3_allowlist, cache)
    l4_missing, l4_viols = check_boundary_files(
        root, "L4", l4_files, cache, path_exists=path_exists
    )

    if require_isa:
        for rel in l4_missing:
            l4_viols.append(
                Violation(
                    leak_id="L4",
                    file=rel,
                    line=0,
                    module="",
                    kind="missing-isa",
                    detail=f"required pure ISA module missing: {rel}",
                )
            )

    l5_files, l5_viols = check_l5_param_and_guards(
        root, cache, path_exists=path_exists
    )

    reports = [
        LeakGroupReport(
            leak_id="L1",
            label="MainLemmas (`LeanQbe/T/MainLemmas.lean`)",
            files=l1_files,
            missing_files=l1_missing,
            violations=l1_viols,
        ),
        LeakGroupReport(
            leak_id="L2",
            label="Targ (`{Amd64,Arm64}/Targ.lean`)",
            files=l2_files,
            missing_files=l2_missing,
            violations=l2_viols,
        ),
        LeakGroupReport(
            leak_id="L3",
            label="TargLemmas (`{Amd64,Arm64}/TargLemmas.lean`)",
            files=l3_files,
            missing_files=l3_missing,
            violations=l3_viols,
        ),
        LeakGroupReport(
            leak_id="L4",
            label="Main / Isa executable boundary",
            files=l4_files,
            missing_files=l4_missing,
            violations=l4_viols,
        ),
        LeakGroupReport(
            leak_id="L5",
            label="Parametric / CompileGuard firewall",
            files=l5_files,
            missing_files=[],
            violations=l5_viols,
        ),
    ]
    if data_proof:
        dp_files = discover_data_proof_files(root)
        d1_viols, d2_viols = check_data_proof_files(root, dp_files, cache)
        reports.extend(
            [
                LeakGroupReport(
                    leak_id="D1",
                    label="AST/Data -> Proof firewall (`Kissat/Src/*`)",
                    files=dp_files,
                    violations=d1_viols,
                ),
                LeakGroupReport(
                    leak_id="D2",
                    label=(
                        "Spurious printer/legal `meta import` firewall "
                        "(`Kissat/Src/*`)"
                    ),
                    files=dp_files,
                    violations=d2_viols,
                ),
            ]
        )
    scopes_in_modsys = _all_scopes_under_modsys_roots()
    if purity_ref:
        if scopes_in_modsys and discover_purity_ref_files is _DEFAULT_DISCOVER_PURITY_REF:
            ref_files = sorted(
                (rel for rel in all_modsys_files if PURITY_REF_PATH_RE.search(rel)),
                key=lambda s: s.split("/"),
            )
        else:
            ref_files = discover_purity_ref_files(root)
        reports.append(
            LeakGroupReport(
                leak_id="P-Ref",
                label="C0 scopes `Ref/` purity (`0` proofs/tactics, `0` C0/Kraken/Spec/Proof imports)",
                files=ref_files,
                violations=check_purity_ref_files(
                    root, ref_files, cache, gf_theorems=ref_gf_theorems
                ),
            )
        )
    if purity_spec:
        if scopes_in_modsys and discover_purity_spec_files is _DEFAULT_DISCOVER_PURITY_SPEC:
            spec_files = sorted(
                (rel for rel in all_modsys_files if PURITY_SPEC_PATH_RE.search(rel)),
                key=lambda s: s.split("/"),
            )
        else:
            spec_files = discover_purity_spec_files(root)
        reports.append(
            LeakGroupReport(
                leak_id="P-Spec",
                label="C0 scopes `Spec/` purity (`0` proofs/deps/meta/cross-Spec/raw-idx/legacy)",
                files=spec_files,
                violations=check_purity_spec_files(root, spec_files, cache),
            )
        )
    h1_files, h1_viols = check_h1_hints_firewall(
        root,
        all_modsys_files,
        cache,
        gf_claims=hints_gf_claims,
        mod_by_rel=mod_by_rel,
    )
    h1_report = LeakGroupReport(
        leak_id="H1",
        label=(
            "Hints firewall (`Build/*`, `Vibesat/Link/*`, `MainCert*`, `Claims/*` -> "
            "`Live`/`Spill`)"
        ),
        files=h1_files,
        violations=h1_viols,
        report_only=False,
    )
    extra_m5_files = _discover_m5_extra_files(root, pfx, mod_by_rel)
    m5_files = (
        sorted([*all_modsys_files, *extra_m5_files], key=lambda s: s.split("/"))
        if extra_m5_files
        else all_modsys_files
    )
    if check_m5_import_all_repo_wide is _DEFAULT_CHECK_M5:
        if extra_m5_files:
            _prewarm_import_cache(root, extra_m5_files, cache)
        m5_viols = _check_m5_from_cache(
            root, m5_files, cache, allowlist=m5_allowlist
        )
    else:
        m5_viols = check_m5_import_all_repo_wide(root, allowlist=m5_allowlist)
    m5_report = LeakGroupReport(
        leak_id="M5",
        label="Repo-wide strict `import all` ban (`LeanQbe*` & `LeanQbe*Test`)",
        files=m5_files,
        violations=m5_viols,
        report_only=False,
    )
    a7_files, a7_viols = check_rb64_a7_firewall(root, all_modsys_files, cache)
    a7_report = LeakGroupReport(
        leak_id="A7",
        label="RB64 A7-cleanliness (`0` `FastInterp.{Instr,CallBank,Fuse*,Pack64*}` outside bridge)",
        files=a7_files,
        violations=a7_viols,
        report_only=False,
    )
    j1_files, j1_viols = check_j1_jit_tier_firewall(
        root,
        cache,
        modsys_files=all_modsys_files,
        excluded_subdirs=j1_excluded_subdirs,
        native_decide_allowlist=j1_native_decide_allowlist,
        mod_by_rel=mod_by_rel,
    )
    j1_report = LeakGroupReport(
        leak_id="J1",
        label=(
            "Two-tier JIT/VM non-circularity (`0` Tier-0->Attest/Tier-1, "
            "`0` native_decide/bv_decide/sorry, `lean-toolchain` parity)"
        ),
        files=j1_files,
        violations=j1_viols,
        report_only=False,
    )
    if modsys or modsys_report_only:
        m1_files, m1_viols = check_m1_exec_meta_firewall(
            root, cache, all_files=all_modsys_files, path_exists=path_exists
        )
        m2_files, m2_viols = check_m2_build_cert_imports(root, all_modsys_files, cache)
        m3_viols = check_m3_public_meta_allowlist(
            root, all_modsys_files, cache, mod_by_rel=mod_by_rel
        )
        m4_files, m4_viols = check_m4_proof_public_imports(root, all_modsys_files, cache)
        m6_viols = check_m6_hub_and_leaf_tests(
            root, all_modsys_files, cache, mod_by_rel=mod_by_rel
        )
        reports.extend(
            [
                h1_report,
                LeakGroupReport(
                    leak_id="M1",
                    label="Executable-root zero-proof `metaTransTrace` firewall",
                    files=m1_files,
                    violations=m1_viols,
                    report_only=False,
                ),
                LeakGroupReport(
                    leak_id="M2",
                    label="`Build/*` & `*Cert*` elaborator/target import firewall",
                    files=m2_files,
                    violations=m2_viols,
                    report_only=False,
                ),
                LeakGroupReport(
                    leak_id="M3",
                    label="`public meta import` allowlist",
                    files=all_modsys_files,
                    violations=m3_viols,
                    report_only=False,
                ),
                LeakGroupReport(
                    leak_id="M4",
                    label="Proof-only `public import` ban (`Proof/` & `*Lemmas*`)",
                    files=m4_files,
                    violations=m4_viols,
                    report_only=False,
                ),
                m5_report,
                LeakGroupReport(
                    leak_id="M6",
                    label="Hub import ban & leaf-test hygiene (`rdeps == 0`)",
                    files=all_modsys_files,
                    violations=m6_viols,
                    report_only=False,
                ),
                a7_report,
                j1_report,
            ]
        )
    else:
        reports.extend([h1_report, m5_report, a7_report, j1_report])
    return reports


def format_human_report(
    groups: list[LeakGroupReport],
    elapsed_ms: float,
    report_only: bool,
    *,
    max_per_group: int | None = None,
) -> str:
    """Render concise human-readable firewall report."""
    active_leaks = [g for g in groups if g.violations]
    total_viols = sum(len(g.violations) for g in groups)
    strict_viols = sum(
        len(g.violations) for g in groups if not (report_only or g.report_only)
    )
    mode = "report-only" if report_only else "strict"
    lines: list[str] = [
        f"firewall lint ({mode}, {elapsed_ms:.1f}ms): "
        f"{len(active_leaks)}/{len(groups)} leak group(s), "
        f"{total_viols} offending import(s) ({strict_viols} strict)"
    ]
    for g in groups:
        is_ro = report_only or g.report_only
        if g.violations:
            tag = "REPORT" if is_ro else "FAIL"
            status = f"{tag} ({len(g.violations)})"
        else:
            status = "OK"
        lines.append(f"[{g.leak_id}] {status}: {g.label}")
        if g.missing_files:
            lines.append(
                "  note: pre-P2B absent file(s): " + ", ".join(g.missing_files)
            )
        shown = g.violations if max_per_group is None else g.violations[:max_per_group]
        for v in shown:
            loc = f"{v.file}:{v.line}" if v.line > 0 else v.file
            lines.append(f"  - {loc}: {v.detail}")
        if max_per_group is not None and len(g.violations) > max_per_group:
            lines.append(f"  ... ({len(g.violations) - max_per_group} more)")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    """CLI entrypoint for `check_firewall.py`."""
    ap = argparse.ArgumentParser(
        description="Static LeanQbe incrementality-firewall import linter."
    )
    ap.add_argument("--root", default=".", help="Repository root (default: .)")
    ap.add_argument(
        "--report-only",
        action="store_true",
        help="Exit 0 even when firewall leaks are present (pre-P2A reporting).",
    )
    ap.add_argument(
        "--require-isa",
        action="store_true",
        help="Fail if LeanQbe/T/{Amd64,Arm64}/Isa.lean are absent.",
    )
    ap.add_argument(
        "--data-proof",
        action="store_true",
        help=(
            "Enforce AST/Data -> Proof and spurious printer/legal `meta import` "
            "firewalls on `Kissat/Src/*` AST/Data modules."
        ),
    )
    ap.add_argument(
        "--purity-ref",
        action="store_true",
        help=(
            "Enforce Rule `P-Ref` purity on `<scope.root>Ref/*.lean` modules "
            "across C0 scopes (opt-in)."
        ),
    )
    ap.add_argument(
        "--purity-spec",
        action="store_true",
        help=(
            "Enforce Rule `P-Spec` purity on C0 scope `Spec/` and legacy "
            "`Proof/*/Spec*` modules (opt-in)."
        ),
    )
    ap.add_argument(
        "--modsys",
        action="store_true",
        help="Enable Lean 4.37 module-system lints `M1`-`M6` (strict unless `--report-only`).",
    )
    ap.add_argument(
        "--modsys-report-only",
        action="store_true",
        help="Enable `M1`-`M6` in non-failing report-only mode (strict checks still fail).",
    )
    ap.add_argument(
        "--max-per-group",
        type=int,
        default=None,
        help="Optional cap on printed violations per group in human output.",
    )
    ap.add_argument(
        "--json",
        action="store_true",
        help="Emit machine-readable JSON output.",
    )
    args = ap.parse_args(argv)

    t0 = time.perf_counter()
    root = Path(args.root).resolve()
    groups = run_audit(
        root,
        require_isa=args.require_isa,
        data_proof=args.data_proof,
        purity_ref=args.purity_ref,
        purity_spec=args.purity_spec,
        modsys=args.modsys,
        modsys_report_only=args.modsys_report_only,
    )
    elapsed_ms = (time.perf_counter() - t0) * 1000.0

    leak_groups = sum(1 for g in groups if g.violations)
    total_viols = sum(len(g.violations) for g in groups)
    strict_viols = sum(
        len(g.violations) for g in groups if not (args.report_only or g.report_only)
    )

    if args.json:
        payload = {
            "mode": "report-only" if args.report_only else "strict",
            "elapsed_ms": round(elapsed_ms, 2),
            "leak_groups": leak_groups,
            "total_violations": total_viols,
            "strict_violations": strict_viols,
            "groups": [
                {
                    "leak_id": g.leak_id,
                    "label": g.label,
                    "report_only": args.report_only or g.report_only,
                    "files": g.files,
                    "missing_files": g.missing_files,
                    "violations": [
                        {
                            "file": v.file,
                            "line": v.line,
                            "module": v.module,
                            "kind": v.kind,
                            "detail": v.detail,
                        }
                        for v in g.violations
                    ],
                }
                for g in groups
            ],
        }
        print(json.dumps(payload, indent=2))
    else:
        print(
            format_human_report(
                groups,
                elapsed_ms,
                args.report_only,
                max_per_group=args.max_per_group,
            )
        )

    if not args.report_only and strict_viols > 0:
        return 1
    return 0
