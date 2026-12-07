"""Audit orchestration, human/JSON formatting, and CLI runner for `check_firewall.py`."""

from __future__ import annotations

import argparse
import json
import time
from collections.abc import Mapping, Set as AbstractSet
from pathlib import Path

from lean_imports import ImportStmt

from .models import LeakGroupReport, Violation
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
from .rules_modsys import (
    _discover_modsys_files,
    check_h1_hints_firewall,
    check_m1_exec_meta_firewall,
    check_m2_build_cert_imports,
    check_m3_public_meta_allowlist,
    check_m4_proof_public_imports,
    check_m5_import_all_repo_wide,
    check_m6_hub_and_leaf_tests,
)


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
) -> list[LeakGroupReport]:
    """Run firewall checks (`L1-L5`, optional `D1-D2`, `P-Ref`, `P-Spec`, `M1-M6`) against `root`."""
    cache: dict[Path, list[ImportStmt]] = {}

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

    l1_missing = [f for f in l1_files if not (root / f).is_file()]
    l2_missing = [f for f in l2_files if not (root / f).is_file()]
    l3_missing = [f for f in l3_files if not (root / f).is_file()]

    l1_viols = check_direct_lemmas(root, "L1", l1_files, {}, cache)
    l2_viols = check_direct_lemmas(root, "L2", l2_files, {}, cache)
    l3_viols = check_direct_lemmas(root, "L3", l3_files, l3_allowlist, cache)
    l4_missing, l4_viols = check_boundary_files(root, "L4", l4_files, cache)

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

    l5_files, l5_viols = check_l5_param_and_guards(root, cache)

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
    if purity_ref:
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
        spec_files = discover_purity_spec_files(root)
        reports.append(
            LeakGroupReport(
                leak_id="P-Spec",
                label="C0 scopes `Spec/` purity (`0` proofs/deps/meta/cross-Spec/raw-idx/legacy)",
                files=spec_files,
                violations=check_purity_spec_files(root, spec_files, cache),
            )
        )
    all_modsys_files = _discover_modsys_files(root)
    h1_files, h1_viols = check_h1_hints_firewall(
        root, all_modsys_files, cache, gf_claims=hints_gf_claims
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
    m5_report = LeakGroupReport(
        leak_id="M5",
        label="Repo-wide strict `import all` ban (`LeanQbe*` & `LeanQbe*Test`)",
        files=all_modsys_files,
        violations=check_m5_import_all_repo_wide(root, allowlist=m5_allowlist),
        report_only=False,
    )
    if modsys or modsys_report_only:
        m1_files, m1_viols = check_m1_exec_meta_firewall(root, cache)
        m2_files, m2_viols = check_m2_build_cert_imports(root, all_modsys_files, cache)
        m3_viols = check_m3_public_meta_allowlist(root, all_modsys_files, cache)
        m4_files, m4_viols = check_m4_proof_public_imports(root, all_modsys_files, cache)
        m6_viols = check_m6_hub_and_leaf_tests(root, all_modsys_files, cache)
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
            ]
        )
    else:
        reports.extend([h1_report, m5_report])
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
