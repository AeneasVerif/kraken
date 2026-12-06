#!/usr/bin/env python3
"""Read-only stdlib checker for LeanQbe/Claims/ reference hygiene, line caps, and ISA parity.

Checks:
  1. Zero references to non-existent LeanQbe/Claims/*.lean files (e.g., stale `AsmAndJit` /
     `AsmAndJit.lean`) anywhere in `LeanQbe/Claims/**/*.lean` (including docstrings/comments).
  2. Every `LeanQbe/Claims/{Core,X64,Arm64}/*.lean` file stays <= 400 lines (`CLAIMS_MAX_LINES`).
  3. 1-to-1 file-set parity between `LeanQbe/Claims/X64/` and `LeanQbe/Claims/Arm64/`.
  4. Required headline/spec-restatement parity plus full normalized X64-vs-Arm64 declaration
     parity against an explicit, documented allowlist (with stale-entry detection).
"""

from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path


CLAIMS_MAX_LINES = 400

# Known removed/stale Claims module stems forbidden even without a `.lean` suffix.
FORBIDDEN_STALE_CLAIMS_STEMS: tuple[str, ...] = ("AsmAndJit",)

_LEAN_REF_RE = re.compile(r"([A-Za-z0-9_/{},.-]+\.lean)\b")
_BRACE_RE = re.compile(r"\{([^{}]+)\}")
_DECL_RE = re.compile(
    r"^\s{0,2}(?:@\[[^\]]*\]\s*)*(?:(public|protected|private)\s+)?(theorem|abbrev)\s+"
    r"([^\s:(\[{⟨]+)"
)

# Key headlines & spec restatements that MUST exist on BOTH X64 and Arm64 (normalized names).
REQUIRED_BOTH_ISA: dict[str, tuple[str, ...]] = {
    "Bitblast.lean": (
        "bvsolvebytesspec_def",
        "bvsolvetrivialunsatcond_def",
        "bvsolvebytesariscaspec_def",
        "kb_ARCH_bound_le",
        "kb_ARCH_emit_eq",
        "kb_ARCH_fnSpec",
        "kb_ARCH_unsat_of_host",
        "kb_ARCH_nv_unsat_run",
        "ba_ARCH_legalSigAll",
        "ba_ARCH_bound_le",
        "ba_ARCH_bounds_le",
        "ba_ARCH_emit_eq",
        "ba_ARCH_linked_certScc_fnSpec",
        "ba_ARCH_unsat_eventually",
        "ba_ARCH_unsat_nv",
        "ba_ARCH_terminates_nv",
    ),
    "Compiler.lean": (
        "compile_ARCH_sound",
        "linkedCert_ARCH_fnSpec",
        "isEven_ARCH_correct",
        "tracer_ARCH_correct",
    ),
    "Determinism.lean": (
        "detbuffersok_def",
        "extractsolvermodel_def",
        "kissatscalarbyteseq_def",
        "vibesatscalarbyteseq_def",
        "archkissatabi_det_def",
        "kissat_solve_bytes_det_ARCH",
        "kissat_solve_bytes_zero_work_det_ARCH",
        "bv_solve_bytes_det_ARCH",
        "bv_solve_bytes_zero_work_det_ARCH",
        "vibesat_solve_bytes_det_ARCH",
        "vibesat_solve_bytes_zero_work_det_ARCH",
    ),
    "KissatFidelity.lean": (
        "solvebytespost_def",
        "solvebytesspec_def",
        "fullEnv_entry_of_solveBytesSpec",
        "solvebytespostdual_def",
        "solvebytesdualspec_def",
        "fullEnv_entry_of_solveBytesDualSpec",
        "entry_bound",
        "module_fnspec",
        "solve_bytes_unsat_ARCH",
        "unsat_correct",
        "run_unsat",
        "run_unsat_php",
        "run_sat",
        "fid_ARCH_emit_eq",
        "fid_ARCH_obj_sound",
        "fid_ARCH_obj_sound_aligned",
    ),
}

# Explicit, documented allowlist for ISA-asymmetric declarations (keyed by filename).
# Each side maps to normalized declaration keys (see `normalize_decl_name`).
# Stale entries (already brought into parity) are reported as errors so this list only shrinks.
ISA_PARITY_ALLOWLIST: dict[str, dict[str, dict[str, str]]] = {
    "AsmV2.lean": {
        "x64_only": {
            "xedkrakendecoderel_def": "x86-64 Intel XED vendor decode relation",
        },
        "arm64_only": {
            "armxmlkrakendecoderel_def": "AArch64 ISA_A64_xml vendor decode relation",
        },
    },
    "Bitblast.lean": {
        "x64_only": {
            "arch_defined_def": "X64 KeyDefinitions restatement of x64Target.Defined",
            "arch_fnspec_def": "X64 KeyDefinitions restatement of x64Target.FnSpec",
            "kb_ARCH_legalSigAll": "X64 kbCert signature-legality helper not restated on Arm64",
        },
        "arm64_only": {},
    },
    "BitblastKb.lean": {
        "x64_only": {
            "arch_fnspec_def": "X64 KeyDefinitions restatement of x64Target.FnSpec",
        },
        "arm64_only": {},
    },
    "CecFrontDoor.lean": {
        "x64_only": {},
        "arm64_only": {
            "cecFd_ARCH_bound_le_2048": "Arm64 stack is 1872 B <= 2048 B (X64 is 2104 B)",
        },
    },
    "Compiler.lean": {
        "x64_only": {
            "ARCHSupportsOp_parity": "X64-only packed SIMD op support (Arm64 VReg := Empty)",
            "ARCH_vecSpec": "X64-only SIMD vector target contract (Arm64 VReg := Empty)",
            "env_ofmodule_def": "X64 KeyDefinitions restatement of Env.ofModule",
            "legalenv_def": "X64 KeyDefinitions restatement of legalEnv",
            "rega_nolab_def": "X64 KeyDefinitions restatement of Rega.NoLab",
        },
        "arm64_only": {
            "isEven_5_ARCH_nonvacuous": "Extra Arm64 negative-verdict NV witness",
            "recSum_out_of_fuel_ARCH_nonvacuous": "Extra Arm64 exit-path NV witness",
        },
    },
    "Kernels.lean": {
        "x64_only": {
            "limbsVal_cons": "X64 KeyDefinitions recursive equation for limbsVal",
            "limbsVal_nil": "X64 KeyDefinitions base equation for limbsVal",
            "mul4x4_ARCH_nonvacuous": "X64 mul4x4 concrete NV witness",
            "rfcinnerblock_def": "X64 KeyDefinitions restatement of rfcInnerBlock",
            "unionInline_ARCH_correct": "X64 inlined Union-Find variant",
        },
        "arm64_only": {
            "addMod25519_ARCH_nonvacuous": "Arm64 addMod25519 concrete NV witness",
            "chacha20blockspec_def": "Arm64 KeyDefinitions restatement of chacha20BlockSpec",
            "limbsval_def": "Arm64 single-equation KeyDefinitions restatement of limbsVal",
            "union_ARCH_nonvacuous": "Arm64 Union-Find concrete NV witness",
        },
    },
    "KissatFidelity.lean": {
        "x64_only": {
            "arch_defined_def": "X64 KeyDefinitions restatement of x64Target.Defined",
        },
        "arm64_only": {
            "fullenv_def": "Arm64 KeyDefinitions restatement of fullEnv",
            "run_unsat_maxB": "Extra Arm64 2048 B stack-ceiling concrete NV witness",
        },
    },
    "KissatPlain.lean": {
        "x64_only": {
            "arch_defined_def": "X64 KeyDefinitions restatement of x64Target.Defined",
        },
        "arm64_only": {},
    },
    "LcnfRuntime.lean": {
        "x64_only": {
            "arch_defined_def": "X64 KeyDefinitions restatement of x64Target.Defined",
            "arch_fnspec_def": "X64 KeyDefinitions restatement of x64Target.FnSpec",
            "arrayDemoARCH_fnSpecs": "X64 hand-proved LCNF demo family",
            "arraypushsetgetspec_def": "X64 hand-proved LCNF demo spec",
            "bacowsetgetspec_def": "X64 hand-proved LCNF demo spec",
            "factLoopARCH_factStr_fnSpec": "X64 hand-proved LCNF demo family",
            "factLoopEnv_factStr_iff": "X64 hand-proved LCNF demo helper",
            "factstrspec_def": "X64 hand-proved LCNF demo spec",
            "lcnfNatSlowSpec_arith": "X64 LCNF nat slow-path helper",
            "lcnfNatToStrSpec_unboxed": "X64 LCNF nat-to-str helper",
            "listsumspec_def": "X64 hand-proved LCNF demo spec",
            "mutRecDemoARCH_fnSpecs": "X64 hand-proved LCNF demo family",
            "mutRecDemoARCH_roseSum_sample_run": "X64 hand-proved LCNF demo NV run",
            "mutrecdemospecs_def": "X64 hand-proved LCNF demo spec",
            "recDemoARCH_listSum_fnSpec": "X64 hand-proved LCNF demo family",
            "rtC0CoreCert_bounds_le": "X64 runtime cert naming omits Arch suffix",
            "rtC0CoreCert_bounds_len": "X64 runtime cert naming omits Arch suffix",
            "rtC0Core_all_fnSpec": "X64 runtime cert naming omits Arch suffix",
            "rtC0Core_alloc_fnSpec": "X64 runtime cert naming omits Arch suffix",
            "rtC0Core_nat_slow_fnSpec": "X64 runtime cert naming omits Arch suffix",
            "rtC0Core_nat_to_str_fnSpec": "X64 runtime cert naming omits Arch suffix",
            "rtc0inv_def": "X64 KeyDefinitions restatement of rtC0Inv",
            "treeDemoARCH_treeSum_fnSpec": "X64 hand-proved LCNF demo family",
            "treeDemoARCH_treeSum_sample_run": "X64 hand-proved LCNF demo NV run",
            "treedemospecs_def": "X64 hand-proved LCNF demo spec",
        },
        "arm64_only": {
            "boxnat_def": "Arm64 pipeline E2E KeyDefinitions restatement of boxNat",
            "e2eAddNatARCH_fnSpec": "Arm64 pipeline E2E LCNF theorem family",
            "e2eFactAccARCH_fnSpec": "Arm64 pipeline E2E LCNF theorem family",
            "e2eListSumARCH_fnSpec": "Arm64 pipeline E2E LCNF theorem family",
            "e2eTreeSizeARCH_fnSpec": "Arm64 pipeline E2E LCNF theorem family",
            "e2eTreeSumARCH_fnSpec": "Arm64 pipeline E2E LCNF theorem family",
            "encdeclspec_def": "Arm64 pipeline E2E spec restatement",
            "encspec1_def": "Arm64 pipeline E2E spec restatement",
            "encspec2_def": "Arm64 pipeline E2E spec restatement",
            "rtC0CoreARCHCert_bounds_le": "Arm64 runtime cert naming includes Arm64 suffix",
            "rtC0CoreARCHCert_bounds_len": "Arm64 runtime cert naming includes Arm64 suffix",
            "rtC0CoreARCH_all_fnSpec": "Arm64 runtime cert naming includes Arm64 suffix",
            "rtC0CoreARCH_alloc_fnSpec": "Arm64 runtime cert naming includes Arm64 suffix",
            "rtC0CoreARCH_nat_slow_fnSpec": "Arm64 runtime cert naming includes Arm64 suffix",
            "rtC0CoreARCH_nat_to_str_fnSpec": "Arm64 runtime cert naming includes Arm64 suffix",
        },
    },
    "Lrat.lean": {
        "x64_only": {
            "arch_defined_def": "X64 KeyDefinitions restatement of x64Target.Defined",
            "lratbytesenv_entry_def": "X64 KeyDefinitions restatement of lratBytesEnv entry",
        },
        "arm64_only": {},
    },
    "Machine.lean": {
        "x64_only": {
            "all_divide_error_def": "X64-only divide-error (#DE) fault semantics",
            "all_gp_unaligned_def": "X64-only #GP unaligned-SSE fault semantics",
        },
        "arm64_only": {
            "all_unaligned_sp_def": "Arm64-only unaligned-SP fault semantics",
        },
    },
}


def strip_lean_comments_and_strings(src: str) -> str:
    """Strip Lean line/block comments and string literals, preserving newlines."""
    out: list[str] = []
    n = len(src)
    i = 0
    block_depth = 0
    in_line_comment = False
    in_string = False

    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""

        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
                out.append("\n")
            else:
                out.append(" ")
            i += 1
            continue

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
                continue
            if ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                out.append("\n" if nxt == "\n" else "  ")
                i += 2
                continue
            if ch == '"':
                in_string = False
                out.append(" ")
                i += 1
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue

        if ch == "-" and nxt == "-":
            in_line_comment = True
            out.append("  ")
            i += 2
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
            continue
        if ch == '"':
            in_string = True
            out.append(" ")
            i += 1
            continue

        out.append(ch)
        i += 1

    return "".join(out)


def expand_braces(pattern: str) -> list[str]:
    """Expand bash-style `{a,b}` alternatives in a reference string."""
    m = _BRACE_RE.search(pattern)
    if not m:
        return [pattern]
    prefix = pattern[: m.start()]
    suffix = pattern[m.end() :]
    out: list[str] = []
    for alt in m.group(1).split(","):
        out.extend(expand_braces(prefix + alt + suffix))
    return out


def parse_public_decl_leaves(src: str) -> list[str]:
    """Return leaf names of all non-private `theorem` and `abbrev` declarations."""
    stripped = strip_lean_comments_and_strings(src)
    leaves: list[str] = []
    for line in stripped.splitlines():
        m = _DECL_RE.match(line)
        if m and m.group(1) != "private":
            leaves.append(m.group(3).rsplit(".", 1)[-1])
    return leaves


def normalize_decl_name(name: str) -> str:
    """Normalize ISA-specific tokens in a Claims declaration name to `ARCH`."""
    s = name
    s = re.sub(r"^(?:x64Target_|armTarget_|arm)Defined_def$", "ARCH_Defined_def", s)
    s = re.sub(r"^(?:x64Target_|armTarget_|arm)FnSpec_def$", "ARCH_FnSpec_def", s)
    s = re.sub(r"^(?:x64Target_|armTarget_|arm)Exit_def$", "ARCH_Exit_def", s)
    s = re.sub(r"^(?:x64_|arm)gprSpec$", "ARCH_gprSpec", s, flags=re.IGNORECASE)
    s = re.sub(r"^(?:x64_|arm_?)frameSpec$", "ARCH_frameSpec", s, flags=re.IGNORECASE)
    s = re.sub(r"^(?:x64_|arm)labelClean$", "ARCH_labelClean", s, flags=re.IGNORECASE)
    s = re.sub(r"x64Target|armTarget", "ARCHTarget", s)
    s = re.sub(r"X64|x64|Amd64|amd64|Arm64|arm64|AArch64|aarch64", "ARCH", s)
    s = re.sub(r"(?:^|(?<=_))arm(?=[A-Z_]|$)", "ARCH", s)
    if s.endswith("_def"):
        s = s.lower()
    return s


def _resolve_lean_ref(
    root: Path,
    source_file: Path,
    cand: str,
    all_lean_files: set[str],
    all_basenames: set[str],
) -> bool:
    """Return True if a referenced `.lean` path or filename exists on disk."""
    norm = cand.lstrip("./")
    if norm.startswith("LeanQbe/Claims/"):
        return norm in all_lean_files
    if norm.startswith("Claims/"):
        return f"LeanQbe/{norm}" in all_lean_files
    if "/" in norm:
        if norm in all_lean_files or f"LeanQbe/{norm}" in all_lean_files:
            return True
        if (source_file.parent / norm).is_file():
            return True
        return any(f.endswith(f"/{norm}") for f in all_lean_files)
    # Bare basename like `AsmV2.lean` or `LratBytesProg.lean`
    if (source_file.parent / norm).is_file():
        return True
    return norm in all_basenames


def check_claims_doc_refs(root: Path) -> list[str]:
    """Check 1: Ensure zero references to non-existent Claims `.lean` files or stale stems."""
    claims_dir = root / "LeanQbe" / "Claims"
    if not claims_dir.is_dir():
        return [f"missing directory: {claims_dir.relative_to(root)}"]

    all_lean_files = {p.relative_to(root).as_posix() for p in root.rglob("*.lean")}
    all_basenames = {Path(f).name for f in all_lean_files}
    stale_pats = [
        (stem, re.compile(rf"\b{re.escape(stem)}\b")) for stem in FORBIDDEN_STALE_CLAIMS_STEMS
    ]

    errors: list[str] = []
    for path in sorted(claims_dir.rglob("*.lean")):
        rel = path.relative_to(root).as_posix()
        text = path.read_text(encoding="utf-8")
        for lineno, line in enumerate(text.splitlines(), 1):
            seen_missing: set[str] = set()
            for m in _LEAN_REF_RE.finditer(line):
                raw_ref = m.group(1)
                for cand in expand_braces(raw_ref):
                    if not _resolve_lean_ref(root, path, cand, all_lean_files, all_basenames):
                        if cand not in seen_missing:
                            seen_missing.add(cand)
                            errors.append(
                                f"{rel}:{lineno}: reference to non-existent Lean file "
                                f"'{raw_ref}' (missing '{cand}')"
                            )
            for stem, pat in stale_pats:
                if pat.search(line) and not any(stem in s for s in seen_missing):
                    errors.append(
                        f"{rel}:{lineno}: stale removed Claims module reference '{stem}'"
                    )
    return errors


def check_claims_line_limits(root: Path, max_lines: int = CLAIMS_MAX_LINES) -> list[str]:
    """Check 2: Ensure every file under `LeanQbe/Claims/` stays <= `max_lines`."""
    claims_dir = root / "LeanQbe" / "Claims"
    if not claims_dir.is_dir():
        return [f"missing directory: {claims_dir.relative_to(root)}"]
    errors: list[str] = []
    for path in sorted(claims_dir.rglob("*.lean")):
        rel = path.relative_to(root).as_posix()
        n_lines = len(path.read_text(encoding="utf-8").splitlines())
        if n_lines > max_lines:
            errors.append(f"{rel}: has {n_lines} lines (limit <= {max_lines})")
    return errors


def check_isa_file_parity(root: Path) -> list[str]:
    """Check 3: Ensure `Claims/X64/` and `Claims/Arm64/` contain matching filenames."""
    x64_dir = root / "LeanQbe" / "Claims" / "X64"
    arm_dir = root / "LeanQbe" / "Claims" / "Arm64"
    errors: list[str] = []
    if not x64_dir.is_dir():
        errors.append(f"missing directory: {x64_dir.relative_to(root)}")
    if not arm_dir.is_dir():
        errors.append(f"missing directory: {arm_dir.relative_to(root)}")
    if errors:
        return errors

    x64_files = {p.name for p in x64_dir.glob("*.lean")}
    arm_files = {p.name for p in arm_dir.glob("*.lean")}
    for fname in sorted(x64_files - arm_files):
        errors.append(f"Claims/X64/{fname}: missing Arm64 counterpart Claims/Arm64/{fname}")
    for fname in sorted(arm_files - x64_files):
        errors.append(f"Claims/Arm64/{fname}: missing X64 counterpart Claims/X64/{fname}")
    return errors


def check_isa_theorem_parity(
    root: Path,
    *,
    required_both: dict[str, tuple[str, ...]] = REQUIRED_BOTH_ISA,
    allowlist: dict[str, dict[str, dict[str, str]]] = ISA_PARITY_ALLOWLIST,
) -> list[str]:
    """Check 4: Enforce required parity headlines and full normalized X64/Arm64 theorem parity."""
    x64_dir = root / "LeanQbe" / "Claims" / "X64"
    arm_dir = root / "LeanQbe" / "Claims" / "Arm64"
    if not x64_dir.is_dir() or not arm_dir.is_dir():
        return []

    errors: list[str] = []
    common_files = sorted(
        {p.name for p in x64_dir.glob("*.lean")} & {p.name for p in arm_dir.glob("*.lean")}
    )

    for fname in sorted(set(required_both) - set(common_files)):
        errors.append(f"required parity file '{fname}' missing from Claims/{{X64,Arm64}}/")

    for fname in sorted(set(allowlist) - set(common_files)):
        errors.append(f"stale allowlist entry for missing Claims file '{fname}'")

    for fname in common_files:
        x_decls = parse_public_decl_leaves((x64_dir / fname).read_text(encoding="utf-8"))
        a_decls = parse_public_decl_leaves((arm_dir / fname).read_text(encoding="utf-8"))
        x_map = {normalize_decl_name(n): n for n in x_decls}
        a_map = {normalize_decl_name(n): n for n in a_decls}

        for req_key in required_both.get(fname, ()):
            if req_key not in x_map:
                errors.append(
                    f"Claims/X64/{fname}: missing required parity declaration '{req_key}'"
                )
            if req_key not in a_map:
                errors.append(
                    f"Claims/Arm64/{fname}: missing required parity declaration '{req_key}'"
                )

        file_allow = allowlist.get(fname, {})
        allow_x = file_allow.get("x64_only", {})
        allow_a = file_allow.get("arm64_only", {})

        only_x = set(x_map) - set(a_map)
        only_a = set(a_map) - set(x_map)

        for key in sorted(only_x - set(allow_x)):
            errors.append(
                f"Claims/X64/{fname}: unallowlisted X64-only declaration '{x_map[key]}' "
                f"(normalized '{key}'); add Arm64 counterpart or document ISA-only exception"
            )
        for key in sorted(only_a - set(allow_a)):
            errors.append(
                f"Claims/Arm64/{fname}: unallowlisted Arm64-only declaration '{a_map[key]}' "
                f"(normalized '{key}'); add X64 counterpart or document ISA-only exception"
            )
        for key in sorted(set(allow_x) - only_x):
            errors.append(
                f"Claims/X64/{fname}: stale x64_only allowlist entry '{key}' (now matched or removed)"
            )
        for key in sorted(set(allow_a) - only_a):
            errors.append(
                f"Claims/Arm64/{fname}: stale arm64_only allowlist entry '{key}' (now matched or removed)"
            )

    return errors


def run_all_checks(root: Path, *, max_lines: int = CLAIMS_MAX_LINES) -> list[str]:
    """Run all Claims hygiene & ISA parity checks and return a list of error strings."""
    errors: list[str] = []
    errors.extend(check_claims_doc_refs(root))
    errors.extend(check_claims_line_limits(root, max_lines=max_lines))
    errors.extend(check_isa_file_parity(root))
    errors.extend(check_isa_theorem_parity(root))
    return errors


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Verify LeanQbe/Claims/ file references, <=400L caps, and X64/Arm64 parity."
    )
    parser.add_argument(
        "--root",
        type=Path,
        default=Path(__file__).resolve().parent.parent,
        help="Repository root directory (defaults to parent of scripts/).",
    )
    parser.add_argument(
        "--max-lines",
        type=int,
        default=CLAIMS_MAX_LINES,
        help=f"Maximum lines per LeanQbe/Claims/**/*.lean file (default: {CLAIMS_MAX_LINES}).",
    )
    parser.add_argument(
        "--verbose",
        action="store_true",
        help="Print summary counts on success.",
    )
    args = parser.parse_args(argv)
    root = args.root.resolve()

    errors = run_all_checks(root, max_lines=args.max_lines)
    if errors:
        for err in errors:
            print(f"ERROR: {err}", file=sys.stderr)
        print(f"check_claims_parity: FAIL ({len(errors)} error(s))", file=sys.stderr)
        return 1

    if args.verbose:
        x64_n = len(list((root / "LeanQbe" / "Claims" / "X64").glob("*.lean")))
        arm_n = len(list((root / "LeanQbe" / "Claims" / "Arm64").glob("*.lean")))
        core_n = len(list((root / "LeanQbe" / "Claims" / "Core").glob("*.lean")))
        print(
            f"check_claims_parity: OK (Core={core_n}, X64={x64_n}, Arm64={arm_n}, "
            f"max_lines<={args.max_lines}, 0 stale refs, 0 parity regressions)"
        )
    else:
        print("check_claims_parity: OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
