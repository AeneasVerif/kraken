#!/usr/bin/env python3
"""Path-gated runtime test suite dispatcher for `scripts/fast_land.sh`.

Maps changed paths in `BASE..HEAD` (or an explicit `--files` list) to the
minimal set of runtime test suites needed, returning 0 suites on proof-only,
doc-only, or pure-gate/script diffs while failing closed on core compiler/ISA
or ambiguous executable changes.
"""

from __future__ import annotations

import argparse
import re
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from lean_imports import BARREL_PATHS

# Canonical execution order for deterministic output.
SUITE_ORDER: tuple[str, ...] = (
    "./test/run.sh",
    "./test/arm64/run.sh",
    "./test/c0/run.sh",
    "./test/c0/run_fuzz_ubsan.sh",
    "./test/lcnf/run.sh",
    "./test/bootstrap0/run_stage_c_native.sh",
    "./test/cpp/run.sh",
    "./test/c/run.sh",
    "./test/t_qbe/run.sh",
    "./test/t_lrat/run.sh",
    "./tools/lrat/test_lrat_check.sh",
    "./test/t_bignum/run.sh",
    "./test/t_chacha/run.sh",
    "python3 -B ./bench/kissat/check_fidelity_sentinels.py --tier1 --asan-smoke",
    "./test/kissat/run.sh",
    "./test/kissat/test_cli_solver.sh",
    "./test/cec/run_smoke.sh",
    "python3 -B ./test/wasm_spec/run_wast_diff.py",
    "./test/binary_layout/run.sh",
    "./test/binary_layout/run_arisca_full.sh",
    "python3 -B ./test/asm_elf64/verify_x64_m0.py",
    "python3 -B ./test/asm_elf64/verify_arm64_m0.py",
    "./test/kraken_isa/run.sh",
    "./test/compiler/run.sh",
    "./native/check.sh",
    "./scripts/tier1_check.sh",
    "./scripts/tier1_check.sh --suite sundance",
    "./bv_decide_qbe/scripts/check.sh",
    "./tools/cec/test_cec_tools.sh",
    "./tools/cec/test_cec_pair_tools.sh",
    "./tools/cec/test_cec_hybrid_tools.sh",
    "python3 -B ./tools/cpc/test_cpc_tools.py",
    "python3 -B ./tools/leanqbe_run/test_leanqbe_run.py",
    "python3 -B ./tools/roundtrip_audit/test_roundtrip_audit.py",
    "python3 -B ./tools/vibebv/test_vibebv.py",
    "./scripts/native_ci.sh",
)

DOC_ONLY_RE = re.compile(
    r"^(?:.*\.md|docs/.*|img/.*|scripts/headlines\.d/.*|\.gitignore)$"
)

SCRIPT_ONLY_RE = re.compile(r"^scripts/.*\.(?:sh|py|lean)$")

PROOF_LEAN_RE = re.compile(
    r"(?:Proof|Lemmas|Audit|Spec|Nv|SatSound)[0-9]*\.lean$|/(?:Proofs?|Spec)/"
)

CERT_LEAN_RE = re.compile(
    r"^LeanQbe/T/(?:Amd64|Arm64)/Kissat.*(?:Cert|Bounds|Sound)?[0-9a-z]*\.lean$"
)

TEST_TREE_RE = re.compile(
    r"^(?:LeanQbeTest|LeanQbeBootstrap0Test)/.*\.lean$"
)

RUNTIME_TEST_GEN_SUITES: dict[str, str] = {
    "LeanQbeTest/T/C0Test.lean": "./test/c0/run.sh",
    "LeanQbeTest/T/PrintCTest.lean": "./test/c/run.sh",
    "LeanQbeTest/T/PrintCppTest.lean": "./test/cpp/run.sh",
    "LeanQbeTest/T/LratBytesTest.lean": "./test/t_lrat/run.sh",
    "LeanQbeTest/T/IRFuzzGen.lean": "./test/compiler/run.sh",
    "LeanQbeTest/T/IRFuzzDiffTest.lean": "./test/compiler/run.sh",
    "LeanQbeTest/T/IRFuzzCli.lean": "./test/compiler/run.sh",
    "LeanQbeTest/T/IRFuzzX64Test.lean": "./test/compiler/run.sh",
    "LeanQbeTest/T/IRFuzzArm64Test.lean": "./test/compiler/run.sh",
}

EXEC_DECL_RE = re.compile(
    r"\b(?:def|abbrev|structure|inductive|class|instance|macro|syntax|elab"
    r"|opaque|partial|unsafe)\b|kissat_c0!|c0_file!|def_c0!|linked_seg_cert!|seg_cert!|fn_cert!"
)

PROOF_LINE_RE = re.compile(
    r"^(?:--.*|/-.*|.*-/|\*.*|import\b|public\s+import\b|meta\s+import\b"
    r"|private\s+import\b|open\b|namespace\b|end\b|section\b|public\s+section\b"
    r"|set_option\b|attribute\b|theorem\b|lemma\b|private\s+theorem\b"
    r"|private\s+lemma\b|example\b|#print\b|#check\b|#guard\b|by\b|have\b"
    r"|show\b|exact\b|apply\b|refine\b|rw\b|simp\b|simpa\b|intro\b|intros\b"
    r"|cases\b|rcases\b|obtain\b|constructor\b|omega\b|decide\b|rfl\b"
    r"|funext\b|ext\b|calc\b|unfold\b|dsimp\b|change\b|subst\b|clear\b"
    r"|rename_i\b|t_kernel_rfl\b|\|.*)$"
)

KISSAT_SUITE_FILES_RE = re.compile(
    r"^LeanQbe/T/Examples/Kissat/(?:Solver|Core|Dimacs)[^/]*\.lean$"
)


def _is_proof_only_diff(root: Path, base: str, head: str, rel: str) -> bool:
    """Conservatively check if a `.lean` diff hunk only touches proofs/comments."""
    res = subprocess.run(
        ["git", "-C", str(root), "diff", "--unified=0", f"{base}..{head}", "--", rel],
        capture_output=True,
        text=True,
        check=False,
    )
    if res.returncode != 0 or not res.stdout.strip():
        return False
    changed_lines: list[str] = []
    for ln in res.stdout.splitlines():
        if ln.startswith(("+++", "---", "@@")):
            continue
        if ln.startswith(("+", "-")):
            s = ln[1:].strip()
            if s:
                changed_lines.append(s)
    if not changed_lines:
        return True
    for s in changed_lines:
        if EXEC_DECL_RE.search(s):
            return False
        if not PROOF_LINE_RE.match(s):
            return False
    return True


def select_suites(
    changed: list[str],
    *,
    root: Path | None = None,
    base: str | None = None,
    head: str | None = None,
) -> list[str]:
    """Return ordered runtime test commands required for `changed` files."""
    selected: set[str] = set()

    for raw in changed:
        f = raw.strip()
        if not f:
            continue
        if f == "scripts/native_ci.sh":
            selected.add("./scripts/native_ci.sh")
            continue
        if f == "scripts/tier1_check.sh" or (
            f.startswith("scripts/headlines.d/tier1/") and f.endswith(".txt")
        ):
            selected.add("./scripts/tier1_check.sh")
            continue
        if DOC_ONLY_RE.fullmatch(f) or SCRIPT_ONLY_RE.fullmatch(f):
            continue
        if f in RUNTIME_TEST_GEN_SUITES:
            selected.add(RUNTIME_TEST_GEN_SUITES[f])
            continue
        if f in BARREL_PATHS or TEST_TREE_RE.fullmatch(f):
            continue
        if f.endswith(".lean"):
            if CERT_LEAN_RE.fullmatch(f) or PROOF_LEAN_RE.search(f):
                continue
            if root and base and head and _is_proof_only_diff(root, base, head, f):
                continue

        # Subsystem routing
        if f == "test/c0/run_fuzz_ubsan.sh" or f.startswith("test/c0/fuzz/"):
            selected.add("./test/c0/run_fuzz_ubsan.sh")
        elif f.startswith(("LeanQbe/T/Frontend/C0/", "LeanQbe/T/Frontend/C0.lean", "test/c0/")):
            selected.add("./test/c0/run.sh")
        elif f.startswith(("LeanQbe/T/LeanLCNF/", "test/lcnf/")):
            selected.add("./test/lcnf/run.sh")
        elif f.startswith(("LeanQbe/T/Bootstrap0/", "test/bootstrap0/")):
            selected.add("./test/bootstrap0/run_stage_c_native.sh")
        elif f == "test/binary_layout/run_arisca_full.sh" or f.startswith(
            ("LeanQbe/T/Examples/Arisca/WasmFull/", "LeanQbe/T/Examples/Arisca/WasmGuestFull/")
        ):
            selected.add("./test/binary_layout/run_arisca_full.sh")
        elif f in (
            "LeanQbe/T/BinaryLayout.lean",
            "LeanQbe/T/BinaryLayoutArch.lean",
            "LeanQbe/T/BinaryLayoutElab.lean",
            "LeanQbe/T/MainCertBinaryHost.lean",
            "LeanQbe/T/Amd64/BinaryLayout.lean",
            "LeanQbe/T/Arm64/BinaryLayout.lean",
        ) or f.startswith("test/binary_layout/"):
            selected.add("./test/binary_layout/run.sh")
        elif f.startswith("test/compiler/"):
            selected.add("./test/compiler/run.sh")
        elif f.startswith("test/kraken_isa/"):
            selected.add("./test/kraken_isa/run.sh")
        elif f.startswith(("LeanQbe/T/Wasm/", "test/wasm_spec/")):
            selected.add("python3 -B ./test/wasm_spec/run_wast_diff.py")
        elif f.startswith("test/asm_elf64/"):
            if "arm64" in f or "emit_m0_test" in f:
                selected.add("python3 -B ./test/asm_elf64/verify_arm64_m0.py")
            if "x64" in f:
                selected.add("python3 -B ./test/asm_elf64/verify_x64_m0.py")
            if not any(k in f for k in ("x64", "arm64", "emit_m0_test")):
                selected.update({
                    "python3 -B ./test/asm_elf64/verify_x64_m0.py",
                    "python3 -B ./test/asm_elf64/verify_arm64_m0.py",
                })
        elif f.startswith(("LeanQbe/T/Examples/Cec/", "test/cec/")):
            selected.add("./test/cec/run_smoke.sh")
        elif f.startswith("tools/cec/"):
            if f == "tools/cec/test_cec_pair_tools.sh":
                selected.add("./tools/cec/test_cec_pair_tools.sh")
            elif f == "tools/cec/test_cec_hybrid_tools.sh":
                selected.add("./tools/cec/test_cec_hybrid_tools.sh")
            elif f == "tools/cec/test_cec_tools.sh":
                selected.add("./tools/cec/test_cec_tools.sh")
            else:
                selected.update({
                    "./tools/cec/test_cec_tools.sh",
                    "./tools/cec/test_cec_pair_tools.sh",
                    "./tools/cec/test_cec_hybrid_tools.sh",
                })
        elif f.startswith(("native/", "attest/", "LeanQbe/T/Native/")) or f.startswith(
            ("LeanQbe/T/Amd64/Native/", "LeanQbe/T/Arm64/Native/")
        ):
            selected.add("./native/check.sh")
        elif f.startswith(("tier1/", "examples/native_cec/")) or re.match(
            r"^LeanQbe/T/(?:Amd64|Arm64)/Examples/NativeCec", f
        ):
            selected.add("./scripts/tier1_check.sh")
        elif f.startswith((
            "LeanQbe/T/Examples/Sundance/",
            "LeanQbe/T/Examples/Cpc/Wire/",
            "LeanQbe/T/Examples/Cpc/CheckCore/",
        )) or re.match(r"^LeanQbe/T/(?:Amd64|Arm64)/Examples/NativeCheckCoreExt", f):
            selected.add("./scripts/tier1_check.sh --suite sundance")
        elif f == "lean-toolchain":
            selected.update({
                "./test/run.sh", "./test/arm64/run.sh", "./test/kissat/run.sh",
                "./scripts/tier1_check.sh",
            })
        elif f.startswith("bv_decide_qbe/"):
            selected.add("./bv_decide_qbe/scripts/check.sh")
        elif f.startswith("tools/cpc/"):
            selected.add("python3 -B ./tools/cpc/test_cpc_tools.py")
        elif f.startswith("tools/leanqbe_run/"):
            selected.add("python3 -B ./tools/leanqbe_run/test_leanqbe_run.py")
        elif f.startswith("tools/roundtrip_audit/"):
            selected.add("python3 -B ./tools/roundtrip_audit/test_roundtrip_audit.py")
        elif f.startswith("tools/vibebv/"):
            selected.add("python3 -B ./tools/vibebv/test_vibebv.py")
        elif f.startswith("examples/"):
            selected.add("./scripts/native_ci.sh")
        elif f == "test/kissat/test_cli_solver.sh" or f in (
            "bench/kissat/build_solver.sh",
            "bench/kissat/kissat_cli.c",
            "bench/kissat/solvers.json",
        ):
            selected.add("./test/kissat/test_cli_solver.sh")
        elif f == "test/kissat/kissat_verify.h":
            selected.update({"./test/kissat/run.sh", "./test/kissat/test_cli_solver.sh"})
        elif f.startswith(("LeanQbe/T/Examples/Kissat/", "bench/kissat/", "test/kissat/")):
            if f.startswith("test/kissat/") or KISSAT_SUITE_FILES_RE.fullmatch(f):
                selected.add("./test/kissat/run.sh")
            else:
                selected.add(
                    "python3 -B ./bench/kissat/check_fidelity_sentinels.py --tier1 --asan-smoke"
                )
        elif (
            f in ("LeanQbe/T/PrintC.lean", "LeanQbe/T/Runtime/tqbe_rt.h")
            or f.startswith("test/c/")
        ):
            selected.update({"./test/c/run.sh", "./test/c0/run.sh", "./test/c0/run_fuzz_ubsan.sh"})
        elif f in ("LeanQbe/T/PrintCpp.lean",) or f.startswith(("LeanQbe/T/Runtime/", "test/cpp/")):
            selected.update({"./test/cpp/run.sh", "./test/t_lrat/run.sh"})
        elif f == "LeanQbe/T/PrintQbe.lean" or f.startswith("test/t_qbe/"):
            selected.add("./test/t_qbe/run.sh")
        elif (
            f.startswith("LeanQbe/T/Examples/LratBytes")
            or f.startswith("tools/lrat/")
            or f.startswith("test/t_lrat/")
        ):
            selected.update({"./test/t_lrat/run.sh", "./tools/lrat/test_lrat_check.sh"})
        elif (
            re.match(r"^LeanQbe/T/(?:Amd64|Arm64|Examples)/Bignum", f)
            or f.startswith("test/t_bignum/")
        ):
            selected.add("./test/t_bignum/run.sh")
        elif (
            re.match(r"^LeanQbe/T/(?:Amd64|Arm64|Examples)/ChaCha", f)
            or f.startswith("test/t_chacha/")
        ):
            selected.add("./test/t_chacha/run.sh")
        elif f.startswith("test/arm64/"):
            selected.add("./test/arm64/run.sh")
        elif f.startswith("test/common/"):
            selected.update({"./test/run.sh", "./test/arm64/run.sh"})
        elif f.startswith("test/"):
            selected.add("./test/run.sh")
        elif f.startswith("LeanQbe/T/Amd64/") or f == "Main.lean":
            selected.update({"./test/run.sh", "./test/kissat/run.sh"})
        elif f.startswith("LeanQbe/T/Arm64/") or f == "MainArm64.lean":
            selected.update({"./test/arm64/run.sh", "./test/kissat/run.sh"})
        elif f.startswith("LeanQbe/Bedrock2/") or f in ("LeanQbeBedrock2.lean", "Bedrock2C.lean"):
            selected.update({
                "./test/t_lrat/run.sh", "./test/run.sh",
                "./test/arm64/run.sh", "./test/kissat/run.sh",
            })
        elif f.startswith("Kraken/") or f in (
            "Kraken.lean", "KrakenAArch64.lean", "KrakenRISCV.lean",
            "KrakenRunnerX64.lean", "KrakenRunnerAArch64.lean", "KrakenRunnerRISCV.lean",
            "Att2Intel.lean",
        ):
            selected.update({
                "./test/run.sh", "./test/arm64/run.sh",
                "./test/kissat/run.sh", "./test/kraken_isa/run.sh",
            })
        else:
            # Core compiler / IR / toolchain / unknown file -> fail closed.
            selected.update({"./test/run.sh", "./test/arm64/run.sh", "./test/kissat/run.sh"})

    if "./scripts/tier1_check.sh" in selected:
        selected.discard("./scripts/tier1_check.sh --suite sundance")
    return [s for s in SUITE_ORDER if s in selected]


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Select runtime test suites affected by a git diff or path list."
    )
    ap.add_argument("--root", default=".", help="Repository root (default: .)")
    ap.add_argument(
        "--files",
        default=None,
        help="Read changed repo-relative paths from file (or '-' for stdin) instead of git diff.",
    )
    ap.add_argument("base", nargs="?", default=None, help="Git base commit/ref.")
    ap.add_argument(
        "head",
        nargs="?",
        default="HEAD",
        help="Git target commit/ref (default: HEAD).",
    )
    args = ap.parse_args(argv)

    root = Path(args.root).resolve()
    if args.files is not None:
        raw = (
            sys.stdin.read()
            if args.files == "-"
            else Path(args.files).read_text(encoding="utf-8")
        )
        changed = [ln.strip() for ln in raw.splitlines() if ln.strip()]
        suites = select_suites(changed)
    else:
        if not args.base:
            ap.error("provide either --files or BASE [HEAD]")
        res = subprocess.run(
            ["git", "-C", str(root), "diff", "--name-only", f"{args.base}..{args.head}"],
            capture_output=True,
            text=True,
            check=True,
        )
        changed = [ln.strip() for ln in res.stdout.splitlines() if ln.strip()]
        suites = select_suites(changed, root=root, base=args.base, head=args.head)

    for s in suites:
        print(s)
    return 0


if __name__ == "__main__":
    sys.exit(main())
