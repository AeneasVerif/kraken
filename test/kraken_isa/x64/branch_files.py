#!/usr/bin/env python3
"""x86-64 Tier-1 branch, call/ret, and push/pop per-file validation wrapping asm_tests.py --skip-sde."""

from __future__ import annotations

import argparse
from pathlib import Path
import shutil
import subprocess
import sys
import time
from typing import Dict, List

_THIS_DIR = Path(__file__).resolve().parent
_KISA_DIR = _THIS_DIR.parent
for _p in (str(_THIS_DIR), str(_KISA_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import common  # noqa: E402
import forms  # noqa: E402
import vectors  # noqa: E402

# Map each condition code to (taken_flag_idx, not_taken_flag_idx) in vectors.X64_FLAG_STATES.
# First 13 states cover every reachable (cf, pf, zf, sf, of).
_CC_PRED: Dict[str, callable] = {
    "o": lambda cf, pf, zf, sf, of: bool(of),
    "no": lambda cf, pf, zf, sf, of: not bool(of),
    "c": lambda cf, pf, zf, sf, of: bool(cf),
    "b": lambda cf, pf, zf, sf, of: bool(cf),
    "nc": lambda cf, pf, zf, sf, of: not bool(cf),
    "ae": lambda cf, pf, zf, sf, of: not bool(cf),
    "z": lambda cf, pf, zf, sf, of: bool(zf),
    "e": lambda cf, pf, zf, sf, of: bool(zf),
    "nz": lambda cf, pf, zf, sf, of: not bool(zf),
    "ne": lambda cf, pf, zf, sf, of: not bool(zf),
    "be": lambda cf, pf, zf, sf, of: bool(cf or zf),
    "a": lambda cf, pf, zf, sf, of: not bool(cf or zf),
    "s": lambda cf, pf, zf, sf, of: bool(sf),
    "ns": lambda cf, pf, zf, sf, of: not bool(sf),
    "p": lambda cf, pf, zf, sf, of: bool(pf),
    "np": lambda cf, pf, zf, sf, of: not bool(pf),
    "l": lambda cf, pf, zf, sf, of: bool(sf != of),
    "ge": lambda cf, pf, zf, sf, of: bool(sf == of),
    "le": lambda cf, pf, zf, sf, of: bool(zf or (sf != of)),
    "g": lambda cf, pf, zf, sf, of: bool((not zf) and (sf == of)),
}


def _find_flag_pair(cc: str) -> tuple[int, int]:
    pred = _CC_PRED[cc]
    taken = next(i for i, (_, fl, _) in enumerate(vectors.X64_FLAG_STATES) if pred(*fl))
    not_taken = next(i for i, (_, fl, _) in enumerate(vectors.X64_FLAG_STATES) if not pred(*fl))
    return taken, not_taken


def write_branch_corpus(out_dir: Path) -> List[Path]:
    """Generate <= 120 .S files under out_dir covering jcc, jmp, call, ret, push, pop, align."""
    out_dir.mkdir(parents=True, exist_ok=True)
    files: List[Path] = []

    def emit(name: str, lines: List[str]) -> None:
        p = out_dir / f"{name}.S"
        p.write_text("\n".join(lines) + "\n")
        files.append(p)

    # 1. Every emitted condition code (16 canonical + 4 aliases) x {taken, not-taken}
    for cc in forms.ALL_COND_CODES:
        tk_idx, nt_idx = _find_flag_pair(cc)
        lines = [
            f"# j{cc} taken and not-taken",
            "xorq %r12, %r12",
            *vectors.x64_flag_prelude(tk_idx, "r14", "r15"),
            f"j{cc} L_taken_{cc}",
            "addq $100, %r12",
            f"jmp L_mid_{cc}",
            f"L_taken_{cc}:",
            "addq $1, %r12",
            f"L_mid_{cc}:",
            *vectors.x64_flag_prelude(nt_idx, "r14", "r15"),
            f"j{cc} L_bad_{cc}",
            "addq $10, %r12",
            f"jmp L_done_{cc}",
            f"L_bad_{cc}:",
            "addq $200, %r12",
            f"L_done_{cc}:",
            "cmpq %r12, %r12",
        ]
        emit(f"jcc_{cc}", lines)

    # 2. Direct & backward jmp + loop with .align
    emit("jmp_forward_backward", [
        "movq $1, %rax",
        "jmp L_back_entry",
        "L_back_body:",
        "addq $10, %rax",
        "jmp L_end",
        "L_back_entry:",
        "addq $2, %rax",
        "jmp L_back_body",
        "addq $999, %rax",
        "L_end:",
        "cmpq %rax, %rax",
    ])

    emit("loop_backward_align", [
        "movq $5, %rcx",
        "xorq %rax, %rax",
        ".align 16",
        "L_loop:",
        "addq %rcx, %rax",
        "decq %rcx",
        "jne L_loop",
        "nop",
    ])

    # 3. Indirect jmp (%reg and mem) — zero out %rip-derived temp reg before exit!
    # Note: the prebuilt Nov 23 krakenrunner_x64/att2intel binaries predate commit 0509c0c9
    # (which added `*` prefix support to `x64_target`), so unstarred indirect syntax is used.
    emit("jmp_indirect_reg", [
        "# Undefined flags: af",
        "movq $7, %rax",
        "leaq L_ind_tgt(%rip), %r10",
        "jmp %r10",
        "movq $999, %rax",
        "L_ind_tgt:",
        "addq $5, %rax",
        "xorq %r10, %r10",
    ])

    emit("jmp_indirect_mem", [
        "# Undefined flags: af",
        "movq $11, %rax",
        "leaq L_ind_mem_tgt(%rip), %r10",
        "movq %r10, -16(%rsp)",
        "xorq %r10, %r10",
        "jmp -16(%rsp)",
        "movq $999, %rax",
        "L_ind_mem_tgt:",
        "addq $3, %rax",
        "movq $0, -16(%rsp)",
    ])

    # 4. Call & ret (direct, nested, indirect %reg, explicit push+ret)
    emit("call_ret_direct", [
        "movq $10, %rdi",
        "call L_helper",
        "addq $1, %rax",
        "jmp L_call_done",
        "L_helper:",
        "movq %rdi, %rax",
        "imulq $3, %rax",
        "ret",
        "L_call_done:",
        "cmpq %rax, %rax",
    ])

    emit("call_ret_nested", [
        "movq $4, %rdi",
        "call L_outer",
        "jmp L_nested_done",
        "L_inner:",
        "leaq 5(%rdi), %rax",
        "ret",
        "L_outer:",
        "subq $8, %rsp",
        "addq $2, %rdi",
        "call L_inner",
        "addq $10, %rax",
        "addq $8, %rsp",
        "ret",
        "L_nested_done:",
        "cmpq %rax, %rax",
    ])

    emit("call_indirect_reg", [
        "# Undefined flags: af",
        "movq $9, %rdi",
        "leaq L_ind_fn(%rip), %r11",
        "call %r11",
        "xorq %r11, %r11",
        "jmp L_ind_call_done",
        "L_ind_fn:",
        "leaq 100(%rdi), %rax",
        "ret",
        "L_ind_call_done:",
    ])

    emit("ret_pushed_label", [
        "movq $20, %rax",
        "leaq L_ret_tgt(%rip), %r10",
        "pushq %r10",
        "xorq %r10, %r10",
        "ret",
        "movq $999, %rax",
        "L_ret_tgt:",
        "addq $22, %rax",
    ])

    # 5. Push / Pop (reg, imm, mem, pop %rsp, and Frame prologue/epilogue)
    emit("push_pop_reg_imm", [
        "movabsq $0x1122334455667788, %rax",
        "pushq %rax",
        "pushq $-42",
        "popq %rbx",
        "popq %rcx",
        "pushq $7",
        "popq -24(%rsp)",
        "movq -24(%rsp), %rdx",
    ])

    emit("push_pop_mem_rsp", [
        "movq %rsp, %rsi",
        "movabsq $0xdeadbeefcafebabe, %rax",
        "movq %rax, -16(%rsp)",
        "pushq -16(%rsp)",
        "popq %rdi",
        "pushq $42",
        "popq %rsp",
        "movq %rsp, %r8",
        "movq %rsi, %rsp",
    ])

    emit("frame_prologue_epilogue", [
        "movq $0x1234, %rbx",
        "movq $0x5678, %rbp",
        "subq $32, %rsp",
        "movq %rbx, (%rsp)",
        "movq %rbp, 8(%rsp)",
        "movq $99, %rbx",
        "movq $77, %rbp",
        "movq (%rsp), %rbx",
        "movq 8(%rsp), %rbp",
        "addq $32, %rsp",
        "cmpq %rbx, %rbp",
    ])

    # 6. LeanQbe fused branch idioms (x64JnzGpr, x64TestJcc, x64JnzMem)
    emit("leanqbe_jnz_gpr_testb", [
        "# Undefined flags: af",
        "movq $0x100, %rax",
        "movq $0, %r12",
        "testb %al, %al",
        "jnz L_jnz_bad",
        "addq $1, %r12",
        "L_jnz_bad:",
        "movq $0x101, %rbx",
        "testb %bl, %bl",
        "jz L_jz_bad",
        "addq $10, %r12",
        "L_jz_bad:",
    ])

    emit("leanqbe_test_jcc_sign", [
        "# Undefined flags: af",
        "movl $0x80000000, %eax",
        "movq $0, %r12",
        "testl %eax, %eax",
        "jns L_s1",
        "addq $1, %r12",
        "L_s1:",
        "movq $0x7fffffffffffffff, %rbx",
        "testq %rbx, %rbx",
        "js L_s2",
        "addq $10, %r12",
        "L_s2:",
    ])

    emit("leanqbe_jnz_mem_cmpb", [
        "movb $0, -8(%rsp)",
        "movb $5, -16(%rsp)",
        "xorq %r12, %r12",
        "cmpb $0, -8(%rsp)",
        "jnz L_m1",
        "addq $1, %r12",
        "L_m1:",
        "cmpb $0, -16(%rsp)",
        "jz L_m2",
        "addq $10, %r12",
        "L_m2:",
        "cmpq %r12, %r12",
    ])

    return files


def main() -> int:
    ap = argparse.ArgumentParser(description="x86-64 Tier-1 branch/call/ret/push/pop validator via asm_tests.py --skip-sde.")
    ap.add_argument("--out", help="Output directory for generated .S branch tests (temp dir if omitted)")
    args = ap.parse_args()

    out_dir, cleanup = common.make_out_dir(args.out, prefix="kisa_x64_br.")
    try:
        t0 = time.perf_counter()
        common.assert_canary("x64")
        files = write_branch_corpus(out_dir)
        assert len(files) <= 120, f"Exceeded 120 file budget: {len(files)}"
        asm_tests, _ = common.load_kraken_modules("x64")
        asm_tests.SDE_RUNNER = None
        bin_root = common.resolve_bin_root("krakenrunner_x64")
        print(f"[branch_files] Running {len(files)} .S files via asm_tests.test_file (cwd={bin_root})")
        import os
        old_cwd = os.getcwd()
        failures = []
        try:
            os.chdir(bin_root)
            for f in files:
                ok, err = asm_tests.test_file(f)
                if not ok:
                    failures.append((f.name, err))
        finally:
            os.chdir(old_cwd)
        if failures:
            for nm, err in failures[:10]:
                print(f"  [FAIL] {nm}:\n{err}", file=sys.stderr)
        rc = 1 if failures else 0
        dt = time.perf_counter() - t0
        ctrl_covered = ["jcc(20 codes x taken/not-taken)", "jmp(rel/reg/mem)", "call(rel/reg)", "ret", "push", "pop(incl. %rsp)", "nop", ".align"]
        print(f"[branch_files] files={len(files)} rc={rc} wall={dt:.1f}s ctrl_ops={len(ctrl_covered)}/8: {', '.join(ctrl_covered)}")
        return rc
    finally:
        if cleanup:
            shutil.rmtree(out_dir, ignore_errors=True)


if __name__ == "__main__":
    raise SystemExit(main())
