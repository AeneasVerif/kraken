#!/usr/bin/env python3
"""Per-file AArch64 branch, call/return, and stack-writeback differential tests.

Generates minimal `.S` test files strictly inside `--out` (`$OUT/br`) covering every
§1.2 branch/control-flow opcode (`B`, `B_cond` x all 14 conditions, `BL`, `BLR`, `BR`,
`RET`, `CBZ`/`CBNZ` W32/W64, `TBZ`/`TBNZ` W32/W64 incl. `bit >= 32`), plus `ADR`/`ADRP`,
`CCMP` short-circuit branches, and `STP`/`LDP` stack writeback, and executes
`Kraken/AArch64/Test/asm_tests.py` under `qemu-aarch64` with `cwd=BIN_ROOT`.
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

REPO_ROOT = Path(__file__).resolve().parents[3]
for _p in (str(REPO_ROOT / "test"), str(REPO_ROOT / "test/kraken_isa")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from kraken_isa.arm64 import _bootstrap as _bs  # noqa: E402
from kraken_isa.arm64 import forms  # noqa: E402

try:
    from test.kraken_isa import common  # type: ignore  # noqa: E402
except ImportError:
    try:
        from kraken_isa import common  # type: ignore  # noqa: E402
    except ImportError:
        common = _bs.common

BIN_ROOT = getattr(common, "BIN_ROOT", _bs.BIN_ROOT)
assert_canary_arm64 = getattr(common, "assert_canary_arm64", _bs.assert_canary_arm64)


@dataclass(frozen=True)
class BranchCase:
    filename: str
    covered_keys: Tuple[Tuple[str, str], ...]
    asm: str


# Minimal NZCV nibble making `cond` True vs False.
COND_TRUE_FALSE_NZCV: Dict[str, Tuple[int, int]] = {
    "eq": (4, 0),    # Z=1 vs Z=0
    "ne": (0, 4),    # Z=0 vs Z=1
    "cs": (2, 0),    # C=1 vs C=0
    "cc": (0, 2),    # C=0 vs C=1
    "mi": (8, 0),    # N=1 vs N=0
    "pl": (0, 8),    # N=0 vs N=1
    "vs": (1, 0),    # V=1 vs V=0
    "vc": (0, 1),    # V=0 vs V=1
    "hi": (2, 6),    # C=1,Z=0 vs C=1,Z=1
    "ls": (4, 2),    # Z=1 vs C=1,Z=0
    "ge": (0, 8),    # N=V=0 vs N=1,V=0
    "lt": (8, 0),    # N=1,V=0 vs N=V=0
    "gt": (0, 4),    # Z=0,N=V vs Z=1
    "le": (4, 0),    # Z=1 vs Z=0,N=V
}


def _set_nzcv(nzcv: int) -> str:
    return f"subs xzr, x27, x27\nccmp x27, x27, #{nzcv}, ne"


def _mov64(reg: str, val: int) -> List[str]:
    v = val & 0xFFFFFFFFFFFFFFFF
    out = [f"movz {reg}, #{v & 0xFFFF}, lsl #0"]
    for k in (1, 2, 3):
        c = (v >> (16 * k)) & 0xFFFF
        if c:
            out.append(f"movk {reg}, #{c}, lsl #{16 * k}")
    return out


def build_branch_cases() -> List[BranchCase]:
    """Build deterministic `.S` test cases covering every §1.2 branch & control-flow op."""
    cases: List[BranchCase] = []

    # 1. B (forward + backward loop)
    cases.append(BranchCase(
        "01_b_forward_loop.S",
        (("B", "W64"), ("B_cond", "W64")),
        "\n".join([
            "mov x0, #0",
            "mov x1, #5",
            "b _fwd_entry",
            "mov x0, #999",
            "_fwd_entry:",
            "_loop:",
            "add x0, x0, x1",
            "subs x1, x1, #1",
            "b.ne _loop",
            "b _done",
            "mov x0, #888",
            "_done:",
        ]),
    ))

    # 2. B_cond: all 14 ArmConds (taken + not-taken) + hs/lo/al/nv
    for idx, cc in enumerate(forms.ALL_ARM_CONDS):
        nz_t, nz_f = COND_TRUE_FALSE_NZCV[cc]
        cases.append(BranchCase(
            f"02_bcond_{idx:02d}_{cc}.S",
            (("B_cond", "W64"),),
            "\n".join([
                "mov x0, #0",
                "mov x1, #0",
                _set_nzcv(nz_t),
                f"b.{cc} _taken_{cc}",
                "mov x0, #111",
                f"_taken_{cc}:",
                "add x0, x0, #1",
                _set_nzcv(nz_f),
                f"b.{cc} _nottaken_{cc}",
                "mov x1, #22",
                f"_nottaken_{cc}:",
                "add x1, x1, #3",
                _set_nzcv(0),
            ]),
        ))

    cases.append(BranchCase(
        "03_bcond_aliases_al_nv.S",
        (("B_cond", "W64"),),
        "\n".join([
            "mov x0, #0",
            _set_nzcv(2),
            "b.hs _hs_ok",
            "add x0, x0, #100",
            "_hs_ok:",
            "b.lo _lo_bad",
            "add x0, x0, #1",
            "_lo_bad:",
            "b.al _al_ok",
            "add x0, x0, #200",
            "_al_ok:",
            "b.nv _nv_ok",
            "add x0, x0, #400",
            "_nv_ok:",
        ]),
    ))

    # 3. CBZ / CBNZ (W32 dirty upper bits + W64 full-width + wzr/xzr)
    cases.append(BranchCase(
        "04_cbz_cbnz_w32.S",
        (("CBZ", "W32"), ("CBNZ", "W32")),
        "\n".join([
            "mov x0, #0",
            *_mov64("x1", 0xDEADBEEF00000000),  # W32 is 0 even though upper 32 bits non-zero
            "cbz w1, _cbz_w_dirty_taken",
            "add x0, x0, #100",
            "_cbz_w_dirty_taken:",
            "cbnz w1, _cbnz_w_dirty_bad",
            "add x0, x0, #1",
            "_cbnz_w_dirty_bad:",
            *_mov64("x2", 0x0000000080000000),
            "cbz w2, _cbz_w_nz_bad",
            "add x0, x0, #2",
            "_cbz_w_nz_bad:",
            "cbnz w2, _cbnz_w_nz_taken",
            "add x0, x0, #200",
            "_cbnz_w_nz_taken:",
            "cbz wzr, _cbz_wzr_taken",
            "add x0, x0, #400",
            "_cbz_wzr_taken:",
            "cbnz wzr, _cbnz_wzr_bad",
            "add x0, x0, #4",
            "_cbnz_wzr_bad:",
        ]),
    ))

    cases.append(BranchCase(
        "05_cbz_cbnz_w64.S",
        (("CBZ", "W64"), ("CBNZ", "W64")),
        "\n".join([
            "mov x0, #0",
            "mov x1, #0",
            *_mov64("x2", 0x0000000100000000),  # low 32 bits zero, bit 32 set!
            "cbz x1, _cbz_x_zero_taken",
            "add x0, x0, #100",
            "_cbz_x_zero_taken:",
            "cbz x2, _cbz_x_hi_bad",
            "add x0, x0, #1",
            "_cbz_x_hi_bad:",
            "cbnz x2, _cbnz_x_hi_taken",
            "add x0, x0, #200",
            "_cbnz_x_hi_taken:",
            "cbnz x1, _cbnz_x_zero_bad",
            "add x0, x0, #2",
            "_cbnz_x_zero_bad:",
            "cbz xzr, _cbz_xzr_taken",
            "add x0, x0, #400",
            "_cbz_xzr_taken:",
        ]),
    ))

    # 4. TBZ / TBNZ (W32 bits 0/15/31 with dirty upper bits; W64 bits 0/31/32/47/63)
    cases.append(BranchCase(
        "06_tbz_tbnz_w32.S",
        (("TBZ", "W32"), ("TBNZ", "W32")),
        "\n".join([
            "mov x0, #0",
            *_mov64("x1", 0xDEADBEEF80000001),  # w1 bits 0 and 31 are 1; bit 15 is 0
            "tbnz w1, #0, _tbnz_w_b0",
            "add x0, x0, #100",
            "_tbnz_w_b0:",
            "tbz w1, #0, _tbz_w_b0_bad",
            "add x0, x0, #1",
            "_tbz_w_b0_bad:",
            "tbz w1, #15, _tbz_w_b15",
            "add x0, x0, #200",
            "_tbz_w_b15:",
            "tbnz w1, #31, _tbnz_w_b31",
            "add x0, x0, #400",
            "_tbnz_w_b31:",
            *_mov64("x2", 0xFFFFFFFF00000000),  # bit 31 is 0 in W32
            "tbz w2, #31, _tbz_w_b31",
            "add x0, x0, #800",
            "_tbz_w_b31:",
        ]),
    ))

    cases.append(BranchCase(
        "07_tbz_tbnz_w64_highbits.S",
        (("TBZ", "W64"), ("TBNZ", "W64")),
        "\n".join([
            "mov x0, #0",
            *_mov64("x1", (1 << 63) | (1 << 47) | (1 << 32) | 1),
            *_mov64("x2", 0x00000000FFFFFFFF),  # bits 32..63 all 0
            # bit >= 32 tests (taken + not-taken for both tbz and tbnz)
            "tbnz x1, #32, _tbnz_32",
            "add x0, x0, #100",
            "_tbnz_32:",
            "tbz x1, #32, _tbz_32_bad",
            "add x0, x0, #1",
            "_tbz_32_bad:",
            "tbz x2, #32, _tbz_32_ok",
            "add x0, x0, #200",
            "_tbz_32_ok:",
            "tbnz x1, #47, _tbnz_47",
            "add x0, x0, #300",
            "_tbnz_47:",
            "tbnz x1, #63, _tbnz_63",
            "add x0, x0, #400",
            "_tbnz_63:",
            "tbz x2, #63, _tbz_63_ok",
            "add x0, x0, #500",
            "_tbz_63_ok:",
            "tbnz x2, #63, _tbnz_63_bad",
            "add x0, x0, #2",
            "_tbnz_63_bad:",
            "tbz x1, #0, _tbz_0_bad",
            "add x0, x0, #4",
            "_tbz_0_bad:",
            "tbz xzr, #63, _tbz_xzr_63",
            "add x0, x0, #600",
            "_tbz_xzr_63:",
        ]),
    ))

    # 5. BL / RET + LR return-address verification (zero absolute PCs before exit!)
    cases.append(BranchCase(
        "08_bl_ret_nested.S",
        (("BL", "W64"), ("RET", "W64"), ("B", "W64")),
        "\n".join([
            "mov x11, #0",
            "mov x12, #0",
            "bl _outer",
            "_after_outer:",
            "mov x10, #0",
            "mov x30, #0",
            "b _end_bl",
            "_outer:",
            "stp x29, x30, [sp, #-16]!",
            "adr x10, _after_outer",
            "cmp x30, x10",
            "cset x11, eq",
            "bl _inner",
            "_after_inner:",
            "ldp x29, x30, [sp], #16",
            "ret",
            "_inner:",
            "adr x10, _after_inner",
            "cmp x30, x10",
            "cset x12, eq",
            "ret",
            "_end_bl:",
            "subs xzr, xzr, xzr",
        ]),
    ))

    # 6. BLR / BR / RET Xn / ADR / ADRP (zero absolute PCs before exit!)
    cases.append(BranchCase(
        "09_blr_br_retx_adr.S",
        (("BLR", "W64"), ("BR", "W64"), ("RET", "W64"), ("B", "W64")),
        "\n".join([
            "mov x11, #0",
            "mov x13, #0",
            "mov x14, #0",
            "adr x12, _callee_blr",
            "blr x12",
            "_after_blr:",
            "adr x12, _br_target",
            "br x12",
            "mov x13, #999",
            "_br_target:",
            "mov x13, #42",
            "adr x15, _after_ret15",
            "b _callee_ret15",
            "mov x14, #999",
            "_after_ret15:",
            "adrp x10, _after_ret15",
            "adr x12, _after_ret15",
            "and x12, x12, #-4096",
            "cmp x10, x12",
            "cset x16, eq",
            "mov x10, #0",
            "mov x12, #0",
            "mov x15, #0",
            "mov x30, #0",
            "b _end_br",
            "_callee_blr:",
            "adr x10, _after_blr",
            "cmp x30, x10",
            "cset x11, eq",
            "ret",
            "_callee_ret15:",
            "mov x14, #77",
            "ret x15",
            "_end_br:",
            "subs xzr, xzr, xzr",
        ]),
    ))

    # 7. CCMP short-circuit branch & STP/LDP stack frame patterns
    cases.append(BranchCase(
        "10_ccmp_branch_and_stack.S",
        (("B_cond", "W64"), ("B", "W64")),
        "\n".join([
            "stp x1, x2, [sp, #-32]!",
            "stp x3, x4, [sp, #16]",
            "ldp x5, x6, [sp, #16]",
            "ldp x7, x8, [sp], #32",
            "mov x9, #10",
            "mov x10, #20",
            "cmp x9, #10",
            "ccmp x10, #20, #4, eq",
            "b.eq _ccmp_eq_taken",
            "mov x11, #999",
            "b _ccmp_done",
            "_ccmp_eq_taken:",
            "mov x11, #1",
            "cmp x9, #11",
            "ccmp x10, #20, #0, eq",
            "b.eq _ccmp_eq_bad",
            "mov x12, #2",
            "b _ccmp_done",
            "_ccmp_eq_bad:",
            "mov x12, #999",
            "_ccmp_done:",
            "subs xzr, xzr, xzr",
        ]),
    ))

    # 8. Fused sign-extending load + compare + branch (`armCmpMem` / `LDRSB`/`LDRSH`/`LDRSW`)
    cases.append(BranchCase(
        "11_mem_sext_cmp_branch.S",
        (("B_cond", "W64"), ("B", "W64")),
        "\n".join([
            *_mov64("x1", 0x80008080000000FF),
            "str x1, [sp, #-16]!",
            "ldrsb w2, [sp, #0]",   # -1 -> w2 = 0xffffffff
            "cmp w2, #0",
            "b.lt _sb_neg_ok",
            "mov x10, #999",
            "_sb_neg_ok:",
            "ldrsh x3, [sp, #4]",   # 0x8000 -> x3 = 0xffffffffffff8000
            "cmp x3, #0",
            "b.lt _sh_neg_ok",
            "mov x11, #999",
            "_sh_neg_ok:",
            "ldrsw x4, [sp, #4]",   # 0x80008080 -> negative
            "cmp x4, #0",
            "b.ge _sw_bad",
            "mov x12, #1",
            "b _mem_done",
            "_sw_bad:",
            "mov x12, #999",
            "_mem_done:",
            "add sp, sp, #16",
            "subs xzr, xzr, xzr",
        ]),
    ))

    return cases


def run_branch_files(out_dir: Path, fuzz_iters: int = 2) -> int:
    t0 = time.perf_counter()
    out_dir.mkdir(parents=True, exist_ok=True)
    assert_canary_arm64()

    asm_tests_script = BIN_ROOT / "Kraken/AArch64/Test/asm_tests.py"
    if not asm_tests_script.exists():
        raise FileNotFoundError(f"asm_tests.py not found at {asm_tests_script}")

    cases = build_branch_cases()
    for c in cases:
        (out_dir / c.filename).write_text(c.asm + "\n")

    print(f"[arm64-branch] generated {len(cases)} .S files in {out_dir}; invoking asm_tests.py (--fuzz {fuzz_iters})")
    proc = subprocess.run(
        [sys.executable, str(asm_tests_script), str(out_dir), "--fuzz", str(fuzz_iters)],
        cwd=BIN_ROOT,
        timeout=540,
    )

    covered = {k for c in cases for k in c.covered_keys}
    missing = [k for k in forms.SECTION_1_2_BRANCH_KEYS if k not in covered]
    wall = time.perf_counter() - t0

    print("\n=== AArch64 §1.2 Branch / Control-Flow Coverage ===")
    for op, w in forms.SECTION_1_2_BRANCH_KEYS:
        files = [c.filename for c in cases if (op, w) in c.covered_keys]
        st = "PASS" if (proc.returncode == 0 and files) else ("MISSING" if not files else "FAIL")
        print(f"  {op:8s} {w:4s}: {len(files):2d} file(s) [{st}]")

    print(
        f"[arm64-branch] §1.2 branch coverage: {len(forms.SECTION_1_2_BRANCH_KEYS) - len(missing)}/"
        f"{len(forms.SECTION_1_2_BRANCH_KEYS)} files={len(cases)} rc={proc.returncode} wall={wall:.1f}s"
    )

    summary = {
        "files": len(cases),
        "fuzz_iters": fuzz_iters,
        "returncode": proc.returncode,
        "branch_1_2_covered": len(forms.SECTION_1_2_BRANCH_KEYS) - len(missing),
        "branch_1_2_total": len(forms.SECTION_1_2_BRANCH_KEYS),
        "missing": [f"{op}:{w}" for op, w in missing],
        "wall_seconds": round(wall, 2),
    }
    (out_dir / "br_coverage.json").write_text(json.dumps(summary, indent=2) + "\n")

    t1_cov_path = out_dir.parent / "tier1_coverage.json"
    if t1_cov_path.exists():
        t1 = json.loads(t1_cov_path.read_text())
        comb_cov = t1.get("batch_1_2_covered", 0) + summary["branch_1_2_covered"]
        comb_tot = t1.get("batch_1_2_total", 0) + summary["branch_1_2_total"]
        pct = 100.0 * comb_cov / max(comb_tot, 1)
        print(f"[arm64-combined] §1.2 total coverage: {comb_cov}/{comb_tot} ({pct:.1f}%)")

    if missing:
        print(f"ERROR: missing branch ops: {missing}")
        return 1
    return proc.returncode


def main() -> int:
    ap = argparse.ArgumentParser(description="Per-file AArch64 branch/call/stack differential tests")
    ap.add_argument("--out", type=Path, default=None)
    ap.add_argument("--fuzz", type=int, default=2)
    args = ap.parse_args()

    if args.out is not None:
        return run_branch_files(args.out, fuzz_iters=args.fuzz)
    with tempfile.TemporaryDirectory(prefix="kisa_arm64_br_") as tmp:
        return run_branch_files(Path(tmp), fuzz_iters=args.fuzz)


if __name__ == "__main__":
    sys.exit(main())
