#!/usr/bin/env python3
"""Unit tests for scripts/check_pack64_vm.py."""

from __future__ import annotations

import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_pack64_vm as cpvm  # noqa: E402


GOOD_OBJDUMP_H = """\
Idx Name          Size      VMA               LMA               File off  Algn
 10 .text.lp_LeanQbe_LeanQbe_T_FastInterp_stepPacked___redArg 00001b16 0 0 1000 2**4
 11 .rodata.lp_LeanQbe_LeanQbe_T_FastInterp_stepPacked___redArg 00000400 0 0 2c00 2**2
 12 .text.lp_LeanQbe_LeanQbe_T_FastInterp_runPackedLoop___redArg 00002400 0 0 3000 2**4
 13 .rodata.lp_LeanQbe_LeanQbe_T_FastInterp_runPackedLoop___redArg 0000051c 0 0 5400 2**2
"""

GOOD_OBJDUMP_DR = """\
0000000000000000 <lp_LeanQbe_LeanQbe_T_FastInterp_stepPacked___redArg>:
   0: 42 0f b6 44 e6 18     movzbl 0x18(%rsi,%r12,8),%eax
   6: 48 8d 0d 00 00 00 00  lea 0x0(%rip),%rcx
      9: R_X86_64_PC32 .rodata.lp_LeanQbe_LeanQbe_T_FastInterp_stepPacked___redArg-0x4
   d: ff e0                 jmp *%rax
  10: e8 00 00 00 00        call 15 <lp_LeanQbe_LeanQbe_T_FastInterp_stepPacked___redArg+0x15>
      11: R_X86_64_PLT32 lean_alloc_small_object_core-0x4
  15: e9 00 00 00 00        jmp 1a <lp_LeanQbe_LeanQbe_T_FastInterp_stepPacked___redArg+0x1a>
      16: R_X86_64_PLT32 lp_LeanQbe_LeanQbe_T_FastInterp_stepPackCold___redArg-0x4

0000000000000000 <lp_LeanQbe_LeanQbe_T_FastInterp_runPackedLoop___redArg>:
   0: 42 0f b6 44 e6 18     movzbl 0x18(%rsi,%r12,8),%eax
   6: ff e1                 jmp *%rcx
   8: e8 00 00 00 00        call d <lp_LeanQbe_LeanQbe_T_FastInterp_runPackedLoop___redArg+0xd>
      9: R_X86_64_PLT32 lp_LeanQbe_LeanQbe_T_FastInterp_VM_execCall___redArg-0x4
   d: ff e0                 jmp *%rax
"""


def _make_lean_src(primary_n: int, sec_start: int = 41) -> str:
    prim_arms = "\n".join(f"  | {i} => none" for i in range(primary_n))
    sec_arms = "\n".join(f"  | {sec_start + i} => none" for i in range(5))
    return f"""\
@[expose, always_inline] public def stepPackSecondary (op : UInt8) : Option Nat :=
  match hOp : pb0 w hf with
{sec_arms}
  | _ => none

@[expose, always_inline] public def stepPacked (op : UInt8) : Option Nat :=
  -- commented | 99 => none should be ignored
  /- nested /- | 100 => none -/ -/
  match hOp : pb0 w hf with
{prim_arms}
  | _ => stepPackSecondary op
"""


class CheckPack64VMTests(unittest.TestCase):
    def test_source_42_arms_ok_and_43_rejected(self) -> None:
        ok_res = cpvm.analyze_pack64_source(_make_lean_src(42, sec_start=45))
        self.assertEqual(ok_res.errors, [])
        self.assertEqual(len(ok_res.primary_literals), 42)
        self.assertEqual(ok_res.primary_wildcards, 1)

        bad_res = cpvm.analyze_pack64_source(_make_lean_src(43, sec_start=50))
        self.assertTrue(any("cliff" in e for e in bad_res.errors), bad_res.errors)

    def test_source_overlap_rejected(self) -> None:
        res = cpvm.analyze_pack64_source(_make_lean_src(42, sec_start=10))
        self.assertTrue(any("share opcodes" in e for e in res.errors), res.errors)

    def test_objdump_good_passes(self) -> None:
        res = cpvm.analyze_pack64_objdump(GOOD_OBJDUMP_H, GOOD_OBJDUMP_DR)
        self.assertEqual(res.errors, [])
        step_sym = "lp_LeanQbe_LeanQbe_T_FastInterp_stepPacked___redArg"
        self.assertEqual(res.rodata_sizes[step_sym], 0x400)

    def test_objdump_split_rodata_and_cmp_ja_rejected(self) -> None:
        bad_h = GOOD_OBJDUMP_H.replace("00000400", "00000120", 1)
        bad_dr = GOOD_OBJDUMP_DR.replace(
            "   d: ff e0                 jmp *%rax",
            "   c: 83 f8 29              cmp $0x29,%eax\n"
            "   f: 77 20                 ja 31\n"
            "  11: ff e0                 jmp *%rax",
            1,
        )
        res = cpvm.analyze_pack64_objdump(bad_h, bad_dr)
        self.assertTrue(any("0x120 < 0x400" in e for e in res.errors), res.errors)
        self.assertTrue(any("switch cliff" in e for e in res.errors), res.errors)

    def test_objdump_forbidden_mem_frame_calls_rejected(self) -> None:
        bad_dr = GOOD_OBJDUMP_DR.replace(
            "lean_alloc_small_object_core-0x4",
            "lp_LeanQbe_LeanQbe_T_FastInterp_Mem_ld8-0x4",
        )
        res = cpvm.analyze_pack64_objdump(GOOD_OBJDUMP_H, bad_dr)
        self.assertTrue(any("forbidden out-of-line call" in e for e in res.errors), res.errors)

    def test_objdump_min_indirect_jmps_enforced(self) -> None:
        res = cpvm.analyze_pack64_objdump(GOOD_OBJDUMP_H, GOOD_OBJDUMP_DR, min_loop_indirect_jmps=5)
        self.assertTrue(any("indirect jump(s) < required 5" in e for e in res.errors), res.errors)

    def test_cli_graceful_skip_and_require_built(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            step_file = root / "LeanQbe/T/FastInterp/Pack64VMStep.lean"
            step_file.parent.mkdir(parents=True)
            step_file.write_text(_make_lean_src(42, sec_start=45), encoding="utf-8")
            (root / "LeanQbe/T/FastInterp/Pack64VM.lean").write_text(
                "-- split soundness module\n", encoding="utf-8"
            )
            self.assertEqual(cpvm.find_lean_src(root, None), step_file)
            self.assertEqual(cpvm.run_check(["--root", str(root)]), 0)
            self.assertEqual(cpvm.run_check(["--root", str(root), "--require-built"]), 1)

    def test_find_built_objs_prefers_split_exports(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            ir_dir = root / ".lake/build/ir/LeanQbe/T/FastInterp"
            ir_dir.mkdir(parents=True)
            step_exp = ir_dir / "Pack64VMStep.c.o.export"
            vm_exp = ir_dir / "Pack64VM.c.o.export"
            (ir_dir / "Pack64VMStep.c.o").write_bytes(b"")
            step_exp.write_bytes(b"")
            vm_exp.write_bytes(b"")
            self.assertEqual(cpvm.find_built_objs(root, None), [step_exp, vm_exp])
            self.assertEqual(cpvm.find_built_obj(root, None), step_exp)

    def test_live_repo_if_present(self) -> None:
        root = Path(__file__).resolve().parent.parent
        args = ["--root", str(root)]
        if cpvm.find_built_objs(root, None):
            args.append("--require-built")
        self.assertEqual(cpvm.run_check(args), 0)


if __name__ == "__main__":
    unittest.main()
