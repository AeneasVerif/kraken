#!/usr/bin/env python3
"""Unit tests for scripts/check_pack64_vm.py."""

from __future__ import annotations

import ast
import contextlib
import io
import os
import shutil
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import _common  # noqa: E402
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
   d: eb f1                 jmp 0 <lp_LeanQbe_LeanQbe_T_FastInterp_runPackedLoop___redArg>
"""


GOOD_SUPERCHAIN_OBJDUMP_H = """\
Idx Name          Size      VMA               LMA               File off  Algn
 10 .text.lp_LeanQbe_LeanQbe_T_FastInterp_execSup23___redArg 00000100 0 0 1000 2**4
 11 .text.lp_LeanQbe_LeanQbe_T_FastInterp_cset2___redArg 00000060 0 0 1100 2**4
"""

GOOD_SUPERCHAIN_OBJDUMP_DR = """\
0000000000000000 <lp_LeanQbe_LeanQbe_T_FastInterp_execSup23___redArg>:
   0: e8 00 00 00 00        call 5 <lp_LeanQbe_LeanQbe_T_FastInterp_execSup23___redArg+0x5>
      1: R_X86_64_PLT32 lean_alloc_small_object_core-0x4
   5: e8 00 00 00 00        call a <lp_LeanQbe_LeanQbe_T_FastInterp_execSup23___redArg+0xa>
      6: R_X86_64_PLT32 lean_copy_sarray_nonlinear-0x4
   a: e9 00 00 00 00        jmp f <lp_LeanQbe_LeanQbe_T_FastInterp_execSup23___redArg+0xf>
      b: R_X86_64_PLT32 lean_apply_3-0x4

0000000000000000 <lp_LeanQbe_LeanQbe_T_FastInterp_cset2___redArg>:
   0: e8 00 00 00 00        call 5 <lp_LeanQbe_LeanQbe_T_FastInterp_cset2___redArg+0x5>
      1: R_X86_64_PLT32 lean_copy_sarray_nonlinear-0x4
"""


def _make_lean_src(arm_count: int = 138, extra_arg: bool = False, include_secondary: bool = False) -> str:
    arms = "\n".join(f"  | .op{i}, hOp => none" for i in range(arm_count))
    extra = " (extra : UInt64)" if extra_arg else ""
    sec = (
        """
@[expose, always_inline] public def stepPackSecondary (op : UInt8) : Option Nat :=
  match hOp : pb0 w hf with
  | 0 => none
  | _ => none
"""
        if include_secondary
        else ""
    )
    return f"""\
@[expose, noinline] public def packOpOfByte (b : UInt8) : PackOp :=
  PackOp.ofByteBody b
{sec}
@[expose, always_inline] public def stepPackedOp (env : PackEnv) (w : ByteArray)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (inv : PackLoopInv env w pcByte hi mem bank) (hf : pcByte.toNat + 8 ≤ w.size)
    (op : PackOp) (hOp : packOpOfByte (pb0 w hf) = op) : Option Nat :=
  -- commented | .op250, hOp => none should be ignored
  /- nested /- | .op251, hOp => none -/ -/
  match op, hOp with
{arms}
  | _, _ => none

@[expose, always_inline] public def stepPacked (env : PackEnv) (w : ByteArray)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank){extra}
    (inv : PackLoopInv env w pcByte hi mem bank) : Option Nat :=
  stepPackedOp env w pcByte hi mem bank inv hf (packOpOfByte (pb0 w hf)) rfl
"""


def _make_pack64_op_src() -> str:
    ctors = " ".join(f"| op{i}" for i in range(256))
    return (
        f"public inductive PackOp where\n  {ctors}\n"
        "@[expose, noinline] public def PackOp.ofByte (b : UInt8) : PackOp := .op0\n"
        "public theorem PackOp.ctorIdx_ofByte (b : UInt8) : True := trivial\n"
    )


class CheckPack64VMTests(unittest.TestCase):
    def test_source_flat_packop_ok_and_regressions_rejected(self) -> None:
        ok_res = cpvm.analyze_pack64_source(_make_lean_src(138))
        self.assertEqual(ok_res.errors, [])
        self.assertEqual(len(ok_res.flat_arms), 138)
        self.assertEqual(ok_res.primary_wildcards, 1)
        self.assertEqual(ok_res.runtime_args, 6)

        bad_args = cpvm.analyze_pack64_source(_make_lean_src(138, extra_arg=True))
        self.assertTrue(any("runtime args" in e for e in bad_args.errors), bad_args.errors)

        bad_sec = cpvm.analyze_pack64_source(_make_lean_src(138, include_secondary=True))
        self.assertTrue(any("stepPackSecondary" in e for e in bad_sec.errors), bad_sec.errors)

        bad_few = cpvm.analyze_pack64_source(_make_lean_src(42))
        self.assertTrue(any("< 100" in e for e in bad_few.errors), bad_few.errors)

    def test_source_pack64_op_pure_check(self) -> None:
        good_op = _make_pack64_op_src()
        self.assertEqual(cpvm.analyze_pack64_op_source(good_op), [])
        bad_ext = good_op.replace("@[expose, noinline]", '@[extern c inline "#1"]')
        errs = cpvm.analyze_pack64_op_source(bad_ext)
        self.assertTrue(any("@[extern]" in e for e in errs), errs)

    def test_source_implemented_by_rejected_in_op_and_step(self) -> None:
        good_op = _make_pack64_op_src()
        for bad_op in (
            good_op.replace("@[expose, noinline]", "@[implemented_by fastOfByte]"),
            good_op.replace("@[expose, noinline]", "@[expose, implemented_by fastOfByte, noinline]"),
            good_op + "attribute [implemented_by fastOfByte] PackOp.ofByte\n",
        ):
            errs = cpvm.analyze_pack64_op_source(bad_op)
            self.assertTrue(any("implemented_by" in e for e in errs), (bad_op, errs))

        safe_op_comments = (
            "-- @[implemented_by ignored]\n"
            "/- nested /- attribute [implemented_by ignored] PackOp.ofByte -/ -/\n"
            'def opDoc : String := "@[implemented_by ignored]"\n'
            + good_op
        )
        self.assertEqual(cpvm.analyze_pack64_op_source(safe_op_comments), [])

        good_step = _make_lean_src(138)
        for bad_step in (
            good_step.replace(
                "@[expose, noinline] public def packOpOfByte",
                "@[expose, implemented_by fastOfByte, noinline] public def packOpOfByte",
            ),
            good_step.replace(
                "@[expose, always_inline] public def stepPackedOp",
                "@[implemented_by fastStepOp]\n@[expose, always_inline] public def stepPackedOp",
            ),
            good_step.replace(
                "@[expose, always_inline] public def stepPacked ",
                "@[implemented_by fastStep, expose, always_inline] public def stepPacked ",
            ),
            good_step + "@[implemented_by fastArm] public def packArm0 : Nat := 0\n",
            good_step + "attribute [implemented_by fastStep] stepPacked\n",
        ):
            res = cpvm.analyze_pack64_source(bad_step)
            self.assertTrue(any("implemented_by" in e for e in res.errors), res.errors)

        safe_step_comments = (
            "-- @[implemented_by ignored]\n"
            "/- nested /- implemented_by ignored -/ -/\n"
            'def stepDoc : String := "implemented_by ignored"\n'
            + good_step
        )
        self.assertEqual(cpvm.analyze_pack64_source(safe_step_comments).errors, [])

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            fi_dir = root / "LeanQbe/T/FastInterp"
            fi_dir.mkdir(parents=True)
            (fi_dir / "Pack64VMStep.lean").write_text(good_step, encoding="utf-8")
            (fi_dir / "Pack64Op.lean").write_text(
                good_op.replace("@[expose, noinline]", "@[implemented_by fastOfByte]"),
                encoding="utf-8",
            )
            rc, _, err = self._run_captured(["--root", str(root), "--no-warm-fallback"])
            self.assertEqual(rc, 1)
            self.assertIn("implemented_by", err)

    def test_objdump_good_passes(self) -> None:
        res = cpvm.analyze_pack64_objdump(GOOD_OBJDUMP_H, GOOD_OBJDUMP_DR)
        self.assertEqual(res.errors, [])
        step_sym = "lp_LeanQbe_LeanQbe_T_FastInterp_stepPacked___redArg"
        loop_sym = "lp_LeanQbe_LeanQbe_T_FastInterp_runPackedLoop___redArg"
        self.assertEqual(res.rodata_sizes[step_sym], 0x400)
        self.assertEqual(res.opcode_jmp_table_counts[loop_sym], 1)
        self.assertFalse(res.loop_layouts[loop_sym].straddles_64b)

    def test_objdump_depth2_tables_and_straddle_rejected(self) -> None:
        bad_h = GOOD_OBJDUMP_H.replace("00000400", "00000120", 1)
        bad_dr = GOOD_OBJDUMP_DR.replace(
            "   d: eb f1                 jmp 0 <lp_LeanQbe_LeanQbe_T_FastInterp_runPackedLoop___redArg>",
            "   d: ff e0                 jmp *%rax",
            1,
        )
        res = cpvm.analyze_pack64_objdump(bad_h, bad_dr)
        self.assertTrue(any("0x120 < 0x200" in e for e in res.errors), res.errors)
        self.assertTrue(any("expected exactly 1 opcode `jmp *`" in e for e in res.errors), res.errors)

        # Header straddling 64B cache line (0x38..0x41 crosses 0x40)
        straddle_dr = """\
0000000000000000 <lp_LeanQbe_LeanQbe_T_FastInterp_runPackedLoop___redArg>:
   0: eb 36                 jmp 38 <lp_LeanQbe_LeanQbe_T_FastInterp_runPackedLoop___redArg+0x38>
  38: 42 0f b6 44 e6 18     movzbl 0x18(%rsi,%r12,8),%eax
  3e: 89 c0                 mov %eax,%eax
  40: ff e0                 jmp *%rax
  42: eb f4                 jmp 38 <lp_LeanQbe_LeanQbe_T_FastInterp_runPackedLoop___redArg+0x38>
"""
        sres = cpvm.analyze_pack64_objdump(
            GOOD_OBJDUMP_H, straddle_dr, require_step_packed=False
        )
        self.assertTrue(any("STRADDLE_64B=YES" in e for e in sres.errors), sres.errors)

    def test_objdump_forbidden_mem_frame_and_linked_ofbyte_rejected(self) -> None:
        bad_dr = GOOD_OBJDUMP_DR.replace(
            "lean_alloc_small_object_core-0x4",
            "lp_LeanQbe_LeanQbe_T_FastInterp_Mem_ld8-0x4",
        )
        res = cpvm.analyze_pack64_objdump(GOOD_OBJDUMP_H, bad_dr)
        self.assertTrue(any("forbidden out-of-line call" in e for e in res.errors), res.errors)

        ofbyte_dr = GOOD_OBJDUMP_DR.replace(
            "lp_LeanQbe_LeanQbe_T_FastInterp_VM_execCall___redArg-0x4",
            "lp_LeanQbe_LeanQbe_T_FastInterp_packOpOfByte-0x4",
        )
        # Allowed in unlinked single-TU non-LTO .c.o for runPackedLoop, rejected in linked ELF
        unlinked_res = cpvm.analyze_pack64_objdump(GOOD_OBJDUMP_H, ofbyte_dr, linked_elf=False)
        self.assertEqual(unlinked_res.errors, [])
        linked_res = cpvm.analyze_pack64_objdump(GOOD_OBJDUMP_H, ofbyte_dr, linked_elf=True)
        self.assertTrue(any("packOpOfByte" in e for e in linked_res.errors), linked_res.errors)

    def test_objdump_min_indirect_jmps_enforced(self) -> None:
        res = cpvm.analyze_pack64_objdump(GOOD_OBJDUMP_H, GOOD_OBJDUMP_DR, min_loop_indirect_jmps=5)
        self.assertTrue(any("indirect jump(s) < required 5" in e for e in res.errors), res.errors)

    def test_cli_graceful_skip_and_require_built(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            step_file = root / "LeanQbe/T/FastInterp/Pack64VMStep.lean"
            step_file.parent.mkdir(parents=True)
            step_file.write_text(_make_lean_src(138), encoding="utf-8")
            (root / "LeanQbe/T/FastInterp/Pack64VM.lean").write_text(
                "-- split soundness module\n", encoding="utf-8"
            )
            self.assertEqual(cpvm.find_lean_src(root, None), step_file)
            self.assertEqual(cpvm.run_check(["--root", str(root), "--no-warm-fallback"]), 0)
            self.assertEqual(
                cpvm.run_check(["--root", str(root), "--no-warm-fallback", "--require-built"]), 1
            )

    def test_find_built_objs_prefers_split_exports(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            ir_dir = root / ".lake/build/ir/LeanQbe/T/FastInterp"
            ir_dir.mkdir(parents=True)
            step_exp = ir_dir / "Pack64VMStep.c.o.export"
            vm_exp = ir_dir / "Pack64VM.c.o.export"
            sc_exp = ir_dir / "Pack64SuperChain.c.o.export"
            (ir_dir / "Pack64VMStep.c.o").write_bytes(b"")
            step_exp.write_bytes(b"")
            vm_exp.write_bytes(b"")
            self.assertEqual(cpvm.find_built_objs(root, None), [step_exp, vm_exp])
            self.assertEqual(cpvm.find_built_obj(root, None), step_exp)
            (ir_dir / "Pack64SuperChain.c.o").write_bytes(b"")
            sc_exp.write_bytes(b"")
            self.assertEqual(cpvm.find_built_objs(root, None), [step_exp, vm_exp, sc_exp])

    @staticmethod
    def _install_fake_objdump(dirpath: Path) -> Path:
        script = dirpath / "fake_objdump.py"
        script.write_text(
            f"""#!{sys.executable}
import sys
mode = sys.argv[1]
target = sys.argv[2]
if mode == "-h":
    if "Pack64VM." in target or "_Pack64VM." in target:
        print('''Idx Name          Size      VMA               LMA               File off  Algn
 12 .text.lp_LeanQbe_LeanQbe_T_FastInterp_runPackedLoop___redArg 00002400 0 0 3000 2**4
 13 .rodata.lp_LeanQbe_LeanQbe_T_FastInterp_runPackedLoop___redArg 0000051c 0 0 5400 2**2''')
    elif "Pack64SuperChain" in target:
        print('''Idx Name          Size      VMA               LMA               File off  Algn
 10 .text.lp_LeanQbe_LeanQbe_T_FastInterp_execSup23___redArg 00000100 0 0 1000 2**4
 11 .text.lp_LeanQbe_LeanQbe_T_FastInterp_cset2___redArg 00000060 0 0 1100 2**4''')
    else:
        print('''Idx Name          Size      VMA               LMA               File off  Algn
 10 .text.lp_LeanQbe_LeanQbe_T_FastInterp_stepPacked___redArg 00001b16 0 0 1000 2**4
 11 .rodata.lp_LeanQbe_LeanQbe_T_FastInterp_stepPacked___redArg 00000400 0 0 2c00 2**2''')
elif mode == "-dr":
    if "Pack64VM." in target or "_Pack64VM." in target:
        print('''0000000000000000 <lp_LeanQbe_LeanQbe_T_FastInterp_runPackedLoop___redArg>:
   0: 42 0f b6 44 e6 18     movzbl 0x18(%rsi,%r12,8),%eax
   6: ff e1                 jmp *%rcx
   8: e8 00 00 00 00        call d <lp_LeanQbe_LeanQbe_T_FastInterp_runPackedLoop___redArg+0xd>
      9: R_X86_64_PLT32 lp_LeanQbe_LeanQbe_T_FastInterp_VM_execCall___redArg-0x4
   d: eb f1                 jmp 0 <lp_LeanQbe_LeanQbe_T_FastInterp_runPackedLoop___redArg>''')
    elif "Pack64SuperChain" in target:
        print('''0000000000000000 <lp_LeanQbe_LeanQbe_T_FastInterp_execSup23___redArg>:
   0: e8 00 00 00 00        call 5 <lp_LeanQbe_LeanQbe_T_FastInterp_execSup23___redArg+0x5>
      1: R_X86_64_PLT32 lean_alloc_small_object_core-0x4
   5: e8 00 00 00 00        call a <lp_LeanQbe_LeanQbe_T_FastInterp_execSup23___redArg+0xa>
      6: R_X86_64_PLT32 lean_copy_sarray_nonlinear-0x4
   a: e9 00 00 00 00        jmp f <lp_LeanQbe_LeanQbe_T_FastInterp_execSup23___redArg+0xf>
      b: R_X86_64_PLT32 lean_apply_3-0x4

0000000000000000 <lp_LeanQbe_LeanQbe_T_FastInterp_cset2___redArg>:
   0: e8 00 00 00 00        call 5 <lp_LeanQbe_LeanQbe_T_FastInterp_cset2___redArg+0x5>
      1: R_X86_64_PLT32 lean_copy_sarray_nonlinear-0x4''')
    else:
        print('''0000000000000000 <lp_LeanQbe_LeanQbe_T_FastInterp_stepPacked___redArg>:
   0: 42 0f b6 44 e6 18     movzbl 0x18(%rsi,%r12,8),%eax
   6: 48 8d 0d 00 00 00 00  lea 0x0(%rip),%rcx
      9: R_X86_64_PC32 .rodata.lp_LeanQbe_LeanQbe_T_FastInterp_stepPacked___redArg-0x4
   d: ff e0                 jmp *%rax
  10: e8 00 00 00 00        call 15 <lp_LeanQbe_LeanQbe_T_FastInterp_stepPacked___redArg+0x15>
      11: R_X86_64_PLT32 lean_alloc_small_object_core-0x4
  15: e9 00 00 00 00        jmp 1a <lp_LeanQbe_LeanQbe_T_FastInterp_stepPacked___redArg+0x1a>
      16: R_X86_64_PLT32 lp_LeanQbe_LeanQbe_T_FastInterp_stepPackCold___redArg-0x4''')
""",
            encoding="utf-8",
        )
        script.chmod(0o755)
        return script

    @staticmethod
    def _run_captured(argv: list[str]) -> tuple[int, str, str]:
        out = io.StringIO()
        err = io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            rc = cpvm.run_check(argv)
        return rc, out.getvalue(), err.getvalue()

    def test_stale_tagging_require_fresh_trace_and_dirty_git(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td)
            repo = base / "repo"
            repo.mkdir()
            fake_objdump = self._install_fake_objdump(base)

            commit_ts = 1_700_000_000
            env = {
                "GIT_AUTHOR_NAME": "Test",
                "GIT_AUTHOR_EMAIL": "test@example.com",
                "GIT_AUTHOR_DATE": f"{commit_ts} +0000",
                "GIT_COMMITTER_NAME": "Test",
                "GIT_COMMITTER_EMAIL": "test@example.com",
                "GIT_COMMITTER_DATE": f"{commit_ts} +0000",
            }
            subprocess.run(["git", "init", "-q"], cwd=repo, check=True)
            step_lean = repo / "LeanQbe/T/FastInterp/Pack64VMStep.lean"
            vm_lean = repo / "LeanQbe/T/FastInterp/Pack64VM.lean"
            step_lean.parent.mkdir(parents=True)
            step_lean.write_text(_make_lean_src(138), encoding="utf-8")
            vm_lean.write_text("-- split soundness module\n", encoding="utf-8")
            subprocess.run(
                [
                    "git",
                    "add",
                    "LeanQbe/T/FastInterp/Pack64VMStep.lean",
                    "LeanQbe/T/FastInterp/Pack64VM.lean",
                ],
                cwd=repo,
                check=True,
            )
            subprocess.run(["git", "commit", "-q", "-m", "init"], cwd=repo, env=env, check=True)

            # Simulate worktree checkout touching clean files to `now`:
            # clean tracked files must compare against `git log -1 %ct`, not checkout mtime.
            checkout_ts = commit_ts + 50_000
            os.utime(step_lean, (checkout_ts, checkout_ts))
            os.utime(vm_lean, (checkout_ts, checkout_ts))

            ir_dir = repo / ".lake/build/ir/LeanQbe/T/FastInterp"
            ir_dir.mkdir(parents=True)
            step_obj = ir_dir / "Pack64VMStep.c.o.export"
            vm_obj = ir_dir / "Pack64VM.c.o.export"
            step_obj.write_bytes(b"")
            vm_obj.write_bytes(b"")
            os.utime(step_obj, (commit_ts + 100, commit_ts + 100))

            # `.trace` mtime precedence: hardlinked old `.c.o.export` + newer `.trace` => fresh.
            os.utime(vm_obj, (commit_ts - 5_000, commit_ts - 5_000))
            vm_trace = ir_dir / "Pack64VM.c.o.export.trace"
            vm_trace.write_text("{}", encoding="utf-8")
            os.utime(vm_trace, (commit_ts + 120, commit_ts + 120))

            base_args = [
                "--root",
                str(repo),
                "--no-warm-fallback",
                "--objdump",
                str(fake_objdump),
            ]
            rc, out, err = self._run_captured([*base_args, "--require-built", "--require-fresh"])
            self.assertEqual(rc, 0, err)
            self.assertIn("object OK", out)
            self.assertNotIn("[STALE]", out)

            # Make `step_obj` + its `.trace` older than `commit_ts` => stale!
            os.utime(step_obj, (commit_ts - 2_000, commit_ts - 2_000))
            step_trace = ir_dir / "Pack64VMStep.c.o.export.trace"
            step_trace.write_text("{}", encoding="utf-8")
            os.utime(step_trace, (commit_ts - 1_000, commit_ts - 1_000))

            # Default mode tags `[STALE]` instead of silently printing `object OK`.
            rc, out, err = self._run_captured(base_args)
            self.assertEqual(rc, 0, err)
            self.assertIn("[STALE]", out)
            self.assertNotIn("object OK", out)

            # `--require-fresh` and `--require-built` both fail on stale objects.
            rc, _, err = self._run_captured([*base_args, "--require-fresh"])
            self.assertEqual(rc, 1)
            self.assertIn("[STALE]", err)

            rc, _, err = self._run_captured([*base_args, "--require-built"])
            self.assertEqual(rc, 1)
            self.assertIn("[STALE]", err)

            # `--allow-stale` waives `--require-built` staleness, while `--require-fresh` still fails.
            rc, out, err = self._run_captured([*base_args, "--require-built", "--allow-stale"])
            self.assertEqual(rc, 0, err)
            self.assertIn("[STALE]", out)
            self.assertNotIn("object OK", out)

            rc, _, err = self._run_captured(
                [*base_args, "--require-built", "--allow-stale", "--require-fresh"]
            )
            self.assertEqual(rc, 1)
            self.assertIn("[STALE]", err)

            # Refresh `step_obj`, then dirty `vm_lean` locally => fs mtime makes `vm_obj` stale.
            os.utime(step_trace, (commit_ts + 200, commit_ts + 200))
            vm_lean.write_text("-- dirty local edit\n", encoding="utf-8")
            os.utime(vm_lean, (commit_ts + 500, commit_ts + 500))
            rc, _, err = self._run_captured([*base_args, "--require-fresh"])
            self.assertEqual(rc, 1)
            self.assertIn("Pack64VM.c.o.export", err)
            self.assertIn("[STALE]", err)

    def test_newer_of_local_vs_warm_and_isolation(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td)
            repo = base / "repo"
            warm_root = base / "warm"
            fake_objdump = self._install_fake_objdump(base)

            t0 = int(time.time()) - 10_000
            step_lean = repo / "LeanQbe/T/FastInterp/Pack64VMStep.lean"
            vm_lean = repo / "LeanQbe/T/FastInterp/Pack64VM.lean"
            step_lean.parent.mkdir(parents=True)
            step_lean.write_text(_make_lean_src(138), encoding="utf-8")
            vm_lean.write_text("-- split soundness module\n", encoding="utf-8")
            os.utime(step_lean, (t0, t0))
            os.utime(vm_lean, (t0, t0))

            local_ir = repo / ".lake/build/ir/LeanQbe/T/FastInterp"
            warm_ir = warm_root / ".lake/build/ir/LeanQbe/T/FastInterp"
            local_ir.mkdir(parents=True)
            warm_ir.mkdir(parents=True)

            # Pack64VMStep: local stale (t0 - 500), warm fresh via `.trace` (t0 + 500) => warm wins.
            local_step = local_ir / "Pack64VMStep.c.o.export"
            warm_step = warm_ir / "Pack64VMStep.c.o.export"
            warm_step_tr = warm_ir / "Pack64VMStep.c.o.export.trace"
            local_step.write_bytes(b"")
            warm_step.write_bytes(b"")
            warm_step_tr.write_text("{}", encoding="utf-8")
            os.utime(local_step, (t0 - 500, t0 - 500))
            os.utime(warm_step, (t0 - 1_000, t0 - 1_000))
            os.utime(warm_step_tr, (t0 + 500, t0 + 500))

            # Pack64VM: local fresh & newer (t0 + 700), warm stale (t0 - 300) => local wins.
            local_vm = local_ir / "Pack64VM.c.o.export"
            warm_vm = warm_ir / "Pack64VM.c.o.export"
            local_vm.write_bytes(b"")
            warm_vm.write_bytes(b"")
            os.utime(local_vm, (t0 + 700, t0 + 700))
            os.utime(warm_vm, (t0 - 300, t0 - 300))

            # Auto-selection picks warm step + local vm => fresh & passes `--require-fresh`.
            rc, out, err = self._run_captured(
                [
                    "--root",
                    str(repo),
                    "--warm-dir",
                    str(warm_root),
                    "--objdump",
                    str(fake_objdump),
                    "--require-built",
                    "--require-fresh",
                ]
            )
            self.assertEqual(rc, 0, err)
            self.assertIn("object OK", out)
            self.assertIn("source=warm+local", out)

            # `--no-warm-fallback` forces local-only => sees stale local step & fails `--require-fresh`.
            rc, _, err = self._run_captured(
                [
                    "--root",
                    str(repo),
                    "--warm-dir",
                    str(warm_root),
                    "--no-warm-fallback",
                    "--objdump",
                    str(fake_objdump),
                    "--require-fresh",
                ]
            )
            self.assertEqual(rc, 1)
            self.assertIn("Pack64VMStep.c.o.export[local:", err)

            # Explicit `--obj` pinning ignores warm cache even without `--no-warm-fallback`.
            rc, _, err = self._run_captured(
                [
                    "--root",
                    str(repo),
                    "--warm-dir",
                    str(warm_root),
                    "--obj",
                    str(local_step),
                    "--objdump",
                    str(fake_objdump),
                    "--require-fresh",
                ]
            )
            self.assertEqual(rc, 1)
            self.assertIn("Pack64VMStep.c.o.export[explicit:", err)

    def test_stale_c_file_caught_in_ir_and_compile_c(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td)
            repo = base / "repo"
            fake_objdump = self._install_fake_objdump(base)
            t0 = int(time.time()) - 5_000
            step_lean = repo / "LeanQbe/T/FastInterp/Pack64VMStep.lean"
            step_lean.parent.mkdir(parents=True)
            step_lean.write_text(_make_lean_src(138), encoding="utf-8")
            os.utime(step_lean, (t0, t0))

            ir_dir = repo / ".lake/build/ir/LeanQbe/T/FastInterp"
            ir_dir.mkdir(parents=True)
            step_obj = ir_dir / "Pack64VMStep.c.o.export"
            step_c = ir_dir / "Pack64VMStep.c"
            step_obj.write_bytes(b"")
            step_c.write_text("// dummy\n", encoding="utf-8")
            os.utime(step_obj, (t0 + 100, t0 + 100))
            os.utime(step_c, (t0 - 100, t0 - 100))

            # Stale sibling `.c` is caught even when `.c.o.export` was touched.
            rc, _, err = self._run_captured(
                [
                    "--root",
                    str(repo),
                    "--no-warm-fallback",
                    "--objdump",
                    str(fake_objdump),
                    "--require-fresh",
                ]
            )
            self.assertEqual(rc, 1)
            self.assertIn("Pack64VMStep.c[local:", err)

            # `--c-file` + `--compile-c` checks `.c` freshness, not temporary `.o` mtime.
            with mock.patch.object(
                cpvm, "compile_pack64_c_to_obj", lambda _c, out_o, _r: out_o.write_bytes(b"")
            ):
                rc, _, err = self._run_captured(
                    [
                        "--root",
                        str(repo),
                        "--c-file",
                        str(step_c),
                        "--compile-c",
                        "--objdump",
                        str(fake_objdump),
                        "--require-fresh",
                    ]
                )
            self.assertEqual(rc, 1)
            self.assertIn("Pack64VMStep.c[explicit:", err)

    def test_pack64_op_freshness_tracking(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td)
            repo = base / "repo"
            repo.mkdir()
            fake_objdump = self._install_fake_objdump(base)

            commit_ts = 1_700_000_000
            env = {
                "GIT_AUTHOR_NAME": "Test",
                "GIT_AUTHOR_EMAIL": "test@example.com",
                "GIT_AUTHOR_DATE": f"{commit_ts} +0000",
                "GIT_COMMITTER_NAME": "Test",
                "GIT_COMMITTER_EMAIL": "test@example.com",
                "GIT_COMMITTER_DATE": f"{commit_ts} +0000",
            }
            subprocess.run(["git", "init", "-q"], cwd=repo, check=True)
            fi_dir = repo / "LeanQbe/T/FastInterp"
            fi_dir.mkdir(parents=True)
            op_lean = fi_dir / "Pack64Op.lean"
            step_lean = fi_dir / "Pack64VMStep.lean"
            vm_lean = fi_dir / "Pack64VM.lean"
            op_lean.write_text(_make_pack64_op_src(), encoding="utf-8")
            step_lean.write_text(_make_lean_src(138), encoding="utf-8")
            vm_lean.write_text("-- split soundness module\n", encoding="utf-8")
            subprocess.run(
                [
                    "git",
                    "add",
                    "LeanQbe/T/FastInterp/Pack64Op.lean",
                    "LeanQbe/T/FastInterp/Pack64VMStep.lean",
                    "LeanQbe/T/FastInterp/Pack64VM.lean",
                ],
                cwd=repo,
                check=True,
            )
            subprocess.run(["git", "commit", "-q", "-m", "init"], cwd=repo, env=env, check=True)

            checkout_ts = commit_ts + 50_000
            for src in (op_lean, step_lean, vm_lean):
                os.utime(src, (checkout_ts, checkout_ts))

            ir_dir = repo / ".lake/build/ir/LeanQbe/T/FastInterp"
            ir_dir.mkdir(parents=True)
            step_obj = ir_dir / "Pack64VMStep.c.o.export"
            step_c = ir_dir / "Pack64VMStep.c"
            vm_obj = ir_dir / "Pack64VM.c.o.export"
            vm_c = ir_dir / "Pack64VM.c"
            for art in (step_obj, vm_obj):
                art.write_bytes(b"")
                os.utime(art, (commit_ts + 100, commit_ts + 100))
            for art_c in (step_c, vm_c):
                art_c.write_text("// dummy\n", encoding="utf-8")
                os.utime(art_c, (commit_ts + 100, commit_ts + 100))

            base_args = [
                "--root",
                str(repo),
                "--no-warm-fallback",
                "--objdump",
                str(fake_objdump),
            ]
            rc, out, err = self._run_captured([*base_args, "--require-built", "--require-fresh"])
            self.assertEqual(rc, 0, err)
            self.assertIn("object OK", out)

            # Dirty edit to `Pack64Op.lean` makes `Pack64VMStep.{c,c.o}` (and `Pack64VM`) stale.
            op_lean.write_text(_make_pack64_op_src() + "-- dirty edit\n", encoding="utf-8")
            os.utime(op_lean, (commit_ts + 500, commit_ts + 500))

            rc, out, err = self._run_captured(base_args)
            self.assertEqual(rc, 0, err)
            self.assertIn("[STALE]", out)
            self.assertNotIn("object OK", out)

            for flag in ("--require-fresh", "--require-built"):
                rc, _, err = self._run_captured([*base_args, flag])
                self.assertEqual(rc, 1)
                self.assertIn("[STALE]", err)
                self.assertIn("Pack64Op.lean", err)
                self.assertIn("Pack64VMStep.c.o.export", err)

            # `--c-file ... --compile-c --require-fresh` also catches stale vs `Pack64Op.lean`.
            with mock.patch.object(
                cpvm, "compile_pack64_c_to_obj", lambda _c, out_o, _r: out_o.write_bytes(b"")
            ):
                rc, _, err = self._run_captured(
                    [
                        *base_args,
                        "--c-file",
                        str(step_c),
                        "--compile-c",
                        "--require-fresh",
                    ]
                )
            self.assertEqual(rc, 1)
            self.assertIn("Pack64VMStep.c[explicit:Pack64Op.lean:", err)

            # Clean commit touching only `Pack64Op.lean` at `commit_ts + 2_000` still flags stale.
            env2 = dict(env)
            env2["GIT_AUTHOR_DATE"] = f"{commit_ts + 2_000} +0000"
            env2["GIT_COMMITTER_DATE"] = f"{commit_ts + 2_000} +0000"
            subprocess.run(
                ["git", "add", "LeanQbe/T/FastInterp/Pack64Op.lean"], cwd=repo, check=True
            )
            subprocess.run(["git", "commit", "-q", "-m", "op-update"], cwd=repo, env=env2, check=True)
            for src in (op_lean, step_lean, vm_lean):
                os.utime(src, (checkout_ts, checkout_ts))

            rc, _, err = self._run_captured([*base_args, "--require-fresh"])
            self.assertEqual(rc, 1)
            self.assertIn("Pack64Op.lean", err)

            for art in (step_obj, step_c, vm_obj, vm_c):
                os.utime(art, (commit_ts + 2_100, commit_ts + 2_100))
            rc, out, err = self._run_captured([*base_args, "--require-built", "--require-fresh"])
            self.assertEqual(rc, 0, err)
            self.assertIn("object OK", out)

    def test_source_superchain_and_support_forbidden_constructs_rejected(self) -> None:
        safe_sup = (
            "-- @[extern c inline \"ignored\"]\n"
            "/- nested /- @[implemented_by ignored] unsafe def x := 0 -/ -/\n"
            'def supDoc : String := "@[extern] implemented_by unsafe"\n'
            "@[expose, always_inline] public def execSup23 (x : UInt64) : UInt64 := x\n"
        )
        self.assertEqual(cpvm.analyze_pack64_support_source(safe_sup, "Pack64SuperChain.lean"), [])

        bad_snippets = [
            ("@[extern]", '@[extern "bad_c_sup"] public def execSup23 (x : UInt64) : UInt64 := x\n'),
            ("extern", 'attribute [extern "bad_c_sup"] execSup23\n'),
            ("implemented_by", "@[implemented_by fastSup] public def execSup23 : Nat := 0\n"),
            ("implemented_by", "attribute [implemented_by fastSup] execSup23\n"),
            ("unsafe", "unsafe def execSup23 : Nat := 0\n"),
            ("unsafe", "@[expose, always_inline] public unsafe def execSup23 : Nat := 0\n"),
        ]
        for expected_tok, bad_code in bad_snippets:
            errs = cpvm.analyze_pack64_support_source(bad_code, "Pack64SuperChain.lean")
            self.assertTrue(
                any("Pack64SuperChain.lean" in e and expected_tok in e for e in errs),
                (expected_tok, bad_code, errs),
            )

        leaf_modules = (
            "Pack64SuperChain.lean",
            "Pack64Dec.lean",
            "CallBank.lean",
            "Pack64Mem.lean",
            "Mem.lean",
            "VMTypes.lean",
            "DeepHelper.lean",
        )
        orig_texts: dict[str, str] = {
            "Pack64VM.lean": (
                "module\n"
                + "".join(
                    f"import LeanQbe.T.FastInterp.{m[:-5]}\n"
                    for m in leaf_modules
                    if m != "DeepHelper.lean"
                )
                + safe_sup
            ),
            "Pack64SuperChain.lean": "module\nimport LeanQbe.T.FastInterp.DeepHelper\n" + safe_sup,
        }
        for mod_name in leaf_modules:
            orig_texts.setdefault(mod_name, safe_sup)

        target_modules = ("Pack64VM.lean", *leaf_modules)
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            fi_dir = root / "LeanQbe/T/FastInterp"
            fi_dir.mkdir(parents=True)
            (fi_dir / "Pack64VMStep.lean").write_text(_make_lean_src(138), encoding="utf-8")
            (fi_dir / "Pack64Op.lean").write_text(_make_pack64_op_src(), encoding="utf-8")
            for mod_name in target_modules:
                (fi_dir / mod_name).write_text(orig_texts[mod_name], encoding="utf-8")

            rc, _, err = self._run_captured(["--root", str(root), "--no-warm-fallback"])
            self.assertEqual(rc, 0, err)

            for mod_name in target_modules:
                base_src = orig_texts[mod_name]
                for expected_tok, bad_code in bad_snippets:
                    (fi_dir / mod_name).write_text(base_src + bad_code, encoding="utf-8")
                    rc, _, err = self._run_captured(["--root", str(root), "--no-warm-fallback"])
                    self.assertEqual(rc, 1, (mod_name, expected_tok, err))
                    self.assertIn(mod_name, err)
                    self.assertIn(expected_tok, err)
                (fi_dir / mod_name).write_text(base_src, encoding="utf-8")

    def test_expected_sources_and_superchain_freshness_tracking(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td)
            repo = base / "repo"
            repo.mkdir()
            fake_objdump = self._install_fake_objdump(base)

            commit_ts = 1_700_000_000
            env = {
                "GIT_AUTHOR_NAME": "Test",
                "GIT_AUTHOR_EMAIL": "test@example.com",
                "GIT_AUTHOR_DATE": f"{commit_ts} +0000",
                "GIT_COMMITTER_NAME": "Test",
                "GIT_COMMITTER_EMAIL": "test@example.com",
                "GIT_COMMITTER_DATE": f"{commit_ts} +0000",
            }
            subprocess.run(["git", "init", "-q"], cwd=repo, check=True)
            fi_dir = repo / "LeanQbe/T/FastInterp"
            fi_dir.mkdir(parents=True)

            tracked_contents = {
                "Pack64Op.lean": _make_pack64_op_src(),
                "Pack64Dec.lean": "-- dec\n",
                "CallBank.lean": "-- callbank\n",
                "Pack64Mem.lean": "-- mem\n",
                "Pack64SuperChain.lean": "-- superchain\n",
                "Pack64VMStep.lean": _make_lean_src(138),
                "Pack64VM.lean": "-- vm loop\n",
            }
            for fname, body in tracked_contents.items():
                (fi_dir / fname).write_text(body, encoding="utf-8")

            subprocess.run(
                ["git", "add", *[f"LeanQbe/T/FastInterp/{fn}" for fn in tracked_contents]],
                cwd=repo,
                check=True,
            )
            subprocess.run(["git", "commit", "-q", "-m", "init"], cwd=repo, env=env, check=True)

            checkout_ts = commit_ts + 50_000
            for fname in tracked_contents:
                os.utime(fi_dir / fname, (checkout_ts, checkout_ts))

            ir_dir = repo / ".lake/build/ir/LeanQbe/T/FastInterp"
            ir_dir.mkdir(parents=True)
            objs = {
                t: ir_dir / f"{t}.c.o.export"
                for t in ("Pack64VMStep", "Pack64VM", "Pack64SuperChain")
            }
            c_files = {
                t: ir_dir / f"{t}.c"
                for t in ("Pack64VMStep", "Pack64VM", "Pack64SuperChain")
            }
            for art in (*objs.values(), *c_files.values()):
                if art.suffix == ".c":
                    art.write_text("// dummy\n", encoding="utf-8")
                else:
                    art.write_bytes(b"")
                os.utime(art, (commit_ts + 100, commit_ts + 100))

            step_deps = {
                p.name
                for p in cpvm._expected_sources_for_artifact(
                    objs["Pack64VMStep"], repo, fi_dir / "Pack64VMStep.lean"
                )
            }
            self.assertTrue(
                {
                    "Pack64VMStep.lean",
                    "Pack64Op.lean",
                    "Pack64SuperChain.lean",
                    "Pack64Dec.lean",
                    "CallBank.lean",
                    "Pack64Mem.lean",
                }.issubset(step_deps),
                step_deps,
            )
            sc_deps = {
                p.name
                for p in cpvm._expected_sources_for_artifact(
                    objs["Pack64SuperChain"], repo, fi_dir / "Pack64VMStep.lean"
                )
            }
            self.assertTrue(
                {
                    "Pack64SuperChain.lean",
                    "Pack64Dec.lean",
                    "CallBank.lean",
                    "Pack64Mem.lean",
                }.issubset(sc_deps),
                sc_deps,
            )

            base_args = [
                "--root",
                str(repo),
                "--no-warm-fallback",
                "--objdump",
                str(fake_objdump),
            ]
            rc, out, err = self._run_captured([*base_args, "--require-built", "--require-fresh"])
            self.assertEqual(rc, 0, err)
            self.assertIn("object OK", out)
            self.assertIn("Pack64SuperChain.c.o.export", out)

            for dep_name in ("Pack64SuperChain.lean", "Pack64Dec.lean", "CallBank.lean", "Pack64Mem.lean"):
                dep_path = fi_dir / dep_name
                orig = tracked_contents[dep_name]
                dep_path.write_text(orig + "-- dirty edit\n", encoding="utf-8")
                os.utime(dep_path, (commit_ts + 500, commit_ts + 500))
                for flag in ("--require-fresh", "--require-built"):
                    rc, _, err = self._run_captured([*base_args, flag])
                    self.assertEqual(rc, 1, (dep_name, flag, err))
                    self.assertIn("[STALE]", err)
                    self.assertIn(dep_name, err)
                    self.assertIn("Pack64SuperChain.c.o.export", err)
                    self.assertIn("Pack64VMStep.c.o.export", err)
                dep_path.write_text(orig, encoding="utf-8")
                os.utime(dep_path, (checkout_ts, checkout_ts))

            # Clean git commit to `Pack64SuperChain.lean` also invalidates stale objects.
            (fi_dir / "Pack64SuperChain.lean").write_text("-- superchain v2\n", encoding="utf-8")
            env2 = dict(env)
            env2["GIT_AUTHOR_DATE"] = f"{commit_ts + 2_000} +0000"
            env2["GIT_COMMITTER_DATE"] = f"{commit_ts + 2_000} +0000"
            subprocess.run(
                ["git", "add", "LeanQbe/T/FastInterp/Pack64SuperChain.lean"], cwd=repo, check=True
            )
            subprocess.run(["git", "commit", "-q", "-m", "sc-update"], cwd=repo, env=env2, check=True)
            for fname in tracked_contents:
                os.utime(fi_dir / fname, (checkout_ts, checkout_ts))

            rc, _, err = self._run_captured([*base_args, "--require-fresh"])
            self.assertEqual(rc, 1)
            self.assertIn("Pack64SuperChain.lean", err)

            # Lake unchanged-`.c` case: `CallBank.lean` updates, Lake updates `Pack64SuperChain.c.hash`
            # and rebuilds `Pack64VMStep` / `Pack64VM`, while keeping `Pack64SuperChain.c.o.export`
            # at `commit_ts + 2_100` (`>=` raw `Pack64SuperChain.c` mtime).
            for art in (*objs.values(), *c_files.values()):
                os.utime(art, (commit_ts + 2_100, commit_ts + 2_100))
            (fi_dir / "CallBank.lean").write_text("-- callbank v2\n", encoding="utf-8")
            env3 = dict(env)
            env3["GIT_AUTHOR_DATE"] = f"{commit_ts + 3_000} +0000"
            env3["GIT_COMMITTER_DATE"] = f"{commit_ts + 3_000} +0000"
            subprocess.run(
                ["git", "add", "LeanQbe/T/FastInterp/CallBank.lean"], cwd=repo, check=True
            )
            subprocess.run(["git", "commit", "-q", "-m", "cb-update"], cwd=repo, env=env3, check=True)
            for fname in tracked_contents:
                os.utime(fi_dir / fname, (checkout_ts, checkout_ts))
            for art in (objs["Pack64VMStep"], c_files["Pack64VMStep"], objs["Pack64VM"], c_files["Pack64VM"]):
                os.utime(art, (commit_ts + 3_100, commit_ts + 3_100))
            sc_hash = ir_dir / "Pack64SuperChain.c.hash"
            sc_hash.write_text("deadbeef", encoding="utf-8")
            os.utime(sc_hash, (commit_ts + 3_100, commit_ts + 3_100))

            rc, out, err = self._run_captured([*base_args, "--require-built", "--require-fresh"])
            self.assertEqual(rc, 0, err)
            self.assertIn("object OK", out)

    def test_objdump_pack64_superchain_audit_and_dead_allowlist_dropped(self) -> None:
        ok_res = cpvm.analyze_pack64_objdump(
            GOOD_SUPERCHAIN_OBJDUMP_H,
            GOOD_SUPERCHAIN_OBJDUMP_DR,
            require_step_packed=False,
            require_run_loop=False,
            require_superchain=True,
        )
        self.assertEqual(ok_res.errors, [])
        self.assertEqual(
            ok_res.superchain_syms,
            [
                "lp_LeanQbe_LeanQbe_T_FastInterp_cset2___redArg",
                "lp_LeanQbe_LeanQbe_T_FastInterp_execSup23___redArg",
            ],
        )

        # Missing Pack64SuperChain symbols rejected when require_superchain=True.
        no_sc_res = cpvm.analyze_pack64_objdump(
            GOOD_OBJDUMP_H, GOOD_OBJDUMP_DR, require_superchain=True
        )
        self.assertTrue(any("Pack64SuperChain" in e for e in no_sc_res.errors), no_sc_res.errors)

        # Forbidden/unexpected calls inside execSup* and cset* are rejected.
        for bad_target in (
            "lp_LeanQbe_LeanQbe_T_FastInterp_Mem_ld8",
            "lp_LeanQbe_LeanQbe_T_FastInterp_Frame_get",
            "custom_extern_superchain_fn",
            "lean_apply_4",
        ):
            bad_dr = GOOD_SUPERCHAIN_OBJDUMP_DR.replace("lean_copy_sarray_nonlinear", bad_target, 1)
            bad_res = cpvm.analyze_pack64_objdump(
                GOOD_SUPERCHAIN_OBJDUMP_H,
                bad_dr,
                require_step_packed=False,
                require_run_loop=False,
                require_superchain=True,
            )
            self.assertTrue(
                any(bad_target in e for e in bad_res.errors), (bad_target, bad_res.errors)
            )

        # `lean_apply_3` is only permitted inside unlinked `execSup*`, never inside `cset*` or linked ELFs.
        cset_apply_dr = (
            GOOD_SUPERCHAIN_OBJDUMP_DR.rsplit("lean_copy_sarray_nonlinear", 1)[0]
            + "lean_apply_3"
            + GOOD_SUPERCHAIN_OBJDUMP_DR.rsplit("lean_copy_sarray_nonlinear", 1)[1]
        )
        cset_bad = cpvm.analyze_pack64_objdump(
            GOOD_SUPERCHAIN_OBJDUMP_H,
            cset_apply_dr,
            require_step_packed=False,
            require_run_loop=False,
            require_superchain=True,
        )
        self.assertTrue(
            any("cset2___redArg" in e and "lean_apply_3" in e for e in cset_bad.errors),
            cset_bad.errors,
        )

        linked_sc = cpvm.analyze_pack64_objdump(
            GOOD_SUPERCHAIN_OBJDUMP_H,
            GOOD_SUPERCHAIN_OBJDUMP_DR,
            require_step_packed=False,
            require_run_loop=False,
            linked_elf=True,
            require_superchain=True,
        )
        self.assertTrue(any("lean_apply_3" in e for e in linked_sc.errors), linked_sc.errors)

        # Dead `acquireCleanFrame` allowlist entry must be removed.
        self.assertNotIn("acquireCleanFrame", cpvm.ALLOWED_LINKED_ELF_INLINED_SUBSTRS)
        acf_dr = GOOD_OBJDUMP_DR.replace(
            "lp_LeanQbe_LeanQbe_T_FastInterp_VM_execCall___redArg-0x4",
            "lp_LeanQbe_LeanQbe_T_FastInterp_CallBank_acquireCleanFrame___redArg-0x4",
        )
        acf_res = cpvm.analyze_pack64_objdump(GOOD_OBJDUMP_H, acf_dr, linked_elf=True)
        self.assertTrue(
            any("acquireCleanFrame" in e for e in acf_res.errors), acf_res.errors
        )

        # CLI `--require-built` rejects missing `Pack64SuperChain.c.o*` when `Pack64SuperChain.lean` exists,
        # and `--obj Pack64SuperChain.c.o.export` standalone audits cleanly.
        with tempfile.TemporaryDirectory() as td:
            base = Path(td)
            repo = base / "repo"
            fi_dir = repo / "LeanQbe/T/FastInterp"
            ir_dir = repo / ".lake/build/ir/LeanQbe/T/FastInterp"
            fi_dir.mkdir(parents=True)
            ir_dir.mkdir(parents=True)
            fake_objdump = self._install_fake_objdump(base)

            (fi_dir / "Pack64VMStep.lean").write_text(_make_lean_src(138), encoding="utf-8")
            (fi_dir / "Pack64VM.lean").write_text("-- vm\n", encoding="utf-8")
            (fi_dir / "Pack64SuperChain.lean").write_text("-- sc\n", encoding="utf-8")
            step_obj = ir_dir / "Pack64VMStep.c.o.export"
            vm_obj = ir_dir / "Pack64VM.c.o.export"
            sc_obj = ir_dir / "Pack64SuperChain.c.o.export"
            step_obj.write_bytes(b"")
            vm_obj.write_bytes(b"")

            rc, _, err = self._run_captured(
                [
                    "--root", str(repo), "--no-warm-fallback",
                    "--objdump", str(fake_objdump), "--require-built",
                ]
            )
            self.assertEqual(rc, 1)
            self.assertIn("Pack64SuperChain", err)

            sc_obj.write_bytes(b"")
            rc, out, err = self._run_captured(
                [
                    "--root", str(repo), "--no-warm-fallback",
                    "--objdump", str(fake_objdump), "--obj", str(sc_obj),
                ]
            )
            self.assertEqual(rc, 0, err)
            self.assertIn("Pack64SuperChain.c.o.export", out)

    def test_source_only_and_preflight_3e_fast_path(self) -> None:
        scripts_dir = Path(__file__).resolve().parent
        git_env = {
            **os.environ,
            "GIT_CONFIG_GLOBAL": "/dev/null",
            "GIT_CONFIG_NOSYSTEM": "1",
            "GIT_AUTHOR_NAME": "Test",
            "GIT_COMMITTER_NAME": "Test",
            "GIT_AUTHOR_EMAIL": "test@example.com",
            "GIT_COMMITTER_EMAIL": "test@example.com",
        }
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            scripts = repo / "scripts"
            scripts.mkdir()
            for name in (
                "preflight.sh",
                "check_pack64_vm.py",
                "_common.py",
                "_lean_lexer.py",
                "lean_imports.py",
                "c0_layout.py",
            ):
                shutil.copy2(scripts_dir / name, scripts / name)
            for dname in ("c0_scopes.d", "c0_legacy_baseline.d"):
                shutil.copytree(scripts_dir / dname, scripts / dname)
            (scripts / "check_firewall.py").write_text("import sys\nsys.exit(0)\n", encoding="utf-8")
            (scripts / "sync_hubs.py").write_text("import sys\nsys.exit(0)\n", encoding="utf-8")

            fi_dir = repo / "LeanQbe/T/FastInterp"
            fi_dir.mkdir(parents=True)
            (fi_dir / "Pack64VMStep.lean").write_text(_make_lean_src(138), encoding="utf-8")
            (fi_dir / "Pack64Op.lean").write_text(_make_pack64_op_src(), encoding="utf-8")
            support_mods = (
                "Pack64SuperChain.lean",
                "Pack64Dec.lean",
                "CallBank.lean",
                "Pack64Mem.lean",
                "Mem.lean",
                "VMTypes.lean",
            )
            for sup_name in support_mods:
                (fi_dir / sup_name).write_text(
                    "public def supOk : Nat := 1\n", encoding="utf-8"
                )
            (fi_dir / "Pack64VM.lean").write_text(
                "module\n"
                + "".join(f"import LeanQbe.T.FastInterp.{m[:-5]}\n" for m in support_mods)
                + "public def supOk : Nat := 1\n",
                encoding="utf-8",
            )
            (repo / "README.md").write_text("ok\n", encoding="utf-8")

            # `--source-only` succeeds without `.c.o*` (even if corrupt `.c.o.export` exists).
            ir_dir = repo / ".lake/build/ir/LeanQbe/T/FastInterp"
            ir_dir.mkdir(parents=True)
            (ir_dir / "Pack64VMStep.c.o.export").write_bytes(b"not an ELF")
            rc, out, err = self._run_captured(["--root", str(repo), "--source-only"])
            self.assertEqual(rc, 0, err)
            self.assertIn(
                "dispatch=flat_packop, flat_arms=138, wildcards=1, runtime_args=6<=6",
                out,
            )
            self.assertNotIn("object", out)
            with contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as cm:
                cpvm.run_check(["--root", str(repo), "--source-only", "--require-built"])
            self.assertEqual(cm.exception.code, 2)

            subprocess.run(["git", "init", "-q"], cwd=repo, env=git_env, check=True)
            subprocess.run(["git", "add", "-A"], cwd=repo, env=git_env, check=True)
            subprocess.run(["git", "commit", "-q", "-m", "base"], cwd=repo, env=git_env, check=True)
            base_sha = subprocess.check_output(
                ["git", "rev-parse", "HEAD"], cwd=repo, text=True
            ).strip()

            # Non-FastInterp edit keeps `FastInterp` unchanged vs `$BASE` -> hits step 3e fast-path.
            (repo / "README.md").write_text("ok v2\n", encoding="utf-8")
            subprocess.run(["git", "add", "README.md"], cwd=repo, env=git_env, check=True)
            subprocess.run(["git", "commit", "-q", "-m", "docs"], cwd=repo, env=git_env, check=True)

            pf_ok = subprocess.run(
                ["bash", str(scripts / "preflight.sh"), base_sha],
                cwd=repo,
                env=git_env,
                capture_output=True,
                text=True,
                timeout=30,
                check=False,
            )
            self.assertEqual(pf_ok.returncode, 0, pf_ok.stdout + pf_ok.stderr)
            self.assertIn(
                "check_pack64_vm: source OK (Pack64VMStep.lean; "
                "dispatch=flat_packop, flat_arms=138, wildcards=1, runtime_args=6<=6) "
                "[obj check skipped: FastInterp unchanged vs base]",
                pf_ok.stdout,
            )
            self.assertNotIn("primary_arms=", pf_ok.stdout)
            self.assertNotIn("secondary_arms=", pf_ok.stdout)

            # Even when `FastInterp` is unchanged vs `$BASE`, step 3e fast-path still runs
            # `analyze_pack64_support_source` / `analyze_pack64_op_source` and rejects violations.
            for bad_rel, bad_body, needle in (
                (
                    "Pack64SuperChain.lean",
                    '@[extern "bad_c"] public def badSup : Nat := 0\n',
                    "@[extern]",
                ),
                (
                    "Mem.lean",
                    "unsafe def badMem : Nat := 0\n",
                    "unsafe",
                ),
                (
                    "Pack64Op.lean",
                    _make_pack64_op_src().replace("@[expose, noinline]", "@[implemented_by fastOp]"),
                    "implemented_by",
                ),
            ):
                orig = (fi_dir / bad_rel).read_text(encoding="utf-8")
                (fi_dir / bad_rel).write_text(bad_body, encoding="utf-8")
                subprocess.run(["git", "add", "-A"], cwd=repo, env=git_env, check=True)
                subprocess.run(
                    ["git", "commit", "-q", "--amend", "--no-edit"],
                    cwd=repo,
                    env=git_env,
                    check=True,
                )
                # Point BASE at HEAD so `FastInterp` is unchanged vs `$BASE`!
                pf_bad = subprocess.run(
                    ["bash", str(scripts / "preflight.sh"), "HEAD"],
                    cwd=repo,
                    env=git_env,
                    capture_output=True,
                    text=True,
                    timeout=30,
                    check=False,
                )
                self.assertNotEqual(pf_bad.returncode, 0, (bad_rel, pf_bad.stdout, pf_bad.stderr))
                self.assertIn(bad_rel, pf_bad.stderr)
                self.assertIn(needle, pf_bad.stderr)
                (fi_dir / bad_rel).write_text(orig, encoding="utf-8")

    def test_live_repo_if_present(self) -> None:
        root = Path(__file__).resolve().parent.parent
        args = ["--root", str(root)]
        selected = cpvm.select_built_objs_with_origin(root, None, allow_warm_fallback=True)
        if selected:
            freshness = cpvm.check_artifacts_freshness(
                root, selected, cpvm.find_lean_src(root, None)
            )
            if all(not f.stale for f in freshness):
                args.extend(["--require-built", "--require-fresh"])
        self.assertEqual(cpvm.run_check(args), 0)

    def test_transitive_support_scan_and_bytearray_le_allowlist(self) -> None:
        live_root = Path(__file__).resolve().parent.parent
        live_names = {
            p.name
            for p in cpvm.collect_pack64_support_sources(
                live_root, cpvm.find_lean_src(live_root, None)
            )
        }
        for expected in (
            "Pack64.lean",
            "SuperOpSpec.lean",
            "ByteArrayLE.lean",
            "Pack64StdKernel.lean",
            "Pack64Float64.lean",
            "Pack64Closure.lean",
        ):
            self.assertIn(expected, live_names)

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            fi_dir = root / "LeanQbe/T/FastInterp"
            sub_dir = fi_dir / "Sub"
            sub_dir.mkdir(parents=True)
            (fi_dir / "Pack64VMStep.lean").write_text(_make_lean_src(138), encoding="utf-8")
            (fi_dir / "Pack64Op.lean").write_text(_make_pack64_op_src(), encoding="utf-8")
            (fi_dir / "Pack64VM.lean").write_text(
                "module\npublic import LeanQbe.T.FastInterp.ModA\n"
                "public import LeanQbe.T.FastInterp.ByteArrayLE\n",
                encoding="utf-8",
            )
            (fi_dir / "ModA.lean").write_text(
                "module\npublic import LeanQbe.T.FastInterp.Sub.ModB\n",
                encoding="utf-8",
            )
            (sub_dir / "ModB.lean").write_text(
                "module\npublic import LeanQbe.T.FastInterp.ModA\npublic def ok : Nat := 1\n",
                encoding="utf-8",
            )
            good_poly = (
                'module\n@[expose, extern c inline "return 0;"]\n'
                "public def le32 : UInt64 := 0\n"
            )
            (fi_dir / "ByteArrayLE.lean").write_text(good_poly, encoding="utf-8")
            rc, _, err = self._run_captured(["--root", str(root), "--no-warm-fallback"])
            self.assertEqual(rc, 0, err)

            # Non-allowlisted `@[extern]` inside `ByteArrayLE.lean` must still fail.
            (fi_dir / "ByteArrayLE.lean").write_text(
                good_poly + '@[extern "evil"]\npublic def bad : UInt64 := 0\n',
                encoding="utf-8",
            )
            rc_bad, _, err_bad = self._run_captured(["--root", str(root), "--no-warm-fallback"])
            self.assertEqual(rc_bad, 1, err_bad)
            self.assertIn("ByteArrayLE.lean", err_bad)
            self.assertIn("extern", err_bad)
            (fi_dir / "ByteArrayLE.lean").write_text(good_poly, encoding="utf-8")

            # Deep transitive import hazard (`Pack64VM -> ModA -> Sub.ModB`) must be caught.
            (sub_dir / "ModB.lean").write_text(
                "module\npublic unsafe def leak : Nat := 0\n",
                encoding="utf-8",
            )
            rc_deep, _, err_deep = self._run_captured(["--root", str(root), "--no-warm-fallback"])
            self.assertEqual(rc_deep, 1, err_deep)
            self.assertIn("ModB.lean", err_deep)
            self.assertIn("unsafe", err_deep)

    def test_superop_spec_missing_arm_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            fi_dir = root / "LeanQbe/T/FastInterp"
            fi_dir.mkdir(parents=True)
            (fi_dir / "Pack64VMStep.lean").write_text(_make_lean_src(138), encoding="utf-8")
            (fi_dir / "Pack64Op.lean").write_text(_make_pack64_op_src(), encoding="utf-8")
            (fi_dir / "SuperOpSpec.lean").write_text(
                "public def superTable : Array SuperDesc := #[\n"
                "  ⟨2, .pair .addI64 .jmp, .none, 0⟩,\n"
                "  ⟨155, .pair .cmpEq .select, .none, 0⟩\n"
                "]\n",
                encoding="utf-8",
            )
            rc, _, err = self._run_captured(["--root", str(root), "--source-only"])
            self.assertEqual(rc, 1, err)
            self.assertIn(".op155", err)
            self.assertIn("SuperOpSpec.lean", err)

    def test_warm_ir_dir_honors_xdg_cache_home(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            warm_ir = (
                Path(td)
                / "lean-qbe"
                / "warm-main-wt"
                / ".lake"
                / "build"
                / "ir"
                / "LeanQbe"
                / "T"
                / "FastInterp"
            )
            warm_ir.mkdir(parents=True)
            with mock.patch.dict(
                os.environ,
                {"XDG_CACHE_HOME": td, "WARM_MAIN_CACHE_WT": ""},
            ):
                self.assertEqual(cpvm.resolve_warm_ir_dir(), warm_ir)

    def test_warm_ir_dir_honors_warm_main_cache_wt_over_xdg(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td)
            xdg_root = base / "xdg"
            xdg_ir = xdg_root / "lean-qbe" / "warm-main-wt" / ".lake" / "build" / "ir" / "LeanQbe" / "T" / "FastInterp"
            custom_wt = base / "custom_warm_wt"
            custom_ir = custom_wt / ".lake" / "build" / "ir" / "LeanQbe" / "T" / "FastInterp"
            xdg_ir.mkdir(parents=True)
            custom_ir.mkdir(parents=True)
            with mock.patch.dict(
                os.environ,
                {"XDG_CACHE_HOME": str(xdg_root), "WARM_MAIN_CACHE_WT": str(custom_wt)},
            ):
                self.assertEqual(cpvm._default_warm_ir_dir(), custom_ir)
                self.assertEqual(cpvm.resolve_warm_ir_dir(), custom_ir)

    def test_expected_sources_transitive_imports_and_explicit_dir_fallback(self) -> None:
        live_root = Path(__file__).resolve().parent.parent
        live_step_deps = {
            p.name
            for p in cpvm._expected_sources_for_artifact(
                Path("Pack64VMStep.c"), live_root, cpvm.find_lean_src(live_root, None)
            )
        }
        for expected in (
            "Pack64VMStep.lean",
            "Pack64Op.lean",
            "Pack64.lean",
            "SuperOpSpec.lean",
            "ByteArrayLE.lean",
            "Pack64StdKernel.lean",
            "Pack64Closure.lean",
            "Pack64Float64.lean",
            "Instr.lean",
            "Descr.lean",
        ):
            self.assertIn(expected, live_step_deps)
        self.assertGreaterEqual(len(live_step_deps), 45)

        with tempfile.TemporaryDirectory() as td:
            base = Path(td)
            repo = base / "repo"
            repo.mkdir()
            fake_objdump = self._install_fake_objdump(base)

            t0 = int(time.time()) - 10_000
            fi_dir = repo / "LeanQbe/T/FastInterp"
            sub_dir = fi_dir / "Sub"
            sub_dir.mkdir(parents=True)
            (fi_dir / "Pack64Op.lean").write_text(_make_pack64_op_src(), encoding="utf-8")
            (fi_dir / "Pack64.lean").write_text("module\n", encoding="utf-8")
            (fi_dir / "SuperOpSpec.lean").write_text("module\n", encoding="utf-8")
            (fi_dir / "ByteArrayLE.lean").write_text(
                "module\npublic import LeanQbe.T.FastInterp.Sub.DeepLeaf\n",
                encoding="utf-8",
            )
            deep_leaf = sub_dir / "DeepLeaf.lean"
            deep_leaf.write_text("module\npublic def leaf : Nat := 1\n", encoding="utf-8")
            step_lean = fi_dir / "Pack64VMStep.lean"
            step_lean.write_text(
                "module\n"
                "public import LeanQbe.T.FastInterp.Pack64Op\n"
                "public import LeanQbe.T.FastInterp.ByteArrayLE\n"
                + _make_lean_src(138),
                encoding="utf-8",
            )
            vm_lean = fi_dir / "Pack64VM.lean"
            vm_lean.write_text(
                "module\npublic import LeanQbe.T.FastInterp.Pack64VMStep\n",
                encoding="utf-8",
            )
            for p in (
                fi_dir / "Pack64Op.lean",
                fi_dir / "Pack64.lean",
                fi_dir / "SuperOpSpec.lean",
                fi_dir / "ByteArrayLE.lean",
                deep_leaf,
                step_lean,
                vm_lean,
            ):
                os.utime(p, (t0, t0))

            ir_dir = repo / ".lake/build/ir/LeanQbe/T/FastInterp"
            ir_dir.mkdir(parents=True)
            step_obj = ir_dir / "Pack64VMStep.c.o.export"
            vm_obj = ir_dir / "Pack64VM.c.o.export"
            step_obj.write_bytes(b"")
            vm_obj.write_bytes(b"")
            os.utime(step_obj, (t0 + 100, t0 + 100))
            os.utime(vm_obj, (t0 + 100, t0 + 100))

            exp_step = cpvm._expected_sources_for_artifact(step_obj, repo, step_lean)
            self.assertEqual(exp_step[0], step_lean)
            self.assertIn(deep_leaf, exp_step)
            self.assertIn(fi_dir / "ByteArrayLE.lean", exp_step)

            # Fallback artifact target includes Pack64.lean + SuperOpSpec.lean.
            exp_fallback = {
                p.name
                for p in cpvm._expected_sources_for_artifact(
                    ir_dir / "CustomTarget.c.o", repo, step_lean
                )
            }
            self.assertTrue({"Pack64.lean", "SuperOpSpec.lean", "DeepLeaf.lean"}.issubset(exp_fallback))

            base_args = [
                "--root",
                str(repo),
                "--no-warm-fallback",
                "--objdump",
                str(fake_objdump),
            ]
            rc, out, err = self._run_captured([*base_args, "--require-built", "--require-fresh"])
            self.assertEqual(rc, 0, err)
            self.assertIn("object OK", out)

            # Editing deep transitive import `Sub/DeepLeaf.lean` marks Pack64VMStep + Pack64VM stale.
            deep_leaf.write_text("module\npublic def leaf : Nat := 2\n", encoding="utf-8")
            os.utime(deep_leaf, (t0 + 500, t0 + 500))
            rc_stale, _, err_stale = self._run_captured([*base_args, "--require-fresh"])
            self.assertEqual(rc_stale, 1)
            self.assertIn("DeepLeaf.lean", err_stale)
            self.assertIn("Pack64VMStep.c.o.export", err_stale)

            # Explicit external dir fallback resolves local override before repo `LeanQbe/T/FastInterp`.
            ext_dir = base / "ext_fi"
            ext_dir.mkdir()
            ext_step = ext_dir / "Pack64VMStep.lean"
            ext_leaf = ext_dir / "CustomExt.lean"
            ext_step.write_text(
                "module\n"
                "public import LeanQbe.T.FastInterp.CustomExt\n"
                "public import LeanQbe.T.FastInterp.ByteArrayLE\n",
                encoding="utf-8",
            )
            ext_leaf.write_text("module\n", encoding="utf-8")
            ext_deps = cpvm._expected_sources_for_artifact(
                ext_dir / "Pack64VMStep.c", repo, ext_step, explicit_src=str(ext_step)
            )
            self.assertEqual(ext_deps[0], ext_step)
            self.assertIn(ext_leaf, ext_deps)
            self.assertIn(fi_dir / "ByteArrayLE.lean", ext_deps)
            self.assertIn(deep_leaf, ext_deps)

    def test_resolve_warm_main_wt_shared_helper(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td)
            fake_home = base / "home"
            xdg_dir = base / "xdg"
            custom_wt = base / "custom_wt"
            with mock.patch.object(Path, "home", return_value=fake_home):
                with mock.patch.dict(os.environ, {"WARM_MAIN_CACHE_WT": "", "XDG_CACHE_HOME": ""}):
                    expected_home = fake_home / ".cache" / "lean-qbe" / "warm-main-wt"
                    self.assertEqual(_common.resolve_warm_main_wt(), expected_home)
                    self.assertEqual(
                        cpvm._default_warm_ir_dir(),
                        expected_home / ".lake" / "build" / "ir" / "LeanQbe" / "T" / "FastInterp",
                    )
                with mock.patch.dict(
                    os.environ, {"WARM_MAIN_CACHE_WT": "   ", "XDG_CACHE_HOME": str(xdg_dir)}
                ):
                    expected_xdg = xdg_dir / "lean-qbe" / "warm-main-wt"
                    self.assertEqual(_common.resolve_warm_main_wt(), expected_xdg)
                with mock.patch.dict(
                    os.environ,
                    {"WARM_MAIN_CACHE_WT": str(custom_wt), "XDG_CACHE_HOME": str(xdg_dir)},
                ):
                    self.assertEqual(_common.resolve_warm_main_wt(), custom_wt)
                    self.assertEqual(
                        cpvm._default_warm_ir_dir(),
                        custom_wt / ".lake" / "build" / "ir" / "LeanQbe" / "T" / "FastInterp",
                    )

    def test_compile_pack64_c_to_obj_passes_timeout_and_propagates_timeout_expired(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td)
            tc_with_clang = base / "tc_clang"
            (tc_with_clang / "include" / "lean").mkdir(parents=True)
            (tc_with_clang / "bin").mkdir(parents=True)
            (tc_with_clang / "bin" / "clang").write_text("", encoding="utf-8")

            tc_no_clang = base / "tc_no_clang"
            (tc_no_clang / "include" / "lean").mkdir(parents=True)

            c_path = base / "Pack64VMStep.c"
            out_obj = base / "Pack64VMStep.c.o"
            c_path.write_text("// dummy\n", encoding="utf-8")

            # 1. Toolchain clang branch passes bounded timeout and respects explicit override.
            with mock.patch.object(cpvm, "find_lean_toolchain_dir", return_value=tc_with_clang):
                with mock.patch.object(cpvm.subprocess, "run") as run_mock:
                    cpvm.compile_pack64_c_to_obj(c_path, out_obj, base)
                    self.assertEqual(run_mock.call_count, 1)
                    self.assertEqual(
                        run_mock.call_args.kwargs.get("timeout"),
                        cpvm.COMPILE_C_TIMEOUT_SEC,
                    )
                    cpvm.compile_pack64_c_to_obj(c_path, out_obj, base, timeout=7.5)
                    self.assertEqual(run_mock.call_args.kwargs.get("timeout"), 7.5)

                with mock.patch.object(
                    cpvm.subprocess,
                    "run",
                    side_effect=subprocess.TimeoutExpired(cmd=["clang"], timeout=1.0),
                ):
                    with self.assertRaises(subprocess.TimeoutExpired):
                        cpvm.compile_pack64_c_to_obj(c_path, out_obj, base, timeout=1.0)

            # 2. Fallback cc/gcc branch passes bounded timeout and propagates TimeoutExpired.
            with (
                mock.patch.object(cpvm, "find_lean_toolchain_dir", return_value=tc_no_clang),
                mock.patch.object(cpvm.shutil, "which", return_value="/usr/bin/gcc"),
            ):
                with mock.patch.object(cpvm.subprocess, "run") as run_mock:
                    cpvm.compile_pack64_c_to_obj(c_path, out_obj, base)
                    self.assertEqual(run_mock.call_count, 1)
                    self.assertEqual(
                        run_mock.call_args.kwargs.get("timeout"),
                        cpvm.COMPILE_C_TIMEOUT_SEC,
                    )

                with mock.patch.object(
                    cpvm.subprocess,
                    "run",
                    side_effect=subprocess.TimeoutExpired(cmd=["gcc"], timeout=1.0),
                ):
                    with self.assertRaises(subprocess.TimeoutExpired):
                        cpvm.compile_pack64_c_to_obj(c_path, out_obj, base, timeout=1.0)

    def test_all_subprocess_calls_specify_timeout(self) -> None:
        src = Path(cpvm.__file__).read_text(encoding="utf-8")
        tree = ast.parse(src)
        missing: list[int] = []
        for node in ast.walk(tree):
            if (
                isinstance(node, ast.Call)
                and isinstance(node.func, ast.Attribute)
                and isinstance(node.func.value, ast.Name)
                and node.func.value.id == "subprocess"
                and node.func.attr in ("run", "check_output", "check_call", "call")
            ):
                if not any(kw.arg == "timeout" for kw in node.keywords):
                    missing.append(node.lineno)
        self.assertEqual(missing, [], f"subprocess call(s) missing timeout=: lines {missing}")


if __name__ == "__main__":
    unittest.main()
