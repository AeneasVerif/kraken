#!/usr/bin/env python3
"""Unit tests for scripts/check_pack64_vm.py."""

from __future__ import annotations

import contextlib
import io
import os
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path
from unittest import mock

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
   d: eb f1                 jmp 0 <lp_LeanQbe_LeanQbe_T_FastInterp_runPackedLoop___redArg>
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
            (ir_dir / "Pack64VMStep.c.o").write_bytes(b"")
            step_exp.write_bytes(b"")
            vm_exp.write_bytes(b"")
            self.assertEqual(cpvm.find_built_objs(root, None), [step_exp, vm_exp])
            self.assertEqual(cpvm.find_built_obj(root, None), step_exp)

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


if __name__ == "__main__":
    unittest.main()
