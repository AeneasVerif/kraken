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
   d: ff e0                 jmp *%rax''')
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
            step_lean.write_text(_make_lean_src(42, sec_start=45), encoding="utf-8")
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
            step_lean.write_text(_make_lean_src(42, sec_start=45), encoding="utf-8")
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
            step_lean.write_text(_make_lean_src(42, sec_start=45), encoding="utf-8")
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
