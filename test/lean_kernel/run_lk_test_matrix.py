#!/usr/bin/env python3
"""Stage T0 (hostile gate) + Stage T1 (CoreVM replay) + Stage T2 (Mode-V Zero-SFI Native JIT)
verification matrix for the swapped Lean 4.38.0 kernel (`test/lean_kernel/build_swapped_toolchain.sh`).

Runs strictly bounded (`LEAN_NUM_THREADS <= 4`), with dynamic toolchain & compiler
resolution (`0` hardcoded personal paths) inside isolated temporary directories.
"""

from __future__ import annotations

import argparse
import json
import os
import pathlib
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from typing import Any


REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]
BUILD_SWAP_SH = REPO_ROOT / "test" / "lean_kernel" / "build_swapped_toolchain.sh"
STATS_RE = re.compile(
    r"LK_SWAP_STATS\s+add_decl=(\d+)\s+check=(\d+)\s+whnf=(\d+)\s+defeq=(\d+)\s+"
    r"whnf_core=(\d+)\s+hook_hits=(\d+)\s+hook_rejects=(\d+)\s+shadow_matches=(\d+)"
    r"(?:\s+err_env_unpinned=(\d+)\s+buf_grows=(\d+))?"
    r"(?:\s+wp_jit_hits=(\d+)\s+wp_jit_rejects=(\d+)\s+wp_shadow_matches=(\d+)\s+"
    r"wp_jit_cache_hits=(\d+)\s+corevm_us=(\d+)\s+wp_jit_us=(\d+))?"
    r"(?:\s+fk_add_decl=(\d+)\s+fk_shadow_matches=(\d+)\s+fk_cinfo_checked=(\d+)\s+"
    r"fk_live_leaks=(\d+)\s+fk_up_tc_calls=(\d+)"
    r"(?:\s+fk_reject_matches=(\d+)\s+fk_ex_tag_matches=(\d+)\s+"
    r"fk_ex_tag_mismatches=(\d+)\s+fk_last_ex_tag=(\d+))?)?"
)


def resolve_sysroot() -> pathlib.Path:
    env_sr = os.environ.get("LEAN_SYSROOT", "").strip()
    if env_sr:
        return pathlib.Path(env_sr).resolve()
    out = subprocess.check_output(
        ["lean", "--print-prefix"], cwd=REPO_ROOT, text=True
    ).strip()
    return pathlib.Path(out).resolve()


def resolve_cc() -> str:
    for cand in [os.environ.get("CC", "").strip(), "cc", "gcc", "clang"]:
        if cand:
            path = shutil.which(cand)
            if path:
                return path
    raise RuntimeError("No C compiler found on PATH")


def parse_stats(stderr: str) -> dict[str, int]:
    matches = list(STATS_RE.finditer(stderr))
    if not matches:
        return {}
    m = matches[-1]
    return {
        "add_decl": int(m.group(1)),
        "check": int(m.group(2)),
        "whnf": int(m.group(3)),
        "defeq": int(m.group(4)),
        "whnf_core": int(m.group(5)),
        "hook_hits": int(m.group(6)),
        "hook_rejects": int(m.group(7)),
        "shadow_matches": int(m.group(8)),
        "err_env_unpinned": int(m.group(9)) if m.group(9) is not None else 0,
        "buf_grows": int(m.group(10)) if m.group(10) is not None else 0,
        "wp_jit_hits": int(m.group(11)) if m.group(11) is not None else 0,
        "wp_jit_rejects": int(m.group(12)) if m.group(12) is not None else 0,
        "wp_shadow_matches": int(m.group(13)) if m.group(13) is not None else 0,
        "wp_jit_cache_hits": int(m.group(14)) if m.group(14) is not None else 0,
        "corevm_us": int(m.group(15)) if m.group(15) is not None else 0,
        "wp_jit_us": int(m.group(16)) if m.group(16) is not None else 0,
        "fk_add_decl": int(m.group(17)) if m.group(17) is not None else 0,
        "fk_shadow_matches": int(m.group(18)) if m.group(18) is not None else 0,
        "fk_cinfo_checked": int(m.group(19)) if m.group(19) is not None else 0,
        "fk_live_leaks": int(m.group(20)) if m.group(20) is not None else 0,
        "fk_up_tc_calls": int(m.group(21)) if m.group(21) is not None else 0,
        "fk_reject_matches": int(m.group(22)) if m.group(22) is not None else 0,
        "fk_ex_tag_matches": int(m.group(23)) if m.group(23) is not None else 0,
        "fk_ex_tag_mismatches": int(m.group(24)) if m.group(24) is not None else 0,
        "fk_last_ex_tag": int(m.group(25)) if m.group(25) is not None else 255,
    }


def run_cmd(
    cmd: list[str],
    cwd: pathlib.Path,
    env: dict[str, str] | None = None,
    timeout: int = 300,
) -> tuple[int, str, str, float]:
    t0 = time.monotonic()
    proc = subprocess.run(
        cmd,
        cwd=str(cwd),
        env=env,
        capture_output=True,
        text=True,
        timeout=timeout,
    )
    dt = time.monotonic() - t0
    return proc.returncode, proc.stdout, proc.stderr, dt


def compile_lean_mod(
    tc_bin: pathlib.Path,
    work: pathlib.Path,
    mod_name: str,
    source: str,
    lean_path: str,
) -> tuple[int, str, str]:
    lean_file = work / f"{mod_name}.lean"
    olean_file = work / f"{mod_name}.olean"
    lean_file.write_text(source, encoding="utf-8")
    env = os.environ.copy()
    env["LEAN_PATH"] = lean_path
    env["LEAN_NUM_THREADS"] = "4"
    env["LEAN_SYSROOT"] = str(tc_bin.parent)
    env["PATH"] = f"{tc_bin}:{env.get('PATH', '')}"
    rc, out, err, _ = run_cmd(
        [
            str(tc_bin / "lean"),
            f"--root={work}",
            "-o",
            str(olean_file),
            str(lean_file),
        ],
        cwd=work,
        env=env,
        timeout=180,
    )
    return rc, out, err


def run_leanchecker(
    lc_bin: pathlib.Path,
    mod_name: str,
    lean_path: str,
    fresh: bool = False,
    swap_report: bool = True,
    timeout: int = 300,
) -> tuple[int, str, str, float, dict[str, int]]:
    env = os.environ.copy()
    env["LEAN_PATH"] = lean_path
    env["LEAN_NUM_THREADS"] = "4"
    if swap_report:
        env["LK_SWAP_REPORT"] = "1"
    cmd = [str(lc_bin)]
    if fresh:
        cmd.append("--fresh")
    cmd.append(mod_name)
    rc, out, err, dt = run_cmd(cmd, cwd=REPO_ROOT, env=env, timeout=timeout)
    stats = parse_stats(err)
    return rc, out, err, dt, stats


def make_forged_bad_olean(
    sysroot: pathlib.Path,
    work: pathlib.Path,
    mod_name: str,
    lean_path: str,
    mode: str,
) -> None:
    """Write a malformed/ill-typed .olean via readModuleData + saveModuleData."""
    stub_src = work / f"{mod_name}.lean"
    builder = work / f"Build_{mod_name}.lean"
    olean_target = work / f"{mod_name}.olean"
    if mode == "bad_rfl":
        stub_body = "def okRflStub : Nat := 1\n"
        decl_code = f"""
  let natC := Expr.const `Nat []
  let eqNat := Expr.app (Expr.const ``Eq [Level.succ Level.zero]) natC
  let e1 := Expr.lit (.natVal 1)
  let e2 := Expr.lit (.natVal 2)
  let ty := Expr.app (Expr.app eqNat e1) e2
  let pf := Expr.app (Expr.app (Expr.const ``Eq.refl [Level.succ Level.zero]) natC) e1
  let thm : ConstantInfo := .thmInfo {{
    name := `bad_forged_rfl, levelParams := [], type := ty, value := pf, all := [`bad_forged_rfl]
  }}
"""
        imp_stmt = "import Lean"
    elif mode == "bad_lqb0_fuel0":
        stub_body = "import LeanQbe.T.Examples.LeanKernel.Accel.InterpSpec\ndef okFuel0Stub : Nat := 1\n"
        decl_code = f"""
  let lhs := Expr.app
    (Expr.app
      (Expr.app
        (Expr.app
          (Expr.const ``LeanQbe.T.Examples.LeanKernel.Accel.runSafeLqb0 [])
          (Expr.lit (.natVal (encodeMod0 {{
            outLen := 4, maxDepth := 1,
            fns := [{{ numArgs := 6, numRegs := 8, code := [
              {{ op := opConstLo, dst := 7, src1 := 0, src2 := 0, imm := 99 }},
              {{ op := opRet, dst := 0, src1 := 7, src2 := 0, imm := 0 }}
            ] }}]
          }}))))
        (Expr.lit (.natVal (encodeBytesNat [1, 2, 3, 4]))))
      (Expr.lit (.natVal 16)))
    (Expr.lit (.natVal 0))
  let resTy := Expr.app (Expr.const ``Res [])
    (Expr.app (Expr.app (Expr.const ``Prod [Level.zero, Level.zero]) (Expr.const `Nat [])) (Expr.const `Nat []))
  let pm := Expr.app (Expr.app (Expr.app (Expr.app
    (Expr.const ``Prod.mk [Level.zero, Level.zero]) (Expr.const `Nat [])) (Expr.const `Nat []))
    (Expr.lit (.natVal 99))) (Expr.lit (.natVal (encodeBytesNat [0, 0, 0, 0])))
  let rhs := Expr.app (Expr.app (Expr.const ``Res.ok [])
    (Expr.app (Expr.app (Expr.const ``Prod [Level.zero, Level.zero]) (Expr.const `Nat [])) (Expr.const `Nat []))) pm
  let ty := Expr.app (Expr.app (Expr.app (Expr.const ``Eq [Level.succ Level.zero]) resTy) lhs) rhs
  let pf := Expr.app (Expr.app (Expr.const ``Eq.refl [Level.succ Level.zero]) resTy) lhs
  let thm : ConstantInfo := .thmInfo {{
    name := `bad_forged_fuel0, levelParams := [], type := ty, value := pf, all := [`bad_forged_fuel0]
  }}
"""
        imp_stmt = (
            "import Lean\n"
            "import LeanQbe.T.Examples.LeanKernel.Accel.InterpSpec\n"
            "open LeanQbe.T.Examples.LeanKernel.Accel"
        )
    elif mode == "bad_wrong_hook_rhs":
        stub_body = "import LeanQbe.T.Examples.LeanKernel.Accel.InterpSpec\ndef okWrongRhsStub : Nat := 1\n"
        decl_code = f"""
  let lhs := Expr.app
    (Expr.app
      (Expr.app
        (Expr.app
          (Expr.const ``LeanQbe.T.Examples.LeanKernel.Accel.runSafeLqb0 [])
          (Expr.lit (.natVal (encodeMod0 {{
            outLen := 4, maxDepth := 1,
            fns := [{{ numArgs := 6, numRegs := 8, code := [
              {{ op := opConstLo, dst := 6, src1 := 0, src2 := 0, imm := 0x41 }},
              {{ op := opStore8, dst := 0, src1 := 2, src2 := 6, imm := 0 }},
              {{ op := opConstLo, dst := 7, src1 := 0, src2 := 0, imm := 99 }},
              {{ op := opRet, dst := 0, src1 := 7, src2 := 0, imm := 0 }}
            ] }}]
          }}))))
        (Expr.lit (.natVal (encodeBytesNat [1, 2, 3, 4]))))
      (Expr.lit (.natVal 16)))
    (Expr.lit (.natVal 64))
  let resTy := Expr.app (Expr.const ``Res [])
    (Expr.app (Expr.app (Expr.const ``Prod [Level.zero, Level.zero]) (Expr.const `Nat [])) (Expr.const `Nat []))
  let pm := Expr.app (Expr.app (Expr.app (Expr.app
    (Expr.const ``Prod.mk [Level.zero, Level.zero]) (Expr.const `Nat [])) (Expr.const `Nat []))
    (Expr.lit (.natVal 98))) (Expr.lit (.natVal (encodeBytesNat [0x41, 0, 0, 0])))
  let rhs := Expr.app (Expr.app (Expr.const ``Res.ok [])
    (Expr.app (Expr.app (Expr.const ``Prod [Level.zero, Level.zero]) (Expr.const `Nat [])) (Expr.const `Nat []))) pm
  let ty := Expr.app (Expr.app (Expr.app (Expr.const ``Eq [Level.succ Level.zero]) resTy) lhs) rhs
  let pf := Expr.app (Expr.app (Expr.const ``Eq.refl [Level.succ Level.zero]) resTy) lhs
  let thm : ConstantInfo := .thmInfo {{
    name := `bad_forged_wrong_hook_rhs, levelParams := [], type := ty, value := pf, all := [`bad_forged_wrong_hook_rhs]
  }}
"""
        imp_stmt = (
            "import Lean\n"
            "import LeanQbe.T.Examples.LeanKernel.Accel.InterpSpec\n"
            "open LeanQbe.T.Examples.LeanKernel.Accel"
        )
    elif mode == "bad_legacy_magic":
        stub_body = "import LeanQbe.T.Examples.LeanKernel.Accel.InterpSpec\ndef okLegacyStub : Nat := 1\n"
        decl_code = f"""
  let legWs : List Nat := [0x3042514C, 0x00000001, 0x00000000, 0x00000001, 0x00000006, 0x00000008]
  let legProg := encodeBytesNat (legWs.flatMap fun w => (List.range 8).map fun i => (w / (2 ^ (8 * i))) % 256)
  let lhs := Expr.app
    (Expr.app
      (Expr.app
        (Expr.app
          (Expr.const ``LeanQbe.T.Examples.LeanKernel.Accel.runSafeLqb0 [])
          (Expr.lit (.natVal legProg)))
        (Expr.lit (.natVal (encodeBytesNat [1]))))
      (Expr.lit (.natVal 16)))
    (Expr.lit (.natVal 64))
  let resTy := Expr.app (Expr.const ``Res [])
    (Expr.app (Expr.app (Expr.const ``Prod [Level.zero, Level.zero]) (Expr.const `Nat [])) (Expr.const `Nat []))
  let pm := Expr.app (Expr.app (Expr.app (Expr.app
    (Expr.const ``Prod.mk [Level.zero, Level.zero]) (Expr.const `Nat [])) (Expr.const `Nat []))
    (Expr.lit (.natVal 0))) (Expr.lit (.natVal 1))
  let rhs := Expr.app (Expr.app (Expr.const ``Res.ok [])
    (Expr.app (Expr.app (Expr.const ``Prod [Level.zero, Level.zero]) (Expr.const `Nat [])) (Expr.const `Nat []))) pm
  let ty := Expr.app (Expr.app (Expr.app (Expr.const ``Eq [Level.succ Level.zero]) resTy) lhs) rhs
  let pf := Expr.app (Expr.app (Expr.const ``Eq.refl [Level.succ Level.zero]) resTy) lhs
  let thm : ConstantInfo := .thmInfo {{
    name := `bad_forged_legacy_magic, levelParams := [], type := ty, value := pf, all := [`bad_forged_legacy_magic]
  }}
"""
        imp_stmt = (
            "import Lean\n"
            "import LeanQbe.T.Examples.LeanKernel.Accel.InterpSpec\n"
            "open LeanQbe.T.Examples.LeanKernel.Accel"
        )
    elif mode == "tampered_valid_prog":
        stub_body = (
            "import LeanQbe.T.Examples.LeanKernel.Accel.Lqb0\n"
            "namespace LeanQbe.T.Examples.LeanKernel.Accel\n"
            "def runSafeLqb0 (_p _i _s _f : Nat) : Res (Nat × Nat) := .ok (777, 1)\n"
            "end LeanQbe.T.Examples.LeanKernel.Accel\n"
        )
        decl_code = f"""
  let lhs := Expr.app
    (Expr.app
      (Expr.app
        (Expr.app
          (Expr.const `LeanQbe.T.Examples.LeanKernel.Accel.runSafeLqb0 [])
          (Expr.lit (.natVal (encodeMod0 {{
            outLen := 4, maxDepth := 1,
            fns := [{{ numArgs := 6, numRegs := 8, code := [
              {{ op := opConstLo, dst := 6, src1 := 0, src2 := 0, imm := 0x41 }},
              {{ op := opStore8, dst := 0, src1 := 2, src2 := 6, imm := 0 }},
              {{ op := opConstLo, dst := 7, src1 := 0, src2 := 0, imm := 99 }},
              {{ op := opRet, dst := 0, src1 := 7, src2 := 0, imm := 0 }}
            ] }}]
          }}))))
        (Expr.lit (.natVal (encodeBytesNat [1, 2, 3, 4]))))
      (Expr.lit (.natVal 16)))
    (Expr.lit (.natVal 64))
  let resTy := Expr.app (Expr.const ``Res [])
    (Expr.app (Expr.app (Expr.const ``Prod [Level.zero, Level.zero]) (Expr.const `Nat [])) (Expr.const `Nat []))
  let pm := Expr.app (Expr.app (Expr.app (Expr.app
    (Expr.const ``Prod.mk [Level.zero, Level.zero]) (Expr.const `Nat [])) (Expr.const `Nat []))
    (Expr.lit (.natVal 99))) (Expr.lit (.natVal (encodeBytesNat [0x41, 0, 0, 0])))
  let rhs := Expr.app (Expr.app (Expr.const ``Res.ok [])
    (Expr.app (Expr.app (Expr.const ``Prod [Level.zero, Level.zero]) (Expr.const `Nat [])) (Expr.const `Nat []))) pm
  let ty := Expr.app (Expr.app (Expr.app (Expr.const ``Eq [Level.succ Level.zero]) resTy) lhs) rhs
  let pf := Expr.app (Expr.app (Expr.const ``Eq.refl [Level.succ Level.zero]) resTy) lhs
  let thm : ConstantInfo := .thmInfo {{
    name := `bad_forged_tampered_valid_prog, levelParams := [], type := ty, value := pf, all := [`bad_forged_tampered_valid_prog]
  }}
"""
        imp_stmt = (
            "import Lean\n"
            "import LeanQbe.T.Examples.LeanKernel.Accel.Lqb0\n"
            "open LeanQbe.T.Examples.LeanKernel.Accel"
        )
    else:
        raise ValueError(mode)

    env = os.environ.copy()
    env["LEAN_PATH"] = lean_path
    env["LEAN_NUM_THREADS"] = "4"
    env["LEAN_SYSROOT"] = str(sysroot)
    env["PATH"] = f"{sysroot / 'bin'}:{env.get('PATH', '')}"

    stub_src.write_text(stub_body, encoding="utf-8")
    rc_s, out_s, err_s, _ = run_cmd(
        [str(sysroot / "bin" / "lean"), "-R", str(work), "-o", str(olean_target), str(stub_src)],
        cwd=work, env=env, timeout=180,
    )
    if rc_s != 0:
        raise RuntimeError(f"make_forged_bad_olean stub({mode}) failed:\n{out_s}\n{err_s}")

    builder.write_text(
        f"""{imp_stmt}
open Lean
#eval show IO Unit from do
  initSearchPath (← findSysroot) (System.SearchPath.parse "{lean_path}")
  let (md, _reg) ← readModuleData "{olean_target}"
{decl_code}
  let md' : ModuleData := {{ md with
    constNames := md.constNames.push thm.name
    constants := md.constants.push thm
  }}
  saveModuleData "{olean_target}" `{mod_name} md'
""",
        encoding="utf-8",
    )
    rc, out, err, _ = run_cmd(
        [str(sysroot / "bin" / "lean"), str(builder)], cwd=work, env=env, timeout=180
    )
    if rc != 0:
        raise RuntimeError(f"make_forged_bad_olean({mode}) failed:\n{out}\n{err}")


def run_stage_t0(
    sysroot: pathlib.Path,
    swap_tc: pathlib.Path,
    shadow_tc: pathlib.Path,
    tmp: pathlib.Path,
    base_lean_path: str,
) -> list[dict[str, Any]]:
    results: list[dict[str, Any]] = []
    t0_dir = tmp / "stage_t0"
    t0_dir.mkdir(parents=True, exist_ok=True)
    work_lp = f"{t0_dir}:{base_lean_path}"

    # T0-1: sorry rejected by #assert_std3
    proc = subprocess.run(
        [str(sysroot / "bin" / "lean"), "--stdin"],
        cwd=REPO_ROOT,
        env={**os.environ, "LEAN_PATH": base_lean_path, "LEAN_NUM_THREADS": "4"},
        input=(
            "import LeanQbe.T.Native.Std3Guard\n"
            "theorem host_sorry : False := sorry\n"
            "#assert_std3 host_sorry\n"
        ),
        capture_output=True,
        text=True,
        timeout=60,
    )
    assert proc.returncode != 0 and "sorryAx" in proc.stdout + proc.stderr, proc.stdout + proc.stderr
    results.append({"name": "T0-1_sorry_std3_reject", "pass": True, "detail": "sorryAx rejected"})

    # T0-2: open FVar `(h : False)` rejected by #assert_std3
    proc = subprocess.run(
        [str(sysroot / "bin" / "lean"), "--stdin"],
        cwd=REPO_ROOT,
        env={**os.environ, "LEAN_PATH": base_lean_path, "LEAN_NUM_THREADS": "4"},
        input=(
            "import LeanQbe.T.Native.Std3Guard\n"
            "section S\nvariable (h : False)\n"
            "theorem host_fvar : False := h\n"
            "end S\n"
            "#assert_std3 host_fvar\n"
        ),
        capture_output=True,
        text=True,
        timeout=60,
    )
    assert proc.returncode != 0, "Expected open FVar / section variable False theorem to be rejected"
    results.append({"name": "T0-2_fvar_false_reject", "pass": True, "detail": "open FVar False rejected"})

    # T0-3: Raw forged ill-typed .olean (1 = 2 := rfl) rejected by swapped & paranoid leanchecker
    make_forged_bad_olean(sysroot, t0_dir, "HostileBadRfl", work_lp, "bad_rfl")
    rc_sw, _, err_sw, dt_sw, _ = run_leanchecker(
        swap_tc / "bin" / "leanchecker", "HostileBadRfl", work_lp
    )
    rc_sh, _, _, dt_sh, _ = run_leanchecker(
        shadow_tc / "bin" / "leanchecker", "HostileBadRfl", work_lp
    )
    exp_bad = t0_dir / "HostileBadRfl.export"
    export_bad_lean = f"""import Lean
import LeanExport.Basic
open Lean
#eval show IO Unit from do
  initSearchPath (← findSysroot)
  let (md, _) ← readModuleData "{t0_dir / 'HostileBadRfl.olean'}"
  let mut env ← importModules md.imports {{}}
  for c in md.constants do
    if c.name == `bad_forged_rfl then
      if let .thmInfo tv := c then
        if let .ok ke := env.toKernelEnv.addDeclWithoutChecking (.thmDecl tv) then
          env := .ofKernelEnv ke
  LeanExport.dumpEnv env (some [`bad_forged_rfl])
"""
    p_ex = subprocess.run(
        [str(sysroot / "bin" / "lean"), "--stdin"],
        input=export_bad_lean,
        env={**os.environ, "LEAN_PATH": work_lp, "LEAN_NUM_THREADS": "2"},
        capture_output=True, text=True, timeout=60,
    )
    assert p_ex.returncode == 0, f"export HostileBadRfl failed: {p_ex.stderr}"
    exp_bad.write_text(p_ex.stdout, encoding="utf-8")
    rc_pa, _, _, _ = run_cmd(
        [str(sysroot / "bin" / "leanchecker-paranoid"), "--from-export", str(exp_bad)],
        cwd=t0_dir, timeout=120,
    )
    assert rc_sw != 0 and rc_sh != 0 and rc_pa != 0, (
        f"Forged bad_rfl not rejected! sw={rc_sw} sh={rc_sh} pa={rc_pa}\n{err_sw}"
    )
    results.append({
        "name": "T0-3_forged_bad_rfl_olean",
        "pass": True,
        "detail": f"swap rc={rc_sw}, shadow rc={rc_sh}, paranoid rc={rc_pa}",
    })

    # T0-4: Forged outOfFuel (fuel = 0) rejected by swapped leanchecker + hook_hits == 0
    make_forged_bad_olean(sysroot, t0_dir, "HostileFuel0", work_lp, "bad_lqb0_fuel0")
    rc_f0, _, err_f0, _, st_f0 = run_leanchecker(
        swap_tc / "bin" / "leanchecker", "HostileFuel0", work_lp
    )
    assert rc_f0 != 0 and st_f0.get("hook_hits", 0) == 0, (
        f"HostileFuel0 invalid! rc={rc_f0}, stats={st_f0}\n{err_f0}"
    )
    results.append({
        "name": "T0-4_forged_fuel0_out_of_fuel",
        "pass": True,
        "detail": f"swap rc={rc_f0}, hook_hits={st_f0.get('hook_hits')}, rejects={st_f0.get('hook_rejects')}",
    })

    # T0-5: Unconfounded EnvPinned gate (`runSafeLqb0` shadowed with `.ok (777, 1)` while forged
    # .olean claims the untampered VM result `.ok (99, smokeOut)` on a VALID smokeProg!).
    # If EnvPinned returned 1u unconditionally, the hook would wrongly accept this theorem!
    make_forged_bad_olean(sysroot, t0_dir, "HostileTamperRSL", work_lp, "tampered_valid_prog")
    rc_t, _, err_t, _, st_t = run_leanchecker(
        swap_tc / "bin" / "leanchecker", "HostileTamperRSL", work_lp
    )
    assert (
        rc_t != 0
        and st_t.get("hook_hits", 0) == 0
        and st_t.get("hook_rejects", 0) >= 1
        and st_t.get("err_env_unpinned", 0) >= 1
    ), f"EnvPinned did NOT catch tampered runSafeLqb0! rc={rc_t}, stats={st_t}\n{err_t}"
    results.append({
        "name": "T0-5_tampered_runSafeLqb0_env_pinned",
        "pass": True,
        "detail": (
            f"rc={rc_t} (rejected), hook_hits={st_t['hook_hits']}, "
            f"err_env_unpinned={st_t['err_env_unpinned']} (unconfounded valid smokeProg)"
        ),
    })

    # T0-6: Legacy LQB0 magic (`0x3042514C`) rejected by both elaborator AND forged .olean on swap_tc
    leg_src = """import LeanQbe.T.Examples.LeanKernel.Accel.InterpSpec
open LeanQbe.T.Examples.LeanKernel.Accel
private def legProg : Nat :=
  let ws : List Nat := [0x3042514C, 0x00000001, 0x00000000, 0x00000001, 0x00000006, 0x00000008]
  encodeBytesNat (ws.flatMap fun w => List.range 8 |>.map fun i => (w / (2 ^ (8 * i))) % 256)
theorem bad_legacy_magic :
    runSafeLqb0 legProg (encodeBytesNat [1]) 16 (2 ^ 6) = .ok (0, 1) := rfl
"""
    rc_l, _, _ = compile_lean_mod(sysroot / "bin", t0_dir, "HostileLegacyMagicElab", leg_src, work_lp)
    assert rc_l != 0, "Legacy LQB0 magic unexpectedly typechecked"
    make_forged_bad_olean(sysroot, t0_dir, "HostileLegacyMagicOlean", work_lp, "bad_legacy_magic")
    rc_ls, _, err_ls, _, st_ls = run_leanchecker(
        swap_tc / "bin" / "leanchecker", "HostileLegacyMagicOlean", work_lp
    )
    assert rc_ls != 0 and st_ls.get("hook_hits", 0) == 0 and st_ls.get("hook_rejects", 0) >= 1, (
        f"Forged legacy magic not rejected on swap_tc! rc={rc_ls}, stats={st_ls}\n{err_ls}"
    )
    results.append({
        "name": "T0-6_legacy_lqb0_magic_reject",
        "pass": True,
        "detail": f"elab rc={rc_l}, swap_tc forged rc={rc_ls}, hits={st_ls['hook_hits']}, rejects={st_ls['hook_rejects']}",
    })

    # T0-9 (W5-P0-8b): Forged wrong RHS on valid smokeProg -> hook MUST fire (hook_hits >= 1) AND
    # leanchecker MUST reject (99 != 98) under both swap and shadow toolchains!
    make_forged_bad_olean(sysroot, t0_dir, "HostileWrongHookRhs", work_lp, "bad_wrong_hook_rhs")
    rc_wsw, _, err_wsw, _, st_wsw = run_leanchecker(
        swap_tc / "bin" / "leanchecker", "HostileWrongHookRhs", work_lp
    )
    rc_wsh, _, err_wsh, _, st_wsh = run_leanchecker(
        shadow_tc / "bin" / "leanchecker", "HostileWrongHookRhs", work_lp
    )
    assert rc_wsw != 0 and st_wsw.get("hook_hits", 0) >= 1, (
        f"Forged wrong RHS swap check failed! rc={rc_wsw}, stats={st_wsw}\n{err_wsw}"
    )
    assert rc_wsh != 0 and st_wsh.get("shadow_matches", 0) >= 1, (
        f"Forged wrong RHS shadow check failed! rc={rc_wsh}, stats={st_wsh}\n{err_wsh}"
    )
    results.append({
        "name": "T0-9_forged_wrong_hook_rhs",
        "pass": True,
        "detail": (
            f"swap rc={rc_wsw} hits={st_wsw['hook_hits']}; "
            f"shadow rc={rc_wsh} matches={st_wsh['shadow_matches']}"
        ),
    })

    # T0-7: Direct C host hostile check linking compiled lk_hook.o:
    # malformed LkMpz (mp_size=-1, alloc<size, mp_d=NULL, high zero limb) & def_bad_hints (3ULL)
    cc_bin = resolve_cc()
    swap_work = swap_tc / ".work"
    c_hostile = t0_dir / "hostile_c.c"
    exe_hostile = t0_dir / "hostile_c"
    c_hostile.write_text(
        """#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <lean/lean.h>
typedef uint8_t u8; typedef uint16_t u16; typedef uint32_t u32;
typedef uint64_t u64; typedef int32_t i32; typedef int64_t i64;
#include "c0_growable_alloc.h"
#include "lk_accel_hook.h"
extern u32 lk_ro_mpz_valid(u64 o);
extern void lean_initialize_runtime_module(void);
extern void lk_build_trusted_cfg(LkHookConfig *cfg);

int main(void) {
  lean_initialize_runtime_module();
  u64 limbs[2] = { 123ULL, 0ULL };
  LkHookMpz mp;
  memset(&mp, 0, sizeof(mp));
  mp.m_header.m_tag = LK_H_TAG_MPZ;
  mp.mp_alloc = 2; mp.mp_size = -1; mp.mp_d = limbs;
  if (lk_ro_mpz_valid((u64)(uintptr_t)&mp) != 0u) return 10;
  mp.mp_alloc = 1; mp.mp_size = 2; mp.mp_d = limbs;
  if (lk_ro_mpz_valid((u64)(uintptr_t)&mp) != 0u) return 11;
  mp.mp_alloc = 2; mp.mp_size = 1; mp.mp_d = NULL;
  if (lk_ro_mpz_valid((u64)(uintptr_t)&mp) != 0u) return 12;
  mp.mp_alloc = 2; mp.mp_size = 2; mp.mp_d = limbs; /* high limb 0 */
  if (lk_ro_mpz_valid((u64)(uintptr_t)&mp) != 0u) return 13;

  /* def_bad_hints: construct defn ConstantInfo with hints = lean_box(1) [3ULL] vs expected */
  LkHookConfig cfg;
  lk_build_trusted_cfg(&cfg);
  lean_object* def_ci = NULL;
  for (u64 i = 0; i < cfg.num_pins; ++i) {
    if (cfg.pins[i].pin_kind == LK_PIN_KIND_DEFN) {
      def_ci = (lean_object*)(uintptr_t)cfg.pins[i].expected_cinfo;
      break;
    }
  }
  if (!def_ci) return 15;
  lean_object* def_v = lean_ctor_get(def_ci, 0);
  lean_object* bad_v = lean_alloc_ctor(0, 4, 1);
  lean_ctor_set(bad_v, 0, lean_ctor_get(def_v, 0));
  lean_ctor_set(bad_v, 1, lean_ctor_get(def_v, 1));
  lean_ctor_set(bad_v, 2, (lean_object*)(uintptr_t)3ULL); /* def_bad_hints */
  lean_ctor_set(bad_v, 3, lean_ctor_get(def_v, 3));
  lean_ctor_set_uint8(bad_v, 4 * sizeof(void*), 1);
  lean_object* bad_ci = lean_alloc_ctor(LK_CINFO_DEFN, 1, 0);
  lean_ctor_set(bad_ci, 0, bad_v);
  extern u32 lk_ro_check_pin_entry(u64 got_ci, u64 exp_ci, u32 kind, u64 wl);
  u64 pairs[128];
  LkHookWorklist wl = { pairs, 64, 10000 };
  if (lk_ro_check_pin_entry((u64)(uintptr_t)bad_ci, (u64)(uintptr_t)def_ci, LK_PIN_KIND_DEFN, (u64)(uintptr_t)&wl) != 0u) {
    return 14;
  }
  printf("HOSTILE_C_OK\\n");
  return 0;
}
""",
        encoding="utf-8",
    )
    rc_hc, out_hc, err_hc, _ = run_cmd(
        [
            cc_bin,
            "-std=c11",
            "-O2",
            "-fno-strict-aliasing",
            "-I",
            str(swap_work),
            "-I",
            str(REPO_ROOT / "LeanQbe" / "T" / "Runtime"),
            "-I",
            str(sysroot / "include"),
            str(c_hostile),
            str(swap_work / "lk_wp_hook.o"),
            str(swap_work / "lk_trusted_pins.o"),
            "-L",
            str(sysroot / "lib" / "lean"),
            f"-Wl,-rpath,{sysroot / 'lib' / 'lean'}",
            "-lleanshared",
            "-o",
            str(exe_hostile),
        ],
        cwd=t0_dir,
    )
    assert rc_hc == 0, f"compile hostile_c failed:\n{out_hc}\n{err_hc}"
    rc_hr, out_hr, err_hr, _ = run_cmd([str(exe_hostile)], cwd=t0_dir)
    assert rc_hr == 0 and "HOSTILE_C_OK" in out_hr, f"hostile_c failed rc={rc_hr}: {out_hr}\n{err_hr}"
    results.append({
        "name": "T0-7_hostile_c_mpz_and_bad_hints",
        "pass": True,
        "detail": "4 malformed LkMpz + def_bad_hints(3ULL) rejected",
    })

    # T0-8: issue-15706 & corner cases: Nat.zero scrLen, big Nat > 2^63, non-tautological open
    # non-ground term (p vs p + 0), and multi-limb 32-byte outLen GMP import parity (swap + shadow)
    corner_src = """import LeanQbe.T.Examples.LeanKernel.Accel.InterpSpec
open LeanQbe.T.Examples.LeanKernel.Accel

private def cornerRetMod0 : FlatMod0 :=
  { outLen := 0, maxDepth := 1, fns := [{
      numArgs := 6, numRegs := 8, code := [
        { op := opConstLo, dst := 7, src1 := 0, src2 := 0, imm := 42 },
        { op := opRet, dst := 0, src1 := 7, src2 := 0, imm := 0 }
      ]
    }] }

private def multiLimbMod0 : FlatMod0 :=
  { outLen := 32, maxDepth := 1, fns := [{
      numArgs := 6, numRegs := 14, code := [
        { op := opConstLo, dst := 6, src1 := 0, src2 := 0, imm := 0xA1 },
        { op := opStore8, dst := 0, src1 := 2, src2 := 6, imm := 0 },
        { op := opConstLo, dst := 7, src1 := 0, src2 := 0, imm := 15 },
        { op := opAdd, dst := 8, src1 := 2, src2 := 7, imm := 0 },
        { op := opConstLo, dst := 9, src1 := 0, src2 := 0, imm := 0xB2 },
        { op := opStore8, dst := 0, src1 := 8, src2 := 9, imm := 0 },
        { op := opConstLo, dst := 10, src1 := 0, src2 := 0, imm := 31 },
        { op := opAdd, dst := 11, src1 := 2, src2 := 10, imm := 0 },
        { op := opConstLo, dst := 12, src1 := 0, src2 := 0, imm := 0xC3 },
        { op := opStore8, dst := 0, src1 := 11, src2 := 12, imm := 0 },
        { op := opConstLo, dst := 13, src1 := 0, src2 := 0, imm := 123 },
        { op := opRet, dst := 0, src1 := 13, src2 := 0, imm := 0 }
      ]
    }] }

private def bigIn10 : Nat := encodeBytesNat [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
private def multiLimbExpOut : Nat :=
  encodeBytesNat ([0xA1] ++ List.replicate 14 0 ++ [0xB2] ++ List.replicate 15 0 ++ [0xC3])

theorem corner_nat_zero_scr :
    runSafeLqb0 (encodeMod0 cornerRetMod0) bigIn10 Nat.zero (2 ^ 5) =
      .ok (42, encodeBytesNat []) := rfl

theorem corner_multi_limb_32b :
    runSafeLqb0 (encodeMod0 multiLimbMod0) bigIn10 8 (2 ^ 7) =
      .ok (123, multiLimbExpOut) := rfl

theorem corner_open_non_ground_unreduced (p : Nat) :
    runSafeLqb0 p bigIn10 0 0 = runSafeLqb0 (p + 0) bigIn10 0 0 := rfl
"""
    rc_cc, out_cc, err_cc = compile_lean_mod(
        sysroot / "bin", t0_dir, "CornerCases", corner_src, work_lp
    )
    assert rc_cc == 0, f"CornerCases compile failed:\n{out_cc}\n{err_cc}"
    rc_csw, _, err_csw, dt_csw, st_csw = run_leanchecker(
        swap_tc / "bin" / "leanchecker", "CornerCases", work_lp
    )
    rc_csh, _, err_csh, dt_csh, st_csh = run_leanchecker(
        shadow_tc / "bin" / "leanchecker", "CornerCases", work_lp
    )
    assert rc_csw == 0 and st_csw.get("hook_hits", 0) >= 2 and st_csw.get("hook_rejects", 0) == 0, (
        f"CornerCases swap failed: rc={rc_csw}, stats={st_csw}\n{err_csw}"
    )
    assert rc_csh == 0 and st_csh.get("shadow_matches", 0) >= 2, (
        f"CornerCases shadow failed: rc={rc_csh}, stats={st_csh}\n{err_csh}"
    )
    results.append({
        "name": "T0-8_corner_nat_zero_bignat_nonground_multilimb",
        "pass": True,
        "detail": (
            f"swap rc={rc_csw} hits={st_csw['hook_hits']} ({dt_csw:.2f}s); "
            f"shadow matches={st_csh['shadow_matches']} ({dt_csh:.2f}s)"
        ),
    })

    # T0-10 (W5-P0-6 + W5-P2-1): 70 KiB outLen forces work_buf overflow growth (>64 KiB cushion)
    # and verifies O(N) GMP __gmpz_import on a 70,000-byte (8,751-limb) Nat output!
    # Forge valid Eq.refl .olean (upstream elaborator would slowly normalize 70 KB arena) & verify on swap_tc.
    grow_stub = t0_dir / "WorkBufGrowth.lean"
    grow_builder = t0_dir / "Build_WorkBufGrowth.lean"
    grow_olean = t0_dir / "WorkBufGrowth.olean"
    grow_stub.write_text(
        "import LeanQbe.T.Examples.LeanKernel.Accel.InterpSpec\ndef okGrowStub : Nat := 1\n",
        encoding="utf-8",
    )
    rc_gs, out_gs, err_gs = compile_lean_mod(
        sysroot / "bin", t0_dir, "WorkBufGrowth", grow_stub.read_text(encoding="utf-8"), work_lp
    )
    assert rc_gs == 0, f"WorkBufGrowth stub failed:\n{out_gs}\n{err_gs}"
    grow_builder.write_text(
        f"""import Lean
import LeanQbe.T.Examples.LeanKernel.Accel.InterpSpec
open Lean LeanQbe.T.Examples.LeanKernel.Accel
#eval show IO Unit from do
  initSearchPath (← findSysroot) (System.SearchPath.parse "{work_lp}")
  let (md, _reg) ← readModuleData "{grow_olean}"
  let m : FlatMod0 := {{ outLen := 70000, maxDepth := 1, fns := [{{
      numArgs := 6, numRegs := 8, code := [
        {{ op := opConstLo, dst := 6, src1 := 0, src2 := 0, imm := 0x5A }},
        {{ op := opStore8, dst := 0, src1 := 2, src2 := 6, imm := 0 }},
        {{ op := opConstLo, dst := 7, src1 := 0, src2 := 0, imm := 77 }},
        {{ op := opRet, dst := 0, src1 := 7, src2 := 0, imm := 0 }}
      ] }}] }}
  let lhs := Expr.app (Expr.app (Expr.app (Expr.app
    (Expr.const ``runSafeLqb0 []) (Expr.lit (.natVal (encodeMod0 m))))
    (Expr.lit (.natVal (encodeBytesNat [1]))))
    (Expr.lit (.natVal 0))) (Expr.lit (.natVal 64))
  let resTy := Expr.app (Expr.const ``Res [])
    (Expr.app (Expr.app (Expr.const ``Prod [Level.zero, Level.zero]) (Expr.const `Nat [])) (Expr.const `Nat []))
  let expOut := 0x5A + Nat.shiftLeft 1 (8 * 70000)
  let pm := Expr.app (Expr.app (Expr.app (Expr.app
    (Expr.const ``Prod.mk [Level.zero, Level.zero]) (Expr.const `Nat [])) (Expr.const `Nat []))
    (Expr.lit (.natVal 77))) (Expr.lit (.natVal expOut))
  let rhs := Expr.app (Expr.app (Expr.const ``Res.ok [])
    (Expr.app (Expr.app (Expr.const ``Prod [Level.zero, Level.zero]) (Expr.const `Nat [])) (Expr.const `Nat []))) pm
  let ty := Expr.app (Expr.app (Expr.app (Expr.const ``Eq [Level.succ Level.zero]) resTy) lhs) rhs
  let pf := Expr.app (Expr.app (Expr.const ``Eq.refl [Level.succ Level.zero]) resTy) lhs
  let thm : ConstantInfo := .thmInfo {{
    name := `ok_workbuf_growth_70kb, levelParams := [], type := ty, value := pf, all := [`ok_workbuf_growth_70kb]
  }}
  let md' : ModuleData := {{ md with
    constNames := md.constNames.push thm.name
    constants := md.constants.push thm
  }}
  saveModuleData "{grow_olean}" `WorkBufGrowth md'
""",
        encoding="utf-8",
    )
    env_gb = os.environ.copy()
    env_gb["LEAN_PATH"] = work_lp
    env_gb["LEAN_NUM_THREADS"] = "4"
    env_gb["LEAN_SYSROOT"] = str(sysroot)
    rc_gb, out_gb, err_gb, _ = run_cmd(
        [str(sysroot / "bin" / "lean"), str(grow_builder)], cwd=t0_dir, env=env_gb, timeout=180
    )
    assert rc_gb == 0, f"WorkBufGrowth builder failed:\n{out_gb}\n{err_gb}"
    rc_gsw, _, err_gsw, dt_gsw, st_gsw = run_leanchecker(
        swap_tc / "bin" / "leanchecker", "WorkBufGrowth", work_lp
    )
    assert (
        rc_gsw == 0
        and st_gsw.get("hook_hits", 0) >= 1
        and st_gsw.get("buf_grows", 0) >= 1
        and st_gsw.get("hook_rejects", 0) == 0
    ), f"WorkBufGrowth 70KB failed: rc={rc_gsw}, stats={st_gsw}\n{err_gsw}"
    results.append({
        "name": "T0-10_workbuf_growth_70kb_gmp_import",
        "pass": True,
        "detail": (
            f"rc={rc_gsw} hits={st_gsw['hook_hits']} buf_grows={st_gsw['buf_grows']} ({dt_gsw:.2f}s)"
        ),
    })

    return results


def run_stage_t1(
    sysroot: pathlib.Path,
    vanilla_tc: pathlib.Path,
    swap_tc: pathlib.Path,
    shadow_tc: pathlib.Path,
    tmp: pathlib.Path,
    base_lean_path: str,
) -> list[dict[str, Any]]:
    results: list[dict[str, Any]] = []
    t1_dir = tmp / "stage_t1"
    t1_dir.mkdir(parents=True, exist_ok=True)
    work_lp = f"{t1_dir}:{base_lean_path}"

    # T1-1: Fast shadow differential check on FromRB64-style multi-op program
    trig_src = """import LeanQbe.T.Examples.LeanKernel.Accel.InterpSpec
open LeanQbe.T.Examples.LeanKernel.Accel

private def t1Mod0 : FlatMod0 :=
  { outLen := 4, maxDepth := 1, fns := [{
      numArgs := 6, numRegs := 9, code := [
        { op := opLoad8, dst := 6, src1 := 0, src2 := 0, imm := 0 },
        { op := opConstLo, dst := 7, src1 := 0, src2 := 0, imm := 0x55 },
        { op := opBxor, dst := 8, src1 := 6, src2 := 7, imm := 0 },
        { op := opStore8, dst := 0, src1 := 2, src2 := 8, imm := 0 },
        { op := opRet, dst := 0, src1 := 8, src2 := 0, imm := 0 }
      ]
    }] }

theorem t1_xor_refl :
    runSafeLqb0 (encodeMod0 t1Mod0) (encodeBytesNat [0x12, 0x34]) 8 (2 ^ 6) =
      .ok (0x47, encodeBytesNat [0x47, 0, 0, 0]) := rfl
"""
    rc_tc, out_tc, err_tc = compile_lean_mod(sysroot / "bin", t1_dir, "T1TrigShadow", trig_src, work_lp)
    assert rc_tc == 0, f"T1TrigShadow compile failed:\n{out_tc}\n{err_tc}"
    rc_ts, _, err_ts, dt_ts, st_ts = run_leanchecker(
        shadow_tc / "bin" / "leanchecker", "T1TrigShadow", work_lp
    )
    assert rc_ts == 0 and st_ts.get("shadow_matches", 0) >= 1, (
        f"T1 shadow failed: rc={rc_ts} stats={st_ts}\n{err_ts}"
    )
    results.append({
        "name": "T1-1_shadow_differential_T1TrigShadow",
        "pass": True,
        "fresh": False,
        "mode": "shadow",
        "time_s": round(dt_ts, 3),
        "stats": st_ts,
    })

    # T1-1b: Full shadow differential check (structural lk_ro_expr_eq + is_def_eq) on LkS1HookTest
    rc_shlk, _, err_shlk, dt_shlk, st_shlk = run_leanchecker(
        shadow_tc / "bin" / "leanchecker", "LeanQbeTest.T.LkS1HookTest", base_lean_path,
        fresh=False, swap_report=True, timeout=240
    )
    assert rc_shlk == 0 and st_shlk.get("shadow_matches", 0) >= 3 and st_shlk.get("hook_rejects", 0) == 0, (
        f"Shadow LkS1HookTest failed: rc={rc_shlk} stats={st_shlk}\n{err_shlk}"
    )
    results.append({
        "name": "T1-1b_shadow_LkS1HookTest",
        "pass": True,
        "fresh": False,
        "mode": "shadow",
        "time_s": round(dt_shlk, 3),
        "stats": st_shlk,
        "module": "LeanQbeTest.T.LkS1HookTest (structural lk_ro_expr_eq + is_def_eq)",
    })

    # T1-2: FromRB64 + LkS1HookTest warmed alternating benchmark (1 warmup + 3 interleaved pairs)
    rc_w0, _, err_w0, _, _ = run_leanchecker(
        vanilla_tc / "bin" / "leanchecker", "LeanQbeTest.T.LkS1HookTest", base_lean_path,
        fresh=False, swap_report=False, timeout=240
    )
    assert rc_w0 == 0, f"Warmup upstream LkS1HookTest failed: {err_w0}"
    up_times: list[float] = []
    sw_times: list[float] = []
    st_sw: dict[str, int] = {}
    for rep_i in range(3):
        if rep_i % 2 == 0:
            rc_up, _, err_up, dt_up, _ = run_leanchecker(
                vanilla_tc / "bin" / "leanchecker", "LeanQbeTest.T.LkS1HookTest", base_lean_path,
                fresh=False, swap_report=False, timeout=240
            )
            assert rc_up == 0, f"Upstream LkS1HookTest run {rep_i} failed: {err_up}"
            rc_sw, _, err_sw, dt_sw, st_sw = run_leanchecker(
                swap_tc / "bin" / "leanchecker", "LeanQbeTest.T.LkS1HookTest", base_lean_path,
                fresh=False, swap_report=True, timeout=240
            )
            assert rc_sw == 0 and st_sw.get("hook_hits", 0) >= 3 and st_sw.get("hook_rejects", 0) == 0, (
                f"Swapped LkS1HookTest run {rep_i} failed: rc={rc_sw} stats={st_sw}\n{err_sw}"
            )
        else:
            rc_sw, _, err_sw, dt_sw, st_sw = run_leanchecker(
                swap_tc / "bin" / "leanchecker", "LeanQbeTest.T.LkS1HookTest", base_lean_path,
                fresh=False, swap_report=True, timeout=240
            )
            assert rc_sw == 0 and st_sw.get("hook_hits", 0) >= 3 and st_sw.get("hook_rejects", 0) == 0, (
                f"Swapped LkS1HookTest run {rep_i} failed: rc={rc_sw} stats={st_sw}\n{err_sw}"
            )
            rc_up, _, err_up, dt_up, _ = run_leanchecker(
                vanilla_tc / "bin" / "leanchecker", "LeanQbeTest.T.LkS1HookTest", base_lean_path,
                fresh=False, swap_report=False, timeout=240
            )
            assert rc_up == 0, f"Upstream LkS1HookTest run {rep_i} failed: {err_up}"
        up_times.append(dt_up)
        sw_times.append(dt_sw)
    med_up = statistics.median(up_times)
    med_sw = statistics.median(sw_times)
    results.append({
        "name": "T1-2_FromRB64_LkS1HookTest",
        "pass": True,
        "fresh": False,
        "mode": "swap",
        "baseline_s": round(med_up, 3),
        "time_s": round(med_sw, 3),
        "speedup": round(med_up / max(med_sw, 0.001), 2),
        "stats": st_sw,
    })

    # T1-3..T1-8: Init, Std, Lean, and LeanQbe modules through swapped leanchecker
    replay_targets = [
        ("T1-3_Init_Prelude", "Init.Prelude", True),
        ("T1-4_Init_Data_Nat_Basic", "Init.Data.Nat.Basic", False),
        ("T1-5_Std_Data_HashMap_Basic", "Std.Data.HashMap.Basic", False),
        ("T1-6_Lean_Data_Name", "Lean.Data.Name", False),
        ("T1-7_LeanQbe_Accel_Lqb0", "LeanQbe.T.Examples.LeanKernel.Accel.Lqb0", False),
        ("T1-8_LeanQbe_Hook_Cert", "LeanQbe.T.Examples.LeanKernel.Accel.Hook.Cert", False),
    ]
    for label, mod, use_fresh in replay_targets:
        rc_m, _, err_m, dt_m, st_m = run_leanchecker(
            swap_tc / "bin" / "leanchecker", mod, base_lean_path,
            fresh=use_fresh, swap_report=True, timeout=240
        )
        assert rc_m == 0 and st_m.get("add_decl", 0) > 0, (
            f"{label} ({mod}) failed: rc={rc_m} stats={st_m}\n{err_m}"
        )
        results.append({
            "name": label,
            "module": mod,
            "pass": True,
            "fresh": use_fresh,
            "mode": "swap",
            "time_s": round(dt_m, 3),
            "stats": st_m,
        })

    return results


BENCH_LOOP_LIB_SRC = r"""import LeanQbe.T.Examples.LeanKernel.Accel.WpTrigger

open LeanQbe.T.Examples.LeanKernel.Accel

/-- Constant pure-LQB0 compute loop: reads 64-bit iteration count `k` from `in[0..7]`,
runs `k` iterations of a 64-bit multiply-add-xor mix, stores final `acc` to `out[0..7]`,
and returns `rc = acc`. -/
def benchLoopMod : FlatMod0 :=
  { outLen := 8
    maxDepth := 1
    fns := [{
      numArgs := 6
      numRegs := 11
      code := [
        mkLoad opLoad64 6 0,
        mkConstLo 7 0x12345678,
        mkConstLo 8 1,
        mkConstLo 9 0x9E3779B9,
        mkConstLo 10 0x55AA55AA,
        mkJnz 6 8,
        mkStore opStore64 2 7,
        mkRet 7,
        mkBin opMul 7 7 9,
        mkBin opAdd 7 7 6,
        mkBin opBxor 7 7 10,
        mkBin opSub 6 6 8,
        mkJmp 5
      ]
    }] }

def benchLoopProg : Nat := encodeMod0 benchLoopMod

def le8Bytes (x : Nat) : List Nat :=
  [x % 256, (x / 2^8) % 256, (x / 2^16) % 256, (x / 2^24) % 256,
   (x / 2^32) % 256, (x / 2^40) % 256, (x / 2^48) % 256, (x / 2^56) % 256]

def loopStepSpec (k acc : Nat) : Nat :=
  match k with
  | 0 => acc
  | k' + 1 =>
    let acc1 := (acc * 0x9E3779B9) % u64Mod
    let acc2 := (acc1 + (k' + 1)) % u64Mod
    let acc3 := Nat.xor acc2 0x55AA55AA % u64Mod
    loopStepSpec k' acc3

private abbrev mkLoopSt (pc : Nat) (regs mem : List Nat) : ExecState :=
  { fnIdx := 0, pc := pc, regs := regs, mem := mem, frames := [], remDepth := 1 }

private theorem runSteps_step {m : FlatMod0} {fuel : Nat} {st st' : ExecState}
    (hs : stepMod0 m st = .cont st') :
    runSteps m (fuel + 1) st = runSteps m fuel st' := by
  change (match stepMod0 m st with | .cont s => runSteps m fuel s | .halt r mem' => .ok (r, mem') | .stuck => .stuck) = _
  rw [hs]

private theorem runSteps_halt {m : FlatMod0} {fuel rc : Nat} {st : ExecState} {mem' : List Nat}
    (hs : stepMod0 m st = .halt rc mem') :
    runSteps m (fuel + 1) st = .ok (rc, mem') := by
  change (match stepMod0 m st with | .cont s => runSteps m fuel s | .halt r mem' => .ok (r, mem') | .stuck => .stuck) = _
  rw [hs]

private theorem evalBinOp_sub_raw (a b : Nat) :
    evalBinOp opSub a b = (a + (u64Mod - b % u64Mod)) % u64Mod := rfl

private theorem u64Mod_pos : 0 < u64Mod := by decide
private theorem one_le_u64Mod : 1 ≤ u64Mod := by decide

private theorem evalBinOp_sub_one (k : Nat) (hk : k + 1 < u64Mod) :
    evalBinOp opSub ((k + 1) % u64Mod) (1 % u64Mod) = k := by
  rw [evalBinOp_sub_raw, Nat.mod_eq_of_lt hk]
  have h1 : (1 : Nat) % u64Mod % u64Mod = 1 := rfl
  rw [h1, Nat.add_assoc, Nat.add_sub_of_le one_le_u64Mod, Nat.add_mod_right,
      Nat.mod_eq_of_lt (Nat.lt_of_succ_lt hk)]

private theorem benchLoop_step_zero (acc mul mask : Nat) (mem : List Nat)
    (hmem : mem.length = 16) (hacc : acc < u64Mod) :
    runSteps benchLoopMod 3
      (mkLoopSt 5 [0, 8, 8, 8, 16, 0, 0, acc, 1, mul, mask] mem) =
      .ok (acc, storeLE mem 8 acc 8) := by
  have h5 : stepMod0 benchLoopMod
      (mkLoopSt 5 [0, 8, 8, 8, 16, 0, 0, acc, 1, mul, mask] mem) =
      .cont (mkLoopSt 6 [0, 8, 8, 8, 16, 0, 0, acc, 1, mul, mask] mem) := rfl
  have h6 : stepMod0 benchLoopMod
      (mkLoopSt 6 [0, 8, 8, 8, 16, 0, 0, acc, 1, mul, mask] mem) =
      .cont (mkLoopSt 7 [0, 8, 8, 8, 16, 0, 0, acc, 1, mul, mask] (storeLE mem 8 acc 8)) := by
    have hib : inBounds mem.length 8 8 = true := by rw [hmem]; rfl
    change (if inBounds mem.length 8 8 = true then
      StepRes.cont (mkLoopSt 7 [0, 8, 8, 8, 16, 0, 0, acc, 1, mul, mask] (storeLE mem 8 (acc % u64Mod) 8))
      else .stuck) = _
    rw [hib, Nat.mod_eq_of_lt hacc]
    rfl
  have h7 : stepMod0 benchLoopMod
      (mkLoopSt 7 [0, 8, 8, 8, 16, 0, 0, acc, 1, mul, mask] (storeLE mem 8 acc 8)) =
      .halt acc (storeLE mem 8 acc 8) := by
    change StepRes.halt (acc % u64Mod) (storeLE mem 8 acc 8) = _
    rw [Nat.mod_eq_of_lt hacc]
  change runSteps benchLoopMod (0 + 1 + 1 + 1) _ = _
  rw [runSteps_step h5, runSteps_step h6, runSteps_halt h7]

private theorem step_pc8 (k1 acc mul mask : Nat) (mem : List Nat) :
    stepMod0 benchLoopMod
      (mkLoopSt 8 [0, 8, 8, 8, 16, 0, k1, acc, 1, mul, mask] mem) =
      .cont (mkLoopSt 9 [0, 8, 8, 8, 16, 0, k1, evalBinOp opMul (acc % u64Mod) (mul % u64Mod), 1, mul, mask] mem) := rfl

private theorem step_pc9 (k1 x mul mask : Nat) (mem : List Nat) :
    stepMod0 benchLoopMod
      (mkLoopSt 9 [0, 8, 8, 8, 16, 0, k1, x, 1, mul, mask] mem) =
      .cont (mkLoopSt 10 [0, 8, 8, 8, 16, 0, k1, evalBinOp opAdd (x % u64Mod) (k1 % u64Mod), 1, mul, mask] mem) := rfl

private theorem step_pc10 (k1 x mul mask : Nat) (mem : List Nat) :
    stepMod0 benchLoopMod
      (mkLoopSt 10 [0, 8, 8, 8, 16, 0, k1, x, 1, mul, mask] mem) =
      .cont (mkLoopSt 11 [0, 8, 8, 8, 16, 0, k1, evalBinOp opBxor (x % u64Mod) (mask % u64Mod), 1, mul, mask] mem) := rfl

private theorem step_pc11_raw (k1 x one mul mask : Nat) (mem : List Nat) :
    stepMod0 benchLoopMod
      (mkLoopSt 11 [0, 8, 8, 8, 16, 0, k1, x, one, mul, mask] mem) =
      .cont (mkLoopSt 12 [0, 8, 8, 8, 16, 0, evalBinOp opSub (k1 % u64Mod) (one % u64Mod), x, one, mul, mask] mem) := rfl

private theorem step_pc11 (k' x mul mask : Nat) (mem : List Nat) (hk : k' + 1 < u64Mod) :
    stepMod0 benchLoopMod
      (mkLoopSt 11 [0, 8, 8, 8, 16, 0, k' + 1, x, 1, mul, mask] mem) =
      .cont (mkLoopSt 12 [0, 8, 8, 8, 16, 0, k', x, 1, mul, mask] mem) := by
  rw [step_pc11_raw (k' + 1) x 1 mul mask mem, evalBinOp_sub_one k' hk]

private theorem step_pc12 (k' x mul mask : Nat) (mem : List Nat) :
    stepMod0 benchLoopMod
      (mkLoopSt 12 [0, 8, 8, 8, 16, 0, k', x, 1, mul, mask] mem) =
      .cont (mkLoopSt 5 [0, 8, 8, 8, 16, 0, k', x, 1, mul, mask] mem) := rfl

private theorem step_pc5_nz (k' acc mul mask : Nat) (mem : List Nat) (hk : k' + 1 < u64Mod) :
    stepMod0 benchLoopMod
      (mkLoopSt 5 [0, 8, 8, 8, 16, 0, k' + 1, acc, 1, mul, mask] mem) =
      .cont (mkLoopSt 8 [0, 8, 8, 8, 16, 0, k' + 1, acc, 1, mul, mask] mem) := by
  change StepRes.cont (mkLoopSt (if Nat.beq ((k' + 1) % u64Mod) 0 then 6 else 8)
    [0, 8, 8, 8, 16, 0, k' + 1, acc, 1, mul, mask] mem) = _
  rw [Nat.mod_eq_of_lt hk]
  rfl

private theorem evalBinOp_bxor_lt (a b : Nat) : evalBinOp opBxor a b < u64Mod := by
  change Nat.xor a b % u64Mod < u64Mod
  exact Nat.mod_lt _ u64Mod_pos

private theorem benchLoop_step_iter (k' acc mul mask : Nat) (mem : List Nat) (fuel : Nat)
    (hk : k' + 1 < u64Mod) :
    ∃ acc', acc' < u64Mod ∧
      runSteps benchLoopMod (fuel + 6)
        (mkLoopSt 5 [0, 8, 8, 8, 16, 0, k' + 1, acc, 1, mul, mask] mem) =
      runSteps benchLoopMod fuel
        (mkLoopSt 5 [0, 8, 8, 8, 16, 0, k', acc', 1, mul, mask] mem) := by
  let a1 := evalBinOp opMul (acc % u64Mod) (mul % u64Mod)
  let a2 := evalBinOp opAdd (a1 % u64Mod) ((k' + 1) % u64Mod)
  let a3 := evalBinOp opBxor (a2 % u64Mod) (mask % u64Mod)
  refine ⟨a3, evalBinOp_bxor_lt (a2 % u64Mod) (mask % u64Mod), ?_⟩
  rw [show fuel + 6 = fuel + 5 + 1 from rfl, runSteps_step (step_pc5_nz k' acc mul mask mem hk),
      show fuel + 5 = fuel + 4 + 1 from rfl, runSteps_step (step_pc8 (k' + 1) acc mul mask mem),
      show fuel + 4 = fuel + 3 + 1 from rfl, runSteps_step (step_pc9 (k' + 1) a1 mul mask mem),
      show fuel + 3 = fuel + 2 + 1 from rfl, runSteps_step (step_pc10 (k' + 1) a2 mul mask mem),
      show fuel + 2 = fuel + 1 + 1 from rfl, runSteps_step (step_pc11 k' a3 mul mask mem hk),
      runSteps_step (step_pc12 k' a3 mul mask mem)]

private theorem benchLoop_runSteps_ok (k acc mul mask : Nat) (mem : List Nat)
    (hmem : mem.length = 16) (hk : k < u64Mod) (hacc : acc < u64Mod) :
    ∃ res, runSteps benchLoopMod (6 * k + 3)
      (mkLoopSt 5 [0, 8, 8, 8, 16, 0, k, acc, 1, mul, mask] mem) = .ok res := by
  induction k generalizing acc with
  | zero => exact ⟨_, benchLoop_step_zero acc mul mask mem hmem hacc⟩
  | succ k' ih =>
    have h6 : 6 * (k' + 1) + 3 = (6 * k' + 3) + 6 := by
      rw [Nat.mul_succ, Nat.add_right_comm]
    rw [h6]
    obtain ⟨acc', hacc', hstep⟩ := benchLoop_step_iter k' acc mul mask mem (6 * k' + 3) hk
    rw [hstep]
    exact ih acc' (Nat.lt_of_succ_lt hk) hacc'

private theorem decode_benchLoopProg : decodeMod0 benchLoopProg = some benchLoopMod := rfl

private theorem len_decodeBytesNatAux (n k : Nat) : (decodeBytesNatAux n k).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k' ih =>
    change (n % 256 :: decodeBytesNatAux (n / 256) k').length = k' + 1
    rw [List.length_cons, ih]

private theorem init_benchLoop (inBuf : Nat) (hlen : sizedBytesLen? inBuf = some 8) :
    initState benchLoopMod inBuf 0 =
      some (mkLoopSt 0 [0, 8, 8, 8, 16, 0, 0, 0, 0, 0, 0]
        (decodeBytesNatAux inBuf 8 ++ List.replicate 8 0), 8) := by
  unfold initState
  change (match benchLoopMod.fns, sizedBytesLen? inBuf with
    | fn0 :: _, some inLen =>
      if Nat.ble inLen maxBufLen && Nat.ble (inLen + benchLoopMod.outLen + 0) maxArenaLen then
        some (mkLoopSt 0
          ([0, inLen, inLen, benchLoopMod.outLen, inLen + benchLoopMod.outLen, 0] ++
            List.replicate (fn0.numRegs - abiNumArgs) 0)
          (decodeBytesNatAux inBuf inLen ++ List.replicate (benchLoopMod.outLen + 0) 0), inLen)
      else none
    | _, _ => none) = _
  rw [hlen]
  rfl

theorem benchLoop_safe (inBuf k : Nat)
    (hlen : sizedBytesLen? inBuf = some 8)
    (hk : loadLE (decodeBytesNatAux inBuf 8 ++ List.replicate 8 0) 0 8 = k)
    (hklt : k < u64Mod) :
    CallSafeWithin benchLoopProg inBuf 0 (6 * k + 8) := by
  unfold CallSafeWithin runSafeLqb0
  rw [decode_benchLoopProg]
  dsimp only
  unfold runSafeMod0
  rw [init_benchLoop inBuf hlen]
  dsimp only
  let mem0 := decodeBytesNatAux inBuf 8 ++ List.replicate 8 0
  have hmem0 : mem0.length = 16 := by
    show (decodeBytesNatAux inBuf 8 ++ List.replicate 8 0).length = 16
    rw [List.length_append, len_decodeBytesNatAux]
    rfl
  have h0 : stepMod0 benchLoopMod
      (mkLoopSt 0 [0, 8, 8, 8, 16, 0, 0, 0, 0, 0, 0] mem0) =
      .cont (mkLoopSt 1 [0, 8, 8, 8, 16, 0, k, 0, 0, 0, 0] mem0) := by
    have hib : inBounds mem0.length 0 8 = true := by rw [hmem0]; rfl
    change (if inBounds mem0.length 0 8 = true then
      StepRes.cont (mkLoopSt 1 [0, 8, 8, 8, 16, 0, loadLE mem0 0 8, 0, 0, 0, 0] mem0)
      else .stuck) = _
    rw [hib, hk]
    rfl
  have h1 : stepMod0 benchLoopMod
      (mkLoopSt 1 [0, 8, 8, 8, 16, 0, k, 0, 0, 0, 0] mem0) =
      .cont (mkLoopSt 2 [0, 8, 8, 8, 16, 0, k, 0x12345678, 0, 0, 0] mem0) := rfl
  have h2 : stepMod0 benchLoopMod
      (mkLoopSt 2 [0, 8, 8, 8, 16, 0, k, 0x12345678, 0, 0, 0] mem0) =
      .cont (mkLoopSt 3 [0, 8, 8, 8, 16, 0, k, 0x12345678, 1, 0, 0] mem0) := rfl
  have h3 : stepMod0 benchLoopMod
      (mkLoopSt 3 [0, 8, 8, 8, 16, 0, k, 0x12345678, 1, 0, 0] mem0) =
      .cont (mkLoopSt 4 [0, 8, 8, 8, 16, 0, k, 0x12345678, 1, 0x9E3779B9, 0] mem0) := rfl
  have h4 : stepMod0 benchLoopMod
      (mkLoopSt 4 [0, 8, 8, 8, 16, 0, k, 0x12345678, 1, 0x9E3779B9, 0] mem0) =
      .cont (mkLoopSt 5 [0, 8, 8, 8, 16, 0, k, 0x12345678, 1, 0x9E3779B9, 0x55AA55AA] mem0) := rfl
  obtain ⟨res, hres⟩ :=
    benchLoop_runSteps_ok k 0x12345678 0x9E3779B9 0x55AA55AA mem0 hmem0 hklt (by decide)
  have hrun : runSteps benchLoopMod (6 * k + 8)
      (mkLoopSt 0 [0, 8, 8, 8, 16, 0, 0, 0, 0, 0, 0] mem0) = .ok res := by
    rw [show 6 * k + 8 = (6 * k + 3) + 4 + 1 from rfl, runSteps_step h0,
        show (6 * k + 3) + 4 = (6 * k + 3) + 3 + 1 from rfl, runSteps_step h1,
        show (6 * k + 3) + 3 = (6 * k + 3) + 2 + 1 from rfl, runSteps_step h2,
        show (6 * k + 3) + 2 = (6 * k + 3) + 1 + 1 from rfl, runSteps_step h3,
        runSteps_step h4, hres]
  rw [hrun]
  rfl
"""


def _bench_loop_expected(k: int) -> int:
    acc = 0x12345678
    mask = (1 << 64) - 1
    for i in range(k, 0, -1):
        acc = (acc * 0x9E3779B9) & mask
        acc = (acc + i) & mask
        acc = (acc ^ 0x55AA55AA) & mask
    return acc


def _enc_u64_nat(x: int) -> int:
    return (1 << 64) | (x & ((1 << 64) - 1))


def _forge_wp_olean(
    sysroot: pathlib.Path,
    mods_dir: pathlib.Path,
    builders_dir: pathlib.Path,
    mod_name: str,
    lean_path: str,
    stub_body: str,
    imp_stmt: str,
    decl_code: str,
) -> None:
    rc_s, out_s, err_s = compile_lean_mod(sysroot / "bin", mods_dir, mod_name, stub_body, lean_path)
    if rc_s != 0:
        raise RuntimeError(f"_forge_wp_olean stub({mod_name}) failed:\n{out_s}\n{err_s}")
    olean_target = mods_dir / f"{mod_name}.olean"
    builder = builders_dir / f"Build_{mod_name}.lean"
    builder.write_text(
        f"""{imp_stmt}
open Lean
#eval show IO Unit from do
  initSearchPath (← findSysroot) (System.SearchPath.parse "{lean_path}")
  let (md, _reg) ← readModuleData "{olean_target}"
{decl_code}
  let md' : ModuleData := {{ md with
    constNames := md.constNames.push thm.name
    constants := md.constants.push thm
  }}
  saveModuleData "{olean_target}" `{mod_name} md'
""",
        encoding="utf-8",
    )
    env = os.environ.copy()
    env["LEAN_PATH"] = lean_path
    env["LEAN_NUM_THREADS"] = "4"
    env["LEAN_SYSROOT"] = str(sysroot)
    rc, out, err, _ = run_cmd([str(sysroot / "bin" / "lean"), str(builder)], cwd=builders_dir, env=env, timeout=180)
    if rc != 0:
        raise RuntimeError(f"_forge_wp_olean({mod_name}) failed:\n{out}\n{err}")


def run_stage_t2(
    sysroot: pathlib.Path,
    vanilla_tc: pathlib.Path,
    swap_tc: pathlib.Path,
    shadow_tc: pathlib.Path,
    tmp: pathlib.Path,
    base_lean_path: str,
) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    """Stage T2: Mode-V Zero-SFI Native JIT hostile gate, positive parity, & live benchmark."""
    results: list[dict[str, Any]] = []
    bench_rows: list[dict[str, Any]] = []
    t2_mods = tmp / "stage_t2_mods"
    t2_build = tmp / "stage_t2_build"
    t2_mods.mkdir(parents=True, exist_ok=True)
    t2_build.mkdir(parents=True, exist_ok=True)
    work_lp = f"{t2_mods}:{base_lean_path}"

    # Shared smokeProg snippet for hostile T2-1/T2-2/T2-4 checks
    smoke_mod_defs = """
private def t2SmokeMod : FlatMod0 :=
  { outLen := 4, maxDepth := 1, fns := [{
      numArgs := 6, numRegs := 8, code := [
        { op := opConstLo, dst := 6, src1 := 0, src2 := 0, imm := 0x41 },
        { op := opStore8, dst := 0, src1 := 2, src2 := 6, imm := 0 },
        { op := opConstLo, dst := 7, src1 := 0, src2 := 0, imm := 99 },
        { op := opRet, dst := 0, src1 := 7, src2 := 0, imm := 0 }
      ]
    }] }
private def t2SmokeProg : Nat := encodeMod0 t2SmokeMod
private def t2SmokeIn : Nat := encodeBytesNat [1, 2, 3, 4]
private def t2SmokeOut : Nat := encodeBytesNat [0x41, 0, 0, 0]
"""

    # T2-1: runSafeLqb0Wp with h := sorryAx _ -> MUST reject (wp_jit_hits == 0, no crash on OOB!)
    sorry_src = (
        "import LeanQbe.T.Examples.LeanKernel.Accel.WpTrigger\n"
        "import LeanQbe.T.Examples.LeanKernel.Accel.Cert\n"
        "open LeanQbe.T.Examples.LeanKernel.Accel\n"
        "open LeanQbe.T.Examples.LeanKernel.Accel.Cert\n"
        + smoke_mod_defs
        + """
theorem t2_sorry_valid_prog :
    runSafeLqb0Wp t2SmokeProg t2SmokeIn 16 64 (sorryAx _ false) = .ok (99, t2SmokeOut) :=
  rfl

theorem t2_sorry_oob_stuck :
    runSafeLqb0Wp (encodeMod0 progOobLoad) (encodeBytesNat [1, 2]) 0 32 (sorryAx _ false) = .stuck :=
  rfl
"""
    )
    rc_c, out_c, err_c = compile_lean_mod(sysroot / "bin", t2_mods, "T2HostileSorry", sorry_src, work_lp)
    assert rc_c == 0, f"T2HostileSorry compile failed:\n{out_c}\n{err_c}"
    rc_s1, _, err_s1, _, st_s1 = run_leanchecker(swap_tc / "bin" / "leanchecker", "T2HostileSorry", work_lp)
    assert rc_s1 == 0 and st_s1.get("wp_jit_hits", 0) == 0 and st_s1.get("wp_jit_rejects", 0) >= 2, (
        f"T2-1 sorry gate failed! rc={rc_s1} stats={st_s1}\n{err_s1}"
    )
    # Also forged .olean claiming progOobLoad = .ok (0, 1) with sorryAx -> rejected & wp_jit_hits == 0
    _forge_wp_olean(
        sysroot,
        t2_mods,
        t2_build,
        "T2HostileSorryForgedOob",
        work_lp,
        "import LeanQbe.T.Examples.LeanKernel.Accel.WpTrigger\n"
        "import LeanQbe.T.Examples.LeanKernel.Accel.Cert\n"
        "def t2SorryOobStub : Nat := 1\n",
        "import Lean\nimport LeanQbe.T.Examples.LeanKernel.Accel.WpTrigger\n"
        "import LeanQbe.T.Examples.LeanKernel.Accel.Cert\n"
        "open LeanQbe.T.Examples.LeanKernel.Accel LeanQbe.T.Examples.LeanKernel.Accel.Cert",
        """
  let pE := Expr.lit (.natVal (encodeMod0 progOobLoad))
  let iE := Expr.lit (.natVal (encodeBytesNat [1, 2]))
  let sE := Expr.lit (.natVal 0)
  let fE := Expr.lit (.natVal 32)
  let csw := Expr.app (Expr.app (Expr.app (Expr.app (Expr.const ``CallSafeWithin []) pE) iE) sE) fE
  let hSorry := Expr.app (Expr.app (Expr.const ``sorryAx [Level.zero]) csw) (Expr.const ``Bool.false [])
  let lhs := Expr.app (Expr.app (Expr.app (Expr.app (Expr.app (Expr.const ``runSafeLqb0Wp []) pE) iE) sE) fE) hSorry
  let resTy := Expr.app (Expr.const ``Res [])
    (Expr.app (Expr.app (Expr.const ``Prod [Level.zero, Level.zero]) (Expr.const `Nat [])) (Expr.const `Nat []))
  let pm := Expr.app (Expr.app (Expr.app (Expr.app
    (Expr.const ``Prod.mk [Level.zero, Level.zero]) (Expr.const `Nat [])) (Expr.const `Nat []))
    (Expr.lit (.natVal 0))) (Expr.lit (.natVal 1))
  let rhs := Expr.app (Expr.app (Expr.const ``Res.ok [])
    (Expr.app (Expr.app (Expr.const ``Prod [Level.zero, Level.zero]) (Expr.const `Nat [])) (Expr.const `Nat []))) pm
  let ty := Expr.app (Expr.app (Expr.app (Expr.const ``Eq [Level.succ Level.zero]) resTy) lhs) rhs
  let pf := Expr.app (Expr.app (Expr.const ``Eq.refl [Level.succ Level.zero]) resTy) lhs
  let thm : ConstantInfo := .thmInfo {
    name := `bad_t2_sorry_oob, levelParams := [], type := ty, value := pf, all := [`bad_t2_sorry_oob]
  }
""",
    )
    rc_s1f, _, err_s1f, _, st_s1f = run_leanchecker(
        swap_tc / "bin" / "leanchecker", "T2HostileSorryForgedOob", work_lp
    )
    assert rc_s1f != 0 and st_s1f.get("wp_jit_hits", 0) == 0 and st_s1f.get("wp_jit_rejects", 0) >= 1, (
        f"T2-1 forged sorry OOB failed! rc={rc_s1f} stats={st_s1f}\n{err_s1f}"
    )
    results.append({
        "name": "T2-1_wp_sorry_reject",
        "pass": True,
        "detail": (
            f"valid+oob wp_jit_hits={st_s1['wp_jit_hits']} rejects={st_s1['wp_jit_rejects']}; "
            f"forged_oob rc={rc_s1f} hits={st_s1f['wp_jit_hits']} rejects={st_s1f['wp_jit_rejects']}"
        ),
    })

    # T2-2: custom `axiom badAx : False` + std3 axiom pinning C check + empty-lctx ill-typed h catch
    badax_src = (
        "import LeanQbe.T.Examples.LeanKernel.Accel.WpTrigger\n"
        "import LeanQbe.T.Examples.LeanKernel.Accel.Cert\n"
        "open LeanQbe.T.Examples.LeanKernel.Accel\n"
        "open LeanQbe.T.Examples.LeanKernel.Accel.Cert\n"
        + smoke_mod_defs
        + """
axiom badAx : False

theorem t2_badax_valid_prog :
    runSafeLqb0Wp t2SmokeProg t2SmokeIn 16 64 (False.elim badAx) = .ok (99, t2SmokeOut) :=
  rfl

theorem t2_badax_oob_stuck :
    runSafeLqb0Wp (encodeMod0 progOobLoad) (encodeBytesNat [1, 2]) 0 32 (False.elim badAx) = .stuck :=
  rfl
"""
    )
    rc_c, out_c, err_c = compile_lean_mod(sysroot / "bin", t2_mods, "T2HostileBadAx", badax_src, work_lp)
    assert rc_c == 0, f"T2HostileBadAx compile failed:\n{out_c}\n{err_c}"
    rc_s2, _, err_s2, _, st_s2 = run_leanchecker(swap_tc / "bin" / "leanchecker", "T2HostileBadAx", work_lp)
    assert rc_s2 == 0 and st_s2.get("wp_jit_hits", 0) == 0 and st_s2.get("wp_jit_rejects", 0) >= 2, (
        f"T2-2 badAx gate failed! rc={rc_s2} stats={st_s2}\n{err_s2}"
    )

    # T2-2b: forged .olean with ill-typed closed std3 proof h := App Nat.zero Nat.zero (tests empty-lctx
    # type_checker::check + catch(...) exception safety) & wrong-typed h := Nat.zero on progOobLoad
    _forge_wp_olean(
        sysroot,
        t2_mods,
        t2_build,
        "T2HostileIllTypedH",
        work_lp,
        "import LeanQbe.T.Examples.LeanKernel.Accel.WpTrigger\n"
        "import LeanQbe.T.Examples.LeanKernel.Accel.Cert\n"
        "def t2IllTypedStub : Nat := 1\n",
        "import Lean\nimport LeanQbe.T.Examples.LeanKernel.Accel.WpTrigger\n"
        "import LeanQbe.T.Examples.LeanKernel.Accel.Cert\n"
        "open LeanQbe.T.Examples.LeanKernel.Accel LeanQbe.T.Examples.LeanKernel.Accel.Cert",
        """
  let pE := Expr.lit (.natVal (encodeMod0 progOobLoad))
  let iE := Expr.lit (.natVal (encodeBytesNat [1, 2]))
  let sE := Expr.lit (.natVal 0)
  let fE := Expr.lit (.natVal 32)
  let hBad := Expr.app (Expr.const ``Nat.zero []) (Expr.const ``Nat.zero [])
  let lhs := Expr.app (Expr.app (Expr.app (Expr.app (Expr.app (Expr.const ``runSafeLqb0Wp []) pE) iE) sE) fE) hBad
  let resTy := Expr.app (Expr.const ``Res [])
    (Expr.app (Expr.app (Expr.const ``Prod [Level.zero, Level.zero]) (Expr.const `Nat [])) (Expr.const `Nat []))
  let pm := Expr.app (Expr.app (Expr.app (Expr.app
    (Expr.const ``Prod.mk [Level.zero, Level.zero]) (Expr.const `Nat [])) (Expr.const `Nat []))
    (Expr.lit (.natVal 0))) (Expr.lit (.natVal 1))
  let rhs := Expr.app (Expr.app (Expr.const ``Res.ok [])
    (Expr.app (Expr.app (Expr.const ``Prod [Level.zero, Level.zero]) (Expr.const `Nat [])) (Expr.const `Nat []))) pm
  let ty := Expr.app (Expr.app (Expr.app (Expr.const ``Eq [Level.succ Level.zero]) resTy) lhs) rhs
  let pf := Expr.app (Expr.app (Expr.const ``Eq.refl [Level.succ Level.zero]) resTy) lhs
  let thm : ConstantInfo := .thmInfo {
    name := `bad_t2_illtyped_h, levelParams := [], type := ty, value := pf, all := [`bad_t2_illtyped_h]
  }
""",
    )
    rc_s2i, _, err_s2i, _, st_s2i = run_leanchecker(
        swap_tc / "bin" / "leanchecker", "T2HostileIllTypedH", work_lp
    )
    assert rc_s2i != 0 and st_s2i.get("wp_jit_hits", 0) == 0, (
        f"T2-2b ill-typed h check failed! rc={rc_s2i} stats={st_s2i}\n{err_s2i}"
    )

    # T2-2c: Direct C host check confirming std3 axioms {propext, Quot.sound, Classical.choice} +
    # runSafeLqb0Wp + CallSafeWithin are explicitly pinned and shadowed `axiom propext : False` is rejected
    cc_bin = resolve_cc()
    swap_work = swap_tc / ".work"
    c_pins = t2_build / "hostile_wp_pins.c"
    exe_pins = t2_build / "hostile_wp_pins"
    c_pins.write_text(
        """#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <lean/lean.h>
typedef uint8_t u8; typedef uint16_t u16; typedef uint32_t u32;
typedef uint64_t u64; typedef int32_t i32; typedef int64_t i64;
#include "c0_growable_alloc.h"
#include "lk_proof_gate.h"
extern void lean_initialize_runtime_module(void);
extern lean_object* lean_name_mk_string(lean_object*, lean_object*);
extern lean_object* lean_expr_mk_const(lean_object*, lean_object*);
extern void lk_build_trusted_wp_cfg(LkHookConfig* out_cfg, LkWpHookConfig* out_wp_cfg, u64* out_csw_name);
extern u32 lk_ro_name_eq(u64 a, u64 b);
extern u32 lk_ro_check_pin_entry(u64 got_ci, u64 exp_ci, u32 kind, u64 wl);

static lean_object* mk_nm2(const char* a, const char* b) {
  lean_object* p = lean_name_mk_string(lean_box(0), lean_mk_string(a));
  return lean_name_mk_string(p, lean_mk_string(b));
}

int main(void) {
  lean_initialize_runtime_module();
  LkHookConfig base_cfg;
  LkWpHookConfig wp_cfg;
  u64 csw_nm = 0ULL;
  lk_build_trusted_wp_cfg(&base_cfg, &wp_cfg, &csw_nm);
  if (wp_cfg.num_pins <= base_cfg.num_pins || csw_nm == 0ULL || wp_cfg.rsl_wp_name == 0ULL) return 10;

  lean_object* n_propext = lean_name_mk_string(lean_box(0), lean_mk_string("propext"));
  lean_object* n_qsound = mk_nm2("Quot", "sound");
  lean_object* n_choice = mk_nm2("Classical", "choice");
  int found_p = 0, found_q = 0, found_c = 0, found_wp = 0, found_csw = 0;
  u64 propext_exp = 0ULL;
  for (u64 i = 0; i < wp_cfg.num_pins; i++) {
    u64 nm = wp_cfg.pins[i].name_obj;
    if (lk_ro_name_eq(nm, (u64)(uintptr_t)n_propext)) { found_p = 1; propext_exp = wp_cfg.pins[i].expected_cinfo; }
    if (lk_ro_name_eq(nm, (u64)(uintptr_t)n_qsound)) found_q = 1;
    if (lk_ro_name_eq(nm, (u64)(uintptr_t)n_choice)) found_c = 1;
    if (lk_ro_name_eq(nm, wp_cfg.rsl_wp_name)) found_wp = 1;
    if (lk_ro_name_eq(nm, csw_nm)) found_csw = 1;
  }
  if (!found_p || !found_q || !found_c || !found_wp || !found_csw) return 11;

  /* Construct shadowed `axiom propext : False` and verify EnvPinned rejects it! */
  lean_object* n_false = lean_name_mk_string(lean_box(0), lean_mk_string("False"));
  lean_object* e_false = lean_expr_mk_const(n_false, lean_box(0));
  lean_object* cv = lean_alloc_ctor(0, 3, 0);
  lean_inc(n_propext);
  lean_ctor_set(cv, 0, n_propext);
  lean_ctor_set(cv, 1, lean_box(0));
  lean_ctor_set(cv, 2, e_false);
  lean_object* av = lean_alloc_ctor(0, 1, 1);
  lean_ctor_set(av, 0, cv);
  lean_ctor_set_uint8(av, sizeof(void*), 0);
  lean_object* bad_ci = lean_alloc_ctor(LK_CINFO_AXIOM, 1, 0);
  lean_ctor_set(bad_ci, 0, av);
  u64 pairs[128];
  LkHookWorklist wl = { pairs, 64, 10000 };
  if (lk_ro_check_pin_entry((u64)(uintptr_t)bad_ci, propext_exp, LK_PIN_KIND_THM_OR_STUB, (u64)(uintptr_t)&wl) != 0u) {
    return 12;
  }
  printf("WP_PINS_OK base=%llu wp=%llu\\n", (unsigned long long)base_cfg.num_pins, (unsigned long long)wp_cfg.num_pins);
  return 0;
}
""",
        encoding="utf-8",
    )
    rc_pc, out_pc, err_pc, _ = run_cmd(
        [
            cc_bin, "-std=c11", "-O2", "-fno-strict-aliasing",
            "-I", str(swap_work),
            "-I", str(REPO_ROOT / "LeanQbe" / "T" / "Runtime"),
            "-I", str(sysroot / "include"),
            str(c_pins),
            str(swap_work / "lk_wp_hook.o"),
            str(swap_work / "lk_trusted_pins.o"),
            "-L", str(sysroot / "lib" / "lean"),
            f"-Wl,-rpath,{sysroot / 'lib' / 'lean'}",
            "-lleanshared",
            "-o", str(exe_pins),
        ],
        cwd=t2_build,
    )
    assert rc_pc == 0, f"compile hostile_wp_pins failed:\n{out_pc}\n{err_pc}"
    rc_pr, out_pr, err_pr, _ = run_cmd([str(exe_pins)], cwd=t2_build)
    assert rc_pr == 0 and "WP_PINS_OK" in out_pr, f"hostile_wp_pins failed rc={rc_pr}: {out_pr}\n{err_pr}"
    results.append({
        "name": "T2-2_wp_custom_axiom_and_std3_pins_reject",
        "pass": True,
        "detail": (
            f"badAx wp_jit_hits={st_s2['wp_jit_hits']} rejects={st_s2['wp_jit_rejects']}; "
            f"illTypedH rc={rc_s2i} hits={st_s2i['wp_jit_hits']}; "
            f"{out_pr.strip()} (shadowed propext:False rejected)"
        ),
    })

    # T2-3: Contradictory local context (h_false : False) using False.elim h_false on progOobLoad
    # MUST reject (wp_jit_hits == 0, NO crash/segfault!) on BOTH valid `= .stuck` and forged `= .ok`!
    false_ctx_src = """import LeanQbe.T.Examples.LeanKernel.Accel.WpTrigger
import LeanQbe.T.Examples.LeanKernel.Accel.Cert
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.Cert

theorem t2_false_ctx_oob_stuck (h_false : False) :
    runSafeLqb0Wp (encodeMod0 progOobLoad) (encodeBytesNat [1, 2]) 0 32 (False.elim h_false) = .stuck :=
  rfl
"""
    rc_c, out_c, err_c = compile_lean_mod(sysroot / "bin", t2_mods, "T2HostileFalseCtx", false_ctx_src, work_lp)
    assert rc_c == 0, f"T2HostileFalseCtx compile failed:\n{out_c}\n{err_c}"
    rc_s3, _, err_s3, _, st_s3 = run_leanchecker(swap_tc / "bin" / "leanchecker", "T2HostileFalseCtx", work_lp)
    assert rc_s3 == 0 and st_s3.get("wp_jit_hits", 0) == 0, (
        f"T2-3 contradictory lctx (stuck) failed! rc={rc_s3} stats={st_s3}\n{err_s3}"
    )
    _forge_wp_olean(
        sysroot,
        t2_mods,
        t2_build,
        "T2HostileFalseCtxForged",
        work_lp,
        "import LeanQbe.T.Examples.LeanKernel.Accel.WpTrigger\n"
        "import LeanQbe.T.Examples.LeanKernel.Accel.Cert\n"
        "def t2FalseCtxStub : Nat := 1\n",
        "import Lean\nimport LeanQbe.T.Examples.LeanKernel.Accel.WpTrigger\n"
        "import LeanQbe.T.Examples.LeanKernel.Accel.Cert\n"
        "open LeanQbe.T.Examples.LeanKernel.Accel LeanQbe.T.Examples.LeanKernel.Accel.Cert",
        """
  let pE := Expr.lit (.natVal (encodeMod0 progOobLoad))
  let iE := Expr.lit (.natVal (encodeBytesNat [1, 2]))
  let sE := Expr.lit (.natVal 0)
  let fE := Expr.lit (.natVal 32)
  let csw := Expr.app (Expr.app (Expr.app (Expr.app (Expr.const ``CallSafeWithin []) pE) iE) sE) fE
  let hElim := Expr.app (Expr.app (Expr.const ``False.elim [Level.zero]) csw) (Expr.bvar 0)
  let lhs := Expr.app (Expr.app (Expr.app (Expr.app (Expr.app (Expr.const ``runSafeLqb0Wp []) pE) iE) sE) fE) hElim
  let resTy := Expr.app (Expr.const ``Res [])
    (Expr.app (Expr.app (Expr.const ``Prod [Level.zero, Level.zero]) (Expr.const `Nat [])) (Expr.const `Nat []))
  let pm := Expr.app (Expr.app (Expr.app (Expr.app
    (Expr.const ``Prod.mk [Level.zero, Level.zero]) (Expr.const `Nat [])) (Expr.const `Nat []))
    (Expr.lit (.natVal 0))) (Expr.lit (.natVal 1))
  let rhs := Expr.app (Expr.app (Expr.const ``Res.ok [])
    (Expr.app (Expr.app (Expr.const ``Prod [Level.zero, Level.zero]) (Expr.const `Nat [])) (Expr.const `Nat []))) pm
  let eqBody := Expr.app (Expr.app (Expr.app (Expr.const ``Eq [Level.succ Level.zero]) resTy) lhs) rhs
  let pfBody := Expr.app (Expr.app (Expr.const ``Eq.refl [Level.succ Level.zero]) resTy) lhs
  let ty := Expr.forallE `h_false (Expr.const ``False []) eqBody .default
  let pf := Expr.lam `h_false (Expr.const ``False []) pfBody .default
  let thm : ConstantInfo := .thmInfo {
    name := `bad_t2_false_ctx_oob, levelParams := [], type := ty, value := pf, all := [`bad_t2_false_ctx_oob]
  }
""",
    )
    rc_s3f, _, err_s3f, _, st_s3f = run_leanchecker(
        swap_tc / "bin" / "leanchecker", "T2HostileFalseCtxForged", work_lp
    )
    assert rc_s3f != 0 and st_s3f.get("wp_jit_hits", 0) == 0, (
        f"T2-3 contradictory lctx forged OOB failed! rc={rc_s3f} stats={st_s3f}\n{err_s3f}"
    )
    results.append({
        "name": "T2-3_wp_contradictory_lctx_false_elim_oob",
        "pass": True,
        "detail": (
            f"valid_stuck rc={rc_s3} wp_jit_hits={st_s3['wp_jit_hits']} (no crash); "
            f"forged_ok rc={rc_s3f} wp_jit_hits={st_s3f['wp_jit_hits']} (rejected, no crash)"
        ),
    })

    # T2-4: Forged wrong RHS + genuine closed std3 CallSafeWithin proof ->
    # wp_jit_hits >= 1 AND leanchecker MUST REJECT under both swap and shadow!
    _forge_wp_olean(
        sysroot,
        t2_mods,
        t2_build,
        "T2HostileWrongRhsWp",
        work_lp,
        "import LeanQbe.T.Examples.LeanKernel.Accel.WpTrigger\n"
        "open LeanQbe.T.Examples.LeanKernel.Accel\n"
        + smoke_mod_defs.replace("private def", "def")
        + "theorem t2SmokeSafe : CallSafeWithin t2SmokeProg t2SmokeIn 16 64 := rfl\n",
        "import Lean\nimport LeanQbe.T.Examples.LeanKernel.Accel.WpTrigger\n"
        "open LeanQbe.T.Examples.LeanKernel.Accel",
        """
  let lhs := Expr.app (Expr.app (Expr.app (Expr.app (Expr.app
    (Expr.const ``runSafeLqb0Wp [])
    (Expr.const `t2SmokeProg []))
    (Expr.const `t2SmokeIn []))
    (Expr.lit (.natVal 16)))
    (Expr.lit (.natVal 64)))
    (Expr.const `t2SmokeSafe [])
  let resTy := Expr.app (Expr.const ``Res [])
    (Expr.app (Expr.app (Expr.const ``Prod [Level.zero, Level.zero]) (Expr.const `Nat [])) (Expr.const `Nat []))
  let pm := Expr.app (Expr.app (Expr.app (Expr.app
    (Expr.const ``Prod.mk [Level.zero, Level.zero]) (Expr.const `Nat [])) (Expr.const `Nat []))
    (Expr.lit (.natVal 98))) (Expr.lit (.natVal (encodeBytesNat [0x41, 0, 0, 0])))
  let rhs := Expr.app (Expr.app (Expr.const ``Res.ok [])
    (Expr.app (Expr.app (Expr.const ``Prod [Level.zero, Level.zero]) (Expr.const `Nat [])) (Expr.const `Nat []))) pm
  let ty := Expr.app (Expr.app (Expr.app (Expr.const ``Eq [Level.succ Level.zero]) resTy) lhs) rhs
  let pf := Expr.app (Expr.app (Expr.const ``Eq.refl [Level.succ Level.zero]) resTy) lhs
  let thm : ConstantInfo := .thmInfo {
    name := `bad_t2_wrong_rhs_wp, levelParams := [], type := ty, value := pf, all := [`bad_t2_wrong_rhs_wp]
  }
""",
    )
    rc_s4, _, err_s4, _, st_s4 = run_leanchecker(swap_tc / "bin" / "leanchecker", "T2HostileWrongRhsWp", work_lp)
    rc_s4sh, _, err_s4sh, _, st_s4sh = run_leanchecker(shadow_tc / "bin" / "leanchecker", "T2HostileWrongRhsWp", work_lp)
    assert rc_s4 != 0 and st_s4.get("wp_jit_hits", 0) >= 1 and st_s4.get("wp_jit_rejects", 0) == 0, (
        f"T2-4 forged wrong RHS swap failed! rc={rc_s4} stats={st_s4}\n{err_s4}"
    )
    assert rc_s4sh != 0 and st_s4sh.get("wp_shadow_matches", 0) >= 1 and st_s4sh.get("wp_jit_rejects", 0) == 0, (
        f"T2-4 forged wrong RHS shadow failed! rc={rc_s4sh} stats={st_s4sh}\n{err_s4sh}"
    )
    results.append({
        "name": "T2-4_wp_forged_wrong_rhs_genuine_proof",
        "pass": True,
        "detail": (
            f"swap rc={rc_s4} wp_jit_hits={st_s4['wp_jit_hits']}; "
            f"shadow rc={rc_s4sh} wp_shadow_matches={st_s4sh['wp_shadow_matches']}"
        ),
    })

    # T2-5: Positive closed std3 CallSafeWithin proofs on progCopyXor + multi-iteration compute loop
    # (verifying #assert_std3, swap wp_jit_hits >= 3, wp_jit_cache_hits >= 1, and shadow parity!)
    rc_bl, out_bl, err_bl = compile_lean_mod(
        sysroot / "bin", t2_mods, "T2BenchLoopLib", BENCH_LOOP_LIB_SRC, work_lp
    )
    assert rc_bl == 0, f"T2BenchLoopLib compile failed:\n{out_bl}\n{err_bl}"

    pos_src = """import LeanQbe.T.Examples.LeanKernel.Accel.WpTrigger
import LeanQbe.T.Examples.LeanKernel.Accel.Cert
import T2BenchLoopLib

open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.Cert

theorem t2_progCopyXor_safe :
    CallSafeWithin (encodeMod0 progCopyXor) sampleInBuf 8 (2 ^ 6) :=
  rfl

theorem t2_progCopyXor_wp :
    runSafeLqb0Wp (encodeMod0 progCopyXor) sampleInBuf 8 (2 ^ 6) t2_progCopyXor_safe =
      .ok (4, sampleOutBuf) :=
  rfl

private def exp2 : Nat := loopStepSpec 2 0x12345678
private def exp5 : Nat := loopStepSpec 5 0x12345678

theorem t2_loop2_safe :
    CallSafeWithin benchLoopProg (encodeBytesNat (le8Bytes 2)) 0 (6 * 2 + 8) :=
  benchLoop_safe (encodeBytesNat (le8Bytes 2)) 2 rfl rfl (by decide)

theorem t2_loop5_safe :
    CallSafeWithin benchLoopProg (encodeBytesNat (le8Bytes 5)) 0 (6 * 5 + 8) :=
  benchLoop_safe (encodeBytesNat (le8Bytes 5)) 5 rfl rfl (by decide)

theorem t2_loop2_wp :
    runSafeLqb0Wp benchLoopProg (encodeBytesNat (le8Bytes 2)) 0 (6 * 2 + 8) t2_loop2_safe =
      .ok (exp2, encodeBytesNat (le8Bytes exp2)) :=
  rfl

theorem t2_loop5_wp :
    runSafeLqb0Wp benchLoopProg (encodeBytesNat (le8Bytes 5)) 0 (6 * 5 + 8) t2_loop5_safe =
      .ok (exp5, encodeBytesNat (le8Bytes exp5)) :=
  rfl
"""
    rc_p5, out_p5, err_p5 = compile_lean_mod(sysroot / "bin", t2_mods, "T2PositiveWp", pos_src, work_lp)
    assert rc_p5 == 0, f"T2PositiveWp compile failed:\n{out_p5}\n{err_p5}"

    # Verify #assert_std3 on benchLoop_safe and t2_progCopyXor_safe
    proc_std3 = subprocess.run(
        [str(sysroot / "bin" / "lean"), "--stdin"],
        cwd=REPO_ROOT,
        env={**os.environ, "LEAN_PATH": work_lp, "LEAN_NUM_THREADS": "4"},
        input=(
            "import LeanQbe.T.Native.Std3Guard\n"
            "import T2PositiveWp\n"
            "#assert_std3 benchLoop_safe\n"
            "#assert_std3 t2_progCopyXor_safe\n"
            "#assert_std3 t2_loop2_safe\n"
            "#assert_std3 t2_loop5_safe\n"
        ),
        capture_output=True,
        text=True,
        timeout=60,
    )
    assert proc_std3.returncode == 0, f"#assert_std3 failed on T2PositiveWp:\n{proc_std3.stdout}\n{proc_std3.stderr}"

    rc_s5, _, err_s5, dt_s5, st_s5 = run_leanchecker(swap_tc / "bin" / "leanchecker", "T2PositiveWp", work_lp)
    rc_s5sh, _, err_s5sh, dt_s5sh, st_s5sh = run_leanchecker(shadow_tc / "bin" / "leanchecker", "T2PositiveWp", work_lp)
    assert (
        rc_s5 == 0
        and st_s5.get("wp_jit_hits", 0) >= 3
        and st_s5.get("wp_jit_cache_hits", 0) >= 1
        and st_s5.get("wp_jit_rejects", 0) == 0
    ), f"T2-5 swap positive failed! rc={rc_s5} stats={st_s5}\n{err_s5}"
    assert (
        rc_s5sh == 0
        and st_s5sh.get("wp_shadow_matches", 0) >= 3
        and st_s5sh.get("wp_jit_rejects", 0) == 0
    ), f"T2-5 shadow parity failed! rc={rc_s5sh} stats={st_s5sh}\n{err_s5sh}"
    results.append({
        "name": "T2-5_wp_positive_progCopyXor_and_loop_shadow_parity",
        "pass": True,
        "detail": (
            f"swap rc={rc_s5} wp_jit_hits={st_s5['wp_jit_hits']} cache_hits={st_s5['wp_jit_cache_hits']} "
            f"wp_jit_us={st_s5['wp_jit_us']} ({dt_s5:.2f}s); "
            f"shadow wp_shadow_matches={st_s5sh['wp_shadow_matches']} ({dt_s5sh:.2f}s); #assert_std3 OK"
        ),
    })

    # T2-6: Live Wall-Clock Compute Benchmark (Upstream leanchecker vs Stage T1 CoreVM vs Stage T2 Mode-V JIT)
    def build_loop_bench(tag: str, k: int, use_wp: bool) -> str:
        mod_name = f"T2Bench_{'wp' if use_wp else 'vm'}_{tag}"
        rc_exp = _bench_loop_expected(k)
        out_exp = _enc_u64_nat(rc_exp)
        in_nat = _enc_u64_nat(k)
        fuel = 6 * k + 8
        if use_wp:
            stub_body = (
                f"import T2BenchLoopLib\n"
                f"open LeanQbe.T.Examples.LeanKernel.Accel\n"
                f"def benchIn_{mod_name} : Nat := {in_nat}\n"
                f"theorem benchSafe_{mod_name} : CallSafeWithin benchLoopProg benchIn_{mod_name} 0 {fuel} :=\n"
                f"  benchLoop_safe benchIn_{mod_name} {k} rfl rfl (by decide)\n"
            )
            lhs_code = f"""
  let lhs := Expr.app (Expr.app (Expr.app (Expr.app (Expr.app
    (Expr.const ``runSafeLqb0Wp [])
    (Expr.const `benchLoopProg []))
    (Expr.const `benchIn_{mod_name} []))
    (Expr.lit (.natVal 0)))
    (Expr.lit (.natVal {fuel})))
    (Expr.const `benchSafe_{mod_name} [])
"""
        else:
            stub_body = (
                f"import T2BenchLoopLib\n"
                f"open LeanQbe.T.Examples.LeanKernel.Accel\n"
                f"def benchIn_{mod_name} : Nat := {in_nat}\n"
            )
            lhs_code = f"""
  let lhs := Expr.app (Expr.app (Expr.app (Expr.app
    (Expr.const ``runSafeLqb0 [])
    (Expr.const `benchLoopProg []))
    (Expr.const `benchIn_{mod_name} []))
    (Expr.lit (.natVal 0)))
    (Expr.lit (.natVal {fuel}))
"""
        decl_code = (
            lhs_code
            + f"""
  let resTy := Expr.app (Expr.const ``Res [])
    (Expr.app (Expr.app (Expr.const ``Prod [Level.zero, Level.zero]) (Expr.const `Nat [])) (Expr.const `Nat []))
  let pm := Expr.app (Expr.app (Expr.app (Expr.app
    (Expr.const ``Prod.mk [Level.zero, Level.zero]) (Expr.const `Nat [])) (Expr.const `Nat []))
    (Expr.lit (.natVal {rc_exp}))) (Expr.lit (.natVal {out_exp}))
  let rhs := Expr.app (Expr.app (Expr.const ``Res.ok [])
    (Expr.app (Expr.app (Expr.const ``Prod [Level.zero, Level.zero]) (Expr.const `Nat [])) (Expr.const `Nat []))) pm
  let ty := Expr.app (Expr.app (Expr.app (Expr.const ``Eq [Level.succ Level.zero]) resTy) lhs) rhs
  let pf := Expr.app (Expr.app (Expr.const ``Eq.refl [Level.succ Level.zero]) resTy) lhs
  let thm : ConstantInfo := .thmInfo {{
    name := `bench_thm_{mod_name}, levelParams := [], type := ty, value := pf, all := [`bench_thm_{mod_name}]
  }}
"""
        )
        _forge_wp_olean(
            sysroot,
            t2_mods,
            t2_build,
            mod_name,
            work_lp,
            stub_body,
            "import Lean\nimport T2BenchLoopLib\nopen LeanQbe.T.Examples.LeanKernel.Accel",
            decl_code,
        )
        return mod_name

    bench_configs = [
        ("1k", 1_000, True, 90),
        ("50k", 50_000, True, 15),
        ("10m", 10_000_000, False, 0),
    ]
    for tag, k, run_up, up_timeout in bench_configs:
        vm_mod = build_loop_bench(tag, k, False)
        wp_mod = build_loop_bench(tag, k, True)

        up_str = "infeasible (est. days)"
        up_wall_s: float | None = None
        if run_up:
            try:
                rc_up, _, err_up, dt_up, _ = run_leanchecker(
                    vanilla_tc / "bin" / "leanchecker", wp_mod, work_lp, swap_report=False, timeout=up_timeout
                )
                assert rc_up == 0, f"Upstream bench {tag} failed rc={rc_up}:\n{err_up}"
                up_wall_s = round(dt_up, 3)
                up_str = f"{dt_up:.3f}s"
            except subprocess.TimeoutExpired:
                up_str = f"TIMEOUT (>{up_timeout}s)"

        rc_vm, _, err_vm, dt_vm, st_vm = run_leanchecker(
            swap_tc / "bin" / "leanchecker", vm_mod, work_lp, timeout=180
        )
        assert rc_vm == 0 and st_vm.get("hook_hits", 0) == 1 and st_vm.get("hook_rejects", 0) == 0, (
            f"Bench {tag} CoreVM failed! rc={rc_vm} stats={st_vm}\n{err_vm}"
        )

        rc_wp, _, err_wp, dt_wp, st_wp = run_leanchecker(
            swap_tc / "bin" / "leanchecker", wp_mod, work_lp, timeout=180
        )
        assert rc_wp == 0 and st_wp.get("wp_jit_hits", 0) == 1 and st_wp.get("wp_jit_rejects", 0) == 0, (
            f"Bench {tag} Mode-V JIT failed! rc={rc_wp} stats={st_wp}\n{err_wp}"
        )

        if k <= 50_000:
            assert st_wp["wp_jit_us"] < 1000, (
                f"Expected sub-millisecond Mode-V JIT execution on k={k}, got {st_wp['wp_jit_us']}us"
            )
        if up_wall_s is not None:
            assert dt_wp < up_wall_s, f"Mode-V JIT ({dt_wp:.3f}s) not faster than upstream ({up_wall_s:.3f}s)"
        if k >= 10_000_000:
            assert st_wp["wp_jit_us"] * 10 < st_vm["corevm_us"], (
                f"Expected >10x Mode-V JIT exec speedup over CoreVM on k={k}: "
                f"jit={st_wp['wp_jit_us']}us vs vm={st_vm['corevm_us']}us"
            )

        exec_speedup = round(st_vm["corevm_us"] / max(st_wp["wp_jit_us"], 1), 1)
        bench_rows.append({
            "tag": tag,
            "iters": k,
            "lqb0_ops": 6 * k + 8,
            "upstream": up_str,
            "corevm_wall_s": round(dt_vm, 3),
            "corevm_us": st_vm["corevm_us"],
            "wp_jit_wall_s": round(dt_wp, 3),
            "wp_jit_us": st_wp["wp_jit_us"],
            "jit_vs_vm_exec_x": exec_speedup,
        })

    b1k, b50k, b10m = bench_rows[0], bench_rows[1], bench_rows[2]
    results.append({
        "name": "T2-6_wp_live_compute_benchmark",
        "pass": True,
        "detail": (
            f"1k: up={b1k['upstream']} vm={b1k['corevm_wall_s']}s ({b1k['corevm_us']}us) "
            f"jit={b1k['wp_jit_wall_s']}s ({b1k['wp_jit_us']}us); "
            f"50k: up={b50k['upstream']} vm={b50k['corevm_wall_s']}s ({b50k['corevm_us']}us) "
            f"jit={b50k['wp_jit_wall_s']}s ({b50k['wp_jit_us']}us, sub-ms); "
            f"10M: vm={b10m['corevm_wall_s']}s ({b10m['corevm_us']/1000:.1f}ms) "
            f"jit={b10m['wp_jit_wall_s']}s ({b10m['wp_jit_us']/1000:.1f}ms, {b10m['jit_vs_vm_exec_x']}x exec)"
        ),
    })

    return results, bench_rows


def write_markdown_report(
    out_path: pathlib.Path,
    smoke_ms: float,
    t0_res: list[dict[str, Any]],
    t1_res: list[dict[str, Any]],
    t2_res: list[dict[str, Any]],
    t2_bench: list[dict[str, Any]],
    t3_replay: list[dict[str, Any]] | None = None,
    t3_mode_v: dict[str, Any] | None = None,
    t3_neg: dict[str, Any] | None = None,
) -> None:
    lines = [
        "# LeanKernel Stage T0 + T1 + T2 + T3 Swapped-Toolchain Report",
        "",
        f"- Smoke gate (`build_swapped_toolchain.sh --mode smoke`): **PASS** ({smoke_ms:.2f}s)",
        "",
        "## Stage T0 — Hostile Kernel Rejection Gate",
        "",
        "| Check | Status | Detail |",
        "| --- | --- | --- |",
    ]
    for r in t0_res:
        lines.append(f"| `{r['name']}` | {'PASS' if r['pass'] else 'FAIL'} | {r['detail']} |")
    lines.extend([
        "",
        "## Stage T1 — Positive Replay & Differential Matrix (`CoreVM`)",
        "",
        "| Case | Mode | Fresh | Time (s) | `add_decl` | `hook_hits` | `hook_rejects` | `shadow_matches` | Notes |",
        "| --- | --- | --- | --- | --- | --- | --- | --- | --- |",
    ])
    for r in t1_res:
        st = r["stats"]
        note = f"baseline {r['baseline_s']}s ({r['speedup']}x)" if "baseline_s" in r else r.get("module", "")
        lines.append(
            f"| `{r['name']}` | `{r['mode']}` | `{r['fresh']}` | {r['time_s']} | "
            f"{st.get('add_decl', 0)} | {st.get('hook_hits', 0)} | "
            f"{st.get('hook_rejects', 0)} | {st.get('shadow_matches', 0)} | {note} |"
        )
    lines.extend([
        "",
        "## Stage T2 — Mode-V Zero-SFI Native JIT & Proof-Gated `runSafeLqb0Wp`",
        "",
        "| Check | Status | Detail |",
        "| --- | --- | --- |",
    ])
    for r in t2_res:
        lines.append(f"| `{r['name']}` | {'PASS' if r['pass'] else 'FAIL'} | {r['detail']} |")
    lines.extend([
        "",
        "### Stage T2 Live Compute Benchmark (`benchLoopMod` with Closed `<= std3` `CallSafeWithin` Proof)",
        "",
        "| Workload | `LQB0` Ops | Upstream `leanchecker` | Stage T1 `CoreVM` (wall / `eval_ro`) | Stage T2 Mode-V JIT (wall / native exec) | Mode-V JIT vs CoreVM |",
        "| --- | --- | --- | --- | --- | --- |",
    ])
    for b in t2_bench:
        lines.append(
            f"| `{b['tag']}` ({b['iters']:,} iters) | {b['lqb0_ops']:,} | {b['upstream']} | "
            f"{b['corevm_wall_s']}s / {b['corevm_us'] / 1000:.3f} ms | "
            f"{b['wp_jit_wall_s']}s / {b['wp_jit_us'] / 1000:.3f} ms ({b['wp_jit_us']} µs) | "
            f"**{b['jit_vs_vm_exec_x']}x** |"
        )
    lines.extend([
        "",
        "> Note: `eval_ro` includes `lk_hook_eval_ro`'s fixed ~12 ms `EnvPinned` scan per call, so steady-state compute throughput is best measured at `10m` (where `EnvPinned` is <0.5% of `eval_ro`). Wall-clock times include full `leanchecker` `.olean` loading (~2.5–3.0 s).",
    ])
    if t3_replay is not None and t3_mode_v is not None:
        total_decls = sum(r["decls"] for r in t3_replay)
        total_cinfos = sum(r["cinfo_checked"] for r in t3_replay)
        lines.extend([
            "",
            "## Stage T3 — Full Verified LeanQbe ELF64 Kernel (`full-shadow` + `full-swap`, Zero `PrintC`)",
            "",
            f"- Total declarations verified across real `Init` + `Std` + `Lean` + `LeanQbe` libraries: **{total_decls:,} decls** (**{total_cinfos:,} `ConstantInfo`s**, **0 mismatches**, **0 live-object leaks**, **0 upstream `type_checker` calls** in `full-swap`).",
            "",
            "| Case | Module | Fresh | Decls | `ConstantInfo`s | `full-shadow` (s) | `full-swap` (s) | Mismatches | Upstream TC Calls (`full-swap`) |",
            "| --- | --- | --- | --- | --- | --- | --- | --- | --- |",
        ])
        for r in t3_replay:
            lines.append(
                f"| `{r['name']}` | `{r['module']}` | `{r['fresh']}` | {r['decls']:,} | "
                f"{r['cinfo_checked']:,} | {r['shadow_s']} | {r['swap_s']} | {r['mismatches']} | "
                f"{r['up_tc_calls']} |"
            )
        lines.extend([
            "",
            "### Stage T3-8 — Full Verified ELF64 Kernel + Mode-V Zero-SFI Native Execution (`--mode full-swap`)",
            "",
            f"- `{t3_mode_v['name']}`: **{'PASS' if t3_mode_v['pass'] else 'FAIL'}** — {t3_mode_v['detail']}",
        ])
        if t3_neg is not None:
            lines.extend([
                "",
                "### Stage T3-9 — Negative / Rejection Differential Parity (`full-shadow` + `full-swap`)",
                "",
                f"- `{t3_neg['name']}`: **{'PASS' if t3_neg['pass'] else 'FAIL'}** — {t3_neg['detail']}",
            ])
    out_path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument(
        "--report",
        default=str(REPO_ROOT / "test" / "lean_kernel" / "STAGE_T0_T1_REPORT.md"),
        help="Markdown report output path",
    )
    ap.add_argument("--json-out", default="", help="Optional JSON summary output path")
    args = ap.parse_args()

    sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
    import stage_t3_matrix  # noqa: E402

    sysroot = resolve_sysroot()
    base_lean_path = f"{REPO_ROOT / '.lake' / 'build' / 'lib' / 'lean'}:{sysroot / 'lib' / 'lean'}"

    # 0. Smoke check
    print("== [0/5] Running build_swapped_toolchain.sh --mode smoke ==", flush=True)
    rc_sm, out_sm, err_sm, dt_sm = run_cmd(
        ["bash", str(BUILD_SWAP_SH), "--mode", "smoke"], cwd=REPO_ROOT, timeout=240
    )
    if rc_sm != 0:
        sys.stderr.write(f"smoke failed (rc={rc_sm}):\n{out_sm}\n{err_sm}\n")
        return 1
    print(f"  smoke PASS ({dt_sm:.2f}s): {out_sm.strip().splitlines()[-1]}", flush=True)

    with tempfile.TemporaryDirectory(prefix="lk_matrix_") as td:
        tmp = pathlib.Path(td)
        vanilla_tc = tmp / "vanilla_tc"
        swap_tc = tmp / "swap_tc"
        shadow_tc = tmp / "shadow_tc"
        full_shadow_tc = tmp / "full_shadow_tc"
        full_swap_tc = tmp / "full_swap_tc"

        print("== [1/5] Building vanilla, swap, shadow, full-shadow, & full-swap toolchains ==", flush=True)
        rc_v, out_v, err_v, dt_v = run_cmd(
            ["bash", str(BUILD_SWAP_SH), "--mode", "swap", "--no-default-shim", "--wrap-syms", "", "--out-dir", str(vanilla_tc)],
            cwd=REPO_ROOT, timeout=240,
        )
        if rc_v != 0:
            sys.stderr.write(f"build vanilla failed:\n{out_v}\n{err_v}\n")
            return 1
        print(f"  vanilla baseline built in {dt_v:.2f}s -> {vanilla_tc}", flush=True)
        for mode, dest in [("swap", swap_tc), ("shadow", shadow_tc)]:
            rc_b, out_b, err_b, dt_b = run_cmd(
                ["bash", str(BUILD_SWAP_SH), "--mode", mode, "--out-dir", str(dest)],
                cwd=REPO_ROOT,
                timeout=240,
            )
            if rc_b != 0:
                sys.stderr.write(f"build {mode} failed:\n{out_b}\n{err_b}\n")
                return 1
            wdir = dest / ".work"
            for obj_name in ("lk_wp_hook.o", "jit_wp_emit.o"):
                obj_p = wdir / obj_name
                assert obj_p.is_file() and obj_p.read_bytes()[:4] == b"\x7fELF", (
                    f"Missing or invalid LeanQbe ELF64 object {obj_p}"
                )
            assert not (wdir / "lk_hook.c").exists() and not (wdir / "lk_hook.o").exists(), (
                f"Legacy PrintC lk_hook.c/.o unexpectedly present in {wdir}"
            )
            print(f"  {mode} built in {dt_b:.2f}s -> {dest} (ELF64: lk_wp_hook.o + jit_wp_emit.o)", flush=True)

        for mode, dest in [("full-shadow", full_shadow_tc), ("full-swap", full_swap_tc)]:
            rc_b, out_b, err_b, dt_b = run_cmd(
                ["bash", str(BUILD_SWAP_SH), "--mode", mode, "--out-dir", str(dest)],
                cwd=REPO_ROOT,
                timeout=360,
            )
            if rc_b != 0:
                sys.stderr.write(f"build {mode} failed:\n{out_b}\n{err_b}\n")
                return 1
            wdir = dest / ".work"
            fk_objs = ("lk_rt_core_env.o", "lk_tc_engine.o", "lk_add_decl_ind.o", "lk_wp_hook.o", "jit_wp_emit.o")
            for obj_name in fk_objs:
                obj_p = wdir / obj_name
                assert obj_p.is_file() and obj_p.read_bytes()[:4] == b"\x7fELF", (
                    f"Missing or invalid LeanQbe ELF64 object {obj_p}"
                )
            print(f"  {mode} built in {dt_b:.2f}s -> {dest} (5 verified ELF64 .o objects)", flush=True)

        print("== [2/5] Running Stage T0 Hostile Gate ==", flush=True)
        t0_res = run_stage_t0(sysroot, swap_tc, shadow_tc, tmp, base_lean_path)
        for r in t0_res:
            print(f"  [PASS] {r['name']}: {r['detail']}", flush=True)

        print("== [3/5] Running Stage T1 Positive Replay Matrix ==", flush=True)
        t1_res = run_stage_t1(sysroot, vanilla_tc, swap_tc, shadow_tc, tmp, base_lean_path)
        for r in t1_res:
            print(f"  [PASS] {r['name']}: time={r['time_s']}s stats={r['stats']}", flush=True)

        print("== [4/5] Running Stage T2 Mode-V Zero-SFI Native JIT Matrix ==", flush=True)
        t2_res, t2_bench = run_stage_t2(sysroot, vanilla_tc, swap_tc, shadow_tc, tmp, base_lean_path)
        for r in t2_res:
            print(f"  [PASS] {r['name']}: {r['detail']}", flush=True)

        print("== [5/5] Running Stage T3 Full Verified ELF64 Kernel Shadow, Swap, Mode-V & Negative Parity ==", flush=True)
        t3_replay, t3_mode_v, t3_neg = stage_t3_matrix.run_stage_t3(
            sysroot, full_shadow_tc, full_swap_tc, tmp, tmp / "stage_t2_mods",
            base_lean_path, run_leanchecker, compile_lean_mod, parse_stats, resolve_cc,
        )
        for r in t3_replay:
            print(
                f"  [PASS] {r['name']}: decls={r['decls']} cinfos={r['cinfo_checked']} "
                f"shadow={r['shadow_s']}s swap={r['swap_s']}s mismatches=0 up_tc={r['up_tc_calls']}",
                flush=True,
            )
        print(f"  [PASS] {t3_mode_v['name']}: {t3_mode_v['detail']}", flush=True)
        print(f"  [PASS] {t3_neg['name']}: {t3_neg['detail']}", flush=True)

    write_markdown_report(
        pathlib.Path(args.report), dt_sm, t0_res, t1_res, t2_res, t2_bench, t3_replay, t3_mode_v, t3_neg
    )
    if args.json_out:
        pathlib.Path(args.json_out).write_text(
            json.dumps(
                {
                    "smoke_s": dt_sm,
                    "stage_t0": t0_res,
                    "stage_t1": t1_res,
                    "stage_t2": t2_res,
                    "stage_t2_bench": t2_bench,
                    "stage_t3_replay": t3_replay,
                    "stage_t3_mode_v": t3_mode_v,
                    "stage_t3_negative": t3_neg,
                },
                indent=2,
            ),
            encoding="utf-8",
        )
    print(f"== ALL STAGE T0 + T1 + T2 + T3 CHECKS PASSED -> {args.report} ==", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
