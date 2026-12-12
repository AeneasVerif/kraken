#!/usr/bin/env python3
"""Stage T0 (hostile gate) + Stage T1 (positive replay) verification matrix
for the swapped Lean 4.37.0 kernel (`test/lean_kernel/build_swapped_toolchain.sh`).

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
    rc_pa, _, _, dt_pa, _ = run_leanchecker(
        sysroot / "bin" / "leanchecker-paranoid", "HostileBadRfl", work_lp, swap_report=False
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
            str(swap_work / "lk_hook.o"),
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
        sysroot / "bin" / "leanchecker", "LeanQbeTest.T.LkS1HookTest", base_lean_path,
        fresh=False, swap_report=False, timeout=240
    )
    assert rc_w0 == 0, f"Warmup upstream LkS1HookTest failed: {err_w0}"
    up_times: list[float] = []
    sw_times: list[float] = []
    st_sw: dict[str, int] = {}
    for rep_i in range(3):
        if rep_i % 2 == 0:
            rc_up, _, err_up, dt_up, _ = run_leanchecker(
                sysroot / "bin" / "leanchecker", "LeanQbeTest.T.LkS1HookTest", base_lean_path,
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
                sysroot / "bin" / "leanchecker", "LeanQbeTest.T.LkS1HookTest", base_lean_path,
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


def write_markdown_report(
    out_path: pathlib.Path,
    smoke_ms: float,
    t0_res: list[dict[str, Any]],
    t1_res: list[dict[str, Any]],
) -> None:
    lines = [
        "# LeanKernel Stage T0 + T1 Swapped-Toolchain Report",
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
        "## Stage T1 — Positive Replay & Differential Matrix",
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

    sysroot = resolve_sysroot()
    base_lean_path = f"{REPO_ROOT / '.lake' / 'build' / 'lib' / 'lean'}:{sysroot / 'lib' / 'lean'}"

    # 0. Smoke check
    print("== [0/3] Running build_swapped_toolchain.sh --mode smoke ==", flush=True)
    rc_sm, out_sm, err_sm, dt_sm = run_cmd(
        ["bash", str(BUILD_SWAP_SH), "--mode", "smoke"], cwd=REPO_ROOT, timeout=240
    )
    if rc_sm != 0:
        sys.stderr.write(f"smoke failed (rc={rc_sm}):\n{out_sm}\n{err_sm}\n")
        return 1
    print(f"  smoke PASS ({dt_sm:.2f}s): {out_sm.strip().splitlines()[-1]}", flush=True)

    with tempfile.TemporaryDirectory(prefix="lk_matrix_") as td:
        tmp = pathlib.Path(td)
        swap_tc = tmp / "swap_tc"
        shadow_tc = tmp / "shadow_tc"

        print("== [1/3] Building swap & shadow toolchains ==", flush=True)
        for mode, dest in [("swap", swap_tc), ("shadow", shadow_tc)]:
            rc_b, out_b, err_b, dt_b = run_cmd(
                ["bash", str(BUILD_SWAP_SH), "--mode", mode, "--out-dir", str(dest)],
                cwd=REPO_ROOT,
                timeout=240,
            )
            if rc_b != 0:
                sys.stderr.write(f"build {mode} failed:\n{out_b}\n{err_b}\n")
                return 1
            print(f"  {mode} built in {dt_b:.2f}s -> {dest}", flush=True)

        print("== [2/3] Running Stage T0 Hostile Gate ==", flush=True)
        t0_res = run_stage_t0(sysroot, swap_tc, shadow_tc, tmp, base_lean_path)
        for r in t0_res:
            print(f"  [PASS] {r['name']}: {r['detail']}", flush=True)

        print("== [3/3] Running Stage T1 Positive Replay Matrix ==", flush=True)
        t1_res = run_stage_t1(sysroot, swap_tc, shadow_tc, tmp, base_lean_path)
        for r in t1_res:
            print(
                f"  [PASS] {r['name']}: time={r['time_s']}s stats={r['stats']}",
                flush=True,
            )

    write_markdown_report(pathlib.Path(args.report), dt_sm, t0_res, t1_res)
    if args.json_out:
        pathlib.Path(args.json_out).write_text(
            json.dumps({"smoke_s": dt_sm, "stage_t0": t0_res, "stage_t1": t1_res}, indent=2),
            encoding="utf-8",
        )
    print(f"== ALL STAGE T0 + T1 CHECKS PASSED -> {args.report} ==", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
