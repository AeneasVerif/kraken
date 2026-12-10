#!/usr/bin/env python3
"""Multi-Lane Sundance Benchmark Runner & 4-Stage Proof-Overhead Harness (`SUN-ROAD-8`).

Builds and drives:
  - `sun_qbe_x64`   : `sundanceSolverMod` compiled to native `x86_64` via `LeanQbe` (`toATTAligned`)
  - `sun_c0_x64`    : `sundanceSolverMod` compiled via `PrintC` -> `clang -O3 -fwrapv`
  - `sun_qbe_arm64` : `sundanceSolverMod` compiled to native `aarch64` via `LeanQbe` (`toAsmAligned`)
  - `sun_c0_arm64`  : `sundanceSolverMod` compiled via `PrintC` -> `aarch64-clang -O3`
  - `sun_chk_qbe`   : standalone `checkCoreExtMod` (`292` fns, `<= std3`, or `--checker legacy` `sundanceCheckModule`) compiled via `LeanQbe`
  - `sun_chk_c0`    : standalone `checkCoreExtMod` (`<= std3`, or `--checker legacy`) compiled via `clang -O3`
  - `sun_chk_fi`    : standalone verified `Verified6` (`FastInterp` `Pack64VM`, `<= std3`)
  - Optional external SMT solvers (`z3`, `cvc5`, `bitwuzla`) when installed

Measures the exact **4-stage proof-emission & certificate-checking breakdown** per UNSAT instance
using in-process `CLOCK_MONOTONIC` nanosecond timers with `PROT_NONE` guard-paged arenas and ABBA
interleaved sub-millisecond sampling:
  1. `solve_only_ms`      (raw solver without proof emission or checking)
  2. `solve_emit_ms`      (solver with `CPCP` proof emission enabled, prior to checking)
  3. `check_ms`           (`cpc_check_sundance_core_bytes` / legacy `sundance_check_bytes`
                           standalone verification across `sun_chk_qbe`, `sun_chk_c0`, `sun_chk_fi`)
  4. `total_certified_ms` (`solve_emit_ms + check_ms`)

Emits canonical `sundance_bench_v1` JSONL, runs `analyze_sundance_bench.py` (0-contradiction audit +
Markdown/JSON report), and renders `< 40 KB` survival SVGs via `plot_sundance_survival.py`.

Pure Python 3 stdlib only; never modifies repository source files.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import datetime
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import statistics
import struct
import subprocess
import sys
import tempfile
import time
from typing import Any, Sequence

sys.dont_write_bytecode = True

THIS_DIR = Path(__file__).resolve().parent
ROOT = THIS_DIR.parents[1]
for _p in (
    str(THIS_DIR),
    str(ROOT / "scripts/perf"),
    str(ROOT / "scripts/sundance"),
    str(ROOT / "test/common"),
):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import analyze_sundance_bench as asb  # noqa: E402
import asm_census as ac  # noqa: E402
import curate_smtlib  # noqa: E402
import diff_oracle  # noqa: E402
import link_native  # noqa: E402
import plot_sundance_survival as pss  # noqa: E402

DEFAULT_BUILD_CACHE = Path(
    os.environ.get("SUNDANCE_BENCH_CACHE") or "/tmp/sundance_multilane_cache_v1"
)
DEFAULT_WORK_MB = 16
DEFAULT_OUT_KB = 1024

STEP_OP_SUBCERT_NAMES: dict[int, str] = {
    0x0082: "subCc",
    0x0083: "subLrat",
    0x0084: "subLfk",
    0x0085: "subBvp",
    0x0087: "subLia",
    0x0088: "subArt",
}


def decode_cpcp_subcert_kinds(cert_bytes: bytes) -> tuple[int, list[str]]:
    """Parse a binary `CPCP` certificate header & step table to extract `(n_steps, subcert_kinds)`."""
    if len(cert_bytes) < 64:
        return 0, []
    magic, ver, nsx, nsyx, nnx, npx, nlx, n_steps, step_words = struct.unpack_from(
        "<9I", cert_bytes, 0
    )
    if magic != 0x50435043 or ver != 1:
        return 0, []
    pool_aligned = ((npx * 4) + 7) & ~7
    step_off = 64 + nsx * 16 + nsyx * 16 + nnx * 16 + pool_aligned + nlx * 8
    if step_off + step_words * 4 > len(cert_bytes):
        return int(n_steps), []

    kinds: list[str] = []
    pos = 0
    for _ in range(n_steps):
        if pos + 4 > step_words:
            break
        w0, _concl, np_cnt, na_cnt = struct.unpack_from("<4I", cert_bytes, step_off + pos * 4)
        opc = w0 & 0xFFFF
        flags = w0 >> 16
        tag: str | None = None
        if opc == 0x0084:
            tag = "subOrd" if flags == 1 else "subLfk"
        elif opc in STEP_OP_SUBCERT_NAMES:
            tag = STEP_OP_SUBCERT_NAMES[opc]
        elif 0x00C0 <= opc <= 0x00C2:
            tag = "quant"
        elif 0x00D0 <= opc <= 0x00D8:
            tag = "dt"
        if tag and tag not in kinds:
            kinds.append(tag)
        pos += 4 + np_cnt + na_cnt
    return int(n_steps), kinds


NUM_SHARDS = 16


def _build_prod_emitter_lean_source(arch: str = "x86_64", checker: str = "checkcore") -> str:
    """Per-ISA Lean emitter for sharded `sundanceSolverMod` and unified `checkCoreExtMod` (or legacy `sundanceCheckModule`)."""
    if checker not in ("checkcore", "legacy"):
        raise ValueError(f"Unsupported checker '{checker}' (expected checkcore|legacy)")
    if arch == "aarch64":
        isa_imp = "import LeanQbe.T.Arm64.Isa\nimport LeanQbe.T.Arm64.PrintAlign"
        compile_one = """private def fastMegaCfg : OptConfig :=
  { enableEarly := false, enableLate := true, dceP := false, dcePRounds := 0,
    ifOpt := false, simplifyGroup := true, peel := false, zeroPeel := false,
    divConst := false, memLoad := false, loadGather := false, assumeBits := false,
    assumeElim := false, deadLoadElim := false, copyWiden := false, addrRange := false,
    gvn := false, licm := false, loopRotate := false, pathCond := false,
    condThread := false, tailDup := false, mergeRets := false }
private def rawArmIsa : Isa := { Arm64.armIsa with postPair? := none }
private def compileOneAsm (f : Fn) : Except String String :=
  let cLen := (PrintC.ppFn (fun s => s) f).utf8ByteSize
  let res := if cLen > 25000 then
    let ff := Driver.toFlatFn f
    let mf := midStageFlatWithCfg fastMegaCfg Arm64.armLegalTarget [] (earlyOptFlatWith fastMegaCfg ff)
    let h := Spill.hints rawArmIsa mf.toFn [] Spill.Cfg.legacy
    Rega.lowerFlatFn rawArmIsa h (TFlat.ext mf.body) mf
  else
    Driver.compileFnFlatWith {} Arm64.armIsa Arm64.armLegalTarget f
  match res with
  | .ok code =>
    let body := if cLen > 25000 then
      ".p2align 2\\n" ++ Arm64.toAsmWithAlign none code (some Arm64.entryAlignDirective)
    else
      ".p2align 2\\n" ++ Arm64.toAsmAligned code
    .ok (".globl " ++ f.name ++ "\\n" ++ body ++ "\\n")
  | .error e => .error s!"{f.name}: {e}" """
        arch_tag = "aarch64"
    else:
        isa_imp = "import LeanQbe.T.Amd64.Isa\nimport LeanQbe.T.Amd64.PrintATTAlign"
        compile_one = """private def fastMegaCfg : OptConfig :=
  { enableEarly := false, enableLate := true, dceP := false, dcePRounds := 0,
    ifOpt := false, simplifyGroup := true, peel := false, zeroPeel := false,
    divConst := false, memLoad := false, loadGather := false, assumeBits := false,
    assumeElim := false, deadLoadElim := false, copyWiden := false, addrRange := false,
    gvn := false, licm := false, loopRotate := false, pathCond := false,
    condThread := false, tailDup := false, mergeRets := false }
private def rawX64Isa : Isa := { Amd64.x64Isa with postPair? := none }
private def compileOneAsm (f : Fn) : Except String String :=
  let cLen := (PrintC.ppFn (fun s => s) f).utf8ByteSize
  let res := if cLen > 25000 then
    let ff := Driver.toFlatFn f
    let mf := midStageFlatWithCfg fastMegaCfg Amd64.x64LegalTarget [] (earlyOptFlatWith fastMegaCfg ff)
    let h := Spill.hints rawX64Isa mf.toFn [] Spill.Cfg.legacy
    Rega.lowerFlatFn rawX64Isa h (TFlat.ext mf.body) mf
  else
    Driver.compileFnFlatWith {} Amd64.x64Isa Amd64.x64LegalTarget f
  match res with
  | .ok code =>
    let body := if cLen > 25000 then
      Amd64.toATTWithAlign none code (some Amd64.entryAlignDirective) none
    else
      Amd64.toATTAligned code
    .ok (".globl " ++ f.name ++ "\\n" ++ body ++ "\\n")
  | .error e => .error s!"{f.name}: {e}" """
        arch_tag = "x86_64"

    pinned_roots = (
        "sundance_solve_smt2_bytes",
        "sundance_solve_and_check",
        "sundance_certify_scpr_bytes",
        "sundance_validate_model_bytes",
        ("cpc_check_sundance_core_bytes" if checker == "checkcore" else "sundance_check_bytes"),
        "sundance_frontend_query_bytes",
        "kissat_solve_bytes",
        "sundance_prop_close_frontend",
        "sundance_bv_can_route_prob",
        "sundance_bvpoly_try_emit",
        "sundance_bv_lower_prob",
        "bv_solve_bytes",
        "sundance__drv__drv_solve_bv_prob_to_scpr",
        "sundance_cdclt_init",
        "sundance_cdclt_load_prob_bytes",
        "sundance_cdclt_solve",
        "sundance_cdclt_solve_fe_bytes",
        "sundance_lira_solve_smt2",
        "sundance_lira_solve_cpcp",
    )
    pinned_lit = ", ".join(f'"{s}"' for s in pinned_roots)
    extra_imp = (
        "\nimport LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia"
        if checker == "checkcore"
        else ""
    )
    extra_open = (
        "\nopen LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia (checkCoreExtMod)"
        if checker == "checkcore"
        else ""
    )
    solver_shim_decl = (
        '\\nextern uint64_t sundance_check_bytes(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);'
        if checker == "checkcore"
        else ""
    )
    solver_raw_fns = (
        """let dropNames := (checkCoreExtMod.fns.map Fn.name) ++
      (LeanQbe.T.Examples.Sundance.Check.sundanceCheckNewFns.map Fn.name)
    let rawFns := checkCoreExtMod.fns ++
      (sundanceSolverMod.fns.filter fun f => !dropNames.contains f.name)"""
        if checker == "checkcore"
        else "let rawFns := sundanceSolverMod.fns"
    )
    chk_raw_fns = "checkCoreExtMod.fns" if checker == "checkcore" else "sundanceCheckModule.fns"
    return f"""import LeanQbe.T.Flat
import LeanQbe.T.Inline
import LeanQbe.T.MainFlat
import LeanQbe.T.MainInline
import LeanQbe.T.Driver
import LeanQbe.T.PrintC
{isa_imp}
import LeanQbe.T.Examples.Sundance.Check.Full
import LeanQbe.T.Examples.Sundance.Src.Driver{extra_imp}

set_option autoImplicit false

open LeanQbe.T
open LeanQbe.T.Examples.Sundance.Check
open LeanQbe.T.Examples.Sundance.Src.Driver{extra_open}

private def pinnedRoots : List String := [{pinned_lit}]
private def numShards : Nat := {NUM_SHARDS}

mutual
private def mapTFlatSyms (m : Sym → Sym) {{rs : List Ty}} : TFlat rs → TFlat rs
  | .let_ op k => .let_ op (mapTFlatSyms m k)
  | .load t a k => .load t a (mapTFlatSyms m k)
  | .store v a k => .store v a (mapTFlatSyms m k)
  | .call f bs args k => .call (m f) bs args (mapTFlatSyms m k)
  | .jnz c t e => .jnz c (mapTFlatSyms m t) (mapTFlatSyms m e)
  | .jump j args => .jump j args
  | .ret vs => .ret vs
  | .exit f args => .exit (m f) args
  | .hlt => .hlt
  | .group bodies k => .group (mapTBlocksSyms m bodies) (mapTFlatSyms m k)

private def mapTBlocksSyms (m : Sym → Sym) {{rs : List Ty}} :
    {{sig : List (List Ty)}} → TBlocks rs sig → TBlocks rs sig
  | _, .nil => .nil
  | _, .cons b bs => .cons (mapTFlatSyms m b) (mapTBlocksSyms m bs)
end

private def sanitizeFn (m : Sym → Sym) (fn : Fn) : Fn :=
  let tf := mapTFlatSyms m (reifyFunc fn.body)
  {{ name := m fn.name, as := fn.as, rs := fn.rs, body := denoteFunc tf }}

{compile_one}

private def emitShardedC99 (stem outDir extraDecls : String) (fs : List Fn) : IO Unit := do
  let hdr ← match PrintC.ppTHeader {{ fns := fs, externs := [], exits := [] }} with
    | .ok h => pure h
    | .error e => throw (IO.userError s!"ppTHeader {{stem}}: {{e}}")
  IO.FS.writeFile s!"{{outDir}}/{{stem}}_decls.h" hdr
  let cTasks := fs.map fun f => Task.spawn fun _ => PrintC.ppFn (fun s => s) f
  let mut shards : Array (Array String) := Array.replicate numShards #[]
  let mut idx := 0
  for tk in cTasks do
    let si := idx % numShards
    shards := shards.set! si (shards[si]!.push tk.get)
    idx := idx + 1
  for si in [0:numShards] do
    let body := "#include \\"tqbe_rt.h\\"\\n#include \\"" ++ stem ++ "_decls.h\\"" ++ extraDecls ++ "\\n\\n" ++
                String.intercalate "\\n" shards[si]!.toList
    IO.FS.writeFile s!"{{outDir}}/{{stem}}_{{si}}.c" body

private def emitShardedAsm (stem outDir : String) (fs : List Fn) : IO Unit := do
  let aTasks := fs.map fun f => Task.spawn fun _ => compileOneAsm f
  let mut shards : Array (Array String) := Array.replicate numShards #[".text\\n"]
  let mut idx := 0
  for tk in aTasks do
    match tk.get with
    | .ok s =>
      let si := idx % numShards
      shards := shards.set! si (shards[si]!.push s)
      idx := idx + 1
    | .error e => throw (IO.userError s!"compile {{stem}}: {{e}}")
  for si in [0:numShards] do
    IO.FS.writeFile s!"{{outDir}}/{{stem}}_{{si}}.s" (String.join shards[si]!.toList)

def main (args : List String) : IO Unit := do
  let [modeCsv, outDir] := args
    | throw (IO.userError "usage: EmitSundanceBench <modes_csv> <out_dir>")
  let modes := modeCsv.splitOn ","
  let pol : InlinePolicy := {{
    budget := fun s => if pinnedRoots.contains s then 0 else 28
    maxCallerSize := 320
  }}

  if modes.contains "solver_c99" || modes.contains "solver_asm" then
    {solver_raw_fns}
    let symMap ← match PrintC.buildSymMap rawFns with
      | .ok m => pure m
      | .error e => throw (IO.userError s!"buildSymMap solver: {{e}}")
    let sanFns := rawFns.map (sanitizeFn symMap)
    let over6 := sanFns.filterMap fun f => if f.as.length > 6 then some f.name else none
    let abiPol : InlinePolicy := {{ budget := fun s => if over6.contains s then 1000000 else 0 }}
    let abiMod : Module := {{
      fns := (({{ fns := sanFns, externs := [], exits := [] }} : Module).optInlinePolicy abiPol).fns.filter
        (fun f => f.as.length <= 6)
      externs := []
      exits := []
    }}
    let inlSolver := abiMod.fns
    if modes.contains "solver_c99" then
      emitShardedC99 "sundance_solver" outDir "{solver_shim_decl}" inlSolver
    if modes.contains "solver_asm" then
      emitShardedAsm "sundance_solver_{arch_tag}" outDir inlSolver

  if modes.contains "chk_c99" || modes.contains "chk_asm" then
    let chkFns := {chk_raw_fns}
    let chkMap ← match PrintC.buildSymMap chkFns with
      | .ok m => pure m
      | .error e => throw (IO.userError s!"buildSymMap chk: {{e}}")
    let sanChk : Module := {{ fns := chkFns.map (sanitizeFn chkMap), externs := [], exits := [] }}
    let inlChk := (sanChk.optInlinePolicy pol).fns
    if modes.contains "chk_c99" then
      emitShardedC99 "sundance_chk" outDir "" inlChk
    if modes.contains "chk_asm" then
      emitShardedAsm "sundance_chk_{arch_tag}" outDir inlChk
"""


def _build_chk_fi_lean_source(checker: str = "checkcore") -> str:
    """Lean source for verified FastInterp checker (`checkCoreExtMod` or legacy `sundanceCheckModule`)."""
    if checker not in ("checkcore", "legacy"):
        raise ValueError(f"Unsupported checker '{checker}' (expected checkcore|legacy)")
    if checker == "checkcore":
        preamble = """import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubBridges
import LeanQbe.T.Logic.FrameCalc

set_option autoImplicit false

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.FastInterp
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub

private def CheckCoreFiPre (in0 cert : List UInt8) (workLen : Nat) : Prop :=
  in0.length < 2 ^ 60 ∧ cert.length < 2 ^ 60 ∧ workLen < 2 ^ 60

private def CheckCoreFiPost (in0 cert : List UInt8) (_workLen : Nat)
    (rc : BitVec 64) (_m' : Mem 64) : Prop :=
  (rc = 0#64 ∨ rc = 1#64) ∧
  (rc = 1#64 → ∃ (p : Prob) (rom : List UInt8) (c : Cert),
    splitIn0 in0 = some (p, rom) ∧ decodeCert cert = some c ∧
    LeanQbe.T.Examples.Cpc.Wire.DtDeclsWf p ∧ p.UnsatDt)

private theorem toNat_ofNat_len {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem cpc_check_sundance_core_bytes_mem :
    Entry.cpc_check_sundance_core_bytes ∈ checkCoreExtMod.fns := by
  change Entry.cpc_check_sundance_core_bytes ∈ checkCoreExtFns
  simp [checkCoreExtFns, Entry.cpc_core_entry_fns]

private theorem checkCoreSpec6At :
    Spec6At checkCoreExtEnv checkCoreExtMod Entry.cpc_check_sundance_core_bytes
      CheckCoreFiPre CheckCoreFiPost := by
  refine Spec6At.ofAllAddrs (AddrOk := fun _ _ _ => True) ⟨rfl, rfl⟩
    (fun _ _ _ _ => trivial) ?_
  intro bs1 bs2 n p1' p2' po' m ⟨h1, h2, h3⟩ _ _ _ _ hm
  have hwLenEq : (BitVec.ofNat 64 n).toNat = n := toNat_ofNat_len (by omega)
  have hm3 : (bytes p1' bs1 ⋆ bytes p2' bs2 ⋆ region po' (BitVec.ofNat 64 n).toNat ⋆ emp) m := by
    rw [hwLenEq, sep_emp]; exact hm
  have hHas : checkCoreExtEnv.Has "cpc_check_sundance_core_bytes"
      (cpcCheckSundanceCoreBytesSpec (RawCheckCoreRuleOk 7#64)) :=
    sat_local_checkCoreExtEnv.has
      (e := ⟨"cpc_check_sundance_core_bytes", [i64, i64, i64, i64, i64, i64], [i64],
        cpcCheckSundanceCoreBytesSpec (RawCheckCoreRuleOk 7#64), true⟩)
      (by simp [checkCoreLocalSpecs])
      (cpcCheckSundanceCoreBytesSpec_xfree (RawCheckCoreRuleOk 7#64))
  apply checkCoreExtModule_ok.ofModule.wp_mem cpc_check_sundance_core_bytes_mem
  refine ⟨List.mem_append_left _ (List.mem_map_of_mem cpc_check_sundance_core_bytes_mem), ?_⟩
  exact hHas _ m _ _ ⟨bs1, bs2, emp, toNat_ofNat_len (by omega), toNat_ofNat_len (by omega),
    hm3, fun r _ hr01 _ hok => ⟨hr01, fun hr1 => by
      rcases hok hr1 with ⟨p, rom, c, hsp, hdc, hdtWf, hraw⟩
      exact ⟨p, rom, c, hsp, hdc, hdtWf, unsatDt_of_rawProofOkExt rfl hraw⟩⟩⟩

private def checkCoreVerified6 {P : Prog}
    (hc : FastInterp.compile checkCoreExtMod = .ok P) : Verified6 :=
  (Verified6.ofSpec checkCoreExtModule_ok checkCoreExtMod_externs
    cpc_check_sundance_core_bytes_mem checkCoreSpec6At hc).slotAlloc.fuse"""
        compile_mod = "checkCoreExtMod"
        verified_call = "checkCoreVerified6 hc"
        pre_err = "CheckCoreFiPre"
    else:
        preamble = """import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.Examples.Sundance.Check.Full
import LeanQbe.T.Examples.Sundance.Proofs.CheckCert

set_option autoImplicit false

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.Sundance.Check
open LeanQbe.T.Examples.Sundance.Proofs"""
        compile_mod = "sundanceCheckModule"
        verified_call = "sundanceVerified6 hc"
        pre_err = "SundanceFiPre"

    return f"""{preamble}

private def medianFloat (xs : Array Float) : Float := Id.run do
  if xs.isEmpty then return 0.0
  let s := xs.qsort (fun a b => a < b)
  let mid := s.size / 2
  if s.size % 2 == 1 then
    return s[mid]!
  else
    return (s[mid - 1]! + s[mid]!) / 2.0

def main (args : List String) : IO Unit := do
  let workBytes :: manifestPath :: _ := args
    | throw (IO.userError "usage: sun_chk_fi <work_bytes> <batch_tsv>")
  let workLen := workBytes.toNat!
  match hc : FastInterp.compile {compile_mod} with
  | .error e => throw (IO.userError s!"FastInterp.compile failed: {{reprStr e}}")
  | .ok _ =>
    let chkV := {verified_call}
    let chkPack := chkV.pack64
    let lines := (← IO.FS.readFile manifestPath).splitOn "\\n"
    for raw in lines do
      let ln := raw.trimAscii.toString
      if ln.isEmpty then continue
      let parts := ln.splitOn "\\t"
      let [cid, probPath, certPath, repsStr] := parts
        | throw (IO.userError s!"bad batch line: {{ln}}")
      let reps := Nat.max 1 repsStr.toNat!
      let probBA ← IO.FS.readBinFile probPath
      let certBA ← IO.FS.readBinFile certPath
      if hPre : probBA.data.toList.length < 2 ^ 60 ∧
          certBA.data.toList.length < 2 ^ 60 ∧ workLen < 2 ^ 60 then
        if hFit : probBA.size + certBA.size + workLen < USize.size then
          let mut samples : Array Float := #[]
          let mut lastRc : UInt64 := 0
          for _ in [0:reps] do
            let t0 ← IO.monoNanosNow
            let rc := runFastInterpPackedRc chkV chkPack probBA certBA workLen hPre hFit
            let t1 ← IO.monoNanosNow
            lastRc := rc
            samples := samples.push ((Float.ofNat (t1 - t0)) / 1000000.0)
          let medMs := medianFloat samples
          IO.println s!"{{cid}}\\t{{lastRc}}\\t{{medMs}}"
        else
          throw (IO.userError s!"{{cid}}: USize overflow")
      else
        throw (IO.userError s!"{{cid}}: {pre_err} failed")
"""


SUN_CHK_FI_LEAN_SRC = _build_chk_fi_lean_source("checkcore")


SUNDANCE_SOLVER_BENCH_CLI_C = r"""
#define _DEFAULT_SOURCE
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <time.h>
#include <unistd.h>

#ifndef SUNDANCE_CHECKER_CHECKCORE
#define SUNDANCE_CHECKER_CHECKCORE 1
#endif

/* Public entrypoints in `sundanceSolverMod` (linked with unified `checkCoreExtMod` when enabled) */
#if SUNDANCE_CHECKER_CHECKCORE
extern uint64_t cpc_check_sundance_core_bytes(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
/* 1-line ABI shim so `Driver.lean` (`sundance_solve_and_check`) uses `cpc_check_sundance_core_bytes`. */
uint64_t sundance_check_bytes(uint64_t in0_ptr, uint64_t in0_len,
                              uint64_t cert_ptr, uint64_t cert_len,
                              uint64_t work_ptr, uint64_t work_len) {
  return cpc_check_sundance_core_bytes(in0_ptr, in0_len, cert_ptr, cert_len, work_ptr, work_len);
}
#endif
extern uint64_t sundance_solve_smt2_bytes(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
extern uint64_t sundance_solve_and_check(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
extern uint64_t sundance_frontend_query_bytes(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
extern uint64_t kissat_solve_bytes(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
extern uint64_t sundance_prop_close_frontend(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
extern uint64_t sundance_bv_can_route_prob(uint64_t,uint64_t,uint64_t,uint64_t);
extern uint64_t sundance_bv_elim_can_route(uint64_t,uint64_t,uint64_t,uint64_t);
extern uint64_t sundance_bv_elim_solve_scpr(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
extern uint64_t sundance_bvpoly_try_emit(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
extern uint64_t sundance_bv_lower_prob(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
extern uint64_t bv_solve_bytes(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
extern uint64_t sundance__drv__drv_solve_bv_prob_to_scpr(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
extern uint64_t sundance_cdclt_init(uint64_t,uint64_t,uint32_t,uint32_t,uint32_t);
extern uint32_t sundance_cdclt_load_prob_bytes(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
extern uint64_t sundance_cdclt_solve(uint64_t,uint32_t);
extern uint64_t sundance_cdclt_solve_fe_bytes(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
extern uint64_t sundance_lira_solve_smt2(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
extern uint64_t sundance_lira_solve_cpcp(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
extern uint64_t sundance_nop_solve_fe_bytes(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
extern uint64_t sundance_validate_model_bytes(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);

#define THEORY_UF       (1u << 0)
#define THEORY_LIA      (1u << 1)
#define THEORY_LRA      (1u << 2)
#define THEORY_BV       (1u << 3)
#define THEORY_DT       (1u << 4)
#define THEORY_ARRAY    (1u << 5)
#define THEORY_QUANT    (1u << 6)
#define UNSUP_NONE      0u
#define UNSUP_ARRAY     (1u << 0)
#define UNSUP_NONLINEAR (1u << 1)
#define UNSUP_SEQ_STR   (1u << 2)
#define UNSUP_LAMBDA    (1u << 3)
#define CPC_NONE_ID  0xFFFFFFFFu
#define DEFAULT_FUEL 4000000ULL

typedef struct {
  uint8_t *raw;
  size_t map_len;
  uint8_t *ptr;
  size_t cap;
} GuardArena;

static GuardArena alloc_guard_arena(size_t cap_bytes) {
  long psz = sysconf(_SC_PAGESIZE);
  size_t page = (psz > 0) ? (size_t)psz : 4096u;
  size_t body = (cap_bytes + page - 1u) & ~(page - 1u);
  size_t tot = body + 2u * page;
  uint8_t *m = (uint8_t *)mmap(NULL, tot, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (m == MAP_FAILED) { perror("mmap"); exit(3); }
  if (mprotect(m, page, PROT_NONE) != 0 || mprotect(m + page + body, page, PROT_NONE) != 0) {
    perror("mprotect");
    exit(3);
  }
  GuardArena g = { m, tot, m + page, cap_bytes };
  return g;
}

static void free_guard_arena(GuardArena *g) {
  if (g->raw && g->map_len) munmap(g->raw, g->map_len);
  memset(g, 0, sizeof(*g));
}

static inline double now_ms(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec / 1000000.0;
}

static inline uint32_t rd32(const uint8_t *p, size_t o) {
  return (uint32_t)p[o] | ((uint32_t)p[o + 1u] << 8) |
         ((uint32_t)p[o + 2u] << 16) | ((uint32_t)p[o + 3u] << 24);
}

static inline uint64_t align8(uint64_t x) { return (x + 7ULL) & ~7ULL; }

static int prob_has_arith_preds_or_div(const uint8_t *p, uint64_t plen) {
  if (p == NULL || plen < 64ULL) return 0;
  uint32_t ns = rd32(p, 8u);
  uint32_t nsy = rd32(p, 12u);
  uint32_t nn = rd32(p, 16u);
  uint64_t node_off = align8(align8(64ULL + (uint64_t)ns * 16ULL) +
                             (uint64_t)nsy * 16ULL);
  if (node_off + (uint64_t)nn * 16ULL > plen) return 0;
  for (uint32_t i = 0u; i < nn; i++) {
    uint32_t op = rd32(p, node_off + (uint64_t)i * 16ULL + 8ULL) & 0xFFFFu;
    if (op >= 0x0020u && op <= 0x003Eu) return 1;
  }
  return 0;
}

static int can_route_cdclt(uint32_t tmask, const uint8_t *prob_p, uint64_t plen) {
  if (tmask == 0u || (tmask & THEORY_BV) != 0u) return 0;
  if ((tmask & ~(THEORY_UF | THEORY_DT | THEORY_QUANT | THEORY_ARRAY)) == 0u) return 1;
  return (tmask & (THEORY_DT | THEORY_QUANT | THEORY_ARRAY)) != 0u &&
         (tmask & ~(THEORY_UF | THEORY_DT | THEORY_QUANT | THEORY_ARRAY | THEORY_LIA)) == 0u &&
         !prob_has_arith_preds_or_div(prob_p, plen);
}

/* Stage 1: Raw solver without proof emission or certificate checking (`solve_only_ms`). */
static uint64_t run_stage1_solve_only(const uint8_t *in_ptr, size_t in_len,
                                      size_t out_cap, uint8_t *work_ptr, size_t work_cap,
                                      uint32_t fuel32) {
  uint64_t waddr = ((uint64_t)(uintptr_t)work_ptr + 7ULL) & ~7ULL;
  uint64_t pad = waddr - (uint64_t)(uintptr_t)work_ptr;
  if (work_cap <= pad + 524288ULL) return 0ULL;
  uint8_t *pool_base = (uint8_t *)(uintptr_t)waddr + 32ULL;
  uint64_t avail = (uint64_t)work_cap - pad - 32ULL;
  uint64_t fe_cap = align8(avail >> 3);
  uint64_t want_scpr = align8((uint64_t)out_cap + 64ULL);
  uint64_t qtr_avail = align8(avail >> 2);
  uint64_t scpr_cap = (want_scpr < qtr_avail) ? ((want_scpr < 65536ULL) ? 65536ULL : want_scpr) : qtr_avail;
  if (fe_cap < 32768ULL || avail <= fe_cap + scpr_cap + 327680ULL) return 0ULL;

  uint8_t *fe_buf = pool_base;
  uint8_t *aux_buf = pool_base + fe_cap;
  uint8_t *eng_work = aux_buf + scpr_cap;
  uint64_t eng_wcap = avail - fe_cap - scpr_cap;
  uint64_t eff_fuel = (fuel32 == 0u) ? DEFAULT_FUEL : (uint64_t)fuel32;

  uint64_t fe_query = (uint64_t)in_len | ((uint64_t)CPC_NONE_ID << 32);
  if (sundance_frontend_query_bytes((uint64_t)(uintptr_t)in_ptr, fe_query,
                                    (uint64_t)(uintptr_t)fe_buf, fe_cap,
                                    (uint64_t)(uintptr_t)eng_work, eng_wcap) != 1ULL ||
      rd32(fe_buf, 0u) != 1u) {
    return 0ULL;
  }
  uint32_t tmask = rd32(fe_buf, 40u);
  uint64_t poff = (uint64_t)rd32(fe_buf, 48u);
  uint64_t plen = (uint64_t)rd32(fe_buf, 52u);
  uint64_t doff = (uint64_t)rd32(fe_buf, 64u);
  uint64_t dlen = (uint64_t)rd32(fe_buf, 68u);
  uint32_t triv = rd32(fe_buf, 76u);
  uint32_t ncl = rd32(fe_buf, 32u);
  uint32_t unsup = rd32(fe_buf, 84u);
  uint32_t aoff = rd32(fe_buf, 100u);
  if (plen == 0ULL || poff + plen > fe_cap || (unsup & ~UNSUP_ARRAY) != 0u) {
    return 0ULL;
  }

  if (tmask == 0u) {
    if (triv != 0u) return 20ULL;
    if (ncl == 0u) return 10ULL;
    return kissat_solve_bytes((uint64_t)(uintptr_t)(fe_buf + doff), dlen,
                              (uint64_t)(uintptr_t)eng_work, eng_wcap, eff_fuel);
  }
  if ((tmask & THEORY_BV) != 0u) {
    if ((tmask & ~(THEORY_BV | THEORY_LIA)) == 0u &&
        sundance_bv_can_route_prob((uint64_t)(uintptr_t)(fe_buf + poff), plen,
                                   (uint64_t)(uintptr_t)eng_work, eng_wcap) != 0ULL) {
      uint64_t bvp64 = sundance_bvpoly_try_emit(
          (uint64_t)(uintptr_t)(fe_buf + poff), plen,
          (uint64_t)(uintptr_t)aux_buf, scpr_cap,
          (uint64_t)(uintptr_t)eng_work, eng_wcap);
      if (bvp64 > 0ULL) return 20ULL;
      uint64_t bvp32 = sundance_bv_lower_prob(
          (uint64_t)(uintptr_t)(fe_buf + poff), plen,
          (uint64_t)(uintptr_t)aux_buf, scpr_cap,
          (uint64_t)(uintptr_t)eng_work, eng_wcap);
      if (bvp32 == 0ULL) return 0ULL;
      return bv_solve_bytes((uint64_t)(uintptr_t)aux_buf, bvp32,
                            (uint64_t)(uintptr_t)eng_work, eng_wcap, eff_fuel);
    }
    if ((tmask & ~(THEORY_BV | THEORY_LIA | THEORY_ARRAY | THEORY_UF)) == 0u &&
        sundance_bv_elim_can_route((uint64_t)(uintptr_t)(fe_buf + poff), plen,
                                   (uint64_t)(uintptr_t)eng_work, eng_wcap) != 0ULL) {
      return sundance_bv_elim_solve_scpr(
          (uint64_t)(uintptr_t)(fe_buf + poff), plen | ((uint64_t)fuel32 << 32),
          (uint64_t)(uintptr_t)aux_buf, scpr_cap,
          (uint64_t)(uintptr_t)eng_work, eng_wcap);
    }
    return 0ULL;
  }
  if (can_route_cdclt(tmask, fe_buf + poff, plen)) {
    const uint8_t *prob_p = fe_buf + poff;
    uint32_t nn_est = (plen >= 64ULL) ? (uint32_t)(prob_p[16] | (prob_p[17] << 8) | (prob_p[18] << 16)) : 128u;
    uint32_t cap_t = (nn_est + 256u < 256u) ? 256u : (nn_est + 256u);
    uint64_t st_h = sundance_cdclt_init((uint64_t)(uintptr_t)eng_work, eng_wcap,
                                        cap_t, cap_t * 4u, cap_t * 16u);
    uint64_t crc = 0ULL;
    if (st_h != 0ULL) {
      uint64_t aptr = (aoff > 0u && (uint64_t)aoff < fe_cap) ? (uint64_t)(uintptr_t)(fe_buf + aoff) : 0ULL;
      uint64_t alen = (aptr != 0ULL) ? (fe_cap - (uint64_t)aoff) : 0ULL;
      if (sundance_cdclt_load_prob_bytes(st_h, (uint64_t)(uintptr_t)prob_p, plen, aptr, alen)) {
        crc = sundance_cdclt_solve(st_h, fuel32);
      }
    }
    if (crc != 0ULL || (tmask & THEORY_LIA) == 0u || (tmask & THEORY_DT) != 0u) return crc;
  }
  if ((tmask & ~(THEORY_LIA | THEORY_LRA | THEORY_UF)) == 0u) {
    return sundance_lira_solve_smt2((uint64_t)(uintptr_t)in_ptr, (uint64_t)in_len,
                                    0ULL, 0ULL,
                                    (uint64_t)(uintptr_t)eng_work, eng_wcap);
  }
  if ((tmask & ~(THEORY_LIA | THEORY_LRA | THEORY_UF | THEORY_ARRAY | THEORY_QUANT)) == 0u) {
    uint64_t pk_fe = (fe_cap > 0xFFFFFFFFULL ? 0xFFFFFFFFULL : fe_cap) | ((uint64_t)fuel32 << 32);
    return sundance_nop_solve_fe_bytes((uint64_t)(uintptr_t)fe_buf, pk_fe,
                                       (uint64_t)(uintptr_t)aux_buf, scpr_cap,
                                       (uint64_t)(uintptr_t)eng_work, eng_wcap);
  }
  return 0ULL;
}

/* Stage 2: Solver + full `CPCP` / model `"SCPR"` emission, prior to `sundance_check_bytes`. */
static uint64_t run_stage2_solve_emit(const uint8_t *in_ptr, size_t in_len,
                                      size_t out_cap, uint8_t *work_ptr, size_t work_cap,
                                      uint32_t fuel32) {
  uint64_t waddr = ((uint64_t)(uintptr_t)work_ptr + 7ULL) & ~7ULL;
  uint64_t pad = waddr - (uint64_t)(uintptr_t)work_ptr;
  if (work_cap <= pad + 524288ULL) return 0ULL;
  uint8_t *pool_base = (uint8_t *)(uintptr_t)waddr + 32ULL;
  uint64_t avail = (uint64_t)work_cap - pad - 32ULL;
  uint64_t fe_cap = align8(avail >> 3);
  uint64_t want_scpr = align8((uint64_t)out_cap + 64ULL);
  uint64_t qtr_avail = align8(avail >> 2);
  uint64_t scpr_cap = (want_scpr < qtr_avail) ? ((want_scpr < 65536ULL) ? 65536ULL : want_scpr) : qtr_avail;
  if (fe_cap < 32768ULL || avail <= fe_cap + scpr_cap + 327680ULL) return 0ULL;

  uint8_t *fe_buf = pool_base;
  uint8_t *scpr_buf = pool_base + fe_cap;
  uint8_t *eng_work = scpr_buf + scpr_cap;
  uint64_t eng_wcap = avail - fe_cap - scpr_cap;
  uint64_t fuel_hi = (uint64_t)fuel32 << 32;

  uint64_t fe_query = (uint64_t)in_len | ((uint64_t)CPC_NONE_ID << 32);
  if (sundance_frontend_query_bytes((uint64_t)(uintptr_t)in_ptr, fe_query,
                                    (uint64_t)(uintptr_t)fe_buf, fe_cap,
                                    (uint64_t)(uintptr_t)eng_work, eng_wcap) != 1ULL ||
      rd32(fe_buf, 0u) != 1u) {
    return 0ULL;
  }
  uint32_t tmask = rd32(fe_buf, 40u);
  uint64_t poff = (uint64_t)rd32(fe_buf, 48u);
  uint64_t plen = (uint64_t)rd32(fe_buf, 52u);
  uint32_t unsup = rd32(fe_buf, 84u);
  if (plen == 0ULL || poff + plen > fe_cap || (unsup & ~UNSUP_ARRAY) != 0u) {
    return 0ULL;
  }
  uint64_t pk_fe = (fe_cap > 0xFFFFFFFFULL ? 0xFFFFFFFFULL : fe_cap) | fuel_hi;
  if (tmask == 0u) {
    return sundance_prop_close_frontend((uint64_t)(uintptr_t)fe_buf, pk_fe,
                                        (uint64_t)(uintptr_t)scpr_buf, scpr_cap,
                                        (uint64_t)(uintptr_t)eng_work, eng_wcap);
  }
  if ((tmask & THEORY_BV) != 0u) {
    if ((tmask & ~(THEORY_BV | THEORY_LIA)) == 0u &&
        sundance_bv_can_route_prob((uint64_t)(uintptr_t)(fe_buf + poff), plen,
                                   (uint64_t)(uintptr_t)eng_work, eng_wcap) != 0ULL) {
      return sundance__drv__drv_solve_bv_prob_to_scpr(
          (uint64_t)(uintptr_t)(fe_buf + poff), plen | fuel_hi,
          (uint64_t)(uintptr_t)scpr_buf, scpr_cap,
          (uint64_t)(uintptr_t)eng_work, eng_wcap);
    }
    if ((tmask & ~(THEORY_BV | THEORY_LIA | THEORY_ARRAY | THEORY_UF)) == 0u &&
        sundance_bv_elim_can_route((uint64_t)(uintptr_t)(fe_buf + poff), plen,
                                   (uint64_t)(uintptr_t)eng_work, eng_wcap) != 0ULL) {
      return sundance_bv_elim_solve_scpr(
          (uint64_t)(uintptr_t)(fe_buf + poff), plen | fuel_hi,
          (uint64_t)(uintptr_t)scpr_buf, scpr_cap,
          (uint64_t)(uintptr_t)eng_work, eng_wcap);
    }
    return 0ULL;
  }
  if (can_route_cdclt(tmask, fe_buf + poff, plen)) {
    uint64_t rc = sundance_cdclt_solve_fe_bytes((uint64_t)(uintptr_t)fe_buf, pk_fe,
                                                (uint64_t)(uintptr_t)scpr_buf, scpr_cap,
                                                (uint64_t)(uintptr_t)eng_work, eng_wcap);
    if ((tmask & THEORY_LIA) != 0u && (tmask & THEORY_DT) == 0u &&
        (rc == 0ULL || (rc == 10ULL && rd32(scpr_buf, 0u) == 0x52504353u &&
                        32ULL + (uint64_t)rd32(scpr_buf, 12u) <= scpr_cap &&
                        (uint64_t)rd32(scpr_buf, 16u) + (uint64_t)rd32(scpr_buf, 20u) <= scpr_cap &&
                        sundance_validate_model_bytes(
                            (uint64_t)(uintptr_t)(scpr_buf + 32), rd32(scpr_buf, 12u),
                            (uint64_t)(uintptr_t)(scpr_buf + rd32(scpr_buf, 16u)),
                            rd32(scpr_buf, 20u), (uint64_t)(uintptr_t)eng_work, eng_wcap) != 1ULL))) {
      return sundance_nop_solve_fe_bytes((uint64_t)(uintptr_t)fe_buf, pk_fe,
                                         (uint64_t)(uintptr_t)scpr_buf, scpr_cap,
                                         (uint64_t)(uintptr_t)eng_work, eng_wcap);
    }
    return rc;
  }
  if ((tmask & ~(THEORY_LIA | THEORY_LRA | THEORY_UF)) == 0u) {
    return sundance_lira_solve_cpcp((uint64_t)(uintptr_t)in_ptr, (uint64_t)in_len,
                                    (uint64_t)(uintptr_t)scpr_buf, scpr_cap,
                                    (uint64_t)(uintptr_t)eng_work, eng_wcap);
  }
  if ((tmask & ~(THEORY_LIA | THEORY_LRA | THEORY_UF | THEORY_ARRAY | THEORY_QUANT)) == 0u) {
    return sundance_nop_solve_fe_bytes((uint64_t)(uintptr_t)fe_buf, pk_fe,
                                       (uint64_t)(uintptr_t)scpr_buf, scpr_cap,
                                       (uint64_t)(uintptr_t)eng_work, eng_wcap);
  }
  return 0ULL;
}

static int cmp_dbl(const void *a, const void *b) {
  double da = *(const double *)a, db = *(const double *)b;
  return (da < db) ? -1 : ((da > db) ? 1 : 0);
}

static double median_dbl(double *xs, int n) {
  qsort(xs, (size_t)n, sizeof(double), cmp_dbl);
  return (n % 2 == 1) ? xs[n / 2] : 0.5 * (xs[n / 2 - 1] + xs[n / 2]);
}

static uint8_t *rd_all(const char *path, size_t *out_len) {
  FILE *f = fopen(path, "rb");
  if (!f) { perror(path); exit(2); }
  fseek(f, 0, SEEK_END);
  long sz = ftell(f);
  fseek(f, 0, SEEK_SET);
  uint8_t *b = (uint8_t *)calloc((size_t)(sz > 0 ? sz : 1), 1u);
  if (!b) exit(3);
  if (sz > 0 && fread(b, 1u, (size_t)sz, f) != (size_t)sz) exit(3);
  fclose(f);
  *out_len = (size_t)sz;
  return b;
}

static void wr_all(const char *path, const uint8_t *b, size_t n) {
  FILE *f = fopen(path, "wb");
  if (!f) { perror(path); exit(4); }
  if (n > 0u && fwrite(b, 1u, n, f) != n) exit(4);
  fclose(f);
}

int main(int argc, char **argv) {
  if (argc < 7) {
    fprintf(stderr,
            "usage: %s <smt2_path> <out_kb> <work_mb> <fuel> <prob_out_or_-> <cert_out_or_->\n",
            argv[0]);
    return 2;
  }
  size_t ilen = 0u;
  uint8_t *in_buf = rd_all(argv[1], &ilen);
  size_t out_cap = (size_t)strtoull(argv[2], NULL, 10) * 1024u;
  size_t work_cap = (size_t)strtoull(argv[3], NULL, 10) * 1024u * 1024u;
  uint32_t fuel32 = (uint32_t)strtoul(argv[4], NULL, 10);

  GuardArena out_ar = alloc_guard_arena(out_cap);
  GuardArena work_ar = alloc_guard_arena(work_cap);

  /* 1. Primary end-to-end self-certifying run (`sundance_solve_and_check`). */
  memset(out_ar.ptr, 0, out_cap);
  uint64_t capped_out = (out_cap > 0xFFFFFFFFULL) ? 0xFFFFFFFFULL : (uint64_t)out_cap;
  double t0_e2e = now_ms();
  uint64_t rc_e2e = sundance_solve_and_check(
      (uint64_t)(uintptr_t)in_buf, (uint64_t)ilen,
      (uint64_t)(uintptr_t)out_ar.ptr, capped_out | ((uint64_t)fuel32 << 32),
      (uint64_t)(uintptr_t)work_ar.ptr, (uint64_t)work_cap);
  double e2e_ms = now_ms() - t0_e2e;

  uint32_t verdict = rd32(out_ar.ptr, 8u);
  uint32_t eng_id = rd32(out_ar.ptr, 12u);
  uint32_t flags = rd32(out_ar.ptr, 16u);
  uint32_t tmask = rd32(out_ar.ptr, 20u);
  uint32_t check_rc = rd32(out_ar.ptr, 28u);
  uint32_t model_ok = rd32(out_ar.ptr, 32u);
  uint32_t p_off = rd32(out_ar.ptr, 36u), p_len = rd32(out_ar.ptr, 40u);
  uint32_t c_off = rd32(out_ar.ptr, 44u), c_len = rd32(out_ar.ptr, 48u);
  uint32_t m_off = rd32(out_ar.ptr, 52u), m_len = rd32(out_ar.ptr, 56u);
  uint32_t n_steps = rd32(out_ar.ptr, 60u);
  (void)m_off;

  if (strcmp(argv[5], "-") != 0 && p_len > 0u && (size_t)p_off + (size_t)p_len <= out_cap) {
    wr_all(argv[5], out_ar.ptr + p_off, (size_t)p_len);
  }
  if (strcmp(argv[6], "-") != 0 && c_len > 0u && (size_t)c_off + (size_t)c_len <= out_cap) {
    wr_all(argv[6], out_ar.ptr + c_off, (size_t)c_len);
  }

  /* 2. ABBA interleaved Stage-1 (`solve_only`) vs Stage-2 (`solve_emit`) measurement. */
  int reps = (e2e_ms < 2.0) ? 5 : ((e2e_ms < 15.0) ? 3 : 1);
  double s1_samples[5], s2_samples[5];
  uint64_t rc_s1 = 0ULL, rc_s2 = 0ULL;
  for (int r = 0; r < reps; r++) {
    if ((r & 1) == 0) {
      double a0 = now_ms();
      rc_s1 = run_stage1_solve_only(in_buf, ilen, out_cap, work_ar.ptr, work_cap, fuel32);
      s1_samples[r] = now_ms() - a0;
      double b0 = now_ms();
      rc_s2 = run_stage2_solve_emit(in_buf, ilen, out_cap, work_ar.ptr, work_cap, fuel32);
      s2_samples[r] = now_ms() - b0;
    } else {
      double b0 = now_ms();
      rc_s2 = run_stage2_solve_emit(in_buf, ilen, out_cap, work_ar.ptr, work_cap, fuel32);
      s2_samples[r] = now_ms() - b0;
      double a0 = now_ms();
      rc_s1 = run_stage1_solve_only(in_buf, ilen, out_cap, work_ar.ptr, work_cap, fuel32);
      s1_samples[r] = now_ms() - a0;
    }
  }
  double solve_only_ms = median_dbl(s1_samples, reps);
  double solve_emit_ms = median_dbl(s2_samples, reps);

  struct rusage ru;
  long rss_kb = 0L;
  if (getrusage(RUSAGE_SELF, &ru) == 0) rss_kb = ru.ru_maxrss;

  printf("{\"rc\":%" PRIu64 ",\"verdict_u32\":%u,\"engine_id\":%u,\"flags\":%u,"
         "\"theory_mask\":%u,\"check_rc\":%u,\"model_ok\":%u,"
         "\"prob_bytes\":%u,\"cert_bytes\":%u,\"model_bytes\":%u,\"cert_steps\":%u,"
         "\"rc_solve_only\":%" PRIu64 ",\"rc_solve_emit\":%" PRIu64 ","
         "\"solve_only_ms\":%.6f,\"solve_emit_ms\":%.6f,\"e2e_self_cert_ms\":%.6f,"
         "\"peak_rss_kb\":%ld}\n",
         rc_e2e, verdict, eng_id, flags, tmask, check_rc, model_ok,
         p_len, c_len, m_len, n_steps, rc_s1, rc_s2,
         solve_only_ms, solve_emit_ms, e2e_ms, rss_kb);

  free_guard_arena(&out_ar);
  free_guard_arena(&work_ar);
  free(in_buf);
  return 0;
}
"""


SUNDANCE_CHECK_BENCH_CLI_C = r"""
#define _DEFAULT_SOURCE
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

#ifndef SUNDANCE_CHECK_ENTRY
#define SUNDANCE_CHECK_ENTRY cpc_check_sundance_core_bytes
#endif

extern uint64_t SUNDANCE_CHECK_ENTRY(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);

static uint8_t *alloc_guarded(size_t cap, uint8_t **raw_out, size_t *map_out) {
  long psz = sysconf(_SC_PAGESIZE);
  size_t page = (psz > 0) ? (size_t)psz : 4096u;
  size_t body = (cap + page - 1u) & ~(page - 1u);
  size_t tot = body + 2u * page;
  uint8_t *m = (uint8_t *)mmap(NULL, tot, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (m == MAP_FAILED) exit(3);
  if (mprotect(m, page, PROT_NONE) != 0 || mprotect(m + page + body, page, PROT_NONE) != 0) exit(3);
  *raw_out = m;
  *map_out = tot;
  return m + page;
}

static inline double now_ms(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec / 1000000.0;
}

static uint8_t *rd_all(const char *path, size_t *out_len) {
  FILE *f = fopen(path, "rb");
  if (!f) { perror(path); exit(2); }
  fseek(f, 0, SEEK_END);
  long sz = ftell(f);
  fseek(f, 0, SEEK_SET);
  uint8_t *b = (uint8_t *)calloc((size_t)(sz > 0 ? sz : 1), 1u);
  if (!b) exit(3);
  if (sz > 0 && fread(b, 1u, (size_t)sz, f) != (size_t)sz) exit(3);
  fclose(f);
  *out_len = (size_t)sz;
  return b;
}

static int cmp_dbl(const void *a, const void *b) {
  double da = *(const double *)a, db = *(const double *)b;
  return (da < db) ? -1 : ((da > db) ? 1 : 0);
}

int main(int argc, char **argv) {
  if (argc < 4) {
    fprintf(stderr, "usage: %s --batch <work_bytes> <batch_tsv>\n"
                    "   or: %s <prob_path> <cert_path> <work_bytes> [reps]\n",
            argv[0], argv[0]);
    return 2;
  }
  if (strcmp(argv[1], "--batch") == 0) {
    size_t wcap = (size_t)strtoull(argv[2], NULL, 10);
    uint8_t *raw_w = NULL; size_t map_w = 0u;
    uint8_t *wbuf = alloc_guarded(wcap, &raw_w, &map_w);
    FILE *fp = fopen(argv[3], "r");
    if (!fp) { perror(argv[3]); return 2; }
    char line[4096];
    while (fgets(line, sizeof(line), fp)) {
      char *nl = strchr(line, '\n');
      if (nl) *nl = '\0';
      if (!line[0]) continue;
      char *cid = strtok(line, "\t");
      char *pp = strtok(NULL, "\t");
      char *cp = strtok(NULL, "\t");
      char *rs = strtok(NULL, "\t");
      if (!cid || !pp || !cp) continue;
      int reps = rs ? atoi(rs) : 7;
      if (reps < 1) reps = 1;
      if (reps > 31) reps = 31;
      size_t plen = 0u, clen = 0u;
      uint8_t *pb = rd_all(pp, &plen);
      uint8_t *cb = rd_all(cp, &clen);
      /* 1 warmup + `reps` timed samples */
      uint64_t rc = SUNDANCE_CHECK_ENTRY(
          (uint64_t)(uintptr_t)pb, (uint64_t)plen,
          (uint64_t)(uintptr_t)cb, (uint64_t)clen,
          (uint64_t)(uintptr_t)wbuf, (uint64_t)wcap);
      double samples[31];
      for (int i = 0; i < reps; i++) {
        double t0 = now_ms();
        rc = SUNDANCE_CHECK_ENTRY(
            (uint64_t)(uintptr_t)pb, (uint64_t)plen,
            (uint64_t)(uintptr_t)cb, (uint64_t)clen,
            (uint64_t)(uintptr_t)wbuf, (uint64_t)wcap);
        samples[i] = now_ms() - t0;
      }
      qsort(samples, (size_t)reps, sizeof(double), cmp_dbl);
      double med = (reps % 2 == 1) ? samples[reps / 2] : 0.5 * (samples[reps / 2 - 1] + samples[reps / 2]);
      printf("%s\t%" PRIu64 "\t%.6f\n", cid, rc, med);
      free(pb);
      free(cb);
    }
    fclose(fp);
    munmap(raw_w, map_w);
    return 0;
  }

  size_t plen = 0u, clen = 0u;
  uint8_t *pb = rd_all(argv[1], &plen);
  uint8_t *cb = rd_all(argv[2], &clen);
  size_t wcap = (size_t)strtoull(argv[3], NULL, 10);
  int reps = (argc >= 5) ? atoi(argv[4]) : 5;
  if (reps < 1) reps = 1;
  if (reps > 31) reps = 31;
  uint8_t *raw_w = NULL; size_t map_w = 0u;
  uint8_t *wbuf = alloc_guarded(wcap, &raw_w, &map_w);
  double samples[31];
  uint64_t rc = 0ULL;
  for (int i = 0; i < reps; i++) {
    double t0 = now_ms();
    rc = SUNDANCE_CHECK_ENTRY(
        (uint64_t)(uintptr_t)pb, (uint64_t)plen,
        (uint64_t)(uintptr_t)cb, (uint64_t)clen,
        (uint64_t)(uintptr_t)wbuf, (uint64_t)wcap);
    samples[i] = now_ms() - t0;
  }
  qsort(samples, (size_t)reps, sizeof(double), cmp_dbl);
  double med = (reps % 2 == 1) ? samples[reps / 2] : 0.5 * (samples[reps / 2 - 1] + samples[reps / 2]);
  printf("{\"check_rc\":%" PRIu64 ",\"check_ms\":%.6f}\n", rc, med);
  munmap(raw_w, map_w);
  free(pb);
  free(cb);
  return 0;
}
"""


def _bench_source_fingerprint(root: Path, checker: str = "checkcore") -> str:
    h = hashlib.sha256()
    h.update(f"checker={checker}".encode("utf-8"))
    h.update(_build_prod_emitter_lean_source("x86_64", checker=checker).encode("utf-8"))
    h.update(SUNDANCE_SOLVER_BENCH_CLI_C.encode("utf-8"))
    h.update(SUNDANCE_CHECK_BENCH_CLI_C.encode("utf-8"))
    h.update(_build_chk_fi_lean_source(checker).encode("utf-8"))
    for sub in (
        "LeanQbe/T/Examples/Sundance/Src",
        "LeanQbe/T/Examples/Sundance/Check",
        "LeanQbe/T/Examples/Cpc/CheckCore/Src",
        "LeanQbe/T/Examples/GrindCheckers",
    ):
        d = root / sub
        if d.is_dir():
            for fp in sorted(d.rglob("*.lean")):
                h.update(str(fp.relative_to(root)).encode("utf-8"))
                h.update(hashlib.sha256(fp.read_bytes()).digest())
    return h.hexdigest()[:20]


def _find_host_cc() -> str:
    crosstool = "/google/src/head/depot/google3/third_party/crosstool/v18/stable/installs/llvm/bin/clang"
    for c in ("/usr/bin/clang", crosstool, "/usr/bin/gcc", shutil.which("clang") or "", shutil.which("gcc") or ""):
        if c and Path(c).is_file():
            return c
    return ac.find_cc("x86_64")


def _run_checked(cmd: list[str], cwd: Path = ROOT, env: dict[str, str] | None = None) -> None:
    res = subprocess.run(
        cmd,
        cwd=str(cwd),
        env=env,
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
        timeout=600.0,
        check=False,
    )
    if res.returncode != 0:
        raise RuntimeError(
            f"Command failed (rc={res.returncode}): {' '.join(cmd)}\n"
            f"stdout:\n{res.stdout}\nstderr:\n{res.stderr}"
        )


def parse_lane_list(raw: str) -> list[str]:
    out: list[str] = []
    alias_map = {
        "sun_qbe": "sun_qbe_x64",
        "sun_c0": "sun_c0_x64",
    }
    for tok in raw.split(","):
        k = alias_map.get(tok.strip(), tok.strip())
        if k and k not in out:
            out.append(k)
    if not out:
        raise ValueError("No benchmark lanes specified")
    return out


def prepare_benchmark_binaries(
    lanes: Sequence[str],
    build_cache: Path = DEFAULT_BUILD_CACHE,
    root: Path = ROOT,
    jobs: int = 16,
    force_rebuild: bool = False,
    checker: str = "checkcore",
) -> dict[str, Path]:
    """Build requested Sundance solver & standalone proof-checker lanes in `build_cache`."""
    if checker not in ("checkcore", "legacy"):
        raise ValueError(f"Unsupported checker '{checker}' (expected checkcore|legacy)")
    fp = _bench_source_fingerprint(root, checker=checker)
    bdir = build_cache.resolve() / f"build_{checker}_{fp}"
    bin_dir = bdir / "bin"
    bin_dir.mkdir(parents=True, exist_ok=True)

    x64_modes: list[str] = []
    if "sun_c0_x64" in lanes and (
        force_rebuild or not (bdir / f"sundance_solver_{NUM_SHARDS - 1}.c").is_file()
    ):
        x64_modes.append("solver_c99")
    if "sun_qbe_x64" in lanes and (
        force_rebuild or not (bdir / f"sundance_solver_x86_64_{NUM_SHARDS - 1}.s").is_file()
    ):
        x64_modes.append("solver_asm")
    if "sun_chk_c0" in lanes and (
        force_rebuild or not (bdir / f"sundance_chk_{NUM_SHARDS - 1}.c").is_file()
    ):
        x64_modes.append("chk_c99")
    if "sun_chk_qbe" in lanes and (
        force_rebuild or not (bdir / f"sundance_chk_x86_64_{NUM_SHARDS - 1}.s").is_file()
    ):
        x64_modes.append("chk_asm")

    if x64_modes:
        emit_name = f"EmitSundanceBench_{checker}_x86_64"
        emit_bin = bin_dir / emit_name
        if force_rebuild or not emit_bin.is_file():
            emit_lean = bdir / f"{emit_name}.lean"
            emit_lean.write_text(_build_prod_emitter_lean_source("x86_64", checker=checker), encoding="utf-8")
            link_native.link_executables(
                root,
                bin_dir,
                [(emit_name, str(emit_lean))],
                obj_dir=bdir / "lean_obj",
                skip_build=False,
                use_build_bounded=True,
                jobs=jobs,
            )
        env = dict(os.environ)
        env["LEAN_NUM_THREADS"] = str(max(1, jobs))
        _run_checked([str(emit_bin), ",".join(x64_modes), str(bdir)], cwd=root, env=env)

    solver_cli_c = bdir / "sundance_solver_bench_cli.c"
    chk_cli_c = bdir / "sundance_check_bench_cli.c"
    solver_cli_c.write_text(SUNDANCE_SOLVER_BENCH_CLI_C, encoding="utf-8")
    chk_cli_c.write_text(SUNDANCE_CHECK_BENCH_CLI_C, encoding="utf-8")

    cc = _find_host_cc()
    rt_inc = f"-I{root / 'LeanQbe/T/Runtime'}"
    bdir_inc = f"-I{bdir}"
    obj_dir = bdir / "objs"
    obj_dir.mkdir(parents=True, exist_ok=True)
    obj_tasks: list[list[str]] = []
    link_tasks: list[list[str]] = []
    bins: dict[str, Path] = {}

    s_cli_o = obj_dir / "solver_cli.o"
    c_cli_o = obj_dir / "chk_cli.o"
    sol_chk_def = (
        "-DSUNDANCE_CHECKER_CHECKCORE=1"
        if checker == "checkcore"
        else "-DSUNDANCE_CHECKER_CHECKCORE=0"
    )
    chk_entry_def = (
        "-DSUNDANCE_CHECK_ENTRY=cpc_check_sundance_core_bytes"
        if checker == "checkcore"
        else "-DSUNDANCE_CHECK_ENTRY=sundance_check_bytes"
    )
    if any(l in lanes for l in ("sun_qbe_x64", "sun_c0_x64")) and (force_rebuild or not s_cli_o.is_file()):
        obj_tasks.append([cc, "-std=c99", "-O3", sol_chk_def, "-c", str(solver_cli_c), "-o", str(s_cli_o)])
    if any(l in lanes for l in ("sun_chk_qbe", "sun_chk_c0")) and (force_rebuild or not c_cli_o.is_file()):
        obj_tasks.append([cc, "-std=c99", "-O3", chk_entry_def, "-c", str(chk_cli_c), "-o", str(c_cli_o)])

    if "sun_qbe_x64" in lanes:
        exe = bin_dir / "sun_qbe_x64"
        bins["sun_qbe_x64"] = exe
        if force_rebuild or not exe.is_file():
            objs = [obj_dir / f"sol_qbe_x64_{si}.o" for si in range(NUM_SHARDS)]
            for si, o_p in enumerate(objs):
                if force_rebuild or not o_p.is_file():
                    obj_tasks.append([cc, "-c", str(bdir / f"sundance_solver_x86_64_{si}.s"), "-o", str(o_p)])
            link_tasks.append([cc, *[str(o) for o in objs], str(s_cli_o), "-lm", "-o", str(exe)])

    if "sun_c0_x64" in lanes:
        exe = bin_dir / "sun_c0_x64"
        bins["sun_c0_x64"] = exe
        if force_rebuild or not exe.is_file():
            objs = [obj_dir / f"sol_c0_x64_{si}.o" for si in range(NUM_SHARDS)]
            for si, o_p in enumerate(objs):
                if force_rebuild or not o_p.is_file():
                    obj_tasks.append([
                        cc, "-std=c99", "-O3", "-fwrapv", "-fno-strict-aliasing",
                        "-Wno-unused-variable", "-Wno-unused-parameter", "-Wno-unused-label",
                        rt_inc, bdir_inc, "-c", str(bdir / f"sundance_solver_{si}.c"), "-o", str(o_p),
                    ])
            link_tasks.append([cc, *[str(o) for o in objs], str(s_cli_o), "-lm", "-o", str(exe)])

    if "sun_chk_qbe" in lanes:
        exe = bin_dir / "sun_chk_qbe"
        bins["sun_chk_qbe"] = exe
        if force_rebuild or not exe.is_file():
            objs = [obj_dir / f"chk_qbe_x64_{si}.o" for si in range(NUM_SHARDS)]
            for si, o_p in enumerate(objs):
                if force_rebuild or not o_p.is_file():
                    obj_tasks.append([cc, "-c", str(bdir / f"sundance_chk_x86_64_{si}.s"), "-o", str(o_p)])
            link_tasks.append([cc, *[str(o) for o in objs], str(c_cli_o), "-lm", "-o", str(exe)])

    if "sun_chk_c0" in lanes:
        exe = bin_dir / "sun_chk_c0"
        bins["sun_chk_c0"] = exe
        if force_rebuild or not exe.is_file():
            objs = [obj_dir / f"chk_c0_x64_{si}.o" for si in range(NUM_SHARDS)]
            for si, o_p in enumerate(objs):
                if force_rebuild or not o_p.is_file():
                    obj_tasks.append([
                        cc, "-std=c99", "-O3", "-fwrapv", "-fno-strict-aliasing",
                        "-Wno-unused-variable", "-Wno-unused-parameter", "-Wno-unused-label",
                        rt_inc, bdir_inc, "-c", str(bdir / f"sundance_chk_{si}.c"), "-o", str(o_p),
                    ])
            link_tasks.append([cc, *[str(o) for o in objs], str(c_cli_o), "-lm", "-o", str(exe)])

    if obj_tasks:
        with ThreadPoolExecutor(max_workers=min(len(obj_tasks), max(1, jobs))) as ex:
            for fut in [ex.submit(_run_checked, cmd, root, None) for cmd in obj_tasks]:
                fut.result()
    if link_tasks:
        with ThreadPoolExecutor(max_workers=min(len(link_tasks), max(1, jobs))) as ex:
            for fut in [ex.submit(_run_checked, cmd, root, None) for cmd in link_tasks]:
                fut.result()

    if "sun_chk_fi" in lanes:
        exe_fi = bin_dir / "sun_chk_fi"
        bins["sun_chk_fi"] = exe_fi
        if force_rebuild or not exe_fi.is_file():
            fi_lean = bdir / f"SunChkFi_{checker}.lean"
            fi_lean.write_text(_build_chk_fi_lean_source(checker), encoding="utf-8")
            link_native.link_executables(
                root,
                bin_dir,
                [("sun_chk_fi", str(fi_lean))],
                obj_dir=bdir / "lean_obj",
                skip_build=False,
                use_build_bounded=True,
                jobs=jobs,
            )

    ext_wanted = [ln for ln in lanes if ln in ("z3", "cvc5", "bitwuzla")]
    if ext_wanted:
        found = diff_oracle.discover_oracle_bins(ext_wanted)
        bins.update(found)

    return bins


def _detect_git_sha(root: Path = ROOT) -> str:
    res = subprocess.run(
        ["git", "-C", str(root), "rev-parse", "--short=9", "HEAD"],
        capture_output=True,
        text=True,
        check=False,
    )
    return res.stdout.strip() if res.returncode == 0 else "unknown"


def _detect_cpu_model() -> str:
    try:
        for ln in Path("/proc/cpuinfo").read_text(encoding="utf-8").splitlines():
            if ln.lower().startswith("model name") and ":" in ln:
                return ln.split(":", 1)[1].strip()
    except OSError:
        pass
    return platform.processor() or platform.machine()


def _verdict_str_from_u32(v: int) -> str:
    if v == 10:
        return "sat"
    if v == 20:
        return "unsat"
    return "unknown"


def _run_one_sundance_solver_task(
    lane: str,
    exe: Path,
    ent: dict[str, Any],
    smt2_path: Path,
    prob_out: Path | None,
    cert_out: Path | None,
    *,
    timeout_s: float,
    work_mb: int,
    out_kb: int,
    fuel: int,
) -> dict[str, Any]:
    """Execute one Sundance solver binary on `smt2_path` with hard wall-clock timeout."""
    p_arg = str(prob_out) if prob_out is not None else "-"
    c_arg = str(cert_out) if cert_out is not None else "-"
    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            [str(exe), str(smt2_path), str(out_kb), str(work_mb), str(fuel), p_arg, c_arg],
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
    except subprocess.TimeoutExpired:
        return {
            "verdict": "timeout",
            "solve_ms": round(timeout_s * 1000.0, 4),
            "exit_code": 124,
            "error_tag": "TIMEOUT",
        }
    wall_ms = (time.monotonic() - t0) * 1000.0
    if proc.returncode != 0:
        tag = "OOM" if proc.returncode in (137, -9, 3) else f"EXIT_{proc.returncode}"
        return {
            "verdict": "oom" if tag == "OOM" else "error",
            "solve_ms": round(wall_ms, 4),
            "exit_code": proc.returncode,
            "error_tag": tag,
        }
    last_ln = [ln for ln in proc.stdout.splitlines() if ln.strip()][-1]
    pay = json.loads(last_ln)
    v_str = _verdict_str_from_u32(int(pay["verdict_u32"]))
    s_only = float(pay["solve_only_ms"])
    s_emit = float(pay["solve_emit_ms"])

    n_steps = int(pay["cert_steps"])
    subkinds: list[str] = []
    if v_str == "unsat" and cert_out is not None and cert_out.is_file():
        dec_steps, subkinds = decode_cpcp_subcert_kinds(cert_out.read_bytes())
        if dec_steps > 0:
            n_steps = dec_steps

    telem = {
        "engine_id": int(pay["engine_id"]),
        "flags": int(pay["flags"]),
        "theory_mask": int(pay["theory_mask"]),
        "cert_steps": n_steps,
        "rc_solve_only": int(pay["rc_solve_only"]),
        "rc_solve_emit": int(pay["rc_solve_emit"]),
    }
    thash_int = int.from_bytes(
        hashlib.sha256(json.dumps(telem, sort_keys=True).encode("utf-8")).digest()[:8], "little"
    )
    return {
        "verdict": v_str,
        "solve_ms": round(s_only, 6),
        "solve_only_ms": round(s_only, 6),
        "solve_emit_ms": round(s_emit, 6),
        "proof_emit_ms": round(max(0.0, s_emit - s_only), 6),
        "e2e_self_cert_ms": round(float(pay["e2e_self_cert_ms"]), 6),
        "check_rc": int(pay["check_rc"]) if v_str == "unsat" else None,
        "model_ok": (int(pay["model_ok"]) == 1) if v_str == "sat" else None,
        "prob_bytes": int(pay["prob_bytes"]),
        "cert_bytes": int(pay["cert_bytes"]),
        "model_bytes": int(pay["model_bytes"]),
        "cert_steps": n_steps,
        "subcert_kinds": subkinds,
        "peak_rss_kb": int(pay["peak_rss_kb"]),
        "exit_code": int(pay["verdict_u32"]),
        "telem": telem,
        "telem_hash": f"0x{thash_int:016x}",
        "error_tag": None,
    }


def _run_checker_batch(
    chk_lane: str,
    exe: Path,
    cert_jobs: Sequence[tuple[str, Path, Path]],
    work_bytes: int = 8 * 1024 * 1024,
    reps: int = 7,
    timeout_s: float = 120.0,
) -> dict[str, tuple[int, float]]:
    """Run `sun_chk_qbe`, `sun_chk_c0`, or `sun_chk_fi` in zero-spawn-overhead batch mode."""
    if not cert_jobs:
        return {}
    with tempfile.NamedTemporaryFile("w", suffix=".tsv", delete=False, encoding="utf-8") as tf:
        tsv_path = Path(tf.name)
        for cid, pp, cp in cert_jobs:
            tf.write(f"{cid}\t{pp}\t{cp}\t{reps}\n")
    try:
        cmd = (
            [str(exe), str(work_bytes), str(tsv_path)]
            if chk_lane == "sun_chk_fi"
            else [str(exe), "--batch", str(work_bytes), str(tsv_path)]
        )
        proc = subprocess.run(
            cmd,
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
        if proc.returncode != 0:
            raise RuntimeError(
                f"Checker batch {chk_lane} failed (rc={proc.returncode}):\n"
                f"{proc.stdout}\n{proc.stderr}"
            )
        out: dict[str, tuple[int, float]] = {}
        for ln in proc.stdout.splitlines():
            parts = ln.strip().split("\t")
            if len(parts) == 3:
                out[parts[0]] = (int(parts[1]), float(parts[2]))
        return out
    finally:
        tsv_path.unlink(missing_ok=True)


PURE_CLOSURE_CANARIES: tuple[dict[str, str], ...] = (
    {
        "id": "canary_qf_lira_mixed_bb_farkas_0",
        "theory": "QF_LIRA",
        "rel_path": "canary/qf_lira_0.smt2",
        "expected_status": "unsat",
        "smt2": (
            "(set-logic QF_LIRA)\n"
            "(declare-const x Int)\n"
            "(declare-const r Real)\n"
            "(assert (or (= (* 2 x) 1) (and (>= (* 2.0 r) 3.0) (<= r 1.0))))\n"
            "(check-sat)\n"
        ),
    },
    {
        "id": "canary_qf_lira_mixed_bb_farkas_1",
        "theory": "QF_LIRA",
        "rel_path": "canary/qf_lira_1.smt2",
        "expected_status": "unsat",
        "smt2": (
            "(set-logic QF_LIRA)\n"
            "(declare-const m Int)\n"
            "(declare-const n Int)\n"
            "(declare-const s Real)\n"
            "(assert (or (= (+ (* 4 m) (* 6 n)) 3) (and (>= s 5.0) (<= (* 2.0 s) 9.0))))\n"
            "(check-sat)\n"
        ),
    },
    {
        "id": "canary_qf_dt_clash_inj_0",
        "theory": "QF_DT",
        "rel_path": "canary/qf_dt_0.smt2",
        "expected_status": "unsat",
        "smt2": (
            "(set-logic QF_DT)\n"
            "(declare-sort U 0)\n"
            "(declare-datatype Box ((empty) (wrap (val U) (rest Box))))\n"
            "(declare-const a U)\n"
            "(declare-const b U)\n"
            "(declare-const x Box)\n"
            "(assert (= x (wrap a empty)))\n"
            "(assert (= x (wrap b (wrap a empty))))\n"
            "(check-sat)\n"
        ),
    },
    {
        "id": "canary_qf_dt_cycle_1",
        "theory": "QF_DT",
        "rel_path": "canary/qf_dt_1.smt2",
        "expected_status": "unsat",
        "smt2": (
            "(set-logic QF_DT)\n"
            "(declare-datatype Tree ((leaf) (node (left Tree) (right Tree))))\n"
            "(declare-const t1 Tree)\n"
            "(declare-const t2 Tree)\n"
            "(assert (= t1 (node t2 leaf)))\n"
            "(assert (= t2 (node leaf t1)))\n"
            "(check-sat)\n"
        ),
    },
    {
        "id": "canary_quant_ematch_0",
        "theory": "Quant",
        "rel_path": "canary/quant_0.smt2",
        "expected_status": "unsat",
        "smt2": (
            "(set-logic UF)\n"
            "(declare-sort U 0)\n"
            "(declare-fun P (U) Bool)\n"
            "(declare-fun step (U) U)\n"
            "(declare-const a U)\n"
            "(assert (forall ((x U)) (! (=> (P x) (P (step x))) :pattern ((P x)))))\n"
            "(assert (P a))\n"
            "(assert (not (P (step (step a)))))\n"
            "(check-sat)\n"
        ),
    },
    {
        "id": "canary_quant_skolem_1",
        "theory": "Quant",
        "rel_path": "canary/quant_1.smt2",
        "expected_status": "unsat",
        "smt2": (
            "(set-logic UF)\n"
            "(declare-sort U 0)\n"
            "(declare-fun R (U U) Bool)\n"
            "(declare-fun g (U) U)\n"
            "(declare-const c U)\n"
            "(assert (forall ((x U)) (! (R x (g x)) :pattern ((g x)))))\n"
            "(assert (not (R c (g c))))\n"
            "(check-sat)\n"
        ),
    },
)


def run_benchmark_suite(
    manifest_path: Path,
    lanes: Sequence[str],
    out_dir: Path,
    *,
    tier: str = "dev",
    timeout_s: float = 5.0,
    work_mb: int = DEFAULT_WORK_MB,
    out_kb: int = DEFAULT_OUT_KB,
    fuel: int = 0,
    reps: int = 1,
    jobs: int = 16,
    limit: int | None = None,
    include_closure_canaries: bool = False,
    build_cache: Path = DEFAULT_BUILD_CACHE,
    force_rebuild: bool = False,
    checker: str = "checkcore",
) -> dict[str, Any]:
    """Execute requested solver & checker lanes on `manifest_path` and emit full artifacts."""
    bins = prepare_benchmark_binaries(
        lanes,
        build_cache=build_cache,
        root=ROOT,
        jobs=jobs,
        force_rebuild=force_rebuild,
        checker=checker,
    )
    m_data = json.loads(manifest_path.read_text(encoding="utf-8"))
    entries = list(m_data["entries"][:limit] if limit is not None else m_data["entries"])
    if include_closure_canaries:
        for can in PURE_CLOSURE_CANARIES:
            entries.append({
                **can,
                "smt2_sha256": hashlib.sha256(can["smt2"].encode("utf-8")).hexdigest(),
            })
    if not entries:
        raise ValueError(f"Empty manifest: {manifest_path}")

    git_sha = _detect_git_sha(ROOT)
    arch = "aarch64" if platform.machine() in ("aarch64", "arm64") else "x86_64"
    cpu_model = _detect_cpu_model()
    ts = datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%dT%H%M%SZ")
    run_id = f"{ts}_{git_sha}_{arch}"

    out_dir.mkdir(parents=True, exist_ok=True)
    work_tmp = Path(tempfile.mkdtemp(prefix="sundance_run_", dir="/tmp"))
    try:
        smt_dir = work_tmp / "smt2"
        cert_dir = work_tmp / "certs"
        smt_dir.mkdir(parents=True, exist_ok=True)
        cert_dir.mkdir(parents=True, exist_ok=True)

        inst_paths: dict[str, Path] = {}
        for ent in entries:
            cid = ent["id"]
            p = smt_dir / f"{cid}.smt2"
            smt2_txt = ent["smt2"] if "smt2" in ent else curate_smtlib.materialize_entry(ent)
            p.write_text(smt2_txt, encoding="utf-8")
            inst_paths[cid] = p

        solver_lanes = [l for l in lanes if not l.startswith("sun_chk_") and l in bins]
        checker_lanes = [l for l in lanes if l.startswith("sun_chk_") and l in bins]
        cert_emitter_lane = solver_lanes[0] if solver_lanes else None

        raw_solver_results: dict[tuple[str, int, str], dict[str, Any]] = {}
        for rep_i in range(1, reps + 1):
            for s_lane in solver_lanes:
                exe = bins[s_lane]
                is_sundance = s_lane.startswith("sun_")
                save_certs = is_sundance and (s_lane == cert_emitter_lane) and (rep_i == 1)

                def run_item(ent: dict[str, Any]) -> tuple[str, dict[str, Any]]:
                    cid = ent["id"]
                    sp = inst_paths[cid]
                    if is_sundance:
                        po = (cert_dir / f"{cid}.prob") if save_certs else None
                        co = (cert_dir / f"{cid}.cert") if save_certs else None
                        res = _run_one_sundance_solver_task(
                            s_lane,
                            exe,
                            ent,
                            sp,
                            po,
                            co,
                            timeout_s=timeout_s,
                            work_mb=work_mb,
                            out_kb=out_kb,
                            fuel=fuel,
                        )
                        return cid, res
                    # External SMT solver (`z3`, `cvc5`, `bitwuzla`)
                    oc = diff_oracle._run_external_oracle(
                        s_lane, exe, sp.read_text(encoding="utf-8"), work_tmp, timeout_s
                    )
                    return cid, {
                        "verdict": oc.verdict,
                        "solve_ms": round(oc.elapsed_ms, 4),
                        "solve_only_ms": round(oc.elapsed_ms, 4),
                        "solve_emit_ms": None,
                        "proof_emit_ms": None,
                        "e2e_self_cert_ms": None,
                        "check_rc": None,
                        "model_ok": oc.model_ok,
                        "prob_bytes": None,
                        "cert_bytes": None,
                        "model_bytes": None,
                        "cert_steps": None,
                        "subcert_kinds": [],
                        "peak_rss_kb": None,
                        "exit_code": 0,
                        "telem": {},
                        "telem_hash": None,
                        "error_tag": oc.detail or None,
                    }

                with ThreadPoolExecutor(max_workers=max(1, min(jobs, 16))) as ex:
                    for cid, res in ex.map(run_item, entries):
                        raw_solver_results[(s_lane, rep_i, cid)] = res

        # Stage 3: Run standalone checker lanes (`sun_chk_qbe`, `sun_chk_c0`, `sun_chk_fi`)
        # across all emitted certified UNSAT `(prob, cert)` pairs!
        cert_jobs: list[tuple[str, Path, Path]] = []
        cert_meta: dict[str, dict[str, Any]] = {}
        for ent in entries:
            cid = ent["id"]
            pp = cert_dir / f"{cid}.prob"
            cp = cert_dir / f"{cid}.cert"
            if pp.is_file() and cp.is_file() and pp.stat().st_size >= 64 and cp.stat().st_size >= 64:
                cert_jobs.append((cid, pp, cp))
                src_res = raw_solver_results.get((cert_emitter_lane or "", 1, cid), {})
                cert_meta[cid] = {
                    "ent": ent,
                    "prob_bytes": pp.stat().st_size,
                    "cert_bytes": cp.stat().st_size,
                    "cert_steps": src_res.get("cert_steps", 0),
                    "subcert_kinds": src_res.get("subcert_kinds", []),
                }

        checker_results: dict[str, dict[str, tuple[int, float]]] = {}
        for chk_ln in checker_lanes:
            chk_reps = 3 if chk_ln == "sun_chk_fi" else 9
            checker_results[chk_ln] = _run_checker_batch(
                chk_ln,
                bins[chk_ln],
                cert_jobs,
                work_bytes=work_mb * 1024 * 1024,
                reps=chk_reps,
                timeout_s=max(120.0, timeout_s * len(cert_jobs)),
            )

        # Assemble canonical `sundance_bench_v1` JSONL records!
        records: list[dict[str, Any]] = []
        for rep_i in range(1, reps + 1):
            for s_lane in solver_lanes:
                for ent in entries:
                    cid = ent["id"]
                    res = raw_solver_results[(s_lane, rep_i, cid)]
                    raw_logic = ent["theory"]
                    canon_th = asb.canonicalize_theory(raw_logic)

                    chk_qbe_ms = checker_results.get("sun_chk_qbe", {}).get(cid, (0, None))[1]  # type: ignore[arg-type]
                    chk_c0_ms = checker_results.get("sun_chk_c0", {}).get(cid, (0, None))[1]  # type: ignore[arg-type]
                    chk_fi_ms = checker_results.get("sun_chk_fi", {}).get(cid, (0, None))[1]  # type: ignore[arg-type]

                    paired_chk_ms: float | None = None
                    if res["verdict"] == "unsat" and res.get("check_rc") == 1:
                        if "_c0" in s_lane and chk_c0_ms is not None:
                            paired_chk_ms = chk_c0_ms
                        elif chk_qbe_ms is not None:
                            paired_chk_ms = chk_qbe_ms
                        elif chk_c0_ms is not None:
                            paired_chk_ms = chk_c0_ms
                        elif chk_fi_ms is not None:
                            paired_chk_ms = chk_fi_ms

                    s_emit = res.get("solve_emit_ms")
                    tot_cert_ms = (
                        round(float(s_emit) + float(paired_chk_ms), 6)
                        if (s_emit is not None and paired_chk_ms is not None)
                        else None
                    )

                    records.append({
                        "schema": "sundance_bench_v1",
                        "run_id": run_id,
                        "git_sha": git_sha,
                        "arch": arch,
                        "cpu_model": cpu_model,
                        "suite_tier": tier,
                        "theory": canon_th,
                        "raw_logic": raw_logic,
                        "instance": ent.get("rel_path") or cid,
                        "instance_id": cid,
                        "instance_sha256": ent.get("smt2_sha256", ""),
                        "expected_status": ent.get("expected_status"),
                        "lane": s_lane,
                        "proof_mode": "cpcp_checked" if s_lane.startswith("sun_") else "none",
                        "rep": rep_i,
                        "timeout_s": timeout_s,
                        "mem_limit_mb": work_mb * 64,
                        "verdict": res["verdict"],
                        "solve_ms": res["solve_ms"],
                        "solve_only_ms": res.get("solve_only_ms"),
                        "solve_emit_ms": s_emit,
                        "proof_emit_ms": res.get("proof_emit_ms"),
                        "check_ms": round(paired_chk_ms, 6) if paired_chk_ms is not None else None,
                        "check_native_ms": round(chk_qbe_ms, 6) if chk_qbe_ms is not None else None,
                        "check_c0_ms": round(chk_c0_ms, 6) if chk_c0_ms is not None else None,
                        "check_fi_ms": round(chk_fi_ms, 6) if chk_fi_ms is not None else None,
                        "total_certified_ms": tot_cert_ms,
                        "e2e_self_cert_ms": res.get("e2e_self_cert_ms"),
                        "check_rc": res.get("check_rc"),
                        "model_ok": res.get("model_ok"),
                        "prob_bytes": res.get("prob_bytes"),
                        "cert_bytes": res.get("cert_bytes"),
                        "model_bytes": res.get("model_bytes"),
                        "cert_steps": res.get("cert_steps"),
                        "subcert_kinds": res.get("subcert_kinds", []),
                        "peak_rss_kb": res.get("peak_rss_kb"),
                        "exit_code": res.get("exit_code", 0),
                        "telem": res.get("telem", {}),
                        "telem_hash": res.get("telem_hash"),
                        "error_tag": res.get("error_tag"),
                    })

        # Also emit explicit standalone checker-lane JSONL records (`sun_chk_qbe`, `sun_chk_c0`, `sun_chk_fi`)
        for chk_ln in checker_lanes:
            cmap = checker_results.get(chk_ln, {})
            fld = asb.CHECKER_LANE_FIELD_MAP.get(chk_ln, "check_ms")
            for cid, (crc, cms) in cmap.items():
                meta = cert_meta[cid]
                ent = meta["ent"]
                raw_logic = ent["theory"]
                records.append({
                    "schema": "sundance_bench_v1",
                    "run_id": run_id,
                    "git_sha": git_sha,
                    "arch": arch,
                    "cpu_model": cpu_model,
                    "suite_tier": tier,
                    "theory": asb.canonicalize_theory(raw_logic),
                    "raw_logic": raw_logic,
                    "instance": ent.get("rel_path") or cid,
                    "instance_id": cid,
                    "instance_sha256": ent.get("smt2_sha256", ""),
                    "expected_status": "unsat",
                    "lane": chk_ln,
                    "proof_mode": "standalone_check",
                    "rep": 1,
                    "timeout_s": timeout_s,
                    "mem_limit_mb": work_mb * 64,
                    "verdict": "unsat" if crc == 1 else "unknown",
                    "solve_ms": round(cms, 6),
                    "solve_only_ms": None,
                    "solve_emit_ms": None,
                    "proof_emit_ms": None,
                    "check_ms": round(cms, 6),
                    "check_native_ms": round(cms, 6) if fld == "check_native_ms" else None,
                    "check_c0_ms": round(cms, 6) if fld == "check_c0_ms" else None,
                    "check_fi_ms": round(cms, 6) if fld == "check_fi_ms" else None,
                    "total_certified_ms": None,
                    "e2e_self_cert_ms": None,
                    "check_rc": crc,
                    "model_ok": None,
                    "prob_bytes": meta["prob_bytes"],
                    "cert_bytes": meta["cert_bytes"],
                    "model_bytes": 0,
                    "cert_steps": meta["cert_steps"],
                    "subcert_kinds": meta["subcert_kinds"],
                    "peak_rss_kb": None,
                    "exit_code": crc,
                    "telem": {"cert_steps": meta["cert_steps"]},
                    "telem_hash": None,
                    "error_tag": None if crc == 1 else "CERT_REJECT",
                })

        jsonl_path = out_dir / "results.jsonl"
        jsonl_path.write_text(
            "\n".join(json.dumps(r, separators=(",", ":")) for r in records) + "\n",
            encoding="utf-8",
        )

        analysis = asb.analyze_records(records)
        analysis_path = out_dir / "analysis.json"
        report_md_path = out_dir / "report.md"
        analysis_path.write_text(json.dumps(analysis, indent=2) + "\n", encoding="utf-8")
        report_md_path.write_text(asb.format_analysis_markdown(analysis), encoding="utf-8")

        svg_overall_path = out_dir / "sundance_survival_overall.svg"
        svg_theory_path = out_dir / "sundance_survival_per_theory.svg"
        artifacts_dir = out_dir / "artifacts"
        pss.main(["export", "--jsonl", str(jsonl_path), "--run-tag", f"sundance_{tier}", "--commit", git_sha, "--out-dir", str(artifacts_dir)])
        pss.main(["plot", "--jsonl", str(jsonl_path), "--mode", "overall", "-o", str(svg_overall_path)])
        pss.main(["plot", "--jsonl", str(jsonl_path), "--mode", "per-theory", "-o", str(svg_theory_path)])

        return {
            "run_id": run_id,
            "git_sha": git_sha,
            "out_dir": str(out_dir),
            "jsonl_path": str(jsonl_path),
            "analysis_path": str(analysis_path),
            "report_md_path": str(report_md_path),
            "svg_overall_path": str(svg_overall_path),
            "svg_overall_bytes": svg_overall_path.stat().st_size,
            "svg_theory_path": str(svg_theory_path),
            "svg_theory_bytes": svg_theory_path.stat().st_size,
            "integrity": analysis["integrity"],
            "analysis": analysis,
        }
    finally:
        shutil.rmtree(work_tmp, ignore_errors=True)


def build_arg_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(
        description="Run multi-lane Sundance benchmarks and 4-stage proof-checking overhead accounting."
    )
    ap.add_argument("--tier", choices=("dev", "heldout", "custom"), default="dev")
    ap.add_argument(
        "--suite",
        type=Path,
        default=None,
        help="Manifest JSON path (default: bench/sundance/manifest_dev.json).",
    )
    ap.add_argument(
        "--lanes",
        default="sun_qbe_x64,sun_c0_x64,sun_chk_qbe,sun_chk_c0,sun_chk_fi",
        help="Comma-separated solver & checker lanes.",
    )
    ap.add_argument("--timeout", type=float, default=5.0, help="Per-instance timeout in seconds.")
    ap.add_argument("--work-mb", type=int, default=DEFAULT_WORK_MB)
    ap.add_argument("--out-kb", type=int, default=DEFAULT_OUT_KB)
    ap.add_argument("--fuel", type=int, default=0, help="Optional solver fuel override (0=default).")
    ap.add_argument("--reps", type=int, default=1)
    ap.add_argument("--jobs", type=int, default=16)
    ap.add_argument("--limit", type=int, default=None)
    ap.add_argument(
        "--out-dir",
        type=Path,
        default=Path("/tmp/sundance_multilane_out"),
        help="Output directory for results.jsonl, analysis.json, report.md, SVGs, and .csv.xz.",
    )
    ap.add_argument(
        "--include-closure-canaries",
        action="store_true",
        help="Append 6 pure QF_LIRA / QF_DT / Quant certified UNSAT closure canaries.",
    )
    ap.add_argument("--build-cache", type=Path, default=DEFAULT_BUILD_CACHE)
    ap.add_argument("--force-rebuild", action="store_true")
    ap.add_argument(
        "--checker",
        choices=("checkcore", "legacy"),
        default="checkcore",
        help="Proof checker backend (`checkcore`: unified 292-fn checkCoreExtMod; `legacy`: 145-fn sundanceCheckModule).",
    )
    return ap


def main(argv: Sequence[str] | None = None) -> int:
    ap = build_arg_parser()
    args = ap.parse_args(argv)
    lanes = parse_lane_list(args.lanes)
    suite_path = args.suite or (THIS_DIR / "manifest_dev.json")

    res = run_benchmark_suite(
        suite_path,
        lanes,
        args.out_dir,
        tier=args.tier,
        timeout_s=args.timeout,
        work_mb=args.work_mb,
        out_kb=args.out_kb,
        fuel=args.fuel,
        reps=args.reps,
        jobs=args.jobs,
        limit=args.limit,
        include_closure_canaries=args.include_closure_canaries,
        build_cache=args.build_cache,
        force_rebuild=args.force_rebuild,
        checker=args.checker,
    )
    print(
        json.dumps(
            {
                "run_id": res["run_id"],
                "checker": args.checker,
                "out_dir": res["out_dir"],
                "integrity_ok": res["integrity"]["integrity_ok"],
                "svg_overall_bytes": res["svg_overall_bytes"],
                "svg_theory_bytes": res["svg_theory_bytes"],
            }
        )
    )
    return 0 if res["integrity"]["integrity_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
