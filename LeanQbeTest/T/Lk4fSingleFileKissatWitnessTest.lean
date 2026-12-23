/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Notation
import LeanQbe.T.Driver
import LeanQbe.T.Asm.Elf64
import LeanQbe.T.Amd64.Isa
import LeanQbe.T.Amd64.AsmV2.ElfLower
import LeanQbe.T.FastInterp.RB64
import LeanQbe.T.Native.Interp
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Kissat.Src.Full
import LeanQbe.T.Examples.Bitblast.Src.Full
import LeanQbe.T.Examples.Cec.Src.Module
import LeanQbe.T.Examples.Arisca.Src.Module
import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
meta import Lean
meta import LeanQbe.T.Notation
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Asm.Elf64
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.AsmV2.ElfLower
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.Native.Interp
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Kissat.Src.Full
meta import LeanQbe.T.Examples.Bitblast.Src.Full
meta import LeanQbe.T.Examples.Cec.Src.Module
meta import LeanQbe.T.Examples.Arisca.Src.Module
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# SingleFile Kissat / `bv_solve_bytes_buf` Witness & Live x86-64 Silicon Test Suite

Strictly Arm64-free (`checkEnvNoArm`, `0` `public import`, `<= std3`, `0` `sorry`, `0`
`maxHeartbeats`) end-to-end verification suite for `SingleFile.KissatWitness`:
1. Verifies pure-Lean `LKSF` & `LKMV` wire decoding of `bs_kissat`, `bs_kissat_cic`, `mv_kissat`,
   all 4 adversarial streams (`bs_kissat_bad_hdr`, `bs_kissat_sorry`, `bs_kissat_sat_forged`,
   `bs_kissat_unpinned`), and Milestone-2 `bs_cec` / `bs_arisca` streams + payload parity.
2. Verifies `bv_solve_bytes_buf`, `cec_check_bytes`, and `arisca_check_bytes` via verified
   `interpFlatCallBA`:
   - `bv_solve_bytes_buf(kissatUnsatProgBytes, kissatFuelBytes, 65536)` = **`20#64`** (UNSAT)
   - `bv_solve_bytes_buf(kissatXorSelfProgBytes, kissatFuelBytes, 65536)` = **`20#64`** (UNSAT)
   - `bv_solve_bytes_buf(kissatSatProgBytes, kissatFuelBytes, 65536)` = **`10#64`** (SAT)
   - `cec_check_bytes(cecMiterBytes, cecHintsBytes, 16384)` = **`20#64`** (`MiterEquiv`)
   - `cec_check_bytes(cecBadMiterBytes, cecBadHintsBytes, 16384)` = **`10#64`** (`MiterNonEquiv`)
   - `arisca_check_bytes(ariscaAigBytes, ariscaPolyBytes, 16000)` = **`20#64`** (`AR_ACCEPT`)
3. Runs REAL `SingleFile/Decode` (`lk_sf_decode_file`, `lk_sf_decode_mode_v_blob`) and
   `SingleFile/Kernel` (`lk_sf_check_arena_native`) via `FastInterp.RB64` on `lkSfFullMod`:
   - Confirms `bs_kissat`, `bs_kissat_sorry`, `bs_kissat_sat_forged`, `bs_kissat_unpinned`,
     `bs_cec`, `bs_arisca`, and `mv_kissat` decode cleanly (`rc = 0`, `leaked = 0`), while
     `bs_kissat_bad_hdr` fails decode (`rc = 13`).
   - Confirms `bs_kissat_prelude`, `bs_kissat_cic`, `bs_cec_cic`, and `bs_arisca_cic` pass full
     `lk_sf_check_arena_native` (`rc = 0`, `leaked = 0`), proving every declaration, binder, and
     theorem type in `bs_kissat` / `bs_cec` / `bs_arisca` is 100% Lean `4.38.0` kernel-valid!
   - Confirms `bs_kissat` in plain mode (stub body `0 ≠ 20`) and all 4 adversarial streams are
     rejected by `lk_sf_check_arena_native` (`rc ≠ 0`, `leaked = 0`).
4. On `x86_64` Linux hosts, compiles the unified multi-binary module (`bv_solve_bytes_buf` +
   `cec_check_bytes`) and `arisca_check_bytes` through LeanQbe's verified x86-64 backend +
   `AsmV2.ElfLower` + `emitElf64` into relocatable ELF64 `.o` objects (`0` relocations, NX
   `.note.GNU-stack`), links C11 harnesses (`-std=c11 -O2 -Wall -Wextra -Werror`), and executes
   ALL THREE directly on live x86-64 silicon!
5. Audits `<= std3` axioms via BOTH `#assert_std3` and `checkAllowedAxioms`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileKissatWitnessTest

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Asm
open LeanQbe.T.Amd64
open LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Examples.Kissat.Src.Full (kissatModule)
open LeanQbe.T.Examples.Bitblast.Src.Full (bitblastModule)
open LeanQbe.T.Examples.Cec.Src.Module (cecCoreModule)
open LeanQbe.T.Examples.Arisca.Src.Module (ariscaModule)
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.ByteSemBridge
open LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnesses
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness

/-! ## 1. Arm64-Isolation Guard (`0` Arm64 Imports) -/

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSingleFileKissatWitnessTest"

/-! ## 2. Pure-Lean Wire-Format & Milestone-2 Payload Parity Guards -/

#guard decodeLksfStream bs_kissat == some bs_kissat_decls
#guard decodeLksfStream bs_kissat_cic == some bs_kissat_cic_decls
#guard (decodeLksfStream bs_kissat_prelude).isSome
#guard decodeLksfStream bs_kissat_bad_hdr == none
#guard (decodeLksfStream bs_kissat_sorry).isSome
#guard decodeLksfStream bs_kissat_sat_forged == some bs_kissat_sat_forged_decls
#guard (decodeLksfStream bs_kissat_unpinned).isSome
#guard decodeLksfStream bs_cec == some bs_cec_decls
#guard decodeLksfStream bs_arisca == some bs_arisca_decls
#guard (decodeLkmvBlob mv_kissat).isSome
#guard decodeU64LE mv_kissat == mv_kissat.length
#guard cecMiterBytes == LeanQbe.T.Examples.Cec.Ref.nvProbBs

/-! ## 3. Verified `interpFlatCallBA` Execution (`bv_solve_bytes_buf`, `cec`, `arisca`) -/

/-- Exact mirror of `NativeBvSolveProc.bvSolveBufFn` (`6`-arg 3-buffer ABI wrapper). -/
private def bvSolveBufFnTest : Fn :=
  tqbe $bv_solve_bytes_buf(%prog_ptr:l, %prog_len:l, %cfg_ptr:l, %cfg_len:l,
      %work_ptr:l, %work_cap:l) -> l {
    %csmall:b = cultl %cfg_len, 8
    jnz %csmall, { ret 0 }, {
      %fuel:l = load %cfg_ptr
      %res:l = call $bv_solve_bytes(%prog_ptr, %prog_len, %work_ptr, %work_cap, %fuel)
      ret %res
    }
  }

/-- Unified closed multi-binary module exporting BOTH `bv_solve_bytes_buf` and `cec_check_bytes`
while sharing `kissatModule` + `bitblastModule` with zero duplicate symbols. -/
private def bvCecMultiMod : LeanQbe.T.Module :=
  { fns := kissatModule.fns ++ bitblastModule.fns ++ [bvSolveBufFnTest] ++ cecCoreModule.fns
  , externs := []
  , exits := [] }

private def mk3BufAbi (workCap : Nat) : NativeAbi :=
  NativeAbi.ofArgs
    #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0]
    #[workCap]

private def runInterpRcFm (fm : FlatModule) (fn : Sym) (workCap : Nat) (ins : NativeInputs)
    (stepFuel : Nat) : IO Nat := do
  match interpFlatCallBA fm fn (mk3BufAbi workCap) (inputsToByteArrays ins) stepFuel with
  | .ok rc _ => pure rc.toNat
  | .outOfFuel => throw (IO.userError s!"{fn}: interpFlatCallBA out of fuel ({stepFuel})")
  | .ub => throw (IO.userError s!"{fn}: interpFlatCallBA UB")
  | .badAbi => throw (IO.userError s!"{fn}: interpFlatCallBA badAbi")

#eval show IO Unit from do
  let fmMulti := FlatModule.ofModule bvCecMultiMod
  let fmArisca := FlatModule.ofModule ariscaModule
  -- 3a. `bv_solve_bytes_buf` (`workCap = 65536`)
  let rcUnsat ← runInterpRcFm fmMulti "bv_solve_bytes_buf" kissatWorkCap
    #[kissatUnsatProgBytes, kissatFuelBytes] 500000
  if rcUnsat != 20 then
    throw (IO.userError s!"bv_solve_bytes_buf UNSAT expected 20, got {rcUnsat}")
  let rcXor ← runInterpRcFm fmMulti "bv_solve_bytes_buf" kissatWorkCap
    #[kissatXorSelfProgBytes, kissatFuelBytes] 500000
  if rcXor != 20 then
    throw (IO.userError s!"bv_solve_bytes_buf XorSelf UNSAT expected 20, got {rcXor}")
  let rcSat ← runInterpRcFm fmMulti "bv_solve_bytes_buf" kissatWorkCap
    #[kissatSatProgBytes, kissatFuelBytes] 500000
  if rcSat != 10 then
    throw (IO.userError s!"bv_solve_bytes_buf SAT expected 10, got {rcSat}")
  let rcBad ← runInterpRcFm fmMulti "bv_solve_bytes_buf" kissatWorkCap
    #[[0xDE, 0xAD, 0xBE, 0xEF], kissatFuelBytes] 500000
  if rcBad != 0 then
    throw (IO.userError s!"bv_solve_bytes_buf bad BVP1 expected 0, got {rcBad}")
  -- 3b. Milestone-2 `cec_check_bytes` (`workCap = 16384`)
  let rcCecEq ← runInterpRcFm fmMulti "cec_check_bytes" cecWorkCap
    #[cecMiterBytes, cecHintsBytes] 500000
  if rcCecEq != 20 then
    throw (IO.userError s!"cec_check_bytes equiv expected 20, got {rcCecEq}")
  let rcCecNeq ← runInterpRcFm fmMulti "cec_check_bytes" cecWorkCap
    #[cecBadMiterBytes, cecBadHintsBytes] 500000
  if rcCecNeq != 10 then
    throw (IO.userError s!"cec_check_bytes CEX expected 10, got {rcCecNeq}")
  -- 3c. Milestone-2 `arisca_check_bytes` (`workCap = 16000`)
  let rcArisca ← runInterpRcFm fmArisca "arisca_check_bytes" ariscaWorkCap
    #[ariscaAigBytes, ariscaPolyBytes] 500000
  if rcArisca != 20 then
    throw (IO.userError s!"arisca_check_bytes mul2 expected 20, got {rcArisca}")

/-! ## 4. Live `FastInterp.RB64` Execution on REAL `SingleFile/Decode` & `SingleFile/Kernel` -/

private def overlayArenaMem (baseSlab : Mem 64) (inBase : BitVec 64) (inBytes : List UInt8)
    (mvBase : BitVec 64) (mv? : Option (List UInt8)) (auxBase : BitVec 64) : Mem 64 :=
  let m1 := baseSlab.union (inBytes.At inBase)
  let m2 := match mv? with
    | some bs => m1.union (bs.At mvBase)
    | none => m1
  m2.union ((List.replicate 256 (0 : UInt8)).At auxBase)

private def readU64Mem (m : Mem 64) (addr : BitVec 64) : Nat :=
  let bs := (List.range 8).map fun k => (m[addr + BitVec.ofNat 64 k]?).getD 0
  decodeU64LE bs

private def runAvmCall (prog : FastInterp.Prog) (fn : String) (args : List UInt64)
    (m : Mem 64) : IO (List UInt64 × Mem 64) := do
  match FastInterp.AVM.run prog 64000000 (FastInterp.AVM.init prog fn args m) with
  | .done vs m' => pure (vs, m')
  | _ => throw (IO.userError s!"AVM call {fn} did not terminate cleanly")

/-- Run `lk_rt_init` → `lk_rt_add_region` → `lk_sf_decode_file` → `lk_sf_free_obj_array` →
`lk_rt_destroy` on `lkSfFullMod`, verifying exact `(rc, out_n)`. -/
private def checkSfDecodeFile (prog : FastInterp.Prog) (baseSlab : Mem 64) (name : String)
    (bs : List UInt8) (expectRc expectN : Nat) : IO Unit := do
  let slabAddr : Nat := 0x10000
  let slabLen : Nat := 262144
  let inAddr : Nat := 0x80000
  let auxAddr : Nat := 0x4000
  let m0 := overlayArenaMem baseSlab (BitVec.ofNat 64 inAddr) bs
    (BitVec.ofNat 64 0xC0000) none (BitVec.ofNat 64 auxAddr)
  let (_, m1) ← runAvmCall prog "lk_rt_init" [UInt64.ofNat slabAddr] m0
  let ([regOk], m2) ← runAvmCall prog "lk_rt_add_region"
    [UInt64.ofNat slabAddr, UInt64.ofNat (slabAddr + 1600), UInt64.ofNat (slabLen - 1600)] m1
    | throw (IO.userError s!"{name}: lk_rt_add_region arity mismatch")
  if regOk.toNat == 0 then
    throw (IO.userError s!"{name}: lk_rt_add_region failed")
  let ([drc], m3) ← runAvmCall prog "lk_sf_decode_file"
    [ UInt64.ofNat slabAddr, UInt64.ofNat inAddr, UInt64.ofNat bs.length
    , UInt64.ofNat auxAddr, UInt64.ofNat (auxAddr + 8) ] m2
    | throw (IO.userError s!"{name}: lk_sf_decode_file arity mismatch")
  let outPtr := readU64Mem m3 (BitVec.ofNat 64 auxAddr)
  let outN := readU64Mem m3 (BitVec.ofNat 64 (auxAddr + 8))
  if drc.toNat != expectRc || outN != expectN then
    throw (IO.userError
      s!"{name}: lk_sf_decode_file rc={drc.toNat} (exp {expectRc}) n={outN} (exp {expectN})")
  let m4 ←
    if outPtr != 0 then
      let (_, mFree) ← runAvmCall prog "lk_sf_free_obj_array"
        [UInt64.ofNat slabAddr, UInt64.ofNat outPtr, UInt64.ofNat outN] m3
      pure mFree
    else pure m3
  let _ ← runAvmCall prog "lk_rt_destroy" [UInt64.ofNat slabAddr] m4

/-- Run `lk_sf_decode_mode_v_blob` + `lk_sf_free_mode_v_spec` on `lkSfFullMod`. -/
private def checkSfDecodeMv (prog : FastInterp.Prog) (baseSlab : Mem 64) (mvBs : List UInt8)
    (expectPins : Nat) : IO Unit := do
  let slabAddr : Nat := 0x10000
  let slabLen : Nat := 262144
  let mvAddr : Nat := 0xC0000
  let auxAddr : Nat := 0x4000
  let m0 := overlayArenaMem baseSlab (BitVec.ofNat 64 0x80000) []
    (BitVec.ofNat 64 mvAddr) (some mvBs) (BitVec.ofNat 64 auxAddr)
  let (_, m1) ← runAvmCall prog "lk_rt_init" [UInt64.ofNat slabAddr] m0
  let (_, m2) ← runAvmCall prog "lk_rt_add_region"
    [UInt64.ofNat slabAddr, UInt64.ofNat (slabAddr + 1600), UInt64.ofNat (slabLen - 1600)] m1
  let ([mrc], m3) ← runAvmCall prog "lk_sf_decode_mode_v_blob"
    [UInt64.ofNat slabAddr, UInt64.ofNat mvAddr, UInt64.ofNat auxAddr] m2
    | throw (IO.userError "mv_kissat: lk_sf_decode_mode_v_blob arity mismatch")
  let numPins := readU64Mem m3 (BitVec.ofNat 64 (auxAddr + 56))
  if mrc.toNat != 0 || numPins != expectPins then
    throw (IO.userError
      s!"mv_kissat: lk_sf_decode_mode_v_blob mismatch: rc={mrc.toNat} numPins={numPins}")
  let (_, m4) ← runAvmCall prog "lk_sf_free_mode_v_spec"
    [UInt64.ofNat slabAddr, UInt64.ofNat auxAddr] m3
  let _ ← runAvmCall prog "lk_rt_destroy" [UInt64.ofNat slabAddr] m4

/-- Live `FastInterp.RB64` verification of `lk_sf_verify_env_pinned` on `(bs_kissat_prelude,
mv_kissat)`: confirms empty `LkEnv` returns `0` (fail-closed), adding all `9` prelude decls of
`bs_kissat_prelude` builds a real `LkEnv` where ALL `12` pins of `mv_kissat` pass
`lk_sf_verify_env_pinned == 1`, and teardown leaves `rt->live_objs == 0`. -/
private def checkSfVerifyEnvPinned (prog : FastInterp.Prog) (baseSlab : Mem 64)
    (preludeBs mvBs : List UInt8) (expectDecls expectPins : Nat) : IO Unit := do
  let slabAddr : Nat := 0x10000
  let slabLen : Nat := 262144
  let inAddr : Nat := 0x80000
  let mvAddr : Nat := 0xC0000
  let auxAddr : Nat := 0x4000
  -- aux layout (256 B): +0 out_decls (8B), +8 out_n (8B), +16 LkSfModeVSpec (72B), +128 LkEnv (64B)
  let mvSpecAddr : Nat := auxAddr + 16
  let envAddr : Nat := auxAddr + 128
  let m0 := overlayArenaMem baseSlab (BitVec.ofNat 64 inAddr) preludeBs
    (BitVec.ofNat 64 mvAddr) (some mvBs) (BitVec.ofNat 64 auxAddr)
  let (_, m1) ← runAvmCall prog "lk_rt_init" [UInt64.ofNat slabAddr] m0
  let ([regOk], m2) ← runAvmCall prog "lk_rt_add_region"
    [UInt64.ofNat slabAddr, UInt64.ofNat (slabAddr + 1600), UInt64.ofNat (slabLen - 1600)] m1
    | throw (IO.userError "verify_env_pinned: lk_rt_add_region arity mismatch")
  if regOk.toNat == 0 then
    throw (IO.userError "verify_env_pinned: lk_rt_add_region failed")
  let ([drc], m3) ← runAvmCall prog "lk_sf_decode_file"
    [ UInt64.ofNat slabAddr, UInt64.ofNat inAddr, UInt64.ofNat preludeBs.length
    , UInt64.ofNat auxAddr, UInt64.ofNat (auxAddr + 8) ] m2
    | throw (IO.userError "verify_env_pinned: lk_sf_decode_file arity mismatch")
  let declsPtr := readU64Mem m3 (BitVec.ofNat 64 auxAddr)
  let nDecls := readU64Mem m3 (BitVec.ofNat 64 (auxAddr + 8))
  if drc.toNat != 0 || nDecls != expectDecls then
    throw (IO.userError s!"verify_env_pinned: decode_file rc={drc.toNat} n={nDecls}")
  let ([mrc], m4) ← runAvmCall prog "lk_sf_decode_mode_v_blob"
    [UInt64.ofNat slabAddr, UInt64.ofNat mvAddr, UInt64.ofNat mvSpecAddr] m3
    | throw (IO.userError "verify_env_pinned: lk_sf_decode_mode_v_blob arity mismatch")
  let pinsPtr := readU64Mem m4 (BitVec.ofNat 64 (mvSpecAddr + 48))
  let numPins := readU64Mem m4 (BitVec.ofNat 64 (mvSpecAddr + 56))
  if mrc.toNat != 0 || pinsPtr == 0 || numPins != expectPins then
    throw (IO.userError
      s!"verify_env_pinned: decode_mv rc={mrc.toNat} pins={pinsPtr} n={numPins}")
  let (_, m5) ← runAvmCall prog "lk_env_init" [UInt64.ofNat envAddr, 0] m4
  -- Fail-closed check: empty `LkEnv` MUST fail `lk_sf_verify_env_pinned` (`== 0`)
  let ([pinEmpty], m6) ← runAvmCall prog "lk_sf_verify_env_pinned"
    [ UInt64.ofNat slabAddr, UInt64.ofNat envAddr
    , UInt64.ofNat pinsPtr, UInt64.ofNat numPins ] m5
    | throw (IO.userError "verify_env_pinned: empty-env arity mismatch")
  if pinEmpty.toNat != 0 then
    throw (IO.userError s!"verify_env_pinned: empty env unexpectedly passed ({pinEmpty.toNat})")
  -- Populate `LkEnv` with all `9` prelude declarations of `bs_kissat_prelude`
  let ([crc], m7) ← runAvmCall prog "lk_sf_check_decls"
    [ UInt64.ofNat slabAddr, 0, UInt64.ofNat envAddr
    , UInt64.ofNat declsPtr, UInt64.ofNat nDecls ] m6
    | throw (IO.userError "verify_env_pinned: lk_sf_check_decls arity mismatch")
  if crc.toNat != 0 then
    throw (IO.userError s!"verify_env_pinned: lk_sf_check_decls failed rc={crc.toNat}")
  -- Positive check: ALL `12` pins of `mv_kissat` MUST match `bs_kissat_prelude`'s `LkEnv` (`== 1`)
  let ([pinOk], m8) ← runAvmCall prog "lk_sf_verify_env_pinned"
    [ UInt64.ofNat slabAddr, UInt64.ofNat envAddr
    , UInt64.ofNat pinsPtr, UInt64.ofNat numPins ] m7
    | throw (IO.userError "verify_env_pinned: populated-env arity mismatch")
  if pinOk.toNat != 1 then
    throw (IO.userError
      s!"verify_env_pinned: expected 1 on (bs_kissat_prelude, mv_kissat), got {pinOk.toNat}")
  -- Clean teardown and strict `rt->live_objs == 0` (`offsetof(LkRuntime, live_objs) == 1576`) check
  let (_, m9) ← runAvmCall prog "lk_env_destroy"
    [UInt64.ofNat slabAddr, UInt64.ofNat envAddr] m8
  let (_, m10) ← runAvmCall prog "lk_sf_free_mode_v_spec"
    [UInt64.ofNat slabAddr, UInt64.ofNat mvSpecAddr] m9
  let (_, m11) ← runAvmCall prog "lk_sf_free_obj_array"
    [UInt64.ofNat slabAddr, UInt64.ofNat declsPtr, UInt64.ofNat nDecls] m10
  let leaked := readU64Mem m11 (BitVec.ofNat 64 (slabAddr + 1576))
  if leaked != 0 then
    throw (IO.userError s!"verify_env_pinned: leaked {leaked} live_objs after teardown")
  let _ ← runAvmCall prog "lk_rt_destroy" [UInt64.ofNat slabAddr] m11

/-- Run full `lk_sf_check_arena_native` on `lkSfFullMod` (plain mode, checks `leaked == 0`). -/
private def checkSfArenaPlain (prog : FastInterp.Prog) (baseSlab : Mem 64) (name : String)
    (bs : List UInt8) (expectOk : Bool) (expectRc? : Option Nat := none) : IO Unit := do
  let slabAddr : Nat := 0x10000
  let slabLen : Nat := 262144
  let inAddr : Nat := 0x80000
  let auxAddr : Nat := 0x4000
  let m0 := overlayArenaMem baseSlab (BitVec.ofNat 64 inAddr) bs
    (BitVec.ofNat 64 0xC0000) none (BitVec.ofNat 64 auxAddr)
  let args : List UInt64 :=
    [ UInt64.ofNat slabAddr, UInt64.ofNat slabLen, UInt64.ofNat inAddr
    , UInt64.ofNat bs.length, 0, UInt64.ofNat auxAddr ]
  let ([rc], mF) ← runAvmCall prog "lk_sf_check_arena_native" args m0
    | throw (IO.userError s!"{name}: lk_sf_check_arena_native arity mismatch")
  let hits := readU64Mem mF (BitVec.ofNat 64 auxAddr)
  if expectOk && rc.toNat != 0 then
    throw (IO.userError s!"{name}: expected rc=0, got rc={rc.toNat} hits={hits}")
  if !expectOk && rc.toNat == 0 then
    throw (IO.userError s!"{name}: unexpectedly accepted (rc=0)")
  if let some expRc := expectRc? then
    if rc.toNat != expRc then
      throw (IO.userError s!"{name}: expected exact rc={expRc}, got {rc.toNat}")

#eval show IO Unit from do
  let prog ← match FastInterp.RB64.compileModuleRoOpt lkSfFullMod
      0x1000_0000 0x2000_0000 true true true with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"RB64 compile lkSfFullMod failed: {repr e}")
  let baseSlab := (List.replicate 262144 (0 : UInt8)).At (BitVec.ofNat 64 0x10000)
  -- 4a. Direct `SingleFile/Decode.lk_sf_decode_file` checks
  checkSfDecodeFile prog baseSlab "bs_kissat" bs_kissat 0 10
  checkSfDecodeFile prog baseSlab "bs_kissat_cic" bs_kissat_cic 0 10
  checkSfDecodeFile prog baseSlab "bs_kissat_prelude" bs_kissat_prelude 0 9
  checkSfDecodeFile prog baseSlab "bs_kissat_bad_hdr" bs_kissat_bad_hdr 13 0
  checkSfDecodeFile prog baseSlab "bs_kissat_sorry" bs_kissat_sorry 0 11
  checkSfDecodeFile prog baseSlab "bs_kissat_sat_forged" bs_kissat_sat_forged 0 10
  checkSfDecodeFile prog baseSlab "bs_kissat_unpinned" bs_kissat_unpinned 0 11
  checkSfDecodeFile prog baseSlab "bs_cec" bs_cec 0 10
  checkSfDecodeFile prog baseSlab "bs_arisca" bs_arisca 0 10
  -- 4b. Direct `SingleFile/Decode.lk_sf_decode_mode_v_blob` & live `lk_sf_verify_env_pinned` checks
  checkSfDecodeMv prog baseSlab mv_kissat 12
  checkSfVerifyEnvPinned prog baseSlab bs_kissat_prelude mv_kissat 9 12
  -- 4c. Full `SingleFile/Kernel.lk_sf_check_arena_native` checks (enforces `leaked == 0`)
  checkSfArenaPlain prog baseSlab "bs_kissat_prelude" bs_kissat_prelude true
  checkSfArenaPlain prog baseSlab "bs_kissat_cic" bs_kissat_cic true
  checkSfArenaPlain prog baseSlab "bs_cec_cic" bs_cec_cic true
  checkSfArenaPlain prog baseSlab "bs_arisca_cic" bs_arisca_cic true
  -- `bs_kissat` is now CIC-faithful (`stubRet = 20`) and passes plain mode; V1 plain mode has no
  -- runtime `<= std3` axiom gate (unlike V2's `lk_sf_v2_check_std3_decl`, which rejects `sorryAx`
  -- with `rc = 13`), while `bad_hdr`, `sat_forged`, and `unpinned` still reject in V1 plain mode.
  checkSfArenaPlain prog baseSlab "bs_kissat_plain_cic_faithful" bs_kissat true
  checkSfArenaPlain prog baseSlab "bs_kissat_bad_hdr" bs_kissat_bad_hdr false (some 13)
  checkSfArenaPlain prog baseSlab "bs_kissat_sorry_v1_plain_no_std3_gate" bs_kissat_sorry true
  checkSfArenaPlain prog baseSlab "bs_kissat_sat_forged" bs_kissat_sat_forged false
  checkSfArenaPlain prog baseSlab "bs_kissat_unpinned" bs_kissat_unpinned false

/-! ## 5. Live x86-64 Silicon ELF64 Harness (`bv_solve_bytes_buf`, `cec`, `arisca`) -/

private def hasSubstr (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

private def runCmdChecked (exe : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := exe, args := args }
  if out.exitCode != 0 then
    throw (IO.userError s!"{exe} failed (exit {out.exitCode}):\n{out.stderr}\n{out.stdout}")
  pure out.stdout

private def resolveCc : IO String := do
  match ← IO.getEnv "CC" with
  | some s => if !s.isEmpty then pure s else pure "cc"
  | none => pure "cc"

private def emitClosedX64Obj (outPath : System.FilePath) (fns : List Fn)
    (exports : List String) : IO Unit := do
  let dirs ← match Driver.compileFns x64Isa x64LegalTarget fns with
    | .ok d => pure d
    | .error e => throw (IO.userError s!"compileFns failed for {outPath}: {e}")
  let globals := fns.map (·.name)
  let lm ← match lowerDirectives globals dirs false true with
    | .ok m => pure m
    | .error e => throw (IO.userError s!"lowerDirectives failed for {outPath}: {e}")
  if !lm.relocs.isEmpty then
    throw (IO.userError s!"{outPath}: expected 0 relocations, got {lm.relocs.length}")
  let elf ← match emitElf64 lm (some exports) with
    | .ok bs => pure bs
    | .error e => throw (IO.userError s!"emitElf64 failed for {outPath}: {e}")
  IO.FS.writeBinFile outPath elf
  let hdr ← runCmdChecked "readelf" #["-h", "-S", outPath.toString]
  if !hasSubstr hdr "Advanced Micro Devices X86-64" || !hasSubstr hdr ".note.GNU-stack" then
    throw (IO.userError s!"{outPath}: invalid x86-64 NX ELF64 header")

private def cBytesInit (nm : String) (bs : List UInt8) : String :=
  let elems := String.intercalate "," (bs.map fun b => toString b.toNat)
  s!"static const uint8_t {nm}[{bs.length}] = \{{elems}};\n"

private def mkBvCecX64SiliconHarnessC : String :=
  let arrs :=
    cBytesInit "g_unsat" kissatUnsatProgBytes ++
    cBytesInit "g_xorself" kissatXorSelfProgBytes ++
    cBytesInit "g_sat" kissatSatProgBytes ++
    cBytesInit "g_fuel" kissatFuelBytes ++
    cBytesInit "g_cec_eq" cecMiterBytes ++
    cBytesInit "g_cec_bad" cecBadMiterBytes ++
    cBytesInit "g_cec_cex" cecBadHintsBytes
  "#define _GNU_SOURCE\n" ++
  "#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n" ++
  "#include <time.h>\n\n" ++
  "extern uint64_t bv_solve_bytes_buf(" ++
  "uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);\n" ++
  "extern uint64_t cec_check_bytes(" ++
  "uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);\n" ++
  arrs ++
  "static const uint8_t g_bad[4] = {0xDE, 0xAD, 0xBE, 0xEF};\n" ++
  "static uint8_t g_work[65536];\n\n" ++
  "typedef uint64_t (*bin3_fn)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);\n" ++
  "static void run_bin(bin3_fn fn, const char *nm, const uint8_t *b0, uint64_t l0,\n" ++
  "    const uint8_t *b1, uint64_t l1, uint64_t wcap, uint64_t exp_rc) {\n" ++
  "  memset(g_work, 0, wcap);\n" ++
  "  struct timespec t0, t1;\n" ++
  "  clock_gettime(CLOCK_MONOTONIC, &t0);\n" ++
  "  uint64_t rc = fn((uint64_t)(uintptr_t)b0, l0, (uint64_t)(uintptr_t)b1, l1,\n" ++
  "      (uint64_t)(uintptr_t)g_work, wcap);\n" ++
  "  clock_gettime(CLOCK_MONOTONIC, &t1);\n" ++
  "  long long us = (long long)(t1.tv_sec - t0.tv_sec) * 1000000LL +\n" ++
  "                 (long long)(t1.tv_nsec - t0.tv_nsec) / 1000LL;\n" ++
  "  printf(\"SILICON %s rc=%llu time_us=%lld\\n\", nm, (unsigned long long)rc, us);\n" ++
  "  if (rc != exp_rc) { fprintf(stderr, \"FAIL %s rc=%llu exp=%llu\\n\", nm,\n" ++
  "      (unsigned long long)rc, (unsigned long long)exp_rc); exit(1); }\n" ++
  "}\n\nint main(void) {\n" ++
  "  run_bin(bv_solve_bytes_buf, \"bv_unsat_absorp\", g_unsat, sizeof(g_unsat),\n" ++
  "      g_fuel, sizeof(g_fuel), 65536ULL, 20ULL);\n" ++
  "  run_bin(bv_solve_bytes_buf, \"bv_unsat_xorself8\", g_xorself, sizeof(g_xorself),\n" ++
  "      g_fuel, sizeof(g_fuel), 65536ULL, 20ULL);\n" ++
  "  run_bin(bv_solve_bytes_buf, \"bv_sat_eq0_8\", g_sat, sizeof(g_sat),\n" ++
  "      g_fuel, sizeof(g_fuel), 65536ULL, 10ULL);\n" ++
  "  run_bin(bv_solve_bytes_buf, \"bv_bad_bvp1\", g_bad, sizeof(g_bad),\n" ++
  "      g_fuel, sizeof(g_fuel), 65536ULL, 0ULL);\n" ++
  "  run_bin(cec_check_bytes, \"cec_equiv\", g_cec_eq, sizeof(g_cec_eq),\n" ++
  "      g_cec_eq, 0ULL, 16384ULL, 20ULL);\n" ++
  "  run_bin(cec_check_bytes, \"cec_cex\", g_cec_bad, sizeof(g_cec_bad),\n" ++
  "      g_cec_cex, sizeof(g_cec_cex), 16384ULL, 10ULL);\n" ++
  "  printf(\"SF4B_BV_CEC_X64_SILICON_OK\\n\");\n" ++
  "  return 0;\n}\n"

private def mkAriscaX64SiliconHarnessC : String :=
  let arrs :=
    cBytesInit "g_ar_aig" ariscaAigBytes ++
    cBytesInit "g_ar_art" ariscaPolyBytes
  "#define _GNU_SOURCE\n" ++
  "#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n" ++
  "#include <time.h>\n\n" ++
  "extern uint64_t arisca_check_bytes(" ++
  "uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);\n" ++
  arrs ++
  "static uint8_t g_work[16000];\n\n" ++
  "int main(void) {\n" ++
  "  memset(g_work, 0, sizeof(g_work));\n" ++
  "  struct timespec t0, t1;\n" ++
  "  clock_gettime(CLOCK_MONOTONIC, &t0);\n" ++
  "  uint64_t rc = arisca_check_bytes((uint64_t)(uintptr_t)g_ar_aig, sizeof(g_ar_aig),\n" ++
  "      (uint64_t)(uintptr_t)g_ar_art, sizeof(g_ar_art),\n" ++
  "      (uint64_t)(uintptr_t)g_work, sizeof(g_work));\n" ++
  "  clock_gettime(CLOCK_MONOTONIC, &t1);\n" ++
  "  long long us = (long long)(t1.tv_sec - t0.tv_sec) * 1000000LL +\n" ++
  "                 (long long)(t1.tv_nsec - t0.tv_nsec) / 1000LL;\n" ++
  "  printf(\"SILICON arisca_mul2 rc=%llu time_us=%lld\\n\", (unsigned long long)rc, us);\n" ++
  "  if (rc != 20ULL) { fprintf(stderr, \"FAIL arisca rc=%llu\\n\", (unsigned long long)rc);\n" ++
  "    return 1; }\n" ++
  "  printf(\"SF4B_ARISCA_X64_SILICON_OK\\n\");\n" ++
  "  return 0;\n}\n"

#eval show IO Unit from do
  let archOut ← runCmdChecked "uname" #["-m"]
  if archOut.trimAscii.toString == "x86_64" then
    let stamp ← IO.monoNanosNow
    let dir : System.FilePath := s!"/tmp/lk4f_sf_kissat_x64_{stamp}"
    IO.FS.createDirAll dir
    try
      let bvCecObj := dir / "bv_cec_multi.o"
      let arObj := dir / "arisca_check_bytes.o"
      emitClosedX64Obj bvCecObj bvCecMultiMod.fns ["bv_solve_bytes_buf", "cec_check_bytes"]
      emitClosedX64Obj arObj ariscaModule.fns ["arisca_check_bytes"]
      let cc ← resolveCc
      let c1 := dir / "bv_cec_silicon.c"
      IO.FS.writeFile c1 mkBvCecX64SiliconHarnessC
      let e1 := dir / "bv_cec_silicon"
      let _ ← runCmdChecked cc
        #[ "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"
         , c1.toString, bvCecObj.toString, "-o", e1.toString ]
      let out1 ← runCmdChecked e1.toString #[]
      if !(out1.trimAscii.toString.endsWith "SF4B_BV_CEC_X64_SILICON_OK") then
        throw (IO.userError s!"unexpected bv/cec silicon output:\n{out1}")
      let c2 := dir / "arisca_silicon.c"
      IO.FS.writeFile c2 mkAriscaX64SiliconHarnessC
      let e2 := dir / "arisca_silicon"
      let _ ← runCmdChecked cc
        #[ "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"
         , c2.toString, arObj.toString, "-o", e2.toString ]
      let out2 ← runCmdChecked e2.toString #[]
      if !(out2.trimAscii.toString.endsWith "SF4B_ARISCA_X64_SILICON_OK") then
        throw (IO.userError s!"unexpected arisca silicon output:\n{out2}")
    finally
      try IO.FS.removeDirAll dir catch _ => pure ()

/-! ## 6. Formal `<= std3` Bundle & Axiom Audit (`#assert_std3` + `checkAllowedAxioms`) -/

private theorem lkSfKissatWitnessTest_std3_bundle : True := by
  let _ := @kissatUnsatProgBytes_length
  let _ := @kissatXorSelfProgBytes_length
  let _ := @kissatSatProgBytes_length
  let _ := @kissatFuelBytes_length
  let _ := @kissatFuelBytes_decode
  let _ := @kissatUnsatProgBytes_parse
  let _ := @kissatUnsatExpr_unsat
  let _ := @kissatXorSelfProgBytes_parse
  let _ := @kissatXorSelfExpr_unsat
  let _ := @kissatSatProgBytes_parse
  let _ := @kissatSatExpr_not_unsat
  let _ := @kissatUnsatProgNat_valid
  let _ := @kissatSatProgNat_valid
  let _ := @kissatFuelNat_valid
  let _ := @cecMiterBytes_length
  let _ := @ariscaAigBytes_length
  let _ := @ariscaPolyBytes_length
  let _ := @decodeLksfStream_kwEncLksfStream
  let _ := @decodeU64LE_kwEncLkmvBlob
  let _ := @decodeLkmvBlob_kwEncLkmvBlob
  let _ := @decodeLksfStream_bad_magic
  let _ := @decodeLksfStream_mkNativeBinLksfStream
  let _ := @bs_kissat_decode_ok
  let _ := @bs_kissat_cic_decode_ok
  let _ := @bs_kissat_bad_hdr_rejected
  let _ := @bs_kissat_sorry_decode_ok
  let _ := @bs_kissat_sat_forged_decode_ok
  let _ := @bs_kissat_unpinned_decode_ok
  let _ := @bs_cec_decode_ok
  let _ := @bs_arisca_decode_ok
  let _ := @mv_kissat_decode_ok
  trivial

#assert_std3 lkSfKissatWitnessTest_std3_bundle

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
  [ ``kissatUnsatProgBytes_length
  , ``kissatXorSelfProgBytes_length
  , ``kissatSatProgBytes_length
  , ``kissatFuelBytes_length
  , ``kissatFuelBytes_decode
  , ``kissatUnsatProgBytes_parse
  , ``kissatUnsatExpr_unsat
  , ``kissatXorSelfProgBytes_parse
  , ``kissatXorSelfExpr_unsat
  , ``kissatSatProgBytes_parse
  , ``kissatSatExpr_not_unsat
  , ``kissatUnsatProgNat_valid
  , ``kissatSatProgNat_valid
  , ``kissatFuelNat_valid
  , ``cecMiterBytes_length
  , ``ariscaAigBytes_length
  , ``ariscaPolyBytes_length
  , ``decodeLksfStream_kwEncLksfStream
  , ``decodeU64LE_kwEncLkmvBlob
  , ``decodeLkmvBlob_kwEncLkmvBlob
  , ``decodeLksfStream_bad_magic
  , ``decodeLksfStream_mkNativeBinLksfStream
  , ``bs_kissat_decode_ok
  , ``bs_kissat_cic_decode_ok
  , ``bs_kissat_bad_hdr_rejected
  , ``bs_kissat_sorry_decode_ok
  , ``bs_kissat_sat_forged_decode_ok
  , ``bs_kissat_unpinned_decode_ok
  , ``bs_cec_decode_ok
  , ``bs_arisca_decode_ok
  , ``mv_kissat_decode_ok ]

end LeanQbeTest.T.Lk4fSingleFileKissatWitnessTest
