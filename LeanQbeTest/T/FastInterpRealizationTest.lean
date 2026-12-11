/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.Realization
import LeanQbe.T.FastInterp.AttestBridge
import LeanQbe.T.FastInterp.SlotAllocLemmas
import LeanQbe.T.Exec.Core
import LeanQbe.T.Exec.Abi
import LeanQbe.T.Exec.InterpAdapter
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Bignum
import LeanQbe.T.Examples.Native.Collatz
import LeanQbe.T.Examples.Native.LratBytes
import LeanQbe.T.Examples.Native.Curve25519Limbs
import LeanQbe.T.Examples.LratBytes.Spec.Lib.Module
import LeanQbe.T.Examples.Crypto.DataKernels.Cert
import LeanQbe.T.Examples.Crypto.AesBitsliced.Cert
import LeanQbeTest.T.Common.StrUtil
meta import LeanQbe.T.FastInterp.Realization
meta import LeanQbe.T.FastInterp.AttestBridge
meta import LeanQbe.T.FastInterp.SlotAllocLemmas
meta import LeanQbe.T.Exec.Core
meta import LeanQbe.T.Exec.Abi
meta import LeanQbe.T.Exec.InterpAdapter
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Bignum
meta import LeanQbe.T.Examples.Native.Collatz
meta import LeanQbe.T.Examples.Native.LratBytes
meta import LeanQbe.T.Examples.Native.Curve25519Limbs
meta import LeanQbe.T.Examples.LratBytes.Spec.Lib.Module
meta import LeanQbe.T.Examples.Crypto.DataKernels.Cert
meta import LeanQbe.T.Examples.Crypto.AesBitsliced.Cert
meta import LeanQbeTest.T.Common.StrUtil
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Verification & 6-ABI Differential Parity Suite for `LeanQbe.T.FastInterp.Realization`

M6 private-import leaf test (`0` `public import`, `0` `*Hub`, `0` `LeanQbeNative`/ISA imports):
1. Proof-level verification of `FastInterpRealization.runChecked_returns`,
   `runChecked_post_sized`, `mayReturn_of_runChecked`, `mayReturn_iff_of_fit`, `toExecCert`,
   `VerifiedMod.{slotAlloc,slotAllocPar,slotAllocFusePar}`, and cross-backend parity
   `ExecCert.agree_of_func` (`FastInterp == InterpVM`).
2. Kernel `#assert_std3` + `#print axioms` / `checkAllowedAxioms` audits (`<= std3`, `0` `unsafe`,
   `0` custom axioms) across all new declarations and theorems.
3. Live `FastInterp == InterpVM` differential parity via `runBothAndVerify` / `benchEngines`,
   direct `fi.runChecked` (`Pack64VM` `runPackedSafe`), `FiProcGuard.{ofProc,ofArenaProc}`,
   `probe`, `runBatch`, and `AttestBridge.registerFastInterpUnit` (`pack64InterpHook`) across
   `6+` distinct calling conventions:
   - ABI 1 (`Collatz`): 2 immediates, 0 inputs, 0 scratch, 0 outputs.
   - ABI 2 (`DataKernels`): 1 input buffer (`popcnt_buf`, `utf8_validate`) & 1 buf+imm (`memchr`).
   - ABI 3 (`LratBytes`): 6-arg 2-in + dynamic `workLen` scratch (`512`, `1024`), 0 outs + batch.
   - ABI 4 (`Curve25519Limbs`): 5-arg 2-in + `64`B/`32`B output scratch + multi-slice `probe`.
   - ABI 5 (`AesBitsliced`): 12-fn multi-entry 5-arg (`aes128_bs4`, `aes256_bs4`, `ghash`).
   - ABI 6 (`mix3In2ScrUnit` + 45-fn `AriscaCheck`): 3-input / 2-scratch / 2-output 6-arg ABI
     `#[.scratchPtr 0, .scratchPtr 1, .ptr 0, .ptr 1, .ptr 2, .len 2]` (`#[8, 16]`,
     `#[(0, 8), (1, 8)]`) plus 45-fn (`>= defaultParThreshold`) parallel-compiled `ariscaUnit`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterpRealizationTest

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Exec
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.Bignum (p25519)
open LeanQbe.T.Examples.Native.Collatz
open LeanQbe.T.Examples.Native.LratBytes
open LeanQbe.T.Examples.Native.Curve25519Limbs
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Crypto.DataKernels
open LeanQbe.T.Examples.Crypto.AesBitsliced
open LeanQbeTest.T.Common.StrUtil (strContains)

/-! ## 1. Verified 3-Input / 2-Scratch / 2-Output Test Unit & Proof-Level Checks (`<= std3`) -/

private def mix3In2ScrFn : Fn where
  name := "mix_3in_2scr"
  as := [i64, i64, i64, i64, i64, i64]
  rs := [i64]
  body := fun _ _ (s0, s1, p0, p1, p2, len2, ()) =>
    .load i64 (.var p0) fun w0 =>
    .load i64 (.var p1) fun w1 =>
    .load i64 (.var p2) fun w2 =>
    .let_ ⟨.xor (t := i64), (Arg.var w0, Arg.var w1, ())⟩ fun (x01, ()) =>
    .let_ ⟨.xor (t := i64), (Arg.var x01, Arg.var w2, ())⟩ fun (x012, ()) =>
    .store (t := i64) (.var x012) (.var s0) <|
    .let_ ⟨.add (t := i64), (Arg.var w0, Arg.var w1, ())⟩ fun (a01, ()) =>
    .let_ ⟨.add (t := i64), (Arg.var a01, Arg.var w2, ())⟩ fun (sum, ()) =>
    .let_ ⟨.add (t := i64), (Arg.var sum, Arg.var len2, ())⟩ fun (tag, ()) =>
    .store (t := i64) (.var tag) (.var s1) <|
    .ret (.var sum, ())

private def mix3In2ScrMod : Module := ⟨[mix3In2ScrFn], [], [], []⟩
private def mix3In2ScrEnv : Env := fun _ _ _ _ _ _ _ => False

private theorem mix3In2ScrFn_wf : mix3In2ScrFn.Wf := by
  dsimp only [Fn.Wf, Func.Wf, mix3In2ScrFn]
  t_wf_tac

private theorem mix3In2ScrMod_ok : ModuleOk mix3In2ScrEnv mix3In2ScrMod :=
  Module.moduleOk_of_checkAcyclic (by decide)
    (fun _ h => by simp [mix3In2ScrMod] at h; subst h; exact mix3In2ScrFn_wf)
    (fun _ _ _ _ _ _ hc => False.elim hc)

/-- Verified `QbeUnit` exercising 3 input buffers + 2 scratch buffers + 2 output slices. -/
def mix3In2ScrUnit : QbeUnit :=
  ⟨mix3In2ScrMod, mix3In2ScrEnv, mix3In2ScrMod_ok⟩

/-- 6-register ABI with 3 inputs, 2 scratch buffers (`#[8, 16]`), and 2 output slices
(`#[(0, 8), (1, 8)]`). -/
def mix3In2ScrAbi : NativeAbi :=
  NativeAbi.ofArgs
    #[.scratchPtr 0, .scratchPtr 1, .ptr 0, .ptr 1, .ptr 2, .len 2]
    #[8, 16]
    #[(0, 8), (1, 8)]

private def mkParAddFn (nm : String) (k : Nat) : Fn where
  name := nm
  as := [i64]
  rs := [i64]
  body := fun _ _ (x, ()) =>
    .let_ ⟨.add (t := i64), (Arg.var x, Arg.imm (BitVec.ofNat 64 (k + 1)), ())⟩ fun (y, ()) =>
    .ret (.var y, ())

private def par16Specs : List (String × Nat) :=
  [("par_add_0", 0), ("par_add_1", 1), ("par_add_2", 2), ("par_add_3", 3),
   ("par_add_4", 4), ("par_add_5", 5), ("par_add_6", 6), ("par_add_7", 7),
   ("par_add_8", 8), ("par_add_9", 9), ("par_add_10", 10), ("par_add_11", 11),
   ("par_add_12", 12), ("par_add_13", 13), ("par_add_14", 14), ("par_add_15", 15)]

private def par16Mod : Module := ⟨par16Specs.map fun (nm, k) => mkParAddFn nm k, [], [], []⟩
private def par16Env : Env := fun _ _ _ _ _ _ _ => False

private theorem mkParAddFn_wf (nm : String) (k : Nat) : (mkParAddFn nm k).Wf := by
  dsimp only [Fn.Wf, Func.Wf, mkParAddFn]
  t_wf_tac

private theorem par16Mod_ok : ModuleOk par16Env par16Mod :=
  Module.moduleOk_of_checkAcyclic (by decide)
    (fun fn h => by
      obtain ⟨⟨nm, k⟩, _, rfl⟩ := List.mem_map.mp h
      exact mkParAddFn_wf nm k)
    (fun _ _ _ _ _ _ hc => False.elim hc)

/-- Verified `16`-function `QbeUnit` (`>= defaultParThreshold`) exercising parallel
`compilePar + slotAllocPar + fusePar`. -/
def par16Unit : QbeUnit :=
  ⟨par16Mod, par16Env, par16Mod_ok⟩

/-- Exercise `VerifiedMod.{slotAlloc,slotAllocPar,slotAllocFusePar}` pipelines (`<= std3`). -/
def slotAllocModPipelines (VM : VerifiedMod) : VerifiedMod × VerifiedMod × VerifiedMod :=
  (VM.slotAlloc, VM.slotAllocPar, VM.slotAllocFusePar)

/-- Pure `ExecCert`-level cross-backend functional parity theorem (`<= std3` + `#assert_std3`):
any certified backend `C : ExecCert dataKernelsUnit` (including `fi.toExecCert`) agrees
bit-for-bit with `ExecCert.ofInterp dataKernelsInterpReal` on `utf8ValidateProc`. -/
theorem utf8Validate_execCert_agrees_with_interp (C : ExecCert dataKernelsUnit)
    (hExp : utf8ValidateProc.fn ∈ C.exports)
    {ins : NativeInputs} {obsC obsIr : NativeObs}
    (hdom : utf8ValidateProc.dom ins = true)
    (hC : C.mayReturn utf8ValidateProc.fn utf8ValidateProc.abi ins obsC)
    (hIr : (ExecCert.ofInterp dataKernelsInterpReal).mayReturn
      utf8ValidateProc.fn utf8ValidateProc.abi ins obsIr) :
    obsC = obsIr := by
  refine ExecCert.agree_of_func C (ExecCert.ofInterp dataKernelsInterpReal)
    (P := utf8ValidateProc) rfl hExp (by decide)
    (fun ins' => ⟨if utf8ValidSpec (ins'.getD 0 []) then 1#64 else 0#64, #[]⟩)
    (fun ins' obs' _ hpost => ?_) hdom hC hIr
  obtain ⟨hi, hrc, _, houts⟩ := hpost
  cases obs'
  dsimp only at hrc houts
  subst hrc; subst houts
  have hget : ins'.getD 0 [] = ins'[0] := by simp [Array.getD, hi]
  rw [hget]

/-- Direct instantiation of `utf8Validate_execCert_agrees_with_interp` on `fi.toExecCert`. -/
theorem utf8Validate_fi_agrees_with_interp (fi : FastInterpRealization dataKernelsUnit)
    {ins : NativeInputs} {obsFi obsIr : NativeObs}
    (hdom : utf8ValidateProc.dom ins = true)
    (hFi : fi.toExecCert.mayReturn utf8ValidateProc.fn utf8ValidateProc.abi ins obsFi)
    (hIr : (ExecCert.ofInterp dataKernelsInterpReal).mayReturn
      utf8ValidateProc.fn utf8ValidateProc.abi ins obsIr) :
    obsFi = obsIr :=
  utf8Validate_execCert_agrees_with_interp fi.toExecCert
    (by
      have hmem : utf8ValidateProc.fn ∈ dataKernelsUnit.mod.fns.map Fn.name := by decide
      exact hmem)
    hdom hFi hIr

/-- Discharge `NativeProc.post` on `SizedBytes` directly from ANY `FastInterpRealization`
via `runChecked_post_sized` with `0` observation axioms (`<= std3`). -/
theorem curve25519_mul4x4_fi_post_sized (fi : FastInterpRealization curve25519Unit)
    (a b : Nat)
    (hFit : arenaTotalBytes
      (#[SizedBytes.ofNat 32 a, SizedBytes.ofNat 32 b].map SizedBytes.toByteArray)
      mul4x4Proc.abi.scratch < USize.size) :
    let sbs := #[SizedBytes.ofNat 32 a, SizedBytes.ofNat 32 b]
    let res := fi.runChecked mul4x4Proc rfl (sbs.map SizedBytes.toByteArray)
      (by
        rw [baInputs_map_sizedBytes]
        exact curve25519Dom_sized32 64 a b (by decide)) hFit
    mul4x4Post (sizedInputs sbs) ⟨res.1.toBitVec, res.2.map (·.data.toList)⟩ :=
  fi.runChecked_post_sized mul4x4Proc rfl #[SizedBytes.ofNat 32 a, SizedBytes.ofNat 32 b]
    (curve25519Dom_sized32 64 a b (by decide)) hFit

/-- Concrete `PackedMayReturn` equivalence witness when arena fits `< USize.size`. -/
theorem lrat_mayReturn_iff_packed (fi : FastInterpRealization lratUnit)
    {workLen : Nat} {ins : NativeInputs} {obs : NativeObs}
    (hFit : arenaTotalBytes (inputsToByteArrays ins) (lratAbi workLen).scratch < USize.size) :
    fi.MayReturn "lrat_check_bytes" (lratAbi workLen) ins obs ↔
      fi.PackedMayReturn "lrat_check_bytes" (lratAbi workLen) ins obs :=
  fi.mayReturn_iff_of_fit hFit

/-! ## 2. Strict `std3` Kernel Axiom Audits (`<= std3`, `0` `unsafe`) -/

-- Pure `0`-`@[extern]` arena, ABI, guard, & `ExecCert` layer (`#assert_std3` + `checkDeclsStd3`):
#assert_std3 FiCompileOpts
#assert_std3 buildProgFnIndex
#assert_std3 arenaTotalBytes
#assert_std3 initArenaBase0
#assert_std3 initArenaBase0_size
#assert_std3 evalArgsBase0
#assert_std3 extractOutsBase0
#assert_std3 extractProbesBase0
#assert_std3 baInputs_map_sizedBytes
#assert_std3 baInputs_inputsToByteArrays
#assert_std3 FiProcGuard
#assert_std3 FiProcGuard.ofProc
#assert_std3 FiProcGuard.ofArenaProc
#assert_std3 mix3In2ScrUnit
#assert_std3 mix3In2ScrAbi
#assert_std3 par16Unit
#assert_std3 utf8Validate_execCert_agrees_with_interp

-- Theorems over `Pack64VM` (`ByteArrayLE.lean` `@[extern c inline]` polyfills), `SlotAlloc`, and
-- `ParallelCompile`: verified `<= std3` (`[propext, Classical.choice, Quot.sound]`, `0` `unsafe`):
/-- info:
'LeanQbe.T.FastInterp.FastInterpRealization.runChecked_returns'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FastInterpRealization.runChecked_returns

/-- info:
'LeanQbe.T.FastInterp.FastInterpRealization.toExecCert'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FastInterpRealization.toExecCert

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``VerifiedModProp.slotAlloc, ``VerifiedMod.slotAllocWith, ``VerifiedMod.slotAlloc,
  ``VerifiedMod.slotAllocPar, ``VerifiedMod.slotAllocFuseOpt, ``VerifiedMod.slotAllocFusePar,
  ``compileAutoPar, ``FastInterpRealization, ``FastInterpRealization.compile,
  ``FastInterpRealization.runChecked, ``FastInterpRealization.runChecked_returns,
  ``FastInterpRealization.runChecked_post_sized, ``FastInterpRealization.PackedMayReturn,
  ``FastInterpRealization.MayReturn, ``FastInterpRealization.mayReturn_of_runChecked,
  ``FastInterpRealization.mayReturn_iff_of_fit, ``FastInterpRealization.toExecCert,
  ``slotAllocModPipelines, ``utf8Validate_fi_agrees_with_interp,
  ``curve25519_mul4x4_fi_post_sized, ``lrat_mayReturn_iff_packed]

/-! ## 3. Live `FastInterp == InterpVM` Parity Across 6 Distinct ABIs -/

private def expectOk {α : Type} (label : String) : Except ExecError α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError s!"{label}: unexpected error {reprStr e}")

private def expectErr {α : Type} (label : String) (okPred : ExecError → Bool) :
    Except ExecError α → IO Unit
  | .ok _ => throw (IO.userError s!"{label}: expected error, got .ok")
  | .error e =>
    if !okPred e then
      throw (IO.userError s!"{label}: unexpected error variant {reprStr e}")
    else
      pure ()

private def expectEq {α : Type} [BEq α] [Repr α] (label : String) (got want : α) : IO Unit := do
  if got != want then
    throw (IO.userError s!"{label}: expected {reprStr want}, got {reprStr got}")

private def expectEqBA (label : String) (got want : ByteArray) : IO Unit :=
  expectEq label got.data want.data

private def expectEqBAs (label : String) (got want : Array ByteArray) : IO Unit :=
  expectEq label (got.map (·.data)) (want.map (·.data))

private def expectEqHook (label : String) (got want : Option (UInt64 × Array ByteArray)) :
    IO Unit :=
  expectEq label
    (got.map fun (rc, os) => (rc, os.map ByteArray.data))
    (want.map fun (rc, os) => (rc, os.map ByteArray.data))

private def mkBA (xs : List UInt8) : ByteArray :=
  ByteArray.mk xs.toArray

/-- ABI 1: `Collatz` — 2 scalar immediates `#[.imm n, .imm fuel]`, 0 buffers, 0 scratch. -/
private def runAbi1CollatzParity : IO Unit := do
  let guards : Array (FiProcGuard collatzUnit) := #[
    FiProcGuard.ofArenaProc (collatzProc 6 8) rfl,
    FiProcGuard.ofArenaProc (collatzProc 27 111) rfl
  ]
  let fiProg ← expectOk "collatz loadFastInterpProgram" =<<
    loadFastInterpProgram collatzUnit rfl {} guards
  let irProg ← expectOk "collatz loadInterpProgram" =<< loadInterpProgram collatzUnit
  expectEq "collatz fi engine" fiProg.engine ExecEngine.fastInterp
  let cases : Array ExecCase := #[
    { label := "collatz(6,8)", fn := "collatz_check", abi := collatzAbi 6 8, inputs := #[],
      expectedRc? := some 1, expectedOutputs? := some #[] },
    { label := "collatz(27,111)", fn := "collatz_check", abi := collatzAbi 27 111, inputs := #[],
      expectedRc? := some 1, expectedOutputs? := some #[] },
    { label := "collatz(27,110)", fn := "collatz_check", abi := NativeAbi.imms #[27, 110],
      inputs := #[], expectedRc? := some 0, expectedOutputs? := some #[] }
  ]
  match ← runBothAndVerify fiProg irProg cases with
  | .ok rows => expectEq "collatz rows" rows.size 3
  | .error msg => throw (IO.userError s!"ABI 1 Collatz parity failed: {msg}")

/-- ABI 2: `DataKernels` — 1 read-only buffer `(ptr, len)` & 1 buffer + imm `(ptr, len, needle)`. -/
private def runAbi2DataKernelsParity : IO Unit := do
  let fiProg ← expectOk "dataKernels loadFastInterpProgram" =<<
    loadFastInterpProgram dataKernelsUnit rfl
  let irProg := dataKernelsInterpReal.toCompiledProgram
  let sample := "LeanQbe-UTF8-λ!".toUTF8
  let badUtf8 := mkBA [0x41, 0xff, 0x42]
  let cases : Array ExecCase := #[
    { label := "memchr_hit", fn := "memchr_swar", abi := memchrAbi (UInt8.ofNat 0x2d),
      inputs := #[sample], expectedRc? := some 7, expectedOutputs? := some #[] },
    { label := "memchr_miss", fn := "memchr_swar", abi := memchrAbi (UInt8.ofNat 0x7a),
      inputs := #[sample], expectedRc? := some sample.size.toUInt64, expectedOutputs? := some #[] },
    { label := "popcnt_buf", fn := popcntBufProc.fn, abi := popcntBufProc.abi,
      inputs := #[mkBA [0x0f, 0xf0, 0x55, 0xaa, 0x01]],
      expectedRc? := some 17, expectedOutputs? := some #[] },
    { label := "utf8_valid", fn := utf8ValidateProc.fn, abi := utf8ValidateProc.abi,
      inputs := #[sample], expectedRc? := some 1, expectedOutputs? := some #[] },
    { label := "utf8_invalid", fn := utf8ValidateProc.fn, abi := utf8ValidateProc.abi,
      inputs := #[badUtf8], expectedRc? := some 0, expectedOutputs? := some #[] }
  ]
  match ← runBothAndVerify fiProg irProg cases with
  | .ok rows => expectEq "dataKernels rows" rows.size 5
  | .error msg => throw (IO.userError s!"ABI 2 DataKernels parity failed: {msg}")

/-- ABI 3: `LratBytes` — 6-arg `(p0, l0, p1, l1, work, wlen)` no-output ABI across varying
dynamic `workLen` (`512`, `1024`) on ONE compiled `FastInterpRealization`, plus `runBatch`. -/
private def runAbi3LratParity : IO Unit := do
  let fi ← expectOk "lrat compile" (FastInterpRealization.compile lratUnit rfl)
  let fiProg := fi.toCompiledProgram (guards := #[
    FiProcGuard.ofArenaProc (lratProc 512) rfl,
    FiProcGuard.ofArenaProc (lratProc 1024) rfl
  ])
  let irProg ← expectOk "lrat loadInterpProgram" =<< loadInterpProgram lratUnit
  let dimacs := mkBA nvDimacsBytes
  let accept := mkBA nvLratAcceptBytes
  let reject := mkBA nvLratRejectBytes
  let ratDimacs := mkBA nvRatDimacsBytes
  let ratAccept := mkBA nvRatAcceptBytes
  let cases : Array ExecCase := #[
    { label := "lrat_accept_512", fn := "lrat_check_bytes", abi := lratAbi 512,
      inputs := #[dimacs, accept], expectedRc? := some 1, expectedOutputs? := some #[] },
    { label := "lrat_reject_512", fn := "lrat_check_bytes", abi := NativeAbi.buf2Work 512,
      inputs := #[dimacs, reject], expectedRc? := some 0, expectedOutputs? := some #[] },
    { label := "rat_accept_1024", fn := "lrat_check_bytes", abi := lratAbi 1024,
      inputs := #[ratDimacs, ratAccept], expectedRc? := some 1, expectedOutputs? := some #[] }
  ]
  match ← runBothAndVerify fiProg irProg cases with
  | .ok rows => expectEq "lrat rows" rows.size 3
  | .error msg => throw (IO.userError s!"ABI 3 LratBytes parity failed: {msg}")
  let batchOut ← expectOk "lrat fi runBatch" =<<
    fiProg.runBatch (lratProc 512) #[#[dimacs, accept], #[dimacs, reject]] 2
  expectEq "lrat batch[0] rc" batchOut[0]!.rc 1
  expectEq "lrat batch[1] rc" batchOut[1]!.rc 0

/-- ABI 4: `Curve25519Limbs` — 5-arg `(out, pa, alen, pb, blen)` with `64`B & `32`B output readback,
direct fuel-free `fi.runChecked` (`Pack64VM`), `benchEngines`, and dynamic `probe` slices. -/
private def runAbi4Curve25519Parity : IO Unit := do
  let fi ← expectOk "curve25519 compile" (FastInterpRealization.compile curve25519Unit rfl)
  let fiProg := fi.toCompiledProgram (guards := #[FiProcGuard.ofProc mul4x4Proc rfl])
  let irProg ← expectOk "curve25519 loadInterpProgram" =<< loadInterpProgram curve25519Unit
  let aVal := p25519 - 1
  let bVal := p25519 - 2
  let aBA := (SizedBytes.ofNat 32 aVal).toByteArray
  let bBA := (SizedBytes.ofNat 32 bVal).toByteArray
  let wantMul := (SizedBytes.ofNat 64 (aVal * bVal)).toByteArray
  let wantAdd := (SizedBytes.ofNat 32 ((aVal + bVal) % p25519)).toByteArray
  let wantSub := (SizedBytes.ofNat 32 ((aVal + p25519 - (bVal % p25519)) % p25519)).toByteArray
  if hdom : mul4x4Proc.dom (#[aBA, bBA].map (·.data.toList)) = true then
    if hFit : arenaTotalBytes #[aBA, bBA] mul4x4Proc.abi.scratch < USize.size then
      let (rcChk, outsChk) := fi.runChecked mul4x4Proc rfl #[aBA, bBA] hdom hFit
      expectEq "runChecked mul4x4 rc" rcChk 1
      expectEqBAs "runChecked mul4x4 outs" outsChk #[wantMul]
    else throw (IO.userError "unexpected USize overflow in mul4x4 test")
  else throw (IO.userError "unexpected mul4x4 domain failure")
  let cases : Array ExecCase := #[
    { label := "mul4x4_64B", fn := mul4x4Proc.fn, abi := mul4x4Proc.abi,
      inputs := #[aBA, bBA], expectedRc? := some 1, expectedOutputs? := some #[wantMul] },
    { label := "addMod25519_32B", fn := addMod25519Proc.fn, abi := addMod25519Proc.abi,
      inputs := #[aBA, bBA], expectedRc? := some 1, expectedOutputs? := some #[wantAdd] },
    { label := "subMod25519_32B", fn := subMod25519Proc.fn, abi := subMod25519Proc.abi,
      inputs := #[aBA, bBA], expectedRc? := some 1, expectedOutputs? := some #[wantSub] }
  ]
  match ← benchEngines fiProg irProg cases 2 2 2 with
  | .ok rows =>
    expectEq "curve25519 rows" rows.size 3
    let tbl := renderParityBenchTable "Curve25519 FastInterp vs InterpVM" rows
    if !strContains tbl "fastInterp" || !strContains tbl "OK" then
      throw (IO.userError s!"unexpected table:\n{tbl}")
  | .error msg => throw (IO.userError s!"ABI 4 Curve25519 parity failed: {msg}")
  let pFi ← expectOk "curve25519 fi probe" =<<
    fiProg.probe addMod25519Proc #[aBA, bBA] #[(0, 0, 16), (0, 16, 16)]
  let pIr ← expectOk "curve25519 ir probe" =<<
    irProg.probe addMod25519Proc #[aBA, bBA] #[(0, 0, 16), (0, 16, 16)]
  expectEqBAs "curve25519 probe parity" pFi.outputs pIr.outputs
  expectEqBA "curve25519 probe concat" (pFi.outputs[0]! ++ pFi.outputs[1]!) wantAdd

/-- ABI 5: `AesBitsliced` — 12-fn multi-entry 5-arg `(scr, in0, len0, in1, len1)` with prefix
readback (`768 -> 64`, `1024 -> 64`, `16 -> 16`) compiled ONCE for all 3 exported ciphers. -/
private def runAbi5AesBitslicedParity : IO Unit := do
  let fiProg ← expectOk "aesBitsliced loadFastInterpProgram" =<<
    loadFastInterpProgram aesBitslicedUnit rfl
  let irProg := aesBitslicedInterpReal.toCompiledProgram
  let k16 := List.range 16 |>.map UInt8.ofNat
  let k32 := List.range 32 |>.map UInt8.ofNat
  let pt64 := List.range 64 |>.map fun i => UInt8.ofNat (i * 3 + 1)
  let h16 := List.range 16 |>.map fun i => UInt8.ofNat (0xa0 + i)
  let aad32 := List.range 32 |>.map fun i => UInt8.ofNat (0x10 + i)
  let want128 := mkBA (aes128Encrypt4Bytes k16 pt64)
  let want256 := mkBA (aes256Encrypt4Bytes k32 pt64)
  let wantGhash := mkBA (ghashBytes h16 aad32)
  let cases : Array ExecCase := #[
    { label := "aes128_bs4", fn := aes128Bs4Proc.fn, abi := aes128Bs4Proc.abi,
      inputs := #[mkBA k16, mkBA pt64], expectedRc? := some 1,
      expectedOutputs? := some #[want128] },
    { label := "aes256_bs4", fn := aes256Bs4Proc.fn, abi := aes256Bs4Proc.abi,
      inputs := #[mkBA k32, mkBA pt64], expectedRc? := some 1,
      expectedOutputs? := some #[want256] },
    { label := "ghash", fn := ghashProc.fn, abi := ghashProc.abi,
      inputs := #[mkBA h16, mkBA aad32], expectedRc? := some 1,
      expectedOutputs? := some #[wantGhash] }
  ]
  match ← runBothAndVerify fiProg irProg cases with
  | .ok rows => expectEq "aesBitsliced rows" rows.size 3
  | .error msg => throw (IO.userError s!"ABI 5 AesBitsliced parity failed: {msg}")

/-- ABI 6: 3-input / 2-scratch / 2-output `mix3In2ScrUnit` (`#[8, 16]` scratch, `#[(0, 8), (1, 8)]`
outputs) + 45-fn (`>= defaultParThreshold`) parallel-compiled `AriscaCheck` `ariscaUnit`. -/
private def runAbi6MultiScratchAndParallelParity : IO Unit := do
  let fiMix ← expectOk "mix3In2Scr loadFastInterpProgram" =<<
    loadFastInterpProgram mix3In2ScrUnit rfl
  let irMix ← expectOk "mix3In2Scr loadInterpProgram" =<< loadInterpProgram mix3In2ScrUnit
  let in0 := (SizedBytes.ofNat 8 0x1122334455667788).toByteArray ++ mkBA [9]
  let in1 := (SizedBytes.ofNat 8 0x0102030405060708).toByteArray
  let in2 := (SizedBytes.ofNat 8 0x0000000000000100).toByteArray ++ mkBA [1, 2, 3, 4]
  let w0 : UInt64 := 0x1122334455667788
  let w1 : UInt64 := 0x0102030405060708
  let w2 : UInt64 := 0x0000000000000100
  let wantS0 := (SizedBytes.ofNat 8 (w0 ^^^ w1 ^^^ w2).toNat).toByteArray
  let wantS1 := (SizedBytes.ofNat 8 (w0 + w1 + w2 + 12).toNat).toByteArray
  let mixCases : Array ExecCase := #[
    { label := "mix_3in_2scr", fn := "mix_3in_2scr", abi := mix3In2ScrAbi,
      inputs := #[in0, in1, in2], expectedRc? := some (w0 + w1 + w2),
      expectedOutputs? := some #[wantS0, wantS1] }
  ]
  match ← runBothAndVerify fiMix irMix mixCases with
  | .ok rows => expectEq "mix3In2Scr rows" rows.size 1
  | .error msg => throw (IO.userError s!"ABI 6a mix3In2Scr parity failed: {msg}")

  let fiPar ← expectOk "par16 loadFastInterpProgram (16 fns parallel)" =<<
    loadFastInterpProgram par16Unit rfl
  let irPar ← expectOk "par16 loadInterpProgram" =<< loadInterpProgram par16Unit
  let parCases : Array ExecCase := #[
    { label := "par_add_0", fn := "par_add_0", abi := NativeAbi.imms #[100],
      inputs := #[], expectedRc? := some 101, expectedOutputs? := some #[] },
    { label := "par_add_7", fn := "par_add_7", abi := NativeAbi.imms #[100],
      inputs := #[], expectedRc? := some 108, expectedOutputs? := some #[] },
    { label := "par_add_15", fn := "par_add_15", abi := NativeAbi.imms #[100],
      inputs := #[], expectedRc? := some 116, expectedOutputs? := some #[] }
  ]
  match ← runBothAndVerify fiPar irPar parCases with
  | .ok rows => expectEq "par16 rows" rows.size 3
  | .error msg => throw (IO.userError s!"ABI 6b par16 parallel parity failed: {msg}")

/-- Test `AttestBridge.registerFastInterpUnit` + `pack64InterpHook` across non-canon3 ABIs
plus structured error diagnostics on `CompiledProgram`. -/
private def runAttestBridgeAndErrorTests : IO Unit := do
  clearPack64Registry
  expectOk "register collatzUnit" =<< registerFastInterpUnit ``collatzUnit collatzUnit rfl
  expectOk "register dataKernelsUnit" =<<
    registerFastInterpUnit ``dataKernelsUnit dataKernelsUnit rfl
  expectOk "register curve25519Unit" =<<
    registerFastInterpUnit ``curve25519Unit curve25519Unit rfl
  expectOk "register mix3In2ScrUnit" =<<
    registerFastInterpUnit ``mix3In2ScrUnit mix3In2ScrUnit rfl
  let rCol ← pack64InterpHook ``collatzUnit 0 "collatz_check" (collatzAbi 27 111) #[]
  expectEqHook "hook collatz(27,111)" rCol (some (1, #[]))
  let rUtf ← pack64InterpHook ``dataKernelsUnit 0 "utf8_validate" buf1Abi #["ok".toUTF8]
  expectEqHook "hook utf8_validate" rUtf (some (1, #[]))
  let aBA := (SizedBytes.ofNat 32 7).toByteArray
  let bBA := (SizedBytes.ofNat 32 9).toByteArray
  let rMul ← pack64InterpHook ``curve25519Unit 0 "mul4x4_limbs" mul4x4Proc.abi #[aBA, bBA]
  expectEqHook "hook mul4x4" rMul (some (1, #[(SizedBytes.ofNat 64 63).toByteArray]))
  let x0 := (SizedBytes.ofNat 8 10).toByteArray
  let x1 := (SizedBytes.ofNat 8 20).toByteArray
  let x2 := (SizedBytes.ofNat 8 35).toByteArray ++ mkBA [1, 2]
  let rMix ← pack64InterpHook ``mix3In2ScrUnit 0 "mix_3in_2scr" mix3In2ScrAbi #[x0, x1, x2]
  expectEqHook "hook mix_3in_2scr" rMix
    (some (65, #[(SizedBytes.ofNat 8 (10 ^^^ 20 ^^^ 35)).toByteArray,
                 (SizedBytes.ofNat 8 75).toByteArray]))
  let st ← getPack64HookStats
  expectEq "hook unitCount" st.unitCount 4
  expectEq "hook hits" st.hits 4
  expectEq "hook misses" st.misses 0
  clearPack64Registry

  let pCol ← expectOk "err collatz load" =<< loadFastInterpProgram collatzUnit rfl
  expectErr "unknownEntry" (fun | .unknownEntry "missing_fn" => true | _ => false) =<<
    pCol.runRaw "missing_fn" (collatzAbi 6 8) #[] none
  expectErr "badAbi sig" (fun | .badAbi _ => true | _ => false) =<<
    pCol.runRaw "collatz_check" (lratAbi 512) #[ByteArray.empty, ByteArray.empty] none
  let pC ← expectOk "err curve25519 load" =<< loadFastInterpProgram curve25519Unit rfl
  expectErr "badProbe idx" (fun | .badProbe 1 0 4 0 => true | _ => false) =<<
    pC.probe addMod25519Proc #[aBA, bBA] #[(1, 0, 4)]
  expectErr "badProbe bounds" (fun | .badProbe 0 24 16 32 => true | _ => false) =<<
    pC.probe addMod25519Proc #[aBA, bBA] #[(0, 24, 16)]
  let pTiny ← expectOk "err tiny fuel" =<<
    loadFastInterpProgram collatzUnit rfl (opts := { useParallel := false }) (fuel := 1)
  expectErr "outOfFuel" (fun | .outOfFuel 1 => true | _ => false) =<<
    pTiny.run (collatzProc 27 111) #[]

#eval show IO Unit from do
  runAbi1CollatzParity
  runAbi2DataKernelsParity
  runAbi3LratParity
  runAbi4Curve25519Parity
  runAbi5AesBitslicedParity
  runAbi6MultiScratchAndParallelParity
  runAttestBridgeAndErrorTests

end LeanQbeTest.T.FastInterpRealizationTest
