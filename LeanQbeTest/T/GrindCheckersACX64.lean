/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Examples.GrindCheckers.AC.Proc
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.MainCertSeg
import LeanQbe.T.Native.Std3GuardElab
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.GrindCheckers.AC.Proc
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.Std3GuardElab
meta import LeanQbe.T.MainHints

/-!
# Closed x86-64 Realization & Regression Suite for `GrindCheckers.AC`

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`:
- `acCert`: verified x86-64 compiler certificate for the 15-function `acUnit.mod`.
- `acImg`: kernel-validated `Nat`-literal image (`x64_native_image`).
- `acReal : Realization byteSem acUnit`: closed host-free realization for `["ac_check_bytes"]`.
- `assert_std3` audits across all WP, `NativeProc`, `FastInterp` `Verified6`, `Init.Grind.AC`
  soundness, and x86-64 realization declarations.
- Regression tests exercising Mode 0 (`Assoc`, `AC`, `ACD`, `ACI`, `ACDI`), Mode 1 (`ACChain_10`
  and AC superposition), and negative cases on `acVerified6` (`SlotAlloc`+`Fuse`+`Pack64`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.GrindCheckersACX64

open Lean.Grind.AC
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.FastInterp
open LeanQbe.T.Native.Std3Guard
open LeanQbe.T.Examples.GrindCheckers.AC
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

/-! ## 1. Closed x86-64 Realization (`acReal`) -/

open scoped LeanQbe.T in
linked_seg_cert! acCert
  x64Target x64Layout x64LegalTarget x64LabelClean acUnit.mod (hints := live) (chunkSize := 3)

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image acImg := acCert.code exports ["ac_check_bytes"]

public theorem ac_abiClean : abiClean acCert.code = true := by
  t_kernel_rfl

public theorem ac_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + acImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (acImg.hostOf base).prog = true := by
  intro base hfit
  change noBareRelLabelProg (x64V2HostOfCheck acImg.check base).prog = true
  rw [(checkImage_loaded acImg.check base hfit).1]
  t_kernel_rfl

private noncomputable def acRealRaw : Realization byteSem acUnit :=
  realizeLinked acUnit acCert (by decide)
    acImg ["ac_check_bytes"] (ImageOk.of_checkValidNat acImg.valid)
    acImg.hostOf acImg.loaded ac_abiClean ac_noBareRelLabel

public theorem acReal_lift :
    ∀ {fn abi dom post}, fn ∈ (["ac_check_bytes"] : List Sym) →
      QbeCallSpec acUnit fn abi dom post → acImg.Spec byteSem dom fn abi post :=
  acRealRaw.lift

/-- Closed host-free x86-64 realization of `acUnit` (`0` build hypotheses, `<= std3`,
`@[expose, native_realization]` with `O(1)` `image`/`exports` projections and opaque `Prop`
proof field `acReal_lift` so `runAttested` never unfolds `acCert` in the kernel). -/
@[expose, native_realization] public def acReal : Realization byteSem acUnit :=
  Realization.mk acImg ["ac_check_bytes"] acReal_lift

/-- Closed host-free x86-64 `CodeImage.Spec` (`byteSem`) for `ac_check_bytes`. -/
public theorem ac_x64_spec (workLen : Nat := 4096) :
    acImg.Spec byteSem (acDom workLen) "ac_check_bytes" (acAbi workLen) acPost :=
  acReal.lift List.mem_cons_self (ac_callSpec workLen)

/-- Consistency: no contract of `ac_check_bytes` is vacuous. -/
public theorem ac_x64_consistent {workLen : Nat} (hw : workLen ≤ maxNativeArenaBytes) :
    ¬ QbeCallSpec acUnit "ac_check_bytes" (acAbi workLen) (acDom workLen) (fun _ _ => False) :=
  acReal.consistent (P := acProc workLen) (ins := #[ [], [] ]) List.mem_cons_self (acDom_empty hw)

/-- Totality: every valid `workLen` has an x86-64 `byteSem` run satisfying `acPost`. -/
public theorem ac_x64_exists_returns {workLen : Nat} (hw : workLen ≤ maxNativeArenaBytes) :
    ∃ obs, acImg.Returns byteSem "ac_check_bytes" (acAbi workLen) #[ [], [] ] obs ∧
      (acProc workLen).Returns #[ [], [] ] obs ∧ acPost #[ [], [] ] obs :=
  acReal.exists_returns (P := acProc workLen) List.mem_cons_self (acDom_empty hw)

/-! ## 2. `std3` Axiom & Hygiene Guard -/

assert_std3 acModule_ok
assert_std3 ac_callSpec
assert_std3 ac_spec6At
assert_std3 ac_check_sound
assert_std3 ac_norm_eq_sound
assert_std3 ac_norm_a_sound
assert_std3 ac_norm_ac_sound
assert_std3 ac_norm_acd_sound
assert_std3 ac_norm_aci_sound
assert_std3 ac_norm_acdi_sound
assert_std3 ac_chain_sound
assert_std3 ac_chain_unsat_sound
assert_std3 acReal
assert_std3 ac_x64_spec
assert_std3 ac_x64_consistent
assert_std3 ac_x64_exists_returns

run_meta do
  for thm in [``acVerified6, ``ac_fastinterp_sound,
      ``ac_fastinterp_norm_eq_sound, ``ac_fastinterp_chain_sound] do
    for ax in ← Lean.collectAxioms thm do
      unless allowedStd3Axioms.contains ax do
        throwError "{thm}: unexpected axiom outside std3: {ax}"

/-! ## 3. End-to-End `FastInterp` (`SlotAlloc` + `Fuse` + `Pack64`) Functional Tests -/

meta section

private def mkLeftChain : List Nat → Lean.Grind.AC.Expr
  | [] => .var 0
  | [v] => .var v
  | v :: rest => rest.foldl (fun acc x => .op acc (.var x)) (.var v)

private def mkRightChain : List Nat → Lean.Grind.AC.Expr
  | [] => .var 0
  | [v] => .var v
  | v :: rest => .op (.var v) (mkRightChain rest)

private def runAcFi (probBA certBA : ByteArray) (workLen : Nat := 4096) : Lean.MetaM UInt64 := do
  match hC : FastInterp.compile ac_module with
  | .error e => throwError "FastInterp.compile failed: {repr e}"
  | .ok _ =>
    let V := acVerified6 hC
    let pp := V.pack64
    if hPre : probBA.data.toList.length < 2 ^ 60 ∧ certBA.data.toList.length < 2 ^ 60 ∧
        workLen < 2 ^ 60 then
      if hFit : probBA.size + certBA.size + workLen < USize.size then
        return runFastInterpPackedRc V pp probBA certBA workLen hPre hFit
      else
        throwError "buffer size exceeds USize.size"
    else
      throwError "AcFiPre violated"

private def assertRc (label : String) (got expected : UInt64) : Lean.MetaM Unit := do
  unless got == expected do
    throwError "AC test '{label}' failed: got rc={got}, expected rc={expected}"

run_meta do
  let empty := ByteArray.empty
  -- 1. Mode 0: Assoc only (flags = 0)
  let pAssocOk := encodeAcNormProbBA 0 (mkLeftChain [1, 2, 3, 4]) (mkRightChain [1, 2, 3, 4])
  assertRc "Mode0 Assoc ok" (← runAcFi pAssocOk empty) 1
  let pAssocFail := encodeAcNormProbBA 0 (.op (.var 1) (.var 2)) (.op (.var 2) (.var 1))
  assertRc "Mode0 Assoc rejects comm" (← runAcFi pAssocFail empty) 0

  -- 2. Mode 0: AC (flags = 1)
  let vars12 := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
  let pAcOk := encodeAcNormProbBA 1 (mkLeftChain vars12) (mkRightChain vars12.reverse)
  assertRc "Mode0 AC 12-var perm ok" (← runAcFi pAcOk empty) 1
  let pAcFail := encodeAcNormProbBA 1 (mkLeftChain vars12) (mkRightChain (13 :: vars12.drop 1))
  assertRc "Mode0 AC mismatch rejected" (← runAcFi pAcFail empty) 0

  -- 3. Mode 0: ACD (flags = 3, IdempotentOp)
  let lhsDup := Lean.Grind.AC.Expr.op (.op (.var 2) (.var 1)) (.var 2)
  let rhsDup := Lean.Grind.AC.Expr.op (.var 1) (.op (.var 2) (.var 1))
  assertRc "Mode0 ACD ok" (← runAcFi (encodeAcNormProbBA 3 lhsDup rhsDup) empty) 1
  assertRc "Mode0 AC rejects dup" (← runAcFi (encodeAcNormProbBA 1 lhsDup rhsDup) empty) 0

  -- 4. Mode 0: ACI (flags = 5, LawfulIdentity 0)
  let lhsId := Lean.Grind.AC.Expr.op (.op (.var 0) (.var 2)) (.op (.var 1) (.var 0))
  let rhsId := Lean.Grind.AC.Expr.op (.var 1) (.var 2)
  assertRc "Mode0 ACI ok" (← runAcFi (encodeAcNormProbBA 5 lhsId rhsId) empty) 1
  assertRc "Mode0 ACI all-zero ok"
    (← runAcFi (encodeAcNormProbBA 5 (.op (.var 0) (.var 0)) (.var 0)) empty) 1
  assertRc "Mode0 AC rejects erase0" (← runAcFi (encodeAcNormProbBA 1 lhsId rhsId) empty) 0

  -- 5. Mode 0: ACDI (flags = 7, all four laws)
  let lhsAll := Lean.Grind.AC.Expr.op (.op (.var 0) (.var 2)) (.op (.var 1) (.op (.var 2) (.var 0)))
  assertRc "Mode0 ACDI ok" (← runAcFi (encodeAcNormProbBA 7 lhsAll rhsId) empty) 1

  -- 6. Mode 1: ACChain_10 (10 hypotheses: op y_i z_i = y_{i+1})
  let mut hyps10 : Array (Lean.Grind.AC.Expr × Lean.Grind.AC.Expr) := #[]
  let mut steps10 : Array AcStepCert := #[]
  for i in [0:10] do
    let yi := i + 1
    let zi := i + 12
    let yi1 := i + 2
    hyps10 := hyps10.push (.op (.var yi) (.var zi), .var yi1)
    let mut suf : Array UInt32 := #[]
    for j in [i + 1 : 10] do
      suf := suf.push (UInt32.ofNat (j + 12))
    steps10 := steps10.push { hypIdx := UInt32.ofNat i, dir := 0, pre := #[], suf }
  let chainLhs := mkLeftChain ([1] ++ (List.range 10).map (· + 12))
  let chainProb := encodeAcChainProbBA 1 chainLhs (.var 11) hyps10
  let chainCert := encodeAcChainCertBA steps10
  assertRc "Mode1 ACChain_10 ok" (← runAcFi chainProb chainCert) 1
  let badCert := encodeAcChainCertBA (steps10.pop)
  assertRc "Mode1 incomplete chain rejected" (← runAcFi chainProb badCert) 0

  -- 7. Mode 1: Superposition (h0: x1*x2 = x4, h1: x2*x3 = x5 => x4*x3 = x1*x5)
  let supHyps := #[
    (Lean.Grind.AC.Expr.op (.var 1) (.var 2), Lean.Grind.AC.Expr.var 4),
    (Lean.Grind.AC.Expr.op (.var 2) (.var 3), Lean.Grind.AC.Expr.var 5)
  ]
  let supSteps : Array AcStepCert := #[
    { hypIdx := 0, dir := 1, pre := #[], suf := #[3] },
    { hypIdx := 1, dir := 0, pre := #[1], suf := #[] }
  ]
  let supProb := encodeAcChainProbBA 1 (.op (.var 4) (.var 3)) (.op (.var 1) (.var 5)) supHyps
  assertRc "Mode1 AC superposition ok" (← runAcFi supProb (encodeAcChainCertBA supSteps)) 1

end

end LeanQbeTest.T.GrindCheckersACX64
