/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitKissatWitEnv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatFileBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicCore
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arbitrary-Circuit Live Kissat `lk_sf_v2_check_decl_hooks` — Shard 1: Pure Semantic, Typing,
  Cache-Invariant, & Full-CIC `.thmDecl` Base (`SingleFile/UnivV2ArbCircuitDeclHooksBase`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option framecalc.check true`, `set_option autoImplicit false`, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open
`structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Generalizes MR 220's `UnivV2LiveKissatFileBase` to **ARBITRARY `BVP1` circuits
`(progBytes fuelBytes : List UInt8) (pinWorkCap stubRet : Nat)`**:
1. Parameterized target theorem family (`akfCallExpr`, `akfThmType`, `akfThmVal`, `akfValTy`,
   `akfThm`, `akfThmDecl`) encoding
   `Eq.{1} Nat (evalNativeBinRc "bv_solve_bytes_buf" (ByteArray.mk progNat) (ByteArray.mk fuelNat)
   workCap NativeBinWp.mk_bv_unsat) claimRet := Eq.refl.{1} Nat claimRet` for arbitrary fresh
   `thmNm : LkName` and arbitrary `claimRet : Nat` (NOT assumed `= 20` or `= stubRet`!).
2. Deterministic canonical inference map (`akfExpectedTy progNat fuelNat workCap`) and sound TC
   cache invariant (`AkfCacheInv progNat fuelNat workCap`) over `SfTcCaches` (`mInfer`,
   `mInferOnly`, empty `mWhnf`, empty `mFail`, sound `mDefEq`).
3. Pure Full-CIC typing, forced equality `claimRet = stubRet`, arbitrary-circuit UNSAT soundness
   (`claimRet = 20 → ∀ e, BVProg.parse progBytes = some e → e.Unsat`), arbitrary-circuit SAT
   rejection (`(∃ e, BVProg.parse progBytes = some e ∧ ¬ e.Unsat) → claimRet = 20 → False`),
   and `.thmDecl` environment extension (`akfThm_tr_and_types`,
   `akfThm_claimRet_eq_stubRet_of_defEq`, `akfThm_claimRet_ne_stubRet_not_defEq`,
   `akfThm_addConst_fullCic`).
4. Concrete `KfEqEnvOk`, `RespectsStdHooks`, and `lkenvArbKissat.addConst` helpers for arbitrary
   circuits + `akf_concrete_3circuits_pure_witness` across `kissatXorSelfProgBytes` (`144` B),
   `kissatUnsatProgBytes` (`168` B), and SAT negative control `kissatSatProgBytes` (`104` B)!
-/

set_option autoImplicit false
set_option framecalc.check true

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / RiscV imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2ArbCircuitDeclHooksBase leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitDeclHooksBase

open LeanQbe.T hiding VEnv
open LeanQbe.T.Native LeanQbe.T.Native.NatBytes
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Native.BvSolve LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.LeanKernel
open Core.Spec Core.ProofsTwoZone
open Env.Spec Env.ProofsEnv Env.DeclCicBridge
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore
open ConcreteWitnesses KissatWitness NativeBinWp NativeBinMulti
open UnivHeapDen hiding LkHeapDen
open UnivKissat10ModeVStepsAccel (kissatFuelBA bvSolve_kissatUnsat_alignedSlabIndep_20)
open UnivTcCicEnvWpInv (SfTcCaches)
open UnivTcCicEnvWpCacheBase (sfGetMap sfGetPset)
open UnivTcFullCicBase (WFStd3CastB AddDeclCastB wfStd3CastB_model_exists_cast
  wfStd3CastB_consistent_bounded)
open UnivTcFullCicCastEnv (TrEnvCastB trEnvCastB_addConst_cic)
open UnivMetaCicCore (str_lit_ty_of_stdString)
open UnivMetaIndPreserveStepCore (budAddConst budAddDefn)
open UnivMetaIndPreserveWitnessHelpers (lkEqIndValW lkEqReflValW)
open UnivMetaIndPreserveWitness (vNameUInt64W)
open UnivKissatGEnvEnv (vNameByteArray vNameNativeBinWp vNameNativeBinWpCtor vNameEvalNativeBinRc
  vNameBvSolveRc vBAExpr ocKissat10)
open UnivV2AccelSoundBase (lkV2BaMkApp)
open UnivV2PinDynSem (kissatWorkCap8K kwPinEvalNbType lkSfEnvPassesPins VEnvHasNatRec1
  VEnvHasByteArrayRec1 VEnvHasNativeBinWpRec0 trNatLit_inj_of_envModel)
open UnivV2QuotAndNonIndSoundDeclContains (LkEnvContainsDecl VEnvContainsDecl
  lkEnvContainsDecl_thm_of_addConst lkEnvContainsDecl_to_vEnv)
open UnivV2LiveKissatToCicWitEnv (we_renameCtor1XtoA budStr1 budStr2 budStr3 budStr4 budStr5
  budStr6 budStr7Param budStr8Param budStr9Param vWpDeclStrLit)
open UnivV2LiveKissatFileBase (kfEq1PiTy kfEqRefl1PiTy kfEvPi1 kfEvApp1 KfEqEnvOk)
open UnivV2ArbCircuitKissatPin
open UnivV2ArbCircuitKissatBase
open UnivV2ArbCircuitKissatWitEnv

/-! ## 1. Arbitrary-Circuit Target Theorem Expressions, Declarations, & Expected Types -/

public section

/-- Parameterized `LkExpr` 5-arg `evalNativeBinRc` call for arbitrary
`(progNat fuelNat workCap : Nat)`. -/
@[expose] def akfCallExpr (progNat fuelNat workCap : Nat) : LkExpr :=
  lkMkAppSpine (.const (lkStrName1 "evalNativeBinRc") [])
    [.lit (.strVal "bv_solve_bytes_buf".toUTF8.data.toList),
     lkV2BaMkApp (.lit (.natVal progNat)),
     lkV2BaMkApp (.lit (.natVal fuelNat)),
     .lit (.natVal workCap),
     .const (lkStrName2 "NativeBinWp" "mk_bv_unsat") []]

/-- Exact `VExpr` translation of `akfCallExpr progNat fuelNat workCap`. -/
@[expose] def akfCallVExpr (progNat fuelNat workCap : Nat) : VExpr :=
  VExpr.apps (.const vNameEvalNativeBinRc [])
    [trStrLit "bv_solve_bytes_buf".toUTF8.data.toList,
     vBAExpr progNat, vBAExpr fuelNat, trNatLit workCap,
     .const vNameNativeBinWpCtor []]

/-- Parameterized target theorem type `Eq.{1} Nat (akfCallExpr progNat fuelNat workCap) claimRet`
for arbitrary `claimRet : Nat`. -/
@[expose] def akfThmType (progNat fuelNat workCap claimRet : Nat) : LkExpr :=
  .app (.app (.app (.const (lkStrName1 "Eq") [.succ .zero]) (.const (lkStrName1 "Nat") []))
    (akfCallExpr progNat fuelNat workCap)) (.lit (.natVal claimRet))

/-- Exact `VExpr` translation of `akfThmType progNat fuelNat workCap claimRet`. -/
@[expose] def akfThmTypeV (progNat fuelNat workCap claimRet : Nat) : VExpr :=
  VExpr.apps (.const vNameEq [.succ .zero])
    [.const vNameNat [], akfCallVExpr progNat fuelNat workCap, trNatLit claimRet]

/-- Parameterized target theorem proof term `Eq.refl.{1} Nat claimRet`. -/
@[expose] def akfThmVal (claimRet : Nat) : LkExpr :=
  .app (.app (.const (lkStrName2 "Eq" "refl") [.succ .zero]) (.const (lkStrName1 "Nat") []))
    (.lit (.natVal claimRet))

/-- Exact `VExpr` translation of `akfThmVal claimRet`. -/
@[expose] def akfThmValV (claimRet : Nat) : VExpr :=
  VExpr.apps (.const vNameEqRefl [.succ .zero]) [.const vNameNat [], trNatLit claimRet]

/-- Inferred type of `akfThmVal claimRet`: `Eq.{1} Nat claimRet claimRet`. -/
@[expose] def akfValTy (claimRet : Nat) : LkExpr :=
  .app (.app (.app (.const (lkStrName1 "Eq") [.succ .zero]) (.const (lkStrName1 "Nat") []))
    (.lit (.natVal claimRet))) (.lit (.natVal claimRet))

/-- Exact `VExpr` translation of `akfValTy claimRet`. -/
@[expose] def akfValTyV (claimRet : Nat) : VExpr :=
  VExpr.apps (.const vNameEq [.succ .zero])
    [.const vNameNat [], trNatLit claimRet, trNatLit claimRet]

/-- Parameterized `LkTheoremVal` for
`thmNm : Eq.{1} Nat (akfCallExpr progNat fuelNat workCap) claimRet := Eq.refl.{1} Nat claimRet`. -/
@[expose] def akfThm (progNat fuelNat workCap : Nat) (thmNm : LkName)
    (claimRet : Nat) : LkTheoremVal :=
  { toConstantVal :=
      { name := thmNm, levelParams := [], type := akfThmType progNat fuelNat workCap claimRet }
  , value := akfThmVal claimRet
  , all := [] }

/-- Parameterized `LkDecl` `.thmDecl (akfThm progNat fuelNat workCap thmNm claimRet)`. -/
@[expose] def akfThmDecl (progNat fuelNat workCap : Nat) (thmNm : LkName)
    (claimRet : Nat) : LkDecl :=
  .thmDecl (akfThm progNat fuelNat workCap thmNm claimRet)

/-- Canonical instantiated `Eq.{1} Nat` Pi type: `∀ (x : Nat) (x : Nat), Prop`. -/
@[expose] def akfEq1NatPi1 : LkExpr :=
  let bx := lkStrName1 "x"; let eNat := LkExpr.const (lkStrName1 "Nat") []
  .forallE bx eNat (.forallE bx eNat (.sort .zero) .default) .default

/-- Canonical instantiated `Eq.{1} Nat a` Pi type: `∀ (x : Nat), Prop`. -/
@[expose] def akfEq1NatPi2 : LkExpr :=
  .forallE (lkStrName1 "x") (.const (lkStrName1 "Nat") []) (.sort .zero) .default

/-- Canonical instantiated `Eq.refl.{1} Nat` Pi type. -/
@[expose] def akfEqRefl1NatPi : LkExpr :=
  let bx := lkStrName1 "x"; let eNat := LkExpr.const (lkStrName1 "Nat") []
  .forallE bx eNat
    (.app (.app (.app (.const (lkStrName1 "Eq") [.succ .zero]) eNat) (.bvar 0)) (.bvar 0))
    .default

/-- Parameterized partial-application Pi types `akfEvPi2..4` along `akfCallExpr`. -/
@[expose] def akfEvPi2 (progNat : Nat) : LkExpr :=
  let eBA := LkExpr.const (lkStrName1 "ByteArray") []
  let eU64 := LkExpr.const (lkStrName1 "UInt64") []
  let eSym := LkExpr.lit (.strVal "bv_solve_bytes_buf".toUTF8.data.toList)
  let eB0 := lkV2BaMkApp (.lit (.natVal progNat))
  let eWp := LkExpr.app (.app (.app (.app (.const (lkStrName1 "NativeBinWp") []) eSym) eB0)
    (.bvar 1)) (.bvar 0)
  .forallE (lkStrName1 "b1") eBA
    (.forallE (lkStrName1 "w") eU64 (.forallE (lkStrName1 "h") eWp eU64 .default) .default)
    .default

@[expose] def akfEvPi3 (progNat fuelNat : Nat) : LkExpr :=
  let eU64 := LkExpr.const (lkStrName1 "UInt64") []
  let eSym := LkExpr.lit (.strVal "bv_solve_bytes_buf".toUTF8.data.toList)
  let eB0 := lkV2BaMkApp (.lit (.natVal progNat))
  let eB1 := lkV2BaMkApp (.lit (.natVal fuelNat))
  let eWp := LkExpr.app (.app (.app (.app (.const (lkStrName1 "NativeBinWp") []) eSym) eB0) eB1)
    (.bvar 0)
  .forallE (lkStrName1 "w") eU64 (.forallE (lkStrName1 "h") eWp eU64 .default) .default

@[expose] def akfEvPi4 (progNat fuelNat workCap : Nat) : LkExpr :=
  .forallE (lkStrName1 "h") (kwPinWpCtorTypeArb progNat fuelNat workCap)
    (.const (lkStrName1 "UInt64") []) .default

/-- Parameterized partial applications `akfEvApp2..4` along `akfCallExpr`. -/
@[expose] def akfEvApp2 (progNat : Nat) : LkExpr :=
  .app kfEvApp1 (lkV2BaMkApp (.lit (.natVal progNat)))

@[expose] def akfEvApp3 (progNat fuelNat : Nat) : LkExpr :=
  .app (akfEvApp2 progNat) (lkV2BaMkApp (.lit (.natVal fuelNat)))

@[expose] def akfEvApp4 (progNat fuelNat workCap : Nat) : LkExpr :=
  .app (akfEvApp3 progNat fuelNat) (.lit (.natVal workCap))

/-- Deterministic canonical inferred type for every subexpression encountered while checking
`akfThmDecl progNat fuelNat workCap thmNm claimRet`. -/
@[expose] def akfExpectedTy (progNat fuelNat workCap : Nat) (e : LkExpr) : Option LkExpr :=
  let eNat := LkExpr.const (lkStrName1 "Nat") []
  let eStr := LkExpr.const (lkStrName1 "String") []
  let eBA := LkExpr.const (lkStrName1 "ByteArray") []
  let eU64 := LkExpr.const (lkStrName1 "UInt64") []
  let eSort1 := LkExpr.sort (.succ .zero)
  match e with
  | .sort u => some (.sort u.succ)
  | .lit (.natVal _) => some eNat
  | .lit (.strVal _) => some eStr
  | .const nm [] =>
    if nm == lkStrName1 "Nat" then some eSort1
    else if nm == lkStrName1 "UInt64" then some eSort1
    else if nm == lkStrName1 "String" then some eSort1
    else if nm == lkStrName1 "ByteArray" then some eSort1
    else if nm == lkStrName2 "ByteArray" "mk" then
      some (.forallE (lkStrName1 "a") eNat eBA .default)
    else if nm == lkStrName2 "NativeBinWp" "mk_bv_unsat" then
      some (kwPinWpCtorTypeArb progNat fuelNat workCap)
    else if nm == lkStrName1 "evalNativeBinRc" then some kwPinEvalNbType
    else none
  | .const nm [.succ .zero] =>
    if nm == lkStrName1 "Eq" then some kfEq1PiTy
    else if nm == lkStrName2 "Eq" "refl" then some kfEqRefl1PiTy
    else none
  | .app f a =>
    if f == .const (lkStrName2 "ByteArray" "mk") [] then
      match a with | .lit (.natVal _) => some eBA | _ => none
    else if f == .const (lkStrName1 "evalNativeBinRc") [] ∧
        a == .lit (.strVal "bv_solve_bytes_buf".toUTF8.data.toList) then
      some kfEvPi1
    else if f == kfEvApp1 ∧ a == lkV2BaMkApp (.lit (.natVal progNat)) then
      some (akfEvPi2 progNat)
    else if f == akfEvApp2 progNat ∧ a == lkV2BaMkApp (.lit (.natVal fuelNat)) then
      some (akfEvPi3 progNat fuelNat)
    else if f == akfEvApp3 progNat fuelNat ∧ a == .lit (.natVal workCap) then
      some (akfEvPi4 progNat fuelNat workCap)
    else if f == akfEvApp4 progNat fuelNat workCap ∧
        a == .const (lkStrName2 "NativeBinWp" "mk_bv_unsat") [] then
      some eU64
    else if f == .const (lkStrName1 "Eq") [.succ .zero] ∧ a == eNat then
      some akfEq1NatPi1
    else if f == .app (.const (lkStrName1 "Eq") [.succ .zero]) eNat then
      if a == akfCallExpr progNat fuelNat workCap then some akfEq1NatPi2
      else match a with | .lit (.natVal _) => some akfEq1NatPi2 | _ => none
    else if f == .app (.app (.const (lkStrName1 "Eq") [.succ .zero]) eNat)
        (akfCallExpr progNat fuelNat workCap) then
      match a with | .lit (.natVal _) => some (.sort .zero) | _ => none
    else match f with
      | .app (.app (.const nm [.succ .zero]) u) (.lit (.natVal _)) =>
        if nm == lkStrName1 "Eq" ∧ u == eNat then
          match a with | .lit (.natVal _) => some (.sort .zero) | _ => none
        else none
      | .const nm [.succ .zero] =>
        if nm == lkStrName2 "Eq" "refl" ∧ a == eNat then some akfEqRefl1NatPi else none
      | .app (.const nm [.succ .zero]) u =>
        if nm == lkStrName2 "Eq" "refl" ∧ u == eNat then
          match a with | .lit (.natVal n) => some (akfValTy n) | _ => none
        else none
      | _ => none
  | _ => none

/-- Sound TC cache invariant over `SfTcCaches` maintained across ALL 5 adapter calls during
`lk_env_add_decl` on `akfThmDecl progNat fuelNat workCap thmNm claimRet`. -/
@[expose] def AkfCacheInv (progNat fuelNat workCap : Nat)
    (bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (H : LkHeapMap) (cs : SfTcCaches) : Prop :=
  (∀ ent ∈ (sfGetMap cs .infer).es, ent.state ≠ 0#32 →
    ∃ kE vE, LiveExprIn H ent.key kE ∧ LiveExprIn H ent.val vE ∧
      akfExpectedTy progNat fuelNat workCap kE = some vE) ∧
  (∀ ent ∈ (sfGetMap cs .inferOnly).es, ent.state ≠ 0#32 →
    ∃ kE vE, LiveExprIn H ent.key kE ∧ LiveExprIn H ent.val vE ∧
      akfExpectedTy progNat fuelNat workCap kE = some vE) ∧
  ((sfGetMap cs .whnf).cap = 0#64 ∧ (sfGetMap cs .whnf).es = []) ∧
  ((sfGetPset cs .fail).cap = 0#64 ∧ (sfGetPset cs .fail).es = []) ∧
  (∀ ent ∈ (sfGetPset cs .defEq).es, ent.state ≠ 0#64 →
    ∃ aE bE a' b' T,
      LiveExprIn H ent.a aE ∧ LiveExprIn H ent.b bE ∧
      TrExprS env lkenv [] .empty aE a' ∧ TrExprS env lkenv [] .empty bE b' ∧
      IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] a' b' T)

/-- Empty caches satisfy `AkfCacheInv` unconditionally. -/
theorem akfCacheInv_of_empty {progNat fuelNat workCap : Nat} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {H : LkHeapMap} {cs : SfTcCaches}
    (h0 : (sfGetMap cs .infer).es = []) (h1 : (sfGetMap cs .inferOnly).es = [])
    (h2 : (sfGetMap cs .whnf).cap = 0#64 ∧ (sfGetMap cs .whnf).es = [])
    (h3 : (sfGetPset cs .fail).cap = 0#64 ∧ (sfGetPset cs .fail).es = [])
    (h4 : (sfGetPset cs .defEq).es = []) :
    AkfCacheInv progNat fuelNat workCap bud env oc lkenv H cs :=
  ⟨fun _ hm => (by rw [h0] at hm; cases hm),
   fun _ hm => (by rw [h1] at hm; cases hm),
   h2, h3,
   fun _ hm => (by rw [h4] at hm; cases hm)⟩

end

/-! ## 2. Pure Full-CIC Typing, Forced `claimRet = stubRet`, & `.thmDecl` Step -/

private theorem akfb_tr_eq_ty {env : Spec.VEnv} {lkenv : LkEnv} {e' : VExpr}
    (h : TrExprS env lkenv [lkStrName1 "u"] .empty lkEqIndValW.toConstantVal.type e') :
    e' = .forallE (.sort (.param 0))
      (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))) := by
  dsimp only [lkEqIndValW] at h
  cases h with | forallE h1 h2 =>
    cases h1 with | sort hu1 =>
      simp [lkLevelToVLevel, lkLookupParamIdx] at hu1; subst hu1
      cases h2 with | forallE h3 h4 =>
        cases h3 with | bvar hb3 =>
          simp [VLCtx.pushLam, VLCtx.lookupBVar, vLCtxLookupBVar] at hb3; subst hb3
          cases h4 with | forallE h5 h6 =>
            cases h5 with | bvar hb5 =>
              simp [VLCtx.pushLam, VLCtx.lookupBVar, vLCtxLookupBVar] at hb5; subst hb5
              cases h6 with | sort hu6 => cases hu6; rfl

private theorem akfb_tr_eqRefl_ty {env : Spec.VEnv} {lkenv : LkEnv} {e' : VExpr}
    (h : TrExprS env lkenv [lkStrName1 "u"] .empty lkEqReflValW.toConstantVal.type e') :
    e' = .forallE (.sort (.param 0))
      (.forallE (.bvar 0)
        (.app (.app (.app (.const vNameEq [.param 0]) (.bvar 1)) (.bvar 0)) (.bvar 0))) := by
  dsimp only [lkEqReflValW] at h
  cases h with | forallE h1 h2 =>
    cases h1 with | sort hu1 =>
      simp [lkLevelToVLevel, lkLookupParamIdx] at hu1; subst hu1
      cases h2 with | forallE h3 h4 =>
        cases h3 with | bvar hb3 =>
          simp [VLCtx.pushLam, VLCtx.lookupBVar, vLCtxLookupBVar] at hb3; subst hb3
          cases h4 with | app h5 h6 =>
            cases h6 with | bvar hb6 =>
              simp [VLCtx.pushLam, VLCtx.lookupBVar, vLCtxLookupBVar] at hb6; subst hb6
              cases h5 with | app h7 h8 =>
                cases h8 with | bvar hb8 =>
                  simp [VLCtx.pushLam, VLCtx.lookupBVar, vLCtxLookupBVar] at hb8; subst hb8
                  cases h7 with | app h9 h10 =>
                    cases h10 with | bvar hb10 =>
                      simp [VLCtx.pushLam, VLCtx.lookupBVar, vLCtxLookupBVar] at hb10; subst hb10
                      cases h9 with | const hus =>
                        simp [lkLevelsToVLevels, lkLevelToVLevel, lkLookupParamIdx] at hus
                        subst hus; rfl

private theorem akfb_level_inst_nil : ∀ l : VLevel, l.WF 0 → l.inst [] = l
  | .zero, _ => rfl
  | .succ l, h => by simp [VLevel.inst, akfb_level_inst_nil l h]
  | .max a b, ⟨ha, hb⟩ => by simp [VLevel.inst, akfb_level_inst_nil a ha, akfb_level_inst_nil b hb]
  | .imax a b, ⟨ha, hb⟩ => by
      simp [VLevel.inst, akfb_level_inst_nil a ha, akfb_level_inst_nil b hb]
  | .param _, h => absurd h (Nat.not_lt_zero _)

private theorem akfb_expr_instL_nil : ∀ e : VExpr, e.LevelWF 0 → e.instL [] = e
  | .bvar _, _ => rfl
  | .sort l, h => by simp [VExpr.instL, akfb_level_inst_nil l h]
  | .const c ls, h => by
    simp only [VExpr.instL]; congr 1
    induction ls with
    | nil => rfl
    | cons l rest ih =>
      simp only [List.map_cons]
      exact congr (congrArg List.cons (akfb_level_inst_nil l (h l List.mem_cons_self)))
        (ih fun l' hl' => h l' (List.mem_cons_of_mem l hl'))
  | .app f a, ⟨hf, ha⟩ => by
      simp [VExpr.instL, akfb_expr_instL_nil f hf, akfb_expr_instL_nil a ha]
  | .lam A b, ⟨hA, hb⟩ => by
      simp [VExpr.instL, akfb_expr_instL_nil A hA, akfb_expr_instL_nil b hb]
  | .forallE A B, ⟨hA, hB⟩ => by
      simp [VExpr.instL, akfb_expr_instL_nil A hA, akfb_expr_instL_nil B hB]

private theorem akfb_const_hasType {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {c : VName} {ci : VConstant} {ls : List VLevel}
    (hc : env.constants c = some ci) (hl : ls.length = ci.uvars)
    (hw : ∀ l ∈ ls, l.WF 0) (hok : bud.okConst c (ls.map (VLevel.eval (fun _ => 0)))) :
    HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] (.const c ls) (ci.type.instL ls) :=
  .constDF hc hl hl hw hw (VLevel.listEquiv_refl ls) hok

private theorem akfb_trNatLit_hasType {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hNat : VEnvHasNatRec1 bud env) :
    ∀ n : Nat,
      HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
        (trNatLit n) (.const vNameNat [])
  | 0 => akfb_const_hasType (ls := []) hNat.2.1 rfl (fun _ h => nomatch h) hNat.2.2.2.2.2.2.2.1
  | n + 1 =>
    .appDF (akfb_const_hasType (ls := []) hNat.2.2.1 rfl (fun _ h => nomatch h)
      hNat.2.2.2.2.2.2.2.2.1) (akfb_trNatLit_hasType hNat n)

private theorem akfb_vBAExpr_hasType {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hNat : VEnvHasNatRec1 bud env) (hBa : VEnvHasByteArrayRec1 bud env) (n : Nat) :
    HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (vBAExpr n) (.const vNameByteArray []) :=
  .appDF (akfb_const_hasType (ls := []) hBa.2.2.1 rfl (fun _ h => nomatch h) hBa.2.2.2.2.2.2.2.1)
    (akfb_trNatLit_hasType hNat n)

private theorem akfb_trNatLit_u64_hasType {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {progNat fuelNat workCap : Nat}
    (hNat : VEnvHasNatRec1 bud env)
    (hWp : VEnvHasNativeBinWpRec0 bud env
      (trStrLit "bv_solve_bytes_buf".toUTF8.data.toList) progNat fuelNat workCap) (n : Nat) :
    HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (trNatLit n) (.const vNameUInt64W []) := by
  have hEq : IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (.const vNameUInt64W []) (.const vNameNat []) (.sort (.succ .zero)) :=
    .extra (ls := []) hWp.2.2.2.1 rfl (fun _ h => nomatch h) hWp.2.2.2.2.2.2.2.2.2.1
  exact .defeq (u := .succ .zero) (by decide) (.symm hEq) (akfb_trNatLit_hasType hNat n)

private theorem akfb_const_wf0 {c : VName} {ls : List VLevel}
    (h : ∀ l ∈ ls, l.WF 0) : (VExpr.const c ls).WF 0 0 := ⟨h, trivial⟩

private theorem akfb_app_wf0 {f a : VExpr} (hf : f.WF 0 0) (ha : a.WF 0 0) :
    (VExpr.app f a).WF 0 0 := ⟨⟨hf.1, ha.1⟩, ⟨hf.2, ha.2⟩⟩

private theorem akfb_trNatLit_wf : ∀ n : Nat, (trNatLit n).WF 0 0
  | 0 => akfb_const_wf0 (fun _ h => nomatch h)
  | n + 1 => akfb_app_wf0 (akfb_const_wf0 (fun _ h => nomatch h)) (akfb_trNatLit_wf n)

private theorem akfb_trNatLit_hasConst {env : Spec.VEnv}
    (hZ : env.constants vNameNatZero ≠ none) (hS : env.constants vNameNatSucc ≠ none) :
    ∀ n : Nat, (trNatLit n).hasConst (fun x => (env.constants x).isNone) = false
  | 0 => by simp [trNatLit, vNatZero, VExpr.hasConst, Option.isSome_iff_ne_none.mpr hZ]
  | n + 1 => by
    simp [trNatLit, vNatSucc, VExpr.hasConst, Option.isSome_iff_ne_none.mpr hS,
      akfb_trNatLit_hasConst hZ hS n]

private theorem akfb_trStrLit_wf_hasConst {env : Spec.VEnv}
    (hZ : env.constants vNameNatZero ≠ none) (hS : env.constants vNameNatSucc ≠ none)
    (hCh : env.constants vNameChar ≠ none) (hChOf : env.constants vNameCharOfNat ≠ none)
    (hLN : env.constants vNameListNil ≠ none) (hLC : env.constants vNameListCons ≠ none)
    (hSO : env.constants vNameStringOfList ≠ none) (bs : List UInt8) :
    (trStrLit bs).WF 0 0 ∧
    (trStrLit bs).hasConst (fun x => (env.constants x).isNone) = false := by
  let charC := VExpr.const vNameChar []
  let nilC := VExpr.app (.const vNameListNil [.zero]) charC
  let consC := VExpr.app (.const vNameListCons [.zero]) charC
  let ofNatC := VExpr.const vNameCharOfNat []
  have hCharWf : charC.WF 0 0 := akfb_const_wf0 (fun _ h => nomatch h)
  have hNilWf : nilC.WF 0 0 :=
    akfb_app_wf0 (akfb_const_wf0 (fun l hl => by simp at hl; subst hl; trivial)) hCharWf
  have hConsWf : consC.WF 0 0 :=
    akfb_app_wf0 (akfb_const_wf0 (fun l hl => by simp at hl; subst hl; trivial)) hCharWf
  have hOfNWf : ofNatC.WF 0 0 := akfb_const_wf0 (fun _ h => nomatch h)
  have hGo : ∀ xs : List Nat,
      (xs.foldr (fun cp acc => .app (.app consC (.app ofNatC (trNatLit cp))) acc) nilC).WF 0 0 ∧
      (xs.foldr (fun cp acc => .app (.app consC (.app ofNatC (trNatLit cp))) acc) nilC).hasConst
        (fun x => (env.constants x).isNone) = false := by
    intro xs; induction xs with
    | nil =>
      refine ⟨hNilWf, ?_⟩
      simp [nilC, charC, VExpr.hasConst, Option.isSome_iff_ne_none.mpr hLN,
        Option.isSome_iff_ne_none.mpr hCh]
    | cons cp tl ih =>
      refine ⟨akfb_app_wf0 (akfb_app_wf0 hConsWf (akfb_app_wf0 hOfNWf (akfb_trNatLit_wf cp))) ih.1,
        ?_⟩
      simp [consC, charC, ofNatC, VExpr.hasConst, Option.isSome_iff_ne_none.mpr hLC,
        Option.isSome_iff_ne_none.mpr hCh, Option.isSome_iff_ne_none.mpr hChOf,
        akfb_trNatLit_hasConst hZ hS cp, ih.2]
  have ⟨h1, h2⟩ := hGo (lkUtf8CodePoints bs)
  exact ⟨akfb_app_wf0 (akfb_const_wf0 (fun _ h => nomatch h)) h1, by
    change ((env.constants vNameStringOfList).isNone ||
      (List.foldr (fun cp acc => (consC.app (ofNatC.app (trNatLit cp))).app acc)
        nilC (lkUtf8CodePoints bs)).hasConst (fun x => (env.constants x).isNone)) = false
    rw [h2]; simp [Option.isSome_iff_ne_none.mpr hSO]⟩

private theorem akfb_tr_call {env : Spec.VEnv} {lkenv : LkEnv} (progNat fuelNat workCap : Nat) :
    TrExprS env lkenv [] .empty (akfCallExpr progNat fuelNat workCap)
      (akfCallVExpr progNat fuelNat workCap) := by
  unfold akfCallExpr akfCallVExpr lkMkAppSpine lkV2BaMkApp
  exact .app (.app (.app (.app (.app (.const rfl) .lit)
    (.app (.const rfl) .lit)) (.app (.const rfl) .lit)) .lit) (.const rfl)

private theorem akfb_find_cons_ne {nm a : LkName} {ci : LkConstInfo}
    {rest : List (LkName × LkConstInfo)} (hne : a ≠ nm) :
    ((a, ci) :: rest).find? (fun p => p.1 == nm) = rest.find? (fun p => p.1 == nm) := by
  simp only [List.find?_cons, beq_eq_false_iff_ne.mpr hne]

private theorem akfb_find_cons_eq {nm : LkName} {ci : LkConstInfo}
    {rest : List (LkName × LkConstInfo)} :
    ((nm, ci) :: rest).find? (fun p => p.1 == nm) = some (nm, ci) := by
  simp only [List.find?_cons, beq_self_eq_true]

private theorem akfb_str1_ne_str1 {a b : String} (h : a ≠ b) :
    lkStrName1 a ≠ lkStrName1 b := fun heq => by
  simp only [lkStrName1] at heq; injection heq with _ hbs
  exact h (String.toUTF8_toList_inj hbs)

private theorem akfb_str2_ne_str1 (a b c : String) :
    lkStrName2 a b ≠ lkStrName1 c := fun heq => by
  simp only [lkStrName2, lkStrName1] at heq; cases heq

private theorem akfb_str1_ne_str2 (a b c : String) :
    lkStrName1 a ≠ lkStrName2 b c := fun heq => by
  simp only [lkStrName2, lkStrName1] at heq; cases heq

private theorem akfb_str2_ne_str2_fst {a1 b1 a2 b2 : String} (h : a1 ≠ a2) :
    lkStrName2 a1 b1 ≠ lkStrName2 a2 b2 := fun heq => by
  simp only [lkStrName2] at heq; injection heq with h1 _
  injection h1 with _ hbs; exact h (String.toUTF8_toList_inj hbs)

private theorem akfb_str2_ne_str2_snd {a b1 b2 : String} (h : b1 ≠ b2) :
    lkStrName2 a b1 ≠ lkStrName2 a b2 := fun heq => by
  simp only [lkStrName2] at heq; injection heq with _ hbs
  exact h (String.toUTF8_toList_inj hbs)

private theorem akfb_vname_str1_ne_str1 {a b : String} (h : a ≠ b) :
    VName.mkStr1 a ≠ VName.mkStr1 b := fun heq => by
  simp only [VName.mkStr1] at heq; injection heq with _ hbs
  exact h (String.toUTF8_toList_inj hbs)

private theorem akfb_vname_str1_ne_str2 (a b c : String) :
    VName.mkStr1 a ≠ VName.mkStr2 b c := fun heq => by
  simp only [VName.mkStr1, VName.mkStr2] at heq; cases heq

private theorem akfb_vname_str2_ne_str1 (a b c : String) :
    VName.mkStr2 a b ≠ VName.mkStr1 c := fun heq => by
  simp only [VName.mkStr1, VName.mkStr2] at heq; cases heq

private theorem akfb_vname_str2_ne_str2_fst {a1 b1 a2 b2 : String} (h : a1 ≠ a2) :
    VName.mkStr2 a1 b1 ≠ VName.mkStr2 a2 b2 := fun heq => by
  simp only [VName.mkStr2] at heq; injection heq with h1 _
  injection h1 with _ hbs; exact h (String.toUTF8_toList_inj hbs)

private theorem akfb_contains_nil_false (c : VName) : ([].contains c) = false := rfl

private theorem akfb_contains_cons_ne {x c : VName} {xs : List VName} (hne : x ≠ c) :
    ((x :: xs).contains c) = xs.contains c := by
  simp only [List.contains_cons, beq_eq_false_iff_ne.mpr (Ne.symm hne), Bool.false_or]

public section

/-- **Arbitrary-Circuit Pure Full-CIC Typing & Translation Bundle (`akfThm_tr_and_types`):**
for ANY 12-pin `kwPinSpecsArb progNat fuelNat workCap stubRet` + `KfEqEnvOk` environment and ANY
`claimRet : Nat`, derives:
1. Exact `TrExprS` for `akfCallExpr`, `akfThmType`, `akfThmVal`, `akfValTy`,
2. Exact Full-CIC `HasTypeCastB` for `akfCallVExpr : Nat`, `akfThmTypeV : Prop`,
   `akfThmValV : akfValTyV`, `akfValTyV : Prop`,
3. Exact `IsDefEqCastB` `akfCallVExpr =def= trNatLit stubRet` at `Nat`,
4. `WF 0 0` and `hasConst isNone = false` for `akfThmTypeV` and `akfThmValV`! -/
theorem akfThm_tr_and_types {progNat fuelNat workCap stubRet : Nat}
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hPass : lkSfEnvPassesPins lkenv (kwPinSpecsArb progNat fuelNat workCap stubRet))
    (hRecs : V2ArbKissatPinnedEnvRecsOk progNat fuelNat workCap stubRet bud env)
    (hEqOk : KfEqEnvOk bud lkenv) (claimRet : Nat) :
    TrExprS env lkenv [] .empty (akfCallExpr progNat fuelNat workCap)
      (akfCallVExpr progNat fuelNat workCap) ∧
    TrExprS env lkenv [] .empty (akfThmType progNat fuelNat workCap claimRet)
      (akfThmTypeV progNat fuelNat workCap claimRet) ∧
    TrExprS env lkenv [] .empty (akfThmVal claimRet) (akfThmValV claimRet) ∧
    TrExprS env lkenv [] .empty (akfValTy claimRet) (akfValTyV claimRet) ∧
    HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (akfCallVExpr progNat fuelNat workCap) (.const vNameNat []) ∧
    HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (akfThmTypeV progNat fuelNat workCap claimRet) (.sort .zero) ∧
    HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (akfThmValV claimRet) (akfValTyV claimRet) ∧
    HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (akfValTyV claimRet) (.sort .zero) ∧
    IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (akfCallVExpr progNat fuelNat workCap) (trNatLit stubRet) (.const vNameNat []) ∧
    (akfThmTypeV progNat fuelNat workCap claimRet).WF 0 0 ∧
    (akfThmValV claimRet).WF 0 0 ∧
    (akfThmTypeV progNat fuelNat workCap claimRet).hasConst (fun n => (env.constants n).isNone) =
      false ∧
    (akfThmValV claimRet).hasConst (fun n => (env.constants n).isNone) = false := by
  obtain ⟨hStr, hNat, hBa, hWp, hOkDf⟩ := hRecs
  have hF := trEnvCastB_kwPinSpecsArb_env_facts hTr hPass
  obtain ⟨vcEq, hEqC, _, huvEq, htrEq⟩ := hTr.consts_tr _ _ hEqOk.1
  obtain ⟨vcRefl, hReflC, _, huvRefl, htrRefl⟩ := hTr.consts_tr _ _ hEqOk.2.1
  cases vcEq; simp only [lkEqIndValW, LkConstInfo.toConstantVal, List.length_cons,
    List.length_nil] at huvEq; subst huvEq
  have hEqTyEq := akfb_tr_eq_ty htrEq; subst hEqTyEq
  cases vcRefl; simp only [lkEqReflValW, LkConstInfo.toConstantVal, List.length_cons,
    List.length_nil] at huvRefl; subst huvRefl
  have hReflTyEq := akfb_tr_eqRefl_ty htrRefl; subst hReflTyEq
  have hStrNe : env.constants vNameString ≠ none := by simp [hWp.1]
  have hSymTy : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (trStrLit "bv_solve_bytes_buf".toUTF8.data.toList) (.const vNameString []) :=
    str_lit_ty_of_stdString hStr hStrNe _ (fun _ => 0)
  have hB0Ty := akfb_vBAExpr_hasType (oc := oc) hNat hBa progNat
  have hB1Ty := akfb_vBAExpr_hasType (oc := oc) hNat hBa fuelNat
  have hWcTy := akfb_trNatLit_u64_hasType (oc := oc) hNat hWp workCap
  have hClaimTy := akfb_trNatLit_hasType (oc := oc) hNat claimRet
  rcases hStr hStrNe with ⟨_, _, _, _, hCharC, _, hCharOfC, _, _, _, hListNilC, _,
    hListConsC, _, hStrOfC, _⟩
  have hStrWfHc := akfb_trStrLit_wf_hasConst
    (fun h => by rw [hNat.2.1] at h; cases h) (fun h => by rw [hNat.2.2.1] at h; cases h)
    (fun h => by rw [hCharC] at h; cases h) (fun h => by rw [hCharOfC] at h; cases h)
    (fun h => by rw [hListNilC] at h; cases h) (fun h => by rw [hListConsC] at h; cases h)
    (fun h => by rw [hStrOfC] at h; cases h)
    "bv_solve_bytes_buf".toUTF8.data.toList
  have hWpAppWf : (VExpr.apps (.const vNameNativeBinWp [])
      [trStrLit "bv_solve_bytes_buf".toUTF8.data.toList,
       vBAExpr progNat, vBAExpr fuelNat, trNatLit workCap]).LevelWF 0 :=
    (akfb_app_wf0 (akfb_app_wf0 (akfb_app_wf0 (akfb_app_wf0
      (akfb_const_wf0 (ls := []) (fun _ h => nomatch h)) hStrWfHc.1)
      (akfb_app_wf0 (akfb_const_wf0 (ls := []) (fun _ h => nomatch h))
        (akfb_trNatLit_wf progNat)))
      (akfb_app_wf0 (akfb_const_wf0 (ls := []) (fun _ h => nomatch h))
        (akfb_trNatLit_wf fuelNat)))
      (akfb_trNatLit_wf workCap)).1
  have hPrfTy : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (.const vNameNativeBinWpCtor [])
      (VExpr.apps (.const vNameNativeBinWp [])
        [trStrLit "bv_solve_bytes_buf".toUTF8.data.toList,
         vBAExpr progNat, vBAExpr fuelNat, trNatLit workCap]) := by
    have h0 := akfb_const_hasType (oc := oc) (ls := []) hWp.2.2.2.2.2.1 rfl
      (fun _ h => nomatch h) hWp.2.2.2.2.2.2.2.2.2.2.2.1
    rwa [akfb_expr_instL_nil _ hWpAppWf] at h0
  have hDefNat : IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (akfCallVExpr progNat fuelNat workCap) (trNatLit stubRet) (.const vNameNat []) :=
    v2Nb5_evalNativeBinRc_delta_beta_castB_arb hTr hNat hWp hPass hOkDf hSymTy hB0Ty hB1Ty hWcTy
      hPrfTy
  have hCallTy : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (akfCallVExpr progNat fuelNat workCap) (.const vNameNat []) := hDefNat.trans (.symm hDefNat)
  have hNatTy : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (.const vNameNat []) (.sort (.succ .zero)) :=
    akfb_const_hasType (ls := []) hNat.1 rfl (fun _ h => nomatch h) hNat.2.2.2.2.2.2.1
  have hEq1Ty : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (.const vNameEq [.succ .zero])
      (.forallE (.sort (.succ .zero))
        (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))) :=
    akfb_const_hasType (ls := [.succ .zero]) hEqC rfl
      (fun l hl => by simp at hl; subst hl; trivial) hEqOk.2.2.1
  have hEqRefl1Ty : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (.const vNameEqRefl [.succ .zero])
      (.forallE (.sort (.succ .zero))
        (.forallE (.bvar 0)
          (.app (.app (.app (.const vNameEq [.succ .zero]) (.bvar 1)) (.bvar 0)) (.bvar 0)))) :=
    akfb_const_hasType (ls := [.succ .zero]) hReflC rfl
      (fun l hl => by simp at hl; subst hl; trivial) hEqOk.2.2.2
  have hThmTyH : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (akfThmTypeV progNat fuelNat workCap claimRet) (.sort .zero) := by
    have h1 := IsDefEqCastB.appDF hEq1Ty hNatTy
    have h2 := IsDefEqCastB.appDF (by simpa [VExpr.inst, VExpr.liftN] using h1) hCallTy
    have h3 := IsDefEqCastB.appDF (by simpa [VExpr.inst, VExpr.liftN] using h2) hClaimTy
    simpa [HasTypeCastB, akfThmTypeV, VExpr.apps, VExpr.inst, VExpr.liftN] using h3
  have hValTyH : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (akfValTyV claimRet) (.sort .zero) := by
    have h1 := IsDefEqCastB.appDF hEq1Ty hNatTy
    have h2 := IsDefEqCastB.appDF (by simpa [VExpr.inst, VExpr.liftN] using h1) hClaimTy
    have h3 := IsDefEqCastB.appDF (by simpa [VExpr.inst, VExpr.liftN] using h2) hClaimTy
    simpa [HasTypeCastB, akfValTyV, VExpr.apps, VExpr.inst, VExpr.liftN] using h3
  have hValH : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (akfThmValV claimRet) (akfValTyV claimRet) := by
    have h1 := IsDefEqCastB.appDF hEqRefl1Ty hNatTy
    have h2 := IsDefEqCastB.appDF (by simpa [VExpr.inst, VExpr.liftN] using h1) hClaimTy
    have hLiftClaim : ∀ n c, (trNatLit n).liftN 0 c = trNatLit n := by
      intro n; induction n with
      | zero => intro _; rfl
      | succ m ih => intro c; simp [trNatLit, vNatSucc, VExpr.liftN, ih]
    simpa [HasTypeCastB, akfThmValV, akfValTyV, VExpr.apps, VExpr.inst, VExpr.liftN,
      hLiftClaim] using h2
  have hTrEq1 : TrExprS env lkenv [] .empty (.const (lkStrName1 "Eq") [.succ .zero])
      (.const vNameEq [.succ .zero]) := .const rfl
  have hTrEqRefl1 : TrExprS env lkenv [] .empty (.const (lkStrName2 "Eq" "refl") [.succ .zero])
      (.const vNameEqRefl [.succ .zero]) := .const rfl
  have hCallWf : (akfCallVExpr progNat fuelNat workCap).WF 0 0 :=
    akfb_app_wf0 (akfb_app_wf0 (akfb_app_wf0 (akfb_app_wf0 (akfb_app_wf0
      (akfb_const_wf0 (ls := []) (fun _ h => nomatch h)) hStrWfHc.1)
      (akfb_app_wf0 (akfb_const_wf0 (ls := []) (fun _ h => nomatch h))
        (akfb_trNatLit_wf progNat)))
      (akfb_app_wf0 (akfb_const_wf0 (ls := []) (fun _ h => nomatch h))
        (akfb_trNatLit_wf fuelNat)))
      (akfb_trNatLit_wf workCap)) (akfb_const_wf0 (ls := []) (fun _ h => nomatch h))
  have hZne : env.constants vNameNatZero ≠ none := fun h => by rw [hNat.2.1] at h; cases h
  have hSne : env.constants vNameNatSucc ≠ none := fun h => by rw [hNat.2.2.1] at h; cases h
  have hCallHc :
      (akfCallVExpr progNat fuelNat workCap).hasConst (fun n => (env.constants n).isNone) =
      false := by
    simp only [akfCallVExpr, VExpr.apps, List.foldl, vBAExpr, VExpr.hasConst,
      hF.2.2.2.2.2.2.2.2.2.2.2.1, hStrWfHc.2, hBa.2.2.1, hWp.2.2.2.2.2.1,
      akfb_trNatLit_hasConst hZne hSne, Option.isNone_some, Bool.false_or]
  have hEqC' : env.constants vNameEq = some ⟨1, .forallE (.sort (.param 0))
      (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))⟩ := hEqC
  have hReflC' : env.constants vNameEqRefl = some ⟨1, .forallE (.sort (.param 0))
      (.forallE (.bvar 0)
        (.app (.app (.app (.const vNameEq [.param 0]) (.bvar 1)) (.bvar 0)) (.bvar 0)))⟩ := hReflC
  refine ⟨akfb_tr_call progNat fuelNat workCap,
    .app (.app (.app hTrEq1 (.const rfl)) (akfb_tr_call progNat fuelNat workCap)) .lit,
    .app (.app hTrEqRefl1 (.const rfl)) .lit,
    .app (.app (.app hTrEq1 (.const rfl)) .lit) .lit,
    hCallTy, hThmTyH, hValH, hValTyH, hDefNat,
    akfb_app_wf0 (akfb_app_wf0 (akfb_app_wf0
      (akfb_const_wf0 (ls := [.succ .zero]) (fun l hl => by simp at hl; subst hl; trivial))
      (akfb_const_wf0 (ls := []) (fun _ h => nomatch h))) hCallWf) (akfb_trNatLit_wf claimRet),
    akfb_app_wf0 (akfb_app_wf0
      (akfb_const_wf0 (ls := [.succ .zero]) (fun l hl => by simp at hl; subst hl; trivial))
      (akfb_const_wf0 (ls := []) (fun _ h => nomatch h))) (akfb_trNatLit_wf claimRet),
    by simp only [akfThmTypeV, VExpr.apps, List.foldl, VExpr.hasConst, hEqC', hNat.1,
      hCallHc, akfb_trNatLit_hasConst hZne hSne, Option.isNone_some, Bool.false_or],
    by simp only [akfThmValV, VExpr.apps, List.foldl, VExpr.hasConst, hReflC', hNat.1,
      akfb_trNatLit_hasConst hZne hSne, Option.isNone_some, Bool.false_or]⟩

/-- **Forced Equality `claimRet = stubRet` (`akfThm_claimRet_eq_stubRet_of_defEq`):**
any `IsDefEqCastB` equating `akfValTyV claimRet` and `akfThmTypeV progNat fuelNat workCap claimRet`
in a pinned Full-CIC environment forces **`claimRet = stubRet`** via `wfStd3CastB_model_exists_cast`
+ `HasCanonicalEq` + `trNatLit_inj_of_envModel`! -/
theorem akfThm_claimRet_eq_stubRet_of_defEq {progNat fuelNat workCap stubRet claimRet : Nat}
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecsArb progNat fuelNat workCap stubRet))
    (hRecs : V2ArbKissatPinnedEnvRecsOk progNat fuelNat workCap stubRet bud env)
    (hEqEnv : KfEqEnvOk bud lkenv)
    (hDefEq : IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (akfValTyV claimRet) (akfThmTypeV progNat fuelNat workCap claimRet) (.sort .zero)) :
    claimRet = stubRet := by
  have hT := akfThm_tr_and_types hTr hPins hRecs hEqEnv claimRet
  have hReflIn : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (akfThmValV claimRet) (akfThmTypeV progNat fuelNat workCap claimRet) :=
    .defeq (u := .zero) (by decide) hDefEq hT.2.2.2.2.2.2.1
  obtain ⟨hcl, huses, _, M, hM, _, hStdH, hDefSem, h1c⟩ :=
    wfStd3CastB_model_exists_cast boundedHierarchy8 hTr.wf_cast
  obtain ⟨vcEq, hEqC, _, _, _⟩ := hTr.consts_tr _ _ hEqEnv.1
  have hCanEq : HasCanonicalEq boundedHierarchy8 M :=
    (hStdH.1 (by rw [show vNameEq = lkNameToVName (lkStrName1 "Eq") from rfl, hEqC]; rfl)).1
  have hNatTy : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (.const vNameNat []) (.sort (.succ .zero)) :=
    akfb_const_hasType (ls := []) hRecs.2.1.1 rfl (fun _ h => nomatch h)
      hRecs.2.1.2.2.2.2.2.2.1
  have hClaimTy := akfb_trNatLit_hasType (oc := oc) hRecs.2.1 claimRet
  have hMemNat : boundedHierarchy8.mem (M.val vNameNat [])
      (boundedHierarchy8.car (boundedHierarchy8.USetoid 1 (by decide))) := by
    have hs := hNatTy.sound hcl huses hM hDefSem h1c
      (fun _ hm => False.elim (List.not_mem_nil hm)) .nil
    simpa [evalExpr, evalSort_inBound, VLevel.eval] using hs.2.1.sEq_mem_left hs.2.2.1
  have hMemCall : boundedHierarchy8.mem
      (evalExpr boundedHierarchy8 M (fun _ => 0) [] (akfCallVExpr progNat fuelNat workCap))
      (boundedHierarchy8.car (M.val vNameNat [])) := by
    have hs := hT.2.2.2.2.1.sound hcl huses hM hDefSem h1c
      (fun _ hm => False.elim (List.not_mem_nil hm)) .nil
    simpa [evalExpr] using hs.2.1.sEq_mem_left hs.2.2.1
  have hMemClaim : boundedHierarchy8.mem
      (evalExpr boundedHierarchy8 M (fun _ => 0) [] (trNatLit claimRet))
      (boundedHierarchy8.car (M.val vNameNat [])) := by
    have hs := hClaimTy.sound hcl huses hM hDefSem h1c
      (fun _ hm => False.elim (List.not_mem_nil hm)) .nil
    simpa [evalExpr] using hs.2.1.sEq_mem_left hs.2.2.1
  have hReflSem := hReflIn.sound hcl huses hM hDefSem h1c
    (fun _ hm => False.elim (List.not_mem_nil hm)) .nil
  have hEvalEq : evalExpr boundedHierarchy8 M (fun _ => 0) []
      (akfThmTypeV progNat fuelNat workCap claimRet) =
      @dite _ (boundedHierarchy8.sEq (M.val vNameNat [])
        (evalExpr boundedHierarchy8 M (fun _ => 0) [] (akfCallVExpr progNat fuelNat workCap))
        (evalExpr boundedHierarchy8 M (fun _ => 0) [] (trNatLit claimRet)))
        (Classical.propDecidable _)
        (fun _ => boundedHierarchy8.propTrue) (fun _ => boundedHierarchy8.propFalse) := by
    have hEq := hCanEq 1 (by decide) (M.val vNameNat [])
      (evalExpr boundedHierarchy8 M (fun _ => 0) [] (akfCallVExpr progNat fuelNat workCap))
      (evalExpr boundedHierarchy8 M (fun _ => 0) [] (trNatLit claimRet))
      hMemNat hMemCall hMemClaim
    simpa [akfThmTypeV, VExpr.apps, evalExpr, VLevel.eval] using hEq
  have hSEqNat : boundedHierarchy8.sEq (M.val vNameNat [])
      (evalExpr boundedHierarchy8 M (fun _ => 0) [] (akfCallVExpr progNat fuelNat workCap))
      (evalExpr boundedHierarchy8 M (fun _ => 0) [] (trNatLit claimRet)) :=
    Classical.byContradiction fun hne => by
      have hm1 := hReflSem.2.1.sEq_mem_left hReflSem.2.2.1
      rw [hEvalEq, dite_eq_right hne, SemHierarchy.propFalse, SemHierarchy.sDisc,
        boundedHierarchy8.car_mkSetoid] at hm1
      exact boundedHierarchy8.not_mem_empty _ hm1
  have hCallStubM : boundedHierarchy8.sEq (M.val vNameNat [])
      (evalExpr boundedHierarchy8 M (fun _ => 0) [] (akfCallVExpr progNat fuelNat workCap))
      (evalExpr boundedHierarchy8 M (fun _ => 0) [] (trNatLit stubRet)) := by
    have hs := hT.2.2.2.2.2.2.2.2.1.sound hcl huses hM hDefSem h1c
      (fun _ hm => False.elim (List.not_mem_nil hm)) .nil
    simpa [evalExpr] using hs.2.2.1
  have hNatS := boundedHierarchy8.isSetoid_of_mem_USetoid hMemNat
  exact trNatLit_inj_of_envModel hM hRecs.2.1
    (hNatS.sEq_trans (hNatS.sEq_symm hSEqNat) hCallStubM)

/-- **Negative Control (`akfThm_claimRet_ne_stubRet_not_defEq`):**
if `claimRet ≠ stubRet`, NO `IsDefEqCastB` can relate `trNatLit claimRet` and
`akfCallVExpr progNat fuelNat workCap` at `Nat` or `UInt64`! -/
theorem akfThm_claimRet_ne_stubRet_not_defEq {progNat fuelNat workCap stubRet claimRet : Nat}
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hPass : lkSfEnvPassesPins lkenv (kwPinSpecsArb progNat fuelNat workCap stubRet))
    (hRecs : V2ArbKissatPinnedEnvRecsOk progNat fuelNat workCap stubRet bud env)
    (hEqOk : KfEqEnvOk bud lkenv) (hne : claimRet ≠ stubRet) {Aty : VExpr}
    (hAty : Aty = .const vNameUInt64W [] ∨ Aty = .const vNameNat []) :
    ¬ IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
        (trNatLit claimRet) (akfCallVExpr progNat fuelNat workCap) Aty := by
  intro hDef
  have hT := akfThm_tr_and_types hTr hPass hRecs hEqOk claimRet
  have hU64EqNat : IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (.const vNameUInt64W []) (.const vNameNat []) (.sort (.succ .zero)) :=
    .extra (ls := []) hRecs.2.2.2.1.2.2.2.1 rfl (fun _ h => nomatch h)
      hRecs.2.2.2.1.2.2.2.2.2.2.2.2.2.1
  have hDefNat : IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (trNatLit claimRet) (trNatLit stubRet) (.const vNameNat []) := by
    rcases hAty with rfl | rfl
    · exact .trans (.defeq (u := .succ .zero) (by decide) hU64EqNat hDef) hT.2.2.2.2.2.2.2.2.1
    · exact .trans hDef hT.2.2.2.2.2.2.2.2.1
  obtain ⟨hcl, huses, _, M, hM, _, _, hDefSem, h1c⟩ :=
    wfStd3CastB_model_exists_cast boundedHierarchy8 hTr.wf_cast
  have hSem := hDefNat.sound hcl huses hM hDefSem h1c
    (fun _ hm => False.elim (List.not_mem_nil hm)) .nil
  have hSEq : boundedHierarchy8.sEq (M.val vNameNat [])
      (evalExpr boundedHierarchy8 M (fun _ => 0) [] (trNatLit claimRet))
      (evalExpr boundedHierarchy8 M (fun _ => 0) [] (trNatLit stubRet)) := by
    simpa [evalExpr] using hSem.2.2.1
  exact hne (trNatLit_inj_of_envModel hM hRecs.2.1 hSEq)

/-- **Arbitrary-Circuit Full-CIC `.thmDecl` Extension + UNSAT Soundness & SAT Non-Forgeability
(`akfThm_addConst_fullCic`):**
given ANY `(progBytes fuelBytes : List UInt8) (pinWorkCap stubRet claimRet : Nat)` with `hFit`
and faithful `hStub`, `lkenv.addConst (.thmInfo (akfThm ...)) = some lkenv'`, and the live-Kissat
`IsDefEqCastB ... (akfValTyV claimRet) (akfThmTypeV ... claimRet) (.sort .zero)` certificate,
proves:
1. **`claimRet = stubRet`**,
2. **`claimRet = 20 → ∀ e, BVProg.parse progBytes = some e → e.Unsat`**,
3. **`(∃ e, BVProg.parse progBytes = some e ∧ ¬ e.Unsat) → claimRet = 20 → False`**,
4. **`WFStd3CastB ∧ TrEnvCastB ∧ EnvFreshAligned ∧ env.LE env' ∧ LkEnvContainsDecl ∧
   VEnvContainsDecl`**! -/
theorem akfThm_addConst_fullCic {progBytes fuelBytes : List UInt8}
    {pinWorkCap stubRet claimRet : Nat} {thmNm : LkName}
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv lkenv' : LkEnv}
    (hFit : progBytes.length + fuelBytes.length + pinWorkCap ≤ qbe3MaxBytes)
    (hStub : ∀ rc : UInt64,
      NativeBinAlignedSlabIndep bvSolveVerifiedBin
        (ByteArray.mk progBytes.toArray) (ByteArray.mk fuelBytes.toArray) pinWorkCap rc →
      rc.toNat = stubRet)
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hAl : EnvFreshAligned lkenv env)
    (hPass : lkSfEnvPassesPins lkenv
      (kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet))
    (hRecs : V2ArbKissatPinnedEnvRecsOk
      (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet bud env)
    (hEqOk : KfEqEnvOk bud lkenv)
    (hHooks : RespectsStdHooks
      (.thm (lkNameToVName thmNm) 0
        (akfThmTypeV (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap claimRet)
        (akfThmValV claimRet)))
    (hAdd : lkenv.addConst (.thmInfo
      (akfThm (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap thmNm claimRet)) =
      some lkenv')
    (hDefEq : IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (akfValTyV claimRet)
      (akfThmTypeV (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap claimRet)
      (.sort .zero)) :
    let progNat := encodeBytes progBytes
    let fuelNat := encodeBytes fuelBytes
    let vNm := lkNameToVName thmNm
    let budSub' := budAddConst budSub vNm (fun us => us = [])
    let bud' := budAddConst bud vNm (fun us => us = [])
    let env' := env.addConstRaw vNm ⟨0, akfThmTypeV progNat fuelNat pinWorkCap claimRet⟩
    claimRet = stubRet ∧
    (claimRet = 20 → ∀ e, BVProg.parse progBytes = some e → e.Unsat) ∧
    ((∃ e, BVProg.parse progBytes = some e ∧ ¬ e.Unsat) → claimRet = 20 → False) ∧
    WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc ∧
    TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc lkenv' ∧
    EnvFreshAligned lkenv' env' ∧
    env.LE env' ∧
    LkEnvContainsDecl lkenv' (akfThmDecl progNat fuelNat pinWorkCap thmNm claimRet) ∧
    VEnvContainsDecl env' (akfThmDecl progNat fuelNat pinWorkCap thmNm claimRet) := by
  let progNat := encodeBytes progBytes
  let fuelNat := encodeBytes fuelBytes
  have hEqStub : claimRet = stubRet :=
    akfThm_claimRet_eq_stubRet_of_defEq hTr hPass hRecs hEqOk hDefEq
  obtain ⟨_, rcU, _, hSiU, _, hUnsatU, _⟩ :=
    bvSolve_arbCircuit_slabIndep_sound progBytes fuelBytes pinWorkCap hFit
  have hUnsat : claimRet = 20 → ∀ e, BVProg.parse progBytes = some e → e.Unsat := fun h20 =>
    hUnsatU (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq
      ((hStub rcU hSiU).trans (hEqStub.symm.trans h20))))
  have hSatRej : (∃ e, BVProg.parse progBytes = some e ∧ ¬ e.Unsat) → claimRet = 20 → False :=
    fun ⟨e, hp, hnu⟩ h20 => hnu (hUnsat h20 e hp)
  have hT := akfThm_tr_and_types hTr hPass hRecs hEqOk claimRet
  have hFreshLk : lkenv.find? thmNm = none := (lkEnv_addConst_props hAdd).1
  have hFreshV : env.constants (lkNameToVName thmNm) = none := hAl thmNm hFreshLk
  have hValHasTy : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (akfThmValV claimRet) (akfThmTypeV progNat fuelNat pinWorkCap claimRet) :=
    .defeq (u := .zero) (by decide) hDefEq hT.2.2.2.2.2.2.1
  have hSubOk := hTr.wf_cast.sub_le
  have hStep : AddDeclCastB (fun k => k ≤ 8) budSub bud env oc
      (.thm (lkNameToVName thmNm) 0
        (akfThmTypeV progNat fuelNat pinWorkCap claimRet) (akfThmValV claimRet))
      (budAddConst budSub (lkNameToVName thmNm) (fun us => us = []))
      (budAddConst bud (lkNameToVName thmNm) (fun us => us = []))
      (env.addConstRaw (lkNameToVName thmNm)
        ⟨0, akfThmTypeV progNat fuelNat pinWorkCap claimRet⟩) :=
    .thm hFreshV hHooks hT.2.2.2.2.2.2.2.2.2.1 hT.2.2.2.2.2.2.2.2.2.2.1
      hT.2.2.2.2.2.2.2.2.2.2.2.1 hT.2.2.2.2.2.2.2.2.2.2.2.2
      (by funext c us; simp [budAddConst, hSubOk.1])
      (fun df us h => hSubOk.2 df us h)
      (fun c us hne h => by simp [budAddConst, hne] at h; exact h)
      (fun _ _ h => h) (fun _ _ h => h)
      (fun us hus _ => by
        cases us with
        | nil => exact hValHasTy
        | cons _ _ => simp at hus)
  have hOcEq : (fun I np ni nf nrecs curIdx => oc I np ni nf nrecs curIdx ∨
      DeclOneCtorField (.thm (lkNameToVName thmNm) 0
        (akfThmTypeV progNat fuelNat pinWorkCap claimRet) (akfThmValV claimRet))
        I np ni nf nrecs curIdx) = oc := by
    funext _ _ _ _ _ _; simp [DeclOneCtorField]
  have hwf' : WFStd3CastB (fun k => k ≤ 8)
      (budAddConst budSub (lkNameToVName thmNm) (fun us => us = []))
      (budAddConst bud (lkNameToVName thmNm) (fun us => us = []))
      (env.addConstRaw (lkNameToVName thmNm)
        ⟨0, akfThmTypeV progNat fuelNat pinWorkCap claimRet⟩) oc :=
    hOcEq ▸ WFStd3CastB.decl hTr.wf_cast hStep
  have hLe := hStep.le
  have hTr' : TrEnvCastB (fun k => k ≤ 8)
      (budAddConst budSub (lkNameToVName thmNm) (fun us => us = []))
      (budAddConst bud (lkNameToVName thmNm) (fun us => us = []))
      (env.addConstRaw (lkNameToVName thmNm)
        ⟨0, akfThmTypeV progNat fuelNat pinWorkCap claimRet⟩) oc lkenv' :=
    trEnvCastB_addConst_cic hTr hwf' hLe hAdd List.nodup_nil hT.2.1
      (by simp [Spec.VEnv.addConstRaw, LkConstInfo.name, LkConstInfo.toConstantVal, akfThm]; rfl)
      (fun _ hc => by cases hc)
  have hAl' : EnvFreshAligned lkenv'
      (env.addConstRaw (lkNameToVName thmNm)
        ⟨0, akfThmTypeV progNat fuelNat pinWorkCap claimRet⟩) := by
    intro nm hnm
    have ⟨hne, hprev⟩ := (lkEnv_addConst_props hAdd).2.2.2.2.2 nm hnm
    have hneT : nm ≠ thmNm := by
      simpa [LkConstInfo.name, LkConstInfo.toConstantVal, akfThm] using hne
    have hneV : lkNameToVName nm ≠ lkNameToVName thmNm :=
      fun heq => hneT (lkNameToVName_inj heq)
    simp [Spec.VEnv.addConstRaw, hneV, hAl nm hprev]
  have hContLk := lkEnvContainsDecl_thm_of_addConst hAdd
  exact ⟨hEqStub, hUnsat, hSatRej, hwf', hTr', hAl', hLe, hContLk,
    lkEnvContainsDecl_to_vEnv hTr' hContLk⟩

end

/-! ## 3. Concrete `lkenvArbKissat` `KfEqEnvOk`, Freshness, `RespectsStdHooks`, & 3-Circuit -/

private theorem akfb_lkenvArb_find_tail (progNat fuelNat workCap stubRet : Nat) (nm : LkName)
    (h1 : lkStrName1 "bvSolveRc" ≠ nm) (h2 : lkStrName1 "evalNativeBinRc" ≠ nm)
    (h3 : lkStrName2 "NativeBinWp" "rec" ≠ nm) (h4 : lkStrName2 "NativeBinWp" "mk_bv_unsat" ≠ nm)
    (h5 : lkStrName1 "NativeBinWp" ≠ nm) (h6 : lkStrName2 "String" "ofList" ≠ nm)
    (h7 : lkStrName2 "List" "cons" ≠ nm) (h8 : lkStrName2 "List" "nil" ≠ nm)
    (h9 : lkStrName1 "List" ≠ nm) (h10 : lkStrName2 "Char" "ofNat" ≠ nm)
    (h11 : lkStrName1 "Char" ≠ nm) :
    (lkenvArbKissat progNat fuelNat workCap stubRet).find? nm =
      ((UnivKissatGEnvTrEnv.lkenvKissat6.constants.map we_renameCtor1XtoA).find?
        (fun p => p.1 == nm)).map Prod.snd := by
  dsimp only [lkenvArbKissat, LkEnv.find?]
  simp only [List.cons_append, List.nil_append]
  rw [akfb_find_cons_ne h1, akfb_find_cons_ne h2, akfb_find_cons_ne h3, akfb_find_cons_ne h4,
    akfb_find_cons_ne h5, akfb_find_cons_ne h6, akfb_find_cons_ne h7, akfb_find_cons_ne h8,
    akfb_find_cons_ne h9, akfb_find_cons_ne h10, akfb_find_cons_ne h11]

private theorem akfb_we_rename_fst (p : LkName × LkConstInfo) :
    (we_renameCtor1XtoA p).1 = p.1 := by
  rcases p with ⟨n, ci⟩; cases ci with
  | ctorInfo cv =>
    rcases cv with ⟨⟨cn, cl, ty⟩, ci, cx, np, nf, iu⟩
    unfold we_renameCtor1XtoA
    cases nf with
    | zero => rfl
    | succ k => cases k with | zero => cases ty <;> rfl | succ _ => rfl
  | defnInfo _ => rfl
  | _ => rfl

private theorem akfb_find_map_rename (nm : LkName) :
    ∀ xs : List (LkName × LkConstInfo),
      (xs.map we_renameCtor1XtoA).find? (fun p => p.1 == nm) =
        (xs.find? (fun p => p.1 == nm)).map we_renameCtor1XtoA
  | [] => rfl
  | p :: tl => by
    simp only [List.map_cons, List.find?_cons, akfb_we_rename_fst]
    cases (p.1 == nm)
    · exact akfb_find_map_rename nm tl
    · rfl

private theorem akfb_budArb_of_k6 (progNat fuelNat workCap stubRet : Nat)
    {c : VName} {us : List Nat}
    (h1 : c ≠ vNameBvSolveRc) (h2 : c ≠ vNameEvalNativeBinRc)
    (h3 : vNameNativeBinWp ≠ c) (h4 : vNameNativeBinWpCtor ≠ c)
    (h5 : vNameNativeBinWp.mkRec ≠ c) (h6 : c ≠ vNameStringOfList)
    (h7 : c ≠ vNameListCons) (h8 : c ≠ vNameListNil) (h9 : c ≠ vNameList)
    (h10 : c ≠ vNameCharOfNat) (h11 : c ≠ vNameChar)
    (hk6 : UnivMetaIndPreserveWitness.budKissat6.okConst c us) :
    (budArbKissat progNat fuelNat workCap stubRet).okConst c us := by
  simp only [budArbKissat, budStr9Param, budStr8Param, budStr7Param, budStr6, budStr5, budStr4,
    budStr3, budStr2, budStr1, budAddDefn, addInductBudget, vWpDeclStrLit,
    VInductDecl.indNames, List.map, List.flatMap, List.flatten, List.append]
  rw [ite_eq_right h1, ite_eq_right h2, akfb_contains_cons_ne h3, akfb_contains_nil_false,
    akfb_contains_cons_ne h4, akfb_contains_nil_false, Bool.false_or, ite_eq_right (by decide),
    akfb_contains_cons_ne h5, akfb_contains_nil_false, ite_eq_right (by decide),
    ite_eq_right h6, ite_eq_right h7, ite_eq_right h8, ite_eq_right h9,
    ite_eq_right h10, ite_eq_right h11]
  exact hk6

private theorem akfb_k6_find_eq :
    ((UnivKissatGEnvTrEnv.lkenvKissat6.constants.map we_renameCtor1XtoA).find?
      (fun p => p.1 == lkStrName1 "Eq")).map Prod.snd = some (.inductInfo lkEqIndValW) := by
  rw [akfb_find_map_rename]; dsimp only [UnivKissatGEnvTrEnv.lkenvKissat6]
  rw [akfb_find_cons_ne (akfb_str2_ne_str1 _ _ _), akfb_find_cons_ne (akfb_str2_ne_str1 _ _ _),
    akfb_find_cons_eq]; rfl

private theorem akfb_k6_find_eqRefl :
    ((UnivKissatGEnvTrEnv.lkenvKissat6.constants.map we_renameCtor1XtoA).find?
      (fun p => p.1 == lkStrName2 "Eq" "refl")).map Prod.snd = some (.ctorInfo lkEqReflValW) := by
  rw [akfb_find_map_rename]; dsimp only [UnivKissatGEnvTrEnv.lkenvKissat6]
  rw [akfb_find_cons_ne (akfb_str2_ne_str2_snd (by decide)), akfb_find_cons_eq]; rfl

private theorem akfb_k6_find_str1_none {s : String}
    (hEq : "Eq" ≠ s) (hBa : "ByteArray" ≠ s) (hU64 : "UInt64" ≠ s)
    (hStr : "String" ≠ s) (hNat : "Nat" ≠ s) (hFalse : "False" ≠ s) :
    ((UnivKissatGEnvTrEnv.lkenvKissat6.constants.map we_renameCtor1XtoA).find?
      (fun p => p.1 == lkStrName1 s)).map Prod.snd = none := by
  rw [akfb_find_map_rename]
  dsimp only [UnivKissatGEnvTrEnv.lkenvKissat6, UnivKissatGEnvTrEnv.lkenvKissat5,
    UnivKissatGEnvTrEnv.lkenvKissat4, UnivKissatGEnvTrEnv.lkenvKissat3,
    UnivKissatGEnvTrEnv.lkenvKissat2, UnivKissatGEnvTrEnv.lkenvKissat1]
  rw [akfb_find_cons_ne (akfb_str2_ne_str1 _ _ _), akfb_find_cons_ne (akfb_str2_ne_str1 _ _ _),
    akfb_find_cons_ne (akfb_str1_ne_str1 hEq), akfb_find_cons_ne (akfb_str2_ne_str1 _ _ _),
    akfb_find_cons_ne (akfb_str2_ne_str1 _ _ _), akfb_find_cons_ne (akfb_str1_ne_str1 hBa),
    akfb_find_cons_ne (akfb_str1_ne_str1 hU64), akfb_find_cons_ne (akfb_str2_ne_str1 _ _ _),
    akfb_find_cons_ne (akfb_str2_ne_str1 _ _ _), akfb_find_cons_ne (akfb_str1_ne_str1 hStr),
    akfb_find_cons_ne (akfb_str2_ne_str1 _ _ _), akfb_find_cons_ne (akfb_str2_ne_str1 _ _ _),
    akfb_find_cons_ne (akfb_str2_ne_str1 _ _ _), akfb_find_cons_ne (akfb_str1_ne_str1 hNat),
    akfb_find_cons_ne (akfb_str2_ne_str1 _ _ _), akfb_find_cons_ne (akfb_str1_ne_str1 hFalse)]
  rfl

public section

/-- Concrete `KfEqEnvOk` on `lkenvArbKissat progNat fuelNat workCap stubRet` for ANY
`bud` extending `budArbKissat progNat fuelNat workCap stubRet`. -/
theorem akfEqEnvOk_arbKissat {progNat fuelNat workCap stubRet : Nat} {bud : VBudget}
    (hBudLe : ∀ c us, (budArbKissat progNat fuelNat workCap stubRet).okConst c us →
      bud.okConst c us) :
    KfEqEnvOk bud (lkenvArbKissat progNat fuelNat workCap stubRet) := by
  have hFindEq : (lkenvArbKissat progNat fuelNat workCap stubRet).find? (lkStrName1 "Eq") =
      some (.inductInfo lkEqIndValW) := by
    rw [akfb_lkenvArb_find_tail _ _ _ _ _ (akfb_str1_ne_str1 (by decide))
      (akfb_str1_ne_str1 (by decide)) (akfb_str2_ne_str1 _ _ _) (akfb_str2_ne_str1 _ _ _)
      (akfb_str1_ne_str1 (by decide)) (akfb_str2_ne_str1 _ _ _) (akfb_str2_ne_str1 _ _ _)
      (akfb_str2_ne_str1 _ _ _) (akfb_str1_ne_str1 (by decide)) (akfb_str2_ne_str1 _ _ _)
      (akfb_str1_ne_str1 (by decide))]
    exact akfb_k6_find_eq
  have hFindRefl :
      (lkenvArbKissat progNat fuelNat workCap stubRet).find? (lkStrName2 "Eq" "refl") =
      some (.ctorInfo lkEqReflValW) := by
    rw [akfb_lkenvArb_find_tail _ _ _ _ _ (akfb_str1_ne_str2 _ _ _)
      (akfb_str1_ne_str2 _ _ _) (akfb_str2_ne_str2_fst (by decide))
      (akfb_str2_ne_str2_fst (by decide)) (akfb_str1_ne_str2 _ _ _)
      (akfb_str2_ne_str2_fst (by decide)) (akfb_str2_ne_str2_fst (by decide))
      (akfb_str2_ne_str2_fst (by decide)) (akfb_str1_ne_str2 _ _ _)
      (akfb_str2_ne_str2_fst (by decide)) (akfb_str1_ne_str2 _ _ _)]
    exact akfb_k6_find_eqRefl
  have hOkEq : (budArbKissat progNat fuelNat workCap stubRet).okConst vNameEq [1] :=
    akfb_budArb_of_k6 progNat fuelNat workCap stubRet
      (akfb_vname_str1_ne_str1 (by decide)) (akfb_vname_str1_ne_str1 (by decide))
      (akfb_vname_str1_ne_str1 (by decide)) (akfb_vname_str2_ne_str1 _ _ _)
      (akfb_vname_str2_ne_str1 _ _ _) (akfb_vname_str1_ne_str2 _ _ _)
      (akfb_vname_str1_ne_str2 _ _ _) (akfb_vname_str1_ne_str2 _ _ _)
      (akfb_vname_str1_ne_str1 (by decide)) (akfb_vname_str1_ne_str2 _ _ _)
      (akfb_vname_str1_ne_str1 (by decide)) (by
        simp only [UnivMetaIndPreserveWitness.budKissat6, addInductBudget, Cert.vEqDecl,
          VInductDecl.indNames, List.map, List.flatMap, List.flatten, List.append,
          List.contains_cons, beq_self_eq_true, Bool.true_or, ↓reduceIte]
        intro x hx; simp at hx; omega)
  have hOkRefl : (budArbKissat progNat fuelNat workCap stubRet).okConst vNameEqRefl [1] :=
    akfb_budArb_of_k6 progNat fuelNat workCap stubRet
      (akfb_vname_str2_ne_str1 _ _ _) (akfb_vname_str2_ne_str1 _ _ _)
      (akfb_vname_str1_ne_str2 _ _ _) (akfb_vname_str2_ne_str2_fst (by decide))
      (akfb_vname_str2_ne_str2_fst (by decide)) (akfb_vname_str2_ne_str2_fst (by decide))
      (akfb_vname_str2_ne_str2_fst (by decide)) (akfb_vname_str2_ne_str2_fst (by decide))
      (akfb_vname_str2_ne_str1 _ _ _) (akfb_vname_str2_ne_str2_fst (by decide))
      (akfb_vname_str2_ne_str1 _ _ _) (by
        simp only [UnivMetaIndPreserveWitness.budKissat6, addInductBudget, Cert.vEqDecl,
          VInductDecl.indNames, List.map, List.flatMap, List.flatten, List.append,
          List.contains_cons, beq_self_eq_true, Bool.true_or, Bool.or_true, ↓reduceIte]
        intro x hx; simp at hx; omega)
  exact ⟨hFindEq, hFindRefl, hBudLe _ _ hOkEq, hBudLe _ _ hOkRefl⟩

/-- Freshness in `lkenvArbKissat` for any single-segment name `s` outside the 11 top-level names. -/
theorem akfArbKissat_find_str1_none (progNat fuelNat workCap stubRet : Nat) (s : String)
    (h1 : "bvSolveRc" ≠ s) (h2 : "evalNativeBinRc" ≠ s) (h3 : "NativeBinWp" ≠ s)
    (h4 : "List" ≠ s) (h5 : "Char" ≠ s) (h6 : "Eq" ≠ s) (h7 : "ByteArray" ≠ s)
    (h8 : "UInt64" ≠ s) (h9 : "String" ≠ s) (h10 : "Nat" ≠ s) (h11 : "False" ≠ s) :
    (lkenvArbKissat progNat fuelNat workCap stubRet).find? (lkStrName1 s) = none := by
  rw [akfb_lkenvArb_find_tail _ _ _ _ _ (akfb_str1_ne_str1 h1) (akfb_str1_ne_str1 h2)
    (akfb_str2_ne_str1 _ _ _) (akfb_str2_ne_str1 _ _ _) (akfb_str1_ne_str1 h3)
    (akfb_str2_ne_str1 _ _ _) (akfb_str2_ne_str1 _ _ _) (akfb_str2_ne_str1 _ _ _)
    (akfb_str1_ne_str1 h4) (akfb_str2_ne_str1 _ _ _) (akfb_str1_ne_str1 h5)]
  exact akfb_k6_find_str1_none h6 h7 h8 h9 h10 h11

/-- `RespectsStdHooks` on any single-segment theorem name `s` outside the 5 std-hook top-level
names (`"Eq"`, `"Iff"`, `"Nonempty"`, `"Quot"`, `"False"`). -/
theorem akfThm_respectsStdHooks_str1 (progNat fuelNat workCap claimRet : Nat) (s : String)
    (hE : s ≠ "Eq") (hI : s ≠ "Iff") (hN : s ≠ "Nonempty") (hQ : s ≠ "Quot") (hF : s ≠ "False") :
    RespectsStdHooks (.thm (lkNameToVName (lkStrName1 s)) 0
      (akfThmTypeV progNat fuelNat workCap claimRet) (akfThmValV claimRet)) := by
  have hEqV : lkNameToVName (lkStrName1 s) = VName.mkStr1 s := rfl
  rw [hEqV]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp only [declDeclaredNames, List.mem_singleton] at h
    exact absurd h (akfb_vname_str1_ne_str1 (Ne.symm hE))
  · simp only [declDeclaredNames, List.mem_singleton] at h
    exact absurd h (akfb_vname_str1_ne_str1 (Ne.symm hI))
  · simp only [declDeclaredNames, List.mem_singleton] at h
    exact absurd h (akfb_vname_str1_ne_str1 (Ne.symm hN))
  · simp only [declDeclaredNames, List.mem_singleton] at h
    exact absurd h (akfb_vname_str1_ne_str1 (Ne.symm hQ))
  · simp only [declDeclaredNames, List.mem_singleton] at h
    exact absurd h (akfb_vname_str2_ne_str1 _ _ _)
  · simp only [declDeclaredNames, List.mem_singleton] at h
    exact absurd h (akfb_vname_str1_ne_str1 (Ne.symm hF))

/-- **Concrete Pure Full-CIC `.thmDecl` Witness Across ALL THREE Real Circuits
(`akf_concrete_3circuits_pure_witness`):**
constructively witnesses Full-CIC `.thmDecl` addition (`akfThmDecl`) + consistency + forced
`claimRet` + UNSAT/SAT semantics on ALL THREE real circuits:
1. `kissatXorSelfProgBytes` (`144` B, `¬((x : BitVec 8) ^ x = 0#8)`),
2. `kissatUnsatProgBytes` (`168` B, classic UNSAT, `rc = 20` pinned),
3. `kissatSatProgBytes` (`104` B, `(x : BitVec 8) = 0#8`, real SAT negative control: `rc ≠ 20`
   and `¬ IsDefEqCastB ... (akfValTyV 20) (akfThmTypeV kissatSatProgNat ... 20) Prop`)! -/
theorem akf_concrete_3circuits_pure_witness :
    (BVProg.parse kissatXorSelfProgBytes = some kissatXorSelfExpr ∧
     kissatXorSelfExpr.Unsat ∧
     ∃ (rc : UInt64) (budSub' bud' : VBudget) (env' : Spec.VEnv) (lkenv' : LkEnv),
       let lkenv0 := lkenvArbKissat kissatXorSelfProgNat kissatFuelNat kissatWorkCap8K rc.toNat
       let env0 := envArbKissat kissatXorSelfProgNat kissatFuelNat kissatWorkCap8K rc.toNat
       let d := akfThmDecl kissatXorSelfProgNat kissatFuelNat kissatWorkCap8K
         (lkStrName1 "kissat_xor_self_ok") rc.toNat
       NativeBinAlignedSlabIndep bvSolveVerifiedBin
         (ByteArray.mk kissatXorSelfProgBytes.toArray) kissatFuelBA kissatWorkCap8K rc ∧
       lkenv0.addConst (.thmInfo (akfThm kissatXorSelfProgNat kissatFuelNat kissatWorkCap8K
         (lkStrName1 "kissat_xor_self_ok") rc.toNat)) = some lkenv' ∧
       WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' ocKissat10 ∧
       TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' ocKissat10 lkenv' ∧
       EnvFreshAligned lkenv' env' ∧ env0.LE env' ∧
       LkEnvContainsDecl lkenv' d ∧ VEnvContainsDecl env' d ∧
       (¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' env' ocKissat10 0 (fun _ => 0) []
         t (.const stdFalseName []))) ∧
    (BVProg.parse kissatUnsatProgBytes = some kissatUnsatExpr ∧
     kissatUnsatExpr.Unsat ∧
     ∃ (budSub' bud' : VBudget) (env' : Spec.VEnv) (lkenv' : LkEnv),
       let lkenv0 := lkenvArbKissat kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20
       let env0 := envArbKissat kissatUnsatProgNat kissatFuelNat kissatWorkCap8K 20
       let d := akfThmDecl kissatUnsatProgNat kissatFuelNat kissatWorkCap8K
         (lkStrName1 "kissat_unsat_ok") 20
       lkenv0.addConst (.thmInfo (akfThm kissatUnsatProgNat kissatFuelNat kissatWorkCap8K
         (lkStrName1 "kissat_unsat_ok") 20)) = some lkenv' ∧
       WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' ocKissat10 ∧
       TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' ocKissat10 lkenv' ∧
       EnvFreshAligned lkenv' env' ∧ env0.LE env' ∧
       LkEnvContainsDecl lkenv' d ∧ VEnvContainsDecl env' d ∧
       (¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' env' ocKissat10 0 (fun _ => 0) []
         t (.const stdFalseName []))) ∧
    (BVProg.parse kissatSatProgBytes = some kissatSatExpr ∧
     ¬ kissatSatExpr.Unsat ∧
     ∃ (rc : UInt64) (budSub bud : VBudget),
       let env0 := envArbKissat kissatSatProgNat kissatFuelNat kissatWorkCap8K rc.toNat
       let lkenv0 := lkenvArbKissat kissatSatProgNat kissatFuelNat kissatWorkCap8K rc.toNat
       NativeBinAlignedSlabIndep bvSolveVerifiedBin
         (ByteArray.mk kissatSatProgBytes.toArray) kissatFuelBA kissatWorkCap8K rc ∧
       rc ≠ (20 : UInt64) ∧
       TrEnvCastB (fun k => k ≤ 8) budSub bud env0 ocKissat10 lkenv0 ∧
       EnvFreshAligned lkenv0 env0 ∧
       lkSfEnvPassesPins lkenv0
         (kwPinSpecsArb kissatSatProgNat kissatFuelNat kissatWorkCap8K rc.toNat) ∧
       V2ArbKissatPinnedEnvRecsOk kissatSatProgNat kissatFuelNat kissatWorkCap8K rc.toNat
         bud env0 ∧
       KfEqEnvOk bud lkenv0 ∧
       ¬ IsDefEqCastB (fun k => k ≤ 8) bud env0 ocKissat10 0 (fun _ => 0) []
         (akfValTyV 20) (akfThmTypeV kissatSatProgNat kissatFuelNat kissatWorkCap8K 20)
         (.sort .zero)) := by
  have hMakeThm : ∀ (progBytes : List UInt8) (nm : String)
      (hFit : progBytes.length + kissatFuelBytes.length + kissatWorkCap8K ≤ qbe3MaxBytes)
      (h1 : "bvSolveRc" ≠ nm) (h2 : "evalNativeBinRc" ≠ nm) (h3 : "NativeBinWp" ≠ nm)
      (h4 : "List" ≠ nm) (h5 : "Char" ≠ nm) (h6 : "Eq" ≠ nm) (h7 : "ByteArray" ≠ nm)
      (h8 : "UInt64" ≠ nm) (h9 : "String" ≠ nm) (h10 : "Nat" ≠ nm) (h11 : "False" ≠ nm)
      (hI : nm ≠ "Iff") (hNe : nm ≠ "Nonempty") (hQ : nm ≠ "Quot"),
      ∃ (rc : UInt64) (budSub' bud' : VBudget) (env' : Spec.VEnv) (lkenv' : LkEnv),
        let progNat := encodeBytes progBytes
        let lkenv0 := lkenvArbKissat progNat kissatFuelNat kissatWorkCap8K rc.toNat
        let env0 := envArbKissat progNat kissatFuelNat kissatWorkCap8K rc.toNat
        let d := akfThmDecl progNat kissatFuelNat kissatWorkCap8K (lkStrName1 nm) rc.toNat
        NativeBinAlignedSlabIndep bvSolveVerifiedBin
          (ByteArray.mk progBytes.toArray) kissatFuelBA kissatWorkCap8K rc ∧
        (∀ rc', NativeBinAlignedSlabIndep bvSolveVerifiedBin
          (ByteArray.mk progBytes.toArray) kissatFuelBA kissatWorkCap8K rc' → rc' = rc) ∧
        lkenv0.addConst (.thmInfo (akfThm progNat kissatFuelNat kissatWorkCap8K
          (lkStrName1 nm) rc.toNat)) = some lkenv' ∧
        WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' ocKissat10 ∧
        TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' ocKissat10 lkenv' ∧
        EnvFreshAligned lkenv' env' ∧ env0.LE env' ∧
        LkEnvContainsDecl lkenv' d ∧ VEnvContainsDecl env' d ∧
        (¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' env' ocKissat10 0 (fun _ => 0) []
          t (.const stdFalseName [])) := by
    intro progBytes nm hFit h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hI hNe hQ
    let progNat := encodeBytes progBytes
    obtain ⟨_, rc, _, hSi, hUniq, _, _⟩ :=
      bvSolve_arbCircuit_slabIndep_sound progBytes kissatFuelBytes kissatWorkCap8K hFit
    obtain ⟨budSub8, bud8, _, hBudLe, hTr8⟩ :=
      trEnvCastB_arbKissat progNat kissatFuelNat kissatWorkCap8K rc.toNat
    have hAl8 := envFreshAligned_arbKissat progNat kissatFuelNat kissatWorkCap8K rc.toNat
    have hPass8 := lkenvArbKissat_passes_pins progNat kissatFuelNat kissatWorkCap8K rc.toNat
    have hRecs8 := v2ArbKissatPinnedEnvRecsOk_arbKissat
      (progNat := progNat) (fuelNat := kissatFuelNat) (workCap := kissatWorkCap8K)
      (stubRet := rc.toNat) hBudLe
    have hEq8 := akfEqEnvOk_arbKissat
      (progNat := progNat) (fuelNat := kissatFuelNat) (workCap := kissatWorkCap8K)
      (stubRet := rc.toNat) (fun c us h => (hBudLe.1 c us h))
    have hFresh := akfArbKissat_find_str1_none progNat kissatFuelNat kissatWorkCap8K rc.toNat nm
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    have hAdd : (lkenvArbKissat progNat kissatFuelNat kissatWorkCap8K rc.toNat).addConst
        (.thmInfo (akfThm progNat kissatFuelNat kissatWorkCap8K (lkStrName1 nm) rc.toNat)) =
        some { constants := (lkStrName1 nm, .thmInfo (akfThm progNat kissatFuelNat kissatWorkCap8K
                (lkStrName1 nm) rc.toNat)) ::
                (lkenvArbKissat progNat kissatFuelNat kissatWorkCap8K rc.toNat).constants
             , quotInit := false } := by
      unfold LkEnv.addConst LkEnv.contains
      simp only [LkConstInfo.name, LkConstInfo.toConstantVal, akfThm, hFresh, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte]; rfl
    have hHooks := akfThm_respectsStdHooks_str1 progNat kissatFuelNat kissatWorkCap8K rc.toNat nm
      (Ne.symm h6) hI hNe hQ (Ne.symm h11)
    have hT := akfThm_tr_and_types hTr8 hPass8 hRecs8 hEq8 rc.toNat
    have hDefEq : IsDefEqCastB (fun k => k ≤ 8) bud8
        (envArbKissat progNat kissatFuelNat kissatWorkCap8K rc.toNat) ocKissat10 0 (fun _ => 0) []
        (akfValTyV rc.toNat)
        (akfThmTypeV progNat kissatFuelNat kissatWorkCap8K rc.toNat) (.sort .zero) := by
      obtain ⟨vcEq, hEqC, _, huvEq, htrEq⟩ := hTr8.consts_tr _ _ hEq8.1
      cases vcEq; simp only [lkEqIndValW, LkConstInfo.toConstantVal, List.length_cons,
        List.length_nil] at huvEq; subst huvEq
      have hEqTyEq := akfb_tr_eq_ty htrEq; subst hEqTyEq
      have hEq1Ty : HasTypeCastB (fun k => k ≤ 8) bud8 _ ocKissat10 0 (fun _ => 0) []
          (.const vNameEq [.succ .zero])
          (.forallE (.sort (.succ .zero))
            (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))) :=
        akfb_const_hasType (ls := [.succ .zero]) hEqC rfl
          (fun l hl => by simp at hl; subst hl; trivial) hEq8.2.2.1
      have hNatTy : HasTypeCastB (fun k => k ≤ 8) bud8 _ ocKissat10 0 (fun _ => 0) []
          (.const vNameNat []) (.sort (.succ .zero)) :=
        akfb_const_hasType (ls := []) hRecs8.2.1.1 rfl (fun _ h => nomatch h)
          hRecs8.2.1.2.2.2.2.2.2.1
      have hClaimTy := akfb_trNatLit_hasType (oc := ocKissat10) hRecs8.2.1 rc.toNat
      have h1 := IsDefEqCastB.appDF hEq1Ty hNatTy
      have h2 := IsDefEqCastB.appDF (by simpa [VExpr.inst, VExpr.liftN] using h1)
        (.symm hT.2.2.2.2.2.2.2.2.1)
      have h3 := IsDefEqCastB.appDF (by simpa [VExpr.inst, VExpr.liftN] using h2) hClaimTy
      simpa [akfValTyV, akfThmTypeV, VExpr.apps, VExpr.inst, VExpr.liftN] using h3
    have hRes := akfThm_addConst_fullCic hFit (fun rc' h => congrArg UInt64.toNat (hUniq rc' h))
      hTr8 hAl8 hPass8 hRecs8 hEq8 hHooks hAdd hDefEq
    let vNm := lkNameToVName (lkStrName1 nm)
    let bud' := budAddConst bud8 vNm (fun us => us = [])
    let env' := (envArbKissat progNat kissatFuelNat kissatWorkCap8K rc.toNat).addConstRaw vNm
      ⟨0, akfThmTypeV progNat kissatFuelNat kissatWorkCap8K rc.toNat⟩
    have hCons : ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' env' ocKissat10 0 (fun _ => 0) []
        t (.const stdFalseName []) := by
      have hFalseC : (envArbKissat progNat kissatFuelNat kissatWorkCap8K rc.toNat).constants
          stdFalseName = some ⟨0, .sort .zero⟩ := by
        have hF6 : (lkenvArbKissat progNat kissatFuelNat kissatWorkCap8K rc.toNat).find?
            (lkStrName1 "False") = some (.inductInfo UnivKissatGEnvTrEnv.lkFalseIndValK) := by
          rw [akfb_lkenvArb_find_tail _ _ _ _ _ (akfb_str1_ne_str1 (by decide))
            (akfb_str1_ne_str1 (by decide)) (akfb_str2_ne_str1 _ _ _) (akfb_str2_ne_str1 _ _ _)
            (akfb_str1_ne_str1 (by decide)) (akfb_str2_ne_str1 _ _ _) (akfb_str2_ne_str1 _ _ _)
            (akfb_str2_ne_str1 _ _ _) (akfb_str1_ne_str1 (by decide)) (akfb_str2_ne_str1 _ _ _)
            (akfb_str1_ne_str1 (by decide)), akfb_find_map_rename]
          dsimp only [UnivKissatGEnvTrEnv.lkenvKissat6, UnivKissatGEnvTrEnv.lkenvKissat5,
            UnivKissatGEnvTrEnv.lkenvKissat4, UnivKissatGEnvTrEnv.lkenvKissat3,
            UnivKissatGEnvTrEnv.lkenvKissat2, UnivKissatGEnvTrEnv.lkenvKissat1]
          rw [akfb_find_cons_ne (akfb_str2_ne_str1 _ _ _),
            akfb_find_cons_ne (akfb_str2_ne_str1 _ _ _),
            akfb_find_cons_ne (akfb_str1_ne_str1 (by decide)),
            akfb_find_cons_ne (akfb_str2_ne_str1 _ _ _),
            akfb_find_cons_ne (akfb_str2_ne_str1 _ _ _),
            akfb_find_cons_ne (akfb_str1_ne_str1 (by decide)),
            akfb_find_cons_ne (akfb_str1_ne_str1 (by decide)),
            akfb_find_cons_ne (akfb_str2_ne_str1 _ _ _),
            akfb_find_cons_ne (akfb_str2_ne_str1 _ _ _),
            akfb_find_cons_ne (akfb_str1_ne_str1 (by decide)),
            akfb_find_cons_ne (akfb_str2_ne_str1 _ _ _),
            akfb_find_cons_ne (akfb_str2_ne_str1 _ _ _),
            akfb_find_cons_ne (akfb_str2_ne_str1 _ _ _),
            akfb_find_cons_ne (akfb_str1_ne_str1 (by decide)),
            akfb_find_cons_ne (akfb_str2_ne_str1 _ _ _), akfb_find_cons_eq]; rfl
        obtain ⟨vc, hvc, _, huv, htr⟩ := hTr8.consts_tr _ _ hF6
        cases vc; simp [UnivKissatGEnvTrEnv.lkFalseIndValK] at huv; subst huv
        cases htr with | sort hu => cases hu; exact hvc
      exact wfStd3CastB_consistent_bounded hRes.2.2.2.1 (hRes.2.2.2.2.2.2.1.1 _ _ hFalseC)
    exact ⟨rc, _, _, _, _, hSi, hUniq, hAdd, hRes.2.2.2.1, hRes.2.2.2.2.1, hRes.2.2.2.2.2.1,
      hRes.2.2.2.2.2.2.1, hRes.2.2.2.2.2.2.2.1, hRes.2.2.2.2.2.2.2.2, hCons⟩
  have hFitXor : kissatXorSelfProgBytes.length + kissatFuelBytes.length + kissatWorkCap8K ≤
      qbe3MaxBytes := by
    rw [kissatXorSelfProgBytes_length, kissatFuelBytes_length]; unfold kissatWorkCap8K qbe3MaxBytes
    decide
  have hFitUns : kissatUnsatProgBytes.length + kissatFuelBytes.length + kissatWorkCap8K ≤
      qbe3MaxBytes := by
    rw [kissatUnsatProgBytes_length, kissatFuelBytes_length]; unfold kissatWorkCap8K qbe3MaxBytes
    decide
  have hFitSat : kissatSatProgBytes.length + kissatFuelBytes.length + kissatWorkCap8K ≤
      qbe3MaxBytes := by
    rw [kissatSatProgBytes_length, kissatFuelBytes_length]; unfold kissatWorkCap8K qbe3MaxBytes
    decide
  obtain ⟨rcX, bSX, bX, eX, lX, hSiX, _, hAddX, hWfX, hTrX, hAlX, hLeX, hCLkX, hCVX, hConsX⟩ :=
    hMakeThm kissatXorSelfProgBytes "kissat_xor_self_ok" hFitXor (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  obtain ⟨rcU, bSU, bU, eU, lU, _, hUniqU, hAddU, hWfU, hTrU, hAlU, hLeU, hCLkU, hCVU, hConsU⟩ :=
    hMakeThm kissatUnsatProgBytes "kissat_unsat_ok" hFitUns (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have hrcU20 : rcU = (20 : UInt64) :=
    (hUniqU 20 bvSolve_kissatUnsat_alignedSlabIndep_20).symm
  subst hrcU20
  obtain ⟨_, rcS, _, hSiS, _, _, hSatNeS⟩ :=
    bvSolve_arbCircuit_slabIndep_sound kissatSatProgBytes kissatFuelBytes kissatWorkCap8K hFitSat
  have hSatNe20 : rcS ≠ (20 : UInt64) :=
    hSatNeS ⟨kissatSatExpr, kissatSatProgBytes_parse, kissatSatExpr_not_unsat⟩
  obtain ⟨bSS, bS, _, hBudLeS, hTrS⟩ :=
    trEnvCastB_arbKissat kissatSatProgNat kissatFuelNat kissatWorkCap8K rcS.toNat
  have hAlS := envFreshAligned_arbKissat kissatSatProgNat kissatFuelNat kissatWorkCap8K rcS.toNat
  have hPassS := lkenvArbKissat_passes_pins kissatSatProgNat kissatFuelNat kissatWorkCap8K rcS.toNat
  have hRecsS := v2ArbKissatPinnedEnvRecsOk_arbKissat (progNat := kissatSatProgNat)
    (fuelNat := kissatFuelNat) (workCap := kissatWorkCap8K) (stubRet := rcS.toNat) hBudLeS
  have hEqS := akfEqEnvOk_arbKissat (progNat := kissatSatProgNat)
    (fuelNat := kissatFuelNat) (workCap := kissatWorkCap8K) (stubRet := rcS.toNat)
    (fun c us h => hBudLeS.1 c us h)
  have hNoForge20 : ¬ IsDefEqCastB (fun k => k ≤ 8) bS
      (envArbKissat kissatSatProgNat kissatFuelNat kissatWorkCap8K rcS.toNat) ocKissat10 0
      (fun _ => 0) [] (akfValTyV 20)
      (akfThmTypeV kissatSatProgNat kissatFuelNat kissatWorkCap8K 20) (.sort .zero) := by
    intro hDef
    have hEq20 : (20 : Nat) = rcS.toNat :=
      akfThm_claimRet_eq_stubRet_of_defEq hTrS hPassS hRecsS hEqS hDef
    exact hSatNe20 (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hEq20.symm))
  exact ⟨⟨kissatXorSelfProgBytes_parse, kissatXorSelfExpr_unsat,
      rcX, bSX, bX, eX, lX, hSiX, hAddX, hWfX, hTrX, hAlX, hLeX, hCLkX, hCVX, hConsX⟩,
    ⟨kissatUnsatProgBytes_parse, kissatUnsatExpr_unsat,
      bSU, bU, eU, lU, hAddU, hWfU, hTrU, hAlU, hLeU, hCLkU, hCVU, hConsU⟩,
    ⟨kissatSatProgBytes_parse, kissatSatExpr_not_unsat,
      rcS, bSS, bS, hSiS, hSatNe20, hTrS, hAlS, hPassS, hRecsS, hEqS, hNoForge20⟩⟩

end

#assert_std3 akfCallExpr
#assert_std3 akfCallVExpr
#assert_std3 akfThmType
#assert_std3 akfThmTypeV
#assert_std3 akfThmVal
#assert_std3 akfThmValV
#assert_std3 akfValTy
#assert_std3 akfValTyV
#assert_std3 akfThm
#assert_std3 akfThmDecl
#assert_std3 akfEq1NatPi1
#assert_std3 akfEq1NatPi2
#assert_std3 akfEqRefl1NatPi
#assert_std3 akfEvPi2
#assert_std3 akfEvPi3
#assert_std3 akfEvPi4
#assert_std3 akfEvApp2
#assert_std3 akfEvApp3
#assert_std3 akfEvApp4
#assert_std3 akfExpectedTy
#assert_std3 AkfCacheInv
#assert_std3 akfCacheInv_of_empty
#assert_std3 akfThm_tr_and_types
#assert_std3 akfThm_claimRet_eq_stubRet_of_defEq
#assert_std3 akfThm_claimRet_ne_stubRet_not_defEq
#assert_std3 akfThm_addConst_fullCic
#assert_std3 akfEqEnvOk_arbKissat
#assert_std3 akfArbKissat_find_str1_none
#assert_std3 akfThm_respectsStdHooks_str1
#assert_std3 akf_concrete_3circuits_pure_witness

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitDeclHooksBase
