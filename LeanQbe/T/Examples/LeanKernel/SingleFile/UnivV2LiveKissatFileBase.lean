/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatToCicWitEnv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatHitWhnf
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundDeclContains
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicCore
import LeanQbe.T.Examples.Native.BvSolveInKernelBridge
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Live Kissat End-to-End Theorem File Base (`SingleFile/UnivV2LiveKissatFileBase`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option framecalc.check true`, `set_option autoImplicit false`, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open
`structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Pure semantic, typing, cache-invariant, and Full-CIC `.thmDecl` environment-extension layer for
lifting MR 218's ZERO-`hToCic` real `Nat`-literal Live Kissat HIT through
`lk_env_add_decl` (`.thmDecl`) on `kissat_unsat_ok` (paired in the X64 leaf test with `≤ 8 MiB`
`x64Target.FnSpecGen` on `lk_sf_v2_check_file_mode_v_with_jit`):
1. Exact target theorem family (`kfUnsatCallExpr`, `kfUnsatThmType`, `kfUnsatThmVal`,
   `kfUnsatThmDecl`, `kfKissatUnsatOkDecl`) parameterized by fresh `thmNm` and arbitrary
   `claimRet : Nat` (NOT assumed `= 20`!).
2. Deterministic canonical inference map (`kfExpectedTy`) and sound TC cache invariant
   (`KfCacheInv`) over `SfTcCaches` (`mInfer`, `mInferOnly`, empty `mWhnf`, empty `mFail`,
   sound `mDefEq`).
3. Pure Full-CIC typing & `.thm` step theorems (`kfThm_tr_and_types`, `kfThm_addConst_fullCic`)
   producing `WFStd3CastB ∧ TrEnvCastB ∧ EnvFreshAligned ∧ env.LE env' ∧ LkEnvContainsDecl ∧
   VEnvContainsDecl ∧ kissatUnsatExpr.Unsat` plus negative-control obstruction for `claimRet ≠ 20`.
4. Concrete `0`-hyp reachability on `(envKissatStrLit, lkenvKissatStrLit)` +
   `kfKissatUnsatOkDecl` (verifying every precondition, fresh name, `RespectsStdHooks`, and
   logical consistency `¬ ∃ t, HasTypeCastB ... False` of the extended environment!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatFileBase

open LeanQbe.T hiding VEnv
open LeanQbe.T.Native LeanQbe.T.Native.NatBytes
open LeanQbe.T.Examples.Native.BvSolve LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.LeanKernel
open Core.Spec Core.ProofsTwoZone
open Env.Spec Env.ProofsEnv Env.DeclCicBridge
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore
open KissatWitness NativeBinWp
open UnivHeapDen hiding LkHeapDen
open UnivKissat10ModeVStepsAccel
open UnivTcCicEnvWpInv (SfTcCaches)
open UnivTcCicEnvWpCacheBase (sfGetMap sfGetPset)
open UnivTcFullCicBase (WFStd3CastB AddDeclCastB wfStd3CastB_model_exists_cast
  wfStd3CastB_consistent_bounded)
open UnivTcFullCicCastEnv (TrEnvCastB trEnvCastB_addConst_cic)
open UnivMetaCicCore (str_lit_ty_of_stdString)
open UnivMetaIndPreserveStepCore (budAddConst budAddDefn)
open UnivMetaIndPreserveWitnessHelpers (lkEqIndValW lkEqReflValW)
open UnivMetaIndPreserveWitness (vNameUInt64W)
open UnivKissatGEnvEnv (vNameByteArray vNameByteArrayMk vNameNativeBinWp vNameNativeBinWpCtor
  vNameEvalNativeBinRc vNameBvSolveRc vNameKissatUnsatOk vBAExpr ocKissat10)
open UnivV2AccelSoundBase (lkV2BaMkApp)
open UnivV2PinDynSem (kissatWorkCap8K kwPinSpecs kwPinWpCtorType kwPinEvalNbType
  lkSfEnvPassesPins VEnvHasNatRec1 VEnvHasByteArrayRec1 VEnvHasNativeBinWpRec0
  v2Nb5_evalNativeBinRc_delta_beta_castB trNatLit_inj_of_envModel)
open UnivV2QuotAndNonIndSoundDeclContains (LkEnvContainsDecl VEnvContainsDecl
  lkEnvContainsDecl_thm_of_addConst lkEnvContainsDecl_to_vEnv)
open UnivV2LiveKissatToCicBase
open UnivV2LiveKissatToCicWitEnv

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / RiscV imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2LiveKissatFileBase leaked arch imports: {arch.toList}"

/-! ## 1. Target Kissat UNSAT Theorem Expressions, Declarations, & Canonical Expected Types -/

public section

/-- Canonical `LkExpr` 5-arg `evalNativeBinRc` call for `kissatUnsatProgNat` (`workCap = 8192`). -/
@[expose] def kfUnsatCallExpr : LkExpr :=
  lkMkAppSpine (.const (lkStrName1 "evalNativeBinRc") [])
    [.lit (.strVal "bv_solve_bytes_buf".toUTF8.data.toList),
     lkV2BaMkApp (.lit (.natVal kissatUnsatProgNat)),
     lkV2BaMkApp (.lit (.natVal kissatFuelNat)),
     .lit (.natVal kissatWorkCap8K),
     .const (lkStrName2 "NativeBinWp" "mk_bv_unsat") []]

/-- Exact `VExpr` translation of `kfUnsatCallExpr`. -/
@[expose] def kfUnsatCallVExpr : VExpr :=
  VExpr.apps (.const vNameEvalNativeBinRc [])
    [trStrLit "bv_solve_bytes_buf".toUTF8.data.toList,
     vBAExpr kissatUnsatProgNat, vBAExpr kissatFuelNat, trNatLit kissatWorkCap8K,
     .const vNameNativeBinWpCtor []]

/-- Target theorem type `Eq.{1} UInt64 kfUnsatCallExpr claimRet` for arbitrary `claimRet : Nat`. -/
@[expose] def kfUnsatThmType (claimRet : Nat) : LkExpr :=
  .app (.app (.app (.const (lkStrName1 "Eq") [.succ .zero]) (.const (lkStrName1 "UInt64") []))
    kfUnsatCallExpr) (.lit (.natVal claimRet))

/-- Exact `VExpr` translation of `kfUnsatThmType claimRet`. -/
@[expose] def kfUnsatThmTypeV (claimRet : Nat) : VExpr :=
  VExpr.apps (.const vNameEq [.succ .zero])
    [.const vNameUInt64W [], kfUnsatCallVExpr, trNatLit claimRet]

/-- Target theorem proof term `Eq.refl.{1} UInt64 claimRet` for arbitrary `claimRet : Nat`. -/
@[expose] def kfUnsatThmVal (claimRet : Nat) : LkExpr :=
  .app (.app (.const (lkStrName2 "Eq" "refl") [.succ .zero]) (.const (lkStrName1 "UInt64") []))
    (.lit (.natVal claimRet))

/-- Exact `VExpr` translation of `kfUnsatThmVal claimRet`. -/
@[expose] def kfUnsatThmValV (claimRet : Nat) : VExpr :=
  VExpr.apps (.const vNameEqRefl [.succ .zero]) [.const vNameUInt64W [], trNatLit claimRet]

/-- Inferred type of `kfUnsatThmVal claimRet`: `Eq.{1} UInt64 claimRet claimRet`. -/
@[expose] def kfUnsatValTy (claimRet : Nat) : LkExpr :=
  .app (.app (.app (.const (lkStrName1 "Eq") [.succ .zero]) (.const (lkStrName1 "UInt64") []))
    (.lit (.natVal claimRet))) (.lit (.natVal claimRet))

/-- Exact `VExpr` translation of `kfUnsatValTy claimRet`. -/
@[expose] def kfUnsatValTyV (claimRet : Nat) : VExpr :=
  VExpr.apps (.const vNameEq [.succ .zero])
    [.const vNameUInt64W [], trNatLit claimRet, trNatLit claimRet]

/-- Parameterized `LkTheoremVal` for `thmNm : Eq.{1} UInt64 kfUnsatCallExpr claimRet :=
Eq.refl.{1} UInt64 claimRet`. -/
@[expose] def kfUnsatThm (thmNm : LkName) (claimRet : Nat) : LkTheoremVal :=
  { toConstantVal := { name := thmNm, levelParams := [], type := kfUnsatThmType claimRet }
  , value := kfUnsatThmVal claimRet
  , all := [] }

/-- Parameterized `LkDecl` `.thmDecl (kfUnsatThm thmNm claimRet)`. -/
@[expose] def kfUnsatThmDecl (thmNm : LkName) (claimRet : Nat) : LkDecl :=
  .thmDecl (kfUnsatThm thmNm claimRet)

/-- Concrete primary theorem declaration `kissat_unsat_ok` (`claimRet = 20`). -/
@[expose] def kfKissatUnsatOkDecl : LkDecl :=
  kfUnsatThmDecl (lkStrName1 "kissat_unsat_ok") 20

/-- Canonical instantiated `Eq.{1}` Pi type: `∀ (x : Type 0) (x : #0) (x : #1), Prop`. -/
@[expose] def kfEq1PiTy : LkExpr :=
  let bx := lkStrName1 "x"
  .forallE bx (.sort (.succ .zero))
    (.forallE bx (.bvar 0) (.forallE bx (.bvar 1) (.sort .zero) .default) .default) .default

/-- Canonical instantiated `Eq.{1} UInt64` Pi type: `∀ (x : UInt64) (x : UInt64), Prop`. -/
@[expose] def kfEq1U64Pi1 : LkExpr :=
  let bx := lkStrName1 "x"; let eU64 := LkExpr.const (lkStrName1 "UInt64") []
  .forallE bx eU64 (.forallE bx eU64 (.sort .zero) .default) .default

/-- Canonical instantiated `Eq.{1} UInt64 a` Pi type: `∀ (x : UInt64), Prop`. -/
@[expose] def kfEq1U64Pi2 : LkExpr :=
  .forallE (lkStrName1 "x") (.const (lkStrName1 "UInt64") []) (.sort .zero) .default

/-- Canonical instantiated `Eq.refl.{1}` Pi type. -/
@[expose] def kfEqRefl1PiTy : LkExpr :=
  let bx := lkStrName1 "x"
  .forallE bx (.sort (.succ .zero))
    (.forallE bx (.bvar 0)
      (.app (.app (.app (.const (lkStrName1 "Eq") [.succ .zero]) (.bvar 1)) (.bvar 0)) (.bvar 0))
      .default) .default

/-- Canonical instantiated `Eq.refl.{1} UInt64` Pi type. -/
@[expose] def kfEqRefl1U64Pi : LkExpr :=
  let bx := lkStrName1 "x"; let eU64 := LkExpr.const (lkStrName1 "UInt64") []
  .forallE bx eU64
    (.app (.app (.app (.const (lkStrName1 "Eq") [.succ .zero]) eU64) (.bvar 0)) (.bvar 0))
    .default

/-- Partial-application Pi types `kfEvPi1..4` along `kfUnsatCallExpr`. -/
@[expose] def kfEvPi1 : LkExpr :=
  let eBA := LkExpr.const (lkStrName1 "ByteArray") []
  let eU64 := LkExpr.const (lkStrName1 "UInt64") []
  let eSym := LkExpr.lit (.strVal "bv_solve_bytes_buf".toUTF8.data.toList)
  let eWp := LkExpr.app (.app (.app (.app (.const (lkStrName1 "NativeBinWp") []) eSym)
    (.bvar 2)) (.bvar 1)) (.bvar 0)
  .forallE (lkStrName1 "b0") eBA (.forallE (lkStrName1 "b1") eBA
    (.forallE (lkStrName1 "w") eU64 (.forallE (lkStrName1 "h") eWp eU64 .default) .default)
    .default) .default

@[expose] def kfEvPi2 : LkExpr :=
  let eBA := LkExpr.const (lkStrName1 "ByteArray") []
  let eU64 := LkExpr.const (lkStrName1 "UInt64") []
  let eSym := LkExpr.lit (.strVal "bv_solve_bytes_buf".toUTF8.data.toList)
  let eB0 := lkV2BaMkApp (.lit (.natVal kissatUnsatProgNat))
  let eWp := LkExpr.app (.app (.app (.app (.const (lkStrName1 "NativeBinWp") []) eSym) eB0)
    (.bvar 1)) (.bvar 0)
  .forallE (lkStrName1 "b1") eBA
    (.forallE (lkStrName1 "w") eU64 (.forallE (lkStrName1 "h") eWp eU64 .default) .default)
    .default

@[expose] def kfEvPi3 : LkExpr :=
  let eU64 := LkExpr.const (lkStrName1 "UInt64") []
  let eSym := LkExpr.lit (.strVal "bv_solve_bytes_buf".toUTF8.data.toList)
  let eB0 := lkV2BaMkApp (.lit (.natVal kissatUnsatProgNat))
  let eB1 := lkV2BaMkApp (.lit (.natVal kissatFuelNat))
  let eWp := LkExpr.app (.app (.app (.app (.const (lkStrName1 "NativeBinWp") []) eSym) eB0) eB1)
    (.bvar 0)
  .forallE (lkStrName1 "w") eU64 (.forallE (lkStrName1 "h") eWp eU64 .default) .default

@[expose] def kfEvPi4 : LkExpr :=
  .forallE (lkStrName1 "h") (kwPinWpCtorType kissatWorkCap8K)
    (.const (lkStrName1 "UInt64") []) .default

/-- Partial applications `kfEvApp1..4` along `kfUnsatCallExpr`. -/
@[expose] def kfEvApp1 : LkExpr :=
  .app (.const (lkStrName1 "evalNativeBinRc") [])
    (.lit (.strVal "bv_solve_bytes_buf".toUTF8.data.toList))

@[expose] def kfEvApp2 : LkExpr :=
  .app kfEvApp1 (lkV2BaMkApp (.lit (.natVal kissatUnsatProgNat)))

@[expose] def kfEvApp3 : LkExpr :=
  .app kfEvApp2 (lkV2BaMkApp (.lit (.natVal kissatFuelNat)))

@[expose] def kfEvApp4 : LkExpr :=
  .app kfEvApp3 (.lit (.natVal kissatWorkCap8K))

/-- Deterministic canonical inferred type for every subexpression encountered while checking
`kfUnsatThmDecl thmNm claimRet`. -/
@[expose] def kfExpectedTy (e : LkExpr) : Option LkExpr :=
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
      some (kwPinWpCtorType kissatWorkCap8K)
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
    else if f == kfEvApp1 ∧ a == lkV2BaMkApp (.lit (.natVal kissatUnsatProgNat)) then
      some kfEvPi2
    else if f == kfEvApp2 ∧ a == lkV2BaMkApp (.lit (.natVal kissatFuelNat)) then
      some kfEvPi3
    else if f == kfEvApp3 ∧ a == .lit (.natVal kissatWorkCap8K) then
      some kfEvPi4
    else if f == kfEvApp4 ∧ a == .const (lkStrName2 "NativeBinWp" "mk_bv_unsat") [] then
      some eU64
    else if f == .const (lkStrName1 "Eq") [.succ .zero] ∧ a == eU64 then
      some kfEq1U64Pi1
    else if f == .app (.const (lkStrName1 "Eq") [.succ .zero]) eU64 then
      if a == kfUnsatCallExpr then some kfEq1U64Pi2
      else match a with | .lit (.natVal _) => some kfEq1U64Pi2 | _ => none
    else if f == .app (.app (.const (lkStrName1 "Eq") [.succ .zero]) eU64) kfUnsatCallExpr then
      match a with | .lit (.natVal _) => some (.sort .zero) | _ => none
    else match f with
      | .app (.app (.const nm [.succ .zero]) u) (.lit (.natVal _)) =>
        if nm == lkStrName1 "Eq" ∧ u == eU64 then
          match a with | .lit (.natVal _) => some (.sort .zero) | _ => none
        else none
      | .const nm [.succ .zero] =>
        if nm == lkStrName2 "Eq" "refl" ∧ a == eU64 then some kfEqRefl1U64Pi else none
      | .app (.const nm [.succ .zero]) u =>
        if nm == lkStrName2 "Eq" "refl" ∧ u == eU64 then
          match a with | .lit (.natVal n) => some (kfUnsatValTy n) | _ => none
        else none
      | _ => none
  | _ => none

/-- Standard `Eq` + `Eq.refl` presence & budget admissibility at universe level `1`. -/
@[expose] def KfEqEnvOk (bud : VBudget) (lkenv : LkEnv) : Prop :=
  lkenv.find? (lkStrName1 "Eq") = some (.inductInfo lkEqIndValW) ∧
  lkenv.find? (lkStrName2 "Eq" "refl") = some (.ctorInfo lkEqReflValW) ∧
  bud.okConst vNameEq [1] ∧
  bud.okConst vNameEqRefl [1]

/-- Sound TC cache invariant over `SfTcCaches` maintained across ALL 5 adapter calls during
`lk_env_add_decl` on `kfUnsatThmDecl thmNm claimRet`:
- `mInfer` & `mInferOnly`: every active entry `(k, v)` satisfies `kfExpectedTy kE = some vE`,
- `mWhnf` & `mFail`: 100% empty (`cap = 0, es = []`),
- `mDefEq`: every active pair `(a, b)` satisfies Full-CIC `IsDefEqCastB` at `lps = []`, `v = 0`! -/
@[expose] def KfCacheInv (bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (H : LkHeapMap) (cs : SfTcCaches) : Prop :=
  (∀ ent ∈ (sfGetMap cs .infer).es, ent.state ≠ 0#32 →
    ∃ kE vE, LiveExprIn H ent.key kE ∧ LiveExprIn H ent.val vE ∧ kfExpectedTy kE = some vE) ∧
  (∀ ent ∈ (sfGetMap cs .inferOnly).es, ent.state ≠ 0#32 →
    ∃ kE vE, LiveExprIn H ent.key kE ∧ LiveExprIn H ent.val vE ∧ kfExpectedTy kE = some vE) ∧
  ((sfGetMap cs .whnf).cap = 0#64 ∧ (sfGetMap cs .whnf).es = []) ∧
  ((sfGetPset cs .fail).cap = 0#64 ∧ (sfGetPset cs .fail).es = []) ∧
  (∀ ent ∈ (sfGetPset cs .defEq).es, ent.state ≠ 0#64 →
    ∃ aE bE a' b' T,
      LiveExprIn H ent.a aE ∧ LiveExprIn H ent.b bE ∧
      TrExprS env lkenv [] .empty aE a' ∧ TrExprS env lkenv [] .empty bE b' ∧
      IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] a' b' T)

/-- Empty caches satisfy `KfCacheInv` unconditionally. -/
theorem kfCacheInv_of_empty {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {H : LkHeapMap} {cs : SfTcCaches}
    (h0 : (sfGetMap cs .infer).es = []) (h1 : (sfGetMap cs .inferOnly).es = [])
    (h2 : (sfGetMap cs .whnf).cap = 0#64 ∧ (sfGetMap cs .whnf).es = [])
    (h3 : (sfGetPset cs .fail).cap = 0#64 ∧ (sfGetPset cs .fail).es = [])
    (h4 : (sfGetPset cs .defEq).es = []) :
    KfCacheInv bud env oc lkenv H cs :=
  ⟨fun _ hm => (by rw [h0] at hm; cases hm),
   fun _ hm => (by rw [h1] at hm; cases hm),
   h2, h3,
   fun _ hm => (by rw [h4] at hm; cases hm)⟩

end

/-! ## 2. Pure CIC Typing & `.thm` Environment Extension Theorems -/

private theorem kfb_tr_eq_ty {env : Spec.VEnv} {lkenv : LkEnv} {e' : VExpr}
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
              cases h6 with | sort hu6 =>
                cases hu6; rfl

private theorem kfb_tr_eqRefl_ty {env : Spec.VEnv} {lkenv : LkEnv} {e' : VExpr}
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

private theorem kfb_level_inst_nil : ∀ l : VLevel, l.WF 0 → l.inst [] = l
  | .zero, _ => rfl
  | .succ l, h => by simp [VLevel.inst, kfb_level_inst_nil l h]
  | .max a b, ⟨ha, hb⟩ => by simp [VLevel.inst, kfb_level_inst_nil a ha, kfb_level_inst_nil b hb]
  | .imax a b, ⟨ha, hb⟩ => by simp [VLevel.inst, kfb_level_inst_nil a ha, kfb_level_inst_nil b hb]
  | .param _, h => absurd h (Nat.not_lt_zero _)

private theorem kfb_expr_instL_nil : ∀ e : VExpr, e.LevelWF 0 → e.instL [] = e
  | .bvar _, _ => rfl
  | .sort l, h => by simp [VExpr.instL, kfb_level_inst_nil l h]
  | .const c ls, h => by
    simp only [VExpr.instL]; congr 1
    induction ls with
    | nil => rfl
    | cons l rest ih =>
      simp only [List.map_cons]
      exact congr (congrArg List.cons (kfb_level_inst_nil l (h l List.mem_cons_self)))
        (ih fun l' hl' => h l' (List.mem_cons_of_mem l hl'))
  | .app f a, ⟨hf, ha⟩ => by simp [VExpr.instL, kfb_expr_instL_nil f hf, kfb_expr_instL_nil a ha]
  | .lam A b, ⟨hA, hb⟩ => by simp [VExpr.instL, kfb_expr_instL_nil A hA, kfb_expr_instL_nil b hb]
  | .forallE A B, ⟨hA, hB⟩ => by
      simp [VExpr.instL, kfb_expr_instL_nil A hA, kfb_expr_instL_nil B hB]

private theorem kfb_const_hasType {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {c : VName} {ci : VConstant} {ls : List VLevel}
    (hc : env.constants c = some ci) (hl : ls.length = ci.uvars)
    (hw : ∀ l ∈ ls, l.WF 0) (hok : bud.okConst c (ls.map (VLevel.eval (fun _ => 0)))) :
    HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] (.const c ls) (ci.type.instL ls) :=
  .constDF hc hl hl hw hw (VLevel.listEquiv_refl ls) hok

private theorem kfb_trNatLit_hasType {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hNat : VEnvHasNatRec1 bud env) :
    ∀ n : Nat,
      HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
        (trNatLit n) (.const vNameNat [])
  | 0 => kfb_const_hasType (ls := []) hNat.2.1 rfl (fun _ h => nomatch h) hNat.2.2.2.2.2.2.2.1
  | n + 1 =>
    .appDF (kfb_const_hasType (ls := []) hNat.2.2.1 rfl (fun _ h => nomatch h)
      hNat.2.2.2.2.2.2.2.2.1) (kfb_trNatLit_hasType hNat n)

private theorem kfb_vBAExpr_hasType {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hNat : VEnvHasNatRec1 bud env) (hBa : VEnvHasByteArrayRec1 bud env) (n : Nat) :
    HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (vBAExpr n) (.const vNameByteArray []) :=
  .appDF (kfb_const_hasType (ls := []) hBa.2.2.1 rfl (fun _ h => nomatch h) hBa.2.2.2.2.2.2.2.1)
    (kfb_trNatLit_hasType hNat n)

private theorem kfb_trNatLit_u64_hasType {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hNat : VEnvHasNatRec1 bud env)
    (hWp : VEnvHasNativeBinWpRec0 bud env
      (trStrLit "bv_solve_bytes_buf".toUTF8.data.toList)
      kissatUnsatProgNat kissatFuelNat kissatWorkCap8K) (n : Nat) :
    HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (trNatLit n) (.const vNameUInt64W []) := by
  have hEq : IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (.const vNameUInt64W []) (.const vNameNat []) (.sort (.succ .zero)) :=
    .extra (ls := []) hWp.2.2.2.1 rfl (fun _ h => nomatch h) hWp.2.2.2.2.2.2.2.2.2.1
  exact .defeq (u := .succ .zero) (by decide) (.symm hEq) (kfb_trNatLit_hasType hNat n)

private theorem kfb_const_wf0 {c : VName} {ls : List VLevel}
    (h : ∀ l ∈ ls, l.WF 0) : (VExpr.const c ls).WF 0 0 := ⟨h, trivial⟩

private theorem kfb_app_wf0 {f a : VExpr} (hf : f.WF 0 0) (ha : a.WF 0 0) :
    (VExpr.app f a).WF 0 0 := ⟨⟨hf.1, ha.1⟩, ⟨hf.2, ha.2⟩⟩

private theorem kfb_trNatLit_wf : ∀ n : Nat, (trNatLit n).WF 0 0
  | 0 => kfb_const_wf0 (fun _ h => nomatch h)
  | n + 1 => kfb_app_wf0 (kfb_const_wf0 (fun _ h => nomatch h)) (kfb_trNatLit_wf n)

private theorem kfb_trNatLit_hasConst {env : Spec.VEnv}
    (hZ : env.constants vNameNatZero ≠ none) (hS : env.constants vNameNatSucc ≠ none) :
    ∀ n : Nat, (trNatLit n).hasConst (fun x => (env.constants x).isNone) = false
  | 0 => by simp [trNatLit, vNatZero, VExpr.hasConst, Option.isSome_iff_ne_none.mpr hZ]
  | n + 1 => by
    simp [trNatLit, vNatSucc, VExpr.hasConst, Option.isSome_iff_ne_none.mpr hS,
      kfb_trNatLit_hasConst hZ hS n]

private theorem kfb_trStrLit_wf_hasConst {env : Spec.VEnv}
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
  have hCharWf : charC.WF 0 0 := kfb_const_wf0 (fun _ h => nomatch h)
  have hNilWf : nilC.WF 0 0 :=
    kfb_app_wf0 (kfb_const_wf0 (fun l hl => by simp at hl; subst hl; trivial)) hCharWf
  have hConsWf : consC.WF 0 0 :=
    kfb_app_wf0 (kfb_const_wf0 (fun l hl => by simp at hl; subst hl; trivial)) hCharWf
  have hOfNWf : ofNatC.WF 0 0 := kfb_const_wf0 (fun _ h => nomatch h)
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
      refine ⟨kfb_app_wf0 (kfb_app_wf0 hConsWf (kfb_app_wf0 hOfNWf (kfb_trNatLit_wf cp))) ih.1, ?_⟩
      simp [consC, charC, ofNatC, VExpr.hasConst, Option.isSome_iff_ne_none.mpr hLC,
        Option.isSome_iff_ne_none.mpr hCh, Option.isSome_iff_ne_none.mpr hChOf,
        kfb_trNatLit_hasConst hZ hS cp, ih.2]
  have ⟨h1, h2⟩ := hGo (lkUtf8CodePoints bs)
  exact ⟨kfb_app_wf0 (kfb_const_wf0 (fun _ h => nomatch h)) h1, by
    change ((env.constants vNameStringOfList).isNone ||
      (List.foldr (fun cp acc => (consC.app (ofNatC.app (trNatLit cp))).app acc)
        nilC (lkUtf8CodePoints bs)).hasConst (fun x => (env.constants x).isNone)) = false
    rw [h2]; simp [Option.isSome_iff_ne_none.mpr hSO]⟩

private theorem kfb_tr_unsatCall {env : Spec.VEnv} {lkenv : LkEnv} :
    TrExprS env lkenv [] .empty kfUnsatCallExpr kfUnsatCallVExpr := by
  unfold kfUnsatCallExpr kfUnsatCallVExpr lkMkAppSpine lkV2BaMkApp
  exact .app (.app (.app (.app (.app (.const rfl) .lit)
    (.app (.const rfl) .lit)) (.app (.const rfl) .lit)) .lit) (.const rfl)

private theorem kfb_find_cons_ne {nm a : LkName} {ci : LkConstInfo}
    {rest : List (LkName × LkConstInfo)} (hne : a ≠ nm) :
    ((a, ci) :: rest).find? (fun p => p.1 == nm) = rest.find? (fun p => p.1 == nm) := by
  simp only [List.find?_cons, beq_eq_false_iff_ne.mpr hne]

private theorem kfb_find_cons_eq {nm : LkName} {ci : LkConstInfo}
    {rest : List (LkName × LkConstInfo)} :
    ((nm, ci) :: rest).find? (fun p => p.1 == nm) = some (nm, ci) := by
  simp only [List.find?_cons, beq_self_eq_true]

private theorem kfb_str1_ne_str1 {a b : String} (h : a ≠ b) :
    lkStrName1 a ≠ lkStrName1 b := fun heq => by
  simp only [lkStrName1] at heq; injection heq with _ hbs
  exact h (String.toUTF8_toList_inj hbs)

private theorem kfb_str2_ne_str1 (a b c : String) :
    lkStrName2 a b ≠ lkStrName1 c := fun heq => by
  simp only [lkStrName2, lkStrName1] at heq; cases heq

private theorem kfb_str1_ne_str2 (a b c : String) :
    lkStrName1 a ≠ lkStrName2 b c := fun heq => by
  simp only [lkStrName2, lkStrName1] at heq; cases heq

private theorem kfb_str2_ne_str2_fst {a1 b1 a2 b2 : String} (h : a1 ≠ a2) :
    lkStrName2 a1 b1 ≠ lkStrName2 a2 b2 := fun heq => by
  simp only [lkStrName2] at heq; injection heq with h1 _
  injection h1 with _ hbs; exact h (String.toUTF8_toList_inj hbs)

private theorem kfb_str2_ne_str2_snd {a b1 b2 : String} (h : b1 ≠ b2) :
    lkStrName2 a b1 ≠ lkStrName2 a b2 := fun heq => by
  simp only [lkStrName2] at heq; injection heq with _ hbs
  exact h (String.toUTF8_toList_inj hbs)

public section

/-- **Pure Full-CIC Typing & Translation Bundle (`kfThm_tr_and_types`):**
for ANY 12-pin `mv_kissat_cic` + `KfEqEnvOk` environment `(budSub, bud, env, oc, lkenv)` and ANY
`claimRet : Nat`, derives:
1. Exact `TrExprS` for `kfUnsatCallExpr`, `kfUnsatThmType claimRet`, `kfUnsatThmVal claimRet`,
   `kfUnsatValTy claimRet`,
2. Exact Full-CIC `HasTypeCastB` for `kfUnsatCallVExpr : UInt64`,
   `kfUnsatThmTypeV claimRet : Prop`, `kfUnsatThmValV claimRet : kfUnsatValTyV claimRet`,
   `kfUnsatValTyV claimRet : Prop`,
3. Exact `IsDefEqCastB` `kfUnsatCallVExpr =def= trNatLit 20` at `UInt64`,
4. `WF 0 0` and `hasConst isNone = false` for `kfUnsatThmTypeV claimRet` and
   `kfUnsatThmValV claimRet`! -/
theorem kfThm_tr_and_types {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hPass : lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20))
    (hRecs : V2KissatPinnedEnvRecsOk bud env)
    (hEqOk : KfEqEnvOk bud lkenv) (claimRet : Nat) :
    TrExprS env lkenv [] .empty kfUnsatCallExpr kfUnsatCallVExpr ∧
    TrExprS env lkenv [] .empty (kfUnsatThmType claimRet) (kfUnsatThmTypeV claimRet) ∧
    TrExprS env lkenv [] .empty (kfUnsatThmVal claimRet) (kfUnsatThmValV claimRet) ∧
    TrExprS env lkenv [] .empty (kfUnsatValTy claimRet) (kfUnsatValTyV claimRet) ∧
    HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      kfUnsatCallVExpr (.const vNameUInt64W []) ∧
    HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (kfUnsatThmTypeV claimRet) (.sort .zero) ∧
    HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (kfUnsatThmValV claimRet) (kfUnsatValTyV claimRet) ∧
    HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (kfUnsatValTyV claimRet) (.sort .zero) ∧
    IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      kfUnsatCallVExpr (trNatLit 20) (.const vNameUInt64W []) ∧
    (kfUnsatThmTypeV claimRet).WF 0 0 ∧ (kfUnsatThmValV claimRet).WF 0 0 ∧
    (kfUnsatThmTypeV claimRet).hasConst (fun n => (env.constants n).isNone) = false ∧
    (kfUnsatThmValV claimRet).hasConst (fun n => (env.constants n).isNone) = false := by
  obtain ⟨hStr, hNat, hBa, hWp, hOkDf20⟩ := hRecs
  have hF := trEnvCastB_kwPinSpecs_env_facts hTr hPass
  obtain ⟨vcEq, hEqC, _, huvEq, htrEq⟩ := hTr.consts_tr _ _ hEqOk.1
  obtain ⟨vcRefl, hReflC, _, huvRefl, htrRefl⟩ := hTr.consts_tr _ _ hEqOk.2.1
  cases vcEq; simp only [lkEqIndValW, LkConstInfo.toConstantVal, List.length_cons,
    List.length_nil] at huvEq; subst huvEq
  have hEqTyEq := kfb_tr_eq_ty htrEq; subst hEqTyEq
  cases vcRefl; simp only [lkEqReflValW, LkConstInfo.toConstantVal, List.length_cons,
    List.length_nil] at huvRefl; subst huvRefl
  have hReflTyEq := kfb_tr_eqRefl_ty htrRefl; subst hReflTyEq
  have hStrNe : env.constants vNameString ≠ none := by simp [hWp.1]
  have hSymTy : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (trStrLit "bv_solve_bytes_buf".toUTF8.data.toList) (.const vNameString []) :=
    str_lit_ty_of_stdString hStr hStrNe _ (fun _ => 0)
  have hB0Ty := kfb_vBAExpr_hasType (oc := oc) hNat hBa kissatUnsatProgNat
  have hB1Ty := kfb_vBAExpr_hasType (oc := oc) hNat hBa kissatFuelNat
  have hWcTy := kfb_trNatLit_u64_hasType (oc := oc) hNat hWp kissatWorkCap8K
  have hClaimTy := kfb_trNatLit_u64_hasType (oc := oc) hNat hWp claimRet
  rcases hStr hStrNe with ⟨_, _, _, _, hCharC, _, hCharOfC, _, _, _, hListNilC, _,
    hListConsC, _, hStrOfC, _⟩
  have hStrWfHc := kfb_trStrLit_wf_hasConst
    (fun h => by rw [hNat.2.1] at h; cases h) (fun h => by rw [hNat.2.2.1] at h; cases h)
    (fun h => by rw [hCharC] at h; cases h) (fun h => by rw [hCharOfC] at h; cases h)
    (fun h => by rw [hListNilC] at h; cases h) (fun h => by rw [hListConsC] at h; cases h)
    (fun h => by rw [hStrOfC] at h; cases h)
    "bv_solve_bytes_buf".toUTF8.data.toList
  have hWpAppWf : (VExpr.apps (.const vNameNativeBinWp [])
      [trStrLit "bv_solve_bytes_buf".toUTF8.data.toList,
       vBAExpr kissatUnsatProgNat, vBAExpr kissatFuelNat, trNatLit kissatWorkCap8K]).LevelWF 0 :=
    (kfb_app_wf0 (kfb_app_wf0 (kfb_app_wf0 (kfb_app_wf0
      (kfb_const_wf0 (ls := []) (fun _ h => nomatch h)) hStrWfHc.1)
      (kfb_app_wf0 (kfb_const_wf0 (ls := []) (fun _ h => nomatch h))
        (kfb_trNatLit_wf kissatUnsatProgNat)))
      (kfb_app_wf0 (kfb_const_wf0 (ls := []) (fun _ h => nomatch h))
        (kfb_trNatLit_wf kissatFuelNat)))
      (kfb_trNatLit_wf kissatWorkCap8K)).1
  have hPrfTy : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (.const vNameNativeBinWpCtor [])
      (VExpr.apps (.const vNameNativeBinWp [])
        [trStrLit "bv_solve_bytes_buf".toUTF8.data.toList,
         vBAExpr kissatUnsatProgNat, vBAExpr kissatFuelNat, trNatLit kissatWorkCap8K]) := by
    have h0 := kfb_const_hasType (oc := oc) (ls := []) hWp.2.2.2.2.2.1 rfl
      (fun _ h => nomatch h) hWp.2.2.2.2.2.2.2.2.2.2.2.1
    rwa [kfb_expr_instL_nil _ hWpAppWf] at h0
  have hDefNat : IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      kfUnsatCallVExpr (trNatLit 20) (.const vNameNat []) :=
    v2Nb5_evalNativeBinRc_delta_beta_castB hTr hNat hWp hPass hOkDf20 hSymTy hB0Ty hB1Ty hWcTy
      hPrfTy
  have hU64EqNat : IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (.const vNameUInt64W []) (.const vNameNat []) (.sort (.succ .zero)) :=
    .extra (ls := []) hWp.2.2.2.1 rfl (fun _ h => nomatch h) hWp.2.2.2.2.2.2.2.2.2.1
  have hDefU64 : IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      kfUnsatCallVExpr (trNatLit 20) (.const vNameUInt64W []) :=
    .defeq (u := .succ .zero) (by decide) (.symm hU64EqNat) hDefNat
  have hCallTy : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      kfUnsatCallVExpr (.const vNameUInt64W []) := hDefU64.trans (.symm hDefU64)
  have hU64Ty : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (.const vNameUInt64W []) (.sort (.succ .zero)) :=
    kfb_const_hasType (ls := []) hWp.2.2.1 rfl (fun _ h => nomatch h) hWp.2.2.2.2.2.2.2.2.1
  have hEq1Ty : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (.const vNameEq [.succ .zero])
      (.forallE (.sort (.succ .zero))
        (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))) :=
    kfb_const_hasType (ls := [.succ .zero]) hEqC rfl
      (fun l hl => by simp at hl; subst hl; trivial) hEqOk.2.2.1
  have hEqRefl1Ty : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (.const vNameEqRefl [.succ .zero])
      (.forallE (.sort (.succ .zero))
        (.forallE (.bvar 0)
          (.app (.app (.app (.const vNameEq [.succ .zero]) (.bvar 1)) (.bvar 0)) (.bvar 0)))) :=
    kfb_const_hasType (ls := [.succ .zero]) hReflC rfl
      (fun l hl => by simp at hl; subst hl; trivial) hEqOk.2.2.2
  have hThmTyH : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (kfUnsatThmTypeV claimRet) (.sort .zero) := by
    have h1 := IsDefEqCastB.appDF hEq1Ty hU64Ty
    have h2 := IsDefEqCastB.appDF (by simpa [VExpr.inst, VExpr.liftN] using h1) hCallTy
    have h3 := IsDefEqCastB.appDF (by simpa [VExpr.inst, VExpr.liftN] using h2) hClaimTy
    simpa [HasTypeCastB, kfUnsatThmTypeV, VExpr.apps, VExpr.inst, VExpr.liftN] using h3
  have hValTyH : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (kfUnsatValTyV claimRet) (.sort .zero) := by
    have h1 := IsDefEqCastB.appDF hEq1Ty hU64Ty
    have h2 := IsDefEqCastB.appDF (by simpa [VExpr.inst, VExpr.liftN] using h1) hClaimTy
    have h3 := IsDefEqCastB.appDF (by simpa [VExpr.inst, VExpr.liftN] using h2) hClaimTy
    simpa [HasTypeCastB, kfUnsatValTyV, VExpr.apps, VExpr.inst, VExpr.liftN] using h3
  have hValH : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (kfUnsatThmValV claimRet) (kfUnsatValTyV claimRet) := by
    have h1 := IsDefEqCastB.appDF hEqRefl1Ty hU64Ty
    have h2 := IsDefEqCastB.appDF (by simpa [VExpr.inst, VExpr.liftN] using h1) hClaimTy
    have hLiftClaim : ∀ n c, (trNatLit n).liftN 0 c = trNatLit n := by
      intro n; induction n with
      | zero => intro _; rfl
      | succ m ih => intro c; simp [trNatLit, vNatSucc, VExpr.liftN, ih]
    simpa [HasTypeCastB, kfUnsatThmValV, kfUnsatValTyV, VExpr.apps, VExpr.inst, VExpr.liftN,
      hLiftClaim] using h2
  have hTrEq1 : TrExprS env lkenv [] .empty (.const (lkStrName1 "Eq") [.succ .zero])
      (.const vNameEq [.succ .zero]) := .const rfl
  have hTrEqRefl1 : TrExprS env lkenv [] .empty (.const (lkStrName2 "Eq" "refl") [.succ .zero])
      (.const vNameEqRefl [.succ .zero]) := .const rfl
  have hCallWf : kfUnsatCallVExpr.WF 0 0 :=
    kfb_app_wf0 (kfb_app_wf0 (kfb_app_wf0 (kfb_app_wf0 (kfb_app_wf0
      (kfb_const_wf0 (ls := []) (fun _ h => nomatch h)) hStrWfHc.1)
      (kfb_app_wf0 (kfb_const_wf0 (ls := []) (fun _ h => nomatch h))
        (kfb_trNatLit_wf kissatUnsatProgNat)))
      (kfb_app_wf0 (kfb_const_wf0 (ls := []) (fun _ h => nomatch h))
        (kfb_trNatLit_wf kissatFuelNat)))
      (kfb_trNatLit_wf kissatWorkCap8K)) (kfb_const_wf0 (ls := []) (fun _ h => nomatch h))
  have hZne : env.constants vNameNatZero ≠ none := fun h => by rw [hNat.2.1] at h; cases h
  have hSne : env.constants vNameNatSucc ≠ none := fun h => by rw [hNat.2.2.1] at h; cases h
  have hCallHc : kfUnsatCallVExpr.hasConst (fun n => (env.constants n).isNone) = false := by
    simp only [kfUnsatCallVExpr, VExpr.apps, List.foldl, vBAExpr, VExpr.hasConst,
      hF.2.2.2.2.2.2.2.2.2.2.2.1, hStrWfHc.2, hBa.2.2.1, hWp.2.2.2.2.2.1,
      kfb_trNatLit_hasConst hZne hSne, Option.isNone_some, Bool.false_or]
  have hEqC' : env.constants vNameEq = some ⟨1, .forallE (.sort (.param 0))
      (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))⟩ := hEqC
  have hReflC' : env.constants vNameEqRefl = some ⟨1, .forallE (.sort (.param 0))
      (.forallE (.bvar 0)
        (.app (.app (.app (.const vNameEq [.param 0]) (.bvar 1)) (.bvar 0)) (.bvar 0)))⟩ := hReflC
  refine ⟨kfb_tr_unsatCall,
    .app (.app (.app hTrEq1 (.const rfl)) kfb_tr_unsatCall) .lit,
    .app (.app hTrEqRefl1 (.const rfl)) .lit,
    .app (.app (.app hTrEq1 (.const rfl)) .lit) .lit,
    hCallTy, hThmTyH, hValH, hValTyH, hDefU64,
    kfb_app_wf0 (kfb_app_wf0 (kfb_app_wf0
      (kfb_const_wf0 (ls := [.succ .zero]) (fun l hl => by simp at hl; subst hl; trivial))
      (kfb_const_wf0 (ls := []) (fun _ h => nomatch h))) hCallWf) (kfb_trNatLit_wf claimRet),
    kfb_app_wf0 (kfb_app_wf0
      (kfb_const_wf0 (ls := [.succ .zero]) (fun l hl => by simp at hl; subst hl; trivial))
      (kfb_const_wf0 (ls := []) (fun _ h => nomatch h))) (kfb_trNatLit_wf claimRet),
    by simp only [kfUnsatThmTypeV, VExpr.apps, List.foldl, VExpr.hasConst, hEqC', hWp.2.2.1,
      hCallHc, kfb_trNatLit_hasConst hZne hSne, Option.isNone_some, Bool.false_or],
    by simp only [kfUnsatThmValV, VExpr.apps, List.foldl, VExpr.hasConst, hReflC', hWp.2.2.1,
      kfb_trNatLit_hasConst hZne hSne, Option.isNone_some, Bool.false_or]⟩

/-- **Negative Control (`kfThm_claimRet_ne_20_not_defEq`):**
if `claimRet ≠ 20`, NO `IsDefEqCastB` can relate `trNatLit claimRet` and `kfUnsatCallVExpr` at
`Nat` or `UInt64` in ANY 12-pin `mv_kissat_cic` environment! -/
theorem kfThm_claimRet_ne_20_not_defEq {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hPass : lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20))
    (hRecs : V2KissatPinnedEnvRecsOk bud env) (hEqOk : KfEqEnvOk bud lkenv)
    {claimRet : Nat} (hne : claimRet ≠ 20) {Aty : VExpr}
    (hAty : Aty = .const vNameUInt64W [] ∨ Aty = .const vNameNat []) :
    ¬ IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
        (trNatLit claimRet) kfUnsatCallVExpr Aty := by
  intro hDef
  have hT := kfThm_tr_and_types hTr hPass hRecs hEqOk claimRet
  have hU64EqNat : IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (.const vNameUInt64W []) (.const vNameNat []) (.sort (.succ .zero)) :=
    .extra (ls := []) hRecs.2.2.2.1.2.2.2.1 rfl (fun _ h => nomatch h)
      hRecs.2.2.2.1.2.2.2.2.2.2.2.2.2.1
  have hDefNat : IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (trNatLit claimRet) (trNatLit 20) (.const vNameNat []) := by
    have hDefU64 : IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
        (trNatLit claimRet) (trNatLit 20) (.const vNameUInt64W []) := by
      rcases hAty with rfl | rfl
      · exact .trans hDef hT.2.2.2.2.2.2.2.2.1
      · exact .trans (.defeq (u := .succ .zero) (by decide) (.symm hU64EqNat) hDef)
          hT.2.2.2.2.2.2.2.2.1
    exact .defeq (u := .succ .zero) (by decide) hU64EqNat hDefU64
  obtain ⟨hcl, huses, _, M, hM, _, _, hDefSem, h1c⟩ :=
    wfStd3CastB_model_exists_cast boundedHierarchy8 hTr.wf_cast
  have hSem := hDefNat.sound hcl huses hM hDefSem h1c
    (fun _ hm => False.elim (List.not_mem_nil hm)) .nil
  have hSEq : boundedHierarchy8.sEq (M.val vNameNat [])
      (evalExpr boundedHierarchy8 M (fun _ => 0) [] (trNatLit claimRet))
      (evalExpr boundedHierarchy8 M (fun _ => 0) [] (trNatLit 20)) := by
    simpa [evalExpr] using hSem.2.2.1
  exact hne (trNatLit_inj_of_envModel hM hRecs.2.1 hSEq)

/-- **Full-CIC `.thmDecl` Environment Extension (`kfThm_addConst_fullCic`):**
given `lkenv.addConst (.thmInfo (kfUnsatThm thmNm claimRet)) = some lkenv'` AND the live-Kissat
`IsDefEqCastB ... (kfUnsatValTyV claimRet) (kfUnsatThmTypeV claimRet) (.sort .zero)` certificate,
builds the extended `(budSub', bud', env')` with:
`WFStd3CastB ∧ TrEnvCastB ∧ EnvFreshAligned ∧ env.LE env' ∧ LkEnvContainsDecl ∧ VEnvContainsDecl
∧ kissatUnsatExpr.Unsat`! -/
theorem kfThm_addConst_fullCic {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv lkenv' : LkEnv}
    {thmNm : LkName} {claimRet : Nat}
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hAl : EnvFreshAligned lkenv env)
    (hPass : lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20))
    (hRecs : V2KissatPinnedEnvRecsOk bud env) (hEqOk : KfEqEnvOk bud lkenv)
    (hHooks : RespectsStdHooks
      (.thm (lkNameToVName thmNm) 0 (kfUnsatThmTypeV claimRet) (kfUnsatThmValV claimRet)))
    (hAdd : lkenv.addConst (.thmInfo (kfUnsatThm thmNm claimRet)) = some lkenv')
    (hDefEq : IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (kfUnsatValTyV claimRet) (kfUnsatThmTypeV claimRet) (.sort .zero)) :
    let vNm := lkNameToVName thmNm
    let budSub' := budAddConst budSub vNm (fun us => us = [])
    let bud' := budAddConst bud vNm (fun us => us = [])
    let env' := env.addConstRaw vNm ⟨0, kfUnsatThmTypeV claimRet⟩
    WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc ∧
    TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc lkenv' ∧
    EnvFreshAligned lkenv' env' ∧
    env.LE env' ∧
    LkEnvContainsDecl lkenv' (kfUnsatThmDecl thmNm claimRet) ∧
    VEnvContainsDecl env' (kfUnsatThmDecl thmNm claimRet) ∧
    kissatUnsatExpr.Unsat := by
  have hT := kfThm_tr_and_types hTr hPass hRecs hEqOk claimRet
  have hFreshLk : lkenv.find? thmNm = none := (lkEnv_addConst_props hAdd).1
  have hFreshV : env.constants (lkNameToVName thmNm) = none := hAl thmNm hFreshLk
  have hValHasTy : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (kfUnsatThmValV claimRet) (kfUnsatThmTypeV claimRet) :=
    .defeq (u := .zero) (by decide) hDefEq hT.2.2.2.2.2.2.1
  have hSubOk := hTr.wf_cast.sub_le
  have hStep : AddDeclCastB (fun k => k ≤ 8) budSub bud env oc
      (.thm (lkNameToVName thmNm) 0 (kfUnsatThmTypeV claimRet) (kfUnsatThmValV claimRet))
      (budAddConst budSub (lkNameToVName thmNm) (fun us => us = []))
      (budAddConst bud (lkNameToVName thmNm) (fun us => us = []))
      (env.addConstRaw (lkNameToVName thmNm) ⟨0, kfUnsatThmTypeV claimRet⟩) :=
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
      DeclOneCtorField (.thm (lkNameToVName thmNm) 0 (kfUnsatThmTypeV claimRet)
        (kfUnsatThmValV claimRet)) I np ni nf nrecs curIdx) = oc := by
    funext _ _ _ _ _ _; simp [DeclOneCtorField]
  have hwf' : WFStd3CastB (fun k => k ≤ 8)
      (budAddConst budSub (lkNameToVName thmNm) (fun us => us = []))
      (budAddConst bud (lkNameToVName thmNm) (fun us => us = []))
      (env.addConstRaw (lkNameToVName thmNm) ⟨0, kfUnsatThmTypeV claimRet⟩) oc :=
    hOcEq ▸ WFStd3CastB.decl hTr.wf_cast hStep
  have hLe := hStep.le
  have hTr' : TrEnvCastB (fun k => k ≤ 8)
      (budAddConst budSub (lkNameToVName thmNm) (fun us => us = []))
      (budAddConst bud (lkNameToVName thmNm) (fun us => us = []))
      (env.addConstRaw (lkNameToVName thmNm) ⟨0, kfUnsatThmTypeV claimRet⟩) oc lkenv' :=
    trEnvCastB_addConst_cic hTr hwf' hLe hAdd List.nodup_nil hT.2.1
      (by simp [Spec.VEnv.addConstRaw, LkConstInfo.name, LkConstInfo.toConstantVal, kfUnsatThm])
      (fun _ hc => by cases hc)
  have hAl' : EnvFreshAligned lkenv'
      (env.addConstRaw (lkNameToVName thmNm) ⟨0, kfUnsatThmTypeV claimRet⟩) := by
    intro nm hnm
    have ⟨hne, hprev⟩ := (lkEnv_addConst_props hAdd).2.2.2.2.2 nm hnm
    have hneT : nm ≠ thmNm := by
      simpa [LkConstInfo.name, LkConstInfo.toConstantVal, kfUnsatThm] using hne
    have hneV : lkNameToVName nm ≠ lkNameToVName thmNm :=
      fun heq => hneT (lkNameToVName_inj heq)
    simp [Spec.VEnv.addConstRaw, hneV, hAl nm hprev]
  have hContLk := lkEnvContainsDecl_thm_of_addConst hAdd
  have hUnsat : kissatUnsatExpr.Unsat :=
    LeanQbe.T.Examples.Native.BvSolveInKernelBridge.unsat_of_evalNativeBinRc_eq_20_parse
      kissatUnsatBA kissatFuelBA 8192 kissatUnsatExpr bvSolve_kissatUnsat_8K_qbe3WpSingleton
      bvSolve_kissatUnsat_evalNativeBinRc_20 kissatUnsatProgBytes_parse
  exact ⟨hwf', hTr', hAl', hLe, hContLk, lkEnvContainsDecl_to_vEnv hTr' hContLk, hUnsat⟩

/-! ## 3. Concrete `0`-Hyp Reachability on `(envKissatStrLit, lkenvKissatStrLit)` -/

private theorem kfb_lkenvKissatStrLit_find_tail (nm : LkName)
    (h1 : lkStrName1 "bvSolveRc" ≠ nm) (h2 : lkStrName1 "evalNativeBinRc" ≠ nm)
    (h3 : lkStrName2 "NativeBinWp" "rec" ≠ nm) (h4 : lkStrName2 "NativeBinWp" "mk_bv_unsat" ≠ nm)
    (h5 : lkStrName1 "NativeBinWp" ≠ nm) (h6 : lkStrName2 "String" "ofList" ≠ nm)
    (h7 : lkStrName2 "List" "cons" ≠ nm) (h8 : lkStrName2 "List" "nil" ≠ nm)
    (h9 : lkStrName1 "List" ≠ nm) (h10 : lkStrName2 "Char" "ofNat" ≠ nm)
    (h11 : lkStrName1 "Char" ≠ nm) :
    lkenvKissatStrLit.find? nm =
      ((UnivKissatGEnvTrEnv.lkenvKissat6.constants.map we_renameCtor1XtoA).find?
        (fun p => p.1 == nm)).map Prod.snd := by
  dsimp only [lkenvKissatStrLit, LkEnv.find?]
  simp only [List.cons_append, List.nil_append]
  rw [kfb_find_cons_ne h1, kfb_find_cons_ne h2, kfb_find_cons_ne h3, kfb_find_cons_ne h4,
    kfb_find_cons_ne h5, kfb_find_cons_ne h6, kfb_find_cons_ne h7, kfb_find_cons_ne h8,
    kfb_find_cons_ne h9, kfb_find_cons_ne h10, kfb_find_cons_ne h11]

private theorem kfb_we_rename_fst (p : LkName × LkConstInfo) :
    (we_renameCtor1XtoA p).1 = p.1 := by
  rcases p with ⟨n, ci⟩; cases ci with
  | ctorInfo cv =>
    rcases cv with ⟨⟨cn, cl, ty⟩, ci, cx, np, nf, iu⟩
    unfold we_renameCtor1XtoA
    cases nf with
    | zero => rfl
    | succ k => cases k with
      | zero => cases ty <;> rfl
      | succ _ => rfl
  | defnInfo _ => rfl
  | _ => rfl

private theorem kfb_find_map_rename (nm : LkName) :
    ∀ xs : List (LkName × LkConstInfo),
      (xs.map we_renameCtor1XtoA).find? (fun p => p.1 == nm) =
        (xs.find? (fun p => p.1 == nm)).map we_renameCtor1XtoA
  | [] => rfl
  | p :: tl => by
    simp only [List.map_cons, List.find?_cons, kfb_we_rename_fst]
    cases (p.1 == nm)
    · exact kfb_find_map_rename nm tl
    · rfl

private theorem kfb_vname_str1_ne_str1 {a b : String} (h : a ≠ b) :
    VName.mkStr1 a ≠ VName.mkStr1 b := fun heq => by
  simp only [VName.mkStr1] at heq; injection heq with _ hbs
  exact h (String.toUTF8_toList_inj hbs)

private theorem kfb_vname_str1_ne_str2 (a b c : String) :
    VName.mkStr1 a ≠ VName.mkStr2 b c := fun heq => by
  simp only [VName.mkStr1, VName.mkStr2] at heq; cases heq

private theorem kfb_vname_str2_ne_str1 (a b c : String) :
    VName.mkStr2 a b ≠ VName.mkStr1 c := fun heq => by
  simp only [VName.mkStr1, VName.mkStr2] at heq; cases heq

private theorem kfb_vname_str2_ne_str2_fst {a1 b1 a2 b2 : String} (h : a1 ≠ a2) :
    VName.mkStr2 a1 b1 ≠ VName.mkStr2 a2 b2 := fun heq => by
  simp only [VName.mkStr2] at heq; injection heq with h1 _
  injection h1 with _ hbs; exact h (String.toUTF8_toList_inj hbs)

private theorem kfb_contains_nil_false (c : VName) : ([].contains c) = false := rfl

private theorem kfb_contains_cons_ne {x c : VName} {xs : List VName} (hne : x ≠ c) :
    ((x :: xs).contains c) = xs.contains c := by
  simp only [List.contains_cons, beq_eq_false_iff_ne.mpr (Ne.symm hne), Bool.false_or]

private theorem kfb_budKissatStrLit_of_k6 {c : VName} {us : List Nat}
    (h1 : c ≠ vNameBvSolveRc) (h2 : c ≠ vNameEvalNativeBinRc)
    (h3 : vNameNativeBinWp ≠ c) (h4 : vNameNativeBinWpCtor ≠ c)
    (h5 : vNameNativeBinWp.mkRec ≠ c) (h6 : c ≠ vNameStringOfList)
    (h7 : c ≠ vNameListCons) (h8 : c ≠ vNameListNil) (h9 : c ≠ vNameList)
    (h10 : c ≠ vNameCharOfNat) (h11 : c ≠ vNameChar)
    (hk6 : UnivMetaIndPreserveWitness.budKissat6.okConst c us) :
    budKissatStrLit.okConst c us := by
  simp only [budKissatStrLit, budStr9Param, budStr8Param, budStr7Param, budStr6, budStr5, budStr4,
    budStr3, budStr2, budStr1, budAddDefn, addInductBudget, vWpDeclStrLit,
    VInductDecl.indNames, List.map, List.flatMap, List.flatten, List.append]
  rw [ite_eq_right h1, ite_eq_right h2, kfb_contains_cons_ne h3, kfb_contains_nil_false,
    kfb_contains_cons_ne h4, kfb_contains_nil_false, Bool.false_or, ite_eq_right (by decide),
    kfb_contains_cons_ne h5, kfb_contains_nil_false, ite_eq_right (by decide),
    ite_eq_right h6, ite_eq_right h7, ite_eq_right h8, ite_eq_right h9,
    ite_eq_right h10, ite_eq_right h11]
  exact hk6

private theorem kfb_k6_find_eq :
    ((UnivKissatGEnvTrEnv.lkenvKissat6.constants.map we_renameCtor1XtoA).find?
      (fun p => p.1 == lkStrName1 "Eq")).map Prod.snd = some (.inductInfo lkEqIndValW) := by
  rw [kfb_find_map_rename]
  dsimp only [UnivKissatGEnvTrEnv.lkenvKissat6]
  rw [kfb_find_cons_ne (kfb_str2_ne_str1 _ _ _), kfb_find_cons_ne (kfb_str2_ne_str1 _ _ _),
    kfb_find_cons_eq]; rfl

private theorem kfb_k6_find_eqRefl :
    ((UnivKissatGEnvTrEnv.lkenvKissat6.constants.map we_renameCtor1XtoA).find?
      (fun p => p.1 == lkStrName2 "Eq" "refl")).map Prod.snd = some (.ctorInfo lkEqReflValW) := by
  rw [kfb_find_map_rename]
  dsimp only [UnivKissatGEnvTrEnv.lkenvKissat6]
  rw [kfb_find_cons_ne (kfb_str2_ne_str2_snd (by decide)), kfb_find_cons_eq]; rfl

private theorem kfb_k6_find_false :
    ((UnivKissatGEnvTrEnv.lkenvKissat6.constants.map we_renameCtor1XtoA).find?
      (fun p => p.1 == lkStrName1 "False")).map Prod.snd =
    some (.inductInfo UnivKissatGEnvTrEnv.lkFalseIndValK) := by
  rw [kfb_find_map_rename]
  dsimp only [UnivKissatGEnvTrEnv.lkenvKissat6, UnivKissatGEnvTrEnv.lkenvKissat5,
    UnivKissatGEnvTrEnv.lkenvKissat4, UnivKissatGEnvTrEnv.lkenvKissat3,
    UnivKissatGEnvTrEnv.lkenvKissat2, UnivKissatGEnvTrEnv.lkenvKissat1]
  rw [kfb_find_cons_ne (kfb_str2_ne_str1 _ _ _), kfb_find_cons_ne (kfb_str2_ne_str1 _ _ _),
    kfb_find_cons_ne (kfb_str1_ne_str1 (by decide)), kfb_find_cons_ne (kfb_str2_ne_str1 _ _ _),
    kfb_find_cons_ne (kfb_str2_ne_str1 _ _ _), kfb_find_cons_ne (kfb_str1_ne_str1 (by decide)),
    kfb_find_cons_ne (kfb_str1_ne_str1 (by decide)), kfb_find_cons_ne (kfb_str2_ne_str1 _ _ _),
    kfb_find_cons_ne (kfb_str2_ne_str1 _ _ _), kfb_find_cons_ne (kfb_str1_ne_str1 (by decide)),
    kfb_find_cons_ne (kfb_str2_ne_str1 _ _ _), kfb_find_cons_ne (kfb_str2_ne_str1 _ _ _),
    kfb_find_cons_ne (kfb_str2_ne_str1 _ _ _), kfb_find_cons_ne (kfb_str1_ne_str1 (by decide)),
    kfb_find_cons_ne (kfb_str2_ne_str1 _ _ _), kfb_find_cons_eq]; rfl

private theorem kfb_k6_find_kissatUnsatOk_none :
    ((UnivKissatGEnvTrEnv.lkenvKissat6.constants.map we_renameCtor1XtoA).find?
      (fun p => p.1 == lkStrName1 "kissat_unsat_ok")).map Prod.snd = none := by
  rw [kfb_find_map_rename]
  dsimp only [UnivKissatGEnvTrEnv.lkenvKissat6, UnivKissatGEnvTrEnv.lkenvKissat5,
    UnivKissatGEnvTrEnv.lkenvKissat4, UnivKissatGEnvTrEnv.lkenvKissat3,
    UnivKissatGEnvTrEnv.lkenvKissat2, UnivKissatGEnvTrEnv.lkenvKissat1]
  rw [kfb_find_cons_ne (kfb_str2_ne_str1 _ _ _), kfb_find_cons_ne (kfb_str2_ne_str1 _ _ _),
    kfb_find_cons_ne (kfb_str1_ne_str1 (by decide)), kfb_find_cons_ne (kfb_str2_ne_str1 _ _ _),
    kfb_find_cons_ne (kfb_str2_ne_str1 _ _ _), kfb_find_cons_ne (kfb_str1_ne_str1 (by decide)),
    kfb_find_cons_ne (kfb_str1_ne_str1 (by decide)), kfb_find_cons_ne (kfb_str2_ne_str1 _ _ _),
    kfb_find_cons_ne (kfb_str2_ne_str1 _ _ _), kfb_find_cons_ne (kfb_str1_ne_str1 (by decide)),
    kfb_find_cons_ne (kfb_str2_ne_str1 _ _ _), kfb_find_cons_ne (kfb_str2_ne_str1 _ _ _),
    kfb_find_cons_ne (kfb_str2_ne_str1 _ _ _), kfb_find_cons_ne (kfb_str1_ne_str1 (by decide)),
    kfb_find_cons_ne (kfb_str2_ne_str1 _ _ _), kfb_find_cons_ne (kfb_str1_ne_str1 (by decide))]; rfl

theorem kfEqEnvOk_kissatStrLit {bud8 : VBudget}
    (hLe : budKissatStrLit.LE bud8) :
    KfEqEnvOk bud8 lkenvKissatStrLit := by
  have hFindEq : lkenvKissatStrLit.find? (lkStrName1 "Eq") = some (.inductInfo lkEqIndValW) := by
    rw [kfb_lkenvKissatStrLit_find_tail _
      (kfb_str1_ne_str1 (by decide)) (kfb_str1_ne_str1 (by decide))
      (kfb_str2_ne_str1 _ _ _) (kfb_str2_ne_str1 _ _ _)
      (kfb_str1_ne_str1 (by decide)) (kfb_str2_ne_str1 _ _ _)
      (kfb_str2_ne_str1 _ _ _) (kfb_str2_ne_str1 _ _ _)
      (kfb_str1_ne_str1 (by decide)) (kfb_str2_ne_str1 _ _ _)
      (kfb_str1_ne_str1 (by decide))]
    exact kfb_k6_find_eq
  have hFindRefl : lkenvKissatStrLit.find? (lkStrName2 "Eq" "refl") =
      some (.ctorInfo lkEqReflValW) := by
    rw [kfb_lkenvKissatStrLit_find_tail _
      (kfb_str1_ne_str2 _ _ _) (kfb_str1_ne_str2 _ _ _)
      (kfb_str2_ne_str2_fst (by decide)) (kfb_str2_ne_str2_fst (by decide))
      (kfb_str1_ne_str2 _ _ _) (kfb_str2_ne_str2_fst (by decide))
      (kfb_str2_ne_str2_fst (by decide)) (kfb_str2_ne_str2_fst (by decide))
      (kfb_str1_ne_str2 _ _ _) (kfb_str2_ne_str2_fst (by decide))
      (kfb_str1_ne_str2 _ _ _)]
    exact kfb_k6_find_eqRefl
  refine ⟨hFindEq, hFindRefl, hLe.1 _ _ ?_, hLe.1 _ _ ?_⟩
  · refine kfb_budKissatStrLit_of_k6
      (kfb_vname_str1_ne_str1 (by decide)) (kfb_vname_str1_ne_str1 (by decide))
      (kfb_vname_str1_ne_str1 (by decide)) (kfb_vname_str2_ne_str1 _ _ _)
      (kfb_vname_str2_ne_str1 _ _ _) (kfb_vname_str1_ne_str2 _ _ _)
      (kfb_vname_str1_ne_str2 _ _ _) (kfb_vname_str1_ne_str2 _ _ _)
      (kfb_vname_str1_ne_str1 (by decide)) (kfb_vname_str1_ne_str2 _ _ _)
      (kfb_vname_str1_ne_str1 (by decide)) ?_
    simp only [UnivMetaIndPreserveWitness.budKissat6, addInductBudget, Cert.vEqDecl,
      VInductDecl.indNames, List.map, List.flatMap, List.flatten, List.append,
      List.contains_cons, beq_self_eq_true, Bool.true_or, ↓reduceIte]
    intro x hx; simp at hx; omega
  · refine kfb_budKissatStrLit_of_k6
      (kfb_vname_str2_ne_str1 _ _ _) (kfb_vname_str2_ne_str1 _ _ _)
      (kfb_vname_str1_ne_str2 _ _ _) (kfb_vname_str2_ne_str2_fst (by decide))
      (kfb_vname_str2_ne_str2_fst (by decide)) (kfb_vname_str2_ne_str2_fst (by decide))
      (kfb_vname_str2_ne_str2_fst (by decide)) (kfb_vname_str2_ne_str2_fst (by decide))
      (kfb_vname_str2_ne_str1 _ _ _) (kfb_vname_str2_ne_str2_fst (by decide))
      (kfb_vname_str2_ne_str1 _ _ _) ?_
    simp only [UnivMetaIndPreserveWitness.budKissat6, addInductBudget, Cert.vEqDecl,
      VInductDecl.indNames, List.map, List.flatMap, List.flatten, List.append,
      List.contains_cons, beq_self_eq_true, Bool.true_or, Bool.or_true, ↓reduceIte]
    intro x hx; simp at hx; omega

theorem kfKissatUnsatOk_fresh :
    lkenvKissatStrLit.find? (lkStrName1 "kissat_unsat_ok") = none := by
  rw [kfb_lkenvKissatStrLit_find_tail _
    (kfb_str1_ne_str1 (by decide)) (kfb_str1_ne_str1 (by decide))
    (kfb_str2_ne_str1 _ _ _) (kfb_str2_ne_str1 _ _ _)
    (kfb_str1_ne_str1 (by decide)) (kfb_str2_ne_str1 _ _ _)
    (kfb_str2_ne_str1 _ _ _) (kfb_str2_ne_str1 _ _ _)
    (kfb_str1_ne_str1 (by decide)) (kfb_str2_ne_str1 _ _ _)
    (kfb_str1_ne_str1 (by decide))]
  exact kfb_k6_find_kissatUnsatOk_none

theorem kfKissatUnsatOk_respectsStdHooks (claimRet : Nat) :
    RespectsStdHooks (.thm (lkNameToVName (lkStrName1 "kissat_unsat_ok")) 0
      (kfUnsatThmTypeV claimRet) (kfUnsatThmValV claimRet)) := by
  have h1 : lkNameToVName (lkStrName1 "kissat_unsat_ok") = vNameKissatUnsatOk := rfl
  rw [h1]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp only [declDeclaredNames, List.mem_singleton] at h
    exact absurd h (kfb_vname_str1_ne_str1 (by decide))
  · simp only [declDeclaredNames, List.mem_singleton] at h
    exact absurd h (kfb_vname_str1_ne_str1 (by decide))
  · simp only [declDeclaredNames, List.mem_singleton] at h
    exact absurd h (kfb_vname_str1_ne_str1 (by decide))
  · simp only [declDeclaredNames, List.mem_singleton] at h
    exact absurd h (kfb_vname_str1_ne_str1 (by decide))
  · simp only [declDeclaredNames, List.mem_singleton] at h
    exact absurd h (kfb_vname_str2_ne_str1 _ _ _)
  · simp only [declDeclaredNames, List.mem_singleton] at h
    exact absurd h (kfb_vname_str1_ne_str1 (by decide))

theorem kfKissatUnsatOk_mdata_zero (claimRet : Nat) :
    TypeChecker.EngineWpFullCic.lkMDataDepth (kfUnsatThmType claimRet) = 0 ∧
    TypeChecker.EngineWpFullCic.lkMDataDepth (kfUnsatThmVal claimRet) = 0 :=
  ⟨by simp [kfUnsatThmType, kfUnsatCallExpr, lkMkAppSpine, lkV2BaMkApp,
        TypeChecker.EngineWpFullCic.lkMDataDepth],
   by simp [kfUnsatThmVal, TypeChecker.EngineWpFullCic.lkMDataDepth]⟩

theorem kfKissatUnsatOk_envFreshAligned :
    EnvFreshAligned lkenvKissatStrLit envKissatStrLit := by
  intro nm hNone
  by_cases h1 : lkStrName1 "bvSolveRc" = nm
  · subst h1; dsimp only [lkenvKissatStrLit, LkEnv.find?] at hNone
    simp only [List.cons_append, List.nil_append] at hNone
    rw [kfb_find_cons_eq] at hNone; cases hNone
  by_cases h2 : lkStrName1 "evalNativeBinRc" = nm
  · subst h2; dsimp only [lkenvKissatStrLit, LkEnv.find?] at hNone
    simp only [List.cons_append, List.nil_append] at hNone
    rw [kfb_find_cons_ne h1, kfb_find_cons_eq] at hNone; cases hNone
  by_cases h3 : lkStrName2 "NativeBinWp" "rec" = nm
  · subst h3; dsimp only [lkenvKissatStrLit, LkEnv.find?] at hNone
    simp only [List.cons_append, List.nil_append] at hNone
    rw [kfb_find_cons_ne h1, kfb_find_cons_ne h2, kfb_find_cons_eq] at hNone; cases hNone
  by_cases h4 : lkStrName2 "NativeBinWp" "mk_bv_unsat" = nm
  · subst h4; dsimp only [lkenvKissatStrLit, LkEnv.find?] at hNone
    simp only [List.cons_append, List.nil_append] at hNone
    rw [kfb_find_cons_ne h1, kfb_find_cons_ne h2, kfb_find_cons_ne h3,
      kfb_find_cons_eq] at hNone; cases hNone
  by_cases h5 : lkStrName1 "NativeBinWp" = nm
  · subst h5; dsimp only [lkenvKissatStrLit, LkEnv.find?] at hNone
    simp only [List.cons_append, List.nil_append] at hNone
    rw [kfb_find_cons_ne h1, kfb_find_cons_ne h2, kfb_find_cons_ne h3,
      kfb_find_cons_ne h4, kfb_find_cons_eq] at hNone; cases hNone
  by_cases h6 : lkStrName2 "String" "ofList" = nm
  · subst h6; dsimp only [lkenvKissatStrLit, LkEnv.find?] at hNone
    simp only [List.cons_append, List.nil_append] at hNone
    rw [kfb_find_cons_ne h1, kfb_find_cons_ne h2, kfb_find_cons_ne h3,
      kfb_find_cons_ne h4, kfb_find_cons_ne h5, kfb_find_cons_eq] at hNone; cases hNone
  by_cases h7 : lkStrName2 "List" "cons" = nm
  · subst h7; dsimp only [lkenvKissatStrLit, LkEnv.find?] at hNone
    simp only [List.cons_append, List.nil_append] at hNone
    rw [kfb_find_cons_ne h1, kfb_find_cons_ne h2, kfb_find_cons_ne h3,
      kfb_find_cons_ne h4, kfb_find_cons_ne h5, kfb_find_cons_ne h6,
      kfb_find_cons_eq] at hNone; cases hNone
  by_cases h8 : lkStrName2 "List" "nil" = nm
  · subst h8; dsimp only [lkenvKissatStrLit, LkEnv.find?] at hNone
    simp only [List.cons_append, List.nil_append] at hNone
    rw [kfb_find_cons_ne h1, kfb_find_cons_ne h2, kfb_find_cons_ne h3,
      kfb_find_cons_ne h4, kfb_find_cons_ne h5, kfb_find_cons_ne h6,
      kfb_find_cons_ne h7, kfb_find_cons_eq] at hNone; cases hNone
  by_cases h9 : lkStrName1 "List" = nm
  · subst h9; dsimp only [lkenvKissatStrLit, LkEnv.find?] at hNone
    simp only [List.cons_append, List.nil_append] at hNone
    rw [kfb_find_cons_ne h1, kfb_find_cons_ne h2, kfb_find_cons_ne h3,
      kfb_find_cons_ne h4, kfb_find_cons_ne h5, kfb_find_cons_ne h6,
      kfb_find_cons_ne h7, kfb_find_cons_ne h8, kfb_find_cons_eq] at hNone; cases hNone
  by_cases h10 : lkStrName2 "Char" "ofNat" = nm
  · subst h10; dsimp only [lkenvKissatStrLit, LkEnv.find?] at hNone
    simp only [List.cons_append, List.nil_append] at hNone
    rw [kfb_find_cons_ne h1, kfb_find_cons_ne h2, kfb_find_cons_ne h3,
      kfb_find_cons_ne h4, kfb_find_cons_ne h5, kfb_find_cons_ne h6,
      kfb_find_cons_ne h7, kfb_find_cons_ne h8, kfb_find_cons_ne h9,
      kfb_find_cons_eq] at hNone; cases hNone
  by_cases h11 : lkStrName1 "Char" = nm
  · subst h11; dsimp only [lkenvKissatStrLit, LkEnv.find?] at hNone
    simp only [List.cons_append, List.nil_append] at hNone
    rw [kfb_find_cons_ne h1, kfb_find_cons_ne h2, kfb_find_cons_ne h3,
      kfb_find_cons_ne h4, kfb_find_cons_ne h5, kfb_find_cons_ne h6,
      kfb_find_cons_ne h7, kfb_find_cons_ne h8, kfb_find_cons_ne h9,
      kfb_find_cons_ne h10, kfb_find_cons_eq] at hNone; cases hNone
  rw [kfb_lkenvKissatStrLit_find_tail nm h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11] at hNone
  have hRest : (UnivKissatGEnvTrEnv.lkenvKissat6.constants.map we_renameCtor1XtoA).find?
      (fun p => p.1 == nm) = none := Option.map_eq_none_iff.mp hNone
  have hK6 : UnivKissatGEnvTrEnv.lkenvKissat6.find? nm = none := by
    rw [kfb_find_map_rename] at hRest
    exact Option.map_eq_none_iff.mpr (Option.map_eq_none_iff.mp hRest)
  have hAddIndNe : ∀ {decl : VInductDecl} {e0 : Spec.VEnv} {c : VName},
      (∀ it ∈ decl.types, c ≠ it.name ∧ (∀ ct ∈ it.ctors, c ≠ ct.name) ∧ c ≠ it.name.mkRec) →
      (decl.addInduct e0).constants c = e0.constants c := by
    intro decl e0 c hne
    have hRecs : ∀ d acc ts, (∀ it ∈ ts, c ≠ it.name.mkRec) →
        (VInductDecl.addRecs.go decl d acc ts).constants c = acc.constants c := by
      intro d acc ts; induction ts generalizing d acc with
      | nil => intro _; rfl
      | cons it tl ih =>
        intro h
        rw [VInductDecl.addRecs.go, ih _ _ (fun x hx => h x (List.mem_cons_of_mem _ hx))]
        simp [Spec.VEnv.addConstRaw, (h it List.mem_cons_self)]
    have hCtors1 : ∀ (it : VInductType) (acc : Spec.VEnv) (cts : List VInductCtor),
        (∀ ct ∈ cts, c ≠ ct.name) →
        (cts.foldl (fun a ct => a.addConstRaw ct.name ⟨decl.uvars, decl.ctorTypeExpr it ct⟩)
          acc).constants c = acc.constants c := by
      intro it acc cts; induction cts generalizing acc with
      | nil => intro _; rfl
      | cons ct tl ih =>
        intro h
        rw [List.foldl_cons, ih _ (fun x hx => h x (List.mem_cons_of_mem _ hx))]
        simp [Spec.VEnv.addConstRaw, h ct List.mem_cons_self]
    have hCtors : ∀ (acc : Spec.VEnv) (ts : List VInductType),
        (∀ it ∈ ts, ∀ ct ∈ it.ctors, c ≠ ct.name) →
        (ts.foldl (fun a it => it.ctors.foldl (fun a2 ct =>
          a2.addConstRaw ct.name ⟨decl.uvars, decl.ctorTypeExpr it ct⟩) a) acc).constants c =
        acc.constants c := by
      intro acc ts; induction ts generalizing acc with
      | nil => intro _; rfl
      | cons it tl ih =>
        intro h
        rw [List.foldl_cons, ih _ (fun x hx => h x (List.mem_cons_of_mem _ hx)),
          hCtors1 it acc it.ctors (h it List.mem_cons_self)]
    have hInds : ∀ (acc : Spec.VEnv) (ts : List VInductType), (∀ it ∈ ts, c ≠ it.name) →
        (ts.foldl (fun a it => a.addConstRaw it.name ⟨decl.uvars, decl.indTypeExpr it⟩)
          acc).constants c = acc.constants c := by
      intro acc ts; induction ts generalizing acc with
      | nil => intro _; rfl
      | cons it tl ih =>
        intro h
        rw [List.foldl_cons, ih _ (fun x hx => h x (List.mem_cons_of_mem _ hx))]
        simp [Spec.VEnv.addConstRaw, h it List.mem_cons_self]
    change (VInductDecl.addRecs decl (VInductDecl.addCtors decl
      (VInductDecl.addIndTypes decl e0))).constants c = e0.constants c
    rw [VInductDecl.addRecs, hRecs 0 _ decl.types (fun it hi => (hne it hi).2.2),
      VInductDecl.addCtors, hCtors _ decl.types (fun it hi => (hne it hi).2.1),
      VInductDecl.addIndTypes, hInds _ decl.types (fun it hi => (hne it hi).1)]
  have hK6V : UnivMetaIndPreserveWitness.envKissat6.constants (lkNameToVName nm) = none := by
    have hK6Nil : ∀ (s : LkName) (ci : LkConstInfo) (rest : List (LkName × LkConstInfo)),
        ((s, ci) :: rest).find? (fun p => p.1 == nm) = none →
        s ≠ nm ∧ rest.find? (fun p => p.1 == nm) = none := by
      intro s ci rest h; simp only [List.find?_cons] at h
      by_cases hs : (s == nm) = true
      · rw [hs] at h; cases h
      · have hne : s ≠ nm := fun heq => hs (by rw [heq]; exact beq_self_eq_true _)
        rw [beq_eq_false_iff_ne.mpr hne] at h; exact ⟨hne, h⟩
    have hK6C : UnivKissatGEnvTrEnv.lkenvKissat6.constants.find? (fun p => p.1 == nm) = none :=
      Option.map_eq_none_iff.mp hK6
    dsimp only [UnivKissatGEnvTrEnv.lkenvKissat6, UnivKissatGEnvTrEnv.lkenvKissat5,
      UnivKissatGEnvTrEnv.lkenvKissat4, UnivKissatGEnvTrEnv.lkenvKissat3,
      UnivKissatGEnvTrEnv.lkenvKissat2, UnivKissatGEnvTrEnv.lkenvKissat1] at hK6C
    obtain ⟨he0, hK6C⟩ := hK6Nil _ _ _ hK6C
    obtain ⟨he1, hK6C⟩ := hK6Nil _ _ _ hK6C
    obtain ⟨he2, hK6C⟩ := hK6Nil _ _ _ hK6C
    obtain ⟨he3, hK6C⟩ := hK6Nil _ _ _ hK6C
    obtain ⟨he4, hK6C⟩ := hK6Nil _ _ _ hK6C
    obtain ⟨he5, hK6C⟩ := hK6Nil _ _ _ hK6C
    obtain ⟨he6, hK6C⟩ := hK6Nil _ _ _ hK6C
    obtain ⟨he7, hK6C⟩ := hK6Nil _ _ _ hK6C
    obtain ⟨he8, hK6C⟩ := hK6Nil _ _ _ hK6C
    obtain ⟨he9, hK6C⟩ := hK6Nil _ _ _ hK6C
    obtain ⟨he10, hK6C⟩ := hK6Nil _ _ _ hK6C
    obtain ⟨he11, hK6C⟩ := hK6Nil _ _ _ hK6C
    obtain ⟨he12, hK6C⟩ := hK6Nil _ _ _ hK6C
    obtain ⟨he13, hK6C⟩ := hK6Nil _ _ _ hK6C
    obtain ⟨he14, hK6C⟩ := hK6Nil _ _ _ hK6C
    obtain ⟨he15, _⟩ := hK6Nil _ _ _ hK6C
    have hv : ∀ s, s ≠ nm → lkNameToVName nm ≠ lkNameToVName s :=
      fun s h heq => h (lkNameToVName_inj heq.symm)
    have h0 : lkNameToVName nm ≠ vNameEq.mkRec := hv _ he0
    have h1' : lkNameToVName nm ≠ vNameEqRefl := hv _ he1
    have h2' : lkNameToVName nm ≠ vNameEq := hv _ he2
    have h3' : lkNameToVName nm ≠ vNameByteArray.mkRec := hv _ he3
    have h4' : lkNameToVName nm ≠ vNameByteArrayMk := hv _ he4
    have h5' : lkNameToVName nm ≠ vNameByteArray := hv _ he5
    have h6' : lkNameToVName nm ≠ vNameUInt64W := hv _ he6
    have h7' : lkNameToVName nm ≠ vNameString.mkRec := hv _ he7
    have h8' : lkNameToVName nm ≠ UnivKissatGEnvEnv.vNameStringMk := hv _ he8
    have h9' : lkNameToVName nm ≠ vNameString := hv _ he9
    have h10' : lkNameToVName nm ≠ vNameNat.mkRec := hv _ he10
    have h11' : lkNameToVName nm ≠ vNameNatSucc := hv _ he11
    have h12' : lkNameToVName nm ≠ vNameNatZero := hv _ he12
    have h13' : lkNameToVName nm ≠ vNameNat := hv _ he13
    have h14' : lkNameToVName nm ≠ stdFalseName.mkRec := hv _ he14
    have h15' : lkNameToVName nm ≠ stdFalseName := hv _ he15
    dsimp only [UnivMetaIndPreserveWitness.envKissat6, UnivMetaIndPreserveWitness.envKissat5,
      UnivMetaIndPreserveWitness.envKissat4, UnivMetaIndPreserveWitness.envKissat3,
      UnivMetaIndPreserveWitness.envKissat2, UnivMetaIndPreserveWitness.envKissat1]
    rw [hAddIndNe (by
          intro it hi; simp [Cert.vEqDecl] at hi; subst hi
          exact ⟨h2', (fun ct hct => by simp at hct; subst hct; exact h1'), h0⟩),
        hAddIndNe (by
          intro it hi; simp [UnivMetaIndPreserveBase.vByteArrayDeclKw] at hi; subst hi
          exact ⟨h5', (fun ct hct => by simp at hct; subst hct; exact h4'), h3'⟩)]
    simp only [Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, ite_eq_right h6']
    rw [hAddIndNe (by
          intro it hi; simp [UnivMetaIndPreserveBase.vStringDeclKw] at hi; subst hi
          exact ⟨h9', (fun ct hct => by simp at hct; subst hct; exact h8'), h7'⟩),
        hAddIndNe (by
          intro it hi; simp [Cert.vNatDecl] at hi; subst hi
          exact ⟨h13', (fun ct hct => by
            simp at hct; rcases hct with rfl | rfl; exact h12'; exact h11'), h10'⟩),
        hAddIndNe (by
          intro it hi; simp [Cert.vFalseDecl] at hi; subst hi
          exact ⟨h15', (fun _ hct => by simp at hct), h14'⟩)]
    rfl
  have hNe : ∀ s : LkName, s ≠ nm → lkNameToVName nm ≠ lkNameToVName s :=
    fun s hne heq => hne (lkNameToVName_inj heq.symm)
  have hn1 : lkNameToVName nm ≠ vNameBvSolveRc := hNe _ h1
  have hn2 : lkNameToVName nm ≠ vNameEvalNativeBinRc := hNe _ h2
  have hn3 : lkNameToVName nm ≠ vNameNativeBinWp.mkRec := hNe _ h3
  have hn4 : lkNameToVName nm ≠ vNameNativeBinWpCtor := hNe _ h4
  have hn5 : lkNameToVName nm ≠ vNameNativeBinWp := hNe _ h5
  have hn6 : lkNameToVName nm ≠ vNameStringOfList := hNe _ h6
  have hn7 : lkNameToVName nm ≠ vNameListCons := hNe _ h7
  have hn8 : lkNameToVName nm ≠ vNameListNil := hNe _ h8
  have hn9 : lkNameToVName nm ≠ vNameList := hNe _ h9
  have hn10 : lkNameToVName nm ≠ vNameCharOfNat := hNe _ h10
  have hn11 : lkNameToVName nm ≠ vNameChar := hNe _ h11
  dsimp only [envKissatStrLit, envStr9Param, envStr8Param, envStr7Param, envStr6, envStr5,
    envStr4, envStr3, envStr2, envStr1]
  simp only [Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, ite_eq_right hn1, ite_eq_right hn2]
  rw [hAddIndNe (by
        intro it hi; simp [vWpDeclStrLit] at hi; subst hi
        exact ⟨hn5, (fun ct hct => by simp at hct; subst hct; exact hn4), hn3⟩)]
  simp only [ite_eq_right hn6, ite_eq_right hn7,
    ite_eq_right hn8, ite_eq_right hn9, ite_eq_right hn10, ite_eq_right hn11]
  exact hK6V

/-- **Concrete `0`-Hyp Full-CIC `kissat_unsat_ok` Extension Witness
(`kfKissatUnsatOk_concrete_ext_witness`):**
unconditionally constructs the extended `envKissatStrLit + kissat_unsat_ok` environment and proves
`WFStd3CastB`, `TrEnvCastB`, `EnvFreshAligned`, `LkEnvContainsDecl`, `VEnvContainsDecl`,
logical consistency `¬ ∃ t, HasTypeCastB ... False`, `kissatUnsatExpr.Unsat`, AND forged
`claimRet = 99` obstruction! -/
theorem kfKissatUnsatOk_concrete_ext_witness :
    ∃ (budSub' bud' : VBudget) (env' : Spec.VEnv) (lkenv' : LkEnv),
      lkenvKissatStrLit.addConst (.thmInfo (kfUnsatThm (lkStrName1 "kissat_unsat_ok") 20)) =
        some lkenv' ∧
      WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' ocKissat10 ∧
      TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' ocKissat10 lkenv' ∧
      EnvFreshAligned lkenv' env' ∧
      envKissatStrLit.LE env' ∧
      LkEnvContainsDecl lkenv' kfKissatUnsatOkDecl ∧
      VEnvContainsDecl env' kfKissatUnsatOkDecl ∧
      (¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' env' ocKissat10 0 (fun _ => 0) [] t
        (.const stdFalseName [])) ∧
      kissatUnsatExpr.Unsat ∧
      (∀ Aty, Aty = .const vNameUInt64W [] ∨ Aty = .const vNameNat [] →
        ¬ IsDefEqCastB (fun k => k ≤ 8) bud' env' ocKissat10 0 (fun _ => 0) []
            (trNatLit 99) kfUnsatCallVExpr Aty) := by
  obtain ⟨budSub8, bud8, _, hLe8, hTr8⟩ := trEnvCastB_kissatStrLit
  have hPass8 := lkenvKissatStrLit_passes_pins
  have hRecs8 := v2KissatPinnedEnvRecsOk_kissatStrLit hLe8
  have hEqOk8 := kfEqEnvOk_kissatStrLit hLe8
  have hAl8 := kfKissatUnsatOk_envFreshAligned
  let lkenv' : LkEnv := LkEnv.mk ((lkStrName1 "kissat_unsat_ok",
    .thmInfo (kfUnsatThm (lkStrName1 "kissat_unsat_ok") 20)) :: lkenvKissatStrLit.constants)
    lkenvKissatStrLit.quotInit lkenvKissatStrLit.trustLevel
  have hAdd : lkenvKissatStrLit.addConst
      (.thmInfo (kfUnsatThm (lkStrName1 "kissat_unsat_ok") 20)) = some lkenv' := by
    unfold LkEnv.addConst LkEnv.contains
    simp [LkConstInfo.name, LkConstInfo.toConstantVal, kfUnsatThm, kfKissatUnsatOk_fresh, lkenv']
  have hT := kfThm_tr_and_types hTr8 hPass8 hRecs8 hEqOk8 20
  have hEq1Ty : HasTypeCastB (fun k => k ≤ 8) bud8 envKissatStrLit ocKissat10 0 (fun _ => 0) []
      (.const vNameEq [.succ .zero])
      (.forallE (.sort (.succ .zero))
        (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))) := by
    obtain ⟨vcEq, hEqC, _, huvEq, htrEq⟩ := hTr8.consts_tr _ _ hEqOk8.1
    cases vcEq; simp only [lkEqIndValW, LkConstInfo.toConstantVal, List.length_cons,
      List.length_nil] at huvEq; subst huvEq
    have hEqTyEq := kfb_tr_eq_ty htrEq; subst hEqTyEq
    exact kfb_const_hasType (ls := [.succ .zero]) hEqC rfl
      (fun l hl => by simp at hl; subst hl; trivial) hEqOk8.2.2.1
  have hU64Ty : HasTypeCastB (fun k => k ≤ 8) bud8 envKissatStrLit ocKissat10 0 (fun _ => 0) []
      (.const vNameUInt64W []) (.sort (.succ .zero)) :=
    kfb_const_hasType (ls := []) hRecs8.2.2.2.1.2.2.1 rfl (fun _ h => nomatch h)
      hRecs8.2.2.2.1.2.2.2.2.2.2.2.2.1
  have h20Ty := kfb_trNatLit_u64_hasType (oc := ocKissat10) hRecs8.2.1 hRecs8.2.2.2.1 20
  have hDefEq20 : IsDefEqCastB (fun k => k ≤ 8) bud8 envKissatStrLit ocKissat10 0 (fun _ => 0) []
      (kfUnsatValTyV 20) (kfUnsatThmTypeV 20) (.sort .zero) := by
    have h1 := IsDefEqCastB.appDF hEq1Ty hU64Ty
    have h2 := IsDefEqCastB.appDF (by simpa [VExpr.inst, VExpr.liftN] using h1)
      (.symm hT.2.2.2.2.2.2.2.2.1)
    have h3 := IsDefEqCastB.appDF (by simpa [VExpr.inst, VExpr.liftN] using h2) h20Ty
    simpa [kfUnsatValTyV, kfUnsatThmTypeV, VExpr.apps, VExpr.inst, VExpr.liftN] using h3
  have hExt := kfThm_addConst_fullCic hTr8 hAl8 hPass8 hRecs8 hEqOk8
    (kfKissatUnsatOk_respectsStdHooks 20) hAdd hDefEq20
  have hFalseIn : (envKissatStrLit.addConstRaw (lkNameToVName (lkStrName1 "kissat_unsat_ok"))
      ⟨0, kfUnsatThmTypeV 20⟩).constants stdFalseName = some ⟨0, .sort .zero⟩ := by
    have hF0 : lkenvKissatStrLit.find? (lkStrName1 "False") =
        some (.inductInfo UnivKissatGEnvTrEnv.lkFalseIndValK) := by
      rw [kfb_lkenvKissatStrLit_find_tail _
        (kfb_str1_ne_str1 (by decide)) (kfb_str1_ne_str1 (by decide))
        (kfb_str2_ne_str1 _ _ _) (kfb_str2_ne_str1 _ _ _)
        (kfb_str1_ne_str1 (by decide)) (kfb_str2_ne_str1 _ _ _)
        (kfb_str2_ne_str1 _ _ _) (kfb_str2_ne_str1 _ _ _)
        (kfb_str1_ne_str1 (by decide)) (kfb_str2_ne_str1 _ _ _)
        (kfb_str1_ne_str1 (by decide))]
      exact kfb_k6_find_false
    obtain ⟨vc, hvc, _, huv, htr⟩ := hTr8.consts_tr _ _ hF0
    cases vc; simp only [UnivKissatGEnvTrEnv.lkFalseIndValK,
      LkConstInfo.toConstantVal] at huv; subst huv
    cases htr with | sort hu =>
      cases hu
      exact hExt.2.2.2.1.1 stdFalseName ⟨0, .sort .zero⟩ hvc
  have hCons : ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8)
      (budAddConst bud8 (lkNameToVName (lkStrName1 "kissat_unsat_ok")) (fun us => us = []))
      (envKissatStrLit.addConstRaw (lkNameToVName (lkStrName1 "kissat_unsat_ok"))
        ⟨0, kfUnsatThmTypeV 20⟩) ocKissat10 0 (fun _ => 0) [] t (.const stdFalseName []) :=
    wfStd3CastB_consistent_bounded hExt.1 hFalseIn
  refine ⟨_, _, _, _, hAdd, hExt.1, hExt.2.1, hExt.2.2.1, hExt.2.2.2.1, hExt.2.2.2.2.1,
    hExt.2.2.2.2.2.1, hCons, hExt.2.2.2.2.2.2, fun Aty hAty => ?_⟩
  have hPass' : lkSfEnvPassesPins lkenv' (kwPinSpecs kissatWorkCap8K 20) :=
    ⟨hPass8.1, fun p hp =>
      let ⟨got, hf, hm⟩ := hPass8.2 p hp
      ⟨got, (lkEnv_addConst_props hAdd).2.2.2.2.1 p.name got hf, hm⟩⟩
  have hBudUp : ∀ {c us}, c ≠ vNameKissatUnsatOk → bud8.okConst c us →
      (budAddConst bud8 (lkNameToVName (lkStrName1 "kissat_unsat_ok"))
        (fun us => us = [])).okConst c us := by
    intro c us hne hc
    change (if c = vNameKissatUnsatOk then us = [] else bud8.okConst c us)
    rw [ite_eq_right hne]; exact hc
  have hRecs' : V2KissatPinnedEnvRecsOk
      (budAddConst bud8 (lkNameToVName (lkStrName1 "kissat_unsat_ok")) (fun us => us = []))
      (envKissatStrLit.addConstRaw (lkNameToVName (lkStrName1 "kissat_unsat_ok"))
        ⟨0, kfUnsatThmTypeV 20⟩) := by
    obtain ⟨hS, hN, hB, hW, hD⟩ := hRecs8
    have hLe := hExt.2.2.2.1
    have hNe1 : ∀ {a : String}, a ≠ "kissat_unsat_ok" →
        VName.mkStr1 a ≠ vNameKissatUnsatOk := fun h => kfb_vname_str1_ne_str1 h
    have hNe2 : ∀ a b, VName.mkStr2 a b ≠ vNameKissatUnsatOk := fun a b =>
      kfb_vname_str2_ne_str1 a b "kissat_unsat_ok"
    refine ⟨?_, ?_, ?_, ?_, hD⟩
    · intro _
      rcases hS (by simp [hW.1]) with ⟨hNP0, hNatNe, hStrC, hStrB, hCharC, hCharB, hCharOfC,
        hCharOfB, hListC, hListB, hListNilC, hListNilB, hListConsC, hListConsB, hStrOfC, hStrOfB⟩
      rcases hNP0 (Or.inl hNatNe) with ⟨hNC, hNB, hZC, hZB, hSC, hSB⟩
      exact ⟨fun _ => ⟨hLe.1 _ _ hNC, hBudUp (hNe1 (by decide)) hNB,
          hLe.1 _ _ hZC, hBudUp (hNe2 _ _) hZB,
          hLe.1 _ _ hSC, hBudUp (hNe2 _ _) hSB⟩,
        (fun h => by rw [hLe.1 _ _ hN.1] at h; cases h),
        hLe.1 _ _ hStrC, hBudUp (hNe1 (by decide)) hStrB,
        hLe.1 _ _ hCharC, hBudUp (hNe1 (by decide)) hCharB,
        hLe.1 _ _ hCharOfC, hBudUp (hNe2 _ _) hCharOfB,
        hLe.1 _ _ hListC, hBudUp (hNe1 (by decide)) hListB,
        hLe.1 _ _ hListNilC, hBudUp (hNe2 _ _) hListNilB,
        hLe.1 _ _ hListConsC, hBudUp (hNe2 _ _) hListConsB,
        hLe.1 _ _ hStrOfC, hBudUp (hNe2 _ _) hStrOfB⟩
    · exact ⟨hLe.1 _ _ hN.1, hLe.1 _ _ hN.2.1, hLe.1 _ _ hN.2.2.1, hLe.1 _ _ hN.2.2.2.1,
        hLe.2 _ hN.2.2.2.2.1, hLe.2 _ hN.2.2.2.2.2.1,
        hBudUp (hNe1 (by decide)) hN.2.2.2.2.2.2.1,
        hBudUp (hNe2 _ _) hN.2.2.2.2.2.2.2.1,
        hBudUp (hNe2 _ _) hN.2.2.2.2.2.2.2.2.1,
        hBudUp (hNe2 _ _) hN.2.2.2.2.2.2.2.2.2.1,
        hN.2.2.2.2.2.2.2.2.2.2.1, hN.2.2.2.2.2.2.2.2.2.2.2⟩
    · exact ⟨hLe.1 _ _ hB.1, hLe.1 _ _ hB.2.1, hLe.1 _ _ hB.2.2.1, hLe.1 _ _ hB.2.2.2.1,
        hLe.2 _ hB.2.2.2.2.1,
        hBudUp (hNe1 (by decide)) hB.2.2.2.2.2.1,
        hBudUp (hNe1 (by decide)) hB.2.2.2.2.2.2.1,
        hBudUp (hNe2 _ _) hB.2.2.2.2.2.2.2.1,
        hBudUp (hNe2 _ _) hB.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2⟩
    · obtain ⟨rU, rTy, rLs, h1, h2, h3, h4, h5⟩ := hW.2.2.2.2.2.2.2.2.2.2.2.2
      exact ⟨hLe.1 _ _ hW.1, hLe.1 _ _ hW.2.1, hLe.1 _ _ hW.2.2.1, hLe.2 _ hW.2.2.2.1,
        hLe.1 _ _ hW.2.2.2.2.1, hLe.1 _ _ hW.2.2.2.2.2.1,
        hBudUp (hNe1 (by decide)) hW.2.2.2.2.2.2.1,
        hBudUp (hNe1 (by decide)) hW.2.2.2.2.2.2.2.1,
        hBudUp (hNe1 (by decide)) hW.2.2.2.2.2.2.2.2.1,
        hW.2.2.2.2.2.2.2.2.2.1,
        hBudUp (hNe1 (by decide)) hW.2.2.2.2.2.2.2.2.2.2.1,
        hBudUp (hNe2 _ _) hW.2.2.2.2.2.2.2.2.2.2.2.1,
        ⟨rU, rTy, rLs, h1, hLe.1 _ _ h2, h3, h4, hBudUp (hNe2 _ _) h5⟩⟩
  have hEqOk' : KfEqEnvOk
      (budAddConst bud8 (lkNameToVName (lkStrName1 "kissat_unsat_ok")) (fun us => us = []))
      lkenv' :=
    ⟨(lkEnv_addConst_props hAdd).2.2.2.2.1 _ _ hEqOk8.1,
     (lkEnv_addConst_props hAdd).2.2.2.2.1 _ _ hEqOk8.2.1,
     hBudUp (kfb_vname_str1_ne_str1 (by decide)) hEqOk8.2.2.1,
     hBudUp (kfb_vname_str2_ne_str1 _ _ _) hEqOk8.2.2.2⟩
  exact kfThm_claimRet_ne_20_not_defEq hExt.2.1 hPass' hRecs' hEqOk' (by decide) hAty

end

#assert_std3 kfUnsatCallExpr
#assert_std3 kfUnsatCallVExpr
#assert_std3 kfUnsatThmType
#assert_std3 kfUnsatThmTypeV
#assert_std3 kfUnsatThmVal
#assert_std3 kfUnsatThmValV
#assert_std3 kfUnsatValTy
#assert_std3 kfUnsatValTyV
#assert_std3 kfUnsatThm
#assert_std3 kfUnsatThmDecl
#assert_std3 kfKissatUnsatOkDecl
#assert_std3 kfEq1PiTy
#assert_std3 kfEq1U64Pi1
#assert_std3 kfEq1U64Pi2
#assert_std3 kfEqRefl1PiTy
#assert_std3 kfEqRefl1U64Pi
#assert_std3 kfEvPi1
#assert_std3 kfEvPi2
#assert_std3 kfEvPi3
#assert_std3 kfEvPi4
#assert_std3 kfEvApp1
#assert_std3 kfEvApp2
#assert_std3 kfEvApp3
#assert_std3 kfEvApp4
#assert_std3 kfExpectedTy
#assert_std3 KfEqEnvOk
#assert_std3 KfCacheInv
#assert_std3 kfCacheInv_of_empty
#assert_std3 kfThm_tr_and_types
#assert_std3 kfThm_claimRet_ne_20_not_defEq
#assert_std3 kfThm_addConst_fullCic
#assert_std3 kfEqEnvOk_kissatStrLit
#assert_std3 kfKissatUnsatOk_fresh
#assert_std3 kfKissatUnsatOk_respectsStdHooks
#assert_std3 kfKissatUnsatOk_mdata_zero
#assert_std3 kfKissatUnsatOk_envFreshAligned
#assert_std3 kfKissatUnsatOk_concrete_ext_witness

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatFileBase
