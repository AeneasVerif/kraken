/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage4
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalCloseBuildMinorHelpers
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalCloseBuildMinorStage
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage3Pos
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeChecksBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsHeader
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Field Bridge — Clean-Field Predicates & Compiled `has_occ`/`is_valid_app` Converses
  (`SingleFile/UnivV2IndObsFieldBridgeClean`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **Syntactic Clean-Field Predicates (`v2ObsExprClean`, `v2ObsCtorTypeClean`,
   `v2ObsCtorFieldsClean`):**
   exact decidable syntactic predicate covering every standard WHNF-normal inductive
   (`False`, `True`, `Bool`, `Nat`, `Option`, `Prod`, `List`, `Vec`, `Eq`, `W`, `Tree`, etc.),
   preserved automatically across Stage-4 `.inductInfo`/`.ctorInfo` declarations
   (`v2Obs_ctorFieldsClean_of_stage4`) and verified on `Nat` (`v2Obs_nat_ctorFieldsClean`)!
2. **Clean `TrExprS` Inversion & Compiled `has_occ`/`is_valid_app` Converses:**
   - `v2Obs_trExprS_clean_noIndOcc` & `v2Obs_trExprS_clean_indApp`,
   - `v2Obs_hasOcc_noOcc_ne1` & `v2Obs_validApp_of_valid_ne0`.
-/

set_option autoImplicit false
set_option framecalc.check true

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2IndObsFieldBridgeClean leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeClean

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.LeanObj Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsEnv Env.InductiveCicBridge Env.DeclCicBridge
open TypeChecker.EngineWpState
open Spec
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL2Plain
open FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase
open UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivTcCicEnvWpBase (liveCtor_sep)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkTwoZoneExt_to_liveHeapInv)
open UnivTcCicUnifiedWpExprEq (lkExprEqvHeapSpec)
open UnivTcDefEqDeltaWpBase (lkExprAppDecomp)
open UnivTcDefEqStructWpBase (vLCtxFreshFVar trExprS_open_fvar)
open UnivTcTotalTermBase (LiveLctxChainMemSafe liveLctxChainMemSafe_mono_on)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp liveExprIn_ne_zero liveExprIn_liveObjAtH)
open UnivMpzBoundLeBase (heapReach_mono_leOn_sub)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundTop
open UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeState UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafePos UnivV2SimpleIndSafeRecArg
open UnivV2SimpleIndSafeChecksBase
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1 UnivV2IndObsStage3Base
open UnivV2IndObsStage3Pos
open UnivV2IndObsStage4
open UnivV2IndObsDischargeL1 UnivV2IndObsDischargePass5Tr UnivV2IndObsDischargePass5Base
open UnivV2IndObsCalleesCloseEnv UnivV2IndObsCalleesCloseSafe UnivV2IndObsCalleesCloseStages
open UnivV2IndObsFinalCloseBuildMinorHelpers UnivV2IndObsFinalCloseBuildMinorStage
open UnivV2IndObsFinalCloseBuildMinorTail
open UnivV2IndObsFieldBridgeBase
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv

/-! ## 1. Syntactic Clean-Field Predicates & Stage-4 Preservation -/

public section

/-- Syntactically clean `LkExpr` (contains no `.letE`, `.mdata`, or `.proj`). -/
@[expose] def v2ObsExprClean : LkExpr → Bool
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .lit _ => true
  | .app f a => v2ObsExprClean f && v2ObsExprClean a
  | .lam _ d b _ | .forallE _ d b _ => v2ObsExprClean d && v2ObsExprClean b
  | .letE _ _ _ _ _ | .mdata _ _ | .proj _ _ _ => false

/-- Decidable check that every field domain along a constructor type `c.type` is WHNF-inert,
syntactically clean, and has `< 256` leading Pi binders (and the final return type is WHNF-inert
and clean). -/
@[expose] def v2ObsCtorTypeClean (lkenv : LkEnv) : LkExpr → Bool
  | .forallE _ dom bd _ =>
    v2ObsPiSpineInert lkenv dom && v2ObsExprClean dom && decide (v2ForallArity dom < 256) &&
    v2ObsCtorTypeClean lkenv bd
  | e => v2ObsWhnfInertOpenOn lkenv e && v2ObsExprClean e

/-- Decidable check that every constructor of `lkIt` has WHNF-inert, clean, `< 256`-deep fields
under `lkenv` (holds by `rfl`/`decide` on `False`, `True`, `Bool`, `Nat`, `Option`, `Prod`,
`List`, `Vec`, `Eq`, `W`, `Tree`). -/
@[expose] def v2ObsCtorFieldsClean (lkenv : LkEnv) (lkIt : LkInductiveType) : Bool :=
  lkIt.ctors.all fun c => v2ObsCtorTypeClean lkenv c.type

theorem v2Obs_nat_ctorFieldsClean {lkenv : LkEnv}
    (hNoDef : ∀ dv, lkenv.find? v2ObsNatLkIt.name ≠ some (.defnInfo dv)) :
    v2ObsCtorFieldsClean lkenv v2ObsNatLkIt = true := by
  have h1 : (match lkenv.find? v2ObsNatLkIt.name with
      | some (.defnInfo _) => false | _ => true) = true := by
    cases hf : lkenv.find? v2ObsNatLkIt.name with
    | none => rfl
    | some ci => cases ci with
      | defnInfo dv => exact absurd hf (hNoDef dv)
      | axInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | inductInfo _ | ctorInfo _ | recInfo _ =>
        rfl
  simp [v2ObsCtorFieldsClean, v2ObsNatLkIt, v2ObsCtorTypeClean, v2ObsPiSpineInert,
    v2ObsWhnfInertOpenOn, v2ObsExprClean, v2ForallArity] at h1 ⊢
  exact h1

theorem v2Obs_whnfInertOpenOn_of_stage4 {env : Spec.VEnv} {lkenv lkenv4 : LkEnv}
    {lps : List LkName} {lkIt : LkInductiveType} {params indices : List VExpr}
    {resLvl : VLevel} {vCtors : List VInductCtor} {isKB hasLEB : Bool}
    (hSem4 : V2IndObsSt4Sem env lkenv lkenv4 lps lkIt params indices resLvl vCtors isKB hasLEB)
    {e : LkExpr} (h : v2ObsWhnfInertOpenOn lkenv e = true) :
    v2ObsWhnfInertOpenOn lkenv4 e = true := by
  have hNoDef : ∀ nm, (match lkenv.find? nm with | some (.defnInfo _) => false | _ => true) = true →
      (match lkenv4.find? nm with | some (.defnInfo _) => false | _ => true) = true := by
    intro nm hm
    cases hf4 : lkenv4.find? nm with
    | none => rfl
    | some ci =>
      rcases hSem4.2.2.2.1 nm ci hf4 with hf | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩
      · rw [hf] at hm; exact hm
      · rfl
      · rfl
  have hNoDefRec : ∀ nm,
      (match lkenv.find? nm with
        | some (.defnInfo _) | some (.recInfo _) => false | _ => true) = true →
      (match lkenv4.find? nm with
        | some (.defnInfo _) | some (.recInfo _) => false | _ => true) = true := by
    intro nm hm
    cases hf4 : lkenv4.find? nm with
    | none => rfl
    | some ci =>
      rcases hSem4.2.2.2.1 nm ci hf4 with hf | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩
      · rw [hf] at hm; exact hm
      · rfl
      · rfl
  cases e with
  | bvar _ | mvar _ | sort _ | forallE _ _ _ _ | lit _ | fvar _ | lam _ _ _ _ => exact h
  | const nm _ => exact hNoDef nm h
  | app f a =>
    dsimp only [v2ObsWhnfInertOpenOn] at h ⊢
    cases hhd : (lkExprAppDecomp (.app f a)).1 with
    | const nm _ =>
      rw [hhd] at h; simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, hNoDefRec nm h.2⟩
    | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
      | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      simp only [hhd] at h ⊢; try exact h
  | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ => simp [v2ObsWhnfInertOpenOn] at h

theorem v2Obs_piSpineInert_of_stage4 {env : Spec.VEnv} {lkenv lkenv4 : LkEnv}
    {lps : List LkName} {lkIt : LkInductiveType} {params indices : List VExpr}
    {resLvl : VLevel} {vCtors : List VInductCtor} {isKB hasLEB : Bool}
    (hSem4 : V2IndObsSt4Sem env lkenv lkenv4 lps lkIt params indices resLvl vCtors isKB hasLEB) :
    ∀ {e : LkExpr}, v2ObsPiSpineInert lkenv e = true → v2ObsPiSpineInert lkenv4 e = true := by
  intro e; induction e with
  | forallE _ _ bd _ _ ihb => exact ihb
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    exact v2Obs_whnfInertOpenOn_of_stage4 hSem4

theorem v2Obs_ctorFieldsClean_of_stage4 {env : Spec.VEnv} {lkenv lkenv4 : LkEnv}
    {lps : List LkName} {lkIt : LkInductiveType} {params indices : List VExpr}
    {resLvl : VLevel} {vCtors : List VInductCtor} {isKB hasLEB : Bool}
    (hSem4 : V2IndObsSt4Sem env lkenv lkenv4 lps lkIt params indices resLvl vCtors isKB hasLEB)
    (h : v2ObsCtorFieldsClean lkenv lkIt = true) :
    v2ObsCtorFieldsClean lkenv4 lkIt = true := by
  have go : ∀ e, v2ObsCtorTypeClean lkenv e = true → v2ObsCtorTypeClean lkenv4 e = true := by
    intro e; induction e with
    | forallE _ dom bd _ _ ihb =>
      intro hc; simp only [v2ObsCtorTypeClean, Bool.and_eq_true] at hc ⊢
      exact ⟨⟨⟨v2Obs_piSpineInert_of_stage4 hSem4 hc.1.1.1, hc.1.1.2⟩, hc.1.2⟩, ihb hc.2⟩
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
      | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      intro hc; simp only [v2ObsCtorTypeClean, Bool.and_eq_true] at hc ⊢
      exact ⟨v2Obs_whnfInertOpenOn_of_stage4 hSem4 hc.1, hc.2⟩
  rw [v2ObsCtorFieldsClean, List.all_eq_true] at h ⊢
  exact fun c hc => go c.type (h c hc)

theorem v2Obs_exprClean_inst1_fvar (fid : LkName) :
    ∀ (e : LkExpr) (k : Nat),
      v2ObsExprClean e = true →
      v2ObsExprClean (e.instantiatePure k [.fvar fid] false) = true := by
  intro e; induction e with
  | bvar i =>
    intro k _
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · split
      · rename_i hge hlt
        simp only [List.length_singleton] at hlt
        have h0 : i - k = 0 := by omega
        split
        · simp [h0, v2ObsExprClean]
        · simp [h0, LkExpr.liftLooseBVarsPure, v2ObsExprClean]
      · rfl
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    intro _ _; simp [LkExpr.instantiatePure, List.isEmpty_cons, v2ObsExprClean]
  | app f a ihf iha =>
    intro k h; simp only [v2ObsExprClean, Bool.and_eq_true] at h
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      v2ObsExprClean, Bool.and_eq_true]
    exact ⟨ihf k h.1, iha k h.2⟩
  | lam _ d b _ ihd ihb | forallE _ d b _ ihd ihb =>
    intro k h; simp only [v2ObsExprClean, Bool.and_eq_true] at h
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      v2ObsExprClean, Bool.and_eq_true]
    exact ⟨ihd k h.1, ihb (k + 1) h.2⟩
  | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ => intro _ h; cases h

theorem v2Obs_ctorTypeClean_inst1_fvar {lkenv : LkEnv} (fid : LkName) :
    ∀ {e : LkExpr} (k : Nat),
      v2ObsCtorTypeClean lkenv e = true →
      v2ObsCtorTypeClean lkenv (e.instantiatePure k [.fvar fid] false) = true := by
  intro e; induction e with
  | forallE _ dom bd _ _ ihb =>
    intro k h; simp only [v2ObsCtorTypeClean, Bool.and_eq_true] at h
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      v2ObsCtorTypeClean, Bool.and_eq_true, v2Obs_bm_forallArity_inst1]
    exact ⟨⟨⟨v2Obs_piSpineInert_inst1_fvar fid k h.1.1.1,
      v2Obs_exprClean_inst1_fvar fid dom k h.1.1.2⟩, h.1.2⟩, ihb (k + 1) h.2⟩
  | bvar i =>
    intro k _
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · split
      · rename_i hge hlt
        simp only [List.length_singleton] at hlt
        have h0 : i - k = 0 := by omega
        split
        · simp [h0, v2ObsCtorTypeClean, v2ObsWhnfInertOpenOn, v2ObsExprClean]
        · simp [h0, LkExpr.liftLooseBVarsPure, v2ObsCtorTypeClean, v2ObsWhnfInertOpenOn,
            v2ObsExprClean]
      · rfl
  | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _ | lit _ =>
    intro k h; simp only [v2ObsCtorTypeClean, Bool.and_eq_true] at h
    have h1 := v2Obs_whnfInertOpenOn_inst1_fvar fid k h.1
    have h2 := v2Obs_exprClean_inst1_fvar fid _ k h.2
    cases hEq : (LkExpr.instantiatePure _ k [.fvar fid] false) with
    | forallE _ _ _ _ =>
      simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hEq
      cases hEq
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
      | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      rw [hEq] at h1 h2; simp [v2ObsCtorTypeClean, h1, h2]
  | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ => intro _ h; simp [v2ObsCtorTypeClean,
      v2ObsExprClean] at h

theorem v2Obs_eqv_exprClean : ∀ {a b : LkExpr},
    a.eqv b = true → v2ObsExprClean a = true → v2ObsExprClean b = true := by
  intro a; induction a with
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    intro b h _; cases b <;> first | rfl | (simp [LkExpr.eqv, LkExpr.eqWith] at h)
  | app f1 a1 ihf iha =>
    intro b h ha
    cases b with
    | app f2 a2 =>
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at h
      simp only [v2ObsExprClean, Bool.and_eq_true] at ha ⊢
      exact ⟨ihf h.1 ha.1, iha h.2 ha.2⟩
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
      | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      simp [LkExpr.eqv, LkExpr.eqWith] at h
  | lam _ d1 b1 _ ihd ihb =>
    intro b h ha
    cases b with
    | lam _ d2 b2 _ =>
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.true_and,
        Bool.and_eq_true] at h
      simp only [v2ObsExprClean, Bool.and_eq_true] at ha ⊢
      exact ⟨ihd h.1 ha.1, ihb h.2 ha.2⟩
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | forallE _ _ _ _
      | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      simp [LkExpr.eqv, LkExpr.eqWith] at h
  | forallE _ d1 b1 _ ihd ihb =>
    intro b h ha
    cases b with
    | forallE _ d2 b2 _ =>
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.true_and,
        Bool.and_eq_true] at h
      simp only [v2ObsExprClean, Bool.and_eq_true] at ha ⊢
      exact ⟨ihd h.1 ha.1, ihb h.2 ha.2⟩
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
      | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      simp [LkExpr.eqv, LkExpr.eqWith] at h
  | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ => intro _ _ ha; cases ha

theorem v2Obs_eqv_forallArity : ∀ {a b : LkExpr},
    a.eqv b = true → v2ForallArity a = v2ForallArity b := by
  intro a; induction a with
  | forallE _ _ bd1 _ _ ihb =>
    intro b h
    cases b with
    | forallE _ _ bd2 _ =>
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.true_and,
        Bool.and_eq_true] at h
      simp only [v2ForallArity, ihb h.2]
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
      | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      simp [LkExpr.eqv, LkExpr.eqWith] at h
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    intro b h; cases b <;> first | rfl | (simp [LkExpr.eqv, LkExpr.eqWith] at h)

/-! ## 2. Clean `TrExprS` Inversion Lemmas -/

theorem v2Obs_hasConst_liftN (p : VName → Bool) :
    ∀ (e : VExpr) (d c : Nat), (e.liftN d c).hasConst p = e.hasConst p := by
  intro e; induction e with
  | bvar i => intro d c; dsimp only [VExpr.liftN]; split <;> rfl
  | sort _ | const _ _ => intro _ _; rfl
  | app f a ihf iha => intro d c; simp [VExpr.liftN, VExpr.hasConst, ihf, iha]
  | lam ty bd iht ihb | forallE ty bd iht ihb =>
    intro d c; simp [VExpr.liftN, VExpr.hasConst, iht, ihb]

theorem v2Obs_hasConst_instL (p : VName → Bool) (ls : List VLevel) :
    ∀ (e : VExpr), (e.instL ls).hasConst p = e.hasConst p := by
  intro e; induction e with
  | bvar _ | sort _ | const _ _ => rfl
  | app f a ihf iha => simp [VExpr.instL, VExpr.hasConst, ihf, iha]
  | lam ty bd iht ihb | forallE ty bd iht ihb => simp [VExpr.instL, VExpr.hasConst, iht, ihb]

theorem v2Obs_hasIndOcc_shiftRec (vd : VInductDecl) (e : VExpr) :
    vd.hasIndOcc (vd.shiftRec e) = vd.hasIndOcc e := by
  unfold VInductDecl.hasIndOcc VInductDecl.shiftRec
  by_cases h : vd.largeElim = true
  · simp [h, v2Obs_hasConst_instL]
  · simp [h]

theorem v2Obs_hasIndOcc_liftN (vd : VInductDecl) (e : VExpr) (d c : Nat) :
    vd.hasIndOcc (e.liftN d c) = vd.hasIndOcc e := by
  unfold VInductDecl.hasIndOcc; exact v2Obs_hasConst_liftN _ e d c

theorem v2Obs_trExprS_clean_noIndOcc {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    {indNm : LkName} {indices : List VExpr} {vCtors : List VInductCtor}
    {params : List VExpr} {resLvl : VLevel} {hasLEB isKB : Bool} :
    ∀ {Δ : VLCtx} {e : LkExpr} {v : VExpr},
      v2ObsExprClean e = true →
      TrExprS env lkenv lps Δ e v →
      (v2Obs_singleVd lps.length params ⟨lkNameToVName indNm, indices, vCtors⟩
        resLvl hasLEB isKB).hasIndOcc v = false →
      v2Obs_lkExprHasOcc indNm e = false := by
  intro Δ e v hcl htr hno
  induction htr with
  | bvar _ | fvar _ | sort _ | lit => rfl
  | @const _ nm _ _ _ =>
    dsimp only [v2Obs_lkExprHasOcc]
    by_cases hEq : (nm == indNm) = true
    · exfalso
      have hNm : nm = indNm := eq_of_beq hEq
      subst hNm
      simp [VInductDecl.hasIndOcc, VInductDecl.indNames, v2Obs_singleVd, VExpr.hasConst] at hno
    · exact Bool.eq_false_iff.mpr hEq
  | app _ _ ihf iha =>
    simp only [v2ObsExprClean, Bool.and_eq_true] at hcl
    simp only [VInductDecl.hasIndOcc, VExpr.hasConst, Bool.or_eq_false_iff] at hno
    simp only [v2Obs_lkExprHasOcc, Bool.or_eq_false_iff]
    exact ⟨ihf hcl.1 hno.1, iha hcl.2 hno.2⟩
  | lam _ _ iht ihb | forallE _ _ iht ihb =>
    simp only [v2ObsExprClean, Bool.and_eq_true] at hcl
    simp only [VInductDecl.hasIndOcc, VExpr.hasConst, Bool.or_eq_false_iff] at hno
    simp only [v2Obs_lkExprHasOcc, Bool.or_eq_false_iff]
    exact ⟨iht hcl.1 hno.1, ihb hcl.2 hno.2⟩
  | letE _ _ _ _ _ | mdata _ | proj _ _ _ => cases hcl

private theorem ra_lookupParamIdx_eq :
    ∀ {ls : List LkName} {nm : LkName} {i : Nat},
      ls.Nodup → lkLookupParamIdx ls nm = some i →
      ∃ hi : i < ls.length, ls[i]'hi = nm
  | [], _, _, _, h => by cases h
  | x :: xs, nm, i, hnd, h => by
    rw [List.nodup_cons] at hnd
    simp only [lkLookupParamIdx] at h
    by_cases hEq : (x == nm) = true
    · rw [ite_eq_left hEq] at h; cases h
      exact ⟨Nat.zero_lt_succ _, eq_of_beq hEq⟩
    · rw [ite_eq_right hEq] at h
      cases hl : lkLookupParamIdx xs nm with
      | none => rw [hl] at h; cases h
      | some j =>
        rw [hl] at h; cases h
        obtain ⟨hj, hxj⟩ := ra_lookupParamIdx_eq hnd.2 hl
        exact ⟨Nat.succ_lt_succ hj, hxj⟩

private theorem ra_level_inv_param {lpsRec : List LkName} {u : LkLevel} {idx : Nat}
    (hNd : lpsRec.Nodup) (h : lkLevelToVLevel lpsRec u = some (.param idx)) :
    ∃ hi : idx < lpsRec.length, u = .param (lpsRec[idx]'hi) := by
  cases u with
  | zero | mvar _ => cases h
  | succ u1 =>
    simp only [lkLevelToVLevel] at h
    cases h1 : lkLevelToVLevel lpsRec u1 <;> simp [h1] at h
  | max u1 u2 =>
    simp only [lkLevelToVLevel] at h
    cases h1 : lkLevelToVLevel lpsRec u1 <;> cases h2 : lkLevelToVLevel lpsRec u2 <;>
      simp [h1, h2] at h
  | imax u1 u2 =>
    simp only [lkLevelToVLevel] at h
    cases h1 : lkLevelToVLevel lpsRec u1 <;> cases h2 : lkLevelToVLevel lpsRec u2 <;>
      simp [h1, h2] at h
  | param nm =>
    simp only [lkLevelToVLevel] at h
    cases hl : lkLookupParamIdx lpsRec nm with
    | none => rw [hl] at h; cases h
    | some j =>
      rw [hl] at h; cases h
      obtain ⟨hj, heq⟩ := ra_lookupParamIdx_eq hNd hl
      exact ⟨hj, by rw [heq]⟩

private theorem ra_levels_inv_indLvlsInRec {lps lpsRec : List LkName}
    {lkIt : LkInductiveType} {params indices : List VExpr} {resLvl : VLevel}
    {vCtors : List VInductCtor} {isKB hasLEB : Bool} {us : List LkLevel}
    (hNd : lps.Nodup)
    (hElim : (hasLEB = false ∧ lpsRec = lps) ∨
      (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ lpsRec = uNm :: lps))
    (h : lkLevelsToVLevels lpsRec us =
      some (v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
        resLvl hasLEB isKB).indLvlsInRec) :
    us = lps.map LkLevel.param := by
  have hNdRec : lpsRec.Nodup := by
    rcases hElim with ⟨_, rfl⟩ | ⟨_, uNm, hnin, rfl⟩
    · exact hNd
    · exact List.nodup_cons.mpr ⟨hnin, hNd⟩
  have hLen : ∀ {xs : List LkLevel} {ys : List VLevel},
      lkLevelsToVLevels lpsRec xs = some ys →
      xs.length = ys.length ∧
      ∀ k (hk1 : k < xs.length) (hk2 : k < ys.length),
        lkLevelToVLevel lpsRec (xs[k]'hk1) = some (ys[k]'hk2) := by
    intro xs; induction xs with
    | nil => intro ys hm; cases hm; exact ⟨rfl, fun _ hk _ => nomatch hk⟩
    | cons x xs ih =>
      intro ys hm; simp only [lkLevelsToVLevels] at hm
      cases hx : lkLevelToVLevel lpsRec x with
      | none => rw [hx] at hm; cases hm
      | some y =>
        rw [hx] at hm; cases hr : lkLevelsToVLevels lpsRec xs with
        | none => rw [hr] at hm; cases hm
        | some yr =>
          rw [hr] at hm; cases hm
          obtain ⟨hl, hg⟩ := ih hr
          refine ⟨by simp [hl], fun k hk1 hk2 => ?_⟩
          cases k with
          | zero => exact hx
          | succ k' => exact hg k' (Nat.lt_of_succ_lt_succ hk1) (Nat.lt_of_succ_lt_succ hk2)
  obtain ⟨hL, hG⟩ := hLen h
  have hIndLen : (v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      resLvl hasLEB isKB).indLvlsInRec.length = lps.length := by
    unfold VInductDecl.indLvlsInRec v2Obs_singleVd
    cases hasLEB <;> simp [VLevel.params]
  apply List.ext_getElem (by rw [hL, hIndLen, List.length_map])
  intro k hk1 hk2
  have hk : k < lps.length := by simpa using hk2
  have hg := hG k hk1 (by rw [hIndLen]; exact hk)
  rw [List.getElem_map]
  rcases hElim with ⟨hF, hEq⟩ | ⟨hT, uNm, _, hEq⟩
  · have hAt : (v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
        resLvl hasLEB isKB).indLvlsInRec[k]'(by rw [hIndLen]; exact hk) = .param k := by
      simp [VInductDecl.indLvlsInRec, v2Obs_singleVd, hF, VLevel.params]
    rw [hAt] at hg
    obtain ⟨hi, hu⟩ := ra_level_inv_param hNdRec hg
    simpa [hEq] using hu
  · have hAt : (v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
        resLvl hasLEB isKB).indLvlsInRec[k]'(by rw [hIndLen]; exact hk) = .param (k + 1) := by
      simp [VInductDecl.indLvlsInRec, v2Obs_singleVd, hT, VLevel.params, VLevel.shift]
    rw [hAt] at hg
    obtain ⟨hi, hu⟩ := ra_level_inv_param hNdRec hg
    simpa [hEq] using hu

private theorem ra_lookupFVar_inv {fs : List LkName} {ds : List VExpr} {fid : LkName} {idx : Nat}
    (hLen : fs.length = ds.length)
    (hLu : (v2ObsPushLams .empty fs ds).lookupFVar fid = some (.bvar idx)) :
    ∃ (hi : fs.length - 1 - idx < fs.length),
      idx < fs.length ∧ fs[fs.length - 1 - idx]'hi = fid := by
  have hGo : ∀ (es : List (Option LkName × VLocalDecl)) (k : Nat),
      (∀ e ∈ es, ∃ f t, e = (some f, .vlam t)) →
      vLCtxLookupFVar es fid = some (.bvar k) →
      ∃ (hk : k < es.length), (es[k]'hk).1 = some fid := by
    intro es; induction es with
    | nil => intro _ _ h; cases h
    | cons e es ih =>
      intro k hAll h
      obtain ⟨f, t, rfl⟩ := hAll e List.mem_cons_self
      simp only [vLCtxLookupFVar] at h
      by_cases hEq : (f == fid) = true
      · rw [ite_eq_left hEq] at h; cases h
        exact ⟨Nat.zero_lt_succ _, congrArg some (eq_of_beq hEq)⟩
      · rw [ite_eq_right hEq] at h
        cases hRec : vLCtxLookupFVar es fid with
        | none => rw [hRec] at h; cases h
        | some ev =>
          rw [hRec] at h; simp only [Option.map_some, Option.some.injEq] at h
          cases ev with
          | bvar m =>
            simp only [VExpr.liftN, Nat.zero_le, ↓reduceIte, VExpr.bvar.injEq] at h
            subst h
            obtain ⟨hm, hAt⟩ := ih m (fun x hx => hAll x (List.mem_cons_of_mem _ hx)) hRec
            exact ⟨Nat.succ_lt_succ hm, hAt⟩
          | sort _ | const _ _ | app _ _ | lam _ _ | forallE _ _ =>
            simp [VExpr.liftN] at h
  unfold VLCtx.lookupFVar at hLu
  have hAllLam : ∀ e ∈ (v2ObsPushLams .empty fs ds).entries, ∃ f t, e = (some f, .vlam t) := by
    intro e he; rw [v2ObsPushLams_entries] at he
    simp only [VLCtx.empty, List.append_nil, List.mem_map] at he
    obtain ⟨p, _, rfl⟩ := he; exact ⟨p.1, p.2, rfl⟩
  obtain ⟨hj, hej⟩ := hGo _ idx hAllLam hLu
  simp only [v2ObsPushLams_entries, VLCtx.empty, List.append_nil] at hj hej
  simp only [List.length_map, List.length_reverse, List.length_zip, hLen, Nat.min_self] at hj
  simp only [List.getElem_map, List.getElem_reverse, List.getElem_zip, Option.some.injEq] at hej
  refine ⟨by omega, by omega, ?_⟩
  simpa [List.length_zip, hLen] using hej

private theorem ra_trLit_ne_bvar (l : LkLiteral) (i : Nat) : trLit l ≠ .bvar i := by
  cases l with
  | natVal n =>
    cases n with
    | zero => simp [trLit, trNatLit, vNatZero]
    | succ k => simp [trLit, trNatLit, vNatSucc]
  | strVal s => simp [trLit, trStrLit]

private theorem ra_trLit_ne_const {nm : VName} {ls : List VLevel} (hNe : nm ≠ vNameNatZero)
    (l : LkLiteral) : trLit l ≠ .const nm ls := by
  cases l with
  | natVal n =>
    cases n with
    | zero => intro h; simp [trLit, trNatLit, vNatZero] at h; exact hNe h.1.symm
    | succ k => simp [trLit, trNatLit, vNatSucc]
  | strVal s => simp [trLit, trStrLit]

/-- Exact clean-`TrExprS` inversion for inductive applications: if `e` is clean, closed, and
translates to `VExpr.apps (.const vIt.name vd.indLvlsInRec) (VExpr.bvars params.length off ++
shiftedRecIdxs)` in `Δ = v2ObsPushLams .empty allFids allTys` (with `parFids` as the prefix of
`allFids`), then `e` is syntactically `v2Obs_lkMkAppN (.const lkIt.name (lps.map .param))
(parFids.map .fvar ++ idxEs)` with every `ie ∈ idxEs` free of `lkIt.name`! -/
theorem v2Obs_trExprS_clean_indApp {env : Spec.VEnv} {lkenv4 : LkEnv}
    {lps lpsRec allFids parFids : List LkName} {allTys params indices shiftedRecIdxs : List VExpr}
    {lkIt : LkInductiveType} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {e : LkExpr}
    (hClean : v2ObsExprClean e = true) (hLc : e.structLooseBVarRange = 0)
    (hNonLit : lkNameToVName lkIt.name ≠ vNameNatZero ∧
      lkNameToVName lkIt.name ≠ vNameNatSucc ∧
      lkNameToVName lkIt.name ≠ vNameStringOfList)
    (hNdLps : lps.Nodup)
    (hElim : (hasLEB = false ∧ lpsRec = lps) ∨
      (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ lpsRec = uNm :: lps))
    (hAllLen : allFids.length = allTys.length)
    (hParLen : parFids.length = params.length)
    (hParLe : params.length ≤ allFids.length)
    (hParPfx : allFids.take params.length = parFids)
    (hNoOcc : ∀ idx ∈ shiftedRecIdxs,
      (v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
        resLvl hasLEB isKB).hasIndOcc idx = false)
    (hTr :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      TrExprS env lkenv4 lpsRec (v2ObsPushLams .empty allFids allTys) e
        (VExpr.apps (.const vIt.name vd.indLvlsInRec)
          (VExpr.bvars params.length (allFids.length - params.length) ++ shiftedRecIdxs))) :
    ∃ idxEs : List LkExpr,
      idxEs.length = shiftedRecIdxs.length ∧
      e = v2Obs_lkMkAppN (.const lkIt.name (lps.map LkLevel.param))
        (parFids.map LkExpr.fvar ++ idxEs) ∧
      ∀ ie ∈ idxEs, v2Obs_lkExprHasOcc lkIt.name ie = false := by
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
  let Δ := v2ObsPushLams .empty allFids allTys
  have hUnwind : ∀ (argsV : List VExpr) (cur : LkExpr),
      v2ObsExprClean cur = true → cur.structLooseBVarRange = 0 →
      TrExprS env lkenv4 lpsRec Δ cur (VExpr.apps (.const vIt.name vd.indLvlsInRec) argsV) →
      ∃ (hd : LkExpr) (argEs : List LkExpr),
        argEs.length = argsV.length ∧
        cur = v2Obs_lkMkAppN hd argEs ∧
        v2ObsExprClean hd = true ∧ hd.structLooseBVarRange = 0 ∧
        TrExprS env lkenv4 lpsRec Δ hd (.const vIt.name vd.indLvlsInRec) ∧
        (∀ q (hq1 : q < argEs.length) (hq2 : q < argsV.length),
          v2ObsExprClean (argEs[q]'hq1) = true ∧ (argEs[q]'hq1).structLooseBVarRange = 0 ∧
          TrExprS env lkenv4 lpsRec Δ (argEs[q]'hq1) (argsV[q]'hq2)) := by
    have hSnoc : ∀ (f : LkExpr) (xs : List LkExpr) (x : LkExpr),
        v2Obs_lkMkAppN f (xs ++ [x]) = .app (v2Obs_lkMkAppN f xs) x := by
      intro f xs x; induction xs generalizing f with
      | nil => rfl
      | cons a as ih => exact ih (.app f a)
    have go : ∀ (revV : List VExpr) (cur : LkExpr),
        v2ObsExprClean cur = true → cur.structLooseBVarRange = 0 →
        TrExprS env lkenv4 lpsRec Δ cur
          (VExpr.apps (.const vIt.name vd.indLvlsInRec) revV.reverse) →
        ∃ (hd : LkExpr) (argEs : List LkExpr),
          argEs.length = revV.length ∧
          cur = v2Obs_lkMkAppN hd argEs ∧
          v2ObsExprClean hd = true ∧ hd.structLooseBVarRange = 0 ∧
          TrExprS env lkenv4 lpsRec Δ hd (.const vIt.name vd.indLvlsInRec) ∧
          (∀ q (hq1 : q < argEs.length) (hq2 : q < revV.reverse.length),
            v2ObsExprClean (argEs[q]'hq1) = true ∧ (argEs[q]'hq1).structLooseBVarRange = 0 ∧
            TrExprS env lkenv4 lpsRec Δ (argEs[q]'hq1) (revV.reverse[q]'hq2)) := by
      intro revV; induction revV with
      | nil =>
        intro cur hc hlc ht
        exact ⟨cur, [], rfl, rfl, hc, hlc, ht, fun _ hq _ => nomatch hq⟩
      | cons a rest ih =>
        intro cur hc hlc ht
        rw [List.reverse_cons, VExpr.apps_append] at ht
        change TrExprS env lkenv4 lpsRec Δ cur
          (.app (VExpr.apps (.const vIt.name vd.indLvlsInRec) rest.reverse) a) at ht
        cases cur with
        | app fnE argE =>
          simp only [v2ObsExprClean, Bool.and_eq_true] at hc
          simp only [LkExpr.structLooseBVarRange, Nat.max_eq_zero_iff] at hlc
          cases ht with
          | app hfn harg =>
            obtain ⟨hd, argEs, hlen, hEq, hhdC, hhdL, hhdT, hEach⟩ := ih fnE hc.1 hlc.1 hfn
            refine ⟨hd, argEs ++ [argE], by simp [hlen], by rw [hSnoc, ← hEq],
              hhdC, hhdL, hhdT, fun q hq1 hq2 => ?_⟩
            by_cases hql : q < argEs.length
            · have hqRest : q < rest.reverse.length := by simp [hlen] at hql ⊢; exact hql
              have hEqR : (a :: rest).reverse[q]'hq2 = rest.reverse[q]'hqRest := by
                simp only [List.reverse_cons]
                exact List.getElem_append_left hqRest
              rw [List.getElem_append_left hql, hEqR]
              exact hEach q hql hqRest
            · have hqEq : q = argEs.length := by simp at hq1; omega
              subst hqEq
              have hqR : argEs.length = rest.reverse.length := by simp [hlen]
              have hEqR : (a :: rest).reverse[argEs.length]'hq2 = a := by
                simp only [List.reverse_cons]
                rw [List.getElem_append_right (by omega : rest.reverse.length ≤ argEs.length)]
                simp [hqR]
              rw [List.getElem_append_right (Nat.le_refl _), hEqR]
              simp only [Nat.sub_self, List.getElem_cons_zero]
              exact ⟨hc.2, hlc.2, harg⟩
        | lit l =>
          exfalso
          have hEqLit : VExpr.app (VExpr.apps (.const vIt.name vd.indLvlsInRec) rest.reverse) a =
              trLit l :=
            (show ∀ {v}, TrExprS env lkenv4 lpsRec Δ (.lit l) v → v = trLit l from fun h => by
              cases h; rfl) ht
          have hAppFn : ∀ (xs : List VExpr) (nm : VName) (ls : List VLevel),
              VExpr.apps (.const vIt.name vd.indLvlsInRec) xs = .const nm ls →
              vIt.name = nm := by
            intro xs nm ls hEq
            cases hR : xs.reverse with
            | nil =>
              have hNil : xs = [] := List.reverse_eq_nil_iff.mp hR
              subst hNil; simp [VExpr.apps] at hEq; exact hEq.1
            | cons y ys =>
              have hSp : xs = ys.reverse ++ [y] := by
                rw [← List.reverse_reverse xs, hR, List.reverse_cons]
              rw [hSp, VExpr.apps_append] at hEq; cases hEq
          cases l with
          | natVal n =>
            cases n with
            | zero => simp [trLit, trNatLit, vNatZero] at hEqLit
            | succ m =>
              simp only [trLit, trNatLit, vNatSucc] at hEqLit
              injection hEqLit with hFn _
              exact hNonLit.2.1 (hAppFn _ _ _ hFn)
          | strVal s =>
            simp only [trLit, trStrLit] at hEqLit
            injection hEqLit with hFn _
            exact hNonLit.2.2 (hAppFn _ _ _ hFn)
        | bvar i => simp [LkExpr.structLooseBVarRange] at hlc
        | fvar fid =>
          exfalso
          have hAllLam : ∀ entry ∈ Δ.entries, ∃ f t, entry = (some f, .vlam t) := by
            intro entry hent; rw [v2ObsPushLams_entries] at hent
            simp only [VLCtx.empty, List.append_nil, List.mem_map] at hent
            obtain ⟨p, _, rfl⟩ := hent; exact ⟨p.1, p.2, rfl⟩
          have hLuBv : ∀ (es : List (Option LkName × VLocalDecl)) (v : VExpr),
              (∀ entry ∈ es, ∃ f t, entry = (some f, .vlam t)) →
              vLCtxLookupFVar es fid = some v → ∃ k, v = .bvar k := by
            intro es; induction es with
            | nil => intro _ _ h; cases h
            | cons e es ih =>
              intro v hA h; obtain ⟨f, t, rfl⟩ := hA e List.mem_cons_self
              simp only [vLCtxLookupFVar] at h
              by_cases hEq : (f == fid) = true
              · rw [ite_eq_left hEq] at h; cases h; exact ⟨0, rfl⟩
              · rw [ite_eq_right hEq] at h
                cases hR : vLCtxLookupFVar es fid with
                | none => rw [hR] at h; cases h
                | some ev =>
                  rw [hR] at h; simp only [Option.map_some, Option.some.injEq] at h
                  obtain ⟨k, rfl⟩ := ih ev (fun x hx => hA x (List.mem_cons_of_mem _ hx)) hR
                  exact ⟨k + 1, by simpa [VExpr.liftN] using h.symm⟩
          cases ht with
          | fvar hLu =>
            obtain ⟨k, hk⟩ := hLuBv Δ.entries _ hAllLam hLu; cases hk
        | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _ => cases ht
        | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ => cases hc
    intro argsV cur hc hlc ht
    obtain ⟨hd, argEs, hlen, hEq, hhdC, hhdL, hhdT, hEach⟩ :=
      go argsV.reverse cur hc hlc (by simpa using ht)
    exact ⟨hd, argEs, by simpa using hlen, hEq, hhdC, hhdL, hhdT,
      fun q h1 h2 => by simpa using hEach q h1 (by simpa using h2)⟩
  obtain ⟨hd, argEs, hArgL, hCurEq, hhdC, hhdL, hhdT, hEach⟩ := hUnwind _ e hClean hLc hTr
  have hHdEq : hd = .const lkIt.name (lps.map LkLevel.param) := by
    cases hd with
    | const nm us =>
      have hConst : lkNameToVName nm = vIt.name ∧
          lkLevelsToVLevels lpsRec us = some vd.indLvlsInRec := by
        generalize hv : VExpr.const vIt.name vd.indLvlsInRec = v at hhdT
        cases hhdT with
        | const hLs => injection hv with h1 h2; exact ⟨h1.symm, h2 ▸ hLs⟩
      have hNmEq : nm = lkIt.name := lkNameToVName_inj hConst.1
      subst hNmEq
      rw [ra_levels_inv_indLvlsInRec hNdLps hElim hConst.2]
    | lit l =>
      exfalso
      have hEqLit : trLit l = .const vIt.name vd.indLvlsInRec :=
        ((show ∀ {v}, TrExprS env lkenv4 lpsRec Δ (.lit l) v → v = trLit l from fun h => by
          cases h; rfl) hhdT).symm
      exact ra_trLit_ne_const hNonLit.1 l hEqLit
    | bvar i => simp [LkExpr.structLooseBVarRange] at hhdL
    | fvar fid =>
      exfalso
      have hAllLam : ∀ entry ∈ Δ.entries, ∃ f t, entry = (some f, .vlam t) := by
        intro entry hent; rw [v2ObsPushLams_entries] at hent
        simp only [VLCtx.empty, List.append_nil, List.mem_map] at hent
        obtain ⟨p, _, rfl⟩ := hent; exact ⟨p.1, p.2, rfl⟩
      have hLuBv : ∀ (es : List (Option LkName × VLocalDecl)) (v : VExpr),
          (∀ entry ∈ es, ∃ f t, entry = (some f, .vlam t)) →
          vLCtxLookupFVar es fid = some v → ∃ k, v = .bvar k := by
        intro es; induction es with
        | nil => intro _ _ h; cases h
        | cons e es ih =>
          intro v hA h; obtain ⟨f, t, rfl⟩ := hA e List.mem_cons_self
          simp only [vLCtxLookupFVar] at h
          by_cases hEq : (f == fid) = true
          · rw [ite_eq_left hEq] at h; cases h; exact ⟨0, rfl⟩
          · rw [ite_eq_right hEq] at h
            cases hR : vLCtxLookupFVar es fid with
            | none => rw [hR] at h; cases h
            | some ev =>
              rw [hR] at h; simp only [Option.map_some, Option.some.injEq] at h
              obtain ⟨k, rfl⟩ := ih ev (fun x hx => hA x (List.mem_cons_of_mem _ hx)) hR
              exact ⟨k + 1, by simpa [VExpr.liftN] using h.symm⟩
      cases hhdT with
      | fvar hLu => obtain ⟨k, hk⟩ := hLuBv Δ.entries _ hAllLam hLu; cases hk
    | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _ => cases hhdT
    | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ => cases hhdC
  have hArgL' : argEs.length = params.length + shiftedRecIdxs.length := by
    simpa [VExpr.bvars_length] using hArgL
  have hTakePar : argEs.take params.length = parFids.map LkExpr.fvar := by
    apply List.ext_getElem (by simp [hParLen, hArgL'])
    intro p hp1 hp2
    have hp : p < params.length := by simp [hParLen] at hp2; exact hp2
    rw [List.getElem_take, List.getElem_map]
    obtain ⟨hpC, hpLc, hpT⟩ := hEach p (by omega) (by simp [VExpr.bvars_length]; omega)
    rw [List.getElem_append_left (by simp [VExpr.bvars_length]; exact hp)] at hpT
    have hBvAt : (VExpr.bvars params.length (allFids.length - params.length))[p]'(by
        rw [VExpr.bvars_length]; exact hp) =
        .bvar ((allFids.length - params.length) + (params.length - 1 - p)) := by
      have go : ∀ (n off k : Nat) (hk : k < n),
          (VExpr.bvars n off)[k]'(by
            rw [VExpr.bvars_length]; exact hk) = .bvar (off + (n - 1 - k)) := by
        intro n; induction n with
        | zero => intro _ _ hk; cases hk
        | succ n ih =>
          intro off k hk; cases k with
          | zero => simp [VExpr.bvars]
          | succ k' =>
            simp only [VExpr.bvars, List.getElem_cons_succ, ih off k' (Nat.lt_of_succ_lt_succ hk)]
            congr 1; omega
      exact go params.length (allFids.length - params.length) p hp
    rw [hBvAt] at hpT
    cases hAt : argEs[p]'(by omega) with
    | fvar fid =>
      rw [hAt] at hpT
      cases hpT with
      | fvar hLu =>
        obtain ⟨hi, _, hFidEq⟩ := ra_lookupFVar_inv hAllLen hLu
        have hIdxEq : allFids.length - 1 - (allFids.length - params.length + (params.length - 1 -
          p)) = p := by
          omega
        have hParAt : allFids[p]'(by omega) = parFids[p]'(by omega) := by
          have hT : (allFids.take params.length)[p]'(by rw [List.length_take]; omega) =
              allFids[p]'(by omega) := List.getElem_take
          rw [← hT]; simp only [hParPfx]
        have hFidP : allFids[p]'(by omega) = fid := by
          have h1 := hFidEq
          have hEqI : allFids.length - 1 -
              (allFids.length - params.length + (params.length - 1 - p)) = p := hIdxEq
          simpa [hEqI] using h1
        congr 1; exact hFidP.symm.trans hParAt
    | bvar i => rw [hAt] at hpLc; simp [LkExpr.structLooseBVarRange] at hpLc
    | lit l =>
      rw [hAt] at hpT
      exfalso
      have hEqLit : trLit l = .bvar (allFids.length - params.length + (params.length - 1 - p)) :=
        ((show ∀ {v}, TrExprS env lkenv4 lpsRec Δ (.lit l) v → v = trLit l from fun h => by
          cases h; rfl) hpT).symm
      exact ra_trLit_ne_bvar l _ hEqLit
    | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _ =>
      rw [hAt] at hpT; cases hpT
    | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ => rw [hAt] at hpC; cases hpC
  refine ⟨argEs.drop params.length, by simp [hArgL'], ?_, fun ie hie => ?_⟩
  · rw [← hTakePar, List.take_append_drop, ← hHdEq]; exact hCurEq
  · obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hie
    rw [List.getElem_drop]
    have hqLt : q < shiftedRecIdxs.length := by simp [hArgL'] at hq; omega
    obtain ⟨hqC, _, hqT⟩ := hEach (params.length + q) (by omega)
      (by simp [VExpr.bvars_length]; omega)
    rw [List.getElem_append_right (by simp [VExpr.bvars_length])] at hqT
    have hSub : params.length + q - (VExpr.bvars params.length (allFids.length -
      params.length)).length = q := by
      simp [VExpr.bvars_length]
    simp only [hSub] at hqT
    exact v2Obs_trExprS_clean_noIndOcc (params := params) (resLvl := resLvl) (hasLEB := hasLEB)
      (isKB := isKB) hqC hqT (hNoOcc _ (List.getElem_mem hqLt))

end

/-! ## 3. Compiled `lk_v2_ind_has_occ` & `lk_v2_ind_is_valid_app` Converses -/

private theorem ra_bv64_mul8 (x : BitVec 64) : x * 8#64 = BitVec.ofNat 64 (x.toNat * 8) :=
  BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_mul, BitVec.toNat_ofNat])

private theorem ra_list_getD_eq {α : Type} {xs : List α} {i : Nat} {d : α} (h : i < xs.length) :
    xs.getD i d = xs[i]'h := by
  simp [List.getD, List.getElem?_eq_getElem h]

private theorem ra_twoZone_nameEq_call {Γc : Env} {rt pool p1 p2 : BitVec 64}
    {H : LkHeapMap} {ext : AllocMap} {R : Bag} {nm1 nm2 : LkName}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hNameEq : Γc.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hInv : v2HeapInv H R)
    (h1 : LiveNameIn H p1 nm1) (hR1 : HeapReach H (rcSupp R) p1)
    (h2 : LiveNameIn H p2 nm2) (hR2 : HeapReach H (rcSupp R) p2)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) :
    v2Call1 Γc "lk_name_eq" [i64, i64, i64] i32 (pool, p1, p2, ())
      (fun r m' => m' = m ∧ r = if nm1 == nm2 then 1#32 else 0#32) m :=
  v2Obs_call1_of_has hNameEq
    ⟨nm1, nm2, v2Obs_upNameAt_of_twoZone hInv hm h1 hR1,
     v2Obs_upNameAt_of_twoZone hInv hm h2 hR2, ⟨rfl, by simp⟩⟩

private theorem ra_hasOcc_foldApp (xs : List LkExpr) (x : LkExpr) (a : Nat) :
    (xs ++ [x]).foldl (fun acc e => acc + sizeOf e) a =
      xs.foldl (fun acc e => acc + sizeOf e) a + sizeOf x := by
  simp [List.foldl_append]

private theorem ra_hasOcc_noOcc_loop {Γc : Env} {rt pool indName raw : BitVec 64}
    {H : LkHeapMap} {ext : AllocMap} {R : Bag} {indNm : LkName} {F : Mem 64 → Prop}
    (hIsSc : Γc.Has "lk_is_scalar" lkIsScalarSpec) (hTag : Γc.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec)
    (hNameEq : Γc.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hInv : v2HeapInv H R) (hIndNm : LiveNameIn H indName indNm)
    (hIndNmR : HeapReach H (rcSupp R) indName) :
    ∀ (fuel : Nat) (sp : BitVec 64) (stkArr : List (BitVec 64)) (es : List LkExpr)
      (m : Mem 64) (Q : BitVec 32 → Mem 64 → Prop),
      es.foldl (fun acc e => acc + sizeOf e) 0 ≤ fuel →
      stkArr.length = 512 → sp.toNat = es.length → sp.toNat ≤ 512 →
      (∀ e ∈ es, v2Obs_lkExprHasOcc indNm e = false) →
      (∀ i (hi : i < es.length) (hl : i < stkArr.length),
        LiveExprIn H (stkArr[i]'hl) (es[i]'hi) ∧ HeapReach H (rcSupp R) (stkArr[i]'hl)) →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 raw stkArr ⋆ F) m →
      (∀ res stk' m', stk'.length = 512 → res ≠ 1#32 →
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 raw stk' ⋆ F) m' → Q res m') →
      v2IndHasOccLoop Γc pool indName raw Q fuel sp m := by
  intro fuel; induction fuel with
  | zero =>
    intro sp stkArr es m Q hFold hstkL hspEq _ _ _ hm hQ
    have hNil : es = [] := by
      cases es with
      | nil => rfl
      | cons x xs =>
        have hpos : 0 < sizeOf x := by cases x <;> simp <;> omega
        have hsh : ∀ (ys : List LkExpr) (a : Nat),
            ys.foldl (fun acc e => acc + sizeOf e) a =
              a + ys.foldl (fun acc e => acc + sizeOf e) 0 := by
          intro ys; induction ys with
          | nil => intro _; simp
          | cons z zs ihz =>
            intro a; simp only [List.foldl_cons, Nat.zero_add]
            rw [ihz (a + sizeOf z), ihz (sizeOf z)]; omega
        simp only [List.foldl_cons, Nat.zero_add] at hFold
        rw [hsh xs (sizeOf x)] at hFold; omega
    subst hNil
    have hsp0 : sp = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hspEq)
    exact ⟨hsp0, hQ 0#32 stkArr m hstkL (by decide) hm⟩
  | succ fuel ih =>
    intro sp stkArr es m Q hFold hstkL hspEq hspLe hNoOcc hLive hm hQ
    unfold v2IndHasOccLoop
    by_cases hgt : (0#64 : BitVec 64).ult sp = true
    · rw [ite_eq_left hgt]
      have hspPos : 0 < sp.toNat := by simp [BitVec.ult] at hgt; exact hgt
      have hSubNat : (sp - 1#64).toNat = sp.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]; rfl
      have hLastIdx : sp.toNat - 1 < es.length := by omega
      have hStkIdx : sp.toNat - 1 < stkArr.length := by omega
      let esInit := es.take (sp.toNat - 1)
      let curE := es[sp.toNat - 1]'hLastIdx
      have hInitLen : esInit.length = sp.toNat - 1 := by simp [esInit]; omega
      have hEsSplit : es = esInit ++ [curE] := by
        have h1 := List.take_append_drop (sp.toNat - 1) es
        have h2 : es.drop (sp.toNat - 1) = [curE] := by
          rw [List.drop_eq_getElem_cons hLastIdx, List.drop_eq_nil_of_le (by omega)]
        rw [h2] at h1; exact h1.symm
      have hFoldSplit : esInit.foldl (fun acc e => acc + sizeOf e) 0 + sizeOf curE ≤ fuel + 1 := by
        rw [hEsSplit, ra_hasOcc_foldApp] at hFold; exact hFold
      have hNoInit : ∀ e ∈ esInit, v2Obs_lkExprHasOcc indNm e = false :=
        fun e he => hNoOcc e (by rw [hEsSplit]; exact List.mem_append_left _ he)
      have hNoCur : v2Obs_lkExprHasOcc indNm curE = false :=
        hNoOcc curE (by rw [hEsSplit]; exact List.mem_append_right _ List.mem_cons_self)
      have hInitLive : ∀ i (hi : i < esInit.length) (hl : i < stkArr.length),
          LiveExprIn H (stkArr[i]'hl) (esInit[i]'hi) ∧ HeapReach H (rcSupp R) (stkArr[i]'hl) :=
        fun i hi hl => by
          have h1 := hLive i (by omega) hl
          have h2 : esInit[i]'hi = es[i]'(by omega) := List.getElem_take
          rw [h2]; exact h1
      let curP := stkArr[sp.toNat - 1]'hStkIdx
      have ⟨hcurL, hcurR⟩ : LiveExprIn H curP curE ∧ HeapReach H (rcSupp R) curP :=
        hLive (sp.toNat - 1) hLastIdx hStkIdx
      obtain ⟨hcurNe0, hcurNs, tg, _, _, hcCur⟩ := v2Obs_liveExpr_ctor_s1 hcurL
      have hLh := lkTwoZoneExt_to_liveHeapInv
        (by fperm hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ (array64 raw stkArr ⋆ F)) m)
        hInv.1.2.2.2.2.2.1
      obtain ⟨hdr, _, htgEq, _, _, hmHdr⟩ := liveCtor_sep hLh hcCur
      have hTagEq : ∀ t0 objs0 sc0, LkTwoZoneCtor H LkPersistMap.empty curP t0 objs0 sc0 →
        tg = t0 := by
        intro t0 objs0 sc0 hc0
        rcases hcCur.2.2 with ⟨o1, ho1, ht1, _, _⟩ | ⟨_, hp, _⟩
        · rcases hc0.2.2 with ⟨o2, ho2, ht2, _, _⟩ | ⟨_, hp2, _⟩
          · rw [ho1] at ho2; cases ho2; omega
          · cases hp2
        · cases hp
      have hAddr : raw + (sp - 1#64) * 8#64 = raw + BitVec.ofNat 64 ((sp.toNat - 1) * 8) := by
        rw [ra_bv64_mul8, hSubNat]
      obtain ⟨Rstk, hSp1, _⟩ := v2Obs_array64_split_idx stkArr raw (sp.toNat - 1) hStkIdx 0#64
      refine ⟨curP, _, by rw [hAddr]; have h1 := hm; rw [hSp1] at h1; fperm h1, ?_⟩
      dsimp only
      rw [ite_eq_right hcurNe0]
      refine v2Call1_mono (v2Obs_call1_of_has (k := fun sc m1 => sc = 0#32 ∧ m1 = m) hIsSc
        (by dsimp only [lkIsScalarSpec]; rw [hcurNs]; exact ⟨rfl, rfl⟩)) fun sc m1 ⟨hsc, hm1⟩ => ?_
      cases hsc; cases hm1; rw [ite_eq_right (by decide)]
      refine v2Call1_mono (v2Obs_call1_of_has
        (k := fun tag m2 => tag = BitVec.ofNat 32 tg ∧ m2 = m) hTag
        (by dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hcurNs]; decide)]
            refine ⟨hdr, _, by fperm hmHdr, ?_, rfl⟩
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, htgEq]))
        fun tag m2 ⟨htag, hm2⟩ => ?_
      cases htag; cases hm2
      have hPopStep : ∀ (hFoldP : esInit.foldl (fun acc e => acc + sizeOf e) 0 ≤ fuel),
          v2IndHasOccLoop Γc pool indName raw Q fuel (sp - 1#64) m :=
        fun hFP => ih (sp - 1#64) stkArr esInit m Q hFP hstkL (by omega) (by omega)
          hNoInit hInitLive hm hQ
      have hPush1 : ∀ (cP : BitVec 64) (cE : LkExpr),
          sizeOf cE < sizeOf curE → v2Obs_lkExprHasOcc indNm cE = false →
          LiveExprIn H cP cE → HeapReach H (rcSupp R) cP →
          v2Wr64 (raw + (sp - 1#64) * 8#64) cP
            (v2IndHasOccLoop Γc pool indName raw Q fuel ((sp - 1#64) + 1#64)) m := by
        intro cP cE hsz hNoC hcL hcR
        obtain ⟨R1, hA1, hA2⟩ := v2Obs_array64_split_idx stkArr raw (sp.toNat - 1) hStkIdx cP
        refine ⟨curP, _, by rw [hAddr]; have h1 := hm; rw [hA1] at h1; fperm h1, fun m4 hm4 => ?_⟩
        rw [hAddr] at hm4
        let stk1 := stkArr.set (sp.toNat - 1) cP
        have hm4' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 raw stk1 ⋆ F) m4 := by
          dsimp only [stk1]; rw [hA2]; fperm hm4
        have hsp1 : ((sp - 1#64) + 1#64).toNat = sp.toNat := by
          rw [BitVec.toNat_add, hSubNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]; omega
        refine ih ((sp - 1#64) + 1#64) stk1 (esInit ++ [cE]) m4 Q
          (by
            rw [ra_hasOcc_foldApp]; omega) (by simp [stk1, hstkL]) (by simp [hsp1, hInitLen]; omega)
          (by omega) (fun e he => by
            rcases List.mem_append.mp he with h1 | h2
            · exact hNoInit e h1
            · rw [List.mem_singleton.mp h2]; exact hNoC)
          (fun i hi hl => by
            by_cases hie : i < esInit.length
            · rw [List.getElem_append_left hie]
              have hne : sp.toNat - 1 ≠ i := by omega
              simp only [stk1, List.getElem_set_ne hne]; exact hInitLive i hie _
            · have hiEq : i = sp.toNat - 1 := by simp [hInitLen] at hi hie ⊢; omega
              subst hiEq
              rw [List.getElem_append_right (by omega : esInit.length ≤ sp.toNat - 1)]
              simp only [hInitLen, Nat.sub_self, List.getElem_cons_zero, stk1,
                List.getElem_set_self]
              exact ⟨hcL, hcR⟩) hm4' hQ
      have hPush2 : ∀ (k2 : BitVec 32) (c1P c2P : BitVec 64) (c1E c2E : LkExpr),
          (512#64 : BitVec 64).ult ((sp - 1#64) + 2#64) = false →
          sizeOf c1E + sizeOf c2E < sizeOf curE →
          v2Obs_lkExprHasOcc indNm c1E = false → v2Obs_lkExprHasOcc indNm c2E = false →
          LiveExprIn H c1P c1E → HeapReach H (rcSupp R) c1P →
          LiveExprIn H c2P c2E → HeapReach H (rcSupp R) c2P →
          (∀ m4, (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
            array64 raw (stkArr.set (sp.toNat - 1) c1P) ⋆ F) m4 →
            v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (curP, k2, ()) (fun b m5 => b = c2P ∧
              m5 = m4) m4) →
          v2Wr64 (raw + (sp - 1#64) * 8#64) c1P (fun m4 =>
            v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (curP, k2, ()) (fun b m5 =>
              v2Wr64 (raw + ((sp - 1#64) + 1#64) * 8#64) b
                (v2IndHasOccLoop Γc pool indName raw Q fuel ((sp - 1#64) + 2#64)) m5) m4) m := by
        intro k2 c1P c2P c1E c2E hov hsz hNo1 hNo2 hc1L hc1R hc2L hc2R hGet2
        have hsp2Le : sp.toNat + 1 ≤ 512 := by
          have h1 := mt BitVec.ult_iff_toNat_lt.mpr (by rw [hov]; decide)
          simp only [BitVec.toNat_add, hSubNat, show (2#64 : BitVec 64).toNat = 2 from rfl,
            show (512#64 : BitVec 64).toNat = 512 from rfl] at h1
          omega
        obtain ⟨R1, hA1, hA2⟩ := v2Obs_array64_split_idx stkArr raw (sp.toNat - 1) hStkIdx c1P
        refine ⟨curP, _, by rw [hAddr]; have h1 := hm; rw [hA1] at h1; fperm h1, fun m4 hm4 => ?_⟩
        rw [hAddr] at hm4
        let stk1 := stkArr.set (sp.toNat - 1) c1P
        have hm4' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 raw stk1 ⋆ F) m4 := by
          dsimp only [stk1]; rw [hA2]; fperm hm4
        refine v2Call1_mono (hGet2 m4 hm4') fun b m5 ⟨hb, hm5⟩ => ?_
        cases hb; cases hm5
        have hStkIdx2 : sp.toNat < stk1.length := by simp [stk1, hstkL]; omega
        have hAddr2 : raw + ((sp - 1#64) + 1#64) * 8#64 = raw + BitVec.ofNat 64 (sp.toNat * 8) := by
          rw [ra_bv64_mul8, BitVec.toNat_add, hSubNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega), show sp.toNat - 1 + 1 = sp.toNat by omega]
        obtain ⟨R2, hB1, hB2⟩ := v2Obs_array64_split_idx stk1 raw sp.toNat hStkIdx2 c2P
        refine ⟨stk1[sp.toNat]'hStkIdx2, _,
          by rw [hAddr2]; have h1 := hm4'; rw [hB1] at h1; fperm h1, fun m6 hm6 => ?_⟩
        rw [hAddr2] at hm6
        let stk2 := stk1.set sp.toNat c2P
        have hm6' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 raw stk2 ⋆ F) m6 := by
          dsimp only [stk2]; rw [hB2]; fperm hm6
        have hsp2 : ((sp - 1#64) + 2#64).toNat = sp.toNat + 1 := by
          rw [BitVec.toNat_add, hSubNat, show (2#64 : BitVec 64).toNat = 2 from rfl,
            Nat.mod_eq_of_lt (by omega)]; omega
        refine ih ((sp - 1#64) + 2#64) stk2 ((esInit ++ [c1E]) ++ [c2E]) m6 Q
          (by rw [ra_hasOcc_foldApp, ra_hasOcc_foldApp]; omega)
          (by simp [stk2, stk1, hstkL]) (by simp [hsp2, hInitLen]; omega) (by omega)
          (fun e he => by
            rcases List.mem_append.mp he with h1 | h2
            · rcases List.mem_append.mp h1 with h1a | h1b
              · exact hNoInit e h1a
              · rw [List.mem_singleton.mp h1b]; exact hNo1
            · rw [List.mem_singleton.mp h2]; exact hNo2)
          (fun i hi hl => by
            by_cases hi2 : i = sp.toNat
            · subst hi2
              rw [List.getElem_append_right (by simp [hInitLen]; omega)]
              have hz : sp.toNat - (esInit ++ [c1E]).length = 0 := by simp [hInitLen]; omega
              simp only [hz, List.getElem_cons_zero, stk2, List.getElem_set_self]
              exact ⟨hc2L, hc2R⟩
            · rw [List.getElem_append_left (by simp [hInitLen] at hi ⊢; omega)]
              simp only [stk2, List.getElem_set_ne (Ne.symm hi2)]
              by_cases hi1 : i = sp.toNat - 1
              · subst hi1
                rw [List.getElem_append_right (by omega : esInit.length ≤ sp.toNat - 1)]
                simp only [hInitLen, Nat.sub_self, List.getElem_cons_zero, stk1,
                  List.getElem_set_self]
                exact ⟨hc1L, hc1R⟩
              · rw [List.getElem_append_left (by simp [hInitLen] at hi ⊢; omega)]
                simp only [stk1, List.getElem_set_ne (Ne.symm hi1)]
                exact hInitLive i (by simp [hInitLen] at hi ⊢; omega) _) hm6' hQ
      change LiveExprIn H curP curE at hcurL
      change v2Obs_lkExprHasOcc indNm curE = false at hNoCur
      cases hCurDef : curE with
      | bvar _ =>
        rw [hCurDef] at hcurL; rcases hcurL with ⟨_, hc0, _⟩
        have hTg0 : tg = 0 := hTagEq _ _ _ hc0; subst hTg0
        repeat rw [ite_eq_right (by decide)]
        exact hPopStep (by rw [hCurDef] at hFoldSplit; simp at hFoldSplit; omega)
      | fvar _ =>
        rw [hCurDef] at hcurL; rcases hcurL with ⟨_, hc0, _⟩
        have hTg1 : tg = 1 := hTagEq _ _ _ hc0; subst hTg1
        repeat rw [ite_eq_right (by decide)]
        exact hPopStep (by rw [hCurDef] at hFoldSplit; simp at hFoldSplit; omega)
      | mvar _ =>
        rw [hCurDef] at hcurL; rcases hcurL with ⟨_, hc0, _⟩
        have hTg2 : tg = 2 := hTagEq _ _ _ hc0; subst hTg2
        repeat rw [ite_eq_right (by decide)]
        exact hPopStep (by rw [hCurDef] at hFoldSplit; simp at hFoldSplit; omega)
      | sort _ =>
        rw [hCurDef] at hcurL; rcases hcurL with ⟨_, hc0, _⟩
        have hTg3 : tg = 3 := hTagEq _ _ _ hc0; subst hTg3
        repeat rw [ite_eq_right (by decide)]
        exact hPopStep (by rw [hCurDef] at hFoldSplit; simp at hFoldSplit; omega)
      | lit _ =>
        rw [hCurDef] at hcurL; rcases hcurL with ⟨_, hc0, _⟩
        have hTg9 : tg = 9 := hTagEq _ _ _ hc0; subst hTg9
        repeat rw [ite_eq_right (by decide)]
        exact hPopStep (by rw [hCurDef] at hFoldSplit; simp at hFoldSplit; omega)
      | const cn _ =>
        rw [hCurDef] at hcurL hNoCur; rcases hcurL with ⟨cnP, _, hcC, hcnL, _⟩
        have hTg4 : tg = 4 := hTagEq _ _ _ hcC; subst hTg4
        have ⟨eCn, _, _, hGetCn⟩ := v2_ctor_obj_cell64 (rt := rt) hcC (k := 0) (by simp) (by simp)
        rw [ite_eq_left rfl]
        refine v2Call1_mono (v2Obs_call1_of_has (k := fun c m3 => c = cnP ∧ m3 = m) hGet
          (hGetCn (by decide) m hLh _ _ ⟨rfl, rfl⟩)) fun c m3 ⟨hc, hm3⟩ => ?_
        cases hc; cases hm3
        refine v2Call1_mono (ra_twoZone_nameEq_call hNameEq hInv hcnL (TwoZoneReach.step hcurR eCn)
          hIndNm hIndNmR (by fperm hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
            (array64 raw stkArr ⋆ F)) m)) fun eq m4 ⟨hm4, heq⟩ => ?_
        cases hm4
        have hNeq : (cn == indNm) = false := hNoCur
        rw [hNeq] at heq; subst heq
        rw [ite_eq_right (by decide)]
        exact hPopStep (by rw [hCurDef] at hFoldSplit; simp at hFoldSplit; omega)
      | app fE aE =>
        rw [hCurDef] at hcurL hNoCur; rcases hcurL with ⟨fP, aP, hcA, hfL, haL⟩
        have hTg5 : tg = 5 := hTagEq _ _ _ hcA; subst hTg5
        have ⟨eF, _, _, hGetF⟩ := v2_ctor_obj_cell64 (rt := rt) hcA (k := 0) (by simp) (by simp)
        have ⟨eA, _, _, hGetA⟩ := v2_ctor_obj_cell64 (rt := rt) hcA (k := 1) (by simp) (by simp)
        rw [ite_eq_right (by decide), ite_eq_left rfl]
        by_cases hov : (512#64 : BitVec 64).ult ((sp - 1#64) + 2#64) = true
        · rw [ite_eq_left hov]; exact hQ 2#32 stkArr m hstkL (by decide) hm
        · rw [ite_eq_right hov]
          simp only [v2Obs_lkExprHasOcc, Bool.or_eq_false_iff] at hNoCur
          refine v2Call1_mono (v2Obs_call1_of_has (k := fun f m3 => f = fP ∧ m3 = m) hGet
            (hGetF (by decide) m hLh _ _ ⟨rfl, rfl⟩)) fun f m3 ⟨hf, hm3⟩ => ?_
          cases hf; cases hm3
          exact hPush2 1#32 fP aP fE aE (Bool.eq_false_iff.mpr hov)
            (by simp [hCurDef]) hNoCur.1 hNoCur.2 hfL (TwoZoneReach.step hcurR eF)
            haL (TwoZoneReach.step hcurR eA) fun m4 hm4 =>
              v2Obs_call1_of_has hGet (hGetA (by decide) m4
                (lkTwoZoneExt_to_liveHeapInv (by fperm hm4 :
                  (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ (array64 raw _ ⋆ F)) m4)
                  hInv.1.2.2.2.2.2.1) _ _ ⟨rfl, rfl⟩)
      | lam _ domE bdE _ =>
        rw [hCurDef] at hcurL hNoCur; rcases hcurL with ⟨_, domP, bdP, hcL, _, hDomL, hBdL⟩
        have hTg6 : tg = 6 := hTagEq _ _ _ hcL; subst hTg6
        have ⟨eD, _, _, hGetD⟩ := v2_ctor_obj_cell64 (rt := rt) hcL (k := 1) (by simp) (by simp)
        have ⟨eB, _, _, hGetB⟩ := v2_ctor_obj_cell64 (rt := rt) hcL (k := 2) (by simp) (by simp)
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (Or.inl rfl)]
        by_cases hov : (512#64 : BitVec 64).ult ((sp - 1#64) + 2#64) = true
        · rw [ite_eq_left hov]; exact hQ 2#32 stkArr m hstkL (by decide) hm
        · rw [ite_eq_right hov]
          simp only [v2Obs_lkExprHasOcc, Bool.or_eq_false_iff] at hNoCur
          refine v2Call1_mono (v2Obs_call1_of_has (k := fun d m3 => d = domP ∧ m3 = m) hGet
            (hGetD (by decide) m hLh _ _ ⟨rfl, rfl⟩)) fun d m3 ⟨hd, hm3⟩ => ?_
          cases hd; cases hm3
          exact hPush2 2#32 domP bdP domE bdE (Bool.eq_false_iff.mpr hov)
            (by simp [hCurDef]; omega) hNoCur.1 hNoCur.2 hDomL (TwoZoneReach.step hcurR eD)
            hBdL (TwoZoneReach.step hcurR eB) fun m4 hm4 =>
              v2Obs_call1_of_has hGet (hGetB (by decide) m4
                (lkTwoZoneExt_to_liveHeapInv (by fperm hm4 :
                  (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ (array64 raw _ ⋆ F)) m4)
                  hInv.1.2.2.2.2.2.1) _ _ ⟨rfl, rfl⟩)
      | forallE _ domE bdE _ =>
        rw [hCurDef] at hcurL hNoCur; rcases hcurL with ⟨_, domP, bdP, hcF, _, hDomL, hBdL⟩
        have hTg7 : tg = 7 := hTagEq _ _ _ hcF; subst hTg7
        have ⟨eD, _, _, hGetD⟩ := v2_ctor_obj_cell64 (rt := rt) hcF (k := 1) (by simp) (by simp)
        have ⟨eB, _, _, hGetB⟩ := v2_ctor_obj_cell64 (rt := rt) hcF (k := 2) (by simp) (by simp)
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (Or.inr rfl)]
        by_cases hov : (512#64 : BitVec 64).ult ((sp - 1#64) + 2#64) = true
        · rw [ite_eq_left hov]; exact hQ 2#32 stkArr m hstkL (by decide) hm
        · rw [ite_eq_right hov]
          simp only [v2Obs_lkExprHasOcc, Bool.or_eq_false_iff] at hNoCur
          refine v2Call1_mono (v2Obs_call1_of_has (k := fun d m3 => d = domP ∧ m3 = m) hGet
            (hGetD (by decide) m hLh _ _ ⟨rfl, rfl⟩)) fun d m3 ⟨hd, hm3⟩ => ?_
          cases hd; cases hm3
          exact hPush2 2#32 domP bdP domE bdE (Bool.eq_false_iff.mpr hov)
            (by simp [hCurDef]; omega) hNoCur.1 hNoCur.2 hDomL (TwoZoneReach.step hcurR eD)
            hBdL (TwoZoneReach.step hcurR eB) fun m4 hm4 =>
              v2Obs_call1_of_has hGet (hGetB (by decide) m4
                (lkTwoZoneExt_to_liveHeapInv (by fperm hm4 :
                  (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ (array64 raw _ ⋆ F)) m4)
                  hInv.1.2.2.2.2.2.1) _ _ ⟨rfl, rfl⟩)
      | letE _ tyE valE bdE _ =>
        rw [hCurDef] at hcurL hNoCur; rcases hcurL with ⟨_, tyP, valP, bdP, hcE, _, hTyL, hValL,
          hBdL⟩
        have hTg8 : tg = 8 := hTagEq _ _ _ hcE; subst hTg8
        have ⟨eT, _, _, hGetT⟩ := v2_ctor_obj_cell64 (rt := rt) hcE (k := 1) (by simp) (by simp)
        have ⟨eV, _, _, hGetV⟩ := v2_ctor_obj_cell64 (rt := rt) hcE (k := 2) (by simp) (by simp)
        have ⟨eB, _, _, hGetB⟩ := v2_ctor_obj_cell64 (rt := rt) hcE (k := 3) (by simp) (by simp)
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_left rfl]
        by_cases hov : (512#64 : BitVec 64).ult ((sp - 1#64) + 3#64) = true
        · rw [ite_eq_left hov]; exact hQ 2#32 stkArr m hstkL (by decide) hm
        · rw [ite_eq_right hov]
          simp only [v2Obs_lkExprHasOcc, Bool.or_eq_false_iff] at hNoCur
          have hsp3Le : sp.toNat + 2 ≤ 512 := by
            have h1 := mt BitVec.ult_iff_toNat_lt.mpr hov
            simp only [BitVec.toNat_add, hSubNat, show (3#64 : BitVec 64).toNat = 3 from rfl,
              show (512#64 : BitVec 64).toNat = 512 from rfl] at h1
            omega
          refine v2Call1_mono (v2Obs_call1_of_has (k := fun t m3 => t = tyP ∧ m3 = m) hGet
            (hGetT (by decide) m hLh _ _ ⟨rfl, rfl⟩)) fun t m3 ⟨ht, hm3⟩ => ?_
          cases ht; cases hm3
          obtain ⟨R1, hA1, hA2⟩ := v2Obs_array64_split_idx stkArr raw (sp.toNat - 1) hStkIdx tyP
          refine ⟨curP, _, by rw [hAddr]; have h1 := hm; rw [hA1] at h1; fperm h1, fun m4 hm4 => ?_⟩
          rw [hAddr] at hm4
          let stk1 := stkArr.set (sp.toNat - 1) tyP
          have hm4' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 raw stk1 ⋆ F) m4 := by
            dsimp only [stk1]; rw [hA2]; fperm hm4
          refine v2Call1_mono (v2Obs_call1_of_has (k := fun v m5 => v = valP ∧ m5 = m4) hGet
            (hGetV (by decide) m4 (lkTwoZoneExt_to_liveHeapInv (by fperm hm4' :
              (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ (array64 raw stk1 ⋆ F)) m4)
              hInv.1.2.2.2.2.2.1) _ _ ⟨rfl, rfl⟩)) fun v m5 ⟨hv, hm5⟩ => ?_
          cases hv; cases hm5
          have hStkIdx2 : sp.toNat < stk1.length := by simp [stk1, hstkL]; omega
          have hAddr2 : raw + ((sp - 1#64) + 1#64) * 8#64 = raw + BitVec.ofNat 64 (sp.toNat * 8) :=
            by
            rw [ra_bv64_mul8, BitVec.toNat_add, hSubNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega), show sp.toNat - 1 + 1 = sp.toNat by omega]
          obtain ⟨R2, hB1, hB2⟩ := v2Obs_array64_split_idx stk1 raw sp.toNat hStkIdx2 valP
          refine ⟨stk1[sp.toNat]'hStkIdx2, _,
            by rw [hAddr2]; have h1 := hm4'; rw [hB1] at h1; fperm h1, fun m6 hm6 => ?_⟩
          rw [hAddr2] at hm6
          let stk2 := stk1.set sp.toNat valP
          have hm6' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 raw stk2 ⋆ F) m6 := by
            dsimp only [stk2]; rw [hB2]; fperm hm6
          refine v2Call1_mono (v2Obs_call1_of_has (k := fun b m7 => b = bdP ∧ m7 = m6) hGet
            (hGetB (by decide) m6 (lkTwoZoneExt_to_liveHeapInv (by fperm hm6' :
              (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ (array64 raw stk2 ⋆ F)) m6)
              hInv.1.2.2.2.2.2.1) _ _ ⟨rfl, rfl⟩)) fun b m7 ⟨hb, hm7⟩ => ?_
          cases hb; cases hm7
          have hStkIdx3 : sp.toNat + 1 < stk2.length := by simp [stk2, stk1, hstkL]; omega
          have hAddr3 : raw + ((sp - 1#64) + 2#64) * 8#64 = raw + BitVec.ofNat 64 ((sp.toNat + 1) *
            8) := by
            rw [ra_bv64_mul8, BitVec.toNat_add, hSubNat, show (2#64 : BitVec 64).toNat = 2 from rfl,
              Nat.mod_eq_of_lt (by omega), show sp.toNat - 1 + 2 = sp.toNat + 1 by omega]
          obtain ⟨R3, hC1, hC2⟩ := v2Obs_array64_split_idx stk2 raw (sp.toNat + 1) hStkIdx3 bdP
          refine ⟨stk2[sp.toNat + 1]'hStkIdx3, _,
            by rw [hAddr3]; have h1 := hm6'; rw [hC1] at h1; fperm h1, fun m8 hm8 => ?_⟩
          rw [hAddr3] at hm8
          let stk3 := stk2.set (sp.toNat + 1) bdP
          have hm8' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 raw stk3 ⋆ F) m8 := by
            dsimp only [stk3]; rw [hC2]; fperm hm8
          have hsp3 : ((sp - 1#64) + 3#64).toNat = sp.toNat + 2 := by
            rw [BitVec.toNat_add, hSubNat, show (3#64 : BitVec 64).toNat = 3 from rfl,
              Nat.mod_eq_of_lt (by omega)]; omega
          refine ih ((sp - 1#64) + 3#64) stk3 (((esInit ++ [tyE]) ++ [valE]) ++ [bdE]) m8 Q
            (by rw [ra_hasOcc_foldApp, ra_hasOcc_foldApp, ra_hasOcc_foldApp]
                rw [hCurDef] at hFoldSplit; simp at hFoldSplit; omega)
            (by simp [stk3, stk2, stk1, hstkL]) (by simp [hsp3, hInitLen]; omega) (by omega)
            (fun e he => by
              rcases List.mem_append.mp he with h1 | h2
              · rcases List.mem_append.mp h1 with h1a | h1b
                · rcases List.mem_append.mp h1a with h1aa | h1ab
                  · exact hNoInit e h1aa
                  · rw [List.mem_singleton.mp h1ab]; exact hNoCur.1.1
                · rw [List.mem_singleton.mp h1b]; exact hNoCur.1.2
              · rw [List.mem_singleton.mp h2]; exact hNoCur.2)
            (fun i hi hl => by
              by_cases hi3 : i = sp.toNat + 1
              · subst hi3
                rw [List.getElem_append_right (by simp [hInitLen]; omega)]
                have hz : sp.toNat + 1 - ((esInit ++ [tyE]) ++ [valE]).length = 0 := by
                  simp [hInitLen]; omega
                simp only [hz, List.getElem_cons_zero, stk3, List.getElem_set_self]
                exact ⟨hBdL, TwoZoneReach.step hcurR eB⟩
              · rw [List.getElem_append_left (by simp [hInitLen] at hi ⊢; omega)]
                simp only [stk3, List.getElem_set_ne (Ne.symm hi3)]
                by_cases hi2 : i = sp.toNat
                · subst hi2
                  rw [List.getElem_append_right (by simp [hInitLen]; omega)]
                  have hz : sp.toNat - (esInit ++ [tyE]).length = 0 := by simp [hInitLen]; omega
                  simp only [hz, List.getElem_cons_zero, stk2, List.getElem_set_self]
                  exact ⟨hValL, TwoZoneReach.step hcurR eV⟩
                · rw [List.getElem_append_left (by simp [hInitLen] at hi ⊢; omega)]
                  simp only [stk2, List.getElem_set_ne (Ne.symm hi2)]
                  by_cases hi1 : i = sp.toNat - 1
                  · subst hi1
                    rw [List.getElem_append_right (by omega : esInit.length ≤ sp.toNat - 1)]
                    simp only [hInitLen, Nat.sub_self, List.getElem_cons_zero, stk1,
                      List.getElem_set_self]
                    exact ⟨hTyL, TwoZoneReach.step hcurR eT⟩
                  · rw [List.getElem_append_left (by simp [hInitLen] at hi ⊢; omega)]
                    simp only [stk1, List.getElem_set_ne (Ne.symm hi1)]
                    exact hInitLive i (by simp [hInitLen] at hi ⊢; omega) _) hm8' hQ
      | mdata _ inE =>
        rw [hCurDef] at hcurL hNoCur; rcases hcurL with ⟨_, inP, hcM, _, hInL⟩
        have hTg10 : tg = 10 := hTagEq _ _ _ hcM; subst hTg10
        have ⟨eIn, _, _, hGetIn⟩ := v2_ctor_obj_cell64 (rt := rt) hcM (k := 1) (by simp) (by simp)
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_left rfl]
        have hovF : ¬ ((512#64 : BitVec 64).ult ((sp - 1#64) + 1#64) = true) := by
          have h1 : ((sp - 1#64) + 1#64).toNat = sp.toNat := by
            rw [BitVec.toNat_add, hSubNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]; omega
          simp only [BitVec.ult, decide_eq_true_eq, h1,
            show (512#64 : BitVec 64).toNat = 512 from rfl]; omega
        rw [ite_eq_right hovF]
        refine v2Call1_mono (v2Obs_call1_of_has (k := fun ch m3 => ch = inP ∧ m3 = m) hGet
          (hGetIn (by decide) m hLh _ _ ⟨rfl, rfl⟩)) fun ch m3 ⟨hch, hm3⟩ => ?_
        cases hch; cases hm3
        exact hPush1 inP inE (by simp [hCurDef]; omega) hNoCur hInL (TwoZoneReach.step hcurR eIn)
      | proj _ _ inE =>
        rw [hCurDef] at hcurL hNoCur; rcases hcurL with ⟨_, _, inP, hcP, _, _, hInL⟩
        have hTg11 : tg = 11 := hTagEq _ _ _ hcP; subst hTg11
        have ⟨eIn, _, _, hGetIn⟩ := v2_ctor_obj_cell64 (rt := rt) hcP (k := 2) (by simp) (by simp)
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
        have hovF : ¬ ((512#64 : BitVec 64).ult ((sp - 1#64) + 1#64) = true) := by
          have h1 : ((sp - 1#64) + 1#64).toNat = sp.toNat := by
            rw [BitVec.toNat_add, hSubNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]; omega
          simp only [BitVec.ult, decide_eq_true_eq, h1,
            show (512#64 : BitVec 64).toNat = 512 from rfl]; omega
        rw [ite_eq_right hovF]
        refine v2Call1_mono (v2Obs_call1_of_has (k := fun ch m3 => ch = inP ∧ m3 = m) hGet
          (hGetIn (by decide) m hLh _ _ ⟨rfl, rfl⟩)) fun ch m3 ⟨hch, hm3⟩ => ?_
        cases hch; cases hm3
        exact hPush1 inP inE (by simp [hCurDef]; omega) hNoCur hInL (TwoZoneReach.step hcurR eIn)
    · rw [ite_eq_right hgt]
      exact hQ 0#32 stkArr m hstkL (by decide) hm

public section

/-- Compiled `lk_v2_ind_has_occ` converse: whenever `v2Obs_lkExprHasOcc indNm eE = false`,
`lk_v2_ind_has_occ` never returns `1#32` (`res = 0#32 ∨ res = 2#32`)! -/
theorem v2Obs_hasOcc_noOcc_ne1 {Γc : Env} {rt pool indName e : BitVec 64}
    {H : LkHeapMap} {ext : AllocMap} {R : Bag} {indNm : LkName} {eE : LkExpr}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hCal : V2IndObsPosHelperCallees Γc)
    (hInv : v2HeapInv H R) (hFr : LkExtFramed ext F)
    (hIndNm : LiveNameIn H indName indNm) (hIndNmR : HeapReach H (rcSupp R) indName)
    (he : LiveExprIn H e eE) (heR : HeapReach H (rcSupp R) e)
    (hNoOcc : v2Obs_lkExprHasOcc indNm eE = false)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) :
    v2Call1 Γc "lk_v2_ind_has_occ" [i64, i64, i64, i64] i32 (rt, pool, indName, e, ())
      (fun res m' => (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m' ∧
        (res = 0#32 ∨ res = 2#32)) m := by
  obtain ⟨hMono, hConj, hHasSpec, hHasSafe, _, _, hIsSc, hTag, hGet, hNameEq, _, hMal, hFree⟩ :=
    hCal
  have hSafe : Γc "lk_v2_ind_has_occ" [i64, i64, i64, i64] [i32] (rt, pool, indName, e, ()) m
      (fun r m' => (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m' ∧
        (r.1 = 0#32 ∨ r.1 = 1#32 ∨ r.1 = 2#32)) (fun _ _ _ _ => False) :=
    hHasSafe (rt, pool, indName, e, ()) m _ _
      ⟨H, ext, R, indNm, eE, F, hInv, hFr, hIndNm, hIndNmR, he, heR, hm,
       fun res m' hres hm' => ⟨hm', hres⟩⟩
  have hSem : Γc "lk_v2_ind_has_occ" [i64, i64, i64, i64] [i32] (rt, pool, indName, e, ()) m
      (fun r _ => r.1 ≠ 1#32) (fun _ _ _ _ => False) := by
    refine hHasSpec (rt, pool, indName, e, ()) m _ _ ?_
    obtain ⟨heNe, heNs, _, _, _, _⟩ := v2Obs_liveExpr_ctor_s1 he
    dsimp only [v2IndHasOccSpec]; rw [ite_eq_right heNe]
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun sc m1 => sc = 0#32 ∧ m1 = m) hIsSc
      (by dsimp only [lkIsScalarSpec]; rw [heNs]; exact ⟨rfl, rfl⟩)) fun sc m1 ⟨hsc, hm1⟩ => ?_
    cases hsc; cases hm1; rw [ite_eq_right (by decide)]
    refine ⟨_, hMal (rt, 4096#64, ()) m _ _
      (UnivTcCicEnvWpZoneEx.lkTwoZoneExt_malloc_buf hm fun raw m2 hres => ?_), fun _ _ h => h⟩
    rcases hres with ⟨rfl, _⟩ |
        ⟨cap, hrawNe, _, hcapGe, _, _, _, hfit, hextNone, _, hm2⟩
    · dsimp only; rw [ite_eq_left rfl]; decide
    · dsimp only; rw [ite_eq_right hrawNe]
      have hcap4096 : 4096 ≤ cap := by simpa using hcapGe
      rw [region_split_at (p := raw) (a := 4096) (b := cap) hcap4096 (by omega)] at hm2
      obtain ⟨mArr, mRest, hu, hd, hmArr, hmRest⟩ := sep_iff.mp
        (by fperm hm2 : (region raw 4096 ⋆ _) m2)
      obtain ⟨stk0, hstk0L, hstk0⟩ := region_to_array64 512 (by decide) hmArr
      have hm2' : (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext raw cap) ⋆
          array64 raw stk0 ⋆ (region (raw + 4096#64) (cap - 4096) ⋆ F)) m2 := by
        have h0 := sep_iff.mpr ⟨mArr, mRest, hu, hd, hstk0, hmRest⟩; fperm h0
      obtain ⟨R0, hSp1, hSp2⟩ := v2Obs_array64_split_idx stk0 raw 0 (by omega) e
      have hRaw0 : raw + BitVec.ofNat 64 (0 * 8) = raw := by simp
      refine ⟨stk0[0]'(by omega), _, by
        have h1 := hm2'; rw [hSp1, hRaw0] at h1; fperm h1, fun m3 hm3 => ?_⟩
      let stk1 := stk0.set 0 e
      have hm3' : (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext raw cap) ⋆
          array64 raw stk1 ⋆ (region (raw + 4096#64) (cap - 4096) ⋆ F)) m3 := by
        dsimp only [stk1]; rw [hSp2, hRaw0]; fperm hm3
      refine ⟨sizeOf eE, ra_hasOcc_noOcc_loop hIsSc hTag hGet hNameEq hInv hIndNm hIndNmR
        (sizeOf eE) 1#64 stk1 [eE] m3 _ (by simp) (by simp [stk1, hstk0L]) rfl (by decide)
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact hNoOcc)
        (fun i hi hl => by
          have hi0 : i = 0 := by simp at hi; exact hi
          subst hi0; simp [stk1]; exact ⟨he, heR⟩) hm3'
        fun res stk' m4 hstk'L hne1 hm4 => ?_⟩
      have hreg' : (region raw 4096 ⋆ (LkTwoZoneExtInv rt H LkPersistMap.empty
          (AllocMap.insert ext raw cap) ⋆ region (raw + 4096#64) (cap - 4096) ⋆ F)) m4 :=
        sep_mono (fun _ h => by
          have h1 := array64_to_region (by omega) h
          rwa [show 8 * stk'.length = 4096 by omega] at h1)
          (by fperm hm4 : (array64 raw stk' ⋆ _) m4)
      have hm4Full : (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext raw cap) ⋆
          region raw cap ⋆ F) m4 := by
        rw [region_split_at (p := raw) (a := 4096) (b := cap) hcap4096 (by omega)]
        fperm hreg'
      exact ⟨_, hFree (rt, raw, ()) m4 _ _
        (UnivTcCicEnvWpZoneEx.lkTwoZoneExt_free_buf (ext := AllocMap.insert ext raw cap)
          hrawNe (show 0 < cap by omega) (by simp [AllocMap.insert])
          (by rw [AllocMap.erase_insert_of_none hextNone]; exact hFr)
          (by fperm hm4Full) fun m5 _ => hne1), fun _ _ h => h⟩
  exact ⟨_, hMono _ _ _ _ _ _ _ _
    (fun _ _ ⟨⟨hm', h3⟩, hne1⟩ => ⟨hm', h3.elim Or.inl (fun h => h.elim (fun h1 =>
      absurd h1 hne1) Or.inr)⟩)
    (hConj hSafe hSem), fun _ _ h => h⟩

private theorem ra_validApp_unwind {Γc : Env}
    {st rt pool nparams indName indConst nindices : BitVec 64}
    {params : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap} {R : Bag}
    {lps : List LkName} {indNm : LkName} {F : Mem 64 → Prop}
    (hIsSc : Γc.Has "lk_is_scalar" lkIsScalarSpec)
    (hTag : Γc.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec)
    (hInv : v2HeapInv H R) :
    ∀ (revAs : List LkExpr) (curP cnt : BitVec 64) (taC : List (BitVec 64))
      (seenRev : List LkExpr) (mC : Mem 64)
      (onDone : BitVec 64 → BitVec 64 → Mem 64 → Prop) (onFail : Mem 64 → Prop),
      taC.length = 32 → cnt.toNat = seenRev.length → cnt.toNat + revAs.length ≤ 32 →
      LiveExprIn H curP (v2Obs_lkMkAppN (.const indNm (lps.map LkLevel.param)) revAs.reverse) →
      HeapReach H (rcSupp R) curP →
      (∀ i (hi : i < seenRev.length) (hl : i < taC.length),
        LiveExprIn H (taC[i]'hl) (seenRev[i]'hi) ∧ HeapReach H (rcSupp R) (taC[i]'hl)) →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
        cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
        cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
        array64 (st + 272#64) params ⋆ array64 (st + 2096#64) taC ⋆ F) mC →
      (∀ (headP cnt' : BitVec 64) (ta' : List (BitVec 64)) (m' : Mem 64),
        ta'.length = 32 → cnt'.toNat = (seenRev ++ revAs).length →
        LiveExprIn H headP (.const indNm (lps.map LkLevel.param)) →
        HeapReach H (rcSupp R) headP →
        (∀ i (hi : i < (seenRev ++ revAs).length) (hl : i < ta'.length),
          LiveExprIn H (ta'[i]'hl) ((seenRev ++ revAs)[i]'hi) ∧
          HeapReach H (rcSupp R) (ta'[i]'hl)) →
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
          cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
          cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
          array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta' ⋆ F) m' →
        onDone headP cnt' m') →
      v2IndValidAppUnwind Γc st onDone onFail revAs.length curP cnt mC := by
  have hSnoc : ∀ (f : LkExpr) (xs : List LkExpr) (x : LkExpr),
      v2Obs_lkMkAppN f (xs ++ [x]) = .app (v2Obs_lkMkAppN f xs) x := by
    intro f xs x; induction xs generalizing f with
    | nil => rfl
    | cons a as ih => exact ih (.app f a)
  intro revAs; induction revAs with
  | nil =>
    intro curP cnt taC seenRev mC onDone _ htaCL hcntEq _ hcurL hcurR hLive hmC hDone
    unfold v2IndValidAppUnwind
    rcases hcurL with ⟨nmP, lvP, hcC, hnmL, hlvL⟩
    have hLh := lkTwoZoneExt_to_liveHeapInv (by fperm hmC :
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ _) mC) hInv.1.2.2.2.2.2.1
    obtain ⟨hdr, _, htgEq, _, _, hmHdr⟩ := liveCtor_sep hLh hcC
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun sc m1 => sc = 0#32 ∧ m1 = mC) hIsSc
      (by dsimp only [lkIsScalarSpec]; rw [hcC.2.1]; exact ⟨rfl, rfl⟩)) fun sc m1 ⟨hsc, hm1⟩ => ?_
    cases hsc; cases hm1; rw [ite_eq_right (by decide)]
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun tag m2 => tag = 4#32 ∧ m2 = mC) hTag
      (by dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hcC.2.1]; decide)]
          refine ⟨hdr, _, by fperm hmHdr, ?_, rfl⟩
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, htgEq]))
      fun tag m2 ⟨htag, hm2⟩ => ?_
    cases htag; cases hm2
    exact ⟨by decide, hDone curP cnt taC mC htaCL (by simpa using hcntEq)
      ⟨nmP, lvP, hcC, hnmL, hlvL⟩ hcurR (by simpa using hLive) hmC⟩
  | cons a rest ih =>
    intro curP cnt taC seenRev mC onDone onFail htaCL hcntEq hcntBd hcurL hcurR hLive hmC hDone
    rw [List.reverse_cons, hSnoc] at hcurL
    rcases hcurL with ⟨fP, aP, hcA, hfL, haL⟩
    have hLh := lkTwoZoneExt_to_liveHeapInv (by fperm hmC :
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ _) mC) hInv.1.2.2.2.2.2.1
    obtain ⟨hdr, _, htgEq, _, _, hmHdr⟩ := liveCtor_sep hLh hcA
    have ⟨eF, _, _, hGetF⟩ := v2_ctor_obj_cell64 (rt := rt) hcA (k := 0) (by simp) (by simp)
    have ⟨eA, _, _, hGetA⟩ := v2_ctor_obj_cell64 (rt := rt) hcA (k := 1) (by simp) (by simp)
    dsimp only [List.length_cons]; unfold v2IndValidAppUnwind
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun sc m1 => sc = 0#32 ∧ m1 = mC) hIsSc
      (by dsimp only [lkIsScalarSpec]; rw [hcA.2.1]; exact ⟨rfl, rfl⟩)) fun sc m1 ⟨hsc, hm1⟩ => ?_
    cases hsc; cases hm1; rw [ite_eq_right (by decide)]
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun tag m2 => tag = 5#32 ∧ m2 = mC) hTag
      (by dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hcA.2.1]; decide)]
          refine ⟨hdr, _, by fperm hmHdr, ?_, rfl⟩
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, htgEq]))
      fun tag m2 ⟨htag, hm2⟩ => ?_
    cases htag; cases hm2; rw [ite_eq_right (by decide)]
    simp only [List.length_cons] at hcntBd
    have hlt32 : cnt.ult 32#64 = true := by simp [BitVec.ult]; omega
    rw [ite_eq_right (Classical.not_not.mpr hlt32)]
    have htaLt : cnt.toNat < taC.length := by omega
    have hAddr : st + 2096#64 + cnt * 8#64 = st + 2096#64 + BitVec.ofNat 64 (cnt.toNat * 8) :=
      congrArg (st + 2096#64 + ·) (ra_bv64_mul8 cnt)
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun arg m3 => arg = aP ∧ m3 = mC) hGet
      (hGetA (by decide) mC hLh _ _ ⟨rfl, rfl⟩)) fun arg m3 ⟨harg, hm3⟩ => ?_
    cases harg; cases hm3
    obtain ⟨Rta, hA1, hA2⟩ := v2Obs_array64_split_idx taC (st + 2096#64) cnt.toNat htaLt aP
    refine ⟨taC[cnt.toNat]'htaLt, _, by rw [hAddr]; have h1 := hmC; rw [hA1] at h1; fperm h1,
      fun m4 hm4 => ?_⟩
    rw [hAddr] at hm4
    let ta1 := taC.set cnt.toNat aP
    have hm4' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
        cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
        cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
        array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta1 ⋆ F) m4 := by
      dsimp only [ta1]; rw [hA2]; fperm hm4
    have hLh4 := lkTwoZoneExt_to_liveHeapInv (by fperm hm4' :
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ _) m4) hInv.1.2.2.2.2.2.1
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun fn m5 => fn = fP ∧ m5 = m4) hGet
      (hGetF (by decide) m4 hLh4 _ _ ⟨rfl, rfl⟩)) fun fn m5 ⟨hfn, hm5⟩ => ?_
    cases hfn; cases hm5
    have hCnt1 : (cnt + 1#64).toNat = cnt.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    refine ih fP (cnt + 1#64) ta1 (seenRev ++ [a]) m4 onDone onFail (by simp [ta1, htaCL])
      (by simp [hCnt1, hcntEq]) (by simp at hcntBd ⊢; omega) hfL (TwoZoneReach.step hcurR eF)
      (fun i hi hl => by
        by_cases hiC : i = cnt.toNat
        · subst hiC
          rw [List.getElem_append_right (by omega : seenRev.length ≤ cnt.toNat)]
          have hz : cnt.toNat - seenRev.length = 0 := by omega
          simp only [hz, List.getElem_cons_zero, ta1, List.getElem_set_self]
          exact ⟨haL, TwoZoneReach.step hcurR eA⟩
        · have hi0 : i < seenRev.length := by simp at hi; omega
          rw [List.getElem_append_left hi0]
          simp only [ta1, List.getElem_set_ne (Ne.symm hiC)]
          exact hLive i hi0 _)
      hm4' (fun headP cnt' ta' m' hta'L hcnt'Eq hhdL hhdR hLive' hm' =>
        hDone headP cnt' ta' m' hta'L (by simpa [List.append_assoc] using hcnt'Eq) hhdL hhdR
          (by simpa [List.append_assoc] using hLive') hm')

private theorem ra_validApp_rev
    {st rt pool nparams indName indConst nindices : BitVec 64}
    {params : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap} {R : Bag}
    {F : Mem 64 → Prop} :
    ∀ (k : Nat) (lo hi : BitVec 64) (taC : List (BitVec 64)) (esC : List LkExpr)
      (mC : Mem 64) (Q' : Mem 64 → Prop),
      lo.toNat ≤ hi.toNat → hi.toNat ≤ esC.length → esC.length ≤ 32 → taC.length = 32 →
      hi.toNat - lo.toNat ≤ 2 * k + 1 →
      (∀ i (hiE : i < esC.length) (hl : i < taC.length),
        LiveExprIn H (taC[i]'hl) (esC[i]'hiE) ∧ HeapReach H (rcSupp R) (taC[i]'hl)) →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 (st + 2096#64) taC ⋆
        (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
         cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
         cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) params ⋆ F)) mC →
      (∀ (ta' : List (BitVec 64)) (es' : List LkExpr) (m' : Mem 64),
        ta'.length = 32 → es'.length = esC.length →
        (∀ i (h1 : i < esC.length) (h2 : i < es'.length),
          es'[i]'h2 =
            if lo.toNat ≤ i ∧ i < hi.toNat then
              esC.getD (lo.toNat + hi.toNat - 1 - i) (.bvar 0)
            else esC[i]'h1) →
        (∀ i (hiE : i < es'.length) (hl : i < ta'.length),
          LiveExprIn H (ta'[i]'hl) (es'[i]'hiE) ∧ HeapReach H (rcSupp R) (ta'[i]'hl)) →
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 (st + 2096#64) ta' ⋆
          (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
           cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
           cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) params ⋆ F)) m' →
        Q' m') →
      v2IndValidAppRev st Q' k lo hi mC := by
  intro k; induction k with
  | zero =>
    intro lo hi taC esC mC Q' hle hhi hes htaCL hbd hLive hmC hQ'
    have hNotLt : ¬ ((lo + 1#64).ult hi = true) := by
      have hlo1 : (lo + 1#64).toNat = lo.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      simp only [BitVec.ult, decide_eq_true_eq, hlo1]; omega
    refine ⟨hNotLt, hQ' taC esC mC htaCL rfl (fun i h1 _ => ?_) hLive hmC⟩
    by_cases hIn : lo.toNat ≤ i ∧ i < hi.toNat
    · rw [ite_eq_left hIn, ra_list_getD_eq (by omega)]; congr 1; omega
    · rw [ite_eq_right hIn]
  | succ k ih =>
    intro lo hi taC esC mC Q' hle hhi hes htaCL hbd hLive hmC hQ'
    unfold v2IndValidAppRev
    by_cases hlt : (lo + 1#64).ult hi = true
    · rw [ite_eq_left hlt]
      have hlo1 : (lo + 1#64).toNat = lo.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hSpan : lo.toNat + 1 < hi.toNat := by
        simp only [BitVec.ult, decide_eq_true_eq] at hlt; omega
      have hHi1 : (hi - 1#64).toNat = hi.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]; rfl
      have hloLt : lo.toNat < taC.length := by omega
      have hhiLt : hi.toNat - 1 < taC.length := by omega
      have hAddrLo : st + 2096#64 + lo * 8#64 = st + 2096#64 + BitVec.ofNat 64 (lo.toNat * 8) :=
        congrArg (st + 2096#64 + ·) (ra_bv64_mul8 lo)
      have hAddrHi : st + 2096#64 + (hi - 1#64) * 8#64 =
          st + 2096#64 + BitVec.ofNat 64 ((hi.toNat - 1) * 8) := by
        rw [← hHi1]; exact congrArg (st + 2096#64 + ·) (ra_bv64_mul8 (hi - 1#64))
      let sw := taC[lo.toNat]'hloLt; let hv := taC[hi.toNat - 1]'hhiLt
      obtain ⟨Rlo, hLo1, hLo2⟩ := v2Obs_array64_split_idx taC (st + 2096#64) lo.toNat hloLt hv
      obtain ⟨Rhi0, hHi0, _⟩ :=
        v2Obs_array64_split_idx taC (st + 2096#64) (hi.toNat - 1) hhiLt sw
      let Fout := cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
        cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
        cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) params ⋆ F
      have hmLo : (cell64 (st + 2096#64 + lo * 8#64) sw ⋆
          (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ Rlo ⋆ Fout)) mC := by
        rw [hAddrLo]; have h1 := hmC; rw [hLo1] at h1; dsimp only [Fout]; fperm h1
      have hmHi0 : (cell64 (st + 2096#64 + (hi - 1#64) * 8#64) hv ⋆
          (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ Rhi0 ⋆ Fout)) mC := by
        rw [hAddrHi]; have h1 := hmC; rw [hHi0] at h1; dsimp only [Fout]; fperm h1
      refine ⟨sw, _, hmLo, ⟨hv, _, hmHi0, ⟨sw, _, hmLo, fun m1 hm1 => ?_⟩⟩⟩
      rw [hAddrLo] at hm1
      let ta1 := taC.set lo.toNat hv
      have hm1' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 (st + 2096#64) ta1 ⋆ Fout)
          m1 := by
        dsimp only [ta1]; rw [hLo2]; fperm hm1
      have hhiLt1 : hi.toNat - 1 < ta1.length := by simp [ta1, htaCL]; omega
      obtain ⟨Rhi1, hHi1a, hHi1b⟩ :=
        v2Obs_array64_split_idx ta1 (st + 2096#64) (hi.toNat - 1) hhiLt1 sw
      refine ⟨ta1[hi.toNat - 1]'hhiLt1, _,
        by rw [hAddrHi]; have h1 := hm1'; rw [hHi1a] at h1; fperm h1, fun m2 hm2 => ?_⟩
      rw [hAddrHi] at hm2
      let ta2 := ta1.set (hi.toNat - 1) sw
      have hm2' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 (st + 2096#64) ta2 ⋆ Fout)
          m2 := by
        dsimp only [ta2]; rw [hHi1b]; fperm hm2
      let es1 := (esC.set lo.toNat (esC[hi.toNat - 1]'(by omega))).set (hi.toNat - 1)
        (esC[lo.toNat]'(by omega))
      have hes1L : es1.length = esC.length := by simp [es1]
      refine ih (lo + 1#64) (hi - 1#64) ta2 es1 m2 Q' (by omega) (by omega) (by omega)
        (by simp [ta2, ta1, htaCL]) (by omega)
        (fun i hiE hl => by
          by_cases h1 : i = hi.toNat - 1
          · subst h1; simp only [ta2, ta1, es1, List.getElem_set_self]
            exact hLive lo.toNat (by omega) hloLt
          · by_cases h2 : i = lo.toNat
            · subst h2
              simp only [ta2, ta1, es1, List.getElem_set_ne (Ne.symm h1), List.getElem_set_self]
              exact hLive (hi.toNat - 1) (by omega) hhiLt
            · simp only [ta2, ta1, es1, List.getElem_set_ne (Ne.symm h1),
                List.getElem_set_ne (Ne.symm h2)]
              exact hLive i _ _)
        hm2' fun ta' es' m' hta'L hes'L hMap hLive' hm' =>
        hQ' ta' es' m' hta'L (hes'L.trans hes1L) (fun i h1 h2 => ?_) hLive' hm'
      have hM := hMap i (hes1L.symm ▸ h1) h2
      by_cases hIn : lo.toNat ≤ i ∧ i < hi.toNat
      · rw [ite_eq_left hIn, ra_list_getD_eq (by omega)]
        by_cases hInner : (lo + 1#64).toNat ≤ i ∧ i < (hi - 1#64).toNat
        · rw [ite_eq_left hInner, ra_list_getD_eq (by omega)] at hM; rw [hM]
          have hIdx : (lo + 1#64).toNat + (hi - 1#64).toNat - 1 - i =
              lo.toNat + hi.toNat - 1 - i := by omega
          simp only [es1, hIdx,
            List.getElem_set_ne (by omega : hi.toNat - 1 ≠ lo.toNat + hi.toNat - 1 - i),
            List.getElem_set_ne (by omega : lo.toNat ≠ lo.toNat + hi.toNat - 1 - i)]
        · rw [ite_eq_right hInner] at hM; rw [hM]
          by_cases hiLo : i = lo.toNat
          · subst hiLo
            have hEq : lo.toNat + hi.toNat - 1 - lo.toNat = hi.toNat - 1 := by omega
            simp only [es1, hEq, List.getElem_set_ne (by omega : hi.toNat - 1 ≠ lo.toNat),
              List.getElem_set_self]
          · have hiHi : i = hi.toNat - 1 := by omega
            subst hiHi
            have hEq : lo.toNat + hi.toNat - 1 - (hi.toNat - 1) = lo.toNat := by omega
            simp only [es1, hEq, List.getElem_set_self]
      · rw [ite_eq_right hIn]
        rw [ite_eq_right (by omega : ¬ ((lo + 1#64).toNat ≤ i ∧ i < (hi - 1#64).toNat))] at hM
        rw [hM]
        simp only [es1, List.getElem_set_ne (by omega : hi.toNat - 1 ≠ i),
          List.getElem_set_ne (by omega : lo.toNat ≠ i)]
    · rw [ite_eq_right hlt]
      have hSpan : hi.toNat ≤ lo.toNat + 1 := by
        have hlo1 : (lo + 1#64).toNat = lo.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        simp only [BitVec.ult, decide_eq_true_eq, hlo1] at hlt; omega
      refine hQ' taC esC mC htaCL rfl (fun i h1 _ => ?_) hLive hmC
      by_cases hIn : lo.toNat ≤ i ∧ i < hi.toNat
      · rw [ite_eq_left hIn, ra_list_getD_eq (by omega)]; congr 1; omega
      · rw [ite_eq_right hIn]

/-- Compiled `lk_v2_ind_is_valid_app` converse: when
`tE = v2Obs_lkMkAppN (.const indNm (lps.map .param))`
(parFids.map .fvar ++ idxEs)` with `idxEs.length = nindices.toNat` and `∀ ie ∈ idxEs,
v2Obs_lkExprHasOcc indNm ie = false`, `lk_v2_ind_is_valid_app(st, t, 0)` NEVER returns `0#32`
(`res = 1#32 ∨ res = 2#32`)! -/
theorem v2Obs_validApp_of_valid_ne0 {Γc : Env}
    {st rt pool nparams indName indConst nindices t : BitVec 64}
    {params ta : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap} {R : Bag}
    {lps parFids : List LkName} {indNm : LkName} {idxEs : List LkExpr}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hCal : V2IndObsPosHelperCallees Γc)
    (hEqvH : Γc.Has "lk_expr_eqv" lkExprEqvHeapSpec)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hParLen : params.length = 16) (htaL : ta.length = 32)
    (hFidsLen : parFids.length = nparams.toNat) (hIdxLen : idxEs.length = nindices.toNat)
    (hNoOcc : ∀ ie ∈ idxEs, v2Obs_lkExprHasOcc indNm ie = false)
    (hInv : v2HeapInv H R)
    (htL : LiveExprIn H t (v2Obs_lkMkAppN (.const indNm (lps.map LkLevel.param))
      (parFids.map LkExpr.fvar ++ idxEs)))
    (htR : HeapReach H (rcSupp R) t)
    (hIcL : LiveExprIn H indConst (.const indNm (lps.map LkLevel.param)))
    (hIcR : HeapReach H (rcSupp R) indConst)
    (hIndNm : LiveNameIn H indName indNm) (hIndNmR : HeapReach H (rcSupp R) indName)
    (hParLive : ∀ k (hk : k < nparams.toNat) (hl : k < params.length),
      LiveExprIn H (params[k]'hl) (.fvar (parFids[k]'(by omega))) ∧
      HeapReach H (rcSupp R) (params[k]'hl))
    (hFrOf : ∀ ta' : List (BitVec 64), ta'.length = 32 →
      LkExtFramed ext (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
        cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
        cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) params ⋆
        array64 (st + 2096#64) ta' ⋆ F))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
      cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
      cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
      array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta ⋆ F) m) :
    v2Call1 Γc "lk_v2_ind_is_valid_app" [i64, i64, i64] i32 (st, t, 0#64, ())
      (fun res m' =>
        (∃ ta', ta'.length = 32 ∧
          (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
            cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
            cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
            array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta' ⋆ F) m') ∧
        (res = 1#32 ∨ res = 2#32)) m := by
  have hCal' := hCal
  obtain ⟨hMono, hConj, _, _, hVaSpec, hVaSafe, hIsSc, hTag, hGet, _, _, _, _⟩ := hCal'
  let argsAll := parFids.map LkExpr.fvar ++ idxEs
  let tE := v2Obs_lkMkAppN (.const indNm (lps.map LkLevel.param)) argsAll
  have hArgsLen : argsAll.length = nparams.toNat + nindices.toNat := by
    simp [argsAll, hFidsLen, hIdxLen]
  have hSafe : Γc "lk_v2_ind_is_valid_app" [i64, i64, i64] [i32] (st, t, 0#64, ()) m
      (fun r m' => (∃ ta', ta'.length = 32 ∧
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
          cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
          cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
          array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta' ⋆ F) m') ∧
        (r.1 = 0#32 ∨ r.1 = 1#32 ∨ r.1 = 2#32)) (fun _ _ _ _ => False) :=
    hVaSafe (st, t, 0#64, ()) m _ _
      ⟨rt, pool, nparams, indName, indConst, nindices, params, ta, [], H, ext, R, tE,
       .const indNm (lps.map LkLevel.param), indNm, F,
       hnpLe, hniLe, hParLen, htaL, fun h => absurd rfl h,
       hInv, htL, htR, hIcL, hIcR, hIndNm, hIndNmR,
       fun k hk hl => ⟨_, (hParLive k hk hl).1, (hParLive k hk hl).2⟩,
       by simp only [↓reduceIte]; exact fun q c hq mx hmx => hFrOf ta htaL q c hq mx (by fperm hmx),
       by simp only [↓reduceIte]; fperm hm,
       fun res ta' _ m' hres hta'L _ _ hm' =>
         ⟨⟨ta', hta'L, by simp only [↓reduceIte] at hm'; fperm hm'⟩, hres⟩⟩
  have hSem : Γc "lk_v2_ind_is_valid_app" [i64, i64, i64] [i32] (st, t, 0#64, ()) m
      (fun r _ => r.1 ≠ 0#32) (fun _ _ _ _ => False) := by
    refine hVaSpec (st, t, 0#64, ()) m _ _ ?_
    dsimp only [v2IndIsValidAppSpec]
    refine ⟨nparams, _, by fperm hm, ⟨nindices, _, by fperm hm, ⟨argsAll.length, ?_⟩⟩⟩
    rw [show argsAll.length = argsAll.reverse.length by simp]
    refine ra_validApp_unwind hIsSc hTag hGet hInv argsAll.reverse t 0#64 ta [] m _ _ htaL rfl
      (by simp [hArgsLen]; omega)
      (by simpa [tE] using htL) htR (fun _ hi _ => nomatch hi) hm
      fun headP cnt ta1 m1 hta1L hcntEq hHeadL hHeadR hta1Live hm1 => ?_
    have hCntNat : cnt.toNat = nparams.toNat + nindices.toNat := by simpa [hArgsLen] using hcntEq
    have hCntSum : cnt = nparams + nindices := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; exact hCntNat)
    rw [ite_eq_right (Classical.not_not.mpr hCntSum)]
    refine ⟨cnt.toNat, ra_validApp_rev cnt.toNat 0#64 cnt ta1 argsAll.reverse m1 _
      (Nat.zero_le _) (by simp [hArgsLen, hCntNat]) (by simp [hArgsLen]; omega) hta1L
      (by simp only [BitVec.toNat_ofNat, Nat.zero_mod]; omega)
      (by simpa using hta1Live) (by fperm hm1)
      fun ta2 argEs m2 hta2L hargLen hRevMap hta2Live hm2 => ?_⟩
    have hm2' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
        cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
        cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
        array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta2 ⋆ F) m2 := by fperm hm2
    have hArgEq : argEs = argsAll := by
      apply List.ext_getElem (by simpa using hargLen)
      intro i hi1 hi2
      have hmR := hRevMap i (by simp at hi1 ⊢; omega) hi1
      have hIn : (0#64 : BitVec 64).toNat ≤ i ∧ i < cnt.toNat := by simp; omega
      rw [ite_eq_left hIn, ra_list_getD_eq (by simp; omega)] at hmR
      rw [hmR, List.getElem_reverse]; congr 1; simp [hArgsLen, hCntNat]; omega
    subst hArgEq
    refine ⟨rt, _, by fperm hm2', ⟨pool, _, by fperm hm2', ⟨indConst, _, by fperm hm2', ?_⟩⟩⟩
    dsimp only
    refine v2Call1_mono (v2Obs_twoZoneExt_expr_eqv (ext := ext)
      (F := cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
        cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
        cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) params ⋆
        array64 (st + 2096#64) ta2 ⋆ F)
      hEqvH hInv hHeadL hHeadR hIcL hIcR (by fperm hm2'))
      fun heq m3 ⟨hm3', hheq⟩ => ?_
    have hm3 : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
      cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
      cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
      array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta2 ⋆ F) m3 := by fperm hm3'
    rw [v2Obs_eqv_refl, ite_eq_left rfl] at hheq
    by_cases h2 : heq = 2#32
    · rw [ite_eq_left h2]; decide
    · rw [ite_eq_right h2]
      have h1 : heq = 1#32 := hheq.resolve_right h2
      subst h1; rw [ite_eq_right (by decide)]
      have hIdxs : ∀ (ki : Nat) (j : BitVec 64) (mI : Mem 64),
          nparams.toNat ≤ j.toNat → j.toNat ≤ cnt.toNat → cnt.toNat - j.toNat ≤ ki →
          (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
            cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
            cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
            array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta2 ⋆ F) mI →
          v2IndValidAppIdxs Γc st cnt 0#64 (fun r _ => r.1 ≠ 0#32) ki j mI := by
        intro ki; induction ki with
        | zero =>
          intro j _ _ hjLe hbdI _
          exact ⟨by simp [BitVec.ult]; omega, by dsimp only; decide⟩
        | succ ki ihI =>
          intro j mI hjGe hjLe hbdI hmI
          unfold v2IndValidAppIdxs
          by_cases hltI : j.ult cnt = true
          · rw [ite_eq_left hltI]
            have hjLt : j.toNat < cnt.toNat := by simpa [BitVec.ult] using hltI
            have hAjLt : j.toNat < ta2.length := by omega
            have hAddrA : st + 2096#64 + j * 8#64 = st + 2096#64 + BitVec.ofNat 64 (j.toNat * 8) :=
              congrArg (st + 2096#64 + ·) (ra_bv64_mul8 j)
            obtain ⟨Ra, hA1, _⟩ := v2Obs_array64_split_idx ta2 (st + 2096#64) j.toNat hAjLt 0#64
            refine ⟨rt, _, by fperm hmI, ⟨pool, _, by fperm hmI, ⟨indName, _, by fperm hmI,
              ⟨ta2[j.toNat]'hAjLt, _, by
                rw [hAddrA]; have h1 := hmI; rw [hA1] at h1; fperm h1, ?_⟩⟩⟩⟩
            dsimp only
            obtain ⟨hAjL, hAjR⟩ := hta2Live j.toNat (by omega) hAjLt
            have hNoJ : v2Obs_lkExprHasOcc indNm (argsAll[j.toNat]'(by omega)) = false := by
              simp only [argsAll]
              rw [List.getElem_append_right (by simp [hFidsLen]; omega)]
              exact hNoOcc _ (List.getElem_mem (by simp [hFidsLen] at hjLt ⊢; omega))
            refine v2Call1_mono (v2Obs_hasOcc_noOcc_ne1 hCal hInv (hFrOf ta2 hta2L)
              hIndNm hIndNmR hAjL hAjR hNoJ
              (by fperm hmI : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ _) mI))
              fun ho mI1 ⟨hmI1', hho⟩ => ?_
            have hmI1 : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
              cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
              cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
              array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta2 ⋆ F) mI1 := by fperm hmI1'
            rcases hho with rfl | rfl
            · rw [ite_eq_right (by decide), ite_eq_right (fun h : (0#32 : BitVec 32) ≠ 0#32 =>
                h rfl),
                ite_eq_left rfl]
              have hj1 : (j + 1#64).toNat = j.toNat + 1 := by
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              exact ihI (j + 1#64) mI1 (by omega) (by omega) (by omega) hmI1
            · rw [ite_eq_left rfl]; decide
          · rw [ite_eq_right hltI]; dsimp only; decide
      have hParams : ∀ (k : Nat) (i : BitVec 64) (mP : Mem 64),
          i.toNat ≤ nparams.toNat → nparams.toNat - i.toNat ≤ k →
          (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
            cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
            cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
            array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta2 ⋆ F) mP →
          v2IndValidAppParams Γc st
            (fun iOut mOut => ∃ kid, v2IndValidAppIdxs Γc st cnt 0#64 (fun r _ =>
              r.1 ≠ 0#32) kid iOut mOut)
            (fun rc _ => rc ≠ 0#32) k i mP := by
        intro k; induction k with
        | zero =>
          intro i mP hiLe hbd hmP
          have hiEq : i = nparams := BitVec.eq_of_toNat_eq (by omega)
          rw [hiEq]
          refine ⟨nparams, _, by fperm hmP, by simp [BitVec.ult], ⟨nindices.toNat, ?_⟩⟩
          exact hIdxs nindices.toNat nparams mP (Nat.le_refl _) (by omega) (by omega) hmP
        | succ k ihP =>
          intro i mP hiLe hbd hmP
          unfold v2IndValidAppParams
          refine ⟨nparams, _, by fperm hmP, ?_⟩; dsimp only
          by_cases hlt : i.ult nparams = true
          · rw [ite_eq_left hlt]
            have hiLt : i.toNat < nparams.toNat := by simpa [BitVec.ult] using hlt
            have hPiLt : i.toNat < params.length := by omega
            have hAiLt : i.toNat < ta2.length := by omega
            have hAddrP : st + 272#64 + i * 8#64 = st + 272#64 + BitVec.ofNat 64 (i.toNat * 8) :=
              congrArg (st + 272#64 + ·) (ra_bv64_mul8 i)
            have hAddrA : st + 2096#64 + i * 8#64 = st + 2096#64 + BitVec.ofNat 64 (i.toNat * 8) :=
              congrArg (st + 2096#64 + ·) (ra_bv64_mul8 i)
            obtain ⟨Rp, hP1, _⟩ := v2Obs_array64_split_idx params (st + 272#64) i.toNat hPiLt 0#64
            obtain ⟨Ra, hA1, _⟩ := v2Obs_array64_split_idx ta2 (st + 2096#64) i.toNat hAiLt 0#64
            refine ⟨rt, _, by fperm hmP, ⟨pool, _, by fperm hmP,
              ⟨params[i.toNat]'hPiLt, _, by rw [hAddrP]; have h1 := hmP; rw [hP1] at h1; fperm h1,
               ⟨ta2[i.toNat]'hAiLt, _, by
                 rw [hAddrA]; have h1 := hmP; rw [hA1] at h1; fperm h1, ?_⟩⟩⟩⟩
            dsimp only
            have hArgI : argsAll[i.toNat]'(by omega) = .fvar (parFids[i.toNat]'(by omega)) := by
              simp only [argsAll]
              rw [List.getElem_append_left (by simp [hFidsLen]; exact hiLt), List.getElem_map]
            obtain ⟨hAiL, hAiR⟩ := hta2Live i.toNat (by omega) hAiLt
            rw [hArgI] at hAiL
            refine v2Call1_mono (v2Obs_twoZoneExt_expr_eqv (ext := ext)
              (F := cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
                cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
                cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) params ⋆
                array64 (st + 2096#64) ta2 ⋆ F)
              hEqvH hInv
              (hParLive i.toNat hiLt hPiLt).1 (hParLive i.toNat hiLt hPiLt).2 hAiL hAiR
              (by fperm hmP))
              fun peq mP2 ⟨hmP2', hpeq⟩ => ?_
            have hmP2 : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
              cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
              cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
              array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta2 ⋆ F) mP2 := by fperm hmP2'
            rw [v2Obs_eqv_refl, ite_eq_left rfl] at hpeq
            by_cases hp2 : peq = 2#32
            · rw [ite_eq_left hp2]; decide
            · rw [ite_eq_right hp2]
              have hp1 : peq = 1#32 := hpeq.resolve_right hp2
              subst hp1; rw [ite_eq_right (by decide)]
              have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              exact ihP (i + 1#64) mP2 (by omega) (by omega) hmP2
          · rw [ite_eq_right hlt]
            have hiEq : i = nparams := BitVec.eq_of_toNat_eq (by
              simp only [BitVec.ult, decide_eq_true_eq] at hlt; omega)
            rw [hiEq]
            exact ⟨nindices.toNat, hIdxs nindices.toNat nparams mP (Nat.le_refl _) (by omega)
              (by omega) hmP⟩
      exact ⟨nparams.toNat, hParams nparams.toNat 0#64 m3 (Nat.zero_le _) (by simp) hm3⟩
  exact ⟨_, hMono _ _ _ _ _ _ _ _
    (fun _ _ ⟨⟨hta', h3⟩, hne0⟩ => ⟨hta', h3.resolve_left hne0⟩)
    (hConj hSafe hSem), fun _ _ h => h⟩

end


#assert_std3 v2ObsExprClean
#assert_std3 v2ObsCtorTypeClean
#assert_std3 v2ObsCtorFieldsClean
#assert_std3 v2Obs_nat_ctorFieldsClean
#assert_std3 v2Obs_whnfInertOpenOn_of_stage4
#assert_std3 v2Obs_piSpineInert_of_stage4
#assert_std3 v2Obs_ctorFieldsClean_of_stage4
#assert_std3 v2Obs_exprClean_inst1_fvar
#assert_std3 v2Obs_ctorTypeClean_inst1_fvar
#assert_std3 v2Obs_eqv_exprClean
#assert_std3 v2Obs_eqv_forallArity
#assert_std3 v2Obs_hasConst_liftN
#assert_std3 v2Obs_hasConst_instL
#assert_std3 v2Obs_hasIndOcc_shiftRec
#assert_std3 v2Obs_hasIndOcc_liftN
#assert_std3 v2Obs_trExprS_clean_noIndOcc
#assert_std3 v2Obs_trExprS_clean_indApp
#assert_std3 v2Obs_hasOcc_noOcc_ne1
#assert_std3 v2Obs_validApp_of_valid_ne0

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeClean
