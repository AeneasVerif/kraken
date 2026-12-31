/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcWrappers
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireTcVer
import LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacyBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSound
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndSound
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndDecl
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4DischargeMetaCr
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeWhnf
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeWhnf2a
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeC1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseSafe
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsHeader
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Full `0`-TC-Hyp Closure — Shard 2a: `gNeut ≠ gPi` Disjointness, Zero-Cache WHNF
  Fast-Path, & `v2IndTcEngS3LctxOk` Push (`SingleFile/UnivV2IndObsFull0TcPosBase`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `set_option framecalc.check true`, `XPost := False`, `<= std3`,
`100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **`v2IndFull0Tc_indApp_ne_forallE` (`gNeut ≠ gPi`, `0` axioms!):**
   proves directly from `v2ni_addAx`'s glued model (`gEffRefl` → `gNeut` tag `2` vs `gPi`
   tag `1`) that in Stage 3's temporary environment `envInd = env.addConstRaw name ⟨uvars, ty⟩`
   (where `ty = VExpr.foralls tele (.sort resLvl)`), NO well-typed full application
   `VExpr.apps (.const name ls) args` (`args.length = tele.length`) can ever be `IsDefEqCastB`
   to `.forallE A B`!
2. **`v2ObsWhnfFastTag` & `v2IndFull0Tc_tcWhnf_fast_of_canon` (`0` cache preconditions!):**
   discharges compiled `lk_v2_ind_tc_whnf` on all 6 zero-cache fast-path tags (`.bvar`,
   `.fvar` under `v2ObsLctxAllCdecl`, `.mvar`, `.sort`, `.forallE`, `.lit`) on real compiled
   `sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro`, returning `r = e`,
   `r ≠ 0#64 → td'.envVer = lkTcEnvVerTag envRaw ed.ver`, and preserving
   `v2IndFull0TcS3CacheReady plan`!
3. **`v2IndFull0Tc_s3LctxOk_mkLoc`:**
   lifts `v2IndTcEngS3LctxOk` across `lk_v2_ind_mk_local_for` (shared by Stage-3 positivity and
   constructor field/param loops!).
4. **`v2IndFull0TcPosWhnfOk`:**
   pure Layer-1 CIC WHNF-stability condition on `.const`/`.app` terminal bodies of a field domain
   (`0` TC wrappers, `0` memory, NEVER assumes `IsPosField`!).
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
    throwError "SingleFile.UnivV2IndObsFull0TcPosBase leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcPosBase

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsEnv Env.InductiveCicBridge Env.DeclCicBridge
open TypeChecker.Whnf TypeChecker.Engine TypeChecker.EngineWpState
open TypeChecker.EngineWpCore (lk_tc_whnf_wp lean__tc_whnf_wp cInc)
open TypeChecker.EngineWpCore2 (lkTcCoreRecFns)
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore
open Spec.CallSafeAdequacy
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL2Plain
open FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase (sfSafeTcInv sfSafeEnvInv_preserve sfSafeTcInv_preserve
  lkDecodePreservesOn_of_heapLeOn)
open UnivDeclStepTotalSafeDec (LkDecodePreservesReach heapReach_mono_roots)
open UnivTcCicEnvWpBase (SfFVarStore)
open UnivTcCicEnvWpInv (SfTcDyn)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv)
open UnivTcDefEqDeltaWpBase (lkExprTag liveExprIn_lkObjTagSpec liveExprIn_liveObjAtH)
open UnivTcWhnfDeepWpBase (rcSupp rcAdd1)
open UnivTcTotalTermBase (LiveLctxChainMemSafe liveExprIn_ne_zero)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivTcFullAssemblyWpBase (sfAssemblyCore_compiledCalleeEnv)
open UnivMpzBoundLeEnv (sfMpzBoundLe_lift_asm)
open UnivMetaCicDepth
open UnivMetaCrNormEnc
open UnivMetaCrNormGlue
open UnivMetaCrNormSoundBase
open UnivMetaCrNormSound
open UnivMetaCrNormCastBase
open UnivMetaCrNormTop
open UnivMetaIndPreserveCrWf (CtxWfCastB)
open UnivGEnvIndBase
open UnivGEnvIndSound
open UnivGEnvIndDecl
open UnivV2Tc4DischargeMeta
open UnivV2Tc4DischargeMetaCr
open UnivV2SimpleIndSoundBase (v2Call1 v2Call1_mono)
open UnivV2SimpleIndSoundHelpers (v2IndTcWhnfSpec)
open UnivV2SimpleIndSafeState (v2HeapInv v2BagOfOptPtr v2BagOfTcTmp v2HeapInv_inc
  v2EnvRecArityOk)
open UnivV2SimpleIndSafeTcAdapters (v2IndTcPre v2IndTcPost v2IndTcOuterMem)
open UnivV2IndObsBase (sfV2IndCanonPreEnv v2ObsLctxFvarTy v2ObsLctxFreshAt v2ObsLctxNoDup
  v2Obs_envXFree_to_xMono v2ObsEnvPostMono v2ObsEnvAll v2ObsEnvConj
  sfV2IndCanonPreEnv_conj)
open UnivV2IndObsHeader (v2Obs_call1_conj v2Obs_call1_of_has)
open UnivV2IndObsCalleesCloseSafe (v2Obs_canon_has_sound_preFns)
open UnivV2IndObsFieldBridgeBase (v2ObsLctxAllCdecl v2Obs_lctxAllCdecl_mono)
open UnivV2IndObsFieldBridgeWhnf (v2Obs_fb_lift_ext v2Obs_fb_lift_lower_extra)
open UnivV2IndObsFieldBridgeWhnfCore (v2ObsExprNoLet)
open UnivV2IndObsFieldBridgeWhnf2a (v2Obs_fb2_mem_core_fns v2Obs_fb2_lift_l2_to_canon
  v2Obs_fb2_lctxAllCdecl_isLet0)
open UnivV2IndObsFieldBridgeC1 (v2Obs_mkLocalForExact_of_canon)
open UnivV2IndObsStage13SemProps (v2Obs_okInd1 v2Obs_noStructProj
  v2Obs_trExprCohSub_of_noStructProj)
open UnivV2IndObsWireBase (v2ObsWire_lctxAllFvarPfx_mono v2ObsWire_lkKernelFreshName_ne_num)
open UnivV2IndObsWirePos (v2ObsWire_lctxOk_mkLoc)
open UnivV2Tc4DischargeMeta (tcNoLitProjMData)
open UnivV2Tc4DischargeInv (v2TcFVarStoreWf)
open UnivV2Tc4Part2Meta (v2FvStSort7 v2Sort7Type)
open UnivV2IndObsTcEngCore
open UnivV2IndObsTcEngStage1 (v2IndTcEng_exprWrap_any)
open UnivV2IndObsTcEngStage3TdOk (v2IndTcEngS3LctxOk)
open UnivV2IndObsFull0TcPlan
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv
  lkSfRtLiveMod lkSfAccHookMod

/-! ## 1. `gNeut ≠ gPi` Disjointness for Newly Added Inductive Type Applications -/

private theorem pb_gPi_ne_gNeut {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (bud : VBudget) (env : Spec.VEnv) (U : Nat) (v : Nat → Nat)
    (S : H.Val) (F : H.Val → H.Val) (l : VLevel) (syn : H.Val) :
    gPi H bud env U v S F ≠ gNeut H bud env U v l syn := fun h => by
  have htag := congrArg (gTag H) h
  unfold gPi gNeut at htag; dsimp only at htag
  by_cases hp : ∀ x, H.mem x (gEffCar H bud env U v S) → gEffIsProp H bud env U v (F x)
  · rw [ite_eq_left hp, gTag_gType] at htag
    by_cases hz : l.eval v = 0
    · rw [ite_eq_left hz, gTag_gType] at htag
      exact absurd (H.natVal_inj (H.pair_inj htag).1) (by decide)
    · rw [ite_eq_right hz, gTag_gType] at htag
      exact absurd (H.natVal_inj (H.pair_inj htag).1) (by decide)
  · rw [ite_eq_right hp, gTag_gType] at htag
    by_cases hz : l.eval v = 0
    · rw [ite_eq_left hz, gTag_gType] at htag
      exact absurd (H.natVal_inj (H.pair_inj htag).1) (by decide)
    · rw [ite_eq_right hz, gTag_gType] at htag
      exact absurd (H.natVal_inj (H.pair_inj htag).1) (by decide)

private theorem pb_not_gEffIsProp_gSort {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (bud : VBudget) (env : Spec.VEnv) (U : Nat) (v : Nat → Nat) (l : VLevel) :
    ¬ gEffIsProp H bud env U v (gSort H bud env U v l) := fun ⟨_, hP⟩ => by
  unfold gSort at hP; dsimp only at hP; rw [gIsProp_gType] at hP; cases hP

private theorem pb_gEffRefl_gSort_is_gNeut {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (bud : VBudget) (env : Spec.VEnv) (U : Nat) (v : Nat → Nat) {l : VLevel} {φ : H.Val}
    (hwf : l.WF U) (hB : InBound (l.eval v)) (hφ : H.mem φ (H.powerset (encBaseW H))) :
    ∃ syn, gEffRefl H bud env U v (gSort H bud env U v l) φ = gNeut H bud env U v l syn := by
  rw [gEffRefl_of_isGType H bud env U v (isGType_gSort H bud env U v hwf hB)]
  unfold gSort; dsimp only
  rw [gReflMap_gType, H.rawApp_rawLam hφ]
  by_cases hTy : IsTySyn InBound bud env U v l (decKSet H φ)
  · rw [ite_eq_left hTy]; exact ⟨φ, rfl⟩
  · rw [ite_eq_right hTy]; exact ⟨encKSet H fun _ _ => False, rfl⟩

private theorem pb_not_gEffIsProp_gPi {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (bud : VBudget) (env : Spec.VEnv) (U : Nat) (v : Nat → Nat)
    {S : H.Val} {F : H.Val → H.Val}
    (hNotP : ∃ x0, H.mem x0 (gEffCar H bud env U v S) ∧ ¬ gEffIsProp H bud env U v (F x0)) :
    ¬ gEffIsProp H bud env U v (gPi H bud env U v S F) := fun ⟨_, hP⟩ => by
  unfold gPi at hP; dsimp only at hP
  have hNp : ¬ (∀ x, H.mem x (gEffCar H bud env U v S) → gEffIsProp H bud env U v (F x)) :=
    fun hall => let ⟨x0, hx0, hn⟩ := hNotP; hn (hall x0 hx0)
  rw [ite_eq_right hNp, gIsProp_gType] at hP; cases hP

private theorem pb_gEffRefl_gPi_app {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (bud : VBudget) (env : Spec.VEnv) (U : Nat) (v : Nat → Nat)
    {S a φ : H.Val} {F : H.Val → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hGPi : IsGType H bud env U v (gPi H bud env U v S F))
    (hNotP : ∃ x0, H.mem x0 (gEffCar H bud env U v S) ∧ ¬ gEffIsProp H bud env U v (F x0))
    (hφ : H.mem φ (H.powerset (encBaseW H)))
    (ha : H.mem a (gEffCar H bud env U v S)) :
    ∃ φ', H.mem φ' (H.powerset (encBaseW H)) ∧
      gApp H (gEffRefl H bud env U v (gPi H bud env U v S F) φ) a =
        gEffRefl H bud env U v (F a) φ' := by
  have hNp : ¬ (∀ x, H.mem x (gEffCar H bud env U v S) → gEffIsProp H bud env U v (F x)) :=
    fun hall => let ⟨x0, hx0, hn⟩ := hNotP; hn (hall x0 hx0)
  have hNeEmpty : gEffRefl H bud env U v (gPi H bud env U v S F) φ ≠ H.empty := fun hEq => by
    have hm := gEffRefl_mem H bud env U v (T := gPi H bud env U v S F) hcl hvPos hφ
    rw [hEq] at hm
    exact not_mem_empty_gEffCar H bud env U v (pb_not_gEffIsProp_gPi H bud env U v hNotP) hm
  unfold gApp; rw [ite_eq_right hNeEmpty]
  rw [gEffRefl_of_isGType H bud env U v hGPi]
  unfold gPi; dsimp only; rw [ite_eq_right hNp, gReflMap_gType, H.rawApp_rawLam hφ,
    H.rawApp_rawLam ha]
  exact ⟨_, encKSet_mem_powerset H _, rfl⟩

private theorem pb_not_gEffIsProp_foralls {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (bud : VBudget) (env : Spec.VEnv) (U : Nat) (v : Nat → Nat) (M : VName → List VLevel → H.Val)
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (l : VLevel) :
    ∀ (tele : List VExpr) (ρ : List H.Val),
      ¬ gEffIsProp H bud env U v (gEval H bud env U v M ρ (VExpr.foralls tele (.sort l)))
  | [], _ => pb_not_gEffIsProp_gSort H bud env U v l
  | A :: rest, ρ => by
    change ¬ gEffIsProp H bud env U v (gPi H bud env U v (gEval H bud env U v M ρ A)
      (fun x => gEval H bud env U v M (x :: ρ) (VExpr.foralls rest (.sort l))))
    exact pb_not_gEffIsProp_gPi H bud env U v
      ⟨gEffPt H bud env U v (gEval H bud env U v M ρ A),
       gEffPt_mem H bud env U v hcl hvPos _,
       pb_not_gEffIsProp_foralls H bud env U v M hcl hvPos l rest _⟩

private theorem pb_foralls_instL : ∀ (tele : List VExpr) (body : VExpr) (ls : List VLevel),
    (VExpr.foralls tele body).instL ls =
      VExpr.foralls (tele.map (VExpr.instL ls)) (body.instL ls)
  | [], _, _ => rfl
  | _ :: rest, body, ls => by
    simp only [VExpr.foralls, List.foldr, VExpr.instL, List.map_cons]
    exact congrArg (VExpr.forallE _) (pb_foralls_instL rest body ls)

private theorem pb_foralls_inst : ∀ (tele : List VExpr) (body a : VExpr) (k : Nat),
    ∃ tele' : List VExpr, tele'.length = tele.length ∧
      (VExpr.foralls tele body).inst a k = VExpr.foralls tele' (body.inst a (k + tele.length))
  | [], _, _, k => ⟨[], rfl, by simp [VExpr.foralls]⟩
  | A :: rest, body, a, k => by
    obtain ⟨rest', hlen, hEq⟩ := pb_foralls_inst rest body a (k + 1)
    refine ⟨A.inst a k :: rest', congrArg Nat.succ hlen, ?_⟩
    simp only [VExpr.foralls, List.foldr, VExpr.inst, List.length_cons] at hEq ⊢
    rw [hEq]; congr 2; congr 1; omega

private theorem pb_hasTypeB_apps_head {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} (hSt : V2NonIndGEnvState H bud env)
    {U : Nat} {v : Nat → Nat} (hvPos : ∀ i < U, 1 ≤ v i)
    {M : VName → List VLevel → H.Val} (hM : GEnvModel H bud env U v M)
    {Γ : List VExpr} {ρ0 : List H.Val} (hG0 : GEnvRel H bud env U v M Γ ρ0) :
    ∀ (xs : List VExpr) (hd T : VExpr),
      HasTypeB InBound bud env U v Γ (VExpr.apps hd xs) T →
      ∃ Th, HasTypeB InBound bud env U v Γ hd Th
  | [], _, T, h => ⟨T, h⟩
  | y :: ys, hd, T, h => by
    obtain ⟨T1, h1⟩ := pb_hasTypeB_apps_head H hSt hvPos hM hG0 ys (.app hd y) T h
    obtain ⟨A, B, hf, _, _⟩ :=
      (v2ni_isDefEqB_gTypeEq_inv H hSt hvPos hM h1 hG0).1 hd y rfl
    exact ⟨.forallE A B, hf⟩

private theorem pb_gEval_apps_foralls_is_gNeut {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} (hSt : V2NonIndGEnvState H bud env)
    {U : Nat} {v : Nat → Nat} (hvPos : ∀ i < U, 1 ≤ v i)
    {M : VName → List VLevel → H.Val} (hM : GEnvModel H bud env U v M)
    {Γ : List VExpr} {ρ0 : List H.Val} (hwfB : CtxWfB InBound bud env U v Γ)
    (hG0 : GEnvRel H bud env U v M Γ ρ0)
    {l : VLevel} (hwl : l.WF U) (hBl : InBound (l.eval v)) :
    ∀ (args : List VExpr) (tele : List VExpr) (head : VExpr) (φ : H.Val),
      args.length = tele.length →
      H.mem φ (H.powerset (encBaseW H)) →
      HasTypeB InBound bud env U v Γ head (VExpr.foralls tele (.sort l)) →
      (∃ u, u.WF U ∧ InBound (u.eval v) ∧
        HasTypeB InBound bud env U v Γ (VExpr.foralls tele (.sort l)) (.sort u)) →
      gEval H bud env U v M ρ0 head =
        gEffRefl H bud env U v (gEval H bud env U v M ρ0 (VExpr.foralls tele (.sort l))) φ →
      (∀ (T : VExpr), HasTypeB InBound bud env U v Γ (VExpr.apps head args) T →
        ∃ syn, gEval H bud env U v M ρ0 (VExpr.apps head args) = gNeut H bud env U v l syn) := by
  intro args; induction args with
  | nil =>
    intro tele head φ hlen hφ _ _ hEq _ _
    cases tele with
    | cons _ _ => simp at hlen
    | nil =>
      simp only [VExpr.apps, VExpr.foralls, List.foldl, List.foldr, gEval] at hEq ⊢
      rw [hEq]; exact pb_gEffRefl_gSort_is_gNeut H bud env U v hwl hBl hφ
  | cons a rest ih =>
    intro tele head φ hlen hφ hHdTy hSortTy hEq T hTy
    cases tele with
    | nil => simp at hlen
    | cons A tele' =>
      obtain ⟨Tapp, hApp⟩ := pb_hasTypeB_apps_head H hSt hvPos hM hG0 rest (.app head a) T hTy
      obtain ⟨A1, B1, hHd1, ha1, _⟩ :=
        (v2ni_isDefEqB_gTypeEq_inv H hSt hvPos hM hApp hG0).1 head a rfl
      have hUniq := v2ni_isDefEqB_type_uniq_wf H hSt hvPos hM hwfB hHd1 hHdTy
      have hA1A : HasTypeB InBound bud env U v Γ a A := by
        cases hUniq with
        | ofTy _ ht =>
          obtain ⟨_, _, _, _, hBu1, _, hAeq, _⟩ :=
            isDefEqB_pi_inj_wf H bud env U v hSt.1 hvPos hM hSt.2.2.1 hwfB ht
          exact hAeq.transfer_isDefEqB hBu1 ha1
        | forallE hBu1 hAeq _ => exact hAeq.transfer_isDefEqB hBu1 ha1
      obtain ⟨uS, hwuS, hBuS, hPiSort⟩ := hSortTy
      have hMemPi := (gEval_sound_sem_isDefEqB H bud env U v hSt.1 hvPos hM hPiSort hG0).2.2.1
      simp only [gSpineCar, gEval, gEffCar_gSort H bud env U v hwuS hBuS] at hMemPi
      have hGPi : IsGType H bud env U v
          (gEval H bud env U v M ρ0 (VExpr.foralls (A :: tele') (.sort l))) :=
        isGType_of_mem_gSortCar H bud env U v hBuS hMemPi
      obtain ⟨u1, w1, hBu1, hBw1, hASort, hBSort⟩ :=
        (isDefEqB_pi_inv_both hSt.1 hSt.2.2.1 hPiSort).1 A (VExpr.foralls tele' (.sort l)) rfl
      have hwu1 : u1.WF U := isDefEqB_levelWF_type InBound bud env U v hSt.1 hG0.ctxLevelWF hASort
      have hww1 : w1.WF U :=
        isDefEqB_levelWF_type InBound bud env U v hSt.1
          (.cons hG0.ctxLevelWF (isDefEqB_levelWF hSt.1 hASort).1) hBSort
      have hMemAS := (gEval_sound_sem_isDefEqB H bud env U v hSt.1 hvPos hM hASort hG0).2.2.1
      simp only [gSpineCar, gEval, gEffCar_gSort H bud env U v hwu1 hBu1] at hMemAS
      have hGisA : IsGType H bud env U v (gEval H bud env U v M ρ0 A) :=
        isGType_of_mem_gSortCar H bud env U v hBu1 hMemAS
      have hMemA := (gEval_sound_sem_isDefEqB H bud env U v hSt.1 hvPos hM hA1A hG0).2.2.1
      rw [gSpineCar_of_isGType H bud env U v M hGisA] at hMemA
      have hNotP : ∃ x0, H.mem x0 (gEffCar H bud env U v (gEval H bud env U v M ρ0 A)) ∧
          ¬ gEffIsProp H bud env U v
            (gEval H bud env U v M (x0 :: ρ0) (VExpr.foralls tele' (.sort l))) :=
        ⟨gEffPt H bud env U v (gEval H bud env U v M ρ0 A),
         gEffPt_mem H bud env U v hSt.1 hvPos _,
         pb_not_gEffIsProp_foralls H bud env U v M hSt.1 hvPos l tele' _⟩
      obtain ⟨φ', hφ', hAppEq⟩ := pb_gEffRefl_gPi_app H bud env U v hSt.1 hvPos hGPi hNotP hφ hMemA
      obtain ⟨tele'', hLen'', hInstEq⟩ := pb_foralls_inst tele' (.sort l) a 0
      have hNextTy : HasTypeB InBound bud env U v Γ (.app head a)
          (VExpr.foralls tele'' (.sort l)) := by
        have h1 : IsDefEqB InBound bud env U v Γ (.app head a) (.app head a)
            ((VExpr.foralls tele' (.sort l)).inst a 0) := IsDefEqB.appDF hHdTy hA1A
        rw [hInstEq] at h1; exact h1
      have hNextSort : HasTypeB InBound bud env U v Γ (VExpr.foralls tele'' (.sort l))
          (.sort w1) := by
        have h1 : HasTypeB InBound bud env U v Γ ((VExpr.foralls tele' (.sort l)).inst a 0)
            ((VExpr.sort w1).inst a 0) := IsDefEqB.subst hSt.1 (.zero hA1A) hBSort
        rw [hInstEq] at h1; exact h1
      have hEvInst : gEval H bud env U v M (gEval H bud env U v M ρ0 a :: ρ0)
            (VExpr.foralls tele' (.sort l)) =
          gEval H bud env U v M ρ0 (VExpr.foralls tele'' (.sort l)) := by
        rw [← gEval_inst0]; simpa [VExpr.inst] using congrArg (gEval H bud env U v M ρ0) hInstEq
      have hLenNext : rest.length = tele''.length := by
        simp only [List.length_cons] at hlen; omega
      refine ih tele'' (.app head a) φ' hLenNext hφ' hNextTy ⟨w1, hww1, hBw1, hNextSort⟩ ?_ T hTy
      change gApp H (gEval H bud env U v M ρ0 head) (gEval H bud env U v M ρ0 a) = _
      rw [hEq]
      exact hAppEq.trans (congrArg (fun X => gEffRefl H bud env U v X φ') hEvInst)

public section

/-- **`gNeut ≠ gPi` Disjointness for Newly Added Inductive Type Applications
(`v2IndFull0Tc_indApp_ne_forallE`, `0` axioms!):**
in Stage 3's temporary non-inductive environment `envInd = env.addConstRaw name ⟨uvars, ty⟩`
where `ty = VExpr.foralls tele (.sort resLvl)`, NO well-typed full application
`VExpr.apps (.const name ls) args` (`args.length = tele.length`) can ever be `IsDefEqCastB`
to `.forallE A B`! -/
theorem v2IndFull0Tc_indApp_ne_forallE {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud budInd : VBudget} {env : Spec.VEnv} (hSt0 : V2NonIndGEnvState H bud env)
    {name : VName} {uvars : Nat} {tele : List VExpr} {resLvl : VLevel}
    (hFresh : env.constants name = none)
    (hTyWF : (VExpr.foralls tele (.sort resLvl)).WF uvars 0)
    (hTyUses : (VExpr.foralls tele (.sort resLvl)).hasConst (fun n => (env.constants n).isNone) =
      false)
    (hBudOldC : ∀ c ci us, env.constants c = some ci → (budInd.okConst c us ↔ bud.okConst c us))
    (hBudOldD : ∀ df us, env.defeqs df → (budInd.okDefEq df us ↔ bud.okDefEq df us))
    (hTySort : ∀ us, us.length = uvars → budInd.okConst name us →
      ∃ u, u.WF uvars ∧ InBound (u.eval (fun i => us.getD i 0)) ∧
        HasTypeB InBound bud env uvars (fun i => us.getD i 0) []
          (VExpr.foralls tele (.sort resLvl)) (.sort u))
    {U : Nat} {v : Nat → Nat} (hvPos : ∀ i < U, 1 ≤ v i)
    {Γ : List VExpr} {ls : List VLevel} {args : List VExpr} {A B : VExpr} {w : VLevel}
    (hArgsLen : args.length = tele.length)
    (hLsLen : ls.length = uvars) (hLsWf : ∀ l ∈ ls, l.WF U)
    (hOkConst : budInd.okConst name (ls.map (VLevel.eval v)))
    (hResB : InBound ((resLvl.inst ls).eval v))
    (hwf : CtxWfCastB InBound budInd
      (env.addConstRaw name ⟨uvars, VExpr.foralls tele (.sort resLvl)⟩)
      (fun _ _ _ _ _ _ => False) U v Γ)
    (hEq : IsDefEqCastB InBound budInd
      (env.addConstRaw name ⟨uvars, VExpr.foralls tele (.sort resLvl)⟩)
      (fun _ _ _ _ _ _ => False) U v Γ
      (VExpr.apps (.const name ls) args) (.forallE A B) (.sort w)) : False := by
  let ty := VExpr.foralls tele (.sort resLvl)
  let envInd := env.addConstRaw name ⟨uvars, ty⟩
  have hStInd : V2NonIndGEnvState H budInd envInd :=
    v2ni_addAx H hSt0 hFresh hTyWF hTyUses hBudOldC hBudOldD hTySort
  have hle : env.LE envInd := Spec.VEnv.le_addConstRaw hFresh
  have hAmb01 : AmbientExt bud env budInd envInd := ⟨hle, hStInd.1, hBudOldC, hBudOldD⟩
  obtain ⟨M, hM, hConM⟩ := hSt0.2.2.2.2.2.1 budInd envInd hAmb01 U v hvPos
  -- Construct the exact `v2ni_addAx` neutral model `M'` where `M' name ls = gEffRefl T φ`!
  let valOf : List VLevel → H.Val := fun ls' =>
    let lsC := canonLevels U ls'
    let T := gEval H budInd envInd U v M [] (ty.instL lsC)
    let Q := fun Δ e => IsDefEqB InBound budInd envInd U v Δ e (.const name lsC) (ty.instL lsC)
    gEffRefl H budInd envInd U v T (encKSet H Q)
  let M' : VName → List VLevel → H.Val := fun c ls' => if c = name then valOf ls' else M c ls'
  have hAgree : ∀ c ci, env.constants c = some ci → ∀ ls', M' c ls' = M c ls' :=
    fun c ci hc ls' => by
    have hne : c ≠ name := fun h => by subst h; rw [hFresh] at hc; cases hc
    simp [M', hne]
  have hAgreeP : ∀ c ls', (env.constants c).isNone = false → M' c ls' = M c ls' := fun c ls' h => by
    cases hc : env.constants c with
    | none => simp [hc] at h
    | some ci => exact hAgree c ci hc ls'
  have hConM' : ∀ c ls1 ls2, (∀ l ∈ ls1, l.WF U) → (∀ l ∈ ls2, l.WF U) →
      VLevel.ListEquiv ls1 ls2 → M' c ls1 = M' c ls2 := fun c ls1 ls2 hw1 hw2 heq => by
    by_cases hc : c = name
    · subst hc; simp only [M', ↓reduceIte, valOf]; rw [canonLevels_eq_wf hw1 heq]
    · simp only [M', hc, ↓reduceIte]; exact hConM c ls1 ls2 hw1 hw2 heq
  have hM0' := hM.update_fresh hSt0.2.1 hAgree
  have hM' : GEnvModel H budInd envInd U v M' := by
    refine ⟨fun _ _ _ hw1 hw2 heq _ => hConM' _ _ _ hw1 hw2 heq, ?_, hM0'.defeq_ok⟩
    intro c ci ls' hc hlen hwf' hok'
    simp only [envInd, Spec.VEnv.addConstRaw] at hc
    split at hc
    · rename_i heqC; rcases heqC.symm with rfl; injection hc with hci; subst hci
      have hcA : envInd.constants name = some ⟨uvars, ty⟩ := by simp [envInd, Spec.VEnv.addConstRaw]
      obtain ⟨u, _, hBu0, hTy0⟩ := hTySort (ls'.map (VLevel.eval v)) (by simp [hlen]) hok'
      obtain ⟨hLenC, hWfC, hEqC⟩ := canonLevels_spec hwf'
      have hMapC : (canonLevels U ls').map (VLevel.eval v) = ls'.map (VLevel.eval v) :=
        (vLevel_listEquiv_map_eval hEqC v).symm
      have hTyL : HasTypeB InBound bud env U v [] (ty.instL ls') (.sort (u.inst ls')) := by
        simpa [HasTypeB, VExpr.instL] using isDefEqB_instL hwf' hTy0
      have hTyLC : HasTypeB InBound bud env U v []
          (ty.instL (canonLevels U ls')) (.sort (u.inst (canonLevels U ls'))) := by
        have hTy0' : HasTypeB InBound bud env uvars
            (fun i => ((canonLevels U ls').map (VLevel.eval v)).getD i 0) [] ty (.sort u) := by
          rw [hMapC]; exact hTy0
        simpa [HasTypeB, VExpr.instL] using isDefEqB_instL hWfC hTy0'
      have hwu : (u.inst ls').WF U := VLevel.inst_wf u hwf'
      have hwuC : (u.inst (canonLevels U ls')).WF U := VLevel.inst_wf u hWfC
      have hBu : InBound ((u.inst ls').eval v) := by rwa [vLevel_eval_inst_d v ls' u]
      have hBuC : InBound ((u.inst (canonLevels U ls')).eval v) := by
        rw [← (vLevel_equiv_inst_r hEqC u) v]; exact hBu
      obtain ⟨_, _, hMemT, hGTT⟩ :=
        gEval_sound_sem_on H budInd envInd bud env U v hAmb01 hvPos hM hTyL .nil
      simp only [gSpineCar, gEval, gEffCar_gSort H budInd envInd U v hwu hBu] at hMemT
      obtain ⟨_, hRelT, _, hPiT, _⟩ :=
        gEval_sound_rel_on H budInd envInd bud env U v hAmb01 hvPos hM hTyL .nil
      simp only [gSpineRel, gEval, gEffRel_gSort H budInd envInd U v hwu hBu hMemT] at hRelT
      have hclTyL : (ty.instL ls').ClosedN 0 := VExpr.closedN_instL hTyWF.2
      have hclTyLC : (ty.instL (canonLevels U ls')).ClosedN 0 := VExpr.closedN_instL hTyWF.2
      have hTyU : (ty.instL ls').hasConst (fun n => (env.constants n).isNone) = false := by
        rw [vExpr_hasConst_instL]; exact hTyUses
      have hEvEqM := gEval_congr_M H budInd envInd U v hAgreeP (ty.instL ls') [] hTyU
      have hEvEqC := gEval_instL_congr H budInd envInd U v M
        (fun {_ _ _} hw1' hw2' heq' => hConM _ _ _ hw1' hw2' heq') hWfC hwf'
        (VLevel.listEquiv_symm hEqC) ty []
      have hGT_T : GTypeSem H budInd envInd U v M' [] (ty.instL ls') :=
        (gTypeSem_congr_M H budInd envInd U v hAgreeP (ty.instL ls') [] hTyU).mpr
          (hGTT (u.inst ls') hwu hBu hMemT).1
      have hSp_T : ∀ Δ, gSpineSyn H budInd envInd U v M' [] (ty.instL ls') Δ [] := fun Δ => by
        apply (gSpineSyn_congr_M H budInd envInd U v hAgreeP (ty.instL ls') [] Δ [] hTyU).mpr
        have hSp0 : gSpineSyn H budInd envInd U v M [] (ty.instL ls') [] [] := by
          cases hTyEq : ty.instL ls' with
          | forallE A' B' => rw [← hTyEq]; exact hPiT (u.inst ls') hwu hBu hMemT A' B' hTyEq
          | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ =>
            simpa [gSpineSyn, hTyEq] using hRelT
        have hW := gSpineSyn_weaken_ctxConv H budInd envInd U v M hStInd.1 hvPos
          hclTyL (hGTT (u.inst ls') hwu hBu hMemT).1 (pre := Δ) (.refl (Δ ++ [])) hSp0
        simpa [VExpr.liftN_closed hclTyL] using hW
      let lsC := canonLevels U ls'
      let T := gEval H budInd envInd U v M [] (ty.instL lsC)
      let Q : List VExpr → VExpr → Prop := fun Δ e =>
        IsDefEqB InBound budInd envInd U v Δ e (.const name lsC) (ty.instL lsC)
      have hMemTC : H.mem T (gSortCar H budInd envInd U v (u.inst ls')) := by
        dsimp only [T, lsC]; rw [hEvEqC]; exact hMemT
      have hGisT : IsGType H budInd envInd U v T :=
        isGType_of_mem_gSortCar H budInd envInd U v hBu hMemTC
      obtain ⟨_, _, _, synT, _, _, _, _, hTeq, _, _, hTySyn, _, _, _, _, hreflT⟩ :=
        mem_gSortCar_isGTypeAt H budInd envInd U v hMemTC
      have hSynTC : ∀ Δ, decKSet H synT Δ (ty.instL lsC) := fun Δ => by
        obtain ⟨_, hRelC, _, _, _⟩ :=
          gEval_sound_rel_on H budInd envInd bud env U v hAmb01 hvPos hM hTyLC (Δ := []) .nil
        have hMemC' : H.mem (gEval H budInd envInd U v M [] (ty.instL lsC))
            (gSortCar H budInd envInd U v (u.inst lsC)) := by
          have := (gEval_sound_sem_on H budInd envInd bud env U v hAmb01 hvPos hM hTyLC .nil).2.2.1
          simpa [gSpineCar, gEval, gEffCar_gSort H budInd envInd U v hwuC hBuC] using this
        have hRelC' : decKSet H (gSyn H T) [] (ty.instL lsC) := by
          simp only [gSpineRel, gEval] at hRelC
          rw [gEffRel_gSort H budInd envInd U v hwuC hBuC hMemC', instSub_closed hclTyLC] at hRelC
          exact hRelC
        rw [hTeq, gSyn_gType] at hRelC'
        have hW := hTySyn.2.1 [] Δ (ty.instL lsC) hRelC'
        rw [VExpr.liftN_closed hclTyLC] at hW; simpa using hW
      have hQ_tm : IsTmSyn InBound budInd envInd U v (decKSet H synT) Q :=
        ⟨fun Δ _ he => ⟨ty.instL lsC, hSynTC Δ, IsDefEqB.refl_l he⟩,
         fun _ pre _ he => by
           have hw := IsDefEqB.weakenN (Δ := pre) hStInd.1 he
           have hL0 := VExpr.liftN_closed (n := pre.length) (k := 0) hclTyLC
           rw [hL0] at hw; simpa [Q, VExpr.liftN] using hw,
         fun _ _ _ hcc he => isDefEqB_ctxConvB hStInd.1 hcc he,
         fun Δ _ _ he1 he2 A' hA' =>
           (hTySyn.2.2.2.1 Δ (ty.instL lsC) A' (hSynTC Δ) hA').transfer_isDefEqB hBu
             (.trans he1 (.symm he2)),
         fun Δ _ _ he1 ⟨A', hA', h12⟩ =>
           .trans (.symm ((hTySyn.2.2.2.1 Δ A' (ty.instL lsC) hA' (hSynTC Δ)).transfer_isDefEqB hBu
             h12)) he1⟩
      have hQeq : decKSet H (encKSet H Q) = Q := by
        funext Δ e; exact propext (decKSet_encKSet H Q Δ e)
      have hValMem : H.mem (valOf ls') (gEffCar H budInd envInd U v T) :=
        gEffRefl_mem H budInd envInd U v hStInd.1 hvPos (encKSet_mem_powerset H Q)
      have hValRel : ∀ Δ, gEffRel H budInd envInd U v T (valOf ls') Δ (.const name ls') :=
        fun Δ => by
          change gEffRel H budInd envInd U v T (gEffRefl H budInd envInd U v T (encKSet H Q)) Δ _
          rw [gEffRel_of_isGType H budInd envInd U v hGisT,
            gEffRefl_of_isGType H budInd envInd U v hGisT, hTeq, gRelMap_gType, gReflMap_gType]
          have hConstEq : Q Δ (.const name ls') :=
            .symm (.constDF hcA (hLenC.trans hlen) hlen hWfC hwf' (VLevel.listEquiv_symm hEqC)
              (by rw [hMapC]; exact hok'))
          exact (hreflT (encKSet H Q) (encKSet_mem_powerset H Q)).2 (hQeq.symm ▸ hQ_tm) Δ _
            (by rw [decKSet_encKSet]; exact hConstEq)
      have hEqTM' : gEval H budInd envInd U v M' [] (ty.instL ls') = T := by
        rw [hEvEqM]; exact hEvEqC.symm
      refine ⟨⟨u.inst ls', hwu, hBu, by rw [hEqTM']; exact hMemTC⟩, hGT_T,
        by simp only [M', ↓reduceIte]; rw [hEqTM']; exact hValMem,
        hSp_T, fun Δ => by simp only [M', ↓reduceIte]; rw [hEqTM']; exact hValRel Δ⟩
    · exact hM0'.const_ok hc hlen hwf' hok'
  -- Now evaluate `VExpr.apps (.const name ls) args` vs `.forallE A B` in `M'`!
  have hwfB := v2ni_ctxWfCastB_to_ctxWfB H hStInd hvPos hM' hwf
  obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H budInd envInd U v hStInd.1 hvPos hM' hwfB
  have hTop := v2ni_castB_to_topB H hStInd hvPos hM' hwf hEq
  have hEvEq : gEval H budInd envInd U v M' ρ0 (VExpr.apps (.const name ls) args) =
      gEval H budInd envInd U v M' ρ0 (.forallE A B) := by
    have go : ∀ {x y T0}, IsDefEqTopB InBound budInd envInd U v Γ x y T0 →
        gEval H budInd envInd U v M' ρ0 x = gEval H budInd envInd U v M' ρ0 y := by
      intro x y T0 ht; induction ht with
      | ofB hb _ => exact (gEval_sound_sem_isDefEqB H budInd envInd U v hStInd.1 hvPos hM' hb
          hS0.to_envRel).1
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
    exact go hTop
  obtain ⟨T1, hHasApp, _⟩ := hTop.hasTypeB_l
  have hResWf0 : resLvl.WF uvars := by
    let rec go : ∀ (ts : List VExpr), (VExpr.foralls ts (.sort resLvl)).LevelWF uvars →
        resLvl.WF uvars
      | [], h => h
      | _ :: ts, ⟨_, h⟩ => go ts h
    exact go tele hTyWF.1
  have hResWf : (resLvl.inst ls).WF U := VLevel.inst_wf resLvl hLsWf
  have hConstTy : HasTypeB InBound budInd envInd U v Γ (.const name ls)
      (VExpr.foralls (tele.map (VExpr.instL ls)) (.sort (resLvl.inst ls))) := by
    have hc : envInd.constants name = some ⟨uvars, ty⟩ := by simp [envInd, Spec.VEnv.addConstRaw]
    have h1 := IsDefEqB.constDF (InBound := InBound) (Γ := Γ) hc hLsLen hLsLen hLsWf hLsWf
      (VLevel.listEquiv_refl ls) hOkConst
    have hEqT : ty.instL ls =
        VExpr.foralls (tele.map (VExpr.instL ls)) (.sort (resLvl.inst ls)) := by
      simpa [ty, VExpr.instL] using pb_foralls_instL tele (.sort resLvl) ls
    rw [hEqT] at h1; exact h1
  have hTySortInd : ∃ u, u.WF U ∧ InBound (u.eval v) ∧
      HasTypeB InBound budInd envInd U v Γ
        (VExpr.foralls (tele.map (VExpr.instL ls)) (.sort (resLvl.inst ls))) (.sort u) := by
    obtain ⟨u0, _, hBu0, hTy0⟩ := hTySort (ls.map (VLevel.eval v)) (by simp [hLsLen]) hOkConst
    have hTyL : HasTypeB InBound bud env U v [] (ty.instL ls) (.sort (u0.inst ls)) := by
      simpa [HasTypeB, VExpr.instL] using isDefEqB_instL hLsWf hTy0
    have hTyInd0 : HasTypeB InBound budInd envInd U v [] (ty.instL ls) (.sort (u0.inst ls)) :=
      isDefEqB_mono_ambient hAmb01 hTyL
    have hTyIndΓ : HasTypeB InBound budInd envInd U v Γ (ty.instL ls) (.sort (u0.inst ls)) := by
      have hw := IsDefEqB.weakenN (Δ := Γ) hStInd.1 hTyInd0
      have hclTyL : (ty.instL ls).ClosedN 0 := VExpr.closedN_instL hTyWF.2
      rw [VExpr.liftN_closed hclTyL] at hw
      simpa [HasTypeB, List.append_nil, VExpr.liftN] using hw
    refine ⟨u0.inst ls, VLevel.inst_wf u0 hLsWf, by rwa [vLevel_eval_inst_d v ls u0], ?_⟩
    simpa [ty, pb_foralls_instL, VExpr.instL] using hTyIndΓ
  have hclTyL : (ty.instL ls).ClosedN 0 := VExpr.closedN_instL hTyWF.2
  have hTyU : (ty.instL ls).hasConst (fun n => (env.constants n).isNone) = false := by
    rw [vExpr_hasConst_instL]; exact hTyUses
  obtain ⟨_, hWfC, hEqC⟩ := canonLevels_spec hLsWf
  have hEvTyEq : gEval H budInd envInd U v M [] (ty.instL (canonLevels U ls)) =
      gEval H budInd envInd U v M' ρ0
        (VExpr.foralls (tele.map (VExpr.instL ls)) (.sort (resLvl.inst ls))) := by
    have h1 := gEval_instL_congr H budInd envInd U v M
      (fun {_ _ _} hw1' hw2' heq' => hConM _ _ _ hw1' hw2' heq') hWfC hLsWf
      (VLevel.listEquiv_symm hEqC) ty []
    have h2 := gEval_congr_M H budInd envInd U v hAgreeP (ty.instL ls) [] hTyU
    have h3 := gEval_closed0 H budInd envInd U v M' hclTyL ρ0
    rw [h1, ← h2, ← h3]; simp [ty, pb_foralls_instL, VExpr.instL]
  have hHeadEq : gEval H budInd envInd U v M' ρ0 (.const name ls) =
      gEffRefl H budInd envInd U v
        (gEval H budInd envInd U v M' ρ0
          (VExpr.foralls (tele.map (VExpr.instL ls)) (.sort (resLvl.inst ls))))
        (encKSet H fun Δ e => IsDefEqB InBound budInd envInd U v Δ e
          (.const name (canonLevels U ls)) (ty.instL (canonLevels U ls))) := by
    simp only [gEval, M', ↓reduceIte, valOf]; rw [hEvTyEq]
  obtain ⟨syn, hNeut⟩ := pb_gEval_apps_foralls_is_gNeut H hStInd hvPos hM' hwfB hS0.to_envRel
    hResWf hResB args (tele.map (VExpr.instL ls)) (.const name ls) _
    (by simp [hArgsLen]) (encKSet_mem_powerset H _) hConstTy hTySortInd hHeadEq T1 hHasApp
  rw [hNeut] at hEvEq
  exact pb_gPi_ne_gNeut H budInd envInd U v _ _ (resLvl.inst ls) syn hEvEq.symm

end

/-! ## 2. Zero-Cache WHNF Fast-Path (`v2ObsWhnfFastTag` & `v2IndFull0Tc_tcWhnf_fast_of_canon`) -/

public section

/-- The 6 zero-cache fast-path expression tags of `lean__tc_whnf`:
`.bvar` (0), `.fvar` (1, under `v2ObsLctxAllCdecl`), `.mvar` (2), `.sort` (3),
`.forallE` (7), and `.lit` (9). On all 6, `lean__tc_whnf` NEVER reads `c2`/`c3`! -/
@[expose] def v2ObsWhnfFastTag : LkExpr → Bool
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .forallE _ _ _ _ | .lit _ => true
  | .const _ _ | .app _ _ | .lam _ _ _ _ | .letE _ _ _ _ _ | .mdata _ _ | .proj _ _ _ => false

/-- **Zero-Cache Compiled `lk_v2_ind_tc_whnf` Fast Path (`v2IndFull0Tc_tcWhnf_fast_of_canon`,
`0` cache preconditions, `0` TC hypotheses!):**
discharges compiled `lk_v2_ind_tc_whnf` on all 6 fast-path tags (`.bvar`, `.fvar` under
`v2ObsLctxAllCdecl`, `.mvar`, `.sort`, `.forallE`, `.lit`) directly on real compiled
`sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro`, returning `r = e`,
`r ≠ 0#64 → td'.envVer = lkTcEnvVerTag envRaw ed.ver`, and preserving
`v2IndFull0TcS3CacheReady plan`! -/
theorem v2IndFull0Tc_tcWhnf_fast_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    {plan : SfFVarStore} {budInd : VBudget} {envInd : Spec.VEnv} {lkenvTmp : LkEnv}
    {lps : List LkName}
    (hPlanWf : ∀ tdPfxNm tdNgIdx, v2IndTcEngNgenOk lkKernelFreshName tdPfxNm tdNgIdx →
      v2TcFVarStoreWf lkKernelFreshName tdPfxNm 0 tdNgIdx plan)
    (hPlanS7 : v2FvStSort7 lps (fun i => (List.replicate lps.length 1).getD i 0) plan)
    {st envRaw stRaw lh ln e : BitVec 64} {te : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {eE : LkExpr} {F : Mem 64 → Prop} {m : Mem 64}
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN rest F m)
    (hAllCd : v2ObsLctxAllCdecl H lctxN)
    (hRdy : v2IndFull0TcS3CacheReady plan budInd envInd lkenvTmp lps lkKernelFreshName H envRaw
      ed lctxN td)
    (he : LiveExprIn H e eE) (hFast : v2ObsWhnfFastTag eE = true)
    (heR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) e) :
    v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, e, ())
      (fun r m' =>
        ∃ tmpErr' H' ext' td',
          v2IndTcPost st rt pool envRaw stRaw lh ln r tmpErr' H H' ext ext' ed td'
            lctxN rest F m' ∧
          (r = 0#64 → tmpErr' ≠ 0#32) ∧
          (r ≠ 0#64 → tmpErr' = 0#32 ∧ r = e ∧ LiveExprIn H' r eE ∧
            td'.envVer = lkTcEnvVerTag envRaw ed.ver ∧
            v2IndFull0TcS3CacheReady plan budInd envInd lkenvTmp lps lkKernelFreshName H' envRaw
              ed lctxN td')) m := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  have hConj : v2ObsEnvConj Γc :=
    sfV2IndCanonPreEnv_conj L1Mod L2PlainMod semL2Plain ro hL1Wf hSemM hSemA
  have hSound := (v2Obs_canon_has_sound_preFns L1Mod L2PlainMod semL2Plain ro).1
  let P : LkHeapMap → LkDecodeTcStateData → Prop := fun Hx tdx =>
    (∃ tdPfxNm, LiveNameIn Hx tdx.ngPfx tdPfxNm ∧
      v2IndTcEngNgenOk lkKernelFreshName tdPfxNm tdx.ngIdx.toNat) ∧
    v2IndFull0TcTdOk plan budInd envInd lkenvTmp lps lkKernelFreshName Hx tdx
  have hProps := v2IndFull0Tc_tdOk_props (plan := plan) (budInd := budInd) (envInd := envInd)
    (lkenvTmp := lkenvTmp) (lps := lps) rt pool hPlanWf hPlanS7
  have hPcl : ∀ (H1 : LkHeapMap) (td1 : LkDecodeTcStateData),
      td1.ngPfx = td.ngPfx → LkHeapLeOn (HeapReach H (rcSupp (bagSingle td.ngPfx))) H H1 →
      (∀ s ∈ td1.c0.slots, s.st = 0#32) → (∀ s ∈ td1.c1.slots, s.st = 0#32) →
      (∀ s ∈ td1.c2.slots, s.st = 0#32) → (∀ s ∈ td1.c3.slots, s.st = 0#32) →
      (∀ s ∈ td1.c4.slots, s.st = 0#32) → (∀ s ∈ td1.s0.slots, s.st = 0#64) →
      (∀ s ∈ td1.s1.slots, s.st = 0#64) → P H1 td1 := by
    intro H1 td1 hNgEq hLeNg hc0 hc1 hc2 hc3 hc4 hs0 hs1
    obtain ⟨tdPfx0, hPfx0, hNg0⟩ := hRdy.2.1
    have hPfx1 : LiveNameIn H1 td1.ngPfx tdPfx0 :=
      hNgEq ▸ liveNameIn_mono_on hLeNg (heapClosed_reach H _)
        (TwoZoneReach.root (by simp only [rcSupp, bagSingle, ↓reduceIte]; omega)) hPfx0
    exact ⟨⟨tdPfx0, hPfx1, pl_ngenOk_any_idx hNg0⟩, hProps.1 H1 td1 hc0 hc1 hc2 hc3 hc4 hs0 hs1⟩
  have hPmono : ∀ {H1 H2 : LkHeapMap} {ext1 : AllocMap} {td1 : LkDecodeTcStateData} {R1 : Bag},
      sfSafeTcInv (H1, ext1) stRaw envRaw td1 → LiveLctxChainMemSafe H1 lctxN lh → LkHeapWf H2 →
      LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) R1))))) H1 H2 → P H1 td1 → P H2 td1 := by
    intro H1 H2 ext1 td1 R1 hTc1 _ hWf2 hle ⟨⟨pfx, hPfx, hNg⟩, hTd⟩
    have hPfx2 : LiveNameIn H2 td1.ngPfx pfx :=
      liveNameIn_mono_on hle (heapClosed_reach H1 _) (TwoZoneReach.root (by
        simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd, bagSingle, ↓reduceIte]; omega)) hPfx
    exact ⟨⟨pfx, hPfx2, hNg⟩, hProps.2.1 hTc1 hWf2 hle hTd⟩
  have hMemLk : lk_tc_whnf ∈ lkSfTcEngineSccMod.fns := v2Obs_fb2_mem_core_fns (by
    dsimp only [lkTcCoreRecFns]; repeat (first | exact List.mem_cons_self | apply
      List.mem_cons_of_mem))
  have hMemLean : lean__tc_whnf ∈ lkSfTcEngineSccMod.fns := v2Obs_fb2_mem_core_fns (by
    dsimp only [lkTcCoreRecFns]; repeat (first | exact List.mem_cons_self | apply
      List.mem_cons_of_mem))
  have hk5 : minFloor + 5 * stepCost ≤ maxB := by
    have h1 : 5 * stepCost ≤ sfTcSoundBudgetC 0 * (128 + 1) * stepCost :=
      Nat.mul_le_mul_right stepCost (by decide)
    omega
  have hLctx0 := hPre.2.2.2.2.2.2.2.1
  have hLhR0 := pl_lctx_lh_reach hLctx0
    (R := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))
    (fun q hq => by simp only [bagAdd]; omega)
  have hMain : v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, e, ())
      (fun r m' =>
        ∃ tmpErr' H' ext' td',
          v2IndTcPost st rt pool envRaw stRaw lh ln r tmpErr' H H' ext ext' ed td'
            lctxN rest F m' ∧
          (r = 0#64 → tmpErr' ≠ 0#32) ∧
          (r ≠ 0#64 → tmpErr' = 0#32 ∧ r = e ∧ LiveExprIn H' r eE ∧
            td'.envVer = lkTcEnvVerTag envRaw ed.ver ∧
            v2IndFull0TcS3CacheReady plan budInd envInd lkenvTmp lps lkKernelFreshName H' envRaw
              ed lctxN td')) m := by
    refine ⟨_, hSound (st, e, ()) m _ _ ?_, fun _ _ h => h⟩
    dsimp only [v2IndTcWhnfSpec]
    refine v2IndTcEng_exprWrap_any (P := P) deps api hL2Sub ro rt pool hL1Le hB128 (by decide)
      hPre (hRdy.2.2.imp_right fun h => ⟨hRdy.2.1, h⟩) hPcl
      (fun hTc1 hLc1 hWf2 hle hPx => hPmono hTc1 hLc1 hWf2 hle hPx)
      (fun tcRaw tcCap H1 td1 m1 htcNe htc8 _ _ _ hle01 hEnv1 hTc1 hVer1 hAr1 hNg1
          hLc1 hP1 hInv1 hSplit1 hm1 => ?_)
      (fun H1 td1 m1 hPost1 _ => ⟨15#32, H1, ext, td1, hPost1, fun _ => by decide,
        fun h => absurd rfl h⟩)
    have hC := sfAssemblyCore_compiledCalleeEnv sfBotCodeSpec
    have hTag := v2Obs_fb_lift_ext api ro (k := minFloor + 3 * stepCost) (Nat.le_refl _) (by omega)
      (by decide) (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has)
    have hInc := v2Obs_fb_lift_ext api ro (k := minFloor + 3 * stepCost) (Nat.le_refl _) (by omega)
      (by decide) (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.inc_has)
    have hIsLet := v2Obs_fb_lift_ext api ro (k := minFloor + 3 * stepCost) (Nat.le_refl _)
      (by omega) (by decide) (by decide) (by decide) (v2Obs_fb_lift_lower_extra 29 rfl)
    have hDec1 := v2Obs_fb_lift_ext api ro (k := minFloor + 4 * stepCost) (by omega) (by omega)
      (by decide) (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hDecExt)
    have he1 := liveExprIn_mono_on hle01 (heapClosed_reach H _) heR he
    have heR1 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach H _) hle01
      (fun _ hx => TwoZoneReach.root hx) e heR
    have heRall1 : HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) rest)))) e :=
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) heR1
    have hAllCd1 : v2ObsLctxAllCdecl H1 lctxN :=
      v2Obs_lctxAllCdecl_mono hle01 hLctx0 hLhR0 hAllCd
    have hLh1 := lkTwoZoneExt_to_liveHeapInv (by fperm hm1) hInv1.1.2.2.2.2.2.1
    have he0 : e ≠ 0#64 := liveExprIn_ne_zero he1
    let d0 : SfTcDyn := ⟨lh, ln, 0#32, 0#64, 0#64, 64#64, 128#64,
      0#32, 0#32, 0#64, 0#64, 0#64⟩
    have hLeInc : LkHeapLeOn (fun _ => True) H1 (H1.incAtN e 1) := fun q o _ hq => by
      unfold LkHeapMap.incAtN; cases hE : H1 e with
      | none => exact ⟨o, hq, rfl, rfl, rfl, rfl⟩
      | some oe =>
        by_cases hqe : q = e
        · subst hqe; rw [hq] at hE; cases hE
          have hf : (lkIncRcN o.hdr 1).tag = o.hdr.tag ∧
              (lkIncRcN o.hdr 1).other = o.hdr.other ∧
              (lkIncRcN o.hdr 1).csSz = o.hdr.csSz := by
            unfold lkIncRcN; split
            · exact ⟨rfl, rfl, rfl⟩
            · split
              · split <;> exact ⟨rfl, rfl, rfl⟩
              · split
                · exact ⟨rfl, rfl, rfl⟩
                · split <;> exact ⟨rfl, rfl, rfl⟩
          exact ⟨{ hdr := lkIncRcN o.hdr 1, cap := o.cap, pay := o.pay },
            by simp [LkHeapMap.insert], rfl, hf.1, hf.2.1, hf.2.2⟩
        · exact ⟨o, by unfold LkHeapMap.insert; simp [hqe]; exact hq, rfl, rfl, rfl, rfl⟩
    have hPres12 : LkDecodePreservesReach (H1, AllocMap.insert ext tcRaw tcCap)
        (H1.incAtN e 1, AllocMap.insert ext tcRaw tcCap)
        (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))
        (fun q => q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
          ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F mF → q ∈ mF) :=
      ⟨lkDecodePreservesOn_of_heapLeOn (hLeInc.anti fun _ _ => trivial) (fun _ _ _ hp => hp),
       hLeInc.anti fun _ _ => trivial⟩
    let Rinv1 := bagAdd (v2BagOfOptPtr lh) (bagAdd td1.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) rest)))
    have heRinv1 : HeapReach H1 (rcSupp Rinv1) e :=
      heapReach_mono_roots (fun q hq => by simp only [Rinv1, rcSupp, bagAdd] at hq ⊢; omega) heR1
    refine v2Obs_fb2_lift_l2_to_canon (as := [i64, i64]) (bs := [i64])
      (S := fun xs m' Q' _ => semAt (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
        lkSfAccHookMod.fns) (minFloor + 5 * stepCost) "lk_tc_whnf" [i64, i64] [i64] xs m' Q'
        (fun _ _ _ _ => False))
      deps hL2Sub ro hL1Le (List.mem_map_of_mem hMemLk) (by decide) (fun _ _ _ _ h => h)
      (fun xs m' Q' _ hs => deps.hSemPlainXMono _
        (v2Obs_envXFree_to_xMono (foldFnEnv_xFree _ _ _ _)) _ _ _ _ _ _ _ _
        (fun _ _ _ _ h => h.elim) (api.hsem _ _ _ _ _ _ _ _
          (api.hbmono _ (minFloor + 5 * stepCost) maxB hk5 _ _ _ _ _ _ _ hs)))
      (tcRaw, e, ()) m1 _ _ ?_
    refine api.step (k := minFloor + 5 * stepCost) hMemLk (by omega) (by omega) hk5 ?_
    rw [show minFloor + 5 * stepCost - stepCost = minFloor + 4 * stepCost by omega]
    refine lk_tc_whnf_wp _ _ (fun _ _ _ _ _ _ _ h => h) _ m1 _ _ ?_
    refine ⟨stRaw, _, by unfold sfTcMem at hm1; fperm hm1, rt, _,
      by unfold LkDecodeTcStateData.mem at hm1; fperm hm1,
      fun res m2 => res = (true, e, 0#32, ()) ∧
        (LkTwoZoneExtInv rt (H1.incAtN e 1) LkPersistMap.empty
          (AllocMap.insert ext tcRaw tcCap) ⋆
         sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64 0#32 0#32
           0#64 0#64 0#64 0#64 134217728#64 ⋆
         td1.mem (H1.incAtN e 1, AllocMap.insert ext tcRaw tcCap) stRaw rt pool envRaw ⋆
         ed.mem (H1.incAtN e 1, AllocMap.insert ext tcRaw tcCap) envRaw ⋆
         region (tcRaw + 120#64) (tcCap - 120) ⋆
         v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) m2 ∧
        v2HeapInv (H1.incAtN e 1) (rcAdd1 Rinv1 e),
      ?_, ?_⟩
    · refine api.step (k := minFloor + 4 * stepCost) hMemLean (by omega) (by omega) (by omega) ?_
      rw [show minFloor + 4 * stepCost - stepCost = minFloor + 3 * stepCost by omega]
      refine lean__tc_whnf_wp _ _ (fun _ _ _ _ _ _ _ h => h) _ m1 _ _ ?_
      refine ⟨0#32, _, by unfold sfTcMem sfKernelDiagMem at hm1; fperm hm1, ?_⟩
      dsimp only; rw [ite_eq_right (fun h : (0#32 : BitVec 32) ≠ 0#32 => h rfl)]
      have hIncDo : cInc (semAt (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
          lkSfAccHookMod.fns) (minFloor + 3 * stepCost)) e
          (fun m2 => (true, e, 0#32, ()) = (true, e, 0#32, ()) ∧
            (LkTwoZoneExtInv rt (H1.incAtN e 1) LkPersistMap.empty
              (AllocMap.insert ext tcRaw tcCap) ⋆
             sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64 0#32 0#32
               0#64 0#64 0#64 0#64 134217728#64 ⋆
             td1.mem (H1.incAtN e 1, AllocMap.insert ext tcRaw tcCap) stRaw rt pool envRaw ⋆
             ed.mem (H1.incAtN e 1, AllocMap.insert ext tcRaw tcCap) envRaw ⋆
             region (tcRaw + 120#64) (tcCap - 120) ⋆
             v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) m2 ∧
            v2HeapInv (H1.incAtN e 1) (rcAdd1 Rinv1 e)) m1 := by
        refine ⟨_, hInc (e, ()) m1 _ _ (v2HeapInv_inc hInv1 (liveExprIn_liveObjAtH he1)
          (Or.inr (Or.inr heRinv1)) (by fperm hm1) fun m2 _ hInv2 hm2 => ?_), fun _ _ h => h⟩
        refine ⟨rfl, ?_, hInv2⟩
        have hTdEq : td1.mem (H1.incAtN e 1, AllocMap.insert ext tcRaw tcCap) stRaw rt
            pool envRaw = td1.mem (H1, AllocMap.insert ext tcRaw tcCap) stRaw rt pool
            envRaw := rfl
        have hEdEq : ed.mem (H1.incAtN e 1, AllocMap.insert ext tcRaw tcCap) envRaw =
            ed.mem (H1, AllocMap.insert ext tcRaw tcCap) envRaw := rfl
        rw [hTdEq, hEdEq]; fperm hm2
      refine ⟨fun r m2 => r.1 = BitVec.ofNat 32 (lkExprTag eE) ∧ m1 = m2,
        hTag (e, ()) m1 _ _ (liveExprIn_lkObjTagSpec hLh1 he1 ⟨rfl, rfl⟩), ?_⟩
      rintro ⟨tg, ⟨⟩⟩ m2 ⟨htg, rfl⟩
      have htg' : tg = BitVec.ofNat 32 (lkExprTag eE) := htg; subst htg'
      cases eE with
      | bvar _ | mvar _ | sort _ | forallE _ _ _ _ | lit _ =>
        rw [ite_eq_left (by dsimp only [lkExprTag]; decide)]; exact hIncDo
      | fvar fid =>
        rw [ite_eq_right (by dsimp only [lkExprTag]; decide),
            ite_eq_right (by dsimp only [lkExprTag]; decide),
            ite_eq_left (show (BitVec.ofNat 32 (lkExprTag (LkExpr.fvar fid)),
              (PUnit.unit : PUnit.{1})).fst = 1#32 from rfl)]
        refine ⟨fun r m3 => r.1 = 0#32 ∧ m1 = m3,
          hIsLet (tcRaw + 8#64, e, ()) m1 _ _ (v2Obs_fb2_lctxAllCdecl_isLet0 htc8 hLh1
            hInv1 hLc1 hAllCd1 ⟨_, by unfold sfTcMem at hm1; fperm hm1⟩
            he1 heRinv1 ⟨rfl, rfl⟩), ?_⟩
        rintro ⟨il, ⟨⟩⟩ m3 ⟨rfl, rfl⟩; rw [ite_eq_left rfl]; exact hIncDo
      | const _ _ | app _ _ | lam _ _ _ _ | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ =>
        simp [v2ObsWhnfFastTag] at hFast
    · rintro ⟨ok, r, err, ⟨⟩⟩ m2 ⟨hRes, hm2, hInv2⟩
      cases hRes; simp only [Bool.true_eq_false, ↓reduceIte]
      have hBag2 : rcAdd1 Rinv1 e =
          bagAdd (v2BagOfOptPtr e) (bagAdd (v2BagOfTcTmp d0.head d0.d1 d0.d2 d0.dn)
            (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))) := by
        funext q; simp only [Rinv1, d0, v2BagOfTcTmp, rcAdd1, bagAdd, v2BagOfOptPtr,
          he0, ↓reduceIte, bagSingle, bagEmpty]
        split <;> omega
      have hInv2' := hBag2 ▸ hInv2
      have hEnv2 := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv1
        (lkDecodePreservesOn_of_heapLeOn (hLeInc.anti fun _ _ => trivial) (fun _ _ _ hp => hp))
        hInv2'.1.1
      have hTc2 := sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc1
        (lkDecodePreservesOn_of_heapLeOn (hLeInc.anti fun _ _ => trivial) (fun _ _ _ hp => hp))
      have hAr2 : v2EnvRecArityOk (H1.incAtN e 1, AllocMap.insert ext tcRaw tcCap) ed := by
        intro s rv hs hst hrv
        by_cases hes : ed.es = 0#64
        · rw [(hEnv1.2.1 hes).2.2.2.1] at hs; cases hs
        · obtain ⟨_, _, _, _, _, _, _, _, _, _, hOcc, _, _⟩ := hEnv1.2.2 hes
          obtain ⟨_, ci0, _, _, hci0, _⟩ := hOcc s hs hst
          have hEq := liveCInfoIn_func hInv2'.1.1 (liveCInfoIn_mono hLeInc hci0) hrv
          subst hEq; exact hAr1 s rv hs hst hci0
      have hP2 := hPmono (R1 := rest) hTc1 hLc1 hInv2'.1.1 (hLeInc.anti fun _ _ => trivial) hP1
      refine ⟨fun _ mx => mx = m2,
        hDec1 (rt, 1#64, ()) m2 _ _ (Or.inl (Or.inr (by
          simp [lkDecNonFreeSpec, isTaggedScalar] :
            lkDecNonFreeSpec (rt, 1#64, ()) m2 (fun _ mx => mx = m2) (fun _ _ _ _ => False)))),
        fun _ m3 hm3 => ?_⟩
      subst hm3
      have hFr2 : LkExtFramed (AllocMap.insert ext tcRaw tcCap)
          (sfTcMem tcRaw stRaw d0.head d0.numIdx pool 1#32 d0.er d0.lpP d0.recD d0.maxRecD d0.fl
             d0.err d0.pad d0.d1 d0.d2 d0.dn 0#64 134217728#64 ⋆
           td1.mem (H1.incAtN e 1, AllocMap.insert ext tcRaw tcCap) stRaw rt pool envRaw ⋆
           ed.mem (H1.incAtN e 1, AllocMap.insert ext tcRaw tcCap) envRaw ⋆
           region (tcRaw + 120#64) (tcCap - 120) ⋆
           v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) := by
        have hCellBase : ∀ {a v : BitVec 64} {m0 : Mem 64}, cell64 a v m0 → a ∈ m0 :=
          fun {a v m0} hm0 => by
            have h1 : m0 = (Int.toBytes 8 v.toInt).At a := hm0.symm
            rw [h1, ExtHashMap.mem_iff_isSome_getElem?,
              get?_At _ _ _ (by rw [Int.toBytes_length]; decide)]
            simp [BitVec.sub_self, Int.toBytes_length]
        intro q c hq mx hmx
        rcases hSplit1 q c hq with ⟨_, hEq⟩ | hEq | hEq | ⟨hne, hEq⟩ | hbuf | hF
        · subst hEq
          exact sep_mem_of_left (P := cell64 q stRaw)
            (by unfold sfTcMem at hmx; fperm hmx) (fun _ => hCellBase)
        · subst hEq
          exact sep_mem_of_left (P := cell64 q rt)
            (by unfold LkDecodeTcStateData.mem at hmx; fperm hmx) (fun _ => hCellBase)
        · subst hEq
          exact sep_mem_of_left (P := ed.mem (H1.incAtN e 1, AllocMap.insert ext tcRaw tcCap) q)
            (by fperm hmx) fun mE hmE => by
              unfold LkDecodeEnvData.mem at hmE
              by_cases hes : ed.es = 0#64
              · rw [ite_eq_left hes] at hmE; have h1 := hmE.2.2
                unfold lkEnvFullMem lkEnvStructMem at h1
                exact sep_mem_of_left (by fperm h1 : (cell64 q 0#64 ⋆ _) mE) (fun _ => hCellBase)
              · rw [ite_eq_right hes] at hmE
                cases htok : ed.tokEs with
                | none => simp only [htok] at hmE
                | some _ =>
                  simp only [htok] at hmE; have h1 := hmE.2.2
                  unfold lkEnvFullMem lkEnvStructMem at h1
                  exact sep_mem_of_left (by fperm h1 : (cell64 q ed.es ⋆ _) mE) (fun _ => hCellBase)
        · subst hEq
          exact sep_mem_of_left
            (P := ed.mem (H1.incAtN e 1, AllocMap.insert ext tcRaw tcCap) envRaw)
            (by fperm hmx) fun mE hmE => by
              unfold LkDecodeEnvData.mem at hmE; rw [ite_eq_right hne] at hmE
              cases htok : ed.tokEs with
              | none => simp only [htok] at hmE
              | some allocSz =>
                simp only [htok] at hmE; rcases hmE with ⟨hslen, hlive, hsep⟩
                have hsep' : ((lkEnvSlots ed.es ed.slots ⋆
                    UnivDecodeBridgeWpBase.lkDecodeModel.rawSlack ed.es (ed.cap.toNat * 32)
                      allocSz) ⋆
                    lkEnvFullMem envRaw ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64
                      ed.upGen) mE := by fperm hsep
                exact sep_mem_of_left hsep' fun mS hS => by
                  cases hs : ed.slots with
                  | nil =>
                    have hcap0 : ed.cap.toNat = 0 := by rw [← hslen, hs]; rfl
                    rw [hs, hcap0] at hS; simp only [lkEnvSlots, Nat.zero_mul] at hS
                    have h16 := hlive.2.2.2.1
                    dsimp only [UnivDecodeBridgeWpBase.lkDecodeModel,
                      UnivDecodeBridgeWpBase.lkDecodeRawSlack] at hS
                    simp only [BitVec.add_zero, Nat.sub_zero, emp_sep] at hS
                    exact region_mem_base (by omega) hS
                  | cons s _ =>
                    rw [hs] at hS
                    exact sep_mem_of_left (P := cell64 ed.es s.name)
                      (by unfold lkEnvSlots LkEnvSlot.atPtr at hS; fperm hS) (fun _ => hCellBase)
        · exact sep_mem_of_left
            (P := td1.mem (H1.incAtN e 1, AllocMap.insert ext tcRaw tcCap) stRaw rt pool envRaw)
            (by fperm hmx) (fun _ => UnivV2SimpleIndSafeTcAdapters.v2_cacheBufs_mem_td hbuf)
        · exact sep_mem_of_left (P := v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F)
            (by fperm hmx) hF
      refine ⟨H1.incAtN e 1, AllocMap.insert ext tcRaw tcCap, td1, d0, hPres12, hSplit1,
        hEnv2, hTc2, hAr2, hNg1, hP2, hInv2', hFr2, by fperm hm2, fun _ _ _ _ h => h, ?_⟩
      intro rOut teOut H3 m3 hPost3 hP3 h0 hne
      refine ⟨teOut, H3, AllocMap.erase (AllocMap.insert ext tcRaw tcCap) tcRaw, td1,
        hPost3, h0, fun hrNe => ?_⟩
      obtain ⟨hROutEq, rfl, hle23⟩ := hne hrNe
      have he3 : LiveExprIn H3 rOut eE := by
        rw [hROutEq]
        exact liveExprIn_mono_on hle23 (heapClosed_reach (H1.incAtN e 1) _)
          (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right he0, bagSingle, ite_true]
            omega))
          (liveExprIn_mono_on (hLeInc.anti fun _ _ => trivial) (heapClosed_reach H1 _) heR1 he1)
      have hPfxAll3 := v2ObsWire_lctxAllFvarPfx_mono hPost3.1.2 hLctx0 hLhR0 hRdy.1.2.1
      refine ⟨rfl, hROutEq, he3, hVer1,
        ⟨⟨v2ObsWire_lkKernelFreshName_ne_num, hPfxAll3,
          let ⟨nm, hnm, hng⟩ := hP3.1; ⟨nm, hnm, hng.1⟩⟩, hP3.1, Or.inr hP3.2⟩⟩
  exact hMain

/-! ## 3. `v2IndTcEngS3LctxOk` Push Across `lk_v2_ind_mk_local_for` -/

/-- Lifts `v2IndTcEngS3LctxOk` across `lk_v2_ind_mk_local_for` (shared by Stage-3 positivity and
constructor field/param loops!). -/
theorem v2IndFull0Tc_s3LctxOk_mkLoc
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    {budInd : VBudget} {envInd : Spec.VEnv} {lkenvTmp : LkEnv} {lps : List LkName}
    {rt pool st piExpr lh ln ngPfx ngIdx : BitVec 64}
    {H : LkHeapMap} {ext : AllocMap} {R : Bag} {lctxN : List (BitVec 64)}
    {un : LkName} {domE bdE : LkExpr} {bi : LkBinderInfo} {Δ : VLCtx} {A : VExpr}
    {F : Mem 64 → Prop} {m : Mem 64}
    (h168 : st + 168#64 ≠ 0#64) (h192 : st + 192#64 ≠ 0#64)
    (hNgLt : ngIdx.toNat < 0xFFFFFFFF)
    (hNoStruct : v2Obs_noStructProj lkenvTmp)
    (hOk : v2IndTcEngS3LctxOk budInd envInd lkenvTmp lps lkKernelFreshName H lctxN lh Δ)
    (hFrL : v2ObsLctxFreshAt lkKernelFreshName ngIdx H lctxN)
    (hNdL : v2ObsLctxNoDup H lctxN)
    (hPfx : LiveNameIn H ngPfx lkKernelFreshName)
    (hPi : LiveExprIn H piExpr (.forallE un domE bdE bi))
    (hDomLc : UnivTcFullCicBase.lkExprLC domE)
    (hDomNo : tcNoLitProjMData domE = true) (hDomNl : v2ObsExprNoLet domE = true)
    (hDomS7 : v2Sort7Type lps (fun i => (List.replicate lps.length 1).getD i 0) domE)
    (hDomTr : TrExprS envInd lkenvTmp lps Δ domE A)
    (hATy : ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
      ∃ u, u.eval (fun i => us.getD i 0) ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length
          (fun i => us.getD i 0) Δ.toVCtx A (.sort u))
    (hPiR : HeapReach H (rcSupp R) piExpr)
    (hInv : v2HeapInv H (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) R)))
    (hFr : LkExtFramed ext (cell64 st rt ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
      sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
      sfLocalCtxMem (st + 168#64) lh ln pool ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F) m) :
    v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) "lk_v2_ind_mk_local_for"
      [i64, i64] i64 (st, piExpr, ())
      (fun fv _ => fv ≠ 0#64 →
        ∃ (lh' : BitVec 64) (H' : LkHeapMap) (lctxN' : List (BitVec 64)),
          LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr ngPfx) R)))) H H' ∧
          LiveExprIn H' fv (.fvar (.num lkKernelFreshName ngIdx.toNat)) ∧
          LiveLctxChainMemSafe H' lctxN' lh' ∧
          v2IndTcEngS3LctxOk budInd envInd lkenvTmp lps lkKernelFreshName H' lctxN' lh'
            (Δ.pushLam (some (.num lkKernelFreshName ngIdx.toNat)) A) ∧
          (∀ id tyE, v2ObsLctxFvarTy H' lctxN' id tyE →
            (id = .num lkKernelFreshName ngIdx.toNat ∧ tyE = domE) ∨
            v2ObsLctxFvarTy H lctxN id tyE)) m := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  have hConj : v2ObsEnvConj Γc :=
    sfV2IndCanonPreEnv_conj L1Mod L2PlainMod semL2Plain ro hL1Wf hSemM hSemA
  have hExact := v2Obs_mkLocalForExact_of_canon
    deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
  have hWire := v2ObsWire_lctxOk_mkLoc deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
    h168 h192 hNgLt hOk.1 hFrL hNdL hPfx hPi hDomTr hATy hPiR hInv hFr hm
  have hEx : v2Call1 Γc "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, piExpr, ())
      (fun fv m' => ∃ lh' ln' ng' H' lctxN',
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr ngPfx) R)))) H H' ∧
        LiveLctxChainMemSafe H' lctxN' lh' ∧
        v2HeapInv H' (bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr lh')
          (bagAdd (v2BagOfOptPtr ngPfx) R))) ∧
        (fv ≠ 0#64 → ng' = ngIdx + 1#64 ∧
          LiveExprIn H' fv (.fvar (.num lkKernelFreshName ngIdx.toNat)) ∧
          lctxN' = lh' :: lctxN ∧
          v2ObsLctxFvarTy H' lctxN' (.num lkKernelFreshName ngIdx.toNat) domE) ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ cell64 st rt ⋆
         sfLocalCtxMem (st + 168#64) lh' ln' pool ⋆ sfNameGenMem (st + 192#64) ngPfx ng' ⋆ F) m')
      m :=
    v2Obs_call1_of_has hExact ⟨rt, lh, ln, pool, ngPfx, ngIdx, H, ext, R, lctxN,
      lkKernelFreshName, un, domE, bdE, bi, F, h168, h192, hNgLt, hOk.1.1, hPfx, hFrL, hNdL,
      hPi, hPiR, hInv, hFr, hm, fun _ lh' ln' ng' H' lctxN' m' hle _ hlc _ _ hinv _ hne hm' =>
        ⟨lh', ln', ng', H', lctxN', hle, hlc, hinv,
          fun hfv => let ⟨a1, a2, a3, _, a5, _⟩ := hne hfv; ⟨a1, a2, a3, a5⟩, hm'⟩⟩
  refine v2Call1_mono (v2Obs_call1_conj hConj hWire hEx)
    fun fv m' ⟨hW, lh', ln', ng', H', lctxN', hLe, hLc', hInv', hNe, hm'⟩ hfv => ?_
  obtain ⟨_, hFv, rfl, hTyHead⟩ := hNe hfv
  have hLh' : LkLiveHeapInv rt H' m' :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm') hInv'.1.2.2.2.2.2.1
  have hmLh' : ∃ R', (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
      cell64 (st + 168#64) lh' ⋆ R') m' :=
    ⟨_, by unfold sfLocalCtxMem at hm'; fperm hm'⟩
  obtain ⟨_, hWire'⟩ := hW hfv H' lh' (lh' :: lctxN) (.num lkKernelFreshName ngIdx.toNat) hFv hLc'
    hLh' hmLh'
  have hLhR := pl_lctx_lh_reach hOk.1.1 (R := bagAdd (v2BagOfOptPtr lh)
    (bagAdd (v2BagOfOptPtr ngPfx) R)) (fun q hq => by simp only [bagAdd]; omega)
  cases hLc' with
  | @cons _ dp0 np0 _ fid0 hnin0 hcNd hent0 hrest0 =>
    have hNpEq : np0 = lh := by
      cases hOk.1.1 with
      | nil => cases hrest0; rfl
      | cons _ hc1 _ _ => cases hrest0; rfl
    have hChOld : UnivTcCicUnifiedWpBase.LiveVLCtxChainWfCastB (fun k => k ≤ 8) budInd envInd
        (fun _ _ _ _ _ _ => False) lkenvTmp lps
        (fun i => (List.replicate lps.length 1).getD i 0) H' np0 Δ.entries := by
      rw [hNpEq]
      have hCh0 := hOk.2.2.1; have hLen0 := hOk.2.1; have hLc0 := hOk.1.1
      generalize Δ.entries = es at hCh0 hLen0 ⊢
      cases es with
      | nil => exact hCh0
      | cons _ _ =>
        have hne : lh ≠ 1#64 := by
          cases hLc0 with
          | nil => simp at hLen0
          | cons _ hc _ _ => exact fun h1 => by rw [h1] at hc; exact absurd hc.2.1 (by decide)
        exact UnivTcCicUnifiedWpBase.liveVLCtxChainWfCastB_mono_on hLe (heapClosed_reach H _)
          (hLhR hne) hCh0
    obtain ⟨q0, dp1, np1, idxp, fidp, unp, typ, idx0, un0, bi0, hq0, hcNd1, hcDp1, hIdx1, hFid1,
      hUn1, hTyp1⟩ := hTyHead
    have hq0Eq : q0 = lh' := by
      rcases List.mem_cons.mp hq0 with rfl | htl
      · rfl
      · have hOld : v2ObsLctxFvarTy H lctxN (.num lkKernelFreshName ngIdx.toNat) domE :=
          pl_lctxFvarTy_back hOk.1.1 hInv'.1.1 hLhR hLe
            ⟨q0, dp1, np1, idxp, fidp, unp, typ, idx0, un0, bi0, htl, hcNd1, hcDp1, hIdx1, hFid1,
             hUn1, hTyp1⟩
        obtain ⟨q', dp', np', ip', fp', up', tp', idx', un', bi', hq', hc', hcd', hi', hf', hu',
          ht'⟩ := hOld
        have hlt := hFrL q' hq' dp' np' _ _ hc'
          (Or.inl ⟨ip', fp', up', tp', idx', un', domE, bi', hcd', hi', hf', hu', ht'⟩)
          ngIdx.toNat rfl
        omega
    subst q0
    obtain ⟨_, hOs1, _⟩ := lkTwoZoneCtor_det (fun _ => Or.inr rfl) hcNd hcNd1
    injection hOs1 with hdpEq hnpEq1; injection hnpEq1 with hnpEq _; subst dp1; subst np1
    obtain ⟨uA, huALe, hATy1⟩ := hATy (List.replicate lps.length 1) List.length_replicate rfl
    have hCh' : UnivTcCicUnifiedWpBase.LiveVLCtxChainWfCastB (fun k => k ≤ 8) budInd envInd
        (fun _ _ _ _ _ _ => False) lkenvTmp lps
        (fun i => (List.replicate lps.length 1).getD i 0) H' lh'
        (Δ.pushLam (some (.num lkKernelFreshName ngIdx.toNat)) A).entries :=
      ⟨dp0, np0, idxp, fidp, unp, typ, idx0, .num lkKernelFreshName ngIdx.toNat, un0, domE, bi0, uA,
       hcNd1, hcDp1, hIdx1, hFid1, hUn1, hTyp1, rfl, hDomLc,
       fun pref _ => v2Obs_trExprCohSub_of_noStructProj hNoStruct _ _,
       hDomTr, huALe, hATy1, hChOld⟩
    have hBack : ∀ id tyE, v2ObsLctxFvarTy H' (lh' :: lctxN) id tyE →
        (id = .num lkKernelFreshName ngIdx.toNat ∧ tyE = domE) ∨
        v2ObsLctxFvarTy H lctxN id tyE := by
      intro id tyE ⟨q, dp2, np2, ip2, fp2, up2, tp2, idx2, un2, bi2, hq, hc2, hcd2, hi2, hf2, hu2,
        ht2⟩
      rcases List.mem_cons.mp hq with rfl | htl
      · obtain ⟨_, hOs, _⟩ := lkTwoZoneCtor_det (fun _ => Or.inr rfl) hcNd1 hc2
        injection hOs with hdp _; subst dp2
        obtain ⟨_, hOsD, _⟩ := lkTwoZoneCtor_det (fun _ => Or.inr rfl) hcDp1 hcd2
        injection hOsD with _ h1; injection h1 with hfp h2; injection h2 with _ h3
        injection h3 with htp _; subst fp2; subst tp2
        exact Or.inl ⟨liveNameIn_func hInv'.1.1 hf2 hFid1, liveExprIn_func hInv'.1.1 ht2 hTyp1⟩
      · exact Or.inr (pl_lctxFvarTy_back hOk.1.1 hInv'.1.1 hLhR hLe
          ⟨q, dp2, np2, ip2, fp2, up2, tp2, idx2, un2, bi2, htl, hc2, hcd2, hi2, hf2, hu2, ht2⟩)
    have hPfxAll' :
        UnivV2IndObsWireBase.v2ObsLctxAllFvarPfx lkKernelFreshName H' (lh' :: lctxN) := by
      have hOld := v2ObsWire_lctxAllFvarPfx_mono hLe hOk.1.1 hLhR hOk.2.2.2.1
      intro q hq
      rcases List.mem_cons.mp hq with rfl | htl
      · exact ⟨dp0, np0, _, hcNd1, idxp, fidp, unp, typ, _, ngIdx.toNat, hcDp1, hFid1⟩
      · exact hOld q htl
    refine ⟨lh', H', lh' :: lctxN, hLe, hFv, .cons hnin0 hcNd hent0 hrest0,
      ⟨hWire', by simp [VLCtx.pushLam, hOk.2.1], hCh', hPfxAll', fun id tyE hTy => ?_⟩, hBack⟩
    rcases hBack id tyE hTy with ⟨_, rfl⟩ | hOld
    · exact ⟨hDomS7, hDomNo, hDomNl⟩
    · exact hOk.2.2.2.2 id tyE hOld

/-! ## 4. Pure Layer-1 CIC Positivity-WHNF Condition (`v2IndFull0TcPosWhnfOk`) -/

/-- Pure Layer-1 CIC WHNF-stability condition on `.const`/`.app` terminal bodies of a constructor
field domain (`0` TC wrappers, `0` memory, NEVER assumes `IsPosField`!).
- Vacuously true for ALL non-recursive fields whose terminal body is `.fvar`/`.bvar`/`.sort`/etc.
  (including ALL fields of `False`, `True`, `PUnit.{u}`, `And`, `Or`, `Option.{u}`,
  `MyProd.{u, v}`, `MyEq.{u}`)!
- Unconditionally discharged by `v2IndFull0Tc_indApp_ne_forallE` (`gNeut ≠ gPi`) on `MyNat`,
  `MyList.{u}`, and any valid `I`-headed recursive field! -/
@[expose] def v2IndFull0TcPosWhnfOk (budInd : VBudget) (envInd : Spec.VEnv) (lkenvTmp : LkEnv)
    (lps parFids : List LkName) (vd0 : VInductDecl) (domE : LkExpr) (fi0 : Nat) : Prop :=
  let v1 := fun i => (List.replicate lps.length 1).getD i 0
  ∀ (k : Nat) (Δ : VLCtx) (curE : LkExpr) (curV wV : VExpr) (u : VLevel),
    ((∃ nm ls, curE = .const nm ls) ∨ (∃ f a, curE = .app f a)) →
    (∃ (fids : List LkName), fids.length = k ∧
      curE = (List.foldl (fun (acc : LkExpr) (fid : LkName) =>
        match acc with
        | .forallE _ _ b _ => b.instantiatePure 0 [.fvar fid] false
        | x => x) domE fids)) →
    CtxWfCastB (fun j => j ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length v1 Δ.toVCtx →
    (∀ j (_hj : j < vd0.params.length) (hjf : j < parFids.length),
      Δ.lookupFVar (parFids[j]'hjf) = some (.bvar (fi0 + k + (vd0.params.length - 1 - j)))) →
    TrExprS envInd lkenvTmp lps Δ curE curV →
    IsDefEqCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length v1
      Δ.toVCtx curV wV (.sort u) →
    (∀ A B, wV ≠ .forallE A B) ∧
    (vd0.IsPosField (fi0 + k) wV → vd0.IsPosField (fi0 + k) curV)

end

#assert_std3 v2IndFull0Tc_indApp_ne_forallE
#assert_std3 v2ObsWhnfFastTag
#assert_std3 v2IndFull0Tc_tcWhnf_fast_of_canon
#assert_std3 v2IndFull0Tc_s3LctxOk_mkLoc
#assert_std3 v2IndFull0TcPosWhnfOk

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcPosBase
