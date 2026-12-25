/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseSafe
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFullyClosedTcEasy
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsDischargePos
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseDet
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundScc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepMemSafeBase
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore2
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicClose
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Final Close — Plain & Mode-V `V2IndObsTcFamily`, `alloc_tc`/`free_tc` Bridge, &
`v2ObsWhnfPosSpec` (`SingleFile/UnivV2IndObsFinalCloseTcBridge`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **`v2Obs_liveHeapInv_expr_det`:** `0`-hypothesis concrete same-memory `LiveExprIn` determinism
   directly from `LkLiveHeapInv` via `UnivV2SoundStepLeafCloseDet.sameMem_expr_det`.
2. **Plain & Live Kissat Mode-V `V2IndObsTcFamily` Constructors (eliminating `V2IndObsTcFamily`
   as an external hypothesis!):**
   - `v2Obs_tcFamily_plain_of_lower`: Plain mode inside `sfV2IndCanonPreEnv L1Mod L2PlainMod
     semL2Plain ro` via `MR 123` (`sfTcAll7CicIn` + `V2IndObsEnsureSortSound`).
   - `v2Obs_tcFamily_modeV_of_strictAccel`: Live Kissat Mode-V inside
     `sfV2IndPreEnv ro Ψ (sfV2CanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 Ψexec ro)` directly
     from `SfStrictModeVAccelSound cfg Ψ` + `lkTcFullCicH_ind` +
     `lkTcFullRecEnv_compiled_le_sfV2CanonΓ2`!
3. **Compiled `lk_sf_v2_alloc_tc` / `lk_sf_v2_free_tc` Semantic Bridge
   (`v2Obs_canon_has_alloc_free_err_dec`, `v2Obs_allocFreeTc_bridge_of_canon`):**
   discharges ALL compiled C0 execution of `lk_sf_v2_alloc_tc`, `lk_sf_v2_free_tc`,
   `v2IndTcExprTail` (`lk_dec` + `lk_sf_v2_tc_err_to_ad_err`), AND `rE' = rE` (via
   `v2Obs_liveHeapInv_expr_det`) directly inside `sfV2IndCanonPreEnv`!
4. **Compiled All-5-Easy-Tag WHNF & `v2ObsWhnfPosSpec` Discharge
   (`v2Obs_whnfEasyTag_of_canon`, `v2Obs_whnfPos_of_canon`):**
   discharges `lk_v2_ind_tc_whnf` on all 5 easy tags (`bvar`, `mvar`, `sort`, `forallE`, `lit`)
   directly from 2-step `api.hstep` on `lk_tc_whnf_wp` → `lean__tc_whnf_wp`, and discharges
   `v2ObsWhnfPosSpec` directly on `sfV2IndCanonPreEnv`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalCloseTcBridge

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.LeanObj Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsEnv Env.InductiveCicBridge
open Env.QuotProofs (SpecMono)
open TypeChecker.Engine TypeChecker.Whnf TypeChecker.Infer TypeChecker.DefEq
open TypeChecker.EngineWpCore TypeChecker.EngineWpCore2
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic TypeChecker.EngineWpState
open Spec Spec.Model Spec.TcEnvMetaCastCore
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL2Plain
open FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase
open UnivArenaDriverWpBase (sfCanonΓL1_has_dec_ext_core)
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkTwoZoneExt_to_liveHeapInv
  lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf)
open UnivTcDefEqDeltaWpBase (LiveFootprint BorrowStepH FreshOwnedH liveFootprint_mono_on
  liveFootprint_reach liveExprIn_liveObjAtH)
open UnivTcFullCicBase (TcCastMeta TrExprCohSub denVOfHC lkExprLC)
open UnivTcFullCicCic (TcLowerCicInvH fullFailH fullWrapExpEH)
open UnivTcFullCicCic2 (TcLowerDeepInvH)
open UnivTcFullCicCic3 (TcLowerDefEqInvH)
open UnivTcFullCicClose (lkTcFullCicH_ind)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp)
open UnivTcTotalTermBase (LiveLctxChainMemSafe)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC sfTcNonRecDepth sfTcSound_kBudget_mono
  sfTcSound_steps_le_C)
open UnivTcBudgetStepSoundLift (sfTcCompiledExtEnv)
open UnivTcBudgetStepSoundScc (sfLiveTree sfCheckDisj5 sfBudSccCovers_b)
open UnivTcBudgetStepSoundTop (sfTcAll7CicIn)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst lkTcFullRecMod_fns_sub_lkSfTcEngineSccMod)
open UnivModeVAccelStrictBase (SfStrictModeVAccelSound)
open UnivV2AccelSoundL2Lift (sfV2CanonΨ1b sfV2CanonΓ2 lkTcFullRecEnv_compiled_le_sfV2CanonΓ2)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundTop
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafeTop
open UnivV2CapstoneMemSafe
open UnivV2SoundStepLeafCloseDet (LkCoreObjsRo lkLiveHeapInvCore_iff_at
  lkLiveHeapInvCoreAt_split_mObj sameMem_expr_det)
open UnivV2IndObsBase UnivV2IndObsDischargePos
open UnivV2IndObsCalleesCloseEnv UnivV2IndObsCalleesCloseSafe
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2IndObsFinalCloseTcBridge leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain

/-! ## 1. Concrete `0`-Hypothesis Same-Memory `LiveExprIn` Determinism -/

public section

/-- Concrete `0`-hypothesis `LiveExprIn` determinism on any two `LkLiveHeapInv` realizations of
the same memory `m` (via `UnivV2SoundStepLeafCloseDet.sameMem_expr_det`). -/
theorem v2Obs_liveHeapInv_expr_det {rt : BitVec 64} {H1 H2 : LkHeapMap} {m : Mem 64}
    {p : BitVec 64} {e1 e2 : LkExpr}
    (h1 : LkLiveHeapInv rt H1 m) (h2 : LkLiveHeapInv rt H2 m)
    (he1 : LiveExprIn H1 p e1) (he2 : LiveExprIn H2 p e2) : e1 = e2 := by
  obtain ⟨F1, hm1⟩ := h1
  obtain ⟨F2, hm2⟩ := h2
  have hm1' : ∃ live1, (UnivV2SoundStepLeafCloseDet.LkLiveHeapInvCoreAt rt H1 live1 ⋆ F1) m := by
    obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp hm1
    obtain ⟨lv1, hA'⟩ := lkLiveHeapInvCore_iff_at.mp hA
    exact ⟨lv1, sep_iff.mpr ⟨mA, mB, hu, hd, hA', hB⟩⟩
  have hm2' : ∃ live2, (UnivV2SoundStepLeafCloseDet.LkLiveHeapInvCoreAt rt H2 live2 ⋆ F2) m := by
    obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp hm2
    obtain ⟨lv2, hA'⟩ := lkLiveHeapInvCore_iff_at.mp hA
    exact ⟨lv2, sep_iff.mpr ⟨mA, mB, hu, hd, hA', hB⟩⟩
  obtain ⟨_, hm1At⟩ := hm1'
  obtain ⟨_, hm2At⟩ := hm2'
  obtain ⟨_, _, mObj1, hRo1, hmSp1, _⟩ := lkLiveHeapInvCoreAt_split_mObj hm1At
  obtain ⟨_, _, mObj2, hRo2, hmSp2, _⟩ := lkLiveHeapInvCoreAt_split_mObj hm2At
  exact sameMem_expr_det hRo1 hRo2 (by fperm hmSp1) (by fperm hmSp2) he1 he2

end

/-! ## 2. Plain & Live Kissat Mode-V `V2IndObsTcFamily` Constructors -/

private theorem tb_ext_mem_by_any (ex : Extern)
    (h : (lkTcFullRecExterns.any fun e =>
      e.name == ex.name && Ty.listBeq e.as ex.as && Ty.listBeq e.rs ex.rs) = true) :
    ex ∈ lkTcFullRecMod.externs := by
  obtain ⟨e, he, heq⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at heq
  rcases e with ⟨nm, as, rs⟩; rcases ex with ⟨nm', as', rs'⟩
  rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩; exact he

private theorem tb_ensureSortCore_anyTy
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext fl}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hwhnf : ∀ {H S Fr k Δ lps e eE e' A m Q}, k ≤ fl → okV lps →
      invH H Fr Δ lps k m → LiveFootprint H S → S e → LiveExprIn H e eE → lkExprLC eE →
      TrExprCohSub InBound bud env oc lkenv lps v Δ eE → TrExprS env lkenv lps Δ eE e' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
      (∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (ok = true → FreshOwnedH H H' S r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) →
        Q (ok, r, err, ()) m') →
      lkTcFullRecEnv Γext (kBudget M k 2 (lkMDataDepth eE)) "lean__tc_whnf"
        [i64, i64, i64] [.bool, i64, i32] (rt, tc, e, ()) m Q (fun _ _ _ _ => False))
    {H S Fr k Δ lps e e' s A m Q} (hk : k ≤ fl) (hv : okV lps)
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e) (hSs : s = 0#64 ∨ S s)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A)
    (hQ : ∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
          lkLevelToVLevel lps uE = some u' ∧ InBound (u'.eval v) ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort u') A) →
      Q (ok, r, err, ()) m') :
    lkTcFullRecEnv Γext (kBudget M k 3 0) "lean__tc_ensure_sort_core"
      [i64, i64, i64, i64] [.bool, i64, i32] (rt, tc, e, s, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨eE, hdE, hlc, hcoh, htrE⟩ := hd
  have hmem : lean__tc_ensure_sort_core ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  have hmemW : lean__tc_whnf ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by
      dsimp only [lkTcCoreRecFns]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hlt : kBudget M k 2 (lkMDataDepth eE) ≤ kBudget M k 3 0 - 1 :=
    kBudget_sub1_rank (by omega) (hs.inv_mdata_le hm hdE)
  have hpos := kBudget_pos M k 3 0
  rw [show kBudget M k 3 0 = (kBudget M k 3 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_ensure_sort_core) hmem ?_
  dsimp only [lkTcCoreStepEnv, leanTcEnsureSortCoreSpec]
  refine cCall_fullRec_ext (ex := Extern.mk "lk_obj_tag" [i64] [i32])
    (tb_ext_mem_by_any _ (by decide))
    (hs.tag_ok H Fr Δ lps k e eE m _ hm hdE fun t m1 hm1 h3 _ _ _ _ _ _ _ _ _ _ => ?_)
  dsimp only; by_cases ht : t = 3#32
  · rw [ite_eq_left ht]; obtain ⟨uE, rfl⟩ := h3 ht
    cases htrE with
    | sort huL =>
      have hBu : InBound (VLevel.eval v _) := hmE.inBound_wf.2.2 (Nat.le_succ _) (hmE.sort_inv heT)
      exact cCall_fullRec_ext (ex := Extern.mk "lk_inc" [i64] [])
        (tb_ext_mem_by_any _ (by decide))
        (hs.inc_ok H S Fr Δ lps k e m1 _ hm1 hfp (liveExprIn_liveObjAtH hdE)
          fun H2 m2 hbr2 hfrE hm2 =>
            hQ true e 0#32 H2 m2 hbr2 hm2 fun _ =>
              ⟨hfrE, uE, _, lkLevelToVLevel_wf huL,
               liveExprIn_mono_on hbr2.1 hfp.1 hSe hdE, huL, hBu, heT⟩)
  · rw [ite_eq_right ht]
    refine cCall_fullRec_fn hlt hmemW
      (hwhnf hk hv hm1 hfp hSe hdE hlc hcoh htrE heT fun ok nw err H2 m2 hbr2 hm2 hnw => ?_)
    dsimp only; cases ok
    · simp only [↓reduceIte]; exact hQ false 0#64 err H2 m2 hbr2 hm2 fun hc => by cases hc
    · simp only [Bool.true_eq_false, ↓reduceIte]
      obtain ⟨hfrNw, nw', ⟨nwE, hdnwE, _, _, htrNw⟩, hdeq⟩ := hnw rfl
      refine cCall_fullRec_ext (ex := Extern.mk "lk_obj_tag" [i64] [i32])
        (tb_ext_mem_by_any _ (by decide))
        (hs.tag_ok H2 Fr Δ lps k nw nwE m2 _ hm2 hdnwE fun t2 m3 hm3 h3' _ _ _ _ _ _ _ _ _ _ => ?_)
      dsimp only; by_cases ht2 : t2 = 3#32
      · rw [ite_eq_left ht2]; obtain ⟨uE, rfl⟩ := h3' ht2
        cases htrNw with
        | sort huL =>
          have hBu := hmE.inBound_wf.2.2 (Nat.le_succ _)
            (hmE.sort_inv (IsDefEqCastB.trans (IsDefEqCastB.symm hdeq) hdeq))
          exact hQ true nw 0#32 H2 m3 hbr2 hm3 fun _ =>
            ⟨hfrNw, uE, _, lkLevelToVLevel_wf huL, hdnwE, huL, hBu, hdeq⟩
      · rw [ite_eq_right ht2]
        have hfp2 := liveFootprint_mono_on hfp hbr2.1
        let Snw := HeapReach H2 (fun p => S p ∨ p = nw)
        have hfpSnw : LiveFootprint H2 Snw :=
          liveFootprint_reach (hs.inv_noDangling hm3) fun p hp =>
            hp.elim (hfp2.2 p) (· ▸ liveExprIn_liveObjAtH hdnwE)
        refine fullFailH hs hm3 hfpSnw (hSs.elim Or.inl (hfp2.2 s)) (Or.inl rfl) (Or.inl rfl)
          fun ec H4' m4 hbr4' hm4 => ?_
        have hfrNw4 := UnivTcFullCicBase.freshOwnedH_comp_borrow hfp
          (fun _ hp => TwoZoneReach.root (Or.inl hp)) (TwoZoneReach.root (Or.inr rfl))
          (hs.inv_wf hm4) (hs.inv_noDangling hm4) hfrNw hbr4'
        exact cCall_fullRec_ext (ex := Extern.mk "lk_dec" [i64, i64] [i32])
          (tb_ext_mem_by_any _ (by decide))
          (hs.dec_drop_ok H4' S Fr Δ lps k nw m4 _ hm4 (liveFootprint_mono_on hfp hfrNw4.1.1)
            hfrNw4.2.1 fun _ H5 m5 hst5 hm5 =>
              hQ false 0#64 ec H5 m5
                (UnivTcFullCicBase.freshOwnedH_drop_to_borrow hfp (hs.inv_wf hm4)
                  (hs.inv_noDangling hm4) (hs.inv_wf hm5) (hs.inv_noDangling hm5) hfrNw4 hst5)
                hm5 fun hc => by cases hc)

private theorem tb_sfV2IndPreEnv_base_le {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env}
    {nm : Sym} {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (hNotIn : nm ∉ sfV2IndPreFns.map Fn.name)
    (h : Γ nm as bs xs m Q (fun _ _ _ _ => False)) :
    sfV2IndPreEnv ro Ψ Γ nm as bs xs m Q X := by
  unfold sfV2IndPreEnv
  rw [foldFnEnv_eq_of_not_mem hNotIn]
  exact h

private theorem tb_l2Fn_not_in_preFns {fn : Fn} (hfn : fn ∈ lkTcFullRecMod.fns) :
    fn.name ∉ sfV2IndPreFns.map Fn.name := fun hmem => by
  have hchk : (lkTcFullRecMod.fns.map Fn.name).all
      (fun s => !(sfV2IndPreFns.map Fn.name).contains s) = true := by decide
  have h1 := List.all_eq_true.mp hchk fn.name (List.mem_map_of_mem hfn)
  simp only [Bool.not_eq_true'] at h1
  rw [List.contains_iff_mem.mpr hmem] at h1; cases h1

public section

/-- **Plain-Mode `V2IndObsTcFamily` Constructor (`v2Obs_tcFamily_plain_of_lower`):**
constructs `V2IndObsTcFamily` directly inside `sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro`
from compiled `MR 123` `sfTcAll7CicIn` + `V2IndObsEnsureSortSound` (`v2IndObsTcFamily_of_mr123`)!
-/
theorem v2Obs_tcFamily_plain_of_lower
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {Frame : Type} {InBound : Nat → Prop} {budSub : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {lps : List LkName} {okInd : List Nat → Prop} {okV : List LkName → Prop}
    {rt pool stRaw : BitVec 64}
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    (hNonEmpty : ∃ us0, us0.length = lps.length ∧ okInd us0)
    (hOkV : okV lps)
    (hAllTc : ∀ us, us.length = lps.length → okInd us →
      let v := fun i => us.getD i 0
      TcCastMeta InBound budSub env oc lkenv ∧
      ∀ tc : BitVec 64,
        TcLowerCicInvH Frame InBound budSub env oc lkenv v okV rt pool stRaw tc (invH v tc) 0
          (sfTcCompiledExtEnv sfBotCodeSpec) ∧
        TcLowerDeepInvH Frame InBound budSub env oc lkenv v okV rt pool stRaw tc (invH v tc)
          (sfTcCompiledExtEnv sfBotCodeSpec) ∧
        TcLowerDefEqInvH Frame InBound budSub env oc lkenv v okV rt pool stRaw tc (invH v tc)
          (sfTcCompiledExtEnv sfBotCodeSpec)) :
    V2IndObsTcFamily InBound budSub env oc lkenv lps okInd okV invH
      (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) :=
  v2IndObsTcFamily_of_mr123 deps api hL2Sub ro hL1Le hB128 hNonEmpty hOkV hAllTc

/-- **Live Kissat Mode-V `V2IndObsTcFamily` Constructor (`v2Obs_tcFamily_modeV_of_strictAccel`):**
constructs `V2IndObsTcFamily` directly inside LIVE Mode-V
`sfV2IndPreEnv ro Ψ (sfV2CanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 Ψexec ro)` from
`SfStrictModeVAccelSound cfg Ψ` + compiled `lkTcFullCicH_ind` (`M = 0, fl = 128`,
`minFloor + 26 * 129 * stepCost ≤ maxB`, LIVE `Ψ ≤ sfV2CanonΨ1b` binding `"lk_sf_v2_accel_cb"`),
eliminating `V2IndObsTcFamily` as an external hypothesis in BOTH Plain AND Mode-V! -/
theorem v2Obs_tcFamily_modeV_of_strictAccel
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (Ψexec : CodeSpecEnv) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, Env.QuotProofs.SpecMono (Ψ p as bs))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E →
      sfV2CanonΨ1b L1Mod L2PlainMod semL2Plain Ψexec ro p a b x m0 P E)
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {Frame : Type} {budSub : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {lps : List LkName} {okInd : List Nat → Prop} {okV : List LkName → Prop}
    {rt pool stRaw : BitVec 64}
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    (hNonEmpty : ∃ us0, us0.length = lps.length ∧ okInd us0)
    (hOkV : okV lps)
    (hAllTc : ∀ us, us.length = lps.length → okInd us →
      let v := fun i => us.getD i 0
      TcCastMeta (fun k => k ≤ 8) budSub env oc lkenv ∧
      ∀ tc : BitVec 64,
        (∃ cfg : UnivTcCicUnifiedWpBase.SfUnifiedTcCfg (fun k => k ≤ 8) budSub env oc lkenv v okV,
          cfg.base.tc = tc ∧ SfStrictModeVAccelSound cfg Ψ) ∧
        TcLowerCicInvH Frame (fun k => k ≤ 8) budSub env oc lkenv v okV rt pool stRaw tc
          (invH v tc) 0 (sfTcCompiledExtEnv Ψ) ∧
        TcLowerDeepInvH Frame (fun k => k ≤ 8) budSub env oc lkenv v okV rt pool stRaw tc
          (invH v tc) (sfTcCompiledExtEnv Ψ) ∧
        TcLowerDefEqInvH Frame (fun k => k ≤ 8) budSub env oc lkenv v okV rt pool stRaw tc
          (invH v tc) (sfTcCompiledExtEnv Ψ)) :
    V2IndObsTcFamily (fun k => k ≤ 8) budSub env oc lkenv lps okInd okV invH
      (sfV2IndPreEnv ro Ψ (sfV2CanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 Ψexec ro)) := by
  let Γmv := sfV2IndPreEnv ro Ψ (sfV2CanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 Ψexec ro)
  have hLift : ∀ {fn : Fn} {rk k : Nat} {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs}
      {X : XPost}, fn ∈ lkTcFullRecMod.fns → rk ≤ 6 → k ≤ 128 →
      lkTcFullRecEnv (sfTcCompiledExtEnv Ψ) (kBudget 0 k rk 0) fn.name fn.as fn.rs
        xs m Q (fun _ _ _ _ => False) → Γmv fn.name fn.as fn.rs xs m Q X := by
    intro fn rk k xs m Q X hfn hrk hk hrec
    have hm1 := sfTcSound_kBudget_mono (M := 0) (rk := rk) hk
    have hSte := sfTcSound_steps_le_C 0 128 6 (by decide)
    have hB : minFloor + (sfTcNonRecDepth + kBudget 0 k rk 0) * stepCost ≤ maxB := by
      have hle1 : kBudget 0 k rk 0 ≤ kBudget 0 128 6 0 := by
        unfold kBudget at hm1 ⊢; have := Nat.mul_le_mul_right 2 hrk; omega
      have h1 : sfTcNonRecDepth + kBudget 0 k rk 0 ≤ sfTcSoundBudgetC 0 * (128 + 1) := by omega
      have := Nat.mul_le_mul_right stepCost h1; omega
    exact tb_sfV2IndPreEnv_base_le (tb_l2Fn_not_in_preFns hfn)
      (lkTcFullRecEnv_compiled_le_sfV2CanonΓ2 deps api hL2Sub Ψexec ro hL1Le hΨM hΨLe hB hfn hrec)
  refine ⟨hNonEmpty, hOkV, fun us hlen hok => ?_⟩
  obtain ⟨hmE, hLow⟩ := hAllTc us hlen hok
  refine ⟨hmE, fun tc => ?_⟩
  obtain ⟨_, hs, hdI, hdE⟩ := hLow tc
  have hfull := lkTcFullCicH_ind hmE hs hdI hdE 128
  have hMem : ∀ {fn : Fn}, fn ∈ lkTcCoreRecFns → fn ∈ lkTcFullRecMod.fns := lkTcFullRecMod_mem_core
  have hAll7 : sfTcAll7CicIn (fun k => k ≤ 8) budSub env oc lkenv (fun i => us.getD i 0) okV tc
      (invH (fun i => us.getD i 0) tc) 128 Γmv :=
    ⟨fun hk hv hm hfp hSe hd heT => hLift (fn := lk_tc_whnf)
        (hMem (by dsimp only [lkTcCoreRecFns]
                  repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
        (by decide) hk
        (hfull.lkWhnf_ok hk hv hm hfp hSe hd heT fun _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩),
      fun hk hv hm hfp hSe hd hlc hpre => hLift (fn := lk_tc_infer)
        (hMem (by dsimp only [lkTcCoreRecFns]
                  repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
        (by decide) hk
        (hfull.lkInfer_ok hk hv hm hfp hSe hd hlc hpre fun _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩),
      fun hk hv hm hfp hSt hSs hdt hds hlcT hlcS hcohT hcohS htrT htrS hp =>
        hLift (fn := lk_tc_is_def_eq)
          (hMem (by dsimp only [lkTcCoreRecFns]
                    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
          (by decide) hk
          (hfull.lkIsDefEq_ok hk hv hm hfp hSt hSs hdt hds hlcT hlcS hcohT hcohS htrT htrS hp
            fun _ H' _ hbr hm' h =>
              ⟨H', hbr, hm', fun h1 => h (by rw [h1]; decide) (by rw [h1]; decide)⟩),
      fun hk hv hm hfp hSe hd hdlp hΔ hLvlB => hLift (fn := lk_tc_check)
        (hMem (by dsimp only [lkTcCoreRecFns]
                  repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
        (by decide) hk
        (hfull.lkCheck_ok hk hv hm hfp hSe hd hdlp hΔ hLvlB
          fun _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩),
      fun {H S Fr k Δ lps' _ _ x' _ _ _ _} hk hv hm hfp hSe hSs hd hBw hx heT =>
        let P (H' : LkHeapMap) (r : BitVec 64) : Prop := FreshOwnedH H H' S r ∧
          ∃ uE u', u'.WF lps'.length ∧ LiveExprIn H' r (.sort uE) ∧
            lkLevelToVLevel lps' uE = some u' ∧ u'.eval (fun i => us.getD i 0) ≤ 8 ∧
            HasTypeCastB (fun k => k ≤ 8) budSub env oc lps'.length (fun i => us.getD i 0)
              Δ.toVCtx x' (.sort u')
        ⟨hLift (fn := lk_tc_ensure_sort_core) (rk := 4)
          (hMem (by dsimp only [lkTcCoreRecFns]
                    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
          (by decide) hk
          (hfull.lkEnsureSortCore_ok (Q := fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧
            invH (fun i => us.getD i 0) tc H' Fr Δ lps' k m' ∧ (r ≠ 0#64 → P H' r))
            hk hv hm hfp hSe hSs hd hBw heT
            fun _ H' _ hbr hm' h => ⟨H', hbr, hm', fun hr =>
              let ⟨hfr, uE, u', hdu, huL, hBu, hdeq⟩ := h hr
              ⟨hfr, uE, u', lkLevelToVLevel_wf huL, hdu, huL, hBu, .defeq hBw hdeq hx⟩⟩),
         hLift (fn := lk_tc_ensure_sort) (rk := 5)
          (hMem (by dsimp only [lkTcCoreRecFns]
                    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
          (by decide) (Nat.le_refl 128) (by
            have hWrap := hfull.ensureSort_ok
              (Q := fun (ok, r, _, ()) m' => ∃ H', BorrowStepH S H H' ∧
              invH (fun i => us.getD i 0) tc H' Fr Δ lps' k m' ∧ (ok = true → P H' r))
              hk hv hm hfp hSe hSs hd hBw heT
              fun _ _ _ H' _ hbr hm' h => ⟨H', hbr, hm', fun hok =>
                let ⟨hfr, uE, u', hdu, huL, hBu, hdeq⟩ := h hok
                ⟨hfr, uE, u', lkLevelToVLevel_wf huL, hdu, huL, hBu, .defeq hBw hdeq hx⟩⟩
            have hpos := kBudget_pos 0 128 5 0
            rw [show kBudget 0 128 5 0 = (kBudget 0 128 5 0 - 1) + 1 by omega]
            refine lkTcFullRecEnv_core_intro (fn := lk_tc_ensure_sort)
              (by dsimp only [lkTcCoreRecFns]
                  repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)) ?_
            dsimp only [lkTcCoreStepEnv, lkTcEnsureSortSpec]
            have hLe : kBudget 0 k 4 0 ≤ kBudget 0 128 5 0 - 1 := by
              have hm1 := sfTcSound_kBudget_mono (M := 0) (rk := 4) hk
              unfold kBudget at hm1 ⊢; omega
            exact fullWrapExpEH hs hLe lean__tc_ensure_sort
              (hMem (by dsimp only [lkTcCoreRecFns]
                        repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
              _ rfl hm hfp (fun _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩) hWrap)⟩,
      fun hk hv hm hfp hSe hd hlc hpre => hLift (fn := lk_tc_is_prop)
        (hMem (by dsimp only [lkTcCoreRecFns]
                  repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
        (by decide) hk
        (hfull.lkIsProp_ok hk hv hm hfp hSe hd hlc hpre
          fun _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩)⟩
  refine ⟨hAll7, ?_⟩
  intro H S Fr k Δ lps' e s e' A m X hk hv hm hfp hSe hSs hd heT
  have hWrap : lkTcFullRecEnv (sfTcCompiledExtEnv Ψ) (kBudget 0 k 4 0)
      "lean__tc_ensure_sort" [i64, i64, i64, i64] [.bool, i64, i32] (rt, tc, e, s, ()) m
      (fun (ok, r, _, ()) m' => ∃ H', BorrowStepH S H H' ∧
        invH (fun i => us.getD i 0) tc H' Fr Δ lps' k m' ∧
        (ok = true → FreshOwnedH H H' S r ∧
          ∃ uE u', u'.WF lps'.length ∧ LiveExprIn H' r (.sort uE) ∧
            lkLevelToVLevel lps' uE = some u' ∧ u'.eval (fun i => us.getD i 0) ≤ 8 ∧
            IsDefEqCastB (fun k => k ≤ 8) budSub env oc lps'.length (fun i => us.getD i 0)
              Δ.toVCtx e' (.sort u') A)) (fun _ _ _ _ => False) := by
    have hpos := kBudget_pos 0 k 4 0
    rw [show kBudget 0 k 4 0 = (kBudget 0 k 4 0 - 1) + 1 by omega]
    refine lkTcFullRecEnv_core_intro (fn := lean__tc_ensure_sort)
      (by dsimp only [lkTcCoreRecFns]
          repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)) ?_
    dsimp only [lkTcCoreStepEnv, leanTcEnsureSortSpec]
    have hlt : kBudget 0 k 3 0 ≤ kBudget 0 k 4 0 - 1 := kBudget_sub1_rank (by omega) (Nat.le_refl _)
    exact cCall_fullRec_fn hlt
      (hMem (by dsimp only [lkTcCoreRecFns]
                repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
      (tb_ensureSortCore_anyTy (Q := fun (ok, r, _, ()) m' => ∃ H', BorrowStepH S H H' ∧
        invH (fun i => us.getD i 0) tc H' Fr Δ lps' k m' ∧
        (ok = true → FreshOwnedH H H' S r ∧
          ∃ uE u', u'.WF lps'.length ∧ LiveExprIn H' r (.sort uE) ∧
            lkLevelToVLevel lps' uE = some u' ∧ u'.eval (fun i => us.getD i 0) ≤ 8 ∧
            IsDefEqCastB (fun k => k ≤ 8) budSub env oc lps'.length (fun i => us.getD i 0)
              Δ.toVCtx e' (.sort u') A)) hmE hs hfull.whnf_ok hk hv hm hfp hSe hSs hd heT
        fun _ _ _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩)
  refine hLift (fn := lk_tc_ensure_sort) (rk := 5)
    (hMem (by dsimp only [lkTcCoreRecFns]
              repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (by decide) (Nat.le_refl 128) ?_
  have hpos5 := kBudget_pos 0 128 5 0
  rw [show kBudget 0 128 5 0 = (kBudget 0 128 5 0 - 1) + 1 by omega]
  refine lkTcFullRecEnv_core_intro (fn := lk_tc_ensure_sort)
    (by dsimp only [lkTcCoreRecFns]
        repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)) ?_
  dsimp only [lkTcCoreStepEnv, lkTcEnsureSortSpec]
  have hLe : kBudget 0 k 4 0 ≤ kBudget 0 128 5 0 - 1 := by
    have hm1 := sfTcSound_kBudget_mono (M := 0) (rk := 4) hk; unfold kBudget at hm1 ⊢; omega
  exact fullWrapExpEH hs hLe lean__tc_ensure_sort
    (hMem (by dsimp only [lkTcCoreRecFns]
              repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    _ rfl hm hfp (Q := fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧
      invH (fun i => us.getD i 0) tc H' Fr Δ lps' k m' ∧
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        ∃ uE u', u'.WF lps'.length ∧ LiveExprIn H' r (.sort uE) ∧
          lkLevelToVLevel lps' uE = some u' ∧ u'.eval (fun i => us.getD i 0) ≤ 8 ∧
          IsDefEqCastB (fun k => k ≤ 8) budSub env oc lps'.length (fun i => us.getD i 0)
            Δ.toVCtx e' (.sort u') A))
    (fun _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩) hWrap

end

/-! ## 3. Compiled `lk_sf_v2_alloc_tc` / `lk_sf_v2_free_tc` Semantic Bridge -/

private def tb_preFnNames : List Sym :=
  ["lk_sf_v2_tc_err_to_ad_err", "lk_sf_v2_sync_ctx_env", "lk_sf_v2_alloc_tc", "lk_sf_v2_free_tc",
   "lk_v2_ind_dec_arr", "lk_v2_ind_mk_short_str", "lk_v2_ind_mk_short_name",
   "lk_v2_ind_name_in_list", "lk_v2_ind_check_dup_lparams", "lk_v2_ind_check_no_mvar_fvar",
   "lk_v2_ind_mk_app_n", "lk_v2_ind_has_occ",
   "lk_v2_ind_tc_whnf", "lk_v2_ind_tc_infer", "lk_v2_ind_tc_check",
   "lk_v2_ind_tc_ensure_sort", "lk_v2_ind_tc_is_def_eq",
   "lk_v2_ind_mk_local_for", "lk_v2_ind_is_valid_app",
   "lk_v2_ind_check_positivity", "lk_v2_ind_is_rec_arg",
   "lk_v2_ind_destroy", "lk_v2_ind_add_const",
   "lk_v2_ind_check_type", "lk_v2_ind_check_flags_and_elim",
   "lk_v2_ind_check_ctors", "lk_v2_ind_declare_ind_ctors",
   "lk_v2_ind_build_minor", "lk_v2_ind_build_rule",
   "lk_v2_ind_declare_rec", "lk_v2_ind_check_rec"]

private theorem tb_wp_to_wpRoInd {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as rs : List Ty} {f : Func as rs} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.wp Γ f xs m Q X) : Func.wpRoInd ro Γ Ψ f xs m Q X :=
  wpRoInd_conseq
    ⟨⟨fun _ _ h0 => by simp [RoState.empty] at h0,
      fun _ _ h0 => by simp [RoState.empty] at h0⟩,
     fun _ _ h0 => by simp [RoState.empty] at h0⟩
    (fun _ _ _ _ _ _ _ hg => hg) (fun _ _ _ _ _ _ _ hp => False.elim hp)
    (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m ((wp_iff_wpRoInd_empty _ m).mp h)

private theorem tb_ext_self {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {f : Fn}
    {S : Spec f.as f.rs} (hxf : S.XFree)
    (hwp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wp Γ f.body xs m Q (fun _ _ _ _ => False)) :
    (extendFnEnv ro Ψ Γ f).Has f.name S := fun xs m Q X hs => by
  dsimp only [extendFnEnv]; rw [ite_eq_left rfl]
  exact ⟨rfl, rfl, tb_wp_to_wpRoInd (hwp xs m Q (hxf xs m Q X (fun _ _ _ _ => False) hs))⟩

private theorem tb_ext_prev {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {f : Fn}
    {g : Sym} {as rs : List Ty} {S : Spec as rs} (hxf : S.XFree)
    (h : Γ.Has g S) (hne : g ≠ f.name) :
    (extendFnEnv ro Ψ Γ f).Has g S := fun xs m Q X hs => by
  dsimp only [extendFnEnv]; rw [ite_eq_right hne]
  exact h xs m Q (fun _ _ _ _ => False) (hxf xs m Q X (fun _ _ _ _ => False) hs)

private theorem tb_ext_fn_many {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {fs : List Fn}
    {g : Sym} {as rs : List Ty} {S : Spec as rs} (hxf : S.XFree)
    (h : Γ.Has g S) (hnot : (fs.map Fn.name).contains g = false) :
    (fs.foldl (extendFnEnv ro Ψ) Γ).Has g S := by
  induction fs generalizing Γ with
  | nil => exact h
  | cons f fs ih =>
    simp only [List.map_cons, List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnot
    exact ih (tb_ext_prev hxf h hnot.1) hnot.2

private theorem tb_foldFnEnv_eq_foldl (ro : RoState) (Ψ : CodeSpecEnv) (Γ : Env)
    (fs : List Fn) (g : Sym) (as rs : List Ty) (xs : Tup Val as) (m : Mem 64)
    (Q : Post rs) (X : XPost) (hne : fs ≠ []) :
    foldFnEnv ro Ψ Γ fs g as rs xs m Q X =
      (fs.foldl (extendFnEnv ro Ψ) Γ) g as rs xs m Q X := by
  cases fs with
  | nil => exact absurd rfl hne
  | cons f rest =>
    suffices ∀ (G : Env) (l : List Fn), EnvXFree G →
        foldFnEnv ro Ψ G l g as rs xs m Q X = (l.foldl (extendFnEnv ro Ψ) G) g as rs xs m Q X by
      exact this (extendFnEnv ro Ψ Γ f) rest (extendFnEnv_xFree ro Ψ Γ f)
    intro G l hxf
    induction l generalizing G with
    | nil =>
      dsimp only [foldFnEnv, List.foldl]
      exact propext ⟨fun h => hxf _ _ _ _ _ _ _ _ h, fun h => hxf _ _ _ _ _ _ _ _ h⟩
    | cons a as' ih =>
      exact ih (extendFnEnv ro Ψ G a) (extendFnEnv_xFree ro Ψ G a)

private theorem tb_clearCaches_mono : Env.QuotProofs.SpecMono v2TcClearCachesSpec := by
  rintro ⟨stRaw, ⟨⟩⟩ m Q1 Q2 _ _ ⟨rt, pool, envRaw, H, ext, R, td, F, h1, h2, h3, h4, hQ⟩ himp
  exact ⟨rt, pool, envRaw, H, ext, R, td, F, h1, h2, h3, h4,
    fun H' td' m' a b c d e f g => himp _ _ (hQ H' td' m' a b c d e f g)⟩

private theorem tb_syncCtxEnv_mono :
    Env.QuotProofs.SpecMono (Wp.lkSfSyncCtxEnvSpec v2TcClearCachesSpec) := by
  rintro ⟨ctx, env, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [Wp.lkSfSyncCtxEnvSpec] at h ⊢
  rcases h with ⟨curEnv, curVer, envVer, R2, h3, h4⟩; refine ⟨curEnv, curVer, envVer, R2, h3, ?_⟩
  by_cases he : curEnv ≠ env
  · rw [ite_eq_left he] at h4 ⊢
    exact tb_clearCaches_mono _ _ _ _ _ _ h4 fun _ m' hm' => by
      rcases hm' with ⟨v1, v2, R3, h5, hk⟩
      exact ⟨v1, v2, R3, h5, fun m2 hm2 => himp _ _ (hk m2 hm2)⟩
  · rw [ite_eq_right he] at h4 ⊢
    by_cases hv : curVer ≠ lkSfMixEnvVer env envVer
    · rw [ite_eq_left hv] at h4 ⊢
      exact tb_clearCaches_mono _ _ _ _ _ _ h4 fun _ m' hm' => by
        rcases hm' with ⟨v1, R3, h5, hk⟩; exact ⟨v1, R3, h5, fun m2 hm2 => himp _ _ (hk m2 hm2)⟩
    · rw [ite_eq_right hv] at h4 ⊢; exact himp _ _ h4

private theorem tb_malloc_mono : Env.QuotProofs.SpecMono c0MheapMallocSpec := by
  rintro ⟨rt, sz, ⟨⟩⟩ m Q1 Q2 _ _ ⟨regs, live, F, hm, hQ⟩ himp
  exact ⟨regs, live, F, hm, fun p m' hr => himp _ _ (hQ p m' hr)⟩

private theorem tb_tcInit_mono : Env.QuotProofs.SpecMono sfTcInitSpec := by
  rintro ⟨tc, st, ds, mrd, fl, hks, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, F, hm, hQ⟩
    himp
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, F, hm,
    fun m' hm' => himp _ _ (hQ m' hm')⟩

private theorem tb_inc_mono : Env.QuotProofs.SpecMono lkIncSpec := by
  rintro ⟨o, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkIncSpec] at h ⊢
  by_cases h0 : o = 0#64 ∨ isTaggedScalar o = true
  · rw [ite_eq_left h0] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right h0] at h ⊢
    rcases h with ⟨hdr, F, hm, hk⟩
    exact ⟨hdr, F, hm, fun m' hm' => himp _ _ (hk m' hm')⟩

private theorem tb_tcDest_mono : Env.QuotProofs.SpecMono v2TcDestroySpec := by
  rintro ⟨tc, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
     a21, a22, h1, h2, h3, hQ⟩ himp
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
    a21, a22, h1, h2, h3, fun H' m' ha hb hc hd => himp _ _ (hQ H' m' ha hb hc hd)⟩

private theorem tb_free_mono : Env.QuotProofs.SpecMono c0MheapFreeSpec := by
  rintro ⟨rt, p, ⟨⟩⟩ m Q1 Q2 _ _ ⟨regs, live, F, h1⟩ himp
  refine ⟨regs, live, F, ?_⟩
  by_cases hp : p = 0#64
  · rw [ite_eq_left hp] at h1 ⊢; exact ⟨h1.1, fun m' hm' => himp _ _ (h1.2 m' hm')⟩
  · rw [ite_eq_right hp] at h1 ⊢; rcases h1 with ⟨cap, hlive, hreg, hk⟩
    exact ⟨cap, hlive, hreg, fun regs' m' h3 h4 => himp _ _ (hk regs' m' h3 h4)⟩

public section

/-- Compiled `lk_sf_v2_alloc_tc`, `lk_sf_v2_free_tc`, `lk_sf_v2_tc_err_to_ad_err`, and `lk_dec`
discharged directly inside `sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` (`0` extern hyps!).
-/
theorem v2Obs_canon_has_alloc_free_err_dec
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB) :
    let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
    Γc.Has "lk_sf_v2_alloc_tc"
      (UnivV2SimpleIndSafeBase.lkSfV2AllocTcSpec
        (Wp.lkSfSyncCtxEnvSpec v2TcClearCachesSpec) c0MheapMallocSpec
        sfTcInitSpec lkIncSpec) ∧
    Γc.Has "lk_sf_v2_free_tc" (lkSfFreeTcSpec v2TcDestroySpec c0MheapFreeSpec) ∧
    Γc.Has "lk_sf_v2_tc_err_to_ad_err" lkSfTcErrToAdErrSpec ∧
    Γc.Has "lk_dec" lkDecExtCoreSpec := by
  have hnd := UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hB : minFloor + tcMemSafeDagConst 0 * (128 + 1) * stepCost ≤ maxB := hB128
  let Γ1b := foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let G0 := extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2Plain Γ1b
  have hExt : v2SimpleIndL12ExternsOk G0 :=
    v2SimpleIndL12ExternsOk_wired86_Γ1b api ro sfBotCodeSpec hnd hB
  let e := extendFnEnv ro sfBotCodeSpec
  let G1 := e G0 lk_sf_v2_tc_err_to_ad_err
  let G2 := e G1 lk_sf_v2_sync_ctx_env
  let G3 := e G2 lk_sf_v2_alloc_tc
  let G4 := e G3 lk_sf_v2_free_tc
  let suf4 : List Fn :=
    [lk_v2_ind_dec_arr, lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name,
     lk_v2_ind_name_in_list, lk_v2_ind_check_dup_lparams, lk_v2_ind_check_no_mvar_fvar,
     lk_v2_ind_mk_app_n, lk_v2_ind_has_occ,
     lk_v2_ind_tc_whnf, lk_v2_ind_tc_infer, lk_v2_ind_tc_check,
     lk_v2_ind_tc_ensure_sort, lk_v2_ind_tc_is_def_eq,
     lk_v2_ind_mk_local_for, lk_v2_ind_is_valid_app,
     lk_v2_ind_check_positivity, lk_v2_ind_is_rec_arg,
     lk_v2_ind_destroy, lk_v2_ind_add_const,
     lk_v2_ind_check_type, lk_v2_ind_check_flags_and_elim,
     lk_v2_ind_check_ctors, lk_v2_ind_declare_ind_ctors,
     lk_v2_ind_build_minor, lk_v2_ind_build_rule,
     lk_v2_ind_declare_rec, lk_v2_ind_check_rec]
  have hFnsEq : sfV2IndPreFns =
      [lk_sf_v2_tc_err_to_ad_err, lk_sf_v2_sync_ctx_env, lk_sf_v2_alloc_tc, lk_sf_v2_free_tc] ++
      suf4 := rfl
  have hPreNe : sfV2IndPreFns ≠ [] := by rw [hFnsEq]; simp
  have hF1 : G1.Has "lk_sf_v2_tc_err_to_ad_err" lkSfTcErrToAdErrSpec :=
    tb_ext_self (fun _ _ _ _ _ h => h) (fun a b c h =>
      UnivV2SimpleIndSafeBase.lk_sf_v2_tc_err_to_ad_err_wp G0 a b c _ h)
  have hF2 : G2.Has "lk_sf_v2_sync_ctx_env"
      (Wp.lkSfSyncCtxEnvSpec v2TcClearCachesSpec) :=
    tb_ext_self (fun _ _ _ _ _ h => h) (fun a b c h =>
      UnivV2SimpleIndSafeBase.lk_sf_v2_sync_ctx_env_wp G1 tb_clearCaches_mono
        (tb_ext_prev (fun _ _ _ _ _ h => h) hExt.2.2.2.2.2.2.2.2.1 (by decide)) a b c _ h)
  have hF3 : G3.Has "lk_sf_v2_alloc_tc"
      (UnivV2SimpleIndSafeBase.lkSfV2AllocTcSpec
        (Wp.lkSfSyncCtxEnvSpec v2TcClearCachesSpec) c0MheapMallocSpec
        sfTcInitSpec lkIncSpec) :=
    tb_ext_self (fun _ _ _ _ _ h => h) (fun a b c h =>
      UnivV2SimpleIndSafeBase.lk_sf_v2_alloc_tc_wp G2 tb_syncCtxEnv_mono tb_malloc_mono
        tb_tcInit_mono tb_inc_mono hF2
        (tb_ext_prev (fun _ _ _ _ _ h => h)
          (tb_ext_prev (fun _ _ _ _ _ h => h) hExt.1.1 (by decide)) (by decide))
        (tb_ext_prev (fun _ _ _ _ _ h => h)
          (tb_ext_prev (fun _ _ _ _ _ h => h) hExt.2.2.2.2.2.2.2.2.2.1 (by decide)) (by decide))
        (tb_ext_prev (fun _ _ _ _ _ h => h)
          (tb_ext_prev (fun _ _ _ _ _ h => h) hExt.1.2.2.2.2.2.1 (by decide)) (by decide))
        a b c _ h)
  have hF4 : G4.Has "lk_sf_v2_free_tc" (lkSfFreeTcSpec v2TcDestroySpec c0MheapFreeSpec) :=
    tb_ext_self (fun _ _ _ _ _ h => h) (fun a b c h =>
      UnivV2SimpleIndSafeBase.lk_sf_v2_free_tc_wp G3 tb_tcDest_mono tb_free_mono
        (tb_ext_prev (fun _ _ _ _ _ h => h)
          (tb_ext_prev (fun _ _ _ _ _ h => h)
            (tb_ext_prev (fun _ _ _ _ _ h => h) hExt.2.2.2.2.2.2.2.2.2.2 (by decide)) (by decide))
          (by decide))
        (tb_ext_prev (fun _ _ _ _ _ h => h)
          (tb_ext_prev (fun _ _ _ _ _ h => h)
            (tb_ext_prev (fun _ _ _ _ _ h => h) hExt.1.2.1 (by decide)) (by decide))
          (by decide)) a b c _ h)
  have hLe := v2Obs_preEnv_wired86_le_canon deps hL2Sub ro hL1Le
  have lift4 : ∀ {g as bs} {S : Spec as bs}, S.XFree → G4.Has g S →
      (suf4.map Fn.name).contains g = false →
      (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has g S := by
    intro g as bs S hxf hG hnot xs m Q X hs
    refine hLe _ _ _ xs m Q X ?_
    unfold sfV2IndPreEnv
    rw [tb_foldFnEnv_eq_foldl ro sfBotCodeSpec G0 sfV2IndPreFns _ _ _ _ _ _ _ hPreNe,
      hFnsEq, List.foldl_append]
    exact tb_ext_fn_many hxf hG hnot xs m Q X hs
  have hSuf4Names : suf4.map Fn.name = tb_preFnNames.drop 4 := rfl
  have hL12 := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  exact ⟨lift4 (fun _ _ _ _ _ h => h) (tb_ext_prev (fun _ _ _ _ _ h => h) hF3 (by decide))
      (by rw [hSuf4Names]; decide),
    lift4 (fun _ _ _ _ _ h => h) hF4 (by rw [hSuf4Names]; decide),
    lift4 (fun _ _ _ _ _ h => h)
      (tb_ext_fn_many (fs := [_, _, _]) (fun _ _ _ _ _ h => h) hF1 (by decide))
      (by rw [hSuf4Names]; decide),
    hL12.1.2.2.2.2.2.2.1⟩

/-- Concrete post-`lk_sf_v2_alloc_tc` memory state at `m1` when `tc ≠ 0#64` (pure `Prop`). -/
@[expose] def v2ObsTcAllocPostMem (st rt pool envRaw stRaw lh ln tc : BitVec 64)
    (H : LkHeapMap) (ext : AllocMap) (ed : LkDecodeEnvData) (F : Mem 64 → Prop)
    (m1 : Mem 64) : Prop :=
  ∃ (tcCap : Nat) (H1 : LkHeapMap) (td1 : LkDecodeTcStateData),
    let ext1 := AllocMap.insert ext tc tcCap
    let R1 := bagAdd (v2BagOfOptPtr lh) (bagAdd td1.bag (bagAdd ed.bag (v2BagOfOptPtr lh)))
    120 ≤ tcCap ∧ tc.toNat + tcCap < 2 ^ 64 ∧ ext tc = none ∧
    LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (v2BagOfOptPtr lh)))) H H1 ∧
    (∃ rest : Bag, v2HeapInv H1 (bagAdd R1 rest)) ∧
    LkExtFramed ext (td1.mem (H1, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆
      v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) ∧
    (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆
     sfTcMem tc stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
       0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
     td1.mem (H1, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆
     region (tc + 120#64) (tcCap - 120) ⋆
     v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) m1

/-- Concrete pre-`lk_sf_v2_free_tc` memory state at `m2` exposing `sfTcMem`, `region (tc + 120)`,
`cell64 st rt`, `cell (t := i32) (st + 164#64)`, and `LkTwoZoneExtInv` (pure `Prop`). -/
@[expose] def v2ObsTcFreePreMem (st rt tc r : BitVec 64) (H_tc : LkHeapMap) (m2 : Mem 64) : Prop :=
  ∃ (stRaw lh ln lp lps rd mrd fl d1 d2 dn hks natMax : BitVec 64)
    (ds er te pad stErr0 : BitVec 32) (tcCap : Nat) (ext0 : AllocMap) (R_keep : Bag)
    (F_rest : Mem 64 → Prop),
    let ext1 := AllocMap.insert ext0 tc tcCap
    120 ≤ tcCap ∧ tc.toNat + tcCap < 2 ^ 64 ∧ ext0 tc = none ∧
    v2HeapInv H_tc (bagAdd (v2BagOfTcTmp lh d1 d2 dn) (bagAdd (v2BagOfOptPtr r) R_keep)) ∧
    LkExtFramed ext0 (cell64 stRaw rt ⋆ cell64 st rt ⋆ cell (t := i32) (st + 164#64) stErr0 ⋆
      F_rest) ∧
    (LkTwoZoneExtInv rt H_tc LkPersistMap.empty ext1 ⋆
     sfTcMem tc stRaw lh ln lp ds er lps rd mrd fl te pad d1 d2 dn hks natMax ⋆
     region (tc + 120#64) (tcCap - 120) ⋆
     cell64 stRaw rt ⋆ cell64 st rt ⋆ cell (t := i32) (st + 164#64) stErr0 ⋆ F_rest) m2

/-- **100% Compiled `lk_sf_v2_alloc_tc` & `lk_sf_v2_free_tc` Semantic Bridge
(`v2Obs_allocFreeTc_bridge_of_canon`):**
discharges ALL compiled C0 execution of `lk_sf_v2_alloc_tc`, `lk_sf_v2_free_tc`,
`v2IndTcExprTail` (`lk_dec` + `lk_sf_v2_tc_err_to_ad_err`), AND `rE' = rE` (via
`v2Obs_liveHeapInv_expr_det`) directly inside `sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro`!
-/
theorem v2Obs_allocFreeTc_bridge_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {Frame : Type} {rt pool : BitVec 64} {lps : List LkName} {okInd : List Nat → Prop}
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    {lctxOk : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop}
    (hEnterInv : ∀ {st envRaw stRaw lh ln tc H ext ed lctxN Δ F m1},
      tc ≠ 0#64 → lctxOk H lctxN lh Δ →
      v2ObsTcAllocPostMem st rt pool envRaw stRaw lh ln tc H ext ed F m1 →
      ∀ us, us.length = lps.length → okInd us →
        ∃ Fr, invH (fun i => us.getD i 0) tc H Fr Δ lps 128 m1)
    (hExitInv : ∀ {st tc r us H_tc Fr Δ m2},
      tc ≠ 0#64 → us.length = lps.length → okInd us →
      invH (fun i => us.getD i 0) tc H_tc Fr Δ lps 128 m2 →
      v2ObsTcFreePreMem st rt tc r H_tc m2) :
    ∀ {st envRaw0 stRaw lh ln H ext envData td lctxN rest Δ F m0},
      v2IndTcPre st rt pool envRaw0 stRaw lh ln 0#32 H ext envData td lctxN rest F m0 →
      lctxOk H lctxN lh Δ →
      v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
        "lk_sf_v2_alloc_tc" [i64, i64, i64, i32] i64
        (st + 4912#64, envRaw0, st + 168#64, 1#32, ())
        (fun tc m1 =>
          (tc = 0#64 → ∃ v1 R1, (cell (t := i32) (st + 164#64) v1 ⋆ R1) m1) ∧
          (tc ≠ 0#64 →
            (∀ us, us.length = lps.length → okInd us →
              ∃ Fr, invH (fun i => us.getD i 0) tc H Fr Δ lps 128 m1) ∧
            ∀ (r : BitVec 64) (m2 : Mem 64) (errFallback : BitVec 32),
              (∃ us H_tc Fr, us.length = lps.length ∧ okInd us ∧
                invH (fun i => us.getD i 0) tc H_tc Fr Δ lps 128 m2) →
              ∃ te R2, (cell (t := i32) (tc + 72#64) te ⋆ R2) m2 ∧
              v2Call0 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
                "lk_sf_v2_free_tc" [i64] (tc, ()) (fun m3 =>
                ((r = 0#64 ∨ te ≠ 0#32) →
                  v2IndTcExprTail (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
                    st r te errFallback (fun r' _ => r'.1 = 0#64) m3) ∧
                (¬ (r = 0#64 ∨ te ≠ 0#32) →
                  ∀ (us : List Nat) (H_tc : LkHeapMap) (Fr : Frame),
                    us.length = lps.length → okInd us →
                    invH (fun i => us.getD i 0) tc H_tc Fr Δ lps 128 m2 →
                    ∀ (rE : LkExpr), LiveExprIn H_tc r rE →
                      ∀ (H' : LkHeapMap) (rE' : LkExpr),
                        LkLiveHeapInv rt H' m3 → LiveExprIn H' r rE' → rE' = rE)) m2)) m0 := by
  obtain ⟨hAlloc, hFree, hErrMap, hDec⟩ :=
    v2Obs_canon_has_alloc_free_err_dec deps api hL2Sub ro hL1Le hB128
  intro st envRaw0 stRaw lh ln H ext envData td lctxN rest Δ F m0 hPre hLcOk
  rcases hPre with ⟨_, hCtxNe, hLctxNe, hEnv, hTc, _, _, hLctx, hInv, _, hFr, hm0⟩
  let Qalloc : Post [i64] := fun tc m1 =>
    (tc.1 = 0#64 → ∃ v1 R1, (cell (t := i32) (st + 164#64) v1 ⋆ R1) m1) ∧
    (tc.1 ≠ 0#64 → v2ObsTcAllocPostMem st rt pool envRaw0 stRaw lh ln tc.1 H ext envData F m1)
  refine ⟨Qalloc, hAlloc _ m0 _ _ ?_, fun tc m1 ⟨hNull, hNonNull⟩ => ?_⟩
  · dsimp only [UnivV2SimpleIndSafeBase.lkSfV2AllocTcSpec]; rw [ite_eq_right hCtxNe]
    refine ⟨stRaw, _, by unfold v2IndTcSliceMem v2IndTcOuterMem sfCtxMem at hm0; fperm hm0, ?_⟩
    rw [ite_eq_right hTc.1]
    have hEnvSep : ∃ Re, (cell64 (stRaw + 16#64) envRaw0 ⋆ cell64 (stRaw + 208#64) td.envVer ⋆
        cell64 (envRaw0 + 40#64) envData.ver ⋆ Re) m0 := by
      obtain ⟨mT, mER, hu1, hd1, hTm, hER⟩ := sep_iff.mp (by
        unfold v2IndTcSliceMem at hm0
        fperm hm0 : (td.mem (H, ext) stRaw rt pool envRaw0 ⋆ (envData.mem (H, ext) envRaw0 ⋆ _)) m0)
      obtain ⟨mE, mR, hu2, hd2, hEm, _⟩ := sep_iff.mp hER
      unfold LkDecodeEnvData.mem at hEm
      by_cases hes : envData.es = 0#64
      · rw [ite_eq_left hes] at hEm
        have t := sep_iff.mpr ⟨mT, mER, hu1, hd1, hTm,
          sep_iff.mpr ⟨mE, mR, hu2, hd2, hEm.2.2, rfl⟩⟩
        unfold LkDecodeTcStateData.mem lkEnvFullMem lkEnvStructMem at t; exact ⟨_, by fperm t⟩
      · rw [ite_eq_right hes, (hEnv.2.2 hes).2.2.2.2.2.1] at hEm
        have t := sep_iff.mpr ⟨mT, mER, hu1, hd1, hTm,
          sep_iff.mpr ⟨mE, mR, hu2, hd2, hEm.2.2, rfl⟩⟩
        unfold LkDecodeTcStateData.mem lkEnvFullMem lkEnvStructMem at t; exact ⟨_, by fperm t⟩
    obtain ⟨Re, hRe⟩ := hEnvSep
    have hSyncCont : ∀ (H1 : LkHeapMap) (td1 : LkDecodeTcStateData) (m1 : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))))
          H H1 →
        v2HeapInv H1 (bagAdd td1.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))) →
        LkExtFramed ext (td1.mem (H1, ext) stRaw rt pool envRaw0 ⋆ envData.mem (H, ext) envRaw0 ⋆
          v2IndTcOuterMem st rt pool envRaw0 stRaw lh ln 0#32 F) →
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
         td1.mem (H1, ext) stRaw rt pool envRaw0 ⋆ envData.mem (H, ext) envRaw0 ⋆
         v2IndTcOuterMem st rt pool envRaw0 stRaw lh ln 0#32 F) m1 →
        ∃ (rt0 : BitVec 64) (Rrt : Mem 64 → Prop), (cell64 stRaw rt0 ⋆ Rrt) m1 ∧
        c0MheapMallocSpec (rt0, 120#64, ()) m1 (fun r_tc m2 =>
          if r_tc.1 = 0#64 then Qalloc (0#64, ()) m2
          else
            ∃ (h0 mrd0 fuel0 : BitVec 64) (Rc : Mem 64 → Prop),
              (cell64 (st + 4912#64 + 8#64) h0 ⋆ cell64 (st + 4912#64 + 16#64) mrd0 ⋆
               cell64 (st + 4912#64 + 24#64) fuel0 ⋆ Rc) m2 ∧
              sfTcInitSpec (r_tc.1, stRaw, 1#32, v2ClampMaxRd mrd0, v2ClampFuel fuel0, h0, ()) m2
                (fun _ m3 =>
                  if st + 168#64 = 0#64 then Qalloc (r_tc.1, ()) m3
                  else
                    ∃ (lh0 ln0 lp0 dlh dln dlp : BitVec 64) (Rl : Mem 64 → Prop),
                      (sfLocalCtxMem (st + 168#64) lh0 ln0 lp0 ⋆
                       sfLocalCtxMem (r_tc.1 + 8#64) dlh dln dlp ⋆ Rl) m3 ∧
                      lkIncSpec (lh0, ()) m3 (fun _ m4 =>
                        ∃ (lh1 ln1 lp1 dlh1 dln1 dlp1 : BitVec 64) (Rl1 : Mem 64 → Prop),
                          (sfLocalCtxMem (st + 168#64) lh1 ln1 lp1 ⋆
                           sfLocalCtxMem (r_tc.1 + 8#64) dlh1 dln1 dlp1 ⋆ Rl1) m4 ∧
                          ∀ m5, (sfLocalCtxMem (st + 168#64) lh1 ln1 lp1 ⋆
                                 sfLocalCtxMem (r_tc.1 + 8#64) lh1 ln1 lp1 ⋆ Rl1) m5 →
                            Qalloc (r_tc.1, ()) m5) (fun _ _ _ _ => False)) (fun _ _ _ _ => False))
          (fun _ _ _ _ => False) := by
      intro H1 td1 m1 hle1 hInv1 hFr1 hm1
      refine ⟨rt, _, by unfold LkDecodeTcStateData.mem at hm1; fperm hm1, ?_⟩
      refine lkTwoZoneExt_malloc_buf (by fperm hm1) fun tcRaw m2 hres => ?_
      rcases hres with ⟨rfl, hm2⟩ |
        ⟨tcCap, htcNe, _, hcapGe, _, _, _, htcFit, hextNone, _, hm2⟩
      · dsimp only; rw [ite_eq_left rfl]
        exact ⟨fun _ => ⟨0#32,
          LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
          td1.mem (H1, ext) stRaw rt pool envRaw0 ⋆ envData.mem (H, ext) envRaw0 ⋆
          cell64 st rt ⋆ cell64 (st + 16#64) envRaw0 ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
          sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F,
          by unfold v2IndTcOuterMem at hm2; fperm hm2⟩,
          fun h => absurd rfl h⟩
      · dsimp only; rw [ite_eq_right htcNe]
        have hcap120 : 120 ≤ tcCap := by simpa using hcapGe
        refine ⟨0#64, 64#64, 128#64, _, by unfold v2IndTcOuterMem sfCtxMem at hm2; fperm hm2, ?_⟩
        rw [show v2ClampMaxRd 64#64 = 64#64 by decide, show v2ClampFuel 128#64 = 128#64 by decide]
        rw [region_split_at (p := tcRaw) (a := 120) (b := tcCap) hcap120 (by omega)] at hm2
        obtain ⟨st0, lh0, ln0, lp0, ds0, er0, lps0, rd0, mrd0, fuel0, err0, pad0,
          de10, de20, dnm0, hooks0, nms0, hmTc0⟩ :=
          sf_region120_to_tc (by fperm hm2 : (region tcRaw 120 ⋆ _) m2)
        refine ⟨st0, lh0, ln0, lp0, ds0, er0, lps0, rd0, mrd0, fuel0, err0, pad0,
          de10, de20, dnm0, hooks0, nms0, pool, _,
          by unfold LkDecodeTcStateData.mem at hmTc0; fperm hmTc0, fun m3 hm3 => ?_⟩
        dsimp only; rw [ite_eq_right hLctxNe]
        refine ⟨lh, ln, pool, 1#64, 0#64, pool, _,
          by unfold v2IndTcOuterMem sfTcMem at hm3; fperm hm3, ?_⟩
        have hLctx1 : LiveLctxChainMemSafe H1 lctxN lh := by
          cases hLctx with
          | nil => exact LiveLctxChainMemSafe.nil
          | cons hnot hc hent hrest =>
            refine UnivTcTotalTermBase.liveLctxChainMemSafe_mono_on hle1 (heapClosed_reach H _)
              (TwoZoneReach.root ?_) (.cons hnot hc hent hrest)
            unfold rcSupp bagAdd v2BagOfOptPtr bagSingle; rw [ite_eq_right hc.1]
            simp only [↓reduceIte]; omega
        have hLhLive : LkLiveObjAtH H1 lh := by
          cases hLctx1 with
          | nil => exact Or.inr (Or.inl (by decide))
          | cons _ hc _ _ =>
            rcases hc with ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩
            · exact Or.inr (Or.inr ⟨o, ho⟩)
            · cases hp
        have hLhReach : lh = 0#64 ∨ isTaggedScalar lh = true ∨
            HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd envData.bag
              (bagAdd (v2BagOfOptPtr lh) rest)))) lh := by
          cases hLctx1 with
          | nil => exact Or.inr (Or.inl (by decide))
          | cons _ hc _ _ =>
            right; right; refine TwoZoneReach.root ?_
            unfold rcSupp bagAdd v2BagOfOptPtr bagSingle; rw [ite_eq_right hc.1]
            simp only [↓reduceIte]; omega
        refine v2HeapInv_inc hInv1 hLhLive hLhReach (by fperm hm3) fun m4 hleInc hInv4 hm4 => ?_
        refine ⟨lh, ln, pool, 1#64, 0#64, pool, _,
          by unfold v2IndTcOuterMem sfTcMem at hm4; fperm hm4, fun m5 hm5 => ?_⟩
        refine ⟨fun h => absurd h htcNe, fun _ => ?_⟩
        have hBagEq4 : rcAdd1 (bagAdd td1.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest)))
            lh = bagAdd (bagAdd (v2BagOfOptPtr lh) (bagAdd td1.bag
              (bagAdd envData.bag (v2BagOfOptPtr lh)))) rest := by
          have hne0 : lh ≠ 0#64 := by
            cases hLctx1 with | nil => decide | cons _ hc _ _ => exact hc.1
          funext q; unfold rcAdd1 bagAdd v2BagOfOptPtr bagSingle; rw [ite_eq_right hne0]
          split <;> omega
        have hTdMono : ∀ {HA HB : LkHeapMap} {m' : Mem 64},
            td1.mem (HA, ext) stRaw rt pool envRaw0 m' →
            td1.mem (HB, ext) stRaw rt pool envRaw0 m' := by
          intro HA HB m' h
          have hMap : ∀ {d : LkDecodeExprMapData} {p : BitVec 64} {mx : Mem 64},
              d.mem (HA, ext) p mx → d.mem (HB, ext) p mx := by
            intro d p mx hm'; unfold LkDecodeExprMapData.mem at hm' ⊢
            by_cases hes : d.es = 0#64
            · rw [ite_eq_left hes] at hm' ⊢; exact hm'
            · rw [ite_eq_right hes] at hm' ⊢
              cases htok : d.tokEs <;> simp only [htok] at hm' ⊢; exact hm'
          have hPset : ∀ {d : LkDecodeExprPsetData} {p : BitVec 64} {mx : Mem 64},
              d.mem (HA, ext) p mx → d.mem (HB, ext) p mx := by
            intro d p mx hm'; unfold LkDecodeExprPsetData.mem at hm' ⊢
            by_cases hes : d.es = 0#64
            · rw [ite_eq_left hes] at hm' ⊢; exact hm'
            · rw [ite_eq_right hes] at hm' ⊢
              cases htok : d.tokEs <;> simp only [htok] at hm' ⊢; exact hm'
          unfold LkDecodeTcStateData.mem at h ⊢
          have smB : ∀ {A A' B B' : Mem 64 → Prop} {mx},
              (∀ my, A my → A' my) → (∀ my, B my → B' my) → (A ⋆ B) mx → (A' ⋆ B') mx :=
            fun f g hx => by
              obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hx
              exact sep_iff.mpr ⟨m1, m2, hu, hd, f m1 h1, g m2 h2⟩
          exact smB (fun _ => smB (fun _ => smB (fun _ => smB (fun _ => smB (fun _ =>
            smB (fun _ => smB (fun _ => smB (fun _ => id) (fun _ => hMap)) (fun _ => hMap))
              (fun _ => hMap)) (fun _ => hMap)) (fun _ => hMap)) (fun _ => hPset))
            (fun _ => hPset)) (fun _ => id) h
        have hFr4 : LkExtFramed ext (td1.mem (H1.incAtN lh 1, ext) stRaw rt pool envRaw0 ⋆
            envData.mem (H, ext) envRaw0 ⋆ v2IndTcOuterMem st rt pool envRaw0 stRaw lh ln 0#32 F) :=
          fun q c hq mx hmx => hFr1 q c hq mx (by
            have h1 := sep_mono (fun _ h => hTdMono (HA := H1.incAtN lh 1) (HB := H1) h)
              (by fperm hmx)
            fperm h1)
        refine ⟨tcCap, H1.incAtN lh 1, td1, hcap120, htcFit, hextNone,
          lkHeapLeOn_reach_trans (hle1.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
            (hleInc.anti fun _ _ => trivial),
          ⟨rest, hBagEq4 ▸ hInv4⟩, hFr4, ?_⟩
        have hm5a : (LkTwoZoneExtInv rt (H1.incAtN lh 1) LkPersistMap.empty
            (AllocMap.insert ext tcRaw tcCap) ⋆
            sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
              0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
            td1.mem (H1, ext) stRaw rt pool envRaw0 ⋆ envData.mem (H, ext) envRaw0 ⋆
            region (tcRaw + 120#64) (tcCap - 120) ⋆
            v2IndTcOuterMem st rt pool envRaw0 stRaw lh ln 0#32 F) m5 := by
          unfold sfTcMem sfLocalCtxMem at hm5 ⊢
          unfold v2IndTcOuterMem LkDecodeTcStateData.mem sfLocalCtxMem
          fperm hm5
        have hm5b := sep_mono (fun _ => hTdMono (HA := H1) (HB := H1.incAtN lh 1)) (by fperm hm5a)
        fperm hm5b
    refine ⟨envRaw0, td.envVer, envData.ver, Re, by rw [ite_eq_right hEnv.1]; exact hRe, ?_⟩
    dsimp only; rw [show lkSfMixEnvVer envRaw0 envData.ver = lkTcEnvVerTag envRaw0 envData.ver
      from rfl, ite_eq_right (fun h : envRaw0 ≠ envRaw0 => h rfl)]
    by_cases hv : td.envVer ≠ lkTcEnvVerTag envRaw0 envData.ver
    · rw [ite_eq_left hv]
      refine ⟨rt, pool, envRaw0, H, ext, bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest), td,
        envData.mem (H, ext) envRaw0 ⋆ v2IndTcOuterMem st rt pool envRaw0 stRaw lh ln 0#32 F,
        hTc, hInv,
        fun q c hq mx hmx => hFr q c hq mx (by unfold v2IndTcSliceMem; fperm hmx),
        by unfold v2IndTcSliceMem at hm0; fperm hm0,
        fun H1 td1 m1 hle1 _ _ _ _ ⟨_, hInv1, hFr1⟩ hm1 =>
          ⟨td1.envVer,
            LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
            cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw0 ⋆
            TypeChecker.LocalCtxProofs.lkNameGenMem (stRaw + 24#64) td1.ngPfx td1.ngIdx ⋆
            td1.c0.mem (H1, ext) (stRaw + 40#64) ⋆ td1.c1.mem (H1, ext) (stRaw + 64#64) ⋆
            td1.c2.mem (H1, ext) (stRaw + 88#64) ⋆ td1.c3.mem (H1, ext) (stRaw + 112#64) ⋆
            td1.c4.mem (H1, ext) (stRaw + 136#64) ⋆ td1.s0.mem (H1, ext) (stRaw + 160#64) ⋆
            td1.s1.mem (H1, ext) (stRaw + 184#64) ⋆ envData.mem (H, ext) envRaw0 ⋆
            v2IndTcOuterMem st rt pool envRaw0 stRaw lh ln 0#32 F,
            by unfold LkDecodeTcStateData.mem at hm1; fperm hm1, fun m2 hm2 =>
            let td1' : LkDecodeTcStateData :=
              { td1 with envVer := lkTcEnvVerTag envRaw0 envData.ver }
            have hFr1' : LkExtFramed ext (td1'.mem (H1, ext) stRaw rt pool envRaw0 ⋆
                envData.mem (H, ext) envRaw0 ⋆
                v2IndTcOuterMem st rt pool envRaw0 stRaw lh ln 0#32 F) := by
              intro q c hq mx hmx
              have h1 : LkExtFramed ext (cell64 (stRaw + 208#64) td1.envVer ⋆
                  (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw0 ⋆
                   TypeChecker.LocalCtxProofs.lkNameGenMem (stRaw + 24#64) td1.ngPfx td1.ngIdx ⋆
                   td1.c0.mem (H1, ext) (stRaw + 40#64) ⋆ td1.c1.mem (H1, ext) (stRaw + 64#64) ⋆
                   td1.c2.mem (H1, ext) (stRaw + 88#64) ⋆ td1.c3.mem (H1, ext) (stRaw + 112#64) ⋆
                   td1.c4.mem (H1, ext) (stRaw + 136#64) ⋆ td1.s0.mem (H1, ext) (stRaw + 160#64) ⋆
                   td1.s1.mem (H1, ext) (stRaw + 184#64) ⋆ envData.mem (H, ext) envRaw0 ⋆
                   v2IndTcOuterMem st rt pool envRaw0 stRaw lh ln 0#32 F)) :=
                fun p cp hp my hmy => hFr1 p cp hp my (by unfold LkDecodeTcStateData.mem; fperm hmy)
              exact v2_extFramed_cell64_upd (v2 := lkTcEnvVerTag envRaw0 envData.ver) h1 q c hq mx
                (by unfold td1' LkDecodeTcStateData.mem at hmx; fperm hmx)
            hSyncCont H1 td1' m2 hle1 hInv1 hFr1'
              (by unfold td1' LkDecodeTcStateData.mem; fperm hm2)⟩⟩
    · rw [ite_eq_right hv]
      exact hSyncCont H td m0 (LkHeapLeOn.refl _ H) hInv
        (fun q c hq mx hmx => hFr q c hq mx (by unfold v2IndTcSliceMem; fperm hmx))
        (by unfold v2IndTcSliceMem at hm0; fperm hm0)
  · refine ⟨hNull, fun htcNe => ⟨fun us hlen hok =>
      hEnterInv htcNe hLcOk (hNonNull htcNe) us hlen hok, fun r m2 errFallback hex => ?_⟩⟩
    obtain ⟨us0, H_tc0, Fr0, hus0L, hus0Ok, hInvM2, hPick⟩ :
        ∃ us0 H_tc0 Fr0, us0.length = lps.length ∧ okInd us0 ∧
          invH (fun i => us0.getD i 0) tc.1 H_tc0 Fr0 Δ lps 128 m2 ∧
          ((∃ us H_tc Fr rE0, us.length = lps.length ∧ okInd us ∧
              invH (fun i => us.getD i 0) tc.1 H_tc Fr Δ lps 128 m2 ∧ LiveExprIn H_tc r rE0) →
            ∃ rE0, LiveExprIn H_tc0 r rE0) := by
      by_cases hEx : ∃ us H_tc Fr rE0, us.length = lps.length ∧ okInd us ∧
          invH (fun i => us.getD i 0) tc.1 H_tc Fr Δ lps 128 m2 ∧ LiveExprIn H_tc r rE0
      · obtain ⟨us0, H_tc0, Fr0, rE0, h1, h2, h3, h4⟩ := hEx
        exact ⟨us0, H_tc0, Fr0, h1, h2, h3, fun _ => ⟨rE0, h4⟩⟩
      · obtain ⟨us0, H_tc0, Fr0, h1, h2, h3⟩ := hex
        exact ⟨us0, H_tc0, Fr0, h1, h2, h3, fun h => absurd h hEx⟩
    obtain ⟨stRaw2, lh2, ln2, lp2, lps2, rd2, mrd2, fl2, d1, d2, dn, hks2, natMax2,
      ds2, er2, te2, pad2, stErr0, tcCap2, ext02, R_keep2, F_rest2,
      hcap2, htcFit2, hextNone2, hInv2, hFr2, hm2⟩ := hExitInv htcNe hus0L hus0Ok hInvM2
    have hm2_te : (cell (t := i32) (tc.1 + 72#64) te2 ⋆
        (LkTwoZoneExtInv rt H_tc0 LkPersistMap.empty (AllocMap.insert ext02 tc.1 tcCap2) ⋆
         cell64 tc.1 stRaw2 ⋆ sfLocalCtxMem (tc.1 + 8#64) lh2 ln2 lp2 ⋆
         cell (t := i32) (tc.1 + 32#64) ds2 ⋆ cell (t := i32) (tc.1 + 36#64) er2 ⋆
         cell64 (tc.1 + 40#64) lps2 ⋆ cell64 (tc.1 + 48#64) rd2 ⋆
         cell64 (tc.1 + 56#64) mrd2 ⋆ cell64 (tc.1 + 64#64) fl2 ⋆
         cell (t := i32) (tc.1 + 76#64) pad2 ⋆ cell64 (tc.1 + 80#64) d1 ⋆
         cell64 (tc.1 + 88#64) d2 ⋆ cell64 (tc.1 + 96#64) dn ⋆
         cell64 (tc.1 + 104#64) hks2 ⋆ cell64 (tc.1 + 112#64) natMax2 ⋆
         region (tc.1 + 120#64) (tcCap2 - 120) ⋆
         cell64 stRaw2 rt ⋆ cell64 st rt ⋆ cell (t := i32) (st + 164#64) stErr0 ⋆ F_rest2)) m2 := by
      unfold sfTcMem sfKernelDiagMem at hm2
      rw [BitVec.add_assoc tc.1 72#64 4#64, BitVec.add_assoc tc.1 72#64 8#64,
        BitVec.add_assoc tc.1 72#64 16#64, BitVec.add_assoc tc.1 72#64 24#64,
        show (72#64 : BitVec 64) + 4#64 = 76#64 by decide,
        show (72#64 : BitVec 64) + 8#64 = 80#64 by decide,
        show (72#64 : BitVec 64) + 16#64 = 88#64 by decide,
        show (72#64 : BitVec 64) + 24#64 = 96#64 by decide] at hm2
      fperm hm2
    refine ⟨te2, _, hm2_te, ?_⟩
    let Qfree : Post [] := fun _ m3 =>
      ∃ H3 : LkHeapMap,
        LkHeapLeOn (HeapReach H_tc0 (rcSupp (bagAdd (v2BagOfOptPtr r) R_keep2))) H_tc0 H3 ∧
        v2HeapInv H3 (bagAdd (v2BagOfOptPtr r) R_keep2) ∧
        LkExtFramed ext02 (cell64 stRaw2 rt ⋆ cell64 st rt ⋆ cell (t := i32) (st + 164#64) stErr0 ⋆
          F_rest2) ∧
        (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext02 ⋆
         cell64 stRaw2 rt ⋆ cell64 st rt ⋆ cell (t := i32) (st + 164#64) stErr0 ⋆ F_rest2) m3
    refine ⟨Qfree, hFree (tc.1, ()) m2 _ _ ?_, fun _ m3 ⟨H3, hle23, hInv3, hFr3, hm3⟩ => ?_⟩
    · dsimp only [lkSfFreeTcSpec]; rw [ite_eq_right htcNe]
      have hm2_st : (cell64 tc.1 stRaw2 ⋆ cell64 stRaw2 rt ⋆
          (LkTwoZoneExtInv rt H_tc0 LkPersistMap.empty (AllocMap.insert ext02 tc.1 tcCap2) ⋆
           sfLocalCtxMem (tc.1 + 8#64) lh2 ln2 lp2 ⋆ cell (t := i32) (tc.1 + 32#64) ds2 ⋆
           cell (t := i32) (tc.1 + 36#64) er2 ⋆ cell64 (tc.1 + 40#64) lps2 ⋆
           cell64 (tc.1 + 48#64) rd2 ⋆ cell64 (tc.1 + 56#64) mrd2 ⋆ cell64 (tc.1 + 64#64) fl2 ⋆
           sfKernelDiagMem (tc.1 + 72#64) te2 pad2 d1 d2 dn ⋆
           cell64 (tc.1 + 104#64) hks2 ⋆ cell64 (tc.1 + 112#64) natMax2 ⋆
           region (tc.1 + 120#64) (tcCap2 - 120) ⋆
           cell64 st rt ⋆ cell (t := i32) (st + 164#64) stErr0 ⋆ F_rest2)) m2 := by
        unfold sfTcMem at hm2; fperm hm2
      refine ⟨stRaw2, rt, _, hm2_st, ?_⟩
      let ext12 := AllocMap.insert ext02 tc.1 tcCap2
      have hFrD : LkExtFramed ext12
          (sfTcMem tc.1 stRaw2 lh2 ln2 lp2 ds2 er2 lps2 rd2 mrd2 fl2 te2 pad2
            d1 d2 dn hks2 natMax2 ⋆
           cell64 stRaw2 rt ⋆
           (region (tc.1 + 120#64) (tcCap2 - 120) ⋆ cell64 st rt ⋆
            cell (t := i32) (st + 164#64) stErr0 ⋆ F_rest2)) := by
        intro q c hq mx hmx
        by_cases hqt : q = tc.1
        · subst hqt
          exact sep_mem_of_left (P := cell64 tc.1 stRaw2)
            (by unfold sfTcMem at hmx; fperm hmx) fun _ => cell64_mem_base
        · simp only [ext12, AllocMap.insert, hqt, ↓reduceIte] at hq
          have hSl : ((cell64 stRaw2 rt ⋆ cell64 st rt ⋆ cell (t := i32) (st + 164#64) stErr0 ⋆
              F_rest2) ⋆
              (sfTcMem tc.1 stRaw2 lh2 ln2 lp2 ds2 er2 lps2 rd2 mrd2 fl2 te2 pad2 d1 d2 dn hks2
                natMax2 ⋆ region (tc.1 + 120#64) (tcCap2 - 120))) mx := by fperm hmx
          obtain ⟨mS, mO, hu, _, hmS, _⟩ := sep_iff.mp hSl
          rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
          exact Or.inl (hFr2 q c hq mS hmS)
      refine ⟨rt, stRaw2, lh2, ln2, lp2, ds2, er2, lps2, rd2, mrd2, fl2, te2, pad2,
        d1, d2, dn, hks2, natMax2, H_tc0, ext12, bagAdd (v2BagOfOptPtr r) R_keep2, _,
        hInv2, hFrD, by fperm hm2, fun H3 m3 hle23 _ hInv3 hm3 => ?_⟩
      have hExt1Erase : ext12.erase tc.1 = ext02 := by
        funext q; by_cases hqt : q = tc.1
        · subst hqt; simp [ext12, AllocMap.erase, hextNone2]
        · simp [ext12, AllocMap.erase, hqt]
      have hm3' : (sfTcMem tc.1 stRaw2 1#64 0#64 lp2 ds2 er2 0#64 rd2 mrd2 fl2 0#32 pad2
          0#64 0#64 0#64 0#64 natMax2 ⋆
          (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext12 ⋆
           region (tc.1 + 120#64) (tcCap2 - 120) ⋆
           cell64 stRaw2 rt ⋆ cell64 st rt ⋆ cell (t := i32) (st + 164#64) stErr0 ⋆ F_rest2))
          m3 := by fperm hm3
      have hReg1 := sf_tc_to_region120 hm3'
      have hReg2 : ((region tc.1 120 ⋆ region (tc.1 + 120#64) (tcCap2 - 120)) ⋆
          (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext12 ⋆
           cell64 stRaw2 rt ⋆ cell64 st rt ⋆ cell (t := i32) (st + 164#64) stErr0 ⋆ F_rest2))
          m3 := by fperm hReg1
      rw [region_merge_eq (n := tcCap2) (by omega) (by omega)] at hReg2
      have hFrE : LkExtFramed (ext12.erase tc.1)
          (cell64 stRaw2 rt ⋆ cell64 st rt ⋆ cell (t := i32) (st + 164#64) stErr0 ⋆ F_rest2) := by
        rw [hExt1Erase]; exact hFr2
      exact lkTwoZoneExt_free_buf htcNe (by omega) (AllocMap.insert_self ext02 tc.1 tcCap2)
        hFrE (by fperm hReg2) fun m4 hm4 =>
          ⟨H3, hle23, hInv3, hFr2, by rw [hExt1Erase] at hm4; fperm hm4⟩
    · constructor
      · intro hErr
        have hTailErr : ∀ (mA : Mem 64),
            (∃ R, (cell (t := i32) (st + 164#64) stErr0 ⋆ R) mA) →
            (if te2 ≠ 0#32 then
              v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
                "lk_sf_v2_tc_err_to_ad_err" [i32] i32 (te2, ())
                (fun ec => v2Wr32 (st + 164#64) ec (fun _ => (0#64, ()).1 = 0#64)) mA
            else v2Wr32 (st + 164#64) errFallback (fun _ => (0#64, ()).1 = 0#64) mA) := by
          intro mA ⟨RA, hmA⟩
          by_cases hte2 : te2 ≠ 0#32
          · rw [ite_eq_left hte2]
            refine ⟨fun _ mB => mB = mA, hErrMap (te2, ()) mA _ _ rfl, fun _ mB hmB => ?_⟩
            subst hmB; exact ⟨stErr0, RA, hmA, fun _ _ => rfl⟩
          · rw [ite_eq_right hte2]
            exact ⟨stErr0, RA, hmA, fun _ _ => rfl⟩
        unfold v2IndTcExprTail; rw [ite_eq_left hErr]
        by_cases hr0 : r = 0#64
        · rw [ite_eq_left hr0]; exact hTailErr m3 ⟨_, by fperm hm3⟩
        · rw [ite_eq_right hr0]
          refine ⟨rt, _, by fperm hm3, ?_⟩
          have hInv3D : v2HeapInv H3 (rcAdd1 R_keep2 r) := by
            have hEq : rcAdd1 R_keep2 r = bagAdd (v2BagOfOptPtr r) R_keep2 := by
              funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr, hr0, ↓reduceIte, bagSingle]
              split <;> omega
            exact hEq ▸ hInv3
          refine ⟨fun _ m4 => ∃ R, (cell (t := i32) (st + 164#64) stErr0 ⋆ R) m4,
            hDec (rt, r, ()) m3 _ _ ?_, fun _ m4 hm4 => hTailErr m4 hm4⟩
          exact v2HeapInv_dec hFr3 hInv3D (by fperm hm3) fun _ H4 m4 _ _ _ hm4 =>
            ⟨LkTwoZoneExtInv rt H4 LkPersistMap.empty ext02 ⋆ cell64 stRaw2 rt ⋆ cell64 st rt ⋆
              F_rest2, by fperm hm4⟩
      · intro hOk us H_tc Fr husL husOk hInv2' rE hrE H' rE' hLh' hrE'
        have hrNe : r ≠ 0#64 := fun h => hOk (Or.inl h)
        obtain ⟨rE0, hrE0⟩ := hPick ⟨us, H_tc, Fr, rE, husL, husOk, hInv2', hrE⟩
        have hLh2_0 : LkLiveHeapInv rt H_tc0 m2 :=
          lkTwoZoneExt_to_liveHeapInv (by fperm hm2 :
            (LkTwoZoneExtInv rt H_tc0 LkPersistMap.empty (AllocMap.insert ext02 tc.1 tcCap2) ⋆ _)
              m2) hInv2.1.2.2.2.2.2.1
        obtain ⟨stRaw'', lh'', ln'', lp'', lps'', rd'', mrd'', fl'', d1'', d2'', dn'', hks'',
          natMax'', ds'', er'', te'', pad'', stErr0'', tcCap'', ext0'', _, F_rest'',
          _, _, _, hInv2'', _, hm2''⟩ := hExitInv (st := st) (r := r) htcNe husL husOk hInv2'
        have hLh2' : LkLiveHeapInv rt H_tc m2 :=
          lkTwoZoneExt_to_liveHeapInv (by fperm hm2'' :
            (LkTwoZoneExtInv rt H_tc LkPersistMap.empty (AllocMap.insert ext0'' tc.1 tcCap'') ⋆
             (sfTcMem tc.1 stRaw'' lh'' ln'' lp'' ds'' er'' lps'' rd'' mrd'' fl'' te'' pad''
               d1'' d2'' dn'' hks'' natMax'' ⋆ region (tc.1 + 120#64) (tcCap'' - 120) ⋆
              cell64 stRaw'' rt ⋆ cell64 st rt ⋆ cell (t := i32) (st + 164#64) stErr0'' ⋆
              F_rest'')) m2) hInv2''.1.2.2.2.2.2.1
        have hEq0 : rE0 = rE := v2Obs_liveHeapInv_expr_det hLh2_0 hLh2' hrE0 hrE
        subst hEq0
        have hrE3 : LiveExprIn H3 r rE0 :=
          liveExprIn_mono_on hle23 (heapClosed_reach H_tc0 _) (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr, hrNe, ↓reduceIte, bagSingle]; omega)) hrE0
        have hLh3 : LkLiveHeapInv rt H3 m3 :=
          lkTwoZoneExt_to_liveHeapInv (by fperm hm3) hInv3.1.2.2.2.2.2.1
        exact v2Obs_liveHeapInv_expr_det hLh' hLh3 hrE' hrE3

end

/-! ## 4. All-5-Easy-Tag Compiled WHNF & `v2ObsWhnfPosSpec` Discharge -/

public section

/-- Decidable check for all 5 easy-tag WHNF fast-path constructors in `lean__tc_whnf`:
`.bvar` (`0`), `.mvar` (`2`), `.sort` (`3`), `.forallE` (`7`), `.lit` (`9`). -/
@[expose] def v2ObsIsEasyWhnfTag : LkExpr → Bool
  | .bvar _ | .mvar _ | .sort _ | .forallE _ _ _ _ | .lit _ => true
  | _ => false

/-- Compiled all-5-easy-tag `lk_v2_ind_tc_whnf` spec (`bvar`/`mvar`/`sort`/`forallE`/`lit`):
returns `r = e` with `LiveExprIn H' r eE` directly from 2-step `api.hstep` on
`lk_tc_whnf_wp` → `lean__tc_whnf_wp` (`0` semantic TC hyps!). -/
@[expose] def v2ObsWhnfEasyTagSpec (rt pool : BitVec 64) : Spec [i64, i64] [i64] :=
  fun (st, e, ()) m Q _ =>
    ∃ (envRaw stRaw lh ln : BitVec 64) (tmpErr : BitVec 32)
      (H : LkHeapMap) (ext : AllocMap) (ed : LkDecodeEnvData) (td : LkDecodeTcStateData)
      (lctxN : List (BitVec 64)) (rest : Bag) (eE : LkExpr) (F : Mem 64 → Prop),
      v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext ed td lctxN rest F m ∧
      LiveExprIn H e eE ∧ v2ObsIsEasyWhnfTag eE = true ∧
      HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) e ∧
      ∀ (r : BitVec 64) (tmpErr' : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap)
        (td' : LkDecodeTcStateData) (m' : Mem 64),
        v2IndTcPost st rt pool envRaw stRaw lh ln r tmpErr' H H' ext ext' ed td' lctxN rest F m' →
        (r = 0#64 → tmpErr' ≠ 0#32) →
        (r ≠ 0#64 → tmpErr' = 0#32 ∧ r = e ∧ LiveExprIn H' r eE) →
        Q (r, ()) m'

end

private theorem tb_l1_to_Γ1b (ro : RoState) {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hnin : nm ∉ lkSfAccHookMod.fns.map Fn.name)
    (hHas : (sfCanonΓL1 lkSfRtLiveMod ro).Has nm S) :
    (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns).Has nm S := by
  intro xs m Q X hs
  rw [foldFnEnv_eq_of_not_mem hnin]
  have h0 := hHas xs m Q X hs
  unfold sfCanonΓL1 at h0 ⊢; generalize lkSfRtLiveMod.fns = fns at h0 ⊢
  exact foldFnEnv_xFree _ _ _ _ _ _ _ _ _ _ _ _ h0

private theorem tb_not_in_l2_of_live {s : Sym} (hs : sfLiveTree.mem s = true) :
    s ∉ lkSfTcEngineSccMod.fns.map Fn.name := fun hm => by
  have hD := sfBudSccCovers_b.2
  simp only [sfCheckDisj5, Bool.and_eq_true] at hD
  have h1 := List.all_eq_true.mp hD.1.1.2 s hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
  rw [hs] at h1; cases h1.1

private theorem tb_not_in_1b_of_live {s : Sym} (hs : sfLiveTree.mem s = true) :
    s ∉ lkSfAccHookMod.fns.map Fn.name := fun hm => by
  have hD := sfBudSccCovers_b.2
  simp only [sfCheckDisj5, Bool.and_eq_true] at hD
  have h1 := List.all_eq_true.mp hD.1.1.1.2 s hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
  rw [hs] at h1; cases h1.1

private theorem tb_easyTag_ctor_hdr {H : LkHeapMap} {e : BitVec 64} {eE : LkExpr}
    (he : LiveExprIn H e eE) (hpi : v2ObsIsEasyWhnfTag eE = true) :
    e ≠ 0#64 ∧ isTaggedScalar e = false ∧
    ∃ eo : LkHeapObj, H e = some eo ∧
      (eo.hdr.tag.setWidth 32 = 0#32 ∨ eo.hdr.tag.setWidth 32 = 3#32 ∨
       eo.hdr.tag.setWidth 32 = 2#32 ∨ eo.hdr.tag.setWidth 32 = 7#32 ∨
       eo.hdr.tag.setWidth 32 = 9#32) := by
  cases eE with
  | bvar _ =>
    rcases he with ⟨_, ⟨h0, hns, ⟨eo, heo, htg, _, _⟩ | ⟨_, hp, _⟩⟩, _, _⟩
    · refine ⟨h0, hns, eo, heo, Or.inl ?_⟩
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, htg]
    · cases hp
  | mvar _ =>
    rcases he with ⟨_, ⟨h0, hns, ⟨eo, heo, htg, _, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · refine ⟨h0, hns, eo, heo, Or.inr (Or.inr (Or.inl ?_))⟩
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, htg]
    · cases hp
  | sort _ =>
    rcases he with ⟨_, ⟨h0, hns, ⟨eo, heo, htg, _, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · refine ⟨h0, hns, eo, heo, Or.inr (Or.inl ?_)⟩
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, htg]
    · cases hp
  | forallE _ _ _ _ =>
    rcases he with ⟨_, _, _, ⟨h0, hns, ⟨eo, heo, htg, _, _⟩ | ⟨_, hp, _⟩⟩, _, _, _⟩
    · refine ⟨h0, hns, eo, heo, Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, htg]
    · cases hp
  | lit _ =>
    rcases he with ⟨_, ⟨h0, hns, ⟨eo, heo, htg, _, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · refine ⟨h0, hns, eo, heo, Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, htg]
    · cases hp
  | fvar _ | const _ _ | app _ _ | lam _ _ _ _ | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ =>
    simp [v2ObsIsEasyWhnfTag] at hpi

private def tb_lkTcWhnfEasyTagSpec : Spec [i64, i64] [i64] :=
  fun (tc, e, ()) m Q _ =>
    ∃ (rt stRaw : BitVec 64) (H : LkHeapMap) (ext : AllocMap) (R : Bag) (eE : LkExpr)
      (R1 R2 R3 F_all : Mem 64 → Prop),
      (cell64 tc stRaw ⋆ R1) m ∧ (cell64 stRaw rt ⋆ R2) m ∧
      (cell (t := i32) (tc + 72#64) 0#32 ⋆ R3) m ∧
      v2HeapInv H R ∧ LiveExprIn H e eE ∧ v2ObsIsEasyWhnfTag eE = true ∧
      HeapReach H (rcSupp R) e ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F_all) m ∧
      ∀ m',
        v2HeapInv (H.incAtN e 1) (rcAdd1 R e) →
        (LkTwoZoneExtInv rt (H.incAtN e 1) LkPersistMap.empty ext ⋆ F_all) m' →
        Q (e, ()) m'

private theorem tb_canon_has_lkTcWhnfEasyTag
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_tc_whnf"
      tb_lkTcWhnfEasyTagSpec := by
  have hnd := UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  let Γ1b := foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let k1 := minFloor + stepCost
  let k2 := minFloor + 2 * stepCost
  have hk2Le : k2 ≤ maxB := by
    have h3 : 2 * stepCost ≤ sfTcSoundBudgetC 0 * (128 + 1) * stepCost :=
      Nat.mul_le_mul_right stepCost (by decide)
    omega
  have hTag0 : (semAt Γ1b minFloor).Has "lk_obj_tag" lkObjTagSpec :=
    api.has_ext
      (List.contains_iff_mem.mp (by
        change (lkSfTcEngineExterns.map Extern.sig).contains _ = true; decide))
      (tb_not_in_l2_of_live (by decide))
      (tb_l1_to_Γ1b ro (tb_not_in_1b_of_live (by decide))
        (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd))
  have hInc0 : (semAt Γ1b minFloor).Has "lk_inc" lkIncSpec :=
    api.has_ext
      (List.contains_iff_mem.mp (by
        change (lkSfTcEngineExterns.map Extern.sig).contains _ = true; decide))
      (tb_not_in_l2_of_live (by decide))
      (tb_l1_to_Γ1b ro (tb_not_in_1b_of_live (by decide)) (sfCanonΓL1_has_inc ro hnd))
  have hMemLean : lean__tc_whnf ∈ lkSfTcEngineSccMod.fns :=
    lkTcFullRecMod_fns_sub_lkSfTcEngineSccMod _ (lkTcFullRecMod_mem_core (by
      dsimp only [lkTcCoreRecFns]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
  have hMemLk : lk_tc_whnf ∈ lkSfTcEngineSccMod.fns :=
    lkTcFullRecMod_fns_sub_lkSfTcEngineSccMod _ (lkTcFullRecMod_mem_core (by
      dsimp only [lkTcCoreRecFns]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
  have hSem : (semL2Plain Γ1b).Has "lk_tc_whnf" tb_lkTcWhnfEasyTagSpec := by
    rintro ⟨tc, e, ⟨⟩⟩ m Q X
      ⟨rt, stRaw, H, ext, R, eE, R1, R2, R3, F_all, h1, h2, h3, hInv, he, hpi, heR, hm, hQ⟩
    obtain ⟨he0, hens, eo, heo, htg⟩ := tb_easyTag_ctor_hdr he hpi
    refine api.hsem Γ1b _ _ _ _ _ _ _
      (api.hbmono Γ1b k2 maxB hk2Le _ _ _ _ _ _ _
        (api.step (k := k2) hMemLk (by omega) (by omega) hk2Le ?_))
    rw [show k2 - stepCost = k1 by omega]
    refine lk_tc_whnf_wp (semAt Γ1b k1) (semAt Γ1b k1) (fun _ _ _ _ _ _ _ h => h) _ m Q X ?_
    refine ⟨stRaw, R1, h1, rt, R2, h2, ?_⟩
    refine ⟨fun r m' => r = (true, e, 0#32, ()) ∧
        v2HeapInv (H.incAtN e 1) (rcAdd1 R e) ∧
        (LkTwoZoneExtInv rt (H.incAtN e 1) LkPersistMap.empty ext ⋆ F_all) m', ?_, ?_⟩
    · refine api.step (k := k1) hMemLean (by omega) (by omega) (by omega) ?_
      rw [show k1 - stepCost = minFloor by omega]
      refine lean__tc_whnf_wp (semAt Γ1b minFloor) (semAt Γ1b minFloor)
        (fun _ _ _ _ _ _ _ h => h) _ m _ _ ?_
      refine ⟨0#32, R3, h3, ?_⟩
      dsimp only; rw [ite_eq_right (fun h : (0#32 : BitVec 32) ≠ 0#32 => h rfl)]
      have hLh : LkLiveHeapInv rt H m := lkTwoZoneExt_to_liveHeapInv hm hInv.1.2.2.2.2.2.1
      obtain ⟨Fo, hmo⟩ := lkLiveHeapInv_obj_sep hLh heo
      refine ⟨fun r m1 => r = (eo.hdr.tag.setWidth 32, ()) ∧ m1 = m,
        hTag0 (e, ()) m _ _ (by
          dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hens]; decide)]
          exact ⟨eo.hdr, _, by dsimp only [LkHeapObj.atPtr] at hmo; fperm hmo, ⟨rfl, rfl⟩⟩),
        ?_⟩
      rintro ⟨tg, ⟨⟩⟩ m1 ⟨htgEq, hm1Eq⟩
      injection htgEq with htgV; subst htgV; cases hm1Eq
      rw [ite_eq_left htg]
      refine ⟨fun _ m' => v2HeapInv (H.incAtN e 1) (rcAdd1 R e) ∧
          (LkTwoZoneExtInv rt (H.incAtN e 1) LkPersistMap.empty ext ⋆ F_all) m',
        hInc0 (e, ()) m _ _ (v2HeapInv_inc hInv (Or.inr (Or.inr ⟨eo, heo⟩))
          (Or.inr (Or.inr heR)) hm fun m' _ hInv' hm' => ⟨hInv', hm'⟩),
        fun _ m' h => ⟨rfl, h⟩⟩
    · rintro ⟨ok, v, err, ⟨⟩⟩ m1 ⟨hrEq, hInv1, hm1⟩
      injection hrEq with hok htl; injection htl with hv htl2; injection htl2 with herr _
      subst hok hv herr
      dsimp only; rw [ite_eq_right (by decide)]
      refine ⟨fun _ m' => m' = m1, ?_, fun _ m' hm' => hm' ▸ hQ m1 hInv1 hm1⟩
      have hDec1 : (semAt Γ1b k1).Has "lk_dec" lkDecExtCoreSpec :=
        api.has_ext
          (List.contains_iff_mem.mp
            (by change (lkSfTcEngineExterns.map Extern.sig).contains _ = true; decide))
          (tb_not_in_l2_of_live (by decide))
          (tb_l1_to_Γ1b ro (tb_not_in_1b_of_live (by decide))
            (sfCanonΓL1_has_dec_ext_core ro hnd))
      exact hDec1 (rt, 1#64, ()) m1 _ _
        (Or.inl (Or.inr (by simp [lkDecNonFreeSpec, isTaggedScalar])))
  intro xs m Q X hs
  have hLe := v2Obs_preEnv_wired86_le_canon deps hL2Sub ro hL1Le
  refine hLe _ _ _ xs m Q X ?_
  unfold sfV2IndPreEnv
  have hNotPre : "lk_tc_whnf" ∉ sfV2IndPreFns.map Fn.name := by decide
  rw [foldFnEnv_eq_of_not_mem hNotPre]
  unfold extendSemEnv
  have hInLk : "lk_tc_whnf" ∈ lkSfTcEngineSccMod.fns.map Fn.name := List.mem_map_of_mem hMemLk
  rw [ite_eq_left hInLk]
  exact hSem xs m Q (fun _ _ _ _ => False) hs

public section

/-- **Compiled All-5-Easy-Tag `lk_v2_ind_tc_whnf` Discharge (`v2Obs_whnfEasyTag_of_canon`, `0`
Semantic TC Hyps!):** discharges `v2ObsWhnfEasyTagSpec rt pool` (for all 5 easy tags `bvar`,
`mvar`, `sort`, `forallE`, `lit`) directly inside `sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain
ro`! -/
theorem v2Obs_whnfEasyTag_of_canon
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
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro))) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_tc_whnf"
      (v2ObsWhnfEasyTagSpec rt pool) := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  have hMono := sfV2IndCanonPreEnv_postMono L1Mod L2PlainMod semL2Plain ro hSemM
  have hConj : v2ObsEnvConj Γc :=
    sfV2IndCanonPreEnv_conj L1Mod L2PlainMod semL2Plain ro hL1Wf hSemM hSemA
  have hWhnfSafe :=
    (v2Obs_canon_has_safe_preFns deps api hL2Sub ro rt pool hL1Le hB128).2.2.2.2.1
  have hWhnfCps := (v2Obs_canon_has_sound_preFns L1Mod L2PlainMod semL2Plain ro).1
  obtain ⟨hAlloc, hFree, _, _⟩ :=
    v2Obs_canon_has_alloc_free_err_dec deps api hL2Sub ro hL1Le hB128
  have hTcEasy := tb_canon_has_lkTcWhnfEasyTag deps api hL2Sub ro hL1Le hB128
  rintro ⟨st, e, ⟨⟩⟩ m Q X
    ⟨envRaw, stRaw, lh, ln, tmpErr, H, ext, ed, td, lctxN, rest, eE, F, hPre, he, hpi, heR, hQ⟩
  have hSafe : Γc "lk_v2_ind_tc_whnf" [i64, i64] [i64] (st, e, ()) m
      (fun r m' => ∃ tmpErr' H' ext' td',
        v2IndTcPost st rt pool envRaw stRaw lh ln r.1 tmpErr' H H' ext ext' ed td' lctxN rest F m' ∧
        (r.1 = 0#64 → tmpErr' ≠ 0#32) ∧
        (r.1 ≠ 0#64 → tmpErr' = 0#32 ∧ ∃ rE, LiveExprIn H' r.1 rE))
      (fun _ _ _ _ => False) :=
    hWhnfSafe (st, e, ()) m _ _
      ⟨envRaw, stRaw, lh, ln, tmpErr, H, ext, ed, td, lctxN, rest, eE, F, hPre, he, heR,
       fun r tmpErr' H' ext' td' m' hp h0 hne => ⟨tmpErr', H', ext', td', hp, h0, hne⟩⟩
  have he0 : e ≠ 0#64 := (tb_easyTag_ctor_hdr he hpi).1
  have hEq : Γc "lk_v2_ind_tc_whnf" [i64, i64] [i64] (st, e, ()) m
      (fun r _ => r.1 ≠ 0#64 → r.1 = e) (fun _ _ _ _ => False) := by
    apply hWhnfCps (st, e, ()) m _ (fun _ _ _ _ => False)
    unfold v2IndTcWhnfSpec v2IndTcExprWrapSpec
    rcases hPre with ⟨_, hCtxNe, hLctxNe, hEnv, hTc, _, _, hLctx, hInv, _, hFr, hm⟩
    refine ⟨tmpErr, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm; fperm hm, fun m0 hm0 => ?_⟩
    have hm0' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
        v2IndTcSliceMem st rt pool envRaw stRaw lh ln 0#32 H ext ed td F) m0 := by
      unfold v2IndTcSliceMem v2IndTcOuterMem; fperm hm0
    have hFr0 : LkExtFramed ext
        (v2IndTcSliceMem st rt pool envRaw stRaw lh ln 0#32 H ext ed td F) := by
      intro q c hq mx hmx
      have h1 : LkExtFramed ext (cell (t := i32) (st + 164#64) tmpErr ⋆
          (cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
           sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
           td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ F)) :=
        fun p cp hp m1 hm1 => hFr p cp hp m1 (by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm hm1)
      exact v2_extFramed_cell32_upd (v2 := 0#32) h1 q c hq mx
        (by unfold v2IndTcSliceMem v2IndTcOuterMem at hmx; fperm hmx)
    refine ⟨envRaw, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm0'; fperm hm0', ?_⟩
    let Qalloc : Post [i64] := fun tc m1 =>
      (tc.1 = 0#64 → ∃ old R, (cell (t := i32) (st + 164#64) old ⋆ R) m1) ∧
      (tc.1 ≠ 0#64 → ∃ (tcCap : Nat) (H1 : LkHeapMap) (td1 : LkDecodeTcStateData),
        let ext1 := AllocMap.insert ext tc.1 tcCap
        let R1 := bagAdd (v2BagOfOptPtr lh)
          (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))
        let F_all := sfTcMem tc.1 stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
            0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
          td1.mem (H1, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆
          region (tc.1 + 120#64) (tcCap - 120) ⋆
          v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F
        120 ≤ tcCap ∧ tc.1.toNat + tcCap < 2 ^ 64 ∧ ext tc.1 = none ∧
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))))
          H H1 ∧
        v2HeapInv H1 R1 ∧
        LkExtFramed ext (td1.mem (H1, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆
          v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) ∧
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆ F_all) m1)
    refine ⟨Qalloc, hAlloc _ m0 _ _ ?_, fun tc m1 ⟨hNull, hNonNull⟩ => ?_⟩
    · dsimp only [UnivV2SimpleIndSafeBase.lkSfV2AllocTcSpec]; rw [ite_eq_right hCtxNe]
      refine ⟨stRaw, _, by unfold v2IndTcSliceMem v2IndTcOuterMem sfCtxMem at hm0'; fperm hm0', ?_⟩
      rw [ite_eq_right hTc.1]
      have hEnvSep : ∃ Re, (cell64 (stRaw + 16#64) envRaw ⋆ cell64 (stRaw + 208#64) td.envVer ⋆
          cell64 (envRaw + 40#64) ed.ver ⋆ Re) m0 := by
        obtain ⟨mT, mER, hu1, hd1, hTm, hER⟩ := sep_iff.mp (by
          unfold v2IndTcSliceMem at hm0'
          fperm hm0' : (td.mem (H, ext) stRaw rt pool envRaw ⋆ (ed.mem (H, ext) envRaw ⋆ _)) m0)
        obtain ⟨mE, mR, hu2, hd2, hEm, _⟩ := sep_iff.mp hER
        unfold LkDecodeEnvData.mem at hEm
        by_cases hes : ed.es = 0#64
        · rw [ite_eq_left hes] at hEm
          have t := sep_iff.mpr ⟨mT, mER, hu1, hd1, hTm,
            sep_iff.mpr ⟨mE, mR, hu2, hd2, hEm.2.2, rfl⟩⟩
          unfold LkDecodeTcStateData.mem lkEnvFullMem lkEnvStructMem at t; exact ⟨_, by fperm t⟩
        · rw [ite_eq_right hes, (hEnv.2.2 hes).2.2.2.2.2.1] at hEm
          have t := sep_iff.mpr ⟨mT, mER, hu1, hd1, hTm,
            sep_iff.mpr ⟨mE, mR, hu2, hd2, hEm.2.2, rfl⟩⟩
          unfold LkDecodeTcStateData.mem lkEnvFullMem lkEnvStructMem at t; exact ⟨_, by fperm t⟩
      obtain ⟨Re, hRe⟩ := hEnvSep
      have hSyncCont : ∀ (H1 : LkHeapMap) (td1 : LkDecodeTcStateData) (m1 : Mem 64),
          LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))))
            H H1 →
          v2HeapInv H1 (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) →
          LkExtFramed ext (td1.mem (H1, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆
            v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) →
          (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
           td1.mem (H1, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆
           v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) m1 →
          ∃ (rt0 : BitVec 64) (Rrt : Mem 64 → Prop), (cell64 stRaw rt0 ⋆ Rrt) m1 ∧
          c0MheapMallocSpec (rt0, 120#64, ()) m1 (fun r_tc m2 =>
            if r_tc.1 = 0#64 then Qalloc (0#64, ()) m2
            else
              ∃ (h0 mrd0 fuel0 : BitVec 64) (Rc : Mem 64 → Prop),
                (cell64 (st + 4912#64 + 8#64) h0 ⋆ cell64 (st + 4912#64 + 16#64) mrd0 ⋆
                 cell64 (st + 4912#64 + 24#64) fuel0 ⋆ Rc) m2 ∧
                sfTcInitSpec (r_tc.1, stRaw, 1#32, v2ClampMaxRd mrd0, v2ClampFuel fuel0, h0, ()) m2
                  (fun _ m3 =>
                    if st + 168#64 = 0#64 then Qalloc (r_tc.1, ()) m3
                    else
                      ∃ (lh0 ln0 lp0 dlh dln dlp : BitVec 64) (Rl : Mem 64 → Prop),
                        (sfLocalCtxMem (st + 168#64) lh0 ln0 lp0 ⋆
                         sfLocalCtxMem (r_tc.1 + 8#64) dlh dln dlp ⋆ Rl) m3 ∧
                        lkIncSpec (lh0, ()) m3 (fun _ m4 =>
                          ∃ (lh1 ln1 lp1 dlh1 dln1 dlp1 : BitVec 64) (Rl1 : Mem 64 → Prop),
                            (sfLocalCtxMem (st + 168#64) lh1 ln1 lp1 ⋆
                             sfLocalCtxMem (r_tc.1 + 8#64) dlh1 dln1 dlp1 ⋆ Rl1) m4 ∧
                            ∀ m5, (sfLocalCtxMem (st + 168#64) lh1 ln1 lp1 ⋆
                                   sfLocalCtxMem (r_tc.1 + 8#64) lh1 ln1 lp1 ⋆ Rl1) m5 →
                              Qalloc (r_tc.1, ()) m5) (fun _ _ _ _ => False))
                            (fun _ _ _ _ => False))
            (fun _ _ _ _ => False) := by
        intro H1 td1 m1 hle1 hInv1 hFr1 hm1
        refine ⟨rt, _, by unfold LkDecodeTcStateData.mem at hm1; fperm hm1, ?_⟩
        refine lkTwoZoneExt_malloc_buf (by fperm hm1) fun tcRaw m2 hres => ?_
        rcases hres with ⟨rfl, hm2⟩ |
          ⟨tcCap, htcNe, _, hcapGe, _, _, _, htcFit, hextNone, _, hm2⟩
        · dsimp only; rw [ite_eq_left rfl]
          exact ⟨fun _ => ⟨0#32,
            LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
            td1.mem (H1, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆
            cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
            sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F,
            by unfold v2IndTcOuterMem at hm2; fperm hm2⟩,
            fun h => absurd rfl h⟩
        · dsimp only; rw [ite_eq_right htcNe]
          have hcap120 : 120 ≤ tcCap := by simpa using hcapGe
          refine ⟨0#64, 64#64, 128#64, _, by unfold v2IndTcOuterMem sfCtxMem at hm2; fperm hm2, ?_⟩
          rw [show v2ClampMaxRd 64#64 = 64#64 by decide, show v2ClampFuel 128#64 = 128#64 by decide]
          rw [region_split_at (p := tcRaw) (a := 120) (b := tcCap) hcap120 (by omega)] at hm2
          obtain ⟨st0, lh0, ln0, lp0, ds0, er0, lps0, rd0, mrd0, fuel0, err0, pad0,
            de10, de20, dnm0, hooks0, nms0, hmTc0⟩ :=
            sf_region120_to_tc (by fperm hm2 : (region tcRaw 120 ⋆ _) m2)
          refine ⟨st0, lh0, ln0, lp0, ds0, er0, lps0, rd0, mrd0, fuel0, err0, pad0,
            de10, de20, dnm0, hooks0, nms0, pool, _,
            by unfold LkDecodeTcStateData.mem at hmTc0; fperm hmTc0, fun m3 hm3 => ?_⟩
          dsimp only; rw [ite_eq_right hLctxNe]
          refine ⟨lh, ln, pool, 1#64, 0#64, pool, _,
            by unfold v2IndTcOuterMem sfTcMem at hm3; fperm hm3, ?_⟩
          have hLctx1 : LiveLctxChainMemSafe H1 lctxN lh := by
            cases hLctx with
            | nil => exact LiveLctxChainMemSafe.nil
            | cons hnot hc hent hrest =>
              refine UnivTcTotalTermBase.liveLctxChainMemSafe_mono_on hle1 (heapClosed_reach H _)
                (TwoZoneReach.root ?_) (.cons hnot hc hent hrest)
              unfold rcSupp bagAdd v2BagOfOptPtr bagSingle; rw [ite_eq_right hc.1]
              simp only [↓reduceIte]; omega
          have hLhLive : LkLiveObjAtH H1 lh := by
            cases hLctx1 with
            | nil => exact Or.inr (Or.inl (by decide))
            | cons _ hc _ _ =>
              rcases hc with ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩
              · exact Or.inr (Or.inr ⟨o, ho⟩)
              · cases hp
          have hLhReach : lh = 0#64 ∨ isTaggedScalar lh = true ∨
              HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd ed.bag
                (bagAdd (v2BagOfOptPtr lh) rest)))) lh := by
            cases hLctx1 with
            | nil => exact Or.inr (Or.inl (by decide))
            | cons _ hc _ _ =>
              right; right; refine TwoZoneReach.root ?_
              unfold rcSupp bagAdd v2BagOfOptPtr bagSingle; rw [ite_eq_right hc.1]
              simp only [↓reduceIte]; omega
          refine v2HeapInv_inc hInv1 hLhLive hLhReach (by fperm hm3) fun m4 hleInc hInv4 hm4 => ?_
          refine ⟨lh, ln, pool, 1#64, 0#64, pool, _,
            by unfold v2IndTcOuterMem sfTcMem at hm4; fperm hm4, fun m5 hm5 => ?_⟩
          refine ⟨fun h => absurd h htcNe, fun _ => ?_⟩
          have hBagEq4 : rcAdd1 (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))
              lh = bagAdd (v2BagOfOptPtr lh) (bagAdd td1.bag
                (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) := by
            have hne0 : lh ≠ 0#64 := by
              cases hLctx1 with | nil => decide | cons _ hc _ _ => exact hc.1
            funext q; unfold rcAdd1 bagAdd v2BagOfOptPtr bagSingle; rw [ite_eq_right hne0]
            split <;> omega
          have hTdMono : ∀ {HA HB : LkHeapMap} {m' : Mem 64},
              td1.mem (HA, ext) stRaw rt pool envRaw m' →
              td1.mem (HB, ext) stRaw rt pool envRaw m' := by
            intro HA HB m' h
            have hMap : ∀ {d : LkDecodeExprMapData} {p : BitVec 64} {mx : Mem 64},
                d.mem (HA, ext) p mx → d.mem (HB, ext) p mx := by
              intro d p mx hm'; unfold LkDecodeExprMapData.mem at hm' ⊢
              by_cases hes : d.es = 0#64
              · rw [ite_eq_left hes] at hm' ⊢; exact hm'
              · rw [ite_eq_right hes] at hm' ⊢
                cases htok : d.tokEs <;> simp only [htok] at hm' ⊢; exact hm'
            have hPset : ∀ {d : LkDecodeExprPsetData} {p : BitVec 64} {mx : Mem 64},
                d.mem (HA, ext) p mx → d.mem (HB, ext) p mx := by
              intro d p mx hm'; unfold LkDecodeExprPsetData.mem at hm' ⊢
              by_cases hes : d.es = 0#64
              · rw [ite_eq_left hes] at hm' ⊢; exact hm'
              · rw [ite_eq_right hes] at hm' ⊢
                cases htok : d.tokEs <;> simp only [htok] at hm' ⊢; exact hm'
            unfold LkDecodeTcStateData.mem at h ⊢
            have smB : ∀ {A A' B B' : Mem 64 → Prop} {mx},
                (∀ my, A my → A' my) → (∀ my, B my → B' my) → (A ⋆ B) mx → (A' ⋆ B') mx :=
              fun f g hx => by
                obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hx
                exact sep_iff.mpr ⟨m1, m2, hu, hd, f m1 h1, g m2 h2⟩
            exact smB (fun _ => smB (fun _ => smB (fun _ => smB (fun _ => smB (fun _ =>
              smB (fun _ => smB (fun _ => smB (fun _ => id) (fun _ => hMap)) (fun _ => hMap))
                (fun _ => hMap)) (fun _ => hMap)) (fun _ => hMap)) (fun _ => hPset))
              (fun _ => hPset)) (fun _ => id) h
          have hFr4 : LkExtFramed ext (td1.mem (H1.incAtN lh 1, ext) stRaw rt pool envRaw ⋆
              ed.mem (H, ext) envRaw ⋆ v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) :=
            fun q c hq mx hmx => hFr1 q c hq mx (by
              have h1 := sep_mono (fun _ h => hTdMono (HA := H1.incAtN lh 1) (HB := H1) h)
                (by fperm hmx)
              fperm h1)
          refine ⟨tcCap, H1.incAtN lh 1, td1, hcap120, htcFit, hextNone,
            lkHeapLeOn_reach_trans hle1 (hleInc.anti fun _ _ => trivial), hBagEq4 ▸ hInv4, hFr4, ?_⟩
          have hm5a : (LkTwoZoneExtInv rt (H1.incAtN lh 1) LkPersistMap.empty
              (AllocMap.insert ext tcRaw tcCap) ⋆
              sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
                0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
              td1.mem (H1, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆
              region (tcRaw + 120#64) (tcCap - 120) ⋆
              v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) m5 := by
            unfold sfTcMem sfLocalCtxMem at hm5 ⊢
            unfold v2IndTcOuterMem LkDecodeTcStateData.mem sfLocalCtxMem
            fperm hm5
          have hm5b := sep_mono (fun _ => hTdMono (HA := H1) (HB := H1.incAtN lh 1)) (by fperm hm5a)
          fperm hm5b
      refine ⟨envRaw, td.envVer, ed.ver, Re, by rw [ite_eq_right hEnv.1]; exact hRe, ?_⟩
      dsimp only; rw [show lkSfMixEnvVer envRaw ed.ver = lkTcEnvVerTag envRaw ed.ver from rfl,
        ite_eq_right (fun h : envRaw ≠ envRaw => h rfl)]
      by_cases hv : td.envVer ≠ lkTcEnvVerTag envRaw ed.ver
      · rw [ite_eq_left hv]
        refine ⟨rt, pool, envRaw, H, ext, bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest), td,
          ed.mem (H, ext) envRaw ⋆ v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F,
          hTc, hInv,
          fun q c hq mx hmx => hFr0 q c hq mx (by unfold v2IndTcSliceMem; fperm hmx),
          by unfold v2IndTcSliceMem at hm0'; fperm hm0',
          fun H1 td1 m1 hle1 _ _ _ _ ⟨_, hInv1, hFr1⟩ hm1 =>
            ⟨td1.envVer,
              LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
              cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
              TypeChecker.LocalCtxProofs.lkNameGenMem (stRaw + 24#64) td1.ngPfx td1.ngIdx ⋆
              td1.c0.mem (H1, ext) (stRaw + 40#64) ⋆ td1.c1.mem (H1, ext) (stRaw + 64#64) ⋆
              td1.c2.mem (H1, ext) (stRaw + 88#64) ⋆ td1.c3.mem (H1, ext) (stRaw + 112#64) ⋆
              td1.c4.mem (H1, ext) (stRaw + 136#64) ⋆ td1.s0.mem (H1, ext) (stRaw + 160#64) ⋆
              td1.s1.mem (H1, ext) (stRaw + 184#64) ⋆ ed.mem (H, ext) envRaw ⋆
              v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F,
              by unfold LkDecodeTcStateData.mem at hm1; fperm hm1, fun m2 hm2 =>
              let td1' : LkDecodeTcStateData := { td1 with envVer := lkTcEnvVerTag envRaw ed.ver }
              have hFr1' : LkExtFramed ext (td1'.mem (H1, ext) stRaw rt pool envRaw ⋆
                  ed.mem (H, ext) envRaw ⋆
                    v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) := by
                intro q c hq mx hmx
                have h1 : LkExtFramed ext (cell64 (stRaw + 208#64) td1.envVer ⋆
                    (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
                     TypeChecker.LocalCtxProofs.lkNameGenMem (stRaw + 24#64) td1.ngPfx td1.ngIdx ⋆
                     td1.c0.mem (H1, ext) (stRaw + 40#64) ⋆ td1.c1.mem (H1, ext) (stRaw + 64#64) ⋆
                     td1.c2.mem (H1, ext) (stRaw + 88#64) ⋆ td1.c3.mem (H1, ext) (stRaw + 112#64) ⋆
                     td1.c4.mem (H1, ext) (stRaw + 136#64) ⋆ td1.s0.mem (H1, ext) (stRaw + 160#64) ⋆
                     td1.s1.mem (H1, ext) (stRaw + 184#64) ⋆ ed.mem (H, ext) envRaw ⋆
                     v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F)) :=
                  fun p cp hp my hmy => hFr1 p cp hp my
                    (by unfold LkDecodeTcStateData.mem; fperm hmy)
                exact v2_extFramed_cell64_upd (v2 := lkTcEnvVerTag envRaw ed.ver) h1 q c hq mx
                  (by unfold td1' LkDecodeTcStateData.mem at hmx; fperm hmx)
              hSyncCont H1 td1' m2 hle1 hInv1 hFr1'
                (by unfold td1' LkDecodeTcStateData.mem; fperm hm2)⟩⟩
      · rw [ite_eq_right hv]
        exact hSyncCont H td m0 (LkHeapLeOn.refl _ H) hInv
          (fun q c hq mx hmx => hFr0 q c hq mx (by unfold v2IndTcSliceMem; fperm hmx))
          (by unfold v2IndTcSliceMem at hm0'; fperm hm0')
    · dsimp only; by_cases htc0 : tc.1 = 0#64
      · rw [ite_eq_left htc0]
        obtain ⟨old, R, hmOld⟩ := hNull htc0
        exact ⟨old, R, hmOld, fun _ _ h => absurd rfl h⟩
      · rw [ite_eq_right htc0]
        obtain ⟨tcCap, H1, td1, hcap120, htcFit, hextNone, hle01, hInv1, hFr1, hm1⟩ := hNonNull htc0
        let ext1 := AllocMap.insert ext tc.1 tcCap
        let R1 := bagAdd (v2BagOfOptPtr lh)
          (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))
        let F_all := sfTcMem tc.1 stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
            0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
          td1.mem (H1, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆
          region (tc.1 + 120#64) (tcCap - 120) ⋆
          v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F
        have he1 : LiveExprIn H1 e eE := liveExprIn_mono_on hle01 (heapClosed_reach H _) heR he
        have heR1 : HeapReach H1 (rcSupp R1) e :=
          heapReach_mono_roots (fun q hq => by simp only [R1, rcSupp, bagAdd] at hq ⊢; omega)
            (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach H _) hle01
              (fun _ hq => TwoZoneReach.root hq) e heR)
        refine ⟨fun r m2 => r.1 = e ∧ v2HeapInv (H1.incAtN e 1) (rcAdd1 R1 e) ∧
            (LkTwoZoneExtInv rt (H1.incAtN e 1) LkPersistMap.empty ext1 ⋆ F_all) m2,
          hTcEasy (tc.1, e, ()) m1 _ _ ⟨rt, stRaw, H1, ext1, R1, eE, _, _, _, F_all,
            by unfold sfTcMem at hm1; fperm hm1,
            by unfold LkDecodeTcStateData.mem at hm1; fperm hm1,
            by unfold sfTcMem sfKernelDiagMem at hm1; fperm hm1,
            hInv1, he1, hpi, heR1, hm1, fun m2 hInv2 hm2 => ⟨rfl, hInv2, hm2⟩⟩,
          fun r m2 ⟨hrEq, hInv2, hm2⟩ => ?_⟩
        dsimp only; rw [hrEq]
        have hm2_0 : ∃ R, (cell (t := i32) (tc.1 + 72#64) 0#32 ⋆ R) m2 := by
          dsimp only [F_all] at hm2; unfold sfTcMem sfKernelDiagMem at hm2; exact ⟨_, by fperm hm2⟩
        obtain ⟨R_te0, hm2_te0⟩ := hm2_0
        refine ⟨0#32, R_te0, hm2_te0, ?_⟩
        refine ⟨fun _ _ => True, hFree (tc.1, ()) m2 _ _ ?_, fun _ _ _ => ?_⟩
        · dsimp only [lkSfFreeTcSpec]; rw [ite_eq_right htc0]
          have hm2_sr : ∃ R, (cell64 tc.1 stRaw ⋆ cell64 stRaw rt ⋆ R) m2 := by
            dsimp only [F_all] at hm2; unfold sfTcMem LkDecodeTcStateData.mem at hm2
            exact ⟨_, by fperm hm2⟩
          obtain ⟨R_sr, hm2_sr'⟩ := hm2_sr
          refine ⟨stRaw, rt, R_sr, hm2_sr', ?_⟩
          let R2 := bagAdd (v2BagOfOptPtr e)
            (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))
          have hBagSwap : rcAdd1 R1 e = bagAdd (v2BagOfTcTmp lh 0#64 0#64 0#64) R2 := by
            funext q; simp only [R1, R2, rcAdd1, v2BagOfTcTmp, bagAdd, v2BagOfOptPtr, he0,
              ↓reduceIte, bagSingle, bagEmpty]
            split <;> split <;> omega
          have hFrD : LkExtFramed ext1
              (sfTcMem tc.1 stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
                 0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆ cell64 stRaw rt ⋆
               (cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
                TypeChecker.LocalCtxProofs.lkNameGenMem (stRaw + 24#64) td1.ngPfx td1.ngIdx ⋆
                td1.c0.mem (H1, ext) (stRaw + 40#64) ⋆ td1.c1.mem (H1, ext) (stRaw + 64#64) ⋆
                td1.c2.mem (H1, ext) (stRaw + 88#64) ⋆ td1.c3.mem (H1, ext) (stRaw + 112#64) ⋆
                td1.c4.mem (H1, ext) (stRaw + 136#64) ⋆ td1.s0.mem (H1, ext) (stRaw + 160#64) ⋆
                td1.s1.mem (H1, ext) (stRaw + 184#64) ⋆ cell64 (stRaw + 208#64) td1.envVer ⋆
                ed.mem (H, ext) envRaw ⋆ region (tc.1 + 120#64) (tcCap - 120) ⋆
                v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F)) := by
            intro q c hq mx hmx
            by_cases hqt : q = tc.1
            · subst hqt
              exact sep_mem_of_left (P := cell64 tc.1 stRaw)
                (by unfold sfTcMem at hmx; fperm hmx) fun _ => cell64_mem_base
            · simp only [ext1, AllocMap.insert, hqt, ↓reduceIte] at hq
              have hSl : ((td1.mem (H1, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆
                  v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) ⋆
                  (sfTcMem tc.1 stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
                    0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
                  region (tc.1 + 120#64) (tcCap - 120))) mx := by
                unfold LkDecodeTcStateData.mem; fperm hmx
              obtain ⟨mS, mO, hu, _, hmS, _⟩ := sep_iff.mp hSl
              rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
              exact Or.inl (hFr1 q c hq mS hmS)
          have hHm2D : (LkTwoZoneExtInv rt (H1.incAtN e 1) LkPersistMap.empty ext1 ⋆
              sfTcMem tc.1 stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
                0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
              cell64 stRaw rt ⋆
              (cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
               TypeChecker.LocalCtxProofs.lkNameGenMem (stRaw + 24#64) td1.ngPfx td1.ngIdx ⋆
               td1.c0.mem (H1, ext) (stRaw + 40#64) ⋆ td1.c1.mem (H1, ext) (stRaw + 64#64) ⋆
               td1.c2.mem (H1, ext) (stRaw + 88#64) ⋆ td1.c3.mem (H1, ext) (stRaw + 112#64) ⋆
               td1.c4.mem (H1, ext) (stRaw + 136#64) ⋆ td1.s0.mem (H1, ext) (stRaw + 160#64) ⋆
               td1.s1.mem (H1, ext) (stRaw + 184#64) ⋆ cell64 (stRaw + 208#64) td1.envVer ⋆
               ed.mem (H, ext) envRaw ⋆ region (tc.1 + 120#64) (tcCap - 120) ⋆
               v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F)) m2 := by
            dsimp only [F_all] at hm2; unfold LkDecodeTcStateData.mem at hm2; fperm hm2
          refine ⟨rt, stRaw, lh, ln, pool, 1#32, 0#32, 0#64, 0#64, 64#64, 128#64, 0#32, 0#32,
            0#64, 0#64, 0#64, 0#64, 128#64 * 1024#64 * 1024#64, H1.incAtN e 1, ext1, R2, _,
            hBagSwap ▸ hInv2, hFrD, hHm2D,
            fun H3 m3 _ _ _ hm3 => ?_⟩
          have hExt1Erase : ext1.erase tc.1 = ext := by
            funext q; by_cases hqt : q = tc.1
            · subst hqt; simp [ext1, AllocMap.erase, hextNone]
            · simp [ext1, AllocMap.erase, hqt]
          have hm3' : (sfTcMem tc.1 stRaw 1#64 0#64 pool 1#32 0#32 0#64 0#64 64#64 128#64
              0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
              (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext1 ⋆
               td1.mem (H1, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆
               region (tc.1 + 120#64) (tcCap - 120) ⋆
               v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F)) m3 := by
            unfold LkDecodeTcStateData.mem; fperm hm3
          have hReg1 := sf_tc_to_region120 hm3'
          have hReg2 : ((region tc.1 120 ⋆ region (tc.1 + 120#64) (tcCap - 120)) ⋆
              (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext1 ⋆
               td1.mem (H1, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆
               v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F)) m3 := by fperm hReg1
          rw [region_merge_eq (n := tcCap) (by omega) (by omega)] at hReg2
          have hFrE : LkExtFramed (ext1.erase tc.1)
              (td1.mem (H1, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆
               v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) := by
            rw [hExt1Erase]; exact hFr1
          exact lkTwoZoneExt_free_buf htc0 (by omega) (AllocMap.insert_self ext tc.1 tcCap)
            hFrE (by fperm hReg2) fun _ _ => trivial
        · dsimp only [v2IndTcExprTail]
          rw [ite_eq_right (by intro h; rcases h with h | h; exact he0 h; exact h rfl)]
          exact fun _ => rfl
  have hXFree : EnvXFree Γc := by
    unfold Γc sfV2IndCanonPreEnv sfV2IndPreEnv; exact foldFnEnv_xFree _ _ _ _
  refine hMono _ _ _ _ _ _ _ _ (fun r m' ⟨⟨tmpErr', H', ext', td', hPost, h0, hne⟩, hEqR⟩ => ?_)
    (v2Obs_envXFree_to_xMono hXFree _ _ _ _ _ _ _ _ (fun _ _ _ _ h => h.elim) (hConj hSafe hEq))
  refine hQ r.1 tmpErr' H' ext' td' m' hPost h0 fun hrNe => ?_
  obtain ⟨hte0, _⟩ := hne hrNe
  have hrEq : r.1 = e := hEqR hrNe
  refine ⟨hte0, hrEq, ?_⟩
  rw [hrEq]
  exact liveExprIn_mono_on hPost.1.2 (heapClosed_reach H _) heR he

/-- **Compiled `v2ObsWhnfPosSpec` Discharge (`v2Obs_whnfPos_of_canon`):**
discharges `(sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_tc_whnf"
(v2ObsWhnfPosSpec envInd lkenvTmp lps vd0 rt pool)` directly from compiled
`v2Obs_whnfEasyTag_of_canon` + `lkV2IndTcWhnfSpec` (with ZERO C0/QBE/WP hypotheses on positive
fields `vd0.IsPosField curFi curV` or easy-tag expressions `v2ObsIsEasyWhnfTag curE = true`,
and a pure Layer-1 residual only on non-easy non-positive redexes)! -/
theorem v2Obs_whnfPos_of_canon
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
    {envInd : Spec.VEnv} {lkenvTmp : LkEnv} {lps : List LkName}
    {vd0 : VInductDecl} {rt pool : BitVec 64}
    (hTrDet : ∀ {Δ e v1 v2},
      TrExprS envInd lkenvTmp lps Δ e v1 → TrExprS envInd lkenvTmp lps Δ e v2 → v1 = v2)
    (hNonEasy : ∀ {Δ curE curV curFi},
      TrExprS envInd lkenvTmp lps Δ curE curV →
      v2ObsIsEasyWhnfTag curE = false → ¬ vd0.IsPosField curFi curV →
      ∀ {st envRaw stRaw lh ln te H ext ed td lctxN rest F m cur},
        v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN rest F m →
        LiveExprIn H cur curE →
        HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) cur →
        sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro "lk_v2_ind_tc_whnf" [i64, i64] [i64]
          (st, cur, ()) m
          (fun w m1 => w.1 ≠ 0#64 → ∀ te1 H1 ext1 td1 wE wV,
            v2IndTcPost st rt pool envRaw stRaw lh ln w.1 te1 H H1 ext ext1 ed td1 lctxN rest F m1 →
            LiveExprIn H1 w.1 wE → TrExprS envInd lkenvTmp lps Δ wE wV →
            vd0.IsPosField curFi wV → vd0.IsPosField curFi curV)
          (fun _ _ _ _ => False)) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_tc_whnf"
      (v2ObsWhnfPosSpec envInd lkenvTmp lps vd0 rt pool) := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  have hWhnfSafe :=
    (v2Obs_canon_has_safe_preFns deps api hL2Sub ro rt pool hL1Le hB128).2.2.2.2.1
  have hWhnfEasy := v2Obs_whnfEasyTag_of_canon deps api hL2Sub ro rt pool hL1Le hB128 hL1Wf
    hSemM hSemA
  have hMono := sfV2IndCanonPreEnv_postMono L1Mod L2PlainMod semL2Plain ro hSemM
  have hXFree : EnvXFree Γc := by
    unfold Γc sfV2IndCanonPreEnv sfV2IndPreEnv; exact foldFnEnv_xFree _ _ _ _
  rintro ⟨st, cur, ⟨⟩⟩ m Q X
    ⟨envRaw, stRaw, lh, ln, te, H, ext, ed, td, lctxN, rest, Δ, curE, curV, curFi, F,
     hPre, hCurL, hCurR, hCurTr, hQ⟩
  by_cases hPos : vd0.IsPosField curFi curV
  · exact hWhnfSafe (st, cur, ()) m Q X
      ⟨envRaw, stRaw, lh, ln, te, H, ext, ed, td, lctxN, rest, curE, F, hPre, hCurL, hCurR,
       fun w _ _ _ _ m1 _ _ _ => hQ w m1 (fun _ _ _ _ _ _ _ _ _ _ _ => hPos)⟩
  · by_cases hEasy : v2ObsIsEasyWhnfTag curE = true
    · exact hWhnfEasy (st, cur, ()) m Q X
        ⟨envRaw, stRaw, lh, ln, te, H, ext, ed, td, lctxN, rest, curE, F, hPre, hCurL, hEasy, hCurR,
         fun w te1 H1 ext1 td1 m1 hPost _ hne => hQ w m1 fun hw0 _ H1' _ _ wE wV hPost' hwL hwTr
           hwPos => by
           obtain ⟨_, rfl, hwCurL⟩ := hne hw0
           have hLh1 : LkLiveHeapInv rt H1 m1 :=
             lkTwoZoneExt_to_liveHeapInv (by fperm hPost.2.2.2.2.2.2.2.2.2)
               hPost.2.2.2.2.2.2.1.1.2.2.2.2.2.1
           have hLh1' : LkLiveHeapInv rt H1' m1 :=
             lkTwoZoneExt_to_liveHeapInv (by fperm hPost'.2.2.2.2.2.2.2.2.2)
               hPost'.2.2.2.2.2.2.1.1.2.2.2.2.2.1
           have hEqE : wE = curE := v2Obs_liveHeapInv_expr_det hLh1' hLh1 hwL hwCurL
           subst hEqE
           exact (hTrDet hwTr hCurTr) ▸ hwPos⟩
    · have hEasyF : v2ObsIsEasyWhnfTag curE = false := Bool.eq_false_iff.mpr hEasy
      exact hXFree _ _ _ _ _ _ _ _ (hMono _ _ _ _ _ _ _ _ (fun w m1 hw => hQ w.1 m1 hw)
        (hNonEasy hCurTr hEasyF hPos hPre hCurL hCurR))

end

#assert_std3 v2Obs_liveHeapInv_expr_det
#assert_std3 v2Obs_tcFamily_plain_of_lower
#assert_std3 v2Obs_tcFamily_modeV_of_strictAccel
#assert_std3 v2Obs_canon_has_alloc_free_err_dec
#assert_std3 v2ObsTcAllocPostMem
#assert_std3 v2ObsTcFreePreMem
#assert_std3 v2Obs_allocFreeTc_bridge_of_canon
#assert_std3 v2ObsIsEasyWhnfTag
#assert_std3 v2ObsWhnfEasyTagSpec
#assert_std3 v2Obs_whnfEasyTag_of_canon
#assert_std3 v2Obs_whnfPos_of_canon

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalCloseTcBridge
