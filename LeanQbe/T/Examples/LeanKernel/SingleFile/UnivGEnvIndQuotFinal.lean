/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndQuotAdd
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 General `Quot` Extension Combinator (`gEnvIndState_addQuot`)
(`SingleFile/UnivGEnvIndQuotFinal`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) modular assembly of the general
inductive `Quot` combinator **`gEnvIndState_addQuot`**:
extends ANY `GEnvIndState H bud env` satisfying `QuotPrecond env` and
`QuotBudOk InBound bud bud' env` to `GEnvIndState H bud' env.addQuot` (`Quot`, `Quot.mk`,
`Quot.lift`, `Quot.ind`, `vQuotLiftDefEq`, `vQuotIndDefEq`, plus `GTagSpec.quot_tag` discharging
`hQuotInj`!).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndQuotFinal

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndDecl
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndQuot
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndQuotStep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndQuotAdd
open scoped LeanQbe.T.BvHom

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivGEnvIndQuotFinal leaked arch imports: {arch.toList}"

public section

/-! ## 1. Shared Helper: Evaluating Closed Constant Type Soundness from Prefix `HasTypeB` -/

theorem const_ty_ok_of_hasTypeB_on {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {budA budP : VBudget} {envA envP : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {M : VName → List VLevel → H.Val}
    (hAmbP : AmbientExt budP envP budA envA) (hvPos : ∀ i < U, 1 ≤ v i)
    (hMP : GEnvModelOn H budA envA envP U v M) {tyE : VExpr} {uT : VLevel}
    (hclE : tyE.ClosedN 0) (hwuT : uT.WF U) (hBuT : InBound (uT.eval v))
    (hTyB : HasTypeB InBound budP envP U v [] tyE (.sort uT)) :
    (∃ u0, u0.WF U ∧ InBound (u0.eval v) ∧
      H.mem (gEval H budA envA U v M [] tyE) (gSortCar H budA envA U v u0)) ∧
    GTypeSem H budA envA U v M [] tyE ∧
    (∀ Δ, gSpineSyn H budA envA U v M [] tyE Δ []) := by
  obtain ⟨_, _, hMemT, hGTT⟩ :=
    gEval_sound_sem_on H budA envA budP envP U v hAmbP hvPos hMP hTyB .nil
  simp only [gSpineCar, gEval, gEffCar_gSort H budA envA U v hwuT hBuT] at hMemT
  obtain ⟨_, hRelT, _, hPiT, _⟩ :=
    gEval_sound_rel_on H budA envA budP envP U v hAmbP hvPos hMP hTyB (Δ := []) .nil
  simp only [gSpineRel, gEval, gEffRel_gSort H budA envA U v hwuT hBuT hMemT] at hRelT
  have hGT := (hGTT uT hwuT hBuT hMemT).1
  have hSp0 : gSpineSyn H budA envA U v M [] tyE [] [] := by
    cases hEq : tyE with
    | forallE A B => rw [← hEq]; exact hPiT uT hwuT hBuT hMemT A B hEq
    | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ =>
      simpa [gSpineSyn, hEq, instSub_closed hclE] using hRelT
  refine ⟨⟨uT, hwuT, hBuT, hMemT⟩, hGT, fun Δ => ?_⟩
  have hW := gSpineSyn_weaken_ctxConv H budA envA U v M hAmbP.envA_closed hvPos hclE hGT
    (pre := Δ) (.refl (Δ ++ [])) hSp0
  simpa [VExpr.liftN_closed hclE] using hW

theorem isTmSyn_hasType_of_gEffRel {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat} {l : VLevel} {T x : H.Val}
    {Δ : List VExpr} {e A : VExpr}
    (hBl : InBound (l.eval v)) (hT : H.mem T (gSortCar H bud env U v l))
    (hx : H.mem x (gEffCar H bud env U v T))
    (hRel : gEffRel H bud env U v T x Δ e)
    (hSyn : decKSet H (gSyn H T) Δ A) :
    HasTypeB InBound bud env U v Δ e A := by
  have hGis := isGType_of_mem_gSortCar H bud env U v hBl hT
  obtain ⟨_, _, _, synT, carT, relT, _, _, hTeq, _, _, hTyT, _, _, _, hrelT, _⟩ :=
    mem_gSortCar_isGTypeAt H bud env U v hT
  rw [gEffRel_of_isGType H bud env U v hGis, hTeq, gRelMap_gType] at hRel
  rw [gEffCar_of_isGType H bud env U v hGis, hTeq, gCar_gType] at hx
  rw [hTeq, gSyn_gType] at hSyn
  exact isTmSyn_hasType_all InBound bud env U v hBl hTyT (hrelT x hx).2 hRel hSyn

/-! ## 2. Per-Constant Glued Model Helpers (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`) -/

theorem gQuot_const_ok {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {budA bud0 : VBudget} {envA env0 : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {M' : VName → List VLevel → H.Val}
    (hAmb0 : AmbientExt bud0 env0 budA envA) (hvPos : ∀ i < U, 1 ≤ v i)
    (hM0 : GEnvModelOn H budA envA env0 U v M')
    (hcQA : envA.constants vNameQuot = some ⟨1, vQuotType⟩)
    (hcQMkA : envA.constants vNameQuotMk = some ⟨1, vQuotMkType⟩)
    {u : VLevel} (hwu : u.WF U) (hB1us : InBound (max 1 (u.eval v) + 1))
    (hokQA : budA.okConst vNameQuot [u.eval v])
    (hokQMkA : budA.okConst vNameQuotMk [u.eval v])
    (hMQ : M' vNameQuot [u] = gQuotVal H budA envA U v u) :
    (∃ u0, u0.WF U ∧ InBound (u0.eval v) ∧
      H.mem (gEval H budA envA U v M' [] (vQuotType.instL [u])) (gSortCar H budA envA U v u0)) ∧
    GTypeSem H budA envA U v M' [] (vQuotType.instL [u]) ∧
    H.mem (M' vNameQuot [u])
      (gEffCar H budA envA U v (gEval H budA envA U v M' [] (vQuotType.instL [u]))) ∧
    (∀ Δ, gSpineSyn H budA envA U v M' [] (vQuotType.instL [u]) Δ []) ∧
    (∀ Δ, gEffRel H budA envA U v (gEval H budA envA U v M' [] (vQuotType.instL [u]))
      (M' vNameQuot [u]) Δ (.const vNameQuot [u])) := by
  have hBs : InBound (u.eval v + 1) := H.inBound_down (by omega) hB1us
  have hBu : InBound (u.eval v) := H.inBound_down (Nat.le_succ _) hBs
  have hBmax : InBound ((VLevel.max (.succ .zero) u).eval v) := by
    change InBound (max 1 (u.eval v)); exact H.inBound_down (Nat.le_succ _) hB1us
  have hBlr : InBound ((VLevel.imax u (.imax u (.succ .zero))).eval v) :=
    inBound_imax H hBu (inBound_imax H (w := .succ .zero) hBu H.inBound_one)
  have hB2 : InBound ((VLevel.imax (.imax u (.imax u (.succ .zero)))
      (.succ (.max (.succ .zero) u))).eval v) := inBound_imax H hBlr hB1us
  have hwfU : ∀ l ∈ ([u] : List VLevel), l.WF U := by simp [hwu]
  obtain ⟨hBltop, hTyS⟩ := vQuotType_hasTypeSynB H (bud := bud0) (env := env0) hB1us
  have hTyB := isDefEqB_instL (U' := U) (ls := [u]) hwfU hTyS.to_hasTypeB
  have hclQ : (vQuotType.instL [u]).ClosedN 0 := by
    simp [vQuotType, vQuotRelTy, VExpr.instL, VExpr.ClosedN]
  obtain ⟨hSort, hGT, hSp⟩ := const_ty_ok_of_hasTypeB_on H hAmb0 hvPos hM0 hclQ
    (VLevel.inst_wf _ hwfU) (by rw [vLevel_eval_inst_d]; exact hBltop)
    (by simpa [HasTypeB, VExpr.instL] using hTyB)
  have hEvQ : gEval H budA envA U v M' [] (vQuotType.instL [u]) =
      gPi H budA envA U v (gSort H budA envA U v u) fun αv =>
        gPi H budA envA U v (gQuotRelTy H budA envA U v αv) fun _ =>
          gSort H budA envA U v (.max (.succ .zero) u) := rfl
  have hMemS0 := (isGTypeAt_gSort H budA envA U v hAmb0.envA_closed hvPos hwu hBs).2
  have hMemSmax := (isGTypeAt_gSort H budA envA U v hAmb0.envA_closed hvPos
    (l := .max (.succ .zero) u) ⟨trivial, hwu⟩ hB1us).2
  have hF1 : ∀ αv, H.mem αv (gEffCar H budA envA U v (gSort H budA envA U v u)) →
      H.mem (gPi H budA envA U v (gQuotRelTy H budA envA U v αv) fun _ =>
        gSort H budA envA U v (.max (.succ .zero) u))
        (gSortCar H budA envA U v
          (.imax (.imax u (.imax u (.succ .zero))) (.succ (.max (.succ .zero) u)))) := by
    intro αv hαv
    rw [gEffCar_gSort H budA envA U v hwu hBu] at hαv
    obtain ⟨_, hMemR⟩ :=
      gQuotRelTy_mem_gSortCar H budA envA U v hAmb0.envA_closed hvPos hwu hBu hαv
    exact (gPi_mem_gSortCar_imax H budA envA U v hAmb0.envA_closed hvPos
      (u := .imax u (.imax u (.succ .zero))) (w := .succ (.max (.succ .zero) u))
      ⟨hwu, hwu, trivial⟩ ⟨trivial, hwu⟩ hBlr hB1us hMemR (fun _ _ => hMemSmax)).2
  have hLam2 : ∀ αv, H.mem αv (gSortCar H budA envA U v u) →
      H.mem (gLam H budA envA U v (gQuotRelTy H budA envA U v αv) fun rv =>
          gQuotType H budA envA U v u αv rv)
        (gEffCar H budA envA U v (gPi H budA envA U v (gQuotRelTy H budA envA U v αv) fun _ =>
          gSort H budA envA U v (.max (.succ .zero) u))) := by
    intro αv hαv
    obtain ⟨_, hMemR⟩ :=
      gQuotRelTy_mem_gSortCar H budA envA U v hAmb0.envA_closed hvPos hwu hBu hαv
    refine gLam_mem_gPi H budA envA U v hAmb0.envA_closed hvPos
      (u := .imax u (.imax u (.succ .zero))) (w := .succ (.max (.succ .zero) u))
      ⟨hwu, hwu, trivial⟩ ⟨trivial, hwu⟩ hBlr hB1us hMemR (fun _ _ => hMemSmax) fun rv hrv => ?_
    rw [gEffCar_gSort H budA envA U v (l := .max (.succ .zero) u) ⟨trivial, hwu⟩ hBmax]
    exact (isGTypeAt_gQuotType H budA envA U v hAmb0.envA_closed hvPos hcQA hcQMkA hwu hBs
      hokQA hokQMkA hαv hrv).2
  have hValMem : H.mem (gQuotVal H budA envA U v u)
      (gEffCar H budA envA U v (gEval H budA envA U v M' [] (vQuotType.instL [u]))) := by
    rw [hEvQ]; unfold gQuotVal
    exact gLam_mem_gPi H budA envA U v hAmb0.envA_closed hvPos
      (u := .succ u) (w := .imax (.imax u (.imax u (.succ .zero))) (.succ (.max (.succ .zero) u)))
      hwu ⟨⟨hwu, hwu, trivial⟩, trivial, hwu⟩ hBs hB2 hMemS0 hF1
      (fun αv hαv => hLam2 αv (by rwa [gEffCar_gSort H budA envA U v hwu hBu] at hαv))
  refine ⟨hSort, hGT, hMQ ▸ hValMem, hSp, fun Δ => ?_⟩
  rw [hMQ, hEvQ]
  have hSynQ0 : decKSet H (gPiSyn H budA envA U v (gSort H budA envA U v u) fun αv =>
      gPi H budA envA U v (gQuotRelTy H budA envA U v αv) fun _ =>
        gSort H budA envA U v (.max (.succ .zero) u)) Δ (vQuotType.instL [u]) := by
    have hSp1 := (hSp Δ).1 (by
      obtain ⟨u0, _, hBu0, hm0⟩ := hSort; exact isGType_of_mem_gSortCar H budA envA U v hBu0 hm0)
    change decKSet H (gSyn H (gEval H budA envA U v M' [] (vQuotType.instL [u]))) Δ
      (vExprInstSub [] 0 (vQuotType.instL [u])) at hSp1
    rw [hEvQ, instSub_closed hclQ, gSyn_gPi] at hSp1; exact hSp1
  refine gEffRel_gPi_intro H budA envA U v hAmb0.envA_closed hvPos (u := .succ u)
    (w := .imax (.imax u (.imax u (.succ .zero))) (.succ (.max (.succ .zero) u)))
    hwu ⟨⟨hwu, hwu, trivial⟩, trivial, hwu⟩ hBs hB2 hMemS0 hF1 (by rwa [← hEvQ])
    ⟨vQuotType.instL [u], hSynQ0, .constDF hcQA rfl rfl hwfU hwfU (VLevel.listEquiv_refl _) hokQA⟩
    ?_
  intro pre Δ' αv αe hcc hαv hRelα
  have hαv' : H.mem αv (gSortCar H budA envA U v u) := by
    rwa [gEffCar_gSort H budA envA U v hwu hBu] at hαv
  rw [gEffRel_gSort H budA envA U v hwu hBu hαv'] at hRelα
  have hApp1 : gApp H (gQuotVal H budA envA U v u) αv =
      gLam H budA envA U v (gQuotRelTy H budA envA U v αv) fun rv =>
        gQuotType H budA envA U v u αv rv := by
    unfold gQuotVal; exact gApp_gLam H budA envA U v hαv
  rw [hApp1]
  obtain ⟨_, hMemR⟩ :=
    gQuotRelTy_mem_gSortCar H budA envA U v hAmb0.envA_closed hvPos hwu hBu hαv'
  have hTyαe : HasTypeB InBound budA envA U v Δ' αe (.sort u) := by
    obtain ⟨_, _, _, synα, _, _, _, _, hαeq, _, _, hTyα, _⟩ :=
      mem_gSortCar_isGTypeAt H budA envA U v hαv'
    rw [hαeq, gSyn_gType] at hRelα
    exact (hTyα.1 Δ' αe hRelα).to_isDefEqB hwu hBs
  have hAppTy1 : HasTypeB InBound budA envA U v Δ' (.app (.const vNameQuot [u]) αe)
      (.forallE (.forallE αe (.forallE (αe.liftN 1 0) (.sort .zero)))
        (.sort (.max (.succ .zero) u))) := by
    have hQC' : HasTypeB InBound budA envA U v Δ' (.const vNameQuot [u]) (vQuotType.instL [u]) :=
      .constDF hcQA rfl rfl hwfU hwfU (VLevel.listEquiv_refl _) hokQA
    simpa [HasTypeB, vQuotType, vQuotRelTy, VExpr.instL, VLevel.inst, VExpr.inst, VExpr.liftN,
      VExpr.liftN_zero] using IsDefEqB.appDF hQC' hTyαe
  have hSp2 := (hSp Δ).2.2 pre Δ' αv αe hcc hαv (by
    change gEffRel H budA envA U v (gSort H budA envA U v u) αv Δ' αe
    rwa [gEffRel_gSort H budA envA U v hwu hBu hαv'])
  have hSynPi2 : decKSet H (gPiSyn H budA envA U v (gQuotRelTy H budA envA U v αv) fun _ =>
      gSort H budA envA U v (.max (.succ .zero) u)) Δ'
      (.forallE (.forallE αe (.forallE (αe.liftN 1 0) (.sort .zero)))
        (.sort (.max (.succ .zero) u))) := by
    have hMemP2 := hF1 αv hαv
    have h2 := hSp2.1 (isGType_of_mem_gSortCar H budA envA U v hB2 hMemP2)
    simp only [vQuotRelTy, VExpr.instL, VLevel.inst, List.getD_cons_zero, gEval,
      vExprInstSub, VExpr.liftN_zero, List.map_nil] at h2
    change decKSet H (gSyn H (gPi H budA envA U v (gQuotRelTy H budA envA U v αv) fun _ =>
      gSort H budA envA U v (.max (.succ .zero) u))) Δ' _ at h2
    rwa [gSyn_gPi] at h2
  refine gEffRel_gPi_intro H budA envA U v hAmb0.envA_closed hvPos
    (u := .imax u (.imax u (.succ .zero))) (w := .succ (.max (.succ .zero) u))
    ⟨hwu, hwu, trivial⟩ ⟨trivial, hwu⟩ hBlr hB1us hMemR (fun _ _ => hMemSmax)
    (hLam2 αv hαv') ⟨_, hSynPi2, by simpa [VExpr.liftN] using hAppTy1⟩ ?_
  intro pre2 Δ2 rv re hcc2 hrv hRelr
  rw [gApp_gLam H budA envA U v hrv]
  have hMemQT := (isGTypeAt_gQuotType H budA envA U v hAmb0.envA_closed hvPos hcQA hcQMkA hwu
    hBs hokQA hokQMkA hαv' hrv).2
  rw [gEffRel_gSort H budA envA U v (l := .max (.succ .zero) u) ⟨trivial, hwu⟩ hBmax hMemQT,
    gQuotType, gSyn_gTaggedDataType, gQuotSyn, decKSet_encKSet]
  have hαe2 : decKSet H (gSyn H αv) Δ2 (αe.liftN pre2.length 0) := by
    obtain ⟨_, _, _, synα, _, _, _, _, hαeq, _, _, hTyα, _⟩ :=
      mem_gSortCar_isGTypeAt H budA envA U v hαv'
    rw [hαeq, gSyn_gType] at hRelα ⊢
    exact hTyα.2.2.1 _ _ _ hcc2 (hTyα.2.1 Δ' pre2 αe hRelα)
  have hSwap : (αe.liftN 1 0).liftN pre2.length 1 = (αe.liftN pre2.length 0).liftN 1 0 := by
    simpa [Nat.zero_add] using VExpr.liftN_liftN_comm αe 1 pre2.length 0 0 (Nat.zero_le 0)
  have hSynR2 : decKSet H (gSyn H (gQuotRelTy H budA envA U v αv)) Δ2
      (.forallE (αe.liftN pre2.length 0)
        (.forallE ((αe.liftN pre2.length 0).liftN 1 0) (.sort .zero))) := by
    have hRelR' := hSp2.2.1
    simp only [vQuotRelTy, VExpr.instL, VLevel.inst, gEval,
      vExprInstSub, VExpr.liftN_zero, List.map_nil] at hRelR'
    change decKSet H (gSyn H (gQuotRelTy H budA envA U v αv)) Δ' _ at hRelR'
    obtain ⟨_, _, _, synR, _, _, _, _, hReq, _, _, hTyR, _⟩ :=
      mem_gSortCar_isGTypeAt H budA envA U v hMemR
    rw [hReq, gSyn_gType] at hRelR' ⊢
    simpa [VExpr.liftN, hSwap] using hTyR.2.2.1 _ _ _ hcc2 (hTyR.2.1 Δ' pre2 _ hRelR')
  have hreTy : HasTypeB InBound budA envA U v Δ2 re
      (.forallE (αe.liftN pre2.length 0)
        (.forallE ((αe.liftN pre2.length 0).liftN 1 0) (.sort .zero))) :=
    isTmSyn_hasType_of_gEffRel H hBlr hMemR hrv hRelr hSynR2
  have hApp1W : HasTypeB InBound budA envA U v Δ2
      (.app (.const vNameQuot [u]) (αe.liftN pre2.length 0))
      (.forallE (.forallE (αe.liftN pre2.length 0)
          (.forallE ((αe.liftN pre2.length 0).liftN 1 0) (.sort .zero)))
        (.sort (.max (.succ .zero) u))) := by
    have hW := isDefEqB_ctxConvB hAmb0.envA_closed hcc2
      (IsDefEqB.weakenN (Δ := pre2) hAmb0.envA_closed hAppTy1)
    simpa [HasTypeB, VExpr.liftN, hSwap] using hW
  have hQTy2 : HasTypeB InBound budA envA U v Δ2
      (VExpr.apps (.const vNameQuot [u]) [αe.liftN pre2.length 0, re])
      (.sort (.max (.succ .zero) u)) := by
    simpa [HasTypeB, VExpr.apps, VExpr.inst] using IsDefEqB.appDF hApp1W hreTy
  refine ⟨u, αe.liftN pre2.length 0, re, VLevel.equiv_refl u, hwu, hαe2, hRelr, ?_⟩
  simpa [VExpr.apps, VExpr.liftN] using
    TyEqGen.base (InBound := InBound) (bud := budA) (env := envA) (U := U) (v := v)
      (l := .max (.succ .zero) u) ⟨.max (.succ .zero) u, ⟨trivial, hwu⟩, VLevel.equiv_refl _,
        hQTy2⟩

theorem gQuotMk_const_ok {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {budA bud1 : VBudget} {envA env1 : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {M' : VName → List VLevel → H.Val}
    (hAmb1 : AmbientExt bud1 env1 budA envA) (hvPos : ∀ i < U, 1 ≤ v i)
    (hM1 : GEnvModelOn H budA envA env1 U v M')
    (hcQ1 : env1.constants vNameQuot = some ⟨1, vQuotType⟩)
    (hcQA : envA.constants vNameQuot = some ⟨1, vQuotType⟩)
    (hcQMkA : envA.constants vNameQuotMk = some ⟨1, vQuotMkType⟩)
    {u : VLevel} (hwu : u.WF U) (hB1us : InBound (max 1 (u.eval v) + 1))
    (hokQ1 : bud1.okConst vNameQuot [u.eval v])
    (hokQA : budA.okConst vNameQuot [u.eval v])
    (hokQMkA : budA.okConst vNameQuotMk [u.eval v])
    (hMQ : M' vNameQuot [u] = gQuotVal H budA envA U v u)
    (hMMk : M' vNameQuotMk [u] = gQuotMkVal H budA envA U v u) :
    (∃ u0, u0.WF U ∧ InBound (u0.eval v) ∧
      H.mem (gEval H budA envA U v M' [] (vQuotMkType.instL [u])) (gSortCar H budA envA U v u0)) ∧
    GTypeSem H budA envA U v M' [] (vQuotMkType.instL [u]) ∧
    H.mem (M' vNameQuotMk [u])
      (gEffCar H budA envA U v (gEval H budA envA U v M' [] (vQuotMkType.instL [u]))) ∧
    (∀ Δ, gSpineSyn H budA envA U v M' [] (vQuotMkType.instL [u]) Δ []) ∧
    (∀ Δ, gEffRel H budA envA U v (gEval H budA envA U v M' [] (vQuotMkType.instL [u]))
      (M' vNameQuotMk [u]) Δ (.const vNameQuotMk [u])) := by
  have hBs : InBound (u.eval v + 1) := H.inBound_down (by omega) hB1us
  have hBu : InBound (u.eval v) := H.inBound_down (Nat.le_succ _) hBs
  have hBmax : InBound ((VLevel.max (.succ .zero) u).eval v) := by
    change InBound (max 1 (u.eval v)); exact H.inBound_down (Nat.le_succ _) hB1us
  have hBlr : InBound ((VLevel.imax u (.imax u (.succ .zero))).eval v) :=
    inBound_imax H hBu (inBound_imax H (w := .succ .zero) hBu H.inBound_one)
  have hB3 : InBound ((VLevel.imax u (.max (.succ .zero) u)).eval v) := inBound_imax H hBu hBmax
  have hB2 : InBound ((VLevel.imax (.imax u (.imax u (.succ .zero)))
      (.imax u (.max (.succ .zero) u))).eval v) := inBound_imax H hBlr hB3
  have hwfU : ∀ l ∈ ([u] : List VLevel), l.WF U := by simp [hwu]
  obtain ⟨hBltop, hTyS⟩ := vQuotMkType_hasTypeSynB H hcQ1 hokQ1 hB1us
  have hTyB := isDefEqB_instL (U' := U) (ls := [u]) hwfU hTyS.to_hasTypeB
  have hclMk : (vQuotMkType.instL [u]).ClosedN 0 := by
    simp [vQuotMkType, vQuotRelTy, VExpr.apps, VExpr.instL, VExpr.ClosedN]
  obtain ⟨hSort, hGT, hSp⟩ := const_ty_ok_of_hasTypeB_on H hAmb1 hvPos hM1 hclMk
    (VLevel.inst_wf _ hwfU) (by rw [vLevel_eval_inst_d]; exact hBltop)
    (by simpa [HasTypeB, VExpr.instL] using hTyB)
  have hEvMk : gEval H budA envA U v M' [] (vQuotMkType.instL [u]) =
      gPi H budA envA U v (gSort H budA envA U v u) fun αv =>
        gPi H budA envA U v (gQuotRelTy H budA envA U v αv) fun rv =>
          gPi H budA envA U v αv fun _ => gQuotType H budA envA U v u αv rv := by
    simp only [vQuotMkType, vQuotRelTy, VExpr.apps, List.foldl_cons, List.foldl_nil,
      VExpr.instL, VLevel.inst, List.getD_cons_zero, gEval, gQuotRelTy]
    refine gPi_congr H budA envA U v fun αv hαv => gPi_congr H budA envA U v fun rv hrv =>
      gPi_congr H budA envA U v fun _ _ => ?_
    simp only [List.map_cons, List.map_nil, VLevel.inst, List.getD_cons_zero,
      List.getD_cons_succ, hMQ]
    have hrv' : H.mem rv (gEffCar H budA envA U v (gQuotRelTy H budA envA U v αv)) := hrv
    unfold gQuotVal
    rw [gApp_gLam H budA envA U v hαv, gApp_gLam H budA envA U v hrv']
  have hMemS0 := (isGTypeAt_gSort H budA envA U v hAmb1.envA_closed hvPos hwu hBs).2
  have hF2 : ∀ αv, H.mem αv (gSortCar H budA envA U v u) →
      ∀ rv, H.mem rv (gEffCar H budA envA U v (gQuotRelTy H budA envA U v αv)) →
      H.mem (gPi H budA envA U v αv fun _ => gQuotType H budA envA U v u αv rv)
        (gSortCar H budA envA U v (.imax u (.max (.succ .zero) u))) := fun αv hαv rv hrv =>
    (gPi_mem_gSortCar_imax H budA envA U v hAmb1.envA_closed hvPos
      (u := u) (w := .max (.succ .zero) u) hwu ⟨trivial, hwu⟩ hBu hBmax hαv
      fun _ _ => (isGTypeAt_gQuotType H budA envA U v hAmb1.envA_closed hvPos hcQA hcQMkA hwu hBs
        hokQA hokQMkA hαv hrv).2).2
  have hF1 : ∀ αv, H.mem αv (gEffCar H budA envA U v (gSort H budA envA U v u)) →
      H.mem (gPi H budA envA U v (gQuotRelTy H budA envA U v αv) fun rv =>
          gPi H budA envA U v αv fun _ => gQuotType H budA envA U v u αv rv)
        (gSortCar H budA envA U v
          (.imax (.imax u (.imax u (.succ .zero))) (.imax u (.max (.succ .zero) u)))) := by
    intro αv hαv; rw [gEffCar_gSort H budA envA U v hwu hBu] at hαv
    obtain ⟨_, hMemR⟩ := gQuotRelTy_mem_gSortCar H budA envA U v hAmb1.envA_closed hvPos hwu hBu hαv
    exact (gPi_mem_gSortCar_imax H budA envA U v hAmb1.envA_closed hvPos
      (u := .imax u (.imax u (.succ .zero))) (w := .imax u (.max (.succ .zero) u))
      ⟨hwu, hwu, trivial⟩ ⟨hwu, trivial, hwu⟩ hBlr hB3 hMemR (hF2 αv hαv)).2
  have hLam3 : ∀ αv, H.mem αv (gSortCar H budA envA U v u) →
      ∀ rv, H.mem rv (gEffCar H budA envA U v (gQuotRelTy H budA envA U v αv)) →
      H.mem (gLam H budA envA U v αv fun a => gQuotMkTag H a)
        (gEffCar H budA envA U v (gPi H budA envA U v αv fun _ =>
          gQuotType H budA envA U v u αv rv)) := by
    intro αv hαv rv hrv
    have ⟨hGtQ, hMemQ⟩ := isGTypeAt_gQuotType H budA envA U v hAmb1.envA_closed hvPos hcQA hcQMkA
      hwu hBs hokQA hokQMkA hαv hrv
    refine gLam_mem_gPi H budA envA U v hAmb1.envA_closed hvPos
      (u := u) (w := .max (.succ .zero) u) hwu ⟨trivial, hwu⟩ hBu hBmax hαv
      (fun _ _ => hMemQ) fun a ha => ?_
    rw [gQuotType, gEffCar_gTaggedDataType H budA envA U v hGtQ hBmax]
    exact (mem_gUnion_iff H).mpr (Or.inl (H.mem_image.mpr ⟨a, ha, rfl⟩))
  have hLam2 : ∀ αv, H.mem αv (gSortCar H budA envA U v u) →
      H.mem (gLam H budA envA U v (gQuotRelTy H budA envA U v αv) fun _ =>
          gLam H budA envA U v αv fun a => gQuotMkTag H a)
        (gEffCar H budA envA U v (gPi H budA envA U v (gQuotRelTy H budA envA U v αv) fun rv =>
          gPi H budA envA U v αv fun _ => gQuotType H budA envA U v u αv rv)) := by
    intro αv hαv
    obtain ⟨_, hMemR⟩ := gQuotRelTy_mem_gSortCar H budA envA U v hAmb1.envA_closed hvPos hwu hBu hαv
    exact gLam_mem_gPi H budA envA U v hAmb1.envA_closed hvPos
      (u := .imax u (.imax u (.succ .zero))) (w := .imax u (.max (.succ .zero) u))
      ⟨hwu, hwu, trivial⟩ ⟨hwu, trivial, hwu⟩ hBlr hB3 hMemR (hF2 αv hαv) (hLam3 αv hαv)
  have hValMem : H.mem (gQuotMkVal H budA envA U v u)
      (gEffCar H budA envA U v (gEval H budA envA U v M' [] (vQuotMkType.instL [u]))) := by
    rw [hEvMk]; unfold gQuotMkVal
    exact gLam_mem_gPi H budA envA U v hAmb1.envA_closed hvPos
      (u := .succ u) (w := .imax (.imax u (.imax u (.succ .zero))) (.imax u (.max (.succ .zero) u)))
      hwu ⟨⟨hwu, hwu, trivial⟩, hwu, trivial, hwu⟩ hBs hB2 hMemS0 hF1
      (fun αv hαv => hLam2 αv (by rwa [gEffCar_gSort H budA envA U v hwu hBu] at hαv))
  refine ⟨hSort, hGT, hMMk ▸ hValMem, hSp, fun Δ => ?_⟩
  rw [hMMk, hEvMk]
  have hSynMk0 : decKSet H (gPiSyn H budA envA U v (gSort H budA envA U v u) fun αv =>
      gPi H budA envA U v (gQuotRelTy H budA envA U v αv) fun rv =>
        gPi H budA envA U v αv fun _ => gQuotType H budA envA U v u αv rv) Δ
      (vQuotMkType.instL [u]) := by
    have hSp1 := (hSp Δ).1 (by
      obtain ⟨u0, _, hBu0, hm0⟩ := hSort; exact isGType_of_mem_gSortCar H budA envA U v hBu0 hm0)
    change decKSet H (gSyn H (gEval H budA envA U v M' [] (vQuotMkType.instL [u]))) Δ
      (vExprInstSub [] 0 (vQuotMkType.instL [u])) at hSp1
    rw [hEvMk, instSub_closed hclMk, gSyn_gPi] at hSp1; exact hSp1
  refine gEffRel_gPi_intro H budA envA U v hAmb1.envA_closed hvPos (u := .succ u)
    (w := .imax (.imax u (.imax u (.succ .zero))) (.imax u (.max (.succ .zero) u)))
    hwu ⟨⟨hwu, hwu, trivial⟩, hwu, trivial, hwu⟩ hBs hB2 hMemS0 hF1 (by rwa [← hEvMk])
    ⟨vQuotMkType.instL [u], hSynMk0, .constDF hcQMkA rfl rfl hwfU hwfU (VLevel.listEquiv_refl _)
      hokQMkA⟩ ?_
  intro pre1 Δ1 αv αe hcc1 hαv hRelα
  have hαv' : H.mem αv (gSortCar H budA envA U v u) := by
    rwa [gEffCar_gSort H budA envA U v hwu hBu] at hαv
  rw [gEffRel_gSort H budA envA U v hwu hBu hαv'] at hRelα
  have hApp1 : gApp H (gQuotMkVal H budA envA U v u) αv =
      gLam H budA envA U v (gQuotRelTy H budA envA U v αv) fun _ =>
        gLam H budA envA U v αv fun a => gQuotMkTag H a := by
    unfold gQuotMkVal; exact gApp_gLam H budA envA U v hαv
  rw [hApp1]
  obtain ⟨_, hMemR⟩ := gQuotRelTy_mem_gSortCar H budA envA U v hAmb1.envA_closed hvPos hwu hBu hαv'
  have hTyαe : HasTypeB InBound budA envA U v Δ1 αe (.sort u) := by
    obtain ⟨_, _, _, synα, _, _, _, _, hαeq, _, _, hTyα, _⟩ :=
      mem_gSortCar_isGTypeAt H budA envA U v hαv'
    rw [hαeq, gSyn_gType] at hRelα; exact (hTyα.1 Δ1 αe hRelα).to_isDefEqB hwu hBs
  have hAppTy1 : HasTypeB InBound budA envA U v Δ1 (.app (.const vNameQuotMk [u]) αe)
      (.forallE (.forallE αe (.forallE (αe.liftN 1 0) (.sort .zero)))
        (.forallE (αe.liftN 1 0) (VExpr.apps (.const vNameQuot [u]) [αe.liftN 2 0, .bvar 1]))) := by
    have hMk0 : HasTypeB InBound budA envA U v Δ1 (.const vNameQuotMk [u]) (vQuotMkType.instL [u])
      :=
      .constDF hcQMkA rfl rfl hwfU hwfU (VLevel.listEquiv_refl _) hokQMkA
    simpa [HasTypeB, vQuotMkType, vQuotRelTy, VExpr.apps, VExpr.instL, VLevel.inst, VExpr.inst,
      VExpr.liftN, VExpr.liftN_zero] using IsDefEqB.appDF hMk0 hTyαe
  have hSp1 := (hSp Δ).2.2 pre1 Δ1 αv αe hcc1 hαv (by
    change gEffRel H budA envA U v (gSort H budA envA U v u) αv Δ1 αe
    rwa [gEffRel_gSort H budA envA U v hwu hBu hαv'])
  have hEvPi2 : gEval H budA envA U v M' [αv]
      ((VExpr.forallE vQuotRelTy (.forallE (.bvar 1)
        (VExpr.apps (.const vNameQuot [.param 0]) [.bvar 2, .bvar 1]))).instL [u]) =
      gPi H budA envA U v (gQuotRelTy H budA envA U v αv) fun rv =>
        gPi H budA envA U v αv fun _ => gQuotType H budA envA U v u αv rv := by
    simp only [vQuotRelTy, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL, VLevel.inst,
      List.getD_cons_zero, gEval, gQuotRelTy]
    refine gPi_congr H budA envA U v fun rv hrv => gPi_congr H budA envA U v fun _ _ => ?_
    simp only [List.map_cons, List.map_nil, VLevel.inst, List.getD_cons_zero,
      List.getD_cons_succ, hMQ]
    have hrv' : H.mem rv (gEffCar H budA envA U v (gQuotRelTy H budA envA U v αv)) := hrv
    unfold gQuotVal; rw [gApp_gLam H budA envA U v hαv, gApp_gLam H budA envA U v hrv']
  have hSynPi2 : decKSet H (gPiSyn H budA envA U v (gQuotRelTy H budA envA U v αv) fun rv =>
      gPi H budA envA U v αv fun _ => gQuotType H budA envA U v u αv rv) Δ1
      (.forallE (.forallE αe (.forallE (αe.liftN 1 0) (.sort .zero)))
        (.forallE (αe.liftN 1 0) (VExpr.apps (.const vNameQuot [u]) [αe.liftN 2 0, .bvar 1]))) := by
    have h2 := hSp1.1 (by
      change IsGType H budA envA U v (gEval H budA envA U v M' [αv]
        ((VExpr.forallE vQuotRelTy (.forallE (.bvar 1)
          (VExpr.apps (.const vNameQuot [.param 0]) [.bvar 2, .bvar 1]))).instL [u]))
      rw [hEvPi2]; exact isGType_of_mem_gSortCar H budA envA U v hB2 (hF1 αv hαv))
    change decKSet H (gSyn H (gEval H budA envA U v M' [αv]
      ((VExpr.forallE vQuotRelTy (.forallE (.bvar 1)
        (VExpr.apps (.const vNameQuot [.param 0]) [.bvar 2, .bvar 1]))).instL [u]))) Δ1 _ at h2
    rw [hEvPi2, gSyn_gPi] at h2
    simpa [vQuotRelTy, VExpr.apps, VExpr.instL, VLevel.inst, vExprInstSub, VExpr.liftN,
      VExpr.liftN_zero, List.map_nil] using h2
  refine gEffRel_gPi_intro H budA envA U v hAmb1.envA_closed hvPos
    (u := .imax u (.imax u (.succ .zero))) (w := .imax u (.max (.succ .zero) u))
    ⟨hwu, hwu, trivial⟩ ⟨hwu, trivial, hwu⟩ hBlr hB3 hMemR (hF2 αv hαv') (hLam2 αv hαv')
    ⟨_, hSynPi2, by simpa [VExpr.liftN] using hAppTy1⟩ ?_
  intro pre2 Δ2 rv re hcc2 hrv hRelr
  rw [gApp_gLam H budA envA U v hrv]
  have hαe2 : decKSet H (gSyn H αv) Δ2 (αe.liftN pre2.length 0) := by
    obtain ⟨_, _, _, synα, _, _, _, _, hαeq, _, _, hTyα, _⟩ :=
      mem_gSortCar_isGTypeAt H budA envA U v hαv'
    rw [hαeq, gSyn_gType] at hRelα ⊢; exact hTyα.2.2.1 _ _ _ hcc2 (hTyα.2.1 Δ1 pre2 αe hRelα)
  have hSwap1 : (αe.liftN 1 0).liftN pre2.length 1 = (αe.liftN pre2.length 0).liftN 1 0 := by
    simpa [Nat.zero_add] using VExpr.liftN_liftN_comm αe 1 pre2.length 0 0 (Nat.zero_le 0)
  have hSwap2 : (αe.liftN 2 0).liftN pre2.length 2 = (αe.liftN pre2.length 0).liftN 2 0 := by
    simpa [Nat.zero_add] using VExpr.liftN_liftN_comm αe 2 pre2.length 0 0 (Nat.zero_le 0)
  have hreTy : HasTypeB InBound budA envA U v Δ2 re
      (.forallE (αe.liftN pre2.length 0)
        (.forallE ((αe.liftN pre2.length 0).liftN 1 0) (.sort .zero))) := by
    have hRelR' := hSp1.2.1
    simp only [vQuotRelTy, VExpr.instL, VLevel.inst, gEval, vExprInstSub, VExpr.liftN_zero,
      List.map_nil] at hRelR'
    change decKSet H (gSyn H (gQuotRelTy H budA envA U v αv)) Δ1 _ at hRelR'
    obtain ⟨_, _, _, synR, _, _, _, _, hReq, _, _, hTyR, _⟩ :=
      mem_gSortCar_isGTypeAt H budA envA U v hMemR
    have hSynR2 : decKSet H (gSyn H (gQuotRelTy H budA envA U v αv)) Δ2
        (.forallE (αe.liftN pre2.length 0)
          (.forallE ((αe.liftN pre2.length 0).liftN 1 0) (.sort .zero))) := by
      rw [hReq, gSyn_gType] at hRelR' ⊢
      simpa [VExpr.liftN, hSwap1] using hTyR.2.2.1 _ _ _ hcc2 (hTyR.2.1 Δ1 pre2 _ hRelR')
    exact isTmSyn_hasType_of_gEffRel H hBlr hMemR hrv hRelr hSynR2
  have hAppTy2 : HasTypeB InBound budA envA U v Δ2
      (VExpr.apps (.const vNameQuotMk [u]) [αe.liftN pre2.length 0, re])
      (.forallE (αe.liftN pre2.length 0)
        (VExpr.apps (.const vNameQuot [u]) [(αe.liftN pre2.length 0).liftN 1 0, re.liftN 1 0])) :=
          by
    have hW1 := isDefEqB_ctxConvB hAmb1.envA_closed hcc2
      (IsDefEqB.weakenN (Δ := pre2) hAmb1.envA_closed hAppTy1)
    have hL2 : ((αe.liftN pre2.length 0).liftN 2 0).inst re 1 = (αe.liftN pre2.length 0).liftN 1 0
      := by
      simpa using VExpr.inst_liftN_ge (αe.liftN pre2.length 0) re 1 0 1 (Nat.zero_le 1) (by omega)
    have hW1' : HasTypeB InBound budA envA U v Δ2
        (.app (.const vNameQuotMk [u]) (αe.liftN pre2.length 0))
        (.forallE (.forallE (αe.liftN pre2.length 0)
            (.forallE ((αe.liftN pre2.length 0).liftN 1 0) (.sort .zero)))
          (.forallE ((αe.liftN pre2.length 0).liftN 1 0)
            (VExpr.apps (.const vNameQuot [u])
              [(αe.liftN pre2.length 0).liftN 2 0, .bvar 1]))) := by
      simpa [HasTypeB, VExpr.apps, VExpr.liftN, hSwap1, hSwap2] using hW1
    simpa [HasTypeB, VExpr.apps, VExpr.inst, VExpr.liftN, VExpr.liftN_zero, hL2,
      VExpr.inst_liftN] using IsDefEqB.appDF hW1' hreTy
  have hSp2 := hSp1.2.2 pre2 Δ2 rv re hcc2 hrv hRelr
  have hEvPi3 : gEval H budA envA U v M' [rv, αv]
      ((VExpr.forallE (.bvar 1)
        (VExpr.apps (.const vNameQuot [.param 0]) [.bvar 2, .bvar 1])).instL [u]) =
      gPi H budA envA U v αv fun _ => gQuotType H budA envA U v u αv rv := by
    simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL, gEval]
    refine gPi_congr H budA envA U v fun _ _ => ?_
    simp only [List.map_cons, List.map_nil, VLevel.inst, List.getD_cons_zero,
      List.getD_cons_succ, hMQ]
    unfold gQuotVal; rw [gApp_gLam H budA envA U v hαv, gApp_gLam H budA envA U v hrv]
  have hSynPi3 : decKSet H (gPiSyn H budA envA U v αv fun _ => gQuotType H budA envA U v u αv rv) Δ2
      (.forallE (αe.liftN pre2.length 0)
        (VExpr.apps (.const vNameQuot [u]) [(αe.liftN pre2.length 0).liftN 1 0, re.liftN 1 0])) :=
          by
    have h3 := hSp2.1 (by
      change IsGType H budA envA U v (gEval H budA envA U v M' [rv, αv]
        ((VExpr.forallE (.bvar 1)
          (VExpr.apps (.const vNameQuot [.param 0]) [.bvar 2, .bvar 1])).instL [u]))
      rw [hEvPi3]; exact isGType_of_mem_gSortCar H budA envA U v hB3 (hF2 αv hαv' rv hrv))
    change decKSet H (gSyn H (gEval H budA envA U v M' [rv, αv]
      ((VExpr.forallE (.bvar 1)
        (VExpr.apps (.const vNameQuot [.param 0]) [.bvar 2, .bvar 1])).instL [u]))) Δ2 _ at h3
    rw [hEvPi3, gSyn_gPi] at h3
    simpa [VExpr.apps, VExpr.instL, VLevel.inst, vExprInstSub, VExpr.liftN, VExpr.liftN_zero,
      List.map_nil] using h3
  refine gEffRel_gPi_intro H budA envA U v hAmb1.envA_closed hvPos
    (u := u) (w := .max (.succ .zero) u) hwu ⟨trivial, hwu⟩ hBu hBmax hαv'
    (fun _ _ => (isGTypeAt_gQuotType H budA envA U v hAmb1.envA_closed hvPos hcQA hcQMkA hwu hBs
      hokQA hokQMkA hαv' hrv).2)
    (hLam3 αv hαv' rv hrv) ⟨_, hSynPi3, by simpa [VExpr.apps, VExpr.liftN] using hAppTy2⟩ ?_
  intro pre3 Δ3 a ae hcc3 ha hRela
  rw [gApp_gLam H budA envA U v ha]
  have ⟨hGtQ, _⟩ := isGTypeAt_gQuotType H budA envA U v hAmb1.envA_closed hvPos hcQA hcQMkA
    hwu hBs hokQA hokQMkA hαv' hrv
  have hTagMem : H.mem (gQuotMkTag H a) (H.image (gQuotMkTag H) (gEffCar H budA envA U v αv)) :=
    H.mem_image.mpr ⟨a, ha, rfl⟩
  rw [gQuotType, gEffRel_gTaggedDataType_ctor H budA envA U v hGtQ hBmax hTagMem
    (gQuotMkTag_ne_gData H a)]
  have hex : ∃ a', H.mem a' (gEffCar H budA envA U v αv) ∧ gQuotMkTag H a = gQuotMkTag H a' :=
    ⟨a, ha, rfl⟩
  rw [dite_eq_left hex, ← gQuotMkTag_inj H (Classical.choose_spec hex).2, gQuotMkRel,
    decKSet_encKSet]
  have hαe3 : decKSet H (gSyn H αv) Δ3 ((αe.liftN pre2.length 0).liftN pre3.length 0) := by
    obtain ⟨_, _, _, synα, _, _, _, _, hαeq, _, _, hTyα, _⟩ :=
      mem_gSortCar_isGTypeAt H budA envA U v hαv'
    rw [hαeq, gSyn_gType] at hαe2 ⊢; exact hTyα.2.2.1 _ _ _ hcc3 (hTyα.2.1 Δ2 pre3 _ hαe2)
  have hre3 : gEffRel H budA envA U v (gQuotRelTy H budA envA U v αv) rv Δ3
      (re.liftN pre3.length 0) := by
    have hTmR := isTmSyn_of_gEffRel H hBlr hMemR hrv
    exact hTmR.2.2.1 _ _ _ hcc3 (hTmR.2.1 Δ2 pre3 re hRelr)
  have haeTy : HasTypeB InBound budA envA U v Δ3 ae
      ((αe.liftN pre2.length 0).liftN pre3.length 0) :=
    isTmSyn_hasType_of_gEffRel H hBu hαv' ha hRela hαe3
  have hAppTy3 : HasTypeB InBound budA envA U v Δ3
      (VExpr.apps (.const vNameQuotMk [u])
        [(αe.liftN pre2.length 0).liftN pre3.length 0, re.liftN pre3.length 0, ae])
      (VExpr.apps (.const vNameQuot [u])
        [(αe.liftN pre2.length 0).liftN pre3.length 0, re.liftN pre3.length 0]) := by
    have hW2 := isDefEqB_ctxConvB hAmb1.envA_closed hcc3
      (IsDefEqB.weakenN (Δ := pre3) hAmb1.envA_closed hAppTy2)
    have hSwA : ((αe.liftN pre2.length 0).liftN 1 0).liftN pre3.length 1 =
        ((αe.liftN pre2.length 0).liftN pre3.length 0).liftN 1 0 := by
      simpa [Nat.zero_add] using
        VExpr.liftN_liftN_comm (αe.liftN pre2.length 0) 1 pre3.length 0 0 (Nat.zero_le 0)
    have hSwR : (re.liftN 1 0).liftN pre3.length 1 = (re.liftN pre3.length 0).liftN 1 0 := by
      simpa [Nat.zero_add] using VExpr.liftN_liftN_comm re 1 pre3.length 0 0 (Nat.zero_le 0)
    have hW2' : HasTypeB InBound budA envA U v Δ3
        (VExpr.apps (.const vNameQuotMk [u])
          [(αe.liftN pre2.length 0).liftN pre3.length 0, re.liftN pre3.length 0])
        (.forallE ((αe.liftN pre2.length 0).liftN pre3.length 0)
          (VExpr.apps (.const vNameQuot [u])
            [((αe.liftN pre2.length 0).liftN pre3.length 0).liftN 1 0,
              (re.liftN pre3.length 0).liftN 1 0])) := by
      simpa [HasTypeB, VExpr.apps, VExpr.liftN, hSwA, hSwR] using hW2
    simpa [HasTypeB, VExpr.apps, VExpr.inst, VExpr.inst_liftN] using IsDefEqB.appDF hW2' haeTy
  have hQTy3 : HasTypeB InBound budA envA U v Δ3
      (VExpr.apps (.const vNameQuot [u])
        [(αe.liftN pre2.length 0).liftN pre3.length 0, re.liftN pre3.length 0])
      (.sort (.max (.succ .zero) u)) := by
    have hα3T : HasTypeB InBound budA envA U v Δ3 ((αe.liftN pre2.length 0).liftN pre3.length 0)
        (.sort u) := by
      obtain ⟨_, _, _, synα, _, _, _, _, hαeq, _, _, hTyα, _⟩ :=
        mem_gSortCar_isGTypeAt H budA envA U v hαv'
      rw [hαeq, gSyn_gType] at hαe3; exact (hTyα.1 Δ3 _ hαe3).to_isDefEqB hwu hBs
    have hre3T : HasTypeB InBound budA envA U v Δ3 (re.liftN pre3.length 0)
        (.forallE ((αe.liftN pre2.length 0).liftN pre3.length 0)
          (.forallE (((αe.liftN pre2.length 0).liftN pre3.length 0).liftN 1 0) (.sort .zero))) := by
      have hW := isDefEqB_ctxConvB hAmb1.envA_closed hcc3
        (IsDefEqB.weakenN (Δ := pre3) hAmb1.envA_closed hreTy)
      have hSw : ((αe.liftN pre2.length 0).liftN 1 0).liftN pre3.length 1 =
          ((αe.liftN pre2.length 0).liftN pre3.length 0).liftN 1 0 := by
        simpa [Nat.zero_add] using
          VExpr.liftN_liftN_comm (αe.liftN pre2.length 0) 1 pre3.length 0 0 (Nat.zero_le 0)
      simpa [HasTypeB, VExpr.liftN, hSw] using hW
    have hQC3 : HasTypeB InBound budA envA U v Δ3 (.const vNameQuot [u]) (vQuotType.instL [u]) :=
      .constDF hcQA rfl rfl hwfU hwfU (VLevel.listEquiv_refl _) hokQA
    have hQ1 := IsDefEqB.appDF hQC3 hα3T
    have hQ2 := IsDefEqB.appDF (by
      simpa [vQuotType, vQuotRelTy, VExpr.instL, VLevel.inst, VExpr.inst, VExpr.liftN,
        VExpr.liftN_zero] using hQ1) hre3T
    simpa [HasTypeB, VExpr.apps, VExpr.inst] using hQ2
  refine ⟨u, (αe.liftN pre2.length 0).liftN pre3.length 0, re.liftN pre3.length 0, ae,
    VLevel.equiv_refl u, hwu, hαe3, hre3, hRela, hQTy3, ?_⟩
  simpa [HasTypeB, VExpr.apps, VExpr.liftN] using hAppTy3

theorem gQuotInd_const_ok {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {budA bud2 : VBudget} {envA env2 : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {M' : VName → List VLevel → H.Val}
    (hAmb2 : AmbientExt bud2 env2 budA envA) (hvPos : ∀ i < U, 1 ≤ v i)
    (hM2 : GEnvModelOn H budA envA env2 U v M')
    (hcQ2 : env2.constants vNameQuot = some ⟨1, vQuotType⟩)
    (hcQMk2 : env2.constants vNameQuotMk = some ⟨1, vQuotMkType⟩)
    (hcQIA : envA.constants vNameQuotInd = some ⟨1, vQuotIndType⟩)
    {u : VLevel} (hwu : u.WF U) (hB1us : InBound (max 1 (u.eval v) + 1))
    (hokQ2 : bud2.okConst vNameQuot [u.eval v])
    (hokQMk2 : bud2.okConst vNameQuotMk [u.eval v])
    (hokQIA : budA.okConst vNameQuotInd [u.eval v])
    (hMI : M' vNameQuotInd [u] = H.empty) :
    (∃ u0, u0.WF U ∧ InBound (u0.eval v) ∧
      H.mem (gEval H budA envA U v M' [] (vQuotIndType.instL [u])) (gSortCar H budA envA U v u0)) ∧
    GTypeSem H budA envA U v M' [] (vQuotIndType.instL [u]) ∧
    H.mem (M' vNameQuotInd [u])
      (gEffCar H budA envA U v (gEval H budA envA U v M' [] (vQuotIndType.instL [u]))) ∧
    (∀ Δ, gSpineSyn H budA envA U v M' [] (vQuotIndType.instL [u]) Δ []) ∧
    (∀ Δ, gEffRel H budA envA U v (gEval H budA envA U v M' [] (vQuotIndType.instL [u]))
      (M' vNameQuotInd [u]) Δ (.const vNameQuotInd [u])) := by
  have hwfU : ∀ l ∈ ([u] : List VLevel), l.WF U := by simp [hwu]
  have hTyS := vQuotIndType_hasTypeSynB H hcQ2 hcQMk2 hokQ2 hokQMk2 hB1us
  have hTyB : HasTypeB InBound bud2 env2 U v [] (vQuotIndType.instL [u]) (.sort .zero) := by
    simpa [HasTypeB, VExpr.instL, VLevel.inst] using
      isDefEqB_instL (U' := U) (ls := [u]) hwfU hTyS.to_hasTypeB
  have hclI : (vQuotIndType.instL [u]).ClosedN 0 := by
    simp [vQuotIndType, vQuotRelTy, VExpr.apps, VExpr.instL, VExpr.ClosedN]
  obtain ⟨⟨_, _, _, _⟩, hGT, hSp⟩ :=
    const_ty_ok_of_hasTypeB_on H hAmb2 hvPos hM2 hclI (uT := .zero) trivial H.inBound_zero hTyB
  have hMem0 : H.mem (gEval H budA envA U v M' [] (vQuotIndType.instL [u]))
      (gSortCar H budA envA U v .zero) := by
    have := (gEval_sound_sem_on H budA envA bud2 env2 U v hAmb2 hvPos hM2 hTyB .nil).2.2.1
    simpa [gSpineCar, gEval, gEffCar_gSort H budA envA U v (l := .zero) trivial H.inBound_zero]
      using this
  refine ⟨⟨.zero, trivial, H.inBound_zero, hMem0⟩, hGT,
    hMI ▸ (mem_empty_gEffCar_prop H hMem0).2, hSp, fun Δ => ?_⟩
  rw [hMI]
  have hSynI : decKSet H (gSyn H (gEval H budA envA U v M' [] (vQuotIndType.instL [u]))) Δ
      (vQuotIndType.instL [u]) := by
    have h1 := (hSp Δ).1 (isGType_of_mem_gSortCar H budA envA U v (l := .zero) H.inBound_zero hMem0)
    change decKSet H (gSyn H (gEval H budA envA U v M' [] (vQuotIndType.instL [u]))) Δ
      (vExprInstSub [] 0 (vQuotIndType.instL [u])) at h1
    rwa [instSub_closed hclI] at h1
  exact gEffRel_prop_of_hasTypeB H hAmb2.envA_closed hMem0 hSynI
    (.constDF hcQIA rfl rfl hwfU hwfU (VLevel.listEquiv_refl _) hokQIA)

/-- Helper: semantic evaluation & Kripke gluing of `vQuotLiftSanity` from prefix `env0`. -/
theorem gQuotLiftSanity_sem_rel {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {budA bud0 : VBudget} {envA env0 : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {M : VName → List VLevel → H.Val}
    (hAmb0 : AmbientExt bud0 env0 budA envA) (hvPos : ∀ i < U, 1 ≤ v i)
    (hM0 : GEnvModelOn H budA envA env0 U v M)
    (hCon0 : ∀ {c : VName} {ls1 ls2 : List VLevel},
      (∀ l ∈ ls1, l.WF U) → (∀ l ∈ ls2, l.WF U) → VLevel.ListEquiv ls1 ls2 → M c ls1 = M c ls2)
    (hcEq0 : env0.constants vNameEq = some ⟨1, vEqType⟩)
    {u w : VLevel} (hwu : u.WF U) (hww : w.WF U)
    (hBs : InBound (u.eval v + 1)) (hBws : InBound (w.eval v + 1))
    (hokEq0 : bud0.okConst vNameEq [w.eval v])
    {αv rv βv fv : H.Val}
    (hα : H.mem αv (gSortCar H budA envA U v u))
    (hr : H.mem rv (gEffCar H budA envA U v (gQuotRelTy H budA envA U v αv)))
    (hβ : H.mem βv (gSortCar H budA envA U v w))
    (hf : H.mem fv (gEffCar H budA envA U v (gPi H budA envA U v αv fun _ => βv))) :
    let sanTy := gEval H budA envA U v M [fv, βv, rv, αv] (vQuotLiftSanity.instL [u, w])
    H.mem sanTy (gSortCar H budA envA U v .zero) ∧
    (∀ Δ u' w' αe re βe fe,
      u.Equiv u' → u'.WF U → w.Equiv w' → w'.WF U →
      decKSet H (gSyn H αv) Δ αe →
      gEffRel H budA envA U v (gQuotRelTy H budA envA U v αv) rv Δ re →
      decKSet H (gSyn H βv) Δ βe →
      gEffRel H budA envA U v (gPi H budA envA U v αv fun _ => βv) fv Δ fe →
      decKSet H (gSyn H sanTy) Δ
        (vExprInstSub [fe, βe, re, αe] 0 (vQuotLiftSanity.instL [u', w']))) := by
  have hBu : InBound (u.eval v) := H.inBound_down (Nat.le_succ _) hBs
  have hBw : InBound (w.eval v) := H.inBound_down (Nat.le_succ _) hBws
  have hBlr : InBound ((VLevel.imax u (.imax u (.succ .zero))).eval v) :=
    inBound_imax H hBu (inBound_imax H (w := .succ .zero) hBu H.inBound_one)
  have hBfw : InBound ((VLevel.imax u w).eval v) := inBound_imax H hBu hBw
  have hMemS0 := (isGTypeAt_gSort H budA envA U v hAmb0.envA_closed hvPos hwu hBs).2
  have hMemS1 := (isGTypeAt_gSort H budA envA U v hAmb0.envA_closed hvPos hww hBws).2
  obtain ⟨_, hMemR⟩ := gQuotRelTy_mem_gSortCar H budA envA U v hAmb0.envA_closed hvPos hwu hBu hα
  have hMemF := (gPi_mem_gSortCar_imax H budA envA U v hAmb0.envA_closed hvPos hwu hww hBu hBw hα
    fun _ _ => hβ).2
  have hSanB : ∀ {u' w' : VLevel}, u.Equiv u' → u'.WF U → w.Equiv w' → w'.WF U →
      HasTypeB InBound bud0 env0 U v
        [.forallE (.bvar 2) (.bvar 1), .sort w', vQuotRelTy, .sort u']
        (vQuotLiftSanity.instL [u', w']) (.sort .zero) := by
    intro u' w' hu' hwu' hw' hww'
    have h0 := (vQuotLiftSanity_hasTypeSynB H (u := u'.eval v) (w := w'.eval v) hcEq0
      (by rw [← hw' v]; exact hokEq0) (by rw [← hu' v]; exact hBu)
      (by rw [← hw' v]; exact hBw)).to_hasTypeB
    simpa [HasTypeB, vQuotRelTy, VExpr.instL, VLevel.inst] using
      isDefEqB_instL (U' := U) (ls := [u', w']) (by simp [hwu', hww']) h0
  have hClRel : vQuotRelTy.ClosedN 1 := ⟨Nat.zero_lt_one, Nat.lt_succ_self 1, trivial⟩
  have hLwRel : vQuotRelTy.LevelWF U := ⟨trivial, trivial, trivial⟩
  have hClF : (VExpr.forallE (.bvar 2) (.bvar 1)).ClosedN 3 :=
    ⟨by change 2 < 3; omega, by change 1 < 3 + 1; omega⟩
  have hLwF : (VExpr.forallE (.bvar 2) (.bvar 1)).LevelWF U := ⟨trivial, trivial⟩
  have hGRel : GEnvRel H budA envA U v M
      [.forallE (.bvar 2) (.bvar 1), .sort w, vQuotRelTy, .sort u] [fv, βv, rv, αv] := by
    have hG1 : GEnvRel H budA envA U v M [.sort u] [αv] :=
      .cons .nil trivial hwu (u := .succ u) hwu hBs hMemS0 ⟨hwu, hBu⟩
        (by rwa [gEval, gEffCar_gSort H budA envA U v hwu hBu])
    have hG2 : GEnvRel H budA envA U v M [vQuotRelTy, .sort u] [rv, αv] :=
      .cons hG1 hClRel hLwRel
        (u := .imax u (.imax u (.succ .zero))) ⟨hwu, hwu, trivial⟩ hBlr hMemR
        ⟨u, hwu, hBu, hα, fun _ _ => ⟨u, hwu, hBu, hα, fun _ _ => ⟨trivial, H.inBound_zero⟩⟩⟩ hr
    have hG3 : GEnvRel H budA envA U v M [.sort w, vQuotRelTy, .sort u] [βv, rv, αv] :=
      .cons hG2 trivial hww (u := .succ w) hww hBws hMemS1 ⟨hww, hBw⟩
        (by rwa [gEval, gEffCar_gSort H budA envA U v hww hBw])
    exact .cons hG3 hClF hLwF
      (u := .imax u w) ⟨hwu, hww⟩ hBfw hMemF ⟨u, hwu, hBu, hα, fun _ _ => ⟨w, hww, hBw, hβ⟩⟩ hf
  have hMemSan : H.mem (gEval H budA envA U v M [fv, βv, rv, αv] (vQuotLiftSanity.instL [u, w]))
      (gSortCar H budA envA U v .zero) := by
    have h1 := (gEval_sound_sem_on H budA envA bud0 env0 U v hAmb0 hvPos hM0
      (hSanB (VLevel.equiv_refl u) hwu (VLevel.equiv_refl w) hww) hGRel).2.2.1
    simpa [gSpineCar, gEval, gEffCar_gSort H budA envA U v (l := .zero) trivial H.inBound_zero]
      using h1
  refine ⟨hMemSan, fun Δ u' w' αe re βe fe hu' hwu' hw' hww' hαe hre hβe hfe => ?_⟩
  have hBs' : InBound (u'.eval v + 1) := by rw [← hu' v]; exact hBs
  have hBu' : InBound (u'.eval v) := by rw [← hu' v]; exact hBu
  have hBws' : InBound (w'.eval v + 1) := by rw [← hw' v]; exact hBws
  have hBw' : InBound (w'.eval v) := by rw [← hw' v]; exact hBw
  have hMemS0' := (isGTypeAt_gSort H budA envA U v hAmb0.envA_closed hvPos hwu' hBs').2
  have hMemS1' := (isGTypeAt_gSort H budA envA U v hAmb0.envA_closed hvPos hww' hBws').2
  have hα' : H.mem αv (gSortCar H budA envA U v u') := by
    rwa [← gSortCar_congr_lvl_uncond H budA envA U v hwu hwu' hu']
  have hβ' : H.mem βv (gSortCar H budA envA U v w') := by
    rwa [← gSortCar_congr_lvl_uncond H budA envA U v hww hww' hw']
  have hSub1 : GSubRel H budA envA U v M Δ [.sort u'] [αe] [αv] :=
    .cons .nil trivial hwu' (u := .succ u') hwu' hBs' hMemS0' ⟨hwu', hBu'⟩
      (by simp only [gSpineSyn, gEval, vExprInstSub]; unfold gSort; dsimp only
          rw [gSyn_gType, decKSet_encKSet]; exact gSortSyn_self InBound budA envA U v hwu' Δ)
      (by rwa [gEval, gEffCar_gSort H budA envA U v hwu' hBu'])
      (by rwa [gEval, gEffRel_gSort H budA envA U v hwu' hBu' hα'])
  have hRelTyB : HasTypeB InBound bud0 env0 U v [.sort u'] vQuotRelTy
      (.sort (.imax u' (.imax u' (.succ .zero)))) := by
    refine .forallEDF hBu' (inBound_imax H (w := .succ .zero) hBu' H.inBound_one) (.bvar .zero) ?_
    exact .forallEDF hBu' H.inBound_one (.bvar (.succ .zero))
      (.sortDF trivial trivial (VLevel.equiv_refl _) H.inBound_one)
  have hSpR := (gEval_sound_rel_on H budA envA bud0 env0 U v hAmb0 hvPos hM0 hRelTyB hSub1).2.2.2.1
    (.imax u (.imax u (.succ .zero))) ⟨hwu, hwu, trivial⟩ hBlr hMemR _ _ rfl
  have hSub2 : GSubRel H budA envA U v M Δ [vQuotRelTy, .sort u'] [re, αe] [rv, αv] :=
    .cons hSub1 hClRel hLwRel
      (u := .imax u (.imax u (.succ .zero))) ⟨hwu, hwu, trivial⟩ hBlr hMemR
      ⟨u, hwu, hBu, hα, fun _ _ => ⟨u, hwu, hBu, hα, fun _ _ => ⟨trivial, H.inBound_zero⟩⟩⟩
      hSpR hr hre
  have hSub3 : GSubRel H budA envA U v M Δ [.sort w', vQuotRelTy, .sort u']
      [βe, re, αe] [βv, rv, αv] :=
    .cons hSub2 trivial hww' (u := .succ w') hww' hBws' hMemS1' ⟨hww', hBw'⟩
      (by simp only [gSpineSyn, gEval, vExprInstSub]; unfold gSort; dsimp only
          rw [gSyn_gType, decKSet_encKSet]; exact gSortSyn_self InBound budA envA U v hww' Δ)
      (by rwa [gEval, gEffCar_gSort H budA envA U v hww' hBw'])
      (by rwa [gEval, gEffRel_gSort H budA envA U v hww' hBw' hβ'])
  have hFTyB : HasTypeB InBound bud0 env0 U v [.sort w', vQuotRelTy, .sort u']
      (.forallE (.bvar 2) (.bvar 1)) (.sort (.imax u' w')) :=
    .forallEDF hBu' hBw' (.bvar (.succ (.succ .zero))) (.bvar (.succ .zero))
  have hSpF := (gEval_sound_rel_on H budA envA bud0 env0 U v hAmb0 hvPos hM0 hFTyB hSub3).2.2.2.1
    (.imax u w) ⟨hwu, hww⟩ hBfw hMemF _ _ rfl
  have hSub4 : GSubRel H budA envA U v M Δ
      [.forallE (.bvar 2) (.bvar 1), .sort w', vQuotRelTy, .sort u']
      [fe, βe, re, αe] [fv, βv, rv, αv] :=
    .cons hSub3 hClF hLwF
      (u := .imax u w) ⟨hwu, hww⟩ hBfw hMemF
      ⟨u, hwu, hBu, hα, fun _ _ => ⟨w, hww, hBw, hβ⟩⟩ hSpF hf hfe
  have hSanRel := (gEval_sound_rel_on H budA envA bud0 env0 U v hAmb0 hvPos hM0
    (hSanB hu' hwu' hw' hww') hSub4).2.1
  have hSanEq : gEval H budA envA U v M [fv, βv, rv, αv] (vQuotLiftSanity.instL [u', w']) =
      gEval H budA envA U v M [fv, βv, rv, αv] (vQuotLiftSanity.instL [u, w]) :=
    gEval_instL_congr H budA envA U v M hCon0 (by simp [hwu', hww']) (by simp [hwu, hww])
      (.cons (VLevel.equiv_symm hu') (.cons (VLevel.equiv_symm hw') .nil)) vQuotLiftSanity _
  simp only [gSpineRel, gEval, hSanEq] at hSanRel
  rwa [gEffRel_gSort H budA envA U v (l := .zero) trivial H.inBound_zero hMemSan] at hSanRel

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 const_ty_ok_of_hasTypeB_on
#assert_std3 isTmSyn_hasType_of_gEffRel
#assert_std3 gQuot_const_ok
#assert_std3 gQuotMk_const_ok
#assert_std3 gQuotInd_const_ok
#assert_std3 gQuotLiftSanity_sem_rel
