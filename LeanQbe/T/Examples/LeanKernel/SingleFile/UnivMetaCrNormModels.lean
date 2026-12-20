/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicWitness
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E5 Glued `GEnvModel` & `DefEqsSynInvB` Builders (`VEnv.empty` & `envMyIdOnly`)
(`SingleFile/UnivMetaCrNormModels`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) glued model and syntactic inversion
builders for `VEnv.empty` and universe-polymorphic `envMyIdOnly` (`def myId.{u} (A : Sort u)
(x : A) : A := x`), reusable across ANY `SemHierarchy InBound` (both `boundedHierarchy8` at
`Sort 0..8` and unbounded `SemHierarchy (fun _ => True)`!) and extensible to `envBoolId`:

1. **`VEnv.empty`**: `gEnvModel_empty`, `defEqsSynInvB_empty`, `defEqsLamInvCastB_empty`.
2. **Reusable `myId` Glued Semantics (`gMyIdVal`, `gMyId_spec`)**: works inside ANY `(bud, env)`
   containing `vNameMyId` and `vMyIdDf` (reused directly for BOTH `envMyIdOnly` AND `envBoolId`!).
3. **`envMyIdOnly`**: `gEnvModel_myIdOnly`, `defEqsSynInvB_myIdOnly`, `defEqsLamInvCastB_myIdOnly`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormModels

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormDepth (pair_empty_not_mem_rawPi)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMetaCrNormModels leaked arch imports: {arch.toList}"

public section

/-! ## 1. `VEnv.empty` Glued Model & Syntactic Inversion -/

theorem gEnvModel_empty {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (bud : VBudget) (U : Nat) (v : Nat → Nat) :
    GEnvModel H bud Spec.VEnv.empty U v (fun _ _ => H.empty) where
  const_congr := fun hc => nomatch hc
  const_ok := fun hc => nomatch hc
  defeq_ok := fun hd => nomatch hd

theorem defEqsSynInvB_empty (InBound : Nat → Prop) (bud : VBudget) :
    DefEqsSynInvB InBound bud Spec.VEnv.empty where
  pi_inv := fun _ _ hd => nomatch hd
  no_sort := fun _ hd => nomatch hd
  no_forallE := fun _ hd => nomatch hd
  no_app := fun _ hd => nomatch hd
  const_ty := fun _ _ hd => nomatch hd
  lam_ty := fun _ _ hd => nomatch hd
  const_ty_equiv := by intro _ _ _ _ _ _ hc; cases hc

theorem defEqsLamInvCastB_empty (InBound : Nat → Prop) (bud : VBudget)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) :
    DefEqsLamInvCastB InBound bud Spec.VEnv.empty oc :=
  fun _ _ hd => nomatch hd

/-! ## 2. Reusable Glued Semantics for `myId.{u} : ∀ (A : Sort u), A → A` -/

section MyIdGlueSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound) (bud : VBudget) (env : Spec.VEnv)
variable (U : Nat) (v : Nat → Nat)

/-- Glued semantic interpretation of `myId.{l}`: `λ (A : Sort l) (x : A), x`. -/
@[expose] noncomputable def gMyIdVal (l : VLevel) : H.Val :=
  gLam H bud env U v (gSort H bud env U v l) fun A => gLam H bud env U v A fun x => x

theorem gMyIdVal_congr {l1 l2 : VLevel} (hw1 : l1.WF U) (hw2 : l2.WF U)
    (heq : l1.Equiv l2) (hB1 : InBound (l1.eval v)) :
    gMyIdVal H bud env U v l1 = gMyIdVal H bud env U v l2 := by
  unfold gMyIdVal
  rw [gSort_congr_lvl H bud env U v hw1 hw2 heq hB1]

include H in
theorem gMyId_ty_eq_isDefEqB {Γ : List VExpr} {l1 l2 : VLevel}
    (hw1 : l1.WF U) (hw2 : l2.WF U) (heq : l1.Equiv l2)
    (hBs : InBound (l1.eval v + 1)) :
    IsDefEqB InBound bud env U v Γ
      (vMyIdTy.instL [l1]) (vMyIdTy.instL [l2])
      (.sort (.imax (.succ l1) (.imax l1 l1))) := by
  have hB1 : InBound (l1.eval v) := H.inBound_down (Nat.le_succ _) hBs
  have hS12 : IsDefEqB InBound bud env U v Γ (.sort l1) (.sort l2) (.sort (.succ l1)) :=
    .sortDF hw1 hw2 heq hBs
  have hBody : IsDefEqB InBound bud env U v (.sort l1 :: Γ)
      (.forallE (.bvar 0) (.bvar 1)) (.forallE (.bvar 0) (.bvar 1)) (.sort (.imax l1 l1)) :=
    .forallEDF hB1 hB1 (.bvar .zero) (.bvar (.succ .zero))
  simpa only [vMyIdTy, VExpr.instL, VLevel.inst, List.getD_cons_zero] using
    IsDefEqB.forallEDF hBs (inBound_imax H hB1 hB1) hS12 hBody

include H in
theorem gMyId_val_hasTypeB {Γ : List VExpr} {l : VLevel}
    (hwl : l.WF U) (hBs : InBound (l.eval v + 1)) :
    HasTypeB InBound bud env U v Γ (vMyIdVal.instL [l]) (vMyIdTy.instL [l]) := by
  have hBl : InBound (l.eval v) := H.inBound_down (Nat.le_succ _) hBs
  have hS : HasTypeB InBound bud env U v Γ (.sort l) (.sort (.succ l)) :=
    .sortDF hwl hwl (VLevel.equiv_refl l) hBs
  have hB : HasTypeB InBound bud env U v (.sort l :: Γ) (.lam (.bvar 0) (.bvar 0))
      (.forallE (.bvar 0) (.bvar 1)) :=
    .lamDF hBl (.bvar .zero) (.bvar .zero)
  simpa only [HasTypeB, vMyIdVal, vMyIdTy, VExpr.instL, VLevel.inst, List.getD_cons_zero] using
    IsDefEqB.lamDF hBs hS hB

/-- Full semantic & Kripke-glued specification of `myId.{l}` inside ANY `(bud, env)` containing
`vNameMyId` and `vMyIdDf` (reused directly for BOTH `envMyIdOnly` AND `envBoolId`!). -/
theorem gMyId_spec {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (_hcMyId : env.constants vNameMyId = some ⟨1, vMyIdTy⟩)
    (hdMyId : env.defeqs vMyIdDf)
    {l : VLevel} (hwl : l.WF U) (hBs : InBound (l.eval v + 1))
    (_hokC : bud.okConst vNameMyId [l.eval v])
    (hokD : bud.okDefEq vMyIdDf [l.eval v]) :
    let tyL := vMyIdTy.instL [l]
    let valL := vMyIdVal.instL [l]
    gEval H bud env U v M [] valL = gMyIdVal H bud env U v l ∧
    (∃ u, u.WF U ∧ InBound (u.eval v) ∧
      H.mem (gEval H bud env U v M [] tyL) (gSortCar H bud env U v u)) ∧
    GTypeSem H bud env U v M [] tyL ∧
    H.mem (gMyIdVal H bud env U v l)
      (gEffCar H bud env U v (gEval H bud env U v M [] tyL)) ∧
    (∀ Δ, gSpineSyn H bud env U v M [] tyL Δ []) ∧
    (∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] tyL)
      (gMyIdVal H bud env U v l) Δ (.const vNameMyId [l])) ∧
    (∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] tyL)
      (gMyIdVal H bud env U v l) Δ valL) := by
  intro tyL valL
  have hBl : InBound (l.eval v) := H.inBound_down (Nat.le_succ _) hBs
  have hBim : InBound ((VLevel.imax l l).eval v) := inBound_imax H hBl hBl
  have hBtop : InBound ((VLevel.imax (.succ l) (.imax l l)).eval v) :=
    inBound_imax H hBs hBim
  have htyEq : tyL = .forallE (.sort l) (.forallE (.bvar 0) (.bvar 1)) := by
    simp [tyL, vMyIdTy, VExpr.instL, VLevel.inst]
  have hvalEq : valL = .lam (.sort l) (.lam (.bvar 0) (.bvar 0)) := by
    simp [valL, vMyIdVal, VExpr.instL, VLevel.inst]
  have hEvVal : gEval H bud env U v M [] valL = gMyIdVal H bud env U v l := by
    rw [hvalEq]; rfl
  have hEvTy : gEval H bud env U v M [] tyL =
      gPi H bud env U v (gSort H bud env U v l) (fun A => gPi H bud env U v A fun _ => A) := by
    rw [htyEq]; rfl
  have hSortMem := (isGTypeAt_gSort H bud env U v hcl hvPos hwl hBs).2
  have hSortCar : gEffCar H bud env U v (gSort H bud env U v l) = gSortCar H bud env U v l :=
    gEffCar_gSort H bud env U v hwl hBl
  have hInnerMem : ∀ A, H.mem A (gEffCar H bud env U v (gSort H bud env U v l)) →
      H.mem (gPi H bud env U v A fun _ => A) (gSortCar H bud env U v (.imax l l)) := fun A hA => by
    rw [hSortCar] at hA
    exact (gPi_mem_gSortCar_imax H bud env U v hcl hvPos hwl hwl hBl hBl hA (fun _ _ => hA)).2
  have hOuter := gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .succ l) (w := .imax l l)
    hwl ⟨hwl, hwl⟩ hBs hBim hSortMem hInnerMem
  have hMemTy : H.mem (gEval H bud env U v M [] tyL)
      (gSortCar H bud env U v (.imax (.succ l) (.imax l l))) := by
    rw [hEvTy]; exact hOuter.2
  have hGTTy : GTypeSem H bud env U v M [] tyL := by
    rw [htyEq]
    refine ⟨.succ l, hwl, hBs, hSortMem, fun A hA => ?_⟩
    simp only [gEval, hSortCar] at hA
    refine ⟨l, hwl, hBl, hA, fun x _ => ⟨l, hwl, hBl, hA⟩⟩
  have hMemVal : H.mem (gMyIdVal H bud env U v l)
      (gEffCar H bud env U v (gEval H bud env U v M [] tyL)) := by
    rw [hEvTy]; unfold gMyIdVal
    refine gLam_mem_gPi H bud env U v hcl hvPos (u := .succ l) (w := .imax l l)
      hwl ⟨hwl, hwl⟩ hBs hBim hSortMem hInnerMem fun A hA => ?_
    rw [hSortCar] at hA
    exact gLam_mem_gPi H bud env U v hcl hvPos hwl hwl hBl hBl hA (fun _ _ => hA) fun _ hx => hx
  have hSynSort : ∀ Δ, decKSet H (gSyn H (gSort H bud env U v l)) Δ (.sort l) := fun Δ => by
    unfold gSort; dsimp only; rw [gSyn_gType, decKSet_encKSet]
    exact gSortSyn_self InBound bud env U v hwl Δ
  have hPiBodySyn : ∀ Δ, decKSet H (gPiBodySyn H bud env U v (gSort H bud env U v l)
      (fun A => gPi H bud env U v A fun _ => A)) Δ (.forallE (.bvar 0) (.bvar 1)) := by
    intro Δ; unfold gPiBodySyn; rw [decKSet_encKSet]
    intro pre Δ' A eA _ hA hRelA
    rw [hSortCar] at hA
    rw [gEffRel_gSort H bud env U v hwl hBl hA] at hRelA
    have hSubBody : ((VExpr.forallE (.bvar 0) (.bvar 1)).liftN pre.length 1).inst eA 0 =
        .forallE eA (eA.liftN 1 0) := by
      simp [VExpr.liftN, VExpr.inst, VExpr.liftN_zero]
    rw [hSubBody]
    rw [gSyn_gPi]; unfold gPiSyn; rw [decKSet_encKSet]
    have hGT_A := mem_gSortCar_isGTypeAt H bud env U v hA
    obtain ⟨_, _, _, synA, _, _, _, _, hAeq, _, _, hTyA, _⟩ := hGT_A
    have hEA_syn : decKSet H synA Δ' eA := by rwa [hAeq, gSyn_gType] at hRelA
    have hAeA : HasTypeB InBound bud env U v Δ' eA (.sort l) :=
      (hTyA.1 Δ' eA hEA_syn).to_isDefEqB hwl hBs
    refine ⟨eA, eA.liftN 1 0, .imax l l, hRelA, ?_, ?_, ?_⟩
    · unfold gPiBodySyn; rw [decKSet_encKSet]
      intro pre2 Δ'' x ex hcc2 _ _
      have hL : ((eA.liftN 1 0).liftN pre2.length 1).inst ex 0 = eA.liftN pre2.length 0 := by
        have h1 : (eA.liftN 1 0).liftN pre2.length 1 = (eA.liftN pre2.length 0).liftN 1 0 :=
          VExpr.liftN_liftN_comm eA 1 pre2.length 0 0 (Nat.zero_le 0)
        rw [h1, VExpr.inst_liftN]
      rw [hL, hAeq, gSyn_gType]
      exact hTyA.2.2.1 _ _ _ hcc2 (hTyA.2.1 Δ' pre2 eA hEA_syn)
    · unfold gPiLvl; rw [decLvlSet_encLvlSet]
      refine ⟨l, l, ?_, fun _ _ => ?_, VLevel.equiv_refl _⟩
      · rw [hAeq, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
      · rw [hAeq, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
    · exact .base ⟨.imax l l, ⟨hwl, hwl⟩, VLevel.equiv_refl _,
        .forallEDF hBl hBl hAeA (IsDefEqB.weaken hcl hAeA)⟩
  have hPiSynTy : ∀ Δ, decKSet H (gPiSyn H bud env U v (gSort H bud env U v l)
      (fun A => gPi H bud env U v A fun _ => A)) Δ tyL := fun Δ => by
    rw [htyEq]; unfold gPiSyn; rw [decKSet_encKSet]
    refine ⟨.sort l, .forallE (.bvar 0) (.bvar 1), .imax (.succ l) (.imax l l), hSynSort Δ,
      hPiBodySyn Δ, ?_, ?_⟩
    · unfold gPiLvl; rw [decLvlSet_encLvlSet]
      refine ⟨.succ l, .imax l l, ?_, fun A hA => ?_, VLevel.equiv_refl _⟩
      · unfold gSort; dsimp only; rw [gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
      · obtain ⟨_, _, _, _, _, _, _, _, hPeq, _⟩ :=
          mem_gSortCar_isGTypeAt H bud env U v (hInnerMem A hA)
        dsimp only; rw [hPeq, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
    · refine .base ⟨.imax (.succ l) (.imax l l), ⟨hwl, ⟨hwl, hwl⟩⟩, VLevel.equiv_refl _, ?_⟩
      have h1 := gMyId_ty_eq_isDefEqB H bud env U v (Γ := Δ) hwl hwl (VLevel.equiv_refl l) hBs
      simpa only [vMyIdTy, VExpr.instL, VLevel.inst, List.getD_cons_zero] using h1
  have hSpineTy : ∀ Δ, gSpineSyn H bud env U v M [] tyL Δ [] := by
    intro Δ; rw [htyEq]
    refine ⟨fun _ => ?_, ?_, fun pre Δ' A eA hcc hA hRelA => ?_⟩
    · have hId : vExprInstSub [] 0 (.forallE (.sort l) (.forallE (.bvar 0) (.bvar 1))) =
          .forallE (.sort l) (.forallE (.bvar 0) (.bvar 1)) := by simp [vExprInstSub]
      rw [hId]
      simp only [gEval, gSyn_gPi, List.getD_cons_zero, List.getD_cons_succ]
      simpa only [htyEq] using hPiSynTy Δ
    · simp only [gEval, vExprInstSub]; exact hSynSort Δ
    · simp only [gEval, hSortCar] at hA
      simp only [gEval] at hRelA
      rw [gEffRel_gSort H bud env U v hwl hBl hA] at hRelA
      have hGT_A := mem_gSortCar_isGTypeAt H bud env U v hA
      obtain ⟨_, _, _, synA, _, _, _, _, hAeq, _, _, hTyA, _⟩ := hGT_A
      have hEA_syn : decKSet H synA Δ' eA := by rwa [hAeq, gSyn_gType] at hRelA
      refine ⟨fun _ => ?_, ?_, fun pre2 Δ'' x ex hcc2 _ _ => ?_⟩
      · have h1 := hPiBodySyn Δ
        unfold gPiBodySyn at h1; rw [decKSet_encKSet] at h1
        have h2 := h1 pre Δ' A eA hcc (hSortCar.symm ▸ hA)
          ((gEffRel_gSort H bud env U v hwl hBl hA).mpr hRelA)
        have hSubB : ((VExpr.forallE (.bvar 0) (.bvar 1)).liftN pre.length 1).inst eA 0 =
            .forallE eA (eA.liftN 1 0) := by simp [VExpr.liftN, VExpr.inst, VExpr.liftN_zero]
        have hSubV : vExprInstSub [eA] 0 (.forallE (.bvar 0) (.bvar 1)) =
            .forallE eA (eA.liftN 1 0) := by simp [vExprInstSub, VExpr.liftN_zero]
        rw [hSubB] at h2; simp only [List.map_nil]; rw [hSubV]
        simpa only [gEval, List.getD_cons_zero, List.getD_cons_succ] using h2
      · simpa only [gEval, vExprInstSub, List.getD_cons_zero, List.getElem?_cons_zero,
          Nat.not_lt_zero, Nat.sub_zero, ↓reduceIte, VExpr.liftN_zero] using hRelA
      · simp only [gSpineSyn, gEval, vExprInstSub, List.getD_cons_zero, List.getD_cons_succ,
          List.map_cons, List.map_nil, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Nat.not_lt_zero, Nat.sub_zero, ↓reduceIte, VExpr.liftN_zero]
        rw [hAeq, gSyn_gType]
        exact hTyA.2.2.1 _ _ _ hcc2 (hTyA.2.1 Δ' pre2 eA hEA_syn)
  have hRelVal : ∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] tyL)
      (gMyIdVal H bud env U v l) Δ valL := by
    intro Δ; rw [hEvTy]
    refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .succ l) (w := .imax l l)
      hwl ⟨hwl, hwl⟩ hBs hBim hSortMem hInnerMem (by simpa only [hEvTy] using hMemVal)
      ⟨tyL, hPiSynTy Δ, gMyId_val_hasTypeB H bud env U v hwl hBs⟩
      fun pre Δ' A eA hcc hA hRelA => ?_
    have hAppA : gApp H (gMyIdVal H bud env U v l) A = gLam H bud env U v A fun x => x :=
      gApp_gLam H bud env U v hA
    rw [hAppA]
    rw [hSortCar] at hA
    rw [gEffRel_gSort H bud env U v hwl hBl hA] at hRelA
    have hGT_A := mem_gSortCar_isGTypeAt H bud env U v hA
    obtain ⟨_, _, _, synA, carA, relA, _, _, hAeq, _, _, hTyA, _, _, _, hrelA, _⟩ := hGT_A
    have hEA_syn : decKSet H synA Δ' eA := by rwa [hAeq, gSyn_gType] at hRelA
    have hAeA : HasTypeB InBound bud env U v Δ' eA (.sort l) :=
      (hTyA.1 Δ' eA hEA_syn).to_isDefEqB hwl hBs
    have hValL : valL.liftN pre.length 0 = valL := by
      rw [hvalEq]; rfl
    have hAppEq : IsDefEqB InBound bud env U v Δ'
        (.app (valL.liftN pre.length 0) eA) (.lam eA (.bvar 0))
        (.forallE eA (eA.liftN 1 0)) := by
      rw [hValL, hvalEq]
      have hb1 : HasTypeB InBound bud env U v (.sort l :: Δ') (.lam (.bvar 0) (.bvar 0))
          (.forallE (.bvar 0) (.bvar 1)) := .lamDF hBl (.bvar .zero) (.bvar .zero)
      have hbt := IsDefEqB.beta hBs (.sortDF hwl hwl (VLevel.equiv_refl l) hBs) hb1 hAeA
      have hSub1 : (VExpr.lam (.bvar 0) (.bvar 0)).inst eA 0 = .lam eA (.bvar 0) := by
        simp [VExpr.inst, VExpr.liftN_zero]
      have hSub2 : (VExpr.forallE (.bvar 0) (.bvar 1)).inst eA 0 = .forallE eA (eA.liftN 1 0) := by
        simp [VExpr.inst, VExpr.liftN_zero]
      rwa [hSub1, hSub2] at hbt
    have hSynPiA : decKSet H (gPiSyn H bud env U v A fun _ => A) Δ'
        (.forallE eA (eA.liftN 1 0)) := by
      have h1 := hPiBodySyn Δ
      unfold gPiBodySyn at h1; rw [decKSet_encKSet] at h1
      have h2 := h1 pre Δ' A eA hcc (hSortCar.symm ▸ hA)
        ((gEffRel_gSort H bud env U v hwl hBl hA).mpr hRelA)
      have hSubB : ((VExpr.forallE (.bvar 0) (.bvar 1)).liftN pre.length 1).inst eA 0 =
          .forallE eA (eA.liftN 1 0) := by simp [VExpr.liftN, VExpr.inst, VExpr.liftN_zero]
      rw [hSubB, gSyn_gPi] at h2; exact h2
    refine gEffRel_gPi_intro H bud env U v hcl hvPos hwl hwl hBl hBl hA (fun _ _ => hA)
      (gLam_mem_gPi H bud env U v hcl hvPos hwl hwl hBl hBl hA (fun _ _ => hA) fun _ hx => hx)
      ⟨.forallE eA (eA.liftN 1 0), hSynPiA, IsDefEqB.refl_l hAppEq⟩
      fun pre2 Δ'' x ex hcc2 hx hRelX => ?_
    rw [gApp_gLam H bud env U v hx]
    have hAppEq2 : IsDefEqB InBound bud env U v Δ''
        ((VExpr.app (valL.liftN pre.length 0) eA).liftN pre2.length 0)
        (.lam (eA.liftN pre2.length 0) (.bvar 0))
        (.forallE (eA.liftN pre2.length 0) ((eA.liftN 1 0).liftN pre2.length 1)) := by
      have h1 := isDefEqB_ctxConvB hcl hcc2 (IsDefEqB.weakenN (Δ := pre2) hcl hAppEq)
      have hL0 : (VExpr.lam eA (.bvar 0)).liftN pre2.length 0 =
          .lam (eA.liftN pre2.length 0) (.bvar 0) := by simp [VExpr.liftN]
      have hL2 : (VExpr.forallE eA (eA.liftN 1 0)).liftN pre2.length 0 =
          .forallE (eA.liftN pre2.length 0) ((eA.liftN 1 0).liftN pre2.length 1) := rfl
      rwa [hL0, hL2] at h1
    have hL1 : ((eA.liftN 1 0).liftN pre2.length 1).inst ex 0 = eA.liftN pre2.length 0 := by
      have h1 : (eA.liftN 1 0).liftN pre2.length 1 = (eA.liftN pre2.length 0).liftN 1 0 :=
        VExpr.liftN_liftN_comm eA 1 pre2.length 0 0 (Nat.zero_le 0)
      rw [h1, VExpr.inst_liftN]
    have hEA2_syn : decKSet H synA Δ'' (eA.liftN pre2.length 0) :=
      hTyA.2.2.1 _ _ _ hcc2 (hTyA.2.1 Δ' pre2 eA hEA_syn)
    have hcarA : gEffCar H bud env U v A = carA := by
      rw [gEffCar_of_isGType H bud env U v (isGType_of_mem_gSortCar H bud env U v hBl hA),
        hAeq, gCar_gType]
    have hRelX' : decKSet H (H.rawApp relA x) Δ'' ex := by
      rw [gEffRel_of_isGType H bud env U v (isGType_of_mem_gSortCar H bud env U v hBl hA),
        hAeq, gRelMap_gType] at hRelX
      exact hRelX
    have hTmX := (hrelA x (hcarA ▸ hx)).2
    have hexTy : HasTypeB InBound bud env U v Δ'' ex (eA.liftN pre2.length 0) :=
      isTmSyn_hasType_all InBound bud env U v hBl hTyA hTmX hRelX' hEA2_syn
    have hAeA2 : HasTypeB InBound bud env U v Δ'' (eA.liftN pre2.length 0) (.sort l) :=
      (hTyA.1 Δ'' _ hEA2_syn).to_isDefEqB hwl hBs
    have hBeta2 : IsDefEqB InBound bud env U v Δ''
        (.app (.lam (eA.liftN pre2.length 0) (.bvar 0)) ex) ex (eA.liftN pre2.length 0) := by
      have h1 := IsDefEqB.beta hBl hAeA2 (.bvar .zero) hexTy
      have hSub3 : (VExpr.bvar 0).inst ex 0 = ex := by simp [VExpr.inst, VExpr.liftN_zero]
      rw [hSub3, VExpr.inst_liftN] at h1; exact h1
    have hFullEq : IsDefEqB InBound bud env U v Δ''
        (.app ((VExpr.app (valL.liftN pre.length 0) eA).liftN pre2.length 0) ex) ex
        (eA.liftN pre2.length 0) :=
      .trans (by simpa only [hL1] using IsDefEqB.appDF hAppEq2 hexTy) hBeta2
    rw [gEffRel_of_isGType H bud env U v (isGType_of_mem_gSortCar H bud env U v hBl hA),
      hAeq, gRelMap_gType]
    exact hTmX.2.2.2.2 Δ'' ex _ hRelX' ⟨_, hEA2_syn, .symm hFullEq⟩
  have hRelConst : ∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] tyL)
      (gMyIdVal H bud env U v l) Δ (.const vNameMyId [l]) := by
    intro Δ
    have hEx : IsDefEqB InBound bud env U v Δ (.const vNameMyId [l]) valL tyL := by
      simpa only [vMyIdDf, VExpr.instL, VLevel.inst, List.map_cons, List.map_nil,
        List.getD_cons_zero] using
        IsDefEqB.extra (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v) (Γ := Δ)
          hdMyId (ls := [l]) rfl (fun l' hl' => by simp at hl'; exact hl' ▸ hwl) hokD
    have hGT_T := mem_gSortCar_isGTypeAt H bud env U v hMemTy
    obtain ⟨_, _, _, synT, carT, relT, _, _, hTeq, _, _, _, _, _, _, hrelT, _⟩ := hGT_T
    have hIsT := isGType_of_mem_gSortCar H bud env U v hBtop hMemTy
    have hRV := hRelVal Δ
    rw [gEffRel_of_isGType H bud env U v hIsT, hTeq, gRelMap_gType] at hRV ⊢
    have hcarT : gEffCar H bud env U v (gEval H bud env U v M [] tyL) = carT := by
      rw [gEffCar_of_isGType H bud env U v hIsT, hTeq, gCar_gType]
    have hSynT : decKSet H synT Δ tyL := by
      have h1 := hPiSynTy Δ
      rw [← gSyn_gPi, ← hEvTy, hTeq, gSyn_gType] at h1; exact h1
    exact (hrelT _ (hcarT ▸ hMemVal)).2.2.2.2.2 Δ valL (.const vNameMyId [l])
      hRV ⟨tyL, hSynT, .symm hEx⟩
  exact ⟨hEvVal, ⟨.imax (.succ l) (.imax l l), ⟨hwl, ⟨hwl, hwl⟩⟩, hBtop, hMemTy⟩,
    hGTTy, hMemVal, hSpineTy, hRelConst, hRelVal⟩

end MyIdGlueSec

/-! ## 3. `envMyIdOnly` Glued Model & Syntactic Inversion -/

/-- Glued model for `envMyIdOnly` over ANY `SemHierarchy InBound` and ANY budget `bud` whose
`okConst`/`okDefEq` enforce `InBound (k + 1)` and match on `vMyIdDf` (covers BOTH `budMyIdOnly`
at `InBound8` AND `VBudget.top` in Regime B!). -/
theorem gEnvModel_myIdOnly {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {U : Nat} {v : Nat → Nat}
    (hvPos : ∀ i < U, 1 ≤ v i)
    (hBConst : ∀ k, bud.okConst vNameMyId [k] → InBound (k + 1) ∧ bud.okDefEq vMyIdDf [k])
    (hBDefEq : ∀ k, bud.okDefEq vMyIdDf [k] → InBound (k + 1) ∧ bud.okConst vNameMyId [k]) :
    GEnvModel H bud envMyIdOnly U v
      (fun c ls => if c = vNameMyId then gMyIdVal H bud envMyIdOnly U v (ls.getD 0 .zero)
        else H.empty) := by
  have hcl : envMyIdOnly.Closed := by
    refine ⟨fun c ci hc => ?_, fun df hd => ?_⟩
    · simp only [envMyIdOnly, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, Spec.VEnv.empty] at hc
      split at hc
      · injection hc with hci; subst hci
        exact ⟨by simp [vMyIdTy, VExpr.LevelWF, VLevel.WF], by simp [vMyIdTy, VExpr.ClosedN]⟩
      · cases hc
    · simp only [envMyIdOnly, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, Spec.VEnv.empty] at hd
      rcases hd with h | rfl
      · cases h
      · exact ⟨⟨by simp [vMyIdDf, VExpr.LevelWF, VLevel.WF], by simp [vMyIdDf, VExpr.ClosedN]⟩,
               ⟨by simp [vMyIdDf, vMyIdVal, VExpr.LevelWF, VLevel.WF],
                by simp [vMyIdDf, vMyIdVal, VExpr.ClosedN]⟩,
               ⟨by simp [vMyIdDf, vMyIdTy, VExpr.LevelWF, VLevel.WF],
                by simp [vMyIdDf, vMyIdTy, VExpr.ClosedN]⟩⟩
  have hcMyId : envMyIdOnly.constants vNameMyId = some ⟨1, vMyIdTy⟩ := by
    simp [envMyIdOnly, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw]
  have hdMyId : envMyIdOnly.defeqs vMyIdDf := Or.inr rfl
  refine ⟨fun {c ci ls1 ls2} hc hl1 hl2 hw1 hw2 hleq hok => ?_,
    fun {c ci ls} hc hl hw hok => ?_,
    fun {df ls} hd hl hw hok => ?_⟩
  · simp only [envMyIdOnly, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, Spec.VEnv.empty] at hc
    split at hc
    · rename_i hcn; subst hcn; injection hc with hci; subst hci
      cases ls1 with
      | nil => cases hl1
      | cons l1 t1 =>
        cases t1 with
        | cons _ _ => cases hl1
        | nil =>
          cases ls2 with
          | nil => cases hl2
          | cons l2 t2 =>
            cases t2 with
            | cons _ _ => cases hl2
            | nil =>
              cases hleq with
              | cons heq _ =>
                have hBs := (hBConst (l1.eval v) (by simpa using hok)).1
                simp only [↓reduceIte, List.getD_cons_zero]
                exact gMyIdVal_congr H bud envMyIdOnly U v
                  (hw1 l1 (by simp)) (hw2 l2 (by simp)) heq (H.inBound_down (Nat.le_succ _) hBs)
    · cases hc
  · simp only [envMyIdOnly, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, Spec.VEnv.empty] at hc
    split at hc
    · rename_i hcn; subst hcn; injection hc with hci; subst hci
      cases ls with
      | nil => cases hl
      | cons l t =>
        cases t with
        | cons _ _ => cases hl
        | nil =>
          have ⟨hBs, hokD⟩ := hBConst (l.eval v) (by simpa using hok)
          let M0 : VName → List VLevel → H.Val := fun c ls =>
            if c = vNameMyId then gMyIdVal H bud envMyIdOnly U v (ls.getD 0 .zero) else H.empty
          have hSp := gMyId_spec H bud envMyIdOnly U v (M := M0) hcl hvPos hcMyId hdMyId
            (hw l (by simp)) hBs (by simpa using hok) hokD
          simpa only [↓reduceIte, List.getD_cons_zero] using
            ⟨hSp.2.1, hSp.2.2.1, hSp.2.2.2.1, hSp.2.2.2.2.1, hSp.2.2.2.2.2.1⟩
    · cases hc
  · simp only [envMyIdOnly, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, Spec.VEnv.empty] at hd
    rcases hd with h | rfl
    · cases h
    · cases ls with
      | nil => cases hl
      | cons l t =>
        cases t with
        | cons _ _ => cases hl
        | nil =>
          have ⟨hBs, hokC⟩ := hBDefEq (l.eval v) (by simpa using hok)
          let M0 : VName → List VLevel → H.Val := fun c ls =>
            if c = vNameMyId then gMyIdVal H bud envMyIdOnly U v (ls.getD 0 .zero) else H.empty
          have hSp := gMyId_spec H bud envMyIdOnly U v (M := M0) hcl hvPos hcMyId hdMyId
            (hw l (by simp)) hBs hokC (by simpa using hok)
          have hLhsEq : (vMyIdDf.lhs.instL [l]) = .const vNameMyId [l] := by
            simp [vMyIdDf, VExpr.instL, VLevel.inst]
          have hEvLhs : gEval H bud envMyIdOnly U v M0 [] (vMyIdDf.lhs.instL [l]) =
              gMyIdVal H bud envMyIdOnly U v l := by
            rw [hLhsEq]; simp [gEval, M0]
          have hNotSort : ∀ l', l'.WF U → InBound (l'.eval v) →
              H.mem (gMyIdVal H bud envMyIdOnly U v l)
                (gSortCar H bud envMyIdOnly U v l') → False := by
            intro l' _ _ hmem
            have hGT := mem_gSortCar_isGTypeAt H bud envMyIdOnly U v hmem
            obtain ⟨_, _, _, _, _, _, _, _, hEqG, _⟩ := hGT
            have hmemPi := hSp.2.2.2.1
            have htyEq : vMyIdTy.instL [l] = .forallE (.sort l) (.forallE (.bvar 0) (.bvar 1)) := by
              simp [vMyIdTy, VExpr.instL, VLevel.inst]
            rw [htyEq] at hmemPi
            simp only [gEval, List.getD_cons_zero, List.getD_cons_succ] at hmemPi
            have hIsTy := isGType_of_mem_gSortCar H bud envMyIdOnly U v
              hSp.2.1.choose_spec.2.1
              (by simpa only [htyEq, gEval, List.getD_cons_zero, List.getD_cons_succ] using
                hSp.2.1.choose_spec.2.2)
            rw [gEffCar_of_isGType H bud envMyIdOnly U v hIsTy] at hmemPi
            unfold gPi at hmemPi; dsimp only at hmemPi
            split at hmemPi
            · rw [gCar_gType, H.mem_singleton, hEqG] at hmemPi
              exact gType_ne_empty H _ _ _ _ _ _ _ _ hmemPi
            · rw [gCar_gType, hEqG] at hmemPi
              exact pair_empty_not_mem_rawPi H _ _ _ hmemPi
          exact ⟨hEvLhs.trans hSp.1.symm, hSp.2.1, hSp.2.2.1,
            hEvLhs.symm ▸ hSp.2.2.2.1,
            (fun l' hwl' hBl' hm => False.elim (hNotSort l' hwl' hBl' (hEvLhs ▸ hm))),
            (fun _ _ hc => by rw [hLhsEq] at hc; cases hc),
            (fun _ _ hc => by simp [vMyIdDf, vMyIdVal, VExpr.instL] at hc),
            hSp.2.2.2.2.1,
            (fun Δ => by
              change gEffRel H bud envMyIdOnly U v
                (gEval H bud envMyIdOnly U v M0 [] (vMyIdDf.type.instL [l]))
                (gEval H bud envMyIdOnly U v M0 [] (vMyIdDf.lhs.instL [l])) Δ
                (vMyIdDf.lhs.instL [l])
              rw [hEvLhs, hLhsEq]; exact hSp.2.2.2.2.2.1 Δ),
            (fun Δ => by
              change gEffRel H bud envMyIdOnly U v
                (gEval H bud envMyIdOnly U v M0 [] (vMyIdDf.type.instL [l]))
                (gEval H bud envMyIdOnly U v M0 [] (vMyIdDf.rhs.instL [l])) Δ
                (vMyIdDf.rhs.instL [l])
              rw [show vMyIdDf.rhs = vMyIdVal from rfl, hSp.1]; exact hSp.2.2.2.2.2.2 Δ)⟩

theorem defEqsSynInvB_myIdOnly {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget}
    (hBConst : ∀ k, bud.okConst vNameMyId [k] → InBound (k + 1))
    (hBDefEq : ∀ k, bud.okDefEq vMyIdDf [k] → InBound (k + 1)) :
    DefEqsSynInvB InBound bud envMyIdOnly where
  pi_inv := fun df _ hd _ _ => by
    simp only [envMyIdOnly, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, Spec.VEnv.empty] at hd
    rcases hd with h | rfl
    · cases h
    · exact ⟨(fun _ _ hc => by cases hc), (fun _ _ hc => by cases hc)⟩
  no_sort := fun df hd => by
    simp only [envMyIdOnly, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, Spec.VEnv.empty] at hd
    rcases hd with h | rfl
    · cases h
    · exact ⟨(fun _ hc => by cases hc), (fun _ hc => by cases hc)⟩
  no_forallE := fun df hd => by
    simp only [envMyIdOnly, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, Spec.VEnv.empty] at hd
    rcases hd with h | rfl
    · cases h
    · exact ⟨(fun _ _ hc => by cases hc), (fun _ _ hc => by cases hc)⟩
  no_app := fun df hd => by
    simp only [envMyIdOnly, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, Spec.VEnv.empty] at hd
    rcases hd with h | rfl
    · cases h
    · exact ⟨(fun _ _ hc => by cases hc), (fun _ _ hc => by cases hc)⟩
  const_ty := fun df us hd _ _ => by
    simp only [envMyIdOnly, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, Spec.VEnv.empty] at hd
    rcases hd with h | rfl
    · cases h
    · refine ⟨fun c ls hc => ?_, (fun _ _ hc => by cases hc)⟩
      simp only [vMyIdDf] at hc; injection hc with hcc hll; subst hcc; subst hll
      refine ⟨⟨1, vMyIdTy⟩, by simp [envMyIdOnly, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw],
        rfl, fun l hl => by
          simp only [List.mem_singleton] at hl; subst hl; simp [vMyIdDf, VLevel.WF],
        ?_⟩
      simp [vMyIdDf, vMyIdTy, VExpr.instL, VLevel.inst]
  lam_ty := fun df us hd hlen hok => by
    simp only [envMyIdOnly, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, Spec.VEnv.empty] at hd
    rcases hd with h | rfl
    · cases h
    · refine ⟨(fun _ _ hc => by cases hc), fun A b hc => ?_⟩
      simp only [vMyIdDf, vMyIdVal] at hc; injection hc with hAA hbb; subst hAA; subst hbb
      cases us with
      | nil => cases hlen
      | cons k t =>
        cases t with
        | cons _ _ => cases hlen
        | nil =>
          have hBs : InBound (k + 1) := hBDefEq k hok
          have hBk : InBound k := H.inBound_down (Nat.le_succ _) hBs
          refine ⟨.succ (.param 0), .forallE (.bvar 0) (.bvar 1), by simp [vMyIdDf, VLevel.WF],
            by simpa [VLevel.eval] using hBs, rfl,
            .sortDF (by simp [vMyIdDf, VLevel.WF]) (by simp [vMyIdDf, VLevel.WF])
              (VLevel.equiv_refl _) (by simpa [VLevel.eval] using hBs),
            .lamDF (by simpa [VLevel.eval] using hBk) (.bvar .zero) (.bvar .zero)⟩
  const_ty_equiv := fun {c ci ls1 ls2 U v} hc hl1 hl2 hw1 hw2 hleq hok => by
    simp only [envMyIdOnly, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, Spec.VEnv.empty] at hc
    split at hc
    · rename_i hcn; subst hcn; injection hc with hci; subst hci
      cases ls1 with
      | nil => cases hl1
      | cons l1 t1 =>
        cases t1 with
        | cons _ _ => cases hl1
        | nil =>
          cases ls2 with
          | nil => cases hl2
          | cons l2 t2 =>
            cases t2 with
            | cons _ _ => cases hl2
            | nil =>
              cases hleq with
              | cons heq _ =>
                have hBs : InBound (l1.eval v + 1) := hBConst (l1.eval v) (by simpa using hok)
                have hB1 : InBound (l1.eval v) := H.inBound_down (Nat.le_succ _) hBs
                exact ⟨.imax (.succ l1) (.imax l1 l1),
                  inBound_imax H hBs (inBound_imax H hB1 hB1),
                  gMyId_ty_eq_isDefEqB H bud envMyIdOnly U v
                    (hw1 l1 (by simp)) (hw2 l2 (by simp)) heq hBs⟩
    · cases hc

theorem defEqsLamInvCastB_myIdOnly {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hBDefEq : ∀ k, bud.okDefEq vMyIdDf [k] → InBound (k + 1)) :
    DefEqsLamInvCastB InBound bud envMyIdOnly oc := by
  intro df us hd hlen hok
  simp only [envMyIdOnly, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, Spec.VEnv.empty] at hd
  rcases hd with h | rfl
  · cases h
  · refine ⟨(fun _ _ hc => by cases hc), fun A b hc => ?_⟩
    simp only [vMyIdDf, vMyIdVal] at hc; injection hc with hAA hbb; subst hAA; subst hbb
    cases us with
    | nil => cases hlen
    | cons k t =>
      cases t with
      | cons _ _ => cases hlen
      | nil =>
        have hBs : InBound (k + 1) := hBDefEq k hok
        have hBk : InBound k := H.inBound_down (Nat.le_succ _) hBs
        exact ⟨.succ (.param 0), .forallE (.bvar 0) (.bvar 1),
          by simpa [VLevel.eval] using hBs,
          .sortDF (by simp [vMyIdDf, VLevel.WF]) (by simp [vMyIdDf, VLevel.WF])
            (VLevel.equiv_refl _) (by simpa [VLevel.eval] using hBs),
          .lamDF (by simpa [VLevel.eval] using hBk) (.bvar .zero) (.bvar .zero)⟩

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 gEnvModel_empty
#assert_std3 defEqsSynInvB_empty
#assert_std3 defEqsLamInvCastB_empty
#assert_std3 gMyIdVal
#assert_std3 gMyIdVal_congr
#assert_std3 gMyId_ty_eq_isDefEqB
#assert_std3 gMyId_val_hasTypeB
#assert_std3 gMyId_spec
#assert_std3 gEnvModel_myIdOnly
#assert_std3 defEqsSynInvB_myIdOnly
#assert_std3 defEqsLamInvCastB_myIdOnly

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormModels
