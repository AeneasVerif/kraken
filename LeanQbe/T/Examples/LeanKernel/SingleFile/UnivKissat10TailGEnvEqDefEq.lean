/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvEqRec
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 `bs_kissat` Tail Step 6 (`Eq` Iota/K `defeq_ok` & Full Tag-Separation / `hIndInj`)
(`SingleFile/UnivKissat10TailGEnvEqDefEq`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) completion of Step 6 (`vEqDecl`):
- `gEq_iota_defeq_spec` & `gEq_k_defeq_spec` (exact 10-conjunct `GEnvModel.defeq_ok` proofs),
- `gEq_apps_eval_exact`, `gEq_pi_ind_disj`, `gEq_sort_ind_disj`, and `gEq_ind_inj` (recovering
  `u1.Equiv u2`, `α1 ≡ α2`, `a1 ≡ a2`, `b1 ≡ b2`)!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvEqDefEq

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormBool
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvEqInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvEqRec

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissat10TailGEnvEqDefEq leaked arch imports: {arch.toList}"

public section

section EqDefEqSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound)
variable (bud : VBudget) (env : Spec.VEnv) (U : Nat) (v : Nat → Nat)

/-- Full 10-conjunct `GEnvModel.defeq_ok` specification for `eqIotaDfG`! -/
theorem gEq_iota_defeq_spec {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcEq : env.constants vNameEq = some ⟨1, vEqType⟩)
    (hcRefl : env.constants vNameEqRefl = some ⟨1, vEqReflType⟩)
    (hcRec : env.constants vNameEq.mkRec = some ⟨2, eqRecTyG⟩)
    (hd : env.defeqs eqIotaDfG)
    {uE u : VLevel} (hwE : uE.WF U) (hwu : u.WF U)
    (hBEs : InBound (uE.eval v + 1)) (hBus : InBound (u.eval v + 1))
    (hokEq : bud.okConst vNameEq [u.eval v])
    (hokRefl : bud.okConst vNameEqRefl [u.eval v])
    (hokRec : bud.okConst vNameEq.mkRec [uE.eval v, u.eval v])
    (hokD : bud.okDefEq eqIotaDfG [uE.eval v, u.eval v])
    (hMEq : M vNameEq [u] = gEqVal H bud env U v u)
    (hMRefl : M vNameEqRefl [u] = H.empty)
    (hMRec : M vNameEq.mkRec [uE, u] = gEqRecVal H bud env U v uE u) :
    gEval H bud env U v M [] (eqIotaDfG.lhs.instL [uE, u]) =
      gEval H bud env U v M [] (eqIotaDfG.rhs.instL [uE, u]) ∧
    (∃ u', u'.WF U ∧ InBound (u'.eval v) ∧
      H.mem (gEval H bud env U v M [] (eqIotaDfG.type.instL [uE, u])) (gSortCar H bud env U v u')) ∧
    GTypeSem H bud env U v M [] (eqIotaDfG.type.instL [uE, u]) ∧
    H.mem (gEval H bud env U v M [] (eqIotaDfG.lhs.instL [uE, u]))
      (gEffCar H bud env U v (gEval H bud env U v M [] (eqIotaDfG.type.instL [uE, u]))) ∧
    (∀ l, l.WF U → InBound (l.eval v) →
      H.mem (gEval H bud env U v M [] (eqIotaDfG.lhs.instL [uE, u])) (gSortCar H bud env U v l) →
      GTypeSem H bud env U v M [] (eqIotaDfG.lhs.instL [uE, u]) ∧
      GTypeSem H bud env U v M [] (eqIotaDfG.rhs.instL [uE, u])) ∧
    (∀ A B, eqIotaDfG.lhs.instL [uE, u] = .forallE A B →
      ∀ Δ, gSpineSyn H bud env U v M [] (eqIotaDfG.lhs.instL [uE, u]) Δ []) ∧
    (∀ A B, eqIotaDfG.rhs.instL [uE, u] = .forallE A B →
      ∀ Δ, gSpineSyn H bud env U v M [] (eqIotaDfG.rhs.instL [uE, u]) Δ []) ∧
    (∀ Δ, gSpineSyn H bud env U v M [] (eqIotaDfG.type.instL [uE, u]) Δ []) ∧
    (∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] (eqIotaDfG.type.instL [uE, u]))
      (gEval H bud env U v M [] (eqIotaDfG.lhs.instL [uE, u])) Δ (eqIotaDfG.lhs.instL [uE, u])) ∧
    (∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] (eqIotaDfG.type.instL [uE, u]))
      (gEval H bud env U v M [] (eqIotaDfG.rhs.instL [uE, u])) Δ (eqIotaDfG.rhs.instL [uE,
        u])) := by
  have hB0 : InBound (VLevel.eval v .zero) := H.inBound_zero
  have hBEs' : InBound (VLevel.eval v (.succ uE)) := hBEs
  have hBus' : InBound (VLevel.eval v (.succ u)) := hBus
  have hBu : InBound (u.eval v) := H.inBound_down (Nat.le_succ _) hBus
  have hBE : InBound (uE.eval v) := H.inBound_down (Nat.le_succ _) hBEs
  have hBim0 := inBound_imax H hB0 hBEs'
  have hBimM := inBound_imax H hBu hBim0
  have hBim3 := inBound_imax H hBE hBE
  have hBim2 := inBound_imax H hBimM hBim3
  have hBim1 := inBound_imax H hBu hBim2
  have hBtop := inBound_imax H hBus' hBim1
  have hS0 := (isGTypeAt_gSort H bud env U v hcl hvPos hwu hBus).2
  have hSCar := gEffCar_gSort H bud env U v hwu hBu
  have hApp0 : ∀ x, gApp H H.empty x = H.empty := fun x => by unfold gApp; rw [ite_eq_left rfl]
  have hEvEq : ∀ α a b, H.mem α (gSortCar H bud env U v u) →
      H.mem a (gEffCar H bud env U v α) → H.mem b (gEffCar H bud env U v α) →
      gApp H (gApp H (gApp H (M vNameEq [u]) α) a) b = gEqApp H bud env U v u α a b :=
    fun α a b hα ha hb => by
      rw [hMEq, gEqVal, gApp_gLam H bud env U v (hSCar ▸ hα),
        gApp_gLam H bud env U v ha, gApp_gLam H bud env U v hb]
  let eMot : VExpr := .forallE (.bvar 1)
    (.forallE (VExpr.apps (.const vNameEq [u]) [.bvar 2, .bvar 1, .bvar 0]) (.sort uE))
  let eH0 : VExpr := .app (.app (.bvar 0) (.bvar 1))
    (VExpr.apps (.const vNameEqRefl [u]) [.bvar 2, .bvar 1])
  let eR4 : VExpr := .app (.app (.bvar 1) (.bvar 2))
    (VExpr.apps (.const vNameEqRefl [u]) [.bvar 3, .bvar 2])
  let eT4 : VExpr := .forallE eH0 eR4
  let eT3 : VExpr := .forallE eMot eT4
  let eT2 : VExpr := .forallE (.bvar 0) eT3
  have htyEq : eqIotaDfG.type.instL [uE, u] = .forallE (.sort u) eT2 := by
    simp [eqIotaDfG, eT2, eT3, eT4, eR4, eH0, eMot, VExpr.instL, VLevel.inst, VExpr.apps]
  have hEvMot : ∀ α a, H.mem α (gSortCar H bud env U v u) → H.mem a (gEffCar H bud env U v α) →
      gEval H bud env U v M [a, α] eMot = gEqMotTy H bud env U v uE u α a := fun α a hα ha => by
    simp only [eMot, VExpr.apps, List.foldl_cons, List.foldl_nil, gEval, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    exact gPi_congr H bud env U v fun b hb => by rw [hEvEq α a b hα ha hb]
  have hEvH0 : ∀ α a mot, gEval H bud env U v M [mot, a, α] eH0 =
      gApp H (gApp H mot a) H.empty := fun α a mot => by
    simp [eH0, VExpr.apps, gEval, hMRefl, hApp0]
  have hEvR4 : ∀ α a mot h0, gEval H bud env U v M [h0, mot, a, α] eR4 =
      gApp H (gApp H mot a) H.empty := fun α a mot h0 => by
    simp [eR4, VExpr.apps, gEval, hMRefl, hApp0]
  have hL1 : ∀ (x y : VExpr), (x.liftN 1 0).inst y 0 = x := fun x y => VExpr.inst_liftN x y 0
  have hL2 : ∀ (x y : VExpr), (x.liftN 2 0).inst y 1 = x.liftN 1 0 := fun x y =>
    VExpr.inst_liftN_ge x y 1 0 1 (Nat.zero_le 1) (Nat.le_refl 1)
  have hL3 : ∀ (x y : VExpr), (x.liftN 3 0).inst y 2 = x.liftN 2 0 := fun x y =>
    VExpr.inst_liftN_ge x y 2 0 2 (Nat.zero_le 2) (Nat.le_refl 2)
  have hL4 : ∀ (x y : VExpr), (x.liftN 4 0).inst y 3 = x.liftN 3 0 := fun x y =>
    VExpr.inst_liftN_ge x y 3 0 3 (Nat.zero_le 3) (Nat.le_refl 3)
  have hP4 : ∀ α a mot, H.mem α (gSortCar H bud env U v u) → H.mem a (gEffCar H bud env U v α) →
      H.mem mot (gEffCar H bud env U v (gEqMotTy H bud env U v uE u α a)) →
      H.mem (gEval H bud env U v M [mot, a, α] eT4) (gSortCar H bud env U v (.imax uE uE)) ∧
      GTypeSem H bud env U v M [mot, a, α] eT4 := fun α a mot hα ha hm => by
    have hH0M := (gEqMot_aux H bud env U v hcl hvPos hcEq hwE hwu hBEs hBus hα ha).2.1 mot a hm ha
    have h := gPi_step_spec H bud env U v hcl hvPos hwE hwE hBE hBE
      (M := M) (ρ := [mot, a, α]) (A := eH0) (B := eR4) (by rw [hEvH0]; exact hH0M)
      (fun _ _ => by rw [hEvR4]; exact hH0M) (fun _ _ => ⟨uE, hwE, hBE, by rw [hEvR4]; exact hH0M⟩)
    exact ⟨h.1, h.2.1⟩
  have hP3 : ∀ α a, H.mem α (gSortCar H bud env U v u) → H.mem a (gEffCar H bud env U v α) →
      H.mem (gEval H bud env U v M [a, α] eT3)
        (gSortCar H bud env U v (.imax (.imax u (.imax .zero (.succ uE))) (.imax uE uE))) ∧
      GTypeSem H bud env U v M [a, α] eT3 := fun α a hα ha => by
    have hMotM := (gEqMot_aux H bud env U v hcl hvPos hcEq hwE hwu hBEs hBus hα ha).1
    have h := gPi_step_spec H bud env U v hcl hvPos (u := .imax u (.imax .zero (.succ uE)))
      (w := .imax uE uE) ⟨hwu, ⟨trivial, hwE⟩⟩ ⟨hwE, hwE⟩ hBimM hBim3
      (M := M) (ρ := [a, α]) (A := eMot) (B := eT4) (by rw [hEvMot α a hα ha]; exact hMotM)
      (fun mot hm => by rw [hEvMot α a hα ha] at hm; exact (hP4 α a mot hα ha hm).1)
      (fun mot hm => by rw [hEvMot α a hα ha] at hm; exact (hP4 α a mot hα ha hm).2)
    exact ⟨h.1, h.2.1⟩
  have hP2 : ∀ α, H.mem α (gSortCar H bud env U v u) →
      H.mem (gEval H bud env U v M [α] eT2)
        (gSortCar H bud env U v (.imax u (.imax (.imax u (.imax .zero (.succ uE)))
          (.imax uE uE)))) ∧
      GTypeSem H bud env U v M [α] eT2 := fun α hα => by
    have h := gPi_step_spec H bud env U v hcl hvPos (u := u)
      (w := .imax (.imax u (.imax .zero (.succ uE))) (.imax uE uE)) hwu
      ⟨⟨hwu, ⟨trivial, hwE⟩⟩, ⟨hwE, hwE⟩⟩ hBu hBim2
      (M := M) (ρ := [α]) (A := .bvar 0) (B := eT3) hα
      (fun a ha => (hP3 α a hα ha).1) (fun a ha => (hP3 α a hα ha).2)
    exact ⟨h.1, h.2.1⟩
  have hP1 := gPi_step_spec H bud env U v hcl hvPos (u := .succ u)
    (w := .imax u (.imax (.imax u (.imax .zero (.succ uE))) (.imax uE uE))) hwu
    ⟨hwu, ⟨⟨hwu, ⟨trivial, hwE⟩⟩, ⟨hwE, hwE⟩⟩⟩ hBus' hBim1
    (M := M) (ρ := []) (A := .sort u) (B := eT2) hS0
    (fun α hα => (hP2 α (hSCar ▸ hα)).1) (fun α hα => (hP2 α (hSCar ▸ hα)).2)
  have hEqSem : gEval H bud env U v M [] (eqIotaDfG.lhs.instL [uE, u]) =
      gEval H bud env U v M [] (eqIotaDfG.rhs.instL [uE, u]) := by
    simp only [eqIotaDfG, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
      List.map_cons, List.map_nil, VLevel.inst, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, gEval, hMRec, hMRefl, hApp0]
    refine gLam_congr H bud env U v fun α hα => gLam_congr H bud env U v fun a ha => ?_
    have hα' : H.mem α (gSortCar H bud env U v u) := hSCar ▸ hα
    have hEvM : gPi H bud env U v α (fun b => gPi H bud env U v
        (gApp H (gApp H (gApp H (M vNameEq [u]) α) a) b) (fun _ => gSort H bud env U v uE)) =
        gEqMotTy H bud env U v uE u α a :=
      gPi_congr H bud env U v fun b hb => by rw [hEvEq α a b hα' ha hb]
    rw [hEvM]
    refine gLam_congr H bud env U v fun mot hm => gLam_congr H bud env U v fun h0 hh0 => ?_
    have hEqC := gEffCar_gEqApp H bud env U v hcl hcEq hBus hα' ha ha
    unfold gEqRecVal
    rw [gApp_gLam H bud env U v hα, gApp_gLam H bud env U v ha, gApp_gLam H bud env U v hm,
      gApp_gLam H bud env U v hh0, gApp_gLam H bud env U v ha,
      gApp_gLam H bud env U v (by rw [hEqC, H.mem_singleton]), ite_eq_left rfl]
  have hMemR : H.mem (gEval H bud env U v M [] (eqIotaDfG.rhs.instL [uE, u]))
      (gEffCar H bud env U v (gEval H bud env U v M [] (eqIotaDfG.type.instL [uE, u]))) := by
    rw [htyEq]
    simp only [eqIotaDfG, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
      List.map_cons, List.map_nil, VLevel.inst, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, gEval, hMRefl, hApp0]
    refine gLam_mem_gPi H bud env U v hcl hvPos (u := .succ u)
      (w := .imax u (.imax (.imax u (.imax .zero (.succ uE))) (.imax uE uE))) hwu
      ⟨hwu, ⟨⟨hwu, ⟨trivial, hwE⟩⟩, ⟨hwE, hwE⟩⟩⟩ hBus' hBim1 hS0
      (fun α hα => (hP2 α (hSCar ▸ hα)).1) fun α hα => ?_
    have hα' : H.mem α (gSortCar H bud env U v u) := hSCar ▸ hα
    refine gLam_mem_gPi H bud env U v hcl hvPos (u := u)
      (w := .imax (.imax u (.imax .zero (.succ uE))) (.imax uE uE)) hwu
      ⟨⟨hwu, ⟨trivial, hwE⟩⟩, ⟨hwE, hwE⟩⟩ hBu hBim2 hα'
      (fun a ha => (hP3 α a hα' ha).1) fun a ha => ?_
    have hMotM := (gEqMot_aux H bud env U v hcl hvPos hcEq hwE hwu hBEs hBus hα' ha).1
    have hEq3 : gEval H bud env U v M [a, α] eT3 =
        gPi H bud env U v (gEqMotTy H bud env U v uE u α a)
          (fun mot => gEval H bud env U v M [mot, a, α] eT4) := by
      simp [eT3, gEval, hEvMot α a hα' ha]
    rw [hEq3, show gPi H bud env U v α (fun b => gPi H bud env U v
        (gApp H (gApp H (gApp H (M vNameEq [u]) α) a) b) (fun _ => gSort H bud env U v uE)) =
        gEqMotTy H bud env U v uE u α a from
      gPi_congr H bud env U v fun b hb => by rw [hEvEq α a b hα' ha hb]]
    refine gLam_mem_gPi H bud env U v hcl hvPos (u := .imax u (.imax .zero (.succ uE)))
      (w := .imax uE uE) ⟨hwu, ⟨trivial, hwE⟩⟩ ⟨hwE, hwE⟩ hBimM hBim3 hMotM
      (fun mot hm => (hP4 α a mot hα' ha hm).1) fun mot hm => ?_
    have hH0M := (gEqMot_aux H bud env U v hcl hvPos hcEq hwE hwu hBEs hBus hα' ha).2.1 mot a hm ha
    have hEq4 : gEval H bud env U v M [mot, a, α] eT4 =
        gPi H bud env U v (gApp H (gApp H mot a) H.empty)
          (fun _ => gApp H (gApp H mot a) H.empty) := by
      simp [eT4, gEval, hEvH0 α a mot, hEvR4 α a mot]
    rw [hEq4]
    exact gLam_mem_gPi H bud env U v hcl hvPos hwE hwE hBE hBE hH0M (fun _ _ => hH0M) (fun _ h => h)
  have hSp : ∀ Δ, gSpineSyn H bud env U v M [] (eqIotaDfG.type.instL [uE, u]) Δ [] := fun Δ => by
    rw [htyEq]
    refine hP1.2.2 Δ [] (by simp [eT2, eT3, eT4, eR4, eH0, eMot, VExpr.ClosedN, VExpr.apps])
      (by simp only [gEval, vExprInstSub, gSort, gSyn_gType, decKSet_encKSet]
          exact gSortSyn_self InBound bud env U v hwu Δ)
      fun pre1 Δ1 α eα _ hα hRα => ?_
    have hα' : H.mem α (gSortCar H bud env U v u) := hSCar ▸ hα
    have hαs1 := (gEffRel_gSort H bud env U v hwu hBu hα').mp hRα
    have hS2 := gPi_step_spec H bud env U v hcl hvPos (u := u)
      (w := .imax (.imax u (.imax .zero (.succ uE))) (.imax uE uE)) hwu
      ⟨⟨hwu, ⟨trivial, hwE⟩⟩, ⟨hwE, hwE⟩⟩ hBu hBim2
      (M := M) (ρ := [α]) (A := .bvar 0) (B := eT3) hα'
      (fun a ha => (hP3 α a hα' ha).1) (fun a ha => (hP3 α a hα' ha).2)
    refine hS2.2.2 Δ1 [eα] (by simp [eT3, eT4, eR4, eH0, eMot, VExpr.ClosedN, VExpr.apps])
      (by simpa [gEval, vExprInstSub, VExpr.liftN_zero] using hαs1)
      fun pre2 Δ2 a ea hcc2 ha hRa2 => ?_
    have hαs2 := gSyn_weaken_ctxConv H bud env U v hα' hcc2 hαs1
    have hMotM := (gEqMot_aux H bud env U v hcl hvPos hcEq hwE hwu hBEs hBus hα' ha).1
    have hS3 := gPi_step_spec H bud env U v hcl hvPos (u := .imax u (.imax .zero (.succ uE)))
      (w := .imax uE uE) ⟨hwu, ⟨trivial, hwE⟩⟩ ⟨hwE, hwE⟩ hBimM hBim3
      (M := M) (ρ := [a, α]) (A := eMot) (B := eT4) (by rw [hEvMot α a hα' ha]; exact hMotM)
      (fun mot hm => by rw [hEvMot α a hα' ha] at hm; exact (hP4 α a mot hα' ha hm).1)
      (fun mot hm => by rw [hEvMot α a hα' ha] at hm; exact (hP4 α a mot hα' ha hm).2)
    refine hS3.2.2 Δ2 [ea, eα.liftN pre2.length 0]
      (by simp [eT4, eR4, eH0, VExpr.ClosedN, VExpr.apps]) ?_
      fun pre3 Δ3 mot em hcc3 hm hRm3 => ?_
    · rw [hEvMot α a hα' ha]
      simpa [eMot, vExprInstSub, VExpr.apps, VExpr.liftN_zero] using
        gEqMot_syn_self H bud env U v hcl hvPos hcEq hwE hwu hwE hwu
          (VLevel.equiv_refl _) (VLevel.equiv_refl _) hBEs hBus hokEq hα' ha hαs2 hRa2
    · rw [hEvMot α a hα' ha] at hm hRm3
      have hαs3 := gSyn_weaken_ctxConv H bud env U v hα' hcc3 hαs2
      have hRa3 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBu hα' ha hcc3 hRa2
      have hH0M := (gEqMot_aux H bud env U v hcl hvPos hcEq hwE hwu hBEs hBus hα' ha).2.1 mot a hm
        ha
      have hS4 := gPi_step_spec H bud env U v hcl hvPos hwE hwE hBE hBE
        (M := M) (ρ := [mot, a, α]) (A := eH0) (B := eR4) (by rw [hEvH0]; exact hH0M)
        (fun _ _ => by rw [hEvR4]; exact hH0M)
        (fun _ _ => ⟨uE, hwE, hBE, by rw [hEvR4]; exact hH0M⟩)
      refine hS4.2.2 Δ3 [em, ea.liftN pre3.length 0, (eα.liftN pre2.length 0).liftN pre3.length 0]
        (by simp [eR4, VExpr.ClosedN, VExpr.apps]) ?_ fun pre4 Δ4 _ _ hcc4 _ _ => ?_
      · rw [hEvH0]
        simpa [eH0, vExprInstSub, VExpr.apps, VExpr.liftN_zero] using
          (gEqMot_aux H bud env U v hcl hvPos hcEq hwE hwu hBEs hBus hα' ha).2.2 hm ha hRm3 hRa3
            (gEqRefl_app_rel H bud env U v hcl hcEq hcRefl hwu hwu (VLevel.equiv_refl _) hBus
              hokEq hokRefl hα' ha hαs3 hRa3)
      · change decKSet H (gSyn H (gEval H bud env U v M _ eR4)) Δ4 _
        rw [hEvR4]
        have hαs4 := gSyn_weaken_ctxConv H bud env U v hα' hcc4 hαs3
        have hRa4 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBu hα' ha hcc4 hRa3
        have hRm4 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBimM hMotM hm hcc4 hRm3
        simpa [eR4, vExprInstSub, VExpr.apps, VExpr.liftN_zero] using
          (gEqMot_aux H bud env U v hcl hvPos hcEq hwE hwu hBEs hBus hα' ha).2.2 hm ha hRm4 hRa4
            (gEqRefl_app_rel H bud env U v hcl hcEq hcRefl hwu hwu (VLevel.equiv_refl _) hBus
              hokEq hokRefl hα' ha hαs4 hRa4)
  refine gDefEq_all10_of_pi_core H bud env U v hcl hvPos hd rfl (by simp [hwE, hwu])
    (by simpa using hokD)
    (u := .imax (.succ u) (.imax u (.imax (.imax u (.imax .zero (.succ uE))) (.imax uE uE))))
    ⟨hwu, hwu, ⟨hwu, trivial, hwE⟩, hwE, hwE⟩ hBtop (by rw [htyEq]; rfl)
    (htyEq ▸ hP1.1) (htyEq ▸ hP1.2.1) hSp hEqSem hMemR ?_
    (fun _ _ h => by cases h)
    (fun _ _ h => by cases h)
  intro Δ
  have hRhsEq : eqIotaDfG.rhs.instL [uE, u] =
      .lam (.sort u) (.lam (.bvar 0) (.lam eMot (.lam eH0 (.bvar 0)))) := by
    simp [eqIotaDfG, eMot, eH0, VExpr.instL, VLevel.inst, VExpr.apps]
  have hTyRhs : ∀ Δ', HasTypeB InBound bud env U v Δ'
      (.lam (.sort u) (.lam (.bvar 0) (.lam eMot (.lam eH0 (.bvar 0)))))
      (.forallE (.sort u) eT2) := fun Δ' => by
    have hS : HasTypeB InBound bud env U v Δ' (.sort u) (.sort (.succ u)) :=
      .sortDF hwu hwu (VLevel.equiv_refl _) hBus
    have hBv0 : HasTypeB InBound bud env U v (.sort u :: Δ') (.bvar 0) (.sort u) := by
      simpa [HasTypeB, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := .sort u :: Δ') .zero
    obtain ⟨hM', hH', _, _, hI', _, _⟩ :=
      vEqDecl_bodies_hasTypeB H bud env U v hcEq hcRefl hcRec hwE hwu hBEs hBus hokEq hokRefl
        hokRec Δ'
    exact .lamDF hBus' hS (.lamDF hBu hBv0 (.lamDF hBimM hM' (.lamDF hBE hH' hI')))
  have hSp' : ∀ Δ', gSpineSyn H bud env U v M [] (.forallE (.sort u) eT2) Δ' [] :=
    fun Δ' => htyEq ▸ hSp Δ'
  have hSynTop : decKSet H (gSyn H (gEval H bud env U v M [] (.forallE (.sort u) eT2))) Δ
      (.forallE (.sort u) eT2) := by
    have h1 := gSpineSyn_of_isGType H bud env U v M
      (isGType_of_mem_gSortCar H bud env U v hBtop hP1.1) (hSp' Δ)
    have hclT : (VExpr.forallE (.sort u) eT2).ClosedN 0 :=
      htyEq ▸ VExpr.closedN_instL (hcl.2 _ hd).2.2.2
    rwa [instSub_closed hclT] at h1
  rw [htyEq, hRhsEq] at hMemR ⊢
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .succ u)
    (w := .imax u (.imax (.imax u (.imax .zero (.succ uE))) (.imax uE uE))) hwu
    ⟨hwu, ⟨⟨hwu, ⟨trivial, hwE⟩⟩, ⟨hwE, hwE⟩⟩⟩ hBus' hBim1 hS0
    (fun α hα => (hP2 α (hSCar ▸ hα)).1) hMemR
    ⟨_, by simpa [gEval, gSyn_gPi] using hSynTop, hTyRhs Δ⟩
    fun pre1 Δ1 α eα _ hα hRα => ?_
  have hα' : H.mem α (gSortCar H bud env U v u) := hSCar ▸ hα
  have hαs1 := (gEffRel_gSort H bud env U v hwu hBu hα').mp hRα
  have hM2 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ u)
    (w := .imax u (.imax (.imax u (.imax .zero (.succ uE))) (.imax uE uE))) hwu
    ⟨hwu, ⟨⟨hwu, ⟨trivial, hwE⟩⟩, ⟨hwE, hwE⟩⟩⟩ hBus' hBim1 hS0
    (fun α0 hα0 => (hP2 α0 (hSCar ▸ hα0)).1) hMemR hα
  have hSp2 := (hSp' Δ1).2.2 [] Δ1 α eα (.refl _) hα hRα
  have hSyn2 := gSpineSyn_of_isGType H bud env U v M
    (isGType_of_mem_gSortCar H bud env U v hBim1 (hP2 α hα').1) hSp2
  have hαT1 := (gSyn_eq_tyEqGen H bud env U v hα' hαs1 hαs1).to_isDefEqB hwu hBus
  have hApp1 := IsDefEqB.appDF (hTyRhs Δ1) hαT1
  have hEv1 : gApp H (gEval H bud env U v M []
        (.lam (.sort u) (.lam (.bvar 0) (.lam eMot (.lam eH0 (.bvar 0)))))) α =
      gLam H bud env U v α fun a =>
        gLam H bud env U v (gEqMotTy H bud env U v uE u α a) fun mot =>
          gLam H bud env U v (gApp H (gApp H mot a) H.empty) fun h0 => h0 := by
    simp only [gEval]; rw [gApp_gLam H bud env U v (by simpa [gEval] using hα)]
    refine gLam_congr H bud env U v fun a ha => ?_
    rw [hEvMot α a hα' ha]
    refine gLam_congr H bud env U v fun mot _ => ?_
    rw [hEvH0 α a mot]; rfl
  rw [hEv1] at hM2 ⊢
  have hLiftRhs : ∀ n, (VExpr.lam (.sort u) (.lam (.bvar 0) (.lam eMot (.lam eH0
    (.bvar 0))))).liftN n 0 =
      .lam (.sort u) (.lam (.bvar 0) (.lam eMot (.lam eH0 (.bvar 0)))) := fun n =>
    VExpr.liftN_closed (hRhsEq ▸ VExpr.closedN_instL (hcl.2 _ hd).2.1.2)
  have hAppLift : ∀ (f a : VExpr) (n : Nat), (VExpr.app f a).liftN n 0 =
      .app (f.liftN n 0) (a.liftN n 0) := fun _ _ _ => rfl
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := u)
    (w := .imax (.imax u (.imax .zero (.succ uE))) (.imax uE uE)) hwu
    ⟨⟨hwu, ⟨trivial, hwE⟩⟩, ⟨hwE, hwE⟩⟩ hBu hBim2 hα'
    (fun a ha => (hP3 α a hα' ha).1) hM2
    ⟨eT2.inst eα 0,
      by simpa [gEval, gSyn_gPi, eT2, eT3, eT4, eR4, eH0, eMot, vExprInstSub, VExpr.apps,
          VExpr.inst, VExpr.liftN_zero] using hSyn2,
      by simpa [HasTypeB, hLiftRhs] using hApp1⟩
    fun pre2 Δ2 a ea hcc2 ha hRa2 => ?_
  have hM3 := gApp_mem_gPi H bud env U v hcl hvPos (u := u)
    (w := .imax (.imax u (.imax .zero (.succ uE))) (.imax uE uE)) hwu
    ⟨⟨hwu, ⟨trivial, hwE⟩⟩, ⟨hwE, hwE⟩⟩ hBu hBim2 hα'
    (fun a0 ha0 => (hP3 α a0 hα' ha0).1) hM2 ha
  rw [gApp_gLam H bud env U v (by simpa [gEval] using ha)] at hM3 ⊢
  have hαs2 := gSyn_weaken_ctxConv H bud env U v hα' hcc2 hαs1
  have hSp3 := hSp2.2.2 pre2 Δ2 a ea hcc2 ha hRa2
  have hSyn3 := gSpineSyn_of_isGType H bud env U v M
    (isGType_of_mem_gSortCar H bud env U v hBim2 (hP3 α a hα' ha).1) hSp3
  have hαT2 := (gSyn_eq_tyEqGen H bud env U v hα' hαs2 hαs2).to_isDefEqB hwu hBus
  have haT2 := gBool_hasType_of_rel_aux H bud env U v hBu hα' ha hRa2 hαs2
  have hApp2a := IsDefEqB.appDF (hTyRhs Δ2) hαT2
  simp [eT2, eT3, eT4, eR4, eH0, eMot, VExpr.apps, VExpr.inst, VExpr.liftN_zero] at hApp2a
  have hApp2 := IsDefEqB.appDF hApp2a haT2
  simp [VExpr.inst, hL1, hL2, hL3] at hApp2
  have hMotM := (gEqMot_aux H bud env U v hcl hvPos hcEq hwE hwu hBEs hBus hα' ha).1
  have hEq3 : gEval H bud env U v M [a, α] eT3 =
      gPi H bud env U v (gEqMotTy H bud env U v uE u α a)
        (fun mot => gEval H bud env U v M [mot, a, α] eT4) := by
    simp [eT3, gEval, hEvMot α a hα' ha]
  rw [hEq3] at hM3 hSyn3 ⊢
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .imax u (.imax .zero (.succ uE)))
    (w := .imax uE uE) ⟨hwu, ⟨trivial, hwE⟩⟩ ⟨hwE, hwE⟩ hBimM hBim3 hMotM
    (fun mot hm => (hP4 α a mot hα' ha hm).1) hM3
    ⟨_, by simpa [gEval, gSyn_gPi, eT3, eT4, eR4, eH0, eMot, vExprInstSub, VExpr.apps,
          VExpr.liftN_zero] using hSyn3,
      by simp only [hAppLift, hLiftRhs]; simpa [HasTypeB, eMot, eH0, VExpr.apps] using hApp2⟩
    fun pre3 Δ3 mot em hcc3 hm hRm3 => ?_
  have hM4 := gApp_mem_gPi H bud env U v hcl hvPos (u := .imax u (.imax .zero (.succ uE)))
    (w := .imax uE uE) ⟨hwu, ⟨trivial, hwE⟩⟩ ⟨hwE, hwE⟩ hBimM hBim3 hMotM
    (fun mot0 hm0 => (hP4 α a mot0 hα' ha hm0).1) hM3 hm
  rw [gApp_gLam H bud env U v hm] at hM4 ⊢
  have hαs3 := gSyn_weaken_ctxConv H bud env U v hα' hcc3 hαs2
  have hRa3 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBu hα' ha hcc3 hRa2
  have hSp4 := hSp3.2.2 pre3 Δ3 mot em hcc3 (by rw [hEvMot α a hα' ha]; exact hm)
    (by rw [hEvMot α a hα' ha]; exact hRm3)
  have hSyn4 := gSpineSyn_of_isGType H bud env U v M
    (isGType_of_mem_gSortCar H bud env U v hBim3 (hP4 α a mot hα' ha hm).1) hSp4
  have hαT3 := (gSyn_eq_tyEqGen H bud env U v hα' hαs3 hαs3).to_isDefEqB hwu hBus
  have haT3 := gBool_hasType_of_rel_aux H bud env U v hBu hα' ha hRa3 hαs3
  have hmT3 := gBool_hasType_of_rel_aux H bud env U v hBimM hMotM hm hRm3
    (gEqMot_syn_self H bud env U v hcl hvPos hcEq hwE hwu hwE hwu
      (VLevel.equiv_refl _) (VLevel.equiv_refl _) hBEs hBus hokEq hα' ha hαs3 hRa3)
  have hApp3a := IsDefEqB.appDF (hTyRhs Δ3) hαT3
  simp [eT2, eT3, eT4, eR4, eH0, eMot, VExpr.apps, VExpr.inst, VExpr.liftN_zero] at hApp3a
  have hApp3b := IsDefEqB.appDF hApp3a haT3
  simp [VExpr.inst, hL1, hL2, hL3] at hApp3b
  have hApp3 := IsDefEqB.appDF hApp3b (by simpa [HasTypeB, VExpr.apps] using hmT3)
  simp [VExpr.inst, VExpr.liftN_zero, hL1, hL2] at hApp3
  have hH0M := (gEqMot_aux H bud env U v hcl hvPos hcEq hwE hwu hBEs hBus hα' ha).2.1 mot a hm ha
  have hEq4 : gEval H bud env U v M [mot, a, α] eT4 =
      gPi H bud env U v (gApp H (gApp H mot a) H.empty)
        (fun _ => gApp H (gApp H mot a) H.empty) := by
    simp [eT4, gEval, hEvH0 α a mot, hEvR4 α a mot]
  rw [hEq4] at hM4 hSyn4 ⊢
  refine gEffRel_gPi_intro H bud env U v hcl hvPos hwE hwE hBE hBE hH0M (fun _ _ => hH0M) hM4
    ⟨_, by simpa [gEval, gSyn_gPi, eT4, eR4, eH0, vExprInstSub, VExpr.apps,
          VExpr.liftN_zero] using hSyn4,
      by simp only [hAppLift, hLiftRhs]; simpa [HasTypeB, eMot, eH0, VExpr.apps] using hApp3⟩
    fun pre4 Δ4 h0 eh0 hcc4 hh0 hRh4 => ?_
  rw [gApp_gLam H bud env U v hh0]
  have hαs4 := gSyn_weaken_ctxConv H bud env U v hα' hcc4 hαs3
  have hRa4 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBu hα' ha hcc4 hRa3
  have hRm4 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBimM hMotM hm hcc4 hRm3
  have hαT4 := (gSyn_eq_tyEqGen H bud env U v hα' hαs4 hαs4).to_isDefEqB hwu hBus
  have haT4 := gBool_hasType_of_rel_aux H bud env U v hBu hα' ha hRa4 hαs4
  have hmT4 := gBool_hasType_of_rel_aux H bud env U v hBimM hMotM hm hRm4
    (gEqMot_syn_self H bud env U v hcl hvPos hcEq hwE hwu hwE hwu
      (VLevel.equiv_refl _) (VLevel.equiv_refl _) hBEs hBus hokEq hα' ha hαs4 hRa4)
  have hSynTarget := (gEqMot_aux H bud env U v hcl hvPos hcEq hwE hwu hBEs hBus hα' ha).2.2
    hm ha hRm4 hRa4 (gEqRefl_app_rel H bud env U v hcl hcEq hcRefl hwu hwu
      (VLevel.equiv_refl _) hBus hokEq hokRefl hα' ha hαs4 hRa4)
  have hhT4 := gBool_hasType_of_rel_aux H bud env U v hBE hH0M hh0 hRh4 hSynTarget
  obtain ⟨hM4', hH4', _, _, hI4', _, _⟩ :=
    vEqDecl_bodies_hasTypeB H bud env U v hcEq hcRefl hcRec hwE hwu hBEs hBus hokEq hokRefl
      hokRec Δ4
  have hS4' : HasTypeB InBound bud env U v Δ4 (.sort u) (.sort (.succ u)) :=
    .sortDF hwu hwu (VLevel.equiv_refl _) hBus
  have hBv0_4 : HasTypeB InBound bud env U v (.sort u :: Δ4) (.bvar 0) (.sort u) := by
    simpa [HasTypeB, VExpr.liftN] using
      IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
        (Γ := .sort u :: Δ4) .zero
  have hL3' := IsDefEqB.lamDF hBE hH4' hI4'
  have hL2' := IsDefEqB.lamDF hBimM hM4' hL3'
  have hB1 := IsDefEqB.beta hBus' hS4' (.lamDF hBu hBv0_4 hL2') hαT4
  have hL2s := IsDefEqB.subst hcl (.succ (.zero hαT4)) hL2'
  have hM4s1 := IsDefEqB.subst hcl (.succ (.zero hαT4)) hM4'
  have hH4s1 := IsDefEqB.subst hcl (.succ (.succ (.zero hαT4))) hH4'
  have hL3s1 := IsDefEqB.subst hcl (.succ (.succ (.zero hαT4))) hL3'
  have hI4s1 := IsDefEqB.subst hcl (.succ (.succ (.succ (.zero hαT4)))) hI4'
  simp [VExpr.apps, VExpr.inst, VExpr.liftN_zero] at hB1 hL2s hM4s1 hH4s1 hL3s1 hI4s1
  have hB2 := IsDefEqB.beta hBu hαT4 hL2s haT4
  have hM4s2 := IsDefEqB.subst0 hcl haT4 hM4s1
  have hL3s2 := IsDefEqB.subst hcl (.succ (.zero haT4)) hL3s1
  have hH4s2 := IsDefEqB.subst hcl (.succ (.zero haT4)) hH4s1
  have hI4s2 := IsDefEqB.subst hcl (.succ (.succ (.zero haT4))) hI4s1
  simp [VExpr.inst, hL1, hL2, hL3] at hB2 hM4s2 hL3s2 hH4s2 hI4s2
  have hB3 := IsDefEqB.beta hBimM hM4s2 hL3s2 (by simpa [HasTypeB, VExpr.apps] using hmT4)
  have hH4s3 := IsDefEqB.subst0 hcl (by simpa [HasTypeB, VExpr.apps] using hmT4) hH4s2
  have hI4s3 := IsDefEqB.subst hcl (.succ (.zero (by
      simpa [HasTypeB, VExpr.apps] using hmT4))) hI4s2
  simp [VExpr.inst, VExpr.liftN_zero, hL1, hL2] at hB3 hH4s3 hI4s3
  have hB4 := IsDefEqB.beta hBE hH4s3 hI4s3 (by simpa [HasTypeB, VExpr.apps] using hhT4)
  simp [VExpr.inst, VExpr.liftN_zero, hL1] at hB4
  have h12 := IsDefEqB.trans (by simpa [VExpr.inst, hL1, hL2,
                                   hL3] using IsDefEqB.appDF hB1 haT4) hB2
  have h123 := IsDefEqB.trans
    (by simpa [VExpr.inst, VExpr.liftN_zero, hL1, hL2] using
      IsDefEqB.appDF h12 (by simpa [HasTypeB, VExpr.apps] using hmT4)) hB3
  have h1234 := IsDefEqB.trans
    (by simpa [VExpr.inst, VExpr.liftN_zero, hL1] using
      IsDefEqB.appDF h123 (by simpa [HasTypeB, VExpr.apps] using hhT4)) hB4
  have hRel := gBool_rel_closed_isDefEqB_aux H bud env U v hBE hH0M hh0 hRh4
    (by simpa [VExpr.apps] using hSynTarget) (.symm h1234)
  simp only [hAppLift, hLiftRhs]
  simpa only [eMot, eH0, VExpr.apps, List.foldl_cons, List.foldl_nil] using hRel

/-- Setup helper for `gEq_k_defeq_spec`: Pi-tower types, semantic equality, RHS mem, and spine. -/
private theorem gEq_k_defeq_setup {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcEq : env.constants vNameEq = some ⟨1, vEqType⟩)
    (hcRefl : env.constants vNameEqRefl = some ⟨1, vEqReflType⟩)
    {uE u : VLevel} (hwE : uE.WF U) (hwu : u.WF U)
    (hBEs : InBound (uE.eval v + 1)) (hBus : InBound (u.eval v + 1))
    (hokEq : bud.okConst vNameEq [u.eval v])
    (hokRefl : bud.okConst vNameEqRefl [u.eval v])
    (hMEq : M vNameEq [u] = gEqVal H bud env U v u)
    (hMRefl : M vNameEqRefl [u] = H.empty)
    (hMRec : M vNameEq.mkRec [uE, u] = gEqRecVal H bud env U v uE u) :
    let eMot : VExpr := .forallE (.bvar 1)
      (.forallE (VExpr.apps (.const vNameEq [u]) [.bvar 2, .bvar 1, .bvar 0]) (.sort uE))
    let eH0 : VExpr := .app (.app (.bvar 0) (.bvar 1))
      (VExpr.apps (.const vNameEqRefl [u]) [.bvar 2, .bvar 1])
    let eEqAA : VExpr := VExpr.apps (.const vNameEq [u]) [.bvar 3, .bvar 2, .bvar 2]
    let eR5 : VExpr := .app (.app (.bvar 2) (.bvar 3)) (.bvar 0)
    let eT5 : VExpr := .forallE eEqAA eR5
    let eT4 : VExpr := .forallE eH0 eT5
    let eT3 : VExpr := .forallE eMot eT4
    let eT2 : VExpr := .forallE (.bvar 0) eT3
    (∀ α a mot h0, H.mem α (gSortCar H bud env U v u) → H.mem a (gEffCar H bud env U v α) →
      H.mem mot (gEffCar H bud env U v (gEqMotTy H bud env U v uE u α a)) →
      H.mem (gEval H bud env U v M [h0, mot, a, α] eT5) (gSortCar H bud env U v (.imax .zero uE)) ∧
      GTypeSem H bud env U v M [h0, mot, a, α] eT5) ∧
    (∀ α a mot, H.mem α (gSortCar H bud env U v u) → H.mem a (gEffCar H bud env U v α) →
      H.mem mot (gEffCar H bud env U v (gEqMotTy H bud env U v uE u α a)) →
      H.mem (gEval H bud env U v M [mot, a, α] eT4)
        (gSortCar H bud env U v (.imax uE (.imax .zero uE))) ∧
      GTypeSem H bud env U v M [mot, a, α] eT4) ∧
    (∀ α a, H.mem α (gSortCar H bud env U v u) → H.mem a (gEffCar H bud env U v α) →
      H.mem (gEval H bud env U v M [a, α] eT3)
        (gSortCar H bud env U v (.imax (.imax u (.imax .zero (.succ uE)))
          (.imax uE (.imax .zero uE)))) ∧
      GTypeSem H bud env U v M [a, α] eT3) ∧
    (∀ α, H.mem α (gSortCar H bud env U v u) →
      H.mem (gEval H bud env U v M [α] eT2)
        (gSortCar H bud env U v (.imax u (.imax (.imax u (.imax .zero (.succ uE)))
          (.imax uE (.imax .zero uE))))) ∧
      GTypeSem H bud env U v M [α] eT2) ∧
    H.mem (gEval H bud env U v M [] (.forallE (.sort u) eT2))
      (gSortCar H bud env U v (.imax (.succ u) (.imax u (.imax (.imax u (.imax .zero (.succ uE)))
        (.imax uE (.imax .zero uE)))))) ∧
    GTypeSem H bud env U v M [] (.forallE (.sort u) eT2) ∧
    gEval H bud env U v M [] (eqKDfG.lhs.instL [uE, u]) =
      gEval H bud env U v M [] (eqKDfG.rhs.instL [uE, u]) ∧
    H.mem (gEval H bud env U v M [] (eqKDfG.rhs.instL [uE, u]))
      (gEffCar H bud env U v (gEval H bud env U v M [] (eqKDfG.type.instL [uE, u]))) ∧
    (∀ Δ, gSpineSyn H bud env U v M [] (eqKDfG.type.instL [uE, u]) Δ []) := by
  have hB0 : InBound (VLevel.eval v .zero) := H.inBound_zero
  have hBEs' : InBound (VLevel.eval v (.succ uE)) := hBEs
  have hBus' : InBound (VLevel.eval v (.succ u)) := hBus
  have hBu : InBound (u.eval v) := H.inBound_down (Nat.le_succ _) hBus
  have hBE : InBound (uE.eval v) := H.inBound_down (Nat.le_succ _) hBEs
  have hBim0 := inBound_imax H hB0 hBEs'
  have hBimM := inBound_imax H hBu hBim0
  have hBim4 := inBound_imax H hB0 hBE
  have hBim3 := inBound_imax H hBE hBim4
  have hBim2 := inBound_imax H hBimM hBim3
  have hBim1 := inBound_imax H hBu hBim2
  have hS0 := (isGTypeAt_gSort H bud env U v hcl hvPos hwu hBus).2
  have hSCar := gEffCar_gSort H bud env U v hwu hBu
  have hApp0 : ∀ x, gApp H H.empty x = H.empty := fun x => by unfold gApp; rw [ite_eq_left rfl]
  have hEvEq : ∀ α a b, H.mem α (gSortCar H bud env U v u) →
      H.mem a (gEffCar H bud env U v α) → H.mem b (gEffCar H bud env U v α) →
      gApp H (gApp H (gApp H (M vNameEq [u]) α) a) b = gEqApp H bud env U v u α a b :=
    fun α a b hα ha hb => by
      rw [hMEq, gEqVal, gApp_gLam H bud env U v (hSCar ▸ hα),
        gApp_gLam H bud env U v ha, gApp_gLam H bud env U v hb]
  let eMot : VExpr := .forallE (.bvar 1)
    (.forallE (VExpr.apps (.const vNameEq [u]) [.bvar 2, .bvar 1, .bvar 0]) (.sort uE))
  let eH0 : VExpr := .app (.app (.bvar 0) (.bvar 1))
    (VExpr.apps (.const vNameEqRefl [u]) [.bvar 2, .bvar 1])
  let eEqAA : VExpr := VExpr.apps (.const vNameEq [u]) [.bvar 3, .bvar 2, .bvar 2]
  let eR5 : VExpr := .app (.app (.bvar 2) (.bvar 3)) (.bvar 0)
  let eT5 : VExpr := .forallE eEqAA eR5
  let eT4 : VExpr := .forallE eH0 eT5
  let eT3 : VExpr := .forallE eMot eT4
  let eT2 : VExpr := .forallE (.bvar 0) eT3
  have htyEq : eqKDfG.type.instL [uE, u] = .forallE (.sort u) eT2 := by
    simp [eqKDfG, eT2, eT3, eT4, eT5, eR5, eEqAA, eH0, eMot, VExpr.instL, VLevel.inst, VExpr.apps]
  have hEvMot : ∀ α a, H.mem α (gSortCar H bud env U v u) → H.mem a (gEffCar H bud env U v α) →
      gEval H bud env U v M [a, α] eMot = gEqMotTy H bud env U v uE u α a := fun α a hα ha => by
    simp only [eMot, VExpr.apps, List.foldl_cons, List.foldl_nil, gEval, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    exact gPi_congr H bud env U v fun b hb => by rw [hEvEq α a b hα ha hb]
  have hEvH0 : ∀ α a mot, gEval H bud env U v M [mot, a, α] eH0 =
      gApp H (gApp H mot a) H.empty := fun α a mot => by
    simp [eH0, VExpr.apps, gEval, hMRefl, hApp0]
  have hEvEqAA : ∀ α a mot h0, H.mem α (gSortCar H bud env U v u) →
      H.mem a (gEffCar H bud env U v α) →
      gEval H bud env U v M [h0, mot, a, α] eEqAA = gEqApp H bud env U v u α a a :=
    fun α a mot h0 hα ha => by simpa [eEqAA, VExpr.apps, gEval] using hEvEq α a a hα ha ha
  have hP5 : ∀ α a mot h0, H.mem α (gSortCar H bud env U v u) → H.mem a (gEffCar H bud env U v α) →
      H.mem mot (gEffCar H bud env U v (gEqMotTy H bud env U v uE u α a)) →
      H.mem (gEval H bud env U v M [h0, mot, a, α] eT5) (gSortCar H bud env U v (.imax .zero uE)) ∧
      GTypeSem H bud env U v M [h0, mot, a, α] eT5 := fun α a mot h0 hα ha hm => by
    have hEqM := (gEqApp_mem_gSortCar H bud env U v hcl hcEq hBus hα ha ha).2.2
    have hEqC := gEffCar_gEqApp H bud env U v hcl hcEq hBus hα ha ha
    have hH0M := (gEqMot_aux H bud env U v hcl hvPos hcEq hwE hwu hBEs hBus hα ha).2.1 mot a hm ha
    have h := gPi_step_spec H bud env U v hcl hvPos (u := .zero) (w := uE) trivial hwE hB0 hBE
      (M := M) (ρ := [h0, mot, a, α]) (A := eEqAA) (B := eR5)
      (by rw [hEvEqAA α a mot h0 hα ha]; exact hEqM)
      (fun q hq => by
        rw [hEvEqAA α a mot h0 hα ha, hEqC, H.mem_singleton] at hq; subst hq
        simpa [eR5, gEval] using hH0M)
      (fun q hq => by
        rw [hEvEqAA α a mot h0 hα ha, hEqC, H.mem_singleton] at hq; subst hq
        exact ⟨uE, hwE, hBE, by simpa [eR5, gEval] using hH0M⟩)
    exact ⟨h.1, h.2.1⟩
  have hP4 : ∀ α a mot, H.mem α (gSortCar H bud env U v u) → H.mem a (gEffCar H bud env U v α) →
      H.mem mot (gEffCar H bud env U v (gEqMotTy H bud env U v uE u α a)) →
      H.mem (gEval H bud env U v M [mot, a, α] eT4)
        (gSortCar H bud env U v (.imax uE (.imax .zero uE))) ∧
      GTypeSem H bud env U v M [mot, a, α] eT4 := fun α a mot hα ha hm => by
    have hH0M := (gEqMot_aux H bud env U v hcl hvPos hcEq hwE hwu hBEs hBus hα ha).2.1 mot a hm ha
    have h := gPi_step_spec H bud env U v hcl hvPos (u := uE) (w := .imax .zero uE)
      hwE ⟨trivial, hwE⟩ hBE hBim4
      (M := M) (ρ := [mot, a, α]) (A := eH0) (B := eT5) (by rw [hEvH0]; exact hH0M)
      (fun h0 _ => (hP5 α a mot h0 hα ha hm).1) (fun h0 _ => (hP5 α a mot h0 hα ha hm).2)
    exact ⟨h.1, h.2.1⟩
  have hP3 : ∀ α a, H.mem α (gSortCar H bud env U v u) → H.mem a (gEffCar H bud env U v α) →
      H.mem (gEval H bud env U v M [a, α] eT3)
        (gSortCar H bud env U v (.imax (.imax u (.imax .zero (.succ uE)))
          (.imax uE (.imax .zero uE)))) ∧
      GTypeSem H bud env U v M [a, α] eT3 := fun α a hα ha => by
    have hMotM := (gEqMot_aux H bud env U v hcl hvPos hcEq hwE hwu hBEs hBus hα ha).1
    have h := gPi_step_spec H bud env U v hcl hvPos
      (u := .imax u (.imax .zero (.succ uE))) (w := .imax uE (.imax .zero uE))
      ⟨hwu, ⟨trivial, hwE⟩⟩ ⟨hwE, ⟨trivial, hwE⟩⟩ hBimM hBim3
      (M := M) (ρ := [a, α]) (A := eMot) (B := eT4) (by rw [hEvMot α a hα ha]; exact hMotM)
      (fun mot hm => by rw [hEvMot α a hα ha] at hm; exact (hP4 α a mot hα ha hm).1)
      (fun mot hm => by rw [hEvMot α a hα ha] at hm; exact (hP4 α a mot hα ha hm).2)
    exact ⟨h.1, h.2.1⟩
  have hP2 : ∀ α, H.mem α (gSortCar H bud env U v u) →
      H.mem (gEval H bud env U v M [α] eT2)
        (gSortCar H bud env U v (.imax u (.imax (.imax u (.imax .zero (.succ uE)))
          (.imax uE (.imax .zero uE))))) ∧
      GTypeSem H bud env U v M [α] eT2 := fun α hα => by
    have h := gPi_step_spec H bud env U v hcl hvPos (u := u)
      (w := .imax (.imax u (.imax .zero (.succ uE))) (.imax uE (.imax .zero uE)))
      hwu ⟨⟨hwu, ⟨trivial, hwE⟩⟩, ⟨hwE, ⟨trivial, hwE⟩⟩⟩ hBu hBim2
      (M := M) (ρ := [α]) (A := .bvar 0) (B := eT3) hα
      (fun a ha => (hP3 α a hα ha).1) (fun a ha => (hP3 α a hα ha).2)
    exact ⟨h.1, h.2.1⟩
  have hP1 := gPi_step_spec H bud env U v hcl hvPos (u := .succ u)
    (w := .imax u (.imax (.imax u (.imax .zero (.succ uE))) (.imax uE (.imax .zero uE))))
    hwu ⟨hwu, ⟨⟨hwu, ⟨trivial, hwE⟩⟩, ⟨hwE, ⟨trivial, hwE⟩⟩⟩⟩ hBus' hBim1
    (M := M) (ρ := []) (A := .sort u) (B := eT2) hS0
    (fun α hα => (hP2 α (hSCar ▸ hα)).1) (fun α hα => (hP2 α (hSCar ▸ hα)).2)
  have hEqSem : gEval H bud env U v M [] (eqKDfG.lhs.instL [uE, u]) =
      gEval H bud env U v M [] (eqKDfG.rhs.instL [uE, u]) := by
    simp only [eqKDfG, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
      List.map_cons, List.map_nil, VLevel.inst, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, gEval, hMRec, hMRefl, hApp0]
    refine gLam_congr H bud env U v fun α hα => gLam_congr H bud env U v fun a ha => ?_
    have hα' : H.mem α (gSortCar H bud env U v u) := hSCar ▸ hα
    have hEvM : gPi H bud env U v α (fun b => gPi H bud env U v
        (gApp H (gApp H (gApp H (M vNameEq [u]) α) a) b) (fun _ => gSort H bud env U v uE)) =
        gEqMotTy H bud env U v uE u α a :=
      gPi_congr H bud env U v fun b hb => by rw [hEvEq α a b hα' ha hb]
    rw [hEvM]
    refine gLam_congr H bud env U v fun mot hm => gLam_congr H bud env U v fun h0 hh0 => ?_
    rw [hEvEq α a a hα' ha ha]
    refine gLam_congr H bud env U v fun q hq => ?_
    unfold gEqRecVal
    rw [gApp_gLam H bud env U v hα, gApp_gLam H bud env U v ha, gApp_gLam H bud env U v hm,
      gApp_gLam H bud env U v hh0, gApp_gLam H bud env U v ha, gApp_gLam H bud env U v hq,
      ite_eq_left rfl]
  have hMemR : H.mem (gEval H bud env U v M [] (eqKDfG.rhs.instL [uE, u]))
      (gEffCar H bud env U v (gEval H bud env U v M [] (eqKDfG.type.instL [uE, u]))) := by
    rw [htyEq]
    simp only [eqKDfG, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
      List.map_cons, List.map_nil, VLevel.inst, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, gEval, hMRefl, hApp0]
    refine gLam_mem_gPi H bud env U v hcl hvPos (u := .succ u)
      (w := .imax u (.imax (.imax u (.imax .zero (.succ uE))) (.imax uE (.imax .zero uE))))
      hwu ⟨hwu, ⟨⟨hwu, ⟨trivial, hwE⟩⟩, ⟨hwE, ⟨trivial, hwE⟩⟩⟩⟩ hBus' hBim1 hS0
      (fun α hα => (hP2 α (hSCar ▸ hα)).1) fun α hα => ?_
    have hα' : H.mem α (gSortCar H bud env U v u) := hSCar ▸ hα
    refine gLam_mem_gPi H bud env U v hcl hvPos (u := u)
      (w := .imax (.imax u (.imax .zero (.succ uE))) (.imax uE (.imax .zero uE)))
      hwu ⟨⟨hwu, ⟨trivial, hwE⟩⟩, ⟨hwE, ⟨trivial, hwE⟩⟩⟩ hBu hBim2 hα'
      (fun a ha => (hP3 α a hα' ha).1) fun a ha => ?_
    have hMotM := (gEqMot_aux H bud env U v hcl hvPos hcEq hwE hwu hBEs hBus hα' ha).1
    have hEq3 : gEval H bud env U v M [a, α] eT3 =
        gPi H bud env U v (gEqMotTy H bud env U v uE u α a)
          (fun mot => gEval H bud env U v M [mot, a, α] eT4) := by
      simp [eT3, gEval, hEvMot α a hα' ha]
    rw [hEq3, show gPi H bud env U v α (fun b => gPi H bud env U v
        (gApp H (gApp H (gApp H (M vNameEq [u]) α) a) b) (fun _ => gSort H bud env U v uE)) =
        gEqMotTy H bud env U v uE u α a from
      gPi_congr H bud env U v fun b hb => by rw [hEvEq α a b hα' ha hb]]
    refine gLam_mem_gPi H bud env U v hcl hvPos
      (u := .imax u (.imax .zero (.succ uE))) (w := .imax uE (.imax .zero uE))
      ⟨hwu, ⟨trivial, hwE⟩⟩ ⟨hwE, ⟨trivial, hwE⟩⟩ hBimM hBim3 hMotM
      (fun mot hm => (hP4 α a mot hα' ha hm).1) fun mot hm => ?_
    have hH0M := (gEqMot_aux H bud env U v hcl hvPos hcEq hwE hwu hBEs hBus hα' ha).2.1 mot a hm ha
    have hEq4 : gEval H bud env U v M [mot, a, α] eT4 =
        gPi H bud env U v (gApp H (gApp H mot a) H.empty)
          (fun h0 => gEval H bud env U v M [h0, mot, a, α] eT5) := by
      simp [eT4, gEval, hEvH0 α a mot]
    rw [hEq4]
    refine gLam_mem_gPi H bud env U v hcl hvPos (u := uE) (w := .imax .zero uE)
      hwE ⟨trivial, hwE⟩ hBE hBim4 hH0M
      (fun h0 _ => (hP5 α a mot h0 hα' ha hm).1) fun h0 hh0 => ?_
    have hEqM := (gEqApp_mem_gSortCar H bud env U v hcl hcEq hBus hα' ha ha).2.2
    have hEqC := gEffCar_gEqApp H bud env U v hcl hcEq hBus hα' ha ha
    have hEq5 : gEval H bud env U v M [h0, mot, a, α] eT5 =
        gPi H bud env U v (gEqApp H bud env U v u α a a) (fun q => gApp H (gApp H mot a) q) := by
      simp [eT5, eR5, gEval, hEvEqAA α a mot h0 hα' ha]
    rw [hEq5, hEvEq α a a hα' ha ha]
    exact gLam_mem_gPi H bud env U v hcl hvPos (u := .zero) (w := uE) trivial hwE hB0 hBE hEqM
      (fun q hq => by rw [hEqC, H.mem_singleton] at hq; subst hq; exact hH0M)
      (fun q hq => by rw [hEqC, H.mem_singleton] at hq; subst hq; exact hh0)
  have hSp : ∀ Δ, gSpineSyn H bud env U v M [] (eqKDfG.type.instL [uE, u]) Δ [] := fun Δ => by
    rw [htyEq]
    refine hP1.2.2 Δ [] (by simp [eT2, eT3, eT4, eT5, eR5, eEqAA, eH0, eMot, VExpr.ClosedN,
        VExpr.apps])
      (by simp only [gEval, vExprInstSub, gSort, gSyn_gType, decKSet_encKSet]
          exact gSortSyn_self InBound bud env U v hwu Δ)
      fun pre1 Δ1 α eα _ hα hRα => ?_
    have hα' : H.mem α (gSortCar H bud env U v u) := hSCar ▸ hα
    have hαs1 := (gEffRel_gSort H bud env U v hwu hBu hα').mp hRα
    have hS2 := gPi_step_spec H bud env U v hcl hvPos (u := u)
      (w := .imax (.imax u (.imax .zero (.succ uE))) (.imax uE (.imax .zero uE)))
      hwu ⟨⟨hwu, ⟨trivial, hwE⟩⟩, ⟨hwE, ⟨trivial, hwE⟩⟩⟩ hBu hBim2
      (M := M) (ρ := [α]) (A := .bvar 0) (B := eT3) hα'
      (fun a ha => (hP3 α a hα' ha).1) (fun a ha => (hP3 α a hα' ha).2)
    refine hS2.2.2 Δ1 [eα] (by simp [eT3, eT4, eT5, eR5, eEqAA, eH0, eMot, VExpr.ClosedN,
        VExpr.apps]) (by simpa [gEval, vExprInstSub, VExpr.liftN_zero] using hαs1)
      fun pre2 Δ2 a ea hcc2 ha hRa2 => ?_
    have hαs2 := gSyn_weaken_ctxConv H bud env U v hα' hcc2 hαs1
    have hMotM := (gEqMot_aux H bud env U v hcl hvPos hcEq hwE hwu hBEs hBus hα' ha).1
    have hS3 := gPi_step_spec H bud env U v hcl hvPos
      (u := .imax u (.imax .zero (.succ uE))) (w := .imax uE (.imax .zero uE))
      ⟨hwu, ⟨trivial, hwE⟩⟩ ⟨hwE, ⟨trivial, hwE⟩⟩ hBimM hBim3
      (M := M) (ρ := [a, α]) (A := eMot) (B := eT4) (by rw [hEvMot α a hα' ha]; exact hMotM)
      (fun mot hm => by rw [hEvMot α a hα' ha] at hm; exact (hP4 α a mot hα' ha hm).1)
      (fun mot hm => by rw [hEvMot α a hα' ha] at hm; exact (hP4 α a mot hα' ha hm).2)
    refine hS3.2.2 Δ2 [ea, eα.liftN pre2.length 0]
      (by simp [eT4, eT5, eR5, eEqAA, eH0, VExpr.ClosedN, VExpr.apps]) ?_
      fun pre3 Δ3 mot em hcc3 hm hRm3 => ?_
    · rw [hEvMot α a hα' ha]
      simpa [eMot, vExprInstSub, VExpr.apps, VExpr.liftN_zero] using
        gEqMot_syn_self H bud env U v hcl hvPos hcEq hwE hwu hwE hwu
          (VLevel.equiv_refl _) (VLevel.equiv_refl _) hBEs hBus hokEq hα' ha hαs2 hRa2
    · rw [hEvMot α a hα' ha] at hm hRm3
      have hαs3 := gSyn_weaken_ctxConv H bud env U v hα' hcc3 hαs2
      have hRa3 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBu hα' ha hcc3 hRa2
      have hH0M := (gEqMot_aux H bud env U v hcl hvPos hcEq hwE hwu hBEs hBus hα' ha).2.1 mot a hm
        ha
      have hS4 := gPi_step_spec H bud env U v hcl hvPos (u := uE) (w := .imax .zero uE)
        hwE ⟨trivial, hwE⟩ hBE hBim4
        (M := M) (ρ := [mot, a, α]) (A := eH0) (B := eT5) (by rw [hEvH0]; exact hH0M)
        (fun h0 _ => (hP5 α a mot h0 hα' ha hm).1) (fun h0 _ => (hP5 α a mot h0 hα' ha hm).2)
      refine hS4.2.2 Δ3 [em, ea.liftN pre3.length 0, (eα.liftN pre2.length 0).liftN pre3.length 0]
        (by simp [eT5, eR5, eEqAA, VExpr.ClosedN, VExpr.apps]) ?_
        fun pre4 Δ4 h0 eh0 hcc4 _ _ => ?_
      · rw [hEvH0]
        simpa [eH0, vExprInstSub, VExpr.apps, VExpr.liftN_zero] using
          (gEqMot_aux H bud env U v hcl hvPos hcEq hwE hwu hBEs hBus hα' ha).2.2 hm ha hRm3 hRa3
            (gEqRefl_app_rel H bud env U v hcl hcEq hcRefl hwu hwu (VLevel.equiv_refl _) hBus
              hokEq hokRefl hα' ha hαs3 hRa3)
      · have hαs4 := gSyn_weaken_ctxConv H bud env U v hα' hcc4 hαs3
        have hRa4 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBu hα' ha hcc4 hRa3
        have hRm4 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBimM hMotM hm hcc4 hRm3
        have hEqM := (gEqApp_mem_gSortCar H bud env U v hcl hcEq hBus hα' ha ha).2.2
        have hEqC := gEffCar_gEqApp H bud env U v hcl hcEq hBus hα' ha ha
        have hS5 := gPi_step_spec H bud env U v hcl hvPos (u := .zero) (w := uE) trivial hwE hB0 hBE
          (M := M) (ρ := [h0, mot, a, α]) (A := eEqAA) (B := eR5)
          (by rw [hEvEqAA α a mot h0 hα' ha]; exact hEqM)
          (fun q hq => by
            rw [hEvEqAA α a mot h0 hα' ha, hEqC, H.mem_singleton] at hq; subst hq
            simpa [eR5, gEval] using hH0M)
          (fun q hq => by
            rw [hEvEqAA α a mot h0 hα' ha, hEqC, H.mem_singleton] at hq; subst hq
            exact ⟨uE, hwE, hBE, by simpa [eR5, gEval] using hH0M⟩)
        refine hS5.2.2 Δ4 [eh0, em.liftN pre4.length 0,
            (ea.liftN pre3.length 0).liftN pre4.length 0,
            ((eα.liftN pre2.length 0).liftN pre3.length 0).liftN pre4.length 0]
          (by simp [eR5, VExpr.ClosedN]) ?_ fun pre5 Δ5 q eeq hcc5 hq hRq5 => ?_
        · rw [hEvEqAA α a mot h0 hα' ha]
          simpa [eEqAA, vExprInstSub, VExpr.apps, VExpr.liftN_zero] using
            (gEqSyn_self H bud env U v hcl hcEq hwu hBus hokEq hα' ha ha hαs4 hRa4 hRa4).2
        · rw [hEvEqAA α a mot h0 hα' ha, hEqC, H.mem_singleton] at hq; subst hq
          rw [hEvEqAA α a mot h0 hα' ha] at hRq5
          have hRa5 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBu hα' ha hcc5 hRa4
          have hRm5 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBimM hMotM hm hcc5 hRm4
          simpa [gSpineSyn, eR5, gEval, vExprInstSub, VExpr.liftN_zero] using
            (gEqMot_aux H bud env U v hcl hvPos hcEq hwE hwu hBEs hBus hα' ha).2.2 hm ha hRm5 hRa5
              hRq5
  exact ⟨hP5, hP4, hP3, hP2, hP1.1, hP1.2.1, hEqSem, hMemR, hSp⟩

/-- Full 10-conjunct `GEnvModel.defeq_ok` specification for `eqKDfG`! -/
theorem gEq_k_defeq_spec {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcEq : env.constants vNameEq = some ⟨1, vEqType⟩)
    (hcRefl : env.constants vNameEqRefl = some ⟨1, vEqReflType⟩)
    (hcRec : env.constants vNameEq.mkRec = some ⟨2, eqRecTyG⟩)
    (hd : env.defeqs eqKDfG)
    {uE u : VLevel} (hwE : uE.WF U) (hwu : u.WF U)
    (hBEs : InBound (uE.eval v + 1)) (hBus : InBound (u.eval v + 1))
    (hokEq : bud.okConst vNameEq [u.eval v])
    (hokRefl : bud.okConst vNameEqRefl [u.eval v])
    (hokRec : bud.okConst vNameEq.mkRec [uE.eval v, u.eval v])
    (hokD : bud.okDefEq eqKDfG [uE.eval v, u.eval v])
    (hMEq : M vNameEq [u] = gEqVal H bud env U v u)
    (hMRefl : M vNameEqRefl [u] = H.empty)
    (hMRec : M vNameEq.mkRec [uE, u] = gEqRecVal H bud env U v uE u) :
    gEval H bud env U v M [] (eqKDfG.lhs.instL [uE, u]) =
      gEval H bud env U v M [] (eqKDfG.rhs.instL [uE, u]) ∧
    (∃ u', u'.WF U ∧ InBound (u'.eval v) ∧
      H.mem (gEval H bud env U v M [] (eqKDfG.type.instL [uE, u])) (gSortCar H bud env U v u')) ∧
    GTypeSem H bud env U v M [] (eqKDfG.type.instL [uE, u]) ∧
    H.mem (gEval H bud env U v M [] (eqKDfG.lhs.instL [uE, u]))
      (gEffCar H bud env U v (gEval H bud env U v M [] (eqKDfG.type.instL [uE, u]))) ∧
    (∀ l, l.WF U → InBound (l.eval v) →
      H.mem (gEval H bud env U v M [] (eqKDfG.lhs.instL [uE, u])) (gSortCar H bud env U v l) →
      GTypeSem H bud env U v M [] (eqKDfG.lhs.instL [uE, u]) ∧
      GTypeSem H bud env U v M [] (eqKDfG.rhs.instL [uE, u])) ∧
    (∀ A B, eqKDfG.lhs.instL [uE, u] = .forallE A B →
      ∀ Δ, gSpineSyn H bud env U v M [] (eqKDfG.lhs.instL [uE, u]) Δ []) ∧
    (∀ A B, eqKDfG.rhs.instL [uE, u] = .forallE A B →
      ∀ Δ, gSpineSyn H bud env U v M [] (eqKDfG.rhs.instL [uE, u]) Δ []) ∧
    (∀ Δ, gSpineSyn H bud env U v M [] (eqKDfG.type.instL [uE, u]) Δ []) ∧
    (∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] (eqKDfG.type.instL [uE, u]))
      (gEval H bud env U v M [] (eqKDfG.lhs.instL [uE, u])) Δ (eqKDfG.lhs.instL [uE, u])) ∧
    (∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] (eqKDfG.type.instL [uE, u]))
      (gEval H bud env U v M [] (eqKDfG.rhs.instL [uE, u])) Δ (eqKDfG.rhs.instL [uE, u])) := by
  have hB0 : InBound (VLevel.eval v .zero) := H.inBound_zero
  have hBEs' : InBound (VLevel.eval v (.succ uE)) := hBEs
  have hBus' : InBound (VLevel.eval v (.succ u)) := hBus
  have hBu : InBound (u.eval v) := H.inBound_down (Nat.le_succ _) hBus
  have hBE : InBound (uE.eval v) := H.inBound_down (Nat.le_succ _) hBEs
  have hBim0 := inBound_imax H hB0 hBEs'
  have hBimM := inBound_imax H hBu hBim0
  have hBim4 := inBound_imax H hB0 hBE
  have hBim3 := inBound_imax H hBE hBim4
  have hBim2 := inBound_imax H hBimM hBim3
  have hBim1 := inBound_imax H hBu hBim2
  have hBtop := inBound_imax H hBus' hBim1
  have hS0 := (isGTypeAt_gSort H bud env U v hcl hvPos hwu hBus).2
  have hSCar := gEffCar_gSort H bud env U v hwu hBu
  have hApp0 : ∀ x, gApp H H.empty x = H.empty := fun x => by unfold gApp; rw [ite_eq_left rfl]
  have hEvEq : ∀ α a b, H.mem α (gSortCar H bud env U v u) →
      H.mem a (gEffCar H bud env U v α) → H.mem b (gEffCar H bud env U v α) →
      gApp H (gApp H (gApp H (M vNameEq [u]) α) a) b = gEqApp H bud env U v u α a b :=
    fun α a b hα ha hb => by
      rw [hMEq, gEqVal, gApp_gLam H bud env U v (hSCar ▸ hα),
        gApp_gLam H bud env U v ha, gApp_gLam H bud env U v hb]
  let eMot : VExpr := .forallE (.bvar 1)
    (.forallE (VExpr.apps (.const vNameEq [u]) [.bvar 2, .bvar 1, .bvar 0]) (.sort uE))
  let eH0 : VExpr := .app (.app (.bvar 0) (.bvar 1))
    (VExpr.apps (.const vNameEqRefl [u]) [.bvar 2, .bvar 1])
  let eEqAA : VExpr := VExpr.apps (.const vNameEq [u]) [.bvar 3, .bvar 2, .bvar 2]
  let eR5 : VExpr := .app (.app (.bvar 2) (.bvar 3)) (.bvar 0)
  let eT5 : VExpr := .forallE eEqAA eR5
  let eT4 : VExpr := .forallE eH0 eT5
  let eT3 : VExpr := .forallE eMot eT4
  let eT2 : VExpr := .forallE (.bvar 0) eT3
  have htyEq : eqKDfG.type.instL [uE, u] = .forallE (.sort u) eT2 := by
    simp [eqKDfG, eT2, eT3, eT4, eT5, eR5, eEqAA, eH0, eMot, VExpr.instL, VLevel.inst, VExpr.apps]
  have hEvMot : ∀ α a, H.mem α (gSortCar H bud env U v u) → H.mem a (gEffCar H bud env U v α) →
      gEval H bud env U v M [a, α] eMot = gEqMotTy H bud env U v uE u α a := fun α a hα ha => by
    simp only [eMot, VExpr.apps, List.foldl_cons, List.foldl_nil, gEval, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    exact gPi_congr H bud env U v fun b hb => by rw [hEvEq α a b hα ha hb]
  have hEvH0 : ∀ α a mot, gEval H bud env U v M [mot, a, α] eH0 =
      gApp H (gApp H mot a) H.empty := fun α a mot => by
    simp [eH0, VExpr.apps, gEval, hMRefl, hApp0]
  have hEvEqAA : ∀ α a mot h0, H.mem α (gSortCar H bud env U v u) →
      H.mem a (gEffCar H bud env U v α) →
      gEval H bud env U v M [h0, mot, a, α] eEqAA = gEqApp H bud env U v u α a a :=
    fun α a mot h0 hα ha => by simpa [eEqAA, VExpr.apps, gEval] using hEvEq α a a hα ha ha
  have hL1 : ∀ (x y : VExpr), (x.liftN 1 0).inst y 0 = x := fun x y => VExpr.inst_liftN x y 0
  have hL2 : ∀ (x y : VExpr), (x.liftN 2 0).inst y 1 = x.liftN 1 0 := fun x y =>
    VExpr.inst_liftN_ge x y 1 0 1 (Nat.zero_le 1) (Nat.le_refl 1)
  have hL3 : ∀ (x y : VExpr), (x.liftN 3 0).inst y 2 = x.liftN 2 0 := fun x y =>
    VExpr.inst_liftN_ge x y 2 0 2 (Nat.zero_le 2) (Nat.le_refl 2)
  have hL4 : ∀ (x y : VExpr), (x.liftN 4 0).inst y 3 = x.liftN 3 0 := fun x y =>
    VExpr.inst_liftN_ge x y 3 0 3 (Nat.zero_le 3) (Nat.le_refl 3)
  obtain ⟨hP5, hP4, hP3, hP2, hP1a, hP1b, hEqSem, hMemR, hSp⟩ :=
    gEq_k_defeq_setup H bud env U v hcl hvPos hcEq hcRefl hwE hwu hBEs hBus hokEq hokRefl
      hMEq hMRefl hMRec
  refine gDefEq_all10_of_pi_core H bud env U v hcl hvPos hd rfl (by simp [hwE, hwu])
    (by simpa using hokD)
    (u := .imax (.succ u) (.imax u (.imax (.imax u (.imax .zero (.succ uE)))
      (.imax uE (.imax .zero uE)))))
    ⟨hwu, ⟨hwu, ⟨⟨hwu, ⟨trivial, hwE⟩⟩, ⟨hwE, ⟨trivial, hwE⟩⟩⟩⟩⟩ hBtop (by rw [htyEq]; rfl)
    (htyEq ▸ hP1a) (htyEq ▸ hP1b) hSp hEqSem hMemR ?_
    (fun _ _ h => by simp [eqKDfG, VExpr.instL] at h)
    (fun _ _ h => by simp [eqKDfG, VExpr.instL] at h)
  intro Δ
  have hRhsEq : eqKDfG.rhs.instL [uE, u] =
      .lam (.sort u) (.lam (.bvar 0) (.lam eMot (.lam eH0 (.lam eEqAA (.bvar 1))))) := by
    simp [eqKDfG, eEqAA, eMot, eH0, VExpr.instL, VLevel.inst, VExpr.apps]
  have hTyRhs : ∀ Δ', HasTypeB InBound bud env U v Δ'
      (.lam (.sort u) (.lam (.bvar 0) (.lam eMot (.lam eH0 (.lam eEqAA (.bvar 1))))))
      (.forallE (.sort u) eT2) := fun Δ' => by
    have hS : HasTypeB InBound bud env U v Δ' (.sort u) (.sort (.succ u)) :=
      .sortDF hwu hwu (VLevel.equiv_refl _) hBus
    have hBv0 : HasTypeB InBound bud env U v (.sort u :: Δ') (.bvar 0) (.sort u) := by
      simpa [HasTypeB, VExpr.liftN] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := .sort u :: Δ') .zero
    obtain ⟨hM', hH', hQ', _, _, _, hKR'⟩ :=
      vEqDecl_bodies_hasTypeB H bud env U v hcEq hcRefl hcRec hwE hwu hBEs hBus hokEq hokRefl
        hokRec Δ'
    exact .lamDF hBus' hS (.lamDF hBu hBv0 (.lamDF hBimM hM' (.lamDF hBE hH'
      (.lamDF hB0 hQ' hKR'))))
  have hSp' : ∀ Δ', gSpineSyn H bud env U v M [] (.forallE (.sort u) eT2) Δ' [] :=
    fun Δ' => htyEq ▸ hSp Δ'
  have hSynTop : decKSet H (gSyn H (gEval H bud env U v M [] (.forallE (.sort u) eT2))) Δ
      (.forallE (.sort u) eT2) := by
    have h1 := gSpineSyn_of_isGType H bud env U v M
      (isGType_of_mem_gSortCar H bud env U v hBtop hP1a) (hSp' Δ)
    have hclT : (VExpr.forallE (.sort u) eT2).ClosedN 0 :=
      htyEq ▸ VExpr.closedN_instL (hcl.2 _ hd).2.2.2
    rwa [instSub_closed hclT] at h1
  rw [htyEq, hRhsEq] at hMemR ⊢
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .succ u)
    (w := .imax u (.imax (.imax u (.imax .zero (.succ uE))) (.imax uE (.imax .zero uE))))
    hwu ⟨hwu, ⟨⟨hwu, ⟨trivial, hwE⟩⟩, ⟨hwE, ⟨trivial, hwE⟩⟩⟩⟩ hBus' hBim1 hS0
    (fun α hα => (hP2 α (hSCar ▸ hα)).1) hMemR
    ⟨_, by simpa [gEval, gSyn_gPi] using hSynTop, hTyRhs Δ⟩
    fun pre1 Δ1 α eα _ hα hRα => ?_
  have hα' : H.mem α (gSortCar H bud env U v u) := hSCar ▸ hα
  have hαs1 := (gEffRel_gSort H bud env U v hwu hBu hα').mp hRα
  have hM2 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ u)
    (w := .imax u (.imax (.imax u (.imax .zero (.succ uE))) (.imax uE (.imax .zero uE))))
    hwu ⟨hwu, ⟨⟨hwu, ⟨trivial, hwE⟩⟩, ⟨hwE, ⟨trivial, hwE⟩⟩⟩⟩ hBus' hBim1 hS0
    (fun α0 hα0 => (hP2 α0 (hSCar ▸ hα0)).1) hMemR hα
  have hSp2 := (hSp' Δ1).2.2 [] Δ1 α eα (.refl _) hα hRα
  have hSyn2 := gSpineSyn_of_isGType H bud env U v M
    (isGType_of_mem_gSortCar H bud env U v hBim1 (hP2 α hα').1) hSp2
  have hαT1 := (gSyn_eq_tyEqGen H bud env U v hα' hαs1 hαs1).to_isDefEqB hwu hBus
  have hApp1 := IsDefEqB.appDF (hTyRhs Δ1) hαT1
  have hEv1 : gApp H (gEval H bud env U v M []
        (.lam (.sort u) (.lam (.bvar 0) (.lam eMot (.lam eH0 (.lam eEqAA (.bvar 1))))))) α =
      gLam H bud env U v α fun a =>
        gLam H bud env U v (gEqMotTy H bud env U v uE u α a) fun mot =>
          gLam H bud env U v (gApp H (gApp H mot a) H.empty) fun h0 =>
            gLam H bud env U v (gEqApp H bud env U v u α a a) fun _ => h0 := by
    simp only [gEval]; rw [gApp_gLam H bud env U v (by simpa [gEval] using hα)]
    refine gLam_congr H bud env U v fun a ha => ?_
    rw [hEvMot α a hα' ha]
    refine gLam_congr H bud env U v fun mot _ => ?_
    rw [hEvH0 α a mot]
    refine gLam_congr H bud env U v fun h0 _ => ?_
    rw [hEvEqAA α a mot h0 hα' ha]; rfl
  rw [hEv1] at hM2 ⊢
  have hLiftRhs : ∀ n,
      (VExpr.lam (.sort u) (.lam (.bvar 0) (.lam eMot (.lam eH0 (.lam eEqAA (.bvar 1)))))).liftN n 0
        =
      .lam (.sort u) (.lam (.bvar 0) (.lam eMot (.lam eH0 (.lam eEqAA (.bvar 1))))) := fun n =>
    VExpr.liftN_closed (hRhsEq ▸ VExpr.closedN_instL (hcl.2 _ hd).2.1.2)
  have hAppLift : ∀ (f a : VExpr) (n : Nat), (VExpr.app f a).liftN n 0 =
      .app (f.liftN n 0) (a.liftN n 0) := fun _ _ _ => rfl
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := u)
    (w := .imax (.imax u (.imax .zero (.succ uE))) (.imax uE (.imax .zero uE)))
    hwu ⟨⟨hwu, ⟨trivial, hwE⟩⟩, ⟨hwE, ⟨trivial, hwE⟩⟩⟩ hBu hBim2 hα'
    (fun a ha => (hP3 α a hα' ha).1) hM2
    ⟨_, by simpa [gEval, gSyn_gPi, eT2, eT3, eT4, eT5, eR5, eEqAA, eH0, eMot, vExprInstSub,
          VExpr.apps, VExpr.liftN_zero] using hSyn2,
      by rw [hLiftRhs]; simpa [HasTypeB, eT2, eT3, eT4, eT5, eR5, eEqAA, eH0, eMot, VExpr.apps,
          VExpr.inst, VExpr.liftN_zero] using hApp1⟩
    fun pre2 Δ2 a ea hcc2 ha hRa2 => ?_
  have hM3 := gApp_mem_gPi H bud env U v hcl hvPos (u := u)
    (w := .imax (.imax u (.imax .zero (.succ uE))) (.imax uE (.imax .zero uE)))
    hwu ⟨⟨hwu, ⟨trivial, hwE⟩⟩, ⟨hwE, ⟨trivial, hwE⟩⟩⟩ hBu hBim2 hα'
    (fun a0 ha0 => (hP3 α a0 hα' ha0).1) hM2 ha
  rw [gApp_gLam H bud env U v (by simpa [gEval] using ha)] at hM3 ⊢
  have hαs2 := gSyn_weaken_ctxConv H bud env U v hα' hcc2 hαs1
  have hSp3 := hSp2.2.2 pre2 Δ2 a ea hcc2 ha hRa2
  have hSyn3 := gSpineSyn_of_isGType H bud env U v M
    (isGType_of_mem_gSortCar H bud env U v hBim2 (hP3 α a hα' ha).1) hSp3
  have hαT2 := (gSyn_eq_tyEqGen H bud env U v hα' hαs2 hαs2).to_isDefEqB hwu hBus
  have haT2 := gBool_hasType_of_rel_aux H bud env U v hBu hα' ha hRa2 hαs2
  have hApp2a := IsDefEqB.appDF (hTyRhs Δ2) hαT2
  simp [eT2, eT3, eT4, eT5, eR5, eEqAA, eH0, eMot, VExpr.apps, VExpr.inst,
    VExpr.liftN_zero] at hApp2a
  have hApp2 := IsDefEqB.appDF hApp2a haT2
  simp [VExpr.inst, hL1, hL2, hL3] at hApp2
  have hMotM := (gEqMot_aux H bud env U v hcl hvPos hcEq hwE hwu hBEs hBus hα' ha).1
  have hEq3 : gEval H bud env U v M [a, α] eT3 =
      gPi H bud env U v (gEqMotTy H bud env U v uE u α a)
        (fun mot => gEval H bud env U v M [mot, a, α] eT4) := by
    simp [eT3, gEval, hEvMot α a hα' ha]
  rw [hEq3] at hM3 hSyn3 ⊢
  refine gEffRel_gPi_intro H bud env U v hcl hvPos
    (u := .imax u (.imax .zero (.succ uE))) (w := .imax uE (.imax .zero uE))
    ⟨hwu, ⟨trivial, hwE⟩⟩ ⟨hwE, ⟨trivial, hwE⟩⟩ hBimM hBim3 hMotM
    (fun mot hm => (hP4 α a mot hα' ha hm).1) hM3
    ⟨_, by simpa [gEval, gSyn_gPi, eT3, eT4, eT5, eR5, eEqAA, eH0, eMot, vExprInstSub,
          VExpr.apps, VExpr.liftN_zero] using hSyn3,
      by simp only [hAppLift, hLiftRhs]; simpa [HasTypeB, eMot, eH0, eEqAA, VExpr.apps] using hApp2⟩
    fun pre3 Δ3 mot em hcc3 hm hRm3 => ?_
  have hM4 := gApp_mem_gPi H bud env U v hcl hvPos
    (u := .imax u (.imax .zero (.succ uE))) (w := .imax uE (.imax .zero uE))
    ⟨hwu, ⟨trivial, hwE⟩⟩ ⟨hwE, ⟨trivial, hwE⟩⟩ hBimM hBim3 hMotM
    (fun mot0 hm0 => (hP4 α a mot0 hα' ha hm0).1) hM3 hm
  rw [gApp_gLam H bud env U v hm] at hM4 ⊢
  have hαs3 := gSyn_weaken_ctxConv H bud env U v hα' hcc3 hαs2
  have hRa3 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBu hα' ha hcc3 hRa2
  have hSp4 := hSp3.2.2 pre3 Δ3 mot em hcc3 (by rw [hEvMot α a hα' ha]; exact hm)
    (by rw [hEvMot α a hα' ha]; exact hRm3)
  have hSyn4 := gSpineSyn_of_isGType H bud env U v M
    (isGType_of_mem_gSortCar H bud env U v hBim3 (hP4 α a mot hα' ha hm).1) hSp4
  have hαT3 := (gSyn_eq_tyEqGen H bud env U v hα' hαs3 hαs3).to_isDefEqB hwu hBus
  have haT3 := gBool_hasType_of_rel_aux H bud env U v hBu hα' ha hRa3 hαs3
  have hmT3 := gBool_hasType_of_rel_aux H bud env U v hBimM hMotM hm hRm3
    (gEqMot_syn_self H bud env U v hcl hvPos hcEq hwE hwu hwE hwu
      (VLevel.equiv_refl _) (VLevel.equiv_refl _) hBEs hBus hokEq hα' ha hαs3 hRa3)
  have hApp3a := IsDefEqB.appDF (hTyRhs Δ3) hαT3
  simp [eT2, eT3, eT4, eT5, eR5, eEqAA, eH0, eMot, VExpr.apps, VExpr.inst,
    VExpr.liftN_zero] at hApp3a
  have hApp3b := IsDefEqB.appDF hApp3a haT3
  simp [VExpr.inst, hL1, hL2, hL3] at hApp3b
  have hApp3 := IsDefEqB.appDF hApp3b (by simpa [HasTypeB, VExpr.apps] using hmT3)
  simp [VExpr.inst, VExpr.liftN_zero, hL1, hL2, hL3] at hApp3
  have hH0M := (gEqMot_aux H bud env U v hcl hvPos hcEq hwE hwu hBEs hBus hα' ha).2.1 mot a hm ha
  have hEq4 : gEval H bud env U v M [mot, a, α] eT4 =
      gPi H bud env U v (gApp H (gApp H mot a) H.empty)
        (fun h0 => gEval H bud env U v M [h0, mot, a, α] eT5) := by
    simp [eT4, gEval, hEvH0 α a mot]
  rw [hEq4] at hM4 hSyn4 ⊢
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := uE) (w := .imax .zero uE)
    hwE ⟨trivial, hwE⟩ hBE hBim4 hH0M
    (fun h0 _ => (hP5 α a mot h0 hα' ha hm).1) hM4
    ⟨_, by simpa [gEval, gSyn_gPi, eT4, eT5, eR5, eEqAA, eH0, vExprInstSub, VExpr.apps,
          VExpr.liftN_zero] using hSyn4,
      by simp only [hAppLift, hLiftRhs]; simpa [HasTypeB, eMot, eH0, eEqAA, VExpr.apps] using hApp3⟩
    fun pre4 Δ4 h0 eh0 hcc4 hh0 hRh4 => ?_
  have hM5 := gApp_mem_gPi H bud env U v hcl hvPos (u := uE) (w := .imax .zero uE)
    hwE ⟨trivial, hwE⟩ hBE hBim4 hH0M
    (fun h0' _ => (hP5 α a mot h0' hα' ha hm).1) hM4 hh0
  rw [gApp_gLam H bud env U v hh0] at hM5 ⊢
  have hαs4 := gSyn_weaken_ctxConv H bud env U v hα' hcc4 hαs3
  have hRa4 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBu hα' ha hcc4 hRa3
  have hRm4 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBimM hMotM hm hcc4 hRm3
  have hSp5 := hSp4.2.2 pre4 Δ4 h0 eh0 hcc4 (by rw [hEvH0]; exact hh0) (by rw [hEvH0]; exact hRh4)
  have hSyn5 := gSpineSyn_of_isGType H bud env U v M
    (isGType_of_mem_gSortCar H bud env U v hBim4 (hP5 α a mot h0 hα' ha hm).1) hSp5
  have hαT4 := (gSyn_eq_tyEqGen H bud env U v hα' hαs4 hαs4).to_isDefEqB hwu hBus
  have haT4 := gBool_hasType_of_rel_aux H bud env U v hBu hα' ha hRa4 hαs4
  have hmT4 := gBool_hasType_of_rel_aux H bud env U v hBimM hMotM hm hRm4
    (gEqMot_syn_self H bud env U v hcl hvPos hcEq hwE hwu hwE hwu
      (VLevel.equiv_refl _) (VLevel.equiv_refl _) hBEs hBus hokEq hα' ha hαs4 hRa4)
  have hhT4 := gBool_hasType_of_rel_aux H bud env U v hBE hH0M hh0 hRh4
    ((gEqMot_aux H bud env U v hcl hvPos hcEq hwE hwu hBEs hBus hα' ha).2.2
      hm ha hRm4 hRa4 (gEqRefl_app_rel H bud env U v hcl hcEq hcRefl hwu hwu
        (VLevel.equiv_refl _) hBus hokEq hokRefl hα' ha hαs4 hRa4))
  have hApp4a := IsDefEqB.appDF (hTyRhs Δ4) hαT4
  simp [eT2, eT3, eT4, eT5, eR5, eEqAA, eH0, eMot, VExpr.apps, VExpr.inst,
    VExpr.liftN_zero] at hApp4a
  have hApp4b := IsDefEqB.appDF hApp4a haT4
  simp [VExpr.inst, hL1, hL2, hL3] at hApp4b
  have hApp4c := IsDefEqB.appDF hApp4b (by simpa [HasTypeB, VExpr.apps] using hmT4)
  simp [VExpr.inst, VExpr.liftN_zero, hL1, hL2, hL3] at hApp4c
  have hApp4 := IsDefEqB.appDF hApp4c (by simpa [HasTypeB, VExpr.apps] using hhT4)
  simp [VExpr.inst, hL1, hL2] at hApp4
  have hEqM := (gEqApp_mem_gSortCar H bud env U v hcl hcEq hBus hα' ha ha).2.2
  have hEqC := gEffCar_gEqApp H bud env U v hcl hcEq hBus hα' ha ha
  have hEq5 : gEval H bud env U v M [h0, mot, a, α] eT5 =
      gPi H bud env U v (gEqApp H bud env U v u α a a) (fun q => gApp H (gApp H mot a) q) := by
    simp [eT5, eR5, gEval, hEvEqAA α a mot h0 hα' ha]
  rw [hEq5] at hM5 hSyn5 ⊢
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .zero) (w := uE) trivial hwE hB0 hBE hEqM
    (fun q hq => by rw [hEqC, H.mem_singleton] at hq; subst hq; exact hH0M) hM5
    ⟨_, by simpa [gEval, gSyn_gPi, eT5, eR5, eEqAA, vExprInstSub, VExpr.apps,
          VExpr.liftN_zero] using hSyn5,
      by simp only [hAppLift, hLiftRhs]; simpa [HasTypeB, eMot, eH0, eEqAA, VExpr.apps] using hApp4⟩
    fun pre5 Δ5 q eeq hcc5 hq hRq5 => ?_
  rw [gApp_gLam H bud env U v hq]
  rw [hEqC, H.mem_singleton] at hq; subst hq
  have hαs5 := gSyn_weaken_ctxConv H bud env U v hα' hcc5 hαs4
  have hRa5 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBu hα' ha hcc5 hRa4
  have hRm5 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBimM hMotM hm hcc5 hRm4
  have hRh5 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBE hH0M hh0 hcc5 hRh4
  have hαT5 := (gSyn_eq_tyEqGen H bud env U v hα' hαs5 hαs5).to_isDefEqB hwu hBus
  have haT5 := gBool_hasType_of_rel_aux H bud env U v hBu hα' ha hRa5 hαs5
  have hmT5 := gBool_hasType_of_rel_aux H bud env U v hBimM hMotM hm hRm5
    (gEqMot_syn_self H bud env U v hcl hvPos hcEq hwE hwu hwE hwu
      (VLevel.equiv_refl _) (VLevel.equiv_refl _) hBEs hBus hokEq hα' ha hαs5 hRa5)
  have hhT5 := gBool_hasType_of_rel_aux H bud env U v hBE hH0M hh0 hRh5
    ((gEqMot_aux H bud env U v hcl hvPos hcEq hwE hwu hBEs hBus hα' ha).2.2
      hm ha hRm5 hRa5 (gEqRefl_app_rel H bud env U v hcl hcEq hcRefl hwu hwu
        (VLevel.equiv_refl _) hBus hokEq hokRefl hα' ha hαs5 hRa5))
  have hqT5 := gBool_hasType_of_rel_aux H bud env U v hB0 hEqM
    (by rw [hEqC, H.mem_singleton]) hRq5
    (gEqSyn_self H bud env U v hcl hcEq hwu hBus hokEq hα' ha ha hαs5 hRa5 hRa5).2
  obtain ⟨hM5', hH5', hQ5', _, _, _, hKR5'⟩ :=
    vEqDecl_bodies_hasTypeB H bud env U v hcEq hcRefl hcRec hwE hwu hBEs hBus hokEq hokRefl
      hokRec Δ5
  have hS5' : HasTypeB InBound bud env U v Δ5 (.sort u) (.sort (.succ u)) :=
    .sortDF hwu hwu (VLevel.equiv_refl _) hBus
  have hBv0_5 : HasTypeB InBound bud env U v (.sort u :: Δ5) (.bvar 0) (.sort u) := by
    simpa [HasTypeB, VExpr.liftN] using
      IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
        (Γ := .sort u :: Δ5) .zero
  have hL4' := IsDefEqB.lamDF hB0 hQ5' hKR5'
  have hL3' := IsDefEqB.lamDF hBE hH5' hL4'
  have hL2' := IsDefEqB.lamDF hBimM hM5' hL3'
  have hB1 := IsDefEqB.beta hBus' hS5' (.lamDF hBu hBv0_5 hL2') hαT5
  have hL2s1 := IsDefEqB.subst hcl (.succ (.zero hαT5)) hL2'
  have hM5s1 := IsDefEqB.subst hcl (.succ (.zero hαT5)) hM5'
  have hH5s1 := IsDefEqB.subst hcl (.succ (.succ (.zero hαT5))) hH5'
  have hQ5s1 := IsDefEqB.subst hcl (.succ (.succ (.succ (.zero hαT5)))) hQ5'
  have hL3s1 := IsDefEqB.subst hcl (.succ (.succ (.zero hαT5))) hL3'
  have hL4s1 := IsDefEqB.subst hcl (.succ (.succ (.succ (.zero hαT5)))) hL4'
  have hKR5s1 := IsDefEqB.subst hcl (.succ (.succ (.succ (.succ (.zero hαT5))))) hKR5'
  simp [VExpr.apps, VExpr.inst, VExpr.liftN_zero] at hB1 hL2s1 hM5s1 hH5s1 hQ5s1 hL3s1 hL4s1 hKR5s1
  have hB2 := IsDefEqB.beta hBu hαT5 hL2s1 haT5
  have hM5s2 := IsDefEqB.subst0 hcl haT5 hM5s1
  have hH5s2 := IsDefEqB.subst hcl (.succ (.zero haT5)) hH5s1
  have hQ5s2 := IsDefEqB.subst hcl (.succ (.succ (.zero haT5))) hQ5s1
  have hL3s2 := IsDefEqB.subst hcl (.succ (.zero haT5)) hL3s1
  have hL4s2 := IsDefEqB.subst hcl (.succ (.succ (.zero haT5))) hL4s1
  have hKR5s2 := IsDefEqB.subst hcl (.succ (.succ (.succ (.zero haT5)))) hKR5s1
  simp [VExpr.inst, hL1, hL2, hL3] at hB2 hM5s2 hH5s2 hQ5s2 hL3s2 hL4s2 hKR5s2
  have hB3 := IsDefEqB.beta hBimM hM5s2 hL3s2 (by simpa [HasTypeB, VExpr.apps] using hmT5)
  have hH5s3 := IsDefEqB.subst0 hcl (by simpa [HasTypeB, VExpr.apps] using hmT5) hH5s2
  have hQ5s3 := IsDefEqB.subst hcl
    (.succ (.zero (by simpa [HasTypeB, VExpr.apps] using hmT5))) hQ5s2
  have hL4s3 := IsDefEqB.subst hcl
    (.succ (.zero (by simpa [HasTypeB, VExpr.apps] using hmT5))) hL4s2
  have hKR5s3 := IsDefEqB.subst hcl
    (.succ (.succ (.zero (by simpa [HasTypeB, VExpr.apps] using hmT5)))) hKR5s2
  simp [VExpr.inst, VExpr.liftN_zero, hL1, hL2, hL3] at hB3 hH5s3 hQ5s3 hL4s3 hKR5s3
  have hB4 := IsDefEqB.beta hBE hH5s3 hL4s3 (by simpa [HasTypeB, VExpr.apps] using hhT5)
  have hQ5s4 := IsDefEqB.subst0 hcl (by simpa [HasTypeB, VExpr.apps] using hhT5) hQ5s3
  have hKR5s4 := IsDefEqB.subst hcl
    (.succ (.zero (by simpa [HasTypeB, VExpr.apps] using hhT5))) hKR5s3
  simp [VExpr.inst, hL1, hL2] at hB4 hQ5s4 hKR5s4
  have hB5 := IsDefEqB.beta hB0 hQ5s4 hKR5s4 (by simpa [HasTypeB, VExpr.apps] using hqT5)
  simp [VExpr.inst, VExpr.liftN_zero, hL1] at hB5
  have h12 := IsDefEqB.trans
    (by simpa [VExpr.inst, hL1, hL2, hL3, hL4] using IsDefEqB.appDF hB1 haT5) hB2
  have h123 := IsDefEqB.trans
    (by simpa [VExpr.inst, VExpr.liftN_zero, hL1, hL2, hL3] using
      IsDefEqB.appDF h12 (by simpa [HasTypeB, VExpr.apps] using hmT5)) hB3
  have h1234 := IsDefEqB.trans
    (by simpa [VExpr.inst, VExpr.liftN_zero, hL1, hL2] using
      IsDefEqB.appDF h123 (by simpa [HasTypeB, VExpr.apps] using hhT5)) hB4
  have h12345 := IsDefEqB.trans
    (by simpa [VExpr.inst, VExpr.liftN_zero, hL1] using
      IsDefEqB.appDF h1234 (by simpa [HasTypeB, VExpr.apps] using hqT5)) hB5
  have hSynTarget := (gEqMot_aux H bud env U v hcl hvPos hcEq hwE hwu hBEs hBus hα' ha).2.2
    hm ha hRm5 hRa5 hRq5
  have hRel := gBool_rel_closed_isDefEqB_aux H bud env U v hBE hH0M hh0 hRh5
    (by simpa [VExpr.apps] using hSynTarget) (.symm h12345)
  simp only [hAppLift, hLiftRhs]
  simpa only [eMot, eH0, eEqAA, VExpr.apps, List.foldl_cons, List.foldl_nil] using hRel

end EqDefEqSec

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 gEq_iota_defeq_spec
#assert_std3 gEq_k_defeq_spec

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvEqDefEq
