/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Ref.VKernelCad3D
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DWitnessMath
import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DCoreMath
import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DAutonomousCoreMath
import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DAutonomousDelineabilityMath
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Init.Grind.Ring.Field
import Init.Grind.Ordered.Ring
import Init.Grind.Ordered.Field
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega

/-!
# VKernelCad3DAutonomousMath — Autonomous 3D Collins CAD Pipeline Totality & Witnesses

Builds on `VKernelCad3DAutonomousDelineabilityMath` to prove:
1. Open-box regularity, CSG sign invariance, and delineability (`vca_planar_delineable`).
2. Flagship unconditional totality & Requicha `SetEq3` theorem
   (`vkCad3d_autonomous_pipeline_total_and_sound`) — ZERO caller-supplied fibers or z-stacks!
3. Concrete non-vacuity witnesses: planar box difference (`vkCad3d_autonomous_box_diff_valid`) and
   genuinely curved concentric spheres (`vkCad3d_autonomous_curved_spheres_succeeds`).

All proofs are zero-Mathlib (`<= std3`, `0 sorry`), `100% #assert_std3`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref

/-! ## 1. Local `CReal` Ordered-Field Plumbing -/

private noncomputable def vkAutoPowNC2 (a : CReal) : Nat → CReal
  | 0 => (1 : CReal) | n + 1 => a * vkAutoPowNC2 a n

private noncomputable def vkAutoZPowNC2 (a : CReal) : Int → CReal
  | Int.ofNat n => vkAutoPowNC2 a n | Int.negSucc n => (vkAutoPowNC2 a (n + 1))⁻¹

private theorem vca2_lt_iff (a b : CReal) : a < b ↔ a ≤ b ∧ ¬ b ≤ a := by
  constructor
  · intro ⟨hle, hne⟩; exact ⟨hle, fun hba => hne (CReal.le_antisymm hle hba)⟩
  · intro ⟨hle, hnba⟩; exact ⟨hle, fun heq => hnba (heq ▸ CReal.le_refl a)⟩

private theorem vca2_inv_one : (1 : CReal)⁻¹ = (1 : CReal) := by
  have h := CReal.mul_inv_cancel (x := (1 : CReal)) CReal.one_ne_zero
  rwa [CReal.one_mul] at h

private theorem vca2_inv_inv (a : CReal) : (a⁻¹)⁻¹ = a := by
  by_cases ha : a = 0
  · subst ha; rw [CReal.inv_zero, CReal.inv_zero]
  · have hne : a⁻¹ ≠ 0 := fun h0 => by
      have h1 := CReal.mul_inv_cancel ha; rw [h0, CReal.mul_zero] at h1
      exact CReal.one_ne_zero h1.symm
    have h2 := congrArg (a * ·) (CReal.mul_inv_cancel hne)
    rw [← CReal.mul_assoc, CReal.mul_inv_cancel ha, CReal.one_mul, CReal.mul_one] at h2
    exact h2

private theorem vca2_zpow_neg (a : CReal) (n : Int) :
    vkAutoZPowNC2 a (-n) = (vkAutoZPowNC2 a n)⁻¹ := by
  cases n with
  | ofNat k => cases k with | zero => exact vca2_inv_one.symm | succ _ => rfl
  | negSucc j => exact (vca2_inv_inv (vkAutoPowNC2 a (j + 1))).symm

private noncomputable local instance : Pow CReal Nat := ⟨vkAutoPowNC2⟩
private noncomputable local instance : Pow CReal Int := ⟨vkAutoZPowNC2⟩

private noncomputable local instance : Lean.Grind.Field CReal where
  nsmul := ⟨fun (n : Nat) (a : CReal) => (n : CReal) * a⟩
  zsmul := ⟨fun (i : Int) (a : CReal) => (i : CReal) * a⟩
  add_assoc := CReal.add_assoc; add_comm := CReal.add_comm; add_zero := CReal.add_zero
  neg_add_cancel := CReal.neg_add_cancel; sub_eq_add_neg := CReal.sub_eq_add_neg
  mul_assoc := CReal.mul_assoc; mul_comm := CReal.mul_comm; mul_one := CReal.mul_one
  one_mul := CReal.one_mul; left_distrib := CReal.mul_add; right_distrib := CReal.add_mul
  zero_mul := CReal.zero_mul; mul_zero := CReal.mul_zero; pow_zero _ := rfl
  pow_succ a n := CReal.mul_comm a (vkAutoPowNC2 a n)
  ofNat_succ n := by
    change CReal.ofRat ((n + 1 : Nat) : Rat) = CReal.ofRat (n : Rat) + CReal.ofRat 1
    rw [Rat.natCast_add, CReal.ofRat_add]; rfl
  intCast_neg i := by
    change CReal.ofRat ((-i : Int) : Rat) = -CReal.ofRat (i : Rat)
    rw [Rat.intCast_neg, CReal.ofRat_neg]
  neg_zsmul i a := by
    change CReal.ofRat ((-i : Int) : Rat) * a = -(CReal.ofRat (i : Rat) * a)
    rw [Rat.intCast_neg, CReal.ofRat_neg, CReal.neg_mul]
  div_eq_mul_inv := CReal.div_eq_mul_inv; zero_ne_one := CReal.one_ne_zero.symm
  inv_zero := CReal.inv_zero; mul_inv_cancel := CReal.mul_inv_cancel; zpow_zero _ := rfl
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (vkAutoPowNC2 a n)
  zpow_neg := vca2_zpow_neg

private local instance : Lean.Grind.IsCharP CReal 0 :=
  Lean.Grind.IsCharP.mk' 0 CReal fun x => by
    change CReal.ofRat (x : Rat) = CReal.ofRat 0 ↔ x % 0 = 0
    rw [CReal.ofRat_inj, Nat.mod_zero]
    refine ⟨fun h => Classical.byContradiction fun hne => ?_, fun h => by subst h; rfl⟩
    have hpos : (0 : Rat) < (x : Rat) := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hne)
    rw [h] at hpos; exact absurd hpos (by decide)

private local instance : Lean.Grind.NoNatZeroDivisors CReal :=
  Lean.Grind.Field.noNatZeroDivisors.ofIsCharPZero

private local instance : Std.IsLinearOrder CReal where
  le_refl := CReal.le_refl; le_trans _ _ _ := CReal.le_trans
  le_antisymm _ _ := CReal.le_antisymm; le_total := CReal.le_total

private local instance : Std.LawfulOrderLT CReal where lt_iff _ _ := vca2_lt_iff _ _

private local instance : Lean.Grind.OrderedAdd CReal where
  add_le_left_iff {a b} c := ⟨CReal.add_le_add_right c, fun h => by
    have h' := CReal.add_le_add_right (-c) h
    rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero,
      CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] at h'⟩

private local instance : Lean.Grind.OrderedRing CReal where
  zero_lt_one := vca_zero_lt_one
  mul_lt_mul_of_pos_left := vca_mul_lt_left
  mul_lt_mul_of_pos_right := vca_mul_lt_right

/-! ## 2. Open Box Regularity, Sign Invariance, & Delineability -/

private theorem vca_open_1d_ball (xs : List CReal) (idx : Nat) (v : CReal)
    (hlo : ∀ (_ : 0 < idx) (hlt : idx - 1 < xs.length), xs[idx - 1]'hlt < v)
    (hhi : ∀ (h : idx < xs.length), v < xs[idx]'h) :
    ∃ δ : CReal, (0 : CReal) < δ ∧ ∀ v' : CReal, (v' - v) * (v' - v) < δ * δ →
      (∀ (_ : 0 < idx) (hlt : idx - 1 < xs.length), xs[idx - 1]'hlt < v') ∧
      (∀ (h : idx < xs.length), v' < xs[idx]'h) := by
  have hL : ∃ d1 : CReal, (0 : CReal) < d1 ∧ ∀ (_ : 0 < idx) (hlt : idx - 1 < xs.length),
      d1 ≤ v - xs[idx - 1]'hlt := by
    by_cases h1 : 0 < idx ∧ idx - 1 < xs.length
    · exact ⟨v - xs[idx - 1]'h1.2, by have := hlo h1.1 h1.2; grind, fun _ _ => CReal.le_refl _⟩
    · exact ⟨(1 : CReal), vca_zero_lt_one, fun a b => absurd ⟨a, b⟩ h1⟩
  have hH : ∃ d2 : CReal, (0 : CReal) < d2 ∧ ∀ (h : idx < xs.length), d2 ≤ xs[idx]'h - v := by
    by_cases h2 : idx < xs.length
    · exact ⟨xs[idx]'h2 - v, by have := hhi h2; grind, fun _ => CReal.le_refl _⟩
    · exact ⟨(1 : CReal), vca_zero_lt_one, fun h => absurd h h2⟩
  obtain ⟨d1, hd1p, hd1⟩ := hL; obtain ⟨d2, hd2p, hd2⟩ := hH
  have hPick : ∀ d : CReal, (0 : CReal) < d → d ≤ d1 → d ≤ d2 →
      ∃ δ : CReal, (0 : CReal) < δ ∧ ∀ v' : CReal, (v' - v) * (v' - v) < δ * δ →
        (∀ (_ : 0 < idx) (hlt : idx - 1 < xs.length), xs[idx - 1]'hlt < v') ∧
        (∀ (h : idx < xs.length), v' < xs[idx]'h) := by
    intro d hdp h1 h2; refine ⟨d, hdp, fun v' hv' => ?_⟩
    have habs : -d < v' - v ∧ v' - v < d := by
      constructor
      · apply Classical.byContradiction; intro h
        have hge : d ≤ -(v' - v) := by grind
        have hsq := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hge hdp.1)
          (CReal.mul_le_mul_of_nonneg_right hge (by grind))
        grind
      · apply Classical.byContradiction; intro h
        have hge : d ≤ v' - v := by grind
        have hsq := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hge hdp.1)
          (CReal.mul_le_mul_of_nonneg_right hge (by grind))
        grind
    exact ⟨fun hp hlt => by have := hd1 hp hlt; grind, fun h => by have := hd2 h; grind⟩
  rcases CReal.le_total d1 d2 with hle | hle
  · exact hPick d1 hd1p (CReal.le_refl _) hle
  · exact hPick d2 hd2p hle (CReal.le_refl _)

private theorem vca_same_1d_side (xs : List CReal) (idx : Nat) (u v cut : CReal)
    (hidx : idx ≤ xs.length) (hmem : cut ∈ xs)
    (huL : ∀ (_ : 0 < idx) (hlt : idx - 1 < xs.length), xs[idx - 1]'hlt < u)
    (huH : ∀ (h : idx < xs.length), u < xs[idx]'h)
    (hvL : ∀ (_ : 0 < idx) (hlt : idx - 1 < xs.length), xs[idx - 1]'hlt < v)
    (hvH : ∀ (h : idx < xs.length), v < xs[idx]'h)
    (hinc : ∀ a b (ha : a < xs.length) (hb : b < xs.length), a < b → xs[a]'ha < xs[b]'hb) :
    (u < cut ↔ v < cut) ∧ (cut < u ↔ cut < v) := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hmem
  rcases Nat.lt_or_ge k idx with hlt | hge
  · have hle : xs[k]'hk ≤ xs[idx - 1]'(by omega) := by
      by_cases he : k = idx - 1
      · subst he; exact CReal.le_refl _
      · exact (hinc k (idx - 1) hk (by omega) (by omega)).1
    have h1 := huL (by omega) (by omega); have h2 := hvL (by omega) (by omega); grind
  · have hle : xs[idx]'(by omega) ≤ xs[k]'hk := by
      by_cases he : idx = k
      · subst he; exact CReal.le_refl _
      · exact (hinc idx k (by omega) hk (by omega)).1
    have h1 := huH (by omega); have h2 := hvH (by omega); grind

private theorem vca_sign_mul (a b c : CReal) (hc : c ≠ 0)
    (hlt : a < 0 ↔ b < 0) (hgt : 0 < a ↔ 0 < b) :
    (a * c < 0 ↔ b * c < 0) ∧ (0 < a * c ↔ 0 < b * c) := by
  rcases CReal.le_total (0 : CReal) c with hcp | hcn
  · have hcp' : (0 : CReal) < c := ⟨hcp, hc.symm⟩
    constructor
    · constructor <;> intro h
      · have : a < 0 := Classical.byContradiction fun hna => by
          have := CReal.mul_le_mul_of_nonneg_right (by grind : (0 : CReal) ≤ a) hcp'.1; grind
        have := vca_mul_lt_right (hlt.mp this) hcp'; rwa [CReal.zero_mul] at this
      · have : b < 0 := Classical.byContradiction fun hnb => by
          have := CReal.mul_le_mul_of_nonneg_right (by grind : (0 : CReal) ≤ b) hcp'.1; grind
        have := vca_mul_lt_right (hlt.mpr this) hcp'; rwa [CReal.zero_mul] at this
    · constructor <;> intro h
      · have : 0 < a := Classical.byContradiction fun hna => by
          have := CReal.mul_le_mul_of_nonneg_right (by grind : a ≤ (0 : CReal)) hcp'.1; grind
        have := vca_mul_lt_right (hgt.mp this) hcp'; rwa [CReal.zero_mul] at this
      · have : 0 < b := Classical.byContradiction fun hnb => by
          have := CReal.mul_le_mul_of_nonneg_right (by grind : b ≤ (0 : CReal)) hcp'.1; grind
        have := vca_mul_lt_right (hgt.mpr this) hcp'; rwa [CReal.zero_mul] at this
  · have hncp : (0 : CReal) < -c := by grind
    constructor
    · constructor <;> intro h
      · have : 0 < a := Classical.byContradiction fun hna => by
          have := CReal.mul_le_mul_of_nonneg_right (by grind : a ≤ (0 : CReal)) hncp.1; grind
        have := vca_mul_lt_right (hgt.mp this) hncp; grind
      · have : 0 < b := Classical.byContradiction fun hnb => by
          have := CReal.mul_le_mul_of_nonneg_right (by grind : b ≤ (0 : CReal)) hncp.1; grind
        have := vca_mul_lt_right (hgt.mpr this) hncp; grind
    · constructor <;> intro h
      · have : a < 0 := Classical.byContradiction fun hna => by
          have := CReal.mul_le_mul_of_nonneg_right (by grind : (0 : CReal) ≤ a) hncp.1; grind
        have := vca_mul_lt_right (hlt.mp this) hncp; grind
      · have : b < 0 := Classical.byContradiction fun hnb => by
          have := CReal.mul_le_mul_of_nonneg_right (by grind : (0 : CReal) ≤ b) hncp.1; grind
        have := vca_mul_lt_right (hlt.mpr this) hncp; grind

private theorem vca_csg_const_on_open {sol : VkabSolidDescModel}
    (hValS : VkCad3dSolidDescValid sol)
    (hNoSl : ∀ nd ∈ sol.nodes, nd.op = vkabCsgLeaf → nd.hasSlab = 0)
    (R : Set3) (p0 : Pt3) (hP0 : R p0)
    (hROpen : ∀ q : Pt3, R q → ∃ r : CReal, (0 : CReal) < r ∧ ∀ x : Pt3, Ball q r x → R x)
    (hNz : ∀ q : Pt3, R q → ∀ s ∈ sol.surfs, vkabSurfEvalReal s q ≠ (0 : CReal))
    (hSign : ∀ s ∈ sol.surfs, ∀ q : Pt3, R q →
      (vkabSurfEvalReal s q < (0 : CReal) ↔ vkabSurfEvalReal s p0 < (0 : CReal)) ∧
      ((0 : CReal) < vkabSurfEvalReal s q ↔ (0 : CReal) < vkabSurfEvalReal s p0)) :
    ∀ p : Pt3, R p → (vkabSolidSet3 sol p ↔ vkabSolidSet3 sol p0) := by
  have hRegConst : ∀ (U : Set3), (∀ q : Pt3, R q → (U q ↔ U p0)) →
      ∀ q : Pt3, R q → (Regularize U q ↔ U p0) := by
    intro U hConst q hq; obtain ⟨r, hrp, hrSub⟩ := hROpen q hq
    constructor
    · intro hReg; obtain ⟨y, hyB, r', hr'p, hsub⟩ := hReg r hrp
      have hyU : U y := hsub y (by
        unfold Ball distSq; have := vca_mul_lt_left hr'p hr'p; rw [CReal.mul_zero] at this; grind)
      exact (hConst y (hrSub y hyB)).mp hyU
    · intro hUp0 ε hε
      refine ⟨q, by
        unfold Ball distSq; have := vca_mul_lt_left hε hε; rw [CReal.mul_zero] at this; grind,
        r, hrp, fun x hx => (hConst x (hrSub x hx)).mpr hUp0⟩
  have hAuxConst : ∀ (nodes : List VkabCsgNodeModel) (acc : List Set3),
      (∀ S ∈ acc, ∀ q : Pt3, R q → (S q ↔ S p0)) →
      (∀ nd ∈ nodes, nd.op = vkabCsgLeaf → nd.leftIdx < sol.surfs.length ∧ nd.hasSlab = 0) →
      ∀ S ∈ vkabSolidRawSet3Aux sol.surfs nodes acc, ∀ q : Pt3, R q → (S q ↔ S p0) := by
    intro nodes; induction nodes with
    | nil => intro acc hAcc _ S hS; exact hAcc S hS
    | cons nd rest ih =>
      intro acc hAcc hNds S hS; unfold vkabSolidRawSet3Aux at hS
      refine ih _ ?_ (fun x hx => hNds x (List.mem_cons_of_mem nd hx)) S hS
      intro T hT q hq
      rcases List.mem_append.mp hT with h1 | h2
      · exact hAcc T h1 q hq
      · simp only [List.mem_singleton] at h2; subst h2
        have hGetC : ∀ idx : Nat, ∀ x : Pt3, R x →
            (acc.getD idx (fun _ => False) x ↔ acc.getD idx (fun _ => False) p0) := by
          intro idx x hx
          by_cases hi : idx < acc.length
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
            exact hAcc _ (List.getElem_mem hi) x hx
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact Iff.rfl
        by_cases hopL : nd.op = vkabCsgLeaf
        · have hL := hNds nd (List.mem_cons_self ..) hopL
          simp only [hopL, hL.2, ↓reduceIte]
          have hgetS : sol.surfs.getD nd.leftIdx default = sol.surfs[nd.leftIdx]'hL.1 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hL.1]; rfl
          rw [hgetS]
          have hpc := hSign _ (List.getElem_mem hL.1) q hq
          have hnzQ := hNz q hq _ (List.getElem_mem hL.1)
          have hnz0 := hNz p0 hP0 _ (List.getElem_mem hL.1)
          unfold vkabSurfHalfSet3; split <;> (constructor <;> intro h <;> grind)
        · simp only [hopL, ↓reduceIte]
          split
          · exact ⟨fun h => h.elim (fun a => Or.inl ((hGetC _ q hq).mp a))
              (fun b => Or.inr ((hGetC _ q hq).mp b)),
              fun h => h.elim (fun a => Or.inl ((hGetC _ q hq).mpr a))
              (fun b => Or.inr ((hGetC _ q hq).mpr b))⟩
          · split
            · exact ⟨fun ⟨a, b⟩ => ⟨(hGetC _ q hq).mp a, (hGetC _ q hq).mp b⟩,
                fun ⟨a, b⟩ => ⟨(hGetC _ q hq).mpr a, (hGetC _ q hq).mpr b⟩⟩
            · split
              · exact ⟨fun ⟨a, b⟩ => ⟨(hGetC _ q hq).mp a, fun h => b ((hGetC _ q hq).mpr h)⟩,
                  fun ⟨a, b⟩ => ⟨(hGetC _ q hq).mpr a, fun h => b ((hGetC _ q hq).mp h)⟩⟩
              · exact ⟨fun h a => h ((hGetC _ q hq).mpr a), fun h a => h ((hGetC _ q hq).mp a)⟩
  have hLen : (vkabSolidRawSet3Aux sol.surfs sol.nodes []).length = sol.nodes.length := by
    have hL : ∀ (ns : List VkabCsgNodeModel) (ac : List Set3),
        (vkabSolidRawSet3Aux sol.surfs ns ac).length = ac.length + ns.length := by
      intro ns; induction ns with
      | nil => intro ac; simp [vkabSolidRawSet3Aux]
      | cons a r ih => intro ac; unfold vkabSolidRawSet3Aux; rw [ih]; simp; omega
    simpa using hL sol.nodes []
  intro p hp; unfold vkabSolidSet3
  have hRawConst : ∀ q : Pt3, R q →
      ((vkabSolidRawSet3Aux sol.surfs sol.nodes []).getD (sol.nodes.length - 1) (fun _ => False) q ↔
       (vkabSolidRawSet3Aux sol.surfs sol.nodes []).getD (sol.nodes.length - 1) (fun _ => False)
         p0) := by
    intro q hq
    by_cases hne : 0 < sol.nodes.length
    · have hidx : sol.nodes.length - 1 < (vkabSolidRawSet3Aux sol.surfs sol.nodes []).length := by
        omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
      refine hAuxConst sol.nodes [] (fun _ h => absurd h List.not_mem_nil) ?_ _
        (List.getElem_mem hidx) q hq
      intro nd hnd hopL
      obtain ⟨idx, hi, rfl⟩ := List.mem_iff_getElem.mp hnd
      have hnv := (hValS.2.2.2.2 idx hi).1
      unfold VkCad3dCsgNodeValid at hnv; simp only [hopL, ↓reduceIte] at hnv
      exact ⟨hnv.1, hNoSl _ (List.getElem_mem hi) hopL⟩
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact Iff.rfl
  exact (hRegConst _ hRawConst p hp).trans (hRegConst _ hRawConst p0 hP0).symm

private theorem vca_lift_all_meta (solA solB : VkabSolidDescModel)
    (base0 : List AtotalBaseCell2DModel) (samps : List VkCad3dBaseSample2DModel)
    (zStacks : List VkCad3dZStackInModel) :
    ∀ (rem b cur : Nat) (b1 : List AtotalBaseCell2DModel) (c1 : List AtotalCadCell3Model),
      b + rem = base0.length →
      vkCad3dLiftAllStacksAux solA solB base0 samps zStacks b cur rem = some (b1, c1) →
      b1.length = rem ∧
      (∀ x ∈ b1, cur ≤ x.stackFirst) ∧
      (∀ j (hj : j < b1.length) (hbj : b + j < base0.length),
        (b1[j]'hj).dim2 = (base0[b + j]'hbj).dim2 ∧
        (b1[j]'hj).stackLen = 2 * (zStacks.getD (b + j) default).roots.length + 1) ∧
      (∀ (j : Nat) (hj : j < b1.length) (k : Nat) (_hk : k < (b1[j]'hj).stackLen)
        (hck : (b1[j]'hj).stackFirst - cur + k < c1.length),
        vkCad3dLiftOneCell solA solB (samps.getD (b + j) default)
          (zStacks.getD (b + j) default).roots (b + j) (b1[j]'hj).stackFirst k =
          some (c1[(b1[j]'hj).stackFirst - cur + k]'hck))
  | 0, _, _, _, _, _, h => by
    simp [vkCad3dLiftAllStacksAux] at h; rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, fun _ hx => by simp at hx, fun _ hj _ => by simp at hj, fun _ hj => by simp at hj⟩
  | r + 1, b, cur, b1, c1, hbr, h => by
    unfold vkCad3dLiftAllStacksAux at h; dsimp only at h
    cases h1 : vkCad3dLiftOneStack solA solB (samps.getD b default)
        (zStacks.getD b default) b cur with
    | none => rw [h1] at h; cases h
    | some cs =>
      rw [h1] at h; dsimp only at h
      cases h2 : vkCad3dLiftAllStacksAux solA solB base0 samps zStacks
          (b + 1) (cur + cs.length) r with
      | none => rw [h2] at h; cases h
      | some pr =>
        rw [h2] at h; dsimp only at h; simp only [Option.some.injEq] at h; rcases h with ⟨rfl, rfl⟩
        have hCsLen := vca_lift_stack_len solA solB (samps.getD b default)
          (zStacks.getD b default).roots b cur _ 0 cs h1
        have hrec := vca_lift_all_meta solA solB base0 samps zStacks r (b + 1)
          (cur + cs.length) pr.1 pr.2 (by omega) h2
        refine ⟨by simp [hrec.1], ?_, ?_, ?_⟩
        · intro x hx; rcases List.mem_cons.mp hx with rfl | hxr
          · exact Nat.le_refl _
          · have := hrec.2.1 x hxr; omega
        · intro j hj hbj; cases j with
          | zero =>
            simp only [List.getElem_cons_zero, Nat.add_zero]
            have hbj0 : b < base0.length := by omega
            exact ⟨by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbj0]; rfl,
              hCsLen⟩
          | succ j' =>
            simp only [List.getElem_cons_succ]
            have hm := hrec.2.2.1 j' (by simp at hj; omega) (by omega)
            simpa [Nat.add_assoc, Nat.add_comm 1 j'] using hm
        · intro j hj k hk hck; cases j with
          | zero =>
            simp only [List.getElem_cons_zero, Nat.add_zero, Nat.sub_self, Nat.zero_add] at hk hck ⊢
            rw [List.getElem_append_left hk]
            have hOne : ∀ (rm k0 : Nat) (out : List AtotalCadCell3Model),
                vkCad3dLiftOneStackAux solA solB (samps.getD b default)
                  (zStacks.getD b default).roots b cur k0 rm = some out →
                ∀ idx (hi : idx < out.length),
                  vkCad3dLiftOneCell solA solB (samps.getD b default)
                    (zStacks.getD b default).roots b cur (k0 + idx) = some (out[idx]'hi) := by
              intro rm; induction rm with
              | zero => intro _ _ ho _ hi; simp [vkCad3dLiftOneStackAux] at ho; subst ho; simp at hi
              | succ m ihm =>
                intro k0 out ho; unfold vkCad3dLiftOneStackAux at ho
                cases hc' : vkCad3dLiftOneCell solA solB (samps.getD b default)
                    (zStacks.getD b default).roots b cur k0 with
                | none => rw [hc'] at ho; cases ho
                | some c' =>
                  rw [hc'] at ho
                  cases hr' : vkCad3dLiftOneStackAux solA solB (samps.getD b default)
                      (zStacks.getD b default).roots b cur (k0 + 1) m with
                  | none => rw [hr'] at ho; cases ho
                  | some rs' =>
                    rw [hr'] at ho; simp only [Option.some.injEq] at ho; subst ho
                    intro idx hi; cases idx with
                    | zero => simpa using hc'
                    | succ i' =>
                      have := ihm (k0 + 1) rs' hr' i' (by simp at hi; omega)
                      simpa [Nat.add_assoc, Nat.add_comm 1 i'] using this
            simpa using hOne _ 0 cs h1 k hk
          | succ j' =>
            simp only [List.getElem_cons_succ] at hk hck ⊢
            have hGe := hrec.2.1 _ (List.getElem_mem (by simp at hj; omega : j' < pr.1.length))
            have hRecC := hrec.2.2.2 j' (by simp at hj; omega) k hk (by simp at hck; omega)
            have hAt : (cs ++ pr.2)[(pr.1[j']'(by simp at hj; omega)).stackFirst - cur + k]'hck =
                pr.2[(pr.1[j']'(by simp at hj; omega)).stackFirst - (cur + cs.length) + k]'(
                  by simp at hck; omega) := by
              rw [List.getElem_append_right (by omega)]; congr 1; omega
            rw [hAt]; simpa [Nat.add_assoc, Nat.add_comm 1 j'] using hRecC

private theorem vca_cell_region_open
    (xEv : List CReal) (ySec : Nat → List (CReal → CReal))
    (zSec : Nat → List (CReal × CReal → CReal))
    (cx : VkCad3dComplexModel) (c : Nat)
    (yVals zVals : List CReal)
    (hYEq : ∀ (f : Nat), f % 2 ≠ 1 → ySec f = yVals.map fun v _ => v)
    (hZEq : ∀ (hc : c < cx.cells3.length),
      zSec (cx.cells3[c]'hc).baseId = zVals.map fun v _ => v) :
    ∀ q : Pt3, vkCad3dCellRegion xEv ySec zSec cx c q →
      ∃ r : CReal, (0 : CReal) < r ∧
        ∀ x : Pt3, Ball q r x → vkCad3dCellRegion xEv ySec zSec cx c x := by
  intro q hq; obtain ⟨hc, hb', hsec', hdim', hBase', hzL', hzH'⟩ := hq
  have hne1 : (cx.samples[(cx.cells3[c]'hc).baseId]'hb').fiberIdx % 2 ≠ 1 := by
    have := hBase'.1; omega
  have hWY := hYEq _ hne1
  have hWZ := hZEq hc
  obtain ⟨dx, hdxp, hdx⟩ := vca_open_1d_ball xEv
    ((cx.samples[(cx.cells3[c]'hc).baseId]'hb').fiberIdx / 2) q.1 hBase'.2.2.1.1 hBase'.2.2.1.2
  obtain ⟨dy, hdyp, hdy⟩ := vca_open_1d_ball yVals
    ((cx.samples[(cx.cells3[c]'hc).baseId]'hb').yPos / 2) q.2.1
    (fun h1 h2 => by
      have h := hBase'.2.2.2.1 h1 (by rw [hWY, List.length_map]; exact h2)
      rwa [vca_getElem_map_eq hWY _ _ h2] at h)
    (fun h2 => by
      have h := hBase'.2.2.2.2 (by rw [hWY, List.length_map]; exact h2)
      rwa [vca_getElem_map_eq hWY _ _ h2] at h)
  obtain ⟨dz, hdzp, hdz⟩ := vca_open_1d_ball zVals
    ((cx.cells3[c]'hc).stackPos / 2) q.2.2
    (fun h1 h2 => by
      have h := hzL' h1 (by rw [hWZ, List.length_map]; exact h2)
      rwa [vca_getElem_map_eq hWZ _ _ h2] at h)
    (fun h2 => by
      have h := hzH' (by rw [hWZ, List.length_map]; exact h2)
      rwa [vca_getElem_map_eq hWZ _ _ h2] at h)
  have hMin3 : ∃ r : CReal, (0 : CReal) < r ∧ r ≤ dx ∧ r ≤ dy ∧ r ≤ dz := by
    rcases CReal.le_total dx dy with h1 | h1 <;> rcases CReal.le_total dx dz with h2 | h2 <;>
      rcases CReal.le_total dy dz with h3 | h3
    · exact ⟨dx, hdxp, CReal.le_refl _, h1, h2⟩
    · exact ⟨dx, hdxp, CReal.le_refl _, h1, h2⟩
    · exact ⟨dz, hdzp, h2, CReal.le_trans h2 h1, CReal.le_refl _⟩
    · exact ⟨dz, hdzp, h2, h3, CReal.le_refl _⟩
    · exact ⟨dy, hdyp, h1, CReal.le_refl _, h3⟩
    · exact ⟨dz, hdzp, CReal.le_trans h3 h1, h3, CReal.le_refl _⟩
    · exact ⟨dy, hdyp, h1, CReal.le_refl _, h3⟩
    · exact ⟨dz, hdzp, h2, h3, CReal.le_refl _⟩
  obtain ⟨r, hrp, hr1, hr2, hr3⟩ := hMin3
  refine ⟨r, hrp, fun x hx => ?_⟩; unfold Ball distSq at hx
  have hSqLe : ∀ a d : CReal, (0 : CReal) < d → r ≤ d → a * a < r * r → a * a < d * d :=
    fun a d hdp hrd ha => by
      have := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hrd hrp.1)
        (CReal.mul_le_mul_of_nonneg_right hrd hdp.1); grind
  have hx' := hdx x.1 (hSqLe _ dx hdxp hr1 (by
    have := CReal.sq_nonneg (q.2.1 - x.2.1); have := CReal.sq_nonneg (q.2.2 - x.2.2); grind))
  have hy' := hdy x.2.1 (hSqLe _ dy hdyp hr2 (by
    have := CReal.sq_nonneg (q.1 - x.1); have := CReal.sq_nonneg (q.2.2 - x.2.2); grind))
  have hz' := hdz x.2.2 (hSqLe _ dz hdzp hr3 (by
    have := CReal.sq_nonneg (q.1 - x.1); have := CReal.sq_nonneg (q.2.1 - x.2.1); grind))
  refine ⟨hc, hb', hsec', hdim', ⟨hBase'.1, hBase'.2.1, hx', ?_, ?_⟩, ?_, ?_⟩
  · intro h1 h2
    have h2' : (cx.samples[(cx.cells3[c]'hc).baseId]'hb').yPos / 2 - 1 < yVals.length := by
      rw [hWY, List.length_map] at h2; exact h2
    rw [vca_getElem_map_eq hWY _ h2 h2']; exact hy'.1 h1 h2'
  · intro h2
    have h2' : (cx.samples[(cx.cells3[c]'hc).baseId]'hb').yPos / 2 < yVals.length := by
      rw [hWY, List.length_map] at h2; exact h2
    rw [vca_getElem_map_eq hWY _ h2 h2']; exact hy'.2 h2'
  · intro h1 h2
    have h2' : (cx.cells3[c]'hc).stackPos / 2 - 1 < zVals.length := by
      rw [hWZ, List.length_map] at h2; exact h2
    rw [vca_getElem_map_eq hWZ _ h2 h2']; exact hz'.1 h1 h2'
  · intro h2
    have h2' : (cx.cells3[c]'hc).stackPos / 2 < zVals.length := by
      rw [hWZ, List.length_map] at h2; exact h2
    rw [vca_getElem_map_eq hWZ _ h2 h2']; exact hz'.2 h2'

private theorem vca_base2d_dim2_eq (fs : List VkCad3dFiber2DInModel) (j : Nat)
    (h1 : j < (vkCad3dBuildBase2D fs).1.length)
    (h2 : j < (vkCad3dBuildBase2D fs).2.length) :
    ((vkCad3dBuildBase2D fs).1[j]'h1).dim2 = ((vkCad3dBuildBase2D fs).2[j]'h2).dim2 := by
  have hAux : ∀ (l : List VkCad3dFiber2DInModel) (fi bs j : Nat)
      (h1 : j < (vkCad3dBuildBase2DAux l fi bs).1.length)
      (h2 : j < (vkCad3dBuildBase2DAux l fi bs).2.length),
      ((vkCad3dBuildBase2DAux l fi bs).1[j]'h1).dim2 =
        ((vkCad3dBuildBase2DAux l fi bs).2[j]'h2).dim2 := by
    intro l; induction l with
    | nil => intro _ _ _ h1; simp [vkCad3dBuildBase2DAux] at h1
    | cons a r ih =>
      intro fi bs j h1 h2; dsimp only [vkCad3dBuildBase2DAux] at h1 h2 ⊢
      by_cases hlt : j < 2 * a.yVals.length + 1
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_map, List.getElem_map]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
        simp only [List.length_map, List.length_range]
        exact ih _ _ (j - (2 * a.yVals.length + 1)) (by simp at h1; omega) (by simp at h2; omega)
  exact hAux fs 0 0 j h1 h2

private theorem vca_find_cell_in_wf {base1 : List AtotalBaseCell2DModel}
    {cells : List AtotalCadCell3Model} {adjs : List AtotalCadAdjModel}
    (hWf : AtotalCadWf base1 cells adjs) {c : Nat} (hc : c < cells.length) :
    ∃ (b0 : Nat) (hb0 : b0 < base1.length) (k0 : Nat),
      k0 < (base1[b0]'hb0).stackLen ∧ c = (base1[b0]'hb0).stackFirst + k0 := by
  have hBaseWf := hWf.2.2.2.2.2.1; have hSum := hWf.2.2.2.2.2.2.1
  have hFind : ∀ n (_hn : n ≤ base1.length), c < atotalStackPrefixSum base1 n →
      ∃ (b : Nat) (hb : b < base1.length) (k : Nat),
        k < (base1[b]'hb).stackLen ∧ c = (base1[b]'hb).stackFirst + k := by
    intro n; induction n with
    | zero => intro _ hlt; simp [atotalStackPrefixSum] at hlt
    | succ m ih =>
      intro hm hlt
      have hmLt : m < base1.length := by omega
      have hStep : atotalStackPrefixSum base1 (m + 1) =
          atotalStackPrefixSum base1 m + (base1[m]'hmLt).stackLen := by
        change atotalStackPrefixSum base1 m +
            (match base1[m]? with | none => 0 | some b => b.stackLen) = _
        rw [List.getElem?_eq_getElem hmLt]
      rw [hStep] at hlt
      by_cases hltm : c < atotalStackPrefixSum base1 m
      · exact ih (by omega) hltm
      · have hbm := hBaseWf m hmLt
        have hsf : (base1[m]'hmLt).stackFirst = atotalStackPrefixSum base1 m := hbm.2.2.2.1
        exact ⟨m, hmLt, c - atotalStackPrefixSum base1 m, by omega, by rw [hsf]; omega⟩
  exact hFind base1.length (Nat.le_refl _) (by rw [hSum]; exact hc)

private theorem vca_lift_one_cell_zLoHi {solA solB : VkabSolidDescModel}
    {sm : VkCad3dBaseSample2DModel} {zRoots : List VkCad3dZRootModel}
    {b0 sf k0 : Nat} {cl : AtotalCadCell3Model}
    (hOne : vkCad3dLiftOneCell solA solB sm zRoots b0 sf k0 = some cl)
    (hk0Pos : 0 < k0) (hk0Lt : k0 + 1 < 2 * zRoots.length + 1) (hk0Ev : k0 % 2 = 0)
    (h1 : k0 / 2 - 1 < zRoots.length) (h2 : k0 / 2 < zRoots.length) :
    cl.zLo = (zRoots[k0 / 2 - 1]'h1).zVal ∧ cl.zHi = (zRoots[k0 / 2]'h2).zVal := by
  unfold vkCad3dLiftOneCell at hOne; dsimp only at hOne
  have hk0Ne0 : k0 ≠ 0 := Nat.ne_of_gt hk0Pos
  have hk0NeL : k0 + 1 ≠ 2 * zRoots.length + 1 := Nat.ne_of_lt hk0Lt
  have hk0E : k0 % 2 ≠ 1 := fun h => by rw [hk0Ev] at h; cases h
  simp only [hk0Ne0, hk0NeL, hk0E, ↓reduceIte] at hOne
  split at hOne
  · cases hOne
  · simp only [Option.some.injEq] at hOne; rw [← hOne]; dsimp only
    rw [vca_getD_eq_getElem zRoots (k0 / 2 - 1) h1, vca_getD_eq_getElem zRoots (k0 / 2) h2]
    exact ⟨rfl, rfl⟩

private theorem vca_planar_plane_sign_gen {solA solB : VkabSolidDescModel}
    (hPlA : ∀ s ∈ solA.surfs, VkCad3dAxisPlane s)
    (hPlB : ∀ s ∈ solB.surfs, VkCad3dAxisPlane s)
    (xInts yInts : List Int) (zRoots : List VkCad3dZRootModel)
    (xEv : List CReal) (ySec : Nat → List (CReal → CReal))
    (zSec : Nat → List (CReal × CReal → CReal))
    (cx : VkCad3dComplexModel) (c : Nat) (p0 : Pt3)
    (hc : c < cx.cells3.length)
    (hWX : xEv = xInts.map fun (v : Int) => CReal.ofRat (v : Rat))
    (hxInc : ∀ i j (hi : i < xEv.length) (hj : j < xEv.length), i < j → xEv[i]'hi < xEv[j]'hj)
    (hXMem : ∀ s ∈ solA.surfs ++ solB.surfs, s.cx ∈ xInts)
    (hWYAll : ∀ f, f % 2 ≠ 1 →
      ySec f = (yInts.map fun (v : Int) => CReal.ofRat (v : Rat)).map fun v _ => v)
    (hYInc : ∀ i j (hi : i < yInts.length) (hj : j < yInts.length), i < j →
      yInts[i]'hi < yInts[j]'hj)
    (hYMem : ∀ s ∈ solA.surfs ++ solB.surfs, s.wy ≠ 0 → s.cy ∈ yInts)
    (hZSecEq : zSec (cx.cells3[c]'hc).baseId =
      (zRoots.map fun (r : VkCad3dZRootModel) => CReal.ofRat (r.zVal : Rat)).map fun v _ => v)
    (hZInc : ∀ i j (hi : i < zRoots.length) (hj : j < zRoots.length),
      i < j → (zRoots[i]'hi).zVal < (zRoots[j]'hj).zVal)
    (hZMem : ∀ s ∈ solA.surfs ++ solB.surfs, s.wz ≠ 0 → ∃ r ∈ zRoots, r.zVal = s.cz)
    (hSB : ∀ (hb1 : (cx.cells3[c]'hc).baseId < cx.samples.length),
      (cx.samples[(cx.cells3[c]'hc).baseId]'hb1).fiberIdx / 2 ≤ xEv.length ∧
      ((cx.samples[(cx.cells3[c]'hc).baseId]'hb1).fiberIdx % 2 = 0 →
        (cx.samples[(cx.cells3[c]'hc).baseId]'hb1).yPos / 2 ≤
          (ySec (cx.samples[(cx.cells3[c]'hc).baseId]'hb1).fiberIdx).length))
    (hSpLe : (cx.cells3[c]'hc).stackPos / 2 ≤ zRoots.length)
    (hP0In : vkCad3dCellRegion xEv ySec zSec cx c p0) :
    ∀ s ∈ solA.surfs ++ solB.surfs, ∀ q : Pt3,
      vkCad3dCellRegion xEv ySec zSec cx c q →
      (vkabSurfEvalReal s q < (0 : CReal) ↔ vkabSurfEvalReal s p0 < (0 : CReal)) ∧
      ((0 : CReal) < vkabSurfEvalReal s q ↔ (0 : CReal) < vkabSurfEvalReal s p0) := by
  intro s hs q hq
  have hAx : VkCad3dAxisPlane s := (List.mem_append.mp hs).elim (hPlA s) (hPlB s)
  obtain ⟨_, hb1, _, _, hB1, hzL1, hzH1⟩ := hq
  obtain ⟨_, _, _, _, hB0, hzL0, hzH0⟩ := hP0In
  unfold vkabSurfEvalReal; simp only [hAx.2.1, ↓reduceIte]
  have h0R : CReal.ofRat ((0 : Int) : Rat) = (0 : CReal) := rfl
  rcases hAx.2.2.2.2.2.2.2.2.2 with ⟨hwy, hwz, hwx⟩ | ⟨hwx, hwz, hwy⟩ | ⟨hwx, hwy, hwz⟩
  · simp only [hwy, hwz, h0R, CReal.mul_zero, CReal.add_zero]
    have hS := vca_sub_sign_iff (vca_same_1d_side xEv
      ((cx.samples[(cx.cells3[c]'hc).baseId]'hb1).fiberIdx / 2) q.1 p0.1
      (CReal.ofRat (s.cx : Rat)) (hSB hb1).1
      (by rw [hWX]; exact List.mem_map.mpr ⟨s.cx, hXMem s hs, rfl⟩)
      hB1.2.2.1.1 hB1.2.2.1.2 hB0.2.2.1.1 hB0.2.2.1.2 hxInc)
    exact vca_sign_mul _ _ (CReal.ofRat (s.wx : Rat))
      (fun h => hwx (Rat.intCast_inj.mp (CReal.ofRat_inj.mp h))) hS.1 hS.2
  · simp only [hwx, hwz, h0R, CReal.mul_zero, CReal.zero_add, CReal.add_zero]
    have hne1 : (cx.samples[(cx.cells3[c]'hc).baseId]'hb1).fiberIdx % 2 ≠ 1 :=
      fun h => by rw [hB1.1] at h; cases h
    have hWY := hWYAll (cx.samples[(cx.cells3[c]'hc).baseId]'hb1).fiberIdx hne1
    have hYL : (ySec (cx.samples[(cx.cells3[c]'hc).baseId]'hb1).fiberIdx).length =
        (yInts.map fun (v : Int) => CReal.ofRat (v : Rat)).length := by rw [hWY, List.length_map]
    have hJLe : (cx.samples[(cx.cells3[c]'hc).baseId]'hb1).yPos / 2 ≤
        (yInts.map fun (v : Int) => CReal.ofRat (v : Rat)).length := by
      rw [← hYL]; exact (hSB hb1).2 hB1.1
    have hS := vca_sub_sign_iff (vca_same_1d_side (yInts.map fun (v : Int) => CReal.ofRat (v : Rat))
      ((cx.samples[(cx.cells3[c]'hc).baseId]'hb1).yPos / 2) q.2.1 p0.2.1
      (CReal.ofRat (s.cy : Rat)) hJLe
      (List.mem_map.mpr ⟨s.cy, hYMem s hs hwy, rfl⟩)
      (fun h1 h2 => by
        have h := hB1.2.2.2.1 h1 (by rw [hWY, List.length_map]; exact h2)
        rwa [vca_getElem_map_eq hWY _ _ h2] at h)
      (fun h2 => by
        have h := hB1.2.2.2.2 (by rw [hWY, List.length_map]; exact h2)
        rwa [vca_getElem_map_eq hWY _ _ h2] at h)
      (fun h1 h2 => by
        have h := hB0.2.2.2.1 h1 (by rw [hWY, List.length_map]; exact h2)
        rwa [vca_getElem_map_eq hWY _ _ h2] at h)
      (fun h2 => by
        have h := hB0.2.2.2.2 (by rw [hWY, List.length_map]; exact h2)
        rwa [vca_getElem_map_eq hWY _ _ h2] at h)
      (fun a b ha hb hab => by
        simp only [List.getElem_map]
        exact (vca_ofRat_lt_iff _ _).mpr (Rat.intCast_lt_intCast.mpr
          (hYInc a b (by simpa using ha) (by simpa using hb) hab))))
    exact vca_sign_mul _ _ (CReal.ofRat (s.wy : Rat))
      (fun h => hwy (Rat.intCast_inj.mp (CReal.ofRat_inj.mp h))) hS.1 hS.2
  · simp only [hwx, hwy, h0R, CReal.mul_zero, CReal.zero_add, CReal.add_zero]
    obtain ⟨rz, hrz, hrzEq⟩ := hZMem s hs hwz
    have hS := vca_sub_sign_iff (vca_same_1d_side
      (zRoots.map fun (r : VkCad3dZRootModel) => CReal.ofRat (r.zVal : Rat))
      ((cx.cells3[c]'hc).stackPos / 2) q.2.2 p0.2.2
      (CReal.ofRat (s.cz : Rat)) (by rw [List.length_map]; exact hSpLe)
      (List.mem_map.mpr ⟨rz, hrz, by rw [hrzEq]⟩)
      (fun h1 h2 => by
        have h := hzL1 h1 (by rw [hZSecEq, List.length_map]; exact h2)
        rwa [vca_getElem_map_eq hZSecEq _ _ h2] at h)
      (fun h2 => by
        have h := hzH1 (by rw [hZSecEq, List.length_map]; exact h2)
        rwa [vca_getElem_map_eq hZSecEq _ _ h2] at h)
      (fun h1 h2 => by
        have h := hzL0 h1 (by rw [hZSecEq, List.length_map]; exact h2)
        rwa [vca_getElem_map_eq hZSecEq _ _ h2] at h)
      (fun h2 => by
        have h := hzH0 (by rw [hZSecEq, List.length_map]; exact h2)
        rwa [vca_getElem_map_eq hZSecEq _ _ h2] at h)
      (fun a b ha hb hab => by
        simp only [List.getElem_map]
        exact (vca_ofRat_lt_iff _ _).mpr (Rat.intCast_lt_intCast.mpr
          (hZInc a b (by simpa using ha) (by simpa using hb) hab))))
    exact vca_sign_mul _ _ (CReal.ofRat (s.wz : Rat))
      (fun h => hwz (Rat.intCast_inj.mp (CReal.ofRat_inj.mp h))) hS.1 hS.2

private theorem vca_delin_unbounded_out
    {solA solB : VkabSolidDescModel}
    (xEv : List CReal) (ySec : Nat → List (CReal → CReal))
    (zSec : Nat → List (CReal × CReal → CReal))
    (cx : VkCad3dComplexModel) (c : Nat) (hc : c < cx.cells3.length)
    (zRoots : List VkCad3dZRootModel) (hzPos : 0 < zRoots.length)
    (hZSecEq : zSec (cx.cells3[c]'hc).baseId = zRoots.map fun r _ => CReal.ofRat (r.zVal : Rat))
    (hBcStackLen : (cx.base.getD (cx.cells3[c]'hc).baseId default).stackLen = 2 * zRoots.length + 1)
    (hBnd : ∀ p : Pt3,
      p.2.2 < CReal.ofRat ((zRoots.getD 0 default).zVal : Rat) ∨
      CReal.ofRat ((zRoots.getD (zRoots.length - 1) default).zVal : Rat) < p.2.2 →
      ¬ vkabSolidSet3 solA p ∧ ¬ vkabSolidSet3 solB p) :
    (cx.cells3[c]'hc).stackPos = 0 ∨
      (cx.cells3[c]'hc).stackPos + 1 = (cx.base.getD (cx.cells3[c]'hc).baseId default).stackLen →
    ∀ p : Pt3, vkCad3dCellRegion xEv ySec zSec cx c p →
      ¬ vkabSolidSet3 solA p ∧ ¬ vkabSolidSet3 solB p := by
  intro hUnb p hp
  obtain ⟨_, _, _, _, _, hzLo, hzHi⟩ := hp; rw [hZSecEq] at hzLo hzHi
  rcases hUnb with h0 | h0
  · have hlt := hzHi (by rw [h0, Nat.zero_div, List.length_map]; exact hzPos)
    simp only [List.getElem_map] at hlt
    rw [vca_getElem_congr zRoots (i := (cx.cells3[c]'hc).stackPos / 2) (j := 0)
      (by rw [h0, Nat.zero_div]; exact hzPos) hzPos (by rw [h0])] at hlt
    refine hBnd p (Or.inl ?_); rw [vca_getD_eq_getElem zRoots 0 hzPos]; exact hlt
  · have hSpEq : (cx.cells3[c]'hc).stackPos + 1 = 2 * zRoots.length + 1 := h0.trans hBcStackLen
    have hSpVal : (cx.cells3[c]'hc).stackPos = 2 * zRoots.length := Nat.add_right_cancel hSpEq
    have hDiv : (cx.cells3[c]'hc).stackPos / 2 = zRoots.length := by
      rw [hSpVal]; exact Nat.mul_div_right _ (by decide)
    have hgt := hzLo (by rw [hDiv]; exact hzPos)
      (by rw [List.length_map, hDiv]; exact Nat.sub_lt hzPos Nat.zero_lt_one)
    simp only [List.getElem_map] at hgt
    rw [vca_getElem_congr zRoots (i := (cx.cells3[c]'hc).stackPos / 2 - 1) (j := zRoots.length - 1)
      (by rw [hDiv]; exact Nat.sub_lt hzPos Nat.zero_lt_one) (Nat.sub_lt hzPos Nat.zero_lt_one)
      (congrArg (· - 1) hDiv)] at hgt
    refine hBnd p (Or.inr ?_)
    rw [vca_getD_eq_getElem zRoots (zRoots.length - 1) (Nat.sub_lt hzPos Nat.zero_lt_one)]
    exact hgt

private theorem vca_planar_zMem {solA solB : VkabSolidDescModel}
    (hPlA : ∀ s ∈ solA.surfs, VkCad3dAxisPlane s)
    (hPlB : ∀ s ∈ solB.surfs, VkCad3dAxisPlane s) :
    let zRoots := vkCad3dSortDedupZRoots
      (vkCad3dCollectCellZ solA 0 0 ++ vkCad3dCollectCellZ solB 0 0)
    ∀ s ∈ solA.surfs ++ solB.surfs, s.wz ≠ 0 → ∃ r ∈ zRoots, r.zVal = s.cz := by
  have hZStrict := vkCad3d_sort_dedup_zroots_strict
    (vkCad3dCollectCellZ solA 0 0 ++ vkCad3dCollectCellZ solB 0 0)
  dsimp only; intro s hs hwz; refine (hZStrict.2.2.1 s.cz).mpr ?_
  have hAx : VkCad3dAxisPlane s := (List.mem_append.mp hs).elim (hPlA s) (hPlB s)
  have hInS := (vkCad3d_quad_z_roots_sound_and_complete (sxQ := 0) (syQ :=
    0) hAx.1 (by omega) (by omega)).1 hAx hwz |>.2
  rcases List.mem_append.mp hs with hsA | hsB
  · exact ⟨{ zVal := s.cz, surfId := s.surfId },
      List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨s, hsA, hInS⟩)), rfl⟩
  · exact ⟨{ zVal := s.cz, surfId := s.surfId },
      List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨s, hsB, hInS⟩)), rfl⟩

private theorem vca_mk_cellRegion
    (xEv : List CReal) (ySec : Nat → List (CReal → CReal))
    (zSec : Nat → List (CReal × CReal → CReal))
    (base1 : List AtotalBaseCell2DModel) (samps : List VkCad3dBaseSample2DModel)
    (cells : List AtotalCadCell3Model)
    (adjs : List AtotalCadAdjModel) (sheets : List AtotalSheetModel)
    (c : Nat) (p0 : Pt3) (hc : c < cells.length)
    (hb : (cells[c]'hc).baseId < samps.length)
    (hsec : (cells[c]'hc).isSection = 0)
    (hdim : (samps[(cells[c]'hc).baseId]'hb).dim2 = 2)
    (hBase : vkCad3dOpenBaseRegion xEv ySec
      (samps[(cells[c]'hc).baseId]'hb).fiberIdx
      (samps[(cells[c]'hc).baseId]'hb).yPos p0.1 p0.2.1)
    (hL : ∀ (_ : 0 < (cells[c]'hc).stackPos / 2)
      (hlt : (cells[c]'hc).stackPos / 2 - 1 < (zSec (cells[c]'hc).baseId).length),
      ((zSec (cells[c]'hc).baseId)[(cells[c]'hc).stackPos / 2 - 1]'hlt) (p0.1, p0.2.1) < p0.2.2)
    (hH : ∀ (hhi : (cells[c]'hc).stackPos / 2 < (zSec (cells[c]'hc).baseId).length),
      p0.2.2 < ((zSec (cells[c]'hc).baseId)[(cells[c]'hc).stackPos / 2]'hhi) (p0.1, p0.2.1)) :
    vkCad3dCellRegion xEv ySec zSec
      { base := base1, samples := samps, cells3 := cells, adjs := adjs, sheets := sheets } c p0 :=
  ⟨hc, hb, hsec, hdim, hBase, hL, hH⟩

private theorem vca_planar_delin_p0_in {solA solB : VkabSolidDescModel}
    (hPair : VkCad3dAutoPlanarPairValid solA solB)
    (base1 : List AtotalBaseCell2DModel) (cells : List AtotalCadCell3Model)
    (adjs : List AtotalCadAdjModel) (sheets : List AtotalSheetModel)
    (c b0 k0 : Nat) (hc' : c < cells.length)
    (hbEq : (cells[c]'hc').baseId = b0)
    (hspEq : (cells[c]'hc').stackPos = k0)
    (hSec0 : (cells[c]'hc').isSection = 0)
    (hEven : (cells[c]'hc').stackPos % 2 = 0)
    (hPos' : 0 < (cells[c]'hc').stackPos)
    (hLtZ : (cells[c]'hc').stackPos + 1 < 2 * (vkCad3dSortDedupZRoots
      (vkCad3dCollectCellZ solA 0 0 ++ vkCad3dCollectCellZ solB 0 0)).length + 1)
    (hbs0 : b0 < (vkCad3dBuildBase2D (vkCad3dBuildAutonomousFibers solA solB
      (vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])))).2.length)
    (hSmDim2 : ((vkCad3dBuildBase2D (vkCad3dBuildAutonomousFibers solA solB
      (vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])))).2[b0]'hbs0).dim2 = 2)
    (hZSecEq : (vcaPlanarWitness hPair).zSec (cells[c]'hc').baseId =
      (vkCad3dSortDedupZRoots (vkCad3dCollectCellZ solA 0 0 ++ vkCad3dCollectCellZ solB 0 0)).map
        fun r _ => CReal.ofRat (r.zVal : Rat))
    {sf : Nat}
    (hOne : vkCad3dLiftOneCell solA solB
      ((vkCad3dBuildBase2D (vkCad3dBuildAutonomousFibers solA solB
        (vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])))).2.getD b0 default)
      (vkCad3dSortDedupZRoots (vkCad3dCollectCellZ solA 0 0 ++ vkCad3dCollectCellZ solB 0 0))
      b0 sf k0 = some (cells[c]'hc')) :
    let samps := (vkCad3dBuildBase2D (vkCad3dBuildAutonomousFibers solA solB
      (vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])))).2
    let cx : VkCad3dComplexModel :=
      { base := base1, samples := samps, cells3 := cells, adjs := adjs, sheets := sheets }
    let w := vcaPlanarWitness hPair
    let cl := cells[c]'hc'
    let sm := samps.getD cl.baseId default
    let p0 := vkCad3dRatPt3ToPt3 { xQ := sm.sxQ, yQ := sm.syQ, zQ := cl.zLo + cl.zHi, q := 2 }
    vkCad3dCellRegion w.xEv w.ySec w.zSec cx c p0 := by
  have hBaseInfo := vca_planar_base_samples_in_region hPair
  let w := vcaPlanarWitness hPair
  let zRoots :=
    vkCad3dSortDedupZRoots (vkCad3dCollectCellZ solA 0 0 ++ vkCad3dCollectCellZ solB 0 0)
  let samps := (vkCad3dBuildBase2D (vkCad3dBuildAutonomousFibers solA solB
    (vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])))).2
  let cl := cells[c]'hc'
  let sm := samps.getD cl.baseId default
  have hSmEq : sm = samps[b0]'hbs0 := by
    dsimp only [sm]; rw [hbEq]; exact vca_getD_eq_getElem samps b0 hbs0
  have hZStrict := vkCad3d_sort_dedup_zroots_strict
    (vkCad3dCollectCellZ solA 0 0 ++ vkCad3dCollectCellZ solB 0 0)
  have hk0Pos : 0 < k0 := hspEq ▸ hPos'
  have hk0LtZ : k0 + 1 < 2 * zRoots.length + 1 := hspEq ▸ hLtZ
  have hk0Ev : k0 % 2 = 0 := hspEq ▸ hEven
  obtain ⟨hIdx1, hIdx2, hIdx3⟩ := vca_mid_idx_lt k0 zRoots.length hk0Pos hk0Ev hk0LtZ
  have hZLoHi := vca_lift_one_cell_zLoHi hOne hk0Pos hk0LtZ hk0Ev hIdx1 hIdx2
  have hMidZ :
      CReal.ofRat ((zRoots[k0 / 2 - 1]'hIdx1).zVal : Rat) <
        CReal.ofRat ((cl.zLo + cl.zHi : Int) : Rat) / (2 : CReal) ∧
      CReal.ofRat ((cl.zLo + cl.zHi : Int) : Rat) / (2 : CReal) <
        CReal.ofRat ((zRoots[k0 / 2]'hIdx2).zVal : Rat) := by
    rw [hZLoHi.1, hZLoHi.2]
    exact vca_half_between _ _ (hZStrict.2.2.2 (k0 / 2 - 1) (k0 / 2) hIdx1 hIdx2 hIdx3)
  let p0 := vkCad3dRatPt3ToPt3 { xQ := sm.sxQ, yQ := sm.syQ, zQ := cl.zLo + cl.zHi, q := 2 }
  have hP0Eq : p0 = (CReal.ofRat (sm.sxQ : Rat) / (2 : CReal),
      CReal.ofRat (sm.syQ : Rat) / (2 : CReal),
      CReal.ofRat ((cl.zLo + cl.zHi : Int) : Rat) / (2 : CReal)) :=
    vca_ratPt3_q2 sm.sxQ sm.syQ (cl.zLo + cl.zHi) 2 rfl
  have hbClS : cl.baseId < samps.length := hbEq.symm ▸ hbs0
  have hSmBId : samps[cl.baseId]'hbClS = samps[b0]'hbs0 :=
    vca_getElem_congr samps hbClS hbs0 hbEq
  have hWZ0 : w.zSec cl.baseId =
      (zRoots.map fun (r : VkCad3dZRootModel) => CReal.ofRat (r.zVal : Rat)).map fun v _ => v := by
    rw [hZSecEq, List.map_map]; rfl
  refine vca_mk_cellRegion w.xEv w.ySec w.zSec base1 samps cells adjs sheets
    c p0 hc' hbClS hSec0 (by rw [hSmBId]; exact hSmDim2)
    (by rw [hSmBId, hP0Eq, hSmEq]; exact (hBaseInfo b0 hbs0).2.2.2.2.2 hSmDim2) ?_ ?_
  · intro _ hlt'
    have hltZ' : cl.stackPos / 2 - 1 < (zRoots.map fun r => CReal.ofRat (r.zVal : Rat)).length := by
      rw [hWZ0, List.length_map] at hlt'; exact hlt'
    rw [vca_getElem_map_eq hWZ0 _ hlt' hltZ', List.getElem_map,
      vca_getElem_congr zRoots (i := cl.stackPos / 2 - 1) (j := k0 / 2 - 1)
        (by rw [List.length_map] at hltZ'; exact hltZ') hIdx1 (by rw [hspEq]), hP0Eq]
    exact hMidZ.1
  · intro hhi'
    have hhiZ' : cl.stackPos / 2 < (zRoots.map fun r => CReal.ofRat (r.zVal : Rat)).length := by
      rw [hWZ0, List.length_map] at hhi'; exact hhi'
    rw [vca_getElem_map_eq hWZ0 _ hhi' hhiZ', List.getElem_map,
      vca_getElem_congr zRoots (i := cl.stackPos / 2) (j := k0 / 2)
        (by rw [List.length_map] at hhiZ'; exact hhiZ') hIdx2 (by rw [hspEq]), hP0Eq]
    exact hMidZ.2

private theorem vca_planar_delin_bounded {solA solB : VkabSolidDescModel}
    (hPair : VkCad3dAutoPlanarPairValid solA solB)
    (base1 : List AtotalBaseCell2DModel) (cells : List AtotalCadCell3Model)
    (adjs : List AtotalCadAdjModel) (sheets : List AtotalSheetModel)
    (c b0 k0 : Nat) (hc' : c < cells.length)
    (hbEq : (cells[c]'hc').baseId = b0)
    (hspEq : (cells[c]'hc').stackPos = k0)
    (hSec0 : (cells[c]'hc').isSection = 0)
    (hEven : (cells[c]'hc').stackPos % 2 = 0)
    (hPos' : 0 < (cells[c]'hc').stackPos)
    (hLtZ : (cells[c]'hc').stackPos + 1 < 2 * (vkCad3dSortDedupZRoots
      (vkCad3dCollectCellZ solA 0 0 ++ vkCad3dCollectCellZ solB 0 0)).length + 1)
    (hbs0 : b0 < (vkCad3dBuildBase2D (vkCad3dBuildAutonomousFibers solA solB
      (vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])))).2.length)
    (hSmDim2 : ((vkCad3dBuildBase2D (vkCad3dBuildAutonomousFibers solA solB
      (vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])))).2[b0]'hbs0).dim2 = 2)
    (hZSecEq : (vcaPlanarWitness hPair).zSec (cells[c]'hc').baseId =
      (vkCad3dSortDedupZRoots (vkCad3dCollectCellZ solA 0 0 ++ vkCad3dCollectCellZ solB 0 0)).map
        fun r _ => CReal.ofRat (r.zVal : Rat))
    {sf : Nat}
    (hOne : vkCad3dLiftOneCell solA solB
      ((vkCad3dBuildBase2D (vkCad3dBuildAutonomousFibers solA solB
        (vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])))).2.getD b0 default)
      (vkCad3dSortDedupZRoots (vkCad3dCollectCellZ solA 0 0 ++ vkCad3dCollectCellZ solB 0 0))
      b0 sf k0 = some (cells[c]'hc')) :
    let samps := (vkCad3dBuildBase2D (vkCad3dBuildAutonomousFibers solA solB
      (vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])))).2
    let cx : VkCad3dComplexModel :=
      { base := base1, samples := samps, cells3 := cells, adjs := adjs, sheets := sheets }
    let w := vcaPlanarWitness hPair
    let cl := cells[c]'hc'
    let sm := samps.getD cl.baseId default
    let p0 := vkCad3dRatPt3ToPt3 { xQ := sm.sxQ, yQ := sm.syQ, zQ := cl.zLo + cl.zHi, q := 2 }
    vkCad3dCellRegion w.xEv w.ySec w.zSec cx c p0 ∧
    (∀ p : Pt3, vkCad3dCellRegion w.xEv w.ySec w.zSec cx c p →
      (vkabSolidSet3 solA p ↔ vkabSolidSet3 solA p0) ∧
      (vkabSolidSet3 solB p ↔ vkabSolidSet3 solB p0)) ∧
    (∀ s ∈ solA.surfs, ∀ p : Pt3, vkCad3dCellRegion w.xEv w.ySec w.zSec cx c p →
      vkabSurfEvalReal s p ≠ (0 : CReal)) ∧
    (∀ s ∈ solB.surfs, ∀ p : Pt3, vkCad3dCellRegion w.xEv w.ySec w.zSec cx c p →
      vkabSurfEvalReal s p ≠ (0 : CReal)) := by
  have hFibAll := vkCad3d_autonomous_fibers_valid_and_complete hPair
  have hSBAll := vca_planar_samp_bounds hPair
  have hP0In := vca_planar_delin_p0_in hPair base1 cells adjs sheets c b0 k0 hc' hbEq hspEq
    hSec0 hEven hPos' hLtZ hbs0 hSmDim2 hZSecEq hOne
  let w := vcaPlanarWitness hPair
  have hPair0 := hPair
  obtain ⟨hSolA, hSolB, _, _, hPlA, hPlB, hNoSlA, hNoSlB, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    hPair
  let evs := vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])
  let yInts := vkCad3dSortDedupI64 (vkCad3dCollectFiberY solA 0 ++ vkCad3dCollectFiberY solB 0)
  let zRoots :=
    vkCad3dSortDedupZRoots (vkCad3dCollectCellZ solA 0 0 ++ vkCad3dCollectCellZ solB 0 0)
  let samps := (vkCad3dBuildBase2D (vkCad3dBuildAutonomousFibers solA solB evs)).2
  let cx : VkCad3dComplexModel :=
    { base := base1, samples := samps, cells3 := cells, adjs := adjs, sheets := sheets }
  let cl := cells[c]'hc'
  let sm := samps.getD cl.baseId default
  let p0 := vkCad3dRatPt3ToPt3 { xQ := sm.sxQ, yQ := sm.syQ, zQ := cl.zLo + cl.zHi, q := 2 }
  have hYStrict := vkCad3d_sort_dedup_i64_strict
    (vkCad3dCollectFiberY solA 0 ++ vkCad3dCollectFiberY solB 0)
  have hZStrict := vkCad3d_sort_dedup_zroots_strict
    (vkCad3dCollectCellZ solA 0 0 ++ vkCad3dCollectCellZ solB 0 0)
  have hSpLeZ : cl.stackPos / 2 ≤ zRoots.length :=
    vca_div2_le cl.stackPos zRoots.length (Nat.lt_of_succ_lt hLtZ)
  have hWZ0 : w.zSec cl.baseId =
      (zRoots.map fun (r : VkCad3dZRootModel) => CReal.ofRat (r.zVal : Rat)).map fun v _ => v := by
    rw [hZSecEq, List.map_map]; rfl
  have hCellNz : ∀ p : Pt3, vkCad3dCellRegion w.xEv w.ySec w.zSec cx c p →
      ∀ s ∈ solA.surfs ++ solB.surfs, vkabSurfEvalReal s p ≠ (0 : CReal) := by
    intro p hp s hs; obtain ⟨_, hb1, _, _, hB, hzL, hzH⟩ := hp
    have hSB := hSBAll cl.baseId hb1
    exact vca_planar_open_box_no_zero hPair0 _ _ (cl.stackPos / 2) p
      hSB.2.1 (hSB.2.2 hB.1) hSpLeZ hB
      (fun h1 h2 => by
        have h := hzL h1 (by rw [hZSecEq, List.length_map]; exact h2)
        rwa [vca_getElem_map_eq hZSecEq _ _ h2] at h)
      (fun h2 => by
        have h := hzH (by rw [hZSecEq, List.length_map]; exact h2)
        rwa [vca_getElem_map_eq hZSecEq _ _ h2] at h) s hs
  have hROpen : ∀ q : Pt3, vkCad3dCellRegion w.xEv w.ySec w.zSec cx c q →
      ∃ r : CReal, (0 : CReal) < r ∧
        ∀ x : Pt3, Ball q r x → vkCad3dCellRegion w.xEv w.ySec w.zSec cx c x :=
    vca_cell_region_open w.xEv w.ySec w.zSec cx c
      (yInts.map fun (v : Int) => CReal.ofRat (v : Rat))
      (zRoots.map fun (r : VkCad3dZRootModel) => CReal.ofRat (r.zVal : Rat))
      (fun f hne1 => by
        rw [vca_planarWitness_ySec hPair0 f]; simp only [hne1, ↓reduceIte, List.map_map]; rfl)
      (fun _ => hWZ0)
  have hPlaneSign := vca_planar_plane_sign_gen hPlA hPlB
    (vkCad3dSortDedupI64 (vkCad3dExtractXInts evs)) yInts zRoots
    w.xEv w.ySec w.zSec cx c p0 hc'
    (vca_planarWitness_xEv hPair0) w.hxInc hFibAll.2.2.1
    (fun f hne1 => by
      rw [vca_planarWitness_ySec hPair0 f]; simp only [hne1, ↓reduceIte, List.map_map]; rfl)
    hYStrict.2.2.2 hFibAll.2.2.2.2
    hWZ0 hZStrict.2.2.2 (vca_planar_zMem hPlA hPlB)
    (fun hb1 => ⟨(hSBAll cl.baseId hb1).2.1, (hSBAll cl.baseId hb1).2.2⟩)
    hSpLeZ hP0In
  dsimp only
  refine ⟨hP0In, fun p hp => ⟨?_, ?_⟩,
    fun s hs p hp => hCellNz p hp s (List.mem_append_left _ hs),
    fun s hs p hp => hCellNz p hp s (List.mem_append_right _ hs)⟩
  · exact vca_csg_const_on_open hSolA hNoSlA _ p0 hP0In hROpen
      (fun q hq s hs => hCellNz q hq s (List.mem_append_left _ hs))
      (fun s hs q hq => hPlaneSign s (List.mem_append_left _ hs) q hq) p hp
  · exact vca_csg_const_on_open hSolB hNoSlB _ p0 hP0In hROpen
      (fun q hq s hs => hCellNz q hq s (List.mem_append_right _ hs))
      (fun s hs q hq => hPlaneSign s (List.mem_append_right _ hs) q hq) p hp

private theorem vca_planar_delineable {solA solB : VkabSolidDescModel}
    (hPair : VkCad3dAutoPlanarPairValid solA solB)
    {base1 : List AtotalBaseCell2DModel} {cells : List AtotalCadCell3Model}
    (hLiftEq :
      let evs := vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])
      let fibers := vkCad3dBuildAutonomousFibers solA solB evs
      let base0 := (vkCad3dBuildBase2D fibers).1
      let samps := (vkCad3dBuildBase2D fibers).2
      let zStacks := samps.map (vkCad3dSolveZStackAuto solA solB)
      vkCad3dLiftAllStacks solA solB base0 samps zStacks = some (base1, cells))
    (hWf :
      let evs := vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])
      let fibers := vkCad3dBuildAutonomousFibers solA solB evs
      let samps := (vkCad3dBuildBase2D fibers).2
      let (adjs, sheets) := vkCad3dBuildAdjsAndSheets base1 cells [] []
      let cx : VkCad3dComplexModel :=
        { base := base1, samples := samps, cells3 := cells, adjs := adjs, sheets := sheets }
      AtotalCadWf cx.base cx.cells3 cx.adjs) :
    let evs := vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])
    let fibers := vkCad3dBuildAutonomousFibers solA solB evs
    let samps := (vkCad3dBuildBase2D fibers).2
    let (adjs, sheets) := vkCad3dBuildAdjsAndSheets base1 cells [] []
    let cx : VkCad3dComplexModel :=
      { base := base1, samples := samps, cells3 := cells, adjs := adjs, sheets := sheets }
    let w := vcaPlanarWitness hPair
    VkCad3dDelineable solA solB cx (vkCad3dCellRegion w.xEv w.ySec w.zSec cx) := by
  let w := vcaPlanarWitness hPair
  have hPair0 := hPair
  obtain ⟨_, _, _, _, hPlA, hPlB, hNoSlA, hNoSlB, _, _, hzPos, _, _, _,
    _, _, _, _, hBnd, _⟩ := hPair
  let evs := vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])
  let zRoots :=
    vkCad3dSortDedupZRoots (vkCad3dCollectCellZ solA 0 0 ++ vkCad3dCollectCellZ solB 0 0)
  let fibers := vkCad3dBuildAutonomousFibers solA solB evs
  let base0 := (vkCad3dBuildBase2D fibers).1
  let samps := (vkCad3dBuildBase2D fibers).2
  let zStacks := samps.map (vkCad3dSolveZStackAuto solA solB)
  let cx : VkCad3dComplexModel :=
    let (adjs, sheets) := vkCad3dBuildAdjsAndSheets base1 cells [] []
    { base := base1, samples := samps, cells3 := cells, adjs := adjs, sheets := sheets }
  have hZAt : ∀ sm : VkCad3dBaseSample2DModel,
      (vkCad3dSolveZStackAuto solA solB sm).roots = if sm.dim2 < 2 then [] else zRoots := by
    intro sm; unfold vkCad3dSolveZStackAuto; split
    · rfl
    · rw [vkCad3d_collect_cell_z_indep hPlA hNoSlA sm.sxQ sm.syQ 0 0,
        vkCad3d_collect_cell_z_indep hPlB hNoSlB sm.sxQ sm.syQ 0 0]
  have hLenS : base0.length = samps.length := vca_buildBase2D_len_eq fibers
  have hMeta := vca_lift_all_meta solA solB base0 samps zStacks base0.length 0 0 base1 cells
    (Nat.zero_add _) hLiftEq
  dsimp only
  intro c hc hOp
  have hc' : c < cells.length := hc
  let cl := cells[c]'hc'
  let bc := base1.getD cl.baseId default
  obtain ⟨b0, hb0', k0, hk0, hEq0⟩ := vca_find_cell_in_wf hWf hc'
  have hBaseWf := hWf.2.2.2.2.2.1
  have hCellP := (hBaseWf b0 hb0').2.2.2.2.2.2.2.2.2.2.2 k0 hk0 (by rw [← hEq0]; exact hc')
  have hCellEq : cells[(base1[b0]'hb0').stackFirst + k0]'(by rw [← hEq0]; exact hc') = cl := by
    congr 1; exact hEq0.symm
  rw [hCellEq] at hCellP
  have hbEq : cl.baseId = b0 := hCellP.2.1; have hspEq : cl.stackPos = k0 := hCellP.2.2.1
  have hbcEq : bc = base1[b0]'hb0' := by
    dsimp only [bc]; rw [hbEq]; exact vca_getD_eq_getElem base1 b0 hb0'
  have hb00 : b0 < base0.length := hMeta.1 ▸ hb0'
  have hbs0 : b0 < samps.length := hLenS ▸ hb00
  have hSmDim2 : (samps[b0]'hbs0).dim2 = 2 := by
    have h1 : (base1[b0]'hb0').dim2 = 2 := by
      rcases hOp with ⟨_, hb1, hd, _⟩
      have hBE : base1[cl.baseId]'hb1 = base1[b0]'hb0' := by congr 1
      rw [← hBE]; exact hd
    exact vca_dim2_from_meta (vca_base2d_dim2_eq fibers) (fun j hj hbj => (hMeta.2.2.1 j hj hbj).1)
      b0 hb0' hb00 hbs0 h1
  have hSmD : (samps.getD b0 default).dim2 = 2 := by
    rw [vca_getD_eq_getElem samps b0 hbs0]; exact hSmDim2
  have hNotLt2 : ¬ (samps.getD b0 default).dim2 < 2 := by rw [hSmD]; decide
  have hZSecEq : w.zSec cl.baseId = zRoots.map fun r _ => CReal.ofRat (r.zVal : Rat) := by
    rw [hbEq, vca_planarWitness_zSec hPair0 b0]
    change (if (samps.getD b0 default).dim2 < 2 then [] else _) = _
    simp only [hNotLt2, ↓reduceIte]; rfl
  have hBcStackLen : bc.stackLen = 2 * zRoots.length + 1 := by
    have h1 := (hMeta.2.2.1 b0 hb0' ((Nat.zero_add b0).symm ▸ hb00)).2
    simp only [Nat.zero_add] at h1
    rw [hbcEq, h1, vca_map_getD_eq samps (vkCad3dSolveZStackAuto solA solB) b0 hbs0, hZAt]
    simp only [hNotLt2, ↓reduceIte]
  constructor
  · exact vca_delin_unbounded_out w.xEv w.ySec w.zSec cx c hc' zRoots hzPos hZSecEq hBcStackLen
      (fun p hp => hBnd p (Or.inr (Or.inr (Or.inr (Or.inr hp)))))
  · rintro ⟨hPos, hLt⟩
    have hPos' : 0 < cl.stackPos := hPos
    have hLt' : cl.stackPos + 1 < bc.stackLen := hLt
    have hLtZ : cl.stackPos + 1 < 2 * zRoots.length + 1 := by rw [← hBcStackLen]; exact hLt'
    have hSec0 : cl.isSection = 0 := hOp.2.2.2
    have hEven : cl.stackPos % 2 = 0 := by rw [hspEq, ← hCellP.2.2.2.1]; exact hSec0
    have hOne := hMeta.2.2.2 b0 hb0' k0 hk0 (by rw [Nat.sub_zero, ← hEq0]; exact hc')
    simp only [Nat.zero_add, Nat.sub_zero] at hOne
    rw [hCellEq] at hOne
    have hREq : (zStacks.getD b0 default).roots = zRoots := by
      rw [vca_map_getD_eq samps (vkCad3dSolveZStackAuto solA solB) b0 hbs0, hZAt]
      simp only [hNotLt2, ↓reduceIte]
    rw [hREq] at hOne
    exact vca_planar_delin_bounded hPair0 base1 cells
      (vkCad3dBuildAdjsAndSheets base1 cells [] []).1
      (vkCad3dBuildAdjsAndSheets base1 cells [] []).2
      c b0 k0 hc' hbEq hspEq hSec0 hEven hPos' hLtZ hbs0 hSmDim2 hZSecEq hOne

/-! ## 3. Flagship Total-Correctness Theorem & Non-Vacuity Witnesses -/

public section

/-- **Unconditional Total Correctness of Autonomous 3D Collins CAD Pipeline
(`vkCad3d_autonomous_pipeline_total_and_sound`)**:
For ANY `(solA, solB)` satisfying `VkCad3dAutoPlanarPairValid` and ANY Boolean operation `op ≤ 2`
— with **ZERO caller-supplied `fibers`, `zStacks`, `VkCad3dFiberGeomWitness`, or
`VkCad3dDelineable` hypotheses** —
1. `vkCad3dBuildComplexAuto solA solB [] = some cx` SUCCEEDS,
2. `vkCad3dBuildAutonomous solA solB [] op = some res` SUCCEEDS,
3. There exists a constructive open-region `VkCad3dFiberGeomWitness` `w` such that the regularized
   3D solid satisfies exact Requicha `SetEq3` with
   `RegOp (atotalOpOfNat op) (vkabSolidSet3 solA) (vkabSolidSet3 solB)`,
4. Exact 2-chain boundary flux conservation holds across all separating sheets! -/
theorem vkCad3d_autonomous_pipeline_total_and_sound {solA solB : VkabSolidDescModel} {op : Nat}
    (hPair : VkCad3dAutoPlanarPairValid solA solB) (hop : op ≤ 2) :
    let evs := vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])
    let fibers := vkCad3dBuildAutonomousFibers solA solB evs
    let samps := (vkCad3dBuildBase2D fibers).2
    let zStacks := samps.map (vkCad3dSolveZStackAuto solA solB)
    ∃ (cx : VkCad3dComplexModel) (res : AtotalPipelineResult)
      (w : VkCad3dFiberGeomWitness solA solB fibers zStacks),
      vkCad3dBuildComplexAuto solA solB [] = some cx ∧
      vkCad3dBuildAutonomous solA solB [] op = some res ∧
      AtotalCadWf cx.base cx.cells3 cx.adjs ∧
      SetEq3 (atotalKeptSolidSet3 cx.base res.cells3 (vkCad3dCellRegion w.xEv w.ySec w.zSec cx))
        (RegOp (atotalOpOfNat op) (vkabSolidSet3 solA) (vkabSolidSet3 solB)) ∧
      (∀ fluxFn : Nat → CReal,
        atotalTotalCellsFlux res.cells3 fluxFn cx.sheets =
          atotalTotalBoundaryFlux fluxFn res.bndFaces) := by
  have hFibAll := vkCad3d_autonomous_fibers_valid_and_complete hPair
  have ⟨hZValid, base1, cells, hLiftEq⟩ := vca_planar_lift_all_some hPair
  have hBounds := vca_planar_complex_bounds hPair hLiftEq
  let evs := vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])
  let fibers := vkCad3dBuildAutonomousFibers solA solB evs
  let base0 := (vkCad3dBuildBase2D fibers).1
  let samps := (vkCad3dBuildBase2D fibers).2
  let zStacks := samps.map (vkCad3dSolveZStackAuto solA solB)
  let cx : VkCad3dComplexModel :=
    let (adjs, sheets) := vkCad3dBuildAdjsAndSheets base1 cells [] []
    { base := base1, samples := samps, cells3 := cells, adjs := adjs, sheets := sheets }
  let w := vcaPlanarWitness hPair
  have hFibNe : fibers.isEmpty = false := by
    have hFL : fibers.length = 2 * (vkCad3dSortDedupI64 (vkCad3dExtractXInts evs)).length + 1 :=
      hFibAll.2.1
    cases hf : fibers with | nil => rw [hf] at hFL; simp at hFL | cons _ _ => rfl
  have hBuildCx : vkCad3dBuildComplex solA solB fibers zStacks [] [] = some cx := by
    unfold vkCad3dBuildComplex; dsimp only
    change (match vkCad3dLiftAllStacks solA solB base0 samps zStacks with
      | none => none
      | some (base1, cells) =>
        let (adjs, sheets) := vkCad3dBuildAdjsAndSheets base1 cells [] []
        some { base := base1, samples := samps, cells3 := cells, adjs := adjs, sheets := sheets }) =
      some cx
    rw [hLiftEq]
  have hSuppA : vkCad3dAutoSolidSupported solA = true :=
    List.all_eq_true.mpr fun s hs => by
      have hk := (hPair.2.2.2.2.1 s hs).2.1
      simp [vkCad3dAutoSurfSupported, hk, vkabSurfPlane, vkabSurfTorus, vkabSurfCone]
  have hSuppB : vkCad3dAutoSolidSupported solB = true :=
    List.all_eq_true.mpr fun s hs => by
      have hk := (hPair.2.2.2.2.2.1 s hs).2.1
      simp [vkCad3dAutoSurfSupported, hk, vkabSurfPlane, vkabSurfTorus, vkabSurfCone]
  have hBuildAuto : vkCad3dBuildComplexAuto solA solB [] = some cx := by
    unfold vkCad3dBuildComplexAuto
    dsimp only [evs, fibers, zStacks, samps] at hBuildCx hFibNe ⊢
    rw [hSuppA, hSuppB, hFibNe]
    simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    exact hBuildCx
  have hZLen : zStacks.length = base0.length := by
    simp only [zStacks, List.length_map]; exact (vca_buildBase2D_len_eq fibers).symm
  have hWf := vkCad3d_build_complex_wf hFibAll.1 hZLen hZValid hPair.1 hPair.2.1 hBuildCx
    hBounds.1 hBounds.2.1 hBounds.2.2
    ⟨by simp, fun _ ha => by simp at ha⟩ ⟨by simp, fun _ hs => by simp at hs⟩
  have hDelin := vca_planar_delineable hPair hLiftEq hWf.1
  have hCLen : (atotalRegularizeBool3D cx.base cx.cells3 cx.adjs op).length = cx.cells3.length := by
    have h1 : ∀ (cs : List AtotalCadCell3Model) (ads : List AtotalCadAdjModel),
        (atotalPropagateClosure cs ads).length = cs.length := by
      intro cs ads; induction ads generalizing cs with
      | nil => rfl
      | cons ad rest ih =>
        unfold atotalPropagateClosure at ih ⊢
        simp only [List.foldl_cons]; rw [ih]; unfold atotalPropAdjStep; split <;> simp
    unfold atotalRegularizeBool3D atotalClassifyOpenCells
    rw [h1, List.length_map]
  obtain ⟨hCadWf, _, _, res, hRun, hSetEq, hFlux, _, _⟩ :=
    vkCad3d_constructive_cad3d_totality_set3 (exAdjs := []) (exSheets := [])
      (branches := []) (sectors := []) (verts := []) (incids := [])
      (capFaces := atotalMaxSheets) (capTwins := 0)
      hop hFibAll.1 hZLen hZValid hPair.1 hPair.2.1 hBuildCx hBounds.1 hBounds.2.1 hBounds.2.2
      ⟨by simp, fun _ ha => by simp at ha⟩ ⟨by simp, fun _ hs => by simp at hs⟩
      w hDelin
      ⟨by simp, by simp, by simp, fun _ hb => by simp at hb, rfl⟩
      (fun _ hi => by simp at hi) (fun _ hb => by simp at hb)
      (fun s' hs' => by
        simp only [atotalSortAllBranchesAux, Option.some.injEq] at hs'; subst hs'
        exact ⟨by rw [hCLen]; exact hWf.1.2.2.1, by rw [hCLen]; exact hBounds.1, by simp, by simp,
          fun _ hb => by simp at hb, rfl⟩)
      ⟨by rw [hCLen]; exact hWf.1.2.2.1, by rw [hCLen]; exact hBounds.1,
       hBounds.2.2, by simp, by simp, by simp, fun _ hv => by simp at hv, rfl⟩
      ⟨hBounds.2.2, Nat.le_refl _⟩ ⟨by simp, by decide⟩
  have hAutoRun : vkCad3dBuildAutonomous solA solB [] op = some res := by
    unfold vkCad3dBuildAutonomous; rw [hBuildAuto]
    unfold vkCad3dRunBoolean at hRun; rw [hBuildCx] at hRun; exact hRun
  exact ⟨cx, res, w, hBuildAuto, hAutoRun, hCadWf, hSetEq, hFlux⟩

/-- Exact right-handed 3D box primitive `[x0, x1] × [y0, y1] × [z0, z1]` (`det = +1` on all 6
faces). -/
@[expose] def vkCad3dAutoBoxSolid (x0 x1 y0 y1 z0 z1 : Int) : VkabSolidDescModel :=
  let mkPl (id : Nat) (cx cy cz ux uy uz vx vy vz wx wy wz : Int) : VkabSurfModel :=
    { surfId := id, kind := vkabSurfPlane, frameScale := 1
      cx := cx, cy := cy, cz := cz, ux := ux, uy := uy, uz := uz
      vx := vx, vy := vy, vz := vz, wx := wx, wy := wy, wz := wz, r1 := 0, r2 := 0 }
  let leaf (i : Nat) : VkabCsgNodeModel :=
    { op := vkabCsgLeaf, leftIdx := i, rightIdx := 0, hasSlab := 0, zLo := 0, zHi := 0 }
  let inter (l r : Nat) : VkabCsgNodeModel :=
    { op := vkabCsgInter, leftIdx := l, rightIdx := r, hasSlab := 0, zLo := 0, zHi := 0 }
  { surfs :=
      [ mkPl 0 x0 0 0 0 0 1 0 1 0 (-1) 0 0
      , mkPl 1 x1 0 0 0 1 0 0 0 1 1 0 0
      , mkPl 2 0 y0 0 1 0 0 0 0 1 0 (-1) 0
      , mkPl 3 0 y1 0 0 0 1 1 0 0 0 1 0
      , mkPl 4 0 0 z0 1 0 0 0 (-1) 0 0 0 (-1)
      , mkPl 5 0 0 z1 1 0 0 0 1 0 0 0 1 ]
    nodes :=
      [ leaf 0, leaf 1, inter 0 1, leaf 2, inter 2 3, leaf 3, inter 4 5,
        leaf 4, inter 6 7, leaf 5, inter 8 9 ] }

private theorem vca_box_valid (x0 x1 y0 y1 z0 z1 : Int)
    (hx0 : -100 ≤ x0) (hxx : x0 < x1) (hx1 : x1 ≤ 100)
    (hy0 : -100 ≤ y0) (hyy : y0 < y1) (hy1 : y1 ≤ 100)
    (hz0 : -100 ≤ z0) (hzz : z0 < z1) (hz1 : z1 ≤ 100) :
    VkCad3dSolidDescValid (vkCad3dAutoBoxSolid x0 x1 y0 y1 z0 z1) ∧
    (∀ s ∈ (vkCad3dAutoBoxSolid x0 x1 y0 y1 z0 z1).surfs, VkCad3dAxisPlane s) ∧
    (∀ nd ∈ (vkCad3dAutoBoxSolid x0 x1 y0 y1 z0 z1).nodes,
      nd.op = vkabCsgLeaf → nd.hasSlab = 0) := by
  have hSurf : ∀ s ∈ (vkCad3dAutoBoxSolid x0 x1 y0 y1 z0 z1).surfs, VkCad3dAxisPlane s := by
    intro s hs; unfold vkCad3dAutoBoxSolid at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨⟨by dsimp only; decide, by dsimp only; decide, by dsimp only; decide,
        by dsimp only; decide,
        by unfold vkabInCoord vkabCoordBound; dsimp only; omega,
        by unfold vkabInCoord vkabCoordBound; dsimp only; omega,
        by unfold vkabInCoord vkabCoordBound; dsimp only; omega,
        by unfold vkabInFrame vkabFrameScaleMaxI; dsimp only; omega,
        by unfold vkabInFrame vkabFrameScaleMaxI; dsimp only; omega,
        by unfold vkabInFrame vkabFrameScaleMaxI; dsimp only; omega,
        by unfold vkabInFrame vkabFrameScaleMaxI; dsimp only; omega,
        by unfold vkabInFrame vkabFrameScaleMaxI; dsimp only; omega,
        by unfold vkabInFrame vkabFrameScaleMaxI; dsimp only; omega,
        by unfold vkabInFrame vkabFrameScaleMaxI; dsimp only; omega,
        by unfold vkabInFrame vkabFrameScaleMaxI; dsimp only; omega,
        by unfold vkabInFrame vkabFrameScaleMaxI; dsimp only; omega,
        by unfold vkabInCoord vkabCoordBound; dsimp only; omega,
        by unfold vkabInCoord vkabCoordBound; dsimp only; omega,
        by dsimp only; decide, by dsimp only; decide, by dsimp only; decide,
        by dsimp only; decide, by dsimp only; decide, by dsimp only; decide,
        by dsimp only; decide,
        ⟨fun h => absurd h (by dsimp only; decide), fun h => absurd h (by dsimp only; decide),
         fun h => absurd h (by dsimp only; decide)⟩⟩,
        rfl, by dsimp only; decide,
        by unfold vkCad3dZRootBound; dsimp only; omega,
        by unfold vkCad3dZRootBound; dsimp only; omega,
        by unfold vkCad3dZRootBound; dsimp only; omega,
        by unfold vkCad3dZRootBound; dsimp only; omega,
        by unfold vkCad3dZRootBound; dsimp only; omega,
        by unfold vkCad3dZRootBound; dsimp only; omega, by dsimp only; decide⟩
  refine ⟨⟨by simp [vkCad3dAutoBoxSolid],
    by unfold vkCad3dAutoBoxSolid; simp only [List.length_cons, List.length_nil]; decide,
    by simp [vkCad3dAutoBoxSolid],
    by unfold vkCad3dAutoBoxSolid; simp only [List.length_cons, List.length_nil]; decide,
    fun i hi => ?_⟩,
    hSurf, fun nd hnd _ => ?_⟩
  · have hi11 : i < 11 := by simpa [vkCad3dAutoBoxSolid] using hi
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
        i = 8 ∨ i = 9 ∨ i = 10 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨by simp only [VkCad3dCsgNodeValid, vkCad3dAutoBoxSolid, vkCad3dInSlab,
        vkCad3dSlabBound, vkabCsgLeaf, vkabCsgUnion, vkabCsgInter, vkabCsgDiff, vkabCsgComp,
        List.length_cons, List.length_nil, List.getElem_cons_zero, List.getElem_cons_succ]; simp,
        fun hop => ?_⟩ <;>
      first | (exfalso; simp [vkCad3dAutoBoxSolid, vkabCsgLeaf, vkabCsgInter] at hop; done)
            | exact (hSurf _ (by
                rw [List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem (by simp [vkCad3dAutoBoxSolid])]
                exact List.getElem_mem _)).1
  · unfold vkCad3dAutoBoxSolid at hnd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem vca_box_outside (x0 x1 y0 y1 z0 z1 : Int) (p : Pt3)
    (hout : p.1 < CReal.ofRat (x0 : Rat) ∨ CReal.ofRat (x1 : Rat) < p.1 ∨
      p.2.1 < CReal.ofRat (y0 : Rat) ∨ CReal.ofRat (y1 : Rat) < p.2.1 ∨
      p.2.2 < CReal.ofRat (z0 : Rat) ∨ CReal.ofRat (z1 : Rat) < p.2.2) :
    ¬ vkabSolidSet3 (vkCad3dAutoBoxSolid x0 x1 y0 y1 z0 z1) p := by
  intro hIn
  let s0 : VkabSurfModel :=
    { surfId := 0, kind := vkabSurfPlane, frameScale := 1, cx := x0, cy := 0, cz := 0,
      ux := 0, uy := 0, uz := 1, vx := 0, vy := 1, vz := 0, wx := -1, wy := 0, wz := 0, r1 :=
        0, r2 := 0 }
  let s1 : VkabSurfModel :=
    { surfId := 1, kind := vkabSurfPlane, frameScale := 1, cx := x1, cy := 0, cz := 0,
      ux := 0, uy := 1, uz := 0, vx := 0, vy := 0, vz := 1, wx := 1, wy := 0, wz := 0, r1 :=
        0, r2 := 0 }
  let s2 : VkabSurfModel :=
    { surfId := 2, kind := vkabSurfPlane, frameScale := 1, cx := 0, cy := y0, cz := 0,
      ux := 1, uy := 0, uz := 0, vx := 0, vy := 0, vz := 1, wx := 0, wy := -1, wz := 0, r1 :=
        0, r2 := 0 }
  let s3 : VkabSurfModel :=
    { surfId := 3, kind := vkabSurfPlane, frameScale := 1, cx := 0, cy := y1, cz := 0,
      ux := 0, uy := 0, uz := 1, vx := 1, vy := 0, vz := 0, wx := 0, wy := 1, wz := 0, r1 :=
        0, r2 := 0 }
  let s4 : VkabSurfModel :=
    { surfId := 4, kind := vkabSurfPlane, frameScale := 1, cx := 0, cy := 0, cz := z0,
      ux := 1, uy := 0, uz := 0, vx := 0, vy := -1, vz := 0, wx := 0, wy := 0, wz := -1, r1 :=
        0, r2 := 0 }
  let s5 : VkabSurfModel :=
    { surfId := 5, kind := vkabSurfPlane, frameScale := 1, cx := 0, cy := 0, cz := z1,
      ux := 1, uy := 0, uz := 0, vx := 0, vy := 1, vz := 0, wx := 0, wy := 0, wz := 1, r1 :=
        0, r2 := 0 }
  unfold vkabSolidSet3 vkCad3dAutoBoxSolid vkabSolidRawSet3Aux at hIn
  simp only [↓reduceIte, List.length_cons, List.length_nil, List.getD_eq_getElem?_getD,
    List.nil_append] at hIn
  have hPick : ∀ (r : CReal), (0 : CReal) < r → ∃ x : Pt3, Ball p r x ∧
      (((((vkabSurfHalfSet3 s0 0 x ∧ vkabSurfHalfSet3 s1 0 x) ∧ vkabSurfHalfSet3 s2 0 x) ∧
        vkabSurfHalfSet3 s3 0 x) ∧ vkabSurfHalfSet3 s4 0 x) ∧ vkabSurfHalfSet3 s5 0 x) := by
    intro r hr
    obtain ⟨y, hyB, r', hr'p, hsub⟩ := hIn r hr
    exact ⟨y, hyB, hsub y (by
      unfold Ball distSq; have := vca_mul_lt_left hr'p hr'p; rw [CReal.mul_zero] at this; grind)⟩
  have hM1 : CReal.ofRat ((-1 : Int) : Rat) = -(1 : CReal) := CReal.ofRat_neg 1
  have h0c : CReal.ofRat ((0 : Int) : Rat) = (0 : CReal) := rfl
  have h1c : CReal.ofRat ((1 : Int) : Rat) = (1 : CReal) := rfl
  rcases hout with h0 | h1 | h2 | h3 | h4 | h5
  · obtain ⟨x, hxB, hxU⟩ := hPick (CReal.ofRat (x0 : Rat) - p.1) (by grind)
    have hx0 := hxU.1.1.1.1.1
    unfold vkabSurfHalfSet3 vkabSurfEvalReal at hx0; dsimp only [s0] at hx0
    unfold Ball distSq at hxB
    simp only [↓reduceIte, h0c, hM1] at hx0
    have := CReal.sq_nonneg (p.2.1 - x.2.1); have := CReal.sq_nonneg (p.2.2 - x.2.2)
    have hge : CReal.ofRat (x0 : Rat) - p.1 ≤ x.1 - p.1 := by grind
    have := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hge (by grind))
      (CReal.mul_le_mul_of_nonneg_right hge (by grind)); grind
  · obtain ⟨x, hxB, hxU⟩ := hPick (p.1 - CReal.ofRat (x1 : Rat)) (by grind)
    have hx1 := hxU.1.1.1.1.2
    unfold vkabSurfHalfSet3 vkabSurfEvalReal at hx1; dsimp only [s1] at hx1
    unfold Ball distSq at hxB
    simp only [↓reduceIte, h0c, h1c] at hx1
    have := CReal.sq_nonneg (p.2.1 - x.2.1); have := CReal.sq_nonneg (p.2.2 - x.2.2)
    have hge : p.1 - CReal.ofRat (x1 : Rat) ≤ p.1 - x.1 := by grind
    have := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hge (by grind))
      (CReal.mul_le_mul_of_nonneg_right hge (by grind)); grind
  · obtain ⟨x, hxB, hxU⟩ := hPick (CReal.ofRat (y0 : Rat) - p.2.1) (by grind)
    have hy0 := hxU.1.1.1.2
    unfold vkabSurfHalfSet3 vkabSurfEvalReal at hy0; dsimp only [s2] at hy0
    unfold Ball distSq at hxB
    simp only [↓reduceIte, h0c, hM1] at hy0
    have := CReal.sq_nonneg (p.1 - x.1); have := CReal.sq_nonneg (p.2.2 - x.2.2)
    have hge : CReal.ofRat (y0 : Rat) - p.2.1 ≤ x.2.1 - p.2.1 := by grind
    have := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hge (by grind))
      (CReal.mul_le_mul_of_nonneg_right hge (by grind)); grind
  · obtain ⟨x, hxB, hxU⟩ := hPick (p.2.1 - CReal.ofRat (y1 : Rat)) (by grind)
    have hy1 := hxU.1.1.2
    unfold vkabSurfHalfSet3 vkabSurfEvalReal at hy1; dsimp only [s3] at hy1
    unfold Ball distSq at hxB
    simp only [↓reduceIte, h0c, h1c] at hy1
    have := CReal.sq_nonneg (p.1 - x.1); have := CReal.sq_nonneg (p.2.2 - x.2.2)
    have hge : p.2.1 - CReal.ofRat (y1 : Rat) ≤ p.2.1 - x.2.1 := by grind
    have := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hge (by grind))
      (CReal.mul_le_mul_of_nonneg_right hge (by grind)); grind
  · obtain ⟨x, hxB, hxU⟩ := hPick (CReal.ofRat (z0 : Rat) - p.2.2) (by grind)
    have hz0 := hxU.1.2
    unfold vkabSurfHalfSet3 vkabSurfEvalReal at hz0; dsimp only [s4] at hz0
    unfold Ball distSq at hxB
    simp only [↓reduceIte, h0c, hM1] at hz0
    have := CReal.sq_nonneg (p.1 - x.1); have := CReal.sq_nonneg (p.2.1 - x.2.1)
    have hge : CReal.ofRat (z0 : Rat) - p.2.2 ≤ x.2.2 - p.2.2 := by grind
    have := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hge (by grind))
      (CReal.mul_le_mul_of_nonneg_right hge (by grind)); grind
  · obtain ⟨x, hxB, hxU⟩ := hPick (p.2.2 - CReal.ofRat (z1 : Rat)) (by grind)
    have hz1 := hxU.2
    unfold vkabSurfHalfSet3 vkabSurfEvalReal at hz1; dsimp only [s5] at hz1
    unfold Ball distSq at hxB
    simp only [↓reduceIte, h0c, h1c] at hz1
    have := CReal.sq_nonneg (p.1 - x.1); have := CReal.sq_nonneg (p.2.1 - x.2.1)
    have hge : p.2.2 - CReal.ofRat (z1 : Rat) ≤ p.2.2 - x.2.2 := by grind
    have := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hge (by grind))
      (CReal.mul_le_mul_of_nonneg_right hge (by grind)); grind

/-- Concrete planar box pair `[0, 4]^3` vs `[1, 3]^3` satisfies `VkCad3dAutoPlanarPairValid`,
proving `vkCad3d_autonomous_pipeline_total_and_sound` is genuinely non-vacuous! -/
theorem vkCad3d_autonomous_box_diff_valid :
    VkCad3dAutoPlanarPairValid (vkCad3dAutoBoxSolid 0 4 0 4 0 4)
      (vkCad3dAutoBoxSolid 1 3 1 3 1 3) := by
  have hA := vca_box_valid 0 4 0 4 0 4 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hB := vca_box_valid 1 3 1 3 1 3 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨hA.1, hB.1, by decide +kernel, by decide +kernel, hA.2.1, hB.2.1, hA.2.2, hB.2.2,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun p hp => ?_, by decide +kernel⟩
  let xL := vkCad3dSortDedupI64 (vkCad3dExtractXInts (vkCad3dSortDedupEvents
    (vkCad3dCollectXEvents (vkCad3dAutoBoxSolid 0 4 0 4 0 4)
      (vkCad3dAutoBoxSolid 1 3 1 3 1 3) [])))
  let yL := vkCad3dSortDedupI64 (vkCad3dCollectFiberY (vkCad3dAutoBoxSolid 0 4 0 4 0 4) 0 ++
    vkCad3dCollectFiberY (vkCad3dAutoBoxSolid 1 3 1 3 1 3) 0)
  let zL := vkCad3dSortDedupZRoots (vkCad3dCollectCellZ (vkCad3dAutoBoxSolid 0 4 0 4 0 4) 0 0 ++
    vkCad3dCollectCellZ (vkCad3dAutoBoxSolid 1 3 1 3 1 3) 0 0)
  have hX0 : xL.getD 0 0 = 0 := by decide +kernel
  have hX1 : xL.getD (xL.length - 1) 0 = 4 := by decide +kernel
  have hY0 : yL.getD 0 0 = 0 := by decide +kernel
  have hY1 : yL.getD (yL.length - 1) 0 = 4 := by decide +kernel
  have hZ0 : (zL.getD 0 default).zVal = 0 := by decide +kernel
  have hZ1 : (zL.getD (zL.length - 1) default).zVal = 4 := by decide +kernel
  change p.1 < CReal.ofRat ((xL.getD 0 0) : Rat) ∨
      CReal.ofRat ((xL.getD (xL.length - 1) 0) : Rat) < p.1 ∨
      p.2.1 < CReal.ofRat ((yL.getD 0 0) : Rat) ∨
      CReal.ofRat ((yL.getD (yL.length - 1) 0) : Rat) < p.2.1 ∨
      p.2.2 < CReal.ofRat ((zL.getD 0 default).zVal : Rat) ∨
      CReal.ofRat ((zL.getD (zL.length - 1) default).zVal : Rat) < p.2.2 at hp
  rw [hX0, hX1, hY0, hY1, hZ0, hZ1] at hp
  have h01 : CReal.ofRat ((0 : Int) : Rat) < CReal.ofRat ((1 : Int) : Rat) :=
    (vca_ofRat_lt_iff 0 1).mpr (by decide)
  have h34 : CReal.ofRat ((3 : Int) : Rat) < CReal.ofRat ((4 : Int) : Rat) :=
    (vca_ofRat_lt_iff 3 4).mpr (by decide)
  exact ⟨vca_box_outside 0 4 0 4 0 4 p hp, vca_box_outside 1 3 1 3 1 3 p (by
    rcases hp with h | h | h | h | h | h
    · exact Or.inl (by grind)
    · exact Or.inr (Or.inl (by grind))
    · exact Or.inr (Or.inr (Or.inl (by grind)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by grind))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by grind)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by grind))))))⟩

/-- **Concrete Curved Quadric Autonomous CAD Witness
(`vkCad3d_autonomous_curved_spheres_succeeds`)**:
Proves that our self-contained autonomous 3D Collins CAD pipeline `vkCad3dBuildAutonomous` succeeds
on genuinely curved 3D concentric spheres `Sphere(5)` vs `Sphere(3)` (with ZERO caller-supplied
fibers or z-root tables!) across ALL three regularized Boolean operations (`UNION`, `INTER`,
  `DIFF`),
producing non-empty surviving curved boundary faces! -/
theorem vkCad3d_autonomous_curved_spheres_succeeds (op : Nat) (hop : op ≤ 2) :
    ∃ cx res,
      vkCad3dBuildComplexAuto (vkCad3dWitSphereSolid 5) (vkCad3dWitSphereSolid 3) [] = some cx ∧
      vkCad3dBuildAutonomous (vkCad3dWitSphereSolid 5) (vkCad3dWitSphereSolid 3) [] op = some res ∧
      0 < res.bndFaces.length := by
  have hCxSome : (vkCad3dBuildComplexAuto (vkCad3dWitSphereSolid 5)
      (vkCad3dWitSphereSolid 3) []).isSome = true := by decide +kernel
  obtain ⟨cx, hCx⟩ := Option.isSome_iff_exists.mp hCxSome
  have hcases : op = 0 ∨ op = 1 ∨ op = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · have hRes : (match vkCad3dBuildAutonomous (vkCad3dWitSphereSolid 5)
        (vkCad3dWitSphereSolid 3) [] 0 with
      | some r => decide (0 < r.bndFaces.length) | none => false) = true := by
      decide +kernel
    cases hR : vkCad3dBuildAutonomous (vkCad3dWitSphereSolid 5) (vkCad3dWitSphereSolid 3) [] 0 with
    | none => rw [hR] at hRes; cases hRes
    | some r => rw [hR] at hRes; exact ⟨cx, r, hCx, rfl, of_decide_eq_true hRes⟩
  · have hRes : (match vkCad3dBuildAutonomous (vkCad3dWitSphereSolid 5)
        (vkCad3dWitSphereSolid 3) [] 1 with
      | some r => decide (0 < r.bndFaces.length) | none => false) = true := by
      decide +kernel
    cases hR : vkCad3dBuildAutonomous (vkCad3dWitSphereSolid 5) (vkCad3dWitSphereSolid 3) [] 1 with
    | none => rw [hR] at hRes; cases hRes
    | some r => rw [hR] at hRes; exact ⟨cx, r, hCx, rfl, of_decide_eq_true hRes⟩
  · have hRes : (match vkCad3dBuildAutonomous (vkCad3dWitSphereSolid 5)
        (vkCad3dWitSphereSolid 3) [] 2 with
      | some r => decide (0 < r.bndFaces.length) | none => false) = true := by
      decide +kernel
    cases hR : vkCad3dBuildAutonomous (vkCad3dWitSphereSolid 5) (vkCad3dWitSphereSolid 3) [] 2 with
    | none => rw [hR] at hRes; cases hRes
    | some r => rw [hR] at hRes; exact ⟨cx, r, hCx, rfl, of_decide_eq_true hRes⟩

/-! ## 4. 100% `#assert_std3` Guard on Every Public Declaration -/

#assert_std3 vkCad3d_autonomous_pipeline_total_and_sound
#assert_std3 vkCad3dAutoBoxSolid
#assert_std3 vkCad3d_autonomous_box_diff_valid
#assert_std3 vkCad3d_autonomous_curved_spheres_succeeds

end

end LeanQbe.T.Examples.BRep.Proofs
