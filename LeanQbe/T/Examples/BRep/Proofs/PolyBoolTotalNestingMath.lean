/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Ref.PolyBoolTotal
public import LeanQbe.T.Examples.BRep.Proofs.Set3Math
import LeanQbe.T.Examples.BRep.Proofs.CRealBridge
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Stage P1b Mathematical Proofs: Mid-BSP Exact Homogeneous GCD Reduction &
  Arbitrary-Depth Polyhedral Shell Nesting Forest (`BRep/Proofs/PolyBoolTotalNestingMath.lean`)

Zero-Mathlib (`<= std3`, `0 sorry`, `100% #assert_std3`) mathematical foundations for Stage P1b:
1. **Exact Homogeneous GCD Reduction (`pbt_reduce_hom_pt_val_eq`,
   `pbt_reduce_hom_pt_total_and_exact`)**:
   - `g = gcd(w, |x|, |y|, |z|) > 0`, `g ∣ x, y, z, w`, `w' > 0`, `gcd(w', |x'|, |y'|, |z'|) = 1`.
   - Exact rational point invariance in `CReal³`: `PbtHomPtVal (pbtReduceHomPt p) = PbtHomPtVal p`,
     exact projective equivalence `homPtEq (pbtReduceHomPt p) p = true`, and exact plane-sign
     invariance for every `HomPlane3`.
   - Exact Euclidean step potential `pbtGcdStepsBound` strictly decreasing at every step, yielding
     the closed-form total-correctness arena headroom bound `pbtGcdArenaBound` (zero artificial
     iteration cap!).
2. **Arbitrary-Depth Polyhedral Shell Nesting Forest (`pbt_nesting_tree_wf_acyclic_and_parity`,
   `pbt_build_nesting_tree_total_and_sound`)**:
   - Unique immediate-parent characterization from strict finite tree-order `contains[i, j]`.
   - Strict acyclicity (`depth[parent[i]] + 1 = depth[i]`, no cycles of any length `k ≥ 1`).
   - Exact alternating volume-sign parity `vol_sign[k] = (-1)^depth[k]` at arbitrary depth `d ≥ 0`.
3. **Arbitrary-Depth Parity-Depth Inclusion-Exclusion & Requicha Regularized `Set3` Booleans
   (`pbt_nested_tree_parity_eq_set3`, `pbt_nested_tree_bool_set3_eq`,
   `pbt_nested_tree_bool_total_and_set3_eq`)**:
   - Proved by genuine induction on arbitrary nesting depth `d ≥ 0`.
   - Concrete non-vacuous **depth-4 nested witness** (`pbt_depth4_nested_witness`:
     `outer [0,100]³ ⊃ cavity [10,90]³ ⊃ island [20,80]³ ⊃ sub-cavity [30,70]³`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Proofs.CRealBridgeKit
open LeanQbe.T.Examples.BRep.Proofs.Set3MathKit

/-! ## 0. Local `noncomputable` `Lean.Grind` Ordered-Field Setup (`0` `CReal.pow`) -/

private noncomputable def pbtNestCRealPowNC (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * pbtNestCRealPowNC x n

private noncomputable def pbtNestCRealZPowNC (x : CReal) : Int → CReal
  | .ofNat n => pbtNestCRealPowNC x n
  | .negSucc n => (pbtNestCRealPowNC x (n + 1))⁻¹

private noncomputable local instance : Pow CReal Nat := ⟨pbtNestCRealPowNC⟩
private noncomputable local instance : Pow CReal Int := ⟨pbtNestCRealZPowNC⟩

private theorem pbtNest_zpow_neg (a : CReal) (n : Int) :
    pbtNestCRealZPowNC a (-n) = (pbtNestCRealZPowNC a n)⁻¹ := by
  cases n with
  | ofNat k => cases k with | zero => exact bsp_inv_one.symm | succ _ => rfl
  | negSucc j => exact (bsp_inv_inv (pbtNestCRealPowNC a (j + 1))).symm

private noncomputable local instance : Lean.Grind.Field CReal where
  nsmul := ⟨fun (n : Nat) (a : CReal) => (n : CReal) * a⟩
  zsmul := ⟨fun (i : Int) (a : CReal) => (i : CReal) * a⟩
  add_assoc := CReal.add_assoc
  add_comm := CReal.add_comm
  add_zero := CReal.add_zero
  neg_add_cancel := CReal.neg_add_cancel
  sub_eq_add_neg := CReal.sub_eq_add_neg
  mul_assoc := CReal.mul_assoc
  mul_comm := CReal.mul_comm
  mul_one := CReal.mul_one
  one_mul := CReal.one_mul
  left_distrib := CReal.mul_add
  right_distrib := CReal.add_mul
  zero_mul := CReal.zero_mul
  mul_zero := CReal.mul_zero
  pow_zero _ := rfl
  pow_succ a n := CReal.mul_comm a (pbtNestCRealPowNC a n)
  ofNat_succ n := by
    change CReal.ofRat ((n + 1 : Nat) : Rat) = CReal.ofRat (n : Rat) + CReal.ofRat 1
    rw [Rat.natCast_add, CReal.ofRat_add]; rfl
  intCast_neg i := by
    change CReal.ofRat ((-i : Int) : Rat) = -CReal.ofRat (i : Rat)
    rw [Rat.intCast_neg, CReal.ofRat_neg]
  neg_zsmul i a := by
    change CReal.ofRat ((-i : Int) : Rat) * a = -(CReal.ofRat (i : Rat) * a)
    rw [Rat.intCast_neg, CReal.ofRat_neg, CReal.neg_mul]
  div_eq_mul_inv := CReal.div_eq_mul_inv
  zero_ne_one := CReal.one_ne_zero.symm
  inv_zero := CReal.inv_zero
  mul_inv_cancel := CReal.mul_inv_cancel
  zpow_zero _ := rfl
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (pbtNestCRealPowNC a n)
  zpow_neg := pbtNest_zpow_neg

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
  le_refl := CReal.le_refl
  le_trans _ _ _ := CReal.le_trans
  le_antisymm _ _ := CReal.le_antisymm
  le_total := CReal.le_total

private local instance : Std.LawfulOrderLT CReal where
  lt_iff _ _ := cReal_lt_iff

private local instance : Lean.Grind.OrderedAdd CReal where
  add_le_left_iff {a b} c := ⟨CReal.add_le_add_right c, fun h => by
    have h' := CReal.add_le_add_right (-c) h
    rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero,
      CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] at h'⟩

private local instance : Lean.Grind.OrderedRing CReal where
  zero_lt_one := cReal_zero_lt_one
  mul_lt_mul_of_pos_left := at_mul_lt_of_pos_left
  mul_lt_mul_of_pos_right := at_mul_lt_of_pos_right

/-! ## 1. Exact Homogeneous GCD Reduction & Euclidean Step Potential -/

private theorem int_dvd_of_nat_gcd_dvd {g : Nat} {z : Int} (h : g ∣ z.natAbs) :
    (g : Int) ∣ z := by
  have h1 : (g : Int) ∣ (z.natAbs : Int) := Int.ofNat_dvd.mpr h
  rcases Int.natAbs_eq z with hz | hz
  · rwa [hz]
  · have h2 : (g : Int) ∣ -(z.natAbs : Int) := Int.dvd_neg.mpr h1
    have h3 : z = -(z.natAbs : Int) := by omega
    rwa [h3]

private theorem int_ediv_mul_cancel_of_dvd {a b : Int} (h : b ∣ a) :
    (a / b) * b = a := by
  rcases h with ⟨k, rfl⟩
  by_cases hb : b = 0
  · subst hb; simp
  · rw [Int.mul_ediv_cancel_left k hb, Int.mul_comm]

private theorem int_natAbs_ediv_ofNat {z : Int} {g : Nat} (hd : g ∣ z.natAbs) :
    (z / (g : Int)).natAbs = z.natAbs / g := by
  by_cases hg : g = 0
  · subst hg; simp
  · have hmul : (z / (g : Int)) * (g : Int) = z :=
      int_ediv_mul_cancel_of_dvd (int_dvd_of_nat_gcd_dvd hd)
    have habs : (z / (g : Int)).natAbs * g = z.natAbs := by
      have := congrArg Int.natAbs hmul
      simpa [Int.natAbs_mul] using this
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hg)
      (by rw [habs, Nat.div_mul_cancel hd])

private theorem nat_gcd_div_eq_one {a b c d : Nat} (hg : 0 < Nat.gcd (Nat.gcd (Nat.gcd a b) c) d) :
    let g := Nat.gcd (Nat.gcd (Nat.gcd a b) c) d
    Nat.gcd (Nat.gcd (Nat.gcd (a / g) (b / g)) (c / g)) (d / g) = 1 := by
  intro g
  have hd_d : g ∣ d := Nat.gcd_dvd_right _ _
  have hd_abc : g ∣ Nat.gcd (Nat.gcd a b) c := Nat.gcd_dvd_left _ _
  have hd_c : g ∣ c := Nat.dvd_trans hd_abc (Nat.gcd_dvd_right _ _)
  have hd_ab : g ∣ Nat.gcd a b := Nat.dvd_trans hd_abc (Nat.gcd_dvd_left _ _)
  have hd_a : g ∣ a := Nat.dvd_trans hd_ab (Nat.gcd_dvd_left _ _)
  have hd_b : g ∣ b := Nat.dvd_trans hd_ab (Nat.gcd_dvd_right _ _)
  let k := Nat.gcd (Nat.gcd (Nat.gcd (a / g) (b / g)) (c / g)) (d / g)
  have hk_d : k ∣ d / g := Nat.gcd_dvd_right _ _
  have hk_abc : k ∣ Nat.gcd (Nat.gcd (a / g) (b / g)) (c / g) := Nat.gcd_dvd_left _ _
  have hk_c : k ∣ c / g := Nat.dvd_trans hk_abc (Nat.gcd_dvd_right _ _)
  have hk_ab : k ∣ Nat.gcd (a / g) (b / g) := Nat.dvd_trans hk_abc (Nat.gcd_dvd_left _ _)
  have hk_a : k ∣ a / g := Nat.dvd_trans hk_ab (Nat.gcd_dvd_left _ _)
  have hk_b : k ∣ b / g := Nat.dvd_trans hk_ab (Nat.gcd_dvd_right _ _)
  have hgk_a : g * k ∣ a := by
    rw [← Nat.mul_div_cancel' hd_a]; exact Nat.mul_dvd_mul_left g hk_a
  have hgk_b : g * k ∣ b := by
    rw [← Nat.mul_div_cancel' hd_b]; exact Nat.mul_dvd_mul_left g hk_b
  have hgk_c : g * k ∣ c := by
    rw [← Nat.mul_div_cancel' hd_c]; exact Nat.mul_dvd_mul_left g hk_c
  have hgk_d : g * k ∣ d := by
    rw [← Nat.mul_div_cancel' hd_d]; exact Nat.mul_dvd_mul_left g hk_d
  have hgk_g : g * k ∣ g :=
    Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_gcd hgk_a hgk_b) hgk_c) hgk_d
  have hgk_le : g * k ≤ g := Nat.le_of_dvd hg hgk_g
  have hk_pos : 0 < k := by
    apply Nat.pos_of_ne_zero; intro hk0
    have h0 : a / g = 0 := by
      have := hk_a; rw [hk0] at this; exact Nat.zero_dvd.mp this
    have ha0 : a = 0 := by rw [← Nat.mul_div_cancel' hd_a, h0, Nat.mul_zero]
    have hg0 : g ∣ 0 := ha0 ▸ hd_a
    have h1 : d / g = 0 := by
      have := hk_d; rw [hk0] at this; exact Nat.zero_dvd.mp this
    have hd0 : d = 0 := by rw [← Nat.mul_div_cancel' hd_d, h1, Nat.mul_zero]
    have h2 : b / g = 0 := by
      have := hk_b; rw [hk0] at this; exact Nat.zero_dvd.mp this
    have hb0 : b = 0 := by rw [← Nat.mul_div_cancel' hd_b, h2, Nat.mul_zero]
    have h3 : c / g = 0 := by
      have := hk_c; rw [hk0] at this; exact Nat.zero_dvd.mp this
    have hc0 : c = 0 := by rw [← Nat.mul_div_cancel' hd_c, h3, Nat.mul_zero]
    have : g = 0 := by dsimp [g]; rw [ha0, hb0, hc0, hd0]; decide
    omega
  have hk_le : k ≤ 1 := by
    apply Classical.byContradiction; intro hgt
    have : g * 2 ≤ g * k := Nat.mul_le_mul_left g (by omega)
    omega
  omega

public theorem pbtHomPtGcd_pos {p : HomPt3} (hp : p.Valid) : 0 < pbtHomPtGcd p := by
  unfold pbtHomPtGcd HomPt3.Valid at *
  have hwPos : 0 < p.w.natAbs := by omega
  have h1 : 0 < Nat.gcd p.w.natAbs p.x.natAbs := Nat.gcd_pos_of_pos_left _ hwPos
  have h2 : 0 < Nat.gcd (Nat.gcd p.w.natAbs p.x.natAbs) p.y.natAbs :=
    Nat.gcd_pos_of_pos_left _ h1
  exact Nat.gcd_pos_of_pos_left _ h2

public theorem pbtHomPtGcd_dvd (p : HomPt3) :
    (pbtHomPtGcd p : Int) ∣ p.x ∧ (pbtHomPtGcd p : Int) ∣ p.y ∧
    (pbtHomPtGcd p : Int) ∣ p.z ∧ (pbtHomPtGcd p : Int) ∣ p.w := by
  unfold pbtHomPtGcd
  have h_z : Nat.gcd (Nat.gcd (Nat.gcd p.w.natAbs p.x.natAbs) p.y.natAbs) p.z.natAbs ∣ p.z.natAbs :=
    Nat.gcd_dvd_right _ _
  have h_wxy : Nat.gcd (Nat.gcd (Nat.gcd p.w.natAbs p.x.natAbs) p.y.natAbs) p.z.natAbs ∣
      Nat.gcd (Nat.gcd p.w.natAbs p.x.natAbs) p.y.natAbs := Nat.gcd_dvd_left _ _
  have h_y : _ ∣ p.y.natAbs := Nat.dvd_trans h_wxy (Nat.gcd_dvd_right _ _)
  have h_wx : _ ∣ Nat.gcd p.w.natAbs p.x.natAbs := Nat.dvd_trans h_wxy (Nat.gcd_dvd_left _ _)
  have h_w : _ ∣ p.w.natAbs := Nat.dvd_trans h_wx (Nat.gcd_dvd_left _ _)
  have h_x : _ ∣ p.x.natAbs := Nat.dvd_trans h_wx (Nat.gcd_dvd_right _ _)
  exact ⟨int_dvd_of_nat_gcd_dvd h_x, int_dvd_of_nat_gcd_dvd h_y,
         int_dvd_of_nat_gcd_dvd h_z, int_dvd_of_nat_gcd_dvd h_w⟩

private theorem creal_div_cancel_of_mul_int {x w x' w' g : Int}
    (hw : 0 < w) (hw' : 0 < w') (hg : 0 < g)
    (hx : x' * g = x) (hwEq : w' * g = w) :
    CReal.ofRat (x' : Rat) / CReal.ofRat (w' : Rat) =
    CReal.ofRat (x : Rat) / CReal.ofRat (w : Rat) := by
  have hq : ((x' : Rat) / (w' : Rat)) = ((x : Rat) / (w : Rat)) := by
    have hwr : (w : Rat) ≠ 0 := by exact_mod_cast (show w ≠ 0 by omega)
    have hwr' : (w' : Rat) ≠ 0 := by exact_mod_cast (show w' ≠ 0 by omega)
    have hgr : (g : Rat) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
    have hxr : (x' : Rat) * (g : Rat) = (x : Rat) := by exact_mod_cast hx
    have hwrEq : (w' : Rat) * (g : Rat) = (w : Rat) := by exact_mod_cast hwEq
    rw [← hxr, ← hwrEq]
    grind
  rw [← rs_ofRat_div (x' : Rat) (w' : Rat), ← rs_ofRat_div (x : Rat) (w : Rat), hq]

/-- **Main Mid-BSP Homogeneous GCD Reduction Theorem (`pbt_reduce_hom_pt_val_eq`):**
For ANY valid homogeneous point `p` (`w > 0`), `p' = pbtReduceHomPt p` satisfies:
* `g = pbtHomPtGcd p > 0`, `g ∣ x, y, z, w`,
* `p'.Valid` (`w' > 0`) and `pbtHomPtGcd p' = 1` (lowest terms!),
* Exact `CReal³` rational point invariance: `PbtHomPtVal p' = PbtHomPtVal p`,
* Exact projective equivalence `homPtEq p' p = true`, and
* Exact plane-evaluation scaling & sign invariance for every `pl : HomPlane3`. -/
public theorem pbt_reduce_hom_pt_val_eq (p : HomPt3) (hp : p.Valid) :
    let p' := pbtReduceHomPt p
    let g := pbtHomPtGcd p
    0 < g ∧
    ((g : Int) ∣ p.x ∧ (g : Int) ∣ p.y ∧ (g : Int) ∣ p.z ∧ (g : Int) ∣ p.w) ∧
    p'.Valid ∧
    pbtHomPtGcd p' = 1 ∧
    PbtHomPtVal p' = PbtHomPtVal p ∧
    homPtEq p' p = true ∧
    ∀ pl : HomPlane3,
      evalHomPlaneInt p' pl * (g : Int) = evalHomPlaneInt p pl ∧
      pbtIntSign (evalHomPlaneInt p' pl) = pbtIntSign (evalHomPlaneInt p pl) := by
  have hgPos : 0 < pbtHomPtGcd p := pbtHomPtGcd_pos hp
  have hdvd := pbtHomPtGcd_dvd p
  dsimp only
  by_cases hle1 : pbtHomPtGcd p ≤ 1
  · have hg1 : pbtHomPtGcd p = 1 := by omega
    have hpEq : pbtReduceHomPt p = p := by unfold pbtReduceHomPt; simp [hle1]
    rw [hpEq]
    refine ⟨hgPos, hdvd, hp, hg1, rfl, ?_, fun pl => ?_⟩
    · unfold homPtEq; simp
    · rw [hg1]; simp
  · have hpEq : pbtReduceHomPt p =
        ⟨p.x / (pbtHomPtGcd p : Int), p.y / (pbtHomPtGcd p : Int),
         p.z / (pbtHomPtGcd p : Int), p.w / (pbtHomPtGcd p : Int)⟩ := by
      unfold pbtReduceHomPt; simp [hle1]
    rw [hpEq]
    have hxM : (p.x / (pbtHomPtGcd p : Int)) * (pbtHomPtGcd p : Int) = p.x :=
      int_ediv_mul_cancel_of_dvd hdvd.1
    have hyM : (p.y / (pbtHomPtGcd p : Int)) * (pbtHomPtGcd p : Int) = p.y :=
      int_ediv_mul_cancel_of_dvd hdvd.2.1
    have hzM : (p.z / (pbtHomPtGcd p : Int)) * (pbtHomPtGcd p : Int) = p.z :=
      int_ediv_mul_cancel_of_dvd hdvd.2.2.1
    have hwM : (p.w / (pbtHomPtGcd p : Int)) * (pbtHomPtGcd p : Int) = p.w :=
      int_ediv_mul_cancel_of_dvd hdvd.2.2.2
    have hgI : (0 : Int) < (pbtHomPtGcd p : Int) := by omega
    have hw'Pos : 0 < p.w / (pbtHomPtGcd p : Int) := by
      unfold HomPt3.Valid at hp
      apply Classical.byContradiction; intro hle
      have h1 : (p.w / (pbtHomPtGcd p : Int)) * (pbtHomPtGcd p : Int) ≤ 0 :=
        Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
      omega
    have hgcd1 : pbtHomPtGcd ⟨p.x / (pbtHomPtGcd p : Int), p.y / (pbtHomPtGcd p : Int),
        p.z / (pbtHomPtGcd p : Int), p.w / (pbtHomPtGcd p : Int)⟩ = 1 := by
      let g := pbtHomPtGcd p
      change Nat.gcd (Nat.gcd (Nat.gcd (p.w / (g : Int)).natAbs (p.x / (g : Int)).natAbs)
        (p.y / (g : Int)).natAbs) (p.z / (g : Int)).natAbs = 1
      have hdx : g ∣ p.x.natAbs := Int.ofNat_dvd_left.mp hdvd.1
      have hdy : g ∣ p.y.natAbs := Int.ofNat_dvd_left.mp hdvd.2.1
      have hdz : g ∣ p.z.natAbs := Int.ofNat_dvd_left.mp hdvd.2.2.1
      have hdw : g ∣ p.w.natAbs := Int.ofNat_dvd_left.mp hdvd.2.2.2
      rw [int_natAbs_ediv_ofNat hdw, int_natAbs_ediv_ofNat hdx,
          int_natAbs_ediv_ofNat hdy, int_natAbs_ediv_ofNat hdz]
      exact nat_gcd_div_eq_one hgPos
    have hValEq : PbtHomPtVal ⟨p.x / (pbtHomPtGcd p : Int), p.y / (pbtHomPtGcd p : Int),
        p.z / (pbtHomPtGcd p : Int), p.w / (pbtHomPtGcd p : Int)⟩ = PbtHomPtVal p := by
      unfold PbtHomPtVal homPtToPt3; dsimp only
      congr 1
      · exact creal_div_cancel_of_mul_int hp hw'Pos hgI hxM hwM
      · congr 1
        · exact creal_div_cancel_of_mul_int hp hw'Pos hgI hyM hwM
        · exact creal_div_cancel_of_mul_int hp hw'Pos hgI hzM hwM
    have hEqB : homPtEq ⟨p.x / (pbtHomPtGcd p : Int), p.y / (pbtHomPtGcd p : Int),
        p.z / (pbtHomPtGcd p : Int), p.w / (pbtHomPtGcd p : Int)⟩ p = true := by
      unfold homPtEq; dsimp only
      simp only [Bool.and_eq_true, beq_iff_eq]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · calc (p.x / (pbtHomPtGcd p : Int)) * p.w
            = (p.x / (pbtHomPtGcd p : Int)) * ((p.w / (pbtHomPtGcd p : Int)) *
                (pbtHomPtGcd p : Int)) := by rw [hwM]
          _ = ((p.x / (pbtHomPtGcd p : Int)) * (pbtHomPtGcd p : Int)) *
                (p.w / (pbtHomPtGcd p : Int)) := by grind
          _ = p.x * (p.w / (pbtHomPtGcd p : Int)) := by rw [hxM]
      · calc (p.y / (pbtHomPtGcd p : Int)) * p.w
            = (p.y / (pbtHomPtGcd p : Int)) * ((p.w / (pbtHomPtGcd p : Int)) *
                (pbtHomPtGcd p : Int)) := by rw [hwM]
          _ = ((p.y / (pbtHomPtGcd p : Int)) * (pbtHomPtGcd p : Int)) *
                (p.w / (pbtHomPtGcd p : Int)) := by grind
          _ = p.y * (p.w / (pbtHomPtGcd p : Int)) := by rw [hyM]
      · calc (p.z / (pbtHomPtGcd p : Int)) * p.w
            = (p.z / (pbtHomPtGcd p : Int)) * ((p.w / (pbtHomPtGcd p : Int)) *
                (pbtHomPtGcd p : Int)) := by rw [hwM]
          _ = ((p.z / (pbtHomPtGcd p : Int)) * (pbtHomPtGcd p : Int)) *
                (p.w / (pbtHomPtGcd p : Int)) := by grind
          _ = p.z * (p.w / (pbtHomPtGcd p : Int)) := by rw [hzM]
    refine ⟨hgPos, hdvd, hw'Pos, hgcd1, hValEq, hEqB, fun pl => ?_⟩
    have hEv : evalHomPlaneInt ⟨p.x / (pbtHomPtGcd p : Int), p.y / (pbtHomPtGcd p : Int),
        p.z / (pbtHomPtGcd p : Int), p.w / (pbtHomPtGcd p : Int)⟩ pl * (pbtHomPtGcd p : Int) =
        evalHomPlaneInt p pl := by
      unfold evalHomPlaneInt; dsimp only
      calc (pl.a * (p.x / (pbtHomPtGcd p : Int)) + pl.b * (p.y / (pbtHomPtGcd p : Int)) +
            pl.c * (p.z / (pbtHomPtGcd p : Int)) + pl.d * (p.w / (pbtHomPtGcd p : Int))) *
              (pbtHomPtGcd p : Int)
          = pl.a * ((p.x / (pbtHomPtGcd p : Int)) * (pbtHomPtGcd p : Int)) +
            pl.b * ((p.y / (pbtHomPtGcd p : Int)) * (pbtHomPtGcd p : Int)) +
            pl.c * ((p.z / (pbtHomPtGcd p : Int)) * (pbtHomPtGcd p : Int)) +
            pl.d * ((p.w / (pbtHomPtGcd p : Int)) * (pbtHomPtGcd p : Int)) := by grind
        _ = pl.a * p.x + pl.b * p.y + pl.c * p.z + pl.d * p.w := by rw [hxM, hyM, hzM, hwM]
    refine ⟨hEv, ?_⟩
    unfold pbtIntSign
    let ev' := evalHomPlaneInt ⟨p.x / (pbtHomPtGcd p : Int), p.y / (pbtHomPtGcd p : Int),
        p.z / (pbtHomPtGcd p : Int), p.w / (pbtHomPtGcd p : Int)⟩ pl
    have hSignLt : ev' < 0 ↔ evalHomPlaneInt p pl < 0 := by
      have hEv' : ev' * (pbtHomPtGcd p : Int) = evalHomPlaneInt p pl := hEv
      rw [← hEv']; constructor
      · intro h; exact Int.mul_neg_of_neg_of_pos h hgI
      · intro h; apply Classical.byContradiction; intro hge
        have : 0 ≤ ev' * (pbtHomPtGcd p : Int) := Int.mul_nonneg (by omega) (by omega)
        omega
    have hSignGt : 0 < ev' ↔ 0 < evalHomPlaneInt p pl := by
      have hEv' : ev' * (pbtHomPtGcd p : Int) = evalHomPlaneInt p pl := hEv
      rw [← hEv']; constructor
      · intro h; exact Int.mul_pos h hgI
      · intro h; apply Classical.byContradiction; intro hle
        have : ev' * (pbtHomPtGcd p : Int) ≤ 0 :=
          Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
        omega
    by_cases h1 : ev' < 0
    · simp only [ev', h1, hSignLt.mp h1, ↓reduceIte]
    · have h1' : ¬ evalHomPlaneInt p pl < 0 := fun h => h1 (hSignLt.mpr h)
      by_cases h2 : 0 < ev'
      · simp only [ev', h1, h2, h1', hSignGt.mp h2, ↓reduceIte]
      · have h2' : ¬ 0 < evalHomPlaneInt p pl := fun h => h2 (hSignGt.mpr h)
        simp only [ev', h1, h2, h1', h2', ↓reduceIte]

/-! ### Exact Euclidean Step Potential for Total `brep_pbt_bi_gcd` -/

public theorem pbtGcdStepsBound_swap {a b : Nat} (ha : 0 < a) (hab : a < b) :
    pbtGcdStepsBound b a + 1 = pbtGcdStepsBound a b := by
  unfold pbtGcdStepsBound
  have hb : b ≠ 0 := by omega
  have ha' : a ≠ 0 := by omega
  have hba : ¬ b < a := by omega
  simp [hb, ha', hab, hba, Nat.mul_comm]

private theorem nat_log2_mul2_le {x y : Nat} (hx : 0 < x) (hxy : 2 * x ≤ y) :
    Nat.log2 x + 1 ≤ Nat.log2 y := by
  have h1 : 2 ^ Nat.log2 x ≤ x := Nat.log2_self_le (Nat.ne_of_gt hx)
  have h2 : 2 ^ (Nat.log2 x + 1) ≤ y := by
    rw [Nat.pow_succ, Nat.mul_comm]; omega
  exact (Nat.le_log2 (by omega)).mpr h2

public theorem pbtGcdStepsBound_mod_lt {a b : Nat} (hb : 0 < b) (hba : b ≤ a) (hr : 0 < a % b) :
    pbtGcdStepsBound b (a % b) + 1 ≤ pbtGcdStepsBound a b := by
  have hmod_lt : a % b < b := Nat.mod_lt a hb
  have h2r : 2 * (a % b) < a := by
    by_cases hhalf : 2 * b ≤ a
    · omega
    · have hq1 : a / b = 1 := by
        have hge : 1 ≤ a / b := Nat.div_pos hba hb
        have hlt : a / b < 2 := Nat.div_lt_of_lt_mul (by omega)
        omega
      have hdm := Nat.div_add_mod a b
      rw [hq1, Nat.mul_one] at hdm; omega
  have hprod : 2 * (b * (a % b)) ≤ a * b := by
    have h1 : 2 * (b * (a % b)) = b * (2 * (a % b)) := by grind
    rw [h1, Nat.mul_comm a b]
    exact Nat.mul_le_mul_left b (by omega)
  have hlog : Nat.log2 (b * (a % b)) + 1 ≤ Nat.log2 (a * b) :=
    nat_log2_mul2_le (Nat.mul_pos hb hr) hprod
  unfold pbtGcdStepsBound
  have hrne : a % b ≠ 0 := by omega
  have hbne : b ≠ 0 := by omega
  have hnb : ¬ b < a % b := by omega
  have hna : ¬ a < b := by omega
  simp [hrne, hbne, hnb, hna]; omega

public theorem pbtGcdStepsBound_le_limbs {a b alen blen : Nat}
    (ha : a < pbtLimbBase ^ alen) (hb : b < pbtLimbBase ^ blen) :
    pbtGcdStepsBound a b ≤ 32 * (alen + blen) + 2 := by
  unfold pbtGcdStepsBound
  by_cases hb0 : b = 0
  · simp [hb0]
  · simp only [hb0, ↓reduceIte]
    have hpow : pbtLimbBase = 2 ^ 32 := by unfold pbtLimbBase; decide
    have hprod : a * b < 2 ^ (32 * (alen + blen)) := by
      have h1 : a * b < pbtLimbBase ^ alen * pbtLimbBase ^ blen := Nat.mul_lt_mul'' ha hb
      rw [← Nat.pow_add, hpow, ← Nat.pow_mul] at h1
      exact h1
    have hlog : Nat.log2 (a * b) ≤ 32 * (alen + blen) := by
      by_cases hab0 : a * b = 0
      · rw [hab0]; simp
      · have := @Nat.log2_lt (a * b) (32 * (alen + blen)) hab0
        have hlt : Nat.log2 (a * b) < 32 * (alen + blen) := this.mpr hprod
        omega
    split <;> omega

/-- Combined mathematical total-correctness summary for `pbtReduceHomPt`:
for any valid `p` with limb-length bound `maxL`, `pbtReduceHomPtArenaBound maxL` suffices to
compute the exact reduced lowest-terms representative `p'` with `PbtHomPtVal p' = PbtHomPtVal p`. -/
public theorem pbt_reduce_hom_pt_total_and_exact (p : HomPt3) (hp : p.Valid) (maxL : Nat)
    (hx : p.x.natAbs < pbtLimbBase ^ maxL) (hy : p.y.natAbs < pbtLimbBase ^ maxL)
    (hz : p.z.natAbs < pbtLimbBase ^ maxL) (hw : p.w.natAbs < pbtLimbBase ^ maxL) :
    let g1 := Nat.gcd p.w.natAbs p.x.natAbs
    let g2 := Nat.gcd g1 p.y.natAbs
    pbtGcdStepsBound p.w.natAbs p.x.natAbs ≤ 32 * (maxL + maxL) + 2 ∧
    pbtGcdStepsBound g1 p.y.natAbs ≤ 32 * (maxL + maxL) + 2 ∧
    pbtGcdStepsBound g2 p.z.natAbs ≤ 32 * (maxL + maxL) + 2 ∧
    (pbtReduceHomPt p).Valid ∧
    pbtHomPtGcd (pbtReduceHomPt p) = 1 ∧
    PbtHomPtVal (pbtReduceHomPt p) = PbtHomPtVal p := by
  have hg1_lt : Nat.gcd p.w.natAbs p.x.natAbs < pbtLimbBase ^ maxL :=
    Nat.lt_of_le_of_lt (Nat.gcd_le_left _ (by unfold HomPt3.Valid at hp; omega)) hw
  have hg1_pos : 0 < Nat.gcd p.w.natAbs p.x.natAbs :=
    Nat.gcd_pos_of_pos_left _ (by unfold HomPt3.Valid at hp; omega)
  have hg2_lt : Nat.gcd (Nat.gcd p.w.natAbs p.x.natAbs) p.y.natAbs < pbtLimbBase ^ maxL :=
    Nat.lt_of_le_of_lt (Nat.gcd_le_left _ hg1_pos) hg1_lt
  have hred := pbt_reduce_hom_pt_val_eq p hp
  exact ⟨pbtGcdStepsBound_le_limbs hw hx,
         pbtGcdStepsBound_le_limbs hg1_lt hy,
         pbtGcdStepsBound_le_limbs hg2_lt hz,
         hred.2.2.1, hred.2.2.2.1, hred.2.2.2.2.1⟩

/-! ## 2. Arbitrary-Depth Polyhedral Shell Nesting Tree: Uniqueness, Acyclicity, & Parity -/

private theorem foldl_count_step (f : Nat → Bool) (m : Nat) :
    (List.range (m + 1)).foldl (fun acc i => if f i then acc + 1 else acc) 0 =
    (List.range m).foldl (fun acc i => if f i then acc + 1 else acc) 0 +
      (if f m then 1 else 0) := by
  rw [List.range_succ, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  split <;> omega

private theorem foldl_count_le_range (f : Nat → Bool) (m : Nat) :
    (List.range m).foldl (fun acc i => if f i then acc + 1 else acc) 0 ≤ m := by
  induction m with
  | zero => simp
  | succ k ih => rw [foldl_count_step]; split <;> omega

private theorem foldl_count_mono (f g : Nat → Bool) (m : Nat)
    (h : ∀ i, i < m → f i = true → g i = true) :
    (List.range m).foldl (fun acc i => if f i then acc + 1 else acc) 0 ≤
    (List.range m).foldl (fun acc i => if g i then acc + 1 else acc) 0 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [foldl_count_step, foldl_count_step]
    have h1 := ih (fun i hi => h i (by omega))
    by_cases hfk : f k = true
    · have hgk := h k (by omega) hfk; simp [hfk, hgk]; omega
    · simp [hfk]; split <;> omega

private theorem foldl_count_lt_of_strict (f g : Nat → Bool) (m : Nat)
    (h : ∀ i, i < m → f i = true → g i = true)
    (w : Nat) (hw : w < m) (hfw : f w = false) (hgw : g w = true) :
    (List.range m).foldl (fun acc i => if f i then acc + 1 else acc) 0 <
    (List.range m).foldl (fun acc i => if g i then acc + 1 else acc) 0 := by
  induction m with
  | zero => omega
  | succ k ih =>
    rw [foldl_count_step, foldl_count_step]
    by_cases hwk : w = k
    · subst hwk
      have hle := foldl_count_mono f g w (fun i hi => h i (by omega))
      simp [hfw, hgw]; omega
    · have hlt := ih (fun i hi => h i (by omega)) (by omega)
      by_cases hfk : f k = true
      · have hgk := h k (by omega) hfk; simp [hfk, hgk]; omega
      · simp [hfk]; split <;> omega

private theorem foldl_count_eq_zero_iff (f : Nat → Bool) (m : Nat) :
    (List.range m).foldl (fun acc i => if f i then acc + 1 else acc) 0 = 0 ↔
    ∀ i, i < m → f i = false := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [foldl_count_step]; constructor
    · intro h i hi
      by_cases hik : i = k
      · subst hik; apply Classical.byContradiction; intro hne
        have hft : f i = true := by cases hf : f i <;> simp_all
        simp [hft] at h
      · have hfk : f k = false := by
          cases hf : f k
          · rfl
          · simp [hf] at h
        simp [hfk] at h
        exact ih.mp h i (by omega)
    · intro hall
      have hfk := hall k (by omega)
      have hpre := ih.mpr (fun i hi => hall i (by omega))
      simp [hfk, hpre]

private theorem foldl_count_eq_one_of_unique (f : Nat → Bool) (m u : Nat)
    (hu : u < m) (hfu : f u = true) (huniq : ∀ i, i < m → f i = true → i = u) :
    (List.range m).foldl (fun acc i => if f i then acc + 1 else acc) 0 = 1 := by
  induction m with
  | zero => omega
  | succ k ih =>
    rw [foldl_count_step]
    by_cases huk : u = k
    · subst huk
      have h0 : (List.range u).foldl (fun acc i => if f i then acc + 1 else acc) 0 = 0 :=
        (foldl_count_eq_zero_iff f u).mpr fun i hi => by
          cases hf : f i
          · rfl
          · exfalso; have := huniq i (by omega) hf; omega
      simp [h0, hfu]
    · have hfk : f k = false := by
        cases hf : f k
        · rfl
        · exfalso; have := huniq k (by omega) hf; omega
      have h1 := ih (by omega) (fun i hi hfi => huniq i (by omega) hfi)
      simp [hfk, h1]

public theorem pbtNestingAncestorCount_lt_n {n : Nat} {volSign : List Int} {contains : List Nat}
    (hv : PbtNestingInputValid n volSign contains) {k : Nat} (hk : k < n) :
    pbtNestingAncestorCount n contains k < n := by
  unfold pbtNestingAncestorCount
  have h1 : (List.range n).foldl
      (fun acc a => if (contains.getD (a * n + k) 0 == 1) = true then acc + 1 else acc) 0 <
      (List.range n).foldl (fun acc _ => if true then acc + 1 else acc) 0 := by
    refine foldl_count_lt_of_strict _ _ n (fun _ _ _ => rfl) k hk ?_ rfl
    have hirr := hv.2.2.2.2.2.1 k hk
    rw [hirr]; decide
  have hall : ∀ m, (List.range m).foldl (fun acc _ => if true then acc + 1 else acc) 0 = m := by
    intro m; induction m with
    | zero => simp
    | succ t ih => rw [foldl_count_step, ih]; simp
  rw [hall] at h1; exact h1

public theorem pbtNestingAncestorCount_lt_of_contains {n : Nat} {volSign : List Int}
    {contains : List Nat} (hv : PbtNestingInputValid n volSign contains)
    {i j : Nat} (hi : i < n) (hj : j < n) (hij : contains.getD (i * n + j) 0 = 1) :
    pbtNestingAncestorCount n contains i < pbtNestingAncestorCount n contains j := by
  unfold pbtNestingAncestorCount
  refine foldl_count_lt_of_strict
    (fun a => contains.getD (a * n + i) 0 == 1)
    (fun a => contains.getD (a * n + j) 0 == 1) n ?_ i hi ?_ ?_
  · intro a ha hai
    simp only [beq_iff_eq] at hai ⊢
    exact hv.2.2.2.2.2.2.2.1 a i j ha hi hj hai hij
  · rw [hv.2.2.2.2.2.1 i hi]; decide
  · rw [hij]; decide

public theorem pbtNestingAncestorCount_zero_iff {n : Nat} {contains : List Nat} {k : Nat} :
    pbtNestingAncestorCount n contains k = 0 ↔
    ∀ a, a < n → contains.getD (a * n + k) 0 ≠ 1 := by
  unfold pbtNestingAncestorCount
  rw [foldl_count_eq_zero_iff]
  constructor
  · intro h a ha heq; have := h a ha; rw [heq] at this; exact absurd this (by decide)
  · intro h a ha; exact beq_false_of_ne (h a ha)

private theorem pbtNesting_ancestors_max {n : Nat} {volSign : List Int} {contains : List Nat}
    (hv : PbtNestingInputValid n volSign contains) {k : Nat} (hk : k < n)
    (hpos : 0 < pbtNestingAncestorCount n contains k) :
    ∃ p, p < n ∧ contains.getD (p * n + k) 0 = 1 ∧
      ∀ q, q < n → contains.getD (q * n + k) 0 = 1 → q ≠ p →
        contains.getD (q * n + p) 0 = 1 := by
  have hex : ∃ a, a < n ∧ contains.getD (a * n + k) 0 = 1 := by
    apply Classical.byContradiction; intro hnone
    have h0 : pbtNestingAncestorCount n contains k = 0 :=
      pbtNestingAncestorCount_zero_iff.mpr fun a ha h1 => hnone ⟨a, ha, h1⟩
    omega
  -- Pick an ancestor of k maximizing pbtNestingAncestorCount over {0..m-1}
  suffices hgen : ∀ m, m ≤ n →
      (∃ a, a < m ∧ contains.getD (a * n + k) 0 = 1) →
      ∃ p, p < m ∧ contains.getD (p * n + k) 0 = 1 ∧
        ∀ q, q < m → contains.getD (q * n + k) 0 = 1 → q ≠ p →
          contains.getD (q * n + p) 0 = 1 from hgen n (Nat.le_refl _) hex
  intro m hm hexm
  induction m with
  | zero => rcases hexm with ⟨a, ha, _⟩; omega
  | succ t ih =>
    by_cases hprev : ∃ a, a < t ∧ contains.getD (a * n + k) 0 = 1
    · obtain ⟨p, hpt, hpk, hmax⟩ := ih (by omega) hprev
      by_cases htk : contains.getD (t * n + k) 0 = 1
      · rcases hv.2.2.2.2.2.2.2.2.1 t p k (by omega) (by omega) hk htk hpk (by omega) with
          htp | hpt_c
        · refine ⟨p, by omega, hpk, fun q hq hqk hqp => ?_⟩
          by_cases hqt : q = t
          · subst hqt; exact htp
          · exact hmax q (by omega) hqk hqp
        · refine ⟨t, by omega, htk, fun q hq hqk hqt => ?_⟩
          by_cases hqp : q = p
          · subst hqp; exact hpt_c
          · exact hv.2.2.2.2.2.2.2.1 q p t (by omega) (by omega) (by omega)
              (hmax q (by omega) hqk hqp) hpt_c
      · refine ⟨p, by omega, hpk, fun q hq hqk hqp => ?_⟩
        by_cases hqt : q = t
        · subst hqt; exact absurd hqk htk
        · exact hmax q (by omega) hqk hqp
    · rcases hexm with ⟨a, ha, hak⟩
      have hat : a = t := by
        apply Classical.byContradiction; intro hne; exact hprev ⟨a, by omega, hak⟩
      subst hat
      refine ⟨a, by omega, hak, fun q hq hqk hqa => ?_⟩
      exfalso; exact hprev ⟨q, by omega, hqk⟩

public theorem pbtNesting_immediate_parent_depth {n : Nat} {volSign : List Int}
    {contains : List Nat} (hv : PbtNestingInputValid n volSign contains)
    {k p : Nat} (hk : k < n) (hp : p < n) (hpk : contains.getD (p * n + k) 0 = 1)
    (himm : ∀ q, q < n → contains.getD (q * n + k) 0 = 1 → q ≠ p →
      contains.getD (q * n + p) 0 = 1) :
    pbtNestingAncestorCount n contains p + 1 = pbtNestingAncestorCount n contains k := by
  -- Every ancestor q of k is either p or an ancestor of p (and vice versa!)
  have hbij : ∀ m, m ≤ n →
      (List.range m).foldl
        (fun acc q => if (contains.getD (q * n + k) 0 == 1) then acc + 1 else acc) 0 =
      (List.range m).foldl
        (fun acc q => if (contains.getD (q * n + p) 0 == 1) then acc + 1 else acc) 0 +
      (if p < m then 1 else 0) := by
    intro m hm
    induction m with
    | zero => simp
    | succ t ih =>
      rw [foldl_count_step, foldl_count_step, ih (by omega)]
      by_cases hpt : p = t
      · subst hpt
        have hirr := hv.2.2.2.2.2.1 p hp
        rw [hpk, hirr]; simp only [beq_self_eq_true, ↓reduceIte,
          show (0 == 1) = false by decide, Bool.false_eq_true,
          show p < p + 1 by omega, Nat.lt_irrefl]
      · have hiff : (contains.getD (t * n + k) 0 == 1) = (contains.getD (t * n + p) 0 == 1) := by
          rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; constructor
          · intro htk; exact himm t (by omega) htk (Ne.symm hpt)
          · intro htp; exact hv.2.2.2.2.2.2.2.1 t p k (by omega) hp hk htp hpk
        rw [hiff]
        have hltIff : (p < t + 1) ↔ (p < t) := by omega
        simp only [hltIff]; split <;> split <;> omega
  have hfull := hbij n (Nat.le_refl _)
  simp only [hp, ↓reduceIte] at hfull
  unfold pbtNestingAncestorCount; omega

public theorem pbtNesting_immediate_parent_unique {n : Nat} {volSign : List Int}
    {contains : List Nat} (hv : PbtNestingInputValid n volSign contains)
    {k p q : Nat} (hk : k < n) (hp : p < n) (hq : q < n)
    (hpk : contains.getD (p * n + k) 0 = 1) (hqk : contains.getD (q * n + k) 0 = 1)
    (hdp : pbtNestingAncestorCount n contains p + 1 = pbtNestingAncestorCount n contains k)
    (hdq : pbtNestingAncestorCount n contains q + 1 = pbtNestingAncestorCount n contains k) :
    p = q := by
  apply Classical.byContradiction; intro hne
  rcases hv.2.2.2.2.2.2.2.2.1 p q k hp hq hk hpk hqk hne with hpq | hqp
  · have := pbtNestingAncestorCount_lt_of_contains hv hp hq hpq; omega
  · have := pbtNestingAncestorCount_lt_of_contains hv hq hp hqp; omega

private theorem foldl_pick_unique (f : Nat → Bool) (m u init : Nat)
    (hu : u < m) (hfu : f u = true) (huniq : ∀ i, i < m → f i = true → i = u) :
    (List.range m).foldl (fun par a => if f a then a else par) init = u := by
  induction m with
  | zero => omega
  | succ t ih =>
    rw [List.range_succ, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
    by_cases hut : u = t
    · subst hut; simp [hfu]
    · have hft : f t = false := by
        cases h : f t
        · rfl
        · exfalso; exact hut (huniq t (by omega) h).symm
      simp [hft, ih (by omega) (fun i hi hfi => huniq i (by omega) hfi)]

public theorem pbtBuildNestingParentAt_eq_unique {n : Nat} {volSign : List Int}
    {contains : List Nat} (hv : PbtNestingInputValid n volSign contains)
    {k p : Nat} (hk : k < n) (hp : p < n)
    (hpk : contains.getD (p * n + k) 0 = 1)
    (hdp : pbtNestingAncestorCount n contains p + 1 = pbtNestingAncestorCount n contains k) :
    pbtBuildNestingParentAt n contains k = p := by
  unfold pbtBuildNestingParentAt
  have hdk_ne : pbtNestingAncestorCount n contains k ≠ 0 := by omega
  simp only [hdk_ne, ↓reduceIte]
  refine foldl_pick_unique _ n p pbtNoParent hp (by rw [hpk, hdp]; simp) ?_
  intro a ha hfa
  simp only [Bool.and_eq_true, beq_iff_eq] at hfa
  exact pbtNesting_immediate_parent_unique hv hk ha hp hfa.1 hpk hfa.2 hdp

public theorem pbtParentIter_depth_drop {n : Nat} {parent depth : List Nat}
    (hwf : PbtNestingForestWf n parent depth) :
    ∀ steps i j, i < n → pbtParentIter parent steps i = some j →
      j < n ∧ depth.getD j 0 + steps = depth.getD i 0 := by
  intro steps
  induction steps with
  | zero =>
    intro i j hi hj
    simp only [pbtParentIter, Option.some.injEq] at hj
    subst hj; exact ⟨hi, by omega⟩
  | succ s ih =>
    intro i j hi hj
    unfold pbtParentIter at hj
    have hp_get : parent.getD i pbtNoParent = parent.getD i 0 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [hwf.2.1]; exact hi)]
      rfl
    rw [hp_get] at hj
    by_cases hno : parent.getD i 0 = pbtNoParent
    · simp only [hno, ↓reduceIte] at hj; cases hj
    · simp only [hno, ↓reduceIte] at hj
      have hcase := (hwf.2.2.2 i hi).2
      rcases hcase with ⟨hpar, _⟩ | ⟨hpLt, hdep⟩
      · exact absurd hpar hno
      · obtain ⟨hjLt, hds⟩ := ih (parent.getD i 0) j hpLt hj
        exact ⟨hjLt, by omega⟩

public theorem pbtParentIter_acyclic {n : Nat} {parent depth : List Nat}
    (hwf : PbtNestingForestWf n parent depth)
    {i steps : Nat} (hi : i < n) (hsteps : 0 < steps) :
    pbtParentIter parent steps i ≠ some i := by
  intro heq
  have ⟨_, hdrop⟩ := pbtParentIter_depth_drop hwf steps i i hi heq
  omega

/-- **Main Nesting Tree Well-Formedness, Uniqueness, Acyclicity, & Parity Theorem
(`pbt_nesting_tree_wf_acyclic_and_parity`):**
For ANY valid nesting input `PbtNestingInputValid n volSign contains` at arbitrary depth `d ≥ 0`:
1. `PbtNestingForestWf n parent depth` holds (so `depth[parent[i]] + 1 = depth[i]`).
2. `parent[k] = pbtNoParent ↔` `k` has zero strict ancestors (`depth[k] = 0`).
3. `parent[k] = p < n ↔` `p` is the UNIQUE immediate parent of `k` (`contains[p, k] = 1` and
   every other strict ancestor `q` of `k` strictly contains `p`).
4. Strictly acyclic: `∀ i < n, ∀ steps ≥ 1, pbtParentIter parent steps i ≠ some i`.
5. Exact alternating volume-sign parity at ALL depths: `volSign[k] = (-1)^depth[k]`. -/
public theorem pbt_nesting_tree_wf_acyclic_and_parity
    (n : Nat) (volSign : List Int) (contains : List Nat)
    (hv : PbtNestingInputValid n volSign contains) :
    let parent := pbtBuildNestingParent n contains
    let depth := pbtBuildNestingDepth n contains
    PbtNestingForestWf n parent depth ∧
    (∀ k, k < n →
      (parent.getD k 0 = pbtNoParent ↔ ∀ a, a < n → contains.getD (a * n + k) 0 = 0)) ∧
    (∀ k p, k < n → p < n →
      (parent.getD k 0 = p ↔
        contains.getD (p * n + k) 0 = 1 ∧
        ∀ q, q < n → contains.getD (q * n + k) 0 = 1 → q ≠ p →
          contains.getD (q * n + p) 0 = 1)) ∧
    (∀ i steps, i < n → 0 < steps → pbtParentIter parent steps i ≠ some i) ∧
    (∀ k, k < n →
      volSign.getD k 0 = if depth.getD k 0 % 2 = 0 then 1 else -1) := by
  intro parent depth
  have hParLen : parent.length = n := by simp [parent, pbtBuildNestingParent]
  have hDepLen : depth.length = n := by simp [depth, pbtBuildNestingDepth]
  have hDepGet : ∀ k, k < n → depth.getD k 0 = pbtNestingAncestorCount n contains k := by
    intro k hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hDepLen]; exact hk)]
    simp [depth, pbtBuildNestingDepth]
  have hParGet : ∀ k, k < n → parent.getD k 0 = pbtBuildNestingParentAt n contains k := by
    intro k hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hParLen]; exact hk)]
    simp [parent, pbtBuildNestingParent]
  have hwf : PbtNestingForestWf n parent depth := by
    refine ⟨hv.1, hParLen, hDepLen, fun k hk => ?_⟩
    rw [hDepGet k hk, hParGet k hk]
    refine ⟨pbtNestingAncestorCount_lt_n hv hk, ?_⟩
    by_cases hd0 : pbtNestingAncestorCount n contains k = 0
    · left; refine ⟨?_, hd0⟩; unfold pbtBuildNestingParentAt; simp [hd0]
    · right
      obtain ⟨p, hpLt, hpk, himm⟩ := pbtNesting_ancestors_max hv hk (by omega)
      have hdp := pbtNesting_immediate_parent_depth hv hk hpLt hpk himm
      have hpeq := pbtBuildNestingParentAt_eq_unique hv hk hpLt hpk hdp
      rw [hpeq, hDepGet p hpLt]
      exact ⟨hpLt, hdp⟩
  refine ⟨hwf, ?_, ?_, fun i steps hi hst => pbtParentIter_acyclic hwf hi hst, ?_⟩
  · intro k hk
    rw [hParGet k hk]
    constructor
    · intro hno a ha
      have hd0 : pbtNestingAncestorCount n contains k = 0 := by
        apply Classical.byContradiction; intro hne
        obtain ⟨p, hpLt, hpk, himm⟩ := pbtNesting_ancestors_max hv hk (by omega)
        have hdp := pbtNesting_immediate_parent_depth hv hk hpLt hpk himm
        have hpeq := pbtBuildNestingParentAt_eq_unique hv hk hpLt hpk hdp
        have : p = pbtNoParent := hpeq.symm.trans hno
        have hmax := hv.1
        unfold pbtNoParent at this; unfold pbtNestMaxShells at hmax; omega
      have hne1 := pbtNestingAncestorCount_zero_iff.mp hd0 a ha
      have hle1 := hv.2.2.2.2.1 a k ha hk
      omega
    · intro hall
      have hd0 : pbtNestingAncestorCount n contains k = 0 :=
        pbtNestingAncestorCount_zero_iff.mpr fun a ha h1 => by
          have := hall a ha; omega
      unfold pbtBuildNestingParentAt; simp only [hd0, ↓reduceIte]
  · intro k p hk hp
    rw [hParGet k hk]
    constructor
    · intro hpeq
      have hne0 : pbtNestingAncestorCount n contains k ≠ 0 := by
        intro hd0
        have : pbtBuildNestingParentAt n contains k = pbtNoParent := by
          unfold pbtBuildNestingParentAt; simp [hd0]
        have : p = pbtNoParent := hpeq.symm.trans this
        have hmax := hv.1
        unfold pbtNoParent at this; unfold pbtNestMaxShells at hmax; omega
      obtain ⟨p', hp'Lt, hp'k, himm'⟩ := pbtNesting_ancestors_max hv hk (by omega)
      have hdp' := pbtNesting_immediate_parent_depth hv hk hp'Lt hp'k himm'
      have hEqP := pbtBuildNestingParentAt_eq_unique hv hk hp'Lt hp'k hdp'
      have : p' = p := hEqP.symm.trans hpeq
      subst this; exact ⟨hp'k, himm'⟩
    · rintro ⟨hpk, himm⟩
      have hdp := pbtNesting_immediate_parent_depth hv hk hp hpk himm
      exact pbtBuildNestingParentAt_eq_unique hv hk hp hpk hdp
  · intro k hk
    rw [hDepGet k hk]
    exact hv.2.2.2.2.2.2.2.2.2 k hk

/-- Total-correctness mathematical theorem packaging `pbt_nesting_tree_wf_acyclic_and_parity`. -/
public theorem pbt_build_nesting_tree_total_and_sound
    (n : Nat) (volSign : List Int) (contains : List Nat) :
    PbtNestingInputValid n volSign contains →
    let parent := pbtBuildNestingParent n contains
    let depth := pbtBuildNestingDepth n contains
    PbtNestingForestWf n parent depth ∧
    (∀ i steps, i < n → 0 < steps → pbtParentIter parent steps i ≠ some i) ∧
    (∀ k, k < n →
      volSign.getD k 0 = if depth.getD k 0 % 2 = 0 then 1 else -1) := by
  intro hv
  have h := pbt_nesting_tree_wf_acyclic_and_parity n volSign contains hv
  exact ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩

/-! ## 3. Arbitrary-Depth Parity-Depth Inclusion-Exclusion & Requicha `Set3` Booleans -/

private theorem pbtParentIter_inSh_active {n : Nat} {parent depth inSh : List Nat}
    (hv : PbtNestForestViewValid n parent depth inSh) :
    ∀ steps i j, i < n → inSh.getD i 0 = 1 → pbtParentIter parent steps i = some j →
      j < n ∧ inSh.getD j 0 = 1 ∧ depth.getD j 0 + steps = depth.getD i 0 := by
  intro steps
  induction steps with
  | zero =>
    intro i j hi hact hj
    simp only [pbtParentIter, Option.some.injEq] at hj
    subst hj; exact ⟨hi, hact, by omega⟩
  | succ s ih =>
    intro i j hi hact hj
    unfold pbtParentIter at hj
    have hp_get : parent.getD i pbtNoParent = parent.getD i 0 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [hv.1.2.1]; exact hi)]
      rfl
    rw [hp_get] at hj
    by_cases hno : parent.getD i 0 = pbtNoParent
    · simp only [hno, ↓reduceIte] at hj; cases hj
    · simp only [hno, ↓reduceIte] at hj
      rcases (hv.1.2.2.2 i hi).2 with ⟨hpar, _⟩ | ⟨hpLt, hdep⟩
      · exact absurd hpar hno
      · have hpAct : inSh.getD (parent.getD i 0) 0 = 1 :=
          hv.2.2.2.1 i hi hpLt hact
        obtain ⟨hjLt, hjAct, hds⟩ := ih (parent.getD i 0) j hpLt hpAct hj
        exact ⟨hjLt, hjAct, by omega⟩

private theorem pbtParentIter_exists_of_le_depth {n : Nat} {parent depth : List Nat}
    (hwf : PbtNestingForestWf n parent depth) :
    ∀ steps i, i < n → steps ≤ depth.getD i 0 →
      ∃ j, j < n ∧ pbtParentIter parent steps i = some j ∧
        depth.getD j 0 + steps = depth.getD i 0 := by
  intro steps
  induction steps with
  | zero =>
    intro i hi _
    exact ⟨i, hi, rfl, by omega⟩
  | succ s ih =>
    intro i hi hle
    rcases (hwf.2.2.2 i hi).2 with ⟨_, hd0⟩ | ⟨hpLt, hdep⟩
    · omega
    · obtain ⟨j, hjLt, hiter, hds⟩ := ih (parent.getD i 0) hpLt (by omega)
      have hp_get : parent.getD i pbtNoParent = parent.getD i 0 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [hwf.2.1]; exact hi)]
        rfl
      have hne : parent.getD i 0 ≠ pbtNoParent := by
        have hmax := hwf.1; unfold pbtNoParent pbtNestMaxShells at *; omega
      refine ⟨j, hjLt, ?_, by omega⟩
      unfold pbtParentIter; rw [hp_get]; simp only [hne, ↓reduceIte, hiter]

private theorem pbtForest_active_depth_unique {n : Nat} {parent depth inSh : List Nat}
    (hv : PbtNestForestViewValid n parent depth inSh) {i j : Nat}
    (hi : i < n) (hj : j < n) (hai : inSh.getD i 0 = 1) (haj : inSh.getD j 0 = 1)
    (hdep : depth.getD i 0 = depth.getD j 0) : i = j := by
  apply Classical.byContradiction; intro hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact hv.2.2.2.2 i j hi hj hlt hai haj hdep
  · exact hv.2.2.2.2 j i hj hi hgt haj hai hdep.symm

private theorem pbtForest_active_exists_max {n : Nat} {depth inSh : List Nat}
    (hex : ∃ i, i < n ∧ inSh.getD i 0 = 1) :
    ∃ m, m < n ∧ inSh.getD m 0 = 1 ∧
      ∀ i, i < n → inSh.getD i 0 = 1 → depth.getD i 0 ≤ depth.getD m 0 := by
  suffices hgen : ∀ k, (∃ i, i < k ∧ inSh.getD i 0 = 1) →
      ∃ m, m < k ∧ inSh.getD m 0 = 1 ∧
        ∀ i, i < k → inSh.getD i 0 = 1 → depth.getD i 0 ≤ depth.getD m 0 from hgen n hex
  intro k hexk
  induction k with
  | zero => rcases hexk with ⟨i, hi, _⟩; omega
  | succ t ih =>
    by_cases hprev : ∃ i, i < t ∧ inSh.getD i 0 = 1
    · obtain ⟨m, hmt, hma, hmax⟩ := ih hprev
      by_cases hta : inSh.getD t 0 = 1
      · by_cases hdt : depth.getD m 0 < depth.getD t 0
        · refine ⟨t, by omega, hta, fun i hi hia => ?_⟩
          by_cases hit : i = t
          · subst hit; exact Nat.le_refl _
          · have := hmax i (by omega) hia; omega
        · refine ⟨m, by omega, hma, fun i hi hia => ?_⟩
          by_cases hit : i = t
          · subst hit; omega
          · exact hmax i (by omega) hia
      · refine ⟨m, by omega, hma, fun i hi hia => ?_⟩
        by_cases hit : i = t
        · subst hit; exact absurd hia hta
        · exact hmax i (by omega) hia
    · rcases hexk with ⟨i, hi, hia⟩
      have hit : i = t := by
        apply Classical.byContradiction; intro hne; exact hprev ⟨i, by omega, hia⟩
      subst hit
      refine ⟨i, by omega, hia, fun j hj hja => ?_⟩
      have hji : j = i := by
        apply Classical.byContradiction; intro hne; exact hprev ⟨j, by omega, hja⟩
      subst hji; exact Nat.le_refl _

private theorem foldl_count_bij_chain (n L : Nat) (depth inSh : List Nat) (par : Nat)
    (hchain : ∀ d, d ≤ L → ∃ u, u < n ∧ inSh.getD u 0 = 1 ∧ depth.getD u 0 = d)
    (hleL : ∀ i, i < n → inSh.getD i 0 = 1 → depth.getD i 0 ≤ L)
    (huniq : ∀ i j, i < n → j < n → inSh.getD i 0 = 1 → inSh.getD j 0 = 1 →
      depth.getD i 0 = depth.getD j 0 → i = j) :
    (List.range n).foldl (fun acc i =>
      if inSh.getD i 0 == 1 && depth.getD i 0 % 2 == par then acc + 1 else acc) 0 =
    (List.range (L + 1)).foldl (fun acc d => if d % 2 == par then acc + 1 else acc) 0 := by
  induction L generalizing inSh with
  | zero =>
    obtain ⟨u, hu, hua, hud⟩ := hchain 0 (Nat.le_refl 0)
    rw [foldl_count_step]; simp only [List.range_zero, List.foldl_nil, Nat.zero_add]
    by_cases hp : (0 % 2 == par) = true
    · simp only [hp, ↓reduceIte]
      refine foldl_count_eq_one_of_unique _ n u hu (by rw [hua, hud]; simp [hp]) ?_
      intro i hi hfi
      simp only [Bool.and_eq_true, beq_iff_eq] at hfi
      have hdi : depth.getD i 0 = 0 := Nat.eq_zero_of_le_zero (hleL i hi hfi.1)
      exact huniq i u hi hu hfi.1 hua (by omega)
    · simp only [Bool.not_eq_true] at hp
      simp only [hp, Bool.false_eq_true, ↓reduceIte]
      refine (foldl_count_eq_zero_iff _ n).mpr fun i hi => ?_
      by_cases hia : inSh.getD i 0 = 1
      · have hdi : depth.getD i 0 = 0 := Nat.eq_zero_of_le_zero (hleL i hi hia)
        rw [hia, hdi]; simp [hp]
      · rw [beq_false_of_ne hia]; rfl
  | succ k ih =>
    obtain ⟨u, hu, hua, hud⟩ := hchain (k + 1) (Nat.le_refl _)
    let inSh' : List Nat := inSh.set u 0
    have hInGet : ∀ i, i < n → inSh'.getD i 0 = if i = u then 0 else inSh.getD i 0 := by
      intro i hi
      by_cases hlen : u < inSh.length
      · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
        by_cases hiu : i = u
        · subst hiu; simp [inSh', List.getElem?_set_self hlen]
        · simp [inSh', hiu, List.getElem?_set_ne (Ne.symm hiu)]
      · -- u ≥ inSh.length contradicts hua : inSh.getD u 0 = 1
        exfalso
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hua
        simp at hua
    have hih := ih inSh'
      (fun d hd => by
        obtain ⟨v, hv, hva, hvd⟩ := hchain d (by omega)
        have hvu : v ≠ u := fun heq => by subst heq; omega
        exact ⟨v, hv, by rw [hInGet v hv]; simp only [hvu, ↓reduceIte, hva], hvd⟩)
      (fun i hi hia => by
        rw [hInGet i hi] at hia
        by_cases hiu : i = u
        · simp only [hiu, ↓reduceIte] at hia; omega
        · simp only [hiu, ↓reduceIte] at hia
          have hle := hleL i hi hia
          have hne : depth.getD i 0 ≠ k + 1 := fun heq =>
            hiu (huniq i u hi hu hia hua (by omega))
          omega)
      (fun i j hi hj hia hja hdeq => by
        rw [hInGet i hi] at hia; rw [hInGet j hj] at hja
        by_cases hiu : i = u
        · simp only [hiu, ↓reduceIte] at hia; omega
        · by_cases hju : j = u
          · simp only [hju, ↓reduceIte] at hja; omega
          · simp only [hiu, hju, ↓reduceIte] at hia hja
            exact huniq i j hi hj hia hja hdeq)
    rw [foldl_count_step, ← hih]
    -- Compare foldl over n with inSh vs inSh': they differ ONLY at index u!
    suffices hdiff : ∀ m, m ≤ n →
        (List.range m).foldl (fun acc i =>
          if inSh.getD i 0 == 1 && depth.getD i 0 % 2 == par then acc + 1 else acc) 0 =
        (List.range m).foldl (fun acc i =>
          if inSh'.getD i 0 == 1 && depth.getD i 0 % 2 == par then acc + 1 else acc) 0 +
        (if u < m && ((k + 1) % 2 == par) then 1 else 0) by
      have hfull := hdiff n (Nat.le_refl _)
      simp only [hu, decide_true, Bool.true_and] at hfull
      exact hfull
    intro m hm
    induction m with
    | zero => simp
    | succ t iht =>
      rw [foldl_count_step, foldl_count_step, iht (by omega)]
      by_cases hut : u = t
      · subst hut
        have h0 : inSh'.getD u 0 = 0 := by rw [hInGet u hu]; simp
        rw [hua, hud, h0]
        simp only [beq_self_eq_true, Bool.true_and, show (0 == 1) = false by decide,
          Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl,
          show u < u + 1 by omega, decide_true, decide_false]
      · have heq : inSh'.getD t 0 = inSh.getD t 0 := by
          rw [hInGet t (by omega)]; simp only [Ne.symm hut, ↓reduceIte]
        rw [heq]
        have hltIff : (u < t + 1) ↔ (u < t) := by omega
        simp only [hltIff]; split <;> split <;> omega

private theorem parity_range_diff (L : Nat) :
    let ce := (List.range (L + 1)).foldl (fun acc d => if d % 2 == 0 then acc + 1 else acc) 0
    let co := (List.range (L + 1)).foldl (fun acc d => if d % 2 == 1 then acc + 1 else acc) 0
    co ≤ ce ∧ ce - co = if L % 2 = 0 then 1 else 0 := by
  induction L with
  | zero => decide
  | succ k ih =>
    dsimp only at ih ⊢
    rw [foldl_count_step (fun d => d % 2 == 0), foldl_count_step (fun d => d % 2 == 1)]
    by_cases hk : k % 2 = 0
    · have hk1 : (k + 1) % 2 = 1 := by omega
      simp only [hk, ↓reduceIte] at ih
      have h0 : ((k + 1) % 2 == 0) = false := by rw [hk1]; decide
      have h1 : ((k + 1) % 2 == 1) = true := by rw [hk1]; decide
      have hne0 : ¬ (k + 1) % 2 = 0 := by omega
      rw [h0, h1]; simp only [Bool.false_eq_true, ↓reduceIte, hne0]; omega
    · have hk1 : (k + 1) % 2 = 0 := by omega
      simp only [hk, ↓reduceIte] at ih
      have h0 : ((k + 1) % 2 == 0) = true := by rw [hk1]; decide
      have h1 : ((k + 1) % 2 == 1) = false := by rw [hk1]; decide
      rw [h0, h1]; simp only [Bool.false_eq_true, ↓reduceIte, hk1]; omega

/-- **Exact Parity-Depth Chain Theorem (`pbtForestParityMem_eq_deepest_even`):**
For ANY valid nesting forest view `PbtNestForestViewValid n parent depth inSh` of arbitrary depth:
* `pbtForestCountOdd ≤ pbtForestCountEven ≤ pbtForestCountOdd + 1`,
* `pbtForestParityMem n depth inSh ≤ 1`,
* `pbtForestParityMem n depth inSh = 1` iff there exists an active shell and the deepest active
  shell has EVEN depth! -/
public theorem pbtForestParityMem_eq_deepest_even {n : Nat} {parent depth inSh : List Nat}
    (hv : PbtNestForestViewValid n parent depth inSh) :
    pbtForestCountOdd n depth inSh ≤ pbtForestCountEven n depth inSh ∧
    pbtForestParityMem n depth inSh ≤ 1 ∧
    (pbtForestParityMem n depth inSh = 1 ↔
      ∃ m, m < n ∧ inSh.getD m 0 = 1 ∧ depth.getD m 0 % 2 = 0 ∧
        ∀ i, i < n → inSh.getD i 0 = 1 → depth.getD i 0 ≤ depth.getD m 0) := by
  by_cases hex : ∃ i, i < n ∧ inSh.getD i 0 = 1
  · obtain ⟨m, hm, hma, hmax⟩ := pbtForest_active_exists_max (depth := depth) hex
    let L := depth.getD m 0
    have hchain : ∀ d, d ≤ L → ∃ u, u < n ∧ inSh.getD u 0 = 1 ∧ depth.getD u 0 = d := by
      intro d hd
      obtain ⟨u, hu, hiter, hdu⟩ := pbtParentIter_exists_of_le_depth hv.1 (L - d) m hm (by omega)
      have ⟨_, hua, _⟩ := pbtParentIter_inSh_active hv (L - d) m u hm hma hiter
      exact ⟨u, hu, hua, by omega⟩
    have hce : pbtForestCountEven n depth inSh =
        (List.range (L + 1)).foldl (fun acc d => if d % 2 == 0 then acc + 1 else acc) 0 :=
      foldl_count_bij_chain n L depth inSh 0 hchain hmax (fun i j hi hj hai haj hdeq =>
        pbtForest_active_depth_unique hv hi hj hai haj hdeq)
    have hco : pbtForestCountOdd n depth inSh =
        (List.range (L + 1)).foldl (fun acc d => if d % 2 == 1 then acc + 1 else acc) 0 :=
      foldl_count_bij_chain n L depth inSh 1 hchain hmax (fun i j hi hj hai haj hdeq =>
        pbtForest_active_depth_unique hv hi hj hai haj hdeq)
    have ⟨hle, hdiff⟩ := parity_range_diff L
    unfold pbtForestParityMem
    rw [hce, hco]
    refine ⟨hle, by rw [hdiff]; split <;> omega, ?_⟩
    rw [hdiff]; constructor
    · intro h1
      have hLeven : L % 2 = 0 := by
        apply Classical.byContradiction; intro hne; simp only [hne, ↓reduceIte] at h1; omega
      exact ⟨m, hm, hma, hLeven, hmax⟩
    · rintro ⟨m', hm', hm'a, hm'e, hm'max⟩
      have h1 : depth.getD m' 0 ≤ L := hmax m' hm' hm'a
      have h2 : L ≤ depth.getD m' 0 := hm'max m hm hma
      have hLeq : L % 2 = 0 := by omega
      simp only [hLeq, ↓reduceIte]
  · have hce0 : pbtForestCountEven n depth inSh = 0 := by
      unfold pbtForestCountEven
      exact (foldl_count_eq_zero_iff _ n).mpr fun i hi => by
        have hne : inSh.getD i 0 ≠ 1 := fun h1 => hex ⟨i, hi, h1⟩
        rw [beq_false_of_ne hne]; rfl
    have hco0 : pbtForestCountOdd n depth inSh = 0 := by
      unfold pbtForestCountOdd
      exact (foldl_count_eq_zero_iff _ n).mpr fun i hi => by
        have hne : inSh.getD i 0 ≠ 1 := fun h1 => hex ⟨i, hi, h1⟩
        rw [beq_false_of_ne hne]; rfl
    unfold pbtForestParityMem
    rw [hce0, hco0]
    refine ⟨Nat.le_refl 0, by omega, ⟨fun h => by omega, fun ⟨m, hm, hma, _, _⟩ =>
      absurd ⟨m, hm, hma⟩ hex⟩⟩

private theorem pbtPointShellMem_getD {shells : List Set3} {p : Pt3} {i : Nat}
    (hi : i < shells.length) :
    (pbtPointShellMem shells p).getD i 0 =
      @ite Nat ((shells.getD i (fun _ => False)) p)
        (Classical.propDecidable ((shells.getD i (fun _ => False)) p)) 1 0 := by
  unfold pbtPointShellMem
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp; exact hi),
      List.getElem?_eq_getElem hi, Option.getD_some, Option.getD_some, List.getElem_map]

private theorem pbtPointShellMem_eq_one_iff {shells : List Set3} {p : Pt3} {i : Nat}
    (hi : i < shells.length) :
    (pbtPointShellMem shells p).getD i 0 = 1 ↔ (shells.getD i (fun _ => False)) p := by
  rw [pbtPointShellMem_getD hi]
  by_cases h : (shells.getD i (fun _ => False)) p
  · simp [h]
  · simp [h]

private theorem pbtNestedGeom_same_depth_disjoint {n : Nat} {parent depth : List Nat}
    {shells : List Set3} (hg : PbtNestedShellGeom n parent depth shells) (p : Pt3) :
    ∀ d i j, i < n → j < n → i ≠ j → depth.getD i 0 = d → depth.getD j 0 = d →
      (shells.getD i (fun _ => False)) p → ¬ (shells.getD j (fun _ => False)) p := by
  intro d
  induction d with
  | zero =>
    intro i j hi hj hne hdi hdj hsi hsj
    have hpi : parent.getD i pbtNoParent = pbtNoParent := by
      have hp_get : parent.getD i pbtNoParent = parent.getD i 0 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [hg.1.2.1]; exact hi)]; rfl
      rw [hp_get]
      rcases (hg.1.2.2.2 i hi).2 with ⟨hno, _⟩ | ⟨_, hinc⟩
      · exact hno
      · omega
    have hpj : parent.getD j pbtNoParent = pbtNoParent := by
      have hp_get : parent.getD j pbtNoParent = parent.getD j 0 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [hg.1.2.1]; exact hj)]; rfl
      rw [hp_get]
      rcases (hg.1.2.2.2 j hj).2 with ⟨hno, _⟩ | ⟨_, hinc⟩
      · exact hno
      · omega
    exact hg.2.2.2.2 i j hi hj hne (hpi.trans hpj.symm) p hsi hsj
  | succ k ih =>
    intro i j hi hj hne hdi hdj hsi hsj
    have hpi_get : parent.getD i pbtNoParent = parent.getD i 0 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [hg.1.2.1]; exact hi)]; rfl
    have hpj_get : parent.getD j pbtNoParent = parent.getD j 0 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [hg.1.2.1]; exact hj)]; rfl
    rcases (hg.1.2.2.2 i hi).2 with ⟨_, h0⟩ | ⟨hpiLt, hdpi⟩
    · omega
    rcases (hg.1.2.2.2 j hj).2 with ⟨_, h0⟩ | ⟨hpjLt, hdpj⟩
    · omega
    by_cases hpeq : parent.getD i 0 = parent.getD j 0
    · exact hg.2.2.2.2 i j hi hj hne (by rw [hpi_get, hpj_get, hpeq]) p hsi hsj
    · have hspi : (shells.getD (parent.getD i 0) (fun _ => False)) p := by
        have hint := hg.2.2.2.1 i hi (by rw [hpi_get]; exact hpiLt) p hsi
        rw [hpi_get] at hint; exact at_interior_subset hint
      have hspj : (shells.getD (parent.getD j 0) (fun _ => False)) p := by
        have hint := hg.2.2.2.1 j hj (by rw [hpj_get]; exact hpjLt) p hsj
        rw [hpj_get] at hint; exact at_interior_subset hint
      exact ih (parent.getD i 0) (parent.getD j 0) hpiLt hpjLt hpeq (by omega) (by omega) hspi hspj

public theorem pbtNestedGeom_view_valid {n : Nat} {parent depth : List Nat}
    {shells : List Set3} (hg : PbtNestedShellGeom n parent depth shells) (p : Pt3) :
    PbtNestForestViewValid n parent depth (pbtPointShellMem shells p) := by
  refine ⟨hg.1, ?_, ?_, ?_, ?_⟩
  · simp [pbtPointShellMem, hg.2.1]
  · intro i hi
    rw [pbtPointShellMem_getD (by rw [hg.2.1]; exact hi)]
    split <;> omega
  · intro i hi hpLt hai
    rw [pbtPointShellMem_eq_one_iff (by rw [hg.2.1]; exact hi)] at hai
    rw [pbtPointShellMem_eq_one_iff (by rw [hg.2.1]; exact hpLt)]
    have hpi_get : parent.getD i pbtNoParent = parent.getD i 0 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [hg.1.2.1]; exact hi)]; rfl
    have hint := hg.2.2.2.1 i hi (by rw [hpi_get]; exact hpLt) p hai
    rw [hpi_get] at hint; exact at_interior_subset hint
  · intro i j hi hj hij hai haj hdeq
    rw [pbtPointShellMem_eq_one_iff (by rw [hg.2.1]; exact hi)] at hai
    rw [pbtPointShellMem_eq_one_iff (by rw [hg.2.1]; exact hj)] at haj
    exact pbtNestedGeom_same_depth_disjoint hg p (depth.getD i 0) i j hi hj (by omega)
      rfl hdeq.symm hai haj

/-- Genuine induction on subtree height `n - depth[r]` (arbitrary nesting depth `d ≥ 0`!):
for any `r < n`, `NestedSubtreeSet3 parent shells fuel r p` holds iff `p ∈ S_r` and the deepest
active shell in the entire forest has the SAME depth parity as `r`! -/
private theorem nestedSubtreeSet3_iff_deepest_parity {n : Nat} {parent depth : List Nat}
    {shells : List Set3} (hg : PbtNestedShellGeom n parent depth shells) (p : Pt3) :
    ∀ fuel r, r < n → n - depth.getD r 0 ≤ fuel →
      (NestedSubtreeSet3 parent shells fuel r p ↔
        (shells.getD r (fun _ => False)) p ∧
        ∃ m, m < n ∧ (shells.getD m (fun _ => False)) p ∧
          (depth.getD m 0 - depth.getD r 0) % 2 = 0 ∧
          ∀ i, i < n → (shells.getD i (fun _ => False)) p → depth.getD i 0 ≤ depth.getD m 0) := by
  intro fuel
  induction fuel with
  | zero =>
    intro r hr hle
    have := (hg.1.2.2.2 r hr).1; omega
  | succ f ih =>
    intro r hr hle
    unfold NestedSubtreeSet3
    have hParLen : parent.length = n := hg.1.2.1
    rw [hParLen]
    have hView := pbtNestedGeom_view_valid hg p
    constructor
    · rintro ⟨hsr, hnoChild⟩
      have hex : ∃ i, i < n ∧ (pbtPointShellMem shells p).getD i 0 = 1 :=
        ⟨r, hr, (pbtPointShellMem_eq_one_iff (by rw [hg.2.1]; exact hr)).mpr hsr⟩
      obtain ⟨m, hm, hma, hmax⟩ := pbtForest_active_exists_max (depth := depth) hex
      have hsm : (shells.getD m (fun _ => False)) p :=
        (pbtPointShellMem_eq_one_iff (by rw [hg.2.1]; exact hm)).mp hma
      have hmaxS : ∀ i, i < n → (shells.getD i (fun _ => False)) p →
          depth.getD i 0 ≤ depth.getD m 0 := fun i hi hsi =>
        hmax i hi ((pbtPointShellMem_eq_one_iff (by rw [hg.2.1]; exact hi)).mpr hsi)
      have hdrLe : depth.getD r 0 ≤ depth.getD m 0 := hmaxS r hr hsr
      refine ⟨hsr, m, hm, hsm, ?_, hmaxS⟩
      by_cases hdmEq : depth.getD m 0 = depth.getD r 0
      · rw [hdmEq, Nat.sub_self]
      · -- Since depth[r] < depth[m], walk up from m to depth[r] + 1 to get child c of r!
        have hstepLt : depth.getD m 0 - (depth.getD r 0 + 1) ≤ depth.getD m 0 := by omega
        obtain ⟨c, hc, hiterC, hdc⟩ := pbtParentIter_exists_of_le_depth hg.1
          (depth.getD m 0 - (depth.getD r 0 + 1)) m hm hstepLt
        have ⟨_, hca, _⟩ := pbtParentIter_inSh_active hView _ m c hm hma hiterC
        have hsc : (shells.getD c (fun _ => False)) p :=
          (pbtPointShellMem_eq_one_iff (by rw [hg.2.1]; exact hc)).mp hca
        have hpc_get : parent.getD c pbtNoParent = parent.getD c 0 := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by rw [hParLen]; exact hc)]; rfl
        rcases (hg.1.2.2.2 c hc).2 with ⟨_, hd0⟩ | ⟨hpcLt, hdpc⟩
        · omega
        have hpc_eq_r : parent.getD c 0 = r := by
          have hpcAct : (pbtPointShellMem shells p).getD (parent.getD c 0) 0 = 1 :=
            hView.2.2.2.1 c hc hpcLt hca
          exact pbtForest_active_depth_unique hView hpcLt hr hpcAct
            ((pbtPointShellMem_eq_one_iff (by rw [hg.2.1]; exact hr)).mpr hsr) (by omega)
        have hnotC : ¬ NestedSubtreeSet3 parent shells f c p :=
          hnoChild c hc (by rw [hpc_get, hpc_eq_r])
        have hihC := ih c hc (by omega)
        have hnotPar : ¬ (depth.getD m 0 - depth.getD c 0) % 2 = 0 := by
          intro hpar; exact hnotC (hihC.mpr ⟨hsc, m, hm, hsm, hpar, hmaxS⟩)
        omega
    · rintro ⟨hsr, m, hm, hsm, hpar, hmaxS⟩
      refine ⟨hsr, fun c hc hpc hsubC => ?_⟩
      have hpc_get : parent.getD c pbtNoParent = parent.getD c 0 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [hParLen]; exact hc)]; rfl
      rw [hpc_get] at hpc
      have hdc : depth.getD c 0 = depth.getD r 0 + 1 := by
        rcases (hg.1.2.2.2 c hc).2 with ⟨hno, _⟩ | ⟨_, hinc⟩
        · exfalso; have hmax := hg.1.1; unfold pbtNoParent pbtNestMaxShells at *; omega
        · rw [hpc] at hinc; omega
      have hihC := ih c hc (by omega)
      obtain ⟨hsc, m', hm', hsm', hpar', hmaxS'⟩ := hihC.mp hsubC
      have hdmEq : depth.getD m' 0 = depth.getD m 0 := by
        have h1 := hmaxS m' hm' hsm'
        have h2 := hmaxS' m hm hsm
        omega
      have hdrLe : depth.getD c 0 ≤ depth.getD m 0 := hmaxS c hc hsc
      omega

/-- **Main Arbitrary-Depth Parity-Depth Inclusion-Exclusion Theorem
(`pbt_nested_tree_parity_eq_set3`):**
For ANY finite well-nested collection of regular closed sets `shells` matching a valid nesting
forest `(parent, depth)` of **arbitrary depth `d ≥ 0`**, and EVERY point `p : Pt3`:
1. The point-membership bitvector `inSh = pbtPointShellMem shells p` is forest-consistent
   (`PbtNestForestViewValid n parent depth inSh`),
2. `pbtForestParityMem n depth inSh ∈ {0, 1}`, and
3. **`pbtForestParityMem n depth inSh = 1 ↔ NestedForestSet3 parent shells p`**! -/
public theorem pbt_nested_tree_parity_eq_set3 {n : Nat} {parent depth : List Nat}
    {shells : List Set3} (hg : PbtNestedShellGeom n parent depth shells) (p : Pt3) :
    let inSh := pbtPointShellMem shells p
    PbtNestForestViewValid n parent depth inSh ∧
    pbtForestParityMem n depth inSh ≤ 1 ∧
    (pbtForestParityMem n depth inSh = 1 ↔ NestedForestSet3 parent shells p) := by
  have hView := pbtNestedGeom_view_valid hg p
  have hPar := pbtForestParityMem_eq_deepest_even hView
  refine ⟨hView, hPar.2.1, ?_⟩
  rw [hPar.2.2]
  unfold NestedForestSet3
  rw [hg.1.2.1]
  constructor
  · rintro ⟨m, hm, hma, hme, hmax⟩
    have hsm : (shells.getD m (fun _ => False)) p :=
      (pbtPointShellMem_eq_one_iff (by rw [hg.2.1]; exact hm)).mp hma
    -- Walk up depth[m] steps from m to its root r (depth 0)!
    obtain ⟨r, hr, hiterR, hdr⟩ :=
      pbtParentIter_exists_of_le_depth hg.1 (depth.getD m 0) m hm (Nat.le_refl _)
    have ⟨_, hra, _⟩ := pbtParentIter_inSh_active hView (depth.getD m 0) m r hm hma hiterR
    have hsr : (shells.getD r (fun _ => False)) p :=
      (pbtPointShellMem_eq_one_iff (by rw [hg.2.1]; exact hr)).mp hra
    have hdr0 : depth.getD r 0 = 0 := by omega
    have hpr : parent.getD r pbtNoParent = pbtNoParent := by
      have hp_get : parent.getD r pbtNoParent = parent.getD r 0 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [hg.1.2.1]; exact hr),
            Option.getD_some, Option.getD_some]
      rw [hp_get]
      rcases (hg.1.2.2.2 r hr).2 with ⟨hno, _⟩ | ⟨_, hinc⟩
      · exact hno
      · omega
    refine ⟨r, hr, hpr, (nestedSubtreeSet3_iff_deepest_parity hg p n r hr (Nat.sub_le _ _)).mpr ?_⟩
    refine ⟨hsr, m, hm, hsm, by rw [hdr0, Nat.sub_zero]; exact hme, fun i hi hsi =>
      hmax i hi ((pbtPointShellMem_eq_one_iff (by rw [hg.2.1]; exact hi)).mpr hsi)⟩
  · rintro ⟨r, hr, hpr, hsub⟩
    have hdr0 : depth.getD r 0 = 0 := by
      have hp_get : parent.getD r pbtNoParent = parent.getD r 0 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [hg.1.2.1]; exact hr),
            Option.getD_some, Option.getD_some]
      rw [hp_get] at hpr
      rcases (hg.1.2.2.2 r hr).2 with ⟨_, hd0⟩ | ⟨hpLt, _⟩
      · exact hd0
      · exfalso; have hmax := hg.1.1
        unfold pbtNoParent at hpr; unfold pbtNestMaxShells at hmax; omega
    obtain ⟨_, m, hm, hsm, hme, hmaxS⟩ :=
      (nestedSubtreeSet3_iff_deepest_parity hg p n r hr (Nat.sub_le _ _)).mp hsub
    rw [hdr0, Nat.sub_zero] at hme
    refine ⟨m, hm, (pbtPointShellMem_eq_one_iff (by rw [hg.2.1]; exact hm)).mpr hsm, hme,
      fun i hi hia => hmaxS i hi ((pbtPointShellMem_eq_one_iff (by rw [hg.2.1]; exact hi)).mp hia)⟩

/-! ### Requicha Regularized `Set3` Equivalence for Arbitrary-Depth Nested Booleans -/

private theorem boundary_isClosed3_of_isRegularClosed {S : Set3} (hS : IsRegularClosed S) :
    IsClosed3 (Boundary S) := by
  intro p hp
  have hClS := rs_isClosed3_of_isRegularClosed hS
  refine ⟨at_isClosed3_closure S p (at_closure_mono (fun _ h => h.1) hp),
          at_isClosed3_closure (fun q => ¬ S q) p (at_closure_mono (fun _ h => h.2) hp)⟩

private theorem boundary_emptyInterior3_of_isRegularClosed {S : Set3} (hS : IsRegularClosed S) :
    EmptyInterior3 (Boundary S) := by
  intro p ⟨r, hr, hball⟩
  have hClS := rs_isClosed3_of_isRegularClosed hS
  have hpB : Boundary S p := hball p (at_ball_self hr)
  obtain ⟨q, hq, hnotSq⟩ := hpB.2 r hr
  have hqB : Boundary S q := hball q hq
  exact hnotSq (hClS q hqB.1)

private def ShellBoundaryUnion (shells : List Set3) : Set3 :=
  fun p => ∃ i, i < shells.length ∧ Boundary (shells.getD i (fun _ => False)) p

private theorem shellBoundaryUnion_closed_and_emptyInt :
    ∀ (shells : List Set3),
      (∀ i, i < shells.length → IsRegularClosed (shells.getD i (fun _ => False))) →
      IsClosed3 (ShellBoundaryUnion shells) ∧ EmptyInterior3 (ShellBoundaryUnion shells) := by
  intro shells
  induction shells with
  | nil =>
    intro _
    refine ⟨fun p hp => ?_, fun p ⟨r, hr, hb⟩ => ?_⟩
    · rcases hp 1 cReal_zero_lt_one with ⟨_, _, i, hi, _⟩; simp at hi
    · rcases hb p (at_ball_self hr) with ⟨i, hi, _⟩; simp at hi
  | cons S rest ih =>
    intro hreg
    have hSreg : IsRegularClosed S := by
      have := hreg 0 (by simp); simpa using this
    have hRreg : ∀ i, i < rest.length → IsRegularClosed (rest.getD i (fun _ => False)) := by
      intro i hi
      have := hreg (i + 1) (by simp; omega)
      simpa [List.getD_eq_getElem?_getD] using this
    obtain ⟨hRc, hRe⟩ := ih hRreg
    have hEq : SetEq3 (ShellBoundaryUnion (S :: rest))
        (fun p => Boundary S p ∨ ShellBoundaryUnion rest p) := by
      intro p; unfold ShellBoundaryUnion; constructor
      · rintro ⟨i, hi, hbi⟩
        cases i with
        | zero => left; simpa using hbi
        | succ k =>
          right; exact ⟨k, by simp at hi; omega, by simpa [List.getD_eq_getElem?_getD] using hbi⟩
      · rintro (hb | ⟨k, hk, hbk⟩)
        · exact ⟨0, by simp, by simpa using hb⟩
        · exact ⟨k + 1, by simp; omega, by simpa [List.getD_eq_getElem?_getD] using hbk⟩
    have hSc := boundary_isClosed3_of_isRegularClosed hSreg
    have hSe := boundary_emptyInterior3_of_isRegularClosed hSreg
    refine ⟨fun p hp => (hEq p).mpr (isClosed3_union_bsp hSc hRc p
              (at_closure_mono (fun q hq => (hEq q).mp hq) hp)),
            fun p hp => emptyInterior3_union_closed_bsp hSc hSe hRe p
              (at_interior_mono (fun q hq => (hEq q).mp hq) hp)⟩

private theorem nestedForestSet3_open_off_boundary {n : Nat} {parent depth : List Nat}
    {shells : List Set3} (hg : PbtNestedShellGeom n parent depth shells) {p : Pt3}
    (hnb : ¬ ShellBoundaryUnion shells p) :
    (NestedForestSet3 parent shells p ↔ Interior (NestedForestSet3 parent shells) p) ∧
    (¬ NestedForestSet3 parent shells p ↔
      Interior (fun q => ¬ NestedForestSet3 parent shells q) p) := by
  -- Off ShellBoundaryUnion, EVERY shell S_i is locally constant in a positive ball around p!
  have hball_all : ∀ k, k ≤ n → ∃ r : CReal, (0 : CReal) < r ∧
      ∀ i, i < k → ∀ q : Pt3, Ball p r q →
        ((shells.getD i (fun _ => False)) q ↔ (shells.getD i (fun _ => False)) p) := by
    intro k hk
    induction k with
    | zero => exact ⟨1, cReal_zero_lt_one, fun i hi => by omega⟩
    | succ t ih =>
      obtain ⟨r1, hr1, hb1⟩ := ih (by omega)
      have hnotBt : ¬ Boundary (shells.getD t (fun _ => False)) p := fun hb =>
        hnb ⟨t, by rw [hg.2.1]; omega, hb⟩
      have hregT := hg.2.2.1 t (by omega)
      have ⟨r2, hr2, hb2⟩ : ∃ r2 : CReal, (0 : CReal) < r2 ∧ ∀ q : Pt3, Ball p r2 q →
          ((shells.getD t (fun _ => False)) q ↔ (shells.getD t (fun _ => False)) p) := by
        by_cases hst : (shells.getD t (fun _ => False)) p
        · obtain ⟨r2, hr2, hb⟩ := (mem_iff_interior_off_boundary hnotBt).mp hst
          exact ⟨r2, hr2, fun q hq => ⟨fun _ => hst, fun _ => hb q hq⟩⟩
        · have hnotCl : ¬ Closure (shells.getD t (fun _ => False)) p := fun hcl =>
            hst (rs_isClosed3_of_isRegularClosed hregT p hcl)
          obtain ⟨r2, hr2, hout⟩ := at_not_closure_iff.mp hnotCl
          exact ⟨r2, hr2, fun q hq =>
            ⟨fun hsq => absurd hsq (hout q hq), fun hp' => absurd hp' hst⟩⟩
      obtain ⟨r, hr, hle1, hle2⟩ := at_exists_min_pos hr1 hr2
      refine ⟨r, hr, fun i hi q hq => ?_⟩
      by_cases hit : i = t
      · subst hit; exact hb2 q (at_ball_mono hr.1 hle2 hq)
      · exact hb1 i (by omega) q (at_ball_mono hr.1 hle1 hq)
  obtain ⟨r, hr, hconst⟩ := hball_all n (Nat.le_refl n)
  have hSubSame : ∀ q : Pt3, Ball p r q →
      (NestedForestSet3 parent shells q ↔ NestedForestSet3 parent shells p) := by
    intro q hq
    rw [← (pbt_nested_tree_parity_eq_set3 hg q).2.2,
        ← (pbt_nested_tree_parity_eq_set3 hg p).2.2]
    have hMemEq : pbtPointShellMem shells q = pbtPointShellMem shells p := by
      apply List.ext_getElem (by simp [pbtPointShellMem])
      intro i h1 h2
      have hi : i < n := by simp [pbtPointShellMem, hg.2.1] at h1; exact h1
      have h1' :=
        pbtPointShellMem_getD (shells := shells) (p := q) (i := i) (by rw [hg.2.1]; exact hi)
      have h2' :=
        pbtPointShellMem_getD (shells := shells) (p := p) (i := i) (by rw [hg.2.1]; exact hi)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at h1'
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at h2'
      rw [h1', h2']
      have hiff := hconst i hi q hq
      by_cases hp' : (shells.getD i (fun _ => False)) p
      · simp [hp', hiff.mpr hp']
      · have hnq' : ¬ (shells.getD i (fun _ => False)) q := fun hq' => hp' (hiff.mp hq')
        simp [hp', hnq']
    rw [hMemEq]
  exact ⟨⟨fun h => ⟨r, hr, fun q hq => (hSubSame q hq).mpr h⟩, at_interior_subset⟩,
         ⟨fun h => ⟨r, hr, fun q hq hq' => h ((hSubSame q hq).mp hq')⟩, at_interior_subset⟩⟩

/-- **Main Arbitrary-Depth Nested Polyhedral Boolean `Set3` Theorem
(`pbt_nested_tree_bool_set3_eq`):**
For ANY two arbitrary-depth nested shell geometries `(A, B)` (`PbtNestedShellGeom`) and ANY
Boolean operation `op ∈ {UNION, INTER, DIFF}`:
The regularized set computed by `brep_pbt_eval_nested_bool_mask` (evaluating exact parity-depth
membership `pbtParitySet3` on `A` and `B` and combining via `pbtBoolOpProp op`) satisfies exact
Requicha regularized Boolean equality:
**`SetEq3 (Regularize (fun p => pbtBoolOpProp op (pbtParitySet3 nA depA shA p)
                                                 (pbtParitySet3 nB depB shB p)))
          (RegOp op (NestedSolidRegSet3 parA shA) (NestedSolidRegSet3 parB shB))`**! -/
public theorem pbt_nested_tree_bool_set3_eq
    {nA nB : Nat} {parA depA parB depB : List Nat} {shA shB : List Set3}
    (hgA : PbtNestedShellGeom nA parA depA shA)
    (hgB : PbtNestedShellGeom nB parB depB shB) (op : BoolOp) :
    SetEq3
      (Regularize (fun p => pbtBoolOpProp op (pbtParitySet3 nA depA shA p)
                                             (pbtParitySet3 nB depB shB p)))
      (RegOp op (NestedSolidRegSet3 parA shA) (NestedSolidRegSet3 parB shB)) := by
  let K : Set3 := fun p => ShellBoundaryUnion shA p ∨ ShellBoundaryUnion shB p
  obtain ⟨hAc, hAe⟩ := shellBoundaryUnion_closed_and_emptyInt shA (by rw [hgA.2.1]; exact hgA.2.2.1)
  obtain ⟨hBc, hBe⟩ := shellBoundaryUnion_closed_and_emptyInt shB (by rw [hgB.2.1]; exact hgB.2.2.1)
  have hKc : IsClosed3 K := isClosed3_union_bsp hAc hBc
  have hKe : EmptyInterior3 K := emptyInterior3_union_closed_bsp hAc hAe hBe
  have hRegL : IsRegularClosed (Regularize (fun p => pbtBoolOpProp op
      (pbtParitySet3 nA depA shA p) (pbtParitySet3 nB depB shB p))) :=
    at_isRegularClosed_regularize _
  have hRegR : IsRegularClosed
      (RegOp op (NestedSolidRegSet3 parA shA) (NestedSolidRegSet3 parB shB)) :=
    isRegularClosed_regOp_bsp op _ _
  refine at_dense_agreement_uniqueness hRegL hRegR hKc hKe fun p hnpK => ?_
  have hnbA : ¬ ShellBoundaryUnion shA p := fun h => hnpK (Or.inl h)
  have hnbB : ¬ ShellBoundaryUnion shB p := fun h => hnpK (Or.inr h)
  have hEqA : ∀ q, pbtParitySet3 nA depA shA q ↔ NestedForestSet3 parA shA q :=
    fun q => (pbt_nested_tree_parity_eq_set3 hgA q).2.2
  have hEqB : ∀ q, pbtParitySet3 nB depB shB q ↔ NestedForestSet3 parB shB q :=
    fun q => (pbt_nested_tree_parity_eq_set3 hgB q).2.2
  have hOpenA := nestedForestSet3_open_off_boundary hgA hnbA
  have hOpenB := nestedForestSet3_open_off_boundary hgB hnbB
  -- Off K, `NestedSolidRegSet3` agrees with `NestedForestSet3` in a neighborhood of p!
  have hLocA : ∃ rA : CReal, (0 : CReal) < rA ∧ ∀ q, Ball p rA q →
      (NestedForestSet3 parA shA q ↔ NestedForestSet3 parA shA p) ∧
      (NestedSolidRegSet3 parA shA q ↔ NestedForestSet3 parA shA p) := by
    by_cases hpA : NestedForestSet3 parA shA p
    · obtain ⟨rA, hrA, hbA⟩ := hOpenA.1.mp hpA
      refine ⟨rA, hrA, fun q hq => ⟨⟨fun _ => hpA, fun _ => hbA q hq⟩, ⟨fun _ => hpA, fun _ => ?_⟩⟩⟩
      exact at_subset_closure (at_interior_idemp ⟨rA, hrA, hbA⟩ |> fun ⟨r', hr', hb'⟩ =>
        let ⟨δ, hδ, hs⟩ := at_ball_sub_ball hrA hq; ⟨δ, hδ, fun z hz => hbA z (hs z hz)⟩)
    · obtain ⟨rA, hrA, hbA⟩ := hOpenA.2.mp hpA
      refine ⟨rA, hrA, fun q hq => ⟨⟨fun hq' => absurd hq' (hbA q hq), fun h => absurd h hpA⟩,
        ⟨fun hreg => ?_, fun h => absurd h hpA⟩⟩⟩
      exfalso
      obtain ⟨δ, hδ, hsub⟩ := at_ball_sub_ball hrA hq
      obtain ⟨z, hqz, hzInt⟩ := hreg δ hδ
      exact hbA z (hsub z hqz) (at_interior_subset hzInt)
  have hLocB : ∃ rB : CReal, (0 : CReal) < rB ∧ ∀ q, Ball p rB q →
      (NestedForestSet3 parB shB q ↔ NestedForestSet3 parB shB p) ∧
      (NestedSolidRegSet3 parB shB q ↔ NestedForestSet3 parB shB p) := by
    by_cases hpB : NestedForestSet3 parB shB p
    · obtain ⟨rB, hrB, hbB⟩ := hOpenB.1.mp hpB
      refine ⟨rB, hrB, fun q hq => ⟨⟨fun _ => hpB, fun _ => hbB q hq⟩, ⟨fun _ => hpB, fun _ => ?_⟩⟩⟩
      exact at_subset_closure (let ⟨δ, hδ, hs⟩ := at_ball_sub_ball hrB hq
        ⟨δ, hδ, fun z hz => hbB z (hs z hz)⟩)
    · obtain ⟨rB, hrB, hbB⟩ := hOpenB.2.mp hpB
      refine ⟨rB, hrB, fun q hq => ⟨⟨fun hq' => absurd hq' (hbB q hq), fun h => absurd h hpB⟩,
        ⟨fun hreg => ?_, fun h => absurd h hpB⟩⟩⟩
      exfalso
      obtain ⟨δ, hδ, hsub⟩ := at_ball_sub_ball hrB hq
      obtain ⟨z, hqz, hzInt⟩ := hreg δ hδ
      exact hbB z (hsub z hqz) (at_interior_subset hzInt)
  obtain ⟨rA, hrA, hbA⟩ := hLocA
  obtain ⟨rB, hrB, hbB⟩ := hLocB
  obtain ⟨r, hr, hlA, hlB⟩ := at_exists_min_pos hrA hrB
  have hConstProp : ∀ (P Q : Set3),
      (∀ q, Ball p r q → (P q ↔ Q q)) → (Regularize P p ↔ Regularize Q p) := by
    intro P Q hPQ
    have dir : ∀ (X Y : Set3), (∀ q, Ball p r q → (X q → Y q)) →
        Regularize X p → Regularize Y p := by
      intro X Y hXY hRX ρ hρ
      obtain ⟨r', hr', hl1, hl2⟩ := at_exists_min_pos hρ hr
      obtain ⟨q, hq, δ, hδ, hbX⟩ := hRX r' hr'
      have hqr : Ball p r q := at_ball_mono hr'.1 hl2 hq
      obtain ⟨δ2, hδ2, hsub⟩ := at_ball_sub_ball hr hqr
      obtain ⟨δ', hδ', hdl1, hdl2⟩ := at_exists_min_pos hδ hδ2
      exact ⟨q, at_ball_mono hr'.1 hl1 hq, δ', hδ', fun z hz =>
        hXY z (hsub z (at_ball_mono hδ'.1 hdl2 hz)) (hbX z (at_ball_mono hδ'.1 hdl1 hz))⟩
    exact ⟨dir P Q (fun q hq => (hPQ q hq).mp), dir Q P (fun q hq => (hPQ q hq).mpr)⟩
  cases op with
  | union =>
    exact hConstProp _ _ fun q hq => by
      have ha := hbA q (at_ball_mono hr.1 hlA hq)
      have hb := hbB q (at_ball_mono hr.1 hlB hq)
      simp only [pbtBoolOpProp, hEqA q, hEqB q, ha.1, ha.2, hb.1, hb.2]
  | inter =>
    exact hConstProp _ _ fun q hq => by
      have ha := hbA q (at_ball_mono hr.1 hlA hq)
      have hb := hbB q (at_ball_mono hr.1 hlB hq)
      simp only [pbtBoolOpProp, hEqA q, hEqB q, ha.1, ha.2, hb.1, hb.2]
  | diff =>
    exact hConstProp _ _ fun q hq => by
      have ha := hbA q (at_ball_mono hr.1 hlA hq)
      have hb := hbB q (at_ball_mono hr.1 hlB hq)
      simp only [pbtBoolOpProp, hEqA q, hEqB q, ha.1, ha.2, hb.1, hb.2]

/-- Combined total-correctness & Requicha `Set3` theorem for arbitrary-depth nested polyhedral
Booleans: proves simultaneously that every point `p : Pt3` yields valid forest views
(`PbtNestForestViewValid`, guaranteeing `rc = 1#64` in `brep_pbt_eval_nested_bool_mask`), exact
parity-depth solid membership (`inA = 1 ↔ NestedForestSet3`, `inB = 1 ↔ NestedForestSet3`), exact
pointwise Boolean output (`(pbtEvalNestedBoolOut op inA inB).inResult = 1 ↔ pbtBoolOpProp ...`),
and exact regularized `SetEq3` equivalence with `RegOp` at arbitrary depth `d ≥ 0`. (Exact
per-shell survival & orientation-flip flag bitmasks `out_flags_A`/`out_flags_B` are proved in
`brep_pbt_eval_nested_bool_mask_wp` in `PolyBoolTotalNestingWp.lean`.) -/
public theorem pbt_nested_tree_bool_total_and_set3_eq
    {nA nB : Nat} {parA depA parB depB : List Nat} {shA shB : List Set3}
    (hgA : PbtNestedShellGeom nA parA depA shA)
    (hgB : PbtNestedShellGeom nB parB depB shB) (op : Nat) (hop : op ≤ 2) :
    (∀ p : Pt3,
      let inShA := pbtPointShellMem shA p
      let inShB := pbtPointShellMem shB p
      let inA := pbtForestParityMem nA depA inShA
      let inB := pbtForestParityMem nB depB inShB
      PbtNestForestViewValid nA parA depA inShA ∧
      PbtNestForestViewValid nB parB depB inShB ∧
      (inA = 1 ↔ NestedForestSet3 parA shA p) ∧
      (inB = 1 ↔ NestedForestSet3 parB shB p) ∧
      ((pbtEvalNestedBoolOut op inA inB).inResult = 1 ↔
        pbtBoolOpProp (pbtOpToBoolOp op) (NestedForestSet3 parA shA p)
                                         (NestedForestSet3 parB shB p))) ∧
    SetEq3
      (Regularize (fun p => pbtBoolOpProp (pbtOpToBoolOp op)
        (pbtParitySet3 nA depA shA p) (pbtParitySet3 nB depB shB p)))
      (RegOp (pbtOpToBoolOp op) (NestedSolidRegSet3 parA shA) (NestedSolidRegSet3 parB shB)) := by
  refine ⟨fun p => ?_, pbt_nested_tree_bool_set3_eq hgA hgB (pbtOpToBoolOp op)⟩
  have hA := pbt_nested_tree_parity_eq_set3 hgA p
  have hB := pbt_nested_tree_parity_eq_set3 hgB p
  refine ⟨hA.1, hB.1, hA.2.2, hB.2.2, ?_⟩
  unfold pbtEvalNestedBoolOut pbtBoolOpNat pbtOpToBoolOp
  have ha01 := hA.2.1; have hb01 := hB.2.1
  have hiffA := hA.2.2; have hiffB := hB.2.2
  have hopCases : op = 0 ∨ op = 1 ∨ op = 2 := by omega
  rcases hopCases with rfl | rfl | rfl
  · simp only [↓reduceIte, pbtBoolOpProp]
    constructor
    · intro h1
      by_cases hc : pbtForestParityMem nA depA (pbtPointShellMem shA p) = 1 ∨
                    pbtForestParityMem nB depB (pbtPointShellMem shB p) = 1
      · exact hc.elim (fun ha => Or.inl (hiffA.mp ha)) (fun hb => Or.inr (hiffB.mp hb))
      · simp only [hc, ↓reduceIte] at h1; omega
    · rintro (ha | hb)
      · have hc : pbtForestParityMem nA depA (pbtPointShellMem shA p) = 1 ∨
                  pbtForestParityMem nB depB (pbtPointShellMem shB p) = 1 := Or.inl (hiffA.mpr ha)
        simp only [hc, ↓reduceIte]
      · have hc : pbtForestParityMem nA depA (pbtPointShellMem shA p) = 1 ∨
                  pbtForestParityMem nB depB (pbtPointShellMem shB p) = 1 := Or.inr (hiffB.mpr hb)
        simp only [hc, ↓reduceIte]
  · simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, pbtBoolOpProp]
    constructor
    · intro h1
      by_cases hc : pbtForestParityMem nA depA (pbtPointShellMem shA p) = 1 ∧
                    pbtForestParityMem nB depB (pbtPointShellMem shB p) = 1
      · exact ⟨hiffA.mp hc.1, hiffB.mp hc.2⟩
      · simp only [hc, ↓reduceIte] at h1; omega
    · rintro ⟨ha, hb⟩
      have h1 := hiffA.mpr ha; have h2 := hiffB.mpr hb
      simp only [h1, h2, and_self, ↓reduceIte]
  · simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
      ↓reduceIte, pbtBoolOpProp]
    constructor
    · intro h1
      by_cases hc : pbtForestParityMem nA depA (pbtPointShellMem shA p) = 1 ∧
                    pbtForestParityMem nB depB (pbtPointShellMem shB p) = 0
      · exact ⟨hiffA.mp hc.1, fun hb => by have := hiffB.mpr hb; omega⟩
      · simp only [hc, ↓reduceIte] at h1; omega
    · rintro ⟨ha, hnb⟩
      have hb0 : pbtForestParityMem nB depB (pbtPointShellMem shB p) = 0 := by
        have hne : pbtForestParityMem nB depB (pbtPointShellMem shB p) ≠ 1 :=
          fun h => hnb (hiffB.mp h)
        omega
      have h1 := hiffA.mpr ha
      simp only [h1, hb0, and_self, ↓reduceIte]

/-! ## 4. Concrete Non-Vacuous Depth-4 Nested Witness (`outer ⊃ cavity ⊃ island ⊃ sub-cavity`) -/

private theorem inBox3_isRegularClosed (b : Box3Rat)
    (hx : b.xmin < b.xmax) (hy : b.ymin < b.ymax) (hz : b.zmin < b.zmax) :
    IsRegularClosed (BoxSet3 b) := by
  have hClosed : IsClosed3 (BoxSet3 b) := by
    intro p hp
    have le_of_cl : ∀ (lo : Rat) (proj : Pt3 → CReal)
        (hdiff : ∀ q, (proj q - proj p) * (proj q - proj p) ≤ distSq p q),
        (∀ q, BoxSet3 b q → CReal.ofRat lo ≤ proj q) → CReal.ofRat lo ≤ proj p := by
      intro lo proj hdiff hle
      apply Classical.byContradiction; intro hlt
      have hpos : (0 : CReal) < CReal.ofRat lo - proj p := by grind
      obtain ⟨q, hball, hbq⟩ := hp (CReal.ofRat lo - proj p) hpos
      have h1 := hdiff q
      have h2 := hle q hbq
      unfold Ball at hball
      have h3 : (CReal.ofRat lo - proj p) ≤ (proj q - proj p) := by grind
      have h4 : (CReal.ofRat lo - proj p) * (CReal.ofRat lo - proj p) ≤
          (proj q - proj p) * (proj q - proj p) := by
        have ha := CReal.mul_le_mul_of_nonneg_left h3 hpos.1
        have hb := CReal.mul_le_mul_of_nonneg_right h3 (CReal.le_trans hpos.1 h3); grind
      grind
    have ge_of_cl : ∀ (hi : Rat) (proj : Pt3 → CReal)
        (hdiff : ∀ q, (proj p - proj q) * (proj p - proj q) ≤ distSq p q),
        (∀ q, BoxSet3 b q → proj q ≤ CReal.ofRat hi) → proj p ≤ CReal.ofRat hi := by
      intro hi proj hdiff hle
      apply Classical.byContradiction; intro hlt
      have hpos : (0 : CReal) < proj p - CReal.ofRat hi := by grind
      obtain ⟨q, hball, hbq⟩ := hp (proj p - CReal.ofRat hi) hpos
      have h1 := hdiff q
      have h2 := hle q hbq
      unfold Ball at hball
      have h3 : (proj p - CReal.ofRat hi) ≤ (proj p - proj q) := by grind
      have h4 : (proj p - CReal.ofRat hi) * (proj p - CReal.ofRat hi) ≤
          (proj p - proj q) * (proj p - proj q) := by
        have ha := CReal.mul_le_mul_of_nonneg_left h3 hpos.1
        have hb := CReal.mul_le_mul_of_nonneg_right h3 (CReal.le_trans hpos.1 h3); grind
      grind
    have hdx : ∀ q : Pt3, (q.1 - p.1) * (q.1 - p.1) ≤ distSq p q := fun q => by
      unfold distSq; have := CReal.sq_nonneg (p.2.1 - q.2.1)
      have := CReal.sq_nonneg (p.2.2 - q.2.2); grind
    have hdx' : ∀ q : Pt3, (p.1 - q.1) * (p.1 - q.1) ≤ distSq p q := fun q => by
      unfold distSq; have := CReal.sq_nonneg (p.2.1 - q.2.1)
      have := CReal.sq_nonneg (p.2.2 - q.2.2); grind
    have hdy : ∀ q : Pt3, (q.2.1 - p.2.1) * (q.2.1 - p.2.1) ≤ distSq p q := fun q => by
      unfold distSq; have := CReal.sq_nonneg (p.1 - q.1)
      have := CReal.sq_nonneg (p.2.2 - q.2.2); grind
    have hdy' : ∀ q : Pt3, (p.2.1 - q.2.1) * (p.2.1 - q.2.1) ≤ distSq p q := fun q => by
      unfold distSq; have := CReal.sq_nonneg (p.1 - q.1)
      have := CReal.sq_nonneg (p.2.2 - q.2.2); grind
    have hdz : ∀ q : Pt3, (q.2.2 - p.2.2) * (q.2.2 - p.2.2) ≤ distSq p q := fun q => by
      unfold distSq; have := CReal.sq_nonneg (p.1 - q.1)
      have := CReal.sq_nonneg (p.2.1 - q.2.1); grind
    have hdz' : ∀ q : Pt3, (p.2.2 - q.2.2) * (p.2.2 - q.2.2) ≤ distSq p q := fun q => by
      unfold distSq; have := CReal.sq_nonneg (p.1 - q.1)
      have := CReal.sq_nonneg (p.2.1 - q.2.1); grind
    refine ⟨le_of_cl b.xmin (·.1) hdx (fun _ hq => hq.1),
            ge_of_cl b.xmax (·.1) hdx' (fun _ hq => hq.2.1),
            le_of_cl b.ymin (·.2.1) hdy (fun _ hq => hq.2.2.1),
            ge_of_cl b.ymax (·.2.1) hdy' (fun _ hq => hq.2.2.2.1),
            le_of_cl b.zmin (·.2.2) hdz (fun _ hq => hq.2.2.2.2.1),
            ge_of_cl b.zmax (·.2.2) hdz' (fun _ hq => hq.2.2.2.2.2)⟩
  intro p; constructor
  · intro hp r hr
    -- Move p toward the box center so q2 is strictly interior and inside Ball p r
    let cx : CReal := (CReal.ofRat b.xmin + CReal.ofRat b.xmax) / (2 : CReal)
    let cy : CReal := (CReal.ofRat b.ymin + CReal.ofRat b.ymax) / (2 : CReal)
    let cz : CReal := (CReal.ofRat b.zmin + CReal.ofRat b.zmax) / (2 : CReal)
    have hcx1 : CReal.ofRat b.xmin < cx := by
      have : CReal.ofRat b.xmin < CReal.ofRat b.xmax := cReal_ofRat_lt_iff.mpr hx; dsimp [cx]; grind
    have hcx2 : cx < CReal.ofRat b.xmax := by
      have : CReal.ofRat b.xmin < CReal.ofRat b.xmax := cReal_ofRat_lt_iff.mpr hx; dsimp [cx]; grind
    have hcy1 : CReal.ofRat b.ymin < cy := by
      have : CReal.ofRat b.ymin < CReal.ofRat b.ymax := cReal_ofRat_lt_iff.mpr hy; dsimp [cy]; grind
    have hcy2 : cy < CReal.ofRat b.ymax := by
      have : CReal.ofRat b.ymin < CReal.ofRat b.ymax := cReal_ofRat_lt_iff.mpr hy; dsimp [cy]; grind
    have hcz1 : CReal.ofRat b.zmin < cz := by
      have : CReal.ofRat b.zmin < CReal.ofRat b.zmax := cReal_ofRat_lt_iff.mpr hz; dsimp [cz]; grind
    have hcz2 : cz < CReal.ofRat b.zmax := by
      have : CReal.ofRat b.zmin < CReal.ofRat b.zmax := cReal_ofRat_lt_iff.mpr hz; dsimp [cz]; grind
    let D : CReal := CReal.ofRat (b.xmax - b.xmin + (b.ymax - b.ymin) + (b.zmax - b.zmin) + 1)
    have hDpos : (0 : CReal) < D := by
      apply cReal_ofRat_lt_iff.mpr; grind
    obtain ⟨t, htPos, htLe1, htD⟩ : ∃ t : CReal, (0 : CReal) < t ∧ t < (1 : CReal) ∧ t * D < r := by
      obtain ⟨m, hmPos, hm1, hm2⟩ := at_exists_min_pos cReal_zero_lt_one (by
        have hinv : (0 : CReal) < r / D := by
          have := creal_mul_pos hr (at_inv_pos hDpos); grind
        exact hinv)
      refine ⟨m / (2 : CReal), by grind, by change m / (2 : CReal) < CReal.ofRat 1; grind, ?_⟩
      have h1 : m / (2 : CReal) < r / D := by
        have hlt : m / (2 : CReal) < m := by grind
        grind
      have h2 := at_mul_lt_of_pos_right h1 hDpos
      have hne : D ≠ (0 : CReal) := fun h0 => by rw [h0] at hDpos; exact hDpos.2 rfl
      grind
    let q : Pt3 := (p.1 + t * (cx - p.1), p.2.1 + t * (cy - p.2.1), p.2.2 + t * (cz - p.2.2))
    have hdx_le : (cx - p.1) * (cx - p.1) ≤ D * D := by
      have h1 : -(CReal.ofRat (b.xmax - b.xmin)) ≤ cx - p.1 := by
        have := CReal.ofRat_sub b.xmax b.xmin; unfold BoxSet3 InBox3 at hp; dsimp [cx]; grind
      have h2 : cx - p.1 ≤ CReal.ofRat (b.xmax - b.xmin) := by
        have := CReal.ofRat_sub b.xmax b.xmin; unfold BoxSet3 InBox3 at hp; dsimp [cx]; grind
      have h3 : CReal.ofRat (b.xmax - b.xmin) ≤ D := by apply cReal_ofRat_le_iff.mpr; grind
      have h4 : -D ≤ cx - p.1 := by grind
      have h5 : cx - p.1 ≤ D := by grind
      have h6 : (0 : CReal) ≤ (D - (cx - p.1)) * (D + (cx - p.1)) :=
        CReal.mul_nonneg (by grind) (by grind)
      grind
    have hdy_le : (cy - p.2.1) * (cy - p.2.1) ≤ D * D := by
      have h1 : -(CReal.ofRat (b.ymax - b.ymin)) ≤ cy - p.2.1 := by
        have := CReal.ofRat_sub b.ymax b.ymin; unfold BoxSet3 InBox3 at hp; dsimp [cy]; grind
      have h2 : cy - p.2.1 ≤ CReal.ofRat (b.ymax - b.ymin) := by
        have := CReal.ofRat_sub b.ymax b.ymin; unfold BoxSet3 InBox3 at hp; dsimp [cy]; grind
      have h3 : CReal.ofRat (b.ymax - b.ymin) ≤ D := by apply cReal_ofRat_le_iff.mpr; grind
      have h6 : (0 : CReal) ≤ (D - (cy - p.2.1)) * (D + (cy - p.2.1)) :=
        CReal.mul_nonneg (by grind) (by grind)
      grind
    have hdz_le : (cz - p.2.2) * (cz - p.2.2) ≤ D * D := by
      have h1 : -(CReal.ofRat (b.zmax - b.zmin)) ≤ cz - p.2.2 := by
        have := CReal.ofRat_sub b.zmax b.zmin; unfold BoxSet3 InBox3 at hp; dsimp [cz]; grind
      have h2 : cz - p.2.2 ≤ CReal.ofRat (b.zmax - b.zmin) := by
        have := CReal.ofRat_sub b.zmax b.zmin; unfold BoxSet3 InBox3 at hp; dsimp [cz]; grind
      have h3 : CReal.ofRat (b.zmax - b.zmin) ≤ D := by apply cReal_ofRat_le_iff.mpr; grind
      have h6 : (0 : CReal) ≤ (D - (cz - p.2.2)) * (D + (cz - p.2.2)) :=
        CReal.mul_nonneg (by grind) (by grind)
      grind
    -- Scale t by 1/2 so distSq p q <= 3 * (t/2)^2 * D^2 < t^2 * D^2 < r^2!
    let t2 : CReal := t / (2 : CReal)
    have ht2Pos : (0 : CReal) < t2 := by dsimp [t2]; grind
    have ht2Lt1 : t2 < (1 : CReal) := by dsimp [t2]; grind
    let q2 : Pt3 := (p.1 + t2 * (cx - p.1), p.2.1 + t2 * (cy - p.2.1), p.2.2 + t2 * (cz - p.2.2))
    have hballQ : Ball p r q2 := by
      unfold Ball distSq; dsimp only [q2]
      have hsq : t2 * t2 * (D * D) * (3 : CReal) < (t * D) * (t * D) := by
        have hposTD : (0 : CReal) < (t * D) * (t * D) :=
          creal_mul_pos (creal_mul_pos htPos hDpos) (creal_mul_pos htPos hDpos)
        dsimp [t2]; grind
      have htr : (t * D) * (t * D) < r * r := by
        have ha := at_mul_lt_of_pos_left htD (creal_mul_pos htPos hDpos)
        have hb := at_mul_lt_of_pos_right htD hr; grind
      have ht2nn : (0 : CReal) ≤ t2 * t2 := CReal.sq_nonneg t2
      have h1 := CReal.mul_le_mul_of_nonneg_left hdx_le ht2nn
      have h2 := CReal.mul_le_mul_of_nonneg_left hdy_le ht2nn
      have h3 := CReal.mul_le_mul_of_nonneg_left hdz_le ht2nn
      grind
    have h1m : (0 : CReal) ≤ (1 : CReal) - t2 := by grind
    have hqx1 : CReal.ofRat b.xmin < q2.1 := by
      unfold BoxSet3 InBox3 at hp; dsimp [q2]
      have h1 := at_mul_lt_of_pos_left hcx1 ht2Pos
      have h2 := CReal.mul_le_mul_of_nonneg_left hp.1 h1m
      grind
    have hqx2 : q2.1 < CReal.ofRat b.xmax := by
      unfold BoxSet3 InBox3 at hp; dsimp [q2]
      have h1 := at_mul_lt_of_pos_left hcx2 ht2Pos
      have h2 := CReal.mul_le_mul_of_nonneg_left hp.2.1 h1m
      grind
    have hqy1 : CReal.ofRat b.ymin < q2.2.1 := by
      unfold BoxSet3 InBox3 at hp; dsimp [q2]
      have h1 := at_mul_lt_of_pos_left hcy1 ht2Pos
      have h2 := CReal.mul_le_mul_of_nonneg_left hp.2.2.1 h1m
      grind
    have hqy2 : q2.2.1 < CReal.ofRat b.ymax := by
      unfold BoxSet3 InBox3 at hp; dsimp [q2]
      have h1 := at_mul_lt_of_pos_left hcy2 ht2Pos
      have h2 := CReal.mul_le_mul_of_nonneg_left hp.2.2.2.1 h1m
      grind
    have hqz1 : CReal.ofRat b.zmin < q2.2.2 := by
      unfold BoxSet3 InBox3 at hp; dsimp [q2]
      have h1 := at_mul_lt_of_pos_left hcz1 ht2Pos
      have h2 := CReal.mul_le_mul_of_nonneg_left hp.2.2.2.2.1 h1m
      grind
    have hqz2 : q2.2.2 < CReal.ofRat b.zmax := by
      unfold BoxSet3 InBox3 at hp; dsimp [q2]
      have h1 := at_mul_lt_of_pos_left hcz2 ht2Pos
      have h2 := CReal.mul_le_mul_of_nonneg_left hp.2.2.2.2.2 h1m
      grind
    obtain ⟨δx, hδx, hlx1, hlx2⟩ :=
      at_exists_min_pos (show (0 : CReal) < q2.1 - CReal.ofRat b.xmin by grind)
        (show (0 : CReal) < CReal.ofRat b.xmax - q2.1 by grind)
    obtain ⟨δy, hδy, hly1, hly2⟩ :=
      at_exists_min_pos (show (0 : CReal) < q2.2.1 - CReal.ofRat b.ymin by grind)
        (show (0 : CReal) < CReal.ofRat b.ymax - q2.2.1 by grind)
    obtain ⟨δz, hδz, hlz1, hlz2⟩ :=
      at_exists_min_pos (show (0 : CReal) < q2.2.2 - CReal.ofRat b.zmin by grind)
        (show (0 : CReal) < CReal.ofRat b.zmax - q2.2.2 by grind)
    obtain ⟨δxy, hδxy, hxy1, hxy2⟩ := at_exists_min_pos hδx hδy
    obtain ⟨δ, hδ, hd1, hd2⟩ := at_exists_min_pos hδxy hδz
    refine ⟨q2, hballQ, δ, hδ, fun z hz => ?_⟩
    unfold Ball distSq at hz
    have h1 : (q2.1 - z.1) * (q2.1 - z.1) < δ * δ := by
      have := CReal.sq_nonneg (q2.2.1 - z.2.1); have := CReal.sq_nonneg (q2.2.2 - z.2.2); grind
    have h2 : (q2.2.1 - z.2.1) * (q2.2.1 - z.2.1) < δ * δ := by
      have := CReal.sq_nonneg (q2.1 - z.1); have := CReal.sq_nonneg (q2.2.2 - z.2.2); grind
    have h3 : (q2.2.2 - z.2.2) * (q2.2.2 - z.2.2) < δ * δ := by
      have := CReal.sq_nonneg (q2.1 - z.1); have := CReal.sq_nonneg (q2.2.1 - z.2.1); grind
    have abs_lt : ∀ a : CReal, a * a < δ * δ → -δ < a ∧ a < δ := by
      intro a ha; constructor
      · apply Classical.byContradiction; intro hle
        have hnn : (0 : CReal) ≤ (-a) - δ := by grind
        have := CReal.mul_nonneg hnn (show (0 : CReal) ≤ (-a) + δ by grind); grind
      · apply Classical.byContradiction; intro hle
        have hnn : (0 : CReal) ≤ a - δ := by grind
        have := CReal.mul_nonneg hnn (show (0 : CReal) ≤ a + δ by grind); grind
    have ⟨hx1', hx2'⟩ := abs_lt _ h1
    have ⟨hy1', hy2'⟩ := abs_lt _ h2
    have ⟨hz1', hz2'⟩ := abs_lt _ h3
    unfold BoxSet3 InBox3; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
  · intro hreg
    exact hClosed p (at_closure_mono (fun _ => at_interior_subset) hreg)

private theorem boxSet3_strict_sub_interior {a b : Box3Rat}
    (hx1 : b.xmin < a.xmin) (hx2 : a.xmax < b.xmax)
    (hy1 : b.ymin < a.ymin) (hy2 : a.ymax < b.ymax)
    (hz1 : b.zmin < a.zmin) (hz2 : a.zmax < b.zmax) :
    ∀ p : Pt3, BoxSet3 a p → Interior (BoxSet3 b) p := by
  intro p hp
  have hx1' : (0 : CReal) < CReal.ofRat a.xmin - CReal.ofRat b.xmin := by
    have := cReal_ofRat_lt_iff.mpr hx1; grind
  have hx2' : (0 : CReal) < CReal.ofRat b.xmax - CReal.ofRat a.xmax := by
    have := cReal_ofRat_lt_iff.mpr hx2; grind
  have hy1' : (0 : CReal) < CReal.ofRat a.ymin - CReal.ofRat b.ymin := by
    have := cReal_ofRat_lt_iff.mpr hy1; grind
  have hy2' : (0 : CReal) < CReal.ofRat b.ymax - CReal.ofRat a.ymax := by
    have := cReal_ofRat_lt_iff.mpr hy2; grind
  have hz1' : (0 : CReal) < CReal.ofRat a.zmin - CReal.ofRat b.zmin := by
    have := cReal_ofRat_lt_iff.mpr hz1; grind
  have hz2' : (0 : CReal) < CReal.ofRat b.zmax - CReal.ofRat a.zmax := by
    have := cReal_ofRat_lt_iff.mpr hz2; grind
  obtain ⟨δx, hδx, hlx1, hlx2⟩ := at_exists_min_pos hx1' hx2'
  obtain ⟨δy, hδy, hly1, hly2⟩ := at_exists_min_pos hy1' hy2'
  obtain ⟨δz, hδz, hlz1, hlz2⟩ := at_exists_min_pos hz1' hz2'
  obtain ⟨δxy, hδxy, hxy1, hxy2⟩ := at_exists_min_pos hδx hδy
  obtain ⟨δ, hδ, hd1, hd2⟩ := at_exists_min_pos hδxy hδz
  refine ⟨δ, hδ, fun z hz => ?_⟩
  unfold Ball distSq at hz
  have h1 : (p.1 - z.1) * (p.1 - z.1) < δ * δ := by
    have := CReal.sq_nonneg (p.2.1 - z.2.1); have := CReal.sq_nonneg (p.2.2 - z.2.2); grind
  have h2 : (p.2.1 - z.2.1) * (p.2.1 - z.2.1) < δ * δ := by
    have := CReal.sq_nonneg (p.1 - z.1); have := CReal.sq_nonneg (p.2.2 - z.2.2); grind
  have h3 : (p.2.2 - z.2.2) * (p.2.2 - z.2.2) < δ * δ := by
    have := CReal.sq_nonneg (p.1 - z.1); have := CReal.sq_nonneg (p.2.1 - z.2.1); grind
  have abs_lt : ∀ v : CReal, v * v < δ * δ → -δ < v ∧ v < δ := by
    intro v hv; constructor
    · apply Classical.byContradiction; intro hle
      have := CReal.mul_nonneg (show (0 : CReal) ≤ (-v) - δ by grind)
        (show (0 : CReal) ≤ (-v) + δ by grind); grind
    · apply Classical.byContradiction; intro hle
      have := CReal.mul_nonneg (show (0 : CReal) ≤ v - δ by grind)
        (show (0 : CReal) ≤ v + δ by grind); grind
  have ⟨hx1'', hx2''⟩ := abs_lt _ h1
  have ⟨hy1'', hy2''⟩ := abs_lt _ h2
  have ⟨hz1'', hz2''⟩ := abs_lt _ h3
  unfold BoxSet3 InBox3 at hp ⊢; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-- **Concrete Non-Vacuous Depth-4 Nested Witness (`pbt_depth4_nested_witness`):**
4 concentric shells `outer [0,100]³ ⊃ cavity [10,90]³ ⊃ island [20,80]³ ⊃ sub-cavity [30,70]³`
(depths `0, 1, 2, 3`, volume signs `[+1, -1, +1, -1]`):
* Certifies `PbtNestingInputValid 4 volSign contains`,
* Certifies exact `parent = [pbtNoParent, 0, 1, 2]` and `depth = [0, 1, 2, 3]`,
* Certifies full geometric realization `PbtNestedShellGeom 4 parent depth shells`,
* Proves exact parity-depth & `NestedForestSet3` membership at ALL 5 concrete strata:
  - `(5, 5, 5)` (outer only, depth 0): **INSIDE** (`parity = 1`)
  - `(15, 15, 15)` (cavity, depth 1): **OUTSIDE** (`parity = 0`)
  - `(25, 25, 25)` (island, depth 2): **INSIDE** (`parity = 1`)
  - `(50, 50, 50)` (sub-cavity, depth 3): **OUTSIDE** (`parity = 0`)
  - `(200, 200, 200)` (exterior): **OUTSIDE** (`parity = 0`). -/
public theorem pbt_depth4_nested_witness :
    let volSign : List Int := [1, -1, 1, -1]
    let contains : List Nat :=
      [ 0, 1, 1, 1
      , 0, 0, 1, 1
      , 0, 0, 0, 1
      , 0, 0, 0, 0 ]
    let b0 : Box3Rat := ⟨0, 100, 0, 100, 0, 100⟩
    let b1 : Box3Rat := ⟨10, 90, 10, 90, 10, 90⟩
    let b2 : Box3Rat := ⟨20, 80, 20, 80, 20, 80⟩
    let b3 : Box3Rat := ⟨30, 70, 30, 70, 30, 70⟩
    let shells : List Set3 := [BoxSet3 b0, BoxSet3 b1, BoxSet3 b2, BoxSet3 b3]
    let parent := pbtBuildNestingParent 4 contains
    let depth := pbtBuildNestingDepth 4 contains
    let pt := fun (r : Rat) => (CReal.ofRat r, CReal.ofRat r, CReal.ofRat r)
    PbtNestingInputValid 4 volSign contains ∧
    parent = [pbtNoParent, 0, 1, 2] ∧
    depth = [0, 1, 2, 3] ∧
    PbtNestedShellGeom 4 parent depth shells ∧
    NestedForestSet3 parent shells (pt 5) ∧
    ¬ NestedForestSet3 parent shells (pt 15) ∧
    NestedForestSet3 parent shells (pt 25) ∧
    ¬ NestedForestSet3 parent shells (pt 50) ∧
    ¬ NestedForestSet3 parent shells (pt 200) := by
  dsimp only
  let volSign : List Int := [1, -1, 1, -1]
  let contains : List Nat := [0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0]
  let b0 : Box3Rat := ⟨0, 100, 0, 100, 0, 100⟩
  let b1 : Box3Rat := ⟨10, 90, 10, 90, 10, 90⟩
  let b2 : Box3Rat := ⟨20, 80, 20, 80, 20, 80⟩
  let b3 : Box3Rat := ⟨30, 70, 30, 70, 30, 70⟩
  let shells : List Set3 := [BoxSet3 b0, BoxSet3 b1, BoxSet3 b2, BoxSet3 b3]
  have hValid : PbtNestingInputValid 4 volSign contains := by
    refine ⟨by decide, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ => decide
    · intro i j hi hj
      match i, hi, j, hj with
      | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
      | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _
      | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _
      | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ => decide
    · intro i hi; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ => decide
    · intro i j hi hj
      match i, hi, j, hj with
      | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
      | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _
      | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _
      | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ => decide
    · intro i j k hi hj hk
      match i, hi, j, hj, k, hk with
      | 0, _, 0, _, 0, _ | 0, _, 0, _, 1, _ | 0, _, 0, _, 2, _ | 0, _, 0, _, 3, _
      | 0, _, 1, _, 0, _ | 0, _, 1, _, 1, _ | 0, _, 1, _, 2, _ | 0, _, 1, _, 3, _
      | 0, _, 2, _, 0, _ | 0, _, 2, _, 1, _ | 0, _, 2, _, 2, _ | 0, _, 2, _, 3, _
      | 0, _, 3, _, 0, _ | 0, _, 3, _, 1, _ | 0, _, 3, _, 2, _ | 0, _, 3, _, 3, _
      | 1, _, 0, _, 0, _ | 1, _, 0, _, 1, _ | 1, _, 0, _, 2, _ | 1, _, 0, _, 3, _
      | 1, _, 1, _, 0, _ | 1, _, 1, _, 1, _ | 1, _, 1, _, 2, _ | 1, _, 1, _, 3, _
      | 1, _, 2, _, 0, _ | 1, _, 2, _, 1, _ | 1, _, 2, _, 2, _ | 1, _, 2, _, 3, _
      | 1, _, 3, _, 0, _ | 1, _, 3, _, 1, _ | 1, _, 3, _, 2, _ | 1, _, 3, _, 3, _
      | 2, _, 0, _, 0, _ | 2, _, 0, _, 1, _ | 2, _, 0, _, 2, _ | 2, _, 0, _, 3, _
      | 2, _, 1, _, 0, _ | 2, _, 1, _, 1, _ | 2, _, 1, _, 2, _ | 2, _, 1, _, 3, _
      | 2, _, 2, _, 0, _ | 2, _, 2, _, 1, _ | 2, _, 2, _, 2, _ | 2, _, 2, _, 3, _
      | 2, _, 3, _, 0, _ | 2, _, 3, _, 1, _ | 2, _, 3, _, 2, _ | 2, _, 3, _, 3, _
      | 3, _, 0, _, 0, _ | 3, _, 0, _, 1, _ | 3, _, 0, _, 2, _ | 3, _, 0, _, 3, _
      | 3, _, 1, _, 0, _ | 3, _, 1, _, 1, _ | 3, _, 1, _, 2, _ | 3, _, 1, _, 3, _
      | 3, _, 2, _, 0, _ | 3, _, 2, _, 1, _ | 3, _, 2, _, 2, _ | 3, _, 2, _, 3, _
      | 3, _, 3, _, 0, _ | 3, _, 3, _, 1, _ | 3, _, 3, _, 2, _ | 3, _, 3, _, 3, _ => decide
    · intro i j k hi hj hk
      match i, hi, j, hj, k, hk with
      | 0, _, 0, _, 0, _ | 0, _, 0, _, 1, _ | 0, _, 0, _, 2, _ | 0, _, 0, _, 3, _
      | 0, _, 1, _, 0, _ | 0, _, 1, _, 1, _ | 0, _, 1, _, 2, _ | 0, _, 1, _, 3, _
      | 0, _, 2, _, 0, _ | 0, _, 2, _, 1, _ | 0, _, 2, _, 2, _ | 0, _, 2, _, 3, _
      | 0, _, 3, _, 0, _ | 0, _, 3, _, 1, _ | 0, _, 3, _, 2, _ | 0, _, 3, _, 3, _
      | 1, _, 0, _, 0, _ | 1, _, 0, _, 1, _ | 1, _, 0, _, 2, _ | 1, _, 0, _, 3, _
      | 1, _, 1, _, 0, _ | 1, _, 1, _, 1, _ | 1, _, 1, _, 2, _ | 1, _, 1, _, 3, _
      | 1, _, 2, _, 0, _ | 1, _, 2, _, 1, _ | 1, _, 2, _, 2, _ | 1, _, 2, _, 3, _
      | 1, _, 3, _, 0, _ | 1, _, 3, _, 1, _ | 1, _, 3, _, 2, _ | 1, _, 3, _, 3, _
      | 2, _, 0, _, 0, _ | 2, _, 0, _, 1, _ | 2, _, 0, _, 2, _ | 2, _, 0, _, 3, _
      | 2, _, 1, _, 0, _ | 2, _, 1, _, 1, _ | 2, _, 1, _, 2, _ | 2, _, 1, _, 3, _
      | 2, _, 2, _, 0, _ | 2, _, 2, _, 1, _ | 2, _, 2, _, 2, _ | 2, _, 2, _, 3, _
      | 2, _, 3, _, 0, _ | 2, _, 3, _, 1, _ | 2, _, 3, _, 2, _ | 2, _, 3, _, 3, _
      | 3, _, 0, _, 0, _ | 3, _, 0, _, 1, _ | 3, _, 0, _, 2, _ | 3, _, 0, _, 3, _
      | 3, _, 1, _, 0, _ | 3, _, 1, _, 1, _ | 3, _, 1, _, 2, _ | 3, _, 1, _, 3, _
      | 3, _, 2, _, 0, _ | 3, _, 2, _, 1, _ | 3, _, 2, _, 2, _ | 3, _, 2, _, 3, _
      | 3, _, 3, _, 0, _ | 3, _, 3, _, 1, _ | 3, _, 3, _, 2, _ | 3, _, 3, _, 3, _ => decide
    · intro k hk; match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => decide
  have hParEq : pbtBuildNestingParent 4 contains = [pbtNoParent, 0, 1, 2] := by decide
  have hDepEq : pbtBuildNestingDepth 4 contains = [0, 1, 2, 3] := by decide
  have hWf : PbtNestingForestWf 4 (pbtBuildNestingParent 4 contains)
      (pbtBuildNestingDepth 4 contains) :=
    (pbt_nesting_tree_wf_acyclic_and_parity 4 volSign contains hValid).1
  have hGeom : PbtNestedShellGeom 4 (pbtBuildNestingParent 4 contains)
      (pbtBuildNestingDepth 4 contains) shells := by
    refine ⟨hWf, rfl, ?_, ?_, ?_⟩
    · intro i hi
      match i, hi with
      | 0, _ => exact inBox3_isRegularClosed b0 (by decide) (by decide) (by decide)
      | 1, _ => exact inBox3_isRegularClosed b1 (by decide) (by decide) (by decide)
      | 2, _ => exact inBox3_isRegularClosed b2 (by decide) (by decide) (by decide)
      | 3, _ => exact inBox3_isRegularClosed b3 (by decide) (by decide) (by decide)
    · rw [hParEq]; intro i hi hpLt p hsp
      match i, hi with
      | 0, _ => simp [pbtNoParent] at hpLt
      | 1, _ =>
        exact boxSet3_strict_sub_interior
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) p hsp
      | 2, _ =>
        exact boxSet3_strict_sub_interior
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) p hsp
      | 3, _ =>
        exact boxSet3_strict_sub_interior
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) p hsp
    · rw [hParEq]; intro i j hi hj hne hpeq
      match i, hi, j, hj with
      | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ => exact absurd rfl hne
      | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
      | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _
      | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _
      | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ =>
        simp [pbtNoParent] at hpeq
  have hBoxPt : ∀ (b : Box3Rat) (r : Rat),
      BoxSet3 b (CReal.ofRat r, CReal.ofRat r, CReal.ofRat r) ↔
        (b.xmin ≤ r ∧ r ≤ b.xmax ∧ b.ymin ≤ r ∧ r ≤ b.ymax ∧ b.zmin ≤ r ∧ r ≤ b.zmax) := by
    intro b r; unfold BoxSet3 InBox3; simp only [cReal_ofRat_le_iff]
  have hEval : ∀ (r : Rat) (b0m b1m b2m b3m : Bool),
      (BoxSet3 b0 (CReal.ofRat r, CReal.ofRat r, CReal.ofRat r) ↔ b0m = true) →
      (BoxSet3 b1 (CReal.ofRat r, CReal.ofRat r, CReal.ofRat r) ↔ b1m = true) →
      (BoxSet3 b2 (CReal.ofRat r, CReal.ofRat r, CReal.ofRat r) ↔ b2m = true) →
      (BoxSet3 b3 (CReal.ofRat r, CReal.ofRat r, CReal.ofRat r) ↔ b3m = true) →
      (NestedForestSet3 (pbtBuildNestingParent 4 contains) shells
        (CReal.ofRat r, CReal.ofRat r, CReal.ofRat r) ↔
        pbtForestParityMem 4 [0, 1, 2, 3]
          [(if b0m then 1 else 0), (if b1m then 1 else 0),
           (if b2m then 1 else 0), (if b3m then 1 else 0)] = 1) := by
    intro r b0m b1m b2m b3m h0 h1 h2 h3
    rw [← (pbt_nested_tree_parity_eq_set3 hGeom (CReal.ofRat r, CReal.ofRat r, CReal.ofRat r)).2.2,
        hDepEq]
    have hMem : pbtPointShellMem shells (CReal.ofRat r, CReal.ofRat r, CReal.ofRat r) =
        [(if b0m then 1 else 0), (if b1m then 1 else 0),
         (if b2m then 1 else 0), (if b3m then 1 else 0)] := by
      unfold pbtPointShellMem shells; simp only [List.map_cons, List.map_nil]
      congr 1
      · cases b0m <;> simp [h0]
      · congr 1
        · cases b1m <;> simp [h1]
        · congr 1
          · cases b2m <;> simp [h2]
          · congr 1; cases b3m <;> simp [h3]
    rw [hMem]
  refine ⟨hValid, hParEq, hDepEq, hGeom, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hEval 5 true false false false
      ((hBoxPt b0 5).trans (by decide)) ((hBoxPt b1 5).trans (by decide))
      ((hBoxPt b2 5).trans (by decide)) ((hBoxPt b3 5).trans (by decide))).mpr (by decide)
  · intro h; exact absurd ((hEval 15 true true false false
      ((hBoxPt b0 15).trans (by decide)) ((hBoxPt b1 15).trans (by decide))
      ((hBoxPt b2 15).trans (by decide)) ((hBoxPt b3 15).trans (by decide))).mp h) (by decide)
  · exact (hEval 25 true true true false
      ((hBoxPt b0 25).trans (by decide)) ((hBoxPt b1 25).trans (by decide))
      ((hBoxPt b2 25).trans (by decide)) ((hBoxPt b3 25).trans (by decide))).mpr (by decide)
  · intro h; exact absurd ((hEval 50 true true true true
      ((hBoxPt b0 50).trans (by decide)) ((hBoxPt b1 50).trans (by decide))
      ((hBoxPt b2 50).trans (by decide)) ((hBoxPt b3 50).trans (by decide))).mp h) (by decide)
  · intro h; exact absurd ((hEval 200 false false false false
      ((hBoxPt b0 200).trans (by decide)) ((hBoxPt b1 200).trans (by decide))
      ((hBoxPt b2 200).trans (by decide)) ((hBoxPt b3 200).trans (by decide))).mp h) (by decide)

/-! ## 5. `#assert_std3` Guards (`100%` of Public Theorems) -/

#assert_std3 pbtHomPtGcd_pos
#assert_std3 pbtHomPtGcd_dvd
#assert_std3 pbt_reduce_hom_pt_val_eq
#assert_std3 pbtGcdStepsBound_swap
#assert_std3 pbtGcdStepsBound_mod_lt
#assert_std3 pbtGcdStepsBound_le_limbs
#assert_std3 pbt_reduce_hom_pt_total_and_exact
#assert_std3 pbtNestingAncestorCount_lt_n
#assert_std3 pbtNestingAncestorCount_lt_of_contains
#assert_std3 pbtNestingAncestorCount_zero_iff
#assert_std3 pbtNesting_immediate_parent_depth
#assert_std3 pbtNesting_immediate_parent_unique
#assert_std3 pbtBuildNestingParentAt_eq_unique
#assert_std3 pbtParentIter_depth_drop
#assert_std3 pbtParentIter_acyclic
#assert_std3 pbt_nesting_tree_wf_acyclic_and_parity
#assert_std3 pbt_build_nesting_tree_total_and_sound
#assert_std3 pbtForestParityMem_eq_deepest_even
#assert_std3 pbtNestedGeom_view_valid
#assert_std3 pbt_nested_tree_parity_eq_set3
#assert_std3 pbt_nested_tree_bool_set3_eq
#assert_std3 pbt_nested_tree_bool_total_and_set3_eq
#assert_std3 pbt_depth4_nested_witness

end LeanQbe.T.Examples.BRep.Proofs
