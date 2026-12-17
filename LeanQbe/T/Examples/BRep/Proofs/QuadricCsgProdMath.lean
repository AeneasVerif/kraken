/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.QuadricSsi
public import LeanQbe.T.Examples.BRep.Ref.QuadricCsgProd
public import LeanQbe.T.Examples.BRep.Spec.QuadricCsgProd
import LeanQbe.T.Examples.BRep.Proofs.QuadricSsiMath
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import Init.Grind.Ring.Field
import Init.Grind.Ordered.Ring
import Init.Grind.Ordered.Field
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Exact Mathematical Soundness for Track `T2a` (`P6-5`) `QuadricCsgProd`
  (`BRep/Proofs/QuadricCsgProdMath.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`, `0` ISA imports, `0` `RealGrind` import, `100%`
`#assert_std3`) exact soundness proofs for the pure-GPR Plane/Quadric/Torus SSI Curve-Graph &
3-Cell Analytic CSG Producer (`QuadricCsgProd`):
1. Exact `i64` overflow safety bounds across all 5 surfaces (including degree-4 torus quartic)
   and cyclic curvature-jet sector comparisons.
2. `qcsg_eval_surf_sign_exact`, `qcsg_eval_surf_grad_exact`, & `qcsg_point_in_analytic_solid_exact`.
3. `qcsg_classify_ssi_empty_disjoint` & `qcsg_classify_ssi_conic_exact`.
4. `qcsg_sort_branch_sectors_sorted_perm` linking directly to `QuadricSsiMath`.
5. `qcsg_produce_bool_3cells_set3_exact`, `qcsg_produced_internal_walls_cancel`,
   `qcsg_produced_branch_parity_even`, & `qcsg_produced_satisfies_qssiAllOk`.
6. `qcsg_cellular_pairing_watertight` & `qcsg_produce_total_of_wf`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec

/-! ## 0. Local `noncomputable` `Lean.Grind` Ordered-Field Setup for `CReal` (`bad=0`) -/
private noncomputable def qcsgPowNC (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * qcsgPowNC x n
private noncomputable def qcsgZPowNC (x : CReal) : Int → CReal
  | .ofNat n => qcsgPowNC x n
  | .negSucc n => (qcsgPowNC x (n + 1))⁻¹
private noncomputable local instance : Pow CReal Nat := ⟨qcsgPowNC⟩
private noncomputable local instance : Pow CReal Int := ⟨qcsgZPowNC⟩
private theorem qc_inv_one : (1 : CReal)⁻¹ = 1 := by
  have h := CReal.mul_inv_cancel CReal.one_ne_zero; rwa [CReal.one_mul] at h
private theorem qc_inv_inv (a : CReal) : a⁻¹⁻¹ = a := by
  by_cases ha : a = 0
  · subst ha; rw [CReal.inv_zero, CReal.inv_zero]
  · have hne : a⁻¹ ≠ 0 := fun h0 => by
      have h := CReal.mul_inv_cancel ha; rw [h0, CReal.mul_zero] at h
      exact CReal.one_ne_zero h.symm
    have h2 := congrArg (a * ·) (CReal.mul_inv_cancel hne)
    rwa [← CReal.mul_assoc, CReal.mul_inv_cancel ha, CReal.one_mul, CReal.mul_one] at h2
private noncomputable local instance : Lean.Grind.Field CReal where
  nsmul := ⟨fun (n : Nat) (a : CReal) => (n : CReal) * a⟩
  zsmul := ⟨fun (i : Int) (a : CReal) => (i : CReal) * a⟩
  add_assoc := CReal.add_assoc; add_comm := CReal.add_comm; add_zero := CReal.add_zero
  neg_add_cancel := CReal.neg_add_cancel; sub_eq_add_neg := CReal.sub_eq_add_neg
  mul_assoc := CReal.mul_assoc; mul_comm := CReal.mul_comm; mul_one := CReal.mul_one
  one_mul := CReal.one_mul; left_distrib := CReal.mul_add; right_distrib := CReal.add_mul
  zero_mul := CReal.zero_mul; mul_zero := CReal.mul_zero; pow_zero _ := rfl
  pow_succ a n := CReal.mul_comm a (qcsgPowNC a n)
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
  inv_zero := CReal.inv_zero; mul_inv_cancel := CReal.mul_inv_cancel
  zpow_zero _ := rfl
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (qcsgPowNC a n)
  zpow_neg a n := by
    cases n with
    | ofNat k => cases k with | zero => exact qc_inv_one.symm | succ j => rfl
    | negSucc j => change qcsgPowNC a (j + 1) = (qcsgPowNC a (j + 1))⁻¹⁻¹; exact (qc_inv_inv _).symm
private local instance : Lean.Grind.IsCharP CReal 0 :=
  Lean.Grind.IsCharP.mk' 0 CReal fun x => by
    change CReal.ofRat (x : Rat) = CReal.ofRat 0 ↔ x % 0 = 0; rw [CReal.ofRat_inj, Nat.mod_zero]
    constructor
    · intro h; apply Classical.byContradiction; intro hne
      have hpos : (0 : Rat) < (x : Rat) := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hne)
      rw [h] at hpos; exact absurd hpos (by decide)
    · intro h; subst h; rfl
private local instance : Lean.Grind.NoNatZeroDivisors CReal :=
  Lean.Grind.Field.noNatZeroDivisors.ofIsCharPZero
private local instance : Std.IsLinearOrder CReal where
  le_refl := CReal.le_refl; le_trans _ _ _ := CReal.le_trans
  le_antisymm _ _ := CReal.le_antisymm; le_total := CReal.le_total
private theorem qc_lt_iff (a b : CReal) : a < b ↔ a ≤ b ∧ ¬ b ≤ a := by
  change (a ≤ b ∧ a ≠ b) ↔ a ≤ b ∧ ¬ b ≤ a
  constructor
  · rintro ⟨hle, hne⟩; exact ⟨hle, fun hba => hne (CReal.le_antisymm hle hba)⟩
  · rintro ⟨hle, hnle⟩; exact ⟨hle, fun heq => hnle (heq ▸ CReal.le_refl a)⟩
private local instance : Std.LawfulOrderLT CReal where lt_iff := qc_lt_iff
private local instance : Lean.Grind.OrderedAdd CReal where
  add_le_left_iff := fun {a b} c =>
    ⟨CReal.add_le_add_right c, fun h => by
      have h' := CReal.add_le_add_right (-c) h
      rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero,
        CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] at h'⟩
private theorem qc_zero_lt_one : (0 : CReal) < 1 :=
  ⟨(CReal.ofRat_le_iff 0 1).mpr (by decide), CReal.one_ne_zero.symm⟩
private theorem qc_mul_lt_of_pos_left {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    c * a < c * b := by
  refine ⟨CReal.mul_le_mul_of_nonneg_left h.1 hc.1, fun heq => ?_⟩
  have hprod : c * (b - a) = 0 := by rw [CReal.mul_sub, heq, CReal.sub_self]
  rcases CReal.mul_eq_zero_iff.mp hprod with hc0 | hba0
  · exact hc.2 hc0.symm
  · exact h.2 (CReal.sub_eq_zero_iff.mp hba0).symm
private local instance : Lean.Grind.OrderedRing CReal where
  zero_lt_one := qc_zero_lt_one; mul_lt_mul_of_pos_left := qc_mul_lt_of_pos_left
  mul_lt_mul_of_pos_right := fun {a b c} h hc => by
    rw [CReal.mul_comm a c, CReal.mul_comm b c]; exact qc_mul_lt_of_pos_left h hc
private theorem qc_sq_nonneg (a : CReal) : (0 : CReal) ≤ a * a := by
  rcases CReal.le_total 0 a with h | h
  · have := CReal.mul_le_mul_of_nonneg_left h h; rwa [CReal.mul_zero] at this
  · have hna : (0 : CReal) ≤ -a := by grind
    have hmul := CReal.mul_le_mul_of_nonneg_left hna hna; rw [CReal.mul_zero] at hmul
    have heq : (-a) * (-a) = a * a := by grind
    rwa [heq] at hmul
private theorem qc_mul_nonneg {a b : CReal} (ha : (0 : CReal) ≤ a) (hb : (0 : CReal) ≤ b) :
    (0 : CReal) ≤ a * b := by
  have := CReal.mul_le_mul_of_nonneg_left hb ha; rwa [CReal.mul_zero] at this
private theorem qc_mul_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a * b := by
  have := qc_mul_lt_of_pos_left hb ha; rwa [CReal.mul_zero] at this
private theorem qc_mul_div_cancel {a b : CReal} (hb : b ≠ 0) : b * (a / b) = a := by
  rw [CReal.div_eq_mul_inv, CReal.mul_comm a, ← CReal.mul_assoc,
    CReal.mul_inv_cancel hb, CReal.one_mul]
private noncomputable abbrev crI (z : Int) : CReal := CReal.ofRat (z : Rat)
private theorem qc_ofInt_add (a b : Int) : crI (a + b) = crI a + crI b := by
  rw [crI, Rat.intCast_add, CReal.ofRat_add]
private theorem qc_ofInt_sub (a b : Int) : crI (a - b) = crI a - crI b := by
  rw [crI, Rat.intCast_sub, CReal.ofRat_sub]
private theorem qc_ofInt_mul (a b : Int) : crI (a * b) = crI a * crI b := by
  rw [crI, Rat.intCast_mul, CReal.ofRat_mul]
private theorem qc_ofInt_neg (a : Int) : crI (-a) = -crI a := by
  rw [crI, Rat.intCast_neg, CReal.ofRat_neg]
private theorem qc_ofInt_le_iff (a b : Int) : crI a ≤ crI b ↔ a ≤ b := by
  rw [crI, CReal.ofRat_le_iff, Rat.intCast_le_intCast]
private theorem qc_ofInt_lt_iff (a b : Int) : crI a < crI b ↔ a < b := by
  rw [qc_lt_iff, qc_ofInt_le_iff, qc_ofInt_le_iff]; omega
private theorem qc_ofInt_eq_iff (a b : Int) : crI a = crI b ↔ a = b :=
  ⟨fun h => by have := (qc_ofInt_le_iff a b).mp (h ▸ CReal.le_refl _)
               have := (qc_ofInt_le_iff b a).mp (h ▸ CReal.le_refl _); omega,
   fun h => h ▸ rfl⟩
private theorem qc_ofInt_zero : crI 0 = (0 : CReal) := rfl
private theorem crI_pos {z : Int} (h : 0 < z) : (0 : CReal) < crI z := (qc_ofInt_lt_iff 0 z).mpr h
private theorem crI_nonneg {z : Int} (h : 0 ≤ z) : (0 : CReal) ≤ crI z :=
  (qc_ofInt_le_iff 0 z).mpr h
/-! ## 1. Exact `i64` Overflow Safety Bounds -/
private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a :=
  if h : 0 ≤ a then Int.mul_nonneg h h else Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
private theorem int_mul_abs_le {a b A B : Int}
    (ha : -A ≤ a ∧ a ≤ A) (hb : -B ≤ b ∧ b ≤ B) (_hB : 0 ≤ B) :
    -(A * B) ≤ a * b ∧ a * b ≤ A * B := by
  have _ := Int.mul_nonneg (a := A - a) (b := B - b) (by omega) (by omega)
  have _ := Int.mul_nonneg (a := A + a) (b := B + b) (by omega) (by omega)
  have _ := Int.mul_nonneg (a := A - a) (b := B + b) (by omega) (by omega)
  have _ := Int.mul_nonneg (a := A + a) (b := B - b) (by omega) (by omega)
  constructor <;> grind
private theorem int_sq_le {a A : Int} (ha : -A ≤ a ∧ a ≤ A) (hA : 0 ≤ A) :
    0 ≤ a * a ∧ a * a ≤ A * A :=
  ⟨int_sq_nonneg a, (int_mul_abs_le ha ha hA).2⟩
private theorem int_norm3_le {a b c A : Int}
    (ha : -A ≤ a ∧ a ≤ A) (hb : -A ≤ b ∧ b ≤ A) (hc : -A ≤ c ∧ c ≤ A) (hA : 0 ≤ A) :
    0 ≤ a * a + b * b + c * c ∧ a * a + b * b + c * c ≤ 3 * (A * A) := by
  have := int_sq_le ha hA; have := int_sq_le hb hA; have := int_sq_le hc hA; omega
private theorem int_dot3_le {a1 a2 a3 b1 b2 b3 A B : Int}
    (ha1 : -A ≤ a1 ∧ a1 ≤ A) (ha2 : -A ≤ a2 ∧ a2 ≤ A) (ha3 : -A ≤ a3 ∧ a3 ≤ A)
    (hb1 : -B ≤ b1 ∧ b1 ≤ B) (hb2 : -B ≤ b2 ∧ b2 ≤ B) (hb3 : -B ≤ b3 ∧ b3 ≤ B)
    (hB : 0 ≤ B) :
    -(3 * (A * B)) ≤ a1 * b1 + a2 * b2 + a3 * b3 ∧ a1 * b1 + a2 * b2 + a3 * b3 ≤ 3 * (A * B) := by
  have := int_mul_abs_le ha1 hb1 hB; have := int_mul_abs_le ha2 hb2 hB
  have := int_mul_abs_le ha3 hb3 hB; omega
private theorem int_sum3_sq_pos {a b c : Int} (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    0 < a * a + b * b + c * c := by
  have := int_sq_nonneg a; have := int_sq_nonneg b; have := int_sq_nonneg c
  have hpos : ∀ v : Int, v ≠ 0 → 0 < v * v := fun v hv => by
    rcases Int.lt_or_gt_of_ne hv with h | h
    · have := Int.mul_pos (by omega : 0 < -v) (by omega : 0 < -v); grind
    · exact Int.mul_pos h h
  rcases hne with h | h | h
  · have := hpos a h; omega
  · have := hpos b h; omega
  · have := hpos c h; omega
private theorem crI_sum3_pos {a b c : Int} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    (0 : CReal) < crI a * crI a + crI b * crI b + crI c * crI c := by
  have heq : crI a * crI a + crI b * crI b + crI c * crI c = crI (a * a + b * b + c * c) := by
    simp only [crI, qc_ofInt_add, qc_ofInt_mul]
  rw [heq]; exact crI_pos (int_sum3_sq_pos h)
private theorem int_unit_comp_le {a b c : Int} (hu : a * a + b * b + c * c = 1) :
    (-1 ≤ a ∧ a ≤ 1) ∧ (-1 ≤ b ∧ b ≤ 1) ∧ (-1 ≤ c ∧ c ≤ 1) := by
  have h1 : ∀ v : Int, v * v ≤ 1 → -1 ≤ v ∧ v ≤ 1 := fun v hv => by
    apply Classical.byContradiction; intro h
    have h4 : 4 ≤ v * v := by
      by_cases hp : 2 ≤ v
      · have := Int.mul_le_mul hp hp (by omega) (by omega); omega
      · have := Int.mul_le_mul (by omega : 2 ≤ -v) (by omega : 2 ≤ -v) (by omega) (by omega)
        grind
    omega
  have := int_sq_nonneg a; have := int_sq_nonneg b; have := int_sq_nonneg c
  exact ⟨h1 a (by omega), h1 b (by omega), h1 c (by omega)⟩
/-- Exact `i64` overflow-free bound for `qcsgSurfEvalRaw` across all 5 surfaces
(including degree-4 torus quartic for `|coord, R, r| ≤ 2^13`). -/
public theorem qcsg_surfEvalRaw_in_i64 {s : QcsgSurfModel} {x y z : Int}
    (hs : QcsgSurfOk s) (hx : qcsgInEvalBound x) (hy : qcsgInEvalBound y)
    (hz : qcsgInEvalBound z) :
    qcsgInI64Range (qcsgSurfEvalRaw s x y z) := by
  obtain ⟨hKind, _, _, _, _, _, hcx, hcy, hcz, _, _, _, hPl, hCy, hCo, hSp, hTo⟩ := hs
  unfold qcsgInEvalBound qcsgEvalBound qcsgSurfEvalRaw qcsgInI64Range at *
  let dx := x - s.cx; let dy := y - s.cy; let dz := z - s.cz
  have hdx : -16384 ≤ dx ∧ dx ≤ 16384 := by omega
  have hdy : -16384 ≤ dy ∧ dy ≤ 16384 := by omega
  have hdz : -16384 ≤ dz ∧ dz ≤ 16384 := by omega
  have hd2 := int_norm3_le hdx hdy hdz (by omega)
  by_cases hk0 : s.kind = qssiSurfPlane
  · simp only [hk0, ↓reduceIte]; obtain ⟨hax, hay, haz, _, hp1, _⟩ := hPl hk0
    unfold qcsgInPlaneAxisBound qcsgPlaneAxisBound qcsgInPlaneDBound qcsgPlaneDBound at *
    have := int_dot3_le hax hay haz hx hy hz (by omega); omega
  · simp only [hk0, ↓reduceIte]; by_cases hk1 : s.kind = qssiSurfCylinder
    · simp only [hk1, ↓reduceIte]; obtain ⟨hax, hay, haz, _, hp1l, hp1u, _⟩ := hCy hk1
      unfold qcsgInQuadAxisBound qcsgQuadAxisBound at *
      have hsa := int_norm3_le hax hay haz (by omega)
      have := int_sq_le (int_dot3_le hdx hdy hdz hax hay haz (by omega)) (by omega)
      have := int_sq_le (a := s.param1) (A := 8192) (by omega) (by omega)
      have := int_mul_abs_le (a := dx * dx + dy * dy + dz * dz) (b := s.ax * s.ax + s.ay * s.ay +
        s.az * s.az) (A := 3 * (16384 * 16384)) (B := 3072) (by omega) (by omega) (by omega)
      have := int_mul_abs_le (a := s.param1 * s.param1) (b := s.ax * s.ax + s.ay * s.ay +
        s.az * s.az) (A := 8192 * 8192) (B := 3072) (by omega) (by omega) (by omega)
      dsimp only [dx, dy, dz] at *; omega
    · simp only [hk1, ↓reduceIte]; by_cases hk2 : s.kind = qssiSurfCone
      · simp only [hk2, ↓reduceIte]; obtain ⟨hax, hay, haz, _, hp1l, hp1u, hp2l, hp2u⟩ := hCo hk2
        unfold qcsgInQuadAxisBound qcsgQuadAxisBound at *
        have hsa := int_norm3_le hax hay haz (by omega)
        have := int_sq_le (int_dot3_le hdx hdy hdz hax hay haz (by omega)) (by omega)
        have := int_sq_le (a := s.param1) (A := 32) (by omega) (by omega)
        have := int_sq_le (a := s.param2) (A := 32) (by omega) (by omega)
        have hds := int_mul_abs_le (a := dx * dx + dy * dy + dz * dz) (b := s.ax * s.ax +
          s.ay * s.ay + s.az * s.az) (A := 3 * (16384 * 16384)) (B := 3072)
          (by omega) (by omega) (by omega)
        have := int_mul_abs_le (a := s.param2 * s.param2) (A := 1024) (by omega) hds (by omega)
        have := int_mul_abs_le (a := s.param2 * s.param2 + s.param1 * s.param1)
          (b := (dx * s.ax + dy * s.ay + dz * s.az) * (dx * s.ax + dy * s.ay + dz * s.az))
          (A := 2048) (B := 1572864 * 1572864) (by omega) (by omega) (by omega)
        dsimp only [dx, dy, dz] at *; omega
      · simp only [hk2, ↓reduceIte]; by_cases hk3 : s.kind = qssiSurfSphere
        · simp only [hk3, ↓reduceIte]; obtain ⟨_, _, _, hp1l, hp1u, _⟩ := hSp hk3
          have := int_sq_le (a := s.param1) (A := 8192) (by omega) (by omega)
          dsimp only [dx, dy, dz] at *; omega
        · simp only [hk3, ↓reduceIte]
          have hk4 : s.kind = qssiSurfTorus := by
            unfold qssiSurfPlane qssiSurfCylinder qssiSurfCone qssiSurfSphere qssiSurfTorus at *
            omega
          obtain ⟨_, _, _, hunit, hp2l, hp2lt, hp1u⟩ := hTo hk4
          obtain ⟨ha1, ha2, ha3⟩ := int_unit_comp_le hunit
          have := int_sq_le (int_dot3_le hdx hdy hdz ha1 ha2 ha3 (by omega)) (by omega)
          have := int_sq_le (a := s.param1) (A := 8192) (by omega) (by omega)
          have := int_sq_le (a := s.param2) (A := 8192) (by omega) (by omega)
          have := int_sq_le (a := dx * dx + dy * dy + dz * dz + s.param1 * s.param1 -
            s.param2 * s.param2) (A := 1073741824) (by omega) (by omega)
          have := int_mul_abs_le (a := 4 * (s.param1 * s.param1))
            (b := dx * dx + dy * dy + dz * dz - (dx * s.ax + dy * s.ay + dz * s.az) *
              (dx * s.ax + dy * s.ay + dz * s.az))
            (A := 4 * (8192 * 8192)) (B := 3 * (49152 * 49152)) (by omega) (by omega) (by omega)
          dsimp only [dx, dy, dz] at *; omega
/-- Exact `i64` overflow-free bound for `qcsgEvalSurfGrad` outputs across all 5 surfaces. -/
public theorem qcsg_evalSurfGrad_in_i64 {s : QcsgSurfModel} {x y z : Int}
    (hs : QcsgSurfOk s) (hx : qcsgInEvalBound x) (hy : qcsgInEvalBound y)
    (hz : qcsgInEvalBound z) :
    let g := qcsgEvalSurfGrad s x y z
    qcsgInI64Range g.gx ∧ qcsgInI64Range g.gy ∧ qcsgInI64Range g.gz ∧ qcsgInI64Range g.sign := by
  obtain ⟨hKind, _, _, _, _, _, hcx, hcy, hcz, _, _, _, hPl, hCy, hCo, hSp, hTo⟩ := hs
  unfold qcsgInEvalBound qcsgEvalBound at *
  let dx := x - s.cx; let dy := y - s.cy; let dz := z - s.cz
  have hdx : -16384 ≤ dx ∧ dx ≤ 16384 := by omega
  have hdy : -16384 ≤ dy ∧ dy ≤ 16384 := by omega
  have hdz : -16384 ≤ dz ∧ dz ≤ 16384 := by omega
  have hd2 := int_norm3_le hdx hdy hdz (by omega)
  have hsgnB : qcsgInI64Range (qcsgEvalSurfSign s x y z) := by
    unfold qcsgEvalSurfSign qcsgIntSign qcsgInI64Range
    repeat (first | split | simp | omega)
  have hWrap : ∀ (gx0 gy0 gz0 : Int), (-2 ^ 60 ≤ gx0 ∧ gx0 ≤ 2 ^ 60) →
      (-2 ^ 60 ≤ gy0 ∧ gy0 ≤ 2 ^ 60) → (-2 ^ 60 ≤ gz0 ∧ gz0 ≤ 2 ^ 60) →
      let g : QcsgGradOutModel := if s.inward = 1 then
          { gx := -gx0, gy := -gy0, gz := -gz0, sign := qcsgEvalSurfSign s x y z }
        else { gx := gx0, gy := gy0, gz := gz0, sign := qcsgEvalSurfSign s x y z }
      qcsgInI64Range g.gx ∧ qcsgInI64Range g.gy ∧ qcsgInI64Range g.gz ∧ qcsgInI64Range g.sign := by
    intro gx0 gy0 gz0 h1 h2 h3; dsimp only; unfold qcsgInI64Range at *
    by_cases hi : s.inward = 1 <;> simp only [hi, ↓reduceIte] <;>
      exact ⟨by omega, by omega, by omega, hsgnB⟩
  unfold qcsgEvalSurfGrad; dsimp only
  by_cases hk0 : s.kind = qssiSurfPlane
  · simp only [hk0, ↓reduceIte]; obtain ⟨hax, hay, haz, _⟩ := hPl hk0
    unfold qcsgInPlaneAxisBound qcsgPlaneAxisBound at *
    exact hWrap _ _ _ (by omega) (by omega) (by omega)
  · simp only [hk0, ↓reduceIte]; by_cases hk1 : s.kind = qssiSurfCylinder
    · simp only [hk1, ↓reduceIte]; obtain ⟨hax, hay, haz, _⟩ := hCy hk1
      unfold qcsgInQuadAxisBound qcsgQuadAxisBound at *
      have hsa := int_norm3_le hax hay haz (by omega)
      have hdot := int_dot3_le hdx hdy hdz hax hay haz (by omega)
      have := int_mul_abs_le (a := s.ax * s.ax + s.ay * s.ay + s.az * s.az) (A := 3072)
        (by omega) hdx (by omega)
      have := int_mul_abs_le (a := s.ax * s.ax + s.ay * s.ay + s.az * s.az) (A := 3072)
        (by omega) hdy (by omega)
      have := int_mul_abs_le (a := s.ax * s.ax + s.ay * s.ay + s.az * s.az) (A := 3072)
        (by omega) hdz (by omega)
      have := int_mul_abs_le hdot hax (by omega); have := int_mul_abs_le hdot hay (by omega)
      have := int_mul_abs_le hdot haz (by omega); dsimp only [dx, dy, dz] at *
      exact hWrap _ _ _ (by omega) (by omega) (by omega)
    · simp only [hk1, ↓reduceIte]; by_cases hk2 : s.kind = qssiSurfCone
      · simp only [hk2, ↓reduceIte]; obtain ⟨hax, hay, haz, _, hp1l, hp1u, hp2l, hp2u⟩ := hCo hk2
        unfold qcsgInQuadAxisBound qcsgQuadAxisBound at *
        have hsa := int_norm3_le hax hay haz (by omega)
        have hdot := int_dot3_le hdx hdy hdz hax hay haz (by omega)
        have := int_sq_le (a := s.param1) (A := 32) (by omega) (by omega)
        have := int_sq_le (a := s.param2) (A := 32) (by omega) (by omega)
        have hksa := int_mul_abs_le (a := s.param2 * s.param2) (b := s.ax * s.ax + s.ay * s.ay +
          s.az * s.az) (A := 1024) (B := 3072) (by omega) (by omega) (by omega)
        have hkd := int_mul_abs_le (a := s.param2 * s.param2 + s.param1 * s.param1) (b := dx * s.ax
          + dy * s.ay + dz * s.az) (A := 2048) (B := 1572864) (by omega) (by omega) (by omega)
        have := int_mul_abs_le hksa hdx (by omega); have := int_mul_abs_le hksa hdy (by omega)
        have := int_mul_abs_le hksa hdz (by omega); have := int_mul_abs_le hkd hax (by omega)
        have := int_mul_abs_le hkd hay (by omega); have := int_mul_abs_le hkd haz (by omega)
        dsimp only [dx, dy, dz] at *; exact hWrap _ _ _ (by omega) (by omega) (by omega)
      · simp only [hk2, ↓reduceIte]; by_cases hk3 : s.kind = qssiSurfSphere
        · simp only [hk3, ↓reduceIte]; dsimp only [dx, dy, dz] at *
          exact hWrap _ _ _ (by omega) (by omega) (by omega)
        · simp only [hk3, ↓reduceIte]
          have hk4 : s.kind = qssiSurfTorus := by
            unfold qssiSurfPlane qssiSurfCylinder qssiSurfCone qssiSurfSphere qssiSurfTorus at *
            omega
          obtain ⟨hax, hay, haz, _, hp2l, hp2lt, hp1u⟩ := hTo hk4
          unfold qcsgInQuadAxisBound qcsgQuadAxisBound at *
          have hdot := int_dot3_le hdx hdy hdz hax hay haz (by omega)
          have := int_sq_le (a := s.param1) (A := 8192) (by omega) (by omega)
          have := int_sq_le (a := s.param2) (A := 8192) (by omega) (by omega)
          have hc0 : -(1073741824 : Int) ≤ dx * dx + dy * dy + dz * dz + s.param1 * s.param1 -
              s.param2 * s.param2 - 2 * (s.param1 * s.param1) ∧ dx * dx + dy * dy + dz * dz +
              s.param1 * s.param1 - s.param2 * s.param2 - 2 * (s.param1 * s.param1) ≤ 1073741824 :=
            by omega
          have hc1 := int_mul_abs_le (a := 2 * (s.param1 * s.param1)) (b := dx * s.ax + dy * s.ay +
            dz * s.az) (A := 2 * (8192 * 8192)) (B := 1572864) (by omega) (by omega) (by omega)
          have := int_mul_abs_le hc0 hdx (by omega); have := int_mul_abs_le hc0 hdy (by omega)
          have := int_mul_abs_le hc0 hdz (by omega); have := int_mul_abs_le hc1 hax (by omega)
          have := int_mul_abs_le hc1 hay (by omega); have := int_mul_abs_le hc1 haz (by omega)
          dsimp only [dx, dy, dz] at *; exact hWrap _ _ _ (by omega) (by omega) (by omega)
public theorem qcsg_sectorJet_cross_in_i64 {a b : QcsgSectorModel}
    (ha : qcsgSectorJetValid a) (hb : qcsgSectorJetValid b) :
    qcsgInI64Range (a.tx * b.ty - a.ty * b.tx) := by
  have := int_mul_abs_le ha.1 hb.2.1 (by decide)
  have := int_mul_abs_le ha.2.1 hb.1 (by decide)
  unfold qcsgInI64Range qcsgSectorBound at *; omega

/-! ## 2. Exact `CReal³` Analytic Surface Sign, Gradient, & Point-in-Solid Soundness -/
public theorem qcsg_surfEvalRealRaw_eq_ofRat (s : QcsgSurfModel) (x y z : Int) :
    qcsgSurfEvalRealRaw s (qcsgPtReal x y z) =
      CReal.ofRat ((qcsgSurfEvalRaw s x y z : Int) : Rat) := by
  unfold qcsgSurfEvalRealRaw qcsgSurfEvalRaw qcsgPtReal
  have h4 : CReal.ofRat (4 : Rat) = CReal.ofRat ((4 : Int) : Rat) := rfl
  by_cases h0 : s.kind = qssiSurfPlane
  · simp only [h0, ↓reduceIte, qc_ofInt_add, qc_ofInt_mul]
  · simp only [h0, ↓reduceIte]; by_cases h1 : s.kind = qssiSurfCylinder
    · simp only [h1, ↓reduceIte, qc_ofInt_add, qc_ofInt_sub, qc_ofInt_mul]
    · simp only [h1, ↓reduceIte]; by_cases h2 : s.kind = qssiSurfCone
      · simp only [h2, ↓reduceIte, qc_ofInt_add, qc_ofInt_sub, qc_ofInt_mul]
      · simp only [h2, ↓reduceIte]; by_cases h3 : s.kind = qssiSurfSphere
        · simp only [h3, ↓reduceIte, qc_ofInt_add, qc_ofInt_sub, qc_ofInt_mul]
        · simp only [h3, ↓reduceIte, h4, qc_ofInt_add, qc_ofInt_sub, qc_ofInt_mul]
/-- **Exact Analytic Surface Sign Soundness (`qcsg_eval_surf_sign_exact`).** -/
public theorem qcsg_eval_surf_sign_exact (s : QcsgSurfModel) (x y z : Int) :
    (qcsgEvalSurfSign s x y z = -1 ↔ qcsgSurfEvalReal s (qcsgPtReal x y z) < 0) ∧
    (qcsgEvalSurfSign s x y z = 0 ↔ qcsgSurfEvalReal s (qcsgPtReal x y z) = 0) ∧
    (qcsgEvalSurfSign s x y z = 1 ↔ (0 : CReal) < qcsgSurfEvalReal s (qcsgPtReal x y z)) := by
  unfold qcsgEvalSurfSign qcsgSurfEvalReal qcsgIntSign; rw [qcsg_surfEvalRealRaw_eq_ofRat]
  generalize qcsgSurfEvalRaw s x y z = v
  have hLt0 : CReal.ofRat (v : Rat) < 0 ↔ v < 0 := by rw [← qc_ofInt_zero, qc_ofInt_lt_iff]
  have hGt0 : (0 : CReal) < CReal.ofRat (v : Rat) ↔ 0 < v := by
    rw [← qc_ofInt_zero, qc_ofInt_lt_iff]
  have hEq0 : CReal.ofRat (v : Rat) = 0 ↔ v = 0 := by rw [← qc_ofInt_zero, qc_ofInt_eq_iff]
  by_cases hi : s.inward = 1
  · simp only [hi, ↓reduceIte]
    have h1 : -CReal.ofRat (v : Rat) < 0 ↔ 0 < v := by
      rw [← qc_ofInt_neg, ← qc_ofInt_zero, qc_ofInt_lt_iff]; omega
    have h2 : (0 : CReal) < -CReal.ofRat (v : Rat) ↔ v < 0 := by
      rw [← qc_ofInt_neg, ← qc_ofInt_zero, qc_ofInt_lt_iff]; omega
    have h3 : -CReal.ofRat (v : Rat) = 0 ↔ v = 0 := by
      rw [← qc_ofInt_neg, ← qc_ofInt_zero, qc_ofInt_eq_iff]; omega
    rw [h1, h2, h3]; by_cases hv1 : v < 0; · simp [hv1]; omega
    · by_cases hv2 : 0 < v <;> simp [hv1, hv2] <;> omega
  · simp only [hi, ↓reduceIte, hLt0, hGt0, hEq0]; by_cases hv1 : v < 0; · simp [hv1]; omega
    · by_cases hv2 : 0 < v <;> simp [hv1, hv2] <;> omega
/-- **Exact Analytic Surface Gradient Soundness (`qcsg_eval_surf_grad_exact`).** -/
public theorem qcsg_eval_surf_grad_exact (s : QcsgSurfModel) (x y z : Int) :
    let g := qcsgEvalSurfGrad s x y z; let gr := qcsgSurfGradReal s (qcsgPtReal x y z)
    CReal.ofRat (g.gx : Rat) = gr.1 ∧ CReal.ofRat (g.gy : Rat) = gr.2.1 ∧
    CReal.ofRat (g.gz : Rat) = gr.2.2 ∧ g.sign = qcsgEvalSurfSign s x y z := by
  unfold qcsgEvalSurfGrad qcsgSurfGradReal qcsgPtReal
  have h2 : CReal.ofRat (2 : Rat) = CReal.ofRat ((2 : Int) : Rat) := rfl
  have hGo : ∀ (a b c : Int) (ar br cr : CReal),
      CReal.ofRat (a : Rat) = ar → CReal.ofRat (b : Rat) = br → CReal.ofRat (c : Rat) = cr →
      let g : QcsgGradOutModel := if s.inward = 1 then
          { gx := -a, gy := -b, gz := -c, sign := qcsgEvalSurfSign s x y z }
        else { gx := a, gy := b, gz := c, sign := qcsgEvalSurfSign s x y z }
      let gr := if s.inward = 1 then (-ar, -br, -cr) else (ar, br, cr)
      CReal.ofRat (g.gx : Rat) = gr.1 ∧ CReal.ofRat (g.gy : Rat) = gr.2.1 ∧
      CReal.ofRat (g.gz : Rat) = gr.2.2 ∧ g.sign = qcsgEvalSurfSign s x y z := by
    intro a b c ar br cr ha hb hc; dsimp only
    by_cases hi : s.inward = 1 <;> simp only [hi, ↓reduceIte, qc_ofInt_neg, ha, hb, hc, and_self]
  dsimp only
  by_cases h0 : s.kind = qssiSurfPlane
  · simp only [h0, ↓reduceIte]; exact hGo _ _ _ _ _ _ rfl rfl rfl
  · simp only [h0, ↓reduceIte]; by_cases h1 : s.kind = qssiSurfCylinder
    · simp only [h1, ↓reduceIte]; exact hGo _ _ _ _ _ _ (by simp only [qc_ofInt_add, qc_ofInt_sub,
        qc_ofInt_mul]) (by simp only [qc_ofInt_add, qc_ofInt_sub, qc_ofInt_mul])
        (by simp only [qc_ofInt_add, qc_ofInt_sub, qc_ofInt_mul])
    · simp only [h1, ↓reduceIte]; by_cases h2k : s.kind = qssiSurfCone
      · simp only [h2k, ↓reduceIte]
        exact hGo _ _ _ _ _ _ (by simp only [qc_ofInt_add, qc_ofInt_sub, qc_ofInt_mul])
          (by simp only [qc_ofInt_add, qc_ofInt_sub, qc_ofInt_mul])
          (by simp only [qc_ofInt_add, qc_ofInt_sub, qc_ofInt_mul])
      · simp only [h2k, ↓reduceIte]; by_cases h3 : s.kind = qssiSurfSphere
        · simp only [h3, ↓reduceIte]; exact hGo _ _ _ _ _ _ (by simp only [qc_ofInt_sub])
            (by simp only [qc_ofInt_sub]) (by simp only [qc_ofInt_sub])
        · simp only [h3, ↓reduceIte, h2]; exact hGo _ _ _ _ _ _ (by simp only [qc_ofInt_add,
            qc_ofInt_sub, qc_ofInt_mul]) (by simp only [qc_ofInt_add, qc_ofInt_sub, qc_ofInt_mul])
            (by simp only [qc_ofInt_add, qc_ofInt_sub, qc_ofInt_mul])
private theorem qcsg_primSolidSign_exact (s : QcsgSurfModel) (x y z : Int) :
    (qcsgEvalPrimSolidSign s x y z = -1 ↔ qcsgPrimStrictInSet3 s (qcsgPtReal x y z)) ∧
    (qcsgEvalPrimSolidSign s x y z ≤ 0 ↔ qcsgPrimClosedSet3 s (qcsgPtReal x y z)) ∧
    (qcsgEvalPrimSolidSign s x y z = -1 ∨ qcsgEvalPrimSolidSign s x y z = 0 ∨
      qcsgEvalPrimSolidSign s x y z = 1) := by
  have hSg := qcsg_eval_surf_sign_exact s x y z
  have hSgTri : qcsgEvalSurfSign s x y z = -1 ∨ qcsgEvalSurfSign s x y z = 0 ∨
      qcsgEvalSurfSign s x y z = 1 := by
    unfold qcsgEvalSurfSign qcsgIntSign
    by_cases h1 : qcsgSurfEvalRaw s x y z < 0
    · simp only [h1, ↓reduceIte]; by_cases hi : s.inward = 1 <;> simp [hi]
    · simp only [h1, ↓reduceIte]; by_cases h2 : 0 < qcsgSurfEvalRaw s x y z
      · simp only [h2, ↓reduceIte]; by_cases hi : s.inward = 1 <;> simp [hi]
      · simp only [h2, ↓reduceIte]; by_cases hi : s.inward = 1 <;> simp [hi]
  have hLeIff : qcsgEvalSurfSign s x y z ≤ 0 ↔ qcsgSurfEvalReal s (qcsgPtReal x y z) ≤ 0 := by
    constructor
    · intro hle; rcases hSgTri with h | h | h
      · exact (hSg.1.mp h).1
      · rw [hSg.2.1.mp h]; exact CReal.le_refl 0
      · omega
    · intro hle; rcases hSgTri with h | h | h
      · omega
      · omega
      · exact absurd hle ((qc_lt_iff _ _).mp (hSg.2.2.mp h)).2
  unfold qcsgEvalPrimSolidSign qcsgPrimStrictInSet3 qcsgPrimClosedSet3
  by_cases hfl : s.flags = qcsgSurfFiniteSlabFlag
  · simp only [hfl, ↓reduceIte, forall_const]; unfold qcsgSurfSlabSign qcsgPtReal
    have hSaR : CReal.ofRat (s.ax : Rat) * CReal.ofRat (s.ax : Rat) +
        CReal.ofRat (s.ay : Rat) * CReal.ofRat (s.ay : Rat) +
        CReal.ofRat (s.az : Rat) * CReal.ofRat (s.az : Rat) =
        CReal.ofRat ((s.ax * s.ax + s.ay * s.ay + s.az * s.az : Int) : Rat) := by
      simp only [qc_ofInt_add, qc_ofInt_mul]
    have hDotR : (CReal.ofRat (x : Rat) - CReal.ofRat (s.cx : Rat)) * CReal.ofRat (s.ax : Rat) +
        (CReal.ofRat (y : Rat) - CReal.ofRat (s.cy : Rat)) * CReal.ofRat (s.ay : Rat) +
        (CReal.ofRat (z : Rat) - CReal.ofRat (s.cz : Rat)) * CReal.ofRat (s.az : Rat) =
        CReal.ofRat (((x - s.cx) * s.ax + (y - s.cy) * s.ay + (z - s.cz) * s.az : Int) : Rat) := by
      simp only [qc_ofInt_add, qc_ofInt_sub, qc_ofInt_mul]
    dsimp only; rw [hSaR, hDotR, ← qc_ofInt_mul, ← qc_ofInt_mul,
      qc_ofInt_lt_iff, qc_ofInt_lt_iff, qc_ofInt_le_iff, qc_ofInt_le_iff]
    let dot := (x - s.cx) * s.ax + (y - s.cy) * s.ay + (z - s.cz) * s.az
    let lo := s.zLo * (s.ax * s.ax + s.ay * s.ay + s.az * s.az)
    let hi := s.zHi * (s.ax * s.ax + s.ay * s.ay + s.az * s.az)
    by_cases hOut : dot < lo ∨ hi < dot
    · simp only [dot, lo, hi] at hOut; simp only [hOut, ↓reduceIte]
      have hC : qcsgCombineInterSign (qcsgEvalSurfSign s x y z) 1 = 1 := by
        unfold qcsgCombineInterSign; simp
      rw [hC]
      exact ⟨⟨fun h => by omega, fun ⟨_, h1, h2⟩ => by omega⟩,
        ⟨fun h => by omega, fun ⟨_, h1, h2⟩ => by omega⟩, Or.inr (Or.inr rfl)⟩
    · by_cases hOn : dot = lo ∨ dot = hi
      · simp only [dot, lo, hi] at hOut hOn; simp only [hOut, hOn, ↓reduceIte]
        rcases hSgTri with h | h | h
        · rw [h, show qcsgCombineInterSign (-1) 0 = 0 by decide]
          exact ⟨⟨by omega, fun ⟨_, _⟩ => by omega⟩, ⟨fun _ => ⟨hLeIff.mp (by omega), by omega,
            by omega⟩, fun _ => by decide⟩, Or.inr (Or.inl rfl)⟩
        · rw [h, show qcsgCombineInterSign 0 0 = 0 by decide]
          exact ⟨⟨by omega, fun ⟨_, _⟩ => by omega⟩, ⟨fun _ => ⟨hLeIff.mp (by omega), by omega,
            by omega⟩, fun _ => by decide⟩, Or.inr (Or.inl rfl)⟩
        · rw [h, show qcsgCombineInterSign 1 0 = 1 by decide]
          exact ⟨⟨by omega, fun ⟨_, _⟩ => by omega⟩, ⟨by omega, fun ⟨hle, _⟩ => by
            have := hLeIff.mpr hle; omega⟩, Or.inr (Or.inr rfl)⟩
      · simp only [dot, lo, hi] at hOut hOn; simp only [hOut, hOn, ↓reduceIte]
        rcases hSgTri with h | h | h
        · rw [h, show qcsgCombineInterSign (-1) (-1) = -1 by decide]
          exact ⟨⟨fun _ => ⟨hSg.1.mp h, by omega, by omega⟩, fun _ => rfl⟩,
            ⟨fun _ => ⟨hLeIff.mp (by omega), by omega, by omega⟩, fun _ => by decide⟩, Or.inl rfl⟩
        · rw [h, show qcsgCombineInterSign 0 (-1) = 0 by decide]
          exact ⟨⟨by omega, fun ⟨hs1, _⟩ => by have := hSg.1.mpr hs1; omega⟩, ⟨fun _ =>
            ⟨hLeIff.mp (by omega), by omega, by omega⟩, fun _ => by decide⟩, Or.inr (Or.inl rfl)⟩
        · rw [h, show qcsgCombineInterSign 1 (-1) = 1 by decide]
          exact ⟨⟨by omega, fun ⟨hs1, _⟩ => by have := hSg.1.mpr hs1; omega⟩, ⟨by omega,
            fun ⟨hle, _⟩ => by have := hLeIff.mpr hle; omega⟩, Or.inr (Or.inr rfl)⟩
  · simp only [hfl, ↓reduceIte, false_implies, and_true]; exact ⟨hSg.1, hLeIff, hSgTri⟩
public theorem qcsg_point_in_analytic_solid_exact (surfs : List QcsgSurfModel) (x y z : Int) :
    (qcsgPointInAnalyticSolid surfs x y z = -1 ↔
      ∀ s ∈ surfs, qcsgPrimStrictInSet3 s (qcsgPtReal x y z)) ∧
    (qcsgPointInAnalyticSolid surfs x y z ≤ 0 ↔
      ∀ s ∈ surfs, qcsgPrimClosedSet3 s (qcsgPtReal x y z)) := by
  have hFold : ∀ (l : List QcsgSurfModel) (acc : Int), (acc = -1 ∨ acc = 0 ∨ acc = 1) →
      let r := l.foldl (fun a s => qcsgCombineInterSign a (qcsgEvalPrimSolidSign s x y z)) acc
      (r = -1 ↔ acc = -1 ∧ ∀ s ∈ l, qcsgPrimStrictInSet3 s (qcsgPtReal x y z)) ∧
      (r ≤ 0 ↔ acc ≤ 0 ∧ ∀ s ∈ l, qcsgPrimClosedSet3 s (qcsgPtReal x y z)) := by
    intro l; induction l with
    | nil => intro acc _; dsimp only [List.foldl]
             exact ⟨⟨fun h => ⟨h, fun _ hm => by cases hm⟩, fun h => h.1⟩,
                    ⟨fun h => ⟨h, fun _ hm => by cases hm⟩, fun h => h.1⟩⟩
    | cons s rest ih =>
      intro acc hacc; dsimp only [List.foldl]; have hs := qcsg_primSolidSign_exact s x y z
      have hNT : qcsgCombineInterSign acc (qcsgEvalPrimSolidSign s x y z) = -1 ∨
          qcsgCombineInterSign acc (qcsgEvalPrimSolidSign s x y z) = 0 ∨
          qcsgCombineInterSign acc (qcsgEvalPrimSolidSign s x y z) = 1 := by
        unfold qcsgCombineInterSign
        split
        · exact Or.inr (Or.inr rfl)
        · split
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
      have hih := ih _ hNT
      have hC1 : qcsgCombineInterSign acc (qcsgEvalPrimSolidSign s x y z) = -1 ↔
          acc = -1 ∧ qcsgEvalPrimSolidSign s x y z = -1 := by
        unfold qcsgCombineInterSign
        rcases hacc with rfl | rfl | rfl <;> rcases hs.2.2 with h | h | h <;> simp [h]
      have hCLe : qcsgCombineInterSign acc (qcsgEvalPrimSolidSign s x y z) ≤ 0 ↔
          acc ≤ 0 ∧ qcsgEvalPrimSolidSign s x y z ≤ 0 := by
        unfold qcsgCombineInterSign
        rcases hacc with rfl | rfl | rfl <;> rcases hs.2.2 with h | h | h <;> simp [h]
      have hM : ∀ (P : QcsgSurfModel → Prop) (A : Prop),
          (A ∧ P s) ∧ (∀ t ∈ rest, P t) ↔ A ∧ ∀ t ∈ s :: rest, P t := fun _ _ =>
        ⟨fun ⟨⟨ha, hs1⟩, hr⟩ => ⟨ha, fun t ht => (List.mem_cons.mp ht).elim (· ▸ hs1) (hr t)⟩,
          fun ⟨ha, hall⟩ => ⟨⟨ha, hall s List.mem_cons_self⟩,
            fun t ht => hall t (List.mem_cons_of_mem _ ht)⟩⟩
      exact ⟨by rw [hih.1, hC1, hs.1]; exact hM (qcsgPrimStrictInSet3 · (qcsgPtReal x y z)) _,
        by rw [hih.2, hCLe, hs.2.1]; exact hM (qcsgPrimClosedSet3 · (qcsgPtReal x y z)) _⟩
  unfold qcsgPointInAnalyticSolid; have h := hFold surfs (-1) (Or.inl rfl)
  exact ⟨⟨fun hr => (h.1.mp hr).2, fun hall => h.1.mpr ⟨rfl, hall⟩⟩,
    ⟨fun hr => (h.2.mp hr).2, fun hall => h.2.mpr ⟨by omega, hall⟩⟩⟩

/-! ## 3. Exact `CReal³` SSI Pair Disjointness & Conic Zero-Locus Proofs -/
private theorem qc_cauchy_schwarz_3 (a1 a2 a3 b1 b2 b3 : CReal) :
    (a1 * b1 + a2 * b2 + a3 * b3) * (a1 * b1 + a2 * b2 + a3 * b3) ≤
      (a1 * a1 + a2 * a2 + a3 * a3) * (b1 * b1 + b2 * b2 + b3 * b3) := by
  have := qc_sq_nonneg (a2 * b3 - a3 * b2); have := qc_sq_nonneg (a3 * b1 - a1 * b3)
  have := qc_sq_nonneg (a1 * b2 - a2 * b1); grind
private theorem qc_proj_perp_norm (dx dy dz ux uy uz : CReal) :
    let u2 := ux * ux + uy * uy + uz * uz; let dot := dx * ux + dy * uy + dz * uz
    let vx := u2 * dx - dot * ux; let vy := u2 * dy - dot * uy; let vz := u2 * dz - dot * uz
    vx * vx + vy * vy + vz * vz = u2 * ((dx * dx + dy * dy + dz * dz) * u2 - dot * dot) := by
  dsimp only; grind
private theorem qc_proj_perp_dot_orth (px py pz dx dy dz ux uy uz : CReal)
    (hpu : px * ux + py * uy + pz * uz = 0) :
    let u2 := ux * ux + uy * uy + uz * uz; let dot := dx * ux + dy * uy + dz * uz
    px * (u2 * dx - dot * ux) + py * (u2 * dy - dot * uy) + pz * (u2 * dz - dot * uz) =
      u2 * (px * dx + py * dy + pz * dz) := by
  dsimp only; grind
private theorem qc_le_of_sq_le {x r : CReal} (hr : (0 : CReal) ≤ r) (hsq : x * x ≤ r * r) :
    x ≤ r := by
  apply Classical.byContradiction; intro hgt
  have := qc_mul_pos (by grind : (0 : CReal) < x - r) (by grind : (0 : CReal) < x + r); grind
private theorem qc_tri_sq_bound {d2 r1 r2 : CReal} {a1 a2 a3 b1 b2 b3 : CReal}
    (ha : a1 * a1 + a2 * a2 + a3 * a3 ≤ r1 * r1) (hr1 : (0 : CReal) ≤ r1)
    (hb : b1 * b1 + b2 * b2 + b3 * b3 ≤ r2 * r2) (hr2 : (0 : CReal) ≤ r2)
    (hd : d2 = (a1 + b1) * (a1 + b1) + (a2 + b2) * (a2 + b2) + (a3 + b3) * (a3 + b3)) :
    d2 ≤ (r1 + r2) * (r1 + r2) := by
  have hcs := qc_cauchy_schwarz_3 a1 a2 a3 b1 b2 b3
  have ha0 : (0 : CReal) ≤ a1 * a1 + a2 * a2 + a3 * a3 := by
    have := qc_sq_nonneg a1; have := qc_sq_nonneg a2; have := qc_sq_nonneg a3; grind
  have h1 := CReal.mul_le_mul_of_nonneg_left hb ha0
  have h2 := CReal.mul_le_mul_of_nonneg_right ha (qc_sq_nonneg r2)
  have hProd : (a1 * b1 + a2 * b2 + a3 * b3) * (a1 * b1 + a2 * b2 + a3 * b3) ≤
      (r1 * r2) * (r1 * r2) := by
    have ht := CReal.le_trans hcs (CReal.le_trans h1 h2)
    have heq : r1 * r1 * (r2 * r2) = (r1 * r2) * (r1 * r2) := by grind
    rwa [heq] at ht
  have := qc_le_of_sq_le (qc_mul_nonneg hr1 hr2) hProd; grind
private theorem qc_rev_tri_sq_lt {r1 r2 : CReal} {a1 a2 a3 b1 b2 b3 : CReal}
    (hr2 : (0 : CReal) < r2) (hdif : (0 : CReal) < r1 - r2)
    (hw : (a1 - b1) * (a1 - b1) + (a2 - b2) * (a2 - b2) + (a3 - b3) * (a3 - b3) <
      (r1 - r2) * (r1 - r2))
    (hb : b1 * b1 + b2 * b2 + b3 * b3 ≤ r2 * r2) :
    a1 * a1 + a2 * a2 + a3 * a3 < r1 * r1 := by
  have hcs := qc_cauchy_schwarz_3 (a1 - b1) (a2 - b2) (a3 - b3) b1 b2 b3
  have hW0 :
      (0 : CReal) ≤ (a1 - b1) * (a1 - b1) + (a2 - b2) * (a2 - b2) + (a3 - b3) * (a3 - b3) := by
    have := qc_sq_nonneg (a1 - b1); have := qc_sq_nonneg (a2 - b2)
    have := qc_sq_nonneg (a3 - b3); grind
  have hP1 := CReal.mul_le_mul_of_nonneg_left hb hW0
  have hP2 : ((a1 - b1) * (a1 - b1) + (a2 - b2) * (a2 - b2) + (a3 - b3) * (a3 - b3)) * (r2 * r2) <
      (r1 - r2) * (r1 - r2) * (r2 * r2) := by
    rw [CReal.mul_comm _ (r2 * r2), CReal.mul_comm ((r1 - r2) * _) _]
    exact qc_mul_lt_of_pos_left hw (qc_mul_pos hr2 hr2)
  have hDotLt : (a1 - b1) * b1 + (a2 - b2) * b2 + (a3 - b3) * b3 < (r1 - r2) * r2 := by
    apply Classical.byContradiction; intro hge
    have hp0 : (0 : CReal) ≤ (r1 - r2) * r2 := qc_mul_nonneg hdif.1 hr2.1
    have hle : (r1 - r2) * r2 ≤ (a1 - b1) * b1 + (a2 - b2) * b2 + (a3 - b3) * b3 := by grind
    have hGe2 := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hle hp0)
      (CReal.mul_le_mul_of_nonneg_right hle (CReal.le_trans hp0 hle))
    have h12 := CReal.le_trans hcs hP1
    have heq : (r1 - r2) * (r1 - r2) * (r2 * r2) = ((r1 - r2) * r2) * ((r1 - r2) * r2) := by grind
    rw [heq] at hP2; grind
  grind
private theorem qc_torus_sphere_shell {s : QcsgSurfModel} (hs : QcsgSurfOk s)
    (ht : s.kind = qssiSurfTorus) {p : Pt3} (hon : qcsgSurfZeroSet3 s p) :
    let dx := p.1 - CReal.ofRat (s.cx : Rat); let dy := p.2.1 - CReal.ofRat (s.cy : Rat)
    let dz := p.2.2 - CReal.ofRat (s.cz : Rat); let d2 := dx * dx + dy * dy + dz * dz
    let rMaj := CReal.ofRat (s.param1 : Rat); let rMin := CReal.ofRat (s.param2 : Rat)
    let dot := dx * CReal.ofRat (s.ax : Rat) + dy * CReal.ofRat (s.ay : Rat) +
      dz * CReal.ofRat (s.az : Rat)
    (rMaj - rMin) * (rMaj - rMin) ≤ d2 ∧ d2 ≤ (rMaj + rMin) * (rMaj + rMin) ∧
    dot * dot ≤ rMin * rMin := by
  obtain ⟨_, _, _, hunit, hp2l, hp2lt, _⟩ := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ht
  unfold qcsgSurfZeroSet3 qcsgSurfEvalRealRaw at hon
  simp only [ht, show qssiSurfTorus ≠ qssiSurfPlane by decide,
    show qssiSurfTorus ≠ qssiSurfCylinder by decide, show qssiSurfTorus ≠ qssiSurfCone by decide,
    show qssiSurfTorus ≠ qssiSurfSphere by decide, ↓reduceIte] at hon
  have h4 : CReal.ofRat (4 : Rat) = (4 : CReal) := rfl; rw [h4] at hon
  have hUnitR : CReal.ofRat (s.ax : Rat) * CReal.ofRat (s.ax : Rat) +
      CReal.ofRat (s.ay : Rat) * CReal.ofRat (s.ay : Rat) +
      CReal.ofRat (s.az : Rat) * CReal.ofRat (s.az : Rat) = 1 := by
    have h1 : CReal.ofRat ((s.ax * s.ax + s.ay * s.ay + s.az * s.az : Int) : Rat) =
        CReal.ofRat ((1 : Int) : Rat) := by rw [hunit]
    simp only [qc_ofInt_add, qc_ofInt_mul] at h1; exact h1
  let dx := p.1 - CReal.ofRat (s.cx : Rat); let dy := p.2.1 - CReal.ofRat (s.cy : Rat)
  let dz := p.2.2 - CReal.ofRat (s.cz : Rat); let d2 := dx * dx + dy * dy + dz * dz
  let rMaj := CReal.ofRat (s.param1 : Rat); let rMin := CReal.ofRat (s.param2 : Rat)
  let dot := dx * CReal.ofRat (s.ax : Rat) + dy * CReal.ofRat (s.ay : Rat) +
    dz * CReal.ofRat (s.az : Rat)
  change (d2 + rMaj * rMaj - rMin * rMin) * (d2 + rMaj * rMaj - rMin * rMin) -
      4 * (rMaj * rMaj) * (d2 - dot * dot) = 0 at hon
  have hDot2Le : dot * dot ≤ d2 := by
    have hcs := qc_cauchy_schwarz_3 dx dy dz
      (CReal.ofRat (s.ax : Rat)) (CReal.ofRat (s.ay : Rat)) (CReal.ofRat (s.az : Rat))
    rw [hUnitR, CReal.mul_one] at hcs; exact hcs
  have hProd : (d2 - (rMaj - rMin) * (rMaj - rMin)) * (d2 - (rMaj + rMin) * (rMaj + rMin)) ≤ 0 := by
    have := qc_mul_nonneg (by have := qc_sq_nonneg rMaj; grind : (0 : CReal) ≤ 4 * (rMaj * rMaj))
      (qc_sq_nonneg dot); grind
  have hrPos : (0 : CReal) < rMin := by rw [← qc_ofInt_zero, qc_ofInt_lt_iff]; omega
  have hRPos : (0 : CReal) < rMaj := by rw [← qc_ofInt_zero, qc_ofInt_lt_iff]; omega
  have := qc_mul_pos (by grind : (0 : CReal) < 4) (qc_mul_pos hRPos hrPos)
  refine ⟨?_, ?_, ?_⟩
  · apply Classical.byContradiction; intro hlt
    have := qc_mul_pos (by grind : (0 : CReal) < (rMaj - rMin) * (rMaj - rMin) - d2)
      (by grind : (0 : CReal) < (rMaj + rMin) * (rMaj + rMin) - d2); grind
  · apply Classical.byContradiction; intro hgt
    have := qc_mul_pos (by grind : (0 : CReal) < d2 - (rMaj - rMin) * (rMaj - rMin))
      (by grind : (0 : CReal) < d2 - (rMaj + rMin) * (rMaj + rMin)); grind
  · have := qc_sq_nonneg (d2 - dot * dot - rMaj * rMaj); have := qc_mul_pos hRPos hRPos
    apply Classical.byContradiction; intro hgt
    have := qc_mul_pos (by grind : (0 : CReal) < dot * dot - rMin * rMin)
      (by grind : (0 : CReal) < dot * dot - rMin * rMin + 2 * (d2 - dot * dot + rMaj * rMaj))
    grind
private theorem int_cross_zero_collinear {a1 a2 a3 b1 b2 b3 : Int}
    (hc : (a2 * b3 - a3 * b2) * (a2 * b3 - a3 * b2) +
          (a3 * b1 - a1 * b3) * (a3 * b1 - a1 * b3) +
          (a1 * b2 - a2 * b1) * (a1 * b2 - a2 * b1) = 0) :
    a2 * b3 = a3 * b2 ∧ a3 * b1 = a1 * b3 ∧ a1 * b2 = a2 * b1 := by
  have := int_sq_nonneg (a2 * b3 - a3 * b2); have := int_sq_nonneg (a3 * b1 - a1 * b3)
  have := int_sq_nonneg (a1 * b2 - a2 * b1); refine ⟨?_, ?_, ?_⟩
  · rcases Int.mul_eq_zero.mp (show (a2 * b3 - a3 * b2) * (a2 * b3 - a3 * b2) = 0 by omega) with
      h | h <;> omega
  · rcases Int.mul_eq_zero.mp (show (a3 * b1 - a1 * b3) * (a3 * b1 - a1 * b3) = 0 by omega) with
      h | h <;> omega
  · rcases Int.mul_eq_zero.mp (show (a1 * b2 - a2 * b1) * (a1 * b2 - a2 * b1) = 0 by omega) with
      h | h <;> omega
private theorem qc_proj_perp_diff_norm (d1x d1y d1z d2x d2y d2z ux uy uz : CReal) :
    let u2 := ux * ux + uy * uy + uz * uz
    let v1x := u2 * d1x - (d1x * ux + d1y * uy + d1z * uz) * ux
    let v1y := u2 * d1y - (d1x * ux + d1y * uy + d1z * uz) * uy
    let v1z := u2 * d1z - (d1x * ux + d1y * uy + d1z * uz) * uz
    let v2x := u2 * d2x - (d2x * ux + d2y * uy + d2z * uz) * ux
    let v2y := u2 * d2y - (d2x * ux + d2y * uy + d2z * uz) * uy
    let v2z := u2 * d2z - (d2x * ux + d2y * uy + d2z * uz) * uz
    (v1x - v2x) * (v1x - v2x) + (v1y - v2y) * (v1y - v2y) + (v1z - v2z) * (v1z - v2z) =
      u2 * (((d1x - d2x) * (d1x - d2x) + (d1y - d2y) * (d1y - d2y) +
          (d1z - d2z) * (d1z - d2z)) * u2 -
        ((d1x - d2x) * ux + (d1y - d2y) * uy + (d1z - d2z) * uz) *
        ((d1x - d2x) * ux + (d1y - d2y) * uy + (d1z - d2z) * uz)) := by
  dsimp only; have h := qc_proj_perp_norm (d1x - d2x) (d1y - d2y) (d1z - d2z) ux uy uz
  dsimp only at h; rw [← h]; grind
private theorem int_collinear_unit_proj {a1 a2 a3 b1 b2 b3 : Int}
    (hu : b1 * b1 + b2 * b2 + b3 * b3 = 1)
    (hpar : a1 * a1 + a2 * a2 + a3 * a3 =
      (a1 * b1 + a2 * b2 + a3 * b3) * (a1 * b1 + a2 * b2 + a3 * b3)) :
    a1 = (a1 * b1 + a2 * b2 + a3 * b3) * b1 ∧ a2 = (a1 * b1 + a2 * b2 + a3 * b3) * b2 ∧
    a3 = (a1 * b1 + a2 * b2 + a3 * b3) * b3 := by
  have hc : (a2 * b3 - a3 * b2) * (a2 * b3 - a3 * b2) +
      (a3 * b1 - a1 * b3) * (a3 * b1 - a1 * b3) +
      (a1 * b2 - a2 * b1) * (a1 * b2 - a2 * b1) = 0 := by
    have hid : (a1 * a1 + a2 * a2 + a3 * a3) * (b1 * b1 + b2 * b2 + b3 * b3) -
        (a1 * b1 + a2 * b2 + a3 * b3) * (a1 * b1 + a2 * b2 + a3 * b3) =
        (a2 * b3 - a3 * b2) * (a2 * b3 - a3 * b2) +
        (a3 * b1 - a1 * b3) * (a3 * b1 - a1 * b3) +
        (a1 * b2 - a2 * b1) * (a1 * b2 - a2 * b1) := by grind
    rw [hu, hpar] at hid; omega
  obtain ⟨h1, h2, h3⟩ := int_cross_zero_collinear hc; exact ⟨by grind, by grind, by grind⟩
private theorem qc_cyl_cyl_parallel_bounds
    (u1x u1y u1z u2x u2y u2z d1x d1y d1z d2x d2y d2z r1 r2 : CReal)
    (hr1 : (0 : CReal) < r1) (hr2 : (0 : CReal) < r2)
    (hu1 : (0 : CReal) < u1x * u1x + u1y * u1y + u1z * u1z)
    (hu2 : (0 : CReal) < u2x * u2x + u2y * u2y + u2z * u2z)
    (hc1 : u1y * u2z = u1z * u2y) (hc2 : u1z * u2x = u1x * u2z) (hc3 : u1x * u2y = u1y * u2x)
    (hon1 : (d1x * d1x + d1y * d1y + d1z * d1z) * (u1x * u1x + u1y * u1y + u1z * u1z) -
      (d1x * u1x + d1y * u1y + d1z * u1z) * (d1x * u1x + d1y * u1y + d1z * u1z) -
      r1 * r1 * (u1x * u1x + u1y * u1y + u1z * u1z) = 0)
    (hon2 : (d2x * d2x + d2y * d2y + d2z * d2z) * (u2x * u2x + u2y * u2y + u2z * u2z) -
      (d2x * u2x + d2y * u2y + d2z * u2z) * (d2x * u2x + d2y * u2y + d2z * u2z) -
      r2 * r2 * (u2x * u2x + u2y * u2y + u2z * u2z) = 0) :
    let u1Sq := u1x * u1x + u1y * u1y + u1z * u1z
    let r2n := ((d1x - d2x) * (d1x - d2x) + (d1y - d2y) * (d1y - d2y) +
      (d1z - d2z) * (d1z - d2z)) * u1Sq -
      ((d1x - d2x) * u1x + (d1y - d2y) * u1y + (d1z - d2z) * u1z) *
      ((d1x - d2x) * u1x + (d1y - d2y) * u1y + (d1z - d2z) * u1z)
    (r1 - r2) * (r1 - r2) * u1Sq ≤ r2n ∧ r2n ≤ (r1 + r2) * (r1 + r2) * u1Sq := by
  dsimp only; generalize hu1D : u1x * u1x + u1y * u1y + u1z * u1z = u1Sq at hu1 hon1 ⊢
  generalize hu2D : u2x * u2x + u2y * u2y + u2z * u2z = u2Sq at hu2 hon2
  generalize hdot1D : d1x * u1x + d1y * u1y + d1z * u1z = dot1 at hon1
  generalize hdot2u1 : d2x * u1x + d2y * u1y + d2z * u1z = dot21
  have hv1N : (u1Sq * d1x - dot1 * u1x) * (u1Sq * d1x - dot1 * u1x) +
      (u1Sq * d1y - dot1 * u1y) * (u1Sq * d1y - dot1 * u1y) +
      (u1Sq * d1z - dot1 * u1z) * (u1Sq * d1z - dot1 * u1z) = (r1 * u1Sq) * (r1 * u1Sq) := by
    have h := qc_proj_perp_norm d1x d1y d1z u1x u1y u1z
    dsimp only at h; rw [hu1D, hdot1D] at h; rw [h]; grind
  have hCol : u2Sq * ((d2x * d2x + d2y * d2y + d2z * d2z) * u1Sq - dot21 * dot21) =
      u1Sq * ((d2x * d2x + d2y * d2y + d2z * d2z) * u2Sq -
        (d2x * u2x + d2y * u2y + d2z * u2z) * (d2x * u2x + d2y * u2y + d2z * u2z)) := by
    rw [← hu1D, ← hu2D, ← hdot2u1]; grind
  have hv2N : (u1Sq * d2x - dot21 * u1x) * (u1Sq * d2x - dot21 * u1x) +
      (u1Sq * d2y - dot21 * u1y) * (u1Sq * d2y - dot21 * u1y) +
      (u1Sq * d2z - dot21 * u1z) * (u1Sq * d2z - dot21 * u1z) = (r2 * u1Sq) * (r2 * u1Sq) := by
    have h := qc_proj_perp_norm d2x d2y d2z u1x u1y u1z; dsimp only at h; rw [hu1D, hdot2u1] at h
    have hSub : u2Sq * (((d2x * d2x + d2y * d2y + d2z * d2z) * u1Sq - dot21 * dot21) -
        r2 * r2 * u1Sq) = 0 := by grind
    have h0 := (CReal.mul_eq_zero_iff.mp hSub).resolve_left hu2.2.symm; rw [h]; grind
  have hwN := qc_proj_perp_diff_norm d1x d1y d1z d2x d2y d2z u1x u1y u1z
  dsimp only at hwN; rw [hu1D, hdot1D, hdot2u1] at hwN
  generalize hv1x : u1Sq * d1x - dot1 * u1x = v1x at hv1N hwN
  generalize hv1y : u1Sq * d1y - dot1 * u1y = v1y at hv1N hwN
  generalize hv1z : u1Sq * d1z - dot1 * u1z = v1z at hv1N hwN
  generalize hv2x : u1Sq * d2x - dot21 * u1x = v2x at hv2N hwN
  generalize hv2y : u1Sq * d2y - dot21 * u1y = v2y at hv2N hwN
  generalize hv2z : u1Sq * d2z - dot21 * u1z = v2z at hv2N hwN
  have hUp := qc_tri_sq_bound (d2 := (v1x - v2x) * (v1x - v2x) + (v1y - v2y) * (v1y - v2y) +
      (v1z - v2z) * (v1z - v2z)) (r1 := r1 * u1Sq) (r2 := r2 * u1Sq)
    (a1 := v1x) (a2 := v1y) (a3 := v1z) (b1 := -v2x) (b2 := -v2y) (b3 := -v2z)
    (by rw [hv1N]; exact CReal.le_refl _) (qc_mul_nonneg hr1.1 hu1.1) (by grind)
    (qc_mul_nonneg hr2.1 hu1.1) (by grind)
  have hLo : (r1 * u1Sq - r2 * u1Sq) * (r1 * u1Sq - r2 * u1Sq) ≤
      (v1x - v2x) * (v1x - v2x) + (v1y - v2y) * (v1y - v2y) + (v1z - v2z) * (v1z - v2z) := by
    have hcs := qc_cauchy_schwarz_3 v1x v1y v1z v2x v2y v2z; rw [hv1N, hv2N] at hcs
    have := qc_le_of_sq_le (qc_mul_nonneg (qc_mul_nonneg hr1.1 hu1.1) (qc_mul_nonneg hr2.1 hu1.1))
      (by grind : (v1x * v2x + v1y * v2y + v1z * v2z) * (v1x * v2x + v1y * v2y + v1z * v2z) ≤
        ((r1 * u1Sq) * (r2 * u1Sq)) * ((r1 * u1Sq) * (r2 * u1Sq)))
    grind
  rw [hwN] at hUp hLo; let r2n := ((d1x - d2x) * (d1x - d2x) + (d1y - d2y) * (d1y - d2y) +
    (d1z - d2z) * (d1z - d2z)) * u1Sq - ((d1x - d2x) * u1x + (d1y - d2y) * u1y +
    (d1z - d2z) * u1z) * ((d1x - d2x) * u1x + (d1y - d2y) * u1y + (d1z - d2z) * u1z)
  refine ⟨Classical.byContradiction fun hlt => ?_, Classical.byContradiction fun hgt => ?_⟩
  · have := qc_mul_lt_of_pos_left (by grind : r2n < (r1 - r2) * (r1 - r2) * u1Sq) hu1; grind
  · have := qc_mul_lt_of_pos_left (by grind : (r1 + r2) * (r1 + r2) * u1Sq < r2n) hu1; grind
private theorem qc_cyl_cyl_skew_bound
    (u1x u1y u1z u2x u2y u2z d1x d1y d1z d2x d2y d2z r1 r2 : CReal)
    (hr1 : (0 : CReal) < r1) (hr2 : (0 : CReal) < r2)
    (hu1 : (0 : CReal) < u1x * u1x + u1y * u1y + u1z * u1z)
    (hu2 : (0 : CReal) < u2x * u2x + u2y * u2y + u2z * u2z)
    (hon1 : (d1x * d1x + d1y * d1y + d1z * d1z) * (u1x * u1x + u1y * u1y + u1z * u1z) -
      (d1x * u1x + d1y * u1y + d1z * u1z) * (d1x * u1x + d1y * u1y + d1z * u1z) -
      r1 * r1 * (u1x * u1x + u1y * u1y + u1z * u1z) = 0)
    (hon2 : (d2x * d2x + d2y * d2y + d2z * d2z) * (u2x * u2x + u2y * u2y + u2z * u2z) -
      (d2x * u2x + d2y * u2y + d2z * u2z) * (d2x * u2x + d2y * u2y + d2z * u2z) -
      r2 * r2 * (u2x * u2x + u2y * u2y + u2z * u2z) = 0) :
    let crx := u1y * u2z - u1z * u2y; let cry := u1z * u2x - u1x * u2z
    let crz := u1x * u2y - u1y * u2x; let cr2 := crx * crx + cry * cry + crz * crz
    let sk := (d1x - d2x) * crx + (d1y - d2y) * cry + (d1z - d2z) * crz
    sk * sk ≤ (r1 + r2) * (r1 + r2) * cr2 := by
  dsimp only
  have h1 : ∀ (ux uy uz dx dy dz r crx cry crz : CReal), (0 : CReal) < ux * ux + uy * uy + uz * uz →
      crx * ux + cry * uy + crz * uz = 0 →
      (dx * dx + dy * dy + dz * dz) * (ux * ux + uy * uy + uz * uz) -
        (dx * ux + dy * uy + dz * uz) * (dx * ux + dy * uy + dz * uz) -
        r * r * (ux * ux + uy * uy + uz * uz) = 0 →
      (dx * crx + dy * cry + dz * crz) * (dx * crx + dy * cry + dz * crz) ≤
        r * r * (crx * crx + cry * cry + crz * crz) := by
    intro ux uy uz dx dy dz r crx cry crz hu horth hon
    generalize huD : ux * ux + uy * uy + uz * uz = uSq at hu hon
    generalize hdotD : dx * ux + dy * uy + dz * uz = dot at hon
    have hcs := qc_cauchy_schwarz_3 crx cry crz (uSq * dx - dot * ux)
      (uSq * dy - dot * uy) (uSq * dz - dot * uz)
    have hN := qc_proj_perp_norm dx dy dz ux uy uz; dsimp only at hN; rw [huD, hdotD] at hN
    have hD := qc_proj_perp_dot_orth crx cry crz dx dy dz ux uy uz horth
    dsimp only at hD; rw [huD, hdotD] at hD; rw [hN, hD] at hcs
    have hOn' : (dx * dx + dy * dy + dz * dz) * uSq - dot * dot = r * r * uSq := by grind
    rw [hOn'] at hcs; apply Classical.byContradiction; intro hgt
    have := qc_mul_lt_of_pos_left (by grind : r * r * (crx * crx + cry * cry + crz * crz) <
      (dx * crx + dy * cry + dz * crz) * (dx * crx + dy * cry + dz * crz)) (qc_mul_pos hu hu)
    grind
  have hs1 := h1 u1x u1y u1z d1x d1y d1z r1 (u1y * u2z - u1z * u2y) (u1z * u2x - u1x * u2z)
    (u1x * u2y - u1y * u2x) hu1 (by grind) hon1
  have hs2 := h1 u2x u2y u2z d2x d2y d2z r2 (u1y * u2z - u1z * u2y) (u1z * u2x - u1x * u2z)
    (u1x * u2y - u1y * u2x) hu2 (by grind) hon2
  generalize hcrx : u1y * u2z - u1z * u2y = crx at hs1 hs2 ⊢
  generalize hcry : u1z * u2x - u1x * u2z = cry at hs1 hs2 ⊢
  generalize hcrz : u1x * u2y - u1y * u2x = crz at hs1 hs2 ⊢
  generalize hcr2 : crx * crx + cry * cry + crz * crz = cr2 at hs1 hs2 ⊢
  generalize hs1D : d1x * crx + d1y * cry + d1z * crz = s1 at hs1
  generalize hs2D : d2x * crx + d2y * cry + d2z * crz = s2 at hs2
  have hSkEq : (d1x - d2x) * crx + (d1y - d2y) * cry + (d1z - d2z) * crz = s1 - s2 := by
    rw [← hs1D, ← hs2D]; grind
  rw [hSkEq]; have hSqN := qc_sq_nonneg (r2 * s1 + r1 * s2)
  have ht1 := qc_mul_nonneg (qc_mul_nonneg hr2.1 (by grind : (0 : CReal) ≤ r1 + r2))
    (by grind : (0 : CReal) ≤ r1 * r1 * cr2 - s1 * s1)
  have ht2 := qc_mul_nonneg (qc_mul_nonneg hr1.1 (by grind : (0 : CReal) ≤ r1 + r2))
    (by grind : (0 : CReal) ≤ r2 * r2 * cr2 - s2 * s2)
  apply Classical.byContradiction; intro hgt
  have := qc_mul_lt_of_pos_left (by grind : (r1 + r2) * (r1 + r2) * cr2 < (s1 - s2) * (s1 - s2))
    (qc_mul_pos hr1 hr2)
  grind
private theorem qc_plane_sphere_id (nx ny nz e1x e1y e1z e2x e2y e2z hR t R X Y : CReal)
    (he1n : nx * e1x + ny * e1y + nz * e1z = 0)
    (he2n : nx * e2x + ny * e2y + nz * e2z = 0)
    (he12 : e1x * e2x + e1y * e2y + e1z * e2z = 0)
    (he1u : e1x * e1x + e1y * e1y + e1z * e1z = 1)
    (he2u : e2x * e2x + e2y * e2y + e2z * e2z = 1)
    (ht : (nx * nx + ny * ny + nz * nz) * t = hR) :
    let n2 := nx * nx + ny * ny + nz * nz; let vx := -(t * nx) + X * e1x + Y * e2x
    let vy := -(t * ny) + X * e1y + Y * e2y; let vz := -(t * nz) + X * e1z + Y * e2z
    n2 * (vx * vx + vy * vy + vz * vz - R * R) =
      n2 * X * X + 0 * X * Y + n2 * Y * Y + 0 * X + 0 * Y + -(R * R * n2 - hR * hR) := by
  dsimp only; grind
private theorem qc_plane_cyl_id (nx ny nz ux uy uz e1x e1y e1z e2x e2y e2z t R X Y : CReal)
    (he12 : e1x * e2x + e1y * e2y + e1z * e2z = 0)
    (he1u : e1x * e1x + e1y * e1y + e1z * e1z = 1)
    (he2u : e2x * e2x + e2y * e2y + e2z * e2z = 1)
    (he1ax : ux * e1x + uy * e1y + uz * e1z = 0)
    (he2ax : (ux * e2x + uy * e2y + uz * e2z) * (ux * e2x + uy * e2y + uz * e2z) *
      (nx * nx + ny * ny + nz * nz) =
      (nx * nx + ny * ny + nz * nz) * (ux * ux + uy * uy + uz * uz) -
      (nx * ux + ny * uy + nz * uz) * (nx * ux + ny * uy + nz * uz)) :
    let n2 := nx * nx + ny * ny + nz * nz; let u2 := ux * ux + uy * uy + uz * uz
    let nu := nx * ux + ny * uy + nz * uz
    let vx := -(t * ux) + X * e1x + Y * e2x; let vy := -(t * uy) + X * e1y + Y * e2y
    let vz := -(t * uz) + X * e1z + Y * e2z
    n2 * ((vx * vx + vy * vy + vz * vz) * u2 - (vx * ux + vy * uy + vz * uz) *
      (vx * ux + vy * uy + vz * uz) - R * R * u2) =
      n2 * u2 * X * X + 0 * X * Y + nu * nu * Y * Y + 0 * X + 0 * Y + -(R * R * (n2 * u2)) := by
  dsimp only; grind
private theorem qc_plane_cone_id (nx ny nz ux uy uz kn kd hR t X Y : CReal)
    (ht : (nx * nx + ny * ny + nz * nz) * t = hR) :
    let n2 := nx * nx + ny * ny + nz * nz; let u2 := ux * ux + uy * uy + uz * uz
    let nu := nx * ux + ny * uy + nz * uz; let m := n2 * u2 - nu * nu
    let kn2 := kn * kn; let kd2 := kd * kd
    let e1x := ny * uz - nz * uy; let e1y := nz * ux - nx * uz; let e1z := nx * uy - ny * ux
    let e2x := nu * nx - n2 * ux; let e2y := nu * ny - n2 * uy; let e2z := nu * nz - n2 * uz
    let vx := t * (-nx + X * e1x + Y * e2x); let vy := t * (-ny + X * e1y + Y * e2y)
    let vz := t * (-nz + X * e1z + Y * e2z); let cC0 := (kd2 + kn2) * (nu * nu) - kn2 * (n2 * u2)
    n2 * n2 * (kd2 * ((vx * vx + vy * vy + vz * vz) * u2) -
      (kd2 + kn2) * ((vx * ux + vy * uy + vz * uz) * (vx * ux + vy * uy + vz * uz))) =
      hR * hR * (kd2 * u2 * m * X * X + 0 * X * Y + m * cC0 * Y * Y + 0 * X +
        -(2 * (kd2 + kn2) * nu * m) * Y + (kd2 * (u2 * n2) - (kd2 + kn2) * (nu * nu))) := by
  dsimp only; let n2 := nx * nx + ny * ny + nz * nz; let u2 := ux * ux + uy * uy + uz * uz
  let nu := nx * ux + ny * uy + nz * uz; let m := n2 * u2 - nu * nu
  let wx := -nx + X * (ny * uz - nz * uy) + Y * (nu * nx - n2 * ux)
  let wy := -ny + X * (nz * ux - nx * uz) + Y * (nu * ny - n2 * uy)
  let wz := -nz + X * (nx * uy - ny * ux) + Y * (nu * nz - n2 * uz)
  have hNorm : wx * wx + wy * wy + wz * wz = n2 + m * X * X + n2 * m * Y * Y := by
    dsimp only [wx, wy, wz, m, n2, u2, nu]; grind
  have hDot : wx * ux + wy * uy + wz * uz = -nu - m * Y := by
    dsimp only [wx, wy, wz, m, n2, u2, nu]; grind
  have hFactorN : (t * wx) * (t * wx) + (t * wy) * (t * wy) + (t * wz) * (t * wz) =
      t * t * (n2 + m * X * X + n2 * m * Y * Y) := by rw [← hNorm]; grind
  have hFactorD : (t * wx) * ux + (t * wy) * uy + (t * wz) * uz = t * (-nu - m * Y) := by
    rw [← hDot]; grind
  change n2 * n2 * (kd * kd * (((t * wx) * (t * wx) + (t * wy) * (t * wy) +
      (t * wz) * (t * wz)) * u2) - (kd * kd + kn * kn) *
      (((t * wx) * ux + (t * wy) * uy + (t * wz) * uz) *
        ((t * wx) * ux + (t * wy) * uy + (t * wz) * uz))) = _
  rw [hFactorN, hFactorD]
  dsimp only [n2, u2, nu, m]; generalize nx * nx + ny * ny + nz * nz = n2g at ht ⊢
  generalize ux * ux + uy * uy + uz * uz = u2g; generalize nx * ux + ny * uy + nz * uz = nug; grind
private theorem qc_plane_quadric_empty_disjoint {pl q : QcsgSurfModel}
    (hpl : QcsgSurfOk pl) (hq : QcsgSurfOk q) (hpk : pl.kind = qssiSurfPlane)
    (hemp : (qcsgClassifyPlaneQuadric pl q).ssiKind = qcsgSsiEmpty) :
    SetDisjoint3 (qcsgSurfZeroSet3 pl) (qcsgSurfZeroSet3 q) := by
  intro p hpA hpB; unfold qcsgSurfZeroSet3 qcsgSurfEvalRealRaw at hpA hpB
  simp only [hpk, ↓reduceIte] at hpA
  have hNa2Pos : 0 < pl.ax * pl.ax + pl.ay * pl.ay + pl.az * pl.az :=
    int_sum3_sq_pos (hpl.2.2.2.2.2.2.2.2.2.2.2.2.1 hpk).2.2.2.1
  let pax := crI pl.ax; let pay := crI pl.ay; let paz := crI pl.az
  let na2R := pax * pax + pay * pay + paz * paz
  have hNa2R : na2R = crI (pl.ax * pl.ax + pl.ay * pl.ay + pl.az * pl.az) := by
    simp only [na2R, pax, pay, paz, crI, qc_ofInt_add, qc_ofInt_mul]
  unfold qcsgClassifyPlaneQuadric at hemp; dsimp only at hemp
  by_cases hqk0 : q.kind = qssiSurfPlane
  · simp only [hqk0, ↓reduceIte] at hemp hpB; split at hemp
    · simp [qcsgSsiLine, qcsgSsiEmpty] at hemp
    · rename_i hcr0
      obtain ⟨hc1, hc2, hc3⟩ := int_cross_zero_collinear (Classical.byContradiction hcr0)
      split at hemp
      · simp [qcsgSsiCoincident, qcsgSsiEmpty] at hemp
      · rename_i hgapNe
        have hGap0 : crI (q.param1 * (pl.ax * pl.ax + pl.ay * pl.ay + pl.az * pl.az) -
            pl.param1 * (pl.ax * q.ax + pl.ay * q.ay + pl.az * q.az)) = 0 := by
          have rx : na2R * crI q.ax = crI (pl.ax * q.ax + pl.ay * q.ay + pl.az * q.az) * pax := by
            rw [hNa2R, ← qc_ofInt_mul, ← qc_ofInt_mul]; exact congrArg crI (by grind)
          have ry : na2R * crI q.ay = crI (pl.ax * q.ax + pl.ay * q.ay + pl.az * q.az) * pay := by
            rw [hNa2R, ← qc_ofInt_mul, ← qc_ofInt_mul]; exact congrArg crI (by grind)
          have rz : na2R * crI q.az = crI (pl.ax * q.ax + pl.ay * q.ay + pl.az * q.az) * paz := by
            rw [hNa2R, ← qc_ofInt_mul, ← qc_ofInt_mul]; exact congrArg crI (by grind)
          simp only [crI, qc_ofInt_sub, qc_ofInt_mul]
          dsimp only [crI] at hNa2R; rw [← hNa2R]; grind
        rw [← qc_ofInt_zero, qc_ofInt_eq_iff] at hGap0; exact hgapNe hGap0
  · simp only [hqk0, ↓reduceIte] at hemp hpB; by_cases hqk1 : q.kind = qssiSurfCylinder
    · simp only [hqk1, ↓reduceIte] at hemp hpB; split at hemp
      · rename_i hnu0; split at hemp
        · rename_i hgapLt; let ux := crI q.ax; let uy := crI q.ay; let uz := crI q.az
          let u2R := ux * ux + uy * uy + uz * uz
          let dx := p.1 - crI q.cx; let dy := p.2.1 - crI q.cy; let dz := p.2.2 - crI q.cz
          let dot := dx * ux + dy * uy + dz * uz
          have hNuR : pax * ux + pay * uy + paz * uz = 0 := by
            have : crI (pl.ax * q.ax + pl.ay * q.ay + pl.az * q.az) = 0 := by rw [hnu0]; rfl
            simp only [crI, qc_ofInt_add, qc_ofInt_mul] at this; exact this
          have hCS := qc_cauchy_schwarz_3 pax pay paz (u2R * dx - dot * ux)
            (u2R * dy - dot * uy) (u2R * dz - dot * uz)
          have hPN := qc_proj_perp_norm dx dy dz ux uy uz
          have hPD := qc_proj_perp_dot_orth pax pay paz dx dy dz ux uy uz hNuR
          dsimp only at hPN hPD; rw [hPN, hPD] at hCS
          have hu2RPos : (0 : CReal) < u2R :=
            crI_sum3_pos (hq.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hqk1).2.2.2.1
          have hOnC : (dx * dx + dy * dy + dz * dz) * u2R - dot * dot =
              crI q.param1 * crI q.param1 * u2R := by grind
          have hH : pax * dx + pay * dy + paz * dz =
              -(pax * crI q.cx + pay * crI q.cy + paz * crI q.cz + crI pl.param1) := by grind
          rw [hOnC, hH] at hCS; have hlt := (qc_ofInt_lt_iff _ 0).mpr hgapLt
          simp only [qc_ofInt_zero, qc_ofInt_sub, qc_ofInt_add, qc_ofInt_mul] at hlt
          have hMul := qc_mul_lt_of_pos_left hlt (qc_mul_pos hu2RPos hu2RPos)
          rw [CReal.mul_zero] at hMul; grind
        · split at hemp <;> simp [qcsgSsiTangentLine, qcsgSsiLine, qcsgSsiEmpty] at hemp
      · dsimp only at hemp
        split at hemp <;> simp [qcsgSsiConicCircle, qcsgSsiConicEllipse, qcsgSsiEmpty] at hemp
    · simp only [hqk1, ↓reduceIte] at hemp hpB; by_cases hqk2 : q.kind = qssiSurfCone
      · simp only [hqk2, ↓reduceIte] at hemp; repeat (first | split at hemp | dsimp only at hemp |
          simp [qcsgSsiTangentPt, qcsgSsiTangentLine, qcsgSsiLine, qcsgSsiConicCircle,
            qcsgSsiConicEllipse, qcsgSsiConicParabola, qcsgSsiConicHyperbola, qcsgSsiEmpty] at hemp)
      · simp only [hqk2, ↓reduceIte] at hemp hpB; by_cases hqk3 : q.kind = qssiSurfSphere
        · simp only [hqk3, ↓reduceIte] at hemp hpB; split at hemp
          · rename_i hgapLt
            have hCS := qc_cauchy_schwarz_3 pax pay paz
              (p.1 - crI q.cx) (p.2.1 - crI q.cy) (p.2.2 - crI q.cz)
            have hR2 : (p.1 - crI q.cx) * (p.1 - crI q.cx) + (p.2.1 - crI q.cy) * (p.2.1 - crI q.cy)
                + (p.2.2 - crI q.cz) * (p.2.2 - crI q.cz) = crI q.param1 * crI q.param1 := by grind
            have hH : pax * (p.1 - crI q.cx) + pay * (p.2.1 - crI q.cy) + paz * (p.2.2 - crI q.cz) =
                -(pax * crI q.cx + pay * crI q.cy + paz * crI q.cz + crI pl.param1) := by grind
            rw [hR2, hH] at hCS; have hlt := (qc_ofInt_lt_iff _ 0).mpr hgapLt
            simp only [qc_ofInt_zero, qc_ofInt_sub, qc_ofInt_add, qc_ofInt_mul] at hlt; grind
          · split at hemp <;> simp [qcsgSsiTangentPt, qcsgSsiConicCircle, qcsgSsiEmpty] at hemp
        · simp only [hqk3, ↓reduceIte] at hemp hpB
          have hqk4 : q.kind = qssiSurfTorus := by
            have := hq.1; unfold qssiSurfPlane qssiSurfCylinder qssiSurfCone qssiSurfSphere
              qssiSurfTorus at *; omega
          have hSh := qc_torus_sphere_shell hq hqk4 (by
            unfold qcsgSurfZeroSet3 qcsgSurfEvalRealRaw
            simp only [hqk0, hqk1, hqk2, hqk3, ↓reduceIte]; exact hpB)
          split at hemp
          · rename_i hCond; rcases hCond with hGapLt | ⟨hPar, hSlabLt⟩
            · have hCS := qc_cauchy_schwarz_3 pax pay paz
                (p.1 - crI q.cx) (p.2.1 - crI q.cy) (p.2.2 - crI q.cz)
              have hNaN : (0 : CReal) ≤ na2R := by
                have := qc_sq_nonneg pax; have := qc_sq_nonneg pay; have := qc_sq_nonneg paz; grind
              have hLe := CReal.mul_le_mul_of_nonneg_left hSh.2.1 hNaN
              have hH : pax * (p.1 - crI q.cx) + pay * (p.2.1 - crI q.cy) + paz * (p.2.2 - crI q.cz)
                  = -(pax * crI q.cx + pay * crI q.cy + paz * crI q.cz + crI pl.param1) := by grind
              rw [hH] at hCS; have hlt := (qc_ofInt_lt_iff _ 0).mpr hGapLt
              simp only [qc_ofInt_zero, qc_ofInt_sub, qc_ofInt_add, qc_ofInt_mul] at hlt; grind
            · obtain ⟨hPx, hPy, hPz⟩ := int_collinear_unit_proj
                (hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hqk4).2.2.2.1 hPar
              let naR := crI (pl.ax * q.ax + pl.ay * q.ay + pl.az * q.az)
              have rx : pax = naR * crI q.ax := by
                simp only [pax, naR, crI, ← qc_ofInt_mul]; exact congrArg crI hPx
              have ry : pay = naR * crI q.ay := by
                simp only [pay, naR, crI, ← qc_ofInt_mul]; exact congrArg crI hPy
              have rz : paz = naR * crI q.az := by
                simp only [paz, naR, crI, ← qc_ofInt_mul]; exact congrArg crI hPz
              have hNaEq : na2R = naR * naR := by
                rw [hNa2R, hPar]; simp only [naR, crI, qc_ofInt_mul]
              have hSL := CReal.mul_le_mul_of_nonneg_left hSh.2.2 (qc_sq_nonneg naR)
              let pDot := (p.1 - crI q.cx) * crI q.ax + (p.2.1 - crI q.cy) * crI q.ay +
                (p.2.2 - crI q.cz) * crI q.az
              have hH : -(pax * crI q.cx + pay * crI q.cy + paz * crI q.cz + crI pl.param1) =
                  naR * pDot := by
                have h0 : pax * (p.1 - crI q.cx) + pay * (p.2.1 - crI q.cy) +
                    paz * (p.2.2 - crI q.cz) =
                    -(pax * crI q.cx + pay * crI q.cy + paz * crI q.cz + crI pl.param1) := by grind
                rw [← h0, rx, ry, rz]; grind
              have hlt := (qc_ofInt_lt_iff _ 0).mpr hSlabLt
              simp only [qc_ofInt_zero, qc_ofInt_sub, qc_ofInt_add, qc_ofInt_mul] at hlt
              have hSqEq : (pax * crI q.cx + pay * crI q.cy + paz * crI q.cz + crI pl.param1) *
                  (pax * crI q.cx + pay * crI q.cy + paz * crI q.cz + crI pl.param1) =
                  (naR * naR) * (pDot * pDot) := by
                have hNeg : ∀ a b : CReal, -a = b → a * a = b * b := fun a b hab => by grind
                rw [hNeg _ _ hH]; grind
              have hNa2Def : pax * pax + pay * pay + paz * paz = naR * naR := hNaEq
              rw [hNa2Def, hSqEq] at hlt; grind
          · split at hemp <;> simp [qcsgSsiQuarticSpace, qcsgSsiEmpty] at hemp
private theorem qc_cyl_cyl_empty_disjoint {p1 p2 : QcsgSurfModel} {origA origB : Nat}
    (h1 : QcsgSurfOk p1) (h2 : QcsgSurfOk p2)
    (hc1 : p1.kind = qssiSurfCylinder) (hc2 : p2.kind = qssiSurfCylinder)
    (hemp : (qcsgClassifyCurvedPair p1 p2 origA origB).ssiKind = qcsgSsiEmpty) :
    SetDisjoint3 (qcsgSurfZeroSet3 p1) (qcsgSurfZeroSet3 p2) := by
  intro p hp1 hp2; unfold qcsgClassifyCurvedPair at hemp; dsimp only at hemp
  simp only [hc1, hc2, and_self, ↓reduceIte] at hemp
  unfold qcsgSurfZeroSet3 qcsgSurfEvalRealRaw at hp1 hp2
  have hne0 : qssiSurfCylinder ≠ qssiSurfPlane := by decide
  simp only [hc1, hc2, hne0, ↓reduceIte] at hp1 hp2
  let u1x := crI p1.ax; let u1y := crI p1.ay; let u1z := crI p1.az
  let u2x := crI p2.ax; let u2y := crI p2.ay; let u2z := crI p2.az
  let d1x := p.1 - crI p1.cx; let d1y := p.2.1 - crI p1.cy; let d1z := p.2.2 - crI p1.cz
  let d2x := p.1 - crI p2.cx; let d2y := p.2.1 - crI p2.cy; let d2z := p.2.2 - crI p2.cz
  let r1 := crI p1.param1; let r2 := crI p2.param1
  have hr1Pos : (0 : CReal) < r1 :=
    crI_pos (by have := (h1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hc1).2.2.2.2.1; omega)
  have hr2Pos : (0 : CReal) < r2 :=
    crI_pos (by have := (h2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hc2).2.2.2.2.1; omega)
  have hu1Pos := crI_sum3_pos (h1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hc1).2.2.2.1
  have hu2Pos := crI_sum3_pos (h2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hc2).2.2.2.1
  have hDX : d1x - d2x = crI p2.cx - crI p1.cx := by grind
  have hDY : d1y - d2y = crI p2.cy - crI p1.cy := by grind
  have hDZ : d1z - d2z = crI p2.cz - crI p1.cz := by grind
  split at hemp
  · rename_i hcr0; obtain ⟨hcr1, hcr2, hcr3⟩ := int_cross_zero_collinear hcr0
    have hCR1 : u1y * u2z = u1z * u2y := by
      simpa only [u1y, u2z, u1z, u2y, crI, qc_ofInt_mul] using congrArg crI hcr1
    have hCR2 : u1z * u2x = u1x * u2z := by
      simpa only [u1z, u2x, u1x, u2z, crI, qc_ofInt_mul] using congrArg crI hcr2
    have hCR3 : u1x * u2y = u1y * u2x := by
      simpa only [u1x, u2y, u1y, u2x, crI, qc_ofInt_mul] using congrArg crI hcr3
    have ⟨hLo, hUp⟩ := qc_cyl_cyl_parallel_bounds u1x u1y u1z u2x u2y u2z
      d1x d1y d1z d2x d2y d2z r1 r2 hr1Pos hr2Pos hu1Pos hu2Pos hCR1 hCR2 hCR3 hp1 hp2
    rw [hDX, hDY, hDZ] at hLo hUp
    split at hemp
    · simp [qcsgSsiCoincident, qcsgSsiEmpty] at hemp
    · split at hemp
      · rename_i hOut; rcases hOut with hGt | hLt
        · have h := (qc_ofInt_lt_iff _ _).mpr hGt
          simp only [qc_ofInt_add, qc_ofInt_sub, qc_ofInt_mul] at h; grind
        · have h := (qc_ofInt_lt_iff _ _).mpr hLt
          simp only [qc_ofInt_add, qc_ofInt_sub, qc_ofInt_mul] at h; grind
      · split at hemp <;> simp [qcsgSsiTangentLine, qcsgSsiLine, qcsgSsiEmpty] at hemp
  · split at hemp
    · rename_i hSkGt
      have hSkB := qc_cyl_cyl_skew_bound u1x u1y u1z u2x u2y u2z
        d1x d1y d1z d2x d2y d2z r1 r2 hr1Pos hr2Pos hu1Pos hu2Pos hp1 hp2
      dsimp only at hSkB; rw [hDX, hDY, hDZ] at hSkB; have hSkGtR := (qc_ofInt_lt_iff _ _).mpr hSkGt
      simp only [qc_ofInt_add, qc_ofInt_sub, qc_ofInt_mul] at hSkGtR; grind
    · split at hemp <;> simp [qcsgSsiTangentPt, qcsgSsiQuarticSpace, qcsgSsiEmpty] at hemp
private theorem qc_cyl_sph_empty_disjoint {p1 p2 : QcsgSurfModel} {origA origB : Nat}
    (h1 : QcsgSurfOk p1) (h2 : QcsgSurfOk p2)
    (hc1 : p1.kind = qssiSurfCylinder) (hs2 : p2.kind = qssiSurfSphere)
    (hemp : (qcsgClassifyCurvedPair p1 p2 origA origB).ssiKind = qcsgSsiEmpty) :
    SetDisjoint3 (qcsgSurfZeroSet3 p1) (qcsgSurfZeroSet3 p2) := by
  intro p hp1 hp2; unfold qcsgClassifyCurvedPair at hemp; dsimp only at hemp
  simp only [hc1, hs2, show qssiSurfSphere ≠ qssiSurfCylinder by decide, and_false, and_self,
    ↓reduceIte] at hemp
  unfold qcsgSurfZeroSet3 qcsgSurfEvalRealRaw at hp1 hp2
  simp only [hc1, hs2, show qssiSurfCylinder ≠ qssiSurfPlane by decide,
    show qssiSurfSphere ≠ qssiSurfPlane by decide, show qssiSurfSphere ≠ qssiSurfCylinder by decide,
    show qssiSurfSphere ≠ qssiSurfCone by decide, ↓reduceIte] at hp1 hp2
  let ux := crI p1.ax; let uy := crI p1.ay; let uz := crI p1.az
  let u2 := ux * ux + uy * uy + uz * uz; let r1 := crI p1.param1; let r2 := crI p2.param1
  let d1x := p.1 - crI p1.cx; let d1y := p.2.1 - crI p1.cy; let d1z := p.2.2 - crI p1.cz
  let d2x := p.1 - crI p2.cx; let d2y := p.2.1 - crI p2.cy; let d2z := p.2.2 - crI p2.cz
  have hr1Pos : (0 : CReal) < r1 :=
    crI_pos (by have := (h1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hc1).2.2.2.2.1; omega)
  have hr2Pos : (0 : CReal) < r2 :=
    crI_pos (by have := (h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hs2).2.2.2.1; omega)
  have hu2Pos : (0 : CReal) < u2 := crI_sum3_pos (h1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hc1).2.2.2.1
  let v1x := u2 * d1x - (d1x * ux + d1y * uy + d1z * uz) * ux
  let v1y := u2 * d1y - (d1x * ux + d1y * uy + d1z * uz) * uy
  let v1z := u2 * d1z - (d1x * ux + d1y * uy + d1z * uz) * uz
  let v2x := u2 * d2x - (d2x * ux + d2y * uy + d2z * uz) * ux
  let v2y := u2 * d2y - (d2x * ux + d2y * uy + d2z * uz) * uy
  let v2z := u2 * d2z - (d2x * ux + d2y * uy + d2z * uz) * uz
  have hN1 := qc_proj_perp_norm d1x d1y d1z ux uy uz; dsimp only at hN1
  have hN2 := qc_proj_perp_norm d2x d2y d2z ux uy uz; dsimp only at hN2
  have hv1Sq : v1x * v1x + v1y * v1y + v1z * v1z = (r1 * u2) * (r1 * u2) := by rw [hN1]; grind
  have hv2SqLe : v2x * v2x + v2y * v2y + v2z * v2z ≤ (r2 * u2) * (r2 * u2) := by
    have hD2Eq : d2x * d2x + d2y * d2y + d2z * d2z = r2 * r2 := by grind
    rw [hN2, hD2Eq]
    have := qc_mul_nonneg hu2Pos.1 (qc_sq_nonneg (d2x * ux + d2y * uy + d2z * uz)); grind
  have hwEq := qc_proj_perp_diff_norm d1x d1y d1z d2x d2y d2z ux uy uz; dsimp only at hwEq
  have hDSubX : d1x - d2x = CReal.ofRat (p2.cx : Rat) - CReal.ofRat (p1.cx : Rat) := by grind
  have hDSubY : d1y - d2y = CReal.ofRat (p2.cy : Rat) - CReal.ofRat (p1.cy : Rat) := by grind
  have hDSubZ : d1z - d2z = CReal.ofRat (p2.cz : Rat) - CReal.ofRat (p1.cz : Rat) := by grind
  rw [hDSubX, hDSubY, hDSubZ] at hwEq
  split at hemp
  · rename_i hOut; rcases hOut with hGt | ⟨hRlt, hLt⟩
    · have := qc_tri_sq_bound (d2 := (v1x - v2x) * (v1x - v2x) + (v1y - v2y) * (v1y - v2y) +
          (v1z - v2z) * (v1z - v2z)) (r1 := r1 * u2) (r2 := r2 * u2)
        (a1 := v1x) (a2 := v1y) (a3 := v1z) (b1 := -v2x) (b2 := -v2y) (b3 := -v2z)
        (by grind) (qc_mul_nonneg hr1Pos.1 hu2Pos.1) (by grind)
        (qc_mul_nonneg hr2Pos.1 hu2Pos.1) (by grind)
      have h := (qc_ofInt_lt_iff _ _).mpr hGt
      simp only [qc_ofInt_add, qc_ofInt_sub, qc_ofInt_mul] at h
      have := qc_mul_lt_of_pos_left h hu2Pos; grind
    · have h := (qc_ofInt_lt_iff _ _).mpr hLt
      simp only [qc_ofInt_add, qc_ofInt_sub, qc_ofInt_mul] at h
      have hR := (qc_ofInt_lt_iff _ _).mpr hRlt; have hm := qc_mul_lt_of_pos_left h hu2Pos
      have := qc_rev_tri_sq_lt (r1 := r1 * u2) (r2 := r2 * u2) (a1 := v1x) (a2 := v1y) (a3 := v1z)
        (b1 := v2x) (b2 := v2y) (b3 := v2z) (qc_mul_pos hr2Pos hu2Pos)
        (by have := qc_mul_pos (by grind : (0 : CReal) < r1 - r2) hu2Pos; grind)
        (by grind) hv2SqLe
      grind
  · split at hemp
    · simp [qcsgSsiTangentPt, qcsgSsiEmpty] at hemp
    · split at hemp <;> simp [qcsgSsiConicCircle, qcsgSsiQuarticSpace, qcsgSsiEmpty] at hemp
private theorem qc_sph_tor_empty_disjoint {p1 p2 : QcsgSurfModel} {origA origB : Nat}
    (h1 : QcsgSurfOk p1) (h2 : QcsgSurfOk p2) (hle : p1.kind ≤ p2.kind)
    (hp1k : p1.kind = qssiSurfSphere ∨ p1.kind = qssiSurfTorus)
    (hemp : (qcsgClassifyCurvedPair p1 p2 origA origB).ssiKind = qcsgSsiEmpty) :
    SetDisjoint3 (qcsgSurfZeroSet3 p1) (qcsgSurfZeroSet3 p2) := by
  intro p hp1 hp2; unfold qcsgClassifyCurvedPair at hemp; dsimp only at hemp
  let d1x := p.1 - CReal.ofRat (p1.cx : Rat); let d1y := p.2.1 - CReal.ofRat (p1.cy : Rat)
  let d1z := p.2.2 - CReal.ofRat (p1.cz : Rat)
  let d2x := p.1 - CReal.ofRat (p2.cx : Rat); let d2y := p.2.1 - CReal.ofRat (p2.cy : Rat)
  let d2z := p.2.2 - CReal.ofRat (p2.cz : Rat)
  let d2R := (d1x - d2x) * (d1x - d2x) + (d1y - d2y) * (d1y - d2y) + (d1z - d2z) * (d1z - d2z)
  have hd2Eq : d2R = (CReal.ofRat (p2.cx : Rat) - CReal.ofRat (p1.cx : Rat)) *
      (CReal.ofRat (p2.cx : Rat) - CReal.ofRat (p1.cx : Rat)) +
      (CReal.ofRat (p2.cy : Rat) - CReal.ofRat (p1.cy : Rat)) *
      (CReal.ofRat (p2.cy : Rat) - CReal.ofRat (p1.cy : Rat)) +
      (CReal.ofRat (p2.cz : Rat) - CReal.ofRat (p1.cz : Rat)) *
      (CReal.ofRat (p2.cz : Rat) - CReal.ofRat (p1.cz : Rat)) := by grind
  rcases hp1k with hs1 | ht1
  · have h2k : p2.kind = qssiSurfSphere ∨ p2.kind = qssiSurfTorus := by
      have := h2.1; unfold qssiSurfSphere qssiSurfTorus at *; omega
    rcases h2k with hs2 | ht2
    · simp only [hs1, hs2, show qssiSurfSphere ≠ qssiSurfCylinder by decide, false_and, and_self,
        ↓reduceIte] at hemp
      unfold qcsgSurfZeroSet3 qcsgSurfEvalRealRaw at hp1 hp2
      simp only [hs1, hs2, show qssiSurfSphere ≠ qssiSurfPlane by decide,
        show qssiSurfSphere ≠ qssiSurfCylinder by decide,
        show qssiSurfSphere ≠ qssiSurfCone by decide, ↓reduceIte] at hp1 hp2
      let r1 := CReal.ofRat (p1.param1 : Rat); let r2 := CReal.ofRat (p2.param1 : Rat)
      have hr1Pos : (0 : CReal) < r1 :=
        crI_pos (by have := (h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hs1).2.2.2.1; omega)
      have hr2Pos : (0 : CReal) < r2 :=
        crI_pos (by have := (h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hs2).2.2.2.1; omega)
      have hCS := qc_cauchy_schwarz_3 d1x d1y d1z d2x d2y d2z
      have h4r := qc_mul_pos (by grind : (0 : CReal) < 4) (qc_mul_pos hr1Pos hr2Pos)
      have hProd : (d2R - (r1 + r2) * (r1 + r2)) * (d2R - (r1 - r2) * (r1 - r2)) ≤ 0 := by
        have hId : (d2R - (r1 + r2) * (r1 + r2)) * (d2R - (r1 - r2) * (r1 - r2)) =
            4 * ((d1x * d2x + d1y * d2y + d1z * d2z) * (d1x * d2x + d1y * d2y + d1z * d2z) -
              (r1 * r1) * (r2 * r2)) := by grind
        have hEq1 : d1x * d1x + d1y * d1y + d1z * d1z = r1 * r1 := by grind
        have hEq2 : d2x * d2x + d2y * d2y + d2z * d2z = r2 * r2 := by grind
        rw [hEq1, hEq2] at hCS; grind
      split at hemp
      · simp [qcsgSsiCoincident, qcsgSsiEmpty] at hemp
      · split at hemp
        · rename_i hOut; rcases hOut with hGt | hLt
          · have h := (qc_ofInt_lt_iff _ _).mpr hGt
            simp only [qc_ofInt_add, qc_ofInt_sub, qc_ofInt_mul] at h; rw [← hd2Eq] at h
            have := qc_mul_pos (by grind : (0 : CReal) < d2R - (r1 + r2) * (r1 + r2))
              (by grind : (0 : CReal) < d2R - (r1 - r2) * (r1 - r2)); grind
          · have h := (qc_ofInt_lt_iff _ _).mpr hLt
            simp only [qc_ofInt_add, qc_ofInt_sub, qc_ofInt_mul] at h; rw [← hd2Eq] at h
            have := qc_mul_pos (by grind : (0 : CReal) < (r1 + r2) * (r1 + r2) - d2R)
              (by grind : (0 : CReal) < (r1 - r2) * (r1 - r2) - d2R); grind
        · split at hemp <;> simp [qcsgSsiTangentPt, qcsgSsiConicCircle, qcsgSsiEmpty] at hemp
    · simp only [hs1, ht2, show qssiSurfSphere ≠ qssiSurfCylinder by decide,
        show qssiSurfTorus ≠ qssiSurfSphere by decide, and_false, false_and, and_self,
        ↓reduceIte] at hemp
      have hSh := qc_torus_sphere_shell h2 ht2 hp2
      unfold qcsgSurfZeroSet3 qcsgSurfEvalRealRaw at hp1
      simp only [hs1, show qssiSurfSphere ≠ qssiSurfPlane by decide,
        show qssiSurfSphere ≠ qssiSurfCylinder by decide,
        show qssiSurfSphere ≠ qssiSurfCone by decide, ↓reduceIte] at hp1
      let r1 := crI p1.param1; let rMaj := crI p2.param1; let rMin := crI p2.param2
      have hr1Pos : (0 : CReal) < r1 :=
        crI_pos (by have := (h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hs1).2.2.2.1; omega)
      have hrMinPos : (0 : CReal) < rMin :=
        crI_pos (by have := (h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ht2).2.2.2.2.1; omega)
      have hrMajGt : rMin < rMaj := (qc_ofInt_lt_iff _ _).mpr
        (h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ht2).2.2.2.2.2.1
      split at hemp
      · rename_i hOut; rcases hOut with hGt | ⟨hBig, hLtO⟩ | ⟨hSmall, hLtI⟩
        · have := qc_tri_sq_bound (d2 := d2R) (r1 := r1) (r2 := rMaj + rMin)
            (a1 := d1x) (a2 := d1y) (a3 := d1z) (b1 := -d2x) (b2 := -d2y) (b3 := -d2z)
            (by grind) hr1Pos.1 (by grind) (by grind) (by grind)
          have h := (qc_ofInt_lt_iff _ _).mpr hGt
          simp only [qc_ofInt_add, qc_ofInt_sub, qc_ofInt_mul] at h; rw [← hd2Eq] at h; grind
        · have h := (qc_ofInt_lt_iff _ _).mpr hLtO
          simp only [qc_ofInt_add, qc_ofInt_sub, qc_ofInt_mul] at h
          rw [← hd2Eq] at h; have hb := (qc_ofInt_lt_iff _ _).mpr hBig
          simp only [qc_ofInt_add] at hb
          have := qc_rev_tri_sq_lt (r1 := r1) (r2 := rMaj + rMin) (a1 := d1x) (a2 := d1y)
            (a3 := d1z) (b1 := d2x) (b2 := d2y) (b3 := d2z) (by grind) (by grind) (by grind) hSh.2.1
          grind
        · have h := (qc_ofInt_lt_iff _ _).mpr hLtI
          simp only [qc_ofInt_add, qc_ofInt_sub, qc_ofInt_mul] at h
          rw [← hd2Eq] at h; have hs := (qc_ofInt_lt_iff _ _).mpr hSmall
          simp only [qc_ofInt_sub] at hs
          have := qc_rev_tri_sq_lt (r1 := rMaj - rMin) (r2 := r1) (a1 := d2x) (a2 := d2y)
            (a3 := d2z) (b1 := d1x) (b2 := d1y) (b3 := d1z) hr1Pos (by grind) (by grind) (by grind)
          grind
      · simp [qcsgSsiQuarticSpace, qcsgSsiEmpty] at hemp
  · have ht2 : p2.kind = qssiSurfTorus := by have := h2.1; unfold qssiSurfTorus at *; omega
    simp only [ht1, ht2, show qssiSurfTorus ≠ qssiSurfCylinder by decide,
      show qssiSurfTorus ≠ qssiSurfSphere by decide, false_and, and_self, ↓reduceIte] at hemp
    have hSh1 := qc_torus_sphere_shell h1 ht1 hp1; have hSh2 := qc_torus_sphere_shell h2 ht2 hp2
    split at hemp
    · simp [qcsgSsiCoincident, qcsgSsiEmpty] at hemp
    · split at hemp
      · rename_i hGt; let r1 := crI p1.param1 + crI p1.param2
        let r2 := crI p2.param1 + crI p2.param2
        have hr1N : (0 : CReal) ≤ r1 := by
          have := (h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ht1).2.2.2.2
          simpa only [r1, crI, qc_ofInt_add] using crI_nonneg (by omega : 0 ≤ p1.param1 + p1.param2)
        have hr2N : (0 : CReal) ≤ r2 := by
          have := (h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ht2).2.2.2.2
          simpa only [r2, crI, qc_ofInt_add] using crI_nonneg (by omega : 0 ≤ p2.param1 + p2.param2)
        have := qc_tri_sq_bound (d2 := d2R) (r1 := r1) (r2 := r2) (a1 := d1x) (a2 := d1y)
          (a3 := d1z) (b1 := -d2x) (b2 := -d2y) (b3 := -d2z) hSh1.2.1 hr1N
          (by grind) hr2N (by grind)
        have h := (qc_ofInt_lt_iff _ _).mpr hGt
        simp only [qc_ofInt_add, qc_ofInt_sub, qc_ofInt_mul] at h; rw [← hd2Eq] at h; grind
      · simp [qcsgSsiQuarticSpace, qcsgSsiEmpty] at hemp
/-- **Exact SSI Empty-Intersection Disjointness (`qcsg_classify_ssi_empty_disjoint`).** -/
public theorem qcsg_classify_ssi_empty_disjoint {sa sb : QcsgSurfModel}
    (ha : QcsgSurfOk sa) (hb : QcsgSurfOk sb)
    (hemp : (qcsgClassifySsiPair sa sb).ssiKind = qcsgSsiEmpty) :
    SetDisjoint3 (qcsgSurfZeroSet3 sa) (qcsgSurfZeroSet3 sb) := by
  have hCurv : ∀ {p1 p2 : QcsgSurfModel} {oa ob : Nat},
      QcsgSurfOk p1 → QcsgSurfOk p2 → p1.kind ≠ qssiSurfPlane → p2.kind ≠ qssiSurfPlane →
      p1.kind ≤ p2.kind → (qcsgClassifyCurvedPair p1 p2 oa ob).ssiKind = qcsgSsiEmpty →
      SetDisjoint3 (qcsgSurfZeroSet3 p1) (qcsgSurfZeroSet3 p2) := by
    intro p1 p2 oa ob h1 h2 hk1 hk2 hle he
    by_cases h1c : p1.kind = qssiSurfCylinder
    · by_cases h2c : p2.kind = qssiSurfCylinder
      · exact qc_cyl_cyl_empty_disjoint h1 h2 h1c h2c he
      · by_cases h2s : p2.kind = qssiSurfSphere
        · exact qc_cyl_sph_empty_disjoint h1 h2 h1c h2s he
        · unfold qcsgClassifyCurvedPair at he; dsimp only at he
          simp only [h1c, h2c, h2s, show qssiSurfCylinder ≠ qssiSurfSphere by decide,
            show qssiSurfCylinder ≠ qssiSurfTorus by decide,
            show qssiSurfCylinder ≠ qssiSurfCone by decide, and_false, false_and, ↓reduceIte] at he
          simp [qcsgSsiQuarticSpace, qcsgSsiEmpty] at he
    · by_cases h1co : p1.kind = qssiSurfCone
      · unfold qcsgClassifyCurvedPair at he; dsimp only at he
        simp only [h1co, show qssiSurfCone ≠ qssiSurfCylinder by decide,
          show qssiSurfCone ≠ qssiSurfSphere by decide, show qssiSurfCone ≠ qssiSurfTorus by decide,
          false_and, ↓reduceIte] at he
        by_cases h2co : p2.kind = qssiSurfCone
        · simp only [h2co, and_self, ↓reduceIte] at he
          split at he <;> simp [qcsgSsiCoincident, qcsgSsiQuarticSpace, qcsgSsiEmpty] at he
        · simp only [h2co, and_false, ↓reduceIte] at he
          simp [qcsgSsiQuarticSpace, qcsgSsiEmpty] at he
      · have hst : p1.kind = qssiSurfSphere ∨ p1.kind = qssiSurfTorus := by
          have := h1.1
          unfold qssiSurfPlane qssiSurfCylinder qssiSurfCone qssiSurfSphere qssiSurfTorus at *
          omega
        exact qc_sph_tor_empty_disjoint h1 h2 hle hst he
  unfold qcsgClassifySsiPair at hemp
  by_cases hpa : sa.kind = qssiSurfPlane
  · simp only [hpa, ↓reduceIte] at hemp; exact qc_plane_quadric_empty_disjoint ha hb hpa hemp
  · simp only [hpa, ↓reduceIte] at hemp; by_cases hpb : sb.kind = qssiSurfPlane
    · simp only [hpb, ↓reduceIte] at hemp
      have hD := qc_plane_quadric_empty_disjoint hb ha hpb hemp; exact fun p h1 h2 => hD p h2 h1
    · simp only [hpb, ↓reduceIte] at hemp; by_cases hle : sa.kind ≤ sb.kind
      · simp only [hle, ↓reduceIte] at hemp; exact hCurv ha hb hpa hpb hle hemp
      · simp only [hle, ↓reduceIte] at hemp
        have hD := hCurv hb ha hpb hpa (by omega) hemp; exact fun p h1 h2 => hD p h2 h1
/-- **Exact Plane–Quadric SSI Conic Zero-Locus Equivalence (`qcsg_classify_ssi_conic_exact`).** -/
public theorem qcsg_classify_ssi_conic_exact {pl q : QcsgSurfModel}
    (hpl : QcsgSurfOk pl) (hq : QcsgSurfOk q) (hpk : pl.kind = qssiSurfPlane) :
    let res := qcsgClassifySsiPair pl q; let nx := CReal.ofRat (pl.ax : Rat)
    let ny := CReal.ofRat (pl.ay : Rat); let nz := CReal.ofRat (pl.az : Rat)
    let pd := CReal.ofRat (pl.param1 : Rat); let n2 := nx * nx + ny * ny + nz * nz
    (q.kind = qssiSurfPlane → res.ssiKind = qcsgSsiLine →
      ∀ (p0 : Pt3) (t : CReal), qcsgSurfZeroSet3 pl p0 → qcsgSurfZeroSet3 q p0 →
        let pt : Pt3 := (p0.1 + t * CReal.ofRat (res.cA : Rat),
          p0.2.1 + t * CReal.ofRat (res.cB : Rat), p0.2.2 + t * CReal.ofRat (res.cC : Rat))
        qcsgSurfZeroSet3 pl pt ∧ qcsgSurfZeroSet3 q pt) ∧
    (q.kind = qssiSurfSphere → res.ssiKind = qcsgSsiConicCircle → res.disc < 0 ∧
      ∀ (e1 e2 : Pt3), nx * e1.1 + ny * e1.2.1 + nz * e1.2.2 = 0 →
        nx * e2.1 + ny * e2.2.1 + nz * e2.2.2 = 0 →
        e1.1 * e2.1 + e1.2.1 * e2.2.1 + e1.2.2 * e2.2.2 = 0 →
        e1.1 * e1.1 + e1.2.1 * e1.2.1 + e1.2.2 * e1.2.2 = 1 →
        e2.1 * e2.1 + e2.2.1 * e2.2.1 + e2.2.2 * e2.2.2 = 1 →
        ∀ (X Y : CReal), let hR := nx * CReal.ofRat (q.cx : Rat) + ny * CReal.ofRat (q.cy : Rat) +
            nz * CReal.ofRat (q.cz : Rat) + pd
          let pt : Pt3 := (CReal.ofRat (q.cx : Rat) - (hR / n2) * nx + X * e1.1 + Y * e2.1,
            CReal.ofRat (q.cy : Rat) - (hR / n2) * ny + X * e1.2.1 + Y * e2.2.1,
            CReal.ofRat (q.cz : Rat) - (hR / n2) * nz + X * e1.2.2 + Y * e2.2.2)
          qcsgSurfZeroSet3 pl pt ∧ (qcsgSurfZeroSet3 q pt ↔
            CReal.ofRat (res.cA : Rat) * X * X + CReal.ofRat (res.cB : Rat) * X * Y +
            CReal.ofRat (res.cC : Rat) * Y * Y + CReal.ofRat (res.cD : Rat) * X +
            CReal.ofRat (res.cE : Rat) * Y + CReal.ofRat (res.cF : Rat) = 0)) ∧
    (q.kind = qssiSurfCylinder →
      (res.ssiKind = qcsgSsiConicCircle ∨ res.ssiKind = qcsgSsiConicEllipse) → res.disc < 0 ∧
      ∀ (e1 e2 : Pt3), let ux := CReal.ofRat (q.ax : Rat); let uy := CReal.ofRat (q.ay : Rat)
        let uz := CReal.ofRat (q.az : Rat); let u2 := ux * ux + uy * uy + uz * uz
        let nu := nx * ux + ny * uy + nz * uz
        nx * e1.1 + ny * e1.2.1 + nz * e1.2.2 = 0 → nx * e2.1 + ny * e2.2.1 + nz * e2.2.2 = 0 →
        e1.1 * e2.1 + e1.2.1 * e2.2.1 + e1.2.2 * e2.2.2 = 0 →
        e1.1 * e1.1 + e1.2.1 * e1.2.1 + e1.2.2 * e1.2.2 = 1 →
        e2.1 * e2.1 + e2.2.1 * e2.2.1 + e2.2.2 * e2.2.2 = 1 →
        ux * e1.1 + uy * e1.2.1 + uz * e1.2.2 = 0 →
        (ux * e2.1 + uy * e2.2.1 + uz * e2.2.2) * (ux * e2.1 + uy * e2.2.1 + uz * e2.2.2) * n2 =
          n2 * u2 - nu * nu →
        ∀ (X Y : CReal), let hR := nx * CReal.ofRat (q.cx : Rat) + ny * CReal.ofRat (q.cy : Rat) +
            nz * CReal.ofRat (q.cz : Rat) + pd
          let pt : Pt3 := (CReal.ofRat (q.cx : Rat) - (hR / nu) * ux + X * e1.1 + Y * e2.1,
            CReal.ofRat (q.cy : Rat) - (hR / nu) * uy + X * e1.2.1 + Y * e2.2.1,
            CReal.ofRat (q.cz : Rat) - (hR / nu) * uz + X * e1.2.2 + Y * e2.2.2)
          qcsgSurfZeroSet3 pl pt ∧ (qcsgSurfZeroSet3 q pt ↔
            CReal.ofRat (res.cA : Rat) * X * X + CReal.ofRat (res.cB : Rat) * X * Y +
            CReal.ofRat (res.cC : Rat) * Y * Y + CReal.ofRat (res.cD : Rat) * X +
            CReal.ofRat (res.cE : Rat) * Y + CReal.ofRat (res.cF : Rat) = 0)) ∧
    (q.kind = qssiSurfCone →
      (res.ssiKind = qcsgSsiConicEllipse ∨ res.ssiKind = qcsgSsiConicParabola ∨
        res.ssiKind = qcsgSsiConicHyperbola) →
      (res.ssiKind = qcsgSsiConicEllipse → res.disc < 0) ∧
      (res.ssiKind = qcsgSsiConicParabola → res.disc = 0) ∧
      (res.ssiKind = qcsgSsiConicHyperbola → 0 < res.disc) ∧ ∀ (X Y : CReal),
        let ux := CReal.ofRat (q.ax : Rat); let uy := CReal.ofRat (q.ay : Rat)
        let uz := CReal.ofRat (q.az : Rat); let nu := nx * ux + ny * uy + nz * uz
        let hR := nx * CReal.ofRat (q.cx : Rat) + ny * CReal.ofRat (q.cy : Rat) +
          nz * CReal.ofRat (q.cz : Rat) + pd
        let e1x := ny * uz - nz * uy; let e1y := nz * ux - nx * uz; let e1z := nx * uy - ny * ux
        let e2x := nu * nx - n2 * ux; let e2y := nu * ny - n2 * uy; let e2z := nu * nz - n2 * uz
        let pt : Pt3 := (CReal.ofRat (q.cx : Rat) + (hR / n2) * (-nx + X * e1x + Y * e2x),
          CReal.ofRat (q.cy : Rat) + (hR / n2) * (-ny + X * e1y + Y * e2y),
          CReal.ofRat (q.cz : Rat) + (hR / n2) * (-nz + X * e1z + Y * e2z))
        qcsgSurfZeroSet3 pl pt ∧ (qcsgSurfZeroSet3 q pt ↔
          CReal.ofRat (res.cA : Rat) * X * X + CReal.ofRat (res.cB : Rat) * X * Y +
          CReal.ofRat (res.cC : Rat) * Y * Y + CReal.ofRat (res.cD : Rat) * X +
          CReal.ofRat (res.cE : Rat) * Y + CReal.ofRat (res.cF : Rat) = 0)) := by
  have hN2Pos : 0 < pl.ax * pl.ax + pl.ay * pl.ay + pl.az * pl.az :=
    int_sum3_sq_pos (hpl.2.2.2.2.2.2.2.2.2.2.2.2.1 hpk).2.2.2.1
  let nx := crI pl.ax; let ny := crI pl.ay; let nz := crI pl.az; let pd := crI pl.param1
  let n2 := nx * nx + ny * ny + nz * nz
  have hN2Ne0 : n2 ≠ 0 := (crI_sum3_pos (hpl.2.2.2.2.2.2.2.2.2.2.2.2.1 hpk).2.2.2.1).2.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hq0 hLine p0 t hp0 hq0p
    unfold qcsgClassifySsiPair qcsgClassifyPlaneQuadric at hLine ⊢; dsimp only at hLine ⊢
    simp only [hpk, hq0, ↓reduceIte] at hLine ⊢; split at hLine
    · rename_i hcr; simp only [hcr, ne_eq, not_false_eq_true, ↓reduceIte]
      unfold qcsgSurfZeroSet3 qcsgSurfEvalRealRaw at hp0 hq0p ⊢
      simp only [hpk, hq0, ↓reduceIte] at hp0 hq0p ⊢
      simp only [crI, qc_ofInt_sub, qc_ofInt_mul] at *; constructor <;> grind
    · split at hLine <;> simp [qcsgSsiCoincident, qcsgSsiEmpty, qcsgSsiLine] at hLine
  · intro hq3 hCirc
    unfold qcsgClassifySsiPair qcsgClassifyPlaneQuadric at hCirc ⊢; dsimp only at hCirc ⊢
    simp only [hpk, hq3, show qssiSurfSphere ≠ qssiSurfPlane by decide,
      show qssiSurfSphere ≠ qssiSurfCylinder by decide,
      show qssiSurfSphere ≠ qssiSurfCone by decide, ↓reduceIte] at hCirc ⊢
    split at hCirc
    · simp [qcsgSsiEmpty, qcsgSsiConicCircle] at hCirc
    · split at hCirc
      · simp [qcsgSsiTangentPt, qcsgSsiConicCircle] at hCirc
      · rename_i hG1 hG2; simp only [hG1, hG2, ↓reduceIte]
        refine ⟨by have := Int.mul_pos (Int.mul_pos (by decide : (0 : Int) < 4) hN2Pos) hN2Pos
                   omega, ?_⟩
        intro e1 e2 he1n he2n he12 he1u he2u X Y; unfold qcsgSurfZeroSet3 qcsgSurfEvalRealRaw
        simp only [hpk, hq3, show qssiSurfSphere ≠ qssiSurfPlane by decide,
          show qssiSurfSphere ≠ qssiSurfCylinder by decide,
          show qssiSurfSphere ≠ qssiSurfCone by decide, ↓reduceIte]
        let hR := nx * crI q.cx + ny * crI q.cy + nz * crI q.cz + pd
        have ht : n2 * (hR / n2) = hR := qc_mul_div_cancel hN2Ne0; generalize hR / n2 = t at ht ⊢
        refine ⟨by grind, ?_⟩
        simp only [crI, qc_ofInt_neg, qc_ofInt_sub, qc_ofInt_add, qc_ofInt_mul, qc_ofInt_zero]
        have hId := qc_plane_sphere_id nx ny nz e1.1 e1.2.1 e1.2.2 e2.1 e2.2.1 e2.2.2
          hR t (crI q.param1) X Y he1n he2n he12 he1u he2u ht
        dsimp only at hId; have hAS : ∀ a b c d : CReal, a - b + c + d - a = -b + c + d :=
          fun _ _ _ _ => by grind
        rw [hAS, hAS, hAS]
        exact ⟨fun h0 => by rw [← hId, h0, CReal.mul_zero], fun h0 => by
          rw [← hId] at h0; exact (CReal.mul_eq_zero_iff.mp h0).resolve_left hN2Ne0⟩
  · intro hq1 hCE; unfold qcsgClassifySsiPair qcsgClassifyPlaneQuadric at hCE ⊢; dsimp only at hCE ⊢
    simp only [hpk, hq1, show qssiSurfCylinder ≠ qssiSurfPlane by decide, ↓reduceIte] at hCE ⊢
    split at hCE
    · repeat (first | split at hCE | rcases hCE with h | h <;>
        simp [qcsgSsiEmpty, qcsgSsiTangentLine, qcsgSsiLine, qcsgSsiConicCircle,
          qcsgSsiConicEllipse] at h)
    · rename_i hNuNe0; simp only [hNuNe0, ↓reduceIte]
      have hU2Pos : 0 < q.ax * q.ax + q.ay * q.ay + q.az * q.az :=
        int_sum3_sq_pos (hq.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hq1).2.2.2.1
      have hNu2Pos : 0 < (pl.ax * q.ax + pl.ay * q.ay + pl.az * q.az) *
          (pl.ax * q.ax + pl.ay * q.ay + pl.az * q.az) := by
        rcases Int.lt_or_gt_of_ne hNuNe0 with h | h
        · have := Int.mul_pos (by omega : 0 < -(pl.ax * q.ax + pl.ay * q.ay + pl.az * q.az))
            (by omega : 0 < -(pl.ax * q.ax + pl.ay * q.ay + pl.az * q.az)); grind
        · exact Int.mul_pos h h
      have hNuRNe0 : nx * crI q.ax + ny * crI q.ay + nz * crI q.az ≠ 0 := fun h0 => by
        have heq : crI (pl.ax * q.ax + pl.ay * q.ay + pl.az * q.az) = 0 := by
          simp only [crI, qc_ofInt_add, qc_ofInt_mul]; exact h0
        exact hNuNe0 ((qc_ofInt_eq_iff _ 0).mp heq)
      refine ⟨by have := Int.mul_pos (Int.mul_pos (by decide : (0 : Int) < 4)
                   (Int.mul_pos hN2Pos hU2Pos)) hNu2Pos; omega, ?_⟩
      intro e1 e2 he1n he2n he12 he1u he2u he1ax he2ax X Y
      unfold qcsgSurfZeroSet3 qcsgSurfEvalRealRaw
      simp only [hpk, hq1, show qssiSurfCylinder ≠ qssiSurfPlane by decide, ↓reduceIte]
      let ux := crI q.ax; let uy := crI q.ay; let uz := crI q.az
      let nu := nx * ux + ny * uy + nz * uz
      let hR := nx * crI q.cx + ny * crI q.cy + nz * crI q.cz + pd
      have ht : nu * (hR / nu) = hR := qc_mul_div_cancel hNuRNe0; generalize hR / nu = t at ht ⊢
      refine ⟨by grind, ?_⟩
      simp only [crI, qc_ofInt_neg, qc_ofInt_add, qc_ofInt_mul, qc_ofInt_zero]
      have hId := qc_plane_cyl_id nx ny nz ux uy uz e1.1 e1.2.1 e1.2.2 e2.1 e2.2.1 e2.2.2
        t (crI q.param1) X Y he12 he1u he2u he1ax he2ax
      dsimp only at hId; have hAS : ∀ a b c d : CReal, a - b + c + d - a = -b + c + d :=
        fun _ _ _ _ => by grind
      rw [hAS, hAS, hAS]
      exact ⟨fun h0 => by rw [← hId, h0, CReal.mul_zero], fun h0 => by
        rw [← hId] at h0; exact (CReal.mul_eq_zero_iff.mp h0).resolve_left hN2Ne0⟩
  · intro hq2 hCon
    unfold qcsgClassifySsiPair qcsgClassifyPlaneQuadric at hCon ⊢; dsimp only at hCon ⊢
    simp only [hpk, hq2, show qssiSurfCone ≠ qssiSurfPlane by decide,
      show qssiSurfCone ≠ qssiSurfCylinder by decide, ↓reduceIte] at hCon ⊢
    split at hCon
    · repeat (first | split at hCon | rcases hCon with h | h | h <;>
        simp [qcsgSsiTangentPt, qcsgSsiTangentLine, qcsgSsiLine, qcsgSsiConicEllipse,
          qcsgSsiConicParabola, qcsgSsiConicHyperbola] at h)
    · rename_i hHNe0; split at hCon
      · rcases hCon with h | h | h <;> simp [qcsgSsiConicCircle, qcsgSsiConicEllipse,
          qcsgSsiConicParabola, qcsgSsiConicHyperbola] at h
      · rename_i hMNe0; simp only [hHNe0, hMNe0, ↓reduceIte]
        have hDiscE : ∀ cC0 : Int,
            ((if 0 < cC0 then qcsgSsiConicEllipse else if cC0 = 0 then qcsgSsiConicParabola
              else qcsgSsiConicHyperbola) = qcsgSsiConicEllipse → -cC0 < 0) ∧
            ((if 0 < cC0 then qcsgSsiConicEllipse else if cC0 = 0 then qcsgSsiConicParabola
              else qcsgSsiConicHyperbola) = qcsgSsiConicParabola → -cC0 = 0) ∧
            ((if 0 < cC0 then qcsgSsiConicEllipse else if cC0 = 0 then qcsgSsiConicParabola
              else qcsgSsiConicHyperbola) = qcsgSsiConicHyperbola → 0 < -cC0) := fun cC0 => by
          by_cases h1 : 0 < cC0
          · simp [h1, qcsgSsiConicEllipse, qcsgSsiConicParabola, qcsgSsiConicHyperbola]
          · by_cases h2 : cC0 = 0 <;> simp [h1, h2, qcsgSsiConicEllipse,
              qcsgSsiConicParabola, qcsgSsiConicHyperbola] <;> omega
        have hDE := hDiscE ((q.param2 * q.param2 + q.param1 * q.param1) *
            ((pl.ax * q.ax + pl.ay * q.ay + pl.az * q.az) *
             (pl.ax * q.ax + pl.ay * q.ay + pl.az * q.az)) -
            q.param1 * q.param1 * ((pl.ax * pl.ax + pl.ay * pl.ay + pl.az * pl.az) *
              (q.ax * q.ax + q.ay * q.ay + q.az * q.az)))
        refine ⟨hDE.1, hDE.2.1, hDE.2.2, ?_⟩; intro X Y; unfold qcsgSurfZeroSet3 qcsgSurfEvalRealRaw
        simp only [hpk, hq2, show qssiSurfCone ≠ qssiSurfPlane by decide,
          show qssiSurfCone ≠ qssiSurfCylinder by decide, ↓reduceIte]
        let hR := nx * crI q.cx + ny * crI q.cy + nz * crI q.cz + pd
        have hHRNe0 : hR ≠ 0 := fun h0 => by
          have heq : crI (pl.ax * q.cx + pl.ay * q.cy + pl.az * q.cz + pl.param1) = 0 := by
            simp only [crI, qc_ofInt_add, qc_ofInt_mul]; exact h0
          exact hHNe0 ((qc_ofInt_eq_iff _ 0).mp heq)
        have ht : n2 * (hR / n2) = hR := qc_mul_div_cancel hN2Ne0; generalize hR / n2 = t at ht ⊢
        refine ⟨by grind, ?_⟩
        have hN2SqNe0 : n2 * n2 ≠ 0 := fun h =>
          (CReal.mul_eq_zero_iff.mp h).elim hN2Ne0 hN2Ne0
        have hHSqNe0 : hR * hR ≠ 0 := fun h =>
          (CReal.mul_eq_zero_iff.mp h).elim hHRNe0 hHRNe0
        have h2 : crI 2 = (2 : CReal) := rfl
        simp only [crI, qc_ofInt_neg, qc_ofInt_sub, qc_ofInt_add, qc_ofInt_mul, qc_ofInt_zero, h2]
        have hAS : ∀ a b : CReal, a + b - a = b := fun _ _ => by grind
        rw [hAS, hAS, hAS]
        have hId := qc_plane_cone_id nx ny nz (crI q.ax) (crI q.ay) (crI q.az)
          (crI q.param1) (crI q.param2) hR t X Y ht; dsimp only at hId
        exact ⟨fun h0 => by
            rw [h0, CReal.mul_zero] at hId
            exact (CReal.mul_eq_zero_iff.mp hId.symm).resolve_left hHSqNe0,
          fun h0 => by
            rw [h0, CReal.mul_zero] at hId
            exact (CReal.mul_eq_zero_iff.mp hId).resolve_left hN2SqNe0⟩

/-! ## 4. Curvature-Jet Cyclic Sector Order & In-Place Insertion-Sort Correctness -/
public theorem qcsgSectorJetLt_iff_qssi (a b : QcsgSectorModel) (sa sb : Nat) (fa fb : BitVec 32) :
    qcsgSectorJetLt a b ↔
      qssiSectorJetLt (a.toQssiSector sa fa) (b.toQssiSector sb fb) := Iff.rfl
public theorem qcsgSectorJetValid_iff_qssi (a : QcsgSectorModel) (sa : Nat) (fa : BitVec 32) :
    qcsgSectorJetValid a ↔ qssiSectorJetValid (a.toQssiSector sa fa) := Iff.rfl
public theorem qcsgSectorJetLt_irrefl (a : QcsgSectorModel) : ¬ qcsgSectorJetLt a a :=
  qssiSectorJetLt_irrefl (a.toQssiSector 0 1#32)
public theorem qcsgSectorJetLt_asymm {a b : QcsgSectorModel}
    (h : qcsgSectorJetLt a b) : ¬ qcsgSectorJetLt b a :=
  qssiSectorJetLt_asymm (a := a.toQssiSector 0 1#32) (b := b.toQssiSector 0 1#32) h
public theorem qcsgSectorJetLt_trans {a b c : QcsgSectorModel}
    (ha : qcsgSectorJetValid a) (hb : qcsgSectorJetValid b) (hc : qcsgSectorJetValid c)
    (hab : qcsgSectorJetLt a b) (hbc : qcsgSectorJetLt b c) :
    qcsgSectorJetLt a c :=
  qssiSectorJetLt_trans (a := a.toQssiSector 0 1#32) (b := b.toQssiSector 0 1#32)
    (c := c.toQssiSector 0 1#32) ha hb hc hab hbc
public theorem qcsgSectorJetCmp_iff (a b : QcsgSectorModel) :
    (qcsgSectorJetCmp a b = -1 ↔ qcsgSectorJetLt a b) ∧
    (qcsgSectorJetCmp a b = 1 ↔ qcsgSectorJetLt b a) ∧ (qcsgSectorJetCmp a b = 0 ↔
      qssiHalfPlane a.tx a.ty = qssiHalfPlane b.tx b.ty ∧
      a.tx * b.ty - a.ty * b.tx = 0 ∧ a.kappa = b.kappa) := by
  unfold qcsgSectorJetCmp qcsgSectorJetLt
  have hneg : b.tx * a.ty - b.ty * a.tx = -(a.tx * b.ty - a.ty * b.tx) := by grind
  by_cases hhp : qssiHalfPlane a.tx a.ty = qssiHalfPlane b.tx b.ty
  · simp only [hhp, ne_eq, not_true_eq_false, ↓reduceIte]; rw [hneg]
    by_cases hpos : 0 < a.tx * b.ty - a.ty * b.tx
    · have h1 : a.tx * b.ty - a.ty * b.tx ≠ 0 := by omega
      have h2 : -(a.tx * b.ty - a.ty * b.tx) ≠ 0 := by omega
      simp [h1, h2]; omega
    · by_cases hlt : a.tx * b.ty - a.ty * b.tx < 0
      · have h1 : a.tx * b.ty - a.ty * b.tx ≠ 0 := by omega
        have h2 : -(a.tx * b.ty - a.ty * b.tx) ≠ 0 := by omega
        simp [h1, h2]; omega
      · have hz : a.tx * b.ty - a.ty * b.tx = 0 := by omega
        simp only [hz, Int.neg_zero, not_true_eq_false, ↓reduceIte, Int.lt_irrefl]
        by_cases hk1 : a.kappa < b.kappa
        · simp [hk1]; omega
        · by_cases hk2 : b.kappa < a.kappa
          · simp [hk2]; omega
          · simp [hk1, hk2]; omega
  · have hne2 : qssiHalfPlane b.tx b.ty ≠ qssiHalfPlane a.tx a.ty := fun h => hhp h.symm
    simp only [hhp, hne2, ne_eq, not_false_eq_true, ↓reduceIte]
    by_cases hlt : qssiHalfPlane a.tx a.ty < qssiHalfPlane b.tx b.ty
    · simp [hlt]; omega
    · simp [hlt]; omega
public def qcsgListSwapAdj (ls : List QcsgSectorModel) (prv : Nat) : List QcsgSectorModel :=
  if h : prv + 1 < ls.length then
    (ls.set prv (ls[prv + 1]'h)).set (prv + 1) (ls[prv]'(by omega))
  else
    ls
public theorem qcsgListSwapAdj_length (ls : List QcsgSectorModel) (prv : Nat) :
    (qcsgListSwapAdj ls prv).length = ls.length := by
  unfold qcsgListSwapAdj; split <;> simp
public theorem qcsgListSwapAdj_perm (ls : List QcsgSectorModel) (prv : Nat) :
    List.Perm ls (qcsgListSwapAdj ls prv) := by
  unfold qcsgListSwapAdj; split
  · rename_i h
    have hsplit :
        ls = ls.take prv ++ ([ls[prv]'(by omega), ls[prv + 1]'h] ++ ls.drop (prv + 2)) := by
      have h1 := List.take_append_drop prv ls
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons h] at h1
      exact h1.symm
    have hset : (ls.set prv (ls[prv + 1]'h)).set (prv + 1) (ls[prv]'(by omega)) =
        ls.take prv ++ ([ls[prv + 1]'h, ls[prv]'(by omega)] ++ ls.drop (prv + 2)) := by
      apply List.ext_getElem
      · simp [List.length_take, List.length_drop]; omega
      · intro k hk1 hk2
        have hlenT : (ls.take prv).length = prv := List.length_take_of_le (by omega)
        by_cases h1 : k < prv
        · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
            List.getElem_append_left (by omega), List.getElem_take]
        · by_cases h2 : k = prv
          · subst h2; rw [List.getElem_set_ne (by omega), List.getElem_set_self,
              List.getElem_append_right (by omega)]; simp [hlenT]
          · by_cases h3 : k = prv + 1
            · subst h3; rw [List.getElem_set_self, List.getElem_append_right (by omega)]
              simp [hlenT]
            · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
                List.getElem_append_right (by omega),
                List.getElem_append_right (by simp [hlenT]; omega), List.getElem_drop]
              simp only [List.length_cons, List.length_nil, hlenT]; congr 1; omega
    have hP : List.Perm (ls.take prv ++ ([ls[prv]'(by omega), ls[prv + 1]'h] ++ ls.drop (prv + 2)))
        (ls.take prv ++ ([ls[prv + 1]'h, ls[prv]'(by omega)] ++ ls.drop (prv + 2))) :=
      ((List.Perm.swap _ _ _).append_right _).append_left _
    rw [hset]; rwa [← hsplit] at hP
  · exact List.Perm.refl ls
public theorem qcsgListSwapAdj_getElem (ls : List QcsgSectorModel) (prv k : Nat)
    (h : prv + 1 < ls.length) (hk : k < (qcsgListSwapAdj ls prv).length) :
    (qcsgListSwapAdj ls prv)[k]'hk =
      if k = prv then ls[prv + 1]'h
      else if k = prv + 1 then ls[prv]'(by omega)
      else ls[k]'(by rw [qcsgListSwapAdj_length] at hk; exact hk) := by
  simp only [qcsgListSwapAdj, h, ↓reduceDIte]
  by_cases h1 : k = prv
  · subst h1; simp only [↓reduceIte]; rw [List.getElem_set_ne (by omega), List.getElem_set_self]
  · by_cases h2 : k = prv + 1
    · subst h2; simp only [h1, ↓reduceIte]; rw [List.getElem_set_self]
    · simp only [h1, h2, ↓reduceIte]
      rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
public def qcsgInsertInnerInv (ls : List QcsgSectorModel) (i j : Nat) : Prop :=
  j ≤ i ∧ i < ls.length ∧ (∀ (a b : Nat) (ha : a < ls.length) (hb : b < ls.length),
    a < b → b ≤ i → a ≠ j → b ≠ j → qcsgSectorJetLt (ls[a]'ha) (ls[b]'hb)) ∧
  (∀ (b : Nat) (hj : j < ls.length) (hb : b < ls.length),
    j < b → b ≤ i → qcsgSectorJetLt (ls[j]'hj) (ls[b]'hb))
private theorem qcsg_perm_preserves_distinct {l1 l2 : List QcsgSectorModel}
    (hp : List.Perm l1 l2) (hD : qcsgSectorSliceDistinctJets l1) :
    qcsgSectorSliceDistinctJets l2 := by
  have hSym : ∀ x y, qcsgSectorJetCmp y x = 0 ↔ qcsgSectorJetCmp x y = 0 := fun x y => by
    rw [(qcsgSectorJetCmp_iff y x).2.2, (qcsgSectorJetCmp_iff x y).2.2]
    have hn : x.tx * y.ty - x.ty * y.tx = -(y.tx * x.ty - y.ty * x.tx) := by grind
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1.symm, by omega, h3.symm⟩
  induction hp with
  | nil => exact hD
  | @cons x a b hab ih =>
    intro i j hi hj hij h0; match i, j with
    | 0, 0 => exact hij rfl
    | 0, j + 1 =>
      obtain ⟨m, _, hEq⟩ := List.getElem_of_mem (hab.mem_iff.mpr (List.getElem_mem
        (by simp at hj; omega)))
      have hC := hD 0 (m + 1) (by simp) (by simp; omega) (by omega)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0 hC; exact hEq ▸ hC <| h0
    | i + 1, 0 =>
      obtain ⟨m, _, hEq⟩ := List.getElem_of_mem (hab.mem_iff.mpr (List.getElem_mem
        (by simp at hi; omega)))
      have hC := hD (m + 1) 0 (by simp; omega) (by simp) (by omega)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0 hC; exact hEq ▸ hC <| h0
    | i + 1, j + 1 =>
      exact ih (fun p q hp hq hpq h0' => hD (p + 1) (q + 1) (by simp; omega) (by simp; omega)
        (by omega) (by simpa using h0')) i j (by simp at hi; omega) (by simp at hj; omega)
        (by omega) (by simpa using h0)
  | @swap x y l =>
    intro i j hi hj hij h0; match i, j with
    | 0, 1 => exact hD 1 0 (by simp) (by simp) (by omega) (by simpa using h0)
    | 1, 0 => exact hD 0 1 (by simp) (by simp) (by omega) (by simpa using h0)
    | 0, j + 2 => exact hD 1 (j + 2) (by simp) (by simpa using hj) (by omega) (by simpa using h0)
    | j + 2, 0 => exact hD (j + 2) 1 (by simpa using hi) (by simp) (by omega) (by simpa using h0)
    | 1, j + 2 => exact hD 0 (j + 2) (by simp) (by simpa using hj) (by omega) (by simpa using h0)
    | j + 2, 1 => exact hD (j + 2) 0 (by simpa using hi) (by simp) (by omega) (by simpa using h0)
    | i + 2, j + 2 =>
      exact hD (i + 2) (j + 2) (by simpa using hi) (by simpa using hj) (by omega)
        (by simpa using h0)
    | 0, 0 | 1, 1 => exact hij rfl
  | trans _ _ ih1 ih2 => exact ih2 (ih1 hD)
public theorem qcsg_sort_branch_sectors_sorted_perm :
    (∀ (ls : List QcsgSectorModel) (i : Nat), 1 ≤ i → i < ls.length →
      (∀ (a b : Nat) (ha : a < ls.length) (hb : b < ls.length),
        a < b → b < i → qcsgSectorJetLt (ls[a]'ha) (ls[b]'hb)) →
      qcsgInsertInnerInv ls i i) ∧
    (∀ (ls : List QcsgSectorModel) (i j : Nat) (_ : 0 < j) (hInv : qcsgInsertInnerInv ls i j),
      qcsgSectorJetLt (ls[j]'(by have := hInv.1; have := hInv.2.1; omega))
        (ls[j - 1]'(by have := hInv.1; have := hInv.2.1; omega)) →
      qcsgInsertInnerInv (qcsgListSwapAdj ls (j - 1)) i (j - 1)) ∧
    (∀ (ls : List QcsgSectorModel) (i j : Nat) (hInv : qcsgInsertInnerInv ls i j),
      (∀ (k : Nat) (hk : k < ls.length), qcsgSectorJetValid (ls[k]'hk)) →
      (j = 0 ∨ ∃ (h1 : j - 1 < ls.length) (h2 : j < ls.length),
        qcsgSectorJetLt (ls[j - 1]'h1) (ls[j]'h2)) →
      ∀ (a b : Nat) (ha : a < ls.length) (hb : b < ls.length),
        a < b → b ≤ i → qcsgSectorJetLt (ls[a]'ha) (ls[b]'hb)) ∧
    (∀ (orig cur : List QcsgSectorModel) (brId : Nat), List.Perm orig cur →
      (∀ (k : Nat) (hk : k < orig.length), qcsgSectorEntryInputOk brId (orig[k]'hk)) →
      qcsgSectorSliceDistinctJets orig →
      (∀ (k : Nat) (hk : k < cur.length), qcsgSectorEntryInputOk brId (cur[k]'hk)) ∧
      qcsgSectorSliceDistinctJets cur) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ls i _ hi hS
    exact ⟨Nat.le_refl _, hi, fun a b ha hb hab hbi _ hbj => hS a b ha hb hab (by omega),
      fun _ _ _ hjb hbi => by omega⟩
  · intro ls i j hjPos ⟨hji, hiLt, hRest, hRight⟩ hSwapLt
    have hPrv : j - 1 + 1 < ls.length := by omega
    have hEqJ : j - 1 + 1 = j := by omega
    refine ⟨by omega, by rw [qcsgListSwapAdj_length]; exact hiLt, ?_, ?_⟩
    · intro a b ha hb hab hbi haj hbj
      rw [qcsgListSwapAdj_getElem ls (j - 1) a hPrv ha,
          qcsgListSwapAdj_getElem ls (j - 1) b hPrv hb]
      simp only [haj, hbj, hEqJ, ↓reduceIte]
      by_cases haJ : a = j
      · have hbNeJ : b ≠ j := by omega
        simp only [haJ, hbNeJ, ↓reduceIte]
        exact hRest (j - 1) b (by omega) (by rw [qcsgListSwapAdj_length] at hb; exact hb)
          (by omega) hbi (by omega) (by omega)
      · by_cases hbJ : b = j
        · simp only [haJ, hbJ, ↓reduceIte]
          exact hRest a (j - 1) (by rw [qcsgListSwapAdj_length] at ha; exact ha)
            (by omega) (by omega) (by omega) (by omega) (by omega)
        · simp only [haJ, hbJ, ↓reduceIte]
          exact hRest a b (by rw [qcsgListSwapAdj_length] at ha; exact ha)
            (by rw [qcsgListSwapAdj_length] at hb; exact hb) hab hbi haJ hbJ
    · intro b hj' hb hjb hbi
      rw [qcsgListSwapAdj_getElem ls (j - 1) (j - 1) hPrv hj',
          qcsgListSwapAdj_getElem ls (j - 1) b hPrv hb]
      have hbNe : b ≠ j - 1 := by omega
      simp only [↓reduceIte, hbNe, hEqJ]
      by_cases hbJ : b = j
      · simp only [hbJ, ↓reduceIte]; exact hSwapLt
      · simp only [hbJ, ↓reduceIte]
        exact hRight b (by omega) (by rw [qcsgListSwapAdj_length] at hb; exact hb) (by omega) hbi
  · intro ls i j ⟨hji, hiLt, hRest, hRight⟩ hVal hStop a b ha hb hab hbi
    by_cases haj : a = j
    · subst haj; exact hRight b ha hb hab hbi
    · by_cases hbj : b = j
      · rcases hStop with rfl | ⟨h1, h2, hPrevLt⟩
        · omega
        · by_cases haP : a = j - 1
          · have hA : ls[a]'ha = ls[j - 1]'h1 := by congr 1
            have hB : ls[b]'hb = ls[j]'h2 := by congr 1
            rw [hA, hB]; exact hPrevLt
          · have hB : ls[b]'hb = ls[j]'h2 := by congr 1
            rw [hB]
            exact qcsgSectorJetLt_trans (hVal a ha) (hVal (j - 1) h1) (hVal j h2)
              (hRest a (j - 1) ha h1 (by omega) (by omega) haj (by omega)) hPrevLt
      · exact hRest a b ha hb hab hbi haj hbj
  · intro orig cur brId hPerm hOk hDist
    refine ⟨fun k hk => ?_, qcsg_perm_preserves_distinct hPerm hDist⟩
    obtain ⟨m, hm, hEq⟩ := List.getElem_of_mem (hPerm.mem_iff.mpr (List.getElem_mem hk))
    rw [← hEq]; exact hOk m hm

/-! ## 5. Exact 3-Cell Requicha `Set3` Soundness, 2-Chain Cancellation, & `QssiAllOk` Lift -/
private theorem qc_regularize_congr {S T : Set3} (h : SetEq3 S T) :
    SetEq3 (Regularize S) (Regularize T) := by
  intro p
  have hI : SetEq3 (Interior S) (Interior T) := fun q => by
    constructor <;> rintro ⟨r, hr, hb⟩ <;> exact ⟨r, hr, fun z hz => by
      first | exact (h z).mp (hb z hz) | exact (h z).mpr (hb z hz)⟩
  constructor <;> intro hc r hr <;> obtain ⟨q, hq, hIq⟩ := hc r hr <;>
    exact ⟨q, hq, by first | exact (hI q).mp hIq | exact (hI q).mpr hIq⟩
public theorem qcsg_produce_bool_3cells_ok {cells : List QcsgCellModel} {op : Nat}
    (hIn : QcsgCellsInputOk cells op) :
    QcsgCellsProducedOk (qcsgProduceCells op cells) op ∧
    QssiCellsOk ((qcsgProduceCells op cells).map QcsgCellModel.toQssiCell) op := by
  obtain ⟨hLen2, hLenMax, hOp, hAll⟩ := hIn
  have hLen : (qcsgProduceCells op cells).length = cells.length := by simp [qcsgProduceCells]
  have hBitLe : ∀ ia ib : Nat, qssiBoolOpBit op ia ib ≤ 1 := fun ia ib => by
    unfold qssiBoolOpBit
    by_cases h0 : op = 0
    · simp only [h0, ↓reduceIte]; by_cases h : ia = 1 ∨ ib = 1 <;> simp [h]
    · by_cases h1 : op = 1
      · simp only [h1, ↓reduceIte]; by_cases h : ia = 1 ∧ ib = 1 <;> simp [h]
      · simp only [h0, h1, ↓reduceIte]; by_cases h : ia = 1 ∧ ib = 0 <;> simp [h]
  have hBit00 : qssiBoolOpBit op 0 0 = 0 := by
    unfold qssiBoolOpBit; by_cases h0 : op = 0
    · simp [h0]
    · by_cases h1 : op = 1 <;> simp [h0, h1]
  constructor
  · refine ⟨⟨by omega, by omega, hOp, fun c hc => ?_⟩, fun c hc => ?_⟩
    · have hc' : c < cells.length := by omega
      have hC := hAll c hc'; unfold QcsgCellInputEntryOk at hC ⊢
      simp only [qcsgProduceCells, List.getElem_map, qcsgProduceCell, List.length_map]; exact hC
    · have hc' : c < cells.length := by omega
      have hC := hAll c hc'; simp only [qcsgProduceCells, List.getElem_map, qcsgProduceCell]
      refine ⟨trivial, fun hc0 => ?_⟩
      obtain ⟨_, ha0, hb0⟩ := hC.2.2.2.2.2.2.1 hc0; rw [ha0, hb0, hBit00]
  · refine ⟨by simp [hLen]; omega, by simp [hLen]; omega, hOp, fun c hc => ?_⟩
    have hc' : c < cells.length := by simp [hLen] at hc; exact hc
    have hC := hAll c hc'
    simp only [List.getElem_map, qcsgProduceCells, qcsgProduceCell, QcsgCellModel.toQssiCell,
      List.length_map]
    refine ⟨hC.1, hC.2.1, hC.2.2.1, hBitLe _ _, hC.2.2.2.1, hC.2.2.2.2.1,
      by rw [hC.2.2.2.2.2.1], fun hc0 => ?_, hC.2.2.2.2.2.2.2, trivial⟩
    obtain ⟨hu0, ha0, hb0⟩ := hC.2.2.2.2.2.2.1 hc0; exact ⟨hu0, ha0, hb0, by rw [ha0, hb0, hBit00]⟩
public theorem qcsg_produce_bool_3cells_set3_exact
    {cells : List QcsgCellModel} {op : Nat} {cellRegion : Nat → Set3}
    (hIn : QcsgCellsInputOk cells op)
    (hDisj : QssiCellsDisjoint cells.length cellRegion) :
    let prod := qcsgProduceCells op cells
    let A := qcsgSelectedCellsSet3 cells cellRegion (fun c => c.inA = 1)
    let B := qcsgSelectedCellsSet3 cells cellRegion (fun c => c.inB = 1)
    let K := qcsgSelectedCellsSet3 prod cellRegion (fun c => c.kept = 1)
    SetEq3 K (qssiSet3Op op A B) ∧ SetEq3 (Regularize K) (RegOp (qcsgBoolOpOfNat op) A B) := by
  have ⟨_, hQssiCells⟩ := qcsg_produce_bool_3cells_ok hIn
  have hQssi := qssi_3cell_boolean_set3_exact hQssiCells (by simp [qcsgProduceCells]; exact hDisj)
  have hKeq : SetEq3
      (qcsgSelectedCellsSet3 (qcsgProduceCells op cells) cellRegion (fun c => c.kept = 1))
      (qssiSelectedCellsSet3 ((qcsgProduceCells op cells).map QcsgCellModel.toQssiCell)
        cellRegion (fun c => c.kept = 1)) := fun p => by
    unfold qcsgSelectedCellsSet3 qssiSelectedCellsSet3; constructor
    · rintro ⟨c, hc, h, hp⟩; exact ⟨c, by simp [hc], by simp [QcsgCellModel.toQssiCell, h], hp⟩
    · rintro ⟨c, hc, h, hp⟩
      exact ⟨c, by simp at hc; exact hc, by simp [QcsgCellModel.toQssiCell] at h; exact h, hp⟩
  have hAeq : SetEq3 (qcsgSelectedCellsSet3 cells cellRegion (fun c => c.inA = 1))
      (qssiSelectedCellsSet3 ((qcsgProduceCells op cells).map QcsgCellModel.toQssiCell)
        cellRegion (fun c => c.inA = 1)) := fun p => by
    unfold qcsgSelectedCellsSet3 qssiSelectedCellsSet3; constructor
    · rintro ⟨c, hc, h, hp⟩
      exact ⟨c, by simp [qcsgProduceCells, hc], by simp [qcsgProduceCells, qcsgProduceCell,
        QcsgCellModel.toQssiCell, h], hp⟩
    · rintro ⟨c, hc, h, hp⟩
      exact ⟨c, (by simp [qcsgProduceCells] at hc; exact hc),
        (by simp [qcsgProduceCells, qcsgProduceCell, QcsgCellModel.toQssiCell] at h; exact h), hp⟩
  have hBeq : SetEq3 (qcsgSelectedCellsSet3 cells cellRegion (fun c => c.inB = 1))
      (qssiSelectedCellsSet3 ((qcsgProduceCells op cells).map QcsgCellModel.toQssiCell)
        cellRegion (fun c => c.inB = 1)) := fun p => by
    unfold qcsgSelectedCellsSet3 qssiSelectedCellsSet3; constructor
    · rintro ⟨c, hc, h, hp⟩
      exact ⟨c, by simp [qcsgProduceCells, hc], by simp [qcsgProduceCells, qcsgProduceCell,
        QcsgCellModel.toQssiCell, h], hp⟩
    · rintro ⟨c, hc, h, hp⟩
      exact ⟨c, (by simp [qcsgProduceCells] at hc; exact hc),
        (by simp [qcsgProduceCells, qcsgProduceCell, QcsgCellModel.toQssiCell] at h; exact h), hp⟩
  have hPoint : SetEq3
      (qcsgSelectedCellsSet3 (qcsgProduceCells op cells) cellRegion (fun c => c.kept = 1))
      (qssiSet3Op op (qcsgSelectedCellsSet3 cells cellRegion (fun c => c.inA = 1))
        (qcsgSelectedCellsSet3 cells cellRegion (fun c => c.inB = 1))) := fun p => by
    rw [hKeq p, hQssi p]; unfold qssiSet3Op
    by_cases h0 : op = 0
    · subst h0; simp only [↓reduceIte]; rw [hAeq p, hBeq p]
    · by_cases h1 : op = 1
      · subst h1; simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; rw [hAeq p, hBeq p]
      · simp only [h0, h1, ↓reduceIte]; rw [hAeq p, hBeq p]
  refine ⟨hPoint, fun p => (qc_regularize_congr hPoint p).trans ?_⟩
  unfold qcsgBoolOpOfNat qssiSet3Op
  by_cases h0 : op = 0
  · subst h0; rfl
  · by_cases h1 : op = 1
    · subst h1; simp [RegOp, RegInter]
    · simp [h0, h1, RegOp, RegDiff]
public theorem qcsg_produced_internal_walls_cancel
    {cells : List QcsgCellModel} {patches : List QcsgFacePatchModel} {nSurfs : Nat}
    (hIn : QcsgFacePatchesInputOk cells patches nSurfs)
    (fluxFn : QcsgFacePatchModel → CReal) :
    let upd := patches.map (qcsgUpdateFacePatch cells)
    (∀ (f : Nat) (hf : f < upd.length), QcsgFacePatchProducedOk cells nSurfs f (upd[f]'hf)) ∧
    qcsgTotalCellsFlux cells fluxFn upd = qcsgTotalBoundaryFlux fluxFn upd := by
  obtain ⟨_, _, _, _, _, _, hKeptLe, hPAll⟩ := hIn
  have hOne : ∀ (f : Nat) (hf : f < patches.length),
      QcsgFacePatchProducedOk cells nSurfs f (qcsgUpdateFacePatch cells (patches[f]'hf)) := by
    intro f hf; have hpf := hPAll f hf
    by_cases hEq : qcsgCellKept cells (patches[f]'hf).cellPos =
        qcsgCellKept cells (patches[f]'hf).cellNeg
    · rw [show qcsgUpdateFacePatch cells (patches[f]'hf) =
          { patches[f]'hf with onBoundary := 0, outOrient := 0 } by
        unfold qcsgUpdateFacePatch; simp only [hEq, ↓reduceIte]]
      unfold QcsgFacePatchProducedOk; dsimp only
      exact ⟨hpf, fun _ => ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => by omega, fun ⟨h1, h2⟩ => by omega⟩
    · by_cases hkn1 : qcsgCellKept cells (patches[f]'hf).cellNeg = 1
      · rw [show qcsgUpdateFacePatch cells (patches[f]'hf) =
            { patches[f]'hf with onBoundary := 1, outOrient := 1 } by
          unfold qcsgUpdateFacePatch; simp only [hEq, ↓reduceIte]; simp only [hkn1, ↓reduceIte]]
        unfold QcsgFacePatchProducedOk; dsimp only
        exact ⟨hpf, fun h => absurd h hEq, fun _ => ⟨rfl, rfl⟩, fun ⟨h1, _⟩ => by omega⟩
      · rw [show qcsgUpdateFacePatch cells (patches[f]'hf) =
            { patches[f]'hf with onBoundary := 1, outOrient := -1 } by
          unfold qcsgUpdateFacePatch; simp only [hEq, ↓reduceIte]; simp only [hkn1, ↓reduceIte]]
        unfold QcsgFacePatchProducedOk; dsimp only
        exact ⟨hpf, fun h => absurd h hEq, fun h => absurd h.1 hkn1, fun _ => ⟨rfl, rfl⟩⟩
  refine ⟨fun f hf => by simp only [List.getElem_map]; exact hOne f (by simp at hf; exact hf), ?_⟩
  have hFaceFlux : ∀ p ∈ patches.map (qcsgUpdateFacePatch cells),
      qcsgCellFaceFlux cells p (fluxFn p) = qcsgExtractedFaceFlux p (fluxFn p) := by
    intro p hmem; obtain ⟨f, hf, rfl⟩ := List.getElem_of_mem hmem
    have hOk := hOne f (by simp at hf; exact hf); have hcp := hOk.1.2.2.1; have hcn := hOk.1.2.2.2.1
    have hkpLe :
        qcsgCellKept cells ((patches.map (qcsgUpdateFacePatch cells))[f]'hf).cellPos ≤ 1 := by
      simp only [List.getElem_map]; unfold qcsgCellKept
      rw [List.getElem?_eq_getElem hcp]; exact hKeptLe _ hcp
    have hknLe :
        qcsgCellKept cells ((patches.map (qcsgUpdateFacePatch cells))[f]'hf).cellNeg ≤ 1 := by
      simp only [List.getElem_map]; unfold qcsgCellKept
      rw [List.getElem?_eq_getElem hcn]; exact hKeptLe _ hcn
    simp only [List.getElem_map] at hOk hkpLe hknLe ⊢
    obtain ⟨_, hEq, h10, h01⟩ := hOk; unfold qcsgCellFaceFlux qcsgExtractedFaceFlux
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hkpLe with hp0 | hp1 <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hknLe with hn0 | hn1
    · obtain ⟨hob, _⟩ := hEq (by omega)
      simp only [hp0, hn0, hob, Nat.zero_ne_one, ↓reduceIte]; exact CReal.add_zero 0
    · obtain ⟨hob, hor⟩ := h10 ⟨hn1, hp0⟩
      simp only [hp0, hn1, hob, hor, Nat.zero_ne_one, ↓reduceIte]; exact CReal.add_zero _
    · obtain ⟨hob, hor⟩ := h01 ⟨hn0, hp1⟩
      simp only [hp1, hn0, hob, hor, Nat.zero_ne_one, ↓reduceIte]; exact CReal.zero_add _
    · obtain ⟨hob, _⟩ := hEq (by omega)
      simp only [hp1, hn1, hob, Nat.zero_ne_one, ↓reduceIte]; exact CReal.add_neg_cancel _
  have hGo : ∀ (fs : List QcsgFacePatchModel),
      (∀ p ∈ fs, qcsgCellFaceFlux cells p (fluxFn p) = qcsgExtractedFaceFlux p (fluxFn p)) →
      qcsgTotalCellsFlux cells fluxFn fs = qcsgTotalBoundaryFlux fluxFn fs := by
    intro fs; induction fs with
    | nil => intro _; rfl
    | cons p rest ih =>
      intro hF; unfold qcsgTotalCellsFlux qcsgTotalBoundaryFlux
      rw [hF p List.mem_cons_self, ih (fun q hq => hF q (List.mem_cons_of_mem _ hq))]
  exact hGo _ hFaceFlux
public theorem qcsg_produced_branch_parity_even {branchId secFirst nCells nFaces : Nat}
    {slice : List QcsgSectorModel} {cells : List QcsgCellModel}
    {patches : List QcsgFacePatchModel}
    (hRing : QcsgDecomposeRingInputOk branchId secFirst nCells nFaces slice cells patches) :
    qcsgSliceBndCount slice cells % 2 = 0 := by
  obtain ⟨hDeg2, _, _, _, _, _, _, _, _, hKeptLe, hSecAll, hWrap⟩ := hRing
  let keptFn : Nat → Bool := fun c => qcsgCellKept cells c == 1
  let ring : List (Nat × Nat) := slice.map (fun s => (s.cellCw, s.cellCcw))
  have hFoldEq : ∀ (m : Nat) (_ : m ≤ slice.length), (slice.take m).foldl (fun acc s =>
        acc + if qcsgCellKept cells s.cellCw ≠ qcsgCellKept cells s.cellCcw then 1 else 0) 0 =
      qssiRingTransCountPrefix keptFn ring m := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m' ih =>
      intro hm; have hlt : m' < slice.length := by omega
      have hrm : m' < ring.length := by simp [ring]; omega
      rw [List.take_succ_eq_append_getElem hlt, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih (by omega), qssiRingTransCountPrefix, List.getElem?_eq_getElem hrm]
      have hrg : ring[m']'hrm = ((slice[m']'hlt).cellCw, (slice[m']'hlt).cellCcw) := by simp [ring]
      rw [hrg]
      have hcwLt : (slice[m']'hlt).cellCw < cells.length := by have := (hSecAll m' hlt).2.2.1; omega
      have hccwLt : (slice[m']'hlt).cellCcw < cells.length := by
        have := (hSecAll m' hlt).2.2.2.1; omega
      have hkcwLe : qcsgCellKept cells (slice[m']'hlt).cellCw ≤ 1 := by
        unfold qcsgCellKept; rw [List.getElem?_eq_getElem hcwLt]; exact hKeptLe _ hcwLt
      have hkccwLe : qcsgCellKept cells (slice[m']'hlt).cellCcw ≤ 1 := by
        unfold qcsgCellKept; rw [List.getElem?_eq_getElem hccwLt]; exact hKeptLe _ hccwLt
      congr 1
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hkcwLe with h1 | h1 <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hkccwLe with h2 | h2 <;> simp [keptFn, h1, h2]
  have hTot : qcsgSliceBndCount slice cells = qssiRingTransCount keptFn ring := by
    unfold qcsgSliceBndCount qssiRingTransCount
    have hRL : ring.length = slice.length := by simp [ring]
    rw [hRL, ← hFoldEq slice.length (Nat.le_refl _), List.take_length]
  rw [hTot]; apply qssi_cyclic_cell_parity_even keptFn ring
  refine ⟨by simp [ring]; exact hDeg2, fun k hkn => ?_, fun hlast h0 => ?_⟩
  · have hk' : k + 1 < slice.length := by simp [ring] at hkn; exact hkn
    simp only [ring, List.getElem_map]; exact ((hSecAll k (by omega)).2.2.2.2.2.2.2.2 hk').2
  · simp only [ring, List.length_map, List.getElem_map]; exact hWrap (by omega) (by omega)

/-! ## 5b. Watertight Cellular Pairing, `QssiAllOk` Lift, & Conditional Totality -/
private def QcsgPairsFresh (used : Nat → Prop) : List QcsgTwinPairModel → Prop
  | [] => True
  | pr :: rest => pr.secA ≠ pr.secB ∧ ¬ used pr.secA ∧ ¬ used pr.secB ∧
      QcsgPairsFresh (fun x => used x ∨ x = pr.secA ∨ x = pr.secB) rest
private theorem qcsgPairsFresh_mono {u1 u2 : Nat → Prop} {ps : List QcsgTwinPairModel}
    (hm : ∀ x, u1 x → u2 x) (h : QcsgPairsFresh u2 ps) : QcsgPairsFresh u1 ps := by
  induction ps generalizing u1 u2 with
  | nil => trivial
  | cons p r ih =>
    rcases h with ⟨hn, ha, hb, hr⟩
    exact ⟨hn, fun hx => ha (hm _ hx), fun hx => hb (hm _ hx),
      ih (fun x hx => hx.elim (fun h1 => Or.inl (hm _ h1)) Or.inr) hr⟩
private theorem qcsgTwinLookup_inv_of_fresh {used : Nat → Prop} {ps : List QcsgTwinPairModel}
    (hF : QcsgPairsFresh used ps) :
    ∀ idx j, qcsgTwinLookup ps idx = some j →
      ¬ used idx ∧ ¬ used j ∧ j ≠ idx ∧ qcsgTwinLookup ps j = some idx := by
  induction ps generalizing used with
  | nil => intro _ _ h; simp [qcsgTwinLookup] at h
  | cons pr rest ih =>
    rcases hF with ⟨hne, huA, huB, hR⟩; intro idx j hL; unfold qcsgTwinLookup at hL ⊢
    by_cases hA : idx = pr.secA
    · subst hA; simp only [↓reduceIte, Option.some.injEq] at hL; subst hL
      exact ⟨huA, huB, hne.symm, by simp [hne.symm]⟩
    · simp only [hA, ↓reduceIte] at hL
      by_cases hB : idx = pr.secB
      · subst hB; simp only [↓reduceIte, Option.some.injEq] at hL; subst hL
        exact ⟨huB, huA, hne, by simp⟩
      · simp only [hB, ↓reduceIte] at hL; obtain ⟨hni, hnj, hji, hinv⟩ := ih hR idx j hL
        have hjA : j ≠ pr.secA := fun h => hnj (Or.inr (Or.inl h))
        have hjB : j ≠ pr.secB := fun h => hnj (Or.inr (Or.inr h))
        exact ⟨fun h => hni (Or.inl h), fun h => hnj (Or.inl h), hji, by simp [hjA, hjB, hinv]⟩
private theorem qcsgFindFirstEnter_spec (slice : List QcsgSectorModel) (cells : List QcsgCellModel)
    (m : Nat) (hm : m ≤ slice.length) :
    let st := qcsgFindFirstEnter slice cells m
    (st < m ∧ ∃ hst : st < slice.length, qcsgCellKept cells (slice[st]'hst).cellCw = 0 ∧
      qcsgCellKept cells (slice[st]'hst).cellCcw = 1) ∨
    (st = slice.length ∧ ∀ (k : Nat) (hk : k < m),
      ¬ (qcsgCellKept cells (slice[k]'(by omega)).cellCw = 0 ∧
        qcsgCellKept cells (slice[k]'(by omega)).cellCcw = 1)) := by
  induction m with
  | zero => exact Or.inr ⟨rfl, fun _ hk => by omega⟩
  | succ m' ih =>
    dsimp only [qcsgFindFirstEnter]; rcases ih (by omega) with ⟨hLt, hst, h0, h1⟩ | ⟨hEq, hNone⟩
    · have hLt' : qcsgFindFirstEnter slice cells m' < slice.length := by omega
      rw [ite_eq_left hLt']; exact Or.inl ⟨by omega, hst, h0, h1⟩
    · have hm' : m' < slice.length := by omega
      have hNotLt : ¬ qcsgFindFirstEnter slice cells m' < slice.length := by omega
      rw [ite_eq_right hNotLt, List.getElem?_eq_getElem hm']
      by_cases hE : qcsgCellKept cells (slice[m']'hm').cellCw = 0 ∧
          qcsgCellKept cells (slice[m']'hm').cellCcw = 1
      · dsimp only; rw [ite_eq_left hE]; exact Or.inl ⟨by omega, hm', hE.1, hE.2⟩
      · dsimp only; rw [ite_eq_right hE]
        exact Or.inr ⟨rfl, fun k hk => if hkm : k = m' then hkm ▸ hE else hNone k (by omega)⟩
private theorem qcsg_no_enter_all_eq {slice : List QcsgSectorModel} {cells : List QcsgCellModel}
    (hDeg : 2 ≤ slice.length)
    (hBit : ∀ (k : Nat) (hk : k < slice.length),
      qcsgCellKept cells (slice[k]'hk).cellCw ≤ 1 ∧ qcsgCellKept cells (slice[k]'hk).cellCcw ≤ 1)
    (hLink : ∀ (k : Nat) (hk : k + 1 < slice.length),
      (slice[k]'(by omega)).cellCcw = (slice[k + 1]'hk).cellCw)
    (hWrap : (slice[slice.length - 1]'(by omega)).cellCcw = (slice[0]'(by omega)).cellCw)
    (hNoE : ∀ (k : Nat) (hk : k < slice.length), ¬ (qcsgCellKept cells (slice[k]'hk).cellCw = 0 ∧
        qcsgCellKept cells (slice[k]'hk).cellCcw = 1)) :
    ∀ (k : Nat) (hk : k < slice.length),
      qcsgCellKept cells (slice[k]'hk).cellCw = qcsgCellKept cells (slice[k]'hk).cellCcw := by
  have hZ : ∀ (j : Nat) (hj : j < slice.length), qcsgCellKept cells (slice[j]'hj).cellCw = 0 →
      ∀ (k : Nat) (hk : k < slice.length), j ≤ k → qcsgCellKept cells (slice[k]'hk).cellCw = 0 ∧
        qcsgCellKept cells (slice[k]'hk).cellCcw = 0 := by
    intro j hj h0 k hk hjk; induction k with
    | zero => have : j = 0 := by omega
              subst this; have := (hBit 0 hj).2; have := hNoE 0 hj; omega
    | succ k' ih =>
      by_cases hEq : j = k' + 1
      · subst hEq; have := (hBit (k' + 1) hk).2; have := hNoE (k' + 1) hk; omega
      · have hp := (ih (by omega) (by omega)).2; rw [hLink k' hk] at hp
        have := (hBit (k' + 1) hk).2; have := hNoE (k' + 1) hk; omega
  intro k hk; have hbk := hBit k hk; have hne := hNoE k hk
  refine Classical.byContradiction fun hDiff => ?_
  have h10 : qcsgCellKept cells (slice[k]'hk).cellCw = 1 ∧
      qcsgCellKept cells (slice[k]'hk).cellCcw = 0 := by omega
  have h00 : qcsgCellKept cells (slice[0]'(by omega)).cellCw = 1 :=
    Classical.byContradiction fun h0ne => by
      have := (hBit 0 (by omega)).1
      have := (hZ 0 (by omega) (by omega) k hk (Nat.zero_le _)).1; omega
  by_cases hLast : k + 1 = slice.length
  · have : k = slice.length - 1 := by omega
    subst this; rw [hWrap] at h10; omega
  · have hEnd := (hZ (k + 1) (by omega) (by rw [← hLink k (by omega)]; exact h10.2)
      (slice.length - 1) (by omega) (by omega)).2; rw [hWrap] at hEnd; omega
private def qcsgCircBndCount (slice : List QcsgSectorModel) (cells : List QcsgCellModel)
    (start : Nat) : Nat → Nat
  | 0 => 0
  | rem + 1 =>
    (match slice[(start + (slice.length - (rem + 1))) % slice.length]? with
      | none => 0
      | some s => if qcsgCellKept cells s.cellCw ≠ qcsgCellKept cells s.cellCcw then 1 else 0) +
    qcsgCircBndCount slice cells start rem
private theorem qcsgCircBndCount_eq_slice (slice : List QcsgSectorModel)
    (cells : List QcsgCellModel) {start : Nat} (hst : start < slice.length) :
    qcsgCircBndCount slice cells start slice.length = qcsgSliceBndCount slice cells := by
  let f : QcsgSectorModel → Nat := fun s =>
    if qcsgCellKept cells s.cellCw ≠ qcsgCellKept cells s.cellCcw then 1 else 0
  have hFA : ∀ (ls : List QcsgSectorModel) (a : Nat),
      ls.foldl (fun acc s => acc + f s) a = a + ls.foldl (fun acc s => acc + f s) 0 := by
    intro ls; induction ls with | nil => intro _; simp | cons x _ ih =>
      intro a; simp only [List.foldl_cons, Nat.zero_add]; rw [ih, ih (f x)]; omega
  have hMS : ∀ (ls : List QcsgSectorModel), (ls.map f).sum = ls.foldl (fun a s => a + f s) 0 := by
    intro ls; induction ls with | nil => rfl | cons x _ ih =>
      simp only [List.map_cons, List.sum_cons, List.foldl_cons, Nat.zero_add]; rw [hFA, ih]
  have hCirc : ∀ (m : Nat) (_ : m ≤ slice.length), qcsgCircBndCount slice cells start m =
      ((List.range m).map (fun r => match slice[(start + (slice.length - m + r)) % slice.length]?
        with | none => 0 | some s => f s)).sum := by
    intro m; induction m with | zero => intro _; rfl | succ m' ih =>
      intro hm; unfold qcsgCircBndCount; rw [ih (by omega), List.range_succ_eq_map, List.map_cons,
        List.sum_cons, List.map_map]; congr 1; congr 1; apply List.map_congr_left
      intro r _; simp only [Function.comp_apply]; congr 2; congr 1; omega
  rw [hCirc slice.length (Nat.le_refl _)]; unfold qcsgSliceBndCount; rw [← hMS slice]
  have hL : (List.range slice.length).map (fun r => match slice[(start + (slice.length -
      slice.length + r)) % slice.length]? with | none => 0 | some s => f s) =
      (slice.drop start).map f ++ (slice.take start).map f := by
    apply List.ext_getElem (by simp; omega); intro i hi1 _
    simp only [List.getElem_map, List.getElem_range]
    by_cases h1 : i < slice.length - start
    · have hI : (start + (slice.length - slice.length + i)) % slice.length = start + i := by
        rw [Nat.sub_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      rw [hI, List.getElem?_eq_getElem (by omega), List.getElem_append_left (by simp; omega)]; simp
    · have hI : (start + (slice.length - slice.length + i)) % slice.length =
          i - (slice.length - start) := by
        have hE : start + (slice.length - slice.length + i) =
            slice.length + (i - (slice.length - start)) := by omega
        rw [hE, Nat.add_mod_left, Nat.mod_eq_of_lt (by simp at hi1; omega)]
      rw [hI, List.getElem?_eq_getElem (by simp at hi1; omega),
        List.getElem_append_right (by simp; omega)]; simp
  rw [hL, List.sum_append, Nat.add_comm, ← List.sum_append, ← List.map_append]
  rw [List.take_append_drop]
private theorem qcsg_mod_step_ne {n st t1 t2 : Nat} (hst : st < n) (h12 : t1 < t2) (ht2 : t2 < n) :
    (st + t1) % n ≠ (st + t2) % n := by
  by_cases h1 : st + t1 < n <;> by_cases h2 : st + t2 < n
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]; omega
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
public theorem qcsg_cellular_pairing_watertight {branchId secFirst nCells nFaces : Nat}
    {slice : List QcsgSectorModel} {cells : List QcsgCellModel}
    {patches : List QcsgFacePatchModel}
    (hRing : QcsgDecomposeRingInputOk branchId secFirst nCells nFaces slice cells patches) :
    let pairs := qcsgPairBoundarySectors branchId secFirst slice cells
    2 * pairs.length = qcsgSliceBndCount slice cells ∧ (∀ pr ∈ pairs, pr.branchId = branchId ∧
      secFirst ≤ pr.secA ∧ pr.secA < secFirst + slice.length ∧
      secFirst ≤ pr.secB ∧ pr.secB < secFirst + slice.length ∧
      pr.secA ≠ pr.secB ∧ pr.sharedCell < nCells ∧ qcsgCellKept cells pr.sharedCell = 1) ∧
    (∀ idx j, qcsgTwinLookup pairs idx = some j → j ≠ idx ∧ qcsgTwinLookup pairs j = some idx) := by
  obtain ⟨hDeg2, _, _, _, _, hCLen, _, _, _, hKeptLe, hSecAll, hWrap⟩ := hRing
  have hBit : ∀ (k : Nat) (hk : k < slice.length), qcsgCellKept cells (slice[k]'hk).cellCw ≤ 1 ∧
      qcsgCellKept cells (slice[k]'hk).cellCcw ≤ 1 := by
    intro k hk; have hs := hSecAll k hk; have hcw : (slice[k]'hk).cellCw < cells.length := by omega
    have hccw : (slice[k]'hk).cellCcw < cells.length := by omega
    exact ⟨by unfold qcsgCellKept; rw [List.getElem?_eq_getElem hcw]; exact hKeptLe _ hcw,
           by unfold qcsgCellKept; rw [List.getElem?_eq_getElem hccw]; exact hKeptLe _ hccw⟩
  unfold qcsgPairBoundarySectors; dsimp only
  rcases qcsgFindFirstEnter_spec slice cells slice.length (Nat.le_refl _) with
    ⟨hStLt, _, hSt0, _⟩ | ⟨hStEq, hNoE⟩
  · simp only [hStLt, ↓reduceIte]; let st := qcsgFindFirstEnter slice cells slice.length
    have hAux : ∀ (rem : Nat) (_ : rem ≤ slice.length) (inW openSec openCell : Nat), inW ≤ 1 →
        qcsgCellKept cells (slice[(st + (slice.length - rem)) % slice.length]'(Nat.mod_lt _
          (by omega))).cellCw = inW →
        (inW = 1 → (∃ t0 < slice.length - rem, openSec = secFirst + (st + t0) % slice.length) ∧
          openCell < nCells ∧ qcsgCellKept cells openCell = 1) →
        let ps := qcsgPairWalkAux branchId secFirst slice cells
          ((st + (slice.length - rem)) % slice.length) inW openSec openCell rem
        2 * ps.length = inW + qcsgCircBndCount slice cells st rem ∧
        (∀ pr ∈ ps, pr.branchId = branchId ∧
          secFirst ≤ pr.secA ∧ pr.secA < secFirst + slice.length ∧
          secFirst ≤ pr.secB ∧ pr.secB < secFirst + slice.length ∧
          pr.secA ≠ pr.secB ∧ pr.sharedCell < nCells ∧ qcsgCellKept cells pr.sharedCell = 1) ∧
        QcsgPairsFresh (fun x =>
          (∃ t < slice.length - rem, x = secFirst + (st + t) % slice.length) ∧
          (inW = 1 → x ≠ openSec)) ps := by
      intro rem; induction rem with
      | zero =>
        intro _ inW _ _ _ hCw _
        have hCur : (st + (slice.length - 0)) % slice.length = st := by
          rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hStLt]
        simp only [hCur] at hCw
        have hSt0' : qcsgCellKept cells (slice[st]'hStLt).cellCw = 0 := hSt0
        exact ⟨by simp [qcsgPairWalkAux, qcsgCircBndCount]; omega,
          fun _ h => absurd h List.not_mem_nil, trivial⟩
      | succ rem' ih =>
        intro hrem inW openSec openCell hInLe hCw hOpen
        let cur := (st + (slice.length - (rem' + 1))) % slice.length
        have hCurLt : cur < slice.length := Nat.mod_lt _ (by omega)
        have hNxt : (if cur + 1 = slice.length then 0 else cur + 1) =
            (st + (slice.length - rem')) % slice.length := by
          rw [show st + (slice.length - rem') = st + (slice.length - (rem' + 1)) + 1 by omega,
            Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < slice.length)]
          change (if cur + 1 = slice.length then 0 else cur + 1) = (cur + 1) % slice.length
          by_cases hE : cur + 1 = slice.length
          · simp [hE]
          · simp only [hE, ↓reduceIte, Nat.mod_eq_of_lt (by omega : cur + 1 < slice.length)]
        have hLinkCur : (slice[cur]'hCurLt).cellCcw =
            (slice[(st + (slice.length - rem')) % slice.length]'(Nat.mod_lt _
              (by omega))).cellCw := by
          have hL0 : (slice[cur]'hCurLt).cellCcw = (slice[if cur + 1 = slice.length then 0 else
              cur + 1]'(by split <;> omega)).cellCw := by
            by_cases hE : cur + 1 = slice.length
            · simp only [hE, ↓reduceIte]; have hC : cur = slice.length - 1 := by omega
              simp only [hC]; exact hWrap (by omega) (by omega)
            · simp only [hE, ↓reduceIte]; exact ((hSecAll cur hCurLt).2.2.2.2.2.2.2.2 (by omega)).2
          simp only [hNxt] at hL0; exact hL0
        have hStepInj : ∀ t < slice.length - (rem' + 1), (st + t) % slice.length ≠ cur :=
          fun t ht => qcsg_mod_step_ne hStLt ht (by omega)
        rw [qcsgPairWalkAux, qcsgCircBndCount]
        have hGet : slice[(st + (slice.length - (rem' + 1))) % slice.length]? =
            some (slice[cur]'hCurLt) := List.getElem?_eq_getElem hCurLt
        simp only [hGet, show (if (st + (slice.length - (rem' + 1))) %
            slice.length + 1 = slice.length then 0 else (st + (slice.length - (rem' + 1))) %
            slice.length + 1) = (st + (slice.length - rem')) % slice.length from hNxt]
        have hbC := hBit cur hCurLt
        by_cases h01 : qcsgCellKept cells (slice[cur]'hCurLt).cellCw = 0 ∧
            qcsgCellKept cells (slice[cur]'hCurLt).cellCcw = 1
        · rw [ite_eq_left h01, ite_eq_left (by omega : qcsgCellKept cells
              (slice[cur]'hCurLt).cellCw ≠ qcsgCellKept cells (slice[cur]'hCurLt).cellCcw)]
          have hIn0 : inW = 0 := by rw [← hCw]; exact h01.1
          have hNcw : qcsgCellKept cells (slice[(st + (slice.length - rem')) %
              slice.length]'(Nat.mod_lt _ (by omega))).cellCw = 1 := by rw [← hLinkCur]; exact h01.2
          have hRec := ih (by omega) 1 (secFirst + cur) (slice[cur]'hCurLt).cellCcw (by omega) hNcw
            (fun _ => ⟨⟨slice.length - (rem' + 1), by omega, rfl⟩,
              (hSecAll cur hCurLt).2.2.2.1, h01.2⟩)
          have hRecL := hRec.1; dsimp only [cur] at hRecL ⊢
          exact ⟨by omega, hRec.2.1, qcsgPairsFresh_mono (fun x ⟨⟨t, ht, hx⟩, _⟩ =>
            ⟨⟨t, by omega, hx⟩, fun _ hEq => hStepInj t ht (by omega)⟩) hRec.2.2⟩
        · rw [ite_eq_right h01]
          by_cases h10 : qcsgCellKept cells (slice[cur]'hCurLt).cellCw = 1 ∧
              qcsgCellKept cells (slice[cur]'hCurLt).cellCcw = 0
          · rw [ite_eq_left h10, ite_eq_left (by omega : qcsgCellKept cells
                (slice[cur]'hCurLt).cellCw ≠ qcsgCellKept cells (slice[cur]'hCurLt).cellCcw)]
            have hIn1 : inW = 1 := by rw [← hCw]; exact h10.1
            obtain ⟨⟨t0, ht0, hOs⟩, hOcLt, hOcK⟩ := hOpen hIn1
            have hNcw : qcsgCellKept cells (slice[(st + (slice.length - rem')) %
                slice.length]'(Nat.mod_lt _ (by omega))).cellCw = 0 := by
              rw [← hLinkCur]; exact h10.2
            have hRec := ih (by omega) 0 0 0 (by omega) hNcw (fun h => absurd h (by decide))
            have hNeAB : openSec ≠ secFirst + cur := fun h => hStepInj t0 ht0 (by omega)
            have hSubLt : slice.length - (rem' + 1) < slice.length - rem' := by omega
            have hT0Lt : t0 < slice.length - rem' := by omega
            dsimp only [QcsgPairsFresh]
            refine ⟨by simp only [List.length_cons]; have := hRec.1; omega, fun pr hmem => ?_,
              hNeAB, fun ⟨_, hne⟩ => hne hIn1 rfl, fun ⟨⟨t, ht, hx⟩, _⟩ => hStepInj t ht (by omega),
              qcsgPairsFresh_mono (fun x hx => by
                rcases hx with ⟨⟨t, ht, hxt⟩, _⟩ | rfl | rfl
                · exact ⟨⟨t, by omega, hxt⟩, fun h => absurd h (by decide)⟩
                · exact ⟨⟨t0, hT0Lt, hOs⟩, fun h => absurd h (by decide)⟩
                · exact ⟨⟨slice.length - (rem' + 1), hSubLt, rfl⟩,
                    fun h => absurd h (by decide)⟩) hRec.2.2⟩
            rcases List.mem_cons.mp hmem with rfl | hmr
            · dsimp only; have := Nat.mod_lt (st + t0) (by omega : 0 < slice.length)
              exact ⟨rfl, by omega, by omega, by omega, by omega, hNeAB, hOcLt, hOcK⟩
            · exact hRec.2.1 pr hmr
          · have hEqC : qcsgCellKept cells (slice[cur]'hCurLt).cellCw =
                qcsgCellKept cells (slice[cur]'hCurLt).cellCcw := by omega
            rw [ite_eq_right h10, ite_eq_right (fun h => h hEqC)]
            have hNcw : qcsgCellKept cells (slice[(st + (slice.length - rem')) %
                slice.length]'(Nat.mod_lt _ (by omega))).cellCw = inW := by
              rw [← hLinkCur, ← hEqC]; exact hCw
            have hRec := ih (by omega) inW openSec openCell hInLe hNcw
              (fun h1 => let ⟨⟨t0, ht0, hOs⟩, hO⟩ := hOpen h1; ⟨⟨t0, by omega, hOs⟩, hO⟩)
            exact ⟨by omega, hRec.2.1, qcsgPairsFresh_mono
              (fun x ⟨⟨t, ht, hxt⟩, hne⟩ => ⟨⟨t, by omega, hxt⟩, hne⟩) hRec.2.2⟩
    have hMod0 : (st + (slice.length - slice.length)) % slice.length = st := by
      rw [Nat.sub_self, Nat.add_zero, Nat.mod_eq_of_lt hStLt]
    have h0 := hAux slice.length (Nat.le_refl _) 0 0 0 (by omega)
      (by simp only [hMod0]; exact hSt0) (fun h => absurd h (by decide))
    dsimp only at h0; rw [hMod0] at h0; dsimp only [st] at h0
    rw [qcsgCircBndCount_eq_slice slice cells hStLt] at h0
    exact ⟨by omega, h0.2.1, fun idx j hL =>
      let ⟨_, _, hji, hinv⟩ := qcsgTwinLookup_inv_of_fresh h0.2.2 idx j hL; ⟨hji, hinv⟩⟩
  · simp only [hStEq, Nat.lt_irrefl, ↓reduceIte]
    have hAllEq := qcsg_no_enter_all_eq hDeg2 hBit
      (fun k hk => ((hSecAll k (by omega)).2.2.2.2.2.2.2.2 hk).2) (hWrap (by omega) (by omega)) hNoE
    have hZ : qcsgSliceBndCount slice cells = 0 := by
      unfold qcsgSliceBndCount
      have hGo : ∀ (m : Nat) (_ : m ≤ slice.length), (slice.take m).foldl (fun acc s =>
          acc + if qcsgCellKept cells s.cellCw ≠ qcsgCellKept cells s.cellCcw then 1 else 0)
          0 = 0 := by
        intro m; induction m with | zero => intro _; rfl | succ m' ih =>
          intro _; rw [List.take_succ_eq_append_getElem (by omega), List.foldl_append,
            List.foldl_cons, List.foldl_nil, ih (by omega), hAllEq m' (by omega)]; simp
      rw [← List.take_length (l := slice)]; exact hGo slice.length (Nat.le_refl _)
    exact ⟨by simp [hZ], fun _ h => absurd h List.not_mem_nil,
      fun _ _ h => by simp [qcsgTwinLookup] at h⟩
public theorem qcsg_produced_satisfies_qssiAllOk
    {meta_ : QcsgGraphMetaModel} {surfs : List QcsgSurfModel} {branches : List QcsgBranchModel}
    {sectors : List QcsgSectorModel} {cells : List QcsgCellModel}
    {patches : List QcsgFacePatchModel}
    (hG : QcsgProducedGraphOk meta_ surfs branches sectors cells patches) :
    let qMeta : QssiCertMetaModel :=
      { nSurfs := surfs.length, nVerts := branches.length, nBranches := branches.length,
        nSectors := sectors.length, nCells := cells.length, nFaces := patches.length,
        op := meta_.op, flags := qssiCertActiveFlag, pad0 := 0, pad1 := 0 }
    let qSurfs := surfs.map QcsgSurfModel.toQssiSurf
    let qVerts : List QssiVertModel := branches.map fun br =>
      { vertId := br.branchId, expectedDeg := 2, critKind := 0, flags := qssiVertRequiredFlags,
        surfA := br.surfA, surfB := br.surfB, algDeg := 1, pad := 0 }
    let qBranches : List QssiBranchModel := branches.map fun br =>
      { branchId := br.branchId, surfA := br.surfA, surfB := br.surfB,
        v0 := br.branchId, v1 := br.branchId, uvCurveA := br.branchId + 1,
        uvCurveB := br.branchId + 1,
        flags := if br.isTangent = 1 then qssiBrTangentFlags else qssiBrRequiredFlags,
        tLo := 0, tHi := 1, sectorFirst := br.sectorFirst, sectorDeg := br.sectorDeg }
    let qSectors := sectors.map fun s =>
      s.toQssiSector ((patches[s.faceId]?.map (·.surfId)).getD 0) qssiSecActiveFlag
    let qCells := cells.map QcsgCellModel.toQssiCell
    let qFaces := patches.map (QcsgFacePatchModel.toQssiFace cells)
    QssiAllOk qMeta qSurfs qVerts qBranches qSectors qCells qFaces := by
  obtain ⟨_, _, _, _, _, hOpLe, _, hSLo, hSHi, hBLo, hBHi, hSecLo, hSecHi, hCLo, hCHi, hFLo, hFHi,
    hSAll, hCellsOk, hPAll, hBAll, hBPref⟩ := hG
  dsimp only; unfold QssiAllOk
  let mkBr : QcsgBranchModel → QssiBranchModel := fun br =>
    { branchId := br.branchId, surfA := br.surfA, surfB := br.surfB,
      v0 := br.branchId, v1 := br.branchId, uvCurveA := br.branchId + 1,
      uvCurveB := br.branchId + 1,
      flags := if br.isTangent = 1 then qssiBrTangentFlags else qssiBrRequiredFlags,
      tLo := 0, tHi := 1, sectorFirst := br.sectorFirst, sectorDeg := br.sectorDeg }
  have hPrefEq : ∀ n,
      qssiSectorPrefixSum (branches.map mkBr) n = qcsgBranchSectorPrefix branches n := by
    intro n; induction n with | zero => rfl | succ n' ih =>
      unfold qssiSectorPrefixSum qcsgBranchSectorPrefix; rw [ih, List.getElem?_map]
      cases branches[n']? <;> rfl
  have hIncDeg : ∀ v (_ : v < branches.length), qssiIncidentDeg (branches.map mkBr) v = 2 := by
    intro v hv; unfold qssiIncidentDeg; rw [List.length_map]
    have hGo : ∀ n (_ : n ≤ branches.length),
        qssiIncidentDegPrefix (branches.map mkBr) v n = if v < n then 2 else 0 := by
      intro n; induction n with | zero => intro _; rfl | succ n' ih =>
        intro hn; unfold qssiIncidentDegPrefix; rw [ih (by omega), List.getElem?_map,
          List.getElem?_eq_getElem (by omega : n' < branches.length), Option.map_some]
        dsimp only [mkBr]; rw [(hBAll n' (by omega)).1]
        by_cases hE : n' = v
        · subst hE; simp
        · by_cases hlt : v < n' <;> simp [hlt, hE, show v < n' + 1 ↔ v < n' by omega]
    rw [hGo branches.length (Nat.le_refl _)]; simp [hv]
  have hSurfsOk : QssiSurfsOk (surfs.map QcsgSurfModel.toQssiSurf) := by
    refine ⟨by simp; omega, by simp; exact hSHi, fun i hi => ?_⟩
    have hi' : i < surfs.length := by simp at hi; exact hi
    obtain ⟨hId, hOk⟩ := hSAll i hi'; simp only [List.getElem_map]
    obtain ⟨hkLe, hSol, _, hDenP, hDenL, _, _, _, _, _, _, _, hPl, hCy, hCo, hSp, hTo⟩ := hOk
    unfold QssiSurfEntryOk QcsgSurfModel.toQssiSurf qssiCoordBounded qssiMaxCoord
      qssiMaxCoordNat qcsgMaxDenom at *
    dsimp only; have hFl :
        (if (surfs[i]'hi').inward = 1 then (3#32 : BitVec 32) else 1#32) = qssiSurfActiveFlag ∨
        (if (surfs[i]'hi').inward = 1 then (3#32 : BitVec 32) else 1#32) = 3#32 := by
      by_cases h : (surfs[i]'hi').inward = 1 <;> simp [h, qssiSurfActiveFlag]
    by_cases h0 : (surfs[i]'hi').kind = qssiSurfPlane
    · obtain ⟨hax, hay, haz, hnz, _, _⟩ := hPl h0
      unfold qcsgInPlaneAxisBound qcsgPlaneAxisBound at *
      simp only [h0, ↓reduceIte]; exact ⟨hId, by decide, hSol, hFl, by omega, by omega, by omega,
        by omega, by omega, hDenP, hDenL, fun _ => hnz, fun h => by rcases h with h | h <;> simp
          [qssiSurfPlane, qssiSurfCylinder, qssiSurfSphere] at h,
        fun h => by simp [qssiSurfPlane, qssiSurfCone] at h,
        fun h => by simp [qssiSurfPlane, qssiSurfTorus] at h⟩
    · by_cases h1 : (surfs[i]'hi').kind = qssiSurfCylinder
      · obtain ⟨hax, hay, haz, hnz, _, hp1u, _⟩ := hCy h1
        unfold qcsgInQuadAxisBound qcsgQuadAxisBound qcsgEvalBound at *
        simp only [h1, show qssiSurfCylinder ≠ qssiSurfPlane by decide, ↓reduceIte]
        exact ⟨hId, by decide, hSol, hFl, by omega, by omega, by omega, by omega, by omega, hDenP,
          hDenL, fun _ => hnz, fun _ => by omega,
          fun h => by simp [qssiSurfCylinder, qssiSurfCone] at h,
          fun h => by simp [qssiSurfCylinder, qssiSurfTorus] at h⟩
      · by_cases h2 : (surfs[i]'hi').kind = qssiSurfCone
        · obtain ⟨hax, hay, haz, hnz, _, hp1u, _, hp2u⟩ := hCo h2
          unfold qcsgInQuadAxisBound qcsgQuadAxisBound at *
          simp only [h2, show qssiSurfCone ≠ qssiSurfPlane by decide, ↓reduceIte]
          exact ⟨hId, by decide, hSol, hFl, by omega, by omega, by omega, by omega, by omega, hDenP,
            hDenL, fun _ => hnz, fun h => by rcases h with h | h <;> simp [qssiSurfCone,
              qssiSurfCylinder, qssiSurfSphere] at h,
            fun _ => by omega, fun h => by simp [qssiSurfCone, qssiSurfTorus] at h⟩
        · by_cases h3 : (surfs[i]'hi').kind = qssiSurfSphere
          · obtain ⟨_, _, _, _, hp1u, _⟩ := hSp h3; unfold qcsgEvalBound at hp1u
            simp only [h3, show qssiSurfSphere ≠ qssiSurfPlane by decide, ↓reduceIte]
            exact ⟨hId, by decide, hSol, hFl, by omega, by omega, by omega, by omega, by omega,
              hDenP, hDenL, fun h => absurd rfl h, fun _ => by omega,
              fun h => by simp [qssiSurfSphere, qssiSurfCone] at h,
              fun h => by simp [qssiSurfSphere, qssiSurfTorus] at h⟩
          · have h4 : (surfs[i]'hi').kind = qssiSurfTorus := by
              unfold qssiSurfPlane qssiSurfCylinder qssiSurfCone qssiSurfSphere qssiSurfTorus at *
              omega
            obtain ⟨hax, hay, haz, hun, _, _, hp1u⟩ := hTo h4
            unfold qcsgInQuadAxisBound qcsgQuadAxisBound qcsgEvalBound at *
            have hnz : (surfs[i]'hi').ax ≠ 0 ∨ (surfs[i]'hi').ay ≠ 0 ∨ (surfs[i]'hi').az ≠ 0 :=
              Classical.byContradiction fun h => by
                have h1 : (surfs[i]'hi').ax = 0 := Classical.byContradiction (h ∘ Or.inl)
                have h2 : (surfs[i]'hi').ay = 0 := Classical.byContradiction (h ∘ Or.inr ∘ Or.inl)
                have h3 : (surfs[i]'hi').az = 0 := Classical.byContradiction (h ∘ Or.inr ∘ Or.inr)
                simp [h1, h2, h3] at hun
            simp only [h4, show qssiSurfTorus ≠ qssiSurfPlane by decide, ↓reduceIte]
            exact ⟨hId, by decide, hSol, hFl, by omega, by omega, by omega, by omega, by omega,
              hDenP, hDenL, fun _ => hnz, fun h => by rcases h with h | h <;> simp [qssiSurfTorus,
                qssiSurfCylinder, qssiSurfSphere] at h,
              fun h => by simp [qssiSurfTorus, qssiSurfCone] at h, fun _ => by omega⟩
  refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, hOpLe, rfl, hSurfsOk,
    ?_, ?_, ?_, ?_⟩
  · refine ⟨by simp; exact hBLo, by simp; exact hBHi, by simp; exact hBLo, by simp; exact hBHi,
      by simp; exact hSLo, by simp; exact hSHi, by simp; exact hSecLo, by simp; exact hSecHi,
      fun b hb => ?_, by rw [hPrefEq]; simp [hBPref],
      by simp; exact hBLo, by simp; exact hBHi, by simp; exact hBLo, by simp; exact hBHi,
      by simp; exact hSLo, by simp; exact hSHi, fun v hv => ?_⟩
    · have hb' : b < branches.length := by simp at hb; exact hb
      obtain ⟨hId, hA, hB, hAB, _, hSf, hSd, hEnd, _⟩ := hBAll b hb'
      simp only [List.getElem_map, List.length_map]
      exact ⟨hId, hA, hB, hAB, by omega, by omega, by omega, by omega,
        by by_cases ht : (branches[b]'hb').isTangent = 1 <;> simp [ht],
        by unfold qssiCoordBounded qssiMaxCoord; omega,
        by unfold qssiCoordBounded qssiMaxCoord; omega, by omega,
        by rw [hPrefEq]; exact hSf, hSd, hEnd⟩
    · have hv' : v < branches.length := by simp at hv; exact hv
      obtain ⟨hId, hA, hB, hAB, _⟩ := hBAll v hv'; simp only [List.getElem_map, List.length_map]
      have hDeg2 := hIncDeg v hv'
      exact ⟨hId, by decide, by decide, by decide, trivial, hA, hB, hAB, by decide, by decide,
        by simp; exact hBLo, by simp; exact hBHi, hDeg2, by rw [hDeg2]; decide, by rw [hDeg2]⟩
  · refine ⟨by simp; exact hBLo, by simp; exact hBHi, by simp; exact hSecLo, by simp; exact hSecHi,
      by simp; exact hCLo, by simp; exact hCHi, by simp; exact hFLo, by simp; exact hFHi,
      fun b hb => ?_, by rw [hPrefEq]; simp [hBPref]⟩
    have hb' : b < branches.length := by simp at hb; exact hb
    obtain ⟨hId, _, _, _, _, hSf, hSd, hEnd, hRing⟩ := hBAll b hb'
    simp only [List.getElem_map, List.length_map]
    refine ⟨by rw [hPrefEq]; exact hSf, hSd, hEnd, hSd,
      by unfold qcsgMaxSectors qssiMaxSectors at *; omega,
      by simp; exact hEnd, by simp; exact hSecHi, hCLo, hCHi, hFLo, hFHi,
      fun k hk hidx => ?_, fun hlast h0 => ?_⟩
    · have hidx' : (branches[b]'hb').sectorFirst + k < sectors.length := by simp at hidx; exact hidx
      have hs := hRing.2.2.2.2.2.2.2.2.1 k hk hidx'; simp only [List.getElem_map]
      refine ⟨by dsimp [QcsgSectorModel.toQssiSector]; exact hs.1.trans hId, hs.2.1, hs.2.2.1,
        hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, Or.inl rfl,
        (qcsgSectorJetValid_iff_qssi _ _ _).mp hs.2.2.2.2.2.2.1, fun hkn hidx2 => ?_⟩
      have hidx2' : (branches[b]'hb').sectorFirst + k + 1 < sectors.length := by
        simp at hidx2; exact hidx2
      have hnx := hs.2.2.2.2.2.2.2.2 hkn hidx2'
      exact ⟨(qcsgSectorJetLt_iff_qssi _ _ _ _ _ _).mp hnx.1, hnx.2⟩
    · simp only [List.getElem_map]
      exact hRing.2.2.2.2.2.2.2.2.2.1 (by simp at hlast; exact hlast) (by simp at h0; exact h0)
  · have hCOk : QssiCellsOk (cells.map QcsgCellModel.toQssiCell) meta_.op := by
      obtain ⟨⟨h1, h2, h3, hCIn⟩, hCK⟩ := hCellsOk
      refine ⟨by simp; exact h1, by simp; exact h2, h3, fun c hc => ?_⟩
      have hc' : c < cells.length := by simp at hc; exact hc
      obtain ⟨hId, hA, hB, hU, hCmp, hFl, h0, hN0⟩ := hCIn c hc'; obtain ⟨hKe, hK0⟩ := hCK c hc'
      simp only [List.getElem_map, List.length_map, QcsgCellModel.toQssiCell]
      have hKeLe : (cells[c]'hc').kept ≤ 1 := by
        rw [hKe]; unfold qssiBoolOpBit; repeat (first | split | omega)
      exact ⟨hId, hA, hB, hKeLe, hU, hCmp, by rw [hFl],
        fun hc0 => ⟨(h0 hc0).1, (h0 hc0).2.1, (h0 hc0).2.2, hK0 hc0⟩, hN0, hKe⟩
    refine ⟨hCOk, by simp; exact hFLo, by simp; exact hFHi,
      by simp; exact hSLo, by simp; exact hSHi, fun f hf => ?_⟩
    have hf' : f < patches.length := by simp at hf; exact hf
    obtain ⟨⟨hId, hSid, hCp, hCn, hNe, _, hUv⟩, hEq, h10, h01⟩ := hPAll f hf'
    simp only [List.getElem_map, List.length_map, QcsgFacePatchModel.toQssiFace]
    have hKLe : ∀ c (hc : c < cells.length), qcsgCellKept cells c ≤ 1 := fun c hc => by
      unfold qcsgCellKept; rw [List.getElem?_eq_getElem hc]; dsimp only
      rw [(hCellsOk.2 _ hc).1]; unfold qssiBoolOpBit; repeat (first | split | omega)
    have hKpLe := hKLe _ hCp; have hKnLe := hKLe _ hCn
    have hObLe : (patches[f]'hf').onBoundary ≤ 1 := by
      by_cases he : qcsgCellKept cells (patches[f]'hf').cellPos =
          qcsgCellKept cells (patches[f]'hf').cellNeg
      · rw [(hEq he).1]; omega
      · by_cases hn1 : qcsgCellKept cells (patches[f]'hf').cellNeg = 1
        · rw [(h10 ⟨hn1, by omega⟩).1]; omega
        · rw [(h01 ⟨by omega, by omega⟩).1]; omega
    refine ⟨hId, hSid, by simp; exact hCp, by simp; exact hCn, hNe, hObLe,
      by dsimp only; split <;> omega, hUv,
      by dsimp only; split <;> simp [qssiFaceCancelledFlags, qssiFaceActiveFlag], fun _ _ => ?_⟩
    simp only [List.getElem_map, QcsgCellModel.toQssiCell]
    have hKpE : (cells[(patches[f]'hf').cellPos]'hCp).kept = qcsgCellKept cells
        (patches[f]'hf').cellPos := by unfold qcsgCellKept; rw [List.getElem?_eq_getElem hCp]
    have hKnE : (cells[(patches[f]'hf').cellNeg]'hCn).kept = qcsgCellKept cells
        (patches[f]'hf').cellNeg := by unfold qcsgCellKept; rw [List.getElem?_eq_getElem hCn]
    rw [hKpE, hKnE]; refine ⟨fun he => ?_, fun hne => ?_⟩
    · obtain ⟨hob, _⟩ := hEq he
      exact ⟨hob, by simp [hob], fun h1 => by simp [he.symm, h1], fun h0 => by simp [he.symm, h0]⟩
    · by_cases hn1 : qcsgCellKept cells (patches[f]'hf').cellNeg = 1
      · have hp0 : qcsgCellKept cells (patches[f]'hf').cellPos = 0 := by omega
        obtain ⟨hob, hor⟩ := h10 ⟨hn1, hp0⟩; exact ⟨hob, by simp [hob, hor, hp0], by simp [hp0]⟩
      · have hp1 : qcsgCellKept cells (patches[f]'hf').cellPos = 1 := by omega
        have hn0 : qcsgCellKept cells (patches[f]'hf').cellNeg = 0 := by omega
        obtain ⟨hob, hor⟩ := h01 ⟨hn0, hp1⟩; exact ⟨hob, by simp [hob, hor, hp1], by simp [hn0]⟩
  · refine ⟨by simp; exact hBLo, by simp; exact hBHi, by simp; exact hSecLo, by simp; exact hSecHi,
      by simp; exact hFLo, by simp; exact hFHi, fun b hb => ?_, by rw [hPrefEq]; simp [hBPref]⟩
    have hb' : b < branches.length := by simp at hb; exact hb
    obtain ⟨_, _, _, _, _, hSf, hSd, hEnd, hRing⟩ := hBAll b hb'
    simp only [List.getElem_map, List.length_map]
    refine ⟨by rw [hPrefEq]; exact hSf, hSd, hEnd, by simp; exact hSecLo, by simp; exact hSecHi,
      by simp; exact hFLo, by simp; exact hFHi, hSd, by simp; exact hEnd, fun k hk hidx => ?_, ?_⟩
    · have hidx' : (branches[b]'hb').sectorFirst + k < sectors.length := by simp at hidx; exact hidx
      have hs := hRing.2.2.2.2.2.2.2.2.1 k hk hidx'
      simp only [List.getElem_map, List.length_map, QcsgSectorModel.toQssiSector]
      refine ⟨hs.2.1, fun hf => ?_⟩
      have hfc := hs.2.2.2.2.2.2.2.1 hf
      simp only [List.getElem?_eq_getElem hf, Option.map_some, Option.getD_some,
        QcsgFacePatchModel.toQssiFace]
      exact ⟨trivial, hfc.1, hs.2.2.2.2.2.1, hfc.2.1, hfc.2.2.1, hfc.2.2.2⟩
    · unfold qssiBranchBndCount
      have hSumEq : ∀ m, qssiBranchBndCountPrefix (sectors.map fun s => s.toQssiSector
            ((patches[s.faceId]?.map (·.surfId)).getD 0) qssiSecActiveFlag)
          (patches.map (QcsgFacePatchModel.toQssiFace cells)) (branches[b]'hb').sectorFirst m =
        (List.range m).foldl (fun acc k => match sectors[(branches[b]'hb').sectorFirst + k]? with
          | none => acc
          | some s => match patches[s.faceId]? with | none => acc | some fc => acc + fc.onBoundary)
          0 := by
        intro m; induction m with | zero => rfl | succ m' ih =>
          unfold qssiBranchBndCountPrefix; rw [ih, List.range_succ, List.foldl_append,
            List.foldl_cons, List.foldl_nil, List.getElem?_map]
          cases sectors[(branches[b]'hb').sectorFirst + m']? with | none => rfl | some s =>
            simp only [Option.map_some, QcsgSectorModel.toQssiSector, List.getElem?_map]
            cases patches[s.faceId]? <;> simp [QcsgFacePatchModel.toQssiFace]
      rw [hSumEq]; exact hRing.2.2.2.2.2.2.2.2.2.2
public theorem qcsg_produce_total_of_wf
    {sa sb : QcsgSurfModel} {op branchId secFirst nSurfs nCells nFaces : Nat}
    {cells : List QcsgCellModel} {patches : List QcsgFacePatchModel}
    {slice : List QcsgSectorModel}
    (hCells : QcsgCellsInputOk cells op)
    (_hPatches : QcsgFacePatchesInputOk (qcsgProduceCells op cells) patches nSurfs)
    (hRing : QcsgDecomposeRingInputOk branchId secFirst nCells nFaces slice
      (qcsgProduceCells op cells) (patches.map (qcsgUpdateFacePatch (qcsgProduceCells op cells)))) :
    let cells' := qcsgProduceCells op cells; let outFaces := qcsgExtractOutFaces cells' patches
    let pairs := qcsgPairBoundarySectors branchId secFirst slice cells'
    (QcsgSurfOk sa → QcsgSurfOk sb → (qcsgClassifySsiPair sa sb).ssiKind ≤ qcsgSsiQuarticSpace) ∧
    QcsgCellsProducedOk cells' op ∧ outFaces.length ≤ patches.length ∧
    pairs.length ≤ slice.length / 2 ∧ qcsgSliceBndCount slice cells' % 2 = 0 := by
  have hSsiLe : ∀ (p q : QcsgSurfModel),
      (qcsgClassifySsiPair p q).ssiKind ≤ qcsgSsiQuarticSpace := by
    intro p q; unfold qcsgClassifySsiPair qcsgClassifyPlaneQuadric qcsgClassifyCurvedPair
      qcsgSsiQuarticSpace qcsgSsiEmpty qcsgSsiCoincident qcsgSsiTangentPt qcsgSsiTangentLine
      qcsgSsiLine qcsgSsiConicCircle qcsgSsiConicEllipse qcsgSsiConicParabola qcsgSsiConicHyperbola
    repeat (first | split | dsimp only | omega)
  have hOutLe : ∀ (cs : List QcsgCellModel) (ps : List QcsgFacePatchModel) (i : Nat),
      (qcsgExtractOutFacesAux cs ps i).length ≤ ps.length := by
    intro cs ps; induction ps with | nil => intro _; exact Nat.le_refl _ | cons _ _ ih =>
      intro i; unfold qcsgExtractOutFacesAux; dsimp only; split
      · exact Nat.le_trans (ih i) (Nat.le_succ _)
      · exact Nat.succ_le_succ (ih (i + 1))
  have hBndLe : ∀ (ls : List QcsgSectorModel) (cs : List QcsgCellModel) (a : Nat),
      ls.foldl (fun acc s => acc + if qcsgCellKept cs s.cellCw ≠ qcsgCellKept cs s.cellCcw then 1
        else 0) a ≤ a + ls.length := by
    intro ls cs; induction ls with | nil => intro _; simp | cons s _ ih =>
      intro a; simp only [List.foldl_cons, List.length_cons]
      have h := ih (a + if qcsgCellKept cs s.cellCw ≠ qcsgCellKept cs s.cellCcw then 1 else 0)
      by_cases hne : qcsgCellKept cs s.cellCw ≠ qcsgCellKept cs s.cellCcw
      · rw [ite_eq_left hne] at h ⊢; omega
      · rw [ite_eq_right hne] at h ⊢; omega
  have hPair := qcsg_cellular_pairing_watertight hRing
  have hBnd := hBndLe slice (qcsgProduceCells op cells) 0
  exact ⟨fun _ _ => hSsiLe sa sb, (qcsg_produce_bool_3cells_ok hCells).1,
    hOutLe _ _ 0, by unfold qcsgSliceBndCount at hPair; omega,
    qcsg_produced_branch_parity_even hRing⟩

/-! ## 6. `<= std3` Compile-Time Axiom Guards (`100%` of Public Declarations) -/
#assert_std3 qcsg_surfEvalRaw_in_i64
#assert_std3 qcsg_evalSurfGrad_in_i64
#assert_std3 qcsg_sectorJet_cross_in_i64
#assert_std3 qcsg_surfEvalRealRaw_eq_ofRat
#assert_std3 qcsg_eval_surf_sign_exact
#assert_std3 qcsg_eval_surf_grad_exact
#assert_std3 qcsg_point_in_analytic_solid_exact
#assert_std3 qcsg_classify_ssi_empty_disjoint
#assert_std3 qcsg_classify_ssi_conic_exact
#assert_std3 qcsgSectorJetLt_iff_qssi
#assert_std3 qcsgSectorJetValid_iff_qssi
#assert_std3 qcsgSectorJetLt_irrefl
#assert_std3 qcsgSectorJetLt_asymm
#assert_std3 qcsgSectorJetLt_trans
#assert_std3 qcsgSectorJetCmp_iff
#assert_std3 qcsgListSwapAdj
#assert_std3 qcsgListSwapAdj_length
#assert_std3 qcsgListSwapAdj_perm
#assert_std3 qcsgListSwapAdj_getElem
#assert_std3 qcsgInsertInnerInv
#assert_std3 qcsg_sort_branch_sectors_sorted_perm
#assert_std3 qcsg_produce_bool_3cells_ok
#assert_std3 qcsg_produce_bool_3cells_set3_exact
#assert_std3 qcsg_produced_internal_walls_cancel
#assert_std3 qcsg_produced_branch_parity_even
#assert_std3 qcsg_cellular_pairing_watertight
#assert_std3 qcsg_produced_satisfies_qssiAllOk
#assert_std3 qcsg_produce_total_of_wf

end LeanQbe.T.Examples.BRep.Proofs
