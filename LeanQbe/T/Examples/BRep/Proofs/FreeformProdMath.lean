/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.FreeformProd
public import LeanQbe.T.Examples.BRep.Spec.FreeformProd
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
# Mathematical Soundness Theorems for Track D `NativeBRepFreeformProd`
  (`BRep/Proofs/FreeformProdMath.lean`)

Zero-Mathlib (`<= std3`, `0 sorry`, `0 maxHeartbeats`, `0 maxRecDepth`, `100% #assert_std3`)
exact `CReal³` NURBS & freeform solid production theorems:
1. `ffp_floorDiv_mul_le`, `ffp_ceilDiv_le_mul`, & `ffp_computePatchAabb_encloses`:
   exact integer floor/ceil AABB tightness & control-net containment.
2. `ffp_bernstein_partition_and_convex_hull`: exact partition of unity, non-negativity,
   positive rational denominator `Hw(u, v) > 0`, convex-hull AABB enclosure
   `∀ u v ∈ [0, 1], S(u, v) ∈ AABB(control_net)` in `CReal³`, exact corner interpolation,
   and exact agreement of `ffpEvalPatchPt` with `ffpEvalSurfReal` at `(pu/qu, pv/qv)`.
3. `ffp_loft_pipe_seams_watertight`: exact `C⁰` watertight shared boundary control polygons
   (and exact `CReal³` boundary curve equality), cubic interior `C¹` tangent continuity
   (`ffpTangentV1 = ffpTangentV0`), and convex-hull AABB validity for ALL produced Extrude,
   Loft (ruled & Catmull-Rom cubic), and Pipe Sweep (ruled & cubic + non-foldback) patches!
4. Exact overflow-free `i64` bounds for `FreeformProdCoreWp` and `FreeformProdWp`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec

/-! ## 0. Private `noncomputable` `Lean.Grind.Field CReal` (`<= std3`) -/

private noncomputable def ffpCRealPowNC (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * ffpCRealPowNC x n

private noncomputable def ffpCRealZPowNC (x : CReal) : Int → CReal
  | .ofNat n => ffpCRealPowNC x n
  | .negSucc n => (ffpCRealPowNC x (n + 1))⁻¹

private theorem ffp_inv_one : (1 : CReal)⁻¹ = (1 : CReal) := by
  have h := CReal.mul_inv_cancel CReal.one_ne_zero
  rwa [CReal.one_mul] at h

private theorem ffp_inv_inv (x : CReal) : (x⁻¹)⁻¹ = x := by
  by_cases hx : x = 0
  · subst hx; rw [CReal.inv_zero, CReal.inv_zero]
  · have h1 : x⁻¹ ≠ 0 := fun h0 => by
      have hm := CReal.mul_inv_cancel hx
      rw [h0, CReal.mul_zero] at hm; exact CReal.one_ne_zero hm.symm
    have hmul : (x⁻¹)⁻¹ = (x⁻¹)⁻¹ * (x⁻¹ * x) := by
      rw [CReal.inv_mul_cancel hx, CReal.mul_one]
    rw [hmul, ← CReal.mul_assoc, CReal.inv_mul_cancel h1, CReal.one_mul]

private theorem ffp_creal_lt_iff (x y : CReal) : x < y ↔ x ≤ y ∧ ¬ y ≤ x := by
  constructor
  · intro ⟨hle, hne⟩; exact ⟨hle, fun hge => hne (CReal.le_antisymm hle hge)⟩
  · intro ⟨hle, hnge⟩; exact ⟨hle, fun heq => hnge (heq ▸ CReal.le_refl x)⟩

private theorem ffp_creal_zero_lt_one : (0 : CReal) < (1 : CReal) :=
  ⟨(CReal.ofRat_le_iff 0 1).mpr (by decide), CReal.one_ne_zero.symm⟩

private theorem ffp_mul_lt_of_pos_left {a b c : CReal} (hab : a < b) (hc : (0 : CReal) < c) :
    c * a < c * b := by
  refine ⟨CReal.mul_le_mul_of_nonneg_left hab.1 hc.1, fun hEq => hab.2 ?_⟩
  have h0 : c * (a - b) = 0 := by rw [CReal.mul_sub, hEq, CReal.sub_self]
  rcases CReal.mul_eq_zero_iff.mp h0 with hc0 | hab0
  · exact absurd hc0.symm hc.2
  · exact CReal.sub_eq_zero_iff.mp hab0

private theorem ffp_mul_lt_of_pos_right {a b c : CReal} (hab : a < b) (hc : (0 : CReal) < c) :
    a * c < b * c := by
  rw [CReal.mul_comm a c, CReal.mul_comm b c]; exact ffp_mul_lt_of_pos_left hab hc

private noncomputable local instance : Pow CReal Nat := ⟨ffpCRealPowNC⟩
private noncomputable local instance : Pow CReal Int := ⟨ffpCRealZPowNC⟩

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
  pow_succ a n := CReal.mul_comm a (ffpCRealPowNC a n)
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
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (ffpCRealPowNC a n)
  zpow_neg a n := by
    cases n with
    | ofNat k => cases k with | zero => exact ffp_inv_one.symm | succ _ => rfl
    | negSucc j => exact (ffp_inv_inv (ffpCRealPowNC a (j + 1))).symm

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
  lt_iff := ffp_creal_lt_iff

private local instance : Lean.Grind.OrderedAdd CReal where
  add_le_left_iff {a b} c := ⟨CReal.add_le_add_right c, fun h => by
    have h' := CReal.add_le_add_right (-c) h
    rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero,
      CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] at h'⟩

private local instance : Lean.Grind.OrderedRing CReal where
  zero_lt_one := ffp_creal_zero_lt_one
  mul_lt_mul_of_pos_left := ffp_mul_lt_of_pos_left
  mul_lt_mul_of_pos_right := ffp_mul_lt_of_pos_right

attribute [local grind =] CReal.ofRat_add CReal.ofRat_sub CReal.ofRat_neg CReal.ofRat_mul
  CReal.ofRat_le_iff

private theorem ffp_ofInt_pos {z : Int} (hz : 0 < z) : (0 : CReal) < CReal.ofRat (z : Rat) := by
  have h1 : (0 : Rat) < (z : Rat) := by
    have : ((0 : Int) : Rat) < (z : Rat) := Rat.intCast_lt_intCast.mpr hz
    simpa using this
  rw [ffp_creal_lt_iff]
  exact ⟨(CReal.ofRat_le_iff 0 (z : Rat)).mpr (Rat.le_of_lt h1),
    fun hle => absurd ((CReal.ofRat_le_iff (z : Rat) 0).mp hle) (by grind)⟩

private theorem ffp_ofInt_le {a b : Int} (hab : a ≤ b) :
    CReal.ofRat (a : Rat) ≤ CReal.ofRat (b : Rat) :=
  (CReal.ofRat_le_iff (a : Rat) (b : Rat)).mpr (Rat.intCast_le_intCast.mpr hab)

private theorem ffp_ofInt_mul (a b : Int) :
    CReal.ofRat ((a * b : Int) : Rat) = CReal.ofRat (a : Rat) * CReal.ofRat (b : Rat) := by
  rw [Rat.intCast_mul, CReal.ofRat_mul]

private theorem ffp_mul_nonneg {a b : CReal} (ha : (0 : CReal) ≤ a) (hb : (0 : CReal) ≤ b) :
    (0 : CReal) ≤ a * b := by
  have h := CReal.mul_le_mul_of_nonneg_left hb ha
  rwa [CReal.mul_zero] at h

private theorem ffp_mul_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a * b := by
  have h := ffp_mul_lt_of_pos_left hb ha
  rwa [CReal.mul_zero] at h

private theorem ffp_inv_pos {a : CReal} (ha : (0 : CReal) < a) : (0 : CReal) < a⁻¹ := by
  have hne : a ≠ 0 := fun h0 => ha.2 h0.symm
  have hprod : a * a⁻¹ = 1 := CReal.mul_inv_cancel hne
  rcases CReal.le_total (0 : CReal) a⁻¹ with hge | hle
  · refine ⟨hge, fun h0 => ?_⟩
    rw [← h0, CReal.mul_zero] at hprod
    exact CReal.one_ne_zero hprod.symm
  · have hneg : a * a⁻¹ ≤ 0 := by
      have hm := CReal.mul_le_mul_of_nonneg_left hle ha.1
      rwa [CReal.mul_zero] at hm
    rw [hprod] at hneg
    exact absurd hneg (by intro h1; exact ffp_creal_zero_lt_one.2 (CReal.le_antisymm
      ffp_creal_zero_lt_one.1 h1))

private theorem ffp_div_le_div_of_cross {a b c d : CReal}
    (hb : (0 : CReal) < b) (hd : (0 : CReal) < d) (h : a * d ≤ c * b) :
    a / b ≤ c / d := by
  have hbi : (0 : CReal) < b⁻¹ := ffp_inv_pos hb
  have hdi : (0 : CReal) < d⁻¹ := ffp_inv_pos hd
  have hbd : (0 : CReal) < b⁻¹ * d⁻¹ := ffp_mul_pos hbi hdi
  have hm := CReal.mul_le_mul_of_nonneg_left h hbd.1
  have hneB : b ≠ 0 := fun h0 => hb.2 h0.symm
  have hneD : d ≠ 0 := fun h0 => hd.2 h0.symm
  have hlhs : (b⁻¹ * d⁻¹) * (a * d) = a / b := by
    rw [CReal.div_eq_mul_inv]; grind
  have hrhs : (b⁻¹ * d⁻¹) * (c * b) = c / d := by
    rw [CReal.div_eq_mul_inv]; grind
  rwa [hlhs, hrhs] at hm

private theorem ffp_div_eq_of_cross {a b c d : CReal}
    (hb : b ≠ 0) (hd : d ≠ 0) (h : a * d = c * b) : a / b = c / d := by
  rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]
  have h1 : (a * b⁻¹) * (b * d) = a * d := by grind
  have h2 : (c * d⁻¹) * (b * d) = c * b := by grind
  have hbd : b * d ≠ 0 := fun hz => by
    rcases CReal.mul_eq_zero_iff.mp hz with h0 | h0
    · exact hb h0
    · exact hd h0
  have hsub : (a * b⁻¹ - c * d⁻¹) * (b * d) = 0 := by grind
  rcases CReal.mul_eq_zero_iff.mp hsub with h0 | h0
  · exact CReal.sub_eq_zero_iff.mp h0
  · exact absurd h0 hbd

private theorem ffp_int_mul_bound {a b A B : Int}
    (ha1 : -A ≤ a) (ha2 : a ≤ A) (hb1 : -B ≤ b) (hb2 : b ≤ B) :
    -(A * B) ≤ a * b ∧ a * b ≤ A * B := by
  have hA : 0 ≤ A := by omega
  have hB : 0 ≤ B := by omega
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · have h1 : a * b ≤ A * B := Int.mul_le_mul ha2 hb2 hb hA
      have h0 : 0 ≤ a * b := Int.mul_nonneg ha hb
      have hAB : 0 ≤ A * B := Int.mul_nonneg hA hB
      omega
    · have hnb : 0 ≤ -b := by omega
      have hnbB : -b ≤ B := by omega
      have h1 : a * (-b) ≤ A * B := Int.mul_le_mul ha2 hnbB hnb hA
      have h0 : 0 ≤ a * (-b) := Int.mul_nonneg ha hnb
      have hAB : 0 ≤ A * B := Int.mul_nonneg hA hB
      have heq : a * (-b) = -(a * b) := Int.mul_neg a b
      omega
  · have hna : 0 ≤ -a := by omega
    have hnaA : -a ≤ A := by omega
    by_cases hb : 0 ≤ b
    · have h1 : (-a) * b ≤ A * B := Int.mul_le_mul hnaA hb2 hb hA
      have h0 : 0 ≤ (-a) * b := Int.mul_nonneg hna hb
      have hAB : 0 ≤ A * B := Int.mul_nonneg hA hB
      have heq : (-a) * b = -(a * b) := Int.neg_mul a b
      omega
    · have hnb : 0 ≤ -b := by omega
      have hnbB : -b ≤ B := by omega
      have h1 : (-a) * (-b) ≤ A * B := Int.mul_le_mul hnaA hnbB hnb hA
      have h0 : 0 ≤ (-a) * (-b) := Int.mul_nonneg hna hnb
      have hAB : 0 ≤ A * B := Int.mul_nonneg hA hB
      have heq : (-a) * (-b) = a * b := Int.neg_mul_neg a b
      omega

private theorem ffp_int_pos_mul_bound {a b A1 A2 B1 B2 : Int}
    (ha1 : A1 ≤ a) (ha2 : a ≤ A2) (hb1 : B1 ≤ b) (hb2 : b ≤ B2)
    (hA1 : 0 ≤ A1) (hB1 : 0 ≤ B1) :
    A1 * B1 ≤ a * b ∧ a * b ≤ A2 * B2 := by
  have ha0 : 0 ≤ a := Int.le_trans hA1 ha1
  have hb0 : 0 ≤ b := Int.le_trans hB1 hb1
  have hA2 : 0 ≤ A2 := Int.le_trans ha0 ha2
  exact ⟨Int.mul_le_mul ha1 hb1 hB1 ha0, Int.mul_le_mul ha2 hb2 hb0 hA2⟩

/-! ## 1. Exact Integer Floor/Ceil Division & 128-Bit Limb-Split Multiply -/

/-- Exact floor inequality `⌊v / d⌋ * d ≤ v` for `d > 0`. -/
public theorem ffp_floorDiv_mul_le (v : Int) (d : Nat) (hd : 0 < d) :
    ffpFloorDiv v d * (d : Int) ≤ v := by
  unfold ffpFloorDiv
  split
  · rename_i h0
    have hdiv : ((v.toNat / d * d : Nat) : Int) ≤ (v.toNat : Int) :=
      Int.ofNat_le.mpr (Nat.div_mul_le_self v.toNat d)
    rw [Int.natCast_mul] at hdiv
    omega
  · rename_i hlt
    have h1 : ((-v).toNat : Int) ≤ (((((-v).toNat + d - 1) / d * d : Nat) : Int)) := by
      apply Int.ofNat_le.mpr
      have hdm := Nat.div_add_mod ((-v).toNat + d - 1) d
      have hml := Nat.mod_lt ((-v).toNat + d - 1) hd
      have hcomm : d * (((-v).toNat + d - 1) / d) = (((-v).toNat +
        d - 1) / d) * d := Nat.mul_comm _ _
      omega
    rw [Int.natCast_mul] at h1
    rw [Int.neg_mul]
    omega

/-- Exact ceil inequality `v ≤ ⌈v / d⌉ * d` for `d > 0`. -/
public theorem ffp_ceilDiv_le_mul (v : Int) (d : Nat) (hd : 0 < d) :
    v ≤ ffpCeilDiv v d * (d : Int) := by
  unfold ffpCeilDiv
  split
  · rename_i h0
    have h1 : (v.toNat : Int) ≤ ((((v.toNat + d - 1) / d * d : Nat) : Int)) := by
      apply Int.ofNat_le.mpr
      have hdm := Nat.div_add_mod (v.toNat + d - 1) d
      have hml := Nat.mod_lt (v.toNat + d - 1) hd
      have hcomm : d * ((v.toNat + d - 1) / d) = ((v.toNat + d - 1) / d) * d := Nat.mul_comm _ _
      omega
    rw [Int.natCast_mul] at h1
    omega
  · rename_i hlt
    have hdiv : ((((-v).toNat / d * d : Nat) : Int)) ≤ ((-v).toNat : Int) :=
      Int.ofNat_le.mpr (Nat.div_mul_le_self (-v).toNat d)
    rw [Int.natCast_mul] at hdiv
    rw [Int.neg_mul]
    omega

/-- Exact ordering `⌊v / d⌋ ≤ ⌈v / d⌉` for `d > 0`. -/
public theorem ffp_floorDiv_le_ceilDiv (v : Int) (d : Nat) (hd : 0 < d) :
    ffpFloorDiv v d ≤ ffpCeilDiv v d := by
  have h1 := ffp_floorDiv_mul_le v d hd
  have h2 := ffp_ceilDiv_le_mul v d hd
  have h3 : ffpFloorDiv v d * (d : Int) ≤ ffpCeilDiv v d * (d : Int) := Int.le_trans h1 h2
  have hdI : (0 : Int) < (d : Int) := Int.natCast_pos.mpr hd
  exact Int.le_of_mul_le_mul_right h3 hdI

/-- Magnitude bound: `|v| ≤ B` and `d ≥ 1` implies `|⌊v/d⌋| ≤ B` and `|⌈v/d⌉| ≤ B`. -/
public theorem ffp_floorCeil_bound {v B : Int} {d : Nat} (hd : 1 ≤ d) (_hB : 0 ≤ B)
    (hv : ffpInBound v B) :
    ffpInBound (ffpFloorDiv v d) B ∧ ffpInBound (ffpCeilDiv v d) B := by
  unfold ffpFloorDiv ffpCeilDiv ffpInBound at *
  have hd0 : 0 < d := by omega
  have hCeilLe : ∀ n : Nat, (n + d - 1) / d ≤ n := by
    intro n
    cases n with
    | zero =>
      have : (0 + d - 1) / d = 0 := Nat.div_eq_of_lt (by omega)
      omega
    | succ k =>
      have hmul : k + 1 ≤ (k + 1) * d := by
        have := Nat.mul_le_mul_left (k + 1) hd; simpa using this
      have hle : k + 1 + d - 1 ≤ (k + 1) * d + (d - 1) := by omega
      have hdiv := Nat.div_le_div_right (c := d) hle
      have hsimp : ((k + 1) * d + (d - 1)) / d = k + 1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd0, Nat.div_eq_of_lt (by omega)]; omega
      omega
  constructor
  · split
    · rename_i h0
      have hvEq : (v.toNat : Int) = v := Int.toNat_of_nonneg h0
      have h0d : (0 : Int) ≤ ((v.toNat / d : Nat) : Int) := Int.natCast_nonneg _
      have h1 : ((v.toNat / d : Nat) : Int) ≤ (v.toNat : Int) :=
        Int.ofNat_le.mpr (Nat.div_le_self _ _)
      exact ⟨by omega, by omega⟩
    · rename_i hlt
      have hvEq : ((-v).toNat : Int) = -v := Int.toNat_of_nonneg (by omega)
      have h0d : (0 : Int) ≤ ((((-v).toNat + d - 1) / d : Nat) : Int) := Int.natCast_nonneg _
      have h1 : ((((-v).toNat + d - 1) / d : Nat) : Int) ≤ ((-v).toNat : Int) :=
        Int.ofNat_le.mpr (hCeilLe (-v).toNat)
      exact ⟨by omega, by omega⟩
  · split
    · rename_i h0
      have hvEq : (v.toNat : Int) = v := Int.toNat_of_nonneg h0
      have h0d : (0 : Int) ≤ (((v.toNat + d - 1) / d : Nat) : Int) := Int.natCast_nonneg _
      have h1 : (((v.toNat + d - 1) / d : Nat) : Int) ≤ (v.toNat : Int) :=
        Int.ofNat_le.mpr (hCeilLe v.toNat)
      exact ⟨by omega, by omega⟩
    · rename_i hlt
      have hvEq : ((-v).toNat : Int) = -v := Int.toNat_of_nonneg (by omega)
      have h0d : (0 : Int) ≤ (((-v).toNat / d : Nat) : Int) := Int.natCast_nonneg _
      have h1 : (((-v).toNat / d : Nat) : Int) ≤ ((-v).toNat : Int) :=
        Int.ofNat_le.mpr (Nat.div_le_self _ _)
      exact ⟨by omega, by omega⟩

/-- Exact 128-bit unsigned limb-split product decomposition. -/
public theorem ffp_mul128_limb_split (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    let a0 := a % 2 ^ 32
    let a1 := a / 2 ^ 32
    let b0 := b % 2 ^ 32
    let b1 := b / 2 ^ 32
    let p00 := a0 * b0
    let p01 := a0 * b1
    let p10 := a1 * b0
    let p11 := a1 * b1
    let mid := p00 / 2 ^ 32 + p01 % 2 ^ 32 + p10 % 2 ^ 32
    let lo := p00 % 2 ^ 32 + (mid % 2 ^ 32) * 2 ^ 32
    let hi := p11 + p01 / 2 ^ 32 + p10 / 2 ^ 32 + mid / 2 ^ 32
    hi < 2 ^ 64 ∧ lo < 2 ^ 64 ∧ a * b = hi * 2 ^ 64 + lo := by
  dsimp only
  have ha0 : a % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hb0 : b % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have ha1 : a / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (by omega)
  have hb1 : b / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (by omega)
  have hEq : a * b =
      (a / 2 ^ 32 * (b / 2 ^ 32) + a % 2 ^ 32 * (b / 2 ^ 32) / 2 ^ 32 +
        a / 2 ^ 32 * (b % 2 ^ 32) / 2 ^ 32 +
        (a % 2 ^ 32 * (b % 2 ^ 32) / 2 ^ 32 + a % 2 ^ 32 * (b / 2 ^ 32) % 2 ^ 32 +
          a / 2 ^ 32 * (b % 2 ^ 32) % 2 ^ 32) / 2 ^ 32) * 2 ^ 64 +
      (a % 2 ^ 32 * (b % 2 ^ 32) % 2 ^ 32 +
        (a % 2 ^ 32 * (b % 2 ^ 32) / 2 ^ 32 + a % 2 ^ 32 * (b / 2 ^ 32) % 2 ^ 32 +
          a / 2 ^ 32 * (b % 2 ^ 32) % 2 ^ 32) % 2 ^ 32 * 2 ^ 32) := by
    have hda : a = a % 2 ^ 32 + a / 2 ^ 32 * 2 ^ 32 := by omega
    have hdb : b = b % 2 ^ 32 + b / 2 ^ 32 * 2 ^ 32 := by omega
    conv => lhs; rw [hda, hdb]
    grind
  have hprod : a * b < 2 ^ 128 := by
    have h1 := Nat.mul_lt_mul_of_lt_of_lt ha hb
    simpa using h1
  refine ⟨by omega, by omega, hEq⟩

/-! ## 2. Exact `ffpComputePatchAabb` Tightness & Containment -/

private theorem ffp_boxOfCtrlsAux_inv (pts : List FfpRatPt3) (acc : FfpBox3)
    (hAcc : acc.scaleDen = 1 ∧ acc.pad = 0 ∧ acc.xmin ≤ acc.xmax ∧ acc.ymin ≤ acc.ymax ∧
      acc.zmin ≤ acc.zmax ∧
      ffpInBound acc.xmin ffpPatchCoordBound ∧ ffpInBound acc.xmax ffpPatchCoordBound ∧
      ffpInBound acc.ymin ffpPatchCoordBound ∧ ffpInBound acc.ymax ffpPatchCoordBound ∧
      ffpInBound acc.zmin ffpPatchCoordBound ∧ ffpInBound acc.zmax ffpPatchCoordBound)
    (hPts : ∀ q ∈ pts, FfpPatchPtValid q) :
    let b := ffpBoxOfCtrlsAux pts acc
    FfpBoxValid b ∧ b.scaleDen = 1 ∧ b.pad = 0 ∧
    b.xmin ≤ acc.xmin ∧ acc.xmax ≤ b.xmax ∧
    b.ymin ≤ acc.ymin ∧ acc.ymax ≤ b.ymax ∧
    b.zmin ≤ acc.zmin ∧ acc.zmax ≤ b.zmax ∧
    ∀ q ∈ pts, FfpPtInBox b q := by
  induction pts generalizing acc with
  | nil =>
    simp only [ffpBoxOfCtrlsAux, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨⟨⟨by omega, by unfold ffpPatchWeightMax; omega⟩, hAcc.2.2.2.2.2.1, hAcc.2.2.2.2.2.2.1,
      hAcc.2.2.2.2.2.2.2.1, hAcc.2.2.2.2.2.2.2.2.1,
      hAcc.2.2.2.2.2.2.2.2.2.1, hAcc.2.2.2.2.2.2.2.2.2.2,
      hAcc.2.2.1, hAcc.2.2.2.1, hAcc.2.2.2.2.1⟩,
      hAcc.1, hAcc.2.1, Int.le_refl _, Int.le_refl _, Int.le_refl _,
      Int.le_refl _, Int.le_refl _, Int.le_refl _⟩
  | cons q rest ih =>
    simp only [ffpBoxOfCtrlsAux]
    have hq : FfpPatchPtValid q := hPts q (List.mem_cons_self ..)
    have hdw : 1 ≤ q.w.toNat := by have := hq.1.1; omega
    have hdwEq : (q.w.toNat : Int) = q.w := by have := hq.1.1; omega
    have hxB := ffp_floorCeil_bound hdw (by decide) hq.2.1
    have hyB := ffp_floorCeil_bound hdw (by decide) hq.2.2.1
    have hzB := ffp_floorCeil_bound hdw (by decide) hq.2.2.2
    have hAcc' :
        let a' : FfpBox3 :=
          { xmin := min acc.xmin (ffpFloorDiv q.wx q.w.toNat)
            xmax := max acc.xmax (ffpCeilDiv q.wx q.w.toNat)
            ymin := min acc.ymin (ffpFloorDiv q.wy q.w.toNat)
            ymax := max acc.ymax (ffpCeilDiv q.wy q.w.toNat)
            zmin := min acc.zmin (ffpFloorDiv q.wz q.w.toNat)
            zmax := max acc.zmax (ffpCeilDiv q.wz q.w.toNat)
            scaleDen := 1, pad := 0 }
        a'.scaleDen = 1 ∧ a'.pad = 0 ∧ a'.xmin ≤ a'.xmax ∧ a'.ymin ≤ a'.ymax ∧
        a'.zmin ≤ a'.zmax ∧
        ffpInBound a'.xmin ffpPatchCoordBound ∧ ffpInBound a'.xmax ffpPatchCoordBound ∧
        ffpInBound a'.ymin ffpPatchCoordBound ∧ ffpInBound a'.ymax ffpPatchCoordBound ∧
        ffpInBound a'.zmin ffpPatchCoordBound ∧ ffpInBound a'.zmax ffpPatchCoordBound := by
      dsimp only
      refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals (unfold ffpInBound at *; omega)
    have hRec := ih _ hAcc' (fun p hp => hPts p (List.mem_cons_of_mem q hp))
    rcases hRec with ⟨hBV, hSc, hPd, hx1, hx2, hy1, hy2, hz1, hz2, hRestIn⟩
    refine ⟨hBV, hSc, hPd, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Int.le_trans hx1 (Int.min_le_left _ _)
    · exact Int.le_trans (Int.le_max_left _ _) hx2
    · exact Int.le_trans hy1 (Int.min_le_left _ _)
    · exact Int.le_trans (Int.le_max_left _ _) hy2
    · exact Int.le_trans hz1 (Int.min_le_left _ _)
    · exact Int.le_trans (Int.le_max_left _ _) hz2
    · intro p hp
      rcases List.mem_cons.mp hp with hEq | hmem
      · subst hEq
        have hd0 : 0 < p.w.toNat := by omega
        have hwPos : 0 < p.w := by have := hq.1.1; omega
        have hxlo : ffpFloorDiv p.wx p.w.toNat * p.w ≤ p.wx := by
          rw [← hdwEq]; exact ffp_floorDiv_mul_le p.wx p.w.toNat hd0
        have hxhi : p.wx ≤ ffpCeilDiv p.wx p.w.toNat * p.w := by
          rw [← hdwEq]; exact ffp_ceilDiv_le_mul p.wx p.w.toNat hd0
        have hylo : ffpFloorDiv p.wy p.w.toNat * p.w ≤ p.wy := by
          rw [← hdwEq]; exact ffp_floorDiv_mul_le p.wy p.w.toNat hd0
        have hyhi : p.wy ≤ ffpCeilDiv p.wy p.w.toNat * p.w := by
          rw [← hdwEq]; exact ffp_ceilDiv_le_mul p.wy p.w.toNat hd0
        have hzlo : ffpFloorDiv p.wz p.w.toNat * p.w ≤ p.wz := by
          rw [← hdwEq]; exact ffp_floorDiv_mul_le p.wz p.w.toNat hd0
        have hzhi : p.wz ≤ ffpCeilDiv p.wz p.w.toNat * p.w := by
          rw [← hdwEq]; exact ffp_ceilDiv_le_mul p.wz p.w.toNat hd0
        unfold FfpPtInBox; rw [hSc, Int.mul_one, Int.mul_one, Int.mul_one]
        refine ⟨Int.le_trans (Int.mul_le_mul_of_nonneg_right
                  (Int.le_trans hx1 (Int.min_le_right _ _)) (Int.le_of_lt hwPos)) hxlo,
                Int.le_trans hxhi (Int.mul_le_mul_of_nonneg_right
                  (Int.le_trans (Int.le_max_right _ _) hx2) (Int.le_of_lt hwPos)),
                Int.le_trans (Int.mul_le_mul_of_nonneg_right
                  (Int.le_trans hy1 (Int.min_le_right _ _)) (Int.le_of_lt hwPos)) hylo,
                Int.le_trans hyhi (Int.mul_le_mul_of_nonneg_right
                  (Int.le_trans (Int.le_max_right _ _) hy2) (Int.le_of_lt hwPos)),
                Int.le_trans (Int.mul_le_mul_of_nonneg_right
                  (Int.le_trans hz1 (Int.min_le_right _ _)) (Int.le_of_lt hwPos)) hzlo,
                Int.le_trans hzhi (Int.mul_le_mul_of_nonneg_right
                  (Int.le_trans (Int.le_max_right _ _) hz2) (Int.le_of_lt hwPos))⟩
      · exact hRestIn p hmem

private theorem ffp_mem_activePairs_iff (du dv i j : Nat) :
    (i, j) ∈ ffpActivePairs du dv ↔ i ≤ du ∧ j ≤ dv := by
  simp [ffpActivePairs, Nat.lt_succ_iff]

/-- Exact computed AABB validity and control-net enclosure for any valid patch. -/
public theorem ffp_computePatchAabb_encloses {p : FfpPatch} (hp : FfpPatchValid p) :
    FfpBoxValid (ffpComputePatchAabb p) ∧
    (ffpComputePatchAabb p).scaleDen = 1 ∧
    ∀ i j, i ≤ p.degU → j ≤ p.degV →
      FfpPtInBox (ffpComputePatchAabb p) (ffpCtrlAt p.ctrl i j) := by
  unfold ffpComputePatchAabb
  have h00 : (0, 0) ∈ ffpActivePairs p.degU p.degV := by
    rw [ffp_mem_activePairs_iff]; omega
  cases hact : ffpActiveCtrls p with
  | nil =>
    have hmem : ffpCtrlAt p.ctrl 0 0 ∈ ffpActiveCtrls p :=
      List.mem_map.mpr ⟨(0, 0), h00, rfl⟩
    rw [hact] at hmem; simp at hmem
  | cons q0 rest =>
    have hAll : ∀ q ∈ q0 :: rest, FfpPatchPtValid q := by
      intro q hq
      rw [← hact] at hq
      obtain ⟨⟨i, j⟩, hij, rfl⟩ := List.mem_map.mp hq
      rw [ffp_mem_activePairs_iff] at hij
      exact hp.2.2.2.2.2.2.2 i j hij.1 hij.2
    have hq0 := hAll q0 (List.mem_cons_self ..)
    have hd0 : 1 ≤ q0.w.toNat := by have := hq0.1.1; omega
    have hdw0 : (q0.w.toNat : Int) = q0.w := by have := hq0.1.1; omega
    have hxB := ffp_floorCeil_bound hd0 (by decide) hq0.2.1
    have hyB := ffp_floorCeil_bound hd0 (by decide) hq0.2.2.1
    have hzB := ffp_floorCeil_bound hd0 (by decide) hq0.2.2.2
    have hInit :
        let init : FfpBox3 :=
          { xmin := ffpFloorDiv q0.wx q0.w.toNat, xmax := ffpCeilDiv q0.wx q0.w.toNat
            ymin := ffpFloorDiv q0.wy q0.w.toNat, ymax := ffpCeilDiv q0.wy q0.w.toNat
            zmin := ffpFloorDiv q0.wz q0.w.toNat, zmax := ffpCeilDiv q0.wz q0.w.toNat
            scaleDen := 1, pad := 0 }
        init.scaleDen = 1 ∧ init.pad = 0 ∧ init.xmin ≤ init.xmax ∧ init.ymin ≤ init.ymax ∧
        init.zmin ≤ init.zmax ∧
        ffpInBound init.xmin ffpPatchCoordBound ∧ ffpInBound init.xmax ffpPatchCoordBound ∧
        ffpInBound init.ymin ffpPatchCoordBound ∧ ffpInBound init.ymax ffpPatchCoordBound ∧
        ffpInBound init.zmin ffpPatchCoordBound ∧ ffpInBound init.zmax ffpPatchCoordBound :=
      ⟨rfl, rfl, ffp_floorDiv_le_ceilDiv _ _ (by omega),
        ffp_floorDiv_le_ceilDiv _ _ (by omega), ffp_floorDiv_le_ceilDiv _ _ (by omega),
        hxB.1, hxB.2, hyB.1, hyB.2, hzB.1, hzB.2⟩
    have hRes := ffp_boxOfCtrlsAux_inv rest _ hInit
      (fun q hq => hAll q (List.mem_cons_of_mem q0 hq))
    rcases hRes with ⟨hBV, hSc, _, hx1, hx2, hy1, hy2, hz1, hz2, hRestIn⟩
    refine ⟨hBV, hSc, fun i j hi hj => ?_⟩
    have hmem : ffpCtrlAt p.ctrl i j ∈ q0 :: rest := by
      rw [← hact]
      exact List.mem_map.mpr ⟨(i, j), (ffp_mem_activePairs_iff ..).mpr ⟨hi, hj⟩, rfl⟩
    rcases List.mem_cons.mp hmem with hEq | hInRest
    · rw [hEq]
      have hd0Pos : 0 < q0.w.toNat := by omega
      have hwPos : 0 < q0.w := by have := hq0.1.1; omega
      have hxlo : ffpFloorDiv q0.wx q0.w.toNat * q0.w ≤ q0.wx := by
        rw [← hdw0]; exact ffp_floorDiv_mul_le q0.wx q0.w.toNat hd0Pos
      have hxhi : q0.wx ≤ ffpCeilDiv q0.wx q0.w.toNat * q0.w := by
        rw [← hdw0]; exact ffp_ceilDiv_le_mul q0.wx q0.w.toNat hd0Pos
      have hylo : ffpFloorDiv q0.wy q0.w.toNat * q0.w ≤ q0.wy := by
        rw [← hdw0]; exact ffp_floorDiv_mul_le q0.wy q0.w.toNat hd0Pos
      have hyhi : q0.wy ≤ ffpCeilDiv q0.wy q0.w.toNat * q0.w := by
        rw [← hdw0]; exact ffp_ceilDiv_le_mul q0.wy q0.w.toNat hd0Pos
      have hzlo : ffpFloorDiv q0.wz q0.w.toNat * q0.w ≤ q0.wz := by
        rw [← hdw0]; exact ffp_floorDiv_mul_le q0.wz q0.w.toNat hd0Pos
      have hzhi : q0.wz ≤ ffpCeilDiv q0.wz q0.w.toNat * q0.w := by
        rw [← hdw0]; exact ffp_ceilDiv_le_mul q0.wz q0.w.toNat hd0Pos
      unfold FfpPtInBox; rw [hSc, Int.mul_one, Int.mul_one, Int.mul_one]
      exact ⟨Int.le_trans (Int.mul_le_mul_of_nonneg_right hx1 (Int.le_of_lt hwPos)) hxlo,
             Int.le_trans hxhi (Int.mul_le_mul_of_nonneg_right hx2 (Int.le_of_lt hwPos)),
             Int.le_trans (Int.mul_le_mul_of_nonneg_right hy1 (Int.le_of_lt hwPos)) hylo,
             Int.le_trans hyhi (Int.mul_le_mul_of_nonneg_right hy2 (Int.le_of_lt hwPos)),
             Int.le_trans (Int.mul_le_mul_of_nonneg_right hz1 (Int.le_of_lt hwPos)) hzlo,
             Int.le_trans hzhi (Int.mul_le_mul_of_nonneg_right hz2 (Int.le_of_lt hwPos))⟩
    · exact hRestIn _ hInRest

/-! ## 3. `CReal³` Bernstein Partition of Unity, Convex-Hull AABB, & Corner Interpolation -/

/-- Exact `CReal` Bernstein non-negativity on `[0, 1]` for `1 ≤ d ≤ 3`. -/
public theorem ffp_bernsteinReal_nonneg {d i : Nat} {t : CReal}
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (hi : i ≤ d) (ht0 : (0 : CReal) ≤ t) (ht1 : t ≤ (1 : CReal)) :
    (0 : CReal) ≤ ffpBernsteinReal d i t := by
  have hr0 : (0 : CReal) ≤ (1 : CReal) - t := by grind
  have h2 : (0 : CReal) ≤ CReal.ofRat 2 := (CReal.ofRat_le_iff 0 2).mpr (by decide)
  have h3 : (0 : CReal) ≤ CReal.ofRat 3 := (CReal.ofRat_le_iff 0 3).mpr (by decide)
  have hdCases : d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases hdCases with rfl | rfl | rfl
  · have hiC : i = 0 ∨ i = 1 := by omega
    rcases hiC with rfl | rfl <;> simp only [ffpBernsteinReal, ↓reduceIte] <;> assumption
  · have hiC : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hiC with rfl | rfl | rfl
    · simp only [ffpBernsteinReal]; exact ffp_mul_nonneg hr0 hr0
    · simp only [ffpBernsteinReal]; exact ffp_mul_nonneg (ffp_mul_nonneg h2 ht0) hr0
    · simp only [ffpBernsteinReal]; exact ffp_mul_nonneg ht0 ht0
  · have hiC : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hiC with rfl | rfl | rfl | rfl
    · simp only [ffpBernsteinReal]; exact ffp_mul_nonneg (ffp_mul_nonneg hr0 hr0) hr0
    · simp only [ffpBernsteinReal]
      exact ffp_mul_nonneg (ffp_mul_nonneg (ffp_mul_nonneg h3 ht0) hr0) hr0
    · simp only [ffpBernsteinReal]
      exact ffp_mul_nonneg (ffp_mul_nonneg (ffp_mul_nonneg h3 ht0) ht0) hr0
    · simp only [ffpBernsteinReal]; exact ffp_mul_nonneg (ffp_mul_nonneg ht0 ht0) ht0

/-- Exact `CReal` Bernstein partition of unity `∑_{i=0}^d B_{i,d}(t) = 1` for `1 ≤ d ≤ 3`. -/
public theorem ffp_bernsteinReal_sum_one {d : Nat} (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (t : CReal) :
    ((List.range (d + 1)).foldl (fun acc i => acc + ffpBernsteinReal d i t) (0 : CReal)) =
      (1 : CReal) := by
  have h2 : CReal.ofRat 2 = (2 : CReal) := rfl
  have h3 : CReal.ofRat 3 = (3 : CReal) := rfl
  have hdCases : d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases hdCases with rfl | rfl | rfl <;>
    simp only [List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons,
      List.foldl_nil, ffpBernsteinReal, h2, h3] <;> grind

private theorem ffp_bernsteinReal_foldl_shift (l : List Nat) (f : Nat → CReal) (a : CReal) :
    l.foldl (fun acc i => acc + f i) a = a + l.foldl (fun acc i => acc + f i) 0 := by
  induction l generalizing a with
  | nil => simp [CReal.add_zero]
  | cons x xs ih =>
    simp only [List.foldl_cons, CReal.zero_add]
    rw [ih (a + f x), ih (f x), CReal.add_assoc]

private theorem ffp_foldl_mul_left (l : List Nat) (c : CReal) (f : Nat → CReal) :
    l.foldl (fun acc i => acc + c * f i) (0 : CReal) =
      c * l.foldl (fun acc i => acc + f i) (0 : CReal) := by
  induction l with
  | nil => simp [CReal.mul_zero]
  | cons x xs ih =>
    simp only [List.foldl_cons, CReal.zero_add]
    rw [ffp_bernsteinReal_foldl_shift xs (fun i => c * f i),
        ffp_bernsteinReal_foldl_shift xs f, ih, CReal.mul_add]

/-- Exact 2D tensor-product Bernstein partition of unity `∑_{i,j} B_{i,du}(u) B_{j,dv}(v) = 1`. -/
public theorem ffp_tensor_bernstein_sum_one {du dv : Nat}
    (hdu1 : 1 ≤ du) (hdu3 : du ≤ 3) (hdv1 : 1 ≤ dv) (hdv3 : dv ≤ 3) (u v : CReal) :
    ((ffpActivePairs du dv).foldl
      (fun acc ij => acc + ffpBernsteinReal du ij.1 u * ffpBernsteinReal dv ij.2 v) (0 : CReal)) =
      (1 : CReal) := by
  unfold ffpActivePairs
  have hAux : ∀ (is : List Nat) (a : CReal),
      (is.flatMap fun i => (List.range (dv + 1)).map fun j => (i, j)).foldl
        (fun acc ij => acc + ffpBernsteinReal du ij.1 u * ffpBernsteinReal dv ij.2 v) a =
      a + is.foldl (fun acc i => acc + ffpBernsteinReal du i u) 0 := by
    intro is
    induction is with
    | nil => intro a; simp [CReal.add_zero]
    | cons i rest ih =>
      intro a
      simp only [List.flatMap_cons, List.foldl_append, List.foldl_map, List.foldl_cons,
        CReal.zero_add]
      rw [ih]
      have hrow : (List.range (dv + 1)).foldl
          (fun acc j => acc + ffpBernsteinReal du i u * ffpBernsteinReal dv j v) a =
          a + ffpBernsteinReal du i u := by
        rw [ffp_bernsteinReal_foldl_shift _ (fun j => ffpBernsteinReal du i u *
          ffpBernsteinReal dv j v) a,
            ffp_foldl_mul_left, ffp_bernsteinReal_sum_one hdv1 hdv3 v, CReal.mul_one]
      have hsh := ffp_bernsteinReal_foldl_shift rest (fun k => ffpBernsteinReal du k u)
        (ffpBernsteinReal du i u)
      rw [hrow, hsh, CReal.add_assoc]
  rw [hAux, CReal.zero_add, ffp_bernsteinReal_sum_one hdu1 hdu3 u]

private theorem ffp_evalSurfHomReal_foldl_bounds (pairs : List (Nat × Nat))
    (p : FfpPatch) (b : FfpBox3) (u v : CReal)
    (hdu1 : 1 ≤ p.degU) (hdu3 : p.degU ≤ 3) (hdv1 : 1 ≤ p.degV) (hdv3 : p.degV ≤ 3)
    (hu0 : (0 : CReal) ≤ u) (hu1 : u ≤ 1) (hv0 : (0 : CReal) ≤ v) (hv1 : v ≤ 1)
    (hIn : ∀ ij ∈ pairs, ij.1 ≤ p.degU ∧ ij.2 ≤ p.degV ∧
      FfpPatchPtValid (ffpCtrlAt p.ctrl ij.1 ij.2) ∧
      FfpPtInBox b (ffpCtrlAt p.ctrl ij.1 ij.2))
    (init : CReal × CReal × CReal × CReal) (sumB0 : CReal)
    (hInit :
      CReal.ofRat (b.xmin : Rat) * init.2.2.2 ≤ init.1 * CReal.ofRat (b.scaleDen : Rat) ∧
      init.1 * CReal.ofRat (b.scaleDen : Rat) ≤ CReal.ofRat (b.xmax : Rat) * init.2.2.2 ∧
      CReal.ofRat (b.ymin : Rat) * init.2.2.2 ≤ init.2.1 * CReal.ofRat (b.scaleDen : Rat) ∧
      init.2.1 * CReal.ofRat (b.scaleDen : Rat) ≤ CReal.ofRat (b.ymax : Rat) * init.2.2.2 ∧
      CReal.ofRat (b.zmin : Rat) * init.2.2.2 ≤ init.2.2.1 * CReal.ofRat (b.scaleDen : Rat) ∧
      init.2.2.1 * CReal.ofRat (b.scaleDen : Rat) ≤ CReal.ofRat (b.zmax : Rat) * init.2.2.2 ∧
      sumB0 ≤ init.2.2.2) :
    let h := pairs.foldl (fun acc ij =>
      let q := ffpCtrlAt p.ctrl ij.1 ij.2
      let w := ffpBernsteinReal p.degU ij.1 u * ffpBernsteinReal p.degV ij.2 v
      ( acc.1 + w * CReal.ofRat (q.wx : Rat)
      , acc.2.1 + w * CReal.ofRat (q.wy : Rat)
      , acc.2.2.1 + w * CReal.ofRat (q.wz : Rat)
      , acc.2.2.2 + w * CReal.ofRat (q.w : Rat) )) init
    let sb := pairs.foldl (fun acc ij =>
      acc + ffpBernsteinReal p.degU ij.1 u * ffpBernsteinReal p.degV ij.2 v) sumB0
    CReal.ofRat (b.xmin : Rat) * h.2.2.2 ≤ h.1 * CReal.ofRat (b.scaleDen : Rat) ∧
    h.1 * CReal.ofRat (b.scaleDen : Rat) ≤ CReal.ofRat (b.xmax : Rat) * h.2.2.2 ∧
    CReal.ofRat (b.ymin : Rat) * h.2.2.2 ≤ h.2.1 * CReal.ofRat (b.scaleDen : Rat) ∧
    h.2.1 * CReal.ofRat (b.scaleDen : Rat) ≤ CReal.ofRat (b.ymax : Rat) * h.2.2.2 ∧
    CReal.ofRat (b.zmin : Rat) * h.2.2.2 ≤ h.2.2.1 * CReal.ofRat (b.scaleDen : Rat) ∧
    h.2.2.1 * CReal.ofRat (b.scaleDen : Rat) ≤ CReal.ofRat (b.zmax : Rat) * h.2.2.2 ∧
    sb ≤ h.2.2.2 := by
  induction pairs generalizing init sumB0 with
  | nil => exact hInit
  | cons ij rest ih =>
    simp only [List.foldl_cons]
    have hcur := hIn ij (List.mem_cons_self ..)
    have hbu := ffp_bernsteinReal_nonneg hdu1 hdu3 hcur.1 hu0 hu1
    have hbv := ffp_bernsteinReal_nonneg hdv1 hdv3 hcur.2.1 hv0 hv1
    have hbb : (0 : CReal) ≤ ffpBernsteinReal p.degU ij.1 u * ffpBernsteinReal p.degV ij.2 v :=
      ffp_mul_nonneg hbu hbv
    let q := ffpCtrlAt p.ctrl ij.1 ij.2
    let bb := ffpBernsteinReal p.degU ij.1 u * ffpBernsteinReal p.degV ij.2 v
    have hqw1 : (1 : CReal) ≤ CReal.ofRat (q.w : Rat) := by
      change CReal.ofRat ((1 : Int) : Rat) ≤ CReal.ofRat (q.w : Rat)
      exact ffp_ofInt_le hcur.2.2.1.1.1
    have hbox := hcur.2.2.2
    have hxLo : CReal.ofRat (b.xmin : Rat) * CReal.ofRat (q.w : Rat) ≤
        CReal.ofRat (q.wx : Rat) * CReal.ofRat (b.scaleDen : Rat) := by
      rw [← ffp_ofInt_mul, ← ffp_ofInt_mul]; exact ffp_ofInt_le hbox.1
    have hxHi : CReal.ofRat (q.wx : Rat) * CReal.ofRat (b.scaleDen : Rat) ≤
        CReal.ofRat (b.xmax : Rat) * CReal.ofRat (q.w : Rat) := by
      rw [← ffp_ofInt_mul, ← ffp_ofInt_mul]; exact ffp_ofInt_le hbox.2.1
    have hyLo : CReal.ofRat (b.ymin : Rat) * CReal.ofRat (q.w : Rat) ≤
        CReal.ofRat (q.wy : Rat) * CReal.ofRat (b.scaleDen : Rat) := by
      rw [← ffp_ofInt_mul, ← ffp_ofInt_mul]; exact ffp_ofInt_le hbox.2.2.1
    have hyHi : CReal.ofRat (q.wy : Rat) * CReal.ofRat (b.scaleDen : Rat) ≤
        CReal.ofRat (b.ymax : Rat) * CReal.ofRat (q.w : Rat) := by
      rw [← ffp_ofInt_mul, ← ffp_ofInt_mul]; exact ffp_ofInt_le hbox.2.2.2.1
    have hzLo : CReal.ofRat (b.zmin : Rat) * CReal.ofRat (q.w : Rat) ≤
        CReal.ofRat (q.wz : Rat) * CReal.ofRat (b.scaleDen : Rat) := by
      rw [← ffp_ofInt_mul, ← ffp_ofInt_mul]; exact ffp_ofInt_le hbox.2.2.2.2.1
    have hzHi : CReal.ofRat (q.wz : Rat) * CReal.ofRat (b.scaleDen : Rat) ≤
        CReal.ofRat (b.zmax : Rat) * CReal.ofRat (q.w : Rat) := by
      rw [← ffp_ofInt_mul, ← ffp_ofInt_mul]; exact ffp_ofInt_le hbox.2.2.2.2.2
    have hstep1 := CReal.mul_le_mul_of_nonneg_left hxLo hbb
    have hstep2 := CReal.mul_le_mul_of_nonneg_left hxHi hbb
    have hstep3 := CReal.mul_le_mul_of_nonneg_left hyLo hbb
    have hstep4 := CReal.mul_le_mul_of_nonneg_left hyHi hbb
    have hstep5 := CReal.mul_le_mul_of_nonneg_left hzLo hbb
    have hstep6 := CReal.mul_le_mul_of_nonneg_left hzHi hbb
    have hstepW := CReal.mul_le_mul_of_nonneg_left hqw1 hbb
    exact ih (fun xy hxy => hIn xy (List.mem_cons_of_mem ij hxy))
      (init.1 + bb * CReal.ofRat (q.wx : Rat), init.2.1 + bb * CReal.ofRat (q.wy : Rat),
       init.2.2.1 + bb * CReal.ofRat (q.wz : Rat), init.2.2.2 + bb * CReal.ofRat (q.w : Rat))
      (sumB0 + bb)
      ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

/-- **[HEADLINE]** Exact Bernstein partition of unity & `CReal³` convex-hull AABB enclosure:
for EVERY valid rational Bézier patch `p` (`1 ≤ deg_u, deg_v ≤ 3`, positive weights) and ANY
valid rational box `b` enclosing its control net (in particular `ffpComputePatchAabb p`),
for ALL `(u, v) ∈ [0, 1]²`, `Hw(u, v) ≥ 1 > 0` and `S(u, v) ∈ b` in `CReal³`! -/
public theorem ffp_bernstein_partition_and_convex_hull
    {p : FfpPatch} {b : FfpBox3} (hp : FfpPatchValid p) (hb : FfpBoxValid b)
    (hNet : ∀ i j, i ≤ p.degU → j ≤ p.degV → FfpPtInBox b (ffpCtrlAt p.ctrl i j)) :
    ∀ u v : CReal, (0 : CReal) ≤ u → u ≤ 1 → (0 : CReal) ≤ v → v ≤ 1 →
      (1 : CReal) ≤ (ffpEvalSurfHomReal p u v).2.2.2 ∧
      FfpPtInBoxReal b (ffpEvalSurfReal p u v) := by
  intro u v hu0 hu1 hv0 hv1
  have hInit :
      CReal.ofRat (b.xmin : Rat) * (0 : CReal) ≤ (0 : CReal) * CReal.ofRat (b.scaleDen : Rat) ∧
      (0 : CReal) * CReal.ofRat (b.scaleDen : Rat) ≤ CReal.ofRat (b.xmax : Rat) * (0 : CReal) ∧
      CReal.ofRat (b.ymin : Rat) * (0 : CReal) ≤ (0 : CReal) * CReal.ofRat (b.scaleDen : Rat) ∧
      (0 : CReal) * CReal.ofRat (b.scaleDen : Rat) ≤ CReal.ofRat (b.ymax : Rat) * (0 : CReal) ∧
      CReal.ofRat (b.zmin : Rat) * (0 : CReal) ≤ (0 : CReal) * CReal.ofRat (b.scaleDen : Rat) ∧
      (0 : CReal) * CReal.ofRat (b.scaleDen : Rat) ≤ CReal.ofRat (b.zmax : Rat) * (0 : CReal) ∧
      (0 : CReal) ≤ (0 : CReal) := by
    refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, CReal.le_refl _⟩
  have hBnd := ffp_evalSurfHomReal_foldl_bounds (ffpActivePairs p.degU p.degV) p b u v
    hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hu0 hu1 hv0 hv1
    (fun ij hij => by
      rw [ffp_mem_activePairs_iff] at hij
      exact ⟨hij.1, hij.2, hp.2.2.2.2.2.2.2 ij.1 ij.2 hij.1 hij.2, hNet ij.1 ij.2 hij.1 hij.2⟩)
    (0, 0, 0, 0) 0 hInit
  have hSum1 := ffp_tensor_bernstein_sum_one hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 u v
  have hWge1 : (1 : CReal) ≤ (ffpEvalSurfHomReal p u v).2.2.2 := by
    simpa [ffpEvalSurfHomReal, hSum1] using hBnd.2.2.2.2.2.2
  have hWpos : (0 : CReal) < (ffpEvalSurfHomReal p u v).2.2.2 :=
    ⟨CReal.le_trans ffp_creal_zero_lt_one.1 hWge1, fun h0 =>
      ffp_creal_zero_lt_one.2 (CReal.le_antisymm ffp_creal_zero_lt_one.1 (h0 ▸ hWge1))⟩
  have hSpos : (0 : CReal) < CReal.ofRat (b.scaleDen : Rat) :=
    ffp_ofInt_pos (by have := hb.1.1; omega)
  refine ⟨hWge1, ?_⟩
  unfold FfpPtInBoxReal ffpEvalSurfReal
  exact ⟨ffp_div_le_div_of_cross hSpos hWpos hBnd.1,
         ffp_div_le_div_of_cross hWpos hSpos hBnd.2.1,
         ffp_div_le_div_of_cross hSpos hWpos hBnd.2.2.1,
         ffp_div_le_div_of_cross hWpos hSpos hBnd.2.2.2.1,
         ffp_div_le_div_of_cross hSpos hWpos hBnd.2.2.2.2.1,
         ffp_div_le_div_of_cross hWpos hSpos hBnd.2.2.2.2.2.1⟩

/-- Exact agreement of integer `ffpBernsteinScaled` with `q^d * ffpBernsteinReal d i (p/q)`. -/
public theorem ffp_bernsteinScaled_eq_real {d i p q : Nat}
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (hi : i ≤ d) (hpq : p ≤ q) (hq : 1 ≤ q) :
    CReal.ofRat ((ffpBernsteinScaled d i p q : Nat) : Rat) =
      CReal.ofRat (((q ^ d : Nat) : Rat)) *
        ffpBernsteinReal d i (CReal.ofRat (p : Rat) / CReal.ofRat (q : Rat)) := by
  have hqPos : (0 : CReal) < CReal.ofRat (q : Rat) := by
    have h := ffp_ofInt_pos (z := (q : Int)) (by omega)
    rwa [Rat.intCast_natCast] at h
  have hqNe : CReal.ofRat (q : Rat) ≠ 0 := fun h0 => hqPos.2 h0.symm
  have hsub : ((q - p : Nat) : Rat) = (q : Rat) - (p : Rat) := by
    have hZ : ((q - p : Nat) : Int) = (q : Int) - (p : Int) := by omega
    have hR := congrArg (fun z : Int => (z : Rat)) hZ
    simpa [Rat.intCast_sub, Rat.intCast_natCast] using hR
  have h2 : CReal.ofRat 2 = (2 : CReal) := rfl
  have h3 : CReal.ofRat 3 = (3 : CReal) := rfl
  have hdC : d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases hdC with rfl | rfl | rfl
  · have hiC : i = 0 ∨ i = 1 := by omega
    rcases hiC with rfl | rfl
    · simp only [ffpBernsteinScaled, ffpBernsteinReal, ↓reduceIte, Nat.pow_one]
      rw [hsub, CReal.ofRat_sub]; grind
    · simp only [ffpBernsteinScaled, ffpBernsteinReal, ↓reduceIte, Nat.pow_one]
      grind
  · have hiC : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have hq2 : CReal.ofRat (((q ^ 2 : Nat) : Rat)) = CReal.ofRat (q : Rat) *
      CReal.ofRat (q : Rat) := by
      rw [Nat.pow_two, Rat.natCast_mul, CReal.ofRat_mul]
    rcases hiC with rfl | rfl | rfl
    · simp only [ffpBernsteinScaled, ffpBernsteinReal, Nat.reduceEqDiff, ↓reduceIte,
        Rat.natCast_mul, CReal.ofRat_mul, hq2]
      rw [hsub, CReal.ofRat_sub]; grind
    · simp only [ffpBernsteinScaled, ffpBernsteinReal, Nat.reduceEqDiff, ↓reduceIte,
        Rat.natCast_mul, CReal.ofRat_mul, hq2, h2]
      rw [hsub, CReal.ofRat_sub]; grind
    · simp only [ffpBernsteinScaled, ffpBernsteinReal, Nat.reduceEqDiff, ↓reduceIte,
        Rat.natCast_mul, CReal.ofRat_mul, hq2]
      grind
  · have hiC : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    have hq3 : CReal.ofRat (((q ^ 3 : Nat) : Rat)) =
        CReal.ofRat (q : Rat) * CReal.ofRat (q : Rat) * CReal.ofRat (q : Rat) := by
      rw [show q ^ 3 = q * q * q from by simp [Nat.pow_succ], Rat.natCast_mul, Rat.natCast_mul,
        CReal.ofRat_mul, CReal.ofRat_mul]
    rcases hiC with rfl | rfl | rfl | rfl
    · simp only [ffpBernsteinScaled, ffpBernsteinReal, Nat.reduceEqDiff, ↓reduceIte,
        Rat.natCast_mul, CReal.ofRat_mul, hq3]
      rw [hsub, CReal.ofRat_sub]; grind
    · simp only [ffpBernsteinScaled, ffpBernsteinReal, Nat.reduceEqDiff, ↓reduceIte,
        Rat.natCast_mul, CReal.ofRat_mul, hq3, h3]
      rw [hsub, CReal.ofRat_sub]; grind
    · simp only [ffpBernsteinScaled, ffpBernsteinReal, Nat.reduceEqDiff, ↓reduceIte,
        Rat.natCast_mul, CReal.ofRat_mul, hq3, h3]
      rw [hsub, CReal.ofRat_sub]; grind
    · simp only [ffpBernsteinScaled, ffpBernsteinReal, Nat.reduceEqDiff, ↓reduceIte,
        Rat.natCast_mul, CReal.ofRat_mul, hq3]
      grind

/-- Exact agreement of integer `ffpEvalPatchPt` with `CReal³` `ffpEvalSurfReal` at `(pu/qu, pv/qv)`.
-/
public theorem ffp_evalPatchPt_eq_real {p : FfpPatch} {pu qu pv qv : Nat}
    (hp : FfpPatchValid p) (hqu : 1 ≤ qu) (hpu : pu ≤ qu) (hqv : 1 ≤ qv) (hpv : pv ≤ qv) :
    let uR := CReal.ofRat (pu : Rat) / CReal.ofRat (qu : Rat)
    let vR := CReal.ofRat (pv : Rat) / CReal.ofRat (qv : Rat)
    ffpRatPt3ToReal (ffpEvalPatchPt p pu qu pv qv) = ffpEvalSurfReal p uR vR := by
  intro uR vR
  let scale := CReal.ofRat ((qu ^ p.degU : Nat) : Rat) * CReal.ofRat ((qv ^ p.degV : Nat) : Rat)
  have hFold : ∀ (pairs : List (Nat × Nat))
      (accI : FfpRatPt3) (accR : CReal × CReal × CReal × CReal),
      (∀ ij ∈ pairs, ij.1 ≤ p.degU ∧ ij.2 ≤ p.degV) →
      CReal.ofRat (accI.wx : Rat) = scale * accR.1 →
      CReal.ofRat (accI.wy : Rat) = scale * accR.2.1 →
      CReal.ofRat (accI.wz : Rat) = scale * accR.2.2.1 →
      CReal.ofRat (accI.w : Rat) = scale * accR.2.2.2 →
      let rI := pairs.foldl (fun acc ij =>
        let q := ffpCtrlAt p.ctrl ij.1 ij.2
        let bb : Int := ((ffpBernsteinScaled p.degU ij.1 pu qu *
          ffpBernsteinScaled p.degV ij.2 pv qv : Nat) : Int)
        { wx := acc.wx + bb * q.wx, wy := acc.wy + bb * q.wy
          wz := acc.wz + bb * q.wz, w := acc.w + bb * q.w }) accI
      let rR := pairs.foldl (fun acc ij =>
        let q := ffpCtrlAt p.ctrl ij.1 ij.2
        let b := ffpBernsteinReal p.degU ij.1 uR * ffpBernsteinReal p.degV ij.2 vR
        ( acc.1 + b * CReal.ofRat (q.wx : Rat), acc.2.1 + b * CReal.ofRat (q.wy : Rat)
        , acc.2.2.1 + b * CReal.ofRat (q.wz : Rat), acc.2.2.2 + b * CReal.ofRat (q.w : Rat) )) accR
      CReal.ofRat (rI.wx : Rat) = scale * rR.1 ∧
      CReal.ofRat (rI.wy : Rat) = scale * rR.2.1 ∧
      CReal.ofRat (rI.wz : Rat) = scale * rR.2.2.1 ∧
      CReal.ofRat (rI.w : Rat) = scale * rR.2.2.2 := by
    intro pairs
    induction pairs with
    | nil => intro accI accR _ h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
    | cons ij rest ih =>
      intro accI accR hmem h1 h2 h3 h4
      simp only [List.foldl_cons]
      have hij := hmem ij (List.mem_cons_self ..)
      have hbu := ffp_bernsteinScaled_eq_real hp.1 hp.2.1 hij.1 hpu hqu
      have hbv := ffp_bernsteinScaled_eq_real hp.2.2.1 hp.2.2.2.1 hij.2 hpv hqv
      have hbb : CReal.ofRat (((ffpBernsteinScaled p.degU ij.1 pu qu *
            ffpBernsteinScaled p.degV ij.2 pv qv : Nat) : Int) : Rat) =
          scale * (ffpBernsteinReal p.degU ij.1 uR * ffpBernsteinReal p.degV ij.2 vR) := by
        rw [Rat.intCast_natCast, Rat.natCast_mul, CReal.ofRat_mul, hbu, hbv]; grind
      exact ih _ _ (fun xy hxy => hmem xy (List.mem_cons_of_mem ij hxy))
        (by rw [Rat.intCast_add, CReal.ofRat_add, ffp_ofInt_mul, h1, hbb]; grind)
        (by rw [Rat.intCast_add, CReal.ofRat_add, ffp_ofInt_mul, h2, hbb]; grind)
        (by rw [Rat.intCast_add, CReal.ofRat_add, ffp_ofInt_mul, h3, hbb]; grind)
        (by rw [Rat.intCast_add, CReal.ofRat_add, ffp_ofInt_mul, h4, hbb]; grind)
  have h0Eq : CReal.ofRat ((0 : Int) : Rat) = scale * (0 : CReal) := by
    rw [CReal.mul_zero]; rfl
  have hSc := hFold (ffpActivePairs p.degU p.degV) { wx := 0, wy := 0, wz := 0, w := 0 } (0, 0, 0,
    0)
    (fun ij hij => (ffp_mem_activePairs_iff ..).mp hij) h0Eq h0Eq h0Eq h0Eq
  have hquPos : (0 : CReal) < CReal.ofRat (qu : Rat) := by
    have h := ffp_ofInt_pos (z := (qu : Int)) (by omega); rwa [Rat.intCast_natCast] at h
  have hqvPos : (0 : CReal) < CReal.ofRat (qv : Rat) := by
    have h := ffp_ofInt_pos (z := (qv : Int)) (by omega); rwa [Rat.intCast_natCast] at h
  have hquPowPos : (0 : CReal) < CReal.ofRat ((qu ^ p.degU : Nat) : Rat) := by
    have h1 : 0 < qu ^ p.degU := Nat.pow_pos (by omega)
    have h := ffp_ofInt_pos (z := ((qu ^ p.degU : Nat) : Int)) (by omega)
    rwa [Rat.intCast_natCast] at h
  have hqvPowPos : (0 : CReal) < CReal.ofRat ((qv ^ p.degV : Nat) : Rat) := by
    have h1 : 0 < qv ^ p.degV := Nat.pow_pos (by omega)
    have h := ffp_ofInt_pos (z := ((qv ^ p.degV : Nat) : Int)) (by omega)
    rwa [Rat.intCast_natCast] at h
  have hScalePos : (0 : CReal) < scale := ffp_mul_pos hquPowPos hqvPowPos
  have hNatDiv01 : ∀ (a b : Nat), a ≤ b → (0 : CReal) < CReal.ofRat (b : Rat) →
      (0 : CReal) ≤ CReal.ofRat (a : Rat) / CReal.ofRat (b : Rat) ∧
      CReal.ofRat (a : Rat) / CReal.ofRat (b : Rat) ≤ (1 : CReal) := by
    intro a b hab hbPos
    have ha0 : (0 : CReal) ≤ CReal.ofRat (a : Rat) := by
      have h := ffp_ofInt_le (a := (0 : Int)) (b := (a : Int)) (by omega)
      rwa [Rat.intCast_natCast] at h
    have habR : CReal.ofRat (a : Rat) ≤ CReal.ofRat (b : Rat) := by
      have h := ffp_ofInt_le (a := (a : Int)) (b := (b : Int)) (by omega)
      rwa [Rat.intCast_natCast, Rat.intCast_natCast] at h
    constructor
    · have h1 := ffp_div_le_div_of_cross (a := 0) (b := 1) (c := CReal.ofRat (a : Rat))
        (d := CReal.ofRat (b : Rat)) ffp_creal_zero_lt_one hbPos
        (by rw [CReal.zero_mul, CReal.mul_one]; exact ha0)
      rwa [CReal.div_eq_mul_inv, CReal.zero_mul] at h1
    · have h1 := ffp_div_le_div_of_cross (a := CReal.ofRat (a : Rat))
        (b := CReal.ofRat (b : Rat)) (c := 1) (d := 1) hbPos ffp_creal_zero_lt_one
        (by rw [CReal.mul_one, CReal.one_mul]; exact habR)
      rwa [CReal.div_eq_mul_inv (1 : CReal) (1 : CReal), ffp_inv_one, CReal.mul_one] at h1
  have hu01 := hNatDiv01 pu qu hpu hquPos
  have hv01 := hNatDiv01 pv qv hpv hqvPos
  have hBox := ffp_computePatchAabb_encloses hp
  have hWge1 := (ffp_bernstein_partition_and_convex_hull hp hBox.1 hBox.2.2 uR vR
    hu01.1 hu01.2 hv01.1 hv01.2).1
  have hWRNe : (ffpEvalSurfHomReal p uR vR).2.2.2 ≠ 0 := fun h0 => by
    rw [h0] at hWge1
    exact ffp_creal_zero_lt_one.2 (CReal.le_antisymm ffp_creal_zero_lt_one.1 hWge1)
  have hScX : CReal.ofRat ((ffpEvalPatchPt p pu qu pv qv).wx : Rat) =
      scale * (ffpEvalSurfHomReal p uR vR).1 := hSc.1
  have hScY : CReal.ofRat ((ffpEvalPatchPt p pu qu pv qv).wy : Rat) =
      scale * (ffpEvalSurfHomReal p uR vR).2.1 := hSc.2.1
  have hScZ : CReal.ofRat ((ffpEvalPatchPt p pu qu pv qv).wz : Rat) =
      scale * (ffpEvalSurfHomReal p uR vR).2.2.1 := hSc.2.2.1
  have hScW : CReal.ofRat ((ffpEvalPatchPt p pu qu pv qv).w : Rat) =
      scale * (ffpEvalSurfHomReal p uR vR).2.2.2 := hSc.2.2.2
  have hWINe : CReal.ofRat ((ffpEvalPatchPt p pu qu pv qv).w : Rat) ≠ 0 := by
    rw [hScW]
    intro hz
    rcases CReal.mul_eq_zero_iff.mp hz with hs0 | hw0
    · exact hScalePos.2 hs0.symm
    · exact hWRNe hw0
  unfold ffpRatPt3ToReal ffpEvalSurfReal
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact ffp_div_eq_of_cross hWINe hWRNe (by rw [hScX, hScW]; grind)
  · exact ffp_div_eq_of_cross hWINe hWRNe (by rw [hScY, hScW]; grind)
  · exact ffp_div_eq_of_cross hWINe hWRNe (by rw [hScZ, hScW]; grind)

private theorem ffp_bernsteinReal_at_zero {d i : Nat} (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (hi : i ≤ d) :
    ffpBernsteinReal d i (0 : CReal) = if i = 0 then (1 : CReal) else 0 := by
  have hdC : d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases hdC with rfl | rfl | rfl
  · have hiC : i = 0 ∨ i = 1 := by omega
    rcases hiC with rfl | rfl <;> simp [ffpBernsteinReal] <;> grind
  · have hiC : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hiC with rfl | rfl | rfl <;> simp [ffpBernsteinReal] <;> grind
  · have hiC : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hiC with rfl | rfl | rfl | rfl <;> simp [ffpBernsteinReal] <;> grind

private theorem ffp_bernsteinReal_at_one {d i : Nat} (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (hi : i ≤ d) :
    ffpBernsteinReal d i (1 : CReal) = if i = d then (1 : CReal) else 0 := by
  have hdC : d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases hdC with rfl | rfl | rfl
  · have hiC : i = 0 ∨ i = 1 := by omega
    rcases hiC with rfl | rfl <;> simp [ffpBernsteinReal] <;> grind
  · have hiC : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hiC with rfl | rfl | rfl <;> simp [ffpBernsteinReal] <;> grind
  · have hiC : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hiC with rfl | rfl | rfl | rfl <;> simp [ffpBernsteinReal] <;> grind

private theorem ffp_evalSurfHomReal_corner (p : FfpPatch) (hp : FfpPatchValid p)
    (iu iv : Bool) :
    let u : CReal := if iu then 1 else 0
    let v : CReal := if iv then 1 else 0
    let ci : Nat := if iu then p.degU else 0
    let cj : Nat := if iv then p.degV else 0
    let q := ffpCtrlAt p.ctrl ci cj
    ffpEvalSurfHomReal p u v =
      (CReal.ofRat (q.wx : Rat), CReal.ofRat (q.wy : Rat),
       CReal.ofRat (q.wz : Rat), CReal.ofRat (q.w : Rat)) := by
  intro u v ci cj q
  unfold ffpEvalSurfHomReal
  have hEval : ∀ (pairs : List (Nat × Nat)) (acc : CReal × CReal × CReal × CReal),
      pairs.Nodup →
      (∀ ij ∈ pairs, ij.1 ≤ p.degU ∧ ij.2 ≤ p.degV) →
      pairs.foldl (fun a ij =>
        let r := ffpCtrlAt p.ctrl ij.1 ij.2
        let b := ffpBernsteinReal p.degU ij.1 u * ffpBernsteinReal p.degV ij.2 v
        (a.1 + b * CReal.ofRat (r.wx : Rat), a.2.1 + b * CReal.ofRat (r.wy : Rat),
         a.2.2.1 + b * CReal.ofRat (r.wz : Rat), a.2.2.2 + b * CReal.ofRat (r.w : Rat))) acc =
      if (ci, cj) ∈ pairs then
        (acc.1 + CReal.ofRat (q.wx : Rat), acc.2.1 + CReal.ofRat (q.wy : Rat),
         acc.2.2.1 + CReal.ofRat (q.wz : Rat), acc.2.2.2 + CReal.ofRat (q.w : Rat))
      else acc := by
    intro pairs
    induction pairs with
    | nil => intro acc _ _; simp
    | cons ij rest ih =>
      intro acc hnd hmem
      rcases List.nodup_cons.mp hnd with ⟨hnotin, hndR⟩
      have hij := hmem ij (List.mem_cons_self ..)
      have hbu : ffpBernsteinReal p.degU ij.1 u = if ij.1 = ci then 1 else 0 := by
        cases iu <;> simp only [u, ci, Bool.false_eq_true, ↓reduceIte]
        · exact ffp_bernsteinReal_at_zero hp.1 hp.2.1 hij.1
        · exact ffp_bernsteinReal_at_one hp.1 hp.2.1 hij.1
      have hbv : ffpBernsteinReal p.degV ij.2 v = if ij.2 = cj then 1 else 0 := by
        cases iv <;> simp only [v, cj, Bool.false_eq_true, ↓reduceIte]
        · exact ffp_bernsteinReal_at_zero hp.2.2.1 hp.2.2.2.1 hij.2
        · exact ffp_bernsteinReal_at_one hp.2.2.1 hp.2.2.2.1 hij.2
      simp only [List.foldl_cons]
      rw [ih _ hndR (fun xy hxy => hmem xy (List.mem_cons_of_mem ij hxy))]
      by_cases heq : ij = (ci, cj)
      · subst heq
        have hnotInRest : (ci, cj) ∉ rest := hnotin
        simp only [List.mem_cons, true_or, ↓reduceIte, hnotInRest, hbu, hbv, CReal.one_mul]
        rfl
      · have hzero : ffpBernsteinReal p.degU ij.1 u * ffpBernsteinReal p.degV ij.2 v = 0 := by
          rw [hbu, hbv]
          by_cases h1 : ij.1 = ci
          · have h2 : ij.2 ≠ cj := fun h2 => heq (Prod.ext h1 h2)
            simp [h1, h2, CReal.mul_zero]
          · simp [h1, CReal.zero_mul]
        have hne' : (ci, cj) ≠ ij := fun h => heq h.symm
        simp only [hzero, CReal.zero_mul, CReal.add_zero, List.mem_cons, hne', false_or]
  have hnd : (ffpActivePairs p.degU p.degV).Nodup := by
    have hduC : p.degU = 1 ∨ p.degU = 2 ∨ p.degU = 3 := by have := hp.1; have := hp.2.1; omega
    have hdvC : p.degV = 1 ∨ p.degV = 2 ∨ p.degV = 3 := by
      have := hp.2.2.1; have := hp.2.2.2.1; omega
    rcases hduC with h1 | h1 | h1 <;> rcases hdvC with h2 | h2 | h2 <;>
      rw [h1, h2] <;> decide
  have hIn : (ci, cj) ∈ ffpActivePairs p.degU p.degV := by
    rw [ffp_mem_activePairs_iff]
    cases iu <;> cases iv <;> simp [ci, cj]
  rw [hEval _ (0, 0, 0, 0) hnd (fun ij hij => (ffp_mem_activePairs_iff ..).mp hij),
      ite_eq_left hIn]
  simp [CReal.zero_add]

/-- Exact corner interpolation at all 4 corners `(0,0), (1,0), (0,1), (1,1)` in `CReal³`. -/
public theorem ffp_evalSurfReal_corners {p : FfpPatch} (hp : FfpPatchValid p) :
    ffpEvalSurfReal p 0 0 = ffpRatPt3ToReal (ffpCtrlAt p.ctrl 0 0) ∧
    ffpEvalSurfReal p 1 0 = ffpRatPt3ToReal (ffpCtrlAt p.ctrl p.degU 0) ∧
    ffpEvalSurfReal p 0 1 = ffpRatPt3ToReal (ffpCtrlAt p.ctrl 0 p.degV) ∧
    ffpEvalSurfReal p 1 1 = ffpRatPt3ToReal (ffpCtrlAt p.ctrl p.degU p.degV) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hc : ffpEvalSurfHomReal p 0 0 = _ := ffp_evalSurfHomReal_corner p hp false false
    unfold ffpEvalSurfReal ffpRatPt3ToReal; rw [hc]
    rfl
  · have hc : ffpEvalSurfHomReal p 1 0 = _ := ffp_evalSurfHomReal_corner p hp true false
    unfold ffpEvalSurfReal ffpRatPt3ToReal; rw [hc]
    rfl
  · have hc : ffpEvalSurfHomReal p 0 1 = _ := ffp_evalSurfHomReal_corner p hp false true
    unfold ffpEvalSurfReal ffpRatPt3ToReal; rw [hc]
    rfl
  · have hc : ffpEvalSurfHomReal p 1 1 = _ := ffp_evalSurfHomReal_corner p hp true true
    unfold ffpEvalSurfReal ffpRatPt3ToReal; rw [hc]
    rfl

/-! ## 4. Boundary Equality, Watertight Seams, & Producer Validity -/

private theorem ffp_evalSurfHomReal_u_edge (p : FfpPatch) (hp : FfpPatchValid p)
    (atOne : Bool) (v : CReal) :
    let u : CReal := if atOne then 1 else 0
    let ci : Nat := if atOne then p.degU else 0
    ffpEvalSurfHomReal p u v =
      (List.range (p.degV + 1)).foldl (fun acc j =>
        let q := ffpCtrlAt p.ctrl ci j
        let bv := ffpBernsteinReal p.degV j v
        (acc.1 + bv * CReal.ofRat (q.wx : Rat), acc.2.1 + bv * CReal.ofRat (q.wy : Rat),
         acc.2.2.1 + bv * CReal.ofRat (q.wz : Rat), acc.2.2.2 + bv * CReal.ofRat (q.w : Rat)))
        (0, 0, 0, 0) := by
  intro u ci
  unfold ffpEvalSurfHomReal ffpActivePairs
  have hRow0 : ∀ (i : Nat) (hi : i ≤ p.degU) (hiNe : i ≠ ci) (acc : CReal × CReal × CReal × CReal),
      ((List.range (p.degV + 1)).map fun j => (i, j)).foldl (fun a ij =>
        let r := ffpCtrlAt p.ctrl ij.1 ij.2
        let b := ffpBernsteinReal p.degU ij.1 u * ffpBernsteinReal p.degV ij.2 v
        (a.1 + b * CReal.ofRat (r.wx : Rat), a.2.1 + b * CReal.ofRat (r.wy : Rat),
         a.2.2.1 + b * CReal.ofRat (r.wz : Rat), a.2.2.2 +
           b * CReal.ofRat (r.w : Rat))) acc = acc := by
    intro i hi hiNe acc
    have hbu0 : ffpBernsteinReal p.degU i u = 0 := by
      cases atOne <;> simp only [u, ci, Bool.false_eq_true, ↓reduceIte] at hiNe ⊢
      · rw [ffp_bernsteinReal_at_zero hp.1 hp.2.1 hi, ite_eq_right hiNe]
      · rw [ffp_bernsteinReal_at_one hp.1 hp.2.1 hi, ite_eq_right hiNe]
    simp only [List.foldl_map, hbu0, CReal.zero_mul, CReal.add_zero]
    induction (List.range (p.degV + 1)) generalizing acc with
    | nil => rfl
    | cons j js ih =>
      rcases acc with ⟨a1, a2, a3, a4⟩
      exact ih (a1, a2, a3, a4)
  have hRow1 : ∀ (acc : CReal × CReal × CReal × CReal),
      ((List.range (p.degV + 1)).map fun j => (ci, j)).foldl (fun a ij =>
        let r := ffpCtrlAt p.ctrl ij.1 ij.2
        let b := ffpBernsteinReal p.degU ij.1 u * ffpBernsteinReal p.degV ij.2 v
        (a.1 + b * CReal.ofRat (r.wx : Rat), a.2.1 + b * CReal.ofRat (r.wy : Rat),
         a.2.2.1 + b * CReal.ofRat (r.wz : Rat), a.2.2.2 + b * CReal.ofRat (r.w : Rat))) acc =
      (List.range (p.degV + 1)).foldl (fun a j =>
        let r := ffpCtrlAt p.ctrl ci j
        let bv := ffpBernsteinReal p.degV j v
        (a.1 + bv * CReal.ofRat (r.wx : Rat), a.2.1 + bv * CReal.ofRat (r.wy : Rat),
         a.2.2.1 + bv * CReal.ofRat (r.wz : Rat), a.2.2.2 + bv * CReal.ofRat (r.w : Rat))) acc := by
    intro acc
    have hbu1 : ffpBernsteinReal p.degU ci u = 1 := by
      cases atOne <;> simp only [u, ci, Bool.false_eq_true, ↓reduceIte]
      · rw [ffp_bernsteinReal_at_zero hp.1 hp.2.1 (Nat.zero_le _), ite_eq_left rfl]
      · rw [ffp_bernsteinReal_at_one hp.1 hp.2.1 (Nat.le_refl _), ite_eq_left rfl]
    rw [List.foldl_map]
    simp only [hbu1, CReal.one_mul]
  have hMain : ∀ (is : List Nat) (acc : CReal × CReal × CReal × CReal),
      is.Nodup → (∀ i ∈ is, i ≤ p.degU) →
      (is.flatMap fun i => (List.range (p.degV + 1)).map fun j => (i, j)).foldl (fun a ij =>
        let r := ffpCtrlAt p.ctrl ij.1 ij.2
        let b := ffpBernsteinReal p.degU ij.1 u * ffpBernsteinReal p.degV ij.2 v
        (a.1 + b * CReal.ofRat (r.wx : Rat), a.2.1 + b * CReal.ofRat (r.wy : Rat),
         a.2.2.1 + b * CReal.ofRat (r.wz : Rat), a.2.2.2 + b * CReal.ofRat (r.w : Rat))) acc =
      if ci ∈ is then
        (List.range (p.degV + 1)).foldl (fun a j =>
          let r := ffpCtrlAt p.ctrl ci j
          let bv := ffpBernsteinReal p.degV j v
          (a.1 + bv * CReal.ofRat (r.wx : Rat), a.2.1 + bv * CReal.ofRat (r.wy : Rat),
           a.2.2.1 + bv * CReal.ofRat (r.wz : Rat), a.2.2.2 + bv * CReal.ofRat (r.w : Rat))) acc
      else acc := by
    intro is
    induction is with
    | nil => intro acc _ _; simp
    | cons i rest ih =>
      intro acc hnd hle
      rcases List.nodup_cons.mp hnd with ⟨hni, hndR⟩
      simp only [List.flatMap_cons, List.foldl_append]
      by_cases hEq : i = ci
      · subst hEq
        rw [hRow1, ih _ hndR (fun k hk => hle k (List.mem_cons_of_mem _ hk)),
            ite_eq_right hni, ite_eq_left (List.mem_cons_self ..)]
      · rw [hRow0 i (hle i (List.mem_cons_self ..)) hEq,
            ih _ hndR (fun k hk => hle k (List.mem_cons_of_mem _ hk))]
        have hne' : ci ≠ i := fun h => hEq h.symm
        simp only [List.mem_cons, hne', false_or]
  have hIn : ci ∈ List.range (p.degU + 1) := by
    rw [List.mem_range]; cases atOne <;> simp [ci]
  rw [hMain _ (0, 0, 0, 0) List.nodup_range (fun i hi => by rw [List.mem_range] at hi; omega),
      ite_eq_left hIn]

/-- Shared `u`-boundary control polygons imply exact `CReal³` seam curve equality! -/
public theorem ffp_u_seam_eq_of_boundary_eq {p1 p2 : FfpPatch}
    (hp1 : FfpPatchValid p1) (hp2 : FfpPatchValid p2)
    (hdv : p1.degV = p2.degV) (hB : ffpBoundaryU1 p1 = ffpBoundaryU0 p2) :
    ∀ v : CReal, ffpEvalSurfReal p1 1 v = ffpEvalSurfReal p2 0 v := by
  intro v
  unfold ffpEvalSurfReal
  have h1 : ffpEvalSurfHomReal p1 1 v = _ := ffp_evalSurfHomReal_u_edge p1 hp1 true v
  have h2 : ffpEvalSurfHomReal p2 0 v = _ := ffp_evalSurfHomReal_u_edge p2 hp2 false v
  rw [h1, h2]
  have hPt : ∀ j, j ≤ p1.degV → ffpCtrlAt p1.ctrl p1.degU j = ffpCtrlAt p2.ctrl 0 j := by
    intro j hj
    have heq := congrArg (fun l => l.getD j default) hB
    have hL : (ffpBoundaryU1 p1).getD j default = ffpCtrlAt p1.ctrl p1.degU j := by
      simp [ffpBoundaryU1, List.getD_eq_getElem?_getD, Nat.lt_succ_of_le hj]
    have hR : (ffpBoundaryU0 p2).getD j default = ffpCtrlAt p2.ctrl 0 j := by
      simp [ffpBoundaryU0, List.getD_eq_getElem?_getD, ← hdv, Nat.lt_succ_of_le hj]
    rwa [hL, hR] at heq
  have hEqFold : ∀ (js : List Nat) (acc : CReal × CReal × CReal × CReal),
      (∀ j ∈ js, j ≤ p1.degV) →
      js.foldl (fun a j =>
        let r := ffpCtrlAt p1.ctrl p1.degU j
        let bv := ffpBernsteinReal p1.degV j v
        (a.1 + bv * CReal.ofRat (r.wx : Rat), a.2.1 + bv * CReal.ofRat (r.wy : Rat),
         a.2.2.1 + bv * CReal.ofRat (r.wz : Rat), a.2.2.2 + bv * CReal.ofRat (r.w : Rat))) acc =
      js.foldl (fun a j =>
        let r := ffpCtrlAt p2.ctrl 0 j
        let bv := ffpBernsteinReal p2.degV j v
        (a.1 + bv * CReal.ofRat (r.wx : Rat), a.2.1 + bv * CReal.ofRat (r.wy : Rat),
         a.2.2.1 + bv * CReal.ofRat (r.wz : Rat), a.2.2.2 + bv * CReal.ofRat (r.w : Rat))) acc := by
    intro js
    induction js with
    | nil => intro acc _; rfl
    | cons j rest ih =>
      intro acc hle
      simp only [List.foldl_cons]
      have hBveq : ffpBernsteinReal p1.degV j v = ffpBernsteinReal p2.degV j v := by rw [hdv]
      rw [hPt j (hle j (List.mem_cons_self ..)), hBveq]
      exact ih _ (fun k hk => hle k (List.mem_cons_of_mem j hk))
  have hHom : (List.range (p1.degV + 1)).foldl (fun a j =>
        let r := ffpCtrlAt p1.ctrl p1.degU j
        let bv := ffpBernsteinReal p1.degV j v
        (a.1 + bv * CReal.ofRat (r.wx : Rat), a.2.1 + bv * CReal.ofRat (r.wy : Rat),
         a.2.2.1 + bv * CReal.ofRat (r.wz : Rat), a.2.2.2 +
           bv * CReal.ofRat (r.w : Rat))) (0,0,0,0) =
      (List.range (p2.degV + 1)).foldl (fun a j =>
        let r := ffpCtrlAt p2.ctrl 0 j
        let bv := ffpBernsteinReal p2.degV j v
        (a.1 + bv * CReal.ofRat (r.wx : Rat), a.2.1 + bv * CReal.ofRat (r.wy : Rat),
         a.2.2.1 + bv * CReal.ofRat (r.wz : Rat), a.2.2.2 +
           bv * CReal.ofRat (r.w : Rat))) (0,0,0,0) := by
    have hEq := hEqFold (List.range (p1.degV + 1)) (0, 0, 0, 0)
      (fun j hj => by rw [List.mem_range] at hj; omega)
    rw [show List.range (p2.degV + 1) = List.range (p1.degV + 1) from by rw [hdv]]
    exact hEq
  exact congrArg (fun h : CReal × CReal × CReal × CReal =>
    (h.1 / h.2.2.2, h.2.1 / h.2.2.2, h.2.2.1 / h.2.2.2)) hHom

private theorem ffp_extrudeSegPatch_ctrlAt (wp : FfpFrame) (h : Int)
    (seg : FfpBezier2DSeg) (pid i j : Nat) (hi : i ≤ 3) (hj : j ≤ 1) :
    ffpCtrlAt (ffpExtrudeSegPatch wp h seg pid).ctrl i j =
      let (bu, bv, bw) := ffpExtrudeSeg2DAt seg i
      ffpExtrudeMapPt wp h bu bv bw (j = 1) := by
  have hidx : i * 4 + j < 16 := by omega
  have hdiv : (i * 4 + j) / 4 = i := by omega
  have hmod : (i * 4 + j) % 4 = j := by omega
  simp [ffpExtrudeSegPatch, ffpCtrlAt, List.getD_eq_getElem?_getD, hidx, hdiv, hmod, hj]

/-- Every patch produced by `brep_ffp_extrude_bezier2d` is `FfpPatchValid` with certified AABB. -/
public theorem ffp_extrudeSegPatch_valid {wp : FfpFrame} {h : Int} {seg : FfpBezier2DSeg}
    (hWp : FfpFrameOk wp) (hH : h ≠ 0 ∧ ffpInBound h ffpHeightBound)
    (hSeg : FfpBezier2DSegValid seg) (pid : Nat) :
    FfpPatchValid (ffpExtrudeSegPatch wp h seg pid) ∧
    FfpBoxValid (ffpExtrudeSegPatch wp h seg pid).aabb ∧
    (∀ u v : CReal, (0 : CReal) ≤ u → u ≤ 1 → (0 : CReal) ≤ v → v ≤ 1 →
      FfpPtInBoxReal (ffpExtrudeSegPatch wp h seg pid).aabb
        (ffpEvalSurfReal (ffpExtrudeSegPatch wp h seg pid) u v)) := by
  have hV : FfpPatchValid (ffpExtrudeSegPatch wp h seg pid) := by
    refine ⟨by simp [ffpExtrudeSegPatch], by simp [ffpExtrudeSegPatch],
      by simp [ffpExtrudeSegPatch], by simp [ffpExtrudeSegPatch],
      by simp [ffpExtrudeSegPatch, ffpClampedKnots],
      by simp [ffpExtrudeSegPatch, ffpClampedKnots],
      by simp [ffpExtrudeSegPatch], fun i j hi hj => ?_⟩
    change FfpPatchPtValid (ffpCtrlAt (ffpExtrudeSegPatch wp h seg pid).ctrl i j)
    change i ≤ 3 at hi; change j ≤ 1 at hj
    rw [ffp_extrudeSegPatch_ctrlAt wp h seg pid i j hi hj]
    rcases hWp with ⟨⟨hs1, hs2⟩, ⟨hox1, hox2⟩, ⟨hoy1, hoy2⟩, ⟨hoz1, hoz2⟩,
      ⟨hux1, hux2⟩, ⟨huy1, huy2⟩, ⟨huz1, huz2⟩, ⟨hvx1, hvx2⟩, ⟨hvy1, hvy2⟩, ⟨hvz1, hvz2⟩,
      ⟨hwx1, hwx2⟩, ⟨hwy1, hwy2⟩, ⟨hwz1, hwz2⟩, _⟩
    rcases hSeg with ⟨_, ⟨hw01, hw02⟩, ⟨hw11, hw12⟩, ⟨hw21, hw22⟩, ⟨hw31, hw32⟩,
      ⟨hu01, hu02⟩, ⟨hv01, hv02⟩, ⟨hu11, hu12⟩, ⟨hv11, hv12⟩,
      ⟨hu21, hu22⟩, ⟨hv21, hv22⟩, ⟨hu31, hu32⟩, ⟨hv31, hv32⟩⟩
    have h2D :
        let t := ffpExtrudeSeg2DAt seg i
        3 ≤ t.2.2 ∧ t.2.2 ≤ 192 ∧ -49152 ≤ t.1 ∧ t.1 ≤ 49152 ∧
        -49152 ≤ t.2.1 ∧ t.2.1 ≤ 49152 := by
      unfold ffpExtrudeSeg2DAt ffpProfWeightMax ffpProfCoordBound at *
      have hiC : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hiC with rfl | rfl | rfl | rfl
      · simp; omega
      · by_cases hk : seg.segKind = ffpSegLine <;> simp [hk] <;> omega
      · by_cases hk : seg.segKind = ffpSegLine <;> simp [hk] <;> omega
      · simp; omega
    generalize ffpExtrudeSeg2DAt seg i = t2d at h2D ⊢
    rcases t2d with ⟨bu, bv, bw⟩
    dsimp only at h2D
    rcases h2D with ⟨hb1, hb2, hbu1, hbu2, hbv1, hbv2⟩
    unfold ffpExtrudeMapPt FfpPatchPtValid ffpInPosBound ffpInBound
      ffpPatchWeightMax ffpPatchCoordBound ffpOriginBound ffpAxisBound ffpHeightBound at *
    have hqw : 3 ≤ wp.s * bw ∧ wp.s * bw ≤ 49152 :=
      ffp_int_pos_mul_bound hs1 hs2 hb1 hb2 (by decide) (by decide)
    have hqox : -50331648 ≤ wp.s * bw * wp.ox ∧ wp.s * bw * wp.ox ≤ 50331648 :=
      ffp_int_mul_bound (by omega : -(49152 : Int) ≤ wp.s * bw) hqw.2 hox1 hox2
    have hqoy : -50331648 ≤ wp.s * bw * wp.oy ∧ wp.s * bw * wp.oy ≤ 50331648 :=
      ffp_int_mul_bound (by omega : -(49152 : Int) ≤ wp.s * bw) hqw.2 hoy1 hoy2
    have hqoz : -50331648 ≤ wp.s * bw * wp.oz ∧ wp.s * bw * wp.oz ≤ 50331648 :=
      ffp_int_mul_bound (by omega : -(49152 : Int) ≤ wp.s * bw) hqw.2 hoz1 hoz2
    have hux : -12582912 ≤ bu * wp.ux ∧ bu * wp.ux ≤ 12582912 :=
      ffp_int_mul_bound hbu1 hbu2 hux1 hux2
    have huy : -12582912 ≤ bu * wp.uy ∧ bu * wp.uy ≤ 12582912 :=
      ffp_int_mul_bound hbu1 hbu2 huy1 huy2
    have huz : -12582912 ≤ bu * wp.uz ∧ bu * wp.uz ≤ 12582912 :=
      ffp_int_mul_bound hbu1 hbu2 huz1 huz2
    have hvx : -12582912 ≤ bv * wp.vx ∧ bv * wp.vx ≤ 12582912 :=
      ffp_int_mul_bound hbv1 hbv2 hvx1 hvx2
    have hvy : -12582912 ≤ bv * wp.vy ∧ bv * wp.vy ≤ 12582912 :=
      ffp_int_mul_bound hbv1 hbv2 hvy1 hvy2
    have hvz : -12582912 ≤ bv * wp.vz ∧ bv * wp.vz ≤ 12582912 :=
      ffp_int_mul_bound hbv1 hbv2 hvz1 hvz2
    have hbh : -196608 ≤ bw * h ∧ bw * h ≤ 196608 :=
      ffp_int_mul_bound (by omega : -(192 : Int) ≤ bw) hb2 hH.2.1 hH.2.2
    have hdx : -50331648 ≤ bw * h * wp.wx ∧ bw * h * wp.wx ≤ 50331648 :=
      ffp_int_mul_bound hbh.1 hbh.2 hwx1 hwx2
    have hdy : -50331648 ≤ bw * h * wp.wy ∧ bw * h * wp.wy ≤ 50331648 :=
      ffp_int_mul_bound hbh.1 hbh.2 hwy1 hwy2
    have hdz : -50331648 ≤ bw * h * wp.wz ∧ bw * h * wp.wz ≤ 50331648 :=
      ffp_int_mul_bound hbh.1 hbh.2 hwz1 hwz2
    by_cases hj1 : j = 1
    · simp only [hj1, decide_true, ↓reduceIte]
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    · simp only [hj1, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  have hRawEq : (ffpExtrudeSegPatch wp h seg pid).aabb =
      ffpComputePatchAabb (ffpExtrudeSegPatch wp h seg pid) := by
    simp [ffpExtrudeSegPatch, ffpComputePatchAabb, ffpActiveCtrls]
  have hEnc := ffp_computePatchAabb_encloses hV
  rw [← hRawEq] at hEnc
  exact ⟨hV, hEnc.1, fun u v hu0 hu1 hv0 hv1 =>
    (ffp_bernstein_partition_and_convex_hull hV hEnc.1 hEnc.2.2 u v hu0 hu1 hv0 hv1).2⟩

private theorem ffp_loftPatch_ctrlAt (stations : List FfpRatPt3) (m nPts du mode k sIdx a j : Nat)
    (ha : a ≤ du) (hdu : du ≤ 3) (hj : j ≤ if mode = ffpModeCubic then 3 else 1) :
    ffpCtrlAt (ffpLoftPatch stations m nPts du mode k sIdx).ctrl a j =
      let rawIdx := sIdx * du + a
      let ptIdx := if rawIdx < nPts then rawIdx else rawIdx - nPts
      ffpLoftColEntry stations m nPts mode k ptIdx j := by
  have hidx : a * 4 + j < 16 := by split at hj <;> omega
  have hdiv : (a * 4 + j) / 4 = a := by split at hj <;> omega
  have hmod : (a * 4 + j) % 4 = j := by split at hj <;> omega
  simp [ffpLoftPatch, ffpCtrlAt, List.getD_eq_getElem?_getD, hidx, hdiv, hmod, ha, hj]

/-- Generalized loft/pipe patch validity for any station list bounded by `w ≤ 65536`, `|c| ≤ 2^26`.
-/
private theorem ffp_loftPatch_valid_gen {stations : List FfpRatPt3} {m nPts du mode k sIdx : Nat}
    (hm2 : 2 ≤ m) (hduC : du = 1 ∨ du = 3) (hmode : mode ≤ ffpModeCubic)
    (hn3 : 3 ≤ nPts) (hmod3 : du = 3 → nPts % 3 = 0)
    (hlen : stations.length = m * nPts)
    (hAll : ∀ q ∈ stations,
      ffpInPosBound q.w 65536 ∧ ffpInBound q.wx 67108864 ∧
      ffpInBound q.wy 67108864 ∧ ffpInBound q.wz 67108864)
    (hCubW : mode = ffpModeCubic →
      ∀ r ptIdx, r + 1 < m → ptIdx < nPts →
        let km := if 0 < r then r - 1 else 0
        let kp2 := if r + 2 < m then r + 2 else m - 1
        let w0 := (stations.getD (r * nPts + ptIdx) default).w
        let w1 := (stations.getD ((r + 1) * nPts + ptIdx) default).w
        let wm := (stations.getD (km * nPts + ptIdx) default).w
        let w2 := (stations.getD (kp2 * nPts + ptIdx) default).w
        1 ≤ 6 * w0 + w1 - wm ∧ 1 ≤ 6 * w1 + w0 - w2)
    (hk : k + 1 < m) (hs : sIdx < ffpLoopSegCount nPts du) :
    let p := ffpLoftPatch stations m nPts du mode k sIdx
    FfpPatchValid p ∧ FfpBoxValid p.aabb ∧
    (∀ u v : CReal, (0 : CReal) ≤ u → u ≤ 1 → (0 : CReal) ≤ v → v ≤ 1 →
      FfpPtInBoxReal p.aabb (ffpEvalSurfReal p u v)) := by
  intro p
  have hdu1 : 1 ≤ du := by omega
  have hdu3 : du ≤ 3 := by omega
  have hdv1 : 1 ≤ (if mode = ffpModeCubic then 3 else 1) := by split <;> omega
  have hdv3 : (if mode = ffpModeCubic then 3 else 1) ≤ 3 := by split <;> omega
  have hV : FfpPatchValid p := by
    refine ⟨hdu1, hdu3, hdv1, hdv3,
      by simp [p, ffpLoftPatch, ffpClampedKnots],
      by simp [p, ffpLoftPatch, ffpClampedKnots],
      by simp [p, ffpLoftPatch], fun a j ha hj => ?_⟩
    rw [show p.degU = du from rfl] at ha
    rw [show p.degV = (if mode = ffpModeCubic then 3 else 1) from rfl] at hj
    rw [ffp_loftPatch_ctrlAt stations m nPts du mode k sIdx a j ha hdu3 hj]
    let rawIdx := sIdx * du + a
    let ptIdx := if rawIdx < nPts then rawIdx else rawIdx - nPts
    have hptLt : ptIdx < nPts := by
      unfold ffpLoopSegCount at hs
      rcases hduC with rfl | rfl <;> (simp at hs; dsimp only [ptIdx, rawIdx]; split <;> omega)
    have hGetValid : ∀ r, r < m →
        let q := stations.getD (r * nPts + ptIdx) default
        ffpInPosBound q.w 65536 ∧ ffpInBound q.wx 67108864 ∧
        ffpInBound q.wy 67108864 ∧ ffpInBound q.wz 67108864 := by
      intro r hr
      have hidxLt : r * nPts + ptIdx < stations.length := by
        rw [hlen]
        have : (r + 1) * nPts ≤ m * nPts := Nat.mul_le_mul_right nPts hr
        have : r * nPts + nPts = (r + 1) * nPts := by rw [Nat.add_mul, Nat.one_mul]
        omega
      have hmem : stations.getD (r * nPts + ptIdx) default ∈ stations := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidxLt]
        exact List.getElem_mem hidxLt
      exact hAll _ hmem
    have hq0 := hGetValid k (by omega)
    have hq1 := hGetValid (k + 1) hk
    unfold ffpLoftColEntry
    by_cases hR : mode = ffpModeRuled
    · rw [ite_eq_left hR]
      have hjC : j = 0 ∨ j = 1 := by simp [hR, ffpModeRuled, ffpModeCubic] at hj; omega
      rcases hjC with rfl | rfl
      · rcases hq0 with ⟨⟨w1, w2⟩, ⟨x1, x2⟩, ⟨y1, y2⟩, ⟨z1, z2⟩⟩
        unfold FfpPatchPtValid ffpInPosBound ffpInBound ffpPatchWeightMax
          ffpPatchCoordBound at *
        dsimp only [ptIdx, rawIdx] at *
        simp only [↓reduceIte]
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega,
          by omega⟩⟩
      · rcases hq1 with ⟨⟨w1, w2⟩, ⟨x1, x2⟩, ⟨y1, y2⟩, ⟨z1, z2⟩⟩
        unfold FfpPatchPtValid ffpInPosBound ffpInBound ffpPatchWeightMax
          ffpPatchCoordBound at *
        dsimp only [ptIdx, rawIdx] at *
        simp only [Nat.reduceEqDiff, ↓reduceIte]
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega,
          by omega⟩⟩
    · rw [ite_eq_right hR]
      have hMode1 : mode = ffpModeCubic := by unfold ffpModeRuled ffpModeCubic at *; omega
      have hqm := hGetValid (if 0 < k then k - 1 else 0) (by split <;> omega)
      have hq2 := hGetValid (if k + 2 < m then k + 2 else m - 1) (by split <;> omega)
      have hCW := hCubW hMode1 k ptIdx hk hptLt
      rcases hq0 with ⟨⟨w0a, w0b⟩, ⟨x0a, x0b⟩, ⟨y0a, y0b⟩, ⟨z0a, z0b⟩⟩
      rcases hq1 with ⟨⟨w1a, w1b⟩, ⟨x1a, x1b⟩, ⟨y1a, y1b⟩, ⟨z1a, z1b⟩⟩
      rcases hqm with ⟨⟨wma, wmb⟩, ⟨xma, xmb⟩, ⟨yma, ymb⟩, ⟨zma, zmb⟩⟩
      rcases hq2 with ⟨⟨w2a, w2b⟩, ⟨x2a, x2b⟩, ⟨y2a, y2b⟩, ⟨z2a, z2b⟩⟩
      unfold ffpCatmullPt FfpPatchPtValid ffpInPosBound ffpInBound
        ffpPatchWeightMax ffpPatchCoordBound at *
      dsimp only [ptIdx, rawIdx] at *
      have hjC : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by simp [hMode1] at hj; omega
      rcases hjC with rfl | rfl | rfl | rfl <;>
        (simp only [Nat.reduceEqDiff, ↓reduceIte];
         exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega,
           by omega⟩⟩)
  have hRawEq : p.aabb = ffpComputePatchAabb p := by
    simp [p, ffpLoftPatch, ffpComputePatchAabb, ffpActiveCtrls]
  have hEnc := ffp_computePatchAabb_encloses hV
  rw [← hRawEq] at hEnc
  exact ⟨hV, hEnc.1, fun u v hu0 hu1 hv0 hv1 =>
    (ffp_bernstein_partition_and_convex_hull hV hEnc.1 hEnc.2.2 u v hu0 hu1 hv0 hv1).2⟩

/-- Every patch produced by `brep_ffp_loft_ruled_and_cubic` is `FfpPatchValid` with certified AABB.
-/
public theorem ffp_loftPatch_valid {stations : List FfpRatPt3} {m nPts du mode k sIdx : Nat}
    (hOk : FfpLoftValid stations m nPts du mode)
    (hk : k + 1 < m) (hs : sIdx < ffpLoopSegCount nPts du) :
    let p := ffpLoftPatch stations m nPts du mode k sIdx
    FfpPatchValid p ∧ FfpBoxValid p.aabb ∧
    (∀ u v : CReal, (0 : CReal) ≤ u → u ≤ 1 → (0 : CReal) ≤ v → v ≤ 1 →
      FfpPtInBoxReal p.aabb (ffpEvalSurfReal p u v)) := by
  rcases hOk with ⟨hm2, _, hduC, hmode, hn3, _, hmod3, hlen, hAll, hCubW⟩
  exact ffp_loftPatch_valid_gen hm2 hduC hmode hn3 hmod3 hlen
    (fun q hq => by
      rcases hAll q hq with ⟨⟨w1, w2⟩, ⟨x1, x2⟩, ⟨y1, y2⟩, ⟨z1, z2⟩⟩
      unfold ffpInPosBound ffpInBound ffpLoftWeightMax ffpLoftCoordBound at *; omega)
    hCubW hk hs

private theorem ffp_pipeStations_length (frames : List FfpFrame) (profile : List FfpRatPt2) :
    (ffpPipeStations frames profile).length = frames.length * profile.length := by
  unfold ffpPipeStations
  induction frames with
  | nil => simp
  | cons fr rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

public theorem ffp_pipeStations_getD (frames : List FfpFrame) (profile : List FfpRatPt2)
    {r i : Nat} (hr : r < frames.length) (hi : i < profile.length) :
    (ffpPipeStations frames profile).getD (r * profile.length + i) default =
      ffpPipeRingPt (frames.getD r default) (profile.getD i default) := by
  induction frames generalizing r with
  | nil => simp at hr
  | cons fr rest ih =>
    cases r with
    | zero =>
      simp only [ffpPipeStations, List.flatMap_cons, Nat.zero_mul, Nat.zero_add,
        List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by simp; exact hi), List.getElem?_map,
        List.getElem?_cons_zero, List.getElem?_eq_getElem hi]
      rfl
    | succ r' =>
      have hIdx : (r' + 1) * profile.length + i = profile.length + (r' * profile.length + i) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hGe : (profile.map fun pr => ffpPipeRingPt fr pr).length ≤
          (r' + 1) * profile.length + i := by simp; rw [hIdx]; omega
      simp only [ffpPipeStations, List.flatMap_cons, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right hGe, List.length_map, hIdx, Nat.add_sub_cancel_left,
        List.getElem?_cons_succ]
      have hrec := ih (r := r') (by simp only [List.length_cons] at hr; omega)
      simpa [ffpPipeStations, List.getD_eq_getElem?_getD] using hrec

/-- Every patch produced by `brep_ffp_pipe_sweep_frames` is `FfpPatchValid` with certified AABB. -/
public theorem ffp_pipePatch_valid {frames : List FfpFrame} {profile : List FfpRatPt2}
    {du curvDen mode k sIdx : Nat} (hPipe : FfpPipeValid frames profile du curvDen mode)
    (hk : k + 1 < frames.length) (hs : sIdx < ffpLoopSegCount profile.length du) :
    let p := ffpPipePatch frames profile du mode k sIdx
    FfpPatchValid p ∧ FfpBoxValid p.aabb ∧
    (∀ u v : CReal, (0 : CReal) ≤ u → u ≤ 1 → (0 : CReal) ≤ v → v ≤ 1 →
      FfpPtInBoxReal p.aabb (ffpEvalSurfReal p u v)) := by
  rcases hPipe with ⟨hm2, _, hduC, hmode, _, _, hn3, _, hmod3, hFr, hPr, _, hCubS⟩
  unfold ffpPipePatch
  refine ffp_loftPatch_valid_gen hm2 hduC hmode hn3 hmod3
    (ffp_pipeStations_length frames profile) ?_ ?_ hk hs
  · intro q hq
    unfold ffpPipeStations at hq
    obtain ⟨fr, hfrM, hqM⟩ := List.mem_flatMap.mp hq
    obtain ⟨pr, hprM, rfl⟩ := List.mem_map.mp hqM
    rcases (hFr fr hfrM).1 with ⟨⟨hs1, hs2⟩, ⟨hox1, hox2⟩, ⟨hoy1, hoy2⟩, ⟨hoz1, hoz2⟩,
      ⟨hux1, hux2⟩, ⟨huy1, huy2⟩, ⟨huz1, huz2⟩, ⟨hvx1, hvx2⟩, ⟨hvy1, hvy2⟩, ⟨hvz1, hvz2⟩, _⟩
    rcases hPr pr hprM with ⟨⟨hpw1, hpw2⟩, ⟨hpu1, hpu2⟩, ⟨hpv1, hpv2⟩⟩
    unfold ffpPipeRingPt ffpInPosBound ffpInBound ffpOriginBound ffpAxisBound
      ffpProfWeightMax ffpProfCoordBound at *
    have hw := ffp_int_pos_mul_bound hs1 hs2 hpw1 hpw2 (by decide) (by decide)
    have hx1 := ffp_int_mul_bound (by omega : -(16384 : Int) ≤ fr.s * pr.w) hw.2 hox1 hox2
    have hx2 := ffp_int_mul_bound hpu1 hpu2 hux1 hux2
    have hx3 := ffp_int_mul_bound hpv1 hpv2 hvx1 hvx2
    have hy1 := ffp_int_mul_bound (by omega : -(16384 : Int) ≤ fr.s * pr.w) hw.2 hoy1 hoy2
    have hy2 := ffp_int_mul_bound hpu1 hpu2 huy1 huy2
    have hy3 := ffp_int_mul_bound hpv1 hpv2 hvy1 hvy2
    have hz1 := ffp_int_mul_bound (by omega : -(16384 : Int) ≤ fr.s * pr.w) hw.2 hoz1 hoz2
    have hz2 := ffp_int_mul_bound hpu1 hpu2 huz1 huz2
    have hz3 := ffp_int_mul_bound hpv1 hpv2 hvz1 hvz2
    dsimp only
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · intro hMode r ptIdx hr hpt
    dsimp only
    have hCS := hCubS hMode r hr
    have hkmLt : (if 0 < r then r - 1 else 0) < frames.length := by split <;> omega
    have hkp2Lt : (if r + 2 < frames.length then r + 2 else frames.length - 1) < frames.length := by
      split <;> omega
    rw [ffp_pipeStations_getD frames profile (by omega) hpt,
        ffp_pipeStations_getD frames profile hr hpt,
        ffp_pipeStations_getD frames profile hkmLt hpt,
        ffp_pipeStations_getD frames profile hkp2Lt hpt]
    have hprMem : profile.getD ptIdx default ∈ profile := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpt]; exact List.getElem_mem hpt
    have hpw : 1 ≤ (profile.getD ptIdx default).w := (hPr _ hprMem).1.1
    simp only [ffpPipeRingPt]
    let s0 := (frames.getD r default).s
    let s1 := (frames.getD (r + 1) default).s
    let sm := (frames.getD (if 0 < r then r - 1 else 0) default).s
    let s2 := (frames.getD (if r + 2 < frames.length then r + 2 else frames.length - 1) default).s
    let pw := (profile.getD ptIdx default).w
    have hf1 : 6 * (s0 * pw) + s1 * pw - sm * pw = (6 * s0 + s1 - sm) * pw := by grind
    have hf2 : 6 * (s1 * pw) + s0 * pw - s2 * pw = (6 * s1 + s0 - s2) * pw := by grind
    change 1 ≤ 6 * (s0 * pw) + s1 * pw - sm * pw ∧ 1 ≤ 6 * (s1 * pw) + s0 * pw - s2 * pw
    rw [hf1, hf2]
    exact ⟨(ffp_int_pos_mul_bound hCS.1 (Int.le_refl _) hpw (Int.le_refl _)
              (by decide) (by decide)).1,
           (ffp_int_pos_mul_bound hCS.2 (Int.le_refl _) hpw (Int.le_refl _)
              (by decide) (by decide)).1⟩

/-- **[HEADLINE]** Exact `C⁰` watertight seam matching, cubic `C¹` interior tangent continuity,
and exact corner interpolation across ALL produced Extrude, Loft, and Pipe Sweep patches! -/
public theorem ffp_loft_pipe_seams_watertight :
    -- 1. Extrude closed loop u-seams are bit-identical & match in CReal^3
    (∀ (wp : FfpFrame) (segs : List FfpBezier2DSeg) (h : Int),
      FfpExtrudeValid wp segs h →
      ∀ (i : Nat) (_hi : i < segs.length),
        let nxt := if i + 1 < segs.length then i + 1 else 0
        let p1 := ffpExtrudeSegPatch wp h (segs.getD i default) i
        let p2 := ffpExtrudeSegPatch wp h (segs.getD nxt default) nxt
        ffpBoundaryU1 p1 = ffpBoundaryU0 p2 ∧
        ∀ v : CReal, ffpEvalSurfReal p1 1 v = ffpEvalSurfReal p2 0 v) ∧
    -- 2. Loft adjacent u-seams and v-seams are C^0 watertight, and cubic v-seams are C^1 continuous
    (∀ (stations : List FfpRatPt3) (m nPts du mode : Nat),
      FfpLoftValid stations m nPts du mode →
      let nSegs := ffpLoopSegCount nPts du
      (∀ k sIdx, k + 1 < m → sIdx < nSegs →
        let sNxt := if sIdx + 1 < nSegs then sIdx + 1 else 0
        let p1 := ffpLoftPatch stations m nPts du mode k sIdx
        let p2 := ffpLoftPatch stations m nPts du mode k sNxt
        ffpBoundaryU1 p1 = ffpBoundaryU0 p2 ∧
        ∀ v : CReal, ffpEvalSurfReal p1 1 v = ffpEvalSurfReal p2 0 v) ∧
      (∀ k sIdx, k + 2 < m → sIdx < nSegs →
        let p1 := ffpLoftPatch stations m nPts du mode k sIdx
        let p2 := ffpLoftPatch stations m nPts du mode (k + 1) sIdx
        ffpBoundaryV1 p1 = ffpBoundaryV0 p2 ∧
        (mode = ffpModeCubic → ffpTangentV1 p1 = ffpTangentV0 p2))) ∧
    -- 3. Pipe sweep adjacent rings & u-seams are C^0 watertight + cubic C^1 + non-foldback CReal
    (∀ (frames : List FfpFrame) (profile : List FfpRatPt2) (du curvDen mode : Nat),
      FfpPipeValid frames profile du curvDen mode →
      let nSegs := ffpLoopSegCount profile.length du
      (∀ k sIdx, k + 1 < frames.length → sIdx < nSegs →
        let sNxt := if sIdx + 1 < nSegs then sIdx + 1 else 0
        let p1 := ffpPipePatch frames profile du mode k sIdx
        let p2 := ffpPipePatch frames profile du mode k sNxt
        ffpBoundaryU1 p1 = ffpBoundaryU0 p2 ∧
        ∀ v : CReal, ffpEvalSurfReal p1 1 v = ffpEvalSurfReal p2 0 v) ∧
      (∀ k sIdx, k + 2 < frames.length → sIdx < nSegs →
        let p1 := ffpPipePatch frames profile du mode k sIdx
        let p2 := ffpPipePatch frames profile du mode (k + 1) sIdx
        ffpBoundaryV1 p1 = ffpBoundaryV0 p2 ∧
        (mode = ffpModeCubic → ffpTangentV1 p1 = ffpTangentV0 p2))) := by
  have hLoftCore : ∀ (stations : List FfpRatPt3) (m nPts du mode : Nat),
      2 ≤ m → (du = 1 ∨ du = 3) → mode ≤ ffpModeCubic → 3 ≤ nPts → (du = 3 → nPts % 3 = 0) →
      let nSegs := ffpLoopSegCount nPts du
      (∀ k sIdx, k + 1 < m → sIdx < nSegs →
        let sNxt := if sIdx + 1 < nSegs then sIdx + 1 else 0
        ffpBoundaryU1 (ffpLoftPatch stations m nPts du mode k sIdx) =
          ffpBoundaryU0 (ffpLoftPatch stations m nPts du mode k sNxt)) ∧
      (∀ k sIdx, k + 2 < m → sIdx < nSegs →
        let p1 := ffpLoftPatch stations m nPts du mode k sIdx
        let p2 := ffpLoftPatch stations m nPts du mode (k + 1) sIdx
        ffpBoundaryV1 p1 = ffpBoundaryV0 p2 ∧
        (mode = ffpModeCubic → ffpTangentV1 p1 = ffpTangentV0 p2)) := by
    intro stations m nPts du mode _ hduC hmode hn3 hmod3 nSegs
    have hdu3 : du ≤ 3 := by omega
    have hNptsEq : nSegs * du = nPts := by
      unfold nSegs ffpLoopSegCount
      rcases hduC with rfl | rfl
      · simp
      · simp; have := hmod3 rfl; omega
    constructor
    · intro k sIdx _ hs sNxt
      unfold ffpBoundaryU1 ffpBoundaryU0
      apply List.map_congr_left
      intro j hj
      rw [List.mem_range] at hj
      have hjLe : j ≤ if mode = ffpModeCubic then 3 else 1 := by
        change j < (if mode = ffpModeCubic then 3 else 1) + 1 at hj; omega
      change ffpCtrlAt (ffpLoftPatch stations m nPts du mode k sIdx).ctrl du j =
        ffpCtrlAt (ffpLoftPatch stations m nPts du mode k sNxt).ctrl 0 j
      rw [ffp_loftPatch_ctrlAt stations m nPts du mode k sIdx du j (Nat.le_refl _) hdu3 hjLe,
          ffp_loftPatch_ctrlAt stations m nPts du mode k sNxt 0 j (Nat.zero_le _) hdu3 hjLe]
      have hIdxEq : (if sIdx * du + du < nPts then sIdx * du + du else sIdx * du + du - nPts) =
          (if sNxt * du + 0 < nPts then sNxt * du + 0 else sNxt * du + 0 - nPts) := by
        dsimp only [sNxt]
        by_cases hlast : sIdx + 1 < nSegs
        · have hlt1 : sIdx * du + du < nPts := by
            have : (sIdx + 1) * du < nSegs * du := Nat.mul_lt_mul_of_pos_right hlast (by omega)
            rw [Nat.add_mul, Nat.one_mul] at this; omega
          simp [hlast, hlt1, Nat.add_mul, Nat.one_mul]
        · have hEq : sIdx + 1 = nSegs := by omega
          have hEqN : sIdx * du + du = nPts := by
            have : (sIdx + 1) * du = nSegs * du := congrArg (· * du) hEq
            rw [Nat.add_mul, Nat.one_mul] at this; omega
          have h0lt : 0 < nPts := by omega
          simp [hlast, hEqN, h0lt]
      simpa only [sNxt] using congrArg (fun idx => ffpLoftColEntry stations m nPts mode k idx j)
        hIdxEq
    · intro k sIdx hk2 _ p1 p2
      have hdv : p1.degV = if mode = ffpModeCubic then 3 else 1 := rfl
      constructor
      · unfold ffpBoundaryV1 ffpBoundaryV0
        apply List.map_congr_left
        intro a ha
        rw [List.mem_range] at ha
        have haLe : a ≤ du := by change a < du + 1 at ha; omega
        change ffpCtrlAt p1.ctrl a (if mode = ffpModeCubic then 3 else 1) =
          ffpCtrlAt p2.ctrl a 0
        rw [ffp_loftPatch_ctrlAt stations m nPts du mode k sIdx a _ haLe hdu3 (Nat.le_refl _),
            ffp_loftPatch_ctrlAt stations m nPts du mode (k + 1) sIdx a 0 haLe hdu3 (Nat.zero_le _)]
        unfold ffpLoftColEntry
        by_cases hR : mode = ffpModeRuled
        · simp [hR, ffpModeRuled, ffpModeCubic]
        · have hC : mode = ffpModeCubic := by unfold ffpModeRuled ffpModeCubic at *; omega
          simp [hC, ffpModeCubic, ffpModeRuled, ffpCatmullPt]
      · intro hC
        unfold ffpTangentV1 ffpTangentV0
        apply List.map_congr_left
        intro a ha
        rw [List.mem_range] at ha
        have haLe : a ≤ du := by change a < du + 1 at ha; omega
        have h3Le : 3 ≤ if mode = ffpModeCubic then 3 else 1 := by simp [hC]
        have h2Le : 2 ≤ if mode = ffpModeCubic then 3 else 1 := by simp [hC]
        have h1Le : 1 ≤ if mode = ffpModeCubic then 3 else 1 := by simp [hC]
        have h0Le : 0 ≤ if mode = ffpModeCubic then 3 else 1 := by simp [hC]
        dsimp only
        rw [ffp_loftPatch_ctrlAt stations m nPts du mode k sIdx a 3 haLe hdu3 h3Le,
            ffp_loftPatch_ctrlAt stations m nPts du mode k sIdx a 2 haLe hdu3 h2Le,
            ffp_loftPatch_ctrlAt stations m nPts du mode (k + 1) sIdx a 1 haLe hdu3 h1Le,
            ffp_loftPatch_ctrlAt stations m nPts du mode (k + 1) sIdx a 0 haLe hdu3 h0Le]
        unfold ffpLoftColEntry ffpCatmullPt
        have hNeR : mode ≠ ffpModeRuled := by rw [hC]; decide
        have hkp2 : k + 2 < m := hk2
        have h0lt : 0 < k + 1 := Nat.succ_pos k
        simp only [ite_eq_right hNeR, ite_eq_left hkp2, ite_eq_left h0lt, Nat.add_sub_cancel,
          Nat.reduceEqDiff, ↓reduceIte]
        have h2Eq : k + 1 + 1 = k + 2 := by omega
        rw [h2Eq]
        simp only [FfpRatPt3.mk.injEq]
        omega
  refine ⟨?_, ?_, ?_⟩
  · intro wp segs h hExt i hi nxt p1 p2
    have hnxtLt : nxt < segs.length := by
      dsimp only [nxt]
      split
      · assumption
      · exact Nat.zero_lt_of_lt hi
    have hCl := hExt.2.2.2.2.2.2 i hi
    have hMemI : segs.getD i default ∈ segs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
    have hMemN : segs.getD nxt default ∈ segs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hnxtLt]
      exact List.getElem_mem hnxtLt
    have hV1 := (ffp_extrudeSegPatch_valid hExt.1 ⟨hExt.2.2.2.1, hExt.2.2.2.2.1⟩
      (hExt.2.2.2.2.2.1 (segs.getD i default) hMemI) i).1
    have hV2 := (ffp_extrudeSegPatch_valid hExt.1 ⟨hExt.2.2.2.1, hExt.2.2.2.2.1⟩
      (hExt.2.2.2.2.2.1 (segs.getD nxt default) hMemN) nxt).1
    have hB : ffpBoundaryU1 p1 = ffpBoundaryU0 p2 := by
      unfold ffpBoundaryU1 ffpBoundaryU0
      apply List.map_congr_left
      intro j hj
      rw [List.mem_range] at hj
      have hjLe : j ≤ 1 := by change j < 2 at hj; omega
      change ffpCtrlAt p1.ctrl 3 j = ffpCtrlAt p2.ctrl 0 j
      rw [ffp_extrudeSegPatch_ctrlAt wp h _ i 3 j (Nat.le_refl _) hjLe,
          ffp_extrudeSegPatch_ctrlAt wp h _ nxt 0 j (Nat.zero_le _) hjLe]
      have hgi : segs.getD i default = segs[i]'hi := by
        simp [List.getD_eq_getElem?_getD, hi]
      have hgn : segs.getD nxt default = segs[nxt]'hnxtLt := by
        simp [List.getD_eq_getElem?_getD, hnxtLt]
      rw [hgi, hgn]
      simp only [ffpExtrudeSeg2DAt, Nat.reduceEqDiff, ↓reduceIte]
      rcases hCl with ⟨hu, hv, hw⟩
      rw [hu, hv, hw]
    exact ⟨hB, ffp_u_seam_eq_of_boundary_eq hV1 hV2 rfl hB⟩
  · intro stations m nPts du mode hLoft nSegs
    have hCore := hLoftCore stations m nPts du mode hLoft.1 hLoft.2.2.1 hLoft.2.2.2.1
      hLoft.2.2.2.2.1 hLoft.2.2.2.2.2.2.1
    refine ⟨fun k sIdx hk hs => ?_, hCore.2⟩
    have hB := hCore.1 k sIdx hk hs
    have hV1 := (ffp_loftPatch_valid hLoft hk hs).1
    have hsN : (if sIdx + 1 < nSegs then sIdx + 1 else 0) < nSegs := by split <;> omega
    have hV2 := (ffp_loftPatch_valid hLoft hk hsN).1
    exact ⟨hB, ffp_u_seam_eq_of_boundary_eq hV1 hV2 rfl hB⟩
  · intro frames profile du curvDen mode hPipe nSegs
    have hCore := hLoftCore (ffpPipeStations frames profile) frames.length profile.length du mode
      hPipe.1 hPipe.2.2.1 hPipe.2.2.2.1 hPipe.2.2.2.2.2.2.1 hPipe.2.2.2.2.2.2.2.2.1
    refine ⟨fun k sIdx hk hs => ?_, hCore.2⟩
    have hB := hCore.1 k sIdx hk hs
    have hV1 := (ffp_pipePatch_valid hPipe hk hs).1
    have hsN : (if sIdx + 1 < nSegs then sIdx + 1 else 0) < nSegs := by split <;> omega
    have hV2 := (ffp_pipePatch_valid hPipe hk hsN).1
    exact ⟨hB, ffp_u_seam_eq_of_boundary_eq hV1 hV2 rfl hB⟩

/-- Exact `CReal` pipe non-foldback clearance: `FfpPipeNoFoldback` guarantees
`((wu/w)² + (wv/w)²) * (curvNum / curvDen)² < 1` for every frame & profile control point! -/
public theorem ffp_pipe_nonfoldback_creal
    {frames : List FfpFrame} {profile : List FfpRatPt2} {du curvDen mode : Nat}
    (hPipe : FfpPipeValid frames profile du curvDen mode) :
    ∀ fr ∈ frames, ∀ pr ∈ profile,
      let u := CReal.ofRat (pr.wu : Rat) / CReal.ofRat (pr.w : Rat)
      let v := CReal.ofRat (pr.wv : Rat) / CReal.ofRat (pr.w : Rat)
      let k := CReal.ofRat (fr.curvNum : Rat) / CReal.ofRat (curvDen : Rat)
      (u * u + v * v) * (k * k) < (1 : CReal) := by
  intro fr hfr pr hpr u v k
  have hNF := hPipe.2.2.2.2.2.2.2.2.2.2.2.1 fr hfr pr hpr
  have hcdPos : (0 : CReal) < CReal.ofRat (curvDen : Rat) := by
    have h1 := hPipe.2.2.2.2.1
    have h := ffp_ofInt_pos (z := (curvDen : Int)) (by omega)
    rwa [Rat.intCast_natCast] at h
  have hpwPos : (0 : CReal) < CReal.ofRat (pr.w : Rat) :=
    ffp_ofInt_pos (by have := (hPipe.2.2.2.2.2.2.2.2.2.2.1 pr hpr).1.1; omega)
  have hDenPos : (0 : CReal) < (CReal.ofRat (pr.w : Rat) * CReal.ofRat (pr.w : Rat)) *
      (CReal.ofRat (curvDen : Rat) * CReal.ofRat (curvDen : Rat)) :=
    ffp_mul_pos (ffp_mul_pos hpwPos hpwPos) (ffp_mul_pos hcdPos hcdPos)
  have hNumLt :
      CReal.ofRat (((pr.wu * pr.wu + pr.wv * pr.wv) * (fr.curvNum * fr.curvNum) : Int) : Rat) <
      CReal.ofRat (((pr.w * pr.w) * ((curvDen : Int) * (curvDen : Int)) : Int) : Rat) := by
    rw [ffp_creal_lt_iff]
    refine ⟨ffp_ofInt_le (Int.le_of_lt hNF), fun hge => ?_⟩
    have hRat := (CReal.ofRat_le_iff _ _).mp hge
    have hInt := Rat.intCast_le_intCast.mp hRat
    omega
  have hpwNe : CReal.ofRat (pr.w : Rat) ≠ 0 := fun h0 => hpwPos.2 h0.symm
  have hcdNe : CReal.ofRat (curvDen : Rat) ≠ 0 := fun h0 => hcdPos.2 h0.symm
  have hRewL : (u * u + v * v) * (k * k) =
      CReal.ofRat (((pr.wu * pr.wu + pr.wv * pr.wv) * (fr.curvNum * fr.curvNum) : Int) : Rat) *
      ((CReal.ofRat (pr.w : Rat) * CReal.ofRat (pr.w : Rat)) *
       (CReal.ofRat (curvDen : Rat) * CReal.ofRat (curvDen : Rat)))⁻¹ := by
    simp only [u, v, k, Rat.intCast_mul, Rat.intCast_add, CReal.ofRat_mul, CReal.ofRat_add,
      CReal.div_eq_mul_inv]
    grind
  have hRewR : (1 : CReal) =
      CReal.ofRat (((pr.w * pr.w) * ((curvDen : Int) * (curvDen : Int)) : Int) : Rat) *
      ((CReal.ofRat (pr.w : Rat) * CReal.ofRat (pr.w : Rat)) *
       (CReal.ofRat (curvDen : Rat) * CReal.ofRat (curvDen : Rat)))⁻¹ := by
    have hEq : CReal.ofRat (((pr.w * pr.w) * ((curvDen : Int) * (curvDen : Int)) : Int) : Rat) =
        (CReal.ofRat (pr.w : Rat) * CReal.ofRat (pr.w : Rat)) *
        (CReal.ofRat (curvDen : Rat) * CReal.ofRat (curvDen : Rat)) := by
      simp [Rat.intCast_mul, Rat.intCast_natCast, CReal.ofRat_mul]
    rw [hEq, CReal.mul_inv_cancel (fun h0 => hDenPos.2 h0.symm)]
  rw [hRewL, hRewR]
  exact ffp_mul_lt_of_pos_right hNumLt (ffp_inv_pos hDenPos)

/-! ## 5. `<= std3` Compile-Time Axiom Guards (`100%` of Public Declarations) -/

#assert_std3 ffp_floorDiv_mul_le
#assert_std3 ffp_ceilDiv_le_mul
#assert_std3 ffp_floorDiv_le_ceilDiv
#assert_std3 ffp_floorCeil_bound
#assert_std3 ffp_mul128_limb_split
#assert_std3 ffp_computePatchAabb_encloses
#assert_std3 ffp_bernsteinReal_nonneg
#assert_std3 ffp_bernsteinReal_sum_one
#assert_std3 ffp_tensor_bernstein_sum_one
#assert_std3 ffp_bernstein_partition_and_convex_hull
#assert_std3 ffp_bernsteinScaled_eq_real
#assert_std3 ffp_evalPatchPt_eq_real
#assert_std3 ffp_evalSurfReal_corners
#assert_std3 ffp_u_seam_eq_of_boundary_eq
#assert_std3 ffp_extrudeSegPatch_valid
#assert_std3 ffp_loftPatch_valid
#assert_std3 ffp_pipeStations_getD
#assert_std3 ffp_pipePatch_valid
#assert_std3 ffp_loft_pipe_seams_watertight
#assert_std3 ffp_pipe_nonfoldback_creal

end LeanQbe.T.Examples.BRep.Proofs
