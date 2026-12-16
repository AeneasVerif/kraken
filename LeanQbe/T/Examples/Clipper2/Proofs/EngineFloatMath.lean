/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.CoreArith
public import LeanQbe.T.Examples.Clipper2.Ref.Engine
import LeanQbe.T.Examples.Clipper2.Proofs.CoreMath
import LeanQbe.T.Examples.Clipper2.Proofs.MicroKit
import LeanQbe.T.Examples.Clipper2.Proofs.EngineArithMath
/-!
  LeanQbe.T.Examples.Clipper2.Proofs.EngineFloatMath: Track B machine-checked IEEE-754 binary64
  (`IsIEEE64Rounding`) correctness proofs for `TopX` (`topXIEEE_error_bounds`) and the guarded
  128-bit fast-path comparator (`exactXLess128WithGuard_sound`).
  Pure Lean 4 (`Init` only), `0 omega`, `0 grind`, `0 sorry`, `0 native_decide`.
-/
set_option autoImplicit false
namespace LeanQbe.T.Examples.Clipper2.Proofs
open LeanQbe.T.Examples.Clipper2.Ref
/-! ## 0. Zero-`omega`, Zero-`grind` `Int` / `Rat` Micro-Kit -/
local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
private theorem mll {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  rat_mul_le_mul_of_nonneg_left h hc
private theorem mlr {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  rat_mul_le_mul_of_nonneg_right h hc
private theorem radd {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  rat_add_le_add h1 h2
private theorem rtr {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Rat.le_trans h1 h2
private theorem rnz {x : Rat} (hx : 0 < x) : x ≠ 0 := rat_ne_zero_of_pos hx
private theorem i_natAbs_le_of_bounds {x : Int} {B : Nat}
    (hlo : -(B : Int) ≤ x) (hhi : x ≤ (B : Int)) : x.natAbs ≤ B := by
  by_cases hx : 0 ≤ x
  · exact Int.ofNat_le.mp (Int.natAbs_of_nonneg hx ▸ hhi)
  · have hle : x ≤ 0 := Int.le_of_lt (Int.not_le.mp hx)
    have h1 : -x ≤ (B : Int) := by have := Int.neg_le_neg hlo; rwa [Int.neg_neg] at this
    exact Int.ofNat_le.mp (Int.ofNat_natAbs_of_nonpos hle ▸ h1)
private theorem validCoord_diff_natAbs {u v : Int} (hu : ValidCoord u) (hv : ValidCoord v) :
    (u - v).natAbs ≤ 2^62 := by
  have h1 := validCoord_bounds hu; have h2 := validCoord_bounds hv; rw [Int.sub_eq_add_neg]
  exact i_natAbs_le_of_bounds
    (Int.le_trans (by decide) (Int.add_le_add h1.1 (Int.neg_le_neg h2.2)))
    (Int.le_trans (Int.add_le_add h1.2 (Int.neg_le_neg h2.1)) (by decide))
private theorem r_add_neg (a : Rat) : a + -a = 0 := by rw [← Rat.sub_eq_add_neg, Rat.sub_self]
private theorem r_neg_add (a : Rat) : -a + a = 0 := by rw [Rat.add_comm, r_add_neg]
private theorem r_add_sub_cancel (a b : Rat) : b + (a - b) = a := by
  rw [Rat.sub_eq_add_neg, ← Rat.add_assoc, Rat.add_comm b a, Rat.add_assoc, r_add_neg, Rat.add_zero]
private theorem r_sub_add_cancel (a b : Rat) : (a - b) + b = a := by
  rw [Rat.add_comm, r_add_sub_cancel]
private theorem r_neg_sub (a b : Rat) : -(a - b) = b - a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]
private theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem r_sub_add_sub (a b c : Rat) : (a - b) + (b - c) = a - c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc, ← Rat.add_assoc (-b) b (-c),
      r_neg_add, Rat.zero_add, ← Rat.sub_eq_add_neg]
private theorem r_add_sub_add_right (a b c : Rat) : (a + c) - (b + c) = a - b := by
  rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc a c, Rat.add_left_comm c (-b) (-c),
      r_add_neg, Rat.add_zero, ← Rat.sub_eq_add_neg]
private theorem r_inv_one : (1 : Rat)⁻¹ = 1 := by
  have h := Rat.mul_inv_cancel (1 : Rat) (by decide); rwa [Rat.one_mul] at h
private theorem r_div_one (a : Rat) : a / 1 = a := by rw [Rat.div_def, r_inv_one, Rat.mul_one]
private theorem r_zero_div (a : Rat) : (0 : Rat) / a = 0 := by rw [Rat.div_def, Rat.zero_mul]
private theorem r_le_of_eq {a b : Rat} (h : a = b) : a ≤ b := h ▸ Rat.le_refl
private theorem r_mul_left_comm (a b c : Rat) : a * (b * c) = b * (a * c) := by
  rw [← Rat.mul_assoc, Rat.mul_comm a b, Rat.mul_assoc]
private theorem r_mul_mul_comm (a b c d : Rat) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Rat.mul_assoc, ← Rat.mul_assoc b c d, Rat.mul_comm b c, Rat.mul_assoc c b d, ← Rat.mul_assoc]
private theorem r_add_add_comm (a b c d : Rat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Rat.add_assoc, ← Rat.add_assoc b c d, Rat.add_comm b c, Rat.add_assoc c b d, ← Rat.add_assoc]
private theorem r_mul_inv {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  have hab : a * b ≠ 0 := fun h => ha (by
    have h1 := congrArg (· * b⁻¹) h
    rwa [Rat.zero_mul, Rat.mul_assoc, Rat.mul_inv_cancel b hb, Rat.mul_one] at h1)
  have hp : (a * b) * (a⁻¹ * b⁻¹) = 1 := by
    rw [r_mul_mul_comm, Rat.mul_inv_cancel a ha, Rat.mul_inv_cancel b hb, Rat.one_mul]
  calc (a * b)⁻¹ = (a * b)⁻¹ * ((a * b) * (a⁻¹ * b⁻¹)) := by rw [hp, Rat.mul_one]
    _ = a⁻¹ * b⁻¹ := by rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hab, Rat.one_mul]
private theorem r_div_mul_div (a b c d : Rat) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, r_mul_inv hb hd, r_mul_mul_comm]
private theorem r_div_add_div {a b c d : Rat} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b + c / d = (a * d + c * b) / (b * d) := by
  rw [Rat.div_def (a * d + c * b), Rat.add_mul, r_mul_inv hb hd,
      r_mul_mul_comm a d, Rat.mul_comm (b⁻¹) (d⁻¹), r_mul_mul_comm c b (d⁻¹) (b⁻¹),
      Rat.mul_inv_cancel _ hd, Rat.mul_inv_cancel _ hb, Rat.mul_one, Rat.mul_one,
      ← Rat.div_def, ← Rat.div_def]
private theorem r_div_sub_div {a b c d : Rat} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b - c / d = (a * d - c * b) / (b * d) := by
  rw [Rat.div_def (a * d - c * b), r_sub_mul, r_mul_inv hb hd,
      r_mul_mul_comm a d, Rat.mul_comm (b⁻¹) (d⁻¹), r_mul_mul_comm c b (d⁻¹) (b⁻¹),
      Rat.mul_inv_cancel _ hd, Rat.mul_inv_cancel _ hb, Rat.mul_one, Rat.mul_one,
      ← Rat.div_def, ← Rat.div_def]
private theorem r_mul_div_mul_right (a b c : Rat) (hc : c ≠ 0) : (a * c) / (b * c) = a / b := by
  by_cases hb : b = 0
  · subst hb; simp [Rat.div_def, Rat.zero_mul, Rat.inv_zero]
  · rw [← r_div_mul_div a b c c hb hc, Rat.div_def c c, Rat.mul_inv_cancel c hc, Rat.mul_one]
private theorem r_mul_div_mul_left (a b c : Rat) (hc : c ≠ 0) : (c * a) / (c * b) = a / b := by
  rw [Rat.mul_comm c a, Rat.mul_comm c b, r_mul_div_mul_right a b c hc]
private theorem r_neg_div_neg (a b : Rat) : (-a) / (-b) = a / b := by
  by_cases hb : b = 0
  · subst hb; simp [Rat.div_def, Rat.inv_zero]
  · rw [show -a = (-1 : Rat) * a by rw [Rat.neg_mul, Rat.one_mul],
        show -b = (-1 : Rat) * b by rw [Rat.neg_mul, Rat.one_mul],
        r_mul_div_mul_left a b (-1) (by decide)]
private abbrev qN (n : Nat) : Rat := @OfNat.ofNat Rat n (@Rat.instOfNat n)
private theorem r_nn (n : Nat) : (0 : Rat) ≤ qN n := Rat.intCast_nonneg.mpr (Int.natCast_nonneg n)
private theorem r_pos (n : Nat) (h : 0 < n := by decide) : (0 : Rat) < qN n :=
  Rat.intCast_pos.mpr (Int.natCast_pos.mpr h)
private theorem r_iadd (a b c : Nat) (h : a + b = c := by decide) :
    @OfNat.ofNat Rat a (@Rat.instOfNat a) + @OfNat.ofNat Rat b (@Rat.instOfNat b) =
    @OfNat.ofNat Rat c (@Rat.instOfNat c) := by
  change ((a : Int) : Rat) + ((b : Int) : Rat) = ((c : Int) : Rat)
  rw [← Rat.intCast_add, ← Int.natCast_add, h]
private theorem r_isub (a b c : Nat) (hle : b ≤ a := by decide) (h : a - b = c := by decide) :
    @OfNat.ofNat Rat a (@Rat.instOfNat a) - @OfNat.ofNat Rat b (@Rat.instOfNat b) =
    @OfNat.ofNat Rat c (@Rat.instOfNat c) := by
  change ((a : Int) : Rat) - ((b : Int) : Rat) = ((c : Int) : Rat)
  rw [← Rat.intCast_sub, ← Int.ofNat_sub hle, h]
private theorem r_imul (a b c : Nat) (h : a * b = c := by decide) :
    @OfNat.ofNat Rat a (@Rat.instOfNat a) * @OfNat.ofNat Rat b (@Rat.instOfNat b) =
    @OfNat.ofNat Rat c (@Rat.instOfNat c) := by
  change ((a : Int) : Rat) * ((b : Int) : Rat) = ((c : Int) : Rat)
  rw [← Rat.intCast_mul, ← Int.natCast_mul, h]
private theorem r_qpos (a b : Nat) (ha : 0 < a := by decide) (hb : 0 < b := by decide) :
    (0 : Rat) < qN a / qN b := rat_div_pos (Int.natCast_pos.mpr ha) (Int.natCast_pos.mpr hb)
private theorem r_qnn (a b : Nat) (hb : 0 < b := by decide) : (0 : Rat) ≤ qN a / qN b :=
  rat_div_nonneg (Int.natCast_nonneg a) (Int.natCast_pos.mpr hb)
private theorem r_qle (a b c d : Nat) (hb : 0 < b := by decide) (hd : 0 < d := by decide)
    (h : a * d ≤ c * b := by decide) : qN a / qN b ≤ qN c / qN d :=
  rat_div_le_div (Int.natCast_pos.mpr hb) (Int.natCast_pos.mpr hd)
    (by rw [← Int.natCast_mul, ← Int.natCast_mul]; exact Int.ofNat_le.mpr h)
private theorem r_qle_i (a b c : Nat) (hb : 0 < b := by decide) (h : a ≤ c * b := by decide) :
    qN a / qN b ≤ qN c :=
  rat_div_le_int (Int.natCast_pos.mpr hb) (by rw [← Int.natCast_mul]; exact Int.ofNat_le.mpr h)
private theorem r_qeq (a b c d : Nat) (hb : 0 < b := by decide) (hd : 0 < d := by decide)
    (h : a * d = c * b := by decide) : qN a / qN b = qN c / qN d :=
  Rat.le_antisymm (r_qle a b c d hb hd (Nat.le_of_eq h))
                  (r_qle c d a b hd hb (Nat.le_of_eq h.symm))
private theorem r_qadd (a b c d e f : Nat) (hb : 0 < b := by decide) (hd : 0 < d := by decide)
    (hf : 0 < f := by decide) (h : (a * d + c * b) * f = e * (b * d) := by decide) :
    @OfNat.ofNat Rat a (@Rat.instOfNat a) / @OfNat.ofNat Rat b (@Rat.instOfNat b) +
    @OfNat.ofNat Rat c (@Rat.instOfNat c) / @OfNat.ofNat Rat d (@Rat.instOfNat d) =
    @OfNat.ofNat Rat e (@Rat.instOfNat e) / @OfNat.ofNat Rat f (@Rat.instOfNat f) := by
  rw [r_div_add_div (rnz (r_pos b hb)) (rnz (r_pos d hd)), r_imul a d (a * d) rfl,
      r_imul c b (c * b) rfl, r_imul b d (b * d) rfl, r_iadd (a * d) (c * b) (a * d + c * b) rfl]
  exact r_qeq _ _ e f (Nat.mul_pos hb hd) hf h
private theorem r_qmul (a b c d e f : Nat) (hb : 0 < b := by decide) (hd : 0 < d := by decide)
    (hf : 0 < f := by decide) (h : (a * c) * f = e * (b * d) := by decide) :
    (@OfNat.ofNat Rat a (@Rat.instOfNat a) / @OfNat.ofNat Rat b (@Rat.instOfNat b)) *
    (@OfNat.ofNat Rat c (@Rat.instOfNat c) / @OfNat.ofNat Rat d (@Rat.instOfNat d)) =
    @OfNat.ofNat Rat e (@Rat.instOfNat e) / @OfNat.ofNat Rat f (@Rat.instOfNat f) := by
  rw [r_div_mul_div _ _ _ _ (rnz (r_pos b hb)) (rnz (r_pos d hd)),
      r_imul a c (a * c) rfl, r_imul b d (b * d) rfl]
  exact r_qeq _ _ e f (Nat.mul_pos hb hd) hf h
private theorem r_iadd_q (a c d e f : Nat) (hd : 0 < d := by decide) (hf : 0 < f := by decide)
    (h : (a * d + c) * f = e * d := by decide) :
    @OfNat.ofNat Rat a (@Rat.instOfNat a) +
    @OfNat.ofNat Rat c (@Rat.instOfNat c) / @OfNat.ofNat Rat d (@Rat.instOfNat d) =
    @OfNat.ofNat Rat e (@Rat.instOfNat e) / @OfNat.ofNat Rat f (@Rat.instOfNat f) := by
  rw [← r_div_one (@OfNat.ofNat Rat a (@Rat.instOfNat a))]
  exact r_qadd a 1 c d e f (by decide) hd hf (by simpa [Nat.mul_one, Nat.one_mul] using h)
private theorem r_qadd_i (a b c d e : Nat) (hb : 0 < b := by decide) (hd : 0 < d := by decide)
    (h : a * d + c * b = e * (b * d) := by decide) :
    @OfNat.ofNat Rat a (@Rat.instOfNat a) / @OfNat.ofNat Rat b (@Rat.instOfNat b) +
    @OfNat.ofNat Rat c (@Rat.instOfNat c) / @OfNat.ofNat Rat d (@Rat.instOfNat d) =
    @OfNat.ofNat Rat e (@Rat.instOfNat e) := by
  rw [r_qadd a b c d e 1 hb hd (by decide) (by rwa [Nat.mul_one]), r_div_one]
private theorem r_le_add_r {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := (Rat.add_le_add_right (c := a)).mpr hb; rwa [Rat.zero_add, Rat.add_comm] at h
private theorem r_le_add_l {a b : Rat} (ha : 0 ≤ a) : b ≤ a + b := by
  have h := (Rat.add_le_add_right (c := b)).mpr ha; rwa [Rat.zero_add] at h
private theorem r_nonneg_add {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b :=
  rtr ha (r_le_add_r hb)
private theorem r_sub_le_iff {a b c : Rat} : a - b ≤ c ↔ a ≤ c + b :=
  ⟨fun h => by have h1 := (Rat.add_le_add_right (c := b)).mpr h; rwa [r_sub_add_cancel] at h1,
   fun h => by
     have h1 := (Rat.add_le_add_right (c := -b)).mpr h
     rwa [← Rat.sub_eq_add_neg, Rat.add_assoc, r_add_neg, Rat.add_zero] at h1⟩
private theorem r_le_sub_iff {a b c : Rat} : a ≤ c - b ↔ a + b ≤ c :=
  ⟨fun h => by have h1 := (Rat.add_le_add_right (c := b)).mpr h; rwa [r_sub_add_cancel] at h1,
   fun h => by
     have h1 := (Rat.add_le_add_right (c := -b)).mpr h
     rwa [Rat.add_assoc, r_add_neg, Rat.add_zero, ← Rat.sub_eq_add_neg] at h1⟩
private theorem r_ax_add_bx (a b c x : Rat) (h : a + b = c) : a * x + b * x = c * x := by
  rw [← Rat.add_mul, h]
private theorem r_x_add_bx (b c x : Rat) (h : 1 + b = c) : x + b * x = c * x := by
  conv => lhs; arg 1; rw [← Rat.one_mul x]
  exact r_ax_add_bx 1 b c x h
private theorem r_x_add_x (x : Rat) : x + x = 2 * x := by
  have h := r_x_add_bx 1 2 x (r_iadd 1 1 2); rwa [Rat.one_mul] at h
private theorem r_inv_div_one (b : Int) (hb : b ≠ 0) : ((1 : Rat) / (b : Rat))⁻¹ = (b : Rat) :=
  (rat_div_inv (a := 1) (b := b) (by decide) hb).trans (r_div_one _)
private theorem r_mul_cancel_inv {a b : Rat} (hb : b ≠ 0) : a * b * b⁻¹ = a := by
  rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hb, Rat.mul_one]
private theorem r_mul_le4 {x y : Rat} (hy0 : 0 ≤ y) (hx : x ≤ 2) (hy : y ≤ 2) : x * y ≤ 4 :=
  rtr (mlr hx hy0) (rtr (mll hy (r_nn 2)) (r_le_of_eq (r_imul 2 2 4)))
private theorem r_int_abs_pos {n : Int} (h : n ≠ 0) :
    0 < ratAbs (n : Rat) ∧ (1 : Rat) ≤ ratAbs (n : Rat) := by
  rw [ratAbs_intCast]; have hp := Int.natAbs_pos.mpr h
  exact ⟨by rw [← Rat.intCast_natCast]; exact Rat.intCast_pos.mpr (Int.natCast_pos.mpr hp),
         by rw [show (1 : Rat) = ((1 : Nat) : Rat) from rfl]
            exact rat_natCast_le (Nat.succ_le_of_lt hp)⟩
private theorem r_neg_lt_abs {dy dyp : Int} (hlo : dy < dyp) (hhi : dyp < 0) :
    dyp.natAbs < dy.natAbs ∧ ratAbs (dyp : Rat) ≤ ratAbs (dy : Rat) := by
  have h1 := Int.neg_lt_neg hlo
  rw [← Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hhi),
      ← Int.ofNat_natAbs_of_nonpos (Int.le_of_lt (Int.lt_trans hlo hhi))] at h1
  have hlt := Int.ofNat_lt.mp h1
  exact ⟨hlt, by rw [ratAbs_intCast, ratAbs_intCast]; exact rat_natCast_le (Nat.le_of_lt hlt)⟩
private theorem rn_rel_abs_bounds {rn : Rat → Rat} {x uX : Rat}
    (herr : ratAbs (rn x - x) ≤ uX * ratAbs x) :
    (1 - uX) * ratAbs x ≤ ratAbs (rn x) ∧ ratAbs (rn x) ≤ (1 + uX) * ratAbs x := by
  constructor
  · have htr : ratAbs x ≤ ratAbs (rn x) + ratAbs (rn x - x) := by
      conv => lhs; rw [show x = rn x + -(rn x - x) by rw [r_neg_sub, r_add_sub_cancel]]
      simpa [ratAbs_neg] using ratAbs_add_le (rn x) (-(rn x - x))
    rw [r_sub_mul, Rat.one_mul, r_sub_le_iff]; exact rtr htr (radd Rat.le_refl herr)
  · conv => lhs; rw [(r_add_sub_cancel (rn x) x).symm]
    rw [Rat.add_mul, Rat.one_mul]; exact rtr (ratAbs_add_le _ _) (radd Rat.le_refl herr)
/-! ## 1. Private IEEE-754 `f64` Constants & Integer Conversion Helpers -/
set_option exponentiation.threshold 1100 in
private theorem f64_max_ge_pow2 (k : Nat) (hk : k ≤ 260) :
    ((2^k : Nat) : Rat) ≤ f64MaxFinite := by
  unfold f64MaxFinite
  have hm := mlr (show (1 : Rat) ≤ ((2^53 - 1 : Nat) : Rat) from rat_natCast_le (by decide))
    (Rat.le_of_lt (rat_pow2_pos 971))
  rw [Rat.one_mul] at hm; exact rtr (rat_pow2_le (Nat.le_trans hk (by decide))) hm
set_option exponentiation.threshold 1100 in
private theorem f64_const_facts :
    (0 : Rat) < f64Eps ∧ (0 : Rat) < f64SubnormalHalfUlp ∧
    ((2^256 : Nat) : Rat) * ((2^4 : Nat) : Rat) ≤ f64MaxFinite ∧
    f64SubnormalHalfUlp ≤ ((1 : Rat) / 1000000) * f64Eps ∧ f64Eps ≤ (1 : Rat) / 1000000 ∧
    f64SubnormalHalfUlp * ((2^65 : Nat) : Rat) < (1 : Rat) / ((2^53 : Nat) : Rat) := by
  have hu_pos : (0 : Rat) < f64Eps := by
    unfold f64Eps; rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr (rat_pow2_pos 53)
  have hη_pos : (0 : Rat) < f64SubnormalHalfUlp := by
    unfold f64SubnormalHalfUlp; rw [Rat.div_def, Rat.one_mul]
    exact Rat.inv_pos.mpr (rat_pow2_pos 1075)
  have hmax : ((2^256 : Nat) : Rat) * ((2^4 : Nat) : Rat) ≤ f64MaxFinite := by
    rw [← rat_pow2_mul 256 4]; exact f64_max_ge_pow2 260 (by decide)
  have hη_u : f64SubnormalHalfUlp ≤ ((1 : Rat) / 1000000) * f64Eps := by
    unfold f64SubnormalHalfUlp f64Eps
    have hinv := rat_inv_le_inv (r_pos 1000000)
      (rtr (rat_natCast_le (by decide : 1000000 ≤ 2^20)) (rat_pow2_le (by decide : 20 ≤ 1022)))
    have heq := (r_div_mul_div 1 _ 1 _ (rnz (rat_pow2_pos 1022)) (rnz (rat_pow2_pos 53))).symm
    rw [Rat.one_mul] at heq; rw [rat_pow2_mul 1022 53, heq]
    have hm := mlr hinv (Rat.le_of_lt hu_pos)
    rwa [← Rat.one_mul ((1000000 : Rat)⁻¹), ← Rat.div_def,
         ← Rat.one_mul (((2^1022 : Nat) : Rat)⁻¹), ← Rat.div_def] at hm
  have hu_sm : f64Eps ≤ (1 : Rat) / 1000000 := by
    unfold f64Eps; rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul]
    exact rat_inv_le_inv (r_pos 1000000)
      (rtr (rat_natCast_le (by decide : 1000000 ≤ 2^20)) (rat_pow2_le (by decide : 20 ≤ 53)))
  have hη65 : f64SubnormalHalfUlp * ((2^65 : Nat) : Rat) < (1 : Rat) / ((2^53 : Nat) : Rat) := by
    unfold f64SubnormalHalfUlp
    have hne65 := rnz (rat_pow2_pos 65); have hne1010 := rnz (rat_pow2_pos 1010)
    rw [rat_pow2_mul 1010 65, Rat.div_def (1 : Rat), r_mul_inv hne1010 hne65, Rat.one_mul,
        Rat.mul_assoc, Rat.inv_mul_cancel _ hne65, Rat.mul_one,
        ← Rat.one_mul (((2^1010 : Nat) : Rat)⁻¹), ← Rat.div_def]
    refine rat_lt_of_le_of_lt (rat_inv_pow2_le (by decide : 54 ≤ 1010)) ?_
    rw [rat_pow2_mul 1 53, show ((2^1 : Nat) : Rat) = 2 by decide, Rat.lt_iff_sub_pos]
    have hhalf : (1 : Rat) / ((2^53 : Nat) : Rat) - (1 : Rat) / (2 * ((2^53 : Nat) : Rat)) =
        ((1 : Rat) / 2) * ((1 : Rat) / ((2^53 : Nat) : Rat)) := by
      rw [r_div_mul_div 1 2 1 _ (by decide) (rnz (rat_pow2_pos 53)), Rat.one_mul]
      conv => lhs; arg 1; rw [← r_mul_div_mul_left 1 _ 2 (by decide)]
      rw [Rat.mul_one, Rat.div_def (2 : Rat), Rat.div_def (1 : Rat), ← r_sub_mul,
          r_isub 2 1 1, ← Rat.div_def]
    rw [hhalf]; exact Rat.mul_pos (r_qpos 1 2)
      (by rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr (rat_pow2_pos 53))
  exact ⟨hu_pos, hη_pos, hmax, hη_u, hu_sm, hη65⟩
private theorem f64_u'_facts :
    f64SubnormalHalfUlp ≤ f64Eps ∧ f64Eps + f64SubnormalHalfUlp ≤ (1 : Rat) / 500000 ∧
    f64Eps + f64SubnormalHalfUlp ≤ (1 : Rat) / 1000 := by
  rcases f64_const_facts with ⟨hu_pos, _, _, hη_u, hu_sm, _⟩
  have h1 : f64SubnormalHalfUlp ≤ f64Eps := by
    have h := mlr (r_qle_i 1 1000000 1) (Rat.le_of_lt hu_pos); rw [Rat.one_mul] at h
    exact rtr hη_u h
  have h2 : f64Eps + f64SubnormalHalfUlp ≤ (1 : Rat) / 500000 := by
    have ha := radd hu_sm (rtr h1 hu_sm); rwa [r_qadd 1 1000000 1 1000000 1 500000] at ha
  exact ⟨h1, h2, rtr h2 (r_qle 1 500000 1 1000)⟩
private theorem f64_int_rel_err (rn : Rat → Rat) (hrn : IsIEEE64Rounding rn)
    {n : Int} (hne : n ≠ 0) (hb : n.natAbs ≤ 2^62) :
    ratAbs (rn (n : Rat) - (n : Rat)) ≤ (f64Eps + f64SubnormalHalfUlp) * ratAbs (n : Rat) := by
  rcases f64_const_facts with ⟨_, hη_pos, _, _, _, _⟩
  have h1 := hrn.err_bound (n : Rat)
    (by rw [ratAbs_intCast]; exact rtr (rat_natCast_le hb) (f64_max_ge_pow2 62 (by decide)))
  have h2 := mll (r_int_abs_pos hne).2 (Rat.le_of_lt hη_pos)
  rw [Rat.mul_one] at h2; rw [Rat.add_mul]; exact rtr h1 (radd Rat.le_refl h2)
/-! ## 2. Universal IEEE-754 `TopX` Error Bounds & Fast-Path Soundness -/
private theorem exactOff_le_dx (dx dy dyp : Int) (hdyp_lo : dy < dyp) (hdyp_hi : dyp < 0) :
    ratAbs ((dx : Rat) * (dyp : Rat) / (dy : Rat)) ≤ ratAbs (dx : Rat) := by
  have hdy_p := (r_int_abs_pos (Int.ne_of_lt (Int.lt_trans hdyp_lo hdyp_hi))).1
  rw [ratAbs_div, ratAbs_mul, Rat.div_def]
  have hm := mlr (mll (r_neg_lt_abs hdyp_lo hdyp_hi).2 (ratAbs_nonneg (dx : Rat)))
    (Rat.le_of_lt (Rat.inv_pos.mpr hdy_p))
  rwa [r_mul_cancel_inv (rnz hdy_p)] at hm
private theorem topXIEEE_interior_err
    (rn : Rat → Rat) (hrn : IsIEEE64Rounding rn)
    (dx dy dyp : Int) (hdx_ne : dx ≠ 0) (hdyp_lo : dy < dyp) (hdyp_hi : dyp < 0)
    (hdx_b : dx.natAbs ≤ 2^62) (hdy_b : dy.natAbs ≤ 2^62)
    (uA uB uC : Rat) (huA0 : 0 ≤ uA) (huB0 : 0 ≤ uB) (huC0 : 0 ≤ uC)
    (huA1 : uA ≤ f64Eps + f64SubnormalHalfUlp)
    (huB1 : uB ≤ f64Eps + f64SubnormalHalfUlp)
    (huC1 : uC ≤ f64Eps + f64SubnormalHalfUlp)
    (ha_err : ratAbs (rn (dx : Rat) - (dx : Rat)) ≤ uA * ratAbs (dx : Rat))
    (hb_err : ratAbs (rn (dy : Rat) - (dy : Rat)) ≤ uB * ratAbs (dy : Rat))
    (hc_err : ratAbs (rn (dyp : Rat) - (dyp : Rat)) ≤ uC * ratAbs (dyp : Rat)) :
    let prod := fmul64 rn (fdiv64 rn (rn (dx : Rat)) (rn (dy : Rat))) (rn (dyp : Rat))
    let exactOff := (dx : Rat) * (dyp : Rat) / (dy : Rat)
    ratAbs (prod - exactOff) ≤
      ((uA * (1 + uC) + uC + uB) / (1 - uB) +
        (2 * f64Eps + f64Eps * f64Eps) * ((1 + uA) * (1 + uC) / (1 - uB))) * ratAbs exactOff +
      f64SubnormalHalfUlp * ((1 + f64Eps) * (1 + uC) * ratAbs (dyp : Rat) + 1) := by
  dsimp only
  let u := f64Eps; let η := f64SubnormalHalfUlp
  let dxA := ratAbs (dx : Rat); let dyA := ratAbs (dy : Rat); let dypA := ratAbs (dyp : Rat)
  let off := (dx : Rat) * (dyp : Rat) / (dy : Rat); let offA := ratAbs off
  rcases f64_const_facts with ⟨hu_pos, hη_pos, _, _, hu_sm, _⟩
  rcases f64_u'_facts with ⟨_, _, hu_small⟩
  have hhalf_1muB : (1 : Rat) / 2 ≤ 1 - uB := by
    rw [r_le_sub_iff]; exact rtr (radd Rat.le_refl (rtr huB1 hu_small))
      (by rw [r_qadd 1 2 1 1000 501 1000]; exact r_qle_i 501 1000 1)
  have huB_lt1 : 0 < 1 - uB := rat_lt_of_lt_of_le (r_qpos 1 2) hhalf_1muB
  let a := rn (dx : Rat); let b := rn (dy : Rat); let c := rn (dyp : Rat)
  have hdy_neg : dy < 0 := Int.lt_trans hdyp_lo hdyp_hi
  have hdx_pos : 0 < dxA := (r_int_abs_pos hdx_ne).1
  rcases r_int_abs_pos (Int.ne_of_lt hdy_neg) with ⟨hdy_pos, hdy_ge1⟩
  have hdyp_pos : 0 < dypA := (r_int_abs_pos (Int.ne_of_lt hdyp_hi)).1
  have ha_le := (rn_rel_abs_bounds ha_err).2; have hc_le := (rn_rel_abs_bounds hc_err).2
  have hb_ge := (rn_rel_abs_bounds hb_err).1
  have hb_pos : 0 < ratAbs b := rat_lt_of_lt_of_le (Rat.mul_pos huB_lt1 hdy_pos) hb_ge
  have hb_ne : b ≠ 0 := fun hz => by rw [hz] at hb_pos; unfold ratAbs at hb_pos; simp at hb_pos
  have hdy_ne : (dy : Rat) ≠ 0 := fun hz => Int.ne_of_lt hdy_neg (Rat.intCast_inj.mp hz)
  have hdyp_le_dy : dypA ≤ dyA := (r_neg_lt_abs hdyp_lo hdyp_hi).2
  have hneB := rnz huB_lt1; have hneDy := rnz hdy_pos
  have h1puA0 : 0 ≤ 1 + uA := r_nonneg_add (r_nn 1) huA0
  have h1puC0 : 0 ≤ 1 + uC := r_nonneg_add (r_nn 1) huC0
  have hab_bound : ratAbs (a / b) ≤ ((1 + uA) / (1 - uB)) * ratAbs ((dx : Rat) / (dy : Rat)) := by
    rw [ratAbs_div, ratAbs_div, Rat.div_def, Rat.div_def, Rat.div_def dxA,
        r_mul_mul_comm (1 + uA) (1 - uB)⁻¹, ← r_mul_inv hneB hneDy]
    exact rtr (mlr ha_le (Rat.le_of_lt (Rat.inv_pos.mpr hb_pos)))
      (mll (rat_inv_le_inv (Rat.mul_pos huB_lt1 hdy_pos) hb_ge)
        (Rat.mul_nonneg h1puA0 (Rat.le_of_lt hdx_pos)))
  have hexact_le_dx : offA ≤ dxA := exactOff_le_dx dx dy dyp hdyp_lo hdyp_hi
  have hdx_le62 : dxA ≤ ((2^62 : Nat) : Rat) := by
    dsimp [dxA]; rw [ratAbs_intCast]; exact rat_natCast_le hdx_b
  have hdy_le62 : dyA ≤ ((2^62 : Nat) : Rat) := by
    dsimp [dyA]; rw [ratAbs_intCast]; exact rat_natCast_le hdy_b
  have h1001 : (1 : Rat) + (1 : Rat) / 1000 ≤ 2 := by
    rw [r_iadd_q 1 1 1000 1001 1000]; exact r_qle_i 1001 1000 2
  have huA_le1 : 1 + uA ≤ 2 := rtr (radd Rat.le_refl (rtr huA1 hu_small)) h1001
  have huC_le1 : 1 + uC ≤ 2 := rtr (radd Rat.le_refl (rtr huC1 hu_small)) h1001
  have hinvB_le2 : (1 - uB)⁻¹ ≤ 2 := by
    have h := rat_inv_le_inv (r_qpos 1 2) hhalf_1muB
    rwa [show ((1 : Rat) / 2)⁻¹ = 2 from r_inv_div_one 2 (by decide)] at h
  have hab_le_max : ratAbs (a / b) ≤ f64MaxFinite := by
    have h1 : ratAbs ((dx : Rat) / (dy : Rat)) ≤ ((2^62 : Nat) : Rat) := by
      rw [ratAbs_div, Rat.div_def]
      have hi := rat_inv_le_inv (r_pos 1) hdy_ge1; rw [r_inv_one] at hi
      have hm := mll hi (Rat.le_of_lt hdx_pos); rw [Rat.mul_one] at hm; exact rtr hm hdx_le62
    have hfrac : (1 + uA) / (1 - uB) ≤ 4 := by
      rw [Rat.div_def]; exact r_mul_le4 (Rat.le_of_lt (Rat.inv_pos.mpr huB_lt1)) huA_le1 hinvB_le2
    have hprod := rtr hab_bound (rtr (mlr hfrac (ratAbs_nonneg _)) (mll h1 (r_nn 4)))
    rw [show (4 : Rat) = ((2^2 : Nat) : Rat) by decide, ← rat_pow2_mul 2 62] at hprod
    exact rtr hprod (f64_max_ge_pow2 64 (by decide))
  have htel : (a / b) * c - off =
      ((a - (dx : Rat)) * c * (dy : Rat) + (dx : Rat) * (c - (dyp : Rat)) * (dy : Rat) +
       (dx : Rat) * (dyp : Rat) * ((dy : Rat) - b)) / (b * (dy : Rat)) := by
    have hac : (a / b) * c = (a * c) / b := by
      rw [Rat.div_def, Rat.div_def, Rat.mul_assoc, Rat.mul_comm b⁻¹ c, ← Rat.mul_assoc]
    rw [hac, r_div_sub_div hb_ne hdy_ne]; congr 1
    rw [r_sub_mul a (dx : Rat) c, r_sub_mul (a * c) _ (dy : Rat),
        r_mul_sub (dx : Rat) c (dyp : Rat), r_sub_mul ((dx : Rat) * c) _ (dy : Rat),
        r_mul_sub ((dx : Rat) * (dyp : Rat)) (dy : Rat) b, r_sub_add_sub, r_sub_add_sub]
  have hstep1 : ratAbs ((a / b) * c - off) ≤ ((uA * (1 + uC) + uC + uB) / (1 - uB)) * offA := by
    rw [htel, ratAbs_div, ratAbs_mul b (dy : Rat), Rat.div_def]
    have hnum_le :
        ratAbs ((a - (dx : Rat)) * c * (dy : Rat) + (dx : Rat) * (c - (dyp : Rat)) * (dy : Rat) +
                (dx : Rat) * (dyp : Rat) * ((dy : Rat) - b)) ≤
        (uA * (1 + uC) + uC + uB) * (dxA * dypA * dyA) := by
      have h12 := rtr
        (ratAbs_add_le
          ((a - (dx : Rat)) * c * (dy : Rat) + (dx : Rat) * (c - (dyp : Rat)) * (dy : Rat))
          ((dx : Rat) * (dyp : Rat) * ((dy : Rat) - b)))
        (radd (ratAbs_add_le _ _) Rat.le_refl)
      have ht1 : ratAbs ((a - (dx : Rat)) * c * (dy : Rat)) ≤
          uA * (1 + uC) * (dxA * dypA * dyA) := by
        rw [ratAbs_mul, ratAbs_mul]
        exact rtr (mlr (rtr (mlr ha_err (ratAbs_nonneg c))
          (mll hc_le (Rat.mul_nonneg huA0 (Rat.le_of_lt hdx_pos)))) (Rat.le_of_lt hdy_pos))
          (r_le_of_eq (by rw [r_mul_mul_comm uA dxA (1 + uC), Rat.mul_assoc]))
      have ht2 : ratAbs ((dx : Rat) * (c - (dyp : Rat)) * (dy : Rat)) ≤
          uC * (dxA * dypA * dyA) := by
        rw [ratAbs_mul, ratAbs_mul]
        exact rtr (mlr (mll hc_err (Rat.le_of_lt hdx_pos)) (Rat.le_of_lt hdy_pos))
          (r_le_of_eq (by rw [r_mul_left_comm dxA uC, Rat.mul_assoc uC]))
      have ht3 : ratAbs ((dx : Rat) * (dyp : Rat) * ((dy : Rat) - b)) ≤
          uB * (dxA * dypA * dyA) := by
        rw [ratAbs_mul, ratAbs_mul, ← r_neg_sub b (dy : Rat), ratAbs_neg]
        exact rtr (mll hb_err (Rat.mul_nonneg (Rat.le_of_lt hdx_pos) (Rat.le_of_lt hdyp_pos)))
          (r_le_of_eq (by rw [r_mul_left_comm _ uB]))
      have hsum := radd (radd ht1 ht2) ht3; rw [← Rat.add_mul, ← Rat.add_mul] at hsum
      exact rtr h12 hsum
    have hden_ge : (1 - uB) * (dyA * dyA) ≤ ratAbs b * dyA := by
      rw [← Rat.mul_assoc]; exact mlr hb_ge (Rat.le_of_lt hdy_pos)
    have hinv := rat_inv_le_inv (Rat.mul_pos huB_lt1 (Rat.mul_pos hdy_pos hdy_pos)) hden_ge
    have hm1 := mlr hnum_le (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos hb_pos hdy_pos)))
    have hm2 := mll hinv
      (Rat.mul_nonneg (r_nonneg_add (r_nonneg_add (Rat.mul_nonneg huA0 h1puC0) huC0) huB0)
        (Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt hdx_pos) (Rat.le_of_lt hdyp_pos))
          (Rat.le_of_lt hdy_pos)))
    have hfinal : ((uA * (1 + uC) + uC + uB) * (dxA * dypA * dyA)) * ((1 - uB) * (dyA * dyA))⁻¹ =
        ((uA * (1 + uC) + uC + uB) / (1 - uB)) * offA := by
      dsimp only [offA, off]
      rw [ratAbs_div, ratAbs_mul, Rat.div_def, Rat.div_def,
          r_mul_inv hneB (rnz (Rat.mul_pos hdy_pos hdy_pos)), r_mul_inv hneDy hneDy,
          r_mul_mul_comm (uA * (1 + uC) + uC + uB), r_mul_mul_comm (dxA * dypA) dyA,
          Rat.mul_inv_cancel _ hneDy, Rat.mul_one]
    rw [← hfinal]; exact rtr hm1 hm2
  let abcA := ratAbs ((a / b) * c)
  have habc_le : abcA ≤ ((1 + uA) * (1 + uC) / (1 - uB)) * offA := by
    dsimp only [abcA, offA, off]; rw [ratAbs_mul]
    have hfrac_nn : 0 ≤ (1 + uA) / (1 - uB) := by
      rw [Rat.div_def]; exact Rat.mul_nonneg h1puA0 (Rat.le_of_lt (Rat.inv_pos.mpr huB_lt1))
    rw [show ((1 + uA) * (1 + uC) / (1 - uB)) * ratAbs ((dx : Rat) * (dyp : Rat) / (dy : Rat)) =
        (((1 + uA) / (1 - uB)) * ratAbs ((dx : Rat) / (dy : Rat))) * ((1 + uC) * dypA)
      by dsimp only [dypA]; rw [ratAbs_div, ratAbs_div, ratAbs_mul,
             Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def]; ac_rfl]
    exact rtr (mlr hab_bound (ratAbs_nonneg c))
      (mll hc_le (Rat.mul_nonneg hfrac_nn (ratAbs_nonneg _)))
  let dxF := fdiv64 rn a b
  have hstep2 : ratAbs (dxF * c - (a / b) * c) ≤ u * abcA + η * ratAbs c := by
    rw [← r_sub_mul, ratAbs_mul]
    have hm := mlr (hrn.err_bound (a / b) hab_le_max) (ratAbs_nonneg c)
    rw [Rat.add_mul, Rat.mul_assoc, ← ratAbs_mul (a / b) c] at hm; exact hm
  have hdxc_le : ratAbs (dxF * c) ≤ (1 + u) * abcA + η * ratAbs c := by
    conv => lhs; rw [(r_add_sub_cancel (dxF * c) ((a / b) * c)).symm]
    have htr := rtr (ratAbs_add_le ((a / b) * c) (dxF * c - (a / b) * c)) (radd Rat.le_refl hstep2)
    rwa [← Rat.add_assoc, r_x_add_bx u (1 + u) _ rfl] at htr
  have h1pu0 : 0 ≤ 1 + u := r_nonneg_add (r_nn 1) (Rat.le_of_lt hu_pos)
  have hdxc_max : ratAbs (dxF * c) ≤ f64MaxFinite := by
    have hfrac : (1 + uA) * (1 + uC) / (1 - uB) ≤ 8 := by
      rw [Rat.div_def]
      exact rtr (mlr (r_mul_le4 h1puC0 huA_le1 huC_le1) (Rat.le_of_lt (Rat.inv_pos.mpr huB_lt1)))
        (rtr (mll hinvB_le2 (r_nn 4)) (r_le_of_eq (r_imul 4 2 8)))
    have h1 := rtr habc_le (rtr (mlr hfrac (ratAbs_nonneg _))
      (mll (rtr hexact_le_dx hdx_le62) (r_nn 8)))
    have h2 := rtr hc_le (rtr (mlr huC_le1 (ratAbs_nonneg _))
      (mll (rtr hdyp_le_dy hdy_le62) (r_nn 2)))
    have hu1 : 1 + u ≤ 2 := rtr (radd Rat.le_refl hu_sm)
      (by rw [r_iadd_q 1 1 1000000 1000001 1000000]; exact r_qle_i 1000001 1000000 2)
    have hη1 : η ≤ 1 := rtr (r_le_add_l (Rat.le_of_lt hu_pos)) (rtr hu_small (r_qle_i 1 1000 1))
    have hsum := radd (rtr (mlr hu1 (ratAbs_nonneg _)) (mll h1 (r_nn 2)))
                      (rtr (mlr hη1 (ratAbs_nonneg _)) (mll h2 (r_nn 1)))
    rw [← Rat.mul_assoc, ← Rat.mul_assoc, r_imul 2 8 16, r_imul 1 2 2,
        r_ax_add_bx 16 2 18 _ (r_iadd 16 2 18)] at hsum
    have h67 := mlr (by decide : (18 : Rat) ≤ ((2^5 : Nat) : Rat)) (Rat.le_of_lt (rat_pow2_pos 62))
    rw [← rat_pow2_mul 5 62] at h67
    exact rtr hdxc_le (rtr hsum (rtr h67 (f64_max_ge_pow2 67 (by decide))))
  let prod := fmul64 rn dxF c
  rw [show prod - off = (prod - dxF * c) + ((dxF * c - (a / b) * c) + ((a / b) * c - off)) by
      rw [r_sub_add_sub, r_sub_add_sub]]
  have htot1 := rtr (ratAbs_add_le _ _) (radd (hrn.err_bound (dxF * c) hdxc_max)
    (rtr (ratAbs_add_le _ _) (radd hstep2 hstep1)))
  rw [← Rat.add_assoc (u * ratAbs (dxF * c) + η)] at htot1
  have htot2 : (u * ratAbs (dxF * c) + η) + (u * abcA + η * ratAbs c) ≤
      (2 * u + u * u) * abcA + η * ((1 + u) * ratAbs c + 1) := by
    have h1 := radd (radd (mll hdxc_le (Rat.le_of_lt hu_pos)) (Rat.le_refl (a := η)))
      (Rat.le_refl (a := u * abcA + η * ratAbs c))
    have hid : (u * ((1 + u) * abcA + η * ratAbs c) + η) + (u * abcA + η * ratAbs c) =
        (2 * u + u * u) * abcA + η * ((1 + u) * ratAbs c + 1) := by
      rw [← r_x_add_x u, Rat.mul_add, Rat.add_mul, Rat.add_mul, Rat.add_mul, Rat.one_mul,
          Rat.mul_add u, Rat.mul_add η, Rat.mul_one, Rat.add_mul 1 u, Rat.one_mul, Rat.mul_add η]
      ac_rfl
    rwa [hid] at h1
  have h2u_nn : 0 ≤ 2 * u + u * u := r_nonneg_add (Rat.mul_nonneg (r_nn 2) (Rat.le_of_lt hu_pos))
                 (Rat.mul_nonneg (Rat.le_of_lt hu_pos) (Rat.le_of_lt hu_pos))
  have htot4 : η * ((1 + u) * ratAbs c + 1) ≤ η * ((1 + u) * (1 + uC) * dypA + 1) := by
    have hm := mll hc_le h1pu0; rw [← Rat.mul_assoc] at hm
    exact mll (radd hm Rat.le_refl) (Rat.le_of_lt hη_pos)
  have hcomb := rtr htot1 (radd (rtr htot2 (radd (mll habc_le h2u_nn) htot4)) Rat.le_refl)
  rwa [show ((2 * u + u * u) * (((1 + uA) * (1 + uC) / (1 - uB)) * offA) +
        η * ((1 + u) * (1 + uC) * dypA + 1)) + ((uA * (1 + uC) + uC + uB) / (1 - uB)) * offA =
      ((uA * (1 + uC) + uC + uB) / (1 - uB) +
        (2 * u + u * u) * ((1 + uA) * (1 + uC) / (1 - uB))) * offA +
      η * ((1 + u) * (1 + uC) * dypA + 1) by
      rw [Rat.add_mul ((uA * (1 + uC) + uC + uB) / (1 - uB)),
          ← Rat.mul_assoc (2 * u + u * u)]; ac_rfl] at hcomb
private theorem topXIEEE_sub_exactX_split
    (rn : Rat → Rat) (e : ActiveEdge) (y : Int)
    (hy_ne_bot : y ≠ e.bot.y) (hy_ne_top : y ≠ e.top.y)
    (hx_ne : e.top.x ≠ e.bot.x) (hnh : e.top.y < e.bot.y) :
    let dx := e.top.x - e.bot.x; let dy := e.top.y - e.bot.y; let dyp := y - e.bot.y
    let prod := fmul64 rn (fdiv64 rn (rn (dx : Rat)) (rn (dy : Rat))) (rn (dyp : Rat))
    ratAbs ((topXIEEE rn e y : Rat) - exactX e y) ≤
      (1 : Rat) / 2 + ratAbs (prod - (dx : Rat) * (dyp : Rat) / (dy : Rat)) := by
  dsimp only; unfold topXIEEE getDxIEEE exactX
  simp only [beq_false_of_ne hy_ne_top, beq_false_of_ne hx_ne, beq_false_of_ne hy_ne_bot,
    beq_false_of_ne (fun h => Int.ne_of_lt hnh (Int.eq_of_sub_eq_zero h)),
    Bool.or_false, Bool.false_eq_true, ↓reduceIte, Rat.intCast_add]
  generalize fmul64 rn (fdiv64 rn (rn ((e.top.x - e.bot.x : Int) : Rat))
    (rn ((e.top.y - e.bot.y : Int) : Rat))) (rn ((y - e.bot.y : Int) : Rat)) = prod
  rw [show (((e.top.x - e.bot.x) * (e.bot.y - y) : Int) : Rat) /
      ((e.bot.y - e.top.y : Int) : Rat) =
      ((e.top.x - e.bot.x : Int) : Rat) * ((y - e.bot.y : Int) : Rat) /
      ((e.top.y - e.bot.y : Int) : Rat) by
    rw [← Int.neg_sub y e.bot.y, ← Int.neg_sub e.top.y e.bot.y, Int.mul_neg,
        Rat.intCast_neg, Rat.intCast_neg, r_neg_div_neg, Rat.intCast_mul],
    show ((e.bot.x : Rat) + (roundEvenRat prod : Rat)) -
      ((e.bot.x : Rat) + ((e.top.x - e.bot.x : Int) : Rat) * ((y - e.bot.y : Int) : Rat) /
        ((e.top.y - e.bot.y : Int) : Rat)) =
      ((roundEvenRat prod : Rat) - prod) +
      (prod - ((e.top.x - e.bot.x : Int) : Rat) * ((y - e.bot.y : Int) : Rat) /
        ((e.top.y - e.bot.y : Int) : Rat)) by
    rw [r_sub_add_sub, Rat.add_comm (e.bot.x : Rat), Rat.add_comm (e.bot.x : Rat) (_ / _),
        r_add_sub_add_right]]
  exact rtr (ratAbs_add_le _ _)
    (radd (ratAbs_le_iff.mpr (roundEvenRat_error_le_half _)) Rat.le_refl)
private theorem f64_tail_lt_eps (uC : Rat) (huC0 : 0 ≤ uC)
    (huC : uC ≤ f64Eps + f64SubnormalHalfUlp) (dyp : Int) (hdyp : dyp.natAbs ≤ 2^62) :
    f64SubnormalHalfUlp * ((1 + f64Eps) * (1 + uC) * ratAbs (dyp : Rat) + 1) <
      (1 : Rat) / ((2^53 : Nat) : Rat) := by
  rcases f64_const_facts with ⟨_, hη_pos, _, _, hu_sm, hη65⟩
  rcases f64_u'_facts with ⟨_, _, hu_small⟩
  have h1a : 1 + f64Eps ≤ 2 := rtr (radd Rat.le_refl hu_sm)
    (by rw [r_iadd_q 1 1 1000000 1000001 1000000]; exact r_qle_i 1000001 1000000 2)
  have h1b : 1 + uC ≤ 2 := rtr (radd Rat.le_refl (rtr huC hu_small))
    (by rw [r_iadd_q 1 1 1000 1001 1000]; exact r_qle_i 1001 1000 2)
  have hm := rtr (mlr (r_mul_le4 (r_nonneg_add (r_nn 1) huC0) h1a h1b) (ratAbs_nonneg _))
    (mll (by rw [ratAbs_intCast]; exact rat_natCast_le hdyp) (r_nn 4))
  have h65 : (4 : Rat) * ((2^62 : Nat) : Rat) + 1 ≤ ((2^65 : Nat) : Rat) := by
    rw [show (4 : Rat) = ((2^2 : Nat) : Rat) by decide, ← rat_pow2_mul 2 62,
        rat_pow2_mul 1 64, show ((2^1 : Nat) : Rat) = 2 by decide, ← r_x_add_x]
    exact radd Rat.le_refl (rat_pow2_le (a := 0) (b := 64) (by decide))
  exact rat_lt_of_le_of_lt (mll (rtr (radd hm Rat.le_refl) h65) (Rat.le_of_lt hη_pos)) hη65
private theorem diff_natAbs_50 {u v : Int} (hu : u.natAbs ≤ 2^50) (hv : v.natAbs ≤ 2^50) :
    (u - v).natAbs ≤ 2^51 :=
  Nat.le_trans (Int.natAbs_sub_le u v) (Nat.le_trans (Nat.add_le_add hu hv) (by decide))
private theorem f64Eps_mul_pow51 : f64Eps * ((2^51 : Nat) : Rat) = (1 : Rat) / 4 := by
  unfold f64Eps; have hne51 := rnz (rat_pow2_pos 51)
  rw [rat_pow2_mul 2 51, show ((2^2 : Nat) : Rat) = 4 by decide,
      Rat.div_def (1 : Rat), r_mul_inv (by decide) hne51, Rat.one_mul,
      Rat.mul_assoc, Rat.inv_mul_cancel _ hne51, Rat.mul_one,
      ← Rat.one_mul ((4 : Rat)⁻¹), ← Rat.div_def]
private theorem topXIEEE_err_all50
    (rn : Rat → Rat) (hrn : IsIEEE64Rounding rn) (e : ActiveEdge) (y : Int)
    (hy_lo : e.top.y < y) (hy_hi : y < e.bot.y) (hx_ne : e.top.x ≠ e.bot.x)
    (h50 : e.bot.x.natAbs ≤ 2^50 ∧ e.top.x.natAbs ≤ 2^50 ∧
           e.bot.y.natAbs ≤ 2^50 ∧ e.top.y.natAbs ≤ 2^50) :
    ratAbs ((topXIEEE rn e y : Rat) - exactX e y) < 1 := by
  let dx := e.top.x - e.bot.x; let dy := e.top.y - e.bot.y; let dyp := y - e.bot.y
  rcases f64_const_facts with ⟨hu_pos, hη_pos, _, _, _, _⟩
  have hdx51 : dx.natAbs ≤ 2^51 := diff_natAbs_50 h50.2.1 h50.1
  have hdy51 : dy.natAbs ≤ 2^51 := diff_natAbs_50 h50.2.2.2 h50.2.2.1
  have hdyp_lo : dy < dyp := Int.add_lt_add_right hy_lo (-e.bot.y)
  have hdyp_hi : dyp < 0 := i_sub_neg hy_hi
  have hdyp_lt_dy := (r_neg_lt_abs hdyp_lo hdyp_hi).1
  have hdyp51 : dyp.natAbs ≤ 2^51 := Nat.le_trans (Nat.le_of_lt hdyp_lt_dy) hdy51
  have hu'0 : 0 ≤ f64Eps + f64SubnormalHalfUlp :=
    r_nonneg_add (Rat.le_of_lt hu_pos) (Rat.le_of_lt hη_pos)
  have hex_int : ∀ (z : Int), z.natAbs ≤ 2^51 → ratAbs (rn (z : Rat) - (z : Rat)) ≤
      0 * ratAbs (z : Rat) := fun z hz => by
    rw [hrn.exact_int z (Nat.le_trans hz (by decide)), Rat.sub_self, Rat.zero_mul]; simp [ratAbs]
  have hfp := topXIEEE_interior_err rn hrn dx dy dyp
    (fun h => hx_ne (Int.eq_of_sub_eq_zero h)) hdyp_lo hdyp_hi
    (Nat.le_trans hdx51 (by decide)) (Nat.le_trans hdy51 (by decide))
    0 0 0 Rat.le_refl Rat.le_refl Rat.le_refl hu'0 hu'0 hu'0
    (hex_int dx hdx51) (hex_int dy hdy51) (hex_int dyp hdyp51)
  dsimp only at hfp
  have htri := rtr (topXIEEE_sub_exactX_split rn e y (Int.ne_of_lt hy_hi) (Int.ne_of_gt hy_lo)
    hx_ne (Int.lt_trans hy_lo hy_hi)) (radd Rat.le_refl hfp)
  have hex_le : ratAbs ((dx : Rat) * (dyp : Rat) / (dy : Rat)) ≤ ((2^51 - 1 : Nat) : Rat) := by
    have hdy_p := (r_int_abs_pos (Int.ne_of_lt (Int.lt_trans hdyp_lo hdyp_hi))).1
    rw [ratAbs_intCast] at hdy_p
    rw [ratAbs_div, ratAbs_mul, ratAbs_intCast, ratAbs_intCast, ratAbs_intCast, Rat.div_def]
    have hnum_le : dx.natAbs * dyp.natAbs ≤ (2^51 - 1) * dy.natAbs := by
      have hm1 := Nat.mul_le_mul hdx51 (Nat.le_sub_one_of_lt hdyp_lt_dy)
      have hsub1 : 2^51 * (dy.natAbs - 1) + 2^51 = 2^51 * dy.natAbs := by
        calc 2^51 * (dy.natAbs - 1) + 2^51 * 1 = 2^51 * (dy.natAbs - 1 + 1) :=
              (Nat.mul_add (2^51) (dy.natAbs - 1) 1).symm
          _ = 2^51 * dy.natAbs := by
              rw [Nat.sub_add_cancel
                (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hdyp_lt_dy))]
      have hsub2 : (2^51 - 1) * dy.natAbs + dy.natAbs = 2^51 * dy.natAbs := by
        rw [← Nat.add_one_mul, show (2^51 - 1) + 1 = 2^51 from by decide]
      exact Nat.le_of_add_le_add_right (b := 2^51)
        (Nat.le_trans (Nat.add_le_add_right hm1 (2^51))
          (by rw [hsub1, ← hsub2]; exact Nat.add_le_add_left hdy51 _))
    have hnumQ : (dx.natAbs : Rat) * (dyp.natAbs : Rat) ≤
        ((2^51 - 1 : Nat) : Rat) * (dy.natAbs : Rat) := by
      have h := rat_natCast_le hnum_le
      simpa only [← Rat.intCast_natCast, Int.natCast_mul, Rat.intCast_mul] using h
    have hm := mlr hnumQ (Rat.le_of_lt (Rat.inv_pos.mpr hdy_p))
    rwa [r_mul_cancel_inv (rnz hdy_p)] at hm
  have hterm1 : (2 * f64Eps + f64Eps * f64Eps) *
      ratAbs ((dx : Rat) * (dyp : Rat) / (dy : Rat)) ≤
      (1 : Rat) / 2 - (1 : Rat) / ((2^53 : Nat) : Rat) := by
    have hc_nn : 0 ≤ 2 * f64Eps + f64Eps * f64Eps :=
      r_nonneg_add (Rat.mul_nonneg (r_nn 2) (Rat.le_of_lt hu_pos))
                   (Rat.mul_nonneg (Rat.le_of_lt hu_pos) (Rat.le_of_lt hu_pos))
    have h51_sub : ((2^51 - 1 : Nat) : Rat) = ((2^51 : Nat) : Rat) - 1 := by
      rw [← Rat.intCast_natCast, Int.ofNat_sub (by decide : 1 ≤ 2^51),
          Rat.intCast_sub, Rat.intCast_natCast]; rfl
    refine rtr (mll hex_le hc_nn) ?_
    change (2 * f64Eps + f64Eps * f64Eps) * ((2^51 - 1 : Nat) : Rat) ≤ (1 : Rat) / 2 - f64Eps
    rw [h51_sub, r_mul_sub, Rat.mul_one, Rat.add_mul,
        Rat.mul_assoc 2 f64Eps, Rat.mul_assoc f64Eps f64Eps, f64Eps_mul_pow51,
        show (2 : Rat) * ((1 : Rat) / 4) = (1 : Rat) / 2 by
          conv => lhs; arg 1; rw [← r_div_one (2 : Rat)]
          exact r_qmul 2 1 1 4 1 2,
        Rat.le_iff_sub_nonneg]
    have hid : ((1 : Rat) / 2 - f64Eps) -
        (((1 : Rat) / 2 + f64Eps * ((1 : Rat) / 4)) - (2 * f64Eps + f64Eps * f64Eps)) =
        ((3 : Rat) / 4) * f64Eps + f64Eps * f64Eps := by
      rw [Rat.mul_comm f64Eps ((1 : Rat) / 4)]
      have h2 : (2 : Rat) * f64Eps =
          (f64Eps + ((1 : Rat) / 4) * f64Eps) + ((3 : Rat) / 4) * f64Eps := by
        rw [r_x_add_bx (1 / 4) (5 / 4) f64Eps (r_iadd_q 1 1 4 5 4),
            r_ax_add_bx (5 / 4) (3 / 4) 2 f64Eps (r_qadd_i 5 4 3 4 2)]
      rw [h2]; simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
      calc _ = ((1 : Rat) / 2 + -((1 : Rat) / 2)) + (-f64Eps + f64Eps) +
            (-((1 : Rat) / 4 * f64Eps) + (1 : Rat) / 4 * f64Eps) +
            ((3 : Rat) / 4 * f64Eps + f64Eps * f64Eps) := by ac_rfl
        _ = _ := by rw [r_add_neg, r_neg_add, r_neg_add, Rat.zero_add, Rat.zero_add, Rat.zero_add]
    rw [hid]
    exact r_nonneg_add (Rat.mul_nonneg (r_qnn 3 4) (Rat.le_of_lt hu_pos))
                       (Rat.mul_nonneg (Rat.le_of_lt hu_pos) (Rat.le_of_lt hu_pos))
  have hterm2 := f64_tail_lt_eps 0 Rat.le_refl hu'0 dyp (Nat.le_trans hdyp51 (by decide))
  rw [show ((0 : Rat) * (1 + 0) + 0 + 0) / (1 - 0) = 0 by
        rw [Rat.zero_mul, Rat.add_zero, Rat.add_zero, r_zero_div],
      show ((1 : Rat) + 0) * (1 + 0) / (1 - 0) = 1 by
        rw [Rat.add_zero, Rat.mul_one, Rat.sub_eq_add_neg, show -(0 : Rat) = 0 from rfl,
            Rat.add_zero, r_div_one],
      Rat.zero_add, Rat.mul_one] at htri
  refine rat_lt_of_le_of_lt htri ?_
  conv => rhs; rw [show (1 : Rat) = (1 : Rat) / 2 +
      (((1 : Rat) / 2 - (1 : Rat) / ((2^53 : Nat) : Rat)) + (1 : Rat) / ((2^53 : Nat) : Rat)) by
    rw [r_sub_add_cancel, r_qadd_i 1 2 1 2 1]]
  rw [Rat.lt_iff_sub_pos, Rat.add_comm ((1 : Rat) / 2),
      Rat.add_comm ((1 : Rat) / 2) (_ + _), r_add_sub_add_right,
      show (((1 : Rat) / 2 - (1 : Rat) / ((2^53 : Nat) : Rat)) +
          (1 : Rat) / ((2^53 : Nat) : Rat)) -
        (((2 * f64Eps + f64Eps * f64Eps) * ratAbs ((dx : Rat) * (dyp : Rat) / (dy : Rat))) +
         f64SubnormalHalfUlp * ((1 + f64Eps) * (1 + 0) * ratAbs (dyp : Rat) + 1)) =
        (((1 : Rat) / 2 - (1 : Rat) / ((2^53 : Nat) : Rat)) -
          (2 * f64Eps + f64Eps * f64Eps) * ratAbs ((dx : Rat) * (dyp : Rat) / (dy : Rat))) +
        ((1 : Rat) / ((2^53 : Nat) : Rat) -
          f64SubnormalHalfUlp * ((1 + f64Eps) * (1 + 0) * ratAbs (dyp : Rat) + 1)) by
      rw [Rat.sub_eq_add_neg, Rat.neg_add, r_add_add_comm,
          ← Rat.sub_eq_add_neg, ← Rat.sub_eq_add_neg]]
  exact rat_lt_of_lt_of_le ((Rat.lt_iff_sub_pos _ _).mp hterm2)
    (r_le_add_l ((Rat.le_iff_sub_nonneg _ _).mp hterm1))
private theorem topXIEEE_err_general
    (rn : Rat → Rat) (hrn : IsIEEE64Rounding rn) (e : ActiveEdge) (y : Int)
    (hbot : ValidPoint e.bot) (htop : ValidPoint e.top)
    (hy_lo : e.top.y < y) (hy_hi : y < e.bot.y) (hx_ne : e.top.x ≠ e.bot.x)
    (xOnly50 : Bool)
    (h50 : xOnly50 = true → e.bot.x.natAbs ≤ 2^50 ∧ e.top.x.natAbs ≤ 2^50) :
    ratAbs ((topXIEEE rn e y : Rat) - exactX e y) <
      if xOnly50 then (2 : Rat) else (2561 : Rat) := by
  let dx := e.top.x - e.bot.x; let dy := e.top.y - e.bot.y; let dyp := y - e.bot.y
  let u := f64Eps; let η := f64SubnormalHalfUlp; let u' := u + η
  rcases f64_const_facts with ⟨hu_pos, hη_pos, _, hη_u, hu_sm, _⟩
  rcases f64_u'_facts with ⟨_, hu'_sm, _⟩
  have hu'0 : 0 ≤ u' := r_nonneg_add (Rat.le_of_lt hu_pos) (Rat.le_of_lt hη_pos)
  have h1pu'0 : 0 ≤ 1 + u' := r_nonneg_add (r_nn 1) hu'0
  have hu'_le : u' ≤ ((1000001 : Rat) / 1000000) * u := by
    have ha := radd (Rat.le_refl (a := u)) hη_u
    rwa [r_x_add_bx (1 / 1000000) (1000001 / 1000000) u
      (r_iadd_q 1 1 1000000 1000001 1000000)] at ha
  have h499 : (499999 : Rat) / 500000 ≤ 1 - u' := by
    rw [r_le_sub_iff]
    exact rtr (radd Rat.le_refl hu'_sm) (r_le_of_eq (r_qadd_i 499999 500000 1 500000 1))
  have hpos_den : 0 < 1 - u' := rat_lt_of_lt_of_le (r_qpos 499999 500000) h499
  have hinv : (1 - u')⁻¹ ≤ (500000 : Rat) / 499999 := by
    have h := rat_inv_le_inv (r_qpos 499999 500000) h499
    rwa [show ((499999 : Rat) / 500000)⁻¹ = (500000 : Rat) / 499999 from
      rat_div_inv (a := 499999) (b := 500000) (by decide) (by decide)] at h
  have h1pu' : 1 + u' ≤ (500001 : Rat) / 500000 :=
    rtr (radd Rat.le_refl hu'_sm) (r_le_of_eq (r_iadd_q 1 1 500000 500001 500000))
  have h2u : 2 * u + u * u ≤ ((2000001 : Rat) / 1000000) * u := by
    have hm := radd (Rat.le_refl (a := (2 : Rat) * u)) (mlr hu_sm (Rat.le_of_lt hu_pos))
    rwa [r_ax_add_bx 2 (1 / 1000000) (2000001 / 1000000) u
      (r_iadd_q 2 1 1000000 2000001 1000000)] at hm
  have hdx_ne : dx ≠ 0 := fun h => hx_ne (Int.eq_of_sub_eq_zero h)
  have hdyp_lo : dy < dyp := Int.add_lt_add_right hy_lo (-e.bot.y)
  have hdyp_hi : dyp < 0 := i_sub_neg hy_hi
  have hdy_neg : dy < 0 := Int.lt_trans hdyp_lo hdyp_hi
  have hdx_b : dx.natAbs ≤ 2^62 := validCoord_diff_natAbs htop.1 hbot.1
  have hdy_b : dy.natAbs ≤ 2^62 := validCoord_diff_natAbs htop.2 hbot.2
  have hdyp_b : dyp.natAbs ≤ 2^62 :=
    Nat.le_trans (Nat.le_of_lt (r_neg_lt_abs hdyp_lo hdyp_hi).1) hdy_b
  have hfp := topXIEEE_interior_err rn hrn dx dy dyp hdx_ne hdyp_lo hdyp_hi hdx_b hdy_b
    u' u' u' hu'0 hu'0 hu'0 Rat.le_refl Rat.le_refl Rat.le_refl
    (f64_int_rel_err rn hrn hdx_ne hdx_b)
    (f64_int_rel_err rn hrn (Int.ne_of_lt hdy_neg) hdy_b)
    (f64_int_rel_err rn hrn (Int.ne_of_lt hdyp_hi) hdyp_b)
  dsimp only at hfp
  have htri := rtr (topXIEEE_sub_exactX_split rn e y (Int.ne_of_lt hy_hi) (Int.ne_of_gt hy_lo)
    hx_ne (Int.lt_trans hy_lo hy_hi)) (radd Rat.le_refl hfp)
  have htail_le : (1 : Rat) / ((2^53 : Nat) : Rat) ≤ (1 : Rat) / 1000 :=
    rtr (rat_inv_pow2_le (by decide : 10 ≤ 53))
      (by rw [show ((2^10 : Nat) : Rat) = 1024 by decide]; exact r_qle 1 1024 1 1000)
  have htail := rat_lt_of_lt_of_le (f64_tail_lt_eps u' hu'0 Rat.le_refl dyp hdyp_b) htail_le
  have h500_nn : (0 : Rat) ≤ (500001 : Rat) / 500000 := r_qnn 500001 500000
  have hp1 : (u' * (1 + u') + u' + u') / (1 - u') ≤
      ((1500001 : Rat) / 500000 * ((1000001 : Rat) / 1000000) * ((500000 : Rat) / 499999)) * u := by
    have hfac : u' * (1 + u') + u' + u' = ((1 + u') + 2) * u' := by
      rw [Rat.add_assoc (u' * _), r_x_add_x u', Rat.mul_comm u' (1 + u'), ← Rat.add_mul]
    have h1p2 : (1 + u') + 2 ≤ (1500001 : Rat) / 500000 := by
      have ha := radd h1pu' (Rat.le_refl (a := (2 : Rat)))
      rwa [Rat.add_comm ((500001 : Rat) / 500000) 2, r_iadd_q 2 500001 500000 1500001 500000] at ha
    rw [Rat.div_def, hfac]
    have hnum2 := rtr (mlr h1p2 hu'0) (mll hu'_le (r_qnn 1500001 500000))
    have hm := rtr (mlr hnum2 (Rat.le_of_lt (Rat.inv_pos.mpr hpos_den)))
      (mll hinv (Rat.mul_nonneg (r_qnn 1500001 500000)
        (Rat.mul_nonneg (r_qnn 1000001 1000000) (Rat.le_of_lt hu_pos))))
    exact rtr hm (r_le_of_eq (by ac_rfl))
  have hp2 : (2 * u + u * u) * ((1 + u') * (1 + u') / (1 - u')) ≤
      (((2000001 : Rat) / 1000000) * (((500001 : Rat) / 500000) * ((500001 : Rat) / 500000) *
         ((500000 : Rat) / 499999))) * u := by
    rw [Rat.div_def]
    have hsq := rtr (mlr h1pu' h1pu'0) (mll h1pu' h500_nn)
    have hf1 := rtr (mlr hsq (Rat.le_of_lt (Rat.inv_pos.mpr hpos_den)))
      (mll hinv (Rat.mul_nonneg h500_nn h500_nn))
    have hm1 := mlr h2u
      (Rat.mul_nonneg (Rat.mul_nonneg h1pu'0 h1pu'0) (Rat.le_of_lt (Rat.inv_pos.mpr hpos_den)))
    have hm2 := mll hf1 (Rat.mul_nonneg (r_qnn 2000001 1000000) (Rat.le_of_lt hu_pos))
    exact rtr hm1 (rtr hm2 (r_le_of_eq (by
      rw [Rat.mul_assoc ((2000001 : Rat) / 1000000) u, Rat.mul_comm u, ← Rat.mul_assoc])))
  have hconst : ((1500001 : Rat) / 500000 * ((1000001 : Rat) / 1000000) *
        ((500000 : Rat) / 499999)) + (((2000001 : Rat) / 1000000) *
        (((500001 : Rat) / 500000) * ((500001 : Rat) / 500000) * ((500000 : Rat) / 499999))) ≤
      (50001 : Rat) / 10000 := by
    rw [r_qmul 1500001 500000 1000001 1000000 (1500001 * 1000001) (500000 * 1000000),
        r_qmul (1500001 * 1000001) (500000 * 1000000) 500000 499999
          (1500001 * 1000001) (1000000 * 499999),
        r_qmul 500001 500000 500001 500000 (500001 * 500001) (500000 * 500000),
        r_qmul (500001 * 500001) (500000 * 500000) 500000 499999
          (500001 * 500001) (500000 * 499999),
        r_qmul 2000001 1000000 (500001 * 500001) (500000 * 499999)
          (2000001 * 500001 * 500001) (1000000 * 500000 * 499999),
        r_qadd (1500001 * 1000001) (1000000 * 499999)
          (2000001 * 500001 * 500001) (1000000 * 500000 * 499999)
          (1500001 * 1000001 * 500000 + 2000001 * 500001 * 500001) (1000000 * 500000 * 499999)]
    exact r_qle _ _ 50001 10000
  have hcoeff : (u' * (1 + u') + u' + u') / (1 - u') +
      (2 * u + u * u) * ((1 + u') * (1 + u') / (1 - u')) ≤ ((50001 : Rat) / 10000) * u := by
    have ha := radd hp1 hp2; rw [← Rat.add_mul ((1500001 : Rat) / 500000 * _ * _)] at ha
    exact rtr ha (mlr hconst (Rat.le_of_lt hu_pos))
  have h50001_nn : (0 : Rat) ≤ ((50001 : Rat) / 10000) * u :=
    Rat.mul_nonneg (r_qnn 50001 10000) (Rat.le_of_lt hu_pos)
  have hex_dx := exactOff_le_dx dx dy dyp hdyp_lo hdyp_hi
  have finish_strict : ∀ {A B C D E : Rat}, A ≤ (1 : Rat) / 2 + (B + C) →
      B ≤ D → C < (1 : Rat) / 1000 → (1 : Rat) / 2 + (D + (1 : Rat) / 1000) ≤ E → A < E := by
    intro A B C D E hA hBD hC hE
    have hlt : (1 : Rat) / 2 + (B + C) < (1 : Rat) / 2 + (D + (1 : Rat) / 1000) := by
      rw [Rat.lt_iff_sub_pos, Rat.add_comm ((1 : Rat) / 2),
          Rat.add_comm ((1 : Rat) / 2) (B + C), r_add_sub_add_right,
          show (D + (1 : Rat) / 1000) - (B + C) = (D - B) + ((1 : Rat) / 1000 - C) by
            rw [Rat.sub_eq_add_neg, Rat.neg_add, r_add_add_comm,
                ← Rat.sub_eq_add_neg, ← Rat.sub_eq_add_neg]]
      exact rat_lt_of_lt_of_le ((Rat.lt_iff_sub_pos _ _).mp hC)
        (r_le_add_l ((Rat.le_iff_sub_nonneg _ _).mp hBD))
    exact rat_lt_of_le_of_lt hA (rat_lt_of_lt_of_le hlt hE)
  cases xOnly50
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hex62 := rtr hex_dx (by rw [ratAbs_intCast]; exact rat_natCast_le hdx_b)
    have h512 : u * ((2^62 : Nat) : Rat) = 512 := by
      dsimp only [u]; unfold f64Eps
      rw [rat_pow2_mul 9 53, show ((2^9 : Nat) : Rat) = 512 by decide,
          Rat.div_def, Rat.one_mul, ← Rat.mul_assoc, Rat.mul_comm (((2^53 : Nat) : Rat)⁻¹) 512,
          Rat.mul_assoc, Rat.inv_mul_cancel _ (rnz (rat_pow2_pos 53)), Rat.mul_one]
    have hterm1 := rtr (mlr hcoeff (ratAbs_nonneg _)) (mll hex62 h50001_nn)
    rw [Rat.mul_assoc, h512] at hterm1
    refine finish_strict htri hterm1 htail ?_
    rw [← r_div_one (512 : Rat), r_qmul 50001 10000 512 1 (50001 * 512) 10000,
        r_qadd (50001 * 512) 10000 1 1000 (50001 * 512 + 10) 10000,
        r_qadd 1 2 (50001 * 512 + 10) 10000 (5000 + 50001 * 512 + 10) 10000]
    exact r_qle_i _ 10000 2561
  · simp only [↓reduceIte]; rcases h50 rfl with ⟨h50a, h50b⟩
    have hex51 := rtr hex_dx
      (by rw [ratAbs_intCast]; exact rat_natCast_le (diff_natAbs_50 h50b h50a))
    have hterm1 := rtr (mlr hcoeff (ratAbs_nonneg _)) (mll hex51 h50001_nn)
    rw [Rat.mul_assoc, f64Eps_mul_pow51] at hterm1
    refine finish_strict htri hterm1 htail ?_
    rw [r_qmul 50001 10000 1 4 50001 40000, r_qadd 50001 40000 1 1000 50041 40000,
        r_qadd 1 2 50041 40000 70041 40000]
    exact r_qle_i 70041 40000 2
/-- HEADLINE TRACK-B THEOREM 3 (Universal IEEE-754 `TopX` Error Bounds). -/
public theorem topXIEEE_error_bounds
    (rn : Rat → Rat) (hrn : IsIEEE64Rounding rn) (e : ActiveEdge) (y : Int)
    (hbot : ValidPoint e.bot) (htop : ValidPoint e.top)
    (hy_lo : e.top.y ≤ y) (hy_hi : y ≤ e.bot.y) (hnh : e.top.y < e.bot.y) :
    ((y = e.bot.y ∨ y = e.top.y ∨ e.top.x = e.bot.x) → (topXIEEE rn e y : Rat) = exactX e y) ∧
    ((e.bot.x.natAbs ≤ 2^50 ∧ e.top.x.natAbs ≤ 2^50 ∧
      e.bot.y.natAbs ≤ 2^50 ∧ e.top.y.natAbs ≤ 2^50) →
      ratAbs ((topXIEEE rn e y : Rat) - exactX e y) < 1) ∧
    ((e.bot.x.natAbs ≤ 2^50 ∧ e.top.x.natAbs ≤ 2^50) →
      ratAbs ((topXIEEE rn e y : Rat) - exactX e y) < 2) ∧
    ratAbs ((topXIEEE rn e y : Rat) - exactX e y) < 2561 := by
  have hdy_ne := rnz (Rat.intCast_pos.mpr (Int.sub_pos.mpr hnh))
  have hne : (e.bot.y == e.top.y) = false := beq_false_of_ne (Int.ne_of_gt hnh)
  have hexact : (y = e.bot.y ∨ y = e.top.y ∨ e.top.x = e.bot.x) →
      (topXIEEE rn e y : Rat) = exactX e y := by
    intro hc; unfold topXIEEE exactX; dsimp only
    rcases hc with rfl | rfl | hxeq
    · by_cases hx : e.top.x = e.bot.x
      · simp [hne, hx, Int.sub_self, r_zero_div, Rat.add_zero]
      · simp [hne, beq_false_of_ne hx, Int.sub_self, r_zero_div, Rat.add_zero]
    · simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
      rw [Rat.intCast_mul, Rat.mul_div_cancel hdy_ne, Rat.intCast_sub, r_add_sub_cancel]
    · rw [hxeq]
      by_cases hyt : y = e.top.y
      · simp [hyt, Int.sub_self, r_zero_div, Rat.add_zero]
      · simp [beq_false_of_ne hyt, Int.sub_self, r_zero_div, Rat.add_zero]
  have hzlt : ∀ B : Rat, 0 < B → (topXIEEE rn e y : Rat) = exactX e y →
      ratAbs ((topXIEEE rn e y : Rat) - exactX e y) < B := by
    intro B hB heq; rw [heq, Rat.sub_self]; unfold ratAbs; simp; exact hB
  have interior_split : ∀ {P : Prop},
      ((y = e.bot.y ∨ y = e.top.y ∨ e.top.x = e.bot.x) → P) →
      (e.top.y < y → y < e.bot.y → e.top.x ≠ e.bot.x → P) → P := by
    intro P h1 h2
    by_cases hc : y = e.bot.y ∨ y = e.top.y ∨ e.top.x = e.bot.x
    · exact h1 hc
    · exact h2 (i_lt_of_le_ne hy_lo (fun h => hc (Or.inr (Or.inl h.symm))))
               (i_lt_of_le_ne hy_hi (fun h => hc (Or.inl h))) (fun h => hc (Or.inr (Or.inr h)))
  refine ⟨hexact, fun h50 => ?_, fun h50x => ?_, ?_⟩
  · exact interior_split (fun hc => hzlt 1 (r_pos 1) (hexact hc))
      (fun hlo hhi hneX => topXIEEE_err_all50 rn hrn e y hlo hhi hneX h50)
  · exact interior_split (fun hc => hzlt 2 (r_pos 2) (hexact hc))
      (fun hlo hhi hneX =>
        topXIEEE_err_general rn hrn e y hbot htop hlo hhi hneX true (fun _ => h50x))
  · exact interior_split (fun hc => hzlt 2561 (r_pos 2561) (hexact hc))
      (fun hlo hhi hneX => topXIEEE_err_general rn hrn e y hbot htop hlo hhi hneX false
        (fun h => Bool.noConfusion h))
/-- Fast-path soundness corollary of `topXIEEE_error_bounds`. -/
public theorem exactXLess128WithGuard_sound
    (rn : Rat → Rat) (hrn : IsIEEE64Rounding rn)
    (a b : ActiveEdge) (y : Int) (guard : Int)
    (ha : ValidPoint a.bot ∧ ValidPoint a.top ∧ a.top.y ≤ y ∧ y ≤ a.bot.y ∧ a.top.y < a.bot.y)
    (hb : ValidPoint b.bot ∧ ValidPoint b.top ∧ b.top.y ≤ y ∧ y ≤ b.bot.y ∧ b.top.y < b.bot.y)
    (hcxA : a.currX = topXIEEE rn a y) (hcxB : b.currX = topXIEEE rn b y)
    (hguard :
      guard ≥ 5122 ∨
      (guard ≥ 3 ∧ a.bot.x.natAbs ≤ 2^50 ∧ a.top.x.natAbs ≤ 2^50 ∧
                   b.bot.x.natAbs ≤ 2^50 ∧ b.top.x.natAbs ≤ 2^50) ∨
      (guard ≥ 1 ∧ a.bot.x.natAbs ≤ 2^50 ∧ a.top.x.natAbs ≤ 2^50 ∧
                   a.bot.y.natAbs ≤ 2^50 ∧ a.top.y.natAbs ≤ 2^50 ∧
                   b.bot.x.natAbs ≤ 2^50 ∧ b.top.x.natAbs ≤ 2^50 ∧
                   b.bot.y.natAbs ≤ 2^50 ∧ b.top.y.natAbs ≤ 2^50)) :
    exactXLess128WithGuard guard a b y = true ↔ exactX a y < exactX b y := by
  have hba := topXIEEE_error_bounds rn hrn a y ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2
  have hbb := topXIEEE_error_bounds rn hrn b y hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2
  have add_lt_add : ∀ {x1 x2 B1 B2 : Rat}, x1 < B1 → x2 < B2 → x1 + x2 < B1 + B2 := by
    intro x1 x2 B1 B2 h1 h2; rw [Rat.lt_iff_sub_pos]
    rw [show (B1 + B2) - (x1 + x2) = (B1 - x1) + (B2 - x2) by
      rw [Rat.sub_eq_add_neg, Rat.neg_add, r_add_add_comm,
          ← Rat.sub_eq_add_neg, ← Rat.sub_eq_add_neg]]
    exact rat_lt_of_lt_of_le ((Rat.lt_iff_sub_pos _ _).mp h2)
      (r_le_add_l (Rat.le_of_lt ((Rat.lt_iff_sub_pos _ _).mp h1)))
  have hsum_err :
      ratAbs ((a.currX : Rat) - exactX a y) + ratAbs ((b.currX : Rat) - exactX b y) <
      (guard : Rat) + 1 := by
    rw [hcxA, hcxB]
    rcases hguard with hg | ⟨hg, hax1, hax2, hbx1, hbx2⟩ |
        ⟨hg, hax1, hax2, hay1, hay2, hbx1, hbx2, hby1, hby2⟩
    · exact rat_lt_of_lt_of_le (add_lt_add hba.2.2.2 hbb.2.2.2)
        (by rw [r_iadd 2561 2561 5122]; exact rtr (rat_intCast_le hg) (r_le_add_r (r_nn 1)))
    · exact rat_lt_of_lt_of_le (add_lt_add (hba.2.2.1 ⟨hax1, hax2⟩) (hbb.2.2.1 ⟨hbx1, hbx2⟩))
        (by rw [r_iadd 2 2 4, ← r_iadd 3 1 4]; exact radd (rat_intCast_le hg) Rat.le_refl)
    · exact rat_lt_of_lt_of_le
        (add_lt_add (hba.2.1 ⟨hax1, hax2, hay1, hay2⟩) (hbb.2.1 ⟨hbx1, hbx2, hby1, hby2⟩))
        (radd (rat_intCast_le hg) Rat.le_refl)
  let err := ((a.currX - b.currX : Int) : Rat) - (exactX a y - exactX b y)
  have hdiff_bound : ratAbs err < (guard : Rat) + 1 := by
    have herr_eq : err = ((a.currX : Rat) - exactX a y) + (-((b.currX : Rat) - exactX b y)) := by
      dsimp only [err]; rw [Rat.intCast_sub]
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
    have htr := ratAbs_add_le ((a.currX : Rat) - exactX a y) (-((b.currX : Rat) - exactX b y))
    rw [ratAbs_neg, ← herr_eq] at htr; exact rat_lt_of_le_of_lt htr hsum_err
  have h128 := (exactXLess128_exact_no_overflow a b y ha hb).2.2
  unfold exactXLess128WithGuard; dsimp only
  by_cases hlt : a.currX - b.currX < -guard
  · simp only [hlt, ↓reduceIte, true_iff]
    have hle : (guard : Rat) + 1 ≤ -((a.currX - b.currX : Int) : Rat) := by
      have h1 : guard + 1 ≤ -(a.currX - b.currX) := by
        have h0 := Int.neg_le_neg (Int.le_sub_one_of_lt hlt)
        rwa [Int.sub_eq_add_neg (a := -guard), Int.neg_add, Int.neg_neg, Int.neg_neg] at h0
      have h := rat_intCast_le h1; rwa [Rat.intCast_add, Rat.intCast_neg] at h
    exact Classical.byContradiction fun hnot => by
      have hge := (Rat.le_iff_sub_nonneg _ _).mp (Rat.not_lt.mp hnot)
      have hge_g1 : (guard : Rat) + 1 ≤ -err := by
        dsimp only [err]; rw [r_neg_sub, Rat.sub_eq_add_neg]; exact rtr hle (r_le_add_l hge)
      rw [← ratAbs_neg err] at hdiff_bound
      exact Rat.not_le.mpr hdiff_bound
        (rtr hge_g1 (ratAbs_le_iff.mp (Rat.le_refl (a := ratAbs (-err)))).2)
  · simp only [hlt, ↓reduceIte]
    by_cases hgt : a.currX - b.currX > guard
    · simp only [hgt, ↓reduceIte, Bool.false_eq_true, false_iff]; intro hltQ
      have hge : (guard : Rat) + 1 ≤ ((a.currX - b.currX : Int) : Rat) := by
        have h := rat_intCast_le (Int.lt_iff_add_one_le.mp hgt); rwa [Rat.intCast_add] at h
      have hneg_ge : 0 ≤ -(exactX a y - exactX b y) := by
        rw [r_neg_sub]; exact Rat.le_of_lt ((Rat.lt_iff_sub_pos _ _).mp hltQ)
      exact Rat.not_le.mpr hdiff_bound
        (rtr (rtr hge (by dsimp only [err]; rw [Rat.sub_eq_add_neg]; exact r_le_add_r hneg_ge))
          (ratAbs_le_iff.mp (Rat.le_refl (a := ratAbs err))).2)
    · simp only [hgt, ↓reduceIte]; exact h128
/-! ## 3. Unified Symmetric 0.35 128-Bit `CheckJoinLeft`/`CheckJoinRight` Soundness -/
private theorem i_bounds_of_natAbs_le {x : Int} {B : Nat} (h : x.natAbs ≤ B) :
    -(B : Int) ≤ x ∧ x ≤ (B : Int) := by
  have hB : (x.natAbs : Int) ≤ (B : Int) := Int.ofNat_le.mpr h
  by_cases hx : 0 ≤ x
  · rw [Int.natAbs_of_nonneg hx] at hB
    exact ⟨Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg B)) hx, hB⟩
  · have hle : x ≤ 0 := Int.le_of_lt (Int.not_le.mp hx)
    rw [Int.ofNat_natAbs_of_nonpos hle] at hB
    have hlo : -(B : Int) ≤ x := by have := Int.neg_le_neg hB; rwa [Int.neg_neg] at this
    exact ⟨hlo, Int.le_trans hle (Int.natCast_nonneg B)⟩
private theorem i_neg_sub_neg (u v : Int) : -u - -v = -(u - v) := by
  simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
private theorem r_ile (a b : Nat) (h : a ≤ b := by decide) : qN a ≤ qN b :=
  rat_intCast_le (Int.ofNat_le.mpr h)
private theorem r_qlt_i (a b c : Nat) (hb : 0 < b := by decide) (h : a < c * b := by decide) :
    qN a / qN b < qN c := by
  rw [Rat.lt_iff_sub_pos, ← r_div_one (qN c),
      r_div_sub_div (by decide) (rnz (r_pos b hb)), Rat.one_mul, Rat.mul_one,
      r_imul c b (c * b) rfl, r_isub (c * b) a (c * b - a) (Nat.le_of_lt h) rfl]
  exact r_qpos (c * b - a) b (Nat.sub_pos_of_lt h) hb
private theorem r_qsub (a b c d e f : Nat) (hb : 0 < b := by decide) (hd : 0 < d := by decide)
    (hf : 0 < f := by decide) (hle : c * b ≤ a * d := by decide)
    (h : (a * d - c * b) * f = e * (b * d) := by decide) :
    @OfNat.ofNat Rat a (@Rat.instOfNat a) / @OfNat.ofNat Rat b (@Rat.instOfNat b) -
    @OfNat.ofNat Rat c (@Rat.instOfNat c) / @OfNat.ofNat Rat d (@Rat.instOfNat d) =
    @OfNat.ofNat Rat e (@Rat.instOfNat e) / @OfNat.ofNat Rat f (@Rat.instOfNat f) := by
  rw [r_div_sub_div (rnz (r_pos b hb)) (rnz (r_pos d hd)), r_imul a d (a * d) rfl,
      r_imul c b (c * b) rfl, r_imul b d (b * d) rfl,
      r_isub (a * d) (c * b) (a * d - c * b) hle rfl]
  exact r_qeq _ _ e f (Nat.mul_pos hb hd) hf h
private theorem r_isub_q (a c d e f : Nat) (hd : 0 < d := by decide) (hf : 0 < f := by decide)
    (hle : c ≤ a * d := by decide) (h : (a * d - c) * f = e * d := by decide) :
    @OfNat.ofNat Rat a (@Rat.instOfNat a) -
    @OfNat.ofNat Rat c (@Rat.instOfNat c) / @OfNat.ofNat Rat d (@Rat.instOfNat d) =
    @OfNat.ofNat Rat e (@Rat.instOfNat e) / @OfNat.ofNat Rat f (@Rat.instOfNat f) := by
  rw [← r_div_one (@OfNat.ofNat Rat a (@Rat.instOfNat a))]
  exact r_qsub a 1 c d e f (by decide) hd hf (by simpa [Nat.mul_one] using hle)
    (by simpa [Nat.mul_one, Nat.one_mul] using h)
private theorem r_bernoulli_sub {x y : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    1 - (x + y) ≤ (1 - x) * (1 - y) := by
  rw [Rat.le_iff_sub_nonneg]
  have hid : (1 - x) * (1 - y) - (1 - (x + y)) = x * y := by
    rw [r_mul_sub, Rat.mul_one, r_sub_mul, Rat.one_mul]
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
    calc 1 + -x + (-y + x * y) + (-1 + (x + y))
        = (1 + -1) + (-x + x) + (-y + y) + x * y := by ac_rfl
      _ = x * y := by rw [r_add_neg, r_neg_add, r_neg_add, Rat.zero_add, Rat.zero_add, Rat.zero_add]
  rw [hid]; exact Rat.mul_nonneg hx hy
private theorem r_quad_expand (x y : Rat) : (1 + x) * (1 + y) = 1 + (x + y) + x * y := by
  rw [Rat.mul_add, Rat.mul_one, Rat.add_mul, Rat.one_mul, ← Rat.add_assoc, ← Rat.add_assoc]
private theorem rn_nonneg_bounds {rn : Rat → Rat} (hrn : IsIEEE64Rounding rn) {z : Rat}
    (hz0 : 0 ≤ z) (hzM : z ≤ f64MaxFinite) :
    (1 - f64Eps) * z - f64SubnormalHalfUlp ≤ rn z ∧
    rn z ≤ (1 + f64Eps) * z + f64SubnormalHalfUlp := by
  have herr := hrn.err_bound z (by rwa [ratAbs_of_nonneg hz0])
  rw [ratAbs_of_nonneg hz0] at herr; rcases ratAbs_le_iff.mp herr with ⟨hlo, hhi⟩
  constructor
  · rw [r_sub_mul, Rat.one_mul]; have h2 := (Rat.add_le_add_right (c := z)).mpr hlo
    rw [r_sub_add_cancel, Rat.add_comm (- _), ← Rat.sub_eq_add_neg z] at h2
    rwa [show z - f64Eps * z - f64SubnormalHalfUlp = z - (f64Eps * z + f64SubnormalHalfUlp) by
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc]]
  · rw [r_sub_le_iff] at hhi
    rwa [show (f64Eps * z + f64SubnormalHalfUlp) + z = (1 + f64Eps) * z + f64SubnormalHalfUlp by
      rw [Rat.add_comm _ z, ← Rat.add_assoc, Rat.add_mul, Rat.one_mul,
          Rat.add_comm z (f64Eps * z)]] at hhi
set_option exponentiation.threshold 1100 in
set_option exponentiation.threshold 1100 in
private theorem r_sq_ge_one_of_ne_zero {v : Int} (hv0 : v ≠ 0) :
    (1 : Rat) ≤ (v : Rat) * (v : Rat) := by
  have h1 := (r_int_abs_pos hv0).2
  rw [show (v : Rat) * (v : Rat) = ratAbs (v : Rat) * ratAbs (v : Rat) by
    rw [← ratAbs_mul, ratAbs_of_nonneg (rat_sq_nonneg _)]]
  have hm := mlr h1 (ratAbs_nonneg (v : Rat)); rw [Rat.one_mul] at hm; exact rtr h1 hm
private theorem f64_sq_upper_bound (rn : Rat → Rat) (hrn : IsIEEE64Rounding rn)
    (v : Int) (hv : v.natAbs ≤ 2^62) :
    fmul64 rn (rn (v : Rat)) (rn (v : Rat)) ≤
      (1 + 4 * (f64Eps + f64SubnormalHalfUlp)) * ((v : Rat) * (v : Rat)) +
        f64SubnormalHalfUlp := by
  rcases f64_const_facts with ⟨hu_pos, hη_pos, _, _, _, _⟩
  rcases f64_u'_facts with ⟨_, hu'_sm, _⟩
  let u := f64Eps; let η := f64SubnormalHalfUlp; let u' := u + η
  have hu'0 : 0 ≤ u' := r_nonneg_add (Rat.le_of_lt hu_pos) (Rat.le_of_lt hη_pos)
  have h1pu'0 : 0 ≤ 1 + u' := r_nonneg_add (r_nn 1) hu'0
  by_cases hv0 : v = 0
  · subst hv0; unfold fmul64
    rw [Rat.intCast_zero, hrn.zero_eq, Rat.mul_zero, hrn.zero_eq, Rat.mul_zero, Rat.zero_add]
    exact Rat.le_of_lt hη_pos
  · have hvf_le := (rn_rel_abs_bounds (f64_int_rel_err rn hrn hv0 hv)).2
    have hsq_le : rn (v : Rat) * rn (v : Rat) ≤ (1 + u') * (1 + u') * ((v : Rat) * (v : Rat)) := by
      rw [show rn (v : Rat) * rn (v : Rat) = ratAbs (rn (v : Rat)) * ratAbs (rn (v : Rat)) by
            rw [← ratAbs_mul, ratAbs_of_nonneg (rat_sq_nonneg _)],
          show (v : Rat) * (v : Rat) = ratAbs (v : Rat) * ratAbs (v : Rat) by
            rw [← ratAbs_mul, ratAbs_of_nonneg (rat_sq_nonneg _)],
          r_mul_mul_comm (1 + u') (1 + u')]
      exact rtr (mlr hvf_le (ratAbs_nonneg _))
        (mll hvf_le (Rat.mul_nonneg h1pu'0 (ratAbs_nonneg _)))
    have hhalf : u' ≤ (1 : Rat) / 2 := rtr hu'_sm (r_qle 1 500000 1 2)
    have h1pu'_le2 : 1 + u' ≤ 2 := rtr (radd Rat.le_refl hhalf)
      (by rw [r_iadd_q 1 1 2 3 2]; exact r_qle_i 3 2 2)
    have hsq_max : rn (v : Rat) * rn (v : Rat) ≤ f64MaxFinite := by
      have hm := Nat.mul_le_mul hv hv
      rw [← Int.natAbs_mul, show (2^62 : Nat) * 2^62 = 2^124 from by decide] at hm
      have hv2 := rat_intCast_le (i_bounds_of_natAbs_le hm).2
      rw [Rat.intCast_mul, Rat.intCast_natCast] at hv2
      have h4v := rtr (mlr (r_mul_le4 h1pu'0 h1pu'_le2 h1pu'_le2) (rat_sq_nonneg _))
        (mll hv2 (r_nn 4))
      rw [show (4 : Rat) = ((2^2 : Nat) : Rat) by decide, ← rat_pow2_mul 2 124] at h4v
      exact rtr hsq_le (rtr h4v (f64_max_ge_pow2 126 (by decide)))
    have h1 := (rn_nonneg_bounds hrn (rat_sq_nonneg (rn (v : Rat))) hsq_max).2
    have h1pu_le : 1 + u ≤ 1 + u' := radd Rat.le_refl (r_le_add_r (Rat.le_of_lt hη_pos))
    have hcoeff : (1 + u) * ((1 + u') * (1 + u')) ≤ 1 + 4 * u' := by
      have hq1 : (1 + u') * (1 + u') ≤ 1 + ((5 : Rat) / 2) * u' := by
        rw [r_quad_expand, r_x_add_x u', Rat.add_assoc (1 : Rat)]
        refine radd Rat.le_refl ?_
        rw [← r_ax_add_bx 2 (1 / 2) (5 / 2) u' (r_iadd_q 2 1 2 5 2)]
        exact radd Rat.le_refl (mlr hhalf hu'0)
      have h52_sm : ((5 : Rat) / 2) * u' ≤ (1 : Rat) / 2 := rtr (mll hu'_sm (r_qnn 5 2))
        (by rw [r_qmul 5 2 1 500000 5 1000000]; exact r_qle 5 1000000 1 2)
      have hq2 : (1 + u') * (1 + ((5 : Rat) / 2) * u') ≤ 1 + 4 * u' := by
        rw [r_quad_expand, r_x_add_bx (5 / 2) (7 / 2) u' (r_iadd_q 1 5 2 7 2),
            Rat.add_assoc (1 : Rat)]
        refine radd Rat.le_refl ?_
        rw [← r_ax_add_bx (7 / 2) (1 / 2) 4 u' (r_qadd_i 7 2 1 2 4), Rat.mul_comm u']
        exact radd Rat.le_refl (mlr h52_sm hu'0)
      exact rtr (mlr h1pu_le (Rat.mul_nonneg h1pu'0 h1pu'0)) (rtr (mll hq1 h1pu'0) hq2)
    have hm1 := mll hsq_le (r_nonneg_add (r_nn 1) (Rat.le_of_lt hu_pos))
    have hm2 := mlr hcoeff (rat_sq_nonneg (v : Rat))
    exact rtr h1 (radd (rtr hm1 (by rw [← Rat.mul_assoc]; exact hm2)) Rat.le_refl)
private theorem f64_sq_lower_bound (rn : Rat → Rat) (hrn : IsIEEE64Rounding rn)
    (v : Int) (hv0 : v ≠ 0) (hv : v.natAbs ≤ 2^126) :
    (1 - 4 * (f64Eps + f64SubnormalHalfUlp)) * ((v : Rat) * (v : Rat)) ≤
      fmul64 rn (rn (v : Rat)) (rn (v : Rat)) ∧
    fmul64 rn (rn (v : Rat)) (rn (v : Rat)) ≤ 2 * ((2^254 : Nat) : Rat) := by
  rcases f64_const_facts with ⟨hu_pos, hη_pos, _, _, hu_sm, _⟩
  rcases f64_u'_facts with ⟨_, hu'_sm, _⟩
  let u := f64Eps; let η := f64SubnormalHalfUlp; let u' := u + η
  have hu'0 : 0 ≤ u' := r_nonneg_add (Rat.le_of_lt hu_pos) (Rat.le_of_lt hη_pos)
  have h01 : u' ≤ 1 := rtr hu'_sm (r_qle_i 1 500000 1)
  have h1mu'_pos : 0 < 1 - u' :=
    (Rat.lt_iff_sub_pos u' 1).mp (rat_lt_of_le_of_lt hu'_sm (r_qlt_i 1 500000 1))
  have hv_err : ratAbs (rn (v : Rat) - (v : Rat)) ≤ u' * ratAbs (v : Rat) := by
    have h1 := hrn.err_bound (v : Rat)
      (by rw [ratAbs_intCast]; exact rtr (rat_natCast_le hv) (f64_max_ge_pow2 126 (by decide)))
    have h2 := mll (r_int_abs_pos hv0).2 (Rat.le_of_lt hη_pos)
    rw [Rat.mul_one] at h2; dsimp only [u']; rw [Rat.add_mul]; exact rtr h1 (radd Rat.le_refl h2)
  rcases rn_rel_abs_bounds hv_err with ⟨hvf_ge, hvf_le⟩
  have hsq1 : ratAbs (rn (v : Rat)) * ratAbs (rn (v : Rat)) = rn (v : Rat) * rn (v : Rat) := by
    rw [← ratAbs_mul]; exact ratAbs_of_nonneg (rat_sq_nonneg _)
  have hsq2 : ratAbs (v : Rat) * ratAbs (v : Rat) = (v : Rat) * (v : Rat) := by
    rw [← ratAbs_mul]; exact ratAbs_of_nonneg (rat_sq_nonneg _)
  have hcr2_ge : (1 - u') * (1 - u') * ((v : Rat) * (v : Rat)) ≤ rn (v : Rat) * rn (v : Rat) := by
    rw [← hsq1, ← hsq2, r_mul_mul_comm (1 - u') (1 - u')]
    exact rtr (mll hvf_ge (Rat.mul_nonneg (Rat.le_of_lt h1mu'_pos) (ratAbs_nonneg _)))
              (mlr hvf_ge (ratAbs_nonneg _))
  have hcr2_le254 : rn (v : Rat) * rn (v : Rat) ≤ ((2^254 : Nat) : Rat) := by
    rw [← hsq1]
    have h1u : 1 + u' ≤ 2 := rtr (radd Rat.le_refl h01) (r_le_of_eq (r_iadd 1 1 2))
    have hcd1 := rtr hvf_le (rtr (mlr h1u (ratAbs_nonneg _))
      (mll (by rw [ratAbs_intCast]; exact rat_natCast_le hv) (r_nn 2)))
    have hm := rtr (mlr hcd1 (ratAbs_nonneg _))
      (mll hcd1 (Rat.mul_nonneg (r_nn 2) (Rat.le_of_lt (rat_pow2_pos 126))))
    rwa [show (2 * ((2^126 : Nat) : Rat)) * (2 * ((2^126 : Nat) : Rat)) = ((2^254 : Nat) : Rat) by
      rw [show (2 : Rat) = ((2^1 : Nat) : Rat) by decide,
          ← rat_pow2_mul 1 126, ← rat_pow2_mul 127 127]] at hm
  rcases rn_nonneg_bounds hrn (rat_sq_nonneg (rn (v : Rat)))
    (rtr hcr2_le254 (f64_max_ge_pow2 254 (by decide))) with ⟨hlo, hhi⟩
  constructor
  · have h1mu_nn : 0 ≤ 1 - u := (Rat.le_iff_sub_nonneg u 1).mp (rtr hu_sm (r_qle_i 1 1000000 1))
    have hstep := mll hcr2_ge h1mu_nn; rw [← Rat.mul_assoc] at hstep
    have hbern1 : 1 - 2 * u' ≤ (1 - u') * (1 - u') := by
      have hb := r_bernoulli_sub hu'0 hu'0; rwa [r_x_add_x] at hb
    have hbern2 : 1 - 3 * u' ≤ (1 - u) * ((1 - u') * (1 - u')) := by
      have hb := r_bernoulli_sub (Rat.le_of_lt hu_pos) (Rat.mul_nonneg (r_nn 2) hu'0)
      have h1m : 1 - 3 * u' ≤ 1 - (u + 2 * u') := by
        rw [Rat.le_iff_sub_nonneg, ← r_x_add_bx 2 3 u' (r_iadd 1 2 3)]
        have heq : (1 - (u + 2 * u')) - (1 - (u' + 2 * u')) = η := by
          dsimp only [u']; simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
          calc _ = (1 + -1) + (-u + u) + (-(2 * (u + η)) + 2 * (u + η)) + η := by ac_rfl
            _ = η := by
              rw [r_add_neg, r_neg_add, r_neg_add, Rat.zero_add, Rat.zero_add, Rat.zero_add]
        rw [heq]; exact Rat.le_of_lt hη_pos
      exact rtr h1m (rtr hb (mll hbern1 h1mu_nn))
    have hmul_c := mlr hbern2 (rat_sq_nonneg (v : Rat))
    have hη_le : η ≤ u' * ((v : Rat) * (v : Rat)) := by
      have h2 := mll (r_sq_ge_one_of_ne_zero hv0) hu'0; rw [Rat.mul_one] at h2
      exact rtr (r_le_add_l (Rat.le_of_lt hu_pos)) h2
    refine rtr ?_ hlo; rw [r_le_sub_iff]
    have hid : (1 - 4 * u') * ((v : Rat) * (v : Rat)) + u' * ((v : Rat) * (v : Rat)) =
        (1 - 3 * u') * ((v : Rat) * (v : Rat)) := by
      rw [← Rat.add_mul]; congr 1; rw [← r_x_add_bx 3 4 u' (r_iadd 1 3 4)]
      simp only [Rat.sub_eq_add_neg, Rat.neg_add]
      calc _ = 1 + -(3 * u') + (-u' + u') := by ac_rfl
        _ = 1 + -(3 * u') := by rw [r_neg_add, Rat.add_zero]
    exact rtr (radd Rat.le_refl hη_le) (hid ▸ rtr hmul_c hstep)
  · have hu1 : 1 + u ≤ (3 : Rat) / 2 := rtr (radd Rat.le_refl hu_sm)
      (by rw [r_iadd_q 1 1 1000000 1000001 1000000]; exact r_qle 1000001 1000000 3 2)
    have hη1 : η ≤ 1 := rtr (r_le_add_l (Rat.le_of_lt hu_pos)) h01
    have hm := rtr (mlr hu1 (rat_sq_nonneg _)) (mll hcr2_le254 (r_qnn 3 2))
    have h1le : (1 : Rat) ≤ (1 : Rat) / 2 * ((2^254 : Nat) : Rat) := by
      rw [rat_pow2_mul 1 253, show ((2^1 : Nat) : Rat) = 2 by decide, Rat.div_def,
          Rat.one_mul, ← Rat.mul_assoc, Rat.inv_mul_cancel _ (by decide), Rat.one_mul]
      exact rat_pow2_le (a := 0) (b := 253) (by decide)
    have ha := radd (Rat.le_refl (a := (3 : Rat) / 2 * ((2^254 : Nat) : Rat))) h1le
    rw [r_ax_add_bx (3 / 2) (1 / 2) 2 _ (r_qadd_i 3 2 1 2 2)] at ha
    exact rtr hhi (rtr (radd hm hη1) ha)
/-! ## 2. Unified Symmetric 0.35 128-Bit `CheckJoinLeft`/`CheckJoinRight` Soundness -/
/-- Convex-combination monotonicity of squared perpendicular distance along `[pt, adjTop]`. -/
public theorem perpDistSqQ_lerp_le (pt adjBot adjTop : PointQ) (t τSq : Rat)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hpt : perpDistSqQ pt adjBot adjTop ≤ τSq) :
    perpDistSqQ (engLerpPtQ pt adjTop t) adjBot adjTop =
      (1 - t) * (1 - t) * perpDistSqQ pt adjBot adjTop ∧
    perpDistSqQ (engLerpPtQ pt adjTop t) adjBot adjTop ≤ τSq := by
  have hnn : 0 ≤ perpDistSqQ pt adjBot adjTop := by
    unfold perpDistSqQ; rw [Rat.div_def]
    exact Rat.mul_nonneg (rat_sq_nonneg _)
      (rat_inv_nonneg_of_nonneg (r_nonneg_add (rat_sq_nonneg _) (rat_sq_nonneg _)))
  have hlerp_coord : ∀ p a b : Rat, ((1 - t) * p + t * b) - a =
      (1 - t) * (p - a) + t * (b - a) := fun p a b => by
    conv => lhs; arg 2; rw [show a = (1 - t) * a + t * a by
      rw [r_sub_mul, Rat.one_mul, r_sub_add_cancel]]
    rw [r_mul_sub, r_mul_sub, Rat.sub_eq_add_neg, Rat.neg_add, r_add_add_comm,
        ← Rat.sub_eq_add_neg, ← Rat.sub_eq_add_neg]
  have hcross : crossQ adjBot adjTop (engLerpPtQ pt adjTop t) =
      (1 - t) * crossQ adjBot adjTop pt := by
    unfold crossQ engLerpPtQ; dsimp only
    rw [hlerp_coord pt.y adjBot.y adjTop.y, hlerp_coord pt.x adjBot.x adjTop.x,
        Rat.mul_add, Rat.mul_add,
        show (adjTop.y - adjBot.y) * (t * (adjTop.x - adjBot.x)) =
             (adjTop.x - adjBot.x) * (t * (adjTop.y - adjBot.y)) by
          rw [r_mul_left_comm, Rat.mul_comm (adjTop.y - adjBot.y), r_mul_left_comm],
        r_add_sub_add_right,
        r_mul_sub (1 - t) ((adjTop.x - adjBot.x) * (pt.y - adjBot.y)),
        r_mul_left_comm (1 - t), r_mul_left_comm (1 - t)]
  have hscale : perpDistSqQ (engLerpPtQ pt adjTop t) adjBot adjTop =
      (1 - t) * (1 - t) * perpDistSqQ pt adjBot adjTop := by
    unfold perpDistSqQ; rw [hcross, Rat.div_def, Rat.div_def, r_mul_mul_comm (1 - t), Rat.mul_assoc]
  have hle_pt : perpDistSqQ (engLerpPtQ pt adjTop t) adjBot adjTop ≤
      perpDistSqQ pt adjBot adjTop := by
    rw [hscale, Rat.le_iff_sub_nonneg]
    have hfac : perpDistSqQ pt adjBot adjTop -
        (1 - t) * (1 - t) * perpDistSqQ pt adjBot adjTop =
        (t * (2 - t)) * perpDistSqQ pt adjBot adjTop := by
      conv => lhs; arg 1; rw [← Rat.one_mul (perpDistSqQ pt adjBot adjTop)]
      rw [← r_sub_mul]; congr 1
      rw [r_mul_sub (1 - t), Rat.mul_one, r_sub_mul 1 t t, Rat.one_mul,
          r_mul_sub t 2 t, Rat.mul_comm t 2, ← r_x_add_x t]
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
      rw [← Rat.add_assoc 1 (-1 + t), ← Rat.add_assoc 1 (-1) t, r_add_neg, Rat.zero_add,
          ← Rat.add_assoc]
    rw [hfac]
    exact Rat.mul_nonneg
      (Rat.mul_nonneg ht0 ((Rat.le_iff_sub_nonneg t 2).mp (rtr ht1 (r_ile 1 2)))) hnn
  exact ⟨hscale, rtr hle_pt hpt⟩
private theorem r_crossQ_sq_eq (pt line1 line2 : Point64)
    (hp : ValidPoint pt) (h1 : ValidPoint line1) (h2 : ValidPoint line2) :
    ((cross128Parts pt line1 line2).toInt : Rat) * ((cross128Parts pt line1 line2).toInt : Rat) =
      crossQ line1.toPointQ line2.toPointQ pt.toPointQ *
      crossQ line1.toPointQ line2.toPointQ pt.toPointQ := by
  unfold crossQ Point64.toPointQ; dsimp only; rw [(cross128Parts_exact pt line1 line2 hp h1 h2).1]
  have hneg : (((pt.x - line1.x) * (line2.y - line1.y) -
      (line2.x - line1.x) * (pt.y - line1.y) : Int) : Rat) =
      -(((line2.x : Rat) - (line1.x : Rat)) * ((pt.y : Rat) - (line1.y : Rat)) -
        ((line2.y : Rat) - (line1.y : Rat)) * ((pt.x : Rat) - (line1.x : Rat))) := by
    simp only [Rat.intCast_sub, Rat.intCast_mul]; rw [r_neg_sub, Rat.mul_comm ((pt.x : Rat) - _)]
  rw [hneg, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
private theorem perpDistSq128F64_bound (rn : Rat → Rat) (hrn : IsIEEE64Rounding rn)
    (pt line1 line2 : Point64) (hp : ValidPoint pt) (h1 : ValidPoint line1) (h2 : ValidPoint line2)
    (hnh : line2.y ≠ line1.y) (hle : perpDistSq128F64 rn pt line1 line2 ≤ (35 : Rat) / 100) :
    perpDistSqQ pt.toPointQ line1.toPointQ line2.toPointQ ≤
      (35 : Rat) / 100 + (1 : Rat) / ((2^48 : Nat) : Rat) := by
  have hcr_abs := (cross128Parts_exact pt line1 line2 hp h1 h2).2
  let c := line2.x - line1.x; let d := line2.y - line1.y
  let cr := (cross128Parts pt line1 line2).toInt
  let S := (c : Rat) * (c : Rat) + (d : Rat) * (d : Rat)
  have hd_ne : d ≠ 0 := fun h => hnh (Int.eq_of_sub_eq_zero h)
  unfold perpDistSq128F64 at hle; dsimp only at hle
  change (if (c == 0 && d == 0) = true then 0 else _) ≤ (35 : Rat) / 100 at hle
  simp only [show (c == 0 && d == 0) = false by simp [beq_false_of_ne hd_ne],
    Bool.false_eq_true, ↓reduceIte] at hle
  rw [show perpDistSqQ pt.toPointQ line1.toPointQ line2.toPointQ = ((cr : Rat) * (cr : Rat)) / S by
    unfold perpDistSqQ; dsimp only [cr, S]; rw [← r_crossQ_sq_eq pt line1 line2 hp h1 h2]
    unfold Point64.toPointQ; dsimp only [c, d]; simp only [Rat.intCast_sub]]
  have h35_nn : (0 : Rat) ≤ (35 : Rat) / 100 := r_qnn 35 100
  by_cases hcr0 : cr = 0
  · rw [hcr0, Rat.intCast_zero, Rat.mul_zero, r_zero_div]
    exact r_nonneg_add h35_nn
      (by rw [Rat.div_def, Rat.one_mul]; exact Rat.le_of_lt (Rat.inv_pos.mpr (rat_pow2_pos 48)))
  · rcases f64_const_facts with ⟨hu_pos, hη_pos, hmax_big, hη_u, hu_sm, _⟩
    rcases f64_u'_facts with ⟨hη_le_u, hu'_sm, _⟩
    let u := f64Eps; let η := f64SubnormalHalfUlp; let u' := u + η
    have hu'0 : 0 ≤ u' := r_nonneg_add (Rat.le_of_lt hu_pos) (Rat.le_of_lt hη_pos)
    have hd_sq_ge1 := r_sq_ge_one_of_ne_zero hd_ne
    have hcd_nn : 0 ≤ S := r_nonneg_add (rat_sq_nonneg _) (rat_sq_nonneg _)
    have hcd_ge1 : (1 : Rat) ≤ S := rtr hd_sq_ge1 (r_le_add_l (rat_sq_nonneg (c : Rat)))
    have h12_nn : (0 : Rat) ≤ (1 : Rat) / 2 := r_qnn 1 2
    have hc_b : c.natAbs ≤ 2^62 := validCoord_diff_natAbs h2.1 h1.1
    have hd_b : d.natAbs ≤ 2^62 := validCoord_diff_natAbs h2.2 h1.2
    rcases f64_sq_lower_bound rn hrn cr hcr0 (Nat.le_trans hcr_abs (by decide)) with
      ⟨hnumF_ge, hnumF_ub⟩
    have hc2_ub := f64_sq_upper_bound rn hrn c hc_b; have hd2_ub := f64_sq_upper_bound rn hrn d hd_b
    have hd2_ge := (f64_sq_lower_bound rn hrn d hd_ne (Nat.le_trans hd_b (by decide))).1
    let c2F := fmul64 rn (rn (c : Rat)) (rn (c : Rat))
    let d2F := fmul64 rn (rn (d : Rat)) (rn (d : Rat))
    let cdSq := fadd64 rn c2F d2F; let numF := fmul64 rn (rn (cr : Rat)) (rn (cr : Rat))
    have hc2_nn : 0 ≤ c2F := by
      have h := hrn.mono 0 _ (rat_sq_nonneg (rn (c : Rat))); rwa [hrn.zero_eq] at h
    have h1m4_ge_half : (1 : Rat) / 2 ≤ 1 - 4 * u' := by
      rw [r_le_sub_iff]; refine rtr (radd Rat.le_refl (mll hu'_sm (r_nn 4))) ?_
      rw [← r_div_one (4 : Rat), r_qmul 4 1 1 500000 4 500000, r_qadd 1 2 4 500000 250004 500000]
      exact r_qle_i 250004 500000 1
    have hsum_ge_half : (1 : Rat) / 2 ≤ c2F + d2F := by
      have h2 := mll hd_sq_ge1 (rtr h12_nn h1m4_ge_half); rw [Rat.mul_one] at h2
      exact rtr h1m4_ge_half (rtr (rtr h2 hd2_ge) (r_le_add_l hc2_nn))
    have hsum_ub : c2F + d2F ≤ (1 + 6 * u') * S := by
      have hsum := radd hc2_ub hd2_ub; have hη_le : η ≤ u' := r_le_add_l (Rat.le_of_lt hu_pos)
      have h2 : η + η ≤ 2 * u' := by have ha := radd hη_le hη_le; rwa [r_x_add_x u'] at ha
      have hm := mll hcd_ge1 (Rat.mul_nonneg (r_nn 2) hu'0); rw [Rat.mul_one] at hm
      have hrearr : ((1 + 4 * u') * ((c : Rat) * (c : Rat)) + η) +
          ((1 + 4 * u') * ((d : Rat) * (d : Rat)) + η) = (1 + 4 * u') * S + (η + η) := by
        rw [r_add_add_comm, ← Rat.mul_add (1 + 4 * u')]
      have hcomb := rtr (hrearr ▸ hsum) (radd Rat.le_refl (rtr h2 hm))
      rwa [← Rat.add_mul (1 + 4 * u'), Rat.add_assoc, r_ax_add_bx 4 2 6 u' (r_iadd 4 2 6)] at hcomb
    have h6u'_half : 6 * u' ≤ (1 : Rat) / 2 := rtr (mll hu'_sm (r_nn 6))
      (by rw [← r_div_one (6 : Rat), r_qmul 6 1 1 500000 6 500000]; exact r_qle 6 500000 1 2)
    have hsum_max : c2F + d2F ≤ f64MaxFinite := by
      have h16 : 1 + 6 * u' ≤ 2 := rtr (radd Rat.le_refl h6u'_half)
        (by rw [r_iadd_q 1 1 2 3 2]; exact r_qle_i 3 2 2)
      have hc2 : (c * c).natAbs ≤ 2^62 * 2^62 := by
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul hc_b hc_b
      have hd2 : (d * d).natAbs ≤ 2^62 * 2^62 := by
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul hd_b hd_b
      have hcd_nat := Nat.le_trans (Int.natAbs_add_le _ _)
        (Nat.le_trans (Nat.add_le_add hc2 hd2) (by decide : 2^62 * 2^62 + 2^62 * 2^62 ≤ 2^126))
      have hcd_le : S ≤ ((2^126 : Nat) : Rat) := by
        have h := rat_intCast_le (i_bounds_of_natAbs_le hcd_nat).2
        rwa [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_natCast] at h
      have hm := rtr (mlr h16 hcd_nn) (mll hcd_le (r_nn 2))
      rw [show (2 : Rat) = ((2^1 : Nat) : Rat) by decide, ← rat_pow2_mul 1 126] at hm
      exact rtr hsum_ub (rtr hm (f64_max_ge_pow2 127 (by decide)))
    have hcdSq_ub : cdSq ≤ (1 + 8 * u') * S := by
      have h1 := (rn_nonneg_bounds hrn (rtr h12_nn hsum_ge_half) hsum_max).2
      have h2 := mll hsum_ub (r_nonneg_add (r_nn 1) (Rat.le_of_lt hu_pos))
      have hη_mul := mll hcd_ge1 (Rat.le_of_lt hη_pos); rw [Rat.mul_one] at hη_mul
      have hstep := rtr h1 (radd h2 hη_mul); rw [← Rat.mul_assoc, ← Rat.add_mul] at hstep
      have hcoeff : (1 + u) * (1 + 6 * u') + η ≤ 1 + 8 * u' := by
        have h1pu_le : 1 + u ≤ 1 + u' := radd Rat.le_refl (r_le_add_r (Rat.le_of_lt hη_pos))
        have h16_nn : 0 ≤ 1 + 6 * u' := r_nonneg_add (r_nn 1) (Rat.mul_nonneg (r_nn 6) hu'0)
        have hq : (1 + u') * (1 + 6 * u') ≤ 1 + ((15 : Rat) / 2) * u' := by
          rw [r_quad_expand, r_x_add_bx 6 7 u' (r_iadd 1 6 7), Rat.add_assoc (1 : Rat)]
          refine radd Rat.le_refl ?_
          rw [← r_ax_add_bx 7 (1 / 2) (15 / 2) u' (r_iadd_q 7 1 2 15 2), Rat.mul_comm u']
          exact radd Rat.le_refl (mlr h6u'_half hu'0)
        have hη_half : η ≤ ((1 : Rat) / 2) * u' := rtr hη_u (rtr
          (mlr (r_qle 1 1000000 1 2) (Rat.le_of_lt hu_pos))
          (mll (r_le_add_r (Rat.le_of_lt hη_pos)) h12_nn))
        have hsum_c := radd (rtr (mlr h1pu_le h16_nn) hq) hη_half
        rwa [Rat.add_assoc, r_ax_add_bx (15 / 2) (1 / 2) 8 u' (r_qadd_i 15 2 1 2 8)] at hsum_c
      exact rtr hstep (mlr hcoeff hcd_nn)
    have h14_pos : (0 : Rat) < (1 : Rat) / 4 := r_qpos 1 4
    have hcdSq_pos : (1 : Rat) / 4 ≤ cdSq := by
      have hmono := hrn.mono ((1 : Rat) / 2) (c2F + d2F) hsum_ge_half
      have hlo := (rn_nonneg_bounds hrn h12_nn
        (rtr (r_qle_i 1 2 1) (f64_max_ge_pow2 0 (by decide)))).1
      have h1mu : (7 : Rat) / 8 ≤ 1 - u := by
        rw [r_le_sub_iff]; refine rtr (radd Rat.le_refl hu_sm) ?_
        rw [r_qadd 7 8 1 1000000 7000008 8000000]; exact r_qle_i 7000008 8000000 1
      have h14 : (1 : Rat) / 4 ≤ (1 - u) * ((1 : Rat) / 2) - η := by
        rw [r_le_sub_iff]; have hη_sm := rtr (r_le_add_l (Rat.le_of_lt hu_pos)) hu'_sm
        refine rtr (radd Rat.le_refl hη_sm) (rtr ?_ (mlr h1mu h12_nn))
        rw [r_qadd 1 4 1 500000 125001 500000, r_qmul 7 8 1 2 7 16]; exact r_qle 125001 500000 7 16
      exact rtr h14 (rtr hlo hmono)
    have hcdSq_gt0 : 0 < cdSq := rat_lt_of_lt_of_le h14_pos hcdSq_pos
    have hnumF_nn : 0 ≤ numF := by
      have h := hrn.mono 0 _ (rat_sq_nonneg (rn (cr : Rat))); rwa [hrn.zero_eq] at h
    have hdiv_nn : 0 ≤ numF / cdSq := by
      rw [Rat.div_def]; exact Rat.mul_nonneg hnumF_nn (Rat.le_of_lt (Rat.inv_pos.mpr hcdSq_gt0))
    have hdiv_max : numF / cdSq ≤ f64MaxFinite := by
      rw [Rat.div_def]
      have hinv4 : cdSq⁻¹ ≤ 4 := by
        have h := rat_inv_le_inv h14_pos hcdSq_pos
        rwa [show ((1 : Rat) / 4)⁻¹ = 4 from r_inv_div_one 4 (by decide)] at h
      have hm := rtr (mlr hnumF_ub (Rat.le_of_lt (Rat.inv_pos.mpr hcdSq_gt0)))
        (mll hinv4 (Rat.mul_nonneg (r_nn 2) (Rat.le_of_lt (rat_pow2_pos 254))))
      rw [Rat.mul_comm (2 : Rat), Rat.mul_assoc, r_imul 2 4 8] at hm
      exact rtr hm (rtr (rtr (mlr (rat_pow2_le (by decide)) (r_nn 8))
        (mll (by decide : (8 : Rat) ≤ ((2^4 : Nat) : Rat)) (Rat.le_of_lt (rat_pow2_pos 256))))
        hmax_big)
    have hquot_le : (1 - u) * (numF / cdSq) ≤ (35 : Rat) / 100 + η :=
      r_sub_le_iff.mp (rtr (rn_nonneg_bounds hrn hdiv_nn hdiv_max).1 hle)
    have h1mu_pos : 0 < 1 - u :=
      (Rat.lt_iff_sub_pos u 1).mp (rat_lt_of_le_of_lt hu_sm (r_qlt_i 1 1000000 1))
    have h1m4_pos : 0 < 1 - 4 * u' := rat_lt_of_lt_of_le (r_qpos 1 2) h1m4_ge_half
    have hcd_pos : 0 < S := rat_lt_of_lt_of_le (r_pos 1) hcd_ge1
    have hden_pos : 0 < (1 - u) * (1 - 4 * u') := Rat.mul_pos h1mu_pos h1m4_pos
    have hmul_cd : (1 - u) * numF ≤ ((35 : Rat) / 100 + η) * cdSq := by
      have hm := mlr hquot_le (Rat.le_of_lt hcdSq_gt0)
      rwa [Rat.mul_assoc, Rat.div_mul_cancel (rnz hcdSq_gt0)] at hm
    have hcomb := rtr (mll hnumF_ge (Rat.le_of_lt h1mu_pos))
      (rtr hmul_cd (mll hcdSq_ub (r_nonneg_add h35_nn (Rat.le_of_lt hη_pos))))
    have hfrac_le : ((cr : Rat) * (cr : Rat)) / S ≤
        (((35 : Rat) / 100 + η) * (1 + 8 * u')) / ((1 - u) * (1 - 4 * u')) := by
      have hne_cd := rnz hcd_pos; have hne_den := rnz hden_pos
      have hm := mlr hcomb (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos hden_pos hcd_pos)))
      have hL : (1 - u) * ((1 - 4 * u') * ((cr : Rat) * (cr : Rat))) *
          ((1 - u) * (1 - 4 * u') * S)⁻¹ = ((cr : Rat) * (cr : Rat)) / S := by
        rw [r_mul_inv hne_den hne_cd, ← Rat.mul_assoc (1 - u),
            r_mul_mul_comm ((1 - u) * (1 - 4 * u')), Rat.mul_inv_cancel _ hne_den,
            Rat.one_mul, ← Rat.div_def]
      have hR : ((35 : Rat) / 100 + η) * ((1 + 8 * u') * S) * ((1 - u) * (1 - 4 * u') * S)⁻¹ =
          (((35 : Rat) / 100 + η) * (1 + 8 * u')) / ((1 - u) * (1 - 4 * u')) := by
        rw [r_mul_inv hne_den hne_cd, ← Rat.mul_assoc ((35 : Rat) / 100 + η),
            r_mul_mul_comm (((35 : Rat) / 100 + η) * (1 + 8 * u')),
            Rat.mul_inv_cancel _ hne_cd, Rat.mul_one, ← Rat.div_def]
      rwa [hL, hR] at hm
    have h16_le : 16 * u' ≤ (1 : Rat) / ((2^48 : Nat) : Rat) := by
      have hm := mll (radd (Rat.le_refl (a := u)) hη_le_u) (r_nn 16)
      have heq : (16 : Rat) * (u + u) = (1 : Rat) / ((2^48 : Nat) : Rat) := by
        have hne48 := rnz (rat_pow2_pos 48)
        rw [r_x_add_x u, ← Rat.mul_assoc, r_imul 16 2 32]; dsimp only [u]; unfold f64Eps
        rw [rat_pow2_mul 5 48, show ((2^5 : Nat) : Rat) = 32 by decide,
            Rat.div_def (1 : Rat), r_mul_inv (by decide) hne48, Rat.one_mul,
            ← Rat.mul_assoc, Rat.mul_inv_cancel _ (by decide), Rat.one_mul,
            ← Rat.one_mul (((2^48 : Nat) : Rat)⁻¹), ← Rat.div_def]
      rwa [heq] at hm
    have hcross : ((35 : Rat) / 100 + η) * (1 + 8 * u') ≤
        ((35 : Rat) / 100 + 16 * u') * ((1 - u) * (1 - 4 * u')) := by
      have h1 := mlr (radd (Rat.le_refl (a := (35 : Rat) / 100))
        (r_le_add_l (b := η) (Rat.le_of_lt hu_pos)))
        (r_nonneg_add (r_nn 1) (Rat.mul_nonneg (r_nn 8) hu'0))
      have hbern : 1 - 5 * u' ≤ (1 - u) * (1 - 4 * u') := by
        have hb := r_bernoulli_sub (Rat.le_of_lt hu_pos) (Rat.mul_nonneg (r_nn 4) hu'0)
        have h5 : 1 - 5 * u' ≤ 1 - (u + 4 * u') := by
          rw [Rat.le_iff_sub_nonneg, ← r_x_add_bx 4 5 u' (r_iadd 1 4 5)]
          have heq : (1 - (u + 4 * u')) - (1 - (u' + 4 * u')) = η := by
            dsimp only [u']; simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
            calc _ = (1 + -1) + (-u + u) + (-(4 * (u + η)) + 4 * (u + η)) + η := by ac_rfl
              _ = η := by rw [r_add_neg, r_neg_add, r_neg_add,
                              Rat.zero_add, Rat.zero_add, Rat.zero_add]
          rw [heq]; exact Rat.le_of_lt hη_pos
        exact rtr h5 hb
      have h3 := mll hbern (r_nonneg_add h35_nn (Rat.mul_nonneg (r_nn 16) hu'0))
      have hquad : ((35 : Rat) / 100 + u') * (1 + 8 * u') ≤
          ((35 : Rat) / 100 + 16 * u') * (1 - 5 * u') := by
        rw [Rat.le_iff_sub_nonneg]
        have hL : ((35 : Rat) / 100 + 16 * u') * (1 - 5 * u') =
            (35 : Rat) / 100 + (((1425 : Rat) / 100) * u' - 80 * (u' * u')) := by
          rw [r_mul_sub, Rat.mul_one, Rat.add_mul ((35 : Rat) / 100) (16 * u') (5 * u')]
          have hc : 16 * u' - ((35 : Rat) / 100) * (5 * u') = ((1425 : Rat) / 100) * u' := by
            rw [← Rat.mul_assoc ((35 : Rat) / 100) 5 u', ← r_sub_mul,
                show (16 : Rat) - ((35 : Rat) / 100) * 5 = (1425 : Rat) / 100 by
                  rw [← r_div_one (5 : Rat), r_qmul 35 100 5 1 175 100,
                      r_isub_q 16 175 100 1425 100]]
          have h80 : (16 * u') * (5 * u') = 80 * (u' * u') := by
            rw [r_mul_mul_comm 16 u' 5 u', r_imul 16 5 80]
          rw [h80, ← hc]; simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl
        have hR : ((35 : Rat) / 100 + u') * (1 + 8 * u') =
            (35 : Rat) / 100 + (((380 : Rat) / 100) * u' + 8 * (u' * u')) := by
          rw [Rat.mul_add, Rat.mul_one, Rat.add_mul ((35 : Rat) / 100) u' (8 * u')]
          have hc : u' + ((35 : Rat) / 100) * (8 * u') = ((380 : Rat) / 100) * u' := by
            rw [← Rat.mul_assoc ((35 : Rat) / 100) 8 u',
                r_x_add_bx ((35 / 100) * 8) (380 / 100) u'
                  (by rw [← r_div_one (8 : Rat), r_qmul 35 100 8 1 280 100,
                          r_iadd_q 1 280 100 380 100])]
          rw [r_mul_left_comm u' 8 u', ← hc]; ac_rfl
        have hdiff : ((35 : Rat) / 100 + 16 * u') * (1 - 5 * u') -
            ((35 : Rat) / 100 + u') * (1 + 8 * u') = (((1045 : Rat) / 100) - 88 * u') * u' := by
          rw [hL, hR, Rat.add_comm ((35 : Rat) / 100), Rat.add_comm ((35 : Rat) / 100) (_ + _),
              r_add_sub_add_right, ← r_qsub 1425 100 380 100 1045 100, ← r_iadd 80 8 88,
              r_sub_mul (((1425 : Rat) / 100) - (380 : Rat) / 100) ((80 + 8) * u') u',
              r_sub_mul ((1425 : Rat) / 100) ((380 : Rat) / 100) u',
              Rat.add_mul 80 8 u', Rat.add_mul (80 * u') (8 * u') u',
              Rat.mul_assoc 80 u' u', Rat.mul_assoc 8 u' u']
          simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl
        rw [hdiff]
        have h88_le : 88 * u' ≤ (1045 : Rat) / 100 := rtr (mll hu'_sm (r_nn 88))
          (by rw [← r_div_one (88 : Rat), r_qmul 88 1 1 500000 88 500000]
              exact r_qle 88 500000 1045 100)
        exact Rat.mul_nonneg ((Rat.le_iff_sub_nonneg _ _).mp h88_le) hu'0
      exact rtr h1 (rtr hquad h3)
    have hdiv_step : (((35 : Rat) / 100 + η) * (1 + 8 * u')) / ((1 - u) * (1 - 4 * u')) ≤
        (35 : Rat) / 100 + 16 * u' := by
      rw [Rat.div_def (((35 : Rat) / 100 + η) * (1 + 8 * u'))]
      have hm := mlr hcross (Rat.le_of_lt (Rat.inv_pos.mpr hden_pos))
      rwa [r_mul_cancel_inv (rnz hden_pos)] at hm
    exact rtr hfrac_le (rtr hdiv_step (radd Rat.le_refl h16_le))
private theorem validPoint_mirrorX {p : Point64} (hv : ValidPoint p) :
    ValidPoint (mirrorXPt p) := by
  have hbx := validCoord_bounds hv.1; refine ⟨?_, hv.2⟩
  unfold mirrorXPt ValidCoord MIN_COORD MAX_COORD; dsimp only
  exact ⟨Int.le_trans (by decide) (Int.neg_le_neg hbx.2),
         Int.le_trans (Int.neg_le_neg hbx.1) (by decide)⟩
private theorem cross128Parts_mirrorX (pt l1 l2 : Point64)
    (hp : ValidPoint pt) (h1 : ValidPoint l1) (h2 : ValidPoint l2) :
    (cross128Parts (mirrorXPt pt) (mirrorXPt l1) (mirrorXPt l2)).toInt =
      -(cross128Parts pt l1 l2).toInt := by
  rw [(cross128Parts_exact pt l1 l2 hp h1 h2).1,
      (cross128Parts_exact _ _ _
        (validPoint_mirrorX hp) (validPoint_mirrorX h1) (validPoint_mirrorX h2)).1]
  unfold mirrorXPt; dsimp only
  rw [i_neg_sub_neg pt.x l1.x, i_neg_sub_neg l2.x l1.x, Int.neg_mul, Int.neg_mul, i_neg_sub_neg]
private theorem isCollinear64_mirrorX (a b c : Point64) :
    isCollinear64 (mirrorXPt a) (mirrorXPt b) (mirrorXPt c) = isCollinear64 a b c := by
  apply Bool.eq_iff_iff.mpr; rw [isCollinear64_iff, isCollinear64_iff]
  unfold cross2 mirrorXPt; dsimp only
  rw [i_neg_sub_neg b.x a.x, i_neg_sub_neg c.x b.x, Int.neg_mul, Int.mul_neg, i_neg_sub_neg]
  exact ⟨fun h => by rw [← Int.neg_neg (_ - _), h]; rfl, fun h => by rw [h]; rfl⟩
private theorem shoelace_tri (a b c : Point64) :
    (c.y + a.y) * (c.x - a.x) + (a.y + b.y) * (a.x - b.x) + (b.y + c.y) * (b.x - c.x) =
      cross2 a b c := by
  unfold cross2; let ux := a.x - b.x; let vx := c.x - b.x
  rw [show c.x - a.x = vx - ux from (i_sub_sub_cancel c.x a.x b.x).symm,
      show a.x - b.x = ux from rfl, show b.x - c.x = -vx from (Int.neg_sub c.x b.x).symm,
      show b.x - a.x = -ux from (Int.neg_sub a.x b.x).symm]
  have hadd_sub : ∀ u v w : Int, (u + w) - (v + w) = u - v := fun u v w => by
    rw [Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc u w, Int.add_left_comm w (-v) (-w),
        Int.add_right_neg, Int.add_zero, ← Int.sub_eq_add_neg]
  calc (c.y + a.y) * (vx - ux) + (a.y + b.y) * ux + (b.y + c.y) * (-vx)
      = ((a.y + b.y) - (c.y + a.y)) * ux + ((c.y + a.y) - (b.y + c.y)) * vx := by
          rw [Int.mul_sub, Int.mul_neg, Int.sub_mul, Int.sub_mul]
          simp only [Int.sub_eq_add_neg]; ac_rfl
    _ = (-ux) * (c.y - b.y) - (b.y - a.y) * vx := by
          rw [Int.add_comm a.y b.y, hadd_sub, Int.add_comm c.y a.y, hadd_sub,
              ← Int.neg_sub c.y b.y, ← Int.neg_sub b.y a.y,
              Int.neg_mul, Int.neg_mul, Int.neg_mul, Int.mul_comm (c.y - b.y) ux,
              ← Int.sub_eq_add_neg]
private theorem area2_quad_zero_of_collinear (e adj : ActiveEdge) (hdy_ne : adj.top.y ≠ adj.bot.y)
    (hcb : cross2 adj.bot adj.top e.bot = 0) (hct : cross2 adj.bot adj.top e.top = 0) :
    area2Spec #[e.bot, e.top, adj.top, adj.bot] = 0 := by
  unfold area2Spec; rw [show (#[e.bot, e.top, adj.top, adj.bot] : Path64).size = 4 from rfl]
  change (0 + (adj.bot.y + e.bot.y) * (adj.bot.x - e.bot.x) +
         (e.bot.y + e.top.y) * (e.bot.x - e.top.x) + (e.top.y + adj.top.y) * (e.top.x - adj.top.x) +
         (adj.top.y + adj.bot.y) * (adj.top.x - adj.bot.x)) = 0
  rw [Int.zero_add]
  have hdiag : (e.bot.y + adj.top.y) * (e.bot.x - adj.top.x) +
      (adj.top.y + e.bot.y) * (adj.top.x - e.bot.x) = 0 := by
    rw [Int.add_comm e.bot.y adj.top.y, ← Int.neg_sub adj.top.x e.bot.x,
        Int.mul_neg, Int.add_left_neg]
  have hsplit : (adj.bot.y + e.bot.y) * (adj.bot.x - e.bot.x) +
      (e.bot.y + e.top.y) * (e.bot.x - e.top.x) + (e.top.y + adj.top.y) * (e.top.x - adj.top.x) +
      (adj.top.y + adj.bot.y) * (adj.top.x - adj.bot.x) =
      ((adj.top.y + adj.bot.y) * (adj.top.x - adj.bot.x) +
       (adj.bot.y + e.bot.y) * (adj.bot.x - e.bot.x) +
       (e.bot.y + adj.top.y) * (e.bot.x - adj.top.x)) +
      ((adj.top.y + e.bot.y) * (adj.top.x - e.bot.x) +
       (e.bot.y + e.top.y) * (e.bot.x - e.top.x) +
       (e.top.y + adj.top.y) * (e.top.x - adj.top.x)) := by
    calc _ = _ + ((e.bot.y + adj.top.y) * (e.bot.x - adj.top.x) +
             (adj.top.y + e.bot.y) * (adj.top.x - e.bot.x)) := by rw [hdiag, Int.add_zero]
      _ = _ := by ac_rfl
  rw [hsplit, shoelace_tri adj.bot e.bot adj.top, shoelace_tri e.bot e.top adj.top]
  let dx := adj.top.x - adj.bot.x; let dy := adj.top.y - adj.bot.y
  have hbEq := Int.eq_of_sub_eq_zero hcb; have htEq := Int.eq_of_sub_eq_zero hct
  have h1 : cross2 adj.bot e.bot adj.top = 0 := by
    unfold cross2
    rw [show e.bot.x - adj.bot.x = (e.bot.x - adj.top.x) + dx from
          (i_sub_add_sub e.bot.x adj.bot.x adj.top.x).symm,
        show e.bot.y - adj.bot.y = (e.bot.y - adj.top.y) + dy from
          (i_sub_add_sub e.bot.y adj.bot.y adj.top.y).symm,
        ← Int.neg_sub e.bot.y adj.top.y, ← Int.neg_sub e.bot.x adj.top.x,
        Int.mul_neg, Int.mul_neg, Int.sub_eq_add_neg, Int.neg_neg, Int.add_mul, Int.add_mul]
    calc _ = (-((e.bot.x - adj.top.x) * (e.bot.y - adj.top.y)) +
             (e.bot.x - adj.top.x) * (e.bot.y - adj.top.y)) +
          (-(dx * (e.bot.y - adj.top.y)) + dy * (e.bot.x - adj.top.x)) := by
            rw [Int.neg_add]; ac_rfl
      _ = 0 := by rw [Int.add_left_neg, hbEq, Int.add_left_neg, Int.add_zero]
  have hmul0 : dy * cross2 e.bot e.top adj.top = 0 := by
    unfold cross2
    have hdiffX : dy * (e.top.x - e.bot.x) = dx * (e.top.y - e.bot.y) := by
      rw [← i_sub_sub_cancel e.top.x e.bot.x adj.top.x, Int.mul_sub, ← htEq, ← hbEq,
          ← Int.mul_sub, i_sub_sub_cancel]
    have hdy_et : dy * (adj.top.x - e.top.x) = dx * (adj.top.y - e.top.y) := by
      rw [← Int.neg_sub e.top.x adj.top.x, Int.mul_neg, ← htEq, ← Int.mul_neg, Int.neg_sub]
    rw [Int.mul_sub, ← Int.mul_assoc dy, hdiffX, Int.mul_left_comm dy (e.top.y - e.bot.y), hdy_et,
        Int.mul_comm (e.top.y - e.bot.y) (dx * (adj.top.y - e.top.y)),
        Int.mul_right_comm dx (e.top.y - e.bot.y), Int.sub_self]
  rw [h1, (Int.mul_eq_zero.mp hmul0).resolve_left (fun h => hdy_ne (Int.eq_of_sub_eq_zero h)),
      Int.add_zero]
/-- HEADLINE TRACK-B THEOREM 4 (`CheckJoinLeft`/`CheckJoinRight` Unified Symmetric 0.35 Soundness).
-/
public theorem checkJoinSymmetric128_sound (rn : Rat → Rat) (hrn : IsIEEE64Rounding rn)
    (e adj : ActiveEdge) (pt : Point64)
    (he : ValidPoint e.bot ∧ ValidPoint e.top ∧ e.isHorizontal = false)
    (ha : ValidPoint adj.bot ∧ ValidPoint adj.top ∧ adj.isHorizontal = false) (hp : ValidPoint pt) :
    checkJoinSymmetric128 rn e adj pt =
      checkJoinSymmetric128 rn (mirrorXEdge e) (mirrorXEdge adj) (mirrorXPt pt) ∧
    (checkJoinSymmetric128 rn e adj pt = true →
      cross2 adj.bot adj.top e.bot = 0 ∧ cross2 adj.bot adj.top e.top = 0 ∧
      area2Spec #[e.bot, e.top, adj.top, adj.bot] = 0 ∧
      ∀ t : Rat, 0 ≤ t → t ≤ 1 →
        perpDistSqQ (engLerpPtQ pt.toPointQ adj.top.toPointQ t)
          adj.bot.toPointQ adj.top.toPointQ ≤
          (35 : Rat) / 100 + (1 : Rat) / ((2^48 : Nat) : Rat)) := by
  have _ := he; have hdy_ne : adj.top.y ≠ adj.bot.y := ne_of_beq_false ha.2.2
  have hd_ne : adj.top.y - adj.bot.y ≠ 0 := fun h => hdy_ne (Int.eq_of_sub_eq_zero h)
  have hmir_perp : perpDistSq128F64 rn (mirrorXPt pt) (mirrorXPt adj.bot) (mirrorXPt adj.top) =
      perpDistSq128F64 rn pt adj.bot adj.top := by
    unfold perpDistSq128F64; dsimp only [mirrorXPt]
    have hcr := cross128Parts_mirrorX pt adj.bot adj.top hp ha.1 ha.2.1; dsimp [mirrorXPt] at hcr
    simp only [show (adj.top.x - adj.bot.x == 0 && adj.top.y - adj.bot.y == 0) = false by
        simp [beq_false_of_ne hd_ne],
      show (-adj.top.x - -adj.bot.x == 0 && adj.top.y - adj.bot.y == 0) = false by
        simp [beq_false_of_ne hd_ne], Bool.false_eq_true, ↓reduceIte]
    rw [hcr, i_neg_sub_neg adj.top.x adj.bot.x,
        Rat.intCast_neg, Rat.intCast_neg, hrn.neg_sym, hrn.neg_sym]
    unfold fmul64 fadd64 fdiv64
    rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
  constructor
  · apply Bool.eq_iff_iff.mpr; unfold checkJoinSymmetric128 ActiveEdge.isHorizontal mirrorXEdge
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    rw [hmir_perp, isCollinear64_mirrorX, isCollinear64_mirrorX]; unfold mirrorXPt; rfl
  · intro hok; unfold checkJoinSymmetric128 at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨⟨_, _⟩, hdist⟩, hcb⟩, hct⟩; rw [isCollinear64_iff] at hcb hct
    refine ⟨hcb, hct, area2_quad_zero_of_collinear e adj hdy_ne hcb hct, fun t ht0 ht1 =>
      (perpDistSqQ_lerp_le pt.toPointQ adj.bot.toPointQ adj.top.toPointQ t _ ht0 ht1
        (perpDistSq128F64_bound rn hrn pt adj.bot adj.top hp ha.1 ha.2.1 hdy_ne hdist)).2⟩
/-- Exact-threshold companion theorem (`checkJoinExact128` has exact `≤ 35/100` bound). -/
public theorem checkJoinExact128_sound (e adj : ActiveEdge) (pt : Point64)
    (he : ValidPoint e.bot ∧ ValidPoint e.top ∧ e.isHorizontal = false)
    (ha : ValidPoint adj.bot ∧ ValidPoint adj.top ∧ adj.isHorizontal = false) (hp : ValidPoint pt) :
    checkJoinExact128 e adj pt =
      checkJoinExact128 (mirrorXEdge e) (mirrorXEdge adj) (mirrorXPt pt) ∧
    (checkJoinExact128 e adj pt = true →
      cross2 adj.bot adj.top e.bot = 0 ∧ cross2 adj.bot adj.top e.top = 0 ∧
      area2Spec #[e.bot, e.top, adj.top, adj.bot] = 0 ∧
      ∀ t : Rat, 0 ≤ t → t ≤ 1 →
        perpDistSqQ (engLerpPtQ pt.toPointQ adj.top.toPointQ t)
          adj.bot.toPointQ adj.top.toPointQ ≤ (35 : Rat) / 100) := by
  have _ := he
  constructor
  · apply Bool.eq_iff_iff.mpr; unfold checkJoinExact128 ActiveEdge.isHorizontal mirrorXEdge
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    rw [cross128Parts_mirrorX pt adj.bot adj.top hp ha.1 ha.2.1,
        isCollinear64_mirrorX, isCollinear64_mirrorX]; unfold mirrorXPt; dsimp only
    let cv := (cross128Parts pt adj.bot adj.top).toInt
    rw [show 100 * -cv * -cv = 100 * cv * cv by
          rw [Int.mul_neg (100 * -cv) cv, Int.mul_neg 100 cv, Int.neg_mul, Int.neg_neg],
        show (-adj.top.x - -adj.bot.x) * (-adj.top.x - -adj.bot.x) =
          (adj.top.x - adj.bot.x) * (adj.top.x - adj.bot.x) by
          rw [i_neg_sub_neg adj.top.x adj.bot.x, Int.neg_mul, Int.mul_neg, Int.neg_neg]]
  · intro hok; unfold checkJoinExact128 at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨⟨_, _⟩, hdist⟩, hcb⟩, hct⟩; rw [isCollinear64_iff] at hcb hct
    have hdy_ne : adj.top.y ≠ adj.bot.y := ne_of_beq_false ha.2.2
    refine ⟨hcb, hct, area2_quad_zero_of_collinear e adj hdy_ne hcb hct, fun t ht0 ht1 => ?_⟩
    have hpt_le : perpDistSqQ pt.toPointQ adj.bot.toPointQ adj.top.toPointQ ≤ (35 : Rat) / 100 := by
      let c := adj.top.x - adj.bot.x; let d := adj.top.y - adj.bot.y
      let cr := (cross128Parts pt adj.bot adj.top).toInt
      have hd_ne : d ≠ 0 := fun h => hdy_ne (Int.eq_of_sub_eq_zero h)
      have h1 := Nat.mul_le_mul (Nat.succ_le_of_lt (Int.natAbs_pos.mpr hd_ne))
                                (Nat.succ_le_of_lt (Int.natAbs_pos.mpr hd_ne))
      rw [← Int.natAbs_mul] at h1; have h2 := Int.ofNat_le.mpr h1
      rw [Int.natAbs_of_nonneg (int_sq_nonneg d)] at h2
      have hcd_pos := i_add_pos_nn (int_sq_nonneg c) (Int.lt_of_lt_of_le (by decide) h2)
      unfold perpDistSqQ; dsimp only
      rw [← r_crossQ_sq_eq pt adj.bot adj.top hp ha.1 ha.2.1, ← Rat.intCast_mul]
      unfold Point64.toPointQ; dsimp only
      rw [show ((adj.top.x : Rat) - (adj.bot.x : Rat)) * ((adj.top.x : Rat) - (adj.bot.x : Rat)) +
            ((adj.top.y : Rat) - (adj.bot.y : Rat)) * ((adj.top.y : Rat) - (adj.bot.y : Rat)) =
            ((c * c + d * d : Int) : Rat) by
          dsimp only [c, d]; simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_sub]]
      exact rat_div_le_div (c := 35) (d := 100) hcd_pos (by decide)
        (by rw [Int.mul_comm (cr * cr) 100, ← Int.mul_assoc]; exact hdist)
    exact (perpDistSqQ_lerp_le pt.toPointQ adj.bot.toPointQ adj.top.toPointQ t _ ht0 ht1 hpt_le).2
/-- Concrete CX-6 / `#1111` / `#1123` witnesses verified by kernel reduction (0 axioms). -/
public theorem checkJoinExact128_cx6_witnesses :
    checkJoinExact128 ⟨⟨0, 0, 0⟩, ⟨1, -1000000, 0⟩, 0⟩
      ⟨⟨0, 2, 0⟩, ⟨1, -1000000, 0⟩, 0⟩ ⟨0, 0, 0⟩ = false ∧
    checkJoinExact128 ⟨⟨-2, 1000000, 0⟩, ⟨0, -1000000, 0⟩, 0⟩
      ⟨⟨0, 1000000, 0⟩, ⟨0, -1000000, 0⟩, 0⟩ ⟨0, -600000, 0⟩ = false ∧
    checkJoinExact128 ⟨⟨650, 500, 0⟩, ⟨750, -300, 0⟩, 665⟩
      ⟨⟨650, 500, 0⟩, ⟨700, 100, 0⟩, 665⟩ ⟨665, 378, 0⟩ = true := by
  decide
end LeanQbe.T.Examples.Clipper2.Proofs
