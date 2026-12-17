/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Interval.Float64ModelBridge1
import Init.Data.Nat.Sqrt.Lemmas
import Init.Data.Rat.Lemmas

/-!
# `NumOpt.Spec.Float64ModelBridge2`: IEEE-754 Op Corollaries, `sqrt`, & Rump Enclosures

Builds on `Float64ModelBridge1`:
1. `IsNearestF64` / `MixedRnErr` / exact-subnormal-addition corollaries for `add`, `sub`, `mul`,
   `div`, `uitofp`, `sitofp`, plus exact `(f64)k` for `k < 2^53` and zero-`Real` `sqrt_bracket_rat`.
2. Rump / Jeannerod-Rump dot-product and primal-residual enclosure theorems matching
   `iv64.h:315-341` and `bwen_checker.h:384-415` verbatim.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Spec

open LeanQbe.T Float.Model

public section

/-! ### Operation Corollaries: `add`, `sub`, `mul`, `div`, `uitofp`, `sitofp`, `sqrt` -/

public abbrev f64Add (a b : BitVec 64) : BitVec 64 :=
  packFloat .d (UnpackedFloat.add .binary64 (unpackFloat .d a) (unpackFloat .d b))

public abbrev f64Sub (a b : BitVec 64) : BitVec 64 :=
  packFloat .d (UnpackedFloat.sub .binary64 (unpackFloat .d a) (unpackFloat .d b))

public abbrev f64Mul (a b : BitVec 64) : BitVec 64 :=
  packFloat .d (UnpackedFloat.mul .binary64 (unpackFloat .d a) (unpackFloat .d b))

public abbrev f64Fma (a b c : BitVec 64) : BitVec 64 :=
  packFloat .d (UnpackedFloat.fma .binary64
    (unpackFloat .d a) (unpackFloat .d b) (unpackFloat .d c))

public abbrev f64Div (a b : BitVec 64) : BitVec 64 :=
  packFloat .d (UnpackedFloat.div .binary64 (unpackFloat .d a) (unpackFloat .d b))

public abbrev f64Sqrt (a : BitVec 64) : BitVec 64 :=
  packFloat .d (UnpackedFloat.sqrt .binary64 (unpackFloat .d a))

public abbrev f64OfInt (z : Int) : BitVec 64 :=
  packFloat .d (UnpackedFloat.ofInt .binary64 z)

/-! ### Private Pure-Kernel `Rat`/`Nat`/`Int` Micro-Kit -/

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
private local instance : Std.Associative (α := Nat) (· + ·) := ⟨Nat.add_assoc⟩
private local instance : Std.Commutative (α := Nat) (· + ·) := ⟨Nat.add_comm⟩
private local instance : Std.Associative (α := Nat) (· * ·) := ⟨Nat.mul_assoc⟩
private local instance : Std.Commutative (α := Nat) (· * ·) := ⟨Nat.mul_comm⟩
private local instance : Std.Associative (α := Int) (· + ·) := ⟨Int.add_assoc⟩
private local instance : Std.Commutative (α := Int) (· + ·) := ⟨Int.add_comm⟩

private theorem r_tr {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Rat.le_trans h1 h2
private theorem r_lt_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h1 (r_tr h2 h)
private theorem r_le_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h2 (r_tr h h1)
private theorem r_lt_tr {a b c : Rat} (h1 : a < b) (h2 : b < c) : a < c :=
  r_lt_le h1 (Rat.le_of_lt h2)
private theorem r_al {a b c : Rat} (h : a ≤ b) : c + a ≤ c + b := Rat.add_le_add_left.mpr h
private theorem r_ar {a b c : Rat} (h : a ≤ b) : a + c ≤ b + c := Rat.add_le_add_right.mpr h
private theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  r_tr (r_ar h1) (r_al h2)
private theorem r_sub_le {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact r_add_le h1 (Rat.neg_le_neg h2)
private theorem r_add_lt_r {a b c : Rat} (h : a < b) : a + c < b + c :=
  Rat.not_le.mp fun hle => Rat.not_le.mpr h (Rat.add_le_add_right.mp hle)
private theorem r_add_lt_l {a b c : Rat} (h : a < b) : c + a < c + b := by
  rw [Rat.add_comm c a, Rat.add_comm c b]; exact r_add_lt_r h
private theorem r_le_add_r {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := r_al (c := a) hb; rwa [Rat.add_zero] at h
private theorem r_le_add_l {a b : Rat} (ha : 0 ≤ a) : b ≤ a + b := by
  have h := r_ar (c := b) ha; rwa [Rat.zero_add] at h
private theorem r_lt_add_r {a b : Rat} (hb : 0 < b) : a < a + b := by
  have h := r_add_lt_l (c := a) hb; rwa [Rat.add_zero] at h
private theorem r_sub_nn {a b : Rat} (h : b ≤ a) : 0 ≤ a - b := by
  have h1 := r_sub_le h (Rat.le_refl (a := b)); rwa [Rat.sub_self] at h1
private theorem r_le_of_sub_nn {a b : Rat} (h : 0 ≤ a - b) : b ≤ a := by
  have h1 := r_ar (c := b) h; rwa [Rat.zero_add, Rat.sub_add_cancel] at h1
private theorem r_sub_pos {a b : Rat} (h : a < b) : 0 < b - a := (Rat.lt_iff_sub_pos a b).mp h
private theorem r_lt_of_sub_pos {a b : Rat} (h : 0 < b - a) : a < b :=
  (Rat.lt_iff_sub_pos a b).mpr h
private theorem r_neg_nn {a : Rat} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := Rat.neg_le_neg h; rwa [Rat.neg_zero] at h1
private theorem r_neg_sub (a b : Rat) : -(a - b) = b - a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]
private theorem r_sub_add (a b c : Rat) : (a - b) + (b - c) = a - c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
    show a + -b + (b + -c) = a + (-b + b) + -c by ac_rfl, Rat.neg_add_cancel, Rat.add_zero]
private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
private theorem r_mul_lt_r {a b c : Rat} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  have hp := rat_mul_pos (r_sub_pos h) hc; rw [r_sub_mul] at hp; exact r_lt_of_sub_pos hp
private theorem r_mul_lt_l {a b c : Rat} (hc : 0 < c) (h : a < b) : c * a < c * b := by
  rw [Rat.mul_comm c a, Rat.mul_comm c b]; exact r_mul_lt_r h hc
private theorem r_add_div (a b c : Rat) : (a + b) / c = a / c + b / c := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.add_mul]
private theorem r_sub_div (a b c : Rat) : (a - b) / c = a / c - b / c := by
  rw [Rat.sub_eq_add_neg, r_add_div, Rat.div_def (-b), Rat.neg_mul, ← Rat.div_def,
    ← Rat.sub_eq_add_neg]
private theorem r_div_mul_cancel {d : Rat} (hd : d ≠ 0) (x : Rat) : x / d * d = x := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel d hd, Rat.mul_one]
private theorem r_mul_div_cancel_l {d : Rat} (hd : d ≠ 0) (x : Rat) : d * x / d = x := by
  rw [Rat.mul_comm, Rat.mul_div_cancel hd]
private theorem r_mul_one_div (a b : Rat) : a * (1 / b) = a / b := by
  rw [Rat.div_def, Rat.div_def, Rat.one_mul]
private theorem r_div_eq_of_eq_mul {a b c : Rat} (hb : b ≠ 0) (h : a = c * b) : a / b = c := by
  rw [h, Rat.mul_div_cancel hb]
private theorem r_mul_ne_zero {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := fun h => by
  have h1 := congrArg (· * a⁻¹) h
  rw [show a * b * a⁻¹ = b * (a * a⁻¹) by ac_rfl, Rat.mul_inv_cancel a ha, Rat.mul_one,
    Rat.zero_mul] at h1
  exact hb h1
private theorem r_div_mul_div {a b c d : Rat} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  refine (r_div_eq_of_eq_mul (r_mul_ne_zero hb hd) ?_).symm
  rw [show (a / b) * (c / d) * (b * d) = (a / b * b) * (c / d * d) by ac_rfl,
    r_div_mul_cancel hb, r_div_mul_cancel hd]
private theorem r_div_cancel_l {a b c : Rat} (hb : b ≠ 0) (hc : c ≠ 0) :
    (c * a) / (c * b) = a / b := by
  rw [← r_div_mul_div hc hb, Rat.div_def c c, Rat.mul_inv_cancel c hc, Rat.one_mul]
private theorem r_abs_nn {x : Rat} (h : 0 ≤ x) : x.abs = x := by rw [rat_abs_eq, ite_eq_left h]
private theorem r_abs_zero : (0 : Rat).abs = 0 := r_abs_nn (Rat.le_refl (a := 0))
private theorem r_abs_zero_eq {x : Rat} (h : x.abs = 0) : x = 0 := by
  have h1 := rat_le_abs x; have h2 := rat_neg_le_abs x; rw [h] at h1 h2
  exact Rat.le_antisymm h1 (by have h3 := Rat.neg_le_neg h2; rwa [Rat.neg_neg, Rat.neg_zero] at h3)
private theorem r_abs_sub_comm (a b : Rat) : (a - b).abs = (b - a).abs := by
  rw [← r_neg_sub, rat_abs_neg]
private theorem r_abs_tri {a b c : Rat} : (a - c).abs ≤ (a - b).abs + (b - c).abs := by
  have h := rat_abs_add_le (a - b) (b - c); rwa [r_sub_add] at h
private theorem r_abs_le_of_diff {a b : Rat} : a.abs ≤ (a - b).abs + b.abs := by
  have h := rat_abs_add_le (a - b) b; rwa [Rat.sub_add_cancel] at h
private theorem r_le_of_abs_le {a b d : Rat} (h : (a - b).abs ≤ d) : a ≤ b + d := by
  have h1 := r_ar (c := b) (rat_abs_le_iff.mp h).2
  rwa [Rat.sub_add_cancel, Rat.add_comm] at h1
private theorem r_ge_of_abs_le {a b d : Rat} (h : (a - b).abs ≤ d) : b - d ≤ a := by
  have h1 := r_ar (c := b) (rat_abs_le_iff.mp h).1
  rwa [Rat.sub_add_cancel, Rat.add_comm (-d) b, ← Rat.sub_eq_add_neg] at h1
private theorem r_one_add_one : (1 : Rat) + 1 = 2 := by
  change ((1 : Nat) : Rat) + ((1 : Nat) : Rat) = ((2 : Nat) : Rat); rw [← Rat.natCast_add]
private theorem r_two_mul_two : (2 : Rat) * 2 = 4 := by
  change ((2 : Nat) : Rat) * ((2 : Nat) : Rat) = ((4 : Nat) : Rat); rw [← Rat.natCast_mul]
private theorem r_half_pos : (0 : Rat) < 1 / 2 := rat_div_pos (by decide) (by decide)
private theorem r_quarter_pos : (0 : Rat) < 1 / 4 := rat_div_pos (by decide) (by decide)
private theorem r_two_mul_half : (2 : Rat) * (1 / 2) = 1 := by
  rw [Rat.mul_comm, r_div_mul_cancel (by decide : (2 : Rat) ≠ 0)]
private theorem r_half_add_half : (1 / 2 : Rat) + 1 / 2 = 1 := by
  rw [← r_add_div, r_one_add_one, Rat.div_def, Rat.mul_inv_cancel 2 (by decide)]
private theorem r_half_sq : (1 / 2 : Rat) * (1 / 2) = 1 / 4 := by
  rw [r_div_mul_div (by decide) (by decide), Rat.one_mul, r_two_mul_two]
private theorem r_half_lt_one : (1 / 2 : Rat) < 1 := by
  have h := r_lt_add_r (a := (1 / 2 : Rat)) r_half_pos; rwa [r_half_add_half] at h
private theorem r_div_two_mul {a : Rat} (ha : a ≠ 0) : a / (2 * a) = 1 / 2 :=
  r_div_eq_of_eq_mul (r_mul_ne_zero (by decide) ha) (by
    rw [← Rat.mul_assoc, Rat.mul_comm (1 / 2 : Rat) 2, r_two_mul_half, Rat.one_mul])
private theorem r_quarter_lt_one : (1 / 4 : Rat) < 1 := by
  have h1 : (1 / 4 : Rat) < 1 / 2 := by
    rw [← r_half_sq]; have h := r_mul_lt_l r_half_pos r_half_lt_one; rwa [Rat.mul_one] at h
  exact r_lt_tr h1 r_half_lt_one
private theorem r_u64_le_half : u64 ≤ 1 / 2 := by
  unfold u64; rw [← pow2Z_neg_one]; exact pow2Z_le_of_le (by decide)
private theorem r_u64_lt_one : u64 < 1 := r_le_lt r_u64_le_half r_half_lt_one
private theorem int_add_toNat_sub {a b : Int} (h : a ≤ b) : a + ((b - a).toNat : Int) = b := by
  rw [Int.toNat_of_nonneg (Int.sub_nonneg.mpr h), Int.add_comm, Int.sub_add_cancel]
private theorem int_le_targetExponent_of_log2_ge {m : Nat} {e : Int} (h : 52 ≤ m.log2) :
    e ≤ Format.binary64.targetExponent (totalExponent m e) := by
  rw [targetExponent_b64]
  have h0 : (0 : Int) ≤ (m.log2 : Int) - 52 := Int.sub_nonneg.mpr (Int.ofNat_le.mpr h)
  have h1 := Int.add_le_add_right h0 e
  rw [Int.zero_add, Int.sub_eq_add_neg,
    show ((m.log2 : Int) + -(52 : Int)) + e = (m.log2 : Int) + e - 52 by
      rw [Int.sub_eq_add_neg]; ac_rfl] at h1
  exact Int.le_trans h1 (Int.le_max_left _ _)
private theorem mul_targetExponent_le {ma mb : Nat} {ea eb : Int} (hma : 0 < ma) (hmb : 0 < mb)
    (hbda : (ea = -1074 ∧ ma < 2 ^ 52) ∨ (2 ^ 52 ≤ ma ∧ ma < 2 ^ 53 ∧ -1074 ≤ ea ∧ ea ≤ 971))
    (hbdb : (eb = -1074 ∧ mb < 2 ^ 52) ∨ (2 ^ 52 ≤ mb ∧ mb < 2 ^ 53 ∧ -1074 ≤ eb ∧ eb ≤ 971)) :
    ea + eb ≤ Format.binary64.targetExponent (totalExponent (ma * mb) (ea + eb)) := by
  rcases hbda with ⟨rfl, _⟩ | ⟨hma52, _, _, _⟩
  · rcases hbdb with ⟨rfl, _⟩ | ⟨hmb52, _, _, _⟩
    · rw [targetExponent_b64]
      exact Int.le_trans (by decide : (-1074 : Int) + -1074 ≤ -1074) (Int.le_max_right _ _)
    · have hge := Nat.le_trans hmb52 (Nat.le_mul_of_pos_left mb hma)
      exact int_le_targetExponent_of_log2_ge
        ((Nat.le_log2 (Nat.ne_of_gt (Nat.mul_pos hma hmb))).mpr hge)
  · have hge := Nat.le_trans hma52 (Nat.le_mul_of_pos_right ma hmb)
    exact int_le_targetExponent_of_log2_ge
      ((Nat.le_log2 (Nat.ne_of_gt (Nat.mul_pos hma hmb))).mpr hge)

/-- **IEEE-754 Addition Properties (`<= std3`):** `IsNearestF64`, `MixedRnErr`, AND pure relative
error `|z - (a + b)| ≤ u64 * |a + b|` (zero subnormal `eta64` floor!). -/
public theorem fadd_props {a b : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (hfin : f64IsFinite (f64Add a b) = true) :
    IsNearestF64 (f64ValRat a + f64ValRat b) (f64Add a b) ∧
    MixedRnErr u64 eta64 (f64ValRat a + f64ValRat b) (f64ValRat (f64Add a b)) ∧
    (f64ValRat (f64Add a b) - (f64ValRat a + f64ValRat b)).abs ≤
      u64 * (f64ValRat a + f64ValRat b).abs := by
  have hfa : (unpackFloat .d a).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
  have hfb : (unpackFloat .d b).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
  have hva := unpacked_finite_val_eq a (unpackFloat .d a) rfl hfa
  have hvb := unpacked_finite_val_eq b (unpackFloat .d b) rfl hfb
  unfold f64Add at hfin ⊢
  cases hua : unpackFloat .d a with
  | notANumber | infinity _ => rw [hua] at hfa; cases hfa
  | zero sa =>
    rw [hua] at hva; simp only [unpackedToRat?, Option.some.injEq] at hva
    cases hub : unpackFloat .d b with
    | notANumber | infinity _ => rw [hub] at hfb; cases hfb
    | zero sb =>
      rw [hua, hub] at hfin; rw [hub] at hvb; simp only [unpackedToRat?, Option.some.injEq] at hvb
      have hadd : UnpackedFloat.add .binary64 (.zero sa) (.zero sb) =
          .zero (if sa = sb then sa else .positive) := by cases sa <;> cases sb <;> rfl
      rw [hadd] at hfin ⊢
      have hzval := (pack_zero_props (if sa = sb then sa else .positive)).2.1
      rw [show f64ValRat a + f64ValRat b = 0 by rw [← hva, ← hvb, Rat.add_zero]]
      refine ⟨hzval ▸ isNearestF64_exact hfin, hzval ▸ mixedRnErr_exact 0, ?_⟩
      rw [hzval, Rat.sub_self, r_abs_zero, Rat.mul_zero]; exact Rat.le_refl
    | finite sb mb eb hmb =>
      rw [hua, hub] at hfin
      have hpack : packFloat .d (UnpackedFloat.add .binary64 (.zero sa) (.finite sb mb eb hmb)) =
          packFloat .d (unpackFloat .d b) := by rw [hub]; rfl
      rw [hpack] at hfin ⊢
      have hv : f64ValRat (packFloat .d (unpackFloat .d b)) = f64ValRat a + f64ValRat b := by
        rw [(pack_unpack_props hb).2, ← hva, Rat.zero_add]
      refine ⟨hv ▸ isNearestF64_exact hfin, hv ▸ mixedRnErr_exact _, ?_⟩
      rw [hv, Rat.sub_self, r_abs_zero]
      exact Rat.mul_nonneg (Rat.le_of_lt u64_pos) (rat_abs_nonneg _)
  | finite sa ma ea hma =>
    cases hub : unpackFloat .d b with
    | notANumber | infinity _ => rw [hub] at hfb; cases hfb
    | zero sb =>
      rw [hua, hub] at hfin; rw [hub] at hvb; simp only [unpackedToRat?, Option.some.injEq] at hvb
      have hpack : packFloat .d (UnpackedFloat.add .binary64 (.finite sa ma ea hma) (.zero sb)) =
          packFloat .d (unpackFloat .d a) := by rw [hua]; rfl
      rw [hpack] at hfin ⊢
      have hv : f64ValRat (packFloat .d (unpackFloat .d a)) = f64ValRat a + f64ValRat b := by
        rw [(pack_unpack_props ha).2, ← hvb, Rat.add_zero]
      refine ⟨hv ▸ isNearestF64_exact hfin, hv ▸ mixedRnErr_exact _, ?_⟩
      rw [hv, Rat.sub_self, r_abs_zero]
      exact Rat.mul_nonneg (Rat.le_of_lt u64_pos) (rat_abs_nonneg _)
    | finite sb mb eb hmb =>
      rw [hua, hub] at hfin; rw [hua] at hva; rw [hub] at hvb
      simp only [unpackedToRat?, Option.some.injEq] at hva hvb
      have hbda := unpacked_bounds_of_unpack a sa ma ea hma hua
      have hbdb := unpacked_bounds_of_unpack b sb mb eb hmb hub
      have hea_ge : -1074 ≤ ea := by
        rcases hbda with ⟨rfl, _⟩ | ⟨_, _, h, _⟩
        · exact Int.le_refl _
        · exact h
      have heb_ge : -1074 ≤ eb := by
        rcases hbdb with ⟨rfl, _⟩ | ⟨_, _, h, _⟩
        · exact Int.le_refl _
        · exact h
      unfold UnpackedFloat.add UnpackedFloat.decreaseExponent at hfin ⊢; dsimp only at hfin ⊢
      let se := min ea eb
      let mant : Int := sa.apply (ma <<< (ea - se).toNat) + sb.apply (mb <<< (eb - se).toNat)
      have hsum_eq : (mant : Rat) * pow2Z se = f64ValRat a + f64ValRat b := by
        dsimp only [mant]; rw [Rat.intCast_add, signRat_apply, signRat_apply, ← hva, ← hvb]
        have h1 := shiftLeft_pow2Z ma ea se (Int.min_le_left ea eb)
        have h2 := shiftLeft_pow2Z mb eb se (Int.min_le_right ea eb)
        rw [Rat.add_mul, Rat.mul_assoc, Rat.mul_assoc, h1, h2, ← Rat.mul_assoc, ← Rat.mul_assoc]
      have ⟨h1, h2, h3⟩ := normalize_props mant se .positive hfin
      rw [hsum_eq] at h1 h2 h3; exact ⟨h1, h2, h3 (Int.le_min.mpr ⟨hea_ge, heb_ge⟩)⟩

public theorem fadd_isNearestF64 {a b : BitVec 64} (ha : f64IsFinite a = true)
    (hb : f64IsFinite b = true) (hfin : f64IsFinite (f64Add a b) = true) :
    IsNearestF64 (f64ValRat a + f64ValRat b) (f64Add a b) := (fadd_props ha hb hfin).1

public theorem fadd_mixedRnErr {a b : BitVec 64} (ha : f64IsFinite a = true)
    (hb : f64IsFinite b = true) (hfin : f64IsFinite (f64Add a b) = true) :
    MixedRnErr u64 eta64 (f64ValRat a + f64ValRat b) (f64ValRat (f64Add a b)) :=
  (fadd_props ha hb hfin).2.1

/-- **Sterbenz/Hauser Exact Subnormal Addition (`<= std3`):** zero `eta64` floor! -/
public theorem fadd_exact_subnormal_relErr {a b : BitVec 64} (ha : f64IsFinite a = true)
    (hb : f64IsFinite b = true) (hfin : f64IsFinite (f64Add a b) = true) :
    (f64ValRat (f64Add a b) - (f64ValRat a + f64ValRat b)).abs ≤
      u64 * (f64ValRat a + f64ValRat b).abs := (fadd_props ha hb hfin).2.2

public theorem fadd_zero_left_valRat {b : BitVec 64} (hb : f64IsFinite b = true) :
    f64IsFinite (f64Add 0#64 b) = true ∧ f64ValRat (f64Add 0#64 b) = f64ValRat b := by
  unfold f64Add; rw [show unpackFloat .d 0#64 = .zero .positive from rfl]
  have hfb : (unpackFloat .d b).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
  have hvb := unpacked_finite_val_eq b (unpackFloat .d b) rfl hfb
  cases hub : unpackFloat .d b with
  | notANumber | infinity _ => rw [hub] at hfb; cases hfb
  | zero sb =>
    rw [hub] at hvb; simp only [unpackedToRat?, Option.some.injEq] at hvb
    have hadd : UnpackedFloat.add .binary64 (.zero .positive) (.zero sb) = .zero .positive := by
      cases sb <;> rfl
    rw [hadd, ← hvb]; exact ⟨(pack_zero_props .positive).1, (pack_zero_props .positive).2.1⟩
  | finite _ _ _ _ =>
    rw [show packFloat .d (UnpackedFloat.add .binary64 (.zero .positive) _) =
      packFloat .d (unpackFloat .d b) by rw [hub]; rfl]; exact pack_unpack_props hb

public theorem fadd_zero_right_valRat {a : BitVec 64} (ha : f64IsFinite a = true) :
    f64IsFinite (f64Add a 0#64) = true ∧ f64ValRat (f64Add a 0#64) = f64ValRat a := by
  unfold f64Add; rw [show unpackFloat .d 0#64 = .zero .positive from rfl]
  have hfa : (unpackFloat .d a).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
  have hva := unpacked_finite_val_eq a (unpackFloat .d a) rfl hfa
  cases hua : unpackFloat .d a with
  | notANumber | infinity _ => rw [hua] at hfa; cases hfa
  | zero sa =>
    rw [hua] at hva; simp only [unpackedToRat?, Option.some.injEq] at hva
    have hadd : UnpackedFloat.add .binary64 (.zero sa) (.zero .positive) = .zero .positive := by
      cases sa <;> rfl
    rw [hadd, ← hva]; exact ⟨(pack_zero_props .positive).1, (pack_zero_props .positive).2.1⟩
  | finite _ _ _ _ =>
    rw [show packFloat .d (UnpackedFloat.add .binary64 _ (.zero .positive)) =
      packFloat .d (unpackFloat .d a) by rw [hua]; rfl]; exact pack_unpack_props ha

/-- **IEEE-754 Subtraction Properties (`<= std3`):** `IsNearestF64`, `MixedRnErr`, AND pure
relative error `|z - (a - b)| ≤ u64 * |a - b|`. -/
public theorem fsub_props {a b : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (hfin : f64IsFinite (f64Sub a b) = true) :
    IsNearestF64 (f64ValRat a - f64ValRat b) (f64Sub a b) ∧
    MixedRnErr u64 eta64 (f64ValRat a - f64ValRat b) (f64ValRat (f64Sub a b)) ∧
    (f64ValRat (f64Sub a b) - (f64ValRat a - f64ValRat b)).abs ≤
      u64 * (f64ValRat a - f64ValRat b).abs := by
  have hsub_eq : f64Sub a b = f64Add a (b ^^^ 0x8000000000000000#64) := by
    unfold f64Sub f64Add; congr 1
    have hnb : unpackFloat .d (b ^^^ 0x8000000000000000#64) =
        match unpackFloat .d b with
        | .notANumber => .notANumber
        | .infinity s => .infinity (-s)
        | .zero s => .zero (-s)
        | .finite s m e h => .finite (-s) m e h := by
      have hexp : UnpackedFloat.unpackExponent (spec := .binary64)
            (b ^^^ 0x8000000000000000#64) =
          UnpackedFloat.unpackExponent (spec := .binary64) b :=
        BitVec.eq_of_toNat_eq (by
          rw [unpackExponent_toNat_eq_f64Exp, unpackExponent_toNat_eq_f64Exp, f64Exp_fneg])
      have hman : UnpackedFloat.unpackMantissa (spec := .binary64)
            (b ^^^ 0x8000000000000000#64) =
          UnpackedFloat.unpackMantissa (spec := .binary64) b :=
        BitVec.eq_of_toNat_eq (by
          rw [unpackMantissa_toNat_eq_f64Mant, unpackMantissa_toNat_eq_f64Mant, f64Mant_fneg])
      have hsg : UnpackedFloat.Sign.ofBitVec
          (UnpackedFloat.unpackSign (spec := .binary64) (b ^^^ 0x8000000000000000#64)) =
          -(UnpackedFloat.Sign.ofBitVec (UnpackedFloat.unpackSign (spec := .binary64) b)) := by
        rw [unpackSign_eq_f64Sign, unpackSign_eq_f64Sign,
          show f64Sign (b ^^^ 0x8000000000000000#64) = !f64Sign b by
            unfold f64Sign; rw [BitVec.getLsbD_xor]; simp only [show
              (0x8000000000000000#64 : BitVec 64).getLsbD 63 = true from rfl, Bool.xor_true]]
        cases f64Sign b <;> rfl
      change UnpackedFloat.unpack .binary64 (b ^^^ 0x8000000000000000#64) =
        match UnpackedFloat.unpack .binary64 b with
        | .notANumber => .notANumber | .infinity s => .infinity (-s)
        | .zero s => .zero (-s) | .finite s m e h => .finite (-s) m e h
      unfold UnpackedFloat.unpack
      by_cases h1 : UnpackedFloat.unpackExponent (spec := .binary64) b = -1#11
      · have h1' := hexp.trans h1
        by_cases hm : UnpackedFloat.unpackMantissa (spec := .binary64) b = 0#52
        · have hm' := hman.trans hm; simp only [h1, h1', hm, hm', ↓reduceIte, hsg]
        · have hm' : UnpackedFloat.unpackMantissa (spec := .binary64)
              (b ^^^ 0x8000000000000000#64) ≠ 0#52 := by rwa [hman]
          simp only [h1, h1', hm, hm', ↓reduceIte]
      · have h1' : UnpackedFloat.unpackExponent (spec := .binary64)
            (b ^^^ 0x8000000000000000#64) ≠ -1#11 := by rwa [hexp]
        simp only [h1, h1', ↓reduceIte]
        by_cases h0 : UnpackedFloat.unpackExponent (spec := .binary64) b = 0#11
        · have h0' := hexp.trans h0
          simp only [h0, h0', ↓reduceIte]
          by_cases hm : UnpackedFloat.unpackMantissa (spec := .binary64) b = 0#52
          · have hm' := hman.trans hm; simp only [hm, hm', ↓reduceDIte, hsg]
          · have hm' : UnpackedFloat.unpackMantissa (spec := .binary64)
                (b ^^^ 0x8000000000000000#64) ≠ 0#52 := by rwa [hman]
            simp only [hm, hm', ↓reduceDIte]
            rw [UnpackedFloat.finite.injEq]; exact ⟨hsg, by rw [hman], rfl⟩
        · have h0' : UnpackedFloat.unpackExponent (spec := .binary64)
              (b ^^^ 0x8000000000000000#64) ≠ 0#11 := by rwa [hexp]
          simp only [h0, h0', ↓reduceIte]
          rw [UnpackedFloat.finite.injEq]; exact ⟨hsg, by rw [hman], by rw [hexp]⟩
    rw [hnb]
    cases unpackFloat .d a <;> cases unpackFloat .d b <;> try rfl
    unfold UnpackedFloat.sub UnpackedFloat.add; dsimp only; congr 1
    have hneg_apply : ∀ (s : UnpackedFloat.Sign) (k : Int), -s.apply k = (-s).apply k := fun s k =>
      by cases s
         · exact Int.neg_neg k
         · rfl
    rw [Int.sub_eq_add_neg, hneg_apply]
  have hnbFin : f64IsFinite (b ^^^ 0x8000000000000000#64) = true := by
    rw [f64IsFinite_fneg]; exact hb
  rw [hsub_eq] at hfin ⊢
  have hres := fadd_props ha hnbFin hfin
  rw [f64ValRat_neg, ← Rat.sub_eq_add_neg] at hres
  exact hres

public theorem fsub_isNearestF64 {a b : BitVec 64} (ha : f64IsFinite a = true)
    (hb : f64IsFinite b = true) (hfin : f64IsFinite (f64Sub a b) = true) :
    IsNearestF64 (f64ValRat a - f64ValRat b) (f64Sub a b) := (fsub_props ha hb hfin).1

public theorem fsub_mixedRnErr {a b : BitVec 64} (ha : f64IsFinite a = true)
    (hb : f64IsFinite b = true) (hfin : f64IsFinite (f64Sub a b) = true) :
    MixedRnErr u64 eta64 (f64ValRat a - f64ValRat b) (f64ValRat (f64Sub a b)) :=
  (fsub_props ha hb hfin).2.1

public theorem fsub_exact_subnormal_relErr {a b : BitVec 64} (ha : f64IsFinite a = true)
    (hb : f64IsFinite b = true) (hfin : f64IsFinite (f64Sub a b) = true) :
    (f64ValRat (f64Sub a b) - (f64ValRat a - f64ValRat b)).abs ≤
      u64 * (f64ValRat a - f64ValRat b).abs := (fsub_props ha hb hfin).2.2

/-- Exact zero-cancellation characterization for IEEE-754 subtraction (`<= std3`):
for finite `a, b` with finite `f64Sub a b`,
`f64ValRat (f64Sub a b) = 0 ↔ f64ValRat a = f64ValRat b`.
(Direct corollary of Sterbenz/Hauser exact subnormal subtraction.) -/
public theorem fsub_eq_zero_iff_valRat_eq {a b : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (hfin : f64IsFinite (f64Sub a b) = true) :
    f64ValRat (f64Sub a b) = 0 ↔ f64ValRat a = f64ValRat b := by
  have herr := fsub_exact_subnormal_relErr ha hb hfin
  constructor
  · intro hz
    rw [hz, Rat.sub_eq_add_neg, Rat.zero_add, rat_abs_neg] at herr
    by_cases heq : f64ValRat a = f64ValRat b
    · exact heq
    · exfalso
      have hne : f64ValRat a - f64ValRat b ≠ 0 := fun h => heq (by
        have h1 := congrArg (· + f64ValRat b) h
        rwa [Rat.sub_add_cancel, Rat.zero_add] at h1)
      have hpos : 0 < (f64ValRat a - f64ValRat b).abs :=
        Rat.lt_iff_le_and_ne.mpr ⟨rat_abs_nonneg _, fun h => hne (r_abs_zero_eq h.symm)⟩
      have hlt : u64 * (f64ValRat a - f64ValRat b).abs < (f64ValRat a - f64ValRat b).abs := by
        have h := r_mul_lt_r r_u64_lt_one hpos; rwa [Rat.one_mul] at h
      exact Rat.not_le.mpr hlt herr
  · intro heq
    rw [heq, Rat.sub_self, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero, r_abs_zero,
      Rat.mul_zero] at herr
    exact r_abs_zero_eq (Rat.le_antisymm herr (rat_abs_nonneg _))

/-- **IEEE-754 Multiplication Properties (`<= std3`):** -/
public theorem fmul_props {a b : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (hfin : f64IsFinite (f64Mul a b) = true) :
    IsNearestF64 (f64ValRat a * f64ValRat b) (f64Mul a b) ∧
    MixedRnErr u64 eta64 (f64ValRat a * f64ValRat b) (f64ValRat (f64Mul a b)) := by
  have hfa : (unpackFloat .d a).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
  have hfb : (unpackFloat .d b).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
  have hva := unpacked_finite_val_eq a (unpackFloat .d a) rfl hfa
  have hvb := unpacked_finite_val_eq b (unpackFloat .d b) rfl hfb
  unfold f64Mul at hfin ⊢
  cases hua : unpackFloat .d a with
  | notANumber | infinity _ => rw [hua] at hfa; cases hfa
  | zero sa =>
    rw [hua] at hva; simp only [unpackedToRat?, Option.some.injEq] at hva
    cases hub : unpackFloat .d b with
    | notANumber | infinity _ => rw [hub] at hfb; cases hfb
    | zero sb | finite sb _ _ _ =>
      rw [hua, hub] at hfin; rw [show f64ValRat a * f64ValRat b = 0 by rw [← hva, Rat.zero_mul]]
      unfold UnpackedFloat.mul at hfin ⊢
      have hz := (pack_zero_props (sa * sb)).2.1
      exact ⟨hz ▸ isNearestF64_exact hfin, hz ▸ mixedRnErr_exact 0⟩
  | finite sa ma ea hma =>
    cases hub : unpackFloat .d b with
    | notANumber | infinity _ => rw [hub] at hfb; cases hfb
    | zero sb =>
      rw [hua, hub] at hfin; rw [hub] at hvb; simp only [unpackedToRat?, Option.some.injEq] at hvb
      rw [show f64ValRat a * f64ValRat b = 0 by rw [← hvb, Rat.mul_zero]]
      unfold UnpackedFloat.mul at hfin ⊢
      have hz := (pack_zero_props (sa * sb)).2.1
      exact ⟨hz ▸ isNearestF64_exact hfin, hz ▸ mixedRnErr_exact 0⟩
    | finite sb mb eb hmb =>
      rw [hua, hub] at hfin; rw [hua] at hva; rw [hub] at hvb
      simp only [unpackedToRat?, Option.some.injEq] at hva hvb
      have hle := mul_targetExponent_le hma hmb
        (unpacked_bounds_of_unpack a sa ma ea hma hua)
        (unpacked_bounds_of_unpack b sb mb eb hmb hub)
      have hprod : signRat (sa * sb) * (((ma * mb : Nat) : Rat) * pow2Z (ea + eb)) =
          f64ValRat a * f64ValRat b := by
        rw [← hva, ← hvb, signRat_mul, Rat.natCast_mul, pow2Z_add]; ac_rfl
      unfold UnpackedFloat.mul at hfin ⊢; rw [← hprod]
      exact ⟨roundWithAccuracy_isNearestF64 hle rfl hfin,
        roundWithAccuracy_mixedRnErr hle rfl hfin⟩

public theorem fmul_isNearestF64 {a b : BitVec 64} (ha : f64IsFinite a = true)
    (hb : f64IsFinite b = true) (hfin : f64IsFinite (f64Mul a b) = true) :
    IsNearestF64 (f64ValRat a * f64ValRat b) (f64Mul a b) := (fmul_props ha hb hfin).1

public theorem fmul_mixedRnErr {a b : BitVec 64} (ha : f64IsFinite a = true)
    (hb : f64IsFinite b = true) (hfin : f64IsFinite (f64Mul a b) = true) :
    MixedRnErr u64 eta64 (f64ValRat a * f64ValRat b) (f64ValRat (f64Mul a b)) :=
  (fmul_props ha hb hfin).2

/-- **IEEE-754 Fused Multiply-Add (`fma`) Properties (`<= std3`):**
For finite `a, b, c` with finite `f64Fma a b c`, proves `IsNearestF64` and `MixedRnErr` against
the exact rational value `f64ValRat a * f64ValRat b + f64ValRat c`. -/
public theorem ffma_props {a b c : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true) (hc : f64IsFinite c = true)
    (hfin : f64IsFinite (f64Fma a b c) = true) :
    IsNearestF64 (f64ValRat a * f64ValRat b + f64ValRat c) (f64Fma a b c) ∧
    MixedRnErr u64 eta64 (f64ValRat a * f64ValRat b + f64ValRat c) (f64ValRat (f64Fma a b c)) := by
  have hfa : (unpackFloat .d a).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
  have hfb : (unpackFloat .d b).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
  have hfc : (unpackFloat .d c).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
  have hva := unpacked_finite_val_eq a (unpackFloat .d a) rfl hfa
  have hvb := unpacked_finite_val_eq b (unpackFloat .d b) rfl hfb
  have hvc := unpacked_finite_val_eq c (unpackFloat .d c) rfl hfc
  unfold f64Fma at hfin ⊢
  cases hua : unpackFloat .d a with
  | notANumber | infinity _ => rw [hua] at hfa; cases hfa
  | zero sa =>
    rw [hua] at hva; simp only [unpackedToRat?, Option.some.injEq] at hva
    cases hub : unpackFloat .d b with
    | notANumber | infinity _ => rw [hub] at hfb; cases hfb
    | zero sb | finite sb _ _ _ =>
      cases huc : unpackFloat .d c with
      | notANumber | infinity _ => rw [huc] at hfc; cases hfc
      | zero sc =>
        rw [hua, hub, huc] at hfin; rw [huc] at hvc
        simp only [unpackedToRat?, Option.some.injEq] at hvc
        rw [show f64ValRat a * f64ValRat b + f64ValRat c = 0 by
          rw [← hva, ← hvc, Rat.zero_mul, Rat.add_zero]]
        unfold UnpackedFloat.fma at hfin ⊢
        have hz := (pack_zero_props (if sa * sb == sc then sc else .positive)).2.1
        have hzero : packFloat .d (if sa * sb == sc then .zero sc else .zero .positive) =
            packFloat .d (.zero (if sa * sb == sc then sc else .positive)) := by
          split <;> rfl
        rw [hzero] at hfin ⊢
        exact ⟨hz ▸ isNearestF64_exact hfin, hz ▸ mixedRnErr_exact 0⟩
      | finite sc mc ec hmc =>
        rw [hua, hub, huc] at hfin
        have hpack : packFloat .d (UnpackedFloat.fma .binary64
            (.zero sa) (unpackFloat .d b) (.finite sc mc ec hmc)) =
            packFloat .d (unpackFloat .d c) := by rw [hub, huc]; rfl
        rw [← hub] at hfin ⊢; rw [hpack] at hfin ⊢
        have hv : f64ValRat (packFloat .d (unpackFloat .d c)) =
            f64ValRat a * f64ValRat b + f64ValRat c := by
          rw [(pack_unpack_props hc).2, ← hva, Rat.zero_mul, Rat.zero_add]
        exact ⟨hv ▸ isNearestF64_exact hfin, hv ▸ mixedRnErr_exact _⟩
  | finite sa ma ea hma =>
    cases hub : unpackFloat .d b with
    | notANumber | infinity _ => rw [hub] at hfb; cases hfb
    | zero sb =>
      rw [hub] at hvb; simp only [unpackedToRat?, Option.some.injEq] at hvb
      cases huc : unpackFloat .d c with
      | notANumber | infinity _ => rw [huc] at hfc; cases hfc
      | zero sc =>
        rw [hua, hub, huc] at hfin; rw [huc] at hvc
        simp only [unpackedToRat?, Option.some.injEq] at hvc
        rw [show f64ValRat a * f64ValRat b + f64ValRat c = 0 by
          rw [← hvb, ← hvc, Rat.mul_zero, Rat.add_zero]]
        unfold UnpackedFloat.fma at hfin ⊢
        have hz := (pack_zero_props (if sa * sb == sc then sc else .positive)).2.1
        have hzero : packFloat .d (if sa * sb == sc then .zero sc else .zero .positive) =
            packFloat .d (.zero (if sa * sb == sc then sc else .positive)) := by
          split <;> rfl
        rw [hzero] at hfin ⊢
        exact ⟨hz ▸ isNearestF64_exact hfin, hz ▸ mixedRnErr_exact 0⟩
      | finite sc mc ec hmc =>
        rw [hua, hub, huc] at hfin
        have hpack : packFloat .d (UnpackedFloat.fma .binary64
            (.finite sa ma ea hma) (.zero sb) (.finite sc mc ec hmc)) =
            packFloat .d (unpackFloat .d c) := by rw [huc]; rfl
        rw [hpack] at hfin ⊢
        have hv : f64ValRat (packFloat .d (unpackFloat .d c)) =
            f64ValRat a * f64ValRat b + f64ValRat c := by
          rw [(pack_unpack_props hc).2, ← hvb, Rat.mul_zero, Rat.zero_add]
        exact ⟨hv ▸ isNearestF64_exact hfin, hv ▸ mixedRnErr_exact _⟩
    | finite sb mb eb hmb =>
      cases huc : unpackFloat .d c with
      | notANumber | infinity _ => rw [huc] at hfc; cases hfc
      | zero sc =>
        rw [hua, hub, huc] at hfin; rw [hua] at hva; rw [hub] at hvb; rw [huc] at hvc
        simp only [unpackedToRat?, Option.some.injEq] at hva hvb hvc
        have hle := mul_targetExponent_le hma hmb
          (unpacked_bounds_of_unpack a sa ma ea hma hua)
          (unpacked_bounds_of_unpack b sb mb eb hmb hub)
        have hprod : signRat (sa * sb) * (((ma * mb : Nat) : Rat) * pow2Z (ea + eb)) =
            f64ValRat a * f64ValRat b + f64ValRat c := by
          rw [← hva, ← hvb, ← hvc, signRat_mul, Rat.natCast_mul, pow2Z_add, Rat.add_zero]; ac_rfl
        unfold UnpackedFloat.fma at hfin ⊢; rw [← hprod]
        exact ⟨roundWithAccuracy_isNearestF64 hle rfl hfin,
          roundWithAccuracy_mixedRnErr hle rfl hfin⟩
      | finite sc mc ec hmc =>
        rw [hua, hub, huc] at hfin; rw [hua] at hva; rw [hub] at hvb; rw [huc] at hvc
        simp only [unpackedToRat?, Option.some.injEq] at hva hvb hvc
        unfold UnpackedFloat.fma UnpackedFloat.decreaseExponent at hfin ⊢; dsimp only at hfin ⊢
        let se := min (ea + eb) ec
        let mant : Int :=
          (sa * sb).apply ((ma * mb) <<< (ea + eb - se).toNat) +
          sc.apply (mc <<< (ec - se).toNat)
        have hsum_eq : (mant : Rat) * pow2Z se = f64ValRat a * f64ValRat b + f64ValRat c := by
          dsimp only [mant]
          rw [Rat.intCast_add, signRat_apply, signRat_apply, ← hva, ← hvb, ← hvc]
          have h1 := shiftLeft_pow2Z (ma * mb) (ea + eb) se (Int.min_le_left _ _)
          have h2 := shiftLeft_pow2Z mc ec se (Int.min_le_right _ _)
          rw [Rat.add_mul, Rat.mul_assoc, Rat.mul_assoc, h1, h2, signRat_mul, Rat.natCast_mul,
            pow2Z_add]
          congr 1
          · ac_rfl
          · rw [← Rat.mul_assoc]
        have ⟨h1, h2, _⟩ := normalize_props mant se .positive hfin
        rw [hsum_eq] at h1 h2; exact ⟨h1, h2⟩

public theorem ffma_isNearestF64 {a b c : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true) (hc : f64IsFinite c = true)
    (hfin : f64IsFinite (f64Fma a b c) = true) :
    IsNearestF64 (f64ValRat a * f64ValRat b + f64ValRat c) (f64Fma a b c) :=
  (ffma_props ha hb hc hfin).1

public theorem ffma_mixedRnErr {a b c : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true) (hc : f64IsFinite c = true)
    (hfin : f64IsFinite (f64Fma a b c) = true) :
    MixedRnErr u64 eta64 (f64ValRat a * f64ValRat b + f64ValRat c) (f64ValRat (f64Fma a b c)) :=
  (ffma_props ha hb hc hfin).2

/-- **IEEE-754 Division Properties (`<= std3`):** -/
public theorem fdiv_props {a b : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true) (hb0 : f64ValRat b ≠ 0)
    (hfin : f64IsFinite (f64Div a b) = true) :
    IsNearestF64 (f64ValRat a / f64ValRat b) (f64Div a b) ∧
    MixedRnErr u64 eta64 (f64ValRat a / f64ValRat b) (f64ValRat (f64Div a b)) := by
  have hfa : (unpackFloat .d a).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
  have hfb : (unpackFloat .d b).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
  have hva := unpacked_finite_val_eq a (unpackFloat .d a) rfl hfa
  have hvb := unpacked_finite_val_eq b (unpackFloat .d b) rfl hfb
  unfold f64Div at hfin ⊢
  cases hub : unpackFloat .d b with
  | notANumber | infinity _ => rw [hub] at hfb; cases hfb
  | zero sb =>
    rw [hub] at hvb; simp only [unpackedToRat?, Option.some.injEq] at hvb
    exact absurd hvb.symm hb0
  | finite sb mb eb hmb =>
    rw [hub] at hvb; simp only [unpackedToRat?, Option.some.injEq] at hvb
    cases hua : unpackFloat .d a with
    | notANumber | infinity _ => rw [hua] at hfa; cases hfa
    | zero sa =>
      rw [hua] at hva; rw [hua, hub] at hfin; simp only [unpackedToRat?, Option.some.injEq] at hva
      unfold UnpackedFloat.div at hfin ⊢
      have hz := (pack_zero_props (sa / sb)).2.1
      rw [show f64ValRat a / f64ValRat b = 0 by rw [← hva, Rat.div_def, Rat.zero_mul]]
      exact ⟨hz ▸ isNearestF64_exact hfin, hz ▸ mixedRnErr_exact 0⟩
    | finite sa ma ea hma =>
      rw [hua] at hva; rw [hua, hub] at hfin; simp only [unpackedToRat?, Option.some.injEq] at hva
      unfold UnpackedFloat.div UnpackedFloat.divCore at hfin ⊢
      dsimp only at hfin ⊢
      let te := min (ea - eb)
        (Format.binary64.targetExponent (totalExponent ma ea - totalExponent mb eb))
      let sh := (ea - eb - te).toNat; let m := ma <<< sh
      let q := m / mb; let rem := m % mb
      let acc := UnpackedFloat.accuracyOfFraction rem mb
      have hsh_eq : te + (sh : Int) = ea - eb := int_add_toNat_sub (Int.min_le_left _ _)
      have hte_le : te ≤ Format.binary64.targetExponent (totalExponent q te) := by
        by_cases hsub : totalExponent ma ea - totalExponent mb eb - 53 < -1074
        · have hte_min : Format.binary64.targetExponent
              (totalExponent ma ea - totalExponent mb eb) = -1074 := by
            dsimp only [Format.targetExponent, Format.minExponent, Format.mantissaBits,
              Format.binary64]
            exact Int.max_eq_right (Int.le_of_lt hsub)
          have hte_le_min : te ≤ -1074 := by rw [← hte_min]; exact Int.min_le_right _ _
          rw [targetExponent_b64]
          exact Int.le_trans hte_le_min (Int.le_max_right _ _)
        · have hte_bnd : te ≤ (ma.log2 : Int) - (mb.log2 : Int) + (ea - eb) - 53 := by
            have h1 := Int.min_le_right (ea - eb)
              (Format.binary64.targetExponent (totalExponent ma ea - totalExponent mb eb))
            have hte_eq : Format.binary64.targetExponent
                (totalExponent ma ea - totalExponent mb eb) =
                (ma.log2 : Int) - (mb.log2 : Int) + (ea - eb) - 53 := by
              dsimp only [Format.targetExponent, Format.minExponent, Format.mantissaBits,
                Format.binary64]
              change max (totalExponent ma ea - totalExponent mb eb - 53) (-1074) = _
              rw [Int.max_eq_left (Int.not_lt.mp hsub)]
              dsimp only [totalExponent]
              simp only [Int.sub_eq_add_neg, Int.neg_add]
              rw [show (ma.log2 : Int) + 1 + ea + (-(mb.log2 : Int) + -(1 : Int) + -eb) +
                  -(53 : Int) =
                  ((ma.log2 : Int) + -(mb.log2 : Int) + (ea + -eb) + -(53 : Int)) +
                  (1 + -(1 : Int)) by ac_rfl, Int.add_right_neg, Int.add_zero]
            exact Int.le_trans h1 (Int.le_of_eq hte_eq)
          have hsh_ge : mb.log2 + 53 ≤ ma.log2 + sh := by
            rw [← hsh_eq] at hte_bnd
            have h1 := Int.add_le_add_right hte_bnd ((mb.log2 : Int) + 53 + -te)
            rw [show te + ((mb.log2 : Int) + 53 + -te) =
                (te + -te) + ((mb.log2 : Int) + 53) by ac_rfl,
              Int.add_right_neg, Int.zero_add] at h1
            simp only [Int.sub_eq_add_neg] at h1
            rw [show (ma.log2 : Int) + -(mb.log2 : Int) + (te + (sh : Int)) + -(53 : Int) +
                ((mb.log2 : Int) + 53 + -te) =
                ((ma.log2 : Int) + (sh : Int)) +
                ((-(mb.log2 : Int) + (mb.log2 : Int)) + (-(53 : Int) + 53) + (te + -te))
                by ac_rfl,
              Int.add_left_neg, Int.add_left_neg, Int.add_right_neg, Int.add_zero, Int.add_zero,
              Int.add_zero] at h1
            exact Int.ofNat_le.mp (by rw [Int.natCast_add, Int.natCast_add]; exact h1)
          have hm_ge : 2 ^ 52 * mb ≤ m := by
            have hp1 := Nat.pow_le_pow_right (n := 2) (by decide) hsh_ge
            have hp2 : 2 ^ (mb.log2 + 53) = 2 ^ 52 * 2 ^ (mb.log2 + 1) := by
              rw [← Nat.pow_add]; congr 1
              rw [show 52 + (mb.log2 + 1) = mb.log2 + (52 + 1) by ac_rfl]
            have hmul1 : 2 ^ (ma.log2 + sh) ≤ ma * 2 ^ sh := by
              rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ (Nat.log2_self_le (Nat.ne_of_gt hma))
            have hmul2 := Nat.mul_le_mul_left (2 ^ 52) (Nat.le_of_lt (Nat.lt_log2_self (n := mb)))
            rw [show m = ma * 2 ^ sh from Nat.shiftLeft_eq _ _]
            exact Nat.le_trans hmul2 (by rw [← hp2]; exact Nat.le_trans hp1 hmul1)
          have hq_ge : 2 ^ 52 ≤ q := (Nat.le_div_iff_mul_le hmb).mpr hm_ge
          have hq_pos := Nat.lt_of_lt_of_le (Nat.two_pow_pos 52) hq_ge
          exact int_le_targetExponent_of_log2_ge
            ((Nat.le_log2 (Nat.ne_of_gt hq_pos)).mpr hq_ge)
      let x : Rat := ((ma : Rat) * pow2Z ea) / ((mb : Rat) * pow2Z eb)
      have hmb_pos : (0 : Rat) < (mb : Rat) := Rat.natCast_pos.mpr hmb
      have hmb_ne : (mb : Rat) ≠ 0 := Rat.ne_of_gt hmb_pos
      have hdiv_pow : pow2Z ea / pow2Z eb = pow2Z (ea - eb) :=
        r_div_eq_of_eq_mul (Rat.ne_of_gt (pow2Z_pos eb)) (by rw [← pow2Z_add, Int.sub_add_cancel])
      have hx_eq : x = ((m : Rat) / (mb : Rat)) * pow2Z te := by
        dsimp only [x, m]; rw [Nat.shiftLeft_eq, Rat.natCast_mul, ← pow2Z_ofNat_eq sh]
        have hpe : pow2Z (ea - eb) = pow2Z (sh : Int) * pow2Z te := by
          rw [← pow2Z_add, Int.add_comm, hsh_eq]
        rw [← r_div_mul_div hmb_ne (Rat.ne_of_gt (pow2Z_pos eb)), hdiv_pow, hpe,
          Rat.div_def, Rat.div_def]; ac_rfl
      have hbr : AccBracket q te acc x := by
        rw [hx_eq]
        have hdm : (m : Rat) = (q : Rat) * (mb : Rat) + (rem : Rat) := by
          conv => lhs; rw [(Nat.div_add_mod m mb).symm]
          rw [Rat.natCast_add, Rat.natCast_mul, Rat.mul_comm]
        have hpt := pow2Z_pos te; have hrem_lt := Nat.mod_lt m hmb
        rw [show (m : Rat) / (mb : Rat) = (q : Rat) + (rem : Rat) / (mb : Rat) by
          rw [hdm, r_add_div, Rat.mul_div_cancel hmb_ne]]
        unfold acc UnpackedFloat.accuracyOfFraction
        by_cases hr0 : rem = 0
        · simp only [hr0, ↓reduceIte, AccBracket]
          rw [show ((0 : Nat) : Rat) = 0 from rfl, Rat.div_def, Rat.zero_mul, Rat.add_zero]
        · simp only [hr0, ↓reduceIte]
          have hr_pos : 0 < rem := Nat.pos_of_ne_zero hr0
          have hfrac_pos := rat_div_pos (Rat.natCast_pos.mpr hr_pos) hmb_pos
          have hfrac_lt1 : (rem : Rat) / (mb : Rat) < 1 := by
            have hsub := rat_div_pos (r_sub_pos (Rat.natCast_lt_natCast.mpr hrem_lt)) hmb_pos
            rw [r_sub_div, Rat.div_def (mb : Rat), Rat.mul_inv_cancel _ hmb_ne] at hsub
            exact r_lt_of_sub_pos hsub
          have h2mb_pos : (0 : Rat) < 2 * (mb : Rat) := rat_mul_pos (by decide) hmb_pos
          have hmb_2mb : (mb : Rat) / (2 * (mb : Rat)) = 1 / 2 := r_div_two_mul hmb_ne
          have h2r_2mb : (2 * (rem : Rat)) / (2 * (mb : Rat)) = (rem : Rat) / (mb : Rat) :=
            r_div_cancel_l hmb_ne (by decide)
          by_cases hlt : 2 * rem < mb
          · rw [show compare (2 * rem) mb = .lt by
              simp only [Ord.compare, compareOfLessAndEq, hlt, ↓reduceIte]]
            unfold AccBracket
            have h2r : 2 * (rem : Rat) < (mb : Rat) := by
              have := Rat.natCast_lt_natCast.mpr hlt; rwa [Rat.natCast_mul] at this
            have hsub := rat_div_pos (r_sub_pos h2r) h2mb_pos
            rw [r_sub_div, hmb_2mb, h2r_2mb] at hsub
            exact ⟨r_mul_lt_r (r_lt_add_r hfrac_pos) hpt,
              r_mul_lt_r (r_add_lt_l (r_lt_of_sub_pos hsub)) hpt⟩
          · by_cases heq2 : 2 * rem = mb
            · rw [show compare (2 * rem) mb = .eq by
                simp only [Ord.compare, compareOfLessAndEq, heq2, Nat.lt_irrefl, ↓reduceIte]]
              unfold AccBracket
              have h2r : 2 * (rem : Rat) = (mb : Rat) := by
                have := congrArg (fun n : Nat => (n : Rat)) heq2; rwa [Rat.natCast_mul] at this
              have hhalf : (rem : Rat) / (mb : Rat) = 1 / 2 := by
                rw [← h2r]
                exact r_div_two_mul (Rat.ne_of_gt (Rat.natCast_pos.mpr hr_pos))
              rw [hhalf]
            · rw [show compare (2 * rem) mb = .gt by
                simp only [Ord.compare, compareOfLessAndEq, hlt, heq2, ↓reduceIte]]
              unfold AccBracket
              have hgt : mb < 2 * rem := Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (Ne.symm heq2)
              have h2r : (mb : Rat) < 2 * (rem : Rat) := by
                have := Rat.natCast_lt_natCast.mpr hgt; rwa [Rat.natCast_mul] at this
              have hsub := rat_div_pos (r_sub_pos h2r) h2mb_pos
              rw [r_sub_div, h2r_2mb, hmb_2mb] at hsub
              exact ⟨r_mul_lt_r (r_add_lt_l (r_lt_of_sub_pos hsub)) hpt,
                r_mul_lt_r (r_add_lt_l hfrac_lt1) hpt⟩
      have hquot : signRat (sa / sb) * x = f64ValRat a / f64ValRat b := by
        rw [← hva, ← hvb, signRat_div]; dsimp only [x]
        have hsb_sq : signRat sb * signRat sb = 1 := by
          cases sb
          · unfold signRat; rw [Rat.neg_mul, Rat.one_mul, Rat.neg_neg]
          · unfold signRat; rw [Rat.one_mul]
        have hsb_ne : signRat sb ≠ 0 := by cases sb <;> decide
        have hden_ne : (mb : Rat) * pow2Z eb ≠ 0 :=
          Rat.ne_of_gt (rat_mul_pos hmb_pos (pow2Z_pos eb))
        have hb_ne : signRat sb * (mb : Rat) * pow2Z eb ≠ 0 := by
          rw [Rat.mul_assoc]; exact r_mul_ne_zero hsb_ne hden_ne
        refine (r_div_eq_of_eq_mul hb_ne ?_).symm
        rw [show signRat sa * signRat sb *
              (((ma : Rat) * pow2Z ea) / ((mb : Rat) * pow2Z eb)) *
              (signRat sb * (mb : Rat) * pow2Z eb) =
            signRat sa * (signRat sb * signRat sb) *
              (((ma : Rat) * pow2Z ea) / ((mb : Rat) * pow2Z eb) * ((mb : Rat) * pow2Z eb))
            by ac_rfl,
          hsb_sq, Rat.mul_one, r_div_mul_cancel hden_ne, Rat.mul_assoc]
      rw [← hquot]
      exact ⟨roundWithAccuracy_isNearestF64 hte_le hbr hfin,
        roundWithAccuracy_mixedRnErr hte_le hbr hfin⟩

public theorem fdiv_isNearestF64 {a b : BitVec 64} (ha : f64IsFinite a = true)
    (hb : f64IsFinite b = true) (hb0 : f64ValRat b ≠ 0) (hfin : f64IsFinite (f64Div a b) = true) :
    IsNearestF64 (f64ValRat a / f64ValRat b) (f64Div a b) := (fdiv_props ha hb hb0 hfin).1

public theorem fdiv_mixedRnErr {a b : BitVec 64} (ha : f64IsFinite a = true)
    (hb : f64IsFinite b = true) (hb0 : f64ValRat b ≠ 0) (hfin : f64IsFinite (f64Div a b) = true) :
    MixedRnErr u64 eta64 (f64ValRat a / f64ValRat b) (f64ValRat (f64Div a b)) :=
  (fdiv_props ha hb hb0 hfin).2

/-- **IEEE-754 `uitofp` & `sitofp` Properties (`<= std3`):** -/
public theorem ofInt_props (z : Int) (hfin : f64IsFinite (f64OfInt z) = true) :
    IsNearestF64 (z : Rat) (f64OfInt z) ∧
    MixedRnErr u64 eta64 (z : Rat) (f64ValRat (f64OfInt z)) := by
  have ⟨h1, h2, _⟩ := normalize_props z 0 .positive hfin
  rw [pow2Z_zero, Rat.mul_one] at h1 h2; exact ⟨h1, h2⟩

public theorem uitofp_isNearestF64 {n : Nat} (a : BitVec n)
    (hfin : f64IsFinite (f64OfInt a.toNat) = true) :
    IsNearestF64 (a.toNat : Rat) (f64OfInt a.toNat) := (ofInt_props (a.toNat : Int) hfin).1

public theorem uitofp_mixedRnErr {n : Nat} (a : BitVec n)
    (hfin : f64IsFinite (f64OfInt a.toNat) = true) :
    MixedRnErr u64 eta64 (a.toNat : Rat) (f64ValRat (f64OfInt a.toNat)) :=
  (ofInt_props (a.toNat : Int) hfin).2

/-- Exactness of `(f64)k` for every `k < 2 ^ 53`. -/
public theorem uitofp64_exact_lt_2_53 (k : Nat) (hk : k < 2 ^ 53) :
    f64IsFinite (f64OfInt (k : Int)) = true ∧ f64ValRat (f64OfInt (k : Int)) = (k : Rat) := by
  unfold f64OfInt UnpackedFloat.ofInt UnpackedFloat.normalize
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · rw [show compare ((0 : Nat) : Int) 0 = .eq from rfl]
    exact ⟨(pack_zero_props .positive).1, (pack_zero_props .positive).2.1⟩
  · rw [show compare (k : Int) 0 = .gt by
      simp only [Ord.compare, compareOfLessAndEq,
        Int.not_lt.mpr (Int.natCast_nonneg k),
        show (k : Int) ≠ 0 from fun h => Nat.ne_of_gt hpos (Int.ofNat.inj h), ↓reduceIte]]
    have hlog : k.log2 ≤ 52 := Nat.le_of_lt_succ ((Nat.log2_lt (Nat.ne_of_gt hpos)).mpr hk)
    let sh := 52 - k.log2; let m' := k * 2 ^ sh; let e' : Int := -(sh : Int)
    have he'_ge : -1074 ≤ e' :=
      Int.neg_le_neg (Int.ofNat_le.mpr (Nat.le_trans (Nat.sub_le 52 _) (by decide)))
    have he'_le : e' ≤ 971 :=
      Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg sh)) (by decide)
    have hte0 : Format.binary64.targetExponent (totalExponent k 0) = e' := by
      rw [targetExponent_b64, Int.add_zero]
      have hsub : (k.log2 : Int) - 52 = e' := by
        dsimp only [e', sh]; rw [Int.ofNat_sub hlog, Int.neg_sub]; rfl
      rw [hsub]; exact Int.max_eq_left he'_ge
    have hm'_pos : 0 < m' := Nat.mul_pos hpos (Nat.two_pow_pos sh)
    have hlog' : m'.log2 = 52 := by
      rw [log2_mul_two_pow hpos sh]; exact Nat.add_sub_of_le hlog
    have hte' : Format.binary64.targetExponent (totalExponent m' e') = e' := by
      rw [targetExponent_b64, hlog']
      change max ((52 : Int) + e' - 52) (-1074) = e'
      have hsub : (52 : Int) + e' - 52 = e' := by
        rw [Int.sub_eq_add_neg, show (52 : Int) + e' + -(52 : Int) =
          (52 + -(52 : Int)) + e' by ac_rfl, Int.add_right_neg, Int.zero_add]
      rw [hsub]; exact Int.max_eq_left he'_ge
    have hround :
        UnpackedFloat.round .binary64 .positive k 0 = .finite .positive m' e' hm'_pos := by
      dsimp only [UnpackedFloat.round, UnpackedFloat.decreaseExponent]; rw [hte0]
      rw [show (0 - e').toNat = sh by dsimp only [e']; rw [Int.zero_sub, Int.neg_neg]; rfl,
        Nat.shiftLeft_eq, show (0 : Int) - (sh : Int) = e' by dsimp only [e']; rw [Int.zero_sub]]
      unfold UnpackedFloat.roundWithAccuracy
      have hst : UnpackedFloat.shiftToTargetExponent .binary64 m' e' .exact =
          (UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy m' .exact, e') := by
        dsimp only [UnpackedFloat.shiftToTargetExponent, UnpackedFloat.shiftToExponent]
        rw [hte', Int.sub_self, Int.toNat_zero, Int.ofNat_zero, Int.add_zero]; rfl
      rw [hst]; dsimp only
      have hrm :
          (UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy m' .exact).roundedMantissa =
          m' := rfl
      rw [hrm, hst]; dsimp only [UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy]
      simp only [Nat.ne_of_gt hm'_pos, ↓reduceDIte]
    have hto : (k : Int).toNat = k := rfl; rw [hto, hround]
    have hm'_ge : 2 ^ 52 ≤ m' :=
      (Nat.le_log2 (Nat.ne_of_gt hm'_pos)).mp (by rw [hlog']; exact Nat.le_refl 52)
    have hm'_lt : m' < 2 ^ 53 :=
      (Nat.log2_lt (Nat.ne_of_gt hm'_pos)).mp (by rw [hlog']; decide)
    have hfin := pack_canonical_isFinite .positive m' e' hm'_pos
      (Or.inr ⟨hm'_ge, hm'_lt, he'_ge, he'_le⟩)
    have hval := (pack_canonical_fields .positive m' e' hm'_pos
      (Or.inr ⟨hm'_ge, hm'_lt, he'_ge⟩) hfin).1
    refine ⟨hfin, ?_⟩
    rw [hval]; dsimp only [signRat, m', e']; rw [Rat.natCast_mul, ← pow2Z_ofNat_eq sh]
    have h1 : pow2Z (sh : Int) * pow2Z (-(sh : Int)) = 1 := by
      rw [← pow2Z_add, Int.add_right_neg, pow2Z_zero]
    rw [Rat.one_mul, Rat.mul_assoc, h1, Rat.mul_one]

/-! ### Zero-`Real` Exact Rational Square-Root Bracketing (`sqrt_bracket_rat`) -/

/-- Squared rational bracket predicate matching `UnpackedFloat.sqrtCore` (zero `Real`!). -/
@[expose] public def SqAccBracket (k : Nat) (e : Int)
    (acc : UnpackedFloat.Accuracy) (y : Rat) : Prop :=
  match acc with
  | .exact => y = ratSq ((k : Rat) * pow2Z e)
  | .inexact .lt =>
      ratSq ((k : Rat) * pow2Z e) < y ∧ y < ratSq (((k : Rat) + 1 / 2) * pow2Z e)
  | .inexact .eq => y = ratSq (((k : Rat) + 1 / 2) * pow2Z e)
  | .inexact .gt =>
      ratSq (((k : Rat) + 1 / 2) * pow2Z e) < y ∧ y < ratSq (((k : Rat) + 1) * pow2Z e)

private theorem ratSq_lt_of_nonneg_lt {a b : Rat} (ha : 0 ≤ a) (hab : a < b) :
    ratSq a < ratSq b := by
  unfold ratSq
  have hbp : 0 < b + a := r_lt_le (r_le_lt ha hab) (r_le_add_r ha)
  have hp := rat_mul_pos (r_sub_pos hab) hbp
  have hdiff : (b - a) * (b + a) = b * b - a * a := by
    rw [r_sub_mul, Rat.mul_add, Rat.mul_add, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add,
      show b * b + b * a + (-(a * b) + -(a * a)) =
        b * b + -(a * a) + (a * b + -(a * b)) by ac_rfl,
      Rat.add_neg_cancel, Rat.add_zero]
  rw [hdiff] at hp; exact r_lt_of_sub_pos hp

theorem SqAccBracket_bounds {k : Nat} {e : Int} {acc : UnpackedFloat.Accuracy} {y : Rat}
    (h : SqAccBracket k e acc y) :
    ratSq ((k : Rat) * pow2Z e) ≤ y ∧ y ≤ ratSq (((k : Rat) + 1) * pow2Z e) := by
  have hp := pow2Z_pos e; have hk := Rat.natCast_nonneg (a := k)
  have h1 := ratSq_lt_of_nonneg_lt (Rat.mul_nonneg hk (Rat.le_of_lt hp))
    (r_mul_lt_r (r_lt_add_r r_half_pos) hp)
  have h2 := ratSq_lt_of_nonneg_lt
    (Rat.mul_nonneg (Rat.add_nonneg hk (Rat.le_of_lt r_half_pos)) (Rat.le_of_lt hp))
    (r_mul_lt_r (r_add_lt_l r_half_lt_one) hp)
  cases acc with
  | exact => unfold SqAccBracket at h; rw [h]; exact ⟨Rat.le_refl, Rat.le_of_lt (r_lt_tr h1 h2)⟩
  | inexact o =>
    cases o <;> unfold SqAccBracket at h
    · exact ⟨Rat.le_of_lt h.1, Rat.le_of_lt (r_lt_tr h.2 h2)⟩
    · rw [h]; exact ⟨Rat.le_of_lt h1, Rat.le_of_lt h2⟩
    · exact ⟨Rat.le_of_lt (r_lt_tr h1 h.1), Rat.le_of_lt h.2⟩

theorem SqAccBracket_shiftRightOne (em : UnpackedFloat.ExtendedMantissa) (e : Int) (y : Rat)
    (h : SqAccBracket em.mantissa e em.accuracy y) :
    SqAccBracket em.shiftRightOne.mantissa (e + 1) em.shiftRightOne.accuracy y := by
  rcases em with ⟨m, rb, sb⟩
  let q : Rat := ((m / 2 : Nat) : Rat)
  have hp := pow2Z_pos e; have hq_nn : 0 ≤ q := Rat.natCast_nonneg
  have hq : (m : Rat) = 2 * q + ((m % 2 : Nat) : Rat) := by
    conv => lhs; rw [(Nat.div_add_mod m 2).symm]
    rw [Rat.natCast_add, Rat.natCast_mul]; rfl
  have h2q_nn : 0 ≤ 2 * q := Rat.mul_nonneg (by decide) hq_nn
  have hq_half : (q + 1 / 2) * (2 * pow2Z e) = (2 * q + 1) * pow2Z e := by
    rw [Rat.add_mul, show q * (2 * pow2Z e) = (2 * q) * pow2Z e by ac_rfl,
      ← Rat.mul_assoc, Rat.mul_comm (1 / 2 : Rat) 2, r_two_mul_half, Rat.one_mul,
      Rat.add_mul, Rat.one_mul]
  unfold UnpackedFloat.ExtendedMantissa.shiftRightOne
  rcases Nat.mod_two_eq_zero_or_one m with hr0 | hr1
  · have hrb : (m % 2 != 0) = false := by rw [hr0]; rfl
    have hmq : (m : Rat) = 2 * q := by
      rw [hq, hr0, show ((0 : Nat) : Rat) = 0 from rfl, Rat.add_zero]
    have hlt1 := ratSq_lt_of_nonneg_lt (Rat.mul_nonneg h2q_nn (Rat.le_of_lt hp))
      (r_mul_lt_r (r_lt_add_r r_half_pos) hp)
    have hlt2 := ratSq_lt_of_nonneg_lt
      (Rat.mul_nonneg (Rat.add_nonneg h2q_nn (Rat.le_of_lt r_half_pos)) (Rat.le_of_lt hp))
      (r_mul_lt_r (r_add_lt_l r_half_lt_one) hp)
    have he1 : q * (2 * pow2Z e) = (2 * q) * pow2Z e := by ac_rfl
    cases rb <;> cases sb <;>
      simp only [UnpackedFloat.ExtendedMantissa.accuracy, SqAccBracket, hrb, pow2Z_add_one,
        Bool.false_or, Bool.true_or] at h ⊢ <;>
      rw [hmq] at h <;> rw [show ((m / 2 : Nat) : Rat) = q from rfl, he1]
    · exact h
    · rw [hq_half]; exact ⟨h.1, r_lt_tr h.2 hlt2⟩
    · rw [hq_half, h]; exact ⟨hlt1, hlt2⟩
    · rw [hq_half]; exact ⟨r_lt_tr hlt1 h.1, h.2⟩
  · have hrb : (m % 2 != 0) = true := by rw [hr1]; rfl
    have hmq : (m : Rat) = 2 * q + 1 := by rw [hq, hr1]; rfl
    have h2q1_nn : 0 ≤ 2 * q + 1 := Rat.add_nonneg h2q_nn (by decide)
    have hlt1 := ratSq_lt_of_nonneg_lt (Rat.mul_nonneg h2q1_nn (Rat.le_of_lt hp))
      (r_mul_lt_r (r_lt_add_r r_half_pos) hp)
    have hlt2 := ratSq_lt_of_nonneg_lt
      (Rat.mul_nonneg (Rat.add_nonneg h2q1_nn (Rat.le_of_lt r_half_pos)) (Rat.le_of_lt hp))
      (r_mul_lt_r (r_add_lt_l r_half_lt_one) hp)
    have he2 : (q + 1) * (2 * pow2Z e) = (2 * q + 1 + 1) * pow2Z e := by
      rw [Rat.add_mul, Rat.one_mul, Rat.add_mul, Rat.add_mul, Rat.one_mul,
        show q * (2 * pow2Z e) = (2 * q) * pow2Z e by ac_rfl, Rat.add_assoc,
        show 2 * pow2Z e = pow2Z e + pow2Z e by rw [← r_one_add_one, Rat.add_mul, Rat.one_mul]]
    cases rb <;> cases sb <;>
      simp only [UnpackedFloat.ExtendedMantissa.accuracy, SqAccBracket, hrb, pow2Z_add_one,
        Bool.false_or, Bool.true_or] at h ⊢ <;>
      rw [hmq] at h <;> rw [show ((m / 2 : Nat) : Rat) = q from rfl, hq_half]
    · exact h
    · rw [he2]; exact ⟨h.1, r_lt_tr h.2 hlt2⟩
    · rw [he2, h]; exact ⟨hlt1, hlt2⟩
    · rw [he2]; exact ⟨r_lt_tr hlt1 h.1, h.2⟩

theorem SqAccBracket_shiftRight (em : UnpackedFloat.ExtendedMantissa) (e : Int) (y : Rat)
    (h : SqAccBracket em.mantissa e em.accuracy y) :
    ∀ k : Nat, SqAccBracket (em >>> k).mantissa (e + k) (em >>> k).accuracy y
  | 0 => by rw [Int.ofNat_zero, Int.add_zero]; exact h
  | k + 1 => by
    have hstep :=
      SqAccBracket_shiftRightOne (em >>> k) (e + k) y (SqAccBracket_shiftRight em e y h k)
    rwa [show (e + (k : Int)) + 1 = e + ((k + 1 : Nat) : Int) by
      rw [Int.natCast_add, Int.add_assoc]; rfl] at hstep

/-- **Zero-`Real` Square-Root Outward Bracketing Theorem (`<= std3`):**
For ANY finite `x ≥ 0` and finite `r = f64Sqrt x`: `0 ≤ f64ValRat r`,
`ratSq (f64ValRat (f64NextDn r)) ≤ f64ValRat x` (when finite & `≥ 0`), and
`f64ValRat x ≤ ratSq (f64ValRat (f64NextUp r))` (when finite). -/
public theorem sqrt_bracket_rat {x : BitVec 64}
    (hxFin : f64IsFinite x = true) (hxNN : 0 ≤ f64ValRat x)
    (hrFin : f64IsFinite (f64Sqrt x) = true) :
    0 ≤ f64ValRat (f64Sqrt x) ∧
    (f64IsFinite (f64NextDn (f64Sqrt x)) = true → 0 ≤ f64ValRat (f64NextDn (f64Sqrt x)) →
      ratSq (f64ValRat (f64NextDn (f64Sqrt x))) ≤ f64ValRat x) ∧
    (f64IsFinite (f64NextUp (f64Sqrt x)) = true →
      f64ValRat x ≤ ratSq (f64ValRat (f64NextUp (f64Sqrt x)))) := by
  have hfx : (unpackFloat .d x).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
  have hvx := unpacked_finite_val_eq x (unpackFloat .d x) rfl hfx
  unfold f64Sqrt at hrFin ⊢
  cases hux : unpackFloat .d x with
  | notANumber | infinity _ => rw [hux] at hfx; cases hfx
  | zero sx =>
    rw [hux] at hvx hrFin; simp only [unpackedToRat?, Option.some.injEq] at hvx
    unfold UnpackedFloat.sqrt at hrFin ⊢
    have hr0 := (pack_zero_props sx).2.1; rw [← hvx]
    refine ⟨by rw [hr0]; decide, fun hdnFin hdnNN => ?_, fun _ => ratSq_nonneg _⟩
    have hlt := f64NextDn_lt_valRat hrFin hdnFin; rw [hr0] at hlt
    exact absurd hdnNN (Rat.not_le.mpr hlt)
  | finite sx m e hm =>
    rw [hux] at hvx hrFin; simp only [unpackedToRat?, Option.some.injEq] at hvx
    cases sx with
    | negative =>
      have hp := rat_mul_pos (Rat.natCast_pos.mpr hm) (pow2Z_pos e)
      rw [← hvx] at hxNN; unfold signRat at hxNN
      rw [Rat.mul_assoc, Rat.neg_mul, Rat.one_mul] at hxNN
      have hlt : -((m : Rat) * pow2Z e) < 0 :=
        r_lt_of_sub_pos (by rwa [Rat.sub_eq_add_neg, Rat.zero_add, Rat.neg_neg])
      exact absurd hxNN (Rat.not_le.mpr hlt)
    | positive =>
      unfold UnpackedFloat.sqrt UnpackedFloat.sqrtCore at hrFin ⊢
      dsimp only at hrFin ⊢
      let te := min (e.ediv 2)
        (Format.binary64.targetExponent ((totalExponent m e + 1).ediv 2))
      let sh := (e - 2 * te).toNat; let m' := m <<< sh
      let root := Nat.sqrt m'; let rem := m' - root * root
      let acc : UnpackedFloat.Accuracy :=
        if rem = 0 then .exact else .inexact (if rem ≤ root then .lt else .gt)
      have h2te_le : 2 * te ≤ e := by
        have h1 : 2 * te ≤ 2 * (e / 2) :=
          Int.mul_le_mul_of_nonneg_left (Int.min_le_left _ _) (by decide)
        have h2 : 2 * (e / 2) ≤ 2 * (e / 2) + e % 2 := by
          have h := Int.add_le_add_left
            (Int.emod_nonneg e (by decide : (2 : Int) ≠ 0)) (2 * (e / 2))
          rwa [Int.add_zero] at h
        rw [Int.mul_ediv_add_emod] at h2; exact Int.le_trans h1 h2
      have hsh_eq : 2 * te + (sh : Int) = e := int_add_toNat_sub h2te_le
      have hte_le : te ≤ Format.binary64.targetExponent (totalExponent root te) := by
        by_cases hsub : (totalExponent m e + 1).ediv 2 - 53 < -1074
        · have hte_min :
              Format.binary64.targetExponent ((totalExponent m e + 1).ediv 2) = -1074 := by
            dsimp only [Format.targetExponent, Format.minExponent, Format.mantissaBits,
              Format.binary64]
            change max ((totalExponent m e + 1).ediv 2 - 53) (-1074) = -1074
            exact Int.max_eq_right (Int.le_of_lt hsub)
          have hte_le_min : te ≤ -1074 := by rw [← hte_min]; exact Int.min_le_right _ _
          rw [targetExponent_b64]
          exact Int.le_trans hte_le_min (Int.le_max_right _ _)
        · have hte_bnd : 2 * te ≤ (m.log2 : Int) + e - 104 := by
            have h1 : te ≤ (totalExponent m e + 1).ediv 2 - 53 := by
              have hle1 := Int.min_le_right (e.ediv 2)
                (Format.binary64.targetExponent ((totalExponent m e + 1).ediv 2))
              have hte_eq : Format.binary64.targetExponent ((totalExponent m e + 1).ediv 2) =
                  (totalExponent m e + 1).ediv 2 - 53 := by
                dsimp only [Format.targetExponent, Format.minExponent, Format.mantissaBits,
                  Format.binary64]
                change max ((totalExponent m e + 1).ediv 2 - 53) (-1074) = _
                exact Int.max_eq_left (Int.not_lt.mp hsub)
              exact Int.le_trans hle1 (Int.le_of_eq hte_eq)
            have h2 := Int.mul_le_mul_of_nonneg_left h1 (by decide : (0 : Int) ≤ 2)
            rw [Int.mul_sub] at h2
            have h3 : 2 * ((totalExponent m e + 1) / 2) ≤ totalExponent m e + 1 := by
              have h := Int.add_le_add_left
                (Int.emod_nonneg (totalExponent m e + 1) (by decide : (2 : Int) ≠ 0))
                (2 * ((totalExponent m e + 1) / 2))
              rw [Int.add_zero, Int.mul_ediv_add_emod] at h; exact h
            have h4 : 2 * ((totalExponent m e + 1) / 2) - 2 * 53 ≤
                totalExponent m e + 1 - 2 * 53 := by
              rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg]; exact Int.add_le_add_right h3 _
            have h5 : totalExponent m e + 1 - 2 * 53 = (m.log2 : Int) + e - 104 := by
              dsimp only [totalExponent]
              rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg,
                show ((m.log2 : Int) + 1 + e + 1) + -(2 * 53 : Int) =
                  (m.log2 : Int) + e + (1 + 1 + -(2 * 53 : Int)) by ac_rfl]; rfl
            rw [h5] at h4; exact Int.le_trans h2 h4
          have h104_le : 104 ≤ m.log2 + sh := by
            rw [← hsh_eq] at hte_bnd
            have h1 := Int.add_le_add_right hte_bnd ((104 : Int) + -(2 * te))
            rw [show 2 * te + ((104 : Int) + -(2 * te)) =
                (2 * te + -(2 * te)) + 104 by ac_rfl,
              Int.add_right_neg, Int.zero_add] at h1
            rw [Int.sub_eq_add_neg,
              show (m.log2 : Int) + (2 * te + (sh : Int)) + -(104 : Int) +
                  ((104 : Int) + -(2 * te)) =
                ((m.log2 : Int) + (sh : Int)) +
                ((-(104 : Int) + 104) + (2 * te + -(2 * te))) by ac_rfl,
              Int.add_left_neg, Int.add_right_neg, Int.add_zero, Int.add_zero] at h1
            exact Int.ofNat_le.mp (by rw [Int.natCast_add]; exact h1)
          have hm'_ge : 2 ^ 104 ≤ m' := by
            have hp := Nat.pow_le_pow_right (n := 2) (by decide) h104_le
            have hmul : 2 ^ (m.log2 + sh) ≤ m * 2 ^ sh := by
              rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ (Nat.log2_self_le (Nat.ne_of_gt hm))
            rw [show m' = m * 2 ^ sh from Nat.shiftLeft_eq _ _]; exact Nat.le_trans hp hmul
          have hroot_ge : 2 ^ 52 ≤ root := Nat.le_of_not_lt fun hlt => by
            have hsq : m' < (root + 1) * (root + 1) := Nat.lt_succ_sqrt m'
            have hmul := Nat.mul_le_mul hlt hlt
            have h104 : 2 ^ 52 * 2 ^ 52 = 2 ^ 104 := by rw [← Nat.pow_add]
            rw [h104] at hmul; exact Nat.not_lt.mpr hm'_ge (Nat.lt_of_lt_of_le hsq hmul)
          have hr_pos := Nat.lt_of_lt_of_le (Nat.two_pow_pos 52) hroot_ge
          exact int_le_targetExponent_of_log2_ge
            ((Nat.le_log2 (Nat.ne_of_gt hr_pos)).mpr hroot_ge)
      have hx_eq : f64ValRat x = (m' : Rat) * ratSq (pow2Z te) := by
        rw [← hvx]; unfold signRat; dsimp only [m']
        rw [Nat.shiftLeft_eq, Rat.natCast_mul, ← pow2Z_ofNat_eq sh]
        have hpe : pow2Z e = pow2Z (sh : Int) * ratSq (pow2Z te) := by
          unfold ratSq; rw [← pow2Z_add, ← pow2Z_add]; congr 1
          rw [← Int.two_mul, Int.add_comm, hsh_eq]
        rw [hpe, Rat.one_mul, Rat.mul_assoc]
      have hsqbr : SqAccBracket root te acc (f64ValRat x) := by
        rw [hx_eq]
        have hle_sq : root * root ≤ m' := Nat.sqrt_le m'
        have hlt_sq : m' < (root + 1) * (root + 1) := Nat.lt_succ_sqrt m'
        have hm'_eq : (m' : Rat) = (root : Rat) * (root : Rat) + (rem : Rat) := by
          conv => lhs; rw [(Nat.add_sub_of_le hle_sq).symm]
          rw [Rat.natCast_add, Rat.natCast_mul]
        have hp2 : 0 < ratSq (pow2Z te) := rat_mul_pos (pow2Z_pos te) (pow2Z_pos te)
        have hsq_half : ((root : Rat) + 1 / 2) * ((root : Rat) + 1 / 2) =
            (root : Rat) * (root : Rat) + (root : Rat) + 1 / 4 := by
          rw [Rat.add_mul, Rat.mul_add, Rat.mul_add, r_half_sq, ← Rat.add_assoc,
            Rat.add_assoc ((root : Rat) * (root : Rat)),
            Rat.mul_comm (1 / 2 : Rat) (root : Rat), ← Rat.mul_add, r_half_add_half, Rat.mul_one]
        have hsq_mul : ∀ a : Rat, ratSq (a * pow2Z te) = (a * a) * ratSq (pow2Z te) := fun a => by
          unfold ratSq; ac_rfl
        dsimp only [acc]; by_cases hr0 : rem = 0
        · simp only [hr0, ↓reduceIte, SqAccBracket]; rw [hsq_mul, hm'_eq, hr0,
            show ((0 : Nat) : Rat) = 0 from rfl, Rat.add_zero]
        · simp only [hr0, ↓reduceIte]; by_cases hle_r : rem ≤ root
          · simp only [hle_r, ↓reduceIte, SqAccBracket]; rw [hsq_mul, hsq_mul, hsq_half]
            have hrp : (0 : Rat) < (rem : Rat) := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hr0)
            have hrl := Rat.natCast_le_natCast.mpr hle_r
            refine ⟨r_mul_lt_r (by rw [hm'_eq]; exact r_lt_add_r hrp) hp2,
              r_mul_lt_r ?_ hp2⟩
            rw [hm'_eq]
            exact r_le_lt (r_al hrl) (r_lt_add_r r_quarter_pos)
          · simp only [hle_r, ↓reduceIte, SqAccBracket]; rw [hsq_mul, hsq_mul, hsq_half]
            have hge_r : (root : Rat) + 1 ≤ (rem : Rat) := by
              have := Rat.natCast_le_natCast.mpr (show root + 1 ≤ rem from Nat.lt_of_not_le hle_r)
              rwa [Rat.natCast_add] at this
            have hlt_r : (m' : Rat) < ((root : Rat) + 1) * ((root : Rat) + 1) := by
              have := Rat.natCast_lt_natCast.mpr hlt_sq
              rwa [Rat.natCast_mul, Rat.natCast_add] at this
            refine ⟨r_mul_lt_r ?_ hp2, r_mul_lt_r hlt_r hp2⟩
            rw [hm'_eq]
            have hltq := r_add_lt_l (c := (root : Rat) * (root : Rat) + (root : Rat))
              r_quarter_lt_one
            exact r_lt_le hltq (by rw [Rat.add_assoc]; exact r_al hge_r)
      let p1 := UnpackedFloat.shiftToTargetExponent .binary64 root te acc
      let r := packFloat .d (UnpackedFloat.roundWithAccuracy .binary64 .positive root te acc)
      have ⟨_, hm_lt53, hm_ge52, hr_val, hr_sign, hulp_lt, hulp_carry⟩ :=
        roundWithAccuracy_spec .positive root te acc hte_le hrFin
      change p1.1.mantissa < 2 ^ 53 at hm_lt53
      change p1.2 > -1074 → 2 ^ 52 ≤ p1.1.mantissa at hm_ge52
      change p1.1.roundedMantissa < 2 ^ 53 → f64UlpRat r = pow2Z p1.2 at hulp_lt
      change p1.1.roundedMantissa = 2 ^ 53 →
        f64UlpRat r = pow2Z (p1.2 + 1) ∧ 1 < f64Exp r ∧ f64Mant r = 0 at hulp_carry
      have hsqbr1 : SqAccBracket p1.1.mantissa p1.2 p1.1.accuracy (f64ValRat x) := by
        dsimp only [p1, UnpackedFloat.shiftToTargetExponent, UnpackedFloat.shiftToExponent]
        have h0 := SqAccBracket_shiftRight
          (UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy root acc) te (f64ValRat x)
          (by rw [ofMantissaAndAccuracy_mant, ofMantissaAndAccuracy_acc]; exact hsqbr)
        exact h0 _
      have ⟨hlo_sq, hhi_sq⟩ := SqAccBracket_bounds hsqbr1
      have hr_sign_f : f64Sign r = false := hr_sign
      have hr_eq : f64ValRat r = (p1.1.roundedMantissa : Rat) * pow2Z p1.2 := by
        rw [hr_val]; unfold signRat; rw [Rat.one_mul]
      have hr_nn : 0 ≤ f64ValRat r := by
        rw [hr_eq]; exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (pow2Z_pos p1.2))
      have hrm_cases : p1.1.roundedMantissa = p1.1.mantissa ∨
          p1.1.roundedMantissa = p1.1.mantissa + 1 := by
        unfold UnpackedFloat.ExtendedMantissa.roundedMantissa
        cases p1.1.accuracy with
        | exact => left; rfl
        | inexact o =>
          cases o with
          | lt => left; rfl
          | gt => right; rfl
          | eq =>
            unfold UnpackedFloat.Accuracy.roundToNearestEven
            rcases Nat.mod_two_eq_zero_or_one p1.1.mantissa with h0 | h1
            · left; rw [h0, Nat.add_zero]
            · right; rw [h1]
      refine ⟨hr_nn, fun hdnFin hdnNN => ?_, fun hupFin => ?_⟩
      · rcases hrm_cases with hsame | hinc
        · have hlt := f64NextDn_lt_valRat hrFin hdnFin; rw [hr_eq, hsame] at hlt
          exact r_tr (Rat.le_of_lt (ratSq_lt_of_nonneg_lt hdnNN hlt)) hlo_sq
        · have hr_nz : r ≠ 0#64 := fun h0 => by
            rw [h0, f64ValRat_zero] at hr_eq
            have hp := rat_mul_pos
              (Rat.natCast_pos.mpr (show 0 < p1.1.roundedMantissa by
                rw [hinc]; exact Nat.succ_pos _)) (pow2Z_pos p1.2)
            exact absurd hr_eq.symm (Rat.ne_of_gt hp)
          have hdn_eq := f64ValRat_nextDn_pos hr_sign_f hrFin hr_nz
          have hsub_ulp : ((p1.1.mantissa : Rat) + 1) * pow2Z p1.2 - pow2Z p1.2 =
              (p1.1.mantissa : Rat) * pow2Z p1.2 := by
            rw [Rat.add_mul, Rat.one_mul, Rat.sub_eq_add_neg, Rat.add_assoc,
              Rat.add_neg_cancel, Rat.add_zero]
          have hdn_le : f64ValRat (f64NextDn r) ≤ (p1.1.mantissa : Rat) * pow2Z p1.2 := by
            by_cases hcarry : p1.1.roundedMantissa = 2 ^ 53
            · obtain ⟨hulp, hexp1, hman0⟩ := hulp_carry hcarry
              rw [hdn_eq]; simp only [hexp1, hman0, and_self, ↓reduceIte, hulp, hr_eq, hinc,
                pow2Z_add_one, Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]
              rw [r_mul_div_cancel_l (by decide : (2 : Rat) ≠ 0), hsub_ulp]; exact Rat.le_refl
            · have hulp := hulp_lt (Nat.lt_of_le_of_ne (by rw [hinc]; exact hm_lt53) hcarry)
              have hnot_pow2 : ¬(1 < f64Exp r ∧ f64Mant r = 0) := fun ⟨hexp1, hman0⟩ => by
                have hne0 : (f64Exp r == 0) = false := beq_eq_false_iff_ne.mpr
                  (Nat.ne_of_gt (Nat.lt_trans (by decide) hexp1))
                have hup : pow2Z ((f64Exp r : Int) - 1075) = pow2Z p1.2 := by
                  unfold f64UlpRat at hulp; simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hulp
                  exact hulp
                have hp_gt : p1.2 > -1074 := by
                  by_cases hgt : p1.2 > -1074
                  · exact hgt
                  · exfalso
                    have h1 := pow2Z_le_of_le (Int.not_lt.mp hgt)
                    have h2 := pow2Z_le_of_le (show (-1073 : Int) ≤ (f64Exp r : Int) - 1075 by
                      have hge2 : (2 : Int) ≤ (f64Exp r : Int) := Int.ofNat_le.mpr hexp1
                      rw [Int.sub_eq_add_neg]
                      exact Int.add_le_add_right hge2 (-1075))
                    have h3 : pow2Z (-1073) = 2 * pow2Z (-1074) := by
                      rw [show (-1073 : Int) = -1074 + 1 from rfl, pow2Z_add_one]
                    have hle : 2 * pow2Z (-1074) ≤ pow2Z (-1074) := by
                      rw [← h3]; exact r_tr h2 (by rw [hup]; exact h1)
                    have hlt : pow2Z (-1074) < 2 * pow2Z (-1074) := by
                      rw [← r_one_add_one, Rat.add_mul, Rat.one_mul]
                      exact r_lt_add_r (pow2Z_pos (-1074))
                    exact Rat.not_le.mpr hlt hle
                have hm52 := hm_ge52 hp_gt
                have hval_r : f64ValRat r = ((2 ^ 52 : Nat) : Rat) * pow2Z p1.2 := by
                  unfold f64ValRat f64MagRat
                  simp only [hr_sign_f, hne0, hman0, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
                  rw [hup]
                have hge52 : ((2 ^ 52 : Nat) : Rat) + 1 ≤ (p1.1.roundedMantissa : Rat) := by
                  have := Rat.natCast_le_natCast.mpr
                    (show 2 ^ 52 + 1 ≤ p1.1.roundedMantissa by
                      rw [hinc]; exact Nat.add_le_add_right hm52 1)
                  rwa [Rat.natCast_add] at this
                have hlt : ((2 ^ 52 : Nat) : Rat) * pow2Z p1.2 <
                    (p1.1.roundedMantissa : Rat) * pow2Z p1.2 :=
                  r_mul_lt_r (r_lt_le (r_lt_add_r (by decide : (0 : Rat) < 1)) hge52)
                    (pow2Z_pos p1.2)
                rw [hval_r] at hr_eq; exact Rat.not_le.mpr hlt (hr_eq ▸ Rat.le_refl)
              rw [hdn_eq, hulp, hr_eq, hinc, Rat.natCast_add,
                show ((1 : Nat) : Rat) = 1 from rfl]
              simp only [hnot_pow2, ↓reduceIte]; rw [hsub_ulp]; exact Rat.le_refl
          change 0 ≤ f64ValRat (f64NextDn r) at hdnNN
          have hsq : ratSq (f64ValRat (f64NextDn r)) ≤
              ratSq ((p1.1.mantissa : Rat) * pow2Z p1.2) := rat_sq_le_sq_of_abs_le (by
            rw [r_abs_nn hdnNN, r_abs_nn (Rat.mul_nonneg Rat.natCast_nonneg
              (Rat.le_of_lt (pow2Z_pos p1.2)))]
            exact hdn_le)
          exact r_tr hsq hlo_sq
      · rcases hrm_cases with hsame | hinc
        · rw [f64ValRat_nextUp_nonneg hr_sign_f hrFin hupFin, hulp_lt (hsame ▸ hm_lt53),
            hr_eq, hsame,
            show (p1.1.mantissa : Rat) * pow2Z p1.2 + pow2Z p1.2 =
              ((p1.1.mantissa : Rat) + 1) * pow2Z p1.2 by rw [Rat.add_mul, Rat.one_mul]]
          exact hhi_sq
        · have hlt := f64ValRat_lt_nextUp hrFin hupFin; rw [hr_eq, hinc, Rat.natCast_add] at hlt
          have hnn : 0 ≤ ((p1.1.mantissa : Rat) + 1) * pow2Z p1.2 :=
            Rat.mul_nonneg (Rat.add_nonneg Rat.natCast_nonneg (by decide))
              (Rat.le_of_lt (pow2Z_pos p1.2))
          exact r_tr hhi_sq (Rat.le_of_lt (ratSq_lt_of_nonneg_lt hnn hlt))

/-! ## 3. Rump / Jeannerod-Rump Dot-Product & Primal-Residual Enclosures -/

/-- Exact Bernoulli lower bound over `Rat`: for `0 ≤ u ≤ 1`, `1 - d * u ≤ (1 - u)^d`. -/
public theorem one_sub_mul_le_pow {u : Rat} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∀ d : Nat, 1 - (d : Rat) * u ≤ ratPow (1 - u) d
  | 0 => by
    rw [ratPow_zero, show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul,
      Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
    exact Rat.le_refl
  | d + 1 => by
    rw [ratPow_succ, Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]
    have ih := one_sub_mul_le_pow hu0 hu1 d
    have hm := Rat.mul_le_mul_of_nonneg_left ih (r_sub_nn hu1)
    have hsq : 0 ≤ (d : Rat) * (u * u) := Rat.mul_nonneg Rat.natCast_nonneg (ratSq_nonneg u)
    have heq : (1 - u) * (1 - (d : Rat) * u) =
        1 - ((d : Rat) + 1) * u + (d : Rat) * (u * u) := by
      simp only [Rat.sub_eq_add_neg, Rat.add_mul, Rat.mul_add, Rat.neg_mul, Rat.mul_neg,
        Rat.neg_neg, Rat.one_mul, Rat.mul_one, Rat.neg_add]
      ac_rfl
    exact r_tr (r_le_add_r hsq) (by rwa [← heq])

public theorem ratPow_mono_of_ge_one {q : Rat} (hq : 1 ≤ q) {a b : Nat} (hab : a ≤ b) :
    ratPow q a ≤ ratPow q b := by
  induction hab with
  | refl => exact Rat.le_refl
  | @step m _ ih =>
    rw [ratPow_succ]
    have hnn := ratPow_nonneg (r_tr (by decide : (0 : Rat) ≤ 1) hq) m
    have hm := Rat.mul_le_mul_of_nonneg_right hq hnn
    rw [Rat.one_mul] at hm; exact Rat.le_trans ih hm

public theorem ratPow_antitone_le {q : Rat} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {a b : Nat}
    (hab : a ≤ b) : ratPow q b ≤ ratPow q a := by
  induction hab with
  | refl => exact Rat.le_refl
  | @step m _ ih => exact Rat.le_trans (ratPow_antitone hq0 hq1 m) ih

/-- Binary addition-tree combination step for pure relative-error (`u`, zero `eta`) rounding:
combines two sub-accumulators of depths `dL`, `dR` into depth `max dL dR + 1`. -/
public theorem pureRelAdd_combine {u sL sR E_L E_R A_L A_R s : Rat} {dL dR : Nat}
    (hu : 0 ≤ u) (hAL : 0 ≤ A_L) (hAR : 0 ≤ A_R)
    (hEL : E_L.abs ≤ A_L) (hER : E_R.abs ≤ A_R)
    (hL : (sL - E_L).abs ≤ (ratPow (1 + u) dL - 1) * A_L)
    (hR : (sR - E_R).abs ≤ (ratPow (1 + u) dR - 1) * A_R)
    (hadd : (s - (sL + sR)).abs ≤ u * (sL + sR).abs) :
    (s - (E_L + E_R)).abs ≤ (ratPow (1 + u) (max dL dR + 1) - 1) * (A_L + A_R) := by
  let d := max dL dR
  have hpL := ratPow_mono_of_ge_one (r_le_add_r hu) (Nat.le_max_left dL dR)
  have hpR := ratPow_mono_of_ge_one (r_le_add_r hu) (Nat.le_max_right dL dR)
  have hL' : (sL - E_L).abs ≤ (ratPow (1 + u) d - 1) * A_L :=
    r_tr hL (Rat.mul_le_mul_of_nonneg_right (r_sub_le hpL Rat.le_refl) hAL)
  have hR' : (sR - E_R).abs ≤ (ratPow (1 + u) d - 1) * A_R :=
    r_tr hR (Rat.mul_le_mul_of_nonneg_right (r_sub_le hpR Rat.le_refl) hAR)
  have hsL : sL.abs ≤ ratPow (1 + u) d * A_L := by
    have h1 := r_tr r_abs_le_of_diff (r_add_le hL' hEL)
    rwa [r_sub_mul, Rat.one_mul, Rat.sub_add_cancel] at h1
  have hsR : sR.abs ≤ ratPow (1 + u) d * A_R := by
    have h1 := r_tr r_abs_le_of_diff (r_add_le hR' hER)
    rwa [r_sub_mul, Rat.one_mul, Rat.sub_add_cancel] at h1
  have hsum : (sL + sR).abs ≤ ratPow (1 + u) d * (A_L + A_R) := by
    have h1 := r_tr (rat_abs_add_le sL sR) (r_add_le hsL hsR); rwa [← Rat.mul_add] at h1
  have htri : (s - (E_L + E_R)).abs ≤ (s - (sL + sR)).abs + ((sL - E_L).abs + (sR - E_R).abs) := by
    have h1 := r_abs_tri (a := s) (b := sL + sR) (c := E_L + E_R)
    have h2 : (sL + sR - (E_L + E_R)).abs ≤ (sL - E_L).abs + (sR - E_R).abs := by
      have h := rat_abs_add_le (sL - E_L) (sR - E_R)
      rwa [show sL - E_L + (sR - E_R) = sL + sR - (E_L + E_R) by
        simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl] at h
    exact r_tr h1 (r_al h2)
  have htot := r_tr htri (r_add_le (r_tr hadd (Rat.mul_le_mul_of_nonneg_left hsum hu))
    (r_add_le hL' hR'))
  rw [show max dL dR + 1 = d + 1 from rfl, ratPow_succ]
  have hrhs : u * (ratPow (1 + u) d * (A_L + A_R)) +
      ((ratPow (1 + u) d - 1) * A_L + (ratPow (1 + u) d - 1) * A_R) =
      ((1 + u) * ratPow (1 + u) d - 1) * (A_L + A_R) := by
    rw [← Rat.mul_add (ratPow (1 + u) d - 1), ← Rat.mul_assoc, ← Rat.add_mul,
      Rat.add_mul 1 u, Rat.one_mul, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
    congr 1; ac_rfl
  rwa [hrhs] at htot

/-- Binary addition-tree lower bound for nonnegative absolute-sum accumulators. -/
public theorem pureRelAbsAdd_combine {u aL aR A_L A_R a : Rat} {dL dR : Nat}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hAL : 0 ≤ A_L) (hAR : 0 ≤ A_R)
    (hL : ratPow (1 - u) dL * A_L ≤ aL) (hR : ratPow (1 - u) dR * A_R ≤ aR)
    (hadd : (a - (aL + aR)).abs ≤ u * (aL + aR).abs) :
    ratPow (1 - u) (max dL dR + 1) * (A_L + A_R) ≤ a := by
  let d := max dL dR
  have h1mu_nn : 0 ≤ 1 - u := r_sub_nn hu1
  have h1mu_le1 : 1 - u ≤ 1 := by
    have h := r_sub_le (Rat.le_refl (a := 1)) hu0
    rwa [Rat.sub_eq_add_neg 1 0, Rat.neg_zero, Rat.add_zero] at h
  have hpL := ratPow_antitone_le h1mu_nn h1mu_le1 (Nat.le_max_left dL dR)
  have hpR := ratPow_antitone_le h1mu_nn h1mu_le1 (Nat.le_max_right dL dR)
  have hL' : ratPow (1 - u) d * A_L ≤ aL :=
    r_tr (Rat.mul_le_mul_of_nonneg_right hpL hAL) hL
  have hR' : ratPow (1 - u) d * A_R ≤ aR :=
    r_tr (Rat.mul_le_mul_of_nonneg_right hpR hAR) hR
  have hnn_d := ratPow_nonneg h1mu_nn d
  have hsum_nn : 0 ≤ aL + aR :=
    Rat.add_nonneg (r_tr (Rat.mul_nonneg hnn_d hAL) hL') (r_tr (Rat.mul_nonneg hnn_d hAR) hR')
  rw [r_abs_nn hsum_nn] at hadd
  have hlo : (1 - u) * (aL + aR) ≤ a := by
    rw [r_sub_mul, Rat.one_mul]; exact r_ge_of_abs_le hadd
  have hm := Rat.mul_le_mul_of_nonneg_left
    (by rw [Rat.mul_add]; exact r_add_le hL' hR' : ratPow (1 - u) d * (A_L + A_R) ≤ aL + aR)
    h1mu_nn
  rw [show max dL dR + 1 = d + 1 from rfl, ratPow_succ, Rat.mul_assoc]; exact r_tr hm hlo

private theorem foldl_range_succ (f : Nat → Rat) (k : Nat) :
    (List.range (k + 1)).foldl (fun acc i => acc + f i) 0 =
      (List.range k).foldl (fun acc i => acc + f i) 0 + f k := by
  rw [List.range_succ, List.foldl_append]; rfl

private theorem foldl_range_shift (f : Nat → Rat) :
    ∀ k : Nat, (List.range (k + 1)).foldl (fun acc i => acc + f i) 0 =
      f 0 + (List.range k).foldl (fun acc i => acc + f (i + 1)) 0
  | 0 => by
    simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_cons, List.foldl_nil]
    rw [Rat.zero_add, Rat.add_zero]
  | k + 1 => by
    rw [foldl_range_succ f (k + 1), foldl_range_succ (fun i => f (i + 1)) k,
      foldl_range_shift f k, Rat.add_assoc]

private theorem foldl_range_nonneg {f : Nat → Rat} (hf : ∀ i, 0 ≤ f i) :
    ∀ m, 0 ≤ (List.range m).foldl (fun acc i => acc + f i) 0
  | 0 => Rat.le_refl
  | k + 1 => by rw [foldl_range_succ]; exact Rat.add_nonneg (foldl_range_nonneg hf k) (hf k)

private theorem foldl_range_abs_le (f : Nat → Rat) :
    ∀ m, ((List.range m).foldl (fun acc i => acc + f i) 0).abs ≤
      (List.range m).foldl (fun acc i => acc + (f i).abs) 0
  | 0 => by rw [List.range_zero, List.foldl_nil, r_abs_zero]; exact Rat.le_refl
  | k + 1 => by
    rw [foldl_range_succ, foldl_range_succ]
    exact r_tr (rat_abs_add_le _ _) (r_ar (foldl_range_abs_le f k))

/-- Sequential pure-relative-error accumulation bound from arbitrary `init` over `m` steps
(covers `bwen_primal_upper` starting from `y[i]` as well as tail loops). -/
public theorem pureRelSeqSum_err {u : Rat} (hu : 0 ≤ u) (term s : Nat → Rat)
    (hstep : ∀ k, (s (k + 1) - (s k + term k)).abs ≤ u * (s k + term k).abs) :
    ∀ m : Nat,
      let E := s 0 + (List.range m).foldl (fun acc i => acc + term i) 0
      let A := (s 0).abs + (List.range m).foldl (fun acc i => acc + (term i).abs) 0
      (s m - E).abs ≤ (ratPow (1 + u) m - 1) * A := by
  intro m; induction m with
  | zero =>
    simp only [List.range_zero, List.foldl_nil, ratPow_zero]
    rw [Rat.add_zero, Rat.sub_self, Rat.sub_self, r_abs_zero, Rat.zero_mul]; exact Rat.le_refl
  | succ k ih =>
    dsimp only at ih ⊢; rw [foldl_range_succ term k, foldl_range_succ (fun i => (term i).abs) k]
    have hcomb := pureRelAdd_combine (dL := k) (dR := 0) hu
      (Rat.add_nonneg (rat_abs_nonneg (s 0))
        (foldl_range_nonneg (fun i => rat_abs_nonneg (term i)) k))
      (rat_abs_nonneg (term k))
      (r_tr (rat_abs_add_le _ _) (r_al (foldl_range_abs_le term k)))
      Rat.le_refl ih
      (by rw [ratPow_zero, Rat.sub_self, Rat.sub_self, r_abs_zero, Rat.zero_mul]; exact Rat.le_refl)
      (hstep k)
    rw [Nat.max_eq_left (Nat.zero_le k)] at hcomb
    rw [← Rat.add_assoc, ← Rat.add_assoc]; exact hcomb

/-- Sequential pure-relative-error lower bound for nonnegative absolute sums from `init ≥ 0`. -/
public theorem pureRelSeqAbsSum_ge {u : Rat} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (term a : Nat → Rat) (ha0 : 0 ≤ a 0) (htnn : ∀ k, 0 ≤ term k)
    (hstep : ∀ k, (a (k + 1) - (a k + term k)).abs ≤ u * (a k + term k).abs) :
    ∀ m : Nat,
      ratPow (1 - u) m * (a 0 + (List.range m).foldl (fun acc i => acc + term i) 0) ≤ a m := by
  intro m; induction m with
  | zero =>
    simp only [List.range_zero, List.foldl_nil, ratPow_zero]
    rw [Rat.add_zero, Rat.one_mul]; exact Rat.le_refl
  | succ k ih =>
    rw [foldl_range_succ term k]
    have hcomb := pureRelAbsAdd_combine (dL := k) (dR := 0) hu0 hu1
      (Rat.add_nonneg ha0 (foldl_range_nonneg htnn k)) (htnn k) ih
      (by rw [ratPow_zero, Rat.one_mul]; exact Rat.le_refl) (hstep k)
    rw [Nat.max_eq_left (Nat.zero_le k)] at hcomb
    rw [← Rat.add_assoc]; exact hcomb

/-- Exact-first-step zero-initialized sequential sum (`s 0 = 0`, `s 1 = term 0`): saves 1 depth! -/
public theorem pureRelSeqSum_zero_err {u : Rat} (hu : 0 ≤ u) (term s : Nat → Rat)
    (hs1 : s 1 = term 0)
    (hstep : ∀ k, (s (k + 1) - (s k + term k)).abs ≤ u * (s k + term k).abs)
    {m : Nat} (hm : 1 ≤ m) :
    let E := (List.range m).foldl (fun acc i => acc + term i) 0
    let A := (List.range m).foldl (fun acc i => acc + (term i).abs) 0
    (s m - E).abs ≤ (ratPow (1 + u) (m - 1) - 1) * A := by
  have h1 := pureRelSeqSum_err hu (fun j => term (j + 1)) (fun j => s (j + 1))
    (fun k => hstep (k + 1)) (m - 1)
  have hm1 : (m - 1) + 1 = m := Nat.sub_add_cancel hm
  dsimp only at h1 ⊢; rw [hm1, hs1] at h1
  have hE := foldl_range_shift term (m - 1); rw [hm1] at hE
  have hA := foldl_range_shift (fun i => (term i).abs) (m - 1); rw [hm1] at hA
  rw [hE, hA]; exact h1

/-- Exact-first-step zero-init sequential abs-sum (`a 0 = 0`, `a 1 = term 0`): saves 1 depth! -/
public theorem pureRelSeqAbsSum_zero_ge {u : Rat} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (term a : Nat → Rat) (ha1 : a 1 = term 0) (htnn : ∀ k, 0 ≤ term k)
    (hstep : ∀ k, (a (k + 1) - (a k + term k)).abs ≤ u * (a k + term k).abs)
    {m : Nat} (hm : 1 ≤ m) :
    ratPow (1 - u) (m - 1) * (List.range m).foldl (fun acc i => acc + term i) 0 ≤ a m := by
  have h1 := pureRelSeqAbsSum_ge hu0 hu1 (fun j => term (j + 1)) (fun j => a (j + 1))
    (by rw [ha1]; exact htnn 0) (fun k => htnn (k + 1)) (fun k => hstep (k + 1)) (m - 1)
  have hm1 : (m - 1) + 1 = m := Nat.sub_add_cancel hm
  rw [hm1, ha1] at h1
  have hE := foldl_range_shift term (m - 1); rw [hm1] at hE
  rw [hE]; exact h1

/-- Inverted mixed-error bound: expresses `|approx - exact|` in terms of `|approx|`! -/
public theorem mixedRnErr_inv_bound {u eta exact approx : Rat}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (h : MixedRnErr u eta exact approx) :
    (approx - exact).abs ≤ (u / (1 - u)) * approx.abs + (1 / (1 - u)) * eta := by
  unfold MixedRnErr at h; have hden : 0 < 1 - u := r_sub_pos hu1
  have hden_ne : 1 - u ≠ 0 := Rat.ne_of_gt hden
  have hex : exact.abs ≤ approx.abs + (approx - exact).abs := by
    rw [Rat.add_comm, ← r_abs_sub_comm exact approx]; exact r_abs_le_of_diff
  have hmul : (1 - u) * (approx - exact).abs ≤ u * approx.abs + eta := by
    have h1 := r_tr h (r_ar (Rat.mul_le_mul_of_nonneg_left hex hu0))
    rw [Rat.mul_add] at h1
    have h2 := r_sub_le h1 (Rat.le_refl (a := u * (approx - exact).abs))
    have hl : (approx - exact).abs - u * (approx - exact).abs = (1 - u) * (approx - exact).abs := by
      rw [r_sub_mul, Rat.one_mul]
    have hr : u * approx.abs + u * (approx - exact).abs + eta - u * (approx - exact).abs =
        u * approx.abs + eta := by
      rw [Rat.sub_eq_add_neg,
        show u * approx.abs + u * (approx - exact).abs + eta + -(u * (approx - exact).abs) =
          (u * approx.abs + eta) + (u * (approx - exact).abs + -(u * (approx - exact).abs))
          by ac_rfl,
        Rat.add_neg_cancel, Rat.add_zero]
    rwa [hl, hr] at h2
  have hdiv := (rat_div_le_iff (a := (1 - u) * (approx - exact).abs)
    (c := (u / (1 - u)) * approx.abs + (1 / (1 - u)) * eta) hden).mpr (by
    rw [Rat.add_mul, Rat.mul_comm (u / (1 - u)) approx.abs, Rat.mul_assoc,
      r_div_mul_cancel hden_ne, Rat.mul_comm approx.abs u,
      Rat.mul_comm (1 / (1 - u)) eta, Rat.mul_assoc, r_div_mul_cancel hden_ne, Rat.mul_one]
    exact hmul)
  rwa [r_mul_div_cancel_l hden_ne] at hdiv

/-- Sum of `m` inverted mixed-error bounds over `List.range m`. -/
public theorem sum_mixedRnErr_inv_bound {u eta : Rat} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (exact approx : Nat → Rat) (h : ∀ i, MixedRnErr u eta (exact i) (approx i)) :
    ∀ m : Nat,
      ((List.range m).foldl (fun acc i => acc + approx i) 0 -
       (List.range m).foldl (fun acc i => acc + exact i) 0).abs ≤
      (u / (1 - u)) * (List.range m).foldl (fun acc i => acc + (approx i).abs) 0 +
      ((m : Rat) / (1 - u)) * eta := by
  intro m; induction m with
  | zero =>
    simp only [List.range_zero, List.foldl_nil]
    rw [Rat.sub_self, r_abs_zero, Rat.mul_zero, show ((0 : Nat) : Rat) = 0 from rfl,
      Rat.div_def, Rat.zero_mul, Rat.zero_mul, Rat.add_zero]
    exact Rat.le_refl
  | succ k ih =>
    rw [foldl_range_succ approx k, foldl_range_succ exact k,
      foldl_range_succ (fun i => (approx i).abs) k, Rat.natCast_add,
      show ((1 : Nat) : Rat) = 1 from rfl]
    have hk := mixedRnErr_inv_bound hu0 hu1 (h k)
    have htri := rat_abs_add_le
      ((List.range k).foldl (fun acc i => acc + approx i) 0 -
       (List.range k).foldl (fun acc i => acc + exact i) 0) (approx k - exact k)
    rw [show ((List.range k).foldl (fun acc i => acc + approx i) 0 -
        (List.range k).foldl (fun acc i => acc + exact i) 0) + (approx k - exact k) =
        ((List.range k).foldl (fun acc i => acc + approx i) 0 + approx k) -
        ((List.range k).foldl (fun acc i => acc + exact i) 0 + exact k) by
      simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl] at htri
    have hsum := r_tr htri (r_add_le ih hk)
    rw [Rat.mul_add, r_add_div, Rat.add_mul]
    have hrhs : u / (1 - u) * (List.range k).foldl (fun acc i => acc + (approx i).abs) 0 +
        (k : Rat) / (1 - u) * eta + (u / (1 - u) * (approx k).abs + 1 / (1 - u) * eta) =
        u / (1 - u) * (List.range k).foldl (fun acc i => acc + (approx i).abs) 0 +
        u / (1 - u) * (approx k).abs + ((k : Rat) / (1 - u) * eta + 1 / (1 - u) * eta) := by
      ac_rfl
    rwa [hrhs] at hsum

/-- **Master Rump / Jeannerod-Rump Enclosure Theorem (`<= std3`):**
Matches BOTH `iv_dot_f64` (`k = m_prod = n`, `iv64.h:321-334`) AND `bwen_primal_upper`
(`k = nnz + 1`, `m_prod = nnz`, `bwen_checker.h:384-411`) verbatim with zero slack! -/
public theorem rump_enclosure {u eta : Rat} (hu0 : 0 ≤ u) (hu_half : u ≤ 1 / 2) (heta : 0 ≤ eta)
    {k m_prod : Nat} (hk1 : 1 ≤ k) (h2ku : 2 * ((k : Rat) * u) < 1)
    {s abs_s S_p S_exact P : Rat} (hP : 0 ≤ P) (habs_nn : 0 ≤ abs_s)
    (hsum : (s - S_p).abs ≤ (ratPow (1 + u) (k - 1) - 1) * P)
    (habs : (1 - ((k - 1 : Nat) : Rat) * u) * P ≤ abs_s)
    (hprod : (S_p - S_exact).abs ≤ (u / (1 - u)) * P + ((m_prod : Rat) / (1 - u)) * eta) :
    (s - S_exact).abs ≤
      (((k : Rat) * u) / (1 - 2 * ((k : Rat) * u))) * abs_s + (m_prod : Rat) * (2 * eta) := by
  have htri : (s - S_exact).abs ≤ (s - S_p).abs + (S_p - S_exact).abs := r_abs_tri
  have hden2 : 0 < 1 - 2 * ((k : Rat) * u) := r_sub_pos h2ku
  have hden1 : 0 < 1 - u := r_sub_pos (r_le_lt hu_half r_half_lt_one)
  have hkm1_cast : ((k - 1 : Nat) : Rat) + 1 = (k : Rat) := by
    rw [show (1 : Rat) = ((1 : Nat) : Rat) from rfl, ← Rat.natCast_add, Nat.sub_add_cancel hk1]
  have halpha_lt1 : ((k - 1 : Nat) : Rat) * u < 1 := by
    have hkm1_le : ((k - 1 : Nat) : Rat) ≤ (k : Rat) := Rat.natCast_le_natCast.mpr (Nat.sub_le k 1)
    have hku_nn : 0 ≤ (k : Rat) * u := Rat.mul_nonneg Rat.natCast_nonneg hu0
    have hku_le_2ku : (k : Rat) * u ≤ 2 * ((k : Rat) * u) := by
      rw [← r_one_add_one, Rat.add_mul, Rat.one_mul]; exact r_le_add_r hku_nn
    exact r_le_lt (r_tr (Rat.mul_le_mul_of_nonneg_right hkm1_le hu0) hku_le_2ku) h2ku
  have hden_a : 0 < 1 - ((k - 1 : Nat) : Rat) * u := r_sub_pos halpha_lt1
  have heta_bd : ((m_prod : Rat) / (1 - u)) * eta ≤ (m_prod : Rat) * (2 * eta) := by
    have hinv : 1 / (1 - u) ≤ 2 := (rat_div_le_iff hden1).mpr (by
      rw [r_mul_sub, Rat.mul_one]
      have h1 := r_sub_le (Rat.le_refl (a := 2))
        (Rat.mul_le_mul_of_nonneg_left hu_half (by decide : (0 : Rat) ≤ 2))
      rw [r_two_mul_half, show (2 : Rat) - 1 = 1 by
        rw [← r_one_add_one, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel,
          Rat.add_zero]] at h1
      exact h1)
    have h2 := Rat.mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_left hinv (Rat.natCast_nonneg (a := m_prod))) heta
    rwa [r_mul_one_div, Rat.mul_assoc (m_prod : Rat) 2 eta] at h2
  have hP_bd : ((ratPow (1 + u) (k - 1) - 1) + u / (1 - u)) * P ≤
      (((k : Rat) * u) / (1 - 2 * ((k : Rat) * u))) * abs_s := by
    rcases Nat.eq_or_lt_of_le hk1 with rfl | hk2
    · rw [show 1 - 1 = 0 from rfl] at habs ⊢; rw [ratPow_zero, Rat.sub_self, Rat.zero_add]
      have hPa : P ≤ abs_s := by
        rw [show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul, Rat.sub_eq_add_neg, Rat.neg_zero,
          Rat.add_zero, Rat.one_mul] at habs
        exact habs
      have h1r : ((1 : Nat) : Rat) = 1 := rfl
      have hden_le : 1 - 2 * (((1 : Nat) : Rat) * u) ≤ 1 - u := by
        rw [h1r, Rat.one_mul, ← r_one_add_one, Rat.add_mul, Rat.one_mul]
        exact r_sub_le Rat.le_refl (r_le_add_r hu0)
      have hcoef : u / (1 - u) ≤ ((1 : Nat) : Rat) * u / (1 - 2 * (((1 : Nat) : Rat) * u)) := by
        have hm := Rat.mul_le_mul_of_nonneg_left (rat_one_div_le_one_div hden2 hden_le) hu0
        rw [r_mul_one_div, r_mul_one_div] at hm
        rw [h1r, Rat.one_mul] at hm ⊢; exact hm
      exact r_tr (Rat.mul_le_mul_of_nonneg_right hcoef hP)
        (Rat.mul_le_mul_of_nonneg_left hPa
          (rat_div_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := 1)) hu0) hden2))
    · have hgam := one_add_pow_sub_one_le_gamma hu0 (k - 1) halpha_lt1
      unfold highamGamma at hgam
      have hden_le : 1 - ((k - 1 : Nat) : Rat) * u ≤ 1 - u := by
        have h1 := Rat.mul_le_mul_of_nonneg_right
          (Rat.natCast_le_natCast.mpr (Nat.le_sub_of_add_le (show 1 + 1 ≤ k from hk2))) hu0
        rw [show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul] at h1
        exact r_sub_le Rat.le_refl h1
      have hu_le : u / (1 - u) ≤ u / (1 - ((k - 1 : Nat) : Rat) * u) := by
        have hm := Rat.mul_le_mul_of_nonneg_left (rat_one_div_le_one_div hden_a hden_le) hu0
        rwa [r_mul_one_div, r_mul_one_div] at hm
      have hsum_c : (ratPow (1 + u) (k - 1) - 1) + u / (1 - u) ≤
          ((k : Rat) * u) / (1 - ((k - 1 : Nat) : Rat) * u) := by
        have hadd := r_add_le hgam hu_le
        rwa [← r_add_div, show ((k - 1 : Nat) : Rat) * u + u = (k : Rat) * u by
          rw [← hkm1_cast, Rat.add_mul, Rat.one_mul]] at hadd
      have hP_le : P ≤ abs_s / (1 - ((k - 1 : Nat) : Rat) * u) :=
        (rat_le_div_iff hden_a).mpr (by rw [Rat.mul_comm]; exact habs)
      have h1 := Rat.mul_le_mul_of_nonneg_right hsum_c hP
      have h2 := Rat.mul_le_mul_of_nonneg_left hP_le
        (rat_div_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := k)) hu0) hden_a)
      have hsq_ge : 1 - 2 * ((k : Rat) * u) ≤ ratSq (1 - ((k - 1 : Nat) : Rat) * u) := by
        let a := ((k - 1 : Nat) : Rat) * u
        have hsq_eq : ratSq (1 - a) = 1 - 2 * a + a * a := by
          unfold ratSq
          rw [r_sub_mul, r_mul_sub, r_mul_sub, Rat.one_mul, Rat.mul_one,
            ← r_one_add_one, Rat.add_mul, Rat.one_mul]
          simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
        have h2a_le : 2 * a ≤ 2 * ((k : Rat) * u) := by
          have ha_le : a ≤ (k : Rat) * u := by
            rw [show (k : Rat) * u = a + u by dsimp only [a]; rw [← hkm1_cast, Rat.add_mul,
              Rat.one_mul]]
            exact r_le_add_r hu0
          exact Rat.mul_le_mul_of_nonneg_left ha_le (by decide)
        rw [hsq_eq]; exact r_tr (r_sub_le Rat.le_refl h2a_le) (r_le_add_r (ratSq_nonneg a))
      have h3 := Rat.mul_le_mul_of_nonneg_left (rat_one_div_le_one_div hden2 hsq_ge)
        (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := k)) hu0) habs_nn)
      have hprod_eq : (((k : Rat) * u) / (1 - ((k - 1 : Nat) : Rat) * u)) *
          (abs_s / (1 - ((k - 1 : Nat) : Rat) * u)) =
          ((k : Rat) * u * abs_s) * (1 / ratSq (1 - ((k - 1 : Nat) : Rat) * u)) := by
        unfold ratSq
        rw [r_div_mul_div (Rat.ne_of_gt hden_a) (Rat.ne_of_gt hden_a), r_mul_one_div]
      have hrhs_eq : ((k : Rat) * u * abs_s) * (1 / (1 - 2 * ((k : Rat) * u))) =
          (((k : Rat) * u) / (1 - 2 * ((k : Rat) * u))) * abs_s := by
        rw [r_mul_one_div, Rat.div_def, Rat.div_def]; ac_rfl
      rw [hprod_eq] at h2; rw [hrhs_eq] at h3; exact r_tr h1 (r_tr h2 h3)
  have hsum_prod := r_tr htri (r_add_le hsum hprod)
  rw [← Rat.add_assoc, ← Rat.add_mul] at hsum_prod
  exact r_tr hsum_prod (r_add_le hP_bd heta_bd)

private theorem rump_coeff_hi_bound {k : Nat} (hk_max : k < 2 ^ 51)
    {ku_hi two_ku_hi denom_lo coeff_hi : BitVec 64}
    (hku : (k : Rat) * u64 ≤ f64ValRat ku_hi)
    (h2ku : 2 * f64ValRat ku_hi ≤ f64ValRat two_ku_hi)
    (hden : f64ValRat denom_lo ≤ 1 - f64ValRat two_ku_hi)
    (hden_pos : 0 < f64ValRat denom_lo)
    (hcoeff : f64ValRat ku_hi / f64ValRat denom_lo ≤ f64ValRat coeff_hi) :
    2 * ((k : Rat) * u64) < 1 ∧
    ((k : Rat) * u64) / (1 - 2 * ((k : Rat) * u64)) ≤ f64ValRat coeff_hi := by
  have h2ku_lt1 : 2 * ((k : Rat) * u64) < 1 := by
    have hku_lt := r_mul_lt_r (Rat.natCast_lt_natCast.mpr hk_max) u64_pos
    have hpow : ((2 ^ 51 : Nat) : Rat) * u64 = pow2Z (-2) := by
      unfold u64; rw [← pow2Z_ofNat_eq 51, ← pow2Z_add]; rfl
    have hp2 : pow2Z (-2) = (1 : Rat) / 4 := by
      rw [show (-2 : Int) = -1 + -1 from rfl, pow2Z_add, pow2Z_neg_one, r_half_sq]
    rw [hpow, hp2] at hku_lt
    have h2lt := r_mul_lt_l (by decide : (0 : Rat) < 2) hku_lt
    rw [show (2 : Rat) * (1 / 4) = 1 / 2 by
      rw [← r_half_sq, ← Rat.mul_assoc, r_two_mul_half, Rat.one_mul]] at h2lt
    exact r_lt_tr h2lt r_half_lt_one
  refine ⟨h2ku_lt1, Rat.le_trans ?_ hcoeff⟩
  have hden_le : f64ValRat denom_lo ≤ 1 - 2 * ((k : Rat) * u64) :=
    r_tr hden (r_sub_le Rat.le_refl
      (r_tr (Rat.mul_le_mul_of_nonneg_left hku (by decide : (0 : Rat) ≤ 2)) h2ku))
  have hku_nn : 0 ≤ (k : Rat) * u64 := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt u64_pos)
  have h1 := rat_one_div_le_one_div hden_pos hden_le
  have h2 := Rat.mul_le_mul_of_nonneg_left h1 hku_nn
  have h3 := Rat.mul_le_mul_of_nonneg_right hku
    (rat_div_nonneg (a := (1 : Rat)) (by decide) hden_pos)
  rw [r_mul_one_div, r_mul_one_div] at h2
  rw [r_mul_one_div, r_mul_one_div] at h3
  exact r_tr h2 h3

/-- **Verbatim `iv_dot_f64` (`iv64.h:321-341`) Enclosure Theorem (`<= std3`):**
Given finite outputs of `iv_dot_f64` for `1 ≤ n < 2 ^ 51`, concludes
`f64ValRat lo ≤ S_exact ∧ S_exact ≤ f64ValRat hi`! -/
public theorem iv_dot_rump_enclosure {n : Nat} (hn1 : 1 ≤ n) (hn_max : n < 2 ^ 51)
    {s abs_s nu_hi two_nu_hi denom_lo coeff_hi err_hi lo hi : BitVec 64}
    {S_p S_exact P : Rat} (hP : 0 ≤ P) (habs_nn : 0 ≤ f64ValRat abs_s)
    (hsum : (f64ValRat s - S_p).abs ≤ (ratPow (1 + u64) (n - 1) - 1) * P)
    (habs : (1 - ((n - 1 : Nat) : Rat) * u64) * P ≤ f64ValRat abs_s)
    (hprod : (S_p - S_exact).abs ≤ (u64 / (1 - u64)) * P + ((n : Rat) / (1 - u64)) * eta64)
    (hnu : (n : Rat) * u64 ≤ f64ValRat nu_hi)
    (h2nu : 2 * f64ValRat nu_hi ≤ f64ValRat two_nu_hi)
    (hden : f64ValRat denom_lo ≤ 1 - f64ValRat two_nu_hi)
    (hden_pos : 0 < f64ValRat denom_lo)
    (hcoeff : f64ValRat nu_hi / f64ValRat denom_lo ≤ f64ValRat coeff_hi)
    (herr : f64ValRat coeff_hi * f64ValRat abs_s + (n : Rat) * (2 * eta64) ≤ f64ValRat err_hi)
    (hlo : f64ValRat lo ≤ f64ValRat s - f64ValRat err_hi)
    (hhi : f64ValRat s + f64ValRat err_hi ≤ f64ValRat hi) :
    f64ValRat lo ≤ S_exact ∧ S_exact ≤ f64ValRat hi := by
  have ⟨h2nu_lt1, hcf⟩ := rump_coeff_hi_bound hn_max hnu h2nu hden hden_pos hcoeff
  have hrump := rump_enclosure (Rat.le_of_lt u64_pos) r_u64_le_half (Rat.le_of_lt eta64_pos)
    hn1 h2nu_lt1 hP habs_nn hsum habs hprod
  have herr_bd : (S_exact - f64ValRat s).abs ≤ f64ValRat err_hi := by
    rw [r_abs_sub_comm]
    exact r_tr hrump (r_tr (r_ar (Rat.mul_le_mul_of_nonneg_right hcf habs_nn)) herr)
  exact ⟨r_tr hlo (r_ge_of_abs_le herr_bd), r_tr (r_le_of_abs_le herr_bd) hhi⟩

/-- **Verbatim `bwen_primal_upper` (`bwen_checker.h:384-415`) Residual Enclosure (`<= std3`):**
For `1 ≤ nnz` with `nnz + 1 < 2 ^ 51`, concludes `exact_r.abs ≤ f64ValRat r_abs_hi` and
`ratSq exact_r ≤ ratSq (f64ValRat r_abs_hi)`! -/
public theorem bwen_primal_res_rump_enclosure {nnz : Nat} (hnnz1 : 1 ≤ nnz)
    (hnnz_max : nnz + 1 < 2 ^ 51)
    {r_hat abs_hat ku_hi two_ku_hi denom_lo coeff_hi eta_term_hi err_i r_abs_hi : BitVec 64}
    {S_p exact_r P : Rat} (hP : 0 ≤ P) (habs_nn : 0 ≤ f64ValRat abs_hat)
    (hsum : (f64ValRat r_hat - S_p).abs ≤ (ratPow (1 + u64) nnz - 1) * P)
    (habs : (1 - (nnz : Rat) * u64) * P ≤ f64ValRat abs_hat)
    (hprod : (S_p - exact_r).abs ≤ (u64 / (1 - u64)) * P + ((nnz : Rat) / (1 - u64)) * eta64)
    (hku : ((nnz + 1 : Nat) : Rat) * u64 ≤ f64ValRat ku_hi)
    (h2ku : 2 * f64ValRat ku_hi ≤ f64ValRat two_ku_hi)
    (hden : f64ValRat denom_lo ≤ 1 - f64ValRat two_ku_hi)
    (hden_pos : 0 < f64ValRat denom_lo)
    (hcoeff : f64ValRat ku_hi / f64ValRat denom_lo ≤ f64ValRat coeff_hi)
    (heta_hi : (nnz : Rat) * (2 * eta64) ≤ f64ValRat eta_term_hi)
    (herr : f64ValRat coeff_hi * f64ValRat abs_hat + f64ValRat eta_term_hi ≤ f64ValRat err_i)
    (hrabs : (f64ValRat r_hat).abs + f64ValRat err_i ≤ f64ValRat r_abs_hi) :
    exact_r.abs ≤ f64ValRat r_abs_hi ∧ ratSq exact_r ≤ ratSq (f64ValRat r_abs_hi) := by
  have ⟨h2ku_lt1, hcf⟩ := rump_coeff_hi_bound hnnz_max hku h2ku hden hden_pos hcoeff
  have hrump := rump_enclosure (k := nnz + 1) (m_prod := nnz)
    (Rat.le_of_lt u64_pos) r_u64_le_half (Rat.le_of_lt eta64_pos)
    (Nat.le_succ_of_le hnnz1) h2ku_lt1 hP habs_nn
    (by rw [Nat.add_sub_cancel]; exact hsum) (by rw [Nat.add_sub_cancel]; exact habs) hprod
  have herr_bd : (f64ValRat r_hat - exact_r).abs ≤ f64ValRat err_i :=
    r_tr hrump (r_tr (r_add_le (Rat.mul_le_mul_of_nonneg_right hcf habs_nn) heta_hi) herr)
  have hex_le : exact_r.abs ≤ f64ValRat r_abs_hi := by
    have h1 : exact_r.abs ≤ (f64ValRat r_hat - exact_r).abs + (f64ValRat r_hat).abs := by
      rw [r_abs_sub_comm]; exact r_abs_le_of_diff
    rw [Rat.add_comm] at h1
    exact r_tr (r_tr h1 (r_al herr_bd)) hrabs
  refine ⟨hex_le, rat_sq_le_sq_of_abs_le ?_⟩
  rw [r_abs_nn (r_tr (rat_abs_nonneg exact_r) hex_le)]; exact hex_le

/-- **Verbatim `bwen_primal_lower` (`bwen_checker.h`) Residual Lower Enclosure (`<= std3`):**
For `1 ≤ nnz` with `nnz + 1 < 2 ^ 51`, concludes `f64ValRat r_abs_lo ≤ exact_r.abs` and
`0 ≤ f64ValRat r_abs_lo → ratSq (f64ValRat r_abs_lo) ≤ ratSq exact_r`! -/
public theorem bwen_primal_res_rump_lower {nnz : Nat} (hnnz1 : 1 ≤ nnz)
    (hnnz_max : nnz + 1 < 2 ^ 51)
    {r_hat abs_hat ku_hi two_ku_hi denom_lo coeff_hi eta_term_hi err_i r_abs_lo : BitVec 64}
    {S_p exact_r P : Rat} (hP : 0 ≤ P) (habs_nn : 0 ≤ f64ValRat abs_hat)
    (hsum : (f64ValRat r_hat - S_p).abs ≤ (ratPow (1 + u64) nnz - 1) * P)
    (habs : (1 - (nnz : Rat) * u64) * P ≤ f64ValRat abs_hat)
    (hprod : (S_p - exact_r).abs ≤ (u64 / (1 - u64)) * P + ((nnz : Rat) / (1 - u64)) * eta64)
    (hku : ((nnz + 1 : Nat) : Rat) * u64 ≤ f64ValRat ku_hi)
    (h2ku : 2 * f64ValRat ku_hi ≤ f64ValRat two_ku_hi)
    (hden : f64ValRat denom_lo ≤ 1 - f64ValRat two_ku_hi)
    (hden_pos : 0 < f64ValRat denom_lo)
    (hcoeff : f64ValRat ku_hi / f64ValRat denom_lo ≤ f64ValRat coeff_hi)
    (heta_hi : (nnz : Rat) * (2 * eta64) ≤ f64ValRat eta_term_hi)
    (herr : f64ValRat coeff_hi * f64ValRat abs_hat + f64ValRat eta_term_hi ≤ f64ValRat err_i)
    (hrabs : f64ValRat r_abs_lo ≤ (f64ValRat r_hat).abs - f64ValRat err_i) :
    f64ValRat r_abs_lo ≤ exact_r.abs ∧
    (0 ≤ f64ValRat r_abs_lo → ratSq (f64ValRat r_abs_lo) ≤ ratSq exact_r) := by
  have ⟨h2ku_lt1, hcf⟩ := rump_coeff_hi_bound hnnz_max hku h2ku hden hden_pos hcoeff
  have hrump := rump_enclosure (k := nnz + 1) (m_prod := nnz)
    (Rat.le_of_lt u64_pos) r_u64_le_half (Rat.le_of_lt eta64_pos)
    (Nat.le_succ_of_le hnnz1) h2ku_lt1 hP habs_nn
    (by rw [Nat.add_sub_cancel]; exact hsum) (by rw [Nat.add_sub_cancel]; exact habs) hprod
  have herr_bd : (f64ValRat r_hat - exact_r).abs ≤ f64ValRat err_i :=
    r_tr hrump (r_tr (r_add_le (Rat.mul_le_mul_of_nonneg_right hcf habs_nn) heta_hi) herr)
  have hlo_le : f64ValRat r_abs_lo ≤ exact_r.abs := by
    have h1 := r_tr (r_abs_le_of_diff (a := f64ValRat r_hat) (b := exact_r)) (r_ar herr_bd)
    rw [Rat.add_comm (f64ValRat err_i)] at h1
    have h2 := r_sub_le h1 (Rat.le_refl (a := f64ValRat err_i))
    rw [Rat.sub_eq_add_neg (exact_r.abs + _), Rat.add_assoc,
      Rat.add_neg_cancel, Rat.add_zero] at h2
    exact r_tr hrabs h2
  refine ⟨hlo_le, fun hnn => rat_sq_le_sq_of_abs_le ?_⟩
  rw [r_abs_nn hnn]; exact hlo_le

/-! ## 4. Sequential & Tree FMA Rounding Bounds (`bwen_fast_dot`, `bwen_refresh_residual`) -/

/-- Accumulation coefficient for subnormal `eta` across `k` sequential FMA steps:
`fmaEtaCoeff u 0 = 0`, `fmaEtaCoeff u (k + 1) = (1 + u) * fmaEtaCoeff u k + 1`. -/
@[expose] public def fmaEtaCoeff (u : Rat) : Nat → Rat
  | 0 => 0
  | k + 1 => (1 + u) * fmaEtaCoeff u k + 1

public theorem fmaEtaCoeff_nonneg {u : Rat} (hu : 0 ≤ u) : ∀ k : Nat, 0 ≤ fmaEtaCoeff u k
  | 0 => by unfold fmaEtaCoeff; exact Rat.le_refl
  | k + 1 => by
    unfold fmaEtaCoeff
    exact Rat.add_nonneg
      (Rat.mul_nonneg (Rat.add_nonneg (by decide) hu) (fmaEtaCoeff_nonneg hu k)) (by decide)

public theorem fmaEtaCoeff_le {u : Rat} (hu : 0 ≤ u) :
    ∀ k : Nat, fmaEtaCoeff u k ≤ (k : Rat) * ratPow (1 + u) k
  | 0 => by
    unfold fmaEtaCoeff; rw [ratPow_zero, show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul]
    exact Rat.le_refl
  | k + 1 => by
    unfold fmaEtaCoeff
    rw [ratPow_succ, Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]
    have hm := Rat.mul_le_mul_of_nonneg_left (fmaEtaCoeff_le hu k)
      (Rat.add_nonneg (by decide : (0 : Rat) ≤ 1) hu)
    have hge1 : 1 ≤ ratPow (1 + u) (k + 1) := by
      have := ratPow_mono_of_ge_one (r_le_add_r hu) (Nat.zero_le (k + 1))
      rwa [ratPow_zero] at this
    rw [ratPow_succ] at hge1
    have htot := r_add_le hm hge1
    rw [Rat.add_mul (k : Rat) 1, Rat.one_mul]
    rwa [show (1 + u) * ((k : Rat) * ratPow (1 + u) k) =
      (k : Rat) * ((1 + u) * ratPow (1 + u) k) by ac_rfl] at htot

/-- Single FMA step error propagation from an accumulator with depth `d0` and `eta`-coeff `c0`. -/
public theorem fmaStep_err {u eta s0 E0 A0 term s1 c0 : Rat} {d0 : Nat}
    (hu : 0 ≤ u) (_heta : 0 ≤ eta) (_hA0 : 0 ≤ A0) (hE0 : E0.abs ≤ A0)
    (h0 : (s0 - E0).abs ≤ (ratPow (1 + u) d0 - 1) * A0 + c0 * eta)
    (hf : MixedRnErr u eta (term + s0) s1) :
    (s1 - (E0 + term)).abs ≤
      (ratPow (1 + u) (d0 + 1) - 1) * (A0 + term.abs) + ((1 + u) * c0 + 1) * eta := by
  unfold MixedRnErr at hf
  have hge1 : 1 ≤ ratPow (1 + u) d0 := by
    have := ratPow_mono_of_ge_one (r_le_add_r hu) (Nat.zero_le d0)
    rwa [ratPow_zero] at this
  have hs0 : s0.abs ≤ ratPow (1 + u) d0 * A0 + c0 * eta := by
    have h1 := r_tr r_abs_le_of_diff (r_add_le h0 hE0)
    rw [show (ratPow (1 + u) d0 - 1) * A0 + c0 * eta + A0 =
        ((ratPow (1 + u) d0 - 1) * A0 + A0) + c0 * eta by ac_rfl,
      r_sub_mul, Rat.one_mul, Rat.sub_add_cancel] at h1
    exact h1
  have hts : (term + s0).abs ≤ ratPow (1 + u) d0 * (A0 + term.abs) + c0 * eta := by
    have h1 := r_tr (rat_abs_add_le term s0) (r_add_le
      (by have h := Rat.mul_le_mul_of_nonneg_right hge1 (rat_abs_nonneg term)
          rwa [Rat.one_mul] at h) hs0)
    rw [show ratPow (1 + u) d0 * term.abs + (ratPow (1 + u) d0 * A0 + c0 * eta) =
        ratPow (1 + u) d0 * (A0 + term.abs) + c0 * eta by rw [Rat.mul_add]; ac_rfl] at h1
    exact h1
  have htri : (s1 - (E0 + term)).abs ≤ (s1 - (term + s0)).abs + (s0 - E0).abs := by
    have h := r_abs_tri (a := s1) (b := term + s0) (c := E0 + term)
    rwa [show term + s0 - (E0 + term) = s0 - E0 by
      simp only [Rat.sub_eq_add_neg, Rat.neg_add]
      rw [show term + s0 + (-E0 + -term) = (s0 + -E0) + (term + -term) by ac_rfl,
        Rat.add_neg_cancel, Rat.add_zero]] at h
  have hu_ts := Rat.mul_le_mul_of_nonneg_left hts hu
  have hterm_nn := Rat.mul_nonneg (r_sub_nn hge1) (rat_abs_nonneg term)
  have htot := r_tr (r_tr htri (r_add_le (r_tr hf (r_ar hu_ts)) h0)) (r_le_add_r hterm_nn)
  rw [ratPow_succ]
  have hrhs : u * (ratPow (1 + u) d0 * (A0 + term.abs) + c0 * eta) + eta +
      ((ratPow (1 + u) d0 - 1) * A0 + c0 * eta) + (ratPow (1 + u) d0 - 1) * term.abs =
      ((1 + u) * ratPow (1 + u) d0 - 1) * (A0 + term.abs) + ((1 + u) * c0 + 1) * eta := by
    simp only [Rat.mul_add, Rat.add_mul, Rat.one_mul, Rat.sub_eq_add_neg]; ac_rfl
  rwa [hrhs] at htot

/-- Sequential FMA accumulation bound from an arbitrary initial accumulator `(s 0, E0, A0)`
with depth `d0` and `eta`-coeff `c0` (handles the tail loop of `bwen_fast_dot` directly). -/
public theorem fmaSeq_from_err {u eta E0 A0 c0 : Rat} {d0 : Nat}
    (hu : 0 ≤ u) (heta : 0 ≤ eta) (hA0 : 0 ≤ A0) (hE0 : E0.abs ≤ A0)
    (term s : Nat → Rat)
    (h0 : (s 0 - E0).abs ≤ (ratPow (1 + u) d0 - 1) * A0 + c0 * eta)
    (hstep : ∀ k, MixedRnErr u eta (term k + s k) (s (k + 1))) :
    ∀ m : Nat,
      let E := E0 + (List.range m).foldl (fun acc i => acc + term i) 0
      let A := A0 + (List.range m).foldl (fun acc i => acc + (term i).abs) 0
      (s m - E).abs ≤
        (ratPow (1 + u) (d0 + m) - 1) * A +
        (ratPow (1 + u) m * c0 + fmaEtaCoeff u m) * eta := by
  intro m; induction m with
  | zero =>
    simp only [List.range_zero, List.foldl_nil, Nat.add_zero, ratPow_zero, fmaEtaCoeff]
    rw [Rat.add_zero, Rat.add_zero, Rat.one_mul, Rat.add_zero]; exact h0
  | succ k ih =>
    dsimp only at ih ⊢
    rw [foldl_range_succ term k, foldl_range_succ (fun i => (term i).abs) k]
    have hst := fmaStep_err hu heta
      (Rat.add_nonneg hA0 (foldl_range_nonneg (fun i => rat_abs_nonneg (term i)) k))
      (r_tr (rat_abs_add_le _ _) (r_add_le hE0 (foldl_range_abs_le term k)))
      ih (hstep k)
    rw [← Nat.add_assoc d0 k 1, ratPow_succ (1 + u) k,
      show fmaEtaCoeff u (k + 1) = (1 + u) * fmaEtaCoeff u k + 1 from rfl,
      ← Rat.add_assoc E0, ← Rat.add_assoc A0]
    have he3 : (1 + u) * ratPow (1 + u) k * c0 + ((1 + u) * fmaEtaCoeff u k + 1) =
        (1 + u) * (ratPow (1 + u) k * c0 + fmaEtaCoeff u k) + 1 := by
      rw [Rat.mul_add, Rat.mul_assoc, Rat.add_assoc]
    rw [he3]; exact hst

/-- Sequential FMA accumulation bound from exact initial `s 0` over `m` steps:
covers each lane of `bwen_fast_dot` (`s 0 = 0`) and `bwen_refresh_residual` (`s 0 = y[i]`). -/
public theorem fmaSeq_err {u eta : Rat} (hu : 0 ≤ u) (heta : 0 ≤ eta)
    (term s : Nat → Rat)
    (hstep : ∀ k, MixedRnErr u eta (term k + s k) (s (k + 1))) :
    ∀ m : Nat,
      let E := s 0 + (List.range m).foldl (fun acc i => acc + term i) 0
      let A := (s 0).abs + (List.range m).foldl (fun acc i => acc + (term i).abs) 0
      (s m - E).abs ≤ (ratPow (1 + u) m - 1) * A + fmaEtaCoeff u m * eta := by
  intro m
  have h := fmaSeq_from_err (d0 := 0) (c0 := 0) (E0 := s 0) (A0 := (s 0).abs)
    hu heta (rat_abs_nonneg (s 0)) Rat.le_refl term s
    (by rw [ratPow_zero, Rat.sub_self, Rat.sub_self, r_abs_zero, Rat.zero_mul, Rat.zero_mul,
      Rat.add_zero]; exact Rat.le_refl) hstep m
  dsimp only at h ⊢
  rw [Nat.zero_add, Rat.mul_zero, Rat.zero_add] at h
  exact h

/-- Binary pure-relative-error addition-tree combination step for accumulators carrying an
additive `eta` floor (combines the 4 FMA lanes of `bwen_fast_dot` via `f64Add`). -/
public theorem fmaAdd_combine_err {u eta sL sR E_L E_R A_L A_R cL cR s : Rat} {dL dR : Nat}
    (hu : 0 ≤ u) (_heta : 0 ≤ eta) (hAL : 0 ≤ A_L) (hAR : 0 ≤ A_R)
    (hEL : E_L.abs ≤ A_L) (hER : E_R.abs ≤ A_R)
    (hL : (sL - E_L).abs ≤ (ratPow (1 + u) dL - 1) * A_L + cL * eta)
    (hR : (sR - E_R).abs ≤ (ratPow (1 + u) dR - 1) * A_R + cR * eta)
    (hadd : (s - (sL + sR)).abs ≤ u * (sL + sR).abs) :
    (s - (E_L + E_R)).abs ≤
      (ratPow (1 + u) (max dL dR + 1) - 1) * (A_L + A_R) +
      (1 + u) * (cL + cR) * eta := by
  let d := max dL dR
  have hpL := ratPow_mono_of_ge_one (r_le_add_r hu) (Nat.le_max_left dL dR)
  have hpR := ratPow_mono_of_ge_one (r_le_add_r hu) (Nat.le_max_right dL dR)
  have hL' : (sL - E_L).abs ≤ (ratPow (1 + u) d - 1) * A_L + cL * eta :=
    r_tr hL (r_ar (Rat.mul_le_mul_of_nonneg_right (r_sub_le hpL Rat.le_refl) hAL))
  have hR' : (sR - E_R).abs ≤ (ratPow (1 + u) d - 1) * A_R + cR * eta :=
    r_tr hR (r_ar (Rat.mul_le_mul_of_nonneg_right (r_sub_le hpR Rat.le_refl) hAR))
  have hsL : sL.abs ≤ ratPow (1 + u) d * A_L + cL * eta := by
    have h1 := r_tr r_abs_le_of_diff (r_add_le hL' hEL)
    rw [show (ratPow (1 + u) d - 1) * A_L + cL * eta + A_L =
        ((ratPow (1 + u) d - 1) * A_L + A_L) + cL * eta by ac_rfl,
      r_sub_mul, Rat.one_mul, Rat.sub_add_cancel] at h1
    exact h1
  have hsR : sR.abs ≤ ratPow (1 + u) d * A_R + cR * eta := by
    have h1 := r_tr r_abs_le_of_diff (r_add_le hR' hER)
    rw [show (ratPow (1 + u) d - 1) * A_R + cR * eta + A_R =
        ((ratPow (1 + u) d - 1) * A_R + A_R) + cR * eta by ac_rfl,
      r_sub_mul, Rat.one_mul, Rat.sub_add_cancel] at h1
    exact h1
  have hsum : (sL + sR).abs ≤ ratPow (1 + u) d * (A_L + A_R) + (cL + cR) * eta := by
    have h1 := r_tr (rat_abs_add_le sL sR) (r_add_le hsL hsR)
    rw [show ratPow (1 + u) d * A_L + cL * eta + (ratPow (1 + u) d * A_R + cR * eta) =
        ratPow (1 + u) d * (A_L + A_R) + (cL + cR) * eta by
      rw [Rat.mul_add, Rat.add_mul]; ac_rfl] at h1
    exact h1
  have htri : (s - (E_L + E_R)).abs ≤ (s - (sL + sR)).abs + ((sL - E_L).abs + (sR - E_R).abs) := by
    have h1 := r_abs_tri (a := s) (b := sL + sR) (c := E_L + E_R)
    have h2 : (sL + sR - (E_L + E_R)).abs ≤ (sL - E_L).abs + (sR - E_R).abs := by
      have h := rat_abs_add_le (sL - E_L) (sR - E_R)
      rwa [show sL - E_L + (sR - E_R) = sL + sR - (E_L + E_R) by
        simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl] at h
    exact r_tr h1 (r_al h2)
  have htot := r_tr htri (r_add_le (r_tr hadd (Rat.mul_le_mul_of_nonneg_left hsum hu))
    (r_add_le hL' hR'))
  rw [show max dL dR + 1 = d + 1 from rfl, ratPow_succ]
  have hrhs : u * (ratPow (1 + u) d * (A_L + A_R) + (cL + cR) * eta) +
      ((ratPow (1 + u) d - 1) * A_L + cL * eta + ((ratPow (1 + u) d - 1) * A_R + cR * eta)) =
      ((1 + u) * ratPow (1 + u) d - 1) * (A_L + A_R) + (1 + u) * (cL + cR) * eta := by
    simp only [Rat.mul_add, Rat.add_mul, Rat.one_mul, Rat.sub_eq_add_neg]; ac_rfl
  rwa [hrhs] at htot

end

end LeanQbe.T.Examples.NumOpt.Spec
