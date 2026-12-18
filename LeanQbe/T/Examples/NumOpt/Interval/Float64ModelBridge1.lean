/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Interval.Float64Rat
import Init.Data.Rat.Lemmas

/-!
# `NumOpt.Spec.Float64ModelBridge1`: Bit-Level ↔ `UnpackedFloat` & Master `roundWithAccuracy`

Pure Tier-0 (`Init`-only, `0` Mathlib, `<= std3`) bridge connecting Lean's IEEE-754 `binary64`
model (`Float.Model.UnpackedFloat` / `LeanQbe.T.Ops`) to exact `Rat` arithmetic (`Float64Rat`):
1. Bit-level ↔ `UnpackedFloat` equivalence (`f64IsFinite_iff_isFinite`, `f64ToRat?_eq_some_iff`,
   `fcmpLeaf_eq_rat_*` for all 6 ordered comparisons, `f64ValRat_fabs`, `ivNextUp`/`ivNextDn`).
2. Master `roundWithAccuracy .binary64` theorem via `AccBracket` invariance under
   `ExtendedMantissa.shiftRightOne`, proving both `IsNearestF64` and `MixedRnErr u64 eta64` for
   `add`, `sub`, `mul`, `div`, `fma`, `uitofp`, `sitofp`, plus pure-relative-error subnormal
   addition (`fadd_exact_subnormal_relErr`, `fsub_exact_subnormal_relErr`) and `sqrt_bracket_rat`.
3. Rump / Jeannerod-Rump dot-product and primal-residual enclosure theorems matching
   `iv64.h:315-341` and `bwen_checker.h:384-415` verbatim.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Spec

open LeanQbe.T Float.Model

/-! ## 1. Bit-Level ↔ `Float.Model.UnpackedFloat` Equivalence -/

/-- Exact `iv64.h:122-142` `f64_next_up` bit-level model (`-eta` canonicalizes to `+0.0`). -/
@[expose] public def ivNextUp (b : BitVec 64) : BitVec 64 :=
  let mag := b &&& 0x7FFFFFFFFFFFFFFF#64
  if 0x7FF0000000000000#64 < mag then 0x7FF8000000000000#64
  else if b == 0x7FF0000000000000#64 then b
  else if mag == 0#64 then 1#64
  else if (b &&& 0x8000000000000000#64) != 0#64 then
    let nu := b - 1#64
    if nu == 0x8000000000000000#64 then 0#64 else nu
  else b + 1#64

/-- Exact `iv64.h:144-160` `f64_next_dn` bit-level model. -/
@[expose] public def ivNextDn (b : BitVec 64) : BitVec 64 :=
  let mag := b &&& 0x7FFFFFFFFFFFFFFF#64
  if 0x7FF0000000000000#64 < mag then 0x7FF8000000000000#64
  else if b == 0xFFF0000000000000#64 then b
  else if mag == 0#64 then 0x8000000000000001#64
  else if (b &&& 0x8000000000000000#64) == 0#64 then b - 1#64
  else b + 1#64

public section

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
private theorem r_le_add_r {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := r_al (c := a) hb; rwa [Rat.add_zero] at h
private theorem r_le_add_l {a b : Rat} (ha : 0 ≤ a) : b ≤ a + b := by
  have h := r_ar (c := b) ha; rwa [Rat.zero_add] at h
private theorem r_neg_nn {a : Rat} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := Rat.neg_le_neg h; rwa [Rat.neg_zero] at h1
private theorem r_neg_np {a : Rat} (h : 0 ≤ a) : -a ≤ 0 := by
  have h1 := Rat.neg_le_neg h; rwa [Rat.neg_zero] at h1
private theorem r_neg_lt_neg {a b : Rat} (h : a < b) : -b < -a :=
  Rat.not_le.mp fun hle => Rat.not_le.mpr h (by
    have := Rat.neg_le_neg hle; rwa [Rat.neg_neg, Rat.neg_neg] at this)
private theorem r_neg_pos {a : Rat} (h : 0 < a) : -a < 0 := by
  have := r_neg_lt_neg h; rwa [Rat.neg_zero] at this
private theorem r_neg_sub (a b : Rat) : -(a - b) = b - a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]
private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
private theorem r_neg_one_mul (a : Rat) : (-1 : Rat) * a = -a := by
  rw [Rat.neg_mul, Rat.one_mul]
private theorem r_add_lt_r {a b c : Rat} (h : a < b) : a + c < b + c :=
  Rat.not_le.mp fun hle => Rat.not_le.mpr h (Rat.add_le_add_right.mp hle)
private theorem r_lt_of_sub_pos {a b : Rat} (h : 0 < b - a) : a < b := by
  have h1 := r_add_lt_r (c := a) h; rwa [Rat.zero_add, Rat.sub_add_cancel] at h1
private theorem r_sub_pos_of_lt {a b : Rat} (h : a < b) : 0 < b - a :=
  (Rat.lt_iff_sub_pos a b).mp h
private theorem r_mul_lt_r {a b c : Rat} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  have hp := rat_mul_pos (r_sub_pos_of_lt h) hc
  rw [r_sub_mul] at hp; exact r_lt_of_sub_pos hp
private theorem r_div_mul_cancel {d : Rat} (hd : d ≠ 0) (x : Rat) : x / d * d = x := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel d hd, Rat.mul_one]
private theorem r_half_mul (x : Rat) : (1 / 2 : Rat) * x = x / 2 := by
  rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
private theorem r_abs_nn {x : Rat} (h : 0 ≤ x) : x.abs = x := by rw [rat_abs_eq, ite_eq_left h]
private theorem r_abs_np {x : Rat} (h : x ≤ 0) : x.abs = -x := by
  rw [rat_abs_eq]; split
  · rename_i h0; have hx := Rat.le_antisymm h h0; rw [hx, Rat.neg_zero]
  · rfl
private theorem r_half_pos : (0 : Rat) < 1 / 2 := rat_div_pos (by decide) (by decide)
private theorem r_half_mul_two : (1 / 2 : Rat) * 2 = 1 :=
  r_div_mul_cancel (by decide : (2 : Rat) ≠ 0) 1
private theorem r_two_eq : (2 : Rat) = 1 + 1 := by
  change ((2 : Nat) : Rat) = ((1 : Nat) : Rat) + ((1 : Nat) : Rat); rw [← Rat.natCast_add]
private theorem r_half_add_half_one : (1 / 2 : Rat) + 1 / 2 = 1 := by
  have hm : ((1 / 2 : Rat) + 1 / 2) * 2 = 1 * 2 := by
    rw [Rat.add_mul, r_half_mul_two, Rat.one_mul, ← r_two_eq]
  exact (Rat.mul_div_cancel (by decide : (2 : Rat) ≠ 0)).symm.trans
    ((congrArg (· / 2) hm).trans (Rat.mul_div_cancel (by decide : (2 : Rat) ≠ 0)))
private theorem r_one_sub_half : (1 : Rat) + -(1 / 2) = 1 / 2 := by
  have h := congrArg (· + -(1 / 2)) r_half_add_half_one
  rw [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at h; exact h.symm
private theorem r_half_lt_one : (1 / 2 : Rat) < 1 := by
  apply r_lt_of_sub_pos; rw [Rat.sub_eq_add_neg, r_one_sub_half]; exact r_half_pos
private theorem r_one_add_half_lt_two : (1 : Rat) + 1 / 2 < 2 := by
  have h := r_add_lt_r (c := (1 : Rat)) r_half_lt_one
  rw [Rat.add_comm (1 / 2) 1, ← r_two_eq] at h; exact h
private theorem r_half_add_half (x : Rat) : x / 2 + x / 2 = x := by
  rw [← r_half_mul, ← Rat.add_mul, r_half_add_half_one, Rat.one_mul]
private theorem i_lt_of_le_ne {a b : Int} (h : a ≤ b) (hne : a ≠ b) : a < b := by
  rcases Int.lt_trichotomy a b with hlt | rfl | hgt
  · exact hlt
  · exact False.elim (hne rfl)
  · exact False.elim (Int.not_le.mpr hgt h)
private theorem i_sub_nonpos {a b : Int} (h : a ≤ b) : a - b ≤ 0 := by
  have h1 := Int.add_le_add_right h (-b); rwa [Int.add_right_neg, ← Int.sub_eq_add_neg] at h1
private theorem i_sub_le_of_le_add {a b c : Int} (h : a ≤ c + b) : a - b ≤ c := by
  have h1 := Int.add_le_add_right h (-b)
  rwa [Int.add_assoc, Int.add_right_neg, Int.add_zero, ← Int.sub_eq_add_neg] at h1

private theorem two_pow64_eq : 2 ^ 64 = 2 ^ 63 + 2 ^ 63 := by rw [Nat.pow_succ, Nat.mul_two]
private theorem two_pow53_eq : 2 ^ 53 = 2 ^ 52 + 2 ^ 52 := by rw [Nat.pow_succ, Nat.mul_two]
private theorem two_pow63_eq : 2 ^ 63 = 2048 * 2 ^ 52 := by
  change 2 ^ 63 = 2 ^ 11 * 2 ^ 52; rw [← Nat.pow_add]
private theorem pinf_lt_63 : 2047 * 2 ^ 52 < 2 ^ 63 := by
  rw [two_pow63_eq]; exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos 52)
private theorem pinf_add1_lt_63 : 2047 * 2 ^ 52 + 1 < 2 ^ 63 := by
  rw [two_pow63_eq, show (2048 : Nat) = 2047 + 1 from rfl, Nat.add_mul, Nat.one_mul]
  exact Nat.add_lt_add_left
    (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by decide))) _
private theorem nat_div_mod_unique {d a₁ b₁ a₂ b₂ : Nat} (hb1 : b₁ < d) (hb2 : b₂ < d)
    (h : a₁ * d + b₁ = a₂ * d + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) hb1
  have hdiv := congrArg (· / d) h; have hmod := congrArg (· % d) h
  rw [Nat.mul_comm a₁ d, Nat.mul_comm a₂ d] at hdiv hmod
  rw [Nat.mul_add_div hd, Nat.mul_add_div hd, Nat.div_eq_of_lt hb1, Nat.div_eq_of_lt hb2,
    Nat.add_zero, Nat.add_zero] at hdiv
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] at hmod
  exact ⟨hdiv, hmod⟩
private theorem nat_mod_ge {a d : Nat} (hge : d ≤ a) (hlt : a < d + d) : a % d = a - d := by
  rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (Nat.sub_lt_left_of_lt_add hge hlt)]
private theorem nat_div_ge {a d : Nat} (hge : d ≤ a) (hlt : a < d + d) : a / d = 1 := by
  have hd : 0 < d := Nat.pos_of_ne_zero fun h => by subst h; exact Nat.not_lt_zero _ hlt
  rw [Nat.div_eq_sub_div hd hge, Nat.div_eq_of_lt (Nat.sub_lt_left_of_lt_add hge hlt)]
private theorem nat_sub1_add {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) : a - 1 + b = a + (b - 1) := by
  rw [Nat.add_comm (a - 1), ← Nat.add_sub_assoc ha, Nat.add_comm b a, Nat.add_sub_assoc hb]
private theorem int_add_toNat_sub {a b : Int} (h : a ≤ b) : a + ((b - a).toNat : Int) = b := by
  rw [Int.toNat_of_nonneg (Int.sub_nonneg.mpr h), Int.add_comm, Int.sub_add_cancel]
private theorem int_sub_toNat_sub {a b : Int} (h : a ≤ b) : b - ((b - a).toNat : Int) = a := by
  rw [Int.toNat_of_nonneg (Int.sub_nonneg.mpr h), Int.sub_eq_add_neg, Int.sub_eq_add_neg,
    Int.neg_add, Int.neg_neg, show b + (-b + a) = (b + -b) + a by ac_rfl,
    Int.add_right_neg, Int.zero_add]

theorem pow2Z_ofNat_eq (k : Nat) : pow2Z (k : Int) = ((2 ^ k : Nat) : Rat) := by
  rw [pow2Z_ofNat, pow2Nat_eq_natCast]

theorem pow2Z_sub_one (e : Int) : pow2Z (e - 1) = pow2Z e / 2 := by
  have h := pow2Z_add_one (e - 1)
  rw [Int.sub_add_cancel] at h
  rw [h, Rat.mul_comm, Rat.mul_div_cancel (by decide : (2 : Rat) ≠ 0)]

theorem signRat_mul (s₁ s₂ : UnpackedFloat.Sign) :
    signRat (s₁ * s₂) = signRat s₁ * signRat s₂ := by
  cases s₁ <;> cases s₂
  · change (1 : Rat) = (-1) * (-1); rw [r_neg_one_mul, Rat.neg_neg]
  · change (-1 : Rat) = (-1) * 1; rw [Rat.mul_one]
  · change (-1 : Rat) = 1 * (-1); rw [Rat.one_mul]
  · change (1 : Rat) = 1 * 1; rw [Rat.one_mul]
theorem signRat_div (s₁ s₂ : UnpackedFloat.Sign) :
    signRat (s₁ / s₂) = signRat s₁ * signRat s₂ := by
  cases s₁ <;> cases s₂
  · change (1 : Rat) = (-1) * (-1); rw [r_neg_one_mul, Rat.neg_neg]
  · change (-1 : Rat) = (-1) * 1; rw [Rat.mul_one]
  · change (-1 : Rat) = 1 * (-1); rw [Rat.one_mul]
  · change (1 : Rat) = 1 * 1; rw [Rat.one_mul]
theorem signRat_neg (s : UnpackedFloat.Sign) : signRat (-s) = -signRat s := by
  cases s <;> decide
theorem signRat_abs (s : UnpackedFloat.Sign) : (signRat s).abs = 1 := by
  cases s <;> decide

theorem signRat_mul_abs (s : UnpackedFloat.Sign) (x : Rat) : (signRat s * x).abs = x.abs := by
  rw [rat_abs_mul, signRat_abs, Rat.one_mul]

theorem signRat_apply (s : UnpackedFloat.Sign) (m : Nat) :
    ((s.apply (m : Int)) : Rat) = signRat s * (m : Rat) := by
  cases s
  · change ((- (m : Int) : Int) : Rat) = (-1 : Rat) * (m : Rat)
    rw [Rat.intCast_neg, Rat.intCast_natCast, r_neg_one_mul]
  · change (((m : Int) : Rat)) = (1 : Rat) * (m : Rat)
    rw [Rat.intCast_natCast, Rat.one_mul]

private theorem mask52_toNat : (0x000FFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 52 - 1 := rfl
private theorem mask11_toNat : (0x7FF#64 : BitVec 64).toNat = 2 ^ 11 - 1 := rfl
private theorem mask63_toNat : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 63 - 1 := rfl
private theorem msb64_toNat : (0x8000000000000000#64 : BitVec 64).toNat = 2 ^ 63 := rfl
private theorem pinf64_toNat : (0x7FF0000000000000#64 : BitVec 64).toNat = 2047 * 2 ^ 52 := rfl
private theorem ninf64_toNat :
    (0xFFF0000000000000#64 : BitVec 64).toNat = 2 ^ 63 + 2047 * 2 ^ 52 := rfl

theorem f64Mant_lt (b : BitVec 64) : f64Mant b < 2 ^ 52 := by
  unfold f64Mant; rw [BitVec.toNat_and, mask52_toNat, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos 52)

theorem f64Exp_lt (b : BitVec 64) : f64Exp b < 2 ^ 11 := by
  unfold f64Exp; rw [BitVec.toNat_and, mask11_toNat, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos 11)

theorem f64AbsBits_toNat (b : BitVec 64) :
    (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat = b.toNat % 2 ^ 63 := by
  rw [BitVec.toNat_and, mask63_toNat, Nat.and_two_pow_sub_one_eq_mod]

theorem f64AbsBits_eq_exp_mant (b : BitVec 64) :
    (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat = f64Exp b * 2 ^ 52 + f64Mant b := by
  rw [f64AbsBits_toNat]; unfold f64Exp f64Mant
  simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, mask11_toNat, mask52_toNat,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ 63 = 2 ^ 52 * 2 ^ 11 := by rw [← Nat.pow_add]
  have hdiv : (b.toNat % 2 ^ 63) / 2 ^ 52 = (b.toNat / 2 ^ 52) % 2 ^ 11 := by
    rw [hpow, Nat.mod_mul_right_div_self]
  have hmod : (b.toNat % 2 ^ 63) % 2 ^ 52 = b.toNat % 2 ^ 52 := by
    rw [hpow, Nat.mod_mul_right_mod]
  have hdm := Nat.div_add_mod (b.toNat % 2 ^ 63) (2 ^ 52)
  rw [hdiv, hmod, Nat.mul_comm] at hdm; exact hdm.symm

theorem f64Sign_iff_ge (b : BitVec 64) : f64Sign b = true ↔ 2 ^ 63 ≤ b.toNat := by
  unfold f64Sign; rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hlt := b.isLt; rw [two_pow64_eq] at hlt
  by_cases hge : 2 ^ 63 ≤ b.toNat
  · rw [nat_div_ge hge hlt]; exact ⟨fun _ => hge, fun _ => rfl⟩
  · rw [Nat.div_eq_of_lt (Nat.lt_of_not_le hge)]
    exact ⟨fun h => Bool.noConfusion h, fun h => absurd h hge⟩

theorem f64_toNat_decomp (b : BitVec 64) :
    b.toNat = (if f64Sign b then 2 ^ 63 else 0) + f64Exp b * 2 ^ 52 + f64Mant b := by
  have habs := f64AbsBits_eq_exp_mant b; rw [f64AbsBits_toNat] at habs
  have hlt := b.isLt; rw [two_pow64_eq] at hlt
  by_cases hs : f64Sign b = true
  · have hge := (f64Sign_iff_ge b).mp hs; rw [ite_eq_left hs, Nat.add_assoc, ← habs,
      nat_mod_ge hge hlt, Nat.add_sub_of_le hge]
  · have hlt63 : b.toNat < 2 ^ 63 := Nat.lt_of_not_le fun hge => hs ((f64Sign_iff_ge b).mpr hge)
    rw [ite_eq_right hs, Nat.zero_add, ← habs, Nat.mod_eq_of_lt hlt63]

theorem f64Sign_iff_mask (b : BitVec 64) :
    f64Sign b = true ↔ (b &&& 0x8000000000000000#64) ≠ 0#64 := by
  rw [f64Sign_iff_ge]
  have hand : (b &&& 0x8000000000000000#64).toNat =
      if 2 ^ 63 ≤ b.toNat then 2 ^ 63 else 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [BitVec.toNat_and, msb64_toNat, Nat.testBit_and, Nat.testBit_two_pow]
    by_cases h63 : 63 = i
    · subst h63
      have htb : b.toNat.testBit 63 = decide (2 ^ 63 ≤ b.toNat) := by
        have h := f64Sign_iff_ge b; unfold f64Sign BitVec.getLsbD at h
        cases hb : b.toNat.testBit 63 <;> simp_all
      by_cases hge : 2 ^ 63 ≤ b.toNat
      · simp only [hge, ↓reduceIte, Nat.testBit_two_pow, htb, decide_true, Bool.and_true]
      · simp only [hge, ↓reduceIte, Nat.zero_testBit, htb, decide_false, Bool.false_and]
    · by_cases hge : 2 ^ 63 ≤ b.toNat
      · simp only [hge, ↓reduceIte, Nat.testBit_two_pow, h63, decide_false, Bool.and_false]
      · simp only [hge, ↓reduceIte, Nat.zero_testBit, h63, decide_false, Bool.and_false]
  constructor
  · intro hge heq; have := congrArg BitVec.toNat heq; rw [hand] at this; simp [hge] at this
  · intro hne; by_cases hge : 2 ^ 63 ≤ b.toNat
    · exact hge
    · exfalso; apply hne; apply BitVec.eq_of_toNat_eq; rw [hand]; simp [hge]

theorem unpackMantissa_toNat_eq_f64Mant (b : BitVec 64) :
    (UnpackedFloat.unpackMantissa (spec := .binary64) b).toNat = f64Mant b := by
  unfold UnpackedFloat.unpackMantissa f64Mant
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_and, mask52_toNat,
    Nat.and_two_pow_sub_one_eq_mod]

theorem unpackExponent_toNat_eq_f64Exp (b : BitVec 64) :
    (UnpackedFloat.unpackExponent (spec := .binary64) b).toNat = f64Exp b := by
  unfold UnpackedFloat.unpackExponent f64Exp
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_and, BitVec.toNat_ushiftRight, mask11_toNat,
    Nat.and_two_pow_sub_one_eq_mod]

theorem unpackSign_eq_f64Sign (b : BitVec 64) :
    UnpackedFloat.Sign.ofBitVec (UnpackedFloat.unpackSign (spec := .binary64) b) =
      if f64Sign b then .negative else .positive := by
  unfold UnpackedFloat.Sign.ofBitVec UnpackedFloat.unpackSign f64Sign
  rw [BitVec.getLsbD_eq_extractLsb']
  change (if b.extractLsb' 63 1 = 0#1 then UnpackedFloat.Sign.positive else .negative) =
    if (b.extractLsb' 63 1 == 1#1) = true then .negative else .positive
  have hlt := (b.extractLsb' 63 1).isLt
  by_cases h0 : b.extractLsb' 63 1 = 0#1
  · simp [h0]
  · have h1 : b.extractLsb' 63 1 = 1#1 := BitVec.eq_of_toNat_eq (by
      have hne : (b.extractLsb' 63 1).toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq h)
      have hge1 : 1 ≤ (b.extractLsb' 63 1).toNat := Nat.pos_of_ne_zero hne
      have hle1 : (b.extractLsb' 63 1).toNat ≤ 1 := Nat.le_of_lt_succ hlt
      exact Nat.le_antisymm hle1 hge1)
    simp [h1]

private theorem getLsbD_mask11 (j : Nat) :
    (0x7FF#64 : BitVec 64).getLsbD j = decide (j < 11) := by
  rw [BitVec.getLsbD, mask11_toNat]; exact Nat.testBit_two_pow_sub_one 11 j

theorem f64IsFinite_iff_expMask (b : BitVec 64) :
    f64IsFinite b = true ↔ (b &&& 0x7FF0000000000000#64) ≠ 0x7FF0000000000000#64 := by
  rw [f64IsFinite_iff_exp_lt]
  have hexp_lt : f64Exp b < 2048 := f64Exp_lt b
  have heq_iff : f64Exp b = 2047 ↔
      (b &&& 0x7FF0000000000000#64) = 0x7FF0000000000000#64 := by
    have hshift : (0x7FF0000000000000#64 : BitVec 64) = (0x7FF#64 : BitVec 64) <<< 52 := rfl
    have h1 : f64Exp b = 2047 ↔ ((b >>> 52) &&& 0x7FF#64) = 0x7FF#64 := by
      unfold f64Exp; exact ⟨fun h => BitVec.eq_of_toNat_eq h, fun h => by rw [h]; rfl⟩
    rw [h1, hshift]; constructor
    · intro h; apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft]
      by_cases hrange : 52 ≤ i ∧ i < 63
      · have hj : i - 52 < 11 := Nat.sub_lt_left_of_lt_add hrange.1 hrange.2
        have hbit := congrArg (fun x : BitVec 64 => x.getLsbD (i - 52)) h
        rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, getLsbD_mask11,
          Nat.add_sub_of_le hrange.1] at hbit
        simp only [hj, decide_true, Bool.and_true] at hbit
        simp [hi, Nat.not_lt.mpr hrange.1, getLsbD_mask11, hj, hbit]
      · by_cases h52 : i < 52
        · simp [hi, h52]
        · have hge52 : 52 ≤ i := Nat.le_of_not_lt h52
          have hge63 : 63 ≤ i := Nat.le_of_not_lt fun hlt => hrange ⟨hge52, hlt⟩
          have hn11 : ¬(i - 52 < 11) := Nat.not_lt.mpr (Nat.le_sub_of_add_le' hge63)
          simp [hi, h52, getLsbD_mask11, hn11]
    · intro h; apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, getLsbD_mask11]
      by_cases h11 : j < 11
      · have hbit := congrArg (fun x : BitVec 64 => x.getLsbD (52 + j)) h
        rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, getLsbD_mask11,
          Nat.add_sub_cancel_left] at hbit
        have hlt64 : 52 + j < 64 := Nat.lt_trans (Nat.add_lt_add_left h11 52) (by decide)
        have hn52 : ¬(52 + j < 52) := Nat.not_lt.mpr (Nat.le_add_right 52 j)
        simp only [hlt64, hn52, h11, decide_true, decide_false, Bool.not_false,
          Bool.and_true] at hbit
        simp [h11, hbit]
      · simp [h11]
  constructor
  · intro hlt heq; exact Nat.ne_of_lt hlt (heq_iff.mpr heq)
  · intro hne
    have hne2 : f64Exp b ≠ 2047 := fun he => hne (heq_iff.mp he)
    exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hexp_lt) hne2

theorem f64IsFinite_iff_isFinite (b : BitVec 64) :
    f64IsFinite b = (unpackFloat .d b).isFinite := by
  apply Bool.eq_iff_iff.mpr; rw [f64IsFinite_iff_exp_lt]
  change f64Exp b < 2047 ↔ (UnpackedFloat.unpack .binary64 b).isFinite = true
  unfold UnpackedFloat.unpack
  have hexp_eq := unpackExponent_toNat_eq_f64Exp b; have hexp_lt : f64Exp b < 2048 := f64Exp_lt b
  have h2047 : (-1#11 : BitVec 11).toNat = 2047 := rfl
  by_cases h1 : UnpackedFloat.unpackExponent (spec := .binary64) b = -1#11
  · have he : f64Exp b = 2047 := by rw [← hexp_eq, h1, h2047]
    simp only [h1, ↓reduceIte]
    by_cases hm : UnpackedFloat.unpackMantissa (spec := .binary64) b = 0#52 <;>
      simp [hm, UnpackedFloat.isFinite, he]
  · have hne : f64Exp b ≠ 2047 := fun h => h1 (BitVec.eq_of_toNat_eq (by rw [hexp_eq, h, h2047]))
    have hlt2047 : f64Exp b < 2047 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hexp_lt) hne
    simp only [h1, ↓reduceIte, hlt2047, true_iff]
    by_cases h0 : UnpackedFloat.unpackExponent (spec := .binary64) b = 0#11
    · simp only [h0, ↓reduceIte]
      by_cases hm : UnpackedFloat.unpackMantissa (spec := .binary64) b = 0#52 <;>
        simp [hm, UnpackedFloat.isFinite]
    · simp [h0, UnpackedFloat.isFinite]

theorem f64IsNaN_iff (b : BitVec 64) :
    isFloatNaN .d b = true ↔ 0x7FF0000000000000#64 < (b &&& 0x7FFFFFFFFFFFFFFF#64) := by
  change (UnpackedFloat.unpack .binary64 b).isNaN = true ↔
    0x7FF0000000000000 < (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat
  rw [f64AbsBits_eq_exp_mant, show (0x7FF0000000000000 : Nat) = 2047 * 2 ^ 52 from rfl]
  have hexp_eq := unpackExponent_toNat_eq_f64Exp b
  have hman_eq := unpackMantissa_toNat_eq_f64Mant b
  have hexp_lt : f64Exp b < 2048 := f64Exp_lt b; have hman_lt := f64Mant_lt b
  have h2047 : (-1#11 : BitVec 11).toNat = 2047 := rfl
  unfold UnpackedFloat.unpack
  by_cases h1 : UnpackedFloat.unpackExponent (spec := .binary64) b = -1#11
  · have he : f64Exp b = 2047 := by rw [← hexp_eq, h1, h2047]
    simp only [h1, ↓reduceIte, he]
    by_cases hm : UnpackedFloat.unpackMantissa (spec := .binary64) b = 0#52
    · have hm0 : f64Mant b = 0 := by rw [← hman_eq, hm]; rfl
      simp [hm, hm0, UnpackedFloat.isNaN]
    · have hmpos : 0 < f64Mant b := Nat.pos_of_ne_zero fun h =>
        hm (BitVec.eq_of_toNat_eq (by rw [hman_eq, h]; rfl))
      simp [hm, UnpackedFloat.isNaN, hmpos]
  · have hne : f64Exp b ≠ 2047 := fun h => h1 (BitVec.eq_of_toNat_eq (by rw [hexp_eq, h, h2047]))
    have hlt2047 : f64Exp b < 2047 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hexp_lt) hne
    have hmul : f64Exp b * 2 ^ 52 + f64Mant b < 2047 * 2 ^ 52 := by
      have hle : f64Exp b * 2 ^ 52 ≤ 2046 * 2 ^ 52 :=
        Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hlt2047)
      calc f64Exp b * 2 ^ 52 + f64Mant b
          < 2046 * 2 ^ 52 + 2 ^ 52 := Nat.add_lt_add_of_le_of_lt hle hman_lt
        _ = 2047 * 2 ^ 52 := by rw [show (2047 : Nat) = 2046 + 1 from rfl, Nat.add_mul, Nat.one_mul]
    have hnotGt : ¬(2047 * 2 ^ 52 < f64Exp b * 2 ^ 52 + f64Mant b) :=
      Nat.not_lt.mpr (Nat.le_of_lt hmul)
    simp only [h1, ↓reduceIte]
    by_cases h0 : UnpackedFloat.unpackExponent (spec := .binary64) b = 0#11
    · simp only [h0, ↓reduceIte]
      by_cases hm : UnpackedFloat.unpackMantissa (spec := .binary64) b = 0#52 <;>
        simp [hm, UnpackedFloat.isNaN, hnotGt]
    · simp [h0, UnpackedFloat.isNaN, hnotGt]

theorem f64ToRat?_eq_some_iff (b : BitVec 64) :
    f64ToRat? b = if f64IsFinite b then some (f64ValRat b) else none := by
  unfold f64ToRat?; rw [f64IsFinite_iff_isFinite]
  change unpackedToRat? (UnpackedFloat.unpack .binary64 b) =
    if (UnpackedFloat.unpack .binary64 b).isFinite then some (f64ValRat b) else none
  have hsign := unpackSign_eq_f64Sign b; have hexp := unpackExponent_toNat_eq_f64Exp b
  have hman := unpackMantissa_toNat_eq_f64Mant b
  unfold UnpackedFloat.unpack
  by_cases h1 : UnpackedFloat.unpackExponent (spec := .binary64) b = -1#11
  · simp only [h1, ↓reduceIte]
    by_cases hm : UnpackedFloat.unpackMantissa (spec := .binary64) b = 0#52 <;>
      simp [hm, unpackedToRat?, UnpackedFloat.isFinite]
  · simp only [h1, ↓reduceIte]
    by_cases h0 : UnpackedFloat.unpackExponent (spec := .binary64) b = 0#11
    · have he0 : f64Exp b = 0 := by rw [← hexp, h0]; rfl
      simp only [h0, ↓reduceIte]
      by_cases hm : UnpackedFloat.unpackMantissa (spec := .binary64) b = 0#52
      · have hm0 : f64Mant b = 0 := by rw [← hman, hm]; rfl
        simp only [hm, ↓reduceDIte, unpackedToRat?, UnpackedFloat.isFinite, ↓reduceIte,
          Option.some.injEq]
        unfold f64ValRat f64MagRat; rw [he0, hm0]; simp
      · simp only [hm, ↓reduceDIte, unpackedToRat?, UnpackedFloat.isFinite, ↓reduceIte,
          Option.some.injEq]
        rw [hsign, hman]; unfold f64ValRat f64MagRat
        rw [he0]; simp only [beq_self_eq_true, ↓reduceIte]
        have heq : (↑(0#11 : BitVec 11).toNat -
            (↑Format.binary64.exponentBias + ↑(52 : Nat)) + 1 : Int) = -1074 := by decide
        rw [heq]; cases f64Sign b
        · simp only [Bool.false_eq_true, ↓reduceIte, signRat, Rat.one_mul]
        · simp only [↓reduceIte, signRat]; rw [r_neg_one_mul, Rat.neg_mul]
    · have hene : f64Exp b ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq (by rw [hexp, h]; rfl))
      simp only [h0, ↓reduceIte, unpackedToRat?, UnpackedFloat.isFinite, ↓reduceIte,
        Option.some.injEq]
      rw [hsign]
      have h1m : (1#1 ++ UnpackedFloat.unpackMantissa (spec := .binary64) b : BitVec 53).toNat =
          2 ^ 52 + f64Mant b := by rw [BitVec.toNat_append_eq_mul_add, hman]; simp
      rw [h1m, hexp]; unfold f64ValRat f64MagRat
      simp only [beq_eq_false_iff_ne.mpr hene, Bool.false_eq_true, ↓reduceIte]
      have heq : (↑(f64Exp b) -
          (↑Format.binary64.exponentBias + ↑Format.binary64.mantissaBitsWithoutImplicit) : Int) =
          (f64Exp b : Int) - 1075 := rfl
      rw [heq]; cases f64Sign b
      · simp only [Bool.false_eq_true, ↓reduceIte, signRat, Rat.one_mul]
      · simp only [↓reduceIte, signRat]; rw [r_neg_one_mul, Rat.neg_mul]

private theorem xor_msb64_toNat (b : BitVec 64) :
    (b ^^^ 0x8000000000000000#64).toNat =
      if 2 ^ 63 ≤ b.toNat then b.toNat - 2 ^ 63 else b.toNat + 2 ^ 63 := by
  have hlt := b.isLt; have hpow := two_pow64_eq
  apply Nat.eq_of_testBit_eq; intro i
  rw [BitVec.toNat_xor, msb64_toNat, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hge : 2 ^ 63 ≤ b.toNat
  · simp only [hge, ↓reduceIte]
    have h63t : b.toNat.testBit 63 = true := (f64Sign_iff_ge b).mpr hge
    have hsubLt : b.toNat - 2 ^ 63 < 2 ^ 63 := Nat.sub_lt_left_of_lt_add hge (hpow ▸ hlt)
    by_cases hi : i = 63
    · subst hi; simp only [decide_true, h63t, Bool.true_xor]
      exact (Nat.testBit_lt_two_pow hsubLt).symm
    · have hne : 63 ≠ i := fun h => hi h.symm
      simp only [hne, decide_false, Bool.xor_false]
      by_cases hi63 : i < 63
      · conv => lhs; rw [← Nat.add_sub_of_le hge]
        rw [Nat.testBit_two_pow_add_gt hi63]
      · have hi64 : 64 ≤ i := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hi63) hne)
        have hp : 2 ^ 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi64
        have hlt1 : b.toNat < 2 ^ i := Nat.lt_of_lt_of_le hlt hp
        have hlt2 : b.toNat - 2 ^ 63 < 2 ^ i := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlt1
        rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]
  · simp only [hge, ↓reduceIte]
    have hlt63 : b.toNat < 2 ^ 63 := Nat.lt_of_not_le hge
    have h63f : b.toNat.testBit 63 = false :=
      Bool.eq_false_iff.mpr fun ht => hge ((f64Sign_iff_ge b).mp ht)
    by_cases hi : i = 63
    · subst hi; simp only [decide_true, h63f, Bool.false_xor]
      unfold Nat.testBit; rw [Nat.shiftRight_eq_div_pow,
        nat_div_ge (Nat.le_add_left _ _) (Nat.add_lt_add_right hlt63 _)]; rfl
    · have hne : 63 ≠ i := fun h => hi h.symm
      simp only [hne, decide_false, Bool.xor_false]
      by_cases hi63 : i < 63
      · rw [Nat.add_comm b.toNat (2 ^ 63), Nat.testBit_two_pow_add_gt hi63]
      · have hi64 : 64 ≤ i := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hi63) hne)
        have hp : 2 ^ 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi64
        have hlt1 : b.toNat < 2 ^ i := Nat.lt_of_lt_of_le hlt hp
        have hlt2 : b.toNat + 2 ^ 63 < 2 ^ i :=
          Nat.lt_of_lt_of_le (hpow ▸ Nat.add_lt_add_right hlt63 _) hp
        rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]

theorem f64AbsBits_fneg (b : BitVec 64) :
    ((b ^^^ 0x8000000000000000#64) &&& 0x7FFFFFFFFFFFFFFF#64) =
      (b &&& 0x7FFFFFFFFFFFFFFF#64) := by
  apply BitVec.eq_of_toNat_eq; rw [f64AbsBits_toNat, f64AbsBits_toNat, xor_msb64_toNat]
  have hlt := b.isLt; rw [two_pow64_eq] at hlt
  split
  · rename_i hge
    rw [nat_mod_ge hge hlt, Nat.mod_eq_of_lt (Nat.sub_lt_left_of_lt_add hge hlt)]
  · rename_i hnge
    have hlt63 := Nat.lt_of_not_le hnge
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt63]

private theorem f64_exp_mant_of_abs_eq {a b : BitVec 64}
    (h : (a &&& 0x7FFFFFFFFFFFFFFF#64).toNat = (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat) :
    f64Exp a = f64Exp b ∧ f64Mant a = f64Mant b := by
  rw [f64AbsBits_eq_exp_mant, f64AbsBits_eq_exp_mant] at h
  exact nat_div_mod_unique (f64Mant_lt a) (f64Mant_lt b) h

theorem f64Exp_fneg (b : BitVec 64) : f64Exp (b ^^^ 0x8000000000000000#64) = f64Exp b :=
  (f64_exp_mant_of_abs_eq (congrArg BitVec.toNat (f64AbsBits_fneg b))).1
theorem f64Mant_fneg (b : BitVec 64) : f64Mant (b ^^^ 0x8000000000000000#64) = f64Mant b :=
  (f64_exp_mant_of_abs_eq (congrArg BitVec.toNat (f64AbsBits_fneg b))).2
theorem f64IsFinite_fneg (b : BitVec 64) :
    f64IsFinite (b ^^^ 0x8000000000000000#64) = f64IsFinite b :=
  Bool.eq_iff_iff.mpr (by rw [f64IsFinite_iff_exp_lt, f64IsFinite_iff_exp_lt, f64Exp_fneg])
private theorem f64AbsBits_fabs (b : BitVec 64) :
    ((b &&& 0x7FFFFFFFFFFFFFFF#64) &&& 0x7FFFFFFFFFFFFFFF#64).toNat =
      (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat := by
  rw [f64AbsBits_toNat, f64AbsBits_toNat, Nat.mod_mod]
theorem f64Exp_fabs (b : BitVec 64) : f64Exp (b &&& 0x7FFFFFFFFFFFFFFF#64) = f64Exp b :=
  (f64_exp_mant_of_abs_eq (f64AbsBits_fabs b)).1
theorem f64Mant_fabs (b : BitVec 64) : f64Mant (b &&& 0x7FFFFFFFFFFFFFFF#64) = f64Mant b :=
  (f64_exp_mant_of_abs_eq (f64AbsBits_fabs b)).2
theorem f64IsFinite_fabs (b : BitVec 64) :
    f64IsFinite (b &&& 0x7FFFFFFFFFFFFFFF#64) = f64IsFinite b :=
  Bool.eq_iff_iff.mpr (by rw [f64IsFinite_iff_exp_lt, f64IsFinite_iff_exp_lt, f64Exp_fabs])

theorem f64ValRat_fabs (b : BitVec 64) :
    f64ValRat (b &&& 0x7FFFFFFFFFFFFFFF#64) = (f64ValRat b).abs := by
  have hs : f64Sign (b &&& 0x7FFFFFFFFFFFFFFF#64) = false := by
    apply Bool.eq_false_iff.mpr; intro h; rw [f64Sign_iff_ge, f64AbsBits_toNat] at h
    exact Nat.not_lt.mpr h (Nat.mod_lt b.toNat (Nat.two_pow_pos 63))
  have hmag_nn := f64MagRat_nonneg b
  unfold f64ValRat; rw [hs, show f64MagRat (b &&& 0x7FFFFFFFFFFFFFFF#64) = f64MagRat b by
    unfold f64MagRat; rw [f64Exp_fabs, f64Mant_fabs]]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases f64Sign b
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact (r_abs_nn hmag_nn).symm
  · simp only [↓reduceIte, rat_abs_neg]; exact (r_abs_nn hmag_nn).symm

/-! ### Concrete `binary64` Constants -/

private theorem f64ValRat_pow2_bits {b : BitVec 64} {e : Nat}
    (hs : f64Sign b = false) (he : f64Exp b = e) (hne : e ≠ 0) (hm : f64Mant b = 0) :
    f64ValRat b = pow2Z ((e : Int) - 1023) := by
  unfold f64ValRat f64MagRat; rw [hs, he, hm]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, beq_eq_false_iff_ne.mpr hne]
  rw [← pow2Z_ofNat_eq 52, ← pow2Z_add]; congr 1
  change (52 : Int) + ((e : Int) - 1075) = (e : Int) - 1023
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, show (52 : Int) + ((e : Int) + -1075) =
    (e : Int) + ((52 : Int) + -1075) by ac_rfl]; rfl

theorem f64IsFinite_zero : f64IsFinite 0#64 = true :=
  (f64IsFinite_iff_exp_lt _).mpr (by rw [show f64Exp 0#64 = 0 from rfl]; decide)
theorem f64ValRat_zero : f64ValRat 0#64 = 0 := by
  unfold f64ValRat f64Sign f64MagRat f64Exp f64Mant; simp
theorem f64IsFinite_negZero : f64IsFinite 0x8000000000000000#64 = true :=
  (f64IsFinite_iff_exp_lt _).mpr (by rw [show f64Exp 0x8000000000000000#64 = 0 from rfl]; decide)
theorem f64ValRat_negZero : f64ValRat 0x8000000000000000#64 = 0 := by
  unfold f64ValRat f64Sign f64MagRat f64Exp f64Mant; simp
theorem f64IsFinite_one : f64IsFinite 0x3FF0000000000000#64 = true :=
  (f64IsFinite_iff_exp_lt _).mpr (by rw [show f64Exp 0x3FF0000000000000#64 = 1023 from rfl]; decide)
theorem f64ValRat_one : f64ValRat 0x3FF0000000000000#64 = 1 := by
  rw [f64ValRat_pow2_bits (e := 1023) rfl rfl (by decide) rfl]; exact pow2Z_zero
theorem f64IsFinite_half : f64IsFinite 0x3FE0000000000000#64 = true :=
  (f64IsFinite_iff_exp_lt _).mpr (by rw [show f64Exp 0x3FE0000000000000#64 = 1022 from rfl]; decide)
theorem f64ValRat_half : f64ValRat 0x3FE0000000000000#64 = (1 : Rat) / 2 := by
  rw [f64ValRat_pow2_bits (e := 1022) rfl rfl (by decide) rfl]; exact pow2Z_neg_one
theorem f64IsFinite_two : f64IsFinite 0x4000000000000000#64 = true :=
  (f64IsFinite_iff_exp_lt _).mpr (by rw [show f64Exp 0x4000000000000000#64 = 1024 from rfl]; decide)
theorem f64ValRat_two : f64ValRat 0x4000000000000000#64 = 2 := by
  rw [f64ValRat_pow2_bits (e := 1024) rfl rfl (by decide) rfl]
  change pow2Z ((1 : Nat) : Int) = 2; rw [pow2Z_ofNat_eq 1]; rfl
theorem f64IsFinite_u64 : f64IsFinite 0x3CA0000000000000#64 = true :=
  (f64IsFinite_iff_exp_lt _).mpr (by rw [show f64Exp 0x3CA0000000000000#64 = 970 from rfl]; decide)
theorem f64ValRat_u64 : f64ValRat 0x3CA0000000000000#64 = u64 := by
  rw [f64ValRat_pow2_bits (e := 970) rfl rfl (by decide) rfl]; rfl
theorem f64IsFinite_ivEta : f64IsFinite 1#64 = true :=
  (f64IsFinite_iff_exp_lt _).mpr (by rw [show f64Exp 1#64 = 0 from rfl]; decide)
theorem f64ValRat_ivEta : f64ValRat 1#64 = 2 * eta64 := by
  rw [two_mul_eta64]; unfold f64ValRat f64Sign f64MagRat f64Exp f64Mant minSubnormal64; simp

/-! ### Exact `fcmpLeaf` ↔ `Rat` Order Equivalence -/

theorem unpacked_bounds_of_unpack (b : BitVec 64) (s : UnpackedFloat.Sign)
    (m : Nat) (e : Int) (hm : 0 < m) (hu : unpackFloat .d b = .finite s m e hm) :
    (e = -1074 ∧ m < 2 ^ 52) ∨ (2 ^ 52 ≤ m ∧ m < 2 ^ 53 ∧ -1074 ≤ e ∧ e ≤ 971) := by
  change UnpackedFloat.unpack .binary64 b = .finite s m e hm at hu
  unfold UnpackedFloat.unpack at hu
  by_cases h1 : UnpackedFloat.unpackExponent (spec := .binary64) b = -1#11
  · simp only [h1, ↓reduceIte] at hu
    by_cases hm0 : UnpackedFloat.unpackMantissa (spec := .binary64) b = 0#52 <;> simp [hm0] at hu
  · simp only [h1, ↓reduceIte] at hu
    by_cases h0 : UnpackedFloat.unpackExponent (spec := .binary64) b = 0#11
    · simp only [h0, ↓reduceIte] at hu
      by_cases hm0 : UnpackedFloat.unpackMantissa (spec := .binary64) b = 0#52
      · simp [hm0] at hu
      · simp only [hm0, ↓reduceDIte, UnpackedFloat.finite.injEq] at hu
        obtain ⟨_, rfl, rfl⟩ := hu
        left; refine ⟨?_, (UnpackedFloat.unpackMantissa (spec := .binary64) b).isLt⟩
        dsimp only [Format.binary64, Format.exponentBias, Format.mantissaBitsWithoutImplicit]; rfl
    · simp only [h0, ↓reduceIte, UnpackedFloat.finite.injEq] at hu
      obtain ⟨_, rfl, rfl⟩ := hu; right
      have h1m : (1#1 ++ UnpackedFloat.unpackMantissa (spec := .binary64) b : BitVec 53).toNat =
          2 ^ 52 + (UnpackedFloat.unpackMantissa (spec := .binary64) b).toNat := by
        rw [BitVec.toNat_append_eq_mul_add]; simp
      have hmlt := (UnpackedFloat.unpackMantissa (spec := .binary64) b).isLt
      have h2047 : (-1#11 : BitVec 11).toNat = 2047 := rfl
      have he_lt : (UnpackedFloat.unpackExponent (spec := .binary64) b).toNat < 2047 := by
        have hlt11 : (UnpackedFloat.unpackExponent (spec := .binary64) b).toNat < 2048 :=
          (UnpackedFloat.unpackExponent (spec := .binary64) b).isLt
        have hne : (UnpackedFloat.unpackExponent (spec := .binary64) b).toNat ≠ 2047 :=
          fun h => h1 (BitVec.eq_of_toNat_eq (by rw [h, h2047]))
        exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt11) hne
      have he_pos : 1 ≤ (UnpackedFloat.unpackExponent (spec := .binary64) b).toNat :=
        Nat.pos_of_ne_zero fun h => h0 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
      have hge1 : (1 : Int) ≤ ((UnpackedFloat.unpackExponent (spec := .binary64) b).toNat : Int) :=
        Int.ofNat_le.mpr he_pos
      have hle2046 :
          ((UnpackedFloat.unpackExponent (spec := .binary64) b).toNat : Int) ≤ 2046 :=
        Int.ofNat_le.mpr (Nat.le_of_lt_succ he_lt)
      refine ⟨h1m ▸ Nat.le_add_right _ _,
        h1m ▸ two_pow53_eq ▸ Nat.add_lt_add_left hmlt _, ?_, ?_⟩
      · dsimp only [Format.binary64, Format.exponentBias, Format.mantissaBitsWithoutImplicit]
        exact Int.le_sub_right_of_add_le (Int.le_trans (by decide) hge1)
      · dsimp only [Format.binary64, Format.exponentBias, Format.mantissaBitsWithoutImplicit]
        exact i_sub_le_of_le_add (Int.le_trans hle2046 (by decide))

private theorem unpacked_pos_lt_of_lex {m₁ m₂ : Nat} {e₁ e₂ : Int}
    (h1 : (e₁ = -1074 ∧ m₁ < 2 ^ 52) ∨ (2 ^ 52 ≤ m₁ ∧ m₁ < 2 ^ 53 ∧ -1074 ≤ e₁ ∧ e₁ ≤ 971))
    (h2 : (e₂ = -1074 ∧ m₂ < 2 ^ 52) ∨ (2 ^ 52 ≤ m₂ ∧ m₂ < 2 ^ 53 ∧ -1074 ≤ e₂ ∧ e₂ ≤ 971))
    (hlex : e₁ < e₂ ∨ (e₁ = e₂ ∧ m₁ < m₂)) :
    (m₁ : Rat) * pow2Z e₁ < (m₂ : Rat) * pow2Z e₂ := by
  rcases hlex with hlt | ⟨rfl, hmlt⟩
  · have hm1_lt : m₁ < 2 ^ 53 := by
      rcases h1 with ⟨_, h⟩ | ⟨_, h, _, _⟩
      · exact Nat.lt_trans h (Nat.pow_lt_pow_right (by decide) (by decide))
      · exact h
    have he1_ge : -1074 ≤ e₁ := by
      rcases h1 with ⟨rfl, _⟩ | ⟨_, _, h, _⟩
      · exact Int.le_refl _
      · exact h
    have hm2_ge : 2 ^ 52 ≤ m₂ := by
      rcases h2 with ⟨rfl, _⟩ | ⟨h, _, _, _⟩
      · exact False.elim (Int.not_le.mpr hlt he1_ge)
      · exact h
    have hlt53 : (m₁ : Rat) < ((2 ^ 53 : Nat) : Rat) := Rat.natCast_lt_natCast.mpr hm1_lt
    have h53_eq : ((2 ^ 53 : Nat) : Rat) = ((2 ^ 52 : Nat) : Rat) * 2 := by
      rw [Nat.pow_succ, Rat.natCast_mul]; rfl
    have h1' : (m₁ : Rat) * pow2Z e₁ < ((2 ^ 52 : Nat) : Rat) * pow2Z (e₁ + 1) := by
      rw [pow2Z_add_one, show ((2 ^ 52 : Nat) : Rat) * (2 * pow2Z e₁) =
        (((2 ^ 52 : Nat) : Rat) * 2) * pow2Z e₁ by ac_rfl, ← h53_eq]
      exact r_mul_lt_r hlt53 (pow2Z_pos e₁)
    have h2' := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hm2_ge)
      (Rat.le_of_lt (pow2Z_pos (e₁ + 1)))
    have h3' := Rat.mul_le_mul_of_nonneg_left (pow2Z_le_of_le (Int.add_one_le_of_lt hlt))
      (Rat.natCast_nonneg (a := m₂))
    exact r_lt_le h1' (r_tr h2' h3')
  · exact r_mul_lt_r (Rat.natCast_lt_natCast.mpr hmlt) (pow2Z_pos e₁)

theorem unpacked_finite_val_eq (b : BitVec 64) (u : UnpackedFloat)
    (hu : unpackFloat .d b = u) (hf : u.isFinite = true) :
    unpackedToRat? u = some (f64ValRat b) := by
  have h := f64ToRat?_eq_some_iff b
  unfold f64ToRat? at h; rw [f64IsFinite_iff_isFinite, hu, hf] at h; simpa using h

private theorem unpacked_lex_compare {m₁ m₂ : Nat} {e₁ e₂ : Int}
    (h1 : (e₁ = -1074 ∧ m₁ < 2 ^ 52) ∨ (2 ^ 52 ≤ m₁ ∧ m₁ < 2 ^ 53 ∧ -1074 ≤ e₁ ∧ e₁ ≤ 971))
    (h2 : (e₂ = -1074 ∧ m₂ < 2 ^ 52) ∨ (2 ^ 52 ≤ m₂ ∧ m₂ < 2 ^ 53 ∧ -1074 ≤ e₂ ∧ e₂ ≤ 971)) :
    (compare e₁ e₂).then (compare m₁ m₂) =
      if (m₁ : Rat) * pow2Z e₁ < (m₂ : Rat) * pow2Z e₂ then .lt
      else if (m₁ : Rat) * pow2Z e₁ = (m₂ : Rat) * pow2Z e₂ then .eq else .gt := by
  by_cases hlt : e₁ < e₂ ∨ (e₁ = e₂ ∧ m₁ < m₂)
  · have hrat := unpacked_pos_lt_of_lex h1 h2 hlt
    have hord : (compare e₁ e₂).then (compare m₁ m₂) = .lt := by
      rcases hlt with he | ⟨rfl, hm⟩ <;> simp [Ord.compare, compareOfLessAndEq, *]
    rw [hord, ite_eq_left hrat]
  · by_cases heq : e₁ = e₂ ∧ m₁ = m₂
    · obtain ⟨rfl, rfl⟩ := heq; simp [Ord.compare, compareOfLessAndEq]
    · have hgt : e₂ < e₁ ∨ (e₂ = e₁ ∧ m₂ < m₁) := by
        rcases Int.lt_trichotomy e₁ e₂ with h | rfl | h
        · exact False.elim (hlt (Or.inl h))
        · rcases Nat.lt_trichotomy m₁ m₂ with hm | rfl | hm
          · exact False.elim (hlt (Or.inr ⟨rfl, hm⟩))
          · exact False.elim (heq ⟨rfl, rfl⟩)
          · exact Or.inr ⟨rfl, hm⟩
        · exact Or.inl h
      have hrat := unpacked_pos_lt_of_lex h2 h1 hgt
      have hord : (compare e₁ e₂).then (compare m₁ m₂) = .gt := by
        rcases hgt with he | ⟨rfl, hm⟩
        · simp [Ord.compare, compareOfLessAndEq, Int.not_lt.mpr (Int.le_of_lt he),
            Int.ne_of_gt he]
        · simp [Ord.compare, compareOfLessAndEq, Nat.not_lt.mpr (Nat.le_of_lt hm),
            Nat.ne_of_gt hm]
      rw [hord, ite_eq_right (Rat.not_lt.mpr (Rat.le_of_lt hrat)),
        ite_eq_right (Rat.ne_of_gt hrat)]

public theorem unpack_compare_finite {a b : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true) :
    UnpackedFloat.compare (unpackFloat .d a) (unpackFloat .d b) =
      some (if f64ValRat a < f64ValRat b then .lt
            else if f64ValRat a = f64ValRat b then .eq else .gt) := by
  have hfa : (unpackFloat .d a).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
  have hfb : (unpackFloat .d b).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
  have hva := unpacked_finite_val_eq a (unpackFloat .d a) rfl hfa
  have hvb := unpacked_finite_val_eq b (unpackFloat .d b) rfl hfb
  cases hua : unpackFloat .d a with
  | notANumber | infinity _ => rw [hua] at hfa; cases hfa
  | zero sa =>
    rw [hua] at hva; simp only [unpackedToRat?, Option.some.injEq] at hva
    cases hub : unpackFloat .d b with
    | notANumber | infinity _ => rw [hub] at hfb; cases hfb
    | zero sb =>
      rw [hub] at hvb; simp only [unpackedToRat?, Option.some.injEq] at hvb
      rw [← hva, ← hvb]; rfl
    | finite sb mb eb hmb =>
      rw [hub] at hvb; simp only [unpackedToRat?, Option.some.injEq] at hvb
      have hpos := rat_mul_pos (Rat.natCast_pos.mpr hmb) (pow2Z_pos eb)
      cases sb
      · simp only [signRat] at hvb; rw [← hva, ← hvb]
        dsimp only [UnpackedFloat.compare]
        have hneg : -1 * (mb : Rat) * pow2Z eb < 0 := by
          rw [Rat.mul_assoc, r_neg_one_mul]; exact r_neg_pos hpos
        simp only [Rat.not_lt.mpr (Rat.le_of_lt hneg), Rat.ne_of_gt hneg, ↓reduceIte]
      · simp only [signRat] at hvb; rw [← hva, ← hvb]
        dsimp only [UnpackedFloat.compare]
        have hpos' : (0 : Rat) < 1 * (mb : Rat) * pow2Z eb := by rwa [Rat.one_mul]
        simp only [hpos', ↓reduceIte]
  | finite sa ma ea hma =>
    rw [hua] at hva; simp only [unpackedToRat?, Option.some.injEq] at hva
    have hpa := rat_mul_pos (Rat.natCast_pos.mpr hma) (pow2Z_pos ea)
    cases hub : unpackFloat .d b with
    | notANumber | infinity _ => rw [hub] at hfb; cases hfb
    | zero sb =>
      rw [hub] at hvb; simp only [unpackedToRat?, Option.some.injEq] at hvb
      cases sa
      · simp only [signRat] at hva; rw [← hva, ← hvb]
        dsimp only [UnpackedFloat.compare]
        have hneg : -1 * (ma : Rat) * pow2Z ea < 0 := by
          rw [Rat.mul_assoc, r_neg_one_mul]; exact r_neg_pos hpa
        simp only [hneg, ↓reduceIte]
      · simp only [signRat] at hva; rw [← hva, ← hvb]
        dsimp only [UnpackedFloat.compare]
        have hpos' : (0 : Rat) < 1 * (ma : Rat) * pow2Z ea := by rwa [Rat.one_mul]
        simp only [Rat.not_lt.mpr (Rat.le_of_lt hpos'), Rat.ne_of_gt hpos', ↓reduceIte]
    | finite sb mb eb hmb =>
      rw [hub] at hvb; simp only [unpackedToRat?, Option.some.injEq] at hvb
      have hpb := rat_mul_pos (Rat.natCast_pos.mpr hmb) (pow2Z_pos eb)
      have hlex := unpacked_lex_compare (unpacked_bounds_of_unpack a sa ma ea hma hua)
        (unpacked_bounds_of_unpack b sb mb eb hmb hub)
      cases sa <;> cases sb <;>
        (simp only [signRat] at hva hvb; rw [← hva, ← hvb]
         dsimp only [UnpackedFloat.compare]; try rw [hlex]
         simp only [Option.some.injEq])
      · have hnegA : -1 * (ma : Rat) * pow2Z ea = -((ma : Rat) * pow2Z ea) := by
          rw [r_neg_one_mul, Rat.neg_mul]
        have hnegB : -1 * (mb : Rat) * pow2Z eb = -((mb : Rat) * pow2Z eb) := by
          rw [r_neg_one_mul, Rat.neg_mul]
        rw [hnegA, hnegB]
        by_cases h1 : (ma : Rat) * pow2Z ea < (mb : Rat) * pow2Z eb
        · have hng := r_neg_lt_neg h1
          rw [ite_eq_left h1, ite_eq_right (Rat.not_lt.mpr (Rat.le_of_lt hng)),
            ite_eq_right (Rat.ne_of_gt hng)]; rfl
        · rw [ite_eq_right h1]
          by_cases h2 : (ma : Rat) * pow2Z ea = (mb : Rat) * pow2Z eb
          · rw [ite_eq_left h2, h2, ite_eq_right (Rat.lt_irrefl), ite_eq_left rfl]; rfl
          · have hgt : (mb : Rat) * pow2Z eb < (ma : Rat) * pow2Z ea :=
              Rat.lt_iff_le_and_ne.mpr ⟨Rat.not_lt.mp h1, fun h => h2 h.symm⟩
            rw [ite_eq_right h2, ite_eq_left (r_neg_lt_neg hgt)]; rfl
      · have hlt : -1 * (ma : Rat) * pow2Z ea < 1 * (mb : Rat) * pow2Z eb := by
          rw [Rat.mul_assoc (-1), r_neg_one_mul, Rat.one_mul]
          exact r_lt_tr (r_neg_pos hpa) hpb
        simp only [hlt, ↓reduceIte]
      · have hgt : -1 * (mb : Rat) * pow2Z eb < 1 * (ma : Rat) * pow2Z ea := by
          rw [Rat.mul_assoc (-1), r_neg_one_mul, Rat.one_mul]
          exact r_lt_tr (r_neg_pos hpb) hpa
        simp only [Rat.not_lt.mpr (Rat.le_of_lt hgt), Rat.ne_of_gt hgt, ↓reduceIte]
      · simp only [Rat.one_mul]

theorem fcmpLeaf_eq_rat_lt {a b : BitVec 64} (ha : f64IsFinite a = true)
    (hb : f64IsFinite b = true) : fcmpLeaf .lt .d a b = true ↔ f64ValRat a < f64ValRat b := by
  unfold fcmpLeaf; rw [unpack_compare_finite ha hb]
  split
  · rename_i h1; exact ⟨fun _ => h1, fun _ => rfl⟩
  · rename_i h1; split <;> exact ⟨fun h => Bool.noConfusion h, fun h => absurd h h1⟩

theorem fcmpLeaf_eq_rat_le {a b : BitVec 64} (ha : f64IsFinite a = true)
    (hb : f64IsFinite b = true) : fcmpLeaf .le .d a b = true ↔ f64ValRat a ≤ f64ValRat b := by
  unfold fcmpLeaf; rw [unpack_compare_finite ha hb]
  split
  · rename_i h1; exact ⟨fun _ => Rat.le_of_lt h1, fun _ => rfl⟩
  · rename_i h1; split
    · rename_i h2; exact ⟨fun _ => h2 ▸ Rat.le_refl, fun _ => rfl⟩
    · rename_i h2
      exact ⟨fun h => Bool.noConfusion h, fun hle =>
        False.elim (h1 (Rat.lt_iff_le_and_ne.mpr ⟨hle, h2⟩))⟩

theorem fcmpLeaf_eq_rat_gt {a b : BitVec 64} (ha : f64IsFinite a = true)
    (hb : f64IsFinite b = true) : fcmpLeaf .gt .d a b = true ↔ f64ValRat b < f64ValRat a := by
  unfold fcmpLeaf; rw [unpack_compare_finite ha hb]
  split
  · rename_i h1
    exact ⟨fun h => Bool.noConfusion h, fun h => False.elim (Rat.not_lt.mpr (Rat.le_of_lt h1) h)⟩
  · rename_i h1; split
    · rename_i h2
      exact ⟨fun h => Bool.noConfusion h, fun h => False.elim (Rat.lt_irrefl (h2 ▸ h))⟩
    · rename_i h2
      exact ⟨fun _ => Rat.lt_iff_le_and_ne.mpr ⟨Rat.not_lt.mp h1, fun h => h2 h.symm⟩,
        fun _ => rfl⟩

theorem fcmpLeaf_eq_rat_ge {a b : BitVec 64} (ha : f64IsFinite a = true)
    (hb : f64IsFinite b = true) : fcmpLeaf .ge .d a b = true ↔ f64ValRat b ≤ f64ValRat a := by
  unfold fcmpLeaf; rw [unpack_compare_finite ha hb]
  split
  · rename_i h1
    exact ⟨fun h => Bool.noConfusion h, fun h => False.elim (Rat.not_le.mpr h1 h)⟩
  · rename_i h1; split
    · rename_i h2; exact ⟨fun _ => h2 ▸ Rat.le_refl, fun _ => rfl⟩
    · exact ⟨fun _ => Rat.not_lt.mp h1, fun _ => rfl⟩

theorem fcmpLeaf_eq_rat_eq {a b : BitVec 64} (ha : f64IsFinite a = true)
    (hb : f64IsFinite b = true) : fcmpLeaf .eq .d a b = true ↔ f64ValRat a = f64ValRat b := by
  unfold fcmpLeaf; rw [unpack_compare_finite ha hb]
  split
  · rename_i h1; exact ⟨fun h => Bool.noConfusion h, fun h => False.elim (Rat.lt_irrefl (h ▸ h1))⟩
  · split
    · rename_i h2; exact ⟨fun _ => h2, fun _ => rfl⟩
    · rename_i h2; exact ⟨fun h => Bool.noConfusion h, fun h => absurd h h2⟩

theorem fcmpLeaf_eq_rat_ne {a b : BitVec 64} (ha : f64IsFinite a = true)
    (hb : f64IsFinite b = true) : fcmpLeaf .ne .d a b = true ↔ f64ValRat a ≠ f64ValRat b := by
  unfold fcmpLeaf; rw [unpack_compare_finite ha hb]
  split
  · rename_i h1; exact ⟨fun _ => fun h => Rat.lt_irrefl (h ▸ h1), fun _ => rfl⟩
  · split
    · rename_i h2; exact ⟨fun h => Bool.noConfusion h, fun h => absurd h2 h⟩
    · rename_i h2; exact ⟨fun _ => h2, fun _ => rfl⟩

theorem fcmpLeaf_ord_finite {a b : BitVec 64} (ha : f64IsFinite a = true)
    (hb : f64IsFinite b = true) : fcmpLeaf .ord .d a b = true := by
  unfold fcmpLeaf; rw [unpack_compare_finite ha hb]

theorem fcmpLeaf_uno_finite {a b : BitVec 64} (ha : f64IsFinite a = true)
    (hb : f64IsFinite b = true) : fcmpLeaf .uno .d a b = false := by
  unfold fcmpLeaf; rw [unpack_compare_finite ha hb]

theorem unpack_pinf : unpackFloat .d 0x7FF0000000000000#64 = .infinity .positive := rfl
theorem unpack_ninf : unpackFloat .d 0xFFF0000000000000#64 = .infinity .negative := rfl

theorem fcmpLeaf_le_pinf {a : BitVec 64} (ha : f64IsFinite a = true) :
    fcmpLeaf .le .d a 0x7FF0000000000000#64 = true := by
  have hfa : (unpackFloat .d a).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
  unfold fcmpLeaf; rw [unpack_pinf]
  cases hu : unpackFloat .d a with
  | notANumber | infinity _ => rw [hu] at hfa; cases hfa
  | zero _ | finite _ _ _ _ => rfl

theorem fcmpLeaf_ninf_le {a : BitVec 64} (ha : f64IsFinite a = true) :
    fcmpLeaf .le .d 0xFFF0000000000000#64 a = true := by
  have hfa : (unpackFloat .d a).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
  unfold fcmpLeaf; rw [unpack_ninf]
  cases hu : unpackFloat .d a with
  | notANumber | infinity _ => rw [hu] at hfa; cases hfa
  | zero _ | finite _ _ _ _ => rfl

private theorem unpack_eq_inf_iff (a : BitVec 64) (s : UnpackedFloat.Sign) :
    unpackFloat .d a = .infinity s ↔
      a = match s with
          | .positive => 0x7FF0000000000000#64
          | .negative => 0xFFF0000000000000#64 := by
  constructor
  · intro hu
    change UnpackedFloat.unpack .binary64 a = .infinity s at hu
    have hexp := unpackExponent_toNat_eq_f64Exp a; have hman := unpackMantissa_toNat_eq_f64Mant a
    have hsign := unpackSign_eq_f64Sign a
    unfold UnpackedFloat.unpack at hu
    by_cases h1 : UnpackedFloat.unpackExponent (spec := .binary64) a = -1#11
    · simp only [h1, ↓reduceIte] at hu
      by_cases hm : UnpackedFloat.unpackMantissa (spec := .binary64) a = 0#52
      · simp only [hm, ↓reduceIte, UnpackedFloat.infinity.injEq] at hu
        have he : f64Exp a = 2047 := by rw [← hexp, h1]; rfl
        have hm0 : f64Mant a = 0 := by rw [← hman, hm]; rfl
        have hdec := f64_toNat_decomp a; rw [he, hm0, Nat.add_zero] at hdec
        apply BitVec.eq_of_toNat_eq; rw [hdec]
        rw [hsign] at hu
        cases s <;> cases hs : f64Sign a <;>
          simp only [hs, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hu ⊢
        · cases hu
        · rw [ninf64_toNat]
        · rw [pinf64_toNat]
        · cases hu
      · simp [hm] at hu
    · simp only [h1, ↓reduceIte] at hu
      by_cases h0 : UnpackedFloat.unpackExponent (spec := .binary64) a = 0#11
      · simp only [h0, ↓reduceIte] at hu
        by_cases hm : UnpackedFloat.unpackMantissa (spec := .binary64) a = 0#52 <;> simp [hm] at hu
      · simp [h0] at hu
  · intro h; subst h; cases s <;> rfl

theorem fcmpLeaf_eq_pinf_iff (a : BitVec 64) :
    fcmpLeaf .eq .d a 0x7FF0000000000000#64 = true ↔ a = 0x7FF0000000000000#64 := by
  rw [← unpack_eq_inf_iff a .positive]; unfold fcmpLeaf; rw [unpack_pinf]
  cases unpackFloat .d a with
  | infinity s =>
    cases s
    · constructor <;> (intro h; cases h)
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
  | _ => constructor <;> (intro h; cases h)

theorem fcmpLeaf_eq_ninf_iff (a : BitVec 64) :
    fcmpLeaf .eq .d a 0xFFF0000000000000#64 = true ↔ a = 0xFFF0000000000000#64 := by
  rw [← unpack_eq_inf_iff a .negative]; unfold fcmpLeaf; rw [unpack_ninf]
  cases unpackFloat .d a with
  | infinity s =>
    cases s
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
    · constructor <;> (intro h; cases h)
  | _ => constructor <;> (intro h; cases h)

/-! ### `ivNextUp`/`ivNextDn` Equivalence and Exact ULP Step Formulas -/

theorem ivNextUp_eq_or_negZero (b : BitVec 64) (hnan : isFloatNaN .d b = false) :
    ivNextUp b = f64NextUp b ∨
      (b = 0x8000000000000001#64 ∧ ivNextUp b = 0#64 ∧ f64NextUp b = 0x8000000000000000#64) := by
  have hnotNan : ¬(0x7FF0000000000000#64 < (b &&& 0x7FFFFFFFFFFFFFFF#64)) := fun hlt => by
    have := (f64IsNaN_iff b).mpr hlt; rw [hnan] at this; cases this
  unfold ivNextUp f64NextUp; simp only [hnotNan, ↓reduceIte]
  by_cases hinf : (b == 0x7FF0000000000000#64) = true
  · simp [hinf]
  · simp only [hinf, Bool.false_eq_true, ↓reduceIte]
    by_cases hz : ((b &&& 0x7FFFFFFFFFFFFFFF#64) == 0#64) = true
    · simp [hz]
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      have hsm : ((b &&& 0x8000000000000000#64) != 0#64) = f64Sign b :=
        Bool.eq_iff_iff.mpr (by rw [bne_iff_ne, f64Sign_iff_mask])
      rw [hsm]
      by_cases hs : f64Sign b = true
      · simp only [hs, ↓reduceIte]
        by_cases hnu : (b - 1#64 == 0x8000000000000000#64) = true
        · right; have heq := eq_of_beq hnu
          have hb : b = 0x8000000000000001#64 := by
            have := congrArg (· + 1#64) heq; rw [BitVec.sub_add_cancel] at this; exact this
          simp [hb]
        · left; simp [hnu]
      · left; simp [hs]

theorem f64IsFinite_ivNextUp (b : BitVec 64) (hnan : isFloatNaN .d b = false) :
    f64IsFinite (ivNextUp b) = f64IsFinite (f64NextUp b) := by
  rcases ivNextUp_eq_or_negZero b hnan with h | ⟨_, h1, h2⟩
  · rw [h]
  · rw [h1, h2, f64IsFinite_zero, f64IsFinite_negZero]
theorem ivNextUp_valRat_eq_f64NextUp (b : BitVec 64) (hnan : isFloatNaN .d b = false) :
    f64ValRat (ivNextUp b) = f64ValRat (f64NextUp b) := by
  rcases ivNextUp_eq_or_negZero b hnan with h | ⟨_, h1, h2⟩
  · rw [h]
  · rw [h1, h2, f64ValRat_zero, f64ValRat_negZero]

theorem ivNextDn_eq_f64NextDn (b : BitVec 64) (hnan : isFloatNaN .d b = false) :
    ivNextDn b = f64NextDn b := by
  have hnotNan : ¬(0x7FF0000000000000#64 < (b &&& 0x7FFFFFFFFFFFFFFF#64)) := fun hlt => by
    have := (f64IsNaN_iff b).mpr hlt; rw [hnan] at this; cases this
  unfold ivNextDn f64NextDn f64NextUp
  simp only [hnotNan, f64AbsBits_fneg, ↓reduceIte]
  have hninf_iff : (b == 0xFFF0000000000000#64) =
      ((b ^^^ 0x8000000000000000#64) == 0x7FF0000000000000#64) :=
    Bool.eq_iff_iff.mpr (by
      simp only [beq_iff_eq]; exact ⟨fun h => by subst h; rfl, fun h => by
        have := congrArg (· ^^^ 0x8000000000000000#64) h
        rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] at this; exact this⟩)
  rw [hninf_iff]
  by_cases hinf : ((b ^^^ 0x8000000000000000#64) == 0x7FF0000000000000#64) = true
  · simp only [hinf, ↓reduceIte]; rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  · simp only [hinf, Bool.false_eq_true, ↓reduceIte]
    by_cases hz : ((b &&& 0x7FFFFFFFFFFFFFFF#64) == 0#64) = true
    · simp [hz]
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      have hs0 : ((b &&& 0x8000000000000000#64) == 0#64) =
          f64Sign (b ^^^ 0x8000000000000000#64) := Bool.eq_iff_iff.mpr (by
        rw [beq_iff_eq, show f64Sign (b ^^^ 0x8000000000000000#64) = !f64Sign b by
          unfold f64Sign; simp, Bool.not_eq_true']
        have := f64Sign_iff_mask b; cases hb : f64Sign b <;> simp_all)
      rw [hs0]
      have habs_pos : 0 < b.toNat % 2 ^ 63 := by
        have hne : (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat ≠ 0 :=
          fun h => hz (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq h))
        rw [f64AbsBits_toNat] at hne; exact Nat.pos_of_ne_zero hne
      have hlt64 := b.isLt; have hpow := two_pow64_eq
      by_cases hpos : f64Sign (b ^^^ 0x8000000000000000#64) = true
      · simp only [hpos, ↓reduceIte]
        have hsf : f64Sign b = false := by unfold f64Sign at hpos ⊢; simp at hpos; exact hpos
        have hblt : b.toNat < 2 ^ 63 := Nat.lt_of_not_le fun hge => by
          have := (f64Sign_iff_ge b).mpr hge; rw [hsf] at this; cases this
        have hbpos : 0 < b.toNat := by rwa [Nat.mod_eq_of_lt hblt] at habs_pos
        have hnotge : ¬(2 ^ 63 ≤ b.toNat) := Nat.not_le.mpr hblt
        have hsub_ge : 2 ^ 63 ≤ b.toNat + 2 ^ 63 - 1 := by
          rw [Nat.add_comm, Nat.add_sub_assoc hbpos]; exact Nat.le_add_right _ _
        have hmod1 : (2 ^ 64 - 1 + (b.toNat + 2 ^ 63)) % 2 ^ 64 = b.toNat + 2 ^ 63 - 1 := by
          have h1 : 2 ^ 64 - 1 + (b.toNat + 2 ^ 63) = 2 ^ 64 + (b.toNat + 2 ^ 63 - 1) :=
            nat_sub1_add (Nat.two_pow_pos 64) (Nat.le_trans hbpos (Nat.le_add_right _ _))
          have h2 : b.toNat + 2 ^ 63 - 1 < 2 ^ 64 :=
            Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hpow ▸ Nat.add_lt_add_right hblt _)
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt h2]
        have hmod2 : (2 ^ 64 - 1 + b.toNat) % 2 ^ 64 = b.toNat - 1 := by
          have h1 : 2 ^ 64 - 1 + b.toNat = 2 ^ 64 + (b.toNat - 1) :=
            nat_sub1_add (Nat.two_pow_pos 64) hbpos
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlt64)]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, xor_msb64_toNat, BitVec.toNat_sub, xor_msb64_toNat]
        simp only [hnotge, ↓reduceIte, show (1#64 : BitVec 64).toNat = 1 from rfl, hmod1, hsub_ge,
          hmod2]
        rw [Nat.add_comm b.toNat (2 ^ 63), Nat.add_sub_assoc hbpos, Nat.add_sub_cancel_left]
      · simp only [hpos, Bool.false_eq_true, ↓reduceIte]
        have hbge : 2 ^ 63 ≤ b.toNat :=
          (f64Sign_iff_ge b).mp (by unfold f64Sign at hpos ⊢; simp at hpos; exact hpos)
        have hsubEq : b.toNat % 2 ^ 63 = b.toNat - 2 ^ 63 := nat_mod_ge hbge (hpow ▸ hlt64)
        have habs_lt : b.toNat % 2 ^ 63 < 2047 * 2 ^ 52 := by
          have hle : b.toNat % 2 ^ 63 ≤ 2047 * 2 ^ 52 := Nat.le_of_not_lt fun hgt =>
            hnotNan (by
              change 0x7FF0000000000000 < (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat
              rw [f64AbsBits_toNat]; exact hgt)
          have hne : b.toNat % 2 ^ 63 ≠ 2047 * 2 ^ 52 := fun heq => hinf (beq_iff_eq.mpr (by
            apply BitVec.eq_of_toNat_eq; rw [xor_msb64_toNat, pinf64_toNat]
            simp only [hbge, ↓reduceIte, ← hsubEq, heq]))
          exact Nat.lt_of_le_of_ne hle hne
        have hsub_lt : b.toNat - 2 ^ 63 + 1 < 2 ^ 63 :=
          Nat.lt_trans (Nat.add_lt_add_right (hsubEq ▸ habs_lt) 1) pinf_add1_lt_63
        have hmod1 : (b.toNat - 2 ^ 63 + 1) % 2 ^ 64 = b.toNat - 2 ^ 63 + 1 :=
          Nat.mod_eq_of_lt (Nat.lt_trans hsub_lt (Nat.pow_lt_pow_right (by decide) (by decide)))
        have hmod2 : (b.toNat + 1) % 2 ^ 64 = b.toNat + 1 := by
          have hlt2 : b.toNat + 1 < 2 ^ 64 := by
            rw [hpow, ← Nat.add_sub_of_le hbge, Nat.add_assoc]
            exact Nat.add_lt_add_left hsub_lt _
          exact Nat.mod_eq_of_lt hlt2
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, xor_msb64_toNat, BitVec.toNat_add, xor_msb64_toNat]
        simp only [hbge, ↓reduceIte, show (1#64 : BitVec 64).toNat = 1 from rfl, hmod1,
          Nat.not_le.mpr hsub_lt, hmod2]
        rw [Nat.add_comm (b.toNat - 2 ^ 63 + 1), ← Nat.add_assoc, Nat.add_sub_of_le hbge]

theorem f64IsFinite_ivNextDn (b : BitVec 64) (hnan : isFloatNaN .d b = false) :
    f64IsFinite (ivNextDn b) = f64IsFinite (f64NextDn b) := by rw [ivNextDn_eq_f64NextDn b hnan]

theorem ivNextDn_valRat_eq_f64NextDn (b : BitVec 64) (hnan : isFloatNaN .d b = false) :
    f64ValRat (ivNextDn b) = f64ValRat (f64NextDn b) := by rw [ivNextDn_eq_f64NextDn b hnan]

private theorem f64_nonneg_finite_lt_pinf {b : BitVec 64} (hs : f64Sign b = false)
    (hfin : f64IsFinite b = true) :
    b.toNat = f64Exp b * 2 ^ 52 + f64Mant b ∧ b.toNat < 2047 * 2 ^ 52 ∧ 2047 * 2 ^ 52 < 2 ^ 63 := by
  have hbeq := f64_toNat_decomp b
  simp only [hs, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hbeq
  have hexp_lt := (f64IsFinite_iff_exp_lt b).mp hfin; have hmlt := f64Mant_lt b
  have hle : f64Exp b * 2 ^ 52 ≤ 2046 * 2 ^ 52 :=
    Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hexp_lt)
  have hlt : b.toNat < 2047 * 2 ^ 52 := by
    rw [hbeq]
    calc f64Exp b * 2 ^ 52 + f64Mant b
        < 2046 * 2 ^ 52 + 2 ^ 52 := Nat.add_lt_add_of_le_of_lt hle hmlt
      _ = 2047 * 2 ^ 52 := by rw [show (2047 : Nat) = 2046 + 1 from rfl, Nat.add_mul, Nat.one_mul]
  exact ⟨hbeq, hlt, pinf_lt_63⟩

private theorem f64ValRat_add1_nonneg {a : BitVec 64} (hs : f64Sign a = false)
    (hfin : f64IsFinite a = true) (_hfin' : f64IsFinite (a + 1#64) = true) :
    f64Sign (a + 1#64) = false ∧ f64ValRat (a + 1#64) = f64ValRat a + f64UlpRat a ∧
    f64Exp (a + 1#64) = (if f64Mant a + 1 < 2 ^ 52 then f64Exp a else f64Exp a + 1) ∧
    f64Mant (a + 1#64) = (if f64Mant a + 1 < 2 ^ 52 then f64Mant a + 1 else 0) := by
  have ⟨hbeq, hbmul, h2047lt⟩ := f64_nonneg_finite_lt_pinf hs hfin
  have hmlt := f64Mant_lt a; have hlt63 : a.toNat + 1 < 2 ^ 63 :=
    Nat.lt_trans (Nat.add_lt_add_right hbmul 1) pinf_add1_lt_63
  have hsucc : (a + 1#64).toNat = a.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl]
    exact Nat.mod_eq_of_lt
      (Nat.lt_trans hlt63 (Nat.pow_lt_pow_right (by decide) (by decide)))
  have hs' : f64Sign (a + 1#64) = false :=
    Bool.eq_false_iff.mpr fun h => by
      rw [f64Sign_iff_ge, hsucc] at h; exact Nat.not_lt.mpr h hlt63
  have hbe' := f64_toNat_decomp (a + 1#64)
  simp only [hs', Bool.false_eq_true, ↓reduceIte, Nat.zero_add, hsucc, hbeq] at hbe'
  have hmlt' := f64Mant_lt (a + 1#64)
  have hfields :
      f64Exp (a + 1#64) = (if f64Mant a + 1 < 2 ^ 52 then f64Exp a else f64Exp a + 1) ∧
      f64Mant (a + 1#64) = (if f64Mant a + 1 < 2 ^ 52 then f64Mant a + 1 else 0) := by
    by_cases hcarry : f64Mant a + 1 < 2 ^ 52
    · simp only [hcarry, ↓reduceIte]
      rw [Nat.add_assoc] at hbe'
      have ⟨he, hm⟩ := nat_div_mod_unique hcarry hmlt' hbe'
      exact ⟨he.symm, hm.symm⟩
    · simp only [hcarry, ↓reduceIte]
      have hm1 : f64Mant a + 1 = 2 ^ 52 :=
        Nat.le_antisymm (Nat.succ_le_of_lt hmlt) (Nat.le_of_not_lt hcarry)
      have hbe2 :
          (f64Exp a + 1) * 2 ^ 52 + 0 = f64Exp (a + 1#64) * 2 ^ 52 + f64Mant (a + 1#64) := by
        rw [Nat.add_zero, Nat.add_mul, Nat.one_mul, ← hbe', Nat.add_assoc, hm1]
      have ⟨he, hm⟩ := nat_div_mod_unique (Nat.two_pow_pos 52) hmlt' hbe2
      exact ⟨he.symm, hm.symm⟩
  refine ⟨hs', ?_, hfields.1, hfields.2⟩
  unfold f64ValRat f64MagRat f64UlpRat; simp only [hs, hs', Bool.false_eq_true, ↓reduceIte]
  by_cases hcarry : f64Mant a + 1 < 2 ^ 52
  · have heEq := hfields.1; have hmEq := hfields.2
    simp only [hcarry, ↓reduceIte] at heEq hmEq; rw [heEq, hmEq]
    by_cases he0 : f64Exp a == 0
    · simp only [he0, ↓reduceIte, Rat.natCast_add, Rat.add_mul]
      rw [show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul]
    · simp only [he0, Bool.false_eq_true, ↓reduceIte]
      rw [← Nat.add_assoc, Rat.natCast_add, Rat.add_mul,
        show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul]
  · have heEq := hfields.1; have hmEq := hfields.2
    simp only [hcarry, ↓reduceIte] at heEq hmEq
    have hm1 : f64Mant a + 1 = 2 ^ 52 :=
      Nat.le_antisymm (Nat.succ_le_of_lt hmlt) (Nat.le_of_not_lt hcarry)
    have hmeq : f64Mant a = 2 ^ 52 - 1 := by rw [← hm1, Nat.add_sub_cancel]
    rw [heEq, hmEq, hmeq]
    simp only [show (f64Exp a + 1 == 0) = false by simp,
      Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    by_cases he0 : f64Exp a == 0
    · have h0 := eq_of_beq he0; rw [h0]; simp only [beq_self_eq_true, ↓reduceIte]
      have hcast : ((2 ^ 52 - 1 : Nat) : Rat) + 1 = ((2 ^ 52 : Nat) : Rat) := by
        rw [show (1 : Rat) = ((1 : Nat) : Rat) from rfl, ← Rat.natCast_add,
          Nat.sub_add_cancel (Nat.two_pow_pos 52)]
      rw [show (((0 + 1 : Nat) : Int) - 1075) = -1074 by decide, ← hcast, Rat.add_mul, Rat.one_mul]
    · simp only [he0, Bool.false_eq_true, ↓reduceIte]
      have hcast : ((2 ^ 52 + (2 ^ 52 - 1) : Nat) : Rat) + 1 = 2 * ((2 ^ 52 : Nat) : Rat) := by
        rw [show (1 : Rat) = ((1 : Nat) : Rat) from rfl, ← Rat.natCast_add, Nat.add_assoc,
          Nat.sub_add_cancel (Nat.two_pow_pos 52), ← Nat.two_mul, Rat.natCast_mul]; rfl
      have hexp1 : (((f64Exp a + 1 : Nat) : Int) - 1075) = ((f64Exp a : Int) - 1075) + 1 := by
        rw [Int.natCast_add, Int.sub_eq_add_neg, Int.sub_eq_add_neg]; ac_rfl
      rw [hexp1, pow2Z_add_one, ← Rat.mul_assoc, Rat.mul_comm ((2 ^ 52 : Nat) : Rat) 2,
        ← hcast, Rat.add_mul, Rat.one_mul]

/-- Exact ULP step formula for `f64NextUp` on any nonnegative finite `b`. -/
theorem f64ValRat_nextUp_nonneg {b : BitVec 64} (hs : f64Sign b = false)
    (hfin : f64IsFinite b = true) (hfin' : f64IsFinite (f64NextUp b) = true) :
    f64ValRat (f64NextUp b) = f64ValRat b + f64UlpRat b := by
  have ⟨_, hbmul, h2047lt⟩ := f64_nonneg_finite_lt_pinf hs hfin
  have hblt63 : b.toNat < 2 ^ 63 := Nat.lt_trans hbmul h2047lt
  have hnext : f64NextUp b = b + 1#64 := by
    have hnotNan : ¬(0x7FF0000000000000#64 < (b &&& 0x7FFFFFFFFFFFFFFF#64)) := by
      change ¬(0x7FF0000000000000 < (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat)
      rw [f64AbsBits_toNat, Nat.mod_eq_of_lt hblt63]
      exact Nat.not_lt.mpr (Nat.le_of_lt hbmul)
    have hnotInf : (b == 0x7FF0000000000000#64) = false := Bool.eq_false_iff.mpr fun h => by
      have := congrArg BitVec.toNat (eq_of_beq h); rw [pinf64_toNat] at this
      exact Nat.ne_of_lt hbmul this
    unfold f64NextUp; simp only [hnotNan, hnotInf, hs, Bool.false_eq_true, ↓reduceIte]
    by_cases hz : ((b &&& 0x7FFFFFFFFFFFFFFF#64) == 0#64) = true
    · have h0 : (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat = 0 := by rw [eq_of_beq hz]; rfl
      rw [f64AbsBits_toNat, Nat.mod_eq_of_lt hblt63] at h0
      have hb0 : b = 0#64 := BitVec.eq_of_toNat_eq h0; simp [hb0]
    · simp [hz]
  rw [hnext] at hfin' ⊢; exact (f64ValRat_add1_nonneg hs hfin hfin').2.1

/-- Exact ULP step formula for `f64NextDn` on any positive finite `b`. -/
theorem f64ValRat_nextDn_pos {b : BitVec 64} (hs : f64Sign b = false)
    (hfin : f64IsFinite b = true) (hpos : b ≠ 0#64) :
    f64ValRat (f64NextDn b) =
      if 1 < f64Exp b ∧ f64Mant b = 0 then f64ValRat b - f64UlpRat b / 2
      else f64ValRat b - f64UlpRat b := by
  have ⟨hbeq, hbmul, h2047lt⟩ := f64_nonneg_finite_lt_pinf hs hfin
  have hblt63 : b.toNat < 2 ^ 63 := Nat.lt_trans hbmul h2047lt
  have hbpos : 0 < b.toNat := Nat.pos_of_ne_zero fun h => hpos (BitVec.eq_of_toNat_eq h)
  have hnan : isFloatNaN .d b = false := Bool.eq_false_iff.mpr fun h => by
    have hf := f64IsFinite_iff_isFinite b; rw [hfin] at hf; dsimp only [isFloatNaN] at h
    cases hu : unpackFloat .d b <;> rw [hu] at h hf <;> cases h <;> cases hf
  rw [← ivNextDn_eq_f64NextDn b hnan]
  have hpred : ivNextDn b = b - 1#64 := by
    have hnotNan : ¬(0x7FF0000000000000#64 < (b &&& 0x7FFFFFFFFFFFFFFF#64)) := fun hlt => by
      have := (f64IsNaN_iff b).mpr hlt; rw [hnan] at this; cases this
    have hnotNinf : (b == 0xFFF0000000000000#64) = false := Bool.eq_false_iff.mpr fun h => by
      have := congrArg BitVec.toNat (eq_of_beq h); rw [ninf64_toNat] at this
      exact Nat.not_lt.mpr (Nat.le_add_right (2 ^ 63) _) (this ▸ hblt63)
    have hnotZ : ((b &&& 0x7FFFFFFFFFFFFFFF#64) == 0#64) = false :=
      Bool.eq_false_iff.mpr fun h => by
        have h0 : (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat = 0 := by rw [eq_of_beq h]; rfl
        rw [f64AbsBits_toNat, Nat.mod_eq_of_lt hblt63] at h0
        exact Nat.ne_of_gt hbpos h0
    have hs0 : ((b &&& 0x8000000000000000#64) == 0#64) = true := beq_iff_eq.mpr (by
      by_cases hne : (b &&& 0x8000000000000000#64) ≠ 0#64
      · have := (f64Sign_iff_mask b).mpr hne; rw [this] at hs; cases hs
      · exact Classical.not_not.mp hne)
    unfold ivNextDn; simp [hnotNan, hnotNinf, hnotZ, hs0]
  rw [hpred]
  have hsub : (b - 1#64).toNat = b.toNat - 1 := by
    rw [BitVec.toNat_sub, show (1#64 : BitVec 64).toNat = 1 from rfl,
      nat_sub1_add (Nat.two_pow_pos 64) hbpos, Nat.add_mod_left,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) b.isLt)]
  have hs' : f64Sign (b - 1#64) = false :=
    Bool.eq_false_iff.mpr fun h => by
      rw [f64Sign_iff_ge, hsub] at h
      exact Nat.not_lt.mpr h (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hblt63)
  have hbe' := f64_toNat_decomp (b - 1#64)
  simp only [hs', Bool.false_eq_true, ↓reduceIte, Nat.zero_add, hsub] at hbe'
  have hfin' : f64IsFinite (b - 1#64) = true := by
    rw [f64IsFinite_iff_exp_lt]
    have hlt_mul : f64Exp (b - 1#64) * 2 ^ 52 < 2047 * 2 ^ 52 :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ (f64Mant (b - 1#64)))
        (hbe' ▸ Nat.lt_of_le_of_lt (Nat.sub_le _ _) hbmul)
    exact Nat.lt_of_mul_lt_mul_right hlt_mul
  have hback : (b - 1#64) + 1#64 = b := BitVec.sub_add_cancel b 1#64
  have ⟨_, hstep, hexp_b, hman_b⟩ := f64ValRat_add1_nonneg hs' hfin' (by rwa [hback])
  rw [hback] at hstep hexp_b hman_b; unfold f64UlpRat at hstep ⊢
  by_cases hcarry : f64Mant (b - 1#64) + 1 < 2 ^ 52
  · simp only [hcarry, ↓reduceIte] at hexp_b hman_b
    rw [hexp_b, hman_b]
    simp only [Nat.succ_ne_zero, and_false, ↓reduceIte]
    rw [hstep, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
  · simp only [hcarry, ↓reduceIte] at hexp_b hman_b; rw [hexp_b, hman_b]; simp only [and_true]
    simp only [show (f64Exp (b - 1#64) + 1 == 0) = false by simp,
      Bool.false_eq_true, ↓reduceIte]
    by_cases he0 : f64Exp (b - 1#64) = 0
    · simp only [he0, show ¬(1 < 0 + 1) by decide, ↓reduceIte, beq_self_eq_true] at hstep ⊢
      rw [show ((0 + 1 : Nat) : Int) - 1075 = -1074 by decide, hstep,
        Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
    · have hgt1 : 1 < f64Exp (b - 1#64) + 1 := Nat.succ_lt_succ (Nat.pos_of_ne_zero he0)
      simp only [hgt1, ↓reduceIte, beq_eq_false_iff_ne.mpr he0, Bool.false_eq_true] at hstep ⊢
      have hexp1 : ((f64Exp (b - 1#64) + 1 : Nat) : Int) - 1075 =
          ((f64Exp (b - 1#64) : Int) - 1075) + 1 := by
        rw [Int.natCast_add, Int.sub_eq_add_neg, Int.sub_eq_add_neg]; ac_rfl
      rw [hexp1, pow2Z_add_one, Rat.mul_comm 2,
        Rat.mul_div_cancel (by decide : (2 : Rat) ≠ 0), hstep,
        Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]

/-! ## 2. Master `roundWithAccuracy .binary64` Theorem -/

/-- Exact rational bracket predicate matching `UnpackedFloat.Accuracy`. -/
@[expose] public def AccBracket (m : Nat) (e : Int)
    (acc : UnpackedFloat.Accuracy) (x : Rat) : Prop :=
  match acc with
  | .exact => x = (m : Rat) * pow2Z e
  | .inexact .lt => (m : Rat) * pow2Z e < x ∧ x < ((m : Rat) + 1 / 2) * pow2Z e
  | .inexact .eq => x = ((m : Rat) + 1 / 2) * pow2Z e
  | .inexact .gt => ((m : Rat) + 1 / 2) * pow2Z e < x ∧ x < ((m : Rat) + 1) * pow2Z e

theorem AccBracket_lower {m : Nat} {e : Int} {acc : UnpackedFloat.Accuracy} {x : Rat}
    (h : AccBracket m e acc x) : (m : Rat) * pow2Z e ≤ x := by
  have hp := pow2Z_pos e
  have hhalf : (m : Rat) * pow2Z e < ((m : Rat) + 1 / 2) * pow2Z e :=
    r_mul_lt_r (by have := r_add_lt_r (c := (m : Rat)) r_half_pos
                   rwa [Rat.zero_add, Rat.add_comm] at this) hp
  cases acc with
  | exact => exact h ▸ Rat.le_refl
  | inexact o => cases o with
    | lt => exact Rat.le_of_lt h.1
    | eq => exact h ▸ Rat.le_of_lt hhalf
    | gt => exact Rat.le_of_lt (r_lt_tr hhalf h.1)

theorem AccBracket_nonneg {m : Nat} {e : Int} {acc : UnpackedFloat.Accuracy} {x : Rat}
    (h : AccBracket m e acc x) : 0 ≤ x :=
  r_tr (Rat.mul_nonneg (Rat.natCast_nonneg (a := m)) (Rat.le_of_lt (pow2Z_pos e)))
    (AccBracket_lower h)

theorem AccBracket_shiftRightOne (em : UnpackedFloat.ExtendedMantissa) (e : Int) (x : Rat)
    (h : AccBracket em.mantissa e em.accuracy x) :
    AccBracket em.shiftRightOne.mantissa (e + 1) em.shiftRightOne.accuracy x := by
  rcases em with ⟨m, rb, sb⟩
  have hp := pow2Z_pos e
  let q : Rat := ((m / 2 : Nat) : Rat)
  have hq : (m : Rat) = 2 * q + ((m % 2 : Nat) : Rat) := by
    conv => lhs; rw [(Nat.div_add_mod m 2).symm]
    rw [Rat.natCast_add, Rat.natCast_mul]; rfl
  have hq0 : (2 * q) * pow2Z e = q * (2 * pow2Z e) := by ac_rfl
  have hq01 : (2 * q + 1) * pow2Z e = (q + 1 / 2) * (2 * pow2Z e) := by
    rw [Rat.add_mul, Rat.add_mul, Rat.one_mul, ← Rat.mul_assoc, Rat.mul_comm q 2,
      ← Rat.mul_assoc, r_half_mul_two, Rat.one_mul]
  have hq0h : (2 * q + 1 / 2) * pow2Z e < (q + 1 / 2) * (2 * pow2Z e) := by
    rw [← hq01]
    exact r_mul_lt_r (by have := r_add_lt_r (c := 2 * q) r_half_lt_one
                         rwa [Rat.add_comm (1 / 2), Rat.add_comm 1] at this) hp
  have hq11 : (2 * q + 1 + 1) * pow2Z e = (q + 1) * (2 * pow2Z e) := by
    rw [Rat.add_assoc, ← r_two_eq, Rat.add_mul, Rat.add_mul, Rat.one_mul,
      show 2 * q * pow2Z e = q * (2 * pow2Z e) by ac_rfl]
  have hq1h : (2 * q + 1 + 1 / 2) * pow2Z e < (q + 1) * (2 * pow2Z e) := by
    rw [← hq11, Rat.add_assoc (2 * q), Rat.add_assoc (2 * q), ← r_two_eq]
    exact r_mul_lt_r (by have := r_add_lt_r (c := 2 * q) r_one_add_half_lt_two
                         rwa [Rat.add_comm (1 + 1 / 2), Rat.add_comm 2] at this) hp
  have hq0l : q * (2 * pow2Z e) < (2 * q + 1 / 2) * pow2Z e := by
    rw [← hq0]
    exact r_mul_lt_r (by have := r_add_lt_r (c := 2 * q) r_half_pos
                         rwa [Rat.zero_add, Rat.add_comm] at this) hp
  have hq1l : (q + 1 / 2) * (2 * pow2Z e) < (2 * q + 1 + 1 / 2) * pow2Z e := by
    rw [← hq01]
    exact r_mul_lt_r (by have := r_add_lt_r (c := 2 * q + 1) r_half_pos
                         rwa [Rat.zero_add, Rat.add_comm (1 / 2)] at this) hp
  unfold UnpackedFloat.ExtendedMantissa.shiftRightOne
  rcases Nat.mod_two_eq_zero_or_one m with hr0 | hr1
  · have hrb : (m % 2 != 0) = false := by simp [hr0]
    have hmq : (m : Rat) = 2 * q := by
      rw [hq, hr0]; change 2 * q + (0 : Rat) = 2 * q; exact Rat.add_zero _
    cases rb <;> cases sb <;>
      simp only [UnpackedFloat.ExtendedMantissa.accuracy, AccBracket, hrb, pow2Z_add_one,
        Bool.or_false, Bool.or_true] at h ⊢ <;>
      rw [hmq] at h
    · exact h.trans hq0
    · exact ⟨hq0 ▸ h.1, r_lt_tr h.2 hq0h⟩
    · exact ⟨h ▸ hq0l, h ▸ hq0h⟩
    · exact ⟨r_lt_tr hq0l h.1, hq01 ▸ h.2⟩
  · have hrb : (m % 2 != 0) = true := by simp [hr1]
    have hmq : (m : Rat) = 2 * q + 1 := by rw [hq, hr1]; rfl
    cases rb <;> cases sb <;>
      simp only [UnpackedFloat.ExtendedMantissa.accuracy, AccBracket, hrb, pow2Z_add_one,
        Bool.or_false, Bool.or_true] at h ⊢ <;>
      rw [hmq] at h
    · exact h.trans hq01
    · exact ⟨hq01 ▸ h.1, r_lt_tr h.2 hq1h⟩
    · exact ⟨h ▸ hq1l, h ▸ hq1h⟩
    · exact ⟨r_lt_tr hq1l h.1, hq11 ▸ h.2⟩

theorem AccBracket_shiftRight (em : UnpackedFloat.ExtendedMantissa) (e : Int) (x : Rat)
    (h : AccBracket em.mantissa e em.accuracy x) :
    ∀ k : Nat, AccBracket (em >>> k).mantissa (e + k) (em >>> k).accuracy x
  | 0 => by rw [Int.ofNat_zero, Int.add_zero]; exact h
  | k + 1 => by
    have hstep := AccBracket_shiftRightOne (em >>> k) (e + k) x (AccBracket_shiftRight em e x h k)
    rwa [show (e + (k : Int)) + 1 = e + ((k + 1 : Nat) : Int) by
      rw [Int.natCast_add, Int.add_assoc]; rfl] at hstep

private theorem shiftRight_mantissa (em : UnpackedFloat.ExtendedMantissa) :
    ∀ k : Nat, (em >>> k).mantissa = em.mantissa / 2 ^ k
  | 0 => by simp [HShiftRight.hShiftRight, Nat.iterate]
  | k + 1 => by
    change (em >>> k).mantissa / 2 = em.mantissa / 2 ^ (k + 1)
    rw [shiftRight_mantissa em k, Nat.div_div_eq_div_mul, Nat.pow_succ]

theorem ofMantissaAndAccuracy_mant (m : Nat) (acc : UnpackedFloat.Accuracy) :
    (UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy m acc).mantissa = m := by
  cases acc with | exact => rfl | inexact o => cases o <;> rfl

theorem ofMantissaAndAccuracy_acc (m : Nat) (acc : UnpackedFloat.Accuracy) :
    (UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy m acc).accuracy = acc := by
  cases acc with | exact => rfl | inexact o => cases o <;> rfl

theorem roundedMantissa_err_le_half {em : UnpackedFloat.ExtendedMantissa} {e : Int} {x : Rat}
    (h : AccBracket em.mantissa e em.accuracy x) :
    ((em.roundedMantissa : Rat) * pow2Z e - x).abs ≤ pow2Z e / 2 := by
  have hp := pow2Z_pos e; unfold UnpackedFloat.ExtendedMantissa.roundedMantissa
  have hp2 : 0 ≤ pow2Z e / 2 := rat_div_nonneg (Rat.le_of_lt hp) (by decide)
  cases ha : em.accuracy with
  | exact =>
    rw [ha] at h; unfold AccBracket at h
    simp only [UnpackedFloat.Accuracy.roundToNearestEven]
    rw [h, Rat.sub_self, r_abs_nn Rat.le_refl]; exact hp2
  | inexact o =>
    rw [ha] at h; cases o with
    | lt =>
      unfold AccBracket at h; simp only [UnpackedFloat.Accuracy.roundToNearestEven]
      have hnp : (em.mantissa : Rat) * pow2Z e - x ≤ 0 := by
        have h1 := r_sub_le (Rat.le_of_lt h.1) (Rat.le_refl (a := x)); rwa [Rat.sub_self] at h1
      rw [r_abs_np hnp, r_neg_sub]
      have h2 := r_sub_le (Rat.le_of_lt h.2) (Rat.le_refl (a := (em.mantissa : Rat) * pow2Z e))
      have heq : ((em.mantissa : Rat) + 1 / 2) * pow2Z e - (em.mantissa : Rat) * pow2Z e =
          pow2Z e / 2 := by
        rw [Rat.add_mul, Rat.add_comm ((em.mantissa : Rat) * pow2Z e), Rat.sub_eq_add_neg,
          Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, r_half_mul]
      rwa [heq] at h2
    | eq =>
      unfold AccBracket at h; simp only [UnpackedFloat.Accuracy.roundToNearestEven]
      rcases Nat.mod_two_eq_zero_or_one em.mantissa with h0 | h1
      · rw [h0, Nat.add_zero, h, Rat.add_mul, Rat.sub_eq_add_neg, Rat.neg_add,
          show (em.mantissa : Rat) * pow2Z e + (-((em.mantissa : Rat) * pow2Z e) +
            -(1 / 2 * pow2Z e)) = ((em.mantissa : Rat) * pow2Z e +
            -((em.mantissa : Rat) * pow2Z e)) + -(1 / 2 * pow2Z e) by ac_rfl,
          Rat.add_neg_cancel, Rat.zero_add, rat_abs_neg, r_half_mul, r_abs_nn hp2]
        exact Rat.le_refl
      · rw [h1, Rat.natCast_add, h]
        have heq : (((em.mantissa : Rat) + ((1 : Nat) : Rat)) * pow2Z e -
            ((em.mantissa : Rat) + 1 / 2) * pow2Z e) = pow2Z e / 2 := by
          rw [← r_sub_mul, show ((1 : Nat) : Rat) = 1 from rfl, Rat.sub_eq_add_neg, Rat.neg_add,
            show (em.mantissa : Rat) + 1 + (-(em.mantissa : Rat) + -(1 / 2)) =
              ((em.mantissa : Rat) + -(em.mantissa : Rat)) + (1 + -(1 / 2)) by ac_rfl,
            Rat.add_neg_cancel, Rat.zero_add, r_one_sub_half, r_half_mul]
        rw [heq, r_abs_nn hp2]; exact Rat.le_refl
    | gt =>
      unfold AccBracket at h; simp only [UnpackedFloat.Accuracy.roundToNearestEven]
      rw [Rat.natCast_add]
      have h1r : ((1 : Nat) : Rat) = 1 := rfl
      rw [h1r]
      have hnn : 0 ≤ ((em.mantissa : Rat) + 1) * pow2Z e - x := by
        have h1 := r_sub_le (Rat.le_of_lt h.2) (Rat.le_refl (a := x)); rwa [Rat.sub_self] at h1
      rw [r_abs_nn hnn]
      have h2 := r_sub_le (Rat.le_refl (a := ((em.mantissa : Rat) + 1) * pow2Z e))
        (Rat.le_of_lt h.1)
      have heq : ((em.mantissa : Rat) + 1) * pow2Z e - ((em.mantissa : Rat) + 1 / 2) * pow2Z e =
          pow2Z e / 2 := by
        rw [← r_sub_mul, Rat.sub_eq_add_neg, Rat.neg_add,
          show (em.mantissa : Rat) + 1 + (-(em.mantissa : Rat) + -(1 / 2)) =
            ((em.mantissa : Rat) + -(em.mantissa : Rat)) + (1 + -(1 / 2)) by ac_rfl,
          Rat.add_neg_cancel, Rat.zero_add, r_one_sub_half, r_half_mul]
      rwa [heq] at h2

theorem roundedMantissa_nearest_int {em : UnpackedFloat.ExtendedMantissa} {e : Int} {x : Rat}
    (h : AccBracket em.mantissa e em.accuracy x) (k : Int) :
    ((em.roundedMantissa : Rat) * pow2Z e - x).abs ≤ ((k : Rat) * pow2Z e - x).abs := by
  have hp := pow2Z_pos e
  have hle_or_ge : k ≤ (em.mantissa : Int) ∨ ((em.mantissa + 1 : Nat) : Int) ≤ k := by
    by_cases hle : k ≤ (em.mantissa : Int)
    · exact Or.inl hle
    · exact Or.inr (Int.add_one_le_of_lt (Int.lt_of_not_ge hle))
  have hkr1 : k ≤ (em.mantissa : Int) → (k : Rat) * pow2Z e ≤ (em.mantissa : Rat) * pow2Z e :=
    fun hk => Rat.mul_le_mul_of_nonneg_right
      (by rw [← Rat.intCast_natCast]; exact Rat.intCast_le_intCast.mpr hk) (Rat.le_of_lt hp)
  have hkr2 : ((em.mantissa + 1 : Nat) : Int) ≤ k →
      ((em.mantissa : Rat) + 1) * pow2Z e ≤ (k : Rat) * pow2Z e := fun hk =>
    Rat.mul_le_mul_of_nonneg_right (by
      have : ((em.mantissa + 1 : Nat) : Rat) = (em.mantissa : Rat) + 1 := by
        rw [Rat.natCast_add]; rfl
      rw [← this, ← Rat.intCast_natCast]; exact Rat.intCast_le_intCast.mpr hk) (Rat.le_of_lt hp)
  have hhalf_lo : ((em.mantissa : Rat) + 1 / 2) * pow2Z e - (em.mantissa : Rat) * pow2Z e =
      pow2Z e / 2 := by
    rw [Rat.add_mul, Rat.add_comm ((em.mantissa : Rat) * pow2Z e), Rat.sub_eq_add_neg,
      Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, r_half_mul]
  have hhalf_hi : ((em.mantissa : Rat) + 1) * pow2Z e - ((em.mantissa : Rat) + 1 / 2) * pow2Z e =
      pow2Z e / 2 := by
    rw [← r_sub_mul, Rat.sub_eq_add_neg, Rat.neg_add,
      show (em.mantissa : Rat) + 1 + (-(em.mantissa : Rat) + -(1 / 2)) =
        ((em.mantissa : Rat) + -(em.mantissa : Rat)) + (1 + -(1 / 2)) by ac_rfl,
      Rat.add_neg_cancel, Rat.zero_add, r_one_sub_half, r_half_mul]
  unfold UnpackedFloat.ExtendedMantissa.roundedMantissa
  cases ha : em.accuracy with
  | exact =>
    rw [ha] at h; unfold AccBracket at h; simp only [UnpackedFloat.Accuracy.roundToNearestEven]
    rw [h, Rat.sub_self, r_abs_nn Rat.le_refl]; exact rat_abs_nonneg _
  | inexact o =>
    rw [ha] at h; cases o with
    | lt =>
      unfold AccBracket at h; simp only [UnpackedFloat.Accuracy.roundToNearestEven]
      have hnp : (em.mantissa : Rat) * pow2Z e - x ≤ 0 := by
        have h1 := r_sub_le (Rat.le_of_lt h.1) (Rat.le_refl (a := x)); rwa [Rat.sub_self] at h1
      rw [r_abs_np hnp, r_neg_sub]
      rcases hle_or_ge with hk | hk
      · have h1 := r_sub_le (Rat.le_refl (a := x)) (hkr1 hk)
        have h2 := rat_neg_le_abs ((k : Rat) * pow2Z e - x); rw [r_neg_sub] at h2
        exact r_tr h1 h2
      · have h1 := r_sub_le (Rat.le_of_lt h.2) (Rat.le_refl (a := (em.mantissa : Rat) * pow2Z e))
        rw [hhalf_lo] at h1
        have h2 := r_sub_le (Rat.le_refl (a := ((em.mantissa : Rat) + 1) * pow2Z e))
          (Rat.le_of_lt h.2)
        rw [hhalf_hi] at h2
        exact r_tr h1 (r_tr h2 (r_tr (r_sub_le (hkr2 hk) (Rat.le_refl (a := x))) (rat_le_abs _)))
    | eq =>
      have herr := roundedMantissa_err_le_half (em := em) (e := e) (x := x) (by rw [ha]; exact h)
      unfold UnpackedFloat.ExtendedMantissa.roundedMantissa at herr; rw [ha] at herr
      unfold AccBracket at h
      rcases hle_or_ge with hk | hk
      · have h1 := r_sub_le (Rat.le_refl (a := x)) (hkr1 hk)
        rw [h, hhalf_lo, ← h] at h1
        have h2 := rat_neg_le_abs ((k : Rat) * pow2Z e - x); rw [r_neg_sub] at h2
        exact r_tr herr (r_tr h1 h2)
      · have h1 := r_sub_le (hkr2 hk) (Rat.le_refl (a := x))
        rw [h, hhalf_hi, ← h] at h1
        exact r_tr herr (r_tr h1 (rat_le_abs _))
    | gt =>
      unfold AccBracket at h; simp only [UnpackedFloat.Accuracy.roundToNearestEven]
      rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]
      have hnn : 0 ≤ ((em.mantissa : Rat) + 1) * pow2Z e - x := by
        have h1 := r_sub_le (Rat.le_of_lt h.2) (Rat.le_refl (a := x)); rwa [Rat.sub_self] at h1
      rw [r_abs_nn hnn]
      rcases hle_or_ge with hk | hk
      · have h1 := r_sub_le (Rat.le_refl (a := ((em.mantissa : Rat) + 1) * pow2Z e))
          (Rat.le_of_lt h.1)
        rw [hhalf_hi] at h1
        have h2 := r_sub_le (Rat.le_of_lt h.1) (hkr1 hk)
        rw [hhalf_lo] at h2
        have h3 := rat_neg_le_abs ((k : Rat) * pow2Z e - x); rw [r_neg_sub] at h3
        exact r_tr h1 (r_tr h2 h3)
      · exact r_tr (r_sub_le (hkr2 hk) (Rat.le_refl (a := x))) (rat_le_abs _)

private theorem unpackSign_packComponents_b64 (s : UnpackedFloat.Sign)
    (e : BitVec 11) (m : BitVec 52) :
    UnpackedFloat.unpackSign (spec := .binary64)
      (UnpackedFloat.packComponents .binary64 s e m) = s.toBitVec := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  obtain rfl : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
  dsimp only [UnpackedFloat.unpackSign, UnpackedFloat.packComponents]
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_append]; simp

private theorem f64Sign_packComponents (s : UnpackedFloat.Sign) (e : BitVec 11) (m : BitVec 52) :
    f64Sign (UnpackedFloat.packComponents .binary64 s e m) = (s == .negative) := by
  have hs := unpackSign_eq_f64Sign (UnpackedFloat.packComponents .binary64 s e m)
  rw [unpackSign_packComponents_b64] at hs
  cases s <;> cases hb : f64Sign (UnpackedFloat.packComponents .binary64 _ e m) <;>
    simp [UnpackedFloat.Sign.toBitVec, UnpackedFloat.Sign.ofBitVec, hb] at hs ⊢

private theorem f64Exp_packComponents (s : UnpackedFloat.Sign) (e : BitVec 11) (m : BitVec 52) :
    f64Exp (UnpackedFloat.packComponents .binary64 s e m) = e.toNat := by
  rw [← unpackExponent_toNat_eq_f64Exp, UnpackedFloat.unpackExponent_packComponents]

private theorem f64Mant_packComponents (s : UnpackedFloat.Sign) (e : BitVec 11) (m : BitVec 52) :
    f64Mant (UnpackedFloat.packComponents .binary64 s e m) = m.toNat := by
  rw [← unpackMantissa_toNat_eq_f64Mant, UnpackedFloat.unpackMantissa_packComponents]

private theorem f64IsFinite_packedInfinity (s : UnpackedFloat.Sign) :
    f64IsFinite (UnpackedFloat.packedInfinity .binary64 s) = false := by
  apply Bool.eq_false_iff.mpr; intro h; rw [f64IsFinite_iff_exp_lt] at h
  unfold UnpackedFloat.packedInfinity at h; rw [f64Exp_packComponents] at h
  exact Nat.lt_irrefl 2047 h

theorem pack_zero_props (s : UnpackedFloat.Sign) :
    f64IsFinite (packFloat .d (.zero s)) = true ∧
    f64ValRat (packFloat .d (.zero s)) = 0 ∧
    f64Sign (packFloat .d (.zero s)) = (s == .negative) ∧
    f64Exp (packFloat .d (.zero s)) = 0 ∧
    f64Mant (packFloat .d (.zero s)) = 0 := by
  change f64IsFinite (UnpackedFloat.packedZero .binary64 s) = true ∧ _
  unfold UnpackedFloat.packedZero
  have he : f64Exp (UnpackedFloat.packComponents .binary64 s 0 0) = 0 := by
    rw [f64Exp_packComponents]; rfl
  have hm : f64Mant (UnpackedFloat.packComponents .binary64 s 0 0) = 0 := by
    rw [f64Mant_packComponents]; rfl
  refine ⟨by rw [f64IsFinite_iff_exp_lt, he]; decide, ?_, f64Sign_packComponents s 0 0, he, hm⟩
  change f64ValRat (UnpackedFloat.packComponents .binary64 s 0 0) = 0
  unfold f64ValRat f64MagRat; rw [f64Sign_packComponents, he, hm]; simp

theorem pack_canonical_isFinite (s : UnpackedFloat.Sign) (m : Nat) (e : Int) (hm : 0 < m)
    (hbd : (e = -1074 ∧ m < 2 ^ 52) ∨ (2 ^ 52 ≤ m ∧ m < 2 ^ 53 ∧ -1074 ≤ e ∧ e ≤ 971)) :
    f64IsFinite (packFloat .d (.finite s m e hm)) = true := by
  change f64IsFinite (UnpackedFloat.pack .binary64 (.finite s m e hm)) = true
  dsimp only [UnpackedFloat.pack]
  have hbi : (e + ↑Format.binary64.exponentBias +
      ↑Format.binary64.mantissaBitsWithoutImplicit).toNat = (e + 1075).toNat := by
    change (e + 1023 + 52).toNat = _; rw [Int.add_assoc]; rfl
  rw [hbi]
  rcases hbd with ⟨rfl, hmlt⟩ | ⟨h1, h2, h3, h4⟩
  · have hlog : m.log2 < 52 := (Nat.log2_lt (Nat.ne_of_gt hm)).mpr hmlt
    have hne53 : ¬(m.log2 + 1 = Format.binary64.mantissaBits) :=
      Nat.ne_of_lt (Nat.add_lt_add_right hlog 1)
    simp only [show ¬(2 ^ Format.binary64.exponentBits ≤ ((-1074 : Int) + 1075).toNat + 1) by
      decide, hne53, ↓reduceIte]
    rw [f64IsFinite_iff_exp_lt, f64Exp_packComponents]; decide
  · have hlog1 : 52 ≤ m.log2 := (Nat.le_log2 (Nat.ne_of_gt hm)).mpr h1
    have hlog2 : m.log2 < 53 := (Nat.log2_lt (Nat.ne_of_gt hm)).mpr h2
    have heq53 : m.log2 + 1 = Format.binary64.mantissaBits := by
      change m.log2 + 1 = 53; rw [Nat.le_antisymm (Nat.le_of_lt_succ hlog2) hlog1]
    have hbi_le : (e + 1075).toNat ≤ 2046 := by
      have hle : e + 1075 ≤ (2046 : Nat) := Int.add_le_add_right h4 1075
      exact Int.toNat_le.mpr hle
    have hbi_lt : (e + 1075).toNat < 2047 := Nat.lt_succ_of_le hbi_le
    have hnot2048 : ¬(2 ^ Format.binary64.exponentBits ≤ (e + 1075).toNat + 1) :=
      Nat.not_le.mpr (Nat.add_lt_add_right hbi_lt 1)
    simp only [hnot2048, heq53, ↓reduceIte]
    rw [f64IsFinite_iff_exp_lt, f64Exp_packComponents, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans hbi_lt (by decide))]
    exact hbi_lt

/-- Exact field-level characterization of `packFloat .d (.finite s m e hm)` on canonical floats. -/
theorem pack_canonical_fields (s : UnpackedFloat.Sign) (m : Nat) (e : Int) (hm : 0 < m)
    (hcanon : (e = -1074 ∧ m < 2 ^ 52) ∨ (2 ^ 52 ≤ m ∧ m < 2 ^ 53 ∧ -1074 ≤ e))
    (hfin : f64IsFinite (packFloat .d (.finite s m e hm)) = true) :
    let z := packFloat .d (.finite s m e hm)
    f64ValRat z = signRat s * (m : Rat) * pow2Z e ∧
    f64Sign z = (s == .negative) ∧
    f64UlpRat z = pow2Z e ∧
    f64Exp z = (if m < 2 ^ 52 then 0 else (e + 1075).toNat) ∧
    f64Mant z = (if m < 2 ^ 52 then m else m - 2 ^ 52) := by
  have hpack : packFloat .d (.finite s m e hm) =
      UnpackedFloat.pack .binary64 (.finite s m e hm) := rfl
  dsimp only; rw [hpack] at hfin ⊢
  dsimp only [UnpackedFloat.pack] at hfin ⊢
  have hbi_eq : (e + ↑Format.binary64.exponentBias +
      ↑Format.binary64.mantissaBitsWithoutImplicit).toNat = (e + 1075).toNat := by
    change (e + 1023 + 52).toNat = _; rw [Int.add_assoc]; rfl
  by_cases hinf : 2 ^ Format.binary64.exponentBits ≤
      (e + ↑Format.binary64.exponentBias + ↑Format.binary64.mantissaBitsWithoutImplicit).toNat + 1
  · simp only [hinf, ↓reduceIte] at hfin; rw [f64IsFinite_packedInfinity] at hfin; cases hfin
  · simp only [hinf, ↓reduceIte]
    have hbi_lt : (e + 1075).toNat < 2047 := by
      change ¬(2048 ≤ _) at hinf; rw [hbi_eq] at hinf
      exact Nat.lt_of_succ_lt_succ (Nat.lt_of_not_le hinf)
    rcases hcanon with ⟨rfl, hmlt⟩ | ⟨hmge, hmlt, hege⟩
    · have hlog : m.log2 < 52 := (Nat.log2_lt (Nat.ne_of_gt hm)).mpr hmlt
      have hne53 : ¬(m.log2 + 1 = Format.binary64.mantissaBits) :=
        Nat.ne_of_lt (Nat.add_lt_add_right hlog 1)
      simp only [hne53, ↓reduceIte, hmlt]
      have he0 :
          f64Exp (UnpackedFloat.packComponents .binary64 s 0#11 (BitVec.ofNat 52 m)) = 0 := by
        rw [f64Exp_packComponents]; rfl
      have hm0 :
          f64Mant (UnpackedFloat.packComponents .binary64 s 0#11 (BitVec.ofNat 52 m)) = m := by
        rw [f64Mant_packComponents, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmlt]
      refine ⟨?_, f64Sign_packComponents ..,
        by unfold f64UlpRat; rw [he0]; simp only [beq_self_eq_true, ↓reduceIte], he0, hm0⟩
      unfold f64ValRat f64MagRat; rw [f64Sign_packComponents, he0, hm0]
      simp only [beq_self_eq_true, ↓reduceIte]; cases s
      · simp only [beq_self_eq_true, ↓reduceIte, signRat]; rw [r_neg_one_mul, Rat.neg_mul]
      · simp only [show (UnpackedFloat.Sign.positive == .negative) = false from rfl,
          Bool.false_eq_true, ↓reduceIte, signRat, Rat.one_mul]
    · have hlog1 : 52 ≤ m.log2 := (Nat.le_log2 (Nat.ne_of_gt hm)).mpr hmge
      have hlog2 : m.log2 < 53 := (Nat.log2_lt (Nat.ne_of_gt hm)).mpr hmlt
      have heq53 : m.log2 + 1 = Format.binary64.mantissaBits := by
        change m.log2 + 1 = 53; rw [Nat.le_antisymm (Nat.le_of_lt_succ hlog2) hlog1]
      simp only [heq53, ↓reduceIte, Nat.not_lt.mpr hmge, hbi_eq]
      have he1075_ge1 : (1 : Int) ≤ e + 1075 := Int.add_le_add_right hege 1075
      have hbi_pos : 1 ≤ (e + 1075).toNat := by
        have hnn := Int.le_trans (by decide : (0 : Int) ≤ 1) he1075_ge1
        exact Int.ofNat_le.mp (Int.toNat_of_nonneg hnn ▸ he1075_ge1)
      have he_eq : f64Exp (UnpackedFloat.packComponents .binary64 s
          (BitVec.ofNat 11 (e + 1075).toNat) (BitVec.ofNat 52 m)) = (e + 1075).toNat := by
        rw [f64Exp_packComponents, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_trans hbi_lt (by decide))]
      have hm_eq : f64Mant (UnpackedFloat.packComponents .binary64 s
          (BitVec.ofNat 11 (e + 1075).toNat) (BitVec.ofNat 52 m)) = m - 2 ^ 52 := by
        rw [f64Mant_packComponents, BitVec.toNat_ofNat,
          nat_mod_ge hmge (two_pow53_eq ▸ hmlt)]
      have hne0 : ((e + 1075).toNat == 0) = false :=
        beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hbi_pos)
      have htoInt : ((e + 1075).toNat : Int) - 1075 = e := by
        rw [Int.toNat_of_nonneg (Int.le_trans (by decide) he1075_ge1), Int.add_sub_cancel]
      refine ⟨?_, f64Sign_packComponents .., ?_, he_eq, hm_eq⟩
      · unfold f64ValRat f64MagRat; rw [f64Sign_packComponents, he_eq, hm_eq]
        simp only [hne0, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.add_sub_of_le hmge, htoInt]
        cases s
        · simp only [beq_self_eq_true, ↓reduceIte, signRat]; rw [r_neg_one_mul, Rat.neg_mul]
        · simp only [show (UnpackedFloat.Sign.positive == .negative) = false from rfl,
            Bool.false_eq_true, ↓reduceIte, signRat, Rat.one_mul]
      · unfold f64UlpRat; rw [he_eq]; simp only [hne0, Bool.false_eq_true, ↓reduceIte, htoInt]

theorem targetExponent_b64 (m : Nat) (e : Int) :
    Format.binary64.targetExponent (totalExponent m e) = max (↑m.log2 + e - 52) (-1074) := by
  dsimp only [Format.targetExponent, totalExponent, Format.minExponent, Format.mantissaBits,
    Format.binary64]
  congr 1
  change (m.log2 : Int) + 1 + e - 53 = (m.log2 : Int) + e - 52
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, show ((m.log2 : Int) + 1 + e) + -(53 : Int) =
    (m.log2 : Int) + e + (1 + -(53 : Int)) by ac_rfl]; rfl

/-- Structural characterization of `roundWithAccuracy .binary64` when `e ≤ targetExponent`:
links `f64ValRat z`, `f64Sign z`, `f64UlpRat z`, `f64Exp z`, and `f64Mant z` directly to
`(em₁, e₁) = shiftToTargetExponent .binary64 m e acc`. -/
public theorem roundWithAccuracy_spec (s : UnpackedFloat.Sign) (m : Nat) (e : Int)
    (acc : UnpackedFloat.Accuracy) (hle : e ≤ Format.binary64.targetExponent (totalExponent m e))
    (hfin : f64IsFinite (packFloat .d (UnpackedFloat.roundWithAccuracy .binary64 s m e acc)) =
      true) :
    let p1 := UnpackedFloat.shiftToTargetExponent .binary64 m e acc
    let z := packFloat .d (UnpackedFloat.roundWithAccuracy .binary64 s m e acc)
    (-1074 ≤ p1.2) ∧
    (p1.1.mantissa < 2 ^ 53) ∧
    (p1.2 > -1074 → 2 ^ 52 ≤ p1.1.mantissa) ∧
    (f64ValRat z = signRat s * (p1.1.roundedMantissa : Rat) * pow2Z p1.2) ∧
    (f64Sign z = (s == .negative)) ∧
    (p1.1.roundedMantissa < 2 ^ 53 → f64UlpRat z = pow2Z p1.2) ∧
    (p1.1.roundedMantissa = 2 ^ 53 →
      f64UlpRat z = pow2Z (p1.2 + 1) ∧ 1 < f64Exp z ∧ f64Mant z = 0) := by
  let te₀ := Format.binary64.targetExponent (totalExponent m e)
  let sh := (te₀ - e).toNat
  let em₁ := UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy m acc >>> sh
  let e₁ := e + (sh : Int)
  have he₁_eq : e₁ = te₀ := int_add_toNat_sub hle
  have he₁_ge : -1074 ≤ e₁ := by
    rw [he₁_eq]; dsimp only [te₀]; rw [targetExponent_b64]; exact Int.le_max_right _ _
  have hem₁_mant : em₁.mantissa = m / 2 ^ sh := by
    dsimp only [em₁]; rw [shiftRight_mantissa, ofMantissaAndAccuracy_mant]
  have hm_lt53 : em₁.mantissa < 2 ^ 53 := by
    rw [hem₁_mant]; rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp
    · have hlog : m < 2 ^ (m.log2 + 1) := Nat.lt_log2_self
      have hsh_ge : m.log2 + 1 ≤ sh + 53 := by
        have hte : (m.log2 : Int) + e - 52 ≤ te₀ := by
          dsimp only [te₀]; rw [targetExponent_b64]; exact Int.le_max_left _ _
        have h1 : (m.log2 : Int) + e - 52 ≤ e + (sh : Int) := by rwa [← he₁_eq] at hte
        have h2 : (m.log2 : Int) ≤ (sh : Int) + 52 := by
          have := Int.add_le_add_right (Int.add_le_add_right h1 52) (-e)
          rw [Int.sub_add_cancel, show (m.log2 : Int) + e + -e = (m.log2 : Int) by
            rw [Int.add_assoc, Int.add_right_neg, Int.add_zero],
            show e + (sh : Int) + 52 + -e = (sh : Int) + 52 by
              rw [show e + (sh : Int) + 52 + -e = (e + -e) + ((sh : Int) + 52) by ac_rfl,
                Int.add_right_neg, Int.zero_add]] at this
          exact this
        exact Nat.add_le_add_right (Int.ofNat_le.mp h2) 1
      have hpow : 2 ^ (m.log2 + 1) ≤ 2 ^ (sh + 53) := Nat.pow_le_pow_right (by decide) hsh_ge
      have hmul : 2 ^ (sh + 53) = 2 ^ sh * 2 ^ 53 := Nat.pow_add 2 sh 53
      exact Nat.div_lt_of_lt_mul (by rw [← hmul]; exact Nat.lt_of_lt_of_le hlog hpow)
  have hm_ge52 : e₁ > -1074 → 2 ^ 52 ≤ em₁.mantissa := fun hgt => by
    rw [hem₁_mant]
    have hte_eq : te₀ = (m.log2 : Int) + e - 52 := by
      rw [he₁_eq] at hgt; dsimp only [te₀] at hgt ⊢; rw [targetExponent_b64] at hgt ⊢
      have hlt : ¬((m.log2 : Int) + e - 52 ≤ -1074) := fun hle' => by
        rw [Int.max_eq_right hle'] at hgt; exact Int.lt_irrefl _ hgt
      exact Int.max_eq_left (Int.le_of_lt (Int.lt_of_not_ge hlt))
    have hmpos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · rw [Nat.log2_zero] at hte_eq
        have hle' : e ≤ (0 : Int) + e - 52 := hte_eq ▸ hle
        have h52 := Int.add_le_add_right (Int.add_le_add_right hle' (-e)) 52
        rw [Int.add_right_neg, Int.zero_add, Int.zero_add,
          show e - 52 + -e + 52 = (e + -e) + (-52 + 52) by
            rw [Int.sub_eq_add_neg]; ac_rfl, Int.add_right_neg, Int.add_left_neg] at h52
        exact False.elim (by exact absurd h52 (by decide))
      · exact h
    have hsub_eq : te₀ - e = (m.log2 : Int) - 52 := by
      rw [hte_eq, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
        show (m.log2 : Int) + e + -52 + -e = (e + -e) + ((m.log2 : Int) + -52) by ac_rfl,
        Int.add_right_neg, Int.zero_add]
    have h52_le : 52 ≤ m.log2 := by
      have hnn : 0 ≤ (m.log2 : Int) - 52 := hsub_eq ▸ Int.sub_nonneg.mpr hle
      exact Int.ofNat_le.mp (Int.sub_nonneg.mp hnn)
    have hsh_eq : sh = m.log2 - 52 := by
      dsimp only [sh]; rw [hsub_eq]
      exact Int.ofNat.inj (by
        change (((m.log2 : Int) - (52 : Nat)).toNat : Int) = ((m.log2 - 52 : Nat) : Int)
        rw [Int.toNat_of_nonneg (Int.sub_nonneg.mpr (Int.ofNat_le.mpr h52_le)),
          Int.ofNat_sub h52_le])
    have hmul : 2 ^ 52 * 2 ^ sh = 2 ^ m.log2 := by
      rw [← Nat.pow_add, hsh_eq, Nat.add_sub_of_le h52_le]
    exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos sh)).mpr
      (by rw [hmul]; exact Nat.log2_self_le (Nat.ne_of_gt hmpos))
  have hr_le : em₁.roundedMantissa ≤ 2 ^ 53 := by
    unfold UnpackedFloat.ExtendedMantissa.roundedMantissa
    cases em₁.accuracy with
    | exact => exact Nat.le_of_lt hm_lt53
    | inexact o => cases o with
      | lt => exact Nat.le_of_lt hm_lt53
      | gt => exact Nat.succ_le_of_lt hm_lt53
      | eq =>
        unfold UnpackedFloat.Accuracy.roundToNearestEven
        rcases Nat.mod_two_eq_zero_or_one em₁.mantissa with h0 | h1
        · rw [h0, Nat.add_zero]; exact Nat.le_of_lt hm_lt53
        · rw [h1]; exact Nat.succ_le_of_lt hm_lt53
  have hr_ge : em₁.mantissa ≤ em₁.roundedMantissa := by
    unfold UnpackedFloat.ExtendedMantissa.roundedMantissa
    cases em₁.accuracy with
    | exact => exact Nat.le_refl _
    | inexact o => cases o with
      | lt => exact Nat.le_refl _
      | gt => exact Nat.le_succ _
      | eq => exact Nat.le_add_right _ _
  let r := em₁.roundedMantissa
  have hp1 : UnpackedFloat.shiftToTargetExponent .binary64 m e acc = (em₁, e₁) := rfl
  refine ⟨he₁_ge, hm_lt53, hm_ge52, ?_⟩
  change f64ValRat (packFloat .d (UnpackedFloat.roundWithAccuracy .binary64 s m e acc)) =
      signRat s * (r : Rat) * pow2Z e₁ ∧ _
  unfold UnpackedFloat.roundWithAccuracy at hfin ⊢
  rw [hp1] at hfin ⊢; dsimp only at hfin ⊢
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · have he₁_min : e₁ = -1074 := by
      by_cases hgt : e₁ > -1074
      · have h52 : 2 ^ 52 ≤ r := Nat.le_trans (hm_ge52 hgt) hr_ge
        rw [hr0] at h52
        exact False.elim (Nat.not_le.mpr (Nat.two_pow_pos 52) h52)
      · exact Int.le_antisymm (Int.le_of_not_gt hgt) he₁_ge
    have hsh2 : UnpackedFloat.shiftToTargetExponent .binary64 r e₁ .exact =
        (UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy 0 .exact, -1074) := by
      rw [hr0, he₁_min]
      dsimp only [UnpackedFloat.shiftToTargetExponent, UnpackedFloat.shiftToExponent]
      rw [targetExponent_b64, Nat.log2_zero,
        show max (((0 : Nat) : Int) + (-1074) - 52) (-1074) = -1074 by decide,
        Int.sub_self, Int.toNat_zero, Int.ofNat_zero, Int.add_zero]; rfl
    rw [hsh2]; dsimp only [UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy]
    simp only [↓reduceDIte]
    have ⟨_, hv, hs, he0, _⟩ := pack_zero_props s
    have hne53 : r ≠ 2 ^ 53 := hr0 ▸ Nat.ne_of_lt (Nat.two_pow_pos 53)
    refine ⟨by rw [hv, hr0]; simp, hs, fun _ => by unfold f64UlpRat; rw [he0, he₁_min]; rfl,
      fun hc => absurd hc hne53⟩
  · by_cases hcarry : r = 2 ^ 53
    · have hsh2 : UnpackedFloat.shiftToTargetExponent .binary64 r e₁ .exact =
          (UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy (2 ^ 52) .exact, e₁ + 1) := by
        dsimp only [UnpackedFloat.shiftToTargetExponent, UnpackedFloat.shiftToExponent]
        have hmax : max (((53 : Nat) : Int) + e₁ - 52) (-1074) = e₁ + 1 := by
          have heq : ((53 : Nat) : Int) + e₁ - 52 = e₁ + 1 := by
            change (53 : Int) + e₁ - 52 = e₁ + 1
            rw [Int.sub_eq_add_neg, show (53 : Int) + e₁ + -52 = e₁ + ((53 : Int) + -52) by ac_rfl]
            rfl
          rw [heq]
          exact Int.max_eq_left (Int.le_trans he₁_ge (Int.le_add_of_nonneg_right (by decide)))
        have hdiff : (e₁ + 1 - e₁).toNat = 1 := by
          rw [Int.add_comm e₁ 1, Int.add_sub_cancel]; rfl
        rw [targetExponent_b64, hcarry, Nat.log2_two_pow, hmax, hdiff]
        change (UnpackedFloat.ExtendedMantissa.shiftRightOne
            (UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy (2 ^ 53) .exact),
            e₁ + (1 : Nat)) = _
        rw [show (2 ^ 53 : Nat) = 2 ^ 52 * 2 by rw [Nat.pow_succ]]
        simp [UnpackedFloat.ExtendedMantissa.shiftRightOne,
          UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy]
      rw [hsh2] at hfin ⊢
      dsimp only [UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy] at hfin ⊢
      simp only [Nat.ne_of_gt (Nat.two_pow_pos 52), ↓reduceDIte] at hfin ⊢
      have he1_ge : -1074 ≤ e₁ + 1 := Int.le_trans he₁_ge (Int.le_add_of_nonneg_right (by decide))
      have hcanon : (e₁ + 1 = -1074 ∧ 2 ^ 52 < 2 ^ 52) ∨
          (2 ^ 52 ≤ 2 ^ 52 ∧ 2 ^ 52 < 2 ^ 53 ∧ -1074 ≤ e₁ + 1) :=
        Or.inr ⟨Nat.le_refl _, Nat.pow_lt_pow_right (by decide) (by decide), he1_ge⟩
      have ⟨hv, hs, hulp, hexp, hmant⟩ :=
        pack_canonical_fields s (2 ^ 52) (e₁ + 1) (Nat.two_pow_pos 52) hcanon hfin
      simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_self] at hexp hmant
      have hexp_gt1 : 1 < (e₁ + 1 + 1075).toNat := by
        have h2 : (2 : Int) ≤ e₁ + 1 + 1075 := by
          have := Int.add_le_add_right he₁_ge 1076
          rwa [show e₁ + 1076 = e₁ + 1 + 1075 by
            rw [Int.add_assoc e₁ 1 1075]; rfl] at this
        have hnn := Int.le_trans (by decide : (0 : Int) ≤ 2) h2
        have h2n : 2 ≤ (e₁ + 1 + 1075).toNat := Int.ofNat_le.mp (Int.toNat_of_nonneg hnn ▸ h2)
        exact Nat.lt_of_lt_of_le (by decide) h2n
      have h53_cast : ((2 ^ 53 : Nat) : Rat) = ((2 ^ 52 : Nat) : Rat) * 2 := by
        rw [Nat.pow_succ, Rat.natCast_mul]; rfl
      refine ⟨by rw [hv, pow2Z_add_one, hcarry, h53_cast]; ac_rfl,
        hs, fun hlt => False.elim (Nat.lt_irrefl _ (hcarry ▸ hlt)),
        fun _ => ⟨hulp, hexp ▸ hexp_gt1, hmant⟩⟩
    · have hr_lt53 : r < 2 ^ 53 := Nat.lt_of_le_of_ne hr_le hcarry
      have hlog_le : r.log2 ≤ 52 :=
        Nat.le_of_lt_succ ((Nat.log2_lt (Nat.ne_of_gt hrpos)).mpr hr_lt53)
      have hte2 : Format.binary64.targetExponent (totalExponent r e₁) = e₁ := by
        rw [targetExponent_b64]
        by_cases hgt : e₁ > -1074
        · have hlog52 : 52 ≤ r.log2 :=
            (Nat.le_log2 (Nat.ne_of_gt hrpos)).mpr (Nat.le_trans (hm_ge52 hgt) hr_ge)
          have hlogEq : r.log2 = 52 := Nat.le_antisymm hlog_le hlog52
          rw [hlogEq, show ((52 : Nat) : Int) + e₁ - 52 = e₁ by
            change (52 : Int) + e₁ - 52 = e₁; rw [Int.add_comm, Int.add_sub_cancel]]
          exact Int.max_eq_left he₁_ge
        · have he1Eq : e₁ = -1074 := Int.le_antisymm (Int.le_of_not_gt hgt) he₁_ge
          rw [he1Eq]
          have hle1074 : (r.log2 : Int) + -1074 - 52 ≤ -1074 := by
            have h1 := Int.add_le_add_right (Int.ofNat_le.mpr hlog_le) (-1074 - 52)
            rwa [Int.sub_eq_add_neg, show (r.log2 : Int) + -1074 + -52 =
              (r.log2 : Int) + (-1074 - 52) by rw [Int.sub_eq_add_neg]; ac_rfl]
          exact Int.max_eq_right hle1074
      have hsh2 : UnpackedFloat.shiftToTargetExponent .binary64 r e₁ .exact =
          (UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy r .exact, e₁) := by
        dsimp only [UnpackedFloat.shiftToTargetExponent, UnpackedFloat.shiftToExponent]
        rw [hte2, Int.sub_self, Int.toNat_zero, Int.ofNat_zero, Int.add_zero]; rfl
      rw [hsh2] at hfin ⊢
      dsimp only [UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy] at hfin ⊢
      simp only [Nat.ne_of_gt hrpos, ↓reduceDIte] at hfin ⊢
      have hcanon : (e₁ = -1074 ∧ r < 2 ^ 52) ∨ (2 ^ 52 ≤ r ∧ r < 2 ^ 53 ∧ -1074 ≤ e₁) := by
        by_cases h52 : r < 2 ^ 52
        · left; refine ⟨?_, h52⟩; by_cases hgt : e₁ > -1074
          · exact False.elim (Nat.not_le.mpr h52 (Nat.le_trans (hm_ge52 hgt) hr_ge))
          · exact Int.le_antisymm (Int.le_of_not_gt hgt) he₁_ge
        · right; exact ⟨Nat.le_of_not_lt h52, hr_lt53, he₁_ge⟩
      have ⟨hv, hs, hulp, _, _⟩ := pack_canonical_fields s r e₁ hrpos hcanon hfin
      exact ⟨hv, hs, fun _ => hulp, fun hc => absurd hc hcarry⟩

private theorem shiftToTargetExponent_accBracket {m : Nat} {e : Int}
    {acc : UnpackedFloat.Accuracy} {x : Rat} (hbr : AccBracket m e acc x) :
    let p1 := UnpackedFloat.shiftToTargetExponent .binary64 m e acc
    AccBracket p1.1.mantissa p1.2 p1.1.accuracy x := by
  dsimp only [UnpackedFloat.shiftToTargetExponent, UnpackedFloat.shiftToExponent]
  exact AccBracket_shiftRight (UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy m acc) e x
    (by rw [ofMantissaAndAccuracy_mant, ofMantissaAndAccuracy_acc]; exact hbr) _

private theorem half_pow2Z_eq_u64 (e : Int) :
    pow2Z e / 2 = u64 * (((2 ^ 52 : Nat) : Rat) * pow2Z e) := by
  unfold u64; rw [← pow2Z_ofNat_eq 52]
  have h1 : pow2Z (-53) * pow2Z ((52 : Nat) : Int) = pow2Z (-1) := by rw [← pow2Z_add]; congr 1
  calc pow2Z e / 2 = pow2Z (-1) * pow2Z e := by rw [pow2Z_neg_one, r_half_mul]
    _ = (pow2Z (-53) * pow2Z ((52 : Nat) : Int)) * pow2Z e := by rw [h1]
    _ = _ := Rat.mul_assoc ..

/-- **Master Nearest-`binary64` Theorem (`<= std3`):** -/
public theorem roundWithAccuracy_isNearestF64 {s : UnpackedFloat.Sign} {m : Nat} {e : Int}
    {acc : UnpackedFloat.Accuracy} {x : Rat}
    (hle : e ≤ Format.binary64.targetExponent (totalExponent m e))
    (hbr : AccBracket m e acc x)
    (hfin : f64IsFinite (packFloat .d (UnpackedFloat.roundWithAccuracy .binary64 s m e acc)) =
      true) :
    IsNearestF64 (signRat s * x)
      (packFloat .d (UnpackedFloat.roundWithAccuracy .binary64 s m e acc)) := by
  let p1 := UnpackedFloat.shiftToTargetExponent .binary64 m e acc
  let z := packFloat .d (UnpackedFloat.roundWithAccuracy .binary64 s m e acc)
  have ⟨he₁_ge, _, hm_ge52, hz_val, _, _, _⟩ := roundWithAccuracy_spec s m e acc hle hfin
  change -1074 ≤ p1.2 at he₁_ge; change p1.2 > -1074 → 2 ^ 52 ≤ p1.1.mantissa at hm_ge52
  have hbr1 := shiftToTargetExponent_accBracket hbr
  refine ⟨hfin, fun w _ => ?_⟩
  let w' : BitVec 64 := match s with | .positive => w | .negative => w ^^^ 0x8000000000000000#64
  have hdist_w : (f64ValRat w - signRat s * x).abs = (f64ValRat w' - x).abs := by
    cases s
    · dsimp only [w', signRat]; rw [f64ValRat_neg, r_neg_one_mul, Rat.sub_eq_add_neg, Rat.neg_neg,
        show f64ValRat w + x = -(-f64ValRat w - x) by
          rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.neg_neg], rat_abs_neg]
    · dsimp only [w', signRat]; rw [Rat.one_mul]
  have hdist_z : (f64ValRat z - signRat s * x).abs =
      ((p1.1.roundedMantissa : Rat) * pow2Z p1.2 - x).abs := by
    rw [hz_val, Rat.mul_assoc (signRat s), ← r_mul_sub, signRat_mul_abs]
  rw [hdist_z, hdist_w]
  let ew : Int := if f64Exp w' == 0 then -1074 else (f64Exp w' : Int) - 1075
  have hew_ge : -1074 ≤ ew := by
    dsimp only [ew]; by_cases h0 : f64Exp w' == 0
    · simp [h0]
    · have hpos : 1 ≤ f64Exp w' := Nat.pos_of_ne_zero fun h => h0 (beq_iff_eq.mpr h)
      simp only [h0, Bool.false_eq_true, ↓reduceIte]
      have h1 : (1 : Int) ≤ (f64Exp w' : Int) := Int.ofNat_le.mpr hpos
      exact Int.le_sub_right_of_add_le (Int.le_trans (by decide) h1)
  by_cases hge : p1.2 ≤ ew
  · let mw : Nat := if f64Exp w' == 0 then f64Mant w' else 2 ^ 52 + f64Mant w'
    let d : Nat := (ew - p1.2).toNat
    let kw : Int := if f64Sign w' then -((mw * 2 ^ d : Nat) : Int) else ((mw * 2 ^ d : Nat) : Int)
    have hkw : f64ValRat w' = (kw : Rat) * pow2Z p1.2 := by
      have hew_eq : ew = p1.2 + (d : Int) := (int_add_toNat_sub hge).symm
      have hmag : f64MagRat w' = ((mw * 2 ^ d : Nat) : Rat) * pow2Z p1.2 := by
        unfold f64MagRat; dsimp only [mw, ew] at hew_eq ⊢
        rw [Rat.natCast_mul, ← pow2Z_ofNat_eq d]
        by_cases h0 : f64Exp w' == 0 <;>
          (simp only [h0, Bool.false_eq_true, ↓reduceIte] at hew_eq ⊢
           rw [hew_eq, pow2Z_add]; ac_rfl)
      unfold f64ValRat; rw [hmag]; dsimp only [kw]
      cases f64Sign w'
      · simp only [Bool.false_eq_true, ↓reduceIte, Rat.intCast_natCast]
      · simp only [↓reduceIte, Rat.intCast_neg, Rat.intCast_natCast, Rat.neg_mul]
    rw [hkw]; exact roundedMantissa_nearest_int hbr1 kw
  · have hp1_gt : p1.2 > -1074 := Int.lt_of_le_of_lt hew_ge (Int.lt_of_not_ge hge)
    have hx_ge : ((2 ^ 52 : Nat) : Rat) * pow2Z p1.2 ≤ x :=
      r_tr (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (hm_ge52 hp1_gt))
        (Rat.le_of_lt (pow2Z_pos p1.2))) (AccBracket_lower hbr1)
    have hmlt := f64Mant_lt w'
    have hmag_le : f64MagRat w' ≤ ((2 ^ 53 - 1 : Nat) : Rat) * pow2Z (p1.2 - 1) := by
      have hpow_le := pow2Z_le_of_le (Int.le_sub_one_of_lt (Int.lt_of_not_ge hge))
      unfold f64MagRat; dsimp only [ew] at hpow_le
      have h2m1 : 2 ^ 52 + f64Mant w' ≤ 2 ^ 53 - 1 := by
        have hlt53 : 2 ^ 52 + f64Mant w' < 2 ^ 53 := two_pow53_eq ▸ Nat.add_lt_add_left hmlt _
        exact Nat.le_sub_one_of_lt hlt53
      by_cases h0 : f64Exp w' == 0
      · simp only [h0, ↓reduceIte] at hpow_le ⊢
        have hmle : f64Mant w' ≤ 2 ^ 53 - 1 := Nat.le_trans (Nat.le_add_left _ _) h2m1
        exact r_tr (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hmle)
            (Rat.le_of_lt (pow2Z_pos (-1074))))
          (Rat.mul_le_mul_of_nonneg_left hpow_le (Rat.natCast_nonneg (a := 2 ^ 53 - 1)))
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hpow_le ⊢
        exact r_tr (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h2m1)
            (Rat.le_of_lt (pow2Z_pos ((f64Exp w' : Int) - 1075))))
          (Rat.mul_le_mul_of_nonneg_left hpow_le (Rat.natCast_nonneg (a := 2 ^ 53 - 1)))
    have hw_le : f64ValRat w' ≤ ((2 ^ 53 - 1 : Nat) : Rat) * pow2Z (p1.2 - 1) :=
      r_tr (f64ValRat_abs w' ▸ rat_le_abs (f64ValRat w')) hmag_le
    have h53_eq : ((2 ^ 53 - 1 : Nat) : Rat) * pow2Z (p1.2 - 1) =
        ((2 ^ 52 : Nat) : Rat) * pow2Z p1.2 - pow2Z p1.2 / 2 := by
      rw [pow2Z_sub_one]
      have hcast : ((2 ^ 53 - 1 : Nat) : Rat) + 1 = 2 * ((2 ^ 52 : Nat) : Rat) := by
        rw [show (1 : Rat) = ((1 : Nat) : Rat) from rfl, ← Rat.natCast_add,
          Nat.sub_add_cancel (Nat.two_pow_pos 53), two_pow53_eq, ← Nat.two_mul, Rat.natCast_mul]
        rfl
      have hsub : ((2 ^ 53 - 1 : Nat) : Rat) = 2 * ((2 ^ 52 : Nat) : Rat) - 1 := by
        rw [← hcast, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
      rw [hsub, r_sub_mul, Rat.one_mul, show 2 * ((2 ^ 52 : Nat) : Rat) * (pow2Z p1.2 / 2) =
        ((2 ^ 52 : Nat) : Rat) * (pow2Z p1.2 / 2 * 2) by ac_rfl,
        r_div_mul_cancel (by decide : (2 : Rat) ≠ 0)]
    have hdiff : pow2Z p1.2 / 2 ≤ x - f64ValRat w' := by
      have h1 := r_sub_le hx_ge (h53_eq ▸ hw_le)
      have hl : ((2 ^ 52 : Nat) : Rat) * pow2Z p1.2 -
          (((2 ^ 52 : Nat) : Rat) * pow2Z p1.2 - pow2Z p1.2 / 2) = pow2Z p1.2 / 2 := by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg,
          show ((2 ^ 52 : Nat) : Rat) * pow2Z p1.2 +
            (-(((2 ^ 52 : Nat) : Rat) * pow2Z p1.2) + pow2Z p1.2 / 2) =
            (((2 ^ 52 : Nat) : Rat) * pow2Z p1.2 + -(((2 ^ 52 : Nat) : Rat) * pow2Z p1.2)) +
            pow2Z p1.2 / 2 by ac_rfl,
          Rat.add_neg_cancel, Rat.zero_add]
      rwa [hl] at h1
    have habs := rat_neg_le_abs (f64ValRat w' - x); rw [r_neg_sub] at habs
    exact r_tr (roundedMantissa_err_le_half hbr1) (r_tr hdiff habs)

/-- **Master Mixed RN Error Theorem (`<= std3`):** -/
public theorem roundWithAccuracy_mixedRnErr {s : UnpackedFloat.Sign} {m : Nat} {e : Int}
    {acc : UnpackedFloat.Accuracy} {x : Rat}
    (hle : e ≤ Format.binary64.targetExponent (totalExponent m e))
    (hbr : AccBracket m e acc x)
    (hfin : f64IsFinite (packFloat .d (UnpackedFloat.roundWithAccuracy .binary64 s m e acc)) =
      true) :
    MixedRnErr u64 eta64 (signRat s * x)
      (f64ValRat (packFloat .d (UnpackedFloat.roundWithAccuracy .binary64 s m e acc))) := by
  let p1 := UnpackedFloat.shiftToTargetExponent .binary64 m e acc
  have ⟨he₁_ge, _, hm_ge52, hz_val, _, _, _⟩ := roundWithAccuracy_spec s m e acc hle hfin
  change -1074 ≤ p1.2 at he₁_ge; change p1.2 > -1074 → 2 ^ 52 ≤ p1.1.mantissa at hm_ge52
  have hbr1 := shiftToTargetExponent_accBracket hbr
  unfold MixedRnErr; rw [hz_val, signRat_mul_abs, Rat.mul_assoc (signRat s), ← r_mul_sub,
    signRat_mul_abs]
  have herr := roundedMantissa_err_le_half hbr1
  by_cases hgt : p1.2 > -1074
  · have hx_ge : ((2 ^ 52 : Nat) : Rat) * pow2Z p1.2 ≤ x :=
      r_tr (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (hm_ge52 hgt))
        (Rat.le_of_lt (pow2Z_pos p1.2))) (AccBracket_lower hbr1)
    rw [r_abs_nn (AccBracket_nonneg hbr1)]
    rw [half_pow2Z_eq_u64] at herr
    exact r_tr herr (r_tr (Rat.mul_le_mul_of_nonneg_left hx_ge (Rat.le_of_lt u64_pos))
      (r_le_add_r (Rat.le_of_lt eta64_pos)))
  · have hp1_eq : p1.2 = -1074 := Int.le_antisymm (Int.le_of_not_gt hgt) he₁_ge
    rw [hp1_eq] at herr ⊢
    have hhalf : pow2Z (-1074) / 2 = eta64 := by unfold eta64; rw [← pow2Z_sub_one]; congr 1
    rw [hhalf] at herr
    exact r_tr herr (r_le_add_l (Rat.mul_nonneg (Rat.le_of_lt u64_pos) (rat_abs_nonneg x)))

theorem log2_mul_two_pow {n : Nat} (hn : 0 < n) :
    ∀ k : Nat, (n * 2 ^ k).log2 = n.log2 + k
  | 0 => by simp
  | k + 1 => by
    have hp := Nat.mul_pos hn (Nat.two_pow_pos k)
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (n * 2 ^ k) 2,
      Nat.log2_two_mul (Nat.ne_of_gt hp), log2_mul_two_pow hn k, Nat.add_assoc]

/-- Unified properties of `UnpackedFloat.round .binary64 s m e`: nearest, mixed error, AND
exact subnormal / pure relative error `≤ u64 * |x|` whenever `-1074 ≤ e`. -/
public theorem round_props {s : UnpackedFloat.Sign} {m : Nat} {e : Int} (hm : 0 < m)
    (hfin : f64IsFinite (packFloat .d (UnpackedFloat.round .binary64 s m e)) = true) :
    let x := signRat s * (m : Rat) * pow2Z e
    let z := packFloat .d (UnpackedFloat.round .binary64 s m e)
    IsNearestF64 x z ∧ MixedRnErr u64 eta64 x (f64ValRat z) ∧
    (-1074 ≤ e → (f64ValRat z - x).abs ≤ u64 * x.abs) := by
  let te₀ := Format.binary64.targetExponent (totalExponent m e)
  let shL := (e - te₀).toNat; let m' := m * 2 ^ shL; let e' := e - (shL : Int)
  have hlog : m'.log2 = m.log2 + shL := log2_mul_two_pow hm shL
  have hte' : Format.binary64.targetExponent (totalExponent m' e') = te₀ := by
    dsimp only [te₀]; rw [targetExponent_b64, targetExponent_b64, hlog]; congr 1
    dsimp only [e']; rw [Int.natCast_add, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
      Int.sub_eq_add_neg, show (m.log2 : Int) + (shL : Int) + (e + -(shL : Int)) + -52 =
        ((shL : Int) + -(shL : Int)) + ((m.log2 : Int) + e + -52) by ac_rfl,
      Int.add_right_neg, Int.zero_add]
  have hle' : e' ≤ Format.binary64.targetExponent (totalExponent m' e') := by
    rw [hte']; dsimp only [e', shL]
    by_cases hle : te₀ ≤ e
    · rw [int_sub_toNat_sub hle]; exact Int.le_refl _
    · have h0 : (e - te₀).toNat = 0 :=
        Int.toNat_of_nonpos (i_sub_nonpos (Int.le_of_lt (Int.lt_of_not_ge hle)))
      rw [h0, Int.ofNat_zero, Int.sub_zero]; exact Int.le_of_lt (Int.lt_of_not_ge hle)
  have hval_eq : (m' : Rat) * pow2Z e' = (m : Rat) * pow2Z e := by
    dsimp only [m', e']; rw [Rat.natCast_mul, ← pow2Z_ofNat_eq shL]
    have h1 : pow2Z (shL : Int) * pow2Z (e - (shL : Int)) = pow2Z e := by
      rw [← pow2Z_add, Int.add_comm, Int.sub_add_cancel]
    rw [Rat.mul_assoc, h1]
  have hround_eq : UnpackedFloat.round .binary64 s m e =
      UnpackedFloat.roundWithAccuracy .binary64 s m' e' .exact := by
    dsimp only [UnpackedFloat.round, UnpackedFloat.decreaseExponent, te₀, m', e', shL]
    rw [Nat.shiftLeft_eq]
  have hbr' : AccBracket m' e' .exact ((m : Rat) * pow2Z e) := hval_eq.symm
  have hassoc : signRat s * ((m : Rat) * pow2Z e) = signRat s * (m : Rat) * pow2Z e :=
    (Rat.mul_assoc ..).symm
  dsimp only; rw [hround_eq] at hfin ⊢
  refine ⟨hassoc ▸ roundWithAccuracy_isNearestF64 hle' hbr' hfin,
    hassoc ▸ roundWithAccuracy_mixedRnErr hle' hbr' hfin, fun he => ?_⟩
  let p1 := UnpackedFloat.shiftToTargetExponent .binary64 m' e' .exact
  have ⟨_, _, hm_ge52, hz_val, _, _, _⟩ := roundWithAccuracy_spec s m' e' .exact hle' hfin
  have hbr1 := shiftToTargetExponent_accBracket hbr'
  have hdist :
      (f64ValRat (packFloat .d (UnpackedFloat.roundWithAccuracy .binary64 s m' e' .exact)) -
        signRat s * (m : Rat) * pow2Z e).abs =
      ((p1.1.roundedMantissa : Rat) * pow2Z p1.2 - (m : Rat) * pow2Z e).abs := by
    rw [hz_val, Rat.mul_assoc (signRat s), Rat.mul_assoc (signRat s), ← r_mul_sub, signRat_mul_abs]
  have hnorm_abs : (signRat s * (m : Rat) * pow2Z e).abs = (m : Rat) * pow2Z e := by
    rw [← hassoc, signRat_mul_abs]
    exact r_abs_nn (Rat.mul_nonneg (Rat.natCast_nonneg (a := m)) (Rat.le_of_lt (pow2Z_pos e)))
  rw [hdist, hnorm_abs]
  by_cases hgt : p1.2 > -1074
  · have hx_ge : ((2 ^ 52 : Nat) : Rat) * pow2Z p1.2 ≤ (m : Rat) * pow2Z e :=
      r_tr (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (hm_ge52 hgt))
        (Rat.le_of_lt (pow2Z_pos p1.2))) (AccBracket_lower hbr1)
    have herr := roundedMantissa_err_le_half hbr1
    rw [half_pow2Z_eq_u64] at herr
    exact r_tr herr (Rat.mul_le_mul_of_nonneg_left hx_ge (Rat.le_of_lt u64_pos))
  · have hte_ge : -1074 ≤ te₀ := by
      dsimp only [te₀]; rw [targetExponent_b64]; exact Int.le_max_right _ _
    have hp1_eq_te : p1.2 = te₀ := by
      dsimp only [p1, UnpackedFloat.shiftToTargetExponent, UnpackedFloat.shiftToExponent]
      rw [hte']; exact int_add_toNat_sub (hte' ▸ hle')
    have hte_min : te₀ = -1074 :=
      Int.le_antisymm (hp1_eq_te ▸ Int.le_of_not_gt hgt) hte_ge
    have he'_min : e' = -1074 := by
      dsimp only [e', shL]; rw [hte_min]; exact int_sub_toNat_sub he
    have hp1_exact :
        p1 = (UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy m' .exact, -1074) := by
      dsimp only [p1, UnpackedFloat.shiftToTargetExponent, UnpackedFloat.shiftToExponent]
      rw [hte', hte_min, he'_min, Int.sub_self, Int.toNat_zero, Int.ofNat_zero, Int.add_zero]; rfl
    rw [hp1_exact]; dsimp only
    change ((m' : Rat) * pow2Z (-1074) - (m : Rat) * pow2Z e).abs ≤ _
    rw [← he'_min, hval_eq, Rat.sub_self, r_abs_nn Rat.le_refl]
    exact Rat.mul_nonneg (Rat.le_of_lt u64_pos)
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := m)) (Rat.le_of_lt (pow2Z_pos e)))

theorem normalize_props (m : Int) (e : Int) (zs : UnpackedFloat.Sign)
    (hfin : f64IsFinite (packFloat .d (UnpackedFloat.normalize .binary64 m e zs)) = true) :
    IsNearestF64 ((m : Rat) * pow2Z e)
      (packFloat .d (UnpackedFloat.normalize .binary64 m e zs)) ∧
    MixedRnErr u64 eta64 ((m : Rat) * pow2Z e)
      (f64ValRat (packFloat .d (UnpackedFloat.normalize .binary64 m e zs))) ∧
    (-1074 ≤ e →
      (f64ValRat (packFloat .d (UnpackedFloat.normalize .binary64 m e zs)) -
        (m : Rat) * pow2Z e).abs ≤ u64 * ((m : Rat) * pow2Z e).abs) := by
  unfold UnpackedFloat.normalize at hfin ⊢
  by_cases hlt : m < 0
  · rw [show compare m 0 = .lt by simp [Ord.compare, compareOfLessAndEq, hlt]] at hfin ⊢
    have hneg_pos : (0 : Int) < -m := Int.neg_pos.mpr hlt
    have hpos : 0 < (-m).toNat :=
      Int.ofNat_lt.mp (Int.toNat_of_nonneg (Int.le_of_lt hneg_pos) ▸ hneg_pos)
    have hm_eq : signRat .negative * ((-m).toNat : Rat) * pow2Z e = (m : Rat) * pow2Z e := by
      have h2 : ((-m).toNat : Rat) = -(m : Rat) := by
        rw [← Rat.intCast_natCast, Int.toNat_of_nonneg (Int.le_of_lt hneg_pos), Rat.intCast_neg]
      rw [h2]; unfold signRat; rw [r_neg_one_mul, Rat.neg_neg]
    have h := round_props (s := .negative) (e := e) hpos hfin; rwa [hm_eq] at h
  · by_cases h0 : m = 0
    · subst h0; rw [show compare (0 : Int) 0 = .eq from rfl] at hfin ⊢
      have ⟨_, hzval, _, _, _⟩ := pack_zero_props zs
      rw [show ((0 : Int) : Rat) * pow2Z e = 0 by simp]
      refine ⟨⟨hfin, fun _ _ => by
          rw [hzval, Rat.sub_self, r_abs_nn Rat.le_refl]; exact rat_abs_nonneg _⟩,
        by unfold MixedRnErr; rw [hzval, Rat.sub_self, r_abs_nn Rat.le_refl,
            Rat.mul_zero, Rat.zero_add]; exact Rat.le_of_lt eta64_pos,
        fun _ => by rw [hzval, Rat.sub_self, r_abs_nn Rat.le_refl, Rat.mul_zero]; exact Rat.le_refl⟩
    · rw [show compare m 0 = .gt by
        simp [Ord.compare, compareOfLessAndEq, hlt, h0]] at hfin ⊢
      have hm_pos : (0 : Int) < m := i_lt_of_le_ne (Int.le_of_not_gt hlt) (Ne.symm h0)
      have hpos : 0 < m.toNat :=
        Int.ofNat_lt.mp (Int.toNat_of_nonneg (Int.le_of_lt hm_pos) ▸ hm_pos)
      have hm_eq : signRat .positive * (m.toNat : Rat) * pow2Z e = (m : Rat) * pow2Z e := by
        have h2 : (m.toNat : Rat) = (m : Rat) := by
          rw [← Rat.intCast_natCast, Int.toNat_of_nonneg (Int.le_of_lt hm_pos)]
        rw [h2]; unfold signRat; rw [Rat.one_mul]
      have h := round_props (s := .positive) (e := e) hpos hfin; rwa [hm_eq] at h

theorem isNearestF64_exact {z : BitVec 64} (hfin : f64IsFinite z = true) :
    IsNearestF64 (f64ValRat z) z :=
  ⟨hfin, fun _ _ => by rw [Rat.sub_self, r_abs_nn Rat.le_refl]; exact rat_abs_nonneg _⟩

theorem mixedRnErr_exact (x : Rat) : MixedRnErr u64 eta64 x x := by
  unfold MixedRnErr; rw [Rat.sub_self, r_abs_nn Rat.le_refl]
  exact Rat.add_nonneg (Rat.mul_nonneg (Rat.le_of_lt u64_pos) (rat_abs_nonneg x))
    (Rat.le_of_lt eta64_pos)

theorem pack_unpack_props {b : BitVec 64} (hb : f64IsFinite b = true) :
    f64IsFinite (packFloat .d (unpackFloat .d b)) = true ∧
    f64ValRat (packFloat .d (unpackFloat .d b)) = f64ValRat b := by
  have hfa : (unpackFloat .d b).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
  have hva := unpacked_finite_val_eq b (unpackFloat .d b) rfl hfa
  cases hu : unpackFloat .d b with
  | notANumber | infinity _ => rw [hu] at hfa; cases hfa
  | zero s =>
    rw [hu] at hva; simp only [unpackedToRat?, Option.some.injEq] at hva
    have ⟨hf, hv, _, _, _⟩ := pack_zero_props s; exact ⟨hf, by rw [hv, hva]⟩
  | finite s m e hm =>
    rw [hu] at hva; simp only [unpackedToRat?, Option.some.injEq] at hva
    have hbd := unpacked_bounds_of_unpack b s m e hm hu
    have hf := pack_canonical_isFinite s m e hm hbd
    have hcanon : (e = -1074 ∧ m < 2 ^ 52) ∨ (2 ^ 52 ≤ m ∧ m < 2 ^ 53 ∧ -1074 ≤ e) := by
      rcases hbd with h | ⟨h1, h2, h3, _⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2, h3⟩
    exact ⟨hf, by rw [(pack_canonical_fields s m e hm hcanon hf).1, hva]⟩

theorem shiftLeft_pow2Z (m : Nat) (e e₀ : Int) (hle : e₀ ≤ e) :
    ((m <<< (e - e₀).toNat : Nat) : Rat) * pow2Z e₀ = (m : Rat) * pow2Z e := by
  rw [Nat.shiftLeft_eq, Rat.natCast_mul, ← pow2Z_ofNat_eq]
  have heq : pow2Z ((e - e₀).toNat : Int) * pow2Z e₀ = pow2Z e := by
    rw [← pow2Z_add, Int.add_comm, int_add_toNat_sub hle]
  rw [Rat.mul_assoc, heq]

end

end LeanQbe.T.Examples.NumOpt.Spec
