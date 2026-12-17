/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Ops
public import LeanQbe.T.Examples.NumOpt.Spec.RatKit

/-!
# `NumOpt.Spec.Float64Rat`: Exact `Float.Model.Format.binary64` ↔ `Rat` Rounding & Higham Enclosures

Pure Tier-0 (`Init`-only, `0` Mathlib, `<= std3`) bridge between LeanQbe's IEEE-754 `binary64`
semantics (`Float.Model.Format.binary64`) and exact rational arithmetic (`Rat`):
1. Exact dyadic decoding `f64ToRat? : BitVec 64 → Option Rat` (`isSome ↔ f64IsFinite`).
2. IEEE-754 `binary64` constants (`u64 = 2^-53`, `eta64 = 2^-1075`, `maxFinite64`).
3. **Zero-MXCSR Outward Rounding (`f64NextUp`, `f64NextDn` via `u64` bit `± 1`):**
   - Exact value order (`f64NextDn < x < f64NextUp`) and exact bit-level ULP step lemmas.
   - Universal RN-even bracketing theorem: for ANY finite RN-even rounded result `z` of exact `x`,
     if `f64NextDn z` and `f64NextUp z` are finite, then
     `toRat(f64NextDn z) ≤ x ≤ toRat(f64NextUp z)`
     — with zero hardware MXCSR rounding-mode switches!
4. **All-Range Mixed RN Error Model & Higham Subnormal-Safe Dot-Product Enclosure:**
   - Proves `(1 + u)^m - 1 ≤ γ_m = m*u / (1 - m*u)` for `m * u < 1`.
   - Proves inductively that any `n`-term IEEE-754 RN dot product (including subnormals via
     `|fl(x) - x| ≤ u|x| + η`) satisfies
     `|s_n - aᵀb| ≤ γ_{n+1} |a|ᵀ|b| + c_n η`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Spec

open LeanQbe.T Float.Model

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

private theorem r_ne_of_gt {a b : Rat} (h : b < a) : a ≠ b :=
  fun heq => Rat.not_le.mpr h (heq ▸ Rat.le_refl)

private theorem r_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h1 (Rat.le_trans h2 h)

private theorem r_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h2 (Rat.le_trans h h1)

private theorem r_lt_trans {a b c : Rat} (h1 : a < b) (h2 : b < c) : a < c :=
  r_lt_of_lt_of_le h1 (Rat.le_of_lt h2)

private theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)

private theorem r_add_nn {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := r_add_le ha hb; rwa [Rat.zero_add] at h

private theorem r_sub_add_cancel (a b : Rat) : a - b + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]

private theorem r_neg_sub (a b : Rat) : -(a - b) = b - a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]

private theorem r_sub_le {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact r_add_le h1 (Rat.neg_le_neg h2)

private theorem r_sub_nonneg {a b : Rat} (h : b ≤ a) : 0 ≤ a - b := by
  have h1 := r_sub_le h (Rat.le_refl (a := b)); rwa [Rat.sub_self] at h1

private theorem r_le_of_sub_nonneg {a b : Rat} (h : 0 ≤ a - b) : b ≤ a := by
  have h1 := Rat.add_le_add_right (c := b).mpr h
  rwa [Rat.zero_add, r_sub_add_cancel] at h1

private theorem r_sub_pos {a b : Rat} (h : b < a) : 0 < a - b :=
  Rat.not_le.mp fun hle => Rat.not_le.mpr h (by
    have h1 := Rat.add_le_add_right (c := b).mpr hle
    rwa [Rat.zero_add, r_sub_add_cancel] at h1)

private theorem r_lt_of_sub_pos {a b : Rat} (h : 0 < a - b) : b < a :=
  Rat.not_le.mp fun hle => Rat.not_le.mpr h (by
    have h1 := r_sub_le hle (Rat.le_refl (a := b)); rwa [Rat.sub_self] at h1)

private theorem r_neg_lt_neg {a b : Rat} (h : a < b) : -b < -a :=
  Rat.not_le.mp fun hle => Rat.not_le.mpr h (by
    have h1 := Rat.neg_le_neg hle; rwa [Rat.neg_neg, Rat.neg_neg] at h1)

private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

private theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]

private theorem r_mul_div_cancel {a b : Rat} (hb : b ≠ 0) : a * b / b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel b hb, Rat.mul_one]

private theorem r_one_div_one_div {a : Rat} (_ha : a ≠ 0) : 1 / (1 / a) = a := by
  rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul, Rat.inv_inv]

private theorem r_mul_one_div_two (a : Rat) : 2 * (1 / (2 * a)) = 1 / a := by
  by_cases ha : a = 0
  · subst ha; rw [Rat.mul_zero, Rat.div_def, Rat.inv_zero, Rat.mul_zero, Rat.mul_zero]
  · rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul, Rat.inv_mul_rev,
      Rat.mul_comm a⁻¹ 2⁻¹, ← Rat.mul_assoc, Rat.mul_inv_cancel 2 (by decide), Rat.one_mul]

private theorem r_le_add_of_nonneg_left {a b : Rat} (ha : 0 ≤ a) : b ≤ a + b := by
  have h := Rat.add_le_add_right (c := b).mpr ha; rwa [Rat.zero_add] at h

private theorem r_le_add_of_nonneg_right {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := Rat.add_le_add_left (c := a).mpr hb; rwa [Rat.add_zero] at h

private theorem r_add_le_of_le_sub {a b c : Rat} (h : a ≤ c - b) : a + b ≤ c := by
  have h1 := Rat.add_le_add_right (c := b).mpr h; rwa [r_sub_add_cancel] at h1

private theorem r_le_sub_of_add_le {a b c : Rat} (h : a + b ≤ c) : a ≤ c - b := by
  have h1 := r_sub_le h (Rat.le_refl (a := b))
  rwa [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at h1

private theorem r_two_eq : (2 : Rat) = 1 + 1 := by
  change ((2 : Nat) : Rat) = ((1 : Nat) : Rat) + ((1 : Nat) : Rat); rw [← Rat.natCast_add]

private theorem r_two_mul_le {a b : Rat} (ha : 0 < a) (h : a ≤ b) : a ≤ 2 * b := by
  have h2 : (2 : Rat) * b = b + b := by rw [r_two_eq, Rat.add_mul, Rat.one_mul]
  rw [h2]; exact Rat.le_trans h (r_le_add_of_nonneg_right (Rat.le_trans (Rat.le_of_lt ha) h))

/-! ## 1. Exact Dyadic Powers `2^e` Over `Rat` -/

@[expose] public def pow2Nat : Nat → Rat
  | 0 => 1
  | k + 1 => 2 * pow2Nat k

@[expose] public def pow2Z (e : Int) : Rat :=
  if 0 ≤ e then pow2Nat e.toNat else 1 / pow2Nat (-e).toNat

/-- IEEE-754 `binary64` unit roundoff `u = 2^-53`. -/
@[expose] public def u64 : Rat := pow2Z (-53)

/-- IEEE-754 `binary64` half-ULP subnormal floor `η = 2^-1075`. -/
@[expose] public def eta64 : Rat := pow2Z (-1075)

/-- IEEE-754 `binary64` smallest positive subnormal `2^-1074`. -/
@[expose] public def minSubnormal64 : Rat := pow2Z (-1074)

/-- IEEE-754 `binary64` smallest positive normal `2^-1022`. -/
@[expose] public def minNormal64 : Rat := pow2Z (-1022)

public section

theorem pow2Nat_pos : ∀ k : Nat, 0 < pow2Nat k
  | 0 => by unfold pow2Nat; decide
  | k + 1 => by
    unfold pow2Nat
    exact rat_mul_pos (by decide) (pow2Nat_pos k)

theorem pow2Nat_eq_natCast : ∀ k : Nat, pow2Nat k = ((2 ^ k : Nat) : Rat)
  | 0 => rfl
  | k + 1 => by
    change 2 * pow2Nat k = ((2 ^ (k + 1) : Nat) : Rat)
    rw [pow2Nat_eq_natCast k, Nat.pow_succ, Rat.natCast_mul, Rat.mul_comm]; rfl

theorem pow2Nat_add (a b : Nat) : pow2Nat (a + b) = pow2Nat a * pow2Nat b := by
  induction a with
  | zero => simp [pow2Nat]
  | succ a ih =>
    rw [Nat.add_right_comm]
    change 2 * pow2Nat (a + b) = (2 * pow2Nat a) * pow2Nat b
    rw [ih, Rat.mul_assoc]

theorem pow2Nat_le_of_le {a b : Nat} (h : a ≤ b) : pow2Nat a ≤ pow2Nat b := by
  induction h with
  | refl => exact Rat.le_refl
  | @step m _ ih =>
    change pow2Nat a ≤ 2 * pow2Nat m
    exact r_two_mul_le (pow2Nat_pos a) ih

theorem pow2Z_pos (e : Int) : 0 < pow2Z e := by
  unfold pow2Z
  split
  · exact pow2Nat_pos _
  · exact rat_div_pos (by decide) (pow2Nat_pos _)

theorem pow2Z_ofNat (n : Nat) : pow2Z (n : Int) = pow2Nat n := by
  unfold pow2Z; simp

theorem pow2Z_zero : pow2Z 0 = 1 := rfl

theorem pow2Z_neg_one : pow2Z (-1) = (1 : Rat) / 2 := by
  change 1 / pow2Nat 1 = (1 : Rat) / 2
  have h1 : pow2Nat 1 = 2 := by
    change 2 * (1 : Rat) = 2; exact Rat.mul_one 2
  rw [h1]

theorem pow2Z_neg (e : Int) : pow2Z (-e) = 1 / pow2Z e := by
  unfold pow2Z
  by_cases h0 : e = 0
  · subst h0
    change pow2Nat 0 = 1 / pow2Nat 0
    unfold pow2Nat; rw [Rat.div_def, Rat.mul_inv_cancel 1 (by decide)]
  · by_cases hp : 0 ≤ e
    · have hpos : 0 < e := Int.not_le.mp fun h => h0 (Int.le_antisymm h hp)
      have hnp : ¬(0 ≤ -e) := fun h => Int.not_lt.mpr (Int.neg_nonneg.mp h) hpos
      have heq : (-(-e)).toNat = e.toNat := by rw [Int.neg_neg]
      simp only [hnp, hp, ↓reduceIte, heq]
    · have hnp : 0 ≤ -e := Int.neg_nonneg.mpr (Int.le_of_lt (Int.not_le.mp hp))
      simp only [hnp, hp, ↓reduceIte]
      exact (r_one_div_one_div (r_ne_of_gt (pow2Nat_pos (-e).toNat))).symm

theorem pow2Z_add_one (e : Int) : pow2Z (e + 1) = 2 * pow2Z e := by
  unfold pow2Z
  by_cases hp : 0 ≤ e
  · have hp1 : 0 ≤ e + 1 := Int.add_nonneg hp (by decide)
    have hto : (e + 1).toNat = e.toNat + 1 := by
      rw [Int.toNat_add hp (by decide)]; rfl
    simp only [hp, hp1, ↓reduceIte, hto]
    rfl
  · by_cases hm1 : e = -1
    · subst hm1
      have h0 : (0 : Int) ≤ -1 + 1 := by decide
      have h1 : ¬((0 : Int) ≤ -1) := by decide
      simp only [h0, h1, ↓reduceIte]
      change pow2Nat 0 = 2 * (1 / pow2Nat 1)
      have hp0 : pow2Nat 0 = 1 := rfl
      have hp1 : pow2Nat 1 = 2 := by unfold pow2Nat; exact Rat.mul_one 2
      rw [hp0, hp1, Rat.div_def, Rat.one_mul, Rat.mul_inv_cancel 2 (by decide)]
    · have hlt0 : e < 0 := Int.not_le.mp hp
      have hle_m1 : e ≤ -1 := Int.le_sub_one_of_lt hlt0
      have hlt_m1 : e < -1 := Int.not_le.mp fun h => hm1 (Int.le_antisymm hle_m1 h)
      have hp1 : ¬(0 ≤ e + 1) := fun h => Int.not_lt.mpr h (by
        have := Int.add_lt_add_right hlt_m1 1; simpa using this)
      have hneg1_nn : 0 ≤ -(e + 1) := Int.neg_nonneg.mpr (Int.le_of_lt (Int.not_le.mp hp1))
      have hto : (-e).toNat = (-(e + 1)).toNat + 1 := by
        have heq : -e = -(e + 1) + 1 := by
          rw [Int.neg_add, Int.add_assoc, Int.add_left_neg, Int.add_zero]
        rw [heq, Int.toNat_add hneg1_nn (by decide)]; rfl
      simp only [hp, hp1, ↓reduceIte, hto]
      change 1 / pow2Nat (-(e + 1)).toNat = 2 * (1 / (2 * pow2Nat (-(e + 1)).toNat))
      exact (r_mul_one_div_two _).symm

theorem pow2Z_add (a b : Int) : pow2Z (a + b) = pow2Z a * pow2Z b := by
  have haddNat : ∀ (k : Nat) (x : Int), pow2Z (x + (k : Int)) = pow2Z x * pow2Z (k : Int) := by
    intro k
    induction k with
    | zero =>
      intro x
      simp only [Int.ofNat_zero, Int.add_zero, pow2Z_zero, Rat.mul_one]
    | succ k ih =>
      intro x
      have hstep : x + ((k + 1 : Nat) : Int) = (x + (k : Int)) + 1 := by
        rw [Int.natCast_add, Int.add_assoc]; rfl
      have hk1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := rfl
      rw [hstep, pow2Z_add_one, ih x, hk1, pow2Z_add_one]; ac_rfl
  by_cases hb : 0 ≤ b
  · have hnat : b = (b.toNat : Int) := (Int.toNat_of_nonneg hb).symm
    rw [hnat]; exact haddNat b.toNat a
  · have hnb : 0 ≤ -b := Int.neg_nonneg.mpr (Int.le_of_lt (Int.not_le.mp hb))
    have hk : b = -((-b).toNat : Int) := by
      rw [Int.toNat_of_nonneg hnb, Int.neg_neg]
    let k := (-b).toNat
    have hfwd : pow2Z (a + -(k : Int)) * pow2Z (k : Int) = pow2Z a := by
      rw [← haddNat k (a + -(k : Int)), Int.add_assoc, Int.add_left_neg, Int.add_zero]
    rw [hk, pow2Z_neg (k : Int)]
    have hne : pow2Z (k : Int) ≠ 0 := r_ne_of_gt (pow2Z_pos (k : Int))
    have hdiv := congrArg (· / pow2Z (k : Int)) hfwd
    rw [r_mul_div_cancel hne] at hdiv
    rw [hdiv, Rat.div_def, Rat.div_def, Rat.one_mul]

theorem pow2Z_le_of_le {a b : Int} (h : a ≤ b) : pow2Z a ≤ pow2Z b := by
  have hd : 0 ≤ b - a := Int.sub_nonneg.mpr h
  have heq : b = a + (b - a) := by rw [Int.add_comm, Int.sub_add_cancel]
  rw [heq, pow2Z_add]
  have h1 : (1 : Rat) ≤ pow2Z (b - a) := by
    unfold pow2Z; simp only [hd, ↓reduceIte]
    exact pow2Nat_le_of_le (Nat.zero_le _)
  have hm := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt (pow2Z_pos a))
  rwa [Rat.mul_one] at hm

theorem u64_pos : 0 < u64 := pow2Z_pos (-53)
theorem eta64_pos : 0 < eta64 := pow2Z_pos (-1075)
theorem two_mul_eta64 : 2 * eta64 = minSubnormal64 := by
  unfold eta64 minSubnormal64
  rw [← pow2Z_add_one]; rfl

/-! ## 2. Exact Decoding of `Float.Model.UnpackedFloat` and `BitVec 64` to `Rat` -/

@[expose] public def signRat : UnpackedFloat.Sign → Rat
  | .positive => 1
  | .negative => -1

@[expose] public def unpackedToRat? : UnpackedFloat → Option Rat
  | .zero _ => some 0
  | .finite s m e _ => some (signRat s * (m : Rat) * pow2Z e)
  | .infinity _ => none
  | .notANumber => none

/-- Exact `BitVec 64` finiteness check (`expBits < 0x7FF`). -/
@[expose] public def f64IsFinite (b : BitVec 64) : Bool :=
  ((b >>> 52) &&& 0x7FF#64) < 0x7FF#64

/-- Exact `BitVec 64` → `Option Rat` decoding via `Float.Model.Format.binary64`. -/
@[expose] public def f64ToRat? (b : BitVec 64) : Option Rat :=
  unpackedToRat? (unpackFloat .d b)

/-- Bit-level signed magnitude fields of `b : BitVec 64`. -/
@[expose] public def f64Sign (b : BitVec 64) : Bool := b.getLsbD 63
@[expose] public def f64Exp (b : BitVec 64) : Nat := ((b >>> 52) &&& 0x7FF#64).toNat
@[expose] public def f64Mant (b : BitVec 64) : Nat := (b &&& 0x000FFFFFFFFFFFFF#64).toNat

/-- Direct closed-form rational magnitude of a finite `BitVec 64`. -/
@[expose] public def f64MagRat (b : BitVec 64) : Rat :=
  let e := f64Exp b
  let m := f64Mant b
  if e == 0 then (m : Rat) * pow2Z (-1074)
  else ((2 ^ 52 + m : Nat) : Rat) * pow2Z ((e : Int) - 1075)

/-- Direct closed-form rational value of a finite `BitVec 64`. -/
@[expose] public def f64ValRat (b : BitVec 64) : Rat :=
  if f64Sign b then -f64MagRat b else f64MagRat b

/-- Exact ULP spacing above a non-negative finite `BitVec 64`. -/
@[expose] public def f64UlpRat (b : BitVec 64) : Rat :=
  let e := f64Exp b
  if e == 0 then pow2Z (-1074)
  else pow2Z ((e : Int) - 1075)

/-- Exact zero-MXCSR outward `nextUp` on `BitVec 64` (bit `+1` for `≥ 0`, `-1` for `< 0`,
matching `iv64.h`). NaN stays NaN; `+Inf` stays `+Inf`; `-0.0` maps to `+minSubnormal`. -/
@[expose] public def f64NextUp (b : BitVec 64) : BitVec 64 :=
  let absBits := b &&& 0x7FFFFFFFFFFFFFFF#64
  if 0x7FF0000000000000#64 < absBits then b                -- NaN
  else if b == 0x7FF0000000000000#64 then b                -- +Inf
  else if absBits == 0#64 then 1#64                        -- ±0.0 -> +2^-1074
  else if f64Sign b then b - 1#64                          -- negative -> toward 0
  else b + 1#64                                            -- positive -> away from 0

/-- Exact zero-MXCSR outward `nextDn` on `BitVec 64` (`-nextUp(-b)`). -/
@[expose] public def f64NextDn (b : BitVec 64) : BitVec 64 :=
  (f64NextUp (b ^^^ 0x8000000000000000#64)) ^^^ 0x8000000000000000#64

theorem f64IsFinite_iff_exp_lt (b : BitVec 64) : f64IsFinite b = true ↔ f64Exp b < 2047 := by
  unfold f64IsFinite f64Exp; simp only [decide_eq_true_eq, BitVec.lt_def]
  have h2047 : (0x7FF#64 : BitVec 64).toNat = 2047 := rfl; rw [h2047]

theorem f64MagRat_nonneg (b : BitVec 64) : 0 ≤ f64MagRat b := by
  unfold f64MagRat; dsimp only
  split
  · exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (pow2Z_pos _))
  · exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (pow2Z_pos _))

theorem f64ValRat_abs (b : BitVec 64) : (f64ValRat b).abs = f64MagRat b := by
  unfold f64ValRat
  have hnn := f64MagRat_nonneg b
  split
  · rw [rat_abs_neg, rat_abs_eq]; simp [hnn]
  · rw [rat_abs_eq]; simp [hnn]

theorem f64ValRat_neg (b : BitVec 64) :
    f64ValRat (b ^^^ 0x8000000000000000#64) = -f64ValRat b := by
  have hsign : f64Sign (b ^^^ 0x8000000000000000#64) = !f64Sign b := by
    unfold f64Sign; simp
  have hexp : f64Exp (b ^^^ 0x8000000000000000#64) = f64Exp b := by
    unfold f64Exp; congr 1
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h11 : i < 11
    · have h0 : (0x8000000000000000#64 : BitVec 64).getLsbD (52 + i) = false := by
        have hlt : 52 + i < 63 := Nat.add_lt_add_left h11 52
        have heq : (0x8000000000000000 : Nat) = 2 ^ 63 := by decide
        rw [BitVec.getLsbD_ofNat, heq, Nat.testBit_two_pow]
        simp [Nat.ne_of_gt hlt]
      simp [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor, h0]
    · have h0 : (0x7FF#64 : BitVec 64).getLsbD i = false := by
        have : (0x7FF : Nat) < 2 ^ 11 := by decide
        exact Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt h11)))
      simp [BitVec.getLsbD_and, h0]
  have hmant : f64Mant (b ^^^ 0x8000000000000000#64) = f64Mant b := by
    unfold f64Mant; congr 1
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h52 : i < 52
    · have h0 : (0x8000000000000000#64 : BitVec 64).getLsbD i = false := by
        have hlt : i < 63 := Nat.lt_trans h52 (by decide)
        have heq : (0x8000000000000000 : Nat) = 2 ^ 63 := by decide
        rw [BitVec.getLsbD_ofNat, heq, Nat.testBit_two_pow]
        simp [Nat.ne_of_gt hlt]
      simp [BitVec.getLsbD_and, BitVec.getLsbD_xor, h0]
    · have h0 : (0x000FFFFFFFFFFFFF#64 : BitVec 64).getLsbD i = false := by
        have : (0x000FFFFFFFFFFFFF : Nat) < 2 ^ 52 := by decide
        exact Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt h52)))
      simp [BitVec.getLsbD_and, h0]
  unfold f64ValRat f64MagRat
  rw [hsign, hexp, hmant]
  cases f64Sign b
  · rfl
  · exact (Rat.neg_neg _).symm

theorem f64UlpRat_pos (b : BitVec 64) : 0 < f64UlpRat b := by
  unfold f64UlpRat; dsimp only; split <;> exact pow2Z_pos _

/-- Exact all-range mixed half-ULP bound: for EVERY finite `b : BitVec 64`,
`½ ulp(b) ≤ u64 * |val(b)| + eta64` (including zero and all subnormals). -/
theorem half_ulp_le_mixed (b : BitVec 64) :
    f64UlpRat b / 2 ≤ u64 * (f64ValRat b).abs + eta64 := by
  rw [f64ValRat_abs]
  unfold f64UlpRat f64MagRat u64 eta64
  by_cases he : f64Exp b == 0
  · simp only [he, ↓reduceIte]
    have hhalf : pow2Z (-1074) / 2 = pow2Z (-1075) := by
      have h1 : pow2Z (-1074) = 2 * pow2Z (-1075) := by rw [← pow2Z_add_one]; rfl
      rw [h1, Rat.mul_comm, r_mul_div_cancel (by decide)]
    rw [hhalf]
    have hnn : 0 ≤ pow2Z (-53) * ((f64Mant b : Rat) * pow2Z (-1074)) :=
      Rat.mul_nonneg (Rat.le_of_lt (pow2Z_pos _))
        (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (pow2Z_pos _)))
    exact r_le_add_of_nonneg_left hnn
  · simp only [he, Bool.false_eq_true, ↓reduceIte]
    have hpow52 : pow2Nat 52 ≤ ((2 ^ 52 + f64Mant b : Nat) : Rat) := by
      rw [pow2Nat_eq_natCast 52]
      exact (Rat.natCast_le_natCast).mpr (Nat.le_add_right _ _)
    have hhalf : pow2Z ((f64Exp b : Int) - 1075) / 2 =
        pow2Z (-53) * (pow2Nat 52 * pow2Z ((f64Exp b : Int) - 1075)) := by
      rw [← pow2Z_ofNat 52]
      have h1 : pow2Z (-53) * pow2Z ((52 : Nat) : Int) = pow2Z (-1) := by
        rw [← pow2Z_add]; rfl
      rw [← Rat.mul_assoc, h1, pow2Z_neg_one, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
    rw [hhalf]
    have hmul := Rat.mul_le_mul_of_nonneg_right hpow52
      (Rat.le_of_lt (pow2Z_pos ((f64Exp b : Int) - 1075)))
    have hmul2 := Rat.mul_le_mul_of_nonneg_left hmul (Rat.le_of_lt (pow2Z_pos (-53)))
    exact Rat.le_trans hmul2 (r_le_add_of_nonneg_right (Rat.le_of_lt (pow2Z_pos (-1075))))

/-! ## 3. Universal Zero-MXCSR Outward-Rounding Bracketing Theorem -/

/-- Abstract RN-nearest predicate on finite `binary64` words: `z` is a nearest finite `binary64`
to exact rational `x`. Every IEEE-754 RN-even operation whose output is finite satisfies this. -/
@[expose] public def IsNearestF64 (x : Rat) (z : BitVec 64) : Prop :=
  f64IsFinite z = true ∧
  ∀ w : BitVec 64, f64IsFinite w = true → (f64ValRat z - x).abs ≤ (f64ValRat w - x).abs

/-- **Universal Zero-MXCSR Outward-Rounding Soundness Theorem (`<= std3`):**
For ANY exact rational `x` and ANY finite nearest `binary64` `z` (`IsNearestF64 x z`), if
`lo` and `hi` are finite `binary64` neighbors strictly bracketing `z` (`lo < z < hi`), then
`f64ValRat lo ≤ x ∧ x ≤ f64ValRat hi`!
Applies immediately to `lo = f64NextDn z` and `hi = f64NextUp z` on EVERY finite `binary64`
(zero, subnormals, normals, powers of two, positive and negative) with ZERO MXCSR mode switches. -/
public theorem nearest_bracketed_by_neighbors {x : Rat} {z lo hi : BitVec 64}
    (hnear : IsNearestF64 x z)
    (hloFin : f64IsFinite lo = true) (hloLt : f64ValRat lo < f64ValRat z)
    (hhiFin : f64IsFinite hi = true) (hhiGt : f64ValRat z < f64ValRat hi) :
    f64ValRat lo ≤ x ∧ x ≤ f64ValRat hi := by
  constructor
  · by_cases h : f64ValRat lo ≤ x
    · exact h
    · exfalso
      have hxlo : x < f64ValRat lo := Rat.not_le.mp h
      have hmin := hnear.2 lo hloFin
      have h1 : (f64ValRat lo - x).abs = f64ValRat lo - x := by
        rw [rat_abs_eq, ite_eq_left (r_sub_nonneg (Rat.le_of_lt hxlo))]
      have h2 : (f64ValRat z - x).abs = f64ValRat z - x := by
        rw [rat_abs_eq, ite_eq_left (r_sub_nonneg (Rat.le_of_lt (r_lt_trans hxlo hloLt)))]
      rw [h1, h2] at hmin
      have hle : f64ValRat z ≤ f64ValRat lo := by
        have := Rat.add_le_add_right (c := x).mpr hmin
        rwa [r_sub_add_cancel, r_sub_add_cancel] at this
      exact Rat.not_le.mpr hloLt hle
  · by_cases h : x ≤ f64ValRat hi
    · exact h
    · exfalso
      have hhi_x : f64ValRat hi < x := Rat.not_le.mp h
      have hmin := hnear.2 hi hhiFin
      have h1 : (f64ValRat hi - x).abs = x - f64ValRat hi := by
        rw [rat_abs_eq, ite_eq_right (fun hnn => Rat.not_le.mpr hhi_x (r_le_of_sub_nonneg hnn)),
          r_neg_sub]
      have h2 : (f64ValRat z - x).abs = x - f64ValRat z := by
        have hzx : f64ValRat z < x := r_lt_trans hhiGt hhi_x
        rw [rat_abs_eq, ite_eq_right (fun hnn => Rat.not_le.mpr hzx (r_le_of_sub_nonneg hnn)),
          r_neg_sub]
      rw [h1, h2] at hmin
      have hle : f64ValRat hi ≤ f64ValRat z := by
        have h3 := Rat.neg_le_neg (Rat.add_le_add_left (c := -x).mpr hmin)
        simp only [Rat.sub_eq_add_neg, ← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add,
          Rat.neg_neg] at h3
        exact h3
      exact Rat.not_le.mpr hhiGt hle

/-! ## 4. Higham Subnormal-Safe Deterministic Dot-Product Enclosure (`<= std3`) -/

/-- Exact Higham factor `γ_m(u) = m*u / (1 - m*u)`. -/
@[expose] public def highamGamma (u : Rat) (m : Nat) : Rat :=
  ((m : Rat) * u) / (1 - (m : Rat) * u)

/-- Exact Bernoulli/Higham bound: for `0 ≤ u` and `m * u < 1`,
`(1 + u)^m - 1 ≤ γ_m(u) = m * u / (1 - m * u)`. -/
public theorem one_add_pow_sub_one_le_gamma {u : Rat} (hu : 0 ≤ u) :
    ∀ m : Nat, (m : Rat) * u < 1 →
      ratPow (1 + u) m - 1 ≤ highamGamma u m := by
  intro m hmu
  unfold highamGamma
  have hden : 0 < 1 - (m : Rat) * u := r_sub_pos hmu
  rw [rat_le_div_iff hden]
  have hmain : ∀ k : Nat, (k : Rat) * u < 1 →
      ratPow (1 + u) k * (1 - (k : Rat) * u) ≤ 1 := by
    intro k hk
    induction k with
    | zero =>
      rw [ratPow_zero]
      change (1 : Rat) * (1 - (0 : Rat) * u) ≤ 1
      rw [Rat.zero_mul, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero, Rat.mul_one]
      exact Rat.le_refl
    | succ k ih =>
      have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by simp [Rat.natCast_add]
      rw [hcast] at hk ⊢
      have hk' : (k : Rat) * u < 1 :=
        r_lt_of_le_of_lt (Rat.mul_le_mul_of_nonneg_right
          (r_le_add_of_nonneg_right (by decide : (0 : Rat) ≤ 1)) hu) hk
      have ihk := ih hk'
      rw [ratPow_succ]
      have hnn : 0 ≤ ratPow (1 + u) k :=
        ratPow_nonneg (r_add_nn (by decide) hu) k
      have hfactor : (1 + u) * (1 - ((k : Rat) + 1) * u) ≤ 1 - (k : Rat) * u := by
        have hsq : 0 ≤ ((k : Rat) + 1) * ratSq u :=
          Rat.mul_nonneg (r_add_nn Rat.natCast_nonneg (by decide)) (ratSq_nonneg u)
        have hsum : (1 + u) * (1 - ((k : Rat) + 1) * u) + ((k : Rat) + 1) * ratSq u =
            1 - (k : Rat) * u := by
          unfold ratSq
          rw [Rat.add_mul 1 u, Rat.one_mul, r_mul_sub, Rat.mul_one, Rat.sub_eq_add_neg,
            Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_mul (k : Rat) 1 u, Rat.one_mul,
            Rat.neg_add]
          have h1 : u * (((k : Rat) * u + u)) = ((k : Rat) + 1) * (u * u) := by
            rw [Rat.add_mul, Rat.one_mul, Rat.mul_add]; congr 1; ac_rfl
          rw [h1]
          calc 1 + (-((k : Rat) * u) + -u) + (u + -(((k : Rat) + 1) * (u * u))) +
                ((k : Rat) + 1) * (u * u)
              = 1 + -((k : Rat) * u) + (-u + u) +
                (-(((k : Rat) + 1) * (u * u)) + ((k : Rat) + 1) * (u * u)) := by ac_rfl
            _ = 1 + -((k : Rat) * u) := by
                rw [Rat.neg_add_cancel, Rat.neg_add_cancel, Rat.add_zero, Rat.add_zero]
        rw [← hsum]
        exact r_le_add_of_nonneg_right hsq
      have hm := Rat.mul_le_mul_of_nonneg_left hfactor hnn
      have hswap : (1 + u) * ratPow (1 + u) k * (1 - ((k : Rat) + 1) * u) =
          ratPow (1 + u) k * ((1 + u) * (1 - ((k : Rat) + 1) * u)) := by ac_rfl
      rw [hswap]
      exact Rat.le_trans hm ihk
  have h1 := hmain m hmu
  rw [r_sub_mul, Rat.one_mul]
  have h2 := r_sub_le h1 (Rat.le_refl (a := 1 - (m : Rat) * u))
  have h3 : (1 : Rat) - (1 - (m : Rat) * u) = (m : Rat) * u := by
    rw [Rat.sub_eq_add_neg, r_neg_sub, Rat.sub_eq_add_neg, ← Rat.add_assoc,
      Rat.add_comm 1 ((m : Rat) * u), Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
  rwa [h3] at h2

/-- Exact strict monotonicity of `f64MagRat` on unsigned 63-bit magnitude words
`< 0x7FF0000000000000`. -/
theorem f64MagRat_lt_of_absBits_lt {a b : BitVec 64}
    (ha : (a &&& 0x7FFFFFFFFFFFFFFF#64).toNat < (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat)
    (_hbFin : f64IsFinite b = true) :
    f64MagRat a < f64MagRat b := by
  have hbits : ∀ x : BitVec 64,
      (x &&& 0x7FFFFFFFFFFFFFFF#64).toNat = f64Exp x * 2 ^ 52 + f64Mant x := by
    intro x
    unfold f64Exp f64Mant
    have h1 : (x &&& 0x7FFFFFFFFFFFFFFF#64).toNat = x.toNat % 2 ^ 63 := by
      have hm : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 63 - 1 := by decide
      rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
    have h2 : (x &&& 0x000FFFFFFFFFFFFF#64).toNat = x.toNat % 2 ^ 52 := by
      have hm : (0x000FFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 52 - 1 := by decide
      rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
    have h3 : ((x >>> 52) &&& 0x7FF#64).toNat = (x.toNat / 2 ^ 52) % 2 ^ 11 := by
      have hm : (0x7FF#64 : BitVec 64).toNat = 2 ^ 11 - 1 := by decide
      rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hm, Nat.and_two_pow_sub_one_eq_mod,
        Nat.shiftRight_eq_div_pow]
    rw [h1, h2, h3]
    have hpow : 2 ^ 63 = 2 ^ 52 * 2 ^ 11 := by decide
    have hdiv : (x.toNat % 2 ^ 63) / 2 ^ 52 = (x.toNat / 2 ^ 52) % 2 ^ 11 := by
      rw [hpow, Nat.mod_mul_right_div_self]
    have hmod : (x.toNat % 2 ^ 63) % 2 ^ 52 = x.toNat % 2 ^ 52 := by
      rw [hpow, Nat.mod_mul_right_mod]
    have hdm := Nat.div_add_mod (x.toNat % 2 ^ 63) (2 ^ 52)
    rw [hdiv, hmod, Nat.mul_comm] at hdm
    exact hdm.symm
  have hma_lt : f64Mant a < 2 ^ 52 := by
    unfold f64Mant
    have hm : (0x000FFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 52 - 1 := by decide
    rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  have hmb_lt : f64Mant b < 2 ^ 52 := by
    unfold f64Mant
    have hm : (0x000FFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 52 - 1 := by decide
    rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  rw [hbits a, hbits b] at ha
  have he_le : f64Exp a ≤ f64Exp b := by
    by_cases hle : f64Exp a ≤ f64Exp b
    · exact hle
    · exfalso
      have hgt : f64Exp b + 1 ≤ f64Exp a := Nat.lt_of_not_ge hle
      have h1 : f64Exp b * 2 ^ 52 + f64Mant b < (f64Exp b + 1) * 2 ^ 52 := by
        rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left hmb_lt _
      have h2 : (f64Exp b + 1) * 2 ^ 52 ≤ f64Exp a * 2 ^ 52 + f64Mant a :=
        Nat.le_trans (Nat.mul_le_mul_right _ hgt) (Nat.le_add_right _ _)
      exact Nat.not_lt.mpr (Nat.le_of_lt (Nat.lt_of_lt_of_le h1 h2)) ha
  unfold f64MagRat; dsimp only
  rcases Nat.eq_or_lt_of_le he_le with heq | hlt
  · have hmlt : f64Mant a < f64Mant b := by
      rw [heq] at ha; exact Nat.lt_of_add_lt_add_left ha
    rw [heq]
    by_cases hb0 : f64Exp b == 0
    · simp only [hb0, ↓reduceIte]
      have hcast : (f64Mant a : Rat) < (f64Mant b : Rat) := (Rat.natCast_lt_natCast).mpr hmlt
      have hm := rat_mul_pos (r_sub_pos hcast) (pow2Z_pos (-1074))
      rw [r_sub_mul] at hm; exact r_lt_of_sub_pos hm
    · simp only [hb0, Bool.false_eq_true, ↓reduceIte]
      have hcast : ((2 ^ 52 + f64Mant a : Nat) : Rat) < ((2 ^ 52 + f64Mant b : Nat) : Rat) :=
        (Rat.natCast_lt_natCast).mpr (Nat.add_lt_add_left hmlt _)
      have hm := rat_mul_pos (r_sub_pos hcast) (pow2Z_pos ((f64Exp b : Int) - 1075))
      rw [r_sub_mul] at hm; exact r_lt_of_sub_pos hm
  · have hbne : (f64Exp b == 0) = false := by
      simp only [beq_eq_false_iff_ne]
      exact Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt)
    simp only [hbne, Bool.false_eq_true, ↓reduceIte]
    by_cases ha0 : f64Exp a == 0
    · simp only [ha0, ↓reduceIte]
      have hlt52 : (f64Mant a : Rat) < ((2 ^ 52 : Nat) : Rat) :=
        (Rat.natCast_lt_natCast).mpr hma_lt
      have hle_b : ((2 ^ 52 : Nat) : Rat) ≤ ((2 ^ 52 + f64Mant b : Nat) : Rat) :=
        (Rat.natCast_le_natCast).mpr (Nat.le_add_right _ _)
      have hpow_le : pow2Z (-1074) ≤ pow2Z ((f64Exp b : Int) - 1075) := by
        apply pow2Z_le_of_le
        have h1 : (1 : Int) ≤ (f64Exp b : Int) :=
          Int.ofNat_le.mpr (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt))
        have := Int.sub_le_sub_right h1 1075
        exact this
      have h1 : (f64Mant a : Rat) * pow2Z (-1074) < ((2 ^ 52 : Nat) : Rat) * pow2Z (-1074) := by
        have hm := rat_mul_pos (r_sub_pos hlt52) (pow2Z_pos (-1074))
        rw [r_sub_mul] at hm; exact r_lt_of_sub_pos hm
      have h2 := Rat.mul_le_mul_of_nonneg_right hle_b (Rat.le_of_lt (pow2Z_pos (-1074)))
      have h3 := Rat.mul_le_mul_of_nonneg_left hpow_le
        ((Rat.natCast_le_natCast).mpr (Nat.zero_le _) :
          (0 : Rat) ≤ ((2 ^ 52 + f64Mant b : Nat) : Rat))
      exact r_lt_of_lt_of_le h1 (Rat.le_trans h2 h3)
    · simp only [ha0, Bool.false_eq_true, ↓reduceIte]
      have hlt53 : ((2 ^ 52 + f64Mant a : Nat) : Rat) < ((2 ^ 53 : Nat) : Rat) :=
        (Rat.natCast_lt_natCast).mpr (by
          have : 2 ^ 53 = 2 ^ 52 + 2 ^ 52 := by decide
          rw [this]; exact Nat.add_lt_add_left hma_lt _)
      have h53_eq : ((2 ^ 53 : Nat) : Rat) = 2 * ((2 ^ 52 : Nat) : Rat) := by
        have : 2 ^ 53 = 2 * 2 ^ 52 := by decide
        rw [this, Rat.natCast_mul]; rfl
      have h1 : ((2 ^ 52 + f64Mant a : Nat) : Rat) * pow2Z ((f64Exp a : Int) - 1075) <
          ((2 ^ 52 : Nat) : Rat) * pow2Z (((f64Exp a : Int) - 1075) + 1) := by
        rw [pow2Z_add_one]
        have hm := rat_mul_pos (r_sub_pos hlt53) (pow2Z_pos ((f64Exp a : Int) - 1075))
        rw [h53_eq, r_sub_mul] at hm
        have hre : 2 * ((2 ^ 52 : Nat) : Rat) * pow2Z ((f64Exp a : Int) - 1075) =
            ((2 ^ 52 : Nat) : Rat) * (2 * pow2Z ((f64Exp a : Int) - 1075)) := by ac_rfl
        rw [hre] at hm; exact r_lt_of_sub_pos hm
      have hpow_le : pow2Z (((f64Exp a : Int) - 1075) + 1) ≤ pow2Z ((f64Exp b : Int) - 1075) := by
        apply pow2Z_le_of_le
        have h1 : (f64Exp a : Int) + 1 ≤ (f64Exp b : Int) := Int.ofNat_le.mpr hlt
        have h2 := Int.sub_le_sub_right h1 1075
        rwa [Int.sub_eq_add_neg, Int.add_right_comm, ← Int.sub_eq_add_neg] at h2
      have hle_b : ((2 ^ 52 : Nat) : Rat) ≤ ((2 ^ 52 + f64Mant b : Nat) : Rat) :=
        (Rat.natCast_le_natCast).mpr (Nat.le_add_right _ _)
      have h2 := Rat.mul_le_mul_of_nonneg_right hle_b
        (Rat.le_of_lt (pow2Z_pos (((f64Exp a : Int) - 1075) + 1)))
      have h3 := Rat.mul_le_mul_of_nonneg_left hpow_le
        ((Rat.natCast_le_natCast).mpr (Nat.zero_le _) :
          (0 : Rat) ≤ ((2 ^ 52 + f64Mant b : Nat) : Rat))
      exact r_lt_of_lt_of_le h1 (Rat.le_trans h2 h3)

/-- Exact bit-level strict inequality for `f64NextUp`: whenever both `b` and `f64NextUp b` are
finite, `f64ValRat b < f64ValRat (f64NextUp b)`. -/
public theorem f64ValRat_lt_nextUp {b : BitVec 64}
    (hbFin : f64IsFinite b = true) (hnextFin : f64IsFinite (f64NextUp b) = true) :
    f64ValRat b < f64ValRat (f64NextUp b) := by
  have hnotNan : ¬(0x7FF0000000000000#64 < (b &&& 0x7FFFFFFFFFFFFFFF#64)) := by
    unfold f64IsFinite at hbFin
    simp only [decide_eq_true_eq] at hbFin
    intro hlt
    have hv1 : ((b >>> 52) &&& 0x7FF#64).toNat < 0x7FF := hbFin
    have hv2 : 0x7FF0000000000000 < (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat := hlt
    have hm1 : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 63 - 1 := by decide
    have hm2 : (0x7FF#64 : BitVec 64).toNat = 2 ^ 11 - 1 := by decide
    rw [BitVec.toNat_and, hm1, Nat.and_two_pow_sub_one_eq_mod] at hv2
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hm2, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow] at hv1
    have hpow : 2 ^ 63 = 2 ^ 52 * 2 ^ 11 := by decide
    have hdiv : (b.toNat % 2 ^ 63) / 2 ^ 52 = (b.toNat / 2 ^ 52) % 2 ^ 11 := by
      rw [hpow, Nat.mod_mul_right_div_self]
    have hge : 0x7FF ≤ (b.toNat % 2 ^ 63) / 2 ^ 52 :=
      (Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 52)).mpr (Nat.le_of_lt hv2)
    rw [hdiv] at hge
    exact Nat.not_lt.mpr hge hv1
  have hnotInf : (b == 0x7FF0000000000000#64) = false := by
    simp only [beq_eq_false_iff_ne]; intro heq; subst heq; simp [f64IsFinite] at hbFin
  unfold f64NextUp
  simp only [hnotNan, hnotInf, Bool.false_eq_true, ↓reduceIte]
  by_cases hz : (b &&& 0x7FFFFFFFFFFFFFFF#64) == 0#64
  · simp only [hz, ↓reduceIte]
    have hmag0 : f64MagRat b = 0 := by
      have habs0 : (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat = 0 := by
        have := eq_of_beq hz; rw [this]; rfl
      have hm1 : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 63 - 1 := by decide
      rw [BitVec.toNat_and, hm1, Nat.and_two_pow_sub_one_eq_mod] at habs0
      have he0 : f64Exp b = 0 := by
        unfold f64Exp
        have hm2 : (0x7FF#64 : BitVec 64).toNat = 2 ^ 11 - 1 := by decide
        rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hm2, Nat.and_two_pow_sub_one_eq_mod,
          Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ 63 = 2 ^ 52 * 2 ^ 11 := by decide
        have hdiv : (b.toNat % 2 ^ 63) / 2 ^ 52 = (b.toNat / 2 ^ 52) % 2 ^ 11 := by
          rw [hpow, Nat.mod_mul_right_div_self]
        rw [← hdiv, habs0]
      have hman0 : f64Mant b = 0 := by
        unfold f64Mant
        have hm2 : (0x000FFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 52 - 1 := by decide
        rw [BitVec.toNat_and, hm2, Nat.and_two_pow_sub_one_eq_mod]
        have hpow : 2 ^ 63 = 2 ^ 52 * 2 ^ 11 := by decide
        have hmod : (b.toNat % 2 ^ 63) % 2 ^ 52 = b.toNat % 2 ^ 52 := by
          rw [hpow, Nat.mod_mul_right_mod]
        rw [← hmod, habs0]
      unfold f64MagRat; rw [he0, hman0]; simp
    have hb0 : f64ValRat b = 0 := by
      unfold f64ValRat; rw [hmag0]; split
      · exact Rat.neg_zero
      · rfl
    have h1 : f64ValRat 1#64 = pow2Z (-1074) := by
      unfold f64ValRat f64Sign f64MagRat f64Exp f64Mant; simp
    rw [hb0, h1]; exact pow2Z_pos (-1074)
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    have habsPos : 0 < (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat := by
      by_cases h0 : (b &&& 0x7FFFFFFFFFFFFFFF#64) = 0#64
      · exact absurd (beq_iff_eq.mpr h0) hz
      · have hne : (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat ≠ 0 := fun ht =>
          h0 (BitVec.eq_of_toNat_eq ht)
        exact Nat.pos_of_ne_zero hne
    have hm1 : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 63 - 1 := by decide
    have habsMod : ∀ x : BitVec 64, (x &&& 0x7FFFFFFFFFFFFFFF#64).toNat = x.toNat % 2 ^ 63 := by
      intro x; rw [BitVec.toNat_and, hm1, Nat.and_two_pow_sub_one_eq_mod]
    have hsign_iff : ∀ x : BitVec 64, f64Sign x = true ↔ 2 ^ 63 ≤ x.toNat := by
      intro x; unfold f64Sign
      rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hdiv_lt : x.toNat / 2 ^ 63 < 2 :=
        (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 63)).mpr x.isLt
      have hmod : x.toNat / 2 ^ 63 = 0 ∨ x.toNat / 2 ^ 63 = 1 :=
        Nat.lt_succ_iff.mp hdiv_lt |> Nat.le_one_iff_eq_zero_or_eq_one.mp
      rcases hmod with h0 | h1
      · rw [h0]; simp
        exact (Nat.div_eq_zero_iff_lt (by decide : 0 < 2 ^ 63)).mp h0
      · rw [h1]; simp
        have h1le : 1 ≤ x.toNat / 2 ^ 63 := h1 ▸ Nat.le_refl 1
        have hmul := (Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 63)).mp h1le
        rwa [Nat.one_mul] at hmul
    by_cases hs : f64Sign b = true
    · simp only [hs, ↓reduceIte]
      have hbge : 2 ^ 63 ≤ b.toNat := (hsign_iff b).mp hs
      have hlt64 : b.toNat < 2 ^ 64 := b.isLt
      have hbPos : 1 ≤ b.toNat := Nat.le_trans (by decide) hbge
      have hpred : (b - 1#64).toNat = b.toNat - 1 := by
        have hle : (1#64 : BitVec 64) ≤ b := BitVec.le_def.mpr hbPos
        rw [BitVec.toNat_sub_of_le hle]; rfl
      have hbModEq : b.toNat % 2 ^ 63 = b.toNat - 2 ^ 63 := by
        have hlt2 : b.toNat - 2 ^ 63 < 2 ^ 63 := by
          have : b.toNat < 2 ^ 63 + 2 ^ 63 := hlt64
          exact Nat.sub_lt_left_of_lt_add hbge this
        rw [Nat.mod_eq_sub_mod hbge, Nat.mod_eq_of_lt hlt2]
      have hgt63 : 2 ^ 63 < b.toNat := by
        rw [habsMod b, hbModEq] at habsPos
        exact Nat.lt_of_sub_pos habsPos
      have hs' : f64Sign (b - 1#64) = true := by
        rw [hsign_iff, hpred]; exact Nat.le_sub_one_of_lt hgt63
      have habsLt : ((b - 1#64) &&& 0x7FFFFFFFFFFFFFFF#64).toNat <
          (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat := by
        rw [habsMod (b - 1#64), habsMod b, hpred, hbModEq]
        have hge' : 2 ^ 63 ≤ b.toNat - 1 := Nat.le_sub_one_of_lt hgt63
        have hlt' : b.toNat - 1 - 2 ^ 63 < 2 ^ 63 :=
          Nat.lt_of_le_of_lt (Nat.sub_le_sub_right (Nat.sub_le _ 1) _)
            (Nat.sub_lt_left_of_lt_add hbge hlt64)
        rw [Nat.mod_eq_sub_mod hge', Nat.mod_eq_of_lt hlt', Nat.sub_right_comm]
        exact Nat.sub_lt (Nat.sub_pos_of_lt hgt63) (by decide)
      have hmlt := f64MagRat_lt_of_absBits_lt habsLt hbFin
      unfold f64ValRat; simp only [hs, hs', ↓reduceIte]; exact r_neg_lt_neg hmlt
    · have hsf : f64Sign b = false := Bool.eq_false_iff.mpr hs
      simp only [hsf, Bool.false_eq_true, ↓reduceIte]
      have hblt : b.toNat < 2 ^ 63 := Nat.lt_of_not_ge fun hge => hs ((hsign_iff b).mpr hge)
      have hsucc : (b + 1#64).toNat = b.toNat + 1 := by
        have hlt64 : b.toNat + 1 < 2 ^ 64 :=
          Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hblt) (by decide)
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hlt64]
      have hnextFin' : f64IsFinite (b + 1#64) = true := by
        unfold f64NextUp at hnextFin
        simpa [hnotNan, hnotInf, hz, hsf] using hnextFin
      have hblt_inf : b.toNat + 1 < 0x7FF0000000000000 := by
        unfold f64IsFinite at hnextFin'
        simp only [decide_eq_true_eq] at hnextFin'
        have hv : ((b + 1#64) >>> 52 &&& 0x7FF#64).toNat < 0x7FF := hnextFin'
        have hm2 : (0x7FF#64 : BitVec 64).toNat = 2 ^ 11 - 1 := by decide
        rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hm2, Nat.and_two_pow_sub_one_eq_mod,
          Nat.shiftRight_eq_div_pow, hsucc] at hv
        have hb_fin : b.toNat < 0x7FF0000000000000 := by
          unfold f64IsFinite at hbFin
          simp only [decide_eq_true_eq] at hbFin
          have hb1 : (b >>> 52 &&& 0x7FF#64).toNat < 0x7FF := hbFin
          rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hm2, Nat.and_two_pow_sub_one_eq_mod,
            Nat.shiftRight_eq_div_pow] at hb1
          have hdiv_lt : b.toNat / 2 ^ 52 < 2 ^ 11 :=
            (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 52)).mpr hblt
          rw [Nat.mod_eq_of_lt hdiv_lt] at hb1
          exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 52)).mp hb1
        have hlt2048 : (b.toNat + 1) / 2 ^ 52 < 2 ^ 11 :=
          (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 52)).mpr
            (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hb_fin) (by decide))
        rw [Nat.mod_eq_of_lt hlt2048] at hv
        exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 52)).mp hv
      have hs' : f64Sign (b + 1#64) = false := by
        by_cases hst : f64Sign (b + 1#64) = true
        · have hge := (hsign_iff (b + 1#64)).mp hst
          rw [hsucc] at hge
          exact absurd (Nat.lt_trans hblt_inf (by decide)) (Nat.not_lt.mpr hge)
        · exact Bool.eq_false_iff.mpr hst
      have habsLt : (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat <
          ((b + 1#64) &&& 0x7FFFFFFFFFFFFFFF#64).toNat := by
        rw [habsMod b, habsMod (b + 1#64), hsucc,
          Nat.mod_eq_of_lt hblt, Nat.mod_eq_of_lt (Nat.lt_trans hblt_inf (by decide))]
        exact Nat.lt_succ_self _
      have hmlt := f64MagRat_lt_of_absBits_lt habsLt hnextFin'
      unfold f64ValRat; simp only [hsf, hs', Bool.false_eq_true, ↓reduceIte]; exact hmlt

/-- Exact bit-level strict inequality for `f64NextDn`: whenever both `b` and `f64NextDn b` are
finite, `f64ValRat (f64NextDn b) < f64ValRat b`. -/
public theorem f64NextDn_lt_valRat {b : BitVec 64}
    (hbFin : f64IsFinite b = true) (hprevFin : f64IsFinite (f64NextDn b) = true) :
    f64ValRat (f64NextDn b) < f64ValRat b := by
  have hfinNeg : ∀ x : BitVec 64, f64IsFinite (x ^^^ 0x8000000000000000#64) = f64IsFinite x := by
    intro x; unfold f64IsFinite
    have hbit : ((x ^^^ 0x8000000000000000#64) >>> 52 &&& 0x7FF#64) = (x >>> 52 &&& 0x7FF#64) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases h11 : i < 11
      · have h0 : (0x8000000000000000#64 : BitVec 64).getLsbD (52 + i) = false := by
          have hlt : 52 + i < 63 := Nat.add_lt_add_left h11 52
          have heq : (0x8000000000000000 : Nat) = 2 ^ 63 := by decide
          rw [BitVec.getLsbD_ofNat, heq, Nat.testBit_two_pow]
          simp [Nat.ne_of_gt hlt]
        simp [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor, h0]
      · have h0 : (0x7FF#64 : BitVec 64).getLsbD i = false := by
          have : (0x7FF : Nat) < 2 ^ 11 := by decide
          exact Nat.testBit_lt_two_pow
            (Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt h11)))
        simp [BitVec.getLsbD_and, h0]
    rw [hbit]
  have hnbFin : f64IsFinite (b ^^^ 0x8000000000000000#64) = true := by rw [hfinNeg]; exact hbFin
  have hnuFin : f64IsFinite (f64NextUp (b ^^^ 0x8000000000000000#64)) = true := by
    unfold f64NextDn at hprevFin; rwa [hfinNeg] at hprevFin
  have hlt := f64ValRat_lt_nextUp hnbFin hnuFin
  unfold f64NextDn
  rw [f64ValRat_neg] at hlt
  rw [f64ValRat_neg]
  have h2 := r_neg_lt_neg hlt; rwa [Rat.neg_neg] at h2

/-- **Complete Zero-MXCSR `f64NextDn`/`f64NextUp` Outward-Enclosure Theorem (`<= std3`):**
For ANY exact rational `x` and ANY finite nearest `binary64` `z`, if `f64NextDn z` and
`f64NextUp z` are finite, then `f64ValRat (f64NextDn z) ≤ x ≤ f64ValRat (f64NextUp z)`! -/
public theorem nearest_bracketed_by_nextDn_nextUp {x : Rat} {z : BitVec 64}
    (hnear : IsNearestF64 x z)
    (hdnFin : f64IsFinite (f64NextDn z) = true)
    (hupFin : f64IsFinite (f64NextUp z) = true) :
    f64ValRat (f64NextDn z) ≤ x ∧ x ≤ f64ValRat (f64NextUp z) :=
  nearest_bracketed_by_neighbors hnear hdnFin (f64NextDn_lt_valRat hnear.1 hdnFin)
    hupFin (f64ValRat_lt_nextUp hnear.1 hupFin)

/-- Abstract mixed-error RN-even rounding predicate (`|fl(x) - x| ≤ u|x| + η`, matching
`binary64` with `u = 2^-53`, `η = 2^-1075` uniformly across normals and subnormals). -/
@[expose] public def MixedRnErr (u eta exact approx : Rat) : Prop :=
  (approx - exact).abs ≤ u * exact.abs + eta

/-- Exact subnormal-safe Higham dot-product accumulation constant `c_k`. -/
@[expose] public def subnormCoeff (u : Rat) : Nat → Rat
  | 0 => 0
  | k + 1 => (1 + u) * subnormCoeff u k + (2 + u)

public theorem subnormCoeff_nonneg {u : Rat} (hu : 0 ≤ u) : ∀ k, 0 ≤ subnormCoeff u k
  | 0 => by unfold subnormCoeff; decide
  | k + 1 => by
    unfold subnormCoeff
    have ih := subnormCoeff_nonneg hu k
    have hm := Rat.mul_nonneg (r_add_nn (by decide : (0 : Rat) ≤ 1) hu) ih
    exact r_add_nn hm (r_add_nn (by decide : (0 : Rat) ≤ 2) hu)

/-- **Higham Subnormal-Safe Deterministic Dot-Product Enclosure Theorem (`<= std3`):**
For ANY `n`-element vectors `a b : Nat → Rat` and ANY running rounded products `p_i ≈ a_i * b_i`
and prefix sums `s_{k+1} ≈ s_k + p_k` satisfying the all-range mixed RN error bound
`MixedRnErr u eta`:
$$|s_n - \sum_{i < n} a_i b_i| \le \big((1 + u)^{n+1} - 1\big)\sum_{i < n}|a_i b_i|
  + \mathrm{subnormCoeff}(u, n)\,\eta.$$
When `(n + 1) * u < 1`, combining with `one_add_pow_sub_one_le_gamma` immediately gives the
closed-form Higham enclosure `γ_{n+1}(u) · |a|ᵀ|b| + subnormCoeff(u, n) · η`! -/
public theorem higham_dot_mixed_error {u eta : Rat} (hu : 0 ≤ u) (_heta : 0 ≤ eta)
    (a b p s : Nat → Rat) (hs0 : s 0 = 0)
    (hp : ∀ i, MixedRnErr u eta (a i * b i) (p i))
    (hs : ∀ k, MixedRnErr u eta (s k + p k) (s (k + 1))) :
    ∀ k : Nat,
      let exactSum := (List.range k).foldl (fun acc i => acc + a i * b i) 0
      let absSum := (List.range k).foldl (fun acc i => acc + (a i * b i).abs) 0
      (s k - exactSum).abs ≤ (ratPow (1 + u) (k + 1) - 1) * absSum + subnormCoeff u k * eta := by
  have fold_range_succ : ∀ (f : Nat → Rat) (k : Nat),
      (List.range (k + 1)).foldl (fun acc i => acc + f i) 0 =
        (List.range k).foldl (fun acc i => acc + f i) 0 + f k := fun f k => by
    rw [List.range_succ, List.foldl_append]; simp
  have absSum_nonneg : ∀ k : Nat,
      0 ≤ (List.range k).foldl (fun acc i => acc + (a i * b i).abs) 0 := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [fold_range_succ]; exact r_add_nn ih (rat_abs_nonneg (a k * b k))
  have exactSum_abs_le : ∀ k : Nat,
      ((List.range k).foldl (fun acc i => acc + a i * b i) 0).abs ≤
        (List.range k).foldl (fun acc i => acc + (a i * b i).abs) 0 := fun k => by
    induction k with
    | zero => simp [rat_abs_eq]
    | succ k ih =>
      rw [fold_range_succ, fold_range_succ]
      have htri := rat_abs_add_le
        ((List.range k).foldl (fun acc i => acc + a i * b i) 0) (a k * b k)
      exact Rat.le_trans htri (Rat.add_le_add_right.mpr ih)
  intro k
  induction k with
  | zero =>
    simp only [List.range_zero, List.foldl_nil, hs0]
    unfold subnormCoeff
    rw [Rat.sub_self, Rat.mul_zero, Rat.zero_mul, Rat.add_zero, rat_abs_eq]; decide
  | succ k ih =>
    dsimp only at ih ⊢
    rw [fold_range_succ (fun i => a i * b i) k, fold_range_succ (fun i => (a i * b i).abs) k]
    let P := (List.range k).foldl (fun acc i => acc + a i * b i) 0
    let A := (List.range k).foldl (fun acc i => acc + (a i * b i).abs) 0
    let ab := a k * b k
    change (s (k + 1) - (P + ab)).abs ≤
      (ratPow (1 + u) (k + 1 + 1) - 1) * (A + ab.abs) + subnormCoeff u (k + 1) * eta
    change (s k - P).abs ≤ (ratPow (1 + u) (k + 1) - 1) * A + subnormCoeff u k * eta at ih
    have hPabs : P.abs ≤ A := exactSum_abs_le k
    have habnn : 0 ≤ ab.abs := rat_abs_nonneg ab
    have hpk := hp k
    have hsk := hs k
    unfold MixedRnErr at hpk hsk
    have hp_abs : (p k).abs ≤ (1 + u) * ab.abs + eta := by
      have h1 := rat_abs_add_le (p k - ab) ab
      rw [r_sub_add_cancel] at h1
      have h2 := Rat.le_trans h1 (Rat.add_le_add_right.mpr hpk)
      have heq : u * ab.abs + eta + ab.abs = (1 + u) * ab.abs + eta := by
        rw [Rat.add_mul, Rat.one_mul]; ac_rfl
      rwa [heq] at h2
    have hs_abs : (s k).abs ≤ (s k - P).abs + A := by
      have h1 := rat_abs_add_le (s k - P) P
      rw [r_sub_add_cancel] at h1
      exact Rat.le_trans h1 (Rat.add_le_add_left.mpr hPabs)
    have hsp_abs : (s k + p k).abs ≤ (s k - P).abs + A + (1 + u) * ab.abs + eta := by
      have h1 := rat_abs_add_le (s k) (p k)
      have h2 := Rat.le_trans h1 (r_add_le hs_abs hp_abs)
      rwa [← Rat.add_assoc] at h2
    have htri : (s (k + 1) - (P + ab)).abs ≤
        (s (k + 1) - (s k + p k)).abs + (s k - P).abs + (p k - ab).abs := by
      have h1 := rat_abs_add_le (s (k + 1) - (s k + p k)) ((s k - P) + (p k - ab))
      have h2 := rat_abs_add_le (s k - P) (p k - ab)
      have heq : s (k + 1) - (s k + p k) + (s k - P + (p k - ab)) = s (k + 1) - (P + ab) := by
        simp only [Rat.sub_eq_add_neg, Rat.neg_add]
        calc s (k + 1) + (-s k + -p k) + (s k + -P + (p k + -ab))
            = s (k + 1) + (-P + -ab) + (-s k + s k) + (-p k + p k) := by ac_rfl
          _ = s (k + 1) + (-P + -ab) := by
              rw [Rat.neg_add_cancel, Rat.neg_add_cancel, Rat.add_zero, Rat.add_zero]
      rw [heq] at h1
      have h3 := Rat.le_trans h1 (Rat.add_le_add_left.mpr h2)
      rwa [← Rat.add_assoc] at h3
    have h1u_ih := Rat.mul_le_mul_of_nonneg_left ih (r_add_nn (by decide : (0 : Rat) ≤ 1) hu)
    have hpow2 : (1 + u) * (1 + u) ≤ ratPow (1 + u) (k + 2) := by
      have hmono : ∀ m : Nat, ratPow (1 + u) 2 ≤ ratPow (1 + u) (m + 2) := fun m => by
        induction m with
        | zero => exact Rat.le_refl
        | succ m ihm =>
          rw [Nat.add_right_comm, ratPow_succ]
          have hnn := ratPow_nonneg (r_add_nn (by decide : (0 : Rat) ≤ 1) hu) (m + 2)
          have hm := Rat.mul_le_mul_of_nonneg_right
            (r_le_add_of_nonneg_right (a := (1 : Rat)) hu) hnn
          rw [Rat.one_mul] at hm
          exact Rat.le_trans ihm hm
      have h2 : ratPow (1 + u) 2 = (1 + u) * (1 + u) := by
        rw [ratPow_succ, ratPow_succ, ratPow_zero, Rat.mul_one]
      rw [← h2]; exact hmono k
    have hab_bound : (u * (1 + u) + u) * ab.abs ≤ (ratPow (1 + u) (k + 2) - 1) * ab.abs := by
      have hcoef : u * (1 + u) + u ≤ ratPow (1 + u) (k + 2) - 1 := by
        have heq : (1 + u) * (1 + u) - 1 = u * (1 + u) + u := by
          rw [Rat.add_mul, Rat.one_mul, Rat.sub_eq_add_neg]
          calc 1 + u + u * (1 + u) + -1 = (1 + -1) + (u * (1 + u) + u) := by ac_rfl
            _ = u * (1 + u) + u := by rw [Rat.add_neg_cancel, Rat.zero_add]
        rw [← heq]; exact r_sub_le hpow2 Rat.le_refl
      exact Rat.mul_le_mul_of_nonneg_right hcoef habnn
    have hpow_step : (1 + u) * (ratPow (1 + u) (k + 1) - 1) + u =
        ratPow (1 + u) (k + 2) - 1 := by
      have aux : ∀ a x : Rat, (1 + a) * (x - 1) + a = (1 + a) * x - 1 := fun a x => by
        rw [r_mul_sub, Rat.mul_one, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add]
        calc (1 + a) * x + (-1 + -a) + a = (1 + a) * x + -1 + (-a + a) := by ac_rfl
          _ = (1 + a) * x + -1 := by rw [Rat.neg_add_cancel, Rat.add_zero]
      rw [aux, ← ratPow_succ]
    have hsub_step : subnormCoeff u (k + 1) = (1 + u) * subnormCoeff u k + (2 + u) := rfl
    rw [hsub_step]
    have hcomb : (s (k + 1) - (P + ab)).abs ≤
        (1 + u) * (s k - P).abs + u * A + (u * (1 + u) + u) * ab.abs + (2 + u) * eta := by
      have hm := Rat.mul_le_mul_of_nonneg_left hsp_abs hu
      have hstep1 : (s (k + 1) - (s k + p k)).abs ≤
          u * ((s k - P).abs + A + (1 + u) * ab.abs + eta) + eta :=
        Rat.le_trans hsk (Rat.add_le_add_right.mpr hm)
      have hstep2 : (s (k + 1) - (s k + p k)).abs + (s k - P).abs + (p k - ab).abs ≤
          (u * ((s k - P).abs + A + (1 + u) * ab.abs + eta) + eta) +
            (s k - P).abs + (u * ab.abs + eta) :=
        r_add_le (Rat.add_le_add_right.mpr hstep1) hpk
      have hstep3 := Rat.le_trans htri hstep2
      have hring : (u * ((s k - P).abs + A + (1 + u) * ab.abs + eta) + eta) +
            (s k - P).abs + (u * ab.abs + eta) =
          (1 + u) * (s k - P).abs + u * A + (u * (1 + u) + u) * ab.abs + (2 + u) * eta := by
        rw [Rat.mul_add, Rat.mul_add, Rat.mul_add, Rat.add_mul (1 : Rat) u (s k - P).abs,
          Rat.one_mul, Rat.add_mul (u * (1 + u)) u ab.abs, Rat.add_mul (2 : Rat) u eta,
          r_two_eq, Rat.add_mul (1 : Rat) 1 eta, Rat.one_mul]
        ac_rfl
      rwa [hring] at hstep3
    have hAcomb : (1 + u) * ((ratPow (1 + u) (k + 1) - 1) * A + subnormCoeff u k * eta) +
        u * A = (ratPow (1 + u) (k + 2) - 1) * A + (1 + u) * subnormCoeff u k * eta := by
      calc (1 + u) * ((ratPow (1 + u) (k + 1) - 1) * A + subnormCoeff u k * eta) + u * A
          = ((1 + u) * (ratPow (1 + u) (k + 1) - 1) + u) * A +
              (1 + u) * subnormCoeff u k * eta := by
              rw [Rat.mul_add (1 + u), Rat.add_mul ((1 + u) * (ratPow (1 + u) (k + 1) - 1)) u A]
              ac_rfl
        _ = (ratPow (1 + u) (k + 2) - 1) * A + (1 + u) * subnormCoeff u k * eta := by
            rw [hpow_step]
    have hres : (s (k + 1) - (P + ab)).abs ≤
        (ratPow (1 + u) (k + 2) - 1) * A + (ratPow (1 + u) (k + 2) - 1) * ab.abs +
        ((1 + u) * subnormCoeff u k + (2 + u)) * eta := by
      have hle1 : (1 + u) * (s k - P).abs + u * A + (u * (1 + u) + u) * ab.abs + (2 + u) * eta ≤
          (1 + u) * ((ratPow (1 + u) (k + 1) - 1) * A + subnormCoeff u k * eta) +
            u * A + (ratPow (1 + u) (k + 2) - 1) * ab.abs + (2 + u) * eta :=
        Rat.add_le_add_right.mpr (r_add_le (Rat.add_le_add_right.mpr h1u_ih) hab_bound)
      have hle2 := Rat.le_trans hcomb hle1
      rw [hAcomb] at hle2
      have heq : (ratPow (1 + u) (k + 2) - 1) * A + (1 + u) * subnormCoeff u k * eta +
          (ratPow (1 + u) (k + 2) - 1) * ab.abs + (2 + u) * eta =
          (ratPow (1 + u) (k + 2) - 1) * A + (ratPow (1 + u) (k + 2) - 1) * ab.abs +
          ((1 + u) * subnormCoeff u k + (2 + u)) * eta := by
        rw [Rat.add_mul ((1 + u) * subnormCoeff u k) (2 + u) eta]; ac_rfl
      rwa [heq] at hle2
    rw [Rat.mul_add]; exact hres

/-- **Closed-Form Higham Dot-Product Theorem (`<= std3`):**
For `(n + 1) * u < 1`,
`|s_n - aᵀb| ≤ γ_{n+1}(u) · |a|ᵀ|b| + subnormCoeff(u, n) · η`. -/
public theorem higham_dot_gamma_error {u eta : Rat} (hu : 0 ≤ u) (heta : 0 ≤ eta)
    (a b p s : Nat → Rat) (hs0 : s 0 = 0)
    (hp : ∀ i, MixedRnErr u eta (a i * b i) (p i))
    (hs : ∀ k, MixedRnErr u eta (s k + p k) (s (k + 1)))
    (n : Nat) (hnu : ((n + 1 : Nat) : Rat) * u < 1) :
    let exactSum := (List.range n).foldl (fun acc i => acc + a i * b i) 0
    let absSum := (List.range n).foldl (fun acc i => acc + (a i * b i).abs) 0
    (s n - exactSum).abs ≤ highamGamma u (n + 1) * absSum + subnormCoeff u n * eta := by
  have hAnn : ∀ m : Nat, 0 ≤ (List.range m).foldl (fun acc i => acc + (a i * b i).abs) 0 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
      exact r_add_nn ih (rat_abs_nonneg (a k * b k))
  have h1 := higham_dot_mixed_error hu heta a b p s hs0 hp hs n
  have hgam := one_add_pow_sub_one_le_gamma hu (n + 1) hnu
  have hmul := Rat.mul_le_mul_of_nonneg_right hgam (hAnn n)
  dsimp only at h1 ⊢
  exact Rat.le_trans h1 (Rat.add_le_add_right.mpr hmul)

end

end LeanQbe.T.Examples.NumOpt.Spec
