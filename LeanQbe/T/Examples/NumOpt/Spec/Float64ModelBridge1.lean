/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.Float64Rat
import Init.Grind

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

theorem pow2Nat_eq_natCast : ∀ k : Nat, pow2Nat k = ((2 ^ k : Nat) : Rat)
  | 0 => rfl
  | k + 1 => by
    change 2 * pow2Nat k = ((2 ^ (k + 1) : Nat) : Rat)
    rw [pow2Nat_eq_natCast k, Nat.pow_succ, Rat.natCast_mul]; grind

theorem pow2Z_ofNat_eq (k : Nat) : pow2Z (k : Int) = ((2 ^ k : Nat) : Rat) := by
  rw [pow2Z_ofNat, pow2Nat_eq_natCast]

theorem pow2Z_sub_one (e : Int) : pow2Z (e - 1) = pow2Z e / 2 := by
  have h := pow2Z_add_one (e - 1); rw [show (e - 1) + 1 = e by omega] at h; grind

theorem signRat_mul (s₁ s₂ : UnpackedFloat.Sign) :
    signRat (s₁ * s₂) = signRat s₁ * signRat s₂ := by
  cases s₁ <;> cases s₂
  · change (1 : Rat) = (-1) * (-1); grind
  · change (-1 : Rat) = (-1) * 1; grind
  · change (-1 : Rat) = 1 * (-1); grind
  · change (1 : Rat) = 1 * 1; grind
theorem signRat_div (s₁ s₂ : UnpackedFloat.Sign) :
    signRat (s₁ / s₂) = signRat s₁ * signRat s₂ := by
  cases s₁ <;> cases s₂
  · change (1 : Rat) = (-1) * (-1); grind
  · change (-1 : Rat) = (-1) * 1; grind
  · change (-1 : Rat) = 1 * (-1); grind
  · change (1 : Rat) = 1 * 1; grind
theorem signRat_neg (s : UnpackedFloat.Sign) : signRat (-s) = -signRat s := by
  cases s <;> decide
theorem signRat_abs (s : UnpackedFloat.Sign) : (signRat s).abs = 1 := by
  cases s <;> simp only [signRat, rat_abs_eq] <;> grind

theorem signRat_mul_abs (s : UnpackedFloat.Sign) (x : Rat) : (signRat s * x).abs = x.abs := by
  rw [rat_abs_mul, signRat_abs]; grind

theorem signRat_apply (s : UnpackedFloat.Sign) (m : Nat) :
    ((s.apply (m : Int)) : Rat) = signRat s * (m : Rat) := by
  cases s
  · change ((- (m : Int) : Int) : Rat) = (-1 : Rat) * (m : Rat)
    rw [Rat.intCast_neg, Rat.intCast_natCast]; grind
  · change (((m : Int) : Rat)) = (1 : Rat) * (m : Rat)
    rw [Rat.intCast_natCast]; grind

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
  have hdm := Nat.div_add_mod (b.toNat % 2 ^ 63) (2 ^ 52); omega

theorem f64Sign_iff_ge (b : BitVec 64) : f64Sign b = true ↔ 2 ^ 63 ≤ b.toNat := by
  unfold f64Sign; rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hlt := b.isLt; have hpow : 2 ^ 64 = 2 * 2 ^ 63 := by rw [Nat.pow_succ, Nat.mul_comm]
  have hq : b.toNat / 2 ^ 63 = 0 ∨ b.toNat / 2 ^ 63 = 1 := by omega
  rcases hq with h | h <;> (rw [h]; simp; omega)

theorem f64_toNat_decomp (b : BitVec 64) :
    b.toNat = (if f64Sign b then 2 ^ 63 else 0) + f64Exp b * 2 ^ 52 + f64Mant b := by
  have habs := f64AbsBits_eq_exp_mant b; rw [f64AbsBits_toNat] at habs
  have hlt := b.isLt; have hpow : 2 ^ 64 = 2 ^ 63 + 2 ^ 63 := by omega
  by_cases hs : f64Sign b = true
  · have hge := (f64Sign_iff_ge b).mp hs; rw [ite_eq_left hs]; omega
  · have hlt63 : b.toNat < 2 ^ 63 := by
      by_cases hge : 2 ^ 63 ≤ b.toNat
      · exact absurd ((f64Sign_iff_ge b).mpr hge) hs
      · omega
    rw [ite_eq_right hs]; omega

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
      change (b.extractLsb' 63 1).toNat = 1; omega)
    simp [h1]

theorem f64IsFinite_iff_exp_lt (b : BitVec 64) : f64IsFinite b = true ↔ f64Exp b < 2047 := by
  unfold f64IsFinite f64Exp; simp only [decide_eq_true_eq, BitVec.lt_def]
  have h2047 : (0x7FF#64 : BitVec 64).toNat = 2047 := rfl; rw [h2047]

private theorem getLsbD_mask11 (j : Nat) :
    (0x7FF#64 : BitVec 64).getLsbD j = decide (j < 11) := by
  rw [BitVec.getLsbD, mask11_toNat]; exact Nat.testBit_two_pow_sub_one 11 j

theorem f64IsFinite_iff_expMask (b : BitVec 64) :
    f64IsFinite b = true ↔ (b &&& 0x7FF0000000000000#64) ≠ 0x7FF0000000000000#64 := by
  rw [f64IsFinite_iff_exp_lt]
  have hexp_lt := f64Exp_lt b; have hpow11 : 2 ^ 11 = 2048 := by omega
  have heq_iff : f64Exp b = 2047 ↔
      (b &&& 0x7FF0000000000000#64) = 0x7FF0000000000000#64 := by
    have hshift : (0x7FF0000000000000#64 : BitVec 64) = (0x7FF#64 : BitVec 64) <<< 52 := rfl
    have h1 : f64Exp b = 2047 ↔ ((b >>> 52) &&& 0x7FF#64) = 0x7FF#64 := by
      unfold f64Exp; exact ⟨fun h => BitVec.eq_of_toNat_eq h, fun h => by rw [h]; rfl⟩
    rw [h1, hshift]; constructor
    · intro h; apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft]
      by_cases hrange : 52 ≤ i ∧ i < 63
      · have hj : i - 52 < 11 := by omega
        have hbit := congrArg (fun x : BitVec 64 => x.getLsbD (i - 52)) h
        rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, getLsbD_mask11,
          show 52 + (i - 52) = i by omega] at hbit
        simp only [hj, decide_true, Bool.and_true] at hbit
        simp [hi, show ¬(i < 52) by omega, getLsbD_mask11, hj, hbit]
      · by_cases h52 : i < 52
        · simp [hi, h52]
        · simp [hi, h52, getLsbD_mask11, show ¬(i - 52 < 11) by omega]
    · intro h; apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, getLsbD_mask11]
      by_cases h11 : j < 11
      · have hbit := congrArg (fun x : BitVec 64 => x.getLsbD (52 + j)) h
        rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, getLsbD_mask11,
          show 52 + j - 52 = j by omega] at hbit
        simp only [show 52 + j < 64 by omega, show ¬(52 + j < 52) by omega, h11,
          decide_true, decide_false, Bool.not_false, Bool.and_true] at hbit
        simp [h11, hbit]
      · simp [h11]
  constructor
  · intro hlt heq; have := heq_iff.mpr heq; omega
  · intro hne; by_cases he : f64Exp b = 2047
    · exact absurd (heq_iff.mp he) hne
    · omega

theorem f64IsFinite_iff_isFinite (b : BitVec 64) :
    f64IsFinite b = (unpackFloat .d b).isFinite := by
  apply Bool.eq_iff_iff.mpr; rw [f64IsFinite_iff_exp_lt]
  change f64Exp b < 2047 ↔ (UnpackedFloat.unpack .binary64 b).isFinite = true
  unfold UnpackedFloat.unpack
  have hexp_eq := unpackExponent_toNat_eq_f64Exp b; have hexp_lt := f64Exp_lt b
  have h2047 : (-1#11 : BitVec 11).toNat = 2047 := rfl
  by_cases h1 : UnpackedFloat.unpackExponent (spec := .binary64) b = -1#11
  · have he : f64Exp b = 2047 := by rw [← hexp_eq, h1, h2047]
    simp only [h1, ↓reduceIte]
    by_cases hm : UnpackedFloat.unpackMantissa (spec := .binary64) b = 0#52 <;>
      simp [hm, UnpackedFloat.isFinite, he]
  · have hne : f64Exp b ≠ 2047 := fun h => h1 (BitVec.eq_of_toNat_eq (by rw [hexp_eq, h, h2047]))
    simp only [h1, ↓reduceIte, show f64Exp b < 2047 by omega, true_iff]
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
  have hexp_lt := f64Exp_lt b; have hman_lt := f64Mant_lt b
  have h2047 : (-1#11 : BitVec 11).toNat = 2047 := rfl
  unfold UnpackedFloat.unpack
  by_cases h1 : UnpackedFloat.unpackExponent (spec := .binary64) b = -1#11
  · have he : f64Exp b = 2047 := by rw [← hexp_eq, h1, h2047]
    simp only [h1, ↓reduceIte, he]
    by_cases hm : UnpackedFloat.unpackMantissa (spec := .binary64) b = 0#52
    · have hm0 : f64Mant b = 0 := by rw [← hman_eq, hm]; rfl
      simp [hm, hm0, UnpackedFloat.isNaN]
    · have hmpos : 0 < f64Mant b := by
        have hne : f64Mant b ≠ 0 := fun h => hm (BitVec.eq_of_toNat_eq (by rw [hman_eq, h]; rfl))
        omega
      simp [hm, UnpackedFloat.isNaN, hmpos]
  · have hne : f64Exp b ≠ 2047 := fun h => h1 (BitVec.eq_of_toNat_eq (by rw [hexp_eq, h, h2047]))
    have hmul : f64Exp b * 2 ^ 52 + f64Mant b < 2047 * 2 ^ 52 := by
      have : f64Exp b * 2 ^ 52 ≤ 2046 * 2 ^ 52 := Nat.mul_le_mul_right _ (by omega); omega
    simp only [h1, ↓reduceIte]
    by_cases h0 : UnpackedFloat.unpackExponent (spec := .binary64) b = 0#11
    · simp only [h0, ↓reduceIte]
      by_cases hm : UnpackedFloat.unpackMantissa (spec := .binary64) b = 0#52 <;>
        (simp [hm, UnpackedFloat.isNaN]; omega)
    · simp [h0, UnpackedFloat.isNaN]; omega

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
            (↑Format.binary64.exponentBias + ↑(52 : Nat)) + 1 : Int) = -1074 := by
          change (0 - (1023 + 52) + 1 : Int) = -1074; omega
        rw [heq]; cases f64Sign b <;> simp [signRat] <;> grind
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
          (f64Exp b : Int) - 1075 := by
        change (↑(f64Exp b) - (1023 + 52) : Int) = (f64Exp b : Int) - 1075; omega
      rw [heq]; cases f64Sign b <;> simp [signRat] <;> grind

private theorem xor_msb64_toNat (b : BitVec 64) :
    (b ^^^ 0x8000000000000000#64).toNat =
      if 2 ^ 63 ≤ b.toNat then b.toNat - 2 ^ 63 else b.toNat + 2 ^ 63 := by
  have hlt := b.isLt; have hpow : 2 ^ 64 = 2 ^ 63 + 2 ^ 63 := by omega
  apply Nat.eq_of_testBit_eq; intro i
  rw [BitVec.toNat_xor, msb64_toNat, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hge : 2 ^ 63 ≤ b.toNat
  · simp only [hge, ↓reduceIte]
    have h63t : b.toNat.testBit 63 = true := (f64Sign_iff_ge b).mpr hge
    by_cases hi : i = 63
    · subst hi; simp only [decide_true, h63t, Bool.true_xor]
      exact (Nat.testBit_lt_two_pow (by omega)).symm
    · simp only [show 63 ≠ i by omega, decide_false, Bool.xor_false]
      by_cases hi63 : i < 63
      · conv => lhs; rw [show b.toNat = 2 ^ 63 + (b.toNat - 2 ^ 63) by omega]
        rw [Nat.testBit_two_pow_add_gt hi63]
      · have hp : 2 ^ 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
  · simp only [hge, ↓reduceIte]
    have h63f : b.toNat.testBit 63 = false :=
      Bool.eq_false_iff.mpr fun ht => hge ((f64Sign_iff_ge b).mp ht)
    by_cases hi : i = 63
    · subst hi; simp only [decide_true, h63f, Bool.false_xor]
      unfold Nat.testBit; rw [Nat.shiftRight_eq_div_pow,
        show (b.toNat + 2 ^ 63) / 2 ^ 63 = 1 by omega]; rfl
    · simp only [show 63 ≠ i by omega, decide_false, Bool.xor_false]
      by_cases hi63 : i < 63
      · rw [Nat.add_comm b.toNat (2 ^ 63), Nat.testBit_two_pow_add_gt hi63]
      · have hp : 2 ^ 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

theorem f64AbsBits_fneg (b : BitVec 64) :
    ((b ^^^ 0x8000000000000000#64) &&& 0x7FFFFFFFFFFFFFFF#64) =
      (b &&& 0x7FFFFFFFFFFFFFFF#64) := by
  apply BitVec.eq_of_toNat_eq; rw [f64AbsBits_toNat, f64AbsBits_toNat, xor_msb64_toNat]
  have hlt := b.isLt; have hpow : 2 ^ 64 = 2 ^ 63 + 2 ^ 63 := by omega
  split <;> omega

private theorem f64_exp_mant_of_abs_eq {a b : BitVec 64}
    (h : (a &&& 0x7FFFFFFFFFFFFFFF#64).toNat = (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat) :
    f64Exp a = f64Exp b ∧ f64Mant a = f64Mant b := by
  rw [f64AbsBits_eq_exp_mant, f64AbsBits_eq_exp_mant] at h
  have := f64Mant_lt a; have := f64Mant_lt b; exact ⟨by omega, by omega⟩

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
    have := Nat.mod_lt b.toNat (Nat.two_pow_pos 63); omega
  have hmag_nn := f64MagRat_nonneg b
  unfold f64ValRat; rw [hs, show f64MagRat (b &&& 0x7FFFFFFFFFFFFFFF#64) = f64MagRat b by
    unfold f64MagRat; rw [f64Exp_fabs, f64Mant_fabs]]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases f64Sign b <;> simp only [Bool.false_eq_true, ↓reduceIte, rat_abs_eq] <;> split <;> grind

/-! ### Concrete `binary64` Constants -/

private theorem f64ValRat_pow2_bits {b : BitVec 64} {e : Nat}
    (hs : f64Sign b = false) (he : f64Exp b = e) (hne : e ≠ 0) (hm : f64Mant b = 0) :
    f64ValRat b = pow2Z ((e : Int) - 1023) := by
  unfold f64ValRat f64MagRat; rw [hs, he, hm]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, beq_eq_false_iff_ne.mpr hne]
  rw [← pow2Z_ofNat_eq 52, ← pow2Z_add]; congr 1; omega

theorem f64IsFinite_zero : f64IsFinite 0#64 = true :=
  (f64IsFinite_iff_exp_lt _).mpr (by rw [show f64Exp 0#64 = 0 from rfl]; omega)
theorem f64ValRat_zero : f64ValRat 0#64 = 0 := by
  unfold f64ValRat f64Sign f64MagRat f64Exp f64Mant; simp
theorem f64IsFinite_negZero : f64IsFinite 0x8000000000000000#64 = true :=
  (f64IsFinite_iff_exp_lt _).mpr (by rw [show f64Exp 0x8000000000000000#64 = 0 from rfl]; omega)
theorem f64ValRat_negZero : f64ValRat 0x8000000000000000#64 = 0 := by
  unfold f64ValRat f64Sign f64MagRat f64Exp f64Mant; simp
theorem f64IsFinite_one : f64IsFinite 0x3FF0000000000000#64 = true :=
  (f64IsFinite_iff_exp_lt _).mpr (by rw [show f64Exp 0x3FF0000000000000#64 = 1023 from rfl]; omega)
theorem f64ValRat_one : f64ValRat 0x3FF0000000000000#64 = 1 := by
  rw [f64ValRat_pow2_bits (e := 1023) rfl rfl (by omega) rfl]; exact pow2Z_zero
theorem f64IsFinite_half : f64IsFinite 0x3FE0000000000000#64 = true :=
  (f64IsFinite_iff_exp_lt _).mpr (by rw [show f64Exp 0x3FE0000000000000#64 = 1022 from rfl]; omega)
theorem f64ValRat_half : f64ValRat 0x3FE0000000000000#64 = (1 : Rat) / 2 := by
  rw [f64ValRat_pow2_bits (e := 1022) rfl rfl (by omega) rfl]; exact pow2Z_neg_one
theorem f64IsFinite_two : f64IsFinite 0x4000000000000000#64 = true :=
  (f64IsFinite_iff_exp_lt _).mpr (by rw [show f64Exp 0x4000000000000000#64 = 1024 from rfl]; omega)
theorem f64ValRat_two : f64ValRat 0x4000000000000000#64 = 2 := by
  rw [f64ValRat_pow2_bits (e := 1024) rfl rfl (by omega) rfl]
  change pow2Z ((1 : Nat) : Int) = 2; rw [pow2Z_ofNat_eq 1]; grind
theorem f64IsFinite_u64 : f64IsFinite 0x3CA0000000000000#64 = true :=
  (f64IsFinite_iff_exp_lt _).mpr (by rw [show f64Exp 0x3CA0000000000000#64 = 970 from rfl]; omega)
theorem f64ValRat_u64 : f64ValRat 0x3CA0000000000000#64 = u64 := by
  rw [f64ValRat_pow2_bits (e := 970) rfl rfl (by omega) rfl]; rfl
theorem f64IsFinite_ivEta : f64IsFinite 1#64 = true :=
  (f64IsFinite_iff_exp_lt _).mpr (by rw [show f64Exp 1#64 = 0 from rfl]; omega)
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
        omega
      have he_pos : 1 ≤ (UnpackedFloat.unpackExponent (spec := .binary64) b).toNat := by
        have hne : (UnpackedFloat.unpackExponent (spec := .binary64) b).toNat ≠ 0 :=
          fun h => h0 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
        omega
      have hpow53 : 2 ^ 53 = 2 ^ 52 + 2 ^ 52 := by omega
      refine ⟨by omega, by omega, ?_, ?_⟩ <;>
        (dsimp only [Format.binary64, Format.exponentBias, Format.mantissaBitsWithoutImplicit];
          omega)

private theorem unpacked_pos_lt_of_lex {m₁ m₂ : Nat} {e₁ e₂ : Int}
    (h1 : (e₁ = -1074 ∧ m₁ < 2 ^ 52) ∨ (2 ^ 52 ≤ m₁ ∧ m₁ < 2 ^ 53 ∧ -1074 ≤ e₁ ∧ e₁ ≤ 971))
    (h2 : (e₂ = -1074 ∧ m₂ < 2 ^ 52) ∨ (2 ^ 52 ≤ m₂ ∧ m₂ < 2 ^ 53 ∧ -1074 ≤ e₂ ∧ e₂ ≤ 971))
    (hlex : e₁ < e₂ ∨ (e₁ = e₂ ∧ m₁ < m₂)) :
    (m₁ : Rat) * pow2Z e₁ < (m₂ : Rat) * pow2Z e₂ := by
  rcases hlex with hlt | ⟨rfl, hmlt⟩
  · have hm1_lt : m₁ < 2 ^ 53 := by
      have : 2 ^ 52 < 2 ^ 53 := by rw [Nat.pow_succ]; have := Nat.two_pow_pos 52; omega
      rcases h1 with ⟨_, h⟩ | ⟨_, h, _, _⟩ <;> omega
    have he1_ge : -1074 ≤ e₁ := by rcases h1 with ⟨rfl, _⟩ | ⟨_, _, h, _⟩ <;> omega
    have hm2_ge : 2 ^ 52 ≤ m₂ := by rcases h2 with ⟨rfl, _⟩ | ⟨h, _, _, _⟩ <;> omega
    have hlt53 : (m₁ : Rat) < ((2 ^ 53 : Nat) : Rat) := Rat.natCast_lt_natCast.mpr hm1_lt
    have h53_eq : ((2 ^ 53 : Nat) : Rat) = 2 * ((2 ^ 52 : Nat) : Rat) := by
      rw [Nat.pow_succ, Rat.natCast_mul]; grind
    have h1' : (m₁ : Rat) * pow2Z e₁ < ((2 ^ 52 : Nat) : Rat) * pow2Z (e₁ + 1) := by
      rw [pow2Z_add_one]
      have hm := rat_mul_pos (by grind : 0 < ((2 ^ 53 : Nat) : Rat) - (m₁ : Rat)) (pow2Z_pos e₁)
      rw [h53_eq] at hm; grind
    have h2' := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hm2_ge)
      (Rat.le_of_lt (pow2Z_pos (e₁ + 1)))
    have h3' := Rat.mul_le_mul_of_nonneg_left (pow2Z_le_of_le (show e₁ + 1 ≤ e₂ by omega))
      (Rat.natCast_nonneg (a := m₂))
    grind
  · have hm := rat_mul_pos
      (by have := Rat.natCast_lt_natCast.mpr hmlt; grind : 0 < (m₂ : Rat) - (m₁ : Rat))
      (pow2Z_pos e₁)
    grind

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
    rw [hord]; split <;> grind
  · by_cases heq : e₁ = e₂ ∧ m₁ = m₂
    · obtain ⟨rfl, rfl⟩ := heq; simp [Ord.compare, compareOfLessAndEq]
    · have hgt : e₂ < e₁ ∨ (e₂ = e₁ ∧ m₂ < m₁) := by omega
      have hrat := unpacked_pos_lt_of_lex h2 h1 hgt
      have hord : (compare e₁ e₂).then (compare m₁ m₂) = .gt := by
        rcases hgt with he | ⟨rfl, hm⟩
        · simp [Ord.compare, compareOfLessAndEq, show ¬(e₁ < e₂) by omega, show e₁ ≠ e₂ by omega]
        · simp [Ord.compare, compareOfLessAndEq, show ¬(m₁ < m₂) by omega, show m₁ ≠ m₂ by omega]
      rw [hord]; split <;> (try split) <;> grind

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
      rw [← hva, ← hvb]; simp [UnpackedFloat.compare]
    | finite sb mb eb hmb =>
      rw [hub] at hvb; simp only [unpackedToRat?, Option.some.injEq] at hvb
      have hpos := rat_mul_pos (Rat.natCast_pos.mpr hmb) (pow2Z_pos eb)
      cases sb
      · simp only [signRat] at hvb; rw [← hva, ← hvb]
        simp only [UnpackedFloat.compare,
          show ¬((0 : Rat) < -1 * (mb : Rat) * pow2Z eb) by grind,
          show ¬((0 : Rat) = -1 * (mb : Rat) * pow2Z eb) by grind, ↓reduceIte]
      · simp only [signRat] at hvb; rw [← hva, ← hvb]
        simp only [UnpackedFloat.compare,
          show (0 : Rat) < 1 * (mb : Rat) * pow2Z eb by grind, ↓reduceIte]
  | finite sa ma ea hma =>
    rw [hua] at hva; simp only [unpackedToRat?, Option.some.injEq] at hva
    have hpa := rat_mul_pos (Rat.natCast_pos.mpr hma) (pow2Z_pos ea)
    cases hub : unpackFloat .d b with
    | notANumber | infinity _ => rw [hub] at hfb; cases hfb
    | zero sb =>
      rw [hub] at hvb; simp only [unpackedToRat?, Option.some.injEq] at hvb
      cases sa
      · simp only [signRat] at hva; rw [← hva, ← hvb]
        simp only [UnpackedFloat.compare,
          show -1 * (ma : Rat) * pow2Z ea < (0 : Rat) by grind, ↓reduceIte]
      · simp only [signRat] at hva; rw [← hva, ← hvb]
        simp only [UnpackedFloat.compare,
          show ¬(1 * (ma : Rat) * pow2Z ea < (0 : Rat)) by grind,
          show ¬(1 * (ma : Rat) * pow2Z ea = (0 : Rat)) by grind, ↓reduceIte]
    | finite sb mb eb hmb =>
      rw [hub] at hvb; simp only [unpackedToRat?, Option.some.injEq] at hvb
      have hpb := rat_mul_pos (Rat.natCast_pos.mpr hmb) (pow2Z_pos eb)
      have hlex := unpacked_lex_compare (unpacked_bounds_of_unpack a sa ma ea hma hua)
        (unpacked_bounds_of_unpack b sb mb eb hmb hub)
      cases sa <;> cases sb <;>
        (simp only [signRat] at hva hvb; rw [← hva, ← hvb]
         simp only [UnpackedFloat.compare, hlex, Option.some.injEq])
      · by_cases h1 : (ma : Rat) * pow2Z ea < (mb : Rat) * pow2Z eb
        · simp only [h1, ↓reduceIte, Ordering.swap,
            show ¬(-1 * (ma : Rat) * pow2Z ea < -1 * (mb : Rat) * pow2Z eb) by grind,
            show ¬(-1 * (ma : Rat) * pow2Z ea = -1 * (mb : Rat) * pow2Z eb) by grind]
        · simp only [h1, ↓reduceIte]
          by_cases h2 : (ma : Rat) * pow2Z ea = (mb : Rat) * pow2Z eb
          · have heq : -1 * (ma : Rat) * pow2Z ea = -1 * (mb : Rat) * pow2Z eb := by grind
            simp only [h2, heq, ↓reduceIte, Ordering.swap,
              show ¬(-1 * (mb : Rat) * pow2Z eb < -1 * (mb : Rat) * pow2Z eb) by grind]
          · simp only [h2, ↓reduceIte, Ordering.swap,
              show -1 * (ma : Rat) * pow2Z ea < -1 * (mb : Rat) * pow2Z eb by grind]
      · simp only [show -1 * (ma : Rat) * pow2Z ea < 1 * (mb : Rat) * pow2Z eb by grind, ↓reduceIte]
      · simp only [show ¬(1 * (ma : Rat) * pow2Z ea < -1 * (mb : Rat) * pow2Z eb) by grind,
          show ¬(1 * (ma : Rat) * pow2Z ea = -1 * (mb : Rat) * pow2Z eb) by grind, ↓reduceIte]
      · by_cases h1 : (ma : Rat) * pow2Z ea < (mb : Rat) * pow2Z eb
        · simp only [h1, ↓reduceIte,
            show 1 * (ma : Rat) * pow2Z ea < 1 * (mb : Rat) * pow2Z eb by grind]
        · simp only [h1, ↓reduceIte]
          by_cases h2 : (ma : Rat) * pow2Z ea = (mb : Rat) * pow2Z eb
          · have heq : 1 * (ma : Rat) * pow2Z ea = 1 * (mb : Rat) * pow2Z eb := by grind
            simp only [h2, heq, ↓reduceIte,
              show ¬(1 * (mb : Rat) * pow2Z eb < 1 * (mb : Rat) * pow2Z eb) by grind]
          · simp only [h2, ↓reduceIte,
              show ¬(1 * (ma : Rat) * pow2Z ea < 1 * (mb : Rat) * pow2Z eb) by grind,
              show ¬(1 * (ma : Rat) * pow2Z ea = 1 * (mb : Rat) * pow2Z eb) by grind]

private theorem fcmpLeaf_finite_cases {a b : BitVec 64} (ha : f64IsFinite a = true)
    (hb : f64IsFinite b = true) (o : FCmpOp) :
    fcmpLeaf o .d a b =
      match o, (if f64ValRat a < f64ValRat b then Ordering.lt
                else if f64ValRat a = f64ValRat b then .eq else .gt) with
      | .eq, .eq | .ne, .lt | .ne, .gt | .lt, .lt | .le, .lt | .le, .eq
      | .gt, .gt | .ge, .gt | .ge, .eq | .ord, _ => true
      | _, _ => false := by
  unfold fcmpLeaf; rw [unpack_compare_finite ha hb]; dsimp only
  by_cases h1 : f64ValRat a < f64ValRat b
  · simp only [h1, ↓reduceIte]; cases o <;> rfl
  · simp only [h1, ↓reduceIte]
    by_cases h2 : f64ValRat a = f64ValRat b <;> (simp only [h2, ↓reduceIte]; cases o <;> rfl)

theorem fcmpLeaf_eq_rat_lt {a b : BitVec 64} (ha : f64IsFinite a = true)
    (hb : f64IsFinite b = true) : fcmpLeaf .lt .d a b = true ↔ f64ValRat a < f64ValRat b := by
  rw [fcmpLeaf_finite_cases ha hb]; by_cases h1 : f64ValRat a < f64ValRat b
  · simp [h1]
  · by_cases h2 : f64ValRat a = f64ValRat b <;> simp [h1, h2]
theorem fcmpLeaf_eq_rat_le {a b : BitVec 64} (ha : f64IsFinite a = true)
    (hb : f64IsFinite b = true) : fcmpLeaf .le .d a b = true ↔ f64ValRat a ≤ f64ValRat b := by
  rw [fcmpLeaf_finite_cases ha hb]; by_cases h1 : f64ValRat a < f64ValRat b
  · simp [h1]; grind
  · by_cases h2 : f64ValRat a = f64ValRat b <;> (simp [h1, h2] <;> grind)
theorem fcmpLeaf_eq_rat_gt {a b : BitVec 64} (ha : f64IsFinite a = true)
    (hb : f64IsFinite b = true) : fcmpLeaf .gt .d a b = true ↔ f64ValRat b < f64ValRat a := by
  rw [fcmpLeaf_finite_cases ha hb]; by_cases h1 : f64ValRat a < f64ValRat b
  · simp [h1]; grind
  · by_cases h2 : f64ValRat a = f64ValRat b <;> (simp [h1, h2] <;> grind)
theorem fcmpLeaf_eq_rat_ge {a b : BitVec 64} (ha : f64IsFinite a = true)
    (hb : f64IsFinite b = true) : fcmpLeaf .ge .d a b = true ↔ f64ValRat b ≤ f64ValRat a := by
  rw [fcmpLeaf_finite_cases ha hb]; by_cases h1 : f64ValRat a < f64ValRat b
  · simp [h1]; grind
  · by_cases h2 : f64ValRat a = f64ValRat b <;> (simp [h1, h2] <;> grind)
theorem fcmpLeaf_eq_rat_eq {a b : BitVec 64} (ha : f64IsFinite a = true)
    (hb : f64IsFinite b = true) : fcmpLeaf .eq .d a b = true ↔ f64ValRat a = f64ValRat b := by
  rw [fcmpLeaf_finite_cases ha hb]; by_cases h1 : f64ValRat a < f64ValRat b
  · simp [h1]; grind
  · by_cases h2 : f64ValRat a = f64ValRat b <;> simp [h1, h2]
theorem fcmpLeaf_eq_rat_ne {a b : BitVec 64} (ha : f64IsFinite a = true)
    (hb : f64IsFinite b = true) : fcmpLeaf .ne .d a b = true ↔ f64ValRat a ≠ f64ValRat b := by
  rw [fcmpLeaf_finite_cases ha hb]; by_cases h1 : f64ValRat a < f64ValRat b
  · simp [h1]; grind
  · by_cases h2 : f64ValRat a = f64ValRat b <;> simp [h1, h2]
theorem fcmpLeaf_ord_finite {a b : BitVec 64} (ha : f64IsFinite a = true)
    (hb : f64IsFinite b = true) : fcmpLeaf .ord .d a b = true := by
  rw [fcmpLeaf_finite_cases ha hb]
theorem fcmpLeaf_uno_finite {a b : BitVec 64} (ha : f64IsFinite a = true)
    (hb : f64IsFinite b = true) : fcmpLeaf .uno .d a b = false := by
  rw [fcmpLeaf_finite_cases ha hb]

theorem unpack_pinf : unpackFloat .d 0x7FF0000000000000#64 = .infinity .positive := rfl
theorem unpack_ninf : unpackFloat .d 0xFFF0000000000000#64 = .infinity .negative := rfl

theorem fcmpLeaf_le_pinf {a : BitVec 64} (ha : f64IsFinite a = true) :
    fcmpLeaf .le .d a 0x7FF0000000000000#64 = true := by
  have hfa : (unpackFloat .d a).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
  unfold fcmpLeaf; rw [unpack_pinf]
  cases hu : unpackFloat .d a with
  | notANumber | infinity _ => rw [hu] at hfa; cases hfa
  | zero _ | finite _ _ _ _ => simp [UnpackedFloat.compare]

theorem fcmpLeaf_ninf_le {a : BitVec 64} (ha : f64IsFinite a = true) :
    fcmpLeaf .le .d 0xFFF0000000000000#64 a = true := by
  have hfa : (unpackFloat .d a).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
  unfold fcmpLeaf; rw [unpack_ninf]
  cases hu : unpackFloat .d a with
  | notANumber | infinity _ => rw [hu] at hfa; cases hfa
  | zero _ | finite _ _ _ _ => simp [UnpackedFloat.compare]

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
  | infinity s => cases s <;> (simp [UnpackedFloat.compare] <;> decide)
  | _ => simp [UnpackedFloat.compare]

theorem fcmpLeaf_eq_ninf_iff (a : BitVec 64) :
    fcmpLeaf .eq .d a 0xFFF0000000000000#64 = true ↔ a = 0xFFF0000000000000#64 := by
  rw [← unpack_eq_inf_iff a .negative]; unfold fcmpLeaf; rw [unpack_ninf]
  cases unpackFloat .d a with
  | infinity s => cases s <;> (simp [UnpackedFloat.compare] <;> decide)
  | _ => simp [UnpackedFloat.compare]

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
        rw [f64AbsBits_toNat] at hne; omega
      have hlt64 := b.isLt; have hpow : 2 ^ 64 = 2 ^ 63 + 2 ^ 63 := by omega
      by_cases hpos : f64Sign (b ^^^ 0x8000000000000000#64) = true
      · simp only [hpos, ↓reduceIte]
        have hsf : f64Sign b = false := by unfold f64Sign at hpos ⊢; simp at hpos; exact hpos
        have hblt : b.toNat < 2 ^ 63 := by
          by_cases hge : 2 ^ 63 ≤ b.toNat
          · have := (f64Sign_iff_ge b).mpr hge; rw [hsf] at this; cases this
          · omega
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, xor_msb64_toNat, BitVec.toNat_sub, xor_msb64_toNat]
        simp only [show ¬(2 ^ 63 ≤ b.toNat) by omega, ↓reduceIte,
          show (1#64 : BitVec 64).toNat = 1 from rfl,
          show (2 ^ 64 - 1 + (b.toNat + 2 ^ 63)) % 2 ^ 64 = b.toNat + 2 ^ 63 - 1 by omega,
          show 2 ^ 63 ≤ b.toNat + 2 ^ 63 - 1 by omega]; omega
      · simp only [hpos, Bool.false_eq_true, ↓reduceIte]
        have hbge : 2 ^ 63 ≤ b.toNat :=
          (f64Sign_iff_ge b).mp (by unfold f64Sign at hpos ⊢; simp at hpos; exact hpos)
        have habs_lt : b.toNat % 2 ^ 63 < 2047 * 2 ^ 52 := by
          have hle : b.toNat % 2 ^ 63 ≤ 2047 * 2 ^ 52 := by
            by_cases hgt : 2047 * 2 ^ 52 < b.toNat % 2 ^ 63
            · exfalso; apply hnotNan
              change 0x7FF0000000000000 < (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat
              rw [f64AbsBits_toNat]; exact hgt
            · omega
          have hne : b.toNat % 2 ^ 63 ≠ 2047 * 2 ^ 52 := fun heq => hinf (beq_iff_eq.mpr (by
            apply BitVec.eq_of_toNat_eq; rw [xor_msb64_toNat, pinf64_toNat]
            simp only [hbge, ↓reduceIte]; omega))
          omega
        have h2047lt : 2047 * 2 ^ 52 + 1 < 2 ^ 63 := by
          have : 2 ^ 63 = 2048 * 2 ^ 52 := by change 2 ^ 63 = 2 ^ 11 * 2 ^ 52; rw [← Nat.pow_add]
          have := Nat.two_pow_pos 52; omega
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, xor_msb64_toNat, BitVec.toNat_add, xor_msb64_toNat]
        simp only [hbge, ↓reduceIte, show (1#64 : BitVec 64).toNat = 1 from rfl,
          show (b.toNat - 2 ^ 63 + 1) % 2 ^ 64 = b.toNat - 2 ^ 63 + 1 by omega,
          show ¬(2 ^ 63 ≤ b.toNat - 2 ^ 63 + 1) by omega]; omega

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
  have h2047lt : 2047 * 2 ^ 52 < 2 ^ 63 := by
    have : 2 ^ 63 = 2048 * 2 ^ 52 := by change 2 ^ 63 = 2 ^ 11 * 2 ^ 52; rw [← Nat.pow_add]
    have := Nat.two_pow_pos 52; omega
  have : f64Exp b * 2 ^ 52 ≤ 2046 * 2 ^ 52 := Nat.mul_le_mul_right _ (by omega)
  exact ⟨hbeq, by omega, h2047lt⟩

private theorem f64ValRat_add1_nonneg {a : BitVec 64} (hs : f64Sign a = false)
    (hfin : f64IsFinite a = true) (_hfin' : f64IsFinite (a + 1#64) = true) :
    f64Sign (a + 1#64) = false ∧ f64ValRat (a + 1#64) = f64ValRat a + f64UlpRat a ∧
    f64Exp (a + 1#64) = (if f64Mant a + 1 < 2 ^ 52 then f64Exp a else f64Exp a + 1) ∧
    f64Mant (a + 1#64) = (if f64Mant a + 1 < 2 ^ 52 then f64Mant a + 1 else 0) := by
  have ⟨hbeq, hbmul, h2047lt⟩ := f64_nonneg_finite_lt_pinf hs hfin
  have hmlt := f64Mant_lt a; have hlt64 := a.isLt
  have hpow64 : 2 ^ 64 = 2 ^ 63 + 2 ^ 63 := by omega
  have hsucc : (a + 1#64).toNat = a.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  have hs' : f64Sign (a + 1#64) = false :=
    Bool.eq_false_iff.mpr fun h => by rw [f64Sign_iff_ge, hsucc] at h; omega
  have hbe' := f64_toNat_decomp (a + 1#64)
  simp only [hs', Bool.false_eq_true, ↓reduceIte, Nat.zero_add, hsucc] at hbe'
  have hmlt' := f64Mant_lt (a + 1#64)
  refine ⟨hs', ?_, by split <;> omega, by split <;> omega⟩
  unfold f64ValRat f64MagRat f64UlpRat; simp only [hs, hs', Bool.false_eq_true, ↓reduceIte]
  by_cases hcarry : f64Mant a + 1 < 2 ^ 52
  · rw [show f64Exp (a + 1#64) = f64Exp a by omega,
      show f64Mant (a + 1#64) = f64Mant a + 1 by omega]
    by_cases he0 : f64Exp a == 0
    · simp only [he0, ↓reduceIte, Rat.natCast_add]; grind
    · simp only [he0, Bool.false_eq_true, ↓reduceIte]
      rw [show 2 ^ 52 + (f64Mant a + 1) = (2 ^ 52 + f64Mant a) + 1 by omega, Rat.natCast_add]; grind
  · have hmeq : f64Mant a = 2 ^ 52 - 1 := by omega
    rw [show f64Exp (a + 1#64) = f64Exp a + 1 by omega,
      show f64Mant (a + 1#64) = 0 by omega, hmeq]
    simp only [show (f64Exp a + 1 == 0) = false by simp,
      Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    have hpos52 := Nat.two_pow_pos 52
    by_cases he0 : f64Exp a == 0
    · have h0 := eq_of_beq he0; rw [h0]; simp only [beq_self_eq_true, ↓reduceIte]
      have : ((2 ^ 52 - 1 : Nat) : Rat) + 1 = ((2 ^ 52 : Nat) : Rat) := by
        rw [show (1 : Rat) = ((1 : Nat) : Rat) from rfl, ← Rat.natCast_add,
          show 2 ^ 52 - 1 + 1 = 2 ^ 52 by omega]
      rw [show (((0 + 1 : Nat) : Int) - 1075) = -1074 by omega]; grind
    · simp only [he0, Bool.false_eq_true, ↓reduceIte]
      have : ((2 ^ 52 + (2 ^ 52 - 1) : Nat) : Rat) + 1 = 2 * ((2 ^ 52 : Nat) : Rat) := by
        rw [show (1 : Rat) = ((1 : Nat) : Rat) from rfl, ← Rat.natCast_add,
          show 2 ^ 52 + (2 ^ 52 - 1) + 1 = 2 * 2 ^ 52 by omega, Rat.natCast_mul]; rfl
      rw [show (((f64Exp a + 1 : Nat) : Int) - 1075) = ((f64Exp a : Int) - 1075) + 1 by omega,
        pow2Z_add_one]; grind

/-- Exact ULP step formula for `f64NextUp` on any nonnegative finite `b`. -/
theorem f64ValRat_nextUp_nonneg {b : BitVec 64} (hs : f64Sign b = false)
    (hfin : f64IsFinite b = true) (hfin' : f64IsFinite (f64NextUp b) = true) :
    f64ValRat (f64NextUp b) = f64ValRat b + f64UlpRat b := by
  have ⟨_, hbmul, h2047lt⟩ := f64_nonneg_finite_lt_pinf hs hfin
  have hnext : f64NextUp b = b + 1#64 := by
    have hnotNan : ¬(0x7FF0000000000000#64 < (b &&& 0x7FFFFFFFFFFFFFFF#64)) := by
      change ¬(0x7FF0000000000000 < (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat)
      rw [f64AbsBits_toNat, Nat.mod_eq_of_lt (by omega)]; omega
    have hnotInf : (b == 0x7FF0000000000000#64) = false := Bool.eq_false_iff.mpr fun h => by
      have := congrArg BitVec.toNat (eq_of_beq h); rw [pinf64_toNat] at this; omega
    unfold f64NextUp; simp only [hnotNan, hnotInf, hs, Bool.false_eq_true, ↓reduceIte]
    by_cases hz : ((b &&& 0x7FFFFFFFFFFFFFFF#64) == 0#64) = true
    · have h0 : (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat = 0 := by rw [eq_of_beq hz]; rfl
      rw [f64AbsBits_toNat, Nat.mod_eq_of_lt (by omega)] at h0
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
  have hbpos : 0 < b.toNat := by
    have hne : b.toNat ≠ 0 := fun h => hpos (BitVec.eq_of_toNat_eq h); omega
  have hnan : isFloatNaN .d b = false := Bool.eq_false_iff.mpr fun h => by
    have hf := f64IsFinite_iff_isFinite b; rw [hfin] at hf; dsimp only [isFloatNaN] at h
    cases hu : unpackFloat .d b <;> rw [hu] at h hf <;> cases h <;> cases hf
  rw [← ivNextDn_eq_f64NextDn b hnan]
  have hpred : ivNextDn b = b - 1#64 := by
    have hnotNan : ¬(0x7FF0000000000000#64 < (b &&& 0x7FFFFFFFFFFFFFFF#64)) := fun hlt => by
      have := (f64IsNaN_iff b).mpr hlt; rw [hnan] at this; cases this
    have hnotNinf : (b == 0xFFF0000000000000#64) = false := Bool.eq_false_iff.mpr fun h => by
      have := congrArg BitVec.toNat (eq_of_beq h); rw [ninf64_toNat] at this; omega
    have hnotZ : ((b &&& 0x7FFFFFFFFFFFFFFF#64) == 0#64) = false :=
      Bool.eq_false_iff.mpr fun h => by
        have h0 : (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat = 0 := by rw [eq_of_beq h]; rfl
        rw [f64AbsBits_toNat, Nat.mod_eq_of_lt (by omega)] at h0; omega
    have hs0 : ((b &&& 0x8000000000000000#64) == 0#64) = true := beq_iff_eq.mpr (by
      by_cases hne : (b &&& 0x8000000000000000#64) ≠ 0#64
      · have := (f64Sign_iff_mask b).mpr hne; rw [this] at hs; cases hs
      · exact Classical.not_not.mp hne)
    unfold ivNextDn; simp [hnotNan, hnotNinf, hnotZ, hs0]
  rw [hpred]
  have hsub : (b - 1#64).toNat = b.toNat - 1 := by
    have := b.isLt; rw [BitVec.toNat_sub]; simp; omega
  have hs' : f64Sign (b - 1#64) = false :=
    Bool.eq_false_iff.mpr fun h => by rw [f64Sign_iff_ge, hsub] at h; omega
  have hbe' := f64_toNat_decomp (b - 1#64)
  simp only [hs', Bool.false_eq_true, ↓reduceIte, Nat.zero_add, hsub] at hbe'
  have hfin' : f64IsFinite (b - 1#64) = true := by
    rw [f64IsFinite_iff_exp_lt]; have := f64Mant_lt (b - 1#64); omega
  have hback : (b - 1#64) + 1#64 = b := BitVec.sub_add_cancel b 1#64
  have ⟨_, hstep, hexp_b, hman_b⟩ := f64ValRat_add1_nonneg hs' hfin' (by rwa [hback])
  rw [hback] at hstep hexp_b hman_b; unfold f64UlpRat at hstep ⊢
  by_cases hcarry : f64Mant (b - 1#64) + 1 < 2 ^ 52
  · simp only [hcarry, ↓reduceIte] at hexp_b hman_b
    rw [hexp_b, hman_b]; simp only [show f64Mant (b - 1#64) + 1 ≠ 0 by omega, and_false, ↓reduceIte]
    grind
  · simp only [hcarry, ↓reduceIte] at hexp_b hman_b; rw [hexp_b, hman_b]; simp only [and_true]
    simp only [show (f64Exp (b - 1#64) + 1 == 0) = false by simp,
      Bool.false_eq_true, ↓reduceIte]
    by_cases he0 : f64Exp (b - 1#64) = 0
    · simp only [he0, show ¬(1 < 0 + 1) by omega, ↓reduceIte, beq_self_eq_true] at hstep ⊢
      rw [show ((0 + 1 : Nat) : Int) - 1075 = -1074 by omega]; grind
    · simp only [show 1 < f64Exp (b - 1#64) + 1 by omega, ↓reduceIte,
        beq_eq_false_iff_ne.mpr he0, Bool.false_eq_true] at hstep ⊢
      rw [show ((f64Exp (b - 1#64) + 1 : Nat) : Int) - 1075 =
        ((f64Exp (b - 1#64) : Int) - 1075) + 1 by omega, pow2Z_add_one]; grind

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
  cases acc with
  | exact => simp [AccBracket] at h; grind
  | inexact o => cases o <;> simp [AccBracket] at h <;> grind

theorem AccBracket_nonneg {m : Nat} {e : Int} {acc : UnpackedFloat.Accuracy} {x : Rat}
    (h : AccBracket m e acc x) : 0 ≤ x := by
  have h1 := AccBracket_lower h
  have h2 := Rat.mul_nonneg (Rat.natCast_nonneg (a := m)) (Rat.le_of_lt (pow2Z_pos e)); grind

theorem AccBracket_shiftRightOne (em : UnpackedFloat.ExtendedMantissa) (e : Int) (x : Rat)
    (h : AccBracket em.mantissa e em.accuracy x) :
    AccBracket em.shiftRightOne.mantissa (e + 1) em.shiftRightOne.accuracy x := by
  rcases em with ⟨m, rb, sb⟩
  have hp := pow2Z_pos e
  have hq : (m : Rat) = 2 * ((m / 2 : Nat) : Rat) + ((m % 2 : Nat) : Rat) := by
    conv => lhs; rw [show m = 2 * (m / 2) + m % 2 by omega]
    rw [Rat.natCast_add, Rat.natCast_mul]; rfl
  unfold UnpackedFloat.ExtendedMantissa.shiftRightOne
  rcases (show m % 2 = 0 ∨ m % 2 = 1 by omega) with hr0 | hr1
  · have hrb : (m % 2 != 0) = false := by simp [hr0]
    have hmq : (m : Rat) = 2 * ((m / 2 : Nat) : Rat) := by rw [hq, hr0]; grind
    cases rb <;> cases sb <;>
      (simp [UnpackedFloat.ExtendedMantissa.accuracy, AccBracket, hrb, pow2Z_add_one] at h ⊢
       rw [hmq] at h; grind)
  · have hrb : (m % 2 != 0) = true := by simp [hr1]
    have hmq : (m : Rat) = 2 * ((m / 2 : Nat) : Rat) + 1 := by rw [hq, hr1]; grind
    cases rb <;> cases sb <;>
      (simp [UnpackedFloat.ExtendedMantissa.accuracy, AccBracket, hrb, pow2Z_add_one] at h ⊢
       rw [hmq] at h; grind)

theorem AccBracket_shiftRight (em : UnpackedFloat.ExtendedMantissa) (e : Int) (x : Rat)
    (h : AccBracket em.mantissa e em.accuracy x) :
    ∀ k : Nat, AccBracket (em >>> k).mantissa (e + k) (em >>> k).accuracy x
  | 0 => by rw [Int.ofNat_zero, Int.add_zero]; exact h
  | k + 1 => by
    have hstep := AccBracket_shiftRightOne (em >>> k) (e + k) x (AccBracket_shiftRight em e x h k)
    rwa [show (e + (k : Int)) + 1 = e + ((k + 1 : Nat) : Int) by omega] at hstep

private theorem shiftRight_mantissa (em : UnpackedFloat.ExtendedMantissa) :
    ∀ k : Nat, (em >>> k).mantissa = em.mantissa / 2 ^ k
  | 0 => by simp [HShiftRight.hShiftRight, Nat.repeat]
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
  cases ha : em.accuracy with
  | exact =>
    rw [ha] at h; unfold AccBracket at h
    simp only [UnpackedFloat.Accuracy.roundToNearestEven]
    rw [h, show (em.mantissa : Rat) * pow2Z e - (em.mantissa : Rat) * pow2Z e = 0 by grind,
      rat_abs_eq]; simp; grind
  | inexact o =>
    rw [ha] at h; cases o with
    | lt =>
      unfold AccBracket at h; simp only [UnpackedFloat.Accuracy.roundToNearestEven]
      rw [rat_abs_eq]; split <;> grind
    | eq =>
      unfold AccBracket at h; simp only [UnpackedFloat.Accuracy.roundToNearestEven]
      rcases (show em.mantissa % 2 = 0 ∨ em.mantissa % 2 = 1 by omega) with h0 | h1
      · rw [h0, Nat.add_zero, h, rat_abs_eq]; split <;> grind
      · rw [h1, Rat.natCast_add, h, rat_abs_eq]; split <;> grind
    | gt =>
      unfold AccBracket at h; simp only [UnpackedFloat.Accuracy.roundToNearestEven]
      rw [Rat.natCast_add, rat_abs_eq]; split <;> grind

theorem roundedMantissa_nearest_int {em : UnpackedFloat.ExtendedMantissa} {e : Int} {x : Rat}
    (h : AccBracket em.mantissa e em.accuracy x) (k : Int) :
    ((em.roundedMantissa : Rat) * pow2Z e - x).abs ≤ ((k : Rat) * pow2Z e - x).abs := by
  have hp := pow2Z_pos e
  have hle_or_ge : k ≤ (em.mantissa : Int) ∨ ((em.mantissa + 1 : Nat) : Int) ≤ k := by omega
  have hkr1 : k ≤ (em.mantissa : Int) → (k : Rat) * pow2Z e ≤ (em.mantissa : Rat) * pow2Z e :=
    fun hk => Rat.mul_le_mul_of_nonneg_right
      (by rw [← Rat.intCast_natCast]; exact Rat.intCast_le_intCast.mpr hk) (Rat.le_of_lt hp)
  have hkr2 : ((em.mantissa + 1 : Nat) : Int) ≤ k →
      ((em.mantissa : Rat) + 1) * pow2Z e ≤ (k : Rat) * pow2Z e := fun hk =>
    Rat.mul_le_mul_of_nonneg_right (by
      have : ((em.mantissa + 1 : Nat) : Rat) = (em.mantissa : Rat) + 1 := by
        rw [Rat.natCast_add]; rfl
      rw [← this, ← Rat.intCast_natCast]; exact Rat.intCast_le_intCast.mpr hk) (Rat.le_of_lt hp)
  unfold UnpackedFloat.ExtendedMantissa.roundedMantissa
  cases ha : em.accuracy with
  | exact =>
    rw [ha] at h; unfold AccBracket at h; simp only [UnpackedFloat.Accuracy.roundToNearestEven]
    rw [h, show (em.mantissa : Rat) * pow2Z e - (em.mantissa : Rat) * pow2Z e = 0 by grind,
      rat_abs_eq]; simp only [Rat.le_refl, ↓reduceIte]; exact rat_abs_nonneg _
  | inexact o =>
    rw [ha] at h; cases o with
    | lt =>
      unfold AccBracket at h; simp only [UnpackedFloat.Accuracy.roundToNearestEven]
      rw [show ((em.mantissa : Rat) * pow2Z e - x).abs = x - (em.mantissa : Rat) * pow2Z e by
        rw [rat_abs_eq]; split <;> grind]
      rcases hle_or_ge with hk | hk
      · have := hkr1 hk; have := rat_neg_le_abs ((k : Rat) * pow2Z e - x); grind
      · have := hkr2 hk; have := rat_le_abs ((k : Rat) * pow2Z e - x); grind
    | eq =>
      have herr := roundedMantissa_err_le_half (em := em) (e := e) (x := x) (by rw [ha]; exact h)
      unfold UnpackedFloat.ExtendedMantissa.roundedMantissa at herr; rw [ha] at herr
      unfold AccBracket at h
      rcases hle_or_ge with hk | hk
      · have := hkr1 hk; have := rat_neg_le_abs ((k : Rat) * pow2Z e - x); grind
      · have := hkr2 hk; have := rat_le_abs ((k : Rat) * pow2Z e - x); grind
    | gt =>
      unfold AccBracket at h; simp only [UnpackedFloat.Accuracy.roundToNearestEven]
      rw [show (((em.mantissa + 1 : Nat) : Rat) * pow2Z e - x).abs =
          ((em.mantissa : Rat) + 1) * pow2Z e - x by
        rw [Rat.natCast_add, rat_abs_eq]; split <;> grind]
      rcases hle_or_ge with hk | hk
      · have := hkr1 hk; have := rat_neg_le_abs ((k : Rat) * pow2Z e - x); grind
      · have := hkr2 hk; have := rat_le_abs ((k : Rat) * pow2Z e - x); grind

private theorem unpackSign_packComponents_b64 (s : UnpackedFloat.Sign)
    (e : BitVec 11) (m : BitVec 52) :
    UnpackedFloat.unpackSign (spec := .binary64)
      (UnpackedFloat.packComponents .binary64 s e m) = s.toBitVec := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; obtain rfl : i = 0 := by omega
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
  have : (-1#Format.binary64.exponentBits).toNat = 2047 := rfl; omega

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
  refine ⟨by rw [f64IsFinite_iff_exp_lt, he]; omega, ?_, f64Sign_packComponents s 0 0, he, hm⟩
  change f64ValRat (UnpackedFloat.packComponents .binary64 s 0 0) = 0
  unfold f64ValRat f64MagRat; rw [f64Sign_packComponents, he, hm]; simp

theorem pack_canonical_isFinite (s : UnpackedFloat.Sign) (m : Nat) (e : Int) (hm : 0 < m)
    (hbd : (e = -1074 ∧ m < 2 ^ 52) ∨ (2 ^ 52 ≤ m ∧ m < 2 ^ 53 ∧ -1074 ≤ e ∧ e ≤ 971)) :
    f64IsFinite (packFloat .d (.finite s m e hm)) = true := by
  change f64IsFinite (UnpackedFloat.pack .binary64 (.finite s m e hm)) = true
  dsimp only [UnpackedFloat.pack]
  have hbi : (e + ↑Format.binary64.exponentBias +
      ↑Format.binary64.mantissaBitsWithoutImplicit).toNat = (e + 1075).toNat := by
    change (e + 1023 + 52).toNat = _; congr 1; omega
  rw [hbi]
  rcases hbd with ⟨rfl, hmlt⟩ | ⟨h1, h2, h3, h4⟩
  · have hlog : m.log2 < 52 := (Nat.log2_lt (Nat.ne_of_gt hm)).mpr hmlt
    have hne53 : ¬(m.log2 + 1 = Format.binary64.mantissaBits) := by change m.log2 + 1 ≠ 53; omega
    simp only [show ¬(2 ^ Format.binary64.exponentBits ≤ ((-1074 : Int) + 1075).toNat + 1) by
      change ¬(2048 ≤ ((-1074 : Int) + 1075).toNat + 1); omega, hne53, ↓reduceIte]
    rw [f64IsFinite_iff_exp_lt, f64Exp_packComponents]
    have : (0#11 : BitVec 11).toNat = 0 := rfl; omega
  · have hlog1 : 52 ≤ m.log2 := (Nat.le_log2 (Nat.ne_of_gt hm)).mpr h1
    have hlog2 : m.log2 < 53 := (Nat.log2_lt (Nat.ne_of_gt hm)).mpr h2
    have heq53 : m.log2 + 1 = Format.binary64.mantissaBits := by change m.log2 + 1 = 53; omega
    simp only [show ¬(2 ^ Format.binary64.exponentBits ≤ (e + 1075).toNat + 1) by
      change ¬(2048 ≤ (e + 1075).toNat + 1); omega, heq53, ↓reduceIte]
    rw [f64IsFinite_iff_exp_lt, f64Exp_packComponents, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]; omega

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
    change (e + 1023 + 52).toNat = _; congr 1; omega
  by_cases hinf : 2 ^ Format.binary64.exponentBits ≤
      (e + ↑Format.binary64.exponentBias + ↑Format.binary64.mantissaBitsWithoutImplicit).toNat + 1
  · simp only [hinf, ↓reduceIte] at hfin; rw [f64IsFinite_packedInfinity] at hfin; cases hfin
  · simp only [hinf, ↓reduceIte]
    have hbi_lt : (e + 1075).toNat < 2047 := by
      change ¬(2048 ≤ _) at hinf; rw [hbi_eq] at hinf; omega
    rcases hcanon with ⟨rfl, hmlt⟩ | ⟨hmge, hmlt, hege⟩
    · have hlog : m.log2 < 52 := (Nat.log2_lt (Nat.ne_of_gt hm)).mpr hmlt
      have hne53 : ¬(m.log2 + 1 = Format.binary64.mantissaBits) := by change m.log2 + 1 ≠ 53; omega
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
      simp only [beq_self_eq_true, ↓reduceIte]; cases s <;> simp [signRat] <;> grind
    · have hlog1 : 52 ≤ m.log2 := (Nat.le_log2 (Nat.ne_of_gt hm)).mpr hmge
      have hlog2 : m.log2 < 53 := (Nat.log2_lt (Nat.ne_of_gt hm)).mpr hmlt
      have heq53 : m.log2 + 1 = Format.binary64.mantissaBits := by change m.log2 + 1 = 53; omega
      simp only [heq53, ↓reduceIte, show ¬(m < 2 ^ 52) by omega, hbi_eq]
      have hbi_pos : 1 ≤ (e + 1075).toNat := by omega
      have he_eq : f64Exp (UnpackedFloat.packComponents .binary64 s
          (BitVec.ofNat 11 (e + 1075).toNat) (BitVec.ofNat 52 m)) = (e + 1075).toNat := by
        rw [f64Exp_packComponents, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hm_eq : f64Mant (UnpackedFloat.packComponents .binary64 s
          (BitVec.ofNat 11 (e + 1075).toNat) (BitVec.ofNat 52 m)) = m - 2 ^ 52 := by
        rw [f64Mant_packComponents, BitVec.toNat_ofNat]
        have h2 : 2 ^ 53 = 2 ^ 52 + 2 ^ 52 := by omega
        conv => lhs; rw [show m = (m - 2 ^ 52) + 2 ^ 52 by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hne0 : ((e + 1075).toNat == 0) = false := by simp [beq_eq_false_iff_ne]; omega
      refine ⟨?_, f64Sign_packComponents .., ?_, he_eq, hm_eq⟩
      · unfold f64ValRat f64MagRat; rw [f64Sign_packComponents, he_eq, hm_eq]
        simp only [hne0, Bool.false_eq_true, ↓reduceIte]
        rw [show 2 ^ 52 + (m - 2 ^ 52) = m by omega,
          show ((e + 1075).toNat : Int) - 1075 = e by omega]
        cases s <;> simp [signRat] <;> grind
      · unfold f64UlpRat; rw [he_eq]; simp only [hne0, Bool.false_eq_true, ↓reduceIte]
        congr 1; omega

theorem targetExponent_b64 (m : Nat) (e : Int) :
    Format.binary64.targetExponent (totalExponent m e) = max (↑m.log2 + e - 52) (-1074) := by
  dsimp only [Format.targetExponent, totalExponent, Format.minExponent, Format.mantissaBits,
    Format.binary64]; omega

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
  have he₁_eq : e₁ = te₀ := by dsimp only [e₁, sh]; omega
  have he₁_ge : -1074 ≤ e₁ := by rw [he₁_eq]; dsimp only [te₀]; rw [targetExponent_b64]; omega
  have hem₁_mant : em₁.mantissa = m / 2 ^ sh := by
    dsimp only [em₁]; rw [shiftRight_mantissa, ofMantissaAndAccuracy_mant]
  have hm_lt53 : em₁.mantissa < 2 ^ 53 := by
    rw [hem₁_mant]; rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp
    · have hlog : m < 2 ^ (m.log2 + 1) := Nat.lt_log2_self
      have hsh_ge : m.log2 + 1 ≤ sh + 53 := by
        have hte : (m.log2 : Int) + e - 52 ≤ te₀ := by
          dsimp only [te₀]; rw [targetExponent_b64]; omega
        dsimp only [sh]; omega
      have hpow : 2 ^ (m.log2 + 1) ≤ 2 ^ (sh + 53) := Nat.pow_le_pow_right (by omega) hsh_ge
      have hmul : 2 ^ (sh + 53) = 2 ^ sh * 2 ^ 53 := Nat.pow_add 2 sh 53
      exact Nat.div_lt_of_lt_mul (by rw [← hmul]; exact Nat.lt_of_lt_of_le hlog hpow)
  have hm_ge52 : e₁ > -1074 → 2 ^ 52 ≤ em₁.mantissa := fun hgt => by
    rw [hem₁_mant]
    have hte_eq : te₀ = (m.log2 : Int) + e - 52 := by
      rw [he₁_eq] at hgt; dsimp only [te₀] at hgt ⊢; rw [targetExponent_b64] at hgt ⊢; omega
    have hmpos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · rw [Nat.log2_zero] at hte_eq; dsimp only [te₀] at hle hte_eq; omega
      · exact h
    have hsh_eq : sh = m.log2 - 52 ∧ 52 ≤ m.log2 := by dsimp only [sh]; omega
    have hmul : 2 ^ 52 * 2 ^ sh = 2 ^ m.log2 := by rw [← Nat.pow_add]; congr 1; omega
    exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos sh)).mpr
      (by rw [hmul]; exact Nat.log2_self_le (Nat.ne_of_gt hmpos))
  have hr_le : em₁.roundedMantissa ≤ 2 ^ 53 := by
    unfold UnpackedFloat.ExtendedMantissa.roundedMantissa
    cases em₁.accuracy with
    | exact => simp [UnpackedFloat.Accuracy.roundToNearestEven]; omega
    | inexact o => cases o <;> simp [UnpackedFloat.Accuracy.roundToNearestEven] <;> omega
  have hr_ge : em₁.mantissa ≤ em₁.roundedMantissa := by
    unfold UnpackedFloat.ExtendedMantissa.roundedMantissa
    cases em₁.accuracy with
    | exact => simp [UnpackedFloat.Accuracy.roundToNearestEven]
    | inexact o => cases o <;> simp [UnpackedFloat.Accuracy.roundToNearestEven] <;> omega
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
      · have := hm_ge52 hgt; have := Nat.two_pow_pos 52; omega
      · omega
    have hsh2 : UnpackedFloat.shiftToTargetExponent .binary64 r e₁ .exact =
        (UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy 0 .exact, -1074) := by
      rw [hr0, he₁_min]
      dsimp only [UnpackedFloat.shiftToTargetExponent, UnpackedFloat.shiftToExponent]
      rw [targetExponent_b64, Nat.log2_zero,
        show max (((0 : Nat) : Int) + (-1074) - 52) (-1074) = -1074 by omega,
        Int.sub_self, Int.toNat_zero, Int.ofNat_zero, Int.add_zero]; rfl
    rw [hsh2]; dsimp only [UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy]
    simp only [↓reduceDIte]
    have ⟨_, hv, hs, he0, _⟩ := pack_zero_props s
    have hne53 : r ≠ 2 ^ 53 := by have := Nat.two_pow_pos 53; omega
    refine ⟨by rw [hv, hr0]; simp, hs, fun _ => by unfold f64UlpRat; rw [he0, he₁_min]; rfl,
      fun hc => absurd hc hne53⟩
  · by_cases hcarry : r = 2 ^ 53
    · have hsh2 : UnpackedFloat.shiftToTargetExponent .binary64 r e₁ .exact =
          (UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy (2 ^ 52) .exact, e₁ + 1) := by
        dsimp only [UnpackedFloat.shiftToTargetExponent, UnpackedFloat.shiftToExponent]
        rw [targetExponent_b64, hcarry, Nat.log2_two_pow,
          show max (((53 : Nat) : Int) + e₁ - 52) (-1074) = e₁ + 1 by omega,
          show (e₁ + 1 - e₁).toNat = 1 by omega]
        change (UnpackedFloat.ExtendedMantissa.shiftRightOne
            (UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy (2 ^ 53) .exact),
            e₁ + (1 : Nat)) = _
        rw [show (2 ^ 53 : Nat) = 2 ^ 52 * 2 by rw [Nat.pow_succ]]
        simp [UnpackedFloat.ExtendedMantissa.shiftRightOne,
          UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy]
      rw [hsh2] at hfin ⊢
      dsimp only [UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy] at hfin ⊢
      simp only [Nat.ne_of_gt (Nat.two_pow_pos 52), ↓reduceDIte] at hfin ⊢
      have hcanon : (e₁ + 1 = -1074 ∧ 2 ^ 52 < 2 ^ 52) ∨
          (2 ^ 52 ≤ 2 ^ 52 ∧ 2 ^ 52 < 2 ^ 53 ∧ -1074 ≤ e₁ + 1) :=
        Or.inr ⟨Nat.le_refl _, Nat.pow_lt_pow_right (by omega) (by omega), by omega⟩
      have ⟨hv, hs, hulp, hexp, hmant⟩ :=
        pack_canonical_fields s (2 ^ 52) (e₁ + 1) (Nat.two_pow_pos 52) hcanon hfin
      simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_self] at hexp hmant
      refine ⟨by rw [hv, pow2Z_add_one, hcarry, Nat.pow_succ, Rat.natCast_mul]; grind, hs,
        fun hlt => by omega, fun _ => ⟨hulp, by omega, hmant⟩⟩
    · have hr_lt53 : r < 2 ^ 53 := by omega
      have hlog_le : r.log2 ≤ 52 := by
        have := (Nat.log2_lt (Nat.ne_of_gt hrpos)).mpr hr_lt53; omega
      have hte2 : Format.binary64.targetExponent (totalExponent r e₁) = e₁ := by
        rw [targetExponent_b64]
        by_cases hgt : e₁ > -1074
        · have hlog52 : 52 ≤ r.log2 :=
            (Nat.le_log2 (Nat.ne_of_gt hrpos)).mpr (Nat.le_trans (hm_ge52 hgt) hr_ge)
          omega
        · omega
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
          · have := hm_ge52 hgt; omega
          · omega
        · right; exact ⟨by omega, hr_lt53, he₁_ge⟩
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
  calc pow2Z e / 2 = pow2Z (-1) * pow2Z e := by rw [pow2Z_neg_one]; grind
    _ = (pow2Z (-53) * pow2Z ((52 : Nat) : Int)) * pow2Z e := by rw [h1]
    _ = _ := by grind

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
    · dsimp only [w', signRat]; rw [f64ValRat_neg,
        show f64ValRat w - (-1) * x = -(-f64ValRat w - x) by grind, rat_abs_neg]
    · dsimp only [w', signRat]; grind
  have hdist_z : (f64ValRat z - signRat s * x).abs =
      ((p1.1.roundedMantissa : Rat) * pow2Z p1.2 - x).abs := by
    rw [hz_val, show signRat s * (p1.1.roundedMantissa : Rat) * pow2Z p1.2 - signRat s * x =
      signRat s * ((p1.1.roundedMantissa : Rat) * pow2Z p1.2 - x) by grind, signRat_mul_abs]
  rw [hdist_z, hdist_w]
  let ew : Int := if f64Exp w' == 0 then -1074 else (f64Exp w' : Int) - 1075
  have hew_ge : -1074 ≤ ew := by
    dsimp only [ew]; by_cases h0 : f64Exp w' == 0
    · simp [h0]
    · have : f64Exp w' ≠ 0 := fun h => h0 (beq_iff_eq.mpr h)
      simp only [h0, Bool.false_eq_true, ↓reduceIte]; omega
  by_cases hge : p1.2 ≤ ew
  · let mw : Nat := if f64Exp w' == 0 then f64Mant w' else 2 ^ 52 + f64Mant w'
    let d : Nat := (ew - p1.2).toNat
    let kw : Int := if f64Sign w' then -((mw * 2 ^ d : Nat) : Int) else ((mw * 2 ^ d : Nat) : Int)
    have hkw : f64ValRat w' = (kw : Rat) * pow2Z p1.2 := by
      have hew_eq : ew = p1.2 + (d : Int) := by dsimp only [d]; omega
      have hmag : f64MagRat w' = ((mw * 2 ^ d : Nat) : Rat) * pow2Z p1.2 := by
        unfold f64MagRat; dsimp only [mw, ew] at hew_eq ⊢
        rw [Rat.natCast_mul, ← pow2Z_ofNat_eq d]
        by_cases h0 : f64Exp w' == 0 <;>
          (simp only [h0, Bool.false_eq_true, ↓reduceIte] at hew_eq ⊢
           rw [hew_eq, pow2Z_add]; grind)
      unfold f64ValRat; rw [hmag]; dsimp only [kw]
      cases f64Sign w' <;> simp [Rat.intCast_neg, Rat.intCast_natCast] <;> grind
    rw [hkw]; exact roundedMantissa_nearest_int hbr1 kw
  · have hx_ge : ((2 ^ 52 : Nat) : Rat) * pow2Z p1.2 ≤ x := by
      have := AccBracket_lower hbr1
      have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (hm_ge52 (by omega)))
        (Rat.le_of_lt (pow2Z_pos p1.2)); grind
    have hmlt := f64Mant_lt w'
    have hpow53 : 2 ^ 53 = 2 ^ 52 + 2 ^ 52 := by omega
    have hmag_le : f64MagRat w' ≤ ((2 ^ 53 - 1 : Nat) : Rat) * pow2Z (p1.2 - 1) := by
      have hpow_le := pow2Z_le_of_le (show ew ≤ p1.2 - 1 by omega)
      unfold f64MagRat; dsimp only [ew] at hpow_le
      by_cases h0 : f64Exp w' == 0
      · simp only [h0, ↓reduceIte] at hpow_le ⊢
        have := Rat.mul_le_mul_of_nonneg_right
          (Rat.natCast_le_natCast.mpr (show f64Mant w' ≤ 2 ^ 53 - 1 by omega))
          (Rat.le_of_lt (pow2Z_pos (-1074)))
        have := Rat.mul_le_mul_of_nonneg_left hpow_le (Rat.natCast_nonneg (a := 2 ^ 53 - 1)); grind
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hpow_le ⊢
        have := Rat.mul_le_mul_of_nonneg_right
          (Rat.natCast_le_natCast.mpr (show 2 ^ 52 + f64Mant w' ≤ 2 ^ 53 - 1 by omega))
          (Rat.le_of_lt (pow2Z_pos ((f64Exp w' : Int) - 1075)))
        have := Rat.mul_le_mul_of_nonneg_left hpow_le (Rat.natCast_nonneg (a := 2 ^ 53 - 1)); grind
    have hw_le : f64ValRat w' ≤ ((2 ^ 53 - 1 : Nat) : Rat) * pow2Z (p1.2 - 1) := by
      have := rat_le_abs (f64ValRat w'); rw [f64ValRat_abs] at this; grind
    have h53_eq : ((2 ^ 53 - 1 : Nat) : Rat) * pow2Z (p1.2 - 1) =
        ((2 ^ 52 : Nat) : Rat) * pow2Z p1.2 - pow2Z p1.2 / 2 := by
      rw [pow2Z_sub_one]; have := Nat.two_pow_pos 52
      have : ((2 ^ 53 - 1 : Nat) : Rat) + 1 = 2 * ((2 ^ 52 : Nat) : Rat) := by
        rw [show (1 : Rat) = ((1 : Nat) : Rat) from rfl, ← Rat.natCast_add,
          show 2 ^ 53 - 1 + 1 = 2 * 2 ^ 52 by omega, Rat.natCast_mul]; rfl
      grind
    have := rat_neg_le_abs (f64ValRat w' - x); have := roundedMantissa_err_le_half hbr1; grind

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
  unfold MixedRnErr; rw [hz_val, signRat_mul_abs,
    show signRat s * (p1.1.roundedMantissa : Rat) * pow2Z p1.2 - signRat s * x =
      signRat s * ((p1.1.roundedMantissa : Rat) * pow2Z p1.2 - x) by grind, signRat_mul_abs]
  have herr := roundedMantissa_err_le_half hbr1
  by_cases hgt : p1.2 > -1074
  · have hx_ge : ((2 ^ 52 : Nat) : Rat) * pow2Z p1.2 ≤ x := by
      have := AccBracket_lower hbr1
      have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (hm_ge52 hgt))
        (Rat.le_of_lt (pow2Z_pos p1.2)); grind
    have hxabs : x.abs = x := by rw [rat_abs_eq]; simp [AccBracket_nonneg hbr1]
    have := Rat.mul_le_mul_of_nonneg_left hx_ge (Rat.le_of_lt u64_pos)
    have := Rat.le_of_lt eta64_pos; rw [hxabs]; rw [half_pow2Z_eq_u64] at herr; grind
  · rw [show p1.2 = -1074 by omega] at herr
    have hhalf : pow2Z (-1074) / 2 = eta64 := by unfold eta64; rw [← pow2Z_sub_one]; congr 1
    have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (rat_abs_nonneg x); rw [hhalf] at herr; grind

theorem log2_mul_two_pow {n : Nat} (hn : 0 < n) :
    ∀ k : Nat, (n * 2 ^ k).log2 = n.log2 + k
  | 0 => by simp
  | k + 1 => by
    have hp := Nat.mul_pos hn (Nat.two_pow_pos k)
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (n * 2 ^ k) 2,
      Nat.log2_two_mul (Nat.ne_of_gt hp), log2_mul_two_pow hn k]; omega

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
    dsimp only [te₀]; rw [targetExponent_b64, targetExponent_b64, hlog]; congr 1; omega
  have hle' : e' ≤ Format.binary64.targetExponent (totalExponent m' e') := by
    rw [hte']; dsimp only [e', shL]; omega
  have hval_eq : (m' : Rat) * pow2Z e' = (m : Rat) * pow2Z e := by
    dsimp only [m', e']; rw [Rat.natCast_mul, ← pow2Z_ofNat_eq shL]
    have h1 : pow2Z (shL : Int) * pow2Z (e - (shL : Int)) = pow2Z e := by
      rw [← pow2Z_add]; congr 1; omega
    calc (m : Rat) * pow2Z (shL : Int) * pow2Z (e - (shL : Int))
        = (m : Rat) * (pow2Z (shL : Int) * pow2Z (e - (shL : Int))) := by grind
      _ = (m : Rat) * pow2Z e := by rw [h1]
  have hround_eq : UnpackedFloat.round .binary64 s m e =
      UnpackedFloat.roundWithAccuracy .binary64 s m' e' .exact := by
    dsimp only [UnpackedFloat.round, UnpackedFloat.decreaseExponent, te₀, m', e', shL]
    rw [Nat.shiftLeft_eq]
  have hbr' : AccBracket m' e' .exact ((m : Rat) * pow2Z e) := hval_eq.symm
  have hassoc : signRat s * ((m : Rat) * pow2Z e) = signRat s * (m : Rat) * pow2Z e := by grind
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
    rw [hz_val, show signRat s * (p1.1.roundedMantissa : Rat) * pow2Z p1.2 -
      signRat s * (m : Rat) * pow2Z e =
      signRat s * ((p1.1.roundedMantissa : Rat) * pow2Z p1.2 - (m : Rat) * pow2Z e) by grind,
      signRat_mul_abs]
  have hnorm_abs : (signRat s * (m : Rat) * pow2Z e).abs = (m : Rat) * pow2Z e := by
    rw [← hassoc, signRat_mul_abs, rat_abs_eq]
    simp [Rat.mul_nonneg (Rat.natCast_nonneg (a := m)) (Rat.le_of_lt (pow2Z_pos e))]
  rw [hdist, hnorm_abs]
  by_cases hgt : p1.2 > -1074
  · have hx_ge : ((2 ^ 52 : Nat) : Rat) * pow2Z p1.2 ≤ (m : Rat) * pow2Z e := by
      have := AccBracket_lower hbr1
      have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (hm_ge52 hgt))
        (Rat.le_of_lt (pow2Z_pos p1.2)); grind
    have herr := roundedMantissa_err_le_half hbr1
    have := Rat.mul_le_mul_of_nonneg_left hx_ge (Rat.le_of_lt u64_pos)
    rw [half_pow2Z_eq_u64] at herr; grind
  · have hte_ge : -1074 ≤ te₀ := by dsimp only [te₀]; rw [targetExponent_b64]; omega
    have hte_min : te₀ = -1074 := by
      have : p1.2 = te₀ := by
        dsimp only [p1, UnpackedFloat.shiftToTargetExponent, UnpackedFloat.shiftToExponent]
        rw [hte']; omega
      omega
    have he'_min : e' = -1074 := by dsimp only [e', shL]; rw [hte_min]; omega
    have hp1_exact :
        p1 = (UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy m' .exact, -1074) := by
      dsimp only [p1, UnpackedFloat.shiftToTargetExponent, UnpackedFloat.shiftToExponent]
      rw [hte', hte_min, he'_min, Int.sub_self, Int.toNat_zero, Int.ofNat_zero, Int.add_zero]; rfl
    rw [hp1_exact]; dsimp only
    change ((m' : Rat) * pow2Z (-1074) - (m : Rat) * pow2Z e).abs ≤ _
    rw [← he'_min, hval_eq, show (m : Rat) * pow2Z e - (m : Rat) * pow2Z e = 0 by grind, rat_abs_eq]
    simp; exact Rat.mul_nonneg (Rat.le_of_lt u64_pos)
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
    have hpos : 0 < (-m).toNat := by omega
    have hm_eq : signRat .negative * ((-m).toNat : Rat) * pow2Z e = (m : Rat) * pow2Z e := by
      have h2 : ((-m).toNat : Rat) = -(m : Rat) := by
        rw [← Rat.intCast_natCast, show (((-m).toNat : Nat) : Int) = -m by omega, Rat.intCast_neg]
      rw [h2]; unfold signRat; grind
    have h := round_props (s := .negative) (e := e) hpos hfin; rwa [hm_eq] at h
  · by_cases h0 : m = 0
    · subst h0; rw [show compare (0 : Int) 0 = .eq from rfl] at hfin ⊢
      have ⟨_, hzval, _, _, _⟩ := pack_zero_props zs
      rw [show ((0 : Int) : Rat) * pow2Z e = 0 by simp]
      refine ⟨⟨hfin, fun _ _ => by
          rw [hzval, show (0 : Rat) - 0 = 0 by grind, rat_abs_eq]
          simp only [Rat.le_refl, ↓reduceIte]; exact rat_abs_nonneg _⟩,
        by unfold MixedRnErr; rw [hzval, show (0 : Rat) - 0 = 0 by grind, rat_abs_eq]
           simp; have := eta64_pos; grind,
        fun _ => by rw [hzval, show (0 : Rat) - 0 = 0 by grind, rat_abs_eq]; simp⟩
    · rw [show compare m 0 = .gt by
        simp [Ord.compare, compareOfLessAndEq, show ¬(m < 0) by omega, h0]] at hfin ⊢
      have hpos : 0 < m.toNat := by omega
      have hm_eq : signRat .positive * (m.toNat : Rat) * pow2Z e = (m : Rat) * pow2Z e := by
        have h2 : (m.toNat : Rat) = (m : Rat) := by
          rw [← Rat.intCast_natCast, show ((m.toNat : Nat) : Int) = m by omega]
        rw [h2]; unfold signRat; grind
      have h := round_props (s := .positive) (e := e) hpos hfin; rwa [hm_eq] at h

theorem isNearestF64_exact {z : BitVec 64} (hfin : f64IsFinite z = true) :
    IsNearestF64 (f64ValRat z) z :=
  ⟨hfin, fun _ _ => by
    rw [show f64ValRat z - f64ValRat z = 0 by grind, rat_abs_eq]
    simp only [Rat.le_refl, ↓reduceIte]; exact rat_abs_nonneg _⟩

theorem mixedRnErr_exact (x : Rat) : MixedRnErr u64 eta64 x x := by
  unfold MixedRnErr; rw [show x - x = 0 by grind, rat_abs_eq]; simp
  have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (rat_abs_nonneg x)
  have := Rat.le_of_lt eta64_pos; grind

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
    rw [← pow2Z_add]; congr 1; omega
  calc (m : Rat) * pow2Z ((e - e₀).toNat : Int) * pow2Z e₀
      = (m : Rat) * (pow2Z ((e - e₀).toNat : Int) * pow2Z e₀) := by grind
    _ = (m : Rat) * pow2Z e := by rw [heq]

end

end LeanQbe.T.Examples.NumOpt.Spec
