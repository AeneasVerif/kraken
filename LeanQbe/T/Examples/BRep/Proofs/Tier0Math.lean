/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.Tier0
import LeanQbe.T.Examples.BRep.Proofs.CRealBridge
import LeanQbe.T.Examples.BRep.Proofs.Set3Math
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import Init.Data.BitVec.Lemmas
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Pure Mathematical Soundness for Tier -1 / Tier 0 B-Rep Filters (`BRep/Proofs/Tier0Math.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`, zero `bv_decide`, zero `native_decide`) mathematical
soundness lemmas supporting `BRep/Proofs/Tier0Wp.lean`:
1. IEEE-754 `binary64` monotonic `u64` order-key bijection (`keyToF64Bits_f64BitsToKey`,
   `f64BitsToKey_keyToF64Bits`) and strict order isomorphism (`key_le_iff_rat_le`,
   `key_lt_iff_rat_lt`).
2. Order-key AABB (`ivbox3Keys_overlaps_false_sound`, `ivbox3Keys_union_sound`) and 14-DOP
   (`dop14_disjoint_sound`) culling soundness.
3. Pure-GPR 60-bit shared-exponent ball (`Fb64`) arithmetic soundness: indeterminate, sign
   certification, negation, right-shift / left-shift rounding, aligned & far-exponent addition,
   multiplication, tight non-negative squaring, and order-key interval conversion.
4. Exact 128-bit magnitude-comparison sign soundness for `orient2d`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref

/-! ## 1. Private `dyadicVal` & `BitVec 64` Helpers -/

private theorem dyadicVal_pos_of_pos {m : Int} (hm : 0 < m) (e : Int) :
    (0 : Rat) < dyadicVal m e := by
  rw [dyadicVal_eq_zpow]
  exact Rat.mul_pos (Rat.intCast_pos.mpr hm) (Rat.zpow_pos (by decide))

private theorem dyadicVal_nonneg_of_nonneg {m : Int} (hm : 0 ≤ m) (e : Int) :
    (0 : Rat) ≤ dyadicVal m e := by
  rw [dyadicVal_eq_zpow]
  exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr hm) (Rat.le_of_lt (Rat.zpow_pos (by decide)))

private theorem dyadicVal_neg_mant (m e : Int) :
    dyadicVal (-m) e = -dyadicVal m e := by
  rw [dyadicVal_eq_zpow, dyadicVal_eq_zpow, Rat.intCast_neg]; grind

private theorem dyadicVal_add_same_exp (m1 m2 e : Int) :
    dyadicVal m1 e + dyadicVal m2 e = dyadicVal (m1 + m2) e := by
  rw [dyadicVal_eq_zpow, dyadicVal_eq_zpow, dyadicVal_eq_zpow, Rat.intCast_add]; grind

private theorem dyadicVal_sub_same_exp (m1 m2 e : Int) :
    dyadicVal m1 e - dyadicVal m2 e = dyadicVal (m1 - m2) e := by
  rw [dyadicVal_eq_zpow, dyadicVal_eq_zpow, dyadicVal_eq_zpow, Rat.intCast_sub]; grind

private theorem dyadicVal_mono_mant {m1 m2 : Int} (h : m1 ≤ m2) (e : Int) :
    dyadicVal m1 e ≤ dyadicVal m2 e := by
  rw [dyadicVal_eq_zpow, dyadicVal_eq_zpow]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr h)
    (Rat.le_of_lt (Rat.zpow_pos (by decide)))

private theorem dyadicVal_strictMono_mant {m1 m2 : Int} (h : m1 < m2) (e : Int) :
    dyadicVal m1 e < dyadicVal m2 e := by
  rw [dyadicVal_eq_zpow, dyadicVal_eq_zpow]
  exact Rat.mul_lt_mul_of_pos_right (Rat.intCast_lt_intCast.mpr h) (Rat.zpow_pos (by decide))

private theorem dyadicVal_mono_exp {m : Int} (hm : 0 ≤ m) {e1 e2 : Int} (he : e1 ≤ e2) :
    dyadicVal m e1 ≤ dyadicVal m e2 := by
  rw [dyadicVal_eq_zpow, dyadicVal_eq_zpow]
  have hz : (2 : Rat) ^ e1 ≤ (2 : Rat) ^ e2 := by
    have hdiff : e2 = e1 + ((e2 - e1).toNat : Int) := by omega
    rw [hdiff, Rat.zpow_add (by decide), Rat.zpow_natCast]
    have hge1 : (1 : Rat) ≤ (2 : Rat) ^ (e2 - e1).toNat := by
      have hnat : 1 ≤ 2 ^ (e2 - e1).toNat := Nat.one_le_two_pow
      simpa [Rat.natCast_pow] using Rat.natCast_le_natCast.mpr hnat
    have := Rat.mul_le_mul_of_nonneg_left hge1 (Rat.le_of_lt (Rat.zpow_pos (a := (2 : Rat))
      (by decide) (n := e1)))
    rwa [Rat.mul_one] at this
  exact Rat.mul_le_mul_of_nonneg_left hz (Rat.intCast_nonneg.mpr hm)

private theorem dyadicVal_shift_int (m : Int) (s : Nat) (e : Int) :
    dyadicVal (m * ((2 ^ s : Nat) : Int)) e = dyadicVal m (e + (s : Int)) := by
  rw [dyadicVal_eq_zpow, dyadicVal_eq_zpow, Rat.intCast_mul, Rat.intCast_natCast, Rat.natCast_pow]
  have h2 : ((2 : Nat) : Rat) = (2 : Rat) := rfl
  rw [h2, ← Rat.zpow_natCast, Rat.zpow_add (by decide)]
  grind

private theorem dyadicVal_abs (m e : Int) :
    (dyadicVal m e).abs = dyadicVal (m.natAbs : Int) e := by
  by_cases hm : 0 ≤ m
  · have hnat : (m.natAbs : Int) = m := by omega
    rw [hnat, Rat.abs_of_nonneg (dyadicVal_nonneg_of_nonneg hm e)]
  · have hnat : (m.natAbs : Int) = -m := by omega
    have hle : dyadicVal m e ≤ 0 := by
      have := dyadicVal_mono_mant (show m ≤ 0 by omega) e
      rwa [dyadicVal_zero] at this
    rw [hnat, dyadicVal_neg_mant, Rat.abs_of_nonpos hle]

private theorem nat_xor_two_pow_63_of_lt {n : Nat} (hn : n < 2 ^ 63) :
    n ^^^ 2 ^ 63 = n + 2 ^ 63 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hi : i < 63
  · have hne : decide (63 = i) = false := by simp; omega
    rw [hne, Bool.xor_false]
    have hsplit : 2 ^ 63 = 2 * 2 ^ (62 - i) * 2 ^ i := by
      rw [Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_succ']
      congr 1; omega
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    rw [hsplit, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
    have hmod : (n / 2 ^ i + 2 * 2 ^ (62 - i)) % 2 = (n / 2 ^ i) % 2 := by omega
    rw [Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod, hmod]
  · by_cases heq : i = 63
    · subst heq
      simp only [decide_true, Bool.xor_true, Nat.testBit, Nat.shiftRight_eq_div_pow]
      have h1 : n / 2 ^ 63 = 0 := Nat.div_eq_of_lt hn
      have h2 : (n + 2 ^ 63) / 2 ^ 63 = 1 := by
        have := Nat.add_div_right n (Nat.two_pow_pos 63)
        rw [this, h1]
      rw [h1, h2]; decide
    · have hgt : 63 < i := by omega
      have hne : decide (63 = i) = false := by simp; omega
      rw [hne, Bool.xor_false]
      have hpow : 2 ^ 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      have h1 : n < 2 ^ i := by omega
      have h2 : n + 2 ^ 63 < 2 ^ i := by omega
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2]

private theorem bv64_xor_msb_toNat (u : BitVec 64) :
    (u ^^^ 0x8000000000000000#64).toNat =
      if u.toNat < 2 ^ 63 then u.toNat + 2 ^ 63 else u.toNat - 2 ^ 63 := by
  rw [BitVec.toNat_xor, show (0x8000000000000000#64 : BitVec 64).toNat = 2 ^ 63 by decide]
  by_cases h : u.toNat < 2 ^ 63
  · simp only [h, ↓reduceIte]
    exact nat_xor_two_pow_63_of_lt h
  · simp only [h, ↓reduceIte]
    have hlt : u.toNat < 2 ^ 64 := u.isLt
    let m := u.toNat - 2 ^ 63
    have hm : m < 2 ^ 63 := by omega
    have hu : u.toNat = m + 2 ^ 63 := by omega
    calc
      u.toNat ^^^ 2 ^ 63 = (m + 2 ^ 63) ^^^ 2 ^ 63 := by rw [hu]
      _ = (m ^^^ 2 ^ 63) ^^^ 2 ^ 63 := by rw [nat_xor_two_pow_63_of_lt hm]
      _ = m := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

private theorem bv64_not_toNat (u : BitVec 64) :
    (~~~u).toNat = 2 ^ 64 - 1 - u.toNat := by
  rw [BitVec.toNat_not]

private theorem bv64_and_body_toNat (u : BitVec 64) :
    (u &&& 0x7FFFFFFFFFFFFFFF#64).toNat = u.toNat % 2 ^ 63 := by
  rw [BitVec.toNat_and, show (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 63 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem bv64_and_msb_ne_zero_iff (u : BitVec 64) :
    ((u &&& 0x8000000000000000#64) != 0#64) = decide (2 ^ 63 ≤ u.toNat) := by
  have hbit : (u &&& 0x8000000000000000#64).toNat =
      if 2 ^ 63 ≤ u.toNat then 2 ^ 63 else 0 := by
    rw [BitVec.toNat_and, show (0x8000000000000000#64 : BitVec 64).toNat = 2 ^ 63 by decide]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases hi : i = 63
    · subst hi
      simp only [decide_true, Bool.and_true]
      by_cases hge : 2 ^ 63 ≤ u.toNat
      · simp only [hge, ↓reduceIte, Nat.testBit_two_pow, decide_true]
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hlt := u.isLt
        have hd : u.toNat / 2 ^ 63 = 1 := by omega
        rw [hd]; decide
      · simp only [hge, ↓reduceIte, Nat.zero_testBit]
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hd : u.toNat / 2 ^ 63 = 0 := Nat.div_eq_of_lt (by omega)
        rw [hd]; decide
    · have hne : decide (63 = i) = false := by simp; omega
      rw [hne, Bool.and_false]
      split
      · rw [Nat.testBit_two_pow, hne]
      · simp
  by_cases hge : 2 ^ 63 ≤ u.toNat
  · simp only [hge, decide_true, ↓reduceIte] at hbit ⊢
    rw [bne_iff_ne]
    intro h0
    have := congrArg BitVec.toNat h0
    rw [hbit] at this; simp at this
  · simp only [hge, decide_false, ↓reduceIte] at hbit ⊢
    rw [bne_eq_false_iff_eq]
    exact BitVec.eq_of_toNat_eq (by rw [hbit]; rfl)

private theorem bv64_f64SignBit_eq (u : BitVec 64) :
    f64SignBit u = decide (2 ^ 63 ≤ u.toNat) := by
  unfold f64SignBit
  have hlt := u.isLt
  have hsh : (u >>> 63).toNat = u.toNat / 2 ^ 63 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  by_cases hge : 2 ^ 63 ≤ u.toNat
  · simp only [hge, decide_true]
    rw [bne_iff_ne]; intro h0
    have := congrArg BitVec.toNat h0
    rw [hsh] at this; change u.toNat / 2 ^ 63 = 0 at this; omega
  · simp only [hge, decide_false]
    rw [bne_eq_false_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [hsh]; change u.toNat / 2 ^ 63 = 0; omega

private theorem bv64_f64ExpBits_eq (u : BitVec 64) :
    f64ExpBits u = (u.toNat % 2 ^ 63) / 2 ^ 52 := by
  unfold f64ExpBits
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (0x7FF#64 : BitVec 64).toNat = 2 ^ 11 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]
  have hlt := u.isLt
  omega

private theorem bv64_f64FracBits_eq (u : BitVec 64) :
    f64FracBits u = (u.toNat % 2 ^ 63) % 2 ^ 52 := by
  unfold f64FracBits
  rw [BitVec.toNat_and, show (0xFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 52 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

/-! ## 2. IEEE-754 Order-Key Bijection & Strict Monotonicity -/

/-- Left inverse on all canonical non-`-0.0` `binary64` bit patterns (`u ≠ 0x8000000000000000`). -/
public theorem keyToF64Bits_f64BitsToKey (u : BitVec 64)
    (hne : u ≠ 0x8000000000000000#64) :
    keyToF64Bits (f64BitsToKey u) = u := by
  apply BitVec.eq_of_toNat_eq
  have hlt := u.isLt
  have hneN : u.toNat ≠ 2 ^ 63 := fun h =>
    hne (BitVec.eq_of_toNat_eq (by rw [h]; decide))
  unfold f64BitsToKey keyToF64Bits
  by_cases hz : (u &&& 0x7FFFFFFFFFFFFFFF#64) == 0#64
  · simp only [hz, ↓reduceIte, beq_self_eq_true]
    have h0 := congrArg BitVec.toNat (eq_of_beq hz)
    rw [bv64_and_body_toNat] at h0
    change u.toNat % 2 ^ 63 = 0 at h0
    have : u.toNat = 0 := by omega
    rw [this]; rfl
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    have hbodyNz : u.toNat % 2 ^ 63 ≠ 0 := by
      intro h0; apply hz; rw [beq_iff_eq]
      exact BitVec.eq_of_toNat_eq (by rw [bv64_and_body_toNat, h0]; rfl)
    rw [bv64_and_msb_ne_zero_iff]
    by_cases hmsb : 2 ^ 63 ≤ u.toNat
    · simp only [hmsb, decide_true, ↓reduceIte]
      have hnot := bv64_not_toNat u
      have hk_lt : (~~~u).toNat < 2 ^ 63 := by omega
      have h1 : ((~~~u) == 0x8000000000000000#64) = false := by
        rw [beq_eq_false_iff_ne]; intro heq
        have := congrArg BitVec.toNat heq; rw [hnot] at this
        change 2 ^ 64 - 1 - u.toNat = 2 ^ 63 at this; omega
      have h2 : ((~~~u &&& 0x8000000000000000#64) != 0#64) = false := by
        rw [bv64_and_msb_ne_zero_iff]; simp; omega
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      rw [bv64_not_toNat, hnot]; omega
    · simp only [hmsb, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hxor := bv64_xor_msb_toNat u
      have hult : u.toNat < 2 ^ 63 := by omega
      simp only [hult, ↓reduceIte] at hxor
      have h1 : ((u ^^^ 0x8000000000000000#64) == 0x8000000000000000#64) = false := by
        rw [beq_eq_false_iff_ne]; intro heq
        have := congrArg BitVec.toNat heq; rw [hxor] at this
        change u.toNat + 2 ^ 63 = 2 ^ 63 at this; omega
      have h2 : (((u ^^^ 0x8000000000000000#64) &&& 0x8000000000000000#64) != 0#64) = true := by
        rw [bv64_and_msb_ne_zero_iff, hxor]; simp
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      rw [bv64_xor_msb_toNat, hxor]
      have hge : ¬ (u.toNat + 2 ^ 63 < 2 ^ 63) := by omega
      simp only [hge, ↓reduceIte]; omega

/-- Right inverse on all canonical finite order-keys (`keyIsFinite k = true`). -/
public theorem f64BitsToKey_keyToF64Bits (k : BitVec 64) (hk : keyIsFinite k = true) :
    f64BitsToKey (keyToF64Bits k) = k := by
  unfold keyIsFinite at hk
  rw [Bool.and_eq_true] at hk
  have hne : k ≠ 0x7FFFFFFFFFFFFFFF#64 := bne_iff_ne.mp hk.1
  have hneN : k.toNat ≠ 2 ^ 63 - 1 := fun h =>
    hne (BitVec.eq_of_toNat_eq (by rw [h]; decide))
  have hlt := k.isLt
  apply BitVec.eq_of_toNat_eq
  unfold keyToF64Bits f64BitsToKey
  by_cases hmid : k == 0x8000000000000000#64
  · simp only [hmid, ↓reduceIte]
    have hkeq := congrArg BitVec.toNat (eq_of_beq hmid)
    rw [hkeq]; decide
  · simp only [hmid, Bool.false_eq_true, ↓reduceIte]
    have hneMid : k.toNat ≠ 2 ^ 63 := fun h =>
      hmid (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (by rw [h]; decide)))
    rw [bv64_and_msb_ne_zero_iff]
    by_cases hmsb : 2 ^ 63 ≤ k.toNat
    · simp only [hmsb, decide_true, ↓reduceIte]
      have hxor := bv64_xor_msb_toNat k
      have hnlt : ¬ k.toNat < 2 ^ 63 := by omega
      simp only [hnlt, ↓reduceIte] at hxor
      have h1 : (((k ^^^ 0x8000000000000000#64) &&& 0x7FFFFFFFFFFFFFFF#64) == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro heq
        have := congrArg BitVec.toNat heq; rw [bv64_and_body_toNat, hxor] at this
        change (k.toNat - 2 ^ 63) % 2 ^ 63 = 0 at this; omega
      have h2 : (((k ^^^ 0x8000000000000000#64) &&& 0x8000000000000000#64) != 0#64) = false := by
        rw [bv64_and_msb_ne_zero_iff, hxor]; simp; omega
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      rw [bv64_xor_msb_toNat, hxor]
      have hlt' : k.toNat - 2 ^ 63 < 2 ^ 63 := by omega
      simp only [hlt', ↓reduceIte]; omega
    · simp only [hmsb, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hnot := bv64_not_toNat k
      have h1 : ((~~~k &&& 0x7FFFFFFFFFFFFFFF#64) == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro heq
        have := congrArg BitVec.toNat heq; rw [bv64_and_body_toNat, hnot] at this
        change (2 ^ 64 - 1 - k.toNat) % 2 ^ 63 = 0 at this; omega
      have h2 : ((~~~k &&& 0x8000000000000000#64) != 0#64) = true := by
        rw [bv64_and_msb_ne_zero_iff, hnot]; simp; omega
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      rw [bv64_not_toNat, hnot]; omega

/-- Unsigned IEEE-754 magnitude as a function of the 63-bit payload `body = bexp * 2^52 + frac`. -/
private def f64MagOfBody (body : Nat) : Rat :=
  let bexp := body / 2 ^ 52
  let frac := body % 2 ^ 52
  if bexp == 0 then
    dyadicVal (Int.ofNat frac) (-1074)
  else
    dyadicVal (Int.ofNat ((1 <<< 52) + frac)) (Int.ofNat bexp - 1075)

private theorem f64BitsToRat_eq_body (u : BitVec 64) :
    f64BitsToRat u =
      if 2 ^ 63 ≤ u.toNat then -f64MagOfBody (u.toNat % 2 ^ 63)
      else f64MagOfBody (u.toNat % 2 ^ 63) := by
  unfold f64BitsToRat f64MagOfBody
  rw [bv64_f64SignBit_eq, bv64_f64ExpBits_eq, bv64_f64FracBits_eq]
  by_cases h : 2 ^ 63 ≤ u.toNat <;> simp [h]

private theorem f64MagOfBody_zero : f64MagOfBody 0 = 0 := by
  unfold f64MagOfBody
  simp only [Nat.zero_div, Nat.zero_mod, beq_self_eq_true, ↓reduceIte]
  exact dyadicVal_zero (-1074)

private theorem f64MagOfBody_pos {body : Nat} (hpos : 0 < body) :
    (0 : Rat) < f64MagOfBody body := by
  unfold f64MagOfBody
  by_cases h0 : body / 2 ^ 52 == 0
  · simp only [h0, ↓reduceIte, Int.ofNat_eq_natCast]
    have hd : body / 2 ^ 52 = 0 := eq_of_beq h0
    have hfrac : 0 < body % 2 ^ 52 := by omega
    exact dyadicVal_pos_of_pos (by omega) (-1074)
  · simp only [h0, Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast]
    exact dyadicVal_pos_of_pos (by change (0 : Int) < (2 ^ 52 + body % 2 ^ 52 : Nat); omega) _

private theorem f64MagOfBody_strictMono {b1 b2 : Nat} (hlt : b1 < b2) :
    f64MagOfBody b1 < f64MagOfBody b2 := by
  unfold f64MagOfBody
  let e1 := b1 / 2 ^ 52; let f1 := b1 % 2 ^ 52
  let e2 := b2 / 2 ^ 52; let f2 := b2 % 2 ^ 52
  have hf1 : f1 < 2 ^ 52 := Nat.mod_lt b1 (by omega)
  have hf2 : f2 < 2 ^ 52 := Nat.mod_lt b2 (by omega)
  have he12 : e1 ≤ e2 := Nat.div_le_div_right (Nat.le_of_lt hlt)
  have hsh52 : (1 <<< 52 : Nat) = 2 ^ 52 := by decide
  by_cases heq : e1 = e2
  · have hflt : f1 < f2 := by omega
    by_cases he0 : e1 = 0
    · have he20 : e2 = 0 := by omega
      simp only [show b1 / 2 ^ 52 = 0 from he0, show b2 / 2 ^ 52 = 0 from he20,
        beq_self_eq_true, ↓reduceIte, Int.ofNat_eq_natCast]
      exact dyadicVal_strictMono_mant (by omega) (-1074)
    · have h1 : (b1 / 2 ^ 52 == 0) = false := by rw [beq_eq_false_iff_ne]; exact he0
      simp only [h1, Bool.false_eq_true, ↓reduceIte, show b2 / 2 ^ 52 = b1 / 2 ^ 52 from heq.symm,
        Int.ofNat_eq_natCast]
      exact dyadicVal_strictMono_mant (by omega) _
  · have helt : e1 < e2 := by omega
    have he2nz : (b2 / 2 ^ 52 == 0) = false := by rw [beq_eq_false_iff_ne]; omega
    simp only [he2nz, Bool.false_eq_true, ↓reduceIte, hsh52, Int.ofNat_eq_natCast]
    by_cases he0 : e1 = 0
    · simp only [show b1 / 2 ^ 52 = 0 from he0, beq_self_eq_true, ↓reduceIte]
      have hstep1 : dyadicVal (f1 : Int) (-1074) < dyadicVal ((2 ^ 52 : Nat) : Int) (-1074) :=
        dyadicVal_strictMono_mant (by omega) (-1074)
      have hstep2 : dyadicVal ((2 ^ 52 : Nat) : Int) (-1074) ≤
          dyadicVal ((2 ^ 52 + f2 : Nat) : Int) ((e2 : Int) - 1075) := by
        have hm := dyadicVal_mono_mant
          (show ((2 ^ 52 : Nat) : Int) ≤ ((2 ^ 52 + f2 : Nat) : Int) by omega) (-1074)
        have he := dyadicVal_mono_exp
          (show (0 : Int) ≤ ((2 ^ 52 + f2 : Nat) : Int) by omega)
          (show (-1074 : Int) ≤ (e2 : Int) - 1075 by omega)
        exact Rat.le_trans hm he
      grind
    · have h1 : (b1 / 2 ^ 52 == 0) = false := by rw [beq_eq_false_iff_ne]; exact he0
      simp only [h1, Bool.false_eq_true, ↓reduceIte]
      have hstep1 : dyadicVal ((2 ^ 52 + f1 : Nat) : Int) ((e1 : Int) - 1075) <
          dyadicVal (((2 ^ 52 : Nat) : Int) * ((2 ^ 1 : Nat) : Int)) ((e1 : Int) - 1075) :=
        dyadicVal_strictMono_mant (by omega) _
      have hshift :
          dyadicVal (((2 ^ 52 : Nat) : Int) * ((2 ^ 1 : Nat) : Int)) ((e1 : Int) - 1075) =
            dyadicVal ((2 ^ 52 : Nat) : Int) ((e1 : Int) - 1075 + 1) :=
        dyadicVal_shift_int ((2 ^ 52 : Nat) : Int) 1 ((e1 : Int) - 1075)
      rw [hshift] at hstep1
      have hstep2 : dyadicVal ((2 ^ 52 : Nat) : Int) ((e1 : Int) - 1075 + 1) ≤
          dyadicVal ((2 ^ 52 + f2 : Nat) : Int) ((e2 : Int) - 1075) := by
        have hm := dyadicVal_mono_mant
          (show ((2 ^ 52 : Nat) : Int) ≤ ((2 ^ 52 + f2 : Nat) : Int) by omega)
          ((e1 : Int) - 1075 + 1)
        have he := dyadicVal_mono_exp
          (show (0 : Int) ≤ ((2 ^ 52 + f2 : Nat) : Int) by omega)
          (show (e1 : Int) - 1075 + 1 ≤ (e2 : Int) - 1075 by omega)
        exact Rat.le_trans hm he
      grind

private theorem keyToRat_eval (k : BitVec 64) (hk : keyIsFinite k = true) :
    (k.toNat < 2 ^ 63 - 1 ∧ keyToRat k = -f64MagOfBody (2 ^ 63 - 1 - k.toNat) ∧
      0 < 2 ^ 63 - 1 - k.toNat) ∨
    (k.toNat = 2 ^ 63 ∧ keyToRat k = 0) ∨
    (2 ^ 63 < k.toNat ∧ keyToRat k = f64MagOfBody (k.toNat - 2 ^ 63) ∧ 0 < k.toNat - 2 ^ 63) := by
  unfold keyIsFinite at hk
  rw [Bool.and_eq_true] at hk
  have hne : k ≠ 0x7FFFFFFFFFFFFFFF#64 := bne_iff_ne.mp hk.1
  have hneN : k.toNat ≠ 2 ^ 63 - 1 := fun h =>
    hne (BitVec.eq_of_toNat_eq (by rw [h]; decide))
  have hlt := k.isLt
  unfold keyToRat keyToF64Bits
  by_cases hmid : k == 0x8000000000000000#64
  · right; left
    have hkeq := congrArg BitVec.toNat (eq_of_beq hmid)
    refine ⟨by simpa using hkeq, ?_⟩
    simp only [hmid, ↓reduceIte, f64BitsToRat_eq_body]
    have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
    simp [h0, f64MagOfBody_zero]
  · simp only [hmid, Bool.false_eq_true, ↓reduceIte]
    have hneMid : k.toNat ≠ 2 ^ 63 := fun h =>
      hmid (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (by rw [h]; decide)))
    rw [bv64_and_msb_ne_zero_iff]
    by_cases hmsb : 2 ^ 63 ≤ k.toNat
    · right; right
      simp only [hmsb, decide_true, ↓reduceIte, f64BitsToRat_eq_body]
      have hxor := bv64_xor_msb_toNat k
      have hnlt : ¬ k.toNat < 2 ^ 63 := by omega
      simp only [hnlt, ↓reduceIte] at hxor
      rw [hxor]
      have hge' : ¬ 2 ^ 63 ≤ k.toNat - 2 ^ 63 := by omega
      simp only [hge', ↓reduceIte, Nat.mod_eq_of_lt (show k.toNat - 2 ^ 63 < 2 ^ 63 by omega)]
      exact ⟨by omega, trivial, by omega⟩
    · left
      simp only [hmsb, decide_false, Bool.false_eq_true, ↓reduceIte, f64BitsToRat_eq_body]
      have hnot := bv64_not_toNat k
      rw [hnot]
      have hge' : 2 ^ 63 ≤ 2 ^ 64 - 1 - k.toNat := by omega
      have hmod : (2 ^ 64 - 1 - k.toNat) % 2 ^ 63 = 2 ^ 63 - 1 - k.toNat := by omega
      simp only [hge', ↓reduceIte, hmod]
      exact ⟨by omega, trivial, by omega⟩

private theorem key_lt_imp_rat_lt {ka kb : BitVec 64}
    (ha : keyIsFinite ka = true) (hb : keyIsFinite kb = true) (hlt : ka < kb) :
    keyToRat ka < keyToRat kb := by
  have hltN : ka.toNat < kb.toNat := BitVec.lt_def.mp hlt
  rcases keyToRat_eval ka ha with ⟨ha1, hra, hba⟩ | ⟨ha1, hra⟩ | ⟨ha1, hra, hba⟩ <;>
  rcases keyToRat_eval kb hb with ⟨hb1, hrb, hbb⟩ | ⟨hb1, hrb⟩ | ⟨hb1, hrb, hbb⟩
  · rw [hra, hrb]
    have hmag := f64MagOfBody_strictMono
      (show 2 ^ 63 - 1 - kb.toNat < 2 ^ 63 - 1 - ka.toNat by omega)
    generalize f64MagOfBody (2 ^ 63 - 1 - ka.toNat) = ma at hmag ⊢
    generalize f64MagOfBody (2 ^ 63 - 1 - kb.toNat) = mb at hmag ⊢
    grind
  · rw [hra, hrb]
    have h1 := f64MagOfBody_pos hba
    generalize f64MagOfBody (2 ^ 63 - 1 - ka.toNat) = ma at h1 ⊢
    grind
  · rw [hra, hrb]
    have h1 := f64MagOfBody_pos hba
    have h2 := f64MagOfBody_pos hbb
    generalize f64MagOfBody (2 ^ 63 - 1 - ka.toNat) = ma at h1 ⊢
    generalize f64MagOfBody (kb.toNat - 2 ^ 63) = mb at h2 ⊢
    grind
  · omega
  · omega
  · rw [hra, hrb]; exact f64MagOfBody_pos hbb
  · omega
  · omega
  · rw [hra, hrb]
    exact f64MagOfBody_strictMono (by omega)

/-- Strict monotonicity of canonical finite IEEE-754 `u64` order-keys. -/
public theorem key_lt_iff_rat_lt {ka kb : BitVec 64}
    (ha : keyIsFinite ka = true) (hb : keyIsFinite kb = true) :
    ka < kb ↔ keyToRat ka < keyToRat kb := by
  constructor
  · exact key_lt_imp_rat_lt ha hb
  · intro hrat
    by_cases hlt : ka < kb
    · exact hlt
    · exfalso
      have hge : kb.toNat ≤ ka.toNat := by
        have := mt BitVec.lt_def.mpr hlt; omega
      by_cases heq : kb.toNat = ka.toNat
      · have : ka = kb := BitVec.eq_of_toNat_eq heq.symm
        subst this; grind
      · have := key_lt_imp_rat_lt hb ha (BitVec.lt_def.mpr (by omega))
        grind

/-- Non-strict order isomorphism of canonical finite IEEE-754 `u64` order-keys. -/
public theorem key_le_iff_rat_le {ka kb : BitVec 64}
    (ha : keyIsFinite ka = true) (hb : keyIsFinite kb = true) :
    ka ≤ kb ↔ keyToRat ka ≤ keyToRat kb := by
  have h1 := key_lt_iff_rat_lt hb ha
  constructor
  · intro hle
    have hnot : ¬ kb < ka := by
      rw [BitVec.lt_def]; have := BitVec.le_def.mp hle; omega
    have : ¬ keyToRat kb < keyToRat ka := fun h => hnot (h1.mpr h)
    grind
  · intro hle
    have hnot : ¬ keyToRat kb < keyToRat ka := by grind
    have : ¬ kb < ka := fun h => hnot (h1.mp h)
    rw [BitVec.le_def]; rw [BitVec.lt_def] at this; omega

/-- `f64BitsToKey` preserves finiteness and exact rational value
(including canonicalizing `-0.0`). -/
public theorem f64BitsToKey_finite_and_rat {u : BitVec 64} (hu : f64BitsIsFinite u = true) :
    keyIsFinite (f64BitsToKey u) = true ∧ keyToRat (f64BitsToKey u) = f64BitsToRat u := by
  by_cases hneg0 : u = 0x8000000000000000#64
  · subst hneg0
    have hk : f64BitsToKey 0x8000000000000000#64 = 0x8000000000000000#64 := by decide
    rw [hk]
    refine ⟨by decide, ?_⟩
    unfold keyToRat
    rw [show keyToF64Bits 0x8000000000000000#64 = 0#64 by decide,
      f64BitsToRat_eq_body, f64BitsToRat_eq_body]
    have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
    have hm : (0x8000000000000000#64 : BitVec 64).toNat = 2 ^ 63 := by decide
    simp [h0, hm, f64MagOfBody_zero]
  · have hinv := keyToF64Bits_f64BitsToKey u hneg0
    have hne7 : f64BitsToKey u ≠ 0x7FFFFFFFFFFFFFFF#64 := by
      intro heq
      have h0 : keyToF64Bits 0x7FFFFFFFFFFFFFFF#64 = 0x8000000000000000#64 := by decide
      rw [heq, h0] at hinv
      exact hneg0 hinv.symm
    refine ⟨?_, ?_⟩
    · unfold keyIsFinite
      rw [Bool.and_eq_true, bne_iff_ne, hinv]
      exact ⟨hne7, hu⟩
    · unfold keyToRat
      rw [hinv]

/-! ## 3. Certified 3D Order-Key AABB & 14-DOP Soundness -/

public theorem ivbox3Keys_overlaps_false_sound (a b : IvBox3Keys)
    (ha : a.Wf) (hb : b.Wf) (h : IvBox3Keys.overlaps a b = false) :
    SetDisjoint3 (BoxSet3 a.toBox3Rat) (BoxSet3 b.toBox3Rat) := by
  apply box3_disjoint_of_overlaps_false
  unfold IvBox3Keys.overlaps at h
  unfold Box3Rat.overlaps IvBox3Keys.toBox3Rat
  rw [decide_eq_false_iff_not] at h ⊢
  intro hrat
  apply h
  exact ⟨(key_le_iff_rat_le ha.1 hb.2.1).mpr hrat.1,
         (key_le_iff_rat_le hb.1 ha.2.1).mpr hrat.2.1,
         (key_le_iff_rat_le ha.2.2.1 hb.2.2.2.1).mpr hrat.2.2.1,
         (key_le_iff_rat_le hb.2.2.1 ha.2.2.2.1).mpr hrat.2.2.2.1,
         (key_le_iff_rat_le ha.2.2.2.2.1 hb.2.2.2.2.2.1).mpr hrat.2.2.2.2.1,
         (key_le_iff_rat_le hb.2.2.2.2.1 ha.2.2.2.2.2.1).mpr hrat.2.2.2.2.2⟩

private theorem keyToRat_min_eq {ka kb : BitVec 64}
    (ha : keyIsFinite ka = true) (hb : keyIsFinite kb = true) :
    keyToRat (if ka ≤ kb then ka else kb) = min (keyToRat ka) (keyToRat kb) := by
  by_cases h : ka ≤ kb
  · have hr := (key_le_iff_rat_le ha hb).mp h
    simp only [h, ↓reduceIte]; grind
  · have hba : kb ≤ ka := by
      rw [BitVec.le_def] at h ⊢; omega
    have hr := (key_le_iff_rat_le hb ha).mp hba
    simp only [h, ↓reduceIte]; grind

private theorem keyToRat_max_eq {ka kb : BitVec 64}
    (ha : keyIsFinite ka = true) (hb : keyIsFinite kb = true) :
    keyToRat (if kb ≤ ka then ka else kb) = max (keyToRat ka) (keyToRat kb) := by
  by_cases h : kb ≤ ka
  · have hr := (key_le_iff_rat_le hb ha).mp h
    simp only [h, ↓reduceIte]; grind
  · have hab : ka ≤ kb := by
      rw [BitVec.le_def] at h ⊢; omega
    have hr := (key_le_iff_rat_le ha hb).mp hab
    simp only [h, ↓reduceIte]; grind

public theorem ivbox3Keys_union_sound (a b : IvBox3Keys) (ha : a.Wf) (hb : b.Wf) :
    (IvBox3Keys.union a b).Wf ∧
      ∀ p, (InBox3 p a.toBox3Rat ∨ InBox3 p b.toBox3Rat) →
        InBox3 p (IvBox3Keys.union a b).toBox3Rat := by
  have hbox : (IvBox3Keys.union a b).toBox3Rat = Box3Rat.union a.toBox3Rat b.toBox3Rat := by
    unfold IvBox3Keys.union IvBox3Keys.toBox3Rat Box3Rat.union
    simp only [
      keyToRat_min_eq ha.1 hb.1,
      keyToRat_max_eq ha.2.1 hb.2.1,
      keyToRat_min_eq ha.2.2.1 hb.2.2.1,
      keyToRat_max_eq ha.2.2.2.1 hb.2.2.2.1,
      keyToRat_min_eq ha.2.2.2.2.1 hb.2.2.2.2.1,
      keyToRat_max_eq ha.2.2.2.2.2.1 hb.2.2.2.2.2.1]
  refine ⟨?_, fun p hp => ?_⟩
  · unfold IvBox3Keys.Wf IvBox3Keys.union
    dsimp only
    obtain ⟨hax0, hax1, hay0, hay1, haz0, haz1, hax, hay, haz⟩ := ha
    obtain ⟨hbx0, hbx1, hby0, hby1, hbz0, hbz1, hbx, hby, hbz⟩ := hb
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · split <;> assumption
    · split <;> assumption
    · split <;> assumption
    · split <;> assumption
    · split <;> assumption
    · split <;> assumption
    · split <;> split <;> rw [BitVec.le_def] at * <;> omega
    · split <;> split <;> rw [BitVec.le_def] at * <;> omega
    · split <;> split <;> rw [BitVec.le_def] at * <;> omega
  · rw [hbox]
    rcases hp with hpa | hpb
    · exact box3_union_left a.toBox3Rat b.toBox3Rat hpa
    · exact box3_union_right a.toBox3Rat b.toBox3Rat hpb

public theorem dop14_disjoint_sound (loA hiA loB hiB : List (BitVec 64))
    (hfinA : ∀ i, i < 7 →
      keyIsFinite (loA.getD i 0#64) = true ∧ keyIsFinite (hiA.getD i 0#64) = true)
    (hfinB : ∀ i, i < 7 →
      keyIsFinite (loB.getD i 0#64) = true ∧ keyIsFinite (hiB.getD i 0#64) = true)
    (hsep : ∃ i, i < 7 ∧
      (hiA.getD i 0#64 < loB.getD i 0#64 ∨ hiB.getD i 0#64 < loA.getD i 0#64)) :
    ∀ p : Pt3, InDop14 p loA hiA → ¬ InDop14 p loB hiB := by
  obtain ⟨i, hi7, hlt⟩ := hsep
  intro p hpA hpB
  have hA := hpA.2.2 i hi7
  have hB := hpB.2.2 i hi7
  rcases hlt with h1 | h2
  · have hrat := (key_lt_iff_rat_lt (hfinA i hi7).2 (hfinB i hi7).1).mp h1
    have hcr := (CReal.ofRat_lt_iff _ _).mpr hrat
    have hle := CReal.le_trans hB.1 hA.2
    grind
  · have hrat := (key_lt_iff_rat_lt (hfinB i hi7).2 (hfinA i hi7).1).mp h2
    have hcr := (CReal.ofRat_lt_iff _ _).mpr hrat
    have hle := CReal.le_trans hA.1 hB.2
    grind

/-! ## 4. Pure-GPR `Fb64` Shared-Exponent Ball Arithmetic Soundness -/

public theorem fb64_indet_encloses (x : CReal) :
    Fb64Word.Encloses ⟨0#64, fb64IndetRad, 0#32⟩ x :=
  Or.inl rfl

public theorem fb64_sgn_pos_sound {w : Fb64Word} {x : CReal}
    (henc : w.Encloses x) (hfin : w.rad_m ≠ fb64IndetRad)
    (hgt : Int.ofNat w.rad_m.toNat < w.mid_m.toInt) :
    (0 : CReal) < x := by
  have hbounds := henc.resolve_left hfin
  have hposRat : (0 : Rat) < dyadicVal (w.mid_m.toInt - Int.ofNat w.rad_m.toNat) w.exp.toInt :=
    dyadicVal_pos_of_pos (by omega) w.exp.toInt
  have hposC : (0 : CReal) <
      CReal.ofRat (dyadicVal (w.mid_m.toInt - Int.ofNat w.rad_m.toNat) w.exp.toInt) :=
    (CReal.ofRat_lt_iff 0 _).mpr hposRat
  have hle := hbounds.1
  grind

public theorem fb64_sgn_neg_sound {w : Fb64Word} {x : CReal}
    (henc : w.Encloses x) (hfin : w.rad_m ≠ fb64IndetRad)
    (hlt : w.mid_m.toInt < -(Int.ofNat w.rad_m.toNat)) :
    x < (0 : CReal) := by
  have hbounds := henc.resolve_left hfin
  have hposRat : (0 : Rat) < dyadicVal (-(w.mid_m.toInt + Int.ofNat w.rad_m.toNat)) w.exp.toInt :=
    dyadicVal_pos_of_pos (by omega) w.exp.toInt
  rw [dyadicVal_neg_mant] at hposRat
  have hnegC : CReal.ofRat (dyadicVal (w.mid_m.toInt + Int.ofNat w.rad_m.toNat) w.exp.toInt) <
      (0 : CReal) :=
    (CReal.ofRat_lt_iff _ 0).mpr (by grind)
  have hle := hbounds.2
  grind

public theorem fb64_neg_encloses {w : Fb64Word} {x : CReal}
    (hwf : w.Wf) (henc : w.Encloses x) (hfin : w.rad_m ≠ fb64IndetRad) :
    Fb64Word.Encloses ⟨0#64 - w.mid_m, w.rad_m, w.exp⟩ (-x) := by
  have hw := hwf.resolve_left hfin
  have hbounds := henc.resolve_left hfin
  have hmBound : (w.mid_m.toInt.natAbs : Int) ≤ fb64MaxMid := by
    simpa [Int.ofNat_eq_natCast] using hw.1
  have hmaxMid : fb64MaxMid = (1 <<< 60) - 1 := rfl
  have hneg_toInt : (0#64 - w.mid_m).toInt = -w.mid_m.toInt := by
    rw [BitVec.zero_sub, BitVec.toInt_neg]
    have hpow : (2 ^ 64 : Int) = 18446744073709551616 := by decide
    have hshift : ((1 <<< 60 : Int) - 1) = 1152921504606846975 := by decide
    rw [hmaxMid, hshift] at hmBound
    rw [Int.bmod_eq_of_le (by omega) (by omega)]
  right
  dsimp only
  rw [hneg_toInt]
  have hlo :
      CReal.ofRat (dyadicVal (-w.mid_m.toInt - Int.ofNat w.rad_m.toNat) w.exp.toInt) ≤ -x := by
    have h1 := CReal.neg_le_neg hbounds.2
    rw [← CReal.ofRat_neg, ← dyadicVal_neg_mant] at h1
    have heq : -(w.mid_m.toInt + Int.ofNat w.rad_m.toNat) =
        -w.mid_m.toInt - Int.ofNat w.rad_m.toNat := by simp only [Int.ofNat_eq_natCast]; omega
    rwa [heq] at h1
  have hhi :
      -x ≤ CReal.ofRat (dyadicVal (-w.mid_m.toInt + Int.ofNat w.rad_m.toNat) w.exp.toInt) := by
    have h1 := CReal.neg_le_neg hbounds.1
    rw [← CReal.ofRat_neg, ← dyadicVal_neg_mant] at h1
    have heq : -(w.mid_m.toInt - Int.ofNat w.rad_m.toNat) =
        -w.mid_m.toInt + Int.ofNat w.rad_m.toNat := by simp only [Int.ofNat_eq_natCast]; omega
    rwa [heq] at h1
  exact ⟨hlo, hhi⟩

/-- Master right-shift rounding soundness: shifting mantissa `m ↦ m'` by `s` bits with any new
radius `rad'` satisfying `|m - m' * 2^s| + rad ≤ rad' * 2^s` preserves enclosure. -/
public theorem fb64_encloses_of_shift_up {x : CReal} {m m' : Int} {rad rad' : Nat}
    {e : Int} {s : Nat}
    (hxlo : CReal.ofRat (dyadicVal (m - Int.ofNat rad) e) ≤ x)
    (hxhi : x ≤ CReal.ofRat (dyadicVal (m + Int.ofNat rad) e))
    (herr : Int.ofNat (m - m' * ((2 ^ s : Nat) : Int)).natAbs + Int.ofNat rad ≤
              Int.ofNat rad' * ((2 ^ s : Nat) : Int)) :
    CReal.ofRat (dyadicVal (m' - Int.ofNat rad') (e + Int.ofNat s)) ≤ x ∧
    x ≤ CReal.ofRat (dyadicVal (m' + Int.ofNat rad') (e + Int.ofNat s)) := by
  simp only [Int.ofNat_eq_natCast] at hxlo hxhi herr ⊢
  have hloInt : (m' - (rad' : Int)) * ((2 ^ s : Nat) : Int) ≤ m - (rad : Int) := by
    rw [Int.sub_mul]; omega
  have hhiInt : m + (rad : Int) ≤ (m' + (rad' : Int)) * ((2 ^ s : Nat) : Int) := by
    rw [Int.add_mul]; omega
  have hloD : dyadicVal (m' - (rad' : Int)) (e + (s : Int)) ≤ dyadicVal (m - (rad : Int)) e := by
    rw [← dyadicVal_shift_int (m' - (rad' : Int)) s e]
    exact dyadicVal_mono_mant hloInt e
  have hhiD : dyadicVal (m + (rad : Int)) e ≤ dyadicVal (m' + (rad' : Int)) (e + (s : Int)) := by
    rw [← dyadicVal_shift_int (m' + (rad' : Int)) s e]
    exact dyadicVal_mono_mant hhiInt e
  exact ⟨CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr hloD) hxlo,
         CReal.le_trans hxhi ((CReal.ofRat_le_iff _ _).mpr hhiD)⟩

/-- Concrete ceiling-rounding right shift matching `brep_fb64_pack` & `brep_fb64_add`. -/
public theorem fb64_encloses_of_shift_up_ceil {x : CReal} {neg : Bool} {am rad s : Nat} {e : Int}
    (hxlo : CReal.ofRat
      (dyadicVal ((if neg then -(Int.ofNat am) else Int.ofNat am) - Int.ofNat rad) e) ≤ x)
    (hxhi : x ≤ CReal.ofRat
      (dyadicVal ((if neg then -(Int.ofNat am) else Int.ofNat am) + Int.ofNat rad) e)) :
    let m' : Int := if neg then -(Int.ofNat (am / 2 ^ s)) else Int.ofNat (am / 2 ^ s)
    let rLo : Nat := rad % 2 ^ s + am % 2 ^ s
    let rad' : Nat := rad / 2 ^ s + rLo / 2 ^ s + (if rLo % 2 ^ s ≠ 0 then 1 else 0)
    CReal.ofRat (dyadicVal (m' - Int.ofNat rad') (e + Int.ofNat s)) ≤ x ∧
    x ≤ CReal.ofRat (dyadicVal (m' + Int.ofNat rad') (e + Int.ofNat s)) := by
  dsimp only
  apply fb64_encloses_of_shift_up hxlo hxhi
  have hpow : 0 < 2 ^ s := Nat.two_pow_pos s
  have ham : am = (am / 2 ^ s) * 2 ^ s + am % 2 ^ s := by
    have := Nat.div_add_mod am (2 ^ s); rw [Nat.mul_comm] at this; exact this.symm
  have hamI : (am : Int) =
      ((am / 2 ^ s : Nat) : Int) * ((2 ^ s : Nat) : Int) + ((am % 2 ^ s : Nat) : Int) := by
    have h := congrArg (fun k : Nat => (k : Int)) ham
    simpa [Int.natCast_add, Int.natCast_mul] using h
  have hrad : rad = (rad / 2 ^ s) * 2 ^ s + rad % 2 ^ s := by
    have := Nat.div_add_mod rad (2 ^ s); rw [Nat.mul_comm] at this; exact this.symm
  let rLo := rad % 2 ^ s + am % 2 ^ s
  have hrLo : rLo = (rLo / 2 ^ s) * 2 ^ s + rLo % 2 ^ s := by
    have := Nat.div_add_mod rLo (2 ^ s); rw [Nat.mul_comm] at this; exact this.symm
  have hrem_nat : ((if neg then -(Int.ofNat am) else Int.ofNat am) -
      (if neg then -(Int.ofNat (am / 2 ^ s)) else Int.ofNat (am / 2 ^ s)) *
        ((2 ^ s : Nat) : Int)).natAbs =
      am % 2 ^ s := by
    cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast]
    · have h1 : (am : Int) - ((am / 2 ^ s : Nat) : Int) * ((2 ^ s : Nat) : Int) =
          ((am % 2 ^ s : Nat) : Int) := by omega
      rw [h1]; rfl
    · have h1 : -(am : Int) - -((am / 2 ^ s : Nat) : Int) * ((2 ^ s : Nat) : Int) =
          -((am % 2 ^ s : Nat) : Int) := by
        rw [Int.neg_mul]; omega
      rw [h1]; exact Int.natAbs_neg _
  rw [hrem_nat]
  have hceil : rLo ≤ (rLo / 2 ^ s + if rLo % 2 ^ s ≠ 0 then 1 else 0) * 2 ^ s := by
    have hlt := Nat.mod_lt rLo hpow
    split <;> rw [Nat.add_mul] <;> omega
  have hnat : am % 2 ^ s + rad ≤
      (rad / 2 ^ s + rLo / 2 ^ s + if rLo % 2 ^ s ≠ 0 then 1 else 0) * 2 ^ s := by
    rw [Nat.add_mul, Nat.add_mul]
    have : (rLo / 2 ^ s + if rLo % 2 ^ s ≠ 0 then 1 else 0) * 2 ^ s =
        rLo / 2 ^ s * 2 ^ s + (if rLo % 2 ^ s ≠ 0 then 1 else 0) * 2 ^ s := Nat.add_mul ..
    omega
  have hnatI := Int.ofNat_le.mpr hnat
  dsimp only [rLo] at hnatI
  simpa only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] using hnatI

/-- Split ceiling-rounding right shift matching `brep_fb64_mul` & `brep_fb64_sqr`. -/
public theorem fb64_encloses_of_shift_up_split_ceil {x : CReal} {neg : Bool}
    {am rad s : Nat} {e : Int}
    (hxlo : CReal.ofRat
      (dyadicVal ((if neg then -(Int.ofNat am) else Int.ofNat am) - Int.ofNat rad) e) ≤ x)
    (hxhi : x ≤ CReal.ofRat
      (dyadicVal ((if neg then -(Int.ofNat am) else Int.ofNat am) + Int.ofNat rad) e)) :
    let m' : Int := if neg then -(Int.ofNat (am / 2 ^ s)) else Int.ofNat (am / 2 ^ s)
    let rNz : Nat := if rad % 2 ^ s ≠ 0 then 1 else 0
    let remNz : Nat := if am % 2 ^ s ≠ 0 then 1 else 0
    let rad' : Nat := (rad / 2 ^ s + rNz) + remNz
    CReal.ofRat (dyadicVal (m' - Int.ofNat rad') (e + Int.ofNat s)) ≤ x ∧
    x ≤ CReal.ofRat (dyadicVal (m' + Int.ofNat rad') (e + Int.ofNat s)) := by
  dsimp only
  apply fb64_encloses_of_shift_up hxlo hxhi
  have hpow : 0 < 2 ^ s := Nat.two_pow_pos s
  have ham : am = (am / 2 ^ s) * 2 ^ s + am % 2 ^ s := by
    have := Nat.div_add_mod am (2 ^ s); rw [Nat.mul_comm] at this; exact this.symm
  have hamI : (am : Int) =
      ((am / 2 ^ s : Nat) : Int) * ((2 ^ s : Nat) : Int) + ((am % 2 ^ s : Nat) : Int) := by
    have h := congrArg (fun k : Nat => (k : Int)) ham
    simpa [Int.natCast_add, Int.natCast_mul] using h
  have hrad : rad = (rad / 2 ^ s) * 2 ^ s + rad % 2 ^ s := by
    have := Nat.div_add_mod rad (2 ^ s); rw [Nat.mul_comm] at this; exact this.symm
  have hrem_nat : ((if neg then -(Int.ofNat am) else Int.ofNat am) -
      (if neg then -(Int.ofNat (am / 2 ^ s)) else Int.ofNat (am / 2 ^ s)) *
        ((2 ^ s : Nat) : Int)).natAbs =
      am % 2 ^ s := by
    cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast]
    · have h1 : (am : Int) - ((am / 2 ^ s : Nat) : Int) * ((2 ^ s : Nat) : Int) =
          ((am % 2 ^ s : Nat) : Int) := by omega
      rw [h1]; rfl
    · have h1 : -(am : Int) - -((am / 2 ^ s : Nat) : Int) * ((2 ^ s : Nat) : Int) =
          -((am % 2 ^ s : Nat) : Int) := by
        rw [Int.neg_mul]; omega
      rw [h1]; exact Int.natAbs_neg _
  rw [hrem_nat]
  have h1 : rad ≤ (rad / 2 ^ s + if rad % 2 ^ s ≠ 0 then 1 else 0) * 2 ^ s := by
    have hlt := Nat.mod_lt rad hpow
    split <;> rw [Nat.add_mul] <;> omega
  have h2 : am % 2 ^ s ≤ (if am % 2 ^ s ≠ 0 then 1 else 0) * 2 ^ s := by
    have hlt := Nat.mod_lt am hpow
    split <;> omega
  have hnat : am % 2 ^ s + rad ≤
      ((rad / 2 ^ s + if rad % 2 ^ s ≠ 0 then 1 else 0) +
        (if am % 2 ^ s ≠ 0 then 1 else 0)) * 2 ^ s := by
    rw [Nat.add_mul]; omega
  have hnatI := Int.ofNat_le.mpr hnat
  simpa only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] using hnatI

/-- 1-bit overflow right shift matching `brep_fb64_pack` lines 145–150
(`rad = (rad + rem2 + 1) >> 1`). -/
public theorem fb64_encloses_of_shift_up_one {x : CReal} {neg : Bool} {am rad : Nat} {e : Int}
    (hxlo : CReal.ofRat
      (dyadicVal ((if neg then -(Int.ofNat am) else Int.ofNat am) - Int.ofNat rad) e) ≤ x)
    (hxhi : x ≤ CReal.ofRat
      (dyadicVal ((if neg then -(Int.ofNat am) else Int.ofNat am) + Int.ofNat rad) e)) :
    let m' : Int := if neg then -(Int.ofNat (am / 2)) else Int.ofNat (am / 2)
    let rad' : Nat := (rad + am % 2 + 1) / 2
    CReal.ofRat (dyadicVal (m' - Int.ofNat rad') (e + 1)) ≤ x ∧
    x ≤ CReal.ofRat (dyadicVal (m' + Int.ofNat rad') (e + 1)) := by
  dsimp only
  have h := fb64_encloses_of_shift_up (s := 1)
    (m := if neg then -(Int.ofNat am) else Int.ofNat am)
    (m' := if neg then -(Int.ofNat (am / 2)) else Int.ofNat (am / 2))
    (rad := rad) (rad' := (rad + am % 2 + 1) / 2) (e := e) hxlo hxhi (by
      cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast]
      · have h1 : (am : Int) - ((am / 2 : Nat) : Int) * ((2 ^ 1 : Nat) : Int) =
            ((am % 2 : Nat) : Int) := by omega
        rw [h1]; change ((am % 2 : Nat) : Int) + (rad : Int) ≤ _; omega
      · have h1 : -(am : Int) - -((am / 2 : Nat) : Int) * ((2 ^ 1 : Nat) : Int) =
            -((am % 2 : Nat) : Int) := by rw [Int.neg_mul]; omega
        rw [h1, Int.natAbs_neg]; change ((am % 2 : Nat) : Int) + (rad : Int) ≤ _; omega)
  simpa using h

/-- Exact left-shift normalization preserving enclosure (`brep_fb64_pack` lines 158–160). -/
public theorem fb64_encloses_of_shift_left {x : CReal} {m : Int} {rad ls : Nat} {e : Int}
    (hxlo : CReal.ofRat (dyadicVal (m - Int.ofNat rad) e) ≤ x)
    (hxhi : x ≤ CReal.ofRat (dyadicVal (m + Int.ofNat rad) e)) :
    CReal.ofRat
      (dyadicVal (m * ((2 ^ ls : Nat) : Int) - Int.ofNat (rad * 2 ^ ls)) (e - Int.ofNat ls)) ≤ x ∧
    x ≤ CReal.ofRat
      (dyadicVal (m * ((2 ^ ls : Nat) : Int) + Int.ofNat (rad * 2 ^ ls)) (e - Int.ofNat ls)) := by
  simp only [Int.ofNat_eq_natCast] at hxlo hxhi ⊢
  have heqLo :
      dyadicVal (m * ((2 ^ ls : Nat) : Int) - ((rad * 2 ^ ls : Nat) : Int)) (e - (ls : Int)) =
      dyadicVal (m - (rad : Int)) e := by
    have h1 : m * ((2 ^ ls : Nat) : Int) - ((rad * 2 ^ ls : Nat) : Int) =
        (m - (rad : Int)) * ((2 ^ ls : Nat) : Int) := by
      rw [Int.sub_mul, Int.natCast_mul]
    rw [h1, dyadicVal_shift_int]
    congr 1; omega
  have heqHi :
      dyadicVal (m * ((2 ^ ls : Nat) : Int) + ((rad * 2 ^ ls : Nat) : Int)) (e - (ls : Int)) =
      dyadicVal (m + (rad : Int)) e := by
    have h1 : m * ((2 ^ ls : Nat) : Int) + ((rad * 2 ^ ls : Nat) : Int) =
        (m + (rad : Int)) * ((2 ^ ls : Nat) : Int) := by
      rw [Int.add_mul, Int.natCast_mul]
    rw [h1, dyadicVal_shift_int]
    congr 1; omega
  rw [heqLo, heqHi]
  exact ⟨hxlo, hxhi⟩

/-- Aligned ball addition soundness (`brep_fb64_add` / `brep_fb64_sub`). -/
public theorem fb64_add_encloses_raw {x y : CReal} {am bm : Int} {ar br : Nat} {e : Int}
    (hxlo : CReal.ofRat (dyadicVal (am - Int.ofNat ar) e) ≤ x)
    (hxhi : x ≤ CReal.ofRat (dyadicVal (am + Int.ofNat ar) e))
    (hylo : CReal.ofRat (dyadicVal (bm - Int.ofNat br) e) ≤ y)
    (hyhi : y ≤ CReal.ofRat (dyadicVal (bm + Int.ofNat br) e)) :
    CReal.ofRat (dyadicVal ((am + bm) - Int.ofNat (ar + br)) e) ≤ x + y ∧
    x + y ≤ CReal.ofRat (dyadicVal ((am + bm) + Int.ofNat (ar + br)) e) := by
  simp only [Int.ofNat_eq_natCast] at hxlo hxhi hylo hyhi ⊢
  have hlo : dyadicVal ((am + bm) - ((ar + br : Nat) : Int)) e =
      dyadicVal (am - (ar : Int)) e + dyadicVal (bm - (br : Int)) e := by
    rw [dyadicVal_add_same_exp]; congr 1; omega
  have hhi : dyadicVal ((am + bm) + ((ar + br : Nat) : Int)) e =
      dyadicVal (am + (ar : Int)) e + dyadicVal (bm + (br : Int)) e := by
    rw [dyadicVal_add_same_exp]; congr 1; omega
  rw [hlo, hhi, CReal.ofRat_add, CReal.ofRat_add]
  exact ⟨by grind, by grind⟩

/-- Far-exponent (`ae - be ≥ 61`) ball addition soundness matching `brep_fb64_add` lines 249–255. -/
public theorem fb64_add_encloses_far {x y : CReal} {am bm : Int} {ar br : Nat} {ae be : Int}
    (hgap : be + 61 ≤ ae)
    (hbm : Int.ofNat bm.natAbs ≤ fb64MaxMid) (hbr : br ≤ fb64MaxRad)
    (hxlo : CReal.ofRat (dyadicVal (am - Int.ofNat ar) ae) ≤ x)
    (hxhi : x ≤ CReal.ofRat (dyadicVal (am + Int.ofNat ar) ae))
    (hylo : CReal.ofRat (dyadicVal (bm - Int.ofNat br) be) ≤ y)
    (hyhi : y ≤ CReal.ofRat (dyadicVal (bm + Int.ofNat br) be)) :
    let extra : Nat := if bm = 0 ∧ br = 0 then 0 else 1
    CReal.ofRat (dyadicVal (am - Int.ofNat (ar + extra)) ae) ≤ x + y ∧
    x + y ≤ CReal.ofRat (dyadicVal (am + Int.ofNat (ar + extra)) ae) := by
  dsimp only
  simp only [Int.ofNat_eq_natCast] at hbm hxlo hxhi hylo hyhi ⊢
  by_cases hbz : bm = 0 ∧ br = 0
  · simp only [hbz, and_self, ↓reduceIte, Nat.add_zero]
    rcases hbz with ⟨rfl, rfl⟩
    have hy0 : y = 0 := by
      simp only [Int.natCast_zero, Int.sub_zero, Int.add_zero, dyadicVal_zero] at hylo hyhi
      exact CReal.le_antisymm hyhi hylo
    rw [hy0, CReal.add_zero]
    exact ⟨hxlo, hxhi⟩
  · simp only [hbz, ↓reduceIte]
    have hmaxMid : fb64MaxMid = (1 <<< 60) - 1 := rfl
    have hmaxRad : fb64MaxRad = 0x3FFFFFFF := rfl
    have hpow61 : ((2 ^ 61 : Nat) : Int) = 2305843009213693952 := by decide
    have hmaxMidVal : (1 <<< 60 : Int) - 1 = 1152921504606846975 := by decide
    rw [hmaxMid, hmaxMidVal] at hbm
    rw [hmaxRad] at hbr
    have hbound : bm + (br : Int) ≤ ((2 ^ 61 : Nat) : Int) ∧
        -((2 ^ 61 : Nat) : Int) ≤ bm - (br : Int) := by omega
    have hy_ub : dyadicVal (bm + (br : Int)) be ≤ dyadicVal 1 ae := by
      have h1 := dyadicVal_mono_mant hbound.1 be
      have h2 : dyadicVal ((2 ^ 61 : Nat) : Int) be = dyadicVal 1 (be + 61) := by
        simpa [Int.one_mul] using dyadicVal_shift_int 1 61 be
      rw [h2] at h1
      exact Rat.le_trans h1 (dyadicVal_mono_exp (by omega) hgap)
    have hy_lb : dyadicVal (-1) ae ≤ dyadicVal (bm - (br : Int)) be := by
      have h1 := dyadicVal_mono_mant hbound.2 be
      have h2 : dyadicVal (-((2 ^ 61 : Nat) : Int)) be = dyadicVal (-1) (be + 61) := by
        simpa [Int.neg_mul, Int.one_mul] using dyadicVal_shift_int (-1) 61 be
      rw [h2] at h1
      have h3 : dyadicVal (-1) ae ≤ dyadicVal (-1) (be + 61) := by
        rw [dyadicVal_neg_mant, dyadicVal_neg_mant]
        have := dyadicVal_mono_exp (m := 1) (by omega) hgap; grind
      exact Rat.le_trans h3 h1
    have hy_c_lo : CReal.ofRat (dyadicVal (-1) ae) ≤ y :=
      CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr hy_lb) hylo
    have hy_c_hi : y ≤ CReal.ofRat (dyadicVal 1 ae) :=
      CReal.le_trans hyhi ((CReal.ofRat_le_iff _ _).mpr hy_ub)
    have hlo : dyadicVal (am - ((ar + 1 : Nat) : Int)) ae =
        dyadicVal (am - (ar : Int)) ae + dyadicVal (-1) ae := by
      rw [dyadicVal_add_same_exp]; congr 1; omega
    have hhi : dyadicVal (am + ((ar + 1 : Nat) : Int)) ae =
        dyadicVal (am + (ar : Int)) ae + dyadicVal 1 ae := by
      rw [dyadicVal_add_same_exp]; congr 1; omega
    rw [hlo, hhi, CReal.ofRat_add, CReal.ofRat_add]
    exact ⟨by grind, by grind⟩

/-- Exact ball multiplication soundness matching `brep_fb64_mul`. -/
public theorem fb64_mul_encloses_raw {x y : CReal} {am bm : Int} {ra rb : Nat} {ae be : Int}
    (hxlo : CReal.ofRat (dyadicVal (am - Int.ofNat ra) ae) ≤ x)
    (hxhi : x ≤ CReal.ofRat (dyadicVal (am + Int.ofNat ra) ae))
    (hylo : CReal.ofRat (dyadicVal (bm - Int.ofNat rb) be) ≤ y)
    (hyhi : y ≤ CReal.ofRat (dyadicVal (bm + Int.ofNat rb) be)) :
    let eRad : Nat := am.natAbs * rb + bm.natAbs * ra + ra * rb
    CReal.ofRat (dyadicVal (am * bm - Int.ofNat eRad) (ae + be)) ≤ x * y ∧
    x * y ≤ CReal.ofRat (dyadicVal (am * bm + Int.ofNat eRad) (ae + be)) := by
  dsimp only
  let ba : RatBall := ⟨dyadicVal am ae, dyadicVal (Int.ofNat ra) ae,
    dyadicVal_nonneg_of_nonneg (Int.natCast_nonneg ra) ae⟩
  let bb : RatBall := ⟨dyadicVal bm be, dyadicVal (Int.ofNat rb) be,
    dyadicVal_nonneg_of_nonneg (Int.natCast_nonneg rb) be⟩
  have hx : CReal.inBall x ba := by
    unfold CReal.inBall; dsimp only [ba]
    rw [dyadicVal_sub_same_exp, dyadicVal_add_same_exp]
    exact ⟨hxlo, hxhi⟩
  have hy : CReal.inBall y bb := by
    unfold CReal.inBall; dsimp only [bb]
    rw [dyadicVal_sub_same_exp, dyadicVal_add_same_exp]
    exact ⟨hylo, hyhi⟩
  have hmul := CReal.inBall_mul hx hy
  unfold CReal.inBall RatBall.mul at hmul
  dsimp only [ba, bb] at hmul
  have hmid : dyadicVal am ae * dyadicVal bm be = dyadicVal (am * bm) (ae + be) :=
    dyadicVal_mul am ae bm be
  have hrad : (dyadicVal am ae).abs * dyadicVal (Int.ofNat rb) be +
      (dyadicVal bm be).abs * dyadicVal (Int.ofNat ra) ae +
      dyadicVal (Int.ofNat ra) ae * dyadicVal (Int.ofNat rb) be =
      dyadicVal (Int.ofNat (am.natAbs * rb + bm.natAbs * ra + ra * rb)) (ae + be) := by
    rw [dyadicVal_abs, dyadicVal_abs, dyadicVal_mul, dyadicVal_mul, dyadicVal_mul,
      Int.add_comm be ae, dyadicVal_add_same_exp, dyadicVal_add_same_exp]
    congr 1
  rw [hmid, hrad, dyadicVal_sub_same_exp, dyadicVal_add_same_exp] at hmul
  exact hmul

/-- Tight non-negative ball squaring soundness matching both branches of `brep_fb64_sqr`
(`ma ≤ ra` preserving `x² ≥ 0`, and `ra < ma` with exact `[(ma - ra)², (ma + ra)²]`). -/
public theorem fb64_sqr_encloses_raw {x : CReal} {am : Int} {ra : Nat} {ae : Int}
    (hxlo : CReal.ofRat (dyadicVal (am - Int.ofNat ra) ae) ≤ x)
    (hxhi : x ≤ CReal.ofRat (dyadicVal (am + Int.ofNat ra) ae)) :
    let ma := am.natAbs
    if ma ≤ ra then
      let hi := ma + ra
      let m := hi * hi
      CReal.ofRat (dyadicVal (Int.ofNat m - Int.ofNat m) (ae + ae - 1)) ≤ x * x ∧
      x * x ≤ CReal.ofRat (dyadicVal (Int.ofNat m + Int.ofNat m) (ae + ae - 1))
    else
      let m := ma * ma + ra * ra
      let r := 2 * ma * ra
      CReal.ofRat (dyadicVal (Int.ofNat m - Int.ofNat r) (ae + ae)) ≤ x * x ∧
      x * x ≤ CReal.ofRat (dyadicVal (Int.ofNat m + Int.ofNat r) (ae + ae)) := by
  dsimp only
  simp only [Int.ofNat_eq_natCast] at hxlo hxhi ⊢
  let ma := am.natAbs
  have hxabs_ub :
      x * x ≤ CReal.ofRat (dyadicVal (((ma + ra) * (ma + ra) : Nat) : Int) (ae + ae)) := by
    have hhiInt : am + (ra : Int) ≤ ((ma + ra : Nat) : Int) := by omega
    have hloInt : -((ma + ra : Nat) : Int) ≤ am - (ra : Int) := by omega
    have h1 : x ≤ CReal.ofRat (dyadicVal ((ma + ra : Nat) : Int) ae) :=
      CReal.le_trans hxhi ((CReal.ofRat_le_iff _ _).mpr (dyadicVal_mono_mant hhiInt ae))
    have h2 : -CReal.ofRat (dyadicVal ((ma + ra : Nat) : Int) ae) ≤ x := by
      have := CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr (dyadicVal_mono_mant hloInt ae)) hxlo
      rwa [dyadicVal_neg_mant, CReal.ofRat_neg] at this
    have hsq : x * x ≤
        CReal.ofRat (dyadicVal ((ma + ra : Nat) : Int) ae) *
          CReal.ofRat (dyadicVal ((ma + ra : Nat) : Int) ae) := by
      rcases CReal.le_total 0 x with hx0 | hx0
      · have hb0 : (0 : CReal) ≤ CReal.ofRat (dyadicVal ((ma + ra : Nat) : Int) ae) := by grind
        exact CReal.le_trans (CReal.mul_le_mul_of_nonneg_left h1 hx0)
          (CReal.mul_le_mul_of_nonneg_right h1 hb0)
      · have hnx0 : (0 : CReal) ≤ -x := by grind
        have hnx1 : -x ≤ CReal.ofRat (dyadicVal ((ma + ra : Nat) : Int) ae) := by grind
        have hb0 : (0 : CReal) ≤ CReal.ofRat (dyadicVal ((ma + ra : Nat) : Int) ae) := by grind
        have hm := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hnx1 hnx0)
          (CReal.mul_le_mul_of_nonneg_right hnx1 hb0)
        grind
    rw [← CReal.ofRat_mul, dyadicVal_mul] at hsq
    simpa [Int.natCast_mul] using hsq
  split
  · rename_i hle
    constructor
    · rw [Int.sub_self, dyadicVal_zero]
      exact CReal.sq_nonneg x
    · have hshift :
          dyadicVal (((ma + ra) * (ma + ra) : Nat) + (((ma + ra) * (ma + ra) : Nat) : Int))
          (ae + ae - 1) = dyadicVal (((ma + ra) * (ma + ra) : Nat) : Int) (ae + ae) := by
        have h2 : (((ma + ra) * (ma + ra) : Nat) : Int) + (((ma + ra) * (ma + ra) : Nat) : Int) =
            (((ma + ra) * (ma + ra) : Nat) : Int) * ((2 ^ 1 : Nat) : Int) := by omega
        rw [h2, dyadicVal_shift_int]; congr 1; omega
      rw [hshift]
      exact hxabs_ub
  · rename_i hgt
    have hhi_eq : ((ma * ma + ra * ra : Nat) : Int) + ((2 * ma * ra : Nat) : Int) =
        (((ma + ra) * (ma + ra) : Nat) : Int) := by
      have : ma * ma + ra * ra + 2 * ma * ra = (ma + ra) * (ma + ra) := by grind
      omega
    have hlo_eq : ((ma * ma + ra * ra : Nat) : Int) - ((2 * ma * ra : Nat) : Int) =
        (((ma - ra) * (ma - ra) : Nat) : Int) := by
      have h1 : ((ma - ra : Nat) : Int) = (ma : Int) - (ra : Int) := by omega
      have h2 : (((ma - ra) * (ma - ra) : Nat) : Int) =
          ((ma : Int) - (ra : Int)) * ((ma : Int) - (ra : Int)) := by
        rw [← h1, Int.natCast_mul]
      rw [h2, Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
      grind
    rw [hhi_eq, hlo_eq]
    refine ⟨?_, hxabs_ub⟩
    have hlb0 : (0 : CReal) ≤ CReal.ofRat (dyadicVal ((ma - ra : Nat) : Int) ae) :=
      (CReal.ofRat_le_iff 0 _).mpr (dyadicVal_nonneg_of_nonneg (Int.natCast_nonneg _) ae)
    have hsq_lb : CReal.ofRat (dyadicVal ((ma - ra : Nat) : Int) ae) *
        CReal.ofRat (dyadicVal ((ma - ra : Nat) : Int) ae) ≤ x * x := by
      by_cases ham : 0 ≤ am
      · have heq : ((ma - ra : Nat) : Int) = am - (ra : Int) := by omega
        have hle1 : CReal.ofRat (dyadicVal ((ma - ra : Nat) : Int) ae) ≤ x := heq ▸ hxlo
        have hx0 : (0 : CReal) ≤ x := CReal.le_trans hlb0 hle1
        exact CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hle1 hlb0)
          (CReal.mul_le_mul_of_nonneg_right hle1 hx0)
      · have heq : -((ma - ra : Nat) : Int) = am + (ra : Int) := by omega
        have hle1 : x ≤ -CReal.ofRat (dyadicVal ((ma - ra : Nat) : Int) ae) := by
          rw [← CReal.ofRat_neg, ← dyadicVal_neg_mant, heq]; exact hxhi
        have hle2 : CReal.ofRat (dyadicVal ((ma - ra : Nat) : Int) ae) ≤ -x := by grind
        have hnx0 : (0 : CReal) ≤ -x := CReal.le_trans hlb0 hle2
        have hm := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hle2 hlb0)
          (CReal.mul_le_mul_of_nonneg_right hle2 hnx0)
        grind
    rw [← CReal.ofRat_mul, dyadicVal_mul] at hsq_lb
    simpa [Int.natCast_mul] using hsq_lb

/-- Centered-interval conversion soundness matching `brep_fb64_from_key_interval`:
if `x ∈ [lo, hi]` with `lo + hi` in `(sm, sr, se)` and `hi - lo` in `(dm, dr, de)`,
then `x` lies in `[sm * 2^(se-1) - (sr * 2^(se-1) + (|dm|+dr) * 2^(de-1)), ...]`. -/
public theorem fb64_from_key_interval_encloses_raw {x lo hi : CReal}
    {sm dm : Int} {sr dr : Nat} {se de : Int}
    (hxlo : lo ≤ x) (hxhi : x ≤ hi)
    (hsLo : CReal.ofRat (dyadicVal (sm - Int.ofNat sr) se) ≤ lo + hi)
    (hsHi : lo + hi ≤ CReal.ofRat (dyadicVal (sm + Int.ofNat sr) se))
    (hdHi : hi - lo ≤ CReal.ofRat (dyadicVal (dm + Int.ofNat dr) de)) :
    let hr : Nat := dm.natAbs + dr
    CReal.ofRat
      (dyadicVal (sm - Int.ofNat sr) (se - 1) - dyadicVal (Int.ofNat hr) (de - 1)) ≤ x ∧
    x ≤ CReal.ofRat
      (dyadicVal (sm + Int.ofNat sr) (se - 1) + dyadicVal (Int.ofNat hr) (de - 1)) := by
  dsimp only
  simp only [Int.ofNat_eq_natCast] at hsLo hsHi hdHi ⊢
  have h2x_lo : (lo + hi) - (hi - lo) ≤ (2 : CReal) * x := by grind
  have h2x_hi : (2 : CReal) * x ≤ (lo + hi) + (hi - lo) := by grind
  have hdm_le : dm + (dr : Int) ≤ ((dm.natAbs + dr : Nat) : Int) := by omega
  have hd_ub : hi - lo ≤ CReal.ofRat (dyadicVal ((dm.natAbs + dr : Nat) : Int) de) :=
    CReal.le_trans hdHi ((CReal.ofRat_le_iff _ _).mpr (dyadicVal_mono_mant hdm_le de))
  have hhalf : ∀ k e, dyadicVal k (e - 1) * (2 : Rat) = dyadicVal k e := fun k e => by
    have h1 := dyadicVal_shift_int k 1 (e - 1)
    rw [show e - 1 + ((1 : Nat) : Int) = e by omega] at h1
    rw [dyadicVal_eq_zpow, dyadicVal_eq_zpow] at h1 ⊢
    rw [Rat.intCast_mul] at h1
    have h2 : (((2 ^ 1 : Nat) : Int) : Rat) = (2 : Rat) := by decide
    rw [h2] at h1; grind
  have h2pos : (0 : CReal) < (2 : CReal) := by grind
  have hscale : ∀ q : Rat, CReal.ofRat q * (2 : CReal) = CReal.ofRat (q * (2 : Rat)) := fun q => by
    rw [CReal.ofRat_mul]; rfl
  constructor
  · have hmul : CReal.ofRat
        (dyadicVal (sm - (sr : Int)) (se - 1) - dyadicVal ((dm.natAbs + dr : Nat) : Int) (de - 1)) *
        (2 : CReal) ≤ (2 : CReal) * x := by
      have hsub :
          (dyadicVal (sm - (sr : Int)) (se - 1) -
            dyadicVal ((dm.natAbs + dr : Nat) : Int) (de - 1)) * (2 : Rat) =
            dyadicVal (sm - (sr : Int)) (se - 1) * (2 : Rat) -
              dyadicVal ((dm.natAbs + dr : Nat) : Int) (de - 1) * (2 : Rat) := by grind
      rw [hscale, hsub, hhalf, hhalf, CReal.ofRat_sub]
      grind
    have hdiv := (cReal_le_div_iff h2pos).mpr hmul
    have hcan : (2 : CReal) * x / (2 : CReal) = x := by
      rw [CReal.div_eq_mul_inv, CReal.mul_comm (2 : CReal) x, CReal.mul_assoc,
        CReal.mul_inv_cancel h2pos.2.symm, CReal.mul_one]
    rwa [hcan] at hdiv
  · have hmul : (2 : CReal) * x ≤ CReal.ofRat
        (dyadicVal (sm + (sr : Int)) (se - 1) + dyadicVal ((dm.natAbs + dr : Nat) : Int) (de - 1)) *
        (2 : CReal) := by
      rw [hscale, Rat.add_mul, hhalf, hhalf, CReal.ofRat_add]
      grind
    have hdiv := (cReal_div_le_iff h2pos).mpr hmul
    have hcan : (2 : CReal) * x / (2 : CReal) = x := by
      rw [CReal.div_eq_mul_inv, CReal.mul_comm (2 : CReal) x, CReal.mul_assoc,
        CReal.mul_inv_cancel h2pos.2.symm, CReal.mul_one]
    rwa [hcan] at hdiv

/-! ## 5. Exact 128-Bit `orient2d` Sign Soundness -/

public theorem u128_cmp_of_hi_lo {p1hi p1lo p2hi p2lo : Nat}
    (hlo1 : p1lo < 2 ^ 64) (hlo2 : p2lo < 2 ^ 64) :
    let p1 := p1hi * 2 ^ 64 + p1lo
    let p2 := p2hi * 2 ^ 64 + p2lo
    (if p1hi ≠ p2hi then (if p1hi > p2hi then (1 : Int) else -1)
     else if p1lo ≠ p2lo then (if p1lo > p2lo then 1 else -1)
     else 0) =
    (if p1 > p2 then 1 else if p1 < p2 then -1 else 0) := by
  dsimp only
  split <;> split <;> split <;> (try split) <;> omega

private theorem int_mul_sign_mag (a b : Int) :
    a * b =
      if (decide (a < 0) ^^ decide (b < 0)) then
        -((a.natAbs * b.natAbs : Nat) : Int)
      else
        ((a.natAbs * b.natAbs : Nat) : Int) := by
  by_cases ha : a < 0 <;> by_cases hb : b < 0
  · simp only [ha, hb, decide_true, Bool.xor_self, Bool.false_eq_true, ↓reduceIte]
    have h1 : a = -(a.natAbs : Int) := by omega
    have h2 : b = -(b.natAbs : Int) := by omega
    conv => lhs; rw [h1, h2]
    rw [Int.neg_mul_neg, Int.natCast_mul]
  · simp only [ha, hb, decide_true, decide_false, Bool.xor_false, ↓reduceIte]
    have h1 : a = -(a.natAbs : Int) := by omega
    have h2 : b = (b.natAbs : Int) := by omega
    conv => lhs; rw [h1, h2]
    rw [Int.neg_mul, Int.natCast_mul]
  · simp only [ha, hb, decide_false, decide_true, Bool.false_xor, ↓reduceIte]
    have h1 : a = (a.natAbs : Int) := by omega
    have h2 : b = -(b.natAbs : Int) := by omega
    conv => lhs; rw [h1, h2]
    rw [Int.mul_neg, Int.natCast_mul]
  · simp only [ha, hb, decide_false, Bool.xor_self, Bool.false_eq_true, ↓reduceIte]
    have h1 : a = (a.natAbs : Int) := by omega
    have h2 : b = (b.natAbs : Int) := by omega
    conv => lhs; rw [h1, h2]
    rw [Int.natCast_mul]

/-- Exact 128-bit sign-magnitude comparison yields `intSign (orient2dDetInt ax ay bx by_ cx cy)`. -/
public theorem orient2d_sign_of_mag_cmp (ax ay bx by_ cx cy : Int)
    (n1 n2 : Bool) (p1 p2 : Nat)
    (hn1 : n1 = (decide (bx - ax < 0) ^^ decide (cy - ay < 0)))
    (hn2 : n2 = (decide (by_ - ay < 0) ^^ decide (cx - ax < 0)))
    (hp1 : p1 = (bx - ax).natAbs * (cy - ay).natAbs)
    (hp2 : p2 = (by_ - ay).natAbs * (cx - ax).natAbs) :
    (if p1 = 0 ∧ p2 = 0 then (0 : Int)
     else if p1 = 0 then (if n2 then 1 else -1)
     else if p2 = 0 then (if n1 then -1 else 1)
     else if n1 ≠ n2 then (if n1 then -1 else 1)
     else
       let mc : Int := if p1 > p2 then 1 else if p1 < p2 then -1 else 0
       if n1 then -mc else mc) =
    intSign (orient2dDetInt ax ay bx by_ cx cy) := by
  unfold orient2dDetInt intSign
  rw [int_mul_sign_mag (bx - ax) (cy - ay), int_mul_sign_mag (by_ - ay) (cx - ax),
    ← hn1, ← hn2, ← hp1, ← hp2]
  cases n1 <;> cases n2 <;> simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false,
    not_false_eq_true] <;>
  · by_cases h1 : p1 = 0 <;> by_cases h2 : p2 = 0 <;> simp only [h1, h2, and_self, and_false,
      false_and, ↓reduceIte] <;>
    grind

/-! ## 6. `<= std3` Compile-Time Axiom Guards -/

#assert_std3 keyToF64Bits_f64BitsToKey
#assert_std3 f64BitsToKey_keyToF64Bits
#assert_std3 key_lt_iff_rat_lt
#assert_std3 key_le_iff_rat_le
#assert_std3 f64BitsToKey_finite_and_rat
#assert_std3 ivbox3Keys_overlaps_false_sound
#assert_std3 ivbox3Keys_union_sound
#assert_std3 dop14_disjoint_sound
#assert_std3 fb64_indet_encloses
#assert_std3 fb64_sgn_pos_sound
#assert_std3 fb64_sgn_neg_sound
#assert_std3 fb64_neg_encloses
#assert_std3 fb64_encloses_of_shift_up
#assert_std3 fb64_encloses_of_shift_up_ceil
#assert_std3 fb64_encloses_of_shift_up_split_ceil
#assert_std3 fb64_encloses_of_shift_up_one
#assert_std3 fb64_encloses_of_shift_left
#assert_std3 fb64_add_encloses_raw
#assert_std3 fb64_add_encloses_far
#assert_std3 fb64_mul_encloses_raw
#assert_std3 fb64_sqr_encloses_raw
#assert_std3 fb64_from_key_interval_encloses_raw
#assert_std3 u128_cmp_of_hi_lo
#assert_std3 orient2d_sign_of_mag_cmp

end LeanQbe.T.Examples.BRep.Proofs
