/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.BigNum.Spec
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import Kraken.Separation

/-!
# Pure BitVec, Inline-Encoding, `biLimbs`, Pool & Array Lemmas (`Proofs/BigIntMath.lean`)

Reusable pure kernel (`<= std3`) lemmas backing `BigIntBase`, `BigIntOps`, and `BigRatOps`:
1. 63-bit inline signed integer encoding/decoding (`encodeInline_*`, `bv64_inline_check`,
   `bv64_ofInt_add_inline`, `bv64_ofInt_sub_inline`, `bv64_sign_mag`)
2. `BigInt.Denotes` canonical uniqueness & inspection helpers
3. `biLimbs` monotonicity and arithmetic bounds (`add`, `sub`, `mul`, `ediv`, `emod`, `gcd`)
4. Euclidean `Int.ediv`/`Int.emod` sign-magnitude bridge (`int_ediv_emod_of_mag`)
5. `PoolState` bump-append (`pool_set_extends_take`, `pool_splice_extends_take`)
   and multi-slice `array64` split/join combinators (`array64_split4`, `array64_split6`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Std.BigNum.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Index64
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open scoped LeanQbe.T.FC

public section

/-! ## 1. 63-Bit Inline Encoding & `BitVec 64` Lemmas -/

theorem isInlineInt_iff (z : Int) :
    isInlineInt z ↔ -(2 ^ 62 : Int) ≤ z ∧ z < (2 ^ 62 : Int) := Iff.rfl

theorem isInlineInt_zero : isInlineInt 0 := by unfold isInlineInt; omega

theorem isInlineInt_one : isInlineInt 1 := by unfold isInlineInt; omega

theorem isInlineInt_neg_one : isInlineInt (-1) := by unfold isInlineInt; omega

theorem encodeInline_zero : encodeInline 0 = 1#64 := by decide

theorem encodeInline_one : encodeInline 1 = 3#64 := by decide

theorem encodeInline_min : encodeInline (-4611686018427387904) = 0x8000000000000001#64 := by
  decide

private theorem nat_two_mul_or_one (k : Nat) : (2 * k ||| 1) = 2 * k + 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  cases i with
  | zero =>
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  | succ j =>
    have h1 : (1 : Nat).testBit (j + 1) = false := by
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hpow : 2 ≤ 2 ^ (j + 1) := by
        have := Nat.two_pow_pos j
        rw [Nat.pow_succ]; omega
      rw [Nat.div_eq_of_lt (by omega)]
    rw [h1, Bool.or_false]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_succ']
    have hdiv1 : 2 * k / (2 * 2 ^ j) = k / 2 ^ j := by
      rw [← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ (by decide)]
    have hdiv2 : (2 * k + 1) / (2 * 2 ^ j) = k / 2 ^ j := by
      rw [← Nat.div_div_eq_div_mul]
      have h1' : (2 * k + 1) / 2 = k := by omega
      rw [h1']
    rw [hdiv1, hdiv2]

theorem encodeInline_toNat {z : Int} (h : isInlineInt z) :
    (encodeInline z).toNat =
      if 0 ≤ z then (2 * z.natAbs + 1) else (2 ^ 64 - 2 * z.natAbs + 1) := by
  unfold encodeInline
  unfold isInlineInt at h
  rw [BitVec.toNat_ofInt]
  split
  · rename_i hnn
    have hmod : (2 * z + 1) % ((2 ^ 64 : Nat) : Int) = ((2 * z.natAbs + 1 : Nat) : Int) := by
      omega
    rw [hmod]; omega
  · rename_i hneg
    have hmod : (2 * z + 1) % ((2 ^ 64 : Nat) : Int) =
        ((2 ^ 64 - 2 * z.natAbs + 1 : Nat) : Int) := by omega
    rw [hmod]; omega

theorem encodeInline_and1 (z : Int) : (encodeInline z &&& 1#64) = 1#64 := by
  unfold encodeInline
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofInt, show (1#64).toNat = 1 from rfl]
  have hmod1 : ∀ k : Nat, (k &&& 1) = k % 2 := fun k => by
    simp [Nat.and_two_pow_sub_one_eq_mod k 1]
  rw [hmod1]
  omega

theorem encodeInline_ne_zero (z : Int) : encodeInline z ≠ 0#64 := by
  intro h
  have := encodeInline_and1 z
  rw [h] at this
  exact absurd this (by decide)

theorem encodeInline_of_nonneg {n : Nat} (hn : n < 2 ^ 62) :
    encodeInline (n : Int) = (BitVec.ofNat 64 n <<< 1#64) ||| 1#64 := by
  have hi : isInlineInt (n : Int) := by unfold isInlineInt; omega
  apply BitVec.eq_of_toNat_eq
  rw [encodeInline_toNat hi]
  have hnn : (0 : Int) ≤ (n : Int) := by omega
  simp only [hnn, ↓reduceIte, Int.natAbs_natCast]
  have hsh : (BitVec.ofNat 64 n <<< 1#64).toNat = 2 * n := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, show (1#64).toNat = 1 from rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq, Nat.pow_one,
      Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_or, hsh, show (1#64).toNat = 1 from rfl, nat_two_mul_or_one n]

theorem encodeInline_of_neg {n : Nat} (hn : 0 < n) (hle : n ≤ 2 ^ 62) :
    encodeInline (-(n : Int)) = ((0#64 - BitVec.ofNat 64 n) <<< 1#64) ||| 1#64 := by
  have hi : isInlineInt (-(n : Int)) := by unfold isInlineInt; omega
  apply BitVec.eq_of_toNat_eq
  rw [encodeInline_toNat hi]
  have hneg : ¬ ((0 : Int) ≤ -(n : Int)) := by omega
  simp only [hneg, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]
  have hsub : (0#64 - BitVec.ofNat 64 n).toNat = 2 ^ 64 - n := by
    rw [BitVec.toNat_sub, show (0#64).toNat = 0 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hsh : ((0#64 - BitVec.ofNat 64 n) <<< 1#64).toNat = 2 ^ 64 - 2 * n := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, show (1#64).toNat = 1 from rfl, hsub,
      Nat.shiftLeft_eq, Nat.pow_one]
    omega
  rw [BitVec.toNat_or, hsh, show (1#64).toNat = 1 from rfl]
  have heven : 2 ^ 64 - 2 * n = 2 * (2 ^ 63 - n) := by omega
  rw [heven, nat_two_mul_or_one]

theorem encodeInline_eq_shl_or {z : Int} (h : isInlineInt z) :
    encodeInline z = ((BitVec.ofInt 64 z) <<< 1#64) ||| 1#64 := by
  by_cases hnn : 0 ≤ z
  · have hz : z = (z.natAbs : Int) := (Int.natAbs_of_nonneg hnn).symm
    have hlt : z.natAbs < 2 ^ 62 := by unfold isInlineInt at h; omega
    conv => lhs; rw [hz]
    rw [encodeInline_of_nonneg hlt]
    conv => rhs; rw [hz, BitVec.ofInt_natCast]
  · have hpos : 0 < z.natAbs := by omega
    have hle : z.natAbs ≤ 2 ^ 62 := by unfold isInlineInt at h; omega
    have hz : z = -(z.natAbs : Int) := by omega
    conv => lhs; rw [hz]
    rw [encodeInline_of_neg hpos hle]
    conv => rhs; rw [hz, BitVec.ofInt_neg, BitVec.ofInt_natCast]
    have h0 : (0#64 - BitVec.ofNat 64 z.natAbs) = -BitVec.ofNat 64 z.natAbs := by bv_omega
    rw [h0]

theorem encodeInline_shr63 {z : Int} (h : isInlineInt z) :
    encodeInline z >>> 63#64 = if z < 0 then 1#64 else 0#64 := by
  have htn := encodeInline_toNat h
  unfold isInlineInt at h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, show (63#64).toNat = 63 from rfl, htn]
  split
  · rename_i hnn
    have hnot : ¬ z < 0 := by omega
    simp only [hnot, ↓reduceIte, show (0#64).toNat = 0 from rfl, Nat.shiftRight_eq_div_pow]
    omega
  · rename_i hneg
    have hlt : z < 0 := by omega
    simp only [hlt, ↓reduceIte, show (1#64).toNat = 1 from rfl, Nat.shiftRight_eq_div_pow]
    omega

private theorem nat_and_pow63 (x : Nat) (hx : x < 2 ^ 64) :
    (x &&& 2 ^ 63) = if 2 ^ 63 ≤ x then 2 ^ 63 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases hi : i = 63
  · subst hi
    simp only [decide_true, Bool.and_true]
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
    by_cases hge : 2 ^ 63 ≤ x
    · simp only [hge, ↓reduceIte, show x / 2 ^ 63 = 1 by omega]
      decide
    · simp only [hge, ↓reduceIte, show x / 2 ^ 63 = 0 by omega]
      decide
  · have hne : ¬ (63 = i) := Ne.symm hi
    simp only [hne, decide_false, Bool.and_false]
    split
    · change false = (2 ^ 63).testBit i
      rw [Nat.testBit_two_pow]; simp [hne]
    · simp

private theorem nat_or_pow63_of_lt (x : Nat) (hx : x < 2 ^ 63) :
    (x ||| 2 ^ 63) = x + 2 ^ 63 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_two_pow]
  by_cases hi : i = 63
  · subst hi
    simp only [decide_true, Bool.or_true]
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
    rw [show (x + 2 ^ 63) / 2 ^ 63 = 1 by omega]; decide
  · have hne : ¬ (63 = i) := Ne.symm hi
    simp only [hne, decide_false, Bool.or_false]
    by_cases hlt : i < 63
    · have hpow : 2 ^ 63 = 2 ^ i * (2 * 2 ^ (62 - i)) := by
        rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      conv => rhs; rw [hpow, Nat.mul_comm (2 ^ i), Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
      rw [Nat.one_and_eq_mod_two, Nat.one_and_eq_mod_two]; congr 1; omega
    · have h64 : 64 ≤ i := by omega
      have ht1 : x.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx
        (Nat.pow_le_pow_right (by decide) (by omega)))
      have ht2 : (x + 2 ^ 63).testBit i = false := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by decide) h64))
      rw [ht1, ht2]

theorem encodeInline_sx {z : Int} (h : isInlineInt z) :
    (encodeInline z >>> 1#64) ||| (encodeInline z &&& biSignBit) = BitVec.ofInt 64 z := by
  have htn := encodeInline_toNat h
  unfold isInlineInt at h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight,
    show (1#64).toNat = 1 from rfl, BitVec.toNat_and, BitVec.toNat_ofInt, htn,
    show biSignBit.toNat = 2 ^ 63 from rfl, Nat.shiftRight_eq_div_pow]
  split
  · rename_i hnn
    rw [nat_and_pow63 _ (by omega), ite_eq_right (by omega), Nat.or_zero]
    have hmod : z % ((2 ^ 64 : Nat) : Int) = (z.natAbs : Int) := by omega
    rw [hmod]; omega
  · rename_i hneg
    rw [nat_and_pow63 _ (by omega), ite_eq_left (by omega)]
    have hdiv : (2 ^ 64 - 2 * z.natAbs + 1) / 2 ^ 1 = 2 ^ 63 - z.natAbs := by omega
    rw [hdiv, nat_or_pow63_of_lt _ (by omega)]
    have hmod : z % ((2 ^ 64 : Nat) : Int) = ((2 ^ 64 - z.natAbs : Nat) : Int) := by omega
    rw [hmod]; omega

theorem encodeInline_mag {z : Int} (h : isInlineInt z) :
    let sx := (encodeInline z >>> 1#64) ||| (encodeInline z &&& biSignBit)
    (if z < 0 then 0#64 - sx else sx) = BitVec.ofNat 64 z.natAbs := by
  dsimp only
  rw [encodeInline_sx h]
  unfold isInlineInt at h
  apply BitVec.eq_of_toNat_eq
  split
  · rename_i hlt
    rw [BitVec.toNat_sub, show (0#64).toNat = 0 from rfl, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    have hmod : z % ((2 ^ 64 : Nat) : Int) = ((2 ^ 64 - z.natAbs : Nat) : Int) := by omega
    rw [hmod]; omega
  · rename_i hge
    rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    have hmod : z % ((2 ^ 64 : Nat) : Int) = (z.natAbs : Int) := by omega
    rw [hmod]; omega

theorem encodeInline_eq_one_iff {z : Int} (h : isInlineInt z) :
    encodeInline z = 1#64 ↔ z = 0 := by
  constructor
  · intro heq
    have h1 := congrArg BitVec.toNat heq
    rw [encodeInline_toNat h, show (1#64).toNat = 1 from rfl] at h1
    unfold isInlineInt at h
    split at h1 <;> omega
  · rintro rfl; exact encodeInline_zero

theorem encodeInline_eq_three_iff {z : Int} (h : isInlineInt z) :
    encodeInline z = 3#64 ↔ z = 1 := by
  constructor
  · intro heq
    have h1 := congrArg BitVec.toNat heq
    rw [encodeInline_toNat h, show (3#64).toNat = 3 from rfl] at h1
    unfold isInlineInt at h
    split at h1 <;> omega
  · rintro rfl; exact encodeInline_one

theorem encodeInline_inj {a b : Int} (ha : isInlineInt a) (hb : isInlineInt b)
    (heq : encodeInline a = encodeInline b) : a = b := by
  have h1 := congrArg BitVec.toNat heq
  rw [encodeInline_toNat ha, encodeInline_toNat hb] at h1
  unfold isInlineInt at ha hb
  split at h1 <;> split at h1 <;> omega

private theorem nat_xor_pow63 (x : Nat) (hx : x < 2 ^ 64) :
    (x ^^^ 2 ^ 63) = if 2 ^ 63 ≤ x then x - 2 ^ 63 else x + 2 ^ 63 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hge : 2 ^ 63 ≤ x
  · simp only [hge, ↓reduceIte]
    have hxsplit : x = (x - 2 ^ 63) + 2 ^ 63 := by omega
    by_cases hi : i = 63
    · subst hi
      simp only [decide_true]
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.one_and_eq_mod_two, Nat.one_and_eq_mod_two]
      rw [show x / 2 ^ 63 = 1 by omega, show (x - 2 ^ 63) / 2 ^ 63 = 0 by omega]; decide
    · have hne : ¬ (63 = i) := Ne.symm hi
      simp only [hne, decide_false, Bool.xor_false]
      by_cases hlt63 : i < 63
      · have hpow : 2 ^ 63 = 2 ^ i * (2 * 2 ^ (62 - i)) := by
          rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
        have hx2 : x = (x - 2 ^ 63) + (2 * 2 ^ (62 - i)) * 2 ^ i := by
          rw [Nat.mul_comm _ (2 ^ i), ← hpow]; omega
        rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        conv => lhs; rw [hx2, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
        rw [Nat.one_and_eq_mod_two, Nat.one_and_eq_mod_two]
        have hmod : ((x - 2 ^ 63) / 2 ^ i + 2 * 2 ^ (62 - i)) % 2 = ((x - 2 ^ 63) / 2 ^ i) % 2 := by
          omega
        rw [hmod]
      · have h64 : 64 ≤ i := by omega
        have ht1 : x.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx
          (Nat.pow_le_pow_right (by decide) h64))
        have ht2 : (x - 2 ^ 63).testBit i = false := Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by decide) h64))
        rw [ht1, ht2]
  · simp only [hge, ↓reduceIte]
    by_cases hi : i = 63
    · subst hi
      simp only [decide_true]
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.one_and_eq_mod_two, Nat.one_and_eq_mod_two]
      rw [show x / 2 ^ 63 = 0 by omega, show (x + 2 ^ 63) / 2 ^ 63 = 1 by omega]; decide
    · have hne : ¬ (63 = i) := Ne.symm hi
      simp only [hne, decide_false, Bool.xor_false]
      by_cases hlt63 : i < 63
      · have hpow : 2 ^ 63 = 2 ^ i * (2 * 2 ^ (62 - i)) := by
          rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
        rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        conv => rhs; rw [hpow, Nat.mul_comm (2 ^ i),
          Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
        rw [Nat.one_and_eq_mod_two, Nat.one_and_eq_mod_two]; congr 1; omega
      · have h64 : 64 ≤ i := by omega
        have ht1 : x.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx
          (Nat.pow_le_pow_right (by decide) h64))
        have ht2 : (x + 2 ^ 63).testBit i = false := Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by decide) h64))
        rw [ht1, ht2]

theorem encodeInline_xor_sign_toNat {z : Int} (h : isInlineInt z) :
    (encodeInline z ^^^ biSignBit).toNat = (2 * (z + 2 ^ 62) + 1).toNat := by
  have htn := encodeInline_toNat h
  unfold isInlineInt at h
  rw [BitVec.toNat_xor, htn, show biSignBit.toNat = 2 ^ 63 from rfl]
  split
  · rw [nat_xor_pow63 _ (by omega), ite_eq_right (by omega)]; omega
  · rw [nat_xor_pow63 _ (by omega), ite_eq_left (by omega)]; omega

theorem encodeInline_xor_sign_lt {a b : Int} (ha : isInlineInt a) (hb : isInlineInt b) :
    ((encodeInline a ^^^ biSignBit).toNat < (encodeInline b ^^^ biSignBit).toNat) ↔ a < b := by
  rw [encodeInline_xor_sign_toNat ha, encodeInline_xor_sign_toNat hb]
  unfold isInlineInt at ha hb
  omega

theorem encodeInline_neg {z : Int} (h : isInlineInt z) (hne : z ≠ -4611686018427387904) :
    2#64 - encodeInline z = encodeInline (-z) := by
  have hni : isInlineInt (-z) := by unfold isInlineInt at h ⊢; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, show (2#64).toNat = 2 from rfl, encodeInline_toNat h,
    encodeInline_toNat hni]
  unfold isInlineInt at h
  split <;> split <;> omega

theorem bv64_inline_check (x : BitVec 64) :
    ((x + 0x4000000000000000#64).toNat < (0x8000000000000000#64).toNat) ↔
      isInlineInt x.toInt := by
  unfold isInlineInt
  rw [BitVec.toNat_add, BitVec.toInt]
  have hlt := x.isLt
  have hc1 : (0x4000000000000000#64).toNat = 2 ^ 62 := rfl
  have hc2 : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
  rw [hc1, hc2]
  split <;> omega

theorem bv64_ofInt_add_inline {a b : Int} (ha : isInlineInt a) (hb : isInlineInt b) :
    (BitVec.ofInt 64 a + BitVec.ofInt 64 b).toInt = a + b := by
  rw [← BitVec.ofInt_add, BitVec.toInt_ofInt]
  unfold isInlineInt at ha hb
  rw [Int.bmod_eq_of_le (by omega) (by omega)]

theorem bv64_ofInt_sub_inline {a b : Int} (ha : isInlineInt a) (hb : isInlineInt b) :
    (BitVec.ofInt 64 a - BitVec.ofInt 64 b).toInt = a - b := by
  have hsub : BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := by
    rw [BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add, Int.sub_eq_add_neg]
  rw [hsub, BitVec.toInt_ofInt]
  unfold isInlineInt at ha hb
  rw [Int.bmod_eq_of_le (by omega) (by omega)]

theorem bv64_sign_mag (x : BitVec 64) :
    (x >>> 63#64 = if x.toInt < 0 then 1#64 else 0#64) ∧
    (if x.toInt < 0 then 0#64 - x else x).toNat = x.toInt.natAbs := by
  have hlt := x.isLt
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, show (63#64).toNat = 63 from rfl,
      Nat.shiftRight_eq_div_pow, BitVec.toInt]
    split
    · have hnot : ¬ (x.toNat : Int) < 0 := by omega
      rw [ite_eq_right hnot, show (0#64).toNat = 0 from rfl]; omega
    · have hneg : (x.toNat : Int) - ((2 ^ 64 : Nat) : Int) < 0 := by omega
      rw [ite_eq_left hneg, show (1#64).toNat = 1 from rfl]; omega
  · rw [BitVec.toInt]
    split
    · have hnot : ¬ (x.toNat : Int) < 0 := by omega
      rw [ite_eq_right hnot, Int.natAbs_natCast]
    · have hneg : (x.toNat : Int) - ((2 ^ 64 : Nat) : Int) < 0 := by omega
      rw [ite_eq_left hneg, BitVec.toNat_sub, show (0#64).toNat = 0 from rfl]
      omega

theorem bv64_ofNat_lt_2_62_encode {x : BitVec 64} (hi : isInlineInt x.toInt) :
    (x <<< 1#64) ||| 1#64 = encodeInline x.toInt := by
  have hx : x = BitVec.ofInt 64 x.toInt := BitVec.ofInt_toInt.symm
  rw [encodeInline_eq_shl_or hi, ← hx]

/-! ## 2. `BigInt.Denotes` Characterization Lemmas -/

theorem BigInt.Denotes.ne_zero {st : PoolState} {h : BitVec 64} {z : Int}
    (hd : BigInt.Denotes st h z) : h ≠ 0#64 := by
  rcases hd with ⟨_, rfl⟩ | ⟨_, hne, _⟩
  · exact encodeInline_ne_zero z
  · exact hne

theorem BigInt.Denotes.and1_eq_one_of_inline {st : PoolState} {h : BitVec 64} {z : Int}
    (hd : BigInt.Denotes st h z) (hi : isInlineInt z) : (h &&& 1#64) = 1#64 := by
  rcases hd with ⟨_, rfl⟩ | ⟨hni, _⟩
  · exact encodeInline_and1 z
  · exact absurd hi hni

theorem BigInt.Denotes.and1_eq_zero_of_not_inline {st : PoolState} {h : BitVec 64} {z : Int}
    (hd : BigInt.Denotes st h z) (hni : ¬ isInlineInt z) : (h &&& 1#64) = 0#64 := by
  rcases hd with ⟨hi, _⟩ | ⟨_, _, hev, _⟩
  · exact absurd hi hni
  · exact hev

theorem BigInt.Denotes.inline_iff {st : PoolState} {h : BitVec 64} {z : Int}
    (hd : BigInt.Denotes st h z) : (h &&& 1#64) ≠ 0#64 ↔ isInlineInt z := by
  constructor
  · intro hne
    rcases hd with ⟨hi, _⟩ | ⟨_, _, hev, _⟩
    · exact hi
    · exact absurd hev hne
  · intro hi
    rw [BigInt.Denotes.and1_eq_one_of_inline hd hi]
    decide

theorem BigInt.Denotes.eq_one_iff {st : PoolState} {h : BitVec 64} {z : Int}
    (hd : BigInt.Denotes st h z) : h = 1#64 ↔ z = 0 := by
  constructor
  · intro h1
    rcases hd with ⟨hi, heq⟩ | ⟨_, _, hev, _⟩
    · exact (encodeInline_eq_one_iff hi).mp (heq.symm.trans h1)
    · rw [h1] at hev; exact absurd hev (by decide)
  · rintro rfl
    rcases hd with ⟨_, rfl⟩ | ⟨hni, _⟩
    · exact encodeInline_zero
    · exact absurd isInlineInt_zero hni

theorem BigInt.Denotes.eq_three_iff {st : PoolState} {h : BitVec 64} {z : Int}
    (hd : BigInt.Denotes st h z) : h = 3#64 ↔ z = 1 := by
  constructor
  · intro h3
    rcases hd with ⟨hi, heq⟩ | ⟨_, _, hev, _⟩
    · exact (encodeInline_eq_three_iff hi).mp (heq.symm.trans h3)
    · rw [h3] at hev; exact absurd hev (by decide)
  · rintro rfl
    rcases hd with ⟨_, rfl⟩ | ⟨hni, _⟩
    · exact encodeInline_one
    · exact absurd isInlineInt_one hni

theorem BigInt.Denotes.eq_unique {st : PoolState} {h : BitVec 64} {za zb : Int}
    (ha : BigInt.Denotes st h za) (hb : BigInt.Denotes st h zb) : za = zb := by
  rcases ha with ⟨hia, rfl⟩ | ⟨hnia, hnea, heva, hlena, hna1, hnam, hbva, hhdra, hvala, htopa⟩
  · rcases hb with ⟨hib, heq⟩ | ⟨_, _, hevb, _⟩
    · exact encodeInline_inj hia hib heq
    · rw [encodeInline_and1] at hevb; exact absurd hevb (by decide)
  · rcases hb with ⟨hib, heq⟩ | ⟨hnib, hneb, hevb, hlenb, hnb1, hnbm, hbvb, hhdrb, hvalb, htopb⟩
    · rw [heq, encodeInline_and1] at heva; exact absurd heva (by decide)
    · have hhdr : BitVec.ofNat 64 (2 * biLimbs za + if za < 0 then 1 else 0) =
          BitVec.ofNat 64 (2 * biLimbs zb + if zb < 0 then 1 else 0) :=
        hhdra.symm.trans hhdrb
      have hhdrN := congrArg BitVec.toNat hhdr
      simp only [BitVec.toNat_ofNat] at hhdrN
      unfold biMaxLimbs at hnam hnbm
      have hn_eq : biLimbs za = biLimbs zb := by
        by_cases hsa : za < 0 <;> by_cases hsb : zb < 0 <;>
          simp only [hsa, hsb, ↓reduceIte] at hhdrN <;> omega
      have hsgn_eq : (za < 0) ↔ (zb < 0) := by
        by_cases hsa : za < 0 <;> by_cases hsb : zb < 0 <;>
          simp only [hsa, hsb, ↓reduceIte] at hhdrN ⊢ <;> omega
      have habs : za.natAbs = zb.natAbs := by
        rw [← hvala, ← hvalb, hn_eq]
      by_cases hsa : za < 0
      · have hsb : zb < 0 := hsgn_eq.mp hsa; omega
      · have hsb : ¬ zb < 0 := fun hb' => hsa (hsgn_eq.mpr hb'); omega

theorem BigInt.Denotes.biLimbs_lt_max {st : PoolState} {h : BitVec 64} {z : Int}
    (hd : BigInt.Denotes st h z) : biLimbs z < biMaxLimbs := by
  rcases hd with ⟨hi, _⟩ | ⟨_, _, _, _, _, hlt, _⟩
  · unfold biLimbs biMaxLimbs
    unfold isInlineInt at hi
    by_cases hz : z = 0
    · subst hz; decide
    · have h1 := limbLenNat_eq_one_of_pos_lt (Int.natAbs_pos.mpr hz) (by omega)
      omega
  · exact hlt

/-! ## 3. `biLimbs` Arithmetic Bounds -/

theorem biLimbs_zero : biLimbs 0 = 0 := rfl

theorem biLimbs_one : biLimbs 1 = 1 := by
  unfold biLimbs
  exact limbLenNat_eq_one_of_pos_lt (by omega) (by omega)

theorem biLimbs_neg (z : Int) : biLimbs (-z) = biLimbs z := by
  simp [biLimbs, Int.natAbs_neg]

theorem biLimbs_inline {z : Int} (h : isInlineInt z) :
    biLimbs z = if z = 0 then 0 else 1 := by
  unfold biLimbs
  unfold isInlineInt at h
  by_cases hz : z = 0
  · subst hz; rfl
  · simp only [hz, ↓reduceIte]
    exact limbLenNat_eq_one_of_pos_lt (Int.natAbs_pos.mpr hz) (by omega)

theorem biLimbs_of_toInt (x : BitVec 64) : biLimbs x.toInt ≤ 1 := by
  unfold biLimbs
  by_cases hz : x.toInt = 0
  · rw [hz]; decide
  · have hlo : -(2 ^ 63 : Int) ≤ x.toInt := by simpa using BitVec.le_toInt (x := x)
    have hhi : x.toInt < (2 ^ 63 : Int) := by simpa using BitVec.toInt_lt (x := x)
    have hlt : x.toInt.natAbs < 2 ^ 64 := by omega
    rw [limbLenNat_eq_one_of_pos_lt (Int.natAbs_pos.mpr hz) hlt]
    exact Nat.le_refl 1

theorem biLimbs_le_of_natAbs_le {a b : Int} (h : a.natAbs ≤ b.natAbs) :
    biLimbs a ≤ biLimbs b :=
  limbLenNat_mono h

theorem limbLenNat_le_of_lt_pow {n k : Nat} (h : n < 2 ^ (64 * k)) : limbLenNat n ≤ k := by
  by_cases hn : n = 0
  · subst hn; simp [limbLenNat]
  · unfold limbLenNat
    simp only [hn, ↓reduceIte]
    have hlog : n.log2 < 64 * k := (Nat.log2_lt hn).mpr h
    omega

theorem biLimbs_add_le (a b : Int) : biLimbs (a + b) ≤ max (biLimbs a) (biLimbs b) + 1 := by
  unfold biLimbs
  apply limbLenNat_le_of_lt_pow
  have ha : a.natAbs < 2 ^ (64 * limbLenNat a.natAbs) := limbLenNat_lt_pow
  have hb : b.natAbs < 2 ^ (64 * limbLenNat b.natAbs) := limbLenNat_lt_pow
  let m := max (limbLenNat a.natAbs) (limbLenNat b.natAbs)
  have ha' : a.natAbs < 2 ^ (64 * m) :=
    Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left 64 (Nat.le_max_left _ _)))
  have hb' : b.natAbs < 2 ^ (64 * m) :=
    Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left 64 (Nat.le_max_right _ _)))
  have hab : (a + b).natAbs ≤ a.natAbs + b.natAbs := Int.natAbs_add_le a b
  have hpow : 2 * 2 ^ (64 * m) ≤ 2 ^ (64 * (m + 1)) := by
    have : 64 * (m + 1) = 64 * m + 64 := by omega
    rw [this, Nat.pow_add]
    have h64 : 2 ≤ 2 ^ 64 := by decide
    have := Nat.mul_le_mul_left (2 ^ (64 * m)) h64
    omega
  have hlt2 : (a + b).natAbs < 2 * 2 ^ (64 * m) := by omega
  exact Nat.lt_of_lt_of_le hlt2 hpow

theorem biLimbs_sub_le (a b : Int) : biLimbs (a - b) ≤ max (biLimbs a) (biLimbs b) + 1 := by
  have h : a - b = a + (-b) := Int.sub_eq_add_neg
  rw [h, ← biLimbs_neg b]
  exact biLimbs_add_le a (-b)

theorem biLimbs_mul_le (a b : Int) : biLimbs (a * b) ≤ biLimbs a + biLimbs b := by
  unfold biLimbs
  apply limbLenNat_le_of_lt_pow
  rw [Int.natAbs_mul, Nat.mul_add, Nat.pow_add]
  have ha : a.natAbs < 2 ^ (64 * limbLenNat a.natAbs) := limbLenNat_lt_pow
  have hb : b.natAbs < 2 ^ (64 * limbLenNat b.natAbs) := limbLenNat_lt_pow
  exact Nat.mul_lt_mul_of_lt_of_lt ha hb

theorem int_ediv_natAbs_le (a b : Int) (hb : b ≠ 0) : (a.ediv b).natAbs ≤ a.natAbs := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      have h : (Int.ofNat m).ediv (Int.ofNat n) = Int.ofNat (m / n) := rfl
      rw [h]; exact Nat.div_le_self m n
    | negSucc n =>
      have h : (Int.ofNat m).ediv (Int.negSucc n) = -(Int.ofNat (m / (n + 1))) := rfl
      rw [h, Int.natAbs_neg]; exact Nat.div_le_self m (n + 1)
  | negSucc m =>
    cases b with
    | ofNat n =>
      cases n with
      | zero => exact absurd rfl hb
      | succ k =>
        have h : (Int.negSucc m).ediv (Int.ofNat (k + 1)) = Int.negSucc (m / (k + 1)) := rfl
        rw [h, Int.natAbs_negSucc, Int.natAbs_negSucc]
        have := Nat.div_le_self m (k + 1)
        omega
    | negSucc n =>
      have h : (Int.negSucc m).ediv (Int.negSucc n) = Int.ofNat (m / (n + 1) + 1) := rfl
      rw [h, Int.natAbs_negSucc]
      change m / (n + 1) + 1 ≤ m + 1
      have := Nat.div_le_self m (n + 1)
      omega

theorem biLimbs_ediv_le (a b : Int) (hb : b ≠ 0) : biLimbs (a.ediv b) ≤ biLimbs a :=
  biLimbs_le_of_natAbs_le (int_ediv_natAbs_le a b hb)

theorem biLimbs_emod_le (a b : Int) (hb : b ≠ 0) : biLimbs (a.emod b) ≤ biLimbs b := by
  have hlt : (a.emod b).natAbs < b.natAbs := by
    have hnn : 0 ≤ a.emod b := Int.emod_nonneg a hb
    have hlt' : a.emod b < (b.natAbs : Int) := Int.emod_lt a hb
    omega
  exact biLimbs_le_of_natAbs_le (Nat.le_of_lt hlt)

theorem biLimbs_gcd_le (a b : Int) :
    biLimbs (Nat.gcd a.natAbs b.natAbs : Int) ≤ max (biLimbs a) (biLimbs b) := by
  by_cases ha : a.natAbs = 0
  · rw [ha, Nat.gcd_zero_left]
    have : biLimbs (b.natAbs : Int) = biLimbs b := by simp [biLimbs]
    rw [this]; exact Nat.le_max_right _ _
  · have hle : Nat.gcd a.natAbs b.natAbs ≤ a.natAbs :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero ha) (Nat.gcd_dvd_left _ _)
    have h1 : biLimbs (Nat.gcd a.natAbs b.natAbs : Int) ≤ biLimbs a := by
      unfold biLimbs; simpa using limbLenNat_mono hle
    exact Nat.le_trans h1 (Nat.le_max_left _ _)

/-! ## 4. Euclidean `Int.ediv` / `Int.emod` Sign-Magnitude Bridge -/

theorem int_ediv_emod_of_mag (a b : Int) (hb : b ≠ 0) :
    let q0 := a.natAbs / b.natAbs
    let r0 := a.natAbs % b.natAbs
    let qMag := if a < 0 ∧ r0 ≠ 0 then q0 + 1 else q0
    let rVal := if a < 0 ∧ r0 ≠ 0 then b.natAbs - r0 else r0
    let qNeg := (a < 0) ≠ (b < 0)
    a.ediv b = (if qNeg then -(qMag : Int) else (qMag : Int)) ∧
    a.emod b = (rVal : Int) := by
  dsimp only
  have hbp : 0 < b.natAbs := Int.natAbs_pos.mpr hb
  have hdm : a.natAbs = b.natAbs * (a.natAbs / b.natAbs) + a.natAbs % b.natAbs :=
    (Nat.div_add_mod a.natAbs b.natAbs).symm
  have hrlt : a.natAbs % b.natAbs < b.natAbs := Nat.mod_lt a.natAbs hbp
  have hspec : ∀ q r : Int, a = b * q + r → 0 ≤ r → r < (b.natAbs : Int) →
      a.ediv b = q ∧ a.emod b = r := by
    intro q r heq hr0 hrb
    have hmod_eq : a.emod b = r := by
      have h1 : (b * q + r).emod b = r.emod b := Int.mul_add_emod_self_left b q r
      rw [heq, h1]
      by_cases hbn : 0 ≤ b
      · have hbe : b = (b.natAbs : Int) := (Int.natAbs_of_nonneg hbn).symm
        exact Int.emod_eq_of_lt hr0 (by omega)
      · have hbe : -b = (b.natAbs : Int) := by omega
        change r % b = r
        rw [← Int.emod_neg]
        exact Int.emod_eq_of_lt hr0 (by omega)
    have hdiv_eq : a.ediv b = q := by
      have h1 : b * (a.ediv b) + a.emod b = a := Int.mul_ediv_add_emod a b
      rw [hmod_eq] at h1
      have h2 : b * a.ediv b = b * q := by omega
      exact Int.eq_of_mul_eq_mul_left hb h2
    exact ⟨hdiv_eq, hmod_eq⟩
  apply hspec
  · let q0 := a.natAbs / b.natAbs
    let r0 := a.natAbs % b.natAbs
    have hdm' : (a.natAbs : Int) = (b.natAbs : Int) * (q0 : Int) + (r0 : Int) := by
      have := congrArg (fun n : Nat => (n : Int)) hdm
      simpa [q0, r0, Int.natCast_add, Int.natCast_mul] using this
    change a = b * (if (a < 0) ≠ (b < 0) then -((if a < 0 ∧ r0 ≠ 0 then q0 + 1 else q0 : Nat) : Int)
      else ((if a < 0 ∧ r0 ≠ 0 then q0 + 1 else q0 : Nat) : Int)) +
      ((if a < 0 ∧ r0 ≠ 0 then b.natAbs - r0 else r0 : Nat) : Int)
    by_cases ha : a < 0 <;> by_cases hbn : b < 0 <;> by_cases hr0 : r0 = 0
    · have hc1 : ¬ (a < 0 ∧ r0 ≠ 0) := by omega
      have hc2 : ¬ ((a < 0) ≠ (b < 0)) := by simp [ha, hbn]
      rw [ite_eq_right hc1, ite_eq_right hc1, ite_eq_right hc2]
      have hae : a = -(a.natAbs : Int) := by omega
      have hbe : b = -(b.natAbs : Int) := by omega
      rw [hae, hbe, Int.neg_mul]; omega
    · have hc1 : a < 0 ∧ r0 ≠ 0 := ⟨ha, hr0⟩
      have hc2 : ¬ ((a < 0) ≠ (b < 0)) := by simp [ha, hbn]
      rw [ite_eq_left hc1, ite_eq_left hc1, ite_eq_right hc2]
      have hae : a = -(a.natAbs : Int) := by omega
      have hbe : b = -(b.natAbs : Int) := by omega
      rw [hae, hbe, Int.neg_mul, Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one]; omega
    · have hc1 : ¬ (a < 0 ∧ r0 ≠ 0) := by omega
      have hc2 : (a < 0) ≠ (b < 0) := by simp [ha, hbn]
      rw [ite_eq_right hc1, ite_eq_right hc1, ite_eq_left hc2]
      have hae : a = -(a.natAbs : Int) := by omega
      have hbe : b = (b.natAbs : Int) := by omega
      rw [hae, hbe, Int.mul_neg]; omega
    · have hc1 : a < 0 ∧ r0 ≠ 0 := ⟨ha, hr0⟩
      have hc2 : (a < 0) ≠ (b < 0) := by simp [ha, hbn]
      rw [ite_eq_left hc1, ite_eq_left hc1, ite_eq_left hc2]
      have hae : a = -(a.natAbs : Int) := by omega
      have hbe : b = (b.natAbs : Int) := by omega
      rw [hae, hbe, Int.mul_neg, Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one]; omega
    · have hc1 : ¬ (a < 0 ∧ r0 ≠ 0) := fun h => ha h.1
      have hc2 : (a < 0) ≠ (b < 0) := by simp [ha, hbn]
      rw [ite_eq_right hc1, ite_eq_right hc1, ite_eq_left hc2]
      have hae : a = (a.natAbs : Int) := by omega
      have hbe : b = -(b.natAbs : Int) := by omega
      rw [hae, hbe, Int.neg_mul, Int.mul_neg, Int.neg_neg]; omega
    · have hc1 : ¬ (a < 0 ∧ r0 ≠ 0) := fun h => ha h.1
      have hc2 : (a < 0) ≠ (b < 0) := by simp [ha, hbn]
      rw [ite_eq_right hc1, ite_eq_right hc1, ite_eq_left hc2]
      have hae : a = (a.natAbs : Int) := by omega
      have hbe : b = -(b.natAbs : Int) := by omega
      rw [hae, hbe, Int.neg_mul, Int.mul_neg, Int.neg_neg]; omega
    · have hc1 : ¬ (a < 0 ∧ r0 ≠ 0) := fun h => ha h.1
      have hc2 : ¬ ((a < 0) ≠ (b < 0)) := by simp [ha, hbn]
      rw [ite_eq_right hc1, ite_eq_right hc1, ite_eq_right hc2]
      have hae : a = (a.natAbs : Int) := by omega
      have hbe : b = (b.natAbs : Int) := by omega
      rw [hae, hbe]; omega
    · have hc1 : ¬ (a < 0 ∧ r0 ≠ 0) := fun h => ha h.1
      have hc2 : ¬ ((a < 0) ≠ (b < 0)) := by simp [ha, hbn]
      rw [ite_eq_right hc1, ite_eq_right hc1, ite_eq_right hc2]
      have hae : a = (a.natAbs : Int) := by omega
      have hbe : b = (b.natAbs : Int) := by omega
      rw [hae, hbe]; omega
  · omega
  · split <;> omega

/-! ## 5. Pool Allocation & Multi-Slice `array64` Split/Join Helpers -/

theorem pool_set_extends_take {limbs : List (BitVec 64)} {len k : Nat} {v : BitVec 64}
    (hk : len ≤ k) :
    (limbs.set k v).take len = limbs.take len := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < len
  · rw [List.getElem?_take_of_lt hi, List.getElem?_take_of_lt hi,
      List.getElem?_set_ne (by omega)]
  · simp [List.getElem?_take, show ¬ i < len by omega]

theorem pool_splice_extends_take {limbs xs : List (BitVec 64)} {len : Nat}
    (hle : len ≤ limbs.length) :
    (limbs.take len ++ xs ++ limbs.drop (len + xs.length)).take len = limbs.take len := by
  have htl : (limbs.take len).length = len := List.length_take_of_le hle
  rw [List.append_assoc, List.take_append_of_le_length (by omega),
    List.take_of_length_le (by omega)]

theorem array64_split4 (a : BitVec 64) (xs : List (BitVec 64)) (k1 k2 k3 : Nat)
    (hk : k1 + k2 + k3 ≤ xs.length) :
    array64 a xs =
      (array64 a (xs.take k1) ⋆
       array64 (a + BitVec.ofNat 64 (8 * k1)) ((xs.drop k1).take k2) ⋆
       array64 (a + BitVec.ofNat 64 (8 * (k1 + k2))) ((xs.drop (k1 + k2)).take k3) ⋆
       array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3))) (xs.drop (k1 + k2 + k3))) := by
  rw [array64_split3 a xs k1 k2 (by omega)]
  have hk3 : k3 ≤ (xs.drop (k1 + k2)).length := by simp; omega
  rw [array64_split2 (a + BitVec.ofNat 64 (8 * (k1 + k2))) (xs.drop (k1 + k2)) k3 hk3,
    ptr_add_nat_bn, List.drop_drop,
    show 8 * (k1 + k2) + 8 * k3 = 8 * (k1 + k2 + k3) by omega, ← sep_assoc]

theorem array64_join4 (a : BitVec 64) (s1 s2 s3 s4 : List (BitVec 64)) (k1 k2 k3 : Nat)
    (h1 : s1.length = k1) (h2 : s2.length = k2) (h3 : s3.length = k3) :
    (array64 a s1 ⋆
     array64 (a + BitVec.ofNat 64 (8 * k1)) s2 ⋆
     array64 (a + BitVec.ofNat 64 (8 * (k1 + k2))) s3 ⋆
     array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3))) s4) =
      array64 a (s1 ++ s2 ++ s3 ++ s4) := by
  have h123 := array64_join3 a s1 s2 s3 k1 k2 h1 h2
  have hlen : (s1 ++ s2 ++ s3).length = k1 + k2 + k3 := by
    simp only [List.length_append, h1, h2, h3]
  rw [array64_append, hlen, ← h123]

theorem array64_split6 (a : BitVec 64) (xs : List (BitVec 64)) (k1 k2 k3 k4 k5 : Nat)
    (hk : k1 + k2 + k3 + k4 + k5 ≤ xs.length) :
    array64 a xs =
      (array64 a (xs.take k1) ⋆
       array64 (a + BitVec.ofNat 64 (8 * k1)) ((xs.drop k1).take k2) ⋆
       array64 (a + BitVec.ofNat 64 (8 * (k1 + k2))) ((xs.drop (k1 + k2)).take k3) ⋆
       array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3))) ((xs.drop (k1 + k2 + k3)).take k4) ⋆
       array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3 + k4)))
         ((xs.drop (k1 + k2 + k3 + k4)).take k5) ⋆
       array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3 + k4 + k5)))
         (xs.drop (k1 + k2 + k3 + k4 + k5))) := by
  rw [array64_split4 a xs k1 k2 k3 (by omega)]
  have hk45 : k4 + k5 ≤ (xs.drop (k1 + k2 + k3)).length := by simp; omega
  rw [array64_split3 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3)))
    (xs.drop (k1 + k2 + k3)) k4 k5 hk45,
    ptr_add_nat_bn, ptr_add_nat_bn, List.drop_drop, List.drop_drop,
    show 8 * (k1 + k2 + k3) + 8 * k4 = 8 * (k1 + k2 + k3 + k4) by omega,
    show 8 * (k1 + k2 + k3) + 8 * (k4 + k5) = 8 * (k1 + k2 + k3 + k4 + k5) by omega,
    show k1 + k2 + k3 + (k4 + k5) = k1 + k2 + k3 + k4 + k5 by omega]
  simp only [← sep_assoc]

theorem array64_join6 (a : BitVec 64) (s1 s2 s3 s4 s5 s6 : List (BitVec 64))
    (k1 k2 k3 k4 k5 : Nat)
    (h1 : s1.length = k1) (h2 : s2.length = k2) (h3 : s3.length = k3)
    (h4 : s4.length = k4) (h5 : s5.length = k5) :
    (array64 a s1 ⋆
     array64 (a + BitVec.ofNat 64 (8 * k1)) s2 ⋆
     array64 (a + BitVec.ofNat 64 (8 * (k1 + k2))) s3 ⋆
     array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3))) s4 ⋆
     array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3 + k4))) s5 ⋆
     array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3 + k4 + k5))) s6) =
      array64 a (s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6) := by
  have h1234 := array64_join4 a s1 s2 s3 s4 k1 k2 k3 h1 h2 h3
  have hlen4 : (s1 ++ s2 ++ s3 ++ s4).length = k1 + k2 + k3 + k4 := by
    simp only [List.length_append, h1, h2, h3, h4]
  have hlen5 : (s1 ++ s2 ++ s3 ++ s4 ++ s5).length = k1 + k2 + k3 + k4 + k5 := by
    simp only [List.length_append, h1, h2, h3, h4, h5]
  rw [array64_append, hlen5, array64_append, hlen4, ← h1234]

theorem cmpResult64_eq_cmpInt64 (a b : Nat) :
    cmpResult64 a b = cmpInt64 (a : Int) (b : Int) := by
  unfold cmpResult64 cmpInt64
  by_cases hlt : a < b
  · simp [hlt]
  · by_cases hgt : b < a
    · simp [hlt, hgt]
    · simp [hlt, hgt]

theorem neg_cmpResult64 (a b : Nat) :
    0#64 - cmpResult64 a b = cmpInt64 (-(a : Int)) (-(b : Int)) := by
  unfold cmpResult64 cmpInt64
  by_cases hlt : a < b
  · have h1 : ¬ (-(a : Int) < -(b : Int)) := by omega
    have h2 : -(b : Int) < -(a : Int) := by omega
    simp only [hlt, ↓reduceIte, h1, h2]
    decide
  · by_cases hgt : b < a
    · have hgt' : a > b := hgt
      have h1 : -(a : Int) < -(b : Int) := by omega
      simp only [hlt, hgt', ↓reduceIte, h1]
      decide
    · have h1 : ¬ (-(a : Int) < -(b : Int)) := by omega
      have h2 : ¬ (-(b : Int) < -(a : Int)) := by omega
      have hgt' : ¬ a > b := hgt
      simp only [hlt, hgt', ↓reduceIte, h1, h2]
      decide

theorem cmpInt64_self (z : Int) : cmpInt64 z z = 0#64 := by
  unfold cmpInt64; simp

end

end LeanQbe.T.Std.BigNum.Proofs
