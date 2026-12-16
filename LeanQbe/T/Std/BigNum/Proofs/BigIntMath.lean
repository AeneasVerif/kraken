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
meta import LeanQbe.T.Logic.FrameCalc

/-!
# Pure BitVec, Inline-Encoding, `biLimbs`, Pool & Array Lemmas (`Proofs/BigIntMath.lean`)

Reusable pure kernel (`<= std3`) lemmas backing `BigIntBase`, `BigIntOps`, and `BigRatOps`:
1. 63-bit inline signed integer encoding/decoding (`encodeInline_*`, `bv64_inline_check`,
   `bv64_ofInt_add_inline`, `bv64_ofInt_sub_inline`, `bv64_sign_mag`)
2. `BigInt.Denotes` canonical uniqueness & inspection helpers
3. `biLimbs` monotonicity and arithmetic bounds (`add`, `sub`, `mul`, `ediv`, `emod`, `gcd`)
4. Euclidean `Int.ediv`/`Int.emod` sign-magnitude bridge (`int_ediv_emod_of_mag`)
5. `PoolState` bump-append (`pool_set_extends_take`, `pool_splice_extends_take`)
   and multi-slice `array64` combinators (`array64_split4`, `array64_split6`).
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

private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
private theorem p63_eq : 2 ^ 63 = 2 * 2 ^ 62 := by rw [Nat.pow_succ, Nat.mul_comm]
private theorem p64_eq : 2 ^ 64 = 2 * 2 ^ 63 := by rw [Nat.pow_succ, Nat.mul_comm]
private theorem p62_lt_p63 : (2 ^ 62 : Nat) < 2 ^ 63 :=
  Nat.pow_lt_pow_right (d_true rfl) (d_true rfl)
private theorem p63_lt_p64 : (2 ^ 63 : Nat) < 2 ^ 64 :=
  Nat.pow_lt_pow_right (d_true rfl) (d_true rfl)
private theorem p62_lt_p64 : (2 ^ 62 : Nat) < 2 ^ 64 := Nat.lt_trans p62_lt_p63 p63_lt_p64
private theorem int_sub_lt_zero {a b : Int} (h : a < b) : a - b < 0 := by
  have := Int.sub_lt_sub_right h b; rwa [Int.sub_self] at this
private theorem int_add_rc {a b c : Int} (h : a + c = b + c) : a = b := by
  have := congrArg (· - c) h; rwa [Int.add_sub_cancel, Int.add_sub_cancel] at this
private theorem int_eq_neg_natAbs {z : Int} (h : z < 0) : z = -(z.natAbs : Int) := by
  cases z with
  | ofNat _ => exact absurd h (Int.not_lt.mpr (Int.natCast_nonneg _))
  | negSucc _ => rfl
private theorem int_natAbs_lt_of_inl {z : Int} (hi : isInlineInt z) (h0 : 0 ≤ z)
  : z.natAbs < 2 ^ 62 :=
  Int.ofNat_lt.mp (by rw [Int.natAbs_of_nonneg h0]; exact hi.2)
private theorem int_natAbs_pos_le_of_inl {z : Int} (hi : isInlineInt z) (h0 : z < 0) :
    0 < z.natAbs ∧ z.natAbs ≤ 2 ^ 62 :=
  ⟨Int.natAbs_pos.mpr (Int.ne_of_lt h0),
   Int.ofNat_le.mp (Int.neg_le_neg_iff.mp (by rw [← int_eq_neg_natAbs h0]; exact hi.1))⟩
private theorem natAbs_lt_p64_of_inl {z : Int} (hi : isInlineInt z) : z.natAbs < 2 ^ 64 := by
  by_cases h0 : 0 ≤ z
  · exact Nat.lt_trans (int_natAbs_lt_of_inl hi h0) p62_lt_p64
  · exact Nat.lt_of_le_of_lt (int_natAbs_pos_le_of_inl hi (Int.not_le.mp h0)).2 p62_lt_p64
private theorem int_emod_p64_of_neg {n : Nat} (h0 : 0 < n) (hle : n ≤ 2 ^ 64) :
    (-(n : Int)) % ((2 ^ 64 : Nat) : Int) = ((2 ^ 64 - n : Nat) : Int) := by
  have hsub : ((2 ^ 64 - n : Nat) : Int) + (-1) * ((2 ^ 64 : Nat) : Int) = -(n : Int) := by
    rw [Int.ofNat_sub hle, Int.neg_one_mul, Int.sub_eq_add_neg, Int.add_right_comm,
      Int.add_right_neg, Int.zero_add]
  rw [← hsub, Int.add_mul_emod_self_right]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (Nat.sub_lt (d_true rfl) h0))
private theorem p64_sub_2mul_add1_lt_of_le {n : Nat} (h0 : 0 < n) (hle : 2 * n ≤ 2 ^ 64) :
    2 ^ 64 - 2 * n + 1 < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
    (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 h0) _)
      (Nat.le_of_eq (Nat.sub_add_cancel hle)))
private theorem int_emod_p64_of_neg_add1 {n : Nat} (h0 : 0 < n) (hle : 2 * n ≤ 2 ^ 64) :
    (2 * (-(n : Int)) + 1) % ((2 ^ 64 : Nat) : Int) = ((2 ^ 64 - 2 * n + 1 : Nat) : Int) := by
  have hsub : ((2 ^ 64 - 2 * n + 1 : Nat) : Int) + (-1) * ((2 ^ 64 : Nat) : Int) =
      2 * (-(n : Int)) + 1 := by
    rw [Int.natCast_add, Int.ofNat_sub hle, Int.neg_one_mul, Int.sub_eq_add_neg,
      Int.add_right_comm _ ((1 : Nat) : Int), Int.add_right_comm ((2 ^ 64 : Nat) : Int),
      Int.add_right_neg, Int.zero_add, Int.mul_neg, Int.natCast_mul]; rfl
  rw [← hsub, Int.add_mul_emod_self_right]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (p64_sub_2mul_add1_lt_of_le h0
    hle))
private theorem two_mul_add1_lt_p63 {n : Nat} (hn : n < 2 ^ 62) : 2 * n + 1 < 2 ^ 63 := by
  have h1 := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hn)
  rw [Nat.mul_succ, ← p63_eq] at h1; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h1
private theorem two_mul_le_p64 {n : Nat} (hle : n ≤ 2 ^ 62) : 2 * n ≤ 2 ^ 64 :=
  Nat.le_trans (p63_eq ▸ Nat.mul_le_mul_left 2 hle) (Nat.le_of_lt p63_lt_p64)
private theorem p63_le_p64_sub_2mul_add1 {n : Nat} (hle : n ≤ 2 ^ 62)
  : 2 ^ 63 ≤ 2 ^ 64 - 2 * n + 1 :=
  Nat.le_trans (Nat.le_sub_of_add_le (by
    rw [p64_eq, Nat.two_mul (2 ^ 63)];
    exact Nat.add_le_add_left (p63_eq ▸ Nat.mul_le_mul_left 2 hle) _))
    (Nat.le_succ _)
private theorem p64_sub_2mul_add1_div2 (n : Nat) : (2 ^ 64 - 2 * n + 1) / 2 = 2 ^ 63 - n := by
  rw [show 2 ^ 64 - 2 * n = 2 * (2 ^ 63 - n) by rw [p64_eq, ← Nat.mul_sub_left_distrib],
    Nat.mul_add_div (d_true (p := 0 < 2) rfl)]; rfl
private theorem div_p63_eq_one {x : Nat} (hge : 2 ^ 63 ≤ x) (hlt : x < 2 ^ 64)
  : x / 2 ^ 63 = 1 := by
  have hsub : x - 2 ^ 63 < 2 ^ 63 :=
    Nat.sub_lt_left_of_lt_add hge (by rw [← Nat.two_mul, ← p64_eq]; exact hlt)
  rw [Nat.div_eq_sub_div (d_true (p := 0 < 2 ^ 63) rfl) hge, Nat.div_eq_of_lt hsub]
private theorem nat_two_mul_or_one (k : Nat) : (2 * k ||| 1) = 2 * k + 1 := by
  rw [show 2 * k = k <<< 1 by rw [Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm],
    ← Nat.shiftLeft_add_eq_or_of_lt (d_true (p := 1 < 2 ^ 1) rfl), Nat.shiftLeft_eq, Nat.pow_one,
    Nat.mul_comm]
private theorem int_pow2 (k : Nat) : (2 : Int) ^ k = ((2 ^ k : Nat) : Int) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Int.pow_succ, ih, Nat.pow_succ, Int.natCast_mul]; rfl
private theorem inl_shift_nn {z : Int} (h : isInlineInt z) : 0 ≤ 2 * (z + 2 ^ 62) + 1 := by
  have h1 : 0 ≤ z + 2 ^ 62 := by
    have := Int.add_le_add_right h.1 (2 ^ 62 : Int)
    rwa [show -(4611686018427387904 : Int) + (2 ^ 62 : Int) = 0 from rfl] at this
  exact Int.le_trans (Int.mul_nonneg (d_true rfl) h1) (Int.le_add_of_nonneg_right (d_true rfl))
private theorem hdr_lt_p64 {n : Nat} {z : Int} (hn : n < biMaxLimbs) :
    2 * n + (if z < 0 then 1 else 0) < 2 ^ 64 := by
  have h1 : 2 * n + 1 < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hn (d_true rfl)) 1)
      (d_true rfl)
  by_cases hs : z < 0
  · rw [ite_eq_left hs]; exact h1
  · rw [ite_eq_right hs]; exact Nat.lt_trans (Nat.lt_succ_self _) h1

/-! ## 1. 63-Bit Inline Encoding & `BitVec 64` Lemmas -/

theorem isInlineInt_iff (z : Int) : isInlineInt z ↔ -(2 ^ 62 : Int) ≤ z ∧ z < (2 ^ 62 : Int) :=
  Iff.rfl
theorem isInlineInt_zero : isInlineInt 0 := ⟨d_true rfl, d_true rfl⟩
theorem isInlineInt_one : isInlineInt 1 := ⟨d_true rfl, d_true rfl⟩
theorem isInlineInt_neg_one : isInlineInt (-1) := ⟨d_true rfl, d_true rfl⟩
theorem encodeInline_zero : encodeInline 0 = 1#64 := by decide
theorem encodeInline_one : encodeInline 1 = 3#64 := by decide
theorem encodeInline_min : encodeInline (-4611686018427387904) = 0x8000000000000001#64 := by decide
theorem encodeInline_toNat {z : Int} (h : isInlineInt z) :
    (encodeInline z).toNat =
      if 0 ≤ z then (2 * z.natAbs + 1) else (2 ^ 64 - 2 * z.natAbs + 1) := by
  unfold encodeInline; rw [BitVec.toNat_ofInt]
  by_cases h0 : 0 ≤ z
  · rw [ite_eq_left h0]
    have hlt64 := Nat.lt_trans (two_mul_add1_lt_p63 (int_natAbs_lt_of_inl h h0)) p63_lt_p64
    have hz : 2 * z + 1 = ((2 * z.natAbs + 1 : Nat) : Int) := by
      rw [Int.natCast_add, Int.natCast_mul, Int.natAbs_of_nonneg h0]; rfl
    rw [hz, Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt64), Int.toNat_natCast]
  · rw [ite_eq_right h0]
    have hneg := Int.not_le.mp h0; have ⟨hp, hle⟩ := int_natAbs_pos_le_of_inl h hneg
    have h1 : (2 * z + 1) % ((2 ^ 64 : Nat) : Int) = ((2 ^ 64 - 2 * z.natAbs + 1 : Nat) : Int) := by
      conv => lhs; rw [int_eq_neg_natAbs hneg]
      exact int_emod_p64_of_neg_add1 hp (two_mul_le_p64 hle)
    rw [h1, Int.toNat_natCast]

theorem encodeInline_and1 (z : Int) : (encodeInline z &&& 1#64) = 1#64 := by
  unfold encodeInline; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofInt, show (1#64).toNat = 1 from rfl, Nat.and_one_is_mod]
  have hdvd : (2 : Int) ∣ ((2 ^ 64 : Nat) : Int) :=
    ⟨((2 ^ 63 : Nat) : Int), by rw [p64_eq, Int.natCast_mul]; rfl⟩
  have hm : ((2 * z + 1) % ((2 ^ 64 : Nat) : Int)) % 2 = 1 := by
    rw [Int.emod_emod_of_dvd _ hdvd, Int.mul_add_emod_self_left]; rfl
  have hcast : (((((2 * z + 1) % ((2 ^ 64 : Nat) : Int)).toNat % 2 : Nat)) : Int) = 1 := by
    rw [Int.natCast_emod, Int.toNat_of_nonneg (Int.emod_nonneg _ (d_true rfl))]; exact hm
  exact Int.ofNat.inj hcast

theorem encodeInline_ne_zero (z : Int) : encodeInline z ≠ 0#64 := fun h => by
  have := encodeInline_and1 z; rw [h] at this; exact absurd this (d_true rfl)
theorem encodeInline_of_nonneg {n : Nat} (hn : n < 2 ^ 62) :
    encodeInline (n : Int) = (BitVec.ofNat 64 n <<< 1#64) ||| 1#64 := by
  have hi : isInlineInt (n : Int) :=
    ⟨Int.le_trans (d_true rfl) (Int.natCast_nonneg n), Int.ofNat_lt.mpr hn⟩
  have h2lt := Nat.lt_trans (Nat.lt_trans (Nat.lt_succ_self _) (two_mul_add1_lt_p63 hn)) p63_lt_p64
  apply BitVec.eq_of_toNat_eq; rw [encodeInline_toNat hi]
  simp only [Int.natCast_nonneg, ↓reduceIte, Int.natAbs_natCast, BitVec.toNat_or,
    BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, show (1#64).toNat = 1 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hn p62_lt_p64), Nat.shiftLeft_eq,
    Nat.pow_one, Nat.mul_comm n 2, Nat.mod_eq_of_lt h2lt, nat_two_mul_or_one]

theorem encodeInline_of_neg {n : Nat} (hn : 0 < n) (hle : n ≤ 2 ^ 62) :
    encodeInline (-(n : Int)) = ((0#64 - BitVec.ofNat 64 n) <<< 1#64) ||| 1#64 := by
  have hlt0 : -(n : Int) < 0 := Int.neg_lt_neg (Int.ofNat_lt.mpr hn)
  have hi : isInlineInt (-(n : Int)) :=
    ⟨Int.neg_le_neg (Int.ofNat_le.mpr hle), Int.lt_trans hlt0 (d_true rfl)⟩
  apply BitVec.eq_of_toNat_eq; rw [encodeInline_toNat hi]
  simp only [Int.not_le.mpr hlt0, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]
  have hsh : ((0#64 - BitVec.ofNat 64 n) <<< 1#64).toNat = 2 * (2 ^ 63 - n) := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, BitVec.toNat_sub,
      show (1#64).toNat = 1 from rfl, show (0#64).toNat = 0 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hle p62_lt_p64), Nat.add_zero, Nat.shiftLeft_eq,
      Nat.pow_one, Nat.mul_comm _ 2, Nat.mod_eq_of_lt (Nat.sub_lt (d_true rfl) hn)]
    have hsplit : 2 * (2 ^ 64 - n) = 2 * (2 ^ 63 - n) + 2 ^ 64 := by
      have hsub : 2 ^ 64 - n = (2 ^ 63 - n) + 2 ^ 63 := by
        rw [p64_eq, Nat.two_mul, Nat.add_sub_assoc (Nat.le_trans hle (Nat.le_of_lt p62_lt_p63)),
          Nat.add_comm]
      rw [hsub, Nat.mul_add, ← p64_eq]
    rw [hsplit, Nat.add_mod_right,
      Nat.mod_eq_of_lt (p64_eq ▸ Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (d_true rfl) hn) (d_true
        rfl))]
  rw [BitVec.toNat_or, hsh, show (1#64).toNat = 1 from rfl, nat_two_mul_or_one,
    Nat.mul_sub_left_distrib, ← p64_eq]

theorem encodeInline_eq_shl_or {z : Int} (h : isInlineInt z) :
    encodeInline z = ((BitVec.ofInt 64 z) <<< 1#64) ||| 1#64 := by
  by_cases hnn : 0 ≤ z
  · have hz := (Int.natAbs_of_nonneg hnn).symm
    conv => lhs; rw [hz]
    rw [encodeInline_of_nonneg (int_natAbs_lt_of_inl h hnn)]
    conv => rhs; rw [hz, BitVec.ofInt_natCast]
  · have hneg := Int.not_le.mp hnn; have ⟨hp, hle⟩ := int_natAbs_pos_le_of_inl h hneg
    have hz := int_eq_neg_natAbs hneg
    conv => lhs; rw [hz]
    rw [encodeInline_of_neg hp hle]
    conv => rhs; rw [hz, BitVec.ofInt_neg, BitVec.ofInt_natCast]
    rw [BitVec.zero_sub]

theorem encodeInline_shr63 {z : Int} (h : isInlineInt z) :
    encodeInline z >>> 63#64 = if z < 0 then 1#64 else 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, show (63#64).toNat = 63 from rfl,
    encodeInline_toNat h, Nat.shiftRight_eq_div_pow]
  by_cases h0 : 0 ≤ z
  · rw [ite_eq_left h0, ite_eq_right (Int.not_lt.mpr h0), show (0#64).toNat = 0 from rfl]
    exact Nat.div_eq_of_lt (two_mul_add1_lt_p63 (int_natAbs_lt_of_inl h h0))
  · have hneg := Int.not_le.mp h0; have ⟨hp, hle⟩ := int_natAbs_pos_le_of_inl h hneg
    rw [ite_eq_right h0, ite_eq_left hneg, show (1#64).toNat = 1 from rfl]
    exact div_p63_eq_one (p63_le_p64_sub_2mul_add1 hle) (p64_sub_2mul_add1_lt_of_le hp
      (two_mul_le_p64 hle))

private theorem bv64_and_signBit (x : BitVec 64) :
    x &&& biSignBit = if 2 ^ 63 ≤ x.toNat then biSignBit else 0#64 := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  by_cases h63 : i = 63
  · subst h63; rw [BitVec.getElem_and]
    have hx63 : x[63] = decide (2 ^ 63 ≤ x.toNat) := by
      rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
      by_cases hge : 2 ^ 63 ≤ x.toNat
      · simp [hge, div_p63_eq_one hge x.isLt]
      · simp [hge, Nat.div_eq_of_lt (Nat.lt_of_not_ge hge)]
    by_cases hge : 2 ^ 63 ≤ x.toNat <;> simp [biSignBit, hx63, hge]
  · have h0 : biSignBit[i] = false := by
      rw [BitVec.getElem_eq_testBit_toNat, show biSignBit.toNat = 2 ^ 63 from rfl,
        Nat.testBit_two_pow, decide_eq_false_iff_not]; exact Ne.symm h63
    by_cases hge : 2 ^ 63 ≤ x.toNat <;> simp [h0, hge]

theorem encodeInline_sx {z : Int} (h : isInlineInt z) :
    (encodeInline z >>> 1#64) ||| (encodeInline z &&& biSignBit) = BitVec.ofInt 64 z := by
  rw [bv64_and_signBit]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight,
    show (1#64).toNat = 1 from rfl, BitVec.toNat_ofInt, encodeInline_toNat h,
    Nat.shiftRight_eq_div_pow, Nat.pow_one]
  by_cases h0 : 0 ≤ z
  · have hlt := int_natAbs_lt_of_inl h h0
    have hmod : z % ((2 ^ 64 : Nat) : Int) = (z.natAbs : Int) := by
      rw [← Int.natAbs_of_nonneg h0]
      exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (Nat.lt_trans hlt
        p62_lt_p64))
    rw [ite_eq_left h0, ite_eq_right (Nat.not_le_of_gt (two_mul_add1_lt_p63 hlt)),
      show (0#64).toNat = 0 from rfl, Nat.or_zero, Nat.mul_add_div (d_true (p := 0 < 2) rfl),
      show 1 / 2 = 0 from rfl, Nat.add_zero, hmod, Int.toNat_natCast]
  · have hneg := Int.not_le.mp h0; have ⟨hp, hle⟩ := int_natAbs_pos_le_of_inl h hneg
    have hpow : (2 ^ 63 - z.natAbs) ||| 2 ^ 63 = 2 ^ 63 + (2 ^ 63 - z.natAbs) := by
      have h1 := Nat.shiftLeft_add_eq_or_of_lt (a := 1) (Nat.sub_lt (d_true (p :=
        0 < 2 ^ 63) rfl) hp)
      rw [Nat.or_comm]; exact h1.symm
    have hmod : z % ((2 ^ 64 : Nat) : Int) = ((2 ^ 64 - z.natAbs : Nat) : Int) := by
      conv => lhs; rw [int_eq_neg_natAbs hneg]
      exact int_emod_p64_of_neg hp (Nat.le_trans hle (Nat.le_of_lt p62_lt_p64))
    rw [ite_eq_right h0, ite_eq_left (p63_le_p64_sub_2mul_add1 hle),
      show biSignBit.toNat = 2 ^ 63 from rfl, p64_sub_2mul_add1_div2, hpow, hmod,
      Int.toNat_natCast, p64_eq, Nat.two_mul (2 ^ 63),
      ← Nat.add_sub_assoc (Nat.le_trans hle (Nat.le_of_lt p62_lt_p63))]

theorem encodeInline_mag {z : Int} (h : isInlineInt z) :
    let sx := (encodeInline z >>> 1#64) ||| (encodeInline z &&& biSignBit)
    (if z < 0 then 0#64 - sx else sx) = BitVec.ofNat 64 z.natAbs := by
  dsimp only; rw [encodeInline_sx h]; apply BitVec.eq_of_toNat_eq
  have hlt64 := natAbs_lt_p64_of_inl h
  by_cases hneg : z < 0
  · have ⟨hp, _⟩ := int_natAbs_pos_le_of_inl h hneg
    have hmod : z % ((2 ^ 64 : Nat) : Int) = ((2 ^ 64 - z.natAbs : Nat) : Int) := by
      conv => lhs; rw [int_eq_neg_natAbs hneg]
      exact int_emod_p64_of_neg hp (Nat.le_of_lt hlt64)
    rw [ite_eq_left hneg, BitVec.toNat_sub, show (0#64).toNat = 0 from rfl, BitVec.toNat_ofInt,
      BitVec.toNat_ofNat, hmod, Int.toNat_natCast, Nat.add_zero,
      Nat.sub_sub_self (Nat.le_of_lt hlt64), Nat.mod_eq_of_lt hlt64]
  · have hmod : z % ((2 ^ 64 : Nat) : Int) = (z.natAbs : Int) := by
      rw [← Int.natAbs_of_nonneg (Int.not_lt.mp hneg)]
      exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt64)
    rw [ite_eq_right hneg, BitVec.toNat_ofInt, BitVec.toNat_ofNat, hmod, Int.toNat_natCast,
      Nat.mod_eq_of_lt hlt64]

theorem encodeInline_eq_one_iff {z : Int} (h : isInlineInt z) : encodeInline z = 1#64 ↔ z = 0 := by
  refine ⟨fun heq => ?_, fun h0 => h0 ▸ encodeInline_zero⟩
  have h1 := congrArg BitVec.toNat heq;
  rw [encodeInline_toNat h, show (1#64).toNat = 1 from rfl] at h1
  by_cases h0 : 0 ≤ z
  · rw [ite_eq_left h0] at h1
    exact Int.natAbs_eq_zero.mp (Nat.eq_of_mul_eq_mul_left (d_true (p :=
      0 < 2) rfl) (Nat.add_right_cancel h1))
  · rw [ite_eq_right h0] at h1
    exact absurd (h1 ▸ p63_le_p64_sub_2mul_add1 (int_natAbs_pos_le_of_inl h (Int.not_le.mp h0)).2)
      (d_true rfl)

theorem encodeInline_eq_three_iff {z : Int} (h : isInlineInt z)
  : encodeInline z = 3#64 ↔ z = 1 := by
  refine ⟨fun heq => ?_, fun h1 => h1 ▸ encodeInline_one⟩
  have h1 := congrArg BitVec.toNat heq;
  rw [encodeInline_toNat h, show (3#64).toNat = 3 from rfl] at h1
  by_cases h0 : 0 ≤ z
  · rw [ite_eq_left h0] at h1
    have ha : z.natAbs = 1 := Nat.eq_of_mul_eq_mul_left (d_true rfl) (Nat.add_right_cancel h1)
    rw [← Int.natAbs_of_nonneg h0, ha]; rfl
  · rw [ite_eq_right h0] at h1
    exact absurd (h1 ▸ p63_le_p64_sub_2mul_add1 (int_natAbs_pos_le_of_inl h (Int.not_le.mp h0)).2)
      (d_true rfl)

theorem encodeInline_inj {a b : Int} (ha : isInlineInt a) (hb : isInlineInt b)
    (heq : encodeInline a = encodeInline b) : a = b := by
  have h1 := congrArg BitVec.toNat heq; rw [encodeInline_toNat ha, encodeInline_toNat hb] at h1
  by_cases h0a : 0 ≤ a <;> by_cases h0b : 0 ≤ b
  · rw [ite_eq_left h0a, ite_eq_left h0b] at h1
    rw [← Int.natAbs_of_nonneg h0a, ← Int.natAbs_of_nonneg h0b,
      Nat.eq_of_mul_eq_mul_left (d_true rfl) (Nat.add_right_cancel h1)]
  · rw [ite_eq_left h0a, ite_eq_right h0b] at h1
    exact absurd (h1 ▸ two_mul_add1_lt_p63 (int_natAbs_lt_of_inl ha h0a))
      (Nat.not_lt_of_ge (p63_le_p64_sub_2mul_add1 (int_natAbs_pos_le_of_inl hb (Int.not_le.mp
        h0b)).2))
  · rw [ite_eq_right h0a, ite_eq_left h0b] at h1
    exact absurd (h1.symm ▸ two_mul_add1_lt_p63 (int_natAbs_lt_of_inl hb h0b))
      (Nat.not_lt_of_ge (p63_le_p64_sub_2mul_add1 (int_natAbs_pos_le_of_inl ha (Int.not_le.mp
        h0a)).2))
  · rw [ite_eq_right h0a, ite_eq_right h0b] at h1
    have hna := Int.not_le.mp h0a; have hnb := Int.not_le.mp h0b
    have he := congrArg (2 ^ 64 - ·) (Nat.add_right_cancel h1)
    rw [Nat.sub_sub_self (two_mul_le_p64 (int_natAbs_pos_le_of_inl ha hna).2),
      Nat.sub_sub_self (two_mul_le_p64 (int_natAbs_pos_le_of_inl hb hnb).2)] at he
    rw [int_eq_neg_natAbs hna, int_eq_neg_natAbs hnb, Nat.eq_of_mul_eq_mul_left (d_true rfl) he]

private theorem nat_xor_pow63_of_lt {y : Nat} (hy : y < 2 ^ 63) : y ^^^ 2 ^ 63 = y + 2 ^ 63 := by
  rw [Nat.add_comm, show 2 ^ 63 + y = 2 ^ 63 ||| y by
    rw [show (2 ^ 63 : Nat) = 1 <<< 63 from rfl, ← Nat.shiftLeft_add_eq_or_of_lt (a := 1) hy]]
  apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow]
  by_cases hi : i = 63
  · subst hi; rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hy]; rfl
  · simp [decide_eq_false_iff_not.mpr (Ne.symm hi)]

private theorem bv64_xor_signBit_eq_add (x : BitVec 64) : x ^^^ biSignBit = x + biSignBit := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, BitVec.toNat_add, show biSignBit.toNat = 2 ^ 63 from rfl]
  by_cases h : x.toNat < 2 ^ 63
  · rw [nat_xor_pow63_of_lt h,
      Nat.mod_eq_of_lt (p64_eq ▸ Nat.two_mul (2 ^ 63) ▸ Nat.add_lt_add_right h (2 ^ 63))]
  · have hge := Nat.le_of_not_lt h
    have hsub : x.toNat - 2 ^ 63 < 2 ^ 63 :=
      Nat.sub_lt_left_of_lt_add hge (by rw [← Nat.two_mul, ← p64_eq]; exact x.isLt)
    conv => lhs; rw [show x.toNat = (x.toNat - 2 ^ 63) ^^^ 2 ^ 63 by
      rw [nat_xor_pow63_of_lt hsub, Nat.sub_add_cancel hge]]
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero,
      show x.toNat + 2 ^ 63 = (x.toNat - 2 ^ 63) + 2 ^ 64 by
        rw [p64_eq, Nat.two_mul, ← Nat.add_assoc, Nat.sub_add_cancel hge],
      Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_trans hsub p63_lt_p64)]

theorem encodeInline_xor_sign_toNat {z : Int} (h : isInlineInt z) :
    (encodeInline z ^^^ biSignBit).toNat = (2 * (z + 2 ^ 62) + 1).toNat := by
  rw [bv64_xor_signBit_eq_add, BitVec.toNat_add, encodeInline_toNat h,
    show biSignBit.toNat = 2 ^ 63 from rfl]
  by_cases h0 : 0 ≤ z
  · have hsum := p64_eq ▸ Nat.two_mul (2 ^ 63) ▸
      Nat.add_lt_add_right (two_mul_add1_lt_p63 (int_natAbs_lt_of_inl h h0)) (2 ^ 63)
    have hr : 2 * (z + 2 ^ 62) + 1 = ((2 * z.natAbs + 1 + 2 ^ 63 : Nat) : Int) := by
      have hp : (2 : Int) * ((2 ^ 62 : Nat) : Int) = ((2 ^ 63 : Nat) : Int) :=
        by rw [p63_eq, Int.natCast_mul]; rfl
      rw [int_pow2 62, Int.natCast_add, Int.natCast_add, Int.natCast_mul, Int.natAbs_of_nonneg h0,
        Int.mul_add, Int.add_right_comm, hp]; rfl
    rw [ite_eq_left h0, Nat.mod_eq_of_lt hsum, hr, Int.toNat_natCast]
  · have hneg := Int.not_le.mp h0; have ⟨hp, hle⟩ := int_natAbs_pos_le_of_inl h hneg
    have hsub : 2 ^ 64 - 2 * z.natAbs + 1 + 2 ^ 63 = (2 * (2 ^ 62 - z.natAbs) + 1) + 2 ^ 64 := by
      have h1 : 2 ^ 64 - 2 * z.natAbs = 2 ^ 63 - 2 * z.natAbs + 2 ^ 63 := by
        rw [p64_eq, Nat.two_mul (2 ^ 63), Nat.add_sub_assoc (p63_eq ▸ Nat.mul_le_mul_left 2 hle),
          Nat.add_comm]
      have h2 : (2 ^ 63 - 2 * z.natAbs + 2 ^ 63) + 1 + 2 ^ 63 =
          (2 ^ 63 - 2 * z.natAbs + 1) + (2 ^ 63 + 2 ^ 63) := by
        let a := 2 ^ 63 - 2 * z.natAbs; let b := 2 ^ 63
        change a + b + 1 + b = a + 1 + (b + b); rw [Nat.add_right_comm a b 1, Nat.add_assoc]
      rw [h1, h2, ← Nat.two_mul (2 ^ 63), ← p64_eq,
        show 2 ^ 63 - 2 * z.natAbs = 2 * (2 ^ 62 - z.natAbs) by
          rw [Nat.mul_sub_left_distrib, ← p63_eq]]
    have hlt :=
      Nat.lt_trans (two_mul_add1_lt_p63 (Nat.sub_lt (Nat.pow_pos (d_true rfl)) hp)) p63_lt_p64
    have hr : 2 * (z + 2 ^ 62) + 1 = ((2 * (2 ^ 62 - z.natAbs) + 1 : Nat) : Int) := by
      conv => lhs; rw [int_eq_neg_natAbs hneg, int_pow2 62]
      rw [Int.natCast_add, Int.natCast_mul, Int.ofNat_sub hle, Int.add_comm (-(z.natAbs : Int)),
        ← Int.sub_eq_add_neg]; rfl
    rw [ite_eq_right h0, hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hlt, hr, Int.toNat_natCast]

theorem encodeInline_xor_sign_lt {a b : Int} (ha : isInlineInt a) (hb : isInlineInt b) :
    ((encodeInline a ^^^ biSignBit).toNat < (encodeInline b ^^^ biSignBit).toNat) ↔ a < b := by
  rw [encodeInline_xor_sign_toNat ha, encodeInline_xor_sign_toNat hb, ← Int.ofNat_lt,
    Int.toNat_of_nonneg (inl_shift_nn ha), Int.toNat_of_nonneg (inl_shift_nn hb)]
  refine ⟨fun hlt => Int.lt_of_add_lt_add_right (by
      by_cases hab : a + 2 ^ 62 < b + 2 ^ 62
      · exact hab
      · exact absurd (Int.lt_of_add_lt_add_right hlt)
          (Int.not_lt.mpr (Int.mul_le_mul_of_nonneg_left (Int.not_lt.mp hab) (d_true rfl)))),
    fun hlt => Int.add_lt_add_right (Int.mul_lt_mul_of_pos_left (Int.add_lt_add_right hlt _)
      (d_true rfl)) 1⟩

theorem encodeInline_neg {z : Int} (h : isInlineInt z) (hne : z ≠ -4611686018427387904) :
    2#64 - encodeInline z = encodeInline (-z) := by
  have _ := h; have _ := hne; unfold encodeInline
  change BitVec.ofInt 64 2 - BitVec.ofInt 64 (2 * z + 1) = BitVec.ofInt 64 (2 * (-z) + 1)
  rw [BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]; congr 1
  rw [Int.mul_neg, Int.neg_add, ← Int.add_assoc, Int.add_comm 2 (-(2 * z)), Int.add_assoc]; rfl

theorem bv64_inline_check (x : BitVec 64) :
    ((x + 0x4000000000000000#64).toNat < (0x8000000000000000#64).toNat) ↔ isInlineInt x.toInt := by
  unfold isInlineInt; rw [BitVec.toNat_add, BitVec.toInt,
    show (0x4000000000000000#64).toNat = 2 ^ 62 from rfl,
    show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl]
  by_cases hmul : 2 * x.toNat < 2 ^ 64
  · have hx63 := Nat.lt_of_mul_lt_mul_left (p64_eq ▸ hmul)
    have hmod : (x.toNat + 2 ^ 62) % 2 ^ 64 = x.toNat + 2 ^ 62 :=
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hx63 (2 ^ 62))
        (by rw [p64_eq, Nat.two_mul]; exact Nat.add_le_add_left (Nat.le_of_lt p62_lt_p63) _))
    rw [ite_eq_left hmul, hmod]
    refine ⟨fun h1 => ⟨Int.le_trans (d_true rfl) (Int.natCast_nonneg _),
      Int.ofNat_lt.mpr (Nat.lt_of_add_lt_add_right (by rwa [p63_eq, Nat.two_mul] at h1))⟩,
      fun ⟨_, hhi⟩ => by
        rw [p63_eq, Nat.two_mul]
        exact Nat.add_lt_add_right (Int.ofNat_lt.mp hhi) _⟩
  · have hx63 := Nat.le_of_mul_le_mul_left (p64_eq ▸ Nat.le_of_not_lt hmul) (d_true rfl)
    rw [ite_eq_right hmul]
    by_cases hwrap : x.toNat + 2 ^ 62 < 2 ^ 64
    · have hge : 2 ^ 63 ≤ (x.toNat + 2 ^ 62) % 2 ^ 64 := by
        rw [Nat.mod_eq_of_lt hwrap]; exact Nat.le_trans hx63 (Nat.le_add_right _ _)
      refine ⟨fun h1 => absurd h1 (Nat.not_lt_of_ge hge),
        fun ⟨hlo, _⟩ => absurd ?_ (Nat.not_le_of_gt hwrap)⟩
      have h2 := Int.add_le_add_right (Int.sub_add_cancel (x.toNat : Int) ((2 ^ 64 : Nat) : Int) ▸
        Int.add_le_add_right hlo ((2 ^ 64 : Nat) : Int)) (2 ^ 62 : Int)
      rw [Int.add_right_comm, show -(4611686018427387904 : Int) + (2 ^ 62 : Int) = 0 from rfl,
        Int.zero_add] at h2
      exact Int.ofNat_le.mp (by simpa [Int.natCast_add] using h2)
    · have hge64 := Nat.le_of_not_lt hwrap
      have hsub_lt := Nat.sub_lt_left_of_lt_add hge64 (Nat.add_lt_add_right x.isLt (2 ^ 62))
      have hlhs : (x.toNat + 2 ^ 62) % 2 ^ 64 < 2 ^ 63 := by
        rw [Nat.mod_eq_sub_mod hge64, Nat.mod_eq_of_lt (Nat.lt_trans hsub_lt p62_lt_p64)]
        exact Nat.lt_trans hsub_lt p62_lt_p63
      have hlo : -(4611686018427387904 : Int) ≤ (x.toNat : Int) - ((2 ^ 64 : Nat) : Int) := by
        have h1 : ((2 ^ 64 : Nat) : Int) ≤ (x.toNat : Int) + ((2 ^ 62 : Nat) : Int) :=
          Int.ofNat_le.mpr hge64
        have h3 := Int.sub_le_sub_right (Int.sub_le_sub_right h1 ((2 ^ 64 : Nat) : Int))
          ((2 ^ 62 : Nat) : Int)
        rwa [Int.sub_self, Int.zero_sub, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
          Int.add_right_comm ((x.toNat : Int) + _), Int.add_assoc (x.toNat : Int),
          Int.add_right_neg, Int.add_zero, ← Int.sub_eq_add_neg] at h3
      exact ⟨fun _ => ⟨hlo,
        Int.lt_trans (int_sub_lt_zero (Int.ofNat_lt.mpr x.isLt)) (d_true rfl)⟩, fun _ => hlhs⟩

theorem bv64_ofInt_add_inline {a b : Int} (ha : isInlineInt a) (hb : isInlineInt b) :
    (BitVec.ofInt 64 a + BitVec.ofInt 64 b).toInt = a + b := by
  rw [← BitVec.ofInt_add, BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (Int.le_trans (d_true rfl) (Int.add_le_add ha.1 hb.1))
    (Int.lt_of_lt_of_le (Int.add_lt_add ha.2 hb.2) (d_true rfl))

theorem bv64_ofInt_sub_inline {a b : Int} (ha : isInlineInt a) (hb : isInlineInt b) :
    (BitVec.ofInt 64 a - BitVec.ofInt 64 b).toInt = a - b := by
  rw [BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add, ← Int.sub_eq_add_neg,
    BitVec.toInt_ofInt, Int.sub_eq_add_neg]
  exact Int.bmod_eq_of_le (Int.le_trans (d_true rfl) (Int.add_le_add ha.1 (Int.neg_le_neg
    (Int.le_of_lt hb.2))))
    (Int.lt_of_lt_of_le (Int.add_lt_add_of_lt_of_le ha.2 (Int.neg_le_neg hb.1)) (d_true rfl))

theorem bv64_sign_mag (x : BitVec 64) :
    (x >>> 63#64 = if x.toInt < 0 then 1#64 else 0#64) ∧
    (if x.toInt < 0 then 0#64 - x else x).toNat = x.toInt.natAbs := by
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, show (63#64).toNat = 63 from rfl,
      Nat.shiftRight_eq_div_pow, BitVec.toInt]
    by_cases hmul : 2 * x.toNat < 2 ^ 64
    · rw [ite_eq_left hmul, ite_eq_right (Int.not_lt.mpr (Int.natCast_nonneg _)),
        show (0#64).toNat = 0 from rfl,
          Nat.div_eq_of_lt (Nat.lt_of_mul_lt_mul_left (p64_eq ▸ hmul))]
    · have hx63 := Nat.le_of_mul_le_mul_left (p64_eq ▸ Nat.le_of_not_lt hmul) (d_true rfl)
      rw [ite_eq_right hmul, ite_eq_left (int_sub_lt_zero (Int.ofNat_lt.mpr x.isLt)),
        show (1#64).toNat = 1 from rfl, div_p63_eq_one hx63 x.isLt]
  · rw [BitVec.toInt]
    by_cases hmul : 2 * x.toNat < 2 ^ 64
    · rw [ite_eq_left hmul, ite_eq_right (Int.not_lt.mpr (Int.natCast_nonneg _)),
      Int.natAbs_natCast]
    · have hpos : 0 < x.toNat := Nat.lt_of_lt_of_le (d_true rfl)
        (Nat.le_of_mul_le_mul_left (p64_eq ▸ Nat.le_of_not_lt hmul) (d_true rfl))
      have hsub_eq : (x.toNat : Int) - ((2 ^ 64 : Nat) : Int) = -((2 ^ 64 - x.toNat : Nat)
        : Int) := by
        rw [Int.ofNat_sub (Nat.le_of_lt x.isLt), Int.neg_sub]
      rw [ite_eq_right hmul, ite_eq_left (int_sub_lt_zero (Int.ofNat_lt.mpr x.isLt)),
        BitVec.toNat_sub, show (0#64).toNat = 0 from rfl, Nat.add_zero,
        Nat.mod_eq_of_lt (Nat.sub_lt (d_true rfl) hpos), hsub_eq, Int.natAbs_neg,
          Int.natAbs_natCast]

theorem bv64_ofNat_lt_2_62_encode {x : BitVec 64} (hi : isInlineInt x.toInt) :
    (x <<< 1#64) ||| 1#64 = encodeInline x.toInt := by
  rw [encodeInline_eq_shl_or hi, BitVec.ofInt_toInt]

/-! ## 2. `BigInt.Denotes` Characterization Lemmas -/

theorem BigInt.Denotes.ne_zero {st : PoolState} {h : BitVec 64} {z : Int}
    (hd : BigInt.Denotes st h z) : h ≠ 0#64 :=
  hd.elim (fun ⟨_, heq⟩ => heq ▸ encodeInline_ne_zero z) (fun ⟨_, hne, _⟩ => hne)
theorem BigInt.Denotes.and1_eq_one_of_inline {st : PoolState} {h : BitVec 64} {z : Int}
    (hd : BigInt.Denotes st h z) (hi : isInlineInt z) : (h &&& 1#64) = 1#64 :=
  hd.elim (fun ⟨_, heq⟩ => heq ▸ encodeInline_and1 z) (fun ⟨hni, _⟩ => absurd hi hni)
theorem BigInt.Denotes.and1_eq_zero_of_not_inline {st : PoolState} {h : BitVec 64} {z : Int}
    (hd : BigInt.Denotes st h z) (hni : ¬ isInlineInt z) : (h &&& 1#64) = 0#64 :=
  hd.elim (fun ⟨hi, _⟩ => absurd hi hni) (fun ⟨_, _, hev, _⟩ => hev)
theorem BigInt.Denotes.inline_iff {st : PoolState} {h : BitVec 64} {z : Int}
    (hd : BigInt.Denotes st h z) : (h &&& 1#64) ≠ 0#64 ↔ isInlineInt z :=
  ⟨fun hne => hd.elim (fun ⟨hi, _⟩ => hi) (fun ⟨_, _, hev, _⟩ => absurd hev hne),
   fun hi => by rw [BigInt.Denotes.and1_eq_one_of_inline hd hi]; exact d_true rfl⟩
theorem BigInt.Denotes.eq_one_iff {st : PoolState} {h : BitVec 64} {z : Int}
    (hd : BigInt.Denotes st h z) : h = 1#64 ↔ z = 0 :=
  ⟨fun h1 => hd.elim (fun ⟨hi, heq⟩ => (encodeInline_eq_one_iff hi).mp (heq.symm.trans h1))
      (fun ⟨_, _, hev, _⟩ => absurd (h1 ▸ hev) (d_true rfl)),
   by rintro rfl; rcases hd with ⟨_, rfl⟩ | ⟨hni, _⟩
      · exact encodeInline_zero
      · exact absurd isInlineInt_zero hni⟩

theorem BigInt.Denotes.eq_three_iff {st : PoolState} {h : BitVec 64} {z : Int}
    (hd : BigInt.Denotes st h z) : h = 3#64 ↔ z = 1 :=
  ⟨fun h3 => hd.elim (fun ⟨hi, heq⟩ => (encodeInline_eq_three_iff hi).mp (heq.symm.trans h3))
      (fun ⟨_, _, hev, _⟩ => absurd (h3 ▸ hev) (d_true rfl)),
   by rintro rfl; rcases hd with ⟨_, rfl⟩ | ⟨hni, _⟩
      · exact encodeInline_one
      · exact absurd isInlineInt_one hni⟩

theorem BigInt.Denotes.eq_unique {st : PoolState} {h : BitVec 64} {za zb : Int}
    (ha : BigInt.Denotes st h za) (hb : BigInt.Denotes st h zb) : za = zb := by
  rcases ha with ⟨hia, rfl⟩ | ⟨_, _, heva, _, _, hnam, _, hhdra, hvala, _⟩
  · rcases hb with ⟨hib, heq⟩ | ⟨_, _, hevb, _⟩
    · exact encodeInline_inj hia hib heq
    · rw [encodeInline_and1] at hevb; exact absurd hevb (d_true rfl)
  · rcases hb with ⟨_, heq⟩ | ⟨_, _, _, _, _, hnbm, _, hhdrb, hvalb, _⟩
    · rw [heq, encodeInline_and1] at heva; exact absurd heva (d_true rfl)
    · have hhdrN := congrArg BitVec.toNat (hhdra.symm.trans hhdrb)
      simp only [BitVec.toNat_ofNat] at hhdrN
      rw [Nat.mod_eq_of_lt (hdr_lt_p64 hnam), Nat.mod_eq_of_lt (hdr_lt_p64 hnbm)] at hhdrN
      have hn_eq : biLimbs za = biLimbs zb := by
        have hd := congrArg (· / 2) hhdrN
        rw [Nat.mul_add_div (d_true (p := 0 < 2) rfl), Nat.mul_add_div (d_true (p := 0 < 2) rfl),
          show (if za < 0 then 1 else 0) / 2 = 0 by by_cases h : za < 0 <;> simp [h],
          show (if zb < 0 then 1 else 0) / 2 = 0 by by_cases h : zb < 0 <;> simp [h],
          Nat.add_zero, Nat.add_zero] at hd; exact hd
      have hsgn := Nat.add_left_cancel (hn_eq ▸ hhdrN)
      have habs : za.natAbs = zb.natAbs := by rw [← hvala, ← hvalb, hn_eq]
      by_cases hsa : za < 0
      · have hsb : zb < 0 := by
          by_cases hsb' : zb < 0
          · exact hsb'
          · rw [ite_eq_left hsa, ite_eq_right hsb'] at hsgn; exact absurd hsgn (d_true rfl)
        rw [int_eq_neg_natAbs hsa, int_eq_neg_natAbs hsb, habs]
      · have hsb : ¬zb < 0 := fun hsb' => by
          rw [ite_eq_right hsa, ite_eq_left hsb'] at hsgn; exact absurd hsgn (d_true rfl)
        rw [← Int.natAbs_of_nonneg (Int.not_lt.mp hsa),
          ← Int.natAbs_of_nonneg (Int.not_lt.mp hsb), habs]

theorem BigInt.Denotes.biLimbs_lt_max {st : PoolState} {h : BitVec 64} {z : Int}
    (hd : BigInt.Denotes st h z) : biLimbs z < biMaxLimbs := by
  rcases hd with ⟨hi, _⟩ | ⟨_, _, _, _, _, hlt, _⟩
  · unfold biLimbs biMaxLimbs
    by_cases hz : z = 0
    · subst hz; exact d_true rfl
    · rw [limbLenNat_eq_one_of_pos_lt (Int.natAbs_pos.mpr hz) (natAbs_lt_p64_of_inl hi)]
      exact d_true rfl
  · exact hlt

/-! ## 3. `biLimbs` Arithmetic Bounds -/

theorem biLimbs_zero : biLimbs 0 = 0 := rfl
theorem biLimbs_one : biLimbs 1 = 1 := limbLenNat_eq_one_of_pos_lt (d_true rfl) (d_true rfl)
theorem biLimbs_neg (z : Int) : biLimbs (-z) = biLimbs z := by simp [biLimbs, Int.natAbs_neg]
theorem biLimbs_inline {z : Int} (h : isInlineInt z) : biLimbs z = if z = 0 then 0 else 1 := by
  unfold biLimbs; by_cases hz : z = 0
  · subst hz; rfl
  · simp only [hz, ↓reduceIte]
    exact limbLenNat_eq_one_of_pos_lt (Int.natAbs_pos.mpr hz) (natAbs_lt_p64_of_inl h)

theorem biLimbs_of_toInt (x : BitVec 64) : biLimbs x.toInt ≤ 1 := by
  unfold biLimbs; by_cases hz : x.toInt = 0
  · rw [hz]; exact d_true rfl
  · have hlt : x.toInt.natAbs < 2 ^ 64 := by
      by_cases h0 : 0 ≤ x.toInt
      · exact Nat.lt_trans (Int.ofNat_lt.mp (by
          rw [Int.natAbs_of_nonneg h0]; exact BitVec.toInt_lt)) p63_lt_p64
      · exact Nat.lt_of_le_of_lt (Int.ofNat_le.mp (Int.neg_le_neg_iff.mp (by
          rw [← int_eq_neg_natAbs (Int.not_le.mp h0)]; simpa using BitVec.le_toInt (x :=
            x)))) p63_lt_p64
    rw [limbLenNat_eq_one_of_pos_lt (Int.natAbs_pos.mpr hz) hlt]; exact Nat.le_refl 1

theorem biLimbs_le_of_natAbs_le {a b : Int} (h : a.natAbs ≤ b.natAbs) : biLimbs a ≤ biLimbs b :=
  limbLenNat_mono h
theorem limbLenNat_le_of_lt_pow {n k : Nat} (h : n < 2 ^ (64 * k)) : limbLenNat n ≤ k := by
  by_cases hn : n = 0
  · subst hn; simp [limbLenNat]
  · unfold limbLenNat; simp only [hn, ↓reduceIte]
    exact Nat.succ_le_of_lt (Nat.div_lt_of_lt_mul ((Nat.log2_lt hn).mpr h))

theorem biLimbs_add_le (a b : Int) : biLimbs (a + b) ≤ max (biLimbs a) (biLimbs b) + 1 := by
  unfold biLimbs; apply limbLenNat_le_of_lt_pow
  let m := max (limbLenNat a.natAbs) (limbLenNat b.natAbs)
  have ha' : a.natAbs < 2 ^ (64 * m) := Nat.lt_of_lt_of_le limbLenNat_lt_pow
    (Nat.pow_le_pow_right (d_true rfl) (Nat.mul_le_mul_left 64 (Nat.le_max_left _ _)))
  have hb' : b.natAbs < 2 ^ (64 * m) := Nat.lt_of_lt_of_le limbLenNat_lt_pow
    (Nat.pow_le_pow_right (d_true rfl) (Nat.mul_le_mul_left 64 (Nat.le_max_right _ _)))
  have hlt2 := Nat.lt_of_le_of_lt (Int.natAbs_add_le a b) (Nat.two_mul _ ▸ Nat.add_lt_add ha' hb')
  exact Nat.lt_of_lt_of_le hlt2 (by
    rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ (d_true rfl))

theorem biLimbs_sub_le (a b : Int) : biLimbs (a - b) ≤ max (biLimbs a) (biLimbs b) + 1 := by
  rw [Int.sub_eq_add_neg, ← biLimbs_neg b]; exact biLimbs_add_le a (-b)
theorem biLimbs_mul_le (a b : Int) : biLimbs (a * b) ≤ biLimbs a + biLimbs b := by
  unfold biLimbs; apply limbLenNat_le_of_lt_pow; rw [Int.natAbs_mul, Nat.mul_add, Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt limbLenNat_lt_pow limbLenNat_lt_pow
theorem int_ediv_natAbs_le (a b : Int) (hb : b ≠ 0) : (a.ediv b).natAbs ≤ a.natAbs := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact Nat.div_le_self m n
    | negSucc n =>
      rw [show (Int.ofNat m).ediv (Int.negSucc n) = -(Int.ofNat (m / (n + 1))) from rfl,
        Int.natAbs_neg]; exact Nat.div_le_self m (n + 1)
  | negSucc m =>
    cases b with
    | ofNat n =>
      cases n with
      | zero => exact absurd rfl hb
      | succ k => exact Nat.succ_le_succ (Nat.div_le_self m (k + 1))
    | negSucc n => exact Nat.succ_le_succ (Nat.div_le_self m (n + 1))

theorem biLimbs_ediv_le (a b : Int) (hb : b ≠ 0) : biLimbs (a.ediv b) ≤ biLimbs a :=
  biLimbs_le_of_natAbs_le (int_ediv_natAbs_le a b hb)
theorem biLimbs_emod_le (a b : Int) (hb : b ≠ 0) : biLimbs (a.emod b) ≤ biLimbs b :=
  biLimbs_le_of_natAbs_le (Nat.le_of_lt (Int.ofNat_lt.mp
    (Int.natAbs_of_nonneg (Int.emod_nonneg a hb) ▸ Int.emod_lt a hb)))
theorem biLimbs_gcd_le (a b : Int) :
    biLimbs (Nat.gcd a.natAbs b.natAbs : Int) ≤ max (biLimbs a) (biLimbs b) := by
  by_cases ha : a.natAbs = 0
  · rw [ha, Nat.gcd_zero_left]; simpa [biLimbs] using Nat.le_max_right (biLimbs a) (biLimbs b)
  · have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero ha) (Nat.gcd_dvd_left a.natAbs b.natAbs)
    exact Nat.le_trans (by unfold biLimbs; simpa using limbLenNat_mono hle) (Nat.le_max_left _ _)

/-! ## 4. Euclidean `Int.ediv` / `Int.emod` Sign-Magnitude Bridge -/

private theorem int_neg_mul_succ_add_sub (b q r : Int) :
    -(b * q + r) = -(b * (q + 1)) + (b - r) := by
  rw [Int.mul_add, Int.mul_one, Int.neg_add, Int.neg_add, Int.sub_eq_add_neg, Int.add_assoc,
    ← Int.add_assoc (-b) b (-r), Int.add_left_neg, Int.zero_add]
private theorem int_mul_sign_eq (b : Int) (m : Int) :
    b * (if b < 0 then -m else m) = (b.natAbs : Int) * m := by
  by_cases hb : b < 0
  · rw [ite_eq_left hb]; conv => lhs; rw [int_eq_neg_natAbs hb]
    rw [Int.neg_mul_neg]
  · rw [ite_eq_right hb, Int.natAbs_of_nonneg (Int.not_lt.mp hb)]

private theorem int_mul_sign_neg (b : Int) (m : Int) :
    b * (if b < 0 then m else -m) = -((b.natAbs : Int) * m) := by
  by_cases hb : b < 0
  · rw [ite_eq_left hb]; conv => lhs; rw [int_eq_neg_natAbs hb]
    rw [Int.neg_mul]
  · rw [ite_eq_right hb, Int.mul_neg, Int.natAbs_of_nonneg (Int.not_lt.mp hb)]

theorem int_ediv_emod_of_mag (a b : Int) (hb : b ≠ 0) :
    let q0 := a.natAbs / b.natAbs
    let r0 := a.natAbs % b.natAbs
    let qMag := if a < 0 ∧ r0 ≠ 0 then q0 + 1 else q0
    let rVal := if a < 0 ∧ r0 ≠ 0 then b.natAbs - r0 else r0
    let qNeg := (a < 0) ≠ (b < 0)
    a.ediv b = (if qNeg then -(qMag : Int) else (qMag : Int)) ∧
    a.emod b = (rVal : Int) := by
  dsimp only
  have hbp := Int.natAbs_pos.mpr hb
  have hrlt := Nat.mod_lt a.natAbs hbp
  have hspec : ∀ q r : Int, a = b * q + r → 0 ≤ r → r < (b.natAbs : Int) →
      a.ediv b = q ∧ a.emod b = r := by
    intro q r heq hr0 hrb
    have hmod : a.emod b = r := by
      have h1 : (b * q + r).emod b = r.emod b := Int.mul_add_emod_self_left b q r
      rw [heq, h1]
      by_cases hbn : 0 ≤ b
      · exact Int.emod_eq_of_lt hr0 (Int.natAbs_of_nonneg hbn ▸ hrb)
      · change r % b = r; rw [← Int.emod_neg]
        exact Int.emod_eq_of_lt hr0 (by
          rw [int_eq_neg_natAbs (Int.not_le.mp hbn), Int.neg_neg]; exact hrb)
    have h1 : b * a.ediv b + a.emod b = b * q + r := (Int.mul_ediv_add_emod a b).trans heq
    rw [hmod] at h1; exact ⟨Int.eq_of_mul_eq_mul_left hb (int_add_rc h1), hmod⟩
  apply hspec
  · have hdm' : (a.natAbs : Int) = (b.natAbs : Int) * ((a.natAbs / b.natAbs : Nat) : Int) +
        ((a.natAbs % b.natAbs : Nat) : Int) := by
      have := congrArg (fun n : Nat => (n : Int)) (Nat.div_add_mod a.natAbs b.natAbs).symm
      simpa [Int.natCast_add, Int.natCast_mul] using this
    by_cases ha : a < 0
    · have hite : ∀ m : Int, (if (a < 0) ≠ (b < 0) then -m else m) = if b < 0 then m else -m :=
        fun m => by by_cases h : b < 0 <;> simp [ha, h]
      rw [hite, int_mul_sign_neg]
      by_cases hr0 : a.natAbs % b.natAbs = 0
      · simp only [ha, hr0, ne_eq, not_true_eq_false, and_false, ↓reduceIte, Int.natCast_zero,
          Int.add_zero]
        conv => lhs; rw [int_eq_neg_natAbs ha, hdm', hr0, Int.natCast_zero, Int.add_zero]
      · simp only [ha, hr0, ne_eq, not_false_eq_true, and_self, ↓reduceIte, Int.natCast_add,
          Int.natCast_one, Int.ofNat_sub (Nat.le_of_lt hrlt)]
        conv => lhs; rw [int_eq_neg_natAbs ha, hdm']
        exact int_neg_mul_succ_add_sub _ _ _
    · have hite : ∀ m : Int, (if (a < 0) ≠ (b < 0) then -m else m) = if b < 0 then -m else m :=
        fun m => by by_cases h : b < 0 <;> simp [ha, h]
      rw [hite]; simp only [ha, false_and, ↓reduceIte]
      rw [int_mul_sign_eq, ← hdm', Int.natAbs_of_nonneg (Int.not_lt.mp ha)]
  · exact Int.natCast_nonneg _
  · by_cases hc : a < 0 ∧ a.natAbs % b.natAbs ≠ 0
    · rw [ite_eq_left hc]; exact Int.ofNat_lt.mpr (Nat.sub_lt hbp (Nat.pos_of_ne_zero hc.2))
    · rw [ite_eq_right hc]; exact Int.ofNat_lt.mpr hrlt

/-! ## 5. Pool Allocation & Multi-Slice `array64` Split/Join Helpers -/

theorem pool_set_extends_take {limbs : List (BitVec 64)} {len k : Nat} {v : BitVec 64}
    (hk : len ≤ k) : (limbs.set k v).take len = limbs.take len := by
  apply List.ext_getElem?; intro i; by_cases hi : i < len
  · rw [List.getElem?_take_of_lt hi, List.getElem?_take_of_lt hi,
      List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hi hk))]
  · simp [List.getElem?_take, hi]

theorem pool_splice_extends_take {limbs xs : List (BitVec 64)} {len : Nat} (hle
  : len ≤ limbs.length) :
    (limbs.take len ++ xs ++ limbs.drop (len + xs.length)).take len = limbs.take len := by
  have htl := List.length_take_of_le hle
  rw [List.append_assoc, List.take_append_of_le_length (Nat.le_of_eq htl.symm),
    List.take_of_length_le (Nat.le_of_eq htl)]

theorem array64_split4 (a : BitVec 64) (xs : List (BitVec 64)) (k1 k2 k3 : Nat)
    (hk : k1 + k2 + k3 ≤ xs.length) :
    array64 a xs =
      (array64 a (xs.take k1) ⋆ array64 (a + BitVec.ofNat 64 (8 * k1)) ((xs.drop k1).take k2) ⋆
       array64 (a + BitVec.ofNat 64 (8 * (k1 + k2))) ((xs.drop (k1 + k2)).take k3) ⋆
       array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3))) (xs.drop (k1 + k2 + k3))) := by
  rw [array64_split3 a xs k1 k2 (Nat.le_trans (Nat.le_add_right _ k3) hk)]
  have hk3 : k3 ≤ (xs.drop (k1 + k2)).length := by
    rw [List.length_drop]; exact Nat.le_sub_of_add_le (Nat.add_comm k3 _ ▸ hk)
  rw [array64_split2 (a + BitVec.ofNat 64 (8 * (k1 + k2))) (xs.drop (k1 + k2)) k3 hk3,
    ptr_add_nat_bn, List.drop_drop, ← Nat.mul_add]; sep_perm

theorem array64_join4 (a : BitVec 64) (s1 s2 s3 s4 : List (BitVec 64)) (k1 k2 k3 : Nat)
    (h1 : s1.length = k1) (h2 : s2.length = k2) (h3 : s3.length = k3) :
    (array64 a s1 ⋆ array64 (a + BitVec.ofNat 64 (8 * k1)) s2 ⋆
     array64 (a + BitVec.ofNat 64 (8 * (k1 + k2))) s3 ⋆
     array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3))) s4) =
      array64 a (s1 ++ s2 ++ s3 ++ s4) := by
  rw [array64_append, show (s1 ++ s2 ++ s3).length = k1 + k2 + k3 by
    simp only [List.length_append, h1, h2, h3], ← array64_join3 a s1 s2 s3 k1 k2 h1 h2]

theorem array64_split6 (a : BitVec 64) (xs : List (BitVec 64)) (k1 k2 k3 k4 k5 : Nat)
    (hk : k1 + k2 + k3 + k4 + k5 ≤ xs.length) :
    array64 a xs =
      (array64 a (xs.take k1) ⋆ array64 (a + BitVec.ofNat 64 (8 * k1)) ((xs.drop k1).take k2) ⋆
       array64 (a + BitVec.ofNat 64 (8 * (k1 + k2))) ((xs.drop (k1 + k2)).take k3) ⋆
       array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3))) ((xs.drop (k1 + k2 + k3)).take k4) ⋆
       array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3 + k4))) ((xs.drop (k1 + k2 + k3 + k4)).take
         k5) ⋆
       array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3 + k4 + k5))) (xs.drop (k1 + k2 + k3 + k4 +
         k5))) := by
  rw [array64_split4 a xs k1 k2 k3 (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ k4)
    (Nat.le_add_right _ k5)) hk)]
  have hk45 : k4 + k5 ≤ (xs.drop (k1 + k2 + k3)).length := by
    rw [List.length_drop]
    exact Nat.le_sub_of_add_le (by rw [Nat.add_comm, ← Nat.add_assoc]; exact hk)
  rw [array64_split3 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3))) (xs.drop (k1 + k2 + k3)) k4 k5 hk45,
    ptr_add_nat_bn, ptr_add_nat_bn, List.drop_drop, List.drop_drop,
    ← Nat.mul_add, ← Nat.mul_add, ← Nat.add_assoc (k1 + k2 + k3) k4 k5]; sep_perm

theorem array64_join6 (a : BitVec 64) (s1 s2 s3 s4 s5 s6 : List (BitVec 64))
    (k1 k2 k3 k4 k5 : Nat) (h1 : s1.length = k1) (h2 : s2.length = k2) (h3 : s3.length = k3)
    (h4 : s4.length = k4) (h5 : s5.length = k5) :
    (array64 a s1 ⋆ array64 (a + BitVec.ofNat 64 (8 * k1)) s2 ⋆
     array64 (a + BitVec.ofNat 64 (8 * (k1 + k2))) s3 ⋆
     array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3))) s4 ⋆
     array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3 + k4))) s5 ⋆
     array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3 + k4 + k5))) s6) =
      array64 a (s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6) := by
  rw [array64_append, show (s1 ++ s2 ++ s3 ++ s4 ++ s5).length = k1 + k2 + k3 + k4 + k5 by
      simp only [List.length_append, h1, h2, h3, h4, h5],
    array64_append, show (s1 ++ s2 ++ s3 ++ s4).length = k1 + k2 + k3 + k4 by
      simp only [List.length_append, h1, h2, h3, h4],
    ← array64_join4 a s1 s2 s3 s4 k1 k2 k3 h1 h2 h3]

theorem cmpResult64_eq_cmpInt64 (a b : Nat) : cmpResult64 a b = cmpInt64 (a : Int) (b : Int) := by
  unfold cmpResult64 cmpInt64; by_cases hlt : a < b
  · simp [hlt]
  · by_cases hgt : b < a <;> simp [hlt, hgt]
theorem neg_cmpResult64 (a b : Nat) : 0#64 - cmpResult64 a b = cmpInt64 (-(a : Int)) (-(b
  : Int)) := by
  unfold cmpResult64 cmpInt64; by_cases hlt : a < b
  · have h1 := Int.neg_lt_neg (Int.ofNat_lt.mpr hlt)
    simp only [hlt, Int.not_lt.mpr (Int.le_of_lt h1), h1, ↓reduceIte]; exact d_true rfl
  · by_cases hgt : b < a
    · have h1 := Int.neg_lt_neg (Int.ofNat_lt.mpr hgt)
      simp only [hlt, show a > b from hgt, h1, ↓reduceIte]; exact d_true rfl
    · have heq := Nat.le_antisymm (Nat.le_of_not_lt hgt) (Nat.le_of_not_lt hlt)
      subst heq; simp only [Nat.lt_irrefl, Int.lt_irrefl, ↓reduceIte]; exact d_true rfl

theorem cmpInt64_self (z : Int) : cmpInt64 z z = 0#64 := by unfold cmpInt64; simp

end

end LeanQbe.T.Std.BigNum.Proofs
