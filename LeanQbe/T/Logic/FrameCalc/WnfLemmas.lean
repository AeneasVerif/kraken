/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc.WnfAttr
public import LeanQbe.T.Logic.C0GrindLemmas
meta import LeanQbe.T.Logic.FrameCalc.WnfAttr

/-!
# `wnf` Declarative Simpset & Interval Proof Lemmas (`FrameCalc.WnfLemmas`)

Pure `<= std3` `@[wnf]` / `@[wnf_ext]` / `@[wnf_bit]` / `@[wnf_wrap]` / `@[wnf_or_wrap]`
theorems and interval arithmetic proof helpers split out of `WnfTactics.lean` so non-`meta`
proof modules do not deserialize `WnfTacticsCore` IR.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.FC.Wnf

/-! ## Declarative `@[wnf]` Unconditional Simpset (Rules N1, N2) -/

attribute [wnf]
  BitVec.toNat_add BitVec.toNat_sub BitVec.toNat_mul
  BitVec.toNat_udiv BitVec.toNat_umod BitVec.toNat_neg
  BitVec.toNat_and BitVec.toNat_setWidth BitVec.toNat_ofNat
  BitVec.toNat_ofBool BitVec.setWidth_eq BitVec.ofNat_toNat
  BitVec.toInt_add BitVec.toInt_sub BitVec.toInt_mul
  BitVec.toInt_neg BitVec.toInt_setWidth BitVec.toInt_ofInt
  UInt16.toNat_toBitVec UInt16.toNat_ofBitVec
  UInt32.toNat_toBitVec UInt32.toNat_ofBitVec
  UInt64.toNat_toBitVec UInt64.toNat_ofBitVec
  UInt8.toNat_add UInt8.toNat_mul UInt8.toNat_div UInt8.toNat_mod UInt8.toNat_and
  UInt8.toNat_shiftLeft UInt8.toNat_shiftRight UInt8.toNat_ofNat UInt8.toNat_ofNat'
  UInt8.toNat_toUInt16 UInt8.toNat_toUInt32 UInt8.toNat_toUInt64
  UInt16.toNat_add UInt16.toNat_mul UInt16.toNat_div UInt16.toNat_mod UInt16.toNat_and
  UInt16.toNat_shiftLeft UInt16.toNat_shiftRight UInt16.toNat_ofNat UInt16.toNat_ofNat'
  UInt16.toNat_toUInt8 UInt16.toNat_toUInt32 UInt16.toNat_toUInt64
  UInt32.toNat_add UInt32.toNat_mul UInt32.toNat_div UInt32.toNat_mod UInt32.toNat_and
  UInt32.toNat_shiftLeft UInt32.toNat_shiftRight UInt32.toNat_ofNat UInt32.toNat_ofNat'
  UInt32.toNat_toUInt8 UInt32.toNat_toUInt16 UInt32.toNat_toUInt64
  UInt64.toNat_add UInt64.toNat_mul UInt64.toNat_div UInt64.toNat_mod UInt64.toNat_and
  UInt64.toNat_shiftLeft UInt64.toNat_shiftRight UInt64.toNat_ofNat UInt64.toNat_ofNat'
  UInt64.toNat_toUInt8 UInt64.toNat_toUInt16 UInt64.toNat_toUInt32

attribute [wnf_ext]
  BitVec.toNat_or BitVec.toNat_xor BitVec.truncate_eq_setWidth
  BitVec.zeroExtend_eq_setWidth BitVec.toNat_ofInt
  BitVec.toNat_cast UInt8.toNat_toBitVec UInt8.toNat_ofBitVec
  UInt8.toBitVec_ofBitVec UInt16.toBitVec_ofBitVec
  UInt32.toBitVec_ofBitVec UInt64.toBitVec_ofBitVec
  UInt8.toNat_or UInt8.toNat_xor UInt16.toNat_or UInt16.toNat_xor
  UInt32.toNat_or UInt32.toNat_xor UInt64.toNat_or UInt64.toNat_xor

@[wnf] theorem toNat_zeroExtend {v w : Nat} (x : BitVec v) :
    (x.zeroExtend w).toNat = x.toNat % 2 ^ w :=
  BitVec.toNat_setWidth w x

@[wnf] theorem toNat_extractLsb'_eq {w : Nat} (x : BitVec w) (s len : Nat) :
    (x.extractLsb' s len).toNat = (x.toNat / 2 ^ s) % 2 ^ len := by
  simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]

@[wnf] theorem toNat_append_eq {m n : Nat} (a : BitVec m) (b : BitVec n) :
    (a ++ b).toNat = 2 ^ n * a.toNat + b.toNat := by
  rw [BitVec.toNat_append, Nat.shiftLeft_eq, Nat.mul_comm]
  exact nat_or_eq_add_of_mod_lt (Nat.mul_mod_right (2 ^ n) a.toNat) b.isLt

@[wnf] theorem int64_toUInt64_toNat (x : BitVec 64) :
    (Int64.ofBitVec x).toUInt64.toNat = x.toNat := rfl

@[wnf] theorem int64_toBitVec_ofBitVec (x : BitVec 64) :
    (Int64.ofBitVec x).toBitVec = x :=
  Int64.toBitVec_ofBitVec x

@[wnf] theorem bv_toInt_zero {w : Nat} : (0#w : BitVec w).toInt = 0 := BitVec.toInt_zero
@[wnf] theorem bv_toInt_one {w : Nat} : (1#w : BitVec w).toInt = (1 : Int).bmod (2 ^ w) := by
  change (BitVec.ofNat w 1).toInt = _; exact BitVec.toInt_ofNat 1

@[wnf] theorem uint8_toNat_sub (a b : UInt8) :
    (a - b).toNat = (2 ^ 8 - b.toNat + a.toNat) % 2 ^ 8 :=
  BitVec.toNat_sub a.toBitVec b.toBitVec

@[wnf] theorem uint16_toNat_sub (a b : UInt16) :
    (a - b).toNat = (2 ^ 16 - b.toNat + a.toNat) % 2 ^ 16 :=
  BitVec.toNat_sub a.toBitVec b.toBitVec

@[wnf] theorem uint32_toNat_sub (a b : UInt32) :
    (a - b).toNat = (2 ^ 32 - b.toNat + a.toNat) % 2 ^ 32 :=
  BitVec.toNat_sub a.toBitVec b.toBitVec

@[wnf] theorem uint64_toNat_sub (a b : UInt64) :
    (a - b).toNat = (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 :=
  BitVec.toNat_sub a.toBitVec b.toBitVec

@[wnf] theorem uint8_toNat_neg (a : UInt8) : (-a).toNat = (2 ^ 8 - a.toNat) % 2 ^ 8 :=
  BitVec.toNat_neg a.toBitVec

@[wnf] theorem uint16_toNat_neg (a : UInt16) : (-a).toNat = (2 ^ 16 - a.toNat) % 2 ^ 16 :=
  BitVec.toNat_neg a.toBitVec

@[wnf] theorem uint32_toNat_neg (a : UInt32) : (-a).toNat = (2 ^ 32 - a.toNat) % 2 ^ 32 :=
  BitVec.toNat_neg a.toBitVec

@[wnf] theorem uint64_toNat_neg (a : UInt64) : (-a).toNat = (2 ^ 64 - a.toNat) % 2 ^ 64 :=
  BitVec.toNat_neg a.toBitVec

@[wnf] theorem uint8_le_eq (x y : UInt8) : (x ≤ y) = (x.toNat ≤ y.toNat) :=
  propext UInt8.le_iff_toNat_le

@[wnf] theorem uint8_lt_eq (x y : UInt8) : (x < y) = (x.toNat < y.toNat) :=
  propext UInt8.lt_iff_toNat_lt

@[wnf] theorem uint16_le_eq (x y : UInt16) : (x ≤ y) = (x.toNat ≤ y.toNat) :=
  propext UInt16.le_iff_toNat_le

@[wnf] theorem uint16_lt_eq (x y : UInt16) : (x < y) = (x.toNat < y.toNat) :=
  propext UInt16.lt_iff_toNat_lt

@[wnf] theorem uint32_le_eq (x y : UInt32) : (x ≤ y) = (x.toNat ≤ y.toNat) :=
  propext UInt32.le_iff_toNat_le

@[wnf] theorem uint32_lt_eq (x y : UInt32) : (x < y) = (x.toNat < y.toNat) :=
  propext UInt32.lt_iff_toNat_lt

@[wnf] theorem uint64_le_eq (x y : UInt64) : (x ≤ y) = (x.toNat ≤ y.toNat) :=
  propext UInt64.le_iff_toNat_le

@[wnf] theorem uint64_lt_eq (x y : UInt64) : (x < y) = (x.toNat < y.toNat) :=
  propext UInt64.lt_iff_toNat_lt

@[wnf] theorem beq_uint8_eq_true (x y : UInt8) : ((x == y) = true) = (x = y) :=
  propext beq_iff_eq

@[wnf] theorem beq_uint8_eq_false (x y : UInt8) : ((x == y) = false) = (x ≠ y) :=
  propext beq_eq_false_iff_ne

@[wnf] theorem beq_uint16_eq_true (x y : UInt16) : ((x == y) = true) = (x = y) :=
  propext beq_iff_eq

@[wnf] theorem beq_uint16_eq_false (x y : UInt16) : ((x == y) = false) = (x ≠ y) :=
  propext beq_eq_false_iff_ne

@[wnf] theorem beq_uint32_eq_true (x y : UInt32) : ((x == y) = true) = (x = y) :=
  propext beq_iff_eq

@[wnf] theorem beq_uint32_eq_false (x y : UInt32) : ((x == y) = false) = (x ≠ y) :=
  propext beq_eq_false_iff_ne

@[wnf] theorem beq_uint64_eq_true (x y : UInt64) : ((x == y) = true) = (x = y) :=
  propext beq_iff_eq

@[wnf] theorem beq_uint64_eq_false (x y : UInt64) : ((x == y) = false) = (x ≠ y) :=
  propext beq_eq_false_iff_ne

@[wnf_bit high] theorem toNat_and_not_two_pow_sub_one {w : Nat} (x : BitVec w) (k : Nat) :
    (x &&& ~~~(BitVec.ofNat w (2 ^ k - 1))).toNat = x.toNat - x.toNat % 2 ^ k := by
  have heq : x &&& ~~~(BitVec.ofNat w (2 ^ k - 1)) = (x >>> k) <<< k := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat,
      Nat.testBit_two_pow_sub_one, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases hik : i < k
    · simp [hi, hik]
    · have hge : k ≤ i := Nat.le_of_not_lt hik
      simp [hi, hik, Nat.add_sub_cancel' hge]
  rw [heq, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq]
  have hle : (x.toNat / 2 ^ k) * 2 ^ k ≤ x.toNat := Nat.div_mul_le_self x.toNat (2 ^ k)
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hle x.isLt), Nat.mul_comm]
  exact Nat.eq_sub_of_add_eq (Nat.div_add_mod x.toNat (2 ^ k))

@[wnf_bit high] theorem toNat_and_neg_two_pow {w : Nat} (x : BitVec w) (k : Nat) :
    (x &&& -(BitVec.ofNat w (2 ^ k))).toNat = x.toNat - x.toNat % 2 ^ k := by
  rw [bv_neg_two_pow_eq_not_sub_one, toNat_and_not_two_pow_sub_one]

@[wnf_bit] theorem nat_and_toNat_not_two_pow_sub_one {w : Nat} (x : BitVec w) (k : Nat) :
    x.toNat &&& (~~~(BitVec.ofNat w (2 ^ k - 1))).toNat = x.toNat - x.toNat % 2 ^ k := by
  rw [← BitVec.toNat_and, toNat_and_not_two_pow_sub_one]

@[wnf_bit] theorem nat_and_neg_two_pow_mod {w : Nat} (x : BitVec w) (k : Nat) :
    x.toNat &&& (2 ^ w - 2 ^ k % 2 ^ w) % 2 ^ w = x.toNat - x.toNat % 2 ^ k := by
  have hneg : (-(BitVec.ofNat w (2 ^ k))).toNat = (2 ^ w - 2 ^ k % 2 ^ w) % 2 ^ w := by
    rw [BitVec.toNat_neg, BitVec.toNat_ofNat]
  rw [← hneg, ← BitVec.toNat_and, toNat_and_neg_two_pow]

@[wnf_bit] theorem nat_and_neg_two_pow {w : Nat} (x : BitVec w) (k : Nat) :
    x.toNat &&& (2 ^ w - 2 ^ k) = x.toNat - x.toNat % 2 ^ k :=
  nat_and_high_mask x.isLt rfl

@[wnf_bit] theorem nat_xor_one_div_two (a : Nat) : (a ^^^ 1) / 2 = a / 2 := by
  simpa using Nat.xor_div_two_pow (a := a) (b := 1) (n := 1)

@[wnf_bit] theorem nat_xor_one_self (a : Nat) : (a ^^^ 1) ^^^ 1 = a := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

@[wnf_bit] theorem toNat_xor_one_div_two {w : Nat} (x : BitVec w) :
    (x ^^^ BitVec.ofNat w 1).toNat / 2 = x.toNat / 2 := by
  cases w with
  | zero => simp [BitVec.eq_nil x]
  | succ k =>
    have h1 : (BitVec.ofNat (k + 1) 1).toNat = 1 :=
      Nat.mod_eq_of_lt (Nat.one_lt_two_pow (Nat.succ_ne_zero k))
    rw [BitVec.toNat_xor, h1, nat_xor_one_div_two]

@[wnf_bit] theorem toNat_xor_ofNat_one_div_two {w : Nat} (x : BitVec w) :
    (x ^^^ (1 : BitVec w)).toNat / 2 = x.toNat / 2 :=
  toNat_xor_one_div_two x

@[wnf] theorem toNat_shiftLeft_nat {w : Nat} (x : BitVec w) (n : Nat) :
    (x <<< n).toNat = (2 ^ n * x.toNat) % 2 ^ w := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]

@[wnf] theorem toNat_shiftLeft_bv {w w' : Nat} (x : BitVec w) (y : BitVec w') :
    (x <<< y).toNat = (2 ^ y.toNat * x.toNat) % 2 ^ w := by
  rw [BitVec.shiftLeft_eq', toNat_shiftLeft_nat]

@[wnf] theorem toNat_ushiftRight_nat {w : Nat} (x : BitVec w) (n : Nat) :
    (x >>> n).toNat = x.toNat / 2 ^ n := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

@[wnf] theorem toNat_ushiftRight_bv {w w' : Nat} (x : BitVec w) (y : BitVec w') :
    (x >>> y).toNat = x.toNat / 2 ^ y.toNat := by
  rw [BitVec.ushiftRight_eq', toNat_ushiftRight_nat]

@[wnf] theorem nat_shiftLeft_eq (a n : Nat) : a <<< n = 2 ^ n * a := by
  rw [Nat.shiftLeft_eq, Nat.mul_comm]

@[wnf] theorem nat_shiftRight_eq (a n : Nat) : a >>> n = a / 2 ^ n :=
  Nat.shiftRight_eq_div_pow a n

@[wnf] theorem toNat_OfNat_ofNat (w a : Nat) :
    (OfNat.ofNat a : BitVec w).toNat = a % 2 ^ w :=
  Lean.Grind.BitVec.toNat_OfNat_ofNat w a

@[wnf] theorem toInt_OfNat_ofNat (w a : Nat) :
    (OfNat.ofNat a : BitVec w).toInt = Int.bmod a (2 ^ w) := by
  change (BitVec.ofNat w a).toInt = Int.bmod a (2 ^ w)
  exact BitVec.toInt_ofNat (n := w) a

@[wnf] theorem bv_le_eq {w : Nat} (x y : BitVec w) : (x ≤ y) = (x.toNat ≤ y.toNat) :=
  propext BitVec.le_def

@[wnf] theorem bv_lt_eq {w : Nat} (x y : BitVec w) : (x < y) = (x.toNat < y.toNat) :=
  propext BitVec.lt_def

@[wnf] theorem bv_ult_eq_true {w : Nat} (x y : BitVec w) :
    (x.ult y = true) = (x.toNat < y.toNat) := by
  rw [BitVec.ult_eq_decide]; exact decide_eq_true_eq

@[wnf] theorem bv_ult_eq_false {w : Nat} (x y : BitVec w) :
    (x.ult y = false) = (y.toNat ≤ x.toNat) := by
  rw [BitVec.ult_eq_decide, propext decide_eq_false_iff_not]; exact propext Nat.not_lt

@[wnf] theorem bv_ule_eq_true {w : Nat} (x y : BitVec w) :
    (x.ule y = true) = (x.toNat ≤ y.toNat) := by
  rw [BitVec.ule_eq_decide]; exact decide_eq_true_eq

@[wnf] theorem bv_ule_eq_false {w : Nat} (x y : BitVec w) :
    (x.ule y = false) = (y.toNat < x.toNat) := by
  rw [BitVec.ule_eq_decide, propext decide_eq_false_iff_not]; exact propext Nat.not_le

@[wnf] theorem bv_slt_eq_true {w : Nat} (x y : BitVec w) :
    (x.slt y = true) = (x.toInt < y.toInt) := by
  rw [BitVec.slt_eq_decide]; exact decide_eq_true_eq

@[wnf] theorem bv_slt_eq_false {w : Nat} (x y : BitVec w) :
    (x.slt y = false) = (y.toInt ≤ x.toInt) := by
  rw [BitVec.slt_eq_decide, propext decide_eq_false_iff_not]; exact propext Int.not_lt

@[wnf] theorem bv_sle_eq_true {w : Nat} (x y : BitVec w) :
    (x.sle y = true) = (x.toInt ≤ y.toInt) := by
  rw [BitVec.sle_eq_decide]; exact decide_eq_true_eq

@[wnf] theorem bv_sle_eq_false {w : Nat} (x y : BitVec w) :
    (x.sle y = false) = (y.toInt < x.toInt) := by
  rw [BitVec.sle_eq_decide, propext decide_eq_false_iff_not]; exact propext Int.not_le

@[wnf] theorem decide_eq_true_prop {p : Prop} [Decidable p] : (decide p = true) = p :=
  decide_eq_true_eq

@[wnf] theorem decide_eq_false_prop {p : Prop} [Decidable p] : (decide p = false) = ¬p :=
  propext decide_eq_false_iff_not

@[wnf] theorem not_bool_eq_true (b : Bool) : ((!b) = true) = (b = false) := by
  cases b <;> decide

@[wnf] theorem not_bool_eq_false (b : Bool) : ((!b) = false) = (b = true) := by
  cases b <;> decide

@[wnf] theorem not_prop_bool_eq_true (b : Bool) : (¬ (b = true)) = (b = false) := by
  cases b <;> decide
@[wnf] theorem not_prop_bool_eq_false (b : Bool) : (¬ (b = false)) = (b = true) := by
  cases b <;> decide
@[wnf] theorem bne_eq_true_iff {α : Type} [BEq α] [LawfulBEq α] (x y : α) :
    ((x != y) = true) = (x ≠ y) := propext bne_iff_ne
@[wnf] theorem bne_eq_false_iff {α : Type} [BEq α] [LawfulBEq α] (x y : α) :
    ((x != y) = false) = (x = y) := by simp
@[wnf_bit] theorem nat_and_two_pow_sub_one (a k : Nat) : a &&& (2 ^ k - 1) = a % 2 ^ k :=
  Nat.and_two_pow_sub_one_eq_mod a k
@[wnf_bit] theorem nat_and_two_pow_sub_one_comm (a k : Nat) : (2 ^ k - 1) &&& a = a % 2 ^ k := by
  rw [Nat.and_comm]; exact Nat.and_two_pow_sub_one_eq_mod a k
@[wnf_bit] theorem bv_getLsbD_zero_eq_false {w : Nat} (x : BitVec w) :
    (x.getLsbD 0 = false) = (x.toNat % 2 = 0) := by
  rw [BitVec.getLsbD, Nat.testBit_zero, propext decide_eq_false_iff_not]; exact propext (by omega)
@[wnf_bit] theorem bv_getLsbD_zero_eq_true {w : Nat} (x : BitVec w) :
    (x.getLsbD 0 = true) = (x.toNat % 2 = 1) := by
  rw [BitVec.getLsbD, Nat.testBit_zero, decide_eq_true_eq]

@[wnf] theorem beq_bv_eq_true {w : Nat} (x y : BitVec w) : ((x == y) = true) = (x = y) :=
  propext beq_iff_eq

@[wnf] theorem beq_bv_eq_false {w : Nat} (x y : BitVec w) : ((x == y) = false) = (x ≠ y) :=
  propext beq_eq_false_iff_ne

@[wnf] theorem beq_nat_eq_true (a b : Nat) : ((a == b) = true) = (a = b) :=
  propext beq_iff_eq

@[wnf] theorem beq_nat_eq_false (a b : Nat) : ((a == b) = false) = (a ≠ b) :=
  propext beq_eq_false_iff_ne

@[wnf] theorem nat_not_le (a b : Nat) : (¬a ≤ b) = (b < a) :=
  propext Nat.not_le

@[wnf] theorem nat_not_lt (a b : Nat) : (¬a < b) = (b ≤ a) :=
  propext Nat.not_lt

@[wnf] theorem int_not_le (a b : Int) : (¬a ≤ b) = (b < a) :=
  propext Int.not_le

@[wnf] theorem int_not_lt (a b : Int) : (¬a < b) = (b ≤ a) :=
  propext Int.not_lt

@[wnf] theorem not_not_nat_le (a b : Nat) : (¬¬a ≤ b) = (a ≤ b) :=
  propext Decidable.not_not

@[wnf] theorem not_not_nat_lt (a b : Nat) : (¬¬a < b) = (a < b) :=
  propext Decidable.not_not

@[wnf] theorem not_not_int_le (a b : Int) : (¬¬a ≤ b) = (a ≤ b) :=
  propext Decidable.not_not

@[wnf] theorem not_not_int_lt (a b : Int) : (¬¬a < b) = (a < b) :=
  propext Decidable.not_not

@[wnf] theorem nat_add_zero (a : Nat) : a + 0 = a := Nat.add_zero a
@[wnf] theorem nat_zero_add (a : Nat) : 0 + a = a := Nat.zero_add a
@[wnf] theorem nat_mul_one (a : Nat) : a * 1 = a := Nat.mul_one a
@[wnf] theorem nat_one_mul (a : Nat) : 1 * a = a := Nat.one_mul a
@[wnf] theorem nat_mul_zero (a : Nat) : a * 0 = 0 := Nat.mul_zero a
@[wnf] theorem nat_zero_mul (a : Nat) : 0 * a = 0 := Nat.zero_mul a
@[wnf] theorem nat_sub_zero (a : Nat) : a - 0 = a := Nat.sub_zero a
@[wnf] theorem nat_div_one (a : Nat) : a / 1 = a := Nat.div_one a

/-! ## Declarative `@[wnf_wrap]` Conditional Simpset (Rule N4 & Scaling) -/

@[wnf_wrap] theorem sub_wrap_elim {a b m : Nat} (hb : b ≤ a) (ha : a < m) :
    (m - b + a) % m = a - b := by
  have hbm : b ≤ m := Nat.le_trans hb (Nat.le_of_lt ha)
  rw [← Nat.sub_add_comm hbm, Nat.add_sub_assoc hb, Nat.add_mod_left]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le a b) ha)

@[wnf_wrap] theorem sub_wrap_elim_comm {a b m : Nat} (hb : b ≤ a) (ha : a < m) :
    (a + (m - b)) % m = a - b := by
  rw [Nat.add_comm]; exact sub_wrap_elim hb ha

@[wnf_wrap] theorem wrap_elim {t m : Nat} (h : t < m) : t % m = t :=
  Nat.mod_eq_of_lt h

@[wnf_wrap] theorem signed_bmod_elim {t : Int} {w : Nat} (hw : 0 < w)
    (hlo : -(2 ^ (w - 1) : Int) ≤ t) (hhi : t < (2 ^ (w - 1) : Int)) :
    t.bmod (2 ^ w) = t := by
  have h2 : (2 ^ w : Nat) = 2 * 2 ^ (w - 1) := by
    cases w with
    | zero => exact absurd hw (Nat.lt_irrefl 0)
    | succ k => simp [Nat.pow_succ, Nat.mul_comm]
  have hpow : ((2 ^ (w - 1) : Nat) : Int) = (2 : Int) ^ (w - 1) := by simp
  rw [h2, Int.bmod_eq_of_le_mul_two] <;> omega

@[wnf_wrap] theorem toInt_signExtend_of_le {w v : Nat} (x : BitVec w) (h : w ≤ v) :
    (x.signExtend v).toInt = x.toInt :=
  BitVec.toInt_signExtend_of_le h

@[wnf_wrap] theorem two_pow_mod_wrap {s w : Nat} (hs : s < w) : 2 ^ s % 2 ^ w = 2 ^ s :=
  Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hs)

@[wnf_wrap] theorem sub_one_two_pow_wrap {s w : Nat} (hs : s < w) :
    (2 ^ w - 1 + 2 ^ s) % 2 ^ w = 2 ^ s - 1 :=
  sub_wrap_elim (Nat.two_pow_pos s) (Nat.pow_lt_pow_right (by decide) hs)

@[wnf_wrap] theorem nat_mul_div_cancel_left {c t : Nat} (hc : 0 < c) : c * t / c = t :=
  Nat.mul_div_cancel_left t hc

@[wnf_wrap] theorem nat_mul_div_cancel_right {c t : Nat} (hc : 0 < c) : t * c / c = t :=
  Nat.mul_div_cancel t hc

@[wnf_or_wrap] theorem toNat_shiftLeft_or {w : Nat} (x y : BitVec w) (k : Nat)
    (hy : y.toNat < 2 ^ k) (hx : 2 ^ k * x.toNat < 2 ^ w) :
    ((x <<< k) ||| y).toNat = 2 ^ k * x.toNat + y.toNat := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm,
    Nat.mod_eq_of_lt hx]
  exact nat_or_eq_add_of_mod_lt (Nat.mul_mod_right (2 ^ k) x.toNat) hy

@[wnf_or_wrap] theorem toNat_or_shiftLeft {w : Nat} (y x : BitVec w) (k : Nat)
    (hy : y.toNat < 2 ^ k) (hx : 2 ^ k * x.toNat < 2 ^ w) :
    (y ||| (x <<< k)).toNat = y.toNat + 2 ^ k * x.toNat := by
  rw [BitVec.or_comm, toNat_shiftLeft_or x y k hy hx, Nat.add_comm]

@[wnf_or_wrap] theorem toNat_shiftLeft_bv_or {w w' : Nat} (x y : BitVec w) (kv : BitVec w')
    (hy : y.toNat < 2 ^ kv.toNat) (hx : 2 ^ kv.toNat * x.toNat < 2 ^ w) :
    ((x <<< kv) ||| y).toNat = 2 ^ kv.toNat * x.toNat + y.toNat := by
  rw [BitVec.shiftLeft_eq']; exact toNat_shiftLeft_or x y kv.toNat hy hx

@[wnf_or_wrap] theorem toNat_or_shiftLeft_bv {w w' : Nat} (y x : BitVec w) (kv : BitVec w')
    (hy : y.toNat < 2 ^ kv.toNat) (hx : 2 ^ kv.toNat * x.toNat < 2 ^ w) :
    (y ||| (x <<< kv)).toNat = y.toNat + 2 ^ kv.toNat * x.toNat := by
  rw [BitVec.shiftLeft_eq']; exact toNat_or_shiftLeft y x kv.toNat hy hx

/-! ## Helper Lemmas for Targeted Simprocs & Interval Proof Construction -/

theorem bv_eq_toNat {w : Nat} (a b : BitVec w) : (a = b) = (a.toNat = b.toNat) :=
  propext BitVec.toNat_eq

theorem nat_and_mask {a m k : Nat} (hm : m = 2 ^ k - 1) : a &&& m = a % 2 ^ k := by
  subst hm; exact Nat.and_two_pow_sub_one_eq_mod a k

theorem nat_mul_comm_const (t c : Nat) : t * c = c * t :=
  Nat.mul_comm t c

theorem nat_mul_assoc_const (c1 c2 t : Nat) : c1 * (c2 * t) = (c1 * c2) * t :=
  (Nat.mul_assoc c1 c2 t).symm

theorem nat_le_of_ble {a b : Nat} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.le_of_ble_eq_true h

theorem nat_lt_of_ble {a b : Nat} (h : Nat.ble (a + 1) b = true) : a < b :=
  Nat.le_of_ble_eq_true h

theorem nat_le_pred_of_lt {a b : Nat} (h : a < b) : a ≤ b - 1 :=
  Nat.le_sub_one_of_lt h

theorem nat_succ_le_of_lt {a b : Nat} (h : a < b) : a + 1 ≤ b := h

theorem nat_le_of_eq {a b : Nat} (h : a = b) : a ≤ b :=
  h ▸ Nat.le_refl a

theorem nat_ge_of_eq {a b : Nat} (h : a = b) : b ≤ a :=
  h ▸ Nat.le_refl b

theorem nat_lt_of_le_of_ble {a hi m : Nat} (ha : a ≤ hi)
    (hm : Nat.ble (hi + 1) m = true) : a < m :=
  Nat.lt_of_le_of_lt ha (Nat.le_of_ble_eq_true hm)

theorem nat_le_of_le_of_ble {a hi hi' : Nat} (ha : a ≤ hi)
    (hm : Nat.ble hi hi' = true) : a ≤ hi' :=
  Nat.le_trans ha (Nat.le_of_ble_eq_true hm)

theorem nat_ge_of_ge_of_ble {a lo lo' : Nat} (ha : lo ≤ a)
    (hm : Nat.ble lo' lo = true) : lo' ≤ a :=
  Nat.le_trans (Nat.le_of_ble_eq_true hm) ha

theorem nat_le_of_hi_le_lo {a b ha lb : Nat} (h1 : a ≤ ha) (h2 : lb ≤ b)
    (hc : Nat.ble ha lb = true) : a ≤ b :=
  Nat.le_trans h1 (Nat.le_trans (Nat.le_of_ble_eq_true hc) h2)

theorem nat_add_le_const {a b ha hb c : Nat} (h1 : a ≤ ha) (h2 : b ≤ hb)
    (hc : Nat.ble (ha + hb) c = true) : a + b ≤ c :=
  Nat.le_trans (Nat.add_le_add h1 h2) (Nat.le_of_ble_eq_true hc)

theorem nat_add_ge_const {a b la lb c : Nat} (h1 : la ≤ a) (h2 : lb ≤ b)
    (hc : Nat.ble c (la + lb) = true) : c ≤ a + b :=
  Nat.le_trans (Nat.le_of_ble_eq_true hc) (Nat.add_le_add h1 h2)

theorem nat_mul_le_const {a b ha hb c : Nat} (h1 : a ≤ ha) (h2 : b ≤ hb)
    (hc : Nat.ble (ha * hb) c = true) : a * b ≤ c :=
  Nat.le_trans (Nat.mul_le_mul h1 h2) (Nat.le_of_ble_eq_true hc)

theorem nat_mul_ge_const {a b la lb c : Nat} (h1 : la ≤ a) (h2 : lb ≤ b)
    (hc : Nat.ble c (la * lb) = true) : c ≤ a * b :=
  Nat.le_trans (Nat.le_of_ble_eq_true hc) (Nat.mul_le_mul h1 h2)

theorem nat_sub_le_const {a b ha lb c : Nat} (h1 : a ≤ ha) (h2 : lb ≤ b)
    (hc : Nat.ble (ha - lb) c = true) : a - b ≤ c := by
  have := Nat.le_of_ble_eq_true hc; omega

theorem nat_sub_ge_const {a b la hb c : Nat} (h1 : la ≤ a) (h2 : b ≤ hb)
    (hc : Nat.ble c (la - hb) = true) : c ≤ a - b := by
  have := Nat.le_of_ble_eq_true hc; omega

theorem nat_div_le_const {a ha d c : Nat} (h1 : a ≤ ha)
    (hc : Nat.ble (ha / d) c = true) : a / d ≤ c :=
  Nat.le_trans (Nat.div_le_div_right h1) (Nat.le_of_ble_eq_true hc)

theorem nat_div_ge_const {a la d c : Nat} (h1 : la ≤ a)
    (hc : Nat.ble c (la / d) = true) : c ≤ a / d :=
  Nat.le_trans (Nat.le_of_ble_eq_true hc) (Nat.div_le_div_right h1)

theorem nat_mod_le_const {a m c : Nat} (hm : Nat.ble 1 m = true)
    (hc : Nat.ble (m - 1) c = true) : a % m ≤ c :=
  Nat.le_trans (Nat.le_sub_one_of_lt (Nat.mod_lt a (Nat.le_of_ble_eq_true hm)))
    (Nat.le_of_ble_eq_true hc)

theorem nat_and_le_right_const {a b c : Nat} (hc : Nat.ble b c = true) : a &&& b ≤ c :=
  Nat.le_trans Nat.and_le_right (Nat.le_of_ble_eq_true hc)

theorem nat_bv_toNat_le_const {w c : Nat} (x : BitVec w)
    (hc : Nat.ble (2 ^ w - 1) c = true) : x.toNat ≤ c :=
  Nat.le_trans (Nat.le_sub_one_of_lt x.isLt) (Nat.le_of_ble_eq_true hc)

theorem nat_uint8_toNat_le (x : UInt8) : x.toNat ≤ 255 :=
  Nat.le_sub_one_of_lt x.toBitVec.isLt

theorem nat_bool_toNat_le (b : Bool) : b.toNat ≤ 1 := by
  cases b <;> decide

theorem nat_bv_ne_zero_ge_one {w : Nat} {x : BitVec w} (h : x ≠ BitVec.ofNat w 0) :
    1 ≤ x.toNat := by
  cases h0 : x.toNat with
  | zero =>
    exfalso; apply h
    apply BitVec.eq_of_toNat_eq
    simp [h0]
  | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)

theorem nat_ne_zero_ge_one {a : Nat} (h : a ≠ 0) : 1 ≤ a :=
  Nat.pos_of_ne_zero h

theorem nat_le_of_not_lt {a b : Nat} (h : ¬b < a) : a ≤ b :=
  Nat.le_of_not_lt h

theorem nat_lt_of_not_le {a b : Nat} (h : ¬b ≤ a) : a < b :=
  Nat.lt_of_not_le h

theorem nat_bv_lt_toNat {w : Nat} {x y : BitVec w} (h : x < y) : x.toNat < y.toNat :=
  BitVec.lt_def.mp h

theorem nat_bv_le_toNat {w : Nat} {x y : BitVec w} (h : x ≤ y) : x.toNat ≤ y.toNat :=
  BitVec.le_def.mp h

theorem int_le_of_decide {a b : Int} (h : decide (a ≤ b) = true) : a ≤ b :=
  of_decide_eq_true h

theorem int_lt_of_decide {a b : Int} (h : decide (a < b) = true) : a < b :=
  of_decide_eq_true h

theorem int_bv_toInt_lo {w : Nat} (x : BitVec w) (hw : 0 < w) :
    -(2 ^ (w - 1) : Int) ≤ x.toInt := by
  have h1 := x.le_two_mul_toInt
  have h2 : (2 ^ w : Int) = 2 * (2 ^ (w - 1) : Int) := by
    cases w with
    | zero => exact absurd hw (Nat.lt_irrefl 0)
    | succ k => simp [Int.pow_succ, Int.mul_comm]
  omega

theorem int_bv_toInt_hi {w : Nat} (x : BitVec w) (hw : 0 < w) :
    x.toInt ≤ (2 ^ (w - 1) : Int) - 1 := by
  have h1 := x.two_mul_toInt_lt
  have h2 : (2 ^ w : Int) = 2 * (2 ^ (w - 1) : Int) := by
    cases w with
    | zero => exact absurd hw (Nat.lt_irrefl 0)
    | succ k => simp [Int.pow_succ, Int.mul_comm]
  omega

theorem int_add_bounds {a b la ha lb hb : Int}
    (h1 : la ≤ a) (h2 : a ≤ ha) (h3 : lb ≤ b) (h4 : b ≤ hb) :
    la + lb ≤ a + b ∧ a + b ≤ ha + hb :=
  ⟨Int.add_le_add h1 h3, Int.add_le_add h2 h4⟩

theorem int_sub_bounds {a b la ha lb hb : Int}
    (h1 : la ≤ a) (h2 : a ≤ ha) (h3 : lb ≤ b) (h4 : b ≤ hb) :
    la - hb ≤ a - b ∧ a - b ≤ ha - lb := by
  omega

theorem int_neg_bounds {a la ha : Int} (h1 : la ≤ a) (h2 : a ≤ ha) :
    -ha ≤ -a ∧ -a ≤ -la := by
  omega

theorem int_mul_bounds {a b la ha lb hb lo hi : Int}
    (h1 : la ≤ a) (h2 : a ≤ ha) (h3 : lb ≤ b) (h4 : b ≤ hb)
    (hlo1 : decide (lo ≤ la * lb) = true) (hlo2 : decide (lo ≤ la * hb) = true)
    (hlo3 : decide (lo ≤ ha * lb) = true) (hlo4 : decide (lo ≤ ha * hb) = true)
    (hhi1 : decide (la * lb ≤ hi) = true) (hhi2 : decide (la * hb ≤ hi) = true)
    (hhi3 : decide (ha * lb ≤ hi) = true) (hhi4 : decide (ha * hb ≤ hi) = true) :
    lo ≤ a * b ∧ a * b ≤ hi := by
  have hl1 := of_decide_eq_true hlo1; have hl2 := of_decide_eq_true hlo2
  have hl3 := of_decide_eq_true hlo3; have hl4 := of_decide_eq_true hlo4
  have hh1 := of_decide_eq_true hhi1; have hh2 := of_decide_eq_true hhi2
  have hh3 := of_decide_eq_true hhi3; have hh4 := of_decide_eq_true hhi4
  constructor
  · by_cases ha0 : 0 ≤ a
    · have hb1 : a * lb ≤ a * b := Int.mul_le_mul_of_nonneg_left h3 ha0
      by_cases hlb0 : 0 ≤ lb
      · exact Int.le_trans hl1 (Int.le_trans (Int.mul_le_mul_of_nonneg_right h1 hlb0) hb1)
      · exact Int.le_trans hl3 (Int.le_trans (Int.mul_le_mul_of_nonpos_right h2 (by omega)) hb1)
    · have hb1 : a * hb ≤ a * b := Int.mul_le_mul_of_nonpos_left (by omega) h4
      by_cases hhb0 : 0 ≤ hb
      · exact Int.le_trans hl2 (Int.le_trans (Int.mul_le_mul_of_nonneg_right h1 hhb0) hb1)
      · exact Int.le_trans hl4 (Int.le_trans (Int.mul_le_mul_of_nonpos_right h2 (by omega)) hb1)
  · by_cases ha0 : 0 ≤ a
    · have hb1 : a * b ≤ a * hb := Int.mul_le_mul_of_nonneg_left h4 ha0
      by_cases hhb0 : 0 ≤ hb
      · exact Int.le_trans hb1 (Int.le_trans (Int.mul_le_mul_of_nonneg_right h2 hhb0) hh4)
      · exact Int.le_trans hb1 (Int.le_trans (Int.mul_le_mul_of_nonpos_right h1 (by omega)) hh2)
    · have hb1 : a * b ≤ a * lb := Int.mul_le_mul_of_nonpos_left (by omega) h3
      by_cases hlb0 : 0 ≤ lb
      · exact Int.le_trans hb1 (Int.le_trans (Int.mul_le_mul_of_nonneg_right h2 hlb0) hh3)
      · exact Int.le_trans hb1 (Int.le_trans (Int.mul_le_mul_of_nonpos_right h1 (by omega)) hh1)


/-! ## V2.10 Tier-0 Modular `ofNat` Ring, Tier-3 `BvBitCore`, & Pure Byte-Codec Lemmas -/

theorem bool_eq_of_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := Bool.eq_iff_iff.mpr h
theorem int_ofNat_natAbs (z : Int) : Int.ofNat z.natAbs = if 0 ≤ z then z else -z := by
  rw [Int.ofNat_eq_natCast]; omega
theorem natCast_int_eq (n : Nat) : NatCast.natCast (R := Int) n = (n : Int) := rfl
theorem bv_ofNat_add {w : Nat} (a b : Nat) :
    BitVec.ofNat w a + BitVec.ofNat w b = BitVec.ofNat w (a + b) := (BitVec.ofNat_add a b).symm
theorem bv_ofNat_mul {w : Nat} (a b : Nat) :
    BitVec.ofNat w a * BitVec.ofNat w b = BitVec.ofNat w (a * b) := (BitVec.ofNat_mul a b).symm
theorem bv_ofNat_shl_nat {w : Nat} (a n : Nat) :
    BitVec.ofNat w a <<< n = BitVec.ofNat w (2 ^ n * a) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mul_comm, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
theorem bv_ofNat_shl_bv {w w' : Nat} (a : Nat) (s : BitVec w') :
    BitVec.ofNat w a <<< s = BitVec.ofNat w (2 ^ s.toNat * a) := by
  rw [BitVec.shiftLeft_eq']; exact bv_ofNat_shl_nat a s.toNat
theorem bv_setWidth_eq_ofNat {v w : Nat} (x : BitVec v) :
    BitVec.setWidth w x = BitVec.ofNat w x.toNat :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat])
theorem bv_zeroExtend_eq_ofNat {v w : Nat} (x : BitVec v) :
    BitVec.zeroExtend w x = BitVec.ofNat w x.toNat := bv_setWidth_eq_ofNat x
theorem bv_truncate_eq_ofNat {v w : Nat} (x : BitVec v) :
    BitVec.truncate w x = BitVec.ofNat w x.toNat := bv_setWidth_eq_ofNat x
theorem bv_ofNat_toNat_eq {w : Nat} (x : BitVec w) : x = BitVec.ofNat w x.toNat :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])
theorem bv_add_cancel_left {w : Nat} (c a b : BitVec w) (h : a = b) : c + a = c + b :=
  congrArg (c + ·) h
theorem toBytes_bitVec_eq_nat {w n : Nat} (hwn : w = 8 * n) (v : BitVec w) :
    Int.toBytes n v.toInt = Int.toBytes n (v.toNat : Int) := by
  rw [← Int.toBytes_emod n v.toInt, ← Int.toBytes_emod n (v.toNat : Int)]; congr 1
  simp only [Int.take, ← hwn]
  have hv : (v.toNat : Int) < (2 : Int) ^ w := by exact_mod_cast v.isLt
  have hcast : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by simp
  have h1 : v.toInt % (2 : Int) ^ w = (v.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_bmod, Int.bmod_def, hcast, Int.emod_eq_of_lt (by omega) hv]; split
    · exact Int.emod_eq_of_lt (by omega) hv
    · rw [show (v.toNat : Int) - (2 : Int) ^ w = (v.toNat : Int) + (-1) * (2 : Int) ^ w by omega,
        Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) hv]
  rw [h1, Int.emod_eq_of_lt (by omega) hv]
theorem toBytes_getElem_toBitVec {w n k : Nat} (hwn : w = 8 * n) (v : BitVec w) (hk : k < n) :
    ((Int.toBytes n v.toInt)[k]'(by rw [Int.toBytes_length]; exact hk)).toBitVec =
      v.extractLsb' (8 * k) 8 := by
  have hnat : ∀ (m x j : Nat) (hj : j < m),
      ((Int.toBytes m (x : Int))[j]'(by rw [Int.toBytes_length]; exact hj)).toBitVec =
        BitVec.ofNat 8 (x / 2 ^ (8 * j)) := by
    intro m; induction m with
    | zero => intro _ _ hj; omega
    | succ m ih =>
      intro x j hj; cases j with
      | zero =>
        apply BitVec.eq_of_toNat_eq
        change ((((x : Int) % 256).toNat.toUInt8).toBitVec).toNat = (BitVec.ofNat 8 (x / 1)).toNat
        rw [show ((x : Int) % 256).toNat = x % 256 by omega, BitVec.toNat_ofNat, Nat.div_one]
        change (x % 256) % 2 ^ 8 = x % 2 ^ 8; rw [show (2 ^ 8 : Nat) = 256 from rfl, Nat.mod_mod]
      | succ j' =>
        have hrec := ih (x / 256) j' (by omega)
        simp only [Int.toBytes, List.getElem_cons_succ,
          show (x : Int) / 256 = ((x / 256 : Nat) : Int) from rfl] at hrec ⊢
        rw [hrec]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]
        rw [show 2 ^ (8 * (j' + 1)) = 256 * 2 ^ (8 * j') by
          rw [show 8 * (j' + 1) = 8 + 8 * j' by omega, Nat.pow_add], ← Nat.div_div_eq_div_mul]
  have hget : ((Int.toBytes n v.toInt)[k]'(by rw [Int.toBytes_length]; exact hk)) =
      ((Int.toBytes n (v.toNat : Int))[k]'(by rw [Int.toBytes_length]; exact hk)) := by
    congr 1; exact toBytes_bitVec_eq_nat hwn v
  rw [hget, hnat n v.toNat k hk]
  exact BitVec.eq_of_toNat_eq (by rw [toNat_extractLsb'_eq, BitVec.toNat_ofNat])

end LeanQbe.T.FC.Wnf

end
