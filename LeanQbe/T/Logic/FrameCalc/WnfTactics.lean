/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc.WnfAttr
public meta import LeanQbe.T.Logic.FrameCalc.WnfAttr

/-!
# `wnf`: Declarative Simpset + Bounded Interval/`Grind` Word Normal Form Tactic

`wnf` normalizes fixed-width machine-word (`BitVec`, typically 8/16/32/64-bit) arithmetic and
comparisons into canonical `Nat` / `Int` normal form without erasing genuine wraparound facts.

## Architecture (Declarative Simpset + Custom Discharger)

`wnf` is built directly on `Sym.Simp` (`Lean.Meta.Sym.Simp`):

1. **Unconditional simpset (`@[wnf]`)**: inspectable, kernel-verified Lean theorems pushing
   `BitVec.toNat` / `BitVec.toInt` through word arithmetic, rewriting comparisons and `Bool` forms
   into negation normal form, and cleaning trivial `Nat` identities.
2. **Conditional simpset (`@[wnf_wrap]`)**: kernel-verified wrap-elimination (`wrap_elim`,
   `sub_wrap_elim`, `signed_bmod_elim`), sign-extension widening (`toInt_signExtend_of_le`), and
   exact-scaling cancellation (`nat_mul_div_cancel_left`/`right`).
3. **Minimal targeted `Simproc`s**: ground evaluation preserving moduli `2^w` (`w > 8`) and never
   collapsing `a = a ↦ True` (N5), syntactic atom-vs-compound word equations (N3), and canonical
   left-scaling / power-of-two bitmask rewrites.
4. **Focused custom `Sym.Simp.Discharger` (`mkWnfDischarger`)**: proves `@[wnf_wrap]` side
   conditions using:
   - *Tier 1 (fast path)*: certified bottom-up interval arithmetic over `BitVec.isLt` and propagated
     context inequalities (O(|t|), zero solver calls).
   - *Tier 2 (symbolic fallback)*: bounded `SymM` `grind` on the ambient/local `Grind.Goal`
     (congruence closure + ring + cutsat/lia with E-matching off and case splits off).
   - *Failure diagnostics*: records each undischarged wrap with its missing bound, derived
     interval, and atom-tightening hint.

## Specification (Rules N1–N5)

* **N1 (Values)**: Under `BitVec.toNat` / `BitVec.toInt`, word arithmetic (`+`, `-`, `*`, `/`, `%`,
  unary `-`, literal `<<<`/`>>>`, `&&& (2^k - 1)` masks, `setWidth`, `signExtend`, `ofNat`,
  `OfNat.ofNat`, `ofBool`) becomes `Nat`/`Int` arithmetic over atom images, with constant factors
  on the left (`c * t`) and exact `c * t / c` cancelled.
* **N2 (Comparisons)**: Unsigned/signed `BitVec` comparisons, `Bool`/`decide` forms, and negated
  inequalities become negation normal form (`¬ a ≤ b ↦ b < a`, `¬ a < b ↦ b ≤ a`).
* **N3 (Equations)**: `a = b` at `BitVec w` stays at word type when both sides are atoms/literals;
  otherwise it becomes `a.toNat = b.toNat`.
* **N4 (Wraps)**: A wrap `t % 2^w`, `(2^w - b + a) % 2^w`, or `Int.bmod t (2^w)` is dropped iff
  the custom discharger proves it vacuous. Genuine wraps (e.g. `ar_cadd` carry) are preserved.
* **N5 (Ground terms)**: Closed ground subterms evaluate while keeping `2^w` (`w > 8`) legible.

## Contract & Options

* Default `wnf` / `wnf at h` / `wnf at h ⊢` / `wnf at *` (in `by` and `sym =>` modes) always
  succeeds, is idempotent, and never closes goals or mangles genuine wraps.
* `wnf (strict := true)` fails if any wrap remains, reporting the exact failing subexpression,
  missing bound, derived interval, and context-tightening hint.
* `set_option trace.wnf true` logs retained wraps without failing.
* Uses only standard axioms (`<= std3`); zero `bv_decide`, `native_decide`, or closer ladders.
-/

set_option autoImplicit false

@[expose] public section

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
  BitVec.toNat_cast UInt8.toNat_toBitVec UInt8.toNat_ofBitVec
  UInt8.toNat_or UInt8.toNat_xor UInt16.toNat_or UInt16.toNat_xor
  UInt32.toNat_or UInt32.toNat_xor UInt64.toNat_or UInt64.toNat_xor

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

end LeanQbe.T.FC.Wnf
end

public meta section

namespace FC.Wnf

open Lean Meta Elab Tactic
open Lean.Elab.Tactic.Grind (GrindTacticM GrindTactic)

initialize registerTraceClass `wnf

/-! ## Retained Wrap Diagnostics -/

/-- Diagnostic record for a modular wrap that `wnf` could not discharge. -/
structure RetainedWrap where
  expr      : Expr
  missing   : Expr
  interval? : Option (Nat × Nat) := none
  limit?    : Option Nat := none
  hint      : String := ""
  rendered? : Option MessageData := none
  deriving Inhabited

/-- Render a single retained wrap inside the currently active local context. -/
def formatRetainedWrap (w : RetainedWrap) : MetaM MessageData := do
  let mut msg := m!"\n  expression:    {w.expr}\n  missing bound: {w.missing}"
  if let (some (lo, hi), some lim) := (w.interval?, w.limit?) then
    msg := msg ++ m!"\n  interval:      [{lo}, {hi}] (need ≤ {lim})"
  if !w.hint.isEmpty then
    msg := msg ++ m!"\n  hint:          {w.hint}"
  addMessageContext msg

/-- Render retained wraps as a concise, actionable diagnostic message. -/
def formatRetainedWraps (wraps : Array RetainedWrap) : MetaM MessageData := do
  let n := wraps.size
  let noun := if n == 1 then "wrap" else "wraps"
  let mut msg := m!"wnf: {n} {noun} retained (interval discharge failed)"
  for w in wraps do
    match w.rendered? with
    | some m => msg := msg ++ m
    | none => msg := msg ++ (← formatRetainedWrap w)
  return msg

/-! ## Ground `Nat` / `Int` / Pattern Recognizers -/

private def mkBoolTrueRefl : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)

mutual

/-- Evaluate a closed `BitVec w` literal expression to its `Nat` value `< 2 ^ w`. -/
partial def evalConstBvVal? (w : Nat) (v : Expr) : Option Nat := do
  if w > 256 then failure
  let v := v.consumeMData
  if v.isAppOfArity ``BitVec.ofNat 2 then
    return (← evalConstNat? (v.getArg! 1)) % (2 ^ w)
  if v.isAppOfArity ``OfNat.ofNat 3 then
    return (← evalConstNat? (v.getArg! 1)) % (2 ^ w)
  if v.isAppOfArity ``BitVec.allOnes 1 then
    return 2 ^ w - 1
  if v.isAppOfArity ``Complement.complement 3 then
    let a ← evalConstBvVal? w (v.getArg! 2)
    return (2 ^ w - 1) - a
  if v.isAppOfArity ``Neg.neg 3 then
    let a ← evalConstBvVal? w (v.getArg! 2)
    return (2 ^ w - a) % (2 ^ w)
  if v.isAppOfArity ``HAnd.hAnd 6 then
    return (← evalConstBvVal? w (v.getArg! 4)) &&& (← evalConstBvVal? w (v.getArg! 5))
  if v.isAppOfArity ``HOr.hOr 6 then
    return (← evalConstBvVal? w (v.getArg! 4)) ||| (← evalConstBvVal? w (v.getArg! 5))
  if v.isAppOfArity ``HXor.hXor 6 then
    return (← evalConstBvVal? w (v.getArg! 4)) ^^^ (← evalConstBvVal? w (v.getArg! 5))
  failure

/-- Evaluate a closed `UInt{8,16,32,64}` literal expression to its `Nat` value. -/
partial def evalConstUIntVal? (w : Nat) (tyNm : Name) (u : Expr) : Option Nat := do
  let u := u.consumeMData
  if u.isAppOfArity ``OfNat.ofNat 3 && (u.getArg! 0).isConstOf tyNm then
    return (← evalConstNat? (u.getArg! 1)) % (2 ^ w)
  if u.isAppOfArity (tyNm ++ `ofNat) 1 then
    return (← evalConstNat? u.appArg!) % (2 ^ w)
  if u.isAppOfArity ``Complement.complement 3 then
    return (2 ^ w - 1) - (← evalConstUIntVal? w tyNm (u.getArg! 2))
  if u.isAppOfArity ``Neg.neg 3 then
    return (2 ^ w - (← evalConstUIntVal? w tyNm (u.getArg! 2))) % (2 ^ w)
  failure

/-- Evaluate a closed `Nat` arithmetic expression (literals, `+`, `-`, `*`, `/`, `%`, `^`). -/
partial def evalConstNat? (e : Expr) : Option Nat := do
  if let some n := e.nat? <|> e.rawNatLit? then
    return n
  if e.isAppOfArity ``Nat.succ 1 then
    return (← evalConstNat? e.appArg!) + 1
  if e.isAppOfArity ``BitVec.toNat 2 then
    let w ← evalConstNat? (e.getArg! 0)
    return ← evalConstBvVal? w (e.getArg! 1)
  if e.isAppOfArity ``UInt8.toNat 1 then
    return ← evalConstUIntVal? 8 ``UInt8 e.appArg!
  if e.isAppOfArity ``UInt16.toNat 1 then
    return ← evalConstUIntVal? 16 ``UInt16 e.appArg!
  if e.isAppOfArity ``UInt32.toNat 1 then
    return ← evalConstUIntVal? 32 ``UInt32 e.appArg!
  if e.isAppOfArity ``UInt64.toNat 1 then
    return ← evalConstUIntVal? 64 ``UInt64 e.appArg!
  let fn := e.getAppFn
  let args := e.getAppArgs
  if args.size == 6 && args[0]!.isConstOf ``Nat && args[1]!.isConstOf ``Nat &&
      args[2]!.isConstOf ``Nat then
    let a ← evalConstNat? args[4]!
    let b ← evalConstNat? args[5]!
    if fn.isConstOf ``HAdd.hAdd then return a + b
    if fn.isConstOf ``HSub.hSub then return a - b
    if fn.isConstOf ``HMul.hMul then return a * b
    if fn.isConstOf ``HDiv.hDiv then return a / b
    if fn.isConstOf ``HMod.hMod then return a % b
    if fn.isConstOf ``HPow.hPow && b ≤ 256 then return a ^ b
    failure
  if args.size == 2 then
    let a ← evalConstNat? args[0]!
    let b ← evalConstNat? args[1]!
    if fn.isConstOf ``Nat.add then return a + b
    if fn.isConstOf ``Nat.sub then return a - b
    if fn.isConstOf ``Nat.mul then return a * b
    if fn.isConstOf ``Nat.div then return a / b
    if fn.isConstOf ``Nat.mod then return a % b
    if fn.isConstOf ``Nat.pow && b ≤ 256 then return a ^ b
  failure

end

/-- Evaluate a closed `Int` literal/negation/power expression. -/
partial def evalConstInt? (e : Expr) : Option Int := do
  if let some i := e.int? then return i
  if e.isAppOfArity ``Int.ofNat 1 then
    return Int.ofNat (← evalConstNat? e.appArg!)
  if e.isAppOfArity ``Neg.neg 3 && (e.getArg! 0).isConstOf ``Int then
    return -(← evalConstInt? (e.getArg! 2))
  if e.isAppOfArity ``HPow.hPow 6 && (e.getArg! 0).isConstOf ``Int &&
      (e.getArg! 1).isConstOf ``Nat && (e.getArg! 2).isConstOf ``Int then
    let b ← evalConstInt? (e.getArg! 4)
    let k ← evalConstNat? (e.getArg! 5)
    if k ≤ 256 then return b ^ k
  failure

/-- If `n = 2 ^ k - 1` with `1 ≤ k ≤ 128`, return `some k`. -/
def maskExp? (n : Nat) : Option Nat :=
  if n == 0 then none
  else
    let p := n + 1
    if p &&& (p - 1) == 0 then
      let k := p.log2
      if k ≥ 1 && k ≤ 128 && (2 ^ k) - 1 == n then some k else none
    else none

/-- If `n = 2 ^ w - 2 ^ k` with `1 ≤ k` and `k + 2 ≤ w ≤ 128`, return `some (w, k)`. -/
def highMaskExp? (n : Nat) : Option (Nat × Nat) := do
  if n == 0 then failure
  let k := (n ^^^ (n - 1)).log2
  if k < 1 || k > 128 then failure
  let len ← maskExp? (n >>> k)
  let w := k + len
  if len ≥ 2 && w ≤ 128 && (2 ^ w - 2 ^ k == n) then return (w, k) else failure

/-- Recognize `UInt{8,16,32,64}` type, returning `(width, toNatFn, eqThm, neThm, ltThm, leThm,
neZeroThm)`. -/
private def uintTypeInfo? (ty : Expr) :
    Option (Nat × Name × Name × Name × Name × Name × Name) :=
  if ty.isConstOf ``UInt8 then
    some (8, ``UInt8.toNat, ``LeanQbe.T.FC.Wnf.uint8_eq_toNat, ``LeanQbe.T.FC.Wnf.uint8_ne_toNat,
      ``LeanQbe.T.FC.Wnf.nat_uint8_lt_toNat, ``LeanQbe.T.FC.Wnf.nat_uint8_le_toNat,
      ``LeanQbe.T.FC.Wnf.nat_uint8_ne_zero_ge_one)
  else if ty.isConstOf ``UInt16 then
    some (16, ``UInt16.toNat, ``LeanQbe.T.FC.Wnf.uint16_eq_toNat,
      ``LeanQbe.T.FC.Wnf.uint16_ne_toNat, ``LeanQbe.T.FC.Wnf.nat_uint16_lt_toNat,
      ``LeanQbe.T.FC.Wnf.nat_uint16_le_toNat, ``LeanQbe.T.FC.Wnf.nat_uint16_ne_zero_ge_one)
  else if ty.isConstOf ``UInt32 then
    some (32, ``UInt32.toNat, ``LeanQbe.T.FC.Wnf.uint32_eq_toNat,
      ``LeanQbe.T.FC.Wnf.uint32_ne_toNat, ``LeanQbe.T.FC.Wnf.nat_uint32_lt_toNat,
      ``LeanQbe.T.FC.Wnf.nat_uint32_le_toNat, ``LeanQbe.T.FC.Wnf.nat_uint32_ne_zero_ge_one)
  else if ty.isConstOf ``UInt64 then
    some (64, ``UInt64.toNat, ``LeanQbe.T.FC.Wnf.uint64_eq_toNat,
      ``LeanQbe.T.FC.Wnf.uint64_ne_toNat, ``LeanQbe.T.FC.Wnf.nat_uint64_lt_toNat,
      ``LeanQbe.T.FC.Wnf.nat_uint64_le_toNat, ``LeanQbe.T.FC.Wnf.nat_uint64_ne_zero_ge_one)
  else none

/-- Recognize `2 ^ w` (returning `some w`) for concrete `w ≤ 256`. -/
def twoPowExp? (e : Expr) : Option Nat := do
  if e.isAppOfArity ``HPow.hPow 6 && (e.getArg! 0).isConstOf ``Nat then
    if evalConstNat? (e.getArg! 4) == some 2 then
      let w ← evalConstNat? (e.getArg! 5)
      if w ≤ 256 then return w
  if e.isAppOfArity ``Nat.pow 2 && evalConstNat? (e.getArg! 0) == some 2 then
    let w ← evalConstNat? (e.getArg! 1)
    if w ≤ 256 then return w
  failure

/-- Extract concrete width `w` from `BitVec w`. -/
def bvWidth? (ty : Expr) : Option Nat := do
  if ty.isAppOfArity ``BitVec 1 then
    let w ← evalConstNat? ty.appArg!
    if w ≤ 256 then return w
  failure

private def natBinArgs? (fnName : Name) (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity fnName 6 && (e.getArg! 0).isConstOf ``Nat &&
      (e.getArg! 1).isConstOf ``Nat && (e.getArg! 2).isConstOf ``Nat then
    some (e.getArg! 4, e.getArg! 5)
  else none

private def natRawBinArgs? (fnName : Name) (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity fnName 2 then some (e.getArg! 0, e.getArg! 1) else none

private def natAddArgs? (e : Expr) : Option (Expr × Expr) :=
  natBinArgs? ``HAdd.hAdd e <|> natRawBinArgs? ``Nat.add e

private def natSubArgs? (e : Expr) : Option (Expr × Expr) :=
  natBinArgs? ``HSub.hSub e <|> natRawBinArgs? ``Nat.sub e

private def natMulArgs? (e : Expr) : Option (Expr × Expr) :=
  natBinArgs? ``HMul.hMul e <|> natRawBinArgs? ``Nat.mul e

private def natDivArgs? (e : Expr) : Option (Expr × Expr) :=
  natBinArgs? ``HDiv.hDiv e <|> natRawBinArgs? ``Nat.div e

private def natModArgs? (e : Expr) : Option (Expr × Expr) :=
  natBinArgs? ``HMod.hMod e <|> natRawBinArgs? ``Nat.mod e

private def natAndArgs? (e : Expr) : Option (Expr × Expr) := natBinArgs? ``HAnd.hAnd e
private def natOrArgs? (e : Expr) : Option (Expr × Expr) :=
  natBinArgs? ``HOr.hOr e <|> natRawBinArgs? ``Nat.lor e
private def natXorArgs? (e : Expr) : Option (Expr × Expr) :=
  natBinArgs? ``HXor.hXor e <|> natRawBinArgs? ``Nat.xor e

private def natLeArgs? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``LE.le 4 && (e.getArg! 0).isConstOf ``Nat then
    some (e.getArg! 2, e.getArg! 3)
  else if e.isAppOfArity ``GE.ge 4 && (e.getArg! 0).isConstOf ``Nat then
    some (e.getArg! 3, e.getArg! 2)
  else none

private def natLtArgs? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``LT.lt 4 && (e.getArg! 0).isConstOf ``Nat then
    some (e.getArg! 2, e.getArg! 3)
  else if e.isAppOfArity ``GT.gt 4 && (e.getArg! 0).isConstOf ``Nat then
    some (e.getArg! 3, e.getArg! 2)
  else none

private def intLeArgs? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``LE.le 4 && (e.getArg! 0).isConstOf ``Int then
    some (e.getArg! 2, e.getArg! 3)
  else if e.isAppOfArity ``GE.ge 4 && (e.getArg! 0).isConstOf ``Int then
    some (e.getArg! 3, e.getArg! 2)
  else none

private def intLtArgs? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``LT.lt 4 && (e.getArg! 0).isConstOf ``Int then
    some (e.getArg! 2, e.getArg! 3)
  else if e.isAppOfArity ``GT.gt 4 && (e.getArg! 0).isConstOf ``Int then
    some (e.getArg! 3, e.getArg! 2)
  else none

private def bvLtArgs? (e : Expr) : Option (Expr × Expr × Expr) :=
  if e.isAppOfArity ``LT.lt 4 && (e.getArg! 0).isAppOfArity ``BitVec 1 then
    some ((e.getArg! 0).appArg!, e.getArg! 2, e.getArg! 3)
  else if e.isAppOfArity ``GT.gt 4 && (e.getArg! 0).isAppOfArity ``BitVec 1 then
    some ((e.getArg! 0).appArg!, e.getArg! 3, e.getArg! 2)
  else none

private def bvLeArgs? (e : Expr) : Option (Expr × Expr × Expr) :=
  if e.isAppOfArity ``LE.le 4 && (e.getArg! 0).isAppOfArity ``BitVec 1 then
    some ((e.getArg! 0).appArg!, e.getArg! 2, e.getArg! 3)
  else if e.isAppOfArity ``GE.ge 4 && (e.getArg! 0).isAppOfArity ``BitVec 1 then
    some ((e.getArg! 0).appArg!, e.getArg! 3, e.getArg! 2)
  else none

private def intBinArgs? (fnName : Name) (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity fnName 6 && (e.getArg! 0).isConstOf ``Int &&
      (e.getArg! 1).isConstOf ``Int && (e.getArg! 2).isConstOf ``Int then
    some (e.getArg! 4, e.getArg! 5)
  else none

/-! ## Context Interval Environment (Tier 1 Fast Path) -/

/-- Relational edge `lhs + delta ≤ rhs` extracted from a local hypothesis. -/
structure RelEdge where
  lhs   : Expr
  rhs   : Expr
  delta : Nat
  pf    : Expr

/-- Cached interval bounds extracted once from the local context. -/
structure IntervalEnv where
  upper : Std.HashMap Expr (Nat × Expr) := {}
  lower : Std.HashMap Expr (Nat × Expr) := {}
  edges : Array RelEdge := #[]

private def IntervalEnv.addUpper (env : IntervalEnv) (e : Expr) (hi : Nat) (pf : Expr) :
    IntervalEnv :=
  match env.upper[e]? with
  | some (old, _) => if hi < old then { env with upper := env.upper.insert e (hi, pf) } else env
  | none => { env with upper := env.upper.insert e (hi, pf) }

private def IntervalEnv.addLower (env : IntervalEnv) (e : Expr) (lo : Nat) (pf : Expr) :
    IntervalEnv :=
  match env.lower[e]? with
  | some (old, _) => if lo > old then { env with lower := env.lower.insert e (lo, pf) } else env
  | none => { env with lower := env.lower.insert e (lo, pf) }

private def IntervalEnv.ingestNatIneq (env : IntervalEnv) (a b pf : Expr) (strict : Bool) :
    IntervalEnv := Id.run do
  let mut env := env
  if strict then
    env := { env with edges := env.edges.push { lhs := a, rhs := b, delta := 1, pf } }
    if let some nb := evalConstNat? b then
      if nb > 0 then
        let hi := nb - 1
        let pfPred := mkApp3 (mkConst ``LeanQbe.T.FC.Wnf.nat_le_pred_of_lt) a b pf
        let pfHi := if b == mkNatLit nb then pfPred
          else mkApp5 (mkConst ``LeanQbe.T.FC.Wnf.nat_le_of_le_of_ble)
            a (mkApp2 (mkConst ``Nat.sub) b (mkNatLit 1)) (mkNatLit hi) pfPred mkBoolTrueRefl
        env := env.addUpper a hi pfHi
    if let some na := evalConstNat? a then
      let lo := na + 1
      let pfSucc := mkApp3 (mkConst ``LeanQbe.T.FC.Wnf.nat_succ_le_of_lt) a b pf
      let pfLo := if a == mkNatLit na then pfSucc
        else mkApp5 (mkConst ``LeanQbe.T.FC.Wnf.nat_ge_of_ge_of_ble)
          b (mkApp2 (mkConst ``Nat.add) a (mkNatLit 1)) (mkNatLit lo) pfSucc mkBoolTrueRefl
      env := env.addLower b lo pfLo
  else
    env := { env with edges := env.edges.push { lhs := a, rhs := b, delta := 0, pf } }
    if let some nb := evalConstNat? b then
      let pfHi := if b == mkNatLit nb then pf
        else mkApp5 (mkConst ``LeanQbe.T.FC.Wnf.nat_le_of_le_of_ble)
          a b (mkNatLit nb) pf mkBoolTrueRefl
      env := env.addUpper a nb pfHi
    if let some na := evalConstNat? a then
      let pfLo := if a == mkNatLit na then pf
        else mkApp5 (mkConst ``LeanQbe.T.FC.Wnf.nat_ge_of_ge_of_ble)
          b a (mkNatLit na) pf mkBoolTrueRefl
      env := env.addLower b na pfLo
  return env

private partial def harvestHyp (env : IntervalEnv) (ty pf : Expr) (fuel : Nat := 8) :
    MetaM IntervalEnv := do
  if fuel == 0 then return env
  let ty := ty.consumeMData
  if ty.isAppOfArity ``And 2 then
    let p1 := ty.getArg! 0
    let p2 := ty.getArg! 1
    let env ← harvestHyp env p1 (mkApp3 (mkConst ``And.left) p1 p2 pf) (fuel - 1)
    return ← harvestHyp env p2 (mkApp3 (mkConst ``And.right) p1 p2 pf) (fuel - 1)
  if let some (a, b) := natLeArgs? ty then
    return env.ingestNatIneq a b pf false
  if let some (a, b) := natLtArgs? ty then
    return env.ingestNatIneq a b pf true
  if let some (w, x, y) := bvLtArgs? ty then
    let ax := mkApp2 (mkConst ``BitVec.toNat) w x
    let ay := mkApp2 (mkConst ``BitVec.toNat) w y
    let pf' := mkApp4 (mkConst ``LeanQbe.T.FC.Wnf.nat_bv_lt_toNat) w x y pf
    return env.ingestNatIneq ax ay pf' true
  if let some (w, x, y) := bvLeArgs? ty then
    let ax := mkApp2 (mkConst ``BitVec.toNat) w x
    let ay := mkApp2 (mkConst ``BitVec.toNat) w y
    let pf' := mkApp4 (mkConst ``LeanQbe.T.FC.Wnf.nat_bv_le_toNat) w x y pf
    return env.ingestNatIneq ax ay pf' false
  if ty.isAppOfArity ``LT.lt 4 || ty.isAppOfArity ``GT.gt 4 then
    if let some (_, toNatFn, _, _, ltThm, _, _) := uintTypeInfo? (ty.getArg! 0) then
      let (x, y) :=
        if ty.isAppOfArity ``LT.lt 4 then (ty.getArg! 2, ty.getArg! 3)
        else (ty.getArg! 3, ty.getArg! 2)
      let ax := mkApp (mkConst toNatFn) x
      let ay := mkApp (mkConst toNatFn) y
      return env.ingestNatIneq ax ay (mkApp3 (mkConst ltThm) x y pf) true
  if ty.isAppOfArity ``LE.le 4 || ty.isAppOfArity ``GE.ge 4 then
    if let some (_, toNatFn, _, _, _, leThm, _) := uintTypeInfo? (ty.getArg! 0) then
      let (x, y) :=
        if ty.isAppOfArity ``LE.le 4 then (ty.getArg! 2, ty.getArg! 3)
        else (ty.getArg! 3, ty.getArg! 2)
      let ax := mkApp (mkConst toNatFn) x
      let ay := mkApp (mkConst toNatFn) y
      return env.ingestNatIneq ax ay (mkApp3 (mkConst leThm) x y pf) false
  if let some inner := ty.not? then
    if let some (a, b) := natLeArgs? inner then
      let pf' := mkApp3 (mkConst ``LeanQbe.T.FC.Wnf.nat_lt_of_not_le) b a pf
      return env.ingestNatIneq b a pf' true
    if let some (a, b) := natLtArgs? inner then
      let pf' := mkApp3 (mkConst ``LeanQbe.T.FC.Wnf.nat_le_of_not_lt) b a pf
      return env.ingestNatIneq b a pf' false
    if let some (α, a, b) := inner.eq? then
      if α.isConstOf ``Nat && evalConstNat? b == some 0 then
        let pf' := mkApp2 (mkConst ``LeanQbe.T.FC.Wnf.nat_ne_zero_ge_one) a pf
        return env.addLower a 1 pf'
      if α.isAppOfArity ``BitVec 1 &&
          evalConstNat? (mkApp2 (mkConst ``BitVec.toNat) α.appArg! b) == some 0 then
        let w := α.appArg!
        let ax := mkApp2 (mkConst ``BitVec.toNat) w a
        if ← withNewMCtxDepth (isDefEq b (mkApp2 (mkConst ``BitVec.ofNat) w (mkNatLit 0))) then
          let pf' := mkApp3 (mkConst ``LeanQbe.T.FC.Wnf.nat_bv_ne_zero_ge_one) w a pf
          return env.addLower ax 1 pf'
      if let some (_, toNatFn, _, _, _, _, neZeroThm) := uintTypeInfo? α then
        if evalConstNat? (mkApp (mkConst toNatFn) b) == some 0 then
          let zeroU ← mkNumeral α 0
          if ← withNewMCtxDepth (isDefEq b zeroU) then
            let ax := mkApp (mkConst toNatFn) a
            return env.addLower ax 1 (mkApp2 (mkConst neZeroThm) a pf)
  if let some (α, a, b) := ty.eq? then
    if α.isConstOf ``Nat then
      let pfLe := mkApp3 (mkConst ``LeanQbe.T.FC.Wnf.nat_le_of_eq) a b pf
      let pfGe := mkApp3 (mkConst ``LeanQbe.T.FC.Wnf.nat_ge_of_eq) a b pf
      let env := env.ingestNatIneq a b pfLe false
      return env.ingestNatIneq b a pfGe false
  return env

private def seedEnvBitVecBound (env : IntervalEnv) (term : Expr) : IntervalEnv :=
  let t := term.consumeMData
  if env.upper[t]?.isSome then env
  else if t.isAppOfArity ``BitVec.toNat 2 then
    if let some w := evalConstNat? (t.getArg! 0) then
      if w ≤ 256 then
        let hi := 2 ^ w - 1
        let pfHi := mkApp4 (mkConst ``LeanQbe.T.FC.Wnf.nat_bv_toNat_le_const)
          (t.getArg! 0) (mkNatLit hi) (t.getArg! 1) mkBoolTrueRefl
        env.addUpper t hi pfHi
      else env
    else env
  else if t.isAppOfArity ``UInt8.toNat 1 then
    let pfHi := mkApp (mkConst ``LeanQbe.T.FC.Wnf.nat_uint8_toNat_le) t.appArg!
    env.addUpper t 255 pfHi
  else if t.isAppOfArity ``UInt16.toNat 1 then
    let pfHi := mkApp (mkConst ``LeanQbe.T.FC.Wnf.nat_uint16_toNat_le) t.appArg!
    env.addUpper t 65535 pfHi
  else if t.isAppOfArity ``UInt32.toNat 1 then
    let pfHi := mkApp (mkConst ``LeanQbe.T.FC.Wnf.nat_uint32_toNat_le) t.appArg!
    env.addUpper t 4294967295 pfHi
  else if t.isAppOfArity ``UInt64.toNat 1 then
    let pfHi := mkApp (mkConst ``LeanQbe.T.FC.Wnf.nat_uint64_toNat_le) t.appArg!
    env.addUpper t 18446744073709551615 pfHi
  else if t.isAppOfArity ``Bool.toNat 1 then
    let pfHi := mkApp (mkConst ``LeanQbe.T.FC.Wnf.nat_bool_toNat_le) t.appArg!
    env.addUpper t 1 pfHi
  else env

/-- Build `IntervalEnv` from the current local context and propagate concrete bounds. -/
def buildIntervalEnv : MetaM IntervalEnv := do
  let mut env : IntervalEnv := {}
  let lctx ← getLCtx
  for decl in lctx do
    if decl.isImplementationDetail || decl.isAuxDecl then continue
    let ty ← instantiateMVars decl.type
    if ← isProp ty then
      env ← harvestHyp env ty decl.toExpr
  if !env.edges.isEmpty then
    for e in env.edges do
      env := seedEnvBitVecBound env e.lhs
      env := seedEnvBitVecBound env e.rhs
    let lowerKeys := env.lower.toList.map (·.1)
    for k in lowerKeys do
      env := seedEnvBitVecBound env k
  for _ in [:4] do
    let mut changed := false
    for e in env.edges do
      if let some (hiR, pfR) := env.upper[e.rhs]? then
        if e.delta == 0 then
          let old? := env.upper[e.lhs]?.map (·.1)
          if old?.all (hiR < ·) then
            let pf := mkApp5 (mkConst ``Nat.le_trans) e.lhs e.rhs (mkNatLit hiR) e.pf pfR
            env := env.addUpper e.lhs hiR pf
            changed := true
        else if hiR > 0 then
          let hiL := hiR - 1
          let old? := env.upper[e.lhs]?.map (·.1)
          if old?.all (hiL < ·) then
            let pfLt := mkApp5 (mkConst ``Nat.lt_of_lt_of_le) e.lhs e.rhs (mkNatLit hiR) e.pf pfR
            let pfPred := mkApp3 (mkConst ``LeanQbe.T.FC.Wnf.nat_le_pred_of_lt)
              e.lhs (mkNatLit hiR) pfLt
            let pf := mkApp5 (mkConst ``LeanQbe.T.FC.Wnf.nat_le_of_le_of_ble)
              e.lhs (mkApp2 (mkConst ``Nat.sub) (mkNatLit hiR) (mkNatLit 1))
              (mkNatLit hiL) pfPred mkBoolTrueRefl
            env := env.addUpper e.lhs hiL pf
            changed := true
      if let some (loL, pfL) := env.lower[e.lhs]? then
        if e.delta == 0 then
          let old? := env.lower[e.rhs]?.map (·.1)
          if old?.all (loL > ·) then
            let pf := mkApp5 (mkConst ``Nat.le_trans) (mkNatLit loL) e.lhs e.rhs pfL e.pf
            env := env.addLower e.rhs loL pf
            changed := true
        else
          let loR := loL + 1
          let old? := env.lower[e.rhs]?.map (·.1)
          if old?.all (loR > ·) then
            let pfLt := mkApp5 (mkConst ``Nat.lt_of_le_of_lt) (mkNatLit loL) e.lhs e.rhs pfL e.pf
            let pfSucc := mkApp3 (mkConst ``LeanQbe.T.FC.Wnf.nat_succ_le_of_lt)
              (mkNatLit loL) e.rhs pfLt
            let pf := mkApp5 (mkConst ``LeanQbe.T.FC.Wnf.nat_ge_of_ge_of_ble)
              e.rhs (mkApp2 (mkConst ``Nat.add) (mkNatLit loL) (mkNatLit 1))
              (mkNatLit loR) pfSucc mkBoolTrueRefl
            env := env.addLower e.rhs loR pf
            changed := true
    if !changed then break
  return env

/-! ## Structural Interval Arithmetic (`Nat` and `Int`) -/

structure NatInterval where
  lo    : Nat
  pfLo  : Expr
  hi?   : Option (Nat × Expr) := none

private def tightenWithEnv (env : IntervalEnv) (e : Expr) (iv : NatInterval) :
    NatInterval := Id.run do
  let mut iv := iv
  if let some (loC, pfLoC) := env.lower[e]? then
    if loC > iv.lo then
      iv := { iv with lo := loC, pfLo := pfLoC }
  if let some (hiC, pfHiC) := env.upper[e]? then
    match iv.hi? with
    | some (hi, _) => if hiC < hi then iv := { iv with hi? := some (hiC, pfHiC) }
    | none => iv := { iv with hi? := some (hiC, pfHiC) }
  return iv

/-- Compute a sound certified `NatInterval` bottom-up from types, literals, and `env`. -/
partial def natIntervalOf (env : IntervalEnv) (e : Expr) (extended : Bool := false) :
    MetaM NatInterval := do
  let e := e.consumeMData
  let zeroLo : Expr := mkApp (mkConst ``Nat.zero_le) e
  if let some n := evalConstNat? e then
    let nLit := mkNatLit n
    let pfLo := mkApp3 (mkConst ``LeanQbe.T.FC.Wnf.nat_le_of_ble) nLit e mkBoolTrueRefl
    let pfHi := mkApp3 (mkConst ``LeanQbe.T.FC.Wnf.nat_le_of_ble) e nLit mkBoolTrueRefl
    return { lo := n, pfLo, hi? := some (n, pfHi) }
  if e.isAppOfArity ``BitVec.toNat 2 then
    if let some w := evalConstNat? (e.getArg! 0) then
      if w ≤ 256 then
        let hi := 2 ^ w - 1
        let pfHi := mkApp4 (mkConst ``LeanQbe.T.FC.Wnf.nat_bv_toNat_le_const)
          (e.getArg! 0) (mkNatLit hi) (e.getArg! 1) mkBoolTrueRefl
        return tightenWithEnv env e { lo := 0, pfLo := zeroLo, hi? := some (hi, pfHi) }
  if e.isAppOfArity ``UInt8.toNat 1 then
    let pfHi := mkApp (mkConst ``LeanQbe.T.FC.Wnf.nat_uint8_toNat_le) e.appArg!
    return tightenWithEnv env e { lo := 0, pfLo := zeroLo, hi? := some (255, pfHi) }
  if e.isAppOfArity ``UInt16.toNat 1 then
    let pfHi := mkApp (mkConst ``LeanQbe.T.FC.Wnf.nat_uint16_toNat_le) e.appArg!
    return tightenWithEnv env e { lo := 0, pfLo := zeroLo, hi? := some (65535, pfHi) }
  if e.isAppOfArity ``UInt32.toNat 1 then
    let pfHi := mkApp (mkConst ``LeanQbe.T.FC.Wnf.nat_uint32_toNat_le) e.appArg!
    return tightenWithEnv env e { lo := 0, pfLo := zeroLo, hi? := some (4294967295, pfHi) }
  if e.isAppOfArity ``UInt64.toNat 1 then
    let pfHi := mkApp (mkConst ``LeanQbe.T.FC.Wnf.nat_uint64_toNat_le) e.appArg!
    return tightenWithEnv env e
      { lo := 0, pfLo := zeroLo, hi? := some (18446744073709551615, pfHi) }
  if e.isAppOfArity ``Bool.toNat 1 then
    let pfHi := mkApp (mkConst ``LeanQbe.T.FC.Wnf.nat_bool_toNat_le) e.appArg!
    return tightenWithEnv env e { lo := 0, pfLo := zeroLo, hi? := some (1, pfHi) }
  if let some (a, b) := natAddArgs? e then
    let ia ← natIntervalOf env a extended; let ib ← natIntervalOf env b extended
    let lo := ia.lo + ib.lo
    let pfLo := if lo == 0 then zeroLo else
      mkApp7 (mkConst ``LeanQbe.T.FC.Wnf.nat_add_ge_const)
        a b (mkNatLit ia.lo) (mkNatLit ib.lo) (mkNatLit lo) ia.pfLo ib.pfLo |>.app mkBoolTrueRefl
    let hi? := match ia.hi?, ib.hi? with
      | some (ha, pfa), some (hb, pfb) =>
        let hi := ha + hb
        let pfHi := mkApp7 (mkConst ``LeanQbe.T.FC.Wnf.nat_add_le_const)
          a b (mkNatLit ha) (mkNatLit hb) (mkNatLit hi) pfa pfb |>.app mkBoolTrueRefl
        some (hi, pfHi)
      | _, _ => none
    return tightenWithEnv env e { lo, pfLo, hi? }
  if let some (a, b) := natMulArgs? e then
    let ia ← natIntervalOf env a extended; let ib ← natIntervalOf env b extended
    let lo := ia.lo * ib.lo
    let pfLo := if lo == 0 then zeroLo else
      mkApp7 (mkConst ``LeanQbe.T.FC.Wnf.nat_mul_ge_const)
        a b (mkNatLit ia.lo) (mkNatLit ib.lo) (mkNatLit lo) ia.pfLo ib.pfLo |>.app mkBoolTrueRefl
    let hi? := match ia.hi?, ib.hi? with
      | some (ha, pfa), some (hb, pfb) =>
        let hi := ha * hb
        let pfHi := mkApp7 (mkConst ``LeanQbe.T.FC.Wnf.nat_mul_le_const)
          a b (mkNatLit ha) (mkNatLit hb) (mkNatLit hi) pfa pfb |>.app mkBoolTrueRefl
        some (hi, pfHi)
      | _, _ => none
    return tightenWithEnv env e { lo, pfLo, hi? }
  if let some (a, b) := natSubArgs? e then
    let ia ← natIntervalOf env a extended; let ib ← natIntervalOf env b extended
    let (lo, pfLo) := match ib.hi? with
      | some (hb, pfb) =>
        let lo := ia.lo - hb
        if lo == 0 then (0, zeroLo)
        else
          let pf := mkApp7 (mkConst ``LeanQbe.T.FC.Wnf.nat_sub_ge_const)
            a b (mkNatLit ia.lo) (mkNatLit hb) (mkNatLit lo) ia.pfLo pfb |>.app mkBoolTrueRefl
          (lo, pf)
      | none => (0, zeroLo)
    let hi? := match ia.hi? with
      | some (ha, pfa) =>
        let hi := ha - ib.lo
        let pfHi := mkApp7 (mkConst ``LeanQbe.T.FC.Wnf.nat_sub_le_const)
          a b (mkNatLit ha) (mkNatLit ib.lo) (mkNatLit hi) pfa ib.pfLo |>.app mkBoolTrueRefl
        some (hi, pfHi)
      | none => none
    return tightenWithEnv env e { lo, pfLo, hi? }
  if let some (a, d) := natDivArgs? e then
    if let some dv := evalConstNat? d then
      if dv > 0 then
        let ia ← natIntervalOf env a extended
        let lo := ia.lo / dv
        let pfLo := if lo == 0 then zeroLo else
          mkApp6 (mkConst ``LeanQbe.T.FC.Wnf.nat_div_ge_const)
            a (mkNatLit ia.lo) d (mkNatLit lo) ia.pfLo mkBoolTrueRefl
        let hi? := ia.hi?.map fun (ha, pfa) =>
          let hi := ha / dv
          let pfHi := mkApp6 (mkConst ``LeanQbe.T.FC.Wnf.nat_div_le_const)
            a (mkNatLit ha) d (mkNatLit hi) pfa mkBoolTrueRefl
          (hi, pfHi)
        return tightenWithEnv env e { lo, pfLo, hi? }
  if let some (a, m) := natModArgs? e then
    if let some mv := evalConstNat? m then
      if mv > 0 then
        let hi := mv - 1
        let pfHi := mkApp5 (mkConst ``LeanQbe.T.FC.Wnf.nat_mod_le_const)
          a m (mkNatLit hi) mkBoolTrueRefl mkBoolTrueRefl
        return tightenWithEnv env e { lo := 0, pfLo := zeroLo, hi? := some (hi, pfHi) }
  if let some (a, b) := natAndArgs? e then
    if !extended then
      if let some bv := evalConstNat? b then
        let pfHi := mkApp4 (mkConst ``LeanQbe.T.FC.Wnf.nat_and_le_right_const)
          a b (mkNatLit bv) mkBoolTrueRefl
        return tightenWithEnv env e { lo := 0, pfLo := zeroLo, hi? := some (bv, pfHi) }
    else
      let ia ← natIntervalOf env a true; let ib ← natIntervalOf env b true
      let mkAnd (thm : Name) (x : Expr) (hx : Nat) (px : Expr) :=
        (hx, mkApp5 (mkConst ``Nat.le_trans) e x (mkNatLit hx) (mkApp2 (mkConst thm) a b) px)
      let hi? := match ia.hi?, ib.hi? with
        | some (ha, pa), some (hb, pb) => some <|
          if ha ≤ hb then mkAnd ``Nat.and_le_left a ha pa else mkAnd ``Nat.and_le_right b hb pb
        | some (ha, pa), none => some (mkAnd ``Nat.and_le_left a ha pa)
        | none, some (hb, pb) => some (mkAnd ``Nat.and_le_right b hb pb)
        | none, none => none
      return tightenWithEnv env e { lo := 0, pfLo := zeroLo, hi? }
  if extended then
    if let some (thmName, a, b) :=
        ((natOrArgs? e).map fun (a, b) => (``LeanQbe.T.FC.Wnf.nat_or_le_pow2_const, a, b)) <|>
        ((natXorArgs? e).map fun (a, b) => (``LeanQbe.T.FC.Wnf.nat_xor_le_pow2_const, a, b)) then
      let ia ← natIntervalOf env a true; let ib ← natIntervalOf env b true
      let hi? := (ia.hi?.bind fun (ha, pfa) => ib.hi?.bind fun (hb, pfb) =>
        let m := max ha hb; let k := if m == 0 then 0 else Nat.log2 m + 1
        if k ≤ 256 then let hi := 2 ^ k - 1; some (hi, mkAppN (mkConst thmName) #[a, b,
          mkNatLit ha, mkNatLit hb, mkNatLit k, mkNatLit hi, pfa, pfb,
          mkBoolTrueRefl, mkBoolTrueRefl, mkBoolTrueRefl]) else none)
      return tightenWithEnv env e { lo := 0, pfLo := zeroLo, hi? }
  return tightenWithEnv env e { lo := 0, pfLo := zeroLo, hi? := none }

private partial def collectToNatAtoms (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  if e.isAppOfArity ``BitVec.toNat 2 || e.isAppOfArity ``UInt8.toNat 1 ||
      e.isAppOfArity ``UInt16.toNat 1 || e.isAppOfArity ``UInt32.toNat 1 ||
      e.isAppOfArity ``UInt64.toNat 1 then
    if acc.contains e then acc else acc.push e
  else match e with
  | .app f a => collectToNatAtoms a (collectToNatAtoms f acc)
  | _ => acc

private def mkWrapHint (env : IntervalEnv) (t : Expr) (extended : Bool := false) :
    MetaM String := do
  let atoms := collectToNatAtoms t
  if atoms.isEmpty then
    return "add a linear bound hypothesis in context to eliminate this wrap"
  let mut parts : Array String := #[]
  for a in atoms[:3] do
    let iv ← natIntervalOf env a extended
    let aStr := (← ppExpr a).pretty
    match iv.hi? with
    | some (hi, _) => parts := parts.push s!"`{aStr}` is currently bounded to [{iv.lo}, {hi}]"
    | none => parts := parts.push s!"`{aStr}` has no upper bound in context"
  if parts.size == 1 then
    return "tighten context bounds: " ++ parts[0]!
  return "tighten context bounds:\n                 " ++
    "\n                 ".intercalate parts.toList

/-- Try to prove `b ≤ a` via Tier 1 (direct edge in `env` or interval `hi(b) ≤ lo(a)`). -/
private def proveLeTier1? (env : IntervalEnv) (b a : Expr) (extended : Bool := false) :
    MetaM (Option Expr) := do
  if b == a then
    return some (mkApp (mkConst ``Nat.le_refl) a)
  for edge in env.edges do
    if edge.lhs == b && edge.rhs == a then
      if edge.delta == 0 then
        return some edge.pf
      else
        return some (mkApp3 (mkConst ``Nat.le_of_lt) b a edge.pf)
  let ib ← natIntervalOf env b extended; let ia ← natIntervalOf env a extended
  if let some (hb, pfb) := ib.hi? then
    if hb ≤ ia.lo then
      return some (mkApp7 (mkConst ``LeanQbe.T.FC.Wnf.nat_le_of_hi_le_lo)
        b a (mkNatLit hb) (mkNatLit ia.lo) pfb ia.pfLo mkBoolTrueRefl)
  return none

structure IntInterval where
  lo   : Int
  hi   : Int
  pfLo : Expr
  pfHi : Expr

private def mkIntIntervalFromBounds (e pfLo0 pfHi0 : Expr) (lo hi : Int) : MetaM IntInterval := do
  let lo0 := (← inferType pfLo0).appFn!.appArg!
  let hi0 := (← inferType pfHi0).appArg!
  let pfLo := mkApp5 (mkConst ``Int.le_trans) (toExpr lo) lo0 e
    (mkApp3 (mkConst ``LeanQbe.T.FC.Wnf.int_le_of_decide) (toExpr lo) lo0 mkBoolTrueRefl) pfLo0
  let pfHi := mkApp5 (mkConst ``Int.le_trans) e hi0 (toExpr hi) pfHi0
    (mkApp3 (mkConst ``LeanQbe.T.FC.Wnf.int_le_of_decide) hi0 (toExpr hi) mkBoolTrueRefl)
  return { lo, hi, pfLo, pfHi }

private def mkIntIntervalFromPair (e h : Expr) (lo hi : Int) : MetaM IntInterval := do
  let ty ← inferType h
  let pLo := ty.getArg! 0; let pHi := ty.getArg! 1
  mkIntIntervalFromBounds e (mkApp3 (mkConst ``And.left) pLo pHi h)
    (mkApp3 (mkConst ``And.right) pLo pHi h) lo hi

/-- Compute a sound certified `IntInterval` for a signed `Int` expression `e`. -/
partial def intIntervalOf? (e : Expr) : MetaM (Option IntInterval) := do
  let e := e.consumeMData
  if let some v := evalConstInt? e then
    let vE := toExpr v
    let pfLo := mkApp3 (mkConst ``LeanQbe.T.FC.Wnf.int_le_of_decide) vE e mkBoolTrueRefl
    let pfHi := mkApp3 (mkConst ``LeanQbe.T.FC.Wnf.int_le_of_decide) e vE mkBoolTrueRefl
    return some { lo := v, hi := v, pfLo, pfHi }
  if e.isAppOfArity ``BitVec.toInt 2 then
    if let some w := evalConstNat? (e.getArg! 0) then
      if w > 0 && w ≤ 256 then
        let hw := mkApp3 (mkConst ``LeanQbe.T.FC.Wnf.nat_lt_of_ble)
          (mkNatLit 0) (e.getArg! 0) mkBoolTrueRefl
        let pfLo0 := mkApp3 (mkConst ``LeanQbe.T.FC.Wnf.int_bv_toInt_lo)
          (e.getArg! 0) (e.getArg! 1) hw
        let pfHi0 := mkApp3 (mkConst ``LeanQbe.T.FC.Wnf.int_bv_toInt_hi)
          (e.getArg! 0) (e.getArg! 1) hw
        return some (← mkIntIntervalFromBounds e pfLo0 pfHi0 (-(2 ^ (w - 1))) ((2 ^ (w - 1)) - 1))
  if let some (a, b) := intBinArgs? ``HAdd.hAdd e then
    let some ia ← intIntervalOf? a | return none
    let some ib ← intIntervalOf? b | return none
    let h := mkAppN (mkConst ``LeanQbe.T.FC.Wnf.int_add_bounds)
      #[a, b, toExpr ia.lo, toExpr ia.hi, toExpr ib.lo, toExpr ib.hi,
        ia.pfLo, ia.pfHi, ib.pfLo, ib.pfHi]
    return some (← mkIntIntervalFromPair e h (ia.lo + ib.lo) (ia.hi + ib.hi))
  if let some (a, b) := intBinArgs? ``HSub.hSub e then
    let some ia ← intIntervalOf? a | return none
    let some ib ← intIntervalOf? b | return none
    let h := mkAppN (mkConst ``LeanQbe.T.FC.Wnf.int_sub_bounds)
      #[a, b, toExpr ia.lo, toExpr ia.hi, toExpr ib.lo, toExpr ib.hi,
        ia.pfLo, ia.pfHi, ib.pfLo, ib.pfHi]
    return some (← mkIntIntervalFromPair e h (ia.lo - ib.hi) (ia.hi - ib.lo))
  if e.isAppOfArity ``Neg.neg 3 && (e.getArg! 0).isConstOf ``Int then
    let a := e.getArg! 2
    let some ia ← intIntervalOf? a | return none
    let h := mkAppN (mkConst ``LeanQbe.T.FC.Wnf.int_neg_bounds)
      #[a, toExpr ia.lo, toExpr ia.hi, ia.pfLo, ia.pfHi]
    return some (← mkIntIntervalFromPair e h (-ia.hi) (-ia.lo))
  if let some (a, b) := intBinArgs? ``HMul.hMul e then
    let some ia ← intIntervalOf? a | return none
    let some ib ← intIntervalOf? b | return none
    let p1 := ia.lo * ib.lo
    let p2 := ia.lo * ib.hi
    let p3 := ia.hi * ib.lo
    let p4 := ia.hi * ib.hi
    let lo := min (min p1 p2) (min p3 p4)
    let hi := max (max p1 p2) (max p3 p4)
    let h := mkAppN (mkConst ``LeanQbe.T.FC.Wnf.int_mul_bounds)
      #[a, b, toExpr ia.lo, toExpr ia.hi, toExpr ib.lo, toExpr ib.hi, toExpr lo, toExpr hi,
        ia.pfLo, ia.pfHi, ib.pfLo, ib.pfHi,
        mkBoolTrueRefl, mkBoolTrueRefl, mkBoolTrueRefl, mkBoolTrueRefl,
        mkBoolTrueRefl, mkBoolTrueRefl, mkBoolTrueRefl, mkBoolTrueRefl]
    let pLo := (← inferType h).getArg! 0
    let pHi := (← inferType h).getArg! 1
    return some {
      lo, hi
      pfLo := mkApp3 (mkConst ``And.left) pLo pHi h
      pfHi := mkApp3 (mkConst ``And.right) pLo pHi h
    }
  return none

/-! ## Minimal Targeted Simprocs (N3, N5, Canonical Scaling & Masks) -/

private partial def isWordAtomOrLit (e : Expr) : Bool :=
  let e := e.consumeMData
  if e.isFVar || e.isMVar || e.isConst then true
  else if e.isAppOfArity ``OfNat.ofNat 3 then true
  else if e.isAppOfArity ``BitVec.ofNat 2 then
    (evalConstNat? (e.getArg! 1)).isSome
  else if e.isAppOfArity ``BitVec.ofInt 2 then
    (evalConstInt? (e.getArg! 1)).isSome
  else if (e.isAppOfArity ``UInt8.ofNat 1 || e.isAppOfArity ``UInt16.ofNat 1 ||
      e.isAppOfArity ``UInt32.ofNat 1 || e.isAppOfArity ``UInt64.ofNat 1) then
    (evalConstNat? e.appArg!).isSome
  else
    let fn := e.getAppFn
    if fn.isConstOf ``HAdd.hAdd || fn.isConstOf ``HSub.hSub || fn.isConstOf ``HMul.hMul ||
        fn.isConstOf ``HDiv.hDiv || fn.isConstOf ``HMod.hMod || fn.isConstOf ``Neg.neg ||
        fn.isConstOf ``HShiftLeft.hShiftLeft || fn.isConstOf ``HShiftRight.hShiftRight ||
        fn.isConstOf ``BitVec.setWidth || fn.isConstOf ``BitVec.signExtend ||
        fn.isConstOf ``BitVec.zeroExtend || fn.isConstOf ``BitVec.ofBool ||
        fn.isConstOf ``UInt8.toUInt16 || fn.isConstOf ``UInt8.toUInt32 ||
        fn.isConstOf ``UInt8.toUInt64 || fn.isConstOf ``UInt16.toUInt8 ||
        fn.isConstOf ``UInt16.toUInt32 || fn.isConstOf ``UInt16.toUInt64 ||
        fn.isConstOf ``UInt32.toUInt8 || fn.isConstOf ``UInt32.toUInt16 ||
        fn.isConstOf ``UInt32.toUInt64 || fn.isConstOf ``UInt64.toUInt8 ||
        fn.isConstOf ``UInt64.toUInt16 || fn.isConstOf ``UInt64.toUInt32 ||
        fn.isConstOf ``UInt16.ofBitVec || fn.isConstOf ``UInt32.ofBitVec ||
        fn.isConstOf ``UInt64.ofBitVec || fn.isConstOf ``UInt16.toBitVec ||
        fn.isConstOf ``UInt32.toBitVec || fn.isConstOf ``UInt64.toBitVec then
      false
    else if fn.isConstOf ``HOr.hOr && e.getAppNumArgs == 6 then
      isWordAtomOrLit (e.getArg! 4) && isWordAtomOrLit (e.getArg! 5)
    else if fn.isConstOf ``HAnd.hAnd && e.getAppNumArgs == 6 then
      let α := e.getArg! 0
      let rhs := e.getArg! 5
      if let some w := bvWidth? α then
        match evalConstBvVal? w rhs with
        | some mv =>
          (maskExp? mv).isNone && ((highMaskExp? mv).filter (fun (hw, _) => hw == w)).isNone
        | none =>
          let r0 := rhs.consumeMData
          !(r0.isAppOfArity ``Complement.complement 3 || r0.isAppOfArity ``Neg.neg 3)
      else if let some (w, _, _, _, _, _, _) := uintTypeInfo? α then
        match evalConstUIntVal? w α.constName! rhs with
        | some mv =>
          (maskExp? mv).isNone && ((highMaskExp? mv).filter (fun (hw, _) => hw == w)).isNone
        | none => true
      else true
    else true

/-- Rule N5: evaluate closed ground terms while preserving large `2 ^ w` (`w > 8`) moduli and
never collapsing equalities/inequalities into `True`/`False`. -/
private def wnfEvalGround : Sym.Simp.Simproc := fun e => do
  let e0 := e.consumeMData
  if e0.hasFVar || e0.hasMVar || e0.hasLooseBVars then return .rfl
  if e0.isAppOfArity ``Eq 3 || e0.isAppOfArity ``Ne 3 || e0.isAppOfArity ``Iff 2 ||
      e0.isAppOfArity ``LE.le 4 || e0.isAppOfArity ``LT.lt 4 ||
      e0.isAppOfArity ``GE.ge 4 || e0.isAppOfArity ``GT.gt 4 then
    return .rfl
  if let some w := twoPowExp? e0 then
    if w > 8 then return .rfl
  if let some (a, _) := natSubArgs? e0 then
    if (twoPowExp? a).any (· > 8) then return .rfl
  if e0.isAppOfArity ``BitVec.toNat 2 then
    let arg := (e0.getArg! 1).consumeMData
    if arg.isAppOfArity ``BitVec.signExtend 3 then
      if let some w1 := evalConstNat? (arg.getArg! 0) then
      if let some w2 := evalConstNat? (arg.getArg! 1) then
      if w1 ≤ 128 && w2 ≤ 128 then
        let toNatArg := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit w1) (arg.getArg! 2)
        if let some k := evalConstNat? toNatArg then
          let res := ((BitVec.ofNat w1 k).signExtend w2).toNat
          let resE ← Sym.share (mkNatLit res)
          let pf := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) resE
          return .step resE pf (done := true)
  if !e0.isRawNatLit && (← inferType e0).isConstOf ``Nat then
    if let some v := evalConstNat? e0 then
      let vE ← Sym.share (mkNatLit v)
      if Sym.isSameExpr e vE then return .rfl
      let pf := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) vE
      return .step vE pf (done := true)
  Sym.Simp.evalGround {} e0

/-- Rule N3: send non-atom `BitVec` / `UInt` equations to `.toNat` (or all `Eq`/`Ne` when
`atomEqs`). -/
private def wnfBvEq (atomEqs : Bool := false) : Sym.Simp.Simproc := fun e => do
  let e0 := e.consumeMData
  let resolveWordTy (α : Expr) : MetaM Expr := do
    if α.isAppOfArity ``BitVec 1 || (uintTypeInfo? α).isSome then return α
    if α.isConstOf ``Nat || α.isConstOf ``Int || α.isConstOf ``Bool || α.isSort then return α
    whnfR α
  let stepFor (isNe : Bool) (α0 lhs rhs : Expr) : Sym.SymM Sym.Simp.Result := do
    let α ← resolveWordTy α0
    let rel := if isNe then ``Ne else ``Eq
    if α.isAppOfArity ``BitVec 1 then
      if !atomEqs && (bvWidth? α).isNone then return .rfl
      let w := α.appArg!
      let thm := if isNe then ``LeanQbe.T.FC.Wnf.bv_ne_toNat else ``LeanQbe.T.FC.Wnf.bv_eq_toNat
      let lhsN ← Sym.share (mkApp2 (mkConst ``BitVec.toNat) w lhs)
      let rhsN ← Sym.share (mkApp2 (mkConst ``BitVec.toNat) w rhs)
      let e' ← Sym.share (mkApp3 (mkConst rel [Level.one]) (mkConst ``Nat) lhsN rhsN)
      return .step e' (mkApp3 (mkConst thm) w lhs rhs)
    if let some (_, toNatFn, eqThm, neThm, _, _, _) := uintTypeInfo? α then
      let thm := if isNe then neThm else eqThm
      let lhsN ← Sym.share (mkApp (mkConst toNatFn) lhs)
      let rhsN ← Sym.share (mkApp (mkConst toNatFn) rhs)
      let e' ← Sym.share (mkApp3 (mkConst rel [Level.one]) (mkConst ``Nat) lhsN rhsN)
      return .step e' (mkApp2 (mkConst thm) lhs rhs)
    return .rfl
  if let some (α, lhs, rhs) := e0.eq? then
    if !atomEqs && isWordAtomOrLit lhs && isWordAtomOrLit rhs then return .rfl
    return ← stepFor false α lhs rhs
  if atomEqs && e0.isAppOfArity ``Ne 3 then
    return ← stepFor true (e0.getArg! 0) (e0.getArg! 1) (e0.getArg! 2)
  return .rfl

/-- Build `2 ^ k` as a shared `Nat` term following Rule N5 (evaluated literal when `k ≤ 8`,
symbolic `2 ^ k` when `k > 8`). -/
private def mkTwoPowN5 (k : Nat) : Sym.SymM Expr := do
  if k ≤ 8 then
    Sym.share (mkNatLit (2 ^ k))
  else
    let kLit ← Sym.share (mkNatLit k)
    Sym.share (← mkAppM ``HPow.hPow #[mkNatLit 2, kLit])

/-- Syntactic 2-adic valuation: returns `(maxK, mkModZeroPf)` where `maxK ≥ 1` and `mkModZeroPf k`
constructs a kernel proof of `e % 2 ^ k = 0` for any `1 ≤ k ≤ maxK`. -/
private partial def natTwoAdicDiv? (e : Expr) : Option (Nat × (Nat → Expr)) := do
  let e0 := e.consumeMData
  if let some c := evalConstNat? e0 then
    if c == 0 then failure
    let k := (c ^^^ (c - 1)).log2
    if k ≥ 1 && k ≤ 128 && c % (2 ^ k) == 0 then
      return (k, fun k' =>
        mkApp3 (mkConst ``LeanQbe.T.FC.Wnf.nat_mod_two_pow_const) e (mkNatLit k') mkBoolTrueRefl)
    failure
  if let some (a, b) := natMulArgs? e0 then
    if let some n := twoPowExp? a then
      if n ≥ 1 then
        return (n, fun k' =>
          mkApp4 (mkConst ``LeanQbe.T.FC.Wnf.nat_mod_two_pow_pow_mul)
            (mkNatLit n) b (mkNatLit k') mkBoolTrueRefl)
    if let some (ka, mkA) := natTwoAdicDiv? a then
      return (ka, fun k' =>
        mkApp4 (mkConst ``LeanQbe.T.FC.Wnf.nat_mod_two_pow_mul_left)
          a b (mkNatLit k') (mkA k'))
    if let some (kb, mkB) := natTwoAdicDiv? b then
      return (kb, fun k' =>
        mkApp4 (mkConst ``LeanQbe.T.FC.Wnf.nat_mod_two_pow_mul_right)
          a b (mkNatLit k') (mkB k'))
    failure
  if let some (a, r) := natSubArgs? e0 then
    if let some (a', d) := natModArgs? r.consumeMData then
      if a == a' then
        if let some (kd, mkD) := natTwoAdicDiv? d then
          return (kd, fun k' =>
            mkApp4 (mkConst ``LeanQbe.T.FC.Wnf.nat_mod_two_pow_sub_mod)
              a d (mkNatLit k') (mkD k'))
    failure
  if let some (a, b) := natAddArgs? e0 then
    let (ka, mkA) ← natTwoAdicDiv? a
    let (kb, mkB) ← natTwoAdicDiv? b
    let km := min ka kb
    if km ≥ 1 then
      return (km, fun k' =>
        mkApp5 (mkConst ``LeanQbe.T.FC.Wnf.nat_mod_two_pow_add)
          a b (mkNatLit k') (mkA k') (mkB k'))
  failure

/-- Try to rewrite `a ||| b ↦ a + b` at `Nat` when one operand is divisible by `2 ^ k` and the
other is `< 2 ^ k` (discharged quietly without recording spurious wrap diagnostics). -/
private def natDisjointOrStep? (quietProveLt? : Expr → Nat → Sym.SymM (Option Expr))
    (a b : Expr) : Sym.SymM (Option (Expr × Expr)) := do
  if let some (ka, mkA) := natTwoAdicDiv? a then
    if let some pfHb ← quietProveLt? b ka then
      let sum ← Sym.share (← mkAppM ``HAdd.hAdd #[a, b])
      let pf := mkApp5 (mkConst ``LeanQbe.T.FC.Wnf.nat_or_eq_add_of_mod_lt)
        (mkNatLit ka) a b (mkA ka) pfHb
      return some (sum, pf)
  if let some (kb, mkB) := natTwoAdicDiv? b then
    if let some pfHa ← quietProveLt? a kb then
      let sum ← Sym.share (← mkAppM ``HAdd.hAdd #[a, b])
      let pf := mkApp5 (mkConst ``LeanQbe.T.FC.Wnf.nat_or_eq_add_of_lt_mod)
        (mkNatLit kb) a b pfHa (mkB kb)
      return some (sum, pf)
  return none

/-- Canonicalize literal scaling factors (`t * c ↦ c * t`, `c1 * (c2 * t) ↦ (c1 * c2) * t`),
low-bit masks (`a &&& (2^k - 1) ↦ a % 2^k`), high-bit masks (`a &&& (2^w - 2^k) ↦ a - a % 2^k`
when `a < 2^w`), and disjoint bitwise OR (`a ||| b ↦ a + b`). -/
private def wnfCanonScaleAndMask
    (quietProveLt? : Expr → Nat → Sym.SymM (Option Expr))
    (disjointOr : Bool := true) : Sym.Simp.Simproc := fun e => do
  if let some (a, m) := natAndArgs? e then
    if let some mv := evalConstNat? m then
      if let some k := maskExp? mv then
        let twoPow ← mkTwoPowN5 k
        let e' ← Sym.share (← mkAppM ``HMod.hMod #[a, twoPow])
        let hm := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) m
        let pf := mkApp4 (mkConst ``LeanQbe.T.FC.Wnf.nat_and_mask) a m (mkNatLit k) hm
        return .step e' pf
      if disjointOr then
        if let some (w, k) := highMaskExp? mv then
          if let some pfHa ← quietProveLt? a w then
            let twoPowK ← mkTwoPowN5 k
            let modE ← Sym.share (← mkAppM ``HMod.hMod #[a, twoPowK])
            let e' ← Sym.share (← mkAppM ``HSub.hSub #[a, modE])
            let hm := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) m
            let pf := mkApp6 (mkConst ``LeanQbe.T.FC.Wnf.nat_and_high_mask)
              a m (mkNatLit w) (mkNatLit k) pfHa hm
            return .step e' pf
  if disjointOr then
    if let some (a, b) := natOrArgs? e then
      if let some (e', pf) ← natDisjointOrStep? quietProveLt? a b then
        return .step e' pf
  if let some (a, b) := natMulArgs? e then
    if (evalConstNat? b).isSome && (evalConstNat? a).isNone then
      let e' ← Sym.share (← mkAppM ``HMul.hMul #[b, a])
      let pf := mkApp2 (mkConst ``LeanQbe.T.FC.Wnf.nat_mul_comm_const) a b
      return .step e' pf
    if let some c1 := evalConstNat? a then
      if let some (b1, b2) := natMulArgs? b then
        if let some c2 := evalConstNat? b1 then
          if (evalConstNat? b2).isNone then
            let prod ← Sym.share (mkNatLit (c1 * c2))
            let e' ← Sym.share (← mkAppM ``HMul.hMul #[prod, b2])
            let pf := mkApp3 (mkConst ``LeanQbe.T.FC.Wnf.nat_mul_assoc_const) a b1 b2
            return .step e' pf
  return .rfl

/-- In default `wnf` (`!atomEqs`), normalize `(x ||| y).toNat ↦ lhs' + rhs'` on `BitVec`/`UInt`
whenever `x` and `y` simplify to provably bit-disjoint `Nat` terms, while leaving non-disjoint
`(x ||| y).toNat` untouched. -/
private def wnfWordDisjointOr (methodsRef : IO.Ref Sym.Simp.Methods)
    (quietProveLt? : Expr → Nat → Sym.SymM (Option Expr)) : Sym.Simp.Simproc := fun e => do
  let e0 := e.consumeMData
  let splitWordOr? : Option (Expr × Expr × Expr) :=
    if e0.isAppOfArity ``BitVec.toNat 2 then
      let wE := e0.getArg! 0
      let arg := (e0.getArg! 1).consumeMData
      if arg.isAppOfArity ``HOr.hOr 6 then
        let x := arg.getArg! 4; let y := arg.getArg! 5
        if isWordAtomOrLit x && isWordAtomOrLit y then none
        else
          some (mkApp2 (mkConst ``BitVec.toNat) wE x,
            mkApp2 (mkConst ``BitVec.toNat) wE y,
            mkApp3 (mkConst ``BitVec.toNat_or) wE x y)
      else none
    else
      let tryUInt (toNatFn orThm : Name) : Option (Expr × Expr × Expr) :=
        if e0.isAppOfArity toNatFn 1 then
          let arg := e0.appArg!.consumeMData
          if arg.isAppOfArity ``HOr.hOr 6 then
            let x := arg.getArg! 4; let y := arg.getArg! 5
            if isWordAtomOrLit x && isWordAtomOrLit y then none
            else
              some (mkApp (mkConst toNatFn) x, mkApp (mkConst toNatFn) y,
                mkApp2 (mkConst orThm) x y)
          else none
        else none
      tryUInt ``UInt16.toNat ``UInt16.toNat_or <|>
      tryUInt ``UInt32.toNat ``UInt32.toNat_or <|>
      tryUInt ``UInt64.toNat ``UInt64.toNat_or
  let some (lhs0, rhs0, pfOr) := splitWordOr? | return .rfl
  let methods ← methodsRef.get
  let lhsPre ← Sym.preprocessExpr lhs0
  let rhsPre ← Sym.preprocessExpr rhs0
  let resL ← Sym.simp lhsPre methods
  let resR ← Sym.simp rhsPre methods
  let (lhs', pfL) := match resL with
    | .rfl _ _ => (lhsPre, mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) lhsPre)
    | .step e' h _ _ => (e', h)
  let (rhs', pfR) := match resR with
    | .rfl _ _ => (rhsPre, mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) rhsPre)
    | .step e' h _ _ => (e', h)
  let some (sumE, pfDisj) ← natDisjointOrStep? quietProveLt? lhs' rhs' | return .rfl
  let orRaw ← mkAppM ``HOr.hOr #[lhsPre, rhsPre]
  let orNorm ← mkAppM ``HOr.hOr #[lhs', rhs']
  let pfCongr ← mkCongr (← mkCongrArg (orRaw.appFn!.appFn!) pfL) pfR
  let pf1 := mkApp6 (mkConst ``Eq.trans [Level.one]) (mkConst ``Nat) e0 orRaw orNorm pfOr pfCongr
  let pfTotal := mkApp6 (mkConst ``Eq.trans [Level.one]) (mkConst ``Nat) e0 orNorm sumE pf1 pfDisj
  return .step sumE pfTotal

/-! ## Custom Interval + Bounded `SymM` `Grind` Discharger (`Sym.Simp.Discharger`) -/

/-- Restricted `Grind` config for Tier 2 bound discharge (congruence + ring + cutsat/lia; no
E-matching or case splits). -/
def wnfGrindConfig (base : Lean.Grind.Config := {}) : Lean.Grind.Config :=
  { base with
    ematch := 0
    branches := 0
    splits := 0
    splitIte := false
    splitMatch := false
    splitIndPred := false
    splitImp := false
    ext := false
    funext := false
    mbtc := false }

/-- Focused `Sym.Simp.Discharger` for `@[wnf_wrap]` conditional rules (Tier 1 structural intervals,
Tier 2 bounded `SymM` `grind`, and optional wrap diagnostics when `diagRefs?` is `some`). -/
private def mkWnfDischargerOpt (env : IntervalEnv) (tier2 : Expr → Sym.SymM (Option Expr))
    (diagRefs? : Option (IO.Ref Expr × IO.Ref (Array RetainedWrap)))
    (extended : Bool := false) : Sym.Simp.Discharger := fun prop => do
  let recordDiag (mkW : Expr → MetaM RetainedWrap) : MetaM Unit := do
    if let some (curRedexRef, retainedRef) := diagRefs? then
      let redex ← curRedexRef.get; let w ← mkW redex
      retainedRef.modify fun arr => if arr.any (·.expr == redex) then arr else arr.push w
  let prop ← Sym.instantiateMVarsS prop
  if let some (t, m) := natLtArgs? prop then
    if let some mv := evalConstNat? m then
      let iv ← natIntervalOf env t extended
      if let some (hi, pfHi) := iv.hi? then
        if hi < mv then
          return .solved (mkApp5 (mkConst ``LeanQbe.T.FC.Wnf.nat_lt_of_le_of_ble)
            t (mkNatLit hi) m pfHi mkBoolTrueRefl) (contextDependent := true)
      if let some pf ← tier2 prop then return .solved pf (contextDependent := true)
      recordDiag fun redex => do
        return { expr := redex, missing := prop, interval? := iv.hi?.map fun (hi, _) => (iv.lo, hi)
                 limit? := some (mv - 1), hint := ← mkWrapHint env t extended }
      return .failed (contextDependent := true)
  if let some (b, a) := natLeArgs? prop then
    if let some pf ← proveLeTier1? env b a extended then
      return .solved pf (contextDependent := true)
    if let some pf ← tier2 prop then return .solved pf (contextDependent := true)
    recordDiag fun redex => do
      return { expr := redex, missing := prop
               hint := s!"cannot prove non-underflow `{← ppExpr b} ≤ {← ppExpr a}`" }
    return .failed (contextDependent := true)
  if let some (loE, t) := intLeArgs? prop then
    if let some loV := evalConstInt? loE then
      if let some iv ← intIntervalOf? t then
        if loV ≤ iv.lo then
          let pf := mkApp5 (mkConst ``Int.le_trans) loE (toExpr iv.lo) t
            (mkApp3 (mkConst ``LeanQbe.T.FC.Wnf.int_le_of_decide)
              loE (toExpr iv.lo) mkBoolTrueRefl) iv.pfLo
          return .solved pf (contextDependent := true)
      if let some pf ← tier2 prop then return .solved pf (contextDependent := true)
      recordDiag fun redex => do
        return { expr := redex, missing := prop
                 hint := s!"add signed lower bound `{← ppExpr prop}` to eliminate signed wrap" }
      return .failed (contextDependent := true)
  if let some (t, hiE) := intLtArgs? prop then
    if let some hiV := evalConstInt? hiE then
      if let some iv ← intIntervalOf? t then
        if iv.hi < hiV then
          let pf := mkApp5 (mkConst ``Int.lt_of_le_of_lt) t (toExpr iv.hi) hiE iv.pfHi
            (mkApp3 (mkConst ``LeanQbe.T.FC.Wnf.int_lt_of_decide)
              (toExpr iv.hi) hiE mkBoolTrueRefl)
          return .solved pf (contextDependent := true)
      if let some pf ← tier2 prop then return .solved pf (contextDependent := true)
      recordDiag fun redex => do
        return { expr := redex, missing := prop
                 hint := s!"add signed upper bound `{← ppExpr prop}` to eliminate signed wrap" }
      return .failed (contextDependent := true)
  if let some pf ← tier2 prop then return .solved pf (contextDependent := true)
  return .failed (contextDependent := true)

def mkWnfDischarger (env : IntervalEnv) (tier2 : Expr → Sym.SymM (Option Expr))
    (curRedexRef : IO.Ref Expr) (retainedRef : IO.Ref (Array RetainedWrap))
    (extended : Bool := false) : Sym.Simp.Discharger :=
  mkWnfDischargerOpt env tier2 (some (curRedexRef, retainedRef)) extended

private structure WnfTheoremTables where
  coreThms   : Sym.Simp.Simproc
  wrapThms   : Sym.Simp.Theorems
  orWrapThms : Option Sym.Simp.Theorems

private def mkWnfTheoremTables (atomEqs : Bool := false) (disjointOr : Bool := true) :
    CoreM WnfTheoremTables := do
  let wnfThms ← wnfExt.getTheorems
  let baseThms ← if disjointOr then
      pure (wnfThms.rewrite <|> (← wnfBitExt.getTheorems).rewrite)
    else pure wnfThms.rewrite
  let coreThms ← if atomEqs then
      pure (baseThms <|> (← wnfNormExt.getTheorems).rewrite)
    else pure baseThms
  let wrapThms ← wnfWrapExt.getTheorems
  let orWrapThms ← if disjointOr then some <$> wnfOrWrapExt.getTheorems else pure none
  return { coreThms, wrapThms, orWrapThms }

/-- Assemble `Sym.Simp.Methods` for `wnf` from pre-fetched `WnfTheoremTables` and
`mkWnfDischargerOpt`. -/
private def mkWnfMethodsFromTables (tables : WnfTheoremTables) (env : IntervalEnv)
    (tier2 : Expr → Sym.SymM (Option Expr))
    (retainedRef? : Option (IO.Ref (Array RetainedWrap)))
    (atomEqs : Bool := false) (disjointOr : Bool := true) : MetaM Sym.Simp.Methods := do
  let diagRefs? ← retainedRef?.mapM fun r => return (← IO.mkRef (mkConst ``True), r)
  let disch := mkWnfDischargerOpt env tier2 diagRefs? atomEqs
  let quietDisch := mkWnfDischargerOpt env tier2 none atomEqs
  let quietProveLt? (t : Expr) (k : Nat) : Sym.SymM (Option Expr) := do
    if k > 256 then return none
    let twoPowE ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit k]
    let iv ← natIntervalOf env t atomEqs
    if let some (hi, pfHi) := iv.hi? then
      if hi < 2 ^ k then
        return some (mkApp5 (mkConst ``LeanQbe.T.FC.Wnf.nat_lt_of_le_of_ble)
          t (mkNatLit hi) twoPowE pfHi mkBoolTrueRefl)
    tier2 (← mkAppM ``LT.lt #[t, twoPowE])
  let wrapProc : Sym.Simp.Simproc := match diagRefs? with
    | some (curRedexRef, _) => fun e => do curRedexRef.set e; tables.wrapThms.rewrite disch e
    | none => tables.wrapThms.rewrite disch
  let pre := Sym.Simp.simpControl >> Sym.Simp.simpArrowTelescope
  match disjointOr, tables.orWrapThms with
  | true, some orWrapThms =>
    let orWrapProc : Sym.Simp.Simproc := orWrapThms.rewrite quietDisch
    if atomEqs then
      return { pre, post := wnfEvalGround <|> wnfBvEq true <|> tables.coreThms <|>
        wnfCanonScaleAndMask quietProveLt? true <|> wrapProc <|> orWrapProc }
    let methodsRef ← IO.mkRef ({} : Sym.Simp.Methods)
    let methods : Sym.Simp.Methods :=
      { pre, post := wnfEvalGround <|> wnfBvEq false <|> tables.coreThms <|>
          wnfCanonScaleAndMask quietProveLt? true <|> wrapProc <|> orWrapProc <|>
          wnfWordDisjointOr methodsRef quietProveLt? }
    methodsRef.set methods; return methods
  | _, _ =>
    return { pre, post := wnfEvalGround <|> wnfBvEq atomEqs <|> tables.coreThms <|>
      wnfCanonScaleAndMask quietProveLt? false <|> wrapProc }

private def mkWnfMethodsCore (env : IntervalEnv) (tier2 : Expr → Sym.SymM (Option Expr))
    (retainedRef : IO.Ref (Array RetainedWrap)) (atomEqs : Bool := false)
    (disjointOr : Bool := true) : MetaM Sym.Simp.Methods := do
  mkWnfMethodsFromTables (← mkWnfTheoremTables atomEqs disjointOr) env tier2
    (some retainedRef) atomEqs disjointOr

def mkWnfMethods (env : IntervalEnv) (tier2 : Expr → Sym.SymM (Option Expr))
    (retainedRef : IO.Ref (Array RetainedWrap)) (atomEqs : Bool := false) :
    MetaM Sym.Simp.Methods :=
  mkWnfMethodsCore env tier2 retainedRef atomEqs true

private def filterActiveWraps (e' : Expr) (wraps : Array RetainedWrap) : Array RetainedWrap :=
  wraps.filter fun w => (e'.find? (· == w.expr)).isSome

/-! ## Tier 2 Bounded `SymM` `Grind` Fallback -/

/-- Run a single bounded `Grind` discharge on a fresh copy of `goal` (sharing `Sym.State`). -/
private def runBoundedGrindProve? (goal : Meta.Grind.Goal) (prop : Expr)
    (methods : Meta.Grind.MethodsRef) (ctx : Meta.Grind.Context) (st : Meta.Grind.State) :
    Sym.SymM (Option Expr) := do
  let prop ← Sym.instantiateMVarsS prop
  if prop.hasExprMVar then return none
  let ctx' : Meta.Grind.Context := { ctx with config := wnfGrindConfig ctx.config }
  let savedIssues ← Sym.getIssues
  try
    let res ← (do
      let mvar ← mkFreshExprSyntheticOpaqueMVar prop
      let g := { goal with mvarId := mvar.mvarId! }
      let g ← Meta.Grind.processHypotheses g
      let some mvarContra ← g.mvarId.byContra? | return none
      let (_, mvarContra) ← mvarContra.intro1
      let g := { g with mvarId := mvarContra }
      let g ← Meta.Grind.processHypotheses g
      if (← Meta.Grind.solve g).isSome then
        return none
      let pf ← instantiateMVars mvar
      if pf.hasSyntheticSorry || pf.hasExprMVar then return none
      return some pf : Meta.Grind.GrindM (Option Expr)) methods ctx' |>.run' st
    return res
  catch _ =>
    return none
  finally
    modifyThe Sym.State fun s => { s with issues := savedIssues }

/-- Build a fresh `Grind.Goal` + `Grind.State` snapshot for `mvarId` inside `SymM`. -/
private def buildGrindGoalFor (mvarId : MVarId) (methods : Meta.Grind.MethodsRef)
    (ctx : Meta.Grind.Context) (st0 : Meta.Grind.State) :
    Sym.SymM (Meta.Grind.Goal × Meta.Grind.State) := do
  let decl ← mvarId.getDecl
  (do
    let pm ← mkFreshExprMVarAt decl.lctx decl.localInstances (mkConst ``False)
    let g ← Meta.Grind.mkGoal pm.mvarId!
    let g ← g.internalizeAll
    return (g, ← get) : Meta.Grind.GrindM _) methods ctx |>.run' st0

/-- Lazily build an `MVarId`-keyed Tier 2 bounded `Grind` discharger inside `GrindM` (sharing
`Sym.State`). Reuses `initGoal?` while `curMVarId` matches it, and rebuilds a fresh `Grind.Goal`
and proof memo whenever hypothesis normalization advances to a new `MVarId`. -/
def mkGrindTier2Factory (initGoal? : Option Meta.Grind.Goal := none) :
    Meta.Grind.GrindM (MVarId → Expr → Sym.SymM (Option Expr)) := do
  let methods ← Meta.Grind.getMethodsRef; let ctx ← readThe Meta.Grind.Context; let st0 ← get
  let cacheRef ← IO.mkRef
    (none : Option (MVarId × Meta.Grind.Goal × Meta.Grind.State × Std.HashMap Expr (Option Expr)))
  return fun curMVarId prop => do
    let rebuild : Sym.SymM (Meta.Grind.Goal × Meta.Grind.State × Std.HashMap Expr (Option Expr)) :=
      do let (g', s') ← buildGrindGoalFor curMVarId methods ctx st0
         cacheRef.set (some (curMVarId, g', s', {})); return (g', s', {})
    let (goal, st, memo) ← match ← cacheRef.get with
      | some (mid, g, s, m) => if mid == curMVarId then pure (g, s, m) else rebuild
      | none => match initGoal? with
        | some gInit =>
          if gInit.mvarId == curMVarId then
            cacheRef.set (some (curMVarId, gInit, st0, {})); pure (gInit, st0, {})
          else rebuild
        | none => rebuild
    if let some cached := memo[prop]? then return cached
    let res ← runBoundedGrindProve? goal prop methods ctx st
    cacheRef.set (some (curMVarId, goal, st, memo.insert prop res))
    return res

/-! ## Core Expression & Location Entry Points -/

private def wnfExprSymWithMethods (e : Expr) (methods : Sym.Simp.Methods)
    (retainedRef? : Option (IO.Ref (Array RetainedWrap))) :
    Sym.SymM (Expr × Option Expr × Array RetainedWrap) := do
  if let some r := retainedRef? then r.set #[]
  let e0 ← instantiateMVars e
  let res ← Sym.simp (← Sym.preprocessExpr e0) methods
  let (e', pf?) := match res with
    | .rfl _ _ => (e0, none) | .step e' h _ _ => (e', some h)
  let active ← match retainedRef? with
    | none => pure #[]
    | some retainedRef =>
      (filterActiveWraps e' (← retainedRef.get)).mapM fun w =>
        return { w with rendered? := some (← formatRetainedWrap w) }
  if !active.isEmpty then trace[wnf] "{← formatRetainedWraps active}"
  return (e', pf?, active)

private def wnfExprSymCore (e : Expr) (env : IntervalEnv) (tier2 : Expr → Sym.SymM (Option Expr))
    (atomEqs : Bool := false) (disjointOr : Bool := true) :
    Sym.SymM (Expr × Option Expr × Array RetainedWrap) := do
  let retainedRef ← IO.mkRef (#[] : Array RetainedWrap)
  let methods ← mkWnfMethodsCore env tier2 retainedRef atomEqs disjointOr
  wnfExprSymWithMethods e methods (some retainedRef)

/-- Normalize expression `e` in `SymM`, returning `(e', eqPf?, activeWraps)`. Preserves bitwise-OR
atoms when `atomEqs = false` (used by implicit `framecalc` index canonicalization). -/
def wnfExprSym (e : Expr) (env : IntervalEnv) (tier2 : Expr → Sym.SymM (Option Expr))
    (atomEqs : Bool := false) : Sym.SymM (Expr × Option Expr × Array RetainedWrap) :=
  wnfExprSymCore e env tier2 atomEqs atomEqs

/-- Normalize `e` in `GrindM`, reusing `egoal` for Tier 2 bounded `grind` and an optional
`IntervalEnv` (preserving bitwise-OR atoms during `framecalc.canonAddr` index focusing). -/
def wnfExprOnSession (egoal : Meta.Grind.Goal) (e : Expr)
    (env? : Option IntervalEnv := none) :
    Meta.Grind.GrindM (Expr × Option Expr × IntervalEnv) := do
  let env ← match env? with | some env => pure env | none => buildIntervalEnv
  let tier2For ← mkGrindTier2Factory (some egoal)
  let retainedRef? ← if ← isTracingEnabledFor `wnf then
      some <$> IO.mkRef (#[] : Array RetainedWrap)
    else pure none
  let tables ← mkWnfTheoremTables false false
  let methods ← mkWnfMethodsFromTables tables env (tier2For egoal.mvarId) retainedRef? false false
  let (e', pf?, _) ← wnfExprSymWithMethods e methods retainedRef?
  return (e', pf?, env)

private def wnfAtLocationSymWithTables (tables : WnfTheoremTables) (mvarId : MVarId)
    (loc : Location) (strict : Bool)
    (tier2For : MVarId → Expr → Sym.SymM (Option Expr)) (atomEqs : Bool := false) :
    Sym.SymM MVarId := do
  let retainedRef? ← if ← pure strict <||> isTracingEnabledFor `wnf then
      some <$> IO.mkRef (#[] : Array RetainedWrap)
    else pure none
  let stateCacheRef ← IO.mkRef (none : Option (MVarId × Sym.Simp.Methods))
  let getMethods (cur : MVarId) : Sym.SymM Sym.Simp.Methods := do
    if let some (mid, methods) ← stateCacheRef.get then if mid == cur then return methods
    let methods ← cur.withContext do
      mkWnfMethodsFromTables tables (← buildIntervalEnv) (tier2For cur) retainedRef? atomEqs true
    stateCacheRef.set (some (cur, methods)); return methods
  let (cur, allWraps) ← FC.SymSimp.simpAtLocationSym "wnf" mvarId loc fun cur e => do
    wnfExprSymWithMethods e (← getMethods cur) retainedRef?
  if strict && !allWraps.isEmpty then
    cur.withContext do throwError "{← formatRetainedWraps allWraps}"
  return cur

/-- Run `wnf` over a `Location` on `mvarId` inside `SymM`, caching `WnfTheoremTables` for the call
and refreshing `IntervalEnv` / `Sym.Simp.Methods` / `Grind.Goal` when `cur` advances. -/
def wnfAtLocationSym (mvarId : MVarId) (loc : Location) (strict : Bool)
    (tier2For : MVarId → Expr → Sym.SymM (Option Expr)) (atomEqs : Bool := false) :
    Sym.SymM MVarId := do
  wnfAtLocationSymWithTables (← mkWnfTheoremTables atomEqs true) mvarId loc strict tier2For atomEqs

/-! ## Tactic Syntax (`by` mode and `sym =>` mode) -/

private def parseStrictFlag (optStx : Syntax) : Bool :=
  !optStx.isNone && optStx.getNumArgs ≥ 4 && optStx[3][0].getAtomVal == "true"

private def runTacWnf (strict atomEqs : Bool) (locStx : Syntax) : TacticM Unit := do
  let loc := expandOptLocation locStx; let mvarId ← getMainGoal
  let params ← Meta.Grind.mkDefaultParams (wnfGrindConfig {})
  let mvarId' ← Meta.Grind.GrindM.run (params := params) do
    wnfAtLocationSym mvarId loc strict (← mkGrindTier2Factory none) atomEqs
  replaceMainGoal [mvarId']

/-- Normalize machine-word arithmetic and comparisons into canonical `Nat`/`Int` word normal form.
Pass `(strict := true)` to fail with a detailed interval diagnostic if any wrap remains. -/
syntax (name := tacWnf) "wnf"
  (ppSpace "(" &"strict" " := " (&"true" <|> &"false") ")")?
  (ppSpace Parser.Tactic.location)? : tactic

@[tactic tacWnf] def evalTacWnf : Tactic := fun stx =>
  runTacWnf (parseStrictFlag stx[1]) false stx[2]

/-- Internal `wnf` normalization for `wnf_omega`: converts all `BitVec` `Eq`/`Ne` to `Nat`. -/
syntax (name := tacWnfNorm) "wnf_norm" (ppSpace Parser.Tactic.location)? : tactic
/-- Normalize word arithmetic (default: pure hypotheses + `⊢`) and close with `omega`. -/
syntax (name := tacWnfOmega) "wnf_omega" (ppSpace Parser.Tactic.location)? : tactic
/-- `wnf` in `sym =>` mode: shares the ambient `Sym` hash-consing table and `Grind.Goal` E-graph. -/
syntax (name := grindWnf) "wnf"
  (ppSpace "(" &"strict" " := " (&"true" <|> &"false") ")")?
  (ppSpace Parser.Tactic.location)? : grind
/-- `wnf_norm` in `sym =>` mode: normalizes machine-word arithmetic and all `BitVec` `Eq`/`Ne`. -/
syntax (name := grindWnfNorm) "wnf_norm" (ppSpace Parser.Tactic.location)? : grind
/-- `wnf_omega` in `sym =>` mode: normalizes word arithmetic and closes with `omega` or `grind`. -/
syntax (name := grindWnfOmega) "wnf_omega" (ppSpace Parser.Tactic.location)? : grind

end FC.Wnf
end

meta section
namespace FC.Wnf
open Lean Meta Elab Tactic Lean.Elab.Tactic.Grind

private def isWordConstName (n : Name) : Bool :=
  n == ``BitVec || n == ``BitVec.toNat || n == ``BitVec.ofNat || n == ``BitVec.ofInt ||
  n == ``BitVec.setWidth || n == ``BitVec.signExtend || n == ``BitVec.zeroExtend ||
  n == ``BitVec.ofBool || n == ``BitVec.toInt ||
  n == ``UInt8 || n == ``UInt8.toNat || n == ``UInt16 || n == ``UInt16.toNat ||
  n == ``UInt32 || n == ``UInt32.toNat || n == ``UInt64 || n == ``UInt64.toNat ||
  n == ``Int.ofNat || n == ``Int.negSucc || n == ``Int.natAbs || n == ``Bool.toNat ||
  n == ``HMod.hMod || n == ``HDiv.hDiv ||
  n == ``HShiftLeft.hShiftLeft || n == ``HShiftRight.hShiftRight ||
  n == ``HAnd.hAnd || n == ``HOr.hOr || n == ``HXor.hXor ||
  n == ``Nat.lor || n == ``Nat.xor || n == `LeanQbe.T.Val

public partial def exprNeedsWnfNorm (e : Expr) : Bool :=
  let e := e.consumeMData
  if e.isAppOfArity ``BitVec.toNat 2 then
    exprNeedsWnfNorm (e.getArg! 1)
  else match e with
  | .const n _ => isWordConstName n || n.getRoot == `BitVec || n.getRoot == `Int
  | .app f a => exprNeedsWnfNorm f || exprNeedsWnfNorm a
  | .lam _ d b _ | .forallE _ d b _ => exprNeedsWnfNorm d || exprNeedsWnfNorm b
  | .letE _ t v b _ => exprNeedsWnfNorm t || exprNeedsWnfNorm v || exprNeedsWnfNorm b
  | .proj _ _ b => exprNeedsWnfNorm b
  | _ => false

private def exprHasWordTerm (e : Expr) : Bool :=
  (e.find? fun t => match t with
    | .const n _ => isWordConstName n || n.getRoot == `BitVec || n.getRoot == `Int
    | _ => false).isSome

public def isWpOrJoinHyp (ty : Expr) : MetaM Bool := do
  if !ty.isForall && !(ty.isAppOf `LeanQbe.T.wp || ty.isAppOf `LeanQbe.T.Expr.wp ||
      ty.isAppOf `LeanQbe.T.Func.wp) then
    return (← FC.spatialView? ty).isSome
  forallTelescope ty fun xs concl => do
    if (← FC.spatialView? concl).isSome then return true
    let fn := concl.getAppFn
    if fn.isConstOf `LeanQbe.T.wp || fn.isConstOf `LeanQbe.T.Expr.wp ||
        fn.isConstOf `LeanQbe.T.Func.wp then
      return true
    xs.anyM fun x => do
      let xTy ← instantiateMVars (← inferType x)
      FC.isSpatialHyp xTy

private partial def collectExprDataFVarsGo (lctx : LocalContext) (e : Expr)
    (seen : FVarIdSet) (out : Array FVarId) : MetaM (FVarIdSet × Array FVarId) := do
  let e := e.consumeMData
  if !e.hasFVar then return (seen, out)
  match e with
  | .fvar fid =>
    if seen.contains fid then return (seen, out)
    let mut s := seen.insert fid; let mut o := out.push fid
    if let some d := lctx.find? fid then
      if !d.type.isSort then (s, o) ← collectExprDataFVarsGo lctx d.type s o
      if let some v := d.value? then
        if !(← isProp d.type) then (s, o) ← collectExprDataFVarsGo lctx v s o
    return (s, o)
  | .app f a | .lam _ f a _ | .forallE _ f a _ =>
    let (s, o) ← collectExprDataFVarsGo lctx f seen out; collectExprDataFVarsGo lctx a s o
  | .letE _ t v b _ =>
    let (s, o) ← collectExprDataFVarsGo lctx t seen out
    let (s, o) ← collectExprDataFVarsGo lctx v s o; collectExprDataFVarsGo lctx b s o
  | .proj _ _ b => collectExprDataFVarsGo lctx b seen out
  | _ => return (seen, out)

private def collectExprDataFVars (lctx : LocalContext) (e : Expr) : MetaM (Array FVarId) :=
  (·.2) <$> collectExprDataFVarsGo lctx e {} #[]

private def isOmegaEqTy (α : Expr) : MetaM Bool := do
  let α := α.consumeMData
  if α.hasLooseBVars then return false
  let isBasic (t : Expr) := t.isConstOf ``Nat || t.isConstOf ``Int || t.isConstOf ``Bool ||
    t.isAppOf ``Fin || t.isSort
  if isBasic α then return true
  if α.isAppOf ``List || α.isAppOf ``Array || α.isAppOf ``BitVec ||
      α.isConstOf ``ByteArray || α.isConstOf ``String || (uintTypeInfo? α).isSome ||
      α.isAppOf `LeanQbe.T.Val || α.isAppOf `Kraken.Mem || α.isAppOf `LeanQbe.T.Mem then
    return false
  return isBasic (← whnfR α).consumeMData

private partial def isOmegaRelProp (ty : Expr) : MetaM Bool := do
  let ty := ty.consumeMData
  if ty.isConstOf ``False then return true
  if ty.isAppOfArity ``And 2 || ty.isAppOfArity ``Or 2 || ty.isAppOfArity ``Iff 2 then
    return (← isOmegaRelProp (ty.getArg! 0)) || (← isOmegaRelProp (ty.getArg! 1))
  if let some inner := ty.not? then return ← isOmegaRelProp inner
  if ty.isAppOfArity ``Exists 2 then
    return ← match (ty.getArg! 1).consumeMData with
      | .lam _ _ b _ => isOmegaRelProp b | _ => pure true
  if let .forallE _ d b _ := ty then
    return !b.hasLooseBVars && ((← isOmegaRelProp d) || (← isOmegaRelProp b))
  if ty.isAppOfArity ``Eq 3 || ty.isAppOfArity ``Ne 3 then return ← isOmegaEqTy (ty.getArg! 0)
  if ty.isAppOfArity ``LE.le 4 || ty.isAppOfArity ``LT.lt 4 || ty.isAppOfArity ``GE.ge 4 ||
      ty.isAppOfArity ``GT.gt 4 || ty.isAppOfArity ``Dvd.dvd 4 then
    let α := (ty.getArg! 0).consumeMData
    return !(α.isAppOf ``BitVec || (uintTypeInfo? α).isSome)
  return false

private def closeRelFVars {α : Type} [Inhabited α] (init : FVarIdSet)
    (cands : Array (Array FVarId × α)) : Array α × FVarIdSet := Id.run do
  let mut rel := init; let mut taken := Array.replicate cands.size false; let mut changed := true
  while changed do
    changed := false
    for i in [:cands.size] do
      if !taken[i]! && cands[i]!.1.any rel.contains then
        taken := taken.set! i true; rel := cands[i]!.1.foldl (·.insert ·) rel; changed := true
  let mut out : Array α := #[]
  for i in [:cands.size] do if taken[i]! then out := out.push cands[i]!.2
  return (out, rel)

private def neArgs? (e : Expr) : Option (List Level × Expr × Expr × Expr) :=
  let e := e.consumeMData
  if let .app (.app (.app (.const ``Ne lvls) α) a) b := e then some (lvls, α, a, b)
  else e.not?.bind fun inner =>
    if let .app (.app (.app (.const ``Eq lvls) α) a) b := inner.consumeMData then
      some (lvls, α, a, b)
    else none

private def proveEdge2Hop? (env : IntervalEnv) (a b : Expr) (strict : Bool) : Option Expr := do
  let toLe (x : RelEdge) :=
    if x.delta == 0 then x.pf else mkApp3 (mkConst ``Nat.le_of_lt) x.lhs x.rhs x.pf
  for e in env.edges do
    if e.lhs == a && e.rhs == b then
      if !strict then return toLe e else if e.delta == 1 then return e.pf
  if env.edges.size > 64 then failure
  for e1 in env.edges do
    if e1.lhs == a then
      for e2 in env.edges do
        if e2.lhs == e1.rhs && e2.rhs == b && (!strict || e1.delta == 1 || e2.delta == 1) then
          if !strict then return mkApp5 (mkConst ``Nat.le_trans) a e1.rhs b (toLe e1) (toLe e2)
          if e1.delta == 1 then
            return mkApp5 (mkConst ``Nat.lt_of_lt_of_le) a e1.rhs b e1.pf (toLe e2)
          return mkApp5 (mkConst ``Nat.lt_of_le_of_lt) a e1.rhs b e1.pf e2.pf
  failure

private def proveLtTier1? (env : IntervalEnv) (a b : Expr) : MetaM (Option Expr) := do
  if let some pf := proveEdge2Hop? env a b true then return some pf
  let some (ha, pfa) := (← natIntervalOf env a true).hi? | return none
  if let some mb := evalConstNat? b then
    if ha < mb then
      return some (mkApp5 (mkConst ``LeanQbe.T.FC.Wnf.nat_lt_of_le_of_ble)
        a (mkNatLit ha) b pfa mkBoolTrueRefl)
  let ib ← natIntervalOf env b true
  if ha < ib.lo then
    let pfLt := mkApp5 (mkConst ``LeanQbe.T.FC.Wnf.nat_lt_of_le_of_ble)
      a (mkNatLit ha) (mkNatLit ib.lo) pfa mkBoolTrueRefl
    return some (mkApp5 (mkConst ``Nat.lt_of_lt_of_le) a (mkNatLit ib.lo) b pfLt ib.pfLo)
  return none

private structure Tier1HypIndex where
  exact  : Std.HashMap Expr Expr := {}
  symmNe : Std.HashMap (Expr × Expr × Expr) Expr := {}

private def buildTier1HypIndex : MetaM Tier1HypIndex := do
  let mut exact : Std.HashMap Expr Expr := {}
  let mut symmNe : Std.HashMap (Expr × Expr × Expr) Expr := {}
  for d in (← getLCtx) do
    if d.isImplementationDetail || d.isAuxDecl then continue
    let dty := (← instantiateMVars d.type).consumeMData
    if !exact.contains dty then
      exact := exact.insert dty d.toExpr
    if let some (_, α, b, a) := neArgs? dty then
      let key := (α, a, b)
      if !symmNe.contains key then
        symmNe := symmNe.insert key d.toExpr
  return { exact, symmNe }

private partial def provePropTier1? (getHypIdx : MetaM Tier1HypIndex)
    (getEnv : MetaM IntervalEnv) (prop : Expr) (fuel : Nat := 8) : MetaM (Option Expr) := do
  let prop := prop.consumeMData
  if prop.hasExprMVar then return none
  if prop.isConstOf ``True then return some (mkConst ``True.intro)
  if let .app (.app (.app (.const ``Eq lvls) α) a) b := prop then
    if a == b then return some (mkApp2 (mkConst ``Eq.refl lvls) α a)
  let neProp? := neArgs? prop
  let hypIdx ← getHypIdx
  if let some pf := hypIdx.exact[prop]? then return some pf
  if let some (lvls, α, a, b) := neProp? then
    if let some hSymm := hypIdx.symmNe[(α, a, b)]? then
      return some (mkApp4 (mkConst ``Ne.symm lvls) α b a hSymm)
  if fuel > 0 && prop.isAppOfArity ``And 2 then
    let p1 := prop.getArg! 0; let p2 := prop.getArg! 1
    if let some pf1 ← provePropTier1? getHypIdx getEnv p1 (fuel - 1) then
      if let some pf2 ← provePropTier1? getHypIdx getEnv p2 (fuel - 1) then
        return some (mkApp4 (mkConst ``And.intro) p1 p2 pf1 pf2)
  if let some (b, a) := natLeArgs? prop then
    let env ← getEnv
    if let some pf ← proveLeTier1? env b a true then return some pf
    if let some pf := proveEdge2Hop? env b a false then return some pf
  if let some (a, b) := natLtArgs? prop then
    if let some pf ← proveLtTier1? (← getEnv) a b then return some pf
  if let some (lvls, α, a, b) := neProp? then
    if α.isConstOf ``Nat then
      let env ← getEnv
      if let some pf ← proveLtTier1? env a b then return some (← mkAppM ``Nat.ne_of_lt #[pf])
      if let some pf ← proveLtTier1? env b a then
        return some (mkApp4 (mkConst ``Ne.symm lvls) α b a (← mkAppM ``Nat.ne_of_lt #[pf]))
  return none

/-- Close `mvarId` via Tier-1 (`rfl`, `assumption`, or interval proof) before `Omega.omega`. -/
public def tryCloseGoalTier1 (mvarId : MVarId) : MetaM Bool := mvarId.withContext do
  let prop ← instantiateMVars (← mvarId.getType)
  if prop.hasExprMVar then return false
  let idxRef ← IO.mkRef (none : Option Tier1HypIndex)
  let getHypIdx : MetaM Tier1HypIndex := do
    if let some idx ← idxRef.get then return idx
    let idx ← buildTier1HypIndex; idxRef.set (some idx); return idx
  let envRef ← IO.mkRef (none : Option IntervalEnv)
  let getEnv : MetaM IntervalEnv := do
    if let some env ← envRef.get then return env
    let env ← buildIntervalEnv; envRef.set (some env); return env
  if let some pf ← provePropTier1? getHypIdx getEnv prop then mvarId.assign pf; return true
  withReducibleAndInstances mvarId.assumptionCore

private def mkWnfPureHypStages (tables : WnfTheoremTables) (mvarId : MVarId)
    (tier2For : MVarId → Expr → Sym.SymM (Option Expr)) :
    Sym.SymM (Array Hypothesis × Option (Sym.SymM (Option (Array Hypothesis)))) :=
  mvarId.withContext do
    let lctx ← getLCtx
    let mut pureDecls : Array (Expr × Expr × Array FVarId) := #[]
    let mut relCands : Array (Array FVarId × Unit) := #[]
    for d in lctx do
      if d.isImplementationDetail || d.isAuxDecl then continue
      let ty ← instantiateMVars d.type
      if !(← isProp ty) then continue
      let needsNorm := exprNeedsWnfNorm ty
      let isRel ← if !needsNorm then isOmegaRelProp ty else pure false
      if (!needsNorm && !isRel) || (← FC.isSpatialHyp ty) || (← isWpOrJoinHyp ty) then continue
      let fvs ← collectExprDataFVars lctx ty
      relCands := relCands.push (fvs, ())
      if needsNorm then pureDecls := pureDecls.push (d.toExpr, ty, fvs)
    if pureDecls.isEmpty then return (#[], none)
    let init ← collectExprDataFVars lctx (← instantiateMVars (← mvarId.getType))
    let relFVars? := if init.isEmpty then none else
      some (closeRelFVars (init.foldl (·.insert ·) {}) relCands).2
    let env ← buildIntervalEnv
    let retainedRef? ← if ← isTracingEnabledFor `wnf then
        some <$> IO.mkRef (#[] : Array RetainedWrap)
      else pure none
    let methods ← mkWnfMethodsFromTables tables env (tier2For mvarId) retainedRef? true true
    let normOne (hExpr ty : Expr) : Sym.SymM (Option (Expr × Expr)) := do
      let (ty', pf?, _) ← wnfExprSymWithMethods ty methods retainedRef?
      return pf?.map fun hEq => (ty', mkApp4 (mkConst ``Eq.mp [Level.zero]) ty ty' hEq hExpr)
    let mut slots : Array (Option (Expr × Expr)) := Array.replicate pureDecls.size none
    let mut skippedIdx : Array Nat := #[]
    let mut relHyps : Array Hypothesis := #[]
    for i in [:pureDecls.size] do
      let (hExpr, ty, fvs) := pureDecls[i]!
      let inRel := match relFVars? with
        | some rel => fvs.isEmpty || fvs.any rel.contains
        | none => true
      if inRel then
        if let some pair ← normOne hExpr ty then
          slots := slots.set! i (some pair)
          relHyps := relHyps.push {
            userName := Name.mkSimple s!"_wnf_h{relHyps.size}", type := pair.1, value := pair.2 }
      else
        skippedIdx := skippedIdx.push i
    if skippedIdx.isEmpty then return (relHyps, none)
    let mkAll : Sym.SymM (Option (Array Hypothesis)) := mvarId.withContext do
      let mut slots2 := slots; let mut addedNew := false
      for i in skippedIdx do
        let (hExpr, ty, _) := pureDecls[i]!
        if let some pair ← normOne hExpr ty then
          slots2 := slots2.set! i (some pair); addedNew := true
      if !addedNew then return none
      let mut allHyps : Array Hypothesis := #[]
      for slot in slots2 do
        if let some (ty', val) := slot then
          allHyps := allHyps.push {
            userName := Name.mkSimple s!"_wnf_h{allHyps.size}", type := ty', value := val }
      return some allHyps
    return (relHyps, some mkAll)

private partial def visitOmegaExpr (seenRef : IO.Ref ExprSet) (extraRef : IO.Ref (List Expr))
    (visitRef : IO.Ref ExprSet) (e : Expr) : MetaM Unit := do
  let e := e.consumeMData
  if (← visitRef.get).contains e then return
  visitRef.modify (·.insert e)
  if !e.hasLooseBVars then
    let seen ← seenRef.get
    if !seen.contains e then
      let mkU (thm : Name) := some (mkApp (mkConst thm) e.appArg!)
      let pf? : Option Expr :=
        if e.isAppOfArity ``BitVec.toNat 2 then
          some (mkApp2 (mkConst ``BitVec.isLt) (e.getArg! 0) (e.getArg! 1))
        else if e.isAppOfArity ``UInt8.toNat 1 then mkU ``UInt8.toNat_lt
        else if e.isAppOfArity ``UInt16.toNat 1 then mkU ``UInt16.toNat_lt
        else if e.isAppOfArity ``UInt32.toNat 1 then mkU ``UInt32.toNat_lt
        else if e.isAppOfArity ``UInt64.toNat 1 then mkU ``UInt64.toNat_lt
        else (natXorArgs? e).bind fun (a, b) =>
          if evalConstNat? b == some 1 then
            some (mkApp (mkConst ``LeanQbe.T.FC.Wnf.nat_xor_one_cases) a)
          else none
      if let some pf := pf? then seenRef.set (seen.insert e); extraRef.modify (pf :: ·)
  match e with
  | .app f a =>
    visitOmegaExpr seenRef extraRef visitRef f; visitOmegaExpr seenRef extraRef visitRef a
  | .lam _ d b _ | .forallE _ d b _ =>
    visitOmegaExpr seenRef extraRef visitRef d; visitOmegaExpr seenRef extraRef visitRef b
  | .letE _ t v b _ =>
    visitOmegaExpr seenRef extraRef visitRef t
    visitOmegaExpr seenRef extraRef visitRef v; visitOmegaExpr seenRef extraRef visitRef b
  | .proj _ _ b | .mdata _ b => visitOmegaExpr seenRef extraRef visitRef b
  | _ => pure ()

private def collectOmegaBoundFacts (propTypes : Array Expr) : MetaM (List Expr) := do
  let seenRef ← IO.mkRef ({} : ExprSet); let extraRef ← IO.mkRef ([] : List Expr)
  let visitRef ← IO.mkRef ({} : ExprSet)
  for ty in propTypes do if exprHasWordTerm ty then visitOmegaExpr seenRef extraRef visitRef ty
  extraRef.get

/-- Close `mvarId` via Tier-1 fast-path, then FVar-relevance-filtered `Omega.omega`, with
full non-spatial `boundFacts ++ facts` fallback. -/
public def runOmegaWithBounds (mvarId : MVarId) : MetaM Unit := do
  if ← tryCloseGoalTier1 mvarId then return
  let (origLCtx, origTarget, initArr) ← mvarId.withContext do
    let lctx ← getLCtx; let tgt ← instantiateMVars (← mvarId.getType)
    pure (lctx, tgt, ← collectExprDataFVars lctx tgt)
  let some g ← mvarId.falseOrByContra | return
  g.withContext do
    let lctx ← getLCtx
    let mut allFacts : List Expr := []; let mut allPropTypes : Array Expr := #[origTarget]
    let mut goalFacts : Array (Expr × Expr) := #[]
    let mut candHyps : Array (Array FVarId × (Expr × Expr)) := #[]
    let mut relSeed : FVarIdSet := initArr.foldl (·.insert ·) {}
    for d in lctx do
      if d.isImplementationDetail || d.isAuxDecl then continue
      let ty ← instantiateMVars d.type
      if !(← isProp ty) then continue
      let isGoalHyp := !origLCtx.contains d.fvarId
      if !isGoalHyp then
        let fn := ty.getAppFn
        let maybeSpatial := ty.isApp && !fn.isConstOf ``LT.lt && !fn.isConstOf ``LE.le &&
          !fn.isConstOf ``GT.gt && !fn.isConstOf ``GE.ge && !fn.isConstOf ``Ne && !fn.isConstOf ``Eq
        if maybeSpatial && (← FC.isSpatialHyp ty) then continue
      allFacts := d.toExpr :: allFacts; allPropTypes := allPropTypes.push ty
      if isGoalHyp then
        let fvs ← collectExprDataFVars lctx ty
        relSeed := fvs.foldl (·.insert ·) relSeed; goalFacts := goalFacts.push (d.toExpr, ty)
      else if !(← isWpOrJoinHyp ty) && (← isOmegaRelProp ty) then
        let fvs ← collectExprDataFVars lctx ty
        if fvs.isEmpty then goalFacts := goalFacts.push (d.toExpr, ty)
        else candHyps := candHyps.push (fvs, (d.toExpr, ty))
    if !relSeed.isEmpty then
      let (relPicked, _) := closeRelFVars relSeed candHyps
      if goalFacts.size + relPicked.size < allFacts.length then
        let mut relFacts : List Expr := []; let mut relPropTypes : Array Expr := #[origTarget]
        for (e, ty) in goalFacts ++ relPicked do
          relFacts := e :: relFacts; relPropTypes := relPropTypes.push ty
        let saved ← saveState
        try
          Elab.Tactic.Omega.omega ((← collectOmegaBoundFacts relPropTypes) ++ relFacts) g; return
        catch _ => saved.restore
    Elab.Tactic.Omega.omega ((← collectOmegaBoundFacts allPropTypes) ++ allFacts) g

private def runRawOmegaMeta (mvarId : MVarId) : MetaM Unit := do
  if ← withReducibleAndInstances mvarId.assumptionCore then return
  recordExtraModUse (isMeta := false) `Init.Omega
  let some g ← mvarId.falseOrByContra | return
  g.withContext do
    let type ← g.getType; let g' ← mkFreshExprSyntheticOpaqueMVar type
    Elab.Tactic.Omega.omega (← getLocalHyps).toList g'.mvarId!
    g.assign (← mkAuxTheorem type (← instantiateMVars g') (zetaDelta := true))

private def tryCloseOmegaMeta (mvarId : MVarId) : MetaM (Option Exception) := do
  let saved ← Meta.saveState
  try
    runOmegaWithBounds mvarId
    unless ← mvarId.isAssigned do runRawOmegaMeta mvarId
    return none
  catch firstErr =>
    saved.restore
    try runRawOmegaMeta mvarId; return none
    catch _ => saved.restore; return some firstErr

private def tryCloseWithPureHyps (tables : WnfTheoremTables) (mvarId1 : MVarId)
    (t2 : MVarId → Expr → Sym.SymM (Option Expr)) (firstErr : Exception) :
    Meta.Grind.GrindM (Option (MVarId × Exception)) := do
  let assertAndTry (hyps : Array Hypothesis) : MetaM (Option (MVarId × Exception)) := do
    if hyps.isEmpty then return some (mvarId1, firstErr)
    let (_, m2) ← mvarId1.assertHypotheses hyps
    return (← tryCloseOmegaMeta m2).map (m2, ·)
  let (relHyps, mkAll?) ← mkWnfPureHypStages tables mvarId1 t2
  let some mkAll := mkAll? | return ← assertAndTry relHyps
  if !relHyps.isEmpty then
    let savedRel ← Meta.saveState
    let (_, mRel) ← mvarId1.assertHypotheses relHyps
    if (← tryCloseOmegaMeta mRel).isNone then return none
    savedRel.restore
  let some allHyps ← mkAll | return ← assertAndTry relHyps
  assertAndTry allHyps

private def runGrindWnfCore (strict atomEqs : Bool) (loc : Location) : GrindTacticM Unit := do
  let goal ← Elab.Tactic.Grind.liftGrindM (← Elab.Tactic.Grind.getMainGoal).internalizeAll
  let mvarId' ← Elab.Tactic.Grind.liftGrindM do
    wnfAtLocationSym goal.mvarId loc strict (← mkGrindTier2Factory (some goal)) atomEqs
  let hypsTouched := match loc with | .targets hyps _ => !hyps.isEmpty | .wildcard => true
  let goal' ← if mvarId' == goal.mvarId then pure goal
    else if hypsTouched then
      Elab.Tactic.Grind.liftGrindM do (← Meta.Grind.mkGoal mvarId').internalizeAll
    else pure { goal with mvarId := mvarId' }
  Elab.Tactic.Grind.replaceMainGoal [goal']

@[tactic tacWnfNorm] public def evalTacWnfNorm : Tactic := fun stx => runTacWnf false true stx[1]

@[tactic tacWnfOmega] public def evalTacWnfOmega : Tactic := fun stx => do
  let mvarId ← getMainGoal
  let mkParams := Meta.Grind.mkDefaultParams (wnfGrindConfig {})
  if !stx[1].isNone then
    let loc := expandOptLocation stx[1]
    let mvarId' ← Meta.Grind.GrindM.run (params := ← mkParams) do
      wnfAtLocationSym mvarId loc false (← mkGrindTier2Factory none) true
    if let some err ← tryCloseOmegaMeta mvarId' then replaceMainGoal [mvarId']; throw err
    replaceMainGoal []; return
  let needsNorm := exprNeedsWnfNorm (← instantiateMVars (← mvarId.getType))
  let mut preErr? : Option Exception := none
  if !needsNorm then
    match ← tryCloseOmegaMeta mvarId with
    | none => replaceMainGoal []; return
    | some err => preErr? := some err
  let fail? ← Meta.Grind.GrindM.run (params := ← mkParams) do
    let tables ← mkWnfTheoremTables true true; let t2 ← mkGrindTier2Factory none
    if let some firstErr := preErr? then
      return ← tryCloseWithPureHyps tables mvarId t2 firstErr
    let mvarId1 ← wnfAtLocationSymWithTables tables mvarId (.targets #[] true) false t2 true
    if let some firstErr ← tryCloseOmegaMeta mvarId1 then
      return ← tryCloseWithPureHyps tables mvarId1 t2 firstErr
    return none
  if let some (gFail, err) := fail? then replaceMainGoal [gFail]; throw err
  replaceMainGoal []

@[grind_tactic grindWnf] public def evalGrindWnf : GrindTactic := fun stx =>
  runGrindWnfCore (parseStrictFlag stx[1]) false (expandOptLocation stx[2])

@[grind_tactic grindWnfNorm] public def evalGrindWnfNorm : GrindTactic := fun stx =>
  runGrindWnfCore false true (expandOptLocation stx[1])

@[grind_tactic grindWnfOmega] public def evalGrindWnfOmega : GrindTactic := fun stx => do
  let liftG {α : Type} := @Elab.Tactic.Grind.liftGrindM α
  let goal ← Elab.Tactic.Grind.getMainGoal
  if stx[1].isNone && !exprNeedsWnfNorm (← instantiateMVars (← goal.mvarId.getType)) then
    if ← liftG (tryCloseGoalTier1 goal.mvarId) then Elab.Tactic.Grind.replaceMainGoal []; return
  let goal ← liftG goal.internalizeAll; let tables ← liftG (mkWnfTheoremTables true true)
  let runAt (g : Meta.Grind.Goal) (loc : Location) : GrindTacticM MVarId := liftG do
    wnfAtLocationSymWithTables tables g.mvarId loc false (← mkGrindTier2Factory (some g)) true
  let closeOmega (mid : MVarId) : GrindTacticM Unit := do
    liftG (runOmegaWithBounds mid); Elab.Tactic.Grind.replaceMainGoal []
  let solveGrind (g : Meta.Grind.Goal) : GrindTacticM Bool := do
    if (← liftG (Meta.Grind.solve g)).isNone then
      Elab.Tactic.Grind.replaceMainGoal []; return true
    return false
  if !stx[1].isNone then
    let loc := expandOptLocation stx[1]; let mvarId' ← runAt goal loc
    try closeOmega mvarId'
    catch firstErr =>
      let saved ← saveState
      let g' ← liftG do
        if mvarId' == goal.mvarId then pure goal else
          let hypsTouched := match loc with | .targets hs _ => !hs.isEmpty | .wildcard => true
          if hypsTouched then (← Meta.Grind.mkGoal mvarId').internalizeAll
          else pure { goal with mvarId := mvarId' }
      unless ← solveGrind g' do restoreState saved; throw firstErr
    return
  let mvarId1 ← runAt goal (.targets #[] true)
  let g1 := { goal with mvarId := mvarId1 }; let saved ← saveState
  try closeOmega mvarId1
  catch firstErr =>
    restoreState saved
    let (relHyps, mkAll?) ← liftG do
      mkWnfPureHypStages tables mvarId1 (← mkGrindTier2Factory (some g1))
    let solveWithHyps (hyps : Array Hypothesis) : GrindTacticM Unit := do
      if hyps.isEmpty then
        unless ← solveGrind g1 do restoreState saved; throw firstErr
        return
      let m2 ← liftG do pure (← mvarId1.assertHypotheses hyps).2
      try closeOmega m2
      catch _ =>
        let g2 ← liftG do (← Meta.Grind.mkGoal m2).internalizeAll
        unless ← solveGrind g2 do restoreState saved; throw firstErr
    let some mkAll := mkAll? | return ← solveWithHyps relHyps
    if !relHyps.isEmpty then
      let savedRel ← saveState
      let mRel ← liftG do pure (← mvarId1.assertHypotheses relHyps).2
      try closeOmega mRel; return catch _ => restoreState savedRel
    solveWithHyps ((← liftG mkAll).getD relHyps)

end FC.Wnf

end
