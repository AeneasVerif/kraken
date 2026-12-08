/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.BitVec
public meta import Lean.Meta.Tactic.Simp.RegisterCommand
public meta import Lean.Elab.Tactic

/-!
# Lightweight Arch-Neutral Bit-Level `BitVec` Extensionality Tactic (`BvBitTactics`)

Pure `BitVec` `*Tactics` leaf (zero `Mem`, `C0`, or ISA imports; `<= std3`, zero `bv_decide`)
providing:
* `@[bv_bit_simp]`: extensible simp attribute so downstream ISA modules can register target
  bit-slicing helpers (such as `BitVec.take`, `BitVec.drop`, `BitVec.replaceLow`).
* `bv_bit_grind` / `bv_bit_grind [extra, ...]`: reduces `BitVec` equalities via
  `BitVec.eq_of_getLsbD_eq`, normalizes `getLsbD` across `setWidth`, `zeroExtend`, `truncate`,
  `signExtend`, `extractLsb'`, `extractLsb`, `append`, `cast`, `shiftLeft`, `ushiftRight`,
  `sshiftRight`, `&&&`, `|||`, `^^^`, `~~~`, `0#w`, `allOnes`, `ofBool`, `msb`, power-of-2
  literals, and `@[bv_bit_simp]` rules, then closes boolean/index arithmetic via `grind`
  (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T

public section

register_simp_attr bv_bit_simp

theorem bv_getLsbD_ofNat_two_pow {w k i : Nat} :
    (BitVec.ofNat w (2 ^ k)).getLsbD i = (decide (i < w) && decide (i = k)) := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
  by_cases h : k = i
  · subst h; simp
  · have hne : i ≠ k := fun e => h e.symm
    simp [h, hne]

theorem bv_getLsbD_ofNat_two_pow_sub_one {w k i : Nat} :
    (BitVec.ofNat w (2 ^ k - 1)).getLsbD i = (decide (i < w) && decide (i < k)) := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]

theorem nat_or_shl (x y k : Nat) (hx : x < 2 ^ k) :
    x ||| (y <<< k) = x + y * 2 ^ k := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : i < k
  · have hge : ¬ (k ≤ i) := by omega
    simp only [hge, decide_false, Bool.false_and, Bool.or_false]
    have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    have hmul : y * 2 ^ k = y * 2 ^ (k - i) * 2 ^ i := by rw [hpow]; ac_rfl
    have hx1 : (x + y * 2 ^ k) / 2 ^ i = x / 2 ^ i + y * 2 ^ (k - i) := by
      rw [hmul]; exact Nat.add_mul_div_right x (y * 2 ^ (k - i)) (Nat.two_pow_pos i)
    have hk_sub : k - i = (k - i - 1) + 1 := by omega
    have hdiv2 : (x / 2 ^ i + y * 2 ^ (k - i)) % 2 = (x / 2 ^ i) % 2 := by
      rw [hk_sub, Nat.pow_succ, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod,
      hx1, hdiv2]
  · have hge : k ≤ i := by omega
    have hx_div : x / 2 ^ i = 0 :=
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hge))
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' hge]
    have htot_div : (x + y * 2 ^ k) / 2 ^ i = y / 2 ^ (i - k) := by
      rw [hpow, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right x y (Nat.two_pow_pos k), Nat.div_eq_of_lt hx, Nat.zero_add]
    simp only [hge, decide_true, Bool.true_and, Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.and_comm 1, Nat.and_one_is_mod, hx_div, Nat.zero_mod, bne_self_eq_false, Bool.false_or,
      htot_div]

theorem bv_cast_getLsbD {a b : Nat} (h : a = b) (v : BitVec b) (j : Nat) :
    (h ▸ v).getLsbD j = v.getLsbD j := by
  subst h; rfl

theorem bv_getLsbD_ofNat_toNat {w w' : Nat} (v : BitVec w) (j : Nat) :
    (BitVec.ofNat w' v.toNat).getLsbD j = (decide (j < w') && v.getLsbD j) := by
  rw [BitVec.getLsbD_ofNat, BitVec.testBit_toNat]

macro "bv_bit_norm" : tactic =>
  `(tactic| simp only [
    bv_bit_simp,
    BitVec.zeroExtend_eq_setWidth,
    BitVec.truncate_eq_setWidth,
    LeanQbe.T.BvHom.extractLsb'_zero_eq_setWidth,
    BitVec.getLsbD_zero,
    BitVec.getLsbD_allOnes,
    BitVec.getLsbD_ofBool,
    BitVec.getLsbD_and,
    BitVec.getLsbD_or,
    BitVec.getLsbD_xor,
    BitVec.getLsbD_not,
    BitVec.getLsbD_setWidth,
    BitVec.getLsbD_signExtend,
    BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_extractLsb,
    BitVec.getLsbD_append,
    BitVec.getLsbD_cast,
    BitVec.getLsbD_rotateLeft,
    BitVec.getLsbD_rotateRight,
    BitVec.getLsbD_reverse,
    BitVec.getLsbD_replicate,
    BitVec.getLsbD_cons,
    BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_sshiftRight,
    BitVec.msb_eq_getLsbD_last,
    bv_cast_getLsbD,
    bv_getLsbD_ofNat_toNat,
    bv_getLsbD_ofNat_two_pow,
    bv_getLsbD_ofNat_two_pow_sub_one])

macro "bv_bit_grind" : tactic =>
  `(tactic| (
    (try (apply BitVec.eq_of_getLsbD_eq; intro _ _))
    (try bv_bit_norm)
    grind))

macro "bv_bit_grind" "[" extra: Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    (try (apply BitVec.eq_of_getLsbD_eq; intro _ _))
    (try simp only [
      bv_bit_simp,
      BitVec.zeroExtend_eq_setWidth,
      BitVec.truncate_eq_setWidth,
      LeanQbe.T.BvHom.extractLsb'_zero_eq_setWidth,
      BitVec.getLsbD_zero,
      BitVec.getLsbD_allOnes,
      BitVec.getLsbD_ofBool,
      BitVec.getLsbD_and,
      BitVec.getLsbD_or,
      BitVec.getLsbD_xor,
      BitVec.getLsbD_not,
      BitVec.getLsbD_setWidth,
      BitVec.getLsbD_signExtend,
      BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_extractLsb,
      BitVec.getLsbD_append,
      BitVec.getLsbD_cast,
      BitVec.getLsbD_rotateLeft,
      BitVec.getLsbD_rotateRight,
      BitVec.getLsbD_reverse,
      BitVec.getLsbD_replicate,
      BitVec.getLsbD_cons,
      BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_sshiftRight,
      BitVec.msb_eq_getLsbD_last,
      bv_cast_getLsbD,
      bv_getLsbD_ofNat_toNat,
      bv_getLsbD_ofNat_two_pow,
      bv_getLsbD_ofNat_two_pow_sub_one,
      $extra,*])
    grind))

end

end LeanQbe.T
