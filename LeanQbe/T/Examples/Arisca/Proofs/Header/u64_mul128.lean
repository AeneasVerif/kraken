/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Header.u64_mul128
public import LeanQbe.T.Examples.Arisca.Src.Header
import LeanQbe.T.Examples.Arisca.Proofs.Lib.TacticsPrelude

/-!
# WP Soundness Proof for `u64_mul128` (`Arisca.Proofs.Header.u64_mul128`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Arisca.Proofs.Header

open LeanQbe.T
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.FC.Ext
open scoped LeanQbe.T.C0Grind LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Src.Header

private theorem bv64_and_lo32 (x : BitVec 64) : (x &&& 0xFFFFFFFF#64).toNat = x.toNat % 2 ^ 32 := by
  rw [BitVec.toNat_and, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 32

private theorem bv64_ushr32 (x : BitVec 64) : (x >>> (32 : Nat)).toNat = x.toNat / 2 ^ 32 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem nat_or_shl32 (a c : Nat) (ha : a < 2 ^ 32) : a ||| (c <<< 32) = a + (c <<< 32) := by
  rw [Nat.shiftLeft_eq]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or]
  by_cases hi : i < 32
  · have hpow : 2 ^ 32 = (2 * 2 ^ (32 - i - 1)) * 2 ^ i := by
      have h1 : 2 * 2 ^ (32 - i - 1) = 2 ^ (32 - i) := by
        rw [← Nat.pow_succ', Nat.succ_eq_add_one, show 32 - i - 1 + 1 = 32 - i by omega]
      rw [h1, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hmul : c * 2 ^ 32 = (2 * (c * 2 ^ (32 - i - 1))) * 2 ^ i := by
      rw [hpow]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
    have hpowPos : 0 < 2 ^ i := Nat.pow_pos (by decide)
    have h0 : (c * 2 ^ 32).testBit i = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hmul, Nat.mul_div_left _ hpowPos,
        Nat.and_comm 1, Nat.and_one_is_mod, Nat.mul_mod_right]; decide
    have ha1 : (a + c * 2 ^ 32) / 2 ^ i % 2 = a / 2 ^ i % 2 := by
      rw [hmul, Nat.add_mul_div_right _ _ hpowPos, Nat.mul_comm 2, Nat.add_mul_mod_self_right]
    rw [h0, Bool.or_false]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod, ha1]
  · have hge : 32 ≤ i := by omega
    have hpow : 2 ^ i = 2 ^ 32 * 2 ^ (i - 32) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hge]
    have ha0 : a.testBit i = false := by
      have hlti : a < 2 ^ i := Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hge)
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlti]; decide
    have hc1 : (a + c * 2 ^ 32) / 2 ^ i = c / 2 ^ (i - 32) := by
      rw [hpow, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 32), Nat.div_eq_of_lt ha, Nat.zero_add]
    have hc2 : (c * 2 ^ 32) / 2 ^ i = c / 2 ^ (i - 32) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_div_left c (by decide : 0 < 2 ^ 32)]
    rw [ha0, Bool.false_or]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hc1, hc2]

private theorem or_shl32_eq (x y : BitVec 64) :
    ((x &&& 0xFFFFFFFF#64) ||| (y <<< (32 : Nat))).toNat =
      x.toNat % 2 ^ 32 + 2 ^ 32 * (y.toNat % 2 ^ 32) := by
  have hx := bv64_and_lo32 x
  have hy_sh : (y <<< (32 : Nat)).toNat = (y.toNat % 2 ^ 32) <<< 32 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    have hpow : (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := by decide
    rw [hpow, Nat.mul_comm y.toNat (2 ^ 32), Nat.mul_mod_mul_left, Nat.mul_comm (2 ^ 32)]
  have hlt : (x &&& 0xFFFFFFFF#64).toNat < 2 ^ 32 := hx ▸ Nat.mod_lt _ (by decide)
  rw [BitVec.toNat_or, hy_sh, nat_or_shl32 _ _ hlt, Nat.shiftLeft_eq, Nat.mul_comm _ (2 ^ 32), hx]

/-- WP soundness proof for `u64_mul128` against `u64Mul128Spec`. -/
public theorem u64_mul128_wp (Γ : Env) :
    ∀ xs m Q X, u64Mul128Spec xs m Q X → Func.wp Γ u64_mul128_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ m Q X hQ
  sym =>
    fsteps
    ftactic =>
      let a0 := a &&& 0xFFFFFFFF#64
      let a1 := a >>> (32 : Nat)
      let b0 := b &&& 0xFFFFFFFF#64
      let b1 := b >>> (32 : Nat)
      let p00 := a0 * b0
      let p01 := a0 * b1
      let p10 := a1 * b0
      let p11 := a1 * b1
      let mid := (p00 >>> (32 : Nat)) + (p01 &&& 0xFFFFFFFF#64) + (p10 &&& 0xFFFFFFFF#64)
      change ((p00 &&& 0xFFFFFFFF#64) ||| (mid <<< (32 : Nat))).toNat +
          2 ^ 64 *
            (p11 + (p01 >>> (32 : Nat)) + (p10 >>> (32 : Nat)) + (mid >>> (32 : Nat))).toNat =
        a.toNat * b.toNat
      have ha0 : a0.toNat = a.toNat % 2 ^ 32 := bv64_and_lo32 a
      have ha1 : a1.toNat = a.toNat / 2 ^ 32 := bv64_ushr32 a
      have hb0 : b0.toNat = b.toNat % 2 ^ 32 := bv64_and_lo32 b
      have hb1 : b1.toNat = b.toNat / 2 ^ 32 := bv64_ushr32 b
      have ha0lt : a0.toNat < 2 ^ 32 := ha0 ▸ Nat.mod_lt _ (by decide)
      have ha1lt : a1.toNat < 2 ^ 32 := by rw [ha1]; have := a.isLt; omega
      have hb0lt : b0.toNat < 2 ^ 32 := hb0 ▸ Nat.mod_lt _ (by decide)
      have hb1lt : b1.toNat < 2 ^ 32 := by rw [hb1]; have := b.isLt; omega
      have hp00 : p00.toNat = a0.toNat * b0.toNat := by
        rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (Nat.mul_lt_mul'' ha0lt hb0lt)]
      have hp01 : p01.toNat = a0.toNat * b1.toNat := by
        rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (Nat.mul_lt_mul'' ha0lt hb1lt)]
      have hp10 : p10.toNat = a1.toNat * b0.toNat := by
        rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (Nat.mul_lt_mul'' ha1lt hb0lt)]
      have hp11 : p11.toNat = a1.toNat * b1.toNat := by
        rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (Nat.mul_lt_mul'' ha1lt hb1lt)]
      have hmid : mid.toNat = p00.toNat / 2 ^ 32 + p01.toNat % 2 ^ 32 + p10.toNat % 2 ^ 32 := by
        have hlt : p00.toNat / 2 ^ 32 + p01.toNat % 2 ^ 32 + p10.toNat % 2 ^ 32 < 2 ^ 64 := by
          have : p00.toNat / 2 ^ 32 < 2 ^ 32 := by
            have := Nat.mul_lt_mul'' ha0lt hb0lt; rw [← hp00] at this; omega
          have := Nat.mod_lt p01.toNat (by decide : 0 < 2 ^ 32)
          have := Nat.mod_lt p10.toNat (by decide : 0 < 2 ^ 32)
          omega
        simp only [mid, BitVec.toNat_add, bv64_ushr32, bv64_and_lo32]
        rw [Nat.mod_eq_of_lt (by omega : p00.toNat / 2 ^ 32 + p01.toNat % 2 ^ 32 < 2 ^ 64),
          Nat.mod_eq_of_lt hlt]
      have hhi_lt :
          p11.toNat + p01.toNat / 2 ^ 32 + p10.toNat / 2 ^ 32 + mid.toNat / 2 ^ 32 < 2 ^ 64 := by
        have h11 : p11.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := by
          rw [hp11]; exact Nat.mul_le_mul (by omega) (by omega)
        have h00 : p00.toNat / 2 ^ 32 ≤ 2 ^ 32 - 2 := by
          have : p00.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := by
            rw [hp00]; exact Nat.mul_le_mul (by omega) (by omega)
          omega
        have h01 : p01.toNat / 2 ^ 32 ≤ 2 ^ 32 - 2 := by
          have : p01.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := by
            rw [hp01]; exact Nat.mul_le_mul (by omega) (by omega)
          omega
        have h10 : p10.toNat / 2 ^ 32 ≤ 2 ^ 32 - 2 := by
          have : p10.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := by
            rw [hp10]; exact Nat.mul_le_mul (by omega) (by omega)
          omega
        have hm : mid.toNat / 2 ^ 32 ≤ 2 := by
          have := Nat.mod_lt p01.toNat (by decide : 0 < 2 ^ 32)
          have := Nat.mod_lt p10.toNat (by decide : 0 < 2 ^ 32)
          rw [hmid]; omega
        omega
      have hlo : ((p00 &&& 0xFFFFFFFF#64) ||| (mid <<< (32 : Nat))).toNat =
          p00.toNat % 2 ^ 32 + 2 ^ 32 * (mid.toNat % 2 ^ 32) := or_shl32_eq p00 mid
      have hhi : (p11 + (p01 >>> (32 : Nat)) + (p10 >>> (32 : Nat)) + (mid >>> (32 : Nat))).toNat =
          p11.toNat + p01.toNat / 2 ^ 32 + p10.toNat / 2 ^ 32 + mid.toNat / 2 ^ 32 := by
        rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
          bv64_ushr32, bv64_ushr32, bv64_ushr32,
          Nat.mod_eq_of_lt (by omega : p11.toNat + p01.toNat / 2 ^ 32 < 2 ^ 64),
          Nat.mod_eq_of_lt
            (by omega : p11.toNat + p01.toNat / 2 ^ 32 + p10.toNat / 2 ^ 32 < 2 ^ 64),
          Nat.mod_eq_of_lt hhi_lt]
      have ha_eq : a.toNat = a0.toNat + 2 ^ 32 * a1.toNat := by rw [ha0, ha1]; omega
      have hb_eq : b.toNat = b0.toNat + 2 ^ 32 * b1.toNat := by rw [hb0, hb1]; omega
      rw [hlo, hhi]
      have hmid_split : mid.toNat = mid.toNat % 2 ^ 32 + 2 ^ 32 * (mid.toNat / 2 ^ 32) := by omega
      have hp00_split : p00.toNat = p00.toNat % 2 ^ 32 + 2 ^ 32 * (p00.toNat / 2 ^ 32) := by omega
      have hp01_split : p01.toNat = p01.toNat % 2 ^ 32 + 2 ^ 32 * (p01.toNat / 2 ^ 32) := by omega
      have hp10_split : p10.toNat = p10.toNat % 2 ^ 32 + 2 ^ 32 * (p10.toNat / 2 ^ 32) := by omega
      have hpow64 : (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := by decide
      rw [ha_eq, hb_eq]
      calc
        p00.toNat % 2 ^ 32 + 2 ^ 32 * (mid.toNat % 2 ^ 32) +
            2 ^ 64 * (p11.toNat + p01.toNat / 2 ^ 32 + p10.toNat / 2 ^ 32 + mid.toNat / 2 ^ 32)
          = p00.toNat % 2 ^ 32 + 2 ^ 32 * (mid.toNat % 2 ^ 32 + 2 ^ 32 * (mid.toNat / 2 ^ 32)) +
            2 ^ 64 * (p11.toNat + p01.toNat / 2 ^ 32 + p10.toNat / 2 ^ 32) := by
            rw [hpow64]; simp only [Nat.mul_add, Nat.mul_assoc]; ac_rfl
        _ = p00.toNat % 2 ^ 32 + 2 ^ 32 * mid.toNat +
            2 ^ 64 * (p11.toNat + p01.toNat / 2 ^ 32 + p10.toNat / 2 ^ 32) := by
            rw [← hmid_split]
        _ = (p00.toNat % 2 ^ 32 + 2 ^ 32 * (p00.toNat / 2 ^ 32)) +
            2 ^ 32 * ((p01.toNat % 2 ^ 32 + 2 ^ 32 * (p01.toNat / 2 ^ 32)) +
              (p10.toNat % 2 ^ 32 + 2 ^ 32 * (p10.toNat / 2 ^ 32))) +
            2 ^ 64 * p11.toNat := by
            rw [hmid, hpow64]; simp only [Nat.mul_add, Nat.mul_assoc]; ac_rfl
        _ = p00.toNat + 2 ^ 32 * (p01.toNat + p10.toNat) + 2 ^ 64 * p11.toNat := by
            rw [← hp00_split, ← hp01_split, ← hp10_split]
        _ = (a0.toNat + 2 ^ 32 * a1.toNat) * (b0.toNat + 2 ^ 32 * b1.toNat) := by
            rw [hp00, hp01, hp10, hp11, hpow64]
            simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]; ac_rfl

end LeanQbe.T.Examples.Arisca.Proofs.Header
