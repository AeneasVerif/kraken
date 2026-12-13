/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Header.ar_rd32
public import LeanQbe.T.Examples.Arisca.Src.Header
import LeanQbe.T.Examples.Arisca.Proofs.Lib.TacticsPrelude

/-!
# WP Soundness Proof for `ar_rd32` (`Arisca.Proofs.Header.ar_rd32`)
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

private theorem u32LE_bv32 (b0 b1 b2 b3 : UInt8) :
    b0.toBitVec.setWidth 32 |||
      (b1.toBitVec.setWidth 32 <<< (8 : Nat)) |||
      (b2.toBitVec.setWidth 32 <<< (16 : Nat)) |||
      (b3.toBitVec.setWidth 32 <<< (24 : Nat)) =
      BitVec.ofNat 32 (u32LE b0 b1 b2 b3) := by
  have hb0 := b0.toNat_lt; have hb1 := b1.toNat_lt
  have hb2 := b2.toNat_lt; have hb3 := b3.toNat_lt
  have hdisj : ∀ (x y k : Nat), x < 2 ^ k → x ||| (y <<< k) = x + y * 2 ^ k := by
    intro x y k hx
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hi : i < k
    · have hge : ¬ (k ≤ i) := by omega
      simp only [hge, decide_false, Bool.false_and, Bool.or_false]
      have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
      have hmul : y * 2 ^ k = y * 2 ^ (k - i) * 2 ^ i := by rw [hpow]; ac_rfl
      have hx1 : (x + y * 2 ^ k) / 2 ^ i = x / 2 ^ i + y * 2 ^ (k - i) := by
        rw [hmul]; exact Nat.add_mul_div_right x (y * 2 ^ (k - i)) (Nat.pow_pos (by decide))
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
          Nat.add_mul_div_right x y (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hx, Nat.zero_add]
      simp only [hge, decide_true, Bool.true_and, Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.and_comm 1, Nat.and_one_is_mod, hx_div, Nat.zero_mod, bne_self_eq_false,
        Bool.false_or, htot_div]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    UInt8.toNat_toBitVec,
    Nat.mod_eq_of_lt (by omega : b0.toNat < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : b1.toNat < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : b2.toNat < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : b3.toNat < 2 ^ 32)]
  rw [Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega : b1.toNat <<< 8 < 2 ^ 32),
      Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega : b2.toNat <<< 16 < 2 ^ 32),
      Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega : b3.toNat <<< 24 < 2 ^ 32)]
  rw [hdisj b0.toNat b1.toNat 8 (by omega),
      hdisj _ b2.toNat 16 (by omega),
      hdisj _ b3.toNat 24 (by omega)]
  unfold u32LE; omega

/-- WP soundness proof for `ar_rd32` against `arRd32Spec`. -/
public theorem ar_rd32_wp (Γ : Env) :
    ∀ xs m Q X, arRd32Spec xs m Q X → Func.wp Γ ar_rd32_body xs m Q X := by
  rintro ⟨p, ⟨⟩⟩ m Q X ⟨base, bs, off, R, rfl, hfit, hlen, hm, hQ⟩
  sym =>
    fsteps
    ftactic =>
      refine Eq.mpr ?_ hQ
      congr 2
      simp +zetaDelta only [FC.ofInt_ofBytes_take1_getD]
      exact u32LE_bv32 _ _ _ _

end LeanQbe.T.Examples.Arisca.Proofs.Header
