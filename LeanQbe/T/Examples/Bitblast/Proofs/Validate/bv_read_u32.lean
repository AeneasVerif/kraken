/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Validate.bv_read_u32
public import LeanQbe.T.Examples.Bitblast.Src.Validate
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Bvp1
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `bv_read_u32` (`Proofs.Validate.bv_read_u32`)

Proves `bv_read_u32_wp` (`Γ`-parametric `Func.wp` soundness for `bv_read_u32`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Bitblast.Proofs.Validate

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofKit
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Validate
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Src.Validate
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg

private theorem nat_testBit_eq_mod2 (n i : Nat) : n.testBit i = ((n / 2 ^ i) % 2 != 0) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]

private theorem nat_or_shiftLeft (x y k : Nat) (hx : x < 2 ^ k) :
    x ||| (y <<< k) = x + y * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : i < k
  · have hge : ¬ (k ≤ i) := by omega
    simp only [hge, decide_false, Bool.false_and, Bool.or_false]
    have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    have hmul : y * 2 ^ k = y * 2 ^ (k - i) * 2 ^ i := by rw [hpow]; ac_rfl
    have hx1 : (x + y * 2 ^ k) / 2 ^ i = x / 2 ^ i + y * 2 ^ (k - i) := by
      rw [hmul]; exact Nat.add_mul_div_right x (y * 2 ^ (k - i)) (Nat.pow_pos (by decide))
    have hk_sub : k - i = (k - i - 1) + 1 := by omega
    have hdiv2 : (x / 2 ^ i + y * 2 ^ (k - i)) % 2 = (x / 2 ^ i) % 2 := by
      rw [hk_sub, Nat.pow_succ, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]
    rw [nat_testBit_eq_mod2, nat_testBit_eq_mod2, hx1, hdiv2]
  · have hge : k ≤ i := by omega
    have hx_div : x / 2 ^ i = 0 :=
      Nat.div_eq_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hge))
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' hge]
    have htot_div : (x + y * 2 ^ k) / 2 ^ i = y / 2 ^ (i - k) := by
      rw [hpow, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right x y (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hx, Nat.zero_add]
    simp only [hge, decide_true, Bool.true_and]
    rw [nat_testBit_eq_mod2 x i, hx_div]
    simp only [Nat.zero_mod, bne_self_eq_false, Bool.false_or]
    rw [nat_testBit_eq_mod2, nat_testBit_eq_mod2, htot_div]

private theorem u32OfBytesLE_bv32 (b0 b1 b2 b3 : UInt8) :
    (BitVec.ofNat 8 b0.toNat).setWidth 32 |||
      ((BitVec.ofNat 8 b1.toNat).setWidth 32 <<< (8 : Nat)) |||
      ((BitVec.ofNat 8 b2.toNat).setWidth 32 <<< (16 : Nat)) |||
      ((BitVec.ofNat 8 b3.toNat).setWidth 32 <<< (24 : Nat)) =
      BitVec.ofNat 32 (u32OfBytesLE b0 b1 b2 b3) := by
  have hb0 := b0.toNat_lt
  have hb1 := b1.toNat_lt
  have hb2 := b2.toNat_lt
  have hb3 := b3.toNat_lt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : b0.toNat < 2 ^ 8),
    Nat.mod_eq_of_lt (by omega : b1.toNat < 2 ^ 8),
    Nat.mod_eq_of_lt (by omega : b2.toNat < 2 ^ 8),
    Nat.mod_eq_of_lt (by omega : b3.toNat < 2 ^ 8),
    Nat.mod_eq_of_lt (by omega : b0.toNat < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : b1.toNat < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : b2.toNat < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : b3.toNat < 2 ^ 32)]
  have hm1 : b1.toNat <<< 8 < 2 ^ 32 := by rw [Nat.shiftLeft_eq]; omega
  have hm2 : b2.toNat <<< 16 < 2 ^ 32 := by rw [Nat.shiftLeft_eq]; omega
  have hm3 : b3.toNat <<< 24 < 2 ^ 32 := by rw [Nat.shiftLeft_eq]; omega
  rw [Nat.mod_eq_of_lt hm1, Nat.mod_eq_of_lt hm2, Nat.mod_eq_of_lt hm3]
  have step1 : b0.toNat ||| (b1.toNat <<< 8) = b0.toNat + b1.toNat * 2 ^ 8 :=
    nat_or_shiftLeft b0.toNat b1.toNat 8 (by omega)
  have step2 : (b0.toNat + b1.toNat * 2 ^ 8) ||| (b2.toNat <<< 16) =
      b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 :=
    nat_or_shiftLeft _ b2.toNat 16 (by omega)
  have step3 : (b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16) ||| (b3.toNat <<< 24) =
      b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 + b3.toNat * 2 ^ 24 :=
    nat_or_shiftLeft _ b3.toNat 24 (by omega)
  rw [step1, step2, step3]
  unfold u32OfBytesLE
  omega

private theorem u32At_eq_of_lt (bs : List UInt8) (idx : Nat)
    (h : 4 * (idx + 1) ≤ bs.length) :
    u32At bs idx =
      u32OfBytesLE (bs[4 * idx]'(by omega)) (bs[4 * idx + 1]'(by omega))
        (bs[4 * idx + 2]'(by omega)) (bs[4 * idx + 3]'(by omega)) := by
  unfold u32At
  simp only [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega : 4 * idx < bs.length),
    List.getElem?_eq_getElem (by omega : 4 * idx + 1 < bs.length),
    List.getElem?_eq_getElem (by omega : 4 * idx + 2 < bs.length),
    List.getElem?_eq_getElem (by omega : 4 * idx + 3 < bs.length),
    Option.getD_some]

private theorem bv8_ofInt_ofBytes_take1_drop {bs : List UInt8} {k : Nat} (hk : k < bs.length) :
    BitVec.ofInt 8 (Int.ofBytes (List.take 1 (List.drop k bs))) =
      BitVec.ofNat 8 (bs[k]'hk).toNat := by
  have hdrop : List.take 1 (List.drop k bs) = [bs[k]'hk] := by
    induction bs generalizing k with
    | nil => contradiction
    | cons a t ih =>
      cases k with
      | zero => simp
      | succ k' => exact ih (by simpa using hk)
  rw [hdrop]
  apply BitVec.eq_of_toNat_eq
  have hb := (bs[k]'hk).toNat_lt
  simp [Int.ofBytes]

/-- WP soundness proof for `bv_read_u32` against `bvReadU32Spec`. -/
public theorem bv_read_u32_wp (Γ : Env) :
    ∀ xs m Q X, bvReadU32Spec xs m Q X → Func.wp Γ bv_read_u32_body xs m Q X := by
  rintro ⟨progPtr, idx, ⟨⟩⟩ m Q X ⟨progBytes, R, hfit, hlen, hm, hQ⟩
  sym =>
    fsteps
    ftactic =>
      have hshl2 : (idx <<< 2).toNat = 4 * idx.toNat := by
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      have hres := u32OfBytesLE_bv32 (progBytes[4 * idx.toNat]'(by omega))
        (progBytes[4 * idx.toNat + 1]'(by omega)) (progBytes[4 * idx.toNat + 2]'(by omega))
        (progBytes[4 * idx.toNat + 3]'(by omega))
      rw [← u32At_eq_of_lt progBytes idx.toNat hlen] at hres
      dsimp +zetaDelta only
      rw [hshl2, bv8_ofInt_ofBytes_take1_drop (by omega), bv8_ofInt_ofBytes_take1_drop (by omega),
        bv8_ofInt_ofBytes_take1_drop (by omega), bv8_ofInt_ofBytes_take1_drop (by omega)]
      simp only [show (OfNat.ofNat 8 : Nat) = 8 from rfl,
        show (OfNat.ofNat 16 : Nat) = 16 from rfl,
        show (OfNat.ofNat 24 : Nat) = 24 from rfl]
      rw [hres]
      exact hQ

end LeanQbe.T.Examples.Bitblast.Proofs.Validate
