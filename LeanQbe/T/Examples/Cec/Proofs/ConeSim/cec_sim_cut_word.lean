/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ConeSim.cec_sim_cut_word
public import LeanQbe.T.Examples.Cec.Src.ConeSim
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `cec_sim_cut_word` (`Cec.Proofs.ConeSim.cec_sim_cut_word`)

Proves `cec_sim_cut_word_wp` against `cecSimCutWordSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Proofs.ConeSim

open LeanQbe.T
open LeanQbe.T.ProofKit
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.ConeSim
open LeanQbe.T.Examples.Cec.Src.ConeSim

private theorem word0_lsb (b : Fin 64) :
    (0xAAAAAAAAAAAAAAAA#64 : BitVec 64).getLsbD b.1 = (((b.1 >>> 0) % 2) == 1) := by
  revert b; decide

private theorem word1_lsb (b : Fin 64) :
    (0xCCCCCCCCCCCCCCCC#64 : BitVec 64).getLsbD b.1 = (((b.1 >>> 1) % 2) == 1) := by
  revert b; decide

private theorem word2_lsb (b : Fin 64) :
    (0xF0F0F0F0F0F0F0F0#64 : BitVec 64).getLsbD b.1 = (((b.1 >>> 2) % 2) == 1) := by
  revert b; decide

private theorem word3_lsb (b : Fin 64) :
    (0xFF00FF00FF00FF00#64 : BitVec 64).getLsbD b.1 = (((b.1 >>> 3) % 2) == 1) := by
  revert b; decide

private theorem word4_lsb (b : Fin 64) :
    (0xFFFF0000FFFF0000#64 : BitVec 64).getLsbD b.1 = (((b.1 >>> 4) % 2) == 1) := by
  revert b; decide

private theorem word5_lsb (b : Fin 64) :
    (0xFFFFFFFF00000000#64 : BitVec 64).getLsbD b.1 = (((b.1 >>> 5) % 2) == 1) := by
  revert b; decide

private theorem shift_add_64_mod2 {c j b : Nat} (hj : 6 ≤ j) (hb : b < 64) :
    ((c * 64 + b) >>> j) % 2 = ((c >>> (j - 6)) % 2) := by
  have hj6 : j = 6 + (j - 6) := by omega
  conv => lhs; rw [hj6]
  rw [Nat.shiftRight_add,
    show (c * 64 + b) >>> 6 = (c * 64 + b) / 64 from by
      rw [Nat.shiftRight_eq_div_pow, show 2 ^ 6 = 64 by decide],
    Nat.add_comm (c * 64) b, Nat.add_mul_div_right _ _ (by decide),
    Nat.div_eq_of_lt hb, Nat.zero_add]

private theorem shift_lt6_add_64_mod2 {c j b : Nat} (hj : j < 6) :
    ((c * 64 + b) >>> j) % 2 = ((b >>> j) % 2) := by
  have hpow : 2 ^ j ∣ 64 := Nat.pow_dvd_pow 2 (by omega : j ≤ 6)
  rcases hpow with ⟨q, hq⟩
  have hqe : q % 2 = 0 := by
    have hpow1 : 2 ^ (j + 1) ∣ 64 := Nat.pow_dvd_pow 2 (by omega : j + 1 ≤ 6)
    rcases hpow1 with ⟨r, hr⟩
    have : 2 ^ j * q = 2 ^ j * (2 * r) := by
      rw [← hq, hr, Nat.pow_succ, Nat.mul_assoc]
    have hqr : q = 2 * r := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) this
    omega
  obtain ⟨t, ht⟩ : ∃ t, q = 2 * t := ⟨q / 2, by omega⟩
  rw [Nat.shiftRight_eq_div_pow, hq, ht, Nat.mul_comm c (2 ^ j * (2 * t)), Nat.mul_assoc,
    Nat.mul_add_div (Nat.pow_pos (by decide)), Nat.shiftRight_eq_div_pow, Nat.mul_assoc]
  omega

/-- WP soundness proof for `cec_sim_cut_word` against `cecSimCutWordSpec`. -/
public theorem cec_sim_cut_word_wp (Γ : Env) :
    ∀ xs m Q X, cecSimCutWordSpec xs m Q X →
      Func.wp Γ cec_sim_cut_word_body xs m Q X := by
  rintro ⟨j, chunk, ⟨⟩⟩ m Q X ⟨hj_lt, hQ⟩
  unfold cecSimMaxCutNat at hj_lt
  unfold Func.wp cec_sim_cut_word_body
  sym =>
    fsteps
    · tactic =>
        intro b hb
        change (0xAAAAAAAAAAAAAAAA#64 : BitVec 64).getLsbD b = _
        rw [word0_lsb ⟨b, hb⟩, show j.toNat = 0 by bv_omega, shift_lt6_add_64_mod2 (by omega)]
    · tactic =>
        intro b hb
        change (0xCCCCCCCCCCCCCCCC#64 : BitVec 64).getLsbD b = _
        rw [word1_lsb ⟨b, hb⟩, show j.toNat = 1 by bv_omega, shift_lt6_add_64_mod2 (by omega)]
    · tactic =>
        intro b hb
        change (0xF0F0F0F0F0F0F0F0#64 : BitVec 64).getLsbD b = _
        rw [word2_lsb ⟨b, hb⟩, show j.toNat = 2 by bv_omega, shift_lt6_add_64_mod2 (by omega)]
    · tactic =>
        intro b hb
        change (0xFF00FF00FF00FF00#64 : BitVec 64).getLsbD b = _
        rw [word3_lsb ⟨b, hb⟩, show j.toNat = 3 by bv_omega, shift_lt6_add_64_mod2 (by omega)]
    · tactic =>
        intro b hb
        change (0xFFFF0000FFFF0000#64 : BitVec 64).getLsbD b = _
        rw [word4_lsb ⟨b, hb⟩, show j.toNat = 4 by bv_omega, shift_lt6_add_64_mod2 (by omega)]
    · tactic =>
        intro b hb
        change (0xFFFFFFFF00000000#64 : BitVec 64).getLsbD b = _
        rw [word5_lsb ⟨b, hb⟩, show j.toNat = 5 by bv_omega, shift_lt6_add_64_mod2 (by omega)]
    · tactic =>
        have hj6 : 6 ≤ j.toNat := by bv_omega
        have hmod : (2 ^ 32 - BitVec.toNat (6#32 : BitVec 32) + j.toNat) % 2 ^ 32 % 32 =
            j.toNat - 6 := by
          rw [show (6#32 : BitVec 32).toNat = 6 from rfl]; omega
        have hc0 : ¬ ((chunk >>> (j.toNat - 6)) &&& 1#32) = 0#32 := by
          have hc' := ‹¬ chunk >>> ((2 ^ 32 - BitVec.toNat (6#32 : BitVec 32) + j.toNat) %
            2 ^ 32 % 32) &&& 1 = 0›
          rwa [hmod] at hc'
        intro b hb
        change (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).getLsbD b = _
        have hff : (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).getLsbD b = true := by
          have : ∀ k : Fin 64, (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).getLsbD k.1 = true := by
            decide
          exact this ⟨b, hb⟩
        have hsh : ((chunk >>> (j.toNat - 6)) &&& 1#32).toNat =
            (chunk.toNat >>> (j.toNat - 6)) % 2 := by
          rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl,
            Nat.and_one_is_mod, BitVec.toNat_ushiftRight]
        have hnz : ((chunk >>> (j.toNat - 6)) &&& 1#32).toNat ≠ 0 :=
          fun hz => hc0 (BitVec.eq_of_toNat_eq hz)
        have hbit : ((chunk.toNat >>> (j.toNat - 6)) % 2) = 1 := by omega
        rw [hff, shift_add_64_mod2 hj6 hb, hbit]
        rfl
    · tactic =>
        have hj6 : 6 ≤ j.toNat := by bv_omega
        have hmod : (2 ^ 32 - BitVec.toNat (6#32 : BitVec 32) + j.toNat) % 2 ^ 32 % 32 =
            j.toNat - 6 := by
          rw [show (6#32 : BitVec 32).toNat = 6 from rfl]; omega
        have hc0 : ((chunk >>> (j.toNat - 6)) &&& 1#32) = 0#32 := by
          have hc' := ‹chunk >>> ((2 ^ 32 - BitVec.toNat (6#32 : BitVec 32) + j.toNat) %
            2 ^ 32 % 32) &&& 1 = 0›
          rwa [hmod] at hc'
        intro b hb
        change (0#64 : BitVec 64).getLsbD b = _
        have hsh : ((chunk >>> (j.toNat - 6)) &&& 1#32).toNat =
            (chunk.toNat >>> (j.toNat - 6)) % 2 := by
          rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl,
            Nat.and_one_is_mod, BitVec.toNat_ushiftRight]
        have hz : ((chunk >>> (j.toNat - 6)) &&& 1#32).toNat = 0 := congrArg BitVec.toNat hc0
        have hbit : ((chunk.toNat >>> (j.toNat - 6)) % 2) = 0 := by omega
        rw [BitVec.getLsbD_zero, shift_add_64_mod2 hj6 hb, hbit]
        rfl

end LeanQbe.T.Examples.Cec.Proofs.ConeSim
