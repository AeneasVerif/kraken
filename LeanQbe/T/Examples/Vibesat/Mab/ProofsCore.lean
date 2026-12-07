/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Vibesat.Mab.Ref
public import LeanQbe.T.Examples.Vibesat.Mab.Src
public import LeanQbe.T.Examples.Vibesat.Mab.Spec
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# Core Pure-Arithmetic & UCB1 Selector WP Proofs (`Vibesat.Mab.ProofsCore`)

Verifies (`<= std3`, `0` sorry):
- `vibesat_mab_ilog2_wp`: exact floor `log2(x)` (`ilog2Ref`).
- `vibesat_mab_isqrt_wp`: exact floor `⌊√x⌋` (`isqrtRef`).
- `vibesat_mab_epoch_reward_wp`: exact Kissat-MAB epoch reward (`mabEpochRewardRef`).
- `vibesat_mab_ucb1_select_wp`: exact UCB1 arm selection (`ucb1SelectRef`).
-/

set_option autoImplicit false
set_option maxHeartbeats 200000
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Vibesat.Mab.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Vibesat.Mab.Ref
open LeanQbe.T.Examples.Vibesat.Mab.Src
open LeanQbe.T.Examples.Vibesat.Mab.Spec

/-! ## 1. Pure Arithmetic Helpers -/

private theorem bv64_ushr1_toNat (x : BitVec 64) : (x >>> (1#64)).toNat = x.toNat / 2 := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem bv64_ushr2_toNat (x : BitVec 64) : (x >>> (2#64)).toNat = x.toNat / 4 := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem pow2_mul_pow2 (k : Nat) : 2 ^ k * 2 ^ k = 4 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    have h2 : 4 ^ (k + 1) = 4 ^ k * 4 := Nat.pow_succ 4 k
    rw [h1, h2, ← ih]
    rw [Nat.mul_assoc (2 ^ k) 2, Nat.mul_left_comm 2 (2 ^ k) 2, ← Nat.mul_assoc (2 ^ k) (2 ^ k)]

private theorem mul_le_mul_of_pow (s k : Nat) (hk : k ≤ 31) (hsb : s + 2 * 2 ^ k ≤ 2 ^ 32) :
    2 * s * 2 ^ k + 4 ^ k < 2 ^ 64 := by
  have h1 : (s + 2 * 2 ^ k) * 2 ^ k ≤ 2 ^ 32 * 2 ^ k := Nat.mul_le_mul_right _ hsb
  have h2 : 2 ^ 32 * 2 ^ k ≤ 2 ^ 32 * 2 ^ 31 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk)
  have h3 : (s + 2 * 2 ^ k) * 2 ^ k = s * 2 ^ k + 2 * 4 ^ k := by
    rw [Nat.add_mul, Nat.mul_assoc, pow2_mul_pow2]
  have h4 : 2 ^ 32 * 2 ^ 31 = 2 ^ 63 := by decide
  have h5 : 2 * s * 2 ^ k = 2 * (s * 2 ^ k) := by rw [Nat.mul_assoc]
  have h6 : s * 2 ^ k + 2 * 4 ^ k ≤ 2 ^ 63 := by omega
  have h9 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
  omega

/-! ## 2. `vibesat_mab_ilog2` WP Proof -/

public theorem vibesat_mab_ilog2_wp (Γ : Env) :
    ∀ a m Q X, mabIlog2Spec a m Q X → Func.wp Γ vibesat_mab_ilog2_body a m Q X := by
  rintro ⟨x0, ⟨⟩⟩ m Q X hQ
  dsimp only [mabIlog2Spec] at hQ
  unfold Func.wp vibesat_mab_ilog2_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        apply wp_while_state_pure (id : Tup Val [i64, i64] → _)
          (fun st => st.1.toNat)
          (fun st => st.2.1.toNat + ilog2Ref st.1.toNat = ilog2Ref x0.toNat)
        · intro J hJ
          exact hJ (x0, 0#64, ()) (by simp)
        · intro J ⟨x, r, ⟨⟩⟩ hinv hrec
          dsimp only [id_eq, Blocks.get]
          sym =>
            fsteps_nogrp
            · ftactic =>
                change (x >>> (1#64)).toNat < x.toNat
                rw [bv64_ushr1_toNat]
                have hgt : 1 < x.toNat := by bv_omega
                omega
            · ftactic =>
                have hgt : 1 < x.toNat := by bv_omega
                have hstep := ilog2Ref_step hgt
                have hle63 : ilog2Ref x0.toNat ≤ 63 := ilog2Ref_le_63 x0.isLt
                have hsh : (x >>> (1#64)).toNat = x.toNat / 2 := bv64_ushr1_toNat x
                change (r + 1#64).toNat + ilog2Ref (x >>> (1#64)).toNat = ilog2Ref x0.toNat
                rw [hsh]
                bv_omega
            · ftactic =>
                have hle1 : x.toNat ≤ 1 := by bv_omega
                have hzx : ilog2Ref x.toNat = 0 := by
                  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
                  · rw [h0, ilog2Ref_zero]
                  · rw [h1, ilog2Ref_one]
                have hle63 : ilog2Ref x0.toNat ≤ 63 := ilog2Ref_le_63 x0.isLt
                have hr_eq : r.toNat = ilog2Ref x0.toNat := by
                  dsimp only at hinv; omega
                have heq : r = BitVec.ofNat 64 (ilog2Ref x0.toNat) := by
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hr_eq]
                simpa [heq] using hQ

/-! ## 3. `vibesat_mab_isqrt` WP Proof -/

private def IsqrtLoop2Inv (x0 : Nat) (x res bit : BitVec 64) : Prop :=
  (bit = 0#64 ∧ res.toNat * res.toNat ≤ x0 ∧ x0 < (res.toNat + 1) * (res.toNat + 1)) ∨
  (∃ s k : Nat, k ≤ 31 ∧ bit.toNat = 4 ^ k ∧ res.toNat = 2 * s * 2 ^ k ∧
    x0 = s * s + x.toNat ∧ x.toNat < 4 * s * 2 ^ k + 4 * 4 ^ k ∧ s + 2 * 2 ^ k ≤ 2 ^ 32)

private theorem isqrt_sq_succ (s b : Nat) :
    (s + b) * (s + b) = s * s + (2 * s * b + b * b) := by
  have h1 : (s + b) * (s + b) = s * s + s * b + (b * s + b * b) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
  have h2 : b * s = s * b := Nat.mul_comm b s
  have h3 : 2 * s * b = s * b + s * b := by
    rw [Nat.two_mul, Nat.add_mul]
  omega

private theorem isqrt_loop2_step_ge {x0 : Nat} {x res bit : BitVec 64}
    {s k : Nat} (hk : k ≤ 31) (hbit : bit.toNat = 4 ^ k) (hres : res.toNat = 2 * s * 2 ^ k)
    (hx0 : x0 = s * s + x.toNat) (hxlt : x.toNat < 4 * s * 2 ^ k + 4 * 4 ^ k)
    (hsb : s + 2 * 2 ^ k ≤ 2 ^ 32)
    (hge : (res + bit).toNat ≤ x.toNat) :
    IsqrtLoop2Inv x0 (x - (res + bit)) ((res >>> (1#64)) + bit) (bit >>> (2#64)) := by
  have h2k_sq : 2 ^ k * 2 ^ k = 4 ^ k := pow2_mul_pow2 k
  have hsum_lt := mul_le_mul_of_pow s k hk hsb
  have hcand_nat : (res + bit).toNat = 2 * s * 2 ^ k + 4 ^ k := by
    rw [BitVec.toNat_add, hres, hbit, Nat.mod_eq_of_lt hsum_lt]
  have hx'_nat : (x - (res + bit)).toNat = x.toNat - (2 * s * 2 ^ k + 4 ^ k) := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hge), hcand_nat]
  have hr1_nat : (res >>> (1#64)).toNat = s * 2 ^ k := by
    rw [bv64_ushr1_toNat, hres, Nat.mul_assoc, Nat.mul_div_right _ (by decide)]
  have hres'_nat : ((res >>> (1#64)) + bit).toNat = (s + 2 ^ k) * 2 ^ k := by
    have hlt2 : s * 2 ^ k + 4 ^ k < 2 ^ 64 := by
      have : 2 * s * 2 ^ k = 2 * (s * 2 ^ k) := by rw [Nat.mul_assoc]
      omega
    rw [BitVec.toNat_add, hr1_nat, hbit, Nat.mod_eq_of_lt hlt2, Nat.add_mul, h2k_sq]
  have hge_nat : 2 * s * 2 ^ k + 4 ^ k ≤ x.toNat := hcand_nat ▸ hge
  cases k with
  | zero =>
    left
    have hbit' : bit >>> (2#64) = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [bv64_ushr2_toNat, hbit]; decide
    have hsq1 : (s + 1) * (s + 1) = s * s + (2 * s + 1) := by
      simpa using isqrt_sq_succ s 1
    have hsq2 : (s + 2) * (s + 2) = s * s + (4 * s + 4) := by
      have := isqrt_sq_succ s 2
      have h2s2 : 2 * s * 2 = 4 * s := by omega
      omega
    refine ⟨hbit', ?_, ?_⟩
    · rw [hres'_nat]; simp only [Nat.pow_zero, Nat.mul_one] at *; omega
    · rw [hres'_nat]; simp only [Nat.pow_zero, Nat.mul_one] at *
      have hss : s + 1 + 1 = s + 2 := by omega
      rw [hss]; omega
  | succ k' =>
    right
    have h2s : 2 ^ (k' + 1) = 2 * 2 ^ k' := by rw [Nat.pow_succ, Nat.mul_comm]
    have h4s : 4 ^ (k' + 1) = 4 * 4 ^ k' := by rw [Nat.pow_succ, Nat.mul_comm]
    have h2sq : 2 ^ k' * 2 ^ k' = 4 ^ k' := pow2_mul_pow2 k'
    refine ⟨s + 2 ^ (k' + 1), k', by omega, ?_, ?_, ?_, ?_, ?_⟩
    · rw [bv64_ushr2_toNat, hbit, h4s, Nat.mul_div_right _ (by decide)]
    · rw [hres'_nat, h2s, Nat.mul_left_comm, ← Nat.mul_assoc]
    · rw [hx'_nat]
      have hsq := isqrt_sq_succ s (2 ^ (k' + 1))
      rw [h2k_sq] at hsq
      omega
    · rw [hx'_nat]
      have hm1 : 4 * (s + 2 ^ (k' + 1)) * 2 ^ k' =
          4 * s * 2 ^ k' + 4 * 2 ^ (k' + 1) * 2 ^ k' := by
        rw [Nat.mul_add, Nat.add_mul]
      have hm2 : 4 * s * 2 ^ k' = 2 * s * 2 ^ (k' + 1) := by
        rw [h2s, Nat.mul_assoc 2 s, Nat.mul_left_comm s 2 (2 ^ k'), ← Nat.mul_assoc 2 2,
          Nat.mul_assoc 4 s]
      have hm3 : 4 * 2 ^ (k' + 1) * 2 ^ k' = 2 * 4 ^ (k' + 1) := by
        rw [h2s, h4s, ← h2sq, ← Nat.mul_assoc 4 2, Nat.mul_assoc (4 * 2),
          show 4 * 2 = 2 * 4 by decide, Nat.mul_assoc 2 4]
      have hm4 : 4 * s * 2 ^ (k' + 1) = 2 * (2 * s * 2 ^ (k' + 1)) := by
        rw [show 4 * s = 2 * (2 * s) by omega, Nat.mul_assoc]
      omega
    · omega

private theorem isqrt_loop2_step_lt {x0 : Nat} {x res bit : BitVec 64}
    {s k : Nat} (hk : k ≤ 31) (hbit : bit.toNat = 4 ^ k) (hres : res.toNat = 2 * s * 2 ^ k)
    (hx0 : x0 = s * s + x.toNat) (hsb : s + 2 * 2 ^ k ≤ 2 ^ 32)
    (hlt : x.toNat < (res + bit).toNat) :
    IsqrtLoop2Inv x0 x (res >>> (1#64)) (bit >>> (2#64)) := by
  have hsum_lt := mul_le_mul_of_pow s k hk hsb
  have hcand_nat : (res + bit).toNat = 2 * s * 2 ^ k + 4 ^ k := by
    rw [BitVec.toNat_add, hres, hbit, Nat.mod_eq_of_lt hsum_lt]
  have hr1_nat : (res >>> (1#64)).toNat = s * 2 ^ k := by
    rw [bv64_ushr1_toNat, hres, Nat.mul_assoc, Nat.mul_div_right _ (by decide)]
  have hlt_nat : x.toNat < 2 * s * 2 ^ k + 4 ^ k := hcand_nat ▸ hlt
  cases k with
  | zero =>
    left
    have hbit' : bit >>> (2#64) = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [bv64_ushr2_toNat, hbit]; decide
    have hsq1 : (s + 1) * (s + 1) = s * s + (2 * s + 1) := by
      simpa using isqrt_sq_succ s 1
    refine ⟨hbit', ?_, ?_⟩
    · rw [hr1_nat]; simp only [Nat.pow_zero, Nat.mul_one]; omega
    · rw [hr1_nat]; simp only [Nat.pow_zero, Nat.mul_one] at *; omega
  | succ k' =>
    right
    have h2s : 2 ^ (k' + 1) = 2 * 2 ^ k' := by rw [Nat.pow_succ, Nat.mul_comm]
    have h4s : 4 ^ (k' + 1) = 4 * 4 ^ k' := by rw [Nat.pow_succ, Nat.mul_comm]
    refine ⟨s, k', by omega, ?_, ?_, hx0, ?_, ?_⟩
    · rw [bv64_ushr2_toNat, hbit, h4s, Nat.mul_div_right _ (by decide)]
    · rw [hr1_nat, h2s, Nat.mul_left_comm, ← Nat.mul_assoc]
    · have hm : 2 * s * 2 ^ (k' + 1) = 4 * s * 2 ^ k' := by
        rw [h2s, Nat.mul_assoc 2 s, Nat.mul_left_comm s 2 (2 ^ k'), ← Nat.mul_assoc 2 2,
          Nat.mul_assoc 4 s]
      omega
    · omega

public theorem vibesat_mab_isqrt_wp (Γ : Env) :
    ∀ a m Q X, mabIsqrtSpec a m Q X → Func.wp Γ vibesat_mab_isqrt_body a m Q X := by
  rintro ⟨x0, ⟨⟩⟩ m Q X hQ
  dsimp only [mabIsqrtSpec] at hQ
  unfold Func.wp vibesat_mab_isqrt_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        apply wp_while_state_pure (id : Tup Val [i64] → _)
          (fun st => st.1.toNat)
          (fun st => (st.1 = 0#64 ∧ x0 = 0#64) ∨
            ∃ k : Nat, k ≤ 31 ∧ st.1.toNat = 4 ^ k ∧ x0.toNat < 4 * 4 ^ k)
        · intro J hJ
          apply hJ (4611686018427387904#64, ())
          right
          refine ⟨31, Nat.le_refl _, by decide, ?_⟩
          have := x0.isLt
          have : 4 * 4 ^ 31 = 2 ^ 64 := by decide
          omega
        · intro J ⟨bit, ⟨⟩⟩ hinv1 hrec1
          dsimp only [id_eq, Blocks.get]
          sym =>
            fsteps_nogrp
            · ftactic =>
                change (bit >>> (2#64)).toNat < bit.toNat
                rw [bv64_ushr2_toNat]
                have hgt : x0.toNat < bit.toNat := hc
                omega
            · ftactic =>
                have hgt : x0.toNat < bit.toNat := hc
                have hsh : (bit >>> (2#64)).toNat = bit.toNat / 4 := bv64_ushr2_toNat bit
                rcases hinv1 with ⟨rfl, _⟩ | ⟨k, hk, hbit, _⟩
                · simp at hgt
                · cases k with
                  | zero =>
                    left
                    constructor
                    · apply BitVec.eq_of_toNat_eq
                      change (bit >>> (2#64)).toNat = (0#64).toNat
                      rw [hsh, hbit]; decide
                    · apply BitVec.eq_of_toNat_eq
                      simp only [BitVec.toNat_ofNat] at *
                      rw [hbit] at hgt; simp at hgt; omega
                  | succ k' =>
                    right
                    have h4s : 4 ^ (k' + 1) = 4 * 4 ^ k' := by rw [Nat.pow_succ, Nat.mul_comm]
                    refine ⟨k', by omega, ?_, ?_⟩
                    · change (bit >>> (2#64)).toNat = 4 ^ k'
                      rw [hsh, hbit, h4s, Nat.mul_div_right _ (by decide)]
                    · rw [hbit, h4s] at hgt; omega
            · ftactic =>
                apply wp_while_state_pure (id : Tup Val [i64, i64, i64] → _)
                  (fun st => st.2.2.1.toNat)
                  (fun st => IsqrtLoop2Inv x0.toNat st.1 st.2.1 st.2.2.1)
                · intro J2 hJ2
                  apply hJ2 (x0, 0#64, bit, ())
                  rcases hinv1 with ⟨rfl, rfl⟩ | ⟨k, hk, hbit, hlt⟩
                  · left; exact ⟨rfl, by simp, by simp⟩
                  · right
                    refine ⟨0, k, hk, hbit, by simp, by simp, by simpa using hlt, ?_⟩
                    have : 2 ^ k ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hk
                    have : 2 * 2 ^ 31 = 2 ^ 32 := by decide
                    omega
                · intro J2 ⟨x, res, b, ⟨⟩⟩ hinv2 hrec2
                  dsimp only [id_eq, Blocks.get]
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        rcases hinv2 with ⟨rfl, _, _⟩ | ⟨s, k, hk, hb, hr, hx0, hxlt, hsb⟩
                        · exact absurd rfl hc
                        · apply wp_join_state_pure (id : Tup Val [i64, i64] → _)
                            (fun st => IsqrtLoop2Inv x0.toNat st.1 st.2.1 (b >>> (2#64)))
                          · intro J3 ⟨x', res', ⟨⟩⟩ hinv'
                            dsimp only [id_eq, Blocks.get]
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  change (b >>> (2#64)).toNat < b.toNat
                                  rw [bv64_ushr2_toNat, hb]
                                  have hpos : 0 < 4 ^ k := Nat.pow_pos (by decide)
                                  omega
                              · ftactic => exact hinv'
                          · intro J3 hJ3
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  exact isqrt_loop2_step_ge hk hb hr hx0 hxlt hsb (by bv_omega)
                              · ftactic =>
                                  exact isqrt_loop2_step_lt hk hb hr hx0 hsb (by bv_omega)
                    · ftactic =>
                        have hb0 : b = 0#64 := by simpa using hc
                        rcases hinv2 with ⟨_, hl, hu⟩ | ⟨_, k, _, hb, _, _, _, _⟩
                        · have heq : res = BitVec.ofNat 64 (isqrtRef x0.toNat) := by
                            apply BitVec.eq_of_toNat_eq
                            have hr := isqrtRef_unique hl hu
                            have hlt2 : isqrtRef x0.toNat < 2 ^ 64 := by
                              rw [← hr]; exact res.isLt
                            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2, hr]
                          simpa [heq] using hQ
                        · rw [hb0] at hb
                          have hpos : 0 < 4 ^ k := Nat.pow_pos (by decide)
                          simp at hb; omega

/-! ## 4. `vibesat_mab_epoch_reward` WP Proof -/

public theorem vibesat_mab_epoch_reward_wp (Γ : Env)
    (hLog : Γ.Has "vibesat_mab_ilog2" mabIlog2Spec) :
    ∀ a m Q X, mabEpochRewardSpec a m Q X →
      Func.wp Γ vibesat_mab_epoch_reward_body a m Q X := by
  rintro ⟨bumped, confls, ⟨⟩⟩ m Q X hQ
  dsimp only [mabEpochRewardSpec] at hQ
  unfold Func.wp vibesat_mab_epoch_reward_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hc0 : confls.toNat = 0 := by rw [hc]; rfl
        have hres : mabEpochRewardRef bumped.toNat confls.toNat = 0 := by
          simp [mabEpochRewardRef, hc0]
        simpa [hres] using hQ
    · ftactic =>
        have hcnz : confls.toNat ≠ 0 := by
          intro h0; exact hc (BitVec.eq_of_toNat_eq (by simpa using h0))
        apply wp_join_state_pure (id : Tup Val [i64] → _)
          (fun st => st.1.toNat = min confls.toNat mabCap56)
        · intro J ⟨c, ⟨⟩⟩ hc_eq
          dsimp only [id_eq, Blocks.get]
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine wp_call_of_spec _ _ (hLog (c + 2#64, ()) m _ X ?_)
                dsimp only [mabIlog2Spec]
                have hc_le : c.toNat ≤ mabCap56 := by dsimp only at hc_eq; omega
                have hc2 : (c + 2#64).toNat = c.toNat + 2 := by
                  unfold mabCap56 at hc_le; bv_omega
                have hlg_le : ilog2Ref (c + 2#64).toNat ≤ 63 := ilog2Ref_le_63 (c + 2#64).isLt
                have hlg_nat : (BitVec.ofNat 64 (ilog2Ref (c + 2#64).toNat) + 1#64).toNat =
                    ilog2Ref (c.toNat + 2) + 1 := by
                  rw [hc2] at hlg_le ⊢
                  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                have hdenom_eq : (c * (BitVec.ofNat 64 (ilog2Ref (c + 2#64).toNat) + 1#64)).toNat =
                    c.toNat * (ilog2Ref (c.toNat + 2) + 1) := by
                  rw [BitVec.toNat_mul, hlg_nat, Nat.mod_eq_of_lt]
                  have hle : c.toNat * (ilog2Ref (c.toNat + 2) + 1) ≤ mabCap56 * 64 :=
                    Nat.mul_le_mul hc_le (by rw [← hc2]; omega)
                  unfold mabCap56 at hle; omega
                have hdnz : c.toNat * (ilog2Ref (c.toNat + 2) + 1) ≠ 0 := by
                  have hc_pos : 0 < c.toNat := by dsimp only at hc_eq; unfold mabCap56 at *; omega
                  exact Nat.mul_ne_zero (by omega) (by omega)
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      apply wp_join_state_pure (id : Tup Val [i64] → _)
                        (fun st => st.1.toNat = min bumped.toNat mabCap48)
                      · intro J2 ⟨b, ⟨⟩⟩ hb_eq
                        dsimp only [id_eq, Blocks.get]
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hb_le : b.toNat ≤ mabCap48 := by dsimp only at hb_eq; omega
                              have hsh : (b <<< (16 : Nat)).toNat = b.toNat * 65536 := by
                                rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
                                unfold mabCap48 at hb_le; omega
                              have hdiv : ((b <<< (16 : Nat)) /
                                  (c * (BitVec.ofNat 64 (ilog2Ref (c + 2#64).toNat) + 1#64))) =
                                  BitVec.ofNat 64
                                    (mabEpochRewardRef bumped.toNat confls.toNat) := by
                                apply BitVec.eq_of_toNat_eq
                                rw [BitVec.toNat_udiv, hsh, hdenom_eq]
                                unfold mabEpochRewardRef
                                have hne : (confls.toNat == 0) = false := beq_false_of_ne hcnz
                                simp only [hne, Bool.false_eq_true, ↓reduceIte, ← hc_eq, ← hb_eq]
                                have hdnzb :
                                    (c.toNat * (ilog2Ref (c.toNat + 2) + 1) == 0) = false :=
                                  beq_false_of_ne hdnz
                                simp only [hdnzb, Bool.false_eq_true, ↓reduceIte,
                                  BitVec.toNat_ofNat]
                                rw [Nat.mod_eq_of_lt]
                                have : (b.toNat * 65536) /
                                    (c.toNat * (ilog2Ref (c.toNat + 2) + 1)) ≤
                                    b.toNat * 65536 := Nat.div_le_self _ _
                                unfold mabCap48 at hb_le; omega
                              have hc2' :
                                  ((c.toNat + 2) % 18446744073709551616) = (c + 2#64).toNat := by
                                rw [BitVec.toNat_add, BitVec.toNat_ofNat]
                              have hdiv' : (b <<< (16 : Nat)) /
                                  (c * (BitVec.ofNat 64
                                    (ilog2Ref ((c.toNat + 2) % 18446744073709551616)) + 1#64)) =
                                  BitVec.ofNat 64
                                    (mabEpochRewardRef bumped.toNat confls.toNat) := by
                                rw [hc2']; exact hdiv
                              simpa [hdiv'] using hQ
                      · intro J2 hJ2
                        sym =>
                          fsteps_nogrp
                          · ftactic => unfold mabCap48; bv_omega
                          · ftactic => unfold mabCap48; bv_omega
        · intro J hJ
          sym =>
            fsteps_nogrp
            · ftactic => unfold mabCap56; bv_omega
            · ftactic => unfold mabCap56; bv_omega

/-! ## 5. `vibesat_mab_ucb1_select` WP Proof -/

private theorem firstUnpulledAux_eq_of_all_nz {puls : List (BitVec 64)} {n idx : Nat}
    (hle : idx ≤ n) (hnz : ∀ j < idx, (puls.map BitVec.toNat)[j]?.getD 0 ≠ 0) :
    firstUnpulledAux (puls.map BitVec.toNat) n 0 =
      firstUnpulledAux (puls.map BitVec.toNat) n idx := by
  induction idx with
  | zero => rfl
  | succ k ih =>
    have hprev := ih (by omega) (fun j hj => hnz j (by omega))
    rw [hprev]
    conv => lhs; unfold firstUnpulledAux
    have hlt : k < n := by omega
    have hk : ((puls.map BitVec.toNat)[k]?.getD 0 == 0) = false :=
      beq_false_of_ne (hnz k (by omega))
    simp only [hlt, ↓reduceIte, hk, Bool.false_eq_true]

private theorem ucb1_not0_toNat : (~~~(0 : BitVec 64)).toNat = 2 ^ 64 - 1 := by
  simp

private theorem ucb1_sat_hi {m e : BitVec 64}
    (h : ((~~~(0 : BitVec 64)) - e).toNat < m.toNat) :
    (~~~(0 : BitVec 64)).toNat = min (2 ^ 64 - 1) (m.toNat + e.toNat) := by
  have he := e.isLt
  have hm := m.isLt
  have hsub : ((~~~(0 : BitVec 64)) - e).toNat = 2 ^ 64 - 1 - e.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [ucb1_not0_toNat]; omega)),
      ucb1_not0_toNat]
  rw [hsub] at h
  rw [ucb1_not0_toNat]
  omega

private theorem ucb1_sat_lo {m e : BitVec 64}
    (h : ¬(((~~~(0 : BitVec 64)) - e).toNat < m.toNat)) :
    (m + e).toNat = min (2 ^ 64 - 1) (m.toNat + e.toNat) := by
  have he := e.isLt
  have hm := m.isLt
  have hsub : ((~~~(0 : BitVec 64)) - e).toNat = 2 ^ 64 - 1 - e.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [ucb1_not0_toNat]; omega)),
      ucb1_not0_toNat]
  rw [hsub] at h
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem ucb1ArmScoreRef_eq (r p total cQ16 logN meanN sqN explN : Nat)
    (hlog : logN = ilog2Ref (min total mabCap56 + 1) + 1)
    (hmean : meanN = r / p)
    (hsq : sqN = isqrtRef ((logN * 1048576) / p))
    (hexpl : explN = if cQ16 > 0xFFFFFFFF then 0 else (cQ16 * sqN) / 1024) :
    ucb1ArmScoreRef r p total cQ16 = min (2 ^ 64 - 1) (meanN + explN) := by
  unfold ucb1ArmScoreRef
  subst hlog hmean hsq hexpl
  rfl

private theorem ucb1ArgmaxAux_step_true {rm pm : List Nat}
    {n total cQ16 k ba bv scN : Nat} (hlt : k < n)
    (hsc : scN = ucb1ArmScoreRef (rm[k]?.getD 0) (pm[k]?.getD 0) total cQ16)
    (hcond : k = 0 ∨ bv < scN) :
    ucb1ArgmaxAux rm pm n total cQ16 k ba bv =
      ucb1ArgmaxAux rm pm n total cQ16 (k + 1) k scN := by
  conv => lhs; unfold ucb1ArgmaxAux
  have hcond_b :
      ((k == 0) ||
        decide (ucb1ArmScoreRef (rm[k]?.getD 0) (pm[k]?.getD 0) total cQ16 > bv)) = true := by
    rw [← hsc]
    rcases hcond with rfl | hgt
    · rfl
    · rw [decide_eq_true (show scN > bv from hgt), Bool.or_true]
  simp only [hlt, ↓reduceIte, hcond_b]
  rw [← hsc]

private theorem ucb1ArgmaxAux_step_false {rm pm : List Nat}
    {n total cQ16 k ba bv scN : Nat} (hlt : k < n)
    (hsc : scN = ucb1ArmScoreRef (rm[k]?.getD 0) (pm[k]?.getD 0) total cQ16)
    (hkne : k ≠ 0) (hle : ¬(bv < scN)) :
    ucb1ArgmaxAux rm pm n total cQ16 k ba bv =
      ucb1ArgmaxAux rm pm n total cQ16 (k + 1) ba bv := by
  conv => lhs; unfold ucb1ArgmaxAux
  have hcond_f :
      ((k == 0) ||
        decide (ucb1ArmScoreRef (rm[k]?.getD 0) (pm[k]?.getD 0) total cQ16 > bv)) = false := by
    rw [← hsc, beq_false_of_ne hkne, decide_eq_false hle]; rfl
  simp only [hlt, ↓reduceIte, hcond_f, Bool.false_eq_true]

public theorem vibesat_mab_ucb1_select_wp (Γ : Env)
    (hLog : Γ.Has "vibesat_mab_ilog2" mabIlog2Spec)
    (hSqrt : Γ.Has "vibesat_mab_isqrt" mabIsqrtSpec) :
    ∀ a m Q X, mabUcb1SelectSpec a m Q X →
      Func.wp Γ vibesat_mab_ucb1_select_body a m Q X := by
  rintro ⟨rewPtr, pulPtr, nArms, total, cQ16, ⟨⟩⟩ m Q X
    ⟨rews, puls, R, hrl, hpl, hnb, hm, hQ⟩
  let rm := rews.map BitVec.toNat
  let pm := puls.map BitVec.toNat
  unfold Func.wp vibesat_mab_ucb1_select_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hz : nArms.toNat = 0 := by rw [hc]; rfl
        have hsel : ucb1SelectRef rm pm nArms.toNat total.toNat cQ16.toNat = 0 := by
          simp [ucb1SelectRef, hz]
        simpa [rm, pm, hsel] using hQ
    · ftactic =>
        have hnz_n : nArms.toNat ≠ 0 := by
          intro h0; exact hc (BitVec.eq_of_toNat_eq (by simpa using h0))
        apply wp_while_state_pure (id : Tup Val [i64] → _)
          (fun st => nArms.toNat - st.1.toNat)
          (fun st => st.1.toNat ≤ nArms.toNat ∧ ∀ j < st.1.toNat, pm[j]?.getD 0 ≠ 0)
        · intro J hJ
          exact hJ (0#64, ()) ⟨Nat.zero_le _, fun j hj => by dsimp only at hj; simp at hj⟩
        · intro J ⟨i, ⟨⟩⟩ ⟨hi_le, hprev_nz⟩ hrec
          dsimp only [id_eq, Blocks.get] at hi_le hprev_nz hrec ⊢
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hi_lt : i.toNat < nArms.toNat := by assumption
                have hi_pl : i.toNat < puls.length := by omega
                have h0 : puls[i.toNat] = 0#64 := by assumption
                have hpi0 : pm[i.toNat]?.getD 0 = 0 := by
                  simp [pm, List.getElem?_eq_getElem hi_pl, h0]
                have hfu : firstUnpulledAux pm nArms.toNat 0 = some i.toNat := by
                  rw [firstUnpulledAux_eq_of_all_nz (by omega) hprev_nz]
                  unfold firstUnpulledAux
                  have hpm' : (Option.map BitVec.toNat puls[i.toNat]?).getD 0 = 0 := by
                    simpa [pm] using hpi0
                  simp [hi_lt, hpm']
                have hsel : ucb1SelectRef rm pm nArms.toNat total.toNat cQ16.toNat = i.toNat := by
                  unfold ucb1SelectRef
                  have hne : (nArms.toNat == 0) = false := beq_false_of_ne hnz_n
                  simp [hne, hfu]
                have hi_eq : i = BitVec.ofNat 64
                    (ucb1SelectRef rm pm nArms.toNat total.toNat cQ16.toNat) := by
                  apply BitVec.eq_of_toNat_eq
                  rw [hsel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt i.isLt]
                simpa [rm, pm, hi_eq] using hQ
            · ftactic =>
                have hi_lt : i.toNat < nArms.toNat := by assumption
                have hi1 : (i + 1).toNat = i.toNat + 1 := by
                  rw [BitVec.toNat_add]; simp; omega
                rw [hi1]; omega
            · ftactic =>
                have hi_lt : i.toNat < nArms.toNat := by assumption
                have hi_pl : i.toNat < puls.length := by omega
                have hi1 : (i + 1).toNat = i.toNat + 1 := by
                  rw [BitVec.toNat_add]; simp; omega
                refine ⟨by rw [hi1]; omega, fun j hj => ?_⟩
                rw [hi1] at hj
                by_cases hjeq : j = i.toNat
                · subst hjeq
                  rw [show pm[i.toNat]?.getD 0 = (puls[i.toNat]).toNat by
                    simp [pm, List.getElem?_eq_getElem hi_pl]]
                  have hne0 : puls[i.toNat] ≠ 0#64 := by assumption
                  intro h0; exact hne0 (BitVec.eq_of_toNat_eq (by simpa using h0))
                · exact hprev_nz j (by omega)
            · ftactic =>
                have hnot : ¬(i.toNat < nArms.toNat) := by assumption
                have hi_eq : i.toNat = nArms.toNat := by omega
                have hall_nz : ∀ j < nArms.toNat, pm[j]?.getD 0 ≠ 0 := hi_eq ▸ hprev_nz
                have hfu_none : firstUnpulledAux pm nArms.toNat 0 = none := by
                  rw [firstUnpulledAux_eq_of_all_nz (Nat.le_refl _) hall_nz]
                  unfold firstUnpulledAux
                  simp
                apply wp_join_state_pure (id : Tup Val [i64] → _)
                  (fun st => st.1.toNat = min total.toNat mabCap56)
                · intro J2 ⟨tcap, ⟨⟩⟩ htcap
                  dsimp only [id_eq, Blocks.get] at htcap ⊢
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        refine wp_call_of_spec _ _ (hLog (tcap + 1#64, ()) m _ X ?_)
                        dsimp only [mabIlog2Spec]
                        have ht_le : tcap.toNat ≤ mabCap56 := by omega
                        have ht1 : (tcap + 1#64).toNat = tcap.toNat + 1 := by
                          unfold mabCap56 at ht_le
                          rw [BitVec.toNat_add]; simp; omega
                        have hlog_le : ilog2Ref (tcap + 1#64).toNat ≤ 63 :=
                          ilog2Ref_le_63 (tcap + 1#64).isLt
                        let logBv := BitVec.ofNat 64 (ilog2Ref (tcap + 1#64).toNat) + 1#64
                        have hlog_nat :
                            logBv.toNat = ilog2Ref (min total.toNat mabCap56 + 1) + 1 := by
                          dsimp only [logBv]
                          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), ht1, htcap]
                        have hlog_le64 : logBv.toNat ≤ 64 := by
                          dsimp only [logBv]
                          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                          omega
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              apply wp_while_state_pure (id : Tup Val [i64, i64, i64] → _)
                                (fun st => nArms.toNat - st.1.toNat)
                                (fun st => st.1.toNat ≤ nArms.toNat ∧
                                  st.2.1.toNat < nArms.toNat ∧
                                  ucb1ArgmaxAux rm pm nArms.toNat total.toNat cQ16.toNat
                                    st.1.toNat st.2.1.toNat st.2.2.1.toNat =
                                  ucb1ArgmaxAux rm pm nArms.toNat total.toNat cQ16.toNat 0 0 0)
                              · intro J3 hJ3
                                exact hJ3 (0#64, 0#64, 0#64, ())
                                  ⟨Nat.zero_le _, by simp; omega, rfl⟩
                              · intro J3 ⟨k, ba, bv, ⟨⟩⟩ ⟨hk_le, hba_lt, harg_eq⟩ hrec3
                                dsimp only [id_eq, Blocks.get] at hk_le hba_lt harg_eq hrec3 ⊢
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hk_lt : k.toNat < nArms.toNat := by assumption
                                      have hk_pl : k.toNat < puls.length := by omega
                                      have hnz_k := hall_nz k.toNat hk_lt
                                      intro h0
                                      exact hnz_k (by simp [pm, List.getElem?_eq_getElem hk_pl, h0])
                                  · ftactic =>
                                      have hk_lt : k.toNat < nArms.toNat := by assumption
                                      have hk_pl : k.toNat < puls.length := by omega
                                      have hnz_k := hall_nz k.toNat hk_lt
                                      intro h0
                                      exact hnz_k (by simp [pm, List.getElem?_eq_getElem hk_pl, h0])
                                  · ftactic =>
                                      have hk_lt : k.toNat < nArms.toNat := by assumption
                                      have hk_rl : k.toNat < rews.length := by omega
                                      have hk_pl : k.toNat < puls.length := by omega
                                      have hsh20 : (logBv <<< (20 : Nat)).toNat =
                                          logBv.toNat * 1048576 := by
                                        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
                                          Nat.mod_eq_of_lt (by omega)]
                                      refine wp_call_of_spec _ _
                                        (hSqrt ((logBv <<< (20 : Nat)) / puls[k.toNat], ())
                                          m _ X ?_)
                                      dsimp only [mabIsqrtSpec]
                                      let sqNat :=
                                        isqrtRef ((logBv <<< (20 : Nat)) / puls[k.toNat]).toNat
                                      have hsq_le : sqNat ≤ 8192 := by
                                        have hnum_le :
                                            ((logBv <<< (20 : Nat)) / puls[k.toNat]).toNat ≤
                                              67108864 := by
                                          rw [BitVec.toNat_udiv, hsh20]
                                          have hdiv :
                                              logBv.toNat * 1048576 / (puls[k.toNat]).toNat ≤
                                                logBv.toNat * 1048576 := Nat.div_le_self _ _
                                          omega
                                        have ⟨hl, _⟩ :=
                                          isqrtRef_bounds
                                            ((logBv <<< (20 : Nat)) / puls[k.toNat]).toNat
                                        by_cases hgt : 8192 < sqNat
                                        · have hm' : 8193 * 8193 ≤ sqNat * sqNat :=
                                            Nat.mul_le_mul hgt hgt
                                          dsimp only [sqNat] at hm'
                                          omega
                                        · omega
                                      have hsq_eq : sqNat =
                                          isqrtRef
                                            ((logBv.toNat * 1048576) / (puls[k.toNat]).toNat) := by
                                        dsimp only [sqNat]
                                        rw [BitVec.toNat_udiv, hsh20]
                                      apply wp_join_state_pure (id : Tup Val [i64] → _)
                                        (fun st => st.1.toNat =
                                          if cQ16.toNat > 0xFFFFFFFF then 0
                                          else (cQ16.toNat * sqNat) / 1024)
                                      · intro J4 ⟨expl, ⟨⟩⟩ hexpl
                                        dsimp only [id_eq, Blocks.get] at hexpl ⊢
                                        apply wp_join_state_pure (id : Tup Val [i64] → _)
                                          (fun st => st.1.toNat =
                                            ucb1ArmScoreRef (rm[k.toNat]?.getD 0)
                                              (pm[k.toNat]?.getD 0) total.toNat cQ16.toNat)
                                        · intro J5 ⟨sc, ⟨⟩⟩ hsc
                                          dsimp only [id_eq, Blocks.get] at hsc ⊢
                                          apply wp_join_state_pure
                                            (id : Tup Val [i64, i64] → _)
                                            (fun st => st.1.toNat < nArms.toNat ∧
                                              ucb1ArgmaxAux rm pm nArms.toNat
                                                total.toNat cQ16.toNat
                                                (k.toNat + 1) st.1.toNat st.2.1.toNat =
                                              ucb1ArgmaxAux rm pm nArms.toNat
                                                total.toNat cQ16.toNat 0 0 0)
                                          · intro J6 ⟨ba', bv', ⟨⟩⟩ ⟨hba', harg'⟩
                                            dsimp only [id_eq, Blocks.get] at hba' harg' ⊢
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  have hk1 : (k + 1).toNat = k.toNat + 1 := by
                                                    rw [BitVec.toNat_add]; simp; omega
                                                  rw [hk1]; omega
                                              · ftactic =>
                                                  have hk1 : (k + 1).toNat = k.toNat + 1 := by
                                                    rw [BitVec.toNat_add]; simp; omega
                                                  exact ⟨by rw [hk1]; omega, hba', hk1 ▸ harg'⟩
                                          · intro J6 hJ6
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  refine ⟨hk_lt, ?_⟩
                                                  rw [← ucb1ArgmaxAux_step_true hk_lt hsc
                                                    (Or.inl (by rw [hc]; rfl)), harg_eq]
                                              · ftactic =>
                                                  refine ⟨hk_lt, ?_⟩
                                                  rw [← ucb1ArgmaxAux_step_true hk_lt hsc
                                                    (Or.inr hc), harg_eq]
                                              · ftactic =>
                                                  refine ⟨hba_lt, ?_⟩
                                                  have hkne : k.toNat ≠ 0 := fun h0 =>
                                                    (by assumption : k ≠ 0#64)
                                                      (BitVec.eq_of_toNat_eq (by simpa using h0))
                                                  rw [← ucb1ArgmaxAux_step_false hk_lt hsc hkne hc,
                                                    harg_eq]
                                        · intro J5 hJ5
                                          have hrm_k :
                                              rm[k.toNat]?.getD 0 = (rews[k.toNat]'hk_rl).toNat :=
                                            by dsimp only [rm]
                                               rw [List.getElem?_map,
                                                 List.getElem?_eq_getElem hk_rl]; rfl
                                          have hpm_k :
                                              pm[k.toNat]?.getD 0 = (puls[k.toNat]'hk_pl).toNat :=
                                            by dsimp only [pm]
                                               rw [List.getElem?_map,
                                                 List.getElem?_eq_getElem hk_pl]; rfl
                                          have hmean_eq :
                                              (rews[k.toNat]'hk_rl / puls[k.toNat]'hk_pl).toNat =
                                                (rm[k.toNat]?.getD 0) / (pm[k.toNat]?.getD 0) := by
                                            rw [BitVec.toNat_udiv, hrm_k, hpm_k]
                                          have hsc_def := ucb1ArmScoreRef_eq
                                            (rm[k.toNat]?.getD 0) (pm[k.toNat]?.getD 0)
                                            total.toNat cQ16.toNat logBv.toNat
                                            (rews[k.toNat]'hk_rl / puls[k.toNat]'hk_pl).toNat
                                            sqNat expl.toNat
                                            hlog_nat hmean_eq (by rw [hpm_k]; exact hsq_eq) hexpl
                                          simp only [wp, Op.wp, OpCode.wp, liftCmp, lift1, lift2,
                                            vals, Arg.val, CmpOp.evalBits]
                                          constructor
                                          · intro hgt
                                            apply hJ5
                                            have hlt : ((~~~(0 : BitVec 64)) - expl).toNat <
                                                (rews[k.toNat]'hk_rl /
                                                  puls[k.toNat]'hk_pl).toNat := by
                                              simp only [BitVec.ult, decide_eq_true_eq] at hgt
                                              exact hgt
                                            exact (ucb1_sat_hi hlt).trans hsc_def.symm
                                          · intro hle
                                            apply hJ5
                                            have hnlt : ¬(((~~~(0 : BitVec 64)) - expl).toNat <
                                                (rews[k.toNat]'hk_rl /
                                                  puls[k.toNat]'hk_pl).toNat) := by
                                              simp only [BitVec.ult, decide_eq_false_iff_not] at hle
                                              exact hle
                                            exact (ucb1_sat_lo hnlt).trans hsc_def.symm
                                      · intro J4 hJ4
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              have hgt : (0xFFFFFFFF#64).toNat < cQ16.toNat :=
                                                by assumption
                                              simp only [BitVec.toNat_ofNat] at hgt
                                              simp [hgt]
                                          · ftactic =>
                                              have hle : ¬((0xFFFFFFFF#64).toNat < cQ16.toNat) :=
                                                by assumption
                                              simp only [BitVec.toNat_ofNat] at hle
                                              simp only [hle, ↓reduceIte]
                                              have hmul_lt : cQ16.toNat * sqNat < 2 ^ 64 := by
                                                have h1 : cQ16.toNat * sqNat ≤ 0xFFFFFFFF * 8192 :=
                                                  Nat.mul_le_mul (by omega) hsq_le
                                                omega
                                              have hsq_lt64 : sqNat < 2 ^ 64 := by omega
                                              have hmod :
                                                  isqrtRef ((logBv <<< (20 : Nat)) /
                                                    puls[k.toNat]).toNat % 2 ^ 64 = sqNat :=
                                                Nat.mod_eq_of_lt hsq_lt64
                                              rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul,
                                                BitVec.toNat_ofNat, hmod, Nat.mod_eq_of_lt hmul_lt,
                                                Nat.shiftRight_eq_div_pow]
                                  · ftactic =>
                                      have hnot : ¬(k.toNat < nArms.toNat) := by assumption
                                      have hk_eq : k.toNat = nArms.toNat := by omega
                                      have hba_eq : ba.toNat =
                                          ucb1SelectRef rm pm nArms.toNat total.toNat
                                            cQ16.toNat := by
                                        unfold ucb1SelectRef
                                        have hne : (nArms.toNat == 0) = false :=
                                          beq_false_of_ne hnz_n
                                        simp only [hne, Bool.false_eq_true, ↓reduceIte, hfu_none]
                                        rw [← harg_eq, hk_eq]
                                        unfold ucb1ArgmaxAux
                                        simp
                                      have hbv : ba = BitVec.ofNat 64
                                          (ucb1SelectRef rm pm nArms.toNat total.toNat
                                            cQ16.toNat) := by
                                        apply BitVec.eq_of_toNat_eq
                                        rw [← hba_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ba.isLt]
                                      simpa [rm, pm, hbv] using hQ
                · intro J2 hJ2
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hgt : (0x00FFFFFFFFFFFFFF#64).toNat < total.toNat := by assumption
                        change mabCap56 = min total.toNat mabCap56
                        unfold mabCap56 at *; simp only [BitVec.toNat_ofNat] at hgt; omega
                    · ftactic =>
                        have hle : ¬((0x00FFFFFFFFFFFFFF#64).toNat < total.toNat) := by assumption
                        unfold mabCap56 at *; simp only [BitVec.toNat_ofNat] at hle; omega

end LeanQbe.T.Examples.Vibesat.Mab.Proofs
