/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Ffi
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_sentinel_byte_idx
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `lcnf_ffi_sentinel_byte_idx`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi

open LeanQbe.T
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

private theorem bv64_c0_shr_byte_nat (w : BitVec 64) {k : Nat} (hk : k < 8) :
    (w >>> ((8 : BitVec 64).toNat * k % 2 ^ 64 % 64) &&& 255 : BitVec 64) =
      BitVec.ofNat 64 ((w.toNat / 2 ^ (8 * k)) % 256) := by
  have hsh : (8 : BitVec 64).toNat * k % 2 ^ 64 % 64 = 8 * k := by
    rw [show (8 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 8 * k < 64)]
  apply BitVec.eq_of_toNat_eq
  rw [hsh, BitVec.toNat_and, show (255 : BitVec 64).toNat = 2 ^ 8 - 1 from by decide,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.pow_succ, show 2 ^ 7 * 2 = 256 by decide, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]

private theorem bv64_byte_log2_gt_zero {w : BitVec 64} (hne : w ≠ 0#64) {k : Nat}
    (hgt : w.toNat.log2 / 8 < k) (_hk : k < 8) :
    (w.toNat / 2 ^ (8 * k)) % 256 = 0 := by
  have hnz : w.toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq h0)
  have hlt : w.toNat < 2 ^ (w.toNat.log2 + 1) := (Nat.log2_lt hnz).mp (Nat.lt_succ_self _)
  have hpow : 2 ^ (w.toNat.log2 + 1) ≤ 2 ^ (8 * k) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hdiv : w.toNat / 2 ^ (8 * k) = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt hpow)
  simp [hdiv]

private theorem bv64_byte_log2_top_props {w : BitVec 64} (hne : w ≠ 0#64) :
    let t := w.toNat.log2 / 8
    t < 8 ∧
    (w.toNat / 2 ^ (8 * t)) % 256 ≠ 0 ∧
    ((w.toNat / 2 ^ (8 * t)) % 256 = 1 ↔ w.toNat.log2 % 8 = 0) := by
  have hnz : w.toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq h0)
  have hlogLt64 : w.toNat.log2 < 64 := (Nat.log2_lt hnz).mpr w.isLt
  have htLt : w.toNat.log2 / 8 < 8 := by omega
  have hlo : 2 ^ w.toNat.log2 ≤ w.toNat := (Nat.le_log2 hnz).mp (Nat.le_refl _)
  have hhi : w.toNat < 2 ^ (w.toNat.log2 + 1) := (Nat.log2_lt hnz).mp (Nat.lt_succ_self _)
  have hpowLo : 2 ^ (8 * (w.toNat.log2 / 8)) ≤ 2 ^ w.toNat.log2 :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hpowHi : 2 ^ (w.toNat.log2 + 1) ≤ 2 ^ (8 * (w.toNat.log2 / 8) + 8) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hmulPow : 2 ^ (8 * (w.toNat.log2 / 8) + 8) = 2 ^ (8 * (w.toNat.log2 / 8)) * 256 := by
    rw [Nat.pow_add, show (2 ^ 8 : Nat) = 256 by decide]
  have hdivGe1 : 1 ≤ w.toNat / 2 ^ (8 * (w.toNat.log2 / 8)) :=
    Nat.div_pos (Nat.le_trans hpowLo hlo) (Nat.pow_pos (by decide))
  have hdivLt256 : w.toNat / 2 ^ (8 * (w.toNat.log2 / 8)) < 256 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), Nat.mul_comm, ← hmulPow]
    exact Nat.lt_of_lt_of_le hhi hpowHi
  dsimp only
  rw [Nat.mod_eq_of_lt hdivLt256]
  refine ⟨htLt, by omega, ⟨fun h1 => ?_, fun hmod => ?_⟩⟩
  · have hlt2 : w.toNat < 2 ^ (8 * (w.toNat.log2 / 8) + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
      have := Nat.div_add_mod w.toNat (2 ^ (8 * (w.toNat.log2 / 8)))
      have hm := Nat.mod_lt w.toNat (Nat.pow_pos (by decide) : 0 < 2 ^ (8 * (w.toNat.log2 / 8)))
      rw [h1, Nat.mul_one] at this
      omega
    have hlogLt : w.toNat.log2 < 8 * (w.toNat.log2 / 8) + 1 := (Nat.log2_lt hnz).mpr hlt2
    omega
  · have hlogEq : 8 * (w.toNat.log2 / 8) = w.toNat.log2 := by omega
    rw [hlogEq]
    have hlt2 : w.toNat < 2 * 2 ^ w.toNat.log2 := by rwa [Nat.mul_comm, ← Nat.pow_succ]
    have hdivLt2 : w.toNat / 2 ^ w.toNat.log2 < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))]
      simpa [Nat.mul_comm] using hlt2
    have hdivGe : 1 ≤ w.toNat / 2 ^ w.toNat.log2 := Nat.div_pos hlo (Nat.pow_pos (by decide))
    omega

/-- Canonical `Γ`-parametric WP soundness proof for `lcnf_ffi_sentinel_byte_idx`. -/
public theorem lcnf_ffi_sentinel_byte_idx_wp (Γ : Env) :
    ∀ xs m Q X, ffiSentinelByteIdxSpec xs m Q X →
      Func.wp Γ lcnf_ffi_sentinel_byte_idx_body xs m Q X := by
  intro ⟨w, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, lcnf_ffi_sentinel_byte_idx_body, ffiSentinelByteIdxSpec] at hQ ⊢
  change LeanQbe.T.wp _ _ _ _ _
  by_cases hw0 : w = 0#64
  · subst hw0
    sym =>
      fsteps
      all_goals ftactic =>
        first
          | exact (by simpa [sentinelByteIdx] using hQ)
          | (exfalso; contradiction)
  · let target : Nat := w.toNat.log2 / 8
    have htProps := bv64_byte_log2_top_props hw0
    have htLt : target < 8 := htProps.1
    sym =>
      fsteps_nogrp
      fstep
      fsteps_nogrp
      ftactic =>
        refine rt_wp_while_state1 (t := i64)
          (proj := fun k : BitVec 64 => k)
          (μ := fun k : BitVec 64 => k.toNat)
          (Inv := fun k m' => m' = m ∧ target ≤ k.toNat ∧ k.toNat ≤ 7)
          ?_ ?_
        · intro L hL
          sym =>
            fsteps
            ftactic =>
              exact ⟨rfl, by rw [show (7 : BitVec 64).toNat = 7 from rfl]; omega, by decide⟩
        · intro L k m' ⟨hmEq, htle, hk7⟩ ih
          rcases hmEq with rfl
          dsimp only [Blocks.get_here]
          sym =>
            fsteps
            · ftactic =>
                have hkpos : 0 < k.toNat := by assumption
                have hneq0 : w >>> ((8 : BitVec 64).toNat * k.toNat % 2 ^ 64 % 64) &&& 255 ≠ 0 :=
                  by assumption
                have hneq1 : w >>> ((8 : BitVec 64).toNat * k.toNat % 2 ^ 64 % 64) &&& 255 ≠ 1 :=
                  by assumption
                have hkEqT : k.toNat = target := by
                  by_cases hgt : target < k.toNat
                  · exfalso
                    have hb := bv64_c0_shr_byte_nat w (by omega : k.toNat < 8)
                    have hz := bv64_byte_log2_gt_zero hw0 hgt (by omega)
                    rw [hz] at hb
                    exact hneq0 hb
                  · omega
                rw [hkEqT, bv64_c0_shr_byte_nat w htLt] at hneq1
                have hnotMod : w.toNat.log2 % 8 ≠ 0 := fun hmod => by
                  apply hneq1
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)),
                    htProps.2.2.mpr hmod]
                simpa [sentinelByteIdx, ite_eq_right hw0, ite_eq_right hnotMod] using hQ
            · ftactic =>
                have hkpos : 0 < k.toNat := by assumption
                have hneq0 : w >>> ((8 : BitVec 64).toNat * k.toNat % 2 ^ 64 % 64) &&& 255 ≠ 0 :=
                  by assumption
                have heq1 : w >>> ((8 : BitVec 64).toNat * k.toNat % 2 ^ 64 % 64) &&& 255 = 1 :=
                  by assumption
                have hkEqT : k.toNat = target := by
                  by_cases hgt : target < k.toNat
                  · exfalso
                    have hb := bv64_c0_shr_byte_nat w (by omega : k.toNat < 8)
                    have hz := bv64_byte_log2_gt_zero hw0 hgt (by omega)
                    rw [hz] at hb
                    exact hneq0 hb
                  · omega
                rw [hkEqT, bv64_c0_shr_byte_nat w htLt] at heq1
                have h1 : (w.toNat / 2 ^ (8 * target)) % 256 = 1 := by
                  have := congrArg BitVec.toNat heq1
                  rw [BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt
                      (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))] at this
                  exact this
                have hmod : w.toNat.log2 % 8 = 0 := htProps.2.2.mp h1
                have hkbv : k = BitVec.ofNat 64 target := BitVec.eq_of_toNat_eq (by
                  rw [hkEqT, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
                rw [hkbv]
                simpa [sentinelByteIdx, ite_eq_right hw0, ite_eq_left hmod] using hQ
            · ftactic =>
                have hkpos : 0 < k.toNat := by assumption
                rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hkpos)]
                simp [BitVec.toNat_ofNat]; omega
            · ftactic =>
                have hkpos : 0 < k.toNat := by assumption
                have heq0 : w >>> ((8 : BitVec 64).toNat * k.toNat % 2 ^ 64 % 64) &&& 255 = 0 :=
                  by assumption
                have hgt : target < k.toNat := by
                  by_cases heqt : k.toNat = target
                  · exfalso
                    rw [heqt, bv64_c0_shr_byte_nat w htLt] at heq0
                    have h0 := congrArg BitVec.toNat heq0
                    rw [BitVec.toNat_ofNat, show (0 : BitVec 64).toNat = 0 from rfl,
                      Nat.mod_eq_of_lt
                        (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))] at h0
                    exact htProps.2.1 h0
                  · omega
                refine ⟨rfl, ?_, ?_⟩
                · rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hkpos)]
                  simp [BitVec.toNat_ofNat]; omega
                · rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hkpos)]
                  simp [BitVec.toNat_ofNat]; omega
            · ftactic =>
                have hnotPos : ¬ 0 < k.toNat := by assumption
                have hneq1 : w >>> ((8 : BitVec 64).toNat * k.toNat % 2 ^ 64 % 64) &&& 255 ≠ 1 :=
                  by assumption
                have hk0 : k.toNat = 0 := by omega
                have ht0 : target = 0 := by omega
                rw [hk0, ← ht0, bv64_c0_shr_byte_nat w htLt] at hneq1
                have hnotMod : w.toNat.log2 % 8 ≠ 0 := fun hmod => by
                  apply hneq1
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)),
                    htProps.2.2.mpr hmod]
                have hlogNz : w.toNat.log2 ≠ 0 := fun h0 => by apply hnotMod; simp [h0]
                simpa [sentinelByteIdx, ite_eq_right hw0, ite_eq_right hnotMod,
                  ite_eq_right hlogNz] using hQ
            · ftactic =>
                have hnotPos : ¬ 0 < k.toNat := by assumption
                have heq1 : w >>> ((8 : BitVec 64).toNat * k.toNat % 2 ^ 64 % 64) &&& 255 = 1 :=
                  by assumption
                have hk0 : k.toNat = 0 := by omega
                have ht0 : target = 0 := by omega
                rw [hk0, ← ht0, bv64_c0_shr_byte_nat w htLt] at heq1
                have h1 : (w.toNat / 2 ^ (8 * target)) % 256 = 1 := by
                  have := congrArg BitVec.toNat heq1
                  rw [BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt
                      (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))] at this
                  exact this
                have hmod : w.toNat.log2 % 8 = 0 := htProps.2.2.mp h1
                have hlog0 : w.toNat.log2 = 0 := by
                  have : w.toNat.log2 < 8 := Nat.lt_of_div_eq_zero (by decide : 0 < 8) ht0; omega
                have hkbv : k = BitVec.ofNat 64 target := by bv_omega
                rw [hkbv, ht0]
                simpa [sentinelByteIdx, ite_eq_right hw0, ite_eq_left hmod, hlog0] using hQ

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi
