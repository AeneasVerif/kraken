/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CscSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CscHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.HalfCoordConj
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.CheckCert
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Csc.Validate`: WP Proofs for CSC Sizing, Validation, Conjugate & Gap (`<= std3`)

Verifies `7` functions of `bwen_csc_checker.h`:
1. `bwen_csc_prob_bytes_size_wp`
2. `bwen_csc_validate_prob_wp` (soundness producing `ValidatedCscProb ps pb M P` with
   `CscMatValid M`)
3. `bwen_csc_half_conj_hi_wp` (`c0_kernel_rfl` reuse of `bwen_half_conj_hi_wp`)
4. `bwen_csc_coord_conj_hi_wp`
5. `bwen_csc_group_is_pure_wp`
6. `bwen_csc_check_work_bytes_wp`
7. `bwen_csc_finalize_gap_wp` (`c0_kernel_rfl` reuse of `bwen_finalize_gap_wp`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Csc.Validate

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.CscChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.CscSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CscHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure Helpers -/

private theorem bv64_toNat_zero : ((0 : BitVec 64)).toNat = 0 := rfl
private theorem bv64_toNat_maxDim : ((1048576 : BitVec 64)).toNat = 1048576 := rfl
private theorem bv64_toNat_infMask :
    ((9218868437227405312 : BitVec 64)).toNat = 9218868437227405312 := rfl
private theorem bv64_and_absMask_toNat (b : BitVec 64) :
    (b &&& (9223372036854775807 : BitVec 64)).toNat = b.toNat % 2 ^ 63 := by
  rw [BitVec.toNat_and, show ((9223372036854775807 : BitVec 64)).toNat = 2 ^ 63 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
private theorem bv32_toNat_two : ((2 : BitVec 32)).toNat = 2 := rfl
private theorem f64ValRat_zero' : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero

private theorem fcmpLeaf_ge_zero_pinf : fcmpLeaf .ge .d ivPInfBits 0#64 = true := by decide
private theorem fcmpLeaf_le_zero_ninf : fcmpLeaf .le .d ivNInfBits 0#64 = true := by decide
private theorem fcmpLeaf_lt_zero_pinf' : fcmpLeaf .lt .d ivPInfBits 0 = false := by decide
private theorem fcmpLeaf_gt_zero_ninf' : fcmpLeaf .gt .d ivNInfBits 0 = false := by decide

private theorem decodeLoBound_cases {b : BitVec 64} {lo : Option Rat}
    (h : decodeLoBound b = some lo) :
    (f64IsFinite b = true ∧ lo = some (f64ValRat b)) ∨ (b = ivNInfBits ∧ lo = none) := by
  unfold decodeLoBound at h
  by_cases hf : f64IsFinite b = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at h; exact Or.inl ⟨hf, h.symm⟩
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · rename_i heq; simp only [Option.some.injEq] at h
      exact Or.inr ⟨beq_iff_eq.mp heq, h.symm⟩
    · cases h

private theorem decodeHiBound_cases {b : BitVec 64} {hi : Option Rat}
    (h : decodeHiBound b = some hi) :
    (f64IsFinite b = true ∧ hi = some (f64ValRat b)) ∨ (b = ivPInfBits ∧ hi = none) := by
  unfold decodeHiBound at h
  by_cases hf : f64IsFinite b = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at h; exact Or.inl ⟨hf, h.symm⟩
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · rename_i heq; simp only [Option.some.injEq] at h
      exact Or.inr ⟨beq_iff_eq.mp heq, h.symm⟩
    · cases h

private theorem decodeHiBound_neg_lo {b : BitVec 64} {lo : Option Rat}
    (h : decodeLoBound b = some lo) :
    decodeHiBound (b ^^^ 0x8000000000000000#64) = some (lo.map (fun l => -l)) := by
  rcases decodeLoBound_cases h with ⟨hf, rfl⟩ | ⟨rfl, rfl⟩
  · unfold decodeHiBound
    have hnf : f64IsFinite (b ^^^ 0x8000000000000000#64) = true := by
      rwa [f64IsFinite_fneg]
    simp only [hnf, ↓reduceIte, f64ValRat_neg, Option.map_some]
  · decide

private theorem f64_not_nan_cases (b : BitVec 64)
    (hnn : ¬((9218868437227405312 : BitVec 64).toNat < (b &&& 9223372036854775807).toNat)) :
    f64IsFinite b = true ∨ b = ivPInfBits ∨ b = ivNInfBits := by
  have hexpLt := f64Exp_lt b
  have hmanLt := f64Mant_lt b
  by_cases hfin : f64Exp b < 2047
  · exact Or.inl ((f64IsFinite_iff_exp_lt b).mpr hfin)
  · right
    have he2047 : f64Exp b = 2047 := by omega
    have hnotLt : ¬(2047 * 2 ^ 52 < (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat) := hnn
    rw [f64AbsBits_eq_exp_mant, he2047] at hnotLt
    have hm0 : f64Mant b = 0 := by omega
    have hdec := f64_toNat_decomp b
    rw [he2047, hm0, Nat.add_zero] at hdec
    cases hs : f64Sign b
    · left; apply BitVec.eq_of_toNat_eq
      rw [hdec, hs]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; rfl
    · right; apply BitVec.eq_of_toNat_eq
      rw [hdec, hs]; simp only [↓reduceIte]; rfl

private theorem lo_hi_decoded_of_checks {lj hj : BitVec 64}
    (hnl : ¬((9218868437227405312 : BitVec 64).toNat < (lj &&& 9223372036854775807).toNat))
    (hnh : ¬((9218868437227405312 : BitVec 64).toNat < (hj &&& 9223372036854775807).toNat))
    (hle : fcmpLeaf .le .d lj hj = true)
    (hlne : fcmpLeaf .eq .d lj 9218868437227405312 = false)
    (hhne : fcmpLeaf .eq .d hj 18442240474082181120 = false) :
    ∃ loO hiO, decodeLoBound lj = some loO ∧ decodeHiBound hj = some hiO ∧
      optBoundLe loO hiO = true := by
  have hlCases : f64IsFinite lj = true ∨ lj = ivNInfBits := by
    rcases f64_not_nan_cases lj hnl with hf | rfl | rfl
    · exact Or.inl hf
    · exfalso
      have h1 := (fcmpLeaf_eq_pinf_iff ivPInfBits).mpr rfl
      exact Bool.false_ne_true (hlne.symm.trans h1)
    · exact Or.inr rfl
  have hhCases : f64IsFinite hj = true ∨ hj = ivPInfBits := by
    rcases f64_not_nan_cases hj hnh with hf | rfl | rfl
    · exact Or.inl hf
    · exact Or.inr rfl
    · exfalso
      have h1 := (fcmpLeaf_eq_ninf_iff ivNInfBits).mpr rfl
      exact Bool.false_ne_true (hhne.symm.trans h1)
  have hiff := (f64_le_of_lo_hi_bounds hlCases hhCases).mp hle
  cases hdl : decodeLoBound lj with
  | none => rw [hdl] at hiff; cases hiff
  | some loO =>
    cases hdh : decodeHiBound hj with
    | none => rw [hdl, hdh] at hiff; cases hiff
    | some hiO => rw [hdl, hdh] at hiff; exact ⟨loO, hiO, rfl, rfl, hiff⟩

private theorem decodeBlockKind_isSome_of_le_two {k : Nat} (hk : k ≤ 2) :
    (decodeBlockKind k).isSome = true := by
  match k with
  | 0 | 1 | 2 => rfl
  | _ + 3 => omega

private theorem bwen2ProbBytesSize_eq_zero_of_bad {n p ng nnz : Nat}
    (hbad : n = 0 ∨ p = 0 ∨ n > bwenMaxDim ∨ p > bwenMaxDim ∨ ng > p ∨ nnz > n * p) :
    bwen2ProbBytesSize n p ng nnz = 0 := by
  unfold bwen2ProbBytesSize
  have hcond : (n == 0 || p == 0 || n > bwenMaxDim || p > bwenMaxDim ||
      ng > p || nnz > n * p) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    rcases hbad with h | h | h | h | h | h <;> simp [h]
  simp only [hcond, ↓reduceIte]

/-! ## 2. `bwen_csc_prob_bytes_size_wp` -/

public theorem bwen_csc_prob_bytes_size_wp (Γ : Env) :
    ∀ xs m Q X, bwenCscProbBytesSizeSpec xs m Q X →
      Func.wp Γ bwen_csc_prob_bytes_size_body xs m Q X := by
  rintro ⟨n, p, ng, nnz, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp bwen_csc_prob_bytes_size_body
  dsimp only [bwenCscProbBytesSizeSpec] at hQ
  sym =>
    fsteps
    · tactic =>
        have h0 : n.toNat = 0 := by rw [show n = 0#64 from by assumption]; rfl
        rw [bwen2ProbBytesSize_eq_zero_of_bad (Or.inl h0)] at hQ; exact hQ
    · tactic =>
        have h0 : p.toNat = 0 := by rw [show p = 0#64 from by assumption]; rfl
        rw [bwen2ProbBytesSize_eq_zero_of_bad (Or.inr (Or.inl h0))] at hQ; exact hQ
    · tactic =>
        have hgt : n.toNat > bwenMaxDim := by
          have : (1048576 : BitVec 64).toNat < n.toNat := by assumption
          rw [bv64_toNat_maxDim] at this; unfold bwenMaxDim; omega
        rw [bwen2ProbBytesSize_eq_zero_of_bad (Or.inr (Or.inr (Or.inl hgt)))] at hQ; exact hQ
    · tactic =>
        have hgt : p.toNat > bwenMaxDim := by
          have : (1048576 : BitVec 64).toNat < p.toNat := by assumption
          rw [bv64_toNat_maxDim] at this; unfold bwenMaxDim; omega
        rw [bwen2ProbBytesSize_eq_zero_of_bad (Or.inr (Or.inr (Or.inr (Or.inl hgt))))] at hQ
        exact hQ
    · tactic =>
        have hgt : ng.toNat > p.toNat := by assumption
        rw [bwen2ProbBytesSize_eq_zero_of_bad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hgt)))))]
          at hQ
        exact hQ
    · tactic =>
        have hn1 : 1 ≤ n.toNat := by
          have hne : n ≠ 0#64 := by assumption
          have : n.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
          omega
        have hnM : n.toNat ≤ bwenMaxDim := by
          have hle : ¬((1048576 : BitVec 64).toNat < n.toNat) := by assumption
          rw [bv64_toNat_maxDim] at hle; unfold bwenMaxDim; omega
        have hpM : p.toNat ≤ bwenMaxDim := by
          have hle : ¬((1048576 : BitVec 64).toNat < p.toNat) := by assumption
          rw [bv64_toNat_maxDim] at hle; unfold bwenMaxDim; omega
        have hnp : n.toNat * p.toNat ≤ bwenMaxDim * bwenMaxDim := Nat.mul_le_mul hnM hpM
        unfold bwenMaxDim at hnp
        have hdiv : n * p / n = p := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_udiv, BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]
          exact Nat.mul_div_cancel_left p.toNat (by omega)
        exact absurd hdiv (by assumption)
    · tactic =>
        have hnM : n.toNat ≤ bwenMaxDim := by
          have hle : ¬((1048576 : BitVec 64).toNat < n.toNat) := by assumption
          rw [bv64_toNat_maxDim] at hle; unfold bwenMaxDim; omega
        have hpM : p.toNat ≤ bwenMaxDim := by
          have hle : ¬((1048576 : BitVec 64).toNat < p.toNat) := by assumption
          rw [bv64_toNat_maxDim] at hle; unfold bwenMaxDim; omega
        have hnp : n.toNat * p.toNat ≤ bwenMaxDim * bwenMaxDim := Nat.mul_le_mul hnM hpM
        unfold bwenMaxDim at hnp
        have hgt : (n * p).toNat < nnz.toNat := by assumption
        rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)] at hgt
        rw [bwen2ProbBytesSize_eq_zero_of_bad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hgt)))))]
          at hQ
        exact hQ
    · tactic =>
        have hn1 : 1 ≤ n.toNat := by
          have hne : n ≠ 0#64 := by assumption
          have : n.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
          omega
        have hp1 : 1 ≤ p.toNat := by
          have hne : p ≠ 0#64 := by assumption
          have : p.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
          omega
        have hnM : n.toNat ≤ bwenMaxDim := by
          have hle : ¬((1048576 : BitVec 64).toNat < n.toNat) := by assumption
          rw [bv64_toNat_maxDim] at hle; unfold bwenMaxDim; omega
        have hpM : p.toNat ≤ bwenMaxDim := by
          have hle : ¬((1048576 : BitVec 64).toNat < p.toNat) := by assumption
          rw [bv64_toNat_maxDim] at hle; unfold bwenMaxDim; omega
        have hngP : ng.toNat ≤ p.toNat := Nat.le_of_not_lt (by assumption)
        have hnp : n.toNat * p.toNat ≤ bwenMaxDim * bwenMaxDim := Nat.mul_le_mul hnM hpM
        have hnnzLe : nnz.toNat ≤ n.toNat * p.toNat := by
          have hle : nnz.toNat ≤ n.toNat * p.toNat % 2 ^ 64 := by assumption
          unfold bwenMaxDim at hnp
          rw [Nat.mod_eq_of_lt (by omega)] at hle; exact hle
        have hngPos : ng.toNat > 0 := by
          have hgt : (0 : BitVec 64).toNat < ng.toNat := by assumption
          rw [bv64_toNat_zero] at hgt; omega
        have hlt := bwen2ProbBytesSize_lt_2_60 n.toNat p.toNat ng.toNat nnz.toNat
        have hsz := bwen2ProbBytesSize_eq_of_valid hn1 hnM hp1 hpM hngP hnnzLe
        simp only [hngPos, ↓reduceIte] at hsz
        have hnnz_4 : (nnz * 4#64).toNat = nnz.toNat * 4 := by
          rw [BitVec.toNat_mul]; have h4 : (4#64 : BitVec 64).toNat = 4 := rfl
          unfold bwenMaxDim at hnp; rw [h4, Nat.mod_eq_of_lt (by omega)]
        have haR : ((nnz * 4 + 7) &&& ~~~(7 : BitVec 64)).toNat = bwenAlign8 (nnz.toNat * 4) := by
          have h := bwenAlign8_bv_eq (nnz * 4#64) (by unfold bwenMaxDim at hnp; rw [hnnz_4]; omega)
          rwa [hnnz_4] at h
        have hng1 : (ng + 1#64).toNat = ng.toNat + 1 := by
          rw [bv64_add_toNat ng 1#64 (by simp; unfold bwenMaxDim at hpM; omega)]; rfl
        have hng1_4 : ((ng + 1#64) * 4#64).toNat = (ng.toNat + 1) * 4 := by
          rw [BitVec.toNat_mul, hng1]; have h4 : (4#64 : BitVec 64).toNat = 4 := rfl
          rw [h4, Nat.mod_eq_of_lt (by unfold bwenMaxDim at hpM; omega)]
        have hng_4 : (ng * 4#64).toNat = ng.toNat * 4 := by
          rw [BitVec.toNat_mul]; have h4 : (4#64 : BitVec 64).toNat = 4 := rfl
          rw [h4, Nat.mod_eq_of_lt (by unfold bwenMaxDim at hpM; omega)]
        have ha1 : (((ng + 1) * 4 + 7) &&& ~~~(7 : BitVec 64)).toNat =
            bwenAlign8 ((ng.toNat + 1) * 4) := by
          have h := bwenAlign8_bv_eq ((ng + 1#64) * 4#64)
            (by rw [hng1_4]; unfold bwenMaxDim at hpM; omega)
          rwa [hng1_4] at h
        have ha2 : ((ng * 4 + 7) &&& ~~~(7 : BitVec 64)).toNat = bwenAlign8 (ng.toNat * 4) := by
          have h := bwenAlign8_bv_eq (ng * 4#64)
            (by rw [hng_4]; unfold bwenMaxDim at hpM; omega)
          rwa [hng_4] at h
        have heq :
            ((64 : BitVec 64) + (p + 1) * 8 + ((nnz * 4 + 7) &&& ~~~7) + nnz * 8 +
              n * 8 + p * 40 + (((ng + 1) * 4 + 7) &&& ~~~7) +
              ((ng * 4 + 7) &&& ~~~7) + ng * 8) =
            BitVec.ofNat 64 (bwen2ProbBytesSize n.toNat p.toNat ng.toNat nnz.toNat) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bwen2ProbBytesSize _ _ _ _ < 2 ^ 64)]
          rw [hsz]; unfold bwen2WireHdrBytes
          unfold bwenMaxDim at hnM hpM hnp
          have haRB : bwenAlign8 (nnz.toNat * 4) ≤ 4 * nnz.toNat + 8 := by
            unfold bwenAlign8; omega
          have ha1B : bwenAlign8 ((ng.toNat + 1) * 4) ≤ 8 * 1048576 + 16 := by
            unfold bwenAlign8; omega
          have ha2B : bwenAlign8 (ng.toNat * 4) ≤ 8 * 1048576 + 16 := by
            unfold bwenAlign8; omega
          have hp1_8 : (((p + 1 : BitVec 64) * 8)).toNat = (p.toNat + 1) * 8 := by
            rw [BitVec.toNat_mul, BitVec.toNat_add]
            change ((p.toNat + 1) % 2 ^ 64 * 8) % 2 ^ 64 = _
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          have hnnz8 : (nnz * (8 : BitVec 64)).toNat = nnz.toNat * 8 := by
            rw [BitVec.toNat_mul]; change (nnz.toNat * 8) % 2 ^ 64 = _
            exact Nat.mod_eq_of_lt (by omega)
          have hn8 : (n * (8 : BitVec 64)).toNat = n.toNat * 8 := by
            rw [BitVec.toNat_mul]; change (n.toNat * 8) % 2 ^ 64 = _
            exact Nat.mod_eq_of_lt (by omega)
          have hp40 : (p * (40 : BitVec 64)).toNat = p.toNat * 40 := by
            rw [BitVec.toNat_mul]; change (p.toNat * 40) % 2 ^ 64 = _
            exact Nat.mod_eq_of_lt (by omega)
          have hng8 : (ng * (8 : BitVec 64)).toNat = ng.toNat * 8 := by
            rw [BitVec.toNat_mul]; change (ng.toNat * 8) % 2 ^ 64 = _
            exact Nat.mod_eq_of_lt (by omega)
          have h64 : (64 : BitVec 64).toNat = 64 := rfl
          simp only [BitVec.toNat_add, haR, ha1, ha2, hp1_8, hnnz8, hn8, hp40, hng8, h64,
            Nat.mod_add_mod]
          exact Nat.mod_eq_of_lt (by omega)
        rw [heq]; exact hQ
    · tactic =>
        have hn1 : 1 ≤ n.toNat := by
          have hne : n ≠ 0#64 := by assumption
          have : n.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
          omega
        have hp1 : 1 ≤ p.toNat := by
          have hne : p ≠ 0#64 := by assumption
          have : p.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
          omega
        have hnM : n.toNat ≤ bwenMaxDim := by
          have hle : ¬((1048576 : BitVec 64).toNat < n.toNat) := by assumption
          rw [bv64_toNat_maxDim] at hle; unfold bwenMaxDim; omega
        have hpM : p.toNat ≤ bwenMaxDim := by
          have hle : ¬((1048576 : BitVec 64).toNat < p.toNat) := by assumption
          rw [bv64_toNat_maxDim] at hle; unfold bwenMaxDim; omega
        have hngP : ng.toNat ≤ p.toNat := Nat.le_of_not_lt (by assumption)
        have hnp : n.toNat * p.toNat ≤ bwenMaxDim * bwenMaxDim := Nat.mul_le_mul hnM hpM
        have hnnzLe : nnz.toNat ≤ n.toNat * p.toNat := by
          have hle : nnz.toNat ≤ n.toNat * p.toNat % 2 ^ 64 := by assumption
          unfold bwenMaxDim at hnp
          rw [Nat.mod_eq_of_lt (by omega)] at hle; exact hle
        have hng0 : ¬(ng.toNat > 0) := by
          have hnot : ¬((0 : BitVec 64).toNat < ng.toNat) := by assumption
          rw [bv64_toNat_zero] at hnot; omega
        have hlt := bwen2ProbBytesSize_lt_2_60 n.toNat p.toNat ng.toNat nnz.toNat
        have hsz := bwen2ProbBytesSize_eq_of_valid hn1 hnM hp1 hpM hngP hnnzLe
        simp only [hng0, ↓reduceIte] at hsz
        have hnnz_4 : (nnz * 4#64).toNat = nnz.toNat * 4 := by
          rw [BitVec.toNat_mul]; have h4 : (4#64 : BitVec 64).toNat = 4 := rfl
          unfold bwenMaxDim at hnp; rw [h4, Nat.mod_eq_of_lt (by omega)]
        have haR : ((nnz * 4 + 7) &&& ~~~(7 : BitVec 64)).toNat = bwenAlign8 (nnz.toNat * 4) := by
          have h := bwenAlign8_bv_eq (nnz * 4#64) (by unfold bwenMaxDim at hnp; rw [hnnz_4]; omega)
          rwa [hnnz_4] at h
        have heq :
            ((64 : BitVec 64) + (p + 1) * 8 + ((nnz * 4 + 7) &&& ~~~7) + nnz * 8 +
              n * 8 + p * 40) =
            BitVec.ofNat 64 (bwen2ProbBytesSize n.toNat p.toNat ng.toNat nnz.toNat) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bwen2ProbBytesSize _ _ _ _ < 2 ^ 64)]
          rw [hsz]; unfold bwen2WireHdrBytes
          unfold bwenMaxDim at hnM hpM hnp
          have haRB : bwenAlign8 (nnz.toNat * 4) ≤ 4 * nnz.toNat + 8 := by
            unfold bwenAlign8; omega
          have hp1_8 : (((p + 1 : BitVec 64) * 8)).toNat = (p.toNat + 1) * 8 := by
            rw [BitVec.toNat_mul, BitVec.toNat_add]
            change ((p.toNat + 1) % 2 ^ 64 * 8) % 2 ^ 64 = _
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          have hnnz8 : (nnz * (8 : BitVec 64)).toNat = nnz.toNat * 8 := by
            rw [BitVec.toNat_mul]; change (nnz.toNat * 8) % 2 ^ 64 = _
            exact Nat.mod_eq_of_lt (by omega)
          have hn8 : (n * (8 : BitVec 64)).toNat = n.toNat * 8 := by
            rw [BitVec.toNat_mul]; change (n.toNat * 8) % 2 ^ 64 = _
            exact Nat.mod_eq_of_lt (by omega)
          have hp40 : (p * (40 : BitVec 64)).toNat = p.toNat * 40 := by
            rw [BitVec.toNat_mul]; change (p.toNat * 40) % 2 ^ 64 = _
            exact Nat.mod_eq_of_lt (by omega)
          have h64 : (64 : BitVec 64).toNat = 64 := rfl
          simp only [BitVec.toNat_add, haR, hp1_8, hnnz8, hn8, hp40, h64,
            Nat.mod_add_mod]
          exact Nat.mod_eq_of_lt (by omega)
        rw [heq]; exact hQ

/-! ## 3. `bwen_csc_validate_prob_wp` (Soundness) -/

private theorem build_validated_csc_prob {ps : BwenCscProbStruct} {pb : CscProbBufs}
    (hn1 : 1 ≤ ps.n.toNat) (hnM : ps.n.toNat ≤ bwenMaxDim)
    (hp1 : 1 ≤ ps.p.toNat) (hpM : ps.p.toNat ≤ bwenMaxDim)
    (hngLe : ps.nGroups.toNat ≤ ps.p.toNat)
    (hnnzLe : ps.nnz.toNat ≤ ps.n.toNat * ps.p.toNat)
    (hpColNe : ps.pColPtr ≠ 0#64) (hpRowNe : ps.pRowIdx ≠ 0#64) (hpValNe : ps.pVals ≠ 0#64)
    (hpYNe : ps.pY ≠ 0#64) (hpLpNe : ps.pLamPos ≠ 0#64) (hpLnNe : ps.pLamNeg ≠ 0#64)
    (hpRhoNe : ps.pRho ≠ 0#64) (hpLoNe : ps.pLo ≠ 0#64) (hpHiNe : ps.pHi ≠ 0#64)
    (hpGrpNe : ps.nGroups.toNat > 0 →
      ps.pGroupPtr ≠ 0#64 ∧ ps.pGroupKind ≠ 0#64 ∧ ps.pGroupW ≠ 0#64)
    (hcolL : pb.colPtrWs.length = ps.p.toNat + 1)
    (hrowL : pb.rowIdxWs.length = ps.nnz.toNat)
    (hvalL : pb.valsWs.length = ps.nnz.toNat)
    (hyL : pb.yWs.length = ps.n.toNat)
    (hlpL : pb.lpWs.length = ps.p.toNat) (hlnL : pb.lnWs.length = ps.p.toNat)
    (hrhoL : pb.rhoWs.length = ps.p.toNat) (hloL : pb.loWs.length = ps.p.toNat)
    (hhiL : pb.hiWs.length = ps.p.toNat)
    (hgL : ps.nGroups.toNat > 0 →
      pb.gPtrWs.length = ps.nGroups.toNat + 1 ∧
      pb.gKindWs.length = ps.nGroups.toNat ∧ pb.gWws.length = ps.nGroups.toNat)
    (hPtr0 : (pb.colPtrWs.getD 0 0#64).toNat = 0)
    (hPtrLast : (pb.colPtrWs.getD ps.p.toNat 0#64).toNat = ps.nnz.toNat)
    (hY : ∀ i : Fin ps.n.toNat, f64IsFinite (pb.yWs.getD i.val 0#64) = true)
    (hCol : ∀ j : Fin ps.p.toNat,
      let c0 := (pb.colPtrWs.getD j.val 0#64).toNat
      let c1 := (pb.colPtrWs.getD (j.val + 1) 0#64).toNat
      c0 ≤ c1 ∧ c1 ≤ ps.nnz.toNat ∧
      (∀ k : Fin ps.nnz.toNat, c0 ≤ k.val → k.val < c1 →
        (pb.rowIdxWs.getD k.val 0#32).toNat < ps.n.toNat ∧
        (c0 < k.val →
          (pb.rowIdxWs.getD (k.val - 1) 0#32).toNat < (pb.rowIdxWs.getD k.val 0#32).toNat) ∧
        f64IsFinite (pb.valsWs.getD k.val 0#64) = true) ∧
      f64IsFinite (pb.lpWs.getD j.val 0#64) = true ∧
      0 ≤ f64ValRat (pb.lpWs.getD j.val 0#64) ∧
      f64IsFinite (pb.lnWs.getD j.val 0#64) = true ∧
      0 ≤ f64ValRat (pb.lnWs.getD j.val 0#64) ∧
      f64IsFinite (pb.rhoWs.getD j.val 0#64) = true ∧
      0 ≤ f64ValRat (pb.rhoWs.getD j.val 0#64) ∧
      ∃ loO hiO, decodeLoBound (pb.loWs.getD j.val 0#64) = some loO ∧
        decodeHiBound (pb.hiWs.getD j.val 0#64) = some hiO ∧ optBoundLe loO hiO = true)
    (hGrp : ps.nGroups.toNat > 0 →
      (pb.gPtrWs.getD 0 0#32).toNat = 0 ∧
      (pb.gPtrWs.getD ps.nGroups.toNat 0#32).toNat = ps.p.toNat ∧
      ∀ g : Fin ps.nGroups.toNat,
        (pb.gPtrWs.getD g.val 0#32).toNat < (pb.gPtrWs.getD (g.val + 1) 0#32).toNat ∧
        (pb.gPtrWs.getD (g.val + 1) 0#32).toNat ≤ ps.p.toNat ∧
        (pb.gKindWs.getD g.val 0#32).toNat ≤ 2 ∧
        f64IsFinite (pb.gWws.getD g.val 0#64) = true ∧
        0 ≤ f64ValRat (pb.gWws.getD g.val 0#64)) :
    ∃ (M : CscMat) (P : UnifiedProb), ValidatedCscProb ps pb M P := by
  let M : CscMat := {
    n := ps.n.toNat
    p := ps.p.toNat
    nnz := ps.nnz.toNat
    colPtr := fun j => (pb.colPtrWs.getD j.val 0#64).toNat
    rowIdx := fun k => (pb.rowIdxWs.getD k.val 0#32).toNat
    valsBits := fun k => pb.valsWs.getD k.val 0#64 }
  have hRowLt : ∀ k : Fin M.nnz, M.rowIdx k < M.n ∧ f64IsFinite (M.valsBits k) = true := by
    have hcov : ∀ j : Nat, j ≤ ps.p.toNat →
        ∀ k : Fin M.nnz, k.val < (pb.colPtrWs.getD j 0#64).toNat →
          M.rowIdx k < M.n ∧ f64IsFinite (M.valsBits k) = true := by
      intro j
      induction j with
      | zero => intro _ k hk; rw [hPtr0] at hk; omega
      | succ j ih =>
        intro hj k hk
        have hc := hCol ⟨j, by omega⟩
        by_cases hprev : k.val < (pb.colPtrWs.getD j 0#64).toNat
        · exact ih (by omega) k hprev
        · have hkr := hc.2.2.1 k (by dsimp only at *; omega) hk
          exact ⟨hkr.1, hkr.2.2⟩
    intro k
    exact hcov ps.p.toNat (Nat.le_refl _) k (by rw [hPtrLast]; exact k.isLt)
  have hHad : ∀ (j : Fin M.p) (k : Nat) (hk1 : k + 1 < M.nnz),
      M.colPtr j.castSucc ≤ k → k + 1 < M.colPtr j.succ →
      M.rowIdx ⟨k, by omega⟩ < M.rowIdx ⟨k + 1, hk1⟩ := by
    intro j k hk1 hlo hhi
    have hc := hCol j
    have hkr := hc.2.2.1 ⟨k + 1, hk1⟩ (by dsimp only [M, Fin.val_castSucc] at hlo ⊢; omega) hhi
    exact hkr.2.1 (by dsimp only [M, Fin.val_castSucc] at hlo ⊢; omega)
  have hMval : CscMatValid M := {
    ptr0 := hPtr0
    ptrLast := hPtrLast
    ptrMono := fun j => (hCol j).1
    rowLt := fun k => (hRowLt k).1
    rowStrict := csc_rowStrict_of_adj hHad
    valsFinite := fun k => (hRowLt k).2 }
  let ng := ps.nGroups.toNat
  let effNg := if ng == 0 then 1 else ng
  let gPtrFn : Fin (effNg + 1) → Nat := fun k =>
    if ng == 0 then (if k.val == 0 then 0 else ps.p.toNat)
    else (pb.gPtrWs.getD k.val 0#32).toNat
  let gKindFn : Fin effNg → BlockKind := fun g =>
    if ng == 0 then .bwen
    else (decodeBlockKind (pb.gKindWs.getD g.val 0#32).toNat).getD .bwen
  let gWFn : Fin effNg → Rat := fun g =>
    if ng == 0 then 0 else f64ValRat (pb.gWws.getD g.val 0#64)
  have hLoDec : ∀ j : Fin ps.p.toNat,
      ∃ loO, decodeLoBound (pb.loWs.getD j.val 0#64) = some loO := fun j => by
    obtain ⟨loO, _, h1, _, _⟩ := (hCol j).2.2.2.2.2.2.2.2.2; exact ⟨loO, h1⟩
  have hHiDec : ∀ j : Fin ps.p.toNat,
      ∃ hiO, decodeHiBound (pb.hiWs.getD j.val 0#64) = some hiO := fun j => by
    obtain ⟨_, hiO, _, h2, _⟩ := (hCol j).2.2.2.2.2.2.2.2.2; exact ⟨hiO, h2⟩
  let P : UnifiedProb := {
    n := ps.n.toNat
    p := ps.p.toNat
    ng := ng
    hn := ⟨hn1, hnM⟩
    hp := ⟨hp1, hpM⟩
    hng := hngLe
    X := fun i j => cscEntry M i j
    y := fun i => f64ValRat (pb.yWs.getD i.val 0#64)
    lamPos := fun j => f64ValRat (pb.lpWs.getD j.val 0#64)
    lamNeg := fun j => f64ValRat (pb.lnWs.getD j.val 0#64)
    rho := fun j => f64ValRat (pb.rhoWs.getD j.val 0#64)
    lo := fun j => (decodeLoBound (pb.loWs.getD j.val 0#64)).getD none
    hi := fun j => (decodeHiBound (pb.hiWs.getD j.val 0#64)).getD none
    hlamPos := fun j => (hCol j).2.2.2.2.1
    hlamNeg := fun j => (hCol j).2.2.2.2.2.2.1
    hrho := fun j => (hCol j).2.2.2.2.2.2.2.2.1
    hbox := fun j => by
      obtain ⟨loO, hiO, h1, h2, h3⟩ := (hCol j).2.2.2.2.2.2.2.2.2
      simp only [h1, h2, Option.getD_some]; exact h3
    gPtr := gPtrFn
    gKind := gKindFn
    gWeight := gWFn
    hgPtr0 := by
      dsimp only [gPtrFn]
      by_cases h0 : ng = 0
      · simp [h0]
      · have hnb : (ng == 0) = false := beq_false_of_ne h0
        simp only [hnb, Bool.false_eq_true, ↓reduceIte]; exact (hGrp (by omega)).1
    hgPtrLast := by
      dsimp only [gPtrFn]
      by_cases h0 : ng = 0
      · simp [h0]
      · have hnb : (ng == 0) = false := beq_false_of_ne h0
        simp only [hnb, Bool.false_eq_true, ↓reduceIte]; exact (hGrp (by omega)).2.1
    hgPtrMono := fun g => by
      dsimp only [gPtrFn]
      by_cases h0 : ng = 0
      · have hg0 : g.val = 0 := by
          have := g.isLt; simp only [h0, beq_self_eq_true, ↓reduceIte] at this; omega
        simp [h0, hg0]; omega
      · have hnb : (ng == 0) = false := beq_false_of_ne h0
        have hglt : g.val < ng := by
          have := g.isLt; simp only [hnb, Bool.false_eq_true, ↓reduceIte] at this; omega
        simp only [hnb, Bool.false_eq_true, ↓reduceIte]
        exact ((hGrp (by omega)).2.2 ⟨g.val, hglt⟩).1
    hgWeight := fun g => by
      dsimp only [gWFn]
      by_cases h0 : ng = 0
      · simp [h0]
      · have hnb : (ng == 0) = false := beq_false_of_ne h0
        have hglt : g.val < ng := by
          have := g.isLt; simp only [hnb, Bool.false_eq_true, ↓reduceIte] at this; omega
        simp only [hnb, Bool.false_eq_true, ↓reduceIte]
        exact ((hGrp (by omega)).2.2 ⟨g.val, hglt⟩).2.2.2.2 }
  refine ⟨M, P, {
    hn := rfl, hp := rfl, hng := rfl, hnnz := rfl, hMn := rfl, hMp := rfl, hnnzLe := hnnzLe
    hMval := hMval
    hpColNe := hpColNe, hpRowNe := hpRowNe, hpValNe := hpValNe
    hpYNe := hpYNe, hpLpNe := hpLpNe, hpLnNe := hpLnNe
    hpRhoNe := hpRhoNe, hpLoNe := hpLoNe, hpHiNe := hpHiNe, hpGrpNe := hpGrpNe
    hcolL := hcolL, hrowL := hrowL, hvalL := hvalL, hyL := hyL
    hlpL := hlpL, hlnL := hlnL, hrhoL := hrhoL, hloL := hloL, hhiL := hhiL, hgL := hgL
    hColEq := fun _ => rfl, hRowValEq := fun _ => ⟨rfl, rfl⟩
    hX := fun _ _ _ _ => rfl
    hY := fun i => ⟨hY i, rfl⟩
    hC := fun j => by
      have hc := hCol j
      obtain ⟨loO, hiO, h1, h2, _⟩ := hc.2.2.2.2.2.2.2.2.2
      exact ⟨hc.2.2.2.1, rfl, hc.2.2.2.2.2.1, rfl, hc.2.2.2.2.2.2.2.1, rfl,
        by dsimp only [P]; rw [h1, Option.getD_some],
        by dsimp only [P]; rw [h2, Option.getD_some]⟩
    hGpos := fun hngPos => by
      dsimp only [P] at hngPos
      have hnb : (ng == 0) = false := beq_false_of_ne (by omega)
      refine ⟨fun k => by dsimp only [P, gPtrFn]; simp only [hnb, Bool.false_eq_true, ↓reduceIte],
        fun g => ?_⟩
      have hglt : g.val < ng := by
        have := g.isLt; unfold UnifiedProb.effNg at this
        simp only [P, hnb, Bool.false_eq_true, ↓reduceIte] at this; omega
      have hgg := (hGrp hngPos).2.2 ⟨g.val, hglt⟩
      have hsom := decodeBlockKind_isSome_of_le_two hgg.2.2.1
      cases hdk : decodeBlockKind (pb.gKindWs.getD g.val 0#32).toNat with
      | none => rw [hdk] at hsom; cases hsom
      | some bk =>
        dsimp only [P, gKindFn, gWFn]
        simp only [hnb, Bool.false_eq_true, ↓reduceIte, hdk, Option.getD_some]
        exact ⟨trivial, hgg.2.2.2.1, trivial⟩
    hGzero := fun hng0 => by
      dsimp only [P] at hng0
      have h0b : (ng == 0) = true := beq_iff_eq.mpr hng0
      refine ⟨by dsimp only [P, gPtrFn]; simp [h0b],
        by dsimp only [P, gPtrFn, UnifiedProb.effNg]; simp [h0b],
        fun g => by dsimp only [P, gKindFn, gWFn]; simp [h0b]⟩ }⟩

private def ValidateColProp (pb : CscProbBufs) (n nnz j : Nat) : Prop :=
  let c0 := (pb.colPtrWs.getD j 0#64).toNat
  let c1 := (pb.colPtrWs.getD (j + 1) 0#64).toNat
  c0 ≤ c1 ∧ c1 ≤ nnz ∧
  (∀ k : Fin nnz, c0 ≤ k.val → k.val < c1 →
    (pb.rowIdxWs.getD k.val 0#32).toNat < n ∧
    (c0 < k.val →
      (pb.rowIdxWs.getD (k.val - 1) 0#32).toNat < (pb.rowIdxWs.getD k.val 0#32).toNat) ∧
    f64IsFinite (pb.valsWs.getD k.val 0#64) = true) ∧
  f64IsFinite (pb.lpWs.getD j 0#64) = true ∧
  0 ≤ f64ValRat (pb.lpWs.getD j 0#64) ∧
  f64IsFinite (pb.lnWs.getD j 0#64) = true ∧
  0 ≤ f64ValRat (pb.lnWs.getD j 0#64) ∧
  f64IsFinite (pb.rhoWs.getD j 0#64) = true ∧
  0 ≤ f64ValRat (pb.rhoWs.getD j 0#64) ∧
  ∃ loO hiO, decodeLoBound (pb.loWs.getD j 0#64) = some loO ∧
    decodeHiBound (pb.hiWs.getD j 0#64) = some hiO ∧ optBoundLe loO hiO = true

private c0_subexpr! validateCscAfterHdrSub from bwen_csc_validate_prob_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_jnz 1, jnzF]

private c0_subexpr! validateCscLoop2Sub from validateCscAfterHdrSub at
  [to_jnz 1, jnzF, to_jnz 1, jnzF, to_group 1, body 0, to_jnz 1, jnzF]

private c0_subexpr! validateCscGroupsSub from validateCscLoop2Sub at
  [to_group 1, body 0, to_jnz 1, jnzF]

private theorem validate_csc_groups_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr : BitVec 64} {ps : BwenCscProbStruct} {pb : CscProbBufs}
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hm : (CscProbMem probPtr ps pb ⋆ R) mem)
    (hn1 : 1 ≤ ps.n.toNat) (hnM : ps.n.toNat ≤ bwenMaxDim)
    (hp1 : 1 ≤ ps.p.toNat) (hpM : ps.p.toNat ≤ bwenMaxDim)
    (hnnzLe : ps.nnz.toNat ≤ ps.n.toNat * ps.p.toNat)
    (hpColNe : ps.pColPtr ≠ 0#64) (hpRowNe : ps.pRowIdx ≠ 0#64) (hpValNe : ps.pVals ≠ 0#64)
    (hpYNe : ps.pY ≠ 0#64) (hpLpNe : ps.pLamPos ≠ 0#64) (hpLnNe : ps.pLamNeg ≠ 0#64)
    (hpRhoNe : ps.pRho ≠ 0#64) (hpLoNe : ps.pLo ≠ 0#64) (hpHiNe : ps.pHi ≠ 0#64)
    (hcolL : pb.colPtrWs.length = ps.p.toNat + 1)
    (hrowL : pb.rowIdxWs.length = ps.nnz.toNat)
    (hvalL : pb.valsWs.length = ps.nnz.toNat) (hyL : pb.yWs.length = ps.n.toNat)
    (hlpL : pb.lpWs.length = ps.p.toNat) (hlnL : pb.lnWs.length = ps.p.toNat)
    (hrhoL : pb.rhoWs.length = ps.p.toNat) (hloL : pb.loWs.length = ps.p.toNat)
    (hhiL : pb.hiWs.length = ps.p.toNat)
    (hgL : ps.nGroups.toNat > 0 → ps.nGroups.toNat ≤ ps.p.toNat →
      pb.gPtrWs.length = ps.nGroups.toNat + 1 ∧
      pb.gKindWs.length = ps.nGroups.toNat ∧ pb.gWws.length = ps.nGroups.toNat)
    (hPtr0 : (pb.colPtrWs.getD 0 0#64).toNat = 0)
    (hPtrLast : (pb.colPtrWs.getD ps.p.toNat 0#64).toNat = ps.nnz.toNat)
    (hYAll : ∀ i : Fin ps.n.toNat, f64IsFinite (pb.yWs.getD i.val 0#64) = true)
    (hColAll : ∀ j : Fin ps.p.toNat, ValidateColProp pb ps.n.toNat ps.nnz.toNat j.val)
    (hQ : ∀ ok : Bool,
      (ok = true → ∃ (M : CscMat) (P : UnifiedProb), ValidatedCscProb ps pb M P) →
      Q (ok, ()) mem) :
    wp Γ Q X (validateCscGroupsSub probPtr ps.p) mem := by
  unfold validateCscGroupsSub
  have hFalse : Q (false, ()) mem := hQ false (fun h => nomatch h)
  unfold CscProbMem BwenCscProbMem BwenCscProbStruct.toWords at hm
  obtain ⟨Rsh, hRshDef⟩ : ∃ Rsh : Mem 64 → Prop, Rsh = Shield (
      array64 ps.pColPtr pb.colPtrWs ⋆ array (t := i32) ps.pRowIdx pb.rowIdxWs ⋆
      array64 ps.pVals pb.valsWs ⋆ array64 ps.pY pb.yWs ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆ R) := ⟨_, rfl⟩
  have hmU : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.nnz, ps.pColPtr, ps.pRowIdx,
      ps.pVals, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi,
      ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      (if ps.nGroups = 0#64 then emp
       else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
            array (t := i32) ps.pGroupKind pb.gKindWs ⋆
            array64 ps.pGroupW pb.gWws) ⋆ Rsh) mem := by
    rw [hRshDef]; unfold Shield; exact sep_cast hm (by ac_rfl)
  clear hRshDef hm
  by_cases hng0 : ps.nGroups = 0#64
  · have hngN0 : ps.nGroups.toNat = 0 := by rw [hng0]; rfl
    sym =>
      fsteps
      tactic =>
        exact hQ true fun _ =>
          build_validated_csc_prob hn1 hnM hp1 hpM (by omega) hnnzLe
            hpColNe hpRowNe hpValNe hpYNe hpLpNe hpLnNe hpRhoNe hpLoNe hpHiNe
            (fun h => by omega) hcolL hrowL hvalL hyL hlpL hlnL hrhoL hloL hhiL
            (fun h => by omega) hPtr0 hPtrLast hYAll hColAll (fun h => by omega)
  · have hngPos : ps.nGroups.toNat > 0 := by
      have : ps.nGroups.toNat ≠ 0 := fun h => hng0 (BitVec.eq_of_toNat_eq h); omega
    simp only [hng0, ↓reduceIte] at hmU
    sym =>
      fsteps
      all_goals ftactic => try exact hFalse
      ftactic =>
        have hngLe : ps.nGroups.toNat ≤ ps.p.toNat := Nat.le_of_not_lt (by assumption)
        obtain ⟨hgpL, hgkL, hgwL⟩ := hgL hngPos hngLe
        sym =>
          fsteps
          all_goals ftactic => try exact hFalse
          ftactic =>
            have hg0Eq : (pb.gPtrWs.getD 0 0#32).toNat = 0 := by
              have h0 : BitVec.setWidth 64 (pb.gPtrWs[0]'(by omega)) = 0#64 := by assumption
              have h0n := congrArg BitVec.toNat h0
              rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 (by omega) rfl] at h0n
              exact h0n
            refine wp_loop_inv_same (ts := [i64])
              (fun (g, ()) => g.toNat ≤ ps.nGroups.toNat ∧
                ∀ k : Fin ps.nGroups.toNat, k.val < g.toNat →
                  (pb.gPtrWs.getD k.val 0#32).toNat <
                    (pb.gPtrWs.getD (k.val + 1) 0#32).toNat ∧
                  (pb.gPtrWs.getD (k.val + 1) 0#32).toNat ≤ ps.p.toNat ∧
                  (pb.gKindWs.getD k.val 0#32).toNat ≤ 2 ∧
                  f64IsFinite (pb.gWws.getD k.val 0#64) = true ∧
                  0 ≤ f64ValRat (pb.gWws.getD k.val 0#64))
              (fun (g, ()) => ps.nGroups.toNat - g.toNat)
              (fun Jg hJg => by
                sym => fsteps; tactic => exact ⟨Nat.zero_le _, fun _ h => by simp at h⟩)
              (fun Jg (g, ()) ⟨hgLe, hgInv⟩ ihg => ?_)
            sym =>
              fsteps
              all_goals ftactic => try exact hFalse
              · tactic =>
                  have hgLt : g.toNat < ps.nGroups.toNat := by assumption
                  have hg1 := bv64_add1_toNat g (by unfold bwenMaxDim at hpM; omega)
                  rw [hg1]; omega
              · tactic =>
                  have hgLt : g.toNat < ps.nGroups.toNat := by assumption
                  have hg1 := bv64_add1_toNat g (by unfold bwenMaxDim at hpM; omega)
                  refine ⟨by rw [hg1]; omega, fun k hk => ?_⟩
                  rw [hg1] at hk
                  by_cases hkg : k.val = g.toNat
                  · have h0 := getElem_eq_getD pb.gPtrWs 0#32
                      (i := g.toNat) (j := k.val) (by omega) hkg.symm
                    have h1 := getElem_eq_getD pb.gPtrWs 0#32
                      (i := g.toNat + 1) (j := k.val + 1) (by omega) (by omega)
                    have hkW := getElem_eq_getD pb.gKindWs 0#32
                      (i := g.toNat) (j := k.val) (by omega) hkg.symm
                    have hwW := getElem_eq_getD pb.gWws 0#64
                      (i := g.toNat) (j := k.val) (by omega) hkg.symm
                    have hltG : (pb.gPtrWs.getD k.val 0#32).toNat <
                        (pb.gPtrWs.getD (k.val + 1) 0#32).toNat := by
                      have h : (BitVec.setWidth 64 (pb.gPtrWs[g.toNat]'(by omega))).toNat <
                          (BitVec.setWidth 64 (pb.gPtrWs[g.toNat + 1]'(by omega))).toNat :=
                        by assumption
                      rwa [setWidth64_toNat_32, setWidth64_toNat_32, h0, h1] at h
                    have hleP : (pb.gPtrWs.getD (k.val + 1) 0#32).toNat ≤ ps.p.toNat := by
                      rw [← h1]; assumption
                    have hkd2 : (pb.gKindWs.getD k.val 0#32).toNat ≤ 2 := by
                      rw [← hkW]; assumption
                    have hgwF : f64IsFinite (pb.gWws.getD k.val 0#64) = true := by
                      rw [← hwW]; exact (f64IsFinite_iff_expMask _).mpr (by assumption)
                    have hgwNN : 0 ≤ f64ValRat (pb.gWws.getD k.val 0#64) :=
                      (fcmpLeaf_ge_zero_iff hgwF).mp (by rw [← hwW]; assumption)
                    exact ⟨hltG, hleP, hkd2, hgwF, hgwNN⟩
                  · exact hgInv k (by omega)
              · fsteps
                all_goals ftactic => try exact hFalse
                tactic =>
                  have hgLast : (pb.gPtrWs.getD ps.nGroups.toNat 0#32).toNat = ps.p.toNat := by
                    have hL : BitVec.setWidth 64 (pb.gPtrWs[ps.nGroups.toNat]'(by omega)) =
                        ps.p := by assumption
                    have hLn := congrArg BitVec.toNat hL
                    rw [setWidth64_toNat_32,
                      getElem_eq_getD pb.gPtrWs 0#32 (by omega) rfl] at hLn
                    exact hLn
                  exact hQ true fun _ =>
                    build_validated_csc_prob hn1 hnM hp1 hpM hngLe hnnzLe
                      hpColNe hpRowNe hpValNe hpYNe hpLpNe hpLnNe hpRhoNe hpLoNe hpHiNe
                      (fun _ => ⟨by assumption, by assumption, by assumption⟩)
                      hcolL hrowL hvalL hyL hlpL hlnL hrhoL hloL hhiL
                      (fun _ => ⟨hgpL, hgkL, hgwL⟩) hPtr0 hPtrLast hYAll hColAll
                      (fun _ => ⟨hg0Eq, hgLast, fun k => hgInv k (by omega)⟩)

private theorem validate_csc_loop2_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr : BitVec 64} {ps : BwenCscProbStruct} {pb : CscProbBufs}
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hm : (CscProbMem probPtr ps pb ⋆ R) mem)
    (hn1 : 1 ≤ ps.n.toNat) (hnM : ps.n.toNat ≤ bwenMaxDim)
    (hp1 : 1 ≤ ps.p.toNat) (hpM : ps.p.toNat ≤ bwenMaxDim)
    (hnnzLe : ps.nnz.toNat ≤ ps.n.toNat * ps.p.toNat)
    (hpColNe : ps.pColPtr ≠ 0#64) (hpRowNe : ps.pRowIdx ≠ 0#64) (hpValNe : ps.pVals ≠ 0#64)
    (hpYNe : ps.pY ≠ 0#64) (hpLpNe : ps.pLamPos ≠ 0#64) (hpLnNe : ps.pLamNeg ≠ 0#64)
    (hpRhoNe : ps.pRho ≠ 0#64) (hpLoNe : ps.pLo ≠ 0#64) (hpHiNe : ps.pHi ≠ 0#64)
    (hcolL : pb.colPtrWs.length = ps.p.toNat + 1)
    (hrowL : pb.rowIdxWs.length = ps.nnz.toNat)
    (hvalL : pb.valsWs.length = ps.nnz.toNat) (hyL : pb.yWs.length = ps.n.toNat)
    (hlpL : pb.lpWs.length = ps.p.toNat) (hlnL : pb.lnWs.length = ps.p.toNat)
    (hrhoL : pb.rhoWs.length = ps.p.toNat) (hloL : pb.loWs.length = ps.p.toNat)
    (hhiL : pb.hiWs.length = ps.p.toNat)
    (hgL : ps.nGroups.toNat > 0 → ps.nGroups.toNat ≤ ps.p.toNat →
      pb.gPtrWs.length = ps.nGroups.toNat + 1 ∧
      pb.gKindWs.length = ps.nGroups.toNat ∧ pb.gWws.length = ps.nGroups.toNat)
    (hPtr0 : (pb.colPtrWs.getD 0 0#64).toNat = 0)
    (hPtrLast : (pb.colPtrWs.getD ps.p.toNat 0#64).toNat = ps.nnz.toNat)
    (hYAll : ∀ i : Fin ps.n.toNat, f64IsFinite (pb.yWs.getD i.val 0#64) = true)
    (hQ : ∀ ok : Bool,
      (ok = true → ∃ (M : CscMat) (P : UnifiedProb), ValidatedCscProb ps pb M P) →
      Q (ok, ()) mem) :
    wp Γ Q X (validateCscLoop2Sub probPtr ps.n ps.p ps.nnz) mem := by
  unfold validateCscLoop2Sub
  have hFalse : Q (false, ()) mem := hQ false (fun h => nomatch h)
  have hnp : ps.n.toNat * ps.p.toNat ≤ bwenMaxDim * bwenMaxDim := Nat.mul_le_mul hnM hpM
  have hmOrig := hm
  unfold CscProbMem BwenCscProbMem BwenCscProbStruct.toWords at hm
  obtain ⟨Rsh, hRshDef⟩ : ∃ Rsh : Mem 64 → Prop, Rsh = Shield (
      array64 ps.pY pb.yWs ⋆
      (if ps.nGroups = 0#64 then emp
       else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
            array (t := i32) ps.pGroupKind pb.gKindWs ⋆
            array64 ps.pGroupW pb.gWws) ⋆ R) := ⟨_, rfl⟩
  have hmU : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.nnz, ps.pColPtr, ps.pRowIdx,
      ps.pVals, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi,
      ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array64 ps.pColPtr pb.colPtrWs ⋆ array (t := i32) ps.pRowIdx pb.rowIdxWs ⋆
      array64 ps.pVals pb.valsWs ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆ Rsh) mem := by
    rw [hRshDef]; unfold Shield; exact sep_cast hm (by ac_rfl)
  clear hRshDef hm
  refine wp_loop_inv_same (ts := [i64])
    (fun (j, ()) => j.toNat ≤ ps.p.toNat ∧
      ∀ c : Fin ps.p.toNat, c.val < j.toNat →
        ValidateColProp pb ps.n.toNat ps.nnz.toNat c.val)
    (fun (j, ()) => ps.p.toNat - j.toNat)
    (fun J2 hJ2 => by sym => fsteps; tactic => exact ⟨Nat.zero_le _, fun _ h => by simp at h⟩)
    (fun J2 (j, ()) ⟨hjLe, hColInv⟩ ih2 => ?_)
  sym =>
    fstep; fstep
    · fsteps
      all_goals ftactic => try exact hFalse
      ftactic =>
        have hjLt : j.toNat < ps.p.toNat := by assumption
        have hj1 := bv64_add1_toNat j (by unfold bwenMaxDim at hpM; omega)
        have hc0 := getElem_eq_getD pb.colPtrWs 0#64 (i := j.toNat) (j := j.toNat) (by omega) rfl
        have hc1 := getElem_eq_getD pb.colPtrWs 0#64
          (i := j.toNat + 1) (j := j.toNat + 1) (by omega) rfl
        let c0W := pb.colPtrWs[j.toNat]'(by omega)
        let c1W := pb.colPtrWs[j.toNat + 1]'(by omega)
        have hc0Le1 : c0W.toNat ≤ c1W.toNat := Nat.le_of_not_lt (by assumption)
        have hc1LeN : c1W.toNat ≤ ps.nnz.toNat := Nat.le_of_not_lt (by assumption)
        refine wp_loop_inv_same (ts := [i64])
          (fun (k, ()) => c0W.toNat ≤ k.toNat ∧ k.toNat ≤ c1W.toNat ∧
            ∀ t : Fin ps.nnz.toNat, c0W.toNat ≤ t.val → t.val < k.toNat →
              (pb.rowIdxWs.getD t.val 0#32).toNat < ps.n.toNat ∧
              (c0W.toNat < t.val →
                (pb.rowIdxWs.getD (t.val - 1) 0#32).toNat <
                  (pb.rowIdxWs.getD t.val 0#32).toNat) ∧
              f64IsFinite (pb.valsWs.getD t.val 0#64) = true)
          (fun (k, ()) => c1W.toNat - k.toNat)
          (fun Jk hJk => by
            sym =>
              fsteps
              tactic =>
                exact ⟨Nat.le_refl _, hc0Le1, fun _ h1 h2 => by dsimp only [c0W] at h1; omega⟩)
          (fun Jk (k, ()) ⟨hkGe, hkLe, hkInv⟩ ihk => ?_)
        sym =>
          fsteps
          all_goals ftactic => try exact hFalse
          · tactic =>
              have hkLt : k.toNat < c1W.toNat := by assumption
              unfold bwenMaxDim at hnp
              have hk1 := bv64_add1_toNat k (by omega)
              rw [hk1]; omega
          · tactic =>
              have hkLt : k.toNat < c1W.toNat := by assumption
              unfold bwenMaxDim at hnp
              have hk1 := bv64_add1_toNat k (by omega)
              refine ⟨by rw [hk1]; omega, by rw [hk1]; omega, fun t ht1 ht2 => ?_⟩
              rw [hk1] at ht2
              by_cases htk : t.val = k.toNat
              · have hrk := getElem_eq_getD pb.rowIdxWs 0#32
                  (i := k.toNat) (j := t.val) (by omega) htk.symm
                have hrp := getElem_eq_getD pb.rowIdxWs 0#32
                  (i := k.toNat - 1) (j := t.val - 1) (by omega) (by omega)
                have hvk := getElem_eq_getD pb.valsWs 0#64
                  (i := k.toNat) (j := t.val) (by omega) htk.symm
                have hrLt : (pb.rowIdxWs.getD t.val 0#32).toNat < ps.n.toNat := by
                  rw [← hrk]; assumption
                have hPrev : (pb.rowIdxWs.getD (t.val - 1) 0#32).toNat <
                    (pb.rowIdxWs.getD t.val 0#32).toNat := by
                  rw [← hrp, ← hrk]; assumption
                have hvF : f64IsFinite (pb.valsWs.getD t.val 0#64) = true := by
                  rw [← hvk]; exact (f64IsFinite_iff_expMask _).mpr (by assumption)
                exact ⟨hrLt, fun _ => hPrev, hvF⟩
              · exact hkInv t ht1 (by omega)
          · tactic =>
              have hkLt : k.toNat < c1W.toNat := by assumption
              unfold bwenMaxDim at hnp
              have hk1 := bv64_add1_toNat k (by omega)
              rw [hk1]; omega
          · tactic =>
              have hkLt : k.toNat < c1W.toNat := by assumption
              unfold bwenMaxDim at hnp
              have hk1 := bv64_add1_toNat k (by omega)
              refine ⟨by rw [hk1]; omega, by rw [hk1]; omega, fun t ht1 ht2 => ?_⟩
              rw [hk1] at ht2
              by_cases htk : t.val = k.toNat
              · have hrk := getElem_eq_getD pb.rowIdxWs 0#32
                  (i := k.toNat) (j := t.val) (by omega) htk.symm
                have hvk := getElem_eq_getD pb.valsWs 0#64
                  (i := k.toNat) (j := t.val) (by omega) htk.symm
                have hrLt : (pb.rowIdxWs.getD t.val 0#32).toNat < ps.n.toNat := by
                  rw [← hrk]; assumption
                have hvF : f64IsFinite (pb.valsWs.getD t.val 0#64) = true := by
                  rw [← hvk]; exact (f64IsFinite_iff_expMask _).mpr (by assumption)
                have hnot : ¬(c0W.toNat < k.toNat) := by assumption
                exact ⟨hrLt, fun hgt => absurd (by omega) hnot, hvF⟩
              · exact hkInv t ht1 (by omega)
          · tactic => rw [hj1]; omega
          · tactic =>
              refine ⟨by rw [hj1]; omega, fun c hc => ?_⟩
              rw [hj1] at hc
              by_cases hcj : c.val = j.toNat
              · have hkEq : k.toNat = c1W.toNat := by dsimp only [c1W] at *; omega
                have hlpF : f64IsFinite (pb.lpWs.getD c.val 0#64) = true := by
                  rw [← getElem_eq_getD pb.lpWs 0#64 (by omega) hcj.symm]
                  exact (f64IsFinite_iff_expMask _).mpr (by assumption)
                have hlpNN : 0 ≤ f64ValRat (pb.lpWs.getD c.val 0#64) :=
                  (fcmpLeaf_ge_zero_iff hlpF).mp (by
                    rw [← getElem_eq_getD pb.lpWs 0#64 (by omega) hcj.symm]; assumption)
                have hlnF : f64IsFinite (pb.lnWs.getD c.val 0#64) = true := by
                  rw [← getElem_eq_getD pb.lnWs 0#64 (by omega) hcj.symm]
                  exact (f64IsFinite_iff_expMask _).mpr (by assumption)
                have hlnNN : 0 ≤ f64ValRat (pb.lnWs.getD c.val 0#64) :=
                  (fcmpLeaf_ge_zero_iff hlnF).mp (by
                    rw [← getElem_eq_getD pb.lnWs 0#64 (by omega) hcj.symm]; assumption)
                have hrhoF : f64IsFinite (pb.rhoWs.getD c.val 0#64) = true := by
                  rw [← getElem_eq_getD pb.rhoWs 0#64 (by omega) hcj.symm]
                  exact (f64IsFinite_iff_expMask _).mpr (by assumption)
                have hrhoNN : 0 ≤ f64ValRat (pb.rhoWs.getD c.val 0#64) :=
                  (fcmpLeaf_ge_zero_iff hrhoF).mp (by
                    rw [← getElem_eq_getD pb.rhoWs 0#64 (by omega) hcj.symm]; assumption)
                have hbox := lo_hi_decoded_of_checks
                  (lj := pb.loWs.getD c.val 0#64) (hj := pb.hiWs.getD c.val 0#64)
                  (by rw [← getElem_eq_getD pb.loWs 0#64 (by omega) hcj.symm,
                          bv64_and_absMask_toNat, bv64_toNat_infMask]; omega)
                  (by rw [← getElem_eq_getD pb.hiWs 0#64 (by omega) hcj.symm,
                          bv64_and_absMask_toNat, bv64_toNat_infMask]; omega)
                  (by rw [← getElem_eq_getD pb.loWs 0#64 (by omega) hcj.symm,
                          ← getElem_eq_getD pb.hiWs 0#64 (by omega) hcj.symm]; assumption)
                  (by rw [← getElem_eq_getD pb.loWs 0#64 (by omega) hcj.symm]; assumption)
                  (by rw [← getElem_eq_getD pb.hiWs 0#64 (by omega) hcj.symm]; assumption)
                have hc0c : (pb.colPtrWs.getD c.val 0#64).toNat = c0W.toNat := by
                  rw [hcj, ← hc0]
                have hc1c : (pb.colPtrWs.getD (c.val + 1) 0#64).toNat = c1W.toNat := by
                  rw [hcj, ← hc1]
                exact ⟨by omega, by omega,
                  fun t ht1 ht2 => by rw [hc0c]; exact hkInv t (by omega) (by omega),
                  hlpF, hlpNN, hlnF, hlnNN, hrhoF, hrhoNN, hbox⟩
              · exact hColInv c (by omega)
    · ftactic =>
        have hColAll := fun c : Fin ps.p.toNat => hColInv c (by omega)
        exact validate_csc_groups_wp hmOrig hn1 hnM hp1 hpM hnnzLe
          hpColNe hpRowNe hpValNe hpYNe hpLpNe hpLnNe hpRhoNe hpLoNe hpHiNe
          hcolL hrowL hvalL hyL hlpL hlnL hrhoL hloL hhiL hgL hPtr0 hPtrLast hYAll hColAll hQ

public theorem bwen_csc_validate_prob_wp (Γ : Env) :
    ∀ xs m Q X, bwenCscValidateProbSpec xs m Q X →
      Func.wp Γ bwen_csc_validate_prob_body xs m Q X := by
  rintro ⟨probPtr, ⟨⟩⟩ mem Q X ⟨hNull, hNonNull⟩
  unfold Func.wp bwen_csc_validate_prob_body
  by_cases hPtr0 : probPtr = 0#64
  · subst hPtr0; sym => fsteps; tactic => rfl
  obtain ⟨ps, pb, R, hm, hLens, hQ⟩ := hNonNull hPtr0
  have hFalse : Q (false, ()) mem := hQ false (fun h => nomatch h)
  have hmOrig := hm
  unfold CscProbMem BwenCscProbMem BwenCscProbStruct.toWords at hm
  obtain ⟨Rsh, hRshDef⟩ : ∃ Rsh : Mem 64 → Prop, Rsh = Shield (
      array (t := i32) ps.pRowIdx pb.rowIdxWs ⋆ array64 ps.pVals pb.valsWs ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      (if ps.nGroups = 0#64 then emp
       else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
            array (t := i32) ps.pGroupKind pb.gKindWs ⋆
            array64 ps.pGroupW pb.gWws) ⋆ R) := ⟨_, rfl⟩
  have hmU : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.nnz, ps.pColPtr, ps.pRowIdx,
      ps.pVals, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi,
      ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array64 ps.pColPtr pb.colPtrWs ⋆ array64 ps.pY pb.yWs ⋆ Rsh) mem := by
    rw [hRshDef]; unfold Shield; exact sep_cast hm (by ac_rfl)
  clear hRshDef hm
  sym =>
    fsteps
    all_goals ftactic => try exact hFalse
    ftactic =>
      have hn1 : 1 ≤ ps.n.toNat := by
        have hne : ps.n ≠ 0#64 := by assumption
        have : ps.n.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h); omega
      have hp1 : 1 ≤ ps.p.toNat := by
        have hne : ps.p ≠ 0#64 := by assumption
        have : ps.p.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h); omega
      have hnM : ps.n.toNat ≤ bwenMaxDim := by
        have hle : ¬((1048576 : BitVec 64).toNat < ps.n.toNat) := by assumption
        rw [bv64_toNat_maxDim] at hle; unfold bwenMaxDim; omega
      have hpM : ps.p.toNat ≤ bwenMaxDim := by
        have hle : ¬((1048576 : BitVec 64).toNat < ps.p.toNat) := by assumption
        rw [bv64_toNat_maxDim] at hle; unfold bwenMaxDim; omega
      have hnp : ps.n.toNat * ps.p.toNat ≤ bwenMaxDim * bwenMaxDim := Nat.mul_le_mul hnM hpM
      have hnnzLe : ps.nnz.toNat ≤ ps.n.toNat * ps.p.toNat := by
        have hle : ps.nnz.toNat ≤ ps.n.toNat * ps.p.toNat % 2 ^ 64 := by assumption
        unfold bwenMaxDim at hnp; rw [Nat.mod_eq_of_lt (by omega)] at hle; exact hle
      obtain ⟨hcolL, hrowL, hvalL, hyL, hlpL, hlnL, hrhoL, hloL, hhiL, hgL⟩ :=
        hLens hnM hpM hnnzLe
      sym =>
        fsteps
        all_goals ftactic => try exact hFalse
        ftactic =>
          have hPtr0 : (pb.colPtrWs.getD 0 0#64).toNat = 0 := by
            have h0 : pb.colPtrWs[0]'(by omega) = 0#64 := by assumption
            rw [← getElem_eq_getD pb.colPtrWs 0#64 (by omega) rfl, h0]; rfl
          have hPtrLast : (pb.colPtrWs.getD ps.p.toNat 0#64).toNat = ps.nnz.toNat := by
            have hL : pb.colPtrWs[ps.p.toNat]'(by omega) = ps.nnz := by assumption
            rw [← getElem_eq_getD pb.colPtrWs 0#64 (by omega) rfl, hL]
          refine wp_loop_inv_same (ts := [i64])
            (fun (i, ()) => i.toNat ≤ ps.n.toNat ∧
              ∀ k : Fin ps.n.toNat, k.val < i.toNat →
                f64IsFinite (pb.yWs.getD k.val 0#64) = true)
            (fun (i, ()) => ps.n.toNat - i.toNat)
            (fun J1 hJ1 => by
              sym => fsteps; tactic => exact ⟨Nat.zero_le _, fun _ h => by simp at h⟩)
            (fun J1 (i, ()) ⟨hiLe, hyInv⟩ ih1 => ?_)
          sym =>
            fsteps
            all_goals ftactic => try exact hFalse
            · tactic =>
                have hiLt : i.toNat < ps.n.toNat := by assumption
                have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hnM; omega)
                rw [hi1]; omega
            · tactic =>
                have hiLt : i.toNat < ps.n.toNat := by assumption
                have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hnM; omega)
                refine ⟨by rw [hi1]; omega, fun k hk => ?_⟩
                rw [hi1] at hk
                by_cases hki : k.val = i.toNat
                · rw [← getElem_eq_getD pb.yWs 0#64 (by omega) hki.symm]
                  exact (f64IsFinite_iff_expMask _).mpr (by assumption)
                · exact hyInv k (by omega)
            · ftactic =>
                have hYAll : ∀ k : Fin ps.n.toNat, f64IsFinite (pb.yWs.getD k.val 0#64) = true :=
                  fun k => hyInv k (by omega)
                exact validate_csc_loop2_wp hmOrig hn1 hnM hp1 hpM hnnzLe
                  (by assumption) (by assumption) (by assumption) (by assumption)
                  (by assumption) (by assumption) (by assumption) (by assumption)
                  (by assumption) hcolL hrowL hvalL hyL hlpL hlnL hrhoL hloL hhiL hgL
                  hPtr0 hPtrLast hYAll hQ

/-! ## 4. `bwen_csc_half_conj_hi_wp`, `bwen_csc_coord_conj_hi_wp`, `bwen_csc_group_is_pure_wp`,
`bwen_csc_check_work_bytes_wp`, & `bwen_csc_finalize_gap_wp` -/

private theorem bwen_csc_half_conj_hi_body_eq :
    Src.CscChecker.bwen_csc_half_conj_hi_body = Src.Checker.bwen_half_conj_hi_body := by
  c0_kernel_rfl

public theorem bwen_csc_half_conj_hi_wp (Γ : Env)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec) :
    ∀ xs m Q X, bwenHalfConjHiSpec xs m Q X →
      Func.wp Γ bwen_csc_half_conj_hi_body xs m Q X := by
  rw [bwen_csc_half_conj_hi_body_eq]
  exact Checker.HalfCoordConj.bwen_half_conj_hi_wp Γ hSubHi hMulLo hMulHi hDivHi

public theorem bwen_csc_coord_conj_hi_wp (Γ : Env)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hHalf : Γ.Has "bwen_csc_half_conj_hi" bwenHalfConjHiSpec) :
    ∀ xs m Q X, bwenCscCoordConjHiSpec xs m Q X →
      Func.wp Γ bwen_csc_coord_conj_hi_body xs m Q X := by
  rintro ⟨probPtr, j, vLo, vHi, ⟨⟩⟩ mem Q X ⟨ps, pb, M, P, R, hm, hVal, hj, hQ⟩
  unfold Func.wp bwen_csc_coord_conj_hi_body
  let jF : Fin P.p := ⟨j.toNat, hj⟩
  have hPp := hVal.hp; have hLpL := hVal.hlpL; have hLnL := hVal.hlnL
  have hRhoL := hVal.hrhoL; have hLoL := hVal.hloL; have hHiL := hVal.hhiL
  rcases hVal.hC jF with ⟨hlpF, hlpV, hlnF, hlnV, hrhoF, hrhoV, hloDec, hhiDec⟩
  have hPinf : Q (ivPInfBits, ()) mem :=
    hQ ivPInfBits fun hf => by rw [f64IsFinite_pinf] at hf; cases hf
  have hQnan : Q (ivQNaNBits, ()) mem :=
    hQ ivQNaNBits fun hf => by rw [f64IsFinite_qnan] at hf; cases hf
  unfold CscProbMem BwenCscProbMem BwenCscProbStruct.toWords at hm
  obtain ⟨Rsh, hRshDef⟩ : ∃ Rsh : Mem 64 → Prop, Rsh = Shield (
      array64 ps.pColPtr pb.colPtrWs ⋆ array (t := i32) ps.pRowIdx pb.rowIdxWs ⋆
      array64 ps.pVals pb.valsWs ⋆ array64 ps.pY pb.yWs ⋆
      (if ps.nGroups = 0#64 then emp
       else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
            array (t := i32) ps.pGroupKind pb.gKindWs ⋆
            array64 ps.pGroupW pb.gWws) ⋆ R) := ⟨_, rfl⟩
  have hmU : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.nnz, ps.pColPtr, ps.pRowIdx,
      ps.pVals, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi,
      ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆ Rsh) mem := by
    rw [hRshDef]; unfold Shield; exact sep_cast hm (by ac_rfl)
  clear hRshDef hm
  have hPpMax : P.p ≤ bwenMaxDim := P.hp.2
  have hj58 : j.toNat < 2 ^ 58 := by unfold bwenMaxDim at hPpMax; omega
  sym =>
    fstep
    ftactic =>
      have hJpinf : J () mem := by apply hJ () mem; sym => fsteps; tactic => exact hPinf
      clear hJ
      sym =>
        fsteps_nogrp
        fstep
        ftactic =>
          have hvloF : f64IsFinite vLo = true := (f64IsFinite_iff_expMask vLo).mpr (by assumption)
          have hvhiF : f64IsFinite vHi = true := (f64IsFinite_iff_expMask vHi).mpr (by assumption)
          clear hmU
          have hlpEq : pb.lpWs[j.toNat]'(by omega) = pb.lpWs.getD j.toNat 0#64 :=
            getElem_eq_getD pb.lpWs 0#64 (by omega) rfl
          have hlnEq : pb.lnWs[j.toNat]'(by omega) = pb.lnWs.getD j.toNat 0#64 :=
            getElem_eq_getD pb.lnWs 0#64 (by omega) rfl
          have hrhoEq : pb.rhoWs[j.toNat]'(by omega) = pb.rhoWs.getD j.toNat 0#64 :=
            getElem_eq_getD pb.rhoWs 0#64 (by omega) rfl
          have hloEq : pb.loWs[j.toNat]'(by omega) = pb.loWs.getD j.toNat 0#64 :=
            getElem_eq_getD pb.loWs 0#64 (by omega) rfl
          have hhiEq : pb.hiWs[j.toNat]'(by omega) = pb.hiWs.getD j.toNat 0#64 :=
            getElem_eq_getD pb.hiWs 0#64 (by omega) rfl
          let lj : BitVec 64 := pb.loWs.getD j.toNat 0#64
          let hjW : BitVec 64 := pb.hiWs.getD j.toNat 0#64
          have hNoPos : fcmpLeaf .ge .d hjW 0#64 = false →
              ∀ z : Rat, 0 ≤ z → hiSat (P.hi jF) z → False := by
            intro hgeF z hz hhiS
            rcases decodeHiBound_cases hhiDec with ⟨hfin, hopt⟩ | ⟨hpi, _⟩
            · rw [hopt] at hhiS; dsimp only [hiSat] at hhiS; dsimp only [hjW, jF] at hgeF hfin hhiS
              have hlt : f64ValRat (pb.hiWs.getD j.toNat 0#64) < 0 := by
                by_cases h0 : 0 ≤ f64ValRat (pb.hiWs.getD j.toNat 0#64)
                · have := (fcmpLeaf_ge_zero_iff hfin).mpr h0; rw [hgeF] at this; cases this
                · grind
              grind
            · dsimp only [hjW, jF] at hgeF hpi; rw [hpi, fcmpLeaf_ge_zero_pinf] at hgeF; cases hgeF
          have hNoNeg : fcmpLeaf .le .d lj 0#64 = false →
              ∀ y : Rat, 0 ≤ y → loSat (P.lo jF) (-y) → False := by
            intro hleF y hy hloS
            rcases decodeLoBound_cases hloDec with ⟨hfin, hopt⟩ | ⟨hni, _⟩
            · rw [hopt] at hloS; dsimp only [loSat] at hloS; dsimp only [lj, jF] at hleF hfin hloS
              have hgt : 0 < f64ValRat (pb.loWs.getD j.toNat 0#64) := by
                by_cases h0 : f64ValRat (pb.loWs.getD j.toNat 0#64) ≤ 0
                · have := (fcmpLeaf_le_zero_iff hfin).mpr h0; rw [hleF] at this; cases this
                · grind
              grind
            · dsimp only [lj, jF] at hleF hni; rw [hni, fcmpLeaf_le_zero_ninf] at hleF; cases hleF
          have hJpos : ∀ psiPos : BitVec 64,
              (fcmpLeaf .ge .d hjW 0#64 = true →
                f64IsFinite psiPos = true ∧
                ∀ v z : Rat, f64ValRat vLo ≤ v → v ≤ f64ValRat vHi →
                  0 ≤ z → loSat (P.lo jF) z → hiSat (P.hi jF) z →
                  (v - P.lamPos jF) * z - (P.rho jF / 2) * ratSq z ≤ f64ValRat psiPos) →
              J (psiPos, ()) mem := by
            intro psiPos hPosBd
            apply hJ (psiPos, ()) mem
            sym =>
              fstep
              ftactic =>
                have hJneg : ∀ psiNeg : BitVec 64,
                    (fcmpLeaf .le .d lj 0#64 = true →
                      f64IsFinite psiNeg = true ∧
                      ∀ v y : Rat, f64ValRat vLo ≤ v → v ≤ f64ValRat vHi →
                        0 ≤ y → loSat (P.lo jF) (-y) → hiSat (P.hi jF) (-y) →
                        (-v - P.lamNeg jF) * y - (P.rho jF / 2) * ratSq y ≤ f64ValRat psiNeg) →
                    J (psiNeg, ()) mem := by
                  intro psiNeg hNegBd
                  apply hJ (psiNeg, ()) mem
                  sym =>
                    fsteps
                    · tactic => exact hQnan
                    · tactic => exact hQnan
                    · tactic =>
                        have hgeT : fcmpLeaf .ge .d (pb.hiWs[j.toNat]'(by omega)) 0#64 = true :=
                          by assumption
                        have hleT : fcmpLeaf .le .d (pb.loWs[j.toNat]'(by omega)) 0#64 = true :=
                          by assumption
                        have hgtT : fcmpLeaf .gt .d psiPos psiNeg = true := by assumption
                        rw [hhiEq] at hgeT; rw [hloEq] at hleT
                        obtain ⟨hpF, hpB⟩ := hPosBd hgeT
                        obtain ⟨hnF, hnB⟩ := hNegBd hleT
                        have hleN : f64ValRat psiNeg ≤ f64ValRat psiPos :=
                          Rat.le_of_lt ((fcmpLeaf_eq_rat_gt hpF hnF).mp hgtT)
                        exact hQ psiPos fun _ => ⟨hvloF, hvhiF, fun v z hvl hvh hloS hhiS =>
                          P.coordConj_split jF v (f64ValRat psiPos)
                            (fun z' hz' hlo' hhi' => hpB v z' hvl hvh hz' hlo' hhi')
                            (fun y' hy' hlo' hhi' =>
                              Rat.le_trans (hnB v y' hvl hvh hy' hlo' hhi') hleN) z hloS hhiS⟩
                    · tactic =>
                        have hgeT : fcmpLeaf .ge .d (pb.hiWs[j.toNat]'(by omega)) 0#64 = true :=
                          by assumption
                        have hleT : fcmpLeaf .le .d (pb.loWs[j.toNat]'(by omega)) 0#64 = true :=
                          by assumption
                        have hgtF : fcmpLeaf .gt .d psiPos psiNeg = false := by assumption
                        rw [hhiEq] at hgeT; rw [hloEq] at hleT
                        obtain ⟨hpF, hpB⟩ := hPosBd hgeT
                        obtain ⟨hnF, hnB⟩ := hNegBd hleT
                        have hleP : f64ValRat psiPos ≤ f64ValRat psiNeg := by
                          by_cases hle' : f64ValRat psiPos ≤ f64ValRat psiNeg
                          · exact hle'
                          · exfalso; have h1 := (fcmpLeaf_eq_rat_gt hpF hnF).mpr (by grind)
                            rw [hgtF] at h1; cases h1
                        exact hQ psiNeg fun _ => ⟨hvloF, hvhiF, fun v z hvl hvh hloS hhiS =>
                          P.coordConj_split jF v (f64ValRat psiNeg)
                            (fun z' hz' hlo' hhi' =>
                              Rat.le_trans (hpB v z' hvl hvh hz' hlo' hhi') hleP)
                            (fun y' hy' hlo' hhi' => hnB v y' hvl hvh hy' hlo' hhi') z hloS hhiS⟩
                    · tactic =>
                        have hgeT : fcmpLeaf .ge .d (pb.hiWs[j.toNat]'(by omega)) 0#64 = true :=
                          by assumption
                        have hleF : fcmpLeaf .le .d (pb.loWs[j.toNat]'(by omega)) 0#64 = false :=
                          by assumption
                        rw [hhiEq] at hgeT; rw [hloEq] at hleF
                        obtain ⟨_, hpB⟩ := hPosBd hgeT
                        exact hQ psiPos fun _ => ⟨hvloF, hvhiF, fun v z hvl hvh hloS hhiS =>
                          P.coordConj_split jF v (f64ValRat psiPos)
                            (fun z' hz' hlo' hhi' => hpB v z' hvl hvh hz' hlo' hhi')
                            (fun y' hy' hlo' _ => False.elim (hNoNeg hleF y' hy' hlo')) z hloS hhiS⟩
                    · tactic =>
                        have hgeF : fcmpLeaf .ge .d (pb.hiWs[j.toNat]'(by omega)) 0#64 = false :=
                          by assumption
                        rw [hhiEq] at hgeF
                        exact hQ psiNeg fun _ => ⟨hvloF, hvhiF, fun v z hvl hvh hloS hhiS =>
                          P.coordConj_split jF v (f64ValRat psiNeg)
                            (fun z' hz' _ hhi' => False.elim (hNoPos hgeF z' hz' hhi'))
                            (fun y' hy' hlo' hhi' => by
                              by_cases hn : fcmpLeaf .le .d lj 0#64 = true
                              · exact (hNegBd hn).2 v y' hvl hvh hy' hlo' hhi'
                              · exact False.elim
                                  (hNoNeg (Bool.eq_false_iff.mpr hn) y' hy' hlo')) z hloS hhiS⟩
                clear hJ
                sym =>
                  fsteps_nogrp
                  · fstep
                    ftactic =>
                      have hJaneg : ∀ aNeg : BitVec 64,
                          (∀ y : Rat, 0 ≤ y → hiSat (P.hi jF) (-y) → f64ValRat aNeg ≤ y) →
                          J (aNeg, ()) mem := by
                        intro aNeg haNegBd
                        apply hJ (aNeg, ()) mem
                        sym =>
                          fsteps_nogrp
                          fcall hSubHi; rename_i barCn hBarCn
                          fsteps_nogrp
                          fcall hHalf; rename_i psiNeg hPsiNeg
                          fsteps_nogrp
                          · tactic =>
                              intro _
                              have hpsiF : f64IsFinite psiNeg = true :=
                                (f64IsFinite_iff_expMask _).mpr (by assumption)
                              obtain ⟨hbarF, _, _, _, _, bOpt, hbDec, hBound⟩ := hPsiNeg hpsiF
                              obtain ⟨_, _, hsubLe⟩ := hBarCn hbarF
                              refine ⟨hpsiF, fun v y hvl hvh hy hloS hhiS => ?_⟩
                              have hbEq : bOpt = (P.lo jF).map (fun l => -l) := by
                                rw [hloEq] at hbDec
                                have h1 := decodeHiBound_neg_lo hloDec
                                rw [h1] at hbDec; exact Option.some.inj hbDec.symm
                              have hhiNeg : hiSat bOpt y := by
                                rw [hbEq]
                                cases hopt : P.lo jF with
                                | none => trivial
                                | some l =>
                                  rw [hopt] at hloS
                                  dsimp only [loSat, hiSat, Option.map_some] at hloS ⊢; grind
                              have hcLe : -v - P.lamNeg jF ≤ f64ValRat barCn := by
                                rw [hlnEq, hlnV, f64ValRat_neg] at hsubLe; grind
                              have hres :=
                                hBound (-v - P.lamNeg jF) y hcLe (haNegBd y hy hhiS) hhiNeg
                              rw [hrhoEq, hrhoV] at hres; exact hres
                          · tactic => exact hPinf
                      clear hJ
                      sym =>
                        fsteps_nogrp
                        · tactic =>
                            have hltT : fcmpLeaf .lt .d (pb.hiWs[j.toNat]'(by omega)) 0 = true :=
                              by assumption
                            intro y hy hhiS
                            rcases decodeHiBound_cases hhiDec with ⟨_, hopt⟩ | ⟨hpi, _⟩
                            · rw [hopt] at hhiS; dsimp only [hiSat] at hhiS
                              rw [hhiEq, f64ValRat_neg]; dsimp only [jF] at hhiS; grind
                            · dsimp only [jF] at hpi
                              rw [hhiEq, hpi, fcmpLeaf_lt_zero_pinf'] at hltT; cases hltT
                        · tactic => intro y hy _; rw [f64ValRat_zero']; exact hy
                  · tactic =>
                      have hleF : fcmpLeaf .le .d (pb.loWs[j.toNat]'(by omega)) 0#64 = false :=
                        by assumption
                      intro hleT; rw [hloEq] at hleF; dsimp only [lj] at hleT
                      rw [hleF] at hleT; cases hleT
          clear hJ
          sym =>
            fsteps_nogrp
            · fstep
              ftactic =>
                have hJapos : ∀ aPos : BitVec 64,
                    (∀ z : Rat, 0 ≤ z → loSat (P.lo jF) z → f64ValRat aPos ≤ z) →
                    J (aPos, ()) mem := by
                  intro aPos haPosBd
                  apply hJ (aPos, ()) mem
                  sym =>
                    fcall hSubHi; rename_i barCp hBarCp
                    fsteps_nogrp
                    fcall hHalf; rename_i psiPos hPsiPos
                    fsteps_nogrp
                    · tactic =>
                        intro _
                        have hpsiF : f64IsFinite psiPos = true :=
                          (f64IsFinite_iff_expMask _).mpr (by assumption)
                        obtain ⟨hbarF, _, _, _, _, bOpt, hbDec, hBound⟩ := hPsiPos hpsiF
                        obtain ⟨_, _, hsubLe⟩ := hBarCp hbarF
                        refine ⟨hpsiF, fun v z hvl hvh hz hloS hhiS => ?_⟩
                        have hbEq : bOpt = P.hi jF := by
                          rw [hhiEq, hhiDec] at hbDec; exact Option.some.inj hbDec.symm
                        have hcLe : v - P.lamPos jF ≤ f64ValRat barCp := by
                          rw [hlpEq, hlpV] at hsubLe; grind
                        have hres := hBound (v - P.lamPos jF) z hcLe
                          (haPosBd z hz hloS) (hbEq ▸ hhiS)
                        rw [hrhoEq, hrhoV] at hres; exact hres
                    · tactic => exact hPinf
                clear hJ
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      have hgtT : fcmpLeaf .gt .d (pb.loWs[j.toNat]'(by omega)) 0 = true :=
                        by assumption
                      intro z hz hloS
                      rcases decodeLoBound_cases hloDec with ⟨_, hopt⟩ | ⟨hni, _⟩
                      · rw [hopt] at hloS; dsimp only [loSat] at hloS; rw [hloEq]; exact hloS
                      · dsimp only [jF] at hni
                        rw [hloEq, hni, fcmpLeaf_gt_zero_ninf'] at hgtT; cases hgtT
                  · tactic => intro z hz _; rw [f64ValRat_zero']; exact hz
            · tactic =>
                have hgeF : fcmpLeaf .ge .d (pb.hiWs[j.toNat]'(by omega)) 0#64 = false :=
                  by assumption
                intro hgeT; rw [hhiEq] at hgeF; dsimp only [hjW] at hgeT
                rw [hgeF] at hgeT; cases hgeT

public theorem bwen_csc_group_is_pure_wp (Γ : Env) :
    ∀ xs m Q X, bwenCscGroupIsPureSpec xs m Q X →
      Func.wp Γ bwen_csc_group_is_pure_body xs m Q X := by
  rintro ⟨probPtr, g0, g1, ⟨⟩⟩ mem Q X ⟨ps, pb, M, P, R, hm, hVal, hg01, hg1p, hQ⟩
  unfold Func.wp bwen_csc_group_is_pure_body
  have hrhoL := hVal.hrhoL; have hloL := hVal.hloL; have hhiL := hVal.hhiL
  have hC := hVal.hC; have hpMax := P.hp.2
  unfold CscProbMem BwenCscProbMem BwenCscProbStruct.toWords at hm
  obtain ⟨Rsh, hRshDef⟩ : ∃ Rsh : Mem 64 → Prop, Rsh = Shield (
      array64 ps.pColPtr pb.colPtrWs ⋆ array (t := i32) ps.pRowIdx pb.rowIdxWs ⋆
      array64 ps.pVals pb.valsWs ⋆ array64 ps.pY pb.yWs ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      (if ps.nGroups = 0#64 then emp
       else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
            array (t := i32) ps.pGroupKind pb.gKindWs ⋆
            array64 ps.pGroupW pb.gWws) ⋆ R) := ⟨_, rfl⟩
  have hmU : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.nnz, ps.pColPtr, ps.pRowIdx,
      ps.pVals, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi,
      ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆ Rsh) mem := by
    rw [hRshDef]; unfold Shield; exact sep_cast hm (by ac_rfl)
  clear hRshDef hm
  sym =>
    fsteps
    ftactic =>
      refine wp_loop_inv_same (ts := [i64])
        (fun (j, ()) => g0.toNat ≤ j.toNat ∧ j.toNat ≤ g1.toNat ∧
          ∀ k : Fin P.p, g0.toNat ≤ k.val → k.val < j.toNat →
            P.rho k = 0 ∧ P.lo k = none ∧ P.hi k = none)
        (fun (j, ()) => g1.toNat - j.toNat)
        (fun J hJ => by
          sym => fsteps; tactic => exact ⟨Nat.le_refl _, hg01, fun _ h1 h2 => by omega⟩)
        (fun J (j, ()) ⟨hge, hle, hpure⟩ ih => ?_)
      sym =>
        fsteps
        · tactic => intro h; cases h
        · tactic => intro h; cases h
        · tactic => intro h; cases h
        · tactic =>
            have hjLt : j.toNat < g1.toNat := by assumption
            have hj1 := bv64_add1_toNat j (by unfold bwenMaxDim at hpMax; omega)
            rw [hj1]; omega
        · tactic =>
            have hjLt : j.toNat < g1.toNat := by assumption
            have hj1 := bv64_add1_toNat j (by unfold bwenMaxDim at hpMax; omega)
            refine ⟨by rw [hj1]; omega, by rw [hj1]; omega, fun k hk1 hk2 => ?_⟩
            rw [hj1] at hk2
            by_cases hkj : k.val = j.toNat
            · have hcol := hC k
              have grh : pb.rhoWs[j.toNat]'(by omega) = pb.rhoWs.getD k.val 0#64 := by
                rw [hkj]; exact getElem_eq_getD pb.rhoWs 0#64 (by omega) rfl
              have glo : pb.loWs[j.toNat]'(by omega) = pb.loWs.getD k.val 0#64 := by
                rw [hkj]; exact getElem_eq_getD pb.loWs 0#64 (by omega) rfl
              have ghi : pb.hiWs[j.toNat]'(by omega) = pb.hiWs.getD k.val 0#64 := by
                rw [hkj]; exact getElem_eq_getD pb.hiWs 0#64 (by omega) rfl
              have hrho0 : P.rho k = 0 := by
                rw [← hcol.2.2.2.2.2.1]
                by_cases hz : f64ValRat (pb.rhoWs.getD k.val 0#64) = 0
                · exact hz
                · exfalso
                  have hne := (fcmpLeaf_ne_zero_iff hcol.2.2.2.2.1).mpr hz
                  have hf : fcmpLeaf .ne .d (pb.rhoWs.getD k.val 0#64) 0#64 = false :=
                    grh ▸ by assumption
                  rw [hne] at hf; cases hf
              have hloN : P.lo k = none := by
                have hnf : f64IsFinite (pb.loWs.getD k.val 0#64) = false := by
                  apply Bool.eq_false_iff.mpr; intro hf
                  exact (f64IsFinite_iff_expMask _).mp hf (glo ▸ by assumption)
                have hdl := hcol.2.2.2.2.2.2.1; unfold decodeLoBound at hdl
                simp only [hnf, Bool.false_eq_true, ↓reduceIte] at hdl
                split at hdl
                · exact (Option.some.inj hdl).symm
                · cases hdl
              have hhiN : P.hi k = none := by
                have hnf : f64IsFinite (pb.hiWs.getD k.val 0#64) = false := by
                  apply Bool.eq_false_iff.mpr; intro hf
                  exact (f64IsFinite_iff_expMask _).mp hf (ghi ▸ by assumption)
                have hdh := hcol.2.2.2.2.2.2.2; unfold decodeHiBound at hdh
                simp only [hnf, Bool.false_eq_true, ↓reduceIte] at hdh
                split at hdh
                · exact (Option.some.inj hdh).symm
                · cases hdh
              exact ⟨hrho0, hloN, hhiN⟩
            · exact hpure k hk1 (by omega)
        · tactic => intro _ k hk1 hk2; exact hpure k hk1 (by omega)

public theorem bwen_csc_check_work_bytes_wp (Γ : Env) :
    ∀ xs m Q X, bwenCscCheckWorkBytesSpec xs m Q X →
      Func.wp Γ bwen_csc_check_work_bytes_body xs m Q X := by
  rintro ⟨n, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp bwen_csc_check_work_bytes_body
  dsimp only [bwenCscCheckWorkBytesSpec] at hQ
  sym =>
    fsteps
    tactic =>
      have heq : ((64 : BitVec 64) + (128 + 7 &&& ~~~7) + (72 + 7 &&& ~~~7) + 3 * n * 8) =
          BitVec.ofNat 64 (64 + 128 + 72 + 24 * n.toNat) := by
        have h128 : ((128 : BitVec 64) + 7 &&& ~~~7) = 128 := by decide
        have h72 : ((72 : BitVec 64) + 7 &&& ~~~7) = 72 := by decide
        rw [h128, h72]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
          Nat.add_mod_mod, Nat.mod_add_mod, Nat.mod_mul_mod]
        congr 1; grind
      rw [heq]; exact hQ

private theorem bwen_csc_finalize_gap_body_eq :
    Src.CscChecker.bwen_csc_finalize_gap_body = Src.Checker.bwen_finalize_gap_body := by
  c0_kernel_rfl

public theorem bwen_csc_finalize_gap_wp (Γ : Env)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec) :
    ∀ xs m Q X, bwenFinalizeGapSpec xs m Q X →
      Func.wp Γ bwen_csc_finalize_gap_body xs m Q X := by
  rw [bwen_csc_finalize_gap_body_eq]
  exact Checker.CheckCert.bwen_finalize_gap_wp Γ hSubHi hMulHi hSqrtHi

#assert_std3 bwen_csc_prob_bytes_size_wp
#assert_std3 bwen_csc_validate_prob_wp
#assert_std3 bwen_csc_half_conj_hi_wp
#assert_std3 bwen_csc_coord_conj_hi_wp
#assert_std3 bwen_csc_group_is_pure_wp
#assert_std3 bwen_csc_check_work_bytes_wp
#assert_std3 bwen_csc_finalize_gap_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Csc.Validate
