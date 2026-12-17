/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.HalfCoordConj
import LeanQbe.T.Examples.NumOpt.Interval.Iv64Norm
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers

/-!
# `NumOpt.Proofs.L0CardChecker.Core`: WP Proofs for Functions 1–6 (`<= std3`)

Verifies the first 6 functions of `bwen_l0_card_checker.h`:
1. `l0c1_prob_bytes_size_wp`
2. `l0c1_parse_prob_bytes_wp`
3. `l0c1_work_bytes_wp`
4. `l0c1_validate_prob_wp` (`O(n + p)` validation with zero upfront `X` scan)
5. `l0c1_half_conj_hi_wp` (`c0_kernel_rfl` reuse of `bwen_half_conj_hi_wp`)
6. `l0c1_coord_conj_hi_wp`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Core

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Iv64
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open Float.Model
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers.Kit (bv64_toNat_maxDim bv64_toNat_maxM
  bv64_toNat_maxP bv_sub1_toNat nat_le_pow64_of_pow60 nat_lt_pow64_of_pow60)

/-! ## 1. Pure Helpers -/

private theorem bv64_toNat_zero : ((0 : BitVec 64)).toNat = 0 := rfl
private theorem f64ValRat_zero' : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
private theorem fcmpLeaf_ge_zero_pinf : fcmpLeaf .ge .d ivPInfBits 0#64 = true := by decide
private theorem fcmpLeaf_le_zero_ninf : fcmpLeaf .le .d ivNInfBits 0#64 = true := by decide
private theorem fcmpLeaf_lt_zero_pinf' : fcmpLeaf .lt .d ivPInfBits 0 = false := by decide
private theorem fcmpLeaf_gt_zero_ninf' : fcmpLeaf .gt .d ivNInfBits 0 = false := by decide

private theorem bv_pos_of_ne0 {x : BitVec 64} (h : x ≠ 0#64) : 1 ≤ x.toNat :=
  Nat.pos_of_ne_zero fun hz => h (BitVec.eq_of_toNat_eq hz)
private theorem n_lt_succ_ne {a b : Nat} (h1 : a < b + 1) (h2 : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h1) h2
private theorem n_sub_lt {a b : Nat} (h : a < b) : b - (a + 1) < b - a := by
  rw [Nat.sub_succ']; exact Nat.sub_lt (Nat.sub_pos_of_lt h) Nat.zero_lt_one
private theorem bv_inc (x : BitVec 64) {b B : Nat} (hlt : x.toNat < b) (hb : b ≤ B)
    (hB : decide (B < 2 ^ 64) = true) : (x + 1).toNat = x.toNat + 1 :=
  bv64_add1_toNat x (Nat.lt_of_le_of_lt hlt (Nat.lt_of_le_of_lt hb (of_decide_eq_true hB)))

private theorem and7_left_of_or (a b : BitVec 64) (h : ((a ||| b) &&& 7#64) = 0#64) :
    a &&& 7#64 = 0#64 := by
  ext i hi
  have hi' := congrArg (fun x : BitVec 64 => x[i]) h
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero] at hi' ⊢
  cases ha : a[i] <;> cases h7 : (7#64 : BitVec 64)[i] <;> simp_all

private theorem and7_right_of_or (a b : BitVec 64) (h : ((a ||| b) &&& 7#64) = 0#64) :
    b &&& 7#64 = 0#64 := by
  ext i hi
  have hi' := congrArg (fun x : BitVec 64 => x[i]) h
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero] at hi' ⊢
  cases hb : b[i] <;> cases h7 : (7#64 : BitVec 64)[i] <;> simp_all

private theorem mod8_of_or_and7_left (a b : BitVec 64) (h : ((a ||| b) &&& 7#64) = 0#64) :
    a.toNat % 8 = 0 :=
  toNat_mod8_of_and7 a (and7_left_of_or a b h)

private theorem mod8_of_or_and7_right (a b : BitVec 64) (h : ((a ||| b) &&& 7#64) = 0#64) :
    b.toNat % 8 = 0 :=
  toNat_mod8_of_and7 b (and7_right_of_or a b h)

private theorem list_take8_eq (ws : List (BitVec 64)) (h : 8 ≤ ws.length) :
    ws.take 8 = [ws.getD 0 0#64, ws.getD 1 0#64, ws.getD 2 0#64, ws.getD 3 0#64,
                 ws.getD 4 0#64, ws.getD 5 0#64, ws.getD 6 0#64, ws.getD 7 0#64] := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5,
    _ | ⟨w6, _ | ⟨w7, _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp_all

private theorem l0c1ProbBytesSize_eq_zero_of_bad {n p ng : Nat}
    (h : n = 0 ∨ p = 0 ∨ bwenMaxDim < n ∨ l0c1MaxP < p ∨ ng ≠ 0) :
    l0c1ProbBytesSize n p ng = 0 := by
  unfold l0c1ProbBytesSize
  have hcond : (n == 0 || p == 0 || n > bwenMaxDim || p > l0c1MaxP || ng != 0) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
    rcases h with h1 | h2 | h3 | h4 | h5
    · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h2)))
    · exact Or.inl (Or.inl (Or.inr h3))
    · exact Or.inl (Or.inr h4)
    · exact Or.inr h5
  simp [hcond]

private theorem valid_dims_of_l0c1ProbBytesSize_ne_zero {n p ng : Nat}
    (h : l0c1ProbBytesSize n p ng ≠ 0) :
    1 ≤ n ∧ n ≤ bwenMaxDim ∧ 1 ≤ p ∧ p ≤ l0c1MaxP ∧ ng = 0 := by
  unfold l0c1ProbBytesSize at h
  split at h
  · exact absurd rfl h
  · rename_i hnot
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, not_or,
      Nat.not_lt, Classical.not_not] at hnot
    exact ⟨Nat.pos_of_ne_zero hnot.1.1.1.1, hnot.1.1.2, Nat.pos_of_ne_zero hnot.1.1.1.2,
      hnot.1.2, hnot.2⟩

private theorem l0c1ProbBytesSize_lt_2_60 (n p ng : Nat) :
    l0c1ProbBytesSize n p ng < 2 ^ 60 := by
  unfold l0c1ProbBytesSize
  split
  · decide
  · rename_i hnot
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, not_or,
      Nat.not_lt] at hnot
    have hnp : n * p * 8 ≤ (bwenMaxDim * l0c1MaxP) * 8 :=
      Nat.mul_le_mul_right 8 (Nat.mul_le_mul hnot.1.1.2 hnot.1.2)
    have hn8 : n * 8 ≤ bwenMaxDim * 8 := Nat.mul_le_mul_right 8 hnot.1.1.2
    have hp40 : p * 40 ≤ l0c1MaxP * 40 := Nat.mul_le_mul_right 40 hnot.1.2
    exact Nat.lt_of_le_of_lt
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hnp _) hn8) hp40) (by decide)

private theorem l0c1WorkBytes_eq_zero_of_bad {n p M maxD : Nat}
    (h : n = 0 ∨ p = 0 ∨ M = 0 ∨ maxD = 0 ∨ bwenMaxDim < n ∨ l0c1MaxP < p ∨
      l0c1MaxM < M ∨ p + 2 < maxD) :
    l0c1WorkBytes n p M maxD = 0 := by
  unfold l0c1WorkBytes
  have hcond : (n == 0 || p == 0 || M == 0 || maxD == 0 ||
      n > bwenMaxDim || p > l0c1MaxP || M > l0c1MaxM || maxD > p + 2) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    rcases h with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h3)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h4))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h5)))
    · exact Or.inl (Or.inl (Or.inr h6))
    · exact Or.inl (Or.inr h7)
    · exact Or.inr h8
  simp [hcond]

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
    have hnf : f64IsFinite (b ^^^ 0x8000000000000000#64) = true := by rwa [f64IsFinite_fneg]
    simp only [hnf, ↓reduceIte, f64ValRat_neg, Option.map_some]
  · decide

private theorem f64_not_nan_cases (b : BitVec 64)
    (hnn : b.toNat % 9223372036854775808 ≤ 9218868437227405312) :
    f64IsFinite b = true ∨ b = ivPInfBits ∨ b = ivNInfBits := by
  have hexpLt := f64Exp_lt b
  have hmanLt := f64Mant_lt b
  by_cases hfin : f64Exp b < 2047
  · exact Or.inl ((f64IsFinite_iff_exp_lt b).mpr hfin)
  · right
    have he2047 : f64Exp b = 2047 :=
      Nat.le_antisymm (Nat.le_sub_one_of_lt hexpLt) (Nat.le_of_not_lt hfin)
    have hdec := f64_toNat_decomp b
    have hlt63 : f64Exp b * 2 ^ 52 + f64Mant b < 9223372036854775808 := by
      have h1 := Nat.mul_le_mul_right (2 ^ 52) hexpLt
      rw [Nat.succ_mul] at h1
      have h63 : 2048 * 2 ^ 52 = 9223372036854775808 := by
        change 2 ^ 11 * 2 ^ 52 = 2 ^ 63; rw [← Nat.pow_add]
      rw [h63] at h1
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hmanLt _) h1
    have hmod : b.toNat % 9223372036854775808 = f64Exp b * 2 ^ 52 + f64Mant b := by
      rw [hdec, Nat.add_assoc]
      have h63 : (2 ^ 63 : Nat) = 9223372036854775808 := by
        change 2 ^ 63 = 2 ^ 63; rfl
      rw [h63]
      cases f64Sign b
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact Nat.mod_eq_of_lt hlt63
      · simp only [↓reduceIte, Nat.add_mod_left]; exact Nat.mod_eq_of_lt hlt63
    have hm0 : f64Mant b = 0 := by
      rw [hmod, he2047] at hnn
      have h2047 : 2047 * 2 ^ 52 = 9218868437227405312 := rfl
      rw [h2047] at hnn
      exact Nat.eq_zero_of_le_zero
        (Nat.le_of_add_le_add_left (b := f64Mant b) (c := 0) (by rw [Nat.add_zero]; exact hnn))
    rw [he2047, hm0, Nat.add_zero] at hdec
    cases hs : f64Sign b
    · left; apply BitVec.eq_of_toNat_eq
      rw [hdec, hs]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; rfl
    · right; apply BitVec.eq_of_toNat_eq
      rw [hdec, hs]; simp only [↓reduceIte]; rfl

private theorem lo_hi_zero_decoded_of_checks {lj hj : BitVec 64}
    (hnl : lj.toNat % 9223372036854775808 ≤ 9218868437227405312)
    (hnh : hj.toNat % 9223372036854775808 ≤ 9218868437227405312)
    (hlne : fcmpLeaf .eq .d lj 9218868437227405312 = false)
    (hhne : fcmpLeaf .eq .d hj 18442240474082181120 = false)
    (hl0 : fcmpLeaf .le .d lj 0#64 = true)
    (hh0 : fcmpLeaf .le .d 0#64 hj = true) :
    ∃ loO hiO, decodeLoBound lj = some loO ∧ decodeHiBound hj = some hiO ∧
      loSat loO 0 ∧ hiSat hiO 0 ∧ optBoundLe loO hiO = true := by
  have hlCases : f64IsFinite lj = true ∨ lj = ivNInfBits := by
    rcases f64_not_nan_cases lj hnl with hf | rfl | rfl
    · exact Or.inl hf
    · exfalso; exact Bool.false_ne_true (hlne.symm.trans ((fcmpLeaf_eq_pinf_iff ivPInfBits).mpr
        rfl))
    · exact Or.inr rfl
  have hhCases : f64IsFinite hj = true ∨ hj = ivPInfBits := by
    rcases f64_not_nan_cases hj hnh with hf | rfl | rfl
    · exact Or.inl hf
    · exact Or.inr rfl
    · exfalso; exact Bool.false_ne_true (hhne.symm.trans ((fcmpLeaf_eq_ninf_iff ivNInfBits).mpr
        rfl))
  rcases hlCases with hlf | rfl
  · have hlv : f64ValRat lj ≤ 0 := (fcmpLeaf_le_zero_iff hlf).mp hl0
    have hdl : decodeLoBound lj = some (some (f64ValRat lj)) := by unfold decodeLoBound; simp [hlf]
    rcases hhCases with hhf | rfl
    · have hhv : 0 ≤ f64ValRat hj := by
        have h := (fcmpLeaf_eq_rat_le f64IsFinite_zero hhf).mp hh0
        rwa [f64ValRat_zero] at h
      have hdh : decodeHiBound hj = some (some (f64ValRat hj)) := by
        unfold decodeHiBound; simp [hhf]
      exact ⟨some (f64ValRat lj), some (f64ValRat hj), hdl, hdh, hlv, hhv,
        by unfold optBoundLe; simp; exact Rat.le_trans hlv hhv⟩
    · exact ⟨some (f64ValRat lj), none, hdl, by decide, hlv, trivial, rfl⟩
  · rcases hhCases with hhf | rfl
    · have hhv : 0 ≤ f64ValRat hj := by
        have h := (fcmpLeaf_eq_rat_le f64IsFinite_zero hhf).mp hh0
        rwa [f64ValRat_zero] at h
      have hdh : decodeHiBound hj = some (some (f64ValRat hj)) := by
        unfold decodeHiBound; simp [hhf]
      exact ⟨none, some (f64ValRat hj), by decide, hdh, trivial, hhv, rfl⟩
    · exact ⟨none, none, by decide, by decide, trivial, trivial, rfl⟩

/-! ## 2. `l0c1_prob_bytes_size_wp` & `l0c1_work_bytes_wp` -/

public section

theorem l0c1_prob_bytes_size_wp (Γ : Env) :
    ∀ xs m Q X, l0c1ProbBytesSizeSpec xs m Q X →
      Func.wp Γ l0c1_prob_bytes_size_body xs m Q X := by
  rintro ⟨n, p, ng, ⟨⟩⟩ mem Q X hQ
  dsimp only [l0c1ProbBytesSizeSpec] at hQ
  have hMd := bv64_toNat_maxDim; have hMp := bv64_toNat_maxP
  sym =>
    fsteps
    · tactic =>
        have h0 : n = 0 := by assumption
        have h : n.toNat = 0 := by rw [h0]; rfl
        rw [l0c1ProbBytesSize_eq_zero_of_bad (Or.inl h)] at hQ; exact hQ
    · tactic =>
        have h0 : p = 0 := by assumption
        have h : p.toNat = 0 := by rw [h0]; rfl
        rw [l0c1ProbBytesSize_eq_zero_of_bad (Or.inr (Or.inl h))] at hQ; exact hQ
    · tactic =>
        have h : bwenMaxDim < n.toNat := by unfold bwenMaxDim; rw [← hMd]; assumption
        rw [l0c1ProbBytesSize_eq_zero_of_bad (Or.inr (Or.inr (Or.inl h)))] at hQ; exact hQ
    · tactic =>
        have h : l0c1MaxP < p.toNat := by unfold l0c1MaxP; rw [← hMp]; assumption
        rw [l0c1ProbBytesSize_eq_zero_of_bad (Or.inr (Or.inr (Or.inr (Or.inl h))))] at hQ; exact hQ
    · tactic =>
        have h : ng.toNat ≠ 0 := fun hz => (by assumption : ng ≠ 0) (BitVec.eq_of_toNat_eq hz)
        rw [l0c1ProbBytesSize_eq_zero_of_bad (Or.inr (Or.inr (Or.inr (Or.inr h))))] at hQ; exact hQ
    · tactic =>
        have hn1 : 1 ≤ n.toNat := bv_pos_of_ne0 (by assumption)
        have hp1 : 1 ≤ p.toNat := bv_pos_of_ne0 (by assumption)
        have hnM : n.toNat ≤ bwenMaxDim :=
          Nat.le_of_not_lt (by unfold bwenMaxDim; rw [← hMd]; assumption)
        have hpM : p.toNat ≤ l0c1MaxP :=
          Nat.le_of_not_lt (by unfold l0c1MaxP; rw [← hMp]; assumption)
        have h0 : ng = 0 := by assumption
        have hng0 : ng.toNat = 0 := by rw [h0]; rfl
        rw [hng0, l0c1ProbBytesSize_eq_of_valid hn1 hnM hp1 hpM] at hQ
        have heq : (64 + n * p * 8 + n * 8 + p * 40) =
            BitVec.ofNat 64 (bwenWireHdrBytes + n.toNat * p.toNat * 8 + n.toNat * 8 + p.toNat *
              40) := by
          apply BitVec.eq_of_toNat_eq
          unfold bwenWireHdrBytes
          simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
            Nat.add_mod_mod, Nat.mod_add_mod, Nat.mod_mul_mod]
          congr 1
        rwa [heq]

theorem l0c1_work_bytes_wp (Γ : Env) :
    ∀ xs m Q X, l0c1WorkBytesSpec xs m Q X →
      Func.wp Γ l0c1_work_bytes_body xs m Q X := by
  rintro ⟨n, p, M, maxD, ⟨⟩⟩ mem Q X hQ
  dsimp only [l0c1WorkBytesSpec] at hQ
  have hMd := bv64_toNat_maxDim; have hMp := bv64_toNat_maxP
  sym =>
    fsteps
    · tactic =>
        have h0 : n = 0 := by assumption
        have h : n.toNat = 0 := by rw [h0]; rfl
        rw [l0c1WorkBytes_eq_zero_of_bad (Or.inl h)] at hQ; exact hQ
    · tactic =>
        have h0 : p = 0 := by assumption
        have h : p.toNat = 0 := by rw [h0]; rfl
        rw [l0c1WorkBytes_eq_zero_of_bad (Or.inr (Or.inl h))] at hQ; exact hQ
    · tactic =>
        have h0 : M = 0 := by assumption
        have h : M.toNat = 0 := by rw [h0]; rfl
        rw [l0c1WorkBytes_eq_zero_of_bad (Or.inr (Or.inr (Or.inl h)))] at hQ; exact hQ
    · tactic =>
        have h0 : maxD = 0 := by assumption
        have h : maxD.toNat = 0 := by rw [h0]; rfl
        rw [l0c1WorkBytes_eq_zero_of_bad (Or.inr (Or.inr (Or.inr (Or.inl h))))] at hQ; exact hQ
    · tactic =>
        have h : bwenMaxDim < n.toNat := by unfold bwenMaxDim; rw [← hMd]; assumption
        rw [l0c1WorkBytes_eq_zero_of_bad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))] at hQ
        exact hQ
    · tactic =>
        have h : l0c1MaxP < p.toNat := by unfold l0c1MaxP; rw [← hMp]; assumption
        rw [l0c1WorkBytes_eq_zero_of_bad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))]
          at hQ
        exact hQ
    · tactic =>
        have h : l0c1MaxM < M.toNat := (by assumption : (64 : BitVec 64).toNat < M.toNat)
        rw [l0c1WorkBytes_eq_zero_of_bad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          h)))))))] at hQ; exact hQ
    · tactic =>
        have hgt : p.toNat + 2 < maxD.toNat := by assumption
        rw [l0c1WorkBytes_eq_zero_of_bad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          hgt)))))))] at hQ
        exact hQ
    · tactic =>
        have hn1 : 1 ≤ n.toNat := bv_pos_of_ne0 (by assumption)
        have hp1 : 1 ≤ p.toNat := bv_pos_of_ne0 (by assumption)
        have hM1 : 1 ≤ M.toNat := bv_pos_of_ne0 (by assumption)
        have hd1 : 1 ≤ maxD.toNat := bv_pos_of_ne0 (by assumption)
        have hnM : n.toNat ≤ bwenMaxDim :=
          Nat.le_of_not_lt (by unfold bwenMaxDim; rw [← hMd]; assumption)
        have hpM : p.toNat ≤ l0c1MaxP :=
          Nat.le_of_not_lt (by unfold l0c1MaxP; rw [← hMp]; assumption)
        have hMM : M.toNat ≤ l0c1MaxM :=
          Nat.le_of_not_lt (by assumption : ¬((64 : BitVec 64).toNat < M.toNat))
        have hdM : maxD.toNat ≤ p.toNat + 2 := by assumption
        rw [l0c1WorkBytes_eq_of_valid hn1 hnM hp1 hpM hM1 hMM hd1 hdM] at hQ
        have hp7Lt : p.toNat + 7 < 2 ^ 64 :=
          Nat.lt_of_le_of_lt (Nat.add_le_add_right hpM 7) (by decide)
        have hAlLt : bwenAlign8 p.toNat < 2 ^ 64 :=
          Nat.lt_of_le_of_lt (Nat.div_mul_le_self (p.toNat + 7) 8) hp7Lt
        have hstr : ((p + 7) &&& ~~~7) = BitVec.ofNat 64 (bwenAlign8 p.toNat) := by
          apply BitVec.eq_of_toNat_eq
          change ((p + 7#64) &&& ~~~7#64).toNat = (BitVec.ofNat 64 (bwenAlign8 p.toNat)).toNat
          rw [bwenAlign8_bv_eq p hp7Lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAlLt]
        have h80 : (((80 : BitVec 64) + 7) &&& ~~~7) = BitVec.ofNat 64 (bwenAlign8 80) := by decide
        have h312 : (((312 : BitVec 64) + 7) &&& ~~~7) = BitVec.ofNat 64 (bwenAlign8 312) := by
          decide
        rw [hstr, h80, h312]
        have heq :
            (64 + M * 8 + M * p * 8 + BitVec.ofNat 64 (bwenAlign8 80) +
              BitVec.ofNat 64 (bwenAlign8 312) + 2 * n * 8 + p * 8 +
              BitVec.ofNat 64 (bwenAlign8 p.toNat) + maxD * BitVec.ofNat 64 (bwenAlign8 p.toNat) +
              maxD * 8 + 16 * BitVec.ofNat 64 (bwenAlign8 p.toNat) +
              16 * n * 8 + 128 * 8 + 32 * 8 + 16 * p * 8 + 16 * 64 * 16 + p * 8 + p * 8) =
            BitVec.ofNat 64 (bwenOutHdrBytes + M.toNat * 8 + M.toNat * p.toNat * 8 +
              bwenAlign8 80 + bwenAlign8 312 + 2 * n.toNat * 8 + p.toNat * 8 +
              bwenAlign8 p.toNat + maxD.toNat * bwenAlign8 p.toNat + maxD.toNat * 8 +
              l0c1TileB * bwenAlign8 p.toNat + l0c1TileB * n.toNat * 8 + 128 * 8 + 32 * 8 +
              l0c1TileB * p.toNat * 8 + l0c1TileB * 64 * 16 + p.toNat * 8 + p.toNat * 8) := by
          apply BitVec.eq_of_toNat_eq
          unfold bwenOutHdrBytes l0c1TileB
          have hA : bwenAlign8 p.toNat % 2 ^ 64 = bwenAlign8 p.toNat := Nat.mod_eq_of_lt hAlLt
          have h80m : bwenAlign8 80 % 2 ^ 64 = bwenAlign8 80 := by decide
          have h312m : bwenAlign8 312 % 2 ^ 64 = bwenAlign8 312 := by decide
          simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
            Nat.add_mod_mod, Nat.mod_add_mod, Nat.mod_mul_mod, hA, h80m, h312m,
            show (64 : BitVec 64).toNat = 64 from rfl, show (8 : BitVec 64).toNat = 8 from rfl,
            show (2 : BitVec 64).toNat = 2 from rfl, show (16 : BitVec 64).toNat = 16 from rfl,
            show (128 : BitVec 64).toNat = 128 from rfl, show (32 : BitVec 64).toNat = 32 from rfl]
        rw [heq]; exact hQ

/-! ## 3. `l0c1_parse_prob_bytes_wp` -/

theorem l0c1_parse_prob_bytes_wp (Γ : Env)
    (hSize : Γ.Has "l0c1_prob_bytes_size" l0c1ProbBytesSizeSpec) :
    ∀ xs m Q X, l0c1ParseProbBytesSpec xs m Q X →
      Func.wp Γ l0c1_parse_prob_bytes_body xs m Q X := by
  rintro ⟨bufPtr, blen, probOutPtr, ⟨⟩⟩ mem Q X ⟨pBs, ps0, R, hm, hblen, hpBs60, hQ⟩
  have hFalse : Q (false, ()) mem := hQ false ps0 mem hm (fun h => nomatch h)
  have h64 := bv64_toNat_maxM
  by_cases hBuf0 : bufPtr = 0#64
  · subst hBuf0; sym => fsteps; tactic => exact hFalse
  by_cases hProb0 : probOutPtr = 0#64
  · subst hProb0; sym => fsteps; tactic => exact hFalse
  by_cases hLt64 : blen.toNat < 64
  · sym => fsteps; tactic => exact hFalse
  by_cases hAlign : ((bufPtr ||| blen) &&& 7#64) = 0#64
  · have hBufMod : bufPtr.toNat % 8 = 0 := mod8_of_or_and7_left bufPtr blen hAlign
    have hLenMod : pBs.length % 8 = 0 := hblen ▸ mod8_of_or_and7_right bufPtr blen hAlign
    have h8div : pBs.length = 8 * (pBs.length / 8) :=
      (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hLenMod)).symm
    obtain ⟨pws, hpwsL, hpwsB⟩ :=
      GrindCheckers.Common.exists_words64 (pBs.length / 8) pBs h8div
    have h8pwsEq : 8 * pws.length = pBs.length := by rw [hpwsL, ← h8div]
    have h8le : 8 ≤ pws.length :=
      Nat.le_of_mul_le_mul_left (c := 8) (h8pwsEq.symm ▸ hblen ▸ Nat.le_of_not_lt hLt64) (by decide)
    have h8pws : 8 * pws.length ≤ 2 ^ 64 := h8pwsEq.symm ▸ nat_le_pow64_of_pow60 hpBs60
    have hSplit8 : array64 bufPtr pws =
        (array64 bufPtr [pws.getD 0 0#64, pws.getD 1 0#64, pws.getD 2 0#64, pws.getD 3 0#64,
            pws.getD 4 0#64, pws.getD 5 0#64, pws.getD 6 0#64, pws.getD 7 0#64] ⋆
          array64 (bufPtr + 64#64) (pws.drop 8)) := by
      rw [array64_split_at bufPtr pws 8 h8le, list_take8_eq pws h8le]
    have hmS : (array64 bufPtr [pws.getD 0 0#64, pws.getD 1 0#64, pws.getD 2 0#64,
          pws.getD 3 0#64, pws.getD 4 0#64, pws.getD 5 0#64, pws.getD 6 0#64,
          pws.getD 7 0#64] ⋆
        array64 probOutPtr ps0.toWords ⋆
        Shield (array64 (bufPtr + 64#64) (pws.drop 8) ⋆ R)) mem := by
      have hm1 : (array64 bufPtr pws ⋆ BwenL0C1ProbMem probOutPtr ps0 ⋆ R) mem := by
        rwa [array64_eq_bytes bufPtr pws h8pws, hpwsB]
      rw [hSplit8] at hm1; unfold BwenL0C1ProbMem at hm1; unfold Shield
      fperm hm1
    have hBack : ∀ (ps' : BwenL0C1ProbStruct) (m' : Mem 64),
        (array64 bufPtr [pws.getD 0 0#64, pws.getD 1 0#64, pws.getD 2 0#64, pws.getD 3 0#64,
            pws.getD 4 0#64, pws.getD 5 0#64, pws.getD 6 0#64, pws.getD 7 0#64] ⋆
          BwenL0C1ProbMem probOutPtr ps' ⋆
          Shield (array64 (bufPtr + 64#64) (pws.drop 8) ⋆ R)) m' →
        (bytes bufPtr pBs ⋆ BwenL0C1ProbMem probOutPtr ps' ⋆ R) m' := by
      intro ps' m' hm'
      rw [← hpwsB, ← array64_eq_bytes bufPtr pws h8pws, hSplit8]
      unfold Shield at hm'; fperm hm'
    unfold BwenL0C1ProbStruct.toWords at hmS
    clear hm
    sym =>
      fsteps
      all_goals ftactic => try exact hFalse
      ftactic =>
        let nW := pws.getD 2 0#64
        let pW := pws.getD 3 0#64
        let ngW := pws.getD 4 0#64
        have hmag : pws.getD 0 0#64 = bwenWireMagic := by assumption
        have hver : pws.getD 1 0#64 = bwenWireVersion := by assumption
        have hng0 : ngW = 0#64 := by assumption
        have hfl0 : pws.getD 5 0#64 = 0#64 := by assumption
        have hrv0 : pws.getD 6 0#64 = 0#64 := by assumption
        refine head_wp_call (vs := (nW, pW, ngW, ())) rfl
          (hSize (nW, pW, ngW, ()) mem _ X ?_)
        dsimp only [l0c1ProbBytesSizeSpec]
        let expNat := l0c1ProbBytesSize nW.toNat pW.toNat ngW.toNat
        let expBv := BitVec.ofNat 64 expNat
        have hexpLt := l0c1ProbBytesSize_lt_2_60 nW.toNat pW.toNat ngW.toNat
        have hexpBv : expBv.toNat = expNat := by
          dsimp only [expBv]; rw [BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (nat_lt_pow64_of_pow60 hexpLt)
        sym =>
          fsteps
          all_goals ftactic => try exact hFalse
          tactic =>
            have hszNe0 : expNat ≠ 0 := by
              have hne : expBv ≠ 0#64 := by assumption
              intro h0; exact hne (BitVec.eq_of_toNat_eq (hexpBv.trans h0))
            have ⟨hn1, hnM, hp1, hpM, hngN⟩ :=
              valid_dims_of_l0c1ProbBytesSize_ne_zero hszNe0
            have hblenEq : 8 * pws.length = l0c1ProbBytesSize nW.toNat pW.toNat 0 := by
              have hb : blen = expBv := by assumption
              have hbn := congrArg BitVec.toNat hb; rw [hexpBv] at hbn
              dsimp only [expNat] at hbn; rw [hngN] at hbn; rw [h8pwsEq, ← hblen, hbn]
            have htotEq : pws.getD 7 0#64 = BitVec.ofNat 64 (8 * pws.length) := by
              have ht : pws.getD 7 0#64 = expBv := by assumption
              apply BitVec.eq_of_toNat_eq
              rw [ht, hexpBv, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (h8pwsEq ▸ nat_lt_pow64_of_pow60 hpBs60)]
              dsimp only [expNat]; rw [hngN, ← hblenEq]
            let n := nW.toNat; let p := pW.toNat
            let pX' := bufPtr + 64#64
            let pY' := pX' + BitVec.ofNat 64 (8 * (n * p))
            let pLp' := pY' + BitVec.ofNat 64 (8 * n)
            let pLn' := pLp' + BitVec.ofNat 64 (8 * p)
            let pRho' := pLn' + BitVec.ofNat 64 (8 * p)
            let pLo' := pRho' + BitVec.ofNat 64 (8 * p)
            let pHi' := pLo' + BitVec.ofNat 64 (8 * p)
            let pb : L0C1ProbBufs := {
              xWs := (pws.drop 8).take (n * p)
              yWs := (pws.drop (8 + n * p)).take n
              lpWs := (pws.drop (8 + n * p + n)).take p
              lnWs := (pws.drop (8 + n * p + n + p)).take p
              rhoWs := (pws.drop (8 + n * p + n + 2 * p)).take p
              loWs := (pws.drop (8 + n * p + n + 3 * p)).take p
              hiWs := (pws.drop (8 + n * p + n + 4 * p)).take p }
            let ps' : BwenL0C1ProbStruct := {
              n := nW, p := pW, nGroups := 0#64
              pX := pX', pY := pY', pLamPos := pLp', pLamNeg := pLn'
              pRho := pRho', pLo := pLo', pHi := pHi' }
            have hLay : ParsedL0C1ProbLayout bufPtr pws ps' pb :=
              ⟨hBufMod, hmag, hver, rfl, rfl, hng0, hfl0, hrv0, rfl,
                hn1, hnM, hp1, hpM, hblenEq, htotEq,
                rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            obtain ⟨Rtail, hTo, hFrom⟩ :=
              l0c1_probBuf_split (probOutPtr := probOutPtr) (R := R) hLay
            have hPtrEq :
                bufPtr + (64#64 + nW * pW * 8#64) = pY' ∧
                bufPtr + (64#64 + nW * pW * 8#64 + nW * 8#64) = pLp' ∧
                bufPtr + (64#64 + nW * pW * 8#64 + nW * 8#64 + pW * 8#64) = pLn' ∧
                bufPtr + (64#64 + nW * pW * 8#64 + nW * 8#64 + pW * 8#64 + pW * 8#64) = pRho' ∧
                bufPtr + (64#64 + nW * pW * 8#64 + nW * 8#64 + pW * 8#64 + pW * 8#64 + pW * 8#64) =
                  pLo' ∧
                bufPtr + (64#64 + nW * pW * 8#64 + nW * 8#64 + pW * 8#64 + pW * 8#64 + pW * 8#64 +
                  pW * 8#64) = pHi' := by
              dsimp only [pY', pLp', pLn', pRho', pLo', pHi', pX', n, p]
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
                  Nat.add_mod_mod, Nat.mod_add_mod, Nat.mul_mod_mod, Nat.mod_mul_mod]
                congr 1; grind)
            refine hQ true ps' _ ?_ fun _ =>
              ⟨hBuf0, hProb0, pws, pb, Rtail, hpwsB, hLay,
                fun m0 hm0 => hTo m0 (by rwa [hpwsB]),
                fun m0 hm0 => by have := hFrom m0 hm0; rwa [hpwsB] at this⟩
            apply hBack
            unfold BwenL0C1ProbMem BwenL0C1ProbStruct.toWords
            dsimp only [ps']
            rw [← hPtrEq.1, ← hPtrEq.2.1, ← hPtrEq.2.2.1, ← hPtrEq.2.2.2.1,
              ← hPtrEq.2.2.2.2.1, ← hPtrEq.2.2.2.2.2]
            framecalc
  · sym => fsteps; tactic => exact hFalse

/-! ## 4. `l0c1_validate_prob_wp` -/

private def ValColOk (pb : L0C1ProbBufs) (lam0Ws compWs : List (BitVec 64))
    (nComps flags : BitVec 64) (k : Nat) : Prop :=
  f64IsFinite (pb.lpWs.getD k 0#64) = true ∧ 0 ≤ f64ValRat (pb.lpWs.getD k 0#64) ∧
  f64IsFinite (pb.lnWs.getD k 0#64) = true ∧ 0 ≤ f64ValRat (pb.lnWs.getD k 0#64) ∧
  f64IsFinite (pb.rhoWs.getD k 0#64) = true ∧ 0 ≤ f64ValRat (pb.rhoWs.getD k 0#64) ∧
  (∃ loO hiO, decodeLoBound (pb.loWs.getD k 0#64) = some loO ∧
    decodeHiBound (pb.hiWs.getD k 0#64) = some hiO ∧
    loSat loO 0 ∧ hiSat hiO 0 ∧ optBoundLe loO hiO = true) ∧
  f64IsFinite (lam0Ws.getD k 0#64) = true ∧ 0 ≤ f64ValRat (lam0Ws.getD k 0#64) ∧
  (l0c1HasCompDist flags = true → (compWs.getD k 0#64).toNat < nComps.toNat)

private theorem mkValidatedL0C1Prob {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs}
    {lam0Ws compWs : List (BitVec 64)} {nComps flags : BitVec 64}
    (hn1 : 1 ≤ ps.n.toNat) (hnM : ps.n.toNat ≤ bwenMaxDim)
    (hp1 : 1 ≤ ps.p.toNat) (hpM : ps.p.toNat ≤ l0c1MaxP)
    (hng0 : ps.nGroups = 0#64)
    (hpXNe : ps.pX ≠ 0#64) (hpYNe : ps.pY ≠ 0#64) (hpLpNe : ps.pLamPos ≠ 0#64)
    (hpLnNe : ps.pLamNeg ≠ 0#64) (hpRhoNe : ps.pRho ≠ 0#64)
    (hpLoNe : ps.pLo ≠ 0#64) (_hpHiNe : ps.pHi ≠ 0#64)
    (hxL : pb.xWs.length = ps.n.toNat * ps.p.toNat) (hyL : pb.yWs.length = ps.n.toNat)
    (hlpL : pb.lpWs.length = ps.p.toNat) (hlnL : pb.lnWs.length = ps.p.toNat)
    (hrhoL : pb.rhoWs.length = ps.p.toNat) (hloL : pb.loWs.length = ps.p.toNat)
    (hhiL : pb.hiWs.length = ps.p.toNat)
    (hcdOk : if l0c1HasCompDist flags then 1 ≤ nComps.toNat ∧ nComps.toNat ≤ ps.p.toNat
      else nComps.toNat = 0)
    (hyAll : ∀ k : Fin ps.n.toNat, f64IsFinite (pb.yWs.getD k.val 0#64) = true)
    (hall : ∀ k : Fin ps.p.toNat, ValColOk pb lam0Ws compWs nComps flags k.val) :
    ∃ P : UnifiedProb,
      ValidatedL0C1Prob ps pb P ∧
      let lam0 : RVec P.p := fun j => f64ValRat (lam0Ws.getD j.val 0#64)
      let compId : Fin P.p → Nat := fun j =>
        if l0c1HasCompDist flags then (compWs.getD j.val 0#64).toNat else 0
      L0C1ValidProb P lam0 flags nComps.toNat compId ∧
      (∀ j : Fin P.p, f64IsFinite (lam0Ws.getD j.val 0#64) = true) := by
  let loFn : Fin ps.p.toNat → Option Rat := fun k =>
    (decodeLoBound (pb.loWs.getD k.val 0#64)).getD none
  let hiFn : Fin ps.p.toNat → Option Rat := fun k =>
    (decodeHiBound (pb.hiWs.getD k.val 0#64)).getD none
  have hloDec : ∀ k : Fin ps.p.toNat, decodeLoBound (pb.loWs.getD k.val 0#64) = some (loFn k) := by
    intro k; obtain ⟨loO, _, hdl, _⟩ := (hall k).2.2.2.2.2.2.1; dsimp only [loFn]; rw [hdl]; rfl
  have hhiDec : ∀ k : Fin ps.p.toNat, decodeHiBound (pb.hiWs.getD k.val 0#64) = some (hiFn k) := by
    intro k; obtain ⟨_, hiO, _, hdh, _⟩ := (hall k).2.2.2.2.2.2.1; dsimp only [hiFn]; rw [hdh]; rfl
  have hbox : ∀ k : Fin ps.p.toNat, optBoundLe (loFn k) (hiFn k) = true := by
    intro k; obtain ⟨loO, hiO, hdl, hdh, _, _, hopt⟩ := (hall k).2.2.2.2.2.2.1
    dsimp only [loFn, hiFn]; rw [hdl, hdh]; exact hopt
  have hzero : ∀ k : Fin ps.p.toNat, loSat (loFn k) 0 ∧ hiSat (hiFn k) 0 := by
    intro k; obtain ⟨loO, hiO, hdl, hdh, hl0, hh0, _⟩ := (hall k).2.2.2.2.2.2.1
    dsimp only [loFn, hiFn]; rw [hdl, hdh]; exact ⟨hl0, hh0⟩
  let P : UnifiedProb := {
    n := ps.n.toNat, p := ps.p.toNat, ng := 0
    hn := ⟨hn1, hnM⟩, hp := ⟨hp1, Nat.le_trans hpM (by decide)⟩
    hng := Nat.zero_le _
    X := fun i j =>
      if f64IsFinite (pb.xWs.getD (j.val * ps.n.toNat + i.val) 0#64)
      then f64ValRat (pb.xWs.getD (j.val * ps.n.toNat + i.val) 0#64) else 0
    y := fun i => f64ValRat (pb.yWs.getD i.val 0#64)
    lamPos := fun j => f64ValRat (pb.lpWs.getD j.val 0#64)
    lamNeg := fun j => f64ValRat (pb.lnWs.getD j.val 0#64)
    rho := fun j => f64ValRat (pb.rhoWs.getD j.val 0#64)
    lo := loFn, hi := hiFn
    hlamPos := fun j => (hall j).2.1
    hlamNeg := fun j => (hall j).2.2.2.1
    hrho := fun j => (hall j).2.2.2.2.2.1
    hbox := hbox
    gPtr := fun k => if k.val = 0 then 0 else ps.p.toNat
    gKind := fun _ => .bwen
    gWeight := fun _ => 0
    hgPtr0 := rfl
    hgPtrLast := by simp
    hgPtrMono := fun g => by
      have h0 : g.val = 0 := by
        have hlt1 : g.val < 1 := g.isLt
        exact Nat.eq_zero_of_le_zero (Nat.le_sub_one_of_lt hlt1)
      simp [Nat.lt_of_lt_of_le Nat.zero_lt_one hp1]
    hgWeight := fun _ => Rat.le_refl }
  refine ⟨P, ?_, ?_, fun j => (hall j).2.2.2.2.2.2.2.1⟩
  · exact ⟨rfl, rfl, hng0, rfl, fun _ => rfl, fun _ => rfl,
      hn1, hnM, hp1, hpM, hpXNe, hpYNe, hpLpNe, hpLnNe, hpRhoNe, hpLoNe,
      hxL, hyL, hlpL, hlnL, hrhoL, hloL, hhiL,
      fun i j hf => by dsimp only [P]; rw [ite_eq_left hf],
      fun i => ⟨hyAll i, rfl⟩,
      fun j => ⟨(hall j).1, rfl, (hall j).2.1⟩,
      fun j => ⟨(hall j).2.2.1, rfl, (hall j).2.2.2.1⟩,
      fun j => ⟨(hall j).2.2.2.2.1, rfl, (hall j).2.2.2.2.2.1⟩,
      hloDec, hhiDec, hzero⟩
  · refine ⟨rfl, fun _ => rfl, hpM,
      fun j => ⟨(hzero j).1, (hzero j).2, (hall j).2.2.2.2.2.2.2.2.1⟩, ?_⟩
    by_cases hcd : l0c1HasCompDist flags = true
    · rw [ite_eq_left hcd] at hcdOk ⊢
      exact ⟨hcdOk.1, hcdOk.2, fun j => by
        dsimp only; rw [ite_eq_left hcd]; exact (hall j).2.2.2.2.2.2.2.2.2 hcd⟩
    · rw [ite_eq_right hcd] at hcdOk ⊢
      exact hcdOk

private theorem val_f64_nn {ws : List (BitVec 64)} {j : Nat} (hj : j < ws.length)
    (hexp : ws[j]'hj &&& 0x7FF0000000000000#64 ≠ 0x7FF0000000000000#64)
    (hge : fcmpLeaf .ge .d (ws[j]'hj) 0#64 = true) :
    f64IsFinite (ws.getD j 0#64) = true ∧ 0 ≤ f64ValRat (ws.getD j 0#64) := by
  have heq := getElem_eq_getD ws 0#64 hj rfl
  have hF : f64IsFinite (ws.getD j 0#64) = true := heq ▸ (f64IsFinite_iff_expMask _).mpr hexp
  exact ⟨hF, (fcmpLeaf_ge_zero_iff hF).mp (heq ▸ hge)⟩

private c0_subexpr! validateLoop2Sub from l0c1_validate_prob_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_jnz 1, jnzF]

private theorem validate_loop2_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr compPtr nComps flags : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {lam0Ws compWs : List (BitVec 64)}
    {Rsh : Mem 64 → Prop} {mem : Mem 64}
    (hn1 : 1 ≤ ps.n.toNat) (hnM : ps.n.toNat ≤ bwenMaxDim)
    (hp1 : 1 ≤ ps.p.toNat) (hpM : ps.p.toNat ≤ l0c1MaxP)
    (hng0 : ps.nGroups = 0#64)
    (hpXNe : ps.pX ≠ 0#64) (hpYNe : ps.pY ≠ 0#64) (hpLpNe : ps.pLamPos ≠ 0#64)
    (hpLnNe : ps.pLamNeg ≠ 0#64) (hpRhoNe : ps.pRho ≠ 0#64)
    (hpLoNe : ps.pLo ≠ 0#64) (hpHiNe : ps.pHi ≠ 0#64)
    (hxL : pb.xWs.length = ps.n.toNat * ps.p.toNat) (hyL : pb.yWs.length = ps.n.toNat)
    (hlpL : pb.lpWs.length = ps.p.toNat) (hlnL : pb.lnWs.length = ps.p.toNat)
    (hrhoL : pb.rhoWs.length = ps.p.toNat) (hloL : pb.loWs.length = ps.p.toNat)
    (hhiL : pb.hiWs.length = ps.p.toNat) (hlam0L : lam0Ws.length = ps.p.toNat)
    (hCompPre : l0c1HasCompDist flags = true → compWs.length = ps.p.toNat)
    (hcdOk : if l0c1HasCompDist flags then 1 ≤ nComps.toNat ∧ nComps.toNat ≤ ps.p.toNat
      else nComps.toNat = 0)
    (hyAll : ∀ k : Fin ps.n.toNat, f64IsFinite (pb.yWs.getD k.val 0#64) = true)
    (hmU : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆
      array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      array64 lam0Ptr lam0Ws ⋆
      (if l0c1HasCompDist flags then array64 compPtr compWs else emp) ⋆ Rsh) mem)
    (hQ : ∀ ok : Bool,
      (ok = true → ∃ P : UnifiedProb,
        ValidatedL0C1Prob ps pb P ∧
        let lam0 : RVec P.p := fun j => f64ValRat (lam0Ws.getD j.val 0#64)
        let compId : Fin P.p → Nat := fun j =>
          if l0c1HasCompDist flags then (compWs.getD j.val 0#64).toNat else 0
        L0C1ValidProb P lam0 flags nComps.toNat compId ∧
        (∀ j : Fin P.p, f64IsFinite (lam0Ws.getD j.val 0#64) = true)) →
      Q (ok, ()) mem) :
    wp Γ Q X (validateLoop2Sub probPtr lam0Ptr compPtr nComps ps.p
      (decide ((flags &&& 2#64) != 0#64))) mem := by
  unfold validateLoop2Sub
  have hFalse : Q (false, ()) mem := hQ false (fun h => nomatch h)
  by_cases hcd : l0c1HasCompDist flags = true
  · rw [ite_eq_left hcd] at hmU
    have hcompL : compWs.length = ps.p.toNat := hCompPre hcd
    have hcdEq : decide ((flags &&& 2#64) != 0#64) = true := hcd
    rw [hcdEq]
    have hmU2 : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
          ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        array64 lam0Ptr lam0Ws ⋆ array64 compPtr compWs ⋆
        Shield (array64 ps.pY pb.yWs ⋆ Rsh)) mem := by
      unfold Shield; fperm hmU
    clear hmU
    sym =>
      fsteps
      ftactic =>
        refine wp_loop_inv_same (ts := [i64])
          (fun (j, ()) => j.toNat ≤ ps.p.toNat ∧
            ∀ k : Fin ps.p.toNat, k.val < j.toNat →
              ValColOk pb lam0Ws compWs nComps flags k.val)
          (fun (j, ()) => ps.p.toNat - j.toNat)
          (fun J hJ => by sym => fsteps; tactic =>
            exact ⟨Nat.zero_le _, fun _ hk => by simp at hk⟩)
          (fun J (j, ()) ⟨hjLe, hjInv⟩ ih => ?_)
        sym =>
          fstep; fstep
          · fsteps
            all_goals ftactic => try exact hFalse
            · tactic =>
                have hjLt : j.toNat < ps.p.toNat := by
                  first | assumption | exact Nat.lt_of_not_ge (by assumption)
                rw [bv_inc j hjLt hpM rfl]; exact n_sub_lt hjLt
            · tactic =>
                have hjLt : j.toNat < ps.p.toNat := by
                  first | assumption | exact Nat.lt_of_not_ge (by assumption)
                have hj1 := bv_inc j hjLt hpM rfl
                have ⟨hlpF, hlpNN⟩ := val_f64_nn (hlpL ▸ hjLt) (by assumption) (by assumption)
                have ⟨hlnF, hlnNN⟩ := val_f64_nn (hlnL ▸ hjLt) (by assumption) (by assumption)
                have ⟨hrhoF, hrhoNN⟩ := val_f64_nn (hrhoL ▸ hjLt) (by assumption) (by assumption)
                have ⟨hl0F, hl0NN⟩ := val_f64_nn (hlam0L ▸ hjLt) (by assumption) (by assumption)
                have hloE := getElem_eq_getD pb.loWs 0#64 (hloL ▸ hjLt) rfl
                have hhiE := getElem_eq_getD pb.hiWs 0#64 (hhiL ▸ hjLt) rfl
                have hbd := lo_hi_zero_decoded_of_checks
                  (lj := pb.loWs.getD j.toNat 0#64) (hj := pb.hiWs.getD j.toNat 0#64)
                  (by change _ % 2 ^ 63 ≤ _; rw [← hloE]; assumption)
                  (by change _ % 2 ^ 63 ≤ _; rw [← hhiE]; assumption)
                  (by rw [← hloE]; assumption) (by rw [← hhiE]; assumption)
                  (by rw [← hloE]; assumption) (by rw [← hhiE]; assumption)
                have hcidLt : (compWs.getD j.toNat 0#64).toNat < nComps.toNat := by
                  rw [← getElem_eq_getD compWs 0#64 (hcompL ▸ hjLt) rfl]
                  first | assumption | exact Nat.lt_of_not_ge (by assumption)
                refine ⟨hj1.symm ▸ hjLt, fun k hk => ?_⟩
                rw [hj1] at hk
                by_cases hkj : k.val = j.toNat
                · rw [hkj]; exact ⟨hlpF, hlpNN, hlnF, hlnNN, hrhoF, hrhoNN, hbd,
                    hl0F, hl0NN, fun _ => hcidLt⟩
                · exact hjInv k (n_lt_succ_ne hk hkj)
          · fsteps_nogrp
            tactic =>
              have hjEq : j.toNat = ps.p.toNat := Nat.le_antisymm hjLe
                (by first | assumption | exact Nat.le_of_not_lt (by assumption))
              exact hQ true fun _ => mkValidatedL0C1Prob hn1 hnM hp1 hpM hng0
                hpXNe hpYNe hpLpNe hpLnNe hpRhoNe hpLoNe hpHiNe
                hxL hyL hlpL hlnL hrhoL hloL hhiL hcdOk hyAll
                (fun k => hjInv k (hjEq.symm ▸ k.isLt))
  · have hcdF : l0c1HasCompDist flags = false := Bool.eq_false_iff.mpr hcd
    rw [ite_eq_right hcd] at hmU
    have hcdEq : decide ((flags &&& 2#64) != 0#64) = false := hcdF
    rw [hcdEq]
    have hmU2 : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
          ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        array64 lam0Ptr lam0Ws ⋆ Shield (array64 ps.pY pb.yWs ⋆ Rsh)) mem := by
      rw [sep_emp] at hmU; unfold Shield; fperm hmU
    clear hmU
    sym =>
      fsteps
      ftactic =>
        refine wp_loop_inv_same (ts := [i64])
          (fun (j, ()) => j.toNat ≤ ps.p.toNat ∧
            ∀ k : Fin ps.p.toNat, k.val < j.toNat →
              ValColOk pb lam0Ws compWs nComps flags k.val)
          (fun (j, ()) => ps.p.toNat - j.toNat)
          (fun J hJ => by sym => fsteps; tactic =>
            exact ⟨Nat.zero_le _, fun _ hk => by simp at hk⟩)
          (fun J (j, ()) ⟨hjLe, hjInv⟩ ih => ?_)
        sym =>
          fstep; fstep
          · fsteps
            all_goals ftactic => try exact hFalse
            · tactic =>
                have hjLt : j.toNat < ps.p.toNat := by
                  first | assumption | exact Nat.lt_of_not_ge (by assumption)
                rw [bv_inc j hjLt hpM rfl]; exact n_sub_lt hjLt
            · tactic =>
                have hjLt : j.toNat < ps.p.toNat := by
                  first | assumption | exact Nat.lt_of_not_ge (by assumption)
                have hj1 := bv_inc j hjLt hpM rfl
                have ⟨hlpF, hlpNN⟩ := val_f64_nn (hlpL ▸ hjLt) (by assumption) (by assumption)
                have ⟨hlnF, hlnNN⟩ := val_f64_nn (hlnL ▸ hjLt) (by assumption) (by assumption)
                have ⟨hrhoF, hrhoNN⟩ := val_f64_nn (hrhoL ▸ hjLt) (by assumption) (by assumption)
                have ⟨hl0F, hl0NN⟩ := val_f64_nn (hlam0L ▸ hjLt) (by assumption) (by assumption)
                have hloE := getElem_eq_getD pb.loWs 0#64 (hloL ▸ hjLt) rfl
                have hhiE := getElem_eq_getD pb.hiWs 0#64 (hhiL ▸ hjLt) rfl
                have hbd := lo_hi_zero_decoded_of_checks
                  (lj := pb.loWs.getD j.toNat 0#64) (hj := pb.hiWs.getD j.toNat 0#64)
                  (by change _ % 2 ^ 63 ≤ _; rw [← hloE]; assumption)
                  (by change _ % 2 ^ 63 ≤ _; rw [← hhiE]; assumption)
                  (by rw [← hloE]; assumption) (by rw [← hhiE]; assumption)
                  (by rw [← hloE]; assumption) (by rw [← hhiE]; assumption)
                refine ⟨hj1.symm ▸ hjLt, fun k hk => ?_⟩
                rw [hj1] at hk
                by_cases hkj : k.val = j.toNat
                · rw [hkj]; exact ⟨hlpF, hlpNN, hlnF, hlnNN, hrhoF, hrhoNN, hbd,
                    hl0F, hl0NN, fun h => absurd h hcd⟩
                · exact hjInv k (n_lt_succ_ne hk hkj)
          · fsteps_nogrp
            tactic =>
              have hjEq : j.toNat = ps.p.toNat := Nat.le_antisymm hjLe
                (by first | assumption | exact Nat.le_of_not_lt (by assumption))
              exact hQ true fun _ => mkValidatedL0C1Prob hn1 hnM hp1 hpM hng0
                hpXNe hpYNe hpLpNe hpLnNe hpRhoNe hpLoNe hpHiNe
                hxL hyL hlpL hlnL hrhoL hloL hhiL hcdOk hyAll
                (fun k => hjInv k (hjEq.symm ▸ k.isLt))

theorem l0c1_validate_prob_wp (Γ : Env) :
    ∀ xs m Q X, l0c1ValidateProbSpec xs m Q X →
      Func.wp Γ l0c1_validate_prob_body xs m Q X := by
  rintro ⟨probPtr, lam0Ptr, compPtr, nComps, flags, ⟨⟩⟩ mem Q X
    ⟨ps, pb, lam0Ws, compWs, R, hm, hCompPre,
     hxL, hyL, hlpL, hlnL, hrhoL, hloL, hhiL, hlam0L, hQ⟩
  have hFalse : Q (false, ()) mem := hQ false (fun h => nomatch h)
  have hMd := bv64_toNat_maxDim; have hMp := bv64_toNat_maxP
  unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords at hm
  obtain ⟨Rsh, hRshDef⟩ : ∃ Rsh : Mem 64 → Prop, Rsh = Shield (array64 ps.pX pb.xWs ⋆ R) := ⟨_, rfl⟩
  have hmU : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆
      array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      array64 lam0Ptr lam0Ws ⋆
      (if l0c1HasCompDist flags then array64 compPtr compWs else emp) ⋆ Rsh) mem := by
    rw [hRshDef]; unfold Shield; fperm hm
  clear hRshDef hm
  sym =>
    fsteps
    all_goals ftactic => try exact hFalse
    all_goals ftactic =>
      have hn1 : 1 ≤ ps.n.toNat := bv_pos_of_ne0 (by assumption)
      have hp1 : 1 ≤ ps.p.toNat := bv_pos_of_ne0 (by assumption)
      have hnM : ps.n.toNat ≤ bwenMaxDim :=
        Nat.le_of_not_lt (by unfold bwenMaxDim; rw [← hMd]; assumption)
      have hpM : ps.p.toNat ≤ l0c1MaxP :=
        Nat.le_of_not_lt (by unfold l0c1MaxP; rw [← hMp]; assumption)
      have hng0 : ps.nGroups = 0#64 := by assumption
      have hpXNe : ps.pX ≠ 0#64 := by assumption
      have hpYNe : ps.pY ≠ 0#64 := by assumption
      have hpLpNe : ps.pLamPos ≠ 0#64 := by assumption
      have hpLnNe : ps.pLamNeg ≠ 0#64 := by assumption
      have hpRhoNe : ps.pRho ≠ 0#64 := by assumption
      have hpLoNe : ps.pLo ≠ 0#64 := by assumption
      have hpHiNe : ps.pHi ≠ 0#64 := by assumption
      have hcdOk : if l0c1HasCompDist flags then 1 ≤ nComps.toNat ∧ nComps.toNat ≤ ps.p.toNat
          else nComps.toNat = 0 := by
        by_cases hcd : l0c1HasCompDist flags = true
        · rw [ite_eq_left hcd]
          have hnc1 : 1 ≤ nComps.toNat := by
            first
            | (have h0 : (flags &&& 2) = 0 := by assumption
               exfalso; unfold l0c1HasCompDist l0c1FlagCompDist at hcd; simp at hcd; exact hcd h0)
            | exact bv_pos_of_ne0 (by assumption)
          have hncP : nComps.toNat ≤ ps.p.toNat := by
            first
            | (have h0 : (flags &&& 2) = 0 := by assumption
               exfalso; unfold l0c1HasCompDist l0c1FlagCompDist at hcd; simp at hcd; exact hcd h0)
            | assumption
            | exact Nat.le_of_not_lt (by assumption)
          exact ⟨hnc1, hncP⟩
        · rw [ite_eq_right hcd]
          first
          | (have hne : (flags &&& 2) ≠ 0 := by assumption
             exfalso; exact hcd (by
               unfold l0c1HasCompDist l0c1FlagCompDist
               exact bne_iff_ne.mpr hne))
          | (have h0 : nComps = 0 := (by assumption)
             rw [h0]; rfl)
      refine wp_loop_inv_same (ts := [i64])
        (fun (i, ()) => i.toNat ≤ ps.n.toNat ∧
          ∀ k : Fin ps.n.toNat, k.val < i.toNat →
            f64IsFinite (pb.yWs.getD k.val 0#64) = true)
        (fun (i, ()) => ps.n.toNat - i.toNat)
        (fun J hJ => by
          sym => fsteps; tactic => exact ⟨Nat.zero_le _, fun _ hk => by simp at hk⟩)
        (fun J (i, ()) ⟨hiLe, hyInv⟩ ih => ?_)
      sym =>
        fsteps
        · tactic =>
            have hiLt : i.toNat < ps.n.toNat := by
              first | assumption | exact Nat.lt_of_not_ge (by assumption)
            rw [bv_inc i hiLt hnM rfl]; exact n_sub_lt hiLt
        · tactic =>
            have hiLt : i.toNat < ps.n.toNat := by
              first | assumption | exact Nat.lt_of_not_ge (by assumption)
            have hi1 := bv_inc i hiLt hnM rfl
            refine ⟨hi1.symm ▸ hiLt, fun k hk => ?_⟩
            rw [hi1] at hk
            by_cases hki : k.val = i.toNat
            · rw [← getElem_eq_getD pb.yWs 0#64 (hyL ▸ hiLt) hki.symm]
              exact (f64IsFinite_iff_expMask _).mpr (by assumption)
            · exact hyInv k (n_lt_succ_ne hk hki)
        · tactic => exact hFalse
        · ftactic =>
            have hiEq : i.toNat = ps.n.toNat := Nat.le_antisymm hiLe
              (by first | assumption | exact Nat.le_of_not_lt (by assumption))
            have hyAll : ∀ k : Fin ps.n.toNat, f64IsFinite (pb.yWs.getD k.val 0#64) = true :=
              fun k => hyInv k (hiEq.symm ▸ k.isLt)
            exact validate_loop2_wp hn1 hnM hp1 hpM hng0 hpXNe hpYNe hpLpNe hpLnNe
              hpRhoNe hpLoNe hpHiNe hxL hyL hlpL hlnL hrhoL hloL hhiL hlam0L
              hCompPre hcdOk hyAll hmU hQ

/-! ## 5. `l0c1_half_conj_hi_wp` & `l0c1_coord_conj_hi_wp` -/

private theorem l0c1_half_conj_hi_body_eq :
    Src.L0CardChecker.l0c1_half_conj_hi_body = Src.Checker.bwen_half_conj_hi_body := by
  c0_kernel_rfl

theorem l0c1_half_conj_hi_wp (Γ : Env)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec) :
    ∀ xs m Q X, bwenHalfConjHiSpec xs m Q X →
      Func.wp Γ l0c1_half_conj_hi_body xs m Q X := by
  rw [l0c1_half_conj_hi_body_eq]
  exact Checker.HalfCoordConj.bwen_half_conj_hi_wp Γ hSubHi hMulLo hMulHi hDivHi

theorem l0c1_coord_conj_hi_wp (Γ : Env)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hHalf : Γ.Has "l0c1_half_conj_hi" bwenHalfConjHiSpec) :
    ∀ xs m Q X, l0c1CoordConjHiSpec xs m Q X →
      Func.wp Γ l0c1_coord_conj_hi_body xs m Q X := by
  rintro ⟨probPtr, j, vLo, vHi, ⟨⟩⟩ mem Q X ⟨ps, pb, P, R, hj, hm, hVal, hQ⟩
  let jF : Fin P.p := ⟨j.toNat, hj⟩
  have hPp := hVal.hp; have hLpL := hVal.hlpL; have hLnL := hVal.hlnL
  have hRhoL := hVal.hrhoL; have hLoL := hVal.hloL; have hHiL := hVal.hhiL
  have ⟨hlpF, hlpV, _⟩ := hVal.hlpFin jF
  have ⟨hlnF, hlnV, _⟩ := hVal.hlnFin jF
  have ⟨hrhoF, hrhoV, _⟩ := hVal.hrhoFin jF
  have hloDec := hVal.hloDec jF
  have hhiDec := hVal.hhiDec jF
  have hPinf : Q (ivPInfBits, ()) mem :=
    hQ ivPInfBits fun hf => by rw [f64IsFinite_pinf] at hf; cases hf
  have hQnan : Q (ivQNaNBits, ()) mem :=
    hQ ivQNaNBits fun hf => by rw [f64IsFinite_qnan] at hf; cases hf
  unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords at hm
  obtain ⟨Rsh, hRshDef⟩ : ∃ Rsh : Mem 64 → Prop, Rsh = Shield (
      array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ R) := ⟨_, rfl⟩
  have hmU : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆ Rsh) mem := by
    rw [hRshDef]; unfold Shield; fperm hm
  clear hRshDef hm
  have hPpMax : P.p ≤ l0c1MaxP := hVal.hpM
  have hj58 : j.toNat < 2 ^ 58 := Nat.lt_of_lt_of_le hj (Nat.le_trans hPpMax (by decide))
  have hjLp : j.toNat < pb.lpWs.length := hLpL ▸ hj
  have hjLn : j.toNat < pb.lnWs.length := hLnL ▸ hj
  have hjRho : j.toNat < pb.rhoWs.length := hRhoL ▸ hj
  have hjLo : j.toNat < pb.loWs.length := hLoL ▸ hj
  have hjHi : j.toNat < pb.hiWs.length := hHiL ▸ hj
  dsimp only [Func.wp, l0c1_coord_conj_hi_body]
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
          have hlpEq := getElem_eq_getD pb.lpWs 0#64 hjLp rfl
          have hlnEq := getElem_eq_getD pb.lnWs 0#64 hjLn rfl
          have hrhoEq := getElem_eq_getD pb.rhoWs 0#64 hjRho rfl
          have hloEq := getElem_eq_getD pb.loWs 0#64 hjLo rfl
          have hhiEq := getElem_eq_getD pb.hiWs 0#64 hjHi rfl
          let lj : BitVec 64 := pb.loWs.getD j.toNat 0#64
          let hjW : BitVec 64 := pb.hiWs.getD j.toNat 0#64
          have hNoPos : fcmpLeaf .ge .d hjW 0#64 = false →
              ∀ z : Rat, 0 ≤ z → hiSat (P.hi jF) z → False := by
            intro hgeF z hz hhiS
            rcases decodeHiBound_cases hhiDec with ⟨hfin, hopt⟩ | ⟨hpi, _⟩
            · rw [hopt] at hhiS; dsimp only [hiSat] at hhiS; dsimp only [hjW, jF] at hgeF hfin hhiS
              have h0 : 0 ≤ f64ValRat (pb.hiWs.getD j.toNat 0#64) := Rat.le_trans hz hhiS
              have := (fcmpLeaf_ge_zero_iff hfin).mpr h0; rw [hgeF] at this; cases this
            · dsimp only [hjW, jF] at hgeF hpi; rw [hpi, fcmpLeaf_ge_zero_pinf] at hgeF; cases hgeF
          have hNoNeg : fcmpLeaf .le .d lj 0#64 = false →
              ∀ y : Rat, 0 ≤ y → loSat (P.lo jF) (-y) → False := by
            intro hleF y hy hloS
            rcases decodeLoBound_cases hloDec with ⟨hfin, hopt⟩ | ⟨hni, _⟩
            · rw [hopt] at hloS; dsimp only [loSat] at hloS; dsimp only [lj, jF] at hleF hfin hloS
              have hgt : 0 < f64ValRat (pb.loWs.getD j.toNat 0#64) := by
                by_cases h0 : f64ValRat (pb.loWs.getD j.toNat 0#64) ≤ 0
                · have := (fcmpLeaf_le_zero_iff hfin).mpr h0; rw [hleF] at this; cases this
                · exact Rat.not_le.mp h0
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
                        have hgeT : fcmpLeaf .ge .d (pb.hiWs[j.toNat]'hjHi) 0#64 = true :=
                          by assumption
                        have hleT : fcmpLeaf .le .d (pb.loWs[j.toNat]'hjLo) 0#64 = true :=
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
                        have hgeT : fcmpLeaf .ge .d (pb.hiWs[j.toNat]'hjHi) 0#64 = true :=
                          by assumption
                        have hleT : fcmpLeaf .le .d (pb.loWs[j.toNat]'hjLo) 0#64 = true :=
                          by assumption
                        have hgtF : fcmpLeaf .gt .d psiPos psiNeg = false := by assumption
                        rw [hhiEq] at hgeT; rw [hloEq] at hleT
                        obtain ⟨hpF, hpB⟩ := hPosBd hgeT
                        obtain ⟨hnF, hnB⟩ := hNegBd hleT
                        have hleP : f64ValRat psiPos ≤ f64ValRat psiNeg := by
                          by_cases hle' : f64ValRat psiPos ≤ f64ValRat psiNeg
                          · exact hle'
                          · exfalso
                            have h1 := (fcmpLeaf_eq_rat_gt hpF hnF).mpr (Rat.not_le.mp hle')
                            rw [hgtF] at h1; cases h1
                        exact hQ psiNeg fun _ => ⟨hvloF, hvhiF, fun v z hvl hvh hloS hhiS =>
                          P.coordConj_split jF v (f64ValRat psiNeg)
                            (fun z' hz' hlo' hhi' =>
                              Rat.le_trans (hpB v z' hvl hvh hz' hlo' hhi') hleP)
                            (fun y' hy' hlo' hhi' => hnB v y' hvl hvh hy' hlo' hhi') z hloS hhiS⟩
                    · tactic =>
                        have hgeT : fcmpLeaf .ge .d (pb.hiWs[j.toNat]'hjHi) 0#64 = true :=
                          by assumption
                        have hleF : fcmpLeaf .le .d (pb.loWs[j.toNat]'hjLo) 0#64 = false :=
                          by assumption
                        rw [hhiEq] at hgeT; rw [hloEq] at hleF
                        obtain ⟨_, hpB⟩ := hPosBd hgeT
                        exact hQ psiPos fun _ => ⟨hvloF, hvhiF, fun v z hvl hvh hloS hhiS =>
                          P.coordConj_split jF v (f64ValRat psiPos)
                            (fun z' hz' hlo' hhi' => hpB v z' hvl hvh hz' hlo' hhi')
                            (fun y' hy' hlo' _ => False.elim (hNoNeg hleF y' hy' hlo')) z hloS hhiS⟩
                    · tactic =>
                        have hgeF : fcmpLeaf .ge .d (pb.hiWs[j.toNat]'hjHi) 0#64 = false :=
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
                            have hltT : fcmpLeaf .lt .d (pb.hiWs[j.toNat]'hjHi) 0 = true :=
                              by assumption
                            intro y hy hhiS
                            rcases decodeHiBound_cases hhiDec with ⟨_, hopt⟩ | ⟨hpi, _⟩
                            · rw [hopt] at hhiS; dsimp only [hiSat] at hhiS
                              rw [hhiEq, f64ValRat_neg]; dsimp only [jF] at hhiS; grind
                            · dsimp only [jF] at hpi
                              rw [hhiEq, hpi, fcmpLeaf_lt_zero_pinf'] at hltT; cases hltT
                        · tactic => intro y hy _; rw [f64ValRat_zero']; exact hy
                  · tactic =>
                      have hleF : fcmpLeaf .le .d (pb.loWs[j.toNat]'hjLo) 0#64 = false :=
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
                      have hgtT : fcmpLeaf .gt .d (pb.loWs[j.toNat]'hjLo) 0 = true :=
                        by assumption
                      intro z hz hloS
                      rcases decodeLoBound_cases hloDec with ⟨_, hopt⟩ | ⟨hni, _⟩
                      · rw [hopt] at hloS; dsimp only [loSat] at hloS; rw [hloEq]; exact hloS
                      · dsimp only [jF] at hni
                        rw [hloEq, hni, fcmpLeaf_gt_zero_ninf'] at hgtT; cases hgtT
                  · tactic => intro z hz _; rw [f64ValRat_zero']; exact hz
            · tactic =>
                have hgeF : fcmpLeaf .ge .d (pb.hiWs[j.toNat]'hjHi) 0#64 = false :=
                  by assumption
                intro hgeT; rw [hhiEq] at hgeF; dsimp only [hjW] at hgeT
                rw [hgeF] at hgeT; cases hgeT

/-! ## 7. `iv_dot_norm_f64_wp_fin` (15-line finiteness wrapper for `ivDotNormF64FinSpec`) -/

theorem iv_dot_norm_f64_wp_fin (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec) :
    ∀ xs m Q X, ivDotNormF64FinSpec xs m Q X → Func.wp Γ iv_dot_norm_f64_body xs m Q X := by
  rintro ⟨aPtr, bPtr, n, errHi, loPtr, hiPtr, ⟨⟩⟩ mem Q X
    ⟨as, bs, lo0, hi0, R, hm, hAB, hasL, hbsL, hn58, hQ⟩
  by_cases hfin : f64IsFinite errHi = true
  · exact iv_dot_norm_f64_wp Γ hAddHi hSubLo _ mem Q X
      ⟨as, bs, lo0, hi0, R, hm, hAB, hasL, hbsL, hn58,
        fun ok lo' hi' m' hm' hok =>
          hQ ok lo' hi' m' hm' (fun h =>
            let r := hok h
            ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2, fun _ => hfin⟩)⟩
  · have hExp : (errHi &&& 0x7FF0000000000000#64) = 0x7FF0000000000000#64 := by
      refine Classical.byContradiction fun hne => hfin ((f64IsFinite_iff_expMask errHi).mpr hne)
    sym =>
      fsteps_nogrp
      · tactic =>
          have hn0 : n.toNat = 0 := by rw [show n = 0#64 from by assumption]; rfl
          exact hQ true 0#64 0#64 _ (by framecalc) fun _ =>
            ⟨f64IsFinite_zero, f64IsFinite_zero,
              fun i => absurd (Nat.lt_of_lt_of_eq i.isLt hn0) (Nat.not_lt_zero _),
              fun _ => ⟨f64ValRat_zero, f64ValRat_zero⟩,
              fun h1 => by rw [hn0] at h1; exact absurd h1 (Nat.lt_irrefl 0),
              fun h1 => by rw [hn0] at h1; exact absurd h1 (Nat.lt_irrefl 0)⟩
      · fstep
        ftactic =>
          have hJfail : J () mem := by
            apply hJ () mem
            sym => fsteps_nogrp; tactic =>
              exact hQ false ivNInfBits ivPInfBits _
                (by dsimp only [ivNInfBits, ivPInfBits]; framecalc) (fun h => nomatch h)
          clear hJ
          sym => fsteps_nogrp

/-! ## 8. `f64_sub_hi_wp_pos` (strict positivity corollary for `f64SubHiPosSpec`) -/

private theorem fcmpLeaf_gt_zero_pinf : fcmpLeaf .gt .d ivPInfBits 0#64 = true := by decide

private theorem ivNextUp_eq_pinf_of_finite_not_finite {b : BitVec 64}
    (hb : f64IsFinite b = true) (hnot : f64IsFinite (ivNextUp b) = false) :
    ivNextUp b = ivPInfBits := by
  by_cases hmax : b = ivMaxFinP
  · rw [hmax]; decide
  · exfalso
    have hnan : isFloatNaN .d b = false := isFloatNaN_of_f64IsFinite_true hb
    have hnotNan : ¬(0x7FF0000000000000#64 < (b &&& 0x7FFFFFFFFFFFFFFF#64)) := fun h => by
      have := (f64IsNaN_iff b).mpr h; rw [hnan] at this; cases this
    have hexpLt : f64Exp b < 2047 := (f64IsFinite_iff_exp_lt b).mp hb
    have hmantLt : f64Mant b < 2 ^ 52 := f64Mant_lt b
    have hmagEq : (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat = f64Exp b * 2 ^ 52 + f64Mant b :=
      f64AbsBits_eq_exp_mant b
    have h2pow52 : 0 < 2 ^ 52 := Nat.two_pow_pos 52
    have hmagLt : (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat < 2047 * 2 ^ 52 := by
      rw [hmagEq]
      have h1 := Nat.mul_le_mul_right (2 ^ 52) hexpLt
      rw [Nat.succ_mul] at h1
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hmantLt _) h1
    have hnotPinf : (b == 0x7FF0000000000000#64) = false := by
      rw [beq_eq_false_iff_ne]; intro heq; rw [heq] at hb; exact absurd hb (by decide)
    have hfin : f64IsFinite (ivNextUp b) = true := by
      unfold ivNextUp; simp only [hnotNan, hnotPinf, Bool.false_eq_true, ↓reduceIte]
      by_cases hz : ((b &&& 0x7FFFFFFFFFFFFFFF#64) == 0#64) = true
      · simp only [hz, ↓reduceIte]; decide
      · simp only [hz, Bool.false_eq_true, ↓reduceIte]
        have hmagPos : 0 < (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat :=
          bv_pos_of_ne0 fun h => hz (beq_iff_eq.mpr h)
        have hdecomp := f64_toNat_decomp b
        by_cases hneg : ((b &&& 0x8000000000000000#64) != 0#64) = true
        · simp only [hneg, ↓reduceIte]
          by_cases hnu0 : (b - 1#64 == 0x8000000000000000#64) = true
          · simp only [hnu0, ↓reduceIte]; exact f64IsFinite_zero
          · simp only [hnu0, Bool.false_eq_true, ↓reduceIte]
            have hs : f64Sign b = true := (f64Sign_iff_mask b).mpr (bne_iff_ne.mp hneg)
            simp only [hs, ↓reduceIte] at hdecomp
            rw [Nat.add_assoc] at hdecomp
            have hmagPos' : 1 ≤ f64Exp b * 2 ^ 52 + f64Mant b := hmagEq ▸ hmagPos
            have hbPos : 0 < b.toNat :=
              hdecomp ▸ Nat.add_pos_right _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hmagPos')
            have hsubNat : (b - 1#64).toNat = 2 ^ 63 + (f64Exp b * 2 ^ 52 + f64Mant b - 1) := by
              rw [bv_sub1_toNat hbPos, hdecomp, Nat.add_sub_assoc hmagPos' (2 ^ 63)]
            rw [f64IsFinite_iff_exp_lt]; unfold f64Exp
            rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hsubNat]
            have hdiv : (2 ^ 63 + (f64Exp b * 2 ^ 52 + f64Mant b - 1)) / 2 ^ 52 =
                2048 + (f64Exp b * 2 ^ 52 + f64Mant b - 1) / 2 ^ 52 := by
              have : 2 ^ 63 = 2 ^ 52 * 2048 := by
                change 2 ^ 63 = 2 ^ 52 * 2 ^ 11; rw [← Nat.pow_add]
              rw [this, Nat.mul_add_div h2pow52]
            have hqLt : (f64Exp b * 2 ^ 52 + f64Mant b - 1) / 2 ^ 52 < 2047 :=
              Nat.div_lt_of_lt_mul (Nat.lt_of_le_of_lt (Nat.sub_le _ 1)
                (by rw [Nat.mul_comm (2 ^ 52) 2047, ← hmagEq]; exact hmagLt))
            have hmod : (2048 + (f64Exp b * 2 ^ 52 + f64Mant b - 1) / 2 ^ 52) &&& 0x7FF =
                (f64Exp b * 2 ^ 52 + f64Mant b - 1) / 2 ^ 52 := by
              rw [show (0x7FF : Nat) = 2 ^ 11 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
              change (2048 + _) % 2048 = _
              rw [Nat.add_mod_left, Nat.mod_eq_of_lt (Nat.lt_trans hqLt (by decide))]
            rw [hdiv]; change (2048 + (f64Exp b * 2 ^ 52 + f64Mant b - 1) / 2 ^ 52) &&& 0x7FF < 2047
            rw [hmod]; exact hqLt
        · simp only [hneg, Bool.false_eq_true, ↓reduceIte]
          have hs : f64Sign b = false := by
            cases h : f64Sign b
            · rfl
            · exfalso; exact hneg (bne_iff_ne.mpr ((f64Sign_iff_mask b).mp h))
          simp only [hs, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hdecomp
          have hneMaxNat : b.toNat ≠ 2047 * 2 ^ 52 - 1 := fun h =>
            hmax (BitVec.eq_of_toNat_eq (by rw [h]; decide))
          have hbLtSub : b.toNat < 2047 * 2 ^ 52 - 1 :=
            Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt (by rw [hdecomp, ← hmagEq]; exact hmagLt))
              hneMaxNat
          have hbLtMax : b.toNat + 1 < 2047 * 2 ^ 52 :=
            Nat.lt_of_lt_of_le (Nat.add_lt_add_right hbLtSub 1) (by decide)
          have haddNat : (b + 1#64).toNat = b.toNat + 1 :=
            bv64_add1_toNat b (Nat.lt_trans hbLtMax (by decide))
          rw [f64IsFinite_iff_exp_lt]; unfold f64Exp
          rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, haddNat]
          have hqLt : (b.toNat + 1) / 2 ^ 52 < 2047 :=
            Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hbLtMax)
          have hmod : ((b.toNat + 1) / 2 ^ 52) &&& 0x7FF = (b.toNat + 1) / 2 ^ 52 := by
            rw [show (0x7FF : Nat) = 2 ^ 11 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
            exact Nat.mod_eq_of_lt (Nat.lt_trans hqLt (by decide))
          change ((b.toNat + 1) / 2 ^ 52) &&& 0x7FF < 2047
          rw [hmod]; exact hqLt
    rw [hfin] at hnot; cases hnot

theorem f64_sub_hi_wp_pos (Γ : Env)
    (hUp : Γ.Has "f64_next_up" f64NextUpSpec) :
    ∀ xs m Q X, f64SubHiPosSpec xs m Q X →
      Func.wp Γ Src.Checker.f64_sub_hi_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X hQ
  sym =>
    fsteps
    · tactic =>
        have ha : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr (by assumption)
        have hb : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr (by assumption)
        have hb0 : f64ValRat b = 0 := (fcmpLeaf_eq_zero_iff hb).mp (by assumption)
        exact ⟨fun _ => ⟨ha, hb, by rw [hb0]; grind⟩,
          fun _ _ hlt => (fcmpLeaf_gt_zero_iff ha).mpr (by rw [hb0] at hlt; grind)⟩
    · tactic =>
        have ha : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr (by assumption)
        have hb : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr (by assumption)
        have ha0 : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff ha).mp (by assumption)
        have hnegF : f64IsFinite (b ^^^ 9223372036854775808#64) = true := by
          rw [f64IsFinite_fneg]; exact hb
        exact ⟨fun _ => ⟨ha, hb, by rw [f64ValRat_neg, ha0]; grind⟩,
          fun _ _ hlt => (fcmpLeaf_gt_zero_iff hnegF).mpr (by rw [f64ValRat_neg]; grind)⟩
    · fcall hUp
      fsteps
      tactic =>
        have ha : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr (by assumption)
        have hb : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr (by assumption)
        obtain ⟨hnan, hno⟩ := fsub_nearestOrOverflow ha hb
        have hseq : r = f64Sub a b := floatResultRel_eq_pack_of_res_not_nan (by assumption) hnan
        refine ⟨fun hrf => ⟨ha, hb, hseq ▸ le_ivNextUp_of_nearestOrOverflow hno (hseq ▸ hrf)⟩,
          fun _ _ hlt => ?_⟩
        rw [hseq]
        cases hupF : f64IsFinite (ivNextUp (f64Sub a b))
        · have hnotNan : isFloatNaN .d (f64Sub a b) = false := by
            unfold f64Sub
            cases hu : UnpackedFloat.sub .binary64 (unpackFloat .d a) (unpackFloat .d b) with
            | notANumber => rw [hu] at hnan; cases hnan
            | zero s => exact isFloatNaN_of_f64IsFinite_true (pack_zero_props s).1
            | infinity s => cases s <;> decide
            | finite s m e hm =>
              change isFloatNaN .d (UnpackedFloat.pack .binary64 (.finite s m e hm)) = false
              dsimp only [UnpackedFloat.pack]
              split
              · cases s <;> decide
              · rename_i hnoOv
                apply isFloatNaN_of_f64IsFinite_true
                have hfinPack : ∀ (eb : BitVec 11) (mb : BitVec 52), eb.toNat < 2047 →
                    f64IsFinite (UnpackedFloat.packComponents .binary64 s eb mb) = true := by
                  intro eb mb heb
                  rw [f64IsFinite_iff_exp_lt, ← unpackExponent_toNat_eq_f64Exp,
                    UnpackedFloat.unpackExponent_packComponents]
                  exact heb
                split
                · apply hfinPack; rw [BitVec.toNat_ofNat]
                  change ((e + 1023 + 52).toNat) % 2048 < 2047
                  change ¬(2048 ≤ (e + 1023 + 52).toNat + 1) at hnoOv
                  have hlt2048 := Nat.lt_of_not_ge hnoOv
                  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_succ _) hlt2048)]
                  exact Nat.lt_of_succ_lt_succ hlt2048
                · apply hfinPack; decide
          cases hzF : f64IsFinite (f64Sub a b)
          · have hInf : f64Sub a b = ivPInfBits ∨ f64Sub a b = ivNInfBits := by
              have hnotFin : f64Exp (f64Sub a b) = 2047 := by
                have hge : ¬(f64Exp (f64Sub a b) < 2047) := fun h => by
                  have := (f64IsFinite_iff_exp_lt _).mpr h; rw [hzF] at this; cases this
                exact Nat.le_antisymm (Nat.le_sub_one_of_lt (f64Exp_lt (f64Sub a b)))
                  (Nat.le_of_not_lt hge)
              have hmant0 : f64Mant (f64Sub a b) = 0 := by
                refine Classical.byContradiction fun hnz => ?_
                have hgt : 0x7FF0000000000000#64 < (f64Sub a b &&& 0x7FFFFFFFFFFFFFFF#64) := by
                  rw [BitVec.lt_def, f64AbsBits_eq_exp_mant, hnotFin,
                    show (0x7FF0000000000000#64 : BitVec 64).toNat = 2047 * 2 ^ 52 + 0 from rfl]
                  exact Nat.add_lt_add_left (Nat.pos_of_ne_zero hnz) _
                have := (f64IsNaN_iff _).mpr hgt; rw [hnotNan] at this; cases this
              have hdec := f64_toNat_decomp (f64Sub a b)
              rw [hnotFin, hmant0, Nat.add_zero] at hdec
              cases hs : f64Sign (f64Sub a b)
              · left; apply BitVec.eq_of_toNat_eq
                simp only [hs, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hdec
                rw [hdec]; decide
              · right; apply BitVec.eq_of_toNat_eq; simp only [hs, ↓reduceIte] at hdec
                rw [hdec]; decide
            rcases hInf with hpi | hni
            · rw [hpi, ivNextUp_pinf]; exact fcmpLeaf_gt_zero_pinf
            · exfalso; rw [hni, ivNextUp_ninf] at hupF; exact absurd hupF (by decide)
          · rw [ivNextUp_eq_pinf_of_finite_not_finite hzF hupF]; exact fcmpLeaf_gt_zero_pinf
        · have hge := le_ivNextUp_of_nearestOrOverflow hno hupF
          exact (fcmpLeaf_gt_zero_iff hupF).mpr (by grind)
    · tactic =>
        exact ⟨fun hf => absurd hf (by decide), fun ha hb _ => by
          have h1 := (f64IsFinite_iff_expMask a).mp ha
          have h2 := (f64IsFinite_iff_expMask b).mp hb
          first | exact absurd (by assumption) h1 | exact absurd (by assumption) h2⟩
    · tactic =>
        exact ⟨fun hf => absurd hf (by decide), fun ha hb _ => by
          have h1 := (f64IsFinite_iff_expMask a).mp ha
          have h2 := (f64IsFinite_iff_expMask b).mp hb
          first | exact absurd (by assumption) h1 | exact absurd (by assumption) h2⟩

end

#assert_std3 l0c1_prob_bytes_size_wp
#assert_std3 l0c1_work_bytes_wp
#assert_std3 l0c1_parse_prob_bytes_wp
#assert_std3 l0c1_validate_prob_wp
#assert_std3 l0c1_half_conj_hi_wp
#assert_std3 l0c1_coord_conj_hi_wp
#assert_std3 iv_dot_norm_f64_wp_fin
#assert_std3 f64_sub_hi_wp_pos

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Core
