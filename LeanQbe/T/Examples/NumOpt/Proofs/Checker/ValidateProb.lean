/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Checker.ValidateProb`: WP Proofs for Validation & Sizing (`<= std3`)

Verifies the three problem-metadata functions of `bwen_checker.h`:
1. `bwen_prob_bytes_size_wp`: exact match with `Wire.bwenProbBytesSize`.
2. `bwen_validate_prob_wp`: BOTH soundness (`ok = true → ∃ P, ValidatedProb ps pb P`) AND
   completeness (`(∃ P, ValidatedProb ps pb P) → ok = true`).
3. `bwen_group_is_pure_wp`: detects zero-ridge, unbounded-box pure group blocks.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Checker.ValidateProb

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure Helpers for Float Bounds, Sizing & Block Kinds -/

private theorem bv64_toNat_zero : ((0 : BitVec 64)).toNat = 0 := rfl
private theorem bv64_toNat_maxDim : ((1048576 : BitVec 64)).toNat = 1048576 := rfl
private theorem bv32_toNat_two : ((2 : BitVec 32)).toNat = 2 := rfl

private theorem false_iff_not_exists {α : Sort _} {P : α → Prop} (h : ∀ a, ¬P a) :
    (false = true ↔ ∃ a, P a) :=
  ⟨(fun hc => nomatch hc), fun ⟨a, ha⟩ => False.elim (h a ha)⟩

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
    | some hiO =>
      rw [hdl, hdh] at hiff
      exact ⟨loO, hiO, rfl, rfl, hiff⟩

private theorem lo_hi_checks_of_decoded {lj hj : BitVec 64} {loO hiO : Option Rat}
    (hdl : decodeLoBound lj = some loO) (hdh : decodeHiBound hj = some hiO)
    (hob : optBoundLe loO hiO = true) :
    ¬((9218868437227405312 : BitVec 64).toNat < (lj &&& 9223372036854775807).toNat) ∧
    ¬((9218868437227405312 : BitVec 64).toNat < (hj &&& 9223372036854775807).toNat) ∧
    fcmpLeaf .le .d lj hj = true ∧
    fcmpLeaf .eq .d lj 9218868437227405312 = false ∧
    fcmpLeaf .eq .d hj 18442240474082181120 = false := by
  have hlCases : f64IsFinite lj = true ∨ lj = ivNInfBits := by
    unfold decodeLoBound at hdl
    by_cases hf : f64IsFinite lj = true
    · exact Or.inl hf
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hdl
      by_cases hn : (lj == 0xFFF0000000000000#64) = true
      · exact Or.inr (beq_iff_eq.mp hn)
      · simp only [hn, Bool.false_eq_true, ↓reduceIte] at hdl; cases hdl
  have hhCases : f64IsFinite hj = true ∨ hj = ivPInfBits := by
    unfold decodeHiBound at hdh
    by_cases hf : f64IsFinite hj = true
    · exact Or.inl hf
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hdh
      by_cases hp : (hj == 0x7FF0000000000000#64) = true
      · exact Or.inr (beq_iff_eq.mp hp)
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hdh; cases hdh
  have hnl : ¬((9218868437227405312 : BitVec 64).toNat < (lj &&& 9223372036854775807).toNat) := by
    rcases hlCases with hf | rfl
    · intro hlt
      have h1 := (f64IsNaN_iff lj).mpr (BitVec.lt_def.mpr hlt)
      have h2 := isFloatNaN_of_f64IsFinite_true hf
      rw [h1] at h2; cases h2
    · decide
  have hnh : ¬((9218868437227405312 : BitVec 64).toNat < (hj &&& 9223372036854775807).toNat) := by
    rcases hhCases with hf | rfl
    · intro hlt
      have h1 := (f64IsNaN_iff hj).mpr (BitVec.lt_def.mpr hlt)
      have h2 := isFloatNaN_of_f64IsFinite_true hf
      rw [h1] at h2; cases h2
    · decide
  have hle : fcmpLeaf .le .d lj hj = true := by
    rw [f64_le_of_lo_hi_bounds hlCases hhCases, hdl, hdh]; exact hob
  have hlne : fcmpLeaf .eq .d lj 9218868437227405312 = false := by
    apply Bool.eq_false_iff.mpr; intro heq
    have hpi := (fcmpLeaf_eq_pinf_iff lj).mp heq
    rcases hlCases with hf | hni
    · rw [hpi] at hf; exact Bool.false_ne_true (f64IsFinite_pinf.symm.trans hf)
    · rw [hpi] at hni; exact absurd hni (by decide)
  have hhne : fcmpLeaf .eq .d hj 18442240474082181120 = false := by
    apply Bool.eq_false_iff.mpr; intro heq
    have hni := (fcmpLeaf_eq_ninf_iff hj).mp heq
    rcases hhCases with hf | hpi
    · rw [hni] at hf; exact Bool.false_ne_true (f64IsFinite_ninf.symm.trans hf)
    · rw [hni] at hpi; exact absurd hpi (by decide)
  exact ⟨hnl, hnh, hle, hlne, hhne⟩

private theorem decodeBlockKind_le_two {k : Nat} {bk : BlockKind}
    (h : decodeBlockKind k = some bk) : k ≤ 2 := by
  unfold decodeBlockKind at h
  match k with
  | 0 | 1 | 2 => omega
  | _ + 3 => cases h

private theorem decodeBlockKind_isSome_of_le_two {k : Nat} (hk : k ≤ 2) :
    (decodeBlockKind k).isSome = true := by
  match k with
  | 0 | 1 | 2 => rfl
  | _ + 3 => omega

private theorem bwenProbBytesSize_eq_zero_of_bad {n p ng : Nat}
    (hbad : n = 0 ∨ p = 0 ∨ n > bwenMaxDim ∨ p > bwenMaxDim ∨ ng > p) :
    bwenProbBytesSize n p ng = 0 := by
  unfold bwenProbBytesSize
  have hcond : (n == 0 || p == 0 || n > bwenMaxDim || p > bwenMaxDim || ng > p) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    rcases hbad with h | h | h | h | h <;> simp [h]
  simp only [hcond, ↓reduceIte]

/-! ## 2. `bwen_prob_bytes_size_wp` -/

/-- `bwen_prob_bytes_size` computes `bwenProbBytesSize` exactly. -/
public theorem bwen_prob_bytes_size_wp (Γ : Env) :
    ∀ xs m Q X, bwenProbBytesSizeSpec xs m Q X →
      Func.wp Γ bwen_prob_bytes_size_body xs m Q X := by
  rintro ⟨n, p, ng, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp bwen_prob_bytes_size_body
  dsimp only [bwenProbBytesSizeSpec] at hQ
  sym =>
    fsteps
    · -- `n == 0`
      tactic =>
        have h0 : n.toNat = 0 := by rw [show n = 0#64 from by assumption]; rfl
        rw [bwenProbBytesSize_eq_zero_of_bad (Or.inl h0)] at hQ; exact hQ
    · -- `p == 0`
      tactic =>
        have h0 : p.toNat = 0 := by rw [show p = 0#64 from by assumption]; rfl
        rw [bwenProbBytesSize_eq_zero_of_bad (Or.inr (Or.inl h0))] at hQ; exact hQ
    · -- `n > bwenMaxDim`
      tactic =>
        have hgt : n.toNat > bwenMaxDim := by
          have : (1048576 : BitVec 64).toNat < n.toNat := by assumption
          rw [bv64_toNat_maxDim] at this; unfold bwenMaxDim; omega
        rw [bwenProbBytesSize_eq_zero_of_bad (Or.inr (Or.inr (Or.inl hgt)))] at hQ; exact hQ
    · -- `p > bwenMaxDim`
      tactic =>
        have hgt : p.toNat > bwenMaxDim := by
          have : (1048576 : BitVec 64).toNat < p.toNat := by assumption
          rw [bv64_toNat_maxDim] at this; unfold bwenMaxDim; omega
        rw [bwenProbBytesSize_eq_zero_of_bad (Or.inr (Or.inr (Or.inr (Or.inl hgt))))] at hQ
        exact hQ
    · -- `n_groups > p`
      tactic =>
        have hgt : ng.toNat > p.toNat := by assumption
        rw [bwenProbBytesSize_eq_zero_of_bad (Or.inr (Or.inr (Or.inr (Or.inr hgt))))] at hQ
        exact hQ
    · -- `np / n != p` (impossible when `1 ≤ n, p ≤ bwenMaxDim`)
      tactic =>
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
    · -- `n_groups > 0`
      tactic =>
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
        have hngP : ng.toNat ≤ p.toNat := by
          have hle : ¬(p.toNat < ng.toNat) := by assumption
          omega
        have hngPos : ng.toNat > 0 := by
          have hgt : (0 : BitVec 64).toNat < ng.toNat := by assumption
          rw [bv64_toNat_zero] at hgt; omega
        have hnp : n.toNat * p.toNat ≤ bwenMaxDim * bwenMaxDim := Nat.mul_le_mul hnM hpM
        have hlt := bwenProbBytesSize_lt_2_60 n.toNat p.toNat ng.toNat
        have hsz := bwenProbBytesSize_eq_of_valid hn1 hnM hp1 hpM hngP
        simp only [hngPos, ↓reduceIte] at hsz
        have hng1 : (ng + 1#64).toNat = ng.toNat + 1 := by
          rw [bv64_add_toNat ng 1#64
            (by simp only [BitVec.toNat_ofNat]; unfold bwenMaxDim at hpM; omega)]
          rfl
        have hng1_4 : ((ng + 1#64) * 4#64).toNat = (ng.toNat + 1) * 4 := by
          rw [BitVec.toNat_mul, hng1]
          have h4 : (4#64 : BitVec 64).toNat = 4 := rfl
          rw [h4, Nat.mod_eq_of_lt (by unfold bwenMaxDim at hpM; omega)]
        have hng_4 : (ng * 4#64).toNat = ng.toNat * 4 := by
          rw [BitVec.toNat_mul]
          have h4 : (4#64 : BitVec 64).toNat = 4 := rfl
          rw [h4, Nat.mod_eq_of_lt (by unfold bwenMaxDim at hpM; omega)]
        have ha1 : (((ng + 1) * 4 + 7) &&& ~~~(7 : BitVec 64)).toNat =
            bwenAlign8 ((ng.toNat + 1) * 4) := by
          have h := bwenAlign8_bv_eq ((ng + 1#64) * 4#64)
            (by rw [hng1_4]; unfold bwenMaxDim at hpM; omega)
          rw [hng1_4] at h; exact h
        have ha2 : ((ng * 4 + 7) &&& ~~~(7 : BitVec 64)).toNat =
            bwenAlign8 (ng.toNat * 4) := by
          have h := bwenAlign8_bv_eq (ng * 4#64)
            (by rw [hng_4]; unfold bwenMaxDim at hpM; omega)
          rw [hng_4] at h; exact h
        have ha1B : bwenAlign8 ((ng.toNat + 1) * 4) ≤ 8 * bwenMaxDim + 16 := by
          unfold bwenAlign8 bwenMaxDim at hpM ⊢; omega
        have ha2B : bwenAlign8 (ng.toNat * 4) ≤ 8 * bwenMaxDim + 16 := by
          unfold bwenAlign8 bwenMaxDim at hpM ⊢; omega
        have heq :
            ((64 : BitVec 64) + n * p * 8 + n * 8 + p * 40 +
              (((ng + 1) * 4 + 7) &&& ~~~7) +
              ((ng * 4 + 7) &&& ~~~7) + ng * 8) =
            BitVec.ofNat 64 (bwenProbBytesSize n.toNat p.toNat ng.toNat) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bwenProbBytesSize _ _ _ < 2 ^ 64)]
          rw [hsz]; unfold bwenWireHdrBytes
          unfold bwenMaxDim at hnM hpM hnp ha1B ha2B
          simp only [BitVec.toNat_add, ha1, ha2, BitVec.toNat_mul]
          have h40 : (40 : BitVec 64).toNat = 40 := rfl
          have h8 : (8 : BitVec 64).toNat = 8 := rfl
          have h64 : (64 : BitVec 64).toNat = 64 := rfl
          rw [h40, h8, h64]
          repeat rw [Nat.mod_eq_of_lt (by omega)]
        rw [heq]; exact hQ
    · -- `n_groups == 0`
      tactic =>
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
        have hngP : ng.toNat ≤ p.toNat := by
          have hle : ¬(p.toNat < ng.toNat) := by assumption
          omega
        have hng0 : ¬(ng.toNat > 0) := by
          have hle : ¬((0 : BitVec 64).toNat < ng.toNat) := by assumption
          rw [bv64_toNat_zero] at hle; omega
        have hnp : n.toNat * p.toNat ≤ bwenMaxDim * bwenMaxDim := Nat.mul_le_mul hnM hpM
        have hlt := bwenProbBytesSize_lt_2_60 n.toNat p.toNat ng.toNat
        have hsz := bwenProbBytesSize_eq_of_valid hn1 hnM hp1 hpM hngP
        simp only [hng0, ↓reduceIte] at hsz
        have heq :
            ((64 : BitVec 64) + n * p * 8 + n * 8 + p * 40) =
            BitVec.ofNat 64 (bwenProbBytesSize n.toNat p.toNat ng.toNat) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bwenProbBytesSize _ _ _ < 2 ^ 64)]
          rw [hsz]; unfold bwenWireHdrBytes
          unfold bwenMaxDim at hnM hpM hnp
          simp only [BitVec.toNat_add, BitVec.toNat_mul]
          have h40 : (40 : BitVec 64).toNat = 40 := rfl
          have h8 : (8 : BitVec 64).toNat = 8 := rfl
          have h64 : (64 : BitVec 64).toNat = 64 := rfl
          rw [h40, h8, h64]
          repeat rw [Nat.mod_eq_of_lt (by omega)]
        rw [heq]; exact hQ

/-! ## 3. `bwen_validate_prob_wp` (Soundness + Completeness!) -/

private def validateYInv (pb : ProbBufs) (n : Nat) (i : BitVec 64) : Prop :=
  i.toNat ≤ n ∧ ∀ k < i.toNat, f64IsFinite (pb.yWs.getD k 0#64) = true

private def validateColProp (pb : ProbBufs) (n c : Nat) : Prop :=
  let wLp := pb.lpWs.getD c 0#64
  let wLn := pb.lnWs.getD c 0#64
  let wRh := pb.rhoWs.getD c 0#64
  let wLo := pb.loWs.getD c 0#64
  let wHi := pb.hiWs.getD c 0#64
  f64IsFinite wLp = true ∧ 0 ≤ f64ValRat wLp ∧
  f64IsFinite wLn = true ∧ 0 ≤ f64ValRat wLn ∧
  f64IsFinite wRh = true ∧ 0 ≤ f64ValRat wRh ∧
  (∃ loO hiO, decodeLoBound wLo = some loO ∧ decodeHiBound wHi = some hiO ∧
    optBoundLe loO hiO = true) ∧
  (∀ k < n, f64IsFinite (pb.xWs.getD (c * n + k) 0#64) = true)

private def validateColInv (pb : ProbBufs) (n p : Nat) (j : BitVec 64) : Prop :=
  j.toNat ≤ p ∧ ∀ c < j.toNat, validateColProp pb n c

private def validateXColInv (pb : ProbBufs) (n j : Nat) (k : BitVec 64) : Prop :=
  k.toNat ≤ n ∧ ∀ r < k.toNat, f64IsFinite (pb.xWs.getD (j * n + r) 0#64) = true

private def validateGrpInv (pb : ProbBufs) (p ng : Nat) (g : BitVec 64) : Prop :=
  g.toNat ≤ ng ∧
  ∀ k < g.toNat,
    (pb.gPtrWs.getD k 0#32).toNat < (pb.gPtrWs.getD (k + 1) 0#32).toNat ∧
    (pb.gPtrWs.getD (k + 1) 0#32).toNat ≤ p ∧
    (decodeBlockKind (pb.gKindWs.getD k 0#32).toNat).isSome = true ∧
    f64IsFinite (pb.gWws.getD k 0#64) = true ∧
    0 ≤ f64ValRat (pb.gWws.getD k 0#64)

set_option maxHeartbeats 800000 in
/-- `bwen_validate_prob` satisfies `bwenValidateProbSpec` with BOTH soundness and completeness:
`ok = true ↔ ∃ P : UnifiedProb, ValidatedProb ps pb P`. -/
public theorem bwen_validate_prob_wp (Γ : Env) :
    ∀ xs m Q X, bwenValidateProbSpec xs m Q X →
      Func.wp Γ bwen_validate_prob_body xs m Q X := by
  rintro ⟨probPtr, ⟨⟩⟩ mem Q X ⟨hNull, hNonNull⟩
  unfold Func.wp bwen_validate_prob_body
  by_cases hp0 : probPtr = 0#64
  · subst hp0; sym => fsteps; tactic => rfl
  · obtain ⟨ps, pb, R, hm, hLens, hQ⟩ := hNonNull hp0
    have hmU :
        (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
            ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
          array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
          array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
          array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
          (if ps.nGroups = 0#64 then emp
           else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
                array (t := i32) ps.pGroupKind pb.gKindWs ⋆
                array64 ps.pGroupW pb.gWws) ⋆ R) mem := hm
    clear hm
    sym =>
      fsteps
      -- 11 header `return false` branches (`n == 0`, `p == 0`, `n > max`, `p > max`,
      -- `X..hi == NULL`; `n >= dotMax` and `p >= dotMax - 2` are auto-discharged by `fsteps`)
      · tactic =>
          refine hQ false (false_iff_not_exists fun P hVal => ?_)
          have h0 : ps.n.toNat = 0 := by rw [show ps.n = 0#64 from by assumption]; rfl
          have := P.hn.1; have := hVal.1; omega
      · tactic =>
          refine hQ false (false_iff_not_exists fun P hVal => ?_)
          have h0 : ps.p.toNat = 0 := by rw [show ps.p = 0#64 from by assumption]; rfl
          have := P.hp.1; have := hVal.2.1; omega
      · tactic =>
          refine hQ false (false_iff_not_exists fun P hVal => ?_)
          have hgt : (1048576 : BitVec 64).toNat < ps.n.toNat := by assumption
          rw [bv64_toNat_maxDim] at hgt
          have hPn2 := P.hn.2; have hPnEq := hVal.1; unfold bwenMaxDim at hPn2; omega
      · tactic =>
          refine hQ false (false_iff_not_exists fun P hVal => ?_)
          have hgt : (1048576 : BitVec 64).toNat < ps.p.toNat := by assumption
          rw [bv64_toNat_maxDim] at hgt
          have hPp2 := P.hp.2; have hPpEq := hVal.2.1; unfold bwenMaxDim at hPp2; omega
      · tactic =>
          exact hQ false (false_iff_not_exists fun P hVal => hVal.2.2.2.1 (by assumption))
      · tactic =>
          exact hQ false (false_iff_not_exists fun P hVal => hVal.2.2.2.2.1 (by assumption))
      · tactic =>
          exact hQ false (false_iff_not_exists fun P hVal => hVal.2.2.2.2.2.1 (by assumption))
      · tactic =>
          exact hQ false (false_iff_not_exists fun P hVal => hVal.2.2.2.2.2.2.1 (by assumption))
      · tactic =>
          exact hQ false (false_iff_not_exists fun P hVal => hVal.2.2.2.2.2.2.2.1 (by assumption))
      · tactic =>
          exact hQ false
            (false_iff_not_exists fun P hVal => hVal.2.2.2.2.2.2.2.2.1 (by assumption))
      · tactic =>
          exact hQ false
            (false_iff_not_exists fun P hVal => hVal.2.2.2.2.2.2.2.2.2.1 (by assumption))
      · -- All header dimension & base-pointer checks passed! Enter Loop 1 (`y[i]`).
        ftactic =>
          have hnPos : 1 ≤ ps.n.toNat := by
            have hne : ps.n ≠ 0#64 := by assumption
            have : ps.n.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
            omega
          have hpPos : 1 ≤ ps.p.toNat := by
            have hne : ps.p ≠ 0#64 := by assumption
            have : ps.p.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
            omega
          have hnMax : ps.n.toNat ≤ bwenMaxDim := by
            have hle : ¬((1048576 : BitVec 64).toNat < ps.n.toNat) := by assumption
            rw [bv64_toNat_maxDim] at hle; unfold bwenMaxDim; omega
          have hpMax : ps.p.toNat ≤ bwenMaxDim := by
            have hle : ¬((1048576 : BitVec 64).toNat < ps.p.toNat) := by assumption
            rw [bv64_toNat_maxDim] at hle; unfold bwenMaxDim; omega
          obtain ⟨hxL, hyL, hlpL, hlnL, hrhoL, hloL, hhiL, hgL⟩ := hLens hnMax hpMax
          -- Loop 1: check `y[i]` finiteness (`i < n`)
          refine wp_loop_inv_same (ts := [i64])
            (fun (i, ()) => validateYInv pb ps.n.toNat i)
            (fun (i, ()) => ps.n.toNat - i.toNat)
            (fun Jy hJy => ?_) (fun Jy (i, ()) hinvY ihY => ?_)
          · sym =>
              fsteps
              tactic =>
                exact ⟨Nat.zero_le _, fun k hk => by rw [bv64_toNat_zero] at hk; omega⟩
          · rcases hinvY with ⟨hiLe, hyFin⟩
            sym =>
              fsteps
              · -- Loop 1 body continues: measure decrease
                tactic =>
                  have hiLt : i.toNat < ps.n.toNat := by assumption
                  have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hnMax; omega)
                  rw [hi1]; omega
              · -- Loop 1 body continues: invariant preservation
                tactic =>
                  have hiLt : i.toNat < ps.n.toNat := by assumption
                  have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hnMax; omega)
                  refine ⟨by rw [hi1]; omega, fun k hk => ?_⟩
                  rw [hi1] at hk
                  by_cases hki : k = i.toNat
                  · subst hki
                    have hge : pb.yWs[i.toNat]'(by omega) = pb.yWs.getD i.toNat 0#64 :=
                      getElem_eq_getD pb.yWs 0#64 (by omega) rfl
                    rw [← hge]
                    exact (f64IsFinite_iff_expMask _).mpr (by assumption)
                  · exact hyFin k (by omega)
              · -- Loop 1 `return false`: `y[i]` is non-finite
                tactic =>
                  refine hQ false (false_iff_not_exists fun P hVal => ?_)
                  rcases hVal with ⟨hPn, _, _, _, _, _, _, _, _, _, _,
                    _, _, _, _, _, _, _, _, _, hY, _, _, _⟩
                  have hiLt : i.toNat < ps.n.toNat := by assumption
                  have hge : pb.yWs[i.toNat]'(by omega) = pb.yWs.getD i.toNat 0#64 :=
                    getElem_eq_getD pb.yWs 0#64 (by omega) rfl
                  have hfy := (hY ⟨i.toNat, hPn ▸ hiLt⟩).1
                  have hne := (f64IsFinite_iff_expMask _).mp hfy
                  rw [← hge] at hne
                  exact hne (by assumption)
              · -- Exit Loop 1 (`i = n`): enter Loop 2 (`j < p`)
                ftactic =>
                  have hyAll : ∀ i : Fin ps.n.toNat,
                      f64IsFinite (pb.yWs.getD i.val 0#64) = true :=
                    fun i => hyFin i.val (by omega)
                  refine wp_loop_inv_same (ts := [i64])
                    (fun (j, ()) => validateColInv pb ps.n.toNat ps.p.toNat j)
                    (fun (j, ()) => ps.p.toNat - j.toNat)
                    (fun Jp hJp => ?_) (fun Jp (j, ()) hinvP ihP => ?_)
                  · sym =>
                      fsteps
                      tactic =>
                        exact ⟨Nat.zero_le _, fun k hk => by rw [bv64_toNat_zero] at hk; omega⟩
                  · rcases hinvP with ⟨hjLe, hcols⟩
                    sym =>
                      fsteps
                      · -- Loop 2 `return false`: `iv_is_nan(lj)`
                        tactic =>
                          refine hQ false (false_iff_not_exists fun P hVal => ?_)
                          rcases hVal with ⟨_, hPp, _, _, _, _, _, _, _, _, _,
                            _, _, _, _, _, _, _, _, _, _, hC, _, _⟩
                          have hjLt : j.toNat < ps.p.toNat := by assumption
                          have hCj := hC ⟨j.toNat, hPp ▸ hjLt⟩
                          have hch := lo_hi_checks_of_decoded hCj.2.2.2.2.2.2.1 hCj.2.2.2.2.2.2.2
                            (P.hbox ⟨j.toNat, hPp ▸ hjLt⟩)
                          have glo : pb.loWs[j.toNat]'(by omega) = pb.loWs.getD j.toNat 0#64 :=
                            getElem_eq_getD pb.loWs 0#64 (by omega) rfl
                          exact hch.1 (glo ▸ by assumption)
                      · -- Loop 2 `return false`: `iv_is_nan(hj)`
                        tactic =>
                          refine hQ false (false_iff_not_exists fun P hVal => ?_)
                          rcases hVal with ⟨_, hPp, _, _, _, _, _, _, _, _, _,
                            _, _, _, _, _, _, _, _, _, _, hC, _, _⟩
                          have hjLt : j.toNat < ps.p.toNat := by assumption
                          have hCj := hC ⟨j.toNat, hPp ▸ hjLt⟩
                          have hch := lo_hi_checks_of_decoded hCj.2.2.2.2.2.2.1 hCj.2.2.2.2.2.2.2
                            (P.hbox ⟨j.toNat, hPp ▸ hjLt⟩)
                          have ghi : pb.hiWs[j.toNat]'(by omega) = pb.hiWs.getD j.toNat 0#64 :=
                            getElem_eq_getD pb.hiWs 0#64 (by omega) rfl
                          exact hch.2.1 (ghi ▸ by assumption)
                      · -- Loop 2 `return false`: `lj == iv_pinf()`
                        tactic =>
                          refine hQ false (false_iff_not_exists fun P hVal => ?_)
                          rcases hVal with ⟨_, hPp, _, _, _, _, _, _, _, _, _,
                            _, _, _, _, _, _, _, _, _, _, hC, _, _⟩
                          have hjLt : j.toNat < ps.p.toNat := by assumption
                          have hCj := hC ⟨j.toNat, hPp ▸ hjLt⟩
                          have hch := lo_hi_checks_of_decoded hCj.2.2.2.2.2.2.1 hCj.2.2.2.2.2.2.2
                            (P.hbox ⟨j.toNat, hPp ▸ hjLt⟩)
                          have glo : pb.loWs[j.toNat]'(by omega) = pb.loWs.getD j.toNat 0#64 :=
                            getElem_eq_getD pb.loWs 0#64 (by omega) rfl
                          have h1 : fcmpLeaf .eq .d (pb.loWs.getD j.toNat 0#64)
                              9218868437227405312 = true := glo ▸ by assumption
                          exact Bool.false_ne_true (hch.2.2.2.1.symm.trans h1)
                      · -- Loop 2 `return false`: `hj == iv_ninf()`
                        tactic =>
                          refine hQ false (false_iff_not_exists fun P hVal => ?_)
                          rcases hVal with ⟨_, hPp, _, _, _, _, _, _, _, _, _,
                            _, _, _, _, _, _, _, _, _, _, hC, _, _⟩
                          have hjLt : j.toNat < ps.p.toNat := by assumption
                          have hCj := hC ⟨j.toNat, hPp ▸ hjLt⟩
                          have hch := lo_hi_checks_of_decoded hCj.2.2.2.2.2.2.1 hCj.2.2.2.2.2.2.2
                            (P.hbox ⟨j.toNat, hPp ▸ hjLt⟩)
                          have ghi : pb.hiWs[j.toNat]'(by omega) = pb.hiWs.getD j.toNat 0#64 :=
                            getElem_eq_getD pb.hiWs 0#64 (by omega) rfl
                          have h1 : fcmpLeaf .eq .d (pb.hiWs.getD j.toNat 0#64)
                              18442240474082181120 = true := ghi ▸ by assumption
                          exact Bool.false_ne_true (hch.2.2.2.2.symm.trans h1)
                      · -- Inner Loop 2b: validate column `X[0..n, j]`
                        ftactic =>
                          have hjLt : j.toNat < ps.p.toNat := by assumption
                          have hjn : j.toNat * ps.n.toNat + ps.n.toNat ≤ pb.xWs.length := by
                            have h1 : (j.toNat + 1) * ps.n.toNat ≤ ps.p.toNat * ps.n.toNat :=
                              Nat.mul_le_mul_right _ (by omega)
                            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ps.p.toNat] at h1; omega
                          have hjnBv : (j * ps.n).toNat = j.toNat * ps.n.toNat := by
                            rw [BitVec.toNat_mul, Nat.mod_eq_of_lt]
                            have h1 := Nat.mul_le_mul (show j.toNat ≤ bwenMaxDim by omega) hnMax
                            unfold bwenMaxDim at h1; omega
                          have hjn8 : ((j * ps.n) * 8#64).toNat = 8 * (j.toNat * ps.n.toNat) := by
                            rw [BitVec.toNat_mul, hjnBv]
                            have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
                            have h1 := Nat.mul_le_mul (show j.toNat ≤ bwenMaxDim by omega) hnMax
                            unfold bwenMaxDim at h1
                            rw [h8, Nat.mod_eq_of_lt (by omega)]; omega
                          have hXcol : ∃ Rx,
                              (array64 (ps.pX + j * ps.n * 8)
                                ((pb.xWs.drop (j.toNat * ps.n.toNat)).take ps.n.toNat) ⋆
                                Rx) mem := by
                            have hsplit1 := array64_split_at ps.pX pb.xWs (j.toNat * ps.n.toNat)
                              (by omega)
                            have hsplit2 := array64_split_at
                              (ps.pX + BitVec.ofNat 64 (8 * (j.toNat * ps.n.toNat)))
                              (pb.xWs.drop (j.toNat * ps.n.toNat)) ps.n.toNat (by simp; omega)
                            have haddr : ps.pX + BitVec.ofNat 64 (8 * (j.toNat * ps.n.toNat)) =
                                ps.pX + j * ps.n * 8 := by
                              congr 1; apply BitVec.eq_of_toNat_eq
                              have hjn8' : (j * ps.n * (8 : BitVec 64)).toNat =
                                  8 * (j.toNat * ps.n.toNat) := hjn8
                              rw [hjn8', BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
                              have h1 := Nat.mul_le_mul (show j.toNat ≤ bwenMaxDim by omega) hnMax
                              unfold bwenMaxDim at h1; omega
                            rw [haddr] at hsplit1 hsplit2
                            rw [hsplit1, hsplit2] at hmU
                            refine ⟨array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
                                ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr,
                                ps.pGroupKind, ps.pGroupW] ⋆
                              array64 ps.pX (pb.xWs.take (j.toNat * ps.n.toNat)) ⋆
                              array64 (ps.pX + j * ps.n * 8 + BitVec.ofNat 64 (8 * ps.n.toNat))
                                ((pb.xWs.drop (j.toNat * ps.n.toNat)).drop ps.n.toNat) ⋆
                              array64 ps.pY pb.yWs ⋆
                              array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
                              array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆
                              array64 ps.pHi pb.hiWs ⋆
                              (if ps.nGroups = 0#64 then emp
                               else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
                                    array (t := i32) ps.pGroupKind pb.gKindWs ⋆
                                    array64 ps.pGroupW pb.gWws) ⋆ R,
                              sep_cast hmU (by ac_rfl)⟩
                          obtain ⟨Rx, hRx⟩ := hXcol
                          have hcolLen :
                              ((pb.xWs.drop (j.toNat * ps.n.toNat)).take ps.n.toNat).length =
                              ps.n.toNat := by simp; omega
                          clear hmU
                          generalize hxj : ps.pX + j * ps.n * 8 = xj at hRx ⊢
                          clear hxj
                          refine wp_loop_inv_same (ts := [i64])
                            (fun (k, ()) => validateXColInv pb ps.n.toNat j.toNat k)
                            (fun (k, ()) => ps.n.toNat - k.toNat)
                            (fun Jx hJx => ?_) (fun Jx (k, ()) hinvX ihX => ?_)
                          · sym =>
                              fsteps
                              tactic =>
                                exact ⟨Nat.zero_le _,
                                  fun r hr => by rw [bv64_toNat_zero] at hr; omega⟩
                          · rcases hinvX with ⟨hkLe, hxFin⟩
                            sym =>
                              fsteps
                              · -- Inner Loop 2b continues: measure decrease
                                tactic =>
                                  have hkLt : k.toNat < ps.n.toNat := by assumption
                                  have hk1 := bv64_add1_toNat k
                                    (by unfold bwenMaxDim at hnMax; omega)
                                  rw [hk1]; omega
                              · -- Inner Loop 2b continues: invariant preservation
                                tactic =>
                                  have hkLt : k.toNat < ps.n.toNat := by assumption
                                  have hk1 := bv64_add1_toNat k
                                    (by unfold bwenMaxDim at hnMax; omega)
                                  refine ⟨by rw [hk1]; omega, fun r hr => ?_⟩
                                  rw [hk1] at hr
                                  by_cases hrk : r = k.toNat
                                  · subst hrk
                                    have hge :
                                        ((pb.xWs.drop (j.toNat * ps.n.toNat)).take
                                          ps.n.toNat)[k.toNat]'(by omega) =
                                        pb.xWs.getD (j.toNat * ps.n.toNat + k.toNat) 0#64 := by
                                      rw [List.getElem_take, List.getElem_drop,
                                        getElem_eq_getD pb.xWs 0#64 (by omega) rfl]
                                    rw [← hge]
                                    exact (f64IsFinite_iff_expMask _).mpr (by assumption)
                                  · exact hxFin r (by omega)
                              · -- Inner Loop 2b `return false`: `X[k, j]` non-finite
                                tactic =>
                                  refine hQ false (false_iff_not_exists fun P hVal => ?_)
                                  rcases hVal with ⟨hPn, hPp, _, _, _, _, _, _, _, _, _,
                                    _, _, _, _, _, _, _, _, hX, _, _, _, _⟩
                                  have hkLt : k.toNat < ps.n.toNat := by assumption
                                  have hge :
                                      ((pb.xWs.drop (j.toNat * ps.n.toNat)).take
                                        ps.n.toNat)[k.toNat]'(by omega) =
                                      pb.xWs.getD (j.toNat * ps.n.toNat + k.toNat) 0#64 := by
                                    rw [List.getElem_take, List.getElem_drop,
                                      getElem_eq_getD pb.xWs 0#64 (by omega) rfl]
                                  have hfx := (hX ⟨k.toNat, hPn ▸ hkLt⟩ ⟨j.toNat, hPp ▸ hjLt⟩).1
                                  dsimp only at hfx
                                  rw [← hPn] at hfx
                                  have hne := (f64IsFinite_iff_expMask _).mp hfx
                                  rw [← hge] at hne
                                  exact hne (by assumption)
                              · -- Exit Inner Loop 2b: Loop 2 measure decrease
                                tactic =>
                                  have hj1 := bv64_add1_toNat j
                                    (by unfold bwenMaxDim at hpMax; omega)
                                  rw [hj1]; omega
                              · -- Exit Inner Loop 2b: Loop 2 invariant preservation
                                tactic =>
                                  have hj1 := bv64_add1_toNat j
                                    (by unfold bwenMaxDim at hpMax; omega)
                                  refine ⟨by rw [hj1]; omega, fun c hc => ?_⟩
                                  rw [hj1] at hc
                                  by_cases hcj : c = j.toNat
                                  · subst hcj
                                    have glp : pb.lpWs[j.toNat]'(by omega) =
                                        pb.lpWs.getD j.toNat 0#64 :=
                                      getElem_eq_getD pb.lpWs 0#64 (by omega) rfl
                                    have gln : pb.lnWs[j.toNat]'(by omega) =
                                        pb.lnWs.getD j.toNat 0#64 :=
                                      getElem_eq_getD pb.lnWs 0#64 (by omega) rfl
                                    have grh : pb.rhoWs[j.toNat]'(by omega) =
                                        pb.rhoWs.getD j.toNat 0#64 :=
                                      getElem_eq_getD pb.rhoWs 0#64 (by omega) rfl
                                    have glo : pb.loWs[j.toNat]'(by omega) =
                                        pb.loWs.getD j.toNat 0#64 :=
                                      getElem_eq_getD pb.loWs 0#64 (by omega) rfl
                                    have ghi : pb.hiWs[j.toNat]'(by omega) =
                                        pb.hiWs.getD j.toNat 0#64 :=
                                      getElem_eq_getD pb.hiWs 0#64 (by omega) rfl
                                    have hlpF : f64IsFinite (pb.lpWs.getD j.toNat 0#64) = true :=
                                      glp ▸ (f64IsFinite_iff_expMask _).mpr (by assumption)
                                    have hlnF : f64IsFinite (pb.lnWs.getD j.toNat 0#64) = true :=
                                      gln ▸ (f64IsFinite_iff_expMask _).mpr (by assumption)
                                    have hrhF : f64IsFinite (pb.rhoWs.getD j.toNat 0#64) = true :=
                                      grh ▸ (f64IsFinite_iff_expMask _).mpr (by assumption)
                                    have hlpNN : 0 ≤ f64ValRat (pb.lpWs.getD j.toNat 0#64) :=
                                      (fcmpLeaf_ge_zero_iff hlpF).mp (glp ▸ by assumption)
                                    have hlnNN : 0 ≤ f64ValRat (pb.lnWs.getD j.toNat 0#64) :=
                                      (fcmpLeaf_ge_zero_iff hlnF).mp (gln ▸ by assumption)
                                    have hrhNN : 0 ≤ f64ValRat (pb.rhoWs.getD j.toNat 0#64) :=
                                      (fcmpLeaf_ge_zero_iff hrhF).mp (grh ▸ by assumption)
                                    have hbd := lo_hi_decoded_of_checks
                                      (lj := pb.loWs.getD j.toNat 0#64)
                                      (hj := pb.hiWs.getD j.toNat 0#64)
                                      (glo ▸ by assumption) (ghi ▸ by assumption)
                                      (glo ▸ ghi ▸ by assumption)
                                      (glo ▸ by assumption) (ghi ▸ by assumption)
                                    exact ⟨hlpF, hlpNN, hlnF, hlnNN, hrhF, hrhNN, hbd,
                                      fun r hr => hxFin r (by omega)⟩
                                  · exact hcols c (by omega)
                      · -- Loop 2 `return false`: `!(lj <= hj)`
                        tactic =>
                          refine hQ false (false_iff_not_exists fun P hVal => ?_)
                          rcases hVal with ⟨_, hPp, _, _, _, _, _, _, _, _, _,
                            _, _, _, _, _, _, _, _, _, _, hC, _, _⟩
                          have hjLt : j.toNat < ps.p.toNat := by assumption
                          have hCj := hC ⟨j.toNat, hPp ▸ hjLt⟩
                          have hch := lo_hi_checks_of_decoded hCj.2.2.2.2.2.2.1 hCj.2.2.2.2.2.2.2
                            (P.hbox ⟨j.toNat, hPp ▸ hjLt⟩)
                          have glo : pb.loWs[j.toNat]'(by omega) = pb.loWs.getD j.toNat 0#64 :=
                            getElem_eq_getD pb.loWs 0#64 (by omega) rfl
                          have ghi : pb.hiWs[j.toNat]'(by omega) = pb.hiWs.getD j.toNat 0#64 :=
                            getElem_eq_getD pb.hiWs 0#64 (by omega) rfl
                          have h1 : fcmpLeaf .le .d (pb.loWs.getD j.toNat 0#64)
                              (pb.hiWs.getD j.toNat 0#64) = false := glo ▸ ghi ▸ by assumption
                          rw [hch.2.2.1] at h1; cases h1
                      · -- Loop 2 `return false`: `!(rj >= 0.0)`
                        tactic =>
                          refine hQ false (false_iff_not_exists fun P hVal => ?_)
                          rcases hVal with ⟨_, hPp, _, _, _, _, _, _, _, _, _,
                            _, _, _, _, _, _, _, _, _, _, hC, _, _⟩
                          have hjLt : j.toNat < ps.p.toNat := by assumption
                          have hCj := hC ⟨j.toNat, hPp ▸ hjLt⟩
                          have grh : pb.rhoWs[j.toNat]'(by omega) = pb.rhoWs.getD j.toNat 0#64 :=
                            getElem_eq_getD pb.rhoWs 0#64 (by omega) rfl
                          have hge := (fcmpLeaf_ge_zero_iff hCj.2.2.2.2.1).mpr
                            (hCj.2.2.2.2.2.1 ▸ P.hrho ⟨j.toNat, hPp ▸ hjLt⟩)
                          have hf : fcmpLeaf .ge .d (pb.rhoWs.getD j.toNat 0#64) 0#64 = false :=
                            grh ▸ by assumption
                          rw [hge] at hf; cases hf
                      · -- Loop 2 `return false`: `!iv_is_finite(rj)`
                        tactic =>
                          refine hQ false (false_iff_not_exists fun P hVal => ?_)
                          rcases hVal with ⟨_, hPp, _, _, _, _, _, _, _, _, _,
                            _, _, _, _, _, _, _, _, _, _, hC, _, _⟩
                          have hjLt : j.toNat < ps.p.toNat := by assumption
                          have hCj := hC ⟨j.toNat, hPp ▸ hjLt⟩
                          have grh : pb.rhoWs[j.toNat]'(by omega) = pb.rhoWs.getD j.toNat 0#64 :=
                            getElem_eq_getD pb.rhoWs 0#64 (by omega) rfl
                          have hne := (f64IsFinite_iff_expMask _).mp hCj.2.2.2.2.1
                          rw [← grh] at hne; exact hne (by assumption)
                      · -- Loop 2 `return false`: `!(ln >= 0.0)`
                        tactic =>
                          refine hQ false (false_iff_not_exists fun P hVal => ?_)
                          rcases hVal with ⟨_, hPp, _, _, _, _, _, _, _, _, _,
                            _, _, _, _, _, _, _, _, _, _, hC, _, _⟩
                          have hjLt : j.toNat < ps.p.toNat := by assumption
                          have hCj := hC ⟨j.toNat, hPp ▸ hjLt⟩
                          have gln : pb.lnWs[j.toNat]'(by omega) = pb.lnWs.getD j.toNat 0#64 :=
                            getElem_eq_getD pb.lnWs 0#64 (by omega) rfl
                          have hge := (fcmpLeaf_ge_zero_iff hCj.2.2.1).mpr
                            (hCj.2.2.2.1 ▸ P.hlamNeg ⟨j.toNat, hPp ▸ hjLt⟩)
                          have hf : fcmpLeaf .ge .d (pb.lnWs.getD j.toNat 0#64) 0#64 = false :=
                            gln ▸ by assumption
                          rw [hge] at hf; cases hf
                      · -- Loop 2 `return false`: `!iv_is_finite(ln)`
                        tactic =>
                          refine hQ false (false_iff_not_exists fun P hVal => ?_)
                          rcases hVal with ⟨_, hPp, _, _, _, _, _, _, _, _, _,
                            _, _, _, _, _, _, _, _, _, _, hC, _, _⟩
                          have hjLt : j.toNat < ps.p.toNat := by assumption
                          have hCj := hC ⟨j.toNat, hPp ▸ hjLt⟩
                          have gln : pb.lnWs[j.toNat]'(by omega) = pb.lnWs.getD j.toNat 0#64 :=
                            getElem_eq_getD pb.lnWs 0#64 (by omega) rfl
                          have hne := (f64IsFinite_iff_expMask _).mp hCj.2.2.1
                          rw [← gln] at hne; exact hne (by assumption)
                      · -- Loop 2 `return false`: `!(lp >= 0.0)`
                        tactic =>
                          refine hQ false (false_iff_not_exists fun P hVal => ?_)
                          rcases hVal with ⟨_, hPp, _, _, _, _, _, _, _, _, _,
                            _, _, _, _, _, _, _, _, _, _, hC, _, _⟩
                          have hjLt : j.toNat < ps.p.toNat := by assumption
                          have hCj := hC ⟨j.toNat, hPp ▸ hjLt⟩
                          have glp : pb.lpWs[j.toNat]'(by omega) = pb.lpWs.getD j.toNat 0#64 :=
                            getElem_eq_getD pb.lpWs 0#64 (by omega) rfl
                          have hge := (fcmpLeaf_ge_zero_iff hCj.1).mpr
                            (hCj.2.1 ▸ P.hlamPos ⟨j.toNat, hPp ▸ hjLt⟩)
                          have hf : fcmpLeaf .ge .d (pb.lpWs.getD j.toNat 0#64) 0#64 = false :=
                            glp ▸ by assumption
                          rw [hge] at hf; cases hf
                      · -- Loop 2 `return false`: `!iv_is_finite(lp)`
                        tactic =>
                          refine hQ false (false_iff_not_exists fun P hVal => ?_)
                          rcases hVal with ⟨_, hPp, _, _, _, _, _, _, _, _, _,
                            _, _, _, _, _, _, _, _, _, _, hC, _, _⟩
                          have hjLt : j.toNat < ps.p.toNat := by assumption
                          have hCj := hC ⟨j.toNat, hPp ▸ hjLt⟩
                          have glp : pb.lpWs[j.toNat]'(by omega) = pb.lpWs.getD j.toNat 0#64 :=
                            getElem_eq_getD pb.lpWs 0#64 (by omega) rfl
                          have hne := (f64IsFinite_iff_expMask _).mp hCj.1
                          rw [← glp] at hne; exact hne (by assumption)
                      -- Exit Loop 2 (`j = p`): `n_groups > 0` pointer / bound failures
                      · tactic =>
                          refine hQ false (false_iff_not_exists fun P hVal => ?_)
                          have hng := P.hng
                          have := hVal.2.1; have := hVal.2.2.1; omega
                      · tactic =>
                          refine hQ false (false_iff_not_exists fun P hVal => ?_)
                          have hngPos : 0 < ps.nGroups.toNat := by
                            have hgt : (0 : BitVec 64).toNat < ps.nGroups.toNat := by
                              assumption
                            rw [bv64_toNat_zero] at hgt; omega
                          have hPng := hVal.2.2.1
                          exact (hVal.2.2.2.2.2.2.2.2.2.2.1 (by omega)).1 (by assumption)
                      · tactic =>
                          refine hQ false (false_iff_not_exists fun P hVal => ?_)
                          have hngPos : 0 < ps.nGroups.toNat := by
                            have hgt : (0 : BitVec 64).toNat < ps.nGroups.toNat := by
                              assumption
                            rw [bv64_toNat_zero] at hgt; omega
                          have hPng := hVal.2.2.1
                          exact (hVal.2.2.2.2.2.2.2.2.2.2.1 (by omega)).2.1 (by assumption)
                      · tactic =>
                          refine hQ false (false_iff_not_exists fun P hVal => ?_)
                          have hngPos : 0 < ps.nGroups.toNat := by
                            have hgt : (0 : BitVec 64).toNat < ps.nGroups.toNat := by
                              assumption
                            rw [bv64_toNat_zero] at hgt; omega
                          have hPng := hVal.2.2.1
                          exact (hVal.2.2.2.2.2.2.2.2.2.2.1 (by omega)).2.2 (by assumption)
                      · -- Exit Loop 2: `n_groups > 0` and pointers non-null and `n_groups ≤ p`
                        ftactic =>
                          have hcolsAll : ∀ j : Fin ps.p.toNat,
                              validateColProp pb ps.n.toNat j.val :=
                            fun j => hcols j.val (by omega)
                          have hngPos : 0 < ps.nGroups.toNat := by
                            have hgt : (0 : BitVec 64).toNat < ps.nGroups.toNat := by
                              assumption
                            rw [bv64_toNat_zero] at hgt; omega
                          have hngLe : ps.nGroups.toNat ≤ ps.p.toNat := by
                            have hle : ¬(ps.p.toNat < ps.nGroups.toNat) := by assumption
                            omega
                          have hngNe0 : ps.nGroups ≠ 0#64 :=
                            fun h => by have := congrArg BitVec.toNat h; simp at this; omega
                          simp only [hngNe0, ↓reduceIte] at hmU
                          obtain ⟨hgpL, hgkL, hgwL⟩ := hgL hngPos hngLe
                          sym =>
                            fsteps
                            · -- `group_ptr[0] != 0`: `return false`
                              tactic =>
                                refine hQ false (false_iff_not_exists fun P hVal => ?_)
                                rcases hVal with ⟨_, _, hPng, _, _, _, _, _, _, _, _,
                                  _, _, _, _, _, _, _, _, _, _, _, hGpos, _⟩
                                have hgp := (hGpos (by omega)).1 ⟨0, Nat.zero_lt_succ _⟩
                                have g0e : pb.gPtrWs[0]'(by omega) =
                                    pb.gPtrWs.getD 0 0#32 :=
                                  getElem_eq_getD pb.gPtrWs 0#32 (by omega) rfl
                                have hne : BitVec.zeroExtend 64
                                    (pb.gPtrWs[0]'(by omega)) ≠ 0#64 := by assumption
                                apply hne; apply BitVec.eq_of_toNat_eq
                                rw [g0e, BitVec.toNat_setWidth]
                                have hlt := (pb.gPtrWs.getD 0 0#32).isLt
                                rw [Nat.mod_eq_of_lt (by omega), hgp, P.hgPtr0]; rfl
                            · -- `group_ptr[0] == 0`: enter Loop 3 (`g < n_groups`)
                              ftactic =>
                                refine wp_loop_inv_same (ts := [i64])
                                  (fun (g, ()) => validateGrpInv pb ps.p.toNat
                                    ps.nGroups.toNat g)
                                  (fun (g, ()) => ps.nGroups.toNat - g.toNat)
                                  (fun Jg hJg => ?_) (fun Jg (g, ()) hinvG ihG => ?_)
                                · sym =>
                                    fsteps
                                    tactic =>
                                      exact ⟨Nat.zero_le _,
                                        fun k hk => by rw [bv64_toNat_zero] at hk; omega⟩
                                · rcases hinvG with ⟨hgLe, hgrps⟩
                                  sym =>
                                    fsteps
                                    · -- Loop 3 `return false`: `g1 > p`
                                      tactic =>
                                        refine hQ false
                                          (false_iff_not_exists fun P hVal => ?_)
                                        rcases hVal with ⟨_, hPp, hPng, _, _, _, _, _, _, _, _,
                                          _, _, _, _, _, _, _, _, _, _, _, hGpos, _⟩
                                        have hgLt : g.toNat < ps.nGroups.toNat := by
                                          assumption
                                        have hPne : (P.ng == 0) = false :=
                                          beq_false_of_ne (by omega)
                                        have hgEff : g.toNat < P.effNg := by
                                          unfold UnifiedProb.effNg
                                          simp only [hPne, Bool.false_eq_true, ↓reduceIte]
                                          omega
                                        have hgp := (hGpos (by omega)).1
                                        have hg1Eq := hgp (⟨g.toNat, hgEff⟩ : Fin P.effNg).succ
                                        dsimp only [Fin.val_succ] at hg1Eq
                                        have hg1Le := P.g1_le_p ⟨g.toNat, hgEff⟩
                                        unfold UnifiedProb.g1 at hg1Le
                                        have gg1 : pb.gPtrWs[g.toNat + 1]'(by omega) =
                                            pb.gPtrWs.getD (g.toNat + 1) 0#32 :=
                                          getElem_eq_getD pb.gPtrWs 0#32 (by omega) rfl
                                        have h2 := (pb.gPtrWs[g.toNat + 1]'(by omega)).isLt
                                        rw [← gg1] at hg1Eq
                                        omega
                                    · -- Loop 3 `return false`: `kd > 2`
                                      tactic =>
                                        refine hQ false
                                          (false_iff_not_exists fun P hVal => ?_)
                                        rcases hVal with ⟨_, _, hPng, _, _, _, _, _, _, _, _,
                                          _, _, _, _, _, _, _, _, _, _, _, hGpos, _⟩
                                        have hgLt : g.toNat < ps.nGroups.toNat := by
                                          assumption
                                        have hPne : (P.ng == 0) = false :=
                                          beq_false_of_ne (by omega)
                                        have hgEff : g.toNat < P.effNg := by
                                          unfold UnifiedProb.effNg
                                          simp only [hPne, Bool.false_eq_true, ↓reduceIte]
                                          omega
                                        have hgk := (hGpos (by omega)).2 ⟨g.toNat, hgEff⟩
                                        have hle2 := decodeBlockKind_le_two hgk.1
                                        have ggk : pb.gKindWs[g.toNat]'(by omega) =
                                            pb.gKindWs.getD g.toNat 0#32 :=
                                          getElem_eq_getD pb.gKindWs 0#32 (by omega) rfl
                                        have h2 := bv32_toNat_two
                                        rw [← ggk] at hle2
                                        omega
                                    · -- Loop 3 continues: measure decrease
                                      tactic =>
                                        have hgLt : g.toNat < ps.nGroups.toNat := by
                                          assumption
                                        have hg1 := bv64_add1_toNat g
                                          (by unfold bwenMaxDim at hpMax; omega)
                                        rw [hg1]; omega
                                    · -- Loop 3 continues: invariant preservation
                                      tactic =>
                                        have hgLt : g.toNat < ps.nGroups.toNat := by
                                          assumption
                                        have hg1 := bv64_add1_toNat g
                                          (by unfold bwenMaxDim at hpMax; omega)
                                        refine ⟨by rw [hg1]; omega, fun k hk => ?_⟩
                                        rw [hg1] at hk
                                        by_cases hkg : k = g.toNat
                                        · subst hkg
                                          have gg0 : pb.gPtrWs[g.toNat]'(by omega) =
                                              pb.gPtrWs.getD g.toNat 0#32 :=
                                            getElem_eq_getD pb.gPtrWs 0#32 (by omega) rfl
                                          have gg1 : pb.gPtrWs[g.toNat + 1]'(by omega) =
                                              pb.gPtrWs.getD (g.toNat + 1) 0#32 :=
                                            getElem_eq_getD pb.gPtrWs 0#32 (by omega) rfl
                                          have ggk : pb.gKindWs[g.toNat]'(by omega) =
                                              pb.gKindWs.getD g.toNat 0#32 :=
                                            getElem_eq_getD pb.gKindWs 0#32 (by omega) rfl
                                          have ggw : pb.gWws[g.toNat]'(by omega) =
                                              pb.gWws.getD g.toNat 0#64 :=
                                            getElem_eq_getD pb.gWws 0#64 (by omega) rfl
                                          have hgwF : f64IsFinite
                                              (pb.gWws.getD g.toNat 0#64) = true :=
                                            ggw ▸ (f64IsFinite_iff_expMask _).mpr
                                              (by assumption)
                                          have hgwNN : 0 ≤ f64ValRat
                                              (pb.gWws.getD g.toNat 0#64) :=
                                            (fcmpLeaf_ge_zero_iff hgwF).mp
                                              (ggw ▸ by assumption)
                                          have h1lt := (pb.gPtrWs[g.toNat]'(by omega)).isLt
                                          have h2lt := (pb.gPtrWs[g.toNat + 1]'(by omega)).isLt
                                          have h2_32 := bv32_toNat_two
                                          refine ⟨by rw [← gg0, ← gg1]; omega,
                                            by rw [← gg1]; omega,
                                            decodeBlockKind_isSome_of_le_two
                                              (by rw [← ggk]; omega),
                                            hgwF, hgwNN⟩
                                        · exact hgrps k (by omega)
                                    · -- Loop 3 `return false`: `!(gw >= 0.0)`
                                      tactic =>
                                        refine hQ false
                                          (false_iff_not_exists fun P hVal => ?_)
                                        rcases hVal with ⟨_, _, hPng, _, _, _, _, _, _, _, _,
                                          _, _, _, _, _, _, _, _, _, _, _, hGpos, _⟩
                                        have hgLt : g.toNat < ps.nGroups.toNat := by
                                          assumption
                                        have hPne : (P.ng == 0) = false :=
                                          beq_false_of_ne (by omega)
                                        have hgEff : g.toNat < P.effNg := by
                                          unfold UnifiedProb.effNg
                                          simp only [hPne, Bool.false_eq_true, ↓reduceIte]
                                          omega
                                        have hgk := (hGpos (by omega)).2 ⟨g.toNat, hgEff⟩
                                        have ggw : pb.gWws[g.toNat]'(by omega) =
                                            pb.gWws.getD g.toNat 0#64 :=
                                          getElem_eq_getD pb.gWws 0#64 (by omega) rfl
                                        have hge := (fcmpLeaf_ge_zero_iff hgk.2.1).mpr
                                          (hgk.2.2 ▸ P.hgWeight ⟨g.toNat, hgEff⟩)
                                        have hf : fcmpLeaf .ge .d
                                            (pb.gWws.getD g.toNat 0#64) 0#64 = false :=
                                          ggw ▸ by assumption
                                        rw [hge] at hf; cases hf
                                    · -- Loop 3 `return false`: `!iv_is_finite(gw)`
                                      tactic =>
                                        refine hQ false
                                          (false_iff_not_exists fun P hVal => ?_)
                                        rcases hVal with ⟨_, _, hPng, _, _, _, _, _, _, _, _,
                                          _, _, _, _, _, _, _, _, _, _, _, hGpos, _⟩
                                        have hgLt : g.toNat < ps.nGroups.toNat := by
                                          assumption
                                        have hPne : (P.ng == 0) = false :=
                                          beq_false_of_ne (by omega)
                                        have hgEff : g.toNat < P.effNg := by
                                          unfold UnifiedProb.effNg
                                          simp only [hPne, Bool.false_eq_true, ↓reduceIte]
                                          omega
                                        have hgk := (hGpos (by omega)).2 ⟨g.toNat, hgEff⟩
                                        have ggw : pb.gWws[g.toNat]'(by omega) =
                                            pb.gWws.getD g.toNat 0#64 :=
                                          getElem_eq_getD pb.gWws 0#64 (by omega) rfl
                                        have hne := (f64IsFinite_iff_expMask _).mp hgk.2.1
                                        rw [← ggw] at hne; exact hne (by assumption)
                                    · -- Loop 3 `return false`: `!(g0 < g1)`
                                      tactic =>
                                        refine hQ false
                                          (false_iff_not_exists fun P hVal => ?_)
                                        rcases hVal with ⟨_, _, hPng, _, _, _, _, _, _, _, _,
                                          _, _, _, _, _, _, _, _, _, _, _, hGpos, _⟩
                                        have hgLt : g.toNat < ps.nGroups.toNat := by
                                          assumption
                                        have hPne : (P.ng == 0) = false :=
                                          beq_false_of_ne (by omega)
                                        have hgEff : g.toNat < P.effNg := by
                                          unfold UnifiedProb.effNg
                                          simp only [hPne, Bool.false_eq_true, ↓reduceIte]
                                          omega
                                        have hgp := (hGpos (by omega)).1
                                        have hmono := P.hgPtrMono ⟨g.toNat, hgEff⟩
                                        have hg0Eq := hgp (⟨g.toNat, hgEff⟩ : Fin P.effNg).castSucc
                                        have hg1Eq := hgp (⟨g.toNat, hgEff⟩ : Fin P.effNg).succ
                                        dsimp only [Fin.val_castSucc, Fin.val_succ] at hg0Eq hg1Eq
                                        have gg0 : pb.gPtrWs[g.toNat]'(by omega) =
                                            pb.gPtrWs.getD g.toNat 0#32 :=
                                          getElem_eq_getD pb.gPtrWs 0#32 (by omega) rfl
                                        have gg1 : pb.gPtrWs[g.toNat + 1]'(by omega) =
                                            pb.gPtrWs.getD (g.toNat + 1) 0#32 :=
                                          getElem_eq_getD pb.gPtrWs 0#32 (by omega) rfl
                                        have h1 := (pb.gPtrWs[g.toNat]'(by omega)).isLt
                                        have h2 := (pb.gPtrWs[g.toNat + 1]'(by omega)).isLt
                                        rw [← gg0] at hg0Eq; rw [← gg1] at hg1Eq
                                        omega
                                    · -- Exit Loop 3 `return false`: `group_ptr[ng] != p`
                                      tactic =>
                                        refine hQ false
                                          (false_iff_not_exists fun P hVal => ?_)
                                        rcases hVal with ⟨_, hPp, hPng, _, _, _, _, _, _, _, _,
                                          _, _, _, _, _, _, _, _, _, _, _, hGpos, _⟩
                                        have hPne : (P.ng == 0) = false :=
                                          beq_false_of_ne (by omega)
                                        have hgp := (hGpos (by omega)).1
                                        have hlast := P.hgPtrLast
                                        have hEq := hgp ⟨P.effNg, Nat.lt_succ_self _⟩
                                        have hEffEq : P.effNg = ps.nGroups.toNat := by
                                          unfold UnifiedProb.effNg
                                          simp only [hPne, Bool.false_eq_true, ↓reduceIte]
                                          exact hPng.symm
                                        dsimp only at hEq
                                        have hfin : (⟨P.effNg, Nat.lt_succ_self _⟩ :
                                            Fin ((if P.ng == 0 then 1 else P.ng) + 1)) =
                                            ⟨if P.ng == 0 then 1 else P.ng,
                                              Nat.lt_succ_self _⟩ := rfl
                                        rw [hfin, hlast, ← hPp] at hEq
                                        rw [hEffEq] at hEq
                                        have gle : pb.gPtrWs[ps.nGroups.toNat]'(by omega) =
                                            pb.gPtrWs.getD ps.nGroups.toNat 0#32 :=
                                          getElem_eq_getD pb.gPtrWs 0#32 (by omega) rfl
                                        have hne : BitVec.zeroExtend 64
                                            (pb.gPtrWs[ps.nGroups.toNat]'(by omega)) ≠
                                            ps.p := by assumption
                                        apply hne; apply BitVec.eq_of_toNat_eq
                                        rw [gle, BitVec.toNat_setWidth]
                                        have hlt :=
                                          (pb.gPtrWs.getD ps.nGroups.toNat 0#32).isLt
                                        rw [Nat.mod_eq_of_lt (by omega), hEq]
                                    · -- Exit Loop 3 `return true`: `group_ptr[ng] == p`!
                                      tactic =>
                                        refine hQ true ⟨fun _ => ?_, fun _ => rfl⟩
                                        have hngNe : (ps.nGroups.toNat == 0) = false :=
                                          beq_false_of_ne (by omega)
                                        have hgp0 : (pb.gPtrWs.getD 0 0#32).toNat = 0 := by
                                          have g0e : pb.gPtrWs[0]'(by omega) =
                                              pb.gPtrWs.getD 0 0#32 :=
                                            getElem_eq_getD pb.gPtrWs 0#32 (by omega) rfl
                                          have h0 : BitVec.zeroExtend 64
                                              (pb.gPtrWs[0]'(by omega)) = 0#64 := by
                                            assumption
                                          have h0n := congrArg BitVec.toNat h0
                                          rw [g0e, BitVec.toNat_setWidth] at h0n
                                          have hlt := (pb.gPtrWs.getD 0 0#32).isLt
                                          simp only [BitVec.toNat_ofNat] at h0n; omega
                                        have hgpLast :
                                            (pb.gPtrWs.getD ps.nGroups.toNat 0#32).toNat =
                                            ps.p.toNat := by
                                          have gle : pb.gPtrWs[ps.nGroups.toNat]'(by omega) =
                                              pb.gPtrWs.getD ps.nGroups.toNat 0#32 :=
                                            getElem_eq_getD pb.gPtrWs 0#32 (by omega) rfl
                                          have hl : BitVec.zeroExtend 64
                                              (pb.gPtrWs[ps.nGroups.toNat]'(by omega)) =
                                              ps.p := by assumption
                                          have hln := congrArg BitVec.toNat hl
                                          rw [gle, BitVec.toNat_setWidth] at hln
                                          have hlt :=
                                            (pb.gPtrWs.getD ps.nGroups.toNat 0#32).isLt
                                          omega
                                        refine ⟨{
                                          n := ps.n.toNat
                                          p := ps.p.toNat
                                          ng := ps.nGroups.toNat
                                          hn := ⟨hnPos, hnMax⟩
                                          hp := ⟨hpPos, hpMax⟩
                                          hng := hngLe
                                          X := fun i j => f64ValRat
                                            (pb.xWs.getD (j.val * ps.n.toNat + i.val) 0#64)
                                          y := fun i => f64ValRat (pb.yWs.getD i.val 0#64)
                                          lamPos := fun j =>
                                            f64ValRat (pb.lpWs.getD j.val 0#64)
                                          lamNeg := fun j =>
                                            f64ValRat (pb.lnWs.getD j.val 0#64)
                                          rho := fun j =>
                                            f64ValRat (pb.rhoWs.getD j.val 0#64)
                                          lo := fun j =>
                                            (decodeLoBound
                                              (pb.loWs.getD j.val 0#64)).getD none
                                          hi := fun j =>
                                            (decodeHiBound
                                              (pb.hiWs.getD j.val 0#64)).getD none
                                          hlamPos := fun j => (hcolsAll j).2.1
                                          hlamNeg := fun j => (hcolsAll j).2.2.2.1
                                          hrho := fun j => (hcolsAll j).2.2.2.2.2.1
                                          hbox := fun j => by
                                            obtain ⟨loO, hiO, h1, h2, h3⟩ :=
                                              (hcolsAll j).2.2.2.2.2.2.1
                                            rw [h1, h2]; exact h3
                                          gPtr := fun k => (pb.gPtrWs.getD k.val 0#32).toNat
                                          gKind := fun g =>
                                            (decodeBlockKind
                                              (pb.gKindWs.getD g.val 0#32).toNat).getD .bwen
                                          gWeight := fun g =>
                                            f64ValRat (pb.gWws.getD g.val 0#64)
                                          hgPtr0 := hgp0
                                          hgPtrLast := by
                                            simp only [hngNe, Bool.false_eq_true, ↓reduceIte]
                                            exact hgpLast
                                          hgPtrMono := fun g => by
                                            have hgLt : g.val < ps.nGroups.toNat := by
                                              have := g.isLt
                                              simp only [hngNe, Bool.false_eq_true,
                                                ↓reduceIte] at this
                                              exact this
                                            exact (hgrps g.val (by omega)).1
                                          hgWeight := fun g => by
                                            have hgLt : g.val < ps.nGroups.toNat := by
                                              have := g.isLt
                                              simp only [hngNe, Bool.false_eq_true,
                                                ↓reduceIte] at this
                                              exact this
                                            exact (hgrps g.val (by omega)).2.2.2.2
                                        }, ?_⟩
                                        refine ⟨rfl, rfl, rfl,
                                          by assumption, by assumption, by assumption,
                                          by assumption, by assumption, by assumption,
                                          by assumption,
                                          fun _ => ⟨by assumption, by assumption,
                                            by assumption⟩,
                                          hxL, hyL, hlpL, hlnL, hrhoL, hloL, hhiL,
                                          fun _ => ⟨hgpL, hgkL, hgwL⟩,
                                          fun i j =>
                                            ⟨(hcolsAll j).2.2.2.2.2.2.2 i.val i.isLt, rfl⟩,
                                          fun i => ⟨hyAll i, rfl⟩,
                                          fun j => by
                                            obtain ⟨h1, _, h2, _, h3, _,
                                              ⟨loO, hiO, hlo, hhi, _⟩, _⟩ := hcolsAll j
                                            exact ⟨h1, rfl, h2, rfl, h3, rfl,
                                              by dsimp only; rw [hlo]; rfl,
                                              by dsimp only; rw [hhi]; rfl⟩,
                                          fun _ => ⟨fun _ => rfl, fun g => by
                                            have hgLt : g.val < ps.nGroups.toNat := by
                                              have := g.isLt
                                              unfold UnifiedProb.effNg at this
                                              simp only [hngNe, Bool.false_eq_true,
                                                ↓reduceIte] at this
                                              exact this
                                            have hgg := hgrps g.val (by omega)
                                            cases hdk : decodeBlockKind
                                                (pb.gKindWs.getD g.val 0#32).toNat with
                                            | none => rw [hdk] at hgg; cases hgg.2.2.1
                                            | some bk =>
                                              exact ⟨by dsimp only; rw [hdk]; rfl,
                                                hgg.2.2.2.1, rfl⟩⟩,
                                          fun h0 => absurd h0 (by dsimp only; omega)⟩
                      · -- Exit Loop 2: `n_groups == 0`: return `true` with single BWEN block!
                        tactic =>
                          have hcolsAll : ∀ j : Fin ps.p.toNat,
                              validateColProp pb ps.n.toNat j.val :=
                            fun j => hcols j.val (by omega)
                          refine hQ true ⟨fun _ => ?_, fun _ => rfl⟩
                          have hng0 : ps.nGroups.toNat = 0 := by
                            have hle : ¬((0 : BitVec 64).toNat < ps.nGroups.toNat) := by
                              assumption
                            rw [bv64_toNat_zero] at hle; omega
                          refine ⟨{
                            n := ps.n.toNat
                            p := ps.p.toNat
                            ng := 0
                            hn := ⟨hnPos, hnMax⟩
                            hp := ⟨hpPos, hpMax⟩
                            hng := Nat.zero_le _
                            X := fun i j =>
                              f64ValRat (pb.xWs.getD (j.val * ps.n.toNat + i.val) 0#64)
                            y := fun i => f64ValRat (pb.yWs.getD i.val 0#64)
                            lamPos := fun j => f64ValRat (pb.lpWs.getD j.val 0#64)
                            lamNeg := fun j => f64ValRat (pb.lnWs.getD j.val 0#64)
                            rho := fun j => f64ValRat (pb.rhoWs.getD j.val 0#64)
                            lo := fun j =>
                              (decodeLoBound (pb.loWs.getD j.val 0#64)).getD none
                            hi := fun j =>
                              (decodeHiBound (pb.hiWs.getD j.val 0#64)).getD none
                            hlamPos := fun j => (hcolsAll j).2.1
                            hlamNeg := fun j => (hcolsAll j).2.2.2.1
                            hrho := fun j => (hcolsAll j).2.2.2.2.2.1
                            hbox := fun j => by
                              obtain ⟨loO, hiO, h1, h2, h3⟩ := (hcolsAll j).2.2.2.2.2.2.1
                              rw [h1, h2]; exact h3
                            gPtr := fun k => if k.val == 0 then 0 else ps.p.toNat
                            gKind := fun _ => .bwen
                            gWeight := fun _ => 0
                            hgPtr0 := rfl
                            hgPtrLast := rfl
                            hgPtrMono := fun g => by
                              have hg0 : g.val = 0 := by
                                have hlt := g.isLt
                                simp only [beq_self_eq_true, ↓reduceIte] at hlt; omega
                              simp only [Fin.val_castSucc, Fin.val_succ, hg0, beq_self_eq_true,
                                ↓reduceIte, show (0 + 1 == 0) = false from rfl, Bool.false_eq_true]
                              omega
                            hgWeight := fun _ => Rat.le_refl
                          }, ?_⟩
                          refine ⟨rfl, rfl, hng0,
                            by assumption, by assumption, by assumption, by assumption,
                            by assumption, by assumption, by assumption,
                            fun h => by dsimp only at h; omega,
                            hxL, hyL, hlpL, hlnL, hrhoL, hloL, hhiL,
                            fun h => by dsimp only at h; omega,
                            fun i j => ⟨(hcolsAll j).2.2.2.2.2.2.2 i.val i.isLt, rfl⟩,
                            fun i => ⟨hyAll i, rfl⟩,
                            fun j => by
                              obtain ⟨h1, _, h2, _, h3, _, ⟨loO, hiO, hlo, hhi, _⟩, _⟩ :=
                                hcolsAll j
                              exact ⟨h1, rfl, h2, rfl, h3, rfl,
                                by dsimp only; rw [hlo]; rfl,
                                by dsimp only; rw [hhi]; rfl⟩,
                            fun h => by dsimp only at h; omega,
                            fun _ => ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩⟩

/-! ## 4. `bwen_group_is_pure_wp` -/

/-- `bwen_group_is_pure` satisfies `bwenGroupIsPureSpec`. -/
public theorem bwen_group_is_pure_wp (Γ : Env) :
    ∀ xs m Q X, bwenGroupIsPureSpec xs m Q X →
      Func.wp Γ bwen_group_is_pure_body xs m Q X := by
  rintro ⟨probPtr, g0, g1, ⟨⟩⟩ mem Q X ⟨ps, pb, P, R, hm, hVal, hg01, hg1p, hQ⟩
  unfold Func.wp bwen_group_is_pure_body
  have hmU :
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        (if ps.nGroups = 0#64 then emp
         else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
              array (t := i32) ps.pGroupKind pb.gKindWs ⋆
              array64 ps.pGroupW pb.gWws) ⋆ R) mem := hm
  clear hm
  rcases hVal with ⟨_, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, hrhoL, hloL, hhiL, _, _, _, hC, _, _⟩
  have hpMax : P.p ≤ bwenMaxDim := P.hp.2
  sym =>
    fsteps
    ftactic =>
      refine wp_loop_inv_same (ts := [i64])
        (fun (j, ()) => g0.toNat ≤ j.toNat ∧ j.toNat ≤ g1.toNat ∧
          ∀ k : Fin P.p, g0.toNat ≤ k.val → k.val < j.toNat →
            P.rho k = 0 ∧ P.lo k = none ∧ P.hi k = none)
        (fun (j, ()) => g1.toNat - j.toNat)
        (fun J hJ => ?_) (fun J (j, ()) hinv ih => ?_)
      · sym => fsteps; tactic => exact ⟨Nat.le_refl _, hg01, fun _ h1 h2 => by omega⟩
      · rcases hinv with ⟨hge, hle, hpure⟩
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
                  have hdl := hcol.2.2.2.2.2.2.1
                  unfold decodeLoBound at hdl
                  simp only [hnf, Bool.false_eq_true, ↓reduceIte] at hdl
                  split at hdl
                  · exact (Option.some.inj hdl).symm
                  · cases hdl
                have hhiN : P.hi k = none := by
                  have hnf : f64IsFinite (pb.hiWs.getD k.val 0#64) = false := by
                    apply Bool.eq_false_iff.mpr; intro hf
                    exact (f64IsFinite_iff_expMask _).mp hf (ghi ▸ by assumption)
                  have hdh := hcol.2.2.2.2.2.2.2
                  unfold decodeHiBound at hdh
                  simp only [hnf, Bool.false_eq_true, ↓reduceIte] at hdh
                  split at hdh
                  · exact (Option.some.inj hdh).symm
                  · cases hdh
                exact ⟨hrho0, hloN, hhiN⟩
              · exact hpure k hk1 (by omega)
          · tactic =>
              intro _ k hk1 hk2; exact hpure k hk1 (by omega)

#assert_std3 bwen_prob_bytes_size_wp
#assert_std3 bwen_validate_prob_wp
#assert_std3 bwen_group_is_pure_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Checker.ValidateProb
