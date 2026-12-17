/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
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
set_option framecalc.normIdx true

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

private theorem bv64_toNat_infMask :
    ((9218868437227405312 : BitVec 64)).toNat = 9218868437227405312 := rfl

private theorem bv64_and_absMask_toNat (b : BitVec 64) :
    (b &&& (9223372036854775807 : BitVec 64)).toNat = b.toNat % 2 ^ 63 := by
  rw [BitVec.toNat_and, show ((9223372036854775807 : BitVec 64)).toNat = 2 ^ 63 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem false_iff_not_exists {α : Sort _} {P : α → Prop} (h : ∀ a, ¬P a) :
    (false = true ↔ ∃ a, P a) :=
  ⟨(fun hc => nomatch hc), fun ⟨a, ha⟩ => False.elim (h a ha)⟩

private theorem pos_of_ne0 {x : BitVec 64} (h : x ≠ 0#64) : 1 ≤ x.toNat :=
  Nat.pos_of_ne_zero fun hz => h (BitVec.eq_of_toNat_eq hz)

private theorem bv64_add1_eq {i : BitVec 64} (h : i.toNat ≤ 2 ^ 62) :
    (i + 1).toNat = i.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_right h 1) (by decide))]

private theorem step64_nat {i : BitVec 64} {n m : Nat} (hlt : i.toNat < n) (hnm : n ≤ m)
    (hm : m ≤ bwenMaxDim) :
    (i + 1).toNat = i.toNat + 1 ∧ n - (i + 1).toNat < n - i.toNat ∧ (i + 1).toNat ≤ n := by
  have hi1 : (i + 1).toNat = i.toNat + 1 :=
    bv64_add1_eq (Nat.le_trans (Nat.le_of_lt hlt) (Nat.le_trans hnm (Nat.le_trans hm (by decide))))
  exact ⟨hi1, hi1 ▸ Nat.sub_lt_sub_left hlt (Nat.lt_succ_self _), hi1 ▸ hlt⟩

private theorem bv64_align8_mul4 {x : BitVec 64} (hx : x.toNat ≤ bwenMaxDim + 1) :
    ((x * 4 + 7) &&& ~~~(7 : BitVec 64)) = BitVec.ofNat 64 (bwenAlign8 (x.toNat * 4)) := by
  have hx4 : (x * 4).toNat = x.toNat * 4 := by
    rw [BitVec.toNat_mul, show (4 : BitVec 64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 4 hx) (by decide))]
  have hlt7 : (x * 4).toNat + 7 < 2 ^ 64 := by
    rw [hx4]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right 4 hx) 7) (by decide)
  have hltA : bwenAlign8 (x.toNat * 4) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ 8) (hx4 ▸ hlt7)
  apply BitVec.eq_of_toNat_eq
  change ((x * 4 + 7#64) &&& ~~~7#64).toNat = _
  rw [bwenAlign8_bv_eq (x * 4) hlt7, hx4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltA]

private theorem mul_udiv_eq_of_valid {n p : BitVec 64}
    (hn1 : 1 ≤ n.toNat) (hnM : n.toNat ≤ bwenMaxDim) (hpM : p.toNat ≤ bwenMaxDim) :
    n * p / n = p := by
  apply BitVec.eq_of_toNat_eq
  have hlt : n.toNat * p.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul hnM hpM) (by decide)
  rw [BitVec.toNat_udiv, BitVec.toNat_mul, Nat.mod_eq_of_lt hlt]
  exact Nat.mul_div_cancel_left p.toNat hn1

private theorem f64_not_nan_cases (b : BitVec 64)
    (hnn : ¬((9218868437227405312 : BitVec 64).toNat < (b &&& 9223372036854775807).toNat)) :
    f64IsFinite b = true ∨ b = ivPInfBits ∨ b = ivNInfBits := by
  have hexpLt := f64Exp_lt b
  by_cases hfin : f64Exp b < 2047
  · exact Or.inl ((f64IsFinite_iff_exp_lt b).mpr hfin)
  · right
    have he2047 : f64Exp b = 2047 := eq_of_lt_succ_not_lt hexpLt hfin
    have hnotLt : ¬(2047 * 2 ^ 52 < (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat) := hnn
    rw [f64AbsBits_eq_exp_mant, he2047] at hnotLt
    have hm0 : f64Mant b = 0 :=
      Nat.eq_zero_of_not_pos fun hp => hnotLt (Nat.lt_add_of_pos_right hp)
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
  | 0 | 1 | 2 => decide
  | _ + 3 => cases h

private theorem decodeBlockKind_isSome_of_le_two {k : Nat} (hk : k ≤ 2) :
    (decodeBlockKind k).isSome = true := by
  match k with
  | 0 | 1 | 2 => rfl
  | n + 3 =>
    exact absurd hk (Nat.not_le.mpr (Nat.lt_of_lt_of_le (by decide : 2 < 3) (Nat.le_add_left 3 n)))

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
  dsimp only [Func.wp, bwen_prob_bytes_size_body, bwenProbBytesSizeSpec] at hQ ⊢
  sym =>
    fsteps
    · tactic =>
        have h0 : n.toNat = 0 := congrArg BitVec.toNat (show n = 0#64 from by assumption)
        rwa [bwenProbBytesSize_eq_zero_of_bad (Or.inl h0)] at hQ
    · tactic =>
        have h0 : p.toNat = 0 := congrArg BitVec.toNat (show p = 0#64 from by assumption)
        rwa [bwenProbBytesSize_eq_zero_of_bad (Or.inr (Or.inl h0))] at hQ
    · tactic =>
        rwa [bwenProbBytesSize_eq_zero_of_bad (Or.inr (Or.inr (Or.inl (by assumption))))] at hQ
    · tactic =>
        rwa [bwenProbBytesSize_eq_zero_of_bad
          (Or.inr (Or.inr (Or.inr (Or.inl (by assumption)))))] at hQ
    · tactic =>
        rwa [bwenProbBytesSize_eq_zero_of_bad
          (Or.inr (Or.inr (Or.inr (Or.inr (by assumption)))))] at hQ
    · tactic =>
        exact absurd (mul_udiv_eq_of_valid (pos_of_ne0 (by assumption))
          (Nat.not_lt.mp (show ¬((1048576 : BitVec 64).toNat < n.toNat) from by assumption))
          (Nat.not_lt.mp (show ¬((1048576 : BitVec 64).toNat < p.toNat) from by assumption)))
          (by assumption)
    · tactic =>
        have hn1 : 1 ≤ n.toNat := pos_of_ne0 (by assumption)
        have hp1 : 1 ≤ p.toNat := pos_of_ne0 (by assumption)
        have hnM : n.toNat ≤ bwenMaxDim :=
          Nat.not_lt.mp (show ¬((1048576 : BitVec 64).toNat < n.toNat) from by assumption)
        have hpM : p.toNat ≤ bwenMaxDim :=
          Nat.not_lt.mp (show ¬((1048576 : BitVec 64).toNat < p.toNat) from by assumption)
        have hngP : ng.toNat ≤ p.toNat :=
          Nat.not_lt.mp (show ¬(p.toNat < ng.toNat) from by assumption)
        have hngPos : ng.toNat > 0 := (show (0 : BitVec 64).toNat < ng.toNat from by assumption)
        have hsz := bwenProbBytesSize_eq_of_valid hn1 hnM hp1 hpM hngP
        simp only [hngPos, ↓reduceIte] at hsz
        have hngM : ng.toNat ≤ bwenMaxDim := Nat.le_trans hngP hpM
        have h1 : (ng + 1).toNat = ng.toNat + 1 :=
          bv64_add1_eq (Nat.le_trans hngM (by decide))
        have ha1 : (((ng + 1) * 4 + 7) &&& ~~~(7 : BitVec 64)) =
            BitVec.ofNat 64 (bwenAlign8 ((ng.toNat + 1) * 4)) := by
          have h := bv64_align8_mul4 (x := ng + 1) (h1 ▸ Nat.add_le_add_right hngM 1)
          rwa [h1] at h
        have ha2 : ((ng * 4 + 7) &&& ~~~(7 : BitVec 64)) =
            BitVec.ofNat 64 (bwenAlign8 (ng.toNat * 4)) :=
          bv64_align8_mul4 (Nat.le_trans hngM (Nat.le_succ _))
        have heq :
            ((64 : BitVec 64) + n * p * 8 + n * 8 + p * 40 +
              (((ng + 1) * 4 + 7) &&& ~~~7) + ((ng * 4 + 7) &&& ~~~7) + ng * 8) =
            BitVec.ofNat 64 (bwenProbBytesSize n.toNat p.toNat ng.toNat) := by
          rw [ha1, ha2, hsz]; unfold bwenWireHdrBytes
          simp only [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat]; rfl
        rwa [heq]
    · tactic =>
        have hn1 : 1 ≤ n.toNat := pos_of_ne0 (by assumption)
        have hp1 : 1 ≤ p.toNat := pos_of_ne0 (by assumption)
        have hnM : n.toNat ≤ bwenMaxDim :=
          Nat.not_lt.mp (show ¬((1048576 : BitVec 64).toNat < n.toNat) from by assumption)
        have hpM : p.toNat ≤ bwenMaxDim :=
          Nat.not_lt.mp (show ¬((1048576 : BitVec 64).toNat < p.toNat) from by assumption)
        have hngP : ng.toNat ≤ p.toNat :=
          Nat.not_lt.mp (show ¬(p.toNat < ng.toNat) from by assumption)
        have hng0 : ¬(ng.toNat > 0) :=
          (show ¬((0 : BitVec 64).toNat < ng.toNat) from by assumption)
        have hsz := bwenProbBytesSize_eq_of_valid hn1 hnM hp1 hpM hngP
        simp only [hng0, ↓reduceIte] at hsz
        have heq : ((64 : BitVec 64) + n * p * 8 + n * 8 + p * 40) =
            BitVec.ofNat 64 (bwenProbBytesSize n.toNat p.toNat ng.toNat) := by
          rw [hsz]; unfold bwenWireHdrBytes
          simp only [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat]; rfl
        rwa [heq]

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

private theorem mkValidatedProb_ngPos {ps : BwenProbStruct} {pb : ProbBufs}
    (hnPos : 1 ≤ ps.n.toNat) (hnMax : ps.n.toNat ≤ bwenMaxDim)
    (hpPos : 1 ≤ ps.p.toNat) (hpMax : ps.p.toNat ≤ bwenMaxDim)
    (hngPos : 0 < ps.nGroups.toNat) (hngLe : ps.nGroups.toNat ≤ ps.p.toNat)
    (hxNe : ps.pX ≠ 0#64) (hyNe : ps.pY ≠ 0#64)
    (hlpNe : ps.pLamPos ≠ 0#64) (hlnNe : ps.pLamNeg ≠ 0#64)
    (hrhoNe : ps.pRho ≠ 0#64) (hloNe : ps.pLo ≠ 0#64) (hhiNe : ps.pHi ≠ 0#64)
    (hgpNe : ps.pGroupPtr ≠ 0#64) (hgkNe : ps.pGroupKind ≠ 0#64) (hgwNe : ps.pGroupW ≠ 0#64)
    (hxL : pb.xWs.length = ps.n.toNat * ps.p.toNat) (hyL : pb.yWs.length = ps.n.toNat)
    (hlpL : pb.lpWs.length = ps.p.toNat) (hlnL : pb.lnWs.length = ps.p.toNat)
    (hrhoL : pb.rhoWs.length = ps.p.toNat) (hloL : pb.loWs.length = ps.p.toNat)
    (hhiL : pb.hiWs.length = ps.p.toNat)
    (hgpL : pb.gPtrWs.length = ps.nGroups.toNat + 1)
    (hgkL : pb.gKindWs.length = ps.nGroups.toNat) (hgwL : pb.gWws.length = ps.nGroups.toNat)
    (hyAll : ∀ i : Fin ps.n.toNat, f64IsFinite (pb.yWs.getD i.val 0#64) = true)
    (hcolsAll : ∀ j : Fin ps.p.toNat, validateColProp pb ps.n.toNat j.val)
    (hgp0 : (pb.gPtrWs.getD 0 0#32).toNat = 0)
    (hgpLast : (pb.gPtrWs.getD ps.nGroups.toNat 0#32).toNat = ps.p.toNat)
    (hgrps : ∀ k < ps.nGroups.toNat,
      (pb.gPtrWs.getD k 0#32).toNat < (pb.gPtrWs.getD (k + 1) 0#32).toNat ∧
      (pb.gPtrWs.getD (k + 1) 0#32).toNat ≤ ps.p.toNat ∧
      (decodeBlockKind (pb.gKindWs.getD k 0#32).toNat).isSome = true ∧
      f64IsFinite (pb.gWws.getD k 0#64) = true ∧
      0 ≤ f64ValRat (pb.gWws.getD k 0#64)) :
    ∃ P : UnifiedProb, ValidatedProb ps pb P := by
  have hngNe : (ps.nGroups.toNat == 0) = false := beq_false_of_ne (Nat.ne_of_gt hngPos)
  refine ⟨{
    n := ps.n.toNat
    p := ps.p.toNat
    ng := ps.nGroups.toNat
    hn := ⟨hnPos, hnMax⟩
    hp := ⟨hpPos, hpMax⟩
    hng := hngLe
    X := fun i j => f64ValRat (pb.xWs.getD (j.val * ps.n.toNat + i.val) 0#64)
    y := fun i => f64ValRat (pb.yWs.getD i.val 0#64)
    lamPos := fun j => f64ValRat (pb.lpWs.getD j.val 0#64)
    lamNeg := fun j => f64ValRat (pb.lnWs.getD j.val 0#64)
    rho := fun j => f64ValRat (pb.rhoWs.getD j.val 0#64)
    lo := fun j => (decodeLoBound (pb.loWs.getD j.val 0#64)).getD none
    hi := fun j => (decodeHiBound (pb.hiWs.getD j.val 0#64)).getD none
    hlamPos := fun j => (hcolsAll j).2.1
    hlamNeg := fun j => (hcolsAll j).2.2.2.1
    hrho := fun j => (hcolsAll j).2.2.2.2.2.1
    hbox := fun j => by
      obtain ⟨loO, hiO, h1, h2, h3⟩ := (hcolsAll j).2.2.2.2.2.2.1
      rw [h1, h2]; exact h3
    gPtr := fun k => (pb.gPtrWs.getD k.val 0#32).toNat
    gKind := fun g => (decodeBlockKind (pb.gKindWs.getD g.val 0#32).toNat).getD .bwen
    gWeight := fun g => f64ValRat (pb.gWws.getD g.val 0#64)
    hgPtr0 := hgp0
    hgPtrLast := by simp only [hngNe, Bool.false_eq_true, ↓reduceIte]; exact hgpLast
    hgPtrMono := fun g => by
      have hgLt : g.val < ps.nGroups.toNat := by
        have := g.isLt; simp only [hngNe, Bool.false_eq_true, ↓reduceIte] at this; exact this
      exact (hgrps g.val hgLt).1
    hgWeight := fun g => by
      have hgLt : g.val < ps.nGroups.toNat := by
        have := g.isLt; simp only [hngNe, Bool.false_eq_true, ↓reduceIte] at this; exact this
      exact (hgrps g.val hgLt).2.2.2.2
  }, ?_⟩
  refine ⟨rfl, rfl, rfl, hxNe, hyNe, hlpNe, hlnNe, hrhoNe, hloNe, hhiNe,
    fun _ => ⟨hgpNe, hgkNe, hgwNe⟩,
    hxL, hyL, hlpL, hlnL, hrhoL, hloL, hhiL, fun _ => ⟨hgpL, hgkL, hgwL⟩,
    fun i j => ⟨(hcolsAll j).2.2.2.2.2.2.2 i.val i.isLt, rfl⟩,
    fun i => ⟨hyAll i, rfl⟩,
    fun j => by
      obtain ⟨h1, _, h2, _, h3, _, ⟨loO, hiO, hlo, hhi, _⟩, _⟩ := hcolsAll j
      exact ⟨h1, rfl, h2, rfl, h3, rfl,
        by dsimp only; rw [hlo]; rfl, by dsimp only; rw [hhi]; rfl⟩,
    fun _ => ⟨fun _ => rfl, fun g => by
      have hgLt : g.val < ps.nGroups.toNat := by
        have := g.isLt; unfold UnifiedProb.effNg at this
        simp only [hngNe, Bool.false_eq_true, ↓reduceIte] at this; exact this
      have hgg := hgrps g.val hgLt
      cases hdk : decodeBlockKind (pb.gKindWs.getD g.val 0#32).toNat with
      | none => rw [hdk] at hgg; cases hgg.2.2.1
      | some bk => exact ⟨by dsimp only; rw [hdk]; rfl, hgg.2.2.2.1, rfl⟩⟩,
    fun h0 => absurd h0 (Nat.ne_of_gt hngPos)⟩

private theorem mkValidatedProb_ngZero {ps : BwenProbStruct} {pb : ProbBufs}
    (hnPos : 1 ≤ ps.n.toNat) (hnMax : ps.n.toNat ≤ bwenMaxDim)
    (hpPos : 1 ≤ ps.p.toNat) (hpMax : ps.p.toNat ≤ bwenMaxDim)
    (hng0 : ps.nGroups.toNat = 0)
    (hxNe : ps.pX ≠ 0#64) (hyNe : ps.pY ≠ 0#64)
    (hlpNe : ps.pLamPos ≠ 0#64) (hlnNe : ps.pLamNeg ≠ 0#64)
    (hrhoNe : ps.pRho ≠ 0#64) (hloNe : ps.pLo ≠ 0#64) (hhiNe : ps.pHi ≠ 0#64)
    (hxL : pb.xWs.length = ps.n.toNat * ps.p.toNat) (hyL : pb.yWs.length = ps.n.toNat)
    (hlpL : pb.lpWs.length = ps.p.toNat) (hlnL : pb.lnWs.length = ps.p.toNat)
    (hrhoL : pb.rhoWs.length = ps.p.toNat) (hloL : pb.loWs.length = ps.p.toNat)
    (hhiL : pb.hiWs.length = ps.p.toNat)
    (hyAll : ∀ i : Fin ps.n.toNat, f64IsFinite (pb.yWs.getD i.val 0#64) = true)
    (hcolsAll : ∀ j : Fin ps.p.toNat, validateColProp pb ps.n.toNat j.val) :
    ∃ P : UnifiedProb, ValidatedProb ps pb P := by
  refine ⟨{
    n := ps.n.toNat
    p := ps.p.toNat
    ng := 0
    hn := ⟨hnPos, hnMax⟩
    hp := ⟨hpPos, hpMax⟩
    hng := Nat.zero_le _
    X := fun i j => f64ValRat (pb.xWs.getD (j.val * ps.n.toNat + i.val) 0#64)
    y := fun i => f64ValRat (pb.yWs.getD i.val 0#64)
    lamPos := fun j => f64ValRat (pb.lpWs.getD j.val 0#64)
    lamNeg := fun j => f64ValRat (pb.lnWs.getD j.val 0#64)
    rho := fun j => f64ValRat (pb.rhoWs.getD j.val 0#64)
    lo := fun j => (decodeLoBound (pb.loWs.getD j.val 0#64)).getD none
    hi := fun j => (decodeHiBound (pb.hiWs.getD j.val 0#64)).getD none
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
        have hlt := g.isLt; simp only [beq_self_eq_true, ↓reduceIte] at hlt
        exact Nat.lt_one_iff.mp hlt
      simp only [Fin.val_castSucc, Fin.val_succ, hg0, beq_self_eq_true,
        ↓reduceIte, show (0 + 1 == 0) = false from rfl, Bool.false_eq_true]
      exact hpPos
    hgWeight := fun _ => Rat.le_refl
  }, ?_⟩
  refine ⟨rfl, rfl, hng0, hxNe, hyNe, hlpNe, hlnNe, hrhoNe, hloNe, hhiNe,
    fun h => absurd h (Nat.not_lt_zero _),
    hxL, hyL, hlpL, hlnL, hrhoL, hloL, hhiL, fun h => absurd h (Nat.not_lt_zero _),
    fun i j => ⟨(hcolsAll j).2.2.2.2.2.2.2 i.val i.isLt, rfl⟩,
    fun i => ⟨hyAll i, rfl⟩,
    fun j => by
      obtain ⟨h1, _, h2, _, h3, _, ⟨loO, hiO, hlo, hhi, _⟩, _⟩ := hcolsAll j
      exact ⟨h1, rfl, h2, rfl, h3, rfl,
        by dsimp only; rw [hlo]; rfl, by dsimp only; rw [hhi]; rfl⟩,
    fun h => absurd h (Nat.not_lt_zero _),
    fun _ => ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩⟩

private c0_subexpr! validateProbLoop2Sub from bwen_validate_prob_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, body 0, to_jnz 1, jnzF]

private c0_subexpr! validateProbGroupsSub from validateProbLoop2Sub at
  [to_group 1, body 0, to_jnz 1, jnzF]

private theorem val_grp_props {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) (hngPos : 0 < ps.nGroups.toNat) {g : Nat}
    (hgLt : g < ps.nGroups.toNat) :
    (pb.gPtrWs.getD g 0#32).toNat < (pb.gPtrWs.getD (g + 1) 0#32).toNat ∧
    (pb.gPtrWs.getD (g + 1) 0#32).toNat ≤ ps.p.toNat ∧
    (pb.gKindWs.getD g 0#32).toNat ≤ 2 ∧
    f64IsFinite (pb.gWws.getD g 0#64) = true ∧
    0 ≤ f64ValRat (pb.gWws.getD g 0#64) := by
  rcases hVal with ⟨_, hPp, hPng, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hGpos, _⟩
  have hPpos : 0 < P.ng := hPng ▸ hngPos
  have hPne : (P.ng == 0) = false := beq_false_of_ne (Nat.ne_of_gt hPpos)
  have hgEff : g < P.effNg := by
    unfold UnifiedProb.effNg; simp only [hPne, Bool.false_eq_true, ↓reduceIte]; exact hPng ▸ hgLt
  have ⟨hgp, hgk⟩ := hGpos hPpos
  have hg0Eq := hgp (⟨g, hgEff⟩ : Fin P.effNg).castSucc
  have hg1Eq := hgp (⟨g, hgEff⟩ : Fin P.effNg).succ
  dsimp only [Fin.val_castSucc, Fin.val_succ] at hg0Eq hg1Eq
  have ⟨hdk, hgwF, hgwEq⟩ := hgk ⟨g, hgEff⟩
  exact ⟨hg0Eq.symm ▸ hg1Eq.symm ▸ P.hgPtrMono ⟨g, hgEff⟩,
    hPp.symm ▸ hg1Eq.symm ▸ P.g1_le_p ⟨g, hgEff⟩,
    decodeBlockKind_le_two hdk, hgwF, hgwEq ▸ P.hgWeight ⟨g, hgEff⟩⟩

private theorem val_col_props {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) {j : Nat} (hjLt : j < ps.p.toNat) :
    let wLp := pb.lpWs.getD j 0#64; let wLn := pb.lnWs.getD j 0#64
    let wRh := pb.rhoWs.getD j 0#64; let wLo := pb.loWs.getD j 0#64
    let wHi := pb.hiWs.getD j 0#64
    f64IsFinite wLp = true ∧ fcmpLeaf .ge .d wLp 0#64 = true ∧
    f64IsFinite wLn = true ∧ fcmpLeaf .ge .d wLn 0#64 = true ∧
    f64IsFinite wRh = true ∧ fcmpLeaf .ge .d wRh 0#64 = true ∧
    ¬(9218868437227405312 < wLo.toNat % 2 ^ 63) ∧
    ¬(9218868437227405312 < wHi.toNat % 2 ^ 63) ∧
    fcmpLeaf .le .d wLo wHi = true ∧
    fcmpLeaf .eq .d wLo 9218868437227405312 = false ∧
    fcmpLeaf .eq .d wHi 18442240474082181120 = false := by
  have hjP : j < P.p := hVal.2.1 ▸ hjLt
  have hCj := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨j, hjP⟩
  have hch := lo_hi_checks_of_decoded hCj.2.2.2.2.2.2.1 hCj.2.2.2.2.2.2.2 (P.hbox ⟨j, hjP⟩)
  have hch1 := hch.1; rw [bv64_and_absMask_toNat] at hch1
  have hch2 := hch.2.1; rw [bv64_and_absMask_toNat] at hch2
  exact ⟨hCj.1, (fcmpLeaf_ge_zero_iff hCj.1).mpr (hCj.2.1 ▸ P.hlamPos ⟨j, hjP⟩),
    hCj.2.2.1, (fcmpLeaf_ge_zero_iff hCj.2.2.1).mpr (hCj.2.2.2.1 ▸ P.hlamNeg ⟨j, hjP⟩),
    hCj.2.2.2.2.1, (fcmpLeaf_ge_zero_iff hCj.2.2.2.2.1).mpr (hCj.2.2.2.2.2.1 ▸ P.hrho ⟨j, hjP⟩),
    hch1, hch2, hch.2.2.1, hch.2.2.2.1, hch.2.2.2.2⟩

private theorem validate_prob_groups_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hmU : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      (if ps.nGroups = 0#64 then emp
       else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
            array (t := i32) ps.pGroupKind pb.gKindWs ⋆
            array64 ps.pGroupW pb.gWws) ⋆ R) mem)
    (hnPos : 1 ≤ ps.n.toNat) (hnMax : ps.n.toNat ≤ bwenMaxDim)
    (hpPos : 1 ≤ ps.p.toNat) (hpMax : ps.p.toNat ≤ bwenMaxDim)
    (hxNe : ps.pX ≠ 0#64) (hyNe : ps.pY ≠ 0#64)
    (hlpNe : ps.pLamPos ≠ 0#64) (hlnNe : ps.pLamNeg ≠ 0#64)
    (hrhoNe : ps.pRho ≠ 0#64) (hloNe : ps.pLo ≠ 0#64) (hhiNe : ps.pHi ≠ 0#64)
    (hxL : pb.xWs.length = ps.n.toNat * ps.p.toNat) (hyL : pb.yWs.length = ps.n.toNat)
    (hlpL : pb.lpWs.length = ps.p.toNat) (hlnL : pb.lnWs.length = ps.p.toNat)
    (hrhoL : pb.rhoWs.length = ps.p.toNat) (hloL : pb.loWs.length = ps.p.toNat)
    (hhiL : pb.hiWs.length = ps.p.toNat)
    (hgL : 0 < ps.nGroups.toNat → ps.nGroups.toNat ≤ ps.p.toNat →
      pb.gPtrWs.length = ps.nGroups.toNat + 1 ∧
      pb.gKindWs.length = ps.nGroups.toNat ∧ pb.gWws.length = ps.nGroups.toNat)
    (hyAll : ∀ i : Fin ps.n.toNat, f64IsFinite (pb.yWs.getD i.val 0#64) = true)
    (hcolsAll : ∀ j : Fin ps.p.toNat, validateColProp pb ps.n.toNat j.val)
    (hQ : ∀ ok : Bool, (ok = true ↔ ∃ P : UnifiedProb, ValidatedProb ps pb P) → Q (ok, ()) mem) :
    wp Γ Q X (validateProbGroupsSub probPtr ps.p) mem := by
  dsimp only [validateProbGroupsSub]
  sym =>
    fsteps
    · tactic =>
        exact false_iff_not_exists fun P hVal =>
          Nat.not_lt.mpr (hVal.2.1.symm ▸ hVal.2.2.1.symm ▸ P.hng) (by assumption)
    · tactic =>
        refine false_iff_not_exists fun P hVal => ?_
        have hngPos : 0 < ps.nGroups.toNat :=
          (show (0 : BitVec 64).toNat < ps.nGroups.toNat from by assumption)
        exact (hVal.2.2.2.2.2.2.2.2.2.2.1 (hVal.2.2.1 ▸ hngPos)).1 (by assumption)
    · tactic =>
        refine false_iff_not_exists fun P hVal => ?_
        have hngPos : 0 < ps.nGroups.toNat :=
          (show (0 : BitVec 64).toNat < ps.nGroups.toNat from by assumption)
        exact (hVal.2.2.2.2.2.2.2.2.2.2.1 (hVal.2.2.1 ▸ hngPos)).2.1 (by assumption)
    · tactic =>
        refine false_iff_not_exists fun P hVal => ?_
        have hngPos : 0 < ps.nGroups.toNat :=
          (show (0 : BitVec 64).toNat < ps.nGroups.toNat from by assumption)
        exact (hVal.2.2.2.2.2.2.2.2.2.2.1 (hVal.2.2.1 ▸ hngPos)).2.2 (by assumption)
    · ftactic =>
        have hngPos : 0 < ps.nGroups.toNat :=
          (show (0 : BitVec 64).toNat < ps.nGroups.toNat from by assumption)
        have hngLe : ps.nGroups.toNat ≤ ps.p.toNat := Nat.not_lt.mp (by assumption)
        have hngNe0 : ps.nGroups ≠ 0#64 := fun h => Nat.ne_of_gt hngPos (congrArg BitVec.toNat h)
        simp only [hngNe0, ↓reduceIte] at hmU
        obtain ⟨hgpL, hgkL, hgwL⟩ := hgL hngPos hngLe
        have h0Gp : 0 < pb.gPtrWs.length := hgpL ▸ Nat.succ_pos _
        have hLastGp : ps.nGroups.toNat < pb.gPtrWs.length := hgpL ▸ Nat.lt_succ_self _
        sym =>
          fsteps
          · tactic =>
              refine false_iff_not_exists fun P hVal => ?_
              have hgp := (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                (hVal.2.2.1 ▸ hngPos)).1 ⟨0, Nat.zero_lt_succ _⟩
              have hne : BitVec.zeroExtend 64 (pb.gPtrWs[0]'h0Gp) ≠ 0#64 := by assumption
              exact hne (BitVec.eq_of_toNat_eq (by
                rw [getElem_eq_getD pb.gPtrWs 0#32 h0Gp rfl, setWidth64_toNat_32, hgp, P.hgPtr0]
                rfl))
          · ftactic =>
              refine wp_loop_inv_same (ts := [i64])
                (fun (g, ()) => validateGrpInv pb ps.p.toNat ps.nGroups.toNat g)
                (fun (g, ()) => ps.nGroups.toNat - g.toNat)
                (fun Jg hJg => by
                  sym => fsteps; tactic => exact ⟨Nat.zero_le _, fun _ hk => nomatch hk⟩)
                (fun Jg (g, ()) hinvG ihG => ?_)
              rcases hinvG with ⟨hgLe, hgrps⟩
              sym =>
                fsteps
                · tactic =>
                    refine false_iff_not_exists fun P hVal => ?_
                    have hgLt : g.toNat < ps.nGroups.toNat := by assumption
                    have hg1Lt : g.toNat + 1 < pb.gPtrWs.length := hgpL ▸ Nat.succ_lt_succ hgLt
                    have hgt : ps.p.toNat <
                        (BitVec.setWidth 64 (pb.gPtrWs[g.toNat + 1]'hg1Lt)).toNat := by
                      first
                      | assumption
                      | (rw [setWidth64_toNat_32]; exact by assumption)
                    rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 hg1Lt rfl] at hgt
                    exact Nat.not_le.mpr hgt (val_grp_props hVal hngPos hgLt).2.1
                · tactic =>
                    refine false_iff_not_exists fun P hVal => ?_
                    have hgLt : g.toNat < ps.nGroups.toNat := by assumption
                    have hgkLt : g.toNat < pb.gKindWs.length := hgkL ▸ hgLt
                    have hgt : (2 : BitVec 32).toNat < (pb.gKindWs[g.toNat]'hgkLt).toNat :=
                      by assumption
                    rw [getElem_eq_getD pb.gKindWs 0#32 hgkLt rfl] at hgt
                    exact Nat.not_le.mpr hgt (val_grp_props hVal hngPos hgLt).2.2.1
                · tactic => exact (step64_nat (by assumption) hngLe hpMax).2.1
                · tactic =>
                    have hgLt : g.toNat < ps.nGroups.toNat := by assumption
                    obtain ⟨hg1, _, hg1Le⟩ := step64_nat hgLt hngLe hpMax
                    refine ⟨hg1Le, fun k hk => ?_⟩
                    rw [hg1] at hk
                    by_cases hkg : k < g.toNat
                    · exact hgrps k hkg
                    · obtain rfl := eq_of_lt_succ_not_lt hk hkg
                      have hg0Lt : g.toNat < pb.gPtrWs.length := hgpL ▸ Nat.lt_succ_of_lt hgLt
                      have hg1Lt : g.toNat + 1 < pb.gPtrWs.length := hgpL ▸ Nat.succ_lt_succ hgLt
                      have hgkLt : g.toNat < pb.gKindWs.length := hgkL ▸ hgLt
                      have hgwLt : g.toNat < pb.gWws.length := hgwL ▸ hgLt
                      have gg0 := getElem_eq_getD pb.gPtrWs 0#32 hg0Lt rfl
                      have gg1 := getElem_eq_getD pb.gPtrWs 0#32 hg1Lt rfl
                      have ggk := getElem_eq_getD pb.gKindWs 0#32 hgkLt rfl
                      have ggw := getElem_eq_getD pb.gWws 0#64 hgwLt rfl
                      have hgwF : f64IsFinite (pb.gWws.getD g.toNat 0#64) = true :=
                        ggw ▸ (f64IsFinite_iff_expMask _).mpr (by assumption)
                      have hgwNN : 0 ≤ f64ValRat (pb.gWws.getD g.toNat 0#64) :=
                        (fcmpLeaf_ge_zero_iff hgwF).mp (ggw ▸ by assumption)
                      have hltPtr : (pb.gPtrWs[g.toNat]'hg0Lt).toNat <
                          (pb.gPtrWs[g.toNat + 1]'hg1Lt).toNat := by
                        first
                        | assumption
                        | (have h : (BitVec.setWidth 64 (pb.gPtrWs[g.toNat]'hg0Lt)).toNat <
                              (BitVec.setWidth 64 (pb.gPtrWs[g.toNat + 1]'hg1Lt)).toNat :=
                            by assumption
                           rwa [setWidth64_toNat_32, setWidth64_toNat_32] at h)
                      have hlePtr : (pb.gPtrWs[g.toNat + 1]'hg1Lt).toNat ≤ ps.p.toNat := by
                        first
                        | assumption
                        | exact Nat.not_lt.mp (by assumption)
                        | (have h : (BitVec.setWidth 64 (pb.gPtrWs[g.toNat + 1]'hg1Lt)).toNat ≤
                              ps.p.toNat := by
                            first | assumption | exact Nat.not_lt.mp (by assumption)
                           rwa [setWidth64_toNat_32] at h)
                      have hleKd : (pb.gKindWs[g.toNat]'hgkLt).toNat ≤ 2 := by
                        first | assumption | exact Nat.not_lt.mp (by assumption)
                      exact ⟨gg0 ▸ gg1 ▸ hltPtr, gg1 ▸ hlePtr,
                        decodeBlockKind_isSome_of_le_two (ggk ▸ hleKd), hgwF, hgwNN⟩
                · tactic =>
                    refine false_iff_not_exists fun P hVal => ?_
                    have hgLt : g.toNat < ps.nGroups.toNat := by assumption
                    have hgwLt : g.toNat < pb.gWws.length := hgwL ▸ hgLt
                    have ⟨_, _, _, hgwF, hgwNN⟩ := val_grp_props hVal hngPos hgLt
                    have hf : fcmpLeaf .ge .d (pb.gWws.getD g.toNat 0#64) 0#64 = false :=
                      getElem_eq_getD pb.gWws 0#64 hgwLt rfl ▸ by assumption
                    exact Bool.false_ne_true (hf.symm.trans ((fcmpLeaf_ge_zero_iff hgwF).mpr hgwNN))
                · tactic =>
                    refine false_iff_not_exists fun P hVal => ?_
                    have hgLt : g.toNat < ps.nGroups.toNat := by assumption
                    have hgwLt : g.toNat < pb.gWws.length := hgwL ▸ hgLt
                    exact ((f64IsFinite_iff_expMask _).mp (val_grp_props hVal hngPos hgLt).2.2.2.1)
                      (getElem_eq_getD pb.gWws 0#64 hgwLt rfl ▸ by assumption)
                · tactic =>
                    refine false_iff_not_exists fun P hVal => ?_
                    have hgLt : g.toNat < ps.nGroups.toNat := by assumption
                    have hg0Lt : g.toNat < pb.gPtrWs.length := hgpL ▸ Nat.lt_succ_of_lt hgLt
                    have hg1Lt : g.toNat + 1 < pb.gPtrWs.length := hgpL ▸ Nat.succ_lt_succ hgLt
                    have hnot : ¬((pb.gPtrWs[g.toNat]'hg0Lt).toNat <
                        (pb.gPtrWs[g.toNat + 1]'hg1Lt).toNat) := by
                      first
                      | assumption
                      | exact Nat.not_lt.mpr (by assumption)
                      | (have h : ¬((BitVec.setWidth 64 (pb.gPtrWs[g.toNat]'hg0Lt)).toNat <
                            (BitVec.setWidth 64 (pb.gPtrWs[g.toNat + 1]'hg1Lt)).toNat) := by
                          first | assumption | exact Nat.not_lt.mpr (by assumption)
                         rwa [setWidth64_toNat_32, setWidth64_toNat_32] at h)
                    rw [getElem_eq_getD pb.gPtrWs 0#32 hg0Lt rfl,
                      getElem_eq_getD pb.gPtrWs 0#32 hg1Lt rfl] at hnot
                    exact hnot (val_grp_props hVal hngPos hgLt).1
                · tactic =>
                    refine false_iff_not_exists fun P hVal => ?_
                    rcases hVal with ⟨_, hPp, hPng, _, _, _, _, _, _, _, _,
                      _, _, _, _, _, _, _, _, _, _, _, hGpos, _⟩
                    have hPpos : 0 < P.ng := hPng ▸ hngPos
                    have hPne : (P.ng == 0) = false := beq_false_of_ne (Nat.ne_of_gt hPpos)
                    have hgp := (hGpos hPpos).1
                    have hEq := hgp ⟨P.effNg, Nat.lt_succ_self _⟩
                    have hEffEq : P.effNg = ps.nGroups.toNat := by
                      unfold UnifiedProb.effNg; simp only [hPne, Bool.false_eq_true, ↓reduceIte]
                      exact hPng.symm
                    dsimp only at hEq
                    have hfin : (⟨P.effNg, Nat.lt_succ_self _⟩ :
                        Fin ((if P.ng == 0 then 1 else P.ng) + 1)) =
                        ⟨if P.ng == 0 then 1 else P.ng, Nat.lt_succ_self _⟩ := rfl
                    rw [hfin, P.hgPtrLast, ← hPp, hEffEq] at hEq
                    have hne : BitVec.zeroExtend 64 (pb.gPtrWs[ps.nGroups.toNat]'hLastGp) ≠ ps.p :=
                      by assumption
                    exact hne (BitVec.eq_of_toNat_eq (by
                      rw [getElem_eq_getD pb.gPtrWs 0#32 hLastGp rfl, setWidth64_toNat_32, hEq]))
                · tactic =>
                    refine ⟨fun _ => ?_, fun _ => rfl⟩
                    have h0 : BitVec.zeroExtend 64 (pb.gPtrWs[0]'h0Gp) = 0#64 := by assumption
                    have hgp0 : (pb.gPtrWs.getD 0 0#32).toNat = 0 := by
                      have h0n := congrArg BitVec.toNat h0
                      rwa [getElem_eq_getD pb.gPtrWs 0#32 h0Gp rfl, setWidth64_toNat_32] at h0n
                    have hl : BitVec.zeroExtend 64 (pb.gPtrWs[ps.nGroups.toNat]'hLastGp) = ps.p :=
                      by assumption
                    have hgpLast : (pb.gPtrWs.getD ps.nGroups.toNat 0#32).toNat = ps.p.toNat := by
                      have hln := congrArg BitVec.toNat hl
                      rwa [getElem_eq_getD pb.gPtrWs 0#32 hLastGp rfl, setWidth64_toNat_32] at hln
                    have hgEq : g.toNat = ps.nGroups.toNat :=
                      Nat.le_antisymm hgLe (by
                        first | assumption | exact Nat.not_lt.mp (by assumption))
                    have hpp0 : ps.pGroupPtr ≠ 0#64 := by assumption
                    have hpk0 : ps.pGroupKind ≠ 0#64 := by assumption
                    have hpw0 : ps.pGroupW ≠ 0#64 := by assumption
                    exact mkValidatedProb_ngPos hnPos hnMax hpPos hpMax hngPos hngLe
                      hxNe hyNe hlpNe hlnNe hrhoNe hloNe hhiNe
                      hpp0 hpk0 hpw0
                      hxL hyL hlpL hlnL hrhoL hloL hhiL hgpL hgkL hgwL
                      hyAll hcolsAll hgp0 hgpLast (fun k hk => hgrps k (hgEq.symm ▸ hk))
    · tactic =>
        refine ⟨fun _ => ?_, fun _ => rfl⟩
        have hng0 : ps.nGroups.toNat = 0 :=
          Nat.eq_zero_of_not_pos (show ¬((0 : BitVec 64).toNat < ps.nGroups.toNat) from
            by assumption)
        exact mkValidatedProb_ngZero hnPos hnMax hpPos hpMax hng0
          hxNe hyNe hlpNe hlnNe hrhoNe hloNe hhiNe
          hxL hyL hlpL hlnL hrhoL hloL hhiL hyAll hcolsAll

private theorem validate_prob_loop2_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hmU : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      (if ps.nGroups = 0#64 then emp
       else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
            array (t := i32) ps.pGroupKind pb.gKindWs ⋆
            array64 ps.pGroupW pb.gWws) ⋆ R) mem)
    (hnPos : 1 ≤ ps.n.toNat) (hnMax : ps.n.toNat ≤ bwenMaxDim)
    (hpPos : 1 ≤ ps.p.toNat) (hpMax : ps.p.toNat ≤ bwenMaxDim)
    (hxNe : ps.pX ≠ 0#64) (hyNe : ps.pY ≠ 0#64)
    (hlpNe : ps.pLamPos ≠ 0#64) (hlnNe : ps.pLamNeg ≠ 0#64)
    (hrhoNe : ps.pRho ≠ 0#64) (hloNe : ps.pLo ≠ 0#64) (hhiNe : ps.pHi ≠ 0#64)
    (hxL : pb.xWs.length = ps.n.toNat * ps.p.toNat) (hyL : pb.yWs.length = ps.n.toNat)
    (hlpL : pb.lpWs.length = ps.p.toNat) (hlnL : pb.lnWs.length = ps.p.toNat)
    (hrhoL : pb.rhoWs.length = ps.p.toNat) (hloL : pb.loWs.length = ps.p.toNat)
    (hhiL : pb.hiWs.length = ps.p.toNat)
    (hgL : 0 < ps.nGroups.toNat → ps.nGroups.toNat ≤ ps.p.toNat →
      pb.gPtrWs.length = ps.nGroups.toNat + 1 ∧
      pb.gKindWs.length = ps.nGroups.toNat ∧ pb.gWws.length = ps.nGroups.toNat)
    (hyAll : ∀ i : Fin ps.n.toNat, f64IsFinite (pb.yWs.getD i.val 0#64) = true)
    (hQ : ∀ ok : Bool, (ok = true ↔ ∃ P : UnifiedProb, ValidatedProb ps pb P) → Q (ok, ()) mem) :
    wp Γ Q X (validateProbLoop2Sub probPtr ps.n ps.p) mem := by
  dsimp only [validateProbLoop2Sub]
  refine wp_loop_inv_same (ts := [i64])
    (fun (j, ()) => validateColInv pb ps.n.toNat ps.p.toNat j)
    (fun (j, ()) => ps.p.toNat - j.toNat)
    (fun Jp hJp => by sym => fsteps; tactic => exact ⟨Nat.zero_le _, fun _ hk => nomatch hk⟩)
    (fun Jp (j, ()) hinvP ihP => ?_)
  rcases hinvP with ⟨hjLe, hcols⟩
  sym =>
    fstep
    fstep
    · fsteps
      · tactic =>
          refine false_iff_not_exists fun P hVal => ?_
          have hjLt : j.toNat < ps.p.toNat := by assumption
          have glo := getElem_eq_getD pb.loWs 0#64 (hloL ▸ hjLt) rfl
          exact (val_col_props hVal hjLt).2.2.2.2.2.2.1 (glo ▸ by assumption)
      · tactic =>
          refine false_iff_not_exists fun P hVal => ?_
          have hjLt : j.toNat < ps.p.toNat := by assumption
          have ghi := getElem_eq_getD pb.hiWs 0#64 (hhiL ▸ hjLt) rfl
          exact (val_col_props hVal hjLt).2.2.2.2.2.2.2.1 (ghi ▸ by assumption)
      · tactic =>
          refine false_iff_not_exists fun P hVal => ?_
          have hjLt : j.toNat < ps.p.toNat := by assumption
          have glo := getElem_eq_getD pb.loWs 0#64 (hloL ▸ hjLt) rfl
          exact Bool.false_ne_true
            ((val_col_props hVal hjLt).2.2.2.2.2.2.2.2.2.1.symm.trans (glo ▸ by assumption))
      · tactic =>
          refine false_iff_not_exists fun P hVal => ?_
          have hjLt : j.toNat < ps.p.toNat := by assumption
          have ghi := getElem_eq_getD pb.hiWs 0#64 (hhiL ▸ hjLt) rfl
          exact Bool.false_ne_true
            ((val_col_props hVal hjLt).2.2.2.2.2.2.2.2.2.2.symm.trans (ghi ▸ by assumption))
      · ftactic =>
          have hjLt : j.toNat < ps.p.toNat := by assumption
          have hjn : j.toNat * ps.n.toNat + ps.n.toNat ≤ pb.xWs.length := by
            rw [hxL, Nat.mul_comm j.toNat, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hjLt
          have hjnLe : j.toNat * ps.n.toNat ≤ pb.xWs.length := le_of_add_le_left hjn
          have hnLeDrop : ps.n.toNat ≤ (pb.xWs.drop (j.toNat * ps.n.toNat)).length := by
            rw [List.length_drop]; exact Nat.le_sub_of_add_le' hjn
          have hXcol : ∃ Rx,
              (array64 (ps.pX + j * ps.n * 8)
                ((pb.xWs.drop (j.toNat * ps.n.toNat)).take ps.n.toNat) ⋆ Rx) mem := by
            have hsplit1 := array64_split_at ps.pX pb.xWs (j.toNat * ps.n.toNat) hjnLe
            have hsplit2 := array64_split_at
              (ps.pX + BitVec.ofNat 64 (8 * (j.toNat * ps.n.toNat)))
              (pb.xWs.drop (j.toNat * ps.n.toNat)) ps.n.toNat hnLeDrop
            have haddr : ps.pX + BitVec.ofNat 64 (8 * (j.toNat * ps.n.toNat)) =
                ps.pX + j * ps.n * 8 := by
              congr 1; rw [Nat.mul_comm 8]
              simp only [BitVec.ofNat_mul, BitVec.ofNat_toNat]; rfl
            rw [haddr] at hsplit1 hsplit2
            rw [hsplit1, hsplit2] at hmU
            exact ⟨_, sep_cast hmU (by fperm)⟩
          obtain ⟨Rx, hRx⟩ := hXcol
          have hcolLen :
              ((pb.xWs.drop (j.toNat * ps.n.toNat)).take ps.n.toNat).length = ps.n.toNat :=
            List.length_take_of_le hnLeDrop
          clear hmU
          generalize hxj : ps.pX + j * ps.n * 8 = xj at hRx ⊢
          clear hxj
          refine wp_loop_inv_same (ts := [i64])
            (fun (k, ()) => validateXColInv pb ps.n.toNat j.toNat k)
            (fun (k, ()) => ps.n.toNat - k.toNat)
            (fun Jx hJx => by
              sym => fsteps; tactic => exact ⟨Nat.zero_le _, fun _ hr => nomatch hr⟩)
            (fun Jx (k, ()) hinvX ihX => ?_)
          rcases hinvX with ⟨hkLe, hxFin⟩
          sym =>
            fsteps
            · tactic => exact (step64_nat (by assumption) (Nat.le_refl _) hnMax).2.1
            · tactic =>
                have hkLt : k.toNat < ps.n.toNat := by assumption
                obtain ⟨hk1, _, hk1Le⟩ := step64_nat hkLt (Nat.le_refl _) hnMax
                refine ⟨hk1Le, fun r hr => ?_⟩
                rw [hk1] at hr
                by_cases hrk : r < k.toNat
                · exact hxFin r hrk
                · obtain rfl := eq_of_lt_succ_not_lt hr hrk
                  have hkCol : k.toNat <
                      ((pb.xWs.drop (j.toNat * ps.n.toNat)).take ps.n.toNat).length := by
                    rw [hcolLen]; exact hkLt
                  have hjkLt : j.toNat * ps.n.toNat + k.toNat < pb.xWs.length :=
                    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hkLt _) hjn
                  have hge : ((pb.xWs.drop (j.toNat * ps.n.toNat)).take ps.n.toNat)[k.toNat]'hkCol =
                      pb.xWs.getD (j.toNat * ps.n.toNat + k.toNat) 0#64 := by
                    rw [List.getElem_take, List.getElem_drop,
                      getElem_eq_getD pb.xWs 0#64 hjkLt rfl]
                  rw [← hge]; exact (f64IsFinite_iff_expMask _).mpr (by assumption)
            · tactic =>
                refine false_iff_not_exists fun P hVal => ?_
                have hkLt : k.toNat < ps.n.toNat := by assumption
                have hkCol : k.toNat <
                    ((pb.xWs.drop (j.toNat * ps.n.toNat)).take ps.n.toNat).length := by
                  rw [hcolLen]; exact hkLt
                have hjkLt : j.toNat * ps.n.toNat + k.toNat < pb.xWs.length :=
                  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hkLt _) hjn
                have hge : ((pb.xWs.drop (j.toNat * ps.n.toNat)).take ps.n.toNat)[k.toNat]'hkCol =
                    pb.xWs.getD (j.toNat * ps.n.toNat + k.toNat) 0#64 := by
                  rw [List.getElem_take, List.getElem_drop, getElem_eq_getD pb.xWs 0#64 hjkLt rfl]
                have hfx := (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  ⟨k.toNat, hVal.1 ▸ hkLt⟩ ⟨j.toNat, hVal.2.1 ▸ hjLt⟩).1
                dsimp only at hfx; rw [← hVal.1] at hfx
                exact ((f64IsFinite_iff_expMask _).mp hfx) (hge ▸ by assumption)
            · tactic => exact (step64_nat hjLt (Nat.le_refl _) hpMax).2.1
            · tactic =>
                obtain ⟨hj1, _, hj1Le⟩ := step64_nat hjLt (Nat.le_refl _) hpMax
                refine ⟨hj1Le, fun c hc => ?_⟩
                rw [hj1] at hc
                by_cases hcj : c < j.toNat
                · exact hcols c hcj
                · obtain rfl := eq_of_lt_succ_not_lt hc hcj
                  have glp := getElem_eq_getD pb.lpWs 0#64 (hlpL ▸ hjLt) rfl
                  have gln := getElem_eq_getD pb.lnWs 0#64 (hlnL ▸ hjLt) rfl
                  have grh := getElem_eq_getD pb.rhoWs 0#64 (hrhoL ▸ hjLt) rfl
                  have glo := getElem_eq_getD pb.loWs 0#64 (hloL ▸ hjLt) rfl
                  have ghi := getElem_eq_getD pb.hiWs 0#64 (hhiL ▸ hjLt) rfl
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
                    (lj := pb.loWs.getD j.toNat 0#64) (hj := pb.hiWs.getD j.toNat 0#64)
                    (by
                      rw [← glo, bv64_and_absMask_toNat, bv64_toNat_infMask]
                      first | assumption | exact Nat.not_lt.mpr (by assumption))
                    (by
                      rw [← ghi, bv64_and_absMask_toNat, bv64_toNat_infMask]
                      first | assumption | exact Nat.not_lt.mpr (by assumption))
                    (glo ▸ ghi ▸ by assumption) (glo ▸ by assumption) (ghi ▸ by assumption)
                  have hkEq : k.toNat = ps.n.toNat :=
                    Nat.le_antisymm hkLe (by
                      first | assumption | exact Nat.not_lt.mp (by assumption))
                  exact ⟨hlpF, hlpNN, hlnF, hlnNN, hrhF, hrhNN, hbd,
                    fun r hr => hxFin r (hkEq.symm ▸ hr)⟩
      · tactic =>
          refine false_iff_not_exists fun P hVal => ?_
          have hjLt : j.toNat < ps.p.toNat := by assumption
          have glo := getElem_eq_getD pb.loWs 0#64 (hloL ▸ hjLt) rfl
          have ghi := getElem_eq_getD pb.hiWs 0#64 (hhiL ▸ hjLt) rfl
          have hf : fcmpLeaf .le .d (pb.loWs.getD j.toNat 0#64)
              (pb.hiWs.getD j.toNat 0#64) = false := glo ▸ ghi ▸ by assumption
          exact Bool.false_ne_true (hf.symm.trans (val_col_props hVal hjLt).2.2.2.2.2.2.2.2.1)
      · tactic =>
          refine false_iff_not_exists fun P hVal => ?_
          have hjLt : j.toNat < ps.p.toNat := by assumption
          have grh := getElem_eq_getD pb.rhoWs 0#64 (hrhoL ▸ hjLt) rfl
          have hf : fcmpLeaf .ge .d (pb.rhoWs.getD j.toNat 0#64) 0#64 = false := grh ▸ by assumption
          exact Bool.false_ne_true (hf.symm.trans (val_col_props hVal hjLt).2.2.2.2.2.1)
      · tactic =>
          refine false_iff_not_exists fun P hVal => ?_
          have hjLt : j.toNat < ps.p.toNat := by assumption
          have grh := getElem_eq_getD pb.rhoWs 0#64 (hrhoL ▸ hjLt) rfl
          exact ((f64IsFinite_iff_expMask _).mp (val_col_props hVal hjLt).2.2.2.2.1)
            (grh ▸ by assumption)
      · tactic =>
          refine false_iff_not_exists fun P hVal => ?_
          have hjLt : j.toNat < ps.p.toNat := by assumption
          have gln := getElem_eq_getD pb.lnWs 0#64 (hlnL ▸ hjLt) rfl
          have hf : fcmpLeaf .ge .d (pb.lnWs.getD j.toNat 0#64) 0#64 = false := gln ▸ by assumption
          exact Bool.false_ne_true (hf.symm.trans (val_col_props hVal hjLt).2.2.2.1)
      · tactic =>
          refine false_iff_not_exists fun P hVal => ?_
          have hjLt : j.toNat < ps.p.toNat := by assumption
          have gln := getElem_eq_getD pb.lnWs 0#64 (hlnL ▸ hjLt) rfl
          exact ((f64IsFinite_iff_expMask _).mp (val_col_props hVal hjLt).2.2.1)
            (gln ▸ by assumption)
      · tactic =>
          refine false_iff_not_exists fun P hVal => ?_
          have hjLt : j.toNat < ps.p.toNat := by assumption
          have glp := getElem_eq_getD pb.lpWs 0#64 (hlpL ▸ hjLt) rfl
          have hf : fcmpLeaf .ge .d (pb.lpWs.getD j.toNat 0#64) 0#64 = false := glp ▸ by assumption
          exact Bool.false_ne_true (hf.symm.trans (val_col_props hVal hjLt).2.1)
      · tactic =>
          refine false_iff_not_exists fun P hVal => ?_
          have hjLt : j.toNat < ps.p.toNat := by assumption
          have glp := getElem_eq_getD pb.lpWs 0#64 (hlpL ▸ hjLt) rfl
          exact ((f64IsFinite_iff_expMask _).mp (val_col_props hVal hjLt).1) (glp ▸ by assumption)
    · ftactic =>
        have hjEq : j.toNat = ps.p.toNat :=
          Nat.le_antisymm hjLe (by first | assumption | exact Nat.not_lt.mp (by assumption))
        have hcolsAll : ∀ c : Fin ps.p.toNat, validateColProp pb ps.n.toNat c.val :=
          fun c => hcols c.val (hjEq.symm ▸ c.isLt)
        fsplit_wp (validate_prob_groups_wp hmU hnPos hnMax hpPos hpMax
          hxNe hyNe hlpNe hlnNe hrhoNe hloNe hhiNe
          hxL hyL hlpL hlnL hrhoL hloL hhiL hgL hyAll hcolsAll hQ)

/-- `bwen_validate_prob` satisfies `bwenValidateProbSpec` with BOTH soundness and completeness:
`ok = true ↔ ∃ P : UnifiedProb, ValidatedProb ps pb P`. -/
public theorem bwen_validate_prob_wp (Γ : Env) :
    ∀ xs m Q X, bwenValidateProbSpec xs m Q X →
      Func.wp Γ bwen_validate_prob_body xs m Q X := by
  rintro ⟨probPtr, ⟨⟩⟩ mem Q X ⟨hNull, hNonNull⟩
  dsimp only [Func.wp, bwen_validate_prob_body]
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
      · tactic =>
          refine hQ false (false_iff_not_exists fun P hVal => ?_)
          have h0 : ps.n.toNat = 0 := congrArg BitVec.toNat (show ps.n = 0#64 from by assumption)
          exact Nat.not_le_of_gt P.hn.1 (hVal.1 ▸ Nat.le_of_eq h0)
      · tactic =>
          refine hQ false (false_iff_not_exists fun P hVal => ?_)
          have h0 : ps.p.toNat = 0 := congrArg BitVec.toNat (show ps.p = 0#64 from by assumption)
          exact Nat.not_le_of_gt P.hp.1 (hVal.2.1 ▸ Nat.le_of_eq h0)
      · tactic =>
          exact hQ false (false_iff_not_exists fun P hVal =>
            Nat.not_lt.mpr (hVal.1.symm ▸ P.hn.2)
              (show (1048576 : BitVec 64).toNat < ps.n.toNat from by assumption))
      · tactic =>
          exact hQ false (false_iff_not_exists fun P hVal =>
            Nat.not_lt.mpr (hVal.2.1.symm ▸ P.hp.2)
              (show (1048576 : BitVec 64).toNat < ps.p.toNat from by assumption))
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
      · ftactic =>
          have hnPos : 1 ≤ ps.n.toNat := pos_of_ne0 (by assumption)
          have hpPos : 1 ≤ ps.p.toNat := pos_of_ne0 (by assumption)
          have hnMax : ps.n.toNat ≤ bwenMaxDim :=
            Nat.not_lt.mp (show ¬((1048576 : BitVec 64).toNat < ps.n.toNat) from by assumption)
          have hpMax : ps.p.toNat ≤ bwenMaxDim :=
            Nat.not_lt.mp (show ¬((1048576 : BitVec 64).toNat < ps.p.toNat) from by assumption)
          obtain ⟨hxL, hyL, hlpL, hlnL, hrhoL, hloL, hhiL, hgL⟩ := hLens hnMax hpMax
          refine wp_loop_inv_same (ts := [i64])
            (fun (i, ()) => validateYInv pb ps.n.toNat i)
            (fun (i, ()) => ps.n.toNat - i.toNat)
            (fun Jy hJy => by
              sym => fsteps; tactic => exact ⟨Nat.zero_le _, fun _ hk => nomatch hk⟩)
            (fun Jy (i, ()) hinvY ihY => ?_)
          rcases hinvY with ⟨hiLe, hyFin⟩
          sym =>
            fsteps
            · tactic => exact (step64_nat (by assumption) (Nat.le_refl _) hnMax).2.1
            · tactic =>
                have hiLt : i.toNat < ps.n.toNat := by assumption
                obtain ⟨hi1, _, hi1Le⟩ := step64_nat hiLt (Nat.le_refl _) hnMax
                refine ⟨hi1Le, fun k hk => ?_⟩
                rw [hi1] at hk
                by_cases hki : k < i.toNat
                · exact hyFin k hki
                · obtain rfl := eq_of_lt_succ_not_lt hk hki
                  rw [← getElem_eq_getD pb.yWs 0#64 (hyL ▸ hiLt) rfl]
                  exact (f64IsFinite_iff_expMask _).mpr (by assumption)
            · tactic =>
                refine hQ false (false_iff_not_exists fun P hVal => ?_)
                have hiLt : i.toNat < ps.n.toNat := by assumption
                have hfy := (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  ⟨i.toNat, hVal.1 ▸ hiLt⟩).1
                exact ((f64IsFinite_iff_expMask _).mp hfy)
                  (getElem_eq_getD pb.yWs 0#64 (hyL ▸ hiLt) rfl ▸ by assumption)
            · ftactic =>
                have hiEq : i.toNat = ps.n.toNat :=
                  Nat.le_antisymm hiLe (by first | assumption | exact Nat.not_lt.mp (by assumption))
                have hyAll : ∀ c : Fin ps.n.toNat, f64IsFinite (pb.yWs.getD c.val 0#64) = true :=
                  fun c => hyFin c.val (hiEq.symm ▸ c.isLt)
                have hxNe : ps.pX ≠ 0#64 := by assumption
                have hyNe : ps.pY ≠ 0#64 := by assumption
                have hlpNe : ps.pLamPos ≠ 0#64 := by assumption
                have hlnNe : ps.pLamNeg ≠ 0#64 := by assumption
                have hrhoNe : ps.pRho ≠ 0#64 := by assumption
                have hloNe : ps.pLo ≠ 0#64 := by assumption
                have hhiNe : ps.pHi ≠ 0#64 := by assumption
                fsplit_wp (validate_prob_loop2_wp hmU hnPos hnMax hpPos hpMax
                  hxNe hyNe hlpNe hlnNe hrhoNe hloNe hhiNe
                  hxL hyL hlpL hlnL hrhoL hloL hhiL hgL hyAll hQ)

/-! ## 4. `bwen_group_is_pure_wp` -/

/-- `bwen_group_is_pure` satisfies `bwenGroupIsPureSpec`. -/
public theorem bwen_group_is_pure_wp (Γ : Env) :
    ∀ xs m Q X, bwenGroupIsPureSpec xs m Q X →
      Func.wp Γ bwen_group_is_pure_body xs m Q X := by
  rintro ⟨probPtr, g0, g1, ⟨⟩⟩ mem Q X ⟨ps, pb, P, R, hm, hVal, hg01, hg1p, hQ⟩
  dsimp only [Func.wp, bwen_group_is_pure_body]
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
        (fun J hJ => by
          sym => fsteps; tactic =>
            exact ⟨Nat.le_refl _, hg01, fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩)
        (fun J (j, ()) hinv ih => ?_)
      rcases hinv with ⟨hge, hle, hpure⟩
      sym =>
        fsteps
        · tactic => intro h; cases h
        · tactic => intro h; cases h
        · tactic => intro h; cases h
        · tactic => exact (step64_nat (by assumption) hg1p hpMax).2.1
        · tactic =>
            have hjLt : j.toNat < g1.toNat := by assumption
            have hjP : j.toNat < P.p := Nat.lt_of_lt_of_le hjLt hg1p
            obtain ⟨hj1, _, hj1Le⟩ := step64_nat hjLt hg1p hpMax
            refine ⟨hj1 ▸ Nat.le_trans hge (Nat.le_succ _), hj1Le, fun k hk1 hk2 => ?_⟩
            rw [hj1] at hk2
            by_cases hkj : k.val < j.toNat
            · exact hpure k hk1 hkj
            · have hkeq : k.val = j.toNat := eq_of_lt_succ_not_lt hk2 hkj
              have hcol := hC k
              have grh := getElem_eq_getD pb.rhoWs 0#64 (hrhoL ▸ hjP) hkeq.symm
              have glo := getElem_eq_getD pb.loWs 0#64 (hloL ▸ hjP) hkeq.symm
              have ghi := getElem_eq_getD pb.hiWs 0#64 (hhiL ▸ hjP) hkeq.symm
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
                have hnf : f64IsFinite (pb.loWs.getD k.val 0#64) = false :=
                  Bool.eq_false_iff.mpr fun hf =>
                    (f64IsFinite_iff_expMask _).mp hf (glo ▸ by assumption)
                have hdl := hcol.2.2.2.2.2.2.1
                unfold decodeLoBound at hdl
                simp only [hnf, Bool.false_eq_true, ↓reduceIte] at hdl
                split at hdl
                · exact (Option.some.inj hdl).symm
                · cases hdl
              have hhiN : P.hi k = none := by
                have hnf : f64IsFinite (pb.hiWs.getD k.val 0#64) = false :=
                  Bool.eq_false_iff.mpr fun hf =>
                    (f64IsFinite_iff_expMask _).mp hf (ghi ▸ by assumption)
                have hdh := hcol.2.2.2.2.2.2.2
                unfold decodeHiBound at hdh
                simp only [hnf, Bool.false_eq_true, ↓reduceIte] at hdh
                split at hdh
                · exact (Option.some.inj hdh).symm
                · cases hdh
              exact ⟨hrho0, hloN, hhiN⟩
        · tactic =>
            have hjEq : j.toNat = g1.toNat :=
              Nat.le_antisymm hle (by first | assumption | exact Nat.not_lt.mp (by assumption))
            intro _ k hk1 hk2; exact hpure k hk1 (hjEq.symm ▸ hk2)

#assert_std3 bwen_prob_bytes_size_wp
#assert_std3 bwen_validate_prob_wp
#assert_std3 bwen_group_is_pure_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Checker.ValidateProb
