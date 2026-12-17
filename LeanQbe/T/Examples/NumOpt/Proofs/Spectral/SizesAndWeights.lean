/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Spectral.SizesAndWeights`: WP Proofs for Sizes & Weight Validation (`<= std3`)

Verifies the first `3` Part-A functions of `bwen_spectral_cond.h`:
1. `bwen_sc_prob_bytes_size_wp`: exact `BWN1` payload byte size matching `bwenProbBytesSize`.
2. `bwen_sc_cond_bytes_size_wp`: exact `SPC1` operator payload byte size matching
   `spc1CondBytesSize`.
3. `bwen_sc_validate_weights_wp`: non-negativity + outward-rounded `cap_ratio` dynamic-range
   certificate (`WeightsCapValid`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Spectral.SizesAndWeights

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.Spectral
open LeanQbe.T.Examples.NumOpt.Src.Spectral
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Specs
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

public section

/-! ## 1. Pure Helpers -/

private theorem bv64_toNat_zero : ((0 : BitVec 64)).toNat = 0 := rfl
private theorem bv64_toNat_maxDim : ((1048576 : BitVec 64)).toNat = 1048576 := rfl
private theorem bv64_toNat_maxBw : ((64 : BitVec 64)).toNat = 64 := rfl

private theorem bwenProbBytesSize_eq_zero_of_bad {n p ng : Nat}
    (hbad : n = 0 ∨ p = 0 ∨ n > bwenMaxDim ∨ p > bwenMaxDim ∨ ng > p) :
    bwenProbBytesSize n p ng = 0 := by
  unfold bwenProbBytesSize
  have hcond : (n == 0 || p == 0 || n > bwenMaxDim || p > bwenMaxDim || ng > p) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    rcases hbad with h | h | h | h | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  simp only [hcond, ↓reduceIte]

private theorem spc1CondBytesSize_eq_zero_of_bad {n b : Nat} {flags : BitVec 64}
    (hbad : n = 0 ∨ n > bwenMaxDim ∨ b > spcMaxBw ∨ b ≥ n ∨ (flags &&& ~~~7#64) ≠ 0#64) :
    spc1CondBytesSize n b flags = 0 := by
  unfold spc1CondBytesSize
  have hcond : (n == 0 || n > bwenMaxDim || b > spcMaxBw || b ≥ n ||
      (flags &&& ~~~7#64) != 0#64) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq]
    rcases hbad with h | h | h | h | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  simp only [hcond, ↓reduceIte]

private theorem spc1CondBytesSize_eq_of_valid {n b : Nat} {flags : BitVec 64}
    (hn1 : 1 ≤ n) (hnM : n ≤ bwenMaxDim) (hbM : b ≤ spcMaxBw) (hbn : b < n)
    (hfl : (flags &&& ~~~7#64) = 0#64) :
    spc1CondBytesSize n b flags =
      spc1HdrBytes + (b + 1) * n * 8 +
        (if spcHasWeights flags then n * 8 else 0) +
        (if spcHasNormalM flags then (b + 1) * n * 8 else 0) := by
  unfold spc1CondBytesSize
  have hfalse : (n == 0 || n > bwenMaxDim || b > spcMaxBw || b ≥ n ||
      (flags &&& ~~~7#64) != 0#64) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq,
      decide_eq_false_iff_not]
    exact ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, hfl⟩
  simp only [hfalse, Bool.false_eq_true, ↓reduceIte]

private theorem spc_bandBytes_toNat {n b : BitVec 64}
    (hnM : n.toNat ≤ bwenMaxDim) (hbM : b.toNat ≤ spcMaxBw) :
    ((b + 1#64) * n * 8#64).toNat = (b.toNat + 1) * n.toNat * 8 := by
  unfold bwenMaxDim at hnM
  unfold spcMaxBw at hbM
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
  have hb1 : (b + 1#64).toNat = b.toNat + 1 := by
    rw [BitVec.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  have hbn : ((b + 1#64) * n).toNat = (b.toNat + 1) * n.toNat := by
    rw [BitVec.toNat_mul, hb1]
    have hmul : (b.toNat + 1) * n.toNat ≤ 65 * 1048576 := Nat.mul_le_mul (by omega) hnM
    rw [Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_mul, hbn, h8]
  have hmul : (b.toNat + 1) * n.toNat ≤ 65 * 1048576 := Nat.mul_le_mul (by omega) hnM
  rw [Nat.mod_eq_of_lt (by omega)]

private theorem spc_cond_bv_eq {n b flags wB mB : BitVec 64}
    (hn1 : 1 ≤ n.toNat) (hnM : n.toNat ≤ bwenMaxDim) (hbM : b.toNat ≤ spcMaxBw)
    (hbn : b.toNat < n.toNat) (hfl : (flags &&& ~~~7#64) = 0#64)
    (hw : wB = if spcHasWeights flags then n * 8#64 else 0#64)
    (hm : mB = if spcHasNormalM flags then (b + 1#64) * n * 8#64 else 0#64) :
    ((64 : BitVec 64) + (b + 1) * n * 8 + wB + mB) =
      BitVec.ofNat 64 (spc1CondBytesSize n.toNat b.toNat flags) := by
  have hband := spc_bandBytes_toNat hnM hbM
  have hsz := spc1CondBytesSize_eq_of_valid hn1 hnM hbM hbn hfl
  unfold bwenMaxDim at hnM
  unfold spcMaxBw at hbM
  have hbandLe : (b.toNat + 1) * n.toNat * 8 ≤ 65 * 1048576 * 8 :=
    Nat.mul_le_mul_right 8 (Nat.mul_le_mul (by omega) hnM)
  have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
  have h64 : (64#64 : BitVec 64).toNat = 64 := rfl
  have hn8 : (n * 8#64).toNat = n.toNat * 8 := by
    rw [BitVec.toNat_mul, h8, Nat.mod_eq_of_lt (by omega)]
  have hwNat : wB.toNat = if spcHasWeights flags then n.toNat * 8 else 0 := by
    rw [hw]; cases spcHasWeights flags <;> simp only [Bool.false_eq_true, ↓reduceIte, hn8]; rfl
  have hmNat : mB.toNat = if spcHasNormalM flags then (b.toNat + 1) * n.toNat * 8 else 0 := by
    rw [hm]; cases spcHasNormalM flags <;> simp only [Bool.false_eq_true, ↓reduceIte, hband]; rfl
  have hwLe : wB.toNat ≤ 1048576 * 8 := by rw [hwNat]; split <;> omega
  have hmLe : mB.toNat ≤ 65 * 1048576 * 8 := by rw [hmNat]; split <;> omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, hsz]
  unfold spc1HdrBytes
  rw [← hwNat, ← hmNat, Nat.mod_eq_of_lt (by omega)]
  have hband' : ((b + (1 : BitVec 64)) * n * (8 : BitVec 64)).toNat =
      (b.toNat + 1) * n.toNat * 8 := hband
  have h64' : ((64 : BitVec 64)).toNat = 64 := rfl
  simp only [BitVec.toNat_add, h64', hband']
  repeat rw [Nat.mod_eq_of_lt (by omega)]

private theorem fcmpLeaf_lt_false_imp_ge {a b : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (h : fcmpLeaf .lt .d a b = false) : f64ValRat b ≤ f64ValRat a := by
  by_cases hlt : f64ValRat a < f64ValRat b
  · have ht := (fcmpLeaf_eq_rat_lt ha hb).mpr hlt
    rw [h] at ht; cases ht
  · grind

private theorem fcmpLeaf_gt_false_imp_le {a b : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (h : fcmpLeaf .gt .d a b = false) : f64ValRat a ≤ f64ValRat b := by
  by_cases hgt : f64ValRat b < f64ValRat a
  · have ht := (fcmpLeaf_eq_rat_gt ha hb).mpr hgt
    rw [h] at ht; cases ht
  · grind

private theorem fcmpLeaf_ge_one_imp {a : BitVec 64}
    (ha : f64IsFinite a = true)
    (h : fcmpLeaf .ge .d a (4607182418800017408 : BitVec 64) = true) :
    1 ≤ f64ValRat a := by
  have h1 : fcmpLeaf .ge .d a 0x3FF0000000000000#64 = true := h
  have hge := (fcmpLeaf_eq_rat_ge ha f64IsFinite_one).mp h1
  rwa [f64ValRat_one] at hge

private def validateWeightsInv (wws : List (BitVec 64)) (n : Nat)
    (hasPos : Bool) (wMin wMax i : BitVec 64) : Prop :=
  i.toNat ≤ n ∧
  (∀ k < i.toNat,
    f64IsFinite (wws.getD k 0#64) = true ∧
    0 ≤ f64ValRat (wws.getD k 0#64)) ∧
  (hasPos = false → ∀ k < i.toNat, f64ValRat (wws.getD k 0#64) = 0) ∧
  (hasPos = true →
    f64IsFinite wMin = true ∧ f64IsFinite wMax = true ∧
    0 < f64ValRat wMin ∧ f64ValRat wMin ≤ f64ValRat wMax ∧
    ∀ k < i.toNat, 0 < f64ValRat (wws.getD k 0#64) →
      f64ValRat wMin ≤ f64ValRat (wws.getD k 0#64) ∧
      f64ValRat (wws.getD k 0#64) ≤ f64ValRat wMax)

private theorem bv64_add_zero (x : BitVec 64) : x + (0 : BitVec 64) = x := BitVec.add_zero x

private theorem validateWeightsInv_init (wws : List (BitVec 64)) (n : Nat) :
    validateWeightsInv wws n false 0 0 0 :=
  ⟨Nat.zero_le n,
   fun k hk => by rw [bv64_toNat_zero] at hk; omega,
   fun _ k hk => by rw [bv64_toNat_zero] at hk; omega,
   fun h => nomatch h⟩

private theorem validateWeightsInv_step_zero {wws : List (BitVec 64)} {n : Nat}
    {hasPos : Bool} {wMin wMax i : BitVec 64}
    (hinv : validateWeightsInv wws n hasPos wMin wMax i)
    (hiLt : i.toNat < n) (hnMax : n ≤ bwenMaxDim)
    (hwiF : f64IsFinite (wws.getD i.toNat 0#64) = true)
    (hwi0 : f64ValRat (wws.getD i.toNat 0#64) = 0) :
    validateWeightsInv wws n hasPos wMin wMax (i + 1) := by
  rcases hinv with ⟨hiLe, hall, hno, hpos⟩
  have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hnMax; omega)
  refine ⟨by rw [hi1]; omega, fun k hk => ?_, fun hf k hk => ?_, fun ht => ?_⟩
  · rw [hi1] at hk
    by_cases hki : k = i.toNat
    · subst hki; exact ⟨hwiF, by rw [hwi0]; decide⟩
    · exact hall k (by omega)
  · rw [hi1] at hk
    by_cases hki : k = i.toNat
    · subst hki; exact hwi0
    · exact hno hf k (by omega)
  · obtain ⟨hminF, hmaxF, hminPos, hminMax, hbnd⟩ := hpos ht
    refine ⟨hminF, hmaxF, hminPos, hminMax, fun k hk hwkPos => ?_⟩
    rw [hi1] at hk
    by_cases hki : k = i.toNat
    · subst hki; rw [hwi0] at hwkPos; grind
    · exact hbnd k (by omega) hwkPos

private theorem validateWeightsInv_step_firstPos {wws : List (BitVec 64)} {n : Nat}
    {wMin wMax i : BitVec 64}
    (hinv : validateWeightsInv wws n false wMin wMax i)
    (hiLt : i.toNat < n) (hnMax : n ≤ bwenMaxDim)
    (hwiF : f64IsFinite (wws.getD i.toNat 0#64) = true)
    (hwiPos : 0 < f64ValRat (wws.getD i.toNat 0#64)) :
    validateWeightsInv wws n true (wws.getD i.toNat 0#64) (wws.getD i.toNat 0#64) (i + 1) := by
  rcases hinv with ⟨hiLe, hall, hno, _⟩
  have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hnMax; omega)
  refine ⟨by rw [hi1]; omega, fun k hk => ?_, fun hf => Bool.noConfusion hf, fun _ => ?_⟩
  · rw [hi1] at hk
    by_cases hki : k = i.toNat
    · subst hki; exact ⟨hwiF, by grind⟩
    · exact hall k (by omega)
  · refine ⟨hwiF, hwiF, hwiPos, Rat.le_refl, fun k hk hwkPos => ?_⟩
    rw [hi1] at hk
    by_cases hki : k = i.toNat
    · subst hki; exact ⟨Rat.le_refl, Rat.le_refl⟩
    · have hz := hno rfl k (by omega); rw [hz] at hwkPos; grind

private theorem validateWeightsInv_step_updPos {wws : List (BitVec 64)} {n : Nat}
    {wMin wMax wMin' wMax' i : BitVec 64}
    (hinv : validateWeightsInv wws n true wMin wMax i)
    (hiLt : i.toNat < n) (hnMax : n ≤ bwenMaxDim)
    (hwiF : f64IsFinite (wws.getD i.toNat 0#64) = true)
    (hwiPos : 0 < f64ValRat (wws.getD i.toNat 0#64))
    (hminF' : f64IsFinite wMin' = true) (hmaxF' : f64IsFinite wMax' = true)
    (hminPos' : 0 < f64ValRat wMin')
    (hminLeW : f64ValRat wMin' ≤ f64ValRat (wws.getD i.toNat 0#64))
    (hminLeOld : f64ValRat wMin' ≤ f64ValRat wMin)
    (hWLeMax : f64ValRat (wws.getD i.toNat 0#64) ≤ f64ValRat wMax')
    (hOldLeMax : f64ValRat wMax ≤ f64ValRat wMax') :
    validateWeightsInv wws n true wMin' wMax' (i + 1) := by
  rcases hinv with ⟨hiLe, hall, _, hpos⟩
  obtain ⟨_, _, _, hminMax, hbnd⟩ := hpos rfl
  have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hnMax; omega)
  refine ⟨by rw [hi1]; omega, fun k hk => ?_, fun hf => Bool.noConfusion hf, fun _ => ?_⟩
  · rw [hi1] at hk
    by_cases hki : k = i.toNat
    · subst hki; exact ⟨hwiF, by grind⟩
    · exact hall k (by omega)
  · refine ⟨hminF', hmaxF', hminPos', by grind, fun k hk hwkPos => ?_⟩
    rw [hi1] at hk
    by_cases hki : k = i.toNat
    · subst hki; exact ⟨hminLeW, hWLeMax⟩
    · obtain ⟨hlo, hhi⟩ := hbnd k (by omega) hwkPos
      exact ⟨by grind, by grind⟩

private theorem weightsCapValid_of_inv {wws : List (BitVec 64)} {n : Nat}
    {flags capRatio wMin wMax i : BitVec 64} {hasPos : Bool}
    (hinv : validateWeightsInv wws n hasPos wMin wMax i)
    (hiEq : i.toNat = n)
    (hcap : spcHasCheckCap flags = true →
      f64IsFinite capRatio = true ∧ 1 ≤ f64ValRat capRatio)
    (hratio : spcHasCheckCap flags = true → hasPos = true →
      f64ValRat wMax ≤ f64ValRat capRatio * f64ValRat wMin) :
    (∀ k : Fin n, f64IsFinite (wws.getD k.val 0#64) = true) ∧
    WeightsCapValid (fun k : Fin n => f64ValRat (wws.getD k.val 0#64))
      (spcHasCheckCap flags) (f64ValRat capRatio) := by
  rcases hinv with ⟨_, hall, hno, hpos⟩
  refine ⟨fun k => (hall k.val (by omega)).1, fun k => (hall k.val (by omega)).2, fun hcc => ?_⟩
  obtain ⟨_, hcapGe1⟩ := hcap hcc
  refine ⟨hcapGe1, fun a b haPos hbPos => ?_⟩
  dsimp only at haPos hbPos ⊢
  cases hasPos with
  | false =>
    have hz := hno rfl a.val (by omega)
    rw [hz] at haPos; grind
  | true =>
    obtain ⟨_, _, _, _, hbnd⟩ := hpos rfl
    have haLeMax : f64ValRat (wws.getD a.val 0#64) ≤ f64ValRat wMax :=
      (hbnd a.val (by omega) haPos).2
    have hMinLeB : f64ValRat wMin ≤ f64ValRat (wws.getD b.val 0#64) :=
      (hbnd b.val (by omega) hbPos).1
    have hmul : f64ValRat capRatio * f64ValRat wMin ≤
        f64ValRat capRatio * f64ValRat (wws.getD b.val 0#64) :=
      Rat.mul_le_mul_of_nonneg_left hMinLeB (by grind)
    have hrat := hratio hcc rfl
    grind

/-! ## 2. `bwen_sc_prob_bytes_size_wp` -/

/-- `bwen_sc_prob_bytes_size` computes `bwenProbBytesSize` exactly. -/
public theorem bwen_sc_prob_bytes_size_wp (Γ : Env) :
    ∀ xs m Q X, bwenScProbBytesSizeSpec xs m Q X →
      Func.wp Γ bwen_sc_prob_bytes_size_body xs m Q X := by
  rintro ⟨n, p, ng, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp bwen_sc_prob_bytes_size_body
  dsimp only [bwenScProbBytesSizeSpec] at hQ
  sym =>
    fsteps
    · tactic =>
        have h0 : n.toNat = 0 := by rw [show n = 0#64 from by assumption]; rfl
        rw [bwenProbBytesSize_eq_zero_of_bad (Or.inl h0)] at hQ; exact hQ
    · tactic =>
        have h0 : p.toNat = 0 := by rw [show p = 0#64 from by assumption]; rfl
        rw [bwenProbBytesSize_eq_zero_of_bad (Or.inr (Or.inl h0))] at hQ; exact hQ
    · tactic =>
        have hgt : n.toNat > bwenMaxDim := by
          have : (1048576 : BitVec 64).toNat < n.toNat := by assumption
          rw [bv64_toNat_maxDim] at this; unfold bwenMaxDim; omega
        rw [bwenProbBytesSize_eq_zero_of_bad (Or.inr (Or.inr (Or.inl hgt)))] at hQ; exact hQ
    · tactic =>
        have hgt : p.toNat > bwenMaxDim := by
          have : (1048576 : BitVec 64).toNat < p.toNat := by assumption
          rw [bv64_toNat_maxDim] at this; unfold bwenMaxDim; omega
        rw [bwenProbBytesSize_eq_zero_of_bad (Or.inr (Or.inr (Or.inr (Or.inl hgt))))] at hQ
        exact hQ
    · tactic =>
        have hgt : ng.toNat > p.toNat := by assumption
        rw [bwenProbBytesSize_eq_zero_of_bad (Or.inr (Or.inr (Or.inr (Or.inr hgt))))] at hQ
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
          rwa [hng1_4] at h
        have ha2 : ((ng * 4 + 7) &&& ~~~(7 : BitVec 64)).toNat =
            bwenAlign8 (ng.toNat * 4) := by
          have h := bwenAlign8_bv_eq (ng * 4#64)
            (by rw [hng_4]; unfold bwenMaxDim at hpM; omega)
          rwa [hng_4] at h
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

/-! ## 3. `bwen_sc_cond_bytes_size_wp` -/

/-- `bwen_sc_cond_bytes_size` computes `spc1CondBytesSize` exactly. -/
public theorem bwen_sc_cond_bytes_size_wp (Γ : Env) :
    ∀ xs m Q X, bwenScCondBytesSizeSpec xs m Q X →
      Func.wp Γ bwen_sc_cond_bytes_size_body xs m Q X := by
  rintro ⟨n, b, flags, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp bwen_sc_cond_bytes_size_body
  dsimp only [bwenScCondBytesSizeSpec] at hQ
  sym =>
    fsteps
    · tactic =>
        have h0 : n.toNat = 0 := by rw [show n = 0#64 from by assumption]; rfl
        rw [spc1CondBytesSize_eq_zero_of_bad (Or.inl h0)] at hQ; exact hQ
    · tactic =>
        have hgt : n.toNat > bwenMaxDim := by
          have : (1048576 : BitVec 64).toNat < n.toNat := by assumption
          rw [bv64_toNat_maxDim] at this; unfold bwenMaxDim; omega
        rw [spc1CondBytesSize_eq_zero_of_bad (Or.inr (Or.inl hgt))] at hQ; exact hQ
    · tactic =>
        have hgt : b.toNat > spcMaxBw := by
          have : (64 : BitVec 64).toNat < b.toNat := by assumption
          rw [bv64_toNat_maxBw] at this; unfold spcMaxBw; omega
        rw [spc1CondBytesSize_eq_zero_of_bad (Or.inr (Or.inr (Or.inl hgt)))] at hQ; exact hQ
    · tactic =>
        have hge : b.toNat ≥ n.toNat := by assumption
        rw [spc1CondBytesSize_eq_zero_of_bad (Or.inr (Or.inr (Or.inr (Or.inl hge))))] at hQ
        exact hQ
    · tactic =>
        have hne : (flags &&& ~~~7#64) ≠ 0#64 := by assumption
        rw [spc1CondBytesSize_eq_zero_of_bad (Or.inr (Or.inr (Or.inr (Or.inr hne))))] at hQ
        exact hQ
    · tactic =>
        have hn1 : 1 ≤ n.toNat := by
          have hne : n ≠ 0#64 := by assumption
          have : n.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
          omega
        have hnM : n.toNat ≤ bwenMaxDim := by
          have hle : ¬((1048576 : BitVec 64).toNat < n.toNat) := by assumption
          rw [bv64_toNat_maxDim] at hle; unfold bwenMaxDim; omega
        have hbM : b.toNat ≤ spcMaxBw := by
          have hle : ¬((64 : BitVec 64).toNat < b.toNat) := by assumption
          rw [bv64_toNat_maxBw] at hle; unfold spcMaxBw; omega
        have hbn : b.toNat < n.toNat := Nat.lt_of_not_le (by assumption)
        have hfl : (flags &&& ~~~7#64) = 0#64 := by assumption
        have hwT : spcHasWeights flags = true := by
          unfold spcHasWeights spcFlagHasWeights
          exact bne_iff_ne.mpr (by assumption)
        have hmT : spcHasNormalM flags = true := by
          unfold spcHasNormalM spcFlagHasNormalM
          exact bne_iff_ne.mpr (by assumption)
        have heq := spc_cond_bv_eq hn1 hnM hbM hbn hfl
          (wB := n * (8 : BitVec 64)) (mB := (b + 1) * n * 8)
          (by rw [hwT]; rfl) (by rw [hmT]; rfl)
        rw [heq]; exact hQ
    · tactic =>
        have hn1 : 1 ≤ n.toNat := by
          have hne : n ≠ 0#64 := by assumption
          have : n.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
          omega
        have hnM : n.toNat ≤ bwenMaxDim := by
          have hle : ¬((1048576 : BitVec 64).toNat < n.toNat) := by assumption
          rw [bv64_toNat_maxDim] at hle; unfold bwenMaxDim; omega
        have hbM : b.toNat ≤ spcMaxBw := by
          have hle : ¬((64 : BitVec 64).toNat < b.toNat) := by assumption
          rw [bv64_toNat_maxBw] at hle; unfold spcMaxBw; omega
        have hbn : b.toNat < n.toNat := Nat.lt_of_not_le (by assumption)
        have hfl : (flags &&& ~~~7#64) = 0#64 := by assumption
        have hwT : spcHasWeights flags = true := by
          unfold spcHasWeights spcFlagHasWeights
          exact bne_iff_ne.mpr (by assumption)
        have hmF : spcHasNormalM flags = false := by
          unfold spcHasNormalM spcFlagHasNormalM
          exact bne_eq_false_iff_eq.mpr (by assumption)
        have heq := spc_cond_bv_eq hn1 hnM hbM hbn hfl
          (wB := n * (8 : BitVec 64)) (mB := 0)
          (by rw [hwT]; rfl) (by rw [hmF]; rfl)
        rw [bv64_add_zero] at heq; rw [heq]; exact hQ
    · tactic =>
        have hn1 : 1 ≤ n.toNat := by
          have hne : n ≠ 0#64 := by assumption
          have : n.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
          omega
        have hnM : n.toNat ≤ bwenMaxDim := by
          have hle : ¬((1048576 : BitVec 64).toNat < n.toNat) := by assumption
          rw [bv64_toNat_maxDim] at hle; unfold bwenMaxDim; omega
        have hbM : b.toNat ≤ spcMaxBw := by
          have hle : ¬((64 : BitVec 64).toNat < b.toNat) := by assumption
          rw [bv64_toNat_maxBw] at hle; unfold spcMaxBw; omega
        have hbn : b.toNat < n.toNat := Nat.lt_of_not_le (by assumption)
        have hfl : (flags &&& ~~~7#64) = 0#64 := by assumption
        have hwF : spcHasWeights flags = false := by
          unfold spcHasWeights spcFlagHasWeights
          exact bne_eq_false_iff_eq.mpr (by assumption)
        have hmT : spcHasNormalM flags = true := by
          unfold spcHasNormalM spcFlagHasNormalM
          exact bne_iff_ne.mpr (by assumption)
        have heq := spc_cond_bv_eq hn1 hnM hbM hbn hfl
          (wB := 0) (mB := (b + 1) * n * 8)
          (by rw [hwF]; rfl) (by rw [hmT]; rfl)
        rw [bv64_add_zero] at heq; rw [heq]; exact hQ
    · tactic =>
        have hn1 : 1 ≤ n.toNat := by
          have hne : n ≠ 0#64 := by assumption
          have : n.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
          omega
        have hnM : n.toNat ≤ bwenMaxDim := by
          have hle : ¬((1048576 : BitVec 64).toNat < n.toNat) := by assumption
          rw [bv64_toNat_maxDim] at hle; unfold bwenMaxDim; omega
        have hbM : b.toNat ≤ spcMaxBw := by
          have hle : ¬((64 : BitVec 64).toNat < b.toNat) := by assumption
          rw [bv64_toNat_maxBw] at hle; unfold spcMaxBw; omega
        have hbn : b.toNat < n.toNat := Nat.lt_of_not_le (by assumption)
        have hfl : (flags &&& ~~~7#64) = 0#64 := by assumption
        have hwF : spcHasWeights flags = false := by
          unfold spcHasWeights spcFlagHasWeights
          exact bne_eq_false_iff_eq.mpr (by assumption)
        have hmF : spcHasNormalM flags = false := by
          unfold spcHasNormalM spcFlagHasNormalM
          exact bne_eq_false_iff_eq.mpr (by assumption)
        have heq := spc_cond_bv_eq hn1 hnM hbM hbn hfl
          (wB := 0) (mB := 0)
          (by rw [hwF]; rfl) (by rw [hmF]; rfl)
        rw [bv64_add_zero, bv64_add_zero] at heq; rw [heq]; exact hQ

/-! ## 4. `bwen_sc_validate_weights_wp` -/

/-- `bwen_sc_validate_weights` certifies `WeightsCapValid` on `w[0..n-1]`. -/
public theorem bwen_sc_validate_weights_wp (Γ : Env)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec) :
    ∀ xs m Q X, bwenScValidateWeightsSpec xs m Q X →
      Func.wp Γ bwen_sc_validate_weights_body xs m Q X := by
  rintro ⟨wPtr, n, flags, capRatio, ⟨⟩⟩ mem Q X ⟨hBad, hGood⟩
  unfold Func.wp bwen_sc_validate_weights_body
  sym =>
    fsteps_nogrp
    · tactic => exact Or.inl (by assumption)
    · tactic => exact Or.inr (Or.inl (by assumption))
    · tactic =>
        have hgt : bwenMaxDim < n.toNat := by
          have : (1048576 : BitVec 64).toNat < n.toNat := by assumption
          rw [bv64_toNat_maxDim] at this; unfold bwenMaxDim; omega
        exact Or.inr (Or.inr hgt)
    · ftactic =>
        have hwNe : wPtr ≠ 0#64 := by assumption
        have hn1 : 1 ≤ n.toNat := by
          have hne : n ≠ 0#64 := by assumption
          have : n.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
          omega
        have hnM : n.toNat ≤ bwenMaxDim := by
          have hle : ¬((1048576 : BitVec 64).toNat < n.toNat) := by assumption
          rw [bv64_toNat_maxDim] at hle; unfold bwenMaxDim; omega
        obtain ⟨wws, R, hMem, hLen, hPost⟩ := hGood hwNe hn1 hnM
        have hFalse : Q (false, ()) mem := hPost false (fun h => Bool.noConfusion h)
        fjoin_tup (fun (_ : Tup Val []) m' =>
          m' = mem ∧ (spcHasCheckCap flags = true →
            f64IsFinite capRatio = true ∧ 1 ≤ f64ValRat capRatio))
        · rintro ⟨⟩ m' ⟨rfl, hCap⟩
          refine wp_loop_inv_same (ts := [.bool, f64, f64, i64])
            (fun (hp, wm, wM, i, ()) => validateWeightsInv wws n.toNat hp wm wM i)
            (fun (_, _, _, i, ()) => n.toNat - i.toNat)
            (fun J hJ => ?_) (fun J (hasPos, wMin, wMax, i, ()) hinv ih => ?_)
          · sym =>
              fsteps
              tactic => exact validateWeightsInv_init wws n.toNat
          · sym =>
              fsteps
              · -- `wi > 0`, `hasPos = true`, `wi < wMin`, `wi > wMax`
                tactic =>
                  have hiLt : i.toNat < n.toNat := by assumption
                  have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hnM; omega)
                  rw [hi1]; omega
              · tactic =>
                  have hiLt : i.toNat < n.toNat := by assumption
                  have hhp : hasPos = true := by assumption
                  subst hhp
                  have gwi : wws[i.toNat]'(by omega) = wws.getD i.toNat 0#64 :=
                    getElem_eq_getD wws 0#64 (by omega) rfl
                  have hwiF : f64IsFinite (wws.getD i.toNat 0#64) = true :=
                    gwi ▸ (f64IsFinite_iff_expMask _).mpr (by assumption)
                  have hwiPos : 0 < f64ValRat (wws.getD i.toNat 0#64) :=
                    (fcmpLeaf_gt_zero_iff hwiF).mp (gwi ▸ by assumption)
                  obtain ⟨hminF, hmaxF, _, _, _⟩ := hinv.2.2.2 rfl
                  have hlt : f64ValRat (wws.getD i.toNat 0#64) < f64ValRat wMin :=
                    (fcmpLeaf_eq_rat_lt hwiF hminF).mp (gwi ▸ by assumption)
                  have hgt : f64ValRat wMax < f64ValRat (wws.getD i.toNat 0#64) :=
                    (fcmpLeaf_eq_rat_gt hwiF hmaxF).mp (gwi ▸ by assumption)
                  rw [gwi]
                  exact validateWeightsInv_step_updPos hinv hiLt hnM hwiF hwiPos hwiF hwiF
                    hwiPos Rat.le_refl (by grind) Rat.le_refl (by grind)
              · -- `wi > 0`, `hasPos = true`, `wi < wMin`, `¬(wi > wMax)`
                tactic =>
                  have hiLt : i.toNat < n.toNat := by assumption
                  have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hnM; omega)
                  rw [hi1]; omega
              · tactic =>
                  have hiLt : i.toNat < n.toNat := by assumption
                  have hhp : hasPos = true := by assumption
                  subst hhp
                  have gwi : wws[i.toNat]'(by omega) = wws.getD i.toNat 0#64 :=
                    getElem_eq_getD wws 0#64 (by omega) rfl
                  have hwiF : f64IsFinite (wws.getD i.toNat 0#64) = true :=
                    gwi ▸ (f64IsFinite_iff_expMask _).mpr (by assumption)
                  have hwiPos : 0 < f64ValRat (wws.getD i.toNat 0#64) :=
                    (fcmpLeaf_gt_zero_iff hwiF).mp (gwi ▸ by assumption)
                  obtain ⟨hminF, hmaxF, _, _, _⟩ := hinv.2.2.2 rfl
                  have hlt : f64ValRat (wws.getD i.toNat 0#64) < f64ValRat wMin :=
                    (fcmpLeaf_eq_rat_lt hwiF hminF).mp (gwi ▸ by assumption)
                  have hle : f64ValRat (wws.getD i.toNat 0#64) ≤ f64ValRat wMax :=
                    fcmpLeaf_gt_false_imp_le hwiF hmaxF (gwi ▸ by assumption)
                  rw [gwi]
                  exact validateWeightsInv_step_updPos hinv hiLt hnM hwiF hwiPos hwiF hmaxF
                    hwiPos Rat.le_refl (by grind) hle Rat.le_refl
              · -- `wi > 0`, `hasPos = true`, `¬(wi < wMin)`, `wi > wMax`
                tactic =>
                  have hiLt : i.toNat < n.toNat := by assumption
                  have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hnM; omega)
                  rw [hi1]; omega
              · tactic =>
                  have hiLt : i.toNat < n.toNat := by assumption
                  have hhp : hasPos = true := by assumption
                  subst hhp
                  have gwi : wws[i.toNat]'(by omega) = wws.getD i.toNat 0#64 :=
                    getElem_eq_getD wws 0#64 (by omega) rfl
                  have hwiF : f64IsFinite (wws.getD i.toNat 0#64) = true :=
                    gwi ▸ (f64IsFinite_iff_expMask _).mpr (by assumption)
                  have hwiPos : 0 < f64ValRat (wws.getD i.toNat 0#64) :=
                    (fcmpLeaf_gt_zero_iff hwiF).mp (gwi ▸ by assumption)
                  obtain ⟨hminF, hmaxF, hminPos, _, _⟩ := hinv.2.2.2 rfl
                  have hge : f64ValRat wMin ≤ f64ValRat (wws.getD i.toNat 0#64) :=
                    fcmpLeaf_lt_false_imp_ge hwiF hminF (gwi ▸ by assumption)
                  have hgt : f64ValRat wMax < f64ValRat (wws.getD i.toNat 0#64) :=
                    (fcmpLeaf_eq_rat_gt hwiF hmaxF).mp (gwi ▸ by assumption)
                  rw [gwi]
                  exact validateWeightsInv_step_updPos hinv hiLt hnM hwiF hwiPos hminF hwiF
                    hminPos hge Rat.le_refl Rat.le_refl (by grind)
              · -- `wi > 0`, `hasPos = true`, `¬(wi < wMin)`, `¬(wi > wMax)`
                tactic =>
                  have hiLt : i.toNat < n.toNat := by assumption
                  have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hnM; omega)
                  rw [hi1]; omega
              · tactic =>
                  have hiLt : i.toNat < n.toNat := by assumption
                  have hhp : hasPos = true := by assumption
                  subst hhp
                  have gwi : wws[i.toNat]'(by omega) = wws.getD i.toNat 0#64 :=
                    getElem_eq_getD wws 0#64 (by omega) rfl
                  have hwiF : f64IsFinite (wws.getD i.toNat 0#64) = true :=
                    gwi ▸ (f64IsFinite_iff_expMask _).mpr (by assumption)
                  have hwiPos : 0 < f64ValRat (wws.getD i.toNat 0#64) :=
                    (fcmpLeaf_gt_zero_iff hwiF).mp (gwi ▸ by assumption)
                  obtain ⟨hminF, hmaxF, hminPos, _, _⟩ := hinv.2.2.2 rfl
                  have hge : f64ValRat wMin ≤ f64ValRat (wws.getD i.toNat 0#64) :=
                    fcmpLeaf_lt_false_imp_ge hwiF hminF (gwi ▸ by assumption)
                  have hle : f64ValRat (wws.getD i.toNat 0#64) ≤ f64ValRat wMax :=
                    fcmpLeaf_gt_false_imp_le hwiF hmaxF (gwi ▸ by assumption)
                  exact validateWeightsInv_step_updPos hinv hiLt hnM hwiF hwiPos hminF hmaxF
                    hminPos hge Rat.le_refl hle Rat.le_refl
              · -- `i < n`, `wi` finite, `wi >= 0`, `wi > 0`, `hasPos = false`
                tactic =>
                  have hiLt : i.toNat < n.toNat := by assumption
                  have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hnM; omega)
                  rw [hi1]; omega
              · tactic =>
                  have hiLt : i.toNat < n.toNat := by assumption
                  have hhp : hasPos = false := by assumption
                  subst hhp
                  have gwi : wws[i.toNat]'(by omega) = wws.getD i.toNat 0#64 :=
                    getElem_eq_getD wws 0#64 (by omega) rfl
                  have hwiF : f64IsFinite (wws.getD i.toNat 0#64) = true :=
                    gwi ▸ (f64IsFinite_iff_expMask _).mpr (by assumption)
                  have hwiPos : 0 < f64ValRat (wws.getD i.toNat 0#64) :=
                    (fcmpLeaf_gt_zero_iff hwiF).mp (gwi ▸ by assumption)
                  rw [gwi]
                  exact validateWeightsInv_step_firstPos hinv hiLt hnM hwiF hwiPos
              · -- `i < n`, `wi` finite, `wi >= 0`, `¬(wi > 0)`
                tactic =>
                  have hiLt : i.toNat < n.toNat := by assumption
                  have hi1 := bv64_add1_toNat i (by unfold bwenMaxDim at hnM; omega)
                  rw [hi1]; omega
              · tactic =>
                  have hiLt : i.toNat < n.toNat := by assumption
                  have gwi : wws[i.toNat]'(by omega) = wws.getD i.toNat 0#64 :=
                    getElem_eq_getD wws 0#64 (by omega) rfl
                  have hwiF : f64IsFinite (wws.getD i.toNat 0#64) = true :=
                    gwi ▸ (f64IsFinite_iff_expMask _).mpr (by assumption)
                  have hwiNN : 0 ≤ f64ValRat (wws.getD i.toNat 0#64) :=
                    (fcmpLeaf_ge_zero_iff hwiF).mp (gwi ▸ by assumption)
                  have hwiLe : f64ValRat (wws.getD i.toNat 0#64) ≤ 0 := by
                    have hng : fcmpLeaf .gt .d (wws.getD i.toNat 0#64) 0 = false :=
                      gwi ▸ by assumption
                    have := fcmpLeaf_gt_false_imp_le hwiF f64IsFinite_zero hng
                    rwa [f64ValRat_zero] at this
                  exact validateWeightsInv_step_zero hinv hiLt hnM hwiF (by grind)
              · -- `i < n`, `wi` finite, `¬(wi >= 0)`: return `false`
                tactic => exact hFalse
              · -- `i < n`, `wi` not finite: return `false`
                tactic => exact hFalse
              · -- `¬(i < n)`, `check_cap = true`, `hasPos = true`: call `f64_mul_lo`
                fcall hMulLo; rename_i lim hlim
                fsteps
                · tactic =>
                    have hiEq : i.toNat = n.toNat := by
                      have hiGe : ¬(i.toNat < n.toNat) := by assumption
                      have hiLe := hinv.1; omega
                    have hhp : hasPos = true := by assumption
                    have hlimF : f64IsFinite lim = true :=
                      (f64IsFinite_iff_expMask lim).mpr (by assumption)
                    obtain ⟨_, _, hlimLe⟩ := hlim hlimF
                    obtain ⟨_, hmaxF, _, _, _⟩ := hinv.2.2.2 hhp
                    have hmaxLim : f64ValRat wMax ≤ f64ValRat lim :=
                      (fcmpLeaf_eq_rat_le hmaxF hlimF).mp (by assumption)
                    exact hPost true fun _ =>
                      weightsCapValid_of_inv hinv hiEq hCap fun _ _ =>
                        Rat.le_trans hmaxLim hlimLe
                · tactic => exact hFalse
                · tactic => exact hFalse
              · -- `¬(i < n)`, `check_cap = true`, `hasPos = false`: return `true`
                tactic =>
                  have hiEq : i.toNat = n.toNat := by
                    have hiGe : ¬(i.toNat < n.toNat) := by assumption
                    have hiLe := hinv.1; omega
                  have hhp : hasPos = false := by assumption
                  exact hPost true fun _ =>
                    weightsCapValid_of_inv hinv hiEq hCap fun _ h => by rw [hhp] at h; cases h
              · -- `¬(i < n)`, `check_cap = false`: return `true`
                tactic =>
                  have hiEq : i.toNat = n.toNat := by
                    have hiGe : ¬(i.toNat < n.toNat) := by assumption
                    have hiLe := hinv.1; omega
                  have hccF : spcHasCheckCap flags = false := by
                    unfold spcHasCheckCap spcFlagCheckCap
                    exact bne_eq_false_iff_eq.mpr (by assumption)
                  exact hPost true fun _ =>
                    weightsCapValid_of_inv hinv hiEq hCap fun h _ => by rw [hccF] at h; cases h
        · intro Js hJs
          sym =>
            fsteps
            · tactic =>
                have hcapF : f64IsFinite capRatio = true :=
                  (f64IsFinite_iff_expMask capRatio).mpr (by assumption)
                have hcapGe1 : 1 ≤ f64ValRat capRatio :=
                  fcmpLeaf_ge_one_imp hcapF (by assumption)
                exact hJs () mem ⟨rfl, fun _ => ⟨hcapF, hcapGe1⟩⟩
            · tactic => exact hFalse
            · tactic => exact hFalse
            · tactic =>
                refine hJs () mem ⟨rfl, fun hcc => ?_⟩
                unfold spcHasCheckCap spcFlagCheckCap at hcc
                have h0 : flags &&& 4#64 = 0#64 := by assumption
                rw [h0] at hcc; cases hcc

#assert_std3 bwen_sc_prob_bytes_size_wp
#assert_std3 bwen_sc_cond_bytes_size_wp
#assert_std3 bwen_sc_validate_weights_wp

end

end LeanQbe.T.Examples.NumOpt.Proofs.Spectral.SizesAndWeights
