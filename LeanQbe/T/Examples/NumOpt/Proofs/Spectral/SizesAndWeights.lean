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
private theorem bv_pos_of_ne0 {x : BitVec 64} (h : x ≠ 0#64) : 1 ≤ x.toNat :=
  Nat.pos_of_ne_zero fun h0 => h (BitVec.eq_of_toNat_eq h0)
private theorem bv_le_maxDim {x : BitVec 64}
    (h : ¬((1048576 : BitVec 64).toNat < x.toNat)) : x.toNat ≤ bwenMaxDim := Nat.le_of_not_lt h
private theorem bv_le_maxBw {x : BitVec 64}
    (h : ¬((64 : BitVec 64).toNat < x.toNat)) : x.toNat ≤ spcMaxBw := Nat.le_of_not_lt h
private theorem bv_inc_dim {i : BitVec 64} {n : Nat} (hlt : i.toNat < n) (hn : n ≤ bwenMaxDim) :
    (i + 1).toNat = i.toNat + 1 :=
  bv64_add1_toNat i (Nat.lt_of_le_of_lt (Nat.le_trans hlt hn) (by decide))
private theorem dec_sub_dim {i : BitVec 64} {n : Nat} (hlt : i.toNat < n) (hn : n ≤ bwenMaxDim) :
    n - (i + 1).toNat < n - i.toNat :=
  bv_inc_dim hlt hn ▸ Nat.sub_lt_sub_left hlt (Nat.lt_succ_self _)
private theorem lt_succ_ne {k i : Nat} (h1 : k < i + 1) (h2 : k ≠ i) : k < i :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h1) h2
private theorem eq_of_le_not_lt {a b : Nat} (h1 : a ≤ b) (h2 : ¬(a < b)) : a = b :=
  Nat.le_antisymm h1 (Nat.le_of_not_lt h2)
private theorem rat_le_of_not_lt {a b : Rat} (h : ¬(b < a)) : a ≤ b := Rat.not_lt.mp h
private theorem rat_le_of_lt {a b : Rat} (h : a < b) : a ≤ b := Rat.le_of_lt h
private theorem rat_lt_irrefl {a : Rat} (h : a < a) : False := Rat.lt_irrefl h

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
    exact ⟨⟨⟨⟨Nat.ne_of_gt hn1, Nat.not_lt.mpr hnM⟩, Nat.not_lt.mpr hbM⟩,
      Nat.not_le.mpr hbn⟩, hfl⟩
  simp only [hfalse, Bool.false_eq_true, ↓reduceIte]

private theorem spc_bandBytes_toNat {n b : BitVec 64}
    (hnM : n.toNat ≤ bwenMaxDim) (hbM : b.toNat ≤ spcMaxBw) :
    ((b + 1#64) * n * 8#64).toNat = (b.toNat + 1) * n.toNat * 8 := by
  have hb1Le : b.toNat + 1 ≤ 65 := Nat.add_le_add_right hbM 1
  have hbnLe : (b.toNat + 1) * n.toNat ≤ 65 * 1048576 := Nat.mul_le_mul hb1Le hnM
  have hb1 : (b + 1#64).toNat = b.toNat + 1 :=
    bv64_add1_toNat b (Nat.lt_of_le_of_lt hb1Le (by decide))
  have hbn : ((b + 1#64) * n).toNat = (b.toNat + 1) * n.toNat := by
    rw [BitVec.toNat_mul, hb1,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hbnLe (by decide : 65 * 1048576 < 2 ^ 64))]
  rw [BitVec.toNat_mul, hbn, show (8#64 : BitVec 64).toNat = 8 from rfl,
    Nat.mod_eq_of_lt
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 hbnLe) (by decide : 65 * 1048576 * 8 < 2 ^ 64))]

private theorem spc_cond_bv_eq {n b flags wB mB : BitVec 64}
    (hn1 : 1 ≤ n.toNat) (hnM : n.toNat ≤ bwenMaxDim) (hbM : b.toNat ≤ spcMaxBw)
    (hbn : b.toNat < n.toNat) (hfl : (flags &&& ~~~7#64) = 0#64)
    (hw : wB = if spcHasWeights flags then n * 8#64 else 0#64)
    (hm : mB = if spcHasNormalM flags then (b + 1#64) * n * 8#64 else 0#64) :
    ((64 : BitVec 64) + (b + 1) * n * 8 + wB + mB) =
      BitVec.ofNat 64 (spc1CondBytesSize n.toNat b.toNat flags) := by
  have hband := spc_bandBytes_toNat hnM hbM
  have hsz := spc1CondBytesSize_eq_of_valid hn1 hnM hbM hbn hfl
  have hbandLe : (b.toNat + 1) * n.toNat * 8 ≤ 65 * 1048576 * 8 :=
    Nat.mul_le_mul_right 8 (Nat.mul_le_mul (Nat.add_le_add_right hbM 1) hnM)
  have hn8 : (n * 8#64).toNat = n.toNat * 8 := by
    rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 hnM) (by decide))]
  have hwNat : wB.toNat = if spcHasWeights flags then n.toNat * 8 else 0 := by
    rw [hw]; cases spcHasWeights flags <;> simp only [Bool.false_eq_true, ↓reduceIte, hn8]; rfl
  have hmNat : mB.toNat = if spcHasNormalM flags then (b.toNat + 1) * n.toNat * 8 else 0 := by
    rw [hm]; cases spcHasNormalM flags <;> simp only [Bool.false_eq_true, ↓reduceIte, hband]; rfl
  have hwLe : wB.toNat ≤ 1048576 * 8 := by
    rw [hwNat]; split
    · exact Nat.mul_le_mul_right 8 hnM
    · exact Nat.zero_le _
  have hmLe : mB.toNat ≤ 65 * 1048576 * 8 := by
    rw [hmNat]; split
    · exact hbandLe
    · exact Nat.zero_le _
  have htotLt : 64 + (b.toNat + 1) * n.toNat * 8 + wB.toNat + mB.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hbandLe 64) hwLe) hmLe) (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, hsz, show spc1HdrBytes = 64 from rfl, ← hwNat, ← hmNat,
    Nat.mod_eq_of_lt htotLt]
  have hband' : ((b + (1 : BitVec 64)) * n * (8 : BitVec 64)).toNat =
      (b.toNat + 1) * n.toNat * 8 := hband
  simp only [BitVec.toNat_add, show ((64 : BitVec 64)).toNat = 64 from rfl, hband',
    Nat.mod_add_mod]
  exact Nat.mod_eq_of_lt htotLt

private theorem fcmpLeaf_lt_false_imp_ge {a b : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (h : fcmpLeaf .lt .d a b = false) : f64ValRat b ≤ f64ValRat a := by
  by_cases hlt : f64ValRat a < f64ValRat b
  · have ht := (fcmpLeaf_eq_rat_lt ha hb).mpr hlt; rw [h] at ht; cases ht
  · exact rat_le_of_not_lt hlt

private theorem fcmpLeaf_gt_false_imp_le {a b : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (h : fcmpLeaf .gt .d a b = false) : f64ValRat a ≤ f64ValRat b := by
  by_cases hgt : f64ValRat b < f64ValRat a
  · have ht := (fcmpLeaf_eq_rat_gt ha hb).mpr hgt; rw [h] at ht; cases ht
  · exact rat_le_of_not_lt hgt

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
   fun _ hk => absurd (bv64_toNat_zero ▸ hk) (Nat.not_lt_zero _),
   fun _ _ hk => absurd (bv64_toNat_zero ▸ hk) (Nat.not_lt_zero _),
   fun h => nomatch h⟩

private theorem validateWeightsInv_step_zero {wws : List (BitVec 64)} {n : Nat}
    {hasPos : Bool} {wMin wMax i : BitVec 64}
    (hinv : validateWeightsInv wws n hasPos wMin wMax i)
    (hiLt : i.toNat < n) (hnMax : n ≤ bwenMaxDim)
    (hwiF : f64IsFinite (wws.getD i.toNat 0#64) = true)
    (hwi0 : f64ValRat (wws.getD i.toNat 0#64) = 0) :
    validateWeightsInv wws n hasPos wMin wMax (i + 1) := by
  rcases hinv with ⟨_, hall, hno, hpos⟩
  have hi1 := bv_inc_dim hiLt hnMax
  refine ⟨hi1 ▸ hiLt, fun k hk => ?_, fun hf k hk => ?_, fun ht => ?_⟩
  · rw [hi1] at hk
    by_cases hki : k = i.toNat
    · subst hki; exact ⟨hwiF, hwi0.symm ▸ Rat.le_refl⟩
    · exact hall k (lt_succ_ne hk hki)
  · rw [hi1] at hk
    by_cases hki : k = i.toNat
    · subst hki; exact hwi0
    · exact hno hf k (lt_succ_ne hk hki)
  · obtain ⟨hminF, hmaxF, hminPos, hminMax, hbnd⟩ := hpos ht
    refine ⟨hminF, hmaxF, hminPos, hminMax, fun k hk hwkPos => ?_⟩
    rw [hi1] at hk
    by_cases hki : k = i.toNat
    · subst hki; exact absurd (hwi0 ▸ hwkPos) rat_lt_irrefl
    · exact hbnd k (lt_succ_ne hk hki) hwkPos

private theorem validateWeightsInv_step_firstPos {wws : List (BitVec 64)} {n : Nat}
    {wMin wMax i : BitVec 64}
    (hinv : validateWeightsInv wws n false wMin wMax i)
    (hiLt : i.toNat < n) (hnMax : n ≤ bwenMaxDim)
    (hwiF : f64IsFinite (wws.getD i.toNat 0#64) = true)
    (hwiPos : 0 < f64ValRat (wws.getD i.toNat 0#64)) :
    validateWeightsInv wws n true (wws.getD i.toNat 0#64) (wws.getD i.toNat 0#64) (i + 1) := by
  rcases hinv with ⟨_, hall, hno, _⟩
  have hi1 := bv_inc_dim hiLt hnMax
  refine ⟨hi1 ▸ hiLt, fun k hk => ?_, fun hf => Bool.noConfusion hf, fun _ => ?_⟩
  · rw [hi1] at hk
    by_cases hki : k = i.toNat
    · subst hki; exact ⟨hwiF, rat_le_of_lt hwiPos⟩
    · exact hall k (lt_succ_ne hk hki)
  · refine ⟨hwiF, hwiF, hwiPos, Rat.le_refl, fun k hk hwkPos => ?_⟩
    rw [hi1] at hk
    by_cases hki : k = i.toNat
    · subst hki; exact ⟨Rat.le_refl, Rat.le_refl⟩
    · exact absurd (hno rfl k (lt_succ_ne hk hki) ▸ hwkPos) rat_lt_irrefl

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
  rcases hinv with ⟨_, hall, _, hpos⟩
  obtain ⟨_, _, _, hminMax, hbnd⟩ := hpos rfl
  have hi1 := bv_inc_dim hiLt hnMax
  refine ⟨hi1 ▸ hiLt, fun k hk => ?_, fun hf => Bool.noConfusion hf, fun _ => ?_⟩
  · rw [hi1] at hk
    by_cases hki : k = i.toNat
    · subst hki; exact ⟨hwiF, rat_le_of_lt hwiPos⟩
    · exact hall k (lt_succ_ne hk hki)
  · refine ⟨hminF', hmaxF', hminPos', Rat.le_trans hminLeW hWLeMax, fun k hk hwkPos => ?_⟩
    rw [hi1] at hk
    by_cases hki : k = i.toNat
    · subst hki; exact ⟨hminLeW, hWLeMax⟩
    · obtain ⟨hlo, hhi⟩ := hbnd k (lt_succ_ne hk hki) hwkPos
      exact ⟨Rat.le_trans hminLeOld hlo, Rat.le_trans hhi hOldLeMax⟩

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
  refine ⟨fun k => (hall k.val (hiEq.symm ▸ k.isLt)).1,
    fun k => (hall k.val (hiEq.symm ▸ k.isLt)).2, fun hcc => ?_⟩
  obtain ⟨_, hcapGe1⟩ := hcap hcc
  refine ⟨hcapGe1, fun a b haPos hbPos => ?_⟩
  dsimp only at haPos hbPos ⊢
  cases hasPos with
  | false => exact absurd (hno rfl a.val (hiEq.symm ▸ a.isLt) ▸ haPos) rat_lt_irrefl
  | true =>
    obtain ⟨_, _, _, _, hbnd⟩ := hpos rfl
    have haLeMax := (hbnd a.val (hiEq.symm ▸ a.isLt) haPos).2
    have hMinLeB := (hbnd b.val (hiEq.symm ▸ b.isLt) hbPos).1
    have hmul := Rat.mul_le_mul_of_nonneg_left hMinLeB
      (Rat.le_trans (by decide : (0 : Rat) ≤ 1) hcapGe1)
    exact Rat.le_trans haLeMax (Rat.le_trans (hratio hcc rfl) hmul)

/-! ## 2. `bwen_sc_prob_bytes_size_wp` -/

private theorem prob_bytes_bv_eq_pos {n p ng : BitVec 64}
    (hn1 : 1 ≤ n.toNat) (hnM : n.toNat ≤ bwenMaxDim)
    (hp1 : 1 ≤ p.toNat) (hpM : p.toNat ≤ bwenMaxDim)
    (hngP : ng.toNat ≤ p.toNat) (hngPos : ng.toNat > 0) :
    ((64 : BitVec 64) + n * p * 8 + n * 8 + p * 40 +
      (((ng + 1) * 4 + 7) &&& ~~~7) + ((ng * 4 + 7) &&& ~~~7) + ng * 8) =
    BitVec.ofNat 64 (bwenProbBytesSize n.toNat p.toNat ng.toNat) := by
  have hngM : ng.toNat ≤ bwenMaxDim := Nat.le_trans hngP hpM
  have hsz := bwenProbBytesSize_eq_of_valid hn1 hnM hp1 hpM hngP
  simp only [hngPos, ↓reduceIte] at hsz
  have hng1 : (ng + 1#64).toNat = ng.toNat + 1 :=
    bv64_add1_toNat ng (Nat.lt_of_le_of_lt (Nat.add_le_add_right hngM 1) (by decide))
  have hng1_4 : ((ng + 1#64) * 4#64).toNat = (ng.toNat + 1) * 4 := by
    rw [BitVec.toNat_mul, hng1, show (4#64 : BitVec 64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 4 (Nat.add_le_add_right hngM 1))
        (by decide))]
  have hng_4 : (ng * 4#64).toNat = ng.toNat * 4 := by
    rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 4 hngM) (by decide))]
  have ha1 : (((ng + 1) * 4 + 7) &&& ~~~(7 : BitVec 64)).toNat =
      bwenAlign8 ((ng.toNat + 1) * 4) := by
    have h := bwenAlign8_bv_eq ((ng + 1#64) * 4#64) (hng1_4.symm ▸
      Nat.lt_of_le_of_lt (Nat.add_le_add_right
        (Nat.mul_le_mul_right 4 (Nat.add_le_add_right hngM 1)) 7)
        (by decide : (bwenMaxDim + 1) * 4 + 7 < 2 ^ 64))
    rwa [hng1_4] at h
  have ha2 : ((ng * 4 + 7) &&& ~~~(7 : BitVec 64)).toNat = bwenAlign8 (ng.toNat * 4) := by
    have h := bwenAlign8_bv_eq (ng * 4#64) (hng_4.symm ▸
      Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right 4 hngM) 7)
        (by decide : bwenMaxDim * 4 + 7 < 2 ^ 64))
    rwa [hng_4] at h
  have hlt64 : bwenProbBytesSize n.toNat p.toNat ng.toNat < 2 ^ 64 :=
    Nat.lt_trans (bwenProbBytesSize_lt_2_60 n.toNat p.toNat ng.toNat) (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  rw [hsz] at hlt64 ⊢
  simp only [bwenWireHdrBytes, BitVec.toNat_add, ha1, ha2, BitVec.toNat_mul,
    show (40 : BitVec 64).toNat = 40 from rfl, show (8 : BitVec 64).toNat = 8 from rfl,
    show (64 : BitVec 64).toNat = 64 from rfl, Nat.add_mod_mod, Nat.mod_add_mod, Nat.mod_mul_mod]
  exact Nat.mod_eq_of_lt hlt64

private theorem prob_bytes_bv_eq_zero {n p ng : BitVec 64}
    (hn1 : 1 ≤ n.toNat) (hnM : n.toNat ≤ bwenMaxDim)
    (hp1 : 1 ≤ p.toNat) (hpM : p.toNat ≤ bwenMaxDim)
    (hngP : ng.toNat ≤ p.toNat) (hng0 : ¬(ng.toNat > 0)) :
    ((64 : BitVec 64) + n * p * 8 + n * 8 + p * 40) =
    BitVec.ofNat 64 (bwenProbBytesSize n.toNat p.toNat ng.toNat) := by
  have hsz := bwenProbBytesSize_eq_of_valid hn1 hnM hp1 hpM hngP
  simp only [hng0, ↓reduceIte] at hsz
  have hlt64 : bwenProbBytesSize n.toNat p.toNat ng.toNat < 2 ^ 64 :=
    Nat.lt_trans (bwenProbBytesSize_lt_2_60 n.toNat p.toNat ng.toNat) (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  rw [hsz] at hlt64 ⊢
  simp only [bwenWireHdrBytes, BitVec.toNat_add, BitVec.toNat_mul,
    show (40 : BitVec 64).toNat = 40 from rfl, show (8 : BitVec 64).toNat = 8 from rfl,
    show (64 : BitVec 64).toNat = 64 from rfl, Nat.add_mod_mod, Nat.mod_add_mod, Nat.mod_mul_mod]
  exact Nat.mod_eq_of_lt hlt64

/-- `bwen_sc_prob_bytes_size` computes `bwenProbBytesSize` exactly. -/
public theorem bwen_sc_prob_bytes_size_wp (Γ : Env) :
    ∀ xs m Q X, bwenScProbBytesSizeSpec xs m Q X →
      Func.wp Γ bwen_sc_prob_bytes_size_body xs m Q X := by
  rintro ⟨n, p, ng, ⟨⟩⟩ mem Q X hQ
  dsimp only [Func.wp, bwen_sc_prob_bytes_size_body]
  dsimp only [bwenScProbBytesSizeSpec] at hQ
  sym =>
    fsteps
    · tactic =>
        have h0 : n.toNat = 0 := congrArg BitVec.toNat (by assumption : n = 0#64)
        rw [bwenProbBytesSize_eq_zero_of_bad (Or.inl h0)] at hQ; exact hQ
    · tactic =>
        have h0 : p.toNat = 0 := congrArg BitVec.toNat (by assumption : p = 0#64)
        rw [bwenProbBytesSize_eq_zero_of_bad (Or.inr (Or.inl h0))] at hQ; exact hQ
    · tactic =>
        rw [bwenProbBytesSize_eq_zero_of_bad (Or.inr (Or.inr (Or.inl (by assumption))))] at hQ
        exact hQ
    · tactic =>
        rw [bwenProbBytesSize_eq_zero_of_bad
          (Or.inr (Or.inr (Or.inr (Or.inl (by assumption)))))] at hQ
        exact hQ
    · tactic =>
        rw [bwenProbBytesSize_eq_zero_of_bad
          (Or.inr (Or.inr (Or.inr (Or.inr (by assumption)))))] at hQ
        exact hQ
    · tactic =>
        have hn1 := bv_pos_of_ne0 (x := n) (by assumption)
        have hnp := Nat.mul_le_mul (bv_le_maxDim (x := n) (by assumption))
          (bv_le_maxDim (x := p) (by assumption))
        have hdiv : n * p / n = p := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_udiv, BitVec.toNat_mul,
            Nat.mod_eq_of_lt
              (Nat.lt_of_le_of_lt hnp (by decide : bwenMaxDim * bwenMaxDim < 2 ^ 64))]
          exact Nat.mul_div_cancel_left p.toNat hn1
        exact absurd hdiv (by assumption)
    · tactic =>
        rw [prob_bytes_bv_eq_pos (bv_pos_of_ne0 (x := n) (by assumption))
          (bv_le_maxDim (x := n) (by assumption)) (bv_pos_of_ne0 (x := p) (by assumption))
          (bv_le_maxDim (x := p) (by assumption)) (Nat.le_of_not_lt (by assumption))
          (by assumption)]
        exact hQ
    · tactic =>
        rw [prob_bytes_bv_eq_zero (bv_pos_of_ne0 (x := n) (by assumption))
          (bv_le_maxDim (x := n) (by assumption)) (bv_pos_of_ne0 (x := p) (by assumption))
          (bv_le_maxDim (x := p) (by assumption)) (Nat.le_of_not_lt (by assumption))
          (by assumption)]
        exact hQ

/-! ## 3. `bwen_sc_cond_bytes_size_wp` -/

/-- `bwen_sc_cond_bytes_size` computes `spc1CondBytesSize` exactly. -/
public theorem bwen_sc_cond_bytes_size_wp (Γ : Env) :
    ∀ xs m Q X, bwenScCondBytesSizeSpec xs m Q X →
      Func.wp Γ bwen_sc_cond_bytes_size_body xs m Q X := by
  rintro ⟨n, b, flags, ⟨⟩⟩ mem Q X hQ
  dsimp only [Func.wp, bwen_sc_cond_bytes_size_body]
  dsimp only [bwenScCondBytesSizeSpec] at hQ
  sym =>
    fsteps
    · tactic =>
        have h0 : n.toNat = 0 := congrArg BitVec.toNat (by assumption : n = 0#64)
        rw [spc1CondBytesSize_eq_zero_of_bad (Or.inl h0)] at hQ; exact hQ
    · tactic =>
        rw [spc1CondBytesSize_eq_zero_of_bad (Or.inr (Or.inl (by assumption)))] at hQ; exact hQ
    · tactic =>
        rw [spc1CondBytesSize_eq_zero_of_bad (Or.inr (Or.inr (Or.inl (by assumption))))] at hQ
        exact hQ
    · tactic =>
        rw [spc1CondBytesSize_eq_zero_of_bad
          (Or.inr (Or.inr (Or.inr (Or.inl (by assumption)))))] at hQ
        exact hQ
    · tactic =>
        rw [spc1CondBytesSize_eq_zero_of_bad
          (Or.inr (Or.inr (Or.inr (Or.inr (by assumption)))))] at hQ
        exact hQ
    · tactic =>
        have hwT : spcHasWeights flags = true := bne_iff_ne.mpr (by assumption)
        have hmT : spcHasNormalM flags = true := bne_iff_ne.mpr (by assumption)
        have heq := spc_cond_bv_eq (bv_pos_of_ne0 (x := n) (by assumption))
          (bv_le_maxDim (x := n) (by assumption)) (bv_le_maxBw (x := b) (by assumption))
          (Nat.lt_of_not_le (by assumption)) (by assumption)
          (wB := n * (8 : BitVec 64)) (mB := (b + 1) * n * 8)
          (by rw [hwT]; rfl) (by rw [hmT]; rfl)
        rw [heq]; exact hQ
    · tactic =>
        have hwT : spcHasWeights flags = true := bne_iff_ne.mpr (by assumption)
        have hmF : spcHasNormalM flags = false := bne_eq_false_iff_eq.mpr (by assumption)
        have heq := spc_cond_bv_eq (bv_pos_of_ne0 (x := n) (by assumption))
          (bv_le_maxDim (x := n) (by assumption)) (bv_le_maxBw (x := b) (by assumption))
          (Nat.lt_of_not_le (by assumption)) (by assumption)
          (wB := n * (8 : BitVec 64)) (mB := 0) (by rw [hwT]; rfl) (by rw [hmF]; rfl)
        rw [bv64_add_zero] at heq; rw [heq]; exact hQ
    · tactic =>
        have hwF : spcHasWeights flags = false := bne_eq_false_iff_eq.mpr (by assumption)
        have hmT : spcHasNormalM flags = true := bne_iff_ne.mpr (by assumption)
        have heq := spc_cond_bv_eq (bv_pos_of_ne0 (x := n) (by assumption))
          (bv_le_maxDim (x := n) (by assumption)) (bv_le_maxBw (x := b) (by assumption))
          (Nat.lt_of_not_le (by assumption)) (by assumption)
          (wB := 0) (mB := (b + 1) * n * 8) (by rw [hwF]; rfl) (by rw [hmT]; rfl)
        rw [bv64_add_zero] at heq; rw [heq]; exact hQ
    · tactic =>
        have hwF : spcHasWeights flags = false := bne_eq_false_iff_eq.mpr (by assumption)
        have hmF : spcHasNormalM flags = false := bne_eq_false_iff_eq.mpr (by assumption)
        have heq := spc_cond_bv_eq (bv_pos_of_ne0 (x := n) (by assumption))
          (bv_le_maxDim (x := n) (by assumption)) (bv_le_maxBw (x := b) (by assumption))
          (Nat.lt_of_not_le (by assumption)) (by assumption)
          (wB := 0) (mB := 0) (by rw [hwF]; rfl) (by rw [hmF]; rfl)
        rw [bv64_add_zero, bv64_add_zero] at heq; rw [heq]; exact hQ

/-! ## 4. `bwen_sc_validate_weights_wp` -/

/-- `bwen_sc_validate_weights` certifies `WeightsCapValid` on `w[0..n-1]`. -/
public theorem bwen_sc_validate_weights_wp (Γ : Env)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec) :
    ∀ xs m Q X, bwenScValidateWeightsSpec xs m Q X →
      Func.wp Γ bwen_sc_validate_weights_body xs m Q X := by
  rintro ⟨wPtr, n, flags, capRatio, ⟨⟩⟩ mem Q X ⟨hBad, hGood⟩
  dsimp only [Func.wp, bwen_sc_validate_weights_body]
  sym =>
    fsteps_nogrp
    · tactic => exact Or.inl (by assumption)
    · tactic => exact Or.inr (Or.inl (by assumption))
    · tactic => exact Or.inr (Or.inr (by assumption))
    · ftactic =>
        have hwNe : wPtr ≠ 0#64 := by assumption
        have hn1 := bv_pos_of_ne0 (by assumption : n ≠ 0#64)
        have hnM := bv_le_maxDim (by assumption)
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
              · tactic => exact dec_sub_dim (by assumption) hnM
              · tactic =>
                  have hiLt : i.toNat < n.toNat := by assumption
                  have hhp : hasPos = true := by assumption
                  subst hhp
                  have gwi : wws[i.toNat]'(hLen.symm ▸ hiLt) = wws.getD i.toNat 0#64 :=
                    getElem_eq_getD wws 0#64 (hLen.symm ▸ hiLt) rfl
                  have hwiF : f64IsFinite (wws.getD i.toNat 0#64) = true :=
                    gwi ▸ (f64IsFinite_iff_expMask _).mpr (by assumption)
                  have hwiPos := (fcmpLeaf_gt_zero_iff hwiF).mp (gwi ▸ by assumption)
                  obtain ⟨hminF, hmaxF, _, _, _⟩ := hinv.2.2.2 rfl
                  have hlt := (fcmpLeaf_eq_rat_lt hwiF hminF).mp (gwi ▸ by assumption)
                  have hgt := (fcmpLeaf_eq_rat_gt hwiF hmaxF).mp (gwi ▸ by assumption)
                  rw [gwi]
                  exact validateWeightsInv_step_updPos hinv hiLt hnM hwiF hwiPos hwiF hwiF
                    hwiPos Rat.le_refl (rat_le_of_lt hlt) Rat.le_refl (rat_le_of_lt hgt)
              · tactic => exact dec_sub_dim (by assumption) hnM
              · tactic =>
                  have hiLt : i.toNat < n.toNat := by assumption
                  have hhp : hasPos = true := by assumption
                  subst hhp
                  have gwi : wws[i.toNat]'(hLen.symm ▸ hiLt) = wws.getD i.toNat 0#64 :=
                    getElem_eq_getD wws 0#64 (hLen.symm ▸ hiLt) rfl
                  have hwiF : f64IsFinite (wws.getD i.toNat 0#64) = true :=
                    gwi ▸ (f64IsFinite_iff_expMask _).mpr (by assumption)
                  have hwiPos := (fcmpLeaf_gt_zero_iff hwiF).mp (gwi ▸ by assumption)
                  obtain ⟨hminF, hmaxF, _, _, _⟩ := hinv.2.2.2 rfl
                  have hlt := (fcmpLeaf_eq_rat_lt hwiF hminF).mp (gwi ▸ by assumption)
                  have hle := fcmpLeaf_gt_false_imp_le hwiF hmaxF (gwi ▸ by assumption)
                  rw [gwi]
                  exact validateWeightsInv_step_updPos hinv hiLt hnM hwiF hwiPos hwiF hmaxF
                    hwiPos Rat.le_refl (rat_le_of_lt hlt) hle Rat.le_refl
              · tactic => exact dec_sub_dim (by assumption) hnM
              · tactic =>
                  have hiLt : i.toNat < n.toNat := by assumption
                  have hhp : hasPos = true := by assumption
                  subst hhp
                  have gwi : wws[i.toNat]'(hLen.symm ▸ hiLt) = wws.getD i.toNat 0#64 :=
                    getElem_eq_getD wws 0#64 (hLen.symm ▸ hiLt) rfl
                  have hwiF : f64IsFinite (wws.getD i.toNat 0#64) = true :=
                    gwi ▸ (f64IsFinite_iff_expMask _).mpr (by assumption)
                  have hwiPos := (fcmpLeaf_gt_zero_iff hwiF).mp (gwi ▸ by assumption)
                  obtain ⟨hminF, hmaxF, hminPos, _, _⟩ := hinv.2.2.2 rfl
                  have hge := fcmpLeaf_lt_false_imp_ge hwiF hminF (gwi ▸ by assumption)
                  have hgt := (fcmpLeaf_eq_rat_gt hwiF hmaxF).mp (gwi ▸ by assumption)
                  rw [gwi]
                  exact validateWeightsInv_step_updPos hinv hiLt hnM hwiF hwiPos hminF hwiF
                    hminPos hge Rat.le_refl Rat.le_refl (rat_le_of_lt hgt)
              · tactic => exact dec_sub_dim (by assumption) hnM
              · tactic =>
                  have hiLt : i.toNat < n.toNat := by assumption
                  have hhp : hasPos = true := by assumption
                  subst hhp
                  have gwi : wws[i.toNat]'(hLen.symm ▸ hiLt) = wws.getD i.toNat 0#64 :=
                    getElem_eq_getD wws 0#64 (hLen.symm ▸ hiLt) rfl
                  have hwiF : f64IsFinite (wws.getD i.toNat 0#64) = true :=
                    gwi ▸ (f64IsFinite_iff_expMask _).mpr (by assumption)
                  have hwiPos := (fcmpLeaf_gt_zero_iff hwiF).mp (gwi ▸ by assumption)
                  obtain ⟨hminF, hmaxF, hminPos, _, _⟩ := hinv.2.2.2 rfl
                  have hge := fcmpLeaf_lt_false_imp_ge hwiF hminF (gwi ▸ by assumption)
                  have hle := fcmpLeaf_gt_false_imp_le hwiF hmaxF (gwi ▸ by assumption)
                  exact validateWeightsInv_step_updPos hinv hiLt hnM hwiF hwiPos hminF hmaxF
                    hminPos hge Rat.le_refl hle Rat.le_refl
              · tactic => exact dec_sub_dim (by assumption) hnM
              · tactic =>
                  have hiLt : i.toNat < n.toNat := by assumption
                  have hhp : hasPos = false := by assumption
                  subst hhp
                  have gwi : wws[i.toNat]'(hLen.symm ▸ hiLt) = wws.getD i.toNat 0#64 :=
                    getElem_eq_getD wws 0#64 (hLen.symm ▸ hiLt) rfl
                  have hwiF : f64IsFinite (wws.getD i.toNat 0#64) = true :=
                    gwi ▸ (f64IsFinite_iff_expMask _).mpr (by assumption)
                  have hwiPos := (fcmpLeaf_gt_zero_iff hwiF).mp (gwi ▸ by assumption)
                  rw [gwi]
                  exact validateWeightsInv_step_firstPos hinv hiLt hnM hwiF hwiPos
              · tactic => exact dec_sub_dim (by assumption) hnM
              · tactic =>
                  have hiLt : i.toNat < n.toNat := by assumption
                  have gwi : wws[i.toNat]'(hLen.symm ▸ hiLt) = wws.getD i.toNat 0#64 :=
                    getElem_eq_getD wws 0#64 (hLen.symm ▸ hiLt) rfl
                  have hwiF : f64IsFinite (wws.getD i.toNat 0#64) = true :=
                    gwi ▸ (f64IsFinite_iff_expMask _).mpr (by assumption)
                  have hwiNN := (fcmpLeaf_ge_zero_iff hwiF).mp (gwi ▸ by assumption)
                  have hwiLe : f64ValRat (wws.getD i.toNat 0#64) ≤ 0 := by
                    have := fcmpLeaf_gt_false_imp_le hwiF f64IsFinite_zero (gwi ▸ by assumption)
                    rwa [f64ValRat_zero] at this
                  exact validateWeightsInv_step_zero hinv hiLt hnM hwiF
                    (Rat.le_antisymm hwiLe hwiNN)
              · tactic => exact hFalse
              · tactic => exact hFalse
              · fcall hMulLo; rename_i lim hlim
                fsteps
                · tactic =>
                    have hiEq := eq_of_le_not_lt hinv.1 (by assumption)
                    have hhp : hasPos = true := by assumption
                    have hlimF := (f64IsFinite_iff_expMask lim).mpr (by assumption)
                    obtain ⟨_, _, hlimLe⟩ := hlim hlimF
                    obtain ⟨_, hmaxF, _, _, _⟩ := hinv.2.2.2 hhp
                    have hmaxLim := (fcmpLeaf_eq_rat_le hmaxF hlimF).mp (by assumption)
                    exact hPost true fun _ =>
                      weightsCapValid_of_inv hinv hiEq hCap fun _ _ =>
                        Rat.le_trans hmaxLim hlimLe
                · tactic => exact hFalse
                · tactic => exact hFalse
              · tactic =>
                  have hiEq := eq_of_le_not_lt hinv.1 (by assumption)
                  have hhp : hasPos = false := by assumption
                  exact hPost true fun _ =>
                    weightsCapValid_of_inv hinv hiEq hCap fun _ h => by rw [hhp] at h; cases h
              · tactic =>
                  have hiEq := eq_of_le_not_lt hinv.1 (by assumption)
                  have hccF : spcHasCheckCap flags = false :=
                    bne_eq_false_iff_eq.mpr (by assumption)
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
