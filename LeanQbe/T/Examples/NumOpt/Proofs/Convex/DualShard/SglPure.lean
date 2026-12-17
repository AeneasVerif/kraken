/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Helpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.SliceAndElitist
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.GroupConjHiCases
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualShard.SglPure`: Pure Group-SGL Evaluator WP Proof (`<= std3`)

Verifies `bwen_ds_sgl_pure_eval` (`bwen_dual_shard.h`) with complete formal soundness.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk false
set_option framecalc.normIdx false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualShard.SglPure

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.DualShard
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.GroupConjHiCases
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Helpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.SliceAndElitist
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf

/-! ## 1. Pure Arithmetic, List, `Rat`, & Group-SGL Helpers -/

private theorem dim_lt_58 {x : BitVec 64} (h : x.toNat ≤ bwenMaxDim) : x.toNat < 2 ^ 58 :=
  Nat.lt_of_le_of_lt h (by decide)

private theorem bv64_add1_of_lt {x : BitVec 64} {u : Nat} (hlt : x.toNat < u)
    (hu : u ≤ bwenMaxDim) : (x + 1).toNat = x.toNat + 1 :=
  bv64_add1_toNat x (Nat.lt_of_le_of_lt (Nat.le_trans hlt hu) (by decide))

private theorem bv64_add_of_le {a b : BitVec 64} {u : Nat} (hle : a.toNat + b.toNat ≤ u)
    (hu : u ≤ bwenMaxDim) : (a + b).toNat = a.toNat + b.toNat :=
  bv64_add_toNat a b (Nat.lt_of_le_of_lt (Nat.le_trans hle hu) (by decide))

private theorem bv64_add4_of_lt {x : BitVec 64} {u : Nat} (hlt : x.toNat < u)
    (hu : u ≤ bwenMaxDim) : (x + 4#64).toNat = x.toNat + 4 :=
  bv64_add_toNat x 4#64
    (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans (Nat.le_of_lt hlt) hu) 4) (by decide))

private theorem eq_of_le_not_lt {a b : Nat} (h1 : a ≤ b) (h2 : ¬a < b) : a = b :=
  Nat.le_antisymm h1 (Nat.le_of_not_lt h2)

private theorem lt_of_lt_succ_ne {a b : Nat} (h1 : a < b + 1) (h2 : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h1) h2

private theorem col_slice_len {xs : List (BitVec 64)} {n p j c : Nat}
    (hxL : xs.length = n * p) (hjc : j + c ≤ p) :
    ((xs.drop (j * n)).take (c * n)).length = c * n := by
  have hmul : (j + c) * n ≤ p * n := Nat.mul_le_mul_right n hjc
  rw [Nat.add_mul, Nat.mul_comm p n, ← hxL] at hmul
  rw [List.length_take, List.length_drop, Nat.min_eq_left (Nat.le_sub_of_add_le' hmul)]

private theorem col1_slice_len {xs : List (BitVec 64)} {n p j : Nat}
    (hxL : xs.length = n * p) (hj : j < p) :
    ((xs.drop (j * n)).take n).length = n := by
  have h := col_slice_len (c := 1) hxL (Nat.succ_le_of_lt hj)
  rwa [Nat.one_mul] at h

private theorem dot_drop_take_eq {xWs thetaWs : List (BitVec 64)} {n j : Nat} :
    dot (fun i : Fin n => f64ValRat (((xWs.drop (j * n)).take n).getD i.val 0#64))
      (fun i : Fin n => f64ValRat (thetaWs.getD i.val 0#64)) =
    dot (fun i : Fin n => f64ValRat (xWs.getD (j * n + i.val) 0#64))
      (fun i : Fin n => f64ValRat (thetaWs.getD i.val 0#64)) := by
  dsimp only [dot]
  refine finSum_congr fun i => ?_
  have h1 : ((xWs.drop (j * n)).take n).getD i.val 0#64 = xWs.getD (j * n + i.val) 0#64 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt i.isLt, List.getElem?_drop]; rfl
  rw [h1]

private theorem finSum_eq_of_dim {m1 m2 : Nat} (hm : m1 = m2)
    (f1 : Fin m1 → Rat) (f2 : Fin m2 → Rat)
    (hall : ∀ k (h1 : k < m1) (h2 : k < m2), f1 ⟨k, h1⟩ = f2 ⟨k, h2⟩) :
    finSum f1 = finSum f2 := by
  subst hm; exact finSum_congr fun i => hall i.val i.isLt i.isLt

private theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)

private theorem rat_neg_nonneg {a : Rat} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := Rat.neg_le_neg h; rwa [Rat.neg_zero] at h1

private theorem rat_neg_le_zero {a : Rat} (h : 0 ≤ a) : -a ≤ 0 := by
  have h1 := Rat.neg_le_neg h; rwa [Rat.neg_zero] at h1

private theorem rat_sub_nonneg {a b : Rat} (h : b ≤ a) : 0 ≤ a - b := by
  have h1 := Rat.add_le_add_right (c := -b).mpr h
  rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1

private theorem rat_add_nonpos {a b : Rat} (h : a ≤ -b) : a + b ≤ 0 := by
  have h1 := Rat.add_le_add_right (c := b).mpr h
  rwa [Rat.neg_add_cancel] at h1

private theorem ratSoftAsym_abs_le {lp ln v s : Rat}
    (hs0 : 0 ≤ s) (hp : v - lp ≤ s) (hn : -v - ln ≤ s) :
    (ratSoftAsym lp ln v).abs ≤ s := by
  dsimp only [ratSoftAsym]
  by_cases hgt : lp < v
  · simp only [hgt, ↓reduceIte, rat_abs_eq, rat_sub_nonneg (Rat.le_of_lt hgt)]
    exact hp
  · by_cases hlt : v < -ln
    · simp only [hgt, hlt, ↓reduceIte, rat_abs_eq]
      have hle : v + ln ≤ 0 := rat_add_nonpos (Rat.le_of_lt hlt)
      by_cases h0 : 0 ≤ v + ln
      · simp only [h0, ↓reduceIte]; exact Rat.le_trans hle hs0
      · simp only [h0, ↓reduceIte]; rw [Rat.neg_add, ← Rat.sub_eq_add_neg]; exact hn
    · simp only [hgt, hlt, ↓reduceIte]; exact hs0

private theorem ratSoftAsym_sub_bounds {lp ln v : Rat} (hlp : 0 ≤ lp) (hln : 0 ≤ ln) :
    -ln ≤ v - ratSoftAsym lp ln v ∧ v - ratSoftAsym lp ln v ≤ lp := by
  dsimp only [ratSoftAsym]
  by_cases hgt : lp < v
  · simp only [hgt, ↓reduceIte]
    have heq : v - (v - lp) = lp := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg,
        ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
    rw [heq]; exact ⟨Rat.le_trans (rat_neg_le_zero hln) hlp, Rat.le_refl⟩
  · by_cases hlt : v < -ln
    · simp only [hgt, hlt, ↓reduceIte]
      have heq : v - (v + ln) = -ln := by
        rw [Rat.sub_eq_add_neg, Rat.neg_add, ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
      rw [heq]; exact ⟨Rat.le_refl, Rat.le_trans (rat_neg_le_zero hln) hlp⟩
    · simp only [hgt, hlt, ↓reduceIte]
      rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
      exact ⟨Rat.not_lt.mp hlt, Rat.not_lt.mp hgt⟩

private theorem rat_mul_le_penCoord {lp ln rho d : Rat}
    (hlp : 0 ≤ lp) (hln : 0 ≤ ln) (hrho : 0 ≤ rho)
    (hd1 : -ln ≤ d) (hd2 : d ≤ lp) (z : Rat) :
    d * z ≤ lp * ratPosPart z + ln * ratNegPart z + (rho / 2) * ratSq z + 0 := by
  have hrho_nn : 0 ≤ (rho / 2) * ratSq z :=
    Rat.mul_nonneg (rat_div_nonneg hrho (by decide)) (ratSq_nonneg z)
  rw [Rat.add_zero]
  have hcore : d * z ≤ lp * ratPosPart z + ln * ratNegPart z := by
    by_cases hz : 0 ≤ z
    · have h1 := Rat.mul_le_mul_of_nonneg_right hd2 hz
      have h2 := Rat.mul_nonneg hln (rat_negPart_nonneg z)
      dsimp only [ratPosPart]; simp only [hz, ↓reduceIte]
      have h3 := rat_add_le_add (Rat.le_refl (a := lp * z)) h2
      rw [Rat.add_zero] at h3; exact Rat.le_trans h1 h3
    · have hzle : z ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hz)
      have hnz : 0 ≤ -z := rat_neg_nonneg hzle
      have hnd : -d ≤ ln := by have h := Rat.neg_le_neg hd1; rwa [Rat.neg_neg] at h
      have h1 : d * z ≤ ln * (-z) := by
        have h := Rat.mul_le_mul_of_nonneg_right hnd hnz
        rwa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at h
      have h2 := Rat.mul_nonneg hlp (rat_posPart_nonneg z)
      dsimp only [ratNegPart]; simp only [hzle, ↓reduceIte]
      have h3 := rat_add_le_add h2 (Rat.le_refl (a := ln * (-z)))
      rw [Rat.zero_add] at h3; exact Rat.le_trans h1 h3
  have h4 := rat_add_le_add (Rat.le_refl (a := lp * ratPosPart z + ln * ratNegPart z)) hrho_nn
  rw [Rat.add_zero] at h4; exact Rat.le_trans hcore h4

private theorem groupSgl_pure_blockConj_ds (P : UnifiedProb) (g : Fin P.effNg)
    (v : RVec P.p) {s : RVec P.p} {sqHi normHi : Rat}
    (hkind : P.gKind g = .groupSgl)
    (hsNN : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g → 0 ≤ s j)
    (hsBd : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g →
      v j - P.lamPos j ≤ s j ∧ -v j - P.lamNeg j ≤ s j)
    (hsq : rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (s j)) ≤ sqHi)
    (hnormNN : 0 ≤ normHi) (hnormSq : sqHi ≤ ratSq normHi)
    (hnormLe : normHi ≤ P.gWeight g) :
    P.BlockConjBound g v 0 := by
  let u : RVec P.p := fun j => ratSoftAsym (P.lamPos j) (P.lamNeg j) (v j)
  have huLe : rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (u j)) ≤ ratSq (P.gWeight g) := by
    have hpt : rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (u j)) ≤
        rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (s j)) := by
      dsimp only [rangeSum]
      refine finSum_le fun j => ?_
      split
      · rename_i hlt
        have ⟨hp, hn⟩ := hsBd j hlt.1 hlt.2
        have hle := ratSoftAsym_abs_le (hsNN j hlt.1 hlt.2) hp hn
        have hsq' := ratSq_le_of_le_nonneg (rat_abs_nonneg (u j)) hle
        rwa [rat_abs_sq (u j)] at hsq'
      · exact Rat.le_refl
    exact Rat.le_trans hpt
      (Rat.le_trans hsq (Rat.le_trans hnormSq (ratSq_le_of_le_nonneg hnormNN hnormLe)))
  have h0sum : rangeSum (p := P.p) (P.g0 g) (P.g1 g) (fun _ => (0 : Rat)) = 0 := by
    dsimp only [rangeSum]
    rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by split <;> rfl), finSum_zero]
  exact groupSgl_infconv_blockConj P g v u (fun _ => 0) hkind huLe
    (fun j _ _ z _ _ =>
      have hvu := ratSoftAsym_sub_bounds (v := v j) (P.hlamPos j) (P.hlamNeg j)
      rat_mul_le_penCoord (P.hlamPos j) (P.hlamNeg j) (P.hrho j) hvu.1 hvu.2 z)
    (by rw [h0sum]; exact Rat.le_refl)

/-! ## 2. Shared Private Invariants, Pure Steps, & Cell-Focused Framing Helpers -/

private def SglSqInv (ps : BwenProbStruct) (pb : ProbBufs) (thetaWs : List (BitVec 64))
    (g0 hi : Nat) (sq : BitVec 64) : Prop :=
  f64IsFinite sq = true →
    ∀ (P : UnifiedProb), ValidatedProb ps pb P →
      ∃ sVec : RVec P.p,
        rangeSum g0 hi (fun c => ratSq (sVec c)) ≤ f64ValRat sq ∧
        ∀ c : Fin P.p, g0 ≤ c.val → c.val < hi →
          let v := P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) c
          0 ≤ sVec c ∧ v - P.lamPos c ≤ sVec c ∧ -v - P.lamNeg c ≤ sVec c

private theorem sglSqInv_empty (ps : BwenProbStruct) (pb : ProbBufs) (thetaWs : List (BitVec 64))
    (g0 : Nat) : SglSqInv ps pb thetaWs g0 g0 0#64 :=
  fun _ P _ => ⟨fun _ => 0,
    by rw [rangeSum_empty, f64ValRat_zero]; exact Rat.le_refl,
    fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩

private def DsSoftOk (pb : ProbBufs) (idx : Nat) (vLo vHi sj : BitVec 64) : Prop :=
  f64IsFinite sj = true →
    0 ≤ f64ValRat sj ∧
    ∀ v : Rat, f64ValRat vLo ≤ v → v ≤ f64ValRat vHi →
      v - f64ValRat (pb.lpWs.getD idx 0#64) ≤ f64ValRat sj ∧
      -v - f64ValRat (pb.lnWs.getD idx 0#64) ≤ f64ValRat sj

private theorem dsSoftOk_of_sub_hi {pb : ProbBufs} {idx : Nat} {vLo vHi sp sn m1 m2 : BitVec 64}
    (hloLeHi : f64ValRat vLo ≤ f64ValRat vHi)
    (hlpLt : idx < pb.lpWs.length) (hlnLt : idx < pb.lnWs.length)
    (hsp : f64IsFinite sp = true →
      f64IsFinite vHi = true ∧ f64IsFinite (pb.lpWs[idx]'hlpLt) = true ∧
      f64ValRat vHi - f64ValRat (pb.lpWs[idx]'hlpLt) ≤ f64ValRat sp)
    (hsn : f64IsFinite sn = true →
      f64IsFinite (vLo ^^^ 0x8000000000000000#64) = true ∧
      f64IsFinite (pb.lnWs[idx]'hlnLt) = true ∧
      f64ValRat (vLo ^^^ 0x8000000000000000#64) - f64ValRat (pb.lnWs[idx]'hlnLt) ≤ f64ValRat sn)
    (hspMask : (sp &&& 0x7FF0000000000000#64) ≠ 0x7FF0000000000000#64)
    (hsnMask : (sn &&& 0x7FF0000000000000#64) ≠ 0x7FF0000000000000#64)
    (hm1 : m1 = if fcmpLeaf .gt .d sp sn = true then sp else sn)
    (hm2 : m2 = if fcmpLeaf .gt .d 0#64 m1 = true then 0#64 else m1) :
    DsSoftOk pb idx vLo vHi m2 := by
  intro _
  have hspF : f64IsFinite sp = true := (f64IsFinite_iff_expMask sp).mpr hspMask
  have hsnF : f64IsFinite sn = true := (f64IsFinite_iff_expMask sn).mpr hsnMask
  rw [getElem_eq_getD _ 0#64 hlpLt rfl] at hsp
  rw [getElem_eq_getD _ 0#64 hlnLt rfl] at hsn
  exact ⟨(ds_soft_hi_bounds (v := f64ValRat vLo) Rat.le_refl hloLeHi hsp hsn hspF hsnF hm1 hm2).2.1,
    fun v hv1 hv2 => (ds_soft_hi_bounds hv1 hv2 hsp hsn hspF hsnF hm1 hm2).2.2⟩

private theorem sglSqInv_step {ps : BwenProbStruct} {pb : ProbBufs} {thetaWs : List (BitVec 64)}
    {g0 idx : Nat} {sqPrev vLo vHi sj sj2 sqNext : BitVec 64}
    (hg0Idx : g0 ≤ idx) (hidxP : idx < ps.p.toNat)
    (hSqPrev : SglSqInv ps pb thetaWs g0 idx sqPrev)
    (hEncLo : f64ValRat vLo ≤
      dot (fun i : Fin ps.n.toNat => f64ValRat (pb.xWs.getD (idx * ps.n.toNat + i.val) 0#64))
        (fun i : Fin ps.n.toNat => f64ValRat (thetaWs.getD i.val 0#64)))
    (hEncHi : dot (fun i : Fin ps.n.toNat =>
        f64ValRat (pb.xWs.getD (idx * ps.n.toNat + i.val) 0#64))
      (fun i : Fin ps.n.toNat => f64ValRat (thetaWs.getD i.val 0#64)) ≤ f64ValRat vHi)
    (hsjMask : (sj &&& 0x7FF0000000000000#64) ≠ 0x7FF0000000000000#64)
    (hsjBd : DsSoftOk pb idx vLo vHi sj)
    (hSj2 : f64IsFinite sj2 = true →
      f64IsFinite sj = true ∧ f64IsFinite sj = true ∧
      f64ValRat sj * f64ValRat sj ≤ f64ValRat sj2)
    (hSqNext : f64IsFinite sqNext = true →
      f64IsFinite sqPrev = true ∧ f64IsFinite sj2 = true ∧
      f64ValRat sqPrev + f64ValRat sj2 ≤ f64ValRat sqNext) :
    SglSqInv ps pb thetaWs g0 (idx + 1) sqNext := by
  have hsjF : f64IsFinite sj = true := (f64IsFinite_iff_expMask sj).mpr hsjMask
  intro hSNF P hVal
  obtain ⟨hsqKF, hsj2F, haddLe⟩ := hSqNext hSNF
  obtain ⟨_, _, hmulLe⟩ := hSj2 hsj2F
  obtain ⟨sPrev, hsumP, hbdP⟩ := hSqPrev hsqKF P hVal
  have hPn := hVal.1; have hPp := hVal.2.1
  have hX := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let sNext : RVec P.p := fun c => if c.val = idx then f64ValRat sj else sPrev c
  refine ⟨sNext, ?_, fun c hc1 hc2 => ?_⟩
  · have hst := rangeSum_update (p := P.p) (g0 := g0) (j := idx)
      hg0Idx (hPp ▸ hidxP) (fun c => ratSq (sPrev c)) (ratSq (f64ValRat sj))
    have hcongr : rangeSum g0 (idx + 1) (fun c => ratSq (sNext c)) =
        rangeSum g0 (idx + 1) (fun c => if c.val = idx then ratSq (f64ValRat sj)
          else ratSq (sPrev c)) :=
      rangeSum_congr fun c _ _ => by dsimp only [sNext]; split <;> rfl
    have hsqLe : ratSq (f64ValRat sj) ≤ f64ValRat sj2 := hmulLe
    rw [hcongr, hst]
    exact Rat.le_trans (rat_add_le_add hsumP hsqLe) haddLe
  · dsimp only [sNext]
    by_cases heq : c.val = idx
    · simp only [heq, ↓reduceIte]
      have hCc := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c
      have hdotEq : dot (fun i : Fin ps.n.toNat =>
          f64ValRat (pb.xWs.getD (idx * ps.n.toNat + i.val) 0#64))
          (fun i : Fin ps.n.toNat => f64ValRat (thetaWs.getD i.val 0#64)) =
          P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) c := by
        dsimp only [dot, UnifiedProb.xtVec, UnifiedProb.col]
        refine finSum_eq_of_dim hPn _ _ fun i _ hi2 => ?_
        dsimp only; rw [hPn, ← heq, (hX ⟨i, hi2⟩ c).2]
      have hbd2 := (hsjBd hsjF).2 _ (hdotEq ▸ hEncLo) (hdotEq ▸ hEncHi)
      rw [← heq, hCc.2.1, hCc.2.2.2.1] at hbd2
      exact ⟨(hsjBd hsjF).1, hbd2.1, hbd2.2⟩
    · simp only [heq, ↓reduceIte]
      exact hbdP c hc1 (lt_of_lt_succ_ne hc2 heq)

private theorem sgl_blockConj_of_norm
    {ps : BwenProbStruct} {pb : ProbBufs} {thetaWs : List (BitVec 64)}
    {g0 g1 gw sq j norm : BitVec 64}
    (hgwF : f64IsFinite gw = true) (hjEq : j.toNat = g1.toNat)
    (hSq : SglSqInv ps pb thetaWs g0.toNat j.toNat sq)
    (hNorm : f64IsFinite norm = true →
      f64IsFinite sq = true ∧ 0 ≤ f64ValRat sq ∧ 0 ≤ f64ValRat norm ∧
      f64ValRat sq ≤ ratSq (f64ValRat norm))
    (hMask : (norm &&& 0x7FF0000000000000#64) ≠ 0x7FF0000000000000#64)
    (hCmp : fcmpLeaf .le .d norm gw = true) :
    ∀ (P : UnifiedProb), ValidatedProb ps pb P →
      ∀ (g : Fin P.effNg), P.g0 g = g0.toNat → P.g1 g = g1.toNat →
        P.gKind g = .groupSgl → P.gWeight g = f64ValRat gw →
        P.BlockConjBound g (P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64))) 0 := by
  have hnormF : f64IsFinite norm = true := (f64IsFinite_iff_expMask norm).mpr hMask
  have hnormLe : f64ValRat norm ≤ f64ValRat gw := (fcmpLeaf_eq_rat_le hnormF hgwF).mp hCmp
  obtain ⟨hsqF, _, hnormNN, hnormSq⟩ := hNorm hnormF
  intro P hVal gF hg0E hg1E hkdE hgwE
  obtain ⟨sVec, hsumS, hbdS⟩ := hSq hsqF P hVal
  rw [hjEq, ← hg0E, ← hg1E] at hsumS hbdS
  exact groupSgl_pure_blockConj_ds P gF _ hkdE
    (fun c h1 h2 => (hbdS c h1 h2).1) (fun c h1 h2 => (hbdS c h1 h2).2)
    hsumS hnormNN hnormSq (hgwE ▸ hnormLe)

private def DsStateOk (out0 out : BwenDsOutStruct) (ab0 ab : DsAuxBufs) : Prop :=
  DsOutMetaEq out out0 ∧ out.partial_reg_hi = out0.partial_reg_hi ∧
  ab.s4Ws.length = 4 ∧ ab.a2Ws.length = 4 ∧
  ab.vloWs.length = ab0.vloWs.length ∧ ab.vhiWs.length = ab0.vhiWs.length ∧
  ab.cnWs.length = ab0.cnWs.length ∧ ab.scrBs = ab0.scrBs

private def SglState (probPtr thetaPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (thetaWs : List (BitVec 64))
    (out0 : BwenDsOutStruct) (ab0 : DsAuxBufs) (R : Mem 64 → Prop)
    (out : BwenDsOutStruct) (ab : DsAuxBufs) (m : Mem 64) : Prop :=
  DsStateOk out0 out ab0 ab ∧
  (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
    BwenDsOutMem outPtr out ⋆ DsAuxMem out0 ab ⋆ R) m

section FocusHelpers

variable {probPtr thetaPtr outPtr : BitVec 64}
variable {ps : BwenProbStruct} {pb : ProbBufs} {thetaWs : List (BitVec 64)}
variable {out0 out : BwenDsOutStruct} {ab0 ab : DsAuxBufs} {R : Mem 64 → Prop} {m : Mem 64}

private theorem sgl_focus_entry
    (hm : (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
      BwenDsOutMem outPtr out0 ⋆ DsAuxMem out0 ab0 ⋆ R) m) :
    ∃ F : Mem 64 → Prop,
      (cell64 probPtr ps.n ⋆ cell64 (outPtr + 88#64) out0.pS4 ⋆
       cell64 (outPtr + 96#64) out0.pA2_4 ⋆ F) m := by
  dsimp only [ProbMem, BwenProbMem, BwenDsOutMem] at hm
  rw [array64_split_head (p := probPtr) (xs := ps.toWords) (show 1 ≤ 13 from by decide),
      array64_cell_out outPtr out0.toWords 11 (show 11 < 21 from by decide),
      array64_split_head (p := outPtr + 96#64) (xs := out0.toWords.drop 12)
        (show 1 ≤ 9 from by decide)] at hm
  exact ⟨_, fperm% hm⟩

private theorem sgl_focus_pX
    (h : SglState probPtr thetaPtr outPtr ps pb thetaWs out0 ab0 R out ab m) :
    ∃ F : Mem 64 → Prop, (cell64 (probPtr + 24#64) ps.pX ⋆ F) m := by
  have hm := h.2
  dsimp only [ProbMem, BwenProbMem] at hm
  rw [array64_cell_out probPtr ps.toWords 3 (show 3 < 13 from by decide)] at hm
  exact ⟨_, fperm% hm⟩

private theorem sgl_focus_errCode
    (h : SglState probPtr thetaPtr outPtr ps pb thetaWs out0 ab0 R out ab m) :
    ∃ F : Mem 64 → Prop, (cell64 (outPtr + 160#64) out.errCode ⋆ F) m ∧
      ∀ v m', (cell64 (outPtr + 160#64) v ⋆ F) m' →
        (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
          BwenDsOutMem outPtr { out with errCode := v } ⋆
          DsAuxMem { out with errCode := v } ab ⋆ R) m' := by
  rcases h with ⟨hst, hm⟩
  dsimp only [BwenDsOutMem] at hm
  rw [array64_cell_out outPtr out.toWords 20 (show 20 < 21 from by decide)] at hm
  refine ⟨_, fperm% hm, fun v m' hm' => ?_⟩
  have hset : out.toWords.set 20 v = ({ out with errCode := v } : BwenDsOutStruct).toWords := rfl
  rw [dsAuxMem_eq_of_meta (out1 := { out with errCode := v }) ab hst.1]
  dsimp only [BwenDsOutMem]
  rw [← hset, ← array64_cell_in outPtr out.toWords 20 v (show 20 < 21 from by decide)]
  exact fperm% hm'

private theorem sgl_focus_partialConj
    (h : SglState probPtr thetaPtr outPtr ps pb thetaWs out0 ab0 R out ab m) :
    ∃ F : Mem 64 → Prop, (cell64 (outPtr + 72#64) out.partial_conj_hi ⋆ F) m ∧
      ∀ v m', (cell64 (outPtr + 72#64) v ⋆ F) m' →
        (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
          BwenDsOutMem outPtr { out with partial_conj_hi := v } ⋆
          DsAuxMem { out with partial_conj_hi := v } ab ⋆ R) m' := by
  rcases h with ⟨hst, hm⟩
  dsimp only [BwenDsOutMem] at hm
  rw [array64_cell_out outPtr out.toWords 9 (show 9 < 21 from by decide)] at hm
  refine ⟨_, fperm% hm, fun v m' hm' => ?_⟩
  have hset : out.toWords.set 9 v =
      ({ out with partial_conj_hi := v } : BwenDsOutStruct).toWords := rfl
  rw [dsAuxMem_eq_of_meta (out1 := { out with partial_conj_hi := v }) ab hst.1]
  dsimp only [BwenDsOutMem]
  rw [← hset, ← array64_cell_in outPtr out.toWords 9 v (show 9 < 21 from by decide)]
  exact fperm% hm'

private theorem sgl_focus_soft
    (h : SglState probPtr thetaPtr outPtr ps pb thetaWs out0 ab0 R out ab m) :
    ∃ F : Mem 64 → Prop,
      (cell64 (probPtr + 40#64) ps.pLamPos ⋆ cell64 (probPtr + 48#64) ps.pLamNeg ⋆
       array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
       cell64 (outPtr + 32#64) out.tmp_lo ⋆ cell64 (outPtr + 40#64) out.tmp_hi ⋆
       cell64 (outPtr + 160#64) out.errCode ⋆ F) m ∧
      ∀ v m',
        (cell64 (probPtr + 40#64) ps.pLamPos ⋆ cell64 (probPtr + 48#64) ps.pLamNeg ⋆
         array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
         cell64 (outPtr + 32#64) out.tmp_lo ⋆ cell64 (outPtr + 40#64) out.tmp_hi ⋆
         cell64 (outPtr + 160#64) v ⋆ F) m' →
        (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
          BwenDsOutMem outPtr { out with errCode := v } ⋆
          DsAuxMem { out with errCode := v } ab ⋆ R) m' := by
  rcases h with ⟨hst, hm⟩
  dsimp only [ProbMem, BwenProbMem, BwenDsOutMem] at hm
  rw [array64_cell_out probPtr ps.toWords 5 (show 5 < 13 from by decide),
      array64_split_head (p := probPtr + 48#64) (xs := ps.toWords.drop 6)
        (show 1 ≤ 7 from by decide),
      array64_cell_out outPtr out.toWords 20 (show 20 < 21 from by decide),
      array64_cell_out outPtr (out.toWords.take 20) 4 (show 4 < 20 from by decide),
      array64_split_head (p := outPtr + 40#64) (xs := (out.toWords.take 20).drop 5)
        (show 1 ≤ 15 from by decide)] at hm
  refine ⟨_, fperm% hm, fun v m' hm' => ?_⟩
  have hset : out.toWords.set 20 v = ({ out with errCode := v } : BwenDsOutStruct).toWords := rfl
  rw [dsAuxMem_eq_of_meta (out1 := { out with errCode := v }) ab hst.1]
  dsimp only [ProbMem, BwenProbMem, BwenDsOutMem]
  rw [array64_cell_out probPtr ps.toWords 5 (show 5 < 13 from by decide),
      array64_split_head (p := probPtr + 48#64) (xs := ps.toWords.drop 6)
        (show 1 ≤ 7 from by decide),
      ← hset, ← array64_cell_in outPtr out.toWords 20 v (show 20 < 21 from by decide),
      array64_cell_out outPtr (out.toWords.take 20) 4 (show 4 < 20 from by decide),
      array64_split_head (p := outPtr + 40#64) (xs := (out.toWords.take 20).drop 5)
        (show 1 ≤ 15 from by decide)]
  exact fperm% hm'

private theorem sgl_focus_cache_null
    (h : SglState probPtr thetaPtr outPtr ps pb thetaWs out0 ab0 R out ab m) :
    ∃ F : Mem 64 → Prop, (cell64 (outPtr + 104#64) out.pCacheVlo ⋆ F) m := by
  have hm := h.2
  dsimp only [BwenDsOutMem] at hm
  rw [array64_cell_out outPtr out.toWords 13 (show 13 < 21 from by decide)] at hm
  exact ⟨_, fperm% hm⟩

private theorem sgl_focus_cache_write (hc0 : out0.pCacheVlo ≠ 0#64)
    (h : SglState probPtr thetaPtr outPtr ps pb thetaWs out0 ab0 R out ab m) :
    ∃ F : Mem 64 → Prop,
      (cell64 (outPtr + 32#64) out.tmp_lo ⋆ cell64 (outPtr + 40#64) out.tmp_hi ⋆
       cell64 (outPtr + 104#64) out.pCacheVlo ⋆ cell64 (outPtr + 112#64) out.pCacheVhi ⋆
       array64 out.pCacheVlo ab.vloWs ⋆ array64 out.pCacheVhi ab.vhiWs ⋆ F) m ∧
      ∀ vlo' vhi' m',
        (cell64 (outPtr + 32#64) out.tmp_lo ⋆ cell64 (outPtr + 40#64) out.tmp_hi ⋆
         cell64 (outPtr + 104#64) out.pCacheVlo ⋆ cell64 (outPtr + 112#64) out.pCacheVhi ⋆
         array64 out.pCacheVlo vlo' ⋆ array64 out.pCacheVhi vhi' ⋆ F) m' →
        (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr out ⋆
          DsAuxMem out0 { ab with vloWs := vlo', vhiWs := vhi' } ⋆ R) m' := by
  rcases h with ⟨hst, hm⟩
  dsimp only [BwenDsOutMem, DsAuxMem] at hm
  simp only [hc0, ↓reduceIte] at hm
  rw [← hst.1.2.2.2.2.2.1, ← hst.1.2.2.2.2.2.2.1,
      array64_cell_out outPtr out.toWords 13 (show 13 < 21 from by decide),
      array64_split_head (p := outPtr + 112#64) (xs := out.toWords.drop 14)
        (show 1 ≤ 7 from by decide),
      array64_cell_out outPtr (out.toWords.take 13) 4 (show 4 < 13 from by decide),
      array64_split_head (p := outPtr + 40#64) (xs := (out.toWords.take 13).drop 5)
        (show 1 ≤ 8 from by decide)] at hm
  refine ⟨_, fperm% hm, fun vlo' vhi' m' hm' => ?_⟩
  dsimp only [BwenDsOutMem, DsAuxMem]
  simp only [hc0, ↓reduceIte]
  rw [← hst.1.2.2.2.2.2.1, ← hst.1.2.2.2.2.2.2.1,
      array64_cell_out outPtr out.toWords 13 (show 13 < 21 from by decide),
      array64_split_head (p := outPtr + 112#64) (xs := out.toWords.drop 14)
        (show 1 ≤ 7 from by decide),
      array64_cell_out outPtr (out.toWords.take 13) 4 (show 4 < 13 from by decide),
      array64_split_head (p := outPtr + 40#64) (xs := (out.toWords.take 13).drop 5)
        (show 1 ≤ 8 from by decide)]
  exact fperm% hm'

private theorem sgl_focus_tmp
    (h : SglState probPtr thetaPtr outPtr ps pb thetaWs out0 ab0 R out ab m) :
    ∃ F : Mem 64 → Prop,
      (cell64 (outPtr + 32#64) out.tmp_lo ⋆ cell64 (outPtr + 40#64) out.tmp_hi ⋆
       (ProbMem probPtr ps pb ⋆ (array64 thetaPtr thetaWs ⋆ F))) m ∧
      ∀ lo' hi' m',
        (cell64 (outPtr + 32#64) lo' ⋆ cell64 (outPtr + 40#64) hi' ⋆
         (ProbMem probPtr ps pb ⋆ (array64 thetaPtr thetaWs ⋆ F))) m' →
        SglState probPtr thetaPtr outPtr ps pb thetaWs out0 ab0 R
          { out with tmp_lo := lo', tmp_hi := hi' } ab m' := by
  rcases h with ⟨hst, hm⟩
  rw [bwenDsOutMem_split_tmp outPtr out] at hm
  refine ⟨_, fperm% hm, fun lo' hi' m' hm' => ⟨hst, ?_⟩⟩
  rw [bwenDsOutMem_split_tmp outPtr { out with tmp_lo := lo', tmp_hi := hi' }]
  exact fperm% hm'

private theorem sgl_focus_s4a2 {s4N a2N : List (BitVec 64)}
    (hs4 : ab.s4Ws = s4N) (ha2 : ab.a2Ws = a2N)
    (h : SglState probPtr thetaPtr outPtr ps pb thetaWs out0 ab0 R out ab m) :
    ∃ F : Mem 64 → Prop, (array64 out0.pS4 s4N ⋆ array64 out0.pA2_4 a2N ⋆ F) m := by
  have hm := h.2
  dsimp only [DsAuxMem] at hm; rw [hs4, ha2] at hm
  exact ⟨_, fperm% hm⟩

private theorem sgl_focus_dot4
    (h : SglState probPtr thetaPtr outPtr ps pb thetaWs out0 ab0 R out ab m) :
    ∃ F : Mem 64 → Prop,
      (array64 out0.pS4 ab.s4Ws ⋆ array64 out0.pA2_4 ab.a2Ws ⋆
       (ProbMem probPtr ps pb ⋆ (array64 thetaPtr thetaWs ⋆ F))) m ∧
      ∀ s4' a2' m', s4'.length = 4 → a2'.length = 4 →
        (array64 out0.pS4 s4' ⋆ array64 out0.pA2_4 a2' ⋆
         (ProbMem probPtr ps pb ⋆ (array64 thetaPtr thetaWs ⋆ F))) m' →
        SglState probPtr thetaPtr outPtr ps pb thetaWs out0 ab0 R
          out { ab with s4Ws := s4', a2Ws := a2' } m' := by
  rcases h with ⟨hst, hm⟩
  dsimp only [DsAuxMem] at hm
  refine ⟨_, fperm% hm, fun s4' a2' m' hs4' ha2' hm' =>
    ⟨⟨hst.1, hst.2.1, hs4', ha2', hst.2.2.2.2.1, hst.2.2.2.2.2.1,
      hst.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2⟩, ?_⟩⟩
  dsimp only [DsAuxMem]; exact fperm% hm'

private theorem sgl_focus_dot1
    (h : SglState probPtr thetaPtr outPtr ps pb thetaWs out0 ab0 R out ab m) :
    ∃ F : Mem 64 → Prop,
      (cell64 out0.pS4 (ab.s4Ws.getD 0 0#64) ⋆ cell64 out0.pA2_4 (ab.a2Ws.getD 0 0#64) ⋆
       (ProbMem probPtr ps pb ⋆ (array64 thetaPtr thetaWs ⋆ F))) m ∧
      ∀ s0 a2_0 m',
        (cell64 out0.pS4 s0 ⋆ cell64 out0.pA2_4 a2_0 ⋆
         (ProbMem probPtr ps pb ⋆ (array64 thetaPtr thetaWs ⋆ F))) m' →
        SglState probPtr thetaPtr outPtr ps pb thetaWs out0 ab0 R
          out { ab with s4Ws := ab.s4Ws.set 0 s0, a2Ws := ab.a2Ws.set 0 a2_0 } m' := by
  rcases h with ⟨hst, hm⟩
  have hs4Ge1 : 1 ≤ ab.s4Ws.length := hst.2.2.1.symm ▸ (by decide)
  have ha2Ge1 : 1 ≤ ab.a2Ws.length := hst.2.2.2.1.symm ▸ (by decide)
  dsimp only [DsAuxMem] at hm
  rw [array64_split_head hs4Ge1, array64_split_head ha2Ge1] at hm
  refine ⟨_, fperm% hm, fun s0 a2_0 m' hm' =>
    ⟨⟨hst.1, hst.2.1, (List.length_set).trans hst.2.2.1, (List.length_set).trans hst.2.2.2.1,
      hst.2.2.2.2.1, hst.2.2.2.2.2.1, hst.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2⟩, ?_⟩⟩
  dsimp only [DsAuxMem]
  rw [← array64_join_head hs4Ge1, ← array64_join_head ha2Ge1]
  exact fperm% hm'

private theorem sgl_focus_enc_cache
    (h : SglState probPtr thetaPtr outPtr ps pb thetaWs out0 ab0 R out ab m) :
    ∃ F : Mem 64 → Prop,
      (BwenDsOutMem outPtr out ⋆
        (if out.pCacheVlo = 0#64 then emp
         else array64 out.pCacheVlo ab.vloWs ⋆ array64 out.pCacheVhi ab.vhiWs ⋆
              array64 out.pCacheCn ab.cnWs) ⋆ F) m ∧
      ∀ out' vlo' vhi' cn' m',
        DsOutMetaEq out' out → out'.partial_reg_hi = out.partial_reg_hi →
        vlo'.length = ab.vloWs.length → vhi'.length = ab.vhiWs.length →
        cn'.length = ab.cnWs.length →
        (BwenDsOutMem outPtr out' ⋆
          (if out.pCacheVlo = 0#64 then emp
           else array64 out.pCacheVlo vlo' ⋆ array64 out.pCacheVhi vhi' ⋆
                array64 out.pCacheCn cn') ⋆ F) m' →
        SglState probPtr thetaPtr outPtr ps pb thetaWs out0 ab0 R
          out' { ab with vloWs := vlo', vhiWs := vhi', cnWs := cn' } m' := by
  rcases h with ⟨hst, hm⟩
  dsimp only [DsAuxMem] at hm
  rw [← hst.1.2.2.2.2.2.1, ← hst.1.2.2.2.2.2.2.1, ← hst.1.2.2.2.2.2.2.2.1] at hm
  refine ⟨_, fperm% hm, fun out' vlo' vhi' cn' m' hme' hreg' hv1' hv2' hcn' hm' =>
    ⟨⟨dsOutMetaEq_trans hme' hst.1, hreg'.trans hst.2.1, hst.2.2.1, hst.2.2.2.1,
      hv1'.trans hst.2.2.2.2.1, hv2'.trans hst.2.2.2.2.2.1,
      hcn'.trans hst.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2⟩, ?_⟩⟩
  dsimp only [DsAuxMem]
  rw [hst.1.2.2.2.2.2.1, hst.1.2.2.2.2.2.2.1, hst.1.2.2.2.2.2.2.2.1] at hm'
  exact fperm% hm'

private theorem dot_frame_col1 {mR : Mem 64} {j : BitVec 64}
    (hmR : (ProbMem probPtr ps pb ⋆ (array64 thetaPtr thetaWs ⋆ R)) mR)
    (hMeta : ValidatedMeta ps pb) (hj : j.toNat < ps.p.toNat) :
    (∃ Rx, (array64 (ps.pX + j * ps.n * 8#64)
      ((pb.xWs.drop (j.toNat * ps.n.toNat)).take ps.n.toNat) ⋆ Rx) mR) ∧
    (∃ Rt, (array64 thetaPtr thetaWs ⋆ Rt) mR) :=
  ⟨probMem_col1_slice_meta hmR hMeta hj, ⟨ProbMem probPtr ps pb ⋆ R, fperm% hmR⟩⟩

private theorem dot_frame_col4 {mR : Mem 64} {j : BitVec 64}
    (hmR : (ProbMem probPtr ps pb ⋆ (array64 thetaPtr thetaWs ⋆ R)) mR)
    (hMeta : ValidatedMeta ps pb) (hj4 : j.toNat + 4 ≤ ps.p.toNat) :
    (∃ Rx, (array64 (ps.pX + j * ps.n * 8#64)
      ((pb.xWs.drop (j.toNat * ps.n.toNat)).take (4 * ps.n.toNat)) ⋆ Rx) mR) ∧
    (∃ Rt, (array64 thetaPtr thetaWs ⋆ Rt) mR) :=
  ⟨probMem_col4_slice hmR hMeta hj4, ⟨ProbMem probPtr ps pb ⋆ R, fperm% hmR⟩⟩

end FocusHelpers

/-! ## 3. `bwen_ds_sgl_pure_eval_wp` -/

private c0_subexpr! dsSglPureFallbackSub from bwen_ds_sgl_pure_eval_body at
  [to_group, body 0, to_jnz, jnzF, after_call "f64_sqrt_hi"]

private c0_subexpr! dsSglPureFbSoftSub from dsSglPureFallbackSub at
  [to_group, entry, to_group, body 0, to_group, body 0, to_jnz, jnzT,
   after_call "iv_dot_f64", to_jnz, jnzT, to_group, body 0]

private theorem ds_sgl_pure_fb_soft_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {Jf : Cont [f64, i64]}
    {probPtr g0 g1 thetaPtr outPtr sqFb jf : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {thetaWs : List (BitVec 64)}
    {out0 out3 : BwenDsOutStruct} {ab0 ab3 : DsAuxBufs} {R : Mem 64 → Prop} {mC : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hMeta : ValidatedMeta ps pb)
    (hg1p : g1.toNat ≤ ps.p.toNat) (hjfLo : g0.toNat ≤ jf.toNat) (hjfLt : jf.toNat < g1.toNat)
    (hloLe : f64ValRat out3.tmp_lo ≤
      dot (fun i : Fin ps.n.toNat =>
          f64ValRat (((pb.xWs.drop (jf.toNat * ps.n.toNat)).take ps.n.toNat).getD i.val 0#64))
        (fun i : Fin ps.n.toNat => f64ValRat (thetaWs.getD i.val 0#64)))
    (hhiGe : dot (fun i : Fin ps.n.toNat =>
          f64ValRat (((pb.xWs.drop (jf.toNat * ps.n.toNat)).take ps.n.toNat).getD i.val 0#64))
        (fun i : Fin ps.n.toNat => f64ValRat (thetaWs.getD i.val 0#64)) ≤
      f64ValRat out3.tmp_hi)
    (hSqFb : SglSqInv ps pb thetaWs g0.toNat jf.toNat sqFb)
    (hSt3 : SglState probPtr thetaPtr outPtr ps pb thetaWs out0 ab0 R out3 ab3 mC)
    (hFail : ∀ (out' : BwenDsOutStruct) (ab' : DsAuxBufs) (m' : Mem 64),
      DsStateOk out0 out' ab0 ab' →
      (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr out' ⋆ DsAuxMem out' ab' ⋆ R) m' →
      Q (false, ()) m')
    (hNext : ∀ (sqNext : BitVec 64),
      SglSqInv ps pb thetaWs g0.toNat (jf.toNat + 1) sqNext →
      Jf (sqNext, jf + 1#64, ()) mC) :
    wp Γ Q X (dsSglPureFbSoftSub probPtr outPtr (Jf, ()) sqFb jf) mC := by
  dsimp only [dsSglPureFbSoftSub]
  have hp58 : ps.p.toNat < 2 ^ 58 := dim_lt_58 hMeta.2.2.2.1
  have hlpL := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlnL := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hjfLtP : jf.toNat < ps.p.toNat := Nat.lt_of_lt_of_le hjfLt hg1p
  obtain ⟨Fsoft, hmS, hBackS⟩ := sgl_focus_soft hSt3
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [f64])
        (fun (sj, ()) m' => m' = mC ∧ DsSoftOk pb jf.toNat out3.tmp_lo out3.tmp_hi sj)
        (fun _ (sj, ()) m' ⟨hm', hsjBd⟩ => by
          subst m'
          sym =>
            fsteps_nogrp
            · fcall hMulHi; rename_i sj2 hSj2
              fsteps_nogrp
              fcall hAddHi; rename_i sqNext hSqNext
              fsteps_nogrp
              tactic =>
                rw [dot_drop_take_eq] at hloLe hhiGe
                exact sglSqInv_step hjfLo hjfLtP hSqFb hloLe hhiGe (by assumption) hsjBd hSj2
                  hSqNext
            · tactic =>
                exact hFail { out3 with errCode := bwenErrDualNonfin } ab3 _ hSt3.1
                  (hBackS bwenErrDualNonfin _ (by dsimp only [bwenErrDualNonfin]; fperm)))
        (fun Jsh hJsh => by
          sym =>
            fsteps
            fcall hSubHi; rename_i sp hsp
            fsteps
            fcall hSubHi; rename_i sn hsn
            ftactic =>
              clear hmS hBackS hNext hFail
              sym =>
                fsteps
                all_goals tactic =>
                  refine ⟨rfl, ?_⟩
                  first
                  | exact fun hRetF => absurd (by decide) ((f64IsFinite_iff_expMask _).mp hRetF)
                  | exact dsSoftOk_of_sub_hi (Rat.le_trans hloLe hhiGe)
                      (hlpL.symm ▸ hjfLtP) (hlnL.symm ▸ hjfLtP) hsp hsn
                      (by assumption) (by assumption) rfl
                      (by simp only [show (0 : BitVec 64) = 0#64 from rfl] at *
                          simp only [*, ↓reduceIte, Bool.false_eq_true]))

private theorem ds_sgl_pure_fallback_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr g0 g1 gw thetaPtr outPtr sqHi j normHi : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {thetaWs : List (BitVec 64)}
    {out0 outL : BwenDsOutStruct} {ab0 abL : DsAuxBufs} {R : Mem 64 → Prop} {mL : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hMeta : ValidatedMeta ps pb) (hCtx : DualCtxSound ps.n.toNat thetaWs out0)
    (hg01 : g0.toNat ≤ g1.toNat) (hg1p : g1.toNat ≤ ps.p.toNat)
    (hgwF : f64IsFinite gw = true)
    (hCacheL : out0.pCacheVlo ≠ 0#64 →
      ab0.vloWs.length = ps.p.toNat ∧ ab0.vhiWs.length = ps.p.toNat ∧ ab0.cnWs.length = ps.p.toNat)
    (hjEq : j.toNat = g1.toNat)
    (hXdone : ∀ c : Nat, g0.toNat ≤ c → c < j.toNat → ValidatedColX pb ps.n.toNat c)
    (hSqInv : SglSqInv ps pb thetaWs g0.toNat j.toNat sqHi)
    (hNormHi : f64IsFinite normHi = true →
      f64IsFinite sqHi = true ∧ 0 ≤ f64ValRat sqHi ∧ 0 ≤ f64ValRat normHi ∧
      f64ValRat sqHi ≤ ratSq (f64ValRat normHi))
    (hStL : SglState probPtr thetaPtr outPtr ps pb thetaWs out0 ab0 R outL abL mL)
    (hQ : ∀ (ok : Bool) (out' : BwenDsOutStruct) (ab' : DsAuxBufs) (m' : Mem 64),
      DsStateOk out0 out' ab0 ab' →
      (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr out' ⋆ DsAuxMem out' ab' ⋆ R) m' →
      (ok = true →
        out'.partial_conj_hi = 0#64 ∧
        (∀ c : Nat, g0.toNat ≤ c → c < g1.toNat → ValidatedColX pb ps.n.toNat c) ∧
        ∀ (P : UnifiedProb), ValidatedProb ps pb P →
          ∀ (g : Fin P.effNg), P.g0 g = g0.toNat → P.g1 g = g1.toNat →
            P.gKind g = .groupSgl → P.gWeight g = f64ValRat gw →
            P.BlockConjBound g (P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64))) 0) →
      Q (ok, ()) m') :
    wp Γ Q X (dsSglPureFallbackSub probPtr g0 g1 gw thetaPtr outPtr ps.n sqHi j normHi) mL := by
  dsimp only [dsSglPureFallbackSub]
  have hn58 : ps.n.toNat < 2 ^ 58 := dim_lt_58 hMeta.2.1
  have hp58 : ps.p.toNat < 2 ^ 58 := dim_lt_58 hMeta.2.2.2.1
  have hthL : thetaWs.length = ps.n.toNat := hCtx.1
  have hFail : ∀ (out' : BwenDsOutStruct) (ab' : DsAuxBufs) (m' : Mem 64),
      DsStateOk out0 out' ab0 ab' →
      (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr out' ⋆ DsAuxMem out' ab' ⋆ R) m' →
      Q (false, ()) m' := fun out' ab' m' hst hm' =>
    hQ false out' ab' m' hst hm' (fun h => nomatch h)
  sym =>
    fsteps_nogrp
    fstep
    ftactic =>
      have hAllX : ∀ c : Nat, g0.toNat ≤ c → c < g1.toNat → ValidatedColX pb ps.n.toNat c :=
        fun c hc1 hc2 => hXdone c hc1 (hjEq.symm ▸ hc2)
      have hJretTrue : ∀ (sqF jF normF : BitVec 64)
          (outF : BwenDsOutStruct) (abF : DsAuxBufs) (mF : Mem 64),
          SglState probPtr thetaPtr outPtr ps pb thetaWs out0 ab0 R outF abF mF →
          (∀ (P : UnifiedProb), ValidatedProb ps pb P →
            ∀ (g : Fin P.effNg), P.g0 g = g0.toNat → P.g1 g = g1.toNat →
              P.gKind g = .groupSgl → P.gWeight g = f64ValRat gw →
              P.BlockConjBound g (P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64))) 0) →
          J (sqF, jF, normF, ()) mF := by
        intro sqF jF normF outF abF mF hStF hBlk
        apply hJ (sqF, jF, normF, ()) mF
        obtain ⟨Fc, hFc, hBackC⟩ := sgl_focus_partialConj hStF
        sym =>
          fsteps_nogrp
          tactic =>
            exact hQ true { outF with partial_conj_hi := 0#64 } abF _ hStF.1
              (hBackC 0#64 _ (by fperm)) fun _ => ⟨rfl, hAllX, hBlk⟩
      clear hJ
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_group (ts := []) (fun _ m' => m' = mL)
            (fun _ _ m' hm' => by
              subst m'
              refine wp_loop_inv (ts := [f64, i64])
                (fun (sqFb, jf, ()) m2 =>
                  g0.toNat ≤ jf.toNat ∧ jf.toNat ≤ g1.toNat ∧
                  SglSqInv ps pb thetaWs g0.toNat jf.toNat sqFb ∧
                  ∃ (out2 : BwenDsOutStruct) (ab2 : DsAuxBufs),
                    SglState probPtr thetaPtr outPtr ps pb thetaWs out0 ab0 R out2 ab2 m2)
                (fun (_, jf, ()) _ => g1.toNat - jf.toNat)
                (fun Jf hJf => by
                  sym => fsteps_nogrp; tactic =>
                    exact ⟨Nat.le_refl _, hg01, sglSqInv_empty ps pb thetaWs g0.toNat,
                      outL, abL, hStL⟩)
                (fun Jf (sqFb, jf, ()) m2 hinvF ihF => ?_)
              clear hStL
              rcases hinvF with ⟨hjfLo, hjfHi, hSqFb, out2, ab2, hSt2⟩
              obtain ⟨FpX, hFpX⟩ := sgl_focus_pX hSt2
              sym =>
                fsteps_nogrp
                · ftactic =>
                    clear hFpX FpX
                    have hjfLt : jf.toNat < g1.toNat := by assumption
                    have hjfLtP : jf.toNat < ps.p.toNat := Nat.lt_of_lt_of_le hjfLt hg1p
                    obtain ⟨Ftmp, hmDot, hBackTmp⟩ := sgl_focus_tmp hSt2
                    refine head_wp_call
                      (vs := (ps.pX + jf * ps.n * 8#64, thetaPtr, ps.n, outPtr + 32#64,
                        outPtr + 40#64, ())) rfl
                      (hDot (ps.pX + jf * ps.n * 8#64, thetaPtr, ps.n, outPtr + 32#64,
                        outPtr + 40#64, ()) m2 _ X
                        ⟨(pb.xWs.drop (jf.toNat * ps.n.toNat)).take ps.n.toNat,
                         thetaWs, out2.tmp_lo, out2.tmp_hi, _, hmDot,
                         fun _ hmR => dot_frame_col1 hmR hMeta hjfLtP,
                         col1_slice_len hMeta.2.2.2.2.2.2.2.2.2.2.2.2.1 hjfLtP,
                         hthL, hn58, fun okD lo' hi' m3 hm3 hokD => ?_⟩)
                    let out3 : BwenDsOutStruct := { out2 with tmp_lo := lo', tmp_hi := hi' }
                    have hSt3 := hBackTmp lo' hi' m3 hm3
                    clear hmDot hBackTmp Ftmp hm3
                    cases okD
                    · obtain ⟨Fe, hFe, hBackE⟩ := sgl_focus_errCode hSt3
                      sym =>
                        fsteps_nogrp; tactic =>
                          exact hFail { out3 with errCode := bwenErrDualNonfin } ab2 _ hSt3.1
                            (hBackE bwenErrDualNonfin _ (by dsimp only [bwenErrDualNonfin]; fperm))
                    obtain ⟨_, _, _, hloLe, hhiGe⟩ := hokD rfl
                    have hjf1 : (jf + 1#64).toNat = jf.toNat + 1 :=
                      bv64_add1_of_lt hjfLtP hMeta.2.2.2.1
                    -- Optional cache write (`if out->cache_vlo != NULL`)
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_join_group (ts := [])
                          (fun _ mC => ∃ ab3 : DsAuxBufs,
                            SglState probPtr thetaPtr outPtr ps pb thetaWs out0 ab0 R out3 ab3 mC)
                          (fun _ _ mC ⟨ab3, hStC⟩ => by
                            fsplit_wp (ds_sgl_pure_fb_soft_wp (out3 := out3) (ab3 := ab3)
                              hAddHi hSubHi hMulHi hMeta hg1p hjfLo hjfLt
                              hloLe hhiGe hSqFb hStC hFail
                              fun sqNext hSqN =>
                                ihF (sqNext, jf + 1#64, ()) mC
                                  (by dsimp only; rw [hjf1]
                                      exact Nat.sub_lt_sub_left hjfLt (Nat.lt_succ_self _))
                                  ⟨hjf1 ▸ Nat.le_trans hjfLo (Nat.le_succ _),
                                   hjf1 ▸ Nat.succ_le_of_lt hjfLt,
                                   hjf1 ▸ hSqN, out3, ab3, hStC⟩))
                          (fun Jc hJc => by
                            by_cases hc0 : out0.pCacheVlo = 0#64
                            · have hc0' : out3.pCacheVlo = 0#64 := hSt3.1.1.2.2.2.2.2.1.trans hc0
                              obtain ⟨Fn, hFn⟩ := sgl_focus_cache_null hSt3
                              sym =>
                                fsteps_nogrp
                                tactic => exact ⟨ab2, hSt3⟩
                            · have hcNe : out3.pCacheVlo ≠ 0#64 := fun h =>
                                hc0 (hSt3.1.1.2.2.2.2.2.1.symm.trans h)
                              obtain ⟨hvL, hvH, _⟩ := hCacheL hc0
                              have hv1p : ab2.vloWs.length = ps.p.toNat :=
                                hSt3.1.2.2.2.2.1.trans hvL
                              have hv2p : ab2.vhiWs.length = ps.p.toNat :=
                                hSt3.1.2.2.2.2.2.1.trans hvH
                              obtain ⟨Fcw, hFcw, hBackCw⟩ := sgl_focus_cache_write hc0 hSt3
                              sym =>
                                fsteps_nogrp
                                tactic =>
                                  let ab3 : DsAuxBufs :=
                                    { ab2 with vloWs := ab2.vloWs.set jf.toNat out3.tmp_lo
                                               vhiWs := ab2.vhiWs.set jf.toNat out3.tmp_hi }
                                  exact ⟨ab3,
                                    ⟨⟨hSt3.1.1, hSt3.1.2.1, hSt3.1.2.2.1, hSt3.1.2.2.2.1,
                                      (List.length_set).trans hSt3.1.2.2.2.2.1,
                                      (List.length_set).trans hSt3.1.2.2.2.2.2.1,
                                      hSt3.1.2.2.2.2.2.2.1, hSt3.1.2.2.2.2.2.2.2⟩,
                                     hBackCw _ _ _ (by framecalc)⟩⟩)
                · -- Exit fallback loop: check `f64_sqrt_hi(sq_hi) <= gw`
                  fcall hSqrtHi; rename_i normFb hNormFb
                  ftactic =>
                    clear hFpX FpX
                    obtain ⟨Fe, hFe, hBackE⟩ := sgl_focus_errCode hSt2
                    sym =>
                      fsteps
                      all_goals ftactic =>
                        first
                        | (guard_target = Q (false, ()) _;
                           exact hFail { out2 with errCode := bwenErrDualInfeas } ab2 _ hSt2.1
                             (hBackE bwenErrDualInfeas _
                               (by dsimp only [bwenErrDualInfeas]; fperm)))
                        | (have hjfEq := eq_of_le_not_lt hjfHi (by assumption);
                           exact hJretTrue sqFb jf normFb out2 ab2 m2 hSt2
                             (sgl_blockConj_of_norm hgwF hjfEq hSqFb hNormFb
                               (by assumption) (by assumption))))
            (fun Jfb hJfb => by
              sym =>
                fsteps_nogrp
                all_goals ftactic =>
                  first
                  | (guard_target = mL = mL; rfl)
                  | (guard_target = J _ mL;
                     exact hJretTrue sqHi j normHi outL abL mL hStL
                       (sgl_blockConj_of_norm hgwF hjEq hSqInv hNormHi
                         (by assumption) (by assumption))))

private c0_subexpr! dsSglPureKLoopSub from bwen_ds_sgl_pure_eval_body at
  [to_group, body 0, to_jnz, jnzT, to_group, body 0, to_group, body 0]

private theorem ds_sgl_pure_kloop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {J1 : Cont [f64, i64]}
    {probPtr g0 g1 thetaPtr outPtr sqHi j cnt : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {thetaWs s4N a2N : List (BitVec 64)}
    {out0 outL : BwenDsOutStruct} {ab0 abL : DsAuxBufs} {R : Mem 64 → Prop} {mD : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hEncCache : Γ.Has "bwen_ds_enclose_cache" bwenDsEncloseCacheSpec)
    (hMeta : ValidatedMeta ps pb) (hCtx : DualCtxSound ps.n.toNat thetaWs out0)
    (hg1p : g1.toNat ≤ ps.p.toNat)
    (hCacheL : out0.pCacheVlo ≠ 0#64 →
      ab0.vloWs.length = ps.p.toNat ∧ ab0.vhiWs.length = ps.p.toNat ∧ ab0.cnWs.length = ps.p.toNat)
    (hjLo : g0.toNat ≤ j.toNat) (hcntCases : cnt = 4#64 ∨ cnt = 1#64)
    (hcntBound : j.toNat + cnt.toNat ≤ g1.toNat)
    (hs4NL : s4N.length = 4) (ha2NL : a2N.length = 4)
    (hDotOk : ∀ t : Nat, t < cnt.toNat →
      DsColDotNormOk pb ps.n.toNat thetaWs (j.toNat + t) (s4N.getD t 0#64) (a2N.getD t 0#64))
    (hSqInv : SglSqInv ps pb thetaWs g0.toNat j.toNat sqHi)
    (hStD : SglState probPtr thetaPtr outPtr ps pb thetaWs out0 ab0 R
      outL { abL with s4Ws := s4N, a2Ws := a2N } mD)
    (hFail : ∀ (out' : BwenDsOutStruct) (ab' : DsAuxBufs) (m' : Mem 64),
      DsStateOk out0 out' ab0 ab' →
      (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr out' ⋆ DsAuxMem out' ab' ⋆ R) m' →
      Q (false, ()) m')
    (hDone : ∀ (sqK : BitVec 64) (out2 : BwenDsOutStruct) (ab2 : DsAuxBufs) (m2 : Mem 64),
      SglState probPtr thetaPtr outPtr ps pb thetaWs out0 ab0 R out2 ab2 m2 →
      SglSqInv ps pb thetaWs g0.toNat (j.toNat + cnt.toNat) sqK →
      J1 (sqK, j + cnt, ()) m2) :
    wp Γ Q X (dsSglPureKLoopSub probPtr outPtr out0.pS4 out0.pA2_4 (J1, ()) sqHi j cnt) mD := by
  dsimp only [dsSglPureKLoopSub]
  have hp58 : ps.p.toNat < 2 ^ 58 := dim_lt_58 hMeta.2.2.2.1
  have hlpL := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlnL := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcntLe4 : cnt.toNat ≤ 4 := by rcases hcntCases with rfl | rfl <;> decide
  let abD : DsAuxBufs := { abL with s4Ws := s4N, a2Ws := a2N }
  refine wp_loop_inv (ts := [f64, i64])
    (fun (sqK, k, ()) m2 =>
      k.toNat ≤ cnt.toNat ∧
      SglSqInv ps pb thetaWs g0.toNat (j.toNat + k.toNat) sqK ∧
      ∃ (out2 : BwenDsOutStruct) (ab2 : DsAuxBufs),
        ab2.s4Ws = s4N ∧ ab2.a2Ws = a2N ∧
        SglState probPtr thetaPtr outPtr ps pb thetaWs out0 ab0 R out2 ab2 m2)
    (fun (_, k, ()) _ => cnt.toNat - k.toNat)
    (fun Jk hJk => by
      sym => fsteps_nogrp; tactic =>
        exact ⟨Nat.zero_le _,
          by rw [show ((0 : BitVec 64)).toNat = 0 from rfl, Nat.add_zero]; exact hSqInv,
          outL, abD, rfl, rfl, hStD⟩)
    (fun Jk (sqK, k, ()) m2 hinvK ihK => ?_)
  rcases hinvK with ⟨hkLe, hSqK, out2, ab2, hs4Eq, ha2Eq, hSt2⟩
  obtain ⟨Fs4, hFs4⟩ := sgl_focus_s4a2 hs4Eq ha2Eq hSt2
  sym =>
    fsteps_nogrp
    · ftactic =>
        clear hFs4 Fs4
        have hkLt : k.toNat < cnt.toNat := by assumption
        have hkLt4 : k.toNat < 4 := Nat.lt_of_lt_of_le hkLt hcntLe4
        have hjkLtG1 : j.toNat + k.toNat < g1.toNat :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left hkLt j.toNat) hcntBound
        have hjkLtP : j.toNat + k.toNat < ps.p.toNat := Nat.lt_of_lt_of_le hjkLtG1 hg1p
        have hjk : (j + k).toNat = j.toNat + k.toNat :=
          bv64_add_of_le (Nat.le_of_lt hjkLtP) hMeta.2.2.2.1
        have hdn := hDotOk k.toNat hkLt
        have hgs4 : s4N[k.toNat]'(hs4NL.symm ▸ hkLt4) = s4N.getD k.toNat 0#64 :=
          getElem_eq_getD _ 0#64 (hs4NL.symm ▸ hkLt4) rfl
        have hga2 : a2N[k.toNat]'(ha2NL.symm ▸ hkLt4) = a2N.getD k.toNat 0#64 :=
          getElem_eq_getD _ 0#64 (ha2NL.symm ▸ hkLt4) rfl
        obtain ⟨Fenc, hmEnc, hBackEnc⟩ := sgl_focus_enc_cache hSt2
        refine head_wp_call
          (vs := (s4N[k.toNat]'(hs4NL.symm ▸ hkLt4), a2N[k.toNat]'(ha2NL.symm ▸ hkLt4),
            j + k, outPtr, ())) rfl
          (hEncCache (s4N[k.toNat]'(hs4NL.symm ▸ hkLt4), a2N[k.toNat]'(ha2NL.symm ▸ hkLt4),
            j + k, outPtr, ()) m2 _ X
            ⟨out2, ab2.vloWs, ab2.vhiWs, ab2.cnWs, _, hmEnc,
             fun hne =>
               let ⟨hvL, hvH, hcn'⟩ := hCacheL fun h0 => hne (hSt2.1.1.2.2.2.2.2.1.trans h0)
               let hv1p := hSt2.1.2.2.2.2.1.trans hvL
               ⟨hjk ▸ hv1p.symm ▸ hjkLtP,
                (hSt2.1.2.2.2.2.2.1.trans hvH).trans hv1p.symm,
                (hSt2.1.2.2.2.2.2.2.1.trans hcn').trans hv1p.symm⟩,
             fun okE out3 vlo' vhi' cn' m3 hme3 hreg3' hv1' hv2' hcn' hm3 hokE => ?_⟩)
        let ab3 : DsAuxBufs := { ab2 with vloWs := vlo', vhiWs := vhi', cnWs := cn' }
        have hSt3 := hBackEnc out3 vlo' vhi' cn' m3 hme3 hreg3' hv1' hv2' hcn' hm3
        clear hmEnc hBackEnc Fenc hm3
        cases okE
        · sym =>
            fsteps_nogrp
            tactic =>
              exact hFail out3 ab3 m3 hSt3.1
                (by rw [dsAuxMem_eq_of_meta ab3 hSt3.1.1]; exact hSt3.2)
        obtain ⟨_, _, hEncBd⟩ := hokE rfl
        have hCtx2 : DualCtxSound ps.n.toNat thetaWs out2 := by
          dsimp only [DualCtxSound] at hCtx ⊢
          rwa [← hSt2.1.1.1, ← hSt2.1.1.2.1, ← hSt2.1.1.2.2.1] at hCtx
        obtain ⟨errHi, cnHi, _, hcnF, hcnNN, hcaSq, herrLe, hloLe, hhiGe⟩ :=
          hEncBd hCtx2.2.2.2.1 hCtx2.2.2.2.2.2.1
        rw [hgs4] at hloLe hhiGe
        rw [hga2] at hcaSq
        have hEnc := ds_cs_dot_enclose hCtx2 hcnF hcnNN
          hdn.2.2.2.2.1 hdn.2.2.2.2.2 hcaSq herrLe hloLe hhiGe
        obtain ⟨Fsoft, hmS, hBackS⟩ := sgl_focus_soft hSt3
        have hk1 := bv64_add1_of_lt hkLt (Nat.le_trans hcntLe4 (by decide))
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_group (ts := [f64])
              (fun (sj, ()) m' =>
                m' = m3 ∧ DsSoftOk pb (j.toNat + k.toNat) out3.tmp_lo out3.tmp_hi sj)
              (fun _ (sj, ()) m' ⟨hm', hsjBd⟩ => by
                subst m'
                sym =>
                  fsteps_nogrp
                  · fcall hMulHi; rename_i sj2 hSj2
                    fsteps_nogrp
                    fcall hAddHi; rename_i sqNext hSqNext
                    fsteps_nogrp
                    · tactic =>
                        rw [hk1]; exact Nat.sub_lt_sub_left hkLt (Nat.lt_succ_self _)
                    · tactic =>
                        refine ⟨hk1 ▸ Nat.succ_le_of_lt hkLt, ?_, out3, ab3, hs4Eq, ha2Eq, hSt3⟩
                        rw [hk1, ← Nat.add_assoc]
                        exact sglSqInv_step (Nat.le_trans hjLo (Nat.le_add_right _ _)) hjkLtP
                          hSqK hEnc.1 hEnc.2 (by assumption) hsjBd hSj2 hSqNext
                  · tactic =>
                      exact hFail { out3 with errCode := bwenErrDualNonfin } ab3 _ hSt3.1
                        (hBackS bwenErrDualNonfin _ (by dsimp only [bwenErrDualNonfin]; fperm)))
              (fun Jsh hJsh => by
                sym =>
                  fsteps
                  fcall hSubHi; rename_i sp hsp
                  fsteps
                  fcall hSubHi; rename_i sn hsn
                  ftactic =>
                    clear hmS hBackS hDone hFail
                    sym =>
                      fsteps
                      all_goals tactic =>
                        refine ⟨rfl, ?_⟩
                        first
                        | exact fun hRetF =>
                            absurd (by decide) ((f64IsFinite_iff_expMask _).mp hRetF)
                        | exact dsSoftOk_of_sub_hi (Rat.le_trans hEnc.1 hEnc.2)
                            (hlpL.symm ▸ hjkLtP) (hlnL.symm ▸ hjkLtP) hsp hsn
                            (by assumption) (by assumption) rfl
                            (by simp only [show (0 : BitVec 64) = 0#64 from rfl] at *
                                simp only [*, ↓reduceIte, Bool.false_eq_true]))
    · -- Exit inner k loop (`k = cnt`): hand off to `hDone`
      tactic =>
        have hkEq := eq_of_le_not_lt hkLe (by assumption)
        exact hDone sqK out2 ab2 m2 hSt2 (hkEq ▸ hSqK)

public theorem bwen_ds_sgl_pure_eval_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    (hDot4 : Γ.Has "iv_dot4_and_norm_f64" ivDot4AndNormF64Spec)
    (hEncCache : Γ.Has "bwen_ds_enclose_cache" bwenDsEncloseCacheSpec) :
    ∀ xs m Q X, bwenDsSglPureEvalSpec xs m Q X →
      Func.wp Γ bwen_ds_sgl_pure_eval_body xs m Q X := by
  rintro ⟨probPtr, g0, g1, gw, thetaPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, thetaWs, out0, ab0, R, hm, hMeta, hCtx, hg01, hg1p, hColsM, hgwF, hgwNN,
     hs4L0, ha2L0, hCacheL, hQ⟩
  dsimp only [Func.wp, bwen_ds_sgl_pure_eval_body]
  have hn58 : ps.n.toNat < 2 ^ 58 := dim_lt_58 hMeta.2.1
  have hp58 : ps.p.toNat < 2 ^ 58 := dim_lt_58 hMeta.2.2.2.1
  have hthL : thetaWs.length = ps.n.toNat := hCtx.1
  have hQ' : ∀ (ok : Bool) (out' : BwenDsOutStruct) (ab' : DsAuxBufs) (m' : Mem 64),
      DsStateOk out0 out' ab0 ab' →
      (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr out' ⋆ DsAuxMem out' ab' ⋆ R) m' →
      (ok = true →
        out'.partial_conj_hi = 0#64 ∧
        (∀ c : Nat, g0.toNat ≤ c → c < g1.toNat → ValidatedColX pb ps.n.toNat c) ∧
        ∀ (P : UnifiedProb), ValidatedProb ps pb P →
          ∀ (g : Fin P.effNg), P.g0 g = g0.toNat → P.g1 g = g1.toNat →
            P.gKind g = .groupSgl → P.gWeight g = f64ValRat gw →
            P.BlockConjBound g (P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64))) 0) →
      Q (ok, ()) m' := fun ok out' ab' m' hst hm' hok =>
    hQ ok out' ab' m' hst.1 hst.2.1 hst.2.2.1 hst.2.2.2.1 hst.2.2.2.2.1 hst.2.2.2.2.2.1
      hst.2.2.2.2.2.2.1 hst.2.2.2.2.2.2.2 hm' hok
  have hFail : ∀ (out' : BwenDsOutStruct) (ab' : DsAuxBufs) (m' : Mem 64),
      DsStateOk out0 out' ab0 ab' →
      (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr out' ⋆ DsAuxMem out' ab' ⋆ R) m' →
      Q (false, ()) m' := fun out' ab' m' hst hm' =>
    hQ' false out' ab' m' hst hm' (fun h => nomatch h)
  obtain ⟨F0, hm0⟩ := sgl_focus_entry hm
  sym =>
    fsteps_nogrp
    ftactic =>
      clear hm0 F0
      -- Loop 1: 4-col AVX2 fast pass accumulating `sq_hi = ∑ s_j^2`
      refine wp_loop_inv (ts := [f64, i64])
        (fun (sqHi, j, ()) mL =>
          g0.toNat ≤ j.toNat ∧ j.toNat ≤ g1.toNat ∧
          (∀ c : Nat, g0.toNat ≤ c → c < j.toNat → ValidatedColX pb ps.n.toNat c) ∧
          SglSqInv ps pb thetaWs g0.toNat j.toNat sqHi ∧
          ∃ (outL : BwenDsOutStruct) (abL : DsAuxBufs),
            SglState probPtr thetaPtr outPtr ps pb thetaWs out0 ab0 R outL abL mL)
        (fun (_, j, ()) _ => g1.toNat - j.toNat)
        (fun J1 hJ1 => by
          sym => fsteps_nogrp; tactic =>
            exact ⟨Nat.le_refl _, Nat.le_of_lt hg01,
              fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1),
              sglSqInv_empty ps pb thetaWs g0.toNat,
              out0, ab0, ⟨⟨dsOutMetaEq_refl out0, rfl, hs4L0, ha2L0, rfl, rfl, rfl, rfl⟩, hm⟩⟩)
        (fun J1 (sqHi, j, ()) mL hinv1 ih1 => ?_)
      clear hm
      rcases hinv1 with ⟨hjLo, hjHi, hXdone, hSqInv, outL, abL, hStL⟩
      sym =>
        fsteps_nogrp
        · -- Body `j < g1`: `cnt = (j + 4 <= g1) ? 4 : 1` -> dot4/dot1 -> inner k loop
          fstep
          ftactic =>
            have hjLt : j.toNat < g1.toNat := by assumption
            have hJcnt : ∀ cnt : BitVec 64,
                (cnt = 4#64 ∨ cnt = 1#64) ∧ j.toNat + cnt.toNat ≤ g1.toNat → J (cnt, ()) mL := by
              rintro cnt ⟨hcntCases, hcntBound⟩
              apply hJ (cnt, ()) mL
              sym =>
                fsteps_nogrp
                fstep
                ftactic =>
                  have hJafterDot : ∀ (s4N a2N : List (BitVec 64)) (mD : Mem 64),
                      s4N.length = 4 → a2N.length = 4 →
                      (∀ t : Nat, t < cnt.toNat →
                        DsColDotNormOk pb ps.n.toNat thetaWs (j.toNat + t)
                          (s4N.getD t 0#64) (a2N.getD t 0#64)) →
                      SglState probPtr thetaPtr outPtr ps pb thetaWs out0 ab0 R
                        outL { abL with s4Ws := s4N, a2Ws := a2N } mD →
                      J () mD := by
                    intro s4N a2N mD hs4NL ha2NL hDotOk hStD
                    apply hJ () mD
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        have hDoneK : ∀ (sqK : BitVec 64) (out2 : BwenDsOutStruct)
                            (ab2 : DsAuxBufs) (m2 : Mem 64),
                            SglState probPtr thetaPtr outPtr ps pb thetaWs out0 ab0 R
                              out2 ab2 m2 →
                            SglSqInv ps pb thetaWs g0.toNat (j.toNat + cnt.toNat) sqK →
                            J1 (sqK, j + cnt, ()) m2 := by
                          intro sqK out2 ab2 m2 hSt2 hSq2
                          have hjNext : (j + cnt).toNat = j.toNat + cnt.toNat :=
                            bv64_add_of_le (Nat.le_trans hcntBound hg1p) hMeta.2.2.2.1
                          have hcntPos : 0 < cnt.toNat := by
                            rcases hcntCases with rfl | rfl <;> decide
                          have hmeas : g1.toNat - (j + cnt).toNat < g1.toNat - j.toNat :=
                            hjNext ▸ Nat.sub_lt_sub_left hjLt (Nat.lt_add_of_pos_right hcntPos)
                          refine ih1 (sqK, j + cnt, ()) m2 hmeas
                            ⟨hjNext ▸ Nat.le_trans hjLo (Nat.le_add_right _ _),
                             hjNext ▸ hcntBound, fun c hc1 hc2 => ?_,
                             hjNext ▸ hSq2, out2, ab2, hSt2⟩
                          rw [hjNext] at hc2
                          by_cases hlt : c < j.toNat
                          · exact hXdone c hc1 hlt
                          · have hsub : j.toNat + (c - j.toNat) = c :=
                              Nat.add_sub_cancel' (Nat.le_of_not_lt hlt)
                            have ht : c - j.toNat < cnt.toNat :=
                              Nat.lt_of_add_lt_add_left (hsub.symm ▸ hc2)
                            exact hsub ▸ (hDotOk (c - j.toNat) ht).1
                        fsplit_wp (ds_sgl_pure_kloop_wp hAddHi hSubHi hMulHi hEncCache hMeta hCtx
                          hg1p hCacheL hjLo hcntCases hcntBound hs4NL ha2NL hDotOk hSqInv
                          hStD hFail hDoneK)
                  clear hJ
                  rcases hcntCases with rfl | rfl
                  · have hj4P : j.toNat + 4 ≤ ps.p.toNat := Nat.le_trans hcntBound hg1p
                    obtain ⟨FpX, hFpX⟩ := sgl_focus_pX hStL
                    obtain ⟨Fd4, hmD4, hBackD4⟩ := sgl_focus_dot4 hStL
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        clear hFpX FpX
                        refine head_wp_call
                          (vs := (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n, out0.pS4,
                            out0.pA2_4, ())) rfl
                          (hDot4 (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n, out0.pS4,
                            out0.pA2_4, ()) mL _ X
                            ⟨(pb.xWs.drop (j.toNat * ps.n.toNat)).take (4 * ps.n.toNat),
                             thetaWs, abL.s4Ws, abL.a2Ws, _, hmD4,
                             fun _ hmR => dot_frame_col4 hmR hMeta hj4P,
                             col_slice_len hMeta.2.2.2.2.2.2.2.2.2.2.2.2.1 hj4P,
                             hthL, hStL.1.2.2.1, hStL.1.2.2.2.1, hn58,
                             fun ok4 s4' a2' mD hs4' ha2' hmD' hok4 => ?_⟩)
                        have hStD := hBackD4 s4' a2' mD hs4' ha2' hmD'
                        clear hmD4 hBackD4 Fd4 hmD'
                        cases ok4
                        · obtain ⟨Fe, hFe, hBackE⟩ := sgl_focus_errCode hStD
                          sym =>
                            fsteps_nogrp; tactic =>
                              exact hFail { outL with errCode := bwenErrDualNonfin } _ _ hStD.1
                                (hBackE bwenErrDualNonfin _
                                  (by dsimp only [bwenErrDualNonfin]; fperm))
                        · sym =>
                            fsteps_nogrp; tactic =>
                              exact hJafterDot s4' a2' mD hs4' ha2'
                                (fun t ht => dsColDotNormOk_of_dot4 (hok4 rfl).2 t ht) hStD
                  · have hjLtP : j.toNat < ps.p.toNat := Nat.lt_of_lt_of_le hjLt hg1p
                    obtain ⟨FpX, hFpX⟩ := sgl_focus_pX hStL
                    obtain ⟨Fd1, hmD1, hBackD1⟩ := sgl_focus_dot1 hStL
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        clear hFpX FpX
                        refine head_wp_call
                          (vs := (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n, out0.pS4,
                            out0.pA2_4, ())) rfl
                          (hDotNorm (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n, out0.pS4,
                            out0.pA2_4, ()) mL _ X
                            ⟨(pb.xWs.drop (j.toNat * ps.n.toNat)).take ps.n.toNat,
                             thetaWs, abL.s4Ws.getD 0 0#64, abL.a2Ws.getD 0 0#64, _, hmD1,
                             fun _ hmR => dot_frame_col1 hmR hMeta hjLtP,
                             col1_slice_len hMeta.2.2.2.2.2.2.2.2.2.2.2.2.1 hjLtP,
                             hthL, hn58, fun ok1 s0 a2_0 mD hmD' hok1 => ?_⟩)
                        have hStD := hBackD1 s0 a2_0 mD hmD'
                        clear hmD1 hBackD1 Fd1 hmD'
                        cases ok1
                        · obtain ⟨Fe, hFe, hBackE⟩ := sgl_focus_errCode hStD
                          sym =>
                            fsteps_nogrp; tactic =>
                              exact hFail { outL with errCode := bwenErrDualNonfin } _ _ hStD.1
                                (hBackE bwenErrDualNonfin _
                                  (by dsimp only [bwenErrDualNonfin]; fperm))
                        · sym =>
                            fsteps_nogrp; tactic =>
                              refine hJafterDot _ _ mD hStD.1.2.2.1 hStD.1.2.2.2.1
                                (fun t ht => ?_) hStD
                              have ht0 : t = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp ht)
                              subst ht0
                              have hs4Pos : 0 < abL.s4Ws.length := hStL.1.2.2.1.symm ▸ (by decide)
                              have ha2Pos : 0 < abL.a2Ws.length := hStL.1.2.2.2.1.symm ▸ (by decide)
                              rw [list_getD_set_eq hs4Pos, list_getD_set_eq ha2Pos]
                              exact dsColDotNormOk_of_dot1 (hok1 rfl)
            clear hJ hStL
            sym =>
              fsteps_nogrp
              · tactic =>
                  have hj4 : (j + 4#64).toNat = j.toNat + 4 :=
                    bv64_add4_of_lt (Nat.lt_of_lt_of_le hjLt hg1p) hMeta.2.2.2.1
                  have hle : (j + 4#64).toNat ≤ g1.toNat := by
                    rw [BitVec.toNat_add]; assumption
                  exact ⟨Or.inl rfl, hj4 ▸ hle⟩
              · tactic =>
                  exact ⟨Or.inr rfl, Nat.succ_le_of_lt hjLt⟩
        · -- Exit Loop 1 (`j = g1`): check `norm_hi <= gw`, fallback or return `0.0`
          fcall hSqrtHi; rename_i normHi hNormHi
          ftactic =>
            have hjEq := eq_of_le_not_lt hjHi (by assumption)
            fsplit_wp (ds_sgl_pure_fallback_wp hAddHi hSubHi hMulHi hSqrtHi hDot
              hMeta hCtx (Nat.le_of_lt hg01) hg1p hgwF hCacheL hjEq hXdone hSqInv hNormHi
              hStL hQ')

#assert_std3 bwen_ds_sgl_pure_eval_wp

end LeanQbe.T.Examples.NumOpt.Proofs.DualShard.SglPure
