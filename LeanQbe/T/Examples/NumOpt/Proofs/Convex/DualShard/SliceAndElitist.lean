/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Helpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualShard.SliceAndElitist`: BWEN Slice WP Proofs (`<= std3`)

Verifies `bwen_ds_bwen_slice_eval` (`bwen_dual_shard.h`), plus reusable 4-col/1-col chunk
dot-norm and `bwen_ds_soft_hi` lemmas shared with downstream DualShard proofs.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk false
set_option framecalc.normIdx false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualShard.SliceAndElitist

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.DualShard
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Helpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf

/-! ## 0. Private Pure Arithmetic, Rat & Spatial Helpers -/

private theorem dim_lt_2p58 {x : Nat} (h : x ≤ bwenMaxDim) : x < 2 ^ 58 :=
  Nat.lt_of_le_of_lt h (by decide)
private theorem bv64_add_toNat_dim {a b : BitVec 64} {m : Nat}
    (hle : a.toNat + b.toNat ≤ m) (hm : m ≤ bwenMaxDim) : (a + b).toNat = a.toNat + b.toNat :=
  bv64_add_toNat a b (Nat.lt_of_le_of_lt (Nat.le_trans hle hm) (by decide))
private theorem bv64_add4_toNat_dim {j : BitVec 64} {m : Nat}
    (hle : j.toNat ≤ m) (hm : m ≤ bwenMaxDim) : (j + 4).toNat = j.toNat + 4 :=
  bv64_add_toNat j (4 : BitVec 64)
    (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans hle hm) 4) (by decide))
private theorem bv64_add1_toNat_le4 {k : BitVec 64} {cnt : Nat}
    (hk : k.toNat < cnt) (hc : cnt ≤ 4) : (k + 1).toNat = k.toNat + 1 :=
  bv64_add1_toNat k (Nat.lt_of_le_of_lt (Nat.le_trans hk hc) (by decide))
private theorem dec_sub_add1 {k : BitVec 64} {cnt : Nat}
    (hk : k.toNat < cnt) (hc : cnt ≤ 4) : cnt - (k + 1).toNat < cnt - k.toNat := by
  rw [bv64_add1_toNat_le4 hk hc]; exact Nat.sub_lt_sub_left hk (Nat.lt_succ_self _)
private theorem rat_sub_le_of_le {a b c d : Rat} (h1 : a ≤ b) (h2 : b - c ≤ d) : a - c ≤ d := by
  rw [Rat.sub_eq_add_neg]; rw [Rat.sub_eq_add_neg] at h2
  exact Rat.le_trans (Rat.add_le_add_right.mpr h1) h2
private theorem rat_add_le_trans {a b c d e : Rat}
    (h1 : a ≤ c) (h2 : b ≤ d) (h3 : c + d ≤ e) : a + b ≤ e :=
  Rat.le_trans (Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)) h3
private theorem xWs_slice_len {xWs : List (BitVec 64)} {n p j k : Nat}
    (hxL : xWs.length = n * p) (hjk : j + k ≤ p) :
    ((xWs.drop (j * n)).take (k * n)).length = k * n := by
  rw [List.length_take, List.length_drop, hxL]
  have h1 : j * n + k * n ≤ n * p := by
    rw [← Nat.add_mul, Nat.mul_comm n p]; exact Nat.mul_le_mul_right n hjk
  exact Nat.min_eq_left (Nat.le_sub_of_add_le' h1)
private theorem scr_idx_ok {sb j0 x j1 len : Nat}
    (hsb : sb ≤ j0) (hlen : j1 - sb ≤ len) (hj0 : j0 ≤ x) (hx : x < j1) :
    sb ≤ x ∧ x - sb < len :=
  ⟨Nat.le_trans hsb hj0,
   Nat.lt_of_lt_of_le (Nat.sub_lt_sub_right (Nat.le_trans hsb hj0) hx) hlen⟩
private theorem rangeSum_update {p g0 j : Nat} (hg0 : g0 ≤ j) (hj : j < p)
    (f : Fin p → Rat) (val : Rat) :
    rangeSum g0 (j + 1) (fun k : Fin p => if k.val = j then val else f k) =
      rangeSum g0 j f + val := by
  rw [rangeSum_step hg0 hj]
  have hhead : rangeSum g0 j (fun k : Fin p => if k.val = j then val else f k) = rangeSum g0 j f :=
    rangeSum_congr fun k _ hk2 => by simp only [Nat.ne_of_lt hk2, ↓reduceIte]
  rw [hhead]; simp only [↓reduceIte]
private theorem f64_le_of_not_gt {a b : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (hng : fcmpLeaf .gt .d a b = false) : f64ValRat a ≤ f64ValRat b := by
  by_cases hgt : f64ValRat b < f64ValRat a
  · have ht := (fcmpLeaf_eq_rat_gt ha hb).mpr hgt; rw [hng] at ht; cases ht
  · exact Rat.not_lt.mp hgt

private def DsAuxTail (out : BwenDsOutStruct) (ab : DsAuxBufs) : Mem 64 → Prop :=
  (if out.pCacheVlo = 0#64 then emp
   else array64 out.pCacheVlo ab.vloWs ⋆ array64 out.pCacheVhi ab.vhiWs ⋆
        array64 out.pCacheCn ab.cnWs) ⋆
  (if out.pScreenOut = 0#64 then emp else array (t := i8) out.pScreenOut ab.scrBs)
private def DsAuxLensEq (ab ab0 : DsAuxBufs) : Prop :=
  ab.s4Ws.length = 4 ∧ ab.a2Ws.length = 4 ∧
  ab.vloWs.length = ab0.vloWs.length ∧ ab.vhiWs.length = ab0.vhiWs.length ∧
  ab.cnWs.length = ab0.cnWs.length ∧ ab.scrBs.length = ab0.scrBs.length
private def DsSliceMem (probPtr betaPtr thetaPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (betaWs thetaWs : List (BitVec 64))
    (outL out0 : BwenDsOutStruct) (abL : DsAuxBufs) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
    BwenDsOutMem outPtr outL ⋆ DsAuxMem out0 abL ⋆ R
private def SliceColsOk (pb : ProbBufs) (n : Nat) (betaWs : List (BitVec 64))
    (j0 hi : Nat) : Prop :=
  ∀ c : Nat, j0 ≤ c → c < hi →
    ValidatedColMeta pb c ∧ ValidatedColX pb n c ∧ ColBoxFeas pb c (betaWs.getD c 0#64)
private def SliceConjInv (ps : BwenProbStruct) (pb : ProbBufs)
    (thetaWs : List (BitVec 64)) (j0 hi : Nat) (conjHi : BitVec 64) : Prop :=
  f64IsFinite conjHi = true → ∀ (P : UnifiedProb), ValidatedProb ps pb P →
    ∃ cVec : RVec P.p, rangeSum j0 hi cVec ≤ f64ValRat conjHi ∧
      ∀ k : Fin P.p, j0 ≤ k.val → k.val < hi →
        ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
          P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) k * z ≤ P.penCoord k z + cVec k
private def SliceRegInv (ps : BwenProbStruct) (pb : ProbBufs)
    (betaWs : List (BitVec 64)) (j0 hi : Nat) (regHi : BitVec 64) : Prop :=
  f64IsFinite regHi = true → ∀ (P : UnifiedProb), ValidatedProb ps pb P →
    rangeSum j0 hi (fun c => P.penCoord c (f64ValRat (betaWs.getD c.val 0#64))) ≤ f64ValRat regHi

/-! ## 1. Reusable 4-Col / 1-Col Dot-Norm & Elitist Pure Math Helpers -/

@[expose] public def DsColDotNormOk (pb : ProbBufs) (n : Nat) (thetaWs : List (BitVec 64))
    (j : Nat) (s a2 : BitVec 64) : Prop :=
  ValidatedColX pb n j ∧
  f64IsFinite s = true ∧ f64IsFinite a2 = true ∧ 0 ≤ f64ValRat a2 ∧
  let xVec : RVec n := fun i => f64ValRat (pb.xWs.getD (j * n + i.val) 0#64)
  let tVec : RVec n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  (∃ d c_eta, d ≤ n ∧ c_eta ≤ (n : Rat) * ratPow (1 + u64) d ∧
    (f64ValRat s - dot xVec tVec).abs ≤
      (ratPow (1 + u64) d - 1) * finSum (fun i => (xVec i * tVec i).abs) + c_eta * eta64) ∧
  (∃ d c_eta, d ≤ n ∧ c_eta ≤ (n : Rat) * ratPow (1 + u64) d ∧
    (f64ValRat a2 - normSq xVec).abs ≤
      (ratPow (1 + u64) d - 1) * normSq xVec + c_eta * eta64)

public theorem dsColDotNormOk_of_dot4 {pb : ProbBufs} {n j : Nat}
    {thetaWs s4' a2' : List (BitVec 64)}
    (h4 : ∀ k : Fin 4,
      let x4Ws := (pb.xWs.drop (j * n)).take (4 * n)
      let sk := s4'.getD k.val 0#64
      let a2k := a2'.getD k.val 0#64
      let xkVec : RVec n := fun i => f64ValRat (x4Ws.getD (k.val * n + i.val) 0#64)
      let tVec : RVec n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
      f64IsFinite sk = true ∧ f64IsFinite a2k = true ∧ 0 ≤ f64ValRat a2k ∧
      (∀ i : Fin n, f64IsFinite (x4Ws.getD (k.val * n + i.val) 0#64) = true) ∧
      (∃ d c_eta, d ≤ n ∧ c_eta ≤ (n : Rat) * ratPow (1 + u64) d ∧
        (f64ValRat sk - dot xkVec tVec).abs ≤
          (ratPow (1 + u64) d - 1) * finSum (fun i => (xkVec i * tVec i).abs) + c_eta * eta64) ∧
      (∃ d c_eta, d ≤ n ∧ c_eta ≤ (n : Rat) * ratPow (1 + u64) d ∧
        (f64ValRat a2k - normSq xkVec).abs ≤
          (ratPow (1 + u64) d - 1) * normSq xkVec + c_eta * eta64))
    (k : Nat) (hk : k < 4) :
    DsColDotNormOk pb n thetaWs (j + k) (s4'.getD k 0#64) (a2'.getD k 0#64) := by
  have hk4 := h4 ⟨k, hk⟩
  have hget : ∀ i : Fin n,
      ((pb.xWs.drop (j * n)).take (4 * n)).getD (k * n + i.val) 0#64 =
      pb.xWs.getD ((j + k) * n + i.val) 0#64 := fun i => by
    have hlt : k * n + i.val < 4 * n := by
      have h1 : (k + 1) * n ≤ 4 * n := Nat.mul_le_mul_right n hk
      rw [Nat.add_mul, Nat.one_mul] at h1
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt (k * n)) h1
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hlt, ↓reduceIte, List.getElem?_drop]
    congr 2; rw [Nat.add_mul, Nat.add_assoc]
  have hxEq : (fun i : Fin n =>
    f64ValRat (((pb.xWs.drop (j * n)).take (4 * n)).getD (k * n + i.val) 0#64)) =
      (fun i : Fin n => f64ValRat (pb.xWs.getD ((j + k) * n + i.val) 0#64)) :=
    funext fun i => by rw [hget i]
  rcases hk4 with ⟨hsF, haF, haNN, hxFin, hS, hA⟩
  refine ⟨fun i => by rw [← hget i]; exact hxFin i, hsF, haF, haNN, ?_, ?_⟩
  · rcases hS with ⟨d, c, hd, hc, hbd⟩
    rw [hxEq] at hbd; exact ⟨d, c, hd, hc, hbd⟩
  · rw [hxEq] at hA; exact hA

public theorem list_getD_set_eq {α : Type _} (xs : List α) (k : Nat) (v : α) {d : α}
    (hk : k < xs.length) : (xs.set k v).getD k d = v := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self hk, Option.getD_some]

public theorem dsColDotNormOk_of_dot1 {pb : ProbBufs} {n j : Nat}
    {thetaWs : List (BitVec 64)} {s0 a2_0 : BitVec 64}
    (h1 : f64IsFinite s0 = true ∧ f64IsFinite a2_0 = true ∧ 0 ≤ f64ValRat a2_0 ∧
      (∀ i : Fin n, f64IsFinite (((pb.xWs.drop (j * n)).take n).getD i.val 0#64) = true ∧
        f64IsFinite (thetaWs.getD i.val 0#64) = true) ∧
      (∃ d c_eta, d ≤ n ∧ c_eta ≤ (n : Rat) * ratPow (1 + u64) d ∧
        (f64ValRat s0 -
          dot (fun i : Fin n => f64ValRat (((pb.xWs.drop (j * n)).take n).getD i.val 0#64))
          (fun i : Fin n => f64ValRat (thetaWs.getD i.val 0#64))).abs ≤
          (ratPow (1 + u64) d - 1) * finSum (fun i : Fin n =>
            (f64ValRat (((pb.xWs.drop (j * n)).take n).getD i.val 0#64) *
             f64ValRat (thetaWs.getD i.val 0#64)).abs) + c_eta * eta64) ∧
      (∃ d c_eta, d ≤ n ∧ c_eta ≤ (n : Rat) * ratPow (1 + u64) d ∧
        (f64ValRat a2_0 - normSq (fun i : Fin n =>
          f64ValRat (((pb.xWs.drop (j * n)).take n).getD i.val 0#64))).abs ≤
          (ratPow (1 + u64) d - 1) * normSq (fun i : Fin n =>
            f64ValRat (((pb.xWs.drop (j * n)).take n).getD i.val 0#64)) + c_eta * eta64)) :
    DsColDotNormOk pb n thetaWs j s0 a2_0 := by
  have hget : ∀ i : Fin n,
      ((pb.xWs.drop (j * n)).take n).getD i.val 0#64 = pb.xWs.getD (j * n + i.val) 0#64 := fun i =>
        by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, i.isLt, ↓reduceIte,
      List.getElem?_drop]
  have hxEq : (fun i : Fin n => f64ValRat (((pb.xWs.drop (j * n)).take n).getD i.val 0#64)) =
      (fun i : Fin n => f64ValRat (pb.xWs.getD (j * n + i.val) 0#64)) :=
    funext fun i => by rw [hget i]
  rcases h1 with ⟨hsF, haF, haNN, hxFin, hS, hA⟩
  refine ⟨fun i => by rw [← hget i]; exact (hxFin i).1, hsF, haF, haNN, ?_, ?_⟩
  · rcases hS with ⟨d, c, hd, hc, hbd⟩
    refine ⟨d, c, hd, hc, ?_⟩
    simpa only [hget] using hbd
  · rw [hxEq] at hA; exact hA

public theorem array64_split_head {p : BitVec 64} {xs : List (BitVec 64)} (h : 1 ≤ xs.length) :
    array64 p xs = (cell64 p (xs.getD 0 0#64) ⋆ array64 (p + 8#64) (xs.drop 1)) := by
  cases xs with
  | nil => cases h
  | cons x tl =>
    simp only [List.getD_cons_zero, List.drop_succ_cons, List.drop_zero]
    rw [array64_cons]; rfl

public theorem array64_join_head {p : BitVec 64} {xs : List (BitVec 64)} {v : BitVec 64}
    (h : 1 ≤ xs.length) :
    (cell64 p v ⋆ array64 (p + 8#64) (xs.drop 1)) = array64 p (xs.set 0 v) := by
  cases xs with
  | nil => cases h
  | cons x tl =>
    simp only [List.drop_succ_cons, List.drop_zero, List.set_cons_zero]
    rw [array64_cons]; rfl

public theorem dsAuxMem_eq_of_meta {out1 out0 : BwenDsOutStruct} (ab : DsAuxBufs)
    (hme : DsOutMetaEq out1 out0) : DsAuxMem out1 ab = DsAuxMem out0 ab := by
  dsimp only [DsAuxMem]
  rw [hme.2.2.2.1, hme.2.2.2.2.1, hme.2.2.2.2.2.1, hme.2.2.2.2.2.2.1,
      hme.2.2.2.2.2.2.2.1, hme.2.2.2.2.2.2.2.2.1]

public theorem dsOutMetaEq_trans {a b c : BwenDsOutStruct}
    (h1 : DsOutMetaEq a b) (h2 : DsOutMetaEq b c) : DsOutMetaEq a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1,
   h1.2.2.2.1.trans h2.2.2.2.1, h1.2.2.2.2.1.trans h2.2.2.2.2.1,
   h1.2.2.2.2.2.1.trans h2.2.2.2.2.2.1, h1.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.trans h2.2.2.2.2.2.2.2.2.2⟩

public theorem dsOutMetaEq_refl (a : BwenDsOutStruct) : DsOutMetaEq a a :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem iv_max_ge {a b : BitVec 64} (ha : f64IsFinite a = true) (hb : f64IsFinite b = true) :
    let m := if fcmpLeaf .gt .d a b = true then a else b
    f64IsFinite m = true ∧ f64ValRat a ≤ f64ValRat m ∧ f64ValRat b ≤ f64ValRat m := by
  dsimp only
  by_cases h : fcmpLeaf .gt .d a b = true
  · simp only [h, ↓reduceIte]
    exact ⟨ha, Rat.le_refl, Rat.le_of_lt ((fcmpLeaf_eq_rat_gt ha hb).mp h)⟩
  · simp only [h]
    exact ⟨hb, f64_le_of_not_gt ha hb (Bool.eq_false_iff.mpr h), Rat.le_refl⟩

public theorem ds_soft_hi_bounds {sp sn m1 m2 : BitVec 64} {vLo vHi lp ln : BitVec 64}
    {v : Rat}
    (hv1 : f64ValRat vLo ≤ v) (hv2 : v ≤ f64ValRat vHi)
    (hsp : f64IsFinite sp = true → f64IsFinite vHi = true ∧ f64IsFinite lp = true ∧
      f64ValRat vHi - f64ValRat lp ≤ f64ValRat sp)
    (hsn : f64IsFinite sn = true → f64IsFinite (vLo ^^^ 0x8000000000000000#64) = true ∧
      f64IsFinite ln = true ∧
        f64ValRat (vLo ^^^ 0x8000000000000000#64) - f64ValRat ln ≤ f64ValRat sn)
    (hspF : f64IsFinite sp = true) (hsnF : f64IsFinite sn = true)
    (hm1 : m1 = if fcmpLeaf .gt .d sp sn = true then sp else sn)
    (hm2 : m2 = if fcmpLeaf .gt .d 0#64 m1 = true then 0#64 else m1) :
    f64IsFinite m2 = true ∧ 0 ≤ f64ValRat m2 ∧
    v - f64ValRat lp ≤ f64ValRat m2 ∧ -v - f64ValRat ln ≤ f64ValRat m2 := by
  have hspLe := (hsp hspF).2.2
  have hsnLe := (hsn hsnF).2.2
  rw [f64ValRat_neg] at hsnLe
  obtain ⟨hm1F, hm1GeSp, hm1GeSn⟩ := hm1 ▸ iv_max_ge hspF hsnF
  obtain ⟨hm2F, hm2Ge0, hm2GeM1⟩ := hm2 ▸ iv_max_ge f64IsFinite_zero hm1F
  rw [f64ValRat_zero] at hm2Ge0
  exact ⟨hm2F, hm2Ge0,
    Rat.le_trans (rat_sub_le_of_le hv2 hspLe) (Rat.le_trans hm1GeSp hm2GeM1),
    Rat.le_trans (rat_sub_le_of_le (Rat.neg_le_neg hv1) hsnLe) (Rat.le_trans hm1GeSn hm2GeM1)⟩

/-! ## 2. Private Invariant-Step & `cell64` Focus Helpers -/

private theorem dualCtxSound_of_metaEq {n : Nat} {thetaWs : List (BitVec 64)}
    {out2 out0 : BwenDsOutStruct} (hCtx : DualCtxSound n thetaWs out0)
    (hme : DsOutMetaEq out2 out0) : DualCtxSound n thetaWs out2 := by
  dsimp only [DualCtxSound] at hCtx ⊢
  rw [hme.1, hme.2.1, hme.2.2.1]; exact hCtx

private theorem sliceConjInv_step {ps : BwenProbStruct} {pb : ProbBufs}
    {thetaWs : List (BitVec 64)} {j0 : Nat} {j k2 conjK cj conjNext : BitVec 64}
    (hConjK2 : SliceConjInv ps pb thetaWs j0 (j.toNat + k2.toNat) conjK)
    (hConjNext : f64IsFinite conjNext = true →
      f64IsFinite conjK = true ∧ f64IsFinite cj = true ∧
        f64ValRat conjK + f64ValRat cj ≤ f64ValRat conjNext)
    (hcjF : f64IsFinite cj = true)
    (hcj : f64IsFinite cj = true → ∀ (P : UnifiedProb), ValidatedProb ps pb P →
      ∀ (hj : (j + k2).toNat < P.p) (z : Rat),
        let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
        loSat (P.lo ⟨(j + k2).toNat, hj⟩) z → hiSat (P.hi ⟨(j + k2).toNat, hj⟩) z →
        P.xtVec θ ⟨(j + k2).toNat, hj⟩ * z ≤ P.penCoord ⟨(j + k2).toNat, hj⟩ z + f64ValRat cj)
    (hj0 : j0 ≤ j.toNat + k2.toNat) (hjk2 : (j + k2).toNat = j.toNat + k2.toNat)
    (hjk2Lt : j.toNat + k2.toNat < ps.p.toNat) :
    SliceConjInv ps pb thetaWs j0 (j.toNat + k2.toNat + 1) conjNext := by
  intro hCN P hVal
  obtain ⟨hckF, _, haddLe⟩ := hConjNext hCN
  obtain ⟨cPrev, hsumP, hbdP⟩ := hConjK2 hckF P hVal
  have hPp := hVal.2.1
  let cNext : RVec P.p := fun c => if c.val = j.toNat + k2.toNat then f64ValRat cj else cPrev c
  refine ⟨cNext, ?_, fun c hc1 hc2 z hloS hhiS => ?_⟩
  · have hstep := rangeSum_update (p := P.p) (g0 := j0) (j := j.toNat + k2.toNat)
      hj0 (hPp ▸ hjk2Lt) cPrev (f64ValRat cj)
    change rangeSum j0 (j.toNat + k2.toNat + 1) cNext ≤ _
    dsimp only [cNext]; rw [hstep]
    exact rat_add_le_trans hsumP Rat.le_refl haddLe
  · dsimp only [cNext]
    by_cases heq : c.val = j.toNat + k2.toNat
    · simp only [heq, ↓reduceIte]
      have h1 := hcj hcjF P hVal (hPp ▸ (hjk2 ▸ hjk2Lt)) z
      have hfin : (⟨(j + k2).toNat, hPp ▸ (hjk2 ▸ hjk2Lt)⟩ : Fin P.p) = c :=
        Fin.ext (hjk2.trans heq.symm)
      rw [hfin] at h1; exact h1 hloS hhiS
    · simp only [heq, ↓reduceIte]
      exact hbdP c hc1 (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hc2) heq) z hloS hhiS

private theorem sliceRegInv_step {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs : List (BitVec 64)} {j0 : Nat} {j k regK cr regNext : BitVec 64}
    (hRegK : SliceRegInv ps pb betaWs j0 (j.toNat + k.toNat) regK)
    (hRegNext : f64IsFinite regNext = true →
      f64IsFinite regK = true ∧ f64IsFinite cr = true ∧
        f64ValRat regK + f64ValRat cr ≤ f64ValRat regNext)
    (hcr : f64IsFinite cr = true → ∀ (P : UnifiedProb), ValidatedProb ps pb P →
      ∀ (hj : (j + k).toNat < P.p),
        P.penCoord ⟨(j + k).toNat, hj⟩ (f64ValRat (betaWs.getD (j.toNat + k.toNat) 0#64)) ≤
          f64ValRat cr)
    (hj0 : j0 ≤ j.toNat + k.toNat) (hjk : (j + k).toNat = j.toNat + k.toNat)
    (hjkLt : j.toNat + k.toNat < ps.p.toNat) :
    SliceRegInv ps pb betaWs j0 (j.toNat + k.toNat + 1) regNext := by
  intro hRN P hVal
  obtain ⟨hregKF, hcrF, haddLe⟩ := hRegNext hRN
  have hPrev := hRegK hregKF P hVal
  have hPp := hVal.2.1
  have hStep := hcr hcrF P hVal (hPp ▸ (hjk ▸ hjkLt))
  have hRS := rangeSum_step (p := P.p) (g0 := j0) (j := j.toNat + k.toNat)
    hj0 (hPp ▸ hjkLt) (fun c => P.penCoord c (f64ValRat (betaWs.getD c.val 0#64)))
  rw [hRS]
  have hEqC : (⟨(j + k).toNat, hPp ▸ (hjk ▸ hjkLt)⟩ : Fin P.p) =
      ⟨j.toNat + k.toNat, hPp ▸ hjkLt⟩ := Fin.ext hjk
  rw [hEqC] at hStep
  exact rat_add_le_trans hPrev hStep haddLe

private theorem sliceColsOk_extend {pb : ProbBufs} {n j0 j cnt : Nat} {betaWs : List (BitVec 64)}
    (hColsDone : SliceColsOk pb n betaWs j0 j)
    (hColsCnt : ∀ t : Nat, t < cnt →
      ValidatedColMeta pb (j + t) ∧ ColBoxFeas pb (j + t) (betaWs.getD (j + t) 0#64))
    (hDotOk : ∀ t : Nat, t < cnt → ValidatedColX pb n (j + t)) :
    SliceColsOk pb n betaWs j0 (j + cnt) := by
  intro c hc1 hc2
  by_cases hlt : c < j
  · exact hColsDone c hc1 hlt
  · have hjLeC : j ≤ c := Nat.not_lt.mp hlt
    have ht : c - j < cnt :=
      Nat.lt_of_add_lt_add_left
        (show j + (c - j) < j + cnt by rw [Nat.add_sub_cancel' hjLeC]; exact hc2)
    have hcm := hColsCnt (c - j) ht
    have hdx := hDotOk (c - j) ht
    rw [Nat.add_sub_cancel' hjLeC] at hcm hdx
    exact ⟨hcm.1, hdx, hcm.2⟩

private theorem bwenProbMem_split_n (p : BitVec 64) (ps : BwenProbStruct) :
    BwenProbMem p ps = (cell64 p ps.n ⋆ array64 (p + 8#64) ps.toWords.tail) := by
  dsimp only [BwenProbMem, BwenProbStruct.toWords, List.tail_cons]; exact array64_cons p ps.n _
private theorem array64_pair (p a b : BitVec 64) :
    array64 p [a, b] = (cell64 p a ⋆ cell64 (p + 8#64) b) := by
  rw [array64_cons, array64_cons, array64_nil, sep_emp]; rfl
private theorem array64_single (p a : BitVec 64) : array64 p [a] = cell64 p a := by
  rw [array64_cons, array64_nil, sep_emp]
private def ProbTail (ps : BwenProbStruct) (pb : ProbBufs) : Mem 64 → Prop :=
  array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
  array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
  array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
  (if ps.nGroups = 0#64 then emp
   else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
        array (t := i32) ps.pGroupKind pb.gKindWs ⋆ array64 ps.pGroupW pb.gWws)
private def DsOutEntryRest (p : BitVec 64) (s : BwenDsOutStruct) : Mem 64 → Prop :=
  array64 p [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi, s.tmp_lo, s.tmp_hi,
    s.inv_1mc_hi, s.ct_hi, s.eta_n, s.partial_conj_hi, s.partial_reg_hi] ⋆
  array64 (p + 104#64) [s.pCacheVlo, s.pCacheVhi, s.pCacheCn, s.pScreenOut,
    s.screenBase, s.certified] ⋆ cell64 (p + 160#64) s.errCode
private theorem bwenDsOutMem_split_entry (p : BitVec 64) (s : BwenDsOutStruct) :
    BwenDsOutMem p s =
      (cell64 (p + 88#64) s.pS4 ⋆ cell64 (p + 96#64) s.pA2_4 ⋆
        cell64 (p + 152#64) s.screenedCount ⋆ DsOutEntryRest p s) := by
  let a0 := [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi, s.tmp_lo, s.tmp_hi,
    s.inv_1mc_hi, s.ct_hi, s.eta_n, s.partial_conj_hi, s.partial_reg_hi]
  let a1 := [s.pCacheVlo, s.pCacheVhi, s.pCacheCn, s.pScreenOut, s.screenBase, s.certified]
  change array64 p (a0 ++ ([s.pS4, s.pA2_4] ++ (a1 ++ [s.screenedCount, s.errCode]))) = _
  rw [array64_append, array64_append, array64_append, array64_pair, array64_pair]
  rw [show BitVec.ofNat 64 (8 * a0.length) = 88#64 from rfl,
      show BitVec.ofNat 64 (8 * [s.pS4, s.pA2_4].length) = 16#64 from rfl,
      show BitVec.ofNat 64 (8 * a1.length) = 48#64 from rfl]
  simp only [BitVec.add_assoc]
  rw [show (88#64 : BitVec 64) + 8#64 = 96#64 from rfl,
      show (88#64 : BitVec 64) + 16#64 = 104#64 from rfl,
      show (88#64 : BitVec 64) + (16#64 + 48#64) = 152#64 from rfl,
      show (88#64 : BitVec 64) + (16#64 + (48#64 + 8#64)) = 160#64 from rfl]
  fperm [DsOutEntryRest]
private def DsOutExitRest (p : BitVec 64) (s : BwenDsOutStruct) : Mem 64 → Prop :=
  array64 p [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi, s.tmp_lo, s.tmp_hi,
    s.inv_1mc_hi, s.ct_hi, s.eta_n] ⋆
  array64 (p + 88#64) [s.pS4, s.pA2_4, s.pCacheVlo, s.pCacheVhi, s.pCacheCn,
    s.pScreenOut, s.screenBase, s.certified, s.screenedCount]
private theorem bwenDsOutMem_split_exit (p : BitVec 64) (s : BwenDsOutStruct) :
    BwenDsOutMem p s =
      (cell64 (p + 72#64) s.partial_conj_hi ⋆ cell64 (p + 80#64) s.partial_reg_hi ⋆
        cell64 (p + 160#64) s.errCode ⋆ DsOutExitRest p s) := by
  let a0 := [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi, s.tmp_lo, s.tmp_hi,
    s.inv_1mc_hi, s.ct_hi, s.eta_n]
  let a1 := [s.pS4, s.pA2_4, s.pCacheVlo, s.pCacheVhi, s.pCacheCn,
    s.pScreenOut, s.screenBase, s.certified, s.screenedCount]
  change array64 p (a0 ++ ([s.partial_conj_hi, s.partial_reg_hi] ++ (a1 ++ [s.errCode]))) = _
  rw [array64_append, array64_append, array64_append, array64_pair, array64_single]
  rw [show BitVec.ofNat 64 (8 * a0.length) = 72#64 from rfl,
      show BitVec.ofNat 64 (8 * [s.partial_conj_hi, s.partial_reg_hi].length) = 16#64 from rfl,
      show BitVec.ofNat 64 (8 * a1.length) = 72#64 from rfl]
  simp only [BitVec.add_assoc]
  rw [show (72#64 : BitVec 64) + 8#64 = 80#64 from rfl,
      show (72#64 : BitVec 64) + 16#64 = 88#64 from rfl,
      show (72#64 : BitVec 64) + (16#64 + 72#64) = 160#64 from rfl]
  fperm [DsOutExitRest]

private theorem slice_focus_pX {probPtr betaPtr thetaPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs thetaWs : List (BitVec 64)}
    {outL out0 : BwenDsOutStruct} {abL : DsAuxBufs} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : DsSliceMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL out0 abL R m) :
    ∃ F : Mem 64 → Prop, (cell64 (probPtr + 24#64) ps.pX ⋆ F) m ∧
      (True → DsSliceMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL out0 abL R m) :=
  ⟨_, by
    dsimp only [DsSliceMem, ProbMem, BwenProbMem] at hm
    rw [array64_cell_out probPtr ps.toWords 3 (show 3 < 13 from by decide)] at hm
    exact fperm% hm, fun _ => hm⟩

private theorem slice_focus_errCode {probPtr betaPtr thetaPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs thetaWs : List (BitVec 64)}
    {outL out0 : BwenDsOutStruct} {abL : DsAuxBufs} {R : Mem 64 → Prop} {m : Mem 64}
    (hme : DsOutMetaEq outL out0)
    (hm : DsSliceMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL out0 abL R m) :
    ∃ F : Mem 64 → Prop, (cell64 (outPtr + 160#64) outL.errCode ⋆ F) m ∧
      ∀ (code : BitVec 64) (m' : Mem 64), (cell64 (outPtr + 160#64) code ⋆ F) m' →
        (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
          BwenDsOutMem outPtr { outL with errCode := code } ⋆
          DsAuxMem { outL with errCode := code } abL ⋆ R) m' := by
  dsimp only [DsSliceMem, BwenDsOutMem] at hm
  rw [array64_cell_out outPtr outL.toWords 20 (show 20 < 21 from by decide)] at hm
  refine ⟨_, fperm% hm, fun code m' hm' => ?_⟩
  have hset : outL.toWords.set 20 code =
      ({ outL with errCode := code } : BwenDsOutStruct).toWords := rfl
  rw [dsAuxMem_eq_of_meta (out1 := { outL with errCode := code }) abL hme]
  dsimp only [BwenDsOutMem]
  rw [← hset, ← array64_cell_in outPtr outL.toWords 20 code (show 20 < 21 from by decide)]
  exact fperm% hm'

/-! ## 3. `bwen_ds_bwen_slice_eval_wp` (with `c0_subexpr!` split of dot4/dot1 + col_finish) -/

private c0_subexpr! dsBwenSliceDotFinSub from bwen_ds_bwen_slice_eval_body at
  [to_group, body 0, to_jnz, jnzT, to_group, body 0, to_group, body 0, to_jnz, jnzF]

private theorem ds_bwen_slice_dot_finish_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {Jl : Cont [f64, f64, i64]}
    {probPtr j0 j1 betaPtr thetaPtr outPtr nVal s4Ptr a2Ptr conjHi regK j cnt : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs thetaWs : List (BitVec 64)}
    {out0 outL : BwenDsOutStruct} {ab0 abL : DsAuxBufs} {R : Mem 64 → Prop} {mL : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    (hDot4 : Γ.Has "iv_dot4_and_norm_f64" ivDot4AndNormF64Spec)
    (hColFin : Γ.Has "bwen_ds_bwen_col_finish" bwenDsBwenColFinishSpec)
    (hMeta : ValidatedMeta ps pb) (hCtx : DualCtxSound ps.n.toNat thetaWs out0)
    (hj1p : j1.toNat ≤ ps.p.toNat)
    (hCacheL : out0.pCacheVlo ≠ 0#64 →
      ab0.vloWs.length = ps.p.toNat ∧ ab0.vhiWs.length = ps.p.toNat ∧ ab0.cnWs.length = ps.p.toNat)
    (hScrL : out0.pScreenOut ≠ 0#64 →
      out0.screenBase.toNat ≤ j0.toNat ∧ j1.toNat - out0.screenBase.toNat ≤ ab0.scrBs.length)
    (hnEq : nVal = ps.n) (hs4pEq : s4Ptr = out0.pS4) (ha2pEq : a2Ptr = out0.pA2_4)
    (hj0Le : j0.toNat ≤ j.toNat) (hjLt : j.toNat < j1.toNat)
    (hcntCases : cnt = 4#64 ∨ cnt = 1#64) (hcntBound : j.toNat + cnt.toNat ≤ j1.toNat)
    (hColsDone : SliceColsOk pb ps.n.toNat betaWs j0.toNat j.toNat)
    (hColsCnt : ∀ t : Nat, t < cnt.toNat →
      ValidatedColMeta pb (j.toNat + t) ∧
        ColBoxFeas pb (j.toNat + t) (betaWs.getD (j.toNat + t) 0#64))
    (hConjInv : SliceConjInv ps pb thetaWs j0.toNat j.toNat conjHi)
    (hRegCnt : SliceRegInv ps pb betaWs j0.toNat (j.toNat + cnt.toNat) regK)
    (hmeL : DsOutMetaEq outL out0) (hLensL : DsAuxLensEq abL ab0)
    (hmL : DsSliceMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL out0 abL R mL)
    (hFail : ∀ (out' : BwenDsOutStruct) (ab' : DsAuxBufs) (m' : Mem 64),
      DsOutMetaEq out' out0 → DsAuxLensEq ab' ab0 →
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr out' ⋆ DsAuxMem out' ab' ⋆ R) m' → Q (false, ()) m')
    (hStepOuter : ∀ (conjK : BitVec 64) (out2 : BwenDsOutStruct) (ab2 : DsAuxBufs) (m2 : Mem 64),
      DsOutMetaEq out2 out0 → DsAuxLensEq ab2 ab0 →
      SliceColsOk pb ps.n.toNat betaWs j0.toNat (j + cnt).toNat →
      SliceConjInv ps pb thetaWs j0.toNat (j + cnt).toNat conjK →
      SliceRegInv ps pb betaWs j0.toNat (j + cnt).toNat regK →
      DsSliceMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out2 out0 ab2 R m2 →
      Jl (conjK, regK, j + cnt, ()) m2) :
    wp Γ Q X (dsBwenSliceDotFinSub probPtr thetaPtr outPtr nVal s4Ptr a2Ptr (Jl,
      ()) conjHi j cnt regK) mL := by
  subst hnEq; subst hs4pEq; subst ha2pEq
  dsimp only [dsBwenSliceDotFinSub]
  have hn58 : ps.n.toNat < 2 ^ 58 := dim_lt_2p58 hMeta.2.1
  have hpM : ps.p.toNat ≤ bwenMaxDim := hMeta.2.2.2.1
  have hthL : thetaWs.length = ps.n.toNat := hCtx.1
  have hcntLe4 : cnt.toNat ≤ 4 := by rcases hcntCases with rfl | rfl <;> decide
  rcases hLensL with ⟨hs4L, ha2L, hv1L, hv2L, hcnL, hscrL⟩
  sym =>
    fsteps_nogrp
    fstep
    ftactic =>
      have hJafterDot : ∀ (s4N a2N : List (BitVec 64)) (mD : Mem 64),
          s4N.length = 4 → a2N.length = 4 →
          (∀ t : Nat, t < cnt.toNat →
            DsColDotNormOk pb ps.n.toNat thetaWs (j.toNat + t)
              (s4N.getD t 0#64) (a2N.getD t 0#64)) →
          DsSliceMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL out0
            { abL with s4Ws := s4N, a2Ws := a2N } R mD →
          J () mD := by
        intro s4N a2N mD hs4NL ha2NL hDotOk hmD
        apply hJ () mD
        let abD : DsAuxBufs := { abL with s4Ws := s4N, a2Ws := a2N }
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_loop_inv (ts := [f64, i64])
              (fun (conjK, k2, ()) m2 =>
                k2.toNat ≤ cnt.toNat ∧
                SliceConjInv ps pb thetaWs j0.toNat (j.toNat + k2.toNat) conjK ∧
                ∃ (out2 : BwenDsOutStruct) (ab2 : DsAuxBufs),
                  DsOutMetaEq out2 out0 ∧
                  ab2.s4Ws = s4N ∧ ab2.a2Ws = a2N ∧
                  ab2.vloWs.length = ab0.vloWs.length ∧ ab2.vhiWs.length = ab0.vhiWs.length ∧
                  ab2.cnWs.length = ab0.cnWs.length ∧ ab2.scrBs.length = ab0.scrBs.length ∧
                  DsSliceMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs
                    out2 out0 ab2 R m2)
              (fun (_, k2, ()) _ => cnt.toNat - k2.toNat)
              (fun Jk2 hJk2 => by
                sym => fsteps_nogrp; tactic =>
                  have h0 : ((0 : BitVec 64)).toNat = 0 := rfl
                  exact ⟨by rw [h0]; exact Nat.zero_le _,
                    fun hF P hVal => by rw [h0, Nat.add_zero]; exact hConjInv hF P hVal,
                    outL, abD, hmeL, rfl, rfl, hv1L, hv2L, hcnL, hscrL, hmD⟩)
              (fun Jk2 (conjK, k2, ()) m2 hinvK2 ihK2 => ?_)
            rcases hinvK2 with ⟨hk2Le, hConjK2, out2, ab2, hme2,
              hs4Eq, ha2Eq, hv1L2, hv2L2, hcnL2, hscrL2, hm2⟩
            have hm2U : (array64 out0.pS4 s4N ⋆ array64 out0.pA2_4 a2N ⋆
                Shield (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                 array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr out2 ⋆
                 DsAuxTail out0 ab2 ⋆ R)) m2 := by
              rw [← hs4Eq, ← ha2Eq]
              exact fperm% [DsSliceMem, DsAuxMem, DsAuxTail, Shield] hm2
            clear hm2
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hm2 : DsSliceMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs
                      out2 out0 ab2 R m2 := by
                    rw [← hs4Eq, ← ha2Eq] at hm2U
                    exact fperm% [DsSliceMem, DsAuxMem, DsAuxTail, Shield] hm2U
                  clear hm2U
                  have hk2Lt : k2.toNat < cnt.toNat := by assumption
                  have hjk2Le : j.toNat + k2.toNat < j1.toNat :=
                    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk2Lt _) hcntBound
                  have hjk2Lt' : j.toNat + k2.toNat < ps.p.toNat := Nat.lt_of_lt_of_le hjk2Le hj1p
                  have hjk2 : (j + k2).toNat = j.toNat + k2.toNat :=
                    bv64_add_toNat_dim (Nat.le_of_lt hjk2Lt') hpM
                  have hs4Lt : k2.toNat < s4N.length := hs4NL ▸ Nat.lt_of_lt_of_le hk2Lt hcntLe4
                  have ha2Lt : k2.toNat < a2N.length := ha2NL ▸ Nat.lt_of_lt_of_le hk2Lt hcntLe4
                  have hdn := hDotOk k2.toNat hk2Lt
                  refine head_wp_call
                    (vs := (probPtr, j + k2, s4N[k2.toNat]'hs4Lt,
                      a2N[k2.toNat]'ha2Lt, thetaPtr, outPtr, ())) rfl
                    (hColFin (probPtr, j + k2, s4N[k2.toNat]'hs4Lt,
                      a2N[k2.toNat]'ha2Lt, thetaPtr, outPtr, ()) m2 _ X
                      ⟨ps, pb, thetaWs, out2, ab2, array64 betaPtr betaWs ⋆ R,
                       by rw [dsAuxMem_eq_of_meta ab2 hme2]; exact fperm% [DsSliceMem] hm2,
                       hMeta, dualCtxSound_of_metaEq hCtx hme2, hjk2 ▸ hjk2Lt',
                       hjk2 ▸ (hColsCnt k2.toNat hk2Lt).1, hjk2 ▸ hdn.1,
                       fun hne => by
                         have h := hCacheL (fun h0 => hne (hme2.2.2.2.2.2.1.trans h0))
                         exact ⟨hv1L2.trans h.1, hv2L2.trans h.2.1, hcnL2.trans h.2.2⟩,
                       fun hne => by
                         have h := hScrL (fun h0 => hne (hme2.2.2.2.2.2.2.2.2.1.trans h0))
                         rw [hme2.2.2.2.2.2.2.2.2.2, hscrL2, hjk2]
                         exact scr_idx_ok h.1 h.2
                           (Nat.le_trans hj0Le (Nat.le_add_right _ _)) hjk2Le,
                       by rw [getElem_eq_getD _ 0#64 hs4Lt rfl,
                              getElem_eq_getD _ 0#64 ha2Lt rfl, hjk2]; exact hdn.2,
                       fun cj out3 ab3 m3 hme3 hs4E3 ha2E3 hv1E3 hv2E3 hcnE3 hscrE3 hm3 hcj => ?_⟩)
                  clear hm2
                  have hme30 : DsOutMetaEq out3 out0 := dsOutMetaEq_trans hme3 hme2
                  sym =>
                    fsteps_nogrp
                    · fcall hAddHi; rename_i conjNext hConjNext
                      fsteps_nogrp
                      · tactic => exact dec_sub_add1 hk2Lt hcntLe4
                      · tactic =>
                          have hk1 := bv64_add1_toNat_le4 hk2Lt hcntLe4
                          have hcjF : f64IsFinite cj = true :=
                            (f64IsFinite_iff_expMask cj).mpr (by assumption)
                          refine ⟨hk1 ▸ hk2Lt, ?_,
                            out3, ab3, hme30, hs4E3.trans hs4Eq, ha2E3.trans ha2Eq,
                            hv1E3.trans hv1L2, hv2E3.trans hv2L2, hcnE3.trans hcnL2,
                            hscrE3.trans hscrL2, by
                              rw [dsAuxMem_eq_of_meta ab3 hme30] at hm3
                              exact fperm% [DsSliceMem] hm3⟩
                          rw [hk1, ← Nat.add_assoc]
                          exact sliceConjInv_step hConjK2 hConjNext hcjF hcj
                            (Nat.le_trans hj0Le (Nat.le_add_right _ _)) hjk2 hjk2Lt'
                    · tactic =>
                        exact hFail out3 ab3 m3 hme30
                          ⟨by rw [hs4E3, hs4Eq, hs4NL], by rw [ha2E3, ha2Eq, ha2NL],
                           hv1E3.trans hv1L2, hv2E3.trans hv2L2, hcnE3.trans hcnL2,
                           hscrE3.trans hscrL2⟩ (fperm% hm3)
              · tactic =>
                  have hm2 : DsSliceMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs
                      out2 out0 ab2 R m2 := by
                    rw [← hs4Eq, ← ha2Eq] at hm2U
                    exact fperm% [DsSliceMem, DsAuxMem, DsAuxTail, Shield] hm2U
                  have hk2Eq : k2.toNat = cnt.toNat :=
                    Nat.le_antisymm hk2Le (Nat.not_lt.mp (by assumption))
                  have hjNext : (j + cnt).toNat = j.toNat + cnt.toNat :=
                    bv64_add_toNat_dim (Nat.le_trans hcntBound hj1p) hpM
                  exact hStepOuter conjK out2 ab2 m2 hme2
                    ⟨by rw [hs4Eq, hs4NL], by rw [ha2Eq, ha2NL], hv1L2, hv2L2, hcnL2, hscrL2⟩
                    (hjNext ▸ sliceColsOk_extend hColsDone hColsCnt fun t ht => (hDotOk t ht).1)
                    (hjNext ▸ hk2Eq ▸ hConjK2) (hjNext ▸ hRegCnt) hm2
      clear hJ
      obtain ⟨Fp, hmP, hRecL⟩ := slice_focus_pX hmL
      clear hmL
      rcases hcntCases with rfl | rfl
      · have h4n : (4#64).toNat = 4 := rfl
        rw [h4n] at hcntBound
        sym =>
          fsteps_nogrp
          ftactic =>
            clear hmP
            have hmD4 : (array64 out0.pS4 abL.s4Ws ⋆ array64 out0.pA2_4 abL.a2Ws ⋆
                (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
                 BwenDsOutMem outPtr outL ⋆ DsAuxTail out0 abL ⋆ R)) mL :=
              fperm% [DsSliceMem, DsAuxMem, DsAuxTail] (hRecL trivial)
            refine head_wp_call
              (vs := (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n, out0.pS4, out0.pA2_4, ())) rfl
              (hDot4 (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n, out0.pS4, out0.pA2_4, ()) mL _ X
                ⟨(pb.xWs.drop (j.toNat * ps.n.toNat)).take (4 * ps.n.toNat),
                 thetaWs, abL.s4Ws, abL.a2Ws, _, hmD4,
                 fun mR hmR =>
                   ⟨probMem_col4_slice
                      (R := array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
                        BwenDsOutMem outPtr outL ⋆ DsAuxTail out0 abL ⋆ R)
                      (fperm% hmR) hMeta (Nat.le_trans hcntBound hj1p),
                    ⟨ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ BwenDsOutMem outPtr outL ⋆
                      DsAuxTail out0 abL ⋆ R, fperm% hmR⟩⟩,
                 xWs_slice_len hMeta.2.2.2.2.2.2.2.2.2.2.2.2.1 (Nat.le_trans hcntBound hj1p),
                 hthL, hs4L, ha2L, hn58,
                 fun ok4 s4' a2' mD hs4' ha2' hmD' hok4 => ?_⟩)
            have hmDFull : DsSliceMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs
                outL out0 { abL with s4Ws := s4', a2Ws := a2' } R mD :=
              fperm% [DsSliceMem, DsAuxMem, DsAuxTail] hmD'
            clear hmD'
            cases ok4
            · obtain ⟨Fo, hmOut, hRe⟩ := slice_focus_errCode hmeL hmDFull
              clear hmDFull
              sym => fsteps_nogrp; tactic =>
                exact hFail { outL with errCode := bwenErrDualNonfin }
                  { abL with s4Ws := s4', a2Ws := a2' } _ hmeL
                  ⟨hs4', ha2', hv1L, hv2L, hcnL, hscrL⟩ (hRe bwenErrDualNonfin _ (by fperm))
            · sym => fsteps_nogrp; tactic =>
                exact hJafterDot s4' a2' mD hs4' ha2'
                  (fun t ht => dsColDotNormOk_of_dot4 (hok4 rfl).2 t ht) hmDFull
      · sym =>
          fsteps_nogrp
          ftactic =>
            clear hmP
            let tail1 := array64 (out0.pS4 + 8#64) (abL.s4Ws.drop 1) ⋆
              array64 (out0.pA2_4 + 8#64) (abL.a2Ws.drop 1) ⋆ DsAuxTail out0 abL ⋆ R
            have hmD1 : (cell64 out0.pS4 (abL.s4Ws.getD 0 0#64) ⋆
                cell64 out0.pA2_4 (abL.a2Ws.getD 0 0#64) ⋆
                (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
                 BwenDsOutMem outPtr outL ⋆ tail1)) mL := by
              have h1 : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                  array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr outL ⋆
                  array64 out0.pS4 abL.s4Ws ⋆ array64 out0.pA2_4 abL.a2Ws ⋆
                  DsAuxTail out0 abL ⋆ R) mL :=
                fperm% [DsSliceMem, DsAuxMem, DsAuxTail] (hRecL trivial)
              rw [array64_split_head (xs := abL.s4Ws) (hs4L ▸ (by decide : 1 ≤ 4)),
                  array64_split_head (xs := abL.a2Ws) (ha2L ▸ (by decide : 1 ≤ 4))] at h1
              exact fperm% [tail1] h1
            refine head_wp_call
              (vs := (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n, out0.pS4, out0.pA2_4, ())) rfl
              (hDotNorm (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n, out0.pS4, out0.pA2_4, ()) mL _ X
                ⟨(pb.xWs.drop (j.toNat * ps.n.toNat)).take ps.n.toNat,
                 thetaWs, abL.s4Ws.getD 0 0#64, abL.a2Ws.getD 0 0#64, _, hmD1,
                 fun mR hmR =>
                   ⟨probMem_col1_slice_meta
                      (R := array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
                        BwenDsOutMem outPtr outL ⋆ tail1)
                      (fperm% hmR) hMeta (Nat.lt_of_lt_of_le hjLt hj1p),
                    ⟨ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                      BwenDsOutMem outPtr outL ⋆ tail1, fperm% hmR⟩⟩,
                 by
                   have h := xWs_slice_len (k := 1) hMeta.2.2.2.2.2.2.2.2.2.2.2.2.1
                     (Nat.le_trans (Nat.succ_le_of_lt hjLt) hj1p)
                   rwa [Nat.one_mul] at h,
                 hthL, hn58,
                 fun ok1 s0 a2_0 mD hmD' hok1 => ?_⟩)
            let s4' := abL.s4Ws.set 0 s0
            let a2' := abL.a2Ws.set 0 a2_0
            have hs4' : s4'.length = 4 := by simp only [s4', List.length_set, hs4L]
            have ha2' : a2'.length = 4 := by simp only [a2', List.length_set, ha2L]
            have hmDFull : DsSliceMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs
                outL out0 { abL with s4Ws := s4', a2Ws := a2' } R mD := by
              have h1 : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                  array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr outL ⋆
                  (cell64 out0.pS4 s0 ⋆ array64 (out0.pS4 + 8#64) (abL.s4Ws.drop 1)) ⋆
                  (cell64 out0.pA2_4 a2_0 ⋆ array64 (out0.pA2_4 + 8#64) (abL.a2Ws.drop 1)) ⋆
                  DsAuxTail out0 abL ⋆ R) mD := fperm% [tail1] hmD'
              rw [array64_join_head (xs := abL.s4Ws) (hs4L ▸ (by decide : 1 ≤ 4)),
                  array64_join_head (xs := abL.a2Ws) (ha2L ▸ (by decide : 1 ≤ 4))] at h1
              exact fperm% [DsSliceMem, DsAuxMem, DsAuxTail] h1
            clear hmD'
            cases ok1
            · obtain ⟨Fo, hmOut, hRe⟩ := slice_focus_errCode hmeL hmDFull
              clear hmDFull
              sym => fsteps_nogrp; tactic =>
                exact hFail { outL with errCode := bwenErrDualNonfin }
                  { abL with s4Ws := s4', a2Ws := a2' } _ hmeL
                  ⟨hs4', ha2', hv1L, hv2L, hcnL, hscrL⟩ (hRe bwenErrDualNonfin _ (by fperm))
            · sym => fsteps_nogrp; tactic =>
                refine hJafterDot s4' a2' mD hs4' ha2' (fun t ht => ?_) hmDFull
                obtain rfl := Nat.lt_one_iff.mp ht
                rw [list_getD_set_eq abL.s4Ws 0 s0 (hs4L ▸ (by decide : 0 < 4)),
                    list_getD_set_eq abL.a2Ws 0 a2_0 (ha2L ▸ (by decide : 0 < 4))]
                exact dsColDotNormOk_of_dot1 (hok1 rfl)

public theorem bwen_ds_bwen_slice_eval_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    (hDot4 : Γ.Has "iv_dot4_and_norm_f64" ivDot4AndNormF64Spec)
    (hValCol : Γ.Has "bwen_ds_validate_col_meta" bwenDsValidateColMetaSpec)
    (hCoordReg : Γ.Has "bwen_ds_coord_reg_hi" bwenDsCoordRegHiSpec)
    (hColFin : Γ.Has "bwen_ds_bwen_col_finish" bwenDsBwenColFinishSpec) :
    ∀ xs m Q X, bwenDsBwenSliceEvalSpec xs m Q X →
      Func.wp Γ bwen_ds_bwen_slice_eval_body xs m Q X := by
  rintro ⟨probPtr, j0, j1, betaPtr, thetaPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, betaWs, thetaWs, out0, ab0, R, hm, hMeta, hCtx, hbetaL, hj01, hj1p,
     hs4L0, ha2L0, hCacheL, hScrL, hQ⟩
  dsimp only [Func.wp, bwen_ds_bwen_slice_eval_body]
  have hpM : ps.p.toNat ≤ bwenMaxDim := hMeta.2.2.2.1
  have hFail : ∀ (out' : BwenDsOutStruct) (ab' : DsAuxBufs) (m' : Mem 64),
      DsOutMetaEq out' out0 → DsAuxLensEq ab' ab0 →
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr out' ⋆ DsAuxMem out' ab' ⋆ R) m' →
      Q (false, ()) m' := fun out' ab' m' hme ⟨h1, h2, h3, h4, h5, h6⟩ hm' =>
    hQ false out' ab' m' hme h1 h2 h3 h4 h5 h6 hm' (fun h => nomatch h)
  have hmU0 : (cell64 probPtr ps.n ⋆ cell64 (outPtr + 88#64) out0.pS4 ⋆
      cell64 (outPtr + 96#64) out0.pA2_4 ⋆ cell64 (outPtr + 152#64) out0.screenedCount ⋆
      Shield (array64 (probPtr + 8#64) ps.toWords.tail ⋆ ProbTail ps pb ⋆
        array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        DsOutEntryRest outPtr out0 ⋆ DsAuxMem out0 ab0 ⋆ R)) mem := by
    dsimp only [ProbMem] at hm
    rw [bwenProbMem_split_n, bwenDsOutMem_split_entry] at hm
    exact fperm% [Shield, ProbTail] hm
  clear hm
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i mInit hmInit0
      let outInit : BwenDsOutStruct := { out0 with screenedCount := 0#64 }
      have hmInit : DsSliceMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs
          outInit out0 ab0 R mInit := by
        dsimp only [DsSliceMem, ProbMem]
        rw [bwenProbMem_split_n, bwenDsOutMem_split_entry,
            show DsOutEntryRest outPtr outInit = DsOutEntryRest outPtr out0 from rfl]
        exact fperm% [Shield, ProbTail] hmInit0
      clear hmInit0 hmU0
      refine wp_loop_inv (ts := [f64, f64, i64])
        (fun (conjHi, regHi, j, ()) mL =>
          j0.toNat ≤ j.toNat ∧ j.toNat ≤ j1.toNat ∧
          SliceColsOk pb ps.n.toNat betaWs j0.toNat j.toNat ∧
          SliceConjInv ps pb thetaWs j0.toNat j.toNat conjHi ∧
          SliceRegInv ps pb betaWs j0.toNat j.toNat regHi ∧
          ∃ (outL : BwenDsOutStruct) (abL : DsAuxBufs),
            DsOutMetaEq outL out0 ∧ DsAuxLensEq abL ab0 ∧
            DsSliceMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL out0 abL R mL)
        (fun (_, _, j, ()) _ => j1.toNat - j.toNat)
        (fun Jl hJl => by
          sym => fsteps_nogrp; tactic =>
            have hz0 : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
            refine ⟨Nat.le_refl _, hj01, fun _ h1 h2 => False.elim (Nat.not_lt_of_ge h1 h2),
              fun _ P _ => ⟨fun _ => 0, by rw [rangeSum_empty, hz0]; decide,
                fun _ h1 h2 => False.elim (Nat.not_lt_of_ge h1 h2)⟩,
              fun _ P _ => by rw [rangeSum_empty, hz0]; decide,
              outInit, ab0, dsOutMetaEq_refl out0, ⟨hs4L0, ha2L0, rfl, rfl, rfl, rfl⟩, hmInit⟩)
        (fun Jl (conjHi, regHi, j, ()) mL hinv ih => ?_)
      rcases hinv with ⟨hj0Le, hjLe1, hColsDone, hConjInv, hRegInv,
        outL, abL, hmeL, hLensL, hmL⟩
      clear hmInit
      sym =>
        fsteps_nogrp
        · -- Loop body `j < j1`: ternary `cnt = (j + 4 <= j1) ? 4 : 1`
          fstep
          ftactic =>
            have hjLt : j.toNat < j1.toNat := by assumption
            have hJcnt : ∀ cnt : BitVec 64,
                ((cnt = 4#64 ∨ cnt = 1#64) ∧ j.toNat + cnt.toNat ≤ j1.toNat) → J (cnt, ()) mL := by
              intro cnt ⟨hcntCases, hcntBound⟩
              have hcntLe4 : cnt.toNat ≤ 4 := by rcases hcntCases with rfl | rfl <;> decide
              have hcntPos : 0 < cnt.toNat := by rcases hcntCases with rfl | rfl <;> decide
              apply hJ (cnt, ()) mL
              have hmB : (array64 betaPtr betaWs ⋆
                  Shield (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
                    BwenDsOutMem outPtr outL ⋆ DsAuxMem out0 abL ⋆ R)) mL :=
                fperm% [DsSliceMem, Shield] hmL
              clear hmL
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_loop_inv_same (ts := [f64, i64])
                    (fun (regK, k, ()) =>
                      k.toNat ≤ cnt.toNat ∧
                      (∀ t : Nat, t < k.toNat →
                        ValidatedColMeta pb (j.toNat + t) ∧
                        ColBoxFeas pb (j.toNat + t) (betaWs.getD (j.toNat + t) 0#64)) ∧
                      SliceRegInv ps pb betaWs j0.toNat (j.toNat + k.toNat) regK)
                    (fun (_, k, ()) => cnt.toNat - k.toNat)
                    (fun Jk1 hJk1 => by
                      sym => fsteps_nogrp; tactic =>
                        have h0 : ((0 : BitVec 64)).toNat = 0 := rfl
                        refine ⟨by rw [h0]; exact Nat.zero_le _,
                          fun _ ht => by rw [h0] at ht; exact False.elim (Nat.not_lt_zero _ ht),
                          fun hF P hVal => by rw [h0, Nat.add_zero]; exact hRegInv hF P hVal⟩)
                    (fun Jk1 (regK, k, ()) hinvK1 ihK1 => ?_)
                  rcases hinvK1 with ⟨hkLe, hColsK, hRegK⟩
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hkLt : k.toNat < cnt.toNat := by assumption
                        have hjkLe : j.toNat + k.toNat < j1.toNat :=
                          Nat.lt_of_lt_of_le (Nat.add_lt_add_left hkLt _) hcntBound
                        have hjkLt' : j.toNat + k.toNat < ps.p.toNat :=
                          Nat.lt_of_lt_of_le hjkLe hj1p
                        have hjkBeta : j.toNat + k.toNat < betaWs.length := hbetaL ▸ hjkLt'
                        have hjk : (j + k).toNat = j.toNat + k.toNat :=
                          bv64_add_toNat_dim (Nat.le_of_lt hjkLt') hpM
                        have hjkLt : (j + k).toNat < ps.p.toNat := hjk ▸ hjkLt'
                        have hgb : betaWs[j.toNat + k.toNat]'hjkBeta =
                            betaWs.getD (j.toNat + k.toNat) 0#64 :=
                          getElem_eq_getD betaWs 0#64 hjkBeta rfl
                        have hmVal : (ProbMem probPtr ps pb ⋆
                            (array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
                             BwenDsOutMem outPtr outL ⋆ DsAuxMem out0 abL ⋆ R)) mL :=
                          fperm% [Shield] hmB
                        refine head_wp_call
                          (vs := (probPtr, j + k, betaWs[j.toNat + k.toNat]'hjkBeta, ())) rfl
                          (hValCol (probPtr, j + k, betaWs[j.toNat + k.toNat]'hjkBeta, ()) mL _ X
                            ⟨ps, pb, _, hmVal, hMeta, hjkLt, fun okV hokV => ?_⟩)
                        cases okV
                        · clear hmB
                          have hmSL : DsSliceMem probPtr betaPtr thetaPtr outPtr ps pb betaWs
                              thetaWs outL out0 abL R mL := fperm% [DsSliceMem] hmVal
                          clear hmVal
                          obtain ⟨Fo, hmOut, hRe⟩ := slice_focus_errCode hmeL hmSL
                          clear hmSL
                          sym => fsteps_nogrp; tactic =>
                            exact hFail { outL with errCode := bwenErrPrimalInfeas } abL _
                              hmeL hLensL (hRe bwenErrPrimalInfeas _ (by fperm))
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            have ⟨hColM, hColB⟩ := hokV rfl
                            rw [hgb] at hColB
                            refine head_wp_call
                              (vs := (probPtr, j + k, betaWs[j.toNat + k.toNat]'hjkBeta, ())) rfl
                              (hCoordReg (probPtr, j + k, betaWs[j.toNat + k.toNat]'hjkBeta,
                                ()) mL _ X ⟨ps, pb, _, hmVal, hMeta, hjkLt, hjk ▸ hColM,
                                by rw [hgb]; exact hColB.1, fun cr hcr => ?_⟩)
                            clear hmVal
                            sym =>
                              fsteps_nogrp
                              fcall hAddHi; rename_i regNext hRegNext
                              fsteps_nogrp
                              · tactic => exact dec_sub_add1 hkLt hcntLe4
                              · tactic =>
                                  have hk1 := bv64_add1_toNat_le4 hkLt hcntLe4
                                  refine ⟨hk1 ▸ hkLt, fun t ht => ?_, ?_⟩
                                  · rw [hk1] at ht
                                    by_cases htk : t < k.toNat
                                    · exact hColsK t htk
                                    · obtain rfl : t = k.toNat :=
                                        Nat.le_antisymm (Nat.le_of_lt_succ ht) (Nat.not_lt.mp htk)
                                      rw [hjk] at hColM hColB; exact ⟨hColM, hColB⟩
                                  · rw [hk1, ← Nat.add_assoc]
                                    exact sliceRegInv_step hRegK hRegNext
                                      (fun hF P hVal hj => by rw [← hgb]; exact hcr hF P hVal hj)
                                      (Nat.le_trans hj0Le (Nat.le_add_right _ _)) hjk hjkLt'
                    · ftactic =>
                        have hkEq : k.toNat = cnt.toNat :=
                          Nat.le_antisymm hkLe (Nat.not_lt.mp (by assumption))
                        have hmL : DsSliceMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs
                            outL out0 abL R mL := fperm% [DsSliceMem, Shield] hmB
                        clear hmB
                        have hRegCnt : SliceRegInv ps pb betaWs j0.toNat (j.toNat + cnt.toNat)
                            regK := hkEq ▸ hRegK
                        have hStepOuter : ∀ conjK out2 ab2 m2,
                            DsOutMetaEq out2 out0 → DsAuxLensEq ab2 ab0 →
                            SliceColsOk pb ps.n.toNat betaWs j0.toNat (j + cnt).toNat →
                            SliceConjInv ps pb thetaWs j0.toNat (j + cnt).toNat conjK →
                            SliceRegInv ps pb betaWs j0.toNat (j + cnt).toNat regK →
                            DsSliceMem probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs
                              out2 out0 ab2 R m2 → Jl (conjK, regK, j + cnt, ()) m2 :=
                          fun conjK out2 ab2 m2 hme2 hLens2 hColsN hConjN hRegN hm2 => by
                            have hjNext := bv64_add_toNat_dim (Nat.le_trans hcntBound hj1p) hpM
                            have hmeas : j1.toNat - (j + cnt).toNat < j1.toNat - j.toNat := by
                              rw [hjNext]
                              exact Nat.sub_lt_sub_left hjLt (Nat.lt_add_of_pos_right hcntPos)
                            exact ih (conjK, regK, j + cnt, ()) m2 hmeas
                              ⟨hjNext ▸ Nat.le_trans hj0Le (Nat.le_add_right _ _),
                               hjNext ▸ hcntBound, hColsN, hConjN, hRegN,
                               out2, ab2, hme2, hLens2, hm2⟩
                        fsplit_wp (ds_bwen_slice_dot_finish_wp hAddHi hDotNorm hDot4 hColFin
                          hMeta hCtx hj1p hCacheL hScrL rfl rfl rfl
                          hj0Le hjLt hcntCases hcntBound hColsDone
                          (fun t ht => hColsK t (hkEq ▸ ht)) hConjInv hRegCnt
                          hmeL hLensL hmL hFail hStepOuter)
            clear hJ
            sym =>
              fsteps_nogrp
              · tactic =>
                  have hj4 := bv64_add4_toNat_dim (Nat.le_trans (Nat.le_of_lt hjLt) hj1p) hpM
                  have hc : (j.toNat + BitVec.toNat (4 : BitVec 64)) % 2 ^ 64 ≤ j1.toNat := by
                    assumption
                  rw [← BitVec.toNat_add, hj4] at hc; exact ⟨Or.inl rfl, hc⟩
              · tactic => exact ⟨Or.inr rfl, hjLt⟩
        · -- Exit outer loop `j = j1`: check `iv_is_finite(conj_hi) && iv_is_finite(reg_hi)`
          ftactic =>
            have hmExit : (cell64 (outPtr + 72#64) outL.partial_conj_hi ⋆
                cell64 (outPtr + 80#64) outL.partial_reg_hi ⋆
                cell64 (outPtr + 160#64) outL.errCode ⋆
                Shield (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                  array64 thetaPtr thetaWs ⋆ DsOutExitRest outPtr outL ⋆
                  DsAuxMem out0 abL ⋆ R)) mL := by
              dsimp only [DsSliceMem] at hmL
              rw [bwenDsOutMem_split_exit] at hmL
              exact fperm% [Shield] hmL
            clear hmL
            sym =>
              fsteps_nogrp
              fstep
              ftactic =>
                have hJnf : J () mL := by
                  apply hJ () mL; sym => fsteps_nogrp; tactic =>
                    let outE : BwenDsOutStruct := { outL with errCode := bwenErrDualNonfin }
                    refine hFail outE abL _ hmeL hLensL ?_
                    rw [dsAuxMem_eq_of_meta (out1 := outE) abL hmeL,
                        bwenDsOutMem_split_exit outPtr outE,
                        show DsOutExitRest outPtr outE = DsOutExitRest outPtr outL from rfl]
                    fperm [Shield]
                clear hJ
                sym =>
                  fsteps_nogrp
                  tactic =>
                    have hjEq : j.toNat = j1.toNat :=
                      Nat.le_antisymm hjLe1 (Nat.not_lt.mp (by assumption))
                    have hconjF : f64IsFinite conjHi = true :=
                      (f64IsFinite_iff_expMask conjHi).mpr (by assumption)
                    have hregF : f64IsFinite regHi = true :=
                      (f64IsFinite_iff_expMask regHi).mpr (by assumption)
                    let outF : BwenDsOutStruct :=
                      { outL with partial_conj_hi := conjHi, partial_reg_hi := regHi }
                    rcases hLensL with ⟨hs4L, ha2L, hv1L, hv2L, hcnL, hscrL⟩
                    refine hQ true outF abL _ hmeL hs4L ha2L hv1L hv2L hcnL hscrL ?_ fun _ =>
                      ⟨hconjF, hregF, fun c hc1 hc2 => hColsDone c hc1 (hjEq ▸ hc2),
                       fun P hVal => ?_⟩
                    · rw [dsAuxMem_eq_of_meta (out1 := outF) abL hmeL,
                          bwenDsOutMem_split_exit outPtr outF,
                          show DsOutExitRest outPtr outF = DsOutExitRest outPtr outL from rfl]
                      fperm [Shield]
                    · obtain ⟨cVec, hsumC, hbdC⟩ := hConjInv hconjF P hVal
                      have hregB := hRegInv hregF P hVal
                      rw [hjEq] at hsumC hbdC hregB
                      exact ⟨hconjF, hregF, ⟨cVec, hbdC, hsumC⟩, hregB⟩

#assert_std3 bwen_ds_bwen_slice_eval_wp

end LeanQbe.T.Examples.NumOpt.Proofs.DualShard.SliceAndElitist
