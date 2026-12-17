/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Helpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.GroupConjHiCases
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
# `NumOpt.Proofs.DualShard.SliceAndElitist`: BWEN Slice & Elitist Group WP Proofs (`<= std3`)

Verifies `bwen_ds_bwen_slice_eval` and `bwen_ds_elitist_group_eval` (`bwen_dual_shard.h`) with
`0` `sorry` and `0` `maxHeartbeats` overrides, plus reusable 4-col/1-col chunk dot-norm and
`bwen_ds_soft_hi` lemmas shared with `SglAndGroup.lean`.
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
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.GroupConjHiCases
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Helpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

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
      have : (k + 1) * n ≤ 4 * n := Nat.mul_le_mul_right n (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hlt, ↓reduceIte, List.getElem?_drop]
    congr 2; rw [Nat.add_mul, Nat.add_assoc]
  have hxEq : (fun i : Fin n =>
    f64ValRat (((pb.xWs.drop (j * n)).take (4 * n)).getD (k * n + i.val) 0#64)) =
      (fun i : Fin n => f64ValRat (pb.xWs.getD ((j + k) * n + i.val) 0#64)) :=
    funext fun i => by rw [hget i]
  rcases hk4 with ⟨hsF, haF, haNN, hxFin, hS, hA⟩
  refine ⟨fun i => by rw [← hget i]; exact hxFin i, hsF, haF, haNN, ?_, ?_⟩
  · rcases hS with ⟨d, c, hd, hc, hbd⟩
    refine ⟨d, c, hd, hc, ?_⟩
    rw [hxEq] at hbd; exact hbd
  · simpa only [hxEq] using hA

public theorem list_getD_set_eq {α : Type _} (xs : List α) (k : Nat) (v : α) {d : α}
    (hk : k < xs.length) : (xs.set k v).getD k d = v := by
  simp [List.getD_eq_getElem?_getD, hk]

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
  · simpa only [hxEq] using hA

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
  unfold DsAuxMem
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
  have hm1F : f64IsFinite m1 = true := by rw [hm1]; split <;> assumption
  have hm1GeSp : f64ValRat sp ≤ f64ValRat m1 := by
    rw [hm1]; by_cases h : fcmpLeaf .gt .d sp sn = true
    · simp only [h, ↓reduceIte]; exact Rat.le_refl
    · simp only [h]
      exact f64_le_of_not_gt hspF hsnF (Bool.eq_false_iff.mpr h)
  have hm1GeSn : f64ValRat sn ≤ f64ValRat m1 := by
    rw [hm1]; by_cases h : fcmpLeaf .gt .d sp sn = true
    · simp only [h, ↓reduceIte]; exact Rat.le_of_lt ((fcmpLeaf_eq_rat_gt hspF hsnF).mp h)
    · simp only [h]; exact Rat.le_refl
  have hm2F : f64IsFinite m2 = true := by rw [hm2]; split; exact f64IsFinite_zero; exact hm1F
  have hm2NN : 0 ≤ f64ValRat m2 := by
    rw [hm2]; by_cases h : fcmpLeaf .gt .d 0#64 m1 = true
    · simp only [h, ↓reduceIte, f64ValRat_zero]; decide
    · simp only [h]
      have := f64_le_of_not_gt f64IsFinite_zero hm1F (Bool.eq_false_iff.mpr h)
      rwa [f64ValRat_zero] at this
  have hm2GeM1 : f64ValRat m1 ≤ f64ValRat m2 := by
    rw [hm2]; by_cases h : fcmpLeaf .gt .d 0#64 m1 = true
    · simp only [h, ↓reduceIte, f64ValRat_zero]
      have := (fcmpLeaf_eq_rat_gt f64IsFinite_zero hm1F).mp h
      rw [f64ValRat_zero] at this; exact Rat.le_of_lt this
    · simp only [h]; exact Rat.le_refl
  exact ⟨hm2F, hm2NN, by grind, by grind⟩

public theorem iv_max_ge {a b : BitVec 64} (ha : f64IsFinite a = true) (hb : f64IsFinite b = true) :
    let m := if fcmpLeaf .gt .d a b = true then a else b
    f64IsFinite m = true ∧ f64ValRat a ≤ f64ValRat m ∧ f64ValRat b ≤ f64ValRat m := by
  dsimp only
  by_cases h : fcmpLeaf .gt .d a b = true
  · simp only [h, ↓reduceIte]
    exact ⟨ha, Rat.le_refl, Rat.le_of_lt ((fcmpLeaf_eq_rat_gt ha hb).mp h)⟩
  · simp only [h]
    exact ⟨hb, f64_le_of_not_gt ha hb (Bool.eq_false_iff.mpr h), Rat.le_refl⟩

/-! ## 2. `bwen_ds_bwen_slice_eval_wp` (with `c0_subexpr!` split of dot4/dot1 + col_finish) -/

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
    (hbetaL : betaWs.length = ps.p.toNat) (hj01 : j0.toNat ≤ j1.toNat) (hj1p : j1.toNat ≤
      ps.p.toNat)
    (hCacheL : out0.pCacheVlo ≠ 0#64 →
      ab0.vloWs.length = ps.p.toNat ∧ ab0.vhiWs.length = ps.p.toNat ∧ ab0.cnWs.length = ps.p.toNat)
    (hScrL : out0.pScreenOut ≠ 0#64 →
      out0.screenBase.toNat ≤ j0.toNat ∧ j1.toNat - out0.screenBase.toNat ≤ ab0.scrBs.length)
    (hnEq : nVal = ps.n) (hs4pEq : s4Ptr = out0.pS4) (ha2pEq : a2Ptr = out0.pA2_4)
    (hj0Le : j0.toNat ≤ j.toNat) (hjLt : j.toNat < j1.toNat)
    (hcntCases : cnt = 4#64 ∨ cnt = 1#64) (hcntBound : j.toNat + cnt.toNat ≤ j1.toNat)
    (hColsDone : ∀ c : Nat, j0.toNat ≤ c → c < j.toNat →
      ValidatedColMeta pb c ∧ ValidatedColX pb ps.n.toNat c ∧ ColBoxFeas pb c (betaWs.getD c 0#64))
    (hColsCnt : ∀ t : Nat, t < cnt.toNat →
      ValidatedColMeta pb (j.toNat + t) ∧
        ColBoxFeas pb (j.toNat + t) (betaWs.getD (j.toNat + t) 0#64))
    (hConjInv : f64IsFinite conjHi = true → ∀ (P : UnifiedProb), ValidatedProb ps pb P →
      ∃ cVec : RVec P.p, rangeSum j0.toNat j.toNat cVec ≤ f64ValRat conjHi ∧
        ∀ k : Fin P.p, j0.toNat ≤ k.val → k.val < j.toNat →
          ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
            P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) k * z ≤ P.penCoord k z + cVec k)
    (hRegCnt : f64IsFinite regK = true → ∀ (P : UnifiedProb), ValidatedProb ps pb P →
      rangeSum j0.toNat (j.toNat + cnt.toNat)
        (fun c => P.penCoord c (f64ValRat (betaWs.getD c.val 0#64))) ≤ f64ValRat regK)
    (hmeL : DsOutMetaEq outL out0)
    (hs4L : abL.s4Ws.length = 4) (ha2L : abL.a2Ws.length = 4)
    (hv1L : abL.vloWs.length = ab0.vloWs.length) (hv2L : abL.vhiWs.length = ab0.vhiWs.length)
    (hcnL : abL.cnWs.length = ab0.cnWs.length) (hscrL : abL.scrBs.length = ab0.scrBs.length)
    (hmL : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
      BwenDsOutMem outPtr outL ⋆ DsAuxMem out0 abL ⋆ R) mL)
    (hFail : ∀ (out' : BwenDsOutStruct) (ab' : DsAuxBufs) (m' : Mem 64),
      DsOutMetaEq out' out0 → ab'.s4Ws.length = 4 → ab'.a2Ws.length = 4 →
      ab'.vloWs.length = ab0.vloWs.length → ab'.vhiWs.length = ab0.vhiWs.length →
      ab'.cnWs.length = ab0.cnWs.length → ab'.scrBs.length = ab0.scrBs.length →
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr out' ⋆ DsAuxMem out' ab' ⋆ R) m' → Q (false, ()) m')
    (hStepOuter : ∀ (conjK : BitVec 64) (out2 : BwenDsOutStruct) (ab2 : DsAuxBufs) (m2 : Mem 64),
      DsOutMetaEq out2 out0 → ab2.s4Ws.length = 4 → ab2.a2Ws.length = 4 →
      ab2.vloWs.length = ab0.vloWs.length → ab2.vhiWs.length = ab0.vhiWs.length →
      ab2.cnWs.length = ab0.cnWs.length → ab2.scrBs.length = ab0.scrBs.length →
      (∀ c : Nat, j0.toNat ≤ c → c < (j + cnt).toNat →
        ValidatedColMeta pb c ∧ ValidatedColX pb ps.n.toNat c ∧
          ColBoxFeas pb c (betaWs.getD c 0#64)) →
      (f64IsFinite conjK = true → ∀ (P : UnifiedProb), ValidatedProb ps pb P →
        ∃ cVec : RVec P.p, rangeSum j0.toNat (j + cnt).toNat cVec ≤ f64ValRat conjK ∧
          ∀ k : Fin P.p, j0.toNat ≤ k.val → k.val < (j + cnt).toNat →
            ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
              P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) k * z ≤ P.penCoord k z +
                cVec k) →
      (f64IsFinite regK = true → ∀ (P : UnifiedProb), ValidatedProb ps pb P →
        rangeSum j0.toNat (j + cnt).toNat
          (fun c => P.penCoord c (f64ValRat (betaWs.getD c.val 0#64))) ≤ f64ValRat regK) →
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr out2 ⋆ DsAuxMem out0 ab2 ⋆ R) m2 →
      Jl (conjK, regK, j + cnt, ()) m2) :
    wp Γ Q X (dsBwenSliceDotFinSub probPtr thetaPtr outPtr nVal s4Ptr a2Ptr (Jl,
      ()) conjHi j cnt regK) mL := by
  subst hnEq; subst hs4pEq; subst ha2pEq
  unfold dsBwenSliceDotFinSub
  have hnM : ps.n.toNat ≤ bwenMaxDim := hMeta.2.1
  have hpM : ps.p.toNat ≤ bwenMaxDim := hMeta.2.2.2.1
  have hn58 : ps.n.toNat < 2 ^ 58 := by unfold bwenMaxDim at hnM; omega
  have hp58 : ps.p.toNat < 2 ^ 58 := by unfold bwenMaxDim at hpM; omega
  have hthL : thetaWs.length = ps.n.toNat := hCtx.1
  have hcntLe4 : cnt.toNat ≤ 4 := by rcases hcntCases with rfl | rfl <;> decide
  have hmLU : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      (if ps.nGroups = 0#64 then emp
       else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
            array (t := i32) ps.pGroupKind pb.gKindWs ⋆
            array64 ps.pGroupW pb.gWws) ⋆
      array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
      array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi, outL.tmp_lo, outL.tmp_hi,
        outL.inv_1mc_hi, outL.ct_hi, outL.eta_n, outL.partial_conj_hi, outL.partial_reg_hi,
        outL.pS4, outL.pA2_4, outL.pCacheVlo, outL.pCacheVhi, outL.pCacheCn, outL.pScreenOut,
        outL.screenBase, outL.certified, outL.screenedCount, outL.errCode] ⋆
      DsAuxMem out0 abL ⋆ R) mL := by
    unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenDsOutMem BwenDsOutStruct.toWords at hmL
    exact sep_cast hmL (by ac_rfl)
  clear hmL
  sym =>
    fsteps_nogrp
    fstep
    ftactic =>
      have hJafterDot : ∀ (s4N a2N : List (BitVec 64)) (mD : Mem 64),
          s4N.length = 4 → a2N.length = 4 →
          (∀ t : Nat, t < cnt.toNat →
            DsColDotNormOk pb ps.n.toNat thetaWs (j.toNat + t)
              (s4N.getD t 0#64) (a2N.getD t 0#64)) →
          (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
            BwenDsOutMem outPtr outL ⋆
            DsAuxMem out0 { abL with s4Ws := s4N, a2Ws := a2N } ⋆ R) mD →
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
                (f64IsFinite conjK = true →
                  ∀ (P : UnifiedProb), ValidatedProb ps pb P →
                    ∃ cVec : RVec P.p,
                      rangeSum j0.toNat (j.toNat + k2.toNat) cVec ≤ f64ValRat conjK ∧
                      ∀ c : Fin P.p, j0.toNat ≤ c.val → c.val < j.toNat + k2.toNat →
                        ∀ z : Rat, loSat (P.lo c) z → hiSat (P.hi c) z →
                          P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) c * z ≤
                            P.penCoord c z + cVec c) ∧
                ∃ (out2 : BwenDsOutStruct) (ab2 : DsAuxBufs),
                  DsOutMetaEq out2 out0 ∧
                  ab2.s4Ws = s4N ∧ ab2.a2Ws = a2N ∧
                  ab2.vloWs.length = ab0.vloWs.length ∧
                  ab2.vhiWs.length = ab0.vhiWs.length ∧
                  ab2.cnWs.length = ab0.cnWs.length ∧
                  ab2.scrBs.length = ab0.scrBs.length ∧
                  (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                    array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr out2 ⋆
                    DsAuxMem out0 ab2 ⋆ R) m2)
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
                (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                 array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr out2 ⋆
                 (if out0.pCacheVlo = 0#64 then emp
                  else array64 out0.pCacheVlo ab2.vloWs ⋆
                       array64 out0.pCacheVhi ab2.vhiWs ⋆
                       array64 out0.pCacheCn ab2.cnWs) ⋆
                 (if out0.pScreenOut = 0#64 then emp
                  else array (t := i8) out0.pScreenOut ab2.scrBs) ⋆ R)) m2 := by
              unfold DsAuxMem at hm2; rw [hs4Eq, ha2Eq] at hm2; exact sep_cast hm2 (by ac_rfl)
            clear hm2
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hm2 : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                      array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr out2 ⋆
                      DsAuxMem out0 ab2 ⋆ R) m2 := by
                    unfold DsAuxMem; rw [hs4Eq, ha2Eq]; exact sep_cast hm2U (by ac_rfl)
                  clear hm2U
                  have hk2Lt : k2.toNat < cnt.toNat := by assumption
                  have hjk2 : (j + k2).toNat = j.toNat + k2.toNat := bv64_add_toNat j k2 (by omega)
                  have hjk2Lt : (j + k2).toNat < ps.p.toNat := by omega
                  have hdn := hDotOk k2.toNat hk2Lt
                  have hcm := (hColsCnt k2.toNat hk2Lt).1
                  have hCtx2 : DualCtxSound ps.n.toNat thetaWs out2 := by
                    have h := hCtx; unfold DualCtxSound at h ⊢
                    rw [hme2.1, hme2.2.1, hme2.2.2.1]; exact h
                  have hgs4 : s4N[k2.toNat]'(by omega) = s4N.getD k2.toNat 0#64 :=
                    getElem_eq_getD _ 0#64 (by omega) rfl
                  have hga2 : a2N[k2.toNat]'(by omega) = a2N.getD k2.toNat 0#64 :=
                    getElem_eq_getD _ 0#64 (by omega) rfl
                  refine head_wp_call
                    (vs := (probPtr, j + k2, s4N[k2.toNat]'(by omega),
                      a2N[k2.toNat]'(by omega), thetaPtr, outPtr, ())) rfl
                    (hColFin (probPtr, j + k2, s4N[k2.toNat]'(by omega),
                      a2N[k2.toNat]'(by omega), thetaPtr, outPtr,
                        ()) m2 _ X ⟨ps, pb, thetaWs, out2, ab2,
                      array64 betaPtr betaWs ⋆ R,
                      by rw [dsAuxMem_eq_of_meta ab2 hme2]; exact sep_cast hm2 (by ac_rfl),
                      hMeta, hCtx2, hjk2Lt, hjk2 ▸ hcm, hjk2 ▸ hdn.1,
                      fun hne => by
                        have h := hCacheL (fun h0 => hne (hme2.2.2.2.2.2.1.trans h0))
                        omega,
                      fun hne => by
                        have h := hScrL (fun h0 => hne (hme2.2.2.2.2.2.2.2.2.1.trans h0))
                        rw [hme2.2.2.2.2.2.2.2.2.2]; omega,
                      by rw [hgs4, hga2, hjk2]; exact hdn.2,
                      fun cj out3 ab3 m3 hme3 hs4E3 ha2E3 hv1E3 hv2E3 hcnE3 hscrE3 hm3 hcj => ?_⟩)
                  clear hm2
                  have hme30 : DsOutMetaEq out3 out0 := dsOutMetaEq_trans hme3 hme2
                  sym =>
                    fsteps_nogrp
                    · fcall hAddHi; rename_i conjNext hConjNext
                      fsteps_nogrp
                      · tactic => have hk1 := bv64_add1_toNat k2 (by omega); rw [hk1]; omega
                      · tactic =>
                          have hk1 := bv64_add1_toNat k2 (by omega)
                          have hcjF : f64IsFinite cj = true :=
                            (f64IsFinite_iff_expMask cj).mpr (by assumption)
                          refine ⟨by rw [hk1]; omega, fun hCN P hVal => ?_,
                            out3, ab3, hme30, hs4E3.trans hs4Eq, ha2E3.trans ha2Eq,
                            hv1E3.trans hv1L2, hv2E3.trans hv2L2, hcnE3.trans hcnL2,
                            hscrE3.trans hscrL2, by
                              rw [← dsAuxMem_eq_of_meta ab3 hme30]; exact sep_cast hm3 (by ac_rfl)⟩
                          obtain ⟨hckF, _, haddLe⟩ := hConjNext hCN
                          obtain ⟨cPrev, hsumP, hbdP⟩ := hConjK2 hckF P hVal
                          have hPp := hVal.2.1
                          let cNext : RVec P.p := fun c =>
                            if c.val = j.toNat + k2.toNat then f64ValRat cj else cPrev c
                          refine ⟨cNext, ?_, fun c hc1 hc2 z hloS hhiS => ?_⟩
                          · rw [hk1, ← Nat.add_assoc]
                            have hstep := rangeSum_update (p := P.p) (g0 := j0.toNat)
                              (j := j.toNat + k2.toNat) (by omega) (by omega) cPrev (f64ValRat cj)
                            change rangeSum j0.toNat (j.toNat + k2.toNat + 1) cNext ≤ _
                            dsimp only [cNext]; rw [hstep]; grind
                          · rw [hk1, ← Nat.add_assoc] at hc2
                            dsimp only [cNext]
                            by_cases heq : c.val = j.toNat + k2.toNat
                            · simp only [heq, ↓reduceIte]
                              have h1 := hcj hcjF P hVal (by omega) z
                              have hfin : (⟨(j + k2).toNat, by omega⟩ : Fin P.p) = c :=
                                Fin.ext (hjk2.trans heq.symm)
                              rw [hfin] at h1; exact h1 hloS hhiS
                            · simp only [heq, ↓reduceIte]
                              exact hbdP c hc1 (by omega) z hloS hhiS
                    · tactic =>
                        exact hFail out3 ab3 m3 hme30 (by rw [hs4E3, hs4Eq, hs4NL])
                          (by rw [ha2E3, ha2Eq, ha2NL]) (hv1E3.trans hv1L2)
                          (hv2E3.trans hv2L2) (hcnE3.trans hcnL2) (hscrE3.trans hscrL2)
                          (sep_cast hm3 (by ac_rfl))
              · tactic =>
                  have hm2 : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                      array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr out2 ⋆
                      DsAuxMem out0 ab2 ⋆ R) m2 := by
                    unfold DsAuxMem; rw [hs4Eq, ha2Eq]; exact sep_cast hm2U (by ac_rfl)
                  have hk2Eq : k2.toNat = cnt.toNat := by omega
                  have hjNext : (j + cnt).toNat = j.toNat + cnt.toNat :=
                    bv64_add_toNat j cnt (by omega)
                  refine hStepOuter conjK out2 ab2 m2 hme2 (by rw [hs4Eq, hs4NL])
                    (by rw [ha2Eq, ha2NL]) hv1L2 hv2L2 hcnL2 hscrL2 (fun c hc1 hc2 => ?_)
                    (by rw [hjNext]; exact hk2Eq ▸ hConjK2) (by rw [hjNext]; exact hRegCnt) hm2
                  rw [hjNext] at hc2
                  by_cases hlt : c < j.toNat
                  · exact hColsDone c hc1 hlt
                  · have ht : c - j.toNat < cnt.toNat := by omega
                    have hcm := hColsCnt (c - j.toNat) ht
                    have hdx := (hDotOk (c - j.toNat) ht).1
                    rw [show j.toNat + (c - j.toNat) = c by omega] at hcm hdx
                    exact ⟨hcm.1, hdx, hcm.2⟩
      clear hJ
      have hmL : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
          BwenDsOutMem outPtr outL ⋆ DsAuxMem out0 abL ⋆ R) mL := by
        unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenDsOutMem BwenDsOutStruct.toWords
        exact sep_cast hmLU (by ac_rfl)
      rcases hcntCases with rfl | rfl
      · have h4n : (4#64).toNat = 4 := rfl
        rw [h4n] at hcntBound
        have hmD4 : (array64 out0.pS4 abL.s4Ws ⋆ array64 out0.pA2_4 abL.a2Ws ⋆
            (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
             array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr outL ⋆
             (if out0.pCacheVlo = 0#64 then emp
              else array64 out0.pCacheVlo abL.vloWs ⋆
                   array64 out0.pCacheVhi abL.vhiWs ⋆
                   array64 out0.pCacheCn abL.cnWs) ⋆
             (if out0.pScreenOut = 0#64 then emp
              else array (t := i8) out0.pScreenOut abL.scrBs) ⋆ R)) mL := by
          unfold DsAuxMem at hmL; exact sep_cast hmL (by ac_rfl)
        clear hmL
        sym =>
          fsteps_nogrp
          ftactic =>
            refine head_wp_call
              (vs := (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n, out0.pS4, out0.pA2_4, ())) rfl
              (hDot4 (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n, out0.pS4, out0.pA2_4, ()) mL _ X
                ⟨(pb.xWs.drop (j.toNat * ps.n.toNat)).take (4 * ps.n.toNat),
                 thetaWs, abL.s4Ws, abL.a2Ws, _, hmD4,
                 fun mR hmR =>
                   ⟨probMem_col4_slice (R := array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
                      BwenDsOutMem outPtr outL ⋆
                      (if out0.pCacheVlo = 0#64 then emp
                       else array64 out0.pCacheVlo abL.vloWs ⋆ array64 out0.pCacheVhi abL.vhiWs ⋆
                            array64 out0.pCacheCn abL.cnWs) ⋆
                      (if out0.pScreenOut = 0#64 then emp
                       else array (t := i8) out0.pScreenOut abL.scrBs) ⋆ R)
                      (sep_cast hmR (by ac_rfl)) hMeta (by omega),
                    ⟨ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ BwenDsOutMem outPtr outL ⋆
                      (if out0.pCacheVlo = 0#64 then emp
                       else array64 out0.pCacheVlo abL.vloWs ⋆ array64 out0.pCacheVhi abL.vhiWs ⋆
                            array64 out0.pCacheCn abL.cnWs) ⋆
                      (if out0.pScreenOut = 0#64 then emp
                       else array (t := i8) out0.pScreenOut abL.scrBs) ⋆ R,
                     sep_cast hmR (by ac_rfl)⟩⟩,
                 by have hxL := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.1
                    have h1 : (j.toNat + 4) * ps.n.toNat ≤ ps.p.toNat * ps.n.toNat :=
                      Nat.mul_le_mul_right ps.n.toNat (by omega)
                    rw [Nat.add_mul, Nat.mul_comm ps.p.toNat] at h1
                    simp [List.length_take, List.length_drop]; omega,
                 hthL, hs4L, ha2L, hn58,
                 fun ok4 s4' a2' mD hs4' ha2' hmD' hok4 => ?_⟩)
            have hmDFull : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr outL ⋆
                DsAuxMem out0 { abL with s4Ws := s4', a2Ws := a2' } ⋆ R) mD := by
              unfold DsAuxMem; exact sep_cast hmD' (by ac_rfl)
            cases ok4
            · have hmDU : (array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi,
                  outL.tmp_lo, outL.tmp_hi, outL.inv_1mc_hi, outL.ct_hi, outL.eta_n,
                  outL.partial_conj_hi, outL.partial_reg_hi, outL.pS4, outL.pA2_4,
                  outL.pCacheVlo, outL.pCacheVhi, outL.pCacheCn, outL.pScreenOut,
                  outL.screenBase, outL.certified, outL.screenedCount, outL.errCode] ⋆
                  (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                   array64 thetaPtr thetaWs ⋆
                   DsAuxMem out0 { abL with s4Ws := s4', a2Ws := a2' } ⋆ R)) mD := by
                unfold BwenDsOutMem BwenDsOutStruct.toWords at hmDFull
                exact sep_cast hmDFull (by ac_rfl)
              clear hmDFull hmD'
              sym =>
                fsteps_nogrp
                tactic =>
                  let outE : BwenDsOutStruct := { outL with errCode := bwenErrDualNonfin }
                  refine hFail outE { abL with s4Ws := s4', a2Ws := a2' } _
                    hmeL hs4' ha2' hv1L hv2L hcnL hscrL ?_
                  rw [dsAuxMem_eq_of_meta (out1 := outE) _ hmeL]
                  dsimp only [BwenDsOutMem, BwenDsOutStruct.toWords, outE,
                    bwenErrDualNonfin]; framecalc
            · sym =>
                fsteps_nogrp
                tactic =>
                  exact hJafterDot s4' a2' mD hs4' ha2'
                    (fun t ht => dsColDotNormOk_of_dot4 (hok4 rfl).2 t ht) hmDFull
      · have h1n : (1#64).toNat = 1 := rfl
        have hmD1 : (cell64 out0.pS4 (abL.s4Ws.getD 0 0#64) ⋆
            cell64 out0.pA2_4 (abL.a2Ws.getD 0 0#64) ⋆
            (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
             array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr outL ⋆
             array64 (out0.pS4 + 8#64) (abL.s4Ws.drop 1) ⋆
             array64 (out0.pA2_4 + 8#64) (abL.a2Ws.drop 1) ⋆
             (if out0.pCacheVlo = 0#64 then emp
              else array64 out0.pCacheVlo abL.vloWs ⋆
                   array64 out0.pCacheVhi abL.vhiWs ⋆
                   array64 out0.pCacheCn abL.cnWs) ⋆
             (if out0.pScreenOut = 0#64 then emp
              else array (t := i8) out0.pScreenOut abL.scrBs) ⋆ R)) mL := by
          unfold DsAuxMem at hmL
          rw [array64_split_head (by omega : 1 ≤ abL.s4Ws.length),
              array64_split_head (by omega : 1 ≤ abL.a2Ws.length)] at hmL
          exact sep_cast hmL (by ac_rfl)
        clear hmL
        sym =>
          fsteps_nogrp
          ftactic =>
            refine head_wp_call
              (vs := (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n, out0.pS4, out0.pA2_4, ())) rfl
              (hDotNorm (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n, out0.pS4, out0.pA2_4, ()) mL _ X
                ⟨(pb.xWs.drop (j.toNat * ps.n.toNat)).take ps.n.toNat,
                 thetaWs, abL.s4Ws.getD 0 0#64, abL.a2Ws.getD 0 0#64, _, hmD1,
                 fun mR hmR =>
                   ⟨probMem_col1_slice_meta (R := array64 betaPtr betaWs ⋆
                     array64 thetaPtr thetaWs ⋆
                      BwenDsOutMem outPtr outL ⋆ array64 (out0.pS4 + 8#64) (abL.s4Ws.drop 1) ⋆
                      array64 (out0.pA2_4 + 8#64) (abL.a2Ws.drop 1) ⋆
                      (if out0.pCacheVlo = 0#64 then emp
                       else array64 out0.pCacheVlo abL.vloWs ⋆ array64 out0.pCacheVhi abL.vhiWs ⋆
                            array64 out0.pCacheCn abL.cnWs) ⋆
                      (if out0.pScreenOut = 0#64 then emp
                       else array (t := i8) out0.pScreenOut abL.scrBs) ⋆ R)
                      (sep_cast hmR (by ac_rfl)) hMeta (by omega),
                    ⟨ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ BwenDsOutMem outPtr outL ⋆
                      array64 (out0.pS4 + 8#64) (abL.s4Ws.drop 1) ⋆
                      array64 (out0.pA2_4 + 8#64) (abL.a2Ws.drop 1) ⋆
                      (if out0.pCacheVlo = 0#64 then emp
                       else array64 out0.pCacheVlo abL.vloWs ⋆ array64 out0.pCacheVhi abL.vhiWs ⋆
                            array64 out0.pCacheCn abL.cnWs) ⋆
                      (if out0.pScreenOut = 0#64 then emp
                       else array (t := i8) out0.pScreenOut abL.scrBs) ⋆ R,
                     sep_cast hmR (by ac_rfl)⟩⟩,
                 by have hxL := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.1
                    have h1 : (j.toNat + 1) * ps.n.toNat ≤ ps.p.toNat * ps.n.toNat :=
                      Nat.mul_le_mul_right ps.n.toNat (by omega)
                    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ps.p.toNat] at h1
                    simp [List.length_take, List.length_drop]; omega,
                 hthL, hn58,
                 fun ok1 s0 a2_0 mD hmD' hok1 => ?_⟩)
            let s4' := abL.s4Ws.set 0 s0
            let a2' := abL.a2Ws.set 0 a2_0
            have hs4' : s4'.length = 4 := by simp [s4', hs4L]
            have ha2' : a2'.length = 4 := by simp [a2', ha2L]
            have hmDFull : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr outL ⋆
                DsAuxMem out0 { abL with s4Ws := s4', a2Ws := a2' } ⋆ R) mD := by
              unfold DsAuxMem; dsimp only [s4', a2']
              rw [← array64_join_head (by omega : 1 ≤ abL.s4Ws.length),
                  ← array64_join_head (by omega : 1 ≤ abL.a2Ws.length)]
              exact sep_cast hmD' (by ac_rfl)
            cases ok1
            · have hmDU : (array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi,
                  outL.tmp_lo, outL.tmp_hi, outL.inv_1mc_hi, outL.ct_hi, outL.eta_n,
                  outL.partial_conj_hi, outL.partial_reg_hi, outL.pS4, outL.pA2_4,
                  outL.pCacheVlo, outL.pCacheVhi, outL.pCacheCn, outL.pScreenOut,
                  outL.screenBase, outL.certified, outL.screenedCount, outL.errCode] ⋆
                  (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                   array64 thetaPtr thetaWs ⋆
                   DsAuxMem out0 { abL with s4Ws := s4', a2Ws := a2' } ⋆ R)) mD := by
                unfold BwenDsOutMem BwenDsOutStruct.toWords at hmDFull
                exact sep_cast hmDFull (by ac_rfl)
              clear hmDFull hmD'
              sym =>
                fsteps_nogrp
                tactic =>
                  let outE : BwenDsOutStruct := { outL with errCode := bwenErrDualNonfin }
                  refine hFail outE { abL with s4Ws := s4', a2Ws := a2' } _
                    hmeL hs4' ha2' hv1L hv2L hcnL hscrL ?_
                  rw [dsAuxMem_eq_of_meta (out1 := outE) _ hmeL]
                  dsimp only [BwenDsOutMem, BwenDsOutStruct.toWords, outE,
                    bwenErrDualNonfin]; framecalc
            · sym =>
                fsteps_nogrp
                tactic =>
                  refine hJafterDot s4' a2' mD hs4' ha2' (fun t ht => ?_) hmDFull
                  rw [h1n] at ht
                  have ht0 : t = 0 := by omega
                  subst ht0
                  have hg1 : s4'.getD 0 0#64 = s0 := by
                    simp [s4', List.getD_eq_getElem?_getD, show 0 < abL.s4Ws.length by omega]
                  have hg2 : a2'.getD 0 0#64 = a2_0 := by
                    simp [a2', List.getD_eq_getElem?_getD, show 0 < abL.a2Ws.length by omega]
                  rw [hg1, hg2]; exact dsColDotNormOk_of_dot1 (hok1 rfl)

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
  unfold Func.wp bwen_ds_bwen_slice_eval_body
  have hnM : ps.n.toNat ≤ bwenMaxDim := hMeta.2.1
  have hpM : ps.p.toNat ≤ bwenMaxDim := hMeta.2.2.2.1
  have hn58 : ps.n.toNat < 2 ^ 58 := by unfold bwenMaxDim at hnM; omega
  have hp58 : ps.p.toNat < 2 ^ 58 := by unfold bwenMaxDim at hpM; omega
  have hthL : thetaWs.length = ps.n.toNat := hCtx.1
  have hFail : ∀ (out' : BwenDsOutStruct) (ab' : DsAuxBufs) (m' : Mem 64),
      DsOutMetaEq out' out0 →
      ab'.s4Ws.length = 4 → ab'.a2Ws.length = 4 →
      ab'.vloWs.length = ab0.vloWs.length → ab'.vhiWs.length = ab0.vhiWs.length →
      ab'.cnWs.length = ab0.cnWs.length → ab'.scrBs.length = ab0.scrBs.length →
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr out' ⋆ DsAuxMem out' ab' ⋆ R) m' →
      Q (false, ()) m' := fun out' ab' m' hme h1 h2 h3 h4 h5 h6 hm' =>
    hQ false out' ab' m' hme h1 h2 h3 h4 h5 h6 hm' (fun h => nomatch h)
  have hmU0 : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      (if ps.nGroups = 0#64 then emp
       else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
            array (t := i32) ps.pGroupKind pb.gKindWs ⋆
            array64 ps.pGroupW pb.gWws) ⋆
      array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
      array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi, out0.tmp_lo, out0.tmp_hi,
        out0.inv_1mc_hi, out0.ct_hi, out0.eta_n, out0.partial_conj_hi, out0.partial_reg_hi,
        out0.pS4, out0.pA2_4, out0.pCacheVlo, out0.pCacheVhi, out0.pCacheCn, out0.pScreenOut,
        out0.screenBase, out0.certified, out0.screenedCount, out0.errCode] ⋆
      DsAuxMem out0 ab0 ⋆ R) mem := by
    unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenDsOutMem BwenDsOutStruct.toWords at hm
    exact sep_cast hm (by ac_rfl)
  clear hm
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i mInit hmInit0
      let outInit : BwenDsOutStruct := { out0 with screenedCount := 0#64 }
      have hmInit : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
          BwenDsOutMem outPtr outInit ⋆ DsAuxMem out0 ab0 ⋆ R) mInit := by
        dsimp only [ProbMem, BwenProbMem, BwenProbStruct.toWords, BwenDsOutMem,
          BwenDsOutStruct.toWords, outInit]; framecalc
      refine wp_loop_inv (ts := [f64, f64, i64])
        (fun (conjHi, regHi, j, ()) mL =>
          j0.toNat ≤ j.toNat ∧ j.toNat ≤ j1.toNat ∧
          (∀ c : Nat, j0.toNat ≤ c → c < j.toNat →
            ValidatedColMeta pb c ∧ ValidatedColX pb ps.n.toNat c ∧
            ColBoxFeas pb c (betaWs.getD c 0#64)) ∧
          (f64IsFinite conjHi = true →
            ∀ (P : UnifiedProb), ValidatedProb ps pb P →
              ∃ cVec : RVec P.p,
                rangeSum j0.toNat j.toNat cVec ≤ f64ValRat conjHi ∧
                ∀ k : Fin P.p, j0.toNat ≤ k.val → k.val < j.toNat →
                  ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
                    P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) k * z ≤
                      P.penCoord k z + cVec k) ∧
          (f64IsFinite regHi = true →
            ∀ (P : UnifiedProb), ValidatedProb ps pb P →
              rangeSum j0.toNat j.toNat
                (fun k => P.penCoord k (f64ValRat (betaWs.getD k.val 0#64))) ≤ f64ValRat regHi) ∧
          ∃ (outL : BwenDsOutStruct) (abL : DsAuxBufs),
            DsOutMetaEq outL out0 ∧
            abL.s4Ws.length = 4 ∧ abL.a2Ws.length = 4 ∧
            abL.vloWs.length = ab0.vloWs.length ∧ abL.vhiWs.length = ab0.vhiWs.length ∧
            abL.cnWs.length = ab0.cnWs.length ∧ abL.scrBs.length = ab0.scrBs.length ∧
            (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
              BwenDsOutMem outPtr outL ⋆ DsAuxMem out0 abL ⋆ R) mL)
        (fun (_, _, j, ()) _ => j1.toNat - j.toNat)
        (fun Jl hJl => by
          sym => fsteps_nogrp; tactic =>
            have hz0 : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
            refine ⟨Nat.le_refl _, hj01, fun _ h1 h2 => by omega,
              fun _ P _ => ⟨fun _ => 0, by rw [rangeSum_empty, hz0]; decide,
                fun _ h1 h2 => by omega⟩,
              fun _ P _ => by rw [rangeSum_empty, hz0]; decide,
              outInit, ab0, dsOutMetaEq_refl out0, hs4L0, ha2L0, rfl, rfl, rfl, rfl, hmInit⟩)
        (fun Jl (conjHi, regHi, j, ()) mL hinv ih => ?_)
      rcases hinv with ⟨hj0Le, hjLe1, hColsDone, hConjInv, hRegInv,
        outL, abL, hmeL, hs4L, ha2L, hv1L, hv2L, hcnL, hscrL, hmL⟩
      have hmLU : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
            ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
          array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
          array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
          array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
          (if ps.nGroups = 0#64 then emp
           else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
                array (t := i32) ps.pGroupKind pb.gKindWs ⋆
                array64 ps.pGroupW pb.gWws) ⋆
          array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
          array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi, outL.tmp_lo, outL.tmp_hi,
            outL.inv_1mc_hi, outL.ct_hi, outL.eta_n, outL.partial_conj_hi, outL.partial_reg_hi,
            outL.pS4, outL.pA2_4, outL.pCacheVlo, outL.pCacheVhi, outL.pCacheCn, outL.pScreenOut,
            outL.screenBase, outL.certified, outL.screenedCount, outL.errCode] ⋆
          DsAuxMem out0 abL ⋆ R) mL := by
        unfold ProbMem BwenProbMem BwenProbStruct.toWords
          BwenDsOutMem BwenDsOutStruct.toWords at hmL
        exact sep_cast hmL (by ac_rfl)
      clear hmL
      sym =>
        fsteps_nogrp
        · -- Loop body `j < j1`: ternary `cnt = (j + 4 <= j1) ? 4 : 1`
          fstep
          ftactic =>
            have hjLt : j.toNat < j1.toNat := by assumption
            -- Join `J (cnt, ()) mL` after ternary `cnt`
            have hJcnt : ∀ cnt : BitVec 64,
                ((cnt = 4#64 ∨ cnt = 1#64) ∧ j.toNat + cnt.toNat ≤ j1.toNat) → J (cnt, ()) mL := by
              intro cnt ⟨hcntCases, hcntBound⟩
              have hcntLe4 : cnt.toNat ≤ 4 := by rcases hcntCases with rfl | rfl <;> decide
              apply hJ (cnt, ()) mL
              sym =>
                fsteps_nogrp
                ftactic =>
                  -- Inner loop 1: validate col meta & accumulate `reg_hi` for `k ∈ [0, cnt)`
                  refine wp_loop_inv_same (ts := [f64, i64])
                    (fun (regK, k, ()) =>
                      k.toNat ≤ cnt.toNat ∧
                      (∀ t : Nat, t < k.toNat →
                        ValidatedColMeta pb (j.toNat + t) ∧
                        ColBoxFeas pb (j.toNat + t) (betaWs.getD (j.toNat + t) 0#64)) ∧
                      (f64IsFinite regK = true →
                        ∀ (P : UnifiedProb), ValidatedProb ps pb P →
                          rangeSum j0.toNat (j.toNat + k.toNat)
                            (fun c => P.penCoord c (f64ValRat (betaWs.getD c.val 0#64))) ≤
                              f64ValRat regK))
                    (fun (_, k, ()) => cnt.toNat - k.toNat)
                    (fun Jk1 hJk1 => by
                      sym => fsteps_nogrp; tactic =>
                        have h0 : ((0 : BitVec 64)).toNat = 0 := rfl
                        refine ⟨by rw [h0]; exact Nat.zero_le _, fun _ ht => by
                          rw [h0] at ht; omega, fun hF P hVal => ?_⟩
                        rw [h0, Nat.add_zero]; exact hRegInv hF P hVal)
                    (fun Jk1 (regK, k, ()) hinvK1 ihK1 => ?_)
                  rcases hinvK1 with ⟨hkLe, hColsK, hRegK⟩
                  sym =>
                    fsteps_nogrp
                    · -- Body `k < cnt`: `validate_col_meta` + `coord_reg_hi` + `add_hi`
                      ftactic =>
                        have hkLt : k.toNat < cnt.toNat := by assumption
                        have hjk : (j + k).toNat = j.toNat + k.toNat :=
                          bv64_add_toNat j k (by omega)
                        have hjkLt : (j + k).toNat < ps.p.toNat := by omega
                        have hmL : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                          array64 thetaPtr thetaWs ⋆
                            BwenDsOutMem outPtr outL ⋆ DsAuxMem out0 abL ⋆ R) mL := by
                          unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenDsOutMem
                            BwenDsOutStruct.toWords
                          exact sep_cast hmLU (by ac_rfl)
                        refine head_wp_call
                          (vs := (probPtr, j + k, betaWs[j.toNat + k.toNat]'(by omega), ())) rfl
                          (hValCol (probPtr, j + k, betaWs[j.toNat + k.toNat]'(by omega),
                            ()) mL _ X ⟨ps, pb,
                            array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
                            BwenDsOutMem outPtr outL ⋆ DsAuxMem out0 abL ⋆ R,
                            sep_cast hmL (by ac_rfl), hMeta, hjkLt,
                            fun okV hokV => ?_⟩)
                        clear hmL
                        cases okV
                        · sym => fsteps_nogrp; tactic =>
                            let outE : BwenDsOutStruct :=
                              { outL with errCode := bwenErrPrimalInfeas }
                            refine hFail outE abL _ hmeL hs4L ha2L hv1L hv2L hcnL hscrL ?_
                            rw [dsAuxMem_eq_of_meta (out1 := outE) abL hmeL]
                            dsimp only [ProbMem, BwenProbMem, BwenProbStruct.toWords, BwenDsOutMem,
                              BwenDsOutStruct.toWords, outE, bwenErrPrimalInfeas]; framecalc
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            have ⟨hColM, hColB⟩ := hokV rfl
                            rw [getElem_eq_getD betaWs 0#64 (by omega) rfl] at hColB
                            have hmL : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                              array64 thetaPtr thetaWs ⋆
                                BwenDsOutMem outPtr outL ⋆ DsAuxMem out0 abL ⋆ R) mL := by
                              unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenDsOutMem
                                BwenDsOutStruct.toWords
                              exact sep_cast hmLU (by ac_rfl)
                            refine head_wp_call
                              (vs := (probPtr, j + k, betaWs[j.toNat + k.toNat]'(by omega), ())) rfl
                              (hCoordReg (probPtr, j + k, betaWs[j.toNat + k.toNat]'(by omega),
                                ()) mL _ X ⟨ps, pb,
                                array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
                                BwenDsOutMem outPtr outL ⋆ DsAuxMem out0 abL ⋆ R,
                                sep_cast hmL (by ac_rfl),
                                hMeta, hjkLt, hjk ▸ hColM,
                                by rw [getElem_eq_getD betaWs 0#64 (by omega) rfl]; exact hColB.1,
                                fun cr hcr => ?_⟩)
                            clear hmL
                            sym =>
                              fsteps_nogrp
                              fcall hAddHi; rename_i regNext hRegNext
                              fsteps_nogrp
                              · tactic => have hk1 := bv64_add1_toNat k (by omega); rw [hk1]; omega
                              · tactic =>
                                  have hk1 := bv64_add1_toNat k (by omega)
                                  refine ⟨by rw [hk1]; omega, fun t ht => ?_, fun hRN P hVal => ?_⟩
                                  · rw [hk1] at ht
                                    by_cases htk : t < k.toNat
                                    · exact hColsK t htk
                                    · obtain rfl : t = k.toNat := by omega
                                      rw [hjk] at hColM hColB; exact ⟨hColM, hColB⟩
                                  · obtain ⟨hregKF, hcrF, haddLe⟩ := hRegNext hRN
                                    have hPrev := hRegK hregKF P hVal
                                    have hPp := hVal.2.1
                                    have hStep := hcr hcrF P hVal (by omega)
                                    rw [getElem_eq_getD betaWs 0#64 (by omega) rfl] at hStep
                                    have hRS := rangeSum_step (p := P.p) (g0 := j0.toNat)
                                      (j := j.toNat + k.toNat) (by omega) (by omega)
                                      (fun c => P.penCoord c (f64ValRat (betaWs.getD c.val 0#64)))
                                    rw [hk1, ← Nat.add_assoc, hRS]
                                    have hEqC : (⟨(j + k).toNat, by omega⟩ : Fin P.p) =
                                        ⟨j.toNat + k.toNat, by omega⟩ := Fin.ext hjk
                                    rw [hEqC] at hStep; grind
                    · -- Exit inner loop 1 (`k = cnt`): hand off to `ds_bwen_slice_dot_finish_wp`
                      ftactic =>
                        have hkEq : k.toNat = cnt.toNat := by omega
                        have hColsCnt : ∀ t : Nat, t < cnt.toNat →
                            ValidatedColMeta pb (j.toNat + t) ∧
                            ColBoxFeas pb (j.toNat + t) (betaWs.getD (j.toNat + t) 0#64) :=
                          fun t ht => hColsK t (by omega)
                        have hRegCnt : f64IsFinite regK = true →
                            ∀ (P : UnifiedProb), ValidatedProb ps pb P →
                              rangeSum j0.toNat (j.toNat + cnt.toNat)
                                (fun c => P.penCoord c (f64ValRat (betaWs.getD c.val 0#64))) ≤
                                  f64ValRat regK :=
                          fun hF P hVal => hkEq ▸ hRegK hF P hVal
                        have hmL : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                          array64 thetaPtr thetaWs ⋆
                            BwenDsOutMem outPtr outL ⋆ DsAuxMem out0 abL ⋆ R) mL := by
                          unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenDsOutMem
                            BwenDsOutStruct.toWords
                          exact sep_cast hmLU (by ac_rfl)
                        have hStepOuter : ∀ (conjK : BitVec 64) (out2 : BwenDsOutStruct)
                          (ab2 : DsAuxBufs) (m2 : Mem 64),
                            DsOutMetaEq out2 out0 → ab2.s4Ws.length = 4 → ab2.a2Ws.length = 4 →
                            ab2.vloWs.length = ab0.vloWs.length →
                              ab2.vhiWs.length = ab0.vhiWs.length →
                            ab2.cnWs.length = ab0.cnWs.length →
                              ab2.scrBs.length = ab0.scrBs.length →
                            (∀ c : Nat, j0.toNat ≤ c → c < (j + cnt).toNat →
                              ValidatedColMeta pb c ∧ ValidatedColX pb ps.n.toNat c ∧
                                ColBoxFeas pb c (betaWs.getD c 0#64)) →
                            (f64IsFinite conjK = true → ∀ (P : UnifiedProb), ValidatedProb ps pb P →
                              ∃ cVec : RVec P.p,
                                rangeSum j0.toNat (j + cnt).toNat cVec ≤ f64ValRat conjK ∧
                                ∀ k : Fin P.p, j0.toNat ≤ k.val → k.val < (j + cnt).toNat →
                                  ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
                                    P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) k * z ≤
                                      P.penCoord k z + cVec k) →
                            (f64IsFinite regK = true → ∀ (P : UnifiedProb), ValidatedProb ps pb P →
                              rangeSum j0.toNat (j + cnt).toNat
                                (fun c => P.penCoord c (f64ValRat (betaWs.getD c.val 0#64))) ≤
                                  f64ValRat regK) →
                            (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                              array64 thetaPtr thetaWs ⋆
                              BwenDsOutMem outPtr out2 ⋆ DsAuxMem out0 ab2 ⋆ R) m2 →
                            Jl (conjK, regK, j + cnt, ()) m2 :=
                          fun conjK out2 ab2 m2 hme2 hs42 ha22 hv12 hv22 hcn2 hscr2 hColsN hConjN
                            hRegN hm2 => by
                            have hjNext : (j + cnt).toNat = j.toNat + cnt.toNat :=
                              bv64_add_toNat j cnt (by omega)
                            have hmeas : j1.toNat - (j + cnt).toNat < j1.toNat - j.toNat := by
                              rw [hjNext]; rcases hcntCases with rfl | rfl <;> simp <;> omega
                            exact ih (conjK, regK, j + cnt, ()) m2 hmeas
                              ⟨by rw [hjNext]; omega, by rw [hjNext]; omega, hColsN, hConjN, hRegN,
                               out2, ab2, hme2, hs42, ha22, hv12, hv22, hcn2, hscr2, hm2⟩
                        fsplit_wp (ds_bwen_slice_dot_finish_wp hAddHi hDotNorm hDot4 hColFin
                          hMeta hCtx hbetaL hj01 hj1p hCacheL hScrL rfl rfl rfl
                          hj0Le hjLt hcntCases hcntBound hColsDone hColsCnt hConjInv hRegCnt
                          hmeL hs4L ha2L hv1L hv2L hcnL hscrL hmL hFail hStepOuter)
            clear hJ
            sym =>
              fsteps_nogrp
              · tactic =>
                  have h4n : (4 : BitVec 64).toNat = 4 := rfl
                  exact ⟨Or.inl rfl, by change j.toNat + 4 ≤ j1.toNat; omega⟩
              · tactic =>
                  exact ⟨Or.inr rfl, by change j.toNat + 1 ≤ j1.toNat; omega⟩
        · -- Exit outer loop `j = j1`: check `iv_is_finite(conj_hi) && iv_is_finite(reg_hi)`
          ftactic =>
            have hmOut : (array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi,
              outL.tmp_lo,
                outL.tmp_hi, outL.inv_1mc_hi, outL.ct_hi, outL.eta_n, outL.partial_conj_hi,
                outL.partial_reg_hi, outL.pS4, outL.pA2_4, outL.pCacheVlo, outL.pCacheVhi,
                outL.pCacheCn, outL.pScreenOut, outL.screenBase, outL.certified,
                outL.screenedCount, outL.errCode] ⋆
                (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
                 DsAuxMem out0 abL ⋆ R)) mL := by
              unfold ProbMem BwenProbMem BwenProbStruct.toWords; exact sep_cast hmLU (by ac_rfl)
            clear hmLU
            generalize hRout : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
              array64 thetaPtr thetaWs ⋆
              DsAuxMem out0 abL ⋆ R) = Rout at hmOut
            have hPackOut : ∀ (outS : BwenDsOutStruct) (m' : Mem 64), DsOutMetaEq outS out0 →
                (array64 outPtr [outS.D_lo, outS.P_hi, outS.gap_hi, outS.rad_hi, outS.tmp_lo,
                  outS.tmp_hi, outS.inv_1mc_hi, outS.ct_hi, outS.eta_n, outS.partial_conj_hi,
                  outS.partial_reg_hi, outS.pS4, outS.pA2_4, outS.pCacheVlo, outS.pCacheVhi,
                  outS.pCacheCn, outS.pScreenOut, outS.screenBase, outS.certified,
                  outS.screenedCount, outS.errCode] ⋆ Rout) m' →
                (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
                  BwenDsOutMem outPtr outS ⋆ DsAuxMem outS abL ⋆ R) m' := fun outS m' hmeS hm' => by
              rw [← hRout] at hm'; rw [dsAuxMem_eq_of_meta (out1 := outS) abL hmeS]
              unfold BwenDsOutMem BwenDsOutStruct.toWords; exact sep_cast hm' (by ac_rfl)
            sym =>
              fsteps_nogrp
              fstep
              ftactic =>
                have hJnf : J () mL := by
                  apply hJ () mL; sym => fsteps; tactic =>
                    let outE : BwenDsOutStruct := { outL with errCode := bwenErrDualNonfin }
                    refine hFail outE abL _ hmeL hs4L ha2L hv1L hv2L hcnL hscrL
                      (hPackOut outE _ hmeL ?_)
                    dsimp only [outE, bwenErrDualNonfin]; framecalc
                clear hJ
                sym =>
                  fsteps_nogrp
                  tactic =>
                    have hjEq : j.toNat = j1.toNat := by omega
                    have hconjF : f64IsFinite conjHi = true :=
                      (f64IsFinite_iff_expMask conjHi).mpr (by assumption)
                    have hregF : f64IsFinite regHi = true :=
                      (f64IsFinite_iff_expMask regHi).mpr (by assumption)
                    let outF : BwenDsOutStruct :=
                      { outL with partial_conj_hi := conjHi, partial_reg_hi := regHi }
                    refine hQ true outF abL _ hmeL hs4L ha2L hv1L hv2L hcnL hscrL
                      (hPackOut outF _ hmeL ?_) fun _ =>
                      ⟨hconjF, hregF, fun c hc1 hc2 => hColsDone c hc1 (by omega), fun P hVal => ?_⟩
                    · dsimp only [outF]; framecalc
                    · obtain ⟨cVec, hsumC, hbdC⟩ := hConjInv hconjF P hVal
                      have hregB := hRegInv hregF P hVal
                      rw [hjEq] at hsumC hbdC hregB
                      exact ⟨hconjF, hregF, ⟨cVec, hbdC, hsumC⟩, hregB⟩


#assert_std3 bwen_ds_bwen_slice_eval_wp

end LeanQbe.T.Examples.NumOpt.Proofs.DualShard.SliceAndElitist
