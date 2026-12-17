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
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualShard.SglGenBr2`: General Group-SGL Branch-2 (`bnorm2 =
  0`) WP Proof (`<= std3`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk false
set_option framecalc.normIdx false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualShard.SglGenBr2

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
open Float.Model
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf

/-! ## 1. Pure Arithmetic, Rational & Spatial Framing Helpers -/

private theorem finSum_eq_of_dim {m1 m2 : Nat} (hm : m1 = m2)
    (f1 : Fin m1 → Rat) (f2 : Fin m2 → Rat)
    (hall : ∀ k (h1 : k < m1) (h2 : k < m2), f1 ⟨k, h1⟩ = f2 ⟨k, h2⟩) :
    finSum f1 = finSum f2 := by
  subst hm; exact finSum_congr fun i => hall i.val i.isLt i.isLt

private theorem lt_2_58_of_le_maxDim {k : Nat} (h : k ≤ bwenMaxDim) : k < 2 ^ 58 :=
  Nat.lt_of_le_of_lt h (by decide)

private theorem bv64_add1_of_lt_max {x : BitVec 64} {n : Nat}
    (hlt : x.toNat < n) (hn : n ≤ bwenMaxDim) : (x + 1).toNat = x.toNat + 1 :=
  bv64_add1_toNat x (Nat.lt_of_le_of_lt (Nat.le_trans hlt hn) (by decide))

private theorem dec_sub_bv {x : BitVec 64} {n : Nat}
    (hx1 : (x + 1).toNat = x.toNat + 1) (hlt : x.toNat < n) :
    n - (x + 1).toNat < n - x.toNat :=
  hx1 ▸ Nat.sub_lt_sub_left hlt (Nat.lt_succ_self _)

private theorem le_inc_bv {x : BitVec 64} {a : Nat}
    (hx1 : (x + 1).toNat = x.toNat + 1) (h : a ≤ x.toNat) : a ≤ (x + 1).toNat :=
  hx1 ▸ Nat.le_succ_of_le h

private theorem inc_le_bv {x : BitVec 64} {b : Nat}
    (hx1 : (x + 1).toNat = x.toNat + 1) (h : x.toNat < b) : (x + 1).toNat ≤ b :=
  hx1 ▸ h

private theorem eq_of_lt_succ_not_lt {a b : Nat} (h1 : a < b + 1) (h2 : ¬a < b) : a = b :=
  Nat.le_antisymm (Nat.le_of_lt_succ h1) (Nat.le_of_not_lt h2)

private theorem lt_of_lt_succ_ne {a b : Nat} (h1 : a < b + 1) (h2 : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h1) h2

private theorem eq_of_le_not_lt {a b : Nat} (h1 : a ≤ b) (h2 : ¬a < b) : a = b :=
  Nat.le_antisymm h1 (Nat.le_of_not_lt h2)

private theorem nat_pos_of_bv_ne0 {x : BitVec 64} (h : x ≠ 0#64) : 0 < x.toNat :=
  Nat.pos_of_ne_zero fun h0 => h (BitVec.eq_of_toNat_eq h0)

private theorem col1_take_len {xWs : List (BitVec 64)} {j n p : Nat}
    (hxL : xWs.length = n * p) (hj : j < p) :
    ((xWs.drop (j * n)).take n).length = n := by
  have h1 : j * n + n ≤ xWs.length := by
    rw [hxL, Nat.mul_comm n p, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right n hj
  rw [List.length_take, List.length_drop, Nat.min_eq_left (Nat.le_sub_of_add_le' h1)]

private theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)

private theorem rat_sub_le_sub_right {a b c : Rat} (h : a ≤ b) : a - c ≤ b - c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
  exact Rat.add_le_add_right.mpr h

private def Br2State (probPtr thetaPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (thetaWs : List (BitVec 64))
    (out0 : BwenDsOutStruct) (ab0 : DsAuxBufs) (F : Mem 64 → Prop)
    (out : BwenDsOutStruct) (ab : DsAuxBufs) (m : Mem 64) : Prop :=
  DsOutMetaEq out out0 ∧ out.partial_reg_hi = out0.partial_reg_hi ∧
  ab.s4Ws.length = 4 ∧ ab.a2Ws.length = 4 ∧
  ab.vloWs.length = ab0.vloWs.length ∧ ab.vhiWs.length = ab0.vhiWs.length ∧
  ab.cnWs.length = ab0.cnWs.length ∧ ab.scrBs = ab0.scrBs ∧
  (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
    BwenDsOutMem outPtr out ⋆ DsAuxMem out0 ab ⋆ F) m

section Br2Helpers

variable {probPtr thetaPtr outPtr : BitVec 64}
variable {ps : BwenProbStruct} {pb : ProbBufs} {thetaWs : List (BitVec 64)}
variable {out0 out : BwenDsOutStruct} {ab0 ab : DsAuxBufs} {F : Mem 64 → Prop} {m : Mem 64}

private theorem br2_focus_pX
    (h : Br2State probPtr thetaPtr outPtr ps pb thetaWs out0 ab0 F out ab m) :
    ∃ R : Mem 64 → Prop, (cell64 (probPtr + 24#64) ps.pX ⋆ R) m := by
  have hm := h.2.2.2.2.2.2.2.2
  dsimp only [ProbMem, BwenProbMem] at hm
  rw [array64_cell_out probPtr ps.toWords 3 (show 3 < 13 from by decide)] at hm
  exact ⟨_, fperm% hm⟩

private theorem br2_focus_errCode
    (h : Br2State probPtr thetaPtr outPtr ps pb thetaWs out0 ab0 F out ab m) :
    ∃ R : Mem 64 → Prop, (cell64 (outPtr + 160#64) out.errCode ⋆ R) m ∧
      ∀ v m', (cell64 (outPtr + 160#64) v ⋆ R) m' →
        Br2State probPtr thetaPtr outPtr ps pb thetaWs out0 ab0 F
          { out with errCode := v } ab m' := by
  rcases h with ⟨hme, hreg, hs4, ha2, hv1, hv2, hcn, hscr, hm⟩
  dsimp only [BwenDsOutMem] at hm
  rw [array64_cell_out outPtr out.toWords 20 (show 20 < 21 from by decide)] at hm
  refine ⟨_, fperm% hm, fun v m' hm' => ⟨hme, hreg, hs4, ha2, hv1, hv2, hcn, hscr, ?_⟩⟩
  have hset : out.toWords.set 20 v = ({ out with errCode := v } : BwenDsOutStruct).toWords := rfl
  dsimp only [BwenDsOutMem]
  rw [← hset, ← array64_cell_in outPtr out.toWords 20 v (show 20 < 21 from by decide)]
  exact fperm% hm'

private theorem br2_focus_partialConj
    (h : Br2State probPtr thetaPtr outPtr ps pb thetaWs out0 ab0 F out ab m) :
    ∃ R : Mem 64 → Prop, (cell64 (outPtr + 72#64) out.partial_conj_hi ⋆ R) m ∧
      ∀ v m', (cell64 (outPtr + 72#64) v ⋆ R) m' →
        Br2State probPtr thetaPtr outPtr ps pb thetaWs out0 ab0 F
          { out with partial_conj_hi := v } ab m' := by
  rcases h with ⟨hme, hreg, hs4, ha2, hv1, hv2, hcn, hscr, hm⟩
  dsimp only [BwenDsOutMem] at hm
  rw [array64_cell_out outPtr out.toWords 9 (show 9 < 21 from by decide)] at hm
  refine ⟨_, fperm% hm, fun v m' hm' => ⟨hme, hreg, hs4, ha2, hv1, hv2, hcn, hscr, ?_⟩⟩
  have hset : out.toWords.set 9 v =
      ({ out with partial_conj_hi := v } : BwenDsOutStruct).toWords := rfl
  dsimp only [BwenDsOutMem]
  rw [← hset, ← array64_cell_in outPtr out.toWords 9 v (show 9 < 21 from by decide)]
  exact fperm% hm'

private theorem br2_load_view
    (h : Br2State probPtr thetaPtr outPtr ps pb thetaWs out0 ab0 F out ab m) :
    ∃ R : Mem 64 → Prop,
      (cell64 (probPtr + 40#64) ps.pLamPos ⋆ cell64 (probPtr + 48#64) ps.pLamNeg ⋆
       array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
       cell64 (outPtr + 32#64) out.tmp_lo ⋆ cell64 (outPtr + 40#64) out.tmp_hi ⋆ R) m := by
  have hm := h.2.2.2.2.2.2.2.2
  dsimp only [ProbMem, BwenProbMem] at hm
  rw [array64_cell_out probPtr ps.toWords 5 (show 5 < 13 from by decide),
      array64_split_head (p := probPtr + 48#64) (xs := ps.toWords.drop 6)
        (show 1 ≤ 7 from by decide),
      bwenDsOutMem_split_tmp outPtr out] at hm
  exact ⟨_, fperm% hm⟩

private theorem br2_dot1_spec {Q' : Post [.bool]} {X : XPost} {j : BitVec 64}
    (hMeta : ValidatedMeta ps pb) (hthL : thetaWs.length = ps.n.toNat)
    (hjLt : j.toNat < ps.p.toNat)
    (hSt : Br2State probPtr thetaPtr outPtr ps pb thetaWs out0 ab0 F out ab m)
    (hk : ∀ (ok1 : Bool) (s0 a2_0 : BitVec 64) (mD : Mem 64),
      let abD : DsAuxBufs := { ab with s4Ws := ab.s4Ws.set 0 s0, a2Ws := ab.a2Ws.set 0 a2_0 }
      Br2State probPtr thetaPtr outPtr ps pb thetaWs out0 ab0 F out abD mD →
      (ok1 = true → DsColDotNormOk pb ps.n.toNat thetaWs j.toNat s0 a2_0) →
      (∃ R, (cell64 out0.pS4 s0 ⋆ cell64 out0.pA2_4 a2_0 ⋆ R) mD) →
      Q' (ok1, ()) mD) :
    ivDotAndNormF64Spec
      (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n, out0.pS4, out0.pA2_4, ()) m Q' X := by
  rcases hSt with ⟨hme, hreg, hs4L, ha2L, hv1L, hv2L, hcnL, hscrEq, hm⟩
  have hs4Pos : 1 ≤ ab.s4Ws.length := hs4L.symm ▸ (by decide : 1 ≤ 4)
  have ha2Pos : 1 ≤ ab.a2Ws.length := ha2L.symm ▸ (by decide : 1 ≤ 4)
  let Ftail : Mem 64 → Prop :=
    BwenDsOutMem outPtr out ⋆
    array64 (out0.pS4 + 8#64) (ab.s4Ws.drop 1) ⋆
    array64 (out0.pA2_4 + 8#64) (ab.a2Ws.drop 1) ⋆
    (if out0.pCacheVlo = 0#64 then emp
     else array64 out0.pCacheVlo ab.vloWs ⋆ array64 out0.pCacheVhi ab.vhiWs ⋆
          array64 out0.pCacheCn ab.cnWs) ⋆
    (if out0.pScreenOut = 0#64 then emp
     else array (t := i8) out0.pScreenOut ab.scrBs) ⋆ F
  let Frest : Mem 64 → Prop := ProbMem probPtr ps pb ⋆ (array64 thetaPtr thetaWs ⋆ Ftail)
  have hm1 : (cell64 out0.pS4 (ab.s4Ws.getD 0 0#64) ⋆
      cell64 out0.pA2_4 (ab.a2Ws.getD 0 0#64) ⋆ Frest) m := by
    dsimp only [DsAuxMem] at hm
    rw [array64_split_head hs4Pos, array64_split_head ha2Pos] at hm
    exact fperm% [Frest, Ftail] hm
  refine ⟨(pb.xWs.drop (j.toNat * ps.n.toNat)).take ps.n.toNat, thetaWs,
    ab.s4Ws.getD 0 0#64, ab.a2Ws.getD 0 0#64, Frest, hm1,
    fun mR hmR =>
      ⟨probMem_col1_slice_meta hmR hMeta hjLt,
       ⟨ProbMem probPtr ps pb ⋆ Ftail, fperm% [Frest] hmR⟩⟩,
    col1_take_len hMeta.2.2.2.2.2.2.2.2.2.2.2.2.1 hjLt,
    hthL, lt_2_58_of_le_maxDim hMeta.2.1,
    fun ok1 s0 a2_0 mD hmD' hok1 => ?_⟩
  have hStD : Br2State probPtr thetaPtr outPtr ps pb thetaWs out0 ab0 F out
      { ab with s4Ws := ab.s4Ws.set 0 s0, a2Ws := ab.a2Ws.set 0 a2_0 } mD := by
    refine ⟨hme, hreg, by rw [List.length_set]; exact hs4L,
      by rw [List.length_set]; exact ha2L, hv1L, hv2L, hcnL, hscrEq, ?_⟩
    dsimp only [DsAuxMem]
    rw [← array64_join_head hs4Pos, ← array64_join_head ha2Pos]
    exact fperm% [Frest, Ftail] hmD'
  exact hk ok1 s0 a2_0 mD hStD (fun h => dsColDotNormOk_of_dot1 (hok1 h)) ⟨Frest, hmD'⟩

private theorem br2_enclose_spec {Q' : Post [.bool]} {X : XPost} {s0 a2_0 j : BitVec 64}
    (hCacheL : out0.pCacheVlo ≠ 0#64 →
      ab0.vloWs.length = ps.p.toNat ∧ ab0.vhiWs.length = ps.p.toNat ∧ ab0.cnWs.length = ps.p.toNat)
    (hjLt : j.toNat < ps.p.toNat)
    (hSt : Br2State probPtr thetaPtr outPtr ps pb thetaWs out0 ab0 F out ab m)
    (hk : ∀ (okE : Bool) (out3 : BwenDsOutStruct) (ab3 : DsAuxBufs) (m3 : Mem 64),
      Br2State probPtr thetaPtr outPtr ps pb thetaWs out0 ab0 F out3 ab3 m3 →
      (okE = true →
        f64IsFinite out3.tmp_lo = true ∧ f64IsFinite out3.tmp_hi = true ∧
        (0 ≤ f64ValRat out.inv_1mc_hi → 0 ≤ f64ValRat out.ct_hi →
          ∃ errHi ca : BitVec 64,
            f64IsFinite errHi = true ∧ f64IsFinite ca = true ∧ 0 ≤ f64ValRat ca ∧
            f64ValRat out.inv_1mc_hi * (f64ValRat a2_0 + f64ValRat out.eta_n) ≤
              ratSq (f64ValRat ca) ∧
            f64ValRat out.ct_hi * f64ValRat ca + f64ValRat out.eta_n ≤ f64ValRat errHi ∧
            f64ValRat out3.tmp_lo ≤ f64ValRat s0 - f64ValRat errHi ∧
            f64ValRat s0 + f64ValRat errHi ≤ f64ValRat out3.tmp_hi)) →
      Q' (okE, ()) m3) :
    bwenDsEncloseCacheSpec (s0, a2_0, j, outPtr, ()) m Q' X := by
  rcases hSt with ⟨hme, hreg, hs4L, ha2L, hv1L, hv2L, hcnL, hscrEq, hm⟩
  let Fenc : Mem 64 → Prop :=
    ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
    array64 out0.pS4 ab.s4Ws ⋆ array64 out0.pA2_4 ab.a2Ws ⋆
    (if out0.pScreenOut = 0#64 then emp
     else array (t := i8) out0.pScreenOut ab.scrBs) ⋆ F
  have hmEnc : (BwenDsOutMem outPtr out ⋆
      (if out.pCacheVlo = 0#64 then emp
       else array64 out.pCacheVlo ab.vloWs ⋆ array64 out.pCacheVhi ab.vhiWs ⋆
            array64 out.pCacheCn ab.cnWs) ⋆ Fenc) m := by
    dsimp only [DsAuxMem] at hm
    rw [← hme.2.2.2.2.2.1, ← hme.2.2.2.2.2.2.1, ← hme.2.2.2.2.2.2.2.1] at hm
    exact fperm% [Fenc] hm
  refine ⟨out, ab.vloWs, ab.vhiWs, ab.cnWs, Fenc, hmEnc,
    fun hne => by
      obtain ⟨h1, h2, h3⟩ := hCacheL (fun h0 => hne (hme.2.2.2.2.2.1.trans h0))
      exact ⟨hv1L.symm ▸ h1.symm ▸ hjLt, hv2L.trans (h2.trans (h1.symm.trans hv1L.symm)),
        hcnL.trans (h3.trans (h1.symm.trans hv1L.symm))⟩,
    fun okE out3 vlo' vhi' cn' m3 hme3 hreg3' hv1' hv2' hcn' hm3 hokE => ?_⟩
  let ab3 : DsAuxBufs := { ab with vloWs := vlo', vhiWs := vhi', cnWs := cn' }
  have hSt3 : Br2State probPtr thetaPtr outPtr ps pb thetaWs out0 ab0 F out3 ab3 m3 := by
    refine ⟨dsOutMetaEq_trans hme3 hme, hreg3'.trans hreg, hs4L, ha2L,
      hv1'.trans hv1L, hv2'.trans hv2L, hcn'.trans hcnL, hscrEq, ?_⟩
    dsimp only [DsAuxMem, ab3]
    rw [hme.2.2.2.2.2.1, hme.2.2.2.2.2.2.1, hme.2.2.2.2.2.2.2.1] at hm3
    exact fperm% [Fenc] hm3
  exact hk okE out3 ab3 m3 hSt3 hokE

private theorem br2_coord_conj_spec {Q' : Post [f64]} {X : XPost} {j wLo wHi : BitVec 64}
    (hMeta : ValidatedMeta ps pb) (hjLt : j.toNat < ps.p.toNat)
    (hcm : ValidatedColMeta pb j.toNat)
    (hSt : Br2State probPtr thetaPtr outPtr ps pb thetaWs out0 ab0 F out ab m)
    (hk : ∀ cj : BitVec 64,
      (f64IsFinite cj = true →
        f64IsFinite wLo = true ∧ f64IsFinite wHi = true ∧
        ∀ (P : UnifiedProb), ValidatedProb ps pb P →
          ∀ (hj : j.toNat < P.p) (v z : Rat),
            f64ValRat wLo ≤ v → v ≤ f64ValRat wHi →
            loSat (P.lo ⟨j.toNat, hj⟩) z → hiSat (P.hi ⟨j.toNat, hj⟩) z →
            v * z ≤ P.penCoord ⟨j.toNat, hj⟩ z + f64ValRat cj) →
      Q' (cj, ()) m) :
    bwenDsCoordConjHiSpec (probPtr, j, wLo, wHi, ()) m Q' X :=
  ⟨ps, pb, array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr out ⋆ DsAuxMem out0 ab ⋆ F,
    fperm% hSt.2.2.2.2.2.2.2.2, hMeta, hjLt, hcm, hk⟩

end Br2Helpers

private theorem br2_enclose_bounds {n j : Nat} {pb : ProbBufs} {thetaWs : List (BitVec 64)}
    {out0 out : BwenDsOutStruct} {s0 a2_0 vLo vHi : BitVec 64}
    (hCtx : DualCtxSound n thetaWs out0) (hme : DsOutMetaEq out out0)
    (hdn : DsColDotNormOk pb n thetaWs j s0 a2_0)
    (hEncBd : 0 ≤ f64ValRat out.inv_1mc_hi → 0 ≤ f64ValRat out.ct_hi →
      ∃ errHi ca : BitVec 64,
        f64IsFinite errHi = true ∧ f64IsFinite ca = true ∧ 0 ≤ f64ValRat ca ∧
        f64ValRat out.inv_1mc_hi * (f64ValRat a2_0 + f64ValRat out.eta_n) ≤
          ratSq (f64ValRat ca) ∧
        f64ValRat out.ct_hi * f64ValRat ca + f64ValRat out.eta_n ≤ f64ValRat errHi ∧
        f64ValRat vLo ≤ f64ValRat s0 - f64ValRat errHi ∧
        f64ValRat s0 + f64ValRat errHi ≤ f64ValRat vHi) :
    let a : RVec n := fun i => f64ValRat (pb.xWs.getD (j * n + i.val) 0#64)
    let θ : RVec n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
    f64ValRat vLo ≤ dot a θ ∧ dot a θ ≤ f64ValRat vHi := by
  have hCtx2 : DualCtxSound n thetaWs out := by
    dsimp only [DualCtxSound] at hCtx ⊢
    rw [hme.1, hme.2.1, hme.2.2.1]; exact hCtx
  obtain ⟨errHi, cnHi, _, hcnF, hcnNN, hcaSq, herrLe, hloLe, hhiGe⟩ :=
    hEncBd hCtx2.2.2.2.1 hCtx2.2.2.2.2.2.1
  exact ds_cs_dot_enclose hCtx2 hcnF hcnNN
    hdn.2.2.2.2.1 hdn.2.2.2.2.2 hcaSq herrLe hloLe hhiGe

private def TryInv (ps : BwenProbStruct) (pb : ProbBufs) (thetaWs : List (BitVec 64))
    (g0 j : Nat) (usqC h2T : BitVec 64) : Prop :=
  f64IsFinite usqC = true → f64IsFinite h2T = true →
    ∀ (P : UnifiedProb), ValidatedProb ps pb P →
      ∃ uVec cVec : RVec P.p,
        rangeSum g0 j (fun c => ratSq (uVec c)) ≤ f64ValRat usqC ∧
        rangeSum g0 j cVec ≤ f64ValRat h2T ∧
        ∀ c : Fin P.p, g0 ≤ c.val → c.val < j →
          ∀ z : Rat, loSat (P.lo c) z → hiSat (P.hi c) z →
            (P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) c - uVec c) * z ≤
              P.penCoord c z + cVec c

private theorem tryInv_init (ps : BwenProbStruct) (pb : ProbBufs) (thetaWs : List (BitVec 64))
    (g0 : Nat) : TryInv ps pb thetaWs g0 g0 0#64 0#64 :=
  fun _ _ _ _ => ⟨fun _ => 0, fun _ => 0,
    by rw [rangeSum_empty, f64ValRat_zero]; exact Rat.le_refl,
    by rw [rangeSum_empty, f64ValRat_zero]; exact Rat.le_refl,
    fun _ h1 h2 => absurd h2 (Nat.not_lt_of_ge h1)⟩

private theorem tryInv_step {ps : BwenProbStruct} {pb : ProbBufs} {thetaWs : List (BitVec 64)}
    {g0 : Nat} {j2 usqC h2T tmpLo tmpHi uj uj2 usqN wLo wHi cj h2N : BitVec 64}
    (hj2Lo : g0 ≤ j2.toNat) (hj2P : j2.toNat < ps.p.toNat)
    (hTryInv : TryInv ps pb thetaWs g0 j2.toNat usqC h2T)
    (hEnc : f64ValRat tmpLo ≤
        dot (fun i : Fin ps.n.toNat => f64ValRat (pb.xWs.getD (j2.toNat * ps.n.toNat + i.val) 0#64))
          (fun i : Fin ps.n.toNat => f64ValRat (thetaWs.getD i.val 0#64)) ∧
        dot (fun i : Fin ps.n.toNat => f64ValRat (pb.xWs.getD (j2.toNat * ps.n.toNat + i.val) 0#64))
          (fun i : Fin ps.n.toNat => f64ValRat (thetaWs.getD i.val 0#64)) ≤ f64ValRat tmpHi)
    (hUj2 : f64IsFinite uj2 = true →
      f64IsFinite uj = true ∧ f64IsFinite uj = true ∧ f64ValRat uj * f64ValRat uj ≤ f64ValRat uj2)
    (hUsqN : f64IsFinite usqN = true →
      f64IsFinite usqC = true ∧ f64IsFinite uj2 = true ∧
        f64ValRat usqC + f64ValRat uj2 ≤ f64ValRat usqN)
    (hwLo : f64IsFinite wLo = true →
      f64IsFinite tmpLo = true ∧ f64IsFinite uj = true ∧
        f64ValRat wLo ≤ f64ValRat tmpLo - f64ValRat uj)
    (hwHi : f64IsFinite wHi = true →
      f64IsFinite tmpHi = true ∧ f64IsFinite uj = true ∧
        f64ValRat tmpHi - f64ValRat uj ≤ f64ValRat wHi)
    (hcj : f64IsFinite cj = true →
      f64IsFinite wLo = true ∧ f64IsFinite wHi = true ∧
      ∀ (P : UnifiedProb), ValidatedProb ps pb P →
        ∀ (hj : j2.toNat < P.p) (v z : Rat),
          f64ValRat wLo ≤ v → v ≤ f64ValRat wHi →
          loSat (P.lo ⟨j2.toNat, hj⟩) z → hiSat (P.hi ⟨j2.toNat, hj⟩) z →
          v * z ≤ P.penCoord ⟨j2.toNat, hj⟩ z + f64ValRat cj)
    (hH2N : f64IsFinite h2N = true →
      f64IsFinite h2T = true ∧ f64IsFinite cj = true ∧
        f64ValRat h2T + f64ValRat cj ≤ f64ValRat h2N) :
    TryInv ps pb thetaWs g0 (j2.toNat + 1) usqN h2N := by
  intro hUNF h2NF P hVal
  obtain ⟨husqF, huj2F, haddU⟩ := hUsqN hUNF
  obtain ⟨_, _, hmulU⟩ := hUj2 huj2F
  obtain ⟨hh2F, hcjF, haddC⟩ := hH2N h2NF
  obtain ⟨uPrev, cPrev, hsumU, hsumC, hbdP⟩ := hTryInv husqF hh2F P hVal
  obtain ⟨hwLoF, hwHiF, hcc⟩ := hcj hcjF
  have hloB := (hwLo hwLoF).2.2
  have hhiB := (hwHi hwHiF).2.2
  have hPn := hVal.1
  have hj2Pp : j2.toNat < P.p := hVal.2.1 ▸ hj2P
  have hX := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let uNext : RVec P.p := fun c => if c.val = j2.toNat then f64ValRat uj else uPrev c
  let cNext : RVec P.p := fun c => if c.val = j2.toNat then f64ValRat cj else cPrev c
  refine ⟨uNext, cNext, ?_, ?_, fun c hc1 hc2 z hloS hhiS => ?_⟩
  · have hst := rangeSum_update (p := P.p) (g0 := g0) (j := j2.toNat) hj2Lo hj2Pp
      (fun c => ratSq (uPrev c)) (ratSq (f64ValRat uj))
    have hcongr : rangeSum g0 (j2.toNat + 1) (fun c => ratSq (uNext c)) =
        rangeSum g0 (j2.toNat + 1)
          (fun c => if c.val = j2.toNat then ratSq (f64ValRat uj) else ratSq (uPrev c)) :=
      rangeSum_congr fun c _ _ => by dsimp only [uNext]; split <;> rfl
    rw [hcongr, hst]
    exact Rat.le_trans (rat_add_le_add hsumU hmulU) haddU
  · rw [rangeSum_update (p := P.p) (g0 := g0) (j := j2.toNat) hj2Lo hj2Pp cPrev (f64ValRat cj)]
    exact Rat.le_trans (Rat.add_le_add_right.mpr hsumC) haddC
  · dsimp only [uNext, cNext]
    by_cases heq : c.val = j2.toNat
    · simp only [heq, ↓reduceIte]
      have hdotEq : dot (fun i : Fin ps.n.toNat =>
          f64ValRat (pb.xWs.getD (j2.toNat * ps.n.toNat + i.val) 0#64))
          (fun i : Fin ps.n.toNat => f64ValRat (thetaWs.getD i.val 0#64)) =
          P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) c := by
        dsimp only [dot, UnifiedProb.xtVec, UnifiedProb.col]
        refine finSum_eq_of_dim hPn _ _ fun i hi1 hi2 => ?_
        dsimp only; rw [hPn, ← heq, (hX ⟨i, hi2⟩ c).2]
      rw [hdotEq] at hEnc
      have h1 := hcc P hVal hj2Pp
        (P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) c - f64ValRat uj) z
        (Rat.le_trans hloB (rat_sub_le_sub_right hEnc.1))
        (Rat.le_trans (rat_sub_le_sub_right hEnc.2) hhiB)
      rw [show (⟨j2.toNat, hj2Pp⟩ : Fin P.p) = c from Fin.ext heq.symm] at h1
      exact h1 hloS hhiS
    · simp only [heq, ↓reduceIte]
      exact hbdP c hc1 (lt_of_lt_succ_ne hc2 heq) z hloS hhiS

private theorem tryInv_exit_conj {ps : BwenProbStruct} {pb : ProbBufs}
    {thetaWs : List (BitVec 64)} {g gwW usqC h2T unormChk : BitVec 64} {g0 g1 : Nat}
    (hngNe : ps.nGroups ≠ 0#64)
    (hKindSgl : (pb.gKindWs.getD g.toNat 0#32).toNat = bwenKindGroupSgl)
    (hg0N : g0 = psGrpStart ps pb g.toNat) (hg1N : g1 = psGrpEnd ps pb g.toNat)
    (hgwEq : gwW = pb.gWws.getD g.toNat 0#64)
    (hTryInv : TryInv ps pb thetaWs g0 g1 usqC h2T)
    (husqF : f64IsFinite usqC = true) (hh2F : f64IsFinite h2T = true)
    (hunNN : 0 ≤ f64ValRat unormChk)
    (hunSq : f64ValRat usqC ≤ ratSq (f64ValRat unormChk))
    (hunLe : f64ValRat unormChk ≤ f64ValRat gwW)
    (P : UnifiedProb) (hVal : ValidatedProb ps pb P) (hg : g.toNat < P.effNg) :
    P.BlockConjBound ⟨g.toNat, hg⟩
      (P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64))) (f64ValRat h2T) := by
  obtain ⟨uVec, cVec, hsumU, hsumC, hbdC⟩ := hTryInv husqF hh2F P hVal
  have hG2 := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (hVal.2.2.1 ▸ nat_pos_of_bv_ne0 hngNe)
  have hkdEq : P.gKind ⟨g.toNat, hg⟩ = .groupSgl := by
    have h := (hG2.2 ⟨g.toNat, hg⟩).1
    rw [hKindSgl] at h
    exact (Option.some.inj h).symm
  have hgwP : f64ValRat gwW = P.gWeight ⟨g.toNat, hg⟩ := by
    rw [hgwEq]; exact (hG2.2 ⟨g.toNat, hg⟩).2.2
  rw [hg0N, hg1N, psGrpStart_eq_of_val hVal ⟨g.toNat, hg⟩,
    psGrpEnd_eq_of_val hVal ⟨g.toNat, hg⟩] at hsumU hsumC hbdC
  exact groupSgl_infconv_blockConj P ⟨g.toNat, hg⟩ _ uVec cVec hkdEq
    (Rat.le_trans hsumU (Rat.le_trans hunSq (ratSq_le_of_le_nonneg hunNN (hgwP ▸ hunLe))))
    hbdC hsumC

/-! ## 2. Public Subexpressions & Branch-2 WP Proofs -/

public section

c0_subexpr! dsSglGenMainSub from bwen_ds_sgl_gen_eval_body at
  [to_group, body 0, to_group, body 0, to_group, body 0]

c0_subexpr! dsSglGenBr2Sub from dsSglGenMainSub at
  [to_group, entry, to_jnz, jnzF]

end

private c0_subexpr! dsSglGenBr2LoopBSub from dsSglGenBr2Sub at
  [to_group, body 0, to_jnz, jnzF, after_call "f64_sqrt_hi",
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_group, body 0]

private theorem ds_sgl_gen_br2_loopb_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {Jif : Cont [f64, i64]} {probPtr g thetaPtr outPtr g0Bv g1Bv gwW scTry : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {thetaWs : List (BitVec 64)}
    {out0 outL : BwenDsOutStruct} {ab0 abL : DsAuxBufs} {F : Mem 64 → Prop} {mL : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec) (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec) (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    (hEncCache : Γ.Has "bwen_ds_enclose_cache" bwenDsEncloseCacheSpec)
    (hCoordConj : Γ.Has "bwen_ds_coord_conj_hi" bwenDsCoordConjHiSpec)
    (hMeta : ValidatedMeta ps pb) (hCtx : DualCtxSound ps.n.toNat thetaWs out0)
    (hngNe : ps.nGroups ≠ 0#64) (hKindSgl : (pb.gKindWs.getD g.toNat 0#32).toNat = bwenKindGroupSgl)
    (hColsM : ∀ c : Nat, g0Bv.toNat ≤ c → c < g1Bv.toNat → ValidatedColMeta pb c)
    (hCacheL : out0.pCacheVlo ≠ 0#64 →
      ab0.vloWs.length = ps.p.toNat ∧ ab0.vhiWs.length = ps.p.toNat ∧ ab0.cnWs.length = ps.p.toNat)
    (hg0N : g0Bv.toNat = psGrpStart ps pb g.toNat) (hg1N : g1Bv.toNat = psGrpEnd ps pb g.toNat)
    (hg0Lt1' : g0Bv.toNat < g1Bv.toNat) (hg1LeP' : g1Bv.toNat ≤ ps.p.toNat)
    (hgwF : f64IsFinite (pb.gWws.getD g.toNat 0#64) = true)
    (hgwEq : gwW = pb.gWws.getD g.toNat 0#64)
    (hStL : Br2State probPtr thetaPtr outPtr ps pb thetaWs out0 ab0 F outL abL mL)
    (hJif : ∀ outZ abZ jZ mZ,
      Br2State probPtr thetaPtr outPtr ps pb thetaWs out0 ab0 F outZ abZ mZ →
      Jif (0#64, jZ, ()) mZ)
    (hQ : ∀ (ok : Bool) (out' : BwenDsOutStruct) (ab' : DsAuxBufs) (m' : Mem 64),
      Br2State probPtr thetaPtr outPtr ps pb thetaWs out0 ab0 F out' ab' m' →
      (ok = true → f64IsFinite out'.partial_conj_hi = true ∧
        (∀ c : Nat, psGrpStart ps pb g.toNat ≤ c → c < psGrpEnd ps pb g.toNat →
          ValidatedColX pb ps.n.toNat c) ∧
        ∀ (P : UnifiedProb), ValidatedProb ps pb P → ∀ hg : g.toNat < P.effNg,
          P.BlockConjBound ⟨g.toNat, hg⟩
            (P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)))
            (f64ValRat out'.partial_conj_hi)) → Q (ok, ()) m') :
    wp Γ Q X (dsSglGenBr2LoopBSub probPtr thetaPtr outPtr ps.n g0Bv g1Bv gwW
      out0.pS4 out0.pA2_4 (Jif, ()) scTry) mL := by
  dsimp only [dsSglGenBr2LoopBSub]
  have hpM : ps.p.toNat ≤ bwenMaxDim := hMeta.2.2.2.1
  have hthL : thetaWs.length = ps.n.toNat := hCtx.1
  have hlpL := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlnL := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hFail : ∀ out' ab' m',
      Br2State probPtr thetaPtr outPtr ps pb thetaWs out0 ab0 F out' ab' m' → Q (false, ()) m' :=
    fun out' ab' m' hSt => hQ false out' ab' m' hSt (fun h => nomatch h)
  refine wp_loop_inv (ts := [i64, f64, f64])
    (fun (j2, usqC, h2T, ()) m2 =>
      g0Bv.toNat ≤ j2.toNat ∧ j2.toNat ≤ g1Bv.toNat ∧
      (∀ c : Nat, g0Bv.toNat ≤ c → c < j2.toNat → ValidatedColX pb ps.n.toNat c) ∧
      TryInv ps pb thetaWs g0Bv.toNat j2.toNat usqC h2T ∧
      ∃ out2 ab2, Br2State probPtr thetaPtr outPtr ps pb thetaWs out0 ab0 F out2 ab2 m2)
    (fun (j2, _, _, ()) _ => g1Bv.toNat - j2.toNat)
    (fun Jb hJb => by
      sym => fsteps_nogrp; tactic =>
        exact ⟨Nat.le_refl _, Nat.le_of_lt hg0Lt1',
          fun _ h1 h2 => absurd h2 (Nat.not_lt_of_ge h1),
          tryInv_init ps pb thetaWs g0Bv.toNat, outL, abL, hStL⟩)
    (fun Jb (j2, usqC, h2T, ()) m2 hinvB ihB => ?_)
  clear hStL
  rcases hinvB with ⟨hj2Lo, hj2Hi, hXdone2, hTryInv, out2, ab2, hSt2⟩
  obtain ⟨Fpx, hm2P⟩ := br2_focus_pX hSt2
  sym =>
    fsteps_nogrp
    · ftactic =>
        clear hm2P Fpx
        have hj2Lt : j2.toNat < g1Bv.toNat := by assumption
        have hj2P : j2.toNat < ps.p.toNat := Nat.lt_of_lt_of_le hj2Lt hg1LeP'
        refine head_wp_call
          (vs := (ps.pX + j2 * ps.n * 8#64, thetaPtr, ps.n, out0.pS4, out0.pA2_4, ())) rfl
          (hDotNorm _ m2 _ X (br2_dot1_spec hMeta hthL hj2P hSt2
            fun ok1 s0 a2_0 mD hStD hdn' ⟨Fc, hmC⟩ => ?_))
        cases ok1
        · clear hmC Fc
          obtain ⟨Fe, hme, hBack⟩ := br2_focus_errCode hStD
          sym => fsteps_nogrp; tactic => exact hFail _ _ _ (hBack _ _ (by assumption))
        have hdn := hdn' rfl
        sym =>
          fsteps_nogrp
          ftactic =>
            clear hmC Fc
            refine head_wp_call (vs := (s0, a2_0, j2, outPtr, ())) rfl
              (hEncCache _ mD _ X (br2_enclose_spec hCacheL hj2P hStD
                fun okE out3 ab3 m3 hSt3 hokE => ?_))
            cases okE
            · sym => fsteps_nogrp; tactic => exact hFail out3 ab3 m3 hSt3
            have hEnc := br2_enclose_bounds hCtx hSt2.1 hdn (hokE rfl).2.2
            obtain ⟨Fv, hm3V⟩ := br2_load_view hSt3
            have hcm := hColsM j2.toNat hj2Lo hj2Lt
            have hj21 := bv64_add1_of_lt_max hj2Lt (Nat.le_trans hg1LeP' hpM)
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join_same_uncond
                  (fun _ (smv, ()) => by
                    sym =>
                      fsteps_nogrp
                      fcall hMulHi; rename_i uj2 hUj2
                      fsteps_nogrp
                      fcall hAddHi; rename_i usqN hUsqN
                      fsteps_nogrp
                      fcall hSubLo; rename_i wLo hwLo
                      fsteps_nogrp
                      fcall hSubHi; rename_i wHi hwHi
                      fsteps_nogrp
                      ftactic =>
                        clear hm3V Fv
                        refine head_wp_call (vs := (probPtr, j2, wLo, wHi, ())) rfl
                          (hCoordConj _ m3 _ X (br2_coord_conj_spec hMeta hj2P hcm hSt3
                            fun cj hcj => ?_))
                        sym =>
                          fsteps_nogrp
                          fcall hAddHi; rename_i h2N hH2N
                          fsteps_nogrp
                          · tactic => exact dec_sub_bv hj21 hj2Lt
                          · tactic =>
                              refine ⟨le_inc_bv hj21 hj2Lo, inc_le_bv hj21 hj2Lt,
                                fun c hc1 hc2 => ?_,
                                hj21 ▸ tryInv_step hj2Lo hj2P hTryInv hEnc hUj2 hUsqN
                                  hwLo hwHi hcj hH2N,
                                out3, ab3, hSt3⟩
                              rw [hj21] at hc2
                              by_cases hlt : c < j2.toNat
                              · exact hXdone2 c hc1 hlt
                              · exact eq_of_lt_succ_not_lt hc2 hlt ▸ hdn.1)
                  (fun _ _ => by
                    clear hTryInv hEnc hdn hQ hJif hFail
                    sym => fsteps)
    · fcall hSqrtHi; rename_i unormChk hUnormChk
      fsteps_nogrp
      · ftactic =>
          clear hm2P Fpx
          obtain ⟨Fp, hmp, hBack⟩ := br2_focus_partialConj hSt2
          sym =>
            fsteps_nogrp
            tactic =>
              have hj2Eq : j2.toNat = g1Bv.toNat := eq_of_le_not_lt hj2Hi (by assumption)
              have hunF : f64IsFinite unormChk = true :=
                (f64IsFinite_iff_expMask _).mpr (by assumption)
              have hunLe : f64ValRat unormChk ≤ f64ValRat gwW :=
                (fcmpLeaf_eq_rat_le hunF (hgwEq ▸ hgwF)).mp (by assumption)
              have hh2F : f64IsFinite h2T = true :=
                (f64IsFinite_iff_expMask _).mpr (by assumption)
              obtain ⟨husqF, _, hunNN, hunSq⟩ := hUnormChk hunF
              exact hQ true _ ab2 _ (hBack h2T _ (by assumption)) fun _ =>
                ⟨hh2F, fun c hc1 hc2 => hXdone2 c (hg0N.symm ▸ hc1) (hj2Eq.symm ▸ hg1N.symm ▸ hc2),
                 tryInv_exit_conj hngNe hKindSgl hg0N hg1N hgwEq (hj2Eq ▸ hTryInv)
                   husqF hh2F hunNN hunSq hunLe⟩
      · ftactic =>
          clear hm2P Fpx
          obtain ⟨Fe, hme, hBack⟩ := br2_focus_errCode hSt2
          sym => fsteps_nogrp; tactic => exact hFail _ _ _ (hBack _ _ (by assumption))
      all_goals tactic => exact hJif out2 ab2 j2 m2 hSt2

public theorem ds_sgl_gen_br2_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {Jscale : Cont [f64]}
    {probPtr g betaPtr thetaPtr outPtr bnorm2 g0Bv g1Bv gwW : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs thetaWs : List (BitVec 64)}
    {out0 : BwenDsOutStruct} {ab0 : DsAuxBufs} {R : Mem 64 → Prop} {mem : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoSpec)
    (hNextDn : Γ.Has "f64_next_dn" f64NextDnSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    (hEncCache : Γ.Has "bwen_ds_enclose_cache" bwenDsEncloseCacheSpec)
    (hCoordConj : Γ.Has "bwen_ds_coord_conj_hi" bwenDsCoordConjHiSpec)
    (hMeta : ValidatedMeta ps pb) (hCtx : DualCtxSound ps.n.toNat thetaWs out0)
    (hngNe : ps.nGroups ≠ 0#64)
    (hKindSgl : (pb.gKindWs.getD g.toNat 0#32).toNat = bwenKindGroupSgl)
    (hColsM : ∀ c : Nat, g0Bv.toNat ≤ c → c < g1Bv.toNat →
      ValidatedColMeta pb c ∧ ColBoxFeas pb c (betaWs.getD c 0#64))
    (hs4L0 : ab0.s4Ws.length = 4) (ha2L0 : ab0.a2Ws.length = 4)
    (hCacheL : out0.pCacheVlo ≠ 0#64 →
      ab0.vloWs.length = ps.p.toNat ∧ ab0.vhiWs.length = ps.p.toNat ∧ ab0.cnWs.length = ps.p.toNat)
    (hg0N : g0Bv.toNat = psGrpStart ps pb g.toNat) (hg1N : g1Bv.toNat = psGrpEnd ps pb g.toNat)
    (hg0Lt1' : g0Bv.toNat < g1Bv.toNat) (hg1LeP' : g1Bv.toNat ≤ ps.p.toNat)
    (hgwF : f64IsFinite (pb.gWws.getD g.toNat 0#64) = true) (hgwEq : gwW =
      pb.gWws.getD g.toNat 0#64)
    (hBnormF : fcmpLeaf .gt .d bnorm2 0#64 = false)
    (hmU0 : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆ array (t := i32) ps.pGroupKind pb.gKindWs ⋆
        array64 ps.pGroupW pb.gWws ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi, out0.tmp_lo, out0.tmp_hi,
          out0.inv_1mc_hi, out0.ct_hi, out0.eta_n, out0.partial_conj_hi, out0.partial_reg_hi,
          out0.pS4, out0.pA2_4, out0.pCacheVlo, out0.pCacheVhi, out0.pCacheCn, out0.pScreenOut,
          out0.screenBase, out0.certified, out0.screenedCount, out0.errCode] ⋆
        DsAuxMem out0 ab0 ⋆ R) mem)
    (hJfinal : ∀ (scale : BitVec 64) (outS : BwenDsOutStruct) (abS : DsAuxBufs) (mS : Mem 64),
      DsOutMetaEq outS out0 → outS.partial_reg_hi = out0.partial_reg_hi →
      abS.s4Ws.length = 4 → abS.a2Ws.length = 4 →
      abS.vloWs.length = ab0.vloWs.length → abS.vhiWs.length = ab0.vhiWs.length →
      abS.cnWs.length = ab0.cnWs.length → abS.scrBs = ab0.scrBs →
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr outS ⋆ DsAuxMem out0 abS ⋆ R) mS →
      (fcmpLeaf .gt .d bnorm2 0#64 = true →
        ∀ (P : UnifiedProb), ValidatedProb ps pb P → ∀ hg : g.toNat < P.effNg,
          ∃ uVec : RVec P.p,
            rangeSum (P.g0 ⟨g.toNat, hg⟩) (P.g1 ⟨g.toNat, hg⟩) (fun c => ratSq (uVec c)) ≤
              ratSq (P.gWeight ⟨g.toNat, hg⟩) ∧
            ∀ c : Fin P.p, P.g0 ⟨g.toNat, hg⟩ ≤ c.val → c.val < P.g1 ⟨g.toNat, hg⟩ →
              ∀ uj : BitVec 64, floatResultRel .d (UnpackedFloat.mul .binary64
                (unpackFloat .d scale) (unpackFloat .d (betaWs.getD c.val 0#64))) uj →
                f64IsFinite uj = true ∧ f64ValRat uj = uVec c) →
      Jscale (scale, ()) mS)
    (hQ : ∀ (ok : Bool) (out' : BwenDsOutStruct) (ab' : DsAuxBufs) (m' : Mem 64),
      DsOutMetaEq out' out0 → out'.partial_reg_hi = out0.partial_reg_hi →
      ab'.s4Ws.length = 4 → ab'.a2Ws.length = 4 →
      ab'.vloWs.length = ab0.vloWs.length → ab'.vhiWs.length = ab0.vhiWs.length →
      ab'.cnWs.length = ab0.cnWs.length → ab'.scrBs = ab0.scrBs →
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr out' ⋆ DsAuxMem out' ab' ⋆ R) m' →
      (ok = true →
        f64IsFinite out'.partial_conj_hi = true ∧
        (∀ c : Nat, psGrpStart ps pb g.toNat ≤ c → c < psGrpEnd ps pb g.toNat →
          ValidatedColX pb ps.n.toNat c) ∧
        ∀ (P : UnifiedProb), ValidatedProb ps pb P → ∀ hg : g.toNat < P.effNg,
          P.BlockConjBound ⟨g.toNat, hg⟩
            (P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)))
            (f64ValRat out'.partial_conj_hi)) →
      Q (ok, ()) m') :
    wp Γ Q X (dsSglGenBr2Sub probPtr thetaPtr outPtr ps.n g0Bv g1Bv gwW
      out0.pS4 out0.pA2_4 (Jscale, ())) mem := by
  dsimp only [dsSglGenBr2Sub]
  let F0 : Mem 64 → Prop := array64 betaPtr betaWs ⋆ R
  have hpM : ps.p.toNat ≤ bwenMaxDim := hMeta.2.2.2.1
  have hthL : thetaWs.length = ps.n.toNat := hCtx.1
  have hlpL := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlnL := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hQ' : ∀ (ok : Bool) (out' : BwenDsOutStruct) (ab' : DsAuxBufs) (m' : Mem 64),
      Br2State probPtr thetaPtr outPtr ps pb thetaWs out0 ab0 F0 out' ab' m' →
      (ok = true → f64IsFinite out'.partial_conj_hi = true ∧
        (∀ c : Nat, psGrpStart ps pb g.toNat ≤ c → c < psGrpEnd ps pb g.toNat →
          ValidatedColX pb ps.n.toNat c) ∧
        ∀ (P : UnifiedProb), ValidatedProb ps pb P → ∀ hg : g.toNat < P.effNg,
          P.BlockConjBound ⟨g.toNat, hg⟩
            (P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)))
            (f64ValRat out'.partial_conj_hi)) →
      Q (ok, ()) m' := fun ok out' ab' m' hSt =>
    hQ ok out' ab' m' hSt.1 hSt.2.1 hSt.2.2.1 hSt.2.2.2.1 hSt.2.2.2.2.1
      hSt.2.2.2.2.2.1 hSt.2.2.2.2.2.2.1 hSt.2.2.2.2.2.2.2.1
      (by rw [dsAuxMem_eq_of_meta ab' hSt.1]; exact fperm% [F0] hSt.2.2.2.2.2.2.2.2)
  have hFail : ∀ out' ab' m',
      Br2State probPtr thetaPtr outPtr ps pb thetaWs out0 ab0 F0 out' ab' m' → Q (false, ()) m' :=
    fun out' ab' m' hSt => hQ' false out' ab' m' hSt (fun h => nomatch h)
  have hSt0 : Br2State probPtr thetaPtr outPtr ps pb thetaWs out0 ab0 F0 out0 ab0 mem := by
    refine ⟨dsOutMetaEq_refl out0, rfl, hs4L0, ha2L0, rfl, rfl, rfl, rfl, ?_⟩
    dsimp only [F0, ProbMem, BwenProbMem, BwenProbStruct.toWords,
      BwenDsOutMem, BwenDsOutStruct.toWords]
    simp only [hngNe, ↓reduceIte]
    exact fperm% hmU0
  clear hmU0
  have hZeroScale : ∀ outZ abZ mZ,
      Br2State probPtr thetaPtr outPtr ps pb thetaWs out0 ab0 F0 outZ abZ mZ →
      Jscale (0#64, ()) mZ := fun outZ abZ mZ hSt =>
    hJfinal 0#64 outZ abZ mZ hSt.1 hSt.2.1 hSt.2.2.1 hSt.2.2.2.1 hSt.2.2.2.2.1
      hSt.2.2.2.2.2.1 hSt.2.2.2.2.2.2.1 hSt.2.2.2.2.2.2.2.1 (fperm% [F0] hSt.2.2.2.2.2.2.2.2)
      fun hb => absurd (hBnormF.symm.trans hb) Bool.false_ne_true
  -- Loop A: compute heuristic `sm_sq` (`j ∈ [g0, g1)`) — only needs memory preservation
  refine wp_loop_inv (ts := [f64, i64])
    (fun (_smSq, j, ()) mL => g0Bv.toNat ≤ j.toNat ∧ j.toNat ≤ g1Bv.toNat ∧
      ∃ outL abL, Br2State probPtr thetaPtr outPtr ps pb thetaWs out0 ab0 F0 outL abL mL)
    (fun (_, j, ()) _ => g1Bv.toNat - j.toNat)
    (fun Ja hJa => by
      sym => fsteps_nogrp; tactic =>
        exact ⟨Nat.le_refl _, Nat.le_of_lt hg0Lt1', out0, ab0, hSt0⟩)
    (fun Ja (smSq, j, ()) mL hinvA ihA => ?_)
  clear hSt0
  rcases hinvA with ⟨hjLo, hjHi, outL, abL, hStL⟩
  obtain ⟨Fpx, hmLP⟩ := br2_focus_pX hStL
  sym =>
    fsteps_nogrp
    · -- Body Loop A: `iv_dot_and_norm_f64` + `bwen_ds_enclose_cache` + `sm_sq`
      ftactic =>
        clear hmLP Fpx
        have hjLt : j.toNat < g1Bv.toNat := by assumption
        have hjP : j.toNat < ps.p.toNat := Nat.lt_of_lt_of_le hjLt hg1LeP'
        refine head_wp_call
          (vs := (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n, out0.pS4, out0.pA2_4, ())) rfl
          (hDotNorm _ mL _ X (br2_dot1_spec hMeta hthL hjP hStL
            fun ok1 s0 a2_0 mD hStD _ ⟨Fc, hmC⟩ => ?_))
        cases ok1
        · clear hmC Fc
          obtain ⟨Fe, hme, hBack⟩ := br2_focus_errCode hStD
          sym => fsteps_nogrp; tactic => exact hFail _ _ _ (hBack _ _ (by assumption))
        sym =>
          fsteps_nogrp
          ftactic =>
            clear hmC Fc
            refine head_wp_call (vs := (s0, a2_0, j, outPtr, ())) rfl
              (hEncCache _ mD _ X (br2_enclose_spec hCacheL hjP hStD
                fun okE out3 ab3 m3 hSt3 _ => ?_))
            cases okE
            · sym => fsteps_nogrp; tactic => exact hFail out3 ab3 m3 hSt3
            obtain ⟨Fv, hm3V⟩ := br2_load_view hSt3
            have hj1 := bv64_add1_of_lt_max hjLt (Nat.le_trans hg1LeP' hpM)
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join_same_uncond
                  (fun _ _ => by
                    clear hm3V Fv
                    sym =>
                      fcall hMulHi; rename_i _ _
                      fsteps_nogrp
                      fcall hAddHi; rename_i _ _
                      fsteps_nogrp
                      · tactic => exact dec_sub_bv hj1 hjLt
                      · tactic => exact ⟨le_inc_bv hj1 hjLo, inc_le_bv hj1 hjLt, out3, ab3, hSt3⟩)
                  (fun _ _ => by
                    clear hQ' hZeroScale hFail
                    sym => fsteps)
    · -- Exit Loop A: `sm_norm = f64_sqrt_hi(sm_sq)` -> optional trial Loop B
      fcall hSqrtHi; rename_i smNorm _
      ftactic =>
        clear hmLP Fpx
        refine wp_join_group (ts := [f64, i64])
          (fun (scZ, _, ()) mZ => scZ = 0#64 ∧
            ∃ outZ abZ, Br2State probPtr thetaPtr outPtr ps pb thetaWs out0 ab0 F0 outZ abZ mZ)
          (fun _ (scZ, _, ()) mZ ⟨hZ0, outZ, abZ, hStZ⟩ => by
            subst hZ0; exact hZeroScale outZ abZ mZ hStZ)
          (fun Jif hJif => by
            sym =>
              fsteps_nogrp
              all_goals ftactic =>
                first
                | exact ⟨rfl, outL, abL, hStL⟩
                | refine wp_join_same_uncond (ts := [f64])
                    (fun _ (scTry, ()) => by
                      fsplit_wp (ds_sgl_gen_br2_loopb_wp hAddHi hSubLo hSubHi hMulHi
                        hSqrtHi hDotNorm hEncCache hCoordConj hMeta hCtx hngNe hKindSgl
                        (fun c hc1 hc2 => (hColsM c hc1 hc2).1)
                        hCacheL hg0N hg1N hg0Lt1' hg1LeP' hgwF hgwEq hStL
                        (fun outZ abZ jZ mZ hStZ => hJif (0#64, jZ, ()) mZ ⟨rfl, outZ, abZ, hStZ⟩)
                        hQ'))
                    (fun _ _ => by
                      sym =>
                        fsteps_nogrp
                        fcall hDivLo; rename_i _ _
                        fsteps_nogrp
                        fcall hNextDn; rename_i _ _
                        fsteps_nogrp))

end LeanQbe.T.Examples.NumOpt.Proofs.DualShard.SglGenBr2
