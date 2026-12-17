/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Helpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.SglGenBr2
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.SliceAndElitist
import LeanQbe.T.Examples.NumOpt.Interval.Float64ModelBridge3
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
# `NumOpt.Proofs.DualShard.SglGen`: General Group-SGL Evaluator WP Proof

Verifies `bwen_ds_sgl_gen_eval` (`bwen_dual_shard.h`) under `std3`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk false
set_option framecalc.normIdx false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualShard.SglGen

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

/-! ## 1. Pure Arithmetic, Rat, Float & Single-Cell Framing Helpers -/

private theorem dim_lt58 {n : Nat} (h : n ≤ bwenMaxDim) : n < 2 ^ 58 :=
  Nat.lt_of_le_of_lt h (by decide)

private theorem bv64_pos_of_ne0 {x : BitVec 64} (h : x ≠ 0#64) : 0 < x.toNat :=
  Nat.pos_of_ne_zero fun h0 => h (BitVec.eq_of_toNat_eq h0)

private theorem bv64_add_toNat_dim {a b : BitVec 64} {m : Nat}
    (h : a.toNat + b.toNat ≤ m) (hm : m ≤ bwenMaxDim) : (a + b).toNat = a.toNat + b.toNat :=
  bv64_add_toNat a b (Nat.lt_of_le_of_lt (Nat.le_trans h hm) (by decide))

private theorem bv64_add1_dim {x : BitVec 64} {m : Nat}
    (h : x.toNat < m) (hm : m ≤ bwenMaxDim) : (x + 1).toNat = x.toNat + 1 :=
  bv64_add1_toNat x (Nat.lt_of_le_of_lt (Nat.le_trans h hm) (by decide))

private theorem bv64_add4_dim {x : BitVec 64} {m : Nat}
    (h : x.toNat < m) (hm : m ≤ bwenMaxDim) : (x + 4).toNat = x.toNat + 4 :=
  bv64_add_toNat x 4
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.lt_of_lt_of_le h hm) 4) (by decide))

private theorem bv32_add1_lt6 {x : BitVec 32} (h : x.toNat < 6) : (x + 1).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_right h 1) (by decide))

private theorem dec_sub_add1 {x : BitVec 64} {m : Nat}
    (h : x.toNat < m) (h1 : (x + 1).toNat = x.toNat + 1) : m - (x + 1).toNat < m - x.toNat :=
  h1 ▸ Nat.sub_lt_sub_left h (Nat.lt_succ_self _)

private theorem eq_of_le_not_lt {a b : Nat} (h1 : a ≤ b) (h2 : ¬(a < b)) : a = b :=
  Nat.le_antisymm h1 (Nat.le_of_not_lt h2)

private theorem lt_of_lt_succ_ne {a b : Nat} (h1 : a < b + 1) (h2 : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h1) h2

private theorem sub_add_cnt_lt {j g1 : Nat} {cnt : BitVec 64}
    (hj : j < g1) (hc : cnt = 4#64 ∨ cnt = 1#64) : g1 - (j + cnt.toNat) < g1 - j :=
  Nat.sub_lt_sub_left hj (Nat.lt_add_of_pos_right (by rcases hc with rfl | rfl <;> decide))

private theorem slice_take_drop_len {α : Type} {xs : List α} {j k n p : Nat}
    (hxL : xs.length = n * p) (hjk : j + k ≤ p) :
    ((xs.drop (j * n)).take (k * n)).length = k * n := by
  rw [List.length_take_of_le]
  rw [List.length_drop, hxL, Nat.mul_comm n p]
  have h1 := Nat.mul_le_mul_right n hjk
  rw [Nat.add_mul] at h1
  exact Nat.le_sub_of_add_le' h1

private theorem zext32_getElem_toNat {xs : List (BitVec 32)} {i : Nat} (hi : i < xs.length) :
    (BitVec.zeroExtend 64 (xs[i]'hi)).toNat = (xs.getD i 0#32).toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)),
    getElem_eq_getD _ 0#32 hi rfl]

private theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)

private theorem rat_sub_le_sub_right {a b c : Rat} (h : a ≤ b) : a - c ≤ b - c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact Rat.add_le_add_right.mpr h

private theorem rangeSum_ratSq_zero {p a b : Nat} :
    rangeSum (p := p) a b (fun _ => ratSq 0) = 0 := by
  dsimp only [rangeSum, ratSq]
  rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by split; exact Rat.zero_mul 0; rfl),
    finSum_zero]

private theorem finSum_eq_of_dim {m1 m2 : Nat} (hm : m1 = m2)
    (f1 : Fin m1 → Rat) (f2 : Fin m2 → Rat)
    (hall : ∀ k (h1 : k < m1) (h2 : k < m2), f1 ⟨k, h1⟩ = f2 ⟨k, h2⟩) :
    finSum f1 = finSum f2 := by
  subst hm; exact finSum_congr fun i => hall i.val i.isLt i.isLt

private theorem floatResultRel_unique_of_finite {res : UnpackedFloat}
    {a b : BitVec 64} (ha : floatResultRel .d res a) (hb : floatResultRel .d res b)
    (hbF : f64IsFinite b = true) : a = b := by
  obtain ⟨hnotNan, hbEq⟩ := floatResultRel_eq_pack_of_finite hb hbF
  exact (floatResultRel_eq_pack_of_res_not_nan ha hnotNan).trans hbEq.symm

private theorem floatResultRel_mul_zero_left {b r : BitVec 64}
    (hb : f64IsFinite b = true)
    (hrel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d 0#64) (unpackFloat .d b)) r) :
    f64IsFinite r = true ∧ f64ValRat r = 0 := by
  have hbf : (unpackFloat .d b).isFinite = true := (f64IsFinite_iff_isFinite b).symm.trans hb
  have hz : unpackFloat .d 0#64 = .zero .positive := rfl
  rw [hz] at hrel
  cases hu : unpackFloat .d b with
  | notANumber => rw [hu] at hbf; cases hbf
  | infinity s => rw [hu] at hbf; cases hbf
  | zero s =>
    rw [hu, show UnpackedFloat.mul .binary64 (.zero .positive) (.zero s) =
      .zero (.positive * s) from rfl] at hrel
    have hr := floatResultRel_eq_pack_of_res_not_nan hrel (by cases s <;> decide)
    rw [hr]; exact ⟨(pack_zero_props _).1, (pack_zero_props _).2.1⟩
  | finite s m e hm =>
    rw [hu, show UnpackedFloat.mul .binary64 (.zero .positive) (.finite s m e hm) =
      .zero (.positive * s) from rfl] at hrel
    have hr := floatResultRel_eq_pack_of_res_not_nan hrel (by cases s <;> decide)
    rw [hr]; exact ⟨(pack_zero_props _).1, (pack_zero_props _).2.1⟩

private def SglState (probPtr betaPtr thetaPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (betaWs thetaWs : List (BitVec 64))
    (out0 : BwenDsOutStruct) (ab0 : DsAuxBufs) (R : Mem 64 → Prop)
    (out : BwenDsOutStruct) (ab : DsAuxBufs) (m : Mem 64) : Prop :=
  DsOutMetaEq out out0 ∧ out.partial_reg_hi = out0.partial_reg_hi ∧
  ab.s4Ws.length = 4 ∧ ab.a2Ws.length = 4 ∧
  ab.vloWs.length = ab0.vloWs.length ∧ ab.vhiWs.length = ab0.vhiWs.length ∧
  ab.cnWs.length = ab0.cnWs.length ∧ ab.scrBs = ab0.scrBs ∧
  (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
    BwenDsOutMem outPtr out ⋆ DsAuxMem out0 ab ⋆ R) m

private def SglScaleOk (ps : BwenProbStruct) (pb : ProbBufs) (g bnorm2 scale : BitVec 64)
    (betaWs : List (BitVec 64)) : Prop :=
  fcmpLeaf .gt .d bnorm2 0#64 = true →
  ∀ (P : UnifiedProb), ValidatedProb ps pb P → ∀ hg : g.toNat < P.effNg,
    ∃ uVec : RVec P.p,
      rangeSum (P.g0 ⟨g.toNat, hg⟩) (P.g1 ⟨g.toNat, hg⟩) (fun c => ratSq (uVec c)) ≤
        ratSq (P.gWeight ⟨g.toNat, hg⟩) ∧
      ∀ c : Fin P.p, P.g0 ⟨g.toNat, hg⟩ ≤ c.val → c.val < P.g1 ⟨g.toNat, hg⟩ →
        ∀ uj : BitVec 64, floatResultRel .d (UnpackedFloat.mul .binary64
          (unpackFloat .d scale) (unpackFloat .d (betaWs.getD c.val 0#64))) uj →
          f64IsFinite uj = true ∧ f64ValRat uj = uVec c

private def SglH2Inv (ps : BwenProbStruct) (pb : ProbBufs) (g bnorm2 scale h2Hi : BitVec 64)
    (g0 hi : Nat) (betaWs thetaWs : List (BitVec 64)) : Prop :=
  f64IsFinite h2Hi = true →
  ∀ (P : UnifiedProb), ValidatedProb ps pb P → ∀ hg : g.toNat < P.effNg,
    ∀ uVec : RVec P.p,
      (fcmpLeaf .gt .d bnorm2 0#64 = true →
        ∀ c : Fin P.p, P.g0 ⟨g.toNat, hg⟩ ≤ c.val → c.val < P.g1 ⟨g.toNat, hg⟩ →
          ∀ uj : BitVec 64, floatResultRel .d (UnpackedFloat.mul .binary64
            (unpackFloat .d scale) (unpackFloat .d (betaWs.getD c.val 0#64))) uj →
            f64IsFinite uj = true ∧ f64ValRat uj = uVec c) →
      (fcmpLeaf .gt .d bnorm2 0#64 ≠ true → ∀ c : Fin P.p, uVec c = 0) →
      ∃ cVec : RVec P.p,
        rangeSum g0 hi cVec ≤ f64ValRat h2Hi ∧
        ∀ c : Fin P.p, g0 ≤ c.val → c.val < hi →
          ∀ z : Rat, loSat (P.lo c) z → hiSat (P.hi c) z →
            (P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) c - uVec c) * z ≤
              P.penCoord c z + cVec c

section SglHelpers

variable {probPtr betaPtr thetaPtr outPtr : BitVec 64}
variable {ps : BwenProbStruct} {pb : ProbBufs} {betaWs thetaWs : List (BitVec 64)}
variable {out0 out : BwenDsOutStruct} {ab0 ab : DsAuxBufs} {R : Mem 64 → Prop} {m : Mem 64}

private theorem sgl_focus_pX
    (h : SglState probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 ab0 R out ab m) :
    ∃ F : Mem 64 → Prop, (cell64 (probPtr + 24#64) ps.pX ⋆ F) m := by
  have hm := h.2.2.2.2.2.2.2.2
  dsimp only [ProbMem, BwenProbMem] at hm
  rw [array64_cell_out probPtr ps.toWords 3 (show 3 < 13 from by decide)] at hm
  exact ⟨_, fperm% hm⟩

private theorem sgl_focus_errCode
    (h : SglState probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 ab0 R out ab m) :
    ∃ F : Mem 64 → Prop, (cell64 (outPtr + 160#64) out.errCode ⋆ F) m ∧
      ∀ v m', (cell64 (outPtr + 160#64) v ⋆ F) m' →
        SglState probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 ab0 R
          { out with errCode := v } ab m' := by
  rcases h with ⟨hme, hreg, hs4, ha2, hv1, hv2, hcn, hscr, hm⟩
  dsimp only [BwenDsOutMem] at hm
  rw [array64_cell_out outPtr out.toWords 20 (show 20 < 21 from by decide)] at hm
  refine ⟨_, fperm% hm, fun v m' hm' => ⟨hme, hreg, hs4, ha2, hv1, hv2, hcn, hscr, ?_⟩⟩
  have hset : out.toWords.set 20 v = ({ out with errCode := v } : BwenDsOutStruct).toWords := rfl
  dsimp only [BwenDsOutMem]
  rw [← hset, ← array64_cell_in outPtr out.toWords 20 v (show 20 < 21 from by decide)]
  exact fperm% hm'

private theorem sgl_focus_partialConj
    (h : SglState probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 ab0 R out ab m) :
    ∃ F : Mem 64 → Prop, (cell64 (outPtr + 72#64) out.partial_conj_hi ⋆ F) m ∧
      ∀ v m', (cell64 (outPtr + 72#64) v ⋆ F) m' →
        SglState probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 ab0 R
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

private theorem sgl_focus_tmp_beta
    (h : SglState probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 ab0 R out ab m) :
    ∃ F : Mem 64 → Prop,
      (array64 betaPtr betaWs ⋆ cell64 (outPtr + 32#64) out.tmp_lo ⋆
       cell64 (outPtr + 40#64) out.tmp_hi ⋆ F) m := by
  have hm := h.2.2.2.2.2.2.2.2
  rw [bwenDsOutMem_split_tmp outPtr out] at hm
  exact ⟨_, fperm% hm⟩

private theorem sgl_focus_s4a2
    (h : SglState probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 ab0 R out ab m) :
    ∃ F : Mem 64 → Prop, (array64 out0.pS4 ab.s4Ws ⋆ array64 out0.pA2_4 ab.a2Ws ⋆ F) m := by
  have hm := h.2.2.2.2.2.2.2.2
  dsimp only [DsAuxMem] at hm; exact ⟨_, fperm% hm⟩

private theorem sgl_focus_s4a2_ptrs
    (h : SglState probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 ab0 R out0 ab0 m) :
    ∃ F : Mem 64 → Prop,
      (cell64 (outPtr + 88#64) out0.pS4 ⋆ cell64 (outPtr + 96#64) out0.pA2_4 ⋆ F) m := by
  have hm := h.2.2.2.2.2.2.2.2
  dsimp only [BwenDsOutMem] at hm
  rw [array64_cell_out outPtr out0.toWords 11 (show 11 < 21 from by decide),
      array64_split_head (p := outPtr + 96#64) (xs := out0.toWords.drop 12)
        (show 1 ≤ 9 from by decide)] at hm
  exact ⟨_, fperm% hm⟩

private theorem sgl_focus_entry (hngNe : ps.nGroups ≠ 0#64)
    (h : SglState probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 ab0 R out0 ab0 m) :
    ∃ F : Mem 64 → Prop,
      (cell64 probPtr ps.n ⋆ cell64 (probPtr + 16#64) ps.nGroups ⋆
       cell64 (probPtr + 80#64) ps.pGroupPtr ⋆ cell64 (probPtr + 96#64) ps.pGroupW ⋆
       array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆ array64 ps.pGroupW pb.gWws ⋆ F) m := by
  have hm := h.2.2.2.2.2.2.2.2
  dsimp only [ProbMem, BwenProbMem] at hm
  simp only [hngNe, ↓reduceIte] at hm
  rw [array64_cell_out probPtr ps.toWords 12 (show 12 < 13 from by decide),
      array64_cell_out probPtr (ps.toWords.take 12) 10 (show 10 < 12 from by decide),
      array64_cell_out probPtr ((ps.toWords.take 12).take 10) 2 (show 2 < 10 from by decide),
      array64_split_head (p := probPtr) (xs := ((ps.toWords.take 12).take 10).take 2)
        (show 1 ≤ 2 from by decide)] at hm
  exact ⟨_, fperm% hm⟩

private theorem sgl_unpack_mem (hngNe : ps.nGroups ≠ 0#64)
    (hm : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
      BwenDsOutMem outPtr out0 ⋆ DsAuxMem out0 ab0 ⋆ R) m) :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho,
        ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆ array (t := i32) ps.pGroupKind pb.gKindWs ⋆
      array64 ps.pGroupW pb.gWws ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
      array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi, out0.tmp_lo, out0.tmp_hi,
        out0.inv_1mc_hi, out0.ct_hi, out0.eta_n, out0.partial_conj_hi, out0.partial_reg_hi,
        out0.pS4, out0.pA2_4, out0.pCacheVlo, out0.pCacheVhi, out0.pCacheCn, out0.pScreenOut,
        out0.screenBase, out0.certified, out0.screenedCount, out0.errCode] ⋆
      DsAuxMem out0 ab0 ⋆ R) m := by
  dsimp only [ProbMem, BwenProbMem, BwenProbStruct.toWords,
    BwenDsOutMem, BwenDsOutStruct.toWords] at hm
  simp only [hngNe, ↓reduceIte] at hm; exact fperm% hm

private theorem sgl_enclose_spec {Q' : Post [.bool]} {X : XPost} {s a2 jj : BitVec 64}
    (hCacheL : out0.pCacheVlo ≠ 0#64 →
      ab0.vloWs.length = ps.p.toNat ∧ ab0.vhiWs.length = ps.p.toNat ∧ ab0.cnWs.length = ps.p.toNat)
    (hjjLt : jj.toNat < ps.p.toNat)
    (hSt : SglState probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 ab0 R out ab m)
    (hk : ∀ (okE : Bool) (out3 : BwenDsOutStruct) (vlo' vhi' cn' : List (BitVec 64)) (m3 : Mem 64),
      let ab3 : DsAuxBufs := { ab with vloWs := vlo', vhiWs := vhi', cnWs := cn' }
      SglState probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 ab0 R out3 ab3 m3 →
      (okE = true →
        f64IsFinite out3.tmp_lo = true ∧ f64IsFinite out3.tmp_hi = true ∧
        (0 ≤ f64ValRat out.inv_1mc_hi → 0 ≤ f64ValRat out.ct_hi →
          ∃ errHi ca : BitVec 64,
            f64IsFinite errHi = true ∧ f64IsFinite ca = true ∧ 0 ≤ f64ValRat ca ∧
            f64ValRat out.inv_1mc_hi * (f64ValRat a2 + f64ValRat out.eta_n) ≤
              ratSq (f64ValRat ca) ∧
            f64ValRat out.ct_hi * f64ValRat ca + f64ValRat out.eta_n ≤ f64ValRat errHi ∧
            f64ValRat out3.tmp_lo ≤ f64ValRat s - f64ValRat errHi ∧
            f64ValRat s + f64ValRat errHi ≤ f64ValRat out3.tmp_hi)) →
      Q' (okE, ()) m3) :
    bwenDsEncloseCacheSpec (s, a2, jj, outPtr, ()) m Q' X := by
  rcases hSt with ⟨hme, hreg, hs4, ha2, hv1, hv2, hcn, hscr, hm⟩
  let Frest : Mem 64 → Prop :=
    ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
    array64 out0.pS4 ab.s4Ws ⋆ array64 out0.pA2_4 ab.a2Ws ⋆
    (if out0.pScreenOut = 0#64 then emp else array (t := i8) out0.pScreenOut ab.scrBs) ⋆ R
  have hmEnc : (BwenDsOutMem outPtr out ⋆
      (if out.pCacheVlo = 0#64 then emp
       else array64 out.pCacheVlo ab.vloWs ⋆ array64 out.pCacheVhi ab.vhiWs ⋆
            array64 out.pCacheCn ab.cnWs) ⋆ Frest) m := by
    dsimp only [DsAuxMem] at hm
    rw [← hme.2.2.2.2.2.1, ← hme.2.2.2.2.2.2.1, ← hme.2.2.2.2.2.2.2.1] at hm
    exact fperm% [Frest] hm
  refine ⟨out, ab.vloWs, ab.vhiWs, ab.cnWs, Frest, hmEnc,
    fun hne => by
      obtain ⟨h1, h2, h3⟩ := hCacheL (fun h0 => hne (hme.2.2.2.2.2.1.trans h0))
      rw [hv1, hv2, hcn, h1, h2, h3]; exact ⟨hjjLt, rfl, rfl⟩,
    fun okE out3 vlo' vhi' cn' m3 hme3 hreg3' hv1' hv2' hcn' hm3 hokE =>
      hk okE out3 vlo' vhi' cn' m3
        ⟨dsOutMetaEq_trans hme3 hme, hreg3'.trans hreg, hs4, ha2,
         hv1'.trans hv1, hv2'.trans hv2, hcn'.trans hcn, hscr, by
          dsimp only [DsAuxMem]
          rw [hme.2.2.2.2.2.1, hme.2.2.2.2.2.2.1, hme.2.2.2.2.2.2.2.1] at hm3
          exact fperm% [Frest] hm3⟩ hokE⟩

private theorem sgl_coordConj_spec {Q' : Post [f64]} {X : XPost} {jj wLo wHi : BitVec 64}
    (hMeta : ValidatedMeta ps pb) (hjjLt : jj.toNat < ps.p.toNat)
    (hcm : ValidatedColMeta pb jj.toNat)
    (hSt : SglState probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 ab0 R out ab m)
    (hk : ∀ cj : BitVec 64,
      (f64IsFinite cj = true → f64IsFinite wLo = true ∧ f64IsFinite wHi = true ∧
        ∀ (P : UnifiedProb), ValidatedProb ps pb P → ∀ (hj : jj.toNat < P.p) (v z : Rat),
          f64ValRat wLo ≤ v → v ≤ f64ValRat wHi →
          loSat (P.lo ⟨jj.toNat, hj⟩) z → hiSat (P.hi ⟨jj.toNat, hj⟩) z →
          v * z ≤ P.penCoord ⟨jj.toNat, hj⟩ z + f64ValRat cj) →
      Q' (cj, ()) m) :
    bwenDsCoordConjHiSpec (probPtr, jj, wLo, wHi, ()) m Q' X :=
  ⟨ps, pb, array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
     BwenDsOutMem outPtr out ⋆ DsAuxMem out0 ab ⋆ R,
   fperm% hSt.2.2.2.2.2.2.2.2, hMeta, hjjLt, hcm, hk⟩

private theorem sgl_dot4_spec {Q' : Post [.bool]} {X : XPost} {j : BitVec 64}
    (hMeta : ValidatedMeta ps pb) (hthL : thetaWs.length = ps.n.toNat)
    (hj4 : j.toNat + 4 ≤ ps.p.toNat)
    (hSt : SglState probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 ab0 R out ab m)
    (hk : ∀ (ok4 : Bool) (s4' a2' : List (BitVec 64)) (mD : Mem 64),
      let abD : DsAuxBufs := { ab with s4Ws := s4', a2Ws := a2' }
      s4'.length = 4 → a2'.length = 4 →
      SglState probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 ab0 R out abD mD →
      (ok4 = true → ∀ t : Nat, t < 4 →
        DsColDotNormOk pb ps.n.toNat thetaWs (j.toNat + t) (s4'.getD t 0#64) (a2'.getD t 0#64)) →
      Q' (ok4, ()) mD) :
    ivDot4AndNormF64Spec
      (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n, out0.pS4, out0.pA2_4, ()) m Q' X := by
  rcases hSt with ⟨hme, hreg, hs4, ha2, hv1, hv2, hcn, hscr, hm⟩
  let Ftail : Mem 64 → Prop :=
    array64 betaPtr betaWs ⋆ BwenDsOutMem outPtr out ⋆
    (if out0.pCacheVlo = 0#64 then emp
     else array64 out0.pCacheVlo ab.vloWs ⋆ array64 out0.pCacheVhi ab.vhiWs ⋆
          array64 out0.pCacheCn ab.cnWs) ⋆
    (if out0.pScreenOut = 0#64 then emp else array (t := i8) out0.pScreenOut ab.scrBs) ⋆ R
  let Frest : Mem 64 → Prop := ProbMem probPtr ps pb ⋆ (array64 thetaPtr thetaWs ⋆ Ftail)
  have hm4 : (array64 out0.pS4 ab.s4Ws ⋆ array64 out0.pA2_4 ab.a2Ws ⋆ Frest) m := by
    dsimp only [DsAuxMem] at hm; exact fperm% [Frest, Ftail] hm
  refine ⟨(pb.xWs.drop (j.toNat * ps.n.toNat)).take (4 * ps.n.toNat),
    thetaWs, ab.s4Ws, ab.a2Ws, Frest, hm4,
    fun mR hmR =>
      ⟨probMem_col4_slice hmR hMeta hj4, ⟨ProbMem probPtr ps pb ⋆ Ftail, fperm% [Frest] hmR⟩⟩,
    slice_take_drop_len hMeta.2.2.2.2.2.2.2.2.2.2.2.2.1 hj4,
    hthL, hs4, ha2, dim_lt58 hMeta.2.1, fun ok4 s4' a2' mD hs4' ha2' hmD' hok4 =>
      hk ok4 s4' a2' mD hs4' ha2'
        ⟨hme, hreg, hs4', ha2', hv1, hv2, hcn, hscr,
         by dsimp only [DsAuxMem]; exact fperm% [Frest, Ftail] hmD'⟩
        (fun h t ht => dsColDotNormOk_of_dot4 (hok4 h).2 t ht)⟩

private theorem sgl_dot1_spec {Q' : Post [.bool]} {X : XPost} {j : BitVec 64}
    (hMeta : ValidatedMeta ps pb) (hthL : thetaWs.length = ps.n.toNat)
    (hjLt : j.toNat < ps.p.toNat)
    (hSt : SglState probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 ab0 R out ab m)
    (hk : ∀ (ok1 : Bool) (s0 a2_0 : BitVec 64) (mD : Mem 64),
      let abD : DsAuxBufs := { ab with s4Ws := ab.s4Ws.set 0 s0, a2Ws := ab.a2Ws.set 0 a2_0 }
      SglState probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 ab0 R out abD mD →
      (ok1 = true → ∀ t : Nat, t < 1 →
        DsColDotNormOk pb ps.n.toNat thetaWs (j.toNat + t)
          (abD.s4Ws.getD t 0#64) (abD.a2Ws.getD t 0#64)) →
      Q' (ok1, ()) mD) :
    ivDotAndNormF64Spec
      (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n, out0.pS4, out0.pA2_4, ()) m Q' X := by
  rcases hSt with ⟨hme, hreg, hs4, ha2, hv1, hv2, hcn, hscr, hm⟩
  have hs4Ge1 : 1 ≤ ab.s4Ws.length := hs4.symm ▸ (by decide : 1 ≤ 4)
  have ha2Ge1 : 1 ≤ ab.a2Ws.length := ha2.symm ▸ (by decide : 1 ≤ 4)
  let Ftail : Mem 64 → Prop :=
    array64 betaPtr betaWs ⋆ BwenDsOutMem outPtr out ⋆
    array64 (out0.pS4 + 8#64) (ab.s4Ws.drop 1) ⋆ array64 (out0.pA2_4 + 8#64) (ab.a2Ws.drop 1) ⋆
    (if out0.pCacheVlo = 0#64 then emp
     else array64 out0.pCacheVlo ab.vloWs ⋆ array64 out0.pCacheVhi ab.vhiWs ⋆
          array64 out0.pCacheCn ab.cnWs) ⋆
    (if out0.pScreenOut = 0#64 then emp else array (t := i8) out0.pScreenOut ab.scrBs) ⋆ R
  let Frest : Mem 64 → Prop := ProbMem probPtr ps pb ⋆ (array64 thetaPtr thetaWs ⋆ Ftail)
  have hm1 : (cell64 out0.pS4 (ab.s4Ws.getD 0 0#64) ⋆
      cell64 out0.pA2_4 (ab.a2Ws.getD 0 0#64) ⋆ Frest) m := by
    dsimp only [DsAuxMem] at hm
    rw [array64_split_head hs4Ge1, array64_split_head ha2Ge1] at hm
    exact fperm% [Frest, Ftail] hm
  refine ⟨(pb.xWs.drop (j.toNat * ps.n.toNat)).take ps.n.toNat,
    thetaWs, ab.s4Ws.getD 0 0#64, ab.a2Ws.getD 0 0#64, Frest, hm1,
    fun mR hmR =>
      ⟨probMem_col1_slice_meta hmR hMeta hjLt, ⟨ProbMem probPtr ps pb ⋆ Ftail, fperm% [Frest] hmR⟩⟩,
    by simpa only [Nat.one_mul] using
      slice_take_drop_len (k := 1) hMeta.2.2.2.2.2.2.2.2.2.2.2.2.1 hjLt,
    hthL, dim_lt58 hMeta.2.1, fun ok1 s0 a2_0 mD hmD' hok1 =>
      hk ok1 s0 a2_0 mD
        ⟨hme, hreg, by rw [List.length_set, hs4], by rw [List.length_set, ha2],
         hv1, hv2, hcn, hscr, by
          dsimp only [DsAuxMem]
          rw [← array64_join_head hs4Ge1, ← array64_join_head ha2Ge1]
          exact fperm% [Frest, Ftail] hmD'⟩
        (fun h t ht => by
          have ht0 : t = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp ht)
          subst ht0; rw [list_getD_set_eq hs4Ge1, list_getD_set_eq ha2Ge1]
          exact dsColDotNormOk_of_dot1 (hok1 h))⟩

end SglHelpers

/-! ## 2. `bwen_ds_sgl_gen_eval_wp` -/

private c0_subexpr! dsSglGenMainSub from bwen_ds_sgl_gen_eval_body at
  [to_group, body 0, to_group, body 0, to_group, body 0]

private c0_subexpr! dsSglGenFinalSub from dsSglGenMainSub at
  [to_group, body 0]

private c0_subexpr! dsSglGenFinalKLoopSub from dsSglGenFinalSub at
  [to_group, body 0, to_jnz, jnzT, to_group, body 0, to_group, body 0]

private c0_subexpr! dsSglGenBr1Sub from dsSglGenMainSub at
  [to_group, entry, to_jnz, jnzT, to_group]

private theorem ds_sgl_gen_final_kloop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {Jl : Cont [f64, i64]}
    {probPtr g betaPtr thetaPtr outPtr bnorm2 g0Bv g1Bv scale h2Hi j cnt : BitVec 64}
    {useBetaDir : Bool}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs thetaWs : List (BitVec 64)}
    {out0 outL : BwenDsOutStruct} {ab0 abD : DsAuxBufs} {R : Mem 64 → Prop} {mD : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hEncCache : Γ.Has "bwen_ds_enclose_cache" bwenDsEncloseCacheSpec)
    (hCoordConj : Γ.Has "bwen_ds_coord_conj_hi" bwenDsCoordConjHiSpec)
    (hMeta : ValidatedMeta ps pb) (hCtx : DualCtxSound ps.n.toNat thetaWs out0)
    (hbetaL : betaWs.length = ps.p.toNat)
    (hColsM : ∀ c : Nat, g0Bv.toNat ≤ c → c < g1Bv.toNat →
      ValidatedColMeta pb c ∧ ColBoxFeas pb c (betaWs.getD c 0#64))
    (hCacheL : out0.pCacheVlo ≠ 0#64 →
      ab0.vloWs.length = ps.p.toNat ∧ ab0.vhiWs.length = ps.p.toNat ∧ ab0.cnWs.length = ps.p.toNat)
    (hg0N : g0Bv.toNat = psGrpStart ps pb g.toNat) (hg1N : g1Bv.toNat = psGrpEnd ps pb g.toNat)
    (hg1LeP' : g1Bv.toNat ≤ ps.p.toNat)
    (hUseB : useBetaDir = fcmpLeaf .gt .d bnorm2 0#64)
    (hjLo : g0Bv.toNat ≤ j.toNat) (hcntCases : cnt = 4#64 ∨ cnt = 1#64)
    (hcntBound : j.toNat + cnt.toNat ≤ g1Bv.toNat)
    (hDotOk : ∀ t : Nat, t < cnt.toNat →
      DsColDotNormOk pb ps.n.toNat thetaWs (j.toNat + t)
        (abD.s4Ws.getD t 0#64) (abD.a2Ws.getD t 0#64))
    (hH2Inv : SglH2Inv ps pb g bnorm2 scale h2Hi g0Bv.toNat j.toNat betaWs thetaWs)
    (hStD : SglState probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 ab0 R outL abD mD)
    (hFail : ∀ (out' : BwenDsOutStruct) (ab' : DsAuxBufs) (m' : Mem 64),
      SglState probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 ab0 R out' ab' m' →
      Q (false, ()) m')
    (hDone : ∀ (h2K : BitVec 64) (out2 : BwenDsOutStruct) (ab2 : DsAuxBufs) (m2 : Mem 64),
      SglState probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 ab0 R out2 ab2 m2 →
      SglH2Inv ps pb g bnorm2 scale h2K g0Bv.toNat (j.toNat + cnt.toNat) betaWs thetaWs →
      Jl (h2K, j + cnt, ()) m2) :
    wp Γ Q X (dsSglGenFinalKLoopSub probPtr betaPtr outPtr out0.pS4 out0.pA2_4
      useBetaDir scale (Jl, ()) h2Hi j cnt) mD := by
  dsimp only [dsSglGenFinalKLoopSub]
  have hpM : ps.p.toNat ≤ bwenMaxDim := hMeta.2.2.2.1
  have hp58 : ps.p.toNat < 2 ^ 58 := dim_lt58 hpM
  have hcntLe4 : cnt.toNat ≤ 4 := by rcases hcntCases with rfl | rfl <;> decide
  refine wp_loop_inv (ts := [f64, i64])
    (fun (h2K, k, ()) m2 =>
      k.toNat ≤ cnt.toNat ∧
      SglH2Inv ps pb g bnorm2 scale h2K g0Bv.toNat (j.toNat + k.toNat) betaWs thetaWs ∧
      ∃ (out2 : BwenDsOutStruct) (ab2 : DsAuxBufs),
        ab2.s4Ws = abD.s4Ws ∧ ab2.a2Ws = abD.a2Ws ∧
        SglState probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 ab0 R out2 ab2 m2)
    (fun (_, k, ()) _ => cnt.toNat - k.toNat)
    (fun Jk hJk => by
      sym => fsteps_nogrp; tactic =>
        exact ⟨Nat.zero_le _,
          by rw [show ((0 : BitVec 64)).toNat = 0 from rfl, Nat.add_zero]; exact hH2Inv,
          outL, abD, rfl, rfl, hStD⟩)
    (fun Jk (h2K, k, ()) m2 hinvK ihK => ?_)
  clear hStD
  rcases hinvK with ⟨hkLe, hH2K, out2, ab2, hs4Eq, ha2Eq, hSt2⟩
  have hs4L : abD.s4Ws.length = 4 := hs4Eq ▸ hSt2.2.2.1
  have ha2L : abD.a2Ws.length = 4 := ha2Eq ▸ hSt2.2.2.2.1
  obtain ⟨Fs, hm2S⟩ := sgl_focus_s4a2 hSt2
  rw [hs4Eq, ha2Eq] at hm2S
  sym =>
    fsteps_nogrp
    · ftactic =>
        clear hm2S Fs
        have hkLt : k.toNat < cnt.toNat := by assumption
        have hkLt4 : k.toNat < 4 := Nat.lt_of_lt_of_le hkLt hcntLe4
        have hjkLtG1 : j.toNat + k.toNat < g1Bv.toNat :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left hkLt _) hcntBound
        have hjkLtP : j.toNat + k.toNat < ps.p.toNat := Nat.lt_of_lt_of_le hjkLtG1 hg1LeP'
        have hjkGeG0 : g0Bv.toNat ≤ j.toNat + k.toNat := Nat.le_trans hjLo (Nat.le_add_right _ _)
        have hjk : (j + k).toNat = j.toNat + k.toNat :=
          bv64_add_toNat_dim (Nat.le_of_lt hjkLtP) hpM
        have hkS4 : k.toNat < abD.s4Ws.length := hs4L.symm ▸ hkLt4
        have hkA2 : k.toNat < abD.a2Ws.length := ha2L.symm ▸ hkLt4
        have hk1 : (k + 1).toNat = k.toNat + 1 := bv64_add1_dim hkLt4 (by decide)
        have hdn := hDotOk k.toNat hkLt
        have hcm := (hColsM (j.toNat + k.toNat) hjkGeG0 hjkLtG1).1
        have hgs4 : abD.s4Ws[k.toNat]'hkS4 = abD.s4Ws.getD k.toNat 0#64 :=
          getElem_eq_getD _ 0#64 hkS4 rfl
        have hga2 : abD.a2Ws[k.toNat]'hkA2 = abD.a2Ws.getD k.toNat 0#64 :=
          getElem_eq_getD _ 0#64 hkA2 rfl
        refine head_wp_call
          (vs := (abD.s4Ws[k.toNat]'hkS4, abD.a2Ws[k.toNat]'hkA2, j + k, outPtr, ())) rfl
          (hEncCache _ m2 _ X (sgl_enclose_spec hCacheL (hjk.symm ▸ hjkLtP) hSt2
            fun okE out3 vlo' vhi' cn' m3 hSt3 hokE => ?_))
        let ab3 : DsAuxBufs := { ab2 with vloWs := vlo', vhiWs := vhi', cnWs := cn' }
        cases okE
        · sym => fsteps_nogrp; tactic => exact hFail out3 ab3 m3 hSt3
        obtain ⟨_, _, hEncBd⟩ := hokE rfl
        have hCtx2 : DualCtxSound ps.n.toNat thetaWs out2 := by
          have h := hCtx; dsimp only [DualCtxSound] at h ⊢
          rw [hSt2.1.1, hSt2.1.2.1, hSt2.1.2.2.1]; exact h
        obtain ⟨errHi, cnHi, _, hcnF, hcnNN, hcaSq, herrLe, hloLe, hhiGe⟩ :=
          hEncBd hCtx2.2.2.2.1 hCtx2.2.2.2.2.2.1
        rw [hgs4] at hloLe hhiGe
        rw [hga2] at hcaSq
        have hEnc := ds_cs_dot_enclose hCtx2 hcnF hcnNN
          hdn.2.2.2.2.1 hdn.2.2.2.2.2 hcaSq herrLe hloLe hhiGe
        obtain ⟨Fv, hm3V⟩ := sgl_focus_tmp_beta hSt3
        sym =>
          fsteps_nogrp
          fstep
          ftactic =>
            have hJuj : ∀ uj : BitVec 64,
                (∀ (P : UnifiedProb) (hVal : ValidatedProb ps pb P), ∀ hg : g.toNat < P.effNg,
                  ∀ uVec : RVec P.p,
                    (fcmpLeaf .gt .d bnorm2 0#64 = true →
                      ∀ c : Fin P.p, P.g0 ⟨g.toNat, hg⟩ ≤ c.val → c.val < P.g1 ⟨g.toNat, hg⟩ →
                        ∀ uj' : BitVec 64, floatResultRel .d (UnpackedFloat.mul .binary64
                          (unpackFloat .d scale) (unpackFloat .d (betaWs.getD c.val 0#64))) uj' →
                          f64IsFinite uj' = true ∧ f64ValRat uj' = uVec c) →
                    (fcmpLeaf .gt .d bnorm2 0#64 ≠ true → ∀ c : Fin P.p, uVec c = 0) →
                    f64ValRat uj = uVec ⟨j.toNat + k.toNat, hVal.2.1 ▸ hjkLtP⟩) →
                J (uj, ()) m3 := by
              intro uj hujEq
              apply hJ (uj, ()) m3
              sym =>
                fsteps
                fcall hSubLo; rename_i wLo hwLo
                fsteps
                fcall hSubHi; rename_i wHi hwHi
                fsteps
                ftactic =>
                  clear hm3V Fv
                  refine head_wp_call (vs := (probPtr, j + k, wLo, wHi, ())) rfl
                    (hCoordConj _ m3 _ X (sgl_coordConj_spec hMeta (hjk.symm ▸ hjkLtP)
                      (hjk ▸ hcm) hSt3 fun cj hcj => ?_))
                  sym =>
                    fsteps_nogrp
                    · fcall hAddHi; rename_i h2Next hH2Next
                      fsteps_nogrp
                      · tactic => exact dec_sub_add1 hkLt hk1
                      · tactic =>
                          have hcjF : f64IsFinite cj = true :=
                            (f64IsFinite_iff_expMask cj).mpr (by assumption)
                          refine ⟨hk1.symm ▸ hkLt, fun h2NF P hVal hg uVec huDet huZero => ?_,
                            out3, ab3, hs4Eq, ha2Eq, hSt3⟩
                          obtain ⟨hh2KF, _, haddLe⟩ := hH2Next h2NF
                          obtain ⟨cPrev, hsumP, hbdP⟩ := hH2K hh2KF P hVal hg uVec huDet huZero
                          have hPn := hVal.1; have hPp := hVal.2.1
                          have hX := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                          let cNext : RVec P.p := fun c =>
                            if c.val = j.toNat + k.toNat then f64ValRat cj else cPrev c
                          refine ⟨cNext, ?_, fun c hc1 hc2 z hloS hhiS => ?_⟩
                          · rw [hk1, ← Nat.add_assoc]
                            have hst := rangeSum_update (p := P.p) (g0 := g0Bv.toNat)
                              (j := j.toNat + k.toNat) hjkGeG0 (hPp ▸ hjkLtP)
                              cPrev (f64ValRat cj)
                            dsimp only [cNext]; rw [hst]
                            exact Rat.le_trans (Rat.add_le_add_right.mpr hsumP) haddLe
                          · rw [hk1, ← Nat.add_assoc] at hc2
                            dsimp only [cNext]
                            by_cases heq : c.val = j.toNat + k.toNat
                            · simp only [heq, ↓reduceIte]
                              obtain ⟨hwLoF, hwHiF, hcc⟩ := hcj hcjF
                              have hloB := (hwLo hwLoF).2.2
                              have hhiB := (hwHi hwHiF).2.2
                              have hdotEq : dot (fun i : Fin ps.n.toNat =>
                                  f64ValRat (pb.xWs.getD ((j.toNat + k.toNat) * ps.n.toNat +
                                    i.val) 0#64))
                                  (fun i : Fin ps.n.toNat => f64ValRat (thetaWs.getD i.val 0#64)) =
                                  P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) c := by
                                dsimp only [dot, UnifiedProb.xtVec, UnifiedProb.col]
                                refine finSum_eq_of_dim hPn _ _ fun i hi1 hi2 => ?_
                                dsimp only; rw [hPn, ← heq, (hX ⟨i, hi2⟩ c).2]
                              dsimp only at hEnc; rw [hdotEq] at hEnc
                              have hujV := hujEq P hVal hg uVec huDet huZero
                              have hfinU : (⟨j.toNat + k.toNat, hPp ▸ hjkLtP⟩ : Fin P.p) = c :=
                                Fin.ext heq.symm
                              rw [hfinU] at hujV
                              have h1 := hcc P hVal (hjk.symm ▸ hPp ▸ hjkLtP)
                                (P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) c -
                                  uVec c) z
                                (by rw [← hujV]; exact Rat.le_trans hloB
                                      (rat_sub_le_sub_right hEnc.1))
                                (by rw [← hujV]; exact Rat.le_trans
                                      (rat_sub_le_sub_right hEnc.2) hhiB)
                              have hfin : (⟨(j + k).toNat, hjk.symm ▸ hPp ▸ hjkLtP⟩ : Fin P.p) =
                                  c := Fin.ext (hjk.trans heq.symm)
                              rw [hfin] at h1; exact h1 hloS hhiS
                            · simp only [heq, ↓reduceIte]
                              exact hbdP c hc1 (lt_of_lt_succ_ne hc2 heq) z hloS hhiS
                    · ftactic =>
                        obtain ⟨Fe, hme, hBack⟩ := sgl_focus_errCode hSt3
                        sym => fsteps_nogrp; tactic => exact hFail _ _ _ (hBack _ _ (by assumption))
            clear hJ
            sym =>
              fsteps_nogrp
              · tactic =>
                  intro P hVal hg uVec huDet _
                  have hg0Eq := psGrpStart_eq_of_val hVal ⟨g.toNat, hg⟩
                  have hg1Eq := psGrpEnd_eq_of_val hVal ⟨g.toNat, hg⟩
                  have hrel : floatResultRel .d (UnpackedFloat.mul .binary64
                      (unpackFloat .d scale) (unpackFloat .d (betaWs.getD (j.toNat +
                        k.toNat) 0#64))) r := by
                    rw [← getElem_eq_getD betaWs 0#64 (hbetaL.symm ▸ hjkLtP) rfl]; assumption
                  exact (huDet (hUseB.symm.trans (by assumption))
                    ⟨j.toNat + k.toNat, hVal.2.1 ▸ hjkLtP⟩
                    (by dsimp only; rw [← hg0Eq, ← hg0N]; exact hjkGeG0)
                    (by dsimp only; rw [← hg1Eq, ← hg1N]; exact hjkLtG1) r hrel).2
              · tactic =>
                  intro P hVal hg uVec _ huZero
                  have hne : fcmpLeaf .gt .d bnorm2 0#64 ≠ true := by
                    have hf : fcmpLeaf .gt .d bnorm2 0#64 = false :=
                      hUseB.symm.trans (by assumption)
                    rw [hf]; decide
                  change f64ValRat 0#64 = _
                  rw [f64ValRat_zero, huZero hne]
    · tactic =>
        have hkEq : k.toNat = cnt.toNat := eq_of_le_not_lt hkLe (by assumption)
        exact hDone h2K out2 ab2 m2 hSt2 (hkEq ▸ hH2K)

private theorem ds_sgl_gen_final_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr g betaPtr thetaPtr outPtr bnorm2 g0Bv g1Bv scale : BitVec 64}
    {useBetaDir : Bool}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs thetaWs : List (BitVec 64)}
    {out0 outS : BwenDsOutStruct} {ab0 abS : DsAuxBufs} {R : Mem 64 → Prop} {mS : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    (hDot4 : Γ.Has "iv_dot4_and_norm_f64" ivDot4AndNormF64Spec)
    (hEncCache : Γ.Has "bwen_ds_enclose_cache" bwenDsEncloseCacheSpec)
    (hCoordConj : Γ.Has "bwen_ds_coord_conj_hi" bwenDsCoordConjHiSpec)
    (hMeta : ValidatedMeta ps pb) (hCtx : DualCtxSound ps.n.toNat thetaWs out0)
    (hbetaL : betaWs.length = ps.p.toNat) (hngNe : ps.nGroups ≠ 0#64)
    (hKindSgl : (pb.gKindWs.getD g.toNat 0#32).toNat = bwenKindGroupSgl)
    (hColsM : ∀ c : Nat, g0Bv.toNat ≤ c → c < g1Bv.toNat →
      ValidatedColMeta pb c ∧ ColBoxFeas pb c (betaWs.getD c 0#64))
    (hCacheL : out0.pCacheVlo ≠ 0#64 →
      ab0.vloWs.length = ps.p.toNat ∧ ab0.vhiWs.length = ps.p.toNat ∧ ab0.cnWs.length = ps.p.toNat)
    (hg0N : g0Bv.toNat = psGrpStart ps pb g.toNat) (hg1N : g1Bv.toNat = psGrpEnd ps pb g.toNat)
    (hg0Lt1' : g0Bv.toNat < g1Bv.toNat) (hg1LeP' : g1Bv.toNat ≤ ps.p.toNat)
    (hUseB : useBetaDir = fcmpLeaf .gt .d bnorm2 0#64)
    (hStS : SglState probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 ab0 R outS abS mS)
    (hScaleOk : SglScaleOk ps pb g bnorm2 scale betaWs)
    (hQ : ∀ (ok : Bool) (out' : BwenDsOutStruct) (ab' : DsAuxBufs) (m' : Mem 64),
      SglState probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 ab0 R out' ab' m' →
      (ok = true →
        f64IsFinite out'.partial_conj_hi = true ∧
        (∀ c : Nat, psGrpStart ps pb g.toNat ≤ c → c < psGrpEnd ps pb g.toNat →
          ValidatedColX pb ps.n.toNat c) ∧
        ∀ (P : UnifiedProb), ValidatedProb ps pb P → ∀ hg : g.toNat < P.effNg,
          P.BlockConjBound ⟨g.toNat, hg⟩
            (P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)))
            (f64ValRat out'.partial_conj_hi)) →
      Q (ok, ()) m') :
    wp Γ Q X (dsSglGenFinalSub probPtr betaPtr thetaPtr outPtr ps.n g0Bv g1Bv
      out0.pS4 out0.pA2_4 useBetaDir scale) mS := by
  dsimp only [dsSglGenFinalSub]
  have hpM : ps.p.toNat ≤ bwenMaxDim := hMeta.2.2.2.1
  have hthL : thetaWs.length = ps.n.toNat := hCtx.1
  have hFail : ∀ (out' : BwenDsOutStruct) (ab' : DsAuxBufs) (m' : Mem 64),
      SglState probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 ab0 R out' ab' m' →
      Q (false, ()) m' := fun out' ab' m' hSt => hQ false out' ab' m' hSt (fun h => nomatch h)
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [f64, i64])
        (fun (h2Hi, j, ()) mL =>
          g0Bv.toNat ≤ j.toNat ∧ j.toNat ≤ g1Bv.toNat ∧
          (∀ c : Nat, g0Bv.toNat ≤ c → c < j.toNat → ValidatedColX pb ps.n.toNat c) ∧
          SglH2Inv ps pb g bnorm2 scale h2Hi g0Bv.toNat j.toNat betaWs thetaWs ∧
          ∃ (outL : BwenDsOutStruct) (abL : DsAuxBufs),
            SglState probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 ab0 R outL abL mL)
        (fun (_, j, ()) _ => g1Bv.toNat - j.toNat)
        (fun Jl hJl => by
          sym => fsteps_nogrp; tactic =>
            have hz0 : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
            exact ⟨Nat.le_refl _, Nat.le_of_lt hg0Lt1',
              fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1),
              fun _ P _ _ _ _ _ => ⟨fun _ => 0, by rw [rangeSum_empty, hz0]; decide,
                fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩,
              outS, abS, hStS⟩)
        (fun Jl (h2Hi, j, ()) mL hinvL ihL => ?_)
      clear hStS
      rcases hinvL with ⟨hjLo, hjHi, hXdone, hH2Inv, outL, abL, hStL⟩
      obtain ⟨Fpx, hmLP⟩ := sgl_focus_pX hStL
      sym =>
        fsteps_nogrp
        · fstep
          ftactic =>
            have hjLt : j.toNat < g1Bv.toNat := by assumption
            have hJcnt : ∀ cnt : BitVec 64,
                (cnt = 4#64 ∨ cnt = 1#64) ∧ j.toNat + cnt.toNat ≤ g1Bv.toNat → J (cnt, ()) mL := by
              rintro cnt ⟨hcntCases, hcntBound⟩
              apply hJ (cnt, ()) mL
              sym =>
                fsteps_nogrp
                fstep
                ftactic =>
                  have hJafterDot : ∀ (abD : DsAuxBufs) (mD : Mem 64),
                      SglState probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 ab0 R
                        outL abD mD →
                      (∀ t : Nat, t < cnt.toNat →
                        DsColDotNormOk pb ps.n.toNat thetaWs (j.toNat + t)
                          (abD.s4Ws.getD t 0#64) (abD.a2Ws.getD t 0#64)) →
                      J () mD := by
                    intro abD mD hStD hDotOk
                    apply hJ () mD
                    have hDoneK : ∀ (h2K : BitVec 64) (out2 : BwenDsOutStruct) (ab2 : DsAuxBufs)
                        (m2 : Mem 64),
                        SglState probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 ab0 R
                          out2 ab2 m2 →
                        SglH2Inv ps pb g bnorm2 scale h2K g0Bv.toNat (j.toNat + cnt.toNat)
                          betaWs thetaWs →
                        Jl (h2K, j + cnt, ()) m2 := by
                      intro h2K out2 ab2 m2 hSt2 hH22
                      have hjNext : (j + cnt).toNat = j.toNat + cnt.toNat :=
                        bv64_add_toNat_dim (Nat.le_trans hcntBound hg1LeP') hpM
                      have hmeas : g1Bv.toNat - (j + cnt).toNat < g1Bv.toNat - j.toNat :=
                        hjNext ▸ sub_add_cnt_lt hjLt hcntCases
                      refine ihL (h2K, j + cnt, ()) m2 hmeas
                        ⟨hjNext.symm ▸ Nat.le_trans hjLo (Nat.le_add_right _ _),
                         hjNext.symm ▸ hcntBound, fun c hc1 hc2 => ?_,
                         hjNext.symm ▸ hH22, out2, ab2, hSt2⟩
                      rw [hjNext] at hc2
                      by_cases hlt : c < j.toNat
                      · exact hXdone c hc1 hlt
                      · have hge : j.toNat ≤ c := Nat.le_of_not_lt hlt
                        have ht : c - j.toNat < cnt.toNat :=
                          Nat.sub_lt_left_of_lt_add hge (Nat.add_comm j.toNat cnt.toNat ▸ hc2)
                        have hdx := (hDotOk (c - j.toNat) ht).1
                        rwa [Nat.add_sub_of_le hge] at hdx
                    fsplit_wp (ds_sgl_gen_final_kloop_wp hAddHi hSubLo hSubHi hEncCache hCoordConj
                      hMeta hCtx hbetaL hColsM hCacheL hg0N hg1N hg1LeP' hUseB
                      hjLo hcntCases hcntBound hDotOk hH2Inv hStD hFail hDoneK)
                  clear hJ
                  rcases hcntCases with rfl | rfl
                  · sym =>
                      fsteps_nogrp
                      ftactic =>
                        clear hmLP Fpx
                        refine head_wp_call
                          (vs := (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n, out0.pS4, out0.pA2_4,
                            ())) rfl
                          (hDot4 _ mL _ X (sgl_dot4_spec hMeta hthL
                            (Nat.le_trans hcntBound hg1LeP') hStL
                            fun ok4 s4' a2' mD _ _ hStD hok4 => ?_))
                        cases ok4
                        · obtain ⟨Fe, hme, hBack⟩ := sgl_focus_errCode hStD
                          sym => fsteps_nogrp; tactic =>
                            exact hFail _ _ _ (hBack _ _ (by assumption))
                        · sym => fsteps_nogrp; tactic =>
                            exact hJafterDot { abL with s4Ws := s4', a2Ws := a2' } mD hStD
                              (hok4 rfl)
                  · sym =>
                      fsteps_nogrp
                      ftactic =>
                        clear hmLP Fpx
                        refine head_wp_call
                          (vs := (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n, out0.pS4, out0.pA2_4,
                            ())) rfl
                          (hDotNorm _ mL _ X (sgl_dot1_spec hMeta hthL
                            (Nat.lt_of_lt_of_le hjLt hg1LeP') hStL
                            fun ok1 s0 a2_0 mD hStD hok1 => ?_))
                        cases ok1
                        · obtain ⟨Fe, hme, hBack⟩ := sgl_focus_errCode hStD
                          sym => fsteps_nogrp; tactic =>
                            exact hFail _ _ _ (hBack _ _ (by assumption))
                        · sym => fsteps_nogrp; tactic =>
                            exact hJafterDot
                              { abL with s4Ws := abL.s4Ws.set 0 s0, a2Ws := abL.a2Ws.set 0 a2_0 }
                              mD hStD (hok1 rfl)
            clear hJ hmLP Fpx
            sym =>
              fsteps_nogrp
              · tactic =>
                  have hle : (j.toNat + (4 : BitVec 64).toNat) % 2 ^ 64 ≤ g1Bv.toNat := by
                    assumption
                  rw [← BitVec.toNat_add, bv64_add4_dim hjLt (Nat.le_trans hg1LeP' hpM)] at hle
                  exact ⟨Or.inl rfl, hle⟩
              · tactic => exact ⟨Or.inr rfl, hjLt⟩
        · ftactic =>
            clear hmLP Fpx
            obtain ⟨Fp, hmp, hBack⟩ := sgl_focus_partialConj hStL
            sym =>
              fsteps_nogrp
              tactic =>
                have hjEq : j.toNat = g1Bv.toNat := eq_of_le_not_lt hjHi (by assumption)
                have hh2F : f64IsFinite h2Hi = true :=
                  (f64IsFinite_iff_expMask h2Hi).mpr (by assumption)
                refine hQ true _ abL _ (hBack h2Hi _ (by assumption)) fun _ =>
                  ⟨hh2F, fun c hc1 hc2 => hXdone c (hg0N.symm ▸ hc1) (hjEq.symm ▸ hg1N.symm ▸ hc2),
                   fun P hVal hg => ?_⟩
                have hg0Eq := psGrpStart_eq_of_val hVal ⟨g.toNat, hg⟩
                have hg1Eq := psGrpEnd_eq_of_val hVal ⟨g.toNat, hg⟩
                have hG2 := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  (hVal.2.2.1 ▸ bv64_pos_of_ne0 hngNe)
                have hkdEq : P.gKind ⟨g.toNat, hg⟩ = .groupSgl := by
                  have h := (hG2.2 ⟨g.toNat, hg⟩).1
                  rw [hKindSgl] at h; exact (Option.some.inj h).symm
                by_cases hb : fcmpLeaf .gt .d bnorm2 0#64 = true
                · obtain ⟨uVec, huSq, huDet⟩ := hScaleOk hb P hVal hg
                  obtain ⟨cVec, hsumC, hbdC⟩ :=
                    hH2Inv hh2F P hVal hg uVec (fun _ => huDet) (fun h => absurd hb h)
                  rw [hjEq, hg0N, hg1N, hg0Eq, hg1Eq] at hsumC hbdC
                  exact groupSgl_infconv_blockConj P ⟨g.toNat, hg⟩ _ uVec cVec
                    hkdEq huSq hbdC hsumC
                · obtain ⟨cVec, hsumC, hbdC⟩ :=
                    hH2Inv hh2F P hVal hg (fun _ => 0) (fun h => absurd h hb) (fun _ _ => rfl)
                  rw [hjEq, hg0N, hg1N, hg0Eq, hg1Eq] at hsumC hbdC
                  have h0sq : rangeSum (p := P.p) (P.g0 ⟨g.toNat, hg⟩) (P.g1 ⟨g.toNat, hg⟩)
                      (fun _ => ratSq 0) ≤ ratSq (P.gWeight ⟨g.toNat, hg⟩) :=
                    rangeSum_ratSq_zero.symm ▸ ratSq_nonneg _
                  exact groupSgl_infconv_blockConj P ⟨g.toNat, hg⟩ _ (fun _ => 0) cVec
                    hkdEq h0sq hbdC hsumC
        · ftactic =>
            clear hmLP Fpx
            obtain ⟨Fe, hme, hBack⟩ := sgl_focus_errCode hStL
            sym => fsteps_nogrp; tactic => exact hFail _ _ _ (hBack _ _ (by assumption))

private theorem ds_sgl_gen_br1_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {Jscale : Cont [f64]} {g bnorm2 bnorm betaPtr g0Bv g1Bv gwW : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs : List (BitVec 64)}
    {Rb : Mem 64 → Prop} {mem : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoSpec)
    (hNextDn : Γ.Has "f64_next_dn" f64NextDnSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hMeta : ValidatedMeta ps pb) (hbetaL : betaWs.length = ps.p.toNat) (hngNe : ps.nGroups ≠ 0#64)
    (hAllCols : ∀ c : Nat, psGrpStart ps pb g.toNat ≤ c → c < psGrpEnd ps pb g.toNat →
      ValidatedColMeta pb c ∧ ColBoxFeas pb c (betaWs.getD c 0#64))
    (hg0N : g0Bv.toNat = psGrpStart ps pb g.toNat) (hg1N : g1Bv.toNat = psGrpEnd ps pb g.toNat)
    (hg0Lt1' : g0Bv.toNat < g1Bv.toNat) (hg1LeP' : g1Bv.toNat ≤ ps.p.toNat)
    (hgwF : f64IsFinite (pb.gWws.getD g.toNat 0#64) = true)
    (hgwEq : gwW = pb.gWws.getD g.toNat 0#64)
    (hmBeta : (array64 betaPtr betaWs ⋆ Rb) mem)
    (hJscale : ∀ scale : BitVec 64, SglScaleOk ps pb g bnorm2 scale betaWs →
      Jscale (scale, ()) mem) :
    wp Γ Q X (dsSglGenBr1Sub betaPtr g0Bv g1Bv gwW (Jscale, ()) bnorm) mem := by
  dsimp only [dsSglGenBr1Sub]
  have hpM : ps.p.toNat ≤ bwenMaxDim := hMeta.2.2.2.1
  have hp58 : ps.p.toNat < 2 ^ 58 := dim_lt58 hpM
  have hg1M : g1Bv.toNat ≤ bwenMaxDim := Nat.le_trans hg1LeP' hpM
  clear hMeta
  sym =>
    fstep
    ftactic =>
      have hJsc0 : ∀ sc0 : BitVec 64, J (sc0, ()) mem := fun sc0 => by
        apply hJ (sc0, ()) mem
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_while_break_state (brkTs := [f64, i32]) (lpTs := [f64, i32])
              (fun x => x) (fun (scB, _, ()) mB => mB = mem)
              (fun x => x) (fun (_, tr, ()) => 6 - tr.toNat)
              (fun (_, tr, ()) mL => mL = mem ∧ tr.toNat ≤ 6)
              (fun _ (scB, _, ()) mB hmB => by
                subst mB
                clear hMulLo hDivLo hNextDn
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_loop_inv_same (ts := [f64, i64])
                      (fun (usq, j, ()) =>
                        g0Bv.toNat ≤ j.toNat ∧ j.toNat ≤ g1Bv.toNat ∧
                        (f64IsFinite usq = true →
                          ∀ (P : UnifiedProb), ValidatedProb ps pb P →
                            ∃ uVec : RVec P.p,
                              rangeSum g0Bv.toNat j.toNat (fun c => ratSq (uVec c)) ≤
                                f64ValRat usq ∧
                              ∀ c : Fin P.p, g0Bv.toNat ≤ c.val → c.val < j.toNat →
                                ∀ uj : BitVec 64, floatResultRel .d (UnpackedFloat.mul .binary64
                                  (unpackFloat .d scB) (unpackFloat .d (betaWs.getD c.val 0#64)))
                                    uj →
                                  f64IsFinite uj = true ∧ f64ValRat uj = uVec c))
                      (fun (_, j, ()) => g1Bv.toNat - j.toNat)
                      (fun Jc hJc => by
                        sym => fsteps_nogrp; tactic =>
                          have hz0 : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
                          exact ⟨Nat.le_refl _, Nat.le_of_lt hg0Lt1', fun _ P _ =>
                            ⟨fun _ => 0, by rw [rangeSum_empty, hz0]; decide,
                             fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩⟩)
                      (fun Jc (usq, j, ()) hinvC ihC => ?_)
                    rcases hinvC with ⟨hjLo, hjHi, hUsqInv⟩
                    sym =>
                      fsteps_nogrp
                      · fcall hMulHi; rename_i uj2 hUj2
                        fsteps_nogrp
                        fcall hAddHi; rename_i usqN hUsqN
                        fsteps_nogrp
                        · tactic =>
                            have hjLt : j.toNat < g1Bv.toNat := by assumption
                            exact dec_sub_add1 hjLt (bv64_add1_dim hjLt hg1M)
                        · tactic =>
                            have hjLt : j.toNat < g1Bv.toNat := by assumption
                            have hj1 := bv64_add1_dim hjLt hg1M
                            have hjLtP : j.toNat < ps.p.toNat := Nat.lt_of_lt_of_le hjLt hg1LeP'
                            refine ⟨hj1.symm ▸ Nat.le_trans hjLo (Nat.le_succ _),
                              hj1.symm ▸ hjLt, fun hUNF P hVal => ?_⟩
                            obtain ⟨husqF, huj2F, haddLe⟩ := hUsqN hUNF
                            obtain ⟨hujF, _, hmulLe⟩ := hUj2 huj2F
                            obtain ⟨uPrev, hsumP, hbdP⟩ := hUsqInv husqF P hVal
                            let uNext : RVec P.p := fun c =>
                              if c.val = j.toNat then f64ValRat r else uPrev c
                            refine ⟨uNext, ?_, fun c hc1 hc2 uj' hrel' => ?_⟩
                            · rw [hj1]
                              have hst := rangeSum_update (p := P.p) (g0 := g0Bv.toNat)
                                (j := j.toNat) hjLo (hVal.2.1 ▸ hjLtP)
                                (fun c => ratSq (uPrev c)) (ratSq (f64ValRat r))
                              have hcongr : rangeSum g0Bv.toNat (j.toNat + 1) (fun c =>
                                  ratSq (uNext c)) =
                                  rangeSum g0Bv.toNat (j.toNat + 1)
                                    (fun c => if c.val = j.toNat then ratSq (f64ValRat r)
                                      else ratSq (uPrev c)) :=
                                rangeSum_congr fun c _ _ => by dsimp only [uNext]; split <;> rfl
                              rw [hcongr, hst]
                              exact Rat.le_trans (rat_add_le_add hsumP hmulLe) haddLe
                            · rw [hj1] at hc2
                              dsimp only [uNext]
                              by_cases heq : c.val = j.toNat
                              · simp only [heq, ↓reduceIte]
                                have hgb : betaWs[j.toNat]'(hbetaL.symm ▸ hjLtP) =
                                    betaWs.getD c.val 0#64 :=
                                  getElem_eq_getD betaWs 0#64 (hbetaL.symm ▸ hjLtP) heq.symm
                                have hrelR : floatResultRel .d (UnpackedFloat.mul .binary64
                                    (unpackFloat .d scB) (unpackFloat .d (betaWs.getD c.val 0#64)))
                                    r := by rw [← hgb]; assumption
                                have heqU : uj' = r :=
                                  floatResultRel_unique_of_finite hrel' hrelR hujF
                                rw [heqU]; exact ⟨hujF, rfl⟩
                              · simp only [heq, ↓reduceIte]
                                exact hbdP c hc1 (lt_of_lt_succ_ne hc2 heq) uj' hrel'
                      · fcall hSqrtHi; rename_i unormChk hUnormChk
                        fsteps
                        · tactic =>
                            have hjEq : j.toNat = g1Bv.toNat :=
                              eq_of_le_not_lt hjHi (by assumption)
                            have hunF : f64IsFinite unormChk = true :=
                              (f64IsFinite_iff_expMask _).mpr (by assumption)
                            have hunLe : f64ValRat unormChk ≤ f64ValRat gwW :=
                              (fcmpLeaf_eq_rat_le hunF (hgwEq ▸ hgwF)).mp (by assumption)
                            obtain ⟨husqF, _, hunNN, hunSq⟩ := hUnormChk hunF
                            intro _ P hVal hg
                            obtain ⟨uVec, hsumU, hbdU⟩ := hUsqInv husqF P hVal
                            have hg0Eq := psGrpStart_eq_of_val hVal ⟨g.toNat, hg⟩
                            have hg1Eq := psGrpEnd_eq_of_val hVal ⟨g.toNat, hg⟩
                            have hG2 := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                              (hVal.2.2.1 ▸ bv64_pos_of_ne0 hngNe)
                            have hgwP : f64ValRat gwW = P.gWeight ⟨g.toNat, hg⟩ := by
                              rw [hgwEq]; exact (hG2.2 ⟨g.toNat, hg⟩).2.2
                            rw [hjEq, hg0N, hg1N, hg0Eq, hg1Eq] at hsumU hbdU
                            exact ⟨uVec, Rat.le_trans hsumU (Rat.le_trans hunSq
                              (ratSq_le_of_le_nonneg hunNN (hgwP ▸ hunLe))), hbdU⟩
                        all_goals tactic =>
                          refine fun _ P hVal hg =>
                            ⟨fun _ => 0, rangeSum_ratSq_zero.symm ▸ ratSq_nonneg _,
                             fun c hc1 hc2 uj hrel => ?_⟩
                          have hg0Eq := psGrpStart_eq_of_val hVal ⟨g.toNat, hg⟩
                          have hg1Eq := psGrpEnd_eq_of_val hVal ⟨g.toNat, hg⟩
                          exact floatResultRel_mul_zero_left
                            (hAllCols c.val (hg0Eq ▸ hc1) (hg1Eq ▸ hc2)).2.1 hrel)
              (fun _ _ (scT, tr, ()) mL _ ihT ⟨hmL, htrLe⟩ => by
                subst hmL
                clear hAllCols hJscale hngNe hg0N hg1N hgwF hgwEq
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      refine wp_loop_inv_same (ts := [f64, i64])
                        (fun (_, j, ()) => g0Bv.toNat ≤ j.toNat ∧ j.toNat ≤ g1Bv.toNat)
                        (fun (_, j, ()) => g1Bv.toNat - j.toNat)
                        (fun Jt hJt => by sym => fsteps_nogrp; tactic =>
                          exact ⟨Nat.le_refl _, Nat.le_of_lt hg0Lt1'⟩)
                        (fun Jt (_, j, ()) hinvT ihT2 => ?_)
                      sym =>
                        fsteps_nogrp
                        · fcall hMulHi; rename_i _ _
                          fsteps_nogrp
                          fcall hAddHi; rename_i _ _
                          fsteps_nogrp
                          · tactic =>
                              have hjLt : j.toNat < g1Bv.toNat := by assumption
                              exact dec_sub_add1 hjLt (bv64_add1_dim hjLt hg1M)
                          · tactic =>
                              have hjLt : j.toNat < g1Bv.toNat := by assumption
                              have hj1 := bv64_add1_dim hjLt hg1M
                              exact ⟨hj1.symm ▸ Nat.le_trans hinvT.1 (Nat.le_succ _),
                                hj1.symm ▸ hjLt⟩
                        · fcall hSqrtHi; rename_i _ _
                          fsteps
                          all_goals ftactic =>
                            first
                            | (guard_target = _ = _; exact rfl)
                            | (sym =>
                                fcall hDivLo; rename_i _ _
                                fsteps_nogrp
                                fcall hMulLo; rename_i _ _
                                fsteps_nogrp
                                fcall hNextDn; rename_i _ _
                                fsteps_nogrp
                                · tactic =>
                                    have htrLt : tr.toNat < 6 := by assumption
                                    exact bv32_add1_lt6 htrLt ▸
                                      Nat.sub_lt_sub_left htrLt (Nat.lt_succ_self _)
                                · tactic =>
                                    have htrLt : tr.toNat < 6 := by assumption
                                    exact ⟨rfl, bv32_add1_lt6 htrLt ▸ htrLt⟩)
                  · tactic => exact rfl)
              (fun _ _ _ _ => by sym => fsteps; tactic => exact ⟨rfl, Nat.zero_le _⟩)
      clear hJ hAllCols hJscale hAddHi hMulLo hMulHi hDivLo hNextDn hSqrtHi
      sym =>
        fsteps_nogrp
        all_goals tactic => exact hJsc0 _

public theorem bwen_ds_sgl_gen_eval_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoSpec)
    (hNextDn : Γ.Has "f64_next_dn" f64NextDnSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    (hDot4 : Γ.Has "iv_dot4_and_norm_f64" ivDot4AndNormF64Spec)
    (hEncCache : Γ.Has "bwen_ds_enclose_cache" bwenDsEncloseCacheSpec)
    (hCoordConj : Γ.Has "bwen_ds_coord_conj_hi" bwenDsCoordConjHiSpec) :
    ∀ xs m Q X, bwenDsSglGenEvalSpec xs m Q X →
      Func.wp Γ bwen_ds_sgl_gen_eval_body xs m Q X := by
  rintro ⟨probPtr, g, betaPtr, thetaPtr, bnorm2, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, betaWs, thetaWs, out0, ab0, R, hm, hMeta, hCtx, hbetaL, hgLt, hngNe,
     hKindSgl, hColsM, hs4L0, ha2L0, hCacheL, hQ⟩
  dsimp only [Func.wp, bwen_ds_sgl_gen_eval_body]
  have hpM : ps.p.toNat ≤ bwenMaxDim := hMeta.2.2.2.1
  have hp58 : ps.p.toNat < 2 ^ 58 := dim_lt58 hpM
  have hngPos : ps.nGroups.toNat > 0 := bv64_pos_of_ne0 hngNe
  have hF0 : (ps.nGroups.toNat == 0) = false := beq_false_of_ne (Nat.ne_of_gt hngPos)
  have hG := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hngPos
  have hgLtN : g.toNat < ps.nGroups.toNat := by
    dsimp only [psEffNg] at hgLt; simp only [hF0, Bool.false_eq_true, ↓reduceIte] at hgLt
    exact hgLt
  have hgpL : pb.gPtrWs.length = ps.nGroups.toNat + 1 := hG.2.2.2.1
  have hgwL : pb.gWws.length = ps.nGroups.toNat := hG.2.2.2.2.2.1
  have hgInfo := hG.2.2.2.2.2.2.2.2 ⟨g.toNat, hgLtN⟩
  have hgLtGP0 : g.toNat < pb.gPtrWs.length := hgpL.symm ▸ Nat.lt_succ_of_lt hgLtN
  have hgLtGP1 : g.toNat + 1 < pb.gPtrWs.length := hgpL.symm ▸ Nat.add_lt_add_right hgLtN 1
  have hgLtGW : g.toNat < pb.gWws.length := hgwL.symm ▸ hgLtN
  let g0Bv := BitVec.zeroExtend 64 (pb.gPtrWs[g.toNat]'hgLtGP0)
  let g1Bv := BitVec.zeroExtend 64 (pb.gPtrWs[g.toNat + 1]'hgLtGP1)
  let gwW := pb.gWws[g.toNat]'hgLtGW
  have hg0N : g0Bv.toNat = psGrpStart ps pb g.toNat := by
    dsimp only [g0Bv, psGrpStart]; simp only [hF0, Bool.false_eq_true, ↓reduceIte]
    exact zext32_getElem_toNat hgLtGP0
  have hg1N : g1Bv.toNat = psGrpEnd ps pb g.toNat := by
    dsimp only [g1Bv, psGrpEnd]; simp only [hF0, Bool.false_eq_true, ↓reduceIte]
    exact zext32_getElem_toNat hgLtGP1
  have hg0Lt1' : g0Bv.toNat < g1Bv.toNat := by
    rw [hg0N, hg1N]; dsimp only [psGrpStart, psGrpEnd]
    simp only [hF0, Bool.false_eq_true, ↓reduceIte]; exact hgInfo.1
  have hg1LeP' : g1Bv.toNat ≤ ps.p.toNat := by
    rw [hg1N]; dsimp only [psGrpEnd]
    simp only [hF0, Bool.false_eq_true, ↓reduceIte]; exact hgInfo.2.1
  have hgwF : f64IsFinite (pb.gWws.getD g.toNat 0#64) = true := hgInfo.2.2.2.1
  have hgwEq : gwW = pb.gWws.getD g.toNat 0#64 := getElem_eq_getD _ 0#64 hgLtGW rfl
  have hSt0 : SglState probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs
      out0 ab0 R out0 ab0 mem :=
    ⟨dsOutMetaEq_refl out0, rfl, hs4L0, ha2L0, rfl, rfl, rfl, rfl, hm⟩
  suffices hMain : wp Γ Q X
    (dsSglGenMainSub probPtr betaPtr thetaPtr bnorm2 outPtr ps.n g0Bv g1Bv gwW) mem by
    obtain ⟨Fe, hmE⟩ := sgl_focus_entry hngNe hSt0
    have hng58 : ps.nGroups.toNat < 2 ^ 58 := Nat.lt_of_le_of_lt hMeta.2.2.2.2.1 hp58
    have hg1Add : (g + 1).toNat = g.toNat + 1 :=
      bv64_add1_dim hgLtN (Nat.le_trans hMeta.2.2.2.2.1 hpM)
    clear hAddHi hSubLo hSubHi hMulLo hMulHi hDivLo hNextDn hSqrtHi hDotNorm hDot4
      hEncCache hCoordConj hMeta hCtx hbetaL hgLt hKindSgl hColsM hs4L0 ha2L0 hCacheL
      hQ hG hgInfo hg0N hg1N hg0Lt1' hg1LeP' hgwF hgwEq hSt0 hm
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_join_group (ts := [i64]) (fun (v, ()) m' => m' = mem ∧ v = g0Bv)
          (fun _ (v, ()) m' ⟨hm', hv⟩ => by
            subst m'; subst v
            refine wp_join_group (ts := [i64]) (fun (v, ()) m' => m' = mem ∧ v = g1Bv)
              (fun _ (v, ()) m' ⟨hm', hv⟩ => by
                subst m'; subst v
                refine wp_join_group (ts := [f64]) (fun (v, ()) m' => m' = mem ∧ v = gwW)
                  (fun _ (v, ()) m' ⟨hm', hv⟩ => by subst m'; subst v; exact hMain)
                  (fun _ _ => by sym => fsteps_nogrp; tactic => exact ⟨rfl, rfl⟩))
              (fun _ _ => by sym => fsteps_nogrp; tactic => exact ⟨rfl, rfl⟩))
          (fun _ _ => by sym => fsteps_nogrp; tactic => exact ⟨rfl, rfl⟩)
  dsimp only [dsSglGenMainSub]
  obtain ⟨Fp, hmP⟩ := sgl_focus_s4a2_ptrs hSt0
  sym =>
    fsteps_nogrp
    ftactic =>
      clear hmP Fp
      refine wp_join_group (ts := [f64])
        (fun (scale, ()) mS => ∃ (outS : BwenDsOutStruct) (abS : DsAuxBufs),
          SglState probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 ab0 R outS abS mS ∧
          SglScaleOk ps pb g bnorm2 scale betaWs)
        (fun _ (scale, ()) mS ⟨outS, abS, hStS, hScaleOk⟩ => by
          fsplit_wp (ds_sgl_gen_final_wp hAddHi hSubLo hSubHi hDotNorm hDot4 hEncCache hCoordConj
            hMeta hCtx hbetaL hngNe hKindSgl
            (fun c hc1 hc2 => hColsM c (hg0N ▸ hc1) (hg1N ▸ hc2))
            hCacheL hg0N hg1N hg0Lt1' hg1LeP' rfl hStS hScaleOk
            (fun ok out' ab' m' hSt hok =>
              hQ ok out' ab' m' hSt.1 hSt.2.1 hSt.2.2.1 hSt.2.2.2.1 hSt.2.2.2.2.1
                hSt.2.2.2.2.2.1 hSt.2.2.2.2.2.2.1 hSt.2.2.2.2.2.2.2.1
                (by rw [dsAuxMem_eq_of_meta ab' hSt.1]; exact hSt.2.2.2.2.2.2.2.2) hok)))
        (fun Jscale hJscale => by
          have hJfinal : ∀ (scale : BitVec 64) (outS : BwenDsOutStruct) (abS : DsAuxBufs)
              (mS : Mem 64),
              DsOutMetaEq outS out0 → outS.partial_reg_hi = out0.partial_reg_hi →
              abS.s4Ws.length = 4 → abS.a2Ws.length = 4 →
              abS.vloWs.length = ab0.vloWs.length → abS.vhiWs.length = ab0.vhiWs.length →
              abS.cnWs.length = ab0.cnWs.length → abS.scrBs = ab0.scrBs →
              (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
                BwenDsOutMem outPtr outS ⋆ DsAuxMem out0 abS ⋆ R) mS →
              SglScaleOk ps pb g bnorm2 scale betaWs →
              Jscale (scale, ()) mS :=
            fun scale outS abS mS hmeS hregS hs4S ha2S hv1S hv2S hcnS hscrS hmS hScaleOk =>
              hJscale (scale, ()) mS
                ⟨outS, abS, ⟨hmeS, hregS, hs4S, ha2S, hv1S, hv2S, hcnS, hscrS, hmS⟩, hScaleOk⟩
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hmBeta : (array64 betaPtr betaWs ⋆
                    (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
                     BwenDsOutMem outPtr out0 ⋆ DsAuxMem out0 ab0 ⋆ R)) mem := fperm% hm
                fsplit_wp (ds_sgl_gen_br1_wp hAddHi hMulLo hMulHi hDivLo hNextDn hSqrtHi
                  hMeta hbetaL hngNe hColsM hg0N hg1N hg0Lt1' hg1LeP' hgwF hgwEq hmBeta
                  fun scale hScaleOk => hJscale (scale, ()) mem ⟨out0, ab0, hSt0, hScaleOk⟩)
            · ftactic =>
                have hBF : fcmpLeaf .gt .d bnorm2 0#64 = false := by assumption
                fsplit_wp
                  (SglGenBr2.ds_sgl_gen_br2_wp hAddHi hSubLo hSubHi hMulHi hDivLo hNextDn hSqrtHi
                  hDotNorm hEncCache hCoordConj hMeta hCtx hngNe hKindSgl
                  (fun c hc1 hc2 => hColsM c (hg0N ▸ hc1) (hg1N ▸ hc2))
                  hs4L0 ha2L0 hCacheL hg0N hg1N hg0Lt1' hg1LeP' hgwF hgwEq hBF
                  (sgl_unpack_mem hngNe hm) hJfinal hQ))

#assert_std3 bwen_ds_sgl_gen_eval_wp

end LeanQbe.T.Examples.NumOpt.Proofs.DualShard.SglGen
