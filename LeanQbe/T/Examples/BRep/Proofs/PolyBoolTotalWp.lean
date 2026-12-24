/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.PolyBoolTotal
public import LeanQbe.T.Examples.BRep.Spec.PolyBoolTotal
public import LeanQbe.T.Examples.BRep.Proofs.PolyBoolTotalMath
public import LeanQbe.T.Examples.BRep.Proofs.PolyBoolTotalCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.PolyBoolTotalGeomWp
public import LeanQbe.T.Examples.BRep.Proofs.PolyBoolTotalShWp
public import LeanQbe.T.Examples.BRep.Proofs.PolyBoolTotalDivWp
public import LeanQbe.T.Examples.BRep.Proofs.PolyBoolTotalReduceWp
public import LeanQbe.T.Examples.BRep.Proofs.PolyBoolTotalNestingWp
public import LeanQbe.T.Examples.BRep.Proofs.PolyBoolTotalSplitWp
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 Top-Level WP Proofs & Closed `QbeUnit` (`BRep/Proofs/PolyBoolTotalWp.lean`)

Completes the final `4` FrameCalc V2.10 WP proofs (`extract_cellular_shells`, `pair_pinch_edge`,
`sh_split_poly_hom`, `filter_poly_in_bsp`) and assembles the closed, acyclic, zero-extern,
pure-GPR verified `QbeUnit` `brepPolyBoolTotalUnit` (`18` functions, `100%` `#assert_std3`,
`<= std3`, `0 sorry`, `0` `maxHeartbeats` overrides).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.PolyBoolTotal
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

local fc_simp_set! pbtWpU := [
  op1_eq_mk, op2_eq_mk, op3_eq_mk, wp_let_copy_eq, wp_let_add_eq, wp_let_sub_eq, wp_let_mul_eq,
  wp_let_neg_eq, wp_let_and_eq, wp_let_or_eq, wp_let_xor_eq, wp_let_not_eq, wp_let_shl_eq,
  wp_let_lshr_eq, wp_let_ashr_eq, wp_let_cmp_eq, wp_let_select_eq, wp_let_zext_eq, wp_let_sext_eq,
  wp_let_trunc_eq, wp_let_ofBool_eq, wp_load, wp_store, wp_jnz, wp_jump, wp_ret,
  OpCode.eq, OpCode.ne, OpCode.ult, OpCode.ule, OpCode.ugt, OpCode.uge,
  OpCode.slt, OpCode.sle, OpCode.sgt, OpCode.sge,
  vals_nil, vals_cons, Arg.val_var, Arg.val_imm, Blocks.get_here, Blocks.get_there,
  evalBits_eq_beq, evalBits_ne_bne, evalBits_ult_eq, evalBits_ule_eq, evalBits_ugt_eq,
  evalBits_uge_eq, evalBits_slt_eq, evalBits_sle_eq, evalBits_sgt_eq, evalBits_sge_eq,
  evalBool_eq_beq, evalBool_ne_bne, lift1, lift2, lift3, liftCmp, shl_three,
  cast_eq, ite_self, Bool.false_or, Bool.or_false, Bool.true_and, Bool.and_true,
  Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
  true_and, and_true, false_implies, true_implies, Option.some.injEq, exists_eq_left',
  decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, bne_iff_ne, ne_eq,
  Bool.not_eq_true, beq_eq_false_iff_ne, bne_eq_false_iff_eq, beq_self_eq_true,
  BitVec.reduceToNat, Nat.reduceMod, Nat.reduceLeDiff]

/-! ## 1. Pure Helpers for Cellular Multi-Shell BFS & Dihedral Pinch Pairing -/


/-! ## 4. Worklist BSP Filter (`filter_leaf_step`, `filter_node_step`, `filter_poly_in_bsp`) -/

private theorem pbt_decode_poly_extends {s1 s2 : PbtArenaState} {v1 v2 : List PbtHomPtModel}
    {planes : List PbtHomPlaneModel} {poly : PbtPolyModel}
    (h1 : s1.Wf) (h2 : s2.Wf) (hE : s1.Extends s2) (hTake : v2.take v1.length = v1)
    (hPlIn : ∀ pl ∈ planes, PbtHomPlaneInArena s1 pl) (hVIn : ∀ v ∈ v1, PbtHomPtInArena s1 v)
    (hPid : poly.planeId < planes.length) (hVs : poly.vStart ≤ v1.length)
    (hVc : poly.vCount ≤ v1.length - poly.vStart) :
    pbtDecodePoly s2.limbs v2 planes poly = pbtDecodePoly s1.limbs v1 planes poly := by
  have hVLen : v1.length ≤ v2.length := by
    have := congrArg List.length hTake; simp at this; omega
  have hPlEq : (planes.getD poly.planeId default).toHomPlane3 s2.limbs =
      (planes.getD poly.planeId default).toHomPlane3 s1.limbs := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hPid, Option.getD_some]
    exact (pbtHomPlaneInArena_extends h1 h2 hE (hPlIn _ (List.getElem_mem hPid))).2
  have hSlice : (v2.drop poly.vStart).take poly.vCount = (v1.drop poly.vStart).take poly.vCount :=
    by
    apply List.ext_getElem (by simp; omega)
    intro k hk1 hk2; simp only [List.getElem_take, List.getElem_drop]
    have hK : poly.vStart + k < v1.length := by simp at hk2; omega
    have hG := pbt_verts_take_getD hTake hK
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hK,
      List.getElem?_eq_getElem (show poly.vStart + k < v2.length by omega)] using hG
  unfold pbtDecodePoly pbtPolyVerts; rw [hPlEq, hSlice]
  congr 1; apply pbt_sh_map_toHomPt3_extends h1 h2 hE
  intro v hv; exact hVIn v (List.mem_of_mem_drop (List.mem_of_mem_take hv))

private theorem wp_jnz_eq_imm {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {x y : BitVec 64} {t f : Expr Val Cont rs} {m : Mem 64}
    (ht : x = y → wp Γ Q X t m) (hf : x ≠ y → wp Γ Q X f m) :
    wp Γ Q X
      (Expr.let_
        { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
          args := (Arg.var x, Arg.imm y, ()) }
        fun c => Expr.jnz (Arg.var c.1) t f) m := by
  fsimp [pbtWpU]; exact ⟨ht, hf⟩

local macro "pbt_step_arith" : tactic =>
  `(tactic| (
    repeat (first
      | rw [LeanQbe.T.wp_let_add_eq]
      | rw [LeanQbe.T.wp_let_mul_eq]
      | rw [LeanQbe.T.wp_let_sext_eq]
      | rw [LeanQbe.T.wp_let_and_eq])
    try dsimp only [LeanQbe.T.Arg.val, LeanQbe.T.lift1, LeanQbe.T.lift2]))

private theorem pbt_filter_node_both_valid {st st1 : PbtArenaState}
    {verts vs1 : List PbtHomPtModel} {nodes : List PbtBspNodeModel}
    {planes : List PbtHomPlaneModel} {top : PbtWorkItemModel} {negP posP : PbtPolyModel}
    {hNiLt : top.nodeIdx < nodes.length}
    {hSplPidLt : (nodes[top.nodeIdx]'hNiLt).planeId < planes.length}
    (hWf0 : st.Wf) (hWf1 : st1.Wf) (hExt1 : st.Extends st1)
    (hPlIn : ∀ pl ∈ planes, PbtHomPlaneInArena st pl)
    (hTopV : PbtWorkItemValid verts nodes planes top)
    (hCnLt : (nodes[top.nodeIdx]'hNiLt).childNeg < nodes.length)
    (hCpLt : (nodes[top.nodeIdx]'hNiLt).childPos < nodes.length)
    (hNP1 : negP.planeId = (pbtWorkToPoly top).planeId)
    (hNP2 : negP.srcSolid = (pbtWorkToPoly top).srcSolid)
    (hNP3 : negP.faceId = (pbtWorkToPoly top).faceId)
    (hNP4 : negP.flipped = (pbtWorkToPoly top).flipped)
    (hPP1 : posP.planeId = (pbtWorkToPoly top).planeId)
    (hPP2 : posP.srcSolid = (pbtWorkToPoly top).srcSolid)
    (hPP3 : posP.faceId = (pbtWorkToPoly top).faceId)
    (hPP4 : posP.flipped = (pbtWorkToPoly top).flipped)
    (hNLt : negP.vStart + negP.vCount ≤ vs1.length)
    (hPLt : posP.vStart + posP.vCount ≤ vs1.length)
    (hNV : ∀ v ∈ (vs1.drop negP.vStart).take negP.vCount,
      PbtHomPtInArena st1 v ∧ 0 < v.w.len ∧ v.w.neg = 0)
    (hPV : ∀ v ∈ (vs1.drop posP.vStart).take posP.vCount,
      PbtHomPtInArena st1 v ∧ 0 < v.w.len ∧ v.w.neg = 0)
    {nv pv : List HomPt3}
    (hRes : pbtShSplitHom
      ((planes[(nodes[top.nodeIdx]'hNiLt).planeId]'hSplPidLt).toHomPlane3 st.limbs)
      (pbtPolyVerts st.limbs verts (pbtWorkToPoly top)) = (.both, nv, pv))
    (hNVs : pbtPolyVerts st1.limbs vs1 negP = nv)
    (hPVs : pbtPolyVerts st1.limbs vs1 posP = pv) :
    let cPos : PbtWorkItemModel := ⟨posP.planeId, posP.vStart, posP.vCount, posP.srcSolid,
      posP.faceId, posP.flipped, (nodes[top.nodeIdx]'hNiLt).childPos, top.stage⟩
    let cNeg : PbtWorkItemModel := ⟨negP.planeId, negP.vStart, negP.vCount, negP.srcSolid,
      negP.faceId, negP.flipped, (nodes[top.nodeIdx]'hNiLt).childNeg, top.stage⟩
    PbtWorkItemValid vs1 nodes planes cPos ∧
    PbtWorkItemValid vs1 nodes planes cNeg ∧
    pbtDecodeWorkItem st1.limbs vs1 planes cPos =
      ({ pbtDecodePoly st.limbs verts planes (pbtWorkToPoly top) with verts := pv },
       (nodes[top.nodeIdx]'hNiLt).childPos, top.stage) ∧
    pbtDecodeWorkItem st1.limbs vs1 planes cNeg =
      ({ pbtDecodePoly st.limbs verts planes (pbtWorkToPoly top) with verts := nv },
       (nodes[top.nodeIdx]'hNiLt).childNeg, top.stage) := by
  intro cPos cNeg
  have hInLen : 3 ≤ (pbtPolyVerts st.limbs verts (pbtWorkToPoly top)).length := by
    have h1 := hTopV.2.2.1; have h2 := hTopV.2.2.2.1; have h3 := hTopV.2.2.2.2.1
    unfold pbtPolyVerts pbtWorkToPoly; simp; omega
  have hBoth : (pbtShSplitHom
      ((planes[(nodes[top.nodeIdx]'hNiLt).planeId]'hSplPidLt).toHomPlane3 st.limbs)
      (pbtPolyVerts st.limbs verts (pbtWorkToPoly top))).1 = .both := by rw [hRes]
  have ⟨hNGe3, hPGe3⟩ := pbtShSplitHom_straddle_ge3 _ _ hInLen hBoth
  rw [hRes] at hNGe3 hPGe3; dsimp only at hNGe3 hPGe3
  rw [← hNVs] at hNGe3; rw [← hPVs] at hPGe3
  have hNCntGe3 : 3 ≤ negP.vCount := by unfold pbtPolyVerts at hNGe3; simp at hNGe3; omega
  have hPCntGe3 : 3 ≤ posP.vCount := by unfold pbtPolyVerts at hPGe3; simp at hPGe3; omega
  have hPlExt : (planes.getD top.planeId default).toHomPlane3 st1.limbs =
      (planes.getD top.planeId default).toHomPlane3 st.limbs := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hTopV.1, Option.getD_some]
    exact (pbtHomPlaneInArena_extends hWf0 hWf1 hExt1 (hPlIn _ (List.getElem_mem hTopV.1))).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨by dsimp [cPos]; rw [hPP1]; exact hTopV.1,
      by dsimp [cPos]; rw [hPP1]; exact hTopV.2.1, hPCntGe3,
      by dsimp [cPos]; omega, by dsimp [cPos]; omega,
      by dsimp [cPos]; rw [hPP2]; exact hTopV.2.2.2.2.2.1,
      by dsimp [cPos]; rw [hPP3]; exact hTopV.2.2.2.2.2.2.1,
      by dsimp [cPos]; rw [hPP4]; exact hTopV.2.2.2.2.2.2.2.1,
      hCpLt, hTopV.2.2.2.2.2.2.2.2.2.1, fun k hk => ?_⟩
    dsimp [cPos] at hk ⊢
    have hMem : vs1.getD (posP.vStart + k) default ∈ (vs1.drop posP.vStart).take posP.vCount := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
        List.mem_iff_getElem]
      exact ⟨k, by simp; omega, by simp [List.getElem_take, List.getElem_drop]⟩
    exact (hPV _ hMem).2
  · refine ⟨by dsimp [cNeg]; rw [hNP1]; exact hTopV.1,
      by dsimp [cNeg]; rw [hNP1]; exact hTopV.2.1, hNCntGe3,
      by dsimp [cNeg]; omega, by dsimp [cNeg]; omega,
      by dsimp [cNeg]; rw [hNP2]; exact hTopV.2.2.2.2.2.1,
      by dsimp [cNeg]; rw [hNP3]; exact hTopV.2.2.2.2.2.2.1,
      by dsimp [cNeg]; rw [hNP4]; exact hTopV.2.2.2.2.2.2.2.1,
      hCnLt, hTopV.2.2.2.2.2.2.2.2.2.1, fun k hk => ?_⟩
    dsimp [cNeg] at hk ⊢
    have hMem : vs1.getD (negP.vStart + k) default ∈ (vs1.drop negP.vStart).take negP.vCount := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
        List.mem_iff_getElem]
      exact ⟨k, by simp; omega, by simp [List.getElem_take, List.getElem_drop]⟩
    exact (hNV _ hMem).2
  · unfold pbtDecodeWorkItem pbtDecodePoly pbtWorkToPoly; dsimp [cPos]
    dsimp only [pbtWorkToPoly] at hPP1 hPP2 hPP3 hPP4
    rw [hPP1, hPP2, hPP3, hPP4, hPlExt]
    have hV : pbtPolyVerts st1.limbs vs1
        ⟨top.planeId, posP.vStart, posP.vCount, top.srcSolid, top.faceId, top.flipped, 0, 0⟩ =
        pv := by
      simpa [hPP1, hPP2, hPP3, hPP4, pbtPolyVerts] using hPVs
    rw [hV]
  · unfold pbtDecodeWorkItem pbtDecodePoly pbtWorkToPoly; dsimp [cNeg]
    dsimp only [pbtWorkToPoly] at hNP1 hNP2 hNP3 hNP4
    rw [hNP1, hNP2, hNP3, hNP4, hPlExt]
    have hV : pbtPolyVerts st1.limbs vs1
        ⟨top.planeId, negP.vStart, negP.vCount, top.srcSolid, top.faceId, top.flipped, 0, 0⟩ =
        nv := by
      simpa [hNP1, hNP2, hNP3, hNP4, pbtPolyVerts] using hNVs
    rw [hV]


private theorem pbt_shSplitHom_back_eq {pl : HomPlane3} {pts : List HomPt3}
    (h : (pbtShSplitHom pl pts).1 = .back) : pbtShSplitHom pl pts = (.back, pts, []) := by
  unfold pbtShSplitHom at h ⊢
  cases h1 : (pts.any fun p => decide (evalHomPlaneInt p pl < 0)) <;>
  cases h2 : (pts.any fun p => decide (0 < evalHomPlaneInt p pl)) <;> simp [h1, h2] at h ⊢

private theorem pbt_shSplitHom_front_eq {pl : HomPlane3} {pts : List HomPt3}
    (h : (pbtShSplitHom pl pts).1 = .front) : pbtShSplitHom pl pts = (.front, [], pts) := by
  unfold pbtShSplitHom at h ⊢
  cases h1 : (pts.any fun p => decide (evalHomPlaneInt p pl < 0)) <;>
  cases h2 : (pts.any fun p => decide (0 < evalHomPlaneInt p pl)) <;> simp [h1, h2] at h ⊢

private theorem pbt_shSplitHom_cop_eq {pl : HomPlane3} {pts : List HomPt3}
    (h : (pbtShSplitHom pl pts).1 = .coplanar) : pbtShSplitHom pl pts = (.coplanar, [], []) := by
  unfold pbtShSplitHom at h ⊢
  cases h1 : (pts.any fun p => decide (evalHomPlaneInt p pl < 0)) <;>
  cases h2 : (pts.any fun p => decide (0 < evalHomPlaneInt p pl)) <;> simp [h1, h2] at h ⊢

private theorem pbt_work_valid_set_nodeIdx {v1 v2 : List PbtHomPtModel}
    {nodes : List PbtBspNodeModel} {planes : List PbtHomPlaneModel}
    {top : PbtWorkItemModel} {ni : Nat}
    (hTake : v2.take v1.length = v1) (hTopV : PbtWorkItemValid v1 nodes planes top)
    (hNi : ni < nodes.length) :
    PbtWorkItemValid v2 nodes planes { top with nodeIdx := ni } := by
  have hV := pbt_work_valid_extends hTake hTopV
  exact ⟨hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1, hV.2.2.2.2.1, hV.2.2.2.2.2.1,
    hV.2.2.2.2.2.2.1, hV.2.2.2.2.2.2.2.1, hNi, hV.2.2.2.2.2.2.2.2.2.1, hV.2.2.2.2.2.2.2.2.2.2⟩

private theorem pbt_sext_mul64_0 (p : BitVec 64) :
    p + BitVec.signExtend 64 (0 : BitVec 32) * (64 : BitVec 64) = p := by
  rw [show BitVec.signExtend 64 (0 : BitVec 32) * (64 : BitVec 64) = 0#64 by decide,
    BitVec.add_zero]

private theorem pbt_sext_mul64_1 (p : BitVec 64) :
    p + BitVec.signExtend 64 (1 : BitVec 32) * (64 : BitVec 64) = p + 64#64 := by
  rw [show BitVec.signExtend 64 (1 : BitVec 32) * (64 : BitVec 64) = 64#64 by decide]

private theorem pbt_sext_mul64_2 (p : BitVec 64) :
    p + BitVec.signExtend 64 (2 : BitVec 32) * (64 : BitVec 64) = p + 128#64 := by
  rw [show BitVec.signExtend 64 (2 : BitVec 32) * (64 : BitVec 64) = 128#64 by decide]

private theorem pbt_filter_node_cop_post {ctxPtr workPtr : BitVec 64}
    {st st2 : PbtArenaState} {verts vs1 : List PbtHomPtModel} {vCap evalCap workCap : Nat}
    {nodes : List PbtBspNodeModel} {planes : List PbtHomPlaneModel} {top : PbtWorkItemModel}
    {spBv opBv : BitVec 64} {R : Mem 64 → Prop} {mR m : Mem 64}
    {hNiLt : top.nodeIdx < nodes.length}
    {hSplPidLt : (nodes[top.nodeIdx]'hNiLt).planeId < planes.length}
    (hRm : R mR) (hTake1 : vs1.take verts.length = verts)
    (hTopV : PbtWorkItemValid verts nodes planes top)
    (hCnLt : (nodes[top.nodeIdx]'hNiLt).childNeg < nodes.length)
    (hCpLt : (nodes[top.nodeIdx]'hNiLt).childPos < nodes.length)
    (hNdGet : nodes.getD top.nodeIdx default = nodes[top.nodeIdx]'hNiLt)
    (hPlMapGet : (planes.map (PbtHomPlaneModel.toHomPlane3 st.limbs)).getD
      (nodes[top.nodeIdx]'hNiLt).planeId default =
      (planes[(nodes[top.nodeIdx]'hNiLt).planeId]'hSplPidLt).toHomPlane3 st.limbs)
    (hCop : (pbtShSplitHom
      ((planes[(nodes[top.nodeIdx]'hNiLt).planeId]'hSplPidLt).toHomPlane3 st.limbs)
      (pbtPolyVerts st.limbs verts (pbtWorkToPoly top))).1 = .coplanar)
    (hDecExt2 : pbtDecodePoly st2.limbs vs1 planes (pbtWorkToPoly top) =
      pbtDecodePoly st.limbs verts planes (pbtWorkToPoly top))
    (hSpMul : workPtr + spBv * (64 : BitVec 64) = workPtr + BitVec.ofNat 64 (64 * spBv.toNat))
    (goB : Bool)
    (hGoDef : goB =
      let probeB : Bool := if top.srcSolid == 0 then (opBv.toNat == 0) else (top.stage == 1)
      let dotVal := homPlaneDot ((planes[top.planeId]'hTopV.1).toHomPlane3 st.limbs)
        ((planes[(nodes[top.nodeIdx]'hNiLt).planeId]'hSplPidLt).toHomPlane3 st.limbs)
      if 0 < dotVal then probeB else !probeB)
    (hCtx2 : (PbtCtxAt ctxPtr st2 vs1 vCap evalCap ⋆
      PbtWorkItemAt (workPtr + spBv * (64 : BitVec 64))
        { top with nodeIdx := if goB then (nodes[top.nodeIdx]'hNiLt).childPos
          else (nodes[top.nodeIdx]'hNiLt).childNeg } ⋆
      PbtWorkSlots (workPtr + BitVec.ofNat 64 (64 * (spBv.toNat + 1)))
        (workCap - (spBv.toNat + 1)) ⋆ Eq mR) m) :
    let nd := nodes.getD top.nodeIdx default
    let planesM := planes.map (PbtHomPlaneModel.toHomPlane3 st.limbs)
    let curM := pbtDecodePoly st.limbs verts planes (pbtWorkToPoly top)
    let splPl := planesM.getD nd.planeId default
    match pbtShSplitHom splPl curM.verts with
    | (.back, negVs, _) =>
        ∃ c0 : PbtWorkItemModel,
          spBv + 1#64 = spBv + 1#64 ∧ PbtWorkItemValid vs1 nodes planes c0 ∧
          pbtDecodeWorkItem st2.limbs vs1 planes c0 =
            ({ curM with verts := negVs }, nd.childNeg, top.stage) ∧
          (PbtCtxAt ctxPtr st2 vs1 vCap evalCap ⋆
           PbtWorkItemAt (workPtr + BitVec.ofNat 64 (64 * spBv.toNat)) c0 ⋆
           PbtWorkSlots (workPtr + BitVec.ofNat 64 (64 * (spBv.toNat + 1)))
             (workCap - (spBv.toNat + 1)) ⋆ R) m
    | (.front, _, posVs) =>
        ∃ c0 : PbtWorkItemModel,
          spBv + 1#64 = spBv + 1#64 ∧ PbtWorkItemValid vs1 nodes planes c0 ∧
          pbtDecodeWorkItem st2.limbs vs1 planes c0 =
            ({ curM with verts := posVs }, nd.childPos, top.stage) ∧
          (PbtCtxAt ctxPtr st2 vs1 vCap evalCap ⋆
           PbtWorkItemAt (workPtr + BitVec.ofNat 64 (64 * spBv.toNat)) c0 ⋆
           PbtWorkSlots (workPtr + BitVec.ofNat 64 (64 * (spBv.toNat + 1)))
             (workCap - (spBv.toNat + 1)) ⋆ R) m
    | (.both, negVs, posVs) =>
        ∃ (cPos cNeg : PbtWorkItemModel),
          spBv + 1#64 = spBv + 2#64 ∧ spBv.toNat + 2 ≤ workCap ∧
          PbtWorkItemValid vs1 nodes planes cPos ∧ PbtWorkItemValid vs1 nodes planes cNeg ∧
          pbtDecodeWorkItem st2.limbs vs1 planes cPos =
            ({ curM with verts := posVs }, nd.childPos, top.stage) ∧
          pbtDecodeWorkItem st2.limbs vs1 planes cNeg =
            ({ curM with verts := negVs }, nd.childNeg, top.stage) ∧
          (PbtCtxAt ctxPtr st2 vs1 vCap evalCap ⋆
           PbtWorkItemAt (workPtr + BitVec.ofNat 64 (64 * spBv.toNat)) cPos ⋆
           PbtWorkItemAt (workPtr + BitVec.ofNat 64 (64 * (spBv.toNat + 1))) cNeg ⋆
           PbtWorkSlots (workPtr + BitVec.ofNat 64 (64 * (spBv.toNat + 2)))
             (workCap - (spBv.toNat + 2)) ⋆ R) m
    | (.coplanar, _, _) =>
        let ds := homPlaneDot curM.plane splPl
        let probePos := if curM.srcSolid == 0 then (opBv.toNat == 0) else (top.stage == 1)
        let goPos := if 0 < ds then probePos else !probePos
        let nxt := if goPos then nd.childPos else nd.childNeg
        ∃ c0 : PbtWorkItemModel,
          spBv + 1#64 = spBv + 1#64 ∧ PbtWorkItemValid vs1 nodes planes c0 ∧
          pbtDecodeWorkItem st2.limbs vs1 planes c0 = (curM, nxt, top.stage) ∧
          (PbtCtxAt ctxPtr st2 vs1 vCap evalCap ⋆
           PbtWorkItemAt (workPtr + BitVec.ofNat 64 (64 * spBv.toNat)) c0 ⋆
           PbtWorkSlots (workPtr + BitVec.ofNat 64 (64 * (spBv.toNat + 1)))
             (workCap - (spBv.toNat + 1)) ⋆ R) m := by
  dsimp only; rw [hNdGet, hPlMapGet]; unfold pbtDecodePoly
  dsimp only; rw [pbt_shSplitHom_cop_eq hCop]; dsimp only
  have hTopPlGet : planes[top.planeId]'hTopV.1 = planes.getD top.planeId default := by
    have hLt := hTopV.1; simp [List.getD_eq_getElem?_getD, hLt]
  refine ⟨{ top with nodeIdx := if goB then (nodes[top.nodeIdx]'hNiLt).childPos
      else (nodes[top.nodeIdx]'hNiLt).childNeg }, rfl,
    pbt_work_valid_set_nodeIdx hTake1 hTopV (by split; exact hCpLt; exact hCnLt), ?_,
    by rw [← hSpMul]; exact sep_eq_to_pred_pbt hRm (fperm% hCtx2)⟩
  unfold pbtDecodeWorkItem; dsimp only
  have hP1 : pbtDecodePoly st2.limbs vs1 planes (pbtWorkToPoly
      { top with nodeIdx := if goB then (nodes[top.nodeIdx]'hNiLt).childPos
        else (nodes[top.nodeIdx]'hNiLt).childNeg }) =
      pbtDecodePoly st.limbs verts planes (pbtWorkToPoly top) := hDecExt2
  rw [hP1]; congr 2; subst hGoDef; dsimp only [pbtDecodePoly, pbtWorkToPoly]
  simp only [hTopPlGet]; rfl

public theorem brep_pbt_filter_node_step_wp (Γ : Env)
    (hSplit : Γ.Has "brep_pbt_sh_split_poly_hom" brepPbtShSplitPolyHomSpec)
    (hDot : Γ.Has "brep_pbt_plane_dot_sgn" brepPbtPlaneDotSgnSpec)
    (hP2W : Γ.Has "brep_pbt_poly_to_work" brepPbtPolyToWorkSpec) :
    ∀ xs m Q X, brepPbtFilterNodeStepSpec xs m Q X →
      Func.wp Γ brep_pbt_filter_node_step.body xs m Q X := by
  dsimp [brep_pbt_filter_node_step]
  rintro ⟨ctxPtr, bspPtr, spBv, opBv, ⟨⟩⟩ m Q X
    ⟨st, verts, vCap, evalCap, workPtr, workCap, nodes, planes, top, R,
     hOpLe, hSpLt, hWCapLe, hBspWf, hPlIn, hTopV, hNotLeaf, hm0, hRoR, hQ⟩
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
    (fperm% hm0 : ((PbtCtxAt ctxPtr st verts vCap evalCap ⋆ PbtWorkItemAt _ top ⋆
      PbtWorkSlots _ _) ⋆ R) m)
  have hmEq0 : (PbtCtxAt ctxPtr st verts vCap evalCap ⋆
      PbtWorkItemAt (workPtr + BitVec.ofNat 64 (64 * spBv.toNat)) top ⋆
      PbtWorkSlots (workPtr + BitVec.ofNat 64 (64 * (spBv.toNat + 1)))
        (workCap - (spBv.toNat + 1)) ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  obtain ⟨polyTmpPtr, hmS0⟩ :=
    pbt_ctx_open_split3 (fperm% hmEq0 : (PbtCtxAt ctxPtr st verts vCap evalCap ⋆ _) m)
  have hmS0 : (PbtCtxSplitAt ctxPtr polyTmpPtr st verts vCap evalCap ⋆ PbtPolySlot polyTmpPtr ⋆
      PbtPolySlot (polyTmpPtr + 64#64) ⋆ PbtPolySlot (polyTmpPtr + 128#64) ⋆
      PbtWorkItemAt (workPtr + BitVec.ofNat 64 (64 * spBv.toNat)) top ⋆
      PbtWorkSlots (workPtr + BitVec.ofNat 64 (64 * (spBv.toNat + 1)))
        (workCap - (spBv.toNat + 1)) ⋆ Eq mR) m := fperm% hmS0
  have ⟨hWf0, hVertsIn⟩ := pbt_ctxSplit_verts_in (fperm% hmS0 : (PbtCtxSplitAt _ _ _ _ _ _ ⋆ _) m)
  obtain ⟨nodesPtr, planesPtr, _, lNodes, _, lPlanes, _, lWork, lWCap, hNdRoR, hPlRoR⟩ :=
    hRoR mR hRm
  have hEqLift : (Eq mR ⋆ _) m := fperm% hmS0
  have hBspL_work := loadVal_frame hEqLift lWork; have hBspL_nodes := loadVal_frame hEqLift lNodes
  have hBspL_planes := loadVal_frame hEqLift lPlanes; have hBspL_wcap := loadVal_frame hEqLift lWCap
  have lPolyTmp := pbt_ctxSplit_load_polyTmp (fperm% hmS0 : (PbtCtxSplitAt _ _ _ _ _ _ ⋆ _) m)
  have hWLd := pbtWorkItemAt_loads (fperm% hmS0 : (PbtWorkItemAt _ top ⋆ _) m)
  have hSpMul := bv64_mul64_pbt workPtr spBv
  have hW6 := hWLd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have hW7 := hWLd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [← hSpMul] at hW6 hW7
  have hNiLt : top.nodeIdx < nodes.length := hTopV.2.2.2.2.2.2.2.2.1
  have hNdGet : nodes.getD top.nodeIdx default = nodes[top.nodeIdx]'hNiLt := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hNiLt, Option.getD_some]
  have hNdInt := (hBspWf.2.2.2 top.nodeIdx hNiLt).elim
    (fun hL => absurd hL.1 (by rw [hNdGet] at hNotLeaf; omega)) id
  have hSplPidLt : (nodes[top.nodeIdx]'hNiLt).planeId < planes.length := hNdInt.2.2.1
  have hSplPlGet : planes.getD (nodes[top.nodeIdx]'hNiLt).planeId default =
      planes[(nodes[top.nodeIdx]'hNiLt).planeId]'hSplPidLt := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hSplPidLt, Option.getD_some]
  have hRetErr : ∀ (rc : BitVec 64) (st' : PbtArenaState) (vs' : List PbtHomPtModel) (m' : Mem 64),
      (rc = BitVec.ofNat 64 (pbtMaxCount + 1) ∨ rc = BitVec.ofNat 64 (pbtMaxCount + 2)) →
      st'.Wf → st.Extends st' → vs'.take verts.length = verts →
      (PbtCtxSplitAt ctxPtr polyTmpPtr st' vs' vCap evalCap ⋆ PbtPolySlot polyTmpPtr ⋆
       PbtPolySlot (polyTmpPtr + 64#64) ⋆ PbtPolySlot (polyTmpPtr + 128#64) ⋆
       PbtWorkItemAt (workPtr + BitVec.ofNat 64 (64 * spBv.toNat)) top ⋆
       PbtWorkSlots (workPtr + BitVec.ofNat 64 (64 * (spBv.toNat + 1)))
         (workCap - (spBv.toNat + 1)) ⋆ Eq mR) m' → Q (rc, ()) m' :=
    fun rc st' vs' m' hrc hWf' hE' hTk' hm' =>
    hQ rc st' vs' m' hWf' hE' hTk'
      (fun _ => sep_eq_to_pred_pbt hRm (fperm% (pbt_ctx_close_split3 (fperm%
        (pbt_work_rejoin_slot hSpLt (fperm% (pbtWorkItemAt_to_slot_sep
          (fperm% hm' : (PbtWorkItemAt _ top ⋆ _) m'))))))))
      (fun ⟨h1, h2⟩ => by rcases hrc with rfl | rfl; exact absurd rfl h1; exact absurd rfl h2)
  have hSp1NeErr : spBv + 1#64 ≠ BitVec.ofNat 64 (pbtMaxCount + 1) ∧
      spBv + 1#64 ≠ BitVec.ofNat 64 (pbtMaxCount + 2) := by
    have h1 := bv64_add1_toNat_pbt (x := spBv) (by simp [pbtMaxCount] at hWCapLe; omega)
    constructor <;> intro h <;> have h2 := congrArg BitVec.toNat h
    · rw [h1, bv64_ofNat_toNat_pbt (by simp [pbtMaxCount])] at h2; omega
    · rw [h1, bv64_ofNat_toNat_pbt (by simp [pbtMaxCount])] at h2; omega
  obtain ⟨l0, o0, l1, o1, l2, o2, l3, o3, l4, o4, l5, o5, o6, o7, hmP0⟩ :=
    pbtPolySlot_copy_work hWLd.2.2.2.2.2.1
      (fperm% hmS0 : (PbtPolySlot polyTmpPtr ⋆ PbtWorkItemAt _ top ⋆ _) m)
  rw [← hSpMul] at l0 l1 l2 l3 l4 l5
  have hNdRo0 := hNdRoR.2 top.nodeIdx hNiLt
  have hNdMul : nodesPtr + BitVec.ofNat 64 top.nodeIdx * (64 : BitVec 64) =
      nodesPtr + BitVec.ofNat 64 (64 * top.nodeIdx) := by
    rw [bv64_mul64_pbt, bv64_ofNat_toNat_pbt hWLd.2.2.2.2.2.2.1]
  have hEqP0 : (Eq mR ⋆ _) _ := fperm% hmP0
  have lSplPid := loadVal_frame hEqP0 hNdRo0.2.2.2.2.2.2.2.2.2.2.1
  have lCn := loadVal_frame hEqP0 hNdRo0.2.2.2.2.2.2.2.2.2.2.2.1
  have lCp := loadVal_frame hEqP0 hNdRo0.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [← hNdMul] at lSplPid lCn lCp
  have hSplPlIn : PbtHomPlaneInArena st (planes[(nodes[top.nodeIdx]'hNiLt).planeId]'hSplPidLt) :=
    hPlIn _ (List.getElem_mem hSplPidLt)
  have hSplPlRoR := hPlRoR.2 (nodes[top.nodeIdx]'hNiLt).planeId hSplPidLt
  have hSplMul : planesPtr + BitVec.ofNat 64 (nodes[top.nodeIdx]'hNiLt).planeId *
      (128 : BitVec 64) =
      planesPtr + BitVec.ofNat 64 (128 * (nodes[top.nodeIdx]'hNiLt).planeId) := by
    rw [bv64_mul128_pbt, bv64_ofNat_toNat_pbt hNdRo0.2.2.1]
  have hSplitVal : 3 ≤ (pbtWorkToPoly top).vCount ∧ (pbtWorkToPoly top).vStart ≤ verts.length ∧
      (pbtWorkToPoly top).vCount ≤ verts.length - (pbtWorkToPoly top).vStart ∧
      (0 < (planes[(nodes[top.nodeIdx]'hNiLt).planeId]'hSplPidLt).a.len ∨
       0 < (planes[(nodes[top.nodeIdx]'hNiLt).planeId]'hSplPidLt).b.len ∨
       0 < (planes[(nodes[top.nodeIdx]'hNiLt).planeId]'hSplPidLt).c.len) ∧
      ∀ k, k < (pbtWorkToPoly top).vCount →
        let v := verts.getD ((pbtWorkToPoly top).vStart + k) default; 0 < v.w.len ∧ v.w.neg = 0 :=
          by
    dsimp [pbtWorkToPoly]; rw [hSplPlGet] at hNdInt
    exact ⟨hTopV.2.2.1, hTopV.2.2.2.1, hTopV.2.2.2.2.1, hNdInt.2.2.2.2.2.2.2,
      hTopV.2.2.2.2.2.2.2.2.2.2⟩
  have hPlMapGet : (planes.map (PbtHomPlaneModel.toHomPlane3 st.limbs)).getD
      (nodes[top.nodeIdx]'hNiLt).planeId default =
      (planes[(nodes[top.nodeIdx]'hNiLt).planeId]'hSplPidLt).toHomPlane3 st.limbs := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hSplPidLt),
      Option.getD_some, List.getElem_map]
  have hA0 := pbt_sext_mul64_0 polyTmpPtr
  have hA1 := pbt_sext_mul64_1 polyTmpPtr
  have hA2 := pbt_sext_mul64_2 polyTmpPtr
  unfold Func.wp brep_pbt_filter_node_step_body
  pbt_step_arith; apply wp_load64_pbt hBspL_work; pbt_step_arith; apply wp_load64_pbt hBspL_nodes
  pbt_step_arith; apply wp_load64_pbt hBspL_planes; pbt_step_arith; apply wp_load64_pbt hBspL_wcap
  pbt_step_arith; apply wp_load64_pbt hW6; pbt_step_arith; apply wp_load64_pbt hW7
  pbt_step_arith; apply wp_load64_pbt lPolyTmp
  pbt_step_arith; apply wp_load64_pbt l0; pbt_step_arith; rw [hA0]; apply wp_store64_pbt o0
  pbt_step_arith; apply wp_load64_pbt l1; pbt_step_arith; rw [hA0]; apply wp_store64_pbt o1
  pbt_step_arith; apply wp_load64_pbt l2; pbt_step_arith; rw [hA0]; apply wp_store64_pbt o2
  pbt_step_arith; apply wp_load64_pbt l3; pbt_step_arith; rw [hA0]; apply wp_store64_pbt o3
  pbt_step_arith; apply wp_load64_pbt l4; pbt_step_arith; rw [hA0]; apply wp_store64_pbt o4
  pbt_step_arith; apply wp_load64_pbt l5; pbt_step_arith; rw [hA0]; apply wp_store64_pbt o5
  pbt_step_arith; rw [hA0]; apply wp_store64_imm_pbt o6
  pbt_step_arith; rw [hA0]; apply wp_store64_imm_pbt o7
  pbt_step_arith; apply wp_load64_pbt lSplPid; pbt_step_arith; apply wp_load64_pbt lCn
  pbt_step_arith; apply wp_load64_pbt lCp; pbt_step_arith; rw [hA0, hA1, hA2]
  apply wp_call_of_spec; apply hSplit; dsimp only [vals, Arg.val, brepPbtShSplitPolyHomSpec]
  refine ⟨polyTmpPtr, st, verts, vCap, evalCap, pbtWorkToPoly top,
    planes[(nodes[top.nodeIdx]'hNiLt).planeId]'hSplPidLt, _, hSplPlIn, fperm% hmP0, ?_, ?_⟩
  · intro mS hmS
    refine ⟨pbtPolyAt_to_ro (fperm% hmS : (PbtPolyAt polyTmpPtr _ ⋆ _) mS), ?_⟩
    rw [hSplMul]; exact pbtHomPlaneRoAt_lift (fperm% hmS : (_ ⋆ Eq mR) mS) hSplPlRoR
  · intro sr st1 vs1 m1 hWf1 hExt1 hTake1 _ hValRc hRc056 hRc1 hRc2 hRc3
    apply wp_jnz_eq_imm
    · intro h5; fsimp [pbtWpU]
      have hmF := hRc056 (Or.inr (Or.inl h5))
      exact hRetErr _ st1 vs1 m1 (Or.inl rfl) hWf1 hExt1 hTake1
        (fperm% (pbtPolyAt_to_slot_sep (fperm% hmF : (PbtPolyAt polyTmpPtr _ ⋆ _) m1)))
    · intro hNe5; apply wp_jnz_eq_imm
      · intro h6; fsimp [pbtWpU]
        have hmF := hRc056 (Or.inr (Or.inr h6))
        exact hRetErr _ st1 vs1 m1 (Or.inr rfl) hWf1 hExt1 hTake1
          (fperm% (pbtPolyAt_to_slot_sep (fperm% hmF : (PbtPolyAt polyTmpPtr _ ⋆ _) m1)))
      · intro hNe6
        have hSrEq : sr = BitVec.ofNat 64
            (pbtShSplitHom ((planes[(nodes[top.nodeIdx]'hNiLt).planeId]'hSplPidLt).toHomPlane3
              st.limbs)
              (pbtPolyVerts st.limbs verts (pbtWorkToPoly top))).1.toNat := by
          rcases hValRc hSplitVal with h5 | hK
          · exact absurd h5 hNe5
          · exact hK
        have hDecExt := pbt_decode_poly_extends (poly := pbtWorkToPoly top)
          hWf0 hWf1 hExt1 hTake1 hPlIn hVertsIn hTopV.1 hTopV.2.2.2.1 hTopV.2.2.2.2.1
        apply wp_jnz_eq_imm
        · intro hSr1; fsimp [pbtWpU]
          have hBack : (pbtShSplitHom
              ((planes[(nodes[top.nodeIdx]'hNiLt).planeId]'hSplPidLt).toHomPlane3 st.limbs)
              (pbtPolyVerts st.limbs verts (pbtWorkToPoly top))).1 = .back := by
            rw [hSr1] at hSrEq
            cases hK : (pbtShSplitHom _ _).1 <;> simp [hK, PbtSplitKind.toNat] at hSrEq ⊢
          have hm1 := hRc1 hSr1
          obtain ⟨okN, hmN⟩ := pbtWorkItemAt_set_nodeIdx (ni := (nodes[top.nodeIdx]'hNiLt).childNeg)
            hNdRo0.2.2.2.1 (fperm% hm1 : (PbtWorkItemAt _ top ⋆ _) m1)
          rw [← hSpMul] at okN; refine ⟨okN, ?_⟩
          have hS0 := pbtPolyAt_to_slot_sep (fperm% hmN : (PbtPolyAt polyTmpPtr _ ⋆ _) _)
          have hS1 := pbtPolyAt_to_slot_sep (fperm% hS0 : (PbtPolyAt (polyTmpPtr + 64#64) _ ⋆ _) _)
          have hCtx1 := pbt_ctx_close_split3 (fperm% hS1)
          exact hQ (spBv + 1#64) st1 vs1 _ hWf1 hExt1 hTake1
            (fun h => h.elim (fun h1 => absurd h1 hSp1NeErr.1) (fun h2 => absurd h2 hSp1NeErr.2))
            (fun _ => by
              dsimp only; rw [hNdGet, hPlMapGet]; unfold pbtDecodePoly; dsimp only
              rw [pbt_shSplitHom_back_eq hBack]; dsimp only
              refine ⟨{ top with nodeIdx := (nodes[top.nodeIdx]'hNiLt).childNeg }, rfl,
                pbt_work_valid_set_nodeIdx hTake1 hTopV hNdInt.2.2.2.2.1, ?_,
                by rw [hSpMul]; exact sep_eq_to_pred_pbt hRm (fperm% hCtx1)⟩
              unfold pbtDecodeWorkItem; dsimp only [pbtWorkToPoly] at hDecExt ⊢
              simp only [pbtDecodePoly] at hDecExt ⊢
              exact congrArg (fun x => (x, (nodes[top.nodeIdx]'hNiLt).childNeg, top.stage)) hDecExt)
        · intro hNe1; apply wp_jnz_eq_imm
          · intro hSr2; fsimp [pbtWpU]
            have hFront : (pbtShSplitHom
                ((planes[(nodes[top.nodeIdx]'hNiLt).planeId]'hSplPidLt).toHomPlane3 st.limbs)
                (pbtPolyVerts st.limbs verts (pbtWorkToPoly top))).1 = .front := by
              rw [hSr2] at hSrEq
              cases hK : (pbtShSplitHom _ _).1 <;> simp [hK, PbtSplitKind.toNat] at hSrEq ⊢
            have hm1 := hRc2 hSr2
            obtain ⟨okN, hmN⟩ := pbtWorkItemAt_set_nodeIdx (ni :=
              (nodes[top.nodeIdx]'hNiLt).childPos)
              hNdRo0.2.2.2.2.1 (fperm% hm1 : (PbtWorkItemAt _ top ⋆ _) m1)
            rw [← hSpMul] at okN; refine ⟨okN, ?_⟩
            have hS0 := pbtPolyAt_to_slot_sep (fperm% hmN : (PbtPolyAt polyTmpPtr _ ⋆ _) _)
            have hS2 :=
              pbtPolyAt_to_slot_sep (fperm% hS0 : (PbtPolyAt (polyTmpPtr + 128#64) _ ⋆ _) _)
            have hCtx1 := pbt_ctx_close_split3 (fperm% hS2)
            exact hQ (spBv + 1#64) st1 vs1 _ hWf1 hExt1 hTake1
              (fun h => h.elim (fun h1 => absurd h1 hSp1NeErr.1) (fun h2 => absurd h2 hSp1NeErr.2))
              (fun _ => by
                dsimp only; rw [hNdGet, hPlMapGet]; unfold pbtDecodePoly; dsimp only
                rw [pbt_shSplitHom_front_eq hFront]; dsimp only
                refine ⟨{ top with nodeIdx := (nodes[top.nodeIdx]'hNiLt).childPos }, rfl,
                  pbt_work_valid_set_nodeIdx hTake1 hTopV hNdInt.2.2.2.2.2.2.1, ?_,
                  by rw [hSpMul]; exact sep_eq_to_pred_pbt hRm (fperm% hCtx1)⟩
                unfold pbtDecodeWorkItem; dsimp only [pbtWorkToPoly] at hDecExt ⊢
                simp only [pbtDecodePoly] at hDecExt ⊢
                exact congrArg (fun x =>
                  (x, (nodes[top.nodeIdx]'hNiLt).childPos, top.stage)) hDecExt)
          · intro hNe2; apply wp_jnz_eq_imm
            · intro hSr3
              have hBoth :
                (pbtShSplitHom ((planes[(nodes[top.nodeIdx]'hNiLt).planeId]'hSplPidLt).toHomPlane3
                  st.limbs) (pbtPolyVerts st.limbs verts (pbtWorkToPoly top))).1 = .both := by
                rw [hSr3] at hSrEq
                cases hK : (pbtShSplitHom _ _).1 <;> simp [hK, PbtSplitKind.toNat] at hSrEq ⊢
              obtain ⟨negP, posP, hNP1, hNP2, hNP3, hNP4, hPP1, hPP2, hPP3, hPP4, hNLt, hPLt,
                hNVs, hPVs, hNV, hPV, hm1⟩ := hRc3 hSr3
              have hSp2Add : (spBv + 2#64).toNat = spBv.toNat + 2 := by
                rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [pbtMaxCount] at hWCapLe; omega
              have hWCap64 :=
                bv64_ofNat_toNat_pbt (show workCap < 2 ^ 64 by simp [pbtMaxCount] at hWCapLe; omega)
              rw [LeanQbe.T.wp_let_add_eq]; dsimp only [LeanQbe.T.Arg.val, LeanQbe.T.lift2]
              rw [LeanQbe.T.wp_let_cmp_eq, LeanQbe.T.wp_jnz]
              dsimp only [LeanQbe.T.Arg.val, LeanQbe.T.liftCmp, LeanQbe.T.evalBits_ugt_eq]
              constructor
              · intro _; fsimp [pbtWpU]
                have hS0 := pbtPolyAt_to_slot_sep (fperm% hm1 : (PbtPolyAt polyTmpPtr _ ⋆ _) m1)
                have hS1 :=
                  pbtPolyAt_to_slot_sep (fperm% hS0 : (PbtPolyAt (polyTmpPtr + 64#64) _ ⋆ _) m1)
                have hS2 :=
                  pbtPolyAt_to_slot_sep (fperm% hS1 : (PbtPolyAt (polyTmpPtr + 128#64) _ ⋆ _) m1)
                exact hRetErr _ st1 vs1 m1 (Or.inl rfl) hWf1 hExt1 hTake1 (fperm% hS2)
              · intro hFits
                have hSp2Le : spBv.toNat + 2 ≤ workCap := by
                  have := bv64_ult_f hFits; change (spBv + 2#64).toNat ≤ _ at this
                  rw [hSp2Add, hWCap64] at this; exact this
                have hSp2NeErr : spBv + 2#64 ≠ BitVec.ofNat 64 (pbtMaxCount + 1) ∧
                    spBv + 2#64 ≠ BitVec.ofNat 64 (pbtMaxCount + 2) := by
                  constructor <;> intro h <;> have h2 := congrArg BitVec.toNat h
                  · rw [hSp2Add, bv64_ofNat_toNat_pbt (by simp [pbtMaxCount])] at h2; omega
                  · rw [hSp2Add, bv64_ofNat_toNat_pbt (by simp [pbtMaxCount])] at h2; omega
                have hSp1Add : (spBv + (1 : BitVec 64)).toNat = spBv.toNat + 1 :=
                  bv64_add1_toNat_pbt (x := spBv) (by simp [pbtMaxCount] at hWCapLe; omega)
                have hSp1Mul : workPtr + (spBv + (1 : BitVec 64)) * (64 : BitVec 64) =
                    workPtr + BitVec.ofNat 64 (64 * (spBv.toNat + 1)) := by
                  rw [bv64_mul64_pbt, hSp1Add]
                have hSlotSplit : workCap - (spBv.toNat + 1) = (workCap - (spBv.toNat + 2)) +
                  1 := by omega
                have hm1S := hm1; rw [hSlotSplit] at hm1S; simp only [PbtWorkSlots] at hm1S
                have hNxt2 : workPtr + BitVec.ofNat 64 (64 * (spBv.toNat + 1)) + 64#64 =
                    workPtr + BitVec.ofNat 64 (64 * (spBv.toNat + 2)) := by
                  have := bv64_mul_const_add workPtr 64 (spBv.toNat + 1)
                  rwa [show BitVec.ofNat 64 64 = 64#64 from rfl] at this
                rw [hNxt2] at hm1S
                have hm1Sl := pbtWorkItemAt_to_slot_sep (fperm% hm1S : (PbtWorkItemAt _ top ⋆ _) m1)
                let cPos : PbtWorkItemModel :=
                  ⟨posP.planeId, posP.vStart, posP.vCount, posP.srcSolid,
                  posP.faceId, posP.flipped, (nodes[top.nodeIdx]'hNiLt).childPos, top.stage⟩
                let cNeg : PbtWorkItemModel :=
                  ⟨negP.planeId, negP.vStart, negP.vCount, negP.srcSolid,
                  negP.faceId, negP.flipped, (nodes[top.nodeIdx]'hNiLt).childNeg, top.stage⟩
                pbt_step_arith; apply wp_call_of_spec; apply hP2W
                dsimp only [vals, Arg.val, brepPbtPolyToWorkSpec]
                rw [hSpMul, hA2]
                refine ⟨posP, (nodes[top.nodeIdx]'hNiLt).childPos, top.stage, _,
                  hNdRo0.2.2.2.2.1, hWLd.2.2.2.2.2.2.2.1, rfl, rfl, fperm% hm1Sl, ?_⟩
                intro mA hmA
                pbt_step_arith; apply wp_call_of_spec; apply hP2W
                dsimp only [vals, Arg.val, brepPbtPolyToWorkSpec]
                rw [hSp1Mul, hA1]
                refine ⟨negP, (nodes[top.nodeIdx]'hNiLt).childNeg, top.stage, _,
                  hNdRo0.2.2.2.1, hWLd.2.2.2.2.2.2.2.1, rfl, rfl, fperm% hmA, ?_⟩
                intro mB hmB
                rw [LeanQbe.T.wp_let_add_eq]; dsimp only [LeanQbe.T.Arg.val, LeanQbe.T.lift2]
                rw [LeanQbe.T.wp_ret]; dsimp only [LeanQbe.T.vals, LeanQbe.T.Arg.val]
                have hS0 := pbtPolyAt_to_slot_sep (fperm% hmB : (PbtPolyAt polyTmpPtr _ ⋆ _) mB)
                have hS1 := pbtPolyAt_to_slot_sep
                  (fperm% hS0 : (PbtPolyAt (polyTmpPtr + 64#64) _ ⋆ _) mB)
                have hS2 := pbtPolyAt_to_slot_sep
                  (fperm% hS1 : (PbtPolyAt (polyTmpPtr + 128#64) _ ⋆ _) mB)
                have hCtx1 := pbt_ctx_close_split3 (fperm% hS2)
                exact hQ (spBv + 2#64) st1 vs1 _ hWf1 hExt1 hTake1
                  (fun h => h.elim (fun h1 => absurd h1 hSp2NeErr.1)
                    (fun h2 => absurd h2 hSp2NeErr.2))
                  (fun _ => by
                    dsimp only; rw [hNdGet, hPlMapGet]; dsimp only [pbtDecodePoly]
                    cases hRes : pbtShSplitHom
                        ((planes[(nodes[top.nodeIdx]'hNiLt).planeId]'hSplPidLt).toHomPlane3
                          st.limbs)
                        (pbtPolyVerts st.limbs verts (pbtWorkToPoly top)) with
                    | mk kd pr =>
                      rcases pr with ⟨nv, pv⟩
                      have hKd : kd = .both := by simpa [hRes] using hBoth
                      subst hKd; dsimp only at hNVs hPVs ⊢
                      rw [hRes] at hNVs hPVs; dsimp only at hNVs hPVs
                      have ⟨hVP, hVN, hDP, hDN⟩ := pbt_filter_node_both_valid hWf0 hWf1 hExt1
                        hPlIn hTopV hNdInt.2.2.2.2.1 hNdInt.2.2.2.2.2.2.1 hNP1 hNP2 hNP3 hNP4
                        hPP1 hPP2 hPP3 hPP4 hNLt hPLt hNV hPV hRes hNVs hPVs
                      exact ⟨cPos, cNeg, rfl, hSp2Le, hVP, hVN, hDP, hDN,
                        sep_eq_to_pred_pbt hRm (fperm% hCtx1)⟩)
            · intro hNe3; fsimp [pbtWpU]
              have hCop :
                (pbtShSplitHom ((planes[(nodes[top.nodeIdx]'hNiLt).planeId]'hSplPidLt).toHomPlane3
                  st.limbs) (pbtPolyVerts st.limbs verts (pbtWorkToPoly top))).1 = .coplanar := by
                cases hK : (pbtShSplitHom _ _).1
                · rfl
                · rw [hK] at hSrEq; exact absurd hSrEq hNe1
                · rw [hK] at hSrEq; exact absurd hSrEq hNe2
                · rw [hK] at hSrEq; exact absurd hSrEq hNe3
              have hSr0 : sr = 0#64 := by rw [hSrEq, hCop]; rfl
              have hm1 := hRc056 (Or.inl hSr0)
              have hP0Ro := pbtPolyAt_to_ro (fperm% hm1 : (PbtPolyAt polyTmpPtr _ ⋆ _) m1)
              have hP0Pid : loadVal m1 i64 polyTmpPtr = some (BitVec.ofNat 64 top.planeId) :=
                hP0Ro.2.2.2.2.2.2.2.2.1
              obtain ⟨arenaPtr1, Q_ctx, lAr1, hmOpen1, hReCtx⟩ := pbt_ctxSplit_open_arena hWf1
                (fperm% hm1 : (PbtCtxSplitAt ctxPtr polyTmpPtr st1 vs1 vCap evalCap ⋆ _) m1)
              have hTopPlIn1 :=
                pbtHomPlaneInArena_extends hWf0 hWf1 hExt1 (hPlIn _ (List.getElem_mem hTopV.1))
              have hSplPlIn1 := pbtHomPlaneInArena_extends hWf0 hWf1 hExt1 hSplPlIn
              have hTopPlMul : planesPtr + BitVec.ofNat 64 top.planeId * (128 : BitVec 64) =
                  planesPtr + BitVec.ofNat 64 (128 * top.planeId) := by
                rw [bv64_mul128_pbt, bv64_ofNat_toNat_pbt hWLd.1]
              have hTopPlRoR := hPlRoR.2 top.planeId hTopV.1
              have hDotVal : (0 < (planes[top.planeId]'hTopV.1).a.len ∨
                  0 < (planes[top.planeId]'hTopV.1).b.len ∨
                    0 < (planes[top.planeId]'hTopV.1).c.len) ∧
                  (0 < (planes[(nodes[top.nodeIdx]'hNiLt).planeId]'hSplPidLt).a.len ∨
                   0 < (planes[(nodes[top.nodeIdx]'hNiLt).planeId]'hSplPidLt).b.len ∨
                   0 < (planes[(nodes[top.nodeIdx]'hNiLt).planeId]'hSplPidLt).c.len) := by
                have h1 := hTopV.2.1
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hTopV.1,
                  Option.getD_some] at h1
                rw [hSplPlGet] at hNdInt; exact ⟨h1, hNdInt.2.2.2.2.2.2.2⟩
              rw [hA0]; refine ⟨_, lAr1, _, hP0Pid, ?_⟩
              apply wp_call_of_spec; apply hDot; dsimp only [vals, Arg.val, brepPbtPlaneDotSgnSpec]
              refine ⟨st1, planes[top.planeId]'hTopV.1,
                planes[(nodes[top.nodeIdx]'hNiLt).planeId]'hSplPidLt,
                _, hTopPlIn1.1, hSplPlIn1.1, fperm% hmOpen1, ?_, ?_⟩
              · intro mS hmS
                exact ⟨by rw [hTopPlMul]; exact pbtHomPlaneRoAt_lift (fperm% hmS : (_ ⋆
                  Eq mR) mS) hTopPlRoR,
                       by rw [hSplMul]; exact pbtHomPlaneRoAt_lift (fperm% hmS : (_ ⋆
                         Eq mR) mS) hSplPlRoR⟩
              · intro ds st2 m2 hWf2 hE12 hInv2 hm2 _ hVal2
                have hExt02 := pbtArenaExtends_trans hExt1 hE12
                have hmC2 := hReCtx st2 m2 hWf2 hE12 (fperm% hm2)
                fsimp [pbtWpU]; constructor
                · intro _
                  exact hRetErr _ st2 vs1 m2 (Or.inl rfl) hWf2 hExt02 hTake1
                    (fperm% (pbtPolyAt_to_slot_sep (fperm% hmC2 : (PbtPolyAt polyTmpPtr _ ⋆ _) m2)))
                · intro hDsNe3
                  have hDsEq : ds = BitVec.ofInt 64 (pbtIntSign
                      (homPlaneDot ((planes[top.planeId]'hTopV.1).toHomPlane3 st.limbs)
                        ((planes[(nodes[top.nodeIdx]'hNiLt).planeId]'hSplPidLt).toHomPlane3
                          st.limbs))) := by
                    rcases hVal2 hDotVal with h3 | hS
                    · exact absurd h3 hDsNe3
                    · rwa [hTopPlIn1.2, hSplPlIn1.2] at hS
                  apply wp_join_group (ts := [])
                    (P := fun () mlE => m2 = mlE ∧ (ds = 2#64 ∨ ds = 0#64))
                  · rintro _ ⟨⟩ mlE ⟨rfl, _⟩; fsimp [pbtWpU]
                    exact hRetErr _ st2 vs1 m2 (Or.inr rfl) hWf2 hExt02 hTake1
                      (fperm% (pbtPolyAt_to_slot_sep (fperm% hmC2 : (PbtPolyAt polyTmpPtr _ ⋆
                        _) m2)))
                  · intro Je hJe; fsimp [pbtWpU]; constructor
                    · intro h2; exact hJe () m2 ⟨rfl, Or.inl h2⟩
                    · intro _; constructor
                      · intro h0; exact hJe () m2 ⟨rfl, Or.inr h0⟩
                      · intro _
                        have hP0Ro2 :=
                          pbtPolyAt_to_ro (fperm% hmC2 : (PbtPolyAt polyTmpPtr _ ⋆ _) m2)
                        let probeB : Bool :=
                          if top.srcSolid == 0 then (opBv.toNat == 0) else (top.stage == 1)
                        let dotVal :=
                          homPlaneDot ((planes[top.planeId]'hTopV.1).toHomPlane3 st.limbs)
                          ((planes[(nodes[top.nodeIdx]'hNiLt).planeId]'hSplPidLt).toHomPlane3
                            st.limbs)
                        let goB : Bool := if 0 < dotVal then probeB else !probeB
                        apply wp_join_group (ts := [i64])
                          (P := fun (pv, ()) mlP => m2 = mlP ∧ pv = if probeB then 1#64 else 0#64)
                        · rintro _ ⟨pv, ⟨⟩⟩ mlP ⟨rfl, rfl⟩
                          apply wp_join_group (ts := [i64])
                            (P := fun (gv, ()) mlG => m2 = mlG ∧ gv = if goB then 1#64 else 0#64)
                          · rintro _ ⟨gv, ⟨⟩⟩ mlG ⟨rfl, rfl⟩
                            apply wp_join_group (ts := [i64])
                              (P := fun (nv, ()) mlN => m2 = mlN ∧
                                nv = BitVec.ofNat 64 (if goB then
                                  (nodes[top.nodeIdx]'hNiLt).childPos
                                  else (nodes[top.nodeIdx]'hNiLt).childNeg))
                            · rintro _ ⟨nv, ⟨⟩⟩ mlN ⟨rfl, rfl⟩
                              fsimp [pbtWpU]
                              obtain ⟨okN, hmN⟩ := pbtWorkItemAt_set_nodeIdx
                                (ni := if goB then (nodes[top.nodeIdx]'hNiLt).childPos
                                  else (nodes[top.nodeIdx]'hNiLt).childNeg)
                                (by split
                                    · exact hNdRo0.2.2.2.2.1
                                    · exact hNdRo0.2.2.2.1)
                                (fperm% hmC2 : (PbtWorkItemAt _ top ⋆ _) m2)
                              rw [← hSpMul] at okN; refine ⟨okN, ?_⟩
                              have hS0 :=
                                pbtPolyAt_to_slot_sep (fperm% hmN : (PbtPolyAt polyTmpPtr _ ⋆ _) _)
                              have hCtx2 := pbt_ctx_close_split3 (fperm% hS0)
                              rw [← hSpMul] at hCtx2
                              have hDecExt2 := pbt_decode_poly_extends (poly := pbtWorkToPoly top)
                                hWf0 hWf2 hExt02 hTake1 hPlIn hVertsIn hTopV.1 hTopV.2.2.2.1
                                  hTopV.2.2.2.2.1
                              exact hQ (spBv + 1#64) st2 vs1 _ hWf2 hExt02 hTake1
                                (fun h => h.elim (fun h1 => absurd h1 hSp1NeErr.1)
                                  (fun h2 => absurd h2 hSp1NeErr.2))
                                (fun _ => pbt_filter_node_cop_post hRm hTake1 hTopV
                                  hNdInt.2.2.2.2.1 hNdInt.2.2.2.2.2.2.1 hNdGet hPlMapGet hCop
                                  hDecExt2 hSpMul goB rfl (fperm% hCtx2))
                            · intro Jn hJn; fsimp [pbtWpU]; constructor
                              · intro g; exact hJn _ m2 ⟨rfl, by cases h : goB <;> simp [h] at g ⊢⟩
                              · intro g; exact hJn _ m2 ⟨rfl, by cases h : goB <;> simp [h] at g ⊢⟩
                          · intro Jg hJg; fsimp [pbtWpU]; constructor
                            · intro hDsGt
                              have hPos : 0 < dotVal :=
                                (pbt_sh_sgt0_iff dotVal).mp (by rwa [hDsEq] at hDsGt)
                              exact hJg _ m2 ⟨rfl, by dsimp [goB]; simp [hPos]⟩
                            · intro hDsLe
                              have hLe : ¬ 0 < dotVal := fun h => by
                                have hT := (pbt_sh_sgt0_iff dotVal).mpr h
                                rw [← hDsEq] at hT; exact absurd hT (by simpa [hDsLe])
                              exact hJg _ m2 ⟨rfl,
                                by dsimp [goB]; simp [hLe]; cases probeB <;> decide⟩
                        · intro Jp hJp; fsimp [pbtWpU]; rw [hA0]
                          refine ⟨_, hP0Ro2.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩; constructor
                          · intro hSrc0
                            have hS0 : top.srcSolid = 0 := bv64_eq0_nat hWLd.2.2.2.1 hSrc0
                            apply wp_join_group (ts := [i64]) (P :=
                              fun (v, ()) ml' => Jp (v, ()) ml')
                            · rintro _ ⟨v, ⟨⟩⟩ ml' h; fsimp [pbtWpU]; exact h
                            · intro _ hJ1; fsimp [pbtWpU]; constructor
                              · intro hOp0; have hO0 : opBv.toNat = 0 := congrArg BitVec.toNat hOp0
                                exact hJ1 (1#64, ()) m2 (hJp (1#64, ()) m2 ⟨rfl,
                                  by dsimp [probeB]; simp [hS0, hO0]⟩)
                              · intro hOpNe
                                have hONe : opBv.toNat ≠ 0 :=
                                  fun h => hOpNe (BitVec.eq_of_toNat_eq h)
                                exact hJ1 (0#64, ()) m2 (hJp (0#64, ()) m2 ⟨rfl,
                                  by dsimp [probeB]; simp [hS0, hONe]⟩)
                          · intro hSrcNe
                            have hS1 : top.srcSolid = 1 := by
                              have hLe := hTopV.2.2.2.2.2.1
                              have := bv64_ne0_pos hSrcNe; dsimp only [pbtWorkToPoly] at this; omega
                            exact hJp (BitVec.ofNat 64 top.stage, ()) m2 ⟨rfl, by
                              dsimp [probeB]; simp [hS1]
                              have hSL := hTopV.2.2.2.2.2.2.2.2.2.1
                              have : top.stage = 0 ∨ top.stage = 1 := by omega
                              rcases this with hs | hs <;> simp [hs]⟩

#assert_std3 brep_pbt_filter_node_step_wp

private theorem pbt_ctxAt_info {ctxPtr : BitVec 64} {st : PbtArenaState}
    {verts : List PbtHomPtModel} {vCap evalCap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (PbtCtxAt ctxPtr st verts vCap evalCap ⋆ R) m) :
    ∃ vertsPtr : BitVec 64,
      st.Wf ∧ verts.length ≤ pbtMaxCount ∧
      (∀ v ∈ verts, PbtHomPtInArena st v) ∧
      loadVal m i64 (ctxPtr + 8#64) = some vertsPtr ∧
      loadVal m i64 (ctxPtr + 16#64) = some (BitVec.ofNat 64 verts.length) ∧
      ∀ (i : Nat) (hi : i < verts.length),
        PbtHomPtRoAt (vertsPtr + BitVec.ofNat 64 (128 * i)) (verts[i]'hi) m := by
  obtain ⟨m1, m2, hu, hdj, ⟨ptmp, hC⟩, h2⟩ := sep_iff.mp hm
  have h1 : (PbtCtxSplitAt ctxPtr ptmp st verts vCap evalCap ⋆ (PbtPolySlots ptmp 3 ⋆ R)) m :=
    fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, hC, h2⟩)
  obtain ⟨mA, mB, huA, hdjA, ⟨ar, vp, ev, pd, hVL, hVC, _, _, hIn, hArr⟩, hB⟩ := sep_iff.mp h1
  have hFull : (array64 ctxPtr [ar, vp, BitVec.ofNat 64 verts.length, BitVec.ofNat 64 vCap,
      ev, BitVec.ofNat 64 evalCap, ptmp, BitVec.ofNat 64 pd] ⋆ PbtArenaAt ar st ⋆
      PbtHomPtArrayAt vp verts ⋆
      (PbtHomPtSlots (vp + BitVec.ofNat 64 (128 * verts.length)) (vCap - verts.length) ⋆
       PbtNumSlots ev evalCap ⋆ PbtPolySlots ptmp 3 ⋆ R)) m :=
    fperm% (sep_iff.mpr ⟨mA, mB, huA, hdjA, hArr, hB⟩)
  refine ⟨vp, pbtArenaAt_wf (fperm% hFull : (PbtArenaAt ar st ⋆ _) m), by omega, hIn,
    by simpa using loadVal_array64 (i := 1) (by simp) (fperm% hFull : (array64 ctxPtr _ ⋆ _) m),
    by simpa using loadVal_array64 (i := 2) (by simp) (fperm% hFull : (array64 ctxPtr _ ⋆ _) m),
    fun i hi => pbtHomPtArrayAt_ro hi (fperm% hFull : (PbtHomPtArrayAt vp verts ⋆ _) m)⟩

private theorem pbt_take_trans {α : Type} {a b c : List α}
    (h1 : b.take a.length = a) (h2 : c.take b.length = b) : c.take a.length = a := by
  have hL : a.length ≤ b.length := by have := congrArg List.length h1; simp at this; omega
  calc c.take a.length = (c.take b.length).take a.length := by
        rw [List.take_take, Nat.min_eq_left hL]
    _ = b.take a.length := by rw [h2]
    _ = a := h1

private theorem pbt_restore_work_poly_slots {workPtr dstPtr : BitVec 64}
    {workItems : List PbtWorkItemModel} {existing emitted : List PbtPolyModel}
    {workCap outCap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hWLe : workItems.length ≤ workCap) (hOLe : existing.length + emitted.length ≤ outCap)
    (hm : (PbtWorkArrayAt workPtr workItems ⋆
      PbtWorkSlots (workPtr + BitVec.ofNat 64 (64 * workItems.length)) (workCap -
        workItems.length) ⋆
      PbtPolyArrayAt dstPtr (existing ++ emitted) ⋆
      PbtPolySlots (dstPtr + BitVec.ofNat 64 (64 * (existing.length + emitted.length)))
        (outCap - (existing.length + emitted.length)) ⋆ R) m) :
    (PbtWorkSlots workPtr workCap ⋆ PbtPolyArrayAt dstPtr existing ⋆
      PbtPolySlots (dstPtr + BitVec.ofNat 64 (64 * existing.length)) (outCap - existing.length) ⋆
      R) m := by
  have h1 := pbtWorkArrayAt_to_slots workPtr workItems
    (fperm% hm : (PbtWorkArrayAt workPtr workItems ⋆ _) m)
  have h2 : (PbtWorkSlots workPtr (workItems.length + (workCap - workItems.length)) ⋆
      (PbtPolyArrayAt dstPtr (existing ++ emitted) ⋆
       PbtPolySlots (dstPtr + BitVec.ofNat 64 (64 * (existing.length + emitted.length)))
         (outCap - (existing.length + emitted.length)) ⋆ R)) m := by
    rw [pbtWorkSlots_append]; exact fperm% h1
  rw [show workItems.length + (workCap - workItems.length) = workCap by omega,
    pbtPolyArrayAt_append] at h2
  have h3 := pbtPolyArrayAt_to_slots _ emitted
    (fperm% h2 : (PbtPolyArrayAt (dstPtr + BitVec.ofNat 64 (64 * existing.length)) emitted ⋆ _) m)
  have hAddr : dstPtr + BitVec.ofNat 64 (64 * existing.length) +
      BitVec.ofNat 64 (64 * emitted.length) =
      dstPtr + BitVec.ofNat 64 (64 * (existing.length + emitted.length)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mul_add, Nat.add_mod_mod]
  rw [← hAddr] at h3
  have h4 : (PbtPolySlots (dstPtr + BitVec.ofNat 64 (64 * existing.length))
      (emitted.length + (outCap - (existing.length + emitted.length))) ⋆
      (PbtWorkSlots workPtr workCap ⋆ PbtPolyArrayAt dstPtr existing ⋆ R)) m := by
    rw [pbtPolySlots_append]; exact fperm% h3
  rw [show emitted.length + (outCap - (existing.length + emitted.length)) = outCap - existing.length
    by omega] at h4
  exact fperm% h4

private theorem pbt_decode_work_map_extends {s1 s2 : PbtArenaState} {v1 v2 : List PbtHomPtModel}
    {nodes : List PbtBspNodeModel} {planes : List PbtHomPlaneModel} {ws : List PbtWorkItemModel}
    (h1 : s1.Wf) (h2 : s2.Wf) (hE : s1.Extends s2) (hTk : v2.take v1.length = v1)
    (hPl : ∀ pl ∈ planes, PbtHomPlaneInArena s1 pl) (hV : ∀ v ∈ v1, PbtHomPtInArena s1 v)
    (hW : ∀ w ∈ ws, PbtWorkItemValid v1 nodes planes w) :
    ws.map (pbtDecodeWorkItem s2.limbs v2 planes) =
      ws.map (pbtDecodeWorkItem s1.limbs v1 planes) := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp only [List.map_cons]
    have hWv := hW w (by simp)
    have hEq := pbt_decode_poly_extends (poly := pbtWorkToPoly w) h1 h2 hE hTk hPl hV
      hWv.1 hWv.2.2.2.1 hWv.2.2.2.2.1
    rw [ih fun x hx => hW x (by simp [hx])]
    unfold pbtDecodeWorkItem; rw [hEq]

private theorem pbt_decode_poly_map_extends {s1 s2 : PbtArenaState} {v1 v2 : List PbtHomPtModel}
    {planes : List PbtHomPlaneModel} {ps : List PbtPolyModel}
    (h1 : s1.Wf) (h2 : s2.Wf) (hE : s1.Extends s2) (hTk : v2.take v1.length = v1)
    (hPl : ∀ pl ∈ planes, PbtHomPlaneInArena s1 pl) (hV : ∀ v ∈ v1, PbtHomPtInArena s1 v)
    (hP : ∀ p ∈ ps, p.planeId < planes.length ∧ p.vStart ≤ v1.length ∧
      p.vCount ≤ v1.length - p.vStart) :
    ps.map (pbtDecodePoly s2.limbs v2 planes) = ps.map (pbtDecodePoly s1.limbs v1 planes) := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons]
    have hPv := hP p (by simp)
    rw [pbt_decode_poly_extends h1 h2 hE hTk hPl hV hPv.1 hPv.2.1 hPv.2.2,
      ih fun x hx => hP x (by simp [hx])]

private def PbtFilterLoopInv (ctxPtr workPtr outBufPtr dstPtr : BitVec 64)
    (vCap evalCap workCap outCap outPad op : Nat)
    (st0 : PbtArenaState) (verts0 : List PbtHomPtModel)
    (nodes : List PbtBspNodeModel) (planes : List PbtHomPlaneModel)
    (inPoly : PbtPolyModel) (existing : List PbtPolyModel) (mR : Mem 64)
    (n : Nat) (sp : BitVec 64) (ml : Mem 64) : Prop :=
  ∃ (st' : PbtArenaState) (verts' : List PbtHomPtModel)
    (workItems : List PbtWorkItemModel) (emitted : List PbtPolyModel),
    st'.Wf ∧ st0.Extends st' ∧ verts'.take verts0.length = verts0 ∧
    workItems.length = sp.toNat ∧ sp.toNat ≤ workCap ∧
    existing.length + emitted.length ≤ outCap ∧
    (∀ w ∈ workItems, PbtWorkItemValid verts' nodes planes w) ∧
    (∀ p ∈ emitted, p.planeId < planes.length ∧ p.vStart ≤ verts'.length ∧
      p.vCount ≤ verts'.length - p.vStart) ∧
    let planesM := planes.map (PbtHomPlaneModel.toHomPlane3 st0.limbs)
    let stkM := workItems.reverse.map (pbtDecodeWorkItem st'.limbs verts' planes)
    n = pbtWorkStackWeight nodes.length stkM ∧
    pbtFilterWorkAux nodes planesM op (n + 1) stkM
      (emitted.map (pbtDecodePoly st'.limbs verts' planes)) =
      pbtFilterPolyInBsp nodes planesM op (pbtDecodePoly st0.limbs verts0 planes inPoly) ∧
    (PbtCtxAt ctxPtr st' verts' vCap evalCap ⋆
     PbtWorkArrayAt workPtr workItems ⋆
     PbtWorkSlots (workPtr + BitVec.ofNat 64 (64 * sp.toNat)) (workCap - sp.toNat) ⋆
     PbtPolyBufAt outBufPtr dstPtr outCap (existing.length + emitted.length) outPad ⋆
     PbtPolyArrayAt dstPtr (existing ++ emitted) ⋆
     PbtPolySlots (dstPtr + BitVec.ofNat 64 (64 * (existing.length + emitted.length)))
       (outCap - (existing.length + emitted.length)) ⋆ Eq mR) ml

private theorem pbtWorkSlot_init_inPoly {wp inPolyPtr : BitVec 64} {inPoly : PbtPolyModel}
    {R : Mem 64 → Prop} {mR m : Mem 64}
    (hRoR : PbtPolyRoAt inPolyPtr inPoly mR)
    (hm : (PbtWorkSlot wp ⋆ R ⋆ Eq mR) m) :
    let w0 : PbtWorkItemModel := ⟨inPoly.planeId, inPoly.vStart, inPoly.vCount,
      inPoly.srcSolid, inPoly.faceId, inPoly.flipped % 2, 0, 0⟩
    let m1 := storeMem m i64 wp (BitVec.ofNat 64 w0.planeId)
    let m2 := storeMem m1 i64 (wp + 8#64) (BitVec.ofNat 64 w0.vStart)
    let m3 := storeMem m2 i64 (wp + 16#64) (BitVec.ofNat 64 w0.vCount)
    let m4 := storeMem m3 i64 (wp + 24#64) (BitVec.ofNat 64 w0.srcSolid)
    let m5 := storeMem m4 i64 (wp + 32#64) (BitVec.ofNat 64 w0.faceId)
    let m6 := storeMem m5 i64 (wp + 40#64) (BitVec.ofNat 64 w0.flipped)
    let m7 := storeMem m6 i64 (wp + 48#64) 0#64
    let m8 := storeMem m7 i64 (wp + 56#64) 0#64
    storeOk m i64 wp ∧
    loadVal m1 i64 (inPolyPtr + 8#64) = some (BitVec.ofNat 64 inPoly.vStart) ∧
      storeOk m1 i64 (wp + 8#64) ∧
    loadVal m2 i64 (inPolyPtr + 16#64) = some (BitVec.ofNat 64 inPoly.vCount) ∧
      storeOk m2 i64 (wp + 16#64) ∧
    loadVal m3 i64 (inPolyPtr + 24#64) = some (BitVec.ofNat 64 inPoly.srcSolid) ∧
      storeOk m3 i64 (wp + 24#64) ∧
    loadVal m4 i64 (inPolyPtr + 32#64) = some (BitVec.ofNat 64 inPoly.faceId) ∧
      storeOk m4 i64 (wp + 32#64) ∧
    loadVal m5 i64 (inPolyPtr + 40#64) = some (BitVec.ofNat 64 inPoly.flipped) ∧
      storeOk m5 i64 (wp + 40#64) ∧
    storeOk m6 i64 (wp + 48#64) ∧ storeOk m7 i64 (wp + 56#64) ∧
    (PbtWorkItemAt wp w0 ⋆ R ⋆ Eq mR) m8 := by
  obtain ⟨ma, mb, hu, hdj, ⟨ws, hws, harr⟩, hmb⟩ := sep_iff.mp
    (fperm% hm : (PbtWorkSlot wp ⋆ (R ⋆ Eq mR)) m)
  match ws, hws, harr with
  | [w0, w1, w2, w3, w4, w5, w6, w7], _, harr =>
    rw [array64_eight_eq_pbt] at harr
    have hs0 : ((cell64 wp w0 ⋆ cell64 (wp + 8#64) w1 ⋆ cell64 (wp + 16#64) w2 ⋆
        cell64 (wp + 24#64) w3 ⋆ cell64 (wp + 32#64) w4 ⋆ cell64 (wp + 40#64) w5 ⋆
        cell64 (wp + 48#64) w6 ⋆ cell64 (wp + 56#64) w7) ⋆ (R ⋆ Eq mR)) m :=
      sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩
    obtain ⟨ok0, hm1⟩ :=
      store_cell64 (BitVec.ofNat 64 inPoly.planeId) (fperm% hs0 : (cell64 wp w0 ⋆ _) m)
    have hR1 := pbtPolyRoAt_lift (fperm% hm1 : (_ ⋆ Eq mR) _) hRoR
    obtain ⟨ok1, hm2⟩ :=
      store_cell64 (BitVec.ofNat 64 inPoly.vStart) (fperm% hm1 : (cell64 (wp + 8#64) w1 ⋆ _) _)
    have hR2 := pbtPolyRoAt_lift (fperm% hm2 : (_ ⋆ Eq mR) _) hRoR
    obtain ⟨ok2, hm3⟩ :=
      store_cell64 (BitVec.ofNat 64 inPoly.vCount) (fperm% hm2 : (cell64 (wp + 16#64) w2 ⋆ _) _)
    have hR3 := pbtPolyRoAt_lift (fperm% hm3 : (_ ⋆ Eq mR) _) hRoR
    obtain ⟨ok3, hm4⟩ :=
      store_cell64 (BitVec.ofNat 64 inPoly.srcSolid) (fperm% hm3 : (cell64 (wp + 24#64) w3 ⋆ _) _)
    have hR4 := pbtPolyRoAt_lift (fperm% hm4 : (_ ⋆ Eq mR) _) hRoR
    obtain ⟨ok4, hm5⟩ :=
      store_cell64 (BitVec.ofNat 64 inPoly.faceId) (fperm% hm4 : (cell64 (wp + 32#64) w4 ⋆ _) _)
    have hR5 := pbtPolyRoAt_lift (fperm% hm5 : (_ ⋆ Eq mR) _) hRoR
    obtain ⟨ok5, hm6⟩ :=
      store_cell64 (BitVec.ofNat 64 (inPoly.flipped % 2)) (fperm% hm5 : (cell64 (wp + 40#64) w5 ⋆
        _) _)
    obtain ⟨ok6, hm7⟩ := store_cell64 0#64 (fperm% hm6 : (cell64 (wp + 48#64) w6 ⋆ _) _)
    obtain ⟨ok7, hm8⟩ := store_cell64 0#64 (fperm% hm7 : (cell64 (wp + 56#64) w7 ⋆ _) _)
    refine ⟨ok0, hR1.2.2.2.2.2.2.2.2.2.1, ok1, hR2.2.2.2.2.2.2.2.2.2.2.1, ok2,
      hR3.2.2.2.2.2.2.2.2.2.2.2.1, ok3, hR4.2.2.2.2.2.2.2.2.2.2.2.2.1, ok4,
      hR5.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ok5, ok6, ok7, ?_⟩
    have hA : (array64 wp [BitVec.ofNat 64 inPoly.planeId, BitVec.ofNat 64 inPoly.vStart,
        BitVec.ofNat 64 inPoly.vCount, BitVec.ofNat 64 inPoly.srcSolid,
          BitVec.ofNat 64 inPoly.faceId,
        BitVec.ofNat 64 (inPoly.flipped % 2), 0#64, 0#64] ⋆ (R ⋆ Eq mR))
        (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem m
          i64 wp (BitVec.ofNat 64 inPoly.planeId)) i64 (wp + 8#64) (BitVec.ofNat 64 inPoly.vStart))
          i64 (wp + 16#64) (BitVec.ofNat 64 inPoly.vCount)) i64 (wp +
            24#64) (BitVec.ofNat 64 inPoly.srcSolid))
          i64 (wp + 32#64) (BitVec.ofNat 64 inPoly.faceId)) i64 (wp +
            40#64) (BitVec.ofNat 64 (inPoly.flipped % 2)))
          i64 (wp + 48#64) 0#64) i64 (wp + 56#64) 0#64) := by
      rw [array64_eight_eq_pbt]; exact fperm% hm8
    obtain ⟨mA, mB, hu', hdj', hA', hB'⟩ := sep_iff.mp hA
    have hW : (PbtWorkItemAt wp ⟨inPoly.planeId, inPoly.vStart, inPoly.vCount, inPoly.srcSolid,
        inPoly.faceId, inPoly.flipped % 2, 0, 0⟩ ⋆ (R ⋆ Eq mR)) _ :=
      sep_iff.mpr ⟨mA, mB, hu', hdj',
        ⟨hRoR.1, hRoR.2.1, hRoR.2.2.1, hRoR.2.2.2.1, hRoR.2.2.2.2.1,
         Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide),
         by dsimp; decide, by dsimp; decide, hA'⟩, hB'⟩
    exact fperm% hW

private theorem wp_jnz_ne_imm {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {x y : BitVec 64} {t f : Expr Val Cont rs} {m : Mem 64}
    (ht : x ≠ y → wp Γ Q X t m) (hf : x = y → wp Γ Q X f m) :
    wp Γ Q X
      (Expr.let_
        { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
          args := (Arg.var x, Arg.imm y, ()) }
        fun c => Expr.jnz (Arg.var c.1) t f) m := by
  fsimp [pbtWpU]; exact ⟨ht, hf⟩

private def PbtFilterJoinPost (ctxPtr workPtr outBufPtr dstPtr : BitVec 64)
    (vCap evalCap workCap outCap outPad opN : Nat) (st : PbtArenaState)
    (verts : List PbtHomPtModel) (nodes : List PbtBspNodeModel) (planes : List PbtHomPlaneModel)
    (inPoly : PbtPolyModel) (existing : List PbtPolyModel) (rest : List PbtWorkItemModel)
    (mR : Mem 64) (n : Nat) (nxtSp : BitVec 64) (mlN : Mem 64) : Prop :=
  ((nxtSp = BitVec.ofNat 64 (pbtMaxCount + 1) ∨
    nxtSp = BitVec.ofNat 64 (pbtMaxCount + 2)) ∧
    (∃ st2 verts2 em2, st2.Wf ∧ st.Extends st2 ∧
      verts2.take verts.length = verts ∧
      existing.length + em2.length ≤ outCap ∧
      (PbtCtxAt ctxPtr st2 verts2 vCap evalCap ⋆
       PbtWorkArrayAt workPtr rest ⋆
       PbtWorkSlots (workPtr + BitVec.ofNat 64 (64 * rest.length)) (workCap - rest.length) ⋆
       PbtPolyBufAt outBufPtr dstPtr outCap (existing.length + em2.length) outPad ⋆
       PbtPolyArrayAt dstPtr (existing ++ em2) ⋆
       PbtPolySlots (dstPtr + BitVec.ofNat 64 (64 * (existing.length + em2.length)))
         (outCap - (existing.length + em2.length)) ⋆ Eq mR) mlN)) ∨
  (nxtSp.toNat ≤ pbtMaxCount ∧
   ∃ n', n' < n ∧
     PbtFilterLoopInv ctxPtr workPtr outBufPtr dstPtr vCap evalCap workCap
       outCap outPad opN st verts nodes planes inPoly existing mR n' nxtSp mlN)

private theorem pbt_filter_leaf_branch_join
    {ctxPtr workPtr outBufPtr dstPtr : BitVec 64}
    {vCap evalCap workCap outCap outPad n : Nat}
    {opBv sp rcL : BitVec 64}
    {st st' : PbtArenaState} {verts verts' : List PbtHomPtModel}
    {nodes : List PbtBspNodeModel} {planes : List PbtHomPlaneModel}
    {inPoly : PbtPolyModel} {existing emitted : List PbtPolyModel}
    {rest : List PbtWorkItemModel} {top : PbtWorkItemModel}
    {mR mL : Mem 64} {hNiLt : top.nodeIdx < nodes.length}
    (hWCapLe : workCap ≤ pbtMaxCount) (hBspWf : PbtBspFlatWf nodes planes)
    (hBspWfSimple : ∀ (i : Nat) (hi : i < nodes.length),
      (nodes[i]'hi).isLeaf = 1 ∨
      (i < (nodes[i]'hi).childNeg ∧ (nodes[i]'hi).childNeg < nodes.length ∧
       i < (nodes[i]'hi).childPos ∧ (nodes[i]'hi).childPos < nodes.length))
    (hWf' : st'.Wf) (hExt' : st.Extends st') (hTake' : verts'.take verts.length = verts)
    (hSpPos : 0 < sp.toNat) (hSpLe : sp.toNat ≤ workCap)
    (hSp1 : (sp - (1 : BitVec 64)).toNat = sp.toNat - 1)
    (hRestLen : rest.length = sp.toNat - 1)
    (hEmLe : existing.length + emitted.length ≤ outCap)
    (hTopV : PbtWorkItemValid verts' nodes planes top)
    (hRestV : ∀ w ∈ rest, PbtWorkItemValid verts' nodes planes w)
    (hEmValid : ∀ p ∈ emitted,
      p.planeId < planes.length ∧ p.vStart ≤ verts'.length ∧ p.vCount ≤ verts'.length - p.vStart)
    (hLeaf1 : (nodes[top.nodeIdx]'hNiLt).isLeaf = 1)
    (hNEq : pbtWorkItemWeight nodes.length (pbtDecodeWorkItem st'.limbs verts' planes top).2.1
        (pbtDecodeWorkItem st'.limbs verts' planes top).2.2 +
        pbtWorkStackWeight nodes.length
          (rest.reverse.map (pbtDecodeWorkItem st'.limbs verts' planes)) = n)
    (hAuxEq : pbtFilterWorkAux nodes (planes.map (PbtHomPlaneModel.toHomPlane3 st.limbs))
        opBv.toNat (n + 1)
        ((pbtDecodePoly st'.limbs verts' planes (pbtWorkToPoly top), top.nodeIdx, top.stage) ::
         rest.reverse.map (pbtDecodeWorkItem st'.limbs verts' planes))
        (emitted.map (pbtDecodePoly st'.limbs verts' planes)) =
      pbtFilterPolyInBsp nodes (planes.map (PbtHomPlaneModel.toHomPlane3 st.limbs)) opBv.toNat
        (pbtDecodePoly st.limbs verts planes inPoly))
    (hCapL : rcL = BitVec.ofNat 64 (pbtMaxCount + 1) →
      (PbtWorkSlot (workPtr + BitVec.ofNat 64 (64 * (sp - (1 : BitVec 64)).toNat)) ⋆
       PbtPolyBufAt outBufPtr dstPtr outCap (existing ++ emitted).length outPad ⋆
       PbtPolyArrayAt dstPtr (existing ++ emitted) ⋆
       PbtPolySlots (dstPtr + BitVec.ofNat 64 (64 * (existing ++ emitted).length))
         (outCap - (existing ++ emitted).length) ⋆
       (PbtCtxAt ctxPtr st' verts' vCap evalCap ⋆
        (PbtWorkArrayAt workPtr rest ⋆
         (PbtWorkSlots (workPtr + BitVec.ofNat 64 (64 * ((sp - (1 : BitVec 64)).toNat + 1)))
            (workCap - ((sp - (1 : BitVec 64)).toNat + 1)) ⋆ Eq mR)))) mL)
    (hOkL : rcL ≠ BitVec.ofNat 64 (pbtMaxCount + 1) →
      if top.srcSolid = 0 then
        let keep : Bool := if opBv.toNat = 1 then (nodes[top.nodeIdx]'hNiLt).solid == 1
          else (nodes[top.nodeIdx]'hNiLt).solid == 0
        let em : List PbtPolyModel := if keep then [pbtWorkToPoly top] else []
        rcL = sp - (1 : BitVec 64) ∧ (existing ++ emitted).length + em.length ≤ outCap ∧
        (PbtWorkSlot (workPtr + BitVec.ofNat 64 (64 * (sp - (1 : BitVec 64)).toNat)) ⋆
         PbtPolyBufAt outBufPtr dstPtr outCap ((existing ++ emitted).length + em.length) outPad ⋆
         PbtPolyArrayAt dstPtr ((existing ++ emitted) ++ em) ⋆
         PbtPolySlots (dstPtr + BitVec.ofNat 64 (64 * ((existing ++ emitted).length + em.length)))
           (outCap - ((existing ++ emitted).length + em.length)) ⋆
         (PbtCtxAt ctxPtr st' verts' vCap evalCap ⋆
          (PbtWorkArrayAt workPtr rest ⋆
           (PbtWorkSlots (workPtr + BitVec.ofNat 64 (64 * ((sp - (1 : BitVec 64)).toNat + 1)))
              (workCap - ((sp - (1 : BitVec 64)).toNat + 1)) ⋆ Eq mR)))) mL
      else
        let want : Nat := if opBv.toNat = 0 then 0 else 1
        if (nodes[top.nodeIdx]'hNiLt).solid = want then
          if top.stage = 0 then
            let nxt : PbtWorkItemModel := { top with nodeIdx := 0, stage := 1 }
            rcL = (sp - (1 : BitVec 64)) + 1#64 ∧
            (PbtWorkItemAt (workPtr + BitVec.ofNat 64 (64 * (sp - (1 : BitVec 64)).toNat)) nxt ⋆
             PbtPolyBufAt outBufPtr dstPtr outCap (existing ++ emitted).length outPad ⋆
             PbtPolyArrayAt dstPtr (existing ++ emitted) ⋆
             PbtPolySlots (dstPtr + BitVec.ofNat 64 (64 * (existing ++ emitted).length))
               (outCap - (existing ++ emitted).length) ⋆
             (PbtCtxAt ctxPtr st' verts' vCap evalCap ⋆
              (PbtWorkArrayAt workPtr rest ⋆
               (PbtWorkSlots (workPtr + BitVec.ofNat 64 (64 * ((sp - (1 : BitVec 64)).toNat + 1)))
                  (workCap - ((sp - (1 : BitVec 64)).toNat + 1)) ⋆ Eq mR)))) mL
          else
            let flp := if opBv.toNat = 2 then 1 - top.flipped else top.flipped
            let em : List PbtPolyModel := [{ pbtWorkToPoly top with flipped := flp }]
            rcL = sp - (1 : BitVec 64) ∧ (existing ++ emitted).length + em.length ≤ outCap ∧
            (PbtWorkSlot (workPtr + BitVec.ofNat 64 (64 * (sp - (1 : BitVec 64)).toNat)) ⋆
             PbtPolyBufAt outBufPtr dstPtr outCap ((existing ++ emitted).length +
               em.length) outPad ⋆
             PbtPolyArrayAt dstPtr ((existing ++ emitted) ++ em) ⋆
             PbtPolySlots (dstPtr + BitVec.ofNat 64 (64 * ((existing ++ emitted).length +
               em.length)))
               (outCap - ((existing ++ emitted).length + em.length)) ⋆
             (PbtCtxAt ctxPtr st' verts' vCap evalCap ⋆
              (PbtWorkArrayAt workPtr rest ⋆
               (PbtWorkSlots (workPtr + BitVec.ofNat 64 (64 * ((sp - (1 : BitVec 64)).toNat + 1)))
                  (workCap - ((sp - (1 : BitVec 64)).toNat + 1)) ⋆ Eq mR)))) mL
        else
          rcL = sp - (1 : BitVec 64) ∧
          (PbtWorkSlot (workPtr + BitVec.ofNat 64 (64 * (sp - (1 : BitVec 64)).toNat)) ⋆
           PbtPolyBufAt outBufPtr dstPtr outCap (existing ++ emitted).length outPad ⋆
           PbtPolyArrayAt dstPtr (existing ++ emitted) ⋆
           PbtPolySlots (dstPtr + BitVec.ofNat 64 (64 * (existing ++ emitted).length))
             (outCap - (existing ++ emitted).length) ⋆
           (PbtCtxAt ctxPtr st' verts' vCap evalCap ⋆
            (PbtWorkArrayAt workPtr rest ⋆
             (PbtWorkSlots (workPtr + BitVec.ofNat 64 (64 * ((sp - (1 : BitVec 64)).toNat + 1)))
                (workCap - ((sp - (1 : BitVec 64)).toNat + 1)) ⋆ Eq mR)))) mL) :
    PbtFilterJoinPost ctxPtr workPtr outBufPtr dstPtr vCap evalCap workCap outCap outPad
      opBv.toNat st verts nodes planes inPoly existing rest mR n rcL mL := by
  by_cases hIsCap : rcL = BitVec.ofNat 64 (pbtMaxCount + 1)
  · left; refine ⟨Or.inl hIsCap, st', verts', emitted, hWf', hExt', hTake', hEmLe, ?_⟩
    have hmCap := hCapL hIsCap
    have hRej := pbt_work_rejoin_slot (sp := (sp - (1 : BitVec 64)).toNat) (by omega)
      (fperm% hmCap : (PbtWorkSlot _ ⋆ PbtWorkSlots _ _ ⋆ _) mL)
    rw [hSp1, ← hRestLen] at hRej
    simp only [List.length_append] at hRej; exact fperm% hRej
  · right; have hStep := hOkL hIsCap
    have hNdGet : nodes.getD top.nodeIdx default = nodes[top.nodeIdx]'hNiLt := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hNiLt, Option.getD_some]
    rw [pbtFilterWorkAux_succ, hNdGet] at hAuxEq
    have hPosW := pbtWorkItemWeight_pos nodes.length top.nodeIdx top.stage
    have hRestStkOk : ∀ it ∈ rest.reverse.map (pbtDecodeWorkItem st'.limbs verts' planes),
        it.2.1 < nodes.length ∧ it.2.2 ≤ 1 := by
      intro it hit; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hit
      have hWv := hRestV w (List.mem_reverse.mp hw)
      exact ⟨hWv.2.2.2.2.2.2.2.2.1, hWv.2.2.2.2.2.2.2.2.2.1⟩
    by_cases hS0 : top.srcSolid = 0
    · simp only [hS0, ↓reduceIte] at hStep
      rcases hStep with ⟨rfl, hEL2, hmL2⟩
      let keepB := if opBv.toNat = 1 then (nodes[top.nodeIdx]'hNiLt).solid == 1
        else (nodes[top.nodeIdx]'hNiLt).solid == 0
      let em1 : List PbtPolyModel := if keepB then [pbtWorkToPoly top] else []
      refine ⟨by omega, pbtWorkStackWeight nodes.length
        (rest.reverse.map (pbtDecodeWorkItem st'.limbs verts' planes)),
        by dsimp only [pbtDecodeWorkItem] at hNEq; omega,
        st', verts', rest, emitted ++ em1, hWf', hExt', hTake',
        by omega, by omega,
        by simp only [List.length_append] at hEL2 ⊢; dsimp only [em1, keepB] at hEL2 ⊢; omega,
        hRestV,
        fun p hp => by
          simp only [List.mem_append] at hp; rcases hp with hp | hp
          · exact hEmValid p hp
          · dsimp [em1] at hp; split at hp
            · simp at hp; subst hp; exact ⟨hTopV.1, hTopV.2.2.2.1, hTopV.2.2.2.2.1⟩
            · simp at hp,
        rfl, ?_, ?_⟩
      · rw [← hAuxEq]
        have hTopSrc :
            (pbtDecodePoly st'.limbs verts' planes (pbtWorkToPoly top)).srcSolid =
            top.srcSolid := rfl
        simp only [hLeaf1, beq_self_eq_true, ↓reduceIte, hTopSrc, hS0]
        have hKe : (if (opBv.toNat == 1) = true then (nodes[top.nodeIdx]'hNiLt).solid == 1
            else (nodes[top.nodeIdx]'hNiLt).solid == 0) = keepB := by
          dsimp [keepB]; by_cases h1 : opBv.toNat = 1 <;> simp [h1]
        rw [hKe]
        have hEmMap : (emitted ++ em1).map (pbtDecodePoly st'.limbs verts' planes) =
            if keepB = true then emitted.map (pbtDecodePoly st'.limbs verts' planes) ++
              [pbtDecodePoly st'.limbs verts' planes (pbtWorkToPoly top)]
            else emitted.map (pbtDecodePoly st'.limbs verts' planes) := by
          dsimp [em1]; cases keepB <;> simp
        rw [hEmMap]
        apply pbtFilterWorkAux_ge_weight nodes _ opBv.toNat hBspWfSimple _ _ _ _ _
          (Nat.le_refl _) hRestStkOk
        · omega
        · dsimp only [pbtDecodeWorkItem] at hNEq; omega
      · have hM := pbt_work_rejoin_slot (sp := (sp - (1 : BitVec 64)).toNat) (by omega)
          (fperm% hmL2 : (PbtWorkSlot _ ⋆ PbtWorkSlots _ _ ⋆ _) mL)
        simp only [List.length_append, List.append_assoc, Nat.add_assoc] at hM ⊢
        exact fperm% hM
    · simp only [hS0, ↓reduceIte] at hStep
      by_cases hW : (nodes[top.nodeIdx]'hNiLt).solid = if opBv.toNat = 0 then 0 else 1
      · simp only [hW, ↓reduceIte] at hStep
        by_cases hStg0 : top.stage = 0
        · simp only [hStg0, ↓reduceIte] at hStep
          rcases hStep with ⟨rfl, hmL2⟩
          let nxt : PbtWorkItemModel := { top with nodeIdx := 0, stage := 1 }
          have hNxtV : PbtWorkItemValid verts' nodes planes nxt :=
            ⟨hTopV.1, hTopV.2.1, hTopV.2.2.1, hTopV.2.2.2.1, hTopV.2.2.2.2.1,
             hTopV.2.2.2.2.2.1, hTopV.2.2.2.2.2.2.1, hTopV.2.2.2.2.2.2.2.1,
             hBspWf.1, by dsimp [nxt]; decide, hTopV.2.2.2.2.2.2.2.2.2.2⟩
          have hDrop := pbtWorkItemWeight_stage_lt nodes.length top.nodeIdx
          have hSp1Back : (sp - (1 : BitVec 64)) + 1#64 = sp := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, hSp1, BitVec.toNat_ofNat]; simp; omega
          have hRevNxt : (rest ++ [nxt]).reverse.map (pbtDecodeWorkItem st'.limbs verts' planes) =
              (pbtDecodePoly st'.limbs verts' planes (pbtWorkToPoly top), 0, 1) ::
              rest.reverse.map (pbtDecodeWorkItem st'.limbs verts' planes) := by
            simp [List.reverse_append, pbtDecodeWorkItem, nxt, pbtWorkToPoly]
          have hW'Lt : pbtWorkStackWeight nodes.length
              ((rest ++ [nxt]).reverse.map (pbtDecodeWorkItem st'.limbs verts' planes)) < n := by
            rw [hRevNxt, pbtWorkStackWeight_cons]
            dsimp only [pbtDecodeWorkItem] at hNEq ⊢; rw [hStg0] at hNEq; omega
          refine ⟨by rw [hSp1Back]; omega, _, hW'Lt, st', verts', rest ++ [nxt], emitted,
            hWf', hExt', hTake', by rw [hSp1Back]; simp [hRestLen]; omega,
            by rw [hSp1Back]; omega, hEmLe,
            fun w hw => by
              simp only [List.mem_append, List.mem_singleton] at hw
              rcases hw with hw | rfl; exact hRestV w hw; exact hNxtV,
            hEmValid, rfl, ?_, ?_⟩
          · rw [← hAuxEq]
            have hS0F : (top.srcSolid == 0) = false := beq_false_of_ne hS0
            have hWT : ((nodes[top.nodeIdx]'hNiLt).solid ==
                (if (opBv.toNat == 0) = true then 0 else 1)) = true := by
              by_cases h0 : opBv.toNat = 0 <;> simp [h0, hW]
            simp only [hLeaf1, beq_self_eq_true, ↓reduceIte,
              pbtDecodePoly, pbtWorkToPoly, hS0F, Bool.false_eq_true, hWT, hStg0]
            rw [hRevNxt]
            apply pbtFilterWorkAux_ge_weight nodes _ opBv.toNat hBspWfSimple _ _ _ _ _
              (Nat.le_refl _) (fun it hit => by
                simp only [List.mem_cons] at hit
                rcases hit with rfl | hit
                · exact ⟨hBspWf.1, Nat.le_refl 1⟩
                · exact hRestStkOk it hit)
            · rw [← hRevNxt]; omega
            · rw [← hRevNxt]; omega
          · rw [hSp1Back, pbtWorkArrayAt_snoc, hRestLen, ← hSp1]
            have hNxtSp : (sp - (1 : BitVec 64)).toNat + 1 = sp.toNat := by omega
            rw [hNxtSp] at hmL2; simp only [List.length_append] at hmL2
            exact fperm% hmL2
        · simp only [hStg0, ↓reduceIte] at hStep
          rcases hStep with ⟨rfl, hEL2, hmL2⟩
          let flp := if opBv.toNat = 2 then 1 - top.flipped else top.flipped
          let em1 : PbtPolyModel := { pbtWorkToPoly top with flipped := flp }
          refine ⟨by omega, pbtWorkStackWeight nodes.length
            (rest.reverse.map (pbtDecodeWorkItem st'.limbs verts' planes)),
            by dsimp only [pbtDecodeWorkItem] at hNEq; omega,
            st', verts', rest, emitted ++ [em1], hWf', hExt', hTake',
            by omega, by omega, by simp at hEL2 ⊢; omega, hRestV,
            fun p hp => by
              simp only [List.mem_append, List.mem_singleton] at hp
              rcases hp with hp | rfl; exact hEmValid p hp
              exact ⟨hTopV.1, hTopV.2.2.2.1, hTopV.2.2.2.2.1⟩,
            rfl, ?_, ?_⟩
          · rw [← hAuxEq]
            have hTopSrc :
                (pbtDecodePoly st'.limbs verts' planes (pbtWorkToPoly top)).srcSolid =
                top.srcSolid := rfl
            have hS0F : (top.srcSolid == 0) = false := beq_false_of_ne hS0
            have hWT : ((nodes[top.nodeIdx]'hNiLt).solid ==
                (if (opBv.toNat == 0) = true then 0 else 1)) = true := by
              by_cases h0 : opBv.toNat = 0 <;> simp [h0, hW]
            have hStgF : (top.stage == 0) = false := beq_false_of_ne hStg0
            simp only [hLeaf1, beq_self_eq_true, ↓reduceIte, hTopSrc,
              hS0F, Bool.false_eq_true, hWT, hStgF, List.map_append, List.map_singleton]
            have hFlpEq : pbtDecodePoly st'.limbs verts' planes em1 =
                (if (opBv.toNat == 2) = true then
                  { pbtDecodePoly st'.limbs verts' planes (pbtWorkToPoly top) with
                    flipped := !(pbtDecodePoly st'.limbs verts' planes
                      (pbtWorkToPoly top)).flipped }
                else pbtDecodePoly st'.limbs verts' planes (pbtWorkToPoly top)) := by
              have hFL := hTopV.2.2.2.2.2.2.2.1
              unfold pbtDecodePoly pbtWorkToPoly; dsimp only [em1, flp]
              by_cases h2 : opBv.toNat = 2
              · simp only [h2, beq_self_eq_true, ↓reduceIte]
                congr 1; by_cases hf : top.flipped = 0
                · simp [hf]
                · simp [show top.flipped = 1 by omega]
              · have h2F : (opBv.toNat == 2) = false := beq_false_of_ne h2
                simp [h2, h2F, pbtWorkToPoly]
            rw [hFlpEq]
            apply pbtFilterWorkAux_ge_weight nodes _ opBv.toNat hBspWfSimple _ _ _ _ _
              (Nat.le_refl _) hRestStkOk
            · omega
            · dsimp only [pbtDecodeWorkItem] at hNEq; omega
          · have hM := pbt_work_rejoin_slot (sp := (sp - (1 : BitVec 64)).toNat) (by omega)
              (fperm% hmL2 : (PbtWorkSlot _ ⋆ PbtWorkSlots _ _ ⋆ _) mL)
            simp only [List.length_append, List.append_assoc, Nat.add_assoc] at hM ⊢
            exact fperm% hM
      · simp only [hW, ↓reduceIte] at hStep
        rcases hStep with ⟨rfl, hmL2⟩
        refine ⟨by omega, pbtWorkStackWeight nodes.length
          (rest.reverse.map (pbtDecodeWorkItem st'.limbs verts' planes)),
          by dsimp only [pbtDecodeWorkItem] at hNEq; omega,
          st', verts', rest, emitted, hWf', hExt', hTake',
          by omega, by omega, hEmLe, hRestV, hEmValid, rfl, ?_, ?_⟩
        · rw [← hAuxEq]
          have hS0F : (top.srcSolid == 0) = false := beq_false_of_ne hS0
          have hWF : ((nodes[top.nodeIdx]'hNiLt).solid ==
              (if (opBv.toNat == 0) = true then 0 else 1)) = false := by
            by_cases h0 : opBv.toNat = 0
            · simp only [h0, beq_self_eq_true, ↓reduceIte]
              exact beq_false_of_ne (by simpa [h0] using hW)
            · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
              exact beq_false_of_ne (by simpa [h0] using hW)
          simp only [hLeaf1, beq_self_eq_true, ↓reduceIte,
            pbtDecodePoly, pbtWorkToPoly, hS0F, Bool.false_eq_true, hWF]
          apply pbtFilterWorkAux_ge_weight nodes _ opBv.toNat hBspWfSimple _ _ _ _ _
            (Nat.le_refl _) hRestStkOk
          · omega
          · dsimp only [pbtDecodeWorkItem] at hNEq; omega
        · have hM := pbt_work_rejoin_slot (sp := (sp - (1 : BitVec 64)).toNat) (by omega)
            (fperm% hmL2 : (PbtWorkSlot _ ⋆ PbtWorkSlots _ _ ⋆ _) mL)
          simp only [List.length_append] at hM; exact fperm% hM

private theorem pbt_filter_node_branch_join
    {ctxPtr workPtr outBufPtr dstPtr : BitVec 64}
    {vCap evalCap workCap outCap outPad n : Nat}
    {opBv sp rcN : BitVec 64}
    {st st' st2 : PbtArenaState} {verts verts' verts2 : List PbtHomPtModel}
    {nodes : List PbtBspNodeModel} {planes : List PbtHomPlaneModel}
    {inPoly : PbtPolyModel} {existing emitted : List PbtPolyModel}
    {rest : List PbtWorkItemModel} {top : PbtWorkItemModel}
    {mR m2 : Mem 64} {hNiLt : top.nodeIdx < nodes.length}
    (hWCapLe : workCap ≤ pbtMaxCount) (hBspWf : PbtBspFlatWf nodes planes)
    (hBspWfSimple : ∀ (i : Nat) (hi : i < nodes.length),
      (nodes[i]'hi).isLeaf = 1 ∨
      (i < (nodes[i]'hi).childNeg ∧ (nodes[i]'hi).childNeg < nodes.length ∧
       i < (nodes[i]'hi).childPos ∧ (nodes[i]'hi).childPos < nodes.length))
    (hWf' : st'.Wf) (hWf2 : st2.Wf) (hE2 : st'.Extends st2) (hExt02 : st.Extends st2)
    (hTk2 : verts2.take verts'.length = verts') (hTk02 : verts2.take verts.length = verts)
    (hPlIn' : ∀ pl ∈ planes, PbtHomPlaneInArena st' pl)
    (hVertsIn' : ∀ v ∈ verts', PbtHomPtInArena st' v)
    (hPlanesMEq : planes.map (PbtHomPlaneModel.toHomPlane3 st'.limbs) =
      planes.map (PbtHomPlaneModel.toHomPlane3 st.limbs))
    (hSpPos : 0 < sp.toNat) (hSpLe : sp.toNat ≤ workCap)
    (hSp1 : (sp - (1 : BitVec 64)).toNat = sp.toNat - 1)
    (hRestLen : rest.length = sp.toNat - 1)
    (hEmLe : existing.length + emitted.length ≤ outCap)
    (hTopV : PbtWorkItemValid verts' nodes planes top)
    (hRestV : ∀ w ∈ rest, PbtWorkItemValid verts' nodes planes w)
    (hEmValid : ∀ p ∈ emitted,
      p.planeId < planes.length ∧ p.vStart ≤ verts'.length ∧ p.vCount ≤ verts'.length - p.vStart)
    (hNotLeaf0 : (nodes[top.nodeIdx]'hNiLt).isLeaf = 0)
    (hNEq : pbtWorkItemWeight nodes.length (pbtDecodeWorkItem st'.limbs verts' planes top).2.1
        (pbtDecodeWorkItem st'.limbs verts' planes top).2.2 +
        pbtWorkStackWeight nodes.length
          (rest.reverse.map (pbtDecodeWorkItem st'.limbs verts' planes)) = n)
    (hAuxEq : pbtFilterWorkAux nodes (planes.map (PbtHomPlaneModel.toHomPlane3 st.limbs))
        opBv.toNat (n + 1)
        ((pbtDecodePoly st'.limbs verts' planes (pbtWorkToPoly top), top.nodeIdx, top.stage) ::
         rest.reverse.map (pbtDecodeWorkItem st'.limbs verts' planes))
        (emitted.map (pbtDecodePoly st'.limbs verts' planes)) =
      pbtFilterPolyInBsp nodes (planes.map (PbtHomPlaneModel.toHomPlane3 st.limbs)) opBv.toNat
        (pbtDecodePoly st.limbs verts planes inPoly))
    (hErrN : rcN = BitVec.ofNat 64 (pbtMaxCount + 1) ∨
        rcN = BitVec.ofNat 64 (pbtMaxCount + 2) →
      (PbtCtxAt ctxPtr st2 verts2 vCap evalCap ⋆
       PbtWorkSlots (workPtr + BitVec.ofNat 64 (64 * (sp - (1 : BitVec 64)).toNat))
         (workCap - (sp - (1 : BitVec 64)).toNat) ⋆
       (PbtWorkArrayAt workPtr rest ⋆
        (PbtPolyBufAt outBufPtr dstPtr outCap (existing.length + emitted.length) outPad ⋆
         (PbtPolyArrayAt dstPtr (existing ++ emitted) ⋆
          (PbtPolySlots (dstPtr + BitVec.ofNat 64 (64 * (existing.length + emitted.length)))
             (outCap - (existing.length + emitted.length)) ⋆ Eq mR))))) m2)
    (hOkN : rcN ≠ BitVec.ofNat 64 (pbtMaxCount + 1) ∧
        rcN ≠ BitVec.ofNat 64 (pbtMaxCount + 2) →
      let nd := nodes.getD top.nodeIdx default
      let planesM := planes.map (PbtHomPlaneModel.toHomPlane3 st'.limbs)
      let curM := pbtDecodePoly st'.limbs verts' planes (pbtWorkToPoly top)
      let splPl := planesM.getD nd.planeId default
      match pbtShSplitHom splPl curM.verts with
      | (.back, negVs, _) =>
          ∃ c0 : PbtWorkItemModel,
            rcN = (sp - (1 : BitVec 64)) + 1#64 ∧ PbtWorkItemValid verts2 nodes planes c0 ∧
            pbtDecodeWorkItem st2.limbs verts2 planes c0 =
              ({ curM with verts := negVs }, nd.childNeg, top.stage) ∧
            (PbtCtxAt ctxPtr st2 verts2 vCap evalCap ⋆
             PbtWorkItemAt (workPtr + BitVec.ofNat 64 (64 * (sp - (1 : BitVec 64)).toNat)) c0 ⋆
             PbtWorkSlots (workPtr + BitVec.ofNat 64 (64 * ((sp - (1 : BitVec 64)).toNat + 1)))
               (workCap - ((sp - (1 : BitVec 64)).toNat + 1)) ⋆
             (PbtWorkArrayAt workPtr rest ⋆
              (PbtPolyBufAt outBufPtr dstPtr outCap (existing.length + emitted.length) outPad ⋆
               (PbtPolyArrayAt dstPtr (existing ++ emitted) ⋆
                (PbtPolySlots (dstPtr + BitVec.ofNat 64 (64 * (existing.length + emitted.length)))
                   (outCap - (existing.length + emitted.length)) ⋆ Eq mR))))) m2
      | (.front, _, posVs) =>
          ∃ c0 : PbtWorkItemModel,
            rcN = (sp - (1 : BitVec 64)) + 1#64 ∧ PbtWorkItemValid verts2 nodes planes c0 ∧
            pbtDecodeWorkItem st2.limbs verts2 planes c0 =
              ({ curM with verts := posVs }, nd.childPos, top.stage) ∧
            (PbtCtxAt ctxPtr st2 verts2 vCap evalCap ⋆
             PbtWorkItemAt (workPtr + BitVec.ofNat 64 (64 * (sp - (1 : BitVec 64)).toNat)) c0 ⋆
             PbtWorkSlots (workPtr + BitVec.ofNat 64 (64 * ((sp - (1 : BitVec 64)).toNat + 1)))
               (workCap - ((sp - (1 : BitVec 64)).toNat + 1)) ⋆
             (PbtWorkArrayAt workPtr rest ⋆
              (PbtPolyBufAt outBufPtr dstPtr outCap (existing.length + emitted.length) outPad ⋆
               (PbtPolyArrayAt dstPtr (existing ++ emitted) ⋆
                (PbtPolySlots (dstPtr + BitVec.ofNat 64 (64 * (existing.length + emitted.length)))
                   (outCap - (existing.length + emitted.length)) ⋆ Eq mR))))) m2
      | (.both, negVs, posVs) =>
          ∃ (cPos cNeg : PbtWorkItemModel),
            rcN = (sp - (1 : BitVec 64)) + 2#64 ∧ (sp - (1 : BitVec 64)).toNat + 2 ≤ workCap ∧
            PbtWorkItemValid verts2 nodes planes cPos ∧
            PbtWorkItemValid verts2 nodes planes cNeg ∧
            pbtDecodeWorkItem st2.limbs verts2 planes cPos =
              ({ curM with verts := posVs }, nd.childPos, top.stage) ∧
            pbtDecodeWorkItem st2.limbs verts2 planes cNeg =
              ({ curM with verts := negVs }, nd.childNeg, top.stage) ∧
            (PbtCtxAt ctxPtr st2 verts2 vCap evalCap ⋆
             PbtWorkItemAt (workPtr + BitVec.ofNat 64 (64 * (sp - (1 : BitVec 64)).toNat)) cPos ⋆
             PbtWorkItemAt (workPtr + BitVec.ofNat 64 (64 * ((sp - (1 : BitVec 64)).toNat + 1)))
               cNeg ⋆
             PbtWorkSlots (workPtr + BitVec.ofNat 64 (64 * ((sp - (1 : BitVec 64)).toNat + 2)))
               (workCap - ((sp - (1 : BitVec 64)).toNat + 2)) ⋆
             (PbtWorkArrayAt workPtr rest ⋆
              (PbtPolyBufAt outBufPtr dstPtr outCap (existing.length + emitted.length) outPad ⋆
               (PbtPolyArrayAt dstPtr (existing ++ emitted) ⋆
                (PbtPolySlots (dstPtr + BitVec.ofNat 64 (64 * (existing.length + emitted.length)))
                   (outCap - (existing.length + emitted.length)) ⋆ Eq mR))))) m2
      | (.coplanar, _, _) =>
          let ds := homPlaneDot curM.plane splPl
          let probePos := if curM.srcSolid == 0 then (opBv.toNat == 0) else (top.stage == 1)
          let goPos := if 0 < ds then probePos else !probePos
          let nxt := if goPos then nd.childPos else nd.childNeg
          ∃ c0 : PbtWorkItemModel,
            rcN = (sp - (1 : BitVec 64)) + 1#64 ∧ PbtWorkItemValid verts2 nodes planes c0 ∧
            pbtDecodeWorkItem st2.limbs verts2 planes c0 = (curM, nxt, top.stage) ∧
            (PbtCtxAt ctxPtr st2 verts2 vCap evalCap ⋆
             PbtWorkItemAt (workPtr + BitVec.ofNat 64 (64 * (sp - (1 : BitVec 64)).toNat)) c0 ⋆
             PbtWorkSlots (workPtr + BitVec.ofNat 64 (64 * ((sp - (1 : BitVec 64)).toNat + 1)))
               (workCap - ((sp - (1 : BitVec 64)).toNat + 1)) ⋆
             (PbtWorkArrayAt workPtr rest ⋆
              (PbtPolyBufAt outBufPtr dstPtr outCap (existing.length + emitted.length) outPad ⋆
               (PbtPolyArrayAt dstPtr (existing ++ emitted) ⋆
                (PbtPolySlots (dstPtr + BitVec.ofNat 64 (64 * (existing.length + emitted.length)))
                   (outCap - (existing.length + emitted.length)) ⋆ Eq mR))))) m2) :
    PbtFilterJoinPost ctxPtr workPtr outBufPtr dstPtr vCap evalCap workCap outCap outPad
      opBv.toNat st verts nodes planes inPoly existing rest mR n rcN m2 := by
  by_cases hIsErr : rcN = BitVec.ofNat 64 (pbtMaxCount + 1) ∨
      rcN = BitVec.ofNat 64 (pbtMaxCount + 2)
  · left; refine ⟨hIsErr, st2, verts2, emitted, hWf2, hExt02, hTk02, hEmLe, ?_⟩
    have hmE := hErrN hIsErr; rw [hSp1, ← hRestLen] at hmE; exact fperm% hmE
  · right
    have hNdGet : nodes.getD top.nodeIdx default = nodes[top.nodeIdx]'hNiLt := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hNiLt, Option.getD_some]
    have hNotE : rcN ≠ BitVec.ofNat 64 (pbtMaxCount + 1) ∧
        rcN ≠ BitVec.ofNat 64 (pbtMaxCount + 2) :=
      ⟨fun h => hIsErr (Or.inl h), fun h => hIsErr (Or.inr h)⟩
    have hStep := hOkN hNotE
    rw [hNdGet, hPlanesMEq] at hStep
    have hInt : top.nodeIdx < (nodes[top.nodeIdx]'hNiLt).childNeg ∧
        (nodes[top.nodeIdx]'hNiLt).childNeg < nodes.length ∧
        top.nodeIdx < (nodes[top.nodeIdx]'hNiLt).childPos ∧
        (nodes[top.nodeIdx]'hNiLt).childPos < nodes.length := by
      rcases hBspWf.2.2.2 top.nodeIdx hNiLt with hL | hI
      · omega
      · exact ⟨hI.2.2.2.1, hI.2.2.2.2.1, hI.2.2.2.2.2.1, hI.2.2.2.2.2.2.1⟩
    have hRestExt := pbt_decode_work_map_extends hWf' hWf2 hE2 hTk2 hPlIn'
      hVertsIn' (fun w hw => hRestV w (List.mem_reverse.mp hw))
    have hEmExt := pbt_decode_poly_map_extends hWf' hWf2 hE2 hTk2 hPlIn' hVertsIn' hEmValid
    have hRestV2 : ∀ w ∈ rest, PbtWorkItemValid verts2 nodes planes w :=
      fun w hw => pbt_work_valid_extends hTk2 (hRestV w hw)
    have hEmV2 : ∀ p ∈ emitted, p.planeId < planes.length ∧
        p.vStart ≤ verts2.length ∧ p.vCount ≤ verts2.length - p.vStart := by
      have hVL2 : verts'.length ≤ verts2.length := by
        have := congrArg List.length hTk2; simp at this; omega
      intro p hp; have := hEmValid p hp; exact ⟨this.1, by omega, by omega⟩
    have hRestStkOk : ∀ it ∈ rest.reverse.map (pbtDecodeWorkItem st2.limbs verts2 planes),
        it.2.1 < nodes.length ∧ it.2.2 ≤ 1 := by
      intro it hit; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hit
      have hWv := hRestV2 w (List.mem_reverse.mp hw)
      exact ⟨hWv.2.2.2.2.2.2.2.2.1, hWv.2.2.2.2.2.2.2.2.2.1⟩
    have hSp1Back : (sp - (1 : BitVec 64)) + 1#64 = sp := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, hSp1, BitVec.toNat_ofNat]; simp; omega
    rw [pbtFilterWorkAux_succ, hNdGet] at hAuxEq
    have hNotLBeq : ((nodes[top.nodeIdx]'hNiLt).isLeaf == 1) = false := by simp [hNotLeaf0]
    cases hSpRes : pbtShSplitHom
        ((planes.map (PbtHomPlaneModel.toHomPlane3 st.limbs)).getD
          (nodes[top.nodeIdx]'hNiLt).planeId default)
        (pbtDecodePoly st'.limbs verts' planes (pbtWorkToPoly top)).verts with
    | mk kd pr =>
      rcases pr with ⟨nv, pv⟩
      dsimp only at hStep
      rw [hSpRes] at hStep
      cases kd with
      | back =>
        obtain ⟨c0, rfl, hC0V, hC0Dec, hm2⟩ := hStep
        have hRev : (rest ++ [c0]).reverse.map (pbtDecodeWorkItem st2.limbs verts2 planes) =
            ({ pbtDecodePoly st'.limbs verts' planes (pbtWorkToPoly top) with verts := nv },
              (nodes[top.nodeIdx]'hNiLt).childNeg, top.stage) ::
            rest.reverse.map (pbtDecodeWorkItem st'.limbs verts' planes) := by
          rw [List.reverse_append]; simp [hC0Dec, hRestExt]
        have hM := pbtWorkItemWeight_mono_idx (stage := top.stage) hInt.1 hInt.2.1
        have hW'Lt : pbtWorkStackWeight nodes.length
            ((rest ++ [c0]).reverse.map (pbtDecodeWorkItem st2.limbs verts2 planes)) < n := by
          rw [hRev, pbtWorkStackWeight_cons]; dsimp only [pbtDecodeWorkItem] at hNEq ⊢; omega
        refine ⟨by rw [hSp1Back]; omega, _, hW'Lt, st2, verts2, rest ++ [c0], emitted,
          hWf2, hExt02, hTk02, by rw [hSp1Back]; simp [hRestLen]; omega,
          by rw [hSp1Back]; omega, hEmLe,
          fun w hw => by
            simp only [List.mem_append, List.mem_singleton] at hw
            rcases hw with hw | rfl; exact hRestV2 w hw; exact hC0V,
          hEmV2, rfl, ?_, ?_⟩
        · rw [← hAuxEq]
          simp only [hNotLBeq, Bool.false_eq_true, ↓reduceIte, hSpRes]
          rw [hRev, hEmExt]
          apply pbtFilterWorkAux_ge_weight nodes _ opBv.toNat hBspWfSimple
          · exact Nat.le_refl _
          · intro it hit; simp only [List.mem_cons] at hit; rcases hit with rfl | hit
            · exact ⟨hInt.2.1, hTopV.2.2.2.2.2.2.2.2.2.1⟩
            · rw [← hRestExt] at hit; exact hRestStkOk it hit
          · rw [← hRev]; omega
          · rw [← hRev]; omega
        · rw [hSp1Back, pbtWorkArrayAt_snoc, hRestLen, ← hSp1]
          have hNxtSp : (sp - (1 : BitVec 64)).toNat + 1 = sp.toNat := by omega
          rw [hNxtSp] at hm2; exact fperm% hm2
      | front =>
        obtain ⟨c0, rfl, hC0V, hC0Dec, hm2⟩ := hStep
        have hRev : (rest ++ [c0]).reverse.map (pbtDecodeWorkItem st2.limbs verts2 planes) =
            ({ pbtDecodePoly st'.limbs verts' planes (pbtWorkToPoly top) with verts := pv },
              (nodes[top.nodeIdx]'hNiLt).childPos, top.stage) ::
            rest.reverse.map (pbtDecodeWorkItem st'.limbs verts' planes) := by
          rw [List.reverse_append]; simp [hC0Dec, hRestExt]
        have hM := pbtWorkItemWeight_mono_idx (stage := top.stage) hInt.2.2.1 hInt.2.2.2
        have hW'Lt : pbtWorkStackWeight nodes.length
            ((rest ++ [c0]).reverse.map (pbtDecodeWorkItem st2.limbs verts2 planes)) < n := by
          rw [hRev, pbtWorkStackWeight_cons]; dsimp only [pbtDecodeWorkItem] at hNEq ⊢; omega
        refine ⟨by rw [hSp1Back]; omega, _, hW'Lt, st2, verts2, rest ++ [c0], emitted,
          hWf2, hExt02, hTk02, by rw [hSp1Back]; simp [hRestLen]; omega,
          by rw [hSp1Back]; omega, hEmLe,
          fun w hw => by
            simp only [List.mem_append, List.mem_singleton] at hw
            rcases hw with hw | rfl; exact hRestV2 w hw; exact hC0V,
          hEmV2, rfl, ?_, ?_⟩
        · rw [← hAuxEq]
          simp only [hNotLBeq, Bool.false_eq_true, ↓reduceIte, hSpRes]
          rw [hRev, hEmExt]
          apply pbtFilterWorkAux_ge_weight nodes _ opBv.toNat hBspWfSimple
          · exact Nat.le_refl _
          · intro it hit; simp only [List.mem_cons] at hit; rcases hit with rfl | hit
            · exact ⟨hInt.2.2.2, hTopV.2.2.2.2.2.2.2.2.2.1⟩
            · rw [← hRestExt] at hit; exact hRestStkOk it hit
          · rw [← hRev]; omega
          · rw [← hRev]; omega
        · rw [hSp1Back, pbtWorkArrayAt_snoc, hRestLen, ← hSp1]
          have hNxtSp : (sp - (1 : BitVec 64)).toNat + 1 = sp.toNat := by omega
          rw [hNxtSp] at hm2; exact fperm% hm2
      | both =>
        obtain ⟨cPos, cNeg, rfl, hSp2Le, hCPV, hCNV, hCPDec, hCNDec, hm2⟩ := hStep
        have hSp2Nat : ((sp - (1 : BitVec 64)) + 2#64).toNat =
            (sp - (1 : BitVec 64)).toNat + 2 := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [pbtMaxCount] at hWCapLe; omega
        have hRev : (rest ++ [cPos, cNeg]).reverse.map (pbtDecodeWorkItem st2.limbs verts2 planes) =
            ({ pbtDecodePoly st'.limbs verts' planes (pbtWorkToPoly top) with verts := nv },
              (nodes[top.nodeIdx]'hNiLt).childNeg, top.stage) ::
            ({ pbtDecodePoly st'.limbs verts' planes (pbtWorkToPoly top) with verts := pv },
              (nodes[top.nodeIdx]'hNiLt).childPos, top.stage) ::
            rest.reverse.map (pbtDecodeWorkItem st'.limbs verts' planes) := by
          rw [List.reverse_append]; simp [hCNDec, hCPDec, hRestExt]
        have hS :=
          pbtWorkItemWeight_split_lt (stage := top.stage) hInt.1 hInt.2.1 hInt.2.2.1 hInt.2.2.2
        have hW'Lt : pbtWorkStackWeight nodes.length
            ((rest ++ [cPos, cNeg]).reverse.map (pbtDecodeWorkItem st2.limbs verts2 planes)) < n :=
              by
          rw [hRev, pbtWorkStackWeight_cons, pbtWorkStackWeight_cons]
          dsimp only [pbtDecodeWorkItem] at hNEq ⊢; omega
        refine ⟨by omega, _, hW'Lt, st2, verts2, rest ++ [cPos, cNeg], emitted,
          hWf2, hExt02, hTk02,
          by rw [List.length_append, List.length_cons, List.length_cons,
              List.length_nil, hRestLen, hSp2Nat, hSp1],
          by omega, hEmLe,
          fun w hw => by
            simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hw
            rcases hw with hw | rfl | rfl; exact hRestV2 w hw; exact hCPV; exact hCNV,
          hEmV2, rfl, ?_, ?_⟩
        · rw [← hAuxEq]
          simp only [hNotLBeq, Bool.false_eq_true, ↓reduceIte, hSpRes]
          rw [hRev, hEmExt]
          apply pbtFilterWorkAux_ge_weight nodes _ opBv.toNat hBspWfSimple
          · exact Nat.le_refl _
          · intro it hit; simp only [List.mem_cons] at hit; rcases hit with rfl | rfl | hit
            · exact ⟨hInt.2.1, hTopV.2.2.2.2.2.2.2.2.2.1⟩
            · exact ⟨hInt.2.2.2, hTopV.2.2.2.2.2.2.2.2.2.1⟩
            · rw [← hRestExt] at hit; exact hRestStkOk it hit
          · rw [← hRev]; omega
          · rw [← hRev]; omega
        · have hApp2 : rest ++ [cPos, cNeg] = (rest ++ [cPos]) ++ [cNeg] := by simp
          rw [hApp2, pbtWorkArrayAt_snoc, pbtWorkArrayAt_snoc]
          simp only [List.length_append, List.length_singleton, hRestLen, hSp2Nat, ← hSp1]
          exact fperm% hm2
      | coplanar =>
        obtain ⟨c0, rfl, hC0V, hC0Dec, hm2⟩ := hStep
        let ds := homPlaneDot (pbtDecodePoly st'.limbs verts' planes (pbtWorkToPoly top)).plane
          ((planes.map (PbtHomPlaneModel.toHomPlane3 st.limbs)).getD
            (nodes[top.nodeIdx]'hNiLt).planeId default)
        let probePos := if (pbtDecodePoly st'.limbs verts' planes (pbtWorkToPoly top)).srcSolid == 0
          then (opBv.toNat == 0) else (top.stage == 1)
        let goPos := if 0 < ds then probePos else !probePos
        let nxt := if goPos then (nodes[top.nodeIdx]'hNiLt).childPos
          else (nodes[top.nodeIdx]'hNiLt).childNeg
        have hRev : (rest ++ [c0]).reverse.map (pbtDecodeWorkItem st2.limbs verts2 planes) =
            (pbtDecodePoly st'.limbs verts' planes (pbtWorkToPoly top), nxt, top.stage) ::
            rest.reverse.map (pbtDecodeWorkItem st'.limbs verts' planes) := by
          rw [List.reverse_append]; simp [hC0Dec, hRestExt, nxt, goPos, probePos, ds]
        have hNxtBd : top.nodeIdx < nxt ∧ nxt < nodes.length := by
          dsimp [nxt]; cases goPos; exact ⟨hInt.1, hInt.2.1⟩; exact ⟨hInt.2.2.1, hInt.2.2.2⟩
        have hM := pbtWorkItemWeight_mono_idx (stage := top.stage) hNxtBd.1 hNxtBd.2
        have hW'Lt : pbtWorkStackWeight nodes.length
            ((rest ++ [c0]).reverse.map (pbtDecodeWorkItem st2.limbs verts2 planes)) < n := by
          rw [hRev, pbtWorkStackWeight_cons]; dsimp only [pbtDecodeWorkItem] at hNEq ⊢; omega
        refine ⟨by rw [hSp1Back]; omega, _, hW'Lt, st2, verts2, rest ++ [c0], emitted,
          hWf2, hExt02, hTk02, by rw [hSp1Back]; simp [hRestLen]; omega,
          by rw [hSp1Back]; omega, hEmLe,
          fun w hw => by
            simp only [List.mem_append, List.mem_singleton] at hw
            rcases hw with hw | rfl; exact hRestV2 w hw; exact hC0V,
          hEmV2, rfl, ?_, ?_⟩
        · rw [← hAuxEq]
          simp only [hNotLBeq, Bool.false_eq_true, ↓reduceIte, hSpRes]
          rw [hRev, hEmExt]
          apply pbtFilterWorkAux_ge_weight nodes _ opBv.toNat hBspWfSimple
          · exact Nat.le_refl _
          · intro it hit; simp only [List.mem_cons] at hit; rcases hit with rfl | hit
            · exact ⟨hNxtBd.2, hTopV.2.2.2.2.2.2.2.2.2.1⟩
            · rw [← hRestExt] at hit; exact hRestStkOk it hit
          · rw [← hRev]; omega
          · rw [← hRev]; omega
        · rw [hSp1Back, pbtWorkArrayAt_snoc, hRestLen, ← hSp1]
          have hNxtSp : (sp - (1 : BitVec 64)).toNat + 1 = sp.toNat := by omega
          rw [hNxtSp] at hm2; exact fperm% hm2

private theorem pbt_filter_pop_prep {ctxPtr workPtr outBufPtr dstPtr nodesPtr : BitVec 64}
    {vCap evalCap workCap outCap outPad : Nat} {sp : BitVec 64}
    {st st' : PbtArenaState} {verts' : List PbtHomPtModel}
    {nodes : List PbtBspNodeModel} {planes : List PbtHomPlaneModel}
    {existing emitted : List PbtPolyModel} {workItems : List PbtWorkItemModel}
    {mR ml : Mem 64}
    (hWf0 : st.Wf) (hWf' : st'.Wf) (hExt' : st.Extends st')
    (hPlIn : ∀ pl ∈ planes, PbtHomPlaneInArena st pl)
    (hSpPos : 0 < sp.toNat) (hWLen : workItems.length = sp.toNat) (hSpLe : sp.toNat ≤ workCap)
    (hWValid : ∀ w ∈ workItems, PbtWorkItemValid verts' nodes planes w)
    (hNdRoR : PbtBspNodeRoArrayAt nodesPtr nodes mR)
    (hmL : (PbtCtxAt ctxPtr st' verts' vCap evalCap ⋆
      PbtWorkArrayAt workPtr workItems ⋆
      PbtWorkSlots (workPtr + BitVec.ofNat 64 (64 * sp.toNat)) (workCap - sp.toNat) ⋆
      PbtPolyBufAt outBufPtr dstPtr outCap (existing.length + emitted.length) outPad ⋆
      PbtPolyArrayAt dstPtr (existing ++ emitted) ⋆
      PbtPolySlots (dstPtr + BitVec.ofNat 64 (64 * (existing.length + emitted.length)))
        (outCap - (existing.length + emitted.length)) ⋆ Eq mR) ml) :
    ∃ (rest : List PbtWorkItemModel) (top : PbtWorkItemModel) (hNiLt : top.nodeIdx < nodes.length),
      (sp - (1 : BitVec 64)).toNat = sp.toNat - 1 ∧
      (sp - (1 : BitVec 64)).toNat < workCap ∧
      rest.length = sp.toNat - 1 ∧
      PbtWorkItemValid verts' nodes planes top ∧
      (∀ w ∈ rest, PbtWorkItemValid verts' nodes planes w) ∧
      workItems.reverse.map (pbtDecodeWorkItem st'.limbs verts' planes) =
        pbtDecodeWorkItem st'.limbs verts' planes top ::
        rest.reverse.map (pbtDecodeWorkItem st'.limbs verts' planes) ∧
      (∀ pl ∈ planes, PbtHomPlaneInArena st' pl) ∧
      (∀ v ∈ verts', PbtHomPtInArena st' v) ∧
      planes.map (PbtHomPlaneModel.toHomPlane3 st'.limbs) =
        planes.map (PbtHomPlaneModel.toHomPlane3 st.limbs) ∧
      (nodes[top.nodeIdx]'hNiLt).isLeaf < 2 ^ 64 ∧
      nodesPtr + BitVec.ofNat 64 top.nodeIdx * (64 : BitVec 64) =
        nodesPtr + BitVec.ofNat 64 (64 * top.nodeIdx) ∧
      loadVal ml i64 (workPtr + (sp - (1 : BitVec 64)) * (64 : BitVec 64) + 48#64) =
        some (BitVec.ofNat 64 top.nodeIdx) ∧
      loadVal ml i64 (nodesPtr + BitVec.ofNat 64 top.nodeIdx * (64 : BitVec 64)) =
        some (BitVec.ofNat 64 (nodes[top.nodeIdx]'hNiLt).isLeaf) ∧
      (PbtCtxAt ctxPtr st' verts' vCap evalCap ⋆
       PbtWorkArrayAt workPtr rest ⋆
       PbtWorkItemAt (workPtr + BitVec.ofNat 64 (64 * (sp - (1 : BitVec 64)).toNat)) top ⋆
       PbtWorkSlots (workPtr + BitVec.ofNat 64 (64 * ((sp - (1 : BitVec 64)).toNat + 1)))
         (workCap - ((sp - (1 : BitVec 64)).toNat + 1)) ⋆
       PbtPolyBufAt outBufPtr dstPtr outCap (existing.length + emitted.length) outPad ⋆
       PbtPolyArrayAt dstPtr (existing ++ emitted) ⋆
       PbtPolySlots (dstPtr + BitVec.ofNat 64 (64 * (existing.length + emitted.length)))
         (outCap - (existing.length + emitted.length)) ⋆ Eq mR) ml := by
  have hSp1 : (sp - (1 : BitVec 64)).toNat = sp.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; simp
  have hNeNil : workItems ≠ [] := by intro h; simp [h] at hWLen; omega
  let rest := workItems.dropLast
  let top := workItems.getLast hNeNil
  have hWSplit : workItems = rest ++ [top] := list_dropLast_append_getLast workItems hNeNil
  have hRestLen : rest.length = sp.toNat - 1 := by simp [rest, hWLen]
  have hTopV : PbtWorkItemValid verts' nodes planes top := hWValid top (List.getLast_mem hNeNil)
  have hRestV : ∀ w ∈ rest, PbtWorkItemValid verts' nodes planes w :=
    fun w hw => hWValid w (by rw [hWSplit]; simp [hw])
  have hmSplit : (PbtCtxAt ctxPtr st' verts' vCap evalCap ⋆ PbtWorkArrayAt workPtr rest ⋆
      PbtWorkItemAt (workPtr + BitVec.ofNat 64 (64 * (sp - (1 : BitVec 64)).toNat)) top ⋆
      PbtWorkSlots (workPtr + BitVec.ofNat 64 (64 * ((sp - (1 : BitVec 64)).toNat + 1)))
        (workCap - ((sp - (1 : BitVec 64)).toNat + 1)) ⋆
      PbtPolyBufAt outBufPtr dstPtr outCap (existing.length + emitted.length) outPad ⋆
      PbtPolyArrayAt dstPtr (existing ++ emitted) ⋆
      PbtPolySlots (dstPtr + BitVec.ofNat 64 (64 * (existing.length + emitted.length)))
        (outCap - (existing.length + emitted.length)) ⋆ Eq mR) ml := by
    rw [hWSplit, pbtWorkArrayAt_snoc, hRestLen] at hmL
    rw [show (sp - (1 : BitVec 64)).toNat + 1 = sp.toNat by omega, hSp1]; exact fperm% hmL
  have hTopLd := pbtWorkItemAt_loads (fperm% hmSplit : (PbtWorkItemAt _ top ⋆ _) ml)
  have lNidx := hTopLd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [← bv64_mul64_pbt workPtr (sp - (1 : BitVec 64))] at lNidx
  have hNiLt : top.nodeIdx < nodes.length := hTopV.2.2.2.2.2.2.2.2.1
  have hNdRo := pbtBspNodeRoAt_lift (fperm% hmSplit : (_ ⋆ Eq mR) ml) (hNdRoR.2 top.nodeIdx hNiLt)
  have hNdMul : nodesPtr + BitVec.ofNat 64 top.nodeIdx * (64 : BitVec 64) =
      nodesPtr + BitVec.ofNat 64 (64 * top.nodeIdx) := by
    rw [bv64_mul64_pbt, bv64_ofNat_toNat_pbt hTopLd.2.2.2.2.2.2.1]
  have lIsLeaf := hNdRo.2.2.2.2.2.2.2.2.1; rw [← hNdMul] at lIsLeaf
  have ⟨_, _, _, hVertsIn', _, _, _⟩ :=
    pbt_ctxAt_info (fperm% hmSplit : (PbtCtxAt ctxPtr st' verts' vCap evalCap ⋆ _) ml)
  refine ⟨rest, top, hNiLt, hSp1, by omega, hRestLen, hTopV, hRestV,
    by rw [hWSplit, List.reverse_append]; simp,
    fun pl hpl => (pbtHomPlaneInArena_extends hWf0 hWf' hExt' (hPlIn pl hpl)).1, hVertsIn',
    by apply List.ext_getElem (by simp); intro idx hi _; simp only [List.getElem_map]
       simp at hi
       exact (pbtHomPlaneInArena_extends hWf0 hWf' hExt' (hPlIn _ (List.getElem_mem hi))).2,
    hNdRo.1, hNdMul, lNidx, lIsLeaf, hmSplit⟩

private theorem pbt_bv64_and1_ofNat {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n &&& (1 : BitVec 64)) = BitVec.ofNat 64 (n % 2) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofNat 64 n &&& (1 : BitVec 64)).toNat = (BitVec.ofNat 64 n).toNat % 2 :=
    bv64_and1_toNat _
  rw [h1, bv64_ofNat_toNat_pbt hn, bv64_ofNat_toNat_pbt (by omega)]

public theorem brep_pbt_filter_poly_in_bsp_wp (Γ : Env)
    (hCheck : Γ.Has "brep_pbt_check_bsp_wf" brepPbtCheckBspWfSpec)
    (hLeaf : Γ.Has "brep_pbt_filter_leaf_step" brepPbtFilterLeafStepSpec)
    (hNode : Γ.Has "brep_pbt_filter_node_step" brepPbtFilterNodeStepSpec) :
    ∀ xs m Q X, brepPbtFilterPolyInBspSpec xs m Q X →
      Func.wp Γ brep_pbt_filter_poly_in_bsp.body xs m Q X := by
  dsimp [brep_pbt_filter_poly_in_bsp]
  rintro ⟨ctxPtr, bspPtr, inPolyPtr, opBv, outBufPtr, ⟨⟩⟩ m Q X
    ⟨st, verts, vCap, evalCap, workPtr, dstPtr, workCap, outCap, outPad, nodes, planes,
     inPoly, existing, R, hExLe, hOCapLe, hPlIn, hm0, hRoR, hQ⟩
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
    (fperm% hm0 : ((PbtCtxAt ctxPtr st verts vCap evalCap ⋆ PbtWorkSlots workPtr workCap ⋆
      PbtPolyBufAt outBufPtr dstPtr outCap existing.length outPad ⋆ PbtPolyArrayAt dstPtr existing ⋆
      PbtPolySlots _ _) ⋆ R) m)
  have hmEq0 : (PbtCtxAt ctxPtr st verts vCap evalCap ⋆ PbtWorkSlots workPtr workCap ⋆
      PbtPolyBufAt outBufPtr dstPtr outCap existing.length outPad ⋆ PbtPolyArrayAt dstPtr existing ⋆
      PbtPolySlots (dstPtr + BitVec.ofNat 64 (64 * existing.length)) (outCap - existing.length) ⋆
      Eq mR) m := fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  obtain ⟨hBspR, hInPolyRoR⟩ := hRoR mR hRm
  obtain ⟨nodesPtr, planesPtr, hWCapLe, lNodes, lNNodes, lPlanes, lNPlanes, lWork, lWCap,
    hNdRoR, hPlRoR⟩ := hBspR
  obtain ⟨vertsPtr, hWf0, hVLenLe, hVertsIn, lVerts, lVLen, hVRoAll⟩ :=
    pbt_ctxAt_info (fperm% hmEq0 : (PbtCtxAt ctxPtr st verts vCap evalCap ⋆ _) m)
  have hInRo0 := pbtPolyRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hInPolyRoR
  have hEqLift : (Eq mR ⋆ _) m := fperm% hmEq0
  have ⟨hBspL_nodes, hBspL_nnodes, hBspL_planes, hBspL_nplanes, hBspL_work, hBspL_wcap⟩ :=
    (⟨loadVal_frame hEqLift lNodes, loadVal_frame hEqLift lNNodes, loadVal_frame hEqLift lPlanes,
      loadVal_frame hEqLift lNPlanes, loadVal_frame hEqLift lWork,
      loadVal_frame hEqLift lWCap⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  have hBLd0 := pbtPolyBufAt_loads (fperm% hmEq0 : (PbtPolyBufAt outBufPtr _ _ _ _ ⋆ _) m)
  have hRet6 : (¬ (opBv.toNat ≤ 2 ∧ inPoly.srcSolid ≤ 1 ∧ PbtBspFlatWf nodes planes ∧
      inPoly.planeId < planes.length ∧
      (let pl := planes.getD inPoly.planeId default; 0 < pl.a.len ∨ 0 < pl.b.len ∨ 0 < pl.c.len) ∧
      3 ≤ inPoly.vCount ∧ inPoly.vStart ≤ verts.length ∧
        inPoly.vCount ≤ verts.length - inPoly.vStart ∧
      ∀ k, k < inPoly.vCount →
        let v := verts.getD (inPoly.vStart + k) default; 0 < v.w.len ∧ v.w.neg = 0)) →
      Q (6#64, ()) m := fun hInv =>
    hQ 6#64 st verts m (Or.inr (Or.inr rfl)) hWf0 (pbtArenaExtends_refl st) (by simp)
      (fun _ => rfl) (fun h => absurd h (by decide)) (fun _ => hm0)
  have hSrc64 := bv64_ofNat_toNat_pbt hInRo0.2.2.2.1
  have hPid64 := bv64_ofNat_toNat_pbt hInRo0.1
  have hVs64 := bv64_ofNat_toNat_pbt hInRo0.2.1
  have hVc64 := bv64_ofNat_toNat_pbt hInRo0.2.2.1
  have hVL64 :=
    bv64_ofNat_toNat_pbt (show verts.length < 2 ^ 64 by simp [pbtMaxCount] at hVLenLe; omega)
  have hNP64 := bv64_ofNat_toNat_pbt (show planes.length < 2 ^ 64 by have := hPlRoR.1; omega)
  unfold Func.wp brep_pbt_filter_poly_in_bsp_body
  rw [LeanQbe.T.wp_let_cmp_eq, LeanQbe.T.wp_jnz]
  dsimp only [LeanQbe.T.Arg.val, LeanQbe.T.liftCmp, LeanQbe.T.evalBits_ugt_eq]; constructor
  · intro hGt; fsimp [pbtWpU]; have := bv64_ult_t hGt; simp at this; exact hRet6 fun hv => by omega
  · intro hLeOp; have hOpLe : opBv.toNat ≤ 2 := by have := bv64_ult_f hLeOp; simp at this; omega
    pbt_step_arith; apply wp_load64_pbt hInRo0.2.2.2.2.2.2.2.2.2.2.2.1
    rw [LeanQbe.T.wp_let_cmp_eq, LeanQbe.T.wp_jnz]
    dsimp only [LeanQbe.T.Arg.val, LeanQbe.T.liftCmp, LeanQbe.T.evalBits_ugt_eq]; constructor
    · intro hGt; fsimp [pbtWpU]; have :=
        bv64_ult_t hGt; simp [hSrc64] at this; exact hRet6 fun hv => by omega
    · intro hLeS; have hSrcLe : inPoly.srcSolid ≤ 1 := by
        have := bv64_ult_f hLeS; simp [hSrc64] at this; omega
      apply wp_load64_pbt hBspL_nodes; pbt_step_arith; apply wp_load64_pbt hBspL_nnodes
      pbt_step_arith; apply wp_load64_pbt hBspL_planes; pbt_step_arith
      apply wp_load64_pbt hBspL_nplanes
      apply wp_call_of_spec; apply hCheck; dsimp only [vals, Arg.val, brepPbtCheckBspWfSpec]
      refine ⟨nodes, planes, rfl, rfl, pbtBspNodeRoArrayAt_lift (fperm% hmEq0 : (_ ⋆
        Eq mR) m) hNdRoR,
        pbtHomPlaneRoArrayAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hPlRoR, ?_⟩
      intro rcWf hRcWf hWfIff
      apply wp_jnz_ne_imm
      · intro hNe1; fsimp [pbtWpU]
        exact hRet6 fun hv => hNe1 (hWfIff.mpr hv.2.2.1)
      · intro hEq1
        have hBspWf : PbtBspFlatWf nodes planes := hWfIff.mp hEq1
        apply wp_load64_pbt hInRo0.2.2.2.2.2.2.2.2.1
        rw [LeanQbe.T.wp_let_cmp_eq, LeanQbe.T.wp_jnz]
        dsimp only [LeanQbe.T.Arg.val, LeanQbe.T.liftCmp, LeanQbe.T.evalBits_uge_eq]; constructor
        · intro hGe; fsimp [pbtWpU]; have h1 : planes.length ≤ inPoly.planeId := by
            simp [BitVec.ule, hPid64, hNP64] at hGe; exact hGe
          exact hRet6 fun hv => by omega
        · intro hLtP
          have hPidLt : inPoly.planeId < planes.length := by
            have := bv64_ule_f hLtP; rw [hPid64, hNP64] at this; exact this
          have hPlRo :=
            pbtHomPlaneRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) (hPlRoR.2 inPoly.planeId hPidLt)
          have hPlMul : planesPtr + BitVec.ofNat 64 inPoly.planeId * (128 : BitVec 64) =
              planesPtr + BitVec.ofNat 64 (128 * inPoly.planeId) := by rw [bv64_mul128_pbt, hPid64]
          have hPaL := hPlRo.1.2.2.2.2.2.1; have hPbL := hPlRo.2.1.2.2.2.2.2.1
          have hPcL := hPlRo.2.2.1.2.2.2.2.2.1
          rw [BitVec.add_assoc] at hPbL hPcL; rw [← hPlMul] at hPaL hPbL hPcL
          have hPlGet : planes.getD inPoly.planeId default = planes[inPoly.planeId]'hPidLt := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hPidLt, Option.getD_some]
          apply wp_load64_pbt hInRo0.2.2.2.2.2.2.2.2.1
          pbt_step_arith; apply wp_load64_pbt hPaL; pbt_step_arith; apply wp_load64_pbt hPbL
          rw [LeanQbe.T.wp_let_or_eq]; dsimp only [LeanQbe.T.Arg.val, LeanQbe.T.lift2]
          pbt_step_arith; apply wp_load64_pbt hPcL
          rw [LeanQbe.T.wp_let_or_eq]; dsimp only [LeanQbe.T.Arg.val, LeanQbe.T.lift2]
          apply wp_jnz_eq_imm
          · intro hOr0; fsimp [pbtWpU]
            have := (bv64_or3_eq0_iff hPlRo.1.2.1 hPlRo.2.1.2.1 hPlRo.2.2.1.2.1).mp hOr0
            exact hRet6 fun hv => by have h := hv.2.2.2.2.1; rw [hPlGet] at h; omega
          · intro hOrNe
            have hPlNz : 0 < (planes[inPoly.planeId]'hPidLt).a.len ∨
                0 < (planes[inPoly.planeId]'hPidLt).b.len ∨
                0 < (planes[inPoly.planeId]'hPidLt).c.len := by
              by_cases ha : 0 < (planes[inPoly.planeId]'hPidLt).a.len; · exact Or.inl ha
              · by_cases hb : 0 < (planes[inPoly.planeId]'hPidLt).b.len; · exact Or.inr (Or.inl hb)
                · by_cases hc : 0 <
                    (planes[inPoly.planeId]'hPidLt).c.len; · exact Or.inr (Or.inr hc)
                  · exact absurd ((bv64_or3_eq0_iff hPlRo.1.2.1 hPlRo.2.1.2.1 hPlRo.2.2.1.2.1).mpr
                      ⟨by omega, by omega, by omega⟩) hOrNe
            rw [LeanQbe.T.wp_let_add_eq]; dsimp only [LeanQbe.T.Arg.val, LeanQbe.T.lift2]
            apply wp_load64_pbt hInRo0.2.2.2.2.2.2.2.2.2.2.1
            rw [LeanQbe.T.wp_let_cmp_eq, LeanQbe.T.wp_jnz]
            dsimp only [LeanQbe.T.Arg.val, LeanQbe.T.liftCmp, LeanQbe.T.evalBits_ult_eq]
            constructor
            · intro h; fsimp [pbtWpU]; have :=
                bv64_ult_t h; simp [hVc64] at this; exact hRet6 fun hv => by omega
            · intro h; have hVcGe3 : 3 ≤ inPoly.vCount := by
                have := bv64_ult_f h; simp [hVc64] at this; omega
              rw [LeanQbe.T.wp_let_add_eq]; dsimp only [LeanQbe.T.Arg.val, LeanQbe.T.lift2]
              apply wp_load64_pbt hInRo0.2.2.2.2.2.2.2.2.2.1
              rw [LeanQbe.T.wp_let_add_eq]; dsimp only [LeanQbe.T.Arg.val, LeanQbe.T.lift2]
              apply wp_load64_pbt lVLen
              rw [LeanQbe.T.wp_let_cmp_eq, LeanQbe.T.wp_jnz]
              dsimp only [LeanQbe.T.Arg.val, LeanQbe.T.liftCmp, LeanQbe.T.evalBits_ugt_eq]
              constructor
              · intro h; fsimp [pbtWpU]; have :=
                  bv64_ult_t h; rw [hVs64, hVL64] at this; exact hRet6 fun hv => by omega
              · intro h; have hVsLe : inPoly.vStart ≤ verts.length := by
                  have := bv64_ult_f h; rw [hVs64, hVL64] at this; omega
                have hSub : (BitVec.ofNat 64 verts.length - BitVec.ofNat 64 inPoly.vStart).toNat =
                    verts.length - inPoly.vStart := by
                  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hVs64, hVL64]; omega)),
                    hVL64, hVs64]
                rw [LeanQbe.T.wp_let_add_eq]; dsimp only [LeanQbe.T.Arg.val, LeanQbe.T.lift2]
                apply wp_load64_pbt hInRo0.2.2.2.2.2.2.2.2.2.2.1
                rw [LeanQbe.T.wp_let_add_eq]; dsimp only [LeanQbe.T.Arg.val, LeanQbe.T.lift2]
                apply wp_load64_pbt lVLen
                rw [LeanQbe.T.wp_let_add_eq]; dsimp only [LeanQbe.T.Arg.val, LeanQbe.T.lift2]
                apply wp_load64_pbt hInRo0.2.2.2.2.2.2.2.2.2.1
                rw [LeanQbe.T.wp_let_sub_eq]; dsimp only [LeanQbe.T.Arg.val, LeanQbe.T.lift2]
                rw [LeanQbe.T.wp_let_cmp_eq, LeanQbe.T.wp_jnz]
                dsimp only [LeanQbe.T.Arg.val, LeanQbe.T.liftCmp, LeanQbe.T.evalBits_ugt_eq]
                constructor
                · intro h; fsimp [pbtWpU]; have :=
                    bv64_ult_t h; rw [hVc64, hSub] at this; exact hRet6 fun hv => by omega
                · intro h; have hVcLe : inPoly.vCount ≤ verts.length - inPoly.vStart := by
                    have := bv64_ult_f h; rw [hVc64, hSub] at this; omega
                  rw [LeanQbe.T.wp_let_add_eq]; dsimp only [LeanQbe.T.Arg.val, LeanQbe.T.lift2]
                  apply wp_load64_pbt lVerts
                  rw [LeanQbe.T.wp_let_add_eq]; dsimp only [LeanQbe.T.Arg.val, LeanQbe.T.lift2]
                  apply wp_load64_pbt hInRo0.2.2.2.2.2.2.2.2.2.1
                  rw [LeanQbe.T.wp_let_add_eq]; dsimp only [LeanQbe.T.Arg.val, LeanQbe.T.lift2]
                  apply wp_load64_pbt hInRo0.2.2.2.2.2.2.2.2.2.2.1
                  apply wp_loop_group (ts := [i64])
                    (Inv := fun n (chk, ()) ml =>
                      m = ml ∧ n = inPoly.vCount - chk.toNat ∧ chk.toNat ≤ inPoly.vCount ∧
                      ∀ k, k < chk.toNat →
                        let v := verts.getD (inPoly.vStart + k) default; 0 < v.w.len ∧ v.w.neg = 0)
                  · intro _ n ⟨chk, ⟨⟩⟩ ml ih ⟨rfl, _, hChkLe, hChkOk⟩
                    rw [LeanQbe.T.Blocks.get_here]
                    rw [LeanQbe.T.wp_let_cmp_eq, LeanQbe.T.wp_jnz]
                    dsimp only [LeanQbe.T.Arg.val, LeanQbe.T.liftCmp, LeanQbe.T.evalBits_ult_eq]
                    constructor
                    · intro hLt; fsimp [pbtWpU]
                      have hChkLt : chk.toNat < inPoly.vCount := by
                        have := bv64_ult_t hLt; rw [hVc64] at this; exact this
                      have hIdx : (BitVec.ofNat 64 inPoly.vStart + chk).toNat = inPoly.vStart +
                        chk.toNat := by
                        rw [BitVec.toNat_add, hVs64, Nat.mod_eq_of_lt]
                        simp [pbtMaxCount] at hVLenLe; omega
                      have hVRo := hVRoAll (inPoly.vStart + chk.toNat) (by omega)
                      have hMul : vertsPtr + (BitVec.ofNat 64 inPoly.vStart + chk) * (128 :
                        BitVec 64) =
                          vertsPtr + BitVec.ofNat 64 (128 * (inPoly.vStart + chk.toNat)) := by
                        rw [bv64_mul128_pbt, hIdx]
                      have hWL := hVRo.2.2.2.2.2.2.2.2.1; have hWN := hVRo.2.2.2.2.2.2.2.2.2.1
                      rw [BitVec.add_assoc, ← hMul] at hWL hWN
                      have hGetD : verts.getD (inPoly.vStart + chk.toNat) default =
                          verts[inPoly.vStart + chk.toNat]'(by omega) := by
                        rw [List.getD_eq_getElem?_getD,
                          List.getElem?_eq_getElem (show inPoly.vStart + chk.toNat <
                            verts.length by omega),
                          Option.getD_some]
                      refine ⟨_, hWL, ?_⟩; constructor
                      · intro hWL0; have := bv64_eq0_nat hVRo.2.2.2.2.1 hWL0
                        exact hRet6 fun hv => by
                          have := hv.2.2.2.2.2.2.2.2 chk.toNat hChkLt; rw [hGetD] at this; omega
                      · intro hWLNe; have hWPos := bv64_ne0_pos hWLNe
                        refine ⟨_, hWN, ?_⟩; constructor
                        · intro hWNNe; have := bv64_ne0_pos hWNNe
                          exact hRet6 fun hv => by
                            have := hv.2.2.2.2.2.2.2.2 chk.toNat hChkLt; rw [hGetD] at this; omega
                        · intro hWN0; have hWN0n := bv64_eq0_nat hVRo.2.2.2.2.2.1 hWN0
                          have hC1 := bv64_add1_toNat_pbt (x :=
                            chk) (by simp [pbtMaxCount] at hVLenLe; omega)
                          apply ih (inPoly.vCount - (chk.toNat + 1)) (chk + 1#64, ()) m (by omega)
                          refine ⟨rfl, by omega, by omega, fun k hk => ?_⟩
                          by_cases hkc : k = chk.toNat
                          · subst hkc; rw [hGetD]; exact ⟨hWPos, hWN0n⟩
                          · exact hChkOk k (by omega)
                    · intro hGe
                      have hChkEq : chk.toNat = inPoly.vCount := by
                        have := bv64_ult_f hGe; rw [hVc64] at this; omega
                      have hAllW : ∀ k, k < inPoly.vCount →
                          let v := verts.getD (inPoly.vStart + k) default; 0 < v.w.len ∧
                            v.w.neg = 0 :=
                        fun k hk => hChkOk k (by omega)
                      have hValid : opBv.toNat ≤ 2 ∧ inPoly.srcSolid ≤ 1 ∧
                        PbtBspFlatWf nodes planes ∧
                          inPoly.planeId < planes.length ∧
                          (let pl := planes.getD inPoly.planeId default; 0 < pl.a.len ∨
                            0 < pl.b.len ∨ 0 < pl.c.len) ∧
                          3 ≤ inPoly.vCount ∧ inPoly.vStart ≤ verts.length ∧
                          inPoly.vCount ≤ verts.length - inPoly.vStart ∧
                          ∀ k, k < inPoly.vCount →
                            let v := verts.getD (inPoly.vStart + k) default; 0 < v.w.len ∧
                              v.w.neg = 0 :=
                        ⟨hOpLe, hSrcLe, hBspWf, hPidLt, by rw [hPlGet]; exact hPlNz, hVcGe3, hVsLe,
                          hVcLe, hAllW⟩
                      clear ih
                      rw [LeanQbe.T.wp_let_add_eq]; dsimp only [LeanQbe.T.Arg.val, LeanQbe.T.lift2]
                      apply wp_load64_pbt hBLd0.2.2.2.2.2
                      rw [LeanQbe.T.wp_let_add_eq]; dsimp only [LeanQbe.T.Arg.val, LeanQbe.T.lift2]
                      apply wp_load64_pbt hBLd0.2.2.2.2.1
                      rw [LeanQbe.T.wp_let_cmp_eq, LeanQbe.T.wp_jnz]
                      dsimp only [LeanQbe.T.Arg.val, LeanQbe.T.liftCmp, LeanQbe.T.evalBits_ugt_eq]
                      constructor
                      · intro hGt
                        have := bv64_ult_t hGt
                        rw [bv64_ofNat_toNat_pbt (show existing.length <
                          2 ^ 64 by simp [pbtMaxCount] at hOCapLe; omega),
                          bv64_ofNat_toNat_pbt (show outCap <
                            2 ^ 64 by simp [pbtMaxCount] at hOCapLe; omega)] at this
                        omega
                      · intro _
                        rw [LeanQbe.T.wp_let_add_eq]
                        dsimp only [LeanQbe.T.Arg.val, LeanQbe.T.lift2]
                        apply wp_load64_pbt hBspL_work
                        rw [LeanQbe.T.wp_let_add_eq]
                        dsimp only [LeanQbe.T.Arg.val, LeanQbe.T.lift2]
                        apply wp_load64_pbt hBspL_wcap
                        apply wp_jnz_eq_imm
                        · intro _; fsimp [pbtWpU]
                          exact hQ 5#64 st verts m (Or.inr (Or.inl rfl)) hWf0 (pbtArenaExtends_refl
                            st)
                            (by simp) (fun hn => absurd hValid hn) (fun h =>
                              absurd h (by decide)) (fun _ => hm0)
                        · intro hWCapNe0
                          have hWCapPos : 0 < workCap := bv64_ne0_pos hWCapNe0
                          have hWSp : workCap = (workCap - 1) + 1 := by omega
                          have hmW := hmEq0; rw [hWSp] at hmW; simp only [PbtWorkSlots] at hmW
                          have hW0Next : workPtr + 64#64 = workPtr + BitVec.ofNat 64 (64 * 1) := by
                            simp
                          rw [hW0Next] at hmW
                          let w0 : PbtWorkItemModel :=
                            ⟨inPoly.planeId, inPoly.vStart, inPoly.vCount,
                            inPoly.srcSolid, inPoly.faceId, inPoly.flipped % 2, 0, 0⟩
                          have hFlpAnd := pbt_bv64_and1_ofNat hInRo0.2.2.2.2.2.1
                          obtain ⟨w_o0, l_w1, w_o1, l_w2, w_o2, l_w3, w_o3, l_w4, w_o4, l_w5, w_o5,
                            w_o6, w_o7, hmW0⟩ := pbtWorkSlot_init_inPoly hInPolyRoR
                              (fperm% hmW : (PbtWorkSlot workPtr ⋆ _ ⋆ Eq mR) m)
                          have hW0Addr := pbt_sext_mul64_0 workPtr
                          have hBspWfSimple : ∀ (i : Nat) (hi : i < nodes.length),
                              (nodes[i]'hi).isLeaf = 1 ∨
                              (i < (nodes[i]'hi).childNeg ∧ (nodes[i]'hi).childNeg < nodes.length ∧
                               i < (nodes[i]'hi).childPos ∧
                                 (nodes[i]'hi).childPos < nodes.length) :=
                            fun i hi => (hBspWf.2.2.2 i hi).elim (fun hL => Or.inl hL.1)
                              (fun hI => Or.inr ⟨hI.2.2.2.1, hI.2.2.2.2.1, hI.2.2.2.2.2.1,
                                hI.2.2.2.2.2.2.1⟩)
                          pbt_step_arith; apply wp_load64_pbt hBLd0.2.2.2.2.2
                          pbt_step_arith; rw [hW0Addr]; apply wp_store64_pbt w_o0
                          pbt_step_arith; apply wp_load64_pbt l_w1; pbt_step_arith; rw [hW0Addr]
                          apply wp_store64_pbt w_o1
                          pbt_step_arith; apply wp_load64_pbt l_w2; pbt_step_arith; rw [hW0Addr]
                          apply wp_store64_pbt w_o2
                          pbt_step_arith; apply wp_load64_pbt l_w3; pbt_step_arith; rw [hW0Addr]
                          apply wp_store64_pbt w_o3
                          pbt_step_arith; apply wp_load64_pbt l_w4; pbt_step_arith; rw [hW0Addr]
                          apply wp_store64_pbt w_o4
                          pbt_step_arith; apply wp_load64_pbt l_w5; pbt_step_arith
                          rw [hW0Addr, hFlpAnd]; apply wp_store64_pbt w_o5
                          pbt_step_arith; rw [hW0Addr]; apply wp_store64_imm_pbt w_o6
                          pbt_step_arith; rw [hW0Addr]; apply wp_store64_imm_pbt w_o7
                          apply wp_loop_group (ts := [i64])
                            (Inv := fun n (sp, ()) ml =>
                              PbtFilterLoopInv ctxPtr workPtr outBufPtr dstPtr vCap evalCap workCap
                                outCap outPad opBv.toNat st verts nodes planes inPoly existing mR n
                                  sp ml)
                          · intro _ n ⟨sp, ⟨⟩⟩ ml ih
                              ⟨st', verts', workItems, emitted, hWf', hExt', hTake', hWLen, hSpLe,
                               hEmLe, hWValid, hEmValid, hNEq, hAuxEq, hmL⟩
                            fsimp [pbtWpU]; constructor
                            · intro hSpPosBv
                              have hSpPos : 0 < sp.toNat := by
                                have := bv64_ult_t hSpPosBv; simp at this; exact this
                              obtain ⟨rest, top, hNiLt, hSp1, hSp1Lt, hRestLen, hTopV, hRestV,
                                hStkCons, hPlIn', hVertsIn', hPlanesMEq, hIsLeafB, hNdMul, lNidx,
                                lIsLeaf, hmSplit⟩ := pbt_filter_pop_prep hWf0 hWf' hExt' hPlIn
                                  hSpPos hWLen hSpLe hWValid hNdRoR hmL
                              refine ⟨_, lNidx, ?_⟩
                              apply wp_join_group (ts := [i64])
                                (P := fun (nxtSp, ()) mlN =>
                                  PbtFilterJoinPost ctxPtr workPtr outBufPtr dstPtr vCap evalCap
                                    workCap outCap outPad opBv.toNat st verts nodes planes inPoly
                                    existing rest mR n nxtSp mlN)
                              · rintro _ ⟨nxtSp, ⟨⟩⟩ mlN hJoin
                                fsimp [pbtWpU]; constructor
                                · intro hGtMax
                                  have hGtN : pbtMaxCount < nxtSp.toNat := by
                                    have := bv64_ult_t hGtMax; exact this
                                  rcases hJoin with ⟨hErrTag, st2, verts2, em2, hWf2, hE2, hTk2,
                                    hEm2Le, hm2⟩ | ⟨hLeM, _⟩
                                  · obtain ⟨okC, hmC⟩ := pbtPolyBufAt_set_count (cnt' :=
                                      existing.length)
                                      (by simp [pbtMaxCount] at hOCapLe; omega)
                                      (fperm% hm2 : (PbtPolyBufAt outBufPtr _ _ _ _ ⋆ _) mlN)
                                    have hmRest :=
                                      pbt_restore_work_poly_slots (by omega) hEm2Le (fperm% hmC)
                                    refine ⟨okC, ?_⟩; constructor
                                    · intro _
                                      exact hQ 5#64 st2 verts2 _ (Or.inr (Or.inl rfl)) hWf2 hE2 hTk2
                                        (fun hn => absurd hValid hn) (fun h => absurd h (by decide))
                                        (fun _ => sep_eq_to_pred_pbt hRm (fperm% hmRest))
                                    · intro _
                                      exact hQ 6#64 st2 verts2 _ (Or.inr (Or.inr rfl)) hWf2 hE2 hTk2
                                        (fun hn => absurd hValid hn) (fun h => absurd h (by decide))
                                        (fun _ => sep_eq_to_pred_pbt hRm (fperm% hmRest))
                                  · omega
                                · intro hLeMax
                                  have hLeN : nxtSp.toNat ≤ pbtMaxCount := by
                                    have := bv64_ult_f hLeMax; exact this
                                  rcases hJoin with ⟨hErrTag, _⟩ | ⟨_, n', hN'Lt, hInv'⟩
                                  · rcases hErrTag with rfl | rfl <;>
                                    · have h1 := bv64_ofNat_toNat_pbt (n :=
                                        pbtMaxCount + 1) (by simp [pbtMaxCount])
                                      have h2 := bv64_ofNat_toNat_pbt (n :=
                                        pbtMaxCount + 2) (by simp [pbtMaxCount])
                                      omega
                                  · exact ih n' (nxtSp, ()) mlN hN'Lt hInv'
                              · intro Jn hJn; fsimp [pbtWpU]; refine ⟨_, lIsLeaf, ?_⟩; constructor
                                · intro hLeaf1Bv
                                  have hLeaf1 : (nodes[top.nodeIdx]'hNiLt).isLeaf = 1 := by
                                    have := congrArg BitVec.toNat hLeaf1Bv
                                    rwa [bv64_ofNat_toNat_pbt hIsLeafB] at this
                                  have hSolLe : (nodes[top.nodeIdx]'hNiLt).solid ≤ 1 := by
                                    rcases hBspWf.2.2.2 top.nodeIdx hNiLt with hL | hI
                                    · exact hL.2.1
                                    · omega
                                  apply wp_call_of_spec; apply hLeaf
                                  dsimp only [vals, Arg.val, brepPbtFilterLeafStepSpec]
                                  refine ⟨nodes[top.nodeIdx]'hNiLt, top, dstPtr, outCap, outPad,
                                    existing ++ emitted, _, hLeaf1, hSolLe, hOpLe, by omega,
                                    hTopV.2.2.2.2.2.1, hTopV.2.2.2.2.2.2.2.1,
                                      hTopV.2.2.2.2.2.2.2.2.2.1,
                                    by simp; omega, hOCapLe, by simp; exact fperm% hmSplit,
                                    fun mS hmS => by
                                      rw [hNdMul]; exact pbtBspNodeRoAt_lift (fperm% hmS : (_ ⋆
                                        Eq mR) mS)
                                        (hNdRoR.2 top.nodeIdx hNiLt), ?_⟩
                                  intro rcL mL hCapL hOkL; fsimp [pbtWpU]; apply hJn (rcL, ()) mL
                                  rw [hStkCons, pbtWorkStackWeight_cons] at hNEq
                                  rw [hStkCons] at hAuxEq
                                  dsimp only [pbtDecodeWorkItem] at hAuxEq
                                  exact pbt_filter_leaf_branch_join hWCapLe hBspWf hBspWfSimple
                                    hWf' hExt' hTake' hSpPos hSpLe hSp1 hRestLen hEmLe hTopV
                                    hRestV hEmValid hLeaf1 hNEq.symm hAuxEq hCapL hOkL
                                · intro hNotLeaf1Bv
                                  have hNotLeaf0 : (nodes[top.nodeIdx]'hNiLt).isLeaf = 0 := by
                                    rcases hBspWf.2.2.2 top.nodeIdx hNiLt with hL | hI
                                    · exact absurd (by rw [hL.1]; rfl) hNotLeaf1Bv
                                    · exact hI.1
                                  have hNdGet : nodes.getD top.nodeIdx default =
                                    nodes[top.nodeIdx]'hNiLt := by
                                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hNiLt,
                                      Option.getD_some]
                                  apply wp_call_of_spec; apply hNode
                                  dsimp only [vals, Arg.val, brepPbtFilterNodeStepSpec]
                                  refine ⟨st', verts', vCap, evalCap, workPtr, workCap, nodes,
                                    planes, top, _,
                                    hOpLe, hSp1Lt, hWCapLe, hBspWf, hPlIn', hTopV,
                                      by rw [hNdGet]; exact hNotLeaf0,
                                    fperm% hmSplit,
                                    fun mS hmS => by
                                      have hE : (Eq mR ⋆ _) mS := fperm% hmS
                                      exact ⟨nodesPtr, planesPtr, hWCapLe, loadVal_frame hE lNodes,
                                        loadVal_frame hE lNNodes, loadVal_frame hE lPlanes,
                                          loadVal_frame hE lNPlanes,
                                        loadVal_frame hE lWork, loadVal_frame hE lWCap,
                                        pbtBspNodeRoArrayAt_lift (fperm% hmS : (_ ⋆
                                          Eq mR) mS) hNdRoR,
                                        pbtHomPlaneRoArrayAt_lift (fperm% hmS : (_ ⋆
                                          Eq mR) mS) hPlRoR⟩, ?_⟩
                                  intro rcN st2 verts2 m2 hWf2 hE2 hTk2 hErrN hOkN
                                  have hExt02 := pbtArenaExtends_trans hExt' hE2
                                  have hTk02 := pbt_take_trans hTake' hTk2
                                  fsimp [pbtWpU]; apply hJn (rcN, ()) m2
                                  rw [hStkCons, pbtWorkStackWeight_cons] at hNEq
                                  rw [hStkCons] at hAuxEq
                                  dsimp only [pbtDecodeWorkItem] at hAuxEq
                                  exact pbt_filter_node_branch_join hWCapLe hBspWf hBspWfSimple
                                    hWf' hWf2 hE2 hExt02 hTk2 hTk02 hPlIn' hVertsIn' hPlanesMEq
                                    hSpPos hSpLe hSp1 hRestLen hEmLe hTopV hRestV hEmValid
                                    hNotLeaf0 hNEq.symm hAuxEq hErrN hOkN
                            · intro hSp0Bv
                              have hSp0 : sp.toNat = 0 := by
                                have := bv64_ult_f hSp0Bv; simp at this; omega
                              have hWNil : workItems = [] :=
                                List.eq_nil_of_length_eq_zero (by omega)
                              subst hWNil
                              simp only [List.reverse_nil, List.map_nil, pbtFilterWorkAux] at hAuxEq
                              simp only [PbtWorkArrayAt, hSp0, Nat.mul_zero, BitVec.add_zero,
                                Nat.sub_zero,
                                sep_emp] at hmL
                              exact hQ 1#64 st' verts' ml (Or.inl rfl) hWf' hExt' hTake'
                                (fun hn => absurd hValid hn)
                                (fun _ => ⟨hValid, emitted, hEmLe, hAuxEq,
                                  sep_eq_to_pred_pbt hRm (fperm% hmL)⟩)
                                (fun h => absurd rfl h)
                          · intro Jw hJw; fsimp [pbtWpU]
                            let initStk := [(pbtDecodePoly st.limbs verts planes inPoly, 0, 0)]
                            apply hJw (pbtWorkStackWeight nodes.length initStk) (1#64, ()) _
                            have hW0Dec : pbtDecodePoly st.limbs verts planes (pbtWorkToPoly w0) =
                                pbtDecodePoly st.limbs verts planes inPoly := by
                              unfold pbtDecodePoly pbtWorkToPoly; dsimp only [w0]
                              congr 1; simp
                            have hW0V : PbtWorkItemValid verts nodes planes w0 :=
                              ⟨hPidLt, by rw [hPlGet]; exact hPlNz, hVcGe3, hVsLe, hVcLe, hSrcLe,
                               hInRo0.2.2.2.2.1, by dsimp [w0]; omega, hBspWf.1,
                                 by dsimp [w0]; decide, hAllW⟩
                            refine ⟨st, verts, [w0], [], hWf0, pbtArenaExtends_refl st, by simp,
                              by simp, by simp; omega, by simp; omega,
                              fun w hw => by simp at hw; subst hw; exact hW0V,
                              fun _ hp => by simp at hp,
                              by simp [initStk, pbtDecodeWorkItem, hW0Dec, w0],
                              by simp [pbtFilterPolyInBsp, initStk, pbtDecodeWorkItem, hW0Dec, w0],
                              by simp only [PbtWorkArrayAt, List.append_nil, List.length_nil,
                                Nat.add_zero,
                                   BitVec.toNat_ofNat]; exact fperm% hmW0⟩
                  · intro JC hJC; fsimp [pbtWpU]
                    apply hJC inPoly.vCount (0#64, ()) m
                    exact ⟨rfl, by simp, by simp, fun _ hk => by simp at hk⟩

#assert_std3 brep_pbt_filter_poly_in_bsp_wp

/-! ## 5. Closed `QbeUnit` Assembly (`brepPolyBoolTotalUnit`) -/

@[expose] public def brepPolyBoolTotalEnv : Env :=
  Env.ofTable brepPolyBoolTotalSpecs

public theorem brep_pbt_plane_dot_sgn_wp (Γ : Env)
    (hAdd : Γ.Has "brep_pbt_bi_add_sub" brepPbtBiAddSubSpec)
    (hMul : Γ.Has "brep_pbt_bi_mul" brepPbtBiMulSpec) :
    ∀ xs m Q X, brepPbtPlaneDotSgnSpec xs m Q X →
      Func.wp Γ brep_pbt_plane_dot_sgn.body xs m Q X := by
  dsimp [brep_pbt_plane_dot_sgn]
  rintro ⟨arenaPtr, pPtr, qPtr, ⟨⟩⟩ m Q X ⟨st, p, q, R, hInP, hInQ, hm0, hRoR, hQ⟩
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp hm0
  have hmEq0 : (PbtArenaAt arenaPtr st ⋆ Eq mR) m := sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩
  obtain ⟨hPRoR, hQRoR⟩ := hRoR mR hRm
  have hPRo := pbtHomPlaneRoAt_lift hmEq0 hPRoR; have hQRo := pbtHomPlaneRoAt_lift hmEq0 hQRoR
  obtain ⟨limbsPtr, tmpPtr, hWf0, _, lTmp, hm8⟩ := pbtArenaAt_open8 hmEq0
  have hRetInv : ∀ hInv : ¬ ((0 < p.a.len ∨ 0 < p.b.len ∨ 0 < p.c.len) ∧
      (0 < q.a.len ∨ 0 < q.b.len ∨ 0 < q.c.len)), Q (2#64, ()) m := fun hInv =>
    hQ 2#64 st m hWf0 (pbtArenaExtends_refl st) ⟨fun _ => hInv, fun _ => rfl⟩ hm0
      (fun _ => ⟨rfl, rfl⟩) (fun hv => absurd hv hInv)
  unfold Func.wp brep_pbt_plane_dot_sgn_body
  sym => fsteps_nogrp; ftactic =>
  apply wp_load64_pbt hPRo.1.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_add_pbt hPRo.2.1.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_add_pbt hPRo.2.2.1.2.2.2.2.2.1; sym =>
    fsteps_nogrp
    · ftactic =>
      have ⟨h1, h2, h3⟩ :=
        (bv64_or3_eq0_iff hPRo.1.2.1 hPRo.2.1.2.1 hPRo.2.2.1.2.1).mp (by assumption)
      exact hRetInv (fun h => by omega)
    ftactic =>
    have hPNz : 0 < p.a.len ∨ 0 < p.b.len ∨ 0 < p.c.len :=
      Classical.byContradiction fun hn => (by assumption : _ ≠ 0#64)
        ((bv64_or3_eq0_iff hPRo.1.2.1 hPRo.2.1.2.1 hPRo.2.2.1.2.1).mpr (by omega))
    apply wp_load64_pbt hQRo.1.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
    apply wp_load64_add_pbt hQRo.2.1.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
    apply wp_load64_add_pbt hQRo.2.2.1.2.2.2.2.2.1; sym =>
      fsteps_nogrp
      · ftactic =>
        have ⟨h1, h2, h3⟩ :=
          (bv64_or3_eq0_iff hQRo.1.2.1 hQRo.2.1.2.1 hQRo.2.2.1.2.1).mp (by assumption)
        exact hRetInv (fun h => by omega)
      ftactic =>
      have hQNz : 0 < q.a.len ∨ 0 < q.b.len ∨ 0 < q.c.len :=
        Classical.byContradiction fun hn => (by assumption : _ ≠ 0#64)
          ((bv64_or3_eq0_iff hQRo.1.2.1 hQRo.2.1.2.1 hQRo.2.2.1.2.1).mpr (by omega))
      have hVal := And.intro hPNz hQNz
      have hCap0 : ∀ st' m', st'.Wf → st.Extends st' →
          (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ PbtNumSlot tmpPtr ⋆
           PbtNumSlot (tmpPtr + 32#64) ⋆ PbtNumSlot (tmpPtr + 64#64) ⋆
           PbtNumSlot (tmpPtr + 96#64) ⋆ PbtNumSlot (tmpPtr + 128#64) ⋆
           PbtNumSlot (tmpPtr + 160#64) ⋆ PbtNumSlot (tmpPtr + 192#64) ⋆
           PbtNumSlot (tmpPtr + 224#64) ⋆ Eq mR) m' → Q (3#64, ()) m' :=
        fun st' m' hWf' hE' hm' => hQ 3#64 st' m' hWf' hE'
          ⟨fun h => absurd h (by decide), fun hn => absurd hVal hn⟩
          (sep_eq_to_pred_pbt hRm (pbtArenaAt_close8 (fperm% hm')))
          (fun hn => absurd hVal hn) (fun _ => Or.inl rfl)
      apply wp_load64_pbt lTmp; sym => fsteps_nogrp; ftactic =>
      dsimp only; rw [bv64_idx32_0]
      refine wp_pbt_mul_ret hMul (pbtArenaExtends_refl st) hInP.1 hInQ.1 (fperm% hm8)
        (fun m' hm' =>
          ⟨pbtNumRoAt_lift (fperm% hm') hPRoR.1, pbtNumRoAt_lift (fperm% hm') hQRoR.1⟩)
        (fun st' m' hWf' hE' hm' => hCap0 st' m' hWf' hE' (fperm% hm'))
        fun st1 t0 m1 hWf1 hE01 _ ht0In ht0V hm1 => ?_
      have ⟨hP1, _⟩ := pbtHomPlaneInArena_extends hWf0 hWf1 hE01 hInP
      have ⟨hQ1, _⟩ := pbtHomPlaneInArena_extends hWf0 hWf1 hE01 hInQ
      sym => fsteps_nogrp; ftactic =>
      dsimp only; rw [bv64_idx32_k _ 1#64 32#64]
      refine wp_pbt_mul_ret hMul hE01 hP1.2.1 hQ1.2.1 (fperm% hm1)
        (fun m' hm' =>
          ⟨pbtNumRoAt_lift (fperm% hm') hPRoR.2.1, pbtNumRoAt_lift (fperm% hm') hQRoR.2.1⟩)
        (fun st' m' hWf' hE' hm' => hCap0 st' m' hWf' hE'
          (fperm% (pbtNumAt_to_slot_sep (fperm% hm' : (PbtNumAt tmpPtr t0 ⋆ _) m'))))
        fun st2 t1 m2 hWf2 hE02 hE12 ht1In ht1V hm2 => ?_
      have ⟨hP2, _⟩ := pbtHomPlaneInArena_extends hWf0 hWf2 hE02 hInP
      have ⟨hQ2, _⟩ := pbtHomPlaneInArena_extends hWf0 hWf2 hE02 hInQ
      sym => fsteps_nogrp; ftactic =>
      dsimp only; rw [bv64_idx32_k _ 2#64 64#64]
      refine wp_pbt_mul_ret hMul hE02 hP2.2.2.1 hQ2.2.2.1 (fperm% hm2)
        (fun m' hm' =>
          ⟨pbtNumRoAt_lift (fperm% hm') hPRoR.2.2.1, pbtNumRoAt_lift (fperm% hm') hQRoR.2.2.1⟩)
        (fun st' m' hWf' hE' hm' => hCap0 st' m' hWf' hE'
          (fperm% (pbt_drop2 (fperm% hm' :
            (PbtNumAt tmpPtr t0 ⋆ PbtNumAt (tmpPtr + 32#64) t1 ⋆ _) m'))))
        fun st3 t2 m3 hWf3 hE03 hE23 ht2In ht2V hm3 => ?_
      have ⟨ht0_3, ht0_3V⟩ :=
        pbtNumInArena_extends hWf1 hWf3 (pbtArenaExtends_trans hE12 hE23) ht0In
      have ⟨ht1_3, ht1_3V⟩ := pbtNumInArena_extends hWf2 hWf3 hE23 ht1In
      sym => fsteps_nogrp; ftactic =>
      dsimp only; rw [bv64_idx32_0, bv64_idx32_k _ 1#64 32#64, bv64_idx32_k _ 3#64 96#64]
      refine wp_pbt_add_ret hAdd hE03 ht0_3 ht1_3 (fperm% hm3)
        (fun m' hm' => ⟨pbtNumAt_to_ro (fperm% hm'), pbtNumAt_to_ro (fperm% hm')⟩)
        (fun st' m' hWf' hE' hm' => hCap0 st' m' hWf' hE'
          (fperm% (pbt_drop3 (fperm% hm' : (PbtNumAt tmpPtr t0 ⋆ PbtNumAt (tmpPtr + 32#64) t1 ⋆
            PbtNumAt (tmpPtr + 64#64) t2 ⋆ _) m'))))
        fun st4 t3 m4 hWf4 hE04 hE34 ht3In ht3V hm4 => ?_
      have ⟨ht2_4, ht2_4V⟩ := pbtNumInArena_extends hWf3 hWf4 hE34 ht2In
      sym => fsteps_nogrp; ftactic =>
      dsimp only
      rw [bv64_idx32_k _ 3#64 96#64, bv64_idx32_k _ 2#64 64#64, bv64_idx32_k _ 4#64 128#64]
      refine wp_pbt_add_ret hAdd hE04 ht3In ht2_4 (fperm% hm4)
        (fun m' hm' => ⟨pbtNumAt_to_ro (fperm% hm'), pbtNumAt_to_ro (fperm% hm')⟩)
        (fun st' m' hWf' hE' hm' => hCap0 st' m' hWf' hE'
          (fperm% (pbt_drop4 (fperm% hm' : (PbtNumAt tmpPtr t0 ⋆ PbtNumAt (tmpPtr + 32#64) t1 ⋆
            PbtNumAt (tmpPtr + 64#64) t2 ⋆ PbtNumAt (tmpPtr + 96#64) t3 ⋆ _) m'))))
        fun st5 t4 m5 hWf5 hE05 _ ht4In ht4V hm5 => ?_
      have ht4Ro := pbtNumAt_to_ro (fperm% hm5 : (PbtNumAt (tmpPtr + 128#64) t4 ⋆ _) m5)
      have hM := pbtNumAt_to_slot_sep (fperm% (pbt_drop4 (fperm% hm5 : (PbtNumAt tmpPtr t0 ⋆
        PbtNumAt (tmpPtr + 32#64) t1 ⋆ PbtNumAt (tmpPtr + 64#64) t2 ⋆
        PbtNumAt (tmpPtr + 96#64) t3 ⋆ _) m5)) : (PbtNumAt (tmpPtr + 128#64) t4 ⋆ _) m5)
      have hDotEq : pbtNumVal st5.limbs t4 =
          homPlaneDot (p.toHomPlane3 st.limbs) (q.toHomPlane3 st.limbs) := by
        have ⟨_, hp1⟩ := pbtNumInArena_extends hWf0 hWf1 hE01 hInP.2.1
        have ⟨_, hq1⟩ := pbtNumInArena_extends hWf0 hWf1 hE01 hInQ.2.1
        have ⟨_, hp2⟩ := pbtNumInArena_extends hWf0 hWf2 hE02 hInP.2.2.1
        have ⟨_, hq2⟩ := pbtNumInArena_extends hWf0 hWf2 hE02 hInQ.2.2.1
        rw [ht4V, ht3V, ht0_3V, ht1_3V, ht0V, ht1V, ht2_4V, ht2V, hp1, hq1, hp2, hq2]
        unfold homPlaneDot PbtHomPlaneModel.toHomPlane3; dsimp only
      have hQFin : Q (BitVec.ofInt 64 (pbtIntSign (pbtNumVal st5.limbs t4)), ()) m5 := by
        rw [hDotEq]
        refine hQ _ st5 m5 hWf5 hE05 ⟨fun h2 => ?_, fun hn => absurd hVal hn⟩
          (sep_eq_to_pred_pbt hRm (pbtArenaAt_close8 (fperm% hM)))
          (fun hn => absurd hVal hn) (fun _ => Or.inr rfl)
        exfalso; unfold pbtIntSign at h2
        split at h2 <;> (try split at h2) <;> exact absurd h2 (by decide)
      sym => fsteps_nogrp; ftactic =>
      dsimp only; rw [bv64_idx32_k _ 4#64 128#64]
      refine pbt_wp_sign_after_load ht4Ro ht4In.2 hQFin fun hpos => ?_
      sym => fsteps_nogrp; ftactic =>
      dsimp only; rw [bv64_idx32_k _ 4#64 128#64]
      exact pbt_wp_sign_neg_load ht4Ro ht4In.2 hpos hQFin

#assert_std3 brep_pbt_plane_dot_sgn_wp



/-- `Γ`-parametric segment certificate closing all `34` pure-GPR fns of `brepPolyBoolTotalMod`. -/
public theorem brepPolyBoolTotalSegCert :
    SegCert [] brepPolyBoolTotal_fns brepPolyBoolTotalSpecs := by
  intro Γ _ hOwn
  have mkHas : ∀ {as rs : List Ty} (nm : Sym) (S : Spec as rs),
      (⟨nm, as, rs, S, false⟩ : SpecEntry) ∈ brepPolyBoolTotalSpecs → S.XFree → Γ.Has nm S :=
    fun _ _ hmem hxf => hOwn.has hmem hxf
  have hCmpMag := mkHas "brep_pbt_bi_cmp_mag" brepPbtBiCmpMagSpec (by simp [brepPolyBoolTotalSpecs])
    (by xfree)
  have hCmp := mkHas "brep_pbt_bi_cmp" brepPbtBiCmpSpec (by simp [brepPolyBoolTotalSpecs])
    (by xfree)
  have hMagAdd := mkHas "brep_pbt_mag_add" brepPbtMagAddSpec (by simp [brepPolyBoolTotalSpecs])
    (by xfree)
  have hMagSub := mkHas "brep_pbt_mag_sub" brepPbtMagSubSpec (by simp [brepPolyBoolTotalSpecs])
    (by xfree)
  have hAddSub := mkHas "brep_pbt_bi_add_sub" brepPbtBiAddSubSpec (by simp [brepPolyBoolTotalSpecs])
    (by xfree)
  have hMul := mkHas "brep_pbt_bi_mul" brepPbtBiMulSpec (by simp [brepPolyBoolTotalSpecs])
    (by xfree)
  have hEval := mkHas "brep_pbt_eval_plane_hom" brepPbtEvalPlaneHomSpec
    (by simp [brepPolyBoolTotalSpecs]) (by xfree)
  have hDot := mkHas "brep_pbt_plane_dot_sgn" brepPbtPlaneDotSgnSpec
    (by simp [brepPolyBoolTotalSpecs]) (by xfree)
  have hEq := mkHas "brep_pbt_hom_pt_eq" brepPbtHomPtEqSpec (by simp [brepPolyBoolTotalSpecs])
    (by xfree)
  have hIsect := mkHas "brep_pbt_hom_edge_isect" brepPbtHomEdgeIsectSpec
    (by simp [brepPolyBoolTotalSpecs]) (by xfree)
  have hGcd64 := mkHas "brep_pbt_bi_gcd_u64" brepPbtBiGcdU64Spec (by simp [brepPolyBoolTotalSpecs])
    (by xfree)
  have hShl1 := mkHas "brep_pbt_divrem_shl1" brepPbtDivremShl1Spec
    (by simp [brepPolyBoolTotalSpecs]) (by xfree)
  have hSubT := mkHas "brep_pbt_divrem_sub_trim" brepPbtDivremSubTrimSpec
    (by simp [brepPolyBoolTotalSpecs]) (by xfree)
  have hCore := mkHas "brep_pbt_divrem_core_loop" brepPbtDivremCoreLoopSpec
    (by simp [brepPolyBoolTotalSpecs]) (by xfree)
  have hDivR := mkHas "brep_pbt_bi_divrem_mag" brepPbtBiDivremMagSpec
    (by simp [brepPolyBoolTotalSpecs]) (by xfree)
  have hDivE := mkHas "brep_pbt_bi_divexact" brepPbtBiDivexactSpec
    (by simp [brepPolyBoolTotalSpecs]) (by xfree)
  have hGcd := mkHas "brep_pbt_bi_gcd" brepPbtBiGcdSpec (by simp [brepPolyBoolTotalSpecs])
    (by xfree)
  have hRed := mkHas "brep_pbt_reduce_hom_pt" brepPbtReduceHomPtSpec
    (by simp [brepPolyBoolTotalSpecs]) (by xfree)
  have hCopy := mkHas "brep_pbt_copy_pt" brepPbtCopyPtSpec (by simp [brepPolyBoolTotalSpecs])
    (by xfree)
  have hSide := mkHas "brep_pbt_sh_emit_side" brepPbtShEmitSideSpec
    (by simp [brepPolyBoolTotalSpecs]) (by xfree)
  have hSplit := mkHas "brep_pbt_sh_split_poly_hom" brepPbtShSplitPolyHomSpec
    (by simp [brepPolyBoolTotalSpecs]) (by xfree)
  have hCheck := mkHas "brep_pbt_check_bsp_wf" brepPbtCheckBspWfSpec
    (by simp [brepPolyBoolTotalSpecs]) (by xfree)
  have hLeaf := mkHas "brep_pbt_filter_leaf_step" brepPbtFilterLeafStepSpec
    (by simp [brepPolyBoolTotalSpecs]) (by xfree)
  have hP2W := mkHas "brep_pbt_poly_to_work" brepPbtPolyToWorkSpec
    (by simp [brepPolyBoolTotalSpecs]) (by xfree)
  have hNode := mkHas "brep_pbt_filter_node_step" brepPbtFilterNodeStepSpec
    (by simp [brepPolyBoolTotalSpecs]) (by xfree)
  have hDih := mkHas "brep_pbt_dihedral_lt" brepPbtDihedralLtSpec (by simp [brepPolyBoolTotalSpecs])
    (by xfree)
  have hValN := mkHas "brep_pbt_validate_nesting_input" brepPbtValidateNestingInputSpec
    (by simp [brepPolyBoolTotalSpecs]) (by xfree)
  have hParF := mkHas "brep_pbt_eval_forest_parity" brepPbtEvalForestParitySpec
    (by simp [brepPolyBoolTotalSpecs]) (by xfree)
  simp only [TableImpl, brepPolyBoolTotal_fns, brepPolyBoolTotalSpecs]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, brep_pbt_bi_cmp_mag_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_pbt_bi_cmp_wp Γ hCmpMag⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_pbt_mag_add_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_pbt_mag_sub_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_pbt_bi_add_sub_wp Γ hCmpMag hMagAdd hMagSub⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_pbt_bi_mul_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_pbt_eval_plane_hom_wp Γ hAddSub hMul⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_pbt_plane_dot_sgn_wp Γ hAddSub hMul⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_pbt_hom_pt_eq_wp Γ hCmp hMul⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_pbt_hom_edge_isect_wp Γ hAddSub hMul⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_pbt_bi_gcd_u64_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_pbt_divrem_shl1_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_pbt_divrem_sub_trim_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_pbt_divrem_core_loop_wp Γ hCmpMag hShl1 hSubT⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_pbt_bi_divrem_mag_wp Γ hCmpMag hCore⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_pbt_bi_divexact_wp Γ hDivR⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_pbt_bi_gcd_wp Γ hGcd64 hDivR⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_pbt_reduce_hom_pt_wp Γ hGcd hDivE⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_pbt_copy_pt_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_pbt_sh_emit_side_wp Γ hCopy hIsect hRed⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_pbt_sh_split_poly_hom_wp Γ hEval hSide⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_pbt_check_bsp_wf_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_pbt_filter_leaf_step_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_pbt_poly_to_work_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_pbt_filter_node_step_wp Γ hSplit hDot hP2W⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_pbt_filter_poly_in_bsp_wp Γ hCheck hLeaf hNode⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_pbt_cancel_coplanar_seams_wp Γ hEq⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_pbt_dihedral_lt_wp Γ hCmp hMul⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_pbt_pair_pinch_edge_wp Γ hDih⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_pbt_extract_cellular_shells_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_pbt_validate_nesting_input_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_pbt_build_nesting_tree_wp Γ hValN⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_pbt_eval_forest_parity_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_pbt_eval_nested_bool_mask_wp Γ hParF⟩,
    trivial⟩

public theorem brepPolyBoolTotalMod_checkAcyclic : brepPolyBoolTotalMod.checkAcyclic = true := by
  decide +kernel

public theorem brepPolyBoolTotal_allFns_wf : AllFns Fn.Wf brepPolyBoolTotalMod.fns := by
  simp only [AllFns, brepPolyBoolTotalMod, brepPolyBoolTotal_fns]
  exact ⟨brep_pbt_bi_cmp_mag_wf, brep_pbt_bi_cmp_wf, brep_pbt_mag_add_wf, brep_pbt_mag_sub_wf,
    brep_pbt_bi_add_sub_wf, brep_pbt_bi_mul_wf, brep_pbt_eval_plane_hom_wf,
    brep_pbt_plane_dot_sgn_wf, brep_pbt_hom_pt_eq_wf, brep_pbt_hom_edge_isect_wf,
    brep_pbt_bi_gcd_u64_wf, brep_pbt_divrem_shl1_wf, brep_pbt_divrem_sub_trim_wf,
    brep_pbt_divrem_core_loop_wf, brep_pbt_bi_divrem_mag_wf, brep_pbt_bi_divexact_wf,
    brep_pbt_bi_gcd_wf, brep_pbt_reduce_hom_pt_wf, brep_pbt_copy_pt_wf, brep_pbt_sh_emit_side_wf,
    brep_pbt_sh_split_poly_hom_wf, brep_pbt_check_bsp_wf_wf, brep_pbt_filter_leaf_step_wf,
    brep_pbt_poly_to_work_wf, brep_pbt_filter_node_step_wf, brep_pbt_filter_poly_in_bsp_wf,
    brep_pbt_cancel_coplanar_seams_wf, brep_pbt_dihedral_lt_wf, brep_pbt_pair_pinch_edge_wf,
    brep_pbt_extract_cellular_shells_wf, brep_pbt_validate_nesting_input_wf,
    brep_pbt_build_nesting_tree_wf, brep_pbt_eval_forest_parity_wf,
    brep_pbt_eval_nested_bool_mask_wf, trivial⟩

public theorem brepPolyBoolTotalSpecs_sigs :
    brepPolyBoolTotalSpecs.map SpecEntry.sig = brepPolyBoolTotalMod.fns.map Fn.sig := by
  rfl

public theorem brepPolyBoolTotalMod_ok :
    ModuleOk brepPolyBoolTotalEnv brepPolyBoolTotalMod :=
  ModuleOk.ofCanonicalSigs brepPolyBoolTotalMod_checkAcyclic brepPolyBoolTotal_allFns_wf
    brepPolyBoolTotalSpecs_sigs fun Γ hSat => brepPolyBoolTotalSegCert Γ (Env.Sat.nil Γ) hSat

@[expose] public def brepPolyBoolTotalUnit : LeanQbe.T.Native.QbeUnit :=
  ⟨brepPolyBoolTotalMod, brepPolyBoolTotalEnv, brepPolyBoolTotalMod_ok⟩

#assert_std3 brepPolyBoolTotalEnv
#assert_std3 brepPolyBoolTotalSegCert
#assert_std3 brepPolyBoolTotalMod_checkAcyclic
#assert_std3 brepPolyBoolTotal_allFns_wf
#assert_std3 brepPolyBoolTotalSpecs_sigs
#assert_std3 brepPolyBoolTotalMod_ok
#assert_std3 brepPolyBoolTotalUnit

end LeanQbe.T.Examples.BRep.Proofs
