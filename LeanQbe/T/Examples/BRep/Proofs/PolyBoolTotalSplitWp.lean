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

/-! ## 3. `brep_pbt_sh_split_poly_hom_wp` (`10`) -/

private theorem pbt_sh_eval_le0_iff {limbs : List Nat} {e : PbtNumModel} (hWf : PbtNumWf limbs e) :
    (e.len = 0 ∨ e.neg = 1) ↔ pbtNumVal limbs e ≤ 0 := by
  have hZ := pbtNumVal_eq_zero_iff hWf
  have hL := pbtNumVal_lt_zero_iff hWf
  have hG := pbtNumVal_gt_zero_iff hWf
  have hN := hWf.2.2.1
  constructor
  · rintro (h0 | h1)
    · have := hZ.mpr h0; omega
    · by_cases hl : e.len = 0
      · have := hZ.mpr hl; omega
      · have := hL.mpr ⟨by omega, h1⟩; omega
  · intro hle
    by_cases hl : e.len = 0
    · exact Or.inl hl
    · by_cases hn : e.neg = 1
      · exact Or.inr hn
      · have := hG.mpr ⟨by omega, by omega⟩; omega

private theorem pbt_sh_eval_ge0_iff {limbs : List Nat} {e : PbtNumModel} (hWf : PbtNumWf limbs e) :
    (e.len = 0 ∨ e.neg = 0) ↔ 0 ≤ pbtNumVal limbs e := by
  have hZ := pbtNumVal_eq_zero_iff hWf
  have hL := pbtNumVal_lt_zero_iff hWf
  have hG := pbtNumVal_gt_zero_iff hWf
  have hN := hWf.2.2.1
  constructor
  · rintro (h0 | h0)
    · have := hZ.mpr h0; omega
    · by_cases hl : e.len = 0
      · have := hZ.mpr hl; omega
      · have := hG.mpr ⟨by omega, h0⟩; omega
  · intro hge
    by_cases hl : e.len = 0
    · exact Or.inl hl
    · by_cases hn : e.neg = 0
      · exact Or.inr hn
      · have := hL.mpr ⟨by omega, by omega⟩; omega

private theorem pbt_sh_straddle_iff {limbs : List Nat} {e0 e1 : PbtNumModel}
    (h0 : PbtNumWf limbs e0) (h1 : PbtNumWf limbs e1) :
    (e0.len ≠ 0 ∧ e1.len ≠ 0 ∧ e0.neg ≠ e1.neg) ↔
    ((pbtNumVal limbs e0 < 0 ∧ 0 < pbtNumVal limbs e1) ∨
     (0 < pbtNumVal limbs e0 ∧ pbtNumVal limbs e1 < 0)) := by
  have hL0 := pbtNumVal_lt_zero_iff h0; have hG0 := pbtNumVal_gt_zero_iff h0
  have hL1 := pbtNumVal_lt_zero_iff h1; have hG1 := pbtNumVal_gt_zero_iff h1
  have hN0 := h0.2.2.1; have hN1 := h1.2.2.1
  constructor
  · rintro ⟨hl0, hl1, hne⟩
    by_cases hn0 : e0.neg = 0
    · exact Or.inr ⟨hG0.mpr ⟨by omega, hn0⟩, hL1.mpr ⟨by omega, by omega⟩⟩
    · exact Or.inl ⟨hL0.mpr ⟨by omega, by omega⟩, hG1.mpr ⟨by omega, by omega⟩⟩
  · rintro (⟨hlt, hgt⟩ | ⟨hgt, hlt⟩)
    · have a := hL0.mp hlt; have b := hG1.mp hgt; exact ⟨by omega, by omega, by omega⟩
    · have a := hG0.mp hgt; have b := hL1.mp hlt; exact ⟨by omega, by omega, by omega⟩

private theorem pbt_sh_any_iff (limbs : List Nat) (verts : List PbtHomPtModel)
    (inPoly : PbtPolyModel) (pl : HomPlane3) (hVsLe : inPoly.vStart ≤ verts.length)
    (hVcLe : inPoly.vCount ≤ verts.length - inPoly.vStart) (pred : Int → Bool) :
    ((pbtPolyVerts limbs verts inPoly).any fun p => pred (evalHomPlaneInt p pl)) = true ↔
    ∃ (k : Nat) (hk : k < inPoly.vCount),
      pred (evalHomPlaneInt ((verts[inPoly.vStart + k]'(by omega)).toHomPt3 limbs) pl) = true := by
  unfold pbtPolyVerts; simp only [List.any_eq_true, List.mem_map]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, hp⟩
    rw [List.mem_iff_getElem] at hv; obtain ⟨k, hk, rfl⟩ := hv
    have hlen : ((verts.drop inPoly.vStart).take inPoly.vCount).length = inPoly.vCount := by
      simp; omega
    have hk' : k < inPoly.vCount := by omega
    refine ⟨k, hk', ?_⟩
    simpa [List.getElem_take, List.getElem_drop] using hp
  · rintro ⟨k, hk, hp⟩
    refine ⟨_, ⟨verts[inPoly.vStart + k]'(by omega), ?_, rfl⟩, hp⟩
    rw [List.mem_iff_getElem]
    have hlen : ((verts.drop inPoly.vStart).take inPoly.vCount).length = inPoly.vCount := by
      simp; omega
    exact ⟨k, by omega, by simp [List.getElem_take, List.getElem_drop]⟩

private theorem pbt_sh_polyVerts_getD (limbs : List Nat) (verts : List PbtHomPtModel)
    (inPoly : PbtPolyModel) (hVsLe : inPoly.vStart ≤ verts.length)
    (hVcLe : inPoly.vCount ≤ verts.length - inPoly.vStart) {k : Nat} (hk : k < inPoly.vCount) :
    (pbtPolyVerts limbs verts inPoly).getD k default =
      (verts[inPoly.vStart + k]'(by omega)).toHomPt3 limbs := by
  unfold pbtPolyVerts
  have hlen : ((verts.drop inPoly.vStart).take inPoly.vCount).length = inPoly.vCount := by
    simp; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega),
    Option.getD_some, List.getElem_map, List.getElem_take, List.getElem_drop]

public theorem bv64_ult_t {a b : BitVec 64} (h : a.ult b = true) : a.toNat < b.toNat := by
  simp [BitVec.ult] at h; exact h

public theorem bv64_ult_f {a b : BitVec 64} (h : a.ult b = false) : b.toNat ≤ a.toNat := by
  simp [BitVec.ult] at h; exact h

public theorem bv64_ule_f {a b : BitVec 64} (h : a.ule b = false) : b.toNat < a.toNat := by
  simp [BitVec.ule] at h; exact h

private def PbtShSideHeap (ctxPtr polyTmpPtr arenaPtr vertsPtr evalPtr : BitVec 64)
    (vCap evalCap pad : Nat) (verts extra : List PbtHomPtModel) (evals : List PbtNumModel)
    (st : PbtArenaState) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 ctxPtr [arenaPtr, vertsPtr, BitVec.ofNat 64 verts.length, BitVec.ofNat 64 vCap,
      evalPtr, BitVec.ofNat 64 evalCap, polyTmpPtr, BitVec.ofNat 64 pad] ⋆
    PbtArenaAt arenaPtr st ⋆ PbtHomPtArrayAt vertsPtr (verts ++ extra) ⋆
    PbtHomPtSlots (vertsPtr + BitVec.ofNat 64 (128 * (verts.length + extra.length)))
      (vCap - (verts.length + extra.length)) ⋆
    PbtNumArrayAt evalPtr evals ⋆
    PbtNumSlots (evalPtr + BitVec.ofNat 64 (32 * evals.length)) (evalCap - evals.length) ⋆ R

private def PbtShHeap (ctxPtr polyTmpPtr arenaPtr vertsPtr evalPtr outNegPtr outPosPtr : BitVec 64)
    (vCap evalCap pad : Nat) (verts extra : List PbtHomPtModel) (evals : List PbtNumModel)
    (st : PbtArenaState) (mR : Mem 64) : Mem 64 → Prop :=
  array64 ctxPtr [arenaPtr, vertsPtr, BitVec.ofNat 64 verts.length, BitVec.ofNat 64 vCap,
      evalPtr, BitVec.ofNat 64 evalCap, polyTmpPtr, BitVec.ofNat 64 pad] ⋆
    PbtArenaAt arenaPtr st ⋆ PbtHomPtArrayAt vertsPtr (verts ++ extra) ⋆
    PbtHomPtSlots (vertsPtr + BitVec.ofNat 64 (128 * (verts.length + extra.length)))
      (vCap - (verts.length + extra.length)) ⋆
    PbtNumArrayAt evalPtr evals ⋆
    PbtNumSlots (evalPtr + BitVec.ofNat 64 (32 * evals.length)) (evalCap - evals.length) ⋆
    PbtPolySlot outNegPtr ⋆ PbtPolySlot outPosPtr ⋆ Eq mR

private def PbtShEmitCore (isNeg : Bool) (st0 : PbtArenaState) (verts : List PbtHomPtModel)
    (inPoly : PbtPolyModel) (pl : PbtHomPlaneModel) (evals : List PbtNumModel)
    (vCap : Nat) (pref : List PbtHomPtModel) (i curV : Nat)
    (st : PbtArenaState) (extra : List PbtHomPtModel) : Prop :=
  st.Wf ∧ st0.Extends st ∧ i ≤ inPoly.vCount ∧
  curV = verts.length + pref.length + extra.length ∧ curV ≤ vCap ∧
  (∀ v ∈ extra, PbtHomPtValidInArena st v) ∧
  (∀ t (ht : t < evals.length), PbtNumInArena st (evals[t]'ht)) ∧
  extra.map (PbtHomPtModel.toHomPt3 st.limbs) =
    (List.range i).flatMap fun idx =>
      let pts := pbtPolyVerts st0.limbs verts inPoly
      let j := if idx + 1 < inPoly.vCount then idx + 1 else 0
      (if isNeg then pbtShEmitEdgeNeg else pbtShEmitEdgePos)
        (pl.toHomPlane3 st0.limbs) (pts.getD idx default) (pts.getD j default)

private theorem pbt_sh_close_ctx_err {ctxPtr polyTmpPtr arenaPtr vertsPtr evalPtr
    outNegPtr outPosPtr : BitVec 64} {st : PbtArenaState} {verts extra : List PbtHomPtModel}
    {evals : List PbtNumModel} {vCap evalCap pad : Nat} {mR m : Mem 64}
    (hVLe : verts.length + extra.length ≤ vCap) (hVCap : vCap ≤ pbtMaxCount)
    (hELe : evals.length ≤ evalCap) (hECap : evalCap ≤ pbtMaxCount) (hPad : pad < 2 ^ 64)
    (hInV : ∀ v ∈ verts, PbtHomPtInArena st v)
    (hm : PbtShHeap ctxPtr polyTmpPtr arenaPtr vertsPtr evalPtr outNegPtr outPosPtr
      vCap evalCap pad verts extra evals st mR m) :
    (PbtCtxSplitAt ctxPtr polyTmpPtr st verts vCap evalCap ⋆
      PbtPolySlot outNegPtr ⋆ PbtPolySlot outPosPtr ⋆ Eq mR) m := by
  unfold PbtShHeap at hm; rw [pbtHomPtArrayAt_append] at hm
  have h1 := pbtHomPtArrayAt_to_slots _ extra
    (fperm% hm : (PbtHomPtArrayAt (vertsPtr + BitVec.ofNat 64 (128 * verts.length)) extra ⋆ _) m)
  have hAddr : vertsPtr + BitVec.ofNat 64 (128 * verts.length) +
      BitVec.ofNat 64 (128 * extra.length) =
      vertsPtr + BitVec.ofNat 64 (128 * (verts.length + extra.length)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mul_add, Nat.add_mod_mod]
  rw [← hAddr] at h1
  have h2 : (PbtHomPtSlots (vertsPtr + BitVec.ofNat 64 (128 * verts.length))
      (extra.length + (vCap - (verts.length + extra.length))) ⋆
      (array64 ctxPtr [arenaPtr, vertsPtr, BitVec.ofNat 64 verts.length, BitVec.ofNat 64 vCap,
        evalPtr, BitVec.ofNat 64 evalCap, polyTmpPtr, BitVec.ofNat 64 pad] ⋆
      PbtArenaAt arenaPtr st ⋆ PbtHomPtArrayAt vertsPtr verts ⋆
      PbtNumArrayAt evalPtr evals ⋆
      PbtNumSlots (evalPtr + BitVec.ofNat 64 (32 * evals.length)) (evalCap - evals.length) ⋆
      PbtPolySlot outNegPtr ⋆ PbtPolySlot outPosPtr ⋆ Eq mR)) m := by
    rw [pbtHomPtSlots_append]; exact fperm% h1
  rw [show extra.length + (vCap - (verts.length + extra.length)) = vCap - verts.length by omega]
    at h2
  have h3 := pbtNumArrayAt_to_slots evalPtr evals
    (fperm% h2 : (PbtNumArrayAt evalPtr evals ⋆ _) m)
  have h4 : (PbtNumSlots evalPtr (evals.length + (evalCap - evals.length)) ⋆
      (array64 ctxPtr [arenaPtr, vertsPtr, BitVec.ofNat 64 verts.length, BitVec.ofNat 64 vCap,
        evalPtr, BitVec.ofNat 64 evalCap, polyTmpPtr, BitVec.ofNat 64 pad] ⋆
      PbtArenaAt arenaPtr st ⋆ PbtHomPtArrayAt vertsPtr verts ⋆
      PbtHomPtSlots (vertsPtr + BitVec.ofNat 64 (128 * verts.length)) (vCap - verts.length) ⋆
      PbtPolySlot outNegPtr ⋆ PbtPolySlot outPosPtr ⋆ Eq mR)) m := by
    rw [pbtNumSlots_append]; exact fperm% h3
  rw [show evals.length + (evalCap - evals.length) = evalCap by omega] at h4
  obtain ⟨mL, mRest, hu, hdj, hL, hRest⟩ := sep_iff.mp
    (fperm% h4 : ((array64 ctxPtr _ ⋆ PbtArenaAt arenaPtr st ⋆ PbtHomPtArrayAt vertsPtr verts ⋆
      PbtHomPtSlots (vertsPtr + BitVec.ofNat 64 (128 * verts.length)) (vCap - verts.length) ⋆
      PbtNumSlots evalPtr evalCap) ⋆ (PbtPolySlot outNegPtr ⋆ PbtPolySlot outPosPtr ⋆ Eq mR)) m)
  have hRes : (PbtCtxSplitAt ctxPtr polyTmpPtr st verts vCap evalCap ⋆
      (PbtPolySlot outNegPtr ⋆ PbtPolySlot outPosPtr ⋆ Eq mR)) m :=
    sep_iff.mpr ⟨mL, mRest, hu, hdj,
      ⟨arenaPtr, vertsPtr, evalPtr, pad, by omega, hVCap, hECap, hPad, hInV, hL⟩, hRest⟩
  exact fperm% hRes

public theorem pbt_sh_map_toHomPt3_extends {s1 s2 : PbtArenaState} {xs : List PbtHomPtModel}
    (h1 : s1.Wf) (h2 : s2.Wf) (hE : s1.Extends s2)
    (hIn : ∀ v ∈ xs, PbtHomPtInArena s1 v) :
    xs.map (PbtHomPtModel.toHomPt3 s2.limbs) = xs.map (PbtHomPtModel.toHomPt3 s1.limbs) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons]
    rw [(pbtHomPtInArena_extends h1 h2 hE (hIn x (by simp))).2,
      ih fun v hv => hIn v (by simp [hv])]

private theorem pbt_sh_ctx_set_vlen {ctxPtr arenaPtr vertsPtr evalPtr polyTmpPtr : BitVec 64}
    {vLen vCap evalCap pad vLenNew : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 ctxPtr [arenaPtr, vertsPtr, BitVec.ofNat 64 vLen, BitVec.ofNat 64 vCap,
        evalPtr, BitVec.ofNat 64 evalCap, polyTmpPtr, BitVec.ofNat 64 pad] ⋆ R) m) :
    storeOk m i64 (ctxPtr + 16#64) ∧
    (array64 ctxPtr [arenaPtr, vertsPtr, BitVec.ofNat 64 vLenNew, BitVec.ofNat 64 vCap,
        evalPtr, BitVec.ofNat 64 evalCap, polyTmpPtr, BitVec.ofNat 64 pad] ⋆ R)
      (storeMem m i64 (ctxPtr + 16#64) (BitVec.ofNat 64 vLenNew)) := by
  rw [array64_eight_eq_pbt] at hm
  obtain ⟨ok, hm'⟩ := store_cell64 (BitVec.ofNat 64 vLenNew)
    (fperm% hm : (cell64 (ctxPtr + 16#64) (BitVec.ofNat 64 vLen) ⋆ _) m)
  refine ⟨ok, ?_⟩; rw [array64_eight_eq_pbt]; exact fperm% hm'

private theorem pbt_sh_emit_step {isNeg : Bool} {st0 st1 st2 : PbtArenaState}
    {verts pref extra : List PbtHomPtModel} {inPoly : PbtPolyModel} {pl : PbtHomPlaneModel}
    {evals : List PbtNumModel} {vCap i j : Nat} {e0 e1 : List PbtHomPtModel}
    (hVsLe : inPoly.vStart ≤ verts.length)
    (hVcLe : inPoly.vCount ≤ verts.length - inPoly.vStart)
    (hiLt : i < inPoly.vCount) (hjLt : j < inPoly.vCount)
    (hjEq : j = if i + 1 < inPoly.vCount then i + 1 else 0)
    (hCore : PbtShEmitCore isNeg st0 verts inPoly pl evals vCap pref i
      (verts.length + pref.length + extra.length) st1 extra)
    (hWf2 : st2.Wf) (hE12 : st1.Extends st2)
    (hCap2 : verts.length + pref.length + (extra ++ e0 ++ e1).length ≤ vCap)
    (hV0 : ∀ v ∈ e0, PbtHomPtValidInArena st2 v)
    (hV1 : ∀ v ∈ e1, PbtHomPtValidInArena st2 v)
    (hM0 : e0.map (PbtHomPtModel.toHomPt3 st2.limbs) =
      if (if isNeg then
            evalHomPlaneInt ((verts[inPoly.vStart + i]'(by omega)).toHomPt3 st0.limbs)
              (pl.toHomPlane3 st0.limbs) ≤ 0
          else
            0 ≤ evalHomPlaneInt ((verts[inPoly.vStart + i]'(by omega)).toHomPt3 st0.limbs)
              (pl.toHomPlane3 st0.limbs))
      then [(verts[inPoly.vStart + i]'(by omega)).toHomPt3 st0.limbs] else [])
    (hM1 : e1.map (PbtHomPtModel.toHomPt3 st2.limbs) =
      if ((evalHomPlaneInt ((verts[inPoly.vStart + i]'(by omega)).toHomPt3 st0.limbs)
            (pl.toHomPlane3 st0.limbs) < 0 ∧
           0 < evalHomPlaneInt ((verts[inPoly.vStart + j]'(by omega)).toHomPt3 st0.limbs)
            (pl.toHomPlane3 st0.limbs)) ∨
          (0 < evalHomPlaneInt ((verts[inPoly.vStart + i]'(by omega)).toHomPt3 st0.limbs)
            (pl.toHomPlane3 st0.limbs) ∧
           evalHomPlaneInt ((verts[inPoly.vStart + j]'(by omega)).toHomPt3 st0.limbs)
            (pl.toHomPlane3 st0.limbs) < 0))
      then [pbtReduceHomPt (homEdgeIsect ((verts[inPoly.vStart + i]'(by omega)).toHomPt3 st0.limbs)
              ((verts[inPoly.vStart + j]'(by omega)).toHomPt3 st0.limbs)
              (evalHomPlaneInt ((verts[inPoly.vStart + i]'(by omega)).toHomPt3 st0.limbs)
                (pl.toHomPlane3 st0.limbs))
              (evalHomPlaneInt ((verts[inPoly.vStart + j]'(by omega)).toHomPt3 st0.limbs)
                (pl.toHomPlane3 st0.limbs)))]
      else []) :
    PbtShEmitCore isNeg st0 verts inPoly pl evals vCap pref (i + 1)
      (verts.length + pref.length + (extra ++ e0 ++ e1).length) st2 (extra ++ e0 ++ e1) := by
  rcases hCore with ⟨hWf1, hE01, _, _, _, hExtraV, hEvIn1, hMap1⟩
  refine ⟨hWf2, pbtArenaExtends_trans hE01 hE12, by omega, rfl, hCap2, ?_,
    fun t ht => (pbtNumInArena_extends hWf1 hWf2 hE12 (hEvIn1 t ht)).1, ?_⟩
  · intro v hv; simp only [List.mem_append] at hv
    rcases hv with (hv | hv) | hv
    · exact pbtHomPtValidInArena_extends hWf1 hWf2 hE12 (hExtraV v hv)
    · exact hV0 v hv
    · exact hV1 v hv
  · rw [List.map_append, List.map_append,
      pbt_sh_map_toHomPt3_extends hWf1 hWf2 hE12 (fun v hv => (hExtraV v hv).1),
      hMap1, hM0, hM1, List.append_assoc, pbt_range_flatMap_succ]
    congr 1; dsimp only
    rw [← hjEq, pbt_sh_polyVerts_getD st0.limbs verts inPoly hVsLe hVcLe hiLt,
      pbt_sh_polyVerts_getD st0.limbs verts inPoly hVsLe hVcLe hjLt]
    cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, pbtShEmitEdgeNeg,
      pbtShEmitEdgePos] <;>
    · congr 1; by_cases hS :
        (evalHomPlaneInt ((verts[inPoly.vStart + i]'(by omega)).toHomPt3 st0.limbs)
          (pl.toHomPlane3 st0.limbs) < 0 ∧
         0 < evalHomPlaneInt ((verts[inPoly.vStart + j]'(by omega)).toHomPt3 st0.limbs)
          (pl.toHomPlane3 st0.limbs)) ∨
        (0 < evalHomPlaneInt ((verts[inPoly.vStart + i]'(by omega)).toHomPt3 st0.limbs)
          (pl.toHomPlane3 st0.limbs) ∧
         evalHomPlaneInt ((verts[inPoly.vStart + j]'(by omega)).toHomPt3 st0.limbs)
          (pl.toHomPlane3 st0.limbs) < 0)
      · have hB : ((decide (evalHomPlaneInt ((verts[inPoly.vStart + i]'(by omega)).toHomPt3
              st0.limbs) (pl.toHomPlane3 st0.limbs) < 0) &&
            decide (0 < evalHomPlaneInt ((verts[inPoly.vStart + j]'(by omega)).toHomPt3
              st0.limbs) (pl.toHomPlane3 st0.limbs))) ||
           (decide (0 < evalHomPlaneInt ((verts[inPoly.vStart + i]'(by omega)).toHomPt3
              st0.limbs) (pl.toHomPlane3 st0.limbs)) &&
            decide (evalHomPlaneInt ((verts[inPoly.vStart + j]'(by omega)).toHomPt3
              st0.limbs) (pl.toHomPlane3 st0.limbs) < 0))) = true := by
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; exact hS
        simp [hS, hB]
      · have hB : ((decide (evalHomPlaneInt ((verts[inPoly.vStart + i]'(by omega)).toHomPt3
              st0.limbs) (pl.toHomPlane3 st0.limbs) < 0) &&
            decide (0 < evalHomPlaneInt ((verts[inPoly.vStart + j]'(by omega)).toHomPt3
              st0.limbs) (pl.toHomPlane3 st0.limbs))) ||
           (decide (0 < evalHomPlaneInt ((verts[inPoly.vStart + i]'(by omega)).toHomPt3
              st0.limbs) (pl.toHomPlane3 st0.limbs)) &&
            decide (evalHomPlaneInt ((verts[inPoly.vStart + j]'(by omega)).toHomPt3
              st0.limbs) (pl.toHomPlane3 st0.limbs) < 0))) = false := by
          rw [Bool.eq_false_iff]; intro hT
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hT; exact hS hT
        simp [hS, hB]

private theorem pbt_sh_copy_call {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {ctxPtr polyTmpPtr arenaPtr vertsPtr evalPtr curV i : BitVec 64}
    {vCap evalCap pad vStart : Nat} {verts extra : List PbtHomPtModel}
    {evals : List PbtNumModel} {st : PbtArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hCopy : Γ.Has "brep_pbt_copy_pt" brepPbtCopyPtSpec)
    (hVs64 : (BitVec.ofNat 64 vStart).toNat = vStart)
    (hVLenLt : verts.length ≤ pbtMaxCount)
    (hSrcLt : vStart + i.toNat < verts.length)
    (hCurEq : curV.toNat = verts.length + extra.length) (hCurLt : curV.toNat < vCap)
    (hm : PbtShSideHeap ctxPtr polyTmpPtr arenaPtr vertsPtr evalPtr
      vCap evalCap pad verts extra evals st R m)
    (hCont : ∀ m',
      PbtShSideHeap ctxPtr polyTmpPtr arenaPtr vertsPtr evalPtr
        vCap evalCap pad verts (extra ++ [verts[vStart + i.toNat]'hSrcLt]) evals st R m' →
      wp Γ Q X (k (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "brep_pbt_copy_pt"
      (Arg.var (vertsPtr + curV * (128 : BitVec 64)),
       Arg.var (vertsPtr + (BitVec.ofNat 64 vStart + i) * (128 : BitVec 64)), ()) k) m := by
  unfold PbtShSideHeap at hm
  have hSp : vCap - (verts.length + extra.length) =
      (vCap - (verts.length + extra.length + 1)) + 1 := by omega
  rw [hSp] at hm; simp only [PbtHomPtSlots] at hm
  have hNxt : vertsPtr + BitVec.ofNat 64 (128 * (verts.length + extra.length)) + 128#64 =
      vertsPtr + BitVec.ofNat 64 (128 * (verts.length + (extra.length + 1))) := by
    have := bv64_mul_const_add vertsPtr 128 (verts.length + extra.length)
    rw [show BitVec.ofNat 64 128 = 128#64 from rfl] at this; simpa [Nat.add_assoc] using this
  rw [hNxt] at hm
  have hViIdx : (BitVec.ofNat 64 vStart + i).toNat = vStart + i.toNat := by
    rw [BitVec.toNat_add, hVs64, Nat.mod_eq_of_lt]; simp [pbtMaxCount] at hVLenLt; omega
  have hViM : vertsPtr + (BitVec.ofNat 64 vStart + i) * (128 : BitVec 64) =
      vertsPtr + BitVec.ofNat 64 (128 * (vStart + i.toNat)) := by rw [bv64_mul128_pbt, hViIdx]
  have hDstM : vertsPtr + curV * (128 : BitVec 64) =
      vertsPtr + BitVec.ofNat 64 (128 * (verts.length + extra.length)) := by
    rw [bv64_mul128_pbt, hCurEq]
  apply wp_call_of_spec; apply hCopy; dsimp only [vals, Arg.val, brepPbtCopyPtSpec]
  refine ⟨verts[vStart + i.toNat]'hSrcLt, _, by rw [hDstM]; exact fperm% hm, ?_, ?_⟩
  · intro mS hmS
    have hR := pbtHomPtArrayAt_ro (i := vStart + i.toNat) (by simp; omega)
      (fperm% hmS : (PbtHomPtArrayAt vertsPtr (verts ++ extra) ⋆ _) mS)
    rw [List.getElem_append_left hSrcLt] at hR; rw [hViM]; exact hR
  · intro m' hm'
    rw [hDstM] at hm'
    apply hCont m'; unfold PbtShSideHeap
    rw [← List.append_assoc, pbtHomPtArrayAt_snoc, List.length_append]
    simp only [List.length_append, List.length_singleton]
    exact fperm% hm'

private theorem pbt_sh_isect_call {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {ctxPtr polyTmpPtr arenaPtr vertsPtr evalPtr curV i j : BitVec 64}
    {vCap evalCap pad vStart : Nat} {verts extra : List PbtHomPtModel}
    {evals : List PbtNumModel} {st : PbtArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hIsect : Γ.Has "brep_pbt_hom_edge_isect" brepPbtHomEdgeIsectSpec)
    (hVs64 : (BitVec.ofNat 64 vStart).toNat = vStart)
    (hVLenLt : verts.length ≤ pbtMaxCount)
    (hiLt : vStart + i.toNat < verts.length) (hjLt : vStart + j.toNat < verts.length)
    (heiLt : i.toNat < evals.length) (hejLt : j.toNat < evals.length)
    (hCurEq : curV.toNat = verts.length + extra.length) (hCurLt : curV.toNat < vCap)
    (hInI : PbtHomPtInArena st (verts[vStart + i.toNat]'hiLt))
    (hInJ : PbtHomPtInArena st (verts[vStart + j.toNat]'hjLt))
    (hInEi : PbtNumInArena st (evals[i.toNat]'heiLt))
    (hInEj : PbtNumInArena st (evals[j.toNat]'hejLt))
    (hVal : (0 < (verts[vStart + i.toNat]'hiLt).w.len ∧ (verts[vStart + i.toNat]'hiLt).w.neg = 0) ∧
            (0 < (verts[vStart + j.toNat]'hjLt).w.len ∧ (verts[vStart + j.toNat]'hjLt).w.neg = 0) ∧
            0 < (evals[i.toNat]'heiLt).len ∧ 0 < (evals[j.toNat]'hejLt).len ∧
            (evals[i.toNat]'heiLt).neg ≠ (evals[j.toNat]'hejLt).neg)
    (hm : PbtShSideHeap ctxPtr polyTmpPtr arenaPtr vertsPtr evalPtr
      vCap evalCap pad verts extra evals st R m)
    (hCap : ∀ st' m', st'.Wf → st.Extends st' →
      PbtShSideHeap ctxPtr polyTmpPtr arenaPtr vertsPtr evalPtr
        vCap evalCap pad verts extra evals st' R m' →
      wp Γ Q X (k (5#64, ())) m')
    (hOk : ∀ st' res m', st'.Wf → st.Extends st' →
      PbtHomPtValidInArena st' res →
      res.toHomPt3 st'.limbs = homEdgeIsect ((verts[vStart + i.toNat]'hiLt).toHomPt3 st.limbs)
        ((verts[vStart + j.toNat]'hjLt).toHomPt3 st.limbs)
        (pbtNumVal st.limbs (evals[i.toNat]'heiLt)) (pbtNumVal st.limbs (evals[j.toNat]'hejLt)) →
      PbtShSideHeap ctxPtr polyTmpPtr arenaPtr vertsPtr evalPtr
        vCap evalCap pad verts (extra ++ [res]) evals st' R m' →
      wp Γ Q X (k (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_pbt_hom_edge_isect"
      (Arg.var arenaPtr,
       Arg.var (vertsPtr + (BitVec.ofNat 64 vStart + i) * (128 : BitVec 64)),
       Arg.var (vertsPtr + (BitVec.ofNat 64 vStart + j) * (128 : BitVec 64)),
       Arg.var (evalPtr + i * (32 : BitVec 64)), Arg.var (evalPtr + j * (32 : BitVec 64)),
       Arg.var (vertsPtr + curV * (128 : BitVec 64)), ()) k) m := by
  unfold PbtShSideHeap at hm
  have hSp : vCap - (verts.length + extra.length) =
      (vCap - (verts.length + extra.length + 1)) + 1 := by omega
  rw [hSp] at hm; simp only [PbtHomPtSlots] at hm
  have hNxt : vertsPtr + BitVec.ofNat 64 (128 * (verts.length + extra.length)) + 128#64 =
      vertsPtr + BitVec.ofNat 64 (128 * (verts.length + (extra.length + 1))) := by
    have := bv64_mul_const_add vertsPtr 128 (verts.length + extra.length)
    rw [show BitVec.ofNat 64 128 = 128#64 from rfl] at this; simpa [Nat.add_assoc] using this
  rw [hNxt] at hm
  have hViIdx : (BitVec.ofNat 64 vStart + i).toNat = vStart + i.toNat := by
    rw [BitVec.toNat_add, hVs64, Nat.mod_eq_of_lt]; simp [pbtMaxCount] at hVLenLt; omega
  have hVjIdx : (BitVec.ofNat 64 vStart + j).toNat = vStart + j.toNat := by
    rw [BitVec.toNat_add, hVs64, Nat.mod_eq_of_lt]; simp [pbtMaxCount] at hVLenLt; omega
  have hViM : vertsPtr + (BitVec.ofNat 64 vStart + i) * (128 : BitVec 64) =
      vertsPtr + BitVec.ofNat 64 (128 * (vStart + i.toNat)) := by rw [bv64_mul128_pbt, hViIdx]
  have hVjM : vertsPtr + (BitVec.ofNat 64 vStart + j) * (128 : BitVec 64) =
      vertsPtr + BitVec.ofNat 64 (128 * (vStart + j.toNat)) := by rw [bv64_mul128_pbt, hVjIdx]
  have hDstM : vertsPtr + curV * (128 : BitVec 64) =
      vertsPtr + BitVec.ofNat 64 (128 * (verts.length + extra.length)) := by
    rw [bv64_mul128_pbt, hCurEq]
  apply wp_call_of_spec; apply hIsect; dsimp only [vals, Arg.val, brepPbtHomEdgeIsectSpec]
  refine ⟨st, verts[vStart + i.toNat]'hiLt, verts[vStart + j.toNat]'hjLt,
    evals[i.toNat]'heiLt, evals[j.toNat]'hejLt, _, hInI, hInJ, hInEi, hInEj,
    by rw [hDstM]; exact fperm% hm, ?_, ?_⟩
  · intro mS hmS
    have hA := (fperm% hmS : (PbtHomPtArrayAt vertsPtr (verts ++ extra) ⋆ _) mS)
    have hE := (fperm% hmS : (PbtNumArrayAt evalPtr evals ⋆ _) mS)
    have hRi := pbtHomPtArrayAt_ro (i := vStart + i.toNat) (by simp; omega) hA
    have hRj := pbtHomPtArrayAt_ro (i := vStart + j.toNat) (by simp; omega) hA
    rw [List.getElem_append_left hiLt] at hRi; rw [List.getElem_append_left hjLt] at hRj
    refine ⟨by rw [hViM]; exact hRi, by rw [hVjM]; exact hRj,
      by rw [bv64_mul32_pbt]; exact pbtNumArrayAt_ro heiLt hE,
      by rw [bv64_mul32_pbt]; exact pbtNumArrayAt_ro hejLt hE⟩
  · intro rc st' m' hrc hWf' hExt' hInvIff _ h1 hNe1
    rcases hrc with rfl | rfl | rfl
    · obtain ⟨_, res, hResV, hResEq, hm1⟩ := h1 rfl
      rw [hDstM] at hm1
      exact hOk st' res m' hWf' hExt' hResV hResEq (by
        unfold PbtShSideHeap
        rw [← List.append_assoc, pbtHomPtArrayAt_snoc, List.length_append]
        simp only [List.length_append, List.length_singleton]
        exact fperm% hm1)
    · have hm5 := hNe1 (by decide); rw [hDstM] at hm5
      exact hCap st' m' hWf' hExt' (by
        unfold PbtShSideHeap; rw [hSp]; simp only [PbtHomPtSlots, hNxt]; exact fperm% hm5)
    · exact absurd hVal (hInvIff.mp rfl)

private theorem pbtHomPtAt_to_slot_sep {p : BitVec 64} {pt : PbtHomPtModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (PbtHomPtAt p pt ⋆ R) m) :
    (PbtHomPtSlot p ⋆ R) m := by
  unfold PbtHomPtAt at hm
  have h0 := pbtNumAt_to_slot_sep (fperm% hm : (PbtNumAt p pt.x ⋆ _) m)
  have h1 := pbtNumAt_to_slot_sep (fperm% h0 : (PbtNumAt (p + 32#64) pt.y ⋆ _) m)
  have h2 := pbtNumAt_to_slot_sep (fperm% h1 : (PbtNumAt (p + 64#64) pt.z ⋆ _) m)
  have h3 := pbtNumAt_to_slot_sep (fperm% h2 : (PbtNumAt (p + 96#64) pt.w ⋆ _) m)
  unfold PbtHomPtSlot; exact fperm% h3

private theorem pbt_sh_reduce_call {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {ctxPtr polyTmpPtr arenaPtr vertsPtr evalPtr curV : BitVec 64}
    {st : PbtArenaState} {verts extra : List PbtHomPtModel} {res : PbtHomPtModel}
    {evals : List PbtNumModel} {vCap evalCap pad : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hReduce : Γ.Has "brep_pbt_reduce_hom_pt" brepPbtReduceHomPtSpec)
    (hCurEq : curV.toNat = verts.length + extra.length) (hCurLt : curV.toNat < vCap)
    (hResV : PbtHomPtValidInArena st res)
    (hm : PbtShSideHeap ctxPtr polyTmpPtr arenaPtr vertsPtr evalPtr
      vCap evalCap pad verts (extra ++ [res]) evals st R m)
    (hCap : ∀ st' m', st'.Wf → st.Extends st' →
      PbtShSideHeap ctxPtr polyTmpPtr arenaPtr vertsPtr evalPtr
        vCap evalCap pad verts extra evals st' R m' →
      wp Γ Q X (k (5#64, ())) m')
    (hOk : ∀ st' res2 m', st'.Wf → st.Extends st' →
      PbtHomPtValidInArena st' res2 →
      res2.toHomPt3 st'.limbs = pbtReduceHomPt (res.toHomPt3 st.limbs) →
      PbtShSideHeap ctxPtr polyTmpPtr arenaPtr vertsPtr evalPtr
        vCap evalCap pad verts (extra ++ [res2]) evals st' R m' →
      wp Γ Q X (k (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64])
      "brep_pbt_reduce_hom_pt"
      (Arg.var arenaPtr, Arg.var (vertsPtr + curV * (128 : BitVec 64)), ()) k) m := by
  unfold PbtShSideHeap at hm
  rw [← List.append_assoc, pbtHomPtArrayAt_snoc, List.length_append] at hm
  simp only [List.length_append, List.length_singleton] at hm
  have hDstM : vertsPtr + curV * (128 : BitVec 64) =
      vertsPtr + BitVec.ofNat 64 (128 * (verts.length + extra.length)) := by
    rw [bv64_mul128_pbt, hCurEq]
  apply wp_call_of_spec; apply hReduce; dsimp only [vals, Arg.val, brepPbtReduceHomPtSpec]
  refine ⟨st, res, _, hResV.1, by rw [hDstM]; exact fperm% hm, ?_⟩
  intro rc st' m' hrc hWf' hExt' hInvIff _ _ h1 hNe1
  rcases hrc with rfl | rfl | rfl
  · obtain ⟨_, _, res2, hRes2V, hRes2Eq, hm1⟩ := h1 rfl
    rw [hDstM] at hm1
    exact hOk st' res2 m' hWf' hExt' hRes2V hRes2Eq (by
      unfold PbtShSideHeap
      rw [← List.append_assoc, pbtHomPtArrayAt_snoc, List.length_append]
      simp only [List.length_append, List.length_singleton]
      exact fperm% hm1)
  · have hm5 := hNe1 (by decide); rw [hDstM] at hm5
    have hSlot := pbtHomPtAt_to_slot_sep (fperm% hm5 :
      (PbtHomPtAt (vertsPtr + BitVec.ofNat 64 (128 * (verts.length + extra.length))) res ⋆ _) m')
    have hSp : vCap - (verts.length + extra.length) =
        (vCap - (verts.length + extra.length + 1)) + 1 := by omega
    have hNxt : vertsPtr + BitVec.ofNat 64 (128 * (verts.length + extra.length)) + 128#64 =
        vertsPtr + BitVec.ofNat 64 (128 * (verts.length + (extra.length + 1))) := by
      have := bv64_mul_const_add vertsPtr 128 (verts.length + extra.length)
      rw [show BitVec.ofNat 64 128 = 128#64 from rfl] at this; simpa [Nat.add_assoc] using this
    exact hCap st' m' hWf' hExt' (by
      unfold PbtShSideHeap; rw [hSp]; simp only [PbtHomPtSlots, hNxt]; exact fperm% hSlot)
  · exact absurd hResV.2 (hInvIff.mp rfl)

private theorem pbt_sh_close_both_ctx {ctxPtr polyTmpPtr arenaPtr vertsPtr evalPtr
    outNegPtr outPosPtr : BitVec 64} {st0 stN stP : PbtArenaState}
    {verts negEx posEx : List PbtHomPtModel} {evals : List PbtNumModel}
    {vCap evalCap pad : Nat} {negP posP : PbtPolyModel} {mR m : Mem 64}
    (hWf0 : st0.Wf) (hWfN : stN.Wf) (hWfP : stP.Wf)
    (hE0P : st0.Extends stP) (hENP : stN.Extends stP)
    (hVCap : vCap ≤ pbtMaxCount) (hECap : evalCap ≤ pbtMaxCount) (hPad : pad < 2 ^ 64)
    (hVLe : verts.length + negEx.length + posEx.length ≤ vCap) (hELe : evals.length ≤ evalCap)
    (hInV : ∀ v ∈ verts, PbtHomPtInArena st0 v)
    (hNegV : ∀ v ∈ negEx, PbtHomPtValidInArena stN v)
    (hPosV : ∀ v ∈ posEx, PbtHomPtValidInArena stP v)
    (hm : (array64 ctxPtr [arenaPtr, vertsPtr, BitVec.ofNat 64 (verts ++ negEx ++ posEx).length,
        BitVec.ofNat 64 vCap, evalPtr, BitVec.ofNat 64 evalCap, polyTmpPtr, BitVec.ofNat 64 pad] ⋆
      PbtArenaAt arenaPtr stP ⋆ PbtHomPtArrayAt vertsPtr (verts ++ (negEx ++ posEx)) ⋆
      PbtHomPtSlots (vertsPtr + BitVec.ofNat 64 (128 * (verts.length + (negEx ++ posEx).length)))
        (vCap - (verts.length + (negEx ++ posEx).length)) ⋆
      PbtNumArrayAt evalPtr evals ⋆
      PbtNumSlots (evalPtr + BitVec.ofNat 64 (32 * evals.length)) (evalCap - evals.length) ⋆
      PbtPolyAt outNegPtr negP ⋆ PbtPolyAt outPosPtr posP ⋆ Eq mR) m) :
    (PbtCtxSplitAt ctxPtr polyTmpPtr stP (verts ++ negEx ++ posEx) vCap evalCap ⋆
      PbtPolyAt outNegPtr negP ⋆ PbtPolyAt outPosPtr posP ⋆ Eq mR) m := by
  have hLenAll : (verts ++ negEx ++ posEx).length = verts.length + (negEx ++ posEx).length := by
    simp
  have hEvS :=
    pbtNumArrayAt_to_slots evalPtr evals (fperm% hm : (PbtNumArrayAt evalPtr evals ⋆ _) m)
  have hEvAll : (PbtNumSlots evalPtr (evals.length + (evalCap - evals.length)) ⋆
      (array64 ctxPtr [arenaPtr, vertsPtr, BitVec.ofNat 64 (verts ++ negEx ++ posEx).length,
        BitVec.ofNat 64 vCap, evalPtr, BitVec.ofNat 64 evalCap, polyTmpPtr, BitVec.ofNat 64 pad] ⋆
      PbtArenaAt arenaPtr stP ⋆ PbtHomPtArrayAt vertsPtr (verts ++ (negEx ++ posEx)) ⋆
      PbtHomPtSlots (vertsPtr + BitVec.ofNat 64 (128 * (verts.length + (negEx ++ posEx).length)))
        (vCap - (verts.length + (negEx ++ posEx).length)) ⋆
      PbtPolyAt outNegPtr negP ⋆ PbtPolyAt outPosPtr posP ⋆ Eq mR)) m := by
    rw [pbtNumSlots_append]; exact fperm% hEvS
  rw [show evals.length + (evalCap - evals.length) = evalCap by omega, ← hLenAll,
    ← List.append_assoc] at hEvAll
  have hAllIn : ∀ v ∈ verts ++ negEx ++ posEx, PbtHomPtInArena stP v := by
    intro v hv; simp only [List.mem_append] at hv
    rcases hv with (hv | hv) | hv
    · exact (pbtHomPtInArena_extends hWf0 hWfP hE0P (hInV v hv)).1
    · exact (pbtHomPtValidInArena_extends hWfN hWfP hENP (hNegV v hv)).1
    · exact (hPosV v hv).1
  obtain ⟨mA, mB, huA, hdjA, hA, hB⟩ := sep_iff.mp
    (fperm% hEvAll : ((array64 ctxPtr _ ⋆ PbtArenaAt arenaPtr stP ⋆
      PbtHomPtArrayAt vertsPtr (verts ++ negEx ++ posEx) ⋆
      PbtHomPtSlots (vertsPtr + BitVec.ofNat 64 (128 * (verts ++ negEx ++ posEx).length))
        (vCap - (verts ++ negEx ++ posEx).length) ⋆ PbtNumSlots evalPtr evalCap) ⋆
      (PbtPolyAt outNegPtr negP ⋆ PbtPolyAt outPosPtr posP ⋆ Eq mR)) m)
  have hRes : (PbtCtxSplitAt ctxPtr polyTmpPtr stP (verts ++ negEx ++ posEx) vCap evalCap ⋆
      (PbtPolyAt outNegPtr negP ⋆ PbtPolyAt outPosPtr posP ⋆ Eq mR)) m :=
    sep_iff.mpr ⟨mA, mB, huA, hdjA,
      ⟨arenaPtr, vertsPtr, evalPtr, pad, by simp; omega, hVCap, hECap, hPad, hAllIn, hA⟩, hB⟩
  exact fperm% hRes

private theorem pbt_sh_slt0_iff (z : Int) :
    (BitVec.ofInt 64 (pbtIntSign z)).slt 0#64 = true ↔ z < 0 := by
  unfold pbtIntSign; split
  · exact ⟨fun _ => by assumption, fun _ => by decide⟩
  · split
    · exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
    · exact ⟨fun h => absurd h (by decide), fun h => by omega⟩

public theorem pbt_sh_sgt0_iff (z : Int) :
    (0#64 : BitVec 64).slt (BitVec.ofInt 64 (pbtIntSign z)) = true ↔ 0 < z := by
  unfold pbtIntSign; split
  · exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
  · split
    · exact ⟨fun _ => by assumption, fun _ => by decide⟩
    · exact ⟨fun h => absurd h (by decide), fun h => by omega⟩

private theorem pbt_sh_eval_call {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {ctxPtr polyTmpPtr arenaPtr vertsPtr evalPtr outNegPtr outPosPtr plPtr k : BitVec 64}
    {vCap evalCap pad vStart : Nat} {verts : List PbtHomPtModel} {pl : PbtHomPlaneModel}
    {evals : List PbtNumModel} {st : PbtArenaState} {mR m : Mem 64}
    {cont : Tup Val [i64] → Expr Val Cont rs}
    (hEval : Γ.Has "brep_pbt_eval_plane_hom" brepPbtEvalPlaneHomSpec)
    (hVs64 : (BitVec.ofNat 64 vStart).toNat = vStart) (hVLenLt : verts.length ≤ pbtMaxCount)
    (hELen : evals.length = k.toNat) (hkE : k.toNat < evalCap)
    (hSrcLt : vStart + k.toNat < verts.length)
    (hInV : PbtHomPtInArena st (verts[vStart + k.toNat]'hSrcLt)) (hInPl : PbtHomPlaneInArena st pl)
    (hPlRoR : PbtHomPlaneRoAt plPtr pl mR)
    (hVal : (0 < (verts[vStart + k.toNat]'hSrcLt).w.len ∧
             (verts[vStart + k.toNat]'hSrcLt).w.neg = 0) ∧
            (0 < pl.a.len ∨ 0 < pl.b.len ∨ 0 < pl.c.len))
    (hm : PbtShHeap ctxPtr polyTmpPtr arenaPtr vertsPtr evalPtr outNegPtr outPosPtr
      vCap evalCap pad verts [] evals st mR m)
    (hCap : ∀ st' m', st'.Wf → st.Extends st' →
      PbtShHeap ctxPtr polyTmpPtr arenaPtr vertsPtr evalPtr outNegPtr outPosPtr
        vCap evalCap pad verts [] evals st' mR m' →
      wp Γ Q X (cont (3#64, ())) m')
    (hOk : ∀ st' res m', st'.Wf → st.Extends st' → PbtNumInArena st' res →
      pbtNumVal st'.limbs res =
        evalHomPlaneInt ((verts[vStart + k.toNat]'hSrcLt).toHomPt3 st.limbs)
          (pl.toHomPlane3 st.limbs) →
      PbtShHeap ctxPtr polyTmpPtr arenaPtr vertsPtr evalPtr outNegPtr outPosPtr
        vCap evalCap pad verts [] (evals ++ [res]) st' mR m' →
      wp Γ Q X (cont (BitVec.ofInt 64 (pbtIntSign
        (evalHomPlaneInt ((verts[vStart + k.toNat]'hSrcLt).toHomPt3 st.limbs)
          (pl.toHomPlane3 st.limbs))), ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_pbt_eval_plane_hom"
      (Arg.var arenaPtr, Arg.var (vertsPtr + (BitVec.ofNat 64 vStart + k) * (128 : BitVec 64)),
       Arg.var plPtr, Arg.var (evalPtr + k * (32 : BitVec 64)), ()) cont) m := by
  unfold PbtShHeap at hm; rw [hELen] at hm
  have hSp : evalCap - k.toNat = (evalCap - (k.toNat + 1)) + 1 := by omega
  rw [hSp] at hm; simp only [PbtNumSlots] at hm
  have hNxt : evalPtr + BitVec.ofNat 64 (32 * k.toNat) + 32#64 =
      evalPtr + BitVec.ofNat 64 (32 * (k.toNat + 1)) := by
    have := bv64_mul_const_add evalPtr 32 k.toNat
    rwa [show BitVec.ofNat 64 32 = 32#64 from rfl] at this
  rw [hNxt] at hm
  have hIdx : (BitVec.ofNat 64 vStart + k).toNat = vStart + k.toNat := by
    rw [BitVec.toNat_add, hVs64, Nat.mod_eq_of_lt]; simp [pbtMaxCount] at hVLenLt; omega
  have hVMul : vertsPtr + (BitVec.ofNat 64 vStart + k) * (128 : BitVec 64) =
      vertsPtr + BitVec.ofNat 64 (128 * (vStart + k.toNat)) := by rw [bv64_mul128_pbt, hIdx]
  have hEMul : evalPtr + k * (32 : BitVec 64) = evalPtr + BitVec.ofNat 64 (32 * k.toNat) :=
    bv64_mul32_pbt evalPtr k
  apply wp_call_of_spec; apply hEval; dsimp only [vals, Arg.val, brepPbtEvalPlaneHomSpec]
  refine ⟨st, verts[vStart + k.toNat]'hSrcLt, pl, _, hInV, hInPl,
    by rw [hEMul]; exact fperm% hm, ?_, ?_⟩
  · intro mS hmS
    have hVRo := pbtHomPtArrayAt_ro (i := vStart + k.toNat) (by simp; omega)
      (fperm% hmS : (PbtHomPtArrayAt vertsPtr (verts ++ []) ⋆ _) mS)
    rw [List.getElem_append_left hSrcLt] at hVRo
    exact ⟨by rw [hVMul]; exact hVRo, pbtHomPlaneRoAt_lift (fperm% hmS : (_ ⋆ Eq mR) mS) hPlRoR⟩
  · intro rc st' m' hWf' hExt' hInvIff _ hValC hCapC
    rcases hValC hVal with rfl | ⟨rfl, res, hResIn, hResV, hm1⟩
    · have hm3 := hCapC rfl; rw [hEMul] at hm3
      exact hCap st' m' hWf' hExt' (by
        unfold PbtShHeap; rw [hELen, hSp]; simp only [PbtNumSlots, hNxt]; exact fperm% hm3)
    · rw [hEMul] at hm1
      exact hOk st' res m' hWf' hExt' hResIn hResV (by
        unfold PbtShHeap; rw [pbtNumArrayAt_snoc, List.length_append, List.length_singleton, hELen]
        exact fperm% hm1)

private theorem pbt_sh_res_both_eq (st : PbtArenaState) (verts : List PbtHomPtModel)
    (inPoly : PbtPolyModel) (pl : PbtHomPlaneModel)
    (_hVsLe : inPoly.vStart ≤ verts.length) (hVcLe : inPoly.vCount ≤ verts.length - inPoly.vStart)
    (hAnT : ((pbtPolyVerts st.limbs verts inPoly).any fun p =>
      decide (evalHomPlaneInt p (pl.toHomPlane3 st.limbs) < 0)) = true)
    (hApT : ((pbtPolyVerts st.limbs verts inPoly).any fun p =>
      decide (0 < evalHomPlaneInt p (pl.toHomPlane3 st.limbs))) = true) :
    let pts := pbtPolyVerts st.limbs verts inPoly
    let plM := pl.toHomPlane3 st.limbs
    (pbtShSplitHom plM pts).1 = .both ∧
    (pbtShSplitHom plM pts).2.1 = (List.range inPoly.vCount).flatMap (fun idx =>
      pbtShEmitEdgeNeg plM (pts.getD idx default)
        (pts.getD (if idx + 1 < inPoly.vCount then idx + 1 else 0) default)) ∧
    (pbtShSplitHom plM pts).2.2 = (List.range inPoly.vCount).flatMap (fun idx =>
      pbtShEmitEdgePos plM (pts.getD idx default)
        (pts.getD (if idx + 1 < inPoly.vCount then idx + 1 else 0) default)) := by
  have hPLen : (pbtPolyVerts st.limbs verts inPoly).length = inPoly.vCount := by
    unfold pbtPolyVerts; simp; omega
  unfold pbtShSplitHom; simp [hAnT, hApT, pbt_sh_polyClosedEdges_flatMap, hPLen]

private def pbtShEvalAt (st : PbtArenaState) (verts : List PbtHomPtModel)
    (inPoly : PbtPolyModel) (pl : PbtHomPlaneModel) (t : Nat) : Int :=
  evalHomPlaneInt ((verts.getD (inPoly.vStart + t) default).toHomPt3 st.limbs)
    (pl.toHomPlane3 st.limbs)

private theorem pbtShEvalAt_eq {st : PbtArenaState} {verts : List PbtHomPtModel}
    {inPoly : PbtPolyModel} {pl : PbtHomPlaneModel} {t : Nat}
    (hLt : inPoly.vStart + t < verts.length) :
    pbtShEvalAt st verts inPoly pl t =
      evalHomPlaneInt ((verts[inPoly.vStart + t]'hLt).toHomPt3 st.limbs)
        (pl.toHomPlane3 st.limbs) := by
  unfold pbtShEvalAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hLt, Option.getD_some]

private def PbtShCv1Inv (isNeg : Bool) (ctxPtr polyTmpPtr arenaPtr vertsPtr evalPtr : BitVec 64)
    (vCap evalCap pad : Nat) (st0 stN : PbtArenaState)
    (verts pref cur : List PbtHomPtModel) (inPoly : PbtPolyModel) (pl : PbtHomPlaneModel)
    (evals : List PbtNumModel) (i : Nat) (R : Mem 64 → Prop) (cv1 : BitVec 64)
    (ml1 : Mem 64) : Prop :=
  ∃ e0 : List PbtHomPtModel,
    cv1.toNat = verts.length + pref.length + cur.length + e0.length ∧ cv1.toNat ≤ vCap ∧
    (∀ v ∈ e0, PbtHomPtValidInArena stN v) ∧
    e0.map (PbtHomPtModel.toHomPt3 stN.limbs) =
      (if (if isNeg then pbtShEvalAt st0 verts inPoly pl i ≤ 0
           else 0 ≤ pbtShEvalAt st0 verts inPoly pl i)
       then [(verts.getD (inPoly.vStart + i) default).toHomPt3 st0.limbs] else []) ∧
    PbtShSideHeap ctxPtr polyTmpPtr arenaPtr vertsPtr evalPtr
      vCap evalCap pad verts (pref ++ cur ++ e0) evals stN R ml1

private def PbtShCv2Inv (ctxPtr polyTmpPtr arenaPtr vertsPtr evalPtr : BitVec 64)
    (vCap evalCap pad : Nat) (st0 stN : PbtArenaState)
    (verts pref cur e0 : List PbtHomPtModel) (inPoly : PbtPolyModel) (pl : PbtHomPlaneModel)
    (evals : List PbtNumModel) (i j : Nat) (R : Mem 64 → Prop) (cv2 : BitVec 64)
    (ml2 : Mem 64) : Prop :=
  ∃ (st2 : PbtArenaState) (e1 : List PbtHomPtModel),
    st2.Wf ∧ stN.Extends st2 ∧
    cv2.toNat = verts.length + pref.length + (cur ++ e0 ++ e1).length ∧ cv2.toNat ≤ vCap ∧
    (∀ v ∈ e1, PbtHomPtValidInArena st2 v) ∧
    e1.map (PbtHomPtModel.toHomPt3 st2.limbs) =
      (if ((pbtShEvalAt st0 verts inPoly pl i < 0 ∧ 0 < pbtShEvalAt st0 verts inPoly pl j) ∨
           (0 < pbtShEvalAt st0 verts inPoly pl i ∧ pbtShEvalAt st0 verts inPoly pl j < 0))
       then [pbtReduceHomPt (homEdgeIsect
         ((verts.getD (inPoly.vStart + i) default).toHomPt3 st0.limbs)
               ((verts.getD (inPoly.vStart + j) default).toHomPt3 st0.limbs)
               (pbtShEvalAt st0 verts inPoly pl i) (pbtShEvalAt st0 verts inPoly pl j))]
       else []) ∧
    PbtShSideHeap ctxPtr polyTmpPtr arenaPtr vertsPtr evalPtr
      vCap evalCap pad verts (pref ++ (cur ++ e0 ++ e1)) evals st2 R ml2

private theorem pbt_sh_step_of_cv2 {isNeg : Bool} {st0 stN st2 : PbtArenaState}
    {verts pref cur e0 e1 : List PbtHomPtModel} {inPoly : PbtPolyModel} {pl : PbtHomPlaneModel}
    {evals : List PbtNumModel} {vCap i j : Nat}
    (hVsLe : inPoly.vStart ≤ verts.length) (hVcLe : inPoly.vCount ≤ verts.length - inPoly.vStart)
    (hiLt : i < inPoly.vCount) (hjLt : j < inPoly.vCount)
    (hjEq : j = if i + 1 < inPoly.vCount then i + 1 else 0)
    (hCore : PbtShEmitCore isNeg st0 verts inPoly pl evals vCap pref i
      (verts.length + pref.length + cur.length) stN cur)
    (hWf2 : st2.Wf) (hEN2 : stN.Extends st2)
    (hCap2 : verts.length + pref.length + (cur ++ e0 ++ e1).length ≤ vCap)
    (hV0 : ∀ v ∈ e0, PbtHomPtValidInArena stN v) (hV1 : ∀ v ∈ e1, PbtHomPtValidInArena st2 v)
    (hM0 : e0.map (PbtHomPtModel.toHomPt3 stN.limbs) =
      (if (if isNeg then pbtShEvalAt st0 verts inPoly pl i ≤ 0
           else 0 ≤ pbtShEvalAt st0 verts inPoly pl i)
       then [(verts.getD (inPoly.vStart + i) default).toHomPt3 st0.limbs] else []))
    (hM1 : e1.map (PbtHomPtModel.toHomPt3 st2.limbs) =
      (if ((pbtShEvalAt st0 verts inPoly pl i < 0 ∧ 0 < pbtShEvalAt st0 verts inPoly pl j) ∨
           (0 < pbtShEvalAt st0 verts inPoly pl i ∧ pbtShEvalAt st0 verts inPoly pl j < 0))
       then [pbtReduceHomPt (homEdgeIsect
         ((verts.getD (inPoly.vStart + i) default).toHomPt3 st0.limbs)
               ((verts.getD (inPoly.vStart + j) default).toHomPt3 st0.limbs)
               (pbtShEvalAt st0 verts inPoly pl i) (pbtShEvalAt st0 verts inPoly pl j))]
       else [])) :
    PbtShEmitCore isNeg st0 verts inPoly pl evals vCap pref (i + 1)
      (verts.length + pref.length + (cur ++ e0 ++ e1).length) st2 (cur ++ e0 ++ e1) := by
  have hiV : inPoly.vStart + i < verts.length := by omega
  have hjV : inPoly.vStart + j < verts.length := by omega
  have hGi : verts.getD (inPoly.vStart + i) default = verts[inPoly.vStart + i]'hiV := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiV, Option.getD_some]
  have hGj : verts.getD (inPoly.vStart + j) default = verts[inPoly.vStart + j]'hjV := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjV, Option.getD_some]
  rw [pbtShEvalAt_eq hiV, hGi] at hM0
  rw [pbtShEvalAt_eq hiV, pbtShEvalAt_eq hjV, hGi, hGj] at hM1
  exact pbt_sh_emit_step hVsLe hVcLe hiLt hjLt hjEq hCore hWf2 hEN2 hCap2
    (fun v hv => pbtHomPtValidInArena_extends hCore.1 hWf2 hEN2 (hV0 v hv)) hV1
    (by rw [pbt_sh_map_toHomPt3_extends hCore.1 hWf2 hEN2 (fun v hv => (hV0 v hv).1), hM0]) hM1

public theorem brep_pbt_sh_emit_side_wp (Γ : Env)
    (hCopy : Γ.Has "brep_pbt_copy_pt" brepPbtCopyPtSpec)
    (hIsect : Γ.Has "brep_pbt_hom_edge_isect" brepPbtHomEdgeIsectSpec)
    (hReduce : Γ.Has "brep_pbt_reduce_hom_pt" brepPbtReduceHomPtSpec) :
    ∀ xs m Q X, brepPbtShEmitSideSpec xs m Q X →
      Func.wp Γ brep_pbt_sh_emit_side.body xs m Q X := by
  dsimp [brep_pbt_sh_emit_side]
  rintro ⟨ctxPtr, inPolyPtr, targetNegBv, curV0, ⟨⟩⟩ m Q X
    ⟨polyTmpPtr, arenaPtr, vertsPtr, evalPtr, st0, st, verts, pref, evals, vCap, evalCap, pad,
     inPoly, pl, R, hWf0, hWfS, hExt0S, hTgt01, hCur0Eq, hVPLe, hVCapLe, hVcLeE, hECapLe, hPadLt,
     hVcGe3, hVsLe, hVcLe, hELen, hVertsIn, hAllW, hEvs0, hm0, hRoR, hQ⟩
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
    (fperm% hm0 : ((array64 ctxPtr _ ⋆ PbtArenaAt arenaPtr st ⋆ PbtHomPtArrayAt vertsPtr _ ⋆
      PbtHomPtSlots _ _ ⋆ PbtNumArrayAt evalPtr evals ⋆ PbtNumSlots _ _) ⋆ R) m)
  have hInRoR := hRoR mR hRm
  have hmS0 : PbtShSideHeap ctxPtr polyTmpPtr arenaPtr vertsPtr evalPtr vCap evalCap pad verts
      (pref ++ []) evals st (Eq mR) m := by
    unfold PbtShSideHeap; simp only [List.append_nil]
    exact fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  have hInRo0 := pbtPolyRoAt_lift (fperm% [PbtShSideHeap] hmS0 : (_ ⋆ Eq mR) m) hInRoR
  have hVLenLt : verts.length ≤ pbtMaxCount := by omega
  have hVs64 := bv64_ofNat_toNat_pbt hInRo0.2.1; have hVc64 := bv64_ofNat_toNat_pbt hInRo0.2.2.1
  have hVC64 := bv64_ofNat_toNat_pbt (show vCap < 2 ^ 64 by simp [pbtMaxCount] at hVCapLe; omega)
  have hAllWIdx : ∀ (k : Nat) (hk : k < inPoly.vCount),
      0 < (verts[inPoly.vStart + k]'(by omega)).w.len ∧
      (verts[inPoly.vStart + k]'(by omega)).w.neg = 0 := fun k hk => by
    have := hAllW k hk
    rwa [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show inPoly.vStart + k < verts.length by omega),
      Option.getD_some] at this
  have hEv0In : ∀ t (ht : t < evals.length), PbtNumInArena st (evals[t]'ht) := fun t ht => by
    have := (hEvs0 t (by omega)).1
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some] at this
  have hEv0V : ∀ t (ht : t < inPoly.vCount),
      pbtNumVal st.limbs (evals[t]'(by omega)) = pbtShEvalAt st0 verts inPoly pl t := fun t ht => by
    have := (hEvs0 t ht).2
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at this
  have hRetCap : ∀ (st' : PbtArenaState) (extra : List PbtHomPtModel) (m' : Mem 64),
      st'.Wf → st.Extends st' → verts.length + pref.length + extra.length ≤ vCap →
      PbtShSideHeap ctxPtr polyTmpPtr arenaPtr vertsPtr evalPtr vCap evalCap pad verts
        (pref ++ extra) evals st' (Eq mR) m' →
      Q (BitVec.ofNat 64 (pbtMaxCount + 1), ()) m' := fun st' extra m' hWf' hE' hLe' hm' => by
    unfold PbtShSideHeap at hm'
    exact hQ (BitVec.ofNat 64 (pbtMaxCount + 1)) st' extra m' hWf' hE' hLe'
      (sep_eq_to_pred_pbt hRm (fperm% hm')) (Or.inl rfl)
  have lArena : loadVal m i64 ctxPtr = some arenaPtr := by
    simpa using loadVal_array64 (i :=
      0) (by simp) (fperm% [PbtShSideHeap] hmS0 : (array64 ctxPtr _ ⋆ _) m)
  have lVerts : loadVal m i64 (ctxPtr + 8#64) = some vertsPtr := by
    simpa using loadVal_array64 (i :=
      1) (by simp) (fperm% [PbtShSideHeap] hmS0 : (array64 ctxPtr _ ⋆ _) m)
  have lVCap : loadVal m i64 (ctxPtr + 24#64) = some (BitVec.ofNat 64 vCap) := by
    simpa using loadVal_array64 (i :=
      3) (by simp) (fperm% [PbtShSideHeap] hmS0 : (array64 ctxPtr _ ⋆ _) m)
  have lEval : loadVal m i64 (ctxPtr + 32#64) = some evalPtr := by
    simpa using loadVal_array64 (i :=
      4) (by simp) (fperm% [PbtShSideHeap] hmS0 : (array64 ctxPtr _ ⋆ _) m)
  let isNeg : Bool := decide (targetNegBv = 1#64)
  unfold Func.wp brep_pbt_sh_emit_side_body; fsimp [pbtWpU]
  refine ⟨_, hInRo0.2.2.2.2.2.2.2.2.2.1, _, hInRo0.2.2.2.2.2.2.2.2.2.2.1, _, lVCap,
    _, lArena, _, lVerts, _, lEval, ?_⟩
  apply wp_loop_group (ts := [i64, i64])
    (Inv := fun n (curV, i, ()) ml =>
      n = inPoly.vCount - i.toNat ∧
      ∃ (stN : PbtArenaState) (extra : List PbtHomPtModel),
        PbtShEmitCore isNeg st0 verts inPoly pl evals vCap pref i.toNat curV.toNat stN extra ∧
        st.Extends stN ∧
        PbtShSideHeap ctxPtr polyTmpPtr arenaPtr vertsPtr evalPtr vCap evalCap pad verts
          (pref ++ extra) evals stN (Eq mR) ml)
  · intro _ n ⟨curV, i, ⟨⟩⟩ ml ih ⟨_, stN, extra, hCore, hExtSN, hmN⟩
    have hWfN := hCore.1; have hExt0N := hCore.2.1
    have hCurEq := hCore.2.2.2.1; have hCurLe := hCore.2.2.2.2.1; have hEvInN := hCore.2.2.2.2.2.2.1
    fsimp [pbtWpU]; constructor
    · intro hILtBv
      have hILt : i.toNat < inPoly.vCount := by
        have := bv64_ult_t hILtBv; rw [hVc64] at this; exact this
      have hI1 : (i + 1#64).toNat = i.toNat + 1 :=
        bv64_add1_toNat_pbt (x := i) (by simp [pbtMaxCount] at hVLenLt; omega)
      apply wp_join_group (ts := [i64])
        (P := fun (j, ()) mlJ =>
          ml = mlJ ∧ j.toNat = if i.toNat + 1 < inPoly.vCount then i.toNat + 1 else 0)
      · rintro _ ⟨j, ⟨⟩⟩ mlJ ⟨rfl, hjEq⟩
        have hjLt : j.toNat < inPoly.vCount := by rw [hjEq]; split <;> omega
        have hEiRo := pbtNumArrayAt_ro (i := i.toNat) (by omega)
          (fperm% [PbtShSideHeap] hmN : (PbtNumArrayAt evalPtr evals ⋆ _) ml)
        have hEiL := hEiRo.2.2.2.2.2.1; have hEiN := hEiRo.2.2.2.2.2.2.1
        rw [← bv64_mul32_pbt evalPtr i] at hEiL hEiN
        fsimp [pbtWpU]; refine ⟨_, hEiL, _, hEiN, ?_⟩
        have hEiVal : pbtNumVal stN.limbs (evals[i.toNat]'(by omega)) =
            pbtShEvalAt st0 verts inPoly pl i.toNat := by
          rw [(pbtNumInArena_extends hWfS hWfN hExtSN (hEv0In i.toNat (by omega))).2,
            hEv0V i.toNat hILt]
        have hCondIff : ((evals[i.toNat]'(by omega)).len = 0 ∨
            BitVec.ofNat 64 (evals[i.toNat]'(by omega)).neg = targetNegBv) ↔
            (if isNeg then pbtShEvalAt st0 verts inPoly pl i.toNat ≤ 0
             else 0 ≤ pbtShEvalAt st0 verts inPoly pl i.toNat) := by
          rcases hTgt01 with hT | hT
          · have hisN : isNeg = false := by dsimp [isNeg]; rw [hT]; decide
            rw [hisN, hT, ← hEiVal]
            simp only [Bool.false_eq_true, ↓reduceIte,
              ← pbt_sh_eval_ge0_iff (hEvInN i.toNat (by omega)).2]
            constructor
            · rintro (h0 | h1)
              · exact Or.inl h0
              · exact Or.inr (bv64_eq0_nat hEiRo.2.2.1 h1)
            · rintro (h0 | h1)
              · exact Or.inl h0
              · exact Or.inr (by rw [h1])
          · have hisN : isNeg = true := by dsimp [isNeg]; rw [hT]; decide
            rw [hisN, hT, ← hEiVal]
            simp only [↓reduceIte, ← pbt_sh_eval_le0_iff (hEvInN i.toNat (by omega)).2]
            constructor
            · rintro (h0 | h1)
              · exact Or.inl h0
              · have := congrArg BitVec.toNat h1
                rw [bv64_ofNat_toNat_pbt hEiRo.2.2.1] at this; exact Or.inr this
            · rintro (h0 | h1)
              · exact Or.inl h0
              · exact Or.inr (by rw [h1])
        apply wp_join_group (ts := [i64])
          (P := fun (cv1, ()) ml1 => PbtShCv1Inv isNeg ctxPtr polyTmpPtr arenaPtr vertsPtr evalPtr
            vCap evalCap pad st0 stN verts pref extra inPoly pl evals i.toNat (Eq mR) cv1 ml1)
        · rintro _ ⟨cv1, ⟨⟩⟩ ml1 ⟨e0, hCv1Eq, hCv1Le, hE0V, hE0M, hm1⟩
          have hEjRo := pbtNumArrayAt_ro (i := j.toNat) (by omega)
            (fperm% [PbtShSideHeap] hm1 : (PbtNumArrayAt evalPtr evals ⋆ _) ml1)
          have hEjL := hEjRo.2.2.2.2.2.1; have hEjN := hEjRo.2.2.2.2.2.2.1
          rw [← bv64_mul32_pbt evalPtr j] at hEjL hEjN
          have hEjVal : pbtNumVal stN.limbs (evals[j.toNat]'(by omega)) =
              pbtShEvalAt st0 verts inPoly pl j.toNat := by
            rw [(pbtNumInArena_extends hWfS hWfN hExtSN (hEv0In j.toNat (by omega))).2,
              hEv0V j.toNat hjLt]
          have hStrIff :=
            pbt_sh_straddle_iff (hEvInN i.toNat (by omega)).2 (hEvInN j.toNat (by omega)).2
          rw [hEiVal, hEjVal] at hStrIff
          apply wp_join_group (ts := [i64])
            (P := fun (cv2, ()) ml2 => PbtShCv2Inv ctxPtr polyTmpPtr arenaPtr vertsPtr evalPtr
              vCap evalCap pad st0 stN verts pref extra e0 inPoly pl evals i.toNat j.toNat (Eq mR)
                cv2 ml2)
          · rintro _ ⟨cv2, ⟨⟩⟩ ml2 ⟨st2, e1, hWf2, hEN2, hCv2Eq, hCv2Le, hE1V, hE1M, hm2⟩
            fsimp [pbtWpU]
            apply ih (inPoly.vCount - (i.toNat + 1)) (cv2, i + 1#64, ()) ml2 (by omega)
            dsimp only; rw [hI1]
            have hStep := pbt_sh_step_of_cv2 hVsLe hVcLe hILt hjLt hjEq
              (by simpa [hCurEq] using hCore) hWf2 hEN2 (by omega) hE0V hE1V hE0M hE1M
            exact ⟨rfl, st2, extra ++ e0 ++ e1, by simpa [hCv2Eq] using hStep,
              pbtArenaExtends_trans hExtSN hEN2, hm2⟩
          · intro Js hJs
            have hNoStr : ¬ ((pbtShEvalAt st0 verts inPoly pl i.toNat < 0 ∧
                0 < pbtShEvalAt st0 verts inPoly pl j.toNat) ∨
               (0 < pbtShEvalAt st0 verts inPoly pl i.toNat ∧
                pbtShEvalAt st0 verts inPoly pl j.toNat < 0)) → Js (cv1, ()) ml1 := fun hNSt =>
              hJs (cv1, ()) ml1 ⟨stN, [], hWfN, pbtArenaExtends_refl stN,
                by simp [hCv1Eq, Nat.add_assoc], hCv1Le, fun _ h => by simp at h,
                by simp [hNSt], by simpa [List.append_assoc] using hm1⟩
            fsimp [pbtWpU]; constructor
            · intro hEiNz; have hEiPos := bv64_ne0_pos hEiNz
              refine ⟨_, hEjL, ?_⟩; constructor
              · intro hEjNz; have hEjPos := bv64_ne0_pos hEjNz
                refine ⟨_, hEjN, ?_⟩; constructor
                · intro hNegNe
                  have hNeN : (evals[i.toNat]'(by omega)).neg ≠ (evals[j.toNat]'(by omega)).neg :=
                    fun he => hNegNe (by rw [he])
                  have hStrT := hStrIff.mp ⟨by omega, by omega, hNeN⟩
                  constructor
                  · intro _; exact hRetCap stN (extra ++ e0) ml1 hWfN hExtSN (by simp; omega)
                      (by simpa [List.append_assoc] using hm1)
                  · intro hLtCap
                    have hCv1Lt : cv1.toNat < vCap := by
                      have := bv64_ule_f hLtCap; rw [hVC64] at this; exact this
                    have hCv1Add : (cv1 + 1#64).toNat = cv1.toNat + 1 :=
                      bv64_add1_toNat_pbt (x := cv1) (by simp [pbtMaxCount] at hVCapLe; omega)
                    have hViIn := pbtHomPtInArena_extends hWf0 hWfN hExt0N
                      (hVertsIn _ (List.getElem_mem (show inPoly.vStart + i.toNat <
                        verts.length by omega)))
                    have hVjIn := pbtHomPtInArena_extends hWf0 hWfN hExt0N
                      (hVertsIn _ (List.getElem_mem (show inPoly.vStart + j.toNat <
                        verts.length by omega)))
                    refine pbt_sh_isect_call hIsect hVs64 hVLenLt (by omega) (by omega)
                      (by omega) (by omega) (by simp [hCv1Eq, Nat.add_assoc]) hCv1Lt
                      hViIn.1 hVjIn.1 (hEvInN i.toNat (by omega)) (hEvInN j.toNat (by omega))
                      ⟨hAllWIdx i.toNat hILt, hAllWIdx j.toNat hjLt, hEiPos, hEjPos, hNeN⟩ hm1
                      (fun st2 m2 hWf2 hE2 hm2 => by
                        fsimp [pbtWpU]; constructor
                        · intro _; exact hRetCap st2 (extra ++ e0) m2 hWf2
                            (pbtArenaExtends_trans hExtSN hE2) (by simp; omega)
                            (by simpa [List.append_assoc] using hm2)
                        · intro h; exact absurd h (by decide))
                      fun st2 res m2 hWf2 hE2 hResV hResEq hm2 => by
                        fsimp [pbtWpU]; constructor
                        · intro h; exact absurd rfl h
                        · intro _
                          refine pbt_sh_reduce_call hReduce (by simp [hCv1Eq, Nat.add_assoc]) hCv1Lt
                            hResV hm2
                            (fun st3 m3 hWf3 hE3 hm3 => by
                              fsimp [pbtWpU]; constructor
                              · intro _; exact hRetCap st3 (extra ++ e0) m3 hWf3
                                  (pbtArenaExtends_trans hExtSN (pbtArenaExtends_trans hE2 hE3))
                                  (by simp; omega) (by simpa [List.append_assoc] using hm3)
                              · intro h; exact absurd h (by decide))
                            fun st3 res2 m3 hWf3 hE3 hRes2V hRes2Eq hm3 => by
                              fsimp [pbtWpU]; constructor
                              · intro h; exact absurd rfl h
                              · intro _; apply hJs (cv1 + 1#64, ()) m3
                                have hGi : verts.getD (inPoly.vStart + i.toNat) default =
                                  verts[inPoly.vStart + i.toNat]'(by omega) := by
                                  rw [List.getD_eq_getElem?_getD,
                                    List.getElem?_eq_getElem (by omega),
                                    Option.getD_some]
                                have hGj : verts.getD (inPoly.vStart + j.toNat) default =
                                  verts[inPoly.vStart + j.toNat]'(by omega) := by
                                  rw [List.getD_eq_getElem?_getD,
                                    List.getElem?_eq_getElem (by omega),
                                    Option.getD_some]
                                exact ⟨st3, [res2], hWf3, pbtArenaExtends_trans hE2 hE3,
                                  by simp [hCv1Add, hCv1Eq, Nat.add_assoc], by omega,
                                  fun v hv => by simp at hv; subst hv; exact hRes2V,
                                  by simp only [List.map_cons, List.map_nil, hStrT, ↓reduceIte,
                                       hRes2Eq, hResEq, hViIn.2, hVjIn.2, hEiVal, hEjVal]
                                     rw [hGi, hGj],
                                  by simpa [List.append_assoc] using hm3⟩
                · intro hNegEq
                  have hEqN : (evals[i.toNat]'(by omega)).neg = (evals[j.toNat]'(by omega)).neg :=
                    by
                    have h1 := congrArg BitVec.toNat hNegEq
                    rwa [bv64_ofNat_toNat_pbt hEiRo.2.2.1, bv64_ofNat_toNat_pbt hEjRo.2.2.1] at h1
                  exact hNoStr fun h => (hStrIff.mpr h).2.2 hEqN
              · intro hEj0; exact hNoStr fun h => (hStrIff.mpr h).2.1 (bv64_eq0_nat hEjRo.2.1 hEj0)
            · intro hEi0; exact hNoStr fun h => (hStrIff.mpr h).1 (bv64_eq0_nat hEiRo.2.1 hEi0)
        · intro Jc hJc
          apply wp_join_group (ts := [])
            (P := fun () mlC => ml = mlC ∧
              (if isNeg then pbtShEvalAt st0 verts inPoly pl i.toNat ≤ 0
               else 0 ≤ pbtShEvalAt st0 verts inPoly pl i.toNat))
          · rintro _ ⟨⟩ mlC ⟨rfl, hCondT⟩
            fsimp [pbtWpU]; constructor
            · intro _; exact hRetCap stN extra ml hWfN hExtSN (by omega) hmN
            · intro hLtCap
              have hCurLt : curV.toNat < vCap := by
                have := bv64_ule_f hLtCap; rw [hVC64] at this; exact this
              have hCur1 : (curV + 1#64).toNat = curV.toNat + 1 :=
                bv64_add1_toNat_pbt (x := curV) (by simp [pbtMaxCount] at hVCapLe; omega)
              have hViIn := pbtHomPtInArena_extends hWf0 hWfN hExt0N
                (hVertsIn _ (List.getElem_mem (show inPoly.vStart + i.toNat <
                  verts.length by omega)))
              refine pbt_sh_copy_call hCopy hVs64 hVLenLt (by omega)
                (by simp [hCurEq, Nat.add_assoc])
                hCurLt hmN fun mC hmC => by
                  fsimp [pbtWpU]; apply hJc (curV + 1#64, ()) mC
                  have hGi : verts.getD (inPoly.vStart + i.toNat) default = verts[inPoly.vStart +
                    i.toNat]'(by omega) := by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                      Option.getD_some]
                  exact ⟨[verts[inPoly.vStart + i.toNat]'(by omega)],
                    by simp [hCur1, hCurEq, Nat.add_assoc], by omega,
                    fun v hv => by simp at hv; subst hv; exact ⟨hViIn.1, hAllWIdx i.toNat hILt⟩,
                    by simp only [List.map_cons, List.map_nil, hCondT, ↓reduceIte,
                      hViIn.2]; rw [hGi],
                    by simpa [List.append_assoc] using hmC⟩
          · intro Jt hJt; fsimp [pbtWpU]; constructor
            · intro hL0; exact hJt () ml ⟨rfl, hCondIff.mp (Or.inl (bv64_eq0_nat hEiRo.2.1 hL0))⟩
            · intro hLNe; have := bv64_ne0_pos hLNe; constructor
              · intro hEqT; exact hJt () ml ⟨rfl, hCondIff.mp (Or.inr hEqT)⟩
              · intro hNeT
                have hCondF : ¬ (if isNeg then pbtShEvalAt st0 verts inPoly pl i.toNat ≤ 0
                    else 0 ≤ pbtShEvalAt st0 verts inPoly pl i.toNat) := fun hc => by
                  rcases hCondIff.mpr hc with h0 | h1
                  · omega
                  · exact hNeT h1
                exact hJc (curV, ()) ml ⟨[], by simp [hCurEq], hCurLe, fun _ h => by simp at h,
                  by simp [hCondF], by simpa [List.append_assoc] using hmN⟩
      · intro Jj hJj; fsimp [pbtWpU]; constructor
        · intro hLt; have h1 : i.toNat + 1 < inPoly.vCount := by
            have := bv64_ult_t hLt; change (i + 1#64).toNat < _ at this; rw [hI1, hVc64] at this
            exact this
          exact hJj (i + 1#64, ()) ml ⟨rfl, by simp [hI1, h1]⟩
        · intro hGe; have h1 : ¬ i.toNat + 1 < inPoly.vCount := by
            have := bv64_ult_f hGe; change _ ≤ (i + 1#64).toNat at this; rw [hI1, hVc64] at this
            omega
          exact hJj (0#64, ()) ml ⟨rfl, by simp [h1]⟩
    · intro hIGeBv
      have hILe := hCore.2.2.1
      have hIEq : i.toNat = inPoly.vCount := by have := bv64_ult_f hIGeBv; rw [hVc64] at this; omega
      have hCurBv : curV = BitVec.ofNat 64 (verts.length + pref.length + extra.length) :=
        BitVec.eq_of_toNat_eq (by
          rw [hCurEq, bv64_ofNat_toNat_pbt (by simp [pbtMaxCount] at hVCapLe; omega)])
      unfold PbtShSideHeap at hmN
      exact hQ curV stN extra ml hWfN hExtSN (by omega) (sep_eq_to_pred_pbt hRm (fperm% hmN))
        (Or.inr ⟨hCurBv, hCore.2.2.2.2.2.1, hCore.2.2.2.2.2.2.1,
          by rw [hCore.2.2.2.2.2.2.2, hIEq]⟩)
  · intro J0 hJ0; fsimp [pbtWpU]
    apply hJ0 inPoly.vCount (curV0, 0#64, ()) m
    exact ⟨by simp, st, [], ⟨hWfS, hExt0S, by simp, by simp [hCur0Eq], by omega,
      fun _ h => by simp at h, hEv0In, by simp⟩, pbtArenaExtends_refl st, hmS0⟩

#assert_std3 brep_pbt_sh_emit_side_wp

private theorem pbt_sh_eval_append {st stK st1 : PbtArenaState} {verts : List PbtHomPtModel}
    {inPoly : PbtPolyModel} {pl : PbtHomPlaneModel} {evals : List PbtNumModel} {res : PbtNumModel}
    {k : Nat} (hWfK : stK.Wf) (hWf1 : st1.Wf) (hE1 : stK.Extends st1) (hELen : evals.length = k)
    (hEvs : ∀ t, t < k →
      PbtNumInArena stK (evals.getD t default) ∧
      pbtNumVal stK.limbs (evals.getD t default) = pbtShEvalAt st verts inPoly pl t)
    (hResIn : PbtNumInArena st1 res)
    (hResV : pbtNumVal st1.limbs res = pbtShEvalAt st verts inPoly pl k) :
    ∀ t, t < k + 1 →
      PbtNumInArena st1 ((evals ++ [res]).getD t default) ∧
      pbtNumVal st1.limbs ((evals ++ [res]).getD t default) =
        pbtShEvalAt st verts inPoly pl t := by
  intro t ht; by_cases htk : t < k
  · have hG1 : (evals ++ [res]).getD t default = evals.getD t default := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega)]
    rw [hG1]; have ⟨hTi, hTv⟩ := hEvs t htk
    have hEx := pbtNumInArena_extends hWfK hWf1 hE1 hTi
    exact ⟨hEx.1, by rw [hEx.2, hTv]⟩
  · have hteq : t = k := by omega
    subst t
    have hG2 : (evals ++ [res]).getD k default = res := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hELen, Nat.sub_self]
      rfl
    rw [hG2]; exact ⟨hResIn, hResV⟩

private theorem pbt_sh_exists_succ_of_not {P : Nat → Prop} {k : Nat} (hNot : ¬ P k) :
    (∃ t, t < k ∧ P t) ↔ (∃ t, t < k + 1 ∧ P t) :=
  ⟨fun ⟨t, ht, hp⟩ => ⟨t, by omega, hp⟩,
   fun ⟨t, ht, hp⟩ => by
     by_cases htk : t = k
     · subst htk; exact absurd hp hNot
     · exact ⟨t, by omega, hp⟩⟩

private theorem pbt_sh_both_sub_len {vLen a b vCap : Nat} (hVCap : vCap ≤ pbtMaxCount)
    (hVL64 : (BitVec.ofNat 64 vLen).toNat = vLen) (hLe : vLen + a + b ≤ vCap) :
    BitVec.ofNat 64 (vLen + ([] : List PbtHomPtModel).length + a) - BitVec.ofNat 64 vLen =
      BitVec.ofNat 64 a ∧
    BitVec.ofNat 64 (vLen + a + b) -
      BitVec.ofNat 64 (vLen + ([] : List PbtHomPtModel).length + a) = BitVec.ofNat 64 b := by
  have hC : BitVec.ofNat 64 (vLen + ([] : List PbtHomPtModel).length + a) =
      BitVec.ofNat 64 (vLen + a) := by simp
  have h1 := bv64_ofNat_toNat_pbt (n := vLen + a) (by simp [pbtMaxCount] at hVCap; omega)
  have h2 := bv64_ofNat_toNat_pbt (n := a) (by simp [pbtMaxCount] at hVCap; omega)
  have h3 := bv64_ofNat_toNat_pbt (n := vLen + a + b) (by simp [pbtMaxCount] at hVCap; omega)
  have h4 := bv64_ofNat_toNat_pbt (n := b) (by simp [pbtMaxCount] at hVCap; omega)
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [hC, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hVL64, h1]; omega)), hVL64, h1, h2]
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [hC, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h1, h3]; omega)), h1, h3, h4]
    omega

private theorem pbt_sh_both_post {ctxPtr polyTmpPtr outNegPtr outPosPtr : BitVec 64}
    {vCap evalCap : Nat} {st stN stP : PbtArenaState} {verts negEx posEx : List PbtHomPtModel}
    {inPoly : PbtPolyModel} {pl : PbtHomPlaneModel} {negL posL : List HomPt3}
    {R : Mem 64 → Prop} {mR m : Mem 64}
    (hWfN : stN.Wf) (hWfP : stP.Wf) (hExtNP : stN.Extends stP) (hRm : R mR)
    (hBothRes : (pbtShSplitHom (pl.toHomPlane3 st.limbs) (pbtPolyVerts st.limbs verts inPoly)).1 =
      .both ∧
      (pbtShSplitHom (pl.toHomPlane3 st.limbs) (pbtPolyVerts st.limbs verts inPoly)).2.1 = negL ∧
      (pbtShSplitHom (pl.toHomPlane3 st.limbs) (pbtPolyVerts st.limbs verts inPoly)).2.2 = posL)
    (hNegV : ∀ v ∈ negEx, PbtHomPtInArena stN v ∧ 0 < v.w.len ∧ v.w.neg = 0)
    (hPosV : ∀ v ∈ posEx, PbtHomPtInArena stP v ∧ 0 < v.w.len ∧ v.w.neg = 0)
    (hNegMap : negEx.map (PbtHomPtModel.toHomPt3 stN.limbs) =
      ([] : List PbtHomPtModel).map (PbtHomPtModel.toHomPt3 stN.limbs) ++ negL)
    (hPosMap : posEx.map (PbtHomPtModel.toHomPt3 stP.limbs) = posL)
    (hCtxP : (PbtCtxSplitAt ctxPtr polyTmpPtr stP (verts ++ negEx ++ posEx) vCap evalCap ⋆
      PbtPolyAt outNegPtr
        { inPoly with vStart := verts.length, vCount := negEx.length, pad0 := 0, pad1 := 0 } ⋆
      PbtPolyAt outPosPtr
        { inPoly with
          vStart := verts.length + negEx.length, vCount := posEx.length,
          pad0 := 0, pad1 := 0 } ⋆ Eq mR) m) :
    ∃ (negP posP : PbtPolyModel),
      negP.planeId = inPoly.planeId ∧ negP.srcSolid = inPoly.srcSolid ∧
      negP.faceId = inPoly.faceId ∧ negP.flipped = inPoly.flipped ∧
      posP.planeId = inPoly.planeId ∧ posP.srcSolid = inPoly.srcSolid ∧
      posP.faceId = inPoly.faceId ∧ posP.flipped = inPoly.flipped ∧
      negP.vStart + negP.vCount ≤ (verts ++ negEx ++ posEx).length ∧
      posP.vStart + posP.vCount ≤ (verts ++ negEx ++ posEx).length ∧
      pbtPolyVerts stP.limbs (verts ++ negEx ++ posEx) negP =
        (pbtShSplitHom (pl.toHomPlane3 st.limbs) (pbtPolyVerts st.limbs verts inPoly)).2.1 ∧
      pbtPolyVerts stP.limbs (verts ++ negEx ++ posEx) posP =
        (pbtShSplitHom (pl.toHomPlane3 st.limbs) (pbtPolyVerts st.limbs verts inPoly)).2.2 ∧
      (∀ v ∈ ((verts ++ negEx ++ posEx).drop negP.vStart).take negP.vCount,
        PbtHomPtInArena stP v ∧ 0 < v.w.len ∧ v.w.neg = 0) ∧
      (∀ v ∈ ((verts ++ negEx ++ posEx).drop posP.vStart).take posP.vCount,
        PbtHomPtInArena stP v ∧ 0 < v.w.len ∧ v.w.neg = 0) ∧
      (PbtCtxSplitAt ctxPtr polyTmpPtr stP (verts ++ negEx ++ posEx) vCap evalCap ⋆
       PbtPolyAt outNegPtr negP ⋆ PbtPolyAt outPosPtr posP ⋆ R) m := by
  let negP : PbtPolyModel :=
    { inPoly with vStart := verts.length, vCount := negEx.length, pad0 := 0, pad1 := 0 }
  let posP : PbtPolyModel :=
    { inPoly with
      vStart := verts.length + negEx.length, vCount := posEx.length,
      pad0 := 0, pad1 := 0 }
  have hD1 : ((verts ++ negEx ++ posEx).drop verts.length).take negEx.length = negEx := by
    rw [List.append_assoc, List.drop_left, List.take_left]
  have hD2 : ((verts ++ negEx ++ posEx).drop (verts.length + negEx.length)).take posEx.length =
      posEx := by
    rw [← List.length_append, List.drop_left, List.take_length]
  refine ⟨negP, posP, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by dsimp [negP]; simp, by dsimp [posP]; simp; omega, ?_, ?_, ?_, ?_,
    sep_eq_to_pred_pbt hRm (fperm% hCtxP)⟩
  · rw [hBothRes.2.1]
    change (((verts ++ negEx ++ posEx).drop verts.length).take negEx.length).map
      (PbtHomPtModel.toHomPt3 stP.limbs) = _
    rw [hD1, pbt_sh_map_toHomPt3_extends hWfN hWfP hExtNP (fun v hv => (hNegV v hv).1), hNegMap]
    simp
  · rw [hBothRes.2.2]
    change (((verts ++ negEx ++ posEx).drop (verts.length + negEx.length)).take posEx.length).map
      (PbtHomPtModel.toHomPt3 stP.limbs) = _
    rw [hD2, hPosMap]
  · intro v hv; dsimp [negP] at hv; rw [hD1] at hv
    exact pbtHomPtValidInArena_extends hWfN hWfP hExtNP (hNegV v hv)
  · intro v hv; dsimp [posP] at hv; rw [hD2] at hv; exact hPosV v hv

private theorem pbt_sh_sign_ne_23 (z : Int) :
    BitVec.ofInt 64 (pbtIntSign z) ≠ 2#64 ∧ BitVec.ofInt 64 (pbtIntSign z) ≠ 3#64 := by
  unfold pbtIntSign; split
  · decide
  · split <;> decide

private theorem pbt_sh_any_eval_iff {st : PbtArenaState} {verts : List PbtHomPtModel}
    {inPoly : PbtPolyModel} {pl : PbtHomPlaneModel} {flag : BitVec 64}
    (hVsLe : inPoly.vStart ≤ verts.length) (hVcLe : inPoly.vCount ≤ verts.length - inPoly.vStart)
    (P : Int → Prop) [DecidablePred P]
    (hIff : flag = 1#64 ↔ ∃ t, t < inPoly.vCount ∧ P (pbtShEvalAt st verts inPoly pl t)) :
    ((pbtPolyVerts st.limbs verts inPoly).any fun p =>
      decide (P (evalHomPlaneInt p (pl.toHomPlane3 st.limbs)))) = true ↔ flag = 1#64 := by
  rw [pbt_sh_any_iff st.limbs verts inPoly _ hVsLe hVcLe (fun z => decide (P z)), hIff]
  constructor
  · rintro ⟨t, ht, h⟩
    have htv : inPoly.vStart + t < verts.length := by omega
    exact ⟨t, ht, by rw [pbtShEvalAt_eq htv]; exact decide_eq_true_eq.mp h⟩
  · rintro ⟨t, ht, h⟩
    have htv : inPoly.vStart + t < verts.length := by omega
    exact ⟨t, ht, by rw [← pbtShEvalAt_eq htv]; exact decide_eq_true h⟩

private theorem pbt_sh_any_false_of_eq0 {b : Bool} {f : BitVec 64}
    (hIff : b = true ↔ f = 1#64) (h0 : f = 0#64) : b = false := by
  rw [Bool.eq_false_iff]; intro h; rw [hIff.mp h] at h0; exact absurd h0 (by decide)

private theorem pbt_sh_open_heap {ctxPtr polyTmpPtr outNegPtr outPosPtr : BitVec 64}
    {st : PbtArenaState} {verts : List PbtHomPtModel} {vCap evalCap : Nat}
    {mR m : Mem 64}
    (hmEq0 : (PbtCtxSplitAt ctxPtr polyTmpPtr st verts vCap evalCap ⋆
      PbtPolySlot outNegPtr ⋆ PbtPolySlot outPosPtr ⋆ Eq mR) m) :
    ∃ (arenaPtr vertsPtr evalPtr : BitVec 64) (pad : Nat),
      verts.length ≤ vCap ∧ vCap ≤ pbtMaxCount ∧ evalCap ≤ pbtMaxCount ∧ pad < 2 ^ 64 ∧
      (∀ v ∈ verts, PbtHomPtInArena st v) ∧ st.Wf ∧
      loadVal m i64 ctxPtr = some arenaPtr ∧
      loadVal m i64 (ctxPtr + 8#64) = some vertsPtr ∧
      loadVal m i64 (ctxPtr + 16#64) = some (BitVec.ofNat 64 verts.length) ∧
      loadVal m i64 (ctxPtr + 32#64) = some evalPtr ∧
      loadVal m i64 (ctxPtr + 40#64) = some (BitVec.ofNat 64 evalCap) ∧
      PbtShHeap ctxPtr polyTmpPtr arenaPtr vertsPtr evalPtr outNegPtr outPosPtr
        vCap evalCap pad verts [] [] st mR m := by
  obtain ⟨mC, mRest, huC, hdjC,
    ⟨arenaPtr, vertsPtr, evalPtr, pad, hVLeCap, hVCapLe, hECapLe, hPadLt, hVertsIn, hCtxArr⟩,
    hRest⟩ := sep_iff.mp
    (fperm% hmEq0 : (PbtCtxSplitAt ctxPtr polyTmpPtr st verts vCap evalCap ⋆
      (PbtPolySlot outNegPtr ⋆ PbtPolySlot outPosPtr ⋆ Eq mR)) m)
  have hmH0 : PbtShHeap ctxPtr polyTmpPtr arenaPtr vertsPtr evalPtr outNegPtr outPosPtr
      vCap evalCap pad verts [] [] st mR m := by
    unfold PbtShHeap; simp only [List.append_nil, List.length_nil, Nat.add_zero, Nat.sub_zero,
      Nat.mul_zero, BitVec.add_zero, PbtNumArrayAt, sep_emp]
    exact fperm% (sep_iff.mpr ⟨mC, mRest, huC, hdjC, hCtxArr, hRest⟩)
  have hWf0 : st.Wf := pbtArenaAt_wf (fperm% [PbtShHeap] hmH0 : (PbtArenaAt arenaPtr st ⋆ _) m)
  have hArr : (array64 ctxPtr _ ⋆ _) m := fperm% [PbtShHeap] hmH0
  refine ⟨arenaPtr, vertsPtr, evalPtr, pad, hVLeCap, hVCapLe, hECapLe, hPadLt, hVertsIn, hWf0,
    by simpa using loadVal_array64 (i := 0) (by simp) hArr,
    by simpa using loadVal_array64 (i := 1) (by simp) hArr,
    by simpa using loadVal_array64 (i := 2) (by simp) hArr,
    by simpa using loadVal_array64 (i := 4) (by simp) hArr,
    by simpa using loadVal_array64 (i := 5) (by simp) hArr, hmH0⟩

private theorem pbt_sh_plane_nz_of_or_ne {pl : PbtHomPlaneModel}
    (ha : pl.a.len < 2 ^ 64) (hb : pl.b.len < 2 ^ 64) (hc : pl.c.len < 2 ^ 64)
    (hNe : BitVec.ofNat 64 pl.a.len ||| BitVec.ofNat 64 pl.b.len |||
      BitVec.ofNat 64 pl.c.len ≠ 0#64) :
    0 < pl.a.len ∨ 0 < pl.b.len ∨ 0 < pl.c.len := by
  by_cases h1 : 0 < pl.a.len; · exact Or.inl h1
  · by_cases h2 : 0 < pl.b.len; · exact Or.inr (Or.inl h2)
    · by_cases h3 : 0 < pl.c.len; · exact Or.inr (Or.inr h3)
      · exact absurd ((bv64_or3_eq0_iff ha hb hc).mpr ⟨by omega, by omega, by omega⟩) hNe

private theorem pbt_sh_verts_ro_at {ctxPtr polyTmpPtr arenaPtr vertsPtr evalPtr
    outNegPtr outPosPtr : BitVec 64} {vCap evalCap pad : Nat} {verts : List PbtHomPtModel}
    {st : PbtArenaState} {mR m : Mem 64} {vStart chk : Nat} {chkBv : BitVec 64}
    (hVs64 : (BitVec.ofNat 64 vStart).toNat = vStart) (hVLenLt : verts.length ≤ pbtMaxCount)
    (hChkEq : chkBv.toNat = chk) (hLt : vStart + chk < verts.length)
    (hmH0 : PbtShHeap ctxPtr polyTmpPtr arenaPtr vertsPtr evalPtr outNegPtr outPosPtr
      vCap evalCap pad verts [] [] st mR m) :
    (verts[vStart + chk]'hLt).w.len < 2 ^ 64 ∧ (verts[vStart + chk]'hLt).w.neg < 2 ^ 64 ∧
    loadVal m i64
      (vertsPtr + (BitVec.ofNat 64 vStart + chkBv) * (128 : BitVec 64) + (96#64 + 8#64)) =
      some (BitVec.ofNat 64 (verts[vStart + chk]'hLt).w.len) ∧
    loadVal m i64
      (vertsPtr + (BitVec.ofNat 64 vStart + chkBv) * (128 : BitVec 64) + (96#64 + 16#64)) =
      some (BitVec.ofNat 64 (verts[vStart + chk]'hLt).w.neg) ∧
    verts.getD (vStart + chk) default = verts[vStart + chk]'hLt := by
  have hIdx : (BitVec.ofNat 64 vStart + chkBv).toNat = vStart + chk := by
    rw [BitVec.toNat_add, hVs64, hChkEq, Nat.mod_eq_of_lt]; simp [pbtMaxCount] at hVLenLt; omega
  have hVRo := pbtHomPtArrayAt_ro (i := vStart + chk) (by simp; omega)
    (fperm% [PbtShHeap] hmH0 : (PbtHomPtArrayAt vertsPtr (verts ++ []) ⋆ _) m)
  rw [List.getElem_append_left hLt] at hVRo
  have hMul : vertsPtr + (BitVec.ofNat 64 vStart + chkBv) * (128 : BitVec 64) =
      vertsPtr + BitVec.ofNat 64 (128 * (vStart + chk)) := by rw [bv64_mul128_pbt, hIdx]
  have hWL := hVRo.2.2.2.2.2.2.2.2.1; have hWN := hVRo.2.2.2.2.2.2.2.2.2.1
  rw [BitVec.add_assoc, ← hMul] at hWL hWN
  exact ⟨hVRo.2.2.2.2.1, hVRo.2.2.2.2.2.1, hWL, hWN, by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hLt, Option.getD_some]⟩

#assert_std3 bv64_ult_t
#assert_std3 bv64_ult_f
#assert_std3 bv64_ule_f
#assert_std3 pbt_sh_map_toHomPt3_extends
#assert_std3 pbt_sh_sgt0_iff

public theorem brep_pbt_sh_split_poly_hom_wp (Γ : Env)
    (hEval : Γ.Has "brep_pbt_eval_plane_hom" brepPbtEvalPlaneHomSpec)
    (hSide : Γ.Has "brep_pbt_sh_emit_side" brepPbtShEmitSideSpec) :
    ∀ xs m Q X, brepPbtShSplitPolyHomSpec xs m Q X →
      Func.wp Γ brep_pbt_sh_split_poly_hom.body xs m Q X := by
  dsimp [brep_pbt_sh_split_poly_hom]
  rintro ⟨ctxPtr, inPolyPtr, plPtr, outNegPtr, outPosPtr, ⟨⟩⟩ m Q X
    ⟨polyTmpPtr, st, verts, vCap, evalCap, inPoly, pl, R, hInPl, hm0, hRoR, hQ⟩
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
    (fperm% hm0 : ((PbtCtxSplitAt ctxPtr polyTmpPtr st verts vCap evalCap ⋆
      PbtPolySlot outNegPtr ⋆ PbtPolySlot outPosPtr) ⋆ R) m)
  obtain ⟨hInPolyRoR, hPlRoR⟩ := hRoR mR hRm
  have hmEq0 : (PbtCtxSplitAt ctxPtr polyTmpPtr st verts vCap evalCap ⋆
      PbtPolySlot outNegPtr ⋆ PbtPolySlot outPosPtr ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  obtain ⟨arenaPtr, vertsPtr, evalPtr, pad, hVLeCap, hVCapLe, hECapLe, hPadLt, hVertsIn, hWf0,
    lArena, lVerts, lVLen, lEval, lECap, hmH0⟩ := pbt_sh_open_heap hmEq0
  have hVLenLt : verts.length ≤ pbtMaxCount := by omega
  have hRet6 : (¬ (3 ≤ inPoly.vCount ∧ inPoly.vStart ≤ verts.length ∧
      inPoly.vCount ≤ verts.length - inPoly.vStart ∧
      (0 < pl.a.len ∨ 0 < pl.b.len ∨ 0 < pl.c.len) ∧
      ∀ k, k < inPoly.vCount →
        let v := verts.getD (inPoly.vStart + k) default; 0 < v.w.len ∧ v.w.neg = 0)) →
      Q (6#64, ()) m := fun hInv =>
    hQ 6#64 st verts m hWf0 (pbtArenaExtends_refl st) (by simp) (fun _ => rfl)
      (fun hv => absurd hv hInv) (fun _ => hm0) (fun h => absurd h (by decide))
      (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
  have hInRo0 := pbtPolyRoAt_lift (fperm% [PbtShHeap] hmH0 : (_ ⋆ Eq mR) m) hInPolyRoR
  have hPlRo0 := pbtHomPlaneRoAt_lift (fperm% [PbtShHeap] hmH0 : (_ ⋆ Eq mR) m) hPlRoR
  have hVs64 := bv64_ofNat_toNat_pbt hInRo0.2.1; have hVc64 := bv64_ofNat_toNat_pbt hInRo0.2.2.1
  have hVL64 :=
    bv64_ofNat_toNat_pbt (show verts.length < 2 ^ 64 by simp [pbtMaxCount] at hVLenLt; omega)
  have hEC64 := bv64_ofNat_toNat_pbt (show evalCap < 2 ^ 64 by simp [pbtMaxCount] at hECapLe; omega)
  have hPaL := hPlRo0.1.2.2.2.2.2.1; have hPbL := hPlRo0.2.1.2.2.2.2.2.1
  have hPcL := hPlRo0.2.2.1.2.2.2.2.2.1; rw [BitVec.add_assoc] at hPbL hPcL
  unfold Func.wp brep_pbt_sh_split_poly_hom_body; fsimp [pbtWpU]
  refine ⟨_, hInRo0.2.2.2.2.2.2.2.2.2.1, _, hInRo0.2.2.2.2.2.2.2.2.2.2.1, _, lVLen, ?_⟩
  constructor
  · intro h; have := bv64_ult_t h; simp [hVc64] at this; exact hRet6 fun hv => by omega
  · intro h; have hVcGe3 : 3 ≤ inPoly.vCount := by have := bv64_ult_f h; simp [hVc64] at this; omega
    constructor
    · intro h; have := bv64_ult_t h; rw [hVs64, hVL64] at this; exact hRet6 fun hv => by omega
    · intro h; have hVsLe : inPoly.vStart ≤ verts.length := by
        have := bv64_ult_f h; rw [hVs64, hVL64] at this; omega
      have hSub : (BitVec.ofNat 64 verts.length - BitVec.ofNat 64 inPoly.vStart).toNat =
          verts.length - inPoly.vStart := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hVs64, hVL64]; omega)), hVL64, hVs64]
      constructor
      · intro h; have := bv64_ult_t h; rw [hVc64, hSub] at this; exact hRet6 fun hv => by omega
      · intro h; have hVcLe : inPoly.vCount ≤ verts.length - inPoly.vStart := by
          have := bv64_ult_f h; rw [hVc64, hSub] at this; omega
        refine ⟨_, hPaL, _, hPbL, _, hPcL, ?_⟩; constructor
        · intro hOr0
          have := (bv64_or3_eq0_iff hPlRo0.1.2.1 hPlRo0.2.1.2.1 hPlRo0.2.2.1.2.1).mp hOr0
          exact hRet6 fun hv => by omega
        · intro hOrNe
          have hPlNz := pbt_sh_plane_nz_of_or_ne hPlRo0.1.2.1 hPlRo0.2.1.2.1 hPlRo0.2.2.1.2.1 hOrNe
          refine ⟨_, lVerts, ?_⟩
          apply wp_loop_group (ts := [i64])
            (Inv := fun n (chk, ()) ml =>
              m = ml ∧ n = inPoly.vCount - chk.toNat ∧ chk.toNat ≤ inPoly.vCount ∧
              ∀ k, k < chk.toNat →
                let v := verts.getD (inPoly.vStart + k) default; 0 < v.w.len ∧ v.w.neg = 0)
          · intro _ n ⟨chk, ⟨⟩⟩ ml ih ⟨rfl, _, hChkLe, hChkOk⟩
            fsimp [pbtWpU]; constructor
            · intro hLt
              have hChkLt : chk.toNat < inPoly.vCount := by
                have := bv64_ult_t hLt; rw [hVc64] at this; exact this
              obtain ⟨hWLb, hWNb, hWL, hWN, hGetD⟩ := pbt_sh_verts_ro_at hVs64 hVLenLt rfl
                (show inPoly.vStart + chk.toNat < verts.length by omega) hmH0
              refine ⟨_, hWL, ?_⟩; constructor
              · intro hWL0; have := bv64_eq0_nat hWLb hWL0
                exact hRet6 fun hv => by
                  have := hv.2.2.2.2 chk.toNat hChkLt; rw [hGetD] at this; omega
              · intro hWLNe; have hWPos := bv64_ne0_pos hWLNe
                refine ⟨_, hWN, ?_⟩; constructor
                · intro hWNNe; have := bv64_ne0_pos hWNNe
                  exact hRet6 fun hv => by
                    have := hv.2.2.2.2 chk.toNat hChkLt; rw [hGetD] at this; omega
                · intro hWN0; have hWN0n := bv64_eq0_nat hWNb hWN0
                  have hC1 :=
                    bv64_add1_toNat_pbt (x := chk) (by simp [pbtMaxCount] at hVLenLt; omega)
                  apply ih (inPoly.vCount - (chk.toNat + 1)) (chk + 1#64, ()) m (by omega)
                  refine ⟨rfl, by omega, by omega, fun k hk => ?_⟩
                  by_cases hkc : k = chk.toNat
                  · subst hkc; rw [hGetD]; exact ⟨hWPos, hWN0n⟩
                  · exact hChkOk k (by omega)
            · intro hGe
              have hChkEq : chk.toNat = inPoly.vCount := by
                have := bv64_ult_f hGe; rw [hVc64] at this; omega
              have hAllW : ∀ k, k < inPoly.vCount →
                  let v := verts.getD (inPoly.vStart + k) default; 0 < v.w.len ∧ v.w.neg = 0 :=
                fun k hk => hChkOk k (by omega)
              have hAllWIdx : ∀ (k : Nat) (hk : k < inPoly.vCount),
                  0 < (verts[inPoly.vStart + k]'(by omega)).w.len ∧
                  (verts[inPoly.vStart + k]'(by omega)).w.neg = 0 := fun k hk => by
                have := hAllW k hk
                rwa [List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem (show inPoly.vStart + k < verts.length by omega),
                  Option.getD_some] at this
              have hValid : 3 ≤ inPoly.vCount ∧ inPoly.vStart ≤ verts.length ∧
                  inPoly.vCount ≤ verts.length - inPoly.vStart ∧
                  (0 < pl.a.len ∨ 0 < pl.b.len ∨ 0 < pl.c.len) ∧
                  ∀ k, k < inPoly.vCount →
                    let v := verts.getD (inPoly.vStart + k) default; 0 < v.w.len ∧ v.w.neg = 0 :=
                ⟨hVcGe3, hVsLe, hVcLe, hPlNz, hAllW⟩
              have hRetCap : ∀ (st' : PbtArenaState) (extra : List PbtHomPtModel)
                  (evals : List PbtNumModel) (m' : Mem 64), st'.Wf → st.Extends st' →
                  verts.length + extra.length ≤ vCap → evals.length ≤ evalCap →
                  PbtShHeap ctxPtr polyTmpPtr arenaPtr vertsPtr evalPtr outNegPtr outPosPtr
                    vCap evalCap pad verts extra evals st' mR m' → Q (5#64, ()) m' :=
                fun st' extra evals m' hWf' hE' hVL' hEL' hm' =>
                  hQ 5#64 st' verts m' hWf' hE' (by simp) (fun hn => absurd hValid hn)
                    (fun _ => Or.inl rfl)
                    (fun _ => sep_eq_to_pred_pbt hRm (fperm% (pbt_sh_close_ctx_err hVL' hVCapLe
                      hEL' hECapLe hPadLt (fun v hv => (pbtHomPtInArena_extends hWf0 hWf' hE'
                        (hVertsIn v hv)).1) hm')))
                    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
                    (fun h => absurd h (by decide))
              clear ih
              refine ⟨_, lECap, ?_⟩; constructor
              · intro _; exact hRetCap st [] [] m hWf0 (pbtArenaExtends_refl st) (by omega)
                  (by simp) hmH0
              · intro hLeE
                have hVcLeE : inPoly.vCount ≤ evalCap := by
                  have := bv64_ult_f hLeE; rw [hVc64, hEC64] at this; exact this
                refine ⟨_, lArena, _, lEval, ?_⟩
                apply wp_loop_group (ts := [i64, i64, i64])
                  (Inv := fun n (hn, hp, k, ()) ml =>
                    n = inPoly.vCount - k.toNat ∧ k.toNat ≤ inPoly.vCount ∧
                    (hn = 0#64 ∨ hn = 1#64) ∧ (hp = 0#64 ∨ hp = 1#64) ∧
                    ∃ (stK : PbtArenaState) (evals : List PbtNumModel),
                      stK.Wf ∧ st.Extends stK ∧ evals.length = k.toNat ∧
                      (∀ t, t < k.toNat →
                        PbtNumInArena stK (evals.getD t default) ∧
                        pbtNumVal stK.limbs (evals.getD t default) =
                          pbtShEvalAt st verts inPoly pl t) ∧
                      (hn = 1#64 ↔ ∃ t, t < k.toNat ∧ pbtShEvalAt st verts inPoly pl t < 0) ∧
                      (hp = 1#64 ↔ ∃ t, t < k.toNat ∧ 0 < pbtShEvalAt st verts inPoly pl t) ∧
                      PbtShHeap ctxPtr polyTmpPtr arenaPtr vertsPtr evalPtr outNegPtr outPosPtr
                        vCap evalCap pad verts [] evals stK mR ml)
                · intro _ n ⟨hn, hp, k, ⟨⟩⟩ ml ih
                    ⟨_, hKLe, hHn01, hHp01, stK, evals, hWfK, hExtK, hELen, hEvs, hHnIff,
                     hHpIff, hmK⟩
                  fsimp [pbtWpU]; constructor
                  · intro hKLtBv
                    have hKLt : k.toNat < inPoly.vCount := by
                      have := bv64_ult_t hKLtBv; rw [hVc64] at this; exact this
                    have hK1 := bv64_add1_toNat_pbt (x := k)
                      (by simp [pbtMaxCount] at hVLenLt; omega)
                    have hSrcLt : inPoly.vStart + k.toNat < verts.length := by
                      clear hHnIff hHpIff; omega
                    have hkE : k.toNat < evalCap := Nat.lt_of_lt_of_le hKLt hVcLeE
                    have hVInK := pbtHomPtInArena_extends hWf0 hWfK hExtK
                      (hVertsIn _ (List.getElem_mem hSrcLt))
                    have hPlInK := pbtHomPlaneInArena_extends hWf0 hWfK hExtK hInPl
                    refine pbt_sh_eval_call hEval hVs64 hVLenLt hELen hkE hSrcLt
                      hVInK.1 hPlInK.1 hPlRoR ⟨hAllWIdx k.toNat hKLt, hPlNz⟩ hmK
                      (fun st1 m1 hWf1 hE1 hm1 => by
                        fsimp [pbtWpU]; constructor
                        · intro h; exact absurd h (by decide)
                        · intro _; constructor
                          · intro _; exact hRetCap st1 [] evals m1 hWf1 (pbtArenaExtends_trans
                              hExtK hE1)
                              (by omega) (by omega) hm1
                          · intro h; exact absurd rfl h)
                      fun st1 res m1 hWf1 hE1 hResIn hResV hm1 => ?_
                    rw [hVInK.2, hPlInK.2, ← pbtShEvalAt_eq hSrcLt] at hResV ⊢
                    have hExt01 := pbtArenaExtends_trans hExtK hE1
                    have hEvs1 := pbt_sh_eval_append hWfK hWf1 hE1 hELen hEvs hResIn hResV
                    have hNe23 := pbt_sh_sign_ne_23 (pbtShEvalAt st verts inPoly pl k.toNat)
                    fsimp [pbtWpU]; constructor
                    · intro h; exact absurd h hNe23.1
                    · intro _; constructor
                      · intro h; exact absurd h hNe23.2
                      · intro _
                        apply wp_join_group (ts := [i64, i64])
                          (P := fun (hn1, hp1, ()) ml1 =>
                            m1 = ml1 ∧ (hn1 = 0#64 ∨ hn1 = 1#64) ∧ (hp1 = 0#64 ∨ hp1 = 1#64) ∧
                            (hn1 = 1#64 ↔
                              ∃ t, t < k.toNat + 1 ∧ pbtShEvalAt st verts inPoly pl t < 0) ∧
                            (hp1 = 1#64 ↔
                              ∃ t, t < k.toNat + 1 ∧ 0 < pbtShEvalAt st verts inPoly pl t))
                        · rintro _ ⟨hn1, hp1, ⟨⟩⟩ ml1 ⟨rfl, h1, h2, h3, h4⟩
                          fsimp [pbtWpU]
                          apply ih (inPoly.vCount - (k.toNat + 1)) (hn1, hp1, k + 1#64, ()) m1
                            (by clear hHnIff hHpIff h3 h4; omega)
                          dsimp only; rw [hK1]
                          exact ⟨rfl, by omega, h1, h2, st1, evals ++ [res], hWf1, hExt01,
                            by simp [hELen], hEvs1, h3, h4, hm1⟩
                        · intro J2 hJ2; fsimp [pbtWpU]; constructor
                          · intro hSlt
                            have hLt := (pbt_sh_slt0_iff _).mp hSlt
                            exact hJ2 (1#64, hp, ()) m1 ⟨rfl, Or.inr rfl, hHp01,
                              ⟨fun _ => ⟨k.toNat, by omega, hLt⟩, fun _ => rfl⟩,
                              hHpIff.trans (pbt_sh_exists_succ_of_not (by omega))⟩
                          · intro hSge
                            have hGe : 0 ≤ pbtShEvalAt st verts inPoly pl k.toNat := by
                              by_cases hlt : pbtShEvalAt st verts inPoly pl k.toNat < 0
                              · exact absurd ((pbt_sh_slt0_iff _).mpr hlt) (by simpa [hSge])
                              · omega
                            apply wp_join_group (ts := [i64])
                              (P := fun (hp1, ()) ml1 =>
                                m1 = ml1 ∧ (hp1 = 0#64 ∨ hp1 = 1#64) ∧
                                (hp1 = 1#64 ↔
                                  ∃ t, t < k.toNat + 1 ∧ 0 < pbtShEvalAt st verts inPoly pl t))
                            · rintro _ ⟨hp1, ⟨⟩⟩ ml1 ⟨rfl, h2, h4⟩
                              fsimp [pbtWpU]; exact hJ2 (hn, hp1, ()) m1
                                ⟨rfl, hHn01, h2,
                                  hHnIff.trans (pbt_sh_exists_succ_of_not (by omega)), h4⟩
                            · intro J1 hJ1; fsimp [pbtWpU]; constructor
                              · intro hSgt
                                exact hJ1 (1#64, ()) m1 ⟨rfl, Or.inr rfl,
                                  ⟨fun _ => ⟨k.toNat, by omega, (pbt_sh_sgt0_iff _).mp hSgt⟩,
                                    fun _ => rfl⟩⟩
                              · intro hSle
                                have hLe : pbtShEvalAt st verts inPoly pl k.toNat ≤ 0 := by
                                  by_cases hgt : 0 < pbtShEvalAt st verts inPoly pl k.toNat
                                  · exact absurd ((pbt_sh_sgt0_iff _).mpr hgt) (by simpa [hSle])
                                  · omega
                                exact hJ1 (hp, ()) m1
                                  ⟨rfl, hHp01, hHpIff.trans (pbt_sh_exists_succ_of_not (by omega))⟩
                  · intro hKGeBv
                    have hKEq : k.toNat = inPoly.vCount := by
                      have := bv64_ult_f hKGeBv; rw [hVc64] at this; omega
                    rw [hKEq] at hELen hEvs hHnIff hHpIff
                    have hInRoK :=
                      pbtPolyRoAt_lift (fperm% [PbtShHeap] hmK : (_ ⋆ Eq mR) ml) hInPolyRoR
                    have hInV' : ∀ v ∈ verts, PbtHomPtInArena stK v := fun v hv =>
                      (pbtHomPtInArena_extends hWf0 hWfK hExtK (hVertsIn v hv)).1
                    have hAnyNeg := pbt_sh_any_eval_iff hVsLe hVcLe (· < 0) hHnIff
                    have hAnyPos := pbt_sh_any_eval_iff hVsLe hVcLe (0 < ·) hHpIff
                    clear ih hHnIff hHpIff
                    refine ⟨_, hInRoK.2.2.2.2.2.2.2.2.1, _, hInRoK.2.2.2.2.2.2.2.2.2.2.2.1,
                      _, hInRoK.2.2.2.2.2.2.2.2.2.2.2.2.1, _, hInRoK.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                        ?_⟩
                    apply wp_join_group (ts := [])
                      (P := fun () ml0 => ml = ml0 ∧ (hn = 1#64 ∨ hp = 1#64))
                    · rintro _ ⟨⟩ ml0 ⟨rfl, hNotCop⟩
                      fsimp [pbtWpU]; constructor
                      · intro hHp0
                        have hAnT :=
                          hAnyNeg.mpr (by
                            rcases hNotCop with h | h; exact h
                            rw [hHp0] at h; exact absurd h (by decide))
                        have hRes1 :
                          (pbtShSplitHom (pl.toHomPlane3 st.limbs) (pbtPolyVerts st.limbs verts
                            inPoly)).1 = .back := by
                          unfold pbtShSplitHom; simp [hAnT, pbt_sh_any_false_of_eq0 hAnyPos hHp0]
                        have hCls :=
                          pbt_sh_close_ctx_err (by omega) hVCapLe (by omega) hECapLe hPadLt hInV'
                            hmK
                        obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, hmN⟩ := pbtPolySlot_store
                          { inPoly with pad0 := 0, pad1 := 0 } hInRo0.1 hInRo0.2.1 hInRo0.2.2.1
                          hInRo0.2.2.2.1 hInRo0.2.2.2.2.1 hInRo0.2.2.2.2.2.1 (by dsimp; decide)
                            (by dsimp; decide)
                          (fperm% hCls : (PbtPolySlot outNegPtr ⋆ _) ml)
                        obtain ⟨oP, hmP⟩ :=
                          pbtPolySlot_store_vcount0 (fperm% hmN : (PbtPolySlot outPosPtr ⋆ _) _)
                        refine ⟨o0, o1, o2, o3, o4, o5, o6, o7, oP, ?_⟩
                        exact hQ 1#64 stK verts _ hWfK hExtK (by simp) (fun hn => absurd hValid hn)
                          (fun _ => Or.inr (by rw [hRes1]; rfl))
                          (fun h => by rcases h with h | h | h <;> exact absurd h (by decide))
                          (fun _ => sep_eq_to_pred_pbt hRm (fperm% hmP))
                          (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
                      · intro hHpNe0
                        have hHp1 : hp = 1#64 := by
                          rcases hHp01 with h | h; exact absurd h hHpNe0; exact h
                        constructor
                        · intro hHn0
                          have hRes2 :
                            (pbtShSplitHom (pl.toHomPlane3 st.limbs) (pbtPolyVerts st.limbs verts
                              inPoly)).1 = .front := by
                            unfold pbtShSplitHom
                            simp [pbt_sh_any_false_of_eq0 hAnyNeg hHn0, hAnyPos.mpr hHp1]
                          have hCls :=
                            pbt_sh_close_ctx_err (by omega) hVCapLe (by omega) hECapLe hPadLt hInV'
                              hmK
                          obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, hmP⟩ := pbtPolySlot_store
                            { inPoly with pad0 := 0, pad1 := 0 } hInRo0.1 hInRo0.2.1 hInRo0.2.2.1
                            hInRo0.2.2.2.1 hInRo0.2.2.2.2.1 hInRo0.2.2.2.2.2.1 (by dsimp; decide)
                              (by dsimp; decide)
                            (fperm% hCls : (PbtPolySlot outPosPtr ⋆ _) ml)
                          obtain ⟨oN, hmN⟩ :=
                            pbtPolySlot_store_vcount0 (fperm% hmP : (PbtPolySlot outNegPtr ⋆ _) _)
                          refine ⟨o0, o1, o2, o3, o4, o5, o6, o7, oN, ?_⟩
                          exact hQ 2#64 stK verts _ hWfK hExtK (by simp) (fun hn =>
                            absurd hValid hn)
                            (fun _ => Or.inr (by rw [hRes2]; rfl))
                            (fun h => by rcases h with h | h | h <;> exact absurd h (by decide))
                            (fun h => absurd h (by decide))
                            (fun _ => sep_eq_to_pred_pbt hRm (fperm% hmN))
                            (fun h => absurd h (by decide))
                        · intro hHnNe0
                          have hHn1 : hn = 1#64 := by
                            rcases hHn01 with h | h; exact absurd h hHnNe0; exact h
                          have hBothRes := pbt_sh_res_both_eq st verts inPoly pl hVsLe hVcLe
                            (hAnyNeg.mpr hHn1) (hAnyPos.mpr hHp1)
                          clear hAnyNeg hAnyPos hNotCop hHn01 hHp01 hHn1 hHp1
                          -- Call 1: emit negative side
                          apply wp_call_of_spec; apply hSide
                          dsimp only [vals, Arg.val, brepPbtShEmitSideSpec]
                          refine ⟨polyTmpPtr, arenaPtr, vertsPtr, evalPtr, st, stK, verts, [],
                            evals,
                            vCap, evalCap, pad, inPoly, pl,
                            PbtPolySlot outNegPtr ⋆ PbtPolySlot outPosPtr ⋆ Eq mR,
                            hWf0, hWfK, hExtK, Or.inr rfl, by simp [hVL64], by omega, hVCapLe,
                            hVcLeE, hECapLe, hPadLt, hVcGe3, hVsLe, hVcLe, hELen, hVertsIn, hAllW,
                            hEvs, by unfold PbtShHeap at hmK; exact fperm% hmK,
                            fun mS hmS =>
                              pbtPolyRoAt_lift (fperm% hmS : (_ ⋆ Eq mR) mS) hInPolyRoR, ?_⟩
                          intro rcN stN negEx mlN hWfN hExtKN hVLeN hmN hCaseN
                          have hExt0N := pbtArenaExtends_trans hExtK hExtKN
                          fsimp [pbtWpU]; constructor
                          · intro _
                            rw [List.nil_append] at hmN
                            exact hRetCap stN negEx evals mlN hWfN hExt0N (by simp at hVLeN; omega)
                              (by omega) (by unfold PbtShHeap; exact fperm% hmN)
                          · intro hNotGtN
                            have hLeMaxN : rcN.toNat ≤ pbtMaxCount := by
                              have := bv64_ult_f hNotGtN; exact this
                            rcases hCaseN with rfl | ⟨rfl, hNegV, hEvInN, hNegMap⟩
                            · have : (BitVec.ofNat 64 (pbtMaxCount + 1)).toNat = pbtMaxCount + 1 :=
                                bv64_ofNat_toNat_pbt (by simp [pbtMaxCount])
                              omega
                            have hEvsN : ∀ t, t < inPoly.vCount →
                                PbtNumInArena stN (evals.getD t default) ∧
                                pbtNumVal stN.limbs (evals.getD t default) =
                                  pbtShEvalAt st verts inPoly pl t := by
                              intro t ht; have ⟨hTi, hTv⟩ := hEvs t ht
                              have hEx := pbtNumInArena_extends hWfK hWfN hExtKN hTi
                              exact ⟨hEx.1, by rw [hEx.2, hTv]⟩
                            -- Call 2: emit positive side
                            apply wp_call_of_spec; apply hSide
                            dsimp only [vals, Arg.val, brepPbtShEmitSideSpec]
                            refine ⟨polyTmpPtr, arenaPtr, vertsPtr, evalPtr, st, stN, verts, negEx,
                              evals,
                              vCap, evalCap, pad, inPoly, pl,
                              PbtPolySlot outNegPtr ⋆ PbtPolySlot outPosPtr ⋆ Eq mR,
                              hWf0, hWfN, hExt0N, Or.inl rfl,
                              by simp only [List.length_nil, Nat.add_zero]
                                 exact bv64_ofNat_toNat_pbt
                                   (by simp [pbtMaxCount] at hVCapLe; simp at hVLeN; omega),
                              by simp at hVLeN; omega, hVCapLe, hVcLeE, hECapLe, hPadLt, hVcGe3,
                                hVsLe,
                              hVcLe, hELen, hVertsIn, hAllW, hEvsN,
                              by rw [List.nil_append] at hmN; exact fperm% hmN,
                              fun mS hmS =>
                                pbtPolyRoAt_lift (fperm% hmS : (_ ⋆ Eq mR) mS) hInPolyRoR, ?_⟩
                            intro rcP stP posEx mlP hWfP hExtNP hVLeP hmP hCaseP
                            have hExt0P := pbtArenaExtends_trans hExt0N hExtNP
                            fsimp [pbtWpU]; constructor
                            · intro _
                              exact hRetCap stP (negEx ++ posEx) evals mlP hWfP hExt0P
                                (by simp; omega) (by omega) (by unfold PbtShHeap; exact fperm% hmP)
                            · intro hNotGtP
                              have hLeMaxP : rcP.toNat ≤ pbtMaxCount := by
                                have := bv64_ult_f hNotGtP; exact this
                              rcases hCaseP with rfl | ⟨rfl, hPosV, _, hPosMap⟩
                              · have : (BitVec.ofNat 64 (pbtMaxCount + 1)).toNat = pbtMaxCount +
                                  1 :=
                                  bv64_ofNat_toNat_pbt (by simp [pbtMaxCount])
                                omega
                              have hCurV1 : BitVec.ofNat 64 (verts.length +
                                  ([] : List PbtHomPtModel).length + negEx.length) =
                                  BitVec.ofNat 64 (verts.length + negEx.length) := by simp
                              have hLenAll : (verts ++ negEx ++ posEx).length =
                                  verts.length + negEx.length + posEx.length := by
                                simp only [List.length_append]
                              have ⟨hNegSub, hPosSub⟩ := pbt_sh_both_sub_len hVCapLe hVL64 hVLeP
                              obtain ⟨okVL, hmVL⟩ := pbt_sh_ctx_set_vlen
                                (vLenNew := (verts ++ negEx ++ posEx).length)
                                (fperm% hmP : (array64 ctxPtr _ ⋆ _) mlP)
                              let negP : PbtPolyModel := { inPoly with
                                vStart := verts.length, vCount := negEx.length,
                                pad0 := 0, pad1 := 0 }
                              let posP : PbtPolyModel := { inPoly with
                                vStart := verts.length + negEx.length, vCount := posEx.length,
                                pad0 := 0, pad1 := 0 }
                              obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, hmON⟩ :=
                                pbtPolySlot_store negP hInRo0.1
                                  (by dsimp [negP]; simp [pbtMaxCount] at hVCapLe; omega)
                                  (by dsimp [negP]; simp [pbtMaxCount] at hVCapLe; omega)
                                  hInRo0.2.2.2.1 hInRo0.2.2.2.2.1 hInRo0.2.2.2.2.2.1
                                  (by dsimp [negP]; decide) (by dsimp [negP]; decide)
                                  (fperm% hmVL : (PbtPolySlot outNegPtr ⋆ _) _)
                              obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, hmOP⟩ :=
                                pbtPolySlot_store posP hInRo0.1
                                  (by dsimp [posP]; simp [pbtMaxCount] at hVCapLe; omega)
                                  (by dsimp [posP]; simp [pbtMaxCount] at hVCapLe; omega)
                                  hInRo0.2.2.2.1 hInRo0.2.2.2.2.1 hInRo0.2.2.2.2.2.1
                                  (by dsimp [posP]; decide) (by dsimp [posP]; decide)
                                  (fperm% hmON : (PbtPolySlot outPosPtr ⋆ _) _)
                              have hCtxP := pbt_sh_close_both_ctx (negP := negP) (posP := posP)
                                hWf0 hWfN hWfP hExt0P hExtNP hVCapLe hECapLe hPadLt hVLeP (by omega)
                                hVertsIn hNegV hPosV (fperm% hmOP)
                              rw [hNegSub, hPosSub, hCurV1, ← hLenAll]
                              refine ⟨okVL, n0, n1, n2, n3, n4, n5, n6, n7, p0, p1, p2, p3, p4, p5,
                                p6, p7, ?_⟩
                              exact hQ 3#64 stP (verts ++ negEx ++ posEx) _ hWfP hExt0P
                                (by rw [List.append_assoc, List.take_left])
                                (fun hn => absurd hValid hn)
                                (fun _ => Or.inr (by rw [hBothRes.1]; rfl))
                                (fun h => by rcases h with h | h | h <;> exact absurd h (by decide))
                                (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
                                (fun _ => pbt_sh_both_post hWfN hWfP hExtNP hRm hBothRes hNegV hPosV
                                  hNegMap (by simpa [List.nil_append] using hPosMap) (fperm% hCtxP))
                    · intro J0 hJ0; fsimp [pbtWpU]; constructor
                      · intro hHn0; constructor
                        · intro hHp0
                          have hRes0 : (pbtShSplitHom (pl.toHomPlane3 st.limbs)
                              (pbtPolyVerts st.limbs verts inPoly)).1 = .coplanar := by
                            unfold pbtShSplitHom
                            simp [pbt_sh_any_false_of_eq0 hAnyNeg hHn0,
                              pbt_sh_any_false_of_eq0 hAnyPos hHp0]
                          have hCls := pbt_sh_close_ctx_err (by omega) hVCapLe (by omega) hECapLe
                            hPadLt hInV' hmK
                          obtain ⟨oN, hmN⟩ :=
                            pbtPolySlot_store_vcount0 (fperm% hCls : (PbtPolySlot outNegPtr ⋆ _) ml)
                          obtain ⟨oP, hmP⟩ :=
                            pbtPolySlot_store_vcount0 (fperm% hmN : (PbtPolySlot outPosPtr ⋆ _) _)
                          refine ⟨oN, oP, ?_⟩
                          exact hQ 0#64 stK verts _ hWfK hExtK (by simp)
                            (fun hn => absurd hValid hn) (fun _ => Or.inr (by rw [hRes0]; rfl))
                            (fun _ => sep_eq_to_pred_pbt hRm (fperm% hmP))
                            (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
                            (fun h => absurd h (by decide))
                        · intro hHpNe0
                          exact hJ0 () ml ⟨rfl,
                            Or.inr (by rcases hHp01 with h | h; exact absurd h hHpNe0; exact h)⟩
                      · intro hHnNe0
                        exact hJ0 () ml ⟨rfl,
                          Or.inl (by rcases hHn01 with h | h; exact absurd h hHnNe0; exact h)⟩
                · intro JK hJK; fsimp [pbtWpU]
                  apply hJK inPoly.vCount (0#64, 0#64, 0#64, ()) m
                  exact ⟨by simp, by simp, Or.inl rfl, Or.inl rfl, st, [], hWf0,
                    pbtArenaExtends_refl st, rfl, fun _ ht => by simp at ht,
                    ⟨fun h => absurd h (by decide), fun ⟨_, ht, _⟩ => by simp at ht⟩,
                    ⟨fun h => absurd h (by decide), fun ⟨_, ht, _⟩ => by simp at ht⟩, hmH0⟩
          · intro JC hJC; fsimp [pbtWpU]
            apply hJC inPoly.vCount (0#64, ()) m
            exact ⟨rfl, by simp, by simp, fun _ hk => by simp at hk⟩

#assert_std3 brep_pbt_sh_split_poly_hom_wp


public theorem pbtWorkItemAt_to_slot_sep {p : BitVec 64} {w : PbtWorkItemModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (PbtWorkItemAt p w ⋆ R) m) :
    (PbtWorkSlot p ⋆ R) m :=
  sep_mono (fun _ hw => ⟨_, rfl, hw.2.2.2.2.2.2.2.2⟩) hm

public theorem pbtWorkItemAt_loads {p : BitVec 64} {w : PbtWorkItemModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (PbtWorkItemAt p w ⋆ R) m) :
    w.planeId < 2 ^ 64 ∧ w.vStart < 2 ^ 64 ∧ w.vCount < 2 ^ 64 ∧ w.srcSolid < 2 ^ 64 ∧
    w.faceId < 2 ^ 64 ∧ w.flipped < 2 ^ 64 ∧ w.nodeIdx < 2 ^ 64 ∧ w.stage < 2 ^ 64 ∧
    loadVal m i64 p = some (BitVec.ofNat 64 w.planeId) ∧
    loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 w.vStart) ∧
    loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 w.vCount) ∧
    loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 w.srcSolid) ∧
    loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 w.faceId) ∧
    loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 w.flipped) ∧
    loadVal m i64 (p + 48#64) = some (BitVec.ofNat 64 w.nodeIdx) ∧
    loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 w.stage) := by
  obtain ⟨ma, mb, hu, hdj, ⟨h0, h1, h2, h3, h4, h5, h6, h7, harr⟩, hmb⟩ := sep_iff.mp hm
  have hA : (array64 p [BitVec.ofNat 64 w.planeId, BitVec.ofNat 64 w.vStart,
      BitVec.ofNat 64 w.vCount, BitVec.ofNat 64 w.srcSolid, BitVec.ofNat 64 w.faceId,
      BitVec.ofNat 64 w.flipped, BitVec.ofNat 64 w.nodeIdx, BitVec.ofNat 64 w.stage] ⋆ R) m :=
    sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7,
    by simpa using loadVal_array64 (i := 0) (by simp) hA,
    by simpa using loadVal_array64 (i := 1) (by simp) hA,
    by simpa using loadVal_array64 (i := 2) (by simp) hA,
    by simpa using loadVal_array64 (i := 3) (by simp) hA,
    by simpa using loadVal_array64 (i := 4) (by simp) hA,
    by simpa using loadVal_array64 (i := 5) (by simp) hA,
    by simpa using loadVal_array64 (i := 6) (by simp) hA,
    by simpa using loadVal_array64 (i := 7) (by simp) hA⟩

public theorem pbtWorkItemAt_set_nodeIdx {p : BitVec 64} {w : PbtWorkItemModel} {ni : Nat}
    (hni : ni < 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64} (hm : (PbtWorkItemAt p w ⋆ R) m) :
    storeOk m i64 (p + 48#64) ∧
    (PbtWorkItemAt p { w with nodeIdx := ni } ⋆ R)
      (storeMem m i64 (p + 48#64) (BitVec.ofNat 64 ni)) := by
  obtain ⟨ma, mb, hu, hdj, ⟨h0, h1, h2, h3, h4, h5, _, h7, harr⟩, hmb⟩ := sep_iff.mp hm
  rw [array64_eight_eq_pbt] at harr
  have hs : ((cell64 p _ ⋆ cell64 (p + 8#64) _ ⋆ cell64 (p + 16#64) _ ⋆ cell64 (p + 24#64) _ ⋆
      cell64 (p + 32#64) _ ⋆ cell64 (p + 40#64) _ ⋆ cell64 (p + 48#64) _ ⋆
      cell64 (p + 56#64) _) ⋆ R) m := sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩
  obtain ⟨ok, hm'⟩ := store_cell64 (BitVec.ofNat 64 ni)
    (fperm% hs : (cell64 (p + 48#64) _ ⋆ _) m)
  refine ⟨ok, ?_⟩
  have hA : (array64 p [BitVec.ofNat 64 w.planeId, BitVec.ofNat 64 w.vStart,
      BitVec.ofNat 64 w.vCount, BitVec.ofNat 64 w.srcSolid, BitVec.ofNat 64 w.faceId,
      BitVec.ofNat 64 w.flipped, BitVec.ofNat 64 ni, BitVec.ofNat 64 w.stage] ⋆ R)
      (storeMem m i64 (p + 48#64) (BitVec.ofNat 64 ni)) := by
    rw [array64_eight_eq_pbt]; exact fperm% hm'
  obtain ⟨mA, mB, hu', hdj', hA', hB'⟩ := sep_iff.mp hA
  exact sep_iff.mpr ⟨mA, mB, hu', hdj', ⟨h0, h1, h2, h3, h4, h5, hni, h7, hA'⟩, hB'⟩

public theorem pbtWorkItemAt_set_stage1 {p : BitVec 64} {w : PbtWorkItemModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (PbtWorkItemAt p w ⋆ R) m) :
    storeOk m i64 (p + 48#64) ∧
    storeOk (storeMem m i64 (p + 48#64) 0#64) i64 (p + 56#64) ∧
    (PbtWorkItemAt p { w with nodeIdx := 0, stage := 1 } ⋆ R)
      (storeMem (storeMem m i64 (p + 48#64) 0#64) i64 (p + 56#64) 1#64) := by
  obtain ⟨ma, mb, hu, hdj, ⟨h0, h1, h2, h3, h4, h5, _, _, harr⟩, hmb⟩ := sep_iff.mp hm
  rw [array64_eight_eq_pbt] at harr
  have hs : ((cell64 p _ ⋆ cell64 (p + 8#64) _ ⋆ cell64 (p + 16#64) _ ⋆ cell64 (p + 24#64) _ ⋆
      cell64 (p + 32#64) _ ⋆ cell64 (p + 40#64) _ ⋆ cell64 (p + 48#64) _ ⋆
      cell64 (p + 56#64) _) ⋆ R) m := sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩
  obtain ⟨ok0, m1⟩ := store_cell64 0#64 (fperm% hs : (cell64 (p + 48#64) _ ⋆ _) m)
  obtain ⟨ok1, m2⟩ := store_cell64 1#64 (fperm% m1 : (cell64 (p + 56#64) _ ⋆ _) _)
  refine ⟨ok0, ok1, ?_⟩
  have hA : (array64 p [BitVec.ofNat 64 w.planeId, BitVec.ofNat 64 w.vStart,
      BitVec.ofNat 64 w.vCount, BitVec.ofNat 64 w.srcSolid, BitVec.ofNat 64 w.faceId,
      BitVec.ofNat 64 w.flipped, 0#64, 1#64] ⋆ R)
      (storeMem (storeMem m i64 (p + 48#64) 0#64) i64 (p + 56#64) 1#64) := by
    rw [array64_eight_eq_pbt]; exact fperm% m2
  obtain ⟨mA, mB, hu', hdj', hA', hB'⟩ := sep_iff.mp hA
  exact sep_iff.mpr ⟨mA, mB, hu', hdj', ⟨h0, h1, h2, h3, h4, h5, by dsimp; decide, by dsimp; decide,
    hA'⟩, hB'⟩

public theorem pbtWorkSlot_store {p : BitVec 64} (w : PbtWorkItemModel)
    (h0 : w.planeId < 2 ^ 64) (h1 : w.vStart < 2 ^ 64) (h2 : w.vCount < 2 ^ 64)
    (h3 : w.srcSolid < 2 ^ 64) (h4 : w.faceId < 2 ^ 64) (h5 : w.flipped < 2 ^ 64)
    (h6 : w.nodeIdx < 2 ^ 64) (h7 : w.stage < 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (PbtWorkSlot p ⋆ R) m) :
    let m1 := storeMem m i64 p (BitVec.ofNat 64 w.planeId)
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofNat 64 w.vStart)
    let m3 := storeMem m2 i64 (p + 16#64) (BitVec.ofNat 64 w.vCount)
    let m4 := storeMem m3 i64 (p + 24#64) (BitVec.ofNat 64 w.srcSolid)
    let m5 := storeMem m4 i64 (p + 32#64) (BitVec.ofNat 64 w.faceId)
    let m6 := storeMem m5 i64 (p + 40#64) (BitVec.ofNat 64 w.flipped)
    let m7 := storeMem m6 i64 (p + 48#64) (BitVec.ofNat 64 w.nodeIdx)
    let m8 := storeMem m7 i64 (p + 56#64) (BitVec.ofNat 64 w.stage)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧ storeOk m5 i64 (p + 40#64) ∧
    storeOk m6 i64 (p + 48#64) ∧ storeOk m7 i64 (p + 56#64) ∧ (PbtWorkItemAt p w ⋆ R) m8 := by
  have hP : (PbtPolySlot p ⋆ R) m := hm
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, hmP⟩ := pbtPolySlot_store
    ⟨w.planeId, w.vStart, w.vCount, w.srcSolid, w.faceId, w.flipped, w.nodeIdx, w.stage⟩
    h0 h1 h2 h3 h4 h5 h6 h7 hP
  refine ⟨o0, o1, o2, o3, o4, o5, o6, o7, ?_⟩
  exact sep_mono (fun _ hp => hp) hmP

public theorem pbtWorkArrayAt_snoc (base : BitVec 64) (ws : List PbtWorkItemModel)
    (w : PbtWorkItemModel) :
    PbtWorkArrayAt base (ws ++ [w]) =
      (PbtWorkArrayAt base ws ⋆ PbtWorkItemAt (base + BitVec.ofNat 64 (64 * ws.length)) w) := by
  induction ws generalizing base with
  | nil => simp only [List.nil_append, PbtWorkArrayAt, List.length_nil, Nat.mul_zero,
      BitVec.add_zero]; sep_perm!
  | cons x rest ih =>
    simp only [List.cons_append, PbtWorkArrayAt, List.length_cons]
    rw [ih (base + 64#64)]
    have hEq := bv64_add_mul_step base 64 rest.length
    rw [show BitVec.ofNat 64 64 = 64#64 from rfl] at hEq; rw [hEq]; sep_perm!

public theorem pbtWorkArrayAt_to_slots (base : BitVec 64) (ws : List PbtWorkItemModel)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (PbtWorkArrayAt base ws ⋆ R) m) :
    (PbtWorkSlots base ws.length ⋆ R) m := by
  induction ws generalizing base R with
  | nil => simpa [PbtWorkArrayAt, PbtWorkSlots] using hm
  | cons x rest ih =>
    simp only [PbtWorkArrayAt, PbtWorkSlots, List.length_cons] at hm ⊢
    have h1 := pbtWorkItemAt_to_slot_sep (fperm% hm : (PbtWorkItemAt base x ⋆ _) m)
    have h2 := ih (base + 64#64) (fperm% h1 : (PbtWorkArrayAt (base + 64#64) rest ⋆ _) m)
    exact fperm% h2

public theorem pbtWorkSlots_append (base : BitVec 64) (a b : Nat) :
    PbtWorkSlots base (a + b) =
      (PbtWorkSlots base a ⋆ PbtWorkSlots (base + BitVec.ofNat 64 (64 * a)) b) := by
  induction a generalizing base with
  | zero => simp only [Nat.zero_add, PbtWorkSlots, Nat.mul_zero, BitVec.add_zero]; sep_perm!
  | succ k ih =>
    rw [Nat.succ_add]; simp only [PbtWorkSlots]; rw [ih (base + 64#64)]
    have hEq := bv64_add_mul_step base 64 k
    rw [show BitVec.ofNat 64 64 = 64#64 from rfl] at hEq; rw [hEq]; sep_perm!

public theorem pbtPolyArrayAt_append (base : BitVec 64) (xs ys : List PbtPolyModel) :
    PbtPolyArrayAt base (xs ++ ys) =
      (PbtPolyArrayAt base xs ⋆ PbtPolyArrayAt (base + BitVec.ofNat 64 (64 * xs.length)) ys) := by
  induction xs generalizing base with
  | nil => simp only [List.nil_append, PbtPolyArrayAt, List.length_nil, Nat.mul_zero,
      BitVec.add_zero]; sep_perm!
  | cons x rest ih =>
    simp only [List.cons_append, PbtPolyArrayAt, List.length_cons]; rw [ih (base + 64#64)]
    have hEq := bv64_add_mul_step base 64 rest.length
    rw [show BitVec.ofNat 64 64 = 64#64 from rfl] at hEq; rw [hEq]; sep_perm!

public theorem pbtPolyArrayAt_to_slots (base : BitVec 64) (ps : List PbtPolyModel)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (PbtPolyArrayAt base ps ⋆ R) m) :
    (PbtPolySlots base ps.length ⋆ R) m := by
  induction ps generalizing base R with
  | nil => simpa [PbtPolyArrayAt, PbtPolySlots] using hm
  | cons x rest ih =>
    simp only [PbtPolyArrayAt, PbtPolySlots, List.length_cons] at hm ⊢
    have h1 := pbtPolyAt_to_slot_sep (fperm% hm : (PbtPolyAt base x ⋆ _) m)
    have h2 := ih (base + 64#64) (fperm% h1 : (PbtPolyArrayAt (base + 64#64) rest ⋆ _) m)
    exact fperm% h2

public theorem pbtPolySlots_append (base : BitVec 64) (a b : Nat) :
    PbtPolySlots base (a + b) =
      (PbtPolySlots base a ⋆ PbtPolySlots (base + BitVec.ofNat 64 (64 * a)) b) := by
  induction a generalizing base with
  | zero => simp only [Nat.zero_add, PbtPolySlots, Nat.mul_zero, BitVec.add_zero]; sep_perm!
  | succ k ih =>
    rw [Nat.succ_add]; simp only [PbtPolySlots]; rw [ih (base + 64#64)]
    have hEq := bv64_add_mul_step base 64 k
    rw [show BitVec.ofNat 64 64 = 64#64 from rfl] at hEq; rw [hEq]; sep_perm!

public theorem pbtPolyBufAt_loads {p dstPtr : BitVec 64} {cap cnt pad : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (PbtPolyBufAt p dstPtr cap cnt pad ⋆ R) m) :
    cap < 2 ^ 64 ∧ cnt < 2 ^ 64 ∧ pad < 2 ^ 64 ∧
    loadVal m i64 p = some dstPtr ∧
    loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 cap) ∧
    loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 cnt) := by
  obtain ⟨ma, mb, hu, hdj, ⟨h0, h1, h2, harr⟩, hmb⟩ := sep_iff.mp hm
  have hA : (array64 p [dstPtr, BitVec.ofNat 64 cap, BitVec.ofNat 64 cnt,
      BitVec.ofNat 64 pad] ⋆ R) m := sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩
  exact ⟨h0, h1, h2,
    by simpa using loadVal_array64 (i := 0) (by simp) hA,
    by simpa using loadVal_array64 (i := 1) (by simp) hA,
    by simpa using loadVal_array64 (i := 2) (by simp) hA⟩

public theorem pbtPolyBufAt_set_count {p dstPtr : BitVec 64} {cap cnt pad cnt' : Nat}
    (hcnt' : cnt' < 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (PbtPolyBufAt p dstPtr cap cnt pad ⋆ R) m) :
    storeOk m i64 (p + 16#64) ∧
    (PbtPolyBufAt p dstPtr cap cnt' pad ⋆ R)
      (storeMem m i64 (p + 16#64) (BitVec.ofNat 64 cnt')) := by
  obtain ⟨ma, mb, hu, hdj, ⟨h0, _, h2, harr⟩, hmb⟩ := sep_iff.mp hm
  rw [array64_four_eq_pbt] at harr
  have hs : ((cell64 p dstPtr ⋆ cell64 (p + 8#64) _ ⋆ cell64 (p + 16#64) _ ⋆
      cell64 (p + 24#64) _) ⋆ R) m := sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩
  obtain ⟨ok, hm'⟩ := store_cell64 (BitVec.ofNat 64 cnt')
    (fperm% hs : (cell64 (p + 16#64) _ ⋆ _) m)
  refine ⟨ok, ?_⟩
  have hA : (array64 p [dstPtr, BitVec.ofNat 64 cap, BitVec.ofNat 64 cnt',
      BitVec.ofNat 64 pad] ⋆ R) (storeMem m i64 (p + 16#64) (BitVec.ofNat 64 cnt')) := by
    rw [array64_four_eq_pbt]; exact fperm% hm'
  obtain ⟨mA, mB, hu', hdj', hA', hB'⟩ := sep_iff.mp hA
  exact sep_iff.mpr ⟨mA, mB, hu', hdj', ⟨h0, hcnt', h2, hA'⟩, hB'⟩


public theorem pbtBspNodeRoArrayAt_lift {P : Mem 64 → Prop} {mR m : Mem 64} {base : BitVec 64}
    {nodes : List PbtBspNodeModel} (hm : (P ⋆ Eq mR) m) (hR : PbtBspNodeRoArrayAt base nodes mR) :
    PbtBspNodeRoArrayAt base nodes m :=
  ⟨hR.1, fun i hi => by
    have hEq : (Eq mR ⋆ P) m := by fperm hm
    rcases hR.2 i hi with ⟨h0, h1, h2, h3, h4, h5, h6, h7, l0, l1, l2, l3, l4, l5, l6, l7⟩
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, loadVal_frame hEq l0, loadVal_frame hEq l1,
      loadVal_frame hEq l2, loadVal_frame hEq l3, loadVal_frame hEq l4, loadVal_frame hEq l5,
      loadVal_frame hEq l6, loadVal_frame hEq l7⟩⟩

public theorem pbtHomPlaneRoArrayAt_lift {P : Mem 64 → Prop} {mR m : Mem 64} {base : BitVec 64}
    {pls : List PbtHomPlaneModel} (hm : (P ⋆ Eq mR) m) (hR : PbtHomPlaneRoArrayAt base pls mR) :
    PbtHomPlaneRoArrayAt base pls m :=
  ⟨hR.1, fun i hi => pbtHomPlaneRoAt_lift hm (hR.2 i hi)⟩

public theorem pbtBspNodeRoAt_lift {P : Mem 64 → Prop} {mR m : Mem 64} {p : BitVec 64}
    {nd : PbtBspNodeModel} (hm : (P ⋆ Eq mR) m) (hR : PbtBspNodeRoAt p nd mR) :
    PbtBspNodeRoAt p nd m := by
  have hEq : (Eq mR ⋆ P) m := by fperm hm
  rcases hR with ⟨h0, h1, h2, h3, h4, h5, h6, h7, l0, l1, l2, l3, l4, l5, l6, l7⟩
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, loadVal_frame hEq l0, loadVal_frame hEq l1,
    loadVal_frame hEq l2, loadVal_frame hEq l3, loadVal_frame hEq l4, loadVal_frame hEq l5,
    loadVal_frame hEq l6, loadVal_frame hEq l7⟩

public theorem pbtPolySlot_copy_work {p wp : BitVec 64} {w : PbtWorkItemModel} {flp : Nat}
    (hFlp : flp < 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (PbtPolySlot p ⋆ PbtWorkItemAt wp w ⋆ R) m) :
    let emP : PbtPolyModel := { pbtWorkToPoly w with flipped := flp }
    let m1 := storeMem m i64 p (BitVec.ofNat 64 emP.planeId)
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofNat 64 emP.vStart)
    let m3 := storeMem m2 i64 (p + 16#64) (BitVec.ofNat 64 emP.vCount)
    let m4 := storeMem m3 i64 (p + 24#64) (BitVec.ofNat 64 emP.srcSolid)
    let m5 := storeMem m4 i64 (p + 32#64) (BitVec.ofNat 64 emP.faceId)
    let m6 := storeMem m5 i64 (p + 40#64) (BitVec.ofNat 64 emP.flipped)
    let m7 := storeMem m6 i64 (p + 48#64) 0#64
    let m8 := storeMem m7 i64 (p + 56#64) 0#64
    loadVal m i64 wp = some (BitVec.ofNat 64 w.planeId) ∧ storeOk m i64 p ∧
    loadVal m1 i64 (wp + 8#64) = some (BitVec.ofNat 64 w.vStart) ∧ storeOk m1 i64 (p + 8#64) ∧
    loadVal m2 i64 (wp + 16#64) = some (BitVec.ofNat 64 w.vCount) ∧ storeOk m2 i64 (p + 16#64) ∧
    loadVal m3 i64 (wp + 24#64) = some (BitVec.ofNat 64 w.srcSolid) ∧ storeOk m3 i64 (p + 24#64) ∧
    loadVal m4 i64 (wp + 32#64) = some (BitVec.ofNat 64 w.faceId) ∧ storeOk m4 i64 (p + 32#64) ∧
    loadVal m5 i64 (wp + 40#64) = some (BitVec.ofNat 64 w.flipped) ∧ storeOk m5 i64 (p + 40#64) ∧
    storeOk m6 i64 (p + 48#64) ∧ storeOk m7 i64 (p + 56#64) ∧
    (PbtPolyAt p emP ⋆ PbtWorkItemAt wp w ⋆ R) m8 := by
  dsimp only [pbtWorkToPoly]
  have hW0 := pbtWorkItemAt_loads (fperm% hm : (PbtWorkItemAt wp w ⋆ _) m)
  obtain ⟨ma, mb, hu, hdj, ⟨ws, hws, harr⟩, hmb⟩ := sep_iff.mp
    (fperm% hm : (PbtPolySlot p ⋆ (PbtWorkItemAt wp w ⋆ R)) m)
  match ws, hws, harr with
  | [w0, w1, w2, w3, w4, w5, w6, w7], _, harr =>
    rw [array64_eight_eq_pbt] at harr
    have hs0 : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
        cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆
        cell64 (p + 48#64) w6 ⋆ cell64 (p + 56#64) w7) ⋆ (PbtWorkItemAt wp w ⋆ R)) m :=
      sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩
    obtain ⟨ok0, hm1⟩ := store_cell64 (BitVec.ofNat 64 w.planeId) (fperm% hs0 : (cell64 p w0 ⋆ _) m)
    have hW1 := pbtWorkItemAt_loads (fperm% hm1 : (PbtWorkItemAt wp w ⋆ _) _)
    obtain ⟨ok1, hm2⟩ :=
      store_cell64 (BitVec.ofNat 64 w.vStart) (fperm% hm1 : (cell64 (p + 8#64) w1 ⋆ _) _)
    have hW2 := pbtWorkItemAt_loads (fperm% hm2 : (PbtWorkItemAt wp w ⋆ _) _)
    obtain ⟨ok2, hm3⟩ :=
      store_cell64 (BitVec.ofNat 64 w.vCount) (fperm% hm2 : (cell64 (p + 16#64) w2 ⋆ _) _)
    have hW3 := pbtWorkItemAt_loads (fperm% hm3 : (PbtWorkItemAt wp w ⋆ _) _)
    obtain ⟨ok3, hm4⟩ :=
      store_cell64 (BitVec.ofNat 64 w.srcSolid) (fperm% hm3 : (cell64 (p + 24#64) w3 ⋆ _) _)
    have hW4 := pbtWorkItemAt_loads (fperm% hm4 : (PbtWorkItemAt wp w ⋆ _) _)
    obtain ⟨ok4, hm5⟩ :=
      store_cell64 (BitVec.ofNat 64 w.faceId) (fperm% hm4 : (cell64 (p + 32#64) w4 ⋆ _) _)
    have hW5 := pbtWorkItemAt_loads (fperm% hm5 : (PbtWorkItemAt wp w ⋆ _) _)
    obtain ⟨ok5, hm6⟩ :=
      store_cell64 (BitVec.ofNat 64 flp) (fperm% hm5 : (cell64 (p + 40#64) w5 ⋆ _) _)
    obtain ⟨ok6, hm7⟩ := store_cell64 0#64 (fperm% hm6 : (cell64 (p + 48#64) w6 ⋆ _) _)
    obtain ⟨ok7, hm8⟩ := store_cell64 0#64 (fperm% hm7 : (cell64 (p + 56#64) w7 ⋆ _) _)
    refine ⟨hW0.2.2.2.2.2.2.2.2.1, ok0, hW1.2.2.2.2.2.2.2.2.2.1, ok1,
      hW2.2.2.2.2.2.2.2.2.2.2.1, ok2, hW3.2.2.2.2.2.2.2.2.2.2.2.1, ok3,
      hW4.2.2.2.2.2.2.2.2.2.2.2.2.1, ok4, hW5.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ok5, ok6, ok7, ?_⟩
    have hA : (array64 p [BitVec.ofNat 64 w.planeId, BitVec.ofNat 64 w.vStart,
        BitVec.ofNat 64 w.vCount, BitVec.ofNat 64 w.srcSolid, BitVec.ofNat 64 w.faceId,
        BitVec.ofNat 64 flp, 0#64, 0#64] ⋆ (PbtWorkItemAt wp w ⋆ R))
        (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem m
          i64 p (BitVec.ofNat 64 w.planeId)) i64 (p + 8#64) (BitVec.ofNat 64 w.vStart))
          i64 (p + 16#64) (BitVec.ofNat 64 w.vCount)) i64 (p + 24#64) (BitVec.ofNat 64 w.srcSolid))
          i64 (p + 32#64) (BitVec.ofNat 64 w.faceId)) i64 (p + 40#64) (BitVec.ofNat 64 flp))
          i64 (p + 48#64) 0#64) i64 (p + 56#64) 0#64) := by
      rw [array64_eight_eq_pbt]; exact fperm% hm8
    obtain ⟨mA, mB, hu', hdj', hA', hB'⟩ := sep_iff.mp hA
    have hP : (PbtPolyAt p ⟨w.planeId, w.vStart, w.vCount, w.srcSolid, w.faceId, flp, 0, 0⟩ ⋆
        (PbtWorkItemAt wp w ⋆ R)) _ :=
      sep_iff.mpr ⟨mA, mB, hu', hdj',
        ⟨hW0.1, hW0.2.1, hW0.2.2.1, hW0.2.2.2.1, hW0.2.2.2.2.1, hFlp,
         by dsimp; decide, by dsimp; decide, hA'⟩, hB'⟩
    exact fperm% hP

public theorem pbtWorkSlot_copy_poly {wp pp : BitVec 64} {poly : PbtPolyModel} {ni stg : Nat}
    (hNi : ni < 2 ^ 64) (hStg : stg < 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (PbtWorkSlot wp ⋆ PbtPolyAt pp poly ⋆ R) m) :
    let w : PbtWorkItemModel :=
      ⟨poly.planeId, poly.vStart, poly.vCount, poly.srcSolid, poly.faceId, poly.flipped, ni, stg⟩
    let m1 := storeMem m i64 wp (BitVec.ofNat 64 w.planeId)
    let m2 := storeMem m1 i64 (wp + 8#64) (BitVec.ofNat 64 w.vStart)
    let m3 := storeMem m2 i64 (wp + 16#64) (BitVec.ofNat 64 w.vCount)
    let m4 := storeMem m3 i64 (wp + 24#64) (BitVec.ofNat 64 w.srcSolid)
    let m5 := storeMem m4 i64 (wp + 32#64) (BitVec.ofNat 64 w.faceId)
    let m6 := storeMem m5 i64 (wp + 40#64) (BitVec.ofNat 64 w.flipped)
    let m7 := storeMem m6 i64 (wp + 48#64) (BitVec.ofNat 64 ni)
    let m8 := storeMem m7 i64 (wp + 56#64) (BitVec.ofNat 64 stg)
    loadVal m i64 pp = some (BitVec.ofNat 64 poly.planeId) ∧ storeOk m i64 wp ∧
    loadVal m1 i64 (pp + 8#64) = some (BitVec.ofNat 64 poly.vStart) ∧ storeOk m1 i64 (wp + 8#64) ∧
    loadVal m2 i64 (pp + 16#64) = some (BitVec.ofNat 64 poly.vCount) ∧ storeOk m2 i64 (wp + 16#64) ∧
    loadVal m3 i64 (pp + 24#64) = some (BitVec.ofNat 64 poly.srcSolid) ∧
      storeOk m3 i64 (wp + 24#64) ∧
    loadVal m4 i64 (pp + 32#64) = some (BitVec.ofNat 64 poly.faceId) ∧ storeOk m4 i64 (wp + 32#64) ∧
    loadVal m5 i64 (pp + 40#64) = some (BitVec.ofNat 64 poly.flipped) ∧
      storeOk m5 i64 (wp + 40#64) ∧
    storeOk m6 i64 (wp + 48#64) ∧ storeOk m7 i64 (wp + 56#64) ∧
    (PbtWorkItemAt wp w ⋆ PbtPolyAt pp poly ⋆ R) m8 := by
  have hP0 := pbtPolyAt_to_ro (fperm% hm : (PbtPolyAt pp poly ⋆ _) m)
  obtain ⟨ma, mb, hu, hdj, ⟨ws, hws, harr⟩, hmb⟩ := sep_iff.mp
    (fperm% hm : (PbtWorkSlot wp ⋆ (PbtPolyAt pp poly ⋆ R)) m)
  match ws, hws, harr with
  | [w0, w1, w2, w3, w4, w5, w6, w7], _, harr =>
    rw [array64_eight_eq_pbt] at harr
    have hs0 : ((cell64 wp w0 ⋆ cell64 (wp + 8#64) w1 ⋆ cell64 (wp + 16#64) w2 ⋆
        cell64 (wp + 24#64) w3 ⋆ cell64 (wp + 32#64) w4 ⋆ cell64 (wp + 40#64) w5 ⋆
        cell64 (wp + 48#64) w6 ⋆ cell64 (wp + 56#64) w7) ⋆ (PbtPolyAt pp poly ⋆ R)) m :=
      sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩
    obtain ⟨ok0, hm1⟩ :=
      store_cell64 (BitVec.ofNat 64 poly.planeId) (fperm% hs0 : (cell64 wp w0 ⋆ _) m)
    have hP1 := pbtPolyAt_to_ro (fperm% hm1 : (PbtPolyAt pp poly ⋆ _) _)
    obtain ⟨ok1, hm2⟩ :=
      store_cell64 (BitVec.ofNat 64 poly.vStart) (fperm% hm1 : (cell64 (wp + 8#64) w1 ⋆ _) _)
    have hP2 := pbtPolyAt_to_ro (fperm% hm2 : (PbtPolyAt pp poly ⋆ _) _)
    obtain ⟨ok2, hm3⟩ :=
      store_cell64 (BitVec.ofNat 64 poly.vCount) (fperm% hm2 : (cell64 (wp + 16#64) w2 ⋆ _) _)
    have hP3 := pbtPolyAt_to_ro (fperm% hm3 : (PbtPolyAt pp poly ⋆ _) _)
    obtain ⟨ok3, hm4⟩ :=
      store_cell64 (BitVec.ofNat 64 poly.srcSolid) (fperm% hm3 : (cell64 (wp + 24#64) w3 ⋆ _) _)
    have hP4 := pbtPolyAt_to_ro (fperm% hm4 : (PbtPolyAt pp poly ⋆ _) _)
    obtain ⟨ok4, hm5⟩ :=
      store_cell64 (BitVec.ofNat 64 poly.faceId) (fperm% hm4 : (cell64 (wp + 32#64) w4 ⋆ _) _)
    have hP5 := pbtPolyAt_to_ro (fperm% hm5 : (PbtPolyAt pp poly ⋆ _) _)
    obtain ⟨ok5, hm6⟩ :=
      store_cell64 (BitVec.ofNat 64 poly.flipped) (fperm% hm5 : (cell64 (wp + 40#64) w5 ⋆ _) _)
    obtain ⟨ok6, hm7⟩ :=
      store_cell64 (BitVec.ofNat 64 ni) (fperm% hm6 : (cell64 (wp + 48#64) w6 ⋆ _) _)
    obtain ⟨ok7, hm8⟩ :=
      store_cell64 (BitVec.ofNat 64 stg) (fperm% hm7 : (cell64 (wp + 56#64) w7 ⋆ _) _)
    refine ⟨hP0.2.2.2.2.2.2.2.2.1, ok0, hP1.2.2.2.2.2.2.2.2.2.1, ok1,
      hP2.2.2.2.2.2.2.2.2.2.2.1, ok2, hP3.2.2.2.2.2.2.2.2.2.2.2.1, ok3,
      hP4.2.2.2.2.2.2.2.2.2.2.2.2.1, ok4, hP5.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ok5, ok6, ok7, ?_⟩
    have hA : (array64 wp [BitVec.ofNat 64 poly.planeId, BitVec.ofNat 64 poly.vStart,
        BitVec.ofNat 64 poly.vCount, BitVec.ofNat 64 poly.srcSolid, BitVec.ofNat 64 poly.faceId,
        BitVec.ofNat 64 poly.flipped, BitVec.ofNat 64 ni, BitVec.ofNat 64 stg] ⋆
        (PbtPolyAt pp poly ⋆ R))
        (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem m
          i64 wp (BitVec.ofNat 64 poly.planeId)) i64 (wp + 8#64) (BitVec.ofNat 64 poly.vStart))
          i64 (wp + 16#64) (BitVec.ofNat 64 poly.vCount)) i64 (wp +
            24#64) (BitVec.ofNat 64 poly.srcSolid))
          i64 (wp + 32#64) (BitVec.ofNat 64 poly.faceId)) i64 (wp +
            40#64) (BitVec.ofNat 64 poly.flipped))
          i64 (wp + 48#64) (BitVec.ofNat 64 ni)) i64 (wp + 56#64) (BitVec.ofNat 64 stg)) := by
      rw [array64_eight_eq_pbt]; exact fperm% hm8
    obtain ⟨mA, mB, hu', hdj', hA', hB'⟩ := sep_iff.mp hA
    have hW : (PbtWorkItemAt wp ⟨poly.planeId, poly.vStart, poly.vCount, poly.srcSolid, poly.faceId,
        poly.flipped, ni, stg⟩ ⋆ (PbtPolyAt pp poly ⋆ R)) _ :=
      sep_iff.mpr ⟨mA, mB, hu', hdj',
        ⟨hP0.1, hP0.2.1, hP0.2.2.1, hP0.2.2.2.1, hP0.2.2.2.2.1, hP0.2.2.2.2.2.1, hNi, hStg, hA'⟩,
          hB'⟩
    exact fperm% hW

public theorem brep_pbt_filter_leaf_step_wp (Γ : Env) :
    ∀ xs m Q X, brepPbtFilterLeafStepSpec xs m Q X →
      Func.wp Γ brep_pbt_filter_leaf_step.body xs m Q X := by
  dsimp [brep_pbt_filter_leaf_step]
  rintro ⟨ndPtr, workPtr, spBv, opBv, outBufPtr, ⟨⟩⟩ m Q X
    ⟨nd, top, dstPtr, outCap, outPad, cur, R, hIsL, hSolLe, hOpLe, hSpLt, hSrcLe, hFlpLe,
     hStgLe, hCurLe, hCapLe, hm0, hRoR, hQ⟩
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
    (fperm% hm0 : ((PbtWorkItemAt _ top ⋆ PbtPolyBufAt outBufPtr dstPtr outCap cur.length outPad ⋆
      PbtPolyArrayAt dstPtr cur ⋆ PbtPolySlots _ _) ⋆ R) m)
  have hmEq0 : (PbtWorkItemAt (workPtr + BitVec.ofNat 64 (64 * spBv.toNat)) top ⋆
      PbtPolyBufAt outBufPtr dstPtr outCap cur.length outPad ⋆ PbtPolyArrayAt dstPtr cur ⋆
      PbtPolySlots (dstPtr + BitVec.ofNat 64 (64 * cur.length)) (outCap - cur.length) ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  have hNdRo := pbtBspNodeRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) (hRoR mR hRm)
  have hWLd := pbtWorkItemAt_loads (fperm% hmEq0 : (PbtWorkItemAt _ top ⋆ _) m)
  have hBLd := pbtPolyBufAt_loads (fperm% hmEq0 : (PbtPolyBufAt outBufPtr _ _ _ _ ⋆ _) m)
  have hSpMul : workPtr + spBv * (64 : BitVec 64) = workPtr + BitVec.ofNat 64 (64 * spBv.toNat) :=
    bv64_mul64_pbt workPtr spBv
  have hSol64 := bv64_ofNat_toNat_pbt hNdRo.2.1
  have hCur64 :=
    bv64_ofNat_toNat_pbt (show cur.length < 2 ^ 64 by simp [pbtMaxCount] at hCapLe; omega)
  have hCap64 := bv64_ofNat_toNat_pbt (show outCap < 2 ^ 64 by simp [pbtMaxCount] at hCapLe; omega)
  have hW0 := hWLd.2.2.2.2.2.2.2.2.1; have hW1 := hWLd.2.2.2.2.2.2.2.2.2.1
  have hW2 := hWLd.2.2.2.2.2.2.2.2.2.2.1; have hW3 := hWLd.2.2.2.2.2.2.2.2.2.2.2.1
  have hW4 := hWLd.2.2.2.2.2.2.2.2.2.2.2.2.1; have hW5 := hWLd.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hW7 := hWLd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [← hSpMul] at hW0 hW1 hW2 hW3 hW4 hW5 hW7
  have hSpNeCap : spBv ≠ BitVec.ofNat 64 (pbtMaxCount + 1) := fun h => by
    have := congrArg BitVec.toNat h
    rw [bv64_ofNat_toNat_pbt (by simp [pbtMaxCount])] at this; omega
  have hSp1NeCap : spBv + 1#64 ≠ BitVec.ofNat 64 (pbtMaxCount + 1) := fun h => by
    have h1 := bv64_add1_toNat_pbt (x := spBv) (by simp [pbtMaxCount] at hSpLt ⊢; omega)
    have h2 := congrArg BitVec.toNat h
    rw [h1, bv64_ofNat_toNat_pbt (by simp [pbtMaxCount])] at h2; omega
  have hAppend : ∀ (flpOut : Nat) (hFlpO : flpOut < 2 ^ 64) (hCurLt : cur.length < outCap),
      let emP : PbtPolyModel := { pbtWorkToPoly top with flipped := flpOut }
      let dstSlot := dstPtr + BitVec.ofNat 64 (64 * cur.length)
      let wp := workPtr + BitVec.ofNat 64 (64 * spBv.toNat)
      let m1 := storeMem m i64 dstSlot (BitVec.ofNat 64 emP.planeId)
      let m2 := storeMem m1 i64 (dstSlot + 8#64) (BitVec.ofNat 64 emP.vStart)
      let m3 := storeMem m2 i64 (dstSlot + 16#64) (BitVec.ofNat 64 emP.vCount)
      let m4 := storeMem m3 i64 (dstSlot + 24#64) (BitVec.ofNat 64 emP.srcSolid)
      let m5 := storeMem m4 i64 (dstSlot + 32#64) (BitVec.ofNat 64 emP.faceId)
      let m6 := storeMem m5 i64 (dstSlot + 40#64) (BitVec.ofNat 64 emP.flipped)
      let m7 := storeMem m6 i64 (dstSlot + 48#64) 0#64
      let m8 := storeMem m7 i64 (dstSlot + 56#64) 0#64
      loadVal m i64 wp = some (BitVec.ofNat 64 top.planeId) ∧ storeOk m i64 dstSlot ∧
      loadVal m1 i64 (wp + 8#64) = some (BitVec.ofNat 64 top.vStart) ∧
        storeOk m1 i64 (dstSlot + 8#64) ∧
      loadVal m2 i64 (wp + 16#64) = some (BitVec.ofNat 64 top.vCount) ∧
        storeOk m2 i64 (dstSlot + 16#64) ∧
      storeOk m3 i64 (dstSlot + 24#64) ∧
      loadVal m4 i64 (wp + 32#64) = some (BitVec.ofNat 64 top.faceId) ∧
        storeOk m4 i64 (dstSlot + 32#64) ∧
      loadVal m5 i64 (wp + 40#64) = some (BitVec.ofNat 64 top.flipped) ∧
        storeOk m5 i64 (dstSlot + 40#64) ∧
      storeOk m6 i64 (dstSlot + 48#64) ∧ storeOk m7 i64 (dstSlot + 56#64) ∧
      storeOk m8 i64 (outBufPtr + 16#64) ∧
      (PbtWorkSlot wp ⋆ PbtPolyBufAt outBufPtr dstPtr outCap (cur.length + 1) outPad ⋆
       PbtPolyArrayAt dstPtr (cur ++ [emP]) ⋆
       PbtPolySlots (dstPtr + BitVec.ofNat 64 (64 * (cur.length + 1))) (outCap - (cur.length + 1)) ⋆
       R) (storeMem m8 i64 (outBufPtr + 16#64) (BitVec.ofNat 64 (cur.length + 1))) := by
    intro flpOut hFlpO hCurLt
    have hSp : outCap - cur.length = (outCap - (cur.length + 1)) + 1 := by omega
    have hmSp := hmEq0; rw [hSp] at hmSp; simp only [PbtPolySlots] at hmSp
    have hNxt : dstPtr + BitVec.ofNat 64 (64 * cur.length) + 64#64 =
        dstPtr + BitVec.ofNat 64 (64 * (cur.length + 1)) := by
      have := bv64_mul_const_add dstPtr 64 cur.length
      rwa [show BitVec.ofNat 64 64 = 64#64 from rfl] at this
    rw [hNxt] at hmSp
    obtain ⟨l0, o0, l1, o1, l2, o2, _, o3, l4, o4, l5, o5, o6, o7, hm1⟩ :=
      pbtPolySlot_copy_work hFlpO (fperm% hmSp : (PbtPolySlot _ ⋆ PbtWorkItemAt _ top ⋆ _) m)
    obtain ⟨okC, hm2⟩ := pbtPolyBufAt_set_count (cnt' := cur.length + 1)
      (by simp [pbtMaxCount] at hCapLe; omega) (fperm% hm1 : (PbtPolyBufAt outBufPtr _ _ _ _ ⋆ _) _)
    refine ⟨l0, o0, l1, o1, l2, o2, o3, l4, o4, l5, o5, o6, o7, okC, ?_⟩
    have hmS := pbtWorkItemAt_to_slot_sep (fperm% hm2 : (PbtWorkItemAt _ top ⋆ _) _)
    have hRes : (PbtWorkSlot (workPtr + BitVec.ofNat 64 (64 * spBv.toNat)) ⋆
        PbtPolyBufAt outBufPtr dstPtr outCap (cur.length + 1) outPad ⋆
        PbtPolyArrayAt dstPtr (cur ++ [{ pbtWorkToPoly top with flipped := flpOut }]) ⋆
        PbtPolySlots (dstPtr + BitVec.ofNat 64 (64 * (cur.length + 1))) (outCap - (cur.length +
          1)) ⋆
        Eq mR) (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem
          (storeMem m
          i64 (dstPtr + BitVec.ofNat 64 (64 *
            cur.length)) (BitVec.ofNat 64 (pbtWorkToPoly top).planeId))
          i64 (dstPtr + BitVec.ofNat 64 (64 * cur.length) +
            8#64) (BitVec.ofNat 64 (pbtWorkToPoly top).vStart))
          i64 (dstPtr + BitVec.ofNat 64 (64 * cur.length) +
            16#64) (BitVec.ofNat 64 (pbtWorkToPoly top).vCount))
          i64 (dstPtr + BitVec.ofNat 64 (64 * cur.length) +
            24#64) (BitVec.ofNat 64 (pbtWorkToPoly top).srcSolid))
          i64 (dstPtr + BitVec.ofNat 64 (64 * cur.length) +
            32#64) (BitVec.ofNat 64 (pbtWorkToPoly top).faceId))
          i64 (dstPtr + BitVec.ofNat 64 (64 * cur.length) + 40#64) (BitVec.ofNat 64 flpOut))
          i64 (dstPtr + BitVec.ofNat 64 (64 * cur.length) + 48#64) 0#64)
          i64 (dstPtr + BitVec.ofNat 64 (64 * cur.length) + 56#64) 0#64)
          i64 (outBufPtr + 16#64) (BitVec.ofNat 64 (cur.length + 1))) := by
      rw [pbtPolyArrayAt_snoc]; exact fperm% hmS
    exact sep_eq_to_pred_pbt hRm (fperm% hRes)
  have hRetCap : Q (BitVec.ofNat 64 (pbtMaxCount + 1), ()) m :=
    hQ (BitVec.ofNat 64 (pbtMaxCount + 1)) m
      (fun _ => sep_eq_to_pred_pbt hRm (fperm% (pbtWorkItemAt_to_slot_sep (fperm% hmEq0 :
        (PbtWorkItemAt _ top ⋆ _) m))))
      (fun h => absurd rfl h)
  unfold Func.wp brep_pbt_filter_leaf_step_body; fsimp [pbtWpU]
  refine ⟨_, hNdRo.2.2.2.2.2.2.2.2.2.1, _, hW3, _, hW7, ?_⟩; constructor
  · intro hSrc0Bv
    have hSrc0 : top.srcSolid = 0 := bv64_eq0_nat hWLd.2.2.2.1 hSrc0Bv
    let keepB : Bool := if opBv.toNat = 1 then nd.solid == 1 else nd.solid == 0
    apply wp_join_group (ts := [i64])
      (P := fun (kv, ()) ml => m = ml ∧ kv = if keepB then 1#64 else 0#64)
    · rintro _ ⟨kv, ⟨⟩⟩ ml ⟨rfl, rfl⟩
      apply wp_join_group (ts := [])
        (P := fun () ml2 =>
          cur.length + (if keepB then [pbtWorkToPoly top] else []).length ≤ outCap ∧
          (PbtWorkSlot (workPtr + BitVec.ofNat 64 (64 * spBv.toNat)) ⋆
           PbtPolyBufAt outBufPtr dstPtr outCap
             (cur.length + (if keepB then [pbtWorkToPoly top] else []).length) outPad ⋆
           PbtPolyArrayAt dstPtr (cur ++ if keepB then [pbtWorkToPoly top] else []) ⋆
           PbtPolySlots (dstPtr + BitVec.ofNat 64 (64 * (cur.length +
             (if keepB then [pbtWorkToPoly top] else []).length)))
             (outCap - (cur.length + (if keepB then [pbtWorkToPoly top] else []).length)) ⋆ R) ml2)
      · rintro _ ⟨⟩ ml2 ⟨hL, hm2⟩
        fsimp [pbtWpU]
        exact hQ spBv ml2 (fun h => absurd h hSpNeCap) (fun _ => by
          dsimp only; simp only [hSrc0, ↓reduceIte]; exact ⟨trivial, hL, hm2⟩)
      · intro J0 hJ0; fsimp [pbtWpU]; constructor
        · intro hK1
          have hKT : keepB = true := by cases hk : keepB <;> simp [hk] at hK1 ⊢
          refine ⟨_, hBLd.2.2.2.2.2, _, hBLd.2.2.2.2.1, ?_⟩; constructor
          · intro _; exact hRetCap
          · intro hLtCap
            have hCurLt : cur.length < outCap := by
              have := bv64_ule_f hLtCap; rw [hCur64, hCap64] at this; exact this
            have hCur1 : BitVec.ofNat 64 cur.length + 1#64 = BitVec.ofNat 64 (cur.length + 1) := by
              apply BitVec.eq_of_toNat_eq
              rw [bv64_add1_toNat_pbt (by rw [hCur64]; simp [pbtMaxCount] at hCapLe; omega), hCur64,
                bv64_ofNat_toNat_pbt (by simp [pbtMaxCount] at hCapLe; omega)]
            have hDMul : dstPtr + BitVec.ofNat 64 cur.length * (64 : BitVec 64) =
                dstPtr + BitVec.ofNat 64 (64 * cur.length) := by rw [bv64_mul64_pbt, hCur64]
            have ⟨l0, o0, l1, o1, l2, o2, o3, l4, o4, l5, o5, o6, o7, okC, hm2⟩ :=
              hAppend top.flipped hWLd.2.2.2.2.2.1 hCurLt
            dsimp only [pbtWorkToPoly] at l0 o0 l1 o1 l2 o2 o3 l4 o4 l5 o5 o6 o7 okC hm2
            rw [← hSpMul] at l0 l1 l2 l4 l5
            rw [← hDMul] at o0 l1 o1 l2 o2 o3 l4 o4 l5 o5 o6 o7 okC hm2
            rw [hSrc0] at l4 o4 l5 o5 o6 o7 okC hm2
            rw [← hCur1] at hm2
            refine ⟨_, hBLd.2.2.2.1, _, l0, o0, _, l1, o1, _, l2, o2, o3, _, l4, o4, _, l5, o5,
              o6, o7, okC, ?_⟩
            apply hJ0 () _
            simp only [hKT, ↓reduceIte, List.length_singleton]
            refine ⟨by omega, ?_⟩; dsimp only [pbtWorkToPoly]; rw [hSrc0]; exact hm2
        · intro hK0
          have hKF : keepB = false := by cases hk : keepB <;> simp [hk] at hK0 ⊢
          apply hJ0 () m; simp only [hKF, Bool.false_eq_true, ↓reduceIte, List.length_nil,
            Nat.add_zero, List.append_nil]
          exact ⟨by omega,
            sep_eq_to_pred_pbt hRm (fperm% (pbtWorkItemAt_to_slot_sep (fperm% hmEq0 :
              (PbtWorkItemAt _ top ⋆ _) m)))⟩
    · intro Jk hJk; fsimp [pbtWpU]; constructor
      · intro hOp1
        have hOp1n : opBv.toNat = 1 := by have := congrArg BitVec.toNat hOp1; exact this
        apply wp_join_group (ts := [i64]) (P := fun (v, ()) ml => Jk (v, ()) ml)
        · rintro _ ⟨v, ⟨⟩⟩ ml h; fsimp [pbtWpU]; exact h
        · intro _ hJ1; fsimp [pbtWpU]; constructor
          · intro hS1
            have hS1n : nd.solid = 1 := by have := congrArg BitVec.toNat hS1; rwa [hSol64] at this
            exact hJ1 (1#64, ()) m (hJk (1#64, ()) m ⟨rfl, by dsimp [keepB]; simp [hOp1n, hS1n]⟩)
          · intro hSNe1
            have hSNe1n : nd.solid ≠ 1 := fun h => hSNe1 (by rw [h]; rfl)
            exact hJ1 (0#64, ()) m (hJk (0#64, ()) m ⟨rfl, by dsimp [keepB]; simp [hOp1n, hSNe1n]⟩)
      · intro hOpNe1
        have hOpNe1n : opBv.toNat ≠ 1 := fun h => hOpNe1 (BitVec.eq_of_toNat_eq h)
        apply wp_join_group (ts := [i64]) (P := fun (v, ()) ml => Jk (v, ()) ml)
        · rintro _ ⟨v, ⟨⟩⟩ ml h; fsimp [pbtWpU]; exact h
        · intro _ hJ1; fsimp [pbtWpU]; constructor
          · intro hS0
            have hS0n : nd.solid = 0 := bv64_eq0_nat hNdRo.2.1 hS0
            exact hJ1 (1#64, ()) m (hJk (1#64, ()) m ⟨rfl, by dsimp [keepB]; simp [hOpNe1n, hS0n]⟩)
          · intro hSNe0
            have hSNe0n : nd.solid ≠ 0 := fun h => hSNe0 (by rw [h]; rfl)
            exact hJ1 (0#64, ()) m (hJk (0#64, ()) m ⟨rfl, by dsimp [keepB]; simp [hOpNe1n,
              hSNe0n]⟩)
  · intro hSrcNe0Bv
    have hSrc1 : top.srcSolid = 1 := by have := bv64_ne0_pos hSrcNe0Bv; omega
    let wantN : Nat := if opBv.toNat = 0 then 0 else 1
    apply wp_join_group (ts := [i64])
      (P := fun (wv, ()) ml => m = ml ∧ wv = BitVec.ofNat 64 wantN)
    · rintro _ ⟨wv, ⟨⟩⟩ ml ⟨rfl, rfl⟩
      apply wp_join_group (ts := [])
        (P := fun () ml2 =>
          if nd.solid = wantN then
            top.stage ≠ 0 ∧
            let flp := if opBv.toNat = 2 then 1 - top.flipped else top.flipped
            let em := [{ pbtWorkToPoly top with flipped := flp }]
            cur.length + em.length ≤ outCap ∧
            (PbtWorkSlot (workPtr + BitVec.ofNat 64 (64 * spBv.toNat)) ⋆
             PbtPolyBufAt outBufPtr dstPtr outCap (cur.length + em.length) outPad ⋆
             PbtPolyArrayAt dstPtr (cur ++ em) ⋆
             PbtPolySlots (dstPtr + BitVec.ofNat 64 (64 * (cur.length + em.length)))
               (outCap - (cur.length + em.length)) ⋆ R) ml2
          else
            (PbtWorkSlot (workPtr + BitVec.ofNat 64 (64 * spBv.toNat)) ⋆
             PbtPolyBufAt outBufPtr dstPtr outCap cur.length outPad ⋆
             PbtPolyArrayAt dstPtr cur ⋆
             PbtPolySlots (dstPtr + BitVec.ofNat 64 (64 * cur.length)) (outCap - cur.length) ⋆
               R) ml2)
      · rintro _ ⟨⟩ ml2 hP2
        fsimp [pbtWpU]
        exact hQ spBv ml2 (fun h => absurd h hSpNeCap) (fun _ => by
          dsimp only; simp only [show top.srcSolid ≠ 0 by omega, ↓reduceIte]
          by_cases hW : nd.solid = wantN
          · simp only [hW, ↓reduceIte] at hP2; dsimp only [wantN] at hW; simp only [hW, ↓reduceIte]
            rcases hP2 with ⟨hStgNe0, hLen, hm2⟩
            simp only [hStgNe0, ↓reduceIte]; exact ⟨trivial, hLen, hm2⟩
          · simp only [hW, ↓reduceIte] at hP2; dsimp only [wantN] at hW; simp only [hW, ↓reduceIte]
            exact ⟨trivial, hP2⟩)
      · intro J0 hJ0; fsimp [pbtWpU]; constructor
        · intro hSolEq
          have hEqW : nd.solid = wantN := by
            have h1 := congrArg BitVec.toNat hSolEq
            rw [hSol64, bv64_ofNat_toNat_pbt (by dsimp [wantN]; split <;> decide)] at h1; exact h1
          constructor
          · intro hStg0Bv
            have hStg0 : top.stage = 0 := bv64_eq0_nat hWLd.2.2.2.2.2.2.2.1 hStg0Bv
            obtain ⟨ok0, ok1, hm1⟩ :=
              pbtWorkItemAt_set_stage1 (fperm% hmEq0 : (PbtWorkItemAt _ top ⋆ _) m)
            rw [← hSpMul] at ok0 ok1
            refine ⟨ok0, ok1, ?_⟩
            exact hQ (spBv + 1#64) _ (fun h => absurd h hSp1NeCap) (fun _ => by
              dsimp only; dsimp only [wantN] at hEqW
              simp only [show top.srcSolid ≠ 0 by omega, hEqW, hStg0, ↓reduceIte]
              rw [hSpMul]
              exact ⟨trivial, sep_eq_to_pred_pbt hRm (fperm% hm1)⟩)
          · intro hStgNe0Bv
            have hStgNe0 : top.stage ≠ 0 := fun h => hStgNe0Bv (by rw [h]; rfl)
            refine ⟨_, hBLd.2.2.2.2.2, _, hBLd.2.2.2.2.1, ?_⟩; constructor
            · intro _; exact hRetCap
            · intro hLtCap
              have hCurLt : cur.length < outCap := by
                have := bv64_ule_f hLtCap; rw [hCur64, hCap64] at this; exact this
              refine ⟨_, hBLd.2.2.2.1, ?_⟩
              let flpN : Nat := if opBv.toNat = 2 then 1 - top.flipped else top.flipped
              apply wp_join_group (ts := [i64])
                (P := fun (fv, ()) ml => m = ml ∧ fv = BitVec.ofNat 64 flpN)
              · rintro _ ⟨fv, ⟨⟩⟩ ml ⟨rfl, rfl⟩
                have hCur1 : BitVec.ofNat 64 cur.length + 1#64 = BitVec.ofNat 64 (cur.length + 1) :=
                  by
                  apply BitVec.eq_of_toNat_eq
                  rw [bv64_add1_toNat_pbt (by rw [hCur64]; simp [pbtMaxCount] at hCapLe; omega),
                    hCur64,
                    bv64_ofNat_toNat_pbt (by simp [pbtMaxCount] at hCapLe; omega)]
                have hDMul : dstPtr + BitVec.ofNat 64 cur.length * (64 : BitVec 64) =
                    dstPtr + BitVec.ofNat 64 (64 * cur.length) := by rw [bv64_mul64_pbt, hCur64]
                fsimp [pbtWpU]
                have ⟨l0, o0, l1, o1, l2, o2, o3, l4, o4, _, o5, o6, o7, okC, hm2⟩ :=
                  hAppend flpN (by dsimp [flpN]; split <;> omega) hCurLt
                dsimp only [pbtWorkToPoly] at l0 o0 l1 o1 l2 o2 o3 l4 o4 o5 o6 o7 okC hm2
                rw [← hSpMul] at l0 l1 l2 l4
                rw [← hDMul] at o0 l1 o1 l2 o2 o3 l4 o4 o5 o6 o7 okC hm2
                rw [hSrc1] at l4 o4 o5 o6 o7 okC hm2
                rw [← hCur1] at hm2
                refine ⟨_, l0, o0, _, l1, o1, _, l2, o2, o3, _, l4, o4, o5, o6, o7, okC, ?_⟩
                apply hJ0 () _; simp only [hEqW, ↓reduceIte]
                refine ⟨hStgNe0, by simp; omega, ?_⟩
                simp only [List.length_singleton]; dsimp only [pbtWorkToPoly]; rw [hSrc1]; exact hm2
              · intro Jf hJf; fsimp [pbtWpU]; constructor
                · intro hOp2
                  have hOp2n : opBv.toNat = 2 := by have := congrArg BitVec.toNat hOp2; exact this
                  refine ⟨_, hW5, ?_⟩
                  have hSub : 1#64 - BitVec.ofNat 64 top.flipped = BitVec.ofNat 64 (1 -
                    top.flipped) := by
                    apply BitVec.eq_of_toNat_eq
                    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
                      (by rw [bv64_ofNat_toNat_pbt hWLd.2.2.2.2.2.1]; simp; omega)),
                      bv64_ofNat_toNat_pbt hWLd.2.2.2.2.2.1,
                        bv64_ofNat_toNat_pbt (by omega)]; simp; omega
                  exact hJf _ m ⟨rfl, by dsimp [flpN]; simp [hOp2n, hSub]⟩
                · intro hOpNe2
                  have hOpNe2n : opBv.toNat ≠ 2 := fun h => hOpNe2 (BitVec.eq_of_toNat_eq h)
                  refine ⟨_, hW5, ?_⟩
                  exact hJf _ m ⟨rfl, by dsimp [flpN]; simp [hOpNe2n]⟩
        · intro hSolNe
          have hNeW : nd.solid ≠ wantN := fun h => hSolNe (by rw [h])
          apply hJ0 () m; simp only [hNeW, ↓reduceIte]
          exact sep_eq_to_pred_pbt hRm (fperm% (pbtWorkItemAt_to_slot_sep (fperm% hmEq0 :
            (PbtWorkItemAt _ top ⋆ _) m)))
    · intro Jw hJw; fsimp [pbtWpU]; constructor
      · intro hOp0
        have hOp0n : opBv.toNat = 0 := by have := congrArg BitVec.toNat hOp0; exact this
        exact hJw (0#64, ()) m ⟨rfl, by dsimp [wantN]; simp [hOp0n]⟩
      · intro hOpNe0
        have hOpNe0n : opBv.toNat ≠ 0 := fun h => hOpNe0 (BitVec.eq_of_toNat_eq h)
        exact hJw (1#64, ()) m ⟨rfl, by dsimp [wantN]; simp [hOpNe0n]⟩

#assert_std3 brep_pbt_filter_leaf_step_wp

public theorem brep_pbt_poly_to_work_wp (Γ : Env) :
    ∀ xs m Q X, brepPbtPolyToWorkSpec xs m Q X →
      Func.wp Γ brep_pbt_poly_to_work.body xs m Q X := by
  dsimp [brep_pbt_poly_to_work, Func.wp]
  rintro ⟨dstPtr, srcPtr, nidxBv, stgBv, ⟨⟩⟩ m Q X
    ⟨src, nidx, stg, R, hNi, hStg, rfl, rfl, hm, hQ⟩
  obtain ⟨l0, o0, l1, o1, l2, o2, l3, o3, l4, o4, l5, o5, o6, o7, hm'⟩ :=
    pbtWorkSlot_copy_poly hNi hStg hm
  apply wp_load64_pbt l0; apply wp_store64_pbt o0
  rw [LeanQbe.T.wp_let_add_eq]; dsimp only [Arg.val, lift2]; apply wp_load64_pbt l1
  rw [LeanQbe.T.wp_let_add_eq]; dsimp only [Arg.val, lift2]; apply wp_store64_pbt o1
  rw [LeanQbe.T.wp_let_add_eq]; dsimp only [Arg.val, lift2]; apply wp_load64_pbt l2
  rw [LeanQbe.T.wp_let_add_eq]; dsimp only [Arg.val, lift2]; apply wp_store64_pbt o2
  rw [LeanQbe.T.wp_let_add_eq]; dsimp only [Arg.val, lift2]; apply wp_load64_pbt l3
  rw [LeanQbe.T.wp_let_add_eq]; dsimp only [Arg.val, lift2]; apply wp_store64_pbt o3
  rw [LeanQbe.T.wp_let_add_eq]; dsimp only [Arg.val, lift2]; apply wp_load64_pbt l4
  rw [LeanQbe.T.wp_let_add_eq]; dsimp only [Arg.val, lift2]; apply wp_store64_pbt o4
  rw [LeanQbe.T.wp_let_add_eq]; dsimp only [Arg.val, lift2]; apply wp_load64_pbt l5
  rw [LeanQbe.T.wp_let_add_eq]; dsimp only [Arg.val, lift2]; apply wp_store64_pbt o5
  rw [LeanQbe.T.wp_let_add_eq]; dsimp only [Arg.val, lift2]; apply wp_store64_pbt o6
  rw [LeanQbe.T.wp_let_add_eq]; dsimp only [Arg.val, lift2]; apply wp_store64_pbt o7
  rw [LeanQbe.T.wp_ret]; exact hQ _ hm'

#assert_std3 brep_pbt_poly_to_work_wp


#assert_std3 pbtWorkItemAt_to_slot_sep
#assert_std3 pbtWorkItemAt_loads
#assert_std3 pbtWorkItemAt_set_nodeIdx
#assert_std3 pbtWorkItemAt_set_stage1
#assert_std3 pbtWorkSlot_store
#assert_std3 pbtWorkArrayAt_snoc
#assert_std3 pbtWorkArrayAt_to_slots
#assert_std3 pbtWorkSlots_append
#assert_std3 pbtPolyArrayAt_append
#assert_std3 pbtPolyArrayAt_to_slots
#assert_std3 pbtPolySlots_append
#assert_std3 pbtPolyBufAt_loads
#assert_std3 pbtPolyBufAt_set_count
#assert_std3 pbtBspNodeRoArrayAt_lift
#assert_std3 pbtHomPlaneRoArrayAt_lift
#assert_std3 pbtBspNodeRoAt_lift
#assert_std3 pbtPolySlot_copy_work
#assert_std3 pbtWorkSlot_copy_poly

end LeanQbe.T.Examples.BRep.Proofs
