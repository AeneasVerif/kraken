/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.DagProj
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.RulesSubMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Base
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.DecodeProj
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.WorkCarve
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.StepInv
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.ExtDtWalk
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.StateLens
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Native.Std3Guard
import Init.Omega

/-!
# FrameCalc WP Proofs: Algebraic Datatype Rules (`Cpc.CheckCore.Proofs.Rules.Helpers2`)

Proves `<= std3` (`set_option framecalc.check true`, `0` sorry, `0` warnings,
`0` `maxHeartbeats` overrides) FrameCalc WP soundness for the 6 datatype rule checkers of
`Cpc.CheckCore.Src.Rules`:
`cpc_dt_find_ctor_wp`, `cpc_dt_find_pair_wp`, `cpc_dt_term_ctor_wp`,
`cpc_check_dt_split_wp`, `cpc_check_dt_core_wp`, and `cpc_check_dt_cycle_wp`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32 LeanQbe.T.FC.Ext LeanQbe.T.Native
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.ValidateExt LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC

/-! ## 1. Pure `PROB.DT`, `RawDagCtx`, `BitVec`, & Call/Load Helpers -/

private theorem rawProbFramedMode2_of_rawProbFramed {in0 : List UInt8}
    (hpf : RawProbFramed in0) : RawProbFramedMode 2#64 in0 :=
  ⟨hpf, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

private theorem decodeDtTable_of_dtDeclsWf {p : Prob} (hwf : Wire.DtDeclsWf p) :
    ∃ dts : Array DtDeclWire,
      decodeDtTable? p.dt = some dts ∧ DtDeclsAt p.dt 0 dts.toList p.dt.size := by
  rcases hwf with ⟨_, _, _, _, hdtB⟩
  unfold dtDeclsWfWithTablesB at hdtB
  cases hdec : decodeDtTable? p.dt with
  | none => simp [hdec] at hdtB
  | some dts => exact ⟨dts, rfl, dtDeclsAt_of_decodeDtTable p.dt dts hdec⟩

private theorem prob_dt_setup {in0Ptr : BitVec 64} {in0 : List UInt8} {p : Prob}
    {rom : List UInt8} (hsp : splitIn0 in0 = some (p, rom)) :
    let ph := probHdrAt in0
    let dtWordOff := p.header.layout.dtOff / 4
    p.header = ph.toWire ∧ 64 ≤ in0.length ∧ p.dt.size = ph.n_dt.toNat ∧
    p.header.layout.dtOff = 4 * dtWordOff ∧
    in0Ptr + BitVec.ofNat 64 ph.toWire.layout.dtOff = in0Ptr + BitVec.ofNat 64 (4 * dtWordOff) ∧
    4 * (dtWordOff + p.dt.size) ≤ in0.length ∧
    ∀ i (hi : i < p.dt.size),
      BitVec.ofNat 32 (u32AtBytes in0 (dtWordOff + i)) = (p.dt[i]'hi).toBitVec := by
  dsimp only
  rcases probHeader_of_splitIn0 hsp with ⟨hpHdr, h64⟩
  rcases eq_append_of_splitIn0 hsp with ⟨hpWf, _, _⟩
  rcases prob_dt_eq_u32AtBytes hsp with ⟨hmod4, hbnd, hget⟩
  have hdtSz : p.dt.size = (probHdrAt in0).n_dt.toNat := by
    unfold Prob.WellFramed Prob.wellFramedB at hpWf
    simp only [Bool.and_eq_true, beq_iff_eq] at hpWf
    have h1 := hpWf.1.1.2; rw [hpHdr] at h1; exact h1
  refine ⟨hpHdr, h64, hdtSz, by omega, ?_, by omega, fun i hi => ?_⟩
  · rw [← hpHdr]; congr 1; congr 1; omega
  · rw [hget i hi]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, UInt32.toNat_toBitVec, UInt32.toNat_ofNat']

private theorem rawDagCtx_node_lookup {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    {nid : Nat} (hnid : nid < p.nodes.size + c.nodesX.size) :
    nid < rawNodeBound true in0 cert ∧ nid < (⟨p, c⟩ : DagView).nNodes ∧
    ∃ nr : NodeRec, (⟨p, c⟩ : DagView).nodeRec? nid = some nr := by
  rcases rawDagCtx_inv hctx with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _, _, _, _, _, hnC, _⟩
  refine ⟨by
      unfold rawNodeBound; simp only [↓reduceIte, ← hpHdr, ← hcHdr, ← hnP, ← hnC]; exact hnid,
    hnid, ?_⟩
  unfold DagView.nodeRec?
  by_cases hlt : nid < p.nodes.size
  · exact ⟨p.nodes[nid], by simp [hlt]⟩
  · have hltX : nid - p.nodes.size < c.nodesX.size := by omega
    exact ⟨c.nodesX[nid - p.nodes.size], by simp [hlt, hltX]⟩

private theorem poolForNode_u32_props {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    {nid idx : Nat} (hidx : idx < ((⟨p, c⟩ : DagView).poolForNode nid).size) :
    let isC := decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid)
    let pbase := rawLocalPoolBase isC in0Ptr certPtr in0 cert
    let base := if isC then certPtr else in0Ptr
    let bs := if isC then cert else in0
    let poolOff := if isC then c.header.layout.poolXOff else p.header.layout.poolOff
    pbase = base + BitVec.ofNat 64 (4 * (poolOff / 4)) ∧
    base.toNat + bs.length < 2 ^ 64 ∧ 4 * (poolOff / 4 + idx) + 4 ≤ bs.length ∧
    BitVec.ofNat 32 (u32AtBytes bs (poolOff / 4 + idx)) =
      (((⟨p, c⟩ : DagView).poolForNode nid)[idx]'hidx).toBitVec := by
  dsimp only
  rcases rawDagCtx_inv hctx with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _⟩
  rcases hctx with ⟨hdag, hsp, hdc, _, _, _⟩
  have hcertB := hdag.2.2; simp only [↓reduceIte] at hcertB
  have hnnEq : (probHdrAt in0).toWire.nNodes.toNat = p.nodes.size := by rw [hnP, hpHdr]
  by_cases hlt : nid < p.nodes.size
  · have hdec : decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid) = false :=
      decide_eq_false (by omega)
    have hidxP : idx < p.pool.size := by simpa [DagView.poolForNode, hlt] using hidx
    rcases prob_pool_eq_u32AtBytes hsp hidxP with ⟨_, hbnd, helem⟩
    rw [rawLocalPoolBase, hdec]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [← hpHdr]
    refine ⟨by congr 1; congr 1; omega, hdag.2.1, by omega, ?_⟩
    have hgetEq : ((⟨p, c⟩ : DagView).poolForNode nid)[idx]'hidx = p.pool[idx]'hidxP := by
      simp [DagView.poolForNode, hlt]
    rw [hgetEq, helem]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, UInt32.toNat_toBitVec, UInt32.toNat_ofNat']
  · have hdec : decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid) = true :=
      decide_eq_true (by omega)
    have hidxC : idx < c.poolX.size := by simpa [DagView.poolForNode, hlt] using hidx
    rcases cert_poolX_eq_u32AtBytes hdc hidxC with ⟨_, hbnd, helem⟩
    rw [rawLocalPoolBase, hdec]; simp only [↓reduceIte]; rw [← hcHdr]
    refine ⟨by congr 1; congr 1; omega, hcertB.2.1, by omega, ?_⟩
    have hgetEq : ((⟨p, c⟩ : DagView).poolForNode nid)[idx]'hidx = c.poolX[idx]'hidxC := by
      simp [DagView.poolForNode, hlt]
    rw [hgetEq, helem]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, UInt32.toNat_toBitVec, UInt32.toNat_ofNat']

private theorem raw_op_ar_decode {raw : CpcNodeRec} {nr : NodeRec}
    (hop : (raw.op_ar &&& 0xFFFF#32) = BitVec.ofNat 32 nr.op.toNat)
    (har : (raw.op_ar >>> 16) = BitVec.ofNat 32 nr.ar.toUInt16.toNat) :
    (∀ (opC : UInt16) (arC : ArityCode),
      raw.op_ar = BitVec.ofNat 32 (opC.toNat + arC.toUInt16.toNat * 65536) ↔
        (nr.ar = arC ∧ nr.op = opC)) ∧
    (((raw.op_ar &&& 0xFFFF#32) = 0x0000#32 ↔ nr.op = NodeOp.symRef.toUInt16) ∧
     ((raw.op_ar &&& 0xFFFF#32) = 0x0001#32 ↔ nr.op = NodeOp.symApp.toUInt16) ∧
     ((raw.op_ar &&& 0xFFFF#32) = 0x000A#32 ↔ nr.op = NodeOp.or.toUInt16)) ∧
    (((raw.op_ar >>> 16) = 2#32 ↔ nr.ar = .inline2) ∧
     ((raw.op_ar >>> 16) = 3#32 ↔ nr.ar = .pooled) ∧
     ((raw.op_ar >>> 16) = 5#32 ↔ nr.ar = .symRef) ∧
     ((raw.op_ar >>> 16) = 6#32 ↔ nr.ar = .symApp)) := by
  have hopLt0 : nr.op.toNat < 65536 := nr.op.toBitVec.isLt
  have harLt0 : nr.ar.toUInt16.toNat < 65536 := nr.ar.toUInt16.toBitVec.isLt
  have hloNat : raw.op_ar.toNat % 65536 = nr.op.toNat := by
    have h1 := congrArg BitVec.toNat hop
    rw [BitVec.toNat_and, show (0xFFFF#32 : BitVec 32).toNat = 2 ^ 16 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat] at h1
    change raw.op_ar.toNat % 65536 = nr.op.toNat % 4294967296 at h1; omega
  have hhiNat : raw.op_ar.toNat / 65536 = nr.ar.toUInt16.toNat := by
    have h1 := congrArg BitVec.toNat har
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat] at h1
    change raw.op_ar.toNat / 65536 = nr.ar.toUInt16.toNat % 4294967296 at h1; omega
  have harInj : ∀ a b : ArityCode, a.toUInt16.toNat = b.toUInt16.toNat → a = b := by
    intro a b h; cases a <;> cases b <;> first | rfl | cases h
  have hopIff : ∀ c : UInt16,
      (raw.op_ar &&& 0xFFFF#32) = BitVec.ofNat 32 c.toNat ↔ nr.op = c := fun c => by
    have hcLt : c.toNat < 65536 := c.toBitVec.isLt
    rw [hop]; refine ⟨fun h => ?_, fun h => by rw [h]⟩
    have htn := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at htn
    exact UInt16.toNat_inj.mp htn
  have harIff : ∀ a : ArityCode,
      (raw.op_ar >>> 16) = BitVec.ofNat 32 a.toUInt16.toNat ↔ nr.ar = a := fun a => by
    have haLt : a.toUInt16.toNat < 65536 := a.toUInt16.toBitVec.isLt
    rw [har]; refine ⟨fun h => ?_, fun h => by rw [h]⟩
    have htn := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at htn
    exact harInj _ _ htn
  refine ⟨fun opC arC => ?_,
    ⟨hopIff NodeOp.symRef.toUInt16, hopIff NodeOp.symApp.toUInt16, hopIff NodeOp.or.toUInt16⟩,
    ⟨harIff .inline2, harIff .pooled, harIff .symRef, harIff .symApp⟩⟩
  have hopCLt : opC.toNat < 65536 := opC.toBitVec.isLt
  have harCLt : arC.toUInt16.toNat < 65536 := arC.toUInt16.toBitVec.isLt
  have hrawLt := raw.op_ar.isLt
  refine ⟨fun hEq => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · have htn := congrArg BitVec.toNat hEq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at htn
    exact ⟨harInj _ _ (by omega), UInt16.toNat_inj.mp (by omega)⟩
  · subst h1 h2; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

private theorem bv32_succ_toNat {x : BitVec 32} (h : x.toNat + 1 < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

private theorem bv32_succ_val_toNat {x : BitVec 32} (h : x.toNat + 1 < 2 ^ 32) :
    (x + (1 : Val i32)).toNat = x.toNat + 1 := bv32_succ_toNat h

private theorem bv64_sw_add_toNat (a b : BitVec 32) :
    (BitVec.setWidth 64 a + BitVec.setWidth 64 b).toNat = a.toNat + b.toNat := by
  have ha := a.isLt; have hb := b.isLt
  rw [bv64_add_toNat (by rw [bv32_setWidth64_toNat, bv32_setWidth64_toNat]; omega),
    bv32_setWidth64_toNat, bv32_setWidth64_toNat]

private theorem bv64_sw_add1_toNat (a : BitVec 32) :
    (BitVec.setWidth 64 a + (1 : Val i64)).toNat = a.toNat + 1 := by
  have ha := a.isLt
  rw [bv64_add1_val_toNat (by rw [bv32_setWidth64_toNat]; omega), bv32_setWidth64_toNat]

private theorem bv64_sw_add1_add_toNat (a b : BitVec 32) :
    ((BitVec.setWidth 64 a + (1 : Val i64)) + BitVec.setWidth 64 b).toNat =
      a.toNat + 1 + b.toNat := by
  have ha := a.isLt; have hb := b.isLt
  rw [bv64_add_toNat (by rw [bv64_sw_add1_toNat, bv32_setWidth64_toNat]; omega),
    bv64_sw_add1_toNat, bv32_setWidth64_toNat]

private theorem pack_u32_pair_props (c0 c1 : BitVec 32) :
    let pq : BitVec 64 := BitVec.setWidth 64 c0 ||| (BitVec.setWidth 64 c1 <<< (32 : Nat))
    BitVec.setWidth 32 pq = c0 ∧ BitVec.setWidth 32 (pq >>> (32 : BitVec 64)) = c1 ∧
    (c0 ≠ 0xFFFFFFFF#32 → pq ≠ 0xFFFFFFFFFFFFFFFF#64) := by
  dsimp only
  have hlo : BitVec.setWidth 32
      (BitVec.setWidth 64 c0 ||| (BitVec.setWidth 64 c1 <<< (32 : Nat))) = c0 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have hshr : ∀ x : BitVec 64, x >>> (32 : BitVec 64) = x >>> (32 : Nat) := fun x => by
    change x >>> 32#64 = x >>> (32 : Nat); rw [BitVec.ushiftRight_eq']; rfl
  rw [hshr]
  have hhi : BitVec.setWidth 32
      ((BitVec.setWidth 64 c0 ||| (BitVec.setWidth 64 c1 <<< (32 : Nat))) >>> (32 : Nat)) =
      c1 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi64 : 32 + i < 64 := by omega
    simp [hi, hi64]
  refine ⟨hlo, hhi, fun hc0 hpq => hc0 ?_⟩; rw [← hlo, hpq]; rfl

private theorem rawDtCtorFound_sel_props {in0Ptr : BitVec 64} {in0 : List UInt8}
    {p : Prob} {rom : List UInt8} {sortId csym : UInt32} {selPos1 : BitVec 64} {cw : DtCtorWire}
    (hsp : splitIn0 in0 = some (p, rom)) (hge1 : 1 ≤ selPos1.toNat)
    (hfound : RawDtCtorFound p sortId csym (selPos1.toNat - 1) cw) :
    let selOff := selPos1.toNat - 1
    2 ≤ selOff ∧ selOff + cw.selSyms.size ≤ p.dt.size ∧
    p.dt.size < 2 ^ 32 ∧ cw.selSyms.size < 2 ^ 32 - 1 ∧
    (selPos1 - (1 : Val i64)).toNat = selOff ∧
    ((selPos1 - (1 : Val i64)) - (1 : Val i64)).toNat = selOff - 1 ∧
    selOff - 1 < p.dt.size ∧
    (p.dt[selOff - 1]'(by
      rcases hfound with ⟨_, _, _, _, _, _, _, h1, h2, _⟩; omega)).toBitVec.toNat =
      cw.selSyms.size ∧
    (∀ j (hj : j < cw.selSyms.size),
      ((selPos1 - (1 : Val i64)) + BitVec.setWidth 64 (BitVec.ofNat 32 j)).toNat = selOff + j ∧
      (p.dt[selOff + j]'(by
        rcases hfound with ⟨_, _, _, _, _, _, _, _, h2, _⟩; omega)) = (cw.selSyms[j]'hj)) := by
  dsimp only
  rcases prob_dt_setup (in0Ptr := in0Ptr) hsp with ⟨_, _, hdtSz, _, _, _, _⟩
  have hnDt32 : p.dt.size < 2 ^ 32 := by rw [hdtSz]; exact (probHdrAt in0).n_dt.isLt
  rcases hfound with ⟨_, _, _, _, _, _, _, hge2, hfit, hnsAt, hselsAt⟩
  have hsub1 : (selPos1 - (1 : Val i64)).toNat = selPos1.toNat - 1 := by
    change (selPos1 - 1#64).toNat = selPos1.toNat - 1
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; exact hge1))]; rfl
  have hsub2 : ((selPos1 - (1 : Val i64)) - (1 : Val i64)).toNat = selPos1.toNat - 1 - 1 := by
    change ((selPos1 - 1#64) - 1#64).toNat = selPos1.toNat - 1 - 1
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      change 1 ≤ (selPos1 - (1 : Val i64)).toNat; rw [hsub1]; omega))]
    change (selPos1 - (1 : Val i64)).toNat - 1 = _; rw [hsub1]
  have hltM1 : selPos1.toNat - 1 - 1 < p.dt.size := by omega
  rw [Array.getElem?_eq_getElem hltM1, Option.some.injEq] at hnsAt
  refine ⟨hge2, hfit, hnDt32, by omega, hsub1, hsub2, hltM1, ?_, fun j hj => ?_⟩
  · rw [hnsAt, UInt32.toNat_toBitVec, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  · have hjSw : (BitVec.setWidth 64 (BitVec.ofNat 32 j)).toNat = j := by
      rw [bv32_setWidth64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have haddJ : ((selPos1 - (1 : Val i64)) + BitVec.setWidth 64 (BitVec.ofNat 32 j)).toNat =
        selPos1.toNat - 1 + j := by
      rw [bv64_add_toNat (by rw [hsub1, hjSw]; omega), hsub1, hjSw]
    have hgj := hselsAt j hj
    rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem hj, Option.some.injEq]
      at hgj
    exact ⟨haddJ, hgj⟩

local macro "step_node_load" nr:term "," hmNode:term : tactic =>
  `(tactic| first
    | refine wp_load_bytes_zero rfl (by decide) $hmNode rfl
        (by rw [CpcNodeRec.toBytes_length $nr]; decide)
        (by rw [CpcNodeRec.toBytes_length $nr]; decide) (CpcNodeRec.slice_a0 $nr) ?_
    | refine wp_load_bytes_off 4 rfl (by decide) $hmNode (congrArg (_ + ·) rfl)
        (by rw [CpcNodeRec.toBytes_length $nr]; decide)
        (by rw [CpcNodeRec.toBytes_length $nr]; decide) (CpcNodeRec.slice_a1 $nr) ?_
    | refine wp_load_bytes_off 8 rfl (by decide) $hmNode (congrArg (_ + ·) rfl)
        (by rw [CpcNodeRec.toBytes_length $nr]; decide)
        (by rw [CpcNodeRec.toBytes_length $nr]; decide) (CpcNodeRec.slice_op_ar $nr) ?_
    | refine wp_load_bytes_off 12 rfl (by decide) $hmNode (congrArg (_ + ·) rfl)
        (by rw [CpcNodeRec.toBytes_length $nr]; decide)
        (by rw [CpcNodeRec.toBytes_length $nr]; decide) (CpcNodeRec.slice_sort_id $nr) ?_)

private theorem dtCtorWire_step_props {dt : Array UInt32} {pCur : BitVec 64} {mid : Nat}
    {cw : DtCtorWire} {crest : List DtCtorWire}
    (_hmidLe : mid ≤ dt.size) (hnDt32 : dt.size < 2 ^ 32)
    (hcremAt : DtCtorsAt dt pCur.toNat (cw :: crest) mid) :
    ∃ mid2 : Nat,
      pCur.toNat + 2 + cw.selSyms.size ≤ dt.size ∧
      pCur.toNat + 2 + cw.selSyms.size = mid2 ∧ mid2 ≤ mid ∧
      (pCur + (1 : Val i64)).toNat = pCur.toNat + 1 ∧
      (dt[pCur.toNat]'(by
        rcases hcremAt with ⟨_, ⟨hf, _⟩, _⟩; omega)) = cw.ctorSym ∧
      (dt[pCur.toNat + 1]'(by
        rcases hcremAt with ⟨_, ⟨hf, _⟩, _⟩; omega)) = UInt32.ofNat cw.selSyms.size ∧
      (∀ j (hj : j < cw.selSyms.size),
        dt[pCur.toNat + 2 + j]? = some (cw.selSyms[j]'hj)) ∧
      (pCur + (2 : Val i64) +
        BitVec.setWidth 64 (dt[pCur.toNat + 1]'(by
          rcases hcremAt with ⟨_, ⟨hf, _⟩, _⟩; omega)).toBitVec).toNat = mid2 ∧
      DtCtorsAt dt mid2 crest mid := by
  rcases hcremAt with ⟨mid2, ⟨hfitC, hcw0, hcw1, hcwSels, hmid2Eq⟩, hcrestAt⟩
  have hmid2Le : mid2 ≤ mid := (dtCtorsAt_pos_le hcrestAt).1
  have hpAdd1 : (pCur + (1 : Val i64)).toNat = pCur.toNat + 1 := bv64_add1_val_toNat (by omega)
  have hpAdd2 : (pCur + (2 : Val i64)).toNat = pCur.toNat + 2 := bv64_add2_val_toNat (by omega)
  have hnsNat : (dt[pCur.toNat + 1]'(by omega)).toBitVec.toNat = cw.selSyms.size := by
    rw [hcw1, UInt32.toNat_toBitVec, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hpNext : (pCur + (2 : Val i64) +
      BitVec.setWidth 64 (dt[pCur.toNat + 1]'(by omega)).toBitVec).toNat = mid2 := by
    rw [bv64_add_toNat (by rw [hpAdd2, bv32_setWidth64_toNat, hnsNat]; omega),
      hpAdd2, bv32_setWidth64_toNat, hnsNat, hmid2Eq]
  refine ⟨mid2, hfitC, hmid2Eq.symm, hmid2Le, hpAdd1, hcw0, hcw1, fun j hj => ?_, hpNext, hcrestAt⟩
  rw [Array.getElem?_eq_getElem (by omega), hcwSels j hj]

local macro "c0_refine" t:term : tactic => `(tactic| (try c0_hstraight) <;> refine $t)
local macro "c0_done" t:term : tactic => `(tactic| c0_hfast_nogrp_nobound <;> exact $t)
local macro "step_load_refine" nr:term "," hm:term "," t:term : tactic =>
  `(tactic| (try c0_hstraight) <;> step_node_load $nr, $hm <;> c0_refine $t)

local macro "step_guard0" hret0:term "," h:ident : tactic =>
  `(tactic| (try c0_hstraight) <;> refine wp_jnz_split'
    (fun _ => by c0_hfast_nogrp_nobound; exact $hret0) (fun $h => ?_))

local macro "step_load_guard0" nr:term "," hm:term "," hret0:term "," h:ident : tactic =>
  `(tactic| (try c0_hstraight) <;> step_node_load $nr, $hm <;> step_guard0 $hret0, $h)

private theorem wp_call_rd_dt_at {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    {in0Ptr : BitVec 64} {in0 : List UInt8} {p : Prob} {rom : List UInt8} {R : Mem 64 → Prop}
    {idx : Nat} {aBase aWord : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hsp : splitIn0 in0 = some (p, rom)) (hfit : in0Ptr.toNat + in0.length < 2 ^ 64)
    (hm : (bytes in0Ptr in0 ⋆ R) m)
    (hbase : aBase.val = in0Ptr + BitVec.ofNat 64 (probHdrAt in0).toWire.layout.dtOff)
    (hword : aWord.val.toNat = idx) (hidx : idx < p.dt.size)
    (hk : wp Γ Q X (k ((p.dt[idx]'hidx).toBitVec, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32" (aBase, aWord, ()) k) m := by
  rcases prob_dt_setup (in0Ptr := in0Ptr) hsp with ⟨_, _, _, _, hdtBaseEq, hdtBnd, hdtGet⟩
  apply wp_call_of_spec; dsimp only [vals]; apply hRd32
  refine ⟨in0Ptr, in0, p.header.layout.dtOff / 4, R, hbase.trans hdtBaseEq, hfit,
    by rw [hword]; omega, hm, ?_⟩
  rw [hword, hdtGet idx hidx]; exact hk

section DagCtxSteppers

variable {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
  {wfMode : WfMode} {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8}
  {p : Prob} {rom : List UInt8} {c : Cert}
  {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
  {allNodes : Array ValidNodeInfo} {R : Mem 64 → Prop}

private theorem wp_call_rd_pool_at (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    {nid idx : Nat} {aBase aWord : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (hbase : aBase.val = rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid))
      in0Ptr certPtr in0 cert)
    (hword : aWord.val.toNat = idx) (hidx : idx < ((⟨p, c⟩ : DagView).poolForNode nid).size)
    (hk : wp Γ Q X (k ((((⟨p, c⟩ : DagView).poolForNode nid)[idx]'hidx).toBitVec, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32" (aBase, aWord, ()) k) m := by
  rcases poolForNode_u32_props hctx (nid := nid) (idx := idx) hidx with
    ⟨hpbaseEq, hbaseFit, hpoolBnd, hpoolVal⟩
  have hpoolMem : ∃ Rp,
      (bytes (if decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid) then certPtr else in0Ptr)
        (if decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid) then cert else in0) ⋆ Rp) m := by
    cases decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid)
    · exact ⟨bytes certPtr cert ⋆ R, by
        simp only [Bool.false_eq_true, ↓reduceIte]; exact sep_cast hm (by ac_rfl)⟩
    · exact ⟨bytes in0Ptr in0 ⋆ R, by simp only [↓reduceIte]; exact sep_cast hm (by ac_rfl)⟩
  rcases hpoolMem with ⟨Rp, hmPool⟩
  apply wp_call_of_spec; dsimp only [vals]; apply hRd32
  refine ⟨_, _, _, Rp, hbase.trans hpbaseEq, hbaseFit, by rw [hword]; exact hpoolBnd, hmPool, ?_⟩
  rw [hword, hpoolVal]; exact hk

private theorem wp_call_node_addr_ctx (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    {nid : Nat} {aIn0 aCert : Arg Val i64} {aNid : Arg Val i32}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val = certPtr)
    (hnid : nid < p.nodes.size + c.nodesX.size) (haNid : aNid.val.toNat = nid)
    (hk : ∀ (wnr : NodeRec) (Rnode : Mem 64 → Prop),
      (⟨p, c⟩ : DagView).nodeRec? nid = some wnr →
      (bytes (rawNodeAddr in0Ptr certPtr in0 cert nid)
        (rawNodeRec in0 cert nid).toBytes ⋆ Rnode) m →
      wp Γ Q X (k (rawNodeAddr in0Ptr certPtr in0 cert nid, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i32]) (bs := [i64]) "cpc_node_addr"
      (aIn0, aCert, aNid, ()) k) m := by
  rcases rawDagCtx_node_lookup hctx hnid with ⟨hnb, _, wnr, hwnr⟩
  have hmBufs : (cpcBufs true in0Ptr in0 certPtr cert ⋆ R) m := by
    unfold cpcBufs; simpa [sep_assoc] using hm
  obtain ⟨Rnode, hmNode⟩ := focus_rawNodeRec hctx.1 hnb hmBufs
  apply wp_call_of_spec; dsimp only [vals]; rw [haIn0, haCert]; apply hAddr
  refine ⟨true, in0, cert, R, hctx.1, by rwa [haNid], hmBufs, ?_⟩
  rw [haNid]; exact hk wnr Rnode hwnr hmNode

private theorem wp_call_pool_base_ctx (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (nid : Nat) {aIn0 aCert : Arg Val i64} {aNid : Arg Val i32}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val = certPtr) (haNid : aNid.val.toNat = nid)
    (hk : wp Γ Q X (k (rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid))
      in0Ptr certPtr in0 cert, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i32]) (bs := [i64]) "cpc_node_pool_base"
      (aIn0, aCert, aNid, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [haIn0, haCert]; apply hPoolBase
  refine ⟨in0, cert, R, hctx.1, hm, ?_⟩; rwa [haNid]

private theorem wp_call_unwrap_not_ctx (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec)
    {nid : Nat} {aIn0 aCert : Arg Val i64} {aNid : Arg Val i32}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val = certPtr)
    (hnid : nid < p.nodes.size + c.nodesX.size) (haNid : aNid.val.toNat = nid)
    (hk : ∀ r : BitVec 32,
      (r = 0xFFFFFFFF#32 → dagUnwrapNot? ⟨p, c⟩ nid = none) →
      (r ≠ 0xFFFFFFFF#32 → ∃ a : UInt32, dagUnwrapNot? ⟨p, c⟩ nid = some a ∧
        a ≠ noneId ∧ r = a.toBitVec ∧ a.toNat < p.nodes.size + c.nodesX.size) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i32]) (bs := [i32]) "cpc_unwrap_not"
      (aIn0, aCert, aNid, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [haIn0, haCert]; apply hUnwrap
  refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R,
    hctx, by rwa [haNid], hm, ?_⟩
  rw [haNid]
  cases hu : dagUnwrapNot? ⟨p, c⟩ nid with
  | none => exact hk 0xFFFFFFFF#32 (fun _ => hu) (fun h => absurd rfl h)
  | some a =>
    have huOrig := hu; unfold dagUnwrapNot? at hu
    rcases rawDagCtx_node_lookup hctx hnid with ⟨_, hnidN, nr, hnr⟩
    rw [hnr] at hu; dsimp only at hu
    by_cases hcond : (nr.ar == .inline1 && nr.op == NodeOp.not.toUInt16) = true
    · rw [ite_eq_left hcond] at hu
      have haEq := (Option.some.inj hu).symm; subst haEq
      simp only [Bool.and_eq_true, arityCode_beq_iff] at hcond
      have hnb := nodeRec_bounds_of_rawDagCtx hctx hnidN hnr; dsimp only at hnb
      have haLt : nr.a0.toNat < p.nodes.size + c.nodesX.size :=
        Nat.lt_trans (hnb.2.2.2.2.2.2.2.2.2.2.2.1 hcond.1).1 hnid
      have hnNodesLt : (⟨p, c⟩ : DagView).nNodes < noneId.toNat := hnb.2.2.1
      have haNe : nr.a0 ≠ noneId := fun he => by
        rw [he] at haLt; exact Nat.lt_irrefl _ (Nat.lt_trans haLt hnNodesLt)
      have haBvNe : nr.a0.toBitVec ≠ 0xFFFFFFFF#32 := fun he =>
        haNe (UInt32.toBitVec_inj.mp he)
      exact hk nr.a0.toBitVec (fun he => absurd he haBvNe)
        (fun _ => ⟨nr.a0, huOrig, haNe, rfl, haLt⟩)
    · rw [ite_eq_right hcond] at hu; cases hu

private theorem wp_call_bin_children_or_ctx (hBin : Γ.Has "cpc_bin_children" cpcBinChildrenSpec)
    {nid : Nat} {aIn0 aCert : Arg Val i64} {aNid aOp : Arg Val i32}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val = certPtr)
    (hnid : nid < p.nodes.size + c.nodesX.size) (haNid : aNid.val.toNat = nid)
    (haOp : aOp.val = 0x000A#32)
    (hk : ∀ pq : BitVec 64,
      (pq ≠ 0xFFFFFFFFFFFFFFFF#64 → ∃ l0 l1 : UInt32,
        dagBinChildren? ⟨p, c⟩ nid NodeOp.or.toUInt16 = some (l0, l1) ∧
        BitVec.setWidth 32 pq = l0.toBitVec ∧
        BitVec.setWidth 32 (pq >>> (32 : BitVec 64)) = l1.toBitVec ∧
        l0.toNat < p.nodes.size + c.nodesX.size ∧ l1.toNat < p.nodes.size + c.nodesX.size) →
      wp Γ Q X (k (pq, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i32, i32]) (bs := [i64]) "cpc_bin_children"
      (aIn0, aCert, aNid, aOp, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [haIn0, haCert, haOp]; apply hBin
  refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R,
    hctx, by rwa [haNid], by decide, hm, ?_⟩
  rw [haNid, show UInt16.ofNat (0x000A#32 : BitVec 32).toNat = NodeOp.or.toUInt16 from rfl]
  cases hb : dagBinChildren? ⟨p, c⟩ nid NodeOp.or.toUInt16 with
  | none => exact hk 0xFFFFFFFFFFFFFFFF#64 (fun h => absurd rfl h)
  | some pair =>
    have hbOrig := hb; rcases pair with ⟨l0, l1⟩
    rcases pack_u32_pair_props l0.toBitVec l1.toBitVec with ⟨hlo, hhi, _⟩
    have hbBounds : l0.toNat < p.nodes.size + c.nodesX.size ∧
        l1.toNat < p.nodes.size + c.nodesX.size := by
      unfold dagBinChildren? at hb
      rcases rawDagCtx_node_lookup hctx hnid with ⟨_, hnidN, nr, hnr⟩
      rw [hnr] at hb; dsimp only at hb
      have hnb := nodeRec_bounds_of_rawDagCtx hctx hnidN hnr; dsimp only at hnb
      by_cases hopNe : (nr.op != NodeOp.or.toUInt16) = true
      · simp [hopNe] at hb
      · simp only [hopNe, Bool.false_eq_true, ↓reduceIte] at hb
        have hopO : nr.op = NodeOp.or.toUInt16 :=
          Classical.byContradiction fun hne => hopNe (bne_iff_ne.mpr hne)
        by_cases har2 : (nr.ar == .inline2) = true
        · simp only [har2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hb
          rcases hb with ⟨rfl, rfl⟩
          rcases hnb.2.2.2.2.2.2.2.2.2.2.2.2.1 ((arityCode_beq_iff _ _).mp har2) with
            ⟨hT, _⟩ | ⟨_, h0, h1⟩
          · rw [hopO] at hT; cases hT
          · exact ⟨Nat.lt_trans h0 hnid, Nat.lt_trans h1 hnid⟩
        · simp only [har2, Bool.false_eq_true, ↓reduceIte] at hb
          by_cases harP : (nr.ar == .pooled && nr.a1 == 2) = true
          · simp only [harP, ↓reduceIte] at hb
            simp only [Bool.and_eq_true, arityCode_beq_iff, beq_iff_eq] at harP
            rcases hnb.2.2.2.2.2.2.2.2.2.2.2.2.2.1 harP.1 with
              ⟨hpoolLe, ⟨hU, _⟩ | ⟨_, _, hchild⟩⟩
            · rw [hopO] at hU; cases hU
            · have ha12 : nr.a1.toNat = 2 := by rw [harP.2]; rfl
              have hp0 : nr.a0.toNat < ((⟨p, c⟩ : DagView).poolForNode nid).size := by omega
              have hp1 : nr.a0.toNat + 1 < ((⟨p, c⟩ : DagView).poolForNode nid).size := by omega
              rw [Array.getElem?_eq_getElem hp0, Array.getElem?_eq_getElem hp1] at hb
              simp only [Option.some.injEq, Prod.mk.injEq] at hb; rcases hb with ⟨rfl, rfl⟩
              exact ⟨Nat.lt_trans (hchild 0 (by omega) hp0) hnid,
                     Nat.lt_trans (hchild 1 (by omega) hp1) hnid⟩
          · simp [harP] at hb
    exact hk _ fun _ => ⟨l0, l1, hbOrig, hlo, hhi, hbBounds.1, hbBounds.2⟩

private theorem wp_call_spack_ctx (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    {nid : Nat} {aIn0 aCert : Arg Val i64} {aNid : Arg Val i32}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val = certPtr)
    (hnid : nid < p.nodes.size + c.nodesX.size) (haNid : aNid.val.toNat = nid)
    (hk : (((rawNodeSpack in0 cert nid) >>> (32 : Val i64)) = 9#64 →
            ∃ dtId, (⟨p, c⟩ : DagView).nodeSortExt nid = .dt dtId) →
          wp Γ Q X (k (rawNodeSpack in0 cert nid, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i32]) (bs := [i64]) "cpc_node_spack"
      (aIn0, aCert, aNid, ()) k) m := by
  have hinv := rawDagCtx_inv hctx
  have hnidAll : nid < allNodes.size := by
    rw [hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hnid
  rcases hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 nid hnidAll with ⟨hsidBnd, _, hspMatch⟩
  rcases rawDagCtx_node_lookup hctx hnid with ⟨hnb, _, _, _⟩
  have hmBufs : (cpcBufs true in0Ptr in0 certPtr cert ⋆ R) m := by
    unfold cpcBufs; simpa [sep_assoc] using hm
  apply wp_call_of_spec; dsimp only [vals]; rw [haIn0, haCert]; apply hSpack
  refine ⟨true, in0, cert, R, hctx.1, by rwa [haNid], by rwa [haNid], hmBufs, ?_⟩
  rw [haNid]; apply hk; intro h9
  have h9' : (rawNodeSpack in0 cert nid >>> 32) = 9#64 := by
    change (rawNodeSpack in0 cert nid >>> 32#64) = 9#64 at h9; rwa [BitVec.ushiftRight_eq'] at h9
  rcases hspMatch.2.2.2.2.2.2.mp h9' with ⟨dtId, _, hsDt, _⟩; exact ⟨dtId, hsDt⟩

private theorem wp_call_term_ctor_ctx (hTermCtor : Γ.Has "cpc_dt_term_ctor" cpcDtTermCtorSpec)
    {nid : Nat} {aIn0 aCert : Arg Val i64} {aNid : Arg Val i32}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hctx : RawDagCtx .fullDtQuant in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val = certPtr)
    (hnid : nid < p.nodes.size + c.nodesX.size) (haNid : aNid.val.toNat = nid)
    (hk : ∀ r : BitVec 32,
      (r ≠ 0xFFFFFFFF#32 → ∃ csym : UInt32,
        dagDtTermCtor? ⟨p, c⟩ nid = some csym ∧ r = csym.toBitVec) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i32]) (bs := [i32]) "cpc_dt_term_ctor"
      (aIn0, aCert, aNid, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [haIn0, haCert]; apply hTermCtor
  refine ⟨in0, cert, p, rom, c, allSorts, allSyms, allNodes, R, hctx, by rwa [haNid], hm, ?_⟩
  rw [haNid]
  cases htc : dagDtTermCtor? ⟨p, c⟩ nid with
  | none => exact hk 0xFFFFFFFF#32 (fun h => absurd rfl h)
  | some csym => exact hk csym.toBitVec (fun _ => ⟨csym, htc, rfl⟩)

private theorem wp_call_find_pair_ctx (hFindPair : Γ.Has "cpc_dt_find_pair" cpcDtFindPairSpec)
    {aIn0 : Arg Val i64} {aSid aC1 aC2 : Arg Val i32} {k : Tup Val [i64] → Expr Val Cont rs}
    (hctx : RawDagCtx .fullDtQuant in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m) (haIn0 : aIn0.val = in0Ptr)
    (hk : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → RawDtPairFound p (UInt32.ofBitVec aSid.val)
        (UInt32.ofBitVec aC1.val) (UInt32.ofBitVec aC2.val)) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64, i32, i32, i32]) (bs := [i64]) "cpc_dt_find_pair"
      (aIn0, aSid, aC1, aC2, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [haIn0]; apply hFindPair
  exact ⟨in0, p, rom, bytes certPtr cert ⋆ R, hctx.1.1, hctx.1.2.1, hctx.2.1,
    (hctx.2.2.2.2.2 rfl).1, sep_cast hm (by ac_rfl), hk⟩

private theorem wp_call_find_ctor_ctx (hFindCtor : Γ.Has "cpc_dt_find_ctor" cpcDtFindCtorSpec)
    {aIn0 : Arg Val i64} {aSid aCsym : Arg Val i32} {k : Tup Val [i64] → Expr Val Cont rs}
    (hctx : RawDagCtx .fullDtQuant in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m) (haIn0 : aIn0.val = in0Ptr)
    (hk : ∀ r : BitVec 64, (r ≠ 0#64 → 1 ≤ r.toNat ∧ ∃ cw : DtCtorWire,
        RawDtCtorFound p (UInt32.ofBitVec aSid.val) (UInt32.ofBitVec aCsym.val)
          (r.toNat - 1) cw) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64, i32, i32]) (bs := [i64]) "cpc_dt_find_ctor"
      (aIn0, aSid, aCsym, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [haIn0]; apply hFindCtor
  exact ⟨in0, p, rom, bytes certPtr cert ⋆ R, hctx.1.1, hctx.1.2.1, hctx.2.1,
    (hctx.2.2.2.2.2 rfl).1, sep_cast hm (by ac_rfl), hk⟩

end DagCtxSteppers

/-! ## 2. `cpc_dt_find_ctor`, `cpc_dt_find_pair`, and `cpc_dt_term_ctor` WP Proofs -/

public theorem cpc_dt_find_ctor_wp (Γ : Env)
    (hDtOff : Γ.Has "cpc_prob_dt_off" cpcProbDtOffSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) :
    ∀ xs m Q X, cpcDtFindCtorSpec xs m Q X → Func.wp Γ cpc_dt_find_ctor_body xs m Q X := by
  rintro ⟨in0Ptr, sortId, ctorSym, ⟨⟩⟩ m Q X ⟨in0, p, rom, R, hpf, hfit, hsp, hdtWf, hm, hQ⟩
  rcases decodeDtTable_of_dtDeclsWf hdtWf with ⟨dts, hdec, hdtAt0⟩
  rcases prob_dt_setup (in0Ptr := in0Ptr) hsp with ⟨_, h64, hdtSz, _, _, _, _⟩
  let ph := probHdrAt in0
  have hmPh := bytes_focus_probHdr h64 (by omega) hm
  unfold Func.wp cpc_dt_find_ctor_body
  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hDtOff
  refine ⟨2#64, in0, R, rawProbFramedMode2_of_rawProbFramed hpf, hfit, hm, ?_⟩
  c0_refine wp_load_hdr64_u32 36 hmPh (congrArg (_ + ·) rfl)
    (CpcProbHdr.toBytes_length ph) (by decide) (CpcProbHdr.slice_n_dt ph) ?_
  clear hmPh; c0_hstraight
  have hnDtVal : (BitVec.setWidth 64 ph.n_dt).toNat = p.dt.size := by
    rw [bv32_setWidth64_toNat, hdtSz]
  have hnDt32 : p.dt.size < 2 ^ 32 := by rw [hdtSz]; exact ph.n_dt.isLt
  refine wp_loop_inv_same (ts := [i64])
    (fun (pos, ()) => pos.toNat ≤ p.dt.size ∧ ∃ rem : List DtDeclWire,
      (∀ d ∈ rem, d ∈ dts.toList) ∧ DtDeclsAt p.dt pos.toNat rem p.dt.size)
    (fun (pos, ()) => p.dt.size - pos.toNat)
    (fun J hJ => by
      c0_done hJ (0#64, ()) ⟨Nat.zero_le _, dts.toList, fun _ h => h, hdtAt0⟩)
    (fun J (pos, ()) ⟨hposLe, rem, hremSub, hremAt⟩ ih => ?_)
  c0_refine wp_jnz_split' (fun hltB => ?_) (fun _ => by
    c0_hfast_nogrp_nobound; exact hQ 0#64 (fun h => absurd rfl h))
  have hposLt : pos.toNat < p.dt.size := by
    dsimp [Arg.val] at hltB
    have h1 : pos.toNat < (BitVec.setWidth 64 ph.n_dt).toNat := by simpa [BitVec.ult] using hltB
    rwa [hnDtVal] at h1
  cases rem with
  | nil => have := hremAt.1; omega
  | cons dw rest =>
    have hdwMem : dw ∈ dts.toList := hremSub dw (List.mem_cons_self ..)
    rcases hremAt with ⟨h2ws, hws0, hws1, mid, hctAt, hrestAt⟩
    have hmidLe : pos.toNat + 2 ≤ mid ∧ mid ≤ p.dt.size := dtCtorsAt_pos_le hctAt
    have hposAdd1 : (pos + (1 : Val i64)).toNat = pos.toNat + 1 := bv64_add1_val_toNat (by omega)
    have hposAdd2 : (pos + (2 : Val i64)).toNat = pos.toNat + 2 := bv64_add2_val_toNat (by omega)
    c0_refine wp_call_rd_dt_at hRd32 hsp hfit hm rfl (idx := pos.toNat) rfl (by omega) ?_
    c0_refine wp_call_rd_dt_at hRd32 hsp hfit hm rfl (idx := pos.toNat + 1)
      (by dsimp [Arg.val]; exact hposAdd1) (by omega) ?_
    have hctSz32 : dw.ctors.size < 2 ^ 32 := by
      have h1 := dtCtorsAt_len_le hctAt; simp at h1; omega
    have hncNat : (p.dt[pos.toNat + 1]'(by omega)).toBitVec.toNat = dw.ctors.size := by
      rw [hws1, UInt32.toNat_toBitVec, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hctSz32]
    c0_refine wp_loop_inv_same (ts := [i64, i32])
      (fun (pCur, c, ()) => pos.toNat + 2 ≤ pCur.toNat ∧ pCur.toNat ≤ mid ∧
        c.toNat ≤ dw.ctors.size ∧ ∃ crem : List DtCtorWire,
          (∀ cw ∈ crem, cw ∈ dw.ctors.toList) ∧
          DtCtorsAt p.dt pCur.toNat crem mid ∧ c.toNat + crem.length = dw.ctors.size)
      (fun (_, c, ()) => dw.ctors.size - c.toNat)
      (fun JI hJI => by
        c0_done hJI (pos + (2 : Val i64), 0#32, ())
          ⟨by rw [hposAdd2]; exact Nat.le_refl _, by rw [hposAdd2]; exact hmidLe.1,
           Nat.zero_le _, dw.ctors.toList, fun _ h => h, by rwa [hposAdd2], by simp⟩)
      (fun JI (pCur, c, ()) ⟨hpGe2, hpLeMid, hcLe, crem, hcremSub, hcremAt, hcLen⟩ ihI => ?_)
    c0_hstraight; refine wp_jnz_split' (fun hcltB => ?_) (fun hcgeB => ?_)
    · have hcLt : c.toNat < dw.ctors.size := by
        have h1 := bv32_ult_true (by dsimp [Arg.val] at hcltB; exact hcltB); rwa [hncNat] at h1
      cases crem with
      | nil => simp at hcLen; omega
      | cons cw crest =>
        have hcwMem : cw ∈ dw.ctors.toList := hcremSub cw (List.mem_cons_self ..)
        rcases dtCtorWire_step_props hmidLe.2 hnDt32 hcremAt with
          ⟨mid2, hfitC, hmid2Eq, hmid2Le, hpAdd1, hcw0, hcw1, hcwSels, hpNext, hcrestAt⟩
        c0_refine wp_call_rd_dt_at hRd32 hsp hfit hm rfl (idx := pCur.toNat) rfl (by omega) ?_
        c0_refine wp_call_rd_dt_at hRd32 hsp hfit hm rfl (idx := pCur.toNat + 1)
          (by dsimp [Arg.val]; exact hpAdd1) (by omega) ?_
        have hcSucc : (c + (1 : Val i32)).toNat = c.toNat + 1 := bv32_succ_val_toNat (by omega)
        have hpAdd3 : (pCur + (3 : Val i64)).toNat = pCur.toNat + 3 :=
          bv64_add_const_toNat (c := 3) (by omega)
        c0_refine wp_join0_same_unit
          (fun _ => by
            dsimp only [Blocks.get]; c0_hfast_nogrp_nobound
            exact ihI (_, c + (1 : Val i32), ()) (by dsimp only; rw [hcSucc]; omega)
              ⟨by change (pCur + (2 : Val i64) + _).toNat ≥ _; rw [hpNext]; omega,
               by change (pCur + (2 : Val i64) + _).toNat ≤ mid; rw [hpNext]; exact hmid2Le,
               by rw [hcSucc]; omega, crest,
               fun x hx => hcremSub x (List.mem_cons_of_mem _ hx),
               by change DtCtorsAt p.dt (pCur + (2 : Val i64) + _).toNat crest mid; rwa [hpNext],
               by simp at hcLen; rw [hcSucc]; omega⟩)
          (fun _ hJskip => ?_)
        refine wp_jnz_split' (fun hdsB => ?_) (fun _ => by c0_done hJskip)
        refine wp_jnz_split' (fun hcsB => ?_) (fun _ => by c0_done hJskip)
        have hdsMatch : dw.sortId = UInt32.ofBitVec sortId := by
          have h1 := of_decide_eq_true (by dsimp [Arg.val] at hdsB; exact hdsB)
          rw [hws0] at h1; exact UInt32.toBitVec_inj.mp h1
        have hcsMatch : cw.ctorSym = UInt32.ofBitVec ctorSym := by
          have h1 := of_decide_eq_true (by dsimp [Arg.val] at hcsB; exact hcsB)
          rw [hcw0] at h1; exact UInt32.toBitVec_inj.mp h1
        c0_hfast_nogrp_nobound; apply hQ (pCur + (3 : Val i64)); intro _; rw [hpAdd3]
        refine ⟨by omega, cw, dts, hdec, dw, hdwMem, hdsMatch, hcwMem, hcsMatch,
          by omega, by omega, ?_, fun j hj => ?_⟩
        · rw [show pCur.toNat + 3 - 1 - 1 = pCur.toNat + 1 by omega,
            Array.getElem?_eq_getElem (by omega), hcw1]
        · rw [show pCur.toNat + 3 - 1 + j = pCur.toNat + 2 + j by omega,
            hcwSels j hj, Array.getElem?_eq_getElem hj]
    · have hcGe : dw.ctors.size ≤ c.toNat := by
        have h1 := bv32_ult_false (by dsimp [Arg.val] at hcgeB; exact hcgeB); rwa [hncNat] at h1
      cases crem with
      | cons _ _ => simp at hcLen; omega
      | nil =>
        c0_done ih (pCur, ()) (by dsimp only; have := hcremAt.1; omega)
          ⟨by have := hcremAt.1; omega, rest,
           fun d hd => hremSub d (List.mem_cons_of_mem _ hd), by rwa [← hcremAt.1]⟩

public theorem cpc_dt_find_pair_wp (Γ : Env)
    (hDtOff : Γ.Has "cpc_prob_dt_off" cpcProbDtOffSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) :
    ∀ xs m Q X, cpcDtFindPairSpec xs m Q X → Func.wp Γ cpc_dt_find_pair_body xs m Q X := by
  rintro ⟨in0Ptr, sortId, c1, c2, ⟨⟩⟩ m Q X ⟨in0, p, rom, R, hpf, hfit, hsp, hdtWf, hm, hQ⟩
  rcases decodeDtTable_of_dtDeclsWf hdtWf with ⟨dts, hdec, hdtAt0⟩
  rcases prob_dt_setup (in0Ptr := in0Ptr) hsp with ⟨_, h64, hdtSz, _, _, _, _⟩
  let ph := probHdrAt in0
  have hmPh := bytes_focus_probHdr h64 (by omega) hm
  unfold Func.wp cpc_dt_find_pair_body
  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hDtOff
  refine ⟨2#64, in0, R, rawProbFramedMode2_of_rawProbFramed hpf, hfit, hm, ?_⟩
  c0_refine wp_load_hdr64_u32 36 hmPh (congrArg (_ + ·) rfl)
    (CpcProbHdr.toBytes_length ph) (by decide) (CpcProbHdr.slice_n_dt ph) ?_
  clear hmPh; c0_hstraight
  have hnDtVal : (BitVec.setWidth 64 ph.n_dt).toNat = p.dt.size := by
    rw [bv32_setWidth64_toNat, hdtSz]
  have hnDt32 : p.dt.size < 2 ^ 32 := by rw [hdtSz]; exact ph.n_dt.isLt
  refine wp_loop_inv_same (ts := [i64])
    (fun (pos, ()) => pos.toNat ≤ p.dt.size ∧ ∃ rem : List DtDeclWire,
      (∀ d ∈ rem, d ∈ dts.toList) ∧ DtDeclsAt p.dt pos.toNat rem p.dt.size)
    (fun (pos, ()) => p.dt.size - pos.toNat)
    (fun J hJ => by
      c0_done hJ (0#64, ()) ⟨Nat.zero_le _, dts.toList, fun _ h => h, hdtAt0⟩)
    (fun J (pos, ()) ⟨hposLe, rem, hremSub, hremAt⟩ ih => ?_)
  c0_refine wp_jnz_split' (fun hltB => ?_) (fun _ => by
    c0_hfast_nogrp_nobound; exact hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide)))
  have hposLt : pos.toNat < p.dt.size := by
    dsimp [Arg.val] at hltB
    have h1 : pos.toNat < (BitVec.setWidth 64 ph.n_dt).toNat := by simpa [BitVec.ult] using hltB
    rwa [hnDtVal] at h1
  cases rem with
  | nil => have := hremAt.1; omega
  | cons dw rest =>
    have hdwMem : dw ∈ dts.toList := hremSub dw (List.mem_cons_self ..)
    rcases hremAt with ⟨h2ws, hws0, hws1, mid, hctAt, hrestAt⟩
    have hmidLe : pos.toNat + 2 ≤ mid ∧ mid ≤ p.dt.size := dtCtorsAt_pos_le hctAt
    have hposAdd1 : (pos + (1 : Val i64)).toNat = pos.toNat + 1 := bv64_add1_val_toNat (by omega)
    have hposAdd2 : (pos + (2 : Val i64)).toNat = pos.toNat + 2 := bv64_add2_val_toNat (by omega)
    c0_refine wp_call_rd_dt_at hRd32 hsp hfit hm rfl (idx := pos.toNat) rfl (by omega) ?_
    c0_refine wp_call_rd_dt_at hRd32 hsp hfit hm rfl (idx := pos.toNat + 1)
      (by dsimp [Arg.val]; exact hposAdd1) (by omega) ?_
    have hctSz32 : dw.ctors.size < 2 ^ 32 := by
      have h1 := dtCtorsAt_len_le hctAt; simp at h1; omega
    have hncNat : (p.dt[pos.toNat + 1]'(by omega)).toBitVec.toNat = dw.ctors.size := by
      rw [hws1, UInt32.toNat_toBitVec, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hctSz32]
    c0_refine wp_loop_inv_same (ts := [i64, i32, i32, i32])
      (fun (pCur, f1, f2, c, ()) =>
        pos.toNat + 2 ≤ pCur.toNat ∧ pCur.toNat ≤ mid ∧ c.toNat ≤ dw.ctors.size ∧
        (f1 = 1#32 → dw.sortId = UInt32.ofBitVec sortId ∧
          ∃ cw1 ∈ dw.ctors.toList, cw1.ctorSym = UInt32.ofBitVec c1) ∧
        (f2 = 1#32 → dw.sortId = UInt32.ofBitVec sortId ∧
          ∃ cw2 ∈ dw.ctors.toList, cw2.ctorSym = UInt32.ofBitVec c2) ∧
        ∃ crem : List DtCtorWire, (∀ cw ∈ crem, cw ∈ dw.ctors.toList) ∧
          DtCtorsAt p.dt pCur.toNat crem mid ∧ c.toNat + crem.length = dw.ctors.size)
      (fun (_, _, _, c, ()) => dw.ctors.size - c.toNat)
      (fun JI hJI => by
        c0_done hJI (pos + (2 : Val i64), 0#32, 0#32, 0#32, ())
          ⟨by rw [hposAdd2]; exact Nat.le_refl _, by rw [hposAdd2]; exact hmidLe.1, Nat.zero_le _,
           fun h => absurd h (by decide), fun h => absurd h (by decide),
           dw.ctors.toList, fun _ h => h, by rwa [hposAdd2], by simp⟩)
      (fun JI (pCur, f1, f2, c, ())
        ⟨hpGe2, hpLeMid, hcLe, hf1, hf2, crem, hcremSub, hcremAt, hcLen⟩ ihI => ?_)
    c0_hstraight; refine wp_jnz_split' (fun hcltB => ?_) (fun hcgeB => ?_)
    · have hcLt : c.toNat < dw.ctors.size := by
        have h1 := bv32_ult_true (by dsimp [Arg.val] at hcltB; exact hcltB); rwa [hncNat] at h1
      cases crem with
      | nil => simp at hcLen; omega
      | cons cw crest =>
        have hcwMem : cw ∈ dw.ctors.toList := hcremSub cw (List.mem_cons_self ..)
        rcases dtCtorWire_step_props hmidLe.2 hnDt32 hcremAt with
          ⟨mid2, hfitC, _, hmid2Le, hpAdd1, hcw0, _, _, hpNext, hcrestAt⟩
        c0_refine wp_call_rd_dt_at hRd32 hsp hfit hm rfl (idx := pCur.toNat) rfl (by omega) ?_
        c0_refine wp_call_rd_dt_at hRd32 hsp hfit hm rfl (idx := pCur.toNat + 1)
          (by dsimp [Arg.val]; exact hpAdd1) (by omega) ?_
        have hcSucc : (c + (1 : Val i32)).toNat = c.toNat + 1 := bv32_succ_val_toNat (by omega)
        c0_refine wp_join_same (ts := [i32, i32])
          (fun (f1', f2', ()) =>
            (f1' = 1#32 → dw.sortId = UInt32.ofBitVec sortId ∧
              ∃ cw1 ∈ dw.ctors.toList, cw1.ctorSym = UInt32.ofBitVec c1) ∧
            (f2' = 1#32 → dw.sortId = UInt32.ofBitVec sortId ∧
              ∃ cw2 ∈ dw.ctors.toList, cw2.ctorSym = UInt32.ofBitVec c2))
          (fun _ (f1', f2', ()) ⟨hf1', hf2'⟩ => by
            dsimp only [Blocks.get]; c0_hfast_nogrp_nobound
            exact ihI (_, f1', f2', c + (1 : Val i32), ()) (by dsimp only; rw [hcSucc]; omega)
              ⟨by change (pCur + (2 : Val i64) + _).toNat ≥ _; rw [hpNext]; omega,
               by change (pCur + (2 : Val i64) + _).toNat ≤ mid; rw [hpNext]; exact hmid2Le,
               by rw [hcSucc]; omega, hf1', hf2', crest,
               fun x hx => hcremSub x (List.mem_cons_of_mem _ hx),
               by change DtCtorsAt p.dt (pCur + (2 : Val i64) + _).toNat crest mid; rwa [hpNext],
               by simp at hcLen; rw [hcSucc]; omega⟩)
          (fun _ hJf => ?_)
        refine wp_jnz_split' (fun hdsB => ?_)
          (fun _ => by c0_hfast_nogrp_nobound; exact hJf (f1, f2, ()) ⟨hf1, hf2⟩)
        have hdsMatch : dw.sortId = UInt32.ofBitVec sortId := by
          have h1 := of_decide_eq_true (by dsimp [Arg.val] at hdsB; exact hdsB)
          rw [hws0] at h1; exact UInt32.toBitVec_inj.mp h1
        refine wp_join_same (ts := [i32])
          (fun (f1', ()) => f1' = 1#32 → dw.sortId = UInt32.ofBitVec sortId ∧
            ∃ cw1 ∈ dw.ctors.toList, cw1.ctorSym = UInt32.ofBitVec c1)
          (fun _ (f1', ()) hf1' => by
            dsimp only [Blocks.get]
            refine wp_join_same (ts := [i32])
              (fun (f2', ()) => f2' = 1#32 → dw.sortId = UInt32.ofBitVec sortId ∧
                ∃ cw2 ∈ dw.ctors.toList, cw2.ctorSym = UInt32.ofBitVec c2)
              (fun _ (f2', ()) hf2' => by
                dsimp only [Blocks.get]; c0_hfast_nogrp_nobound
                exact hJf (f1', f2', ()) ⟨hf1', hf2'⟩)
              (fun _ hJf2 => ?_)
            c0_refine wp_jnz_split'
              (fun hc2B => by
                have h1 := of_decide_eq_true (by dsimp [Arg.val] at hc2B; exact hc2B)
                rw [hcw0] at h1; c0_hfast_nogrp_nobound
                exact hJf2 (1#32, ()) (fun _ => ⟨hdsMatch, cw, hcwMem, UInt32.toBitVec_inj.mp h1⟩))
              (fun _ => by c0_hfast_nogrp_nobound; exact hJf2 (f2, ()) hf2))
          (fun _ hJf1 => ?_)
        c0_refine wp_jnz_split'
          (fun hc1B => by
            have h1 := of_decide_eq_true (by dsimp [Arg.val] at hc1B; exact hc1B)
            rw [hcw0] at h1; c0_hfast_nogrp_nobound
            exact hJf1 (1#32, ()) (fun _ => ⟨hdsMatch, cw, hcwMem, UInt32.toBitVec_inj.mp h1⟩))
          (fun _ => by c0_hfast_nogrp_nobound; exact hJf1 (f1, ()) hf1)
    · have hcGe : dw.ctors.size ≤ c.toNat := by
        have h1 := bv32_ult_false (by dsimp [Arg.val] at hcgeB; exact hcgeB); rwa [hncNat] at h1
      cases crem with
      | cons _ _ => simp at hcLen; omega
      | nil =>
        have hpEqMid : pCur.toNat = mid := hcremAt.1.symm
        c0_hfast_nobound
        · refine hQ 1#64 (Or.inr rfl) fun _ => ?_
          rcases hf1 (by bv_omega) with ⟨hdsM, cw1, hcw1M, hc1E⟩
          rcases hf2 (by bv_omega) with ⟨_, cw2, hcw2M, hc2E⟩
          exact ⟨dts, hdec, dw, hdwMem, hdsM, ⟨cw1, hcw1M, hc1E⟩, ⟨cw2, hcw2M, hc2E⟩⟩
        · exact ih (pCur, ()) (by dsimp only; omega)
            ⟨by omega, rest, fun d hd => hremSub d (List.mem_cons_of_mem _ hd), by rwa [hpEqMid]⟩
        · exact ih (pCur, ()) (by dsimp only; omega)
            ⟨by omega, rest, fun d hd => hremSub d (List.mem_cons_of_mem _ hd), by rwa [hpEqMid]⟩

public theorem cpc_dt_term_ctor_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) :
    ∀ xs m Q X, cpcDtTermCtorSpec xs m Q X → Func.wp Γ cpc_dt_term_ctor_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, tid, ⟨⟩⟩ m Q X
    ⟨in0, cert, p, rom, c, allSorts, allSyms, allNodes, R, hctx, htid, hm, hQ⟩
  rcases rawDagCtx_inv hctx with ⟨_, _, hpHdr, _, hsP, hsyP, _⟩
  let ph := probHdrAt in0
  have hin0Le : in0.length ≤ 2 ^ 64 := by have := hctx.1.2.1; omega
  have hmIn0 : (bytes in0Ptr in0 ⋆ (bytes certPtr cert ⋆ R)) m := sep_cast hm (by ac_rfl)
  have hmPh := bytes_focus_probHdr hctx.1.1.1 hin0Le hmIn0
  unfold Func.wp cpc_dt_term_ctor_body
  refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl htid rfl fun wnr _ hwnr hmNode => ?_
  let nr := rawNodeRec in0 cert tid.toNat
  have hnb := nodeRec_bounds_of_rawDagCtx hctx htid hwnr; dsimp only at hnb
  rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopEq, harEq, _, _, _, _, _, _, hsymRefB, hsymAppB⟩
  rcases raw_op_ar_decode hopEq harEq with
    ⟨_, ⟨hopRefIff, hopAppIff, _⟩, ⟨_, _, harRefIff, harAppIff⟩⟩
  iterate 2 ((try c0_hstraight); step_node_load nr, hmNode)
  c0_refine wp_join_same (ts := [i32])
    (fun (csymW, ()) => ∃ csym : UInt32, csymW = csym.toBitVec ∧
      (if wnr.ar == .symRef && wnr.op == NodeOp.symRef.toUInt16 && wnr.a1 == 0 then some wnr.a0
       else if wnr.ar == .symApp && wnr.op == NodeOp.symApp.toUInt16 && 2 ≤ wnr.a1.toNat then
         ((⟨p, c⟩ : DagView).poolForNode tid.toNat)[wnr.a0.toNat]?
       else none) = some csym)
    (fun _ (csymW, ()) ⟨csym, hcsymBv, hcsymOpt⟩ => ?_)
    (fun _ hJcs => ?_)
  · (try dsimp only [Blocks.get]); subst hcsymBv; (try c0_hstraight)
    refine wp_load_hdr64_u32 12 hmPh (congrArg (_ + ·) rfl)
      (CpcProbHdr.toBytes_length ph) (by decide) (CpcProbHdr.slice_n_syms ph) ?_
    c0_hstraight
    have hnSymsEq : ph.n_syms.toNat = p.syms.size := by rw [hsyP, hpHdr]; rfl
    refine wp_jnz_split'
      (fun hgeB => by
        have hge : p.syms.size ≤ csym.toNat := by
          dsimp [Arg.val] at hgeB
          have h1 : ph.n_syms.toNat ≤ csym.toBitVec.toNat := by simpa [BitVec.ule] using hgeB
          rwa [hnSymsEq] at h1
        c0_hfast_nogrp_nobound
        have hnone : dagDtTermCtor? ⟨p, c⟩ tid.toNat = none := by
          unfold dagDtTermCtor?; simp only [hwnr, hcsymOpt]
          simp [Nat.not_lt.mpr hge]
        simpa [hnone] using hQ)
      (fun hltB => ?_)
    have hltSyms : csym.toNat < p.syms.size := by
      dsimp [Arg.val] at hltB
      have h1 : ¬ (ph.n_syms.toNat ≤ csym.toNat) := by simpa [BitVec.ule] using hltB
      rw [hnSymsEq] at h1; omega
    c0_refine wp_load_hdr64_u32 8 hmPh (congrArg (_ + ·) rfl)
      (CpcProbHdr.toBytes_length ph) (by decide) (CpcProbHdr.slice_n_sorts ph) ?_
    c0_hstraight
    have hnSortsRaw : ph.n_sorts.toNat = (probHdrAt in0).toWire.nSorts.toNat := rfl
    have hnSymsRaw : ph.n_syms.toNat = (probHdrAt in0).toWire.nSyms.toNat := rfl
    have hpb := probLayout_bounds hctx.1.1
    have hyOff : 64 + 16 * (ph.n_sorts.toNat + csym.toNat) + 16 ≤ in0.length := by
      dsimp only at hpb; omega
    have hmYr := bytes_focus_symRec hyOff hin0Le hmIn0
    let yr := symRecAt in0 (64 + 16 * (ph.n_sorts.toNat + csym.toNat))
    have hyrAddr :
        (in0Ptr + (64 : Val i64) +
          ((BitVec.setWidth 64 ph.n_sorts + BitVec.setWidth 64 csym.toBitVec) <<<
            (4 : Val i64))) + (4 : Val i64) =
        in0Ptr + BitVec.ofNat 64 (64 + 16 * (ph.n_sorts.toNat + csym.toNat)) +
          BitVec.ofNat 64 4 := by
      congr 1; rw [BitVec.add_assoc]; congr 1
      simpa [Nat.add_zero] using bv64_hdr_off3_eq ph.n_sorts csym.toBitVec 0#32
    refine wp_load_bytes_off 4 rfl (by decide) hmYr hyrAddr
      (by rw [yr.toBytes_length]; decide) (by rw [yr.toBytes_length]; decide)
      yr.slice_kind_arity ?_
    have hyrWire : yr.toWire? = some (p.syms[csym.toNat]'hltSyms) := by
      have hw := rawSymRec_toWire?_of_decode hctx.2.1 hctx.2.2.1 (sid := csym.toNat) (by omega)
      unfold rawSymRec DagView.symRec? at hw
      have hltP : csym.toNat < (probHdrAt in0).toWire.nSyms.toNat := by omega
      simp only [hltP, hltSyms, ↓reduceIte, ↓reduceDIte] at hw; exact hw
    have hctorIff : (yr.kind_arity &&& 0xFF#32) = 2#32 ↔
        (p.syms[csym.toNat]'hltSyms).kind = .ctorSym := by
      unfold CpcSymRec.toWire? SymRec.ofRaw? at hyrWire
      dsimp only [Bind.bind, Option.bind] at hyrWire
      cases hsk : SymKind.ofUInt8? (UInt32.ofBitVec yr.kind_arity).toUInt8 with
      | none => rw [hsk] at hyrWire; cases hyrWire
      | some sk =>
        rw [hsk] at hyrWire; rw [← Option.some.inj hyrWire]; dsimp only
        have hlo8 : (yr.kind_arity &&& 0xFF#32).toNat =
            (UInt32.ofBitVec yr.kind_arity).toUInt8.toNat := by
          rw [BitVec.toNat_and, show (0xFF#32 : BitVec 32).toNat = 2 ^ 8 - 1 from rfl,
            Nat.and_two_pow_sub_one_eq_mod]; rfl
        unfold SymKind.ofUInt8? at hsk
        split at hsk <;> first | contradiction |
          (rename_i hcode; cases Option.some.inj hsk;
           have hcn : (yr.kind_arity &&& 0xFF#32).toNat = _ :=
             hlo8.trans (congrArg UInt8.toNat hcode);
           refine ⟨fun h2 => ?_, fun hkc => ?_⟩
           · have h2n : (yr.kind_arity &&& 0xFF#32).toNat = 2 := by rw [h2]; rfl
             have heq := h2n.symm.trans hcn; first | rfl | cases heq
           · cases hkc; try exact BitVec.eq_of_toNat_eq hcn)
    c0_hfast_nobound
    · have hnotC : (p.syms[csym.toNat]'hltSyms).kind ≠ .ctorSym :=
        fun hk => (by bv_omega : (yr.kind_arity &&& 0xFF#32) ≠ 2#32) (hctorIff.mpr hk)
      have hnone : dagDtTermCtor? ⟨p, c⟩ tid.toNat = none := by
        unfold dagDtTermCtor?
        have hkcF : ((p.syms[csym.toNat]'hltSyms).kind == .ctorSym) = false :=
          Bool.eq_false_iff.mpr fun h => hnotC ((symKind_beq_iff _ _).mp h)
        rw [hwnr]; dsimp only; rw [hcsymOpt]; dsimp only; simp [hltSyms, hkcF]
      simpa [hnone] using hQ
    · have hisC : (p.syms[csym.toNat]'hltSyms).kind = .ctorSym := hctorIff.mp (by bv_omega)
      have hsome : dagDtTermCtor? ⟨p, c⟩ tid.toNat = some csym := by
        unfold dagDtTermCtor?
        have hkcT : ((p.syms[csym.toNat]'hltSyms).kind == .ctorSym) = true :=
          (symKind_beq_iff _ _).mpr hisC
        rw [hwnr]; dsimp only; rw [hcsymOpt]; dsimp only; simp [hltSyms, hkcT]
      simpa [hsome] using hQ
  · have hretNone (hnone :
        (if wnr.ar == .symRef && wnr.op == NodeOp.symRef.toUInt16 && wnr.a1 == 0 then some wnr.a0
         else if wnr.ar == .symApp && wnr.op == NodeOp.symApp.toUInt16 && 2 ≤ wnr.a1.toNat then
           ((⟨p, c⟩ : DagView).poolForNode tid.toNat)[wnr.a0.toNat]?
         else none) = none) : Q (0xFFFFFFFF#32, ()) m := by
      have hd : dagDtTermCtor? ⟨p, c⟩ tid.toNat = none := by
        unfold dagDtTermCtor?; rw [hwnr]; dsimp only; rw [hnone]
      simpa [hd] using hQ
    refine wp_join0_same (¬ (wnr.ar = .symRef ∧ wnr.op = NodeOp.symRef.toUInt16 ∧ wnr.a1 = 0))
      (fun _ hnotRef => ?_) (fun _ hJelse => ?_)
    · dsimp only [Blocks.get]
      have hrefB : (wnr.ar == .symRef && wnr.op == NodeOp.symRef.toUInt16 && wnr.a1 == 0) =
          false := Bool.eq_false_iff.mpr fun ht => by
        simp only [Bool.and_eq_true, arityCode_beq_iff, beq_iff_eq] at ht
        exact hnotRef ⟨ht.1.1, ht.1.2, ht.2⟩
      c0_refine wp_jnz_split' (fun harAppB => ?_) (fun harNotAppB => by
        c0_hfast_nogrp_nobound; apply hretNone
        have hna : wnr.ar ≠ .symApp := fun h =>
          of_decide_eq_false (by dsimp [Arg.val] at harNotAppB; exact harNotAppB) (harAppIff.mpr h)
        have haF : (wnr.ar == .symApp) = false :=
          Bool.eq_false_iff.mpr fun h => hna ((arityCode_beq_iff _ _).mp h)
        simp [hrefB, haF])
      have harA : wnr.ar = .symApp :=
        harAppIff.mp (of_decide_eq_true (by dsimp [Arg.val] at harAppB; exact harAppB))
      rcases hsymAppB harA with ⟨hopA, ha1Ge2, hpoolLe, _⟩
      refine wp_jnz_split' (fun _ => ?_) (fun hopNotAppB => by
        exfalso
        exact of_decide_eq_false (by dsimp [Arg.val] at hopNotAppB; exact hopNotAppB)
          (hopAppIff.mpr hopA))
      step_load_refine nr, hmNode, wp_jnz_split' (fun _ => ?_) (fun ha1LtB => by
        exfalso
        have hlt2 : nr.a1.toNat < 2 := by
          dsimp [Arg.val] at ha1LtB; simp [BitVec.ule] at ha1LtB; exact ha1LtB
        rw [ha1Eq] at hlt2; change wnr.a1.toNat < 2 at hlt2; omega)
      c0_refine wp_call_pool_base_ctx hPoolBase tid.toNat hctx hm rfl rfl rfl ?_
      (try c0_hstraight); step_node_load nr, hmNode
      have ha0LtPool : wnr.a0.toNat < ((⟨p, c⟩ : DagView).poolForNode tid.toNat).size := by omega
      c0_refine wp_call_rd_pool_at hRd32 hctx hm rfl (idx := wnr.a0.toNat)
        (by dsimp [Arg.val]; rw [bv32_setWidth64_toNat, ha0Eq, UInt32.toNat_toBitVec])
        ha0LtPool ?_
      c0_hfast_nogrp_nobound
      refine hJcs (_, ()) ⟨_, rfl, ?_⟩
      have happB : (wnr.ar == .symApp && wnr.op == NodeOp.symApp.toUInt16 &&
          decide (2 ≤ wnr.a1.toNat)) = true := by simp [harA, hopA, ha1Ge2, arityCode_beq_iff]
      simp only [hrefB, Bool.false_eq_true, ↓reduceIte, happB, Array.getElem?_eq_getElem ha0LtPool]
    · refine wp_jnz_split' (fun harRefB => ?_) (fun harNotRefB => by
        c0_done hJelse fun ⟨harR, _, _⟩ =>
          of_decide_eq_false (by dsimp [Arg.val] at harNotRefB; exact harNotRefB)
            (harRefIff.mpr harR))
      have harR : wnr.ar = .symRef :=
        harRefIff.mp (of_decide_eq_true (by dsimp [Arg.val] at harRefB; exact harRefB))
      rcases hsymRefB harR with ⟨hopR, ha1R, _⟩
      refine wp_jnz_split' (fun _ => ?_) (fun hopNotRefB => by
        exfalso
        exact of_decide_eq_false (by dsimp [Arg.val] at hopNotRefB; exact hopNotRefB)
          (hopRefIff.mpr hopR))
      step_load_refine nr, hmNode, wp_jnz_split' (fun _ => ?_) (fun ha1NzB => by
        exfalso
        apply of_decide_eq_false (by dsimp [Arg.val] at ha1NzB; exact ha1NzB)
        rw [ha1Eq, ha1R]; rfl)
      step_node_load nr, hmNode; c0_hfast_nogrp_nobound; rw [ha0Eq]
      refine hJcs (wnr.a0.toBitVec, ()) ⟨wnr.a0, rfl, ?_⟩
      simp [harR, hopR, ha1R, arityCode_beq_iff]

/-! ## 3. `cpc_check_dt_split` WP Proof -/

private theorem filterMap_range_pool_eq {pool : Array UInt32} {off cnt : Nat}
    (hbnd : off + cnt ≤ pool.size) :
    let lits := (List.range cnt).filterMap fun k => pool[off + k]?
    lits.length = cnt ∧ ∀ k (_hk : k < cnt), lits[k]? = some (pool[off + k]'(by omega)) := by
  dsimp only
  have heq : ((List.range cnt).filterMap fun k => pool[off + k]?) =
      (List.range cnt).map fun k => pool[off + k]?.getD 0 := by
    induction cnt with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.filterMap_append, List.map_append, ih (by omega)]
      simp [Array.getElem?_eq_getElem (show off + n < pool.size by omega)]
  rw [heq]; refine ⟨by simp, fun k hk => ?_⟩
  rw [List.getElem?_map, List.getElem?_range hk]
  simp [Array.getElem?_eq_getElem (show off + k < pool.size by omega)]

private theorem dtCtors_getElem_of_at {ws : Array UInt32} :
    ∀ (crem : List DtCtorWire) (pCur mid : Nat), DtCtorsAt ws pCur crem mid →
      ∀ (ctors : Array DtCtorWire) (c : Nat), ctors.toList.drop c = crem →
        ∀ cw crest, crem = cw :: crest → ∃ hc : c < ctors.size, ctors[c]'hc = cw := by
  intro crem _ _ _ ctors c hdrop cw crest hcons
  rw [hcons] at hdrop
  have hltL : c < ctors.toList.length := Classical.byContradiction fun hge => by
    rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt hge)] at hdrop; cases hdrop
  have hc : c < ctors.size := by simpa using hltL
  have h1 := List.drop_eq_getElem_cons hltL; rw [hdrop] at h1
  exact ⟨hc, by simpa [Array.getElem_toList] using (List.cons.inj h1).1.symm⟩

private def DtSplitShape (in0Ptr certPtr : BitVec 64) (in0 cert : List UInt8)
    (p : Prob) (c : Cert) (concl carVal : BitVec 32) (wcnr : NodeRec) :
    Tup Val [i32, i32, i64] → Prop :=
  fun (clen, t0, cpbase, ()) =>
    t0.toNat < p.nodes.size + c.nodesX.size ∧
    ∃ lits : List UInt32, lits.length = clen.toNat ∧
      ((clen = 1#32 ∧ lits = [UInt32.ofNat concl.toNat]) ∨
       (clen = 2#32 ∧ carVal = 2#32 ∧ wcnr.ar = .inline2 ∧ wcnr.op = NodeOp.or.toUInt16 ∧
         wcnr.a0.toNat < p.nodes.size + c.nodesX.size ∧
         wcnr.a1.toNat < p.nodes.size + c.nodesX.size ∧ lits = [wcnr.a0, wcnr.a1]) ∨
       (2 ≤ clen.toNat ∧ carVal ≠ 2#32 ∧ clen = wcnr.a1.toBitVec ∧
         wcnr.ar = .pooled ∧ wcnr.op = NodeOp.or.toUInt16 ∧
         cpbase = rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ concl.toNat))
           in0Ptr certPtr in0 cert ∧
         wcnr.a0.toNat + wcnr.a1.toNat ≤ ((⟨p, c⟩ : DagView).poolForNode concl.toNat).size ∧
         (∀ j (_hj : j < wcnr.a1.toNat)
           (h0 : wcnr.a0.toNat + j < ((⟨p, c⟩ : DagView).poolForNode concl.toNat).size),
           (((⟨p, c⟩ : DagView).poolForNode concl.toNat)[wcnr.a0.toNat + j]'h0).toNat <
             p.nodes.size + c.nodesX.size) ∧
         lits = ((List.range wcnr.a1.toNat).filterMap fun k =>
           ((⟨p, c⟩ : DagView).poolForNode concl.toNat)[wcnr.a0.toNat + k]?)))

public theorem cpc_check_dt_split_wp (Γ : Env)
    (hDtOff : Γ.Has "cpc_prob_dt_off" cpcProbDtOffSpec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) :
    ∀ xs m Q X, cpcCheckDtSplitSpec xs m Q X → Func.wp Γ cpc_check_dt_split_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, concl, ⟨⟩⟩ m Q X
    ⟨in0, cert, p, rom, c, allSorts, allSyms, allNodes, R, hctx, hconcl, hm, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  rcases decodeDtTable_of_dtDeclsWf (hctx.2.2.2.2.2 rfl).1 with ⟨dts, hdec, hdtAt0⟩
  rcases prob_dt_setup (in0Ptr := in0Ptr) hctx.2.1 with ⟨_, h64, hdtSz, _, _, _, _⟩
  let ph := probHdrAt in0
  have hin0Fit : in0Ptr.toNat + in0.length < 2 ^ 64 := hctx.1.2.1
  have hmIn0 : (bytes in0Ptr in0 ⋆ (bytes certPtr cert ⋆ R)) m := sep_cast hm (by ac_rfl)
  have hmPh := bytes_focus_probHdr h64 (by omega) hmIn0
  have hnDtVal : (BitVec.setWidth 64 ph.n_dt).toNat = p.dt.size := by
    rw [bv32_setWidth64_toNat, hdtSz]
  have hnDt32 : p.dt.size < 2 ^ 32 := by rw [hdtSz]; exact ph.n_dt.isLt
  unfold Func.wp cpc_check_dt_split_body
  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hDtOff
  refine ⟨2#64, in0, bytes certPtr cert ⋆ R,
    rawProbFramedMode2_of_rawProbFramed hctx.1.1, hin0Fit, hmIn0, ?_⟩
  c0_refine wp_load_hdr64_u32 36 hmPh (congrArg (_ + ·) rfl)
    (CpcProbHdr.toBytes_length ph) (by decide) (CpcProbHdr.slice_n_dt ph) ?_
  clear hmPh
  c0_refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl hconcl rfl fun wcnr _ hwcnr hmCnr => ?_
  let cnr := rawNodeRec in0 cert concl.toNat
  have hcnb := nodeRec_bounds_of_rawDagCtx hctx hconcl hwcnr; dsimp only at hcnb
  rcases hcnb with ⟨_, _, _, _, hca0Eq, hca1Eq, _, hcopEq, hcarEq, _, _, _, hcInl2B, hcPoolB, _⟩
  rcases raw_op_ar_decode hcopEq hcarEq with
    ⟨_, ⟨_, _, hcopOrIff⟩, ⟨hcarInl2Iff, hcarPoolIff, _, _⟩⟩
  iterate 2 ((try c0_hstraight); step_node_load cnr, hmCnr)
  c0_hstraight
  let carVal : BitVec 32 := cnr.op_ar >>> (16 : Val i32)
  have hcarValInl2Iff : carVal = 2#32 ↔ wcnr.ar = .inline2 := by
    change (cnr.op_ar >>> 16#32) = 2#32 ↔ wcnr.ar = .inline2
    rw [BitVec.ushiftRight_eq']; exact hcarInl2Iff
  have hcarValPoolIff : carVal = 3#32 ↔ wcnr.ar = .pooled := by
    change (cnr.op_ar >>> 16#32) = 3#32 ↔ wcnr.ar = .pooled
    rw [BitVec.ushiftRight_eq']; exact hcarPoolIff
  let Pshape := DtSplitShape in0Ptr certPtr in0 cert p c concl carVal wcnr
  refine wp_join_same (ts := [i32, i32, i64]) Pshape
    (fun _ (clen, t0, cpbase, ()) ⟨ht0Lt, lits, hlitsLen, hshape⟩ => ?_)
    (fun _ hJshape => ?_)
  · (try dsimp only [Blocks.get]); (try c0_hstraight)
    refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl ht0Lt rfl fun wt0nr _ hwt0nr hmT0 => ?_
    let t0nr := rawNodeRec in0 cert t0.toNat
    have ht0nb := nodeRec_bounds_of_rawDagCtx hctx ht0Lt hwt0nr; dsimp only at ht0nb
    rcases ht0nb with ⟨_, _, _, _, _, ht0a1Eq, _, ht0opEq, ht0arEq, _, _, _, ht0Inl2B, _⟩
    rcases raw_op_ar_decode ht0opEq ht0arEq with ⟨ht0Exact, _, _⟩
    step_load_guard0 t0nr, hmT0, hret0, ht0OkB
    have ht0Test : wt0nr.ar = .inline2 ∧ wt0nr.op = NodeOp.dtTester.toUInt16 :=
      (ht0Exact NodeOp.dtTester.toUInt16 .inline2).mp
        (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at ht0OkB; exact ht0OkB))
    have hxTidLt : wt0nr.a1.toNat < p.nodes.size + c.nodesX.size := by
      rcases ht0Inl2B ht0Test.1 with ⟨_, _, _, hlt⟩ | ⟨hne, _⟩
      · exact Nat.lt_trans hlt ht0Lt
      · exact absurd ht0Test.2 hne
    (try c0_hstraight); step_node_load t0nr, hmT0; (try c0_hstraight)
    have hxBvLt : t0nr.a1.toNat < p.nodes.size + c.nodesX.size := by rw [ht0a1Eq]; exact hxTidLt
    refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl hxBvLt rfl fun wxnr _ hwxnr hmX => ?_
    let xnr := rawNodeRec in0 cert t0nr.a1.toNat
    have hxnb := nodeRec_bounds_of_rawDagCtx hctx hxBvLt hwxnr; dsimp only at hxnb
    have hxSortEq : xnr.sort_id = wxnr.sortId.toBitVec := hxnb.2.2.2.2.2.2.1
    step_load_refine xnr, hmX, wp_loop_inv_same (ts := [i64])
      (fun (pos, ()) => pos.toNat ≤ p.dt.size ∧ ∃ rem : List DtDeclWire,
        (∀ d ∈ rem, d ∈ dts.toList) ∧ DtDeclsAt p.dt pos.toNat rem p.dt.size)
      (fun (pos, ()) => p.dt.size - pos.toNat)
      (fun J hJ => by
        c0_done hJ (0#64, ()) ⟨Nat.zero_le _, dts.toList, fun _ h => h, hdtAt0⟩)
      (fun J (pos, ()) ⟨hposLe, rem, hremSub, hremAt⟩ ih => ?_)
    c0_refine wp_jnz_split' (fun hltB => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact hret0)
    have hposLt : pos.toNat < p.dt.size := by
      dsimp [Arg.val] at hltB
      have h1 : pos.toNat < (BitVec.setWidth 64 ph.n_dt).toNat := by simpa [BitVec.ult] using hltB
      rwa [hnDtVal] at h1
    cases rem with
    | nil => have := hremAt.1; omega
    | cons dw rest =>
      have hdwMem : dw ∈ dts.toList := hremSub dw (List.mem_cons_self ..)
      rcases hremAt with ⟨h2ws, hws0, hws1, mid, hctAt, hrestAt⟩
      have hmidLe : pos.toNat + 2 ≤ mid ∧ mid ≤ p.dt.size := dtCtorsAt_pos_le hctAt
      have hposAdd1 : (pos + (1 : Val i64)).toNat = pos.toNat + 1 := bv64_add1_val_toNat (by omega)
      have hposAdd2 : (pos + (2 : Val i64)).toNat = pos.toNat + 2 := bv64_add2_val_toNat (by omega)
      (try c0_hstraight)
      refine wp_call_rd_dt_at hRd32 hctx.2.1 hin0Fit hmIn0 rfl (idx := pos.toNat) rfl (by omega) ?_
      c0_refine wp_call_rd_dt_at hRd32 hctx.2.1 hin0Fit hmIn0 rfl
        (idx := pos.toNat + 1) (by dsimp [Arg.val]; exact hposAdd1) (by omega) ?_
      have hctSz32 : dw.ctors.size < 2 ^ 32 := by
        have h1 := dtCtorsAt_len_le hctAt; simp at h1; omega
      have hdsidW : (p.dt[pos.toNat]'(by omega)).toBitVec = dw.sortId.toBitVec := by rw [hws0]
      have hncNat : (p.dt[pos.toNat + 1]'(by omega)).toBitVec.toNat = dw.ctors.size := by
        rw [hws1, UInt32.toNat_toBitVec, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hctSz32]
      c0_refine wp_join_same (ts := [i64]) (fun (pNext, ()) => pNext.toNat = mid)
        (fun _ (pNext, ()) hpEqMid => by
          (try dsimp only [Blocks.get]); c0_hfast_nogrp_nobound
          exact ih (pNext, ()) (by dsimp only; omega)
            ⟨by omega, rest, fun d hd => hremSub d (List.mem_cons_of_mem _ hd), by rwa [hpEqMid]⟩)
        (fun _ hJnext => ?_)
      refine wp_join0_same_unit
        (fun _ => by
          (try dsimp only [Blocks.get])
          c0_refine wp_loop_inv_same (ts := [i64, i32])
            (fun (pCur, cIdx, ()) => pCur.toNat ≤ mid ∧ cIdx.toNat ≤ dw.ctors.size ∧
              ∃ crem : List DtCtorWire,
                DtCtorsAt p.dt pCur.toNat crem mid ∧ cIdx.toNat + crem.length = dw.ctors.size)
            (fun (_, cIdx, ()) => dw.ctors.size - cIdx.toNat)
            (fun JI hJI => by
              c0_done hJI (pos + (2 : Val i64), 0#32, ())
                ⟨by rw [hposAdd2]; exact hmidLe.1, Nat.zero_le _, dw.ctors.toList,
                 by rwa [hposAdd2], by simp⟩)
            (fun JI (pCur, cIdx, ()) ⟨hpLeMid, hcLe, crem, hcremAt, hcLen⟩ ihI => ?_)
          c0_hstraight; refine wp_jnz_split' (fun hcltB => ?_) (fun hcgeB => ?_)
          · have hcLt : cIdx.toNat < dw.ctors.size := by
              have h1 := bv32_ult_true (by dsimp [Arg.val] at hcltB; exact hcltB)
              rwa [hncNat] at h1
            cases crem with
            | nil => simp at hcLen; omega
            | cons cw crest =>
              rcases dtCtorWire_step_props hmidLe.2 hnDt32 hcremAt with
                ⟨mid2, hfitC, _, hmid2Le, hpAdd1, _, _, _, hpNext, hcrestAt⟩
              c0_refine wp_call_rd_dt_at hRd32 hctx.2.1 hin0Fit hmIn0 rfl
                (idx := pCur.toNat + 1) (by dsimp [Arg.val]; exact hpAdd1) (by omega) ?_
              have hcSucc : (cIdx + (1 : Val i32)).toNat = cIdx.toNat + 1 :=
                bv32_succ_val_toNat (by omega)
              c0_done ihI (_, cIdx + (1 : Val i32), ()) (by dsimp only; rw [hcSucc]; omega)
                ⟨by change (pCur + (2 : Val i64) + _).toNat ≤ mid; rw [hpNext]; exact hmid2Le,
                 by rw [hcSucc]; omega, crest,
                 by change DtCtorsAt p.dt (pCur + (2 : Val i64) + _).toNat crest mid; rwa [hpNext],
                 by simp at hcLen; rw [hcSucc]; omega⟩
          · have hcGe : dw.ctors.size ≤ cIdx.toNat := by
              have h1 := bv32_ult_false (by dsimp [Arg.val] at hcgeB; exact hcgeB)
              rwa [hncNat] at h1
            cases crem with
            | cons _ _ => simp at hcLen; omega
            | nil => c0_done hJnext (pCur, ()) hcremAt.1.symm)
        (fun _ hJelse => ?_)
      refine wp_jnz_split' (fun hdsB => ?_) (fun _ => by c0_done hJelse)
      refine wp_jnz_split' (fun hncB => ?_) (fun _ => by c0_done hJelse)
      have hdsMatch : dw.sortId = wxnr.sortId := by
        have h1 := of_decide_eq_true (by dsimp [Arg.val] at hdsB; exact hdsB)
        rw [hdsidW, hxSortEq] at h1; exact UInt32.toBitVec_inj.mp h1
      have hncMatch : dw.ctors.size = clen.toNat := by
        have h1 := of_decide_eq_true (by dsimp [Arg.val] at hncB; exact hncB)
        rw [← hncNat, h1]
      c0_refine wp_loop_inv_same (ts := [i64, i32, i32])
        (fun (pCur, ok, cIdx, ()) =>
          pCur.toNat ≤ mid ∧ cIdx.toNat ≤ dw.ctors.size ∧
          (ok = 1#32 → ∀ j (_hj : j < cIdx.toNat) (hjSz : j < dw.ctors.size),
            ∃ (lc : UInt32) (lnr : NodeRec), lits[j]? = some lc ∧
              (⟨p, c⟩ : DagView).nodeRec? lc.toNat = some lnr ∧
              lnr.ar = .inline2 ∧ lnr.op = NodeOp.dtTester.toUInt16 ∧
              lnr.a0 = (dw.ctors[j]'hjSz).ctorSym ∧ lnr.a1 = wt0nr.a1) ∧
          ∃ crem : List DtCtorWire, dw.ctors.toList.drop cIdx.toNat = crem ∧
            DtCtorsAt p.dt pCur.toNat crem mid ∧ cIdx.toNat + crem.length = dw.ctors.size)
        (fun (_, _, cIdx, ()) => dw.ctors.size - cIdx.toNat)
        (fun JI hJI => by
          c0_done hJI (pos + (2 : Val i64), 1#32, 0#32, ())
            ⟨by rw [hposAdd2]; exact hmidLe.1, Nat.zero_le _,
             fun _ _ hj _ => absurd hj (Nat.not_lt_zero _),
             dw.ctors.toList, List.drop_zero, by rwa [hposAdd2], by simp⟩)
        (fun JI (pCur, ok, cIdx, ())
          ⟨hpLeMid, hcLe, hokInv, crem, hdropC, hcremAt, hcLen⟩ ihI => ?_)
      c0_hstraight; refine wp_jnz_split' (fun hcltB => ?_) (fun hcgeB => ?_)
      · have hcLt : cIdx.toNat < dw.ctors.size := by
          have h1 := bv32_ult_true (by dsimp [Arg.val] at hcltB; exact hcltB); rwa [hncNat] at h1
        cases crem with
        | nil => simp at hcLen; omega
        | cons cw crest =>
          obtain ⟨_, hctorEq⟩ := dtCtors_getElem_of_at (cw :: crest) pCur.toNat mid hcremAt
            dw.ctors cIdx.toNat hdropC cw crest rfl
          rcases dtCtorWire_step_props hmidLe.2 hnDt32 hcremAt with
            ⟨mid2, hfitC, _, hmid2Le, hpAdd1, hcw0, _, _, hpNext, hcrestAt⟩
          c0_refine wp_call_rd_dt_at hRd32 hctx.2.1 hin0Fit hmIn0 rfl (idx := pCur.toNat) rfl
            (by omega) ?_
          c0_refine wp_call_rd_dt_at hRd32 hctx.2.1 hin0Fit hmIn0 rfl
            (idx := pCur.toNat + 1) (by dsimp [Arg.val]; exact hpAdd1) (by omega) ?_
          have hcsymW : (p.dt[pCur.toNat]'(by omega)).toBitVec = cw.ctorSym.toBitVec := by rw [hcw0]
          have hcSucc : (cIdx + (1 : Val i32)).toNat = cIdx.toNat + 1 :=
            bv32_succ_val_toNat (by omega)
          let Plc : Tup Val [i32] → Prop := fun (lcW, ()) =>
            lcW.toNat < p.nodes.size + c.nodesX.size ∧
            lits[cIdx.toNat]? = some (UInt32.ofBitVec lcW)
          c0_refine wp_join_same (ts := [i32]) Plc
            (fun _ (lcW, ()) ⟨hlcLt, hlcAt⟩ => ?_) (fun _ hJlc => ?_)
          · (try dsimp only [Blocks.get])
            c0_refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl hlcLt rfl
              fun wlnr _ hwlnr hmLnr => ?_
            let lnr := rawNodeRec in0 cert lcW.toNat
            have hlnb := nodeRec_bounds_of_rawDagCtx hctx hlcLt hwlnr; dsimp only at hlnb
            rcases hlnb with ⟨_, _, _, _, hla0Eq, hla1Eq, _, hlopEq, hlarEq, _⟩
            rcases raw_op_ar_decode hlopEq hlarEq with ⟨hlExact, _, _⟩
            c0_refine wp_join_same (ts := [i32])
              (fun (ok', ()) => ok' = 1#32 → ok = 1#32 ∧ wlnr.ar = .inline2 ∧
                wlnr.op = NodeOp.dtTester.toUInt16 ∧ wlnr.a0 = cw.ctorSym ∧ wlnr.a1 = wt0nr.a1)
              (fun _ (ok', ()) hok' => by
                (try dsimp only [Blocks.get]); c0_hfast_nogrp_nobound
                refine ihI (_, ok', cIdx + (1 : Val i32), ())
                  (by dsimp only; rw [hcSucc]; omega)
                  ⟨by change (pCur + (2 : Val i64) + _).toNat ≤ mid; rw [hpNext]; exact hmid2Le,
                   by rw [hcSucc]; omega, fun h1 j hj hjSz => ?_, crest, ?_,
                   by change DtCtorsAt p.dt (pCur + (2 : Val i64) + _).toNat crest mid
                      rwa [hpNext],
                   by simp at hcLen; rw [hcSucc]; omega⟩
                · rw [hcSucc] at hj
                  rcases hok' h1 with ⟨hok1, hlAr, hlOp, hlA0, hlA1⟩
                  by_cases hjlt : j < cIdx.toNat
                  · exact hokInv hok1 j hjlt hjSz
                  · have hjEq : j = cIdx.toNat := by omega
                    subst hjEq
                    exact ⟨UInt32.ofBitVec lcW, wlnr, hlcAt, hwlnr, hlAr, hlOp,
                      by rw [hctorEq]; exact hlA0, hlA1⟩
                · rw [hcSucc]
                  have hltL : cIdx.toNat < dw.ctors.toList.length := by simpa using hcLt
                  have h1 := List.drop_eq_getElem_cons hltL; rw [hdropC] at h1
                  exact (List.cons.inj h1).2.symm)
              (fun Jok hJok => ?_)
            have hbadOk : wp Γ Q X (.jump Jok (Arg.imm 0, ())) m := by
              c0_hfast_nogrp_nobound; exact hJok (0#32, ()) (fun h => absurd h (by decide))
            step_load_refine lnr, hmLnr, wp_jnz_split' (fun _ => hbadOk) (fun hlTestB => ?_)
            have hlTest : wlnr.ar = .inline2 ∧ wlnr.op = NodeOp.dtTester.toUInt16 :=
              (hlExact NodeOp.dtTester.toUInt16 .inline2).mp
                (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hlTestB; exact hlTestB))
            step_load_refine lnr, hmLnr, wp_jnz_split' (fun _ => hbadOk) (fun hlA0B => ?_)
            have hlA0 : wlnr.a0 = cw.ctorSym := by
              have h1 := bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hlA0B; exact hlA0B)
              rw [hla0Eq, hcsymW] at h1; exact UInt32.toBitVec_inj.mp h1
            step_load_refine lnr, hmLnr, wp_jnz_split' (fun _ => hbadOk) (fun hlA1B => ?_)
            have hlA1 : wlnr.a1 = wt0nr.a1 := by
              have h1 := bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hlA1B; exact hlA1B)
              rw [hla1Eq, ht0a1Eq] at h1; exact UInt32.toBitVec_inj.mp h1
            c0_done hJok (ok, ()) (fun h1 => ⟨h1, hlTest.1, hlTest.2, hlA0, hlA1⟩)
          · refine wp_join0_same (¬ (clen = 2#32 ∧ carVal = 2#32))
              (fun _ hnotInl2 => ?_) (fun _ hJnotInl2 => ?_)
            · (try dsimp only [Blocks.get])
              refine wp_join_same (ts := [i32]) Plc
                (fun _ (lcW, ()) hlc => by
                  (try dsimp only [Blocks.get]); c0_hfast_nogrp_nobound; exact hJlc (lcW, ()) hlc)
                (fun _ hJlc2 => ?_)
              c0_refine wp_jnz_split' (fun hge2B => ?_) (fun hlt2B => by
                have hlt2 : clen.toNat < 2 := by
                  dsimp [Arg.val] at hlt2B; simpa [BitVec.ule] using hlt2B
                rcases hshape with ⟨hcl1, hlits1⟩ | ⟨hcl2, hcar2, _⟩ | ⟨hge2, _⟩
                · have hc0 : cIdx.toNat = 0 := by omega
                  c0_hfast_nogrp_nobound
                  refine hJlc2 (concl, ()) ⟨hconcl, ?_⟩; rw [hlits1, hc0]; simp; try rfl
                · exact absurd ⟨hcl2, hcar2⟩ hnotInl2
                · omega)
              have hge2 : 2 ≤ clen.toNat := by
                dsimp [Arg.val] at hge2B; simpa [BitVec.ule] using hge2B
              rcases hshape with ⟨hcl1, _⟩ | ⟨hcl2, hcar2, _⟩ |
                ⟨_, _, hclEqA1, _, _, hcpbEq, hpoolLe, hchildLt, hlitsPool⟩
              · rw [hcl1] at hge2; exact absurd hge2 (by decide)
              · exact absurd ⟨hcl2, hcar2⟩ hnotInl2
              · (try c0_hstraight); step_node_load cnr, hmCnr; c0_hstraight
                have hcLtA1 : cIdx.toNat < wcnr.a1.toNat := by
                  have : clen.toNat = wcnr.a1.toNat := by rw [hclEqA1]; rfl
                  omega
                refine wp_call_rd_pool_at hRd32 hctx hm hcpbEq (idx := wcnr.a0.toNat + cIdx.toNat)
                  ((bv64_sw_add_toNat _ _).trans (by rw [hca0Eq, UInt32.toNat_toBitVec]))
                  (by omega) ?_
                c0_hfast_nogrp_nobound
                rcases filterMap_range_pool_eq hpoolLe with ⟨_, hfmGet⟩
                have hlitsAt := (congrArg (fun xs : List UInt32 => xs[cIdx.toNat]?) hlitsPool).trans
                  (hfmGet cIdx.toNat hcLtA1)
                exact hJlc2 (_, ()) ⟨hchildLt cIdx.toNat hcLtA1 (by omega), by simpa using hlitsAt⟩
            · refine wp_jnz_split' (fun hcl2B => ?_) (fun hclNe2B => by
                c0_done hJnotInl2 fun ⟨h1, _⟩ =>
                  of_decide_eq_false (by dsimp [Arg.val] at hclNe2B; exact hclNe2B) h1)
              refine wp_jnz_split' (fun hcar2B => ?_) (fun hcarNe2B => by
                c0_done hJnotInl2 fun ⟨_, h2⟩ =>
                  of_decide_eq_false (by dsimp [Arg.val] at hcarNe2B; exact hcarNe2B) h2)
              have hcl2 : clen = 2#32 :=
                of_decide_eq_true (by dsimp [Arg.val] at hcl2B; exact hcl2B)
              have hcar2 : carVal = 2#32 :=
                of_decide_eq_true (by dsimp [Arg.val] at hcar2B; exact hcar2B)
              rcases hshape with ⟨hcl1, _⟩ | ⟨_, _, _, _, ha0LtN, ha1LtN, hlits2⟩ | ⟨_, hcarNe2, _⟩
              · rw [hcl1] at hcl2; cases hcl2
              · refine wp_join_same (ts := [i32]) Plc
                  (fun _ (lcW, ()) hlc => by
                    (try dsimp only [Blocks.get]); c0_hfast_nogrp_nobound; exact hJlc (lcW, ()) hlc)
                  (fun _ hJlcT => ?_)
                c0_refine wp_jnz_split'
                  (fun hc0B => by
                    have hc0 : cIdx = 0#32 :=
                      of_decide_eq_true (by dsimp [Arg.val] at hc0B; exact hc0B)
                    (try c0_hstraight); step_node_load cnr, hmCnr; c0_hfast_nogrp_nobound
                    rw [hca0Eq]
                    exact hJlcT (wcnr.a0.toBitVec, ()) ⟨ha0LtN, by rw [hlits2, hc0]; simp⟩)
                  (fun hcNzB => by
                    have hcNe0 : cIdx ≠ 0#32 :=
                      of_decide_eq_false (by dsimp [Arg.val] at hcNzB; exact hcNzB)
                    have hc1 : cIdx.toNat = 1 := by
                      have : cIdx.toNat ≠ 0 := fun hz => hcNe0 (BitVec.eq_of_toNat_eq hz)
                      have : dw.ctors.size = 2 := by rw [hncMatch, hcl2]; rfl
                      omega
                    (try c0_hstraight); step_node_load cnr, hmCnr; c0_hfast_nogrp_nobound
                    rw [hca1Eq]
                    exact hJlcT (wcnr.a1.toBitVec, ()) ⟨ha1LtN, by rw [hlits2, hc1]; simp⟩)
              · exact absurd hcar2 hcarNe2
      · have hcGe : dw.ctors.size ≤ cIdx.toNat := by
          have h1 := bv32_ult_false (by dsimp [Arg.val] at hcgeB; exact hcgeB); rwa [hncNat] at h1
        cases crem with
        | cons _ _ => simp at hcLen; omega
        | nil =>
          c0_refine wp_jnz_split'
            (fun hokB => by
              have hok1 : ok = 1#32 := of_decide_eq_true (by dsimp [Arg.val] at hokB; exact hokB)
              c0_hfast_nogrp_nobound; refine hQ 1#64 (Or.inr rfl) fun _ => ?_
              refine ⟨dts, dw, wt0nr.a1, wxnr, lits, hdec, hdwMem,
                by rwa [ht0a1Eq] at hwxnr, hdsMatch, hlitsLen.trans hncMatch.symm, ?_,
                fun j hj => hokInv hok1 j (by omega) hj⟩
              rcases hshape with ⟨hcl1, hlits1⟩ | ⟨hcl2, _, har2, hopO, _, _, hlits2⟩ |
                ⟨hge2, _, hclA1, harP, hopO, _, _, _, hlitsP⟩
              · exact Or.inl ⟨by rw [hncMatch, hcl1]; rfl, hlits1⟩
              · exact Or.inr ⟨wcnr, hwcnr, hopO,
                  Or.inl ⟨har2, by rw [hncMatch, hcl2]; rfl, hlits2⟩⟩
              · have ha1Sz : clen.toNat = wcnr.a1.toNat := by rw [hclA1]; rfl
                exact Or.inr ⟨wcnr, hwcnr, hopO,
                  Or.inr ⟨harP, by omega, hncMatch.trans ha1Sz, hlitsP⟩⟩)
            (fun _ => by c0_hfast_nogrp_nobound; exact hJnext (pCur, ()) hcremAt.1.symm)
  · (try c0_hstraight); step_node_load cnr, hmCnr; c0_hstraight
    refine wp_jnz_split'
      (fun _ => by
        c0_done hJshape (1#32, concl, 0#64, ())
          ⟨hconcl, [UInt32.ofNat concl.toNat], rfl, Or.inl ⟨rfl, rfl⟩⟩)
      (fun _ => ?_)
    refine wp_join_same (ts := [i32, i32, i64]) Pshape
      (fun _ (clen, t0, cpbase, ()) hxs => by
        (try dsimp only [Blocks.get]); c0_hfast_nogrp_nobound
        exact hJshape (clen, t0, cpbase, ()) hxs)
      (fun _ hJshape2 => ?_)
    refine wp_join0_same (¬ (wcnr.op = NodeOp.or.toUInt16 ∧ wcnr.ar = .inline2))
      (fun _ hnotOrInl2 => ?_) (fun _ hJorPool => ?_)
    · (try dsimp only [Blocks.get])
      c0_refine wp_jnz_split' (fun hcopB => ?_) (fun _ => by c0_done hret0)
      refine wp_jnz_split' (fun hcarB => ?_) (fun _ => by c0_done hret0)
      have hopO : wcnr.op = NodeOp.or.toUInt16 :=
        hcopOrIff.mp (of_decide_eq_true (by dsimp [Arg.val] at hcopB; exact hcopB))
      have harP : wcnr.ar = .pooled :=
        hcarValPoolIff.mp (of_decide_eq_true (by dsimp [Arg.val] at hcarB; exact hcarB))
      have hcarNe2 : carVal ≠ 2#32 := fun h2 => by
        have := hcarValInl2Iff.mp h2; rw [harP] at this; cases this
      (try c0_hstraight); step_node_load cnr, hmCnr
      c0_refine wp_jnz_split' (fun _ => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact hret0)
      rcases hcPoolB harP with ⟨hpoolLe, ⟨hopUpd, _⟩ | ⟨_, ha1Ge2, hchildLt⟩⟩
      · rw [hopO] at hopUpd; cases hopUpd
      · (try c0_hstraight); step_node_load cnr, hmCnr; (try c0_hstraight)
        refine wp_call_pool_base_ctx hPoolBase concl.toNat hctx hm rfl rfl rfl ?_
        step_load_refine cnr, hmCnr, wp_call_rd_pool_at hRd32 hctx hm rfl (idx := wcnr.a0.toNat)
          (by dsimp [Arg.val]; rw [bv32_setWidth64_toNat, hca0Eq, UInt32.toNat_toBitVec])
          (by omega) ?_
        c0_hfast_nogrp_nobound
        rcases filterMap_range_pool_eq hpoolLe with ⟨hfmLen, _⟩
        rw [hca1Eq]
        exact hJshape2 (wcnr.a1.toBitVec, _, _, ())
          ⟨Nat.lt_trans (hchildLt 0 (by omega) (by omega)) hconcl, _, hfmLen,
           Or.inr (Or.inr ⟨ha1Ge2, hcarNe2, rfl, harP, hopO, rfl, hpoolLe,
             fun j hj h0 => Nat.lt_trans (hchildLt j hj h0) hconcl, rfl⟩)⟩
    · refine wp_jnz_split' (fun hcopB => ?_) (fun hcopNeB => by
        c0_done hJorPool fun ⟨h1, _⟩ =>
          of_decide_eq_false (by dsimp [Arg.val] at hcopNeB; exact hcopNeB) (hcopOrIff.mpr h1))
      refine wp_jnz_split' (fun hcarB => ?_) (fun hcarNeB => by
        c0_done hJorPool fun ⟨_, h2⟩ =>
          of_decide_eq_false (by dsimp [Arg.val] at hcarNeB; exact hcarNeB) (hcarValInl2Iff.mpr h2))
      have hopO : wcnr.op = NodeOp.or.toUInt16 :=
        hcopOrIff.mp (of_decide_eq_true (by dsimp [Arg.val] at hcopB; exact hcopB))
      have har2 : wcnr.ar = .inline2 :=
        hcarValInl2Iff.mp (of_decide_eq_true (by dsimp [Arg.val] at hcarB; exact hcarB))
      rcases hcInl2B har2 with ⟨hopT, _⟩ | ⟨_, ha0LtC, ha1LtC⟩
      · rw [hopO] at hopT; cases hopT
      · (try c0_hstraight); step_node_load cnr, hmCnr; c0_hfast_nogrp_nobound; rw [hca0Eq]
        exact hJshape2 (2#32, wcnr.a0.toBitVec, 0#64, ())
          ⟨Nat.lt_trans ha0LtC hconcl, [wcnr.a0, wcnr.a1], rfl,
           Or.inr (Or.inl ⟨rfl, hcarValInl2Iff.mpr har2, har2, hopO,
             Nat.lt_trans ha0LtC hconcl, Nat.lt_trans ha1LtC hconcl, rfl⟩)⟩

/-! ## 4. `cpc_check_dt_core` WP Proof (`dtClash`, `dtInjective`, `dtCollapse*`, `dtConsEq`) -/

section DtCore

variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
  (hDtOff : Γ.Has "cpc_prob_dt_off" cpcProbDtOffSpec)
  (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
  (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
  (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
  (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
  (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec)
  (hBin : Γ.Has "cpc_bin_children" cpcBinChildrenSpec)
  (hFindCtor : Γ.Has "cpc_dt_find_ctor" cpcDtFindCtorSpec)
  (hFindPair : Γ.Has "cpc_dt_find_pair" cpcDtFindPairSpec)
  (hTermCtor : Γ.Has "cpc_dt_term_ctor" cpcDtTermCtorSpec)
  {in0Ptr certPtr : BitVec 64} {opc concl : BitVec 32}
  {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
  {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
  {allNodes : Array ValidNodeInfo} {R : Mem 64 → Prop}
  (hctx : RawDagCtx .fullDtQuant in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
  (hconcl : concl.toNat < p.nodes.size + c.nodesX.size)
  (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
  (hQ : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
    (r = 1#64 → DagDtCoreOk ⟨p, c⟩ (UInt16.ofNat opc.toNat) concl.toNat) → Q (r, ()) m)

include hAddr hSpack hUnwrap hFindPair hTermCtor hctx hconcl hm hQ in
private theorem cpc_check_dt_core_clash (hopc : opc = 0x00D2#32) :
    Func.wp Γ cpc_check_dt_core_body (in0Ptr, certPtr, opc, concl, ()) m Q X := by
  subst hopc
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  unfold Func.wp cpc_check_dt_core_body
  c0_refine wp_jnz_split' (fun _ => ?_) (fun hne => by exfalso; dsimp [Arg.val] at hne; cases hne)
  refine wp_call_unwrap_not_ctx hUnwrap hctx hm rfl rfl hconcl rfl fun eqW _ heqSome => ?_
  step_guard0 hret0, heqNzB
  rcases heqSome (of_decide_eq_false (by dsimp [Arg.val] at heqNzB; exact heqNzB)) with
    ⟨eqTid, heqUnw, heqNe, heqBv, heqLt⟩
  subst heqBv
  refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl heqLt rfl fun wenr _ hwenr hmEnr => ?_
  let enr := rawNodeRec in0 cert eqTid.toNat
  have henb := nodeRec_bounds_of_rawDagCtx hctx heqLt hwenr; dsimp only at henb
  rcases henb with ⟨_, _, _, _, hea0Eq, hea1Eq, _, heopEq, hearEq, _, _, _, heInl2B, _⟩
  rcases raw_op_ar_decode heopEq hearEq with ⟨heExact, _, _⟩
  step_load_guard0 enr, hmEnr, hret0, heqOpB
  have heEq : wenr.ar = .inline2 ∧ wenr.op = NodeOp.eq.toUInt16 :=
    (heExact NodeOp.eq.toUInt16 .inline2).mp
      (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at heqOpB; exact heqOpB))
  have ht12Lt : wenr.a0.toNat < p.nodes.size + c.nodesX.size ∧
      wenr.a1.toNat < p.nodes.size + c.nodesX.size := by
    rcases heInl2B heEq.1 with ⟨hT, _⟩ | ⟨_, h0, h1⟩
    · rw [heEq.2] at hT; cases hT
    · exact ⟨Nat.lt_trans h0 heqLt, Nat.lt_trans h1 heqLt⟩
  iterate 2 ((try c0_hstraight); step_node_load enr, hmEnr)
  c0_refine wp_call_spack_ctx hSpack hctx hm rfl rfl ht12Lt.1
    (by dsimp [Arg.val]; rw [hea0Eq]; rfl) fun hspDt => ?_
  step_guard0 hret0, hdtTagB
  rcases hspDt (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hdtTagB; exact hdtTagB)) with
    ⟨dtId, hdtSort⟩
  refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl ht12Lt.1
    (by dsimp [Arg.val]; rw [hea0Eq]; rfl) fun wnr1 _ hwnr1 hmNr1 => ?_
  let nr1 := rawNodeRec in0 cert wenr.a0.toNat
  have hn1b := nodeRec_bounds_of_rawDagCtx hctx ht12Lt.1 hwnr1; dsimp only at hn1b
  have hn1SortEq : nr1.sort_id = wnr1.sortId.toBitVec := hn1b.2.2.2.2.2.2.1
  c0_refine wp_call_term_ctor_ctx hTermCtor hctx hm rfl rfl ht12Lt.1
    (by dsimp [Arg.val]; rw [hea0Eq]; rfl) fun c1W hc1Ok => ?_
  c0_refine wp_call_term_ctor_ctx hTermCtor hctx hm rfl rfl ht12Lt.2
    (by dsimp [Arg.val]; rw [hea1Eq]; rfl) fun c2W hc2Ok => ?_
  step_guard0 hret0, hc1NzB; step_guard0 hret0, hc2NzB; step_guard0 hret0, hcNeB
  rcases hc1Ok (of_decide_eq_false (by dsimp [Arg.val] at hc1NzB; exact hc1NzB)) with
    ⟨c1, hc1At, hc1Bv⟩
  rcases hc2Ok (of_decide_eq_false (by dsimp [Arg.val] at hc2NzB; exact hc2NzB)) with
    ⟨c2, hc2At, hc2Bv⟩
  have hc12Ne : c1 ≠ c2 := fun he =>
    of_decide_eq_false (by dsimp [Arg.val] at hcNeB; exact hcNeB) (by rw [hc1Bv, hc2Bv, he])
  step_load_refine nr1, hmNr1, wp_call_find_pair_ctx hFindPair hctx hm rfl fun r hr01 hrOk => ?_
  c0_hfast_nogrp_nobound
  refine hQ r hr01 fun h1 => ?_
  have hrP := hrOk h1; dsimp only [Arg.val] at hrP; rw [hn1SortEq, hc1Bv, hc2Bv] at hrP
  unfold DagDtCoreOk
  rw [show StepOp.ofUInt16? (UInt16.ofNat (0x00D2#32 : BitVec 32).toNat) = some .dtClash from rfl]
  exact ⟨eqTid, c1, c2, wenr, wnr1, dtId, heqUnw, heqNe, hwenr, heEq.1, heEq.2, hdtSort, hwnr1,
    hc1At, hc2At, hc12Ne, hrP⟩

include hAddr hSpack hRd32 hPoolBase hUnwrap hBin hFindCtor hctx hconcl hm hQ in
private theorem cpc_check_dt_core_inj (hopc : opc = 0x00D1#32) :
    Func.wp Γ cpc_check_dt_core_body (in0Ptr, certPtr, opc, concl, ()) m Q X := by
  subst hopc
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  unfold Func.wp cpc_check_dt_core_body
  c0_refine wp_jnz_split' (fun he => by exfalso; dsimp [Arg.val] at he; cases he) (fun _ => ?_)
  c0_refine wp_jnz_split' (fun _ => ?_) (fun hne => by exfalso; dsimp [Arg.val] at hne; cases hne)
  refine wp_call_bin_children_or_ctx hBin hctx hm rfl rfl hconcl rfl rfl fun l01W hl01Ok => ?_
  step_guard0 hret0, hl01GoodB
  rcases hl01Ok (of_decide_eq_false (by dsimp [Arg.val] at hl01GoodB; exact hl01GoodB)) with
    ⟨l0, l1, hbinOr, hlo0, hhi1, hl0Lt, hl1Lt⟩
  c0_refine wp_call_unwrap_not_ctx hUnwrap hctx hm rfl rfl hl0Lt
    (by dsimp [Arg.val]; rw [hlo0]; rfl) fun eqTopW _ heqTopOk => ?_
  step_guard0 hret0, heqTopNzB
  rcases heqTopOk (of_decide_eq_false (by dsimp [Arg.val] at heqTopNzB; exact heqTopNzB)) with
    ⟨eqTop, heqTopUnw, heqTopNe, heqTopBv, heqTopLt⟩
  subst heqTopBv
  refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl heqTopLt rfl fun wtnr _ hwtnr hmTnr => ?_
  c0_refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl hl1Lt
    (by dsimp [Arg.val]; exact (congrArg BitVec.toNat hhi1).trans (UInt32.toNat_toBitVec l1))
    fun wanr _ hwanr hmAnr => ?_
  let tnr := rawNodeRec in0 cert eqTop.toNat; let anr := rawNodeRec in0 cert l1.toNat
  have htnb := nodeRec_bounds_of_rawDagCtx hctx heqTopLt hwtnr; dsimp only at htnb
  have hanb := nodeRec_bounds_of_rawDagCtx hctx hl1Lt hwanr; dsimp only at hanb
  rcases htnb with ⟨_, _, _, _, hta0Eq, hta1Eq, _, htopEq, htarEq, _, _, _, htInl2B, _⟩
  rcases hanb with ⟨_, _, _, _, haa0Eq, haa1Eq, _, haopEq, haarEq, _⟩
  rcases raw_op_ar_decode htopEq htarEq with ⟨htExact, _, _⟩
  rcases raw_op_ar_decode haopEq haarEq with ⟨haExact, _, _⟩
  step_load_guard0 tnr, hmTnr, hret0, htEqB; step_load_guard0 anr, hmAnr, hret0, haEqB
  have htEq : wtnr.ar = .inline2 ∧ wtnr.op = NodeOp.eq.toUInt16 :=
    (htExact NodeOp.eq.toUInt16 .inline2).mp
      (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at htEqB; exact htEqB))
  have haEq : wanr.ar = .inline2 ∧ wanr.op = NodeOp.eq.toUInt16 :=
    (haExact NodeOp.eq.toUInt16 .inline2).mp
      (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at haEqB; exact haEqB))
  have ht12Lt : wtnr.a0.toNat < p.nodes.size + c.nodesX.size ∧
      wtnr.a1.toNat < p.nodes.size + c.nodesX.size := by
    rcases htInl2B htEq.1 with ⟨hT, _⟩ | ⟨_, h0, h1⟩
    · rw [htEq.2] at hT; cases hT
    · exact ⟨Nat.lt_trans h0 heqTopLt, Nat.lt_trans h1 heqTopLt⟩
  iterate 2 ((try c0_hstraight); step_node_load tnr, hmTnr)
  c0_refine wp_call_spack_ctx hSpack hctx hm rfl rfl ht12Lt.1
    (by dsimp [Arg.val]; rw [hta0Eq]; rfl) fun hspDt => ?_
  step_guard0 hret0, hdtTagB
  rcases hspDt (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hdtTagB; exact hdtTagB)) with
    ⟨dtId, hdtSort⟩
  refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl ht12Lt.1
    (by dsimp [Arg.val]; rw [hta0Eq]; rfl) fun wr1 _ hwr1 hmR1 => ?_
  c0_refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl ht12Lt.2
    (by dsimp [Arg.val]; rw [hta1Eq]; rfl) fun wr2 _ hwr2 hmR2 => ?_
  let r1 := rawNodeRec in0 cert wtnr.a0.toNat; let r2 := rawNodeRec in0 cert wtnr.a1.toNat
  have hr1b := nodeRec_bounds_of_rawDagCtx hctx ht12Lt.1 hwr1; dsimp only at hr1b
  have hr2b := nodeRec_bounds_of_rawDagCtx hctx ht12Lt.2 hwr2; dsimp only at hr2b
  rcases hr1b with ⟨_, _, _, _, hr1a0Eq, hr1a1Eq, hr1sEq, hr1opEq, hr1arEq, _, _, _, _, _, _, _,
    hr1AppB⟩
  rcases hr2b with ⟨_, _, _, _, hr2a0Eq, hr2a1Eq, _, hr2opEq, hr2arEq, _, _, _, _, _, _, _, hr2AppB⟩
  rcases raw_op_ar_decode hr1opEq hr1arEq with ⟨hr1Exact, _, _⟩
  rcases raw_op_ar_decode hr2opEq hr2arEq with ⟨hr2Exact, _, _⟩
  step_load_guard0 r1, hmR1, hret0, hr1AppOkB; step_load_guard0 r2, hmR2, hret0, hr2AppOkB
  (try c0_hstraight); step_node_load r1, hmR1; step_load_guard0 r2, hmR2, hret0, ha1SameB
  step_load_guard0 r1, hmR1, hret0, _ha1GeB
  have hr1App : wr1.ar = .symApp ∧ wr1.op = NodeOp.symApp.toUInt16 :=
    (hr1Exact NodeOp.symApp.toUInt16 .symApp).mp
      (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hr1AppOkB; exact hr1AppOkB))
  have hr2App : wr2.ar = .symApp ∧ wr2.op = NodeOp.symApp.toUInt16 :=
    (hr2Exact NodeOp.symApp.toUInt16 .symApp).mp
      (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hr2AppOkB; exact hr2AppOkB))
  have hr12A1 : wr1.a1 = wr2.a1 := by
    have h1 := bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at ha1SameB; exact ha1SameB)
    rw [hr1a1Eq, hr2a1Eq] at h1; exact UInt32.toBitVec_inj.mp h1
  rcases hr1AppB hr1App.1 with ⟨_, ha1Ge2, hp1Le, _⟩
  rcases hr2AppB hr2App.1 with ⟨_, _, hp2Le, _⟩
  refine wp_call_pool_base_ctx hPoolBase wtnr.a0.toNat hctx hm rfl rfl
    (by dsimp [Arg.val]; rw [hta0Eq, UInt32.toNat_toBitVec]) ?_
  c0_refine wp_call_pool_base_ctx hPoolBase wtnr.a1.toNat hctx hm rfl rfl
    (by dsimp [Arg.val]; rw [hta1Eq, UInt32.toNat_toBitVec]) ?_
  step_load_refine r1, hmR1, wp_call_rd_pool_at hRd32 hctx hm rfl (idx := wr1.a0.toNat)
    (by dsimp [Arg.val]; rw [bv32_setWidth64_toNat, hr1a0Eq, UInt32.toNat_toBitVec]) (by omega) ?_
  step_load_refine r2, hmR2, wp_call_rd_pool_at hRd32 hctx hm rfl (idx := wr2.a0.toNat)
    (by dsimp [Arg.val]; rw [bv32_setWidth64_toNat, hr2a0Eq, UInt32.toNat_toBitVec])
    (by have := congrArg UInt32.toNat hr12A1; omega) ?_
  step_guard0 hret0, hcsSameB
  let csym := ((⟨p, c⟩ : DagView).poolForNode wtnr.a0.toNat)[wr1.a0.toNat]'(by omega)
  have hcsEq2 : ((⟨p, c⟩ : DagView).poolForNode wtnr.a1.toNat)[wr2.a0.toNat]'(by omega) = csym :=
    UInt32.toBitVec_inj.mp
      (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hcsSameB; exact hcsSameB)).symm
  step_load_refine r1, hmR1, wp_call_find_ctor_ctx hFindCtor hctx hm rfl fun fcR hfcOk => ?_
  step_guard0 hret0, hfcNzB
  rcases hfcOk (of_decide_eq_false (by dsimp [Arg.val] at hfcNzB; exact hfcNzB)) with
    ⟨_, cw, hfcFound⟩
  dsimp only [Arg.val] at hfcFound; rw [hr1sEq] at hfcFound
  c0_refine wp_loop_inv_same (ts := [i32])
    (fun (kW, ()) => 1 ≤ kW.toNat ∧ kW.toNat ≤ wr1.a1.toNat)
    (fun (kW, ()) => wr1.a1.toNat - kW.toNat)
    (fun J hJ => by
      c0_hfast_nogrp_nobound; exact hJ (1#32, ()) ⟨by decide, show 1 ≤ wr1.a1.toNat by omega⟩)
    (fun J (kW, ()) ⟨hk1, hkLe⟩ ih => ?_)
  (try c0_hstraight); step_node_load r1, hmR1
  c0_refine wp_jnz_split' (fun hkLtB => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact hret0)
  have hkLt : kW.toNat < wr1.a1.toNat := by
    have h1 := bv32_ult_true (by dsimp [Arg.val] at hkLtB; exact hkLtB); rwa [hr1a1Eq] at h1
  have hkSucc : (kW + (1 : Val i32)).toNat = kW.toNat + 1 := by
    have := wr1.a1.toBitVec.isLt
    exact bv32_succ_val_toNat (by change wr1.a1.toNat < 2 ^ 32 at this; omega)
  refine wp_join0_same_unit
    (fun _ => by
      (try dsimp only [Blocks.get]); c0_hfast_nogrp_nobound
      exact ih (kW + (1 : Val i32), ()) (by dsimp only; rw [hkSucc]; omega)
        ⟨by rw [hkSucc]; omega, by rw [hkSucc]; omega⟩)
    (fun _ hJstep => ?_)
  step_load_refine r1, hmR1, wp_call_rd_pool_at hRd32 hctx hm rfl (idx := wr1.a0.toNat + kW.toNat)
    ((bv64_sw_add_toNat _ _).trans (by rw [hr1a0Eq, UInt32.toNat_toBitVec])) (by omega) ?_
  step_load_refine anr, hmAnr,
    wp_jnz_split' (fun hm1B => ?_) (fun _ => by c0_done hJstep)
  (try c0_hstraight); step_node_load r2, hmR2; c0_hstraight
  have hp2kLt : wr2.a0.toNat + kW.toNat < ((⟨p, c⟩ : DagView).poolForNode wtnr.a1.toNat).size := by
    have := congrArg UInt32.toNat hr12A1; omega
  refine wp_call_rd_pool_at hRd32 hctx hm rfl (idx := wr2.a0.toNat + kW.toNat)
    ((bv64_sw_add_toNat _ _).trans (by rw [hr2a0Eq, UInt32.toNat_toBitVec])) hp2kLt ?_
  step_load_refine anr, hmAnr,
    wp_jnz_split' (fun hm2B => ?_) (fun _ => by c0_done hJstep)
  have hm1Eq :
      ((⟨p, c⟩ : DagView).poolForNode wtnr.a0.toNat)[wr1.a0.toNat + kW.toNat]'(by omega) =
        wanr.a0 := by
    have h1 := of_decide_eq_true (by dsimp [Arg.val] at hm1B; exact hm1B)
    rw [haa0Eq] at h1; exact UInt32.toBitVec_inj.mp h1
  have hm2Eq :
      ((⟨p, c⟩ : DagView).poolForNode wtnr.a1.toNat)[wr2.a0.toNat + kW.toNat]'hp2kLt =
        wanr.a1 := by
    have h1 := of_decide_eq_true (by dsimp [Arg.val] at hm2B; exact hm2B)
    rw [haa1Eq] at h1; exact UInt32.toBitVec_inj.mp h1
  c0_hfast_nogrp_nobound; refine hQ 1#64 (Or.inr rfl) fun _ => ?_
  unfold DagDtCoreOk
  rw [show StepOp.ofUInt16? (UInt16.ofNat (0x00D1#32 : BitVec 32).toNat) =
    some .dtInjective from rfl]
  exact ⟨l0, l1, eqTop, csym, wtnr, wanr, wr1, wr2, dtId, fcR.toNat - 1, kW.toNat, cw,
    hbinOr, heqTopUnw, heqTopNe, hwtnr, hwanr, htEq.1, htEq.2, haEq.1, haEq.2,
    hdtSort, hwr1, hwr2, hr1App.1, hr1App.2, hr2App.1, hr2App.2, hr12A1, ha1Ge2,
    Array.getElem?_eq_getElem (by omega),
    (Array.getElem?_eq_getElem (by omega)).trans (congrArg some hcsEq2),
    hfcFound, hk1, hkLt,
    (Array.getElem?_eq_getElem (by omega)).trans (congrArg some hm1Eq),
    (Array.getElem?_eq_getElem hp2kLt).trans (congrArg some hm2Eq)⟩

include hDtOff hAddr hSpack hRd32 hPoolBase hFindCtor hctx hconcl hm hQ in
private theorem cpc_check_dt_core_sel (hopc : opc = 0x00D3#32) :
    Func.wp Γ cpc_check_dt_core_body (in0Ptr, certPtr, opc, concl, ()) m Q X := by
  subst hopc; have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hmIn0 : (bytes in0Ptr in0 ⋆ (bytes certPtr cert ⋆ R)) m := sep_cast hm (by ac_rfl)
  unfold Func.wp cpc_check_dt_core_body
  c0_refine wp_jnz_split' (fun he => by exfalso; dsimp [Arg.val] at he; cases he) (fun _ => ?_)
  c0_refine wp_jnz_split' (fun he => by exfalso; dsimp [Arg.val] at he; cases he) (fun _ => ?_)
  c0_refine wp_jnz_split' (fun _ => ?_) (fun hne => by exfalso; dsimp [Arg.val] at hne; cases hne)
  refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl hconcl rfl fun wenr _ hwenr hmEnr => ?_
  let enr := rawNodeRec in0 cert concl.toNat
  have henb := nodeRec_bounds_of_rawDagCtx hctx hconcl hwenr; dsimp only at henb
  rcases henb with ⟨_, _, _, _, hea0Eq, hea1Eq, _, heopEq, hearEq, _, _, _, heInl2B, _⟩
  rcases raw_op_ar_decode heopEq hearEq with ⟨heExact, _, _⟩
  step_load_guard0 enr, hmEnr, hret0, heEqB
  have heEq : wenr.ar = .inline2 ∧ wenr.op = NodeOp.eq.toUInt16 :=
    (heExact NodeOp.eq.toUInt16 .inline2).mp
      (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at heEqB; exact heEqB))
  have hlhsLt : wenr.a0.toNat < p.nodes.size + c.nodesX.size := by
    rcases heInl2B heEq.1 with ⟨hT, _⟩ | ⟨_, h0, _⟩
    · rw [heEq.2] at hT; cases hT
    · exact Nat.lt_trans h0 hconcl
  step_load_refine enr, hmEnr, wp_call_node_addr_ctx hAddr hctx hm rfl rfl hlhsLt
    (by dsimp [Arg.val]; rw [hea0Eq]; rfl) fun wlnr _ hwlnr hmLnr => ?_
  let lnr := rawNodeRec in0 cert wenr.a0.toNat
  have hlnb := nodeRec_bounds_of_rawDagCtx hctx hlhsLt hwlnr; dsimp only at hlnb
  rcases hlnb with ⟨_, _, _, _, hla0Eq, hla1Eq, _, hlopEq, hlarEq, _, _, _, _, _, _, _, hlAppB⟩
  rcases raw_op_ar_decode hlopEq hlarEq with ⟨hlExact, _, _⟩
  step_load_guard0 lnr, hmLnr, hret0, hlAppOkB; step_load_guard0 lnr, hmLnr, hret0, hlA1B
  have hlApp : wlnr.ar = .symApp ∧ wlnr.op = NodeOp.symApp.toUInt16 :=
    (hlExact NodeOp.symApp.toUInt16 .symApp).mp
      (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hlAppOkB; exact hlAppOkB))
  have hlA1Eq2 : wlnr.a1 = 2 := by
    have h1 := bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hlA1B; exact hlA1B)
    rw [hla1Eq] at h1; exact UInt32.toBitVec_inj.mp h1
  rcases hlAppB hlApp.1 with ⟨_, _, hlpLe, hlChildren⟩
  have hlp2 : wlnr.a0.toNat + 2 ≤ ((⟨p, c⟩ : DagView).poolForNode wenr.a0.toNat).size := by
    have : wlnr.a1.toNat = 2 := by rw [hlA1Eq2]; rfl
    omega
  step_load_refine enr, hmEnr, wp_call_pool_base_ctx hPoolBase wenr.a0.toNat hctx hm rfl rfl
    (by dsimp [Arg.val]; rw [hea0Eq, UInt32.toNat_toBitVec]) ?_
  step_load_refine lnr, hmLnr, wp_call_rd_pool_at hRd32 hctx hm rfl (idx := wlnr.a0.toNat)
    (by dsimp [Arg.val]; rw [bv32_setWidth64_toNat, hla0Eq, UInt32.toNat_toBitVec]) (by omega) ?_
  step_load_refine lnr, hmLnr, wp_call_rd_pool_at hRd32 hctx hm rfl (idx := wlnr.a0.toNat + 1)
    ((bv64_sw_add1_toNat _).trans (by rw [hla0Eq, UInt32.toNat_toBitVec])) (by omega) ?_
  let selSym := ((⟨p, c⟩ : DagView).poolForNode wenr.a0.toNat)[wlnr.a0.toNat]'(by omega)
  let appTid := ((⟨p, c⟩ : DagView).poolForNode wenr.a0.toNat)[wlnr.a0.toNat + 1]'(by omega)
  have happLt : appTid.toNat < p.nodes.size + c.nodesX.size :=
    Nat.lt_trans ((hlChildren (by omega)).2 0 (by rw [hlA1Eq2]; decide) (by omega)) hlhsLt
  c0_refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl happLt rfl fun wanr _ hwanr hmAnr => ?_
  let anr := rawNodeRec in0 cert appTid.toNat
  have hanb := nodeRec_bounds_of_rawDagCtx hctx happLt hwanr; dsimp only at hanb
  rcases hanb with ⟨_, _, _, _, haa0Eq, haa1Eq, hasEq, haopEq, haarEq, _, _, _, _, _, _, _, haAppB⟩
  rcases raw_op_ar_decode haopEq haarEq with ⟨haExact, _, _⟩
  step_load_guard0 anr, hmAnr, hret0, haAppOkB; step_load_guard0 anr, hmAnr, hret0, _haGeB
  have haApp : wanr.ar = .symApp ∧ wanr.op = NodeOp.symApp.toUInt16 :=
    (haExact NodeOp.symApp.toUInt16 .symApp).mp
      (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at haAppOkB; exact haAppOkB))
  rcases haAppB haApp.1 with ⟨_, haGe2, hapLe, _⟩
  c0_refine wp_call_spack_ctx hSpack hctx hm rfl rfl happLt rfl fun hspDt => ?_
  step_guard0 hret0, hdtTagB
  rcases hspDt (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hdtTagB; exact hdtTagB)) with
    ⟨dtId, hdtSort⟩
  refine wp_call_pool_base_ctx hPoolBase appTid.toNat hctx hm rfl rfl
    (UInt32.toNat_toBitVec appTid) ?_
  step_load_refine anr, hmAnr, wp_call_rd_pool_at hRd32 hctx hm rfl (idx := wanr.a0.toNat)
    (by dsimp [Arg.val]; rw [bv32_setWidth64_toNat, haa0Eq, UInt32.toNat_toBitVec]) (by omega) ?_
  let csym := ((⟨p, c⟩ : DagView).poolForNode appTid.toNat)[wanr.a0.toNat]'(by omega)
  step_load_refine anr, hmAnr, wp_call_find_ctor_ctx hFindCtor hctx hm rfl fun selPos1 hspOk => ?_
  step_guard0 hret0, hspNzB
  rcases hspOk (of_decide_eq_false (by dsimp [Arg.val] at hspNzB; exact hspNzB)) with
    ⟨hspGe1, cw, hfound⟩
  dsimp only [Arg.val] at hfound; rw [hasEq] at hfound
  rcases rawDtCtorFound_sel_props (in0Ptr := in0Ptr) hctx.2.1 hspGe1 hfound with
    ⟨_, _, _, hnsLtMax, _, hsub2, hltM1, hnsVal, hselsGet⟩
  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hDtOff
  refine ⟨2#64, in0, bytes certPtr cert ⋆ R,
    rawProbFramedMode2_of_rawProbFramed hctx.1.1, hctx.1.2.1, hmIn0, ?_⟩
  c0_refine wp_call_rd_dt_at hRd32 hctx.2.1 hctx.1.2.1 hmIn0 rfl
    (idx := selPos1.toNat - 1 - 1) (by dsimp [Arg.val]; exact hsub2) hltM1 ?_
  c0_refine wp_loop_inv_same (ts := [i32])
    (fun (jW, ()) => jW.toNat ≤ cw.selSyms.size) (fun (jW, ()) => cw.selSyms.size - jW.toNat)
    (fun J hJ => by c0_hfast_nogrp_nobound; exact hJ (0#32, ()) (Nat.zero_le _))
    (fun J (jW, ()) _ ih => ?_)
  c0_refine wp_jnz_split' (fun hjNsB => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact hret0)
  have hjLtNs : jW.toNat < cw.selSyms.size := by
    have h1 := bv32_ult_true (by dsimp [Arg.val] at hjNsB; exact hjNsB); rwa [hnsVal] at h1
  have hjSucc : (jW + 1#32).toNat = jW.toNat + 1 := bv32_succ_toNat (by omega)
  have hjSuccV : (jW + (1 : Val i32)).toNat = jW.toNat + 1 := hjSucc
  (try c0_hstraight); step_node_load anr, hmAnr
  c0_refine wp_jnz_split' (fun hjA1B => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact hret0)
  have hj1LtA1 : jW.toNat + 1 < wanr.a1.toNat := by
    have h1 := bv32_ult_true (by dsimp [Arg.val] at hjA1B; exact hjA1B)
    rw [hjSucc, haa1Eq, UInt32.toNat_toBitVec] at h1; exact h1
  rcases hselsGet jW.toNat hjLtNs with ⟨hselAddJ, hdtSelJ⟩
  have hjBvEq : BitVec.ofNat 32 jW.toNat = jW :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt jW.isLt])
  rw [hjBvEq] at hselAddJ
  refine wp_join0_same_unit
    (fun _ => by
      (try dsimp only [Blocks.get]); c0_hfast_nogrp_nobound
      exact ih (jW + (1 : Val i32), ()) (by dsimp only; rw [hjSuccV]; omega)
        (by dsimp only; rw [hjSuccV]; omega))
    (fun _ hJstep => ?_)
  c0_refine wp_call_rd_dt_at hRd32 hctx.2.1 hctx.1.2.1 hmIn0 rfl
    (idx := selPos1.toNat - 1 + jW.toNat) (by dsimp [Arg.val]; exact hselAddJ) (by omega) ?_
  c0_refine wp_jnz_split' (fun hselMatchB => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact hJstep)
  step_load_refine anr, hmAnr,
    wp_call_rd_pool_at hRd32 hctx hm rfl (idx := wanr.a0.toNat + 1 + jW.toNat)
      ((bv64_sw_add1_add_toNat _ _).trans (by rw [haa0Eq, UInt32.toNat_toBitVec])) (by omega) ?_
  step_load_refine enr, hmEnr,
    wp_jnz_split' (fun hrhsMatchB => ?_) (fun _ => by c0_done hJstep)
  have hselEq : cw.selSyms[jW.toNat]'hjLtNs = selSym := by
    have h1 := of_decide_eq_true (by dsimp [Arg.val] at hselMatchB; exact hselMatchB)
    rw [hdtSelJ] at h1; exact UInt32.toBitVec_inj.mp h1
  have hrhsEq :
      ((⟨p, c⟩ : DagView).poolForNode appTid.toNat)[wanr.a0.toNat + 1 + jW.toNat]'(by omega) =
        wenr.a1 := by
    have h1 := of_decide_eq_true (by dsimp [Arg.val] at hrhsMatchB; exact hrhsMatchB)
    rw [hea1Eq] at h1; exact UInt32.toBitVec_inj.mp h1
  c0_hfast_nogrp_nobound; refine hQ 1#64 (Or.inr rfl) fun _ => ?_
  unfold DagDtCoreOk
  rw [show StepOp.ofUInt16? (UInt16.ofNat (0x00D3#32 : BitVec 32).toNat) =
    some .dtCollapseSelector from rfl]
  exact ⟨wenr, wlnr, wanr, selSym, appTid, csym, dtId, selPos1.toNat - 1, jW.toNat, cw,
    hwenr, heEq.1, heEq.2, hwlnr, hlApp.1, hlApp.2, hlA1Eq2,
    Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem (by omega),
    hwanr, haApp.1, haApp.2, haGe2, hdtSort, Array.getElem?_eq_getElem (by omega),
    hfound, hjLtNs, hj1LtA1,
    (Array.getElem?_eq_getElem hjLtNs).trans (congrArg some hselEq),
    (Array.getElem?_eq_getElem (by omega)).trans (congrArg some hrhsEq)⟩

include hAddr hSpack hUnwrap hFindCtor hFindPair hTermCtor hctx hconcl hm hQ in
private theorem cpc_check_dt_core_test (hopc : opc = 0x00D4#32) :
    Func.wp Γ cpc_check_dt_core_body (in0Ptr, certPtr, opc, concl, ()) m Q X := by
  subst hopc; have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  unfold Func.wp cpc_check_dt_core_body
  c0_refine wp_jnz_split' (fun he => by exfalso; dsimp [Arg.val] at he; cases he) (fun _ => ?_)
  c0_refine wp_jnz_split' (fun he => by exfalso; dsimp [Arg.val] at he; cases he) (fun _ => ?_)
  c0_refine wp_jnz_split' (fun he => by exfalso; dsimp [Arg.val] at he; cases he) (fun _ => ?_)
  c0_refine wp_jnz_split' (fun _ => ?_) (fun hne => by exfalso; dsimp [Arg.val] at hne; cases hne)
  refine wp_call_unwrap_not_ctx hUnwrap hctx hm rfl rfl hconcl rfl fun innerW _ hSome => ?_
  c0_refine wp_join_same (ts := [i32])
    (fun (isNegW, ()) => (isNegW = 0#32 ∧ innerW = 0xFFFFFFFF#32) ∨
      (isNegW = 1#32 ∧ ∃ inner : UInt32,
        dagUnwrapNot? ⟨p, c⟩ concl.toNat = some inner ∧ inner ≠ noneId ∧
        innerW = inner.toBitVec ∧ inner.toNat < p.nodes.size + c.nodesX.size))
    (fun _ (isNegW, ()) hisNeg => ?_)
    (fun _ hJneg => by
      refine wp_jnz_split'
        (fun hnzB => by
          c0_done hJneg (1#32, ()) (Or.inr ⟨rfl,
            hSome (of_decide_eq_true (by dsimp [Arg.val] at hnzB; exact hnzB))⟩))
        (fun hzB => by
          c0_done hJneg (0#32, ()) (Or.inl ⟨rfl,
            bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hzB; exact hzB)⟩)))
  (try dsimp only [Blocks.get])
  c0_refine wp_join_same (ts := [i32])
    (fun (testW, ()) => testW.toNat < p.nodes.size + c.nodesX.size ∧
      ((isNegW = 0#32 ∧ testW = concl) ∨ (isNegW = 1#32 ∧ ∃ inner : UInt32,
        dagUnwrapNot? ⟨p, c⟩ concl.toNat = some inner ∧ inner ≠ noneId ∧ testW = inner.toBitVec)))
    (fun _ (testW, ()) ⟨htestLt, htestCases⟩ => ?_)
    (fun _ hJtest => by
      refine wp_jnz_split'
        (fun h1B => by
          have h1 : isNegW = 1#32 := of_decide_eq_true (by dsimp [Arg.val] at h1B; exact h1B)
          rcases hisNeg with ⟨h0, _⟩ | ⟨_, inner, hu, hne, hbv, hlt⟩
          · rw [h0] at h1; cases h1
          · c0_hfast_nogrp_nobound
            exact hJtest (innerW, ()) ⟨by rwa [hbv], Or.inr ⟨h1, inner, hu, hne, hbv⟩⟩)
        (fun hne1B => by
          have hne1 : isNegW ≠ 1#32 := of_decide_eq_false (by dsimp [Arg.val] at hne1B; exact hne1B)
          rcases hisNeg with ⟨h0, _⟩ | ⟨h1, _⟩
          · c0_hfast_nogrp_nobound; exact hJtest (concl, ()) ⟨hconcl, Or.inl ⟨h0, rfl⟩⟩
          · exact absurd h1 hne1))
  (try dsimp only [Blocks.get])
  c0_refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl htestLt rfl fun wtnr _ hwtnr hmTnr => ?_
  let tnr := rawNodeRec in0 cert testW.toNat
  have htnb := nodeRec_bounds_of_rawDagCtx hctx htestLt hwtnr; dsimp only at htnb
  rcases htnb with ⟨_, _, _, _, hta0Eq, hta1Eq, _, htopEq, htarEq, _, _, _, htInl2B, _⟩
  rcases raw_op_ar_decode htopEq htarEq with ⟨htExact, _, _⟩
  step_load_guard0 tnr, hmTnr, hret0, htOkB
  have htTest : wtnr.ar = .inline2 ∧ wtnr.op = NodeOp.dtTester.toUInt16 :=
    (htExact NodeOp.dtTester.toUInt16 .inline2).mp
      (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at htOkB; exact htOkB))
  have hargLt : wtnr.a1.toNat < p.nodes.size + c.nodesX.size := by
    rcases htInl2B htTest.1 with ⟨_, _, _, h1⟩ | ⟨hne, _⟩
    · exact Nat.lt_trans h1 htestLt
    · exact absurd htTest.2 hne
  iterate 2 ((try c0_hstraight); step_node_load tnr, hmTnr)
  c0_refine wp_call_spack_ctx hSpack hctx hm rfl rfl hargLt
    (by dsimp [Arg.val]; rw [hta1Eq]; rfl) fun hspDt => ?_
  step_guard0 hret0, hdtTagB
  rcases hspDt (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hdtTagB; exact hdtTagB)) with
    ⟨dtId, hdtSort⟩
  refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl hargLt
    (by dsimp [Arg.val]; rw [hta1Eq]; rfl) fun wanr _ hwanr hmAnr => ?_
  let anr := rawNodeRec in0 cert wtnr.a1.toNat
  have hanb := nodeRec_bounds_of_rawDagCtx hctx hargLt hwanr; dsimp only at hanb
  have haSortEq : anr.sort_id = wanr.sortId.toBitVec := hanb.2.2.2.2.2.2.1
  c0_refine wp_call_term_ctor_ctx hTermCtor hctx hm rfl rfl hargLt
    (by dsimp [Arg.val]; rw [hta1Eq]; rfl) fun gotW hgotOk => ?_
  step_guard0 hret0, hgotNzB
  rcases hgotOk (of_decide_eq_false (by dsimp [Arg.val] at hgotNzB; exact hgotNzB)) with
    ⟨gotC, hgotAt, hgotBv⟩
  refine wp_jnz_split' (fun hisPosB => ?_) (fun hisNegB => ?_)
  · have hisNeg0 : isNegW = 0#32 := of_decide_eq_true (by dsimp [Arg.val] at hisPosB; exact hisPosB)
    have htestConcl : testW = concl := by
      rcases htestCases with ⟨_, he⟩ | ⟨h1, _⟩
      · exact he
      · rw [hisNeg0] at h1; cases h1
    step_guard0 hret0, hwcEqB
    have hwcEq : wtnr.a0 = gotC := by
      have h1 := bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hwcEqB; exact hwcEqB)
      rw [hta0Eq, hgotBv] at h1; exact UInt32.toBitVec_inj.mp h1
    refine wp_join_same (ts := [i64])
      (fun (rc, ()) => (rc = 0#64 ∨ rc = 1#64) ∧
        (rc = 1#64 → ∃ off cw, RawDtCtorFound p wanr.sortId wtnr.a0 off cw))
      (fun _ (rc, ()) ⟨hrc01, hrcOk⟩ => by
        (try dsimp only [Blocks.get]); c0_hfast_nogrp_nobound
        refine hQ rc hrc01 fun h1 => ?_
        rcases hrcOk h1 with ⟨off, cw, hfound⟩
        unfold DagDtCoreOk
        rw [show StepOp.ofUInt16? (UInt16.ofNat (0x00D4#32 : BitVec 32).toNat) =
          some .dtCollapseTester from rfl]
        refine ⟨false, UInt32.ofNat concl.toNat, gotC, wtnr, wanr, dtId,
          Or.inl ⟨rfl, rfl⟩, ?_, htTest.1, htTest.2, hdtSort, hwanr, hgotAt,
          by simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨hwcEq, off, cw, hfound⟩⟩
        have huEq : (UInt32.ofNat concl.toNat).toNat = testW.toNat := by
          rw [htestConcl, UInt32.toNat_ofNat', Nat.mod_eq_of_lt concl.isLt]
        rwa [huEq])
      (fun _ hJrc => ?_)
    step_load_refine anr, hmAnr, wp_call_find_ctor_ctx hFindCtor hctx hm rfl fun fcR hfcOk => ?_
    c0_refine wp_jnz_split'
      (fun hnzB => by
        rcases hfcOk (of_decide_eq_true (by dsimp [Arg.val] at hnzB; exact hnzB)) with
          ⟨_, cw, hfound⟩
        dsimp only [Arg.val] at hfound; rw [haSortEq, hta0Eq] at hfound; c0_hfast_nogrp_nobound
        exact hJrc (1#64, ()) ⟨Or.inr rfl, fun _ => ⟨fcR.toNat - 1, cw, hfound⟩⟩)
      (fun _ => by
        c0_done hJrc (0#64, ()) ⟨Or.inl rfl, fun h => absurd h (by decide)⟩)
  · have hne0 : isNegW ≠ 0#32 := of_decide_eq_false (by dsimp [Arg.val] at hisNegB; exact hisNegB)
    rcases htestCases with ⟨h0, _⟩ | ⟨_, inner, hUnw, hNe, htestBv⟩
    · exact absurd h0 hne0
    · step_guard0 hret0, hwcNeB
      have hwcNe : wtnr.a0 ≠ gotC := fun he =>
        of_decide_eq_false (by dsimp [Arg.val] at hwcNeB; exact hwcNeB)
          (by rw [hta0Eq, hgotBv, he])
      step_load_refine anr, hmAnr, wp_call_find_pair_ctx hFindPair hctx hm rfl fun r hr01 hrOk => ?_
      c0_hfast_nogrp_nobound; refine hQ r hr01 fun h1 => ?_
      have hrP := hrOk h1; dsimp only [Arg.val] at hrP; rw [haSortEq, hta0Eq, hgotBv] at hrP
      unfold DagDtCoreOk
      rw [show StepOp.ofUInt16? (UInt16.ofNat (0x00D4#32 : BitVec 32).toNat) =
        some .dtCollapseTester from rfl]
      exact ⟨true, inner, gotC, wtnr, wanr, dtId, Or.inr ⟨rfl, hUnw, hNe⟩,
        by rwa [htestBv] at hwtnr, htTest.1, htTest.2, hdtSort, hwanr, hgotAt,
        by simp only [↓reduceIte]; exact ⟨hwcNe, hrP⟩⟩

include hDtOff hAddr hRd32 hPoolBase hUnwrap hBin hFindCtor hctx hconcl hm hQ in
private theorem cpc_check_dt_core_cons_eq (hopc : opc = 0x00D8#32) :
    Func.wp Γ cpc_check_dt_core_body (in0Ptr, certPtr, opc, concl, ()) m Q X := by
  subst hopc; have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hmIn0 : (bytes in0Ptr in0 ⋆ (bytes certPtr cert ⋆ R)) m := sep_cast hm (by ac_rfl)
  unfold Func.wp cpc_check_dt_core_body
  c0_refine wp_jnz_split' (fun he => by exfalso; dsimp [Arg.val] at he; cases he) (fun _ => ?_)
  c0_refine wp_jnz_split' (fun he => by exfalso; dsimp [Arg.val] at he; cases he) (fun _ => ?_)
  c0_refine wp_jnz_split' (fun he => by exfalso; dsimp [Arg.val] at he; cases he) (fun _ => ?_)
  c0_refine wp_jnz_split' (fun he => by exfalso; dsimp [Arg.val] at he; cases he) (fun _ => ?_)
  c0_refine wp_jnz_split' (fun _ => ?_) (fun hne => by exfalso; dsimp [Arg.val] at hne; cases hne)
  refine wp_call_bin_children_or_ctx hBin hctx hm rfl rfl hconcl rfl rfl fun l01W hl01Ok => ?_
  step_guard0 hret0, hl01GoodB
  rcases hl01Ok (of_decide_eq_false (by dsimp [Arg.val] at hl01GoodB; exact hl01GoodB)) with
    ⟨l0, l1, hbinOr, hlo0, hhi1, hl0Lt, hl1Lt⟩
  c0_refine wp_call_unwrap_not_ctx hUnwrap hctx hm rfl rfl hl0Lt
    (by dsimp [Arg.val]; rw [hlo0]; rfl) fun testW _ htestOk => ?_
  step_guard0 hret0, htestNzB
  rcases htestOk (of_decide_eq_false (by dsimp [Arg.val] at htestNzB; exact htestNzB)) with
    ⟨testTid, htestUnw, htestNe, htestBv, htestLt⟩
  subst htestBv
  refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl htestLt rfl fun wtnr _ hwtnr hmTnr => ?_
  let tnr := rawNodeRec in0 cert testTid.toNat
  have htnb := nodeRec_bounds_of_rawDagCtx hctx htestLt hwtnr; dsimp only at htnb
  rcases htnb with ⟨_, _, _, _, hta0Eq, hta1Eq, _, htopEq, htarEq, _, _, _, htInl2B, _⟩
  rcases raw_op_ar_decode htopEq htarEq with ⟨htExact, _, _⟩
  step_load_guard0 tnr, hmTnr, hret0, htOkB
  have htTest : wtnr.ar = .inline2 ∧ wtnr.op = NodeOp.dtTester.toUInt16 :=
    (htExact NodeOp.dtTester.toUInt16 .inline2).mp
      (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at htOkB; exact htOkB))
  have hxLt : wtnr.a1.toNat < p.nodes.size + c.nodesX.size := by
    rcases htInl2B htTest.1 with ⟨_, _, _, h1⟩ | ⟨hne, _⟩
    · exact Nat.lt_trans h1 htestLt
    · exact absurd htTest.2 hne
  iterate 2 ((try c0_hstraight); step_node_load tnr, hmTnr)
  c0_refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl hl1Lt
    (by dsimp [Arg.val]; exact (congrArg BitVec.toNat hhi1).trans (UInt32.toNat_toBitVec l1))
    fun wenr _ hwenr hmEnr => ?_
  let enr := rawNodeRec in0 cert l1.toNat
  have henb := nodeRec_bounds_of_rawDagCtx hctx hl1Lt hwenr; dsimp only at henb
  rcases henb with ⟨_, _, _, _, hea0Eq, hea1Eq, _, heopEq, hearEq, _, _, _, heInl2B, _⟩
  rcases raw_op_ar_decode heopEq hearEq with ⟨heExact, _, _⟩
  step_load_guard0 enr, hmEnr, hret0, heEqB; step_load_guard0 enr, hmEnr, hret0, heA0B
  have heEq : wenr.ar = .inline2 ∧ wenr.op = NodeOp.eq.toUInt16 :=
    (heExact NodeOp.eq.toUInt16 .inline2).mp
      (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at heEqB; exact heEqB))
  have heA0Eq : wenr.a0 = wtnr.a1 := by
    have h1 := bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at heA0B; exact heA0B)
    rw [hea0Eq, hta1Eq] at h1; exact UInt32.toBitVec_inj.mp h1
  have hrhsLt : wenr.a1.toNat < p.nodes.size + c.nodesX.size := by
    rcases heInl2B heEq.1 with ⟨hT, _⟩ | ⟨_, _, h1⟩
    · rw [heEq.2] at hT; cases hT
    · exact Nat.lt_trans h1 hl1Lt
  step_load_refine enr, hmEnr, wp_call_node_addr_ctx hAddr hctx hm rfl rfl hxLt
    (by dsimp [Arg.val]; rw [hta1Eq]; rfl) fun wxnr _ hwxnr hmXnr => ?_
  let xnr := rawNodeRec in0 cert wtnr.a1.toNat
  have hxnb := nodeRec_bounds_of_rawDagCtx hctx hxLt hwxnr; dsimp only at hxnb
  have hxSortEq : xnr.sort_id = wxnr.sortId.toBitVec := hxnb.2.2.2.2.2.2.1
  step_load_refine xnr, hmXnr, wp_call_find_ctor_ctx hFindCtor hctx hm rfl fun selPos1 hspOk => ?_
  step_guard0 hret0, hspNzB
  rcases hspOk (of_decide_eq_false (by dsimp [Arg.val] at hspNzB; exact hspNzB)) with
    ⟨hspGe1, cw, hfound⟩
  dsimp only [Arg.val] at hfound; rw [hxSortEq, hta0Eq] at hfound
  rcases rawDtCtorFound_sel_props (in0Ptr := in0Ptr) hctx.2.1 hspGe1 hfound with
    ⟨_, _, _, hnsLtMax, _, hsub2, hltM1, hnsVal, hselsGet⟩
  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hDtOff
  refine ⟨2#64, in0, bytes certPtr cert ⋆ R,
    rawProbFramedMode2_of_rawProbFramed hctx.1.1, hctx.1.2.1, hmIn0, ?_⟩
  c0_refine wp_call_rd_dt_at hRd32 hctx.2.1 hctx.1.2.1 hmIn0 rfl
    (idx := selPos1.toNat - 1 - 1) (by dsimp [Arg.val]; exact hsub2) hltM1 ?_
  c0_refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl hrhsLt
    (by dsimp [Arg.val]; rw [hea1Eq]; rfl) fun wrnr _ hwrnr hmRnr => ?_
  let rnr := rawNodeRec in0 cert wenr.a1.toNat
  have hrnb := nodeRec_bounds_of_rawDagCtx hctx hrhsLt hwrnr; dsimp only at hrnb
  rcases hrnb with ⟨_, _, _, _, hra0Eq, hra1Eq, _, hropEq, hrarEq, _, _, _, _, _, _, _, hrAppB⟩
  rcases raw_op_ar_decode hropEq hrarEq with ⟨hrExact, _, _⟩
  c0_hstraight; refine wp_jnz_split' (fun hns0B => ?_) (fun hnsNzB => ?_)
  · have hns0 : cw.selSyms.size = 0 := by
      have h1 := of_decide_eq_true (by dsimp [Arg.val] at hns0B; exact hns0B)
      rw [← hnsVal, h1]; rfl
    refine wp_join_same (ts := [i64])
      (fun (rc, ()) => (rc = 0#64 ∨ rc = 1#64) ∧
        (rc = 1#64 → wrnr.ar = .symRef ∧ wrnr.op = NodeOp.symRef.toUInt16 ∧
          wrnr.a0 = wtnr.a0 ∧ wrnr.a1 = 0))
      (fun _ (rc, ()) ⟨hrc01, hrcOk⟩ => by
        (try dsimp only [Blocks.get]); c0_hfast_nogrp_nobound
        refine hQ rc hrc01 fun h1 => ?_
        rcases hrcOk h1 with ⟨hrAr, hrOp, hrA0, hrA1⟩
        unfold DagDtCoreOk
        rw [show StepOp.ofUInt16? (UInt16.ofNat (0x00D8#32 : BitVec 32).toNat) =
          some .dtConsEq from rfl]
        exact ⟨l0, l1, testTid, wtnr, wenr, wxnr, wrnr, selPos1.toNat - 1, cw,
          hbinOr, htestUnw, htestNe, hwtnr, htTest.1, htTest.2, hwenr, heEq.1, heEq.2, heA0Eq,
          hwxnr, hfound, hwrnr, Or.inl ⟨hns0, hrAr, hrOp, hrA0, hrA1⟩⟩)
      (fun Jrc hJrc => ?_)
    have hfail0 : wp Γ Q X (.jump Jrc (Arg.imm 0, ())) m := by
      c0_hfast_nogrp_nobound; exact hJrc (0#64, ()) ⟨Or.inl rfl, fun h => absurd h (by decide)⟩
    step_load_refine rnr, hmRnr, wp_jnz_split' (fun hrRefB => ?_) (fun _ => hfail0)
    step_load_refine rnr, hmRnr, wp_jnz_split' (fun hrA0B => ?_) (fun _ => hfail0)
    step_load_refine rnr, hmRnr, wp_jnz_split' (fun hrA1B => ?_) (fun _ => hfail0)
    have hrRef : wrnr.ar = .symRef ∧ wrnr.op = NodeOp.symRef.toUInt16 :=
      (hrExact NodeOp.symRef.toUInt16 .symRef).mp
        (of_decide_eq_true (by dsimp [Arg.val] at hrRefB; exact hrRefB))
    have hrA0 : wrnr.a0 = wtnr.a0 := by
      have h1 := of_decide_eq_true (by dsimp [Arg.val] at hrA0B; exact hrA0B)
      rw [hra0Eq, hta0Eq] at h1; exact UInt32.toBitVec_inj.mp h1
    have hrA1 : wrnr.a1 = 0 := by
      have h1 := of_decide_eq_true (by dsimp [Arg.val] at hrA1B; exact hrA1B)
      rw [hra1Eq] at h1; exact UInt32.toBitVec_inj.mp h1
    c0_done hJrc (1#64, ()) ⟨Or.inr rfl, fun _ => ⟨hrRef.1, hrRef.2, hrA0, hrA1⟩⟩
  · have hnsPos : 0 < cw.selSyms.size := by
      have hne0 := of_decide_eq_false (by dsimp [Arg.val] at hnsNzB; exact hnsNzB)
      have : cw.selSyms.size ≠ 0 := fun hz =>
        hne0 (BitVec.eq_of_toNat_eq (by rw [hnsVal, hz]; rfl))
      omega
    step_load_guard0 rnr, hmRnr, hret0, hrAppOkB; step_load_guard0 rnr, hmRnr, hret0, hrA1B
    have hrApp : wrnr.ar = .symApp ∧ wrnr.op = NodeOp.symApp.toUInt16 :=
      (hrExact NodeOp.symApp.toUInt16 .symApp).mp
        (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hrAppOkB; exact hrAppOkB))
    have hrA1Sz : wrnr.a1.toNat = cw.selSyms.size + 1 := by
      have h1 := congrArg BitVec.toNat
        (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hrA1B; exact hrA1B))
      rw [bv32_setWidth64_toNat, hra1Eq, UInt32.toNat_toBitVec, bv64_add1_toNat (by
        rw [bv32_setWidth64_toNat, hnsVal]; omega), bv32_setWidth64_toNat, hnsVal] at h1
      exact h1
    rcases hrAppB hrApp.1 with ⟨_, _, hrpLe, hrChildren⟩
    c0_refine wp_call_pool_base_ctx hPoolBase wenr.a1.toNat hctx hm rfl rfl
      (by dsimp [Arg.val]; rw [hea1Eq, UInt32.toNat_toBitVec]) ?_
    step_load_refine rnr, hmRnr, wp_call_rd_pool_at hRd32 hctx hm rfl (idx := wrnr.a0.toNat)
      (by dsimp [Arg.val]; rw [bv32_setWidth64_toNat, hra0Eq, UInt32.toNat_toBitVec]) (by omega) ?_
    step_guard0 hret0, hrCsB
    have hrCsym :
        ((⟨p, c⟩ : DagView).poolForNode wenr.a1.toNat)[wrnr.a0.toNat]'(by omega) = wtnr.a0 := by
      have h1 := bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hrCsB; exact hrCsB)
      rw [hta0Eq] at h1; exact UInt32.toBitVec_inj.mp h1
    c0_refine wp_loop_inv_same (ts := [i32])
      (fun (jW, ()) => jW.toNat ≤ cw.selSyms.size ∧ ∀ i < jW.toNat,
        ∃ (argI : UInt32) (inr : NodeRec),
          ((⟨p, c⟩ : DagView).poolForNode wenr.a1.toNat)[wrnr.a0.toNat + 1 + i]? = some argI ∧
          (⟨p, c⟩ : DagView).nodeRec? argI.toNat = some inr ∧
          inr.ar = .symApp ∧ inr.op = NodeOp.symApp.toUInt16 ∧ inr.a1 = 2 ∧
          ((⟨p, c⟩ : DagView).poolForNode argI.toNat)[inr.a0.toNat]? = cw.selSyms[i]? ∧
          ((⟨p, c⟩ : DagView).poolForNode argI.toNat)[inr.a0.toNat + 1]? = some wtnr.a1)
      (fun (jW, ()) => cw.selSyms.size - jW.toNat)
      (fun J hJ => by
        c0_done hJ (0#32, ()) ⟨Nat.zero_le _, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩)
      (fun J (jW, ()) ⟨hjLe, hjInv⟩ ih => ?_)
    c0_hstraight; refine wp_jnz_split' (fun hjLtB => ?_) (fun hjGeB => ?_)
    · have hjLtNs : jW.toNat < cw.selSyms.size := by
        have h1 := bv32_ult_true (by dsimp [Arg.val] at hjLtB; exact hjLtB); rwa [hnsVal] at h1
      have hjSucc : (jW + (1 : Val i32)).toNat = jW.toNat + 1 := bv32_succ_val_toNat (by omega)
      step_load_refine rnr, hmRnr,
        wp_call_rd_pool_at hRd32 hctx hm rfl (idx := wrnr.a0.toNat + 1 + jW.toNat)
          ((bv64_sw_add1_add_toNat _ _).trans (by rw [hra0Eq, UInt32.toNat_toBitVec]))
          (by omega) ?_
      let argJ :=
        ((⟨p, c⟩ : DagView).poolForNode wenr.a1.toNat)[wrnr.a0.toNat + 1 + jW.toNat]'(by omega)
      have hargJLt : argJ.toNat < p.nodes.size + c.nodesX.size :=
        Nat.lt_trans ((hrChildren (by omega)).2 jW.toNat (by omega) (by omega)) hrhsLt
      c0_refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl hargJLt rfl fun wjnr _ hwjnr hmJnr => ?_
      let jnr := rawNodeRec in0 cert argJ.toNat
      have hjnb := nodeRec_bounds_of_rawDagCtx hctx hargJLt hwjnr; dsimp only at hjnb
      rcases hjnb with ⟨_, _, _, _, hja0Eq, hja1Eq, _, hjopEq, hjarEq, _, _, _, _, _, _, _, hjAppB⟩
      rcases raw_op_ar_decode hjopEq hjarEq with ⟨hjExact, _, _⟩
      step_load_guard0 jnr, hmJnr, hret0, hjAppOkB; step_load_guard0 jnr, hmJnr, hret0, hjA1B
      have hjApp : wjnr.ar = .symApp ∧ wjnr.op = NodeOp.symApp.toUInt16 :=
        (hjExact NodeOp.symApp.toUInt16 .symApp).mp
          (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hjAppOkB; exact hjAppOkB))
      have hjA1Eq2 : wjnr.a1 = 2 := by
        have h1 := bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hjA1B; exact hjA1B)
        rw [hja1Eq] at h1; exact UInt32.toBitVec_inj.mp h1
      rcases hjAppB hjApp.1 with ⟨_, _, hjpLe, _⟩
      have hjp2 : wjnr.a0.toNat + 2 ≤ ((⟨p, c⟩ : DagView).poolForNode argJ.toNat).size := by
        have : wjnr.a1.toNat = 2 := by rw [hjA1Eq2]; rfl
        omega
      c0_refine wp_call_pool_base_ctx hPoolBase argJ.toNat hctx hm rfl rfl
        (UInt32.toNat_toBitVec argJ) ?_
      step_load_refine jnr, hmJnr, wp_call_rd_pool_at hRd32 hctx hm rfl (idx := wjnr.a0.toNat)
        (by dsimp [Arg.val]; rw [bv32_setWidth64_toNat, hja0Eq, UInt32.toNat_toBitVec])
        (by omega) ?_
      rcases hselsGet jW.toNat hjLtNs with ⟨hselAddJ, hdtSelJ⟩
      have hjBvEq : BitVec.ofNat 32 jW.toNat = jW :=
        BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt jW.isLt])
      rw [hjBvEq] at hselAddJ
      c0_refine wp_call_rd_dt_at hRd32 hctx.2.1 hctx.1.2.1 hmIn0 rfl
        (idx := selPos1.toNat - 1 + jW.toNat) (by dsimp [Arg.val]; exact hselAddJ) (by omega) ?_
      step_guard0 hret0, hjselB
      step_load_refine jnr, hmJnr, wp_call_rd_pool_at hRd32 hctx hm rfl (idx := wjnr.a0.toNat + 1)
        ((bv64_sw_add1_toNat _).trans (by rw [hja0Eq, UInt32.toNat_toBitVec])) (by omega) ?_
      step_guard0 hret0, hjxB
      have hjselEq :
          ((⟨p, c⟩ : DagView).poolForNode argJ.toNat)[wjnr.a0.toNat]'(by omega) =
            (cw.selSyms[jW.toNat]'hjLtNs) := by
        have h1 := bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hjselB; exact hjselB)
        rw [hdtSelJ] at h1; exact UInt32.toBitVec_inj.mp h1
      have hjxEq :
          ((⟨p, c⟩ : DagView).poolForNode argJ.toNat)[wjnr.a0.toNat + 1]'(by omega) = wtnr.a1 := by
        have h1 := bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hjxB; exact hjxB)
        rw [hta1Eq] at h1; exact UInt32.toBitVec_inj.mp h1
      c0_hfast_nogrp_nobound
      refine ih (jW + (1 : Val i32), ()) (by dsimp only; rw [hjSucc]; omega)
        ⟨by rw [hjSucc]; omega, fun i hi => ?_⟩
      rw [hjSucc] at hi
      by_cases hilt : i < jW.toNat
      · exact hjInv i hilt
      · have hiEq : i = jW.toNat := by omega
        subst hiEq
        exact ⟨argJ, wjnr, Array.getElem?_eq_getElem (by omega), hwjnr, hjApp.1, hjApp.2, hjA1Eq2,
          (Array.getElem?_eq_getElem (by omega)).trans
            ((congrArg some hjselEq).trans (Array.getElem?_eq_getElem hjLtNs).symm),
          (Array.getElem?_eq_getElem (by omega)).trans (congrArg some hjxEq)⟩
    · have hjGe : cw.selSyms.size ≤ jW.toNat := by
        have h1 := bv32_ult_false (by dsimp [Arg.val] at hjGeB; exact hjGeB); rwa [hnsVal] at h1
      c0_hfast_nogrp_nobound; refine hQ 1#64 (Or.inr rfl) fun _ => ?_
      unfold DagDtCoreOk
      rw [show StepOp.ofUInt16? (UInt16.ofNat (0x00D8#32 : BitVec 32).toNat) =
        some .dtConsEq from rfl]
      exact ⟨l0, l1, testTid, wtnr, wenr, wxnr, wrnr, selPos1.toNat - 1, cw,
        hbinOr, htestUnw, htestNe, hwtnr, htTest.1, htTest.2, hwenr, heEq.1, heEq.2, heA0Eq,
        hwxnr, hfound, hwrnr, Or.inr ⟨hnsPos, hrApp.1, hrApp.2, hrA1Sz,
          (Array.getElem?_eq_getElem (by omega)).trans (congrArg some hrCsym),
          fun j hj => hjInv j (by omega)⟩⟩

end DtCore

public theorem cpc_check_dt_core_wp (Γ : Env)
    (hDtOff : Γ.Has "cpc_prob_dt_off" cpcProbDtOffSpec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec)
    (hBin : Γ.Has "cpc_bin_children" cpcBinChildrenSpec)
    (hFindCtor : Γ.Has "cpc_dt_find_ctor" cpcDtFindCtorSpec)
    (hFindPair : Γ.Has "cpc_dt_find_pair" cpcDtFindPairSpec)
    (hTermCtor : Γ.Has "cpc_dt_term_ctor" cpcDtTermCtorSpec) :
    ∀ xs m Q X, cpcCheckDtCoreSpec xs m Q X → Func.wp Γ cpc_check_dt_core_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, opc, concl, ⟨⟩⟩ m Q X
    ⟨in0, cert, p, rom, c, allSorts, allSyms, allNodes, R, hctx, hconcl, _hopc16, hm, hQ⟩
  by_cases hD2 : opc = 0x00D2#32
  · exact cpc_check_dt_core_clash hAddr hSpack hUnwrap hFindPair hTermCtor hctx hconcl hm hQ hD2
  by_cases hD1 : opc = 0x00D1#32
  · exact cpc_check_dt_core_inj hAddr hSpack hRd32 hPoolBase hUnwrap hBin hFindCtor
      hctx hconcl hm hQ hD1
  by_cases hD3 : opc = 0x00D3#32
  · exact cpc_check_dt_core_sel hDtOff hAddr hSpack hRd32 hPoolBase hFindCtor hctx hconcl hm hQ hD3
  by_cases hD4 : opc = 0x00D4#32
  · exact cpc_check_dt_core_test hAddr hSpack hUnwrap hFindCtor hFindPair hTermCtor
      hctx hconcl hm hQ hD4
  by_cases hD8 : opc = 0x00D8#32
  · exact cpc_check_dt_core_cons_eq hDtOff hAddr hRd32 hPoolBase hUnwrap hBin hFindCtor
      hctx hconcl hm hQ hD8
  unfold Func.wp cpc_check_dt_core_body
  c0_refine wp_jnz_split' (fun he => absurd (of_decide_eq_true (by dsimp [Arg.val] at he; exact he))
    hD2) (fun _ => ?_)
  c0_refine wp_jnz_split' (fun he => absurd (of_decide_eq_true (by dsimp [Arg.val] at he; exact he))
    hD1) (fun _ => ?_)
  c0_refine wp_jnz_split' (fun he => absurd (of_decide_eq_true (by dsimp [Arg.val] at he; exact he))
    hD3) (fun _ => ?_)
  c0_refine wp_jnz_split' (fun he => absurd (of_decide_eq_true (by dsimp [Arg.val] at he; exact he))
    hD4) (fun _ => ?_)
  c0_refine wp_jnz_split' (fun he => absurd (of_decide_eq_true (by dsimp [Arg.val] at he; exact he))
    hD8) (fun _ => ?_)
  c0_done hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))

/-! ## 5. `cpc_check_dt_cycle` WP Proof -/

public theorem cpc_check_dt_cycle_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec)
    (hFindCtor : Γ.Has "cpc_dt_find_ctor" cpcDtFindCtorSpec) :
    ∀ xs m Q X, cpcCheckDtCycleSpec xs m Q X → Func.wp Γ cpc_check_dt_cycle_body xs m Q X := by
  rintro ⟨workPtr, stepBase, pos, concl, ⟨⟩⟩ m Q X
    ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, stepIdx, ws, s, premTerms, F, hstepBase, hconclEq, hact, hm, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  rcases hact with ⟨hctx, _, _, hstEq, _, _, _, _, hstepLtH, hsAt, hposEnc, _, hconclLtH, _⟩
  have hinv := rawDagCtx_inv hctx
  have htotNodesEq : p.header.nNodes.toNat + c.header.nNodesX.toNat =
      p.nodes.size + c.nodesX.size := by
    rw [hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hnNodesLtNone : p.nodes.size + c.nodesX.size < noneId.toNat := by
    have hdagC := hctx.1.2.2; simp only [↓reduceIte] at hdagC
    rw [← htotNodesEq, hinv.2.2.1, hinv.2.2.2.1]; exact hdagC.2.2.2.2
  have hconclLt : concl.toNat < p.nodes.size + c.nodesX.size := by
    rw [hconclEq]; change s.header.concl.toNat < _; omega
  have hstepLtA : stepIdx < c.steps.size := by
    rw [hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hstepLtH
  have hsEqGet : c.steps[stepIdx]'hstepLtA = s :=
    Option.some.inj ((Array.getElem?_eq_getElem hstepLtA).symm.trans hsAt)
  have hdrop : c.steps.toList.drop stepIdx = s :: c.steps.toList.drop (stepIdx + 1) := by
    have hltL : stepIdx < c.steps.toList.length := by simpa using hstepLtA
    simpa [Array.getElem_toList, hsEqGet] using List.drop_eq_getElem_cons hltL
  rw [hdrop] at hposEnc
  rcases cert_step_at_pos_of_decodeCert hctx.2.2.1 hdrop hposEnc with
    ⟨_, _, hpremSz, hargSz, hstepMod4, hstepBnd, hnextLe, hhdrMatch, _, hargAt, _⟩
  let stepOff := c.header.layout.stepOff; let stepWordOff := stepOff / 4
  let sh := stepHdrAt cert (stepOff + 4 * pos.toNat)
  have hshFields := stepHdr_fields_of_toWire (sh := sh) hhdrMatch
  have hnpEq : sh.n_prem = s.header.nPrem.toBitVec :=
    (congrArg UInt32.toBitVec hshFields.2.2.2.2.1).symm
  have hnaEq : sh.n_arg = s.header.nArg.toBitVec :=
    (congrArg UInt32.toBitVec hshFields.2.2.2.2.2).symm
  have hcertFit : certPtr.toNat + cert.length < 2 ^ 64 := by
    have hdagC := hctx.1.2.2; simp only [↓reduceIte] at hdagC; exact hdagC.2.1
  have hstepBase4 : stepBase = certPtr + BitVec.ofNat 64 (4 * stepWordOff) := by
    rw [hstepBase]; congr 1; congr 1; dsimp [stepWordOff, stepOff]; omega
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let Rbuf : Mem 64 → Prop := CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F
  have hmBuf : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ Rbuf) m :=
    sep_cast hm (by dsimp only [Rbuf, wl]; ac_rfl)
  have hmCert : (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ Rbuf)) m :=
    sep_cast hm (by dsimp only [Rbuf, wl]; ac_rfl)
  have hmSh := bytes_focus_stepHdr (off := stepOff + 4 * pos.toNat) (by omega) (by omega) hmCert
  have hmWs := hm; focus_slice .state at hmWs; dsimp only [Ws.Store.get] at hmWs
  have hmSt : (bytes workPtr ws.state.toBytes ⋆
      (Ws.Rest (cpcWorkSchema workPtr wl (workLen.toNat - wl.scratchOff)).toSetLens.toStateLens
        ws [.state] ⋆ bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) m :=
    sep_cast hmWs (by ac_rfl)
  clear hmWs
  have hstIn0 : ws.state.in0_ptr = in0Ptr := by rw [hstEq]; rfl
  have hstCert : ws.state.cert_ptr = certPtr := by rw [hstEq]; rfl
  have hstTotN : ws.state.total_nodes.toNat = p.nodes.size + c.nodesX.size := by
    rw [hstEq]; dsimp only [mkExpectedCpcState]
    rw [BitVec.toNat_ofNat, htotNodesEq, Nat.mod_eq_of_lt (Nat.lt_trans hnNodesLtNone (by decide))]
  have hshAddr : stepBase + (pos <<< (2 : BitVec 64)) =
      certPtr + BitVec.ofNat 64 (stepOff + 4 * pos.toNat) := by
    rw [hstepBase, show pos <<< (2 : BitVec 64) = pos <<< 2#64 from rfl,
      bv64_shl2_eq (by have := c.header.stepWords.toBitVec.isLt; omega), ptr_add_ofNat_assoc]
  have hstepWords32 : c.header.stepWords.toNat < 2 ^ 32 := c.header.stepWords.toBitVec.isLt
  have wpRdStepArg : ∀ {rs : List Ty} {Q' : Post rs} {aWord : Arg Val i64} {j : Nat}
      {k : Tup Val [i32] → Expr Val Cont rs}, (hj : j < s.args.size) →
      aWord.val.toNat = pos.toNat + 4 + s.header.nPrem.toNat + j →
      wp Γ Q' X (k ((s.args[j]'hj).toBitVec, ())) m →
      wp Γ Q' X (.call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32"
        (Arg.var stepBase, aWord, ()) k) m := by
    intro rs Q' aWord j k hj hword hk
    apply wp_call_of_spec; dsimp only [vals]; apply hRd32
    refine ⟨certPtr, cert, stepWordOff, bytes in0Ptr in0 ⋆ Rbuf, hstepBase4, hcertFit,
      by rw [hword]; omega, hmCert, ?_⟩
    have helem : BitVec.ofNat 32 (u32AtBytes cert (stepWordOff + aWord.val.toNat)) =
        (s.args[j]'hj).toBitVec := by
      rw [hword, show stepWordOff + (pos.toNat + 4 + s.header.nPrem.toNat + j) =
          stepOff / 4 + pos.toNat + 4 + s.header.nPrem.toNat + j by dsimp [stepWordOff]; omega,
        hargAt j hj]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, UInt32.toNat_toBitVec, UInt32.toNat_ofNat']
    rwa [helem]
  unfold Func.wp cpc_check_dt_cycle_body
  (try c0_hstraight); refine wp_load_state_0 hmSt rfl ?_; rw [hstIn0]
  c0_refine wp_load_state_u64 16 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_cert_ptr ?_
  rw [hstCert]
  c0_refine wp_call_unwrap_not_ctx hUnwrap hctx hmBuf rfl rfl hconclLt rfl fun eqW _ heqOk => ?_
  step_guard0 hret0, heqNzB
  rcases heqOk (of_decide_eq_false (by dsimp [Arg.val] at heqNzB; exact heqNzB)) with
    ⟨eqTid, heqUnw, heqNe, heqBv, heqLt⟩
  subst heqBv
  refine wp_call_node_addr_ctx hAddr hctx hmBuf rfl rfl heqLt rfl fun wenr _ hwenr hmEnr => ?_
  let enr := rawNodeRec in0 cert eqTid.toNat
  have henb := nodeRec_bounds_of_rawDagCtx hctx heqLt hwenr; dsimp only at henb
  rcases henb with ⟨_, _, _, _, hea0Eq, hea1Eq, _, heopEq, hearEq, _⟩
  rcases raw_op_ar_decode heopEq hearEq with ⟨heExact, _, _⟩
  step_load_guard0 enr, hmEnr, hret0, heEqB
  have heEq : wenr.ar = .inline2 ∧ wenr.op = NodeOp.eq.toUInt16 :=
    (heExact NodeOp.eq.toUInt16 .inline2).mp
      (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at heEqB; exact heEqB))
  c0_refine wp_load_bytes_off 8 rfl (by decide) hmSh
    (by dsimp [Arg.val]; exact congrArg (· + 8#64) hshAddr)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_n_prem ?_
  c0_refine wp_load_bytes_off 12 rfl (by decide) hmSh
    (by dsimp [Arg.val]; exact congrArg (· + 12#64) hshAddr)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_n_arg ?_
  step_guard0 hret0, hnaGe2B
  have hnaSz : sh.n_arg.toNat = s.args.size := by rw [hnaEq, hargSz]; rfl
  have hnaGe2 : 2 ≤ s.args.size := by
    dsimp [Arg.val] at hnaGe2B; simp [BitVec.ult] at hnaGe2B; omega
  have hargsIdxNat : ((pos + (4 : Val i64)) + BitVec.setWidth 64 sh.n_prem).toNat =
      pos.toNat + 4 + s.header.nPrem.toNat := by
    have hp4 : (pos + (4 : Val i64)).toNat = pos.toNat + 4 :=
      bv64_add_const_toNat (c := 4) (by omega)
    rw [bv64_add_toNat (by rw [hp4, bv32_setWidth64_toNat, hnpEq]; change _ < 2 ^ 64; omega),
      hp4, bv32_setWidth64_toNat, hnpEq]; rfl
  c0_refine wpRdStepArg (j := 0) (by omega) (by dsimp [Arg.val]; exact hargsIdxNat) ?_
  step_load_guard0 enr, hmEnr, hret0, harg0B
  have harg0Eq : s.args[0]'(by omega) = wenr.a0 := by
    have h1 := bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at harg0B; exact harg0B)
    rw [hea0Eq] at h1; exact UInt32.toBitVec_inj.mp h1
  (try c0_hstraight)
  have hlastIdxNat : ((((pos + (4 : Val i64)) + BitVec.setWidth 64 sh.n_prem) +
      BitVec.setWidth 64 sh.n_arg) - (1 : Val i64)).toNat =
      pos.toNat + 4 + s.header.nPrem.toNat + (s.args.size - 1) := by
    have hsum : (((pos + (4 : Val i64)) + BitVec.setWidth 64 sh.n_prem) +
        BitVec.setWidth 64 sh.n_arg).toNat =
        pos.toNat + 4 + s.header.nPrem.toNat + s.args.size := by
      rw [bv64_add_toNat (by rw [hargsIdxNat, bv32_setWidth64_toNat, hnaSz]; omega),
        hargsIdxNat, bv32_setWidth64_toNat, hnaSz]
    have hge1 : 1#64 ≤ ((pos + (4 : Val i64)) + BitVec.setWidth 64 sh.n_prem) +
        BitVec.setWidth 64 sh.n_arg := by rw [BitVec.le_def, hsum]; show 1 ≤ _; omega
    change (_ - 1#64).toNat = _
    rw [BitVec.toNat_sub_of_le hge1, hsum, show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
  refine wpRdStepArg (j := s.args.size - 1) (by omega) (by dsimp [Arg.val]; exact hlastIdxNat) ?_
  step_load_guard0 enr, hmEnr, hret0, hargLB
  have hargLEq : s.args[s.args.size - 1]'(by omega) = wenr.a1 := by
    have h1 := bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hargLB; exact hargLB)
    rw [hea1Eq] at h1; exact UInt32.toBitVec_inj.mp h1
  c0_refine wp_loop_inv_same (ts := [i32])
    (fun (rW, ()) => rW.toNat + 1 ≤ s.args.size ∧ ∀ i, i < rW.toNat →
      ∃ subTid parTid, s.args[i]? = some subTid ∧ s.args[i + 1]? = some parTid ∧
        DagDtDirectSub ⟨p, c⟩ subTid parTid)
    (fun (rW, ()) => s.args.size - rW.toNat)
    (fun J hJ => by
      c0_done hJ (0#32, ()) ⟨show 0 + 1 ≤ s.args.size by omega,
        fun _ hi => absurd hi (Nat.not_lt_zero _)⟩)
    (fun J (rW, ()) ⟨hr1Le, hrInv⟩ ih => ?_)
  c0_hstraight
  have hrSucc : (rW + 1#32).toNat = rW.toNat + 1 := bv32_succ_toNat (by omega)
  have hrSuccV : (rW + (1 : Val i32)).toNat = rW.toNat + 1 := hrSucc
  refine wp_jnz_split' (fun hrLtB => ?_) (fun hrGeB => ?_)
  · have hr1Lt : rW.toNat + 1 < s.args.size := by
      have h1 := bv32_ult_true (by dsimp [Arg.val] at hrLtB; exact hrLtB); rwa [hrSucc, hnaSz] at h1
    have haddR : (((pos + (4 : Val i64)) + BitVec.setWidth 64 sh.n_prem) +
        BitVec.setWidth 64 rW).toNat = pos.toNat + 4 + s.header.nPrem.toNat + rW.toNat := by
      rw [bv64_add_toNat (by rw [hargsIdxNat, bv32_setWidth64_toNat]; omega),
        hargsIdxNat, bv32_setWidth64_toNat]
    have haddR1 : ((((pos + (4 : Val i64)) + BitVec.setWidth 64 sh.n_prem) +
        BitVec.setWidth 64 rW) + (1 : Val i64)).toNat =
        pos.toNat + 4 + s.header.nPrem.toNat + (rW.toNat + 1) := by
      rw [bv64_add1_val_toNat (by rw [haddR]; omega), haddR]; omega
    c0_refine wpRdStepArg (j := rW.toNat) (by omega) (by dsimp [Arg.val]; exact haddR) ?_
    c0_refine wpRdStepArg (j := rW.toNat + 1) hr1Lt (by dsimp [Arg.val]; exact haddR1) ?_
    let subTid := s.args[rW.toNat]'(by omega); let parTid := s.args[rW.toNat + 1]'hr1Lt
    c0_refine wp_load_state_u32 108 hmSt (congrArg (_ + ·) rfl) (by decide)
      ws.state.slice_total_nodes ?_
    step_guard0 hret0, hsubLtB
    c0_refine wp_load_state_u32 108 hmSt (congrArg (_ + ·) rfl) (by decide)
      ws.state.slice_total_nodes ?_
    step_guard0 hret0, hparLtB
    have hsubLt : subTid.toNat < p.nodes.size + c.nodesX.size := by
      dsimp [Arg.val] at hsubLtB; simp [BitVec.ule] at hsubLtB; rwa [hstTotN] at hsubLtB
    have hparLt : parTid.toNat < p.nodes.size + c.nodesX.size := by
      dsimp [Arg.val] at hparLtB; simp [BitVec.ule] at hparLtB; rwa [hstTotN] at hparLtB
    c0_refine wp_call_spack_ctx hSpack hctx hmBuf rfl rfl hsubLt rfl fun hspSub => ?_
    step_guard0 hret0, hdtSubB
    c0_refine wp_call_spack_ctx hSpack hctx hmBuf rfl rfl hparLt rfl fun hspPar => ?_
    step_guard0 hret0, hdtParB
    rcases hspSub (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hdtSubB; exact hdtSubB)) with
      ⟨dtSub, hdtSubSort⟩
    rcases hspPar (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hdtParB; exact hdtParB)) with
      ⟨dtPar, hdtParSort⟩
    refine wp_call_node_addr_ctx hAddr hctx hmBuf rfl rfl hparLt rfl fun wpnr _ hwpnr hmPnr => ?_
    let pnr := rawNodeRec in0 cert parTid.toNat
    have hpnb := nodeRec_bounds_of_rawDagCtx hctx hparLt hwpnr; dsimp only at hpnb
    rcases hpnb with ⟨_, _, _, _, hpa0Eq, hpa1Eq, hpsEq, hpopEq, hparEq, _, _, _, _, _, _, _,
      hpAppB⟩
    rcases raw_op_ar_decode hpopEq hparEq with ⟨hpExact, _, _⟩
    step_load_guard0 pnr, hmPnr, hret0, hpAppOkB; step_load_guard0 pnr, hmPnr, hret0, _hpGeB
    have hpApp : wpnr.ar = .symApp ∧ wpnr.op = NodeOp.symApp.toUInt16 :=
      (hpExact NodeOp.symApp.toUInt16 .symApp).mp
        (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hpAppOkB; exact hpAppOkB))
    rcases hpAppB hpApp.1 with ⟨_, hpGe2, hppLe, _⟩
    refine wp_call_pool_base_ctx hPoolBase parTid.toNat hctx hmBuf rfl rfl
      (UInt32.toNat_toBitVec parTid) ?_
    step_load_refine pnr, hmPnr, wp_call_rd_pool_at hRd32 hctx hmBuf rfl (idx := wpnr.a0.toNat)
      (by dsimp [Arg.val]; rw [bv32_setWidth64_toNat, hpa0Eq, UInt32.toNat_toBitVec]) (by omega) ?_
    let csym := ((⟨p, c⟩ : DagView).poolForNode parTid.toNat)[wpnr.a0.toNat]'(by omega)
    step_load_refine pnr, hmPnr, wp_call_find_ctor_ctx hFindCtor hctx hmBuf rfl fun fcR hfcOk => ?_
    step_guard0 hret0, hfcNzB
    rcases hfcOk (of_decide_eq_false (by dsimp [Arg.val] at hfcNzB; exact hfcNzB)) with
      ⟨_, cw, hfoundC⟩
    dsimp only [Arg.val] at hfoundC; rw [hpsEq] at hfoundC
    c0_refine wp_loop_inv_same (ts := [i32, i32])
      (fun (foundW, kW, ()) => 1 ≤ kW.toNat ∧ kW.toNat ≤ wpnr.a1.toNat ∧
        (foundW ≠ 0#32 → ∃ k, 1 ≤ k ∧ k < wpnr.a1.toNat ∧
          ((⟨p, c⟩ : DagView).poolForNode parTid.toNat)[wpnr.a0.toNat + k]? = some subTid))
      (fun (_, kW, ()) => wpnr.a1.toNat - kW.toNat)
      (fun JI hJI => by
        c0_done hJI (0#32, 1#32, ()) ⟨by decide, show 1 ≤ wpnr.a1.toNat by omega,
          fun h => absurd rfl h⟩)
      (fun JI (foundW, kW, ()) ⟨hk1, hkLe, hfoundInv⟩ ihI => ?_)
    step_load_refine pnr, hmPnr, wp_jnz_split' (fun hkLtB => ?_) (fun _ => ?_)
    · have hkLt : kW.toNat < wpnr.a1.toNat := by
        have h1 := bv32_ult_true (by dsimp [Arg.val] at hkLtB; exact hkLtB); rwa [hpa1Eq] at h1
      have hkSucc : (kW + (1 : Val i32)).toNat = kW.toNat + 1 := by
        have := wpnr.a1.toBitVec.isLt
        exact bv32_succ_val_toNat (by change wpnr.a1.toNat < 2 ^ 32 at this; omega)
      c0_refine wp_join_same (ts := [i32])
        (fun (fNext, ()) => fNext ≠ 0#32 → ∃ k, 1 ≤ k ∧ k < wpnr.a1.toNat ∧
          ((⟨p, c⟩ : DagView).poolForNode parTid.toNat)[wpnr.a0.toNat + k]? = some subTid)
        (fun _ (fNext, ()) hfNext => by
          (try dsimp only [Blocks.get]); c0_hfast_nogrp_nobound
          exact ihI (fNext, kW + (1 : Val i32), ()) (by dsimp only; rw [hkSucc]; omega)
            ⟨by rw [hkSucc]; omega, by rw [hkSucc]; omega, hfNext⟩)
        (fun _ hJf => ?_)
      step_load_refine pnr, hmPnr,
        wp_call_rd_pool_at hRd32 hctx hmBuf rfl (idx := wpnr.a0.toNat + kW.toNat)
          ((bv64_sw_add_toNat _ _).trans (by rw [hpa0Eq, UInt32.toNat_toBitVec])) (by omega) ?_
      c0_refine wp_jnz_split'
        (fun heqSubB => by
          have heqSub :
              ((⟨p, c⟩ : DagView).poolForNode parTid.toNat)[wpnr.a0.toNat + kW.toNat]'(by omega) =
                subTid :=
            UInt32.toBitVec_inj.mp
              (of_decide_eq_true (by dsimp [Arg.val] at heqSubB; exact heqSubB))
          c0_done hJf (1#32, ()) fun _ => ⟨kW.toNat, hk1, hkLt,
            (Array.getElem?_eq_getElem (by omega)).trans (congrArg some heqSub)⟩)
        (fun _ => by c0_hfast_nogrp_nobound; exact hJf (foundW, ()) hfoundInv)
    · step_guard0 hret0, hfNzB
      rcases hfoundInv (of_decide_eq_false (by dsimp [Arg.val] at hfNzB; exact hfNzB)) with
        ⟨k, hk1', hkLt', hkAt⟩
      c0_hfast_nogrp_nobound
      refine ih (rW + (1 : Val i32), ()) (by dsimp only; rw [hrSuccV]; omega)
        ⟨by rw [hrSuccV]; omega, fun i hi => ?_⟩
      rw [hrSuccV] at hi
      by_cases hilt : i < rW.toNat
      · exact hrInv i hilt
      · have hiEq : i = rW.toNat := by omega
        subst hiEq
        exact ⟨subTid, parTid, Array.getElem?_eq_getElem (by omega),
          Array.getElem?_eq_getElem hr1Lt,
          ⟨wpnr, dtSub, dtPar, fcR.toNat - 1, k, csym, cw,
           hsubLt, hparLt, hdtSubSort, hdtParSort, hwpnr, hpApp.1, hpApp.2, hpGe2,
           Array.getElem?_eq_getElem (by omega), hfoundC, hk1', hkLt', hkAt⟩⟩
  · have hrGe : s.args.size ≤ rW.toNat + 1 := by
      have h1 := bv32_ult_false (by dsimp [Arg.val] at hrGeB; exact hrGeB)
      rwa [hrSucc, hnaSz] at h1
    c0_hfast_nogrp_nobound; refine hQ 1#64 (Or.inr rfl) fun _ => ?_
    exact ⟨eqTid, wenr, heqUnw, heqNe, hwenr, heEq.1, heEq.2, hnaGe2,
      (Array.getElem?_eq_getElem (by omega)).trans (congrArg some harg0Eq),
      (Array.getElem?_eq_getElem (by omega)).trans (congrArg some hargLEq),
      fun r hr => hrInv r (by omega)⟩

#assert_std3 cpc_dt_find_ctor_wp
#assert_std3 cpc_dt_find_pair_wp
#assert_std3 cpc_dt_term_ctor_wp
#assert_std3 cpc_check_dt_split_wp
#assert_std3 cpc_check_dt_core_wp
#assert_std3 cpc_check_dt_cycle_wp

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules
