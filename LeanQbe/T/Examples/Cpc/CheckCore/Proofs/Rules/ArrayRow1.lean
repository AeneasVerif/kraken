/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.RulesArray
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.RulesArray
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.DagProj
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules.ArrayMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Base
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.DecodeProj
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.WorkCarve
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.StepInv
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
# FrameCalc WP Proofs: Theory of Arrays ROW1 & Clause Justification
  (`Cpc.CheckCore.Proofs.Rules.ArrayRow1`)

Proves `<= std3` (`set_option framecalc.check true`, `0` sorry, `0` warnings,
`0` `maxHeartbeats` overrides) FrameCalc WP soundness for the first 6 functions of
`Cpc.CheckCore.Src.RulesArray`:
1. `cpc_arr_or_has_lit_wp` (`cpcArrOrHasLitSpec`)
2. `cpc_arr_justify_eq_wp` (`cpcArrJustifyEqSpec`)
3. `cpc_arr_eq_or_just_wp` (`cpcArrEqOrJustSpec`)
4. `cpc_arr_find_pos_eq_wp` (`cpcArrFindPosEqSpec`)
5. `cpc_arr_verify_row1_dir_wp` (`cpcArrVerifyRow1DirSpec`)
6. `cpc_arr_check_row1_wp` (`cpcArrCheckRow1Spec`)

Also exports shared `RawDagCtx` / `RawStepRuleActiveCtx` node, pool, and `op_ar` WP steppers
reused by `Cpc.CheckCore.Proofs.Rules.ArrayRow2Ext`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32 LeanQbe.T.FC.Ext LeanQbe.T.Native
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules LeanQbe.T.Examples.Cpc.CheckCore.Src.RulesArray
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules LeanQbe.T.Examples.Cpc.CheckCore.Spec.RulesArray
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC

/-! ## 1. Shared `RawDagCtx`, `op_ar`, & `CpcState` WP Steppers -/

public theorem arr_rawDagCtx_node_lookup {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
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

public theorem arr_poolForNode_u32_props {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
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

public theorem arr_raw_op_ar_decode {raw : CpcNodeRec} {nr : NodeRec}
    (hop : (raw.op_ar &&& 0xFFFF#32) = BitVec.ofNat 32 nr.op.toNat)
    (har : (raw.op_ar >>> 16) = BitVec.ofNat 32 nr.ar.toUInt16.toNat) :
    (∀ (opC : UInt16) (arC : ArityCode) {c : BitVec 32},
      c = BitVec.ofNat 32 (opC.toNat + arC.toUInt16.toNat * 65536) →
      (raw.op_ar = c ↔ (nr.ar = arC ∧ nr.op = opC))) ∧
    ((raw.op_ar &&& 0xFFFF#32) = 0x000A#32 ↔ nr.op = NodeOp.or.toUInt16) ∧
    ((raw.op_ar >>> 16) = 2#32 ↔ nr.ar = .inline2) ∧
    ((raw.op_ar >>> 16) = 3#32 ↔ nr.ar = .pooled) := by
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
  have hopOr : (raw.op_ar &&& 0xFFFF#32) = 0x000A#32 ↔ nr.op = NodeOp.or.toUInt16 := by
    rw [hop]; refine ⟨fun h => ?_, fun h => by rw [h]; rfl⟩
    have htn := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at htn
    exact UInt16.toNat_inj.mp htn
  have harIff : ∀ a : ArityCode,
      (raw.op_ar >>> 16) = BitVec.ofNat 32 a.toUInt16.toNat ↔ nr.ar = a := fun a => by
    have haLt : a.toUInt16.toNat < 65536 := a.toUInt16.toBitVec.isLt
    rw [har]; refine ⟨fun h => ?_, fun h => by rw [h]⟩
    have htn := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at htn
    exact harInj _ _ htn
  refine ⟨fun opC arC {c} hc => ?_, hopOr, harIff .inline2, harIff .pooled⟩
  subst hc
  have hopCLt : opC.toNat < 65536 := opC.toBitVec.isLt
  have harCLt : arC.toUInt16.toNat < 65536 := arC.toUInt16.toBitVec.isLt
  have hrawLt := raw.op_ar.isLt
  refine ⟨fun hEq => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · have htn := congrArg BitVec.toNat hEq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at htn
    exact ⟨harInj _ _ (by omega), UInt16.toNat_inj.mp (by omega)⟩
  · subst h1 h2; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

public theorem arr_op_ar_of_eq {raw : CpcNodeRec} {nr : NodeRec}
    (hop : (raw.op_ar &&& 0xFFFF#32) = BitVec.ofNat 32 nr.op.toNat)
    (har : (raw.op_ar >>> 16) = BitVec.ofNat 32 nr.ar.toUInt16.toNat)
    (opC : UInt16) (arC : ArityCode) {c : BitVec 32} (hEq : raw.op_ar = c)
    (hc : c = BitVec.ofNat 32 (opC.toNat + arC.toUInt16.toNat * 65536) := by decide) :
    nr.ar = arC ∧ nr.op = opC :=
  ((arr_raw_op_ar_decode hop har).1 opC arC hc).mp hEq

public theorem arr_bv32_succ_toNat {x : BitVec 32} (h : x.toNat + 1 < 2 ^ 32) :
    (x + (1 : Val i32)).toNat = x.toNat + 1 := by
  change (x + 1#32).toNat = x.toNat + 1
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

public theorem arr_bv64_sw_add_toNat (a b : BitVec 32) :
    (BitVec.setWidth 64 a + BitVec.setWidth 64 b).toNat = a.toNat + b.toNat := by
  have ha := a.isLt; have hb := b.isLt
  rw [bv64_add_toNat (by rw [bv32_setWidth64_toNat, bv32_setWidth64_toNat]; omega),
    bv32_setWidth64_toNat, bv32_setWidth64_toNat]

public theorem arr_bv64_sw_add1_toNat (a : BitVec 32) :
    (BitVec.setWidth 64 a + (1 : Val i64)).toNat = a.toNat + 1 := by
  have ha := a.isLt
  rw [bv64_add1_val_toNat (by rw [bv32_setWidth64_toNat]; omega), bv32_setWidth64_toNat]

public theorem arr_bv64_sw_add2_toNat (a : BitVec 32) :
    (BitVec.setWidth 64 a + (2 : Val i64)).toNat = a.toNat + 2 := by
  have ha := a.isLt
  rw [bv64_add2_val_toNat (by rw [bv32_setWidth64_toNat]; omega), bv32_setWidth64_toNat]

public theorem arr_cpcWork_state_sep {in0Ptr certPtr workPtr : BitVec 64}
    {in0 cert : List UInt8} {wl : WorkLayout} {rem : Nat}
    {ws : CpcWork} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl rem ws ⋆ F) m) :
    ∃ R : Mem 64 → Prop, (bytes workPtr ws.state.toBytes ⋆ R) m := by
  have hmWs := hm
  focus_slice .state at hmWs
  dsimp only [Ws.Store.get] at hmWs
  exact ⟨_, by framecalc using hmWs⟩

section DagCtxSteppers

variable {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
  {wfMode : WfMode} {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8}
  {p : Prob} {rom : List UInt8} {c : Cert}
  {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
  {allNodes : Array ValidNodeInfo} {R : Mem 64 → Prop}

public theorem arr_wp_call_rd_pool_at (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    {nid idx : Nat} {aBase aWord : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (hbase : aBase.val = rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid))
      in0Ptr certPtr in0 cert)
    (hword : aWord.val.toNat = idx) (hidx : idx < ((⟨p, c⟩ : DagView).poolForNode nid).size)
    (hk : wp Γ Q X (k ((((⟨p, c⟩ : DagView).poolForNode nid)[idx]'hidx).toBitVec, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32" (aBase, aWord, ()) k) m := by
  rcases arr_poolForNode_u32_props hctx (nid := nid) (idx := idx) hidx with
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

public theorem arr_wp_call_node_addr_ctx (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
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
  rcases arr_rawDagCtx_node_lookup hctx hnid with ⟨hnb, _, wnr, hwnr⟩
  have hmBufs : (cpcBufs true in0Ptr in0 certPtr cert ⋆ R) m := by
    unfold cpcBufs; simpa [sep_assoc] using hm
  obtain ⟨Rnode, hmNode⟩ := focus_rawNodeRec hctx.1 hnb hmBufs
  apply wp_call_of_spec; dsimp only [vals]; rw [haIn0, haCert]; apply hAddr
  refine ⟨true, in0, cert, R, hctx.1, by rwa [haNid], hmBufs, ?_⟩
  rw [haNid]; exact hk wnr Rnode hwnr hmNode

public theorem arr_wp_call_pool_base_ctx
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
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

public theorem arr_wp_call_unwrap_not_ctx (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec)
    {nid : Nat} {aIn0 aCert : Arg Val i64} {aNid : Arg Val i32}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val = certPtr)
    (hnid : nid < p.nodes.size + c.nodesX.size) (haNid : aNid.val.toNat = nid)
    (hk : ∀ r : BitVec 32,
      (r ≠ 0xFFFFFFFF#32 → r.toNat < p.nodes.size + c.nodesX.size) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i32]) (bs := [i32]) "cpc_unwrap_not"
      (aIn0, aCert, aNid, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [haIn0, haCert]; apply hUnwrap
  refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R,
    hctx, by rwa [haNid], hm, ?_⟩
  rw [haNid]
  cases hu : dagUnwrapNot? ⟨p, c⟩ nid with
  | none => exact hk 0xFFFFFFFF#32 fun h => absurd rfl h
  | some a =>
    refine hk a.toBitVec fun _ => ?_
    unfold dagUnwrapNot? at hu
    cases hnr : (⟨p, c⟩ : DagView).nodeRec? nid with
    | none => simp [hnr] at hu
    | some nr =>
      rw [hnr] at hu; dsimp only at hu
      by_cases hc : (nr.ar == .inline1 && nr.op == NodeOp.not.toUInt16) = true
      · simp only [hc, ↓reduceIte, Option.some.injEq] at hu; subst hu
        simp only [Bool.and_eq_true, arityCode_beq_iff] at hc
        have hnb := nodeRec_bounds_of_rawDagCtx hctx (by unfold DagView.nNodes; exact hnid) hnr
        have ha0Lt := (hnb.2.2.2.2.2.2.2.2.2.2.2.1 hc.1).1
        rw [UInt32.toNat_toBitVec]; omega
      · simp [hc] at hu

end DagCtxSteppers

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

local macro "step_st_arr" hmSt:term : tactic =>
  `(tactic| first
    | refine wp_load_state_0 $hmSt rfl ?_
    | refine wp_load_state_u64 16 $hmSt (congrArg (_ + ·) rfl) (by decide)
        (CpcState.slice_cert_ptr _) ?_
    | refine wp_load_state_u64 48 $hmSt (congrArg (_ + ·) rfl) (by decide)
        (CpcState.slice_fact_off _) ?_
    | refine wp_load_state_u32 108 $hmSt (congrArg (_ + ·) rfl) (by decide)
        (CpcState.slice_total_nodes _) ?_)

/-! ## 2. `cpc_arr_or_has_lit`, `cpc_arr_justify_eq`, `cpc_arr_eq_or_just`, `cpc_arr_find_pos_eq` -/

public theorem cpc_arr_or_has_lit_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hLitEq : Γ.Has "cpc_lit_justifies_eq" cpcLitJustifiesEqSpec) :
    ∀ xs m Q X, cpcArrOrHasLitSpec xs m Q X →
      Func.wp Γ cpc_arr_or_has_lit_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, cur0, t1, t2, isDiseq, ⟨⟩⟩ m Q X
    ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R,
     hctx, hcur0Lt, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  let d : DagView := ⟨p, c⟩
  let Plit (ct : Nat) : Prop :=
    subLitJustifiesEqB d ct (UInt32.ofBitVec t1) (UInt32.ofBitVec t2) (isDiseq != 0#32) = true
  have hdNodes : d.nNodes = p.nodes.size + c.nodesX.size := rfl
  unfold Func.wp cpc_arr_or_has_lit_body
  refine wp_loop_inv_same (ts := [i32, i64])
    (fun (cur, _budget, ()) =>
      cur.toNat < p.nodes.size + c.nodesX.size ∧
      (DagOrHasDisjunct d Plit cur.toNat → DagOrHasDisjunct d Plit cur0.toNat))
    (fun (_, budget, ()) => budget.toNat)
    (fun _ hJ => by c0_hfast_nogrp_nobound; exact hJ _ ⟨hcur0Lt, id⟩)
    (fun _ (cur, budget, ()) ⟨hcurLt, hcont⟩ ih => ?_)
  c0_hstraight
  refine wp_jnz_split' (fun hbudPosB => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact herr0)
  have hbudPos : 0 < budget.toNat := by
    dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at hbudPosB; simpa [BitVec.ult] using hbudPosB
  have hbudDec : (budget - (1 : Val i64)).toNat = budget.toNat - 1 := by
    change (budget - 1#64).toNat = budget.toNat - 1
    exact BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ budget.toNat; omega))
  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hLitEq
  refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R, hctx, hcurLt, hm, ?_⟩
  c0_hstraight; refine wp_jnz_split' (fun hcur1 => ?_) (fun _ => ?_)
  · c0_hfast_nogrp_nobound
    have hcurT : Plit cur.toNat := by
      dsimp only [Plit]; dsimp only [Arg.val] at hcur1
      cases h : subLitJustifiesEqB d cur.toNat (UInt32.ofBitVec t1) (UInt32.ofBitVec t2)
          (isDiseq != 0#32)
      · rw [h] at hcur1; cases hcur1
      · rfl
    exact hQ 1#64 (Or.inr rfl) (fun _ =>
      hcont (DagOrHasDisjunct.here (by rw [hdNodes]; exact hcurLt) hcurT))
  · (try c0_hstraight)
    refine arr_wp_call_node_addr_ctx hAddr hctx hm rfl rfl hcurLt rfl fun nr Rnode hnr hmNode => ?_
    let raw := rawNodeRec in0 cert cur.toNat
    have hnb := nodeRec_bounds_of_rawDagCtx hctx (by rw [hdNodes]; exact hcurLt) hnr
    rcases hnb with ⟨_, _, htotNLt, _, ha0Eq, ha1Eq, _, hopLo, hopHi, _, _, _, hInl2B, hPoolB, _⟩
    rcases arr_raw_op_ar_decode hopLo hopHi with ⟨_, hopOrIff, har2Iff, har3Iff⟩
    (try c0_hstraight); step_node_load raw, hmNode
    (try c0_hstraight); step_node_load raw, hmNode
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hopOrB => ?_)
    have hopOr : nr.op = NodeOp.or.toUInt16 :=
      hopOrIff.mp (bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hopOrB; exact hopOrB))
    c0_hstraight; refine wp_jnz_split' (fun har2B => ?_) (fun _ => ?_)
    · have har2 : nr.ar = .inline2 :=
        har2Iff.mp (of_decide_eq_true (by dsimp only [Arg.val] at har2B; exact har2B))
      have ⟨ha0Lt, ha1Lt⟩ : nr.a0.toNat < cur.toNat ∧ nr.a1.toNat < cur.toNat := by
        rcases hInl2B har2 with ⟨hdt, _⟩ | ⟨_, h0, h1⟩
        · rw [hopOr] at hdt; cases hdt
        · exact ⟨h0, h1⟩
      (try c0_hstraight); step_node_load raw, hmNode; rw [ha0Eq]
      (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hLitEq
      refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R,
        hctx, by rw [UInt32.toNat_toBitVec]; omega, hm, ?_⟩
      c0_hstraight; refine wp_jnz_split' (fun hl01 => ?_) (fun _ => ?_)
      · c0_hfast_nogrp_nobound
        have hl0T : Plit nr.a0.toNat := by
          dsimp only [Plit]; dsimp only [Arg.val] at hl01
          rw [UInt32.toNat_toBitVec] at hl01
          cases h : subLitJustifiesEqB d nr.a0.toNat (UInt32.ofBitVec t1) (UInt32.ofBitVec t2)
              (isDiseq != 0#32)
          · rw [h] at hl01; cases hl01
          · rfl
        exact hQ 1#64 (Or.inr rfl) (fun _ =>
          hcont (.inline2Left (by rw [hdNodes]; exact hcurLt) hnr hopOr har2
            (by rw [hdNodes]; omega) hl0T))
      · (try c0_hstraight); step_node_load raw, hmNode; rw [ha1Eq]; c0_hfast_nogrp_nobound
        exact ih (nr.a1.toBitVec, budget - (1 : Val i64), ())
          (by dsimp only; rw [hbudDec]; omega)
          ⟨by rw [UInt32.toNat_toBitVec]; omega,
           fun h => hcont (.inline2Right (by rw [hdNodes]; exact hcurLt) hnr hopOr har2
             (by simpa [UInt32.toNat_toBitVec] using h))⟩
    · c0_hstraight
      refine wp_jnz_split' (fun har3B => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact herr0)
      have har3 : nr.ar = .pooled :=
        har3Iff.mp (of_decide_eq_true (by dsimp only [Arg.val] at har3B; exact har3B))
      rcases hPoolB har3 with ⟨hpoolSz, ⟨hdt, _⟩ | ⟨_, _, hchildLt⟩⟩
      · rw [hopOr] at hdt; cases hdt
      (try c0_hstraight)
      refine arr_wp_call_pool_base_ctx hPoolBase cur.toNat hctx hm rfl rfl rfl ?_
      refine wp_loop_inv_same (ts := [i32])
        (fun (k, ()) => k.toNat ≤ nr.a1.toNat)
        (fun (k, ()) => nr.a1.toNat - k.toNat)
        (fun _ hJk => by c0_hfast_nogrp_nobound; exact hJk (0#32, ()) (Nat.zero_le _))
        (fun _ (k, ()) hkLe ihK => ?_)
      (try c0_hstraight); step_node_load raw, hmNode; rw [ha1Eq]; c0_hstraight
      refine wp_jnz_split' (fun hkLtB => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact herr0)
      have hkLt : k.toNat < nr.a1.toNat := by
        dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at hkLtB
        simpa [BitVec.ult, UInt32.toNat_toBitVec] using hkLtB
      dsimp only [d] at hpoolSz ⊢
      have hidxLt : nr.a0.toNat + k.toNat <
          ((⟨p, c⟩ : DagView).poolForNode cur.toNat).size := by omega
      (try c0_hstraight); step_node_load raw, hmNode; rw [ha0Eq]; (try c0_hstraight)
      refine arr_wp_call_rd_pool_at hRd32 hctx hm rfl
        (idx := nr.a0.toNat + k.toNat)
        (by dsimp only [Arg.val]; rw [arr_bv64_sw_add_toNat, UInt32.toNat_toBitVec])
        hidxLt ?_
      let lk := ((⟨p, c⟩ : DagView).poolForNode cur.toNat)[nr.a0.toNat + k.toNat]'hidxLt
      have hlkLt : lk.toNat < p.nodes.size + c.nodesX.size := by
        have := hchildLt k.toNat hkLt hidxLt; dsimp only [lk]; omega
      (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hLitEq
      refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R,
        hctx, by rw [UInt32.toNat_toBitVec]; exact hlkLt, hm, ?_⟩
      c0_hstraight; refine wp_jnz_split' (fun hlk1 => ?_) (fun _ => ?_)
      · c0_hfast_nogrp_nobound
        have hlkT : Plit lk.toNat := by
          dsimp only [Plit]; dsimp only [Arg.val] at hlk1
          rw [UInt32.toNat_toBitVec] at hlk1
          cases h : subLitJustifiesEqB d lk.toNat (UInt32.ofBitVec t1) (UInt32.ofBitVec t2)
              (isDiseq != 0#32)
          · rw [h] at hlk1; cases hlk1
          · rfl
        exact hQ 1#64 (Or.inr rfl) (fun _ =>
          hcont (.pooled (lk := lk) (by rw [hdNodes]; exact hcurLt) hnr hopOr har3 hkLt
            (Array.getElem?_eq_getElem hidxLt) (by rw [hdNodes]; exact hlkLt) hlkT))
      · c0_hfast_nogrp_nobound
        have ha1Lt32 : nr.a1.toNat < 2 ^ 32 := by
          simpa [UInt32.toNat_toBitVec] using nr.a1.toBitVec.isLt
        have hkSucc : (k + (1 : Val i32)).toNat = k.toNat + 1 :=
          arr_bv32_succ_toNat (by omega)
        exact ihK (k + (1 : Val i32), ()) (by dsimp only; rw [hkSucc]; omega)
          (by dsimp only; rw [hkSucc]; omega)

#assert_std3 cpc_arr_or_has_lit_wp

public theorem cpc_arr_justify_eq_wp (Γ : Env)
    (hJustify : Γ.Has "cpc_justify_eq" cpcJustifyEqSpec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hLitEq : Γ.Has "cpc_lit_justifies_eq" cpcLitJustifiesEqSpec)
    (hOrLit : Γ.Has "cpc_arr_or_has_lit" cpcArrOrHasLitSpec) :
    ∀ xs m Q X, cpcArrJustifyEqSpec xs m Q X →
      Func.wp Γ cpc_arr_justify_eq_body xs m Q X := by
  rintro ⟨workPtr, stepPtr, t1, t2, isDiseq, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen,
     in0, cert, p, rom, c, allSorts, allSyms, allNodes, stepIdx, pos,
     ws, s, premTerms, F, hstepPtr, hact, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  unfold Func.wp cpc_arr_justify_eq_body
  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hJustify
  refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
    allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms, F,
    hstepPtr, hact, hm, fun r0 hr001 hr0Ok => ?_⟩
  c0_hstraight; refine wp_jnz_split' (fun hr01 => ?_) (fun _ => ?_)
  · c0_hfast_nogrp_nobound
    have hr0Eq1 : r0 = 1#64 := of_decide_eq_true (by dsimp only [Arg.val] at hr01; exact hr01)
    exact hQ 1#64 (Or.inr rfl) (fun _ => Or.inl (hr0Ok hr0Eq1))
  · rcases hact with ⟨hctx, _, _, hstEq, _, _, _, _, hstepLt, hsAt, hposEnc, _, hconclLt, _⟩
    have hinv := rawDagCtx_inv hctx
    have htotNEq : p.nodes.size + c.nodesX.size =
        p.header.nNodes.toNat + c.header.nNodesX.toNat := by
      rw [hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.2.2.1]
    have hstepLtA : stepIdx < c.steps.size := by
      rw [hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hstepLt
    have hdrop : c.steps.toList.drop stepIdx = s :: c.steps.toList.drop (stepIdx + 1) := by
      have hltL : stepIdx < c.steps.toList.length := by simpa using hstepLtA
      have hget : c.steps[stepIdx]'hstepLtA = s :=
        Option.some.inj ((Array.getElem?_eq_getElem hstepLtA).symm.trans hsAt)
      simpa [hget, Array.getElem_toList] using List.drop_eq_getElem_cons hltL
    have hposEncCons := hposEnc; rw [hdrop] at hposEncCons
    rcases cert_step_at_pos_of_decodeCert hctx.2.2.1 hdrop hposEncCons with
      ⟨_, _, _, _, _, hstepBnd, _, hhdrMatch, _, _, _⟩
    let stepOff := c.header.layout.stepOff
    let sh := stepHdrAt cert (stepOff + 4 * pos)
    have hshConcl : sh.concl = s.header.concl.toBitVec := by
      rw [(stepHdr_fields_of_toWire hhdrMatch).2.2.2.1]
    have hcertFit : certPtr.toNat + cert.length < 2 ^ 64 := by
      have hdagC := hctx.1.2.2; simp only [↓reduceIte] at hdagC; exact hdagC.2.1
    have hmIC : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        (CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F)) m :=
      sep_cast hm (by ac_rfl)
    have hmCert : (bytes certPtr cert ⋆
        (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F)) m :=
      sep_cast hm (by ac_rfl)
    have hmSh0 := bytes_focus_stepHdr (off := stepOff + 4 * pos) (by omega) (by omega) hmCert
    rw [← hstepPtr] at hmSh0
    obtain ⟨Rst, hmSt⟩ := arr_cpcWork_state_sep hm
    have hstIn0 : ws.state.in0_ptr = in0Ptr := by rw [hstEq]; rfl
    have hstCert : ws.state.cert_ptr = certPtr := by rw [hstEq]; rfl
    have hconclSz : s.header.concl.toNat < p.nodes.size + c.nodesX.size := by omega
    (try c0_hstraight); step_st_arr hmSt
    (try c0_hstraight); step_st_arr hmSt
    (try c0_hstraight)
    refine wp_load_bytes_off 4 rfl (by decide) hmSh0 (congrArg (_ + ·) rfl)
      (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_concl ?_
    rw [hstIn0, hstCert, hshConcl]; (try c0_hstraight)
    refine arr_wp_call_node_addr_ctx hAddr hctx hmIC rfl rfl hconclSz
      (by dsimp only [Arg.val]; exact UInt32.toNat_toBitVec _)
      fun cnr Rnode hcnr hmNode => ?_
    let rawC := rawNodeRec in0 cert s.header.concl.toNat
    have hnbC := nodeRec_bounds_of_rawDagCtx hctx
      (by unfold DagView.nNodes; exact hconclSz) hcnr
    rcases hnbC with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopLo, hopHi, _, _, _, hInl2B, _⟩
    (try c0_hstraight); step_node_load rawC, hmNode; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hImpB => ?_)
    rcases arr_op_ar_of_eq hopLo hopHi NodeOp.implies.toUInt16 .inline2
        (bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hImpB; exact hImpB)) with
      ⟨harImp, hopImp⟩
    have ⟨ha0Lt, ha1Lt⟩ : cnr.a0.toNat < s.header.concl.toNat ∧
        cnr.a1.toNat < s.header.concl.toNat := by
      rcases hInl2B harImp with ⟨hdt, _⟩ | ⟨_, h0, h1⟩
      · rw [hopImp] at hdt; cases hdt
      · exact ⟨h0, h1⟩
    (try c0_hstraight); step_node_load rawC, hmNode; rw [ha0Eq]
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hLitEq
    refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, _,
      hctx, by rw [UInt32.toNat_toBitVec]; omega, hmIC, ?_⟩
    c0_hstraight; refine wp_jnz_split' (fun hhyp1 => ?_) (fun _ => ?_)
    · c0_hfast_nogrp_nobound
      have hhypT : subLitJustifiesEqB ⟨p, c⟩ cnr.a0.toNat (UInt32.ofBitVec t1)
          (UInt32.ofBitVec t2) (isDiseq != 0#32) = true := by
        dsimp only [Arg.val] at hhyp1; rw [UInt32.toNat_toBitVec] at hhyp1
        cases h : subLitJustifiesEqB ⟨p, c⟩ cnr.a0.toNat (UInt32.ofBitVec t1)
            (UInt32.ofBitVec t2) (isDiseq != 0#32)
        · rw [h] at hhyp1; cases hhyp1
        · rfl
      exact hQ 1#64 (Or.inr rfl) (fun _ => Or.inr ⟨cnr, hcnr, harImp, hopImp, Or.inl hhypT⟩)
    · refine wp_join_same (ts := [i32])
        (fun (wantC, ()) => (wantC != 0#32) = !(isDiseq != 0#32))
        (fun _ (wantC, ()) hwantB => ?_)
        (fun _ hJWant => by
          refine wp_jnz_split' (fun hd0 => ?_) (fun hdNz => ?_)
          · c0_hfast_nogrp_nobound; apply hJWant
            have heq : isDiseq = 0#32 := of_decide_eq_true (by dsimp [Arg.val] at hd0; exact hd0)
            simp [heq]
          · c0_hfast_nogrp_nobound; apply hJWant
            have hne : isDiseq ≠ 0#32 := of_decide_eq_false (by dsimp [Arg.val] at hdNz; exact hdNz)
            simp [bne_iff_ne.mpr hne])
      (try dsimp only [Blocks.get]); (try c0_hstraight); step_node_load rawC, hmNode; rw [ha1Eq]
      (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hOrLit
      refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, _,
        hctx, by rw [UInt32.toNat_toBitVec]; omega, hmIC, fun r hr01 hrOk => ?_⟩
      c0_hfast_nogrp_nobound
      refine hQ r hr01 fun h1 => Or.inr ⟨cnr, hcnr, harImp, hopImp, Or.inr ?_⟩
      have hOr := hrOk h1; rw [hwantB, UInt32.toNat_toBitVec] at hOr; exact hOr

#assert_std3 cpc_arr_justify_eq_wp

public theorem cpc_arr_eq_or_just_wp (Γ : Env)
    (hJust : Γ.Has "cpc_arr_justify_eq" cpcArrJustifyEqSpec) :
    ∀ xs m Q X, cpcArrEqOrJustSpec xs m Q X →
      Func.wp Γ cpc_arr_eq_or_just_body xs m Q X := by
  rintro ⟨workPtr, stepPtr, t1, t2, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen,
     in0, cert, p, rom, c, allSorts, allSyms, allNodes, stepIdx, pos,
     ws, s, premTerms, F, hstepPtr, hact, hm, hQ⟩
  unfold Func.wp cpc_arr_eq_or_just_body; c0_hstraight
  refine wp_jnz_split' (fun heqB => ?_) (fun _ => ?_)
  · c0_hfast_nogrp_nobound
    have heq : t1 = t2 := of_decide_eq_true (by dsimp only [Arg.val] at heqB; exact heqB)
    exact hQ 1#64 (Or.inr rfl) (fun _ => Or.inl (congrArg UInt32.ofBitVec heq))
  · (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hJust
    refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
      allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms, F,
      hstepPtr, hact, hm, fun r hr01 hrOk => ?_⟩
    c0_hfast_nogrp_nobound
    exact hQ r hr01 fun h1 => Or.inr (hrOk h1)

#assert_std3 cpc_arr_eq_or_just_wp

public theorem cpc_arr_find_pos_eq_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec) :
    ∀ xs m Q X, cpcArrFindPosEqSpec xs m Q X →
      Func.wp Γ cpc_arr_find_pos_eq_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, concl, ⟨⟩⟩ m Q X
    ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R,
     hctx, hconclLt, hm, hQ⟩
  let d : DagView := ⟨p, c⟩
  have hdNodes : d.nNodes = p.nodes.size + c.nodesX.size := rfl
  unfold Func.wp cpc_arr_find_pos_eq_body; (try c0_hstraight)
  refine arr_wp_call_node_addr_ctx hAddr hctx hm rfl rfl hconclLt rfl
    fun cnr Rnode0 hcnr hmNode0 => ?_
  let rawC := rawNodeRec in0 cert concl.toNat
  have hnbC := nodeRec_bounds_of_rawDagCtx hctx (by rw [hdNodes]; exact hconclLt) hcnr
  rcases hnbC with ⟨_, _, _, _, _, ha1EqC, _, hopLoC, hopHiC, _, _, _, hInl2BC, _⟩
  refine wp_join_same (ts := [i32])
    (fun (cur0, ()) => cur0.toNat < p.nodes.size + c.nodesX.size)
    (fun _ (cur0, ()) hcur0Lt => ?_)
    (fun _ hJCur0 => by
      (try c0_hstraight); step_node_load rawC, hmNode0; c0_hstraight
      refine wp_jnz_split' (fun hImpB => ?_)
        (fun _ => by c0_hfast_nogrp_nobound; exact hJCur0 _ hconclLt)
      rcases arr_op_ar_of_eq hopLoC hopHiC NodeOp.implies.toUInt16 .inline2
          (of_decide_eq_true (by dsimp only [Arg.val] at hImpB; exact hImpB)) with
        ⟨harImp, hopImp⟩
      have ha1Lt : cnr.a1.toNat < concl.toNat := by
        rcases hInl2BC harImp with ⟨hdt, _⟩ | ⟨_, _, h1⟩
        · rw [hopImp] at hdt; cases hdt
        · exact h1
      (try c0_hstraight); step_node_load rawC, hmNode0; rw [ha1EqC]; c0_hfast_nogrp_nobound
      exact hJCur0 _ (by dsimp only; rw [UInt32.toNat_toBitVec]; omega))
  (try dsimp only [Blocks.get])
  refine wp_loop_inv_same (ts := [i32, i64])
    (fun (cur, _budget, ()) => cur.toNat < p.nodes.size + c.nodesX.size)
    (fun (_, budget, ()) => budget.toNat)
    (fun _ hJ => by c0_hfast_nogrp_nobound; exact hJ _ hcur0Lt)
    (fun _ (cur, budget, ()) hcurLt ih => ?_)
  c0_hstraight
  refine wp_jnz_split' (fun hbudPosB => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact hQ _)
  have hbudPos : 0 < budget.toNat := by
    dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at hbudPosB; simpa [BitVec.ult] using hbudPosB
  have hbudDec : (budget - (1 : Val i64)).toNat = budget.toNat - 1 := by
    change (budget - 1#64).toNat = budget.toNat - 1
    exact BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ budget.toNat; omega))
  (try c0_hstraight)
  refine arr_wp_call_node_addr_ctx hAddr hctx hm rfl rfl hcurLt rfl fun nr Rnode hnr hmNode => ?_
  let raw := rawNodeRec in0 cert cur.toNat
  have hnb := nodeRec_bounds_of_rawDagCtx hctx (by rw [hdNodes]; exact hcurLt) hnr
  rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopLo, hopHi, _, _, _, hInl2B, hPoolB, _⟩
  rcases arr_raw_op_ar_decode hopLo hopHi with ⟨_, hopOrIff, har2Iff, har3Iff⟩
  (try c0_hstraight); step_node_load raw, hmNode; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hQ _) (fun _ => ?_)
  (try c0_hstraight); step_node_load raw, hmNode
  (try c0_hstraight); step_node_load raw, hmNode; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hQ _) (fun hopOrB => ?_)
  have hopOr : nr.op = NodeOp.or.toUInt16 :=
    hopOrIff.mp (bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hopOrB; exact hopOrB))
  c0_hstraight; refine wp_jnz_split' (fun har2B => ?_) (fun _ => ?_)
  · have har2 : nr.ar = .inline2 :=
      har2Iff.mp (of_decide_eq_true (by dsimp only [Arg.val] at har2B; exact har2B))
    have ⟨ha0Lt, ha1Lt⟩ : nr.a0.toNat < cur.toNat ∧ nr.a1.toNat < cur.toNat := by
      rcases hInl2B har2 with ⟨hdt, _⟩ | ⟨_, h0, h1⟩
      · rw [hopOr] at hdt; cases hdt
      · exact ⟨h0, h1⟩
    (try c0_hstraight); step_node_load raw, hmNode; rw [ha0Eq]; (try c0_hstraight)
    refine arr_wp_call_node_addr_ctx hAddr hctx hm rfl rfl (nid := nr.a0.toNat) (by omega)
      (by dsimp only [Arg.val]; exact UInt32.toNat_toBitVec _)
      fun _ RnodeL _ hmNodeL => ?_
    let rawL := rawNodeRec in0 cert nr.a0.toNat
    (try c0_hstraight); step_node_load rawL, hmNodeL; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hQ _) (fun _ => ?_)
    (try c0_hstraight); step_node_load raw, hmNode; rw [ha1Eq]; c0_hfast_nogrp_nobound
    exact ih (nr.a1.toBitVec, budget - (1 : Val i64), ())
      (by dsimp only; rw [hbudDec]; omega)
      (by dsimp only; rw [UInt32.toNat_toBitVec]; omega)
  · c0_hstraight
    refine wp_jnz_split' (fun har3B => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact hQ _)
    have har3 : nr.ar = .pooled :=
      har3Iff.mp (of_decide_eq_true (by dsimp only [Arg.val] at har3B; exact har3B))
    rcases hPoolB har3 with ⟨hpoolSz, ⟨hdt, _⟩ | ⟨_, _, hchildLt⟩⟩
    · rw [hopOr] at hdt; cases hdt
    (try c0_hstraight)
    refine arr_wp_call_pool_base_ctx hPoolBase cur.toNat hctx hm rfl rfl rfl ?_
    refine wp_loop_inv_same (ts := [i32])
      (fun (k, ()) => k.toNat ≤ nr.a1.toNat)
      (fun (k, ()) => nr.a1.toNat - k.toNat)
      (fun _ hJk => by c0_hfast_nogrp_nobound; exact hJk (0#32, ()) (Nat.zero_le _))
      (fun _ (k, ()) hkLe ihK => ?_)
    (try c0_hstraight); step_node_load raw, hmNode; rw [ha1Eq]; c0_hstraight
    refine wp_jnz_split' (fun hkLtB => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact hQ _)
    have hkLt : k.toNat < nr.a1.toNat := by
      dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at hkLtB
      simpa [BitVec.ult, UInt32.toNat_toBitVec] using hkLtB
    dsimp only [d] at hpoolSz ⊢
    have hidxLt : nr.a0.toNat + k.toNat <
        ((⟨p, c⟩ : DagView).poolForNode cur.toNat).size := by omega
    (try c0_hstraight); step_node_load raw, hmNode; rw [ha0Eq]; (try c0_hstraight)
    refine arr_wp_call_rd_pool_at hRd32 hctx hm rfl
      (idx := nr.a0.toNat + k.toNat)
      (by dsimp only [Arg.val]; rw [arr_bv64_sw_add_toNat, UInt32.toNat_toBitVec])
      hidxLt ?_
    let lk := ((⟨p, c⟩ : DagView).poolForNode cur.toNat)[nr.a0.toNat + k.toNat]'hidxLt
    have hlkLt : lk.toNat < p.nodes.size + c.nodesX.size := by
      have := hchildLt k.toNat hkLt hidxLt; dsimp only [lk]; omega
    (try c0_hstraight)
    refine arr_wp_call_node_addr_ctx hAddr hctx hm rfl rfl hlkLt
      (by dsimp only [Arg.val]; exact UInt32.toNat_toBitVec _)
      fun _ RnodeK _ hmNodeK => ?_
    let rawK := rawNodeRec in0 cert lk.toNat
    (try c0_hstraight); step_node_load rawK, hmNodeK; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hQ _) (fun _ => ?_)
    c0_hfast_nogrp_nobound
    have ha1Lt32 : nr.a1.toNat < 2 ^ 32 := by
      simpa [UInt32.toNat_toBitVec] using nr.a1.toBitVec.isLt
    have hkSucc : (k + (1 : Val i32)).toNat = k.toNat + 1 :=
      arr_bv32_succ_toNat (by omega)
    exact ihK (k + (1 : Val i32), ()) (by dsimp only; rw [hkSucc]; omega)
      (by dsimp only; rw [hkSucc]; omega)

#assert_std3 cpc_arr_find_pos_eq_wp

/-! ## 3. `cpc_arr_verify_row1_dir` & `cpc_arr_check_row1` (`0x00B2`) -/

public theorem cpc_arr_verify_row1_dir_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hJust : Γ.Has "cpc_arr_justify_eq" cpcArrJustifyEqSpec)
    (hEqOrJ : Γ.Has "cpc_arr_eq_or_just" cpcArrEqOrJustSpec) :
    ∀ xs m Q X, cpcArrVerifyRow1DirSpec xs m Q X →
      Func.wp Γ cpc_arr_verify_row1_dir_body xs m Q X := by
  rintro ⟨workPtr, stepPtr, t1, t2, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen,
     in0, cert, p, rom, c, allSorts, allSyms, allNodes, stepIdx, pos,
     ws, s, premTerms, F, hstepPtr, hact, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  let d : DagView := ⟨p, c⟩
  have hdNodes : d.nNodes = p.nodes.size + c.nodesX.size := rfl
  have hactCopy := hact
  rcases hact with ⟨hctx, _, _, hstEq, _, _, _, _, _, _, _, _, _, _⟩
  have hinv := rawDagCtx_inv hctx
  have hdagC := hctx.1.2.2; simp only [↓reduceIte] at hdagC
  have htotN32 : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32 := by
    have ht := hdagC.2.2.2.2; rw [← hinv.2.2.1, ← hinv.2.2.2.1] at ht
    exact Nat.lt_trans ht (by decide)
  have htotNEq : p.nodes.size + c.nodesX.size =
      p.header.nNodes.toNat + c.header.nNodesX.toNat := by
    rw [hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.2.2.1]
  obtain ⟨Rst, hmSt⟩ := arr_cpcWork_state_sep hm
  have hmIC : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      (CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat -
          (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F)) m :=
    sep_cast hm (by ac_rfl)
  have hstIn0 : ws.state.in0_ptr = in0Ptr := by rw [hstEq]; rfl
  have hstCert : ws.state.cert_ptr = certPtr := by rw [hstEq]; rfl
  have hstTotN : ws.state.total_nodes.toNat = p.nodes.size + c.nodesX.size := by
    rw [htotNEq, hstEq]; dsimp only [mkExpectedCpcState]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htotN32]
  unfold Func.wp cpc_arr_verify_row1_dir_body
  (try c0_hstraight); step_st_arr hmSt; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun ht1B => ?_)
  (try c0_hstraight); step_st_arr hmSt; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun ht2B => ?_)
  have ht1Lt : t1.toNat < p.nodes.size + c.nodesX.size := by
    have h1 : t1.toNat < ws.state.total_nodes.toNat := by
      dsimp only [Arg.val] at ht1B; simpa [BitVec.ule] using ht1B
    omega
  have ht2Lt : t2.toNat < p.nodes.size + c.nodesX.size := by
    have h2 : t2.toNat < ws.state.total_nodes.toNat := by
      dsimp only [Arg.val] at ht2B; simpa [BitVec.ule] using ht2B
    omega
  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hJust
  refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
    allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms, F,
    hstepPtr, hactCopy, hm, fun rJ hrJ01 hrJOk => ?_⟩
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hrJ1B => ?_)
  have hNeJ : DagArrJustifiesEq d premTerms s.header.concl
      (UInt32.ofBitVec t1) (UInt32.ofBitVec t2) true := by
    have hrJ1 : rJ = 1#64 := by
      rcases hrJ01 with rfl | rfl
      · dsimp only [Arg.val] at hrJ1B; simp at hrJ1B
      · rfl
    simpa using hrJOk hrJ1
  (try c0_hstraight); step_st_arr hmSt
  (try c0_hstraight); step_st_arr hmSt; rw [hstIn0, hstCert]
  (try c0_hstraight)
  refine arr_wp_call_node_addr_ctx hAddr hctx hmIC rfl rfl ht1Lt rfl
    fun nr1 Rnode1 hnr1 hmNode1 => ?_
  (try c0_hstraight)
  refine arr_wp_call_node_addr_ctx hAddr hctx hmIC rfl rfl ht2Lt rfl
    fun nr2 Rnode2 hnr2 hmNode2 => ?_
  let raw1 := rawNodeRec in0 cert t1.toNat
  let raw2 := rawNodeRec in0 cert t2.toNat
  have hnb1 := nodeRec_bounds_of_rawDagCtx hctx (by rw [hdNodes]; exact ht1Lt) hnr1
  have hnb2 := nodeRec_bounds_of_rawDagCtx hctx (by rw [hdNodes]; exact ht2Lt) hnr2
  rcases hnb1 with ⟨_, _, _, _, ha0Eq1, ha1Eq1, hsidEq1, hopLo1, hopHi1, _, _, _, hInl2B1,
    hPoolB1, _⟩
  rcases hnb2 with ⟨_, _, _, _, ha0Eq2, ha1Eq2, hsidEq2, hopLo2, hopHi2, _, _, _, hInl2B2,
    hPoolB2, _⟩
  (try c0_hstraight); step_node_load raw1, hmNode1
  (try c0_hstraight); step_node_load raw2, hmNode2
  (try c0_hstraight); step_node_load raw1, hmNode1
  (try c0_hstraight); step_node_load raw2, hmNode2
  rw [hsidEq1, hsidEq2]
  -- 1. `if (op_ar1 == want_sel)` block
  refine wp_join0_same True (fun _ _ => ?_) (fun _ hJAfterSel => ?_)
  · (try dsimp only [Blocks.get])
    -- 2. `if (op_ar1 == want_cst && op_ar2 == want_cst && sid1 == sid2)` block
    refine wp_join0_same True (fun _ _ => ?_) (fun _ hJAfterCst => ?_)
    · (try dsimp only [Blocks.get])
      -- 3. `if (op_ar1 == want_st && op_ar2 == want_st && sid1 == sid2)` block
      refine wp_join0_same True
        (fun _ _ => by (try dsimp only [Blocks.get]); c0_hfast_nogrp_nobound; exact herr0)
        (fun _ hJEnd => ?_)
      c0_hstraight
      refine wp_jnz_split' (fun hst1B => ?_)
        (fun _ => by c0_hfast_nogrp_nobound; exact hJEnd trivial)
      c0_hstraight
      refine wp_jnz_split' (fun hst2B => ?_)
        (fun _ => by c0_hfast_nogrp_nobound; exact hJEnd trivial)
      c0_hstraight
      refine wp_jnz_split' (fun hsidB => ?_)
        (fun _ => by c0_hfast_nogrp_nobound; exact hJEnd trivial)
      rcases arr_op_ar_of_eq hopLo1 hopHi1 NodeOp.arrayStore.toUInt16 .pooled
          (of_decide_eq_true (by dsimp only [Arg.val] at hst1B; exact hst1B)) with ⟨harSt1, hopSt1⟩
      rcases arr_op_ar_of_eq hopLo2 hopHi2 NodeOp.arrayStore.toUInt16 .pooled
          (of_decide_eq_true (by dsimp only [Arg.val] at hst2B; exact hst2B)) with ⟨harSt2, hopSt2⟩
      have hsidEq : nr1.sortId = nr2.sortId := UInt32.toBitVec_inj.mp
        (of_decide_eq_true (by dsimp only [Arg.val] at hsidB; exact hsidB))
      refine wp_join0_same True
        (fun _ _ => by (try dsimp only [Blocks.get]); c0_hfast_nogrp_nobound; exact hJEnd trivial)
        (fun _ hJSt3 => ?_)
      (try c0_hstraight); step_node_load raw1, hmNode1; rw [ha1Eq1]; c0_hstraight
      refine wp_jnz_split' (fun ha13_1B => ?_)
        (fun _ => by c0_hfast_nogrp_nobound; exact hJSt3 trivial)
      (try c0_hstraight); step_node_load raw2, hmNode2; rw [ha1Eq2]; c0_hstraight
      refine wp_jnz_split' (fun ha13_2B => ?_)
        (fun _ => by c0_hfast_nogrp_nobound; exact hJSt3 trivial)
      have ha3_1 : nr1.a1.toNat = 3 := by
        have h := congrArg BitVec.toNat
          (of_decide_eq_true (by dsimp only [Arg.val] at ha13_1B; exact ha13_1B))
        rw [UInt32.toNat_toBitVec] at h; exact h
      have ha3_2 : nr2.a1.toNat = 3 := by
        have h := congrArg BitVec.toNat
          (of_decide_eq_true (by dsimp only [Arg.val] at ha13_2B; exact ha13_2B))
        rw [UInt32.toNat_toBitVec] at h; exact h
      have hpSz1 : nr1.a0.toNat + 3 ≤ ((⟨p, c⟩ : DagView).poolForNode t1.toNat).size := by
        have h := (hPoolB1 harSt1).1; omega
      have hpSz2 : nr2.a0.toNat + 3 ≤ ((⟨p, c⟩ : DagView).poolForNode t2.toNat).size := by
        have h := (hPoolB2 harSt2).1; omega
      (try c0_hstraight)
      refine arr_wp_call_pool_base_ctx hPoolBase t1.toNat hctx hmIC rfl rfl rfl ?_
      (try c0_hstraight)
      refine arr_wp_call_pool_base_ctx hPoolBase t2.toNat hctx hmIC rfl rfl rfl ?_
      (try c0_hstraight); step_node_load raw1, hmNode1; rw [ha0Eq1]; (try c0_hstraight)
      refine arr_wp_call_rd_pool_at hRd32 hctx hmIC rfl (idx := nr1.a0.toNat)
        (by dsimp only [Arg.val]; rw [bv32_setWidth64_toNat, UInt32.toNat_toBitVec]) (by omega) ?_
      (try c0_hstraight); step_node_load raw1, hmNode1; rw [ha0Eq1]; (try c0_hstraight)
      refine arr_wp_call_rd_pool_at hRd32 hctx hmIC rfl (idx := nr1.a0.toNat + 1)
        (by dsimp only [Arg.val]; rw [arr_bv64_sw_add1_toNat, UInt32.toNat_toBitVec]) (by omega) ?_
      (try c0_hstraight); step_node_load raw1, hmNode1; rw [ha0Eq1]; (try c0_hstraight)
      refine arr_wp_call_rd_pool_at hRd32 hctx hmIC rfl (idx := nr1.a0.toNat + 2)
        (by dsimp only [Arg.val]; rw [arr_bv64_sw_add2_toNat, UInt32.toNat_toBitVec]) (by omega) ?_
      (try c0_hstraight); step_node_load raw2, hmNode2; rw [ha0Eq2]; (try c0_hstraight)
      refine arr_wp_call_rd_pool_at hRd32 hctx hmIC rfl (idx := nr2.a0.toNat)
        (by dsimp only [Arg.val]; rw [bv32_setWidth64_toNat, UInt32.toNat_toBitVec]) (by omega) ?_
      (try c0_hstraight); step_node_load raw2, hmNode2; rw [ha0Eq2]; (try c0_hstraight)
      refine arr_wp_call_rd_pool_at hRd32 hctx hmIC rfl (idx := nr2.a0.toNat + 1)
        (by dsimp only [Arg.val]; rw [arr_bv64_sw_add1_toNat, UInt32.toNat_toBitVec]) (by omega) ?_
      (try c0_hstraight); step_node_load raw2, hmNode2; rw [ha0Eq2]; (try c0_hstraight)
      refine arr_wp_call_rd_pool_at hRd32 hctx hmIC rfl (idx := nr2.a0.toNat + 2)
        (by dsimp only [Arg.val]; rw [arr_bv64_sw_add2_toNat, UInt32.toNat_toBitVec]) (by omega) ?_
      let b1 := ((⟨p, c⟩ : DagView).poolForNode t1.toNat)[nr1.a0.toNat]'(by omega)
      let i1 := ((⟨p, c⟩ : DagView).poolForNode t1.toNat)[nr1.a0.toNat + 1]'(by omega)
      let v1 := ((⟨p, c⟩ : DagView).poolForNode t1.toNat)[nr1.a0.toNat + 2]'(by omega)
      let b2 := ((⟨p, c⟩ : DagView).poolForNode t2.toNat)[nr2.a0.toNat]'(by omega)
      let i2 := ((⟨p, c⟩ : DagView).poolForNode t2.toNat)[nr2.a0.toNat + 1]'(by omega)
      let v2 := ((⟨p, c⟩ : DagView).poolForNode t2.toNat)[nr2.a0.toNat + 2]'(by omega)
      (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hEqOrJ
      refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
        allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms, F,
        hstepPtr, hactCopy, hm, fun rb _ hrbOk => ?_⟩
      c0_hstraight
      refine wp_jnz_split' (fun hrb1B => ?_)
        (fun _ => by c0_hfast_nogrp_nobound; exact hJSt3 trivial)
      have hbJ : DagArrEqOrJust d premTerms s.header.concl b1 b2 :=
        by simpa using hrbOk (of_decide_eq_true (by dsimp only [Arg.val] at hrb1B; exact hrb1B))
      (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hEqOrJ
      refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
        allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms, F,
        hstepPtr, hactCopy, hm, fun ri _ hriOk => ?_⟩
      c0_hstraight
      refine wp_jnz_split' (fun hri1B => ?_)
        (fun _ => by c0_hfast_nogrp_nobound; exact hJSt3 trivial)
      have hiJ : DagArrEqOrJust d premTerms s.header.concl i1 i2 :=
        by simpa using hriOk (of_decide_eq_true (by dsimp only [Arg.val] at hri1B; exact hri1B))
      (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hEqOrJ
      refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
        allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms, F,
        hstepPtr, hactCopy, hm, fun rv _ hrvOk => ?_⟩
      c0_hstraight
      refine wp_jnz_split' (fun hrv1B => ?_)
        (fun _ => by c0_hfast_nogrp_nobound; exact hJSt3 trivial)
      have hvJ : DagArrEqOrJust d premTerms s.header.concl v1 v2 :=
        by simpa using hrvOk (of_decide_eq_true (by dsimp only [Arg.val] at hrv1B; exact hrv1B))
      c0_hfast_nogrp_nobound
      refine hQ 1#64 (Or.inr rfl) fun _ => ⟨by rw [hdNodes]; exact ht1Lt,
        by rw [hdNodes]; exact ht2Lt, hNeJ, Or.inr (Or.inr (Or.inr (Or.inr
          ⟨b1, i1, v1, b2, i2, v2, nr1, nr2,
           ⟨nr1, by rw [hdNodes]; exact ht1Lt, hnr1, harSt1, hopSt1, ha3_1,
            Array.getElem?_eq_getElem _, Array.getElem?_eq_getElem _, Array.getElem?_eq_getElem _⟩,
           ⟨nr2, by rw [hdNodes]; exact ht2Lt, hnr2, harSt2, hopSt2, ha3_2,
            Array.getElem?_eq_getElem _, Array.getElem?_eq_getElem _, Array.getElem?_eq_getElem _⟩,
           hnr1, hnr2, hsidEq, hbJ, hiJ, hvJ⟩)))⟩
    · c0_hstraight
      refine wp_jnz_split' (fun hcst1B => ?_)
        (fun _ => by c0_hfast_nogrp_nobound; exact hJAfterCst trivial)
      c0_hstraight
      refine wp_jnz_split' (fun hcst2B => ?_)
        (fun _ => by c0_hfast_nogrp_nobound; exact hJAfterCst trivial)
      c0_hstraight
      refine wp_jnz_split' (fun hsidB => ?_)
        (fun _ => by c0_hfast_nogrp_nobound; exact hJAfterCst trivial)
      rcases arr_op_ar_of_eq hopLo1 hopHi1 NodeOp.arrayConst.toUInt16 .inline1
          (of_decide_eq_true (by dsimp only [Arg.val] at hcst1B; exact hcst1B)) with
        ⟨harC1, hopC1⟩
      rcases arr_op_ar_of_eq hopLo2 hopHi2 NodeOp.arrayConst.toUInt16 .inline1
          (of_decide_eq_true (by dsimp only [Arg.val] at hcst2B; exact hcst2B)) with
        ⟨harC2, hopC2⟩
      have hsidEq : nr1.sortId = nr2.sortId := UInt32.toBitVec_inj.mp
        (of_decide_eq_true (by dsimp only [Arg.val] at hsidB; exact hsidB))
      (try c0_hstraight); step_node_load raw1, hmNode1; rw [ha0Eq1]
      (try c0_hstraight); step_node_load raw2, hmNode2; rw [ha0Eq2]
      (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hEqOrJ
      refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
        allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms, F,
        hstepPtr, hactCopy, hm, fun rv hrv01 hrvOk => ?_⟩
      c0_hfast_nogrp_nobound
      refine hQ rv hrv01 fun h1 => ⟨by rw [hdNodes]; exact ht1Lt,
        by rw [hdNodes]; exact ht2Lt, hNeJ, Or.inr (Or.inr (Or.inr (Or.inl
          ⟨nr1.a0, nr2.a0, nr1, nr2,
           ⟨nr1, by rw [hdNodes]; exact ht1Lt, hnr1, harC1, hopC1, rfl⟩,
           ⟨nr2, by rw [hdNodes]; exact ht2Lt, hnr2, harC2, hopC2, rfl⟩,
           hnr1, hnr2, hsidEq, by simpa using hrvOk h1⟩)))⟩
  · c0_hstraight
    refine wp_jnz_split' (fun hsel1B => ?_)
      (fun _ => by c0_hfast_nogrp_nobound; exact hJAfterSel trivial)
    rcases arr_op_ar_of_eq hopLo1 hopHi1 NodeOp.arraySelect.toUInt16 .inline2
        (of_decide_eq_true (by dsimp only [Arg.val] at hsel1B; exact hsel1B)) with
      ⟨harSel1, hopSel1⟩
    have ⟨harr1Lt, hidx1Lt⟩ : nr1.a0.toNat < t1.toNat ∧ nr1.a1.toNat < t1.toNat := by
      rcases hInl2B1 harSel1 with ⟨hdt, _⟩ | ⟨_, h0, h1⟩
      · rw [hopSel1] at hdt; cases hdt
      · exact ⟨h0, h1⟩
    have hsel1 : DagIsSelectNode d (UInt32.ofBitVec t1) nr1.a0 nr1.a1 :=
      ⟨nr1, by rw [hdNodes]; exact ht1Lt, hnr1, harSel1, hopSel1, rfl, rfl⟩
    (try c0_hstraight); step_node_load raw1, hmNode1; rw [ha0Eq1]
    (try c0_hstraight); step_node_load raw1, hmNode1; rw [ha1Eq1]
    (try c0_hstraight)
    refine arr_wp_call_node_addr_ctx hAddr hctx hmIC rfl rfl (nid := nr1.a0.toNat) (by omega)
      (by dsimp only [Arg.val]; exact UInt32.toNat_toBitVec _)
      fun arRec RnodeA harRec hmNodeA => ?_
    let rawA := rawNodeRec in0 cert nr1.a0.toNat
    have hnbA := nodeRec_bounds_of_rawDagCtx hctx (by rw [hdNodes]; omega) harRec
    rcases hnbA with ⟨_, _, _, _, ha0EqA, ha1EqA, hsidEqA, hopLoA, hopHiA, _, _, _, _, hPoolBA, _⟩
    -- 1a. `if (ar_rec->op_ar == want_st && ar_rec->a1 == 3u)`
    refine wp_join0_same True (fun _ _ => ?_) (fun _ hJAfterRow1 => ?_)
    · (try dsimp only [Blocks.get])
      -- 1b. `if (ar_rec->op_ar == want_cst)`
      refine wp_join0_same True (fun _ _ => ?_) (fun _ hJAfterCstR => ?_)
      · (try dsimp only [Blocks.get])
        -- 1c. `if (op_ar2 == want_sel && sid1 == sid2)`
        refine wp_join0_same True
          (fun _ _ => by
            (try dsimp only [Blocks.get]); c0_hfast_nogrp_nobound; exact hJAfterSel trivial)
          (fun _ hJSel2 => ?_)
        c0_hstraight
        refine wp_jnz_split' (fun hsel2B => ?_)
          (fun _ => by c0_hfast_nogrp_nobound; exact hJSel2 trivial)
        c0_hstraight
        refine wp_jnz_split' (fun _ => ?_)
          (fun _ => by c0_hfast_nogrp_nobound; exact hJSel2 trivial)
        rcases arr_op_ar_of_eq hopLo2 hopHi2 NodeOp.arraySelect.toUInt16 .inline2
            (of_decide_eq_true (by dsimp only [Arg.val] at hsel2B; exact hsel2B)) with
          ⟨harSel2, hopSel2⟩
        have ⟨harr2Lt, _⟩ : nr2.a0.toNat < t2.toNat ∧ nr2.a1.toNat < t2.toNat := by
          rcases hInl2B2 harSel2 with ⟨hdt, _⟩ | ⟨_, h0, h1⟩
          · rw [hopSel2] at hdt; cases hdt
          · exact ⟨h0, h1⟩
        have hsel2 : DagIsSelectNode d (UInt32.ofBitVec t2) nr2.a0 nr2.a1 :=
          ⟨nr2, by rw [hdNodes]; exact ht2Lt, hnr2, harSel2, hopSel2, rfl, rfl⟩
        (try c0_hstraight); step_node_load raw2, hmNode2; rw [ha0Eq2]
        (try c0_hstraight); step_node_load raw2, hmNode2; rw [ha1Eq2]
        (try c0_hstraight)
        refine arr_wp_call_node_addr_ctx hAddr hctx hmIC rfl rfl (nid := nr2.a0.toNat) (by omega)
          (by dsimp only [Arg.val]; exact UInt32.toNat_toBitVec _)
          fun ar2Rec RnodeA2 har2Rec hmNodeA2 => ?_
        let rawA2 := rawNodeRec in0 cert nr2.a0.toNat
        have hnbA2 := nodeRec_bounds_of_rawDagCtx hctx (by rw [hdNodes]; omega) har2Rec
        have hsidEqA2 := hnbA2.2.2.2.2.2.2.1
        (try c0_hstraight); step_node_load rawA, hmNodeA
        (try c0_hstraight); step_node_load rawA2, hmNodeA2
        rw [hsidEqA, hsidEqA2]; c0_hstraight
        refine wp_jnz_split' (fun hasidB => ?_)
          (fun _ => by c0_hfast_nogrp_nobound; exact hJSel2 trivial)
        have hasidEq : arRec.sortId = ar2Rec.sortId := UInt32.toBitVec_inj.mp
          (of_decide_eq_true (by dsimp only [Arg.val] at hasidB; exact hasidB))
        (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hEqOrJ
        refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
          allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms, F,
          hstepPtr, hactCopy, hm, fun ra _ hraOk => ?_⟩
        c0_hstraight
        refine wp_jnz_split' (fun hra1B => ?_)
          (fun _ => by c0_hfast_nogrp_nobound; exact hJSel2 trivial)
        have haJ : DagArrEqOrJust d premTerms s.header.concl nr1.a0 nr2.a0 :=
          by simpa using hraOk (of_decide_eq_true (by dsimp only [Arg.val] at hra1B; exact hra1B))
        (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hEqOrJ
        refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
          allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms, F,
          hstepPtr, hactCopy, hm, fun ri _ hriOk => ?_⟩
        c0_hstraight
        refine wp_jnz_split' (fun hri1B => ?_)
          (fun _ => by c0_hfast_nogrp_nobound; exact hJSel2 trivial)
        have hiJ : DagArrEqOrJust d premTerms s.header.concl nr1.a1 nr2.a1 :=
          by simpa using hriOk (of_decide_eq_true (by dsimp only [Arg.val] at hri1B; exact hri1B))
        c0_hfast_nogrp_nobound
        exact hQ 1#64 (Or.inr rfl) fun _ => ⟨by rw [hdNodes]; exact ht1Lt,
          by rw [hdNodes]; exact ht2Lt, hNeJ, Or.inr (Or.inr (Or.inl
            ⟨nr1.a0, nr1.a1, nr2.a0, nr2.a1, arRec, ar2Rec,
             hsel1, hsel2, harRec, har2Rec, hasidEq, haJ, hiJ⟩))⟩
      · (try c0_hstraight); step_node_load rawA, hmNodeA; c0_hstraight
        refine wp_jnz_split' (fun hcstAB => ?_)
          (fun _ => by c0_hfast_nogrp_nobound; exact hJAfterCstR trivial)
        rcases arr_op_ar_of_eq hopLoA hopHiA NodeOp.arrayConst.toUInt16 .inline1
            (of_decide_eq_true (by dsimp only [Arg.val] at hcstAB; exact hcstAB)) with
          ⟨harCA, hopCA⟩
        (try c0_hstraight); step_node_load rawA, hmNodeA; rw [ha0EqA]; c0_hstraight
        refine wp_jnz_split' (fun hcvalEqB => ?_)
          (fun _ => by c0_hfast_nogrp_nobound; exact hJAfterCstR trivial)
        have hcvalEq : arRec.a0 = UInt32.ofBitVec t2 := by
          have h := of_decide_eq_true (by dsimp only [Arg.val] at hcvalEqB; exact hcvalEqB)
          exact UInt32.toBitVec_inj.mp h
        c0_hfast_nogrp_nobound
        exact hQ 1#64 (Or.inr rfl) fun _ => ⟨by rw [hdNodes]; exact ht1Lt,
          by rw [hdNodes]; exact ht2Lt, hNeJ, Or.inr (Or.inl
            ⟨nr1.a0, nr1.a1, hsel1,
             ⟨arRec, by rw [hdNodes]; omega, harRec, harCA, hopCA, hcvalEq⟩⟩)⟩
    · (try c0_hstraight); step_node_load rawA, hmNodeA; c0_hstraight
      refine wp_jnz_split' (fun hstAB => ?_)
        (fun _ => by c0_hfast_nogrp_nobound; exact hJAfterRow1 trivial)
      (try c0_hstraight); step_node_load rawA, hmNodeA; rw [ha1EqA]; c0_hstraight
      refine wp_jnz_split' (fun ha3AB => ?_)
        (fun _ => by c0_hfast_nogrp_nobound; exact hJAfterRow1 trivial)
      rcases arr_op_ar_of_eq hopLoA hopHiA NodeOp.arrayStore.toUInt16 .pooled
          (of_decide_eq_true (by dsimp only [Arg.val] at hstAB; exact hstAB)) with
        ⟨harStA, hopStA⟩
      have ha3A : arRec.a1.toNat = 3 := by
        have h := congrArg BitVec.toNat
          (of_decide_eq_true (by dsimp only [Arg.val] at ha3AB; exact ha3AB))
        rw [UInt32.toNat_toBitVec] at h; exact h
      have hpSzA : arRec.a0.toNat + 3 ≤ ((⟨p, c⟩ : DagView).poolForNode nr1.a0.toNat).size := by
        have h := (hPoolBA harStA).1; omega
      (try c0_hstraight)
      refine arr_wp_call_pool_base_ctx hPoolBase nr1.a0.toNat hctx hmIC rfl rfl
        (by dsimp only [Arg.val]; exact UInt32.toNat_toBitVec _) ?_
      (try c0_hstraight); step_node_load rawA, hmNodeA; rw [ha0EqA]; (try c0_hstraight)
      refine arr_wp_call_rd_pool_at hRd32 hctx hmIC rfl (idx := arRec.a0.toNat + 1)
        (by dsimp only [Arg.val]; rw [arr_bv64_sw_add1_toNat, UInt32.toNat_toBitVec]) (by omega) ?_
      (try c0_hstraight); step_node_load rawA, hmNodeA; rw [ha0EqA]; (try c0_hstraight)
      refine arr_wp_call_rd_pool_at hRd32 hctx hmIC rfl (idx := arRec.a0.toNat + 2)
        (by dsimp only [Arg.val]; rw [arr_bv64_sw_add2_toNat, UInt32.toNat_toBitVec]) (by omega) ?_
      let baseA := ((⟨p, c⟩ : DagView).poolForNode nr1.a0.toNat)[arRec.a0.toNat]'(by omega)
      let stIdx := ((⟨p, c⟩ : DagView).poolForNode nr1.a0.toNat)[arRec.a0.toNat + 1]'(by omega)
      let stVal := ((⟨p, c⟩ : DagView).poolForNode nr1.a0.toNat)[arRec.a0.toNat + 2]'(by omega)
      c0_hstraight
      refine wp_jnz_split' (fun hvalEqB => ?_)
        (fun _ => by c0_hfast_nogrp_nobound; exact hJAfterRow1 trivial)
      have hvalEq : stVal = UInt32.ofBitVec t2 :=
        UInt32.toBitVec_inj.mp
          (of_decide_eq_true (by dsimp only [Arg.val] at hvalEqB; exact hvalEqB))
      (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hEqOrJ
      refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
        allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms, F,
        hstepPtr, hactCopy, hm, fun rIdx _ hrIdxOk => ?_⟩
      c0_hstraight
      refine wp_jnz_split' (fun hrIdx1B => ?_)
        (fun _ => by c0_hfast_nogrp_nobound; exact hJAfterRow1 trivial)
      have hIdxJ : DagArrEqOrJust d premTerms s.header.concl stIdx nr1.a1 :=
        by simpa using hrIdxOk (of_decide_eq_true (by dsimp [Arg.val] at hrIdx1B; exact hrIdx1B))
      c0_hfast_nogrp_nobound
      refine hQ 1#64 (Or.inr rfl) fun _ => ⟨by rw [hdNodes]; exact ht1Lt,
        by rw [hdNodes]; exact ht2Lt, hNeJ, Or.inl
          ⟨nr1.a0, nr1.a1, baseA, stIdx, hsel1,
           ⟨arRec, by rw [hdNodes]; omega, harRec, harStA, hopStA, ha3A,
            Array.getElem?_eq_getElem _, Array.getElem?_eq_getElem _, ?_⟩,
           hIdxJ⟩⟩
      rw [← hvalEq]; exact Array.getElem?_eq_getElem _

#assert_std3 cpc_arr_verify_row1_dir_wp

public theorem cpc_arr_check_row1_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hFindEq : Γ.Has "cpc_arr_find_pos_eq" cpcArrFindPosEqSpec)
    (hVerDir : Γ.Has "cpc_arr_verify_row1_dir" cpcArrVerifyRow1DirSpec) :
    ∀ xs m Q X, cpcArrCheckRow1Spec xs m Q X →
      Func.wp Γ cpc_arr_check_row1_body xs m Q X := by
  rintro ⟨workPtr, stepPtr, concl, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen,
     in0, cert, p, rom, c, allSorts, allSyms, allNodes, stepIdx, pos,
     ws, s, premTerms, F, hstepPtr, hconclEq, hact, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hactCopy := hact
  rcases hact with ⟨hctx, _, _, hstEq, _, _, _, _, _, _, _, _, hconclLt, _⟩
  have hinv := rawDagCtx_inv hctx
  have hdagC := hctx.1.2.2; simp only [↓reduceIte] at hdagC
  have htotN32 : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32 := by
    have ht := hdagC.2.2.2.2; rw [← hinv.2.2.1, ← hinv.2.2.2.1] at ht
    exact Nat.lt_trans ht (by decide)
  have htotNEq : p.nodes.size + c.nodesX.size =
      p.header.nNodes.toNat + c.header.nNodesX.toNat := by
    rw [hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.2.2.1]
  obtain ⟨Rst, hmSt⟩ := arr_cpcWork_state_sep hm
  have hmIC : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      (CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat -
          (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F)) m :=
    sep_cast hm (by ac_rfl)
  have hstIn0 : ws.state.in0_ptr = in0Ptr := by rw [hstEq]; rfl
  have hstCert : ws.state.cert_ptr = certPtr := by rw [hstEq]; rfl
  have hstTotN : ws.state.total_nodes.toNat = p.nodes.size + c.nodesX.size := by
    rw [htotNEq, hstEq]; dsimp only [mkExpectedCpcState]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htotN32]
  have hconclSz : concl.toNat < p.nodes.size + c.nodesX.size := by
    rw [hconclEq, UInt32.toNat_toBitVec]; omega
  unfold Func.wp cpc_arr_check_row1_body
  (try c0_hstraight); step_st_arr hmSt
  (try c0_hstraight); step_st_arr hmSt; rw [hstIn0, hstCert]
  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hFindEq
  refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, _,
    hctx, hconclSz, hmIC, fun eqTid => ?_⟩
  (try c0_hstraight); step_st_arr hmSt; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun heqLtB => ?_)
  have heqLt : eqTid.toNat < p.nodes.size + c.nodesX.size := by
    have h1 : eqTid.toNat < ws.state.total_nodes.toNat := by
      dsimp only [Arg.val] at heqLtB; simpa [BitVec.ule] using heqLtB
    omega
  (try c0_hstraight)
  refine arr_wp_call_node_addr_ctx hAddr hctx hmIC rfl rfl heqLt rfl
    fun enr Rnode henr hmNode => ?_
  let rawE := rawNodeRec in0 cert eqTid.toNat
  (try c0_hstraight); step_node_load rawE, hmNode; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun _ => ?_)
  (try c0_hstraight); step_node_load rawE, hmNode
  (try c0_hstraight); step_node_load rawE, hmNode
  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hVerDir
  refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
    allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms, F,
    hstepPtr, hactCopy, hm, fun r1 hr101 hr1Ok => ?_⟩
  c0_hstraight; refine wp_jnz_split' (fun hr1B => ?_) (fun _ => ?_)
  · c0_hfast_nogrp_nobound
    have hr1Eq : r1 = 1#64 := of_decide_eq_true (by dsimp only [Arg.val] at hr1B; exact hr1B)
    exact hQ 1#64 (Or.inr rfl) (fun _ => ⟨_, _, hr1Ok hr1Eq⟩)
  · (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hVerDir
    refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
      allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms, F,
      hstepPtr, hactCopy, hm, fun r2 hr201 hr2Ok => ?_⟩
    c0_hfast_nogrp_nobound
    exact hQ r2 hr201 fun h2 => ⟨_, _, hr2Ok h2⟩

#assert_std3 cpc_arr_check_row1_wp

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules
