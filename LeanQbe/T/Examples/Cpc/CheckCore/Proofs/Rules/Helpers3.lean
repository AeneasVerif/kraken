/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.DagProj
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.RulesSubMeta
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
# FrameCalc WP Proofs: Worklist Closedness, Substitution, & Quantifier Dispatch (`Rules.Helpers3`)
Proves `<= std3` FrameCalc WP soundness (`cpc_term_is_closed_wp`, `cpc_check_subst_iter_quant_wp`,
`cpc_check_dt_quant_wp`) for `Cpc.CheckCore.Src.Rules`.
-/
set_option autoImplicit false
set_option framecalc.check true
namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules
open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32 LeanQbe.T.FC.Ext LeanQbe.T.Native
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC
/-! ## 1. Workspace Scratch Carve/Restore, `array32` Load/Store, & `RawDagCtx` Steppers -/
private theorem bv32_succ_toNat {x : BitVec 32} (h : x.toNat + 1 < 2 ^ 32) : (x + 1#32).toNat =
    x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt h]
private theorem bv32_succ_val_toNat {x : BitVec 32} (h : x.toNat + 1 < 2 ^ 32) :
    (x + (1 : Val i32)).toNat = x.toNat + 1 := bv32_succ_toNat h
private theorem bv64_sw_add_toNat (a b : BitVec 32) : (BitVec.setWidth 64 a + BitVec.setWidth 64
    b).toNat = a.toNat + b.toNat := by
  have ha := a.isLt; have hb := b.isLt
  rw [bv64_add_toNat (by rw [bv32_setWidth64_toNat, bv32_setWidth64_toNat]; omega),
    bv32_setWidth64_toNat, bv32_setWidth64_toNat]
private theorem list_getD_set_self {α : Type _} (xs : List α) {i : Nat} (v d : α) (hi : i <
    xs.length) : (xs.set i v).getD i d = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hi, Option.getD_some]
private theorem list_getD_set_ne {α : Type _} (xs : List α) {i j : Nat} (v d : α) (hne : i ≠ j) :
    (xs.set i v).getD j d = xs.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]
private theorem wp_load_array32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List (BitVec 32)} {R : Mem 64 → Prop} {i : Nat} {a : Arg Val i64} {k :
    Val i32 → Expr Val Cont rs} (hm : (array (t := i32) base xs ⋆ R) m) (ha : a.val = base +
    BitVec.ofNat 64 (4 * i)) (hi : i < xs.length) (hk : wp Γ Q X (k (xs[i]'hi)) m) : wp Γ Q X (.load
    i32 a k) m := by
  refine FC.C0Stepper.wp_load_of Γ Q X i32 a k m (xs[i]'hi) ?_ hk
  rw [ha]; exact loadVal_array (t := i32) (by decide) hi hm
private theorem wp_store_array32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List (BitVec 32)} {R : Mem 64 → Prop} {i : Nat} {v : Arg Val i32} {a :
    Arg Val i64} {cont : Expr Val Cont rs} (hm : (array (t := i32) base xs ⋆ R) m) (ha : a.val =
    base + BitVec.ofNat 64 (4 * i)) (hi : i < xs.length) (hk : ∀ m', (array (t := i32) base (xs.set
    i v.val) ⋆ R) m' → wp Γ Q X cont m') : wp Γ Q X (.store v a cont) m := by
  rcases store_array (t := i32) v.val (by decide) hi hm with ⟨hok, hst⟩
  exact ⟨(by rwa [ha]), hk _ (by rwa [ha])⟩
private theorem bv64_mul4_eq_ofNat {x : BitVec 64} (hx : 4 * x.toNat < 2 ^ 64) : x * (4 : Val i64) =
    BitVec.ofNat 64 (4 * x.toNat) := by
  change x * 4#64 = _; apply BitVec.eq_of_toNat_eq
  rw [bv64_mul4_toNat_of_lt hx, bv64_ofNat_toNat_of_lt hx]
private def cpcWorkRestFrame (in0Ptr certPtr workPtr : BitVec 64) (in0 cert : List UInt8) (wl :
    WorkLayout) (remScr cnt : Nat) (ws : CpcWork) (F : Mem 64 → Prop) : Mem 64 → Prop :=
  bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr ws.state.toBytes ⋆ array (t := i32) (workPtr
    + BitVec.ofNat 64 wl.factOff) ws.fact ⋆ array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff)
    ws.scope ⋆ array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆ region (workPtr +
    BitVec.ofNat 64 wl.scratchOff + BitVec.ofNat 64 (4 * cnt)) (remScr - 4 * cnt) ⋆ F
private theorem cpcWork_carve_scratch32 {in0Ptr certPtr workPtr : BitVec 64} {in0 cert : List UInt8}
    {wl : WorkLayout} {remScr cnt : Nat} {ws : CpcWork} {F : Mem 64 → Prop} {m : Mem 64} (hcnt : 4 *
    cnt ≤ remScr) (hrem : remScr ≤ 2 ^ 64) (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At
    workPtr wl remScr ws ⋆ F) m) : ∃ stk0 : List (BitVec 32), stk0.length = cnt ∧ (array (t := i32)
    (workPtr + BitVec.ofNat 64 wl.scratchOff) stk0 ⋆ cpcWorkRestFrame in0Ptr certPtr workPtr in0
    cert wl remScr cnt ws F) m := by
  unfold CpcWork.At Ws.Schema.At Ws.At cpcWorkSchema at hm
  dsimp only [SetLens.toStateLens, Ws.Schema.toSetLens, Ws.Store.get, List.map, Ws.sepL] at hm
  rw [sep_emp] at hm; have hmReg : (region (workPtr + BitVec.ofNat 64 wl.scratchOff) remScr ⋆
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr ws.state.toBytes ⋆ array (t := i32)
        (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆ array (t := i32) (workPtr + BitVec.ofNat 64
        wl.scopeOff) ws.scope ⋆
       array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆ F)) m := by
    framecalc using hm
  obtain ⟨stk0, hlen, hmCarved⟩ := region_carve_array32_frame hcnt hrem hmReg
  refine ⟨stk0, hlen, ?_⟩; unfold cpcWorkRestFrame; framecalc using hmCarved
private theorem cpcWork_restore_scratch32 {in0Ptr certPtr workPtr : BitVec 64} {in0 cert : List
    UInt8} {wl : WorkLayout} {remScr cnt : Nat} {ws : CpcWork} {F : Mem 64 → Prop} {stk : List
    (BitVec 32)} {m : Mem 64} (hcnt : 4 * cnt ≤ remScr) (hrem : remScr ≤ 2 ^ 64) (hlen : stk.length
    = cnt) (hm : (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scratchOff) stk ⋆ cpcWorkRestFrame
    in0Ptr certPtr workPtr in0 cert wl remScr cnt ws F) m) : (bytes in0Ptr in0 ⋆ bytes certPtr cert
    ⋆ CpcWork.At workPtr wl remScr ws ⋆ F) m := by
  have hm1 : (region (workPtr + BitVec.ofNat 64 wl.scratchOff) (4 * cnt) ⋆ cpcWorkRestFrame in0Ptr
    certPtr workPtr in0 cert wl remScr cnt ws F) m :=
    sep_mono (fun _ h => array_i32_to_region_len hlen (by omega) h) hm
  unfold cpcWorkRestFrame at hm1
  have hmM : ((region (workPtr + BitVec.ofNat 64 wl.scratchOff) (4 * cnt) ⋆ region (workPtr +
    BitVec.ofNat 64 wl.scratchOff + BitVec.ofNat 64 (4 * cnt)) (remScr - 4 * cnt)) ⋆
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr ws.state.toBytes ⋆ array (t := i32)
        (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆ array (t := i32) (workPtr + BitVec.ofNat 64
        wl.scopeOff) ws.scope ⋆ array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
        F)) m :=
    sep_cast hm1 (by ac_rfl)
  rw [region_merge_of_sum rfl (by omega : 4 * cnt + (remScr - 4 * cnt) = remScr) hrem] at hmM
  unfold CpcWork.At Ws.Schema.At Ws.At cpcWorkSchema
  dsimp only [SetLens.toStateLens, Ws.Schema.toSetLens, Ws.Store.get, List.map, Ws.sepL]
  rw [sep_emp]; exact sep_cast hmM (by ac_rfl)
private theorem cpcWorkRestFrame_state {in0Ptr certPtr workPtr : BitVec 64} {in0 cert : List UInt8}
    {wl : WorkLayout} {remScr cnt : Nat} {ws : CpcWork} {F : Mem 64 → Prop} {stk : List (BitVec 32)}
    {m : Mem 64} (hm : (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scratchOff) stk ⋆
    cpcWorkRestFrame in0Ptr certPtr workPtr in0 cert wl remScr cnt ws F) m) : ∃ Rst, (bytes workPtr
    ws.state.toBytes ⋆ Rst) m := by
  unfold cpcWorkRestFrame at hm; exact ⟨_, (by framecalc using hm)⟩
private theorem cpcWorkRestFrame_dag {in0Ptr certPtr workPtr : BitVec 64} {in0 cert : List UInt8}
    {wl : WorkLayout} {remScr cnt : Nat} {ws : CpcWork} {F : Mem 64 → Prop} {stk : List (BitVec 32)}
    {m : Mem 64} (hm : (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scratchOff) stk ⋆
    cpcWorkRestFrame in0Ptr certPtr workPtr in0 cert wl remScr cnt ws F) m) : ∃ Rdag, (bytes in0Ptr
    in0 ⋆ bytes certPtr cert ⋆ Rdag) m := by
  unfold cpcWorkRestFrame at hm; exact ⟨_, (by framecalc using hm)⟩
private theorem cpcWork_focus_state {in0Ptr certPtr workPtr : BitVec 64} {in0 cert : List UInt8} {wl
    : WorkLayout} {remScr : Nat} {ws : CpcWork} {F : Mem 64 → Prop} {m : Mem 64} (hm : (bytes in0Ptr
    in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F) m) : ∃ Rst, (bytes workPtr
    ws.state.toBytes ⋆ Rst) m := by
  have hm1 := hm; focus_slice .state at hm1; dsimp only [Ws.Store.get] at hm1
  exact ⟨Ws.Rest (cpcWorkSchema workPtr wl remScr).toSetLens.toStateLens ws [.state] ⋆
    bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F, sep_cast hm1 (by ac_rfl)⟩
private theorem workScratch_setup {in0Ptr in0Len certPtr certLen workPtr workLen : BitVec 64} {in0
    cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort} {allSyms
    : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo} {ws : CpcWork} (hctx : RawDagCtx
    .fullDtQuant in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes) (hwlLe :
    (computeWorkLayout p.header.nNodes.toNat c.header).totalBytes ≤ workLen.toNat) (hstEq : ws.state
    = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c ws.state.cur_depth) :
    let wl := computeWorkLayout p.header.nNodes.toNat c.header
    let remScr := workLen.toNat - wl.scratchOff
    p.nodes.size + c.nodesX.size < noneId.toNat ∧
    ws.state.in0_ptr = in0Ptr ∧ ws.state.cert_ptr = certPtr ∧
    ws.state.work_len = workLen ∧ ws.state.scratch_off = BitVec.ofNat 64 wl.scratchOff ∧
    ws.state.total_nodes.toNat = p.nodes.size + c.nodesX.size ∧
    (workLen - BitVec.ofNat 64 wl.scratchOff).toNat = remScr ∧ remScr < 2 ^ 64 ∧
    (((workLen - BitVec.ofNat 64 wl.scratchOff) >>> (2 : Val i64)).toNat = remScr / 4) ∧
    (((workLen - BitVec.ofNat 64 wl.scratchOff) >>> (3 : Val i64)).toNat = remScr / 8) := by
  dsimp only; let wl := computeWorkLayout p.header.nNodes.toNat c.header
  have hinv := rawDagCtx_inv hctx
  have htotNodesEq : p.header.nNodes.toNat + c.header.nNodesX.toNat = p.nodes.size + c.nodesX.size
      := by rw [hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hnNodesLtNone : p.nodes.size + c.nodesX.size < noneId.toNat := by
    have hdagC := hctx.1.2.2; simp only [↓reduceIte] at hdagC
    rw [← htotNodesEq, hinv.2.2.1, hinv.2.2.2.1]; exact hdagC.2.2.2.2
  have hwp := workLayout_props p.header.nNodes.toNat c.header
    (by rw [htotNodesEq]; exact Nat.lt_trans hnNodesLtNone (by decide))
  dsimp only at hwp
  have hscrLeWork : wl.scratchOff ≤ workLen.toNat := Nat.le_trans hwp.2.2.2.2.2.2.2.2.2.2.2.1 hwlLe
  have hwlLt := workLen.isLt; have hscrLt64 : wl.scratchOff < 2 ^ 64 := by omega
  have hremVal : (workLen - BitVec.ofNat 64 wl.scratchOff).toNat = workLen.toNat - wl.scratchOff :=
    by rw [bv64_sub_toNat (by rw [bv64_ofNat_toNat_of_lt hscrLt64]; exact hscrLeWork),
         bv64_ofNat_toNat_of_lt hscrLt64]
  refine ⟨hnNodesLtNone, (by rw [hstEq]; rfl), (by rw [hstEq]; rfl), (by rw [hstEq]; rfl),
    (by rw [hstEq]; rfl), ?_, hremVal, (by omega), ?_, ?_⟩
  · rw [hstEq]; dsimp only [mkExpectedCpcState]
    rw [BitVec.toNat_ofNat, htotNodesEq, Nat.mod_eq_of_lt (Nat.lt_trans hnNodesLtNone (by decide))]
  · change ((workLen - BitVec.ofNat 64 wl.scratchOff) >>> 2#64).toNat = _
    rw [BitVec.ushiftRight_eq', show (2#64 : BitVec 64).toNat = 2 from rfl,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hremVal]
  · change ((workLen - BitVec.ofNat 64 wl.scratchOff) >>> 3#64).toNat = _
    rw [BitVec.ushiftRight_eq', show (3#64 : BitVec 64).toNat = 3 from rfl,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hremVal]
private theorem rawDagCtx_node_lookup {wfMode : WfMode} {in0Ptr certPtr : BitVec 64} {in0 cert :
    List UInt8} {p : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort} {allSyms : Array
    (SymKind × FunSig)} {allNodes : Array ValidNodeInfo} (hctx : RawDagCtx wfMode in0Ptr certPtr in0
    cert p rom c allSorts allSyms allNodes) {nid : Nat} (hnid : nid < p.nodes.size + c.nodesX.size)
    : nid < rawNodeBound true in0 cert ∧ nid < (⟨p, c⟩ : DagView).nNodes ∧ ∃ nr : NodeRec, (⟨p, c⟩ :
    DagView).nodeRec? nid = some nr := by
  rcases rawDagCtx_inv hctx with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _, _, _, _, _, hnC, _⟩; refine ⟨by
      unfold rawNodeBound; simp only [↓reduceIte, ← hpHdr, ← hcHdr, ← hnP, ← hnC]; exact hnid,
    hnid, ?_⟩; unfold DagView.nodeRec?; by_cases hlt : nid < p.nodes.size
  · exact ⟨p.nodes[nid], (by simp [hlt])⟩
  · have hltX : nid - p.nodes.size < c.nodesX.size := by omega
    exact ⟨c.nodesX[nid - p.nodes.size], (by simp [hlt, hltX])⟩
private theorem cpcWorkRestFrame_node {wfMode : WfMode} {in0Ptr certPtr workPtr : BitVec 64} {in0
    cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort} {allSyms
    : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo} {wl : WorkLayout} {remScr cnt :
    Nat} {ws : CpcWork} {F : Mem 64 → Prop} {stk : List (BitVec 32)} {nid : Nat} {m : Mem 64} (hctx
    : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes) (hnid : nid <
    p.nodes.size + c.nodesX.size) (hm : (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scratchOff)
    stk ⋆ cpcWorkRestFrame in0Ptr certPtr workPtr in0 cert wl remScr cnt ws F) m) : ∃ (Rdag Rnode :
    Mem 64 → Prop), (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ Rdag) m ∧ (bytes (rawNodeAddr in0Ptr
    certPtr in0 cert nid) (rawNodeRec in0 cert nid).toBytes ⋆ Rnode) m := by
  rcases cpcWorkRestFrame_dag hm with ⟨Rdag, hmDag⟩
  obtain ⟨Rnode, hmNode⟩ := focus_rawNodeRec hctx.1 (rawDagCtx_node_lookup hctx hnid).1
    (by unfold cpcBufs; simpa [sep_assoc] using hmDag); exact ⟨Rdag, Rnode, hmDag, hmNode⟩
private theorem poolForNode_u32_props {wfMode : WfMode} {in0Ptr certPtr : BitVec 64} {in0 cert :
    List UInt8} {p : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort} {allSyms : Array
    (SymKind × FunSig)} {allNodes : Array ValidNodeInfo} (hctx : RawDagCtx wfMode in0Ptr certPtr in0
    cert p rom c allSorts allSyms allNodes) {nid idx : Nat} (hidx : idx < ((⟨p, c⟩ :
    DagView).poolForNode nid).size) :
    let isC := decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid)
    let pbase := rawLocalPoolBase isC in0Ptr certPtr in0 cert
    let base := if isC then certPtr else in0Ptr; let bs := if isC then cert else in0
    let poolOff := if isC then c.header.layout.poolXOff else p.header.layout.poolOff
    pbase = base + BitVec.ofNat 64 (4 * (poolOff / 4)) ∧
    base.toNat + bs.length < 2 ^ 64 ∧ 4 * (poolOff / 4 + idx) + 4 ≤ bs.length ∧
    BitVec.ofNat 32 (u32AtBytes bs (poolOff / 4 + idx)) =
      (((⟨p, c⟩ : DagView).poolForNode nid)[idx]'hidx).toBitVec := by
  dsimp only; rcases rawDagCtx_inv hctx with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _⟩
  rcases hctx with ⟨hdag, hsp, hdc, _, _, _⟩
  have hcertB := hdag.2.2; simp only [↓reduceIte] at hcertB
  have hnnEq : (probHdrAt in0).toWire.nNodes.toNat = p.nodes.size := by rw [hnP, hpHdr]
  by_cases hlt : nid < p.nodes.size
  · have hdec : decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid) = false := decide_eq_false
      (by omega)
    have hidxP : idx < p.pool.size := by simpa [DagView.poolForNode, hlt] using hidx
    rcases prob_pool_eq_u32AtBytes hsp hidxP with ⟨_, hbnd, helem⟩
    rw [rawLocalPoolBase, hdec]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [← hpHdr]
    refine ⟨(by congr 1; congr 1; omega), hdag.2.1, (by omega), ?_⟩
    have hgetEq : ((⟨p, c⟩ : DagView).poolForNode nid)[idx]'hidx = p.pool[idx]'hidxP := by
      simp [DagView.poolForNode, hlt]
    rw [hgetEq, helem]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, UInt32.toNat_toBitVec, UInt32.toNat_ofNat']
  · have hdec : decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid) = true := decide_eq_true
      (by omega)
    have hidxC : idx < c.poolX.size := by simpa [DagView.poolForNode, hlt] using hidx
    rcases cert_poolX_eq_u32AtBytes hdc hidxC with ⟨_, hbnd, helem⟩
    rw [rawLocalPoolBase, hdec]; simp only [↓reduceIte]; rw [← hcHdr]
    refine ⟨(by congr 1; congr 1; omega), hcertB.2.1, (by omega), ?_⟩
    have hgetEq : ((⟨p, c⟩ : DagView).poolForNode nid)[idx]'hidx = c.poolX[idx]'hidxC := by
      simp [DagView.poolForNode, hlt]
    rw [hgetEq, helem]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, UInt32.toNat_toBitVec, UInt32.toNat_ofNat']
private theorem raw_op_ar_decode3 {raw : CpcNodeRec} {nr : NodeRec} (hop : (raw.op_ar &&& 0xFFFF#32)
    = BitVec.ofNat 32 nr.op.toNat) (har : (raw.op_ar >>> 16) = BitVec.ofNat 32 nr.ar.toUInt16.toNat)
    : (∀ (opC : UInt16) (arC : ArityCode), raw.op_ar = BitVec.ofNat 32 (opC.toNat +
    arC.toUInt16.toNat * 65536) ↔ (nr.ar = arC ∧ nr.op = opC)) ∧ (∀ c : UInt16, (raw.op_ar &&&
    0xFFFF#32) = BitVec.ofNat 32 c.toNat ↔ nr.op = c) ∧ (∀ a : ArityCode, (raw.op_ar >>> 16) =
    BitVec.ofNat 32 a.toUInt16.toNat ↔ nr.ar = a) := by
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
  refine ⟨fun opC arC => ?_, fun c => ?_, fun a => ?_⟩
  · have hopCLt : opC.toNat < 65536 := opC.toBitVec.isLt
    have harCLt : arC.toUInt16.toNat < 65536 := arC.toUInt16.toBitVec.isLt
    have hrawLt := raw.op_ar.isLt; refine ⟨fun hEq => ?_, fun ⟨h1, h2⟩ => ?_⟩
    · have htn := congrArg BitVec.toNat hEq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at htn
      exact ⟨harInj _ _ (by omega), UInt16.toNat_inj.mp (by omega)⟩
    · subst h1 h2; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  · have hcLt : c.toNat < 65536 := c.toBitVec.isLt
    rw [hop]; refine ⟨fun h => ?_, fun h => by rw [h]⟩; have htn := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at htn
    exact UInt16.toNat_inj.mp htn
  · have haLt : a.toUInt16.toNat < 65536 := a.toUInt16.toBitVec.isLt
    rw [har]; refine ⟨fun h => ?_, fun h => by rw [h]⟩; have htn := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at htn; exact harInj _ _ htn
local macro "step_node_load" nr:term "," hmNode:term : tactic =>
  `(tactic| (try c0_hstraight) <;> first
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
local macro "c0_refine" t:term : tactic => `(tactic| (try c0_hstraight) <;> refine $t)
local macro "c0_done" t:term : tactic => `(tactic| c0_hfast_nogrp_nobound <;> exact $t)
local macro "c0_guard_f" ret:term "," h:ident : tactic =>
  `(tactic| c0_refine wp_jnz_split' (fun _ => by c0_done $ret) (fun $h => ?_))
local macro "c0_guard_t" h:ident "," ret:term : tactic =>
  `(tactic| c0_refine wp_jnz_split' (fun $h => ?_) (fun _ => by c0_done $ret))
local macro "c0_jnz_or" hJ:ident "," hB:ident "," body:term : tactic => `(tactic|
  c0_refine wp_jnz_split' (fun $hB => by c0_done $hJ $body) (fun _ => ?_))
local macro "step_state_u64" off:num "," hmSt:ident "," sl:term : tactic =>
  `(tactic| c0_refine wp_load_state_u64 $off $hmSt (congrArg (_ + ·) rfl) (by decide) $sl ?_)
local macro "step_state_u32" off:num "," hmSt:ident "," sl:term : tactic =>
  `(tactic| c0_refine wp_load_state_u32 $off $hmSt (congrArg (_ + ·) rfl) (by decide) $sl ?_)
local macro "peel_p_group" P:term "," hJo:ident "," hJn:ident : tactic =>
  `(tactic| refine LeanQbe.T.wp_join_group $P
    (fun _ xs mN hP => by (try dsimp only [Blocks.get]); c0_done $hJo xs mN hP) (fun _ $hJn => ?_))
section DagCallSteppers
variable {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
  {wfMode : WfMode} {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8}
  {p : Prob} {rom : List UInt8} {c : Cert}
  {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
  {allNodes : Array ValidNodeInfo} {R : Mem 64 → Prop}
private theorem wp_call_rd_pool_at (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) {nid idx : Nat} {aBase
    aWord : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs} (hctx : RawDagCtx wfMode in0Ptr
    certPtr in0 cert p rom c allSorts allSyms allNodes) (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert
    ⋆ R) m) (hbase : aBase.val = rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤
    nid)) in0Ptr certPtr in0 cert) (hword : aWord.val.toNat = idx) (hidx : idx < ((⟨p, c⟩ :
    DagView).poolForNode nid).size) (hk : wp Γ Q X (k ((((⟨p, c⟩ : DagView).poolForNode
    nid)[idx]'hidx).toBitVec, ())) m) : wp Γ Q X (.call (as := [i64, i64]) (bs := [i32])
    "cpc_rd_u32" (aBase, aWord, ()) k) m := by
  rcases poolForNode_u32_props hctx (nid := nid) (idx := idx) hidx with
    ⟨hpbaseEq, hbaseFit, hpoolBnd, hpoolVal⟩
  have hpoolMem : ∃ Rp, (bytes (if decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid) then certPtr
      else in0Ptr) (if decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid) then cert else in0) ⋆ Rp)
      m := by
    cases decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid)
    · exact ⟨bytes certPtr cert ⋆ R, by
        simp only [Bool.false_eq_true, ↓reduceIte]; exact sep_cast hm (by ac_rfl)⟩
    · exact ⟨bytes in0Ptr in0 ⋆ R, by simp only [↓reduceIte]; exact sep_cast hm (by ac_rfl)⟩
  rcases hpoolMem with ⟨Rp, hmPool⟩; apply wp_call_of_spec; dsimp only [vals]; apply hRd32
  refine ⟨_, _, _, Rp, hbase.trans hpbaseEq, hbaseFit, (by rw [hword]; exact hpoolBnd), hmPool, ?_⟩
  rw [hword, hpoolVal]; exact hk
private theorem wp_call_node_addr_ctx (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec) {nid : Nat}
    {aIn0 aCert : Arg Val i64} {aNid : Arg Val i32} {k : Tup Val [i64] → Expr Val Cont rs} (hctx :
    RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes) (hm : (bytes in0Ptr
    in0 ⋆ bytes certPtr cert ⋆ R) m) (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val = certPtr)
    (hnid : nid < p.nodes.size + c.nodesX.size) (haNid : aNid.val.toNat = nid) (hk : ∀ (wnr :
    NodeRec) (Rnode : Mem 64 → Prop), (⟨p, c⟩ : DagView).nodeRec? nid = some wnr → (bytes
    (rawNodeAddr in0Ptr certPtr in0 cert nid) (rawNodeRec in0 cert nid).toBytes ⋆ Rnode) m → wp Γ Q
    X (k (rawNodeAddr in0Ptr certPtr in0 cert nid, ())) m) : wp Γ Q X (.call (as := [i64, i64, i32])
    (bs := [i64]) "cpc_node_addr" (aIn0, aCert, aNid, ()) k) m := by
  rcases rawDagCtx_node_lookup hctx hnid with ⟨hnb, _, wnr, hwnr⟩
  have hmBufs : (cpcBufs true in0Ptr in0 certPtr cert ⋆ R) m := by
    unfold cpcBufs; simpa [sep_assoc] using hm
  obtain ⟨Rnode, hmNode⟩ := focus_rawNodeRec hctx.1 hnb hmBufs
  apply wp_call_of_spec; dsimp only [vals]; rw [haIn0, haCert]; apply hAddr
  refine ⟨true, in0, cert, R, hctx.1, (by rwa [haNid]), hmBufs, ?_⟩
  rw [haNid]; exact hk wnr Rnode hwnr hmNode
private theorem wp_call_pool_base_ctx (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (nid : Nat) {aIn0 aCert : Arg Val i64} {aNid : Arg Val i32} {k : Tup Val [i64] → Expr Val Cont
    rs} (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes) (hm :
    (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m) (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val =
    certPtr) (haNid : aNid.val.toNat = nid) (hk : wp Γ Q X (k (rawLocalPoolBase (decide ((probHdrAt
    in0).toWire.nNodes.toNat ≤ nid)) in0Ptr certPtr in0 cert, ())) m) : wp Γ Q X (.call (as := [i64,
    i64, i32]) (bs := [i64]) "cpc_node_pool_base" (aIn0, aCert, aNid, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [haIn0, haCert]; apply hPoolBase
  refine ⟨in0, cert, R, hctx.1, hm, ?_⟩; rwa [haNid]
private theorem wp_call_is_var_sym_ctx (hVar : Γ.Has "cpc_node_is_var_sym" cpcNodeIsVarSymSpec) {nid
    : Nat} {aIn0 aCert : Arg Val i64} {aNid : Arg Val i32} {k : Tup Val [i64] → Expr Val Cont rs}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes) (hm : (bytes
    in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m) (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val =
    certPtr) (hnid : nid < p.nodes.size + c.nodesX.size) (haNid : aNid.val.toNat = nid) (hk : wp Γ Q
    X (k (if dagIsVarSymNodeB ⟨p, c⟩ nid then 1#64 else 0#64, ())) m) : wp Γ Q X (.call (as := [i64,
    i64, i32]) (bs := [i64]) "cpc_node_is_var_sym" (aIn0, aCert, aNid, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [haIn0, haCert]; apply hVar
  refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R, hctx, (by rwa [haNid]), hm,
    ?_⟩; rwa [haNid]
end DagCallSteppers
/-! ## 2. `cpc_term_is_closed` WP Proof (`ClosedContOk` Scratch Worklist Invariant) -/
private def ClosedContOk (d : DagView) (root : Nat) (stk : List (BitVec 32)) (sp : Nat) : Prop :=
  (∀ j < sp, (stk.getD j 0#32).toNat < d.nNodes) ∧
  ((∀ j < sp, DagTermIsClosed d (stk.getD j 0#32).toNat) → DagTermIsClosed d root)
private theorem closedContOk_init {d : DagView} {root : BitVec 32} {stk0 : List (BitVec 32)} (hlen :
    1 ≤ stk0.length) (hroot : root.toNat < d.nNodes) : ClosedContOk d root.toNat (stk0.set 0 root) 1
    := by
  have h0 : (stk0.set 0 root).getD 0 0#32 = root := list_getD_set_self stk0 root 0#32 (by omega)
  refine ⟨fun j hj => ?_, fun hall => ?_⟩
  · have : j = 0 := (by omega); subst this; rwa [h0]
  · have h := hall 0 (by decide); rwa [h0] at h
private theorem closedContOk_replace_top {d : DagView} {root sp sp' : Nat} {stk stk' : List (BitVec
    32)} (hcont : ClosedContOk d root stk (sp + 1)) (hle : sp ≤ sp') (hpres : ∀ j < sp, stk'.getD j
    0#32 = stk.getD j 0#32) (hbnd : ∀ j, sp ≤ j → j < sp' → (stk'.getD j 0#32).toNat < d.nNodes)
    (hstep : (∀ j, sp ≤ j → j < sp' → DagTermIsClosed d (stk'.getD j 0#32).toNat) → DagTermIsClosed
    d (stk.getD sp 0#32).toNat) : ClosedContOk d root stk' sp' :=
  ⟨fun j hj => if hlt : j < sp then (hpres j hlt).symm ▸ hcont.1 j (by omega) else hbnd j (by omega)
    hj, fun hall' => hcont.2 fun j hj => if hlt : j < sp then hpres j hlt ▸ hall' j (by omega) else
    (show j = sp by omega) ▸ hstep fun i _ hhi => hall' i hhi⟩
private theorem closedContOk_push1 {d : DagView} {root sp sp' : Nat} {stk : List (BitVec 32)} {c0 :
    BitVec 32} {c0U : UInt32} (hcont : ClosedContOk d root stk (sp + 1)) (hsp' : sp' = sp + 1) (hlen
    : sp < stk.length) (hc0Eq : c0 = c0U.toBitVec) (hc0Lt : c0U.toNat < d.nNodes) (hmk :
    DagTermIsClosed d c0U.toNat → DagTermIsClosed d (stk.getD sp 0#32).toNat) : ClosedContOk d root
    (stk.set sp c0) sp' := by
  subst hsp'; refine closedContOk_replace_top hcont (by omega)
    (fun j hj => list_getD_set_ne _ _ _ (by omega)) (fun j hlo hhi => by
      have hjEq : j = sp := by omega
      subst hjEq; rw [list_getD_set_self _ _ _ hlen, hc0Eq]; exact hc0Lt)
    (fun hcl => by
      have hc0 := hcl sp (Nat.le_refl _) (by omega)
      rw [list_getD_set_self _ _ _ hlen, hc0Eq] at hc0; exact hmk hc0)
private theorem closedContOk_push2 {d : DagView} {root sp sp' : Nat} {stk : List (BitVec 32)} {c0 c1
    : BitVec 32} {c0U c1U : UInt32} (hcont : ClosedContOk d root stk (sp + 1)) (hsp' : sp' = sp + 2)
    (hlen : sp + 2 ≤ stk.length) (hc0Eq : c0 = c0U.toBitVec) (hc1Eq : c1 = c1U.toBitVec) (hc0Lt :
    c0U.toNat < d.nNodes) (hc1Lt : c1U.toNat < d.nNodes) (hmk : DagTermIsClosed d c0U.toNat →
    DagTermIsClosed d c1U.toNat → DagTermIsClosed d (stk.getD sp 0#32).toNat) : ClosedContOk d root
    ((stk.set sp c0).set (sp + 1) c1) sp' := by
  subst hsp'; let stk2 := (stk.set sp c0).set (sp + 1) c1; have hgd0 : stk2.getD sp 0#32 = c0 := by
    dsimp only [stk2]; rw [list_getD_set_ne _ _ _ (by omega), list_getD_set_self _ _ _ (by omega)]
  have hgd1 : stk2.getD (sp + 1) 0#32 = c1 := by
    dsimp only [stk2]; rw [list_getD_set_self _ _ _ (by simp; omega)]
  refine closedContOk_replace_top hcont (by omega)
    (fun j hj => by rw [list_getD_set_ne _ _ _ (by omega), list_getD_set_ne _ _ _ (by omega)])
    (fun j hlo hhi => by
      rcases (show j = sp ∨ j = sp + 1 by omega) with rfl | rfl
      · rw [hgd0, hc0Eq]; exact hc0Lt
      · rw [hgd1, hc1Eq]; exact hc1Lt)
    (fun hcl => by
      have hc0 := hcl sp (Nat.le_refl _) (by omega); have hc1 := hcl (sp + 1) (by omega) (by omega)
      rw [hgd0, hc0Eq] at hc0; rw [hgd1, hc1Eq] at hc1; exact hmk hc0 hc1)
private theorem closedContOk_push_pool {d : DagView} {root sp spC startK : Nat} {stk stkC : List
    (BitVec 32)} {tid : Nat} {wnr : NodeRec} (hcont : ClosedContOk d root stk (sp + 1)) (hskLe :
    startK ≤ wnr.a1.toNat) (hspC : spC = sp + (wnr.a1.toNat - startK)) (hpoolLe : wnr.a0.toNat +
    wnr.a1.toNat ≤ (d.poolForNode tid).size) (hpres : ∀ j < sp, stkC.getD j 0#32 = stk.getD j 0#32)
    (hpushed : ∀ i, startK ≤ i → i < wnr.a1.toNat → (hi : i < wnr.a1.toNat) → stkC.getD (sp + (i -
    startK)) 0#32 = (((d.poolForNode tid)[wnr.a0.toNat + i]'(by omega)).toBitVec)) (hchildLt : ∀ i,
    startK ≤ i → (hhi : i < wnr.a1.toNat) → ((d.poolForNode tid)[wnr.a0.toNat + i]'(by omega)).toNat
    < d.nNodes) (hmk : (∀ k, startK ≤ k → k < wnr.a1.toNat → ∀ c, (d.poolForNode tid)[wnr.a0.toNat +
    k]? = some c → DagTermIsClosed d c.toNat) → DagTermIsClosed d (stk.getD sp 0#32).toNat) :
    ClosedContOk d root stkC spC := by
  refine closedContOk_replace_top hcont (by omega) hpres
    (fun j hlo hhi => by
      have hiLt : startK + (j - sp) < wnr.a1.toNat := by omega
      have hidxEq : sp + ((startK + (j - sp)) - startK) = j := by omega
      have hgd := hpushed (startK + (j - sp)) (by omega) hiLt hiLt
      rw [hidxEq] at hgd; rw [hgd]; exact hchildLt _ (by omega) hiLt)
    (fun hclosedRange => hmk fun k hlo hhi c hcAt => by
      have hcEq : (d.poolForNode tid)[wnr.a0.toNat + k]'(by omega) = c := Option.some.inj
        ((Array.getElem?_eq_getElem (by omega)).symm.trans hcAt); have hgd := hpushed k hlo hhi hhi
      have hcl := hclosedRange (sp + (k - startK)) (by omega) (by omega); rwa [hgd, hcEq] at hcl)
private def ClosedPoolLoopInv (d : DagView) (scrBase : BitVec 64) (Rscr : Mem 64 → Prop) (stk : List
    (BitVec 32)) (sp1 capN startK tid : Nat) (wnr : NodeRec) (hpoolLe : wnr.a0.toNat + wnr.a1.toNat
    ≤ (d.poolForNode tid).size) (spC : BitVec 64) (kW : BitVec 32) (mI : Mem 64) : Prop :=
  startK ≤ kW.toNat ∧ kW.toNat ≤ wnr.a1.toNat ∧ spC.toNat = sp1 + (kW.toNat - startK) ∧ spC.toNat ≤
    capN ∧ ∃ stkC : List (BitVec 32), stkC.length = capN ∧ (array (t := i32) scrBase stkC ⋆ Rscr) mI
    ∧ (∀ j < sp1, stkC.getD j 0#32 = stk.getD j 0#32) ∧ (∀ i, startK ≤ i → i < kW.toNat → (hi : i <
    wnr.a1.toNat) → stkC.getD (sp1 + (i - startK)) 0#32 = (((d.poolForNode tid)[wnr.a0.toNat +
    i]'(by omega)).toBitVec))
private theorem closedPoolLoopInv_step {d : DagView} {scrBase : BitVec 64} {Rscr : Mem 64 → Prop}
    {stk stkC : List (BitVec 32)} {sp1 capN startK tid : Nat} {wnr : NodeRec} {hpoolLe :
    wnr.a0.toNat + wnr.a1.toNat ≤ (d.poolForNode tid).size} {spC spC' : BitVec 64} {kW kW' : BitVec
    32} {mI' : Mem 64} (hkLo : startK ≤ kW.toNat) (hkLt : kW.toNat < wnr.a1.toNat) (hspCEq :
    spC.toNat = sp1 + (kW.toNat - startK)) (hspCLt : spC.toNat < capN) (hkSucc : kW'.toNat =
    kW.toNat + 1) (hspCSucc : spC'.toNat = spC.toNat + 1) (hstkCLen : stkC.length = capN) (hmI' :
    (array (t := i32) scrBase (stkC.set spC.toNat (((d.poolForNode tid)[wnr.a0.toNat +
    kW.toNat]'(by omega)).toBitVec)) ⋆ Rscr) mI') (hpresC : ∀ j < sp1, stkC.getD j 0#32 = stk.getD j
    0#32) (hpushedC : ∀ i, startK ≤ i → i < kW.toNat → (hi : i < wnr.a1.toNat) → stkC.getD (sp1 + (i
    - startK)) 0#32 = (((d.poolForNode tid)[wnr.a0.toNat + i]'(by omega)).toBitVec)) :
    ClosedPoolLoopInv d scrBase Rscr stk sp1 capN startK tid wnr hpoolLe spC' kW' mI' := by
  refine ⟨(by omega), (by omega), (by omega), (by omega), _, (by simp [hstkCLen]), hmI',
    fun j hj => by rw [list_getD_set_ne _ _ _ (by omega)]; exact hpresC j hj,
    fun i hlo hhi hiA1 => by
      by_cases hilt : i < kW.toNat
      · rw [list_getD_set_ne _ _ _ (by omega)]; exact hpushedC i hlo hilt hiA1
      · have hiEq : i = kW.toNat := by omega
        subst hiEq; rw [show sp1 + (kW.toNat - startK) = spC.toNat by omega,
          list_getD_set_self _ _ _ (by omega)]⟩
local macro "step_closed_pool_loop" d:ident "," hctx:ident "," hRd32:ident "," hret0:ident ","
    hJsp:ident "," scrBase:ident "," Rscr:ident "," capW:ident "," stk:ident "," hstkLen:ident ","
    mL:ident "," hmL:ident "," sp1:ident "," hcont1:ident "," tidW:ident "," nr:ident "," wnr:ident
    "," htidLt:ident "," ha0Eq:ident "," ha1Eq:ident "," hpoolLeD:ident "," startK:term "," skW:term
    "," hskVal:term "," hskLe:term "," hchildLt:term "," hmk:term : tactic =>
  `(tactic| (
    c0_refine wp_loop_inv_mu (ts := [i64, i32])
      (fun (spC, kW, ()) mI =>
        ClosedPoolLoopInv $d $scrBase $Rscr $stk ($sp1).toNat ($capW).toNat ($startK) ($tidW).toNat
          $wnr $hpoolLeD spC kW mI)
      (fun (_, kW, ()) => ($wnr).a1.toNat - kW.toNat) (fun JI hJI => by
        have hv : ($skW : BitVec 32).toNat = ($startK) := $hskVal
        have hle : ($startK) ≤ ($wnr).a1.toNat := $hskLe
        c0_done hJI ($sp1, $skW, ()) $mL ⟨(by rw [hv]; exact Nat.le_refl _),
          (by rw [hv]; exact hle),
           (by rw [hv]; omega), (by omega), $stk, $hstkLen, $hmL, fun _ _ => rfl,
           fun _ h1 h2 _ => by rw [hv] at h2; omega⟩)
      (fun JI (spC, kW, ()) mI
        ⟨hkLo, hkLe, hspCEq, hspCLe, stkC, hstkCLen, hmI, hpresC, hpushedC⟩ ihI => ?_)
    rcases cpcWorkRestFrame_node $hctx $htidLt hmI with ⟨_, _, _, hmNodeI⟩
    step_node_load $nr, hmNodeI; c0_refine wp_jnz_split' (fun hkLtB => ?_) (fun hkGeB => ?_)
    · have hkLt : kW.toNat < ($wnr).a1.toNat := by
        have h1 := bv32_ult_true hkLtB; rwa [($ha1Eq), UInt32.toNat_toBitVec] at h1
      c0_guard_f ($hret0 hstkCLen hmI), hspCLtB; have hspCLtCap : spC.toNat < ($capW).toNat := by
        change BitVec.ule $capW spC = false at hspCLtB; simpa [BitVec.ule] using hspCLtB
      rcases cpcWorkRestFrame_node $hctx $htidLt hmI with ⟨_, _, hmDagI0, hmNodeI0⟩
      step_node_load $nr, hmNodeI0
      c0_refine wp_call_rd_pool_at $hRd32 $hctx hmDagI0 rfl (idx := ($wnr).a0.toNat + kW.toNat)
        ((bv64_sw_add_toNat _ _).trans (by rw [($ha0Eq), UInt32.toNat_toBitVec])) (by omega) ?_
      c0_refine wp_store_array32 hmI (i := spC.toNat) (congrArg ($scrBase + ·) (bv64_mul4_eq_ofNat
        (by omega))) (by omega) fun mI' hmI' => ?_
      have hkSucc : (kW + (1 : Val i32)).toNat = kW.toNat + 1 := by
        have := ($wnr).a1.toBitVec.isLt
        exact bv32_succ_val_toNat (by change ($wnr).a1.toNat < 2 ^ 32 at this; omega)
      have hspCSucc := bv64_add1_val_toNat (x := spC) (by omega)
      c0_done ihI (spC + (1 : Val i64), kW + (1 : Val i32), ()) mI'
        (by dsimp only; rw [hkSucc]; omega) (closedPoolLoopInv_step hkLo hkLt hspCEq hspCLtCap
        hkSucc hspCSucc hstkCLen hmI' hpresC hpushedC)
    · have hkGe : ($wnr).a1.toNat ≤ kW.toNat := by
        have h1 := bv32_ult_false hkGeB; rwa [($ha1Eq), UInt32.toNat_toBitVec] at h1
      c0_done $hJsp (spC, ()) mI ⟨hspCLe, stkC, hstkCLen, hmI, closedContOk_push_pool $hcont1
        ($hskLe) (by omega) $hpoolLeD hpresC
          (fun i h1 h2 h3 => hpushedC i h1 (by omega) h3) ($hchildLt) ($hmk)⟩))
public theorem cpc_term_is_closed_wp (Γ : Env) (hVar : Γ.Has "cpc_node_is_var_sym"
    cpcNodeIsVarSymSpec) (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec) (hPoolBase : Γ.Has
    "cpc_node_pool_base" cpcNodePoolBaseSpec) (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) : ∀ xs m Q
    X, cpcTermIsClosedSpec xs m Q X → Func.wp Γ cpc_term_is_closed_body xs m Q X := by
  rintro ⟨workPtr, rootTid, ⟨⟩⟩ m Q X ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom,
    c, allSorts, allSyms, allNodes, ws, F, hctx, hwFit, hwlLe, hstEq, hrootLt, hm, hQ⟩
  let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let remScr := workLen.toNat - wl.scratchOff; rcases workScratch_setup hctx hwlLe hstEq with
    ⟨_, hstIn0, hstCert, hstWorkLen, hstScrOff, _, _, hremLt64, hcapNat, _⟩
  let capW : BitVec 64 := (workLen - BitVec.ofNat 64 wl.scratchOff) >>> (2 : Val i64)
  change capW.toNat = remScr / 4 at hcapNat; rcases cpcWork_focus_state hm with ⟨_, hmSt0⟩
  unfold Func.wp cpc_term_is_closed_body
  (try c0_hstraight); refine wp_load_state_0 hmSt0 rfl ?_; rw [hstIn0]
  step_state_u64 16, hmSt0, ws.state.slice_cert_ptr; rw [hstCert]
  step_state_u64 40, hmSt0, ws.state.slice_work_len; rw [hstWorkLen]
  step_state_u64 72, hmSt0, ws.state.slice_scratch_off; rw [hstScrOff]; c0_refine wp_jnz_split'
    (fun _ => by c0_done hQ 0#64 m (Or.inl rfl) hm (fun h => absurd h (by decide)))
    (fun hcapGe8B => ?_)
  clear hmSt0; have hcapGe8 : 8 ≤ capW.toNat := by
    change BitVec.ult capW 8#64 = false at hcapGe8B; simpa [BitVec.ult] using hcapGe8B
  have h4capLe : 4 * capW.toNat ≤ remScr := (by omega); have hremLe64 := Nat.le_of_lt hremLt64
  obtain ⟨stk0, hstk0Len, hmScr0⟩ := cpcWork_carve_scratch32 h4capLe hremLe64 hm; clear hm
  let scrBase := workPtr + BitVec.ofNat 64 wl.scratchOff
  let Rscr := cpcWorkRestFrame in0Ptr certPtr workPtr in0 cert wl remScr capW.toNat ws F
  have hret0 : ∀ {m' : Mem 64} {stk : List (BitVec 32)}, stk.length = capW.toNat →
      (array (t := i32) scrBase stk ⋆ Rscr) m' → Q (0#64, ()) m' := fun hlen hm' =>
    hQ 0#64 _ (Or.inl rfl) (cpcWork_restore_scratch32 h4capLe hremLe64 hlen hm')
      (fun h => absurd h (by decide))
  rcases cpcWorkRestFrame_state hmScr0 with ⟨_, hmStInit⟩
  step_state_u64 72, hmStInit, ws.state.slice_scratch_off; rw [hstScrOff]; clear hmStInit
  c0_refine wp_store_array32 hmScr0 (i := 0) (by dsimp [Arg.val]; rfl) (by omega) fun m1 hmScr1 =>
    ?_; clear hmScr0; rcases cpcWorkRestFrame_state hmScr1 with ⟨_, hmSt1⟩
  step_state_u32 108, hmSt1, ws.state.slice_total_nodes; clear hmSt1
  c0_refine wp_loop_inv_mu (ts := [i64, i64])
    (fun (sp, budget, ()) mL => sp.toNat ≤ capW.toNat ∧
      ∃ stk : List (BitVec 32), stk.length = capW.toNat ∧ (array (t := i32) scrBase stk ⋆ Rscr) mL ∧
        ClosedContOk d rootTid.toNat stk sp.toNat)
    (fun (_, budget, ()) => budget.toNat) (fun J hJ => by
      c0_done hJ (1#64, _, ()) m1 ⟨(by show 1 ≤ capW.toNat; omega), stk0.set 0 rootTid,
        (by simp [hstk0Len]), hmScr1, closedContOk_init (by omega) hrootLt⟩)
    (fun J (sp, budget, ()) mL ⟨hspLeCap, stk, hstkLen, hmL, hcont⟩ ih => ?_)
  (try dsimp only [Blocks.get]); refine wp_join0_same_unit
    (fun _ => by
      (try dsimp only [Blocks.get])
      c0_hfast_nobound
      · have hz : sp.toNat = 0 := by bv_omega
        exact hQ 1#64 mL (Or.inr rfl) (cpcWork_restore_scratch32 h4capLe hremLe64 hstkLen hmL)
          fun _ => hcont.2 fun j hj => absurd (hz ▸ hj) (Nat.not_lt_zero _)
      · exact hret0 hstkLen hmL)
    (fun _ hJexit => ?_)
  c0_guard_t hspPosB, (hJexit); c0_guard_t hbudPosB, (hJexit)
  have hspPos : 0 < sp.toNat := by dsimp only [Arg.val] at hspPosB; simpa [BitVec.ult] using hspPosB
  have hbudPos : 0 < budget.toNat := by
    dsimp only [Arg.val] at hbudPosB; simpa [BitVec.ult] using hbudPosB
  have hworkLt64 : workLen.toNat < 2 ^ 64 := workLen.isLt; let sp1 : BitVec 64 := sp - (1 : Val i64)
  let bud1 : BitVec 64 := budget - (1 : Val i64); have hsp1Nat : sp1.toNat = sp.toNat - 1 := by
    change (sp - 1#64).toNat = _; rw [bv64_sub_toNat (by show 1 ≤ sp.toNat; omega)]; rfl
  have hbud1Nat : bud1.toNat = budget.toNat - 1 := by
    change (budget - 1#64).toNat = _; rw [bv64_sub_toNat (by show 1 ≤ budget.toNat; omega)]; rfl
  have hsp1LtLen : sp1.toNat < stk.length := by omega
  have hspEqSucc : sp.toNat = sp1.toNat + 1 := by omega
  have hcont1 : ClosedContOk d rootTid.toNat stk (sp1.toNat + 1) := hspEqSucc ▸ hcont
  c0_refine wp_load_array32 hmL (i := sp1.toNat) (congrArg (scrBase + ·) (bv64_mul4_eq_ofNat
    (by change 4 * sp1.toNat < 2 ^ 64; omega))) hsp1LtLen ?_; let tidW := stk[sp1.toNat]'hsp1LtLen
  have htidGetD : stk.getD sp1.toNat 0#32 = tidW := list_getD_eq_getElem stk 0#32 hsp1LtLen
  have htidLt : tidW.toNat < p.nodes.size + c.nodesX.size := by
    have h1 := hcont1.1 sp1.toNat (Nat.lt_succ_self _); rwa [htidGetD] at h1
  rcases cpcWorkRestFrame_dag hmL with ⟨RdagL, hmDagL⟩
  c0_refine wp_call_is_var_sym_ctx hVar hctx hmDagL rfl rfl htidLt rfl ?_
  c0_guard_f (hret0 hstkLen hmL), hnotVarB; have hnotVar : dagIsVarSymNodeB d tidW.toNat = false :=
    Bool.eq_false_iff.mpr fun hv => absurd (hv ▸ bne_eq_false_iff_eq.mp hnotVarB) (by decide)
  c0_refine wp_call_node_addr_ctx hAddr hctx hmDagL rfl rfl htidLt rfl fun wnr _ hwnr hmNode => ?_
  let nr := rawNodeRec in0 cert tidW.toNat
  have hnb := nodeRec_bounds_of_rawDagCtx hctx htidLt hwnr; dsimp only at hnb
  rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopEq, harEq, _, _, hInl1B, hInl2B, hPoolB, _, _,
    hAppB⟩; rcases raw_op_ar_decode3 hopEq harEq with ⟨_, hopIff, harIff⟩
  iterate 2 (step_node_load nr, hmNode)
  c0_guard_f (hret0 hstkLen hmL), hnotForallB; c0_guard_f (hret0 hstkLen hmL), hnotExistsB
  have hnotForall : wnr.op ≠ NodeOp.forallOp.toUInt16 := fun he =>
    of_decide_eq_false hnotForallB (hopIff _ |>.mpr he)
  have hnotExists : wnr.op ≠ NodeOp.existsOp.toUInt16 := fun he =>
    of_decide_eq_false hnotExistsB (hopIff _ |>.mpr he)
  let Psp : Tup Val [i64] → Mem 64 → Prop := fun (spNext, ()) mNext => spNext.toNat ≤ capW.toNat ∧
    ∃ stkNext : List (BitVec 32), stkNext.length = capW.toNat ∧ (array (t := i32) scrBase stkNext ⋆
      Rscr) mNext ∧ ClosedContOk d rootTid.toNat stkNext spNext.toNat
  c0_refine LeanQbe.T.wp_join_group Psp
    (fun _ (spNext, ()) mNext hP => by
      (try dsimp only [Blocks.get]); c0_done ih (spNext, bud1, ()) mNext (by dsimp only; omega) hP)
    (fun _ hJsp => ?_)
  c0_refine wp_jnz_split' (fun harInl1B => ?_) (fun harNotInl1B => ?_)
  · have har1 : wnr.ar = .inline1 := (harIff .inline1).mp (of_decide_eq_true harInl1B)
    have ha0Lt : wnr.a0.toNat < d.nNodes := Nat.lt_trans (hInl1B har1).1 htidLt
    c0_guard_f (hret0 hstkLen hmL), hsp1LtCapB; have hsp1LtCap : sp1.toNat < capW.toNat := by
      change BitVec.ule capW sp1 = false at hsp1LtCapB; simpa [BitVec.ule] using hsp1LtCapB
    step_node_load nr, hmNode
    c0_refine wp_store_array32 hmL (i := sp1.toNat) (congrArg (scrBase + ·) (bv64_mul4_eq_ofNat
      (by change 4 * sp1.toNat < 2 ^ 64; omega))) (by omega) fun mL' hmL' => ?_
    have hsp1Succ := bv64_add1_val_toNat (x := sp1) (by omega)
    c0_done hJsp (sp1 + (1 : Val i64), ()) mL' ⟨(by rw [hsp1Succ]; omega), stk.set sp1.toNat nr.a0,
      (by simp [hstkLen]), hmL',
       closedContOk_push1 hcont1 hsp1Succ hsp1LtLen ha0Eq ha0Lt fun hc0 => by
         rw [htidGetD]
         exact DagTermIsClosed.mk htidLt hwnr hnotVar hnotForall hnotExists (fun _ => hc0)
           (fun h _ => by rw [har1] at h; cases h) (fun h _ => by rw [har1] at h; cases h)
           (fun h _ => by rw [har1] at h; cases h) (fun h => by rw [har1] at h; cases h)
           (fun h => by rw [har1] at h; cases h)⟩
  · have hneInl1 : wnr.ar ≠ .inline1 := fun he =>
      of_decide_eq_false harNotInl1B ((harIff .inline1).mpr he)
    peel_p_group Psp, hJsp, hJsp2
    c0_refine wp_jnz_split' (fun harInl2B => ?_) (fun harNotInl2B => ?_)
    · have har2 : wnr.ar = .inline2 := (harIff .inline2).mp (of_decide_eq_true harInl2B)
      peel_p_group Psp, hJsp2, hJsp2T
      c0_refine wp_jnz_split' (fun hopTestB => ?_) (fun hopNotTestB => ?_)
      · have hopT : wnr.op = NodeOp.dtTester.toUInt16 := (hopIff _).mp (of_decide_eq_true hopTestB)
        have ha1Lt : wnr.a1.toNat < d.nNodes := (hInl2B har2).elim (fun h => Nat.lt_trans h.2.2.2
          htidLt) (fun h => absurd hopT h.1)
        c0_guard_f (hret0 hstkLen hmL), hsp1LtCapB; have hsp1LtCap : sp1.toNat < capW.toNat := by
          change BitVec.ule capW sp1 = false at hsp1LtCapB; simpa [BitVec.ule] using hsp1LtCapB
        step_node_load nr, hmNode
        c0_refine wp_store_array32 hmL (i := sp1.toNat) (congrArg (scrBase + ·) (bv64_mul4_eq_ofNat
          (by change 4 * sp1.toNat < 2 ^ 64; omega))) (by omega) fun mL' hmL' => ?_
        have hsp1Succ := bv64_add1_val_toNat (x := sp1) (by omega)
        c0_done hJsp2T (sp1 + (1 : Val i64), ()) mL' ⟨(by rw [hsp1Succ]; omega), stk.set sp1.toNat
          nr.a1, (by simp [hstkLen]), hmL',
           closedContOk_push1 hcont1 hsp1Succ hsp1LtLen ha1Eq ha1Lt fun hc1 => by
             rw [htidGetD]; exact DagTermIsClosed.mk htidLt hwnr hnotVar hnotForall hnotExists
               (fun h => by rw [har2] at h; cases h) (fun _ _ => hc1)
               (fun _ hne => absurd hopT hne) (fun _ hne => absurd hopT hne)
               (fun h => by rw [har2] at h; cases h) (fun h => by rw [har2] at h; cases h)⟩
      · have hopNT : wnr.op ≠ NodeOp.dtTester.toUInt16 := fun he =>
          of_decide_eq_false hopNotTestB ((hopIff _).mpr he)
        have ha01Lt : wnr.a0.toNat < d.nNodes ∧ wnr.a1.toNat < d.nNodes := (hInl2B har2).elim (fun h
          => absurd h.1 hopNT) (fun h => ⟨Nat.lt_trans h.2.1 htidLt, Nat.lt_trans h.2.2 htidLt⟩)
        c0_guard_f (hret0 hstkLen hmL), hsp2LeCapB
        have hsp2LeCap : sp1.toNat + 2 ≤ capW.toNat := by
          have hadd2 := bv64_add2_val_toNat (x := sp1) (by omega)
          dsimp [Arg.val] at hsp2LeCapB; simp only [BitVec.ult, decide_eq_false_iff_not]
            at hsp2LeCapB; change ¬ capW.toNat < (sp1 + (2 : Val i64)).toNat at hsp2LeCapB; omega
        have hsp1Add1 := bv64_add1_val_toNat (x := sp1) (by omega)
        have hsp1Add2 := bv64_add2_val_toNat (x := sp1) (by omega); step_node_load nr, hmNode
        c0_refine wp_store_array32 hmL (i := sp1.toNat) (congrArg (scrBase + ·) (bv64_mul4_eq_ofNat
          (by change 4 * sp1.toNat < 2 ^ 64; omega))) (by omega) fun mL1 hmL1 => ?_
        rcases cpcWorkRestFrame_node hctx htidLt hmL1 with ⟨_, _, _, hmNode1⟩
        step_node_load nr, hmNode1
        c0_refine wp_store_array32 hmL1 (i := sp1.toNat + 1) (congrArg (scrBase + ·)
          ((bv64_mul4_eq_ofNat (by rw [hsp1Add1]; omega)).trans (by rw [hsp1Add1])))
          (by simp [hstkLen]; omega) fun mL2 hmL2 => ?_
        c0_done hJsp2T (sp1 + (2 : Val i64), ()) mL2 ⟨(by rw [hsp1Add2]; exact hsp2LeCap), _,
          (by simp [hstkLen]), hmL2, closedContOk_push2 hcont1 hsp1Add2 (by omega) ha0Eq ha1Eq
          ha01Lt.1 ha01Lt.2
             fun hc0 hc1 => by
               rw [htidGetD]; exact DagTermIsClosed.mk htidLt hwnr hnotVar hnotForall hnotExists
                 (fun h => by rw [har2] at h; cases h) (fun _ he => absurd he hopNT)
                 (fun _ _ => hc0) (fun _ _ => hc1)
                 (fun h => by rw [har2] at h; cases h) (fun h => by rw [har2] at h; cases h)⟩
    · have hneInl2 : wnr.ar ≠ .inline2 := fun he =>
        of_decide_eq_false harNotInl2B ((harIff .inline2).mpr he)
      peel_p_group Psp, hJsp2, hJsp3
      c0_refine wp_jnz_split' (fun harAppB => ?_) (fun harNotAppB => ?_)
      · have harA : wnr.ar = .symApp := (harIff .symApp).mp (of_decide_eq_true harAppB)
        rcases hAppB harA with ⟨_, ha1Ge2, hpoolLe, hchildrenA⟩
        have hpoolLeD : wnr.a0.toNat + wnr.a1.toNat ≤ (d.poolForNode tidW.toNat).size := hpoolLe
        c0_refine wp_call_pool_base_ctx hPoolBase tidW.toNat hctx hmDagL rfl rfl rfl ?_
        step_closed_pool_loop d, hctx, hRd32, hret0, hJsp3, scrBase, Rscr, capW, stk, hstkLen, mL,
          hmL, sp1, hcont1, tidW, nr, wnr, htidLt, ha0Eq, ha1Eq, hpoolLeD, 1, 1#32, rfl, (by omega),
          (fun i hlo hhi => by
            have h1 := (hchildrenA (by omega)).2 (i - 1) (by omega) (by omega)
            have hEq : (d.poolForNode tidW.toNat)[wnr.a0.toNat + 1 + (i - 1)]'(by omega) =
                (d.poolForNode tidW.toNat)[wnr.a0.toNat + i]'(by omega) := by congr 1; omega
            exact Nat.lt_trans (hEq ▸ h1) htidLt),
          (fun hargs => by
            rw [htidGetD]; exact DagTermIsClosed.mk htidLt hwnr hnotVar hnotForall hnotExists
              (fun h => by rw [harA] at h; cases h) (fun h _ => by rw [harA] at h; cases h)
              (fun h _ => by rw [harA] at h; cases h) (fun h _ => by rw [harA] at h; cases h)
              (fun _ => hargs) (fun h => by rw [harA] at h; cases h))
      · have hneApp : wnr.ar ≠ .symApp :=
          fun he => of_decide_eq_false harNotAppB ((harIff .symApp).mpr he)
        peel_p_group Psp, hJsp3, hJsp4
        c0_refine wp_jnz_split' (fun harPoolB => ?_) (fun harNotPoolB => ?_)
        · have harP : wnr.ar = .pooled := (harIff .pooled).mp (of_decide_eq_true harPoolB)
          rcases hPoolB harP with ⟨hpoolLe, hpCases⟩
          have hpoolLeD : wnr.a0.toNat + wnr.a1.toNat ≤ (d.poolForNode tidW.toNat).size := hpoolLe
          c0_refine wp_call_pool_base_ctx hPoolBase tidW.toNat hctx hmDagL rfl rfl rfl ?_
          let startK : Nat := if wnr.op == NodeOp.dtUpdater.toUInt16 then 1 else 0
          c0_refine wp_join_same (ts := [i32])
            (fun (skW, ()) => skW.toNat = startK ∧ startK ≤ wnr.a1.toNat)
            (fun _ (skW, ()) ⟨hskVal, hskLeA1⟩ => ?_) (fun _ hJsk => by
              c0_refine wp_jnz_split'
                (fun hupdB => by
                  have hopU : wnr.op = NodeOp.dtUpdater.toUInt16 := (hopIff _).mp (of_decide_eq_true
                    hupdB)
                  have hsk1 : startK = 1 := by simp [startK, hopU]
                  have ha13 : 1 ≤ wnr.a1.toNat :=
                    hpCases.elim (fun h => by have := h.2.2.1; omega) (fun h => absurd hopU h.1)
                  c0_done hJsk (1#32, ()) ⟨hsk1.symm, hsk1 ▸ ha13⟩)
                (fun hnotUpdB => by
                  have hnotU : wnr.op ≠ NodeOp.dtUpdater.toUInt16 :=
                    fun he => of_decide_eq_false hnotUpdB ((hopIff _).mpr he)
                  have hsk0 : startK = 0 := by
                    simp [startK, Bool.eq_false_iff.mpr fun h => hnotU (beq_iff_eq.mp h)]
                  c0_done hJsk (0#32, ()) ⟨hsk0.symm, (by omega)⟩))
          (try dsimp only [Blocks.get])
          step_closed_pool_loop d, hctx, hRd32, hret0, hJsp4, scrBase, Rscr, capW, stk, hstkLen, mL,
            hmL, sp1, hcont1, tidW, nr, wnr, htidLt, ha0Eq, ha1Eq, hpoolLeD, startK, skW, hskVal,
            hskLeA1,
            (fun i hlo hhi => by
              rcases hpCases with ⟨hopU, _, _, hupdB⟩ | ⟨_, _, hgenB⟩
              · have hsk1 : startK = 1 := by simp [startK, hopU]
                rcases hupdB (by omega) (by omega) (by omega) with ⟨_, hb1, hb2⟩
                rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
                · exact Nat.lt_trans hb1 htidLt
                · exact Nat.lt_trans hb2 htidLt
              · exact Nat.lt_trans (hgenB i hhi (by omega)) htidLt),
            (fun hpargs => by
              rw [htidGetD]
              exact DagTermIsClosed.mk htidLt hwnr hnotVar hnotForall hnotExists (fun h => absurd h
                hneInl1) (fun h _ => absurd h hneInl2) (fun h _ => absurd h hneInl2) (fun h _ =>
                absurd h hneInl2) (fun h => absurd h hneApp) (fun _ => hpargs))
        · have hnePool : wnr.ar ≠ .pooled := fun he =>
            of_decide_eq_false harNotPoolB ((harIff .pooled).mpr he)
          c0_done hJsp4 (sp1, ()) mL ⟨(by omega), stk, hstkLen, hmL, closedContOk_replace_top hcont1
            (Nat.le_refl _) (fun _ _ => rfl)
               (fun _ h1 h2 => absurd h2 (Nat.not_lt_of_ge h1)) (fun _ => by
                 rw [htidGetD]
                 exact DagTermIsClosed.mk htidLt hwnr hnotVar hnotForall hnotExists (fun h => absurd
                   h hneInl1) (fun h _ => absurd h hneInl2) (fun h _ => absurd h hneInl2) (fun h _
                   => absurd h hneInl2) (fun h => absurd h hneApp) (fun h => absurd h hnePool))⟩
#assert_std3 cpc_term_is_closed_wp
/-! ## 3. `cpc_check_dt_quant` WP Proof (`cpcCheckDtQuantSpec`) -/
private theorem pack_u32_pair_props (c0 c1 : BitVec 32) :
    let pq : BitVec 64 := BitVec.setWidth 64 c0 ||| (BitVec.setWidth 64 c1 <<< (32 : Nat))
    BitVec.setWidth 32 pq = c0 ∧ BitVec.setWidth 32 (pq >>> (32 : BitVec 64)) = c1 ∧
    (c0 ≠ 0xFFFFFFFF#32 → pq ≠ 0xFFFFFFFFFFFFFFFF#64) := by
  dsimp only
  have hlo : BitVec.setWidth 32 (BitVec.setWidth 64 c0 ||| (BitVec.setWidth 64 c1 <<< (32 : Nat))) =
      c0 := by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have hshr : ∀ x : BitVec 64, x >>> (32 : BitVec 64) = x >>> (32 : Nat) := fun x => by
    change x >>> 32#64 = x >>> (32 : Nat); rw [BitVec.ushiftRight_eq']; rfl
  rw [hshr]
  have hhi : BitVec.setWidth 32 ((BitVec.setWidth 64 c0 ||| (BitVec.setWidth 64 c1 <<< (32 : Nat)))
      >>> (32 : Nat)) = c1 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; have hi64 : 32 + i < 64 := by omega
    simp [hi, hi64]
  refine ⟨hlo, hhi, fun hc0 hpq => hc0 ?_⟩; rw [← hlo, hpq]; rfl
private theorem wp_call_unwrap_not_ctx {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem
    64} (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec) {wfMode : WfMode} {in0Ptr certPtr :
    BitVec 64} {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array
    SmtSort} {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo} {R : Mem 64 →
    Prop} {nid : Nat} {aIn0 aCert : Arg Val i64} {aNid : Arg Val i32} {k : Tup Val [i32] → Expr Val
    Cont rs} (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes) (hm
    : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m) (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val
    = certPtr) (hnid : nid < p.nodes.size + c.nodesX.size) (haNid : aNid.val.toNat = nid) (hk : ∀ r
    : BitVec 32, (r ≠ 0xFFFFFFFF#32 → ∃ a : UInt32, dagUnwrapNot? ⟨p, c⟩ nid = some a ∧ a ≠ noneId ∧
    r = a.toBitVec ∧ a.toNat < p.nodes.size + c.nodesX.size) → wp Γ Q X (k (r, ())) m) : wp Γ Q X
    (.call (as := [i64, i64, i32]) (bs := [i32]) "cpc_unwrap_not" (aIn0, aCert, aNid, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [haIn0, haCert]; apply hUnwrap
  refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R, hctx, (by rwa [haNid]), hm,
    ?_⟩
  rw [haNid]; cases hu : dagUnwrapNot? ⟨p, c⟩ nid with
  | none => exact hk 0xFFFFFFFF#32 (fun h => absurd rfl h)
  | some a =>
    have huOrig := hu; unfold dagUnwrapNot? at hu
    rcases rawDagCtx_node_lookup hctx hnid with ⟨_, hnidN, nr, hnr⟩
    rw [hnr] at hu; dsimp only at hu
    by_cases hcond : (nr.ar == .inline1 && nr.op == NodeOp.not.toUInt16) = true
    · rw [ite_eq_left hcond] at hu; have haEq := (Option.some.inj hu).symm; subst haEq
      simp only [Bool.and_eq_true, arityCode_beq_iff] at hcond
      have hnb := nodeRec_bounds_of_rawDagCtx hctx hnidN hnr; dsimp only at hnb
      have haLt : nr.a0.toNat < p.nodes.size + c.nodesX.size := Nat.lt_trans
        (hnb.2.2.2.2.2.2.2.2.2.2.2.1 hcond.1).1 hnid
      have hnNodesLt : (⟨p, c⟩ : DagView).nNodes < noneId.toNat := hnb.2.2.1
      have haNe : nr.a0 ≠ noneId := fun he => by
        rw [he] at haLt; exact Nat.lt_irrefl _ (Nat.lt_trans haLt hnNodesLt)
      exact hk nr.a0.toBitVec (fun _ => ⟨nr.a0, huOrig, haNe, rfl, haLt⟩)
    · rw [ite_eq_right hcond] at hu; cases hu
private theorem wp_call_bin_children_or_ctx {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m :
    Mem 64} (hBin : Γ.Has "cpc_bin_children" cpcBinChildrenSpec) {wfMode : WfMode} {in0Ptr certPtr :
    BitVec 64} {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array
    SmtSort} {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo} {R : Mem 64 →
    Prop} {nid : Nat} {aIn0 aCert : Arg Val i64} {aNid aOp : Arg Val i32} {k : Tup Val [i64] → Expr
    Val Cont rs} (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m) (haIn0 : aIn0.val = in0Ptr) (haCert :
    aCert.val = certPtr) (hnid : nid < p.nodes.size + c.nodesX.size) (haNid : aNid.val.toNat = nid)
    (haOp : aOp.val = 0x000A#32) (hk : ∀ pq : BitVec 64, (pq ≠ 0xFFFFFFFFFFFFFFFF#64 → ∃ l0 l1 :
    UInt32, dagBinChildren? ⟨p, c⟩ nid NodeOp.or.toUInt16 = some (l0, l1) ∧ BitVec.setWidth 32 pq =
    l0.toBitVec ∧ BitVec.setWidth 32 (pq >>> (32 : BitVec 64)) = l1.toBitVec ∧ l0.toNat <
    p.nodes.size + c.nodesX.size ∧ l1.toNat < p.nodes.size + c.nodesX.size) → wp Γ Q X (k (pq, ()))
    m) : wp Γ Q X (.call (as := [i64, i64, i32, i32]) (bs := [i64]) "cpc_bin_children" (aIn0, aCert,
    aNid, aOp, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [haIn0, haCert, haOp]; apply hBin
  refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R, hctx, (by rwa [haNid]),
    (by decide), hm, ?_⟩
  rw [haNid, show UInt16.ofNat (0x000A#32 : BitVec 32).toNat = NodeOp.or.toUInt16 from rfl]
  cases hb : dagBinChildren? ⟨p, c⟩ nid NodeOp.or.toUInt16 with
  | none => exact hk 0xFFFFFFFFFFFFFFFF#64 (fun h => absurd rfl h)
  | some pair =>
    have hbOrig := hb; rcases pair with ⟨l0, l1⟩
    rcases pack_u32_pair_props l0.toBitVec l1.toBitVec with ⟨hlo, hhi, _⟩
    have hbBounds : l0.toNat < p.nodes.size + c.nodesX.size ∧ l1.toNat < p.nodes.size +
        c.nodesX.size := by
      unfold dagBinChildren? at hb; rcases rawDagCtx_node_lookup hctx hnid with ⟨_, hnidN, nr, hnr⟩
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
            rcases hnb.2.2.2.2.2.2.2.2.2.2.2.2.2.1 harP.1 with ⟨hpoolLe, ⟨hU, _⟩ | ⟨_, _, hchild⟩⟩
            · rw [hopO] at hU; cases hU
            · have ha12 : nr.a1.toNat = 2 := by rw [harP.2]; rfl
              have hp0 : nr.a0.toNat < ((⟨p, c⟩ : DagView).poolForNode nid).size := by omega
              have hp1 : nr.a0.toNat + 1 < ((⟨p, c⟩ : DagView).poolForNode nid).size := by omega
              rw [Array.getElem?_eq_getElem hp0, Array.getElem?_eq_getElem hp1] at hb
              simp only [Option.some.injEq, Prod.mk.injEq] at hb; rcases hb with ⟨rfl, rfl⟩
              exact ⟨Nat.lt_trans (hchild 0 (by omega) hp0) hnid, Nat.lt_trans (hchild 1 (by omega)
                hp1) hnid⟩
          · simp [harP] at hb
    exact hk _ fun _ => ⟨l0, l1, hbOrig, hlo, hhi, hbBounds.1, hbBounds.2⟩
private theorem resolvePrems_zero_of_size {stepIdx : Nat} {facts : Array (Option TermId)} {prems :
    Array FactId} {premTerms : List TermId} (hsz : prems.size = 0) (hres : rawResolvePrems? stepIdx
    facts prems.toList = some premTerms) : premTerms = [] := by
  have hnil : prems.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hsz)
  rw [hnil] at hres; exact (Option.some.inj hres).symm
private theorem resolvePrems_one_of_active {stepIdx totNodes : Nat} {fw : List (BitVec 32)} {prems :
    Array FactId} {premTerms : List TermId} (hsz : prems.size = 1) (hstepLe : stepIdx ≤ fw.length)
    (hfbnd : ∀ j < stepIdx, fw.getD j 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 → (fw.getD j
    0xFFFFFFFF#32).toNat < totNodes) (hres : rawResolvePrems? stepIdx (decodeRawFacts fw stepIdx)
    prems.toList = some premTerms) :
    let pf0 := prems[0]'(by omega)
    ∃ hpfLt : pf0.toNat < fw.length, (fw[pf0.toNat]'hpfLt).toNat < totNodes ∧
      premTerms = [UInt32.ofBitVec (fw[pf0.toNat]'hpfLt)] := by
  dsimp only; have h1 : prems.toList = [prems[0]'(by omega)] :=
    List.ext_getElem (by simp [hsz]) fun i _ hi2 => by
      cases (show i = 0 by simp at hi2; omega); simp [Array.getElem_toList]
  rw [h1] at hres; unfold rawResolvePrems? at hres
  by_cases hltS : (prems[0]'(by omega)).toNat < stepIdx
  · simp only [hltS, ↓reduceIte, decodeRawFacts_getElem? fw stepIdx _ hltS] at hres
    have hpfLt : (prems[0]'(by omega)).toNat < fw.length := Nat.lt_of_lt_of_le hltS hstepLe
    have hgdEq : fw.getD (prems[0]'(by omega)).toNat 0xFFFFFFFF#32 = fw[(prems[0]'(by omega)).toNat]
      := list_getD_eq_getElem fw 0xFFFFFFFF#32 hpfLt
    by_cases hnone : fw.getD (prems[0]'(by omega)).toNat 0xFFFFFFFF#32 = 0xFFFFFFFF#32
    · rw [hnone] at hres; simp at hres
    · simp only [hnone, ↓reduceIte, rawResolvePrems?, Option.some.injEq] at hres
      refine ⟨hpfLt, ?_, (by rw [← hres, hgdEq])⟩; have hb := hfbnd _ hltS hnone; rwa [hgdEq] at hb
  · simp [hltS] at hres
private theorem step_args_eq_map_u32 {cert : List UInt8} {args : Array UInt32}
    {baseWord nv : Nat} (hsz : args.size = nv)
    (hget : ∀ j (hj : j < args.size), args[j]'hj = UInt32.ofNat (u32AtBytes cert (baseWord + j))) :
    args.toList = (List.range nv).map fun k => UInt32.ofNat (u32AtBytes cert (baseWord + k)) := by
  apply List.ext_getElem (by simp [hsz])
  intro k hk1 hk2
  rw [Array.getElem_toList, hget k (by simpa using hk1), List.getElem_map, List.getElem_range]
private theorem step_args_eq_cons_map_u32 {cert : List UInt8} {args : Array UInt32}
    {baseWord nv : Nat} (hsz : args.size = nv + 1)
    (hget : ∀ j (hj : j < args.size), args[j]'hj = UInt32.ofNat (u32AtBytes cert (baseWord + j))) :
    args.toList = (args[0]'(by omega)) ::
      ((List.range nv).map fun k => UInt32.ofNat (u32AtBytes cert (baseWord + 1 + k))) := by
  apply List.ext_getElem (by simp [hsz])
  intro k hk1 hk2; cases k with
  | zero => simp [Array.getElem_toList]
  | succ j =>
    rw [Array.getElem_toList, List.getElem_cons_succ, List.getElem_map, List.getElem_range, hget (j
      + 1) (by simpa using hk1)]; congr 1; congr 1; omega
private theorem stepHdr_opc_props {sh : CpcStepHdr} {hdr : StepHeader} (hm : sh.toWire = hdr) :
    let opcW : BitVec 32 := sh.opc_flags &&& 0xFFFF#32
    sh.concl = hdr.concl.toBitVec ∧ sh.n_prem = hdr.nPrem.toBitVec ∧
    sh.n_arg = hdr.nArg.toBitVec ∧ opcW.toNat < 2 ^ 16 ∧ UInt16.ofNat opcW.toNat = hdr.opc ∧
    ∀ (c16 : UInt16), opcW = BitVec.ofNat 32 c16.toNat ↔ hdr.opc = c16 := by
  dsimp only; have hf := stepHdr_fields_of_toWire (sh := sh) hm
  have hopcLt : (sh.opc_flags &&& 0xFFFF#32).toNat < 2 ^ 16 := by
    rw [BitVec.toNat_and, show (0xFFFF#32 : BitVec 32).toNat = 2 ^ 16 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  refine ⟨(congrArg UInt32.toBitVec hf.2.2.2.1).symm, (congrArg UInt32.toBitVec hf.2.2.2.2.1).symm,
    (congrArg UInt32.toBitVec hf.2.2.2.2.2).symm, hopcLt, (by rw [← hf.2.1, UInt16.ofNat_toNat]),
    fun c16 => ?_⟩; have hcLt : c16.toNat < 65536 := c16.toBitVec.isLt
  refine ⟨fun h => UInt16.toNat_inj.mp ?_, fun h => BitVec.eq_of_toNat_eq ?_⟩
  · rw [hf.2.1, h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · rw [← hf.2.1, h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
local macro "step_quant_clause_head" hBin:ident "," hUnwrap:ident "," hctx:ident "," hmBuf:ident ","
    hret0:ident "," wpRdStepWord:ident "," s:ident "," sh:ident "," pos:ident "," premTerms:ident
    "," hconclLt:ident "," hconclBv:ident "," hnpBv:ident "," hnaBv:ident "," hargSz:ident ","
    hresPrems:ident "," hnp0:ident "," hpremsNil:ident "," hnaGe2:ident "," l01W:ident "," l0:ident
    "," r1Tid:ident "," hbinOr:ident "," hhi1:ident "," hr1Lt:ident "," uTid:ident "," huUnw:ident
    "," huNe:ident "," huLt:ident "," hqArg0B:ident : tactic =>
  `(tactic| (
    c0_guard_f ($hret0), hnp0B; c0_guard_f ($hret0), hnaGe2B
    have $hnp0 : ($s).header.nPrem.toNat = 0 := by
      have h1 := bne_eq_false_iff_eq.mp hnp0B; rw [($hnpBv)] at h1; exact congrArg BitVec.toNat h1
    have $hpremsNil : $premTerms = [] := resolvePrems_zero_of_size (by omega) $hresPrems
    have $hnaGe2 : 2 ≤ ($s).args.size := by
      have h1 : ¬ ($sh).n_arg.toNat < 2 := by
        dsimp [Arg.val] at hnaGe2B; simpa [BitVec.ult] using hnaGe2B
      rw [($hnaBv), UInt32.toNat_toBitVec, ← ($hargSz)] at h1; omega
    c0_refine wp_call_bin_children_or_ctx $hBin $hctx $hmBuf rfl rfl $hconclLt
      (by dsimp [Arg.val]; rw [($hconclBv), UInt32.toNat_toBitVec]) rfl fun $l01W hl01Ok => ?_
    c0_guard_f ($hret0), hl01GoodB; rcases hl01Ok (of_decide_eq_false hl01GoodB) with
      ⟨$l0, $r1Tid, $hbinOr, hlo0, $hhi1, hl0Lt, $hr1Lt⟩
    c0_refine wp_call_unwrap_not_ctx $hUnwrap $hctx $hmBuf rfl rfl hl0Lt
      (by dsimp [Arg.val]; rw [hlo0, UInt32.toNat_toBitVec]) fun uW huOk => ?_
    c0_guard_f ($hret0), huNzB
    rcases huOk (of_decide_eq_false huNzB) with ⟨$uTid, $huUnw, $huNe, huBv, $huLt⟩; subst huBv
    have hpos4 := bv64_add_const_toNat (x := $pos) (c := 4) (by omega)
    c0_refine $wpRdStepWord (w := ($pos).toNat + 4) (by omega) hpos4 ?_
    c0_guard_f ($hret0), $hqArg0B))
local macro "step_quant_clause_subst" in0:ident "," cert:ident "," s:ident "," pos:ident ","
    stepOff:ident "," stepWordOff:ident "," hswDef:term "," hAddr:ident "," hctx:ident ","
    hmBuf:ident "," hret0:ident "," wpCallSubst:ident "," hnaBv:ident "," hargSz:ident ","
    hargAt:ident "," hqArg0B:ident "," qTid:ident "," hqLt:ident "," hqWNat:term "," hinstWNat:term
    "," hinstLt:ident "," wantOp:term "," wqnr:ident "," targs:ident "," hwqnr:ident "," hqOp:ident
    "," hargsCons:ident "," r:ident "," mOut:ident "," hr01:ident "," hmOut:ident "," hrOk:ident :
    tactic =>
  `(tactic| (
    have harg0EqQ : ($s).args[0]'(by omega) = $qTid := by
      have h1 := (bne_eq_false_iff_eq.mp $hqArg0B).symm; have ha0 := $hargAt 0 (by omega)
      rw [show $stepOff / 4 + ($pos).toNat + 4 + ($s).header.nPrem.toNat + 0 =
          $stepWordOff + (($pos).toNat + 4) by rw [($hswDef)]; omega] at ha0
      rw [ha0]; apply UInt32.toNat_inj.mp; have h2 := congrArg BitVec.toNat h1
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _)] at h2
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]; exact h2.trans ($hqWNat)
    c0_refine wp_call_node_addr_ctx $hAddr $hctx $hmBuf rfl rfl $hqLt ($hqWNat) fun $wqnr _ $hwqnr
      hmQnr => ?_; let qnr := rawNodeRec $in0 $cert ($qTid).toNat
    have hqnb := nodeRec_bounds_of_rawDagCtx $hctx $hqLt $hwqnr; dsimp only at hqnb
    rcases hqnb with ⟨_, _, _, _, _, hqa1Eq, _, hqopEq, hqarEq, _⟩
    rcases raw_op_ar_decode3 hqopEq hqarEq with ⟨hqExact, _, _⟩
    step_node_load qnr, hmQnr; c0_guard_f ($hret0), hqOpB
    step_node_load qnr, hmQnr; c0_guard_f ($hret0), hqa1NaB
    have $hqOp : ($wqnr).ar = .pooled ∧ ($wqnr).op = ($wantOp).toUInt16 := (hqExact
      ($wantOp).toUInt16 .pooled).mp (bne_eq_false_iff_eq.mp hqOpB)
    have hqa1Sz : ($wqnr).a1.toNat = ($s).args.size := by
      have h1 := congrArg BitVec.toNat (bne_eq_false_iff_eq.mp hqa1NaB)
      rw [hqa1Eq, ($hnaBv), UInt32.toNat_toBitVec, UInt32.toNat_toBitVec, ← ($hargSz)] at h1
      exact h1
    have hpos5 := bv64_add_const_toNat (x := $pos) (c := 5) (by omega)
    let $targs := (List.range (($wqnr).a1.toNat - 1)).map fun k =>
      UInt32.ofNat (u32AtBytes $cert ($stepWordOff + (($pos).toNat + 5) + k))
    have $hargsCons : ($s).args.toList = $qTid :: $targs := by
      rw [← harg0EqQ]
      exact step_args_eq_cons_map_u32 (baseWord := $stepWordOff + (($pos).toNat + 4))
        (by omega) (fun j hj => by rw [$hargAt j hj]; congr 1; congr 1; rw [($hswDef)]; omega)
    c0_refine $wpCallSubst ($hqWNat) ($hinstWNat) hpos5 $hqLt $hinstLt $hwqnr ($hqOp).1 ?_
      (by omega) (by omega) rfl fun $r $mOut $hr01 $hmOut $hrOk => ?_))
public theorem cpc_check_dt_quant_wp (Γ : Env) (hSplit : Γ.Has "cpc_check_dt_split"
    cpcCheckDtSplitSpec) (hCore : Γ.Has "cpc_check_dt_core" cpcCheckDtCoreSpec) (hCycle : Γ.Has
    "cpc_check_dt_cycle" cpcCheckDtCycleSpec) (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) (hAddr :
    Γ.Has "cpc_node_addr" cpcNodeAddrSpec) (hSubst : Γ.Has "cpc_check_subst_iter"
    cpcCheckSubstIterSpec) (hBin : Γ.Has "cpc_bin_children" cpcBinChildrenSpec) (hUnwrap : Γ.Has
    "cpc_unwrap_not" cpcUnwrapNotSpec) : ∀ xs m Q X, cpcCheckDtQuantSpec xs m Q X → Func.wp Γ
    cpc_check_dt_quant_body xs m Q X := by
  rintro ⟨workPtr, stepBase, pos, ⟨⟩⟩ m Q X ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert,
    p, rom, c, allSorts, allSyms, allNodes, stepIdx, ws, s, premTerms, F, hstepBase, hactOrig, hm,
    hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 m (Or.inl rfl) hm (fun h => absurd h (by decide))
  have hactCopy := hactOrig
  rcases hactOrig with ⟨hctx, hwFit, hwlLe, hstEq, hfactLen, _, _, hfactBnd, hstepLtH, hsAt,
    hposEnc, _, hconclLtH, hresPrems⟩
  have hinv := rawDagCtx_inv hctx; rcases workScratch_setup hctx hwlLe hstEq with
    ⟨hnNodesLtNone, hstIn0, hstCert, _, _, hstTotNodes, _⟩
  have htotNodesEq : p.header.nNodes.toNat + c.header.nNodesX.toNat = p.nodes.size + c.nodesX.size
      := by rw [hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hconclLt : s.header.concl.toNat < p.nodes.size + c.nodesX.size := by omega
  have hwp := workLayout_props p.header.nNodes.toNat c.header
    (by rw [htotNodesEq]; exact Nat.lt_trans hnNodesLtNone (by decide))
  dsimp only at hwp; let wl := computeWorkLayout p.header.nNodes.toNat c.header
  have hstepLeFact : stepIdx ≤ ws.fact.length := by rw [hfactLen]; have := hwp.2.2.2.2.1; omega
  have hstepLtA : stepIdx < c.steps.size := by
    rw [hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hstepLtH
  have hsEqGet : c.steps[stepIdx]'hstepLtA = s := Option.some.inj ((Array.getElem?_eq_getElem
    hstepLtA).symm.trans hsAt)
  have hdrop : c.steps.toList.drop stepIdx = s :: c.steps.toList.drop (stepIdx + 1) := by
    simpa [Array.getElem_toList, hsEqGet] using
      List.drop_eq_getElem_cons (show stepIdx < c.steps.toList.length by simpa using hstepLtA)
  have hposEnc' := hposEnc; rw [hdrop] at hposEnc'
  rcases cert_step_at_pos_of_decodeCert hctx.2.2.1 hdrop hposEnc' with
    ⟨_, _, hpremSz, hargSz, _, hstepBnd, hnextLe, hhdrMatch, hpremAt, hargAt, _⟩
  let stepOff := c.header.layout.stepOff; let stepWordOff := stepOff / 4
  let sh := stepHdrAt cert (stepOff + 4 * pos.toNat)
  let opcW : BitVec 32 := sh.opc_flags &&& 0xFFFF#32
  rcases stepHdr_opc_props hhdrMatch with ⟨hconclBv, hnpBv, hnaBv, hopcLt16, hopcEq, hopcIff⟩
  have hcertFit : certPtr.toNat + cert.length < 2 ^ 64 := by
    have hdagC := hctx.1.2.2; simp only [↓reduceIte] at hdagC; exact hdagC.2.1
  have hstepBase4 : stepBase = certPtr + BitVec.ofNat 64 (4 * stepWordOff) := by
    rw [hstepBase]; congr 1; congr 1; dsimp [stepWordOff, stepOff]; omega
  let Rbuf : Mem 64 → Prop := CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F
  have hmBuf : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ Rbuf) m := sep_cast hm
    (by dsimp only [Rbuf, wl]; ac_rfl)
  have hmCert : (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ Rbuf)) m := sep_cast hm
    (by dsimp only [Rbuf, wl]; ac_rfl)
  have hmSh := bytes_focus_stepHdr (off := stepOff + 4 * pos.toNat) (by omega) (by omega) hmCert
  rcases cpcWork_focus_state hm with ⟨_, hmSt⟩
  have hmWf := hm; focus_slice .fact at hmWf; dsimp only [Ws.Store.get] at hmWf
  have hmFact : (array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆ (Ws.Rest
    (cpcWorkSchema workPtr wl (workLen.toNat - wl.scratchOff)).toSetLens.toStateLens
        ws [.fact] ⋆ bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) m :=
    sep_cast hmWf (by ac_rfl)
  clear hmWf; have hstFactOff : ws.state.fact_off = BitVec.ofNat 64 wl.factOff := by rw [hstEq]; rfl
  have hstepWords32 : c.header.stepWords.toNat < 2 ^ 32 := c.header.stepWords.toBitVec.isLt
  have hshAddr : stepBase + (pos <<< (2 : BitVec 64)) = certPtr + BitVec.ofNat 64 (stepOff + 4 *
      pos.toNat) := by
    rw [hstepBase, show pos <<< (2 : BitVec 64) = pos <<< 2#64 from rfl, bv64_shl2_eq (by omega),
      ptr_add_ofNat_assoc]
  have wpRdStepWord : ∀ {rs : List Ty} {Q' : Post rs} {aWord : Arg Val i64} {w : Nat} {k : Tup Val
      [i32] → Expr Val Cont rs}, w < c.header.stepWords.toNat → aWord.val.toNat = w → wp Γ Q' X (k
      (BitVec.ofNat 32 (u32AtBytes cert (stepWordOff + w)), ())) m → wp Γ Q' X (.call (as := [i64,
      i64]) (bs := [i32]) "cpc_rd_u32" (Arg.var stepBase, aWord, ()) k) m := by
    intro rs Q' aWord w k hw hword hk; apply wp_call_of_spec; dsimp only [vals]; apply hRd32
    refine ⟨certPtr, cert, stepWordOff, bytes in0Ptr in0 ⋆ Rbuf, hstepBase4, hcertFit,
      (by rw [hword]; omega), hmCert, ?_⟩; rwa [hword]
  have wpCallSubst : ∀ {aQ aInst : Arg Val i32} {aTidx : Arg Val i64} {qN instN tidxN : Nat} {wqnr :
    NodeRec} {targs : List UInt32} {k : Tup Val [i64] → Expr Val Cont [i64]}, aQ.val.toNat = qN →
    aInst.val.toNat = instN → aTidx.val.toNat = tidxN → qN < p.nodes.size + c.nodesX.size → instN <
    p.nodes.size + c.nodesX.size → (⟨p, c⟩ : DagView).nodeRec? qN = some wqnr → wqnr.ar = .pooled →
    (wqnr.op = NodeOp.forallOp.toUInt16 ∨ wqnr.op = NodeOp.existsOp.toUInt16) →
    2 ≤ wqnr.a1.toNat → 4 * (stepWordOff + tidxN + (wqnr.a1.toNat - 1)) ≤ cert.length →
      targs = ((List.range (wqnr.a1.toNat - 1)).map fun j =>
        UInt32.ofNat (u32AtBytes cert (stepWordOff + tidxN + j))) →
      (∀ (r : BitVec 64) (m' : Mem 64), (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl (workLen.toNat -
          wl.scratchOff) ws ⋆ F) m' →
        (r = 1#64 → DagQuantSubstOk ⟨p, c⟩ qN instN targs) → wp Γ Q X (k (r, ())) m') →
      wp Γ Q X (.call (as := [i64, i32, i32, i64, i64]) (bs := [i64]) "cpc_check_subst_iter"
        (Arg.var workPtr, aQ, aInst, Arg.var stepBase, aTidx, ()) k) m := by
    intro aQ aInst aTidx qN instN tidxN wqnr targs k haQ haI haT hqL hiL hwq har hqop hge hbnd ht hk
    apply wp_call_of_spec; dsimp only [vals]; apply hSubst
    refine ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c, allSorts, allSyms,
      allNodes, ws, wqnr, targs, F, hctx, hwFit, hwlLe, hstEq, hstepBase, (by rwa [haQ]),
      (by rwa [haI]), (by rwa [haQ]), har, hqop, hge, (by rwa [haT]), (by rwa [haT]), hm, ?_⟩
    rw [haQ, haI]; exact hk
  unfold Func.wp cpc_check_dt_quant_body
  (try c0_hstraight); refine wp_load_state_0 hmSt rfl ?_; rw [hstIn0]
  step_state_u64 16, hmSt, ws.state.slice_cert_ptr; rw [hstCert]
  have hshLen : sh.toBytes.length = 16 := sh.toBytes_length
  c0_refine wp_load_bytes_zero rfl (by decide) hmSh hshAddr (by rw [hshLen]; decide)
    (by rw [hshLen]; decide) sh.slice_opc_flags ?_
  c0_refine wp_load_bytes_off 4 rfl (by decide) hmSh (congrArg (· + 4#64) hshAddr)
    (by rw [hshLen]; decide) (by rw [hshLen]; decide) sh.slice_concl ?_
  c0_refine wp_load_bytes_off 8 rfl (by decide) hmSh (congrArg (· + 8#64) hshAddr)
    (by rw [hshLen]; decide) (by rw [hshLen]; decide) sh.slice_n_prem ?_
  c0_refine wp_load_bytes_off 12 rfl (by decide) hmSh (congrArg (· + 12#64) hshAddr)
    (by rw [hshLen]; decide) (by rw [hshLen]; decide) sh.slice_n_arg ?_
  c0_refine wp_join0_same (s.header.opc = StepOp.dtSplit.toUInt16 ∨ s.header.opc =
    StepOp.dtTesterSplit.toUInt16)
    (fun _ hsplitOpc => by
      (try dsimp only [Blocks.get]); (try c0_hstraight)
      apply wp_call_of_spec; dsimp only [vals]; apply hSplit
      refine ⟨in0, cert, p, rom, c, allSorts, allSyms, allNodes, Rbuf, hctx,
        (by rw [hconclBv]; exact hconclLt), hmBuf, fun r hr01 hrOk => ?_⟩
      c0_done hQ r m hr01 hm fun h1 =>
        Or.inl ⟨hsplitOpc, (by rw [hconclBv] at hrOk; exact hrOk h1)⟩)
    (fun _ hJsplit => ?_)
  c0_jnz_or hJsplit, hB, (Or.inl ((hopcIff _).mp (of_decide_eq_true hB)))
  c0_jnz_or hJsplit, hB, (Or.inr ((hopcIff _).mp (of_decide_eq_true hB)))
  c0_refine wp_join0_same (s.header.opc = StepOp.dtClash.toUInt16 ∨ s.header.opc =
    StepOp.dtInjective.toUInt16 ∨ s.header.opc = StepOp.dtCollapseSelector.toUInt16 ∨ s.header.opc =
    StepOp.dtCollapseTester.toUInt16 ∨ s.header.opc = StepOp.dtConsEq.toUInt16)
    (fun _ hcoreOpc => by
      (try dsimp only [Blocks.get]); (try c0_hstraight)
      apply wp_call_of_spec; dsimp only [vals]; apply hCore
      refine ⟨in0, cert, p, rom, c, allSorts, allSyms, allNodes, Rbuf, hctx,
        (by rw [hconclBv]; exact hconclLt), hopcLt16, hmBuf, fun r hr01 hrOk => ?_⟩
      c0_done hQ r m hr01 hm fun h1 =>
        Or.inr (Or.inl ⟨hcoreOpc, by
          have h1' := hrOk h1
          change DagDtCoreOk ⟨p, c⟩ (UInt16.ofNat opcW.toNat) sh.concl.toNat at h1'
          rwa [hopcEq, hconclBv, UInt32.toNat_toBitVec] at h1'⟩))
    (fun _ hJcore => ?_)
  c0_jnz_or hJcore, hB, (Or.inl ((hopcIff _).mp (of_decide_eq_true hB)))
  c0_jnz_or hJcore, hB, (Or.inr (Or.inl ((hopcIff _).mp (of_decide_eq_true hB))))
  c0_jnz_or hJcore, hB, (Or.inr (Or.inr (Or.inl ((hopcIff _).mp (of_decide_eq_true hB)))))
  c0_jnz_or hJcore, hB, (Or.inr (Or.inr (Or.inr (Or.inl ((hopcIff _).mp (of_decide_eq_true hB))))))
  c0_jnz_or hJcore, hB, (Or.inr (Or.inr (Or.inr (Or.inr ((hopcIff _).mp (of_decide_eq_true hB))))))
  c0_refine wp_jnz_split' (fun hB => by
      have hcycOpc : s.header.opc = StepOp.dtCycle.toUInt16 := (hopcIff _).mp (of_decide_eq_true hB)
      (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals]; apply hCycle
      refine ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c, allSorts, allSyms,
        allNodes, stepIdx, ws, s, premTerms, F, hstepBase, hconclBv, hactCopy, hm, fun r hr01 hrOk
        => ?_⟩
      c0_done hQ r m hr01 hm fun h1 =>
        Or.inr (Or.inr (Or.inl ⟨hcycOpc, (by rw [hconclBv] at hrOk; exact hrOk h1)⟩)))
    (fun _ => ?_)
  c0_refine wp_jnz_split' (fun hinstB => ?_) (fun _ => ?_)
  · have hinstOpc : s.header.opc = StepOp.instantiate.toUInt16 := (hopcIff _).mp (of_decide_eq_true
      hinstB); c0_refine wp_jnz_split' (fun hnp1B => ?_) (fun hnpNe1B => ?_)
    · -- `np == 1u`
      have hnp1 : s.header.nPrem.toNat = 1 := by
        have h1 := of_decide_eq_true hnp1B; rw [hnpBv] at h1; exact congrArg BitVec.toNat h1
      have hpremSz1 : s.prems.size = 1 := by omega
      rcases resolvePrems_one_of_active hpremSz1 hstepLeFact hfactBnd hresPrems with
        ⟨hpf0Lt, hqLtTot, hpremsEq⟩
      have hqLt : (ws.fact[(s.prems[0]'(by omega)).toNat]'hpf0Lt).toNat <
          p.nodes.size + c.nodesX.size := by omega
      step_state_u64 48, hmSt, ws.state.slice_fact_off; rw [hstFactOff]
      have hpos4 := bv64_add_const_toNat (x := pos) (c := 4) (by omega)
      c0_refine wpRdStepWord (w := pos.toNat + 4) (by omega) hpos4 ?_
      have hprem0Bv : BitVec.ofNat 32 (u32AtBytes cert (stepWordOff + (pos.toNat + 4))) =
          (s.prems[0]'(by omega)).toBitVec := by
        have hp0 := hpremAt 0 (by omega)
        rw [show stepOff / 4 + pos.toNat + 4 + 0 = stepWordOff + (pos.toNat + 4) by
          dsimp [stepWordOff]; omega] at hp0
        rw [hp0]; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, UInt32.toNat_toBitVec, UInt32.toNat_ofNat']
      rw [hprem0Bv]
      c0_refine wp_load_array32 hmFact (i := (s.prems[0]'(by omega)).toNat) (congrArg ((workPtr +
        BitVec.ofNat 64 wl.factOff) + ·) ((bv64_mul4_eq_ofNat
        (by rw [bv32_setWidth64_toNat]; omega)).trans
        (by rw [bv32_setWidth64_toNat, UInt32.toNat_toBitVec]))) hpf0Lt ?_
      let qW := ws.fact[(s.prems[0]'(by omega)).toNat]'hpf0Lt
      c0_refine wp_call_node_addr_ctx hAddr hctx hmBuf rfl rfl hqLt rfl fun wqnr _ hwqnr hmQnr => ?_
      let qnr := rawNodeRec in0 cert qW.toNat
      have hqnb := nodeRec_bounds_of_rawDagCtx hctx hqLt hwqnr; dsimp only at hqnb
      rcases hqnb with ⟨_, _, _, _, _, hqa1Eq, _, hqopEq, hqarEq, _⟩
      rcases raw_op_ar_decode3 hqopEq hqarEq with ⟨hqExact, _, _⟩; step_node_load qnr, hmQnr
      c0_guard_f (hret0), hqForallB; step_node_load qnr, hmQnr; c0_guard_f (hret0), hqGe2B
      have hqForall : wqnr.ar = .pooled ∧ wqnr.op = NodeOp.forallOp.toUInt16 := (hqExact
        NodeOp.forallOp.toUInt16 .pooled).mp (bne_eq_false_iff_eq.mp hqForallB)
      have hqGe2 : 2 ≤ wqnr.a1.toNat := by
        have h1 : ¬ qnr.a1.toNat < 2 := by
          dsimp [Arg.val] at hqGe2B; simpa [BitVec.ult] using hqGe2B
        rw [hqa1Eq, UInt32.toNat_toBitVec] at h1; omega
      step_node_load qnr, hmQnr
      have hnvNat : (qnr.a1 - (1 : Val i32)).toNat = wqnr.a1.toNat - 1 := by
        change (qnr.a1 - 1#32).toNat = _; rw [hqa1Eq]
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
          rw [UInt32.toNat_toBitVec]; show 1 ≤ wqnr.a1.toNat; omega)),
          UInt32.toNat_toBitVec]; rfl
      c0_refine wp_jnz_split' (fun hnaNvB => ?_) (fun _ => ?_)
      · -- `na == nv`
        have hnaEqNv : s.args.size = wqnr.a1.toNat - 1 := by
          have h1 := congrArg BitVec.toNat (of_decide_eq_true hnaNvB)
          rw [hnaBv, UInt32.toNat_toBitVec, ← hargSz, hnvNat] at h1; exact h1
        have hpos5 := bv64_add_const_toNat (x := pos) (c := 5) (by omega)
        c0_refine wpCallSubst rfl (by dsimp [Arg.val]; rw [hconclBv, UInt32.toNat_toBitVec]) hpos5
          hqLt hconclLt hwqnr hqForall.1 (Or.inl hqForall.2) hqGe2 (by omega)
          (step_args_eq_map_u32 hnaEqNv fun j hj => by
            rw [hargAt j hj]; congr 1; congr 1; dsimp [stepWordOff]; omega)
          fun r m' hr01 hm' hrOk => ?_
        c0_done hQ r m' hr01 hm' fun h1 =>
          Or.inr (Or.inr (Or.inr (Or.inl ⟨hinstOpc, Or.inl ⟨UInt32.ofBitVec qW, wqnr, s.args.toList,
            hpremsEq, hwqnr, hqForall.1, hqForall.2, hqGe2, Or.inl rfl, hrOk h1⟩⟩)))
      · -- `if (na == qnr->a1 && cpc_rd_u32(step_base, pos + 5ULL) == q_tid)`
        step_node_load qnr, hmQnr; c0_guard_t hnaA1B, (hret0)
        have hnaEqA1 : s.args.size = wqnr.a1.toNat := by
          have h1 := congrArg BitVec.toNat (of_decide_eq_true hnaA1B)
          rw [hnaBv, hqa1Eq, UInt32.toNat_toBitVec, UInt32.toNat_toBitVec, ← hargSz] at h1; exact h1
        have hpos5 := bv64_add_const_toNat (x := pos) (c := 5) (by omega)
        c0_refine wpRdStepWord (w := pos.toNat + 5) (by omega) hpos5 ?_; c0_guard_t harg0QB, (hret0)
        have harg0EqQ : s.args[0]'(by omega) = UInt32.ofBitVec qW := by
          have h1 := of_decide_eq_true harg0QB; have ha0 := hargAt 0 (by omega)
          rw [show stepOff / 4 + pos.toNat + 4 + s.header.nPrem.toNat + 0 =
              stepWordOff + (pos.toNat + 5) by dsimp [stepWordOff]; omega] at ha0
          rw [ha0]; apply UInt32.toNat_inj.mp; have h2 := congrArg BitVec.toNat h1
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _)] at h2
          rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (u32AtBytes_lt _ _), UInt32.toNat_ofBitVec]
          exact h2
        have hpos6 := bv64_add_const_toNat (x := pos) (c := 6) (by omega)
        let targs := (List.range (wqnr.a1.toNat - 1)).map fun k =>
          UInt32.ofNat (u32AtBytes cert (stepWordOff + (pos.toNat + 6) + k))
        have hargsCons : s.args.toList = UInt32.ofBitVec qW :: targs := by
          rw [← harg0EqQ]
          exact step_args_eq_cons_map_u32 (baseWord := stepWordOff + (pos.toNat + 5))
            (by omega) (fun j hj => by
              rw [hargAt j hj]; congr 1; congr 1; dsimp [stepWordOff]; omega)
        c0_refine wpCallSubst rfl (by dsimp [Arg.val]; rw [hconclBv, UInt32.toNat_toBitVec]) hpos6
          hqLt hconclLt hwqnr hqForall.1 (Or.inl hqForall.2) hqGe2 (by omega) rfl
          fun r m' hr01 hm' hrOk => ?_
        c0_done hQ r m' hr01 hm' fun h1 =>
          Or.inr (Or.inr (Or.inr (Or.inl ⟨hinstOpc, Or.inl ⟨UInt32.ofBitVec qW, wqnr, targs,
            hpremsEq, hwqnr, hqForall.1, hqForall.2, hqGe2, Or.inr hargsCons, hrOk h1⟩⟩)))
    · -- `np != 1u`: checks `np == 0u` and `na >= 2u`
      step_quant_clause_head hBin, hUnwrap, hctx, hmBuf, hret0, wpRdStepWord, s, sh, pos, premTerms,
        hconclLt, hconclBv, hnpBv, hnaBv, hargSz, hresPrems, hnp0, hpremsNil, hnaGe2, l01W, l0, l1,
        hbinOr, hhi1, hl1Lt, qTid, hqUnw, hqNe, hqLt, hqArg0B
      have hinstW : (BitVec.setWidth 32 (l01W >>> (32 : Val i64))).toNat = l1.toNat := (congrArg
        BitVec.toNat hhi1).trans (UInt32.toNat_toBitVec l1)
      step_quant_clause_subst in0, cert, s, pos, stepOff, stepWordOff, (rfl : stepWordOff = stepOff
        / 4), hAddr, hctx, hmBuf, hret0, wpCallSubst, hnaBv, hargSz, hargAt, hqArg0B, qTid, hqLt,
        (UInt32.toNat_toBitVec qTid), hinstW, hl1Lt, NodeOp.forallOp, wqnr, targs, hwqnr, hqForall,
        hargsCons, r, m', hr01, hm', hrOk
      · exact Or.inl hqForall.2
      c0_done hQ r m' hr01 hm' fun h1 =>
        Or.inr (Or.inr (Or.inr (Or.inl ⟨hinstOpc, Or.inr ⟨hpremsNil, l0, l1, qTid, wqnr, targs,
          hbinOr, hqUnw, hqNe, hwqnr, hqForall.1, hqForall.2, (by omega), hargsCons, hrOk h1⟩⟩)))
  c0_refine wp_join0_same (s.header.opc = StepOp.skolemize.toUInt16 ∨ s.header.opc =
    StepOp.skolemIntro.toUInt16) (fun _ hskOpc => ?_)
    (fun _ hJsk => by
      c0_jnz_or hJsk, hB, (Or.inl ((hopcIff _).mp (of_decide_eq_true hB))); c0_refine wp_jnz_split'
        (fun hB => by c0_done hJsk (Or.inr ((hopcIff _).mp (of_decide_eq_true hB))))
        (fun _ => by c0_done hret0))
  (try dsimp only [Blocks.get])
  step_quant_clause_head hBin, hUnwrap, hctx, hmBuf, hret0, wpRdStepWord, s, sh, pos, premTerms,
    hconclLt, hconclBv, hnpBv, hnaBv, hargSz, hresPrems, hnp0, hpremsNil, hnaGe2, l01W, l0, qTid,
    hbinOr, hhi1, hqLt, instTid, hinstUnw, hinstNe, hinstLt, hqArg0B
  have hqWNat : (BitVec.setWidth 32 (l01W >>> (32 : Val i64))).toNat = qTid.toNat := (congrArg
    BitVec.toNat hhi1).trans (UInt32.toNat_toBitVec qTid)
  step_quant_clause_subst in0, cert, s, pos, stepOff, stepWordOff, (rfl : stepWordOff = stepOff /
    4), hAddr, hctx, hmBuf, hret0, wpCallSubst, hnaBv, hargSz, hargAt, hqArg0B, qTid, hqLt, hqWNat,
    (UInt32.toNat_toBitVec instTid), hinstLt, NodeOp.existsOp, wqnr, targs, hwqnr, hqExists,
    hargsCons, r, m', hr01, hm', hrOk
  · exact Or.inr hqExists.2
  c0_done hQ r m' hr01 hm' fun h1 =>
    Or.inr (Or.inr (Or.inr (Or.inr ⟨hskOpc, hpremsNil, l0, qTid, instTid, wqnr, targs, hbinOr,
      hinstUnw, hinstNe, hwqnr, hqExists.1, hqExists.2, (by omega), hargsCons, hrOk h1⟩)))
#assert_std3 cpc_check_dt_quant_wp
/-! ## 4. `cpc_check_subst_iter` WP Proof (`cpcCheckSubstIterSpec` & `SubstContOk`) -/
private theorem bv64_shl1_toNat {s : BitVec 64} (hs : 2 * s.toNat < 2 ^ 64) : (s <<< (1 : Val
    i64)).toNat = 2 * s.toNat := by
  change (s <<< 1#64).toNat = _
  rw [BitVec.shiftLeft_eq', show (1#64 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
private theorem stk_even_addr (base s : BitVec 64) (hs : 8 * s.toNat < 2 ^ 64) : base + ((s <<< (1 :
    Val i64)) * (4 : Val i64)) = base + BitVec.ofNat 64 (4 * (2 * s.toNat)) := by
  have h2 := bv64_shl1_toNat (s := s) (by omega); rw [bv64_mul4_eq_ofNat (by rw [h2]; omega), h2]
private theorem stk_odd_addr (base s : BitVec 64) (hs : 8 * s.toNat + 4 < 2 ^ 64) : base + (((s <<<
    (1 : Val i64)) + (1 : Val i64)) * (4 : Val i64)) = base + BitVec.ofNat 64 (4 * (2 * s.toNat +
    1)) := by
  have h2 := bv64_shl1_toNat (s := s) (by omega)
  have h21 : ((s <<< (1 : Val i64)) + (1 : Val i64)).toNat = 2 * s.toNat + 1 := by
    rw [bv64_add1_val_toNat (by rw [h2]; omega), h2]
  rw [bv64_mul4_eq_ofNat (by rw [h21]; omega), h21]
private theorem wp_call_spack_ctx {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {wfMode : WfMode} {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8} {p : Prob} {rom : List
    UInt8} {c : Cert} {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)} {allNodes :
    Array ValidNodeInfo} {R : Mem 64 → Prop} (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec) {nid
    : Nat} {aIn0 aCert : Arg Val i64} {aNid : Arg Val i32} {k : Tup Val [i64] → Expr Val Cont rs}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes) (hm : (bytes
    in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m) (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val =
    certPtr) (hnid : nid < p.nodes.size + c.nodesX.size) (haNid : aNid.val.toNat = nid) (hk : wp Γ Q
    X (k (rawNodeSpack in0 cert nid, ())) m) : wp Γ Q X (.call (as := [i64, i64, i32]) (bs := [i64])
    "cpc_node_spack" (aIn0, aCert, aNid, ()) k) m := by
  rcases rawDagCtx_inv hctx with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    haNodesSz, _, hnodePack⟩; have hsb := (hnodePack nid (by rw [haNodesSz]; exact hnid)).1
  have hmBufs : (cpcBufs true in0Ptr in0 certPtr cert ⋆ R) m := by
    unfold cpcBufs; simpa [sep_assoc] using hm
  apply wp_call_of_spec; dsimp only [vals]; rw [haIn0, haCert]; apply hSpack
  refine ⟨true, in0, cert, R, hctx.1, ?_, ?_, hmBufs, ?_⟩
  · rw [haNid]; exact (rawDagCtx_node_lookup hctx hnid).1
  · rwa [haNid]
  · rwa [haNid]
private theorem wp_call_rd_targ_at {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {certPtr stepBase : BitVec 64} {cert : List UInt8} {stepWordOff targsIdxN nv i : Nat} {targs :
    List UInt32} {R : Mem 64 → Prop} {aBase aWord : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont
    rs} (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) (hbase : aBase.val = stepBase) (hstep4 : stepBase
    = certPtr + BitVec.ofNat 64 (4 * stepWordOff)) (hfit : certPtr.toNat + cert.length < 2 ^ 64)
    (hbnd : 4 * (stepWordOff + targsIdxN + nv) ≤ cert.length) (htargs : targs = ((List.range nv).map
    fun j => UInt32.ofNat (u32AtBytes cert (stepWordOff + targsIdxN + j))))
    (hi : i < nv) (hword : aWord.val.toNat = targsIdxN + i)
    (hm : (bytes certPtr cert ⋆ R) m)
    (hk : wp Γ Q X (k ((targs.getD i 0).toBitVec, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32" (aBase, aWord, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; apply hRd32
  refine ⟨certPtr, cert, stepWordOff, R, hbase.trans hstep4, hfit, (by rw [hword]; omega), hm, ?_⟩
  have hgd : (targs.getD i 0).toBitVec = BitVec.ofNat 32 (u32AtBytes cert (stepWordOff + (targsIdxN
      + i))) := by
    subst htargs; have hiL : i < ((List.range nv).map fun j =>
        UInt32.ofNat (u32AtBytes cert (stepWordOff + targsIdxN + j))).length := by simp [hi]
    rw [list_getD_eq_getElem _ 0 hiL, List.getElem_map, List.getElem_range]
    apply BitVec.eq_of_toNat_eq
    rw [UInt32.toNat_toBitVec, UInt32.toNat_ofNat', BitVec.toNat_ofNat, Nat.add_assoc]
  rwa [hword, ← hgd]
private theorem rawNodeSpack_inj_of_sortInj {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8} {p
    : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort} {allSyms : Array (SymKind ×
    FunSig)} {allNodes : Array ValidNodeInfo} (hctx : RawDagCtx .fullDtQuant in0Ptr certPtr in0 cert
    p rom c allSorts allSyms allNodes) (hsortInj : ∀ i j (hi : i < allSorts.size) (hj : j <
    allSorts.size), rawSortPack in0 cert p.sorts.size i = rawSortPack in0 cert p.sorts.size j →
    ((rawSortPack in0 cert p.sorts.size i >>> 32) = 4#64 → i = j) →
    allSorts[i]'hi = allSorts[j]'hj) {w u : Nat} (hw : w < p.nodes.size + c.nodesX.size) (hu : u <
    p.nodes.size + c.nodesX.size) (hsp : rawNodeSpack in0 cert w = rawNodeSpack in0 cert u)
    (harr : (rawNodeSpack in0 cert w >>> 32) = 4#64 →
      (rawNodeRec in0 cert w).sort_id.toNat = (rawNodeRec in0 cert u).sort_id.toNat) : (⟨p,
    c⟩ : DagView).nodeSortExt w = (⟨p, c⟩ : DagView).nodeSortExt u := by
  rcases rawDagCtx_inv hctx with ⟨_, _, hpHdr, hcHdr, hsP, _, _, _, _, _, hsC, _, _, _, _, _,
    haSortsEq, _, haSortsSz, _, haNodesSz, _, hnodePack⟩
  have hsbEq : rawSortBound true in0 cert = allSorts.size := by
    unfold rawSortBound; simp only [↓reduceIte, ← hpHdr, ← hcHdr, ← hsP, ← hsC]; rw [haSortsSz]; rfl
  have hnsAt : ∀ nid (hn : nid < p.nodes.size + c.nodesX.size), ∃ hsid : (rawNodeRec in0 cert
    nid).sort_id.toNat < allSorts.size, (⟨p, c⟩ : DagView).nodeSortExt nid =
          allSorts[(rawNodeRec in0 cert nid).sort_id.toNat]'hsid := fun nid hn => by
    rcases rawDagCtx_node_lookup hctx hn with ⟨_, hnidD, nr, hnr⟩
    have hnb := nodeRec_bounds_of_rawDagCtx hctx hnidD hnr; dsimp only at hnb
    have hsidEq : (rawNodeRec in0 cert nid).sort_id.toNat = nr.sortId.toNat := by
      rw [hnb.2.2.2.2.2.2.1, UInt32.toNat_toBitVec]
    have hsidLt : (rawNodeRec in0 cert nid).sort_id.toNat < allSorts.size := by
      rw [← hsbEq]; exact (hnodePack nid (by rw [haNodesSz]; exact hnidD)).1
    refine ⟨hsidLt, ?_⟩
    unfold DagView.nodeSortExt DagView.sortOfExt; rw [hnr, ← haSortsEq]; dsimp only
    rw [← hsidEq, Array.getElem?_eq_getElem hsidLt]; rfl
  rcases hnsAt w hw with ⟨hsw, hnsw⟩; rcases hnsAt u hu with ⟨hsu, hnsu⟩
  rw [hnsw, hnsu]; apply hsortInj _ _ hsw hsu
  · unfold rawNodeSpack at hsp; dsimp only at hsp; rwa [← hpHdr, ← hsP] at hsp
  · intro h4; apply harr; unfold rawNodeSpack; dsimp only; rwa [← hpHdr, ← hsP]
private theorem splitInitLast?_mem_init {α : Type} :
    ∀ (xs init : List α) (last : α),
      splitInitLast? xs = some (init, last) →
      ∀ k, k + 1 < xs.length → ∀ a, xs[k]? = some a → a ∈ init
  | [], _, _, h, _, _, _, _ => by cases h
  | [_], _, _, _, _, hk, _, _ => absurd hk (by simp)
  | x :: y :: zs, init, last, h, k, hk, a, hget => by
    unfold splitInitLast? at h; cases hs : splitInitLast? (y :: zs) with
    | none => simp [hs] at h
    | some pr =>
      rcases pr with ⟨init', last'⟩
      simp only [hs, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget; exact List.mem_cons_self ..
      | succ k' =>
        exact List.mem_cons_of_mem _ (splitInitLast?_mem_init (y :: zs) init' last' hs k'
          (by simp at hk ⊢; omega) a (by simpa using hget))
private theorem allVarSymNodesB_mem {acc : Array ValidNodeInfo} :
    ∀ {vs : List Nat} {c : Nat}, allVarSymNodesB acc vs = true → c ∈ vs → ∃ hc : c < acc.size,
      acc[c].varSymId?.isSome = true
  | [], _, _, hmem => by cases hmem
  | v :: vs, c, h, hmem => by
    unfold allVarSymNodesB at h; split at h
    · rename_i hvLt; simp only [Bool.and_eq_true] at h
      rcases List.mem_cons.mp hmem with rfl | htail
      · exact ⟨hvLt, h.1⟩
      · exact allVarSymNodesB_mem h.2 htail
    · cases h
private theorem extractPoolChildren?_get (pool : Array UInt32) (bound : Nat) :
    ∀ (cnt off : Nat) {cs : List Nat}, extractPoolChildren? pool bound off cnt = some cs → cs.length
      = cnt ∧ ∀ j (_hj : j < cnt), ∃ hlt : off + j < pool.size, cs[j]? = some (pool[off +
      j]'hlt).toNat
  | 0, _, cs, h => by
    simp only [extractPoolChildren?, Option.some.injEq] at h; subst h
    exact ⟨rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | k + 1, off, cs, h => by
    unfold extractPoolChildren? at h; by_cases hOff : off < pool.size
    · simp only [hOff, ↓reduceDIte] at h; by_cases hBnd : pool[off].toNat < bound
      · simp only [hBnd, ↓reduceIte] at h
        cases hrec : extractPoolChildren? pool bound (off + 1) k with
        | none => simp [hrec] at h
        | some rest =>
          simp only [hrec, Option.some.injEq] at h; subst h
          rcases extractPoolChildren?_get pool bound k (off + 1) hrec with ⟨hlen, hitems⟩
          refine ⟨(by simp [hlen]), fun j hj => ?_⟩; cases j with
          | zero => exact ⟨(by simpa using hOff), (by simp)⟩
          | succ j' =>
            rcases hitems j' (Nat.lt_of_succ_lt_succ hj) with ⟨hltJ, hgetJ⟩
            have hltJ' : off + (j' + 1) < pool.size := by omega
            have hEq : (pool[off + 1 + j']'hltJ) = (pool[off + (j' + 1)]'hltJ') := by congr 1; omega
            exact ⟨hltJ', (by rw [List.getElem?_cons_succ, hgetJ, hEq])⟩
      · simp [hBnd] at h
    · simp [hOff] at h
private theorem resolveSymTableMode?_symKind (pool : Array UInt32) (sorts : Array SmtSort) :
    ∀ (rs : List SymRec) (acc out : Array (SymKind × FunSig)), resolveSymTableMode? .fullDtQuant
      pool sorts rs acc = some out → ArrayPrefix acc out ∧ out.size = acc.size + rs.length ∧ ∀ k (hk
      : k < rs.length), ∃ hlt : acc.size + k < out.size, (out[acc.size + k]'hlt).1 = (rs[k]'hk).kind
  | [], acc, out, h => by
    simp only [resolveSymTableMode?, Option.some.injEq] at h; subst h
    exact ⟨⟨Nat.le_refl _, fun i hi => Array.getElem?_eq_getElem hi⟩, (by simp),
      fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | r :: rs, acc, out, h => by
    unfold resolveSymTableMode? at h
    cases hr : resolveSymRecMode? .fullDtQuant pool sorts acc r with
    | none => simp [hr] at h
    | some v =>
      simp only [hr] at h; have hvKind : v.1 = r.kind := by
        unfold resolveSymRecMode? at hr
        repeat (split at hr <;> try contradiction)
        exact (congrArg Prod.fst (Option.some.inj hr)).symm
      rcases resolveSymTableMode?_symKind pool sorts rs (acc.push v) out h with ⟨hp1, hsz1, hitems⟩
      have hp0 : ArrayPrefix acc (acc.push v) :=
        ⟨(by rw [Array.size_push]; omega), fun i hi => by
          rw [Array.getElem?_eq_getElem (by rw [Array.size_push]; omega), Array.getElem_push_lt hi]⟩
      refine ⟨arrayPrefix_trans hp0 hp1, (by rw [hsz1, Array.size_push, List.length_cons]; omega),
        fun k hk => ?_⟩
      cases k with
      | zero =>
        have hlt : acc.size + 0 < out.size := by rw [hsz1, Array.size_push]; omega
        have h1 := hp1.2 acc.size (by rw [Array.size_push]; omega)
        rw [Array.getElem_push_eq, Array.getElem?_eq_getElem (by omega)] at h1
        exact ⟨hlt, (by simp only [Nat.add_zero]; rw [Option.some.inj h1]; exact hvKind)⟩
      | succ k' =>
        rcases hitems k' (Nat.lt_of_succ_lt_succ hk) with ⟨hlt', hkind'⟩
        have hlt2 : acc.size + (k' + 1) < out.size := by rw [Array.size_push] at hlt'; omega
        have hEq : out[(acc.push v).size + k']'hlt' = out[acc.size + (k' + 1)]'hlt2 := by
          congr 1; rw [Array.size_push]; omega
        dsimp only [List.getElem_cons_succ]; exact ⟨hlt2, (by rw [← hEq]; exact hkind')⟩
private theorem validateNodeTableMode?_items (pool : Array UInt32) (lits : Array UInt64)
    (sorts : Array SmtSort) (syms : Array (SymKind × FunSig)) (symRecs : Array SymRec) :
    ∀ (rs : List NodeRec) (acc out : Array ValidNodeInfo), validateNodeTableMode? .fullDtQuant pool
      lits sorts syms symRecs rs acc = some out → ArrayPrefix acc out ∧ out.size = acc.size +
      rs.length ∧ ∀ k (hk : k < rs.length), ∃ pref info, pref.size = acc.size + k ∧ ArrayPrefix pref
      out ∧ out[acc.size + k]? = some info ∧ validateNodeRecMode? .fullDtQuant pool lits sorts syms
      symRecs pref (rs[k]'hk) = some info
  | [], acc, out, h => by
    simp only [validateNodeTableMode?, Option.some.injEq] at h; subst h
    exact ⟨⟨Nat.le_refl _, fun i hi => Array.getElem?_eq_getElem hi⟩, (by simp),
      fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | r :: rs, acc, out, h => by
    unfold validateNodeTableMode? at h
    cases hr : validateNodeRecMode? .fullDtQuant pool lits sorts syms symRecs acc r with
    | none => simp [hr] at h
    | some info =>
      simp only [hr] at h
      rcases validateNodeTableMode?_items pool lits sorts syms symRecs rs (acc.push info) out h with
        ⟨hp1, hsz1, hitems⟩
      have hp0 : ArrayPrefix acc (acc.push info) :=
        ⟨(by rw [Array.size_push]; omega), fun i hi => by
          rw [Array.getElem?_eq_getElem (by rw [Array.size_push]; omega), Array.getElem_push_lt hi]⟩
      have hpfx := arrayPrefix_trans hp0 hp1
      refine ⟨hpfx, (by rw [hsz1, Array.size_push, List.length_cons]; omega), fun k hk => ?_⟩
      cases k with
      | zero =>
        have h1 := hp1.2 acc.size (by rw [Array.size_push]; omega); rw [Array.getElem_push_eq] at h1
        exact ⟨acc, info, (by omega), hpfx, (by simpa using h1), hr⟩
      | succ k' =>
        rcases hitems k' (Nat.lt_of_succ_lt_succ hk) with ⟨pref, info', hpsz, hppfx, hget', hres'⟩
        rw [Array.size_push] at hpsz hget'; exact ⟨pref, info', (by omega), hppfx,
          (by simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hget'), hres'⟩
private theorem varSymId?_isSome_of_validateNodeRecMode? {pool : Array UInt32} {lits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)} {symRecs : Array SymRec} {pref : Array
    ValidNodeInfo} {r : NodeRec} {info : ValidNodeInfo} (hvn : validateNodeRecMode? .fullDtQuant
    pool lits sorts syms symRecs pref r = some info) (hvs : info.varSymId?.isSome = true) : r.ar =
    .symRef ∧ r.op = NodeOp.symRef.toUInt16 ∧ r.a1 = 0 ∧ ∃ hsym : r.a0.toNat < syms.size,
    (syms[r.a0.toNat]'hsym).1 = .varSym := by
  rcases Option.isSome_iff_exists.mp hvs with ⟨vid, hvid⟩; unfold validateNodeRecMode? at hvn
  by_cases hSort : r.sortId.toNat < sorts.size
  · simp only [hSort, ↓reduceDIte, Bind.bind, Option.bind] at hvn
    cases hop : NodeOp.ofUInt16? r.op with
    | none => simp [hop] at hvn
    | some op =>
      have hopEq := toUInt16_of_nodeOpOfUInt16? hop; simp only [hop] at hvn
      have hnotSr : validateNodeRec? pool lits sorts syms pref r = some info → r.ar ≠ .symRef →
        False := fun hv hne => hne ((validateNodeRec?_inv hv).2.2.2.2.2.2 vid hvid).1
      cases har : r.ar with
      | inline0 | inline1 | literal =>
        simp only [har] at hvn
        exact (hnotSr (by rw [← har] at *; exact hvn) (by rw [har]; decide)).elim
      | inline2 =>
        simp only [har] at hvn; by_cases hdtT : op == .dtTester
        · simp only [hdtT, ↓reduceIte] at hvn; repeat (split at hvn <;> try contradiction)
          rw [← Option.some.inj hvn] at hvid; cases hvid
        · simp only [hdtT, Bool.false_eq_true, ↓reduceIte] at hvn
          exact (hnotSr (by rw [← har] at *; exact hvn) (by rw [har]; decide)).elim
      | pooled =>
        simp only [har] at hvn; by_cases hdtU : op == .dtUpdater
        · simp only [hdtU, ↓reduceIte] at hvn; repeat (split at hvn <;> try contradiction)
          rw [← Option.some.inj hvn] at hvid; cases hvid
        · simp only [hdtU, Bool.false_eq_true, ↓reduceIte] at hvn
          exact (hnotSr (by rw [← har] at *; exact hvn) (by rw [har]; decide)).elim
      | symApp =>
        simp only [har] at hvn
        repeat ((try dsimp only at hvn); split at hvn <;> try contradiction)
        rw [← Option.some.inj hvn] at hvid; cases hvid
      | symRef =>
        simp only [har] at hvn; cases hbad : (op != .symRef || r.a1 != 0)
        · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hvn
          have hbad' : ¬ (op != .symRef || r.a1 != 0) = true := by simp [hbad]
          have hopS : op = .symRef := by cases op <;> first | rfl | exact (hbad' rfl).elim
          have ha1 : r.a1 = 0 := Classical.byContradiction fun hne =>
            hbad' (by rw [bne_iff_ne.mpr hne, Bool.or_true])
          by_cases hSym : r.a0.toNat < syms.size
          · simp only [hSym, ↓reduceDIte] at hvn; cases hsk : ((syms[r.a0.toNat]'hSym).1 == .varSym)
            · simp only [hsk, Bool.false_eq_true, ↓reduceIte] at hvn; split at hvn
              · rw [← Option.some.inj hvn] at hvid; cases hvid
              · cases hvn
            · simp only [hsk, ↓reduceIte] at hvn; split at hvn
              · exact ⟨rfl, (by rw [← hopEq, hopS]), ha1, hSym, (symKind_beq_iff _ _).mp hsk⟩
              · cases hvn
          · simp [hSym] at hvn
        · simp [hbad] at hvn
  · simp [hSort] at hvn
private theorem quant_binders_of_rawDagCtx {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8} {p :
    Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort} {allSyms : Array (SymKind ×
    FunSig)} {allNodes : Array ValidNodeInfo} {qTid : Nat} {qnr : NodeRec} (hctx : RawDagCtx
    .fullDtQuant in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes) (hqLt : qTid <
    p.nodes.size + c.nodesX.size) (hqnr : (⟨p, c⟩ : DagView).nodeRec? qTid = some qnr) (hqar :
    qnr.ar = .pooled) (hqop : qnr.op = NodeOp.forallOp.toUInt16 ∨ qnr.op = NodeOp.existsOp.toUInt16)
    (hqge2 : 2 ≤ qnr.a1.toNat) :
    let d : DagView := ⟨p, c⟩
    qnr.a0.toNat + qnr.a1.toNat ≤ (d.poolForNode qTid).size ∧
    (∀ j (_hj : j < qnr.a1.toNat) (h : qnr.a0.toNat + j < (d.poolForNode qTid).size),
      ((d.poolForNode qTid)[qnr.a0.toNat + j]'h).toNat < d.nNodes) ∧
    (∀ k (_hk : k < qnr.a1.toNat - 1) (h : qnr.a0.toNat + k < (d.poolForNode qTid).size),
      dagIsVarSymNodeB d ((d.poolForNode qTid)[qnr.a0.toNat + k]'h).toNat = true) := by
  dsimp only; let d : DagView := ⟨p, c⟩
  have hqnb := nodeRec_bounds_of_rawDagCtx hctx hqLt hqnr; dsimp only at hqnb
  rcases hqnb.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hqar with ⟨hqpoolLe, ⟨hU, _⟩ | ⟨_, _, hqch⟩⟩
  · exfalso; rcases hqop with hF | hE
    · rw [hF] at hU; cases hU
    · rw [hE] at hU; cases hU
  refine ⟨hqpoolLe, fun j hj h => Nat.lt_trans (hqch j hj h) hqLt, ?_⟩
  have hvt := hctx.2.2.2.1; unfold validateDagTablesMode? at hvt
  have hiteNone : ∀ {b : Bool} {α : Type} {x : Option α} {y : α},
      (if !b then none else x) = some y → x = some y := fun {b} _ _ _ h => by
    cases b <;> simp at h ⊢; exact h
  have htables : ∃ pSorts pSyms pNodes, resolveSymTableMode? .fullDtQuant p.pool pSorts
      p.syms.toList #[] = some pSyms ∧ validateNodeTableMode? .fullDtQuant p.pool p.lits pSorts
      pSyms p.syms p.nodes.toList #[] = some pNodes ∧ resolveSymTableMode? .fullDtQuant c.poolX
      allSorts c.symsX.toList pSyms = some allSyms ∧ validateNodeTableMode? .fullDtQuant c.poolX
      c.litsX allSorts allSyms (p.syms ++ c.symsX) c.nodesX.toList pNodes = some allNodes := by
    rcases Option.bind_eq_some_iff.mp (hiteNone hvt) with ⟨⟨pS, pSy, pN⟩, hvp, h1⟩
    rcases Option.bind_eq_some_iff.mp h1 with ⟨aS, _, h2⟩
    rcases Option.bind_eq_some_iff.mp h2 with ⟨aSy, hsyC, h3⟩
    rcases Option.bind_eq_some_iff.mp h3 with ⟨aN, hnC, h4⟩
    rcases Option.some.inj h4 with ⟨rfl, rfl, rfl⟩; unfold validateProbTablesMode? at hvp
    rcases Option.bind_eq_some_iff.mp (hiteNone hvp) with ⟨pS', _, hp1⟩
    rcases Option.bind_eq_some_iff.mp hp1 with ⟨pSy', hsyP, hp2⟩
    rcases Option.bind_eq_some_iff.mp (hiteNone hp2) with ⟨pN', hnP, hp3⟩
    cases hp4 : (allBoolNodeIdsB pN' p.asserts.toList && allBoolNodeIdsB pN' p.lemmas.toList)
    · rw [hp4] at hp3; cases hp3
    · rw [hp4] at hp3; rcases Option.some.inj hp3 with ⟨rfl, rfl, rfl⟩
      exact ⟨pS, pSy, pN, hsyP, hnP, hsyC, hnC⟩
  rcases htables with ⟨pSorts, pSyms, pNodes, hsyP, hnP, hsyC, hnC⟩
  rcases resolveSymTableMode?_symKind p.pool pSorts p.syms.toList #[] pSyms hsyP with
    ⟨_, hpSymsSz, hpSymKind⟩
  rcases resolveSymTableMode?_symKind c.poolX allSorts c.symsX.toList pSyms allSyms hsyC with
    ⟨hpfxSy, haSymsSz, hcSymKind⟩
  rcases validateNodeTableMode?_items p.pool p.lits pSorts pSyms p.syms p.nodes.toList #[] pNodes
    hnP with ⟨_, hpNodesSz, hpNodesIt⟩
  rcases validateNodeTableMode?_items c.poolX c.litsX allSorts allSyms (p.syms ++ c.symsX)
    c.nodesX.toList pNodes allNodes hnC with ⟨hpfxN, haNodesSz, hcNodesIt⟩
  simp only [Array.size_empty, Nat.zero_add, Array.length_toList]
    at hpSymsSz haSymsSz hpNodesSz haNodesSz
  have hsymKindOf : ∀ sid (hs : sid < allSyms.size),
      ∃ yr, d.symRec? sid = some yr ∧ (allSyms[sid]'hs).1 = yr.kind := fun sid hs => by
    unfold DagView.symRec?; dsimp only [d]; by_cases hlt : sid < p.syms.size
    · rcases hpSymKind sid (by simpa using hlt) with ⟨hltP, hkP⟩
      simp only [Array.size_empty, Nat.zero_add, Array.getElem_toList] at hltP hkP
      have h1 := hpfxSy.2 sid hltP; rw [Array.getElem?_eq_getElem hs] at h1
      exact ⟨p.syms[sid], (by simp [hlt]), (by rw [Option.some.inj h1]; exact hkP)⟩
    · have hltX : sid - p.syms.size < c.symsX.size := by omega
      rcases hcSymKind (sid - p.syms.size) (by simpa using hltX) with ⟨hltC, hkC⟩
      have hEq : allSyms[pSyms.size + (sid - p.syms.size)]'hltC = allSyms[sid]'hs := by
        congr 1; omega
      exact ⟨c.symsX[sid - p.syms.size], (by simp [hlt, hltX]),
        (by rw [← hEq, hkC, Array.getElem_toList])⟩
  have hnodeItem : ∀ nid (hn : nid < allNodes.size), ∃ (nr : NodeRec) (lits : Array UInt64) (sorts :
    Array SmtSort) (syms : Array (SymKind × FunSig)) (symRecs : Array SymRec) (pref : Array
    ValidNodeInfo), d.nodeRec? nid = some nr ∧ ArrayPrefix syms allSyms ∧ ArrayPrefix pref allNodes
    ∧ validateNodeRecMode? .fullDtQuant (d.poolForNode nid) lits sorts syms symRecs pref nr =
          some (allNodes[nid]'hn) := fun nid hn => by
    by_cases hlt : nid < p.nodes.size
    · rcases hpNodesIt nid (by simpa using hlt) with ⟨pref, info, _, hpfxP, hgetP, hvn⟩
      simp only [Array.size_empty, Nat.zero_add, Array.getElem_toList] at hgetP hvn
      have h1 := hpfxN.2 nid (by omega)
      have hinfoP : pNodes[nid]'(by omega) = info := Option.some.inj ((Array.getElem?_eq_getElem
        (by omega)).symm.trans hgetP); rw [Array.getElem?_eq_getElem hn, hinfoP] at h1
      exact ⟨p.nodes[nid], p.lits, pSorts, pSyms, p.syms, pref,
        (by simp [d, DagView.nodeRec?, hlt]), hpfxSy, arrayPrefix_trans hpfxP hpfxN,
        (by simp only [d, DagView.poolForNode, hlt, ↓reduceIte]; rwa [Option.some.inj h1])⟩
    · have hltX : nid - p.nodes.size < c.nodesX.size := by omega
      rcases hcNodesIt (nid - p.nodes.size) (by simpa using hltX) with
        ⟨pref, info, _, hpfxC, hgetC, hvn⟩
      rw [hpNodesSz, show p.nodes.size + (nid - p.nodes.size) = nid by omega,
        Array.getElem?_eq_getElem hn] at hgetC; rw [Array.getElem_toList] at hvn
      exact ⟨c.nodesX[nid - p.nodes.size], c.litsX, allSorts, allSyms, p.syms ++ c.symsX, pref,
        (by simp [d, DagView.nodeRec?, hlt, hltX]), ⟨Nat.le_refl _, fun i hi =>
        Array.getElem?_eq_getElem hi⟩, hpfxC,
        (by simp only [d, DagView.poolForNode, hlt, ↓reduceIte]; rwa [Option.some.inj hgetC])⟩
  have hvarNodeOf : ∀ nid (hn : nid < allNodes.size), (allNodes[nid]'hn).varSymId?.isSome = true →
    dagIsVarSymNodeB d nid = true :=
    fun nid hn hvs => by
      rcases hnodeItem nid hn with ⟨nr, _, _, syms, _, _, hnr, hpfxS, _, hvn⟩
      rcases varSymId?_isSome_of_validateNodeRecMode? hvn hvs with ⟨harR, hopR, ha1R, hsymLt, hskR⟩
      have hsymAll := Nat.lt_of_lt_of_le hsymLt hpfxS.1
      have h2 := hpfxS.2 nr.a0.toNat hsymLt; rw [Array.getElem?_eq_getElem hsymAll] at h2
      rcases hsymKindOf nr.a0.toNat hsymAll with ⟨yr, hyr, hyrK⟩
      rw [Option.some.inj h2, hskR] at hyrK; dsimp only [d] at hnr hyr
      unfold dagIsVarSymNodeB; dsimp only [d]
      rw [hnr]; simp only [harR, hopR, ha1R, hyr, ← hyrK]; rfl
  rcases hnodeItem qTid (by omega) with ⟨qnr', lits, sorts, syms, _, pref, hqnr', _, hpfxPref, hvnQ⟩
  have hqEq : qnr' = qnr := Option.some.inj (hqnr'.symm.trans hqnr)
  rw [hqEq] at hvnQ; clear qnr' hqnr' hqEq; unfold validateNodeRecMode? at hvnQ
  by_cases hsQ : qnr.sortId.toNat < sorts.size
  · simp only [hsQ, ↓reduceDIte, Bind.bind, Option.bind] at hvnQ
    have hopQF : NodeOp.ofUInt16? qnr.op = some .forallOp ∨ NodeOp.ofUInt16? qnr.op = some .existsOp
        := by
      rcases hqop with hF | hE
      · left; rw [hF]; rfl
      · right; rw [hE]; rfl
    rcases hopQF with hopQ | hopQ <;> (
       simp only [hopQ, hqar] at hvnQ
       change validateNodeRec? (d.poolForNode qTid) lits sorts syms pref qnr = some _ at hvnQ
       unfold validateNodeRec? at hvnQ
       simp only [hsQ, ↓reduceDIte, Bind.bind, Option.bind, hopQ, hqar] at hvnQ
       have hgtF : decide (qnr.a0.toNat + qnr.a1.toNat > (d.poolForNode qTid).size) = false :=
         decide_eq_false (by dsimp only [d]; omega)
       simp only [isNonOpNodeTag, isBinderNodeOp, ↓reduceIte, hqge2, decide_true, Bool.not_true,
         hgtF, Bool.or_false, Bool.false_eq_true] at hvnQ
       cases hex : extractPoolChildren? (d.poolForNode qTid) pref.size qnr.a0.toNat qnr.a1.toNat
         with
       | none => simp [hex] at hvnQ
       | some cs =>
         simp only [hex] at hvnQ
         by_cases hchk : checkOpTypingB pref (if hopQ = hopQ then (match NodeOp.ofUInt16? qnr.op
           with | some op => op | none => .forallOp) else .forallOp) cs
           (sorts[qnr.sortId.toNat]'hsQ) = true
         · simp only [hopQ, ↓reduceIte] at hchk
           rcases extractPoolChildren?_get (d.poolForNode qTid) pref.size qnr.a1.toNat qnr.a0.toNat
             hex with ⟨hcsLen, hcsGet⟩
           unfold checkOpTypingB at hchk; rw [ite_eq_right (by omega : ¬ cs.length < 2)] at hchk
           cases hsp : splitInitLast? cs with
           | none => simp [hsp] at hchk
           | some vb =>
             rcases vb with ⟨varNodes, bodyNode⟩; simp only [hsp, Bool.and_eq_true] at hchk
             intro k hk hltK; rcases hcsGet k (by omega) with ⟨_, hgetK⟩
             have hmemV := splitInitLast?_mem_init cs varNodes bodyNode hsp k (by omega) _ hgetK
             rcases allVarSymNodesB_mem hchk.1.1.2 hmemV with ⟨hprefLt, hvsP⟩
             have hallLt : ((d.poolForNode qTid)[qnr.a0.toNat + k]'hltK).toNat < allNodes.size :=
               Nat.lt_of_lt_of_le hprefLt hpfxPref.1
             have hpEq := hpfxPref.2 _ hprefLt; rw [Array.getElem?_eq_getElem hallLt] at hpEq
             rw [← Option.some.inj hpEq] at hvsP; exact hvarNodeOf _ hallLt hvsP
         · simp only [hopQ, ↓reduceIte] at hchk; simp [hchk] at hvnQ)
  · simp [hsQ] at hvnQ
private theorem nodup_map_range {n : Nat} {f : Nat → Nat} (hinj : ∀ i j, i < j → j < n → f i ≠ f j)
    : ((List.range n).map f).Nodup := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨ih (fun i j hij hjm => hinj i j hij (Nat.lt_succ_of_lt hjm)), (by simp),
      fun a ha b hb hEq => ?_⟩
    rw [List.mem_singleton] at hb; subst hb; rcases List.mem_map.mp ha with ⟨i, hi, rfl⟩
    exact hinj i m (List.mem_range.mp hi) (Nat.lt_succ_self m) hEq
private theorem substLookup?_eq_none {bvars : List (Nat × Nat)} {symId : Nat} (h : ∀ pr ∈ bvars,
    pr.1 ≠ symId) : substLookup? bvars symId = none := by
  unfold substLookup?; rw [List.find?_eq_none.mpr fun pr hpr => by simp [beq_iff_eq, h pr hpr]]; rfl
private theorem substLookup?_eq_some_of_nodup :
    ∀ {bvars : List (Nat × Nat)} {symId w : Nat}, (bvars.map Prod.fst).Nodup → (symId, w) ∈ bvars →
      substLookup? bvars symId = some w
  | [], _, _, _, hmem => by cases hmem
  | (s, v) :: rest, symId, w, hnd, hmem => by
    rcases List.nodup_cons.mp hnd with ⟨hnotMem, hndRest⟩
    unfold substLookup?; dsimp only [List.find?]; by_cases hs : (s == symId) = true
    · simp only [hs, Option.map]; have hsEq := beq_iff_eq.mp hs; subst hsEq
      rcases List.mem_cons.mp hmem with hEq | htail
      · exact congrArg (some ∘ Prod.snd) hEq.symm
      · exact absurd (List.mem_map_of_mem (f := Prod.fst) htail) hnotMem
    · simp only [Bool.eq_false_iff.mpr hs]; rcases List.mem_cons.mp hmem with hEq | htail
      · cases hEq; simp at hs
      · exact substLookup?_eq_some_of_nodup hndRest htail
private def SubstContOk (d : DagView) (bvars : List (Nat × Nat)) (bodyTid instTid : Nat) (stk : List
    (BitVec 32)) (sp : Nat) : Prop :=
  (∀ j < sp, (stk.getD (2 * j) 0#32).toNat < d.nNodes ∧ (stk.getD (2 * j + 1) 0#32).toNat <
    d.nNodes) ∧ ((∀ j < sp, DagSubstRel d bvars (stk.getD (2 * j) 0#32).toNat (stk.getD (2 * j + 1)
    0#32).toNat) → DagSubstRel d bvars bodyTid instTid)
private theorem substContOk_init {d : DagView} {bvars : List (Nat × Nat)} {bodyW instW : BitVec 32}
    {stk0 : List (BitVec 32)} (hlen : 2 ≤ stk0.length) (hbody : bodyW.toNat < d.nNodes) (hinst :
    instW.toNat < d.nNodes) : SubstContOk d bvars bodyW.toNat instW.toNat ((stk0.set 0 bodyW).set 1
    instW) 1 := by
  have h0 : ((stk0.set 0 bodyW).set 1 instW).getD 0 0#32 = bodyW := by
    rw [list_getD_set_ne _ _ _ (by omega), list_getD_set_self _ _ _ (by omega)]
  have h1 : ((stk0.set 0 bodyW).set 1 instW).getD 1 0#32 = instW := list_getD_set_self _ _ _
    (by simp; omega); refine ⟨fun j hj => ?_, fun hall => ?_⟩
  · have hj0 : j = 0 := (by omega); subst hj0; rw [h0, h1]; exact ⟨hbody, hinst⟩
  · have hr := hall 0 (by decide); rwa [h0, h1] at hr
private theorem substContOk_replace_top {d : DagView} {bvars : List (Nat × Nat)} {bodyTid instTid sp
    sp' : Nat} {stk stk' : List (BitVec 32)} (hcont : SubstContOk d bvars bodyTid instTid stk (sp +
    1)) (hle : sp ≤ sp') (hpres : ∀ j < sp, stk'.getD (2 * j) 0#32 = stk.getD (2 * j) 0#32 ∧
    stk'.getD (2 * j + 1) 0#32 = stk.getD (2 * j + 1) 0#32) (hnewB : ∀ j, sp ≤ j → j < sp' →
    (stk'.getD (2 * j) 0#32).toNat < d.nNodes ∧ (stk'.getD (2 * j + 1) 0#32).toNat < d.nNodes) (htop
    : (∀ j, sp ≤ j → j < sp' → DagSubstRel d bvars (stk'.getD (2 * j) 0#32).toNat (stk'.getD (2 * j
    + 1) 0#32).toNat) → DagSubstRel d bvars (stk.getD (2 * sp) 0#32).toNat (stk.getD (2 * sp + 1)
    0#32).toNat) : SubstContOk d bvars bodyTid instTid stk' sp' :=
  ⟨fun j hj => if hlt : j < sp then by
      rcases hpres j hlt with ⟨e0, e1⟩; rw [e0, e1]; exact hcont.1 j (Nat.lt_succ_of_lt hlt)
    else hnewB j (Nat.le_of_not_lt hlt) hj,
   fun hall => hcont.2 fun j hj => if hlt : j < sp then by
      rcases hpres j hlt with ⟨e0, e1⟩
      have hr := hall j (Nat.lt_of_lt_of_le hlt hle); rwa [e0, e1] at hr
    else (show j = sp by omega) ▸ htop fun i _ hhi => hall i hhi⟩
private theorem substContOk_pop {d : DagView} {bvars : List (Nat × Nat)} {bodyTid instTid sp : Nat}
    {stk : List (BitVec 32)} (hcont : SubstContOk d bvars bodyTid instTid stk (sp + 1)) (htop :
    DagSubstRel d bvars (stk.getD (2 * sp) 0#32).toNat (stk.getD (2 * sp + 1) 0#32).toNat) :
    SubstContOk d bvars bodyTid instTid stk sp :=
  substContOk_replace_top hcont (Nat.le_refl _) (fun _ _ => ⟨rfl, rfl⟩) (fun _ h1 h2 => absurd h2
    (Nat.not_lt_of_ge h1)) (fun _ => htop)
private theorem substContOk_push1 {d : DagView} {bvars : List (Nat × Nat)} {bodyTid instTid sp sp' :
    Nat} {stk : List (BitVec 32)} {cu cw : BitVec 32} {cuU cwU : UInt32} (hcont : SubstContOk d
    bvars bodyTid instTid stk (sp + 1)) (hsp' : sp' = sp + 1) (hlen : 2 * sp + 2 ≤ stk.length) (hcu
    : cu = cuU.toBitVec) (hcw : cw = cwU.toBitVec) (hcuLt : cuU.toNat < d.nNodes) (hcwLt : cwU.toNat
    < d.nNodes) (hmk : DagSubstRel d bvars cuU.toNat cwU.toNat → DagSubstRel d bvars (stk.getD (2 *
    sp) 0#32).toNat (stk.getD (2 * sp + 1) 0#32).toNat) : SubstContOk d bvars bodyTid instTid
    ((stk.set (2 * sp) cu).set (2 * sp + 1) cw) sp' := by
  subst hsp'; have hg0 : ((stk.set (2 * sp) cu).set (2 * sp + 1) cw).getD (2 * sp) 0#32 = cu := by
    rw [list_getD_set_ne _ _ _ (by omega), list_getD_set_self _ _ _ (by omega)]
  have hg1 : ((stk.set (2 * sp) cu).set (2 * sp + 1) cw).getD (2 * sp + 1) 0#32 = cw :=
    list_getD_set_self _ _ _ (by simp; omega)
  refine substContOk_replace_top hcont (by omega)
    (fun j hj => ⟨(by rw [list_getD_set_ne _ _ _ (by omega), list_getD_set_ne _ _ _ (by omega)]),
                  (by rw [list_getD_set_ne _ _ _ (by omega), list_getD_set_ne _ _ _ (by omega)])⟩)
    (fun j _ _ => by
      have hjEq : j = sp := (by omega); subst hjEq; rw [hg0, hg1, hcu, hcw]; exact ⟨hcuLt, hcwLt⟩)
    (fun hrel => by
      have hr := hrel sp (Nat.le_refl _) (Nat.lt_succ_self _)
      rw [hg0, hg1, hcu, hcw] at hr; exact hmk hr)
private theorem substContOk_push2 {d : DagView} {bvars : List (Nat × Nat)} {bodyTid instTid sp sp' :
    Nat} {stk : List (BitVec 32)} {u0 w0 u1 w1 : BitVec 32} {u0U w0U u1U w1U : UInt32} (hcont :
    SubstContOk d bvars bodyTid instTid stk (sp + 1)) (hsp' : sp' = sp + 2) (hlen : 2 * sp + 4 ≤
    stk.length) (hu0 : u0 = u0U.toBitVec) (hw0 : w0 = w0U.toBitVec) (hu1 : u1 = u1U.toBitVec) (hw1 :
    w1 = w1U.toBitVec) (hu0Lt : u0U.toNat < d.nNodes) (hw0Lt : w0U.toNat < d.nNodes) (hu1Lt :
    u1U.toNat < d.nNodes) (hw1Lt : w1U.toNat < d.nNodes) (hmk : DagSubstRel d bvars u0U.toNat
    w0U.toNat → DagSubstRel d bvars u1U.toNat w1U.toNat → DagSubstRel d bvars (stk.getD (2 * sp)
    0#32).toNat (stk.getD (2 * sp + 1) 0#32).toNat) : SubstContOk d bvars bodyTid instTid
    ((((stk.set (2 * sp) u0).set (2 * sp + 1) w0).set (2 * (sp + 1)) u1).set (2 * (sp + 1) + 1) w1)
    sp' := by
  subst hsp'
  have hgu0 : ((((stk.set (2 * sp) u0).set (2 * sp + 1) w0).set (2 * (sp + 1)) u1).set (2 * (sp + 1)
      + 1) w1).getD (2 * sp) 0#32 = u0 := by
    rw [list_getD_set_ne _ _ _ (by omega), list_getD_set_ne _ _ _ (by omega), list_getD_set_ne _ _ _
      (by omega), list_getD_set_self _ _ _ (by omega)]
  have hgw0 : ((((stk.set (2 * sp) u0).set (2 * sp + 1) w0).set (2 * (sp + 1)) u1).set (2 * (sp + 1)
      + 1) w1).getD (2 * sp + 1) 0#32 = w0 := by
    rw [list_getD_set_ne _ _ _ (by omega), list_getD_set_ne _ _ _ (by omega), list_getD_set_self _ _
      _ (by simp; omega)]
  have hgu1 : ((((stk.set (2 * sp) u0).set (2 * sp + 1) w0).set (2 * (sp + 1)) u1).set (2 * (sp + 1)
      + 1) w1).getD (2 * (sp + 1)) 0#32 = u1 := by
    rw [list_getD_set_ne _ _ _ (by omega), list_getD_set_self _ _ _ (by simp; omega)]
  have hgw1 : ((((stk.set (2 * sp) u0).set (2 * sp + 1) w0).set (2 * (sp + 1)) u1).set (2 * (sp + 1)
    + 1) w1).getD (2 * (sp + 1) + 1) 0#32 = w1 := list_getD_set_self _ _ _ (by simp; omega)
  refine substContOk_replace_top hcont (by omega)
    (fun j hj =>
      ⟨by rw [list_getD_set_ne _ _ _ (by omega), list_getD_set_ne _ _ _ (by omega),
            list_getD_set_ne _ _ _ (by omega), list_getD_set_ne _ _ _ (by omega)],
       by rw [list_getD_set_ne _ _ _ (by omega), list_getD_set_ne _ _ _ (by omega),
            list_getD_set_ne _ _ _ (by omega), list_getD_set_ne _ _ _ (by omega)]⟩)
    (fun j _ _ => by
      rcases (show j = sp ∨ j = sp + 1 by omega) with rfl | rfl
      · rw [hgu0, hgw0, hu0, hw0]; exact ⟨hu0Lt, hw0Lt⟩
      · rw [hgu1, hgw1, hu1, hw1]; exact ⟨hu1Lt, hw1Lt⟩)
    (fun hrel => by
      have hr0 := hrel sp (Nat.le_refl _) (by omega)
      have hr1 := hrel (sp + 1) (by omega) (by omega)
      rw [hgu0, hgw0, hu0, hw0] at hr0; rw [hgu1, hgw1, hu1, hw1] at hr1; exact hmk hr0 hr1)
private def SubstPoolLoopInv (d : DagView) (scrBase : BitVec 64) (Rscr : Mem 64 → Prop) (stk : List
    (BitVec 32)) (sp1 capN startK u w : Nat) (unr wnr : NodeRec) (huPool : unr.a0.toNat +
    unr.a1.toNat ≤ (d.poolForNode u).size) (hwPool : wnr.a0.toNat + unr.a1.toNat ≤ (d.poolForNode
    w).size) (spC : BitVec 64) (ciW : BitVec 32) (mI : Mem 64) : Prop :=
  startK ≤ ciW.toNat ∧ ciW.toNat ≤ unr.a1.toNat ∧ spC.toNat = sp1 + (ciW.toNat - startK) ∧ spC.toNat
    ≤ capN ∧ ∃ stkC : List (BitVec 32), stkC.length = 2 * capN ∧ (array (t := i32) scrBase stkC ⋆
    Rscr) mI ∧ (∀ j < sp1, stkC.getD (2 * j) 0#32 = stk.getD (2 * j) 0#32 ∧ stkC.getD (2 * j + 1)
    0#32 = stk.getD (2 * j + 1) 0#32) ∧ (∀ i, startK ≤ i → i < ciW.toNat → (hi : i < unr.a1.toNat) →
    stkC.getD (2 * (sp1 + (i - startK))) 0#32 = (((d.poolForNode u)[unr.a0.toNat +
    i]'(by omega)).toBitVec) ∧ stkC.getD (2 * (sp1 + (i - startK)) + 1) 0#32 = (((d.poolForNode
    w)[wnr.a0.toNat + i]'(by omega)).toBitVec))
private theorem substPoolLoopInv_step {d : DagView} {scrBase : BitVec 64} {Rscr : Mem 64 → Prop}
    {stk stkC : List (BitVec 32)} {sp1 capN startK u w : Nat} {unr wnr : NodeRec} {huPool :
    unr.a0.toNat + unr.a1.toNat ≤ (d.poolForNode u).size} {hwPool : wnr.a0.toNat + unr.a1.toNat ≤
    (d.poolForNode w).size} {spC spC' : BitVec 64} {ciW ciW' : BitVec 32} {mI2 : Mem 64} (hciLo :
    startK ≤ ciW.toNat) (hciLt : ciW.toNat < unr.a1.toNat) (hspCEq : spC.toNat = sp1 + (ciW.toNat -
    startK)) (hspCLt : spC.toNat < capN) (hciSucc : ciW'.toNat = ciW.toNat + 1) (hspCSucc :
    spC'.toNat = spC.toNat + 1) (hstkCLen : stkC.length = 2 * capN) (hmI2 : (array (t := i32)
    scrBase ((stkC.set (2 * spC.toNat) (((d.poolForNode u)[unr.a0.toNat +
    ciW.toNat]'(by omega)).toBitVec)).set (2 * spC.toNat + 1) (((d.poolForNode w)[wnr.a0.toNat +
    ciW.toNat]'(by omega)).toBitVec)) ⋆ Rscr) mI2) (hpresC : ∀ j < sp1, stkC.getD (2 * j) 0#32 =
    stk.getD (2 * j) 0#32 ∧ stkC.getD (2 * j + 1) 0#32 = stk.getD (2 * j + 1) 0#32) (hpushedC : ∀ i,
    startK ≤ i → i < ciW.toNat → (hi : i < unr.a1.toNat) → stkC.getD (2 * (sp1 + (i - startK))) 0#32
    = (((d.poolForNode u)[unr.a0.toNat + i]'(by omega)).toBitVec) ∧ stkC.getD (2 * (sp1 + (i -
    startK)) + 1) 0#32 = (((d.poolForNode w)[wnr.a0.toNat + i]'(by omega)).toBitVec)) :
    SubstPoolLoopInv d scrBase Rscr stk sp1 capN startK u w unr wnr huPool hwPool spC' ciW' mI2 :=
    by
  refine ⟨(by omega), (by omega), (by omega), (by omega), _, (by simp [hstkCLen]), hmI2,
    fun j hj =>
      ⟨by rw [list_getD_set_ne _ _ _ (by omega), list_getD_set_ne _ _ _ (by omega)]
          exact (hpresC j hj).1,
       by rw [list_getD_set_ne _ _ _ (by omega), list_getD_set_ne _ _ _ (by omega)]
          exact (hpresC j hj).2⟩,
    fun i hlo hhi hiA1 => by
      by_cases hilt : i < ciW.toNat
      · exact ⟨by rw [list_getD_set_ne _ _ _ (by omega), list_getD_set_ne _ _ _ (by omega)]
                  exact (hpushedC i hlo hilt hiA1).1,
               by rw [list_getD_set_ne _ _ _ (by omega), list_getD_set_ne _ _ _ (by omega)]
                  exact (hpushedC i hlo hilt hiA1).2⟩
      · have hiEq : i = ciW.toNat := by omega
        subst hiEq; rw [show sp1 + (ciW.toNat - startK) = spC.toNat by omega]
        exact ⟨(by rw [list_getD_set_ne _ _ _ (by omega), list_getD_set_self _ _ _ (by omega)]),
          (by rw [list_getD_set_self _ _ _ (by simp; omega)])⟩⟩
private theorem substContOk_push_pool {d : DagView} {bvars : List (Nat × Nat)} {bodyTid instTid sp
    spC startK u w : Nat} {stk stkC : List (BitVec 32)} {unr wnr : NodeRec} (hcont : SubstContOk d
    bvars bodyTid instTid stk (sp + 1)) (hskLe : startK ≤ unr.a1.toNat) (hspC : spC = sp +
    (unr.a1.toNat - startK)) (huPool : unr.a0.toNat + unr.a1.toNat ≤ (d.poolForNode u).size) (hwPool
    : wnr.a0.toNat + unr.a1.toNat ≤ (d.poolForNode w).size) (hpres : ∀ j < sp, stkC.getD (2 * j)
    0#32 = stk.getD (2 * j) 0#32 ∧ stkC.getD (2 * j + 1) 0#32 = stk.getD (2 * j + 1) 0#32) (hpushed
    : ∀ i, startK ≤ i → (hi : i < unr.a1.toNat) → stkC.getD (2 * (sp + (i - startK))) 0#32 =
    (((d.poolForNode u)[unr.a0.toNat + i]'(by omega)).toBitVec) ∧ stkC.getD (2 * (sp + (i - startK))
    + 1) 0#32 = (((d.poolForNode w)[wnr.a0.toNat + i]'(by omega)).toBitVec)) (hchildLt : ∀ i, startK
    ≤ i → (hi : i < unr.a1.toNat) → ((d.poolForNode u)[unr.a0.toNat + i]'(by omega)).toNat <
    d.nNodes ∧ ((d.poolForNode w)[wnr.a0.toNat + i]'(by omega)).toNat < d.nNodes) (hmk : (∀ k,
    startK ≤ k → k < unr.a1.toNat → ((d.poolForNode u)[unr.a0.toNat + k]?).isSome = true ∧
    ((d.poolForNode w)[wnr.a0.toNat + k]?).isSome = true) → (∀ k, startK ≤ k → k < unr.a1.toNat → ∀
    cu cw, (d.poolForNode u)[unr.a0.toNat + k]? = some cu → (d.poolForNode w)[wnr.a0.toNat + k]? =
    some cw → DagSubstRel d bvars cu.toNat cw.toNat) → DagSubstRel d bvars (stk.getD (2 * sp)
    0#32).toNat (stk.getD (2 * sp + 1) 0#32).toNat) : SubstContOk d bvars bodyTid instTid stkC spC
    := by
  refine substContOk_replace_top hcont (by omega) hpres
    (fun j hlo hhi => by
      have hiLt : startK + (j - sp) < unr.a1.toNat := by omega
      rcases hpushed (startK + (j - sp)) (by omega) hiLt with ⟨e0, e1⟩
      have hidx : sp + (startK + (j - sp) - startK) = j := by omega
      rw [hidx] at e0 e1; rw [e0, e1]; exact hchildLt (startK + (j - sp)) (by omega) hiLt)
    (fun hrel => hmk
      (fun k _ hk => ⟨(by rw [Array.getElem?_eq_getElem (by omega)]; rfl),
                      (by rw [Array.getElem?_eq_getElem (by omega)]; rfl)⟩)
      (fun k hkLo hkHi cu cw hcu hcw => by
        rw [Array.getElem?_eq_getElem (by omega), Option.some.injEq] at hcu
        rw [Array.getElem?_eq_getElem (by omega), Option.some.injEq] at hcw; subst hcu hcw
        have hr := hrel (sp + (k - startK)) (by omega) (by omega)
        rcases hpushed k hkLo hkHi with ⟨e0, e1⟩; rwa [e0, e1] at hr))
private theorem subst_app_children_lt {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8}
    {p : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo}
    {u w : Nat} {unr wnr : NodeRec}
    (hctx : RawDagCtx .fullDtQuant in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (huLt : u < (⟨p, c⟩ : DagView).nNodes) (hwLt : w < (⟨p, c⟩ : DagView).nNodes)
    (hunr : (⟨p, c⟩ : DagView).nodeRec? u = some unr)
    (hwnr : (⟨p, c⟩ : DagView).nodeRec? w = some wnr)
    (huar : unr.ar = .symApp) (hwar : wnr.ar = .symApp) (ha1 : unr.a1 = wnr.a1)
    (huPool : unr.a0.toNat + unr.a1.toNat ≤ ((⟨p, c⟩ : DagView).poolForNode u).size)
    (hwPool : wnr.a0.toNat + unr.a1.toNat ≤ ((⟨p, c⟩ : DagView).poolForNode w).size) :
    ∀ i, 1 ≤ i → (hi : i < unr.a1.toNat) → (((⟨p, c⟩ : DagView).poolForNode u)[unr.a0.toNat +
      i]'(by omega)).toNat < (⟨p, c⟩ : DagView).nNodes ∧ (((⟨p, c⟩ : DagView).poolForNode
      w)[wnr.a0.toNat + i]'(by omega)).toNat <
        (⟨p, c⟩ : DagView).nNodes := fun i hlo hi => by
  have hunb := (nodeRec_bounds_of_rawDagCtx hctx huLt hunr).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 huar
  have hwnb := (nodeRec_bounds_of_rawDagCtx hctx hwLt hwnr).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hwar
  have ha1N : unr.a1.toNat = wnr.a1.toNat := congrArg UInt32.toNat ha1
  have hu1 := (hunb.2.2.2 (by omega)).2 (i - 1) (by omega) (by omega)
  have hw1 := (hwnb.2.2.2 (by omega)).2 (i - 1) (by omega) (by omega)
  have huEq : ((⟨p, c⟩ : DagView).poolForNode u)[unr.a0.toNat + 1 + (i - 1)]'(by omega) =
      ((⟨p, c⟩ : DagView).poolForNode u)[unr.a0.toNat + i]'(by omega) := by congr 1; omega
  have hwEq : ((⟨p, c⟩ : DagView).poolForNode w)[wnr.a0.toNat + 1 + (i - 1)]'(by omega) =
      ((⟨p, c⟩ : DagView).poolForNode w)[wnr.a0.toNat + i]'(by omega) := by congr 1; omega
  exact ⟨Nat.lt_trans (huEq ▸ hu1) huLt, Nat.lt_trans (hwEq ▸ hw1) hwLt⟩
private theorem subst_pooled_children_lt {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8} {p :
    Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort} {allSyms : Array (SymKind ×
    FunSig)} {allNodes : Array ValidNodeInfo} {u w : Nat} {unr wnr : NodeRec} (hctx : RawDagCtx
    .fullDtQuant in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes) (huLt : u < (⟨p, c⟩ :
    DagView).nNodes) (hwLt : w < (⟨p, c⟩ : DagView).nNodes) (hunr : (⟨p, c⟩ : DagView).nodeRec? u =
    some unr) (hwnr : (⟨p, c⟩ : DagView).nodeRec? w = some wnr) (huar : unr.ar = .pooled) (hwar :
    wnr.ar = .pooled) (hop : wnr.op = unr.op) (ha1 : unr.a1 = wnr.a1) (huPool : unr.a0.toNat +
    unr.a1.toNat ≤ ((⟨p, c⟩ : DagView).poolForNode u).size) (hwPool : wnr.a0.toNat + unr.a1.toNat ≤
    ((⟨p, c⟩ : DagView).poolForNode w).size) :
    let startK := if unr.op == NodeOp.dtUpdater.toUInt16 then 1 else 0
    ∀ i, startK ≤ i → (hi : i < unr.a1.toNat) → (((⟨p, c⟩ : DagView).poolForNode u)[unr.a0.toNat +
      i]'(by omega)).toNat < (⟨p, c⟩ : DagView).nNodes ∧ (((⟨p, c⟩ : DagView).poolForNode
      w)[wnr.a0.toNat + i]'(by omega)).toNat <
        (⟨p, c⟩ : DagView).nNodes := fun i hlo hi => by
  have hunb := (nodeRec_bounds_of_rawDagCtx hctx huLt hunr).2.2.2.2.2.2.2.2.2.2.2.2.2.1 huar
  have hwnb := (nodeRec_bounds_of_rawDagCtx hctx hwLt hwnr).2.2.2.2.2.2.2.2.2.2.2.2.2.1 hwar
  have ha1N : unr.a1.toNat = wnr.a1.toNat := congrArg UInt32.toNat ha1
  rcases hunb.2 with ⟨huU, _, hu3, huUpdB⟩ | ⟨huNU, _, huGenB⟩
  · have hwU : wnr.op = NodeOp.dtUpdater.toUInt16 := hop.trans huU
    simp only [huU, beq_self_eq_true, ↓reduceIte] at hlo
    rcases hwnb.2 with ⟨_, _, _, hwUpdB⟩ | ⟨hwNU, _⟩
    · rcases huUpdB (by omega) (by omega) (by omega) with ⟨_, hu1, hu2⟩
      rcases hwUpdB (by omega) (by omega) (by omega) with ⟨_, hw1, hw2⟩
      rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
      · exact ⟨Nat.lt_trans hu1 huLt, Nat.lt_trans hw1 hwLt⟩
      · exact ⟨Nat.lt_trans hu2 huLt, Nat.lt_trans hw2 hwLt⟩
    · exact absurd hwU hwNU
  · have hwNU : wnr.op ≠ NodeOp.dtUpdater.toUInt16 := by rwa [hop]
    rcases hwnb.2 with ⟨hwU, _⟩ | ⟨_, _, hwGenB⟩
    · exact absurd hwU hwNU
    · exact ⟨Nat.lt_trans (huGenB i hi (by omega)) huLt, Nat.lt_trans (hwGenB i (by omega)
        (by omega)) hwLt⟩
local macro "step_subst_pool0_eq" d:ident "," hRd32:ident "," hctx:ident "," hmDagL:ident ","
    hret0:ident "," hstkLen:ident "," hmL:ident "," rawU:ident "," hmUnr:ident "," rawW:ident ","
    hmWnr:ident "," uW:ident "," wW:ident "," unr:ident "," wnr:ident "," hua0Eq:ident ","
    hwa0Eq:ident "," hsymUW:ident : tactic =>
  `(tactic| (
    step_node_load $rawU, $hmUnr
    c0_refine wp_call_rd_pool_at $hRd32 $hctx $hmDagL rfl (nid := ($uW).toNat) (idx :=
      ($unr).a0.toNat)
      (by dsimp [Arg.val]; rw [bv32_setWidth64_toNat, ($hua0Eq), UInt32.toNat_toBitVec]) (by omega)
      ?_; step_node_load $rawW, $hmWnr
    c0_refine wp_call_rd_pool_at $hRd32 $hctx $hmDagL rfl (nid := ($wW).toNat) (idx :=
      ($wnr).a0.toNat)
      (by dsimp [Arg.val]; rw [bv32_setWidth64_toNat, ($hwa0Eq), UInt32.toNat_toBitVec]) (by omega)
      ?_; c0_guard_f ($hret0 $hstkLen $hmL), hsymEqB
    have $hsymUW : (($d).poolForNode ($uW).toNat)[($unr).a0.toNat]? = (($d).poolForNode
        ($wW).toNat)[($wnr).a0.toNat]? := by
      rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem (by omega),
        UInt32.toBitVec_inj.mp (bne_eq_false_iff_eq.mp hsymEqB)]))
local macro "step_subst_pool_loop" d:ident "," hctx:ident "," hRd32:ident "," hret0:ident ","
    hJspC3:ident "," scrBase:ident "," Rscr:ident "," capW:ident "," stk:ident "," hstkLen:ident ","
    mL:ident "," hmL:ident "," sp1:ident "," hcont1:ident "," rawU:ident "," rawW:ident ","
    unr:ident "," wnr:ident "," uW:ident "," wW:ident "," huLt:ident "," hwLt:ident "," hua0Eq:ident
    "," hua1Eq:ident "," hwa0Eq:ident "," huPoolD:ident "," hwPoolD:ident "," startK:term ","
    sciW:term "," hsciVal:term "," hskLe:term "," hchildLt:term "," hmk:term : tactic =>
  `(tactic| (
    c0_refine wp_loop_inv_mu (ts := [i64, i32])
      (fun (spC, ciW, ()) mI => SubstPoolLoopInv $d $scrBase $Rscr $stk ($sp1).toNat
        ($capW).toNat ($startK) ($uW).toNat ($wW).toNat $unr $wnr $huPoolD $hwPoolD spC ciW mI)
      (fun (_, ciW, ()) => ($unr).a1.toNat - ciW.toNat) (fun JI hJI => by
        have hv : ($sciW : BitVec 32).toNat = ($startK) := $hsciVal
        have hle : ($startK) ≤ ($unr).a1.toNat := $hskLe
        c0_done hJI ($sp1, $sciW, ()) $mL ⟨(by rw [hv]; exact Nat.le_refl _),
          (by rw [hv]; exact hle), (by rw [hv]; omega), (by omega), $stk, $hstkLen, $hmL,
           fun _ _ => ⟨rfl, rfl⟩, fun _ h1 h2 _ => by rw [hv] at h2; omega⟩)
      (fun JI (spC, ciW, ()) mI
        ⟨hciLo, hciLe, hspCEq, hspCLe, stkC, hstkCLen, hmI, hpresC, hpushedC⟩ ihI => ?_)
    (try dsimp only [Blocks.get])
    rcases cpcWorkRestFrame_node $hctx $huLt hmI with ⟨_, _, _, hmUnrI⟩
    step_node_load $rawU, hmUnrI; c0_refine wp_jnz_split' (fun hciLtB => ?_) (fun hciGeB => ?_)
    · have hciLt : ciW.toNat < ($unr).a1.toNat := by
        have h1 := bv32_ult_true hciLtB; rwa [($hua1Eq), UInt32.toNat_toBitVec] at h1
      c0_guard_f ($hret0 hstkCLen hmI), hspCLtB; have hspCLtCap : spC.toNat < ($capW).toNat := by
        change BitVec.ule $capW spC = false at hspCLtB; simpa [BitVec.ule] using hspCLtB
      rcases cpcWorkRestFrame_node $hctx $huLt hmI with ⟨_, _, hmDagI0, hmUnrI0⟩
      step_node_load $rawU, hmUnrI0
      c0_refine wp_call_rd_pool_at $hRd32 $hctx hmDagI0 rfl (nid := ($uW).toNat) (idx :=
        ($unr).a0.toNat + ciW.toNat) ((bv64_sw_add_toNat _ _).trans
        (by rw [($hua0Eq), UInt32.toNat_toBitVec])) (by omega) ?_
      c0_refine wp_store_array32 hmI (i := 2 * spC.toNat) (stk_even_addr $scrBase spC (by omega))
        (by omega) fun mI1 hmI1 => ?_
      rcases cpcWorkRestFrame_node $hctx $hwLt hmI1 with ⟨_, _, hmDagI1, hmWnrI1⟩
      step_node_load $rawW, hmWnrI1
      c0_refine wp_call_rd_pool_at $hRd32 $hctx hmDagI1 rfl (nid := ($wW).toNat) (idx :=
        ($wnr).a0.toNat + ciW.toNat) ((bv64_sw_add_toNat _ _).trans
        (by rw [($hwa0Eq), UInt32.toNat_toBitVec])) (by omega) ?_
      c0_refine wp_store_array32 hmI1 (i := 2 * spC.toNat + 1) (stk_odd_addr $scrBase spC
        (by omega)) (by simp [hstkCLen]; omega) fun mI2 hmI2 => ?_
      have hciSucc : (ciW + (1 : Val i32)).toNat = ciW.toNat + 1 := by
        have := ($unr).a1.toBitVec.isLt
        exact bv32_succ_val_toNat (by change ($unr).a1.toNat < 2 ^ 32 at this; omega)
      have hspCSucc := bv64_add1_val_toNat (x := spC) (by omega)
      c0_done ihI (spC + (1 : Val i64), ciW + (1 : Val i32), ()) mI2
        (by dsimp only; rw [hciSucc]; omega) (substPoolLoopInv_step hciLo hciLt hspCEq hspCLtCap
        hciSucc hspCSucc hstkCLen hmI2 hpresC hpushedC)
    · have hciGe : ($unr).a1.toNat ≤ ciW.toNat := by
        have h1 := bv32_ult_false hciGeB; rwa [($hua1Eq), UInt32.toNat_toBitVec] at h1
      c0_done $hJspC3 (spC, ()) mI ⟨hspCLe, stkC, hstkCLen, hmI, substContOk_push_pool $hcont1
        ($hskLe) (by omega) $huPoolD $hwPoolD hpresC
          (fun i h1 h2 => hpushedC i h1 (by omega) h2) ($hchildLt) ($hmk)⟩))
local macro "step_subst_store_pair" hctx:ident "," idxN:term "," heven:term "," hodd:term ","
    rawU:ident "," hmUnr:ident "," rawW:ident "," hwLt:ident "," hstkLen:ident "," hmIn:ident ","
    mOut:ident "," hmOut:ident : tactic =>
  `(tactic| (
    step_node_load $rawU, $hmUnr
    c0_refine wp_store_array32 $hmIn (i := 2 * ($idxN)) $heven (by simp [($hstkLen)]; omega) fun
      mMid hmMid => ?_; rcases cpcWorkRestFrame_node $hctx $hwLt hmMid with ⟨_, _, _, hmWnrMid⟩
    step_node_load $rawW, hmWnrMid
    c0_refine wp_store_array32 hmMid (i := 2 * ($idxN) + 1) $hodd (by simp [($hstkLen)]; omega) fun
      $mOut $hmOut => ?_))
local macro "step_subst_var_branch" d:ident "," in0:ident "," cert:ident "," mL:ident ","
    hmDagL:ident "," hctx:ident "," hRd32:ident "," hAddr:ident "," hret0:ident "," hJsp:ident ","
    qTid:ident "," qnr:ident "," hqa0Eq:ident "," hqchildLt:ident "," nv:ident "," hnvNat:ident ","
    bvarSym:ident "," hbvarOf:ident "," targAt:ident "," bvars:ident "," hbvarsNd:ident ","
    targsIdx:ident "," hstepBase4:ident "," hcertFit:ident "," htargsBnd:ident "," htargsEq:ident
    "," sp1:ident "," stk:ident "," hstkLen:ident "," hmL:ident "," hcont1:ident "," uW:ident ","
    wW:ident "," huGetD:ident "," hwGetD:ident "," huLt:ident "," hwLt:ident "," unr:ident ","
    hunr:ident "," rawU:ident "," hmUnr:ident "," hua0Eq:ident "," huVarB:ident : tactic =>
  `(tactic| (
    have huVar : dagIsVarSymNodeB $d ($uW).toNat = true := Classical.byContradiction fun hv =>
      bne_iff_ne.mp $huVarB (by rw [Bool.eq_false_iff.mpr hv]; rfl)
    step_node_load $rawU, $hmUnr; c0_refine wp_loop_inv_mu (ts := [i32, i32])
      (fun (foundW, idxW, ()) mI => mI = $mL ∧ idxW.toNat ≤ $nv ∧
        ((foundW = 0#32 ∧ ∀ i < idxW.toNat, $bvarSym i ≠ ($unr).a0.toNat) ∨ (foundW = 1#32 ∧
          (($unr).a0.toNat, ($wW).toNat) ∈ $bvars)))
      (fun (_, idxW, ()) => $nv - idxW.toNat) (fun JI hJI => by
        c0_done hJI (0#32, 0#32, ()) $mL ⟨rfl, Nat.zero_le _, Or.inl ⟨rfl, fun _ h => absurd h
          (Nat.not_lt_zero _)⟩⟩)
      (fun JI (foundW, idxW, ()) mI ⟨hmIEq, hidxLe, hfoundInv⟩ ihI => ?_)
    subst hmIEq; (try dsimp only [Blocks.get])
    c0_refine wp_jnz_split' (fun hidxLtB => ?_) (fun hidxGeB => ?_)
    · have hidxLt : idxW.toNat < $nv := $hnvNat ▸ bv32_ult_true hidxLtB
      c0_refine wp_call_rd_pool_at $hRd32 $hctx $hmDagL rfl (idx := ($qnr).a0.toNat + idxW.toNat)
        ((bv64_sw_add_toNat _ _).trans (by rw [($hqa0Eq), UInt32.toNat_toBitVec])) (by omega) ?_
      let btid := (($d).poolForNode ($qTid).toNat)[($qnr).a0.toNat + idxW.toNat]'(by omega)
      have hbtidLt := $hqchildLt idxW.toNat (by omega) (by omega)
      c0_refine wp_call_node_addr_ctx $hAddr $hctx $hmDagL rfl rfl hbtidLt (UInt32.toNat_toBitVec
        btid) fun bnr _ hbnr hmBnr => ?_; let rawB := rawNodeRec $in0 $cert btid.toNat
      have hba0Eq := (nodeRec_bounds_of_rawDagCtx $hctx hbtidLt hbnr).2.2.2.2.1
      have hbvarIdx : $bvarSym idxW.toNat = bnr.a0.toNat := $hbvarOf idxW.toNat (by omega) hbnr
      have hidxSucc := bv32_succ_val_toNat (x := idxW) (by omega)
      c0_refine wp_join_same (ts := [i32])
        (fun (fNext, ()) => (fNext = 0#32 ∧ ∀ i < idxW.toNat + 1, $bvarSym i ≠ ($unr).a0.toNat) ∨
          (fNext = 1#32 ∧ (($unr).a0.toNat, ($wW).toNat) ∈ $bvars))
        (fun _ (fNext, ()) hfNext => by
          (try dsimp only [Blocks.get])
          c0_done ihI (fNext, idxW + (1 : Val i32), ()) mI (by dsimp only; rw [hidxSucc]; omega)
            ⟨rfl, (by rw [hidxSucc]; omega), (by rwa [hidxSucc])⟩)
        (fun _ hJf => ?_)
      step_node_load rawB, hmBnr; clear hmBnr
      c0_refine wp_jnz_split' (fun hbEqB => ?_) (fun hbNeB => ?_)
      · have hsymEq : $bvarSym idxW.toNat = ($unr).a0.toNat := by
          have h1 := congrArg BitVec.toNat (of_decide_eq_true hbEqB)
          rw [hba0Eq, ($hua0Eq), UInt32.toNat_toBitVec, UInt32.toNat_toBitVec] at h1; rwa [hbvarIdx]
        have htidxAddI : ($targsIdx + BitVec.setWidth 64 idxW).toNat = ($targsIdx).toNat +
            idxW.toNat := by
          rw [bv64_add_toNat (by rw [bv32_setWidth64_toNat]; omega), bv32_setWidth64_toNat]
        c0_refine wp_call_rd_targ_at $hRd32 rfl $hstepBase4 $hcertFit $htargsBnd $htargsEq hidxLt
          htidxAddI (by framecalc using $hmDagL) ?_; c0_guard_f ($hret0 $hstkLen $hmL), hwWantB
        have hwEqTarg : ($wW).toNat = $targAt idxW.toNat := by
          have h1 := congrArg BitVec.toNat (bne_eq_false_iff_eq.mp hwWantB)
          rwa [UInt32.toNat_toBitVec] at h1
        c0_done hJf (1#32, ()) (Or.inr ⟨rfl, by
          rw [← hsymEq, hwEqTarg]; exact List.mem_map_of_mem (f := fun i => ($bvarSym i, $targAt i))
            (List.mem_range.mpr hidxLt)⟩)
      · have hsymNe : $bvarSym idxW.toNat ≠ ($unr).a0.toNat := by
          rw [hbvarIdx]; intro hEq
          exact of_decide_eq_false hbNeB (by rw [hba0Eq, ($hua0Eq), UInt32.toNat_inj.mp hEq])
        c0_done hJf (foundW, ()) (by
          rcases hfoundInv with ⟨hf0, hno⟩ | hfound1
          · exact Or.inl ⟨hf0, fun i hi => if hilt : i < idxW.toNat then hno i hilt
              else (show i = idxW.toNat by omega) ▸ hsymNe⟩
          · exact Or.inr hfound1)
    · have hidxGe : $nv ≤ idxW.toNat := $hnvNat ▸ bv32_ult_false hidxGeB
      rw [show idxW.toNat = $nv by omega] at hfoundInv
      c0_refine wp_jnz_split' (fun hf0B => ?_) (fun hfNzB => ?_)
      · c0_guard_f ($hret0 $hstkLen $hmL), huwEqB
        have hf0 : foundW = 0#32 := of_decide_eq_true hf0B
        have huwEq : $uW = $wW := bne_eq_false_iff_eq.mp huwEqB
        rcases hfoundInv with ⟨_, hnoAll⟩ | ⟨hf1, _⟩
        · c0_done $hJsp ($sp1, ()) mI ⟨(by omega), $stk, $hstkLen, $hmL, substContOk_pop $hcont1 (by
            rw [($huGetD), ($hwGetD), ← huwEq]
            exact DagSubstRel.varFree $huLt $hunr huVar (substLookup?_eq_none fun pr hpr h1 => by
              rcases List.mem_map.mp hpr with ⟨i, hi, hEq⟩
              exact hnoAll i (List.mem_range.mp hi) ((congrArg Prod.fst hEq).trans h1)))⟩
        · rw [hf0] at hf1; exact absurd hf1 (by decide)
      · rcases hfoundInv with ⟨hf0, _⟩ | ⟨_, hmemBv⟩
        · exact absurd hf0 (of_decide_eq_false hfNzB)
        · c0_done $hJsp ($sp1, ()) mI ⟨(by omega), $stk, $hstkLen, $hmL, substContOk_pop $hcont1 (by
            rw [($huGetD), ($hwGetD)]
            exact DagSubstRel.varBound $huLt $hwLt $hunr huVar (substLookup?_eq_some_of_nodup
              $hbvarsNd hmemBv))⟩))
local macro "step_subst_inline2_branch" d:ident "," hctx:ident "," scrBase:ident "," capW:ident ","
    Psp:ident "," hJspC2:ident "," hret0:ident "," sp1:ident "," hstkLen:ident "," hmL:ident ","
    hcont1:ident "," huGetD:ident "," hwGetD:ident "," huLt:ident "," hwLt:ident "," unr:ident ","
    wnr:ident "," hunr:ident "," hwnr:ident "," huNotVar:ident "," rawU:ident "," hmUnr:ident ","
    rawW:ident "," hmWnr:ident "," hua0Eq:ident "," hua1Eq:ident "," hwa0Eq:ident "," hwa1Eq:ident
    "," huopIff:ident "," huarIff:ident "," huInl2B:ident "," hwInl2B:ident "," hwuOpAr:ident ","
    hwuSort:ident "," huar2B:ident : tactic =>
  `(tactic| (
    have huar2 : ($unr).ar = .inline2 := ($huarIff .inline2).mp (of_decide_eq_true $huar2B)
    have hwar2 : ($wnr).ar = .inline2 := ($hwuOpAr).1.trans huar2
    peel_p_group $Psp, $hJspC2, hJspC2T
    c0_refine wp_jnz_split' (fun huTestB => ?_) (fun huNotTestB => ?_)
    · have huopT : ($unr).op = NodeOp.dtTester.toUInt16 := ($huopIff _).mp (of_decide_eq_true
        huTestB); have hwopT : ($wnr).op = NodeOp.dtTester.toUInt16 := ($hwuOpAr).2.trans huopT
      have hua1Lt : ($unr).a1.toNat < ($d).nNodes := ($huInl2B huar2).elim (fun h => Nat.lt_trans
        h.2.2.2 $huLt) (fun h => absurd huopT h.1)
      have hwa1Lt : ($wnr).a1.toNat < ($d).nNodes := ($hwInl2B hwar2).elim (fun h => Nat.lt_trans
        h.2.2.2 $hwLt) (fun h => absurd hwopT h.1)
      step_node_load $rawU, $hmUnr; step_node_load $rawW, $hmWnr
      c0_guard_f ($hret0 $hstkLen $hmL), ha0EqB; c0_guard_f ($hret0 $hstkLen $hmL), hsp1LtCapB
      have ha0EqUW : ($unr).a0 = ($wnr).a0 := UInt32.toBitVec_inj.mp (by
        rw [← ($hua0Eq), ← ($hwa0Eq)]; exact bne_eq_false_iff_eq.mp ha0EqB)
      have hsp1LtCap : ($sp1).toNat < ($capW).toNat := by
        change BitVec.ule $capW $sp1 = false at hsp1LtCapB; simpa [BitVec.ule] using hsp1LtCapB
      step_subst_store_pair $hctx, ($sp1).toNat, (stk_even_addr $scrBase $sp1 (by omega)),
        (stk_odd_addr $scrBase $sp1 (by omega)), $rawU, $hmUnr, $rawW, $hwLt, $hstkLen, $hmL, mL2,
        hmL2; have hsp1Succ := bv64_add1_val_toNat (x := $sp1) (by omega)
      c0_done hJspC2T ($sp1 + (1 : Val i64), ()) mL2 ⟨(by rw [hsp1Succ]; omega), _,
        (by simp [($hstkLen)]), hmL2,
        substContOk_push1 $hcont1 hsp1Succ (by omega) $hua1Eq $hwa1Eq hua1Lt hwa1Lt fun hscr => by
          rw [($huGetD), ($hwGetD)]
          exact DagSubstRel.dtTester $huLt $hwLt $hunr $hwnr $huNotVar huar2 hwar2 huopT
            ($hwuOpAr).2 $hwuSort ha0EqUW hscr⟩
    · have huopNT : ($unr).op ≠ NodeOp.dtTester.toUInt16 :=
        fun he => of_decide_eq_false huNotTestB (($huopIff _).mpr he)
      have hwopNT : ($wnr).op ≠ NodeOp.dtTester.toUInt16 := by rwa [($hwuOpAr).2]
      have hu01Lt : ($unr).a0.toNat < ($d).nNodes ∧ ($unr).a1.toNat < ($d).nNodes := ($huInl2B
        huar2).elim (fun h => absurd h.1 huopNT) (fun h => ⟨Nat.lt_trans h.2.1 $huLt, Nat.lt_trans
        h.2.2 $huLt⟩)
      have hw01Lt : ($wnr).a0.toNat < ($d).nNodes ∧ ($wnr).a1.toNat < ($d).nNodes := ($hwInl2B
        hwar2).elim (fun h => absurd h.1 hwopNT) (fun h => ⟨Nat.lt_trans h.2.1 $hwLt, Nat.lt_trans
        h.2.2 $hwLt⟩); c0_guard_f ($hret0 $hstkLen $hmL), hsp2LeCapB
      have hsp1Add1 := bv64_add1_val_toNat (x := $sp1) (by omega)
      have hsp1Add2 := bv64_add2_val_toNat (x := $sp1) (by omega)
      have hsp2LeCap : ($sp1).toNat + 2 ≤ ($capW).toNat := by
        have h1 : ¬ ($capW).toNat < ($sp1 + (2 : Val i64)).toNat := by
          change BitVec.ult $capW ($sp1 + (2 : Val i64)) = false at hsp2LeCapB
          simpa [BitVec.ult] using hsp2LeCapB
        omega
      step_subst_store_pair $hctx, ($sp1).toNat, (stk_even_addr $scrBase $sp1 (by omega)),
        (stk_odd_addr $scrBase $sp1 (by omega)), $rawU, $hmUnr, $rawW, $hwLt, $hstkLen, $hmL, mL2,
        hmL2; rcases cpcWorkRestFrame_node $hctx $huLt hmL2 with ⟨_, _, _, hmUnr2⟩
      step_subst_store_pair $hctx, (($sp1).toNat + 1), (hsp1Add1 ▸ stk_even_addr $scrBase ($sp1 + (1
        : Val i64)) (by omega)), (hsp1Add1 ▸ stk_odd_addr $scrBase ($sp1 + (1 : Val i64))
        (by omega)), $rawU, hmUnr2, $rawW, $hwLt, $hstkLen, hmL2, mL4, hmL4
      c0_done hJspC2T ($sp1 + (2 : Val i64), ()) mL4 ⟨(by rw [hsp1Add2]; exact hsp2LeCap), _,
        (by simp [($hstkLen)]), hmL4, substContOk_push2 $hcont1 hsp1Add2 (by omega) $hua0Eq $hwa0Eq
        $hua1Eq $hwa1Eq
          hu01Lt.1 hw01Lt.1 hu01Lt.2 hw01Lt.2 fun hc0 hc1 => by
            rw [($huGetD), ($hwGetD)]
            exact DagSubstRel.inline2 $huLt $hwLt $hunr $hwnr $huNotVar huar2 hwar2 huopNT
              ($hwuOpAr).2 $hwuSort hc0 hc1⟩))
public theorem cpc_check_subst_iter_wp (Γ : Env) (hAddr : Γ.Has "cpc_node_addr"
    cpcNodeAddrSpec) (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec) (hRd32 : Γ.Has
    "cpc_rd_u32" cpcRdU32Spec) (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec) (hClosed : Γ.Has
    "cpc_term_is_closed" cpcTermIsClosedSpec) (hVar : Γ.Has "cpc_node_is_var_sym"
    cpcNodeIsVarSymSpec) : ∀ xs m Q X, cpcCheckSubstIterSpec xs m Q X → Func.wp Γ
    cpc_check_subst_iter_body xs m Q X := by
  rintro ⟨workPtr, qTid, instTid, stepBase, targsIdx, ⟨⟩⟩ m Q X ⟨in0Ptr, in0Len, certPtr, certLen,
    workLen, in0, cert, p, rom, c, allSorts, allSyms, allNodes, ws, qnr, targs, F, hctx,
    hwFit, hwlLe, hstEq, hstepBase, hqLt, hinstLt, hqnr, hqar, hqop, hqge2, htargsBnd, htargsEq, hm,
    hQ⟩; have hsortInj := (hctx.2.2.2.2.2 rfl).2
  let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let remScr := workLen.toNat - wl.scratchOff; let stepWordOff := c.header.layout.stepOff / 4
  let nv := qnr.a1.toNat - 1
  rcases workScratch_setup hctx hwlLe hstEq with ⟨_, hstIn0, hstCert, hstWorkLen, hstScrOff,
    hstTotNodes, _, hremLt64, _, hcap3Val⟩
  rcases quant_binders_of_rawDagCtx hctx hqLt hqnr hqar hqop hqge2 with
    ⟨hqpoolLe, hqchildLt, hqvarB⟩
  have hqpoolD : qnr.a0.toNat + qnr.a1.toNat ≤ (d.poolForNode qTid.toNat).size := hqpoolLe
  have hnvDef : nv = qnr.a1.toNat - 1 := rfl
  have hcertFit : certPtr.toNat + cert.length < 2 ^ 64 := by
    have hdagC := hctx.1.2.2; simp only [↓reduceIte] at hdagC; exact hdagC.2.1
  have hstepBase4 : stepBase = certPtr + BitVec.ofNat 64 (4 * stepWordOff) := by
    have : c.header.layout.stepOff % 8 = 0 := Wire.align8_mod _
    rw [hstepBase]; congr 1; congr 1; dsimp [stepWordOff]; omega
  let bvarSym (i : Nat) : Nat := match (d.poolForNode qTid.toNat)[qnr.a0.toNat + i]? with
    | some vtid => match d.nodeRec? vtid.toNat with | some vnr => vnr.a0.toNat | none => 0
    | none => 0
  have hbvarOf : ∀ i (hi : qnr.a0.toNat + i < (d.poolForNode qTid.toNat).size) {vnr : NodeRec},
    d.nodeRec? ((d.poolForNode qTid.toNat)[qnr.a0.toNat + i]'hi).toNat = some vnr →
      bvarSym i = vnr.a0.toNat := fun i hi _ h => by
    dsimp only [bvarSym, d]; rw [Array.getElem?_eq_getElem hi]; dsimp only; rw [h]
  let targAt (i : Nat) : Nat := (targs.getD i 0).toNat
  let bvars : List (Nat × Nat) := (List.range nv).map fun i => (bvarSym i, targAt i)
  have hret0Work : ∀ {mCur : Mem 64},
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F) mCur →
      Q (0#64, ()) mCur := fun hmC =>
    hQ 0#64 _ (Or.inl rfl) hmC (fun h => absurd h (by decide))
  rcases cpcWork_focus_state hm with ⟨_, hmSt0⟩
  have hmDag0 : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ (CpcWork.At workPtr wl remScr ws ⋆ F)) m :=
    sep_cast hm (by ac_rfl); unfold Func.wp cpc_check_subst_iter_body
  (try c0_hstraight); refine wp_load_state_0 hmSt0 rfl ?_; rw [hstIn0]
  step_state_u64 16, hmSt0, ws.state.slice_cert_ptr; rw [hstCert]; clear hmSt0
  c0_refine wp_call_node_addr_ctx hAddr hctx hmDag0 rfl rfl hqLt rfl fun _ _ _ hmQnr0 => ?_
  let rawQ := rawNodeRec in0 cert qTid.toNat
  have hqnb := nodeRec_bounds_of_rawDagCtx hctx hqLt hqnr; dsimp only at hqnb
  rcases hqnb with ⟨_, _, _, _, hqa0Eq, hqa1Eq, _⟩
  have hqa1Lt32 : qnr.a1.toNat < 2 ^ 32 := qnr.a1.toBitVec.isLt; step_node_load rawQ, hmQnr0
  have hnvNat : (rawQ.a1 - 1#32).toNat = nv := by
    rw [hqa1Eq, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [UInt32.toNat_toBitVec]; show 1 ≤ qnr.a1.toNat; omega)), UInt32.toNat_toBitVec]; rfl
  c0_refine wp_call_pool_base_ctx hPoolBase qTid.toNat hctx hmDag0 rfl rfl rfl ?_
  step_node_load rawQ, hmQnr0; clear hmQnr0
  c0_refine wp_call_rd_pool_at hRd32 hctx hmDag0 rfl (idx := qnr.a0.toNat + nv) ((bv64_sw_add_toNat
    _ _).trans (by rw [hqa0Eq, UInt32.toNat_toBitVec]; exact congrArg _ hnvNat)) (by omega) ?_;
    clear hmDag0; let bodyTid := (d.poolForNode qTid.toNat)[qnr.a0.toNat + nv]'(by omega)
  have hbodyLt : bodyTid.toNat < d.nNodes := hqchildLt nv (by omega) (by omega)
  c0_refine wp_loop_inv_mu (ts := [i32])
    (fun (kW, ()) mK => ∃ hkLe0 : kW.toNat ≤ nv,
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F) mK ∧
      (∀ i (_hi : i < kW.toNat), targAt i < d.nNodes ∧ d.nodeSortExt (targAt i) = d.nodeSortExt
        ((d.poolForNode qTid.toNat)[qnr.a0.toNat + i]'( Nat.lt_of_lt_of_le
        (by omega : qnr.a0.toNat + i < qnr.a0.toNat + qnr.a1.toNat) hqpoolD)).toNat ∧
        DagTermIsClosed d (targAt i)) ∧ (∀ i j, i < j → j < kW.toNat → bvarSym i ≠ bvarSym j))
    (fun (kW, ()) => nv - kW.toNat) (fun JK hJK => by
     c0_done hJK (0#32, ()) m ⟨Nat.zero_le _, hm,
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩)
    (fun JK (kW, ()) mK ⟨hkLe, hmK, hprevT, hprevNd⟩ ihK => ?_)
  clear hm; (try dsimp only [Blocks.get])
  c0_refine wp_jnz_split' (fun hkLtB => ?_) (fun hkGeB => ?_)
  · have hkLt : kW.toNat < nv := hnvNat ▸ bv32_ult_true hkLtB
    have hmDagK : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ (CpcWork.At workPtr wl remScr ws ⋆ F)) mK
      := sep_cast hmK (by ac_rfl)
    have hmCertK : (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl remScr ws ⋆ F))
      mK := sep_cast hmK (by ac_rfl)
    c0_refine wp_call_rd_pool_at hRd32 hctx hmDagK rfl (idx := qnr.a0.toNat + kW.toNat)
      ((bv64_sw_add_toNat _ _).trans (by rw [hqa0Eq, UInt32.toNat_toBitVec])) (by omega) ?_
    let vtid := (d.poolForNode qTid.toNat)[qnr.a0.toNat + kW.toNat]'(by omega)
    have hvtidLt : vtid.toNat < p.nodes.size + c.nodesX.size := hqchildLt kW.toNat (by omega)
      (by omega)
    c0_refine wp_call_node_addr_ctx hAddr hctx hmDagK rfl rfl hvtidLt (UInt32.toNat_toBitVec vtid)
      fun vnr _ hvnr hmVnr => ?_; let rawV := rawNodeRec in0 cert vtid.toNat
    have hva0Eq := (nodeRec_bounds_of_rawDagCtx hctx hvtidLt hvnr).2.2.2.2.1
    step_node_load rawV, hmVnr; have hbvarK : bvarSym kW.toNat = vnr.a0.toNat := hbvarOf kW.toNat
      (by omega) hvnr
    have htidxAddK : (targsIdx + BitVec.setWidth 64 kW).toNat = targsIdx.toNat + kW.toNat := by
      rw [bv64_add_toNat (by rw [bv32_setWidth64_toNat]; omega), bv32_setWidth64_toNat]
    c0_refine wp_call_rd_targ_at hRd32 rfl hstepBase4 hcertFit htargsBnd htargsEq hkLt htidxAddK
      hmCertK ?_; rcases cpcWork_focus_state hmK with ⟨_, hmStK⟩
    step_state_u32 108, hmStK, ws.state.slice_total_nodes; clear hmStK
    c0_guard_f (hret0Work hmK), htkLtB
    have htkLt : targAt kW.toNat < p.nodes.size + c.nodesX.size := by
      have h1 : ¬ ws.state.total_nodes.toNat ≤ (targs.getD kW.toNat 0).toBitVec.toNat := by
        simpa [BitVec.ule] using htkLtB
      rw [hstTotNodes, UInt32.toNat_toBitVec] at h1; dsimp only [targAt]; omega
    c0_refine wp_call_node_addr_ctx hAddr hctx hmDagK rfl rfl htkLt (UInt32.toNat_toBitVec
      (targs.getD kW.toNat 0)) fun _ _ _ hmTnr => ?_; let rawT := rawNodeRec in0 cert (targAt
      kW.toNat)
    c0_refine wp_call_spack_ctx hSpack hctx hmDagK rfl rfl htkLt (UInt32.toNat_toBitVec (targs.getD
      kW.toNat 0)) ?_
    c0_refine wp_call_spack_ctx hSpack hctx hmDagK rfl rfl hvtidLt (UInt32.toNat_toBitVec vtid) ?_
    c0_guard_f (hret0Work hmK), hspEqB
    c0_refine wp_join0_same ((rawNodeSpack in0 cert (targAt kW.toNat) >>> 32) = 4#64 →
      rawT.sort_id.toNat = rawV.sort_id.toNat) (fun _ harrK => ?_) (fun _ hJarrK => ?_)
    rotate_left
    { c0_refine wp_jnz_split' (fun _ => ?_) (fun hn4B => by
        c0_done hJarrK fun h4 => absurd h4 (beq_eq_false_iff_ne.mp hn4B))
      step_node_load rawT, hmTnr; step_node_load rawV, hmVnr; c0_guard_f (hret0Work hmK), hsidKeqB
      c0_done hJarrK fun _ => congrArg BitVec.toNat (bne_eq_false_iff_eq.mp hsidKeqB) }
    clear hmTnr hmVnr; (try dsimp only [Blocks.get])
    have hsortK : d.nodeSortExt (targAt kW.toNat) = d.nodeSortExt vtid.toNat :=
      rawNodeSpack_inj_of_sortInj hctx hsortInj htkLt hvtidLt (bne_eq_false_iff_eq.mp hspEqB) harrK
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals]; apply hClosed
    refine ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c, allSorts, allSyms,
      allNodes, ws, F, hctx, hwFit, hwlLe, hstEq, htkLt, hmK, fun rCl mK' hrCl01 hmK' hrClOk => ?_⟩;
      clear hmK hmDagK hmCertK; c0_guard_f (hret0Work hmK'), hrClNzB
    have hclK : DagTermIsClosed d (targAt kW.toNat) := hrClOk (hrCl01.resolve_left
      (of_decide_eq_false hrClNzB))
    have hmDagK' : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ (CpcWork.At workPtr wl remScr ws ⋆ F))
      mK' := sep_cast hmK' (by ac_rfl)
    c0_refine wp_loop_inv_mu (ts := [i32])
      (fun (jW, ()) mJ => mJ = mK' ∧ jW.toNat ≤ kW.toNat ∧
        ∀ i < jW.toNat, bvarSym i ≠ bvarSym kW.toNat)
      (fun (jW, ()) => kW.toNat - jW.toNat) (fun JJ hJJ => by
       c0_done hJJ (0#32, ()) mK' ⟨rfl, Nat.zero_le _,
        fun _ h => absurd h (Nat.not_lt_zero _)⟩)
      (fun JJ (jW, ()) mJ ⟨hmJEq, hjLe, hjDisj⟩ ihJ => ?_)
    subst hmJEq; (try dsimp only [Blocks.get])
    c0_refine wp_jnz_split' (fun hjLtB => ?_) (fun hjGeB => ?_)
    · have hjLt : jW.toNat < kW.toNat := bv32_ult_true hjLtB
      c0_refine wp_call_rd_pool_at hRd32 hctx hmDagK' rfl (idx := qnr.a0.toNat + jW.toNat)
        ((bv64_sw_add_toNat _ _).trans (by rw [hqa0Eq, UInt32.toNat_toBitVec])) (by omega) ?_
      let jtid := (d.poolForNode qTid.toNat)[qnr.a0.toNat + jW.toNat]'(by omega)
      have hjtidLt : jtid.toNat < p.nodes.size + c.nodesX.size := hqchildLt jW.toNat (by omega)
        (by omega)
      c0_refine wp_call_node_addr_ctx hAddr hctx hmDagK' rfl rfl hjtidLt (UInt32.toNat_toBitVec
        jtid) fun jnr _ hjnr hmJnr => ?_; let rawJ := rawNodeRec in0 cert jtid.toNat
      have hja0Eq := (nodeRec_bounds_of_rawDagCtx hctx hjtidLt hjnr).2.2.2.2.1
      step_node_load rawJ, hmJnr; clear hmJnr; c0_guard_f (hret0Work hmK'), hjNeB
      have hbvarJNe : bvarSym jW.toNat ≠ bvarSym kW.toNat := by
        rw [hbvarOf jW.toNat (by omega) hjnr, hbvarK]; intro hEq
        exact of_decide_eq_false hjNeB (by rw [hja0Eq, hva0Eq, UInt32.toNat_inj.mp hEq])
      have hjSucc := bv32_succ_val_toNat (x := jW) (by omega)
      c0_done ihJ (jW + (1 : Val i32), ()) mJ (by dsimp only; rw [hjSucc]; omega)
        ⟨rfl, (by rw [hjSucc]; omega), fun i hi =>
          if hilt : i < jW.toNat then hjDisj i hilt else (show i = jW.toNat by omega) ▸ hbvarJNe⟩
    · have hjGe : kW.toNat ≤ jW.toNat := bv32_ult_false hjGeB
      have hkSucc := bv32_succ_val_toNat (x := kW) (by omega)
      c0_done ihK (kW + (1 : Val i32), ()) mJ (by dsimp only; rw [hkSucc]; omega)
        ⟨(by rw [hkSucc]; omega), hmK',
         fun i hi => if hilt : i < kW.toNat then hprevT i hilt
           else (by have h : i = kW.toNat := (by omega); subst h; exact ⟨htkLt, hsortK, hclK⟩),
         fun i j hij hjk => if hjlt : j < kW.toNat then hprevNd i j hij hjlt
           else (show j = kW.toNat by omega) ▸ hjDisj i (by omega)⟩
  · have hkGe : nv ≤ kW.toNat := hnvNat ▸ bv32_ult_false hkGeB
    have hkEqNv : kW.toNat = nv := (by omega); rw [hkEqNv] at hprevNd
    have hbvarsNd : (bvars.map Prod.fst).Nodup := by
      rw [show bvars.map Prod.fst = (List.range nv).map bvarSym by simp [bvars, List.map_map]]
      exact nodup_map_range hprevNd
    rcases cpcWork_focus_state hmK with ⟨_, hmStP⟩
    step_state_u64 40, hmStP, ws.state.slice_work_len; rw [hstWorkLen]
    step_state_u64 72, hmStP, ws.state.slice_scratch_off; rw [hstScrOff]; clear hmStP
    let capW : BitVec 64 := (workLen - BitVec.ofNat 64 wl.scratchOff) >>> (3 : Val i64)
    have hcapNat : capW.toNat = remScr / 8 := hcap3Val; c0_guard_f (hret0Work hmK), hcapGe4B
    have hcapGe4 : 4 ≤ capW.toNat := by
      change BitVec.ult capW 4#64 = false at hcapGe4B; simpa [BitVec.ult] using hcapGe4B
    have h8capLe : 4 * (2 * capW.toNat) ≤ remScr := by omega
    have hremLe64 := Nat.le_of_lt hremLt64
    obtain ⟨stk0, hstk0Len, hmScr0⟩ := cpcWork_carve_scratch32 h8capLe hremLe64 hmK; clear hmK
    let scrBase := workPtr + BitVec.ofNat 64 wl.scratchOff
    let Rscr := cpcWorkRestFrame in0Ptr certPtr workPtr in0 cert wl remScr (2 * capW.toNat) ws F
    have hret0 : ∀ {m' : Mem 64} {stk : List (BitVec 32)}, stk.length = 2 * capW.toNat →
        (array (t := i32) scrBase stk ⋆ Rscr) m' → Q (0#64, ()) m' := fun hlen hm' =>
      hret0Work (cpcWork_restore_scratch32 h8capLe hremLe64 hlen hm')
    rcases cpcWorkRestFrame_state hmScr0 with ⟨_, hmStI0⟩
    step_state_u64 72, hmStI0, ws.state.slice_scratch_off; rw [hstScrOff]; clear hmStI0
    c0_refine wp_store_array32 hmScr0 (i := 0) rfl (by omega) fun mS1 hmScr1 => ?_; clear hmScr0
    c0_refine wp_store_array32 hmScr1 (i := 1) rfl (by simp [hstk0Len]; omega) fun mS2 hmScr2 => ?_;
      clear hmScr1; rcases cpcWorkRestFrame_state hmScr2 with ⟨_, hmStI2⟩
    step_state_u32 108, hmStI2, ws.state.slice_total_nodes; clear hmStI2
    c0_refine wp_loop_inv_mu (ts := [i64, i64])
      (fun (sp, budget, ()) mL => sp.toNat ≤ capW.toNat ∧
        ∃ stk : List (BitVec 32), stk.length = 2 * capW.toNat ∧ (array (t := i32) scrBase stk ⋆
          Rscr) mL ∧ SubstContOk d bvars bodyTid.toNat instTid.toNat stk sp.toNat)
      (fun (_, budget, ()) => budget.toNat) (fun JW hJW => by
       c0_done hJW (1#64, _, ()) mS2 ⟨(by show 1 ≤ capW.toNat; omega), (stk0.set 0
         bodyTid.toBitVec).set 1 instTid, (by simp [hstk0Len]), hmScr2, substContOk_init (by omega)
         (by rw [UInt32.toNat_toBitVec]; exact hbodyLt) hinstLt⟩)
      (fun JW (sp, budget, ()) mL ⟨hspLeCap, stk, hstkLen, hmL, hcont⟩ ih => ?_)
    clear hmScr2; (try dsimp only [Blocks.get]); refine wp_join0_same_unit
      (fun _ => by
        (try dsimp only [Blocks.get]); c0_hfast_nobound
        · have hz : sp.toNat = 0 := (by bv_omega); refine hQ 1#64 mL (Or.inr rfl)
            (cpcWork_restore_scratch32 h8capLe hremLe64 hstkLen hmL) fun _ =>
            ⟨qnr, bodyTid, bvars, hqLt, hinstLt, hqnr, hqar, hqge2,
              (by rw [htargsEq, List.length_map, List.length_range]),
             by rw [show bvars.length = nv by simp [bvars]], hbvarsNd,
             Array.getElem?_eq_getElem (by omega), fun k hk => ?_,
             hcont.2 fun j hj => absurd (hz ▸ hj) (Nat.not_lt_zero _)⟩
          rcases rawDagCtx_node_lookup hctx (hqchildLt k (by omega) (by omega)) with
            ⟨_, _, vnr, hvnr⟩
          have hbk : bvars.getD k (0, 0) = (vnr.a0.toNat, (targs.getD k 0).toNat) := by
            rw [list_getD_eq_getElem _ (0, 0) (by simp [bvars]; exact hk)]
            simp only [bvars, List.getElem_map, List.getElem_range]
            exact congrArg (·, targAt k) (hbvarOf k (by omega) hvnr)
          rcases hprevT k (by omega) with ⟨htLt, htSort, htCl⟩
          exact ⟨_, vnr, Array.getElem?_eq_getElem (by omega), hvnr, hqvarB k hk (by omega), hbk,
            htLt, htSort, htCl⟩
        · exact hret0 hstkLen hmL)
      (fun _ hJexit => ?_)
    c0_guard_t hspPosB, (hJexit); c0_guard_t hbudPosB, (hJexit)
    have hspPos : 0 < sp.toNat := by simpa [BitVec.ult] using hspPosB
    have hbudPos : 0 < budget.toNat := by simpa [BitVec.ult] using hbudPosB
    let sp1 : BitVec 64 := sp - (1 : Val i64); let bud1 : BitVec 64 := budget - (1 : Val i64)
    have hsp1Nat : sp1.toNat = sp.toNat - 1 := by
      change (sp - 1#64).toNat = _; rw [bv64_sub_toNat (by show 1 ≤ sp.toNat; omega)]; rfl
    have hbud1Nat : bud1.toNat = budget.toNat - 1 := by
      change (budget - 1#64).toNat = _; rw [bv64_sub_toNat (by show 1 ≤ budget.toNat; omega)]; rfl
    have h2sp1Lt : 2 * sp1.toNat + 1 < stk.length := by omega
    have hcont1 : SubstContOk d bvars bodyTid.toNat instTid.toNat stk (sp1.toNat + 1) :=
      (show sp.toNat = sp1.toNat + 1 by omega) ▸ hcont
    c0_refine wp_load_array32 hmL (i := 2 * sp1.toNat) (stk_even_addr scrBase sp1 (by omega))
      (by omega) ?_
    c0_refine wp_load_array32 hmL (i := 2 * sp1.toNat + 1) (stk_odd_addr scrBase sp1 (by omega))
      h2sp1Lt ?_; let uW := stk[2 * sp1.toNat]'(by omega); let wW := stk[2 * sp1.toNat + 1]'h2sp1Lt
    have huGetD : stk.getD (2 * sp1.toNat) 0#32 = uW := list_getD_eq_getElem stk 0#32 (by omega)
    have hwGetD : stk.getD (2 * sp1.toNat + 1) 0#32 = wW := list_getD_eq_getElem stk 0#32 h2sp1Lt
    have huLt : uW.toNat < p.nodes.size + c.nodesX.size := huGetD ▸ (hcont1.1 sp1.toNat
      (Nat.lt_succ_self _)).1
    have hwLt : wW.toNat < p.nodes.size + c.nodesX.size := hwGetD ▸ (hcont1.1 sp1.toNat
      (Nat.lt_succ_self _)).2; rcases cpcWorkRestFrame_dag hmL with ⟨RdagL, hmDagL⟩
    c0_refine wp_call_node_addr_ctx hAddr hctx hmDagL rfl rfl huLt rfl fun unr _ hunr hmUnr => ?_
    let rawU := rawNodeRec in0 cert uW.toNat
    have hunb := nodeRec_bounds_of_rawDagCtx hctx huLt hunr; dsimp only at hunb
    rcases hunb with ⟨_, _, _, _, hua0Eq, hua1Eq, _, huopEq, huarEq, _, _, huInl1B, huInl2B,
      huPoolB, _, _, huAppB⟩; rcases raw_op_ar_decode3 huopEq huarEq with ⟨_, huopIff, huarIff⟩
    iterate 2 (step_node_load rawU, hmUnr)
    let Psp : Tup Val [i64] → Mem 64 → Prop := fun (spNext, ()) mNext => spNext.toNat ≤ capW.toNat ∧
      ∃ stkNext : List (BitVec 32), stkNext.length = 2 * capW.toNat ∧ (array (t := i32) scrBase
        stkNext ⋆ Rscr) mNext ∧ SubstContOk d bvars bodyTid.toNat instTid.toNat stkNext spNext.toNat
    c0_refine LeanQbe.T.wp_join_group Psp
      (fun _ (spNext, ()) mNext hP => by
        (try dsimp only [Blocks.get])
        c0_done ih (spNext, bud1, ()) mNext (by dsimp only; omega) hP)
      (fun _ hJsp => ?_)
    c0_refine wp_call_is_var_sym_ctx hVar hctx hmDagL rfl rfl huLt rfl ?_
    c0_refine wp_jnz_split' (fun huVarB => ?_) (fun huNotVarB => ?_)
    · step_subst_var_branch d, in0, cert, mL, hmDagL, hctx, hRd32, hAddr, hret0, hJsp, qTid, qnr,
        hqa0Eq, hqchildLt, nv, hnvNat, bvarSym, hbvarOf, targAt, bvars, hbvarsNd, targsIdx,
        hstepBase4, hcertFit, htargsBnd, htargsEq, sp1, stk, hstkLen, hmL, hcont1, uW, wW, huGetD,
        hwGetD, huLt, hwLt, unr, hunr, rawU, hmUnr, hua0Eq, huVarB
    · have huNotVar : dagIsVarSymNodeB d uW.toNat = false :=
        Bool.eq_false_iff.mpr fun hv => absurd (hv ▸ bne_eq_false_iff_eq.mp huNotVarB) (by decide)
      peel_p_group Psp, hJsp, hJsp2
      c0_refine wp_join0_same (unr.ar = .symRef ∨ unr.ar = .inline0 ∨ unr.ar = .literal)
        (fun _ hleafAr => by
          (try dsimp only [Blocks.get]); c0_guard_f (hret0 hstkLen hmL), huwEqB
          have huwEq : uW = wW := bne_eq_false_iff_eq.mp huwEqB
          c0_done hJsp2 (sp1, ()) mL ⟨(by omega), stk, hstkLen, hmL, substContOk_pop hcont1 (by
            rw [huGetD, hwGetD, ← huwEq]; exact DagSubstRel.leafSame huLt hunr huNotVar hleafAr)⟩)
        (fun _ hJleaf => ?_)
      c0_jnz_or hJleaf, hB, (Or.inl ((huarIff .symRef).mp (of_decide_eq_true hB)))
      c0_jnz_or hJleaf, hB, (Or.inr (Or.inl ((huarIff .inline0).mp (of_decide_eq_true hB))))
      c0_jnz_or hJleaf, hB, (Or.inr (Or.inr ((huarIff .literal).mp (of_decide_eq_true hB))))
      c0_refine wp_call_node_addr_ctx hAddr hctx hmDagL rfl rfl hwLt rfl fun wnr _ hwnr hmWnr => ?_
      let rawW := rawNodeRec in0 cert wW.toNat
      have hwnb := nodeRec_bounds_of_rawDagCtx hctx hwLt hwnr; dsimp only at hwnb
      rcases hwnb with ⟨_, _, _, _, hwa0Eq, hwa1Eq, _, hwopEq, hwarEq, _, _, hwInl1B, hwInl2B,
        hwPoolB, _, _, hwAppB⟩; rcases raw_op_ar_decode3 hwopEq hwarEq with ⟨hwExact, _, _⟩
      c0_refine wp_call_spack_ctx hSpack hctx hmDagL rfl rfl hwLt rfl ?_
      step_node_load rawW, hmWnr; step_node_load rawU, hmUnr
      c0_guard_f (hret0 hstkLen hmL), hopArEqB
      have hwuOpAr : wnr.ar = unr.ar ∧ wnr.op = unr.op := (hwExact unr.op unr.ar).mp
        ((bne_eq_false_iff_eq.mp hopArEqB).trans (((raw_op_ar_decode3 huopEq huarEq).1 unr.op
        unr.ar).mpr ⟨rfl, rfl⟩)); c0_refine wp_call_spack_ctx hSpack hctx hmDagL rfl rfl huLt rfl ?_
      c0_guard_f (hret0 hstkLen hmL), hspWUeqB
      c0_refine wp_join0_same ((rawNodeSpack in0 cert wW.toNat >>> 32) = 4#64 →
        rawW.sort_id.toNat = rawU.sort_id.toNat) (fun _ harrWU => ?_) (fun _ hJarrWU => ?_)
      rotate_left
      { c0_refine wp_jnz_split' (fun _ => ?_) (fun hn4B => by
          c0_done hJarrWU fun h4 => absurd h4 (beq_eq_false_iff_ne.mp hn4B))
        step_node_load rawW, hmWnr; step_node_load rawU, hmUnr
        c0_guard_f (hret0 hstkLen hmL), hsidWUeqB
        c0_done hJarrWU fun _ => congrArg BitVec.toNat (bne_eq_false_iff_eq.mp hsidWUeqB) }
      (try dsimp only [Blocks.get])
      have hwuSort : d.nodeSortExt wW.toNat = d.nodeSortExt uW.toNat := rawNodeSpack_inj_of_sortInj
        hctx hsortInj hwLt huLt (bne_eq_false_iff_eq.mp hspWUeqB) harrWU
      peel_p_group Psp, hJsp2, hJspC1; c0_refine wp_jnz_split' (fun huar1B => ?_) (fun _ => ?_)
      · have huar1 : unr.ar = .inline1 := (huarIff .inline1).mp (of_decide_eq_true huar1B)
        have hwar1 : wnr.ar = .inline1 := hwuOpAr.1.trans huar1; step_node_load rawU, hmUnr
        step_node_load rawW, hmWnr; c0_guard_f (hret0 hstkLen hmL), ha1EqB
        c0_guard_f (hret0 hstkLen hmL), hsp1LtCapB
        have ha1EqUW : unr.a1 = wnr.a1 := UInt32.toBitVec_inj.mp (by
          rw [← hua1Eq, ← hwa1Eq]; exact bne_eq_false_iff_eq.mp ha1EqB)
        have hsp1LtCap : sp1.toNat < capW.toNat := by
          change BitVec.ule capW sp1 = false at hsp1LtCapB; simpa [BitVec.ule] using hsp1LtCapB
        step_subst_store_pair hctx, sp1.toNat, (stk_even_addr scrBase sp1 (by omega)), (stk_odd_addr
          scrBase sp1 (by omega)), rawU, hmUnr, rawW, hwLt, hstkLen, hmL, mL2, hmL2
        have hsp1Succ := bv64_add1_val_toNat (x := sp1) (by omega)
        c0_done hJspC1 (sp1 + (1 : Val i64), ()) mL2 ⟨(by rw [hsp1Succ]; omega), _,
          (by simp [hstkLen]), hmL2, substContOk_push1 hcont1 hsp1Succ (by omega) hua0Eq hwa0Eq
          (Nat.lt_trans (huInl1B huar1).1 huLt) (Nat.lt_trans (hwInl1B hwar1).1 hwLt)
            fun hch => by
              rw [huGetD, hwGetD]
              exact DagSubstRel.inline1 huLt hwLt hunr hwnr huNotVar huar1 hwar1 hwuOpAr.2 hwuSort
                ha1EqUW hch⟩
      · peel_p_group Psp, hJspC1, hJspC2; c0_refine wp_jnz_split' (fun huar2B => ?_) (fun _ => ?_)
        · step_subst_inline2_branch d, hctx, scrBase, capW, Psp, hJspC2, hret0, sp1, hstkLen, hmL,
            hcont1, huGetD, hwGetD, huLt, hwLt, unr, wnr, hunr, hwnr, huNotVar, rawU, hmUnr, rawW,
            hmWnr, hua0Eq, hua1Eq, hwa0Eq, hwa1Eq, huopIff, huarIff, huInl2B, hwInl2B, hwuOpAr,
            hwuSort, huar2B
        · peel_p_group Psp, hJspC2, hJspC3
          c0_refine wp_jnz_split' (fun huarAppB => ?_) (fun _ => ?_)
          · have huarA : unr.ar = .symApp := (huarIff .symApp).mp (of_decide_eq_true huarAppB)
            have hwarA : wnr.ar = .symApp := hwuOpAr.1.trans huarA
            rcases huAppB huarA with ⟨_, huGe2, huPoolLe, huAppCh⟩
            rcases hwAppB hwarA with ⟨_, _, hwPoolLe, hwAppCh⟩
            c0_refine wp_call_pool_base_ctx hPoolBase uW.toNat hctx hmDagL rfl rfl rfl ?_
            c0_refine wp_call_pool_base_ctx hPoolBase wW.toNat hctx hmDagL rfl rfl rfl ?_
            step_node_load rawU, hmUnr; step_node_load rawW, hmWnr
            c0_guard_f (hret0 hstkLen hmL), ha1EqB; step_node_load rawU, hmUnr
            c0_guard_f (hret0 hstkLen hmL), _hGe2B
            have ha1EqUW : unr.a1 = wnr.a1 := UInt32.toBitVec_inj.mp (by
              rw [← hua1Eq, ← hwa1Eq]; exact bne_eq_false_iff_eq.mp ha1EqB)
            have ha1Nat : unr.a1.toNat = wnr.a1.toNat := congrArg UInt32.toNat ha1EqUW
            have huPoolD : unr.a0.toNat + unr.a1.toNat ≤ (d.poolForNode uW.toNat).size := huPoolLe
            have hwPoolD : wnr.a0.toNat + unr.a1.toNat ≤ (d.poolForNode wW.toNat).size :=
              ha1Nat.symm ▸ hwPoolLe
            step_subst_pool0_eq d, hRd32, hctx, hmDagL, hret0, hstkLen, hmL, rawU, hmUnr, rawW,
              hmWnr, uW, wW, unr, wnr, hua0Eq, hwa0Eq, hsymUW
            step_subst_pool_loop d, hctx, hRd32, hret0, hJspC3, scrBase, Rscr, capW, stk, hstkLen,
              mL, hmL, sp1, hcont1, rawU, rawW, unr, wnr, uW, wW, huLt, hwLt, hua0Eq, hua1Eq,
              hwa0Eq, huPoolD, hwPoolD, 1, 1#32, rfl, (by omega), (subst_app_children_lt hctx huLt
              hwLt hunr hwnr huarA hwarA ha1EqUW huPoolD hwPoolD),
              (fun hbnds hargs => by
                rw [huGetD, hwGetD]
                exact DagSubstRel.symApp huLt hwLt hunr hwnr huNotVar huarA hwarA hwuOpAr.2 hwuSort
                  ha1EqUW huGe2 hsymUW hbnds hargs)
          · c0_guard_t huarPoolB, (hret0 hstkLen hmL); c0_guard_t huNotForB, (hret0 hstkLen hmL)
            c0_guard_t huNotExB, (hret0 hstkLen hmL)
            have huarP : unr.ar = .pooled := (huarIff .pooled).mp (of_decide_eq_true huarPoolB)
            have hwarP : wnr.ar = .pooled := hwuOpAr.1.trans huarP
            have huNotForall : unr.op ≠ NodeOp.forallOp.toUInt16 :=
              fun he => bne_iff_ne.mp huNotForB ((huopIff _).mpr he)
            have huNotExists : unr.op ≠ NodeOp.existsOp.toUInt16 :=
              fun he => bne_iff_ne.mp huNotExB ((huopIff _).mpr he)
            rcases huPoolB huarP with ⟨huPoolLe, huPCases⟩
            rcases hwPoolB hwarP with ⟨hwPoolLe, hwPCases⟩
            c0_refine wp_call_pool_base_ctx hPoolBase uW.toNat hctx hmDagL rfl rfl rfl ?_
            c0_refine wp_call_pool_base_ctx hPoolBase wW.toNat hctx hmDagL rfl rfl rfl ?_
            step_node_load rawU, hmUnr; step_node_load rawW, hmWnr
            c0_guard_f (hret0 hstkLen hmL), ha1EqB
            have ha1EqUW : unr.a1 = wnr.a1 := UInt32.toBitVec_inj.mp (by
              rw [← hua1Eq, ← hwa1Eq]; exact bne_eq_false_iff_eq.mp ha1EqB)
            have ha1Nat : unr.a1.toNat = wnr.a1.toNat := congrArg UInt32.toNat ha1EqUW
            have huPoolD : unr.a0.toNat + unr.a1.toNat ≤ (d.poolForNode uW.toNat).size := huPoolLe
            have hwPoolD : wnr.a0.toNat + unr.a1.toNat ≤ (d.poolForNode wW.toNat).size :=
              ha1Nat.symm ▸ hwPoolLe
            let startK : Nat := if unr.op == NodeOp.dtUpdater.toUInt16 then 1 else 0
            c0_refine wp_join_same (ts := [i32])
              (fun (sciW, ()) => sciW.toNat = startK ∧ startK ≤ unr.a1.toNat ∧
                (unr.op = NodeOp.dtUpdater.toUInt16 → (d.poolForNode uW.toNat)[unr.a0.toNat]? =
                  (d.poolForNode wW.toNat)[wnr.a0.toNat]?))
              (fun _ (sciW, ()) ⟨hsciVal, hskLeA1, hupdSym⟩ => ?_) (fun _ hJsci => by
                c0_refine wp_jnz_split' (fun huUpdB => ?_) (fun huNotUpdB => ?_)
                · have huopU : unr.op = NodeOp.dtUpdater.toUInt16 := (huopIff _).mp
                    (of_decide_eq_true huUpdB)
                  have ha13 : unr.a1.toNat = 3 := huPCases.elim (fun h => h.2.2.1) (fun h => absurd
                    huopU h.1)
                  step_subst_pool0_eq d, hRd32, hctx, hmDagL, hret0, hstkLen, hmL, rawU, hmUnr,
                    rawW, hmWnr, uW, wW, unr, wnr, hua0Eq, hwa0Eq, hselUW
                  have hsk1 : startK = 1 := by simp [startK, huopU]
                  c0_done hJsci (1#32, ()) ⟨hsk1.symm, (by omega), fun _ => hselUW⟩
                · have huopNU : unr.op ≠ NodeOp.dtUpdater.toUInt16 :=
                    fun he => of_decide_eq_false huNotUpdB ((huopIff _).mpr he)
                  have hsk0 : startK = 0 := by
                    simp [startK, Bool.eq_false_iff.mpr fun h => huopNU (beq_iff_eq.mp h)]
                  c0_done hJsci (0#32, ()) ⟨hsk0.symm, (by omega), fun h => absurd h huopNU⟩)
            (try dsimp only [Blocks.get])
            step_subst_pool_loop d, hctx, hRd32, hret0, hJspC3, scrBase, Rscr, capW, stk, hstkLen,
              mL, hmL, sp1, hcont1, rawU, rawW, unr, wnr, uW, wW, huLt, hwLt, hua0Eq, hua1Eq,
              hwa0Eq, huPoolD, hwPoolD, startK, sciW, hsciVal, hskLeA1, (subst_pooled_children_lt
              hctx huLt hwLt hunr hwnr huarP hwarP hwuOpAr.2 ha1EqUW huPoolD hwPoolD),
              (fun hbnds hchs => by
                rw [huGetD, hwGetD]
                exact DagSubstRel.pooled huLt hwLt hunr hwnr huNotVar huarP hwarP huNotForall
                  huNotExists hwuOpAr.2 hwuSort ha1EqUW hupdSym hbnds hchs)
#assert_std3 cpc_check_subst_iter_wp
end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules
