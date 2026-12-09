/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.DagProj
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.RulesSubMeta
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
# Cutsat Justification, SubDispatch, Rule Dispatch, & Extended Pass-2 Replay WP Proofs
  (`Cpc.CheckCore.Proofs.Sub.LiaReplay`)

FrameCalc WP soundness proofs (`<= std3`, `set_option framecalc.check true`, `0` `maxHeartbeats`
overrides) for:
1. `cpc_justify_lia_cutsat_hyp_wp` (`cpcJustifyLiaCutsatHypSpec`)
2. `cpc_check_sub_art_wp` (`cpcCheckSubArtSpec`, fail-closed `0x0088` closing `S4-03`)
3. `cpc_check_sub_dispatch_wp` (`cpcCheckSubDispatchSpec`)
4. `cpc_dispatch_rule_wp` (`cpcDispatchRuleModeSpec RawCheckCoreRuleOk`)
5. `cpc_replay_one_step_ext_wp` (`cpcReplayOneStepExtSpec R`, parametric in `R`)
6. `cpc_replay_loop_ext_wp` (`cpcReplayLoopExtSpec R`, parametric in `R`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32 LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.GrindCheckers
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Replay LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC

/-! ## 1. Shared Separation, DAG Node, & BitVec Helpers -/

private theorem wp_jnz_err {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {cond : Arg Val .bool} {rv : Arg Val i64} {eF : Expr Val Cont [i64]} (herr : Q (rv.val, ()) m)
    (hf : cond.val = false → wp Γ Q X eF m) : wp Γ Q X (.jnz cond (.ret (rv, ())) eF) m :=
  wp_jnz_split' (fun _ => by rw [wp_ret]; exact herr) hf

private theorem wp_load_u32_arr {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (i : Nat) {xs : List (BitVec 32)} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hi : i < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 (i32.bytes * i)) (hk : wp Γ Q X (k (xs[i]'hi)) m) :
    wp Γ Q X (.load i32 a k) m :=
  FC.C0Stepper.wp_load_of Γ Q X i32 a k m (xs[i]'hi)
    (ha ▸ loadVal_array (t := i32) (by decide) hi hm) hk

private theorem wp_store_u32_arr {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (i : Nat) {xs : List (BitVec 32)} {R : Mem 64 → Prop}
    {v : Arg Val i32} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hi : i < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 (i32.bytes * i))
    (hcont : ∀ m', (array (t := i32) base (xs.set i v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store v a cont) m := by
  rw [wp_store]; exact store_array_step base i v.val (by decide) hi hm ha hcont

private theorem bv64_sub1_toNat {x : Val i64} (hx : 0 < x.toNat) :
    (x - (1 : Val i64)).toNat = x.toNat - 1 := by
  change (x - 1#64).toNat = x.toNat - 1
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
    (by rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; exact hx))]; rfl

private theorem cpcWorkAt_eq_loc (workPtr : BitVec 64) (wl : WorkLayout) (remScr : Nat)
    (ws : CpcWork) :
    CpcWork.At workPtr wl remScr ws =
      (bytes workPtr ws.state.toBytes ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
        region (workPtr + BitVec.ofNat 64 wl.scratchOff) remScr) := by
  funext m; apply propext
  dsimp only [CpcWork.At, Ws.Schema.At, Ws.At, Ws.Schema.toSetLens, SetLens.toStateLens,
    cpcWorkSchema, List.map, Ws.sepL, Ws.Store.get, CpcWork.state, CpcWork.fact,
    CpcWork.scope, CpcWork.mark]
  constructor <;> intro hm <;> framecalc using hm

private theorem cpcWork_state_sep {in0Ptr certPtr workPtr : BitVec 64}
    {in0 cert : List UInt8} {wl : WorkLayout} {rem : Nat}
    {ws : CpcWork} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl rem ws ⋆ F) m) :
    ∃ R : Mem 64 → Prop, (bytes workPtr ws.state.toBytes ⋆ R) m := by
  rw [cpcWorkAt_eq_loc] at hm; exact ⟨_, by framecalc using hm⟩

private theorem cpcWork_fact_sep {in0Ptr certPtr workPtr : BitVec 64}
    {in0 cert : List UInt8} {wl : WorkLayout} {rem : Nat}
    {ws : CpcWork} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl rem ws ⋆ F) m) :
    ∃ R : Mem 64 → Prop,
      (array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆ R) m := by
  rw [cpcWorkAt_eq_loc] at hm; exact ⟨_, by framecalc using hm⟩

private theorem nodeRec?_some_of_lt {p : Prob} {c : Cert} {nid : Nat}
    (_hp : p.nodes.size = p.header.nNodes.toNat) (_hc : c.nodesX.size = c.header.nNodesX.toNat)
    (h : nid < (⟨p, c⟩ : DagView).nNodes) :
    ∃ nr : NodeRec, (⟨p, c⟩ : DagView).nodeRec? nid = some nr := by
  dsimp only [DagView.nNodes] at h; unfold DagView.nodeRec?
  dsimp only; by_cases hlt : nid < p.nodes.size
  · exact ⟨p.nodes[nid], by simp [hlt]⟩
  · have hltX : nid - p.nodes.size < c.nodesX.size := by omega
    exact ⟨c.nodesX[nid - p.nodes.size], by simp [hlt, hltX]⟩

private theorem u16_eq_of_bv32 {u v : UInt16}
    (h : BitVec.ofNat 32 u.toNat = BitVec.ofNat 32 v.toNat) : u = v := by
  have hu : u.toNat < 2 ^ 16 := u.toBitVec.isLt; have hv : v.toNat < 2 ^ 16 := v.toBitVec.isLt
  apply UInt16.toNat_inj.mp; have h2 := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hu (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_trans hv (by decide))] at h2

private theorem ar_eq_of_bv32 {ar want : ArityCode}
    (h : BitVec.ofNat 32 ar.toUInt16.toNat = BitVec.ofNat 32 want.toUInt16.toNat) : ar = want := by
  have h2 := congrArg BitVec.toNat h
  cases hca : ar <;> cases hcw : want <;> simp [hca, hcw, ArityCode.toUInt16] at h2 ⊢

private theorem rawResolvePrems?_mem_of_mem {stepIdx : Nat} {fw : List (BitVec 32)}
    (hstepLe : stepIdx ≤ fw.length) :
    ∀ {prems : List FactId} {premTerms : List TermId} {pf : FactId},
      rawResolvePrems? stepIdx (decodeRawFacts fw stepIdx) prems = some premTerms → pf ∈ prems →
      ∃ (hpfLt : pf.toNat < fw.length),
        pf.toNat < stepIdx ∧ UInt32.ofBitVec (fw[pf.toNat]'hpfLt) ∈ premTerms
  | [], _, _, _, hmem => nomatch hmem
  | q :: rest, premTerms, pf, hres, hmem => by
    unfold rawResolvePrems? at hres; by_cases hqLt : q.toNat < stepIdx
    · simp only [hqLt, ↓reduceIte] at hres
      have hqF : q.toNat < fw.length := Nat.lt_of_lt_of_le hqLt hstepLe
      rw [decodeRawFacts_getElem? fw stepIdx q.toNat hqLt] at hres
      have hgd : fw.getD q.toNat 0xFFFFFFFF#32 = fw[q.toNat]'hqF := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hqF, Option.getD_some]
      rw [hgd] at hres; by_cases hnone : fw[q.toNat]'hqF = 0xFFFFFFFF#32
      · simp [hnone] at hres
      · simp only [hnone, ↓reduceIte] at hres
        cases htail : rawResolvePrems? stepIdx (decodeRawFacts fw stepIdx) rest with
        | none => simp [htail] at hres
        | some tids =>
          simp only [htail, Option.some.injEq] at hres; subst hres
          rcases List.mem_cons.mp hmem with rfl | hrest
          · exact ⟨hqF, hqLt, List.mem_cons_self ..⟩
          · rcases rawResolvePrems?_mem_of_mem hstepLe htail hrest with ⟨h1, h2, h3⟩
            exact ⟨h1, h2, List.mem_cons_of_mem _ h3⟩
    · simp [hqLt] at hres

private theorem or_node_inline2_props {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {cur : BitVec 32} {P : Nat → Prop}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hcur : cur.toNat < (⟨p, c⟩ : DagView).nNodes)
    (hop : ((rawNodeRec in0 cert cur.toNat).op_ar &&& 0xFFFF#32) = 10#32)
    (har : ((rawNodeRec in0 cert cur.toNat).op_ar >>> 16) = 2#32) :
    let d : DagView := ⟨p, c⟩; let nr := rawNodeRec in0 cert cur.toNat
    nr.a0.toNat < d.nNodes ∧ nr.a1.toNat < d.nNodes ∧
    (P nr.a0.toNat → DagOrHasDisjunct d P cur.toNat) ∧
    (DagOrHasDisjunct d P nr.a1.toNat → DagOrHasDisjunct d P cur.toNat) := by
  dsimp only; have hinv := rawDagCtx_inv hctx
  rcases nodeRec?_some_of_lt hinv.2.2.2.2.2.2.1 hinv.2.2.2.2.2.2.2.2.2.2.2.2.1 hcur with
    ⟨wnr, hwnr⟩
  rcases nodeRec_bounds_of_rawDagCtx hctx hcur hwnr with
    ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopEq, harEq, _, _, _, hIn2, _⟩
  have hwnrOp : wnr.op = NodeOp.or.toUInt16 := u16_eq_of_bv32 (by rw [← hopEq, hop]; rfl)
  have hwnrAr : wnr.ar = .inline2 := ar_eq_of_bv32 (by rw [← harEq, har]; rfl)
  rcases hIn2 hwnrAr with ⟨hbad, _⟩ | ⟨_, ha0Lt, ha1Lt⟩
  · rw [hwnrOp] at hbad; cases hbad
  rw [show (rawNodeRec in0 cert cur.toNat).a0.toNat = wnr.a0.toNat by
        rw [ha0Eq, UInt32.toNat_toBitVec],
      show (rawNodeRec in0 cert cur.toNat).a1.toNat = wnr.a1.toNat by
        rw [ha1Eq, UInt32.toNat_toBitVec]]
  exact ⟨Nat.lt_trans ha0Lt hcur, Nat.lt_trans ha1Lt hcur,
    fun hP => .inline2Left hcur hwnr hwnrOp hwnrAr (Nat.lt_trans ha0Lt hcur) hP,
    fun hT => .inline2Right hcur hwnr hwnrOp hwnrAr hT⟩

private theorem wp_pool_or_rd_u32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {cur k : BitVec 32} {P : Nat → Prop}
    {aPbase aIdx : Arg Val i64} {cont : Tup Val [i32] → Expr Val Cont rs} {R : Mem 64 → Prop}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hcur : cur.toNat < (⟨p, c⟩ : DagView).nNodes)
    (hop : ((rawNodeRec in0 cert cur.toNat).op_ar &&& 0xFFFF#32) = 10#32)
    (har : ((rawNodeRec in0 cert cur.toNat).op_ar >>> 16) = 3#32)
    (hk : k.toNat < (rawNodeRec in0 cert cur.toNat).a1.toNat)
    (hpbase : aPbase.val = rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤
      cur.toNat)) in0Ptr certPtr in0 cert)
    (haIdx : aIdx.val.toNat = (rawNodeRec in0 cert cur.toNat).a0.toNat + k.toNat)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (hcont : ∀ lk : BitVec 32, lk.toNat < (⟨p, c⟩ : DagView).nNodes →
      (P lk.toNat → DagOrHasDisjunct ⟨p, c⟩ P cur.toNat) → wp Γ Q X (cont (lk, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) "cpc_rd_u32" (aPbase, aIdx, ()) cont) m := by
  rcases rawDagCtx_inv hctx with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _, _, _, _, _, hnC, _⟩
  rcases nodeRec?_some_of_lt hnP hnC hcur with ⟨wnr, hwnr⟩
  rcases nodeRec_bounds_of_rawDagCtx hctx hcur hwnr with
    ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopEq, harEq, _, _, _, _, hPool, _⟩
  have hwnrOp : wnr.op = NodeOp.or.toUInt16 := u16_eq_of_bv32 (by rw [← hopEq, hop]; rfl)
  have hwnrAr : wnr.ar = .pooled := ar_eq_of_bv32 (by rw [← harEq, har]; rfl)
  rcases hPool hwnrAr with ⟨_, ⟨hbad, _⟩ | ⟨_, _, hchildLt⟩⟩
  · rw [hwnrOp] at hbad; cases hbad
  rw [show (rawNodeRec in0 cert cur.toNat).a1.toNat = wnr.a1.toNat by
        rw [ha1Eq, UInt32.toNat_toBitVec]] at hk
  rw [show (rawNodeRec in0 cert cur.toNat).a0.toNat = wnr.a0.toNat by
        rw [ha0Eq, UInt32.toNat_toBitVec]] at haIdx
  have hidxLt : wnr.a0.toNat + k.toNat < ((⟨p, c⟩ : DagView).poolForNode cur.toNat).size := by omega
  have hchildCur : (((⟨p, c⟩ : DagView).poolForNode cur.toNat)[wnr.a0.toNat + k.toNat]'hidxLt).toNat
      < (⟨p, c⟩ : DagView).nNodes := Nat.lt_trans (hchildLt k.toNat hk hidxLt) hcur
  apply wp_call_of_spec; dsimp only [vals]; apply hRd32
  by_cases hge : (probHdrAt in0).toWire.nNodes.toNat ≤ cur.toNat
  · have hnotLt : ¬ cur.toNat < p.nodes.size := by rw [hnP, hpHdr]; omega
    simp only [DagView.poolForNode, hnotLt, ↓reduceIte] at hidxLt hchildCur
    rcases cert_poolX_eq_u32AtBytes hctx.2.2.1 hidxLt with ⟨hmod4, hbnd, hword⟩
    have hdagC := hctx.1.2.2; simp only [↓reduceIte] at hdagC
    refine ⟨certPtr, cert, c.header.layout.poolXOff / 4, bytes in0Ptr in0 ⋆ R,
      by simp only [hpbase, decide_eq_true hge, rawLocalPoolBase, ↓reduceIte, ← hcHdr]
         congr 2; omega,
      hdagC.2.1, by rw [haIdx]; omega, sep_cast hm (by ac_rfl), ?_⟩
    have hlkNat : (BitVec.ofNat 32
        (u32AtBytes cert (c.header.layout.poolXOff / 4 + aIdx.val.toNat))).toNat =
        (c.poolX[wnr.a0.toNat + k.toNat]'hidxLt).toNat := by
      rw [hword, ← haIdx, UInt32.toNat_ofNat', BitVec.toNat_ofNat]
    exact hcont _ (hlkNat ▸ hchildCur) fun hP =>
      .pooled (lk := c.poolX[wnr.a0.toNat + k.toNat]'hidxLt) hcur hwnr hwnrOp hwnrAr hk
        (by simp only [DagView.poolForNode, hnotLt, ↓reduceIte, Array.getElem?_eq_getElem hidxLt])
        hchildCur (hlkNat ▸ hP)
  · have hltP : cur.toNat < p.nodes.size := by rw [hnP, hpHdr]; omega
    simp only [DagView.poolForNode, hltP, ↓reduceIte] at hidxLt hchildCur
    rcases prob_pool_eq_u32AtBytes hctx.2.1 hidxLt with ⟨hmod4, hbnd, hword⟩
    refine ⟨in0Ptr, in0, p.header.layout.poolOff / 4, bytes certPtr cert ⋆ R,
      by rw [hpbase, decide_eq_false hge, rawLocalPoolBase, ite_eq_right Bool.false_ne_true,
           ← hpHdr]; congr 2; omega,
      hctx.1.2.1, by rw [haIdx]; omega, sep_cast hm (by ac_rfl), ?_⟩
    have hlkNat : (BitVec.ofNat 32
        (u32AtBytes in0 (p.header.layout.poolOff / 4 + aIdx.val.toNat))).toNat =
        (p.pool[wnr.a0.toNat + k.toNat]'hidxLt).toNat := by
      rw [hword, ← haIdx, UInt32.toNat_ofNat', BitVec.toNat_ofNat]
    exact hcont _ (hlkNat ▸ hchildCur) fun hP =>
      .pooled (lk := p.pool[wnr.a0.toNat + k.toNat]'hidxLt) hcur hwnr hwnrOp hwnrAr hk
        (by simp only [DagView.poolForNode, hltP, ↓reduceIte, Array.getElem?_eq_getElem hidxLt])
        hchildCur (hlkNat ▸ hP)

/-! ## 2. `cpc_justify_lia_cutsat_hyp` & `cpc_check_sub_art` WP Soundness -/

private theorem cutsat_tags_props {nVars : BitVec 64} (hn : nVars.toNat ≤ 65536) :
    let tagPos := nVars <<< (32 : Nat)
    let tagNeg := 1#64 ||| (nVars <<< (32 : Nat))
    ((tagPos &&& 1#64) != 0#64) = false ∧ (tagPos >>> 32).toNat = nVars.toNat ∧
    ((tagNeg &&& 1#64) != 0#64) = true ∧ (tagNeg >>> 32).toNat = nVars.toNat := by
  dsimp only
  have hshl : (nVars <<< (32 : Nat)).toNat = nVars.toNat * 2 ^ 32 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have hand0 : ((nVars <<< (32 : Nat)) &&& 1#64) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i _; simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases hi0 : i = 0
    · subst hi0; rw [BitVec.getLsbD_shiftLeft]; simp
    · have hf : (1#64 : BitVec 64).getLsbD i = false := by
        rw [BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le (show (1 : Nat) < 2 ^ 1 by decide)
            (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hf, Bool.and_false]
  have horEq : 1#64 ||| (nVars <<< (32 : Nat)) = (nVars <<< (32 : Nat)) + 1#64 := by
    rw [BitVec.or_comm, ← BitVec.add_eq_or_of_and_eq_zero _ _ hand0]
  have horNat : (1#64 ||| (nVars <<< (32 : Nat))).toNat = nVars.toNat * 2 ^ 32 + 1 := by
    rw [horEq, BitVec.toNat_add, hshl, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hand1 : ((1#64 ||| (nVars <<< (32 : Nat))) &&& 1#64) = 1#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, horNat]; change (nVars.toNat * 2 ^ 32 + 1) &&& (2 ^ 1 - 1) = 1
    rw [Nat.and_two_pow_sub_one_eq_mod]; omega
  refine ⟨by rw [hand0]; rfl, ?_, by rw [hand1]; rfl, ?_⟩
  · rw [BitVec.toNat_ushiftRight, hshl, Nat.shiftRight_eq_div_pow]; omega
  · rw [BitVec.toNat_ushiftRight, horNat, Nat.shiftRight_eq_div_pow]; omega

public theorem cpc_justify_lia_cutsat_hyp_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hMatch : Γ.Has "cpc_match_lia_cutsat_atom" cpcMatchLiaCutsatAtomSpec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec) :
    ∀ xs m Q X, cpcJustifyLiaCutsatHypSpec xs m Q X →
      Func.wp Γ cpc_justify_lia_cutsat_hyp_body xs m Q X := by
  rintro ⟨workPtr, stepPtr, vmapPtr, nVars, hypPtr, scratchPtr, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms,
     vmapOff, hypOff, hypWs, h, scrLen, F,
     hstepPtr, hact, hnVarsGe1, hnVarsLe, hauxLeVmap, hvmapPtr, hvmapBnd,
     hhypPtr, hhypLen, hhypBnd, hhypBytes, hparseH,
     hscrPtr, hscrLen, hscrMin, hm, hQ⟩
  rcases hact with ⟨hctx, hworkFit, hwlLe, hstEq, hfactLen, _, _, _, hstepLt, hsAt,
    hposEnc, _, hconclLt, hresPrems⟩
  have hinv := rawDagCtx_inv hctx; have hdag := hctx.1
  have hdagC := hdag.2.2; simp only [↓reduceIte] at hdagC
  have hcertFit : certPtr.toNat + cert.length < 2 ^ 64 := hdagC.2.1
  have htotN32 : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32 := by
    have ht := hdagC.2.2.2.2; rw [← hinv.2.2.1, ← hinv.2.2.2.1] at ht
    exact Nat.lt_trans ht (by decide)
  have htotEq : p.header.nNodes.toNat + c.header.nNodesX.toNat = (⟨p, c⟩ : DagView).nNodes := by
    dsimp [DagView.nNodes]; rw [hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hwp := workLayout_props p.header.nNodes.toNat c.header htotN32
  have hstepLeFact : stepIdx ≤ ws.fact.length := by
    rw [hfactLen]; exact Nat.le_trans (Nat.le_of_lt hstepLt) hwp.2.2.2.2.1
  have hstepLtA : stepIdx < c.steps.size := by
    rw [hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hstepLt
  have hsEq : c.steps[stepIdx]'hstepLtA = s :=
    Option.some.inj ((Array.getElem?_eq_getElem hstepLtA).symm.trans hsAt)
  have hdrop : c.steps.toList.drop stepIdx = s :: c.steps.toList.drop (stepIdx + 1) := by
    have hltL : stepIdx < c.steps.toList.length := by simpa using hstepLtA
    simpa [hsEq, Array.getElem_toList] using List.drop_eq_getElem_cons hltL
  have hposEncCons := hposEnc; rw [hdrop] at hposEncCons
  rcases cert_step_at_pos_of_decodeCert hctx.2.2.1 hdrop hposEncCons with
    ⟨_, _, hsPremSz, _, hstep4, hstepBnd, hnextLe, hhdrMatch, hpremAt, _, _⟩
  let stepOff := c.header.layout.stepOff; let sh := stepHdrAt cert (stepOff + 4 * pos)
  rcases stepHdr_fields_of_toWire (sh := sh) hhdrMatch with ⟨_, _, _, hconclW, hnPremW, _⟩
  have hnPremEq : sh.n_prem.toNat = s.header.nPrem.toNat := by rw [hnPremW]; rfl
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let MemInv : Mem 64 → Prop := bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
    CpcWork.At workPtr wl scrLen ws ⋆ F
  have hret0 : ∀ m', MemInv m' → Q (0#64, ()) m' := fun m' hm' =>
    hQ 0#64 m' (Or.inl rfl) hm' (fun h => absurd h (by decide))
  have hstIn0 : ws.state.in0_ptr = in0Ptr := by rw [hstEq]; rfl
  have hstCert : ws.state.cert_ptr = certPtr := by rw [hstEq]; rfl
  have hstFact : ws.state.fact_off = BitVec.ofNat 64 wl.factOff := by rw [hstEq]; rfl
  have hstTotN : ws.state.total_nodes.toNat = (⟨p, c⟩ : DagView).nNodes := by
    rw [hstEq]; dsimp only [mkExpectedCpcState]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htotN32, htotEq]
  have hscrLe : wl.scratchOff ≤ workLen.toNat := Nat.le_trans hwp.2.2.2.2.2.2.2.2.2.2.2.1 hwlLe
  have hscrPtrNat : scratchPtr.toNat = workPtr.toNat + wl.scratchOff := by
    rw [hscrPtr, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rcases cutsat_tags_props hnVarsLe with ⟨htagPosNeg, htagPosNv, htagNegNeg, htagNegNv⟩
  have hCallAtom : ∀ {tid : BitVec 32} {tag : BitVec 64} {neg : Bool} {ml : Mem 64}
      {aTid : Arg Val i32} {aTag : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont [i64]},
      aTid.val = tid → aTag.val = tag → tid.toNat < (⟨p, c⟩ : DagView).nNodes →
      ((tag &&& 1#64) != 0#64) = neg → (tag >>> 32).toNat = nVars.toNat → MemInv ml →
      (∀ (rc : BitVec 64) (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) → MemInv m' →
        (rc = 1#64 → DagAtomImpliesCutsatHyp ⟨p, c⟩
          (auxVmapTids (cert.drop vmapOff) 1 nVars.toNat) neg tid.toNat h) →
        wp Γ Q X (k (rc, ())) m') →
      wp Γ Q X (.call (as := [i64, i32, i64, i64, i64, i64]) "cpc_match_lia_cutsat_atom"
        (Arg.var workPtr, aTid, aTag, Arg.var vmapPtr, Arg.var hypPtr,
         Arg.var scratchPtr, ()) k) ml := by
    intro tid tag neg ml aTid aTag k haT haG htidLt hnegEq hnvEq hml hk
    apply wp_call_of_spec; dsimp only [vals]; rw [haT, haG]; dsimp only [Arg.val]; apply hMatch
    have hmSplit : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr ws.state.toBytes ⋆
        region scratchPtr scrLen ⋆
        (array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
         array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
         array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆ F)) ml :=
      sep_cast hml (by dsimp only [MemInv, wl]; rw [cpcWorkAt_eq_loc, ← hscrPtr]; ac_rfl)
    refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
      allSorts, allSyms, allNodes, ws.state, vmapOff, hypOff, hypWs, h, scrLen, _,
      hctx, hworkFit, hstEq, by rw [hnvEq]; exact hnVarsGe1, by rw [hnvEq]; exact hnVarsLe,
      htidLt, hauxLeVmap, hvmapPtr, by rw [hnvEq]; exact hvmapBnd, hhypPtr, hhypLen, hhypBnd,
      hhypBytes, by rw [hnvEq]; exact hparseH,
      by dsimp only [Val, i64, wl] at hworkFit hscrPtrNat hscrLe ⊢; omega,
      by rw [hnvEq]; exact hscrMin,
      by dsimp only [Val, i64, wl] at hworkFit hscrPtrNat hscrLe hscrLen ⊢; omega,
      hmSplit, fun rc m' hrc01 hm' hrcOk => ?_⟩
    have hmFold : MemInv m' :=
      sep_cast hm' (by dsimp only [MemInv, wl]; rw [cpcWorkAt_eq_loc, ← hscrPtr]; ac_rfl)
    exact hk rc m' hrc01 hmFold fun h1 => by simpa only [hnegEq, hnvEq] using hrcOk h1
  obtain ⟨Rst0, hmSt0⟩ := cpcWork_state_sep hm
  have hmCert0 : (bytes certPtr cert ⋆
      (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl scrLen ws ⋆ F)) m := sep_cast hm (by ac_rfl)
  have hmSh0 := bytes_focus_stepHdr (off := stepOff + 4 * pos) (by omega) (by omega) hmCert0
  unfold Func.wp cpc_justify_lia_cutsat_hyp_body; refine wp_load_state_0 hmSt0 rfl ?_; c0_hstraight
  refine wp_load_state_u64 16 hmSt0 (congrArg (_ + ·) rfl) (by decide) ws.state.slice_cert_ptr ?_
  c0_hstraight; refine wp_load_bytes_off 4 rfl (by decide) hmSh0 (congrArg (· + 4#64) hstepPtr)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_concl ?_
  c0_hstraight; refine wp_load_bytes_off 8 rfl (by decide) hmSh0 (congrArg (· + 8#64) hstepPtr)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_n_prem ?_
  c0_hstraight
  refine wp_load_state_u64 48 hmSt0 (congrArg (_ + ·) rfl) (by decide) ws.state.slice_fact_off ?_
  c0_hstraight; rw [hstIn0, hstCert, hstFact]
  refine wp_loop_inv (ts := [i32])
    (fun (pIdx, ()) ml => pIdx.toNat ≤ sh.n_prem.toNat ∧ MemInv ml)
    (fun (pIdx, ()) _ => sh.n_prem.toNat - pIdx.toNat)
    (fun _ hJloop => by c0_hfast_nogrp_nobound; exact hJloop (0#32, ()) m ⟨Nat.zero_le _, hm⟩)
    (fun _ ⟨pIdx, ⟨⟩⟩ mAfterP ⟨hpLe, hmAfterP⟩ ihP => ?_)
  dsimp only [Blocks.get_here]; c0_hstraight; refine wp_jnz_split' (fun hpLtB => ?_) (fun _ => ?_)
  · have hpLt : pIdx.toNat < sh.n_prem.toNat := by
      dsimp only [Arg.val] at hpLtB; simpa [BitVec.ult] using hpLtB
    have hpLtSz : pIdx.toNat < s.prems.size := by omega
    c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
    have h4pNat : ((4 : Val i64) + BitVec.setWidth 64 pIdx).toNat = 4 + pIdx.toNat := by
      change (4#64 + BitVec.setWidth 64 pIdx).toNat = _; have := pIdx.isLt
      rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl,
        bv32_setWidth64_toNat, Nat.mod_eq_of_lt (by omega)]
    have hmCertL : (bytes certPtr cert ⋆
        (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl scrLen ws ⋆ F)) mAfterP :=
      sep_cast hmAfterP (by dsimp only [MemInv, wl]; ac_rfl)
    refine ⟨certPtr, cert, stepOff / 4 + pos, _,
      by rw [hstepPtr]; congr 1; congr 1; omega, hcertFit,
      by rw [h4pNat]; omega, hmCertL, ?_⟩
    rw [h4pNat]
    let pid := BitVec.ofNat 32 (u32AtBytes cert (stepOff / 4 + pos + (4 + pIdx.toNat)))
    have hpidEq : UInt32.ofBitVec pid = s.prems[pIdx.toNat]'hpLtSz := by
      rw [hpremAt pIdx.toNat hpLtSz, show stepOff / 4 + pos + 4 + pIdx.toNat =
        stepOff / 4 + pos + (4 + pIdx.toNat) by omega]
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_ofBitVec, UInt32.toNat_ofNat', BitVec.toNat_ofNat]
    have hpidMem : UInt32.ofBitVec pid ∈ s.prems.toList := by
      rw [hpidEq]; exact Array.mem_toList_iff.mpr (Array.getElem_mem hpLtSz)
    rcases rawResolvePrems?_mem_of_mem hstepLeFact hresPrems hpidMem with
      ⟨hpidLtF, _, hftidMem⟩
    obtain ⟨RfactL, hmFactL⟩ := cpcWork_fact_sep hmAfterP
    obtain ⟨RstL, hmStL⟩ := cpcWork_state_sep hmAfterP; c0_hstraight
    refine wp_load_u32_arr _ pid.toNat hpidLtF hmFactL
      (by dsimp only [Arg.val]; exact u32_idx_addr _ pid) ?_
    have hp1Nat : (pIdx + (1 : Val i32)).toNat = pIdx.toNat + 1 := by
      change (pIdx + 1#32).toNat = _; have := sh.n_prem.isLt
      rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    refine wp_join_group (fun _ mNext => MemInv mNext)
      (fun _ ⟨⟩ mNext hmNext => by
        dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
        exact ihP (pIdx + (1 : Val i32), ()) mNext (by dsimp only; omega) ⟨by omega, hmNext⟩)
      (fun _ hJcontP => ?_)
    c0_hstraight; refine wp_load_state_u32 108 hmStL (congrArg (_ + ·) rfl) (by decide)
      ws.state.slice_total_nodes ?_
    c0_hstraight; refine wp_jnz_split' (fun hftLtB => ?_)
      (fun _ => by c0_hfast_nogrp_nobound; exact hJcontP () mAfterP hmAfterP)
    have hftLt : (ws.fact[pid.toNat]'hpidLtF).toNat < (⟨p, c⟩ : DagView).nNodes := by
      rw [← hstTotN]; dsimp only [Arg.val] at hftLtB; simpa [BitVec.ult] using hftLtB
    refine hCallAtom rfl (show _ = nVars <<< (32 : Nat) from rfl) hftLt htagPosNeg htagPosNv
      hmAfterP fun rc m1 _ hm1 hrcOk => ?_
    c0_hstraight; refine wp_jnz_split'
      (fun hrc1B => by
        c0_hfast_nogrp_nobound
        have hrc1 : rc = 1#64 := of_decide_eq_true (by dsimp only [Arg.val] at hrc1B; exact hrc1B)
        refine hQ 1#64 m1 (Or.inr rfl) hm1 fun _ => Or.inl ⟨_, hftidMem, hftLt, ?_⟩
        simpa only [Arg.val, UInt32.toNat_ofBitVec] using hrcOk hrc1)
      (fun _ => by c0_hfast_nogrp_nobound; exact hJcontP () m1 hm1)
  · obtain ⟨RstA, hmStA⟩ := cpcWork_state_sep hmAfterP
    refine wp_load_state_u32 108 hmStA (congrArg (_ + ·) rfl) (by decide)
      ws.state.slice_total_nodes ?_
    c0_hstraight
    let Pconcl : Nat → Prop := fun ct =>
      DagAtomImpliesCutsatHyp ⟨p, c⟩ (auxVmapTids (cert.drop vmapOff) 1 nVars.toNat) true ct h
    have hconclNat : sh.concl.toNat = s.header.concl.toNat := by rw [hconclW]; rfl
    refine wp_loop_inv (ts := [i32, i64])
      (fun (cur, _, ()) ml => cur.toNat < (⟨p, c⟩ : DagView).nNodes ∧
        (DagOrHasDisjunct ⟨p, c⟩ Pconcl cur.toNat →
          DagOrHasDisjunct ⟨p, c⟩ Pconcl s.header.concl.toNat) ∧ MemInv ml)
      (fun (_, budget, ()) _ => budget.toNat)
      (fun _ hJloop => by
        c0_hfast_nogrp_nobound
        refine hJloop (sh.concl, _, ()) mAfterP
          ⟨by rw [hconclNat, ← htotEq]; exact hconclLt, fun h0 => by rwa [← hconclNat], hmAfterP⟩)
      (fun _ ⟨cur, budget, ⟨⟩⟩ ml ⟨hcurLt, hK, hml⟩ ihOr => ?_)
    dsimp only [Blocks.get_here]; c0_hstraight; refine wp_jnz_split' (fun hbudPosB => ?_)
      (fun _ => by c0_hfast_nogrp_nobound; exact hret0 ml hml)
    have hbudPos : 0 < budget.toNat := by
      dsimp only [Arg.val] at hbudPosB; simpa [BitVec.ult] using hbudPosB
    have hbud'Nat := bv64_sub1_toNat hbudPos
    c0_hstraight
    refine hCallAtom rfl (show _ = 1#64 ||| (nVars <<< (32 : Nat)) from rfl) hcurLt htagNegNeg
      htagNegNv hml fun rc m1 _ hm1 hrcOk => ?_
    c0_hstraight; refine wp_jnz_split'
      (fun hrc1B => by
        c0_hfast_nogrp_nobound
        have hrc1 : rc = 1#64 := of_decide_eq_true (by dsimp only [Arg.val] at hrc1B; exact hrc1B)
        exact hQ 1#64 m1 (Or.inr rfl) hm1 fun _ => Or.inr (hK (.here hcurLt (hrcOk hrc1))))
      (fun _ => ?_)
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAddr
    have hcurRaw : cur.toNat < rawNodeBound true in0 cert := by
      unfold rawNodeBound; simp only [↓reduceIte, ← hinv.2.2.1, ← hinv.2.2.2.1]
      rw [← hinv.2.2.2.2.2.2.1, ← hinv.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hcurLt
    let nr := rawNodeRec in0 cert cur.toNat
    have hFocusCur : ∀ {mx : Mem 64}, MemInv mx →
        ∃ Rx, (bytes (rawNodeAddr in0Ptr certPtr in0 cert cur.toNat) nr.toBytes ⋆ Rx) mx := by
      intro mx hmx
      have hmB : (cpcBufs true in0Ptr in0 certPtr cert ⋆
          (CpcWork.At workPtr wl scrLen ws ⋆ F)) mx := by
        unfold cpcBufs; simp only [↓reduceIte]; exact sep_cast hmx (by dsimp only [MemInv]; ac_rfl)
      exact focus_rawNodeRec hdag hcurRaw hmB
    have hmBufs1 : (cpcBufs true in0Ptr in0 certPtr cert ⋆
        (CpcWork.At workPtr wl scrLen ws ⋆ F)) m1 := by
      unfold cpcBufs; simp only [↓reduceIte]; exact sep_cast hm1 (by dsimp only [MemInv]; ac_rfl)
    refine ⟨true, in0, cert, _, hdag, hcurRaw, hmBufs1, ?_⟩
    obtain ⟨Rnode1, hmNode1⟩ := hFocusCur hm1
    refine wp_load_bytes_off 8 rfl (by decide) hmNode1 (congrArg (_ + ·) rfl)
      (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_op_ar ?_
    c0_hstraight
    refine wp_load_bytes_off 8 rfl (by decide) hmNode1 (congrArg (_ + ·) rfl)
      (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_op_ar ?_
    c0_hstraight; refine wp_jnz_err (hret0 m1 hm1) fun hopOrB => ?_
    have hopOr : (nr.op_ar &&& 0xFFFF#32) = 10#32 :=
      bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hopOrB; exact hopOrB)
    c0_hstraight; refine wp_jnz_split' (fun har2B => ?_) (fun _ => ?_)
    · have har2 : (nr.op_ar >>> 16) = 2#32 :=
        of_decide_eq_true (by dsimp only [Arg.val] at har2B; exact har2B)
      rcases or_node_inline2_props (P := Pconcl) hctx hcurLt hopOr har2 with
        ⟨ha0Lt, ha1Lt, hLeft, hRight⟩
      refine wp_load_bytes_zero rfl (by decide) hmNode1 rfl
        (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_a0 ?_
      refine hCallAtom rfl (show _ = 1#64 ||| (nVars <<< (32 : Nat)) from rfl) ha0Lt htagNegNeg
        htagNegNv hm1 fun rc2 m2 _ hm2 hrc2Ok => ?_
      c0_hstraight; refine wp_jnz_split'
        (fun hrc2B => by
          c0_hfast_nogrp_nobound
          have hrc2 : rc2 = 1#64 :=
            of_decide_eq_true (by dsimp only [Arg.val] at hrc2B; exact hrc2B)
          exact hQ 1#64 m2 (Or.inr rfl) hm2 fun _ => Or.inr (hK (hLeft (hrc2Ok hrc2))))
        (fun _ => ?_)
      obtain ⟨Rnode2, hmNode2⟩ := hFocusCur hm2
      refine wp_load_bytes_off 4 rfl (by decide) hmNode2 (congrArg (_ + ·) rfl)
        (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_a1 ?_
      c0_hfast_nogrp_nobound
      exact ihOr (nr.a1, budget - (1 : Val i64), ()) m2 (by dsimp only; omega)
        ⟨ha1Lt, fun h0 => hK (hRight h0), hm2⟩
    · c0_hstraight; refine wp_jnz_split' (fun har3B => ?_)
        (fun _ => by c0_hfast_nogrp_nobound; exact hret0 m1 hm1)
      have har3 : (nr.op_ar >>> 16) = 3#32 :=
        of_decide_eq_true (by dsimp only [Arg.val] at har3B; exact har3B)
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hPoolBase
      refine ⟨in0, cert, CpcWork.At workPtr wl scrLen ws ⋆ F,
        hdag, sep_cast hm1 (by dsimp only [MemInv]; ac_rfl), ?_⟩
      refine wp_loop_inv (ts := [i32]) (fun (k, ()) mk => k.toNat ≤ nr.a1.toNat ∧ MemInv mk)
        (fun (k, ()) _ => nr.a1.toNat - k.toNat)
        (fun _ hJpool => by c0_hfast_nogrp_nobound; exact hJpool (0#32, ()) m1 ⟨Nat.zero_le _, hm1⟩)
        (fun _ ⟨k, ⟨⟩⟩ mk ⟨hkLe, hmk⟩ ihK => ?_)
      dsimp only [Blocks.get_here]; obtain ⟨RnodeK, hmNodeK⟩ := hFocusCur hmk
      refine wp_load_bytes_off 4 rfl (by decide) hmNodeK (congrArg (_ + ·) rfl)
        (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_a1 ?_
      c0_hstraight; refine wp_jnz_split' (fun hkLtB => ?_)
        (fun _ => by c0_hfast_nogrp_nobound; exact hret0 mk hmk)
      have hkLt : k.toNat < nr.a1.toNat := by
        dsimp only [Arg.val] at hkLtB; simpa [BitVec.ult] using hkLtB
      refine wp_load_bytes_zero rfl (by decide) hmNodeK rfl
        (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_a0 ?_
      c0_hstraight
      have ha0kNat : (BitVec.setWidth 64 nr.a0 + BitVec.setWidth 64 k).toNat =
          nr.a0.toNat + k.toNat := by
        have := nr.a0.isLt; have := k.isLt
        rw [BitVec.toNat_add, bv32_setWidth64_toNat, bv32_setWidth64_toNat,
          Nat.mod_eq_of_lt (by omega)]
      refine wp_pool_or_rd_u32 (P := Pconcl)
        (R := CpcWork.At workPtr wl scrLen ws ⋆ F)
        hRd32 hctx hcurLt hopOr har3 hkLt rfl ha0kNat
        (sep_cast hmk (by dsimp only [MemInv]; ac_rfl)) fun lk hlkLt hPoolDisj => ?_
      refine hCallAtom rfl (show _ = 1#64 ||| (nVars <<< (32 : Nat)) from rfl) hlkLt htagNegNeg
        htagNegNv hmk fun rc3 m3 _ hm3 hrc3Ok => ?_
      c0_hstraight; refine wp_jnz_split'
        (fun hrc3B => by
          c0_hfast_nogrp_nobound
          have hrc3 : rc3 = 1#64 :=
            of_decide_eq_true (by dsimp only [Arg.val] at hrc3B; exact hrc3B)
          exact hQ 1#64 m3 (Or.inr rfl) hm3 fun _ => Or.inr (hK (hPoolDisj (hrc3Ok hrc3))))
        (fun _ => ?_)
      c0_hfast_nogrp_nobound
      have hk1Nat : (k + (1 : Val i32)).toNat = k.toNat + 1 := by
        change (k + 1#32).toNat = _; have := nr.a1.isLt
        rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      exact ihK (k + (1 : Val i32), ()) m3 (by dsimp only; omega) ⟨by omega, hm3⟩

#assert_std3 cpc_justify_lia_cutsat_hyp_wp

public theorem cpc_check_sub_art_wp (Γ : Env) :
    ∀ xs m Q X, cpcCheckSubArtSpec xs m Q X → Func.wp Γ cpc_check_sub_art_body xs m Q X := by
  rintro ⟨_, _, ⟨⟩⟩ m Q X hQ
  unfold Func.wp cpc_check_sub_art_body; c0_hfast_nogrp_nobound
  exact hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))

#assert_std3 cpc_check_sub_art_wp

/-! ## 3. `cpc_check_sub_dispatch` & `cpc_dispatch_rule` WP Soundness -/

private theorem rawSubLiaCutsatStepOk_mode {modeFlags : BitVec 64} {p : Prob} {c : Cert}
    {s : StepRec} {premTerms : List TermId} (hm : modeAllowSubExt modeFlags = true)
    (h : RawSubLiaCutsatStepOk 7#64 p c s premTerms) :
    RawSubLiaCutsatStepOk modeFlags p c s premTerms :=
  ⟨h.1, h.2.1, hm, h.2.2.2⟩

public theorem cpc_check_sub_dispatch_wp (Γ : Env)
    (hAc : Γ.Has "cpc_check_sub_ac" cpcCheckSubAcSpec)
    (hCc : Γ.Has "cpc_check_sub_cc" cpcCheckSubCcSpec)
    (hLrat : Γ.Has "cpc_check_sub_lrat" cpcCheckSubLratSpec)
    (hLfk : Γ.Has "cpc_check_sub_lfk" cpcCheckSubLfkSpec)
    (hBvp : Γ.Has "cpc_check_sub_bvp" cpcCheckSubBvpSpec)
    (hCrp : Γ.Has "cpc_check_sub_crp" cpcCheckSubCrpSpec)
    (hLiaBb : Γ.Has "cpc_check_sub_lia_bb" cpcCheckSubLiaBbSpec)
    (hLiaCutsat : Γ.Has "cpc_check_sub_lia_cutsat" cpcCheckSubLiaCutsatSpec)
    (hArt : Γ.Has "cpc_check_sub_art" cpcCheckSubArtSpec) :
    ∀ xs m Q X, cpcCheckSubDispatchSpec xs m Q X →
      Func.wp Γ cpc_check_sub_dispatch_body xs m Q X := by
  rintro ⟨workPtr, stepBase, pos, modeFlags, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, stepIdx, ws, s, premTerms, F,
     hstepBase, hact, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 m (Or.inl rfl) hm (fun h => absurd h (by decide))
  have hactCopy := hact
  rcases hact with ⟨hctx, _, _, _, _, _, _, _, hstepLt, hsAt, hposEnc, _, _, _⟩
  have hinv := rawDagCtx_inv hctx
  have hdagC := hctx.1.2.2; simp only [↓reduceIte] at hdagC
  have hcertFit : certPtr.toNat + cert.length < 2 ^ 64 := hdagC.2.1
  have hstepLtA : stepIdx < c.steps.size := by
    rw [hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hstepLt
  have hsEq : c.steps[stepIdx]'hstepLtA = s :=
    Option.some.inj ((Array.getElem?_eq_getElem hstepLtA).symm.trans hsAt)
  have hdrop : c.steps.toList.drop stepIdx = s :: c.steps.toList.drop (stepIdx + 1) := by
    have hltL : stepIdx < c.steps.toList.length := by simpa using hstepLtA
    simpa [hsEq, Array.getElem_toList] using List.drop_eq_getElem_cons hltL
  have hposEncCons := hposEnc; rw [hdrop] at hposEncCons
  rcases cert_step_at_pos_of_decodeCert hctx.2.2.1 hdrop hposEncCons with
    ⟨_, _, _, _, _, hstepBnd, _, _, _, _, _⟩
  have hswLt : c.header.stepWords.toNat < 2 ^ 32 := c.header.stepWords.toBitVec.isLt
  let stepOff := c.header.layout.stepOff; let sh := stepHdrAt cert (stepOff + 4 * pos.toNat)
  have hshAddr : stepBase + (pos <<< (OfNat.ofNat 2 : Nat)) =
      certPtr + BitVec.ofNat 64 (stepOff + 4 * pos.toNat) := by
    rw [hstepBase, show pos <<< (OfNat.ofNat 2 : Nat) = pos <<< 2#64 from rfl,
      bv64_shl2_eq (by omega), ptr_add_ofNat_assoc]
  have hmCertOnly : (bytes certPtr cert ⋆
      (bytes in0Ptr in0 ⋆ CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F)) m
    := sep_cast hm (by ac_rfl)
  have hmSh := bytes_focus_stepHdr (off := stepOff + 4 * pos.toNat) (by omega) (by omega) hmCertOnly
  have mkRet : ∀ {P : Prop}, (P → RawSubDispatchStepOk modeFlags p c s premTerms) →
      ∀ (r : BitVec 64) (m' : Mem 64), (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
            (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F)
          m' → (r = 1#64 → P) → wp Γ Q X (.ret (Arg.var r, ())) m' :=
    fun hInj r m' hr01 hm' hok => by
      c0_hfast_nogrp_nobound; exact hQ r m' hr01 hm' fun h1 => hInj (hok h1)
  unfold Func.wp cpc_check_sub_dispatch_body; c0_hstraight
  refine wp_load_bytes_zero rfl (by decide) hmSh hshAddr
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_opc_flags ?_
  c0_hstraight
  refine wp_load_bytes_zero rfl (by decide) hmSh hshAddr
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_opc_flags ?_
  c0_hstraight
  refine wp_jnz_split' (fun _ => by
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAc
      exact ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c, allSorts,
        allSyms, allNodes, stepIdx, pos.toNat, ws, s, premTerms, F, hshAddr, hactCopy, hm,
        mkRet Or.inl⟩) fun _ => ?_
  c0_hstraight
  refine wp_jnz_split' (fun _ => by
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hCc
      exact ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c, allSorts,
        allSyms, allNodes, stepIdx, pos.toNat, ws, s, premTerms, F, hshAddr, hactCopy, hm,
        mkRet (Or.inr ∘ Or.inl)⟩) fun _ => ?_
  c0_hstraight
  refine wp_jnz_split' (fun _ => by
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hLrat
      exact ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c, allSorts,
        allSyms, allNodes, stepIdx, pos.toNat, ws, s, premTerms, F, hshAddr, hactCopy, hm,
        mkRet (Or.inr ∘ Or.inr ∘ Or.inl)⟩) fun _ => ?_
  c0_hstraight
  refine wp_jnz_split' (fun _ => by
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hLfk
      exact ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c, allSorts,
        allSyms, allNodes, stepIdx, pos.toNat, ws, s, premTerms, F, hshAddr, hactCopy, hm,
        mkRet (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl)⟩) fun _ => ?_
  c0_hstraight
  refine wp_jnz_split' (fun _ => by
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hBvp
      exact ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c, allSorts,
        allSyms, allNodes, stepIdx, pos.toNat, ws, s, premTerms, F, hshAddr, hactCopy, hm,
        mkRet (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl)⟩) fun _ => ?_
  c0_hstraight
  refine wp_jnz_split' (fun _ => by
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hCrp
      exact ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c, allSorts,
        allSyms, allNodes, stepIdx, pos.toNat, ws, s, premTerms, F, hshAddr, hactCopy, hm,
        mkRet (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl)⟩) fun _ => ?_
  c0_hstraight
  refine wp_jnz_split' (fun _ => ?_) (fun _ => ?_)
  · c0_hstraight
    refine wp_jnz_split' (fun _ => by
        apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hLiaBb
        exact ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c, allSorts,
          allSyms, allNodes, stepIdx, pos.toNat, ws, s, premTerms, F, hshAddr, hactCopy, hm,
          mkRet (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl)⟩) fun _ => ?_
    c0_hstraight
    refine wp_jnz_split' (fun _ => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact herr0)
    c0_hstraight
    refine wp_jnz_split' (fun hmSubB => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact herr0)
    have hmSub : modeAllowSubExt modeFlags = true := by
      dsimp only [Arg.val] at hmSubB; exact hmSubB
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hLiaCutsat
    exact ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c, allSorts,
      allSyms, allNodes, stepIdx, pos.toNat, ws, s, premTerms, F, hshAddr, hactCopy, hm,
      mkRet fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl (rawSubLiaCutsatStepOk_mode hmSub h))))))))⟩
  · c0_hstraight
    refine wp_jnz_split' (fun _ => by
        apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hArt
        exact fun r hr01 hok => by
          c0_hfast_nogrp_nobound
          exact hQ r m hr01 hm fun h1 => False.elim (hok h1))
      (fun _ => by c0_hfast_nogrp_nobound; exact herr0)

#assert_std3 cpc_check_sub_dispatch_wp

public theorem cpc_dispatch_rule_wp (Γ : Env)
    (hNodeSp : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hPrems : Γ.Has "cpc_check_step_prems" cpcCheckStepPremsSpec)
    (hTseitin : Γ.Has "cpc_check_tseitin" cpcCheckTseitinSpec)
    (hSubDisp : Γ.Has "cpc_check_sub_dispatch" cpcCheckSubDispatchSpec)
    (hDtQuant : Γ.Has "cpc_check_dt_quant" cpcCheckDtQuantSpec) :
    ∀ xs m Q X, cpcDispatchRuleModeSpec RawCheckCoreRuleOk xs m Q X →
      Func.wp Γ cpc_dispatch_rule_body xs m Q X := by
  rintro ⟨workPtr, stepBase, pos, stepIdx, modeFlags, ⟨⟩⟩ m Q X
    ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, ws, s, F,
     hctx, hworkFit, hwlLe, hstepBase, hstepLt, hsAt, hloopInv, hm, hQ⟩
  have herr0 : Q (0#64, ()) m :=
    hQ 0#64 m (Or.inl rfl) (fun _ => hm) (fun h => absurd h (by decide))
  have hinv := rawDagCtx_inv hctx; have hdag := hctx.1
  have hdagC := hdag.2.2; simp only [↓reduceIte] at hdagC
  have hcertFit : certPtr.toNat + cert.length < 2 ^ 64 := hdagC.2.1
  have htotN32 : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32 := by
    have ht := hdagC.2.2.2.2; rw [← hinv.2.2.1, ← hinv.2.2.2.1] at ht
    exact Nat.lt_trans ht (by decide)
  have hwp := workLayout_props p.header.nNodes.toNat c.header htotN32
  rcases hloopInv with ⟨_, _, hstEq, hfactLen, hscopeLen, hmarkLen, _, hfactBnd, _, hposEnc, hwalk⟩
  have hstepLtA : stepIdx.toNat < c.steps.size := by
    rw [hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hstepLt
  have hsEq : c.steps[stepIdx.toNat]'hstepLtA = s :=
    Option.some.inj ((Array.getElem?_eq_getElem hstepLtA).symm.trans hsAt)
  have hdrop : c.steps.toList.drop stepIdx.toNat = s :: c.steps.toList.drop (stepIdx.toNat + 1) :=
    by
      have hltL : stepIdx.toNat < c.steps.toList.length := by simpa using hstepLtA
      simpa [hsEq, Array.getElem_toList] using List.drop_eq_getElem_cons hltL
  have hposEncCons := hposEnc; rw [hdrop] at hposEncCons
  rcases cert_step_at_pos_of_decodeCert hctx.2.2.1 hdrop hposEncCons with
    ⟨_, _, hsPremSz, _, _, hstepBnd, hnextLe, hhdrMatch, hpremAt, _, _⟩
  have hswLt : c.header.stepWords.toNat < 2 ^ 32 := c.header.stepWords.toBitVec.isLt
  let stepOff := c.header.layout.stepOff; let sh := stepHdrAt cert (stepOff + 4 * pos.toNat)
  rcases stepHdr_fields_of_toWire (sh := sh) hhdrMatch with
    ⟨_, _, hflagsIff, hconclW, hnPremW, _⟩
  have hnPremEq : sh.n_prem.toNat = s.header.nPrem.toNat := by rw [hnPremW]; rfl
  have hshAddr : stepBase + (pos <<< (OfNat.ofNat 2 : Nat)) =
      certPtr + BitVec.ofNat 64 (stepOff + 4 * pos.toNat) := by
    rw [hstepBase, show pos <<< (OfNat.ofNat 2 : Nat) = pos <<< 2#64 from rfl,
      bv64_shl2_eq (by omega), ptr_add_ofNat_assoc]
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  have hmCertOnly : (bytes certPtr cert ⋆
      (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F)) m :=
    sep_cast hm (by ac_rfl)
  have hmSh := bytes_focus_stepHdr (off := stepOff + 4 * pos.toNat) (by omega) (by omega) hmCertOnly
  obtain ⟨Rst, hmSt⟩ := cpcWork_state_sep hm
  have hstIn0 : ws.state.in0_ptr = in0Ptr := by rw [hstEq]; rfl
  have hstCert : ws.state.cert_ptr = certPtr := by rw [hstEq]; rfl
  have hstFact : ws.state.fact_off = BitVec.ofNat 64 wl.factOff := by rw [hstEq]; rfl
  have hstTotN : ws.state.total_nodes.toNat = p.header.nNodes.toNat + c.header.nNodesX.toNat := by
    rw [hstEq]; dsimp only [mkExpectedCpcState]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htotN32]
  unfold Func.wp cpc_dispatch_rule_body; c0_hstraight
  refine wp_load_bytes_zero rfl (by decide) hmSh hshAddr
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_opc_flags ?_
  c0_hstraight
  refine wp_load_bytes_zero rfl (by decide) hmSh hshAddr
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_opc_flags ?_
  c0_hstraight
  refine wp_load_bytes_off 4 rfl (by decide) hmSh (congrArg (· + 4#64) hshAddr)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_concl ?_
  c0_hstraight
  refine wp_load_state_u32 108 hmSt (congrArg (_ + ·) rfl) (by decide)
    ws.state.slice_total_nodes ?_; c0_hstraight
  refine wp_jnz_err herr0 fun hconclB => ?_
  have hconclLt : sh.concl.toNat < p.header.nNodes.toNat + c.header.nNodesX.toNat := by
    rw [← hstTotN]; dsimp only [Arg.val] at hconclB; simpa [BitVec.ule] using hconclB
  have hconclRaw : sh.concl.toNat < rawNodeBound true in0 cert := by
    unfold rawNodeBound; simp only [↓reduceIte, ← hinv.2.2.1, ← hinv.2.2.2.1]; exact hconclLt
  have hconclAll : sh.concl.toNat < allNodes.size := by
    rw [hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; dsimp [DagView.nNodes]
    rw [hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hconclLt
  have hconclSid : (rawNodeRec in0 cert sh.concl.toNat).sort_id.toNat <
      rawSortBound true in0 cert :=
    (hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 sh.concl.toNat hconclAll).1
  refine wp_load_state_0 hmSt rfl ?_; c0_hstraight
  refine wp_load_state_u64 16 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_cert_ptr ?_
  c0_hstraight
  refine wp_load_bytes_off 4 rfl (by decide) hmSh (congrArg (· + 4#64) hshAddr)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_concl ?_
  rw [hstIn0, hstCert]; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
  have hmBufs : (cpcBufs true in0Ptr in0 certPtr cert ⋆
      (CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F)) m := by
    unfold cpcBufs; simp only [↓reduceIte]; exact sep_cast hm (by ac_rfl)
  refine ⟨true, in0, cert, _, hdag, hconclRaw, hconclSid, hmBufs, ?_⟩
  c0_hstraight; refine wp_jnz_err herr0 fun _ => ?_
  refine wp_load_bytes_off 8 rfl (by decide) hmSh (congrArg (· + 8#64) hshAddr)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_n_prem ?_
  c0_hstraight
  refine wp_load_state_u64 48 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_fact_off ?_
  c0_hstraight; rw [hstFact]
  have hfactBaseFit : (workPtr + BitVec.ofNat 64 wl.factOff).toNat + 4 * ws.fact.length < 2 ^ 64 :=
    by
      dsimp only [wl] at hwp hwlLe hfactLen ⊢
      rcases hwp with ⟨_, _, _, _, _, _, _, _, _, _, _, hscrLeTot, _⟩
      rw [hfactLen, bv64_add_toNat (by rw [bv64_ofNat_toNat_of_lt (by omega)]; omega),
        bv64_ofNat_toNat_of_lt (by omega)]; omega
  have hstepLeFact : stepIdx.toNat ≤ ws.fact.length := by
    rw [hfactLen]; exact Nat.le_trans (Nat.le_of_lt hstepLt) hwp.2.2.2.2.1
  have hnPremMax : sh.n_prem.toNat < noneId.toNat := by
    simpa [noneId] using show sh.n_prem.toNat < 4294967295 by omega
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hPrems
  have hmPrems : (bytes certPtr cert ⋆ array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff)
      ws.fact ⋆ (bytes in0Ptr in0 ⋆ bytes workPtr ws.state.toBytes ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
        region (workPtr + BitVec.ofNat 64 wl.scratchOff) (workLen.toNat - wl.scratchOff) ⋆ F)) m :=
    sep_cast hm (by dsimp only [wl]; rw [cpcWorkAt_eq_loc]; ac_rfl)
  refine ⟨certPtr, cert, stepOff / 4, ws.fact, _,
    by rw [hstepBase]; have := (certLayout_bounds hdagC.1).2.2.2.2.2.2.2.2.1
       rw [← hinv.2.2.2.1] at this; congr 1; congr 1; omega,
    hcertFit, hfactBaseFit, hnPremMax, hstepLeFact,
    by rw [hnPremEq]; change 4 * (stepOff / 4 + pos.toNat + 4 + s.header.nPrem.toNat) ≤ _; omega,
    hmPrems, fun rPrem hrPrem01 hrPremOk => ?_⟩
  c0_hstraight; refine wp_jnz_err herr0 fun hrPrem1 => ?_
  have hpremsRaw := hrPremOk (by
    rcases hrPrem01 with rfl | rfl
    · dsimp only [Arg.val] at hrPrem1; simp at hrPrem1
    · rfl)
  rcases rawResolvePrems?_of_premsOkB (premsOkB_of_raw hsPremSz hnPremW hpremAt hpremsRaw) with
    ⟨premTerms₀, hres₀⟩
  have hact : RawStepRuleActiveCtx (ModeWf modeFlags) in0Ptr in0Len certPtr certLen workPtr workLen
      in0 cert p rom c allSorts allSyms allNodes stepIdx.toNat pos.toNat ws s premTerms₀ :=
    ⟨hctx, hworkFit, hwlLe, hstEq, hfactLen, hscopeLen, hmarkLen, hfactBnd, hstepLt, hsAt,
      hposEnc, hwalk, by rw [hconclW]; exact hconclLt, hres₀⟩
  -- 1. Tseitin range `0x0040..0x0054`
  refine wp_join0_same True (fun _ _ => ?_) (fun _ hJafterTs => ?_)
  · dsimp only [Blocks.get_here]
    -- 2. SubDispatch range `0x0081..0x0088`
    refine wp_join0_same True (fun _ _ => ?_) (fun _ hJafterSub => ?_)
    · dsimp only [Blocks.get_here]
      -- 3. `CPC_MODE_ALLOW_DT_QUANT` (`0x00C0..0x00C2` / `0x00D0..0x00D8 \ {0x00D5}`)
      refine wp_join0_same True
        (fun _ _ => by dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound; exact herr0)
        (fun _ hJno => ?_)
      c0_hstraight
      refine wp_jnz_split' (fun hdtModeB => ?_)
        (fun _ => by c0_hfast_nogrp_nobound; exact hJno trivial)
      have hdtMode : modeAllowDtQuant modeFlags = true := by
        dsimp only [Arg.val] at hdtModeB; exact hdtModeB
      have hmodeEq : ModeWf modeFlags = .fullDtQuant := by
        unfold ModeWf; unfold modeAllowDtQuant at hdtMode; simp [hdtMode]
      refine wp_join0_same True
        (fun _ _ => by
          dsimp only [Blocks.get_here]; c0_hstraight
          refine wp_jnz_err herr0 fun hfl0B => ?_
          have hfl0 : s.header.flags = stepFlagNone :=
            hflagsIff.mp (bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hfl0B; exact hfl0B))
          apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hDtQuant
          refine ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
            allSorts, allSyms, allNodes, stepIdx.toNat, ws, s, premTerms₀, F,
            hstepBase, hmodeEq ▸ hact, hm, fun r m' hr01 hm' hok => by
              c0_hfast_nogrp_nobound
              refine hQ r m' hr01 (fun _ => hm') fun h1 => ⟨hm', fun _ premTerms _ _ _ _ _ hres =>
                ?_⟩
              rw [hres₀] at hres; cases Option.some.inj hres
              exact Or.inr (Or.inr ⟨hdtMode, hfl0, hok h1⟩)⟩)
        (fun _ hJdt => ?_)
      refine wp_join0_same True
        (fun _ _ => by
          dsimp only [Blocks.get_here]; c0_hstraight
          refine wp_jnz_split' (fun _ => ?_)
            (fun _ => by c0_hfast_nogrp_nobound; exact hJno trivial)
          c0_hstraight
          refine wp_jnz_split' (fun _ => ?_)
            (fun _ => by c0_hfast_nogrp_nobound; exact hJno trivial)
          c0_hstraight
          refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hJdt trivial)
            (fun _ => by c0_hfast_nogrp_nobound; exact hJno trivial))
        (fun _ hJ208 => ?_)
      c0_hstraight
      refine wp_jnz_split' (fun _ => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact hJ208 trivial)
      c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hJdt trivial)
        (fun _ => by c0_hfast_nogrp_nobound; exact hJ208 trivial)
    · c0_hstraight
      refine wp_jnz_split' (fun _ => ?_)
        (fun _ => by c0_hfast_nogrp_nobound; exact hJafterSub trivial)
      c0_hstraight
      refine wp_jnz_split' (fun _ => ?_)
        (fun _ => by c0_hfast_nogrp_nobound; exact hJafterSub trivial)
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSubDisp
      exact ⟨ModeWf modeFlags, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
        allSorts, allSyms, allNodes, stepIdx.toNat, ws, s, premTerms₀, F,
        hstepBase, hact, hm, fun r m' hr01 hm' hok => by
          c0_hfast_nogrp_nobound
          refine hQ r m' hr01 (fun _ => hm') fun h1 => ⟨hm', fun _ premTerms _ _ _ _ _ hres => ?_⟩
          rw [hres₀] at hres; cases Option.some.inj hres
          exact Or.inr (Or.inl (hok h1))⟩
  · c0_hstraight
    refine wp_jnz_split' (fun _ => ?_)
      (fun _ => by c0_hfast_nogrp_nobound; exact hJafterTs trivial)
    c0_hstraight
    refine wp_jnz_split' (fun _ => ?_)
      (fun _ => by c0_hfast_nogrp_nobound; exact hJafterTs trivial)
    c0_hstraight; refine wp_jnz_err herr0 fun hfl0B => ?_
    have hfl0 : s.header.flags = stepFlagNone :=
      hflagsIff.mp (bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hfl0B; exact hfl0B))
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hTseitin
    exact ⟨ModeWf modeFlags, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
      allSorts, allSyms, allNodes, stepIdx.toNat, ws, s, premTerms₀, F,
      hstepBase, hact, hm, fun r hr01 hok => by
        c0_hfast_nogrp_nobound
        refine hQ r m hr01 (fun _ => hm) fun h1 => ⟨hm, fun _ premTerms _ _ _ _ _ hres => ?_⟩
        rw [hres₀] at hres; cases Option.some.inj hres
        exact Or.inl ⟨hfl0, hok h1⟩⟩

#assert_std3 cpc_dispatch_rule_wp

/-! ## 4. Parametric `cpc_replay_one_step_ext` & `cpc_replay_loop_ext` WP Soundness -/

private theorem rawStepsOkExt_append_one {modeFlags : BitVec 64} {R : RawStepRulePred}
    {p : Prob} {c : Cert} {allNodes : Array ValidNodeInfo} :
    ∀ {steps : List StepRec} {idx idxM : Nat}
      {fs fsM fsF : Array (Option TermId)} {scs scsM scsF : List (Nat × TermId)} {s : StepRec},
      RawStepsOkExt modeFlags R p c allNodes idx fs scs steps idxM fsM scsM →
      RawStepOkExt modeFlags R p c allNodes idxM fsM scsM s fsF scsF →
      RawStepsOkExt modeFlags R p c allNodes idx fs scs (steps ++ [s]) (idxM + 1) fsF scsF
  | [], _, _, _, _, _, _, _, _, _, hpre, hlast => by
    rcases hpre with ⟨rfl, rfl, rfl⟩; exact ⟨_, _, hlast, rfl, rfl, rfl⟩
  | _ :: _, _, _, _, _, _, _, _, _, _, hpre, hlast => by
    rcases hpre with ⟨fs1, scs1, hx, hxs⟩
    exact ⟨fs1, scs1, hx, rawStepsOkExt_append_one hxs hlast⟩

private theorem replayWorkInvExt_step {modeFlags : BitVec 64} {R : RawStepRulePred}
    {p : Prob} {c : Cert} {allNodes : Array ValidNodeInfo}
    {stepIdx : Nat} {ws ws' : CpcWork} {s : StepRec}
    (hrep : ReplayWorkInvExt modeFlags R p c allNodes ws stepIdx)
    (hsAt : c.steps[stepIdx]? = some s)
    (hstep : RawStepOkExt modeFlags R p c allNodes stepIdx
      (decodeRawFacts ws.fact stepIdx)
      (decodeRawScopes ws.scope ws.state.cur_depth.toNat)
      s
      (decodeRawFacts ws'.fact (stepIdx + 1))
      (decodeRawScopes ws'.scope ws'.state.cur_depth.toNat)) :
    ReplayWorkInvExt modeFlags R p c allNodes ws' (stepIdx + 1) := by
  unfold ReplayWorkInvExt at hrep ⊢
  have hlt : stepIdx < c.steps.toList.length := by
    cases h : c.steps[stepIdx]? with
    | none => rw [h] at hsAt; cases hsAt
    | some _ =>
      have h1 : stepIdx < c.steps.size :=
        Nat.lt_of_not_le fun hge => by rw [Array.getElem?_eq_none hge] at h; cases h
      simpa using h1
  have hget : c.steps.toList[stepIdx]'hlt = s := by
    have h1 : c.steps.toList[stepIdx]? = some s := by simpa [Array.getElem?_toList] using hsAt
    rw [List.getElem?_eq_getElem hlt] at h1; exact Option.some.inj h1
  rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, hget]
  exact rawStepsOkExt_append_one hrep hstep

private theorem rawStepOkExt_of_rawStepOk {modeFlags : BitVec 64} {R : RawStepRulePred}
    {p : Prob} {c : Cert} {allNodes : Array ValidNodeInfo} {stepIdx : Nat}
    {fs fs' : Array (Option TermId)} {scs scs' : List (Nat × TermId)} {s : StepRec}
    (h : RawStepOk R p c allNodes stepIdx fs scs s fs' scs') :
    RawStepOkExt modeFlags R p c allNodes stepIdx fs scs s fs' scs' := by
  rcases h with ⟨hfl, hfr, hconcl, opc, premTerms, hopc, hres, hbody⟩
  have hflOk : rawStepFlagsOkMode modeFlags opc s.header.flags = true := by
    simp [rawStepFlagsOkMode, hfl]
  refine ⟨hfr, hconcl, opc, premTerms, hopc, hflOk, hres, ?_⟩
  cases opc <;> first | exact hbody | exact ⟨hfl, hbody⟩

private theorem stepHdr_flags_toNat {sh : CpcStepHdr} {h : StepHeader} (heq : sh.toWire = h) :
    h.flags.toNat = (sh.opc_flags >>> 16).toNat := by
  rw [← heq]; unfold CpcStepHdr.toWire StepHeader.ofRaw; dsimp only
  have hlt : (sh.opc_flags >>> 16).toNat < 65536 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := sh.opc_flags.isLt; omega
  rw [UInt32.toNat_toUInt16, UInt32.toNat_shiftRight, UInt32.toNat_ofBitVec]
  change (sh.opc_flags.toNat >>> 16) % 65536 = (sh.opc_flags >>> 16).toNat
  rw [BitVec.toNat_ushiftRight] at hlt ⊢; exact Nat.mod_eq_of_lt hlt

local macro "step_prob_hdr6_ext" ph:ident hm:term : tactic =>
  `(tactic| first
    | refine wp_load_hdr64_u32 8 $hm (congrArg (_ + ·) rfl)
        (CpcProbHdr.toBytes_length $ph) (by decide) (CpcProbHdr.slice_n_sorts $ph) ?_
    | refine wp_load_hdr64_u32 12 $hm (congrArg (_ + ·) rfl)
        (CpcProbHdr.toBytes_length $ph) (by decide) (CpcProbHdr.slice_n_syms $ph) ?_
    | refine wp_load_hdr64_u32 16 $hm (congrArg (_ + ·) rfl)
        (CpcProbHdr.toBytes_length $ph) (by decide) (CpcProbHdr.slice_n_nodes $ph) ?_
    | refine wp_load_hdr64_u32 20 $hm (congrArg (_ + ·) rfl)
        (CpcProbHdr.toBytes_length $ph) (by decide) (CpcProbHdr.slice_n_pool $ph) ?_
    | refine wp_load_hdr64_u32 24 $hm (congrArg (_ + ·) rfl)
        (CpcProbHdr.toBytes_length $ph) (by decide) (CpcProbHdr.slice_n_lit $ph) ?_
    | refine wp_load_hdr64_u32 28 $hm (congrArg (_ + ·) rfl)
        (CpcProbHdr.toBytes_length $ph) (by decide) (CpcProbHdr.slice_n_asserts $ph) ?_)

private theorem assert_slot_props_ext {in0 cert : List UInt8} {p : Prob} {rom : List UInt8}
    {s : StepRec} {stepOff : Nat} {pos : BitVec 64} {shConcl : BitVec 32}
    (hsp : splitIn0 in0 = some (p, rom)) (hpAssSz : p.asserts.size = p.header.nAsserts.toNat)
    (hpos4 : (pos + (4 : Val i64)).toNat = pos.toNat + 4) (hargsOne : s.args.size = 1)
    (hargAt : ∀ j (hj : j < s.args.size),
      s.args[j] =
        UInt32.ofNat (u32AtBytes cert (stepOff / 4 + pos.toNat + 4 + s.header.nPrem.toNat + j)))
    (hnp0 : s.header.nPrem.toNat = 0) (hconclW : s.header.concl = UInt32.ofBitVec shConcl)
    (hslotLt : u32AtBytes cert (stepOff / 4 + (pos + (4 : Val i64)).toNat) <
      p.header.nAsserts.toNat)
    (heqBv : BitVec.ofNat 32 (u32AtBytes in0 (p.header.layout.assertOff / 4 +
      (BitVec.setWidth 64 (BitVec.ofNat 32
        (u32AtBytes cert (stepOff / 4 + (pos + (4 : Val i64)).toNat)))).toNat)) = shConcl) :
    let slotN := u32AtBytes cert (stepOff / 4 + (pos + (4 : Val i64)).toNat)
    ∃ (hslotLtA : slotN < p.asserts.size),
      s.args[0]!.toNat = slotN ∧ p.asserts[slotN]'hslotLtA = s.header.concl := by
  intro slotN
  have hslotBv : (BitVec.ofNat 32 slotN).toNat = slotN := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
  have hslotLtA : slotN < p.asserts.size := by omega
  refine ⟨hslotLtA, ?_, ?_⟩
  · have h0Lt : 0 < s.args.size := by omega
    rw [getElem!_pos s.args 0 h0Lt, hargAt 0 h0Lt, UInt32.toNat_ofNat',
      Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
    dsimp only [slotN]; congr 1; omega
  · rw [bv32_setWidth64_toNat, hslotBv] at heqBv
    rw [prob_assert_eq_u32AtBytes hsp hslotLtA, hconclW, ← heqBv]; rfl

private theorem lemma_slot_props_ext {in0 cert : List UInt8} {p : Prob} {rom : List UInt8}
    {s : StepRec} {stepOff : Nat} {pos : BitVec 64} {shConcl : BitVec 32}
    (hsp : splitIn0 in0 = some (p, rom)) (hpLemSz : p.lemmas.size = p.header.nLemmas.toNat)
    (hpos4 : (pos + (4 : Val i64)).toNat = pos.toNat + 4) (hargsOne : s.args.size = 1)
    (hargAt : ∀ j (hj : j < s.args.size),
      s.args[j] =
        UInt32.ofNat (u32AtBytes cert (stepOff / 4 + pos.toNat + 4 + s.header.nPrem.toNat + j)))
    (hnp0 : s.header.nPrem.toNat = 0) (hconclW : s.header.concl = UInt32.ofBitVec shConcl)
    (hslotLt : u32AtBytes cert (stepOff / 4 + (pos + (4 : Val i64)).toNat) <
      p.header.nLemmas.toNat)
    (heqBv : BitVec.ofNat 32 (u32AtBytes in0 (p.header.layout.lemmaOff / 4 +
      (BitVec.setWidth 64 (BitVec.ofNat 32
        (u32AtBytes cert (stepOff / 4 + (pos + (4 : Val i64)).toNat)))).toNat)) = shConcl) :
    let slotN := u32AtBytes cert (stepOff / 4 + (pos + (4 : Val i64)).toNat)
    ∃ (hslotLtL : slotN < p.lemmas.size),
      s.args[0]!.toNat = slotN ∧ p.lemmas[slotN]'hslotLtL = s.header.concl := by
  intro slotN
  have hslotBv : (BitVec.ofNat 32 slotN).toNat = slotN := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
  have hslotLtL : slotN < p.lemmas.size := by omega
  refine ⟨hslotLtL, ?_, ?_⟩
  · have h0Lt : 0 < s.args.size := by omega
    rw [getElem!_pos s.args 0 h0Lt, hargAt 0 h0Lt, UInt32.toNat_ofNat',
      Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
    dsimp only [slotN]; congr 1; omega
  · rw [bv32_setWidth64_toNat, hslotBv] at heqBv
    rw [prob_lemma_eq_u32AtBytes hsp hslotLtL, hconclW, ← heqBv]; rfl

private theorem arg_ne_false_ext {w : Nat} {a b : BitVec w}
    (h : (Arg.var (t := .bool) ((a != b : Bool), ()).fst).val = false) : a = b := by
  dsimp only [Arg.val] at h; exact bne_eq_false_iff_eq.mp h

private theorem arg_eq_true_ext {w : Nat} {a b : BitVec w}
    (h : (Arg.var (t := .bool) ((a == b : Bool), ()).fst).val = true) : a = b := by
  dsimp only [Arg.val] at h; exact of_decide_eq_true h

private theorem arg_eq_false_ext {w : Nat} {a b : BitVec w}
    (h : (Arg.var (t := .bool) ((a == b : Bool), ()).fst).val = false) : a ≠ b := by
  dsimp only [Arg.val] at h; exact of_decide_eq_false h

private theorem arg_ule_false_ext {w : Nat} {a b : BitVec w}
    (h : (Arg.var (t := .bool) ((BitVec.ule b a : Bool), ()).fst).val = false) :
    a.toNat < b.toNat := by
  dsimp only [Arg.val] at h; simpa [BitVec.ule] using h

private theorem arg_eq_zero64_false_ext {b : Bool}
    (h : (Arg.var (t := .bool) (((if b then 1#64 else 0#64) == 0#64 : Bool), ()).fst).val =
      false) : b = true := by
  dsimp only [Arg.val] at h; cases b
  · simp at h
  · rfl

private theorem wp_call_rd_u32_ext {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    {aBase aIdx : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    {base : BitVec 64} {bs : List UInt8} (baseWord : Nat) {R : Mem 64 → Prop}
    (hm : (bytes base bs ⋆ R) m) (hsub : aBase.val = base + BitVec.ofNat 64 (4 * baseWord))
    (hfit : base.toNat + bs.length < 2 ^ 64)
    (hbnd : 4 * (baseWord + aIdx.val.toNat) + 4 ≤ bs.length)
    (hk : wp Γ Q X (k (BitVec.ofNat 32 (u32AtBytes bs (baseWord + aIdx.val.toNat)), ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64]) "cpc_rd_u32" (aBase, aIdx, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]
  exact hRd32 _ m _ X ⟨base, bs, baseWord, R, hsub, hfit, hbnd, hm, hk⟩

private theorem wp_one_step_slot_table_branch_ext {Γ : Env} {Q : Post [i64]} {X : XPost}
    {m : Mem 64} (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    {workPtr stepBase pos in0Ptr certPtr : Val i64} {stepIdx shConcl nSlots : Val i32}
    {hdrOff : Nat} {tableOffBv : BitVec 64} {stepOff tableOff : Nat}
    {in0 cert : List UInt8} {ph : CpcProbHdr} {wsState : CpcState} {wsFact : List (BitVec 32)}
    {factBase : BitVec 64} {Rcert Rph Rst Rin0 Rfact : Mem 64 → Prop}
    (herr0 : Q (0#64, ()) m) (hstepBase : stepBase = certPtr + BitVec.ofNat 64 stepOff)
    (hstepMod4 : stepOff % 4 = 0) (hcertFit : certPtr.toNat + cert.length < 2 ^ 64)
    (hpos4 : (pos + (4 : Val i64)).toNat = pos.toNat + 4)
    (hcertBnd : 4 * (stepOff / 4 + (pos.toNat + 4)) + 4 ≤ cert.length)
    (hmCertOnly : (bytes certPtr cert ⋆ Rcert) m) (hmPh : (bytes in0Ptr ph.toBytes ⋆ Rph) m)
    (hhdrOff : hdrOff + 4 ≤ 64)
    (hslice : (ph.toBytes.drop hdrOff).take 4 = Int.toBytes 4 nSlots.toInt)
    (hmSt : (bytes workPtr wsState.toBytes ⋆ Rst) m) (hstIn0 : wsState.in0_ptr = in0Ptr)
    (htableOff : tableOffBv = BitVec.ofNat 64 tableOff) (htableMod4 : tableOff % 4 = 0)
    (hin0Fit : in0Ptr.toNat + in0.length < 2 ^ 64)
    (htableBnd : tableOff + 4 * nSlots.toNat ≤ in0.length)
    (hmIn0Only : (bytes in0Ptr in0 ⋆ Rin0) m) (hstepLtFact : stepIdx.toNat < wsFact.length)
    (hmFactFront : (array (t := i32) factBase wsFact ⋆ Rfact) m)
    (hMatch : ∀ (slotN : Nat),
      slotN = u32AtBytes cert (stepOff / 4 + (pos + (4 : Val i64)).toNat) →
      slotN < nSlots.toNat →
      BitVec.ofNat 32
        (u32AtBytes in0 (tableOff / 4 + (BitVec.setWidth 64 (BitVec.ofNat 32 slotN)).toNat)) =
        shConcl →
      ∀ m', (array (t := i32) factBase (wsFact.set stepIdx.toNat shConcl) ⋆ Rfact) m' →
        Q (pos + (5 : Val i64), ()) m') :
    wp Γ Q X
      (.call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32"
          (Arg.var stepBase, Arg.var (pos + (4 : Val i64), ()).fst, ()) fun p =>
        .let_ ⟨OpCode.add i64, (Arg.var in0Ptr, Arg.imm (BitVec.ofNat 64 hdrOff), ())⟩ fun p_1 =>
        .load i32 (Arg.var p_1.fst) fun ld =>
        .let_ ⟨OpCode.cmp .uge i32 .bool (by decide), (Arg.var p.fst, Arg.var ld, ())⟩ fun p_2 =>
        .jnz (Arg.var p_2.fst) (.ret (Arg.imm 0, ()))
          (.load i64 (Arg.var workPtr) fun ld =>
          .let_ ⟨OpCode.add i64, (Arg.var ld, Arg.var (tableOffBv, ()).fst, ())⟩ fun p_3 =>
          .let_ ⟨OpCode.zext 32 64, (Arg.var p.fst, ())⟩ fun p =>
          .call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32"
              (Arg.var p_3.fst, Arg.var p.fst, ()) fun p =>
            .let_ ⟨OpCode.cmp .ne i32 .bool (by decide),
                (Arg.var p.fst, Arg.var shConcl, ())⟩ fun p =>
            .jnz (Arg.var p.fst) (.ret (Arg.imm 0, ()))
              (.let_ ⟨OpCode.zext 32 64, (Arg.var stepIdx, ())⟩ fun p =>
              .let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
              .let_ ⟨OpCode.add i64, (Arg.var factBase, Arg.var p.fst, ())⟩ fun p =>
              .store (t := i32) (Arg.var shConcl) (Arg.var p.fst)
                (.let_ ⟨OpCode.add i64, (Arg.var pos, Arg.imm 5, ())⟩ fun p =>
                .ret (Arg.var p.fst, ()))))) m := by
  refine wp_call_rd_u32_ext hRd32 (stepOff / 4) hmCertOnly
    (by dsimp only [Arg.val]; rw [hstepBase]; congr 1; congr 1; omega)
    hcertFit (by dsimp only [Arg.val]; rw [hpos4]; omega) ?_; try c0_hstraight
  refine wp_load_hdr64_u32 hdrOff hmPh (congrArg (_ + ·) rfl) ph.toBytes_length hhdrOff hslice ?_
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hslotB => ?_)
  let slotN := u32AtBytes cert (stepOff / 4 + (pos + (4 : Val i64)).toNat)
  have hslotBv : (BitVec.ofNat 32 slotN).toNat = slotN := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
  have hslotLt : slotN < nSlots.toNat := by
    rw [← hslotBv]; exact arg_ule_false_ext hslotB
  clear hslotB; try c0_hstraight
  refine wp_load_state_0 hmSt rfl ?_; try c0_hstraight; rw [hstIn0, htableOff]
  refine wp_call_rd_u32_ext hRd32 (tableOff / 4) hmIn0Only
    (by dsimp only [Arg.val]; congr 1; congr 1; omega) hin0Fit
    (by dsimp only [Arg.val]; rw [bv32_setWidth64_toNat, hslotBv]; omega) ?_; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun heqB => ?_)
  have heq : BitVec.ofNat 32
      (u32AtBytes in0 (tableOff / 4 + (BitVec.setWidth 64 (BitVec.ofNat 32 slotN)).toNat)) =
      shConcl := bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at heqB; exact heqB)
  clear heqB; try c0_hstraight
  refine wp_store_u32_arr factBase stepIdx.toNat hstepLtFact hmFactFront
    (u32_idx_addr factBase stepIdx) fun m' hmFact' => ?_
  c0_hfast_nogrp_nobound; exact hMatch slotN rfl hslotLt heq m' hmFact'

private theorem wp_one_step_push_stores_ext {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {workPtr factBase scopeBase pos : Val i64} {stepIdx shConcl : Val i32}
    {wsState : CpcState} {wsFact wsScope : List (BitVec 32)} {Rrest : Mem 64 → Prop}
    (hd2Lt : 2 * wsState.cur_depth.toNat + 1 < wsScope.length)
    (hstepLtFact : stepIdx.toNat < wsFact.length)
    (hmSt : (bytes workPtr wsState.toBytes ⋆
      (array (t := i32) factBase wsFact ⋆ array (t := i32) scopeBase wsScope ⋆ Rrest)) m)
    (hmSc0 : (array (t := i32) scopeBase wsScope ⋆
      (bytes workPtr wsState.toBytes ⋆ array (t := i32) factBase wsFact ⋆ Rrest)) m)
    (hDone : ∀ m4,
      (array (t := i32) factBase (wsFact.set stepIdx.toNat shConcl) ⋆
        (bytes workPtr (wsState.set_cur_depth (wsState.cur_depth + (1 : Val i32))).toBytes ⋆
         array (t := i32) scopeBase ((wsScope.set (2 * wsState.cur_depth.toNat) shConcl).set
           (2 * wsState.cur_depth.toNat + 1) stepIdx) ⋆ Rrest)) m4 →
      Q (pos + (4 : Val i64), ()) m4) :
    wp Γ Q X
      (.load i32 (Arg.var (workPtr + (120 : Val i64), ()).fst) fun ld =>
        .let_ ⟨OpCode.zext 32 64, (Arg.var ld, ())⟩ fun p =>
        .let_ ⟨OpCode.shl i64, (Arg.var p.fst, Arg.imm 1, ())⟩ fun p =>
        .let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
        .let_ ⟨OpCode.add i64, (Arg.var scopeBase, Arg.var p.fst, ())⟩ fun p =>
        .store (t := i32) (Arg.var shConcl) (Arg.var p.fst)
          (.let_ ⟨OpCode.zext 32 64, (Arg.var ld, ())⟩ fun p =>
          .let_ ⟨OpCode.shl i64, (Arg.var p.fst, Arg.imm 1, ())⟩ fun p =>
          .let_ ⟨OpCode.add i64, (Arg.var p.fst, Arg.imm 1, ())⟩ fun p =>
          .let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
          .let_ ⟨OpCode.add i64, (Arg.var scopeBase, Arg.var p.fst, ())⟩ fun p =>
          .store (t := i32) (Arg.var stepIdx) (Arg.var p.fst)
            (.let_ ⟨OpCode.add i32, (Arg.var ld, Arg.imm 1, ())⟩ fun p =>
            .let_ ⟨OpCode.add i64, (Arg.var workPtr, Arg.imm 120, ())⟩ fun p_1 =>
            .store (t := i32) (Arg.var p.fst) (Arg.var p_1.fst)
              (.let_ ⟨OpCode.zext 32 64, (Arg.var stepIdx, ())⟩ fun p =>
              .let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
              .let_ ⟨OpCode.add i64, (Arg.var factBase, Arg.var p.fst, ())⟩ fun p =>
              .store (t := i32) (Arg.var shConcl) (Arg.var p.fst)
                (.let_ ⟨OpCode.add i64, (Arg.var pos, Arg.imm 4, ())⟩ fun p =>
                .ret (Arg.var p.fst, ())))))) m := by
  refine wp_load_state_u32 120 hmSt (congrArg (_ + ·) rfl) (by decide)
    wsState.slice_cur_depth ?_; try c0_hstraight
  let d := wsState.cur_depth
  refine wp_store_u32_arr scopeBase (2 * d.toNat) (by dsimp only [d]; omega) hmSc0
    (scope_even_addr scopeBase d) fun m1 hmSc1 => ?_; try c0_hstraight
  refine wp_store_u32_arr scopeBase (2 * d.toNat + 1)
    (by rw [List.length_set]; exact hd2Lt) hmSc1 (scope_odd_addr scopeBase d) fun m2 hmSc2 => ?_
  try c0_hstraight
  have hmSt2 : (bytes workPtr wsState.toBytes ⋆
      (array (t := i32) factBase wsFact ⋆
       array (t := i32) scopeBase ((wsScope.set (2 * d.toNat) shConcl).set
         (2 * d.toNat + 1) stepIdx) ⋆ Rrest)) m2 := sep_cast hmSc2 (by ac_rfl)
  refine wp_store_state_u32 120 hmSt2 (congrArg (_ + ·) rfl) (by decide)
    (wsState.set_cur_depth_toBytes _) fun m3 hmSt3 => ?_; try c0_hstraight
  have hmFact3 : (array (t := i32) factBase wsFact ⋆
      (bytes workPtr (wsState.set_cur_depth (d + (1 : Val i32))).toBytes ⋆
       array (t := i32) scopeBase ((wsScope.set (2 * d.toNat) shConcl).set
         (2 * d.toNat + 1) stepIdx) ⋆ Rrest)) m3 := sep_cast hmSt3 (by ac_rfl)
  refine wp_store_u32_arr factBase stepIdx.toNat hstepLtFact hmFact3
    (u32_idx_addr factBase stepIdx) fun m4 hmFact4 => ?_
  c0_hfast_nogrp_nobound; exact hDone m4 hmFact4

private theorem wp_one_step_pop_exec_ext {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hImplies : Γ.Has "cpc_is_implies_node" cpcIsImpliesNodeSpec)
    (hClear : Γ.Has "cpc_clear_facts" cpcClearFactsSpec)
    {workPtr stepBase pos in0Ptr certPtr factBase scopeBase : Val i64}
    {stepIdx shConcl : Val i32} {stepOff : Nat}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {wsState : CpcState} {wsFact wsScope : List (BitVec 32)}
    {Rcert Rbufs Rrest : Mem 64 → Prop}
    (herr0 : Q (0#64, ()) m)
    (hdagTrue : RawDagFramed true in0Ptr in0 certPtr cert)
    (hsp : splitIn0 in0 = some (p, rom)) (hdc : decodeCert cert = some c)
    (hpNodesSz : p.nodes.size = p.header.nNodes.toNat)
    (hcNodesSz : c.nodesX.size = c.header.nNodesX.toNat)
    (hconclLt : shConcl.toNat < p.header.nNodes.toNat + c.header.nNodesX.toNat)
    (hstepBase : stepBase = certPtr + BitVec.ofNat 64 stepOff)
    (hstepMod4 : stepOff % 4 = 0) (hcertFit : certPtr.toNat + cert.length < 2 ^ 64)
    (hpos4 : (pos + (4 : Val i64)).toNat = pos.toNat + 4)
    (hcertBnd : 4 * (stepOff / 4 + (pos.toNat + 4)) + 4 ≤ cert.length)
    (hstIn0 : wsState.in0_ptr = in0Ptr) (hstCert : wsState.cert_ptr = certPtr)
    (hcdPos : 1 ≤ wsState.cur_depth.toNat)
    (hscopeLen : wsScope.length = 2 * c.header.maxDepth.toNat)
    (hcdLeMax : wsState.cur_depth.toNat ≤ c.header.maxDepth.toNat)
    (hscopeBnd : ∀ sc ∈ decodeRawScopes wsScope wsState.cur_depth.toNat, sc.1 < stepIdx.toNat)
    (hstepLtFact : stepIdx.toNat < wsFact.length)
    (hfactBaseFit : factBase.toNat + 4 * wsFact.length < 2 ^ 64)
    (hstepMax : stepIdx.toNat < noneId.toNat)
    (hprem0Raw :
      let prem0N := u32AtBytes cert (stepOff / 4 + pos.toNat + 4 + 0)
      prem0N < stepIdx.toNat ∧ wsFact.getD prem0N 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)
    (hmCertOnly : (bytes certPtr cert ⋆ Rcert) m)
    (hmBufs : (cpcBufs true in0Ptr in0 certPtr cert ⋆ Rbufs) m)
    (hmSt : (bytes workPtr wsState.toBytes ⋆
      (array (t := i32) factBase wsFact ⋆ array (t := i32) scopeBase wsScope ⋆ Rrest)) m)
    (hDone : ∀ (htop2Lt : 2 * (wsState.cur_depth - 1#32).toNat + 1 < wsScope.length),
      u32AtBytes cert (stepOff / 4 + (pos + (4 : Val i64)).toNat) < stepIdx.toNat →
      wsFact.getD (u32AtBytes cert (stepOff / 4 + (pos + (4 : Val i64)).toNat))
        0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
      ∀ (hprem0LtF : u32AtBytes cert (stepOff / 4 + (pos + (4 : Val i64)).toNat) < wsFact.length),
      isImpliesNodeB p c (UInt32.ofBitVec shConcl)
        (UInt32.ofBitVec (wsScope[2 * (wsState.cur_depth - 1#32).toNat]'(by omega)))
        (UInt32.ofBitVec (wsFact[u32AtBytes cert (stepOff / 4 + (pos + (4 : Val i64)).toNat)]'
          hprem0LtF)) = true →
      ∀ m3,
        (bytes workPtr (wsState.set_cur_depth (wsState.cur_depth - 1#32)).toBytes ⋆
          (array (t := i32) factBase
            ((clearFactsRange wsFact
              (wsScope[2 * (wsState.cur_depth - 1#32).toNat + 1]'htop2Lt).toNat
              stepIdx.toNat).set stepIdx.toNat shConcl) ⋆
           array (t := i32) scopeBase wsScope ⋆ Rrest)) m3 →
        Q (pos + (5 : Val i64), ()) m3) :
    wp Γ Q X
      (.load i32 (Arg.var (workPtr + (120 : Val i64), ()).fst) fun ld =>
        .let_ ⟨OpCode.sub i32, (Arg.var ld, Arg.imm 1, ())⟩ fun p =>
        .let_ ⟨OpCode.zext 32 64, (Arg.var p.fst, ())⟩ fun p_1 =>
        .let_ ⟨OpCode.shl i64, (Arg.var p_1.fst, Arg.imm 1, ())⟩ fun p_2 =>
        .let_ ⟨OpCode.mul i64, (Arg.var p_2.fst, Arg.imm 4, ())⟩ fun p_3 =>
        .let_ ⟨OpCode.add i64, (Arg.var scopeBase, Arg.var p_3.fst, ())⟩ fun p_4 =>
        .load i32 (Arg.var p_4.fst) fun ld =>
        .let_ ⟨OpCode.zext 32 64, (Arg.var p.fst, ())⟩ fun p_5 =>
        .let_ ⟨OpCode.shl i64, (Arg.var p_5.fst, Arg.imm 1, ())⟩ fun p_6 =>
        .let_ ⟨OpCode.add i64, (Arg.var p_6.fst, Arg.imm 1, ())⟩ fun p_7 =>
        .let_ ⟨OpCode.mul i64, (Arg.var p_7.fst, Arg.imm 4, ())⟩ fun p_8 =>
        .let_ ⟨OpCode.add i64, (Arg.var scopeBase, Arg.var p_8.fst, ())⟩ fun p_9 =>
        .load i32 (Arg.var p_9.fst) fun ld_1 =>
        .let_ ⟨OpCode.add i64, (Arg.var pos, Arg.imm 4, ())⟩ fun p_10 =>
        .call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32"
            (Arg.var stepBase, Arg.var p_10.fst, ()) fun p_11 =>
          .let_ ⟨OpCode.zext 32 64, (Arg.var p_11.fst, ())⟩ fun p_12 =>
          .let_ ⟨OpCode.mul i64, (Arg.var p_12.fst, Arg.imm 4, ())⟩ fun p_13 =>
          .let_ ⟨OpCode.add i64, (Arg.var factBase, Arg.var p_13.fst, ())⟩ fun p_14 =>
          .load i32 (Arg.var p_14.fst) fun ld_2 =>
          .load i64 (Arg.var workPtr) fun ld_3 =>
          .let_ ⟨OpCode.add i64, (Arg.var workPtr, Arg.imm 16, ())⟩ fun p_15 =>
          .load i64 (Arg.var p_15.fst) fun ld_4 =>
          .call (as := [i64, i64, i32, i32, i32]) (bs := [i64]) "cpc_is_implies_node"
              (Arg.var ld_3, Arg.var ld_4, Arg.var shConcl, Arg.var ld, Arg.var ld_2, ())
              fun p_16 =>
            .let_ ⟨OpCode.cmp .eq i64 .bool (by decide),
                (Arg.var p_16.fst, Arg.imm 0, ())⟩ fun p_17 =>
            .jnz (Arg.var p_17.fst) (.ret (Arg.imm 0, ()))
              (.call (as := [i64, i32, i32]) (bs := []) "cpc_clear_facts"
                  (Arg.var factBase, Arg.var ld_1, Arg.var stepIdx, ()) fun _ =>
                .let_ ⟨OpCode.zext 32 64, (Arg.var stepIdx, ())⟩ fun p_18 =>
                .let_ ⟨OpCode.mul i64, (Arg.var p_18.fst, Arg.imm 4, ())⟩ fun p_19 =>
                .let_ ⟨OpCode.add i64, (Arg.var factBase, Arg.var p_19.fst, ())⟩ fun p_20 =>
                .store (t := i32) (Arg.var shConcl) (Arg.var p_20.fst)
                  (.let_ ⟨OpCode.add i64, (Arg.var workPtr, Arg.imm 120, ())⟩ fun p_21 =>
                  .store (t := i32) (Arg.var p.fst) (Arg.var p_21.fst)
                    (.let_ ⟨OpCode.add i64, (Arg.var pos, Arg.imm 5, ())⟩ fun p_22 =>
                    .ret (Arg.var p_22.fst, ()))))) m := by
  have hmSc0 : (array (t := i32) scopeBase wsScope ⋆
      (bytes workPtr wsState.toBytes ⋆ array (t := i32) factBase wsFact ⋆ Rrest)) m :=
    sep_cast hmSt (by ac_rfl)
  have hmFactFront : (array (t := i32) factBase wsFact ⋆
      (bytes workPtr wsState.toBytes ⋆ array (t := i32) scopeBase wsScope ⋆ Rrest)) m :=
    sep_cast hmSt (by ac_rfl)
  refine wp_load_state_u32 120 hmSt (congrArg (_ + ·) rfl) (by decide)
    wsState.slice_cur_depth ?_; try c0_hstraight
  let topD : BitVec 32 := wsState.cur_depth - 1#32
  have htopDNat : topD.toNat = wsState.cur_depth.toNat - 1 :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr hcdPos)
  have htop2Lt : 2 * topD.toNat + 1 < wsScope.length := by rw [hscopeLen]; omega
  refine wp_load_u32_arr scopeBase (2 * topD.toNat) (by omega) hmSc0
    (scope_even_addr scopeBase topD) ?_; try c0_hstraight
  refine wp_load_u32_arr scopeBase (2 * topD.toNat + 1) htop2Lt hmSc0
    (scope_odd_addr scopeBase topD) ?_; try c0_hstraight
  let asmTid := wsScope[2 * topD.toNat]'(by omega)
  let pushIdx := wsScope[2 * topD.toNat + 1]'htop2Lt
  have hpushLtStep : pushIdx.toNat < stepIdx.toNat := by
    have hcdSucc : wsState.cur_depth.toNat = topD.toNat + 1 := by omega
    exact hscopeBnd (pushIdx.toNat, UInt32.ofBitVec asmTid)
      (by rw [hcdSucc, decodeRawScopes_pop htop2Lt]; exact List.mem_cons_self ..)
  refine wp_call_rd_u32_ext hRd32 (stepOff / 4) hmCertOnly
    (by dsimp only [Arg.val]; rw [hstepBase]; congr 1; congr 1; omega)
    hcertFit (by dsimp only [Arg.val]; rw [hpos4]; omega) ?_; try c0_hstraight
  let prem0N := u32AtBytes cert (stepOff / 4 + (pos + (4 : Val i64)).toNat)
  have hprem0Eq : prem0N = u32AtBytes cert (stepOff / 4 + pos.toNat + 4 + 0) := by
    dsimp only [prem0N]; congr 1; omega
  rcases hprem0Raw with ⟨hprem0LtS, hprem0NeNone⟩
  rw [← hprem0Eq] at hprem0LtS hprem0NeNone
  have hprem0LtF : prem0N < wsFact.length := Nat.lt_of_lt_of_le hprem0LtS (Nat.le_of_lt hstepLtFact)
  have hprem0Bv : (BitVec.ofNat 32 prem0N).toNat = prem0N := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
  refine wp_load_u32_arr factBase prem0N hprem0LtF hmFactFront
    (by dsimp only [Arg.val]; rw [u32_idx_addr, hprem0Bv]) ?_; try c0_hstraight
  refine wp_load_state_0 hmSt rfl ?_; try c0_hstraight
  refine wp_load_state_u64 16 hmSt (congrArg (_ + ·) rfl) (by decide) wsState.slice_cert_ptr ?_
  try c0_hstraight
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [hstIn0, hstCert]; apply hImplies
  refine ⟨p, c, in0, cert, _, hdagTrue, ⟨rom, hsp⟩, hdc,
    by rw [hpNodesSz, hcNodesSz]; exact hconclLt, hmBufs, ?_⟩; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun himpB => ?_)
  have himpOk := arg_eq_zero64_false_ext himpB
  clear himpB; try c0_hstraight
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hClear
  refine ⟨wsFact, _, hfactBaseFit, Nat.le_of_lt hpushLtStep, Nat.le_of_lt hstepLtFact, hstepMax,
    hmFactFront, fun m1 hmCl => ?_⟩; try c0_hstraight
  have hcfLen : (clearFactsRange wsFact pushIdx.toNat stepIdx.toNat).length = wsFact.length := by
    simp [clearFactsRange]
  refine wp_store_u32_arr factBase stepIdx.toNat (by rw [hcfLen]; exact hstepLtFact) hmCl
    (u32_idx_addr factBase stepIdx) fun m2 hmFact2 => ?_
  try c0_hstraight
  have hmSt2 : (bytes workPtr wsState.toBytes ⋆
      (array (t := i32) factBase ((clearFactsRange wsFact pushIdx.toNat stepIdx.toNat).set
         stepIdx.toNat shConcl) ⋆ array (t := i32) scopeBase wsScope ⋆ Rrest)) m2 := by
    dsimp only [Arg.val, pushIdx] at hmFact2 ⊢; exact sep_cast hmFact2 (by ac_rfl)
  refine wp_store_state_u32 120 hmSt2 (congrArg (_ + ·) rfl) (by decide)
    (wsState.set_cur_depth_toBytes _) fun m3 hmSt3 => ?_
  c0_hfast_nogrp_nobound
  exact hDone htop2Lt hprem0LtS hprem0NeNone hprem0LtF himpOk m3 hmSt3

private theorem nonctrl_stepOkExt {modeFlags : BitVec 64} {R : RawStepRulePred}
    {p : Prob} {c : Cert} {allNodes : Array ValidNodeInfo}
    {stepIdx : BitVec 32} {pos : BitVec 64} {ws : CpcWork} {s : StepRec}
    {sh : CpcStepHdr} {stepOp : StepOp} {premTerms₀ : List TermId}
    (hnonCtrlRange : (sh.opc_flags &&& 0xFFFF#32).toNat = 0 ∨
      4 < (sh.opc_flags &&& 0xFFFF#32).toNat)
    (hstepOp : StepOp.ofUInt16? s.header.opc = some stepOp)
    (hopcNat : s.header.opc.toNat = (sh.opc_flags &&& 0xFFFF#32).toNat)
    (hnPremEq : sh.n_prem.toNat = s.header.nPrem.toNat)
    (hnArgEq : sh.n_arg.toNat = s.header.nArg.toNat)
    (hpos4 : (pos + (4 : Val i64)).toNat = pos.toNat + 4)
    (hnextLe : pos.toNat + 4 + s.header.nPrem.toNat + s.header.nArg.toNat ≤
      c.header.stepWords.toNat)
    (hstepLtFact : stepIdx.toNat < ws.fact.length)
    (hconclNeNone : sh.concl ≠ 0xFFFFFFFF#32)
    (hconclW : s.header.concl = UInt32.ofBitVec sh.concl)
    (hsFrame : s.frameValidB = true)
    (hconclLtAll : s.header.concl.toNat < allNodes.size)
    (hconclBool : (allNodes[s.header.concl.toNat]'hconclLtAll).sort = .bool)
    (hflModeOk : rawStepFlagsOkMode modeFlags stepOp s.header.flags = true)
    (hres₀ : rawResolvePrems? stepIdx.toNat (decodeRawFacts ws.fact stepIdx.toNat)
      s.prems.toList = some premTerms₀)
    (hRjust : ∀ (opc : StepOp) (premTerms : List TermId),
      StepOp.ofUInt16? s.header.opc = some opc →
      opc ≠ .assume → opc ≠ .lemma → opc ≠ .push → opc ≠ .pop →
      rawResolvePrems? stepIdx.toNat (decodeRawFacts ws.fact stepIdx.toNat)
        s.prems.toList = some premTerms →
      R p c s premTerms) :
    (pos + (4 : Val i64) + BitVec.setWidth 64 sh.n_prem +
      BitVec.setWidth 64 sh.n_arg).toNat =
      pos.toNat + 4 + s.header.nPrem.toNat + s.header.nArg.toNat ∧
    RawStepOkExt modeFlags R p c allNodes stepIdx.toNat
      (decodeRawFacts ws.fact stepIdx.toNat)
      (decodeRawScopes ws.scope ws.state.cur_depth.toNat) s
      (decodeRawFacts (ws.fact.set stepIdx.toNat sh.concl) (stepIdx.toNat + 1))
      (decodeRawScopes ws.scope ws.state.cur_depth.toNat) := by
  have hcode : stepOp.toUInt16.toNat = (sh.opc_flags &&& 0xFFFF#32).toNat := by
    rw [stepOp_toUInt16_of_ofUInt16? hstepOp, hopcNat]
  have hnotCtrl : stepOp ≠ .assume ∧ stepOp ≠ .lemma ∧ stepOp ≠ .push ∧ stepOp ≠ .pop :=
    ⟨fun h => by subst h; change 1 = _ at hcode; omega,
     fun h => by subst h; change 2 = _ at hcode; omega,
     fun h => by subst h; change 3 = _ at hcode; omega,
     fun h => by subst h; change 4 = _ at hcode; omega⟩
  have hswLt : c.header.stepWords.toNat < 2 ^ 32 := c.header.stepWords.toBitVec.isLt
  have hp1 : (pos + (4 : Val i64) + BitVec.setWidth 64 sh.n_prem).toNat =
      pos.toNat + 4 + s.header.nPrem.toNat := by
    rw [bv64_add_toNat (by rw [hpos4, bv32_setWidth64_toNat, hnPremEq]; omega),
      hpos4, bv32_setWidth64_toNat, hnPremEq]
  refine ⟨by rw [bv64_add_toNat (by rw [hp1, bv32_setWidth64_toNat, hnArgEq]; omega),
      hp1, bv32_setWidth64_toNat, hnArgEq], ?_⟩
  have hRf := hRjust stepOp premTerms₀ hstepOp hnotCtrl.1 hnotCtrl.2.1 hnotCtrl.2.2.1
    hnotCtrl.2.2.2 hres₀
  have hPush : decodeRawFacts (ws.fact.set stepIdx.toNat sh.concl) (stepIdx.toNat + 1) =
      (decodeRawFacts ws.fact stepIdx.toNat).push (some s.header.concl) := by
    rw [decodeRawFacts_push hstepLtFact hconclNeNone, ← hconclW]
  refine ⟨hsFrame, ⟨hconclLtAll, hconclBool⟩, stepOp, premTerms₀, hstepOp, hflModeOk, hres₀, ?_⟩
  cases stepOp with
  | assume => exact absurd rfl hnotCtrl.1
  | lemma => exact absurd rfl hnotCtrl.2.1
  | push => exact absurd rfl hnotCtrl.2.2.1
  | pop => exact absurd rfl hnotCtrl.2.2.2
  | _ => exact ⟨hRf, hPush, rfl⟩

private theorem finish_one_step_fact_ext {modeFlags : BitVec 64} {R : RawStepRulePred}
    {in0Ptr in0Len certPtr certLen workPtr workLen : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {c : Cert} {allNodes : Array ValidNodeInfo}
    {wl : WorkLayout} {stepIdx : BitVec 32} {pos nextPos : BitVec 64}
    {ws : CpcWork} {s : StepRec} {shConcl : BitVec 32}
    {F : Mem 64 → Prop} {Q : Post [i64]} {mF : Mem 64}
    (hQ : ∀ (np : BitVec 64) (m1 : Mem 64),
      (np = 0#64 → (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m1) →
      (np ≠ 0#64 → ∃ ws' : CpcWork,
        RawStepLoopInvExt in0Ptr in0Len certPtr certLen workPtr workLen cert
          p c (stepIdx.toNat + 1) np.toNat ws' ∧
        ReplayWorkInvExt modeFlags R p c allNodes ws' (stepIdx.toNat + 1) ∧
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws' ⋆ F) m1) →
      Q (np, ()) m1)
    (hinvOrig : RawStepLoopInvExt in0Ptr in0Len certPtr certLen workPtr workLen cert
      p c stepIdx.toNat pos.toNat ws)
    (hrep : ReplayWorkInvExt modeFlags R p c allNodes ws stepIdx.toNat)
    (hsAt : c.steps[stepIdx.toNat]? = some s)
    (hstepLt : stepIdx.toNat < c.header.nSteps.toNat)
    (hstepLtFact : stepIdx.toNat < ws.fact.length)
    (hconclLt : shConcl.toNat < p.header.nNodes.toNat + c.header.nNodesX.toNat)
    (hnextPosEnc : pos.toNat + (4 + s.header.nPrem.toNat + s.header.nArg.toNat) +
      (encodeSteps (c.steps.toList.drop (stepIdx.toNat + 1))).length = c.header.stepWords.toNat)
    (hwalkNext : RawStepsWalk cert c.header.layout.stepOff
      (pos.toNat + 4 + s.header.nPrem.toNat + s.header.nArg.toNat)
      (c.header.nSteps.toNat - (stepIdx.toNat + 1)) c.header.stepWords.toNat)
    (hnpNat : nextPos.toNat = pos.toNat + 4 + s.header.nPrem.toNat + s.header.nArg.toNat)
    (hStepExt : RawStepOkExt modeFlags R p c allNodes stepIdx.toNat
      (decodeRawFacts ws.fact stepIdx.toNat)
      (decodeRawScopes ws.scope ws.state.cur_depth.toNat) s
      (decodeRawFacts (ws.fact.set stepIdx.toNat shConcl) (stepIdx.toNat + 1))
      (decodeRawScopes ws.scope ws.state.cur_depth.toNat))
    (hmFact' : (array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff)
        (ws.fact.set stepIdx.toNat shConcl) ⋆
      (bytes workPtr ws.state.toBytes ⋆
       array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
       Ws.Rest (cpcWorkSchema workPtr wl (workLen.toNat - wl.scratchOff)).toSetLens.toStateLens
         ws [.state, .fact, .scope] ⋆
       bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) mF) :
    Q (nextPos, ()) mF := by
  have hne0 : nextPos ≠ 0#64 := fun hz => by
    have h0 : nextPos.toNat = 0 := by rw [hz]; rfl
    omega
  apply hQ nextPos mF (fun hz => absurd hz hne0); intro _
  let S := cpcWorkSchema workPtr wl (workLen.toNat - wl.scratchOff)
  let ws' : CpcWork := Ws.Store.set (S := S) ws .fact (ws.fact.set stepIdx.toNat shConcl)
  have hSt : ws'.state = ws.state := rfl
  have hF : ws'.fact = ws.fact.set stepIdx.toNat shConcl := rfl
  have hSc : ws'.scope = ws.scope := rfl
  have hMk : ws'.mark = ws.mark := rfl
  have hmFocus' : (bytes workPtr ws'.state.toBytes ⋆
      (array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws'.fact ⋆
       (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws'.scope ⋆
        (Ws.Rest S.toSetLens.toStateLens ws [.state, .fact, .scope] ⋆
         (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F))))) mF :=
    sep_cast hmFact' (by rw [hSt, hF, hSc]; ac_rfl)
  have hmWs' := cpcWork_unfocus3_mem
    (Ws.AgreeOutside.mono (sub₁ := [.fact]) (by decide)
      (SetLens.agreeOutside_set1 S.toSetLens ws .fact _)) hmFocus'
  rcases hinvOrig with ⟨_, hcdLe, hstEq, hfL, hscL, hmL, hmT, hfBnd, hscBnd, _, _⟩
  have hinv' : RawStepLoopInvExt in0Ptr in0Len certPtr certLen workPtr workLen cert p c
      (stepIdx.toNat + 1) nextPos.toNat ws' := by
    refine ⟨by omega, by rw [hSt]; exact hcdLe, by rw [hSt]; exact hstEq,
      by rw [hF, List.length_set, hfL], by rw [hSc]; exact hscL,
      by rw [hMk]; exact hmL, by rw [hMk]; exact hmT, fun j hj hne => ?_,
      fun sc hsc => Nat.lt_trans (hscBnd sc (by rwa [hSc, hSt] at hsc)) (Nat.lt_succ_self _),
      by rw [hnpNat, show pos.toNat + 4 + s.header.nPrem.toNat + s.header.nArg.toNat =
        pos.toNat + (4 + s.header.nPrem.toNat + s.header.nArg.toNat) by omega]; exact hnextPosEnc,
      by rw [hnpNat]; exact hwalkNext⟩
    rw [hF] at hne ⊢
    by_cases hjs : j = stepIdx.toNat
    · subst hjs
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hstepLtFact, Option.getD_some]
      exact hconclLt
    · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hjs)] at hne ⊢
      exact hfBnd j (by omega) hne
  exact ⟨ws', hinv', replayWorkInvExt_step hrep hsAt hStepExt, sep_cast hmWs' (by ac_rfl)⟩

private theorem finish_one_step_push_ext {modeFlags : BitVec 64} {R : RawStepRulePred}
    {in0Ptr in0Len certPtr certLen workPtr workLen : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {c : Cert} {allNodes : Array ValidNodeInfo}
    {wl : WorkLayout} {stepIdx : BitVec 32} {pos : BitVec 64}
    {ws : CpcWork} {s : StepRec} {shConcl : BitVec 32}
    {F : Mem 64 → Prop} {Q : Post [i64]} {m4 : Mem 64}
    (hQ : ∀ (np : BitVec 64) (m1 : Mem 64),
      (np = 0#64 → (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m1) →
      (np ≠ 0#64 → ∃ ws' : CpcWork,
        RawStepLoopInvExt in0Ptr in0Len certPtr certLen workPtr workLen cert
          p c (stepIdx.toNat + 1) np.toNat ws' ∧
        ReplayWorkInvExt modeFlags R p c allNodes ws' (stepIdx.toNat + 1) ∧
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws' ⋆ F) m1) →
      Q (np, ()) m1)
    (hinvOrig : RawStepLoopInvExt in0Ptr in0Len certPtr certLen workPtr workLen cert
      p c stepIdx.toNat pos.toNat ws)
    (hrep : ReplayWorkInvExt modeFlags R p c allNodes ws stepIdx.toNat)
    (hsAt : c.steps[stepIdx.toNat]? = some s)
    (hstepLt : stepIdx.toNat < c.header.nSteps.toNat)
    (hstepLtFact : stepIdx.toNat < ws.fact.length)
    (hscopeLen : ws.scope.length = 2 * c.header.maxDepth.toNat)
    (hdLtMax : ws.state.cur_depth.toNat < c.header.maxDepth.toNat)
    (hconclLt : shConcl.toNat < p.header.nNodes.toNat + c.header.nNodesX.toNat)
    (hconclNeNone : shConcl ≠ 0xFFFFFFFF#32)
    (hconclW : s.header.concl = UInt32.ofBitVec shConcl)
    (hpos4 : (pos + (4 : Val i64)).toNat = pos.toNat + 4)
    (hnextPosEnc : pos.toNat + (4 + s.header.nPrem.toNat + s.header.nArg.toNat) +
      (encodeSteps (c.steps.toList.drop (stepIdx.toNat + 1))).length = c.header.stepWords.toNat)
    (hwalkNext : RawStepsWalk cert c.header.layout.stepOff
      (pos.toNat + 4 + s.header.nPrem.toNat + s.header.nArg.toNat)
      (c.header.nSteps.toNat - (stepIdx.toNat + 1)) c.header.stepWords.toNat)
    (hstepOp : StepOp.ofUInt16? s.header.opc = some .push)
    (hflagsZero : s.header.flags = stepFlagNone) (hsFrame : s.frameValidB = true)
    (hconclLtAll : s.header.concl.toNat < allNodes.size)
    (hconclBool : (allNodes[s.header.concl.toNat]'hconclLtAll).sort = .bool)
    (hpremsOkB : (s.prems.toList.all fun pf =>
      pf.toNat < stepIdx.toNat &&
      match (decodeRawFacts ws.fact stepIdx.toNat)[pf.toNat]? with
      | some (some _) => true
      | _ => false) = true)
    (hnp0 : s.header.nPrem.toNat = 0) (hna0 : s.header.nArg.toNat = 0)
    (hpremsEmpty : s.prems.size = 0) (hargsEmpty : s.args.size = 0)
    (hmFact4 : (array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff)
        (ws.fact.set stepIdx.toNat shConcl) ⋆
      (bytes workPtr (ws.state.set_cur_depth (ws.state.cur_depth + (1 : Val i32))).toBytes ⋆
       array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff)
         ((ws.scope.set (2 * ws.state.cur_depth.toNat) shConcl).set
           (2 * ws.state.cur_depth.toNat + 1) stepIdx) ⋆
       (Ws.Rest (cpcWorkSchema workPtr wl (workLen.toNat - wl.scratchOff)).toSetLens.toStateLens
         ws [.state, .fact, .scope] ⋆
        bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F))) m4) :
    Q (pos + (4 : Val i64), ()) m4 := by
  have hpos4Ne0 : pos + (4 : Val i64) ≠ 0#64 := fun hz => by
    have h0 : (pos + (4 : Val i64)).toNat = 0 := by rw [hz]; rfl
    omega
  apply hQ (pos + (4 : Val i64)) m4 (fun hz => absurd hz hpos4Ne0); intro _
  let d := ws.state.cur_depth
  let st' := ws.state.set_cur_depth (d + 1#32)
  let fact' := ws.fact.set stepIdx.toNat shConcl
  let scope' := (ws.scope.set (2 * d.toNat) shConcl).set (2 * d.toNat + 1) stepIdx
  let S := cpcWorkSchema workPtr wl (workLen.toNat - wl.scratchOff)
  let ws' : CpcWork := Ws.Store.set (S := S) (Ws.Store.set (S := S)
    (Ws.Store.set (S := S) ws .state st') .fact fact') .scope scope'
  have hSt : ws'.state = st' := rfl
  have hF : ws'.fact = fact' := rfl
  have hSc : ws'.scope = scope' := rfl
  have hMk : ws'.mark = ws.mark := rfl
  have hmFocus' : (bytes workPtr ws'.state.toBytes ⋆
      (array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws'.fact ⋆
       (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws'.scope ⋆
        (Ws.Rest S.toSetLens.toStateLens ws [.state, .fact, .scope] ⋆
         (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F))))) m4 :=
    sep_cast hmFact4 (by rw [hSt, hF, hSc]; dsimp only [st', fact', scope', d, Val, i32]; ac_rfl)
  have hmWs' := cpcWork_unfocus3_mem
    (SetLens.agreeOutside_set3 S.toSetLens ws .state .fact .scope st' fact' scope') hmFocus'
  rcases hinvOrig with ⟨_, _, hstEq, hfL, hscL, hmL, hmT, hfBnd, hscBnd, _, _⟩
  have hmdLt : c.header.maxDepth.toNat < 2 ^ 32 := c.header.maxDepth.toBitVec.isLt
  have hdLt : d.toNat < c.header.maxDepth.toNat := hdLtMax
  have hd1Nat : (d + 1#32).toNat = d.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by dsimp only [d] at hdLt ⊢; omega)]
  have hinv' : RawStepLoopInvExt in0Ptr in0Len certPtr certLen workPtr workLen cert p c
      (stepIdx.toNat + 1) (pos + (4 : Val i64)).toNat ws' := by
    refine ⟨by omega, by rw [hSt]; change (d + 1#32).toNat ≤ _; omega,
      by rw [hSt]; dsimp only [st']; rw [hstEq]; rfl,
      by rw [hF]; dsimp only [fact']; rw [List.length_set, hfL],
      by rw [hSc]; dsimp only [scope']; rw [List.length_set, List.length_set, hscL],
      by rw [hMk]; exact hmL, by rw [hMk]; exact hmT, fun j hj hne => ?_, fun sc hsc => ?_,
      by rw [hpos4, show pos.toNat + 4 =
        pos.toNat + (4 + s.header.nPrem.toNat + s.header.nArg.toNat) by omega]; exact hnextPosEnc,
      by rw [hpos4, show pos.toNat + 4 =
        pos.toNat + 4 + s.header.nPrem.toNat + s.header.nArg.toNat by omega]; exact hwalkNext⟩
    · rw [hF] at hne ⊢; dsimp only [fact'] at hne ⊢
      by_cases hjs : j = stepIdx.toNat
      · subst hjs
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hstepLtFact, Option.getD_some]
        exact hconclLt
      · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hjs)] at hne ⊢
        exact hfBnd j (by omega) hne
    · rw [hSc, hSt] at hsc; change sc ∈ decodeRawScopes scope' (d + 1#32).toNat at hsc
      rw [hd1Nat, decodeRawScopes_push (by rw [hscL]; omega)] at hsc
      rcases List.mem_cons.mp hsc with rfl | hrest
      · exact Nat.lt_succ_self _
      · exact Nat.lt_trans (hscBnd sc hrest) (Nat.lt_succ_self _)
  have hTr := rawOneStepTransition_push (p := p) (wl := wl) (workPtr := workPtr)
    (workLen := workLen) hsAt hstepLtFact hscopeLen hdLtMax hconclNeNone hconclW
    hstepOp hflagsZero hsFrame hconclLtAll hconclBool hpremsOkB hpremsEmpty hargsEmpty
  rcases hTr with ⟨s', hsAt', hfn⟩; rw [hsAt] at hsAt'; cases Option.some.inj hsAt'
  have hStep := hfn R fun _ _ hopc _ _ hnp _ _ =>
    absurd (Option.some.inj (hopc.symm.trans hstepOp)) hnp
  exact ⟨ws', hinv', replayWorkInvExt_step hrep hsAt (rawStepOkExt_of_rawStepOk hStep),
    sep_cast hmWs' (by ac_rfl)⟩

private theorem finish_one_step_pop_ext {modeFlags : BitVec 64} {R : RawStepRulePred}
    {in0Ptr in0Len certPtr certLen workPtr workLen : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {c : Cert} {allNodes : Array ValidNodeInfo}
    {wl : WorkLayout} {stepIdx : BitVec 32} {pos : BitVec 64}
    {ws : CpcWork} {s : StepRec} {shConcl : BitVec 32} {prem0N : Nat}
    {F : Mem 64 → Prop} {Q : Post [i64]} {m3 : Mem 64}
    (hQ : ∀ (np : BitVec 64) (m1 : Mem 64),
      (np = 0#64 → (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m1) →
      (np ≠ 0#64 → ∃ ws' : CpcWork,
        RawStepLoopInvExt in0Ptr in0Len certPtr certLen workPtr workLen cert
          p c (stepIdx.toNat + 1) np.toNat ws' ∧
        ReplayWorkInvExt modeFlags R p c allNodes ws' (stepIdx.toNat + 1) ∧
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws' ⋆ F) m1) →
      Q (np, ()) m1)
    (hinvOrig : RawStepLoopInvExt in0Ptr in0Len certPtr certLen workPtr workLen cert
      p c stepIdx.toNat pos.toNat ws)
    (hrep : ReplayWorkInvExt modeFlags R p c allNodes ws stepIdx.toNat)
    (hsAt : c.steps[stepIdx.toNat]? = some s)
    (hstepLt : stepIdx.toNat < c.header.nSteps.toNat)
    (hstepLtFact : stepIdx.toNat < ws.fact.length)
    (hcdPos : 1 ≤ ws.state.cur_depth.toNat)
    (hscopeBnd : ∀ sc ∈ decodeRawScopes ws.scope ws.state.cur_depth.toNat, sc.1 < stepIdx.toNat)
    (hconclLt : shConcl.toNat < p.header.nNodes.toNat + c.header.nNodesX.toNat)
    (hconclNeNone : shConcl ≠ 0xFFFFFFFF#32)
    (hconclW : s.header.concl = UInt32.ofBitVec shConcl)
    (hpos5Raw : (pos + (5 : Val i64)).toNat = pos.toNat + 5)
    (hnextPosEnc : pos.toNat + (4 + s.header.nPrem.toNat + s.header.nArg.toNat) +
      (encodeSteps (c.steps.toList.drop (stepIdx.toNat + 1))).length = c.header.stepWords.toNat)
    (hwalkNext : RawStepsWalk cert c.header.layout.stepOff
      (pos.toNat + 4 + s.header.nPrem.toNat + s.header.nArg.toNat)
      (c.header.nSteps.toNat - (stepIdx.toNat + 1)) c.header.stepWords.toNat)
    (hstepOp : StepOp.ofUInt16? s.header.opc = some .pop)
    (hflagsZero : s.header.flags = stepFlagNone) (hsFrame : s.frameValidB = true)
    (hconclLtAll : s.header.concl.toNat < allNodes.size)
    (hconclBool : (allNodes[s.header.concl.toNat]'hconclLtAll).sort = .bool)
    (hpremsOkB : (s.prems.toList.all fun pf =>
      pf.toNat < stepIdx.toNat &&
      match (decodeRawFacts ws.fact stepIdx.toNat)[pf.toNat]? with
      | some (some _) => true
      | _ => false) = true)
    (hnp1 : s.header.nPrem.toNat = 1) (hna0 : s.header.nArg.toNat = 0)
    (hpremsOne : s.prems.size = 1) (hargsEmpty : s.args.size = 0)
    (hprem0Arg : s.prems[0]!.toNat = prem0N)
    (hprem0LtS : prem0N < stepIdx.toNat)
    (hprem0NeNone : ws.fact.getD prem0N 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)
    (htop2Lt : 2 * (ws.state.cur_depth - 1#32).toNat + 1 < ws.scope.length)
    (hprem0LtF : prem0N < ws.fact.length)
    (himpOk : isImpliesNodeB p c (UInt32.ofBitVec shConcl)
      (UInt32.ofBitVec (ws.scope[2 * (ws.state.cur_depth - 1#32).toNat]'(by omega)))
      (UInt32.ofBitVec (ws.fact[prem0N]'hprem0LtF)) = true)
    (hmSt3 : (bytes workPtr (ws.state.set_cur_depth (ws.state.cur_depth - 1#32)).toBytes ⋆
      (array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff)
         ((clearFactsRange ws.fact
           (ws.scope[2 * (ws.state.cur_depth - 1#32).toNat + 1]'htop2Lt).toNat
           stepIdx.toNat).set stepIdx.toNat shConcl) ⋆
       array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
       (Ws.Rest (cpcWorkSchema workPtr wl (workLen.toNat - wl.scratchOff)).toSetLens.toStateLens
         ws [.state, .fact, .scope] ⋆
        bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F))) m3) :
    Q (pos + (5 : Val i64), ()) m3 := by
  have hpos5Ne0 : pos + (5 : Val i64) ≠ 0#64 := fun hz => by
    have h0 : (pos + (5 : Val i64)).toNat = 0 := by rw [hz]; rfl
    omega
  apply hQ (pos + (5 : Val i64)) m3 (fun hz => absurd hz hpos5Ne0); intro _
  let topD := ws.state.cur_depth - 1#32
  let pushIdx := ws.scope[2 * topD.toNat + 1]'htop2Lt
  let st' := ws.state.set_cur_depth topD
  let fact' := (clearFactsRange ws.fact pushIdx.toNat stepIdx.toNat).set stepIdx.toNat shConcl
  let S := cpcWorkSchema workPtr wl (workLen.toNat - wl.scratchOff)
  let ws' : CpcWork := Ws.Store.set (S := S) (Ws.Store.set (S := S) ws .state st') .fact fact'
  have hSt : ws'.state = st' := rfl
  have hF : ws'.fact = fact' := rfl
  have hSc : ws'.scope = ws.scope := rfl
  have hMk : ws'.mark = ws.mark := rfl
  have hmFocus' : (bytes workPtr ws'.state.toBytes ⋆
      (array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws'.fact ⋆
       (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws'.scope ⋆
        (Ws.Rest S.toSetLens.toStateLens ws [.state, .fact, .scope] ⋆
         (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F))))) m3 :=
    sep_cast hmSt3 (by rw [hSt, hF, hSc]; dsimp only [st', fact', pushIdx, topD]; ac_rfl)
  have hmWs' := cpcWork_unfocus3_mem
    (Ws.AgreeOutside.mono (sub₁ := [.state, .fact]) (by decide)
      (SetLens.agreeOutside_set2 S.toSetLens ws .state .fact st' fact')) hmFocus'
  rcases hinvOrig with ⟨_, hcdLe, hstEq, hfL, hscL, hmL, hmT, hfBnd, _, _, _⟩
  have htopDNat : topD.toNat = ws.state.cur_depth.toNat - 1 :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr hcdPos)
  have hcfLen : (clearFactsRange ws.fact pushIdx.toNat stepIdx.toNat).length = ws.fact.length := by
    simp [clearFactsRange]
  have hinv' : RawStepLoopInvExt in0Ptr in0Len certPtr certLen workPtr workLen cert p c
      (stepIdx.toNat + 1) (pos + (5 : Val i64)).toNat ws' := by
    refine ⟨by omega, by rw [hSt]; change topD.toNat ≤ _; omega,
      by rw [hSt]; dsimp only [st']; rw [hstEq]; rfl,
      by rw [hF]; dsimp only [fact']; rw [List.length_set, hcfLen, hfL],
      by rw [hSc]; exact hscL, by rw [hMk]; exact hmL, by rw [hMk]; exact hmT,
      fun j hj hne => ?_, fun sc hsc => ?_,
      by rw [hpos5Raw, show pos.toNat + 5 =
        pos.toNat + (4 + s.header.nPrem.toNat + s.header.nArg.toNat) by omega]; exact hnextPosEnc,
      by rw [hpos5Raw, show pos.toNat + 5 =
        pos.toNat + 4 + s.header.nPrem.toNat + s.header.nArg.toNat by omega]; exact hwalkNext⟩
    · rw [hF] at hne ⊢; dsimp only [fact'] at hne ⊢
      by_cases hjs : j = stepIdx.toNat
      · subst hjs
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_set_self (by rw [hcfLen]; exact hstepLtFact), Option.getD_some]
        exact hconclLt
      · have hjLtS : j < stepIdx.toNat := by omega
        have hjLtCf : j < (clearFactsRange ws.fact pushIdx.toNat stepIdx.toNat).length := by
          rw [hcfLen]; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hjs),
          List.getElem?_eq_getElem hjLtCf, Option.getD_some] at hne ⊢
        simp only [clearFactsRange, List.getElem_ofFn, hjLtS, and_true] at hne ⊢
        by_cases hle : pushIdx.toNat ≤ j
        · simp [hle] at hne
        · simp only [hle, ↓reduceIte] at hne ⊢
          have hgd : ws.fact.getD j 0xFFFFFFFF#32 = ws.fact[j]'(by omega) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          rw [← hgd] at hne ⊢; exact hfBnd j hjLtS hne
    · rw [hSc, hSt] at hsc
      have hcdSucc : ws.state.cur_depth.toNat = topD.toNat + 1 := by omega
      exact Nat.lt_trans (hscopeBnd sc (by
        rw [hcdSucc, decodeRawScopes_pop htop2Lt]; exact List.mem_cons_of_mem _ hsc))
        (Nat.lt_succ_self _)
  have hTr := rawOneStepTransition_pop (wl := wl) (workPtr := workPtr) (workLen := workLen)
    hsAt hstepLtFact hcdPos hscopeBnd hconclNeNone hconclW hstepOp hflagsZero hsFrame
    hconclLtAll hconclBool hpremsOkB hpremsOne hargsEmpty
    hprem0Arg hprem0LtS hprem0NeNone htop2Lt hprem0LtF himpOk
  rcases hTr with ⟨s', hsAt', hfn⟩; rw [hsAt] at hsAt'; cases Option.some.inj hsAt'
  have hStep := hfn R fun _ _ hopc _ _ _ hnq _ =>
    absurd (Option.some.inj (hopc.symm.trans hstepOp)) hnq
  exact ⟨ws', hinv', replayWorkInvExt_step hrep hsAt (rawStepOkExt_of_rawStepOk hStep),
    sep_cast hmWs' (by ac_rfl)⟩

public theorem cpc_replay_one_step_ext_wp (Γ : Env) (R : BitVec 64 → RawStepRulePred)
    (hValidOpc : Γ.Has "cpc_valid_step_opc" cpcValidStepOpcSpec)
    (hNodeSp : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hPrems : Γ.Has "cpc_check_step_prems" cpcCheckStepPremsSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hImplies : Γ.Has "cpc_is_implies_node" cpcIsImpliesNodeSpec)
    (hClear : Γ.Has "cpc_clear_facts" cpcClearFactsSpec)
    (hDispatch : Γ.Has "cpc_dispatch_rule" (cpcDispatchRuleModeSpec R)) :
    ∀ xs m Q X, cpcReplayOneStepExtSpec R xs m Q X →
      Func.wp Γ cpc_replay_one_step_ext_body xs m Q X := by
  rintro ⟨workPtr, stepBase, pos, stepIdx, modeFlags, ⟨⟩⟩ m Q X
    ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, ws, F,
     hctx, hworkFit, hwlLe, hstepBase, hstepLt, hinvOrig, hrep, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 m (fun _ => hm) (fun h => absurd rfl h)
  have hinvD := rawDagCtx_inv hctx; have hdag := hctx.1
  have hsp := hctx.2.1; have hdc := hctx.2.2.1
  have hpHdr := hinvD.2.2.1; have hcHdr := hinvD.2.2.2.1
  rcases hdag with ⟨hpf, hin0Fit, hcertB⟩; simp only [↓reduceIte] at hcertB
  rcases hcertB with ⟨hcf, hcertFit, htotSBnd, htotSyBnd, htotNBnd⟩
  rw [← hpHdr, ← hcHdr] at htotSBnd htotSyBnd htotNBnd
  have hdagTrue : RawDagFramed true in0Ptr in0 certPtr cert := by
    refine ⟨hpf, hin0Fit, ?_⟩; simp only [↓reduceIte, ← hpHdr, ← hcHdr]
    exact ⟨hcf, hcertFit, htotSBnd, htotSyBnd, htotNBnd⟩
  have htotN32 : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32 :=
    Nat.lt_trans htotNBnd (by decide)
  have hstepMod4 : c.header.layout.stepOff % 4 = 0 := by
    have hcb := certLayout_bounds hcf; dsimp only at hcb; rw [← hcHdr] at hcb
    exact hcb.2.2.2.2.2.2.2.2.1
  have hpWf := hinvD.1; unfold Prob.WellFramed Prob.wellFramedB at hpWf
  simp only [Bool.and_eq_true, beq_iff_eq] at hpWf
  have hpAssSz : p.asserts.size = p.header.nAsserts.toNat := by omega
  have hpLemSz : p.lemmas.size = p.header.nLemmas.toNat := by omega
  have hpNodesSz := hinvD.2.2.2.2.2.2.1
  have hcNodesSz := hinvD.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcStepsSz := hinvD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hallNodesSz : allNodes.size = p.header.nNodes.toNat + c.header.nNodesX.toNat := by
    rw [hinvD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; dsimp [DagView.nNodes]; omega
  have hwp := workLayout_props p.header.nNodes.toNat c.header htotN32
  dsimp only at hwp hwlLe hm hQ
  have hinv := hinvOrig
  rcases hinv with ⟨_, hcdLeMax, hstEq, hfactLen, hscopeLen, _, _, _, hscopeBnd, hposEnc, hwalk⟩
  generalize hwl : computeWorkLayout p.header.nNodes.toNat c.header = wl
    at hwp hwlLe hm hQ hfactLen
  have hstepLtA : stepIdx.toNat < c.steps.size := by omega
  let s := c.steps[stepIdx.toNat]'hstepLtA
  have hsAt : c.steps[stepIdx.toNat]? = some s := Array.getElem?_eq_getElem hstepLtA
  have hdrop : c.steps.toList.drop stepIdx.toNat = s :: c.steps.toList.drop (stepIdx.toNat + 1) :=
    by
      have hltL : stepIdx.toNat < c.steps.toList.length := by simpa using hstepLtA
      simpa [s, Array.getElem_toList] using List.drop_eq_getElem_cons hltL
  have hposEncCons := hposEnc; rw [hdrop] at hposEncCons
  rcases cert_step_at_pos_of_decodeCert hdc hdrop hposEncCons with
    ⟨hsFrame, _, hsPremSz, hsArgSz, _, hstepBnd, hnextLe,
     hhdrMatch, hpremAt, hargAt, hnextPosEnc⟩
  have hremEq : c.header.nSteps.toNat - stepIdx.toNat =
      (c.header.nSteps.toNat - (stepIdx.toNat + 1)) + 1 := by omega
  rw [hremEq] at hwalk; rcases hwalk with ⟨_, _, _, hwalkNext⟩; rw [hhdrMatch] at hwalkNext
  let stepOff := c.header.layout.stepOff; let sh := stepHdrAt cert (stepOff + 4 * pos.toNat)
  rcases stepHdr_fields_of_toWire (sh := sh) hhdrMatch with
    ⟨hopcU16, hopcNat, hflagsIff, hconclW, hnPremW, hnArgW⟩
  have hflagsNat := stepHdr_flags_toNat (sh := sh) hhdrMatch
  have hnPremEq : sh.n_prem.toNat = s.header.nPrem.toNat := by rw [hnPremW]; rfl
  have hnArgEq : sh.n_arg.toNat = s.header.nArg.toNat := by rw [hnArgW]; rfl
  have hswLt : c.header.stepWords.toNat < 2 ^ 32 := c.header.stepWords.toBitVec.isLt
  have hshAddr : stepBase + (pos <<< (OfNat.ofNat 2 : Nat)) =
      certPtr + BitVec.ofNat 64 (stepOff + 4 * pos.toNat) := by
    rw [hstepBase, show pos <<< (OfNat.ofNat 2 : Nat) = pos <<< 2#64 from rfl,
      bv64_shl2_eq (by omega), ptr_add_ofNat_assoc]
  have hmCertOnly : (bytes certPtr cert ⋆
      (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F)) m :=
    sep_cast hm (by ac_rfl)
  have hmIn0Only : (bytes in0Ptr in0 ⋆
      (bytes certPtr cert ⋆ CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F)) m :=
    sep_cast hm (by ac_rfl)
  have hmSh := bytes_focus_stepHdr (off := stepOff + 4 * pos.toNat) (by omega) (by omega) hmCertOnly
  let ph := probHdrAt in0
  have hmPh := bytes_focus_probHdr hpf.1 (by omega) hmIn0Only
  have hmWsFocus := hm
  focus_slice [.state, .fact, .scope] at hmWsFocus; dsimp only [Ws.Store.get] at hmWsFocus
  let factBase := workPtr + BitVec.ofNat 64 wl.factOff
  let scopeBase := workPtr + BitVec.ofNat 64 wl.scopeOff
  let restMem := Ws.Rest
    (cpcWorkSchema workPtr wl (workLen.toNat - wl.scratchOff)).toSetLens.toStateLens
    ws [.state, .fact, .scope]
  have hmSt : (bytes workPtr ws.state.toBytes ⋆
      (array (t := i32) factBase ws.fact ⋆ array (t := i32) scopeBase ws.scope ⋆
       restMem ⋆ bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) m := by
    dsimp only [factBase, scopeBase, restMem]; framecalc using hmWsFocus
  unfold Func.wp cpc_replay_one_step_ext_body; c0_hstraight
  refine wp_load_bytes_zero rfl (by decide) hmSh hshAddr
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_opc_flags ?_
  c0_hstraight
  refine wp_load_bytes_zero rfl (by decide) hmSh hshAddr
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_opc_flags ?_
  c0_hstraight
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hValidOpc
  dsimp only [cpcValidStepOpcSpec]; c0_hstraight
  refine wp_jnz_err herr0 fun hvOpcB => ?_
  have hvOpc : rawValidStepOpc (sh.opc_flags &&& 0xFFFF#32).toNat = true := by
    dsimp only [Arg.val] at hvOpcB
    cases h : rawValidStepOpc (sh.opc_flags.toNat &&& 65535)
    · rw [BitVec.toNat_and] at *; simp [h] at hvOpcB
    · rwa [BitVec.toNat_and]
  rcases (by
    have his : (StepOp.ofUInt16? s.header.opc).isSome = true := by
      rw [← rawValidStepOpc_eq_isSome, hopcNat]; exact hvOpc
    cases hs : StepOp.ofUInt16? s.header.opc with
    | none => rw [hs] at his; simp at his
    | some op => exact ⟨op, rfl⟩ : ∃ op, StepOp.ofUInt16? s.header.opc = some op) with
    ⟨stepOp, hstepOp⟩
  refine wp_load_bytes_off 4 rfl (by decide) hmSh (congrArg (· + 4#64) hshAddr)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_concl ?_
  c0_hstraight
  refine wp_load_bytes_off 8 rfl (by decide) hmSh (congrArg (· + 8#64) hshAddr)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_n_prem ?_
  c0_hstraight
  refine wp_load_bytes_off 12 rfl (by decide) hmSh (congrArg (· + 12#64) hshAddr)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_n_arg ?_
  c0_hstraight
  refine wp_load_state_u32 108 hmSt (congrArg (_ + ·) rfl) (by decide)
    ws.state.slice_total_nodes ?_; c0_hstraight
  refine wp_jnz_err herr0 fun hconclB => ?_
  have hstTotN : ws.state.total_nodes.toNat = p.header.nNodes.toNat + c.header.nNodesX.toNat := by
    rw [hstEq]; dsimp only [mkExpectedCpcState]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htotN32]
  have hconclLt : sh.concl.toNat < p.header.nNodes.toNat + c.header.nNodesX.toNat := by
    rw [← hstTotN]; dsimp only [Arg.val] at hconclB; simpa [BitVec.ule] using hconclB
  have hconclNeNone : sh.concl ≠ 0xFFFFFFFF#32 := fun heq =>
    absurd (Nat.lt_of_lt_of_le (heq ▸ hconclLt) (Nat.le_of_lt htotNBnd)) (by decide)
  have hconclRaw : sh.concl.toNat < rawNodeBound true in0 cert := by
    unfold rawNodeBound; simp only [↓reduceIte, ← hpHdr, ← hcHdr]; exact hconclLt
  have hconclLtAll : s.header.concl.toNat < allNodes.size := by
    rw [hconclW, hallNodesSz]; exact hconclLt
  have hshConclAll : sh.concl.toNat < allNodes.size := hallNodesSz ▸ hconclLt
  have hnodeInfo := hinvD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 sh.concl.toNat hshConclAll
  refine wp_load_state_0 hmSt rfl ?_; c0_hstraight
  refine wp_load_state_u64 16 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_cert_ptr ?_
  c0_hstraight
  have hstIn0 : ws.state.in0_ptr = in0Ptr := by rw [hstEq]; rfl
  have hstCert : ws.state.cert_ptr = certPtr := by rw [hstEq]; rfl
  rw [hstIn0, hstCert]
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
  have hmBufs : (cpcBufs true in0Ptr in0 certPtr cert ⋆
      (CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F)) m := by
    unfold cpcBufs; simp only [↓reduceIte]; exact sep_cast hm (by ac_rfl)
  refine ⟨true, in0, cert, _, hdagTrue, hconclRaw, hnodeInfo.1, hmBufs, ?_⟩
  c0_hstraight; refine wp_jnz_err herr0 fun hspBoolB => ?_
  have hconclBool : (allNodes[s.header.concl.toNat]'hconclLtAll).sort = .bool := by
    have hsp0 : rawNodeSpack in0 cert sh.concl.toNat = 0#64 :=
      bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hspBoolB; exact hspBoolB)
    have hsEq : s.header.concl.toNat = sh.concl.toNat := by rw [hconclW]; rfl
    have hsortB : (⟨p, c⟩ : DagView).nodeSortExt sh.concl.toNat = .bool :=
      hnodeInfo.2.2.1.mp hsp0
    have hallB : (allNodes[sh.concl.toNat]'hshConclAll).sort = .bool :=
      hnodeInfo.2.1.trans hsortB
    simpa [hsEq] using hallB
  refine wp_load_state_u64 48 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_fact_off ?_
  c0_hstraight
  refine wp_load_state_u64 56 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_scope_off ?_
  c0_hstraight
  have hstFactOff : ws.state.fact_off = BitVec.ofNat 64 wl.factOff := by
    rw [hstEq]; dsimp only [mkExpectedCpcState]; rw [hwl]
  have hstScopeOff : ws.state.scope_off = BitVec.ofNat 64 wl.scopeOff := by
    rw [hstEq]; dsimp only [mkExpectedCpcState]; rw [hwl]
  rw [hstFactOff, hstScopeOff]
  have hfactBaseFit : factBase.toNat + 4 * ws.fact.length < 2 ^ 64 := by
    dsimp only [factBase]; rcases hwp with ⟨_, _, _, _, _, _, _, _, _, _, _, hscrLeTot, _⟩
    rw [hfactLen, bv64_add_toNat (by rw [bv64_ofNat_toNat_of_lt (by omega)]; omega),
      bv64_ofNat_toNat_of_lt (by omega)]; omega
  have hstepLtFact : stepIdx.toNat < ws.fact.length := by
    rw [hfactLen]; have := hwp.2.2.2.2.1; omega
  have hnPremMax : sh.n_prem.toNat < noneId.toNat := by
    simpa [noneId] using show sh.n_prem.toNat < 4294967295 by omega
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hPrems
  have hmPrems : (bytes certPtr cert ⋆ array (t := i32) factBase ws.fact ⋆
      (bytes workPtr ws.state.toBytes ⋆ array (t := i32) scopeBase ws.scope ⋆
       restMem ⋆ bytes in0Ptr in0 ⋆ F)) m := sep_cast hmSt (by ac_rfl)
  refine ⟨certPtr, cert, stepOff / 4, ws.fact, _,
    by rw [hstepBase]; congr 1; congr 1; omega,
    hcertFit, hfactBaseFit, hnPremMax, Nat.le_of_lt hstepLtFact,
    by rw [hnPremEq]; change 4 * (stepOff / 4 + pos.toNat + 4 + s.header.nPrem.toNat) ≤ _; omega,
    hmPrems, fun rPrem hrPrem01 hrPremOk => ?_⟩
  c0_hstraight; refine wp_jnz_err herr0 fun hrPrem1 => ?_
  have hpremsRaw := hrPremOk (by
    rcases hrPrem01 with rfl | rfl
    · dsimp only [Arg.val] at hrPrem1; simp at hrPrem1
    · rfl)
  have hpremsOkB := premsOkB_of_raw hsPremSz hnPremW hpremAt hpremsRaw
  rcases rawResolvePrems?_of_premsOkB hpremsOkB with ⟨premTerms₀, hres₀⟩
  have hmFactFront : (array (t := i32) factBase ws.fact ⋆
      (bytes workPtr ws.state.toBytes ⋆ array (t := i32) scopeBase ws.scope ⋆
       restMem ⋆ bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) m := sep_cast hmSt (by ac_rfl)
  have hmSc0 : (array (t := i32) scopeBase ws.scope ⋆
      (bytes workPtr ws.state.toBytes ⋆ array (t := i32) factBase ws.fact ⋆
       restMem ⋆ bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) m := sep_cast hmSt (by ac_rfl)
  have hpos4 : (pos + (4 : Val i64)).toNat = pos.toNat + 4 :=
    bv64_add_toNat (b := 4#64) (by rw [show (4#64 : BitVec 64).toNat = 4 from rfl]; omega)
  have hpos5Raw : (pos + (5 : Val i64)).toNat = pos.toNat + 5 :=
    bv64_add_toNat (b := 5#64) (by rw [show (5#64 : BitVec 64).toNat = 5 from rfl]; omega)
  refine wp_join0_same ((sh.opc_flags &&& 0xFFFF#32).toNat = 0 ∨
      4 < (sh.opc_flags &&& 0xFFFF#32).toNat)
    (fun _ hnonCtrlRange => ?_) (fun _ hJnonCtrl => ?_)
  · dsimp only [Blocks.get_here]
    c0_hstraight; refine wp_jnz_err herr0 fun hflLe1B => ?_
    have hflLe1 : (sh.opc_flags >>> 16).toNat ≤ 1 := by
      dsimp only [Arg.val] at hflLe1B; simpa [BitVec.ult] using hflLe1B
    refine wp_join0_same (rawStepFlagsOkMode modeFlags stepOp s.header.flags = true)
      (fun _ hflModeOk => ?_) (fun _ hJflOk => ?_)
    · dsimp only [Blocks.get_here]
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hDispatch
      have hmOrig : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
            (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F)
          m := by rw [hwl]; exact hm
      refine ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
        allSorts, allSyms, allNodes, ws, s, F,
        hctx, hworkFit, by rw [hwl]; exact hwlLe, hstepBase, hstepLt, hsAt, hinvOrig, hmOrig,
        fun r m1 hr01 hr0 hr1 => ?_⟩
      rw [hwl] at hr0 hr1; c0_hstraight
      refine wp_jnz_split'
        (fun hzB => by
          c0_hfast_nogrp_nobound
          exact hQ 0#64 m1 (fun _ => hr0 (arg_eq_true_ext hzB)) (fun h => absurd rfl h))
        (fun hnzB => ?_)
      have hrEq1 : r = 1#64 := hr01.resolve_left (arg_eq_false_ext hnzB)
      rcases hr1 hrEq1 with ⟨hm1, hRjust⟩
      have hm1F := hm1
      focus_slice [.state, .fact, .scope] at hm1F; dsimp only [Ws.Store.get] at hm1F
      have hmFact1 : (array (t := i32) factBase ws.fact ⋆
          (bytes workPtr ws.state.toBytes ⋆ array (t := i32) scopeBase ws.scope ⋆
           restMem ⋆ bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) m1 :=
        sep_cast hm1F (by dsimp only [factBase, scopeBase, restMem]; ac_rfl)
      c0_hstraight
      refine wp_store_u32_arr factBase stepIdx.toNat hstepLtFact hmFact1
        (u32_idx_addr factBase stepIdx) fun m' hmFact' => ?_
      c0_hfast_nogrp_nobound
      rcases nonctrl_stepOkExt hnonCtrlRange hstepOp hopcNat hnPremEq hnArgEq hpos4 hnextLe
        hstepLtFact hconclNeNone hconclW hsFrame hconclLtAll hconclBool hflModeOk hres₀ hRjust with
        ⟨hnextPosNat, hStepExt⟩
      exact finish_one_step_fact_ext hQ hinvOrig hrep hsAt hstepLt hstepLtFact hconclLt
        hnextPosEnc hwalkNext hnextPosNat hStepExt hmFact'
    · c0_hstraight
      refine wp_jnz_split' (fun hfl1B => ?_) (fun hflNe1B => ?_)
      · have hsFl1 : s.header.flags = 1 :=
          UInt16.toNat_inj.mp (by rw [hflagsNat, arg_eq_true_ext hfl1B]; rfl)
        c0_hstraight; refine wp_jnz_err herr0 fun hmSubB => ?_
        have hmSub : modeAllowSubExt modeFlags = true := bne_iff_ne.mpr (arg_eq_false_ext hmSubB)
        have hSubOk : ∀ (hsub : stepOp = .subLfk ∨ stepOp = .subCrp ∨ stepOp = .subLia),
            rawStepFlagsOkMode modeFlags stepOp s.header.flags = true := fun hsub => by
          unfold rawStepFlagsOkMode; rw [hsFl1, hmSub]
          rcases hsub with rfl | rfl | rfl <;> rfl
        have hopcOf : ∀ {code : BitVec 32} {want : StepOp},
            (sh.opc_flags &&& 0xFFFF#32) = code → StepOp.ofUInt16? (UInt16.ofNat code.toNat) =
              some want → stepOp = want := fun hc hw => by
          rw [hopcU16, hc] at hstepOp; exact Option.some.inj (hstepOp.symm.trans hw)
        c0_hstraight
        refine wp_jnz_split' (fun _ => ?_)
          (fun h84B => by
            c0_hfast_nogrp_nobound
            exact hJflOk (hSubOk (Or.inl (hopcOf (arg_ne_false_ext h84B) rfl))))
        c0_hstraight
        refine wp_jnz_split' (fun _ => ?_)
          (fun h86B => by
            c0_hfast_nogrp_nobound
            exact hJflOk (hSubOk (Or.inr (Or.inl (hopcOf (arg_ne_false_ext h86B) rfl)))))
        c0_hstraight
        refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0)
          (fun h87B => by
            c0_hfast_nogrp_nobound
            exact hJflOk (hSubOk (Or.inr (Or.inr (hopcOf (arg_ne_false_ext h87B) rfl)))))
      · c0_hfast_nogrp_nobound
        have hne1N : (sh.opc_flags >>> 16).toNat ≠ 1 := fun h =>
          arg_eq_false_ext hflNe1B (BitVec.eq_of_toNat_eq h)
        have hfl0 : s.header.flags = stepFlagNone :=
          hflagsIff.mp (BitVec.eq_of_toNat_eq (by change (sh.opc_flags >>> 16).toNat = 0; omega))
        exact hJflOk (by simp [rawStepFlagsOkMode, hfl0])
  · c0_hstraight
    refine wp_jnz_split' (fun hge1B => ?_)
      (fun hlt1B => by
        c0_hfast_nogrp_nobound
        have : (sh.opc_flags &&& 0xFFFF#32).toNat < 1 := arg_ule_false_ext hlt1B
        exact hJnonCtrl (Or.inl (by omega)))
    c0_hstraight
    refine wp_jnz_split' (fun hle4B => ?_)
      (fun hgt4B => by c0_hfast_nogrp_nobound; exact hJnonCtrl (Or.inr (arg_ule_false_ext hgt4B)))
    have hge1 : 1 ≤ (sh.opc_flags &&& 0xFFFF#32).toNat := by
      dsimp only [Arg.val] at hge1B; simpa [BitVec.ule] using hge1B
    have hle4 : (sh.opc_flags &&& 0xFFFF#32).toNat ≤ 4 := by
      dsimp only [Arg.val] at hle4B; simpa [BitVec.ule] using hle4B
    c0_hstraight; refine wp_jnz_err herr0 fun hfl0B => ?_
    have hflagsZero : s.header.flags = stepFlagNone := hflagsIff.mp (arg_ne_false_ext hfl0B)
    refine wp_load_state_0 hmSt rfl ?_; try c0_hstraight; rw [hstIn0]
    iterate 6 ((try c0_hstraight); step_prob_hdr6_ext ph hmPh)
    c0_hstraight
    rcases prob_assert_lemma_off_bv hpf hpHdr with
      ⟨hassertOffBv, hlemmaOffBv, hassMod4, hlemMod4, hassBnd, hlemBnd⟩
    refine wp_jnz_split' (fun hop1B => ?_) (fun hnot1B => ?_)
    · have hop1 : (sh.opc_flags &&& 0xFFFF#32) = 1#32 := arg_eq_true_ext hop1B
      have hstepOpEq : stepOp = .assume := by
        have h1 : s.header.opc = 1 := by rw [hopcU16, hop1]; rfl
        rw [h1] at hstepOp; exact Option.some.inj hstepOp.symm
      subst hstepOpEq
      refine wp_load_state_u32 120 hmSt (congrArg (_ + ·) rfl) (by decide)
        ws.state.slice_cur_depth ?_; c0_hstraight
      refine wp_jnz_err herr0 fun hcd0B => ?_; c0_hstraight
      refine wp_jnz_err herr0 fun hnp0B => ?_; c0_hstraight
      refine wp_jnz_err herr0 fun hna1B => ?_
      have hcd0 : ws.state.cur_depth.toNat = 0 := by rw [arg_ne_false_ext hcd0B]; rfl
      have hnp0 : s.header.nPrem.toNat = 0 := by rw [hnPremW, arg_ne_false_ext hnp0B]; rfl
      have hna1 : s.header.nArg.toNat = 1 := by rw [hnArgW, arg_ne_false_ext hna1B]; rfl
      try c0_hstraight
      refine wp_one_step_slot_table_branch_ext hRd32 herr0 hstepBase hstepMod4 hcertFit hpos4
        (by omega) hmCertOnly hmPh (by decide) ph.slice_n_asserts hmSt hstIn0
        (by simpa [show (OfNat.ofNat 7 : BitVec 64) = 7#64 from rfl,
            show (OfNat.ofNat 64 : BitVec 64) = 64#64 from rfl] using hassertOffBv)
        hassMod4 hin0Fit
        (by rw [show ph.n_asserts.toNat = p.header.nAsserts.toNat by rw [hpHdr]; rfl]
            exact hassBnd) hmIn0Only hstepLtFact hmFactFront ?_
      intro slotN hslotEq hslotLtPh heq m' hmFact'
      have hslotLt : slotN < p.header.nAsserts.toNat := by
        have hnaP : ph.n_asserts.toNat = p.header.nAsserts.toNat := by rw [hpHdr]; rfl
        omega
      rcases assert_slot_props_ext hsp hpAssSz hpos4 (by omega) hargAt hnp0 hconclW
        (hslotEq ▸ hslotLt) (hslotEq ▸ heq) with ⟨hslotLtA, hslotArg, hassMatch⟩
      have hTr := rawOneStepTransition_assume (wl := wl) (workPtr := workPtr) (workLen := workLen)
        hsAt hstepLtFact hconclNeNone hconclW hstepOp hflagsZero hsFrame hconclLtAll hconclBool
        hpremsOkB hcd0 (hsPremSz.trans hnp0) (hsArgSz.trans hna1) hslotArg hslotLtA hassMatch
      rcases hTr with ⟨s', hsAt', hfn⟩; rw [hsAt] at hsAt'; cases Option.some.inj hsAt'
      exact finish_one_step_fact_ext hQ hinvOrig hrep hsAt hstepLt hstepLtFact hconclLt
        hnextPosEnc hwalkNext (by rw [hpos5Raw]; omega)
        (rawStepOkExt_of_rawStepOk (hfn (R modeFlags)
          (fun _ _ hopc hna _ _ _ _ => absurd (Option.some.inj (hopc.symm.trans hstepOp)) hna)))
        hmFact'
    · c0_hstraight; refine wp_jnz_split' (fun hop2B => ?_) (fun hnot2B => ?_)
      · have hop2 : (sh.opc_flags &&& 0xFFFF#32) = 2#32 := arg_eq_true_ext hop2B
        have hstepOpEq : stepOp = .lemma := by
          have h2 : s.header.opc = 2 := by rw [hopcU16, hop2]; rfl
          rw [h2] at hstepOp; exact Option.some.inj hstepOp.symm
        subst hstepOpEq; c0_hstraight
        refine wp_jnz_err herr0 fun hnp0B => ?_; c0_hstraight
        refine wp_jnz_err herr0 fun hna1B => ?_
        have hnp0 : s.header.nPrem.toNat = 0 := by rw [hnPremW, arg_ne_false_ext hnp0B]; rfl
        have hna1 : s.header.nArg.toNat = 1 := by rw [hnArgW, arg_ne_false_ext hna1B]; rfl
        try c0_hstraight
        refine wp_one_step_slot_table_branch_ext hRd32 herr0 hstepBase hstepMod4 hcertFit hpos4
          (by omega) hmCertOnly hmPh (by decide) ph.slice_n_lemmas hmSt hstIn0
          (by simpa [show (OfNat.ofNat 7 : BitVec 64) = 7#64 from rfl,
              show (OfNat.ofNat 64 : BitVec 64) = 64#64 from rfl] using hlemmaOffBv)
          hlemMod4 hin0Fit
          (by rw [show ph.n_lemmas.toNat = p.header.nLemmas.toNat by rw [hpHdr]; rfl]
              exact hlemBnd) hmIn0Only hstepLtFact hmFactFront ?_
        intro slotN hslotEq hslotLtPh heq m' hmFact'
        have hslotLt : slotN < p.header.nLemmas.toNat := by
          have hnlP : ph.n_lemmas.toNat = p.header.nLemmas.toNat := by rw [hpHdr]; rfl
          omega
        rcases lemma_slot_props_ext hsp hpLemSz hpos4 (by omega) hargAt hnp0 hconclW
          (hslotEq ▸ hslotLt) (hslotEq ▸ heq) with ⟨hslotLtL, hslotArg, hlemMatch⟩
        have hTr := rawOneStepTransition_lemma (wl := wl) (workPtr := workPtr) (workLen := workLen)
          hsAt hstepLtFact hconclNeNone hconclW hstepOp hflagsZero hsFrame hconclLtAll hconclBool
          hpremsOkB (hsPremSz.trans hnp0) (hsArgSz.trans hna1) hslotArg hslotLtL hlemMatch
        rcases hTr with ⟨s', hsAt', hfn⟩; rw [hsAt] at hsAt'; cases Option.some.inj hsAt'
        exact finish_one_step_fact_ext hQ hinvOrig hrep hsAt hstepLt hstepLtFact hconclLt
          hnextPosEnc hwalkNext (by rw [hpos5Raw]; omega)
          (rawStepOkExt_of_rawStepOk (hfn (R modeFlags)
            (fun _ _ hopc _ hnl _ _ _ => absurd (Option.some.inj (hopc.symm.trans hstepOp)) hnl)))
          hmFact'
      · c0_hstraight; refine wp_jnz_split' (fun hop3B => ?_) (fun hnot3B => ?_)
        · have hop3 : (sh.opc_flags &&& 0xFFFF#32) = 3#32 := arg_eq_true_ext hop3B
          have hstepOpEq : stepOp = .push := by
            have h3 : s.header.opc = 3 := by rw [hopcU16, hop3]; rfl
            rw [h3] at hstepOp; exact Option.some.inj hstepOp.symm
          subst hstepOpEq; c0_hstraight
          refine wp_jnz_err herr0 fun hnp0B => ?_; c0_hstraight
          refine wp_jnz_err herr0 fun hna0B => ?_
          refine wp_load_state_u32 120 hmSt (congrArg (_ + ·) rfl) (by decide)
            ws.state.slice_cur_depth ?_; c0_hstraight
          refine wp_load_state_u32 116 hmSt (congrArg (_ + ·) rfl) (by decide)
            ws.state.slice_max_depth ?_; c0_hstraight
          refine wp_jnz_err herr0 fun hdLtB => ?_
          have hnp0 : s.header.nPrem.toNat = 0 := by rw [hnPremW, arg_ne_false_ext hnp0B]; rfl
          have hna0 : s.header.nArg.toNat = 0 := by rw [hnArgW, arg_ne_false_ext hna0B]; rfl
          have hstMaxD : ws.state.max_depth.toNat = c.header.maxDepth.toNat := by rw [hstEq]; rfl
          have hdLtMax : ws.state.cur_depth.toNat < c.header.maxDepth.toNat := by
            rw [← hstMaxD]; exact arg_ule_false_ext hdLtB
          try c0_hstraight
          refine wp_one_step_push_stores_ext (wsState := ws.state) (wsScope := ws.scope)
            (Rrest := restMem ⋆ bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)
            (by rw [hscopeLen]; omega) hstepLtFact (sep_cast hmSt (by ac_rfl))
            (sep_cast hmSc0 (by ac_rfl)) fun m4 hmFact4 =>
              finish_one_step_push_ext hQ hinvOrig hrep hsAt hstepLt hstepLtFact hscopeLen
                hdLtMax hconclLt hconclNeNone hconclW hpos4 hnextPosEnc hwalkNext hstepOp
                hflagsZero hsFrame hconclLtAll hconclBool hpremsOkB hnp0 hna0
                (hsPremSz.trans hnp0) (hsArgSz.trans hna0) hmFact4
        · have hne1 : (sh.opc_flags &&& 0xFFFF#32).toNat ≠ 1 := fun h =>
            arg_eq_false_ext hnot1B (BitVec.eq_of_toNat_eq h)
          have hne2 : (sh.opc_flags &&& 0xFFFF#32).toNat ≠ 2 := fun h =>
            arg_eq_false_ext hnot2B (BitVec.eq_of_toNat_eq h)
          have hne3 : (sh.opc_flags &&& 0xFFFF#32).toNat ≠ 3 := fun h =>
            arg_eq_false_ext hnot3B (BitVec.eq_of_toNat_eq h)
          have hop4N : (sh.opc_flags &&& 0xFFFF#32).toNat = 4 := by omega
          have hstepOpEq : stepOp = .pop := by
            have h4 : s.header.opc = 4 := by rw [hopcU16, hop4N]; rfl
            rw [h4] at hstepOp; exact Option.some.inj hstepOp.symm
          subst hstepOpEq
          refine wp_load_state_u32 120 hmSt (congrArg (_ + ·) rfl) (by decide)
            ws.state.slice_cur_depth ?_; c0_hstraight
          refine wp_jnz_err herr0 fun hcdNe0B => ?_; c0_hstraight
          refine wp_jnz_err herr0 fun hnp1B => ?_; c0_hstraight
          refine wp_jnz_err herr0 fun hna0B => ?_
          have hcdPos : 1 ≤ ws.state.cur_depth.toNat := by
            have : ws.state.cur_depth.toNat ≠ 0 := fun h =>
              arg_eq_false_ext hcdNe0B (BitVec.eq_of_toNat_eq h)
            omega
          have hnp1 : s.header.nPrem.toNat = 1 := by rw [hnPremW, arg_ne_false_ext hnp1B]; rfl
          have hna0 : s.header.nArg.toNat = 0 := by rw [hnArgW, arg_ne_false_ext hna0B]; rfl
          try c0_hstraight
          have hstepMax : stepIdx.toNat < noneId.toNat :=
            Nat.lt_trans hstepLt (by rw [hcHdr]; exact hcf.2.2.2.1)
          refine wp_one_step_pop_exec_ext
            (Rrest := restMem ⋆ bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)
            hRd32 hImplies hClear herr0 hdagTrue hsp hdc hpNodesSz hcNodesSz
            hconclLt hstepBase hstepMod4 hcertFit hpos4 (by omega) hstIn0 hstCert
            hcdPos hscopeLen (by omega) hscopeBnd hstepLtFact hfactBaseFit hstepMax
            (hpremsRaw 0 (by omega)) hmCertOnly hmBufs (sep_cast hmSt (by ac_rfl))
            fun htop2Lt hprem0LtS hprem0NeNone hprem0LtF himpOk m3 hmSt3 => ?_
          have hprem0Arg : s.prems[0]!.toNat =
              u32AtBytes cert (stepOff / 4 + (pos + (4 : Val i64)).toNat) := by
            have h0Lt : 0 < s.prems.size := by omega
            rw [getElem!_pos s.prems 0 h0Lt, hpremAt 0 h0Lt, UInt32.toNat_ofNat',
              Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
            congr 1; omega
          exact finish_one_step_pop_ext hQ hinvOrig hrep hsAt hstepLt hstepLtFact hcdPos
            hscopeBnd hconclLt hconclNeNone hconclW hpos5Raw hnextPosEnc hwalkNext hstepOp
            hflagsZero hsFrame hconclLtAll hconclBool hpremsOkB hnp1 hna0
            (hsPremSz.trans hnp1) (hsArgSz.trans hna0)
            hprem0Arg hprem0LtS hprem0NeNone htop2Lt hprem0LtF himpOk hmSt3

#assert_std3 cpc_replay_one_step_ext_wp

local macro "step_cert_hdr5_ext" ch:ident hm:term : tactic =>
  `(tactic| first
    | refine wp_load_hdr64_u32 8 $hm (congrArg (_ + ·) rfl)
        (CpcCertHdr.toBytes_length $ch) (by decide) (CpcCertHdr.slice_n_sorts_x $ch) ?_
    | refine wp_load_hdr64_u32 12 $hm (congrArg (_ + ·) rfl)
        (CpcCertHdr.toBytes_length $ch) (by decide) (CpcCertHdr.slice_n_syms_x $ch) ?_
    | refine wp_load_hdr64_u32 16 $hm (congrArg (_ + ·) rfl)
        (CpcCertHdr.toBytes_length $ch) (by decide) (CpcCertHdr.slice_n_nodes_x $ch) ?_
    | refine wp_load_hdr64_u32 20 $hm (congrArg (_ + ·) rfl)
        (CpcCertHdr.toBytes_length $ch) (by decide) (CpcCertHdr.slice_n_pool_x $ch) ?_
    | refine wp_load_hdr64_u32 24 $hm (congrArg (_ + ·) rfl)
        (CpcCertHdr.toBytes_length $ch) (by decide) (CpcCertHdr.slice_n_lit_x $ch) ?_)

private theorem unpack_workReady_replay_ext
    {in0Ptr in0Len certPtr certLen workPtr workLen : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {c : Cert} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      CpcWorkReady in0Ptr in0Len certPtr certLen workPtr workLen p c ⋆ F) m) :
    let wl := computeWorkLayout p.header.nNodes.toNat c.header
    workPtr.toNat + workLen.toNat < 2 ^ 64 ∧ wl.totalBytes ≤ workLen.toNat ∧
    ∃ ws0 : CpcWork,
      ws0.state = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c 0#32 ∧
      ws0.fact.length = cpcFactCap wl ∧
      ws0.scope.length = 2 * c.header.maxDepth.toNat ∧
      ws0.mark.length = cpcMarkCap wl ∧
      ws0.mark.take (p.header.nNodes.toNat + c.header.nNodesX.toNat) =
        List.replicate (p.header.nNodes.toNat + c.header.nNodesX.toNat) 0#32 ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws0 ⋆ F) m := by
  dsimp only
  have hm1 : (CpcWorkReady in0Ptr in0Len certPtr certLen workPtr workLen p c ⋆
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) m := sep_cast hm (by ac_rfl)
  rcases sep_iff.mp hm1 with ⟨mW, mRest, hun, hdisj, hW, hRest⟩
  rcases hW with ⟨hfit, hle, ws0, hst, hfL, _, hscL, hmL, hmT, hAt⟩
  exact ⟨hfit, hle, ws0, hst, hfL, hscL, hmL, hmT,
    sep_cast (sep_iff.mpr ⟨mW, mRest, hun, hdisj, hAt, hRest⟩) (by ac_rfl)⟩

public theorem cpc_replay_loop_ext_wp (Γ : Env) (R : BitVec 64 → RawStepRulePred)
    (hReplayOne : Γ.Has "cpc_replay_one_step_ext" (cpcReplayOneStepExtSpec R))
    (hIsFalse : Γ.Has "cpc_is_false_node" cpcIsFalseNodeSpec) :
    ∀ xs m Q X, cpcReplayLoopExtSpec R xs m Q X →
      Func.wp Γ cpc_replay_loop_ext_body xs m Q X := by
  rintro ⟨workPtr, modeFlags, ⟨⟩⟩ m Q X
    ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, F, hctx, hmReady, hQ⟩
  have hinvD := rawDagCtx_inv hctx
  rcases hctx with ⟨hdagTrue, hsp, hdc, hvt, hsb, hdtWf⟩
  have hpWf := hinvD.1; have hcWf := hinvD.2.1
  have hpHdr := hinvD.2.2.1; have hcHdr := hinvD.2.2.2.1
  have hcertB := hdagTrue.2.2; simp only [↓reduceIte] at hcertB
  rcases hcertB with ⟨hcf, _, _, _, htotNBnd⟩
  rw [← hpHdr, ← hcHdr] at htotNBnd
  have htotN32 : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32 :=
    Nat.lt_trans htotNBnd (by decide)
  have hnSteps32 : c.header.nSteps.toNat < 2 ^ 32 :=
    Nat.lt_trans (by rw [hcHdr]; exact hcf.2.2.2.1) (by decide)
  have hpNodesSz := hinvD.2.2.2.2.2.2.1
  have hcNodesSz := hinvD.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcStepsSz := hinvD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcEncLen : (encodeSteps c.steps.toList).length = c.header.stepWords.toNat := by
    have hcWf' := hcWf; unfold Cert.WellFramed Cert.wellFramedB at hcWf'
    simp only [Bool.and_eq_true, beq_iff_eq] at hcWf'; omega
  have hwalk0 : RawStepsWalk cert c.header.layout.stepOff 0
      c.header.nSteps.toNat c.header.stepWords.toNat := by
    have hw := hcf.2.2.2.2.2.2.2.2; rwa [← hcHdr] at hw
  rcases unpack_workReady_replay_ext hmReady with
    ⟨hworkFit, hwlLe, ws0, hst0, hfact0Len, hscope0Len, hmark0Len, hmark0Take, hm0⟩
  have hwp := workLayout_props p.header.nNodes.toNat c.header htotN32
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  have collapseToReg : ∀ {ws : CpcWork} {mL : Mem 64},
      ws.fact.length = cpcFactCap wl → ws.scope.length = 2 * c.header.maxDepth.toNat →
      ws.mark.length = cpcMarkCap wl →
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) mL →
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ region workPtr workLen.toNat ⋆ F) mL :=
    fun {ws mL} hfL hscL hmL' hmL => by
      have hmFront : (CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆
          (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) mL := sep_cast hmL (by ac_rfl)
      exact sep_cast (cpcWork_collapse_region htotN32 hworkFit hwlLe hfL hscL hmL' hmFront)
        (by ac_rfl)
  have hinv0 : RawStepLoopInvExt in0Ptr in0Len certPtr certLen workPtr workLen cert
      p c 0 0 ws0 := by
    have hcd0 : ws0.state.cur_depth = 0#32 := by rw [hst0]; rfl
    exact ⟨Nat.zero_le _, by rw [hcd0]; exact Nat.zero_le _, by rw [hcd0]; exact hst0,
      hfact0Len, hscope0Len, hmark0Len, hmark0Take,
      fun _ hj => absurd hj (Nat.not_lt_zero _),
      fun _ hsc => by rw [hcd0] at hsc; simp [decodeRawScopes] at hsc,
      by simp [hcEncLen], hwalk0⟩
  have hrep0 : ReplayWorkInvExt modeFlags (R modeFlags) p c allNodes ws0 0 := by
    unfold ReplayWorkInvExt
    have hcd0 : ws0.state.cur_depth = 0#32 := by rw [hst0]; rfl
    rw [hcd0, show (0#32 : BitVec 32).toNat = 0 from rfl, decodeRawFacts_zero]
    simp [decodeRawScopes, RawStepsOkExt]
  obtain ⟨Rst0, hmSt0⟩ := cpcWork_state_sep hm0
  let ch := certHdrAt cert
  have hmCh : (bytes certPtr ch.toBytes ⋆
      (bytes (certPtr + 64#64) (cert.drop 64) ⋆
       (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws0 ⋆ F))) m :=
    bytes_focus_certHdr hcf.1 (by omega) (sep_cast hm0 (by dsimp only [wl]; ac_rfl))
  have hst0NSteps : ws0.state.n_steps = c.header.nSteps.toBitVec := by rw [hst0]; rfl
  have hst0Cd : ws0.state.cur_depth = 0#32 := by rw [hst0]; rfl
  have hst0Cert : ws0.state.cert_ptr = certPtr := by rw [hst0]; rfl
  unfold Func.wp cpc_replay_loop_ext_body
  refine wp_load_state_u32 112 hmSt0 (congrArg (_ + ·) rfl) (by decide)
    ws0.state.slice_n_steps ?_; c0_hstraight; rw [hst0NSteps]
  refine wp_jnz_split'
    (fun _ => by
      c0_hfast_nogrp_nobound
      exact hQ 0#64 m (Or.inl rfl) (collapseToReg hfact0Len hscope0Len hmark0Len hm0)
        (fun h => absurd h (by decide)))
    (fun hnsNzB => ?_)
  have hnStepsPos : 0 < c.header.nSteps.toNat := by
    have hne : c.header.nSteps.toBitVec ≠ 0#32 :=
      of_decide_eq_false (by dsimp only [Arg.val] at hnsNzB; exact hnsNzB)
    have : c.header.nSteps.toNat ≠ 0 := fun hz =>
      hne (BitVec.eq_of_toNat_eq (by rw [UInt32.toNat_toBitVec]; exact hz))
    omega
  refine wp_load_state_u32 120 hmSt0 (congrArg (_ + ·) rfl) (by decide)
    ws0.state.slice_cur_depth ?_; c0_hstraight; rw [hst0Cd]
  refine wp_jnz_split'
    (fun _ => by
      c0_hfast_nogrp_nobound
      exact hQ 0#64 m (Or.inl rfl) (collapseToReg hfact0Len hscope0Len hmark0Len hm0)
        (fun h => absurd h (by decide)))
    (fun _ => ?_)
  refine wp_load_state_u64 16 hmSt0 (congrArg (_ + ·) rfl) (by decide)
    ws0.state.slice_cert_ptr ?_; try c0_hstraight; rw [hst0Cert]
  iterate 4 ((try c0_hstraight); step_cert_hdr5_ext ch hmCh)
  try c0_hstraight
  refine wp_load_state_u64 16 hmSt0 (congrArg (_ + ·) rfl) (by decide)
    ws0.state.slice_cert_ptr ?_; try c0_hstraight; rw [hst0Cert]
  step_cert_hdr5_ext ch hmCh; c0_hstraight
  dsimp only [Val, i64, i32]
  simp only [show (OfNat.ofNat 7 : BitVec 64) = 7#64 from rfl,
    show (OfNat.ofNat 64 : BitVec 64) = 64#64 from rfl]
  rw [cert_stepBase_off_bv hcf hcHdr certPtr]
  refine wp_loop_inv (ts := [i64, i32])
    (fun (pos, stepIdx, ()) mL =>
      ∃ ws : CpcWork,
        RawStepLoopInvExt in0Ptr in0Len certPtr certLen workPtr workLen cert
          p c stepIdx.toNat pos.toNat ws ∧
        ReplayWorkInvExt modeFlags (R modeFlags) p c allNodes ws stepIdx.toNat ∧
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) mL)
    (fun (_, stepIdx, ()) _ => c.header.nSteps.toNat - stepIdx.toNat)
    (fun _ hJ => by c0_hfast_nogrp_nobound; exact hJ (0#64, 0#32, ()) m ⟨ws0, hinv0, hrep0, hm0⟩)
    (fun _ (pos, stepIdx, ()) mL ⟨ws, hinvCopy, hrep, hmL⟩ ih => ?_)
  have hinvOrig := hinvCopy
  rcases hinvCopy with ⟨hstepLe, _, hstEq, hfactLen, hscopeLen, hmarkLen, _, _, _, _, _⟩
  obtain ⟨RstL, hmStL⟩ := cpcWork_state_sep hmL
  have hstNSteps : ws.state.n_steps = c.header.nSteps.toBitVec := by rw [hstEq]; rfl
  dsimp only [Blocks.get_here]
  refine wp_load_state_u32 112 hmStL (congrArg (_ + ·) rfl) (by decide)
    ws.state.slice_n_steps ?_; c0_hstraight; rw [hstNSteps]
  refine wp_jnz_split' (fun hltB => ?_) (fun hnotLtB => ?_)
  · have hstepLt : stepIdx.toNat < c.header.nSteps.toNat := by
      dsimp only [Arg.val] at hltB; simpa [BitVec.ult] using hltB
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hReplayOne
    refine ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
      allSorts, allSyms, allNodes, ws, F,
      ⟨hdagTrue, hsp, hdc, hvt, hsb, hdtWf⟩, hworkFit, hwlLe, rfl, hstepLt,
      hinvOrig, hrep, hmL, fun nextPos m' hzero hnz => ?_⟩
    c0_hstraight; refine wp_jnz_split' (fun hzB => ?_) (fun hnzB => ?_)
    · have hz : nextPos = 0#64 := of_decide_eq_true (by dsimp only [Arg.val] at hzB; exact hzB)
      c0_hfast_nogrp_nobound
      exact hQ 0#64 m' (Or.inl rfl) (collapseToReg hfactLen hscopeLen hmarkLen (hzero hz))
        (fun h => absurd h (by decide))
    · have hnz' : nextPos ≠ 0#64 :=
        of_decide_eq_false (by dsimp only [Arg.val] at hnzB; exact hnzB)
      rcases hnz hnz' with ⟨ws', hinv', hrep', hm'⟩
      c0_hfast_nogrp_nobound
      have hsucc : (stepIdx + (1 : Val i32)).toNat = stepIdx.toNat + 1 := by
        change (stepIdx + 1#32).toNat = _
        rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      exact ih (nextPos, stepIdx + (1 : Val i32), ()) m' (by dsimp only; rw [hsucc]; omega)
        ⟨ws', by rwa [hsucc], by rwa [hsucc], hm'⟩
  · have hstepGe : c.header.nSteps.toNat ≤ stepIdx.toNat := by
      dsimp only [Arg.val] at hnotLtB; simpa [BitVec.ult] using hnotLtB
    have hstepEq : stepIdx.toNat = c.header.nSteps.toNat := by omega
    refine wp_load_state_u32 120 hmStL (congrArg (_ + ·) rfl) (by decide)
      ws.state.slice_cur_depth ?_; c0_hstraight
    refine wp_jnz_split'
      (fun _ => by
        c0_hfast_nogrp_nobound
        exact hQ 0#64 mL (Or.inl rfl) (collapseToReg hfactLen hscopeLen hmarkLen hmL)
          (fun h => absurd h (by decide)))
      (fun hcd0B => ?_)
    have hcd0 : ws.state.cur_depth = 0#32 :=
      bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hcd0B; exact hcd0B)
    refine wp_load_state_u64 48 hmStL (congrArg (_ + ·) rfl) (by decide)
      ws.state.slice_fact_off ?_; c0_hstraight
    refine wp_load_state_u32 112 hmStL (congrArg (_ + ·) rfl) (by decide)
      ws.state.slice_n_steps ?_; c0_hstraight
    have hstFactOff : ws.state.fact_off = BitVec.ofNat 64 wl.factOff := by rw [hstEq]; rfl
    rw [hstFactOff, hstNSteps]
    obtain ⟨RfactL, hmFactFront⟩ := cpcWork_fact_sep hmL
    have hlastIdxLt : c.header.nSteps.toNat - 1 < ws.fact.length := by
      rw [hfactLen]; have := hwp.2.2.2.2.1; omega
    have hsub1 : (c.header.nSteps.toBitVec - 1#32).toNat = c.header.nSteps.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
        (by rw [UInt32.toNat_toBitVec]; exact hnStepsPos)), UInt32.toNat_toBitVec]; rfl
    refine wp_load_u32_arr _ (c.header.nSteps.toNat - 1) hlastIdxLt hmFactFront
      (by dsimp only [Arg.val]; rw [← hsub1]; exact u32_idx_addr _ _) ?_
    c0_hstraight
    let lastW := ws.fact[c.header.nSteps.toNat - 1]'hlastIdxLt
    refine wp_jnz_split'
      (fun _ => by
        c0_hfast_nogrp_nobound
        exact hQ 0#64 mL (Or.inl rfl) (collapseToReg hfactLen hscopeLen hmarkLen hmL)
          (fun h => absurd h (by decide)))
      (fun hneNoneB => ?_)
    have hlastNeNone : lastW ≠ 0xFFFFFFFF#32 :=
      of_decide_eq_false (by dsimp only [Arg.val] at hneNoneB; exact hneNoneB)
    refine wp_load_state_u32 108 hmStL (congrArg (_ + ·) rfl) (by decide)
      ws.state.slice_total_nodes ?_; c0_hstraight
    refine wp_jnz_split'
      (fun _ => by
        c0_hfast_nogrp_nobound
        exact hQ 0#64 mL (Or.inl rfl) (collapseToReg hfactLen hscopeLen hmarkLen hmL)
          (fun h => absurd h (by decide)))
      (fun hltTotB => ?_)
    have hstTotN : ws.state.total_nodes.toNat = p.header.nNodes.toNat + c.header.nNodesX.toNat := by
      rw [hstEq]; dsimp only [mkExpectedCpcState]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htotN32]
    have hlastLtNodes : lastW.toNat < p.nodes.size + c.nodesX.size := by
      have hlt : lastW.toNat < ws.state.total_nodes.toNat := by
        dsimp only [Arg.val] at hltTotB; simpa [BitVec.ule] using hltTotB
      omega
    refine wp_load_state_0 hmStL rfl ?_; c0_hstraight
    refine wp_load_state_u64 16 hmStL (congrArg (_ + ·) rfl) (by decide)
      ws.state.slice_cert_ptr ?_; c0_hstraight
    have hstIn0 : ws.state.in0_ptr = in0Ptr := by rw [hstEq]; rfl
    have hstCert : ws.state.cert_ptr = certPtr := by rw [hstEq]; rfl
    rw [hstIn0, hstCert]
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hIsFalse
    refine ⟨p, c, in0, cert, CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F,
      hdagTrue, ⟨rom, hsp⟩, hdc, hlastLtNodes, sep_cast hmL (by ac_rfl), ?_⟩
    c0_hfast_nogrp_nobound
    have hmRegL := collapseToReg hfactLen hscopeLen hmarkLen hmL
    cases hfls : (DagView.mk p c).isFalseNodeB (UInt32.ofBitVec lastW) with
    | false => exact hQ 0#64 mL (Or.inl rfl) hmRegL (fun h => absurd h (by decide))
    | true =>
      refine hQ 1#64 mL (Or.inr rfl) hmRegL fun _ => ?_
      have htakeAll : c.steps.toList.take stepIdx.toNat = c.steps.toList :=
        List.take_of_length_le (by simp [hcStepsSz, hstepEq])
      unfold ReplayWorkInvExt at hrep
      rw [htakeAll, hstepEq, hcd0, show (0#32 : BitVec 32).toNat = 0 from rfl] at hrep
      simp only [decodeRawScopes] at hrep
      have hlastFact : (decodeRawFacts ws.fact c.header.nSteps.toNat)[c.header.nSteps.toNat - 1]? =
          some (some (UInt32.ofBitVec lastW)) := by
        rw [decodeRawFacts_getElem? ws.fact c.header.nSteps.toNat (c.header.nSteps.toNat - 1)
          (by omega)]
        have hgd : ws.fact.getD (c.header.nSteps.toNat - 1) 0xFFFFFFFF#32 = lastW := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlastIdxLt, Option.getD_some]
        rw [hgd]; simp only [hlastNeNone, ↓reduceIte]
      exact ⟨allSorts, allSyms, allNodes, c.header.nSteps.toNat,
        decodeRawFacts ws.fact c.header.nSteps.toNat, UInt32.ofBitVec lastW,
        hpWf, hcWf, hvt, hsb, fun h => (hdtWf h).1, hrep, hnStepsPos, hlastFact, hfls⟩

#assert_std3 cpc_replay_loop_ext_wp

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
