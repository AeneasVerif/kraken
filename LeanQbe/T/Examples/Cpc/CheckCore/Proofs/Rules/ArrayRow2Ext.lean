/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.RulesSubMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules.ArrayRow1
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
# FrameCalc WP Proofs: Theory of Arrays ROW2, Extensionality, & `cpc_check_array`
  (`Cpc.CheckCore.Proofs.Rules.ArrayRow2Ext`)

Proves `<= std3` (`set_option framecalc.check true`, `0` sorry, `0` warnings,
`0` `maxHeartbeats` overrides) FrameCalc WP soundness for the remaining 8 functions of
`Cpc.CheckCore.Src.RulesArray` and assembles `cpcRulesArray_tableImpl`:
1. `cpc_arr_match_row2_dir_wp` (`cpcArrMatchRow2DirSpec`)
2. `cpc_arr_try_row2_lit_wp` (`cpcArrTryRow2LitSpec`)
3. `cpc_arr_find_row2_cand_wp` (`cpcArrFindRow2CandSpec`)
4. `cpc_arr_verify_row2_wp` (`cpcArrVerifyRow2Spec`)
5. `cpc_arr_try_ext_lit_wp` (`cpcArrTryExtLitSpec`)
6. `cpc_arr_find_ext_cand_wp` (`cpcArrFindExtCandSpec`)
7. `cpc_arr_verify_ext_wp` (`cpcArrVerifyExtSpec`)
8. `cpc_check_array_wp` (`cpcCheckArraySpec`)
9. `cpcRulesArray_tableImpl` (`TableImpl Γ cpc_rules_array_fns rulesArraySpecs`)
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
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules LeanQbe.T.Examples.Cpc.CheckCore.Spec.RulesArray
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC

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

private theorem rawResolvePrems?_mem_loc {stepIdx : Nat} {fw : List (BitVec 32)} :
    ∀ {prems : List FactId} {premTerms : List TermId} {pf : FactId},
      rawResolvePrems? stepIdx (decodeRawFacts fw stepIdx) prems = some premTerms →
      pf ∈ prems → pf.toNat < stepIdx
  | [], _, _, _, hmem => nomatch hmem
  | q :: rest, _, pf, hres, hmem => by
    unfold rawResolvePrems? at hres; by_cases hlt : q.toNat < stepIdx
    · simp only [hlt, ↓reduceIte] at hres
      rw [decodeRawFacts_getElem? fw stepIdx q.toNat hlt] at hres
      by_cases hne : fw.getD q.toNat 0xFFFFFFFF#32 = 0xFFFFFFFF#32
      · rw [hne] at hres; simp at hres
      · simp only [hne, ↓reduceIte] at hres
        cases htail : rawResolvePrems? stepIdx (decodeRawFacts fw stepIdx) rest with
        | none => simp [htail] at hres
        | some _ =>
          rcases List.mem_cons.mp hmem with rfl | hrest
          · exact hlt
          · exact rawResolvePrems?_mem_loc htail hrest
    · simp [hlt] at hres

/-! ## 1. ROW2 Match, Candidate Scanners, & Verifier (`0x00B0`, `0x00B1`) -/

public theorem cpc_arr_match_row2_dir_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec) :
    ∀ xs m Q X, cpcArrMatchRow2DirSpec xs m Q X →
      Func.wp Γ cpc_arr_match_row2_dir_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, wTid, rTid, ⟨⟩⟩ m Q X
    ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R,
     hctx, hwLt, hrLt, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  let d : DagView := ⟨p, c⟩
  have hdNodes : d.nNodes = p.nodes.size + c.nodesX.size := rfl
  unfold Func.wp cpc_arr_match_row2_dir_body; (try c0_hstraight)
  refine arr_wp_call_node_addr_ctx hAddr hctx hm rfl rfl hwLt rfl fun wnr RnodeW hwnr hmNodeW => ?_
  let rawW := rawNodeRec in0 cert wTid.toNat
  have hnbW := nodeRec_bounds_of_rawDagCtx hctx (by rw [hdNodes]; exact hwLt) hwnr
  rcases hnbW with ⟨_, _, _, _, ha0EqW, ha1EqW, _, hopLoW, hopHiW, _, _, _, hInl2BW, _⟩
  (try c0_hstraight); step_node_load rawW, hmNodeW; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hselWB => ?_)
  rcases arr_op_ar_of_eq hopLoW hopHiW NodeOp.arraySelect.toUInt16 .inline2
      (bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hselWB; exact hselWB)) with
    ⟨harW, hopW⟩
  have ⟨hstLt, _⟩ : wnr.a0.toNat < wTid.toNat ∧ wnr.a1.toNat < wTid.toNat := by
    rcases hInl2BW harW with ⟨hdt, _⟩ | ⟨_, h0, h1⟩
    · rw [hopW] at hdt; cases hdt
    · exact ⟨h0, h1⟩
  (try c0_hstraight); step_node_load rawW, hmNodeW; rw [ha0EqW]
  (try c0_hstraight); step_node_load rawW, hmNodeW; rw [ha1EqW]
  (try c0_hstraight)
  refine arr_wp_call_node_addr_ctx hAddr hctx hm rfl rfl (nid := wnr.a0.toNat) (by omega)
    (by dsimp only [Arg.val]; exact UInt32.toNat_toBitVec _)
    fun snr RnodeS hsnr hmNodeS => ?_
  let rawS := rawNodeRec in0 cert wnr.a0.toNat
  have hnbS := nodeRec_bounds_of_rawDagCtx hctx (by rw [hdNodes]; omega) hsnr
  rcases hnbS with ⟨_, _, _, _, ha0EqS, ha1EqS, _, hopLoS, hopHiS, _, _, _, _, hPoolBS, _⟩
  (try c0_hstraight); step_node_load rawS, hmNodeS; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hstB => ?_)
  (try c0_hstraight); step_node_load rawS, hmNodeS; rw [ha1EqS]; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun ha3B => ?_)
  rcases arr_op_ar_of_eq hopLoS hopHiS NodeOp.arrayStore.toUInt16 .pooled
      (bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hstB; exact hstB)) with
    ⟨harS, hopS⟩
  have ha3S : snr.a1.toNat = 3 := by
    have h := congrArg BitVec.toNat
      (bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at ha3B; exact ha3B))
    rw [UInt32.toNat_toBitVec] at h; exact h
  have hpSzS : snr.a0.toNat + 3 ≤ ((⟨p, c⟩ : DagView).poolForNode wnr.a0.toNat).size := by
    have h := (hPoolBS harS).1; omega
  (try c0_hstraight)
  refine arr_wp_call_pool_base_ctx hPoolBase wnr.a0.toNat hctx hm rfl rfl
    (by dsimp only [Arg.val]; exact UInt32.toNat_toBitVec _) ?_
  (try c0_hstraight); step_node_load rawS, hmNodeS; rw [ha0EqS]; (try c0_hstraight)
  refine arr_wp_call_rd_pool_at hRd32 hctx hm rfl (idx := snr.a0.toNat)
    (by dsimp only [Arg.val]; rw [bv32_setWidth64_toNat, UInt32.toNat_toBitVec]) (by omega) ?_
  let baseA := ((⟨p, c⟩ : DagView).poolForNode wnr.a0.toNat)[snr.a0.toNat]'(by omega)
  let iTid := ((⟨p, c⟩ : DagView).poolForNode wnr.a0.toNat)[snr.a0.toNat + 1]'(by omega)
  let valTid := ((⟨p, c⟩ : DagView).poolForNode wnr.a0.toNat)[snr.a0.toNat + 2]'(by omega)
  (try c0_hstraight)
  refine arr_wp_call_node_addr_ctx hAddr hctx hm rfl rfl hrLt rfl fun rnr RnodeR hrnr hmNodeR => ?_
  let rawR := rawNodeRec in0 cert rTid.toNat
  have hnbR := nodeRec_bounds_of_rawDagCtx hctx (by rw [hdNodes]; exact hrLt) hrnr
  rcases hnbR with ⟨_, _, _, _, ha0EqR, ha1EqR, _, hopLoR, hopHiR, _⟩
  (try c0_hstraight); step_node_load rawR, hmNodeR; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hselRB => ?_)
  rcases arr_op_ar_of_eq hopLoR hopHiR NodeOp.arraySelect.toUInt16 .inline2
      (bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hselRB; exact hselRB)) with
    ⟨harR, hopR⟩
  (try c0_hstraight); step_node_load rawR, hmNodeR; rw [ha0EqR]; c0_hstraight
  refine wp_jnz_split' (fun hra0B => ?_)
    (fun _ => by c0_hfast_nogrp_nobound; exact herr0)
  (try c0_hstraight); step_node_load rawR, hmNodeR; rw [ha1EqR]; c0_hstraight
  refine wp_jnz_split' (fun hra1B => ?_)
    (fun _ => by c0_hfast_nogrp_nobound; exact herr0)
  have hra0 : rnr.a0 = baseA := UInt32.toBitVec_inj.mp
    (of_decide_eq_true (by dsimp only [Arg.val] at hra0B; exact hra0B))
  have hra1 : rnr.a1 = wnr.a1 := UInt32.toBitVec_inj.mp
    (of_decide_eq_true (by dsimp only [Arg.val] at hra1B; exact hra1B))
  c0_hfast_nogrp_nobound
  exact hQ 1#64 (Or.inr rfl) fun _ => ⟨wnr, snr, baseA, iTid, valTid,
    by rw [hdNodes]; exact hwLt, by rw [hdNodes]; exact hrLt,
    hwnr, harW, hopW, by rw [hdNodes]; omega, hsnr, harS, hopS, ha3S,
    Array.getElem?_eq_getElem _, Array.getElem?_eq_getElem _, Array.getElem?_eq_getElem _,
    ⟨rnr, by rw [hdNodes]; exact hrLt, hrnr, harR, hopR, hra0, hra1⟩⟩

#assert_std3 cpc_arr_match_row2_dir_wp

public theorem cpc_arr_try_row2_lit_wp (Γ : Env)
    (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hMatch : Γ.Has "cpc_arr_match_row2_dir" cpcArrMatchRow2DirSpec) :
    ∀ xs m Q X, cpcArrTryRow2LitSpec xs m Q X →
      Func.wp Γ cpc_arr_try_row2_lit_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, litTid, ⟨⟩⟩ m Q X
    ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R,
     hctx, hlitLt, hm, hQ⟩
  let d : DagView := ⟨p, c⟩
  have hdNodes : d.nNodes = p.nodes.size + c.nodesX.size := rfl
  unfold Func.wp cpc_arr_try_row2_lit_body; (try c0_hstraight)
  refine arr_wp_call_unwrap_not_ctx hUnwrap hctx hm rfl rfl hlitLt rfl fun inner hinnerLt => ?_
  refine wp_join_same (ts := [i32])
    (fun (atom, ()) => atom.toNat < p.nodes.size + c.nodesX.size)
    (fun _ (atom, ()) hatomLt => ?_)
    (fun _ hJAtom => by
      c0_hstraight; refine wp_jnz_split' (fun hneB => ?_) (fun _ => ?_)
      · c0_hfast_nogrp_nobound; apply hJAtom
        exact hinnerLt (bne_iff_ne.mp (by dsimp only [Arg.val] at hneB; exact hneB))
      · c0_hfast_nogrp_nobound; exact hJAtom _ hlitLt)
  (try dsimp only [Blocks.get]); (try c0_hstraight)
  refine arr_wp_call_node_addr_ctx hAddr hctx hm rfl rfl hatomLt rfl fun nr Rnode hnr hmNode => ?_
  let raw := rawNodeRec in0 cert atom.toNat
  have hnb := nodeRec_bounds_of_rawDagCtx hctx (by rw [hdNodes]; exact hatomLt) hnr
  rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopLo, hopHi, _, _, _, hInl2B, _⟩
  refine wp_join0_same
    (nr.ar = .inline2 ∧ (nr.op = NodeOp.eq.toUInt16 ∨ nr.op = NodeOp.distinct.toUInt16))
    (fun _ ⟨har2, hopED⟩ => ?_)
    (fun _ hJOk => by
      (try c0_hstraight); step_node_load raw, hmNode; c0_hstraight
      refine wp_jnz_split' (fun _ => ?_) (fun heqB => ?_)
      · (try c0_hstraight); step_node_load raw, hmNode; c0_hstraight
        refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hQ _) (fun hdistB => ?_)
        c0_hfast_nogrp_nobound; apply hJOk
        rcases arr_op_ar_of_eq hopLo hopHi NodeOp.distinct.toUInt16 .inline2
            (bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hdistB; exact hdistB)) with
          ⟨har, hop⟩
        exact ⟨har, Or.inr hop⟩
      · c0_hfast_nogrp_nobound; apply hJOk
        rcases arr_op_ar_of_eq hopLo hopHi NodeOp.eq.toUInt16 .inline2
            (bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at heqB; exact heqB)) with
          ⟨har, hop⟩
        exact ⟨har, Or.inl hop⟩)
  (try dsimp only [Blocks.get])
  have ⟨hxLt, hyLt⟩ : nr.a0.toNat < atom.toNat ∧ nr.a1.toNat < atom.toNat := by
    rcases hInl2B har2 with ⟨hdt, _⟩ | ⟨_, h0, h1⟩
    · rcases hopED with h | h <;> (rw [h] at hdt; cases hdt)
    · exact ⟨h0, h1⟩
  (try c0_hstraight); step_node_load raw, hmNode; rw [ha0Eq]
  (try c0_hstraight); step_node_load raw, hmNode; rw [ha1Eq]
  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hMatch
  refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R, hctx,
    by rw [UInt32.toNat_toBitVec]; omega, by rw [UInt32.toNat_toBitVec]; omega, hm,
    fun _ _ _ => ?_⟩
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hQ _) (fun _ => ?_)
  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hMatch
  refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R, hctx,
    by rw [UInt32.toNat_toBitVec]; omega, by rw [UInt32.toNat_toBitVec]; omega, hm,
    fun _ _ _ => ?_⟩
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hQ _)
    (fun _ => by c0_hfast_nogrp_nobound; exact hQ _)

#assert_std3 cpc_arr_try_row2_lit_wp

public theorem cpc_arr_find_row2_cand_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hTryRow2 : Γ.Has "cpc_arr_try_row2_lit" cpcArrTryRow2LitSpec) :
    ∀ xs m Q X, cpcArrFindRow2CandSpec xs m Q X →
      Func.wp Γ cpc_arr_find_row2_cand_body xs m Q X := by
  rintro ⟨workPtr, stepPtr, concl, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen,
     in0, cert, p, rom, c, allSorts, allSyms, allNodes, stepIdx, pos,
     ws, s, premTerms, F, hstepPtr, hconclEq, hact, hm, hQ⟩
  let d : DagView := ⟨p, c⟩
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  have hdNodes : d.nNodes = p.nodes.size + c.nodesX.size := rfl
  rcases hact with ⟨hctx, _, _, hstEq, hfactLen, _, _, _, hstepLt, hsAt, hposEnc, _, hconclLt,
    hresPrems⟩
  have hinv := rawDagCtx_inv hctx
  have hdagC := hctx.1.2.2; simp only [↓reduceIte] at hdagC
  have hcertFit : certPtr.toNat + cert.length < 2 ^ 64 := hdagC.2.1
  have htotN32 : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32 := by
    have ht := hdagC.2.2.2.2; rw [← hinv.2.2.1, ← hinv.2.2.2.1] at ht
    exact Nat.lt_trans ht (by decide)
  have htotNEq : p.nodes.size + c.nodesX.size =
      p.header.nNodes.toNat + c.header.nNodesX.toNat := by
    rw [hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hwp := workLayout_props p.header.nNodes.toNat c.header htotN32
  have hfactCapGe : c.header.nSteps.toNat ≤ ws.fact.length := by
    rw [hfactLen]; exact hwp.2.2.2.2.1
  have hstepLtA : stepIdx < c.steps.size := by
    rw [hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hstepLt
  have hdrop : c.steps.toList.drop stepIdx = s :: c.steps.toList.drop (stepIdx + 1) := by
    have hltL : stepIdx < c.steps.toList.length := by simpa using hstepLtA
    have hget : c.steps[stepIdx]'hstepLtA = s :=
      Option.some.inj ((Array.getElem?_eq_getElem hstepLtA).symm.trans hsAt)
    simpa [hget, Array.getElem_toList] using List.drop_eq_getElem_cons hltL
  have hposEncCons := hposEnc; rw [hdrop] at hposEncCons
  rcases cert_step_at_pos_of_decodeCert hctx.2.2.1 hdrop hposEncCons with
    ⟨_, _, hpremSz, _, hstep4, hstepBnd, _, hhdrMatch, hpremAt, _, _⟩
  let stepOff := c.header.layout.stepOff
  let sh := stepHdrAt cert (stepOff + 4 * pos)
  have hshNPrem : sh.n_prem = s.header.nPrem.toBitVec := by
    rw [(stepHdr_fields_of_toWire hhdrMatch).2.2.2.2.1]
  have hstepPtrW : stepPtr = certPtr + BitVec.ofNat 64 (4 * (stepOff / 4 + pos)) := by
    rw [hstepPtr]; congr 1; congr 1; omega
  have hmIC : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      (CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F)) m :=
    sep_cast hm (by ac_rfl)
  have hmCert : (bytes certPtr cert ⋆
      (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F)) m :=
    sep_cast hm (by ac_rfl)
  have hmSh0 := bytes_focus_stepHdr (off := stepOff + 4 * pos) (by omega) (by omega) hmCert
  rw [← hstepPtr] at hmSh0
  have hmWs := hm
  focus_slice .state at hmWs
  focus_slice .fact at hmWs
  dsimp only [Ws.Store.get] at hmWs
  have hmSt : (bytes workPtr ws.state.toBytes ⋆
      (array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
       Ws.Rest (cpcWorkSchema workPtr wl (workLen.toNat - wl.scratchOff)).toSetLens.toStateLens
         ws [.fact, .state] ⋆ bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) m := by
    framecalc using hmWs
  have hmFact : (array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
      (bytes workPtr ws.state.toBytes ⋆
       Ws.Rest (cpcWorkSchema workPtr wl (workLen.toNat - wl.scratchOff)).toSetLens.toStateLens
         ws [.fact, .state] ⋆ bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) m := by
    framecalc using hmWs
  have hstIn0 : ws.state.in0_ptr = in0Ptr := by rw [hstEq]; rfl
  have hstCert : ws.state.cert_ptr = certPtr := by rw [hstEq]; rfl
  have hstFactOff : ws.state.fact_off = BitVec.ofNat 64 wl.factOff := by rw [hstEq]; rfl
  have hstTotN : ws.state.total_nodes.toNat = p.nodes.size + c.nodesX.size := by
    rw [htotNEq, hstEq]; dsimp only [mkExpectedCpcState]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htotN32]
  have hconclSz : concl.toNat < p.nodes.size + c.nodesX.size := by
    rw [hconclEq, UInt32.toNat_toBitVec]; omega
  unfold Func.wp cpc_arr_find_row2_cand_body
  (try c0_hstraight); step_st_arr hmSt
  (try c0_hstraight); step_st_arr hmSt; rw [hstIn0, hstCert]
  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hTryRow2
  refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, _, hctx, hconclSz, hmIC,
    fun _ => ?_⟩
  c0_hstraight; refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hQ _) (fun _ => ?_)
  (try c0_hstraight)
  refine arr_wp_call_node_addr_ctx hAddr hctx hmIC rfl rfl hconclSz rfl
    fun cnr RnodeC hcnr hmNodeC => ?_
  let rawC := rawNodeRec in0 cert concl.toNat
  have hnbC := nodeRec_bounds_of_rawDagCtx hctx (by rw [hdNodes]; exact hconclSz) hcnr
  rcases hnbC with ⟨_, _, _, _, ha0EqC, ha1EqC, _, hopLoC, hopHiC, _, _, _, hInl2BC, _⟩
  refine wp_join_same (ts := [i32])
    (fun (cur0, ()) => cur0.toNat < p.nodes.size + c.nodesX.size)
    (fun _ (cur0, ()) hcur0Lt => ?_)
    (fun _ hJCur0 => by
      (try c0_hstraight); step_node_load rawC, hmNodeC; c0_hstraight
      refine wp_jnz_split' (fun hImpB => ?_)
        (fun _ => by c0_hfast_nogrp_nobound; exact hJCur0 _ hconclSz)
      rcases arr_op_ar_of_eq hopLoC hopHiC NodeOp.implies.toUInt16 .inline2
          (of_decide_eq_true (by dsimp only [Arg.val] at hImpB; exact hImpB)) with
        ⟨harImp, hopImp⟩
      have ⟨ha0Lt, ha1Lt⟩ : cnr.a0.toNat < concl.toNat ∧ cnr.a1.toNat < concl.toNat := by
        rcases hInl2BC harImp with ⟨hdt, _⟩ | ⟨_, h0, h1⟩
        · rw [hopImp] at hdt; cases hdt
        · exact ⟨h0, h1⟩
      (try c0_hstraight); step_node_load rawC, hmNodeC; rw [ha0EqC]
      (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hTryRow2
      refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, _, hctx,
        by rw [UInt32.toNat_toBitVec]; omega, hmIC, fun _ => ?_⟩
      c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hQ _) (fun _ => ?_)
      (try c0_hstraight); step_node_load rawC, hmNodeC; rw [ha1EqC]; c0_hfast_nogrp_nobound
      exact hJCur0 _ (by dsimp only; rw [UInt32.toNat_toBitVec]; omega))
  (try dsimp only [Blocks.get])
  -- 1. OR-clause loop
  refine wp_loop_inv_same (ts := [i32, i64])
    (fun (cur, _budget, ()) => cur.toNat < p.nodes.size + c.nodesX.size)
    (fun (_, budget, ()) => budget.toNat)
    (fun _ hJ => by c0_hfast_nogrp_nobound; exact hJ _ hcur0Lt)
    (fun _ (cur, budget, ()) hcurLt ih => ?_)
  c0_hstraight; refine wp_jnz_split' (fun hbudPosB => ?_) (fun _ => ?_)
  · have hbudPos : 0 < budget.toNat := by
      dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at hbudPosB; simpa [BitVec.ult] using hbudPosB
    have hbudDec : (budget - (1 : Val i64)).toNat = budget.toNat - 1 := by
      change (budget - 1#64).toNat = budget.toNat - 1
      exact BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ budget.toNat; omega))
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hTryRow2
    refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, _, hctx, hcurLt, hmIC,
      fun _ => ?_⟩
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hQ _) (fun _ => ?_)
    (try c0_hstraight)
    refine arr_wp_call_node_addr_ctx hAddr hctx hmIC rfl rfl hcurLt rfl fun nr Rnode hnr hmNode =>
      ?_
    let raw := rawNodeRec in0 cert cur.toNat
    have hnb := nodeRec_bounds_of_rawDagCtx hctx (by rw [hdNodes]; exact hcurLt) hnr
    rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopLo, hopHi, _, _, _, hInl2B, hPoolB, _⟩
    rcases arr_raw_op_ar_decode hopLo hopHi with ⟨_, hopOrIff, har2Iff, har3Iff⟩
    (try c0_hstraight); step_node_load raw, hmNode
    (try c0_hstraight); step_node_load raw, hmNode
    refine wp_join_same (ts := [i32, i64])
      (fun (cur', bud', ()) =>
        cur'.toNat < p.nodes.size + c.nodesX.size ∧ bud'.toNat < budget.toNat)
      (fun _ (cur', bud', ()) ⟨hc', hb'⟩ => by
        (try dsimp only [Blocks.get]); c0_hfast_nogrp_nobound
        exact ih (cur', bud', ()) (by dsimp only; exact hb') (by dsimp only; exact hc'))
      (fun _ hJStep => ?_)
    c0_hstraight
    refine wp_jnz_split'
      (fun _ => by c0_hfast_nogrp_nobound; exact hJStep _ ⟨hcurLt, hbudPos⟩)
      (fun hopOrB => ?_)
    have hopOr : nr.op = NodeOp.or.toUInt16 :=
      hopOrIff.mp (bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hopOrB; exact hopOrB))
    refine wp_join_same (ts := [i32, i64])
      (fun (cur', bud', ()) =>
        cur'.toNat < p.nodes.size + c.nodesX.size ∧ bud'.toNat < budget.toNat)
      (fun _ (cur', bud', ()) h => by
        (try dsimp only [Blocks.get]); c0_hfast_nogrp_nobound; exact hJStep _ h)
      (fun _ hJStep2 => ?_)
    c0_hstraight; refine wp_jnz_split' (fun har2B => ?_) (fun _ => ?_)
    · have har2 : nr.ar = .inline2 :=
        har2Iff.mp (of_decide_eq_true (by dsimp only [Arg.val] at har2B; exact har2B))
      have ⟨ha0Lt, ha1Lt⟩ : nr.a0.toNat < cur.toNat ∧ nr.a1.toNat < cur.toNat := by
        rcases hInl2B har2 with ⟨hdt, _⟩ | ⟨_, h0, h1⟩
        · rw [hopOr] at hdt; cases hdt
        · exact ⟨h0, h1⟩
      (try c0_hstraight); step_node_load raw, hmNode; rw [ha0Eq]
      (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hTryRow2
      refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, _, hctx,
        by rw [UInt32.toNat_toBitVec]; omega, hmIC, fun _ => ?_⟩
      c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hQ _) (fun _ => ?_)
      (try c0_hstraight); step_node_load raw, hmNode; rw [ha1Eq]; c0_hfast_nogrp_nobound
      exact hJStep2 _ ⟨by rw [UInt32.toNat_toBitVec]; omega, by rw [hbudDec]; omega⟩
    · refine wp_join_same (ts := [i64])
        (fun (bud', ()) => bud'.toNat < budget.toNat)
        (fun _ (bud', ()) hb' => by
          (try dsimp only [Blocks.get]); c0_hfast_nogrp_nobound; exact hJStep2 _ ⟨hcurLt, hb'⟩)
        (fun _ hJStep3 => ?_)
      c0_hstraight
      refine wp_jnz_split' (fun har3B => ?_)
        (fun _ => by c0_hfast_nogrp_nobound; exact hJStep3 _ hbudPos)
      have har3 : nr.ar = .pooled :=
        har3Iff.mp (of_decide_eq_true (by dsimp only [Arg.val] at har3B; exact har3B))
      rcases hPoolB har3 with ⟨hpoolSz, ⟨hdt, _⟩ | ⟨_, _, hchildLt⟩⟩
      · rw [hopOr] at hdt; cases hdt
      (try c0_hstraight)
      refine arr_wp_call_pool_base_ctx hPoolBase cur.toNat hctx hmIC rfl rfl rfl ?_
      refine wp_loop_inv_same (ts := [i32])
        (fun (k, ()) => k.toNat ≤ nr.a1.toNat)
        (fun (k, ()) => nr.a1.toNat - k.toNat)
        (fun _ hJk => by c0_hfast_nogrp_nobound; exact hJk (0#32, ()) (Nat.zero_le _))
        (fun _ (k, ()) hkLe ihK => ?_)
      (try c0_hstraight); step_node_load raw, hmNode; rw [ha1Eq]; c0_hstraight
      refine wp_jnz_split' (fun hkLtB => ?_)
        (fun _ => by c0_hfast_nogrp_nobound; exact hJStep3 _ hbudPos)
      have hkLt : k.toNat < nr.a1.toNat := by
        dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at hkLtB
        simpa [BitVec.ult, UInt32.toNat_toBitVec] using hkLtB
      have hidxLt : nr.a0.toNat + k.toNat <
          ((⟨p, c⟩ : DagView).poolForNode cur.toNat).size := by omega
      (try c0_hstraight); step_node_load raw, hmNode; rw [ha0Eq]; (try c0_hstraight)
      refine arr_wp_call_rd_pool_at hRd32 hctx hmIC rfl
        (idx := nr.a0.toNat + k.toNat)
        (by dsimp only [Arg.val]; rw [arr_bv64_sw_add_toNat, UInt32.toNat_toBitVec])
        hidxLt ?_
      let lk := ((⟨p, c⟩ : DagView).poolForNode cur.toNat)[nr.a0.toNat + k.toNat]'hidxLt
      have hlkLt : lk.toNat < p.nodes.size + c.nodesX.size := by
        have := hchildLt k.toNat hkLt hidxLt; dsimp only [lk]; omega
      (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hTryRow2
      refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, _, hctx,
        by rw [UInt32.toNat_toBitVec]; exact hlkLt, hmIC, fun _ => ?_⟩
      c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hQ _) (fun _ => ?_)
      c0_hfast_nogrp_nobound
      have ha1Lt32 : nr.a1.toNat < 2 ^ 32 := by
        simpa [UInt32.toNat_toBitVec] using nr.a1.toBitVec.isLt
      have hkSucc : (k + (1 : Val i32)).toNat = k.toNat + 1 :=
        arr_bv32_succ_toNat (by omega)
      exact ihK (k + (1 : Val i32), ()) (by dsimp only; rw [hkSucc]; omega)
        (by dsimp only; rw [hkSucc]; omega)
  · -- 2. Premise loop `while (p < np)`
    (try c0_hstraight)
    refine wp_load_bytes_off 8 rfl (by decide) hmSh0 (congrArg (_ + ·) rfl)
      (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_n_prem ?_
    (try c0_hstraight); step_st_arr hmSt; c0_hstraight; rw [hshNPrem, hstFactOff]
    refine wp_loop_inv_same (ts := [i32])
      (fun (pIdx, ()) => pIdx.toNat ≤ s.header.nPrem.toNat)
      (fun (pIdx, ()) => s.header.nPrem.toNat - pIdx.toNat)
      (fun _ hJp => by c0_hfast_nogrp_nobound; exact hJp (0#32, ()) (Nat.zero_le _))
      (fun _ (pIdx, ()) hpLe ihP => ?_)
    c0_hstraight
    refine wp_jnz_split' (fun hpLtB => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact hQ _)
    have hpLt : pIdx.toNat < s.header.nPrem.toNat := by
      dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at hpLtB
      simpa [BitVec.ult, UInt32.toNat_toBitVec] using hpLtB
    have h4p : ((4 : Val i64) + BitVec.setWidth 64 pIdx).toNat = 4 + pIdx.toNat := by
      change (4#64 + BitVec.setWidth 64 pIdx).toNat = 4 + pIdx.toNat
      have := pIdx.isLt
      rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl,
        bv32_setWidth64_toNat, Nat.mod_eq_of_lt (by omega)]
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
    refine ⟨certPtr, cert, stepOff / 4 + pos,
      bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F,
      hstepPtrW, hcertFit, by rw [h4p]; omega, hmCert, ?_⟩
    rw [h4p, show stepOff / 4 + pos + (4 + pIdx.toNat) = stepOff / 4 + pos + 4 + pIdx.toNat by
      omega]
    let pidN := u32AtBytes cert (stepOff / 4 + pos + 4 + pIdx.toNat)
    have hpid32 : pidN < 2 ^ 32 := u32AtBytes_lt _ _
    have hpidBvNat : (BitVec.ofNat 32 pidN).toNat = pidN := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpid32]
    have hpLtSz : pIdx.toNat < s.prems.size := by omega
    have hpremMem : UInt32.ofNat pidN ∈ s.prems.toList := by
      rw [← hpremAt pIdx.toNat hpLtSz]; exact Array.mem_toList_iff.mpr (Array.getElem_mem hpLtSz)
    have hpidLtStep : pidN < stepIdx := by
      have h := rawResolvePrems?_mem_loc hresPrems hpremMem
      have hpidUNat : (UInt32.ofNat pidN).toNat = pidN := Nat.mod_eq_of_lt hpid32
      rwa [hpidUNat] at h
    have hpidLtFact : pidN < ws.fact.length := by omega
    have haddrFact : (workPtr + BitVec.ofNat 64 wl.factOff) +
        BitVec.setWidth 64 (BitVec.ofNat 32 pidN) * (4 : Val i64) =
        (workPtr + BitVec.ofNat 64 wl.factOff) + BitVec.ofNat 64 (i32.bytes * pidN) := by
      change _ + BitVec.setWidth 64 (BitVec.ofNat 32 pidN) * 4#64 = _ + BitVec.ofNat 64 (4 * pidN)
      congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, bv32_setWidth64_toNat, hpidBvNat,
        show (4#64 : BitVec 64).toNat = 4 from rfl,
        bv64_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
    (try c0_hstraight); refine FC.C0Stepper.wp_load_of Γ _ X i32 _ _ m (ws.fact[pidN]'hpidLtFact)
      (by dsimp only [Arg.val]; rw [haddrFact]
          exact loadVal_array (t := i32) (by decide) hpidLtFact hmFact) ?_
    let ftid := ws.fact[pidN]'hpidLtFact
    refine wp_join0_same True
      (fun _ _ => by
        (try dsimp only [Blocks.get]); c0_hfast_nogrp_nobound
        have hnPremLt32 : s.header.nPrem.toNat < 2 ^ 32 := by
          simpa [UInt32.toNat_toBitVec] using s.header.nPrem.toBitVec.isLt
        have hpSucc : (pIdx + (1 : Val i32)).toNat = pIdx.toNat + 1 :=
          arr_bv32_succ_toNat (by omega)
        exact ihP (pIdx + (1 : Val i32), ()) (by dsimp only; rw [hpSucc]; omega)
          (by dsimp only; rw [hpSucc]; omega))
      (fun _ hJNext => ?_)
    (try c0_hstraight); step_st_arr hmSt; c0_hstraight
    refine wp_jnz_split' (fun hftLtB => ?_)
      (fun _ => by c0_hfast_nogrp_nobound; exact hJNext trivial)
    have hftLt : ftid.toNat < p.nodes.size + c.nodesX.size := by
      dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at hftLtB
      have h1 : ftid.toNat < ws.state.total_nodes.toNat := by simpa [BitVec.ult] using hftLtB
      omega
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hTryRow2
    refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, _, hctx, hftLt, hmIC,
      fun _ => ?_⟩
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hQ _)
      (fun _ => by c0_hfast_nogrp_nobound; exact hJNext trivial)

#assert_std3 cpc_arr_find_row2_cand_wp

public theorem cpc_arr_verify_row2_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hMatch : Γ.Has "cpc_arr_match_row2_dir" cpcArrMatchRow2DirSpec)
    (hJust : Γ.Has "cpc_arr_justify_eq" cpcArrJustifyEqSpec) :
    ∀ xs m Q X, cpcArrVerifyRow2Spec xs m Q X →
      Func.wp Γ cpc_arr_verify_row2_body xs m Q X := by
  rintro ⟨workPtr, stepPtr, selW, selR, ⟨⟩⟩ m Q X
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
  unfold Func.wp cpc_arr_verify_row2_body
  (try c0_hstraight); step_st_arr hmSt; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hwB => ?_)
  (try c0_hstraight); step_st_arr hmSt; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hrB => ?_)
  have hwLt : selW.toNat < p.nodes.size + c.nodesX.size := by
    have h1 : selW.toNat < ws.state.total_nodes.toNat := by
      dsimp only [Arg.val] at hwB; simpa [BitVec.ule] using hwB
    omega
  have hrLt : selR.toNat < p.nodes.size + c.nodesX.size := by
    have h1 : selR.toNat < ws.state.total_nodes.toNat := by
      dsimp only [Arg.val] at hrB; simpa [BitVec.ule] using hrB
    omega
  (try c0_hstraight); step_st_arr hmSt
  (try c0_hstraight); step_st_arr hmSt; rw [hstIn0, hstCert]
  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hMatch
  refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, _,
    hctx, hwLt, hrLt, hmIC, fun rm hrm01 hrmOk => ?_⟩
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hrm1B => ?_)
  have hrm1 : rm = 1#64 := by
    rcases hrm01 with rfl | rfl
    · dsimp only [Arg.val] at hrm1B; simp at hrm1B
    · rfl
  rcases hrmOk hrm1 with ⟨wnr, snr, baseTid, iTid, valTid, _, _, hwnr, harW, hopW, hstLt,
    hsnr, harS, hopS, ha3S, hp0, hp1, hp2, hselR⟩
  (try c0_hstraight)
  refine arr_wp_call_node_addr_ctx hAddr hctx hmIC rfl rfl hwLt rfl
    fun wnr' RnodeW hwnr' hmNodeW => ?_
  change (⟨p, c⟩ : DagView).nodeRec? selW.toNat = some wnr at hwnr
  rw [hwnr, Option.some.injEq] at hwnr'; subst hwnr'
  let rawW := rawNodeRec in0 cert selW.toNat
  have hnbW := nodeRec_bounds_of_rawDagCtx hctx (by rw [hdNodes]; exact hwLt) hwnr
  rcases hnbW with ⟨_, _, _, _, ha0EqW, ha1EqW, _⟩
  (try c0_hstraight); step_node_load rawW, hmNodeW; rw [ha0EqW]
  (try c0_hstraight); step_node_load rawW, hmNodeW; rw [ha1EqW]
  (try c0_hstraight)
  refine arr_wp_call_node_addr_ctx hAddr hctx hmIC rfl rfl (nid := wnr.a0.toNat)
    (by rw [← hdNodes]; exact hstLt)
    (by dsimp only [Arg.val]; exact UInt32.toNat_toBitVec _)
    fun snr' RnodeS hsnr' hmNodeS => ?_
  rw [hsnr, Option.some.injEq] at hsnr'; subst hsnr'
  let rawS := rawNodeRec in0 cert wnr.a0.toNat
  have hnbS := nodeRec_bounds_of_rawDagCtx hctx hstLt hsnr
  rcases hnbS with ⟨_, _, _, _, ha0EqS, _, _, _, _, _, _, _, _, hPoolBS, _⟩
  have hpSzS : snr.a0.toNat + 3 ≤ ((⟨p, c⟩ : DagView).poolForNode wnr.a0.toNat).size := by
    have h := (hPoolBS harS).1; omega
  have hiEq : ((⟨p, c⟩ : DagView).poolForNode wnr.a0.toNat)[snr.a0.toNat + 1]'(by omega) =
      iTid := by
    rw [Array.getElem?_eq_getElem (by omega), Option.some.injEq] at hp1; exact hp1
  (try c0_hstraight)
  refine arr_wp_call_pool_base_ctx hPoolBase wnr.a0.toNat hctx hmIC rfl rfl
    (by dsimp only [Arg.val]; exact UInt32.toNat_toBitVec _) ?_
  (try c0_hstraight); step_node_load rawS, hmNodeS; rw [ha0EqS]; (try c0_hstraight)
  refine arr_wp_call_rd_pool_at hRd32 hctx hmIC rfl (idx := snr.a0.toNat + 1)
    (by dsimp only [Arg.val]; rw [arr_bv64_sw_add1_toNat, UInt32.toNat_toBitVec]) (by omega) ?_
  rw [hiEq]
  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hJust
  refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
    allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms, F,
    hstepPtr, hactCopy, hm, fun rIJ hrIJ01 hrIJOk => ?_⟩
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hrIJ1B => ?_)
  have hijJ : DagArrJustifiesEq d premTerms s.header.concl iTid wnr.a1 true := by
    have hr1 : rIJ = 1#64 := by
      rcases hrIJ01 with rfl | rfl
      · dsimp only [Arg.val] at hrIJ1B; simp at hrIJ1B
      · rfl
    simpa using hrIJOk hr1
  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hJust
  refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
    allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms, F,
    hstepPtr, hactCopy, hm, fun rSel hrSel01 hrSelOk => ?_⟩
  c0_hfast_nogrp_nobound
  refine hQ rSel hrSel01 fun h1 => ⟨wnr.a0, baseTid, iTid, wnr.a1, valTid,
    ⟨wnr, by rw [hdNodes]; exact hwLt, hwnr, harW, hopW, rfl, rfl⟩,
    ⟨snr, hstLt, hsnr, harS, hopS, ha3S, hp0, hp1, hp2⟩,
    hselR, hijJ, by simpa using hrSelOk h1⟩

#assert_std3 cpc_arr_verify_row2_wp

/-! ## 2. Array Extensionality Scanners, Verifier (`0x00B3`), & `cpc_check_array` -/

public theorem cpc_arr_try_ext_lit_wp (Γ : Env)
    (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec) :
    ∀ xs m Q X, cpcArrTryExtLitSpec xs m Q X →
      Func.wp Γ cpc_arr_try_ext_lit_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, litTid, ⟨⟩⟩ m Q X
    ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R,
     hctx, hlitLt, hm, hQ⟩
  let d : DagView := ⟨p, c⟩
  have hdNodes : d.nNodes = p.nodes.size + c.nodesX.size := rfl
  unfold Func.wp cpc_arr_try_ext_lit_body; (try c0_hstraight)
  refine arr_wp_call_unwrap_not_ctx hUnwrap hctx hm rfl rfl hlitLt rfl fun inner hinnerLt => ?_
  refine wp_join_same (ts := [i32])
    (fun (atom, ()) => atom.toNat < p.nodes.size + c.nodesX.size)
    (fun _ (atom, ()) hatomLt => ?_)
    (fun _ hJAtom => by
      c0_hstraight; refine wp_jnz_split' (fun hneB => ?_) (fun _ => ?_)
      · c0_hfast_nogrp_nobound; apply hJAtom
        exact hinnerLt (bne_iff_ne.mp (by dsimp only [Arg.val] at hneB; exact hneB))
      · c0_hfast_nogrp_nobound; exact hJAtom _ hlitLt)
  (try dsimp only [Blocks.get]); (try c0_hstraight)
  refine arr_wp_call_node_addr_ctx hAddr hctx hm rfl rfl hatomLt rfl fun nr Rnode hnr hmNode => ?_
  let raw := rawNodeRec in0 cert atom.toNat
  have hnb := nodeRec_bounds_of_rawDagCtx hctx (by rw [hdNodes]; exact hatomLt) hnr
  rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopLo, hopHi, _, _, _, hInl2B, _⟩
  refine wp_join_same (ts := [i32])
    (fun (wantOp, ()) => wantOp = 13#32 ∨ wantOp = 14#32)
    (fun _ (wantOp, ()) hwantOp => ?_)
    (fun _ hJWant => by
      c0_hstraight; refine wp_jnz_split' (fun _ => ?_) (fun _ => ?_)
      · c0_hfast_nogrp_nobound; exact hJWant _ (Or.inl rfl)
      · c0_hfast_nogrp_nobound; exact hJWant _ (Or.inr rfl))
  (try dsimp only [Blocks.get]); (try c0_hstraight); step_node_load raw, hmNode; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hQ _) (fun hopArB => ?_)
  have ⟨har2, hopED⟩ : nr.ar = .inline2 ∧
      (nr.op = NodeOp.eq.toUInt16 ∨ nr.op = NodeOp.distinct.toUInt16) := by
    have hEq := bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hopArB; exact hopArB)
    rcases hwantOp with rfl | rfl
    · rcases arr_op_ar_of_eq hopLo hopHi NodeOp.eq.toUInt16 .inline2 hEq with ⟨h1, h2⟩
      exact ⟨h1, Or.inl h2⟩
    · rcases arr_op_ar_of_eq hopLo hopHi NodeOp.distinct.toUInt16 .inline2 hEq with ⟨h1, h2⟩
      exact ⟨h1, Or.inr h2⟩
  have ⟨hxLt, hyLt⟩ : nr.a0.toNat < atom.toNat ∧ nr.a1.toNat < atom.toNat := by
    rcases hInl2B har2 with ⟨hdt, _⟩ | ⟨_, h0, h1⟩
    · rcases hopED with h | h <;> (rw [h] at hdt; cases hdt)
    · exact ⟨h0, h1⟩
  (try c0_hstraight); step_node_load raw, hmNode; rw [ha0Eq]
  (try c0_hstraight); step_node_load raw, hmNode; rw [ha1Eq]
  (try c0_hstraight)
  refine arr_wp_call_node_addr_ctx hAddr hctx hm rfl rfl (nid := nr.a0.toNat) (by omega)
    (by dsimp only [Arg.val]; exact UInt32.toNat_toBitVec _)
    fun xnr RnodeX hxnr hmNodeX => ?_
  (try c0_hstraight)
  refine arr_wp_call_node_addr_ctx hAddr hctx hm rfl rfl (nid := nr.a1.toNat) (by omega)
    (by dsimp only [Arg.val]; exact UInt32.toNat_toBitVec _)
    fun _ RnodeY _ hmNodeY => ?_
  let rawX := rawNodeRec in0 cert nr.a0.toNat
  let rawY := rawNodeRec in0 cert nr.a1.toNat
  have hnbX := nodeRec_bounds_of_rawDagCtx hctx (by rw [hdNodes]; omega) hxnr
  rcases hnbX with ⟨_, _, _, _, _, ha1EqX, _, hopLoX, hopHiX, _, _, _, hInl2BX, _⟩
  (try c0_hstraight); step_node_load rawX, hmNodeX; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hQ _) (fun hxSelB => ?_)
  (try c0_hstraight); step_node_load rawY, hmNodeY; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hQ _) (fun _ => ?_)
  rcases arr_op_ar_of_eq hopLoX hopHiX NodeOp.arraySelect.toUInt16 .inline2
      (bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hxSelB; exact hxSelB)) with
    ⟨harX, hopX⟩
  have hkxLt : xnr.a1.toNat < nr.a0.toNat := by
    rcases hInl2BX harX with ⟨hdt, _⟩ | ⟨_, _, h1⟩
    · rw [hopX] at hdt; cases hdt
    · exact h1
  (try c0_hstraight); step_node_load rawX, hmNodeX
  (try c0_hstraight); step_node_load rawX, hmNodeX; rw [ha1EqX]
  (try c0_hstraight); step_node_load rawY, hmNodeY
  (try c0_hstraight); step_node_load rawY, hmNodeY; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hQ _) (fun _ => ?_)
  (try c0_hstraight)
  refine arr_wp_call_node_addr_ctx hAddr hctx hm rfl rfl (nid := xnr.a1.toNat) (by omega)
    (by dsimp only [Arg.val]; exact UInt32.toNat_toBitVec _)
    fun _ RnodeK _ hmNodeK => ?_
  let rawK := rawNodeRec in0 cert xnr.a1.toNat
  (try c0_hstraight); step_node_load rawK, hmNodeK; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hQ _) (fun _ => ?_)
  (try c0_hstraight); step_node_load rawK, hmNodeK
  (try c0_hstraight); step_node_load rawK, hmNodeK
  refine wp_join0_same True
    (fun _ _ => by
      dsimp only [Blocks.get_here]
      c0_hstraight
      refine wp_jnz_split' (fun _ => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact hQ _)
      c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hQ _)
        (fun _ => by c0_hfast_nogrp_nobound; exact hQ _))
    (fun _ hJ1 => by
      c0_hstraight
      refine wp_jnz_split' (fun _ => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact hJ1 trivial)
      c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hQ _)
        (fun _ => by c0_hfast_nogrp_nobound; exact hJ1 trivial))

#assert_std3 cpc_arr_try_ext_lit_wp

public theorem cpc_arr_find_ext_cand_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hTryExt : Γ.Has "cpc_arr_try_ext_lit" cpcArrTryExtLitSpec) :
    ∀ xs m Q X, cpcArrFindExtCandSpec xs m Q X →
      Func.wp Γ cpc_arr_find_ext_cand_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, concl, ⟨⟩⟩ m Q X
    ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R,
     hctx, hconclLt, hm, hQ⟩
  let d : DagView := ⟨p, c⟩
  have hdNodes : d.nNodes = p.nodes.size + c.nodesX.size := rfl
  unfold Func.wp cpc_arr_find_ext_cand_body; (try c0_hstraight)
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
  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hTryExt
  refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R, hctx, hcurLt, hm,
    fun _ => ?_⟩
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hQ _) (fun _ => ?_)
  (try c0_hstraight)
  refine arr_wp_call_node_addr_ctx hAddr hctx hm rfl rfl hcurLt rfl fun nr Rnode hnr hmNode => ?_
  let raw := rawNodeRec in0 cert cur.toNat
  have hnb := nodeRec_bounds_of_rawDagCtx hctx (by rw [hdNodes]; exact hcurLt) hnr
  rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopLo, hopHi, _, _, _, hInl2B, hPoolB, _⟩
  rcases arr_raw_op_ar_decode hopLo hopHi with ⟨_, hopOrIff, har2Iff, har3Iff⟩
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
    (try c0_hstraight); step_node_load raw, hmNode; rw [ha0Eq]
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hTryExt
    refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R, hctx,
      by rw [UInt32.toNat_toBitVec]; omega, hm, fun _ => ?_⟩
    c0_hstraight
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
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hTryExt
    refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R, hctx,
      by rw [UInt32.toNat_toBitVec]; exact hlkLt, hm, fun _ => ?_⟩
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hQ _) (fun _ => ?_)
    c0_hfast_nogrp_nobound
    have ha1Lt32 : nr.a1.toNat < 2 ^ 32 := by
      simpa [UInt32.toNat_toBitVec] using nr.a1.toBitVec.isLt
    have hkSucc : (k + (1 : Val i32)).toNat = k.toNat + 1 :=
      arr_bv32_succ_toNat (by omega)
    exact ihK (k + (1 : Val i32), ()) (by dsimp only; rw [hkSucc]; omega)
      (by dsimp only; rw [hkSucc]; omega)

#assert_std3 cpc_arr_find_ext_cand_wp

public theorem cpc_arr_verify_ext_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hJust : Γ.Has "cpc_arr_justify_eq" cpcArrJustifyEqSpec) :
    ∀ xs m Q X, cpcArrVerifyExtSpec xs m Q X →
      Func.wp Γ cpc_arr_verify_ext_body xs m Q X := by
  rintro ⟨workPtr, stepPtr, saTid, sbTid, ⟨⟩⟩ m Q X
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
  unfold Func.wp cpc_arr_verify_ext_body
  (try c0_hstraight); step_st_arr hmSt; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hsaB => ?_)
  (try c0_hstraight); step_st_arr hmSt; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hsbB => ?_)
  have hsaLt : saTid.toNat < p.nodes.size + c.nodesX.size := by
    have h1 : saTid.toNat < ws.state.total_nodes.toNat := by
      dsimp only [Arg.val] at hsaB; simpa [BitVec.ule] using hsaB
    omega
  have hsbLt : sbTid.toNat < p.nodes.size + c.nodesX.size := by
    have h1 : sbTid.toNat < ws.state.total_nodes.toNat := by
      dsimp only [Arg.val] at hsbB; simpa [BitVec.ule] using hsbB
    omega
  (try c0_hstraight); step_st_arr hmSt
  (try c0_hstraight); step_st_arr hmSt; rw [hstIn0, hstCert]
  (try c0_hstraight)
  refine arr_wp_call_node_addr_ctx hAddr hctx hmIC rfl rfl hsaLt rfl
    fun anr RnodeA hanr hmNodeA => ?_
  (try c0_hstraight)
  refine arr_wp_call_node_addr_ctx hAddr hctx hmIC rfl rfl hsbLt rfl
    fun bnr RnodeB hbnr hmNodeB => ?_
  let rawA := rawNodeRec in0 cert saTid.toNat
  let rawB := rawNodeRec in0 cert sbTid.toNat
  have hnbA := nodeRec_bounds_of_rawDagCtx hctx (by rw [hdNodes]; exact hsaLt) hanr
  have hnbB := nodeRec_bounds_of_rawDagCtx hctx (by rw [hdNodes]; exact hsbLt) hbnr
  rcases hnbA with ⟨_, _, _, _, ha0EqA, ha1EqA, _, hopLoA, hopHiA, _, _, _, hInl2BA, _⟩
  rcases hnbB with ⟨_, _, _, _, ha0EqB, ha1EqB, _, hopLoB, hopHiB, _⟩
  (try c0_hstraight); step_node_load rawA, hmNodeA; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun haSelB => ?_)
  (try c0_hstraight); step_node_load rawB, hmNodeB; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hbSelB => ?_)
  rcases arr_op_ar_of_eq hopLoA hopHiA NodeOp.arraySelect.toUInt16 .inline2
      (bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at haSelB; exact haSelB)) with
    ⟨harA, hopA⟩
  rcases arr_op_ar_of_eq hopLoB hopHiB NodeOp.arraySelect.toUInt16 .inline2
      (bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hbSelB; exact hbSelB)) with
    ⟨harB, hopB⟩
  have hkLt : anr.a1.toNat < saTid.toNat := by
    rcases hInl2BA harA with ⟨hdt, _⟩ | ⟨_, _, h1⟩
    · rw [hopA] at hdt; cases hdt
    · exact h1
  (try c0_hstraight); step_node_load rawA, hmNodeA; rw [ha0EqA]
  (try c0_hstraight); step_node_load rawA, hmNodeA; rw [ha1EqA]
  (try c0_hstraight); step_node_load rawB, hmNodeB; rw [ha0EqB]
  (try c0_hstraight); step_node_load rawB, hmNodeB; rw [ha1EqB]; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hkEqB => ?_)
  have hkEq : anr.a1 = bnr.a1 := UInt32.toBitVec_inj.mp
    (bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hkEqB; exact hkEqB))
  (try c0_hstraight)
  refine arr_wp_call_node_addr_ctx hAddr hctx hmIC rfl rfl (nid := anr.a1.toNat) (by omega)
    (by dsimp only [Arg.val]; exact UInt32.toNat_toBitVec _)
    fun knr RnodeK hknr hmNodeK => ?_
  let rawK := rawNodeRec in0 cert anr.a1.toNat
  have hnbK := nodeRec_bounds_of_rawDagCtx hctx (by rw [hdNodes]; omega) hknr
  rcases hnbK with ⟨_, _, _, _, ha0EqK, ha1EqK, _, hopLoK, hopHiK, _⟩
  (try c0_hstraight); step_node_load rawK, hmNodeK; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hkOpB => ?_)
  rcases arr_op_ar_of_eq hopLoK hopHiK NodeOp.arrayDeqDiff.toUInt16 .inline2
      (bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hkOpB; exact hkOpB)) with
    ⟨harK, hopK⟩
  (try c0_hstraight); step_node_load rawK, hmNodeK; rw [ha0EqK]; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hka0B => ?_)
  (try c0_hstraight); step_node_load rawK, hmNodeK; rw [ha1EqK]; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hka1B => ?_)
  have hka0 : knr.a0 = anr.a0 := UInt32.toBitVec_inj.mp
    (bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hka0B; exact hka0B))
  have hka1 : knr.a1 = bnr.a0 := UInt32.toBitVec_inj.mp
    (bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hka1B; exact hka1B))
  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hJust
  refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
    allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms, F,
    hstepPtr, hactCopy, hm, fun rAB hrAB01 hrABOk => ?_⟩
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hrAB1B => ?_)
  have habJ : DagArrJustifiesEq d premTerms s.header.concl anr.a0 bnr.a0 true := by
    have hr1 : rAB = 1#64 := by
      rcases hrAB01 with rfl | rfl
      · dsimp only [Arg.val] at hrAB1B; simp at hrAB1B
      · rfl
    simpa using hrABOk hr1
  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hJust
  refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
    allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms, F,
    hstepPtr, hactCopy, hm, fun rSab hrSab01 hrSabOk => ?_⟩
  c0_hfast_nogrp_nobound
  refine hQ rSab hrSab01 fun h1 => ⟨anr.a0, bnr.a0, anr.a1,
    ⟨anr, by rw [hdNodes]; exact hsaLt, hanr, harA, hopA, rfl, rfl⟩,
    ⟨bnr, by rw [hdNodes]; exact hsbLt, hbnr, harB, hopB, rfl, hkEq.symm⟩,
    ⟨knr, by rw [hdNodes]; omega, hknr, harK, hopK, hka0, hka1⟩,
    habJ, by simpa using hrSabOk h1⟩

#assert_std3 cpc_arr_verify_ext_wp

public theorem cpc_check_array_wp (Γ : Env)
    (hCheckRow1 : Γ.Has "cpc_arr_check_row1" cpcArrCheckRow1Spec)
    (hFindRow2 : Γ.Has "cpc_arr_find_row2_cand" cpcArrFindRow2CandSpec)
    (hVerRow2 : Γ.Has "cpc_arr_verify_row2" cpcArrVerifyRow2Spec)
    (hFindExt : Γ.Has "cpc_arr_find_ext_cand" cpcArrFindExtCandSpec)
    (hVerExt : Γ.Has "cpc_arr_verify_ext" cpcArrVerifyExtSpec) :
    ∀ xs m Q X, cpcCheckArraySpec xs m Q X →
      Func.wp Γ cpc_check_array_body xs m Q X := by
  rintro ⟨workPtr, stepBase, pos, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen,
     in0, cert, p, rom, c, allSorts, allSyms, allNodes, stepIdx,
     ws, s, premTerms, F, hstepBase, hact, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  have hactCopy := hact
  rcases hact with ⟨hctx, _, _, hstEq, _, _, _, _, hstepLt, hsAt, hposEnc, _, _, _⟩
  have hinv := rawDagCtx_inv hctx
  have hdagC := hctx.1.2.2; simp only [↓reduceIte] at hdagC
  have hcertFit : certPtr.toNat + cert.length < 2 ^ 64 := hdagC.2.1
  have htotN32 : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32 := by
    have ht := hdagC.2.2.2.2; rw [← hinv.2.2.1, ← hinv.2.2.2.1] at ht
    exact Nat.lt_trans ht (by decide)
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
    ⟨_, _, _, _, _, hstepBnd, hnextLe, hhdrMatch, _, _, _⟩
  have hswLt : c.header.stepWords.toNat < 2 ^ 32 := c.header.stepWords.toBitVec.isLt
  let stepOff := c.header.layout.stepOff
  let sh := stepHdrAt cert (stepOff + 4 * pos.toNat)
  rcases stepHdr_fields_of_toWire (sh := sh) hhdrMatch with
    ⟨_, hopcNatEq, hflagsIff, hconclW, _, _⟩
  have hshConcl : sh.concl = s.header.concl.toBitVec := by rw [hconclW]
  have hshAddr : stepBase + (pos <<< (OfNat.ofNat 2 : Nat)) =
      certPtr + BitVec.ofNat 64 (stepOff + 4 * pos.toNat) := by
    rw [hstepBase, show pos <<< (OfNat.ofNat 2 : Nat) = pos <<< 2#64 from rfl,
      bv64_shl2_eq (by omega), ptr_add_ofNat_assoc]
  have hmIC : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      (CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F)) m :=
    sep_cast hm (by ac_rfl)
  have hmCert : (bytes certPtr cert ⋆
      (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F)) m :=
    sep_cast hm (by ac_rfl)
  have hmSh := bytes_focus_stepHdr (off := stepOff + 4 * pos.toNat) (by omega) (by omega) hmCert
  obtain ⟨Rst, hmSt⟩ := arr_cpcWork_state_sep hm
  have hstIn0 : ws.state.in0_ptr = in0Ptr := by rw [hstEq]; rfl
  have hstCert : ws.state.cert_ptr = certPtr := by rw [hstEq]; rfl
  have hstTotN : ws.state.total_nodes.toNat = p.nodes.size + c.nodesX.size := by
    rw [htotNEq, hstEq]; dsimp only [mkExpectedCpcState]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htotN32]
  unfold Func.wp cpc_check_array_body
  (try c0_hstraight); step_st_arr hmSt
  (try c0_hstraight); step_st_arr hmSt; rw [hstIn0, hstCert]
  (try c0_hstraight)
  refine wp_load_bytes_zero rfl (by decide) hmSh hshAddr
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_opc_flags ?_
  (try c0_hstraight)
  refine wp_load_bytes_zero rfl (by decide) hmSh hshAddr
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_opc_flags ?_
  (try c0_hstraight)
  refine wp_load_bytes_off 4 rfl (by decide) hmSh (congrArg (· + 4#64) hshAddr)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_concl ?_
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hfl0B => ?_)
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hopcLoB => ?_)
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hopcHiB => ?_)
  have hfl0 : s.header.flags = stepFlagNone :=
    hflagsIff.mp (bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hfl0B; exact hfl0B))
  have hopcLo : 0x00B0 ≤ s.header.opc.toNat := by
    rw [hopcNatEq]; dsimp only [Arg.val] at hopcLoB; simpa [BitVec.ult] using hopcLoB
  have hopcHi : s.header.opc.toNat ≤ 0x00B3 := by
    rw [hopcNatEq]; dsimp only [Arg.val] at hopcHiB; simpa [BitVec.ult] using hopcHiB
  (try c0_hstraight); step_st_arr hmSt; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hconclB => ?_)
  have hconclSz : s.header.concl.toNat < p.nodes.size + c.nodesX.size := by
    have h1 : sh.concl.toNat < ws.state.total_nodes.toNat := by
      dsimp only [Arg.val] at hconclB; simpa [BitVec.ule] using hconclB
    rw [hshConcl, UInt32.toNat_toBitVec] at h1; omega
  have hconclDag : s.header.concl.toNat < (⟨p, c⟩ : DagView).nNodes := hconclSz
  c0_hstraight; refine wp_jnz_split' (fun hrow1B => ?_) (fun hnotRow1B => ?_)
  · have hopcMaskEq : (sh.opc_flags &&& (65535 : Val i32)) = (sh.opc_flags &&& 0xFFFF#32) := rfl
    have hopcRow1 : s.header.opc = StepOp.arraysReadOverWrite1.toUInt16 := by
      have h := congrArg BitVec.toNat
        (of_decide_eq_true (by dsimp only [Arg.val] at hrow1B; simpa [hopcMaskEq] using hrow1B))
      rw [← hopcNatEq] at h; exact UInt16.toNat_inj.mp h
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hCheckRow1
    refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
      allSorts, allSyms, allNodes, stepIdx, pos.toNat, ws, s, premTerms, F,
      hshAddr, hshConcl, hactCopy, hm, fun r hr01 hrOk => ?_⟩
    c0_hfast_nogrp_nobound
    exact hQ r hr01 fun h1 => ⟨hfl0, hconclDag, Or.inl ⟨hopcRow1, hrOk h1⟩⟩
  · have hopcMaskEq : (sh.opc_flags &&& (65535 : Val i32)) = (sh.opc_flags &&& 0xFFFF#32) := rfl
    have hneRow1 : s.header.opc.toNat ≠ 0x00B2 := fun h => by
      have hb : ((sh.opc_flags &&& 0xFFFF#32) == 0x00B2#32) = false := by
        dsimp only [Arg.val] at hnotRow1B; simpa [hopcMaskEq] using hnotRow1B
      have heq : (sh.opc_flags &&& 0xFFFF#32) = 0x00B2#32 :=
        BitVec.eq_of_toNat_eq (by rw [← hopcNatEq, h]; rfl)
      rw [heq] at hb; cases hb
    refine wp_join0_same
      (s.header.opc = StepOp.arraysReadOverWrite.toUInt16 ∨
       s.header.opc = StepOp.arraysReadOverWriteContra.toUInt16)
      (fun _ hopcRow2 => ?_)
      (fun _ hJRow2 => ?_)
    · dsimp only [Blocks.get_here]
      (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hFindRow2
      refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
        allSorts, allSyms, allNodes, stepIdx, pos.toNat, ws, s, premTerms, F,
        hshAddr, hshConcl, hactCopy, hm, fun pair => ?_⟩
      c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun _ => ?_)
      (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hVerRow2
      refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
        allSorts, allSyms, allNodes, stepIdx, pos.toNat, ws, s, premTerms, F,
        hshAddr, hactCopy, hm, fun r hr01 hrOk => ?_⟩
      c0_hfast_nogrp_nobound
      exact hQ r hr01 fun h1 => ⟨hfl0, hconclDag, Or.inr (Or.inl ⟨hopcRow2, _, _, hrOk h1⟩)⟩
    · c0_hstraight; refine wp_jnz_split' (fun hrowB => ?_) (fun hnotRowB => ?_)
      · c0_hfast_nogrp_nobound; apply hJRow2; apply Or.inl
        have h := congrArg BitVec.toNat
          (of_decide_eq_true (by dsimp only [Arg.val] at hrowB; simpa [hopcMaskEq] using hrowB))
        rw [← hopcNatEq] at h; exact UInt16.toNat_inj.mp h
      · c0_hstraight; refine wp_jnz_split' (fun hrowCB => ?_) (fun hnotRowCB => ?_)
        · c0_hfast_nogrp_nobound; apply hJRow2; apply Or.inr
          have h := congrArg BitVec.toNat
            (of_decide_eq_true (by dsimp only [Arg.val] at hrowCB; simpa [hopcMaskEq] using hrowCB))
          rw [← hopcNatEq] at h; exact UInt16.toNat_inj.mp h
        · have hneRow : s.header.opc.toNat ≠ 0x00B0 := fun h => by
            have hb : ((sh.opc_flags &&& 0xFFFF#32) == 0x00B0#32) = false := by
              dsimp only [Arg.val] at hnotRowB; simpa [hopcMaskEq] using hnotRowB
            have heq : (sh.opc_flags &&& 0xFFFF#32) = 0x00B0#32 :=
              BitVec.eq_of_toNat_eq (by rw [← hopcNatEq, h]; rfl)
            rw [heq] at hb; cases hb
          have hneRowC : s.header.opc.toNat ≠ 0x00B1 := fun h => by
            have hb : ((sh.opc_flags &&& 0xFFFF#32) == 0x00B1#32) = false := by
              dsimp only [Arg.val] at hnotRowCB; simpa [hopcMaskEq] using hnotRowCB
            have heq : (sh.opc_flags &&& 0xFFFF#32) = 0x00B1#32 :=
              BitVec.eq_of_toNat_eq (by rw [← hopcNatEq, h]; rfl)
            rw [heq] at hb; cases hb
          have hopcExt : s.header.opc = StepOp.arraysExt.toUInt16 :=
            UInt16.toNat_inj.mp (by change s.header.opc.toNat = 0x00B3; omega)
          (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hFindExt
          refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, _, hctx,
            by rw [hshConcl, UInt32.toNat_toBitVec]; exact hconclSz, hmIC, fun epair => ?_⟩
          c0_hstraight
          refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun _ => ?_)
          (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hVerExt
          refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
            allSorts, allSyms, allNodes, stepIdx, pos.toNat, ws, s, premTerms, F,
            hshAddr, hactCopy, hm, fun r hr01 hrOk => ?_⟩
          c0_hfast_nogrp_nobound
          exact hQ r hr01 fun h1 => ⟨hfl0, hconclDag, Or.inr (Or.inr ⟨hopcExt, _, _, hrOk h1⟩)⟩

#assert_std3 cpc_check_array_wp

/-! ## 3. 14-Function `RulesArray` Segment Certificate (`cpcRulesArray_tableImpl`) -/

public section

/-- All 14 functions of `cpc_rules_array_fns` satisfy `rulesArraySpecs` (`<= std3`). -/
theorem cpcRulesArray_tableImpl (Γ : Env)
    (hV : Γ.Sat Validate.specs) (hR : Γ.Sat rulesSpecs)
    (hC : Γ.Sat subCcLfkSpecs) (hArr : Γ.Sat rulesArraySpecs) :
    TableImpl Γ cpc_rules_array_fns rulesArraySpecs :=
  ⟨SpecEntry.Impl.of (cpc_arr_or_has_lit_wp Γ (has_cpc_rd_u32 hV) (has_cpc_node_addr hV)
     (has_cpc_node_pool_base hR) (has_cpc_lit_justifies_eq hC)),
   SpecEntry.Impl.of (cpc_arr_justify_eq_wp Γ (has_cpc_justify_eq hC) (has_cpc_node_addr hV)
     (has_cpc_lit_justifies_eq hC) (has_cpc_arr_or_has_lit hArr)),
   SpecEntry.Impl.of (cpc_arr_eq_or_just_wp Γ (has_cpc_arr_justify_eq hArr)),
   SpecEntry.Impl.of (cpc_arr_find_pos_eq_wp Γ (has_cpc_rd_u32 hV) (has_cpc_node_addr hV)
     (has_cpc_node_pool_base hR)),
   SpecEntry.Impl.of (cpc_arr_verify_row1_dir_wp Γ (has_cpc_rd_u32 hV) (has_cpc_node_addr hV)
     (has_cpc_node_pool_base hR) (has_cpc_arr_justify_eq hArr) (has_cpc_arr_eq_or_just hArr)),
   SpecEntry.Impl.of (cpc_arr_check_row1_wp Γ (has_cpc_node_addr hV)
     (has_cpc_arr_find_pos_eq hArr) (has_cpc_arr_verify_row1_dir hArr)),
   SpecEntry.Impl.of (cpc_arr_match_row2_dir_wp Γ (has_cpc_rd_u32 hV) (has_cpc_node_addr hV)
     (has_cpc_node_pool_base hR)),
   SpecEntry.Impl.of (cpc_arr_try_row2_lit_wp Γ (has_cpc_unwrap_not hR) (has_cpc_node_addr hV)
     (has_cpc_arr_match_row2_dir hArr)),
   SpecEntry.Impl.of (cpc_arr_find_row2_cand_wp Γ (has_cpc_rd_u32 hV) (has_cpc_node_addr hV)
     (has_cpc_node_pool_base hR) (has_cpc_arr_try_row2_lit hArr)),
   SpecEntry.Impl.of (cpc_arr_verify_row2_wp Γ (has_cpc_rd_u32 hV) (has_cpc_node_addr hV)
     (has_cpc_node_pool_base hR) (has_cpc_arr_match_row2_dir hArr) (has_cpc_arr_justify_eq hArr)),
   SpecEntry.Impl.of (cpc_arr_try_ext_lit_wp Γ (has_cpc_unwrap_not hR) (has_cpc_node_addr hV)),
   SpecEntry.Impl.of (cpc_arr_find_ext_cand_wp Γ (has_cpc_rd_u32 hV) (has_cpc_node_addr hV)
     (has_cpc_node_pool_base hR) (has_cpc_arr_try_ext_lit hArr)),
   SpecEntry.Impl.of (cpc_arr_verify_ext_wp Γ (has_cpc_node_addr hV)
     (has_cpc_arr_justify_eq hArr)),
   SpecEntry.Impl.of (cpc_check_array_wp Γ (has_cpc_arr_check_row1 hArr)
     (has_cpc_arr_find_row2_cand hArr) (has_cpc_arr_verify_row2 hArr)
     (has_cpc_arr_find_ext_cand hArr) (has_cpc_arr_verify_ext hArr)),
   trivial⟩

#assert_std3 cpcRulesArray_tableImpl

end

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules
