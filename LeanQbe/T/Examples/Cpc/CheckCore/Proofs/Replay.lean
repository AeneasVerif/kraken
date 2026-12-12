/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.SmtLib2.Sort
public import LeanQbe.T.Examples.Cpc.Wire.Format
public import LeanQbe.T.Examples.Cpc.Wire.Opcodes
public import LeanQbe.T.Examples.Cpc.Wire.Decode
public import LeanQbe.T.Examples.Cpc.Wire.Wf
public import LeanQbe.T.Examples.Cpc.Dag.View
public import LeanQbe.T.Examples.Cpc.Dag.Typing
public import LeanQbe.T.Examples.Cpc.Rules.Proof
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Header
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.HeaderLemmas
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Replay
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Core
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Inv
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Replay
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SpecMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Base
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.DecodeProj
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.WorkCarve
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.StepInv
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Steps
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Cert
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
# Shared CPC/Sundance Pass-2 Replay WP Proofs (`Cpc.CheckCore.Proofs.Replay`)

Proves `<= std3` (`set_option framecalc.check true`, `0` sorry, `0` `maxHeartbeats` bumps)
FrameCalc WP soundness for the shared Pass-2 replay spine (delivering `CPC PR 1.2` and unifying
`Cpc` / `Sundance` replay):

1. `proofOk_of_rawProofOk`: exact equivalence from `[P-Spec]`-pure `RawProofOk R p c` to L3
   `Cpc.Rules.ProofOk R p c` (unlocking `ProofOk_unsat` and `ProofOk_unsatUnder`).
2. `cpc_is_false_node_wp`: refines `cpc_is_false_node` to `(DagView.mk p c).isFalseNodeB` across
   `PROB.NODE ‖ CERT.NODEX`.
3. `cpc_replay_one_step_wp` & `cpc_replay_loop_wp`: parametric in ANY `R : StepRulePred` and
   rule-dispatch hook `Γ.Has "cpc_dispatch_rule" (cpcDispatchRuleSpec R)`, proving
   `rc = 1#64 → Rules.ProofOk R p c`.
4. `cpc_dispatch_rule_fail_wp`, `cpc_check_control_bytes_wp`, and closed
   `cpcReplayControlModule_ok : ModuleOk cpcReplayControlEnv cpcReplayControlMod` (`47` fns,
   `<= std3`), establishing `rc = 1#64 → ... ∧ p.Unsat`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Replay

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.FC.RegionBytes LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32 LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Replay
open LeanQbe.T.Examples.Cpc.CheckCore.Spec
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Replay
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC

/-! ## 1. Pure Bridge: `RawProofOk R p c` → `Cpc.Rules.ProofOk R p c` -/

private def toReplayScopes (scs : List (Nat × TermId)) : List ReplayScope :=
  scs.map fun sc => ⟨sc.1, sc.2⟩

private theorem rawResolvePrems?_eq_resolvePrems? (stepIdx : Nat)
    (facts : Array (Option TermId)) (scopes : List ReplayScope) :
    ∀ prems : List FactId,
      rawResolvePrems? stepIdx facts prems =
      resolvePrems? { stepIdx := stepIdx, facts := facts, scopes := scopes } prems
  | [] => rfl
  | pf :: rest => by
    unfold rawResolvePrems? resolvePrems?
    dsimp only
    split
    · cases facts[pf.toNat]? with
      | none => rfl
      | some o =>
        cases o with
        | none => rfl
        | some tid =>
          dsimp only
          rw [rawResolvePrems?_eq_resolvePrems? stepIdx facts scopes rest]
          rfl
    · rfl

private theorem stepOk_of_rawStepOk {R : StepRulePred} {p : Prob} {c : Cert}
    {allNodes : Array ValidNodeInfo} {stepIdx : Nat}
    {fs fs' : Array (Option TermId)} {scs scs' : List (Nat × TermId)} {s : StepRec}
    (h : RawStepOk R p c allNodes stepIdx fs scs s fs' scs') :
    StepOk R p c allNodes
      { stepIdx := stepIdx, facts := fs, scopes := toReplayScopes scs }
      s
      { stepIdx := stepIdx + 1, facts := fs', scopes := toReplayScopes scs' } := by
  rcases h with ⟨hfl, hfr, hconcl, opc, premTerms, hopc, hres, hbody⟩
  refine ⟨hfl, hfr, hconcl, opc, premTerms, hopc, ?_, ?_⟩
  · rwa [← rawResolvePrems?_eq_resolvePrems?]
  · cases opc with
    | assume =>
      rcases hbody with ⟨hscs, hp0, hslot, rfl, rfl⟩
      exact ⟨by simp [toReplayScopes, hscs], hp0, hslot, rfl⟩
    | lemma =>
      rcases hbody with ⟨hp0, hslot, rfl, rfl⟩
      exact ⟨hp0, hslot, rfl⟩
    | push =>
      rcases hbody with ⟨hp0, ha0, hlen, rfl, rfl⟩
      exact ⟨hp0, ha0, by simpa [toReplayScopes] using hlen, rfl⟩
    | pop =>
      rcases hbody with ⟨pushIdx, hypTid, scRest, bodyTid, hscEq, hp1, ha0, hpt, himp, hsc'Eq, hpop⟩
      exact ⟨⟨pushIdx, hypTid⟩, toReplayScopes scRest, bodyTid, by simp [toReplayScopes, hscEq],
        hp1, ha0, hpt, himp, rfl, by simp [toReplayScopes, hsc'Eq], hpop⟩
    | _ =>
      rcases hbody with ⟨hR, rfl, rfl⟩
      exact ⟨hR, rfl⟩

private theorem stepsOk_of_rawStepsOk {R : StepRulePred} {p : Prob} {c : Cert}
    {allNodes : Array ValidNodeInfo} :
    ∀ {steps : List StepRec} {idx idxF : Nat}
      {fs fsF : Array (Option TermId)} {scs scsF : List (Nat × TermId)},
      RawStepsOk R p c allNodes idx fs scs steps idxF fsF scsF →
      StepsOk R p c allNodes
        { stepIdx := idx, facts := fs, scopes := toReplayScopes scs }
        steps
        { stepIdx := idxF, facts := fsF, scopes := toReplayScopes scsF }
  | [], idx, idxF, fs, fsF, scs, scsF, h => by
    rcases h with ⟨rfl, rfl, rfl⟩
    exact .nil _
  | s :: rest, idx, idxF, fs, fsF, scs, scsF, h => by
    rcases h with ⟨fs1, scs1, hstep, hrest⟩
    exact .cons (stepOk_of_rawStepOk hstep) (stepsOk_of_rawStepsOk hrest)

/-- Bridge `[P-Spec]`-pure `RawProofOk R p c` directly to L3 `Cpc.Rules.ProofOk R p c`. -/
public theorem proofOk_of_rawProofOk {R : StepRulePred} {p : Prob} {c : Cert}
    (h : RawProofOk R p c) : ProofOk R p c := by
  rcases h with ⟨allSorts, allSyms, allNodes, idxFin, factsFin, lastTid,
    hpWf, hcWf, htables, hsteps, hpos, hlast, hfalse⟩
  exact ⟨allSorts, allSyms, allNodes,
    { stepIdx := idxFin, facts := factsFin, scopes := [] }, lastTid,
    ⟨hpWf, hcWf, htables⟩, stepsOk_of_rawStepsOk hsteps, rfl, hpos, hlast, hfalse⟩

private theorem rawStepsOk_append_one {R : RawStepRulePred} {p : Prob} {c : Cert}
    {allNodes : Array ValidNodeInfo} :
    ∀ {steps : List StepRec} {idx idxM : Nat}
      {fs fsM fsF : Array (Option TermId)} {scs scsM scsF : List (Nat × TermId)} {s : StepRec},
      RawStepsOk R p c allNodes idx fs scs steps idxM fsM scsM →
      RawStepOk R p c allNodes idxM fsM scsM s fsF scsF →
      RawStepsOk R p c allNodes idx fs scs (steps ++ [s]) (idxM + 1) fsF scsF
  | [], _, _, _, _, _, _, _, _, _, hpre, hlast => by
    rcases hpre with ⟨rfl, rfl, rfl⟩
    exact ⟨_, _, hlast, rfl, rfl, rfl⟩
  | x :: xs, _, _, _, _, _, _, _, _, _, hpre, hlast => by
    rcases hpre with ⟨fs1, scs1, hx, hxs⟩
    exact ⟨fs1, scs1, hx, rawStepsOk_append_one hxs hlast⟩

/-! ## 2. Spec Meta-Theorems (`XFree`, Signatures, `Nodup`, `Has`) -/

private theorem list_mem_of_getElem?_replay {α : Type _} :
    ∀ {xs : List α} {i : Nat} {x : α}, xs[i]? = some x → x ∈ xs
  | _ :: _, 0, _, h => (Option.some.inj h) ▸ List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (list_mem_of_getElem?_replay h)

private theorem sat_has_at_replay {Γ : Env} {tbl : List SpecEntry} (h : Γ.Sat tbl) (i : Nat)
    {e : SpecEntry} (hget : tbl[i]? = some e) (hxf : e.spec.XFree) :
    Γ.Has e.name e.spec :=
  h.has (list_mem_of_getElem?_replay hget) hxf

public section

theorem cpcIsFalseNodeSpec_xfree : cpcIsFalseNodeSpec.XFree := by xfree
theorem cpcReplayOneStepSpec_xfree (R : RawStepRulePred) :
    (cpcReplayOneStepSpec R).XFree := by xfree
theorem cpcReplayLoopSpec_xfree (R : RawStepRulePred) :
    (cpcReplayLoopSpec R).XFree := by xfree

/-- Full 47-entry specification table for `cpcReplayControlMod`. -/
def replayControlSpecs : List SpecEntry :=
  Validate.specs ++ replayControlSuffixSpecs

end

private theorem cpcDispatchRuleSpec_xfree (R : RawStepRulePred) :
    (cpcDispatchRuleSpec R).XFree := by xfree

private theorem replayControlSpecs_sigs :
    replayControlSpecs.map SpecEntry.sig = cpcReplayControlMod.fns.map Fn.sig := rfl

private theorem has_cpc_dispatch_rule_ctrl {Γ : Env} (h : Γ.Sat replayControlSpecs) :
    Γ.Has "cpc_dispatch_rule" (cpcDispatchRuleSpec rawNoExtraRule) :=
  sat_has_at_replay h 42 rfl (cpcDispatchRuleSpec_xfree rawNoExtraRule)

private theorem has_cpc_is_false_node {Γ : Env} (h : Γ.Sat replayControlSpecs) :
    Γ.Has "cpc_is_false_node" cpcIsFalseNodeSpec :=
  sat_has_at_replay h 43 rfl cpcIsFalseNodeSpec_xfree

private theorem has_cpc_replay_one_step_ctrl {Γ : Env} (h : Γ.Sat replayControlSpecs) :
    Γ.Has "cpc_replay_one_step" (cpcReplayOneStepSpec rawNoExtraRule) :=
  sat_has_at_replay h 44 rfl (cpcReplayOneStepSpec_xfree rawNoExtraRule)

private theorem has_cpc_replay_loop_ctrl {Γ : Env} (h : Γ.Sat replayControlSpecs) :
    Γ.Has "cpc_replay_loop" (cpcReplayLoopSpec rawNoExtraRule) :=
  sat_has_at_replay h 45 rfl (cpcReplayLoopSpec_xfree rawNoExtraRule)

/-! ## 3. `cpc_is_false_node` & Fail-Closed `cpc_dispatch_rule` WP Proofs -/

private theorem isFalseNodeB_eq_raw {in0 cert : List UInt8} {p : Prob} {rom : List UInt8}
    {c : Cert} {tid : BitVec 32} (hsp : splitIn0 in0 = some (p, rom))
    (hdc : decodeCert cert = some c) (htid : tid.toNat < p.nodes.size + c.nodesX.size) :
    (DagView.mk p c).isFalseNodeB (UInt32.ofBitVec tid) =
      ((rawNodeRec in0 cert tid.toNat).op_ar == 0x00000003#32 &&
       (rawNodeRec in0 cert tid.toNat).a0 == 0#32 &&
       (rawNodeRec in0 cert tid.toNat).a1 == 0#32) := by
  have hrec := rawNodeRec_toWire?_of_decode hsp hdc htid
  unfold DagView.isFalseNodeB
  cases hnr : (DagView.mk p c).nodeRec? tid.toNat with
  | none =>
    exfalso
    unfold DagView.nodeRec? at hnr
    by_cases hlt : tid.toNat < p.nodes.size
    · simp [hlt] at hnr
    · have hlt2 : tid.toNat - p.nodes.size < c.nodesX.size := by omega
      simp [hlt, hlt2] at hnr
  | some r =>
    rw [hnr] at hrec
    have htidToNat : (UInt32.ofBitVec tid).toNat = tid.toNat := rfl
    rw [htidToNat, hnr]
    change (r.op == NodeOp.boolFalse.toUInt16 && r.ar == .inline0 && r.a0 == 0 && r.a1 == 0) = _
    unfold CpcNodeRec.toWire? NodeRec.ofRaw? at hrec
    dsimp only at hrec
    cases har : ArityCode.ofUInt16? ((UInt32.ofBitVec (rawNodeRec in0 cert tid.toNat).op_ar) >>>
      16).toUInt16 with
    | none => rw [har] at hrec; cases hrec
    | some ar =>
      rw [har] at hrec
      cases hrec
      have ha0 : (UInt32.ofBitVec (rawNodeRec in0 cert tid.toNat).a0 == 0) =
          ((rawNodeRec in0 cert tid.toNat).a0 == 0#32) := by
        cases h : (rawNodeRec in0 cert tid.toNat).a0 == 0#32 with
        | true =>
          have heq : (rawNodeRec in0 cert tid.toNat).a0 = 0#32 := of_decide_eq_true h
          rw [heq]; rfl
        | false =>
          have hne : (rawNodeRec in0 cert tid.toNat).a0 ≠ 0#32 := of_decide_eq_false h
          exact beq_false_of_ne (fun he => hne (congrArg UInt32.toBitVec he))
      have ha1 : (UInt32.ofBitVec (rawNodeRec in0 cert tid.toNat).a1 == 0) =
          ((rawNodeRec in0 cert tid.toNat).a1 == 0#32) := by
        cases h : (rawNodeRec in0 cert tid.toNat).a1 == 0#32 with
        | true =>
          have heq : (rawNodeRec in0 cert tid.toNat).a1 = 0#32 := of_decide_eq_true h
          rw [heq]; rfl
        | false =>
          have hne : (rawNodeRec in0 cert tid.toNat).a1 ≠ 0#32 := of_decide_eq_false h
          exact beq_false_of_ne (fun he => hne (congrArg UInt32.toBitVec he))
      have hop : ((UInt32.ofBitVec (rawNodeRec in0 cert tid.toNat).op_ar).toUInt16 ==
            NodeOp.boolFalse.toUInt16 && ar == .inline0) =
          ((rawNodeRec in0 cert tid.toNat).op_ar == 0x00000003#32) := by
        cases h : (rawNodeRec in0 cert tid.toNat).op_ar == 0x00000003#32 with
        | true =>
          have heq : (rawNodeRec in0 cert tid.toNat).op_ar = 0x00000003#32 := of_decide_eq_true h
          rw [heq] at har ⊢
          have har0 : ar = .inline0 := by
            have h0 : ArityCode.ofUInt16? 0 = some .inline0 := rfl
            rw [show ((UInt32.ofBitVec 0x00000003#32) >>> 16).toUInt16 = 0 from rfl, h0] at har
            exact Option.some.inj har.symm
          rw [har0]; rfl
        | false =>
          have hne : (rawNodeRec in0 cert tid.toNat).op_ar ≠ 0x00000003#32 := of_decide_eq_false h
          apply Bool.eq_false_iff.mpr
          intro ht
          simp only [Bool.and_eq_true, beq_iff_eq] at ht
          rcases ht with ⟨hlo, har0B⟩
          have har0 : ar = .inline0 := by cases ar <;> first | rfl | cases har0B
          subst har0
          have hhi : (((UInt32.ofBitVec (rawNodeRec in0 cert tid.toNat).op_ar) >>> 16).toUInt16) =
            0 :=
            (toUInt16_of_arityCodeOfUInt16? har).symm
          have hloN : (rawNodeRec in0 cert tid.toNat).op_ar.toNat % 65536 = 3 := by
            have := congrArg UInt16.toNat hlo
            rw [show NodeOp.boolFalse.toUInt16 = 3 from rfl, UInt32.toNat_toUInt16] at this
            exact this
          have hhiN : (rawNodeRec in0 cert tid.toNat).op_ar.toNat / 65536 = 0 := by
            have := congrArg UInt16.toNat hhi
            have hlt32 := (rawNodeRec in0 cert tid.toNat).op_ar.isLt
            simp only [UInt32.toNat_toUInt16, UInt32.toNat_shiftRight,
              show (16 : UInt32).toNat % 32 = 16 from rfl,
              Nat.shiftRight_eq_div_pow, show (0 : UInt16).toNat = 0 from rfl] at this
            change ((rawNodeRec in0 cert tid.toNat).op_ar.toNat / 65536) % 65536 = 0 at this
            omega
          exact hne (BitVec.eq_of_toNat_eq (by
            show (rawNodeRec in0 cert tid.toNat).op_ar.toNat = 3; omega))
      rw [hop, ha0, ha1]

public theorem cpc_is_false_node_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec) :
    ∀ xs m Q X, cpcIsFalseNodeSpec xs m Q X →
      Func.wp Γ cpc_is_false_node_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, tid, ⟨⟩⟩ m Q X
    ⟨p, c, in0, cert, R, hdag, ⟨rom, hsp⟩, hdc, htid, hm, hQ⟩
  have hpHdr := (probHeader_of_splitIn0 hsp).1
  have hcHdr := (certHeader_of_decodeCert hdc).1
  rcases eq_append_of_splitIn0 hsp with ⟨hpWf, _, _⟩
  rcases toBytes_of_decodeCert hdc with ⟨_, hcWf⟩
  have hpNodesSz : p.nodes.size = (probHdrAt in0).toWire.nNodes.toNat := by
    unfold Prob.WellFramed Prob.wellFramedB at hpWf
    simp only [Bool.and_eq_true, beq_iff_eq] at hpWf
    rw [hpWf.1.1.1.1.1.1.1.2, hpHdr]
  have hcNodesSz : c.nodesX.size = (certHdrAt cert).toWire.nNodesX.toNat := by
    unfold Cert.WellFramed Cert.wellFramedB at hcWf
    simp only [Bool.and_eq_true, beq_iff_eq] at hcWf
    rw [hcWf.1.1.1.1.1.1.1.2, hcHdr]
  have htidBnd : tid.toNat < rawNodeBound true in0 cert := by
    unfold rawNodeBound; simp only [↓reduceIte]; omega
  have hmBufs : (cpcBufs true in0Ptr in0 certPtr cert ⋆ R) m := by
    unfold cpcBufs; simpa [sep_assoc] using hm
  rw [isFalseNodeB_eq_raw hsp hdc htid] at hQ
  unfold Func.wp cpc_is_false_node_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec
      dsimp only [vals, Arg.val]
      apply hAddr
      refine ⟨true, in0, cert, R, hdag, htidBnd, hmBufs, ?_⟩
      obtain ⟨Rnode, hmNode⟩ := focus_rawNodeRec hdag htidBnd hmBufs
      clear hm hmBufs
      let nr := rawNodeRec in0 cert tid.toNat
      change (bytes (rawNodeAddr in0Ptr certPtr in0 cert tid.toNat) nr.toBytes ⋆ Rnode) m at hmNode
      try c0_hstraight
      refine wp_load_bytes_off 8 rfl (by decide) hmNode (congrArg (_ + ·) rfl)
        (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide)
        nr.slice_op_ar ?_
      c0_hstraight
      refine wp_jnz_split' (fun hopEq => ?_) (fun hopNe => ?_)
      · refine wp_load_bytes_zero rfl (by decide) hmNode rfl
          (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide)
          nr.slice_a0 ?_
        c0_hstraight
        refine wp_jnz_split' (fun ha0Eq => ?_) (fun ha0Ne => ?_)
        · c0_hstraight
          refine wp_load_bytes_off 4 rfl (by decide) hmNode (congrArg (_ + ·) rfl)
            (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide)
            nr.slice_a1 ?_
          c0_hfast_nobound
          · have htrue : (nr.op_ar == 0x00000003#32 && nr.a0 == 0#32 && nr.a1 == 0#32) = true := by
              dsimp only [Arg.val] at hopEq ha0Eq
              simp only [Bool.and_eq_true, beq_iff_eq]
              exact ⟨⟨of_decide_eq_true hopEq, of_decide_eq_true ha0Eq⟩, by bv_omega⟩
            simpa [nr, htrue] using hQ
          · have hfalse : (nr.op_ar == 0x00000003#32 && nr.a0 == 0#32 && nr.a1 == 0#32) = false :=
            by
              simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
              exact Or.inr (by bv_omega)
            simpa [nr, hfalse] using hQ
        · c0_hfast_nobound
          have hfalse : (nr.op_ar == 0x00000003#32 && nr.a0 == 0#32 && nr.a1 == 0#32) = false := by
            dsimp only [Arg.val] at ha0Ne
            simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
            exact Or.inl (Or.inr (of_decide_eq_false ha0Ne))
          simpa [nr, hfalse] using hQ
      · c0_hfast_nobound
        have hfalse : (nr.op_ar == 0x00000003#32 && nr.a0 == 0#32 && nr.a1 == 0#32) = false := by
          dsimp only [Arg.val] at hopNe
          simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
          exact Or.inl (Or.inl (of_decide_eq_false hopNe))
        simpa [nr, hfalse] using hQ

public theorem cpc_dispatch_rule_fail_wp (Γ : Env) :
    ∀ xs m Q X, cpcDispatchRuleSpec rawNoExtraRule xs m Q X →
      Func.wp Γ DispatchFail.cpc_dispatch_rule_body xs m Q X := by
  rintro ⟨workPtr, stepBase, pos, stepIdx, modeFlags, ⟨⟩⟩ m Q X
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm, hQ⟩
  unfold Func.wp DispatchFail.cpc_dispatch_rule_body
  c0_hfast_nogrp_nobound
  exact hQ 0#64 m (Or.inl rfl) (fun _ => hm) (fun h => absurd h (by decide))

/-! ## 4. Parametric `cpc_replay_one_step` & `cpc_replay_loop` WP Proofs -/

private theorem replayWorkInv_step {R : RawStepRulePred} {p : Prob} {c : Cert}
    {allNodes : Array ValidNodeInfo} {stepIdx : Nat} {ws ws' : CpcWork} {s : StepRec}
    (hrep : ReplayWorkInv R p c allNodes ws stepIdx) (hsAt : c.steps[stepIdx]? = some s)
    (hstep : RawStepOk R p c allNodes stepIdx
      (decodeRawFacts ws.fact stepIdx)
      (decodeRawScopes ws.scope ws.state.cur_depth.toNat)
      s
      (decodeRawFacts ws'.fact (stepIdx + 1))
      (decodeRawScopes ws'.scope ws'.state.cur_depth.toNat)) :
    ReplayWorkInv R p c allNodes ws' (stepIdx + 1) := by
  unfold ReplayWorkInv at hrep ⊢
  have hlt : stepIdx < c.steps.toList.length := by
    cases h : c.steps[stepIdx]? with
    | none => rw [h] at hsAt; cases hsAt
    | some _ =>
      have h1 : stepIdx < c.steps.size :=
        Nat.lt_of_not_le fun hge => by rw [Array.getElem?_eq_none hge] at h; cases h
      simpa using h1
  have hget : c.steps.toList[stepIdx]'hlt = s := by
    have h1 : c.steps.toList[stepIdx]? = some s := by simpa [Array.getElem?_toList] using hsAt
    rw [List.getElem?_eq_getElem hlt] at h1
    exact Option.some.inj h1
  rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, hget]
  exact rawStepsOk_append_one hrep hstep

private theorem ctrl_opc_mem {s : StepRec} {sh : CpcStepHdr} {opc : StepOp}
    (hopcU16 : s.header.opc = UInt16.ofNat (sh.opc_flags &&& 0xFFFF#32).toNat)
    (h1 : 1 ≤ (sh.opc_flags &&& 0xFFFF#32).toNat) (h4 : (sh.opc_flags &&& 0xFFFF#32).toNat ≤ 4)
    (hopc : StepOp.ofUInt16? s.header.opc = some opc) :
    opc = .assume ∨ opc = .lemma ∨ opc = .push ∨ opc = .pop := by
  have hcases : (sh.opc_flags &&& 0xFFFF#32).toNat = 1 ∨
      (sh.opc_flags &&& 0xFFFF#32).toNat = 2 ∨
      (sh.opc_flags &&& 0xFFFF#32).toNat = 3 ∨
      (sh.opc_flags &&& 0xFFFF#32).toNat = 4 := by omega
  rcases hcases with he | he | he | he <;>
    (rw [he] at hopcU16; rw [hopcU16] at hopc;
     have hval : opc = _ := Option.some.inj hopc.symm; simp [hval])

/-- Parametric single-step replay WP proof (`<= std3`): works for ANY `R : RawStepRulePred`
whose C0 implementation `cpc_dispatch_rule` satisfies `cpcDispatchRuleSpec R`. -/
public theorem cpc_replay_one_step_wp (Γ : Env) (R : RawStepRulePred)
    (hOneStep : Γ.Has "cpc_validate_one_step" cpcValidateOneStepSpec)
    (hDispatch : Γ.Has "cpc_dispatch_rule" (cpcDispatchRuleSpec R)) :
    ∀ xs m Q X, cpcReplayOneStepSpec R xs m Q X →
      Func.wp Γ cpc_replay_one_step_body xs m Q X := by
  rintro ⟨workPtr, stepBase, pos, stepIdx, modeFlags, ⟨⟩⟩ m Q X
    ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, ws, F,
     hdag, hv, hsp, hdc, hvt, hworkFit, hwlLe, hstepBase, hstepLt, hinv, hrep, hm, hQ⟩
  have hcHdr := (certHeader_of_decodeCert hdc).1
  rcases toBytes_of_decodeCert hdc with ⟨_, hcWf⟩
  have hcStepsSz : c.steps.size = c.header.nSteps.toNat := by
    unfold Cert.WellFramed Cert.wellFramedB at hcWf
    simp only [Bool.and_eq_true, beq_iff_eq] at hcWf; omega
  have hstepLtA : stepIdx.toNat < c.steps.size := by omega
  let s := c.steps[stepIdx.toNat]'hstepLtA
  have hsAt : c.steps[stepIdx.toNat]? = some s := Array.getElem?_eq_getElem hstepLtA
  have hdrop : c.steps.toList.drop stepIdx.toNat =
      s :: c.steps.toList.drop (stepIdx.toNat + 1) := by
    have hltL : stepIdx.toNat < c.steps.toList.length := by simpa using hstepLtA
    simpa [s, Array.getElem_toList] using List.drop_eq_getElem_cons hltL
  have hposEnc := hinv.2.2.2.2.2.2.2.2.2.1
  rw [hdrop] at hposEnc
  rcases cert_step_at_pos_of_decodeCert hdc hdrop hposEnc with
    ⟨_, _, _, _, _, hstepBnd, _, hhdrMatch, _, _, _⟩
  rcases hdag with ⟨hpf, hin0Fit, hcertB⟩
  simp only [↓reduceIte] at hcertB
  rcases hcertB with ⟨hcf, hcertFit, _, _, _⟩
  let stepOff := c.header.layout.stepOff
  let sh := stepHdrAt cert (stepOff + 4 * pos.toNat)
  have hopcU16 := (stepHdr_fields_of_toWire (sh := sh) hhdrMatch).1
  have hshAddr : stepBase + (pos <<< (OfNat.ofNat 2 : Nat)) =
      certPtr + BitVec.ofNat 64 (stepOff + 4 * pos.toNat) := by
    rw [hstepBase, show pos <<< (OfNat.ofNat 2 : Nat) = pos <<< 2#64 from rfl,
      bv64_shl2_eq (by omega), ptr_add_ofNat_assoc]
  have hmCertOnly : (bytes certPtr cert ⋆
      (bytes in0Ptr in0 ⋆
        CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
          (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F))
      m := sep_cast hm (by ac_rfl)
  have hmSh :=
    bytes_focus_stepHdr (off := stepOff + 4 * pos.toNat) (by omega) (by omega) hmCertOnly
  have hdagTrue : RawDagFramed true in0Ptr in0 certPtr cert := by
    refine ⟨hpf, hin0Fit, ?_⟩
    simp only [↓reduceIte]
    exact ⟨hcf, hcertFit, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1⟩
  unfold Func.wp cpc_replay_one_step_body
  try c0_hstraight
  refine wp_load_bytes_zero rfl (by decide) hmSh hshAddr
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_opc_flags ?_
  c0_hstraight
  refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = m) (fun _ _ m' hmEq => ?_)
    (fun J hJ => ?_)
  · subst hmEq
    dsimp only [Blocks.get]
    try c0_hstraight
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hDispatch
    refine ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
      allSorts, allSyms, allNodes, ws, s, F, hdagTrue, hv, hsp, hdc, hvt, hworkFit, hwlLe,
      hstepBase, hstepLt, hsAt, hinv, hm, fun r m1 hr01 hr0 hr1 => ?_⟩
    c0_hstraight
    refine wp_jnz_split'
      (fun hzB => by
        have hz : r = 0#64 := of_decide_eq_true (by dsimp [Arg.val] at hzB; exact hzB)
        c0_hfast_nogrp_nobound
        exact hQ 0#64 m1 (fun _ => hr0 hz) (fun h => absurd rfl h))
      (fun hnzB => ?_)
    have h1 : r = 1#64 := by
      rcases hr01 with rfl | rfl
      · dsimp [Arg.val] at hnzB; simp at hnzB
      · rfl
    rcases hr1 h1 with ⟨hm1, hRjust⟩
    try c0_hstraight
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hOneStep
    refine ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
      allSorts, allSyms, allNodes, ws, F, hdagTrue, hv, hsp, hdc, hvt, hworkFit, hwlLe,
      hstepBase, hstepLt, hinv, hm1, fun nextPos m' hzero hnz => ?_⟩
    c0_hfast_nogrp_nobound
    apply hQ nextPos m' (fun hz => by rw [hzero hz]; exact hm1)
    intro hne0
    rcases hnz hne0 with ⟨ws', hinv', ⟨s', hsAt', hstepFn⟩, hm'⟩
    rw [hsAt, Option.some.injEq] at hsAt'; subst hsAt'
    exact ⟨ws', hinv', replayWorkInv_step hrep hsAt (hstepFn R hRjust), hm'⟩
  · refine wp_jnz_split' (fun hge1B => ?_) (fun _ => ?_)
    · refine wp_jnz_split' (fun hle4B => ?_) (fun _ => ?_)
      · have hge1 : 1 ≤ (sh.opc_flags &&& 0xFFFF#32).toNat := by
          dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hge1B
          simpa [BitVec.ule] using hge1B
        have hle4 : (sh.opc_flags &&& 0xFFFF#32).toNat ≤ 4 := by
          dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hle4B
          simpa [BitVec.ule] using hle4B
        try c0_hstraight
        apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hOneStep
        refine ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
          allSorts, allSyms, allNodes, ws, F, hdagTrue, hv, hsp, hdc, hvt, hworkFit, hwlLe,
          hstepBase, hstepLt, hinv, hm, fun nextPos m' hzero hnz => ?_⟩
        c0_hfast_nogrp_nobound
        apply hQ nextPos m' (fun hz => by rw [hzero hz]; exact hm)
        intro hne0
        rcases hnz hne0 with ⟨ws', hinv', ⟨s', hsAt', hstepFn⟩, hm'⟩
        rw [hsAt, Option.some.injEq] at hsAt'; subst hsAt'
        refine ⟨ws', hinv', replayWorkInv_step hrep hsAt (hstepFn R ?_), hm'⟩
        intro opc premTerms hopc hna hnl hnp hnq _
        rcases ctrl_opc_mem hopcU16 hge1 hle4 hopc with rfl | rfl | rfl | rfl
        · exact absurd rfl hna
        · exact absurd rfl hnl
        · exact absurd rfl hnp
        · exact absurd rfl hnq
      · c0_hfast_nogrp_nobound
        exact hJ () m rfl
    · c0_hfast_nogrp_nobound
      exact hJ () m rfl
private theorem ld_ch_8 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} (ch : CpcCertHdr) {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs} (hm : (bytes base ch.toBytes ⋆ R) m)
    (hk : wp Γ Q X (k ch.n_sorts_x) m) (ha : a.val = base + 8#64 := by rfl) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_hdr64_u32 8 hm ha ch.toBytes_length (by decide) ch.slice_n_sorts_x hk
private theorem ld_ch_12 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} (ch : CpcCertHdr) {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs} (hm : (bytes base ch.toBytes ⋆ R) m)
    (hk : wp Γ Q X (k ch.n_syms_x) m) (ha : a.val = base + 12#64 := by rfl) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_hdr64_u32 12 hm ha ch.toBytes_length (by decide) ch.slice_n_syms_x hk
private theorem ld_ch_16 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} (ch : CpcCertHdr) {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs} (hm : (bytes base ch.toBytes ⋆ R) m)
    (hk : wp Γ Q X (k ch.n_nodes_x) m) (ha : a.val = base + 16#64 := by rfl) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_hdr64_u32 16 hm ha ch.toBytes_length (by decide) ch.slice_n_nodes_x hk
private theorem ld_ch_20 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} (ch : CpcCertHdr) {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs} (hm : (bytes base ch.toBytes ⋆ R) m)
    (hk : wp Γ Q X (k ch.n_pool_x) m) (ha : a.val = base + 20#64 := by rfl) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_hdr64_u32 20 hm ha ch.toBytes_length (by decide) ch.slice_n_pool_x hk
private theorem ld_ch_24 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} (ch : CpcCertHdr) {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs} (hm : (bytes base ch.toBytes ⋆ R) m)
    (hk : wp Γ Q X (k ch.n_lit_x) m) (ha : a.val = base + 24#64 := by rfl) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_hdr64_u32 24 hm ha ch.toBytes_length (by decide) ch.slice_n_lit_x hk

private theorem unpack_workReady_replay
    {in0Ptr in0Len certPtr certLen workPtr workLen : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {c : Cert} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      CpcWorkReady in0Ptr in0Len certPtr certLen workPtr workLen p c ⋆ F) m) :
    let wl := computeWorkLayout p.header.nNodes.toNat c.header
    workPtr.toNat + workLen.toNat < 2 ^ 64 ∧
    wl.totalBytes ≤ workLen.toNat ∧
    ∃ ws0 : CpcWork,
      ws0.state = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c 0#32 ∧
      ws0.fact.length = cpcFactCap wl ∧
      ws0.fact.take c.header.nSteps.toNat = List.replicate c.header.nSteps.toNat 0xFFFFFFFF#32 ∧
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
  unfold CpcWorkReady at hW
  rcases hW with ⟨hfit, hle, ws0, hst, hfL, hfT, hscL, hmL, hmT, hAt⟩
  exact ⟨hfit, hle, ws0, hst, hfL, hfT, hscL, hmL, hmT,
    sep_cast (sep_iff.mpr ⟨mW, mRest, hun, hdisj, hAt, hRest⟩) (by ac_rfl)⟩

private theorem tables_of_validateTables? {p : Prob} {c : Cert}
    {allSorts allSyms allNodes} (_hpWf : p.WellFramed) (hcWf : c.WellFramed)
    (hvt : ({ prob := p, cert := c } : DagView).validateTables? =
      some (allSorts, allSyms, allNodes)) :
    ∃ pSorts pSyms pNodes,
      validateProbTables? p = some (pSorts, pSyms, pNodes) ∧
      resolveSortTable? c.sortsX.toList pSorts = some allSorts ∧
      resolveSymTable? c.poolX allSorts c.symsX.toList pSyms = some allSyms ∧
      validateNodeTable? c.poolX c.litsX allSorts allSyms c.nodesX.toList pNodes = some allNodes :=
        by
  unfold DagView.validateTables? at hvt
  have hcb : c.wellFramedB = true := hcWf
  simp only [hcb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at hvt
  rcases Option.bind_eq_some_iff.mp hvt with ⟨⟨pSorts, pSyms, pNodes⟩, hvp, h1⟩
  rcases Option.bind_eq_some_iff.mp h1 with ⟨aS, hs, h2⟩
  rcases Option.bind_eq_some_iff.mp h2 with ⟨aSy, hy, h3⟩
  rcases Option.bind_eq_some_iff.mp h3 with ⟨aN, hn, h4⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at h4
  rcases h4 with ⟨rfl, rfl, rfl⟩
  exact ⟨pSorts, pSyms, pNodes, hvp, hs, hy, hn⟩

/-- **Shared Pass-2 `cpc_replay_loop` WP Soundness (`<= std3`)**:
parametric in ANY rule predicate `R : RawStepRulePred` supported by `cpc_replay_one_step`.
Whenever `cpc_replay_loop` returns `1#64`, it establishes `RawProofOk R p c` (and hence
`Cpc.Rules.ProofOk R p c` via `proofOk_of_rawProofOk`). -/
public theorem cpc_replay_loop_wp (Γ : Env) (R : RawStepRulePred)
    (hReplayOne : Γ.Has "cpc_replay_one_step" (cpcReplayOneStepSpec R))
    (hIsFalse : Γ.Has "cpc_is_false_node" cpcIsFalseNodeSpec) :
    ∀ xs m Q X, cpcReplayLoopSpec R xs m Q X →
      Func.wp Γ cpc_replay_loop_body xs m Q X := by
  rintro ⟨workPtr, modeFlags, ⟨⟩⟩ m Q X
    ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, F, hdag, hv, hsp, hdc, hvt, hmReady, hQ⟩
  have hpHdr := (probHeader_of_splitIn0 hsp).1
  have hcHdr := (certHeader_of_decodeCert hdc).1
  rcases eq_append_of_splitIn0 hsp with ⟨hpWf, _, _⟩
  rcases toBytes_of_decodeCert hdc with ⟨_, hcWf⟩
  rcases hdag with ⟨hpf, hin0Fit, hcertB⟩
  simp only [↓reduceIte] at hcertB
  rcases hcertB with ⟨hcf, hcertFit, htotSBnd, htotSyBnd, htotNBnd⟩
  rw [← hpHdr, ← hcHdr] at htotSBnd htotSyBnd htotNBnd
  have htotN32 : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32 := by
    simpa [noneId] using Nat.lt_trans htotNBnd (by decide)
  have hdagTrue : RawDagFramed true in0Ptr in0 certPtr cert := by
    refine ⟨hpf, hin0Fit, ?_⟩; simp only [↓reduceIte, ← hpHdr, ← hcHdr]
    exact ⟨hcf, hcertFit, htotSBnd, htotSyBnd, htotNBnd⟩
  have hnStepsMax : c.header.nSteps.toNat < noneId.toNat := by
    rw [hcHdr]; exact hcf.2.2.2.1
  have hnSteps32 : c.header.nSteps.toNat < 2 ^ 32 := Nat.lt_trans hnStepsMax (by decide)
  have hpNodesSz : p.nodes.size = p.header.nNodes.toNat := by
    unfold Prob.WellFramed Prob.wellFramedB at hpWf
    simp only [Bool.and_eq_true, beq_iff_eq] at hpWf; omega
  have hcSizes : c.nodesX.size = c.header.nNodesX.toNat ∧
      c.steps.size = c.header.nSteps.toNat ∧
      (encodeSteps c.steps.toList).length = c.header.stepWords.toNat := by
    unfold Cert.WellFramed Cert.wellFramedB at hcWf
    simp only [Bool.and_eq_true, beq_iff_eq] at hcWf
    exact ⟨by omega, by omega, by omega⟩
  have hwalk0 : RawStepsWalk cert c.header.layout.stepOff 0
      c.header.nSteps.toNat c.header.stepWords.toNat := by
    have hw := hcf.2.2.2.2.2.2.2.2; rwa [← hcHdr] at hw
  rcases unpack_workReady_replay hmReady with
    ⟨hworkFit, hwlLe, ws0, hst0, hfact0Len, _, hscope0Len, hmark0Len, hmark0Take, hm0⟩
  have hwp := workLayout_props p.header.nNodes.toNat c.header htotN32
  dsimp only at hwp
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  have collapseToReg : ∀ {ws : CpcWork} {mL : Mem 64},
      ws.fact.length = cpcFactCap wl →
      ws.scope.length = 2 * c.header.maxDepth.toNat →
      ws.mark.length = cpcMarkCap wl →
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) mL →
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ region workPtr workLen.toNat ⋆ F) mL :=
    fun {ws mL} hfL hscL hmL' hmL => by
      have hmFront : (CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆
          (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) mL := sep_cast hmL (by ac_rfl)
      exact sep_cast (cpcWork_collapse_region htotN32 hworkFit hwlLe hfL hscL hmL' hmFront)
        (by ac_rfl)
  have hinv0 : RawStepLoopInv in0Ptr in0Len certPtr certLen workPtr workLen cert
      p c allNodes 0 0 ws0 := by
    have hcd0 : ws0.state.cur_depth = 0#32 := by rw [hst0]; rfl
    refine ⟨Nat.zero_le _, by rw [hcd0]; exact Nat.zero_le _, by rw [hcd0]; exact hst0,
      hfact0Len, hscope0Len, hmark0Len, hmark0Take,
      fun _ hj => absurd hj (Nat.not_lt_zero _),
      fun _ hsc => by rw [hcd0] at hsc; simp [decodeRawScopes] at hsc,
      by simp [hcSizes.2.2], hwalk0, ?_⟩
    rw [hcd0, show (0#32 : BitVec 32).toNat = 0 from rfl, decodeRawFacts_zero]
    simp [decodeRawScopes]
  have hrep0 : ReplayWorkInv R p c allNodes ws0 0 := by
    unfold ReplayWorkInv
    have hcd0 : ws0.state.cur_depth = 0#32 := by rw [hst0]; rfl
    rw [hcd0, show (0#32 : BitVec 32).toNat = 0 from rfl, decodeRawFacts_zero]
    simp [decodeRawScopes, RawStepsOk]
  have hmWs0 := hm0
  focus_slice .state at hmWs0
  dsimp only [Ws.Store.get] at hmWs0
  have hmSt0 : (bytes workPtr ws0.state.toBytes ⋆
      (Ws.Rest (cpcWorkSchema workPtr wl (workLen.toNat - wl.scratchOff)).toSetLens.toStateLens
        ws0 [.state] ⋆ bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) m :=
    sep_cast hmWs0 (by ac_rfl)
  let ch := certHdrAt cert
  have hmCh : (bytes certPtr ch.toBytes ⋆
      (bytes (certPtr + 64#64) (cert.drop 64) ⋆
       (bytes in0Ptr in0 ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws0 ⋆ F))) m :=
    bytes_focus_certHdr hcf.1 (by omega) (sep_cast hm0 (by ac_rfl))
  have hst0NSteps : ws0.state.n_steps = c.header.nSteps.toBitVec := by rw [hst0]; rfl
  have hst0Cd : ws0.state.cur_depth = 0#32 := by rw [hst0]; rfl
  have hst0Cert : ws0.state.cert_ptr = certPtr := by rw [hst0]; rfl
  unfold Func.wp cpc_replay_loop_body
  try c0_hstraight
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
      of_decide_eq_false (by dsimp [Arg.val] at hnsNzB; exact hnsNzB)
    have hneN : c.header.nSteps.toNat ≠ 0 := fun hz =>
      hne (BitVec.eq_of_toNat_eq (by rw [UInt32.toNat_toBitVec]; exact hz))
    omega
  try c0_hstraight
  refine wp_load_state_u32 120 hmSt0 (congrArg (_ + ·) rfl) (by decide)
    ws0.state.slice_cur_depth ?_; c0_hstraight; rw [hst0Cd]
  refine wp_jnz_split'
    (fun _ => by
      c0_hfast_nogrp_nobound
      exact hQ 0#64 m (Or.inl rfl) (collapseToReg hfact0Len hscope0Len hmark0Len hm0)
        (fun h => absurd h (by decide)))
    (fun _ => ?_)
  try c0_hstraight
  refine wp_load_state_u64 16 hmSt0 (congrArg (_ + ·) rfl) (by decide)
    ws0.state.slice_cert_ptr ?_; try c0_hstraight; rw [hst0Cert]
  iterate 4 (
    (try c0_hstraight)
    first | refine ld_ch_8 ch hmCh ?_ | refine ld_ch_12 ch hmCh ?_ |
      refine ld_ch_16 ch hmCh ?_ | refine ld_ch_20 ch hmCh ?_ | refine ld_ch_24 ch hmCh ?_)
  try c0_hstraight
  refine wp_load_state_u64 16 hmSt0 (congrArg (_ + ·) rfl) (by decide)
    ws0.state.slice_cert_ptr ?_; try c0_hstraight; rw [hst0Cert]
  first | refine ld_ch_8 ch hmCh ?_ | refine ld_ch_12 ch hmCh ?_ |
    refine ld_ch_16 ch hmCh ?_ | refine ld_ch_20 ch hmCh ?_ | refine ld_ch_24 ch hmCh ?_
  c0_hstraight
  dsimp only [Val, i64, i32]
  simp only [show (OfNat.ofNat 7 : BitVec 64) = 7#64 from rfl,
    show (OfNat.ofNat 64 : BitVec 64) = 64#64 from rfl]
  rw [cert_stepBase_off_bv hcf hcHdr certPtr]
  clear hmWs0 hmSt0 hmCh
  -- Main replay loop `while (step_idx < st->n_steps)`
  refine wp_loop_inv (ts := [i64, i32])
    (fun (pos, stepIdx, ()) mL =>
      ∃ ws : CpcWork,
        RawStepLoopInv in0Ptr in0Len certPtr certLen workPtr workLen cert
          p c allNodes stepIdx.toNat pos.toNat ws ∧
        ReplayWorkInv R p c allNodes ws stepIdx.toNat ∧
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) mL)
    (fun (_, stepIdx, ()) _ => c.header.nSteps.toNat - stepIdx.toNat)
    (fun J hJ => ?_) (fun J (pos, stepIdx, ()) mL hinvEx ih => ?_)
  · c0_hfast_nogrp_nobound
    exact hJ (0#64, 0#32, ()) m ⟨ws0, hinv0, hrep0, hm0⟩
  · rcases hinvEx with ⟨ws, hinv, hrep, hmL⟩
    have hinvCopy := hinv
    rcases hinv with ⟨hstepLe, _, hstEq, hfactLen, hscopeLen, hmarkLen, _, _, _, _, _, _⟩
    have hmWsL := hmL
    focus_slice .state at hmWsL
    dsimp only [Ws.Store.get] at hmWsL
    have hmStL : (bytes workPtr ws.state.toBytes ⋆
        (Ws.Rest (cpcWorkSchema workPtr wl (workLen.toNat - wl.scratchOff)).toSetLens.toStateLens
           ws [.state] ⋆ bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) mL :=
      sep_cast hmWsL (by ac_rfl)
    have hstNSteps : ws.state.n_steps = c.header.nSteps.toBitVec := by rw [hstEq]; rfl
    try c0_hstraight
    refine wp_load_state_u32 112 hmStL (congrArg (_ + ·) rfl) (by decide)
      ws.state.slice_n_steps ?_
    c0_hstraight; rw [hstNSteps]
    refine wp_jnz_split' (fun hltB => ?_) (fun hnotLtB => ?_)
    · have hstepLt : stepIdx.toNat < c.header.nSteps.toNat := by
        dsimp only [Arg.val] at hltB; simpa [BitVec.ult] using hltB
      clear hltB; try c0_hstraight
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hReplayOne
      refine ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
        allSorts, allSyms, allNodes, ws, F, hdagTrue, hv, hsp, hdc, hvt, hworkFit, hwlLe,
        rfl, hstepLt, hinvCopy, hrep, hmL, fun nextPos m' hzero hnz => ?_⟩
      c0_hstraight
      refine wp_jnz_split' (fun hzB => ?_) (fun hnzB => ?_)
      · have hz : nextPos = 0#64 := of_decide_eq_true (by dsimp [Arg.val] at hzB; exact hzB)
        c0_hfast_nogrp_nobound
        exact hQ 0#64 m' (Or.inl rfl) (collapseToReg hfactLen hscopeLen hmarkLen (hzero hz))
          (fun h => absurd h (by decide))
      · have hnz' : nextPos ≠ 0#64 := of_decide_eq_false (by dsimp [Arg.val] at hnzB; exact hnzB)
        rcases hnz hnz' with ⟨ws', hinv', hrep', hm'⟩
        c0_hfast_nogrp_nobound
        have hsucc : (stepIdx + 1#32).toNat = stepIdx.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        exact ih (nextPos, stepIdx + 1#32, ()) m' (by dsimp only; rw [hsucc]; omega)
          ⟨ws', by rwa [hsucc], by rwa [hsucc], hm'⟩
    · -- Loop exit: `step_idx == n_steps`
      have hstepGe : c.header.nSteps.toNat ≤ stepIdx.toNat := by
        dsimp only [Arg.val] at hnotLtB; simpa [BitVec.ult] using hnotLtB
      have hstepEq : stepIdx.toNat = c.header.nSteps.toNat := by omega
      clear hnotLtB; try c0_hstraight
      refine wp_load_state_u32 120 hmStL (congrArg (_ + ·) rfl) (by decide)
        ws.state.slice_cur_depth ?_; c0_hstraight
      refine wp_jnz_split'
        (fun _ => by
          c0_hfast_nogrp_nobound
          exact hQ 0#64 mL (Or.inl rfl) (collapseToReg hfactLen hscopeLen hmarkLen hmL)
            (fun h => absurd h (by decide)))
        (fun hcd0B => ?_)
      have hcd0 : ws.state.cur_depth = 0#32 :=
        bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hcd0B; exact hcd0B)
      try c0_hstraight
      refine wp_load_state_u64 48 hmStL (congrArg (_ + ·) rfl) (by decide)
        ws.state.slice_fact_off ?_; try c0_hstraight
      refine wp_load_state_u32 112 hmStL (congrArg (_ + ·) rfl) (by decide)
        ws.state.slice_n_steps ?_; try c0_hstraight
      have hstFactOff : ws.state.fact_off = BitVec.ofNat 64 wl.factOff := by rw [hstEq]; rfl
      rw [hstFactOff, hstNSteps]
      have hmFactL := hmL
      focus_slice .fact at hmFactL
      dsimp only [Ws.Store.get] at hmFactL
      have hmFactFront : (array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
          (Ws.Rest (cpcWorkSchema workPtr wl (workLen.toNat - wl.scratchOff)).toSetLens.toStateLens
             ws [.fact] ⋆ (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F))) mL :=
        sep_cast hmFactL (by ac_rfl)
      have hlastIdxLt : c.header.nSteps.toNat - 1 < ws.fact.length := by
        rw [hfactLen]; have := hwp.2.2.2.2.1; omega
      have hsub1 : (c.header.nSteps.toBitVec - 1#32).toNat = c.header.nSteps.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [UInt32.toNat_toBitVec]; exact
          hnStepsPos)),
          UInt32.toNat_toBitVec]; rfl
      have hloadAddr : (workPtr + BitVec.ofNat 64 wl.factOff) +
          BitVec.setWidth 64 (c.header.nSteps.toBitVec - 1) * 4 =
          (workPtr + BitVec.ofNat 64 wl.factOff) +
            BitVec.ofNat 64 (i32.bytes * (c.header.nSteps.toNat - 1)) := by
        change (workPtr + BitVec.ofNat 64 wl.factOff) +
          BitVec.setWidth 64 (c.header.nSteps.toBitVec - 1#32) * 4#64 = _
        rw [← hsub1]
        exact u32_idx_addr (workPtr + BitVec.ofNat 64 wl.factOff) (c.header.nSteps.toBitVec - 1#32)
      refine FC.C0Stepper.wp_load_of Γ Q X i32 _ _ mL (ws.fact[c.header.nSteps.toNat -
        1]'hlastIdxLt)
        (by dsimp only [Arg.val]; rw [hloadAddr]; exact loadVal_array (t :=
          i32) (by decide) hlastIdxLt hmFactFront) ?_
      c0_hstraight
      let lastW := ws.fact[c.header.nSteps.toNat - 1]'hlastIdxLt
      refine wp_jnz_split'
        (fun _ => by
          c0_hfast_nogrp_nobound
          exact hQ 0#64 mL (Or.inl rfl) (collapseToReg hfactLen hscopeLen hmarkLen hmL)
            (fun h => absurd h (by decide)))
        (fun hneNoneB => ?_)
      have hlastNeNone : lastW ≠ 0xFFFFFFFF#32 :=
        of_decide_eq_false (by dsimp [Arg.val] at hneNoneB; exact hneNoneB)
      try c0_hstraight
      refine wp_load_state_u32 108 hmStL (congrArg (_ + ·) rfl) (by decide)
        ws.state.slice_total_nodes ?_; c0_hstraight
      refine wp_jnz_split'
        (fun _ => by
          c0_hfast_nogrp_nobound
          exact hQ 0#64 mL (Or.inl rfl) (collapseToReg hfactLen hscopeLen hmarkLen hmL)
            (fun h => absurd h (by decide)))
        (fun hltTotB => ?_)
      have hstTotN : ws.state.total_nodes.toNat =
          p.header.nNodes.toNat + c.header.nNodesX.toNat := by
        rw [hstEq]; dsimp only [mkExpectedCpcState]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htotN32]
      have hlastLtNodes : lastW.toNat < p.nodes.size + c.nodesX.size := by
        have hlt : lastW.toNat < ws.state.total_nodes.toNat := by
          dsimp [Arg.val] at hltTotB; simpa [BitVec.ule] using hltTotB
        omega
      try c0_hstraight
      refine wp_load_state_0 hmStL rfl ?_; try c0_hstraight
      refine wp_load_state_u64 16 hmStL (congrArg (_ + ·) rfl) (by decide)
        ws.state.slice_cert_ptr ?_; try c0_hstraight
      have hstIn0 : ws.state.in0_ptr = in0Ptr := by rw [hstEq]; rfl
      have hstCert : ws.state.cert_ptr = certPtr := by rw [hstEq]; rfl
      rw [hstIn0, hstCert]
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hIsFalse
      refine ⟨p, c, in0, cert, CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F,
        hdagTrue, ⟨rom, hsp⟩, hdc, hlastLtNodes, sep_cast hmL (by ac_rfl), ?_⟩
      c0_hfast_nogrp_nobound
      have hmRegL := collapseToReg hfactLen hscopeLen hmarkLen hmL
      cases hfls : (DagView.mk p c).isFalseNodeB (UInt32.ofBitVec lastW) with
      | false =>
        exact hQ 0#64 mL (Or.inl rfl) hmRegL (fun h => absurd h (by decide))
      | true =>
        refine hQ 1#64 mL (Or.inr rfl) hmRegL (fun _ => ?_)
        have htakeAll : c.steps.toList.take stepIdx.toNat = c.steps.toList :=
          List.take_of_length_le (by simp [hcSizes.2.1, hstepEq])
        unfold ReplayWorkInv at hrep
        rw [htakeAll, hstepEq, hcd0, show (0#32 : BitVec 32).toNat = 0 from rfl] at hrep
        simp only [decodeRawScopes] at hrep
        have hlastFact : (decodeRawFacts ws.fact c.header.nSteps.toNat)[c.header.nSteps.toNat - 1]?
          =
            some (some (UInt32.ofBitVec lastW)) := by
          rw [decodeRawFacts_getElem? ws.fact c.header.nSteps.toNat (c.header.nSteps.toNat - 1)
            (by omega)]
          have hgd : ws.fact.getD (c.header.nSteps.toNat - 1) 0xFFFFFFFF#32 = lastW := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlastIdxLt, Option.getD_some]
          rw [hgd]
          simp only [hlastNeNone, ↓reduceIte]
        exact ⟨allSorts, allSyms, allNodes, c.header.nSteps.toNat,
          decodeRawFacts ws.fact c.header.nSteps.toNat, UInt32.ofBitVec lastW,
          hpWf, hcWf, tables_of_validateTables? hpWf hcWf hvt, hrep, hnStepsPos, hlastFact, hfls⟩

/-! ## 5. End-to-End `cpc_check_control_bytes` WP & Closed `cpcReplayControlModule_ok` -/

public theorem cpc_check_control_bytes_wp (Γ : Env)
    (hValDag : Γ.Has "cpc_validate_dag" cpcValidateDagSpec)
    (hReplay : Γ.Has "cpc_replay_loop" (cpcReplayLoopSpec rawNoExtraRule)) :
    ∀ xs m Q X, cpcCheckControlBytesSpec xs m Q X →
      Func.wp Γ CtrlEntry.cpc_check_control_bytes_body xs m Q X := by
  rintro ⟨in0Ptr, in0Len, certPtr, certLen, workPtr, workLen, ⟨⟩⟩ m Q X
    ⟨in0, cert, F, hin0Len, hcertLen, hm, hQ⟩
  unfold Func.wp CtrlEntry.cpc_check_control_bytes_body
  try c0_hstraight
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hValDag
  refine ⟨in0, cert, F, hin0Len, hcertLen, hm, fun rD m1 hrD01 hrD0 hrD1 => ?_⟩
  c0_hstraight
  refine wp_jnz_split'
    (fun hzB => by
      have hz : rD = 0#64 := of_decide_eq_true (by dsimp [Arg.val] at hzB; exact hzB)
      c0_hfast_nogrp_nobound
      exact hQ 0#64 m1 (Or.inl rfl) (hrD0 hz) (fun h => absurd h (by decide)))
    (fun hnzB => ?_)
  have h1 : rD = 1#64 := by
    rcases hrD01 with rfl | rfl
    · dsimp [Arg.val] at hnzB; simp at hnzB
    · rfl
  rcases hrD1 h1 with ⟨p, rom, c, hsp, hdc, hpwf, hdwf, _, _, ⟨hdagT, hvCert⟩, hmReady⟩
  have hvtEx : ∃ aS aSy aN,
      ({ prob := p, cert := c } : DagView).validateTables? = some (aS, aSy, aN) := by
    rcases (DagView.wf_iff_validateTables (d := ⟨p, c⟩)).mp hdwf with ⟨aS, aSy, aN, hvt, _⟩
    exact ⟨aS, aSy, aN, hvt⟩
  rcases hvtEx with ⟨aS, aSy, aN, hvt⟩
  try c0_hstraight
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hReplay
  refine ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
    aS, aSy, aN, F, hdagT, hvCert, hsp, hdc, hvt, hmReady, fun rR m2 hrR01 hm2 hok => ?_⟩
  c0_hfast_nogrp_nobound
  exact hQ rR m2 hrR01 hm2 (fun h1R => ⟨p, rom, c, hsp, hdc, hpwf, hok h1R⟩)

/-- Semantic UNSAT corollary for `cpc_check_control_bytes`: `RawProofOk rawNoExtraRule p c`
immediately certifies `p.Unsat` (`<= std3`). -/
public theorem cpc_check_control_unsat {p : Prob} {c : Cert}
    (h : RawProofOk rawNoExtraRule p c) : p.Unsat :=
  ProofOk_control_unsat (proofOk_of_rawProofOk h)

/-- Canonical 47-entry specification environment for `cpcReplayControlMod`. -/
@[expose] public def cpcReplayControlEnv : Env :=
  Env.ofTable replayControlSpecs

private theorem allFns_of_forall {P : Fn → Prop} :
    ∀ {fs : List Fn}, (∀ f ∈ fs, P f) → AllFns P fs
  | [], _ => trivial
  | f :: _fs, h =>
    ⟨h f List.mem_cons_self, allFns_of_forall fun g hg => h g (List.mem_cons_of_mem f hg)⟩

private theorem sat_validate_of_replayCtrl {Γ : Env} (h : Γ.Sat replayControlSpecs) :
    Γ.Sat Validate.specs := by
  intro e he
  exact h e (List.mem_append_left _ he)

/-- All 47 functions of `cpcReplayControlMod` satisfy `replayControlSpecs` under any
`Γ.Sat replayControlSpecs`. -/
public theorem cpcReplayControl_tableImpl (Γ : Env) (h : Γ.Sat replayControlSpecs) :
    TableImpl Γ cpcReplayControlMod.fns replayControlSpecs := by
  have hVal := sat_validate_of_replayCtrl h
  have hBase := cpcValidate_tableImpl Γ hVal
  have hSuffix : TableImpl Γ
      (DispatchFail.cpc_replay_dispatch_fail_fns ++ cpc_replay_fns ++
        CtrlEntry.cpc_replay_ctrl_entry_fns)
      replayControlSuffixSpecs :=
    ⟨SpecEntry.Impl.of (cpc_dispatch_rule_fail_wp Γ),
     SpecEntry.Impl.of (cpc_is_false_node_wp Γ (has_cpc_node_addr hVal)),
     SpecEntry.Impl.of (cpc_replay_one_step_wp Γ rawNoExtraRule
       (has_cpc_validate_one_step hVal) (has_cpc_dispatch_rule_ctrl h)),
     SpecEntry.Impl.of (cpc_replay_loop_wp Γ rawNoExtraRule
       (has_cpc_replay_one_step_ctrl h) (has_cpc_is_false_node h)),
     SpecEntry.Impl.of (cpc_check_control_bytes_wp Γ
       (has_cpc_validate_dag hVal) (has_cpc_replay_loop_ctrl h)),
     trivial⟩
  have hFnsEq : cpcReplayControlMod.fns =
      cpcValidateMod.fns ++
        (DispatchFail.cpc_replay_dispatch_fail_fns ++ cpc_replay_fns ++
          CtrlEntry.cpc_replay_ctrl_entry_fns) := by
    simp [cpcReplayControlMod, cpcReplayControlFns, cpcValidateMod, List.append_assoc]
  rw [hFnsEq]
  exact TableImpl.append_sigs hBase specs_sigs hSuffix

/-- **Whole-Module Closed FrameCalc Soundness of `cpcReplayControlMod` (`47` fns, `<= std3`)**. -/
public theorem cpcReplayControlModule_ok :
    ModuleOk cpcReplayControlEnv cpcReplayControlMod :=
  ModuleOk.ofCanonicalSigs cpcReplayControlMod_checkAcyclic
    (allFns_of_forall cpcReplayControlMod_wf) replayControlSpecs_sigs cpcReplayControl_tableImpl

/-- Closed verified `QbeUnit` for the shared control-only `Validate + Replay` spine. -/
@[expose] public def cpcReplayControlUnit : QbeUnit :=
  ⟨cpcReplayControlMod, cpcReplayControlEnv, cpcReplayControlModule_ok⟩

/-- Certified interpreter realization of `cpcReplayControlUnit` (`@[interp_realization]`). -/
@[expose, interp_realization] public def cpcReplayControlInterpReal :
    InterpRealization cpcReplayControlUnit :=
  InterpRealization.ofUnit cpcReplayControlUnit cpcReplayControlMod_externs

#assert_std3 proofOk_of_rawProofOk
#assert_std3 cpc_is_false_node_wp
#assert_std3 cpc_replay_one_step_wp
#assert_std3 cpc_replay_loop_wp
#assert_std3 cpc_check_control_bytes_wp
#assert_std3 cpc_check_control_unsat
#assert_std3 cpcReplayControlModule_ok
#assert_std3 cpcReplayControlUnit

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Replay
