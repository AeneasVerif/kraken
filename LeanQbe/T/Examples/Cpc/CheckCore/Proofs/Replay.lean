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
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas
import LeanQbe.T.Logic.FrameCalcExt.StateLensLemmas
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Native.Std3Guard

/-!
# Shared CPC/Sundance Pass-2 Replay WP Proofs (`Cpc.CheckCore.Proofs.Replay`)

Proves `<= std3` (`set_option framecalc.check true`) FrameCalc WP soundness for the shared Pass-2
replay spine (delivering `CPC PR 1.2` and unifying `Cpc` / `Sundance` replay):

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
open LeanQbe.T.FC.Index64 LeanQbe.T.FC.Ext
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

/-! ## 0. Private Arithmetic, Framing, & Load Helpers -/

private theorem len_le64 {p n : Nat} (h : p + n < 2 ^ 64) : n ≤ 2 ^ 64 :=
  Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left n p) h)

private theorem sub_succ_lt {a b : Nat} (h : a < b) : b - (a + 1) < b - a :=
  Nat.sub_succ' b a ▸ Nat.sub_lt (Nat.sub_pos_of_lt h) Nat.zero_lt_one

private theorem sub_lt_of_not_lt {a b n : Nat} (hge : ¬ n < a) (hlt : n < a + b) : n - a < b :=
  Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hge) (Nat.add_comm a b ▸ hlt)

private theorem sep_mid_front {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C) m) : (B ⋆ (A ⋆ C)) m := by rwa [sep_comm A B, sep_assoc] at h

private theorem sep_front_mid {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ C)) m) : (A ⋆ B ⋆ C) m := by rwa [← sep_assoc, sep_comm B A] at h

private theorem sep_cert_front {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D) m) : (B ⋆ (A ⋆ (C ⋆ D))) m := by
  rw [sep_assoc, sep_comm A B, sep_assoc] at h; exact h

private theorem sep_dag_front {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D) m) : (A ⋆ B ⋆ (C ⋆ D)) m := by
  rw [sep_assoc] at h; exact h

private theorem ld_array_u32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List (BitVec 32)} {R : Mem 64 → Prop} {i : Nat}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hm : (array (t := i32) base xs ⋆ R) m) (hi : i < xs.length)
    (ha : a.val = base + BitVec.ofNat 64 (i32.bytes * i))
    (hk : wp Γ Q X (k (xs[i]'hi)) m) : wp Γ Q X (.load i32 a k) m :=
  FC.C0Stepper.wp_load_of Γ Q X i32 a k m (xs[i]'hi)
    (ha ▸ loadVal_array (t := i32) (by decide) hi hm) hk

private theorem wp_let_tail {α : Type} {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {f : α → Expr Val Cont [i64]} {a : α} (h : ∀ k, a = k → wp Γ Q X (f k) m) :
    wp Γ Q X (f a) m := h a rfl

private theorem focus_work_state {workPtr : BitVec 64} {wl : WorkLayout} {rem : Nat}
    {ws : CpcWork} {A R : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ CpcWork.At workPtr wl rem ws ⋆ R) m) :
    ∃ Rst : Mem 64 → Prop, (bytes workPtr ws.state.toBytes ⋆ Rst) m :=
  ⟨_, Ws.focus1_mem (L := (cpcWorkSchema workPtr wl rem).toSetLens.toStateLens)
    (i := .state) (by dsimp only [cpcWorkSchema, Ws.Schema.toSetLens, SetLens.toStateLens]; decide)
    (sep_mid_front hm)⟩

private theorem focus_work_fact {workPtr : BitVec 64} {wl : WorkLayout} {rem : Nat}
    {ws : CpcWork} {A R : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ CpcWork.At workPtr wl rem ws ⋆ R) m) :
    ∃ Rf : Mem 64 → Prop,
      (array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆ Rf) m :=
  ⟨_, Ws.focus1_mem (L := (cpcWorkSchema workPtr wl rem).toSetLens.toStateLens)
    (i := .fact) (by dsimp only [cpcWorkSchema, Ws.Schema.toSetLens, SetLens.toStateLens]; decide)
    (sep_mid_front hm)⟩

private theorem ld_ch {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} (ch : CpcCertHdr) {R : Mem 64 → Prop} {a : Arg Val i64} (off : Nat)
    {v : BitVec 32} {k : Val i32 → Expr Val Cont rs} (hm : (bytes base ch.toBytes ⋆ R) m)
    (hb : off + 4 ≤ 64) (hs : (ch.toBytes.drop off).take 4 = Int.toBytes 4 v.toInt)
    (ha : a.val = base + BitVec.ofNat 64 off) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_hdr64_u32 off hm ha ch.toBytes_length hb hs hk

private theorem prob_nodes_size {p : Prob} (hpWf : p.WellFramed) :
    p.nodes.size = p.header.nNodes.toNat := by
  dsimp only [Prob.WellFramed, Prob.wellFramedB] at hpWf
  simp only [Bool.and_eq_true, beq_iff_eq] at hpWf
  exact hpWf.1.1.1.1.1.1.1.2

private theorem cert_sizes_of_wf {c : Cert} (hcWf : c.WellFramed) :
    c.nodesX.size = c.header.nNodesX.toNat ∧
    c.steps.size = c.header.nSteps.toNat ∧
    (encodeSteps c.steps.toList).length = c.header.stepWords.toNat := by
  dsimp only [Cert.WellFramed, Cert.wellFramedB] at hcWf
  simp only [Bool.and_eq_true, beq_iff_eq] at hcWf
  exact ⟨hcWf.1.1.1.1.1.1.1.2, hcWf.1.1.1.1.2, hcWf.1.1.1.2⟩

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
    dsimp only [rawResolvePrems?, resolvePrems?]
    by_cases hlt : pf.toNat < stepIdx
    · simp only [hlt, ↓reduceIte]
      cases facts[pf.toNat]? with
      | none => rfl
      | some o =>
        cases o with
        | none => rfl
        | some tid =>
          dsimp only; rw [rawResolvePrems?_eq_resolvePrems? stepIdx facts scopes rest]; rfl
    · simp only [hlt, ↓reduceIte]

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
  | [], _, _, _, _, _, _, h => by rcases h with ⟨rfl, rfl, rfl⟩; exact .nil _
  | _ :: _, _, _, _, _, _, _, h => by
    rcases h with ⟨_, _, hstep, hrest⟩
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
  | _ :: _, _, _, _, _, _, _, _, _, _, hpre, hlast => by
    rcases hpre with ⟨fs1, scs1, hx, hxs⟩
    exact ⟨fs1, scs1, hx, rawStepsOk_append_one hxs hlast⟩

/-! ## 2. Spec Meta-Theorems (`XFree`, Signatures, `Nodup`, `Has`) -/

private theorem sat_has_at_replay {Γ : Env} {tbl : List SpecEntry} (h : Γ.Sat tbl) (i : Nat)
    {e : SpecEntry} (hget : tbl[i]? = some e) (hxf : e.spec.XFree) :
    Γ.Has e.name e.spec :=
  h.has (cpc_list_mem_of_getElem? hget) hxf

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

private theorem u32_beq0_eq_bv32 (x : BitVec 32) : (UInt32.ofBitVec x == 0) = (x == 0#32) := by
  by_cases h : x = 0#32
  · subst h; rfl
  · rw [beq_eq_false_iff_ne.mpr h]
    exact beq_false_of_ne (fun he => h (congrArg UInt32.toBitVec he))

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
    exfalso; unfold DagView.nodeRec? at hnr
    by_cases hlt : tid.toNat < p.nodes.size
    · simp [hlt] at hnr
    · have hlt2 := sub_lt_of_not_lt hlt htid; simp [hlt, hlt2] at hnr
  | some r =>
    rw [hnr] at hrec
    let raw := rawNodeRec in0 cert tid.toNat
    have htidToNat : (UInt32.ofBitVec tid).toNat = tid.toNat := rfl
    rw [htidToNat, hnr]
    change (r.op == NodeOp.boolFalse.toUInt16 && r.ar == .inline0 && r.a0 == 0 && r.a1 == 0) = _
    unfold CpcNodeRec.toWire? NodeRec.ofRaw? at hrec; dsimp only at hrec
    cases har : ArityCode.ofUInt16? ((UInt32.ofBitVec raw.op_ar) >>> 16).toUInt16 with
    | none => rw [har] at hrec; cases hrec
    | some ar =>
      rw [har] at hrec; cases hrec
      have hop : ((UInt32.ofBitVec raw.op_ar).toUInt16 == NodeOp.boolFalse.toUInt16 &&
            ar == .inline0) = (raw.op_ar == 0x00000003#32) := by
        cases h : raw.op_ar == 0x00000003#32 with
        | true =>
          have heq : raw.op_ar = 0x00000003#32 := of_decide_eq_true h
          rw [heq] at har ⊢
          have har0 : ar = .inline0 := Option.some.inj har.symm
          rw [har0]; rfl
        | false =>
          have hne : raw.op_ar ≠ 0x00000003#32 := of_decide_eq_false h
          apply Bool.eq_false_iff.mpr; intro ht
          simp only [Bool.and_eq_true, beq_iff_eq] at ht
          rcases ht with ⟨hlo, har0B⟩
          have har0 : ar = .inline0 := by cases ar <;> first | rfl | cases har0B
          subst har0
          have hhi : (((UInt32.ofBitVec raw.op_ar) >>> 16).toUInt16) = 0 :=
            (toUInt16_of_arityCodeOfUInt16? har).symm
          have hloN : raw.op_ar.toNat % 65536 = 3 := by
            have := congrArg UInt16.toNat hlo
            rw [show NodeOp.boolFalse.toUInt16 = 3 from rfl, UInt32.toNat_toUInt16] at this
            exact this
          have hhiN : raw.op_ar.toNat / 65536 = 0 := by
            have hdivLt : raw.op_ar.toNat / 65536 < 65536 :=
              Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le raw.op_ar.isLt (by decide))
            have := congrArg UInt16.toNat hhi
            simp only [UInt32.toNat_toUInt16, UInt32.toNat_shiftRight,
              show (16 : UInt32).toNat % 32 = 16 from rfl,
              Nat.shiftRight_eq_div_pow, show (0 : UInt16).toNat = 0 from rfl] at this
            change (raw.op_ar.toNat / 65536) % 65536 = 0 at this
            rwa [Nat.mod_eq_of_lt hdivLt] at this
          have hd := Nat.div_add_mod raw.op_ar.toNat 65536
          rw [hhiN, hloN] at hd
          exact hne (BitVec.eq_of_toNat_eq hd.symm)
      rw [hop, u32_beq0_eq_bv32, u32_beq0_eq_bv32]

public theorem cpc_is_false_node_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec) :
    ∀ xs m Q X, cpcIsFalseNodeSpec xs m Q X →
      Func.wp Γ cpc_is_false_node_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, tid, ⟨⟩⟩ m Q X
    ⟨p, c, in0, cert, R, hdag, ⟨rom, hsp⟩, hdc, htid, hm, hQ⟩
  have hpNodesSz : p.nodes.size = (probHdrAt in0).toWire.nNodes.toNat :=
    (prob_nodes_size (eq_append_of_splitIn0 hsp).1).trans
      (congrArg (fun h => h.nNodes.toNat) (probHeader_of_splitIn0 hsp).1)
  have hcNodesSz : c.nodesX.size = (certHdrAt cert).toWire.nNodesX.toNat :=
    (cert_sizes_of_wf (toBytes_of_decodeCert hdc).2).1.trans
      (congrArg (fun h => h.nNodesX.toNat) (certHeader_of_decodeCert hdc).1)
  have htidBnd : tid.toNat < rawNodeBound true in0 cert := by
    dsimp only [rawNodeBound, ↓reduceIte]; rwa [← hpNodesSz, ← hcNodesSz]
  have hmBufs : (cpcBufs true in0Ptr in0 certPtr cert ⋆ R) m := by
    simpa only [cpcBufs, ↓reduceIte] using hm
  rw [isFalseNodeB_eq_raw hsp hdc htid] at hQ
  dsimp only [Func.wp, cpc_is_false_node_body]
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAddr
  refine ⟨true, in0, cert, R, hdag, htidBnd, hmBufs, ?_⟩
  obtain ⟨Rnode, hmNode⟩ := focus_rawNodeRec hdag htidBnd hmBufs
  let nr := rawNodeRec in0 cert tid.toNat
  have hret0 : (nr.op_ar ≠ 0x00000003#32 ∨ nr.a0 ≠ 0#32 ∨ nr.a1 ≠ 0#32) → Q (0, ()) m := by
    intro h
    have hfalse : (nr.op_ar == 0x00000003#32 && nr.a0 == 0#32 && nr.a1 == 0#32) = false := by
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
      rcases h with h1 | h2 | h3
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr h3
    simpa [nr, hfalse] using hQ
  change (bytes (rawNodeAddr in0Ptr certPtr in0 cert tid.toNat) nr.toBytes ⋆ Rnode) m at hmNode
  fsteps_straight
  refine wp_load_bytes_off 8 rfl (by decide) hmNode rfl
    (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_op_ar ?_
  fsteps_straight
  fguard_split hopEq hopNe
  · refine wp_load_bytes_zero rfl (by decide) hmNode rfl
      (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_a0 ?_
    fsteps_straight
    fguard_split ha0Eq ha0Ne
    · fsteps_straight
      refine wp_load_bytes_off 4 rfl (by decide) hmNode rfl
        (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_a1 ?_
      fsteps_straight
      fguard_split ha1Eq, ha1Ne =>
        have htrue : (nr.op_ar == 0x00000003#32 && nr.a0 == 0#32 && nr.a1 == 0#32) = true := by
          simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨⟨hopEq, ha0Eq⟩, ha1Eq⟩
        fsteps_straight; simpa [nr, htrue] using hQ
      fsteps_straight; exact hret0 (Or.inr (Or.inr ha1Ne))
    · fsteps_straight; exact hret0 (Or.inr (Or.inl ha0Ne))
  · fsteps_straight; exact hret0 (Or.inl hopNe)

public theorem cpc_dispatch_rule_fail_wp (Γ : Env) :
    ∀ xs m Q X, cpcDispatchRuleSpec rawNoExtraRule xs m Q X →
      Func.wp Γ DispatchFail.cpc_dispatch_rule_body xs m Q X := by
  rintro ⟨workPtr, stepBase, pos, stepIdx, modeFlags, ⟨⟩⟩ m Q X
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm, hQ⟩
  dsimp only [Func.wp, DispatchFail.cpc_dispatch_rule_body]
  fsteps_straight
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
  have hcases : ∀ n, 1 ≤ n → n ≤ 4 → n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4
    | 0, h, _ => absurd h (by decide)
    | 1, _, _ => Or.inl rfl
    | 2, _, _ => Or.inr (Or.inl rfl)
    | 3, _, _ => Or.inr (Or.inr (Or.inl rfl))
    | 4, _, _ => Or.inr (Or.inr (Or.inr rfl))
    | k + 5, _, h => absurd h (Nat.not_le.mpr (Nat.lt_of_lt_of_le (by decide : 4 < 5)
        (Nat.le_add_left 5 k)))
  rcases hcases _ h1 h4 with he | he | he | he <;>
    (rw [he] at hopcU16; rw [hopcU16] at hopc;
     have hval : opc = _ := Option.some.inj hopc.symm; simp [hval])

private theorem wp_call_validate_one_step_ret {Γ : Env} {R : RawStepRulePred}
    {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hOneStep : Γ.Has "cpc_validate_one_step" cpcValidateOneStepSpec)
    {in0Ptr in0Len certPtr certLen workPtr workLen stepBase pos : BitVec 64}
    {stepIdx : BitVec 32} {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {ws : CpcWork} {s : StepRec} {F : Mem 64 → Prop}
    (hdag : RawDagFramed true in0Ptr in0 certPtr cert) (hv : RawCertTablesValid in0 cert)
    (hsp : splitIn0 in0 = some (p, rom)) (hdc : decodeCert cert = some c)
    (hvt : ({ prob := p, cert := c } : DagView).validateTables? =
      some (allSorts, allSyms, allNodes))
    (hworkFit : workPtr.toNat + workLen.toNat < 2 ^ 64)
    (hwlLe : (computeWorkLayout p.header.nNodes.toNat c.header).totalBytes ≤ workLen.toNat)
    (hstepBase : stepBase = certPtr + BitVec.ofNat 64 c.header.layout.stepOff)
    (hstepLt : stepIdx.toNat < c.header.nSteps.toNat)
    (hsAt : c.steps[stepIdx.toNat]? = some s)
    (hinv : RawStepLoopInv in0Ptr in0Len certPtr certLen workPtr workLen cert
      p c allNodes stepIdx.toNat pos.toNat ws)
    (hrep : ReplayWorkInv R p c allNodes ws stepIdx.toNat)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F) m)
    (hRjust : ∀ opc premTerms, StepOp.ofUInt16? s.header.opc = some opc →
      opc ≠ .assume → opc ≠ .lemma → opc ≠ .push → opc ≠ .pop →
      rawResolvePrems? stepIdx.toNat (decodeRawFacts ws.fact stepIdx.toNat) s.prems.toList =
        some premTerms → R p c s premTerms)
    (hQ : ∀ nextPos m',
      (nextPos = 0#64 → (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
          (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆
        F) m') →
      (nextPos ≠ 0#64 → ∃ ws',
        RawStepLoopInv in0Ptr in0Len certPtr certLen workPtr workLen cert
          p c allNodes (stepIdx.toNat + 1) nextPos.toNat ws' ∧
        ReplayWorkInv R p c allNodes ws' (stepIdx.toNat + 1) ∧
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
            (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws' ⋆
          F) m') →
      Q (nextPos, ()) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i32]) (bs := [i64]) "cpc_validate_one_step"
      (.var workPtr, .var stepBase, .var pos, .var stepIdx, ())
      fun r => .ret (.var r.1, ())) m := by
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hOneStep
  refine ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
    allSorts, allSyms, allNodes, ws, F, hdag, hv, hsp, hdc, hvt, hworkFit, hwlLe,
    hstepBase, hstepLt, hinv, hm, fun nextPos m' hzero hnz => ?_⟩
  fsteps_straight
  refine hQ nextPos m' (fun hz => hzero hz ▸ hm) fun hne0 => ?_
  rcases hnz hne0 with ⟨ws', hinv', ⟨s', hsAt', hstepFn⟩, hm'⟩
  rw [hsAt, Option.some.injEq] at hsAt'; subst hsAt'
  exact ⟨ws', hinv', replayWorkInv_step hrep hsAt (hstepFn R hRjust), hm'⟩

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
  have hstepLtA : stepIdx.toNat < c.steps.size :=
    (cert_sizes_of_wf (toBytes_of_decodeCert hdc).2).2.1.symm ▸ hstepLt
  let s := c.steps[stepIdx.toNat]'hstepLtA
  have hsAt : c.steps[stepIdx.toNat]? = some s := Array.getElem?_eq_getElem hstepLtA
  have hdrop : c.steps.toList.drop stepIdx.toNat =
      s :: c.steps.toList.drop (stepIdx.toNat + 1) := by
    have hltL : stepIdx.toNat < c.steps.toList.length := by simpa using hstepLtA
    simpa [s, Array.getElem_toList] using List.drop_eq_getElem_cons hltL
  have hposEnc := hinv.2.2.2.2.2.2.2.2.2.1; rw [hdrop] at hposEnc
  rcases cert_step_at_pos_of_decodeCert hdc hdrop hposEnc with
    ⟨_, _, _, _, _, hstepBnd, hposEnd, hhdrMatch, _, _, _⟩
  have hcertB := hdag.2.2; simp only [↓reduceIte] at hcertB
  have hcertFit : certPtr.toNat + cert.length < 2 ^ 64 := hcertB.2.1
  let stepOff := c.header.layout.stepOff
  let sh := stepHdrAt cert (stepOff + 4 * pos.toNat)
  have hopcU16 := (stepHdr_fields_of_toWire (sh := sh) hhdrMatch).1
  have hshEnd : stepOff + 4 * pos.toNat + 16 ≤ cert.length := by
    rw [Nat.add_assoc stepOff, show 16 = 4 * 4 from rfl, ← Nat.mul_add]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4
      (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hposEnd))
      stepOff) hstepBnd
  have h4posLt : 4 * pos.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_add_left _ stepOff) (Nat.le_trans (Nat.le_add_right _ 16) hshEnd))
      (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hcertFit)
  have hshAddr : stepBase + (pos <<< (OfNat.ofNat 2 : Nat)) =
      certPtr + BitVec.ofNat 64 (stepOff + 4 * pos.toNat) := by
    rw [hstepBase, show pos <<< (OfNat.ofNat 2 : Nat) = pos <<< 2#64 from rfl,
      bv64_shl2_eq h4posLt, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hmSh := bytes_focus_stepHdr (off := stepOff + 4 * pos.toNat)
    hshEnd (len_le64 hcertFit) (sep_cert_front hm)
  dsimp only [Func.wp, cpc_replay_one_step_body]; fsteps_straight
  refine wp_load_bytes_zero rfl (by decide) hmSh hshAddr
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_opc_flags ?_
  fsteps_straight
  refine wp_join0_same_unit (fun _ => ?_) (fun _ hJ => ?_)
  · fsteps_straight
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hDispatch
    refine ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
      allSorts, allSyms, allNodes, ws, s, F, hdag, hv, hsp, hdc, hvt, hworkFit, hwlLe,
      hstepBase, hstepLt, hsAt, hinv, hm, fun r m1 hr01 hr0 hr1 => ?_⟩
    fsteps_straight
    fguard_split hz, hnz => exact hQ 0#64 m1 (fun _ => hr0 hz) (fun h => absurd rfl h)
    rcases hr1 (hr01.resolve_left hnz) with ⟨hm1, hRjust⟩
    exact wp_call_validate_one_step_ret hOneStep hdag hv hsp hdc hvt hworkFit hwlLe
      hstepBase hstepLt hsAt hinv hrep hm1 hRjust hQ
  · fguard => hge1 _; rotate_left; · fsteps_straight; exact hJ
    fguard => hle4 _; rotate_left; · fsteps_straight; exact hJ
    exact wp_call_validate_one_step_ret hOneStep hdag hv hsp hdc hvt hworkFit hwlLe
      hstepBase hstepLt hsAt hinv hrep hm
      (fun opc _ hopc hna hnl hnp hnq _ => by
        rcases ctrl_opc_mem hopcU16 hge1 hle4 hopc with rfl | rfl | rfl | rfl
        · exact absurd rfl hna
        · exact absurd rfl hnl
        · exact absurd rfl hnp
        · exact absurd rfl hnq) hQ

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

private c0_subexpr_slice! replayLoopSlice from cpc_replay_loop_body at []
  cut [kReplayLoop at [to_jnz, jnzF, to_jnz, jnzF, to_loop]]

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
  have hpWf := (eq_append_of_splitIn0 hsp).1
  have hcWf := (toBytes_of_decodeCert hdc).2
  have hcertB := hdag.2.2; simp only [↓reduceIte] at hcertB
  have hcf := hcertB.1; have hcertFit := hcertB.2.1
  have htotNBnd : p.header.nNodes.toNat + c.header.nNodesX.toNat < noneId.toNat := by
    rw [hpHdr, hcHdr]; exact hcertB.2.2.2.2
  have htotN32 : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32 := by
    simpa [noneId] using Nat.lt_trans htotNBnd (by decide)
  have hnStepsMax : c.header.nSteps.toNat < noneId.toNat := by rw [hcHdr]; exact hcf.2.2.2.1
  have hnSteps32 : c.header.nSteps.toNat < 2 ^ 32 := Nat.lt_trans hnStepsMax (by decide)
  have hpNodesSz := prob_nodes_size hpWf
  have hcSizes := cert_sizes_of_wf hcWf
  have hwalk0 : RawStepsWalk cert c.header.layout.stepOff 0
      c.header.nSteps.toNat c.header.stepWords.toNat := by
    have hw := hcf.2.2.2.2.2.2.2.2; rwa [← hcHdr] at hw
  obtain ⟨mW, mRest, hun, hdisj, hW, hRest⟩ := sep_iff.mp (sep_mid_front hmReady)
  rcases hW with ⟨hworkFit, hwlLe, ws0, hst0, hfact0Len, _, hscope0Len, hmark0Len, hmark0Take, hAt0⟩
  have hwp := workLayout_props p.header.nNodes.toNat c.header htotN32; dsimp only at hwp
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  have hm0 : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws0 ⋆ F) m :=
    sep_front_mid (sep_iff.mpr ⟨mW, mRest, hun, hdisj, hAt0, hRest⟩)
  have collapseToReg : ∀ {ws : CpcWork} {mL : Mem 64},
      ws.fact.length = cpcFactCap wl → ws.scope.length = 2 * c.header.maxDepth.toNat →
      ws.mark.length = cpcMarkCap wl →
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) mL →
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ region workPtr workLen.toNat ⋆ F) mL :=
    fun hfL hscL hmL' hmL =>
      sep_front_mid (cpcWork_collapse_region htotN32 hworkFit hwlLe hfL hscL hmL'
        (sep_mid_front hmL))
  have hcd0Init : ws0.state.cur_depth = 0#32 := by rw [hst0]; rfl
  have hinv0 : RawStepLoopInv in0Ptr in0Len certPtr certLen workPtr workLen cert
      p c allNodes 0 0 ws0 := by
    refine ⟨Nat.zero_le _, by rw [hcd0Init]; exact Nat.zero_le _,
      by rw [hcd0Init]; exact hst0, hfact0Len, hscope0Len, hmark0Len, hmark0Take,
      fun _ hj => absurd hj (Nat.not_lt_zero _),
      fun _ hsc => by rw [hcd0Init] at hsc; simp [decodeRawScopes] at hsc,
      by simp [hcSizes.2.2], hwalk0, ?_⟩
    rw [hcd0Init, show (0#32 : BitVec 32).toNat = 0 from rfl, decodeRawFacts_zero]
    simp [decodeRawScopes]
  have hrep0 : ReplayWorkInv R p c allNodes ws0 0 := by
    unfold ReplayWorkInv
    rw [hcd0Init, show (0#32 : BitVec 32).toNat = 0 from rfl, decodeRawFacts_zero]
    simp [decodeRawScopes, RawStepsOk]
  obtain ⟨_, hmSt0⟩ := focus_work_state hm0
  let ch := certHdrAt cert
  have hmCh := bytes_focus_certHdr hcf.1 (len_le64 hcertFit) (sep_cert_front hm0)
  have hslNs0 := (show ws0.state.n_steps = c.header.nSteps.toBitVec by rw [hst0]; rfl) ▸
    ws0.state.slice_n_steps
  have hslCd0 := hcd0Init ▸ ws0.state.slice_cur_depth
  have hslCert0 := (show ws0.state.cert_ptr = certPtr by rw [hst0]; rfl) ▸ ws0.state.slice_cert_ptr
  fsplit_wp replayLoopSlice_eq
  refine wp_let_tail fun kReplayLoop hkReplayLoop => ?_
  unfold replayLoopSlice; fsteps_straight
  refine wp_load_state_u32 112 hmSt0 rfl (by decide) hslNs0 ?_; fsteps_straight
  fguard_ok (hQ 0#64 m (Or.inl rfl) (collapseToReg hfact0Len hscope0Len hmark0Len hm0)
      (fun h => absurd h (by decide))) => hnsNz
  have hnStepsPos : 0 < c.header.nSteps.toNat := Nat.pos_of_ne_zero fun hz =>
    hnsNz (BitVec.eq_of_toNat_eq (by rw [UInt32.toNat_toBitVec]; exact hz))
  fsteps_straight
  refine wp_load_state_u32 120 hmSt0 rfl (by decide) hslCd0 ?_; fsteps_straight; fguard
  fsteps_straight
  refine wp_load_state_u64 16 hmSt0 rfl (by decide) hslCert0 ?_; fsteps_straight
  refine ld_ch ch 8 hmCh (by decide) ch.slice_n_sorts_x rfl ?_; fsteps_straight
  refine ld_ch ch 12 hmCh (by decide) ch.slice_n_syms_x rfl ?_; fsteps_straight
  refine ld_ch ch 16 hmCh (by decide) ch.slice_n_nodes_x rfl ?_; fsteps_straight
  refine ld_ch ch 20 hmCh (by decide) ch.slice_n_pool_x rfl ?_; fsteps_straight
  refine wp_load_state_u64 16 hmSt0 rfl (by decide) hslCert0 ?_; fsteps_straight
  refine ld_ch ch 24 hmCh (by decide) ch.slice_n_lit_x rfl ?_; fsteps_straight
  refine wp_congr_expr (congrArg kReplayLoop (cert_stepBase_off_bv hcf hcHdr certPtr)) ?_
  rw [← hkReplayLoop]
  clear hmSt0 hmCh hslNs0 hslCd0 hslCert0
  refine wp_loop_vars2
    (fun _ stepIdx => c.header.nSteps.toNat - stepIdx.toNat)
    (fun pos stepIdx mL =>
      ∃ ws : CpcWork,
        RawStepLoopInv in0Ptr in0Len certPtr certLen workPtr workLen cert
          p c allNodes stepIdx.toNat pos.toNat ws ∧
        ReplayWorkInv R p c allNodes ws stepIdx.toNat ∧
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) mL)
    (fun _ pos stepIdx mL ih ⟨ws, hinv, hrep, hmL⟩ => ?_) (fun _ hJ => ?_)
  · have hstepLe := hinv.1; have hstEq := hinv.2.2.1; have hfactLen := hinv.2.2.2.1
    have hscopeLen := hinv.2.2.2.2.1; have hmarkLen := hinv.2.2.2.2.2.1
    obtain ⟨_, hmStL⟩ := focus_work_state hmL
    have hstNSteps : ws.state.n_steps = c.header.nSteps.toBitVec := by rw [hstEq]; rfl
    fsteps_straight
    refine wp_load_state_u32 112 hmStL rfl (by decide) (hstNSteps ▸ ws.state.slice_n_steps) ?_
    fsteps_straight
    fguard_split hstepLt hstepGe
    · have hstepLt : stepIdx.toNat < c.header.nSteps.toNat := by
        simpa only [UInt32.toNat_toBitVec] using hstepLt
      fsteps_straight
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hReplayOne
      refine ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
        allSorts, allSyms, allNodes, ws, F, hdag, hv, hsp, hdc, hvt, hworkFit, hwlLe,
        rfl, hstepLt, hinv, hrep, hmL, fun nextPos m' hzero hnz => ?_⟩
      fsteps_straight
      fguard_split hz, hnz' =>
        exact hQ 0#64 m' (Or.inl rfl) (collapseToReg hfactLen hscopeLen hmarkLen (hzero hz))
          (fun h => absurd h (by decide))
      rcases hnz hnz' with ⟨ws', hinv', hrep', hm'⟩
      fsteps_straight
      have hsucc := cpc_bv32_succ_val_toNat (Nat.lt_of_le_of_lt hstepLt hnSteps32)
      exact ih nextPos (stepIdx + (1 : Val i32)) m' (by rw [hsucc]; exact sub_succ_lt hstepLt)
        ⟨ws', by rwa [hsucc], by rwa [hsucc], hm'⟩
    · have hstepGe : c.header.nSteps.toNat ≤ stepIdx.toNat := by
        simpa only [UInt32.toNat_toBitVec] using hstepGe
      have hstepEq : stepIdx.toNat = c.header.nSteps.toNat := Nat.le_antisymm hstepLe hstepGe
      fsteps_straight
      refine wp_load_state_u32 120 hmStL rfl (by decide) ws.state.slice_cur_depth ?_
      have herrL : Q (0#64, ()) mL :=
        hQ 0#64 mL (Or.inl rfl) (collapseToReg hfactLen hscopeLen hmarkLen hmL)
          (fun h => absurd h (by decide))
      fsteps_straight; fguard_ok herrL => hcd0; fsteps_straight
      refine wp_load_state_u64 48 hmStL rfl (by decide)
        ((show ws.state.fact_off = BitVec.ofNat 64 wl.factOff by rw [hstEq]; rfl) ▸
          ws.state.slice_fact_off) ?_
      fsteps_straight
      refine wp_load_state_u32 112 hmStL rfl (by decide) (hstNSteps ▸ ws.state.slice_n_steps) ?_
      fsteps_straight
      obtain ⟨_, hmFactFront⟩ := focus_work_fact hmL
      have hlastIdxLt : c.header.nSteps.toNat - 1 < ws.fact.length :=
        hfactLen ▸ Nat.lt_of_lt_of_le (Nat.sub_lt hnStepsPos Nat.zero_lt_one) hwp.2.2.2.2.1
      have hsub1 : (c.header.nSteps.toBitVec - 1#32).toNat = c.header.nSteps.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
          (by rw [UInt32.toNat_toBitVec]; exact hnStepsPos)), UInt32.toNat_toBitVec]; rfl
      have hloadAddr : (workPtr + BitVec.ofNat 64 wl.factOff) +
          BitVec.setWidth 64 (c.header.nSteps.toBitVec - 1) * 4 =
          (workPtr + BitVec.ofNat 64 wl.factOff) +
            BitVec.ofNat 64 (i32.bytes * (c.header.nSteps.toNat - 1)) := by
        change (workPtr + BitVec.ofNat 64 wl.factOff) +
          BitVec.setWidth 64 (c.header.nSteps.toBitVec - 1#32) * 4#64 = _
        rw [← hsub1]
        exact u32_idx_addr (workPtr + BitVec.ofNat 64 wl.factOff) (c.header.nSteps.toBitVec - 1#32)
      refine ld_array_u32 hmFactFront hlastIdxLt hloadAddr ?_
      let lastW := ws.fact[c.header.nSteps.toNat - 1]'hlastIdxLt
      fsteps_straight; fguard_ok herrL => hlastNeNone
      change lastW ≠ 0xFFFFFFFF#32 at hlastNeNone
      fsteps_straight
      refine wp_load_state_u32 108 hmStL rfl (by decide) ws.state.slice_total_nodes ?_
      fsteps_straight; fguard_ok herrL => hltTot
      have hstTotN : ws.state.total_nodes.toNat =
          p.header.nNodes.toNat + c.header.nNodesX.toNat := by
        rw [hstEq]; dsimp only [mkExpectedCpcState]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htotN32]
      have hlastLtNodes : lastW.toNat < p.nodes.size + c.nodesX.size :=
        hpNodesSz.symm ▸ hcSizes.1.symm ▸ hstTotN ▸ hltTot
      fsteps_straight
      refine wp_load_state_0 hmStL rfl ?_; fsteps_straight
      refine wp_load_state_u64 16 hmStL rfl (by decide) ws.state.slice_cert_ptr ?_
      fsteps_straight
      have hstIn0 : ws.state.in0_ptr = in0Ptr := by rw [hstEq]; rfl
      have hstCert : ws.state.cert_ptr = certPtr := by rw [hstEq]; rfl
      rw [hstIn0, hstCert]
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hIsFalse
      refine ⟨p, c, in0, cert, CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F,
        hdag, ⟨rom, hsp⟩, hdc, hlastLtNodes, sep_dag_front hmL, ?_⟩
      fsteps_straight
      have hmRegL := collapseToReg hfactLen hscopeLen hmarkLen hmL
      cases hfls : (DagView.mk p c).isFalseNodeB (UInt32.ofBitVec lastW) with
      | false => exact hQ 0#64 mL (Or.inl rfl) hmRegL (fun h => absurd h (by decide))
      | true =>
        refine hQ 1#64 mL (Or.inr rfl) hmRegL fun _ => ?_
        have htakeAll : c.steps.toList.take stepIdx.toNat = c.steps.toList :=
          List.take_of_length_le (by simp [hcSizes.2.1, hstepEq])
        unfold ReplayWorkInv at hrep
        rw [htakeAll, hstepEq, hcd0, show (0#32 : BitVec 32).toNat = 0 from rfl] at hrep
        simp only [decodeRawScopes] at hrep
        have hlastFact : (decodeRawFacts ws.fact c.header.nSteps.toNat)[c.header.nSteps.toNat - 1]?
            = some (some (UInt32.ofBitVec lastW)) := by
          rw [decodeRawFacts_getElem? ws.fact c.header.nSteps.toNat (c.header.nSteps.toNat - 1)
            (Nat.sub_lt hnStepsPos Nat.zero_lt_one)]
          have hgd : ws.fact.getD (c.header.nSteps.toNat - 1) 0xFFFFFFFF#32 = lastW := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlastIdxLt, Option.getD_some]
          rw [hgd]; simp only [hlastNeNone, ↓reduceIte]
        exact ⟨allSorts, allSyms, allNodes, c.header.nSteps.toNat,
          decodeRawFacts ws.fact c.header.nSteps.toNat, UInt32.ofBitVec lastW,
          hpWf, hcWf, tables_of_validateTables? hpWf hcWf hvt, hrep, hnStepsPos, hlastFact, hfls⟩
  · fsteps_straight; exact hJ 0#64 0#32 m ⟨ws0, hinv0, hrep0, hm0⟩

/-! ## 5. End-to-End `cpc_check_control_bytes` WP & Closed `cpcReplayControlModule_ok` -/

public theorem cpc_check_control_bytes_wp (Γ : Env)
    (hValDag : Γ.Has "cpc_validate_dag" cpcValidateDagSpec)
    (hReplay : Γ.Has "cpc_replay_loop" (cpcReplayLoopSpec rawNoExtraRule)) :
    ∀ xs m Q X, cpcCheckControlBytesSpec xs m Q X →
      Func.wp Γ CtrlEntry.cpc_check_control_bytes_body xs m Q X := by
  rintro ⟨in0Ptr, in0Len, certPtr, certLen, workPtr, workLen, ⟨⟩⟩ m Q X
    ⟨in0, cert, F, hin0Len, hcertLen, hm, hQ⟩
  dsimp only [Func.wp, CtrlEntry.cpc_check_control_bytes_body]; fsteps_straight
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hValDag
  refine ⟨in0, cert, F, hin0Len, hcertLen, hm, fun rD m1 hrD01 hrD0 hrD1 => ?_⟩
  fsteps_straight
  fguard_split hz, hnz =>
    exact hQ 0#64 m1 (Or.inl rfl) (hrD0 hz) (fun h => absurd h (by decide))
  rcases hrD1 (hrD01.resolve_left hnz) with
    ⟨p, rom, c, hsp, hdc, hpwf, hdwf, _, _, ⟨hdagT, hvCert⟩, hmReady⟩
  rcases (DagView.wf_iff_validateTables (d := ⟨p, c⟩)).mp hdwf with ⟨aS, aSy, aN, hvt, _⟩
  fsteps_straight
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hReplay
  refine ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
    aS, aSy, aN, F, hdagT, hvCert, hsp, hdc, hvt, hmReady, fun rR m2 hrR01 hm2 hok => ?_⟩
  fsteps_straight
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
    Γ.Sat Validate.specs := fun e he => h e (List.mem_append_left _ he)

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
