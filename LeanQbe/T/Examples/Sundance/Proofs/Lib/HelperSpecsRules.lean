/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Proofs.Lib.WireCert
public import LeanQbe.T.Examples.Sundance.Proofs.Lib.RulesBridges

/-!
# Helper `Spec` Contracts for `Check/Rules.lean` (`HelperSpecsRules`)

`XFree`, `noExit = true` FrameCalc contracts for all 14 private helper functions in
`Sundance/Check/Rules.lean` (`sc_match_not` through `sc_check_subst_iter`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Proofs.Lib

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Spec.Check

@[expose] public section

/-- `sc_match_not(prob_ptr, node_off, tid, inner)`: returns `1` iff `tid` is `not(inner)`. -/
def scMatchNotSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, nodeOff, tid, inner, ⟨⟩⟩ m Q _ =>
    ∃ (prob : SundanceProb) (probBytes : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr probBytes ⋆ R) m ∧
      decodeProbBytes? probBytes = some prob ∧
      nodeOff.toNat = prob.hdr.layout.nodeOff ∧ tid.toNat < prob.nodes.size ∧
      ∀ (rc : BitVec 64), (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          ∃ n : NodeRec, prob.nodes[tid.toNat]? = some n ∧
            n.op = NodeOp.not.toUInt16 ∧ n.ar = .inline1 ∧ n.a0.toNat = inner.toNat) →
        Q (rc, ⟨⟩) m

/-- `sc_unwrap_not(prob_ptr, node_off, tid)`: returns `inner` if `tid = not(inner)`, else
`SC_NONE_ID`. -/
def scUnwrapNotSpec : Spec [i64, i64, i64] [i64] :=
  fun ⟨probPtr, nodeOff, tid, ⟨⟩⟩ m Q _ =>
    ∃ (prob : SundanceProb) (probBytes : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr probBytes ⋆ R) m ∧
      decodeProbBytes? probBytes = some prob ∧ ProbDagWf prob ∧
      nodeOff.toNat = prob.hdr.layout.nodeOff ∧ tid.toNat < prob.nodes.size ∧
      ∀ (r : BitVec 64),
        (r ≠ 0xFFFFFFFF#64 →
          ∃ n : NodeRec, prob.nodes[tid.toNat]? = some n ∧
            n.op = NodeOp.not.toUInt16 ∧ n.ar = .inline1 ∧
            r.toNat = n.a0.toNat ∧ n.a0.toNat < prob.nodes.size) →
        Q (r, ⟨⟩) m

/-- `sc_is_fact_proven(facts_ptr, step_idx, tid)`: returns `1` iff `tid` appears in
`facts[0 ..< step_idx]` (and `tid ≠ SC_NONE_ID`). -/
def scIsFactProvenSpec : Spec [i64, i64, i64] [i64] :=
  fun ⟨factsPtr, stepIdx, tid, ⟨⟩⟩ m Q _ =>
    ∃ (factTerms : List (BitVec 32)) (R : Mem 64 → Prop),
      (array (t := i32) factsPtr factTerms ⋆ R) m ∧
      stepIdx.toNat ≤ factTerms.length ∧ factTerms.length < 2 ^ 30 ∧
      ∀ (rc : BitVec 64), (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          tid ≠ 0xFFFFFFFF#64 ∧
          ∃ k < stepIdx.toNat,
            let raw := factTerms.getD k 0xFFFFFFFF#32
            raw ≠ 0xFFFFFFFF#32 ∧ raw.toNat = tid.toNat) →
        Q (rc, ⟨⟩) m

/-- `sc_child_in_op(prob_ptr, node_off, pool_off, parent_tid, want_op, child_tid)`:
returns `1` iff `parent_tid` is an `inline2` or `pooled` `want_op` node containing `child_tid`. -/
def scChildInOpSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, nodeOff, poolOff, parentTid, wantOp, childTid, ⟨⟩⟩ m Q _ =>
    ∃ (prob : SundanceProb) (probBytes : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr probBytes ⋆ R) m ∧
      decodeProbBytes? probBytes = some prob ∧ ProbDagWf prob ∧ ProbTyped prob ∧
      nodeOff.toNat = prob.hdr.layout.nodeOff ∧
      poolOff.toNat = prob.hdr.layout.poolOff ∧
      parentTid.toNat < prob.nodes.size ∧
      ∀ (rc : BitVec 64), (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          ∃ n : NodeRec, prob.nodes[parentTid.toNat]? = some n ∧
            n.op.toNat = wantOp.toNat ∧
            ((n.ar = .inline2 ∧
                (n.a0.toNat = childTid.toNat ∨ n.a1.toNat = childTid.toNat)) ∨
             (n.ar = .pooled ∧
                ∃ k < n.a1.toNat,
                  ∃ pk, prob.pool[n.a0.toNat + k]? = some pk ∧ pk.toNat = childTid.toNat))) →
        Q (rc, ⟨⟩) m

/-- `sc_check_tseitin_2lit`: verifies 2-literal Tseitin clauses `(l0 ∨ l1)`. -/
def scCheckTseitin2LitSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, nodeOff, poolOff, opc, l0, l1, ⟨⟩⟩ m Q _ =>
    ∃ (prob : SundanceProb) (probBytes : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr probBytes ⋆ R) m ∧
      decodeProbBytes? probBytes = some prob ∧ ProbDagWf prob ∧ ProbTyped prob ∧
      nodeOff.toNat = prob.hdr.layout.nodeOff ∧
      poolOff.toNat = prob.hdr.layout.poolOff ∧
      l0.toNat < prob.nodes.size ∧ l1.toNat < prob.nodes.size ∧
      ∀ (rc : BitVec 64), (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          ∃ op : StepOp, StepOp.ofUInt16? (UInt16.ofNat opc.toNat) = some op ∧
            isTseitinStepOp op = true ∧
            ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
              ∃ (ps : List Prop) (p q r : Prop),
                TseitinRuleProp op ps p q r →
                  evalBoolNode (probToDag prob) M ρ (UInt32.ofNat l0.toNat) ∨
                  evalBoolNode (probToDag prob) M ρ (UInt32.ofNat l1.toNat)) →
        Q (rc, ⟨⟩) m

/-- `sc_check_tseitin_3lit`: verifies 3-literal Tseitin clauses `(l0 ∨ l1 ∨ l2)`. -/
def scCheckTseitin3LitSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, nodeOff, poolOff, opc, l0, l12, ⟨⟩⟩ m Q _ =>
    ∃ (prob : SundanceProb) (probBytes : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr probBytes ⋆ R) m ∧
      decodeProbBytes? probBytes = some prob ∧ ProbDagWf prob ∧ ProbTyped prob ∧
      nodeOff.toNat = prob.hdr.layout.nodeOff ∧
      poolOff.toNat = prob.hdr.layout.poolOff ∧
      let l1 := l12.toNat % 2 ^ 32
      let l2 := l12.toNat / 2 ^ 32
      l0.toNat < prob.nodes.size ∧ l1 < prob.nodes.size ∧ l2 < prob.nodes.size ∧
      (∃ sn : NodeRec, prob.nodes[l0.toNat]? = some sn ∧
        ∃ ssr : SortRec, prob.sorts[sn.sortId.toNat]? = some ssr ∧ ssr.kind = .bool) ∧
      ∀ (rc : BitVec 64), (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          ∃ op : StepOp, StepOp.ofUInt16? (UInt16.ofNat opc.toNat) = some op ∧
            isTseitinStepOp op = true ∧
            ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
              ∃ (ps : List Prop) (p q r : Prop),
                TseitinRuleProp op ps p q r →
                  evalBoolNode (probToDag prob) M ρ (UInt32.ofNat l0.toNat) ∨
                  evalBoolNode (probToDag prob) M ρ (UInt32.ofNat l1) ∨
                  evalBoolNode (probToDag prob) M ρ (UInt32.ofNat l2)) →
        Q (rc, ⟨⟩) m

/-- `sc_check_tseitin_nary`: verifies pooled n-ary `cnfAndNeg` / `cnfOrPos` conclusions. -/
def scCheckTseitinNarySpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, nodeOff, poolOff, opc, concl, ⟨⟩⟩ m Q _ =>
    ∃ (prob : SundanceProb) (probBytes : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr probBytes ⋆ R) m ∧
      decodeProbBytes? probBytes = some prob ∧ ProbDagWf prob ∧ ProbTyped prob ∧
      nodeOff.toNat = prob.hdr.layout.nodeOff ∧
      poolOff.toNat = prob.hdr.layout.poolOff ∧
      concl.toNat < prob.nodes.size ∧
      ∀ (rc : BitVec 64), (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          ∃ op : StepOp, StepOp.ofUInt16? (UInt16.ofNat opc.toNat) = some op ∧
            TseitinDagValid (probToDag prob) op (UInt32.ofNat concl.toNat)) →
        Q (rc, ⟨⟩) m

/-- `sc_dt_find_ctor(prob_ptr, dt_off, n_dt, sort_id, ctor_sym)`: locates `(d, c)` in `PROB.DT`
and returns word offset of `c.selSyms` (`> 0`) or `0` if not found. -/
def scDtFindCtorSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, dtOff, nDt, sortId, ctorSym, ⟨⟩⟩ m Q _ =>
    ∃ (prob : SundanceProb) (probBytes : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr probBytes ⋆ R) m ∧
      decodeProbBytes? probBytes = some prob ∧
      dtOff.toNat = prob.hdr.layout.dtOff ∧ nDt.toNat = prob.dtRaw.size ∧
      ∀ (r : BitVec 64),
        (r ≠ 0#64 →
          ∃ d ∈ prob.dts.toList, ∃ c ∈ d.ctors.toList,
            d.sortId.toNat = sortId.toNat ∧ c.ctorSym.toNat = ctorSym.toNat ∧
            1 ≤ r.toNat ∧ r.toNat + c.selSyms.size ≤ prob.dtRaw.size ∧
            prob.dtRaw[r.toNat - 1]? = some (UInt32.ofNat c.selSyms.size) ∧
            ∀ j < c.selSyms.size, prob.dtRaw[r.toNat + j]? = c.selSyms[j]?) →
        Q (r, ⟨⟩) m

/-- `sc_dt_find_pair(prob_ptr, dt_off, n_dt, sort_id, c1, c2)`: returns `1` iff one `DtDeclWire`
for `sort_id` declares both constructors `c1` and `c2`. -/
def scDtFindPairSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, dtOff, nDt, sortId, c1, c2, ⟨⟩⟩ m Q _ =>
    ∃ (prob : SundanceProb) (probBytes : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr probBytes ⋆ R) m ∧
      decodeProbBytes? probBytes = some prob ∧
      dtOff.toNat = prob.hdr.layout.dtOff ∧ nDt.toNat = prob.dtRaw.size ∧
      ∀ (rc : BitVec 64), (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          ∃ d ∈ prob.dts.toList, ∃ dc1 ∈ d.ctors.toList, ∃ dc2 ∈ d.ctors.toList,
            d.sortId.toNat = sortId.toNat ∧
            dc1.ctorSym.toNat = c1.toNat ∧ dc2.ctorSym.toNat = c2.toNat) →
        Q (rc, ⟨⟩) m

/-- `sc_dt_term_ctor(prob_ptr, node_off, pool_off, tid)`: extracts constructor symbol id of a
constructor application or nullary constructor `symRef` node (or `SC_NONE_ID`). -/
def scDtTermCtorSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, nodeOff, poolOff, tid, ⟨⟩⟩ m Q _ =>
    ∃ (prob : SundanceProb) (probBytes : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr probBytes ⋆ R) m ∧
      decodeProbBytes? probBytes = some prob ∧ ProbDagWf prob ∧ ProbTyped prob ∧
      nodeOff.toNat = prob.hdr.layout.nodeOff ∧
      poolOff.toNat = prob.hdr.layout.poolOff ∧
      tid.toNat < prob.nodes.size ∧
      ∀ (r : BitVec 64),
        (r ≠ 0xFFFFFFFF#64 →
          ∃ n : NodeRec, prob.nodes[tid.toNat]? = some n ∧
            ((n.ar = .symRef ∧ n.op = NodeOp.symRef.toUInt16 ∧
                ∃ sr, prob.syms[n.a0.toNat]? = some sr ∧ sr.kind ≠ .varSym ∧
                  r.toNat = n.a0.toNat) ∨
             (n.ar = .symApp ∧ n.op = NodeOp.symApp.toUInt16 ∧ 1 ≤ n.a1.toNat ∧
                ∃ csym, prob.pool[n.a0.toNat]? = some csym ∧ r.toNat = csym.toNat))) →
        Q (r, ⟨⟩) m

/-- `sc_check_dt_split`: verifies `dtSplit` / `dtTesterSplit` exhaustiveness. -/
def scCheckDtSplitSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, dtOff, nDt, nodeOff, poolOff, concl, ⟨⟩⟩ m Q _ =>
    ∃ (prob : SundanceProb) (probBytes : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr probBytes ⋆ R) m ∧
      decodeProbBytes? probBytes = some prob ∧ ProbDagWf prob ∧ ProbTyped prob ∧
      dtOff.toNat = prob.hdr.layout.dtOff ∧ nDt.toNat = prob.dtRaw.size ∧
      nodeOff.toNat = prob.hdr.layout.nodeOff ∧
      poolOff.toNat = prob.hdr.layout.poolOff ∧
      concl.toNat < prob.nodes.size ∧
      ∀ (rc : BitVec 64), (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
            DtModelAxioms (probToSig prob) (probToDtDecls prob) M →
            evalBoolNode (probToDag prob) M ρ (UInt32.ofNat concl.toNat)) →
        Q (rc, ⟨⟩) m

/-- `sc_check_dt_core`: verifies `dtClash`, `dtInjective`, `dtCollapseSelector`, and
`dtCollapseTester`. -/
def scCheckDtCoreSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, nodeOff, poolOff, dtOff, _opc, concl, ⟨⟩⟩ m Q _ =>
    ∃ (prob : SundanceProb) (probBytes : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr probBytes ⋆ R) m ∧
      decodeProbBytes? probBytes = some prob ∧ ProbDagWf prob ∧ ProbTyped prob ∧
      nodeOff.toNat = prob.hdr.layout.nodeOff ∧
      poolOff.toNat = prob.hdr.layout.poolOff ∧
      dtOff.toNat = prob.hdr.layout.dtOff ∧
      concl.toNat < prob.nodes.size ∧
      ∀ (rc : BitVec 64), (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
            DtModelAxioms (probToSig prob) (probToDtDecls prob) M →
            evalBoolNode (probToDag prob) M ρ (UInt32.ofNat concl.toNat)) →
        Q (rc, ⟨⟩) m

/-- `sc_check_dt_cycle`: verifies `dtCycle` acyclicity from the witness chain in `step.args`. -/
def scCheckDtCycleSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, certPtr, soff, dtOff, concl, ⟨⟩⟩ m Q _ =>
    ∃ (prob : SundanceProb) (cert : SundanceCert) (probBytes certBytes : List UInt8)
      (step : DecodedStep) (R : Mem 64 → Prop),
      (bytes probPtr probBytes ⋆ bytes certPtr certBytes ⋆ R) m ∧
      decodeProbBytes? probBytes = some prob ∧ ProbDagWf prob ∧ ProbTyped prob ∧
      decodeCertBytes? certBytes = some cert ∧
      dtOff.toNat = prob.hdr.layout.dtOff ∧ concl.toNat < prob.nodes.size ∧
      soff.toNat + (4 + step.prems.size + step.args.size) * 4 ≤ certBytes.length ∧
      (rd32Bs certBytes (soff.toNat + 8)).toNat = step.prems.size ∧
      (rd32Bs certBytes (soff.toNat + 12)).toNat = step.args.size ∧
      ∀ (rc : BitVec 64), (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
            DtModelAxioms (probToSig prob) (probToDtDecls prob) M →
            evalBoolNode (probToDag prob) M ρ (UInt32.ofNat concl.toNat)) →
        Q (rc, ⟨⟩) m

/-- `sc_check_subst_iter(state_ptr, body_tid, inst_tid, bpo, nv, targs_off)`:
iteratively checks capture-avoiding substitution `body[vs := targs] = inst` using `sub_work`. -/
def scCheckSubstIterSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨statePtr, bodyTid, instTid, bpo, nv, targsOff, ⟨⟩⟩ m Q _ =>
    ∃ (st : SundanceStateView) (prob : SundanceProb) (cert : SundanceCert)
      (probBytes certBytes : List UInt8)
      (factTerms scopeWs litMapWs : List (BitVec 32)) (R : Mem 64 → Prop),
      statePtr = st.workPtr ∧
      CheckStateInv st prob cert probBytes certBytes factTerms scopeWs litMapWs ∧
      ProbTyped prob ∧
      bodyTid.toNat < prob.nodes.size ∧ instTid.toNat < prob.nodes.size ∧
      bpo.toNat + nv.toNat ≤ prob.pool.size ∧
      targsOff.toNat + 4 * nv.toNat ≤ certBytes.length ∧
      (∀ k < nv.toNat, ∃ vtid, prob.pool[bpo.toNat + k]? = some vtid ∧
        ∃ vn, prob.nodes[vtid.toNat]? = some vn ∧
          vn.ar = .symRef ∧ vn.op = NodeOp.symRef.toUInt16 ∧ vn.a1 = 0 ∧
          ∃ srec, prob.syms[vn.a0.toNat]? = some srec ∧
            srec.kind = .varSym ∧ srec.arity = 0 ∧ srec.retSort = vn.sortId) ∧
      (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m' →
        (rc = 1#64 →
          ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
            ∃ (vs : List (Nat × SmtSort)) (args : M.Args (vs.map Prod.snd)),
              decodeBinderVars (probToDag prob) bpo.toNat nv.toNat = some vs ∧
              evalDagNode (probToDag prob) M (ρ.updateList vs args) bodyTid.toNat =
                evalDagNode (probToDag prob) M ρ instTid.toNat) →
        Q (rc, ⟨⟩) m'

end -- @[expose] public section

public section

theorem scMatchNotSpec_xfree : scMatchNotSpec.XFree := fun _ _ _ _ _ h => h
theorem scUnwrapNotSpec_xfree : scUnwrapNotSpec.XFree := fun _ _ _ _ _ h => h
theorem scIsFactProvenSpec_xfree : scIsFactProvenSpec.XFree := fun _ _ _ _ _ h => h
theorem scChildInOpSpec_xfree : scChildInOpSpec.XFree := fun _ _ _ _ _ h => h
theorem scCheckTseitin2LitSpec_xfree : scCheckTseitin2LitSpec.XFree := fun _ _ _ _ _ h => h
theorem scCheckTseitin3LitSpec_xfree : scCheckTseitin3LitSpec.XFree := fun _ _ _ _ _ h => h
theorem scCheckTseitinNarySpec_xfree : scCheckTseitinNarySpec.XFree := fun _ _ _ _ _ h => h
theorem scDtFindCtorSpec_xfree : scDtFindCtorSpec.XFree := fun _ _ _ _ _ h => h
theorem scDtFindPairSpec_xfree : scDtFindPairSpec.XFree := fun _ _ _ _ _ h => h
theorem scDtTermCtorSpec_xfree : scDtTermCtorSpec.XFree := fun _ _ _ _ _ h => h
theorem scCheckDtSplitSpec_xfree : scCheckDtSplitSpec.XFree := fun _ _ _ _ _ h => h
theorem scCheckDtCoreSpec_xfree : scCheckDtCoreSpec.XFree := fun _ _ _ _ _ h => h
theorem scCheckDtCycleSpec_xfree : scCheckDtCycleSpec.XFree := fun _ _ _ _ _ h => h
theorem scCheckSubstIterSpec_xfree : scCheckSubstIterSpec.XFree := fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Sundance.Proofs.Lib
