/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Proofs.Lib.WireCert
public import LeanQbe.T.Examples.Sundance.Proofs.Lib.SubCcLfkBridges

/-!
# Helper `Spec` Contracts for `Check/SubCcLfk.lean` (`HelperSpecsSubCcLfk`)

`XFree`, `noExit = true` FrameCalc contracts for all 11 private helper functions in
`Sundance/Check/SubCcLfk.lean` (`sc_eq_matches`, `sc_lit_justifies_eq`, `sc_justify_eq`,
`sc_lin_read_const`, `sc_lin_accum_expr`, `sc_match_lfk_atom`, `sc_justify_lfk_hyp`,
`sc_validate_vmap`, `sc_check_ord_edges`, `sc_match_bb_path_bound`, `sc_check_bb_leaf`).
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
open LeanQbe.T.Examples.GrindCheckers

@[expose] public section

/-- Extract the decoded `vmap : List UInt32` (indices `0 ..< nVars`, stored at words `1 .. nVars`
of `vmapBytes`) from `vmapBytes`. -/
def vmapListFromBytes (vmapBytes : List UInt8) (nVars : Nat) : List UInt32 :=
  (List.range nVars).map fun v => rd32Bs vmapBytes (4 * (1 + v))

/-- Extract a single hypothesis `LinHyp` at byte offset `0` of `hypBytes`. -/
def linHypFromBytes (hypBytes : List UInt8) : Option Linarith.LinHyp :=
  let hhdr := (rd64Bs hypBytes 0).toNat
  match Linarith.decodeKind (hhdr % 256) with
  | none => none
  | some k =>
    let nt := (hhdr / 256) % 2 ^ 24
    let ts := (List.range nt).map fun j =>
      { var := (rd64Bs hypBytes (8 * (1 + 2 * j))).toNat
        coeff := (rd64Bs hypBytes (8 * (2 + 2 * j))).toBitVec.toInt }
    some ⟨k, ts⟩

/-- `sc_eq_matches(prob_ptr, node_off, tid, t1, t2, want_op)`: checks whether `tid` is an
`inline2` `want_op` node with operands `{t1, t2}` in either order. -/
def scEqMatchesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, nodeOff, tid, t1, t2, wantOp, ⟨⟩⟩ m Q _ =>
    ∃ (prob : SundanceProb) (probBytes : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr probBytes ⋆ R) m ∧
      decodeProbBytes? probBytes = some prob ∧
      nodeOff.toNat = prob.hdr.layout.nodeOff ∧ tid.toNat < prob.nodes.size ∧
      ∀ (rc : BitVec 64), (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          ∃ n : NodeRec, prob.nodes[tid.toNat]? = some n ∧
            n.op.toNat = wantOp.toNat ∧ n.ar = .inline2 ∧
            ((n.a0.toNat = t1.toNat ∧ n.a1.toNat = t2.toNat) ∨
             (n.a0.toNat = t2.toNat ∧ n.a1.toNat = t1.toNat))) →
        Q (rc, ⟨⟩) m

/-- `sc_lit_justifies_eq(prob_ptr, node_off, tid, t1, t2, is_diseq)`: checks whether `tid`
semantically denotes `t1 = t2` (`is_diseq = 0`) or `t1 ≠ t2` (`is_diseq ≠ 0`). -/
def scLitJustifiesEqSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, nodeOff, tid, t1, t2, isDiseq, ⟨⟩⟩ m Q _ =>
    ∃ (prob : SundanceProb) (probBytes : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr probBytes ⋆ R) m ∧
      decodeProbBytes? probBytes = some prob ∧ ProbDagWf prob ∧ ProbTyped prob ∧
      nodeOff.toNat = prob.hdr.layout.nodeOff ∧ tid.toNat < prob.nodes.size ∧
      ∀ (rc : BitVec 64), (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
            evalBoolNode (probToDag prob) M ρ (UInt32.ofNat tid.toNat) ↔
              if isDiseq = 0#64 then
                evalDagNode (probToDag prob) M ρ t1.toNat =
                  evalDagNode (probToDag prob) M ρ t2.toNat
              else
                evalDagNode (probToDag prob) M ρ t1.toNat ≠
                  evalDagNode (probToDag prob) M ρ t2.toNat) →
        Q (rc, ⟨⟩) m

/-- `sc_justify_eq(state_ptr, soff, t1, t2, is_diseq)`: justifies `t1 = t2` (`is_diseq = 0`) or
`t1 ≠ t2` (`is_diseq ≠ 0`) from proven premises or negated disjuncts of `concl`. -/
def scJustifyEqSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨statePtr, soff, t1, t2, isDiseq, ⟨⟩⟩ m Q _ =>
    ∃ (st : SundanceStateView) (prob : SundanceProb) (cert : SundanceCert)
      (probBytes certBytes : List UInt8)
      (factTerms scopeWs litMapWs : List (BitVec 32))
      (stepIdx : Nat) (step : DecodedStep) (R : Mem 64 → Prop),
      statePtr = st.workPtr ∧
      CheckStateInv st prob cert probBytes certBytes factTerms scopeWs litMapWs ∧
      ProbTyped prob ∧
      stepIdx = st.curStep.toNat ∧ cert.steps[stepIdx]? = some step ∧
      step.hdr.concl.toNat < prob.nodes.size ∧
      soff.toNat = cert.hdr.layout.stepOff +
        4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx ∧
      (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m ∧
      ∀ (rc : BitVec 64), (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          ∀ (M : Model (probToSig prob)), evalProb prob M →
            (∀ k < stepIdx,
              let raw := factTerms.getD k 0xFFFFFFFF#32
              raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
              evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
            ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) step.hdr.concl →
            if isDiseq = 0#64 then
              evalDagNode (probToDag prob) M (defaultVarEnv M) t1.toNat =
                evalDagNode (probToDag prob) M (defaultVarEnv M) t2.toNat
            else
              evalDagNode (probToDag prob) M (defaultVarEnv M) t1.toNat ≠
                evalDagNode (probToDag prob) M (defaultVarEnv M) t2.toNat) →
        Q (rc, ⟨⟩) m

/-- `sc_lin_mul_i64(a, b)`: overflow-safe bounded signed multiplication (`|a|, |b|, |a*b| < 2^52`),
encoded as `1 | ((a * b + 2^52) << 1)`. -/
def scLinMulI64Spec : Spec [i64, i64] [i64] :=
  fun ⟨a, b, ⟨⟩⟩ m Q _ =>
    ∀ (r : BitVec 64),
      ((r &&& 1#64) = 1#64 →
        let pv : Int := ((r >>> (1 : BitVec 64)).toNat : Int) - 0x10000000000000;
        (-0x10000000000000) < pv ∧ pv < 0x10000000000000 ∧
        (r >>> (1 : BitVec 64)).toNat < 0x20000000000000 ∧
        pv = a.toInt * b.toInt) →
      Q (r, ⟨⟩) m

/-- `sc_lin_read_const(prob_ptr, node_off, lit_off, n_lit, tid, arith_sort)`:
decodes an integer, `to_real(int)`, or canonical real literal (`|cv| < 2^52`) encoded as
`1 | ((cv + 2^52) << 1)`. -/
def scLinReadConstSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, nodeOff, litOff, nLit, tid, arithSort, ⟨⟩⟩ m Q _ =>
    ∃ (prob : SundanceProb) (probBytes : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr probBytes ⋆ R) m ∧
      decodeProbBytes? probBytes = some prob ∧ ProbDagWf prob ∧ ProbTyped prob ∧
      nodeOff.toNat = prob.hdr.layout.nodeOff ∧
      litOff.toNat = prob.hdr.layout.litOff ∧
      nLit.toNat = prob.lits.size ∧
      tid.toNat < prob.nodes.size ∧
      arithSort.toNat ≤ 1 ∧
      ∀ (r : BitVec 64),
        ((r &&& 1#64) = 1#64 →
          let cv : Int := ((r >>> (1 : BitVec 64)).toNat : Int) - 0x10000000000000;
          (-0x10000000000000) < cv ∧ cv < 0x10000000000000 ∧
          (r >>> (1 : BitVec 64)).toNat < 0x20000000000000 ∧
          ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
            let _ : RealField M.R := M.realField
            if arithSort = 0#64 then
              evalIntNode prob M ρ tid.toNat = cv
            else
              evalRealNode prob M ρ tid.toNat = RealField.ofInt cv) →
        Q (r, ⟨⟩) m

/-- `sc_lin_accum_expr(prob_ptr, root_tid, scale, vmap_ptr, nv_and_sort, scratch_ptr)`:
linearly accumulates `scale * eval(root_tid)` into `acc[0 ..< n_vars]` using `1024` B worklist
scratch immediately after `acc`. -/
def scLinAccumExprSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, rootTid, scale, vmapPtr, nvAndSort, scratchPtr, ⟨⟩⟩ m Q _ =>
    let nVars := nvAndSort.toNat % 2 ^ 32
    let arithSort := nvAndSort.toNat / 2 ^ 32
    ∃ (prob : SundanceProb) (probBytes vmapBytes : List UInt8)
      (accWs : List (BitVec 64)) (R : Mem 64 → Prop),
      (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
        array (t := i64) scratchPtr accWs ⋆
        region (scratchPtr + BitVec.ofNat 64 (8 * nVars)) 1024 ⋆ R) m ∧
      decodeProbBytes? probBytes = some prob ∧ ProbDagWf prob ∧ ProbTyped prob ∧
      0 < nVars ∧ nVars ≤ 4097 ∧ arithSort ≤ 1 ∧
      vmapBytes.length = 4 * (1 + nVars) ∧
      accWs.length = nVars ∧
      rootTid.toNat < prob.nodes.size ∧
      (∃ rn : NodeRec, prob.nodes[rootTid.toNat]? = some rn ∧
        ∃ rsr : SortRec, prob.sorts[rn.sortId.toNat]? = some rsr ∧
          ArithSortKindOk arithSort rsr.kind) ∧
      (∀ v, 1 ≤ v → v < nVars →
        let vt := (rd32Bs vmapBytes (4 * (1 + v))).toNat
        vt < prob.nodes.size ∧
        ∃ vn : NodeRec, prob.nodes[vt]? = some vn ∧
        ∃ vsr : SortRec, prob.sorts[vn.sortId.toNat]? = some vsr ∧
          ArithSortKindOk arithSort vsr.kind) ∧
      (∀ v < nVars, -0x10000000000000 < (accWs.getD v 0#64).toInt ∧
        (accWs.getD v 0#64).toInt < 0x10000000000000) ∧
      ∀ (rc : BitVec 64) (accWs' : List (BitVec 64)) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        accWs'.length = nVars →
        (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
          array (t := i64) scratchPtr accWs' ⋆
          region (scratchPtr + BitVec.ofNat 64 (8 * nVars)) 1024 ⋆ R) m' →
        (rc = 1#64 →
          (∀ v < nVars, -0x10000000000000 < (accWs'.getD v 0#64).toInt ∧
            (accWs'.getD v 0#64).toInt < 0x10000000000000) ∧
          let vmap := vmapListFromBytes vmapBytes nVars
          ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
            let _ : RealField M.R := M.realField
            if arithSort = 0 then
              evalLinAcc (mkLfkIntCtx prob M ρ vmap nVars) (accWs'.map BitVec.toInt) nVars =
                evalLinAcc (mkLfkIntCtx prob M ρ vmap nVars) (accWs.map BitVec.toInt) nVars +
                scale.toInt • evalIntNode prob M ρ rootTid.toNat
            else
              evalLinAcc (mkLfkRealCtx prob M ρ vmap nVars) (accWs'.map BitVec.toInt) nVars =
                evalLinAcc (mkLfkRealCtx prob M ρ vmap nVars) (accWs.map BitVec.toInt) nVars +
                scale.toInt • evalRealNode prob M ρ rootTid.toNat) →
        Q (rc, ⟨⟩) m'

/-- `sc_match_lfk_atom(prob_ptr, atom_tid, neg_and_sort, vmap_ptr, hyp_ptr, scratch_ptr)`:
matches a DAG arithmetic comparison `atom_tid` (optionally negated) against an `LFK1` hypothesis
at `hyp_ptr`. -/
def scMatchLfkAtomSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, atomTid, negAndSort, vmapPtr, hypPtr, scratchPtr, ⟨⟩⟩ m Q _ =>
    let neg := negAndSort.toNat % 2
    let arithSort := (negAndSort.toNat / 2) % 2
    let nVars := negAndSort.toNat / 2 ^ 32
    ∃ (prob : SundanceProb) (probBytes vmapBytes hypBytes : List UInt8)
      (h : Linarith.LinHyp) (R : Mem 64 → Prop),
      (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ bytes hypPtr hypBytes ⋆
        region scratchPtr (8 * nVars + 1024) ⋆ R) m ∧
      decodeProbBytes? probBytes = some prob ∧ ProbDagWf prob ∧ ProbTyped prob ∧
      0 < nVars ∧ nVars ≤ 4097 ∧
      vmapBytes.length = 4 * (1 + nVars) ∧
      8 ≤ hypBytes.length ∧ hypBytes.length < 2 ^ 60 ∧
      hypBytes.length = 8 * (1 + 2 * (((rd64Bs hypBytes 0).toNat / 256) % 2 ^ 24)) ∧
      (rd64Bs hypBytes 0).toNat / 256 < 2 ^ 24 ∧
      linHypFromBytes hypBytes = some h ∧
      atomTid.toNat < prob.nodes.size ∧
      (∀ v, 1 ≤ v → v < nVars →
        let vt := (rd32Bs vmapBytes (4 * (1 + v))).toNat
        vt < prob.nodes.size ∧
        ∃ vn : NodeRec, prob.nodes[vt]? = some vn ∧
        ∃ vsr : SortRec, prob.sorts[vn.sortId.toNat]? = some vsr ∧
          ArithSortKindOk arithSort vsr.kind) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ bytes hypPtr hypBytes ⋆
          region scratchPtr (8 * nVars + 1024) ⋆ R) m' →
        (rc = 1#64 →
          let vmap := vmapListFromBytes vmapBytes nVars
          ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
            let _ : RealField M.R := M.realField
            (if neg = 0 then evalBoolNode (probToDag prob) M ρ (UInt32.ofNat atomTid.toNat)
             else ¬ evalBoolNode (probToDag prob) M ρ (UInt32.ofNat atomTid.toNat)) →
            if arithSort = 0 then
              Linarith.LinHyp.holds (mkLfkIntCtx prob M ρ vmap nVars) h
            else
              Linarith.LinHyp.holds (mkLfkRealCtx prob M ρ vmap nVars) h) →
        Q (rc, ⟨⟩) m'

/-- `sc_justify_lfk_hyp(state_ptr, soff, vmap_ptr, nv_and_sort, hyp_ptr, scratch_ptr)`:
justifies an `LFK1` hypothesis (or synthesized `ORD1` edge) from constant tautology, proven
premises, or negated conclusion disjuncts, using `certPrefix = certBytes.take auxOff` so both
`vmap` and `hyp` sit cleanly outside `certPrefix`. -/
def scJustifyLfkHypSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨statePtr, soff, vmapPtr, nvAndSort, hypPtr, scratchPtr, ⟨⟩⟩ m Q _ =>
    let nVars := nvAndSort.toNat % 2 ^ 32
    let arithSort := nvAndSort.toNat / 2 ^ 32
    ∃ (st : SundanceStateView) (prob : SundanceProb) (cert : SundanceCert)
      (probBytes certBytes vmapBytes hypBytes : List UInt8)
      (factTerms : List (BitVec 32))
      (stepIdx : Nat) (step : DecodedStep) (h : Linarith.LinHyp) (R : Mem 64 → Prop),
      statePtr = st.workPtr ∧
      decodeProbBytes? probBytes = some prob ∧ ProbDagWf prob ∧ ProbTyped prob ∧
      decodeCertBytes? certBytes = some cert ∧ CertDagWf prob cert ∧
      st.nProbNodes.toNat = prob.nodes.size ∧
      st.curStep.toNat = stepIdx ∧ cert.steps[stepIdx]? = some step ∧
      step.hdr.concl.toNat < prob.nodes.size ∧
      factTerms.length = cert.steps.size ∧
      soff.toNat = cert.hdr.layout.stepOff +
        4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx ∧
      0 < nVars ∧ nVars ≤ 4097 ∧ arithSort ≤ 1 ∧
      vmapBytes.length = 4 * (1 + nVars) ∧
      8 ≤ hypBytes.length ∧ hypBytes.length < 2 ^ 60 ∧
      hypBytes.length = 8 * (1 + 2 * (((rd64Bs hypBytes 0).toNat / 256) % 2 ^ 24)) ∧
      (rd64Bs hypBytes 0).toNat / 256 < 2 ^ 24 ∧
      linHypFromBytes hypBytes = some h ∧
      (∀ v, 1 ≤ v → v < nVars →
        let vt := (rd32Bs vmapBytes (4 * (1 + v))).toNat
        vt < prob.nodes.size ∧
        ∃ vn : NodeRec, prob.nodes[vt]? = some vn ∧
        ∃ vsr : SortRec, prob.sorts[vn.sortId.toNat]? = some vsr ∧
          ArithSortKindOk arithSort vsr.kind) ∧
      (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
        bytes vmapPtr vmapBytes ⋆ bytes hypPtr hypBytes ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        region scratchPtr (8 * nVars + 1024) ⋆ R) m ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
          bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
          bytes vmapPtr vmapBytes ⋆ bytes hypPtr hypBytes ⋆
          array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
          region scratchPtr (8 * nVars + 1024) ⋆ R) m' →
        (rc = 1#64 →
          let vmap := vmapListFromBytes vmapBytes nVars
          ∀ (M : Model (probToSig prob)), evalProb prob M →
            (∀ k < stepIdx,
              let raw := factTerms.getD k 0xFFFFFFFF#32
              raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
              evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
            ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) step.hdr.concl →
            let _ : RealField M.R := M.realField
            if arithSort = 0 then
              Linarith.LinHyp.holds (mkLfkIntCtx prob M (defaultVarEnv M) vmap nVars) h
            else
              Linarith.LinHyp.holds (mkLfkRealCtx prob M (defaultVarEnv M) vmap nVars) h) →
        Q (rc, ⟨⟩) m'

/-- `sc_validate_vmap(prob_ptr, vmap_ptr, n_vars, start_idx, arith_sort)`:
validates that every `vmap[v]` (`start_idx ≤ v < n_vars`) is an in-bounds node of sort
`arith_sort`. -/
def scValidateVmapSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, vmapPtr, nVars, startIdx, arithSort, ⟨⟩⟩ m Q _ =>
    ∃ (prob : SundanceProb) (probBytes vmapBytes : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ R) m ∧
      decodeProbBytes? probBytes = some prob ∧ ProbDagWf prob ∧
      nVars.toNat ≤ 4097 ∧ startIdx.toNat ≤ nVars.toNat ∧ arithSort.toNat ≤ 1 ∧
      vmapBytes.length = 4 * (1 + nVars.toNat) ∧
      ∀ (rc : BitVec 64), (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          ∀ v, startIdx.toNat ≤ v → v < nVars.toNat →
            let vt := (rd32Bs vmapBytes (4 * (1 + v))).toNat
            vt < prob.nodes.size ∧
            ∃ vn : NodeRec, prob.nodes[vt]? = some vn ∧
            ∃ vsr : SortRec, prob.sorts[vn.sortId.toNat]? = some vsr ∧
              ArithSortKindOk arithSort.toNat vsr.kind) →
        Q (rc, ⟨⟩) m

/-- `sc_check_ord_edges(state_ptr, soff, ord_ptr, vmap_ptr, nv_and_sort, scratch_ptr)`:
justifies every `ORD1` difference edge `u ≤ v + k` against proven premises / negated `concl`. -/
def scCheckOrdEdgesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨statePtr, soff, ordPtr, vmapPtr, nvAndSort, scratchPtr, ⟨⟩⟩ m Q _ =>
    let nVars := nvAndSort.toNat % 2 ^ 32
    let arithSort := nvAndSort.toNat / 2 ^ 32
    ∃ (st : SundanceStateView) (prob : SundanceProb) (cert : SundanceCert)
      (probBytes certBytes ordBytes vmapBytes : List UInt8)
      (factTerms : List (BitVec 32)) (ordWs : List (BitVec 64))
      (stepIdx : Nat) (step : DecodedStep) (R : Mem 64 → Prop),
      statePtr = st.workPtr ∧
      decodeProbBytes? probBytes = some prob ∧ ProbDagWf prob ∧ ProbTyped prob ∧
      decodeCertBytes? certBytes = some cert ∧ CertDagWf prob cert ∧
      st.nProbNodes.toNat = prob.nodes.size ∧
      st.curStep.toNat = stepIdx ∧ cert.steps[stepIdx]? = some step ∧
      step.hdr.concl.toNat < prob.nodes.size ∧
      factTerms.length = cert.steps.size ∧
      soff.toNat = cert.hdr.layout.stepOff +
        4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx ∧
      0 < nVars ∧ nVars ≤ 4096 ∧ arithSort ≤ 1 ∧
      vmapBytes.length = 4 * (2 + nVars) ∧
      bytesOf (t := i64) ordWs = ordBytes ∧
      ordWs.length = 2 + 2 * (ordWs.getD 1 0#64).toNat ∧
      (ordWs.getD 1 0#64).toNat ≤ 0x4000000 ∧
      (∀ v, 1 ≤ v → v < nVars + 1 →
        let vt := (rd32Bs vmapBytes (4 * (1 + v))).toNat
        vt < prob.nodes.size ∧
        ∃ vn : NodeRec, prob.nodes[vt]? = some vn ∧
        ∃ vsr : SortRec, prob.sorts[vn.sortId.toNat]? = some vsr ∧
          ArithSortKindOk arithSort vsr.kind) ∧
      (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
        bytes ordPtr ordBytes ⋆ bytes vmapPtr vmapBytes ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        region scratchPtr (8 * (nVars + 1) + 1088) ⋆ R) m ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
          bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
          bytes ordPtr ordBytes ⋆ bytes vmapPtr vmapBytes ⋆
          array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
          region scratchPtr (8 * (nVars + 1) + 1088) ⋆ R) m' →
        (rc = 1#64 →
          let vmap := vmapListFromBytes vmapBytes (nVars + 1)
          let nEdges := (ordWs.getD 1 0#64).toNat
          ∀ (M : Model (probToSig prob)), evalProb prob M →
            (∀ k < stepIdx,
              let raw := factTerms.getD k 0xFFFFFFFF#32
              raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
              evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
            ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) step.hdr.concl →
            let _ : RealField M.R := M.realField
            if arithSort = 0 then
              Linarith.orderHypsHold (mkOrdIntCtx prob M (defaultVarEnv M) vmap nVars)
                (Linarith.decodeEdges ordWs 2 nEdges)
            else
              Linarith.orderHypsHold (mkOrdRealCtx prob M (defaultVarEnv M) vmap nVars)
                (Linarith.decodeEdges ordWs 2 nEdges)) →
        Q (rc, ⟨⟩) m'

/-- `sc_match_bb_path_bound(path_ptr, depth, vmap_ptr, n_vars, hyp_ptr)`:
matches a 2-term `LFK1` `.le` bound hypothesis against the active B&B DFS split path. -/
def scMatchBbPathBoundSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨pathPtr, depth, vmapPtr, nVars, hypPtr, ⟨⟩⟩ m Q _ =>
    ∃ (prob : SundanceProb) (pathWs : List (BitVec 64))
      (vmapBytes hypBytes : List UInt8) (h : Linarith.LinHyp) (R : Mem 64 → Prop),
      (array (t := i64) pathPtr pathWs ⋆ bytes vmapPtr vmapBytes ⋆
        bytes hypPtr hypBytes ⋆ R) m ∧
      0 < nVars.toNat ∧ nVars.toNat ≤ 4096 ∧
      depth.toNat ≤ 32 ∧ 3 * depth.toNat ≤ pathWs.length ∧ pathWs.length ≤ 96 ∧
      vmapBytes.length = 4 * (1 + nVars.toNat) ∧
      8 ≤ hypBytes.length ∧ hypBytes.length < 2 ^ 60 ∧
      hypBytes.length = 8 * (1 + 2 * (((rd64Bs hypBytes 0).toNat / 256) % 2 ^ 24)) ∧
      (rd64Bs hypBytes 0).toNat / 256 < 2 ^ 24 ∧
      linHypFromBytes hypBytes = some h ∧
      ∀ (rc : BitVec 64), (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          let vmap := vmapListFromBytes vmapBytes nVars.toNat
          ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
            (∀ d < depth.toNat,
              bbPathEntryProp prob M ρ
                (pathWs.getD (3 * d) 0#64).toNat
                (pathWs.getD (3 * d + 1) 0#64).toInt
                (pathWs.getD (3 * d + 2) 0#64).toNat) →
            Linarith.LinHyp.holds (mkLfkIntCtx prob M ρ vmap nVars.toNat) h) →
        Q (rc, ⟨⟩) m

/-- `sc_check_bb_leaf(state_ptr, soff, node_ptr, path_ptr, depth, leaf_work)`:
verifies a `.leafLfk` node in `sc_check_sub_lia_bb` under the active DFS path assumptions. -/
def scCheckBbLeafSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨statePtr, soff, nodePtr, pathPtr, depth, leafWork, ⟨⟩⟩ m Q _ =>
    ∃ (st : SundanceStateView) (prob : SundanceProb) (cert : SundanceCert)
      (probBytes certBytes : List UInt8)
      (factTerms : List (BitVec 32)) (pathWs : List (BitVec 64))
      (stepIdx : Nat) (step : DecodedStep)
      (nodes : Array BbTreeNode) (idx : Nat) (nd : BbTreeNode) (leafWLen : Nat)
      (R : Mem 64 → Prop),
      statePtr = st.workPtr ∧
      decodeProbBytes? probBytes = some prob ∧ ProbDagWf prob ∧ ProbTyped prob ∧
      decodeCertBytes? certBytes = some cert ∧ CertDagWf prob cert ∧
      st.nProbNodes.toNat = prob.nodes.size ∧
      st.curStep.toNat = stepIdx ∧ cert.steps[stepIdx]? = some step ∧
      step.hdr.concl.toNat < prob.nodes.size ∧
      factTerms.length = cert.steps.size ∧
      soff.toNat = cert.hdr.layout.stepOff +
        4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx ∧
      nodes[idx]? = some nd ∧ nd.tag = .leafLfk ∧
      (∃ nodeOff : Nat, nodePtr = st.certPtr + BitVec.ofNat 64 nodeOff ∧
        nodeOff + 24 ≤ certBytes.length ∧
        (rd32Bs certBytes (nodeOff + 4)).toNat = nd.w1.toNat ∧
        (rd32Bs certBytes (nodeOff + 8)).toNat = nd.w2.toNat ∧
        (rd32Bs certBytes (nodeOff + 12)).toNat = nd.w3.toNat ∧
        (rd32Bs certBytes (nodeOff + 16)).toNat = nd.w4.toNat) ∧
      depth.toNat ≤ 32 ∧ 3 * depth.toNat ≤ pathWs.length ∧ pathWs.length ≤ 96 ∧
      leafWork + BitVec.ofNat 64 leafWLen = st.workPtr + st.subWorkOff + st.subWorkLen ∧
      leafWLen ≤ st.subWorkLen.toNat ∧ st.subWorkLen.toNat < 2 ^ 32 ∧
      (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes st.certPtr certBytes ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        array (t := i64) pathPtr pathWs ⋆
        region leafWork leafWLen ⋆ R) m ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
          bytes st.certPtr certBytes ⋆
          array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
          array (t := i64) pathPtr pathWs ⋆
          region leafWork leafWLen ⋆ R) m' →
        (rc = 1#64 →
          ∀ (M : Model (probToSig prob)), evalProb prob M →
            (∀ k < stepIdx,
              let raw := factTerms.getD k 0xFFFFFFFF#32
              raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
              evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
            ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) step.hdr.concl →
            BbTreeValid (probToDag prob) M (defaultVarEnv M) nodes idx
              ((List.range depth.toNat).reverse.map fun d =>
                bbPathEntryProp prob M (defaultVarEnv M)
                  (pathWs.getD (3 * d) 0#64).toNat
                  (pathWs.getD (3 * d + 1) 0#64).toInt
                  (pathWs.getD (3 * d + 2) 0#64).toNat)) →
        Q (rc, ⟨⟩) m'

end -- @[expose] public section

public section

theorem scEqMatchesSpec_xfree : scEqMatchesSpec.XFree := fun _ _ _ _ _ h => h
theorem scLitJustifiesEqSpec_xfree : scLitJustifiesEqSpec.XFree := fun _ _ _ _ _ h => h
theorem scJustifyEqSpec_xfree : scJustifyEqSpec.XFree := fun _ _ _ _ _ h => h
theorem scLinMulI64Spec_xfree : scLinMulI64Spec.XFree := fun _ _ _ _ _ h => h
theorem scLinReadConstSpec_xfree : scLinReadConstSpec.XFree := fun _ _ _ _ _ h => h
theorem scLinAccumExprSpec_xfree : scLinAccumExprSpec.XFree := fun _ _ _ _ _ h => h
theorem scMatchLfkAtomSpec_xfree : scMatchLfkAtomSpec.XFree := fun _ _ _ _ _ h => h
theorem scJustifyLfkHypSpec_xfree : scJustifyLfkHypSpec.XFree := fun _ _ _ _ _ h => h
theorem scValidateVmapSpec_xfree : scValidateVmapSpec.XFree := fun _ _ _ _ _ h => h
theorem scCheckOrdEdgesSpec_xfree : scCheckOrdEdgesSpec.XFree := fun _ _ _ _ _ h => h
theorem scMatchBbPathBoundSpec_xfree : scMatchBbPathBoundSpec.XFree := fun _ _ _ _ _ h => h
theorem scCheckBbLeafSpec_xfree : scCheckBbLeafSpec.XFree := fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Sundance.Proofs.Lib
