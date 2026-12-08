/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Proofs.Lib.WireCert
public import LeanQbe.T.Examples.Sundance.Proofs.Lib.SubBvpLratBridges
public import LeanQbe.T.Examples.GrindCheckers.BvPoly.Program

/-!
# Helper `Spec` Contracts for `Check/SubBvpLrat.lean` (`HelperSpecsSubBvpLrat`)

`XFree`, `noExit = true` FrameCalc contracts for all 16 private helper functions in
`Sundance/Check/SubBvpLrat.lean`:
- 10 `BVP1` (64-bit) polynomial helpers (`sc_bv_read_monom` through `sc_bv_justify_goal`)
- 6 ASCII DIMACS / LRAT helpers (`sc_lrat_is_ws` through `sc_lrat_formula_entails_cl`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Proofs.Lib

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Spec.Check
open LeanQbe.T.Examples.GrindCheckers
open LeanQbe.T.Examples.GrindCheckers.BvPoly
open LeanQbe.T.Examples.LratBytes

@[expose] public section

/-- Extract `vmap : List UInt32` (`0 ..< nVars`, stored at `vmap[1 + v]`) from `vmapBytes`. -/
def bvVmapFromBytes (vmapBytes : List UInt8) (nVars : Nat) : List UInt32 :=
  (List.range nVars).map fun v => rd32Bs vmapBytes (4 * (1 + v))

/-- Predicate asserting every variable in `vmap[0 ..< nVars]` is a valid `.bv w` DAG node. -/
def BvVmapValid (prob : SundanceProb) (vmapBytes : List UInt8) (nVars w : Nat) : Prop :=
  nVars ≤ 16 ∧ vmapBytes.length = 4 * (1 + nVars) ∧
  ∀ v < nVars,
    let vt := (rd32Bs vmapBytes (4 * (1 + v))).toNat
    vt < prob.nodes.size ∧
    ∃ vn : NodeRec, prob.nodes[vt]? = some vn ∧
    ∃ vsr : SortRec, prob.sorts[vn.sortId.toNat]? = some vsr ∧
      vsr.kind = .bv ∧ vsr.a.toNat = w

/-- Predicate asserting `tid` is a valid `.bv w` DAG node in `prob`. -/
def NodeHasBvWidth (prob : SundanceProb) (tid w : Nat) : Prop :=
  tid < prob.nodes.size ∧
  ∃ n : NodeRec, prob.nodes[tid]? = some n ∧
  ∃ sr : SortRec, prob.sorts[n.sortId.toNat]? = some sr ∧
    sr.kind = .bv ∧ sr.a.toNat = w

/-- Pairwise-distinct `varId`s in `litMap`. -/
def LitMapVarsUnique (litMap : Array LitMapEntry) : Prop :=
  ∀ a b, a < b → b < litMap.size →
    ∀ ea eb, litMap[a]? = some ea → litMap[b]? = some eb → ea.varId ≠ eb.varId

/-! ## 1. `BVP1` (64-Bit) Helper Contracts -/

/-- `sc_bv_read_monom(prob_ptr, root_tid, vmap_ptr, n_vars, stk_ptr, out_ptr)`:
parses a multiplicative monomial expression into `out[0..2] = (coeff, m0, m1)`. -/
def scBvReadMonomSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, rootTid, vmapPtr, nVars, stkPtr, outPtr, ⟨⟩⟩ m Q _ =>
    ∃ (prob : SundanceProb) (probBytes vmapBytes : List UInt8)
      (w : Nat) (o0 o1 o2 : BitVec 64) (R : Mem 64 → Prop),
      (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
        region stkPtr 256 ⋆ array (t := i64) outPtr [o0, o1, o2] ⋆ R) m ∧
      decodeProbBytes? probBytes = some prob ∧ ProbDagWf prob ∧ ProbTyped prob ∧
      ValidWidth w ∧
      BvVmapValid prob vmapBytes nVars.toNat w ∧
      NodeHasBvWidth prob rootTid.toNat w ∧
      ∀ (rc : BitVec 64) (c m0 m1 : BitVec 64) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
          region stkPtr 256 ⋆ array (t := i64) outPtr [c, m0, m1] ⋆ R) m' →
        (rc = 1#64 →
          monomValid m0 m1 ∧
          let vmap := bvVmapFromBytes vmapBytes nVars.toNat
          ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
            evalTerm (mkBvPolyEnv prob M ρ w vmap) ⟨c, m0, m1⟩ =
              evalBvNode prob M ρ w rootTid.toNat) →
        Q (rc, ⟨⟩) m'

/-- `sc_bv_accum_expr(prob_ptr, root_tid, sign, vmap_ptr, nv_and_cap, scratch_ptr)`:
accumulates `sign * evalBvNode root_tid` as sparse SoA monomial terms into `scratch_ptr + 1024`. -/
def scBvAccumExprSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, rootTid, sign, vmapPtr, nvAndCap, scratchPtr, ⟨⟩⟩ m Q _ =>
    let nVars := nvAndCap.toNat % 2 ^ 32
    let cap := nvAndCap.toNat / 2 ^ 32
    ∃ (prob : SundanceProb) (probBytes vmapBytes : List UInt8)
      (w : Nat) (t0 t1 t2 accLen : BitVec 64) (soaWs : List (BitVec 64)) (R : Mem 64 → Prop),
      (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
        region scratchPtr 768 ⋆
        array (t := i64) (scratchPtr + 768#64) [t0, t1, t2, accLen] ⋆
        region (scratchPtr + 800#64) 224 ⋆
        array (t := i64) (scratchPtr + 1024#64) soaWs ⋆ R) m ∧
      decodeProbBytes? probBytes = some prob ∧ ProbDagWf prob ∧ ProbTyped prob ∧
      ValidWidth w ∧ BvVmapValid prob vmapBytes nVars w ∧
      NodeHasBvWidth prob rootTid.toNat w ∧
      0 < cap ∧ cap < 2 ^ 30 ∧ soaWs.length = 3 * cap ∧ accLen.toNat ≤ cap ∧
      ∀ (r t0' t1' t2' accLen' : BitVec 64) (soaWs' : List (BitVec 64)) (m' : Mem 64),
        soaWs'.length = 3 * cap →
        (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
          region scratchPtr 768 ⋆
          array (t := i64) (scratchPtr + 768#64) [t0', t1', t2', accLen'] ⋆
          region (scratchPtr + 800#64) 224 ⋆
          array (t := i64) (scratchPtr + 1024#64) soaWs' ⋆ R) m' →
        (r ≠ 0xFFFFFFFFFFFFFFFF#64 →
          r = accLen' ∧ accLen.toNat ≤ r.toNat ∧ r.toNat ≤ cap ∧
          let vmap := bvVmapFromBytes vmapBytes nVars
          ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
            let env := mkBvPolyEnv prob M ρ w vmap
            evalPoly env (termsSlice soaWs' cap 0 r.toNat) =
              evalPoly env (termsSlice soaWs cap 0 accLen.toNat) +
              sign.truncate w * evalBvNode prob M ρ w rootTid.toNat) →
        Q (r, ⟨⟩) m'

/-- `sc_bv_neg_poly_acc(poly_ptr, soa_ptr, cap, acc_len)`:
appends negated terms of `poly` onto the SoA accumulator `soa_ptr[acc_len ..)`. -/
def scBvNegPolyAccSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨polyPtr, soaPtr, cap, accLen, ⟨⟩⟩ m Q _ =>
    ∃ (polyBytes : List UInt8) (polyWs soaWs : List (BitVec 64))
      (poly : List BvTerm) (R : Mem 64 → Prop),
      (bytes polyPtr polyBytes ⋆ array (t := i64) soaPtr soaWs ⋆ R) m ∧
      bytesOf (t := i64) polyWs = polyBytes ∧
      parsePolyAt polyWs 0 = some (poly, polyWs.length) ∧
      polyBytes.length < 2 ^ 60 ∧
      0 < cap.toNat ∧ cap.toNat < 2 ^ 30 ∧
      soaWs.length = 3 * cap.toNat ∧ accLen.toNat ≤ cap.toNat ∧
      ∀ (r : BitVec 64) (soaWs' : List (BitVec 64)) (m' : Mem 64),
        soaWs'.length = 3 * cap.toNat →
        (bytes polyPtr polyBytes ⋆ array (t := i64) soaPtr soaWs' ⋆ R) m' →
        (r ≠ 0xFFFFFFFFFFFFFFFF#64 →
          accLen.toNat ≤ r.toNat ∧ r.toNat ≤ cap.toNat ∧
          ∀ (w : Nat) (_hw : w ≤ 64) (env : Nat → BitVec w),
            evalPoly env (termsSlice soaWs' cap.toNat 0 r.toNat) =
              evalPoly env (termsSlice soaWs cap.toNat 0 accLen.toNat) - evalPoly env poly) →
        Q (r, ⟨⟩) m'

/-- `sc_bv_check_poly_match(state_ptr, tid, vmap_ptr, nv_and_w, poly_ptr)`:
verifies `evalBvNode w tid = evalPoly env poly`. -/
def scBvCheckPolyMatchSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨statePtr, tid, vmapPtr, nvAndW, polyPtr, ⟨⟩⟩ m Q _ =>
    let nVars := nvAndW.toNat % 256
    let w := (nvAndW.toNat / 256) % 256
    ∃ (st : SundanceStateView) (prob : SundanceProb)
      (probBytes vmapBytes polyBytes : List UInt8) (polyWs : List (BitVec 64))
      (poly : List BvTerm) (R : Mem 64 → Prop),
      statePtr = st.workPtr ∧
      decodeProbBytes? probBytes = some prob ∧ ProbDagWf prob ∧ ProbTyped prob ∧
      ValidWidth w ∧ BvVmapValid prob vmapBytes nVars w ∧
      NodeHasBvWidth prob tid.toNat w ∧
      bytesOf (t := i64) polyWs = polyBytes ∧
      parsePolyAt polyWs 0 = some (poly, polyWs.length) ∧
      polyBytes.length < 2 ^ 60 ∧ st.subWorkLen.toNat < 2 ^ 32 ∧
      (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes vmapPtr vmapBytes ⋆ bytes polyPtr polyBytes ⋆
        region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
          bytes vmapPtr vmapBytes ⋆ bytes polyPtr polyBytes ⋆
          region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m' →
        (rc = 1#64 →
          let vmap := bvVmapFromBytes vmapBytes nVars
          ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
            evalBvNode prob M ρ w tid.toNat =
              evalPoly (mkBvPolyEnv prob M ρ w vmap) poly) →
        Q (rc, ⟨⟩) m'

/-- `sc_bv_check_diff_eq(state_ptr, t1_t2, vmap_ptr, nv_and_w, poly_ptr)`:
verifies `evalBvNode w t1 - evalBvNode w t2 = evalPoly env poly`. -/
def scBvCheckDiffEqSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨statePtr, t1t2, vmapPtr, nvAndW, polyPtr, ⟨⟩⟩ m Q _ =>
    let t1 := t1t2.toNat % 2 ^ 32
    let t2 := t1t2.toNat / 2 ^ 32
    let nVars := nvAndW.toNat % 256
    let w := (nvAndW.toNat / 256) % 256
    ∃ (st : SundanceStateView) (prob : SundanceProb)
      (probBytes vmapBytes polyBytes : List UInt8) (polyWs : List (BitVec 64))
      (poly : List BvTerm) (R : Mem 64 → Prop),
      statePtr = st.workPtr ∧
      decodeProbBytes? probBytes = some prob ∧ ProbDagWf prob ∧ ProbTyped prob ∧
      ValidWidth w ∧ BvVmapValid prob vmapBytes nVars w ∧
      NodeHasBvWidth prob t1 w ∧ NodeHasBvWidth prob t2 w ∧
      bytesOf (t := i64) polyWs = polyBytes ∧
      parsePolyAt polyWs 0 = some (poly, polyWs.length) ∧
      polyBytes.length < 2 ^ 60 ∧ st.subWorkLen.toNat < 2 ^ 32 ∧
      (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes vmapPtr vmapBytes ⋆ bytes polyPtr polyBytes ⋆
        region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
          bytes vmapPtr vmapBytes ⋆ bytes polyPtr polyBytes ⋆
          region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m' →
        (rc = 1#64 →
          let vmap := bvVmapFromBytes vmapBytes nVars
          ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
            evalBvNode prob M ρ w t1 - evalBvNode prob M ρ w t2 =
              evalPoly (mkBvPolyEnv prob M ρ w vmap) poly) →
        Q (rc, ⟨⟩) m'

/-- `sc_bv_lit_matches_hyp(state_ptr, tid, is_neg_in_concl, vmap_ptr, nv_and_w, poly_ptr)`:
matches a DAG equality/disequality literal against hypothesis polynomial `poly = 0`. -/
def scBvLitMatchesHypSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨statePtr, tid, isNeg, vmapPtr, nvAndW, polyPtr, ⟨⟩⟩ m Q _ =>
    let nVars := nvAndW.toNat % 256
    let w := (nvAndW.toNat / 256) % 256
    ∃ (st : SundanceStateView) (prob : SundanceProb)
      (probBytes vmapBytes polyBytes : List UInt8) (polyWs : List (BitVec 64))
      (poly : List BvTerm) (R : Mem 64 → Prop),
      statePtr = st.workPtr ∧
      decodeProbBytes? probBytes = some prob ∧ ProbDagWf prob ∧ ProbTyped prob ∧
      ValidWidth w ∧ BvVmapValid prob vmapBytes nVars w ∧
      tid.toNat < prob.nodes.size ∧ isNeg.toNat ≤ 1 ∧
      bytesOf (t := i64) polyWs = polyBytes ∧
      parsePolyAt polyWs 0 = some (poly, polyWs.length) ∧
      polyBytes.length < 2 ^ 60 ∧ st.subWorkLen.toNat < 2 ^ 32 ∧
      (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes vmapPtr vmapBytes ⋆ bytes polyPtr polyBytes ⋆
        region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
          bytes vmapPtr vmapBytes ⋆ bytes polyPtr polyBytes ⋆
          region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m' →
        (rc = 1#64 →
          let vmap := bvVmapFromBytes vmapBytes nVars
          ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
            (if isNeg = 0#64 then evalBoolNode (probToDag prob) M ρ (UInt32.ofNat tid.toNat)
             else ¬ evalBoolNode (probToDag prob) M ρ (UInt32.ofNat tid.toNat)) →
            evalPoly (mkBvPolyEnv prob M ρ w vmap) poly = 0#w) →
        Q (rc, ⟨⟩) m'

/-- `sc_bv_justify_hyp(state_ptr, soff, vmap_ptr, nv_and_w, poly_ptr)`:
justifies a `BVP1` ideal hypothesis `poly = 0` from proven premises or negated `concl`. -/
def scBvJustifyHypSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨statePtr, soff, vmapPtr, nvAndW, polyPtr, ⟨⟩⟩ m Q _ =>
    let nVars := nvAndW.toNat % 256
    let w := (nvAndW.toNat / 256) % 256
    ∃ (st : SundanceStateView) (prob : SundanceProb) (cert : SundanceCert)
      (probBytes certBytes vmapBytes polyBytes : List UInt8)
      (factTerms : List (BitVec 32)) (polyWs : List (BitVec 64))
      (stepIdx : Nat) (step : DecodedStep) (poly : List BvTerm) (R : Mem 64 → Prop),
      statePtr = st.workPtr ∧
      decodeProbBytes? probBytes = some prob ∧ ProbDagWf prob ∧ ProbTyped prob ∧
      decodeCertBytes? certBytes = some cert ∧ CertDagWf prob cert ∧
      st.nProbNodes.toNat = prob.nodes.size ∧
      st.curStep.toNat = stepIdx ∧ cert.steps[stepIdx]? = some step ∧
      step.hdr.concl.toNat < prob.nodes.size ∧
      factTerms.length = cert.steps.size ∧
      soff.toNat = cert.hdr.layout.stepOff +
        4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx ∧
      ValidWidth w ∧ BvVmapValid prob vmapBytes nVars w ∧
      bytesOf (t := i64) polyWs = polyBytes ∧
      parsePolyAt polyWs 0 = some (poly, polyWs.length) ∧
      polyBytes.length < 2 ^ 60 ∧ st.subWorkLen.toNat < 2 ^ 32 ∧
      (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
        bytes vmapPtr vmapBytes ⋆ bytes polyPtr polyBytes ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
          bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
          bytes vmapPtr vmapBytes ⋆ bytes polyPtr polyBytes ⋆
          array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
          region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m' →
        (rc = 1#64 →
          let vmap := bvVmapFromBytes vmapBytes nVars
          ∀ (M : Model (probToSig prob)), evalProb prob M →
            (∀ k < stepIdx,
              let raw := factTerms.getD k 0xFFFFFFFF#32
              raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
              evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
            ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) step.hdr.concl →
            evalPoly (mkBvPolyEnv prob M (defaultVarEnv M) w vmap) poly = 0#w) →
        Q (rc, ⟨⟩) m'

/-- `sc_bv_check_sop(state_ptr, tid, vmap_ptr, nv_and_w, bp_ptr, pos_and_cnt)`:
verifies `evalBvNode w tid = evalSop env pairs` for `cnt` product pairs starting at `start_w`. -/
def scBvCheckSopSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨statePtr, tid, vmapPtr, nvAndW, bpPtr, posAndCnt, ⟨⟩⟩ m Q _ =>
    let nVars := nvAndW.toNat % 256
    let w := (nvAndW.toNat / 256) % 256
    let startW := posAndCnt.toNat % 2 ^ 32
    let cnt := posAndCnt.toNat / 2 ^ 32
    ∃ (st : SundanceStateView) (prob : SundanceProb)
      (probBytes vmapBytes bpBytes : List UInt8) (bpWs : List (BitVec 64))
      (pairs : List (List BvTerm × List BvTerm)) (endW : Nat) (R : Mem 64 → Prop),
      statePtr = st.workPtr ∧
      decodeProbBytes? probBytes = some prob ∧ ProbDagWf prob ∧ ProbTyped prob ∧
      ValidWidth w ∧ BvVmapValid prob vmapBytes nVars w ∧
      NodeHasBvWidth prob tid.toNat w ∧
      bytesOf (t := i64) bpWs = bpBytes ∧ bpWs.length < 2 ^ 30 ∧
      parsePairsAt bpWs cnt startW = some (pairs, endW) ∧
      st.subWorkLen.toNat < 2 ^ 32 ∧
      (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
        region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
          bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
          region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m' →
        (rc = 1#64 →
          let vmap := bvVmapFromBytes vmapBytes nVars
          ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
            evalBvNode prob M ρ w tid.toNat =
              evalSop (mkBvPolyEnv prob M ρ w vmap) pairs) →
        Q (rc, ⟨⟩) m'

/-- `sc_bv_match_goal_lit(state_ptr, tid, is_prem_neg, vmap_ptr, nv_and_w, bp_ptr)`:
matches a Mode-0 `BVP1` equality goal against a DAG literal. -/
def scBvMatchGoalLitSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨statePtr, tid, isPremNeg, vmapPtr, nvAndW, bpPtr, ⟨⟩⟩ m Q _ =>
    let nVars := nvAndW.toNat % 256
    let w := (nvAndW.toNat / 256) % 256
    ∃ (st : SundanceStateView) (prob : SundanceProb)
      (probBytes vmapBytes bpBytes : List UInt8) (bpWs : List (BitVec 64))
      (bp : BvPolyProb) (R : Mem 64 → Prop),
      statePtr = st.workPtr ∧
      decodeProbBytes? probBytes = some prob ∧ ProbDagWf prob ∧ ProbTyped prob ∧
      ValidWidth w ∧ bp.width = w ∧ BvVmapValid prob vmapBytes nVars w ∧
      tid.toNat < prob.nodes.size ∧ isPremNeg.toNat ≤ 1 ∧
      bytesOf (t := i64) bpWs = bpBytes ∧ bpWs.length < 2 ^ 30 ∧
      parseProbWords bpWs = some bp ∧
      st.subWorkLen.toNat < 2 ^ 32 ∧
      (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
        region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
          bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
          region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m' →
        (rc = 1#64 →
          let vmap := bvVmapFromBytes vmapBytes nVars
          ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
            (if isPremNeg = 0#64 then ¬ evalBoolNode (probToDag prob) M ρ (UInt32.ofNat tid.toNat)
             else evalBoolNode (probToDag prob) M ρ (UInt32.ofNat tid.toNat)) →
            evalSop (mkBvPolyEnv prob M ρ bp.width vmap) bp.lhsProds ≠
              evalSop (mkBvPolyEnv prob M ρ bp.width vmap) bp.rhsProds) →
        Q (rc, ⟨⟩) m'

/-- `sc_bv_justify_goal(state_ptr, soff, vmap_ptr, nv_and_w, bp_ptr)`:
justifies a Mode-0 `BVP1` equality goal from a disequality premise or positive conclusion
disjunct. -/
def scBvJustifyGoalSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨statePtr, soff, vmapPtr, nvAndW, bpPtr, ⟨⟩⟩ m Q _ =>
    let nVars := nvAndW.toNat % 256
    let w := (nvAndW.toNat / 256) % 256
    ∃ (st : SundanceStateView) (prob : SundanceProb) (cert : SundanceCert)
      (probBytes certBytes vmapBytes bpBytes : List UInt8)
      (factTerms : List (BitVec 32)) (bpWs : List (BitVec 64))
      (stepIdx : Nat) (step : DecodedStep) (bp : BvPolyProb) (R : Mem 64 → Prop),
      statePtr = st.workPtr ∧
      decodeProbBytes? probBytes = some prob ∧ ProbDagWf prob ∧ ProbTyped prob ∧
      decodeCertBytes? certBytes = some cert ∧ CertDagWf prob cert ∧
      st.nProbNodes.toNat = prob.nodes.size ∧
      st.curStep.toNat = stepIdx ∧ cert.steps[stepIdx]? = some step ∧
      step.hdr.concl.toNat < prob.nodes.size ∧
      factTerms.length = cert.steps.size ∧
      soff.toNat = cert.hdr.layout.stepOff +
        4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx ∧
      ValidWidth w ∧ bp.width = w ∧ BvVmapValid prob vmapBytes nVars w ∧
      bytesOf (t := i64) bpWs = bpBytes ∧ bpWs.length < 2 ^ 30 ∧
      parseProbWords bpWs = some bp ∧
      st.subWorkLen.toNat < 2 ^ 32 ∧
      (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
        bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
          bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
          bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
          array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
          region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m' →
        (rc = 1#64 →
          let vmap := bvVmapFromBytes vmapBytes nVars
          ∀ (M : Model (probToSig prob)), evalProb prob M →
            (∀ k < stepIdx,
              let raw := factTerms.getD k 0xFFFFFFFF#32
              raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
              evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
            ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) step.hdr.concl →
            evalSop (mkBvPolyEnv prob M (defaultVarEnv M) bp.width vmap) bp.lhsProds ≠
              evalSop (mkBvPolyEnv prob M (defaultVarEnv M) bp.width vmap) bp.rhsProds) →
        Q (rc, ⟨⟩) m'

/-! ## 2. ASCII DIMACS & LRAT Helper Contracts -/

/-- `sc_lrat_is_ws(b)`: exact match to `isDimacsWs` for byte values. -/
def scLratIsWsSpec : Spec [i64] [i64] :=
  fun ⟨b, ⟨⟩⟩ m Q _ =>
    Q (if b.toNat = 32 ∨ (9 ≤ b.toNat ∧ b.toNat ≤ 13) then 1#64 else 0#64, ⟨⟩) m

/-- `sc_lrat_skip_ws_comments(ptr, end)`: exact match to `LratBytes.skipWsComments`. -/
def scLratSkipWsCommentsSpec : Spec [i64, i64] [i64] :=
  fun ⟨ptr, endPtr, ⟨⟩⟩ m Q _ =>
    ∃ (basePtr : BitVec 64) (bs : List UInt8) (i : Nat) (R : Mem 64 → Prop),
      (bytes basePtr bs ⋆ R) m ∧
      basePtr.toNat + bs.length < 2 ^ 64 ∧ i ≤ bs.length ∧
      ptr = basePtr + BitVec.ofNat 64 i ∧
      endPtr = basePtr + BitVec.ofNat 64 bs.length ∧
      ∀ (j : Nat), i ≤ j → j ≤ bs.length →
        bs.drop j = skipWsComments (bs.drop i) →
        Q (basePtr + BitVec.ofNat 64 j, ⟨⟩) m

/-- `sc_lrat_parse_nat(ptr, end, out_ptr)`: exact match to `LratBytes.parseNat`. -/
def scLratParseNatSpec : Spec [i64, i64, i64] [i64] :=
  fun ⟨ptr, endPtr, outPtr, ⟨⟩⟩ m Q _ =>
    ∃ (basePtr : BitVec 64) (bs : List UInt8) (i : Nat)
      (o0 o1 : BitVec 64) (R : Mem 64 → Prop),
      (bytes basePtr bs ⋆ array (t := i64) outPtr [o0, o1] ⋆ R) m ∧
      basePtr.toNat + bs.length < 2 ^ 64 ∧ i ≤ bs.length ∧
      ptr = basePtr + BitVec.ofNat 64 i ∧
      endPtr = basePtr + BitVec.ofNat 64 bs.length ∧
      ∀ (rc o0' o1' : BitVec 64) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        (bytes basePtr bs ⋆ array (t := i64) outPtr [o0', o1'] ⋆ R) m' →
        (rc = 1#64 →
          ∃ (v j : Nat), i < j ∧ j ≤ bs.length ∧ v < dimacsBound ∧
            o0' = BitVec.ofNat 64 v ∧ o1' = basePtr + BitVec.ofNat 64 j ∧
            parseNat (bs.drop i) = some (v, bs.drop j)) →
        Q (rc, ⟨⟩) m'

/-- `sc_lrat_parse_clause(ptr, end, mv, cl_buf, cl_cap, out_ptr)`: exact match to
`LratBytes.parseClause`. -/
def scLratParseClauseSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨ptr, endPtr, mv, clBuf, clCap, outPtr, ⟨⟩⟩ m Q _ =>
    ∃ (basePtr : BitVec 64) (bs : List UInt8) (i : Nat)
      (clWs : List (BitVec 64)) (o0 o1 : BitVec 64) (R : Mem 64 → Prop),
      (bytes basePtr bs ⋆ array (t := i64) clBuf clWs ⋆
        array (t := i64) outPtr [o0, o1] ⋆ R) m ∧
      basePtr.toNat + bs.length < 2 ^ 64 ∧ i ≤ bs.length ∧
      ptr = basePtr + BitVec.ofNat 64 i ∧
      endPtr = basePtr + BitVec.ofNat 64 bs.length ∧
      clCap.toNat = clWs.length ∧ clWs.length < 2 ^ 61 ∧ mv.toNat < dimacsBound ∧
      ∀ (rc o0' o1' : BitVec 64) (clWs' : List (BitVec 64)) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        clWs'.length = clWs.length →
        (bytes basePtr bs ⋆ array (t := i64) clBuf clWs' ⋆
          array (t := i64) outPtr [o0', o1'] ⋆ R) m' →
        (rc = 1#64 →
          ∃ (n j : Nat) (cl : CNF.Clause Nat),
            i < j ∧ j ≤ bs.length ∧ n ≤ clWs'.length ∧
            o0' = BitVec.ofNat 64 n ∧ o1' = basePtr + BitVec.ofNat 64 j ∧
            parseClause mv.toNat (bs.drop i) = some (cl, bs.drop j) ∧
            cl.literals = (clWs'.take n).map decodeClCode) →
        Q (rc, ⟨⟩) m'

/-- `sc_lrat_lit_in_clause(prob_ptr, node_off, lm_ptr, n_lits, cl_info, tid)`:
checks `ClCodesMatchLit prob litMap (clWs.take nCl) tid`. -/
def scLratLitInClauseSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, nodeOff, lmPtr, nLits, clInfo, tid, ⟨⟩⟩ m Q _ =>
    ∃ (prob : SundanceProb) (probBytes lmBytes : List UInt8)
      (litMap : Array LitMapEntry)
      (clBuf nCl w2 : BitVec 64) (clWs : List (BitVec 64)) (R : Mem 64 → Prop),
      (bytes probPtr probBytes ⋆ bytes lmPtr lmBytes ⋆
        array (t := i64) clInfo [clBuf, nCl, w2] ⋆
        array (t := i64) clBuf clWs ⋆ R) m ∧
      decodeProbBytes? probBytes = some prob ∧ ProbDagWf prob ∧
      nodeOff.toNat = prob.hdr.layout.nodeOff ∧ tid.toNat < prob.nodes.size ∧
      lmBytes.length = 8 * nLits.toNat ∧ nLits.toNat ≤ 0x4000000 ∧
      decodeLitMap? lmBytes 0 nLits.toNat = some litMap ∧
      LitMapVarsUnique litMap ∧
      nCl.toNat ≤ clWs.length ∧ clWs.length < 2 ^ 61 ∧
      ∀ (rc : BitVec 64), (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 → ClCodesMatchLit prob litMap (clWs.take nCl.toNat) (UInt32.ofNat tid.toNat)) →
        Q (rc, ⟨⟩) m

/-- `sc_lrat_formula_entails_cl(prob_ptr, node_off, pool_off, lm_ptr, n_lits_and_info, tid)`:
checks that `evalBoolNode tid` entails the decoded DIMACS clause `cl` under `litMap`. -/
def scLratFormulaEntailsClSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, nodeOff, poolOff, lmPtr, infoPtr, tid, ⟨⟩⟩ m Q _ =>
    ∃ (prob : SundanceProb) (probBytes lmBytes : List UInt8)
      (litMap : Array LitMapEntry)
      (clBuf nCl nLits : BitVec 64) (clWs : List (BitVec 64)) (R : Mem 64 → Prop),
      (bytes probPtr probBytes ⋆ bytes lmPtr lmBytes ⋆
        array (t := i64) infoPtr [clBuf, nCl, nLits] ⋆
        array (t := i64) clBuf clWs ⋆ R) m ∧
      decodeProbBytes? probBytes = some prob ∧ ProbDagWf prob ∧
      nodeOff.toNat = prob.hdr.layout.nodeOff ∧
      poolOff.toNat = prob.hdr.layout.poolOff ∧
      tid.toNat < prob.nodes.size ∧
      lmBytes.length = 8 * nLits.toNat ∧ nLits.toNat ≤ 0x4000000 ∧
      decodeLitMap? lmBytes 0 nLits.toNat = some litMap ∧
      LitMapVarsUnique litMap ∧
      nCl.toNat ≤ clWs.length ∧ clWs.length < 2 ^ 61 ∧
      ∀ (rc : BitVec 64), (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          ∀ (cert : SundanceCert), CertDagWf prob cert →
            ∀ (M : Model (dagToSig (extendDag prob cert))) (ρ : VarEnv M) (cl : CNF.Clause Nat),
              cl.literals = (clWs.take nCl.toNat).map decodeClCode →
              evalBoolNode (extendDag prob cert) M ρ (UInt32.ofNat tid.toNat) →
              ∃ l ∈ cl.literals, dimacsLitHolds (extendDag prob cert) M ρ litMap l) →
        Q (rc, ⟨⟩) m

end -- @[expose] public section

public section

theorem scBvReadMonomSpec_xfree : scBvReadMonomSpec.XFree := fun _ _ _ _ _ h => h
theorem scBvAccumExprSpec_xfree : scBvAccumExprSpec.XFree := fun _ _ _ _ _ h => h
theorem scBvNegPolyAccSpec_xfree : scBvNegPolyAccSpec.XFree := fun _ _ _ _ _ h => h
theorem scBvCheckPolyMatchSpec_xfree : scBvCheckPolyMatchSpec.XFree := fun _ _ _ _ _ h => h
theorem scBvCheckDiffEqSpec_xfree : scBvCheckDiffEqSpec.XFree := fun _ _ _ _ _ h => h
theorem scBvLitMatchesHypSpec_xfree : scBvLitMatchesHypSpec.XFree := fun _ _ _ _ _ h => h
theorem scBvJustifyHypSpec_xfree : scBvJustifyHypSpec.XFree := fun _ _ _ _ _ h => h
theorem scBvCheckSopSpec_xfree : scBvCheckSopSpec.XFree := fun _ _ _ _ _ h => h
theorem scBvMatchGoalLitSpec_xfree : scBvMatchGoalLitSpec.XFree := fun _ _ _ _ _ h => h
theorem scBvJustifyGoalSpec_xfree : scBvJustifyGoalSpec.XFree := fun _ _ _ _ _ h => h
theorem scLratIsWsSpec_xfree : scLratIsWsSpec.XFree := fun _ _ _ _ _ h => h
theorem scLratSkipWsCommentsSpec_xfree : scLratSkipWsCommentsSpec.XFree := fun _ _ _ _ _ h => h
theorem scLratParseNatSpec_xfree : scLratParseNatSpec.XFree := fun _ _ _ _ _ h => h
theorem scLratParseClauseSpec_xfree : scLratParseClauseSpec.XFree := fun _ _ _ _ _ h => h
theorem scLratLitInClauseSpec_xfree : scLratLitInClauseSpec.XFree := fun _ _ _ _ _ h => h
theorem scLratFormulaEntailsClSpec_xfree : scLratFormulaEntailsClSpec.XFree := fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Sundance.Proofs.Lib
