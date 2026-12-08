/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Proofs.Lib.WireCert
public import LeanQbe.T.Examples.Sundance.Proofs.Lib.DagEval

/-!
# Helper `Spec` Contracts for `Check/Validate.lean` (`HelperSpecsValidate`)

`XFree`, `noExit = true` FrameCalc contracts for all 17 private helper functions in
`Sundance/Check/Validate.lean` (`sc_align8` through `sc_check_prob_typed`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Proofs.Lib

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec

@[expose] public section

/-- `sc_align8(n)`: exact 8-byte alignment `((n + 7) >>> 3) <<< 3`. -/
def scAlign8Spec : Spec [i64] [i64] :=
  fun ⟨n, ⟨⟩⟩ m Q _ => Q (scAlign8Bv n, ⟨⟩) m

/-- `sc_rd32(buf_ptr, off)`: alignment-safe little-endian `u32` read from `bytes bufPtr bs`. -/
def scRd32Spec : Spec [i64, i64] [i64] :=
  fun ⟨bufPtr, off, ⟨⟩⟩ m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      (bytes bufPtr bs ⋆ R) m ∧
      off.toNat + 4 ≤ bs.length ∧ bs.length < 2 ^ 60 ∧
      Q (rd32Bv64 bs off.toNat, ⟨⟩) m

/-- `sc_rd64(buf_ptr, off)`: alignment-safe little-endian `u64` read from `bytes bufPtr bs`. -/
def scRd64Spec : Spec [i64, i64] [i64] :=
  fun ⟨bufPtr, off, ⟨⟩⟩ m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      (bytes bufPtr bs ⋆ R) m ∧
      off.toNat + 8 ≤ bs.length ∧ bs.length < 2 ^ 60 ∧
      Q (rd64Bv64 bs off.toNat, ⟨⟩) m

/-- `sc_is_valid_node_op(op)`: returns `1` iff `scValidNodeOp op.toNat = true`. -/
def scIsValidNodeOpSpec : Spec [i64] [i64] :=
  fun ⟨op, ⟨⟩⟩ m Q _ =>
    Q (if scValidNodeOp op.toNat then 1#64 else 0#64, ⟨⟩) m

/-- `sc_is_valid_step_op(opc)`: returns `1` iff `scValidStepOp opc.toNat = true`. -/
def scIsValidStepOpSpec : Spec [i64] [i64] :=
  fun ⟨opc, ⟨⟩⟩ m Q _ =>
    Q (if scValidStepOp opc.toNat then 1#64 else 0#64, ⟨⟩) m

/-- `sc_prob_section_off(prob_ptr, sec_id)`: returns the 8B-aligned byte offset of `PROB` section
`sec_id` (`0..8`) from the 64-byte `PROB` header. -/
def scProbSectionOffSpec : Spec [i64, i64] [i64] :=
  fun ⟨probPtr, secId, ⟨⟩⟩ m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr bs ⋆ R) m ∧
      64 ≤ bs.length ∧ bs.length < 2 ^ 60 ∧
      let h := probHdrFromBs bs
      Q (BitVec.ofNat 64 (probSecOff h.layout secId.toNat), ⟨⟩) m

/-- `sc_cert_section_off(cert_ptr, sec_id)`: returns the 8B-aligned byte offset of `CERT` section
`sec_id` (`0..7`) from the 64-byte `CERT` header. -/
def scCertSectionOffSpec : Spec [i64, i64] [i64] :=
  fun ⟨certPtr, secId, ⟨⟩⟩ m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      (bytes certPtr bs ⋆ R) m ∧
      64 ≤ bs.length ∧ bs.length < 2 ^ 60 ∧
      let h := certHdrFromBs bs
      Q (BitVec.ofNat 64 (certSecOff h.layout secId.toNat), ⟨⟩) m

/-- `sc_find_step_off(cert_ptr, step_off, step_words, target_idx)`: locates byte offset of step
`target_idx` in `CERT.STEP`, returning `0` on framing error or exact `step_off + 4 * pos`
matching `cert.steps[target_idx]` when `decodeCertBytes?` succeeded. -/
def scFindStepOffSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨certPtr, stepOff, stepWords, targetIdx, ⟨⟩⟩ m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      (bytes certPtr bs ⋆ R) m ∧
      stepOff.toNat + 4 * stepWords.toNat ≤ bs.length ∧
      stepWords.toNat < 2 ^ 32 ∧ bs.length < 2 ^ 60 ∧
      ∀ (r : BitVec 64),
        (r ≠ 0#64 →
          ∃ pos : Nat,
            pos = stepWordOff bs stepOff.toNat targetIdx.toNat ∧
            pos + 4 ≤ stepWords.toNat ∧
            r = BitVec.ofNat 64 (stepOff.toNat + 4 * pos)) →
        Q (r, ⟨⟩) m

/-- `sc_validate_sorts(buf_ptr, sort_off, base_idx, n_sorts)`: validates `n_sorts` topological
16-byte `SortRec` records starting at `base_idx`. -/
def scValidateSortsSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨bufPtr, sortOff, baseIdx, nSorts, ⟨⟩⟩ m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      (bytes bufPtr bs ⋆ R) m ∧
      sortOff.toNat + 16 * nSorts.toNat ≤ bs.length ∧
      baseIdx.toNat + nSorts.toNat < 2 ^ 32 ∧ bs.length < 2 ^ 60 ∧
      ∀ (rc : BitVec 64), (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          ∀ i < nSorts.toNat,
            let roff := sortOff.toNat + 16 * i
            let gid := baseIdx.toNat + i
            (rd32Bs bs roff).toNat = gid ∧
            (rd32Bs bs (roff + 4)).toNat ≤ 9 ∧
            ((rd32Bs bs (roff + 4)).toNat = 3 → 0 < (rd32Bs bs (roff + 8)).toNat) ∧
            ((rd32Bs bs (roff + 4)).toNat = 4 →
              (rd32Bs bs (roff + 8)).toNat < gid ∧ (rd32Bs bs (roff + 12)).toNat < gid) ∧
            ((rd32Bs bs (roff + 4)).toNat = 6 → (rd32Bs bs (roff + 8)).toNat < gid)) →
        Q (rc, ⟨⟩) m

/-- `sc_validate_syms(buf_ptr, sym_off, n_syms)`: validates `SymKind ≤ 3` for all `n_syms`. -/
def scValidateSymsSpec : Spec [i64, i64, i64] [i64] :=
  fun ⟨bufPtr, symOff, nSyms, ⟨⟩⟩ m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      (bytes bufPtr bs ⋆ R) m ∧
      symOff.toNat + 16 * nSyms.toNat ≤ bs.length ∧ bs.length < 2 ^ 60 ∧
      ∀ (rc : BitVec 64), (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          ∀ i < nSyms.toNat, (rd32Bs bs (symOff.toNat + 16 * i + 4)).toNat % 256 ≤ 3) →
        Q (rc, ⟨⟩) m

/-- `sc_validate_ids_lt(buf_ptr, off, count, bound)`: checks `rd32(off + 4*i) < bound` for all
`i < count`. -/
def scValidateIdsLtSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨bufPtr, off, count, bound, ⟨⟩⟩ m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      (bytes bufPtr bs ⋆ R) m ∧
      off.toNat + 4 * count.toNat ≤ bs.length ∧ bs.length < 2 ^ 60 ∧
      ∀ (rc : BitVec 64), (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          ∀ i < count.toNat, (rd32Bs bs (off.toNat + 4 * i)).toNat < bound.toNat) →
        Q (rc, ⟨⟩) m

/-- `sc_validate_prob_nodes(prob_ptr, node_off, pool_off, n_sorts, n_nodes, n_pool)`:
validates `ProbNodesWireValid` for all `n_nodes`. -/
def scValidateProbNodesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, nodeOff, poolOff, nSorts, nNodes, nPool, ⟨⟩⟩ m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr bs ⋆ R) m ∧
      nodeOff.toNat + 16 * nNodes.toNat ≤ bs.length ∧
      poolOff.toNat + 4 * nPool.toNat ≤ bs.length ∧
      nSorts.toNat ≤ 0x4000000 ∧ nNodes.toNat ≤ 0x4000000 ∧ nPool.toNat ≤ 0x4000000 ∧
      bs.length < 2 ^ 60 ∧
      ∀ (rc : BitVec 64), (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          ProbNodesWireValid bs nodeOff.toNat poolOff.toNat
            nSorts.toNat nNodes.toNat nPool.toNat) →
        Q (rc, ⟨⟩) m

/-- `sc_validate_dt(prob_ptr, dt_off, n_dt)`: validates exact framing of `PROB.DT` so
`decodeDtTable?` succeeds. -/
def scValidateDtSpec : Spec [i64, i64, i64] [i64] :=
  fun ⟨probPtr, dtOff, nDt, ⟨⟩⟩ m Q _ =>
    ∃ (bs : List UInt8) (dtWs : Array UInt32) (R : Mem 64 → Prop),
      (bytes probPtr bs ⋆ R) m ∧
      dtOff.toNat + 4 * nDt.toNat ≤ bs.length ∧
      nDt.toNat ≤ 0x4000000 ∧ bs.length < 2 ^ 60 ∧
      decodeU32Array? bs dtOff.toNat nDt.toNat = some dtWs ∧
      ∀ (rc : BitVec 64), (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 → ∃ dts, decodeDtTable? dtWs = some dts) →
        Q (rc, ⟨⟩) m

/-- `sc_validate_cert_nodes(prob_ptr, cert_ptr, n_pnodes, n_ppool, total_sorts)`:
validates `CertNodesWireValid` for `CERT.NODEX`. -/
def scValidateCertNodesSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, certPtr, nPNodes, nPPool, totSorts, ⟨⟩⟩ m Q _ =>
    ∃ (probBs certBs : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr probBs ⋆ bytes certPtr certBs ⋆ R) m ∧
      64 ≤ probBs.length ∧ 64 ≤ certBs.length ∧
      probBs.length < 2 ^ 60 ∧ certBs.length < 2 ^ 60 ∧
      let ph := probHdrFromBs probBs
      let ch := certHdrFromBs certBs
      ch.nNodesX.toNat ≤ 0x4000000 ∧ ch.nPoolX.toNat ≤ 0x4000000 ∧
      ph.layout.poolOff + 4 * nPPool.toNat ≤ probBs.length ∧
      ch.layout.nodeXOff + 16 * ch.nNodesX.toNat ≤ certBs.length ∧
      ch.layout.poolXOff + 4 * ch.nPoolX.toNat ≤ certBs.length ∧
      nPNodes.toNat ≤ 0x4000000 ∧ nPPool.toNat ≤ 0x4000000 ∧ totSorts.toNat ≤ 0x8000000 ∧
      ∀ (rc : BitVec 64), (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          CertNodesWireValid probBs certBs
            ch.layout.nodeXOff ch.layout.poolXOff ph.layout.poolOff
            nPNodes.toNat nPPool.toNat ch.nNodesX.toNat ch.nPoolX.toNat totSorts.toNat) →
        Q (rc, ⟨⟩) m

/-- `sc_validate_steps(cert_ptr, step_off, step_words, n_steps, total_nodes)`:
validates exact `CERT.STEP` framing, recognized `StepOp`, in-bounds `concl`, and `< s` premises. -/
def scValidateStepsSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨certPtr, stepOff, stepWords, nSteps, totNodes, ⟨⟩⟩ m Q _ =>
    ∃ (bs : List UInt8) (stepWs : Array UInt32) (R : Mem 64 → Prop),
      (bytes certPtr bs ⋆ R) m ∧
      stepOff.toNat + 4 * stepWords.toNat ≤ bs.length ∧
      stepWords.toNat ≤ 0x4000000 ∧ nSteps.toNat ≤ 0x4000000 ∧
      totNodes.toNat ≤ 0x8000000 ∧ bs.length < 2 ^ 60 ∧
      decodeU32Array? bs stepOff.toNat stepWords.toNat = some stepWs ∧
      ∀ (rc : BitVec 64), (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 → StepsValidFrom stepWs totNodes.toNat nSteps.toNat 0 0) →
        Q (rc, ⟨⟩) m

/-- `sc_check_node_typed_one(prob_ptr, i, sort_off, sym_off, node_off, pool_off)`:
establishes `ProbNodeTyped prob i.toNat` on `rc = 1`. -/
def scCheckNodeTypedOneSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, i, sortOff, symOff, nodeOff, poolOff, ⟨⟩⟩ m Q _ =>
    ∃ (prob : SundanceProb) (probBytes : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr probBytes ⋆ R) m ∧
      decodeProbBytes? probBytes = some prob ∧ ProbDagWf prob ∧
      i.toNat < prob.nodes.size ∧
      sortOff.toNat = prob.hdr.layout.sortOff ∧
      symOff.toNat = prob.hdr.layout.symOff ∧
      nodeOff.toNat = prob.hdr.layout.nodeOff ∧
      poolOff.toNat = prob.hdr.layout.poolOff ∧
      ∀ (rc : BitVec 64), (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 → ProbNodeTyped prob i.toNat) →
        Q (rc, ⟨⟩) m

/-- `sc_check_prob_typed(prob_ptr, upto)`: establishes `ProbTypedUpTo prob upto.toNat` on `rc = 1`.
-/
def scCheckProbTypedSpec : Spec [i64, i64] [i64] :=
  fun ⟨probPtr, upto, ⟨⟩⟩ m Q _ =>
    ∃ (prob : SundanceProb) (probBytes : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr probBytes ⋆ R) m ∧
      decodeProbBytes? probBytes = some prob ∧ ProbDagWf prob ∧
      ∀ (rc : BitVec 64), (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 → ProbTypedUpTo prob upto.toNat) →
        Q (rc, ⟨⟩) m

end -- @[expose] public section

public section

theorem scAlign8Spec_xfree : scAlign8Spec.XFree := fun _ _ _ _ _ h => h
theorem scRd32Spec_xfree : scRd32Spec.XFree := fun _ _ _ _ _ h => h
theorem scRd64Spec_xfree : scRd64Spec.XFree := fun _ _ _ _ _ h => h
theorem scIsValidNodeOpSpec_xfree : scIsValidNodeOpSpec.XFree := fun _ _ _ _ _ h => h
theorem scIsValidStepOpSpec_xfree : scIsValidStepOpSpec.XFree := fun _ _ _ _ _ h => h
theorem scProbSectionOffSpec_xfree : scProbSectionOffSpec.XFree := fun _ _ _ _ _ h => h
theorem scCertSectionOffSpec_xfree : scCertSectionOffSpec.XFree := fun _ _ _ _ _ h => h
theorem scFindStepOffSpec_xfree : scFindStepOffSpec.XFree := fun _ _ _ _ _ h => h
theorem scValidateSortsSpec_xfree : scValidateSortsSpec.XFree := fun _ _ _ _ _ h => h
theorem scValidateSymsSpec_xfree : scValidateSymsSpec.XFree := fun _ _ _ _ _ h => h
theorem scValidateIdsLtSpec_xfree : scValidateIdsLtSpec.XFree := fun _ _ _ _ _ h => h
theorem scValidateProbNodesSpec_xfree : scValidateProbNodesSpec.XFree := fun _ _ _ _ _ h => h
theorem scValidateDtSpec_xfree : scValidateDtSpec.XFree := fun _ _ _ _ _ h => h
theorem scValidateCertNodesSpec_xfree : scValidateCertNodesSpec.XFree := fun _ _ _ _ _ h => h
theorem scValidateStepsSpec_xfree : scValidateStepsSpec.XFree := fun _ _ _ _ _ h => h
theorem scCheckNodeTypedOneSpec_xfree : scCheckNodeTypedOneSpec.XFree := fun _ _ _ _ _ h => h
theorem scCheckProbTypedSpec_xfree : scCheckProbTypedSpec.XFree := fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Sundance.Proofs.Lib
