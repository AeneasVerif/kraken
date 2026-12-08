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

/-- All constructor and selector symbol IDs declared across `prob.dts`. -/
def allDtSyms (prob : SundanceProb) : List Nat :=
  prob.dts.toList.flatMap fun dw =>
    dw.ctors.toList.flatMap fun cw =>
      cw.ctorSym.toNat :: cw.selSyms.toList.map UInt32.toNat

/-- `sc_validate_syms(buf_ptr, sym_off, n_syms, n_pool)`: validates `SymKind ≤ 3` and
`argPoolOff + arity ≤ n_pool` for all `n_syms`. -/
def scValidateSymsSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨bufPtr, symOff, nSyms, nPool, ⟨⟩⟩ m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      (bytes bufPtr bs ⋆ R) m ∧
      symOff.toNat + 16 * nSyms.toNat ≤ bs.length ∧
      nPool.toNat ≤ 0x4000000 ∧ bs.length < 2 ^ 60 ∧
      ∀ (rc : BitVec 64), (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          ∀ i < nSyms.toNat,
            (rd32Bs bs (symOff.toNat + 16 * i + 4)).toNat % 256 ≤ 3 ∧
            (rd32Bs bs (symOff.toNat + 16 * i + 12)).toNat +
              (rd32Bs bs (symOff.toNat + 16 * i + 4)).toNat / 256 ≤ nPool.toNat) →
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

/-- `sc_dt_has_dtid(prob_ptr, sort_off, dt_off, n_dt, want_dtid)`: returns 1-based index of the
first `DtDeclWire` in `prob.dts` whose sort is `.dt want_dtid`, or `0` if none exists. -/
def scDtHasDtidSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, sortOff, dtOff, nDt, wantDtid, ⟨⟩⟩ m Q _ =>
    ∃ (prob : SundanceProb) (probBytes : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr probBytes ⋆ R) m ∧
      decodeProbBytes? probBytes = some prob ∧
      sortOff.toNat = prob.hdr.layout.sortOff ∧
      dtOff.toNat = prob.hdr.layout.dtOff ∧
      nDt.toNat = prob.dtRaw.size ∧
      ∀ (r : BitVec 64),
        (r = 0#64 →
          ∀ dw ∈ prob.dts.toList, ∀ sr, prob.sorts[dw.sortId.toNat]? = some sr →
            sr.kind = .dt → sr.a.toNat ≠ wantDtid.toNat) →
        (r ≠ 0#64 →
          ∃ d < prob.dts.size, r.toNat = d + 1 ∧
            ∃ dw sr, prob.dts[d]? = some dw ∧ prob.sorts[dw.sortId.toNat]? = some sr ∧
              sr.kind = .dt ∧ sr.a.toNat = wantDtid.toNat ∧
            ∀ j < d, ∀ dw' sr', prob.dts[j]? = some dw' →
              prob.sorts[dw'.sortId.toNat]? = some sr' →
              sr'.kind = .dt → sr'.a.toNat ≠ wantDtid.toNat) →
        Q (r, ⟨⟩) m

/-- `sc_dt_sym_count(prob_ptr, dt_off, n_dt, target_sym)`: counts occurrences of `target_sym` in
`allDtSyms prob` (saturated at `2`). -/
def scDtSymCountSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, dtOff, nDt, targetSym, ⟨⟩⟩ m Q _ =>
    ∃ (prob : SundanceProb) (probBytes : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr probBytes ⋆ R) m ∧
      decodeProbBytes? probBytes = some prob ∧
      dtOff.toNat = prob.hdr.layout.dtOff ∧
      nDt.toNat = prob.dtRaw.size ∧
      ∀ (cnt : BitVec 64),
        (cnt = 1#64 → (allDtSyms prob).count targetSym.toNat = 1) →
        Q (cnt, ⟨⟩) m

/-- `sc_dt_validate_ctor(prob_ptr, dt_off, dsid, cpos)`: checks `validateDtCtorSorts?` and
symbol uniqueness for the constructor record at word offset `cpos` of `PROB.DT`. -/
def scDtValidateCtorSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, dtOff, dsid, cpos, ⟨⟩⟩ m Q _ =>
    ∃ (prob : SundanceProb) (probBytes : List UInt8) (sr : SortRec) (cw : DtCtorWire)
      (R : Mem 64 → Prop),
      (bytes probPtr probBytes ⋆ R) m ∧
      decodeProbBytes? probBytes = some prob ∧ DagWf (probToDag prob) ∧
      dtOff.toNat = prob.hdr.layout.dtOff ∧
      prob.sorts[dsid.toNat]? = some sr ∧ sr.kind = .dt ∧
      cpos.toNat + 2 + cw.selSyms.size ≤ prob.dtRaw.size ∧
      prob.dtRaw[cpos.toNat]? = some cw.ctorSym ∧
      prob.dtRaw[cpos.toNat + 1]? = some (UInt32.ofNat cw.selSyms.size) ∧
      (∀ j < cw.selSyms.size, prob.dtRaw[cpos.toNat + 2 + j]? = cw.selSyms[j]?) ∧
      ∀ (rc : BitVec 64), (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          (∃ argSorts,
            validateDtCtorSorts? prob (UInt32.ofNat dsid.toNat) sr.a.toNat cw = some argSorts) ∧
          (allDtSyms prob).count cw.ctorSym.toNat = 1 ∧
          (∀ sel ∈ cw.selSyms.toList, (allDtSyms prob).count sel.toNat = 1)) →
        Q (rc, ⟨⟩) m

/-- `sc_dt_sort_inhab(prob_ptr, sort_off, dt_off, n_dt, sid, inhab_mask)`: returns `1` only if
`resolveSort prob.sorts sid` is inhabited under `(declared, inhab)`. -/
def scDtSortInhabSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, sortOff, dtOff, nDt, sid, inhabMask, ⟨⟩⟩ m Q _ =>
    ∃ (prob : SundanceProb) (probBytes : List UInt8) (declared inhab : List Nat)
      (R : Mem 64 → Prop),
      (bytes probPtr probBytes ⋆ R) m ∧
      decodeProbBytes? probBytes = some prob ∧ DagWf (probToDag prob) ∧
      sortOff.toNat = prob.hdr.layout.sortOff ∧
      dtOff.toNat = prob.hdr.layout.dtOff ∧
      nDt.toNat = prob.dtRaw.size ∧
      sid.toNat < prob.sorts.size ∧ prob.dts.size ≤ 64 ∧
      (∀ d < prob.dts.size, ∀ dw sr, prob.dts[d]? = some dw →
        prob.sorts[dw.sortId.toNat]? = some sr → sr.kind = .dt → sr.a.toNat ∈ declared) ∧
      (∀ d < prob.dts.size, ((inhabMask >>> BitVec.ofNat 64 d) &&& 1#64) = 1#64 →
        ∃ dw sr, prob.dts[d]? = some dw ∧ prob.sorts[dw.sortId.toNat]? = some sr ∧
          sr.kind = .dt ∧ sr.a.toNat ∈ inhab) ∧
      ∀ (rc : BitVec 64), (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          ∀ σ, resolveSort prob.sorts sid.toNat = some σ →
            sortInhabitedWith declared inhab σ = true) →
        Q (rc, ⟨⟩) m

/-- `sc_dt_ctor_inhab(prob_ptr, sort_off, dt_off, n_dt, csym, inhab_mask)`: returns `1` only if
every argument sort of constructor `csym` is inhabited under `(declared, inhab)`. -/
def scDtCtorInhabSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, sortOff, dtOff, nDt, csym, inhabMask, ⟨⟩⟩ m Q _ =>
    ∃ (prob : SundanceProb) (probBytes : List UInt8) (sym : SymRec) (declared inhab : List Nat)
      (R : Mem 64 → Prop),
      (bytes probPtr probBytes ⋆ R) m ∧
      decodeProbBytes? probBytes = some prob ∧ DagWf (probToDag prob) ∧
      sortOff.toNat = prob.hdr.layout.sortOff ∧
      dtOff.toNat = prob.hdr.layout.dtOff ∧
      nDt.toNat = prob.dtRaw.size ∧
      prob.syms[csym.toNat]? = some sym ∧
      sym.argPoolOff.toNat + sym.arity.toNat ≤ prob.pool.size ∧
      (∀ j < sym.arity.toNat, ∃ asid, prob.pool[sym.argPoolOff.toNat + j]? = some asid ∧
        asid.toNat < prob.sorts.size) ∧
      prob.dts.size ≤ 64 ∧
      (∀ d < prob.dts.size, ∀ dw sr, prob.dts[d]? = some dw →
        prob.sorts[dw.sortId.toNat]? = some sr → sr.kind = .dt → sr.a.toNat ∈ declared) ∧
      (∀ d < prob.dts.size, ((inhabMask >>> BitVec.ofNat 64 d) &&& 1#64) = 1#64 →
        ∃ dw sr, prob.dts[d]? = some dw ∧ prob.sorts[dw.sortId.toNat]? = some sr ∧
          sr.kind = .dt ∧ sr.a.toNat ∈ inhab) ∧
      ∀ (rc : BitVec 64), (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          ∀ argSorts,
            resolveSortList prob.sorts prob.pool sym.argPoolOff.toNat sym.arity.toNat =
              some argSorts →
            argSorts.all (sortInhabitedWith declared inhab) = true) →
        Q (rc, ⟨⟩) m

/-- `sc_validate_dt_decls(prob_ptr)`: establishes `DtDeclsWf prob` on `rc = 1`. -/
def scValidateDtDeclsSpec : Spec [i64] [i64] :=
  fun ⟨probPtr, ⟨⟩⟩ m Q _ =>
    ∃ (prob : SundanceProb) (probBytes : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr probBytes ⋆ R) m ∧
      decodeProbBytes? probBytes = some prob ∧ DagWf (probToDag prob) ∧
      ∀ (rc : BitVec 64), (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 → DtDeclsWf prob) →
        Q (rc, ⟨⟩) m

/-- `sc_validate_prob_ext_closed(prob_ptr)`: establishes `ProbExtClosed prob` on `rc = 1`. -/
def scValidateProbExtClosedSpec : Spec [i64] [i64] :=
  fun ⟨probPtr, ⟨⟩⟩ m Q _ =>
    ∃ (prob : SundanceProb) (probBytes : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr probBytes ⋆ R) m ∧
      decodeProbBytes? probBytes = some prob ∧
      ∀ (rc : BitVec 64), (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 → ProbExtClosed prob) →
        Q (rc, ⟨⟩) m

/-- `sc_validate_cert_nodes(cert_ptr, n_pnodes, total_sorts)`:
validates `CertNodesWireValid` for `CERT.NODEX` using 0-based `CERT.POOLX` / `CERT.LITX`. -/
def scValidateCertNodesSpec : Spec [i64, i64, i64] [i64] :=
  fun ⟨certPtr, nPNodes, totSorts, ⟨⟩⟩ m Q _ =>
    ∃ (certBs : List UInt8) (R : Mem 64 → Prop),
      (bytes certPtr certBs ⋆ R) m ∧
      64 ≤ certBs.length ∧ certBs.length < 2 ^ 60 ∧
      let ch := certHdrFromBs certBs
      ch.nNodesX.toNat ≤ 0x4000000 ∧ ch.nPoolX.toNat ≤ 0x4000000 ∧
      ch.nLitX.toNat ≤ 0x4000000 ∧
      ch.layout.nodeXOff + 16 * ch.nNodesX.toNat ≤ certBs.length ∧
      ch.layout.poolXOff + 4 * ch.nPoolX.toNat ≤ certBs.length ∧
      nPNodes.toNat ≤ 0x4000000 ∧ totSorts.toNat ≤ 0x8000000 ∧
      ∀ (rc : BitVec 64), (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          CertNodesWireValid certBs ch.layout.nodeXOff ch.layout.poolXOff
            nPNodes.toNat ch.nNodesX.toNat ch.nPoolX.toNat ch.nLitX.toNat totSorts.toNat) →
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

/-- `sc_check_lit_typed(prob_ptr, a0, a1, op, rkind)`: checks literal slice bounds and canonical
encoding (`intPos`, non-zero `intNeg`, `bvLit`, canonical `realLit`). -/
def scCheckLitTypedSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, a0, a1, op, rkind, ⟨⟩⟩ m Q _ =>
    ∃ (prob : SundanceProb) (probBytes : List UInt8) (sr : SortRec) (R : Mem 64 → Prop),
      (bytes probPtr probBytes ⋆ R) m ∧
      decodeProbBytes? probBytes = some prob ∧
      a0.toNat < 2 ^ 32 ∧ a1.toNat < 2 ^ 32 ∧ op.toNat < 2 ^ 16 ∧
      rkind.toNat = sr.kind.toUInt32.toNat ∧
      ∀ (rc : BitVec 64), (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          a0.toNat + a1.toNat ≤ prob.lits.size ∧
          ((UInt16.ofNat op.toNat = NodeOp.intPos.toUInt16 ∧ sr.kind = .int) ∨
           (UInt16.ofNat op.toNat = NodeOp.intNeg.toUInt16 ∧ sr.kind = .int ∧
              0 < decodeLimbsNat prob.lits a0.toNat a1.toNat) ∨
           (UInt16.ofNat op.toNat = NodeOp.bvLit.toUInt16 ∧ sr.kind = .bv) ∨
           (UInt16.ofNat op.toNat = NodeOp.realLit.toUInt16 ∧ sr.kind = .real ∧
              (limbsToRat?
                (prob.lits.extract a0.toNat (a0.toNat + a1.toNat)).toList).isSome = true))) →
        Q (rc, ⟨⟩) m

/-- `sc_check_binder_pool(prob_ptr, sym_off, node_off, pool_off, a0, nv)`: checks that all `nv`
entries at `pool[a0 ..< a0 + nv]` are `.symRef` `.varSym` `NodeId`s. -/
def scCheckBinderPoolSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, symOff, nodeOff, poolOff, a0, nv, ⟨⟩⟩ m Q _ =>
    ∃ (prob : SundanceProb) (probBytes : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr probBytes ⋆ R) m ∧
      decodeProbBytes? probBytes = some prob ∧
      symOff.toNat = prob.hdr.layout.symOff ∧
      nodeOff.toNat = prob.hdr.layout.nodeOff ∧
      poolOff.toNat = prob.hdr.layout.poolOff ∧
      a0.toNat + nv.toNat ≤ prob.pool.size ∧
      (∀ k < nv.toNat, ∃ vtid, prob.pool[a0.toNat + k]? = some vtid ∧
        vtid.toNat < prob.nodes.size) ∧
      ∀ (rc : BitVec 64), (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          ∀ k < nv.toNat, ∃ vtid, prob.pool[a0.toNat + k]? = some vtid ∧
            ∃ vn, prob.nodes[vtid.toNat]? = some vn ∧
              vn.ar = .symRef ∧ vn.op = NodeOp.symRef.toUInt16 ∧ vn.a1 = 0 ∧
              ∃ srec, prob.syms[vn.a0.toNat]? = some srec ∧
                srec.kind = .varSym ∧ srec.arity = 0 ∧ srec.retSort = vn.sortId) →
        Q (rc, ⟨⟩) m

/-- `sc_check_dt_tester_sym(prob_ptr, sym_off, pool_off, a1)`: checks that `a1 < prob.syms.size`
and `prob.syms[a1]` has in-bounds `retSort` and arg-sort pool slice. -/
def scCheckDtTesterSymSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, symOff, poolOff, a1, ⟨⟩⟩ m Q _ =>
    ∃ (prob : SundanceProb) (probBytes : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr probBytes ⋆ R) m ∧
      decodeProbBytes? probBytes = some prob ∧
      symOff.toNat = prob.hdr.layout.symOff ∧
      poolOff.toNat = prob.hdr.layout.poolOff ∧
      ∀ (rc : BitVec 64), (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          ∃ dsym : SymRec, prob.syms[a1.toNat]? = some dsym ∧
            dsym.retSort.toNat < prob.sorts.size ∧
            dsym.argPoolOff.toNat + dsym.arity.toNat ≤ prob.pool.size ∧
            ∀ k < dsym.arity.toNat, ∃ asid, prob.pool[dsym.argPoolOff.toNat + k]? = some asid ∧
              asid.toNat < prob.sorts.size) →
        Q (rc, ⟨⟩) m

/-- `sc_read_nat_lit(prob_ptr, sort_off, node_off, lit_off, n_lit, tid)`: decodes a small
canonical `intPos` literal (`0` or 1-limb `< 2^32`) as `1 | (k << 1)` witnessing
`dagNatLitAt? (probToDag prob) tid = some k`. -/
def scReadNatLitSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, sortOff, nodeOff, litOff, nLit, tid, ⟨⟩⟩ m Q _ =>
    ∃ (prob : SundanceProb) (probBytes : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr probBytes ⋆ R) m ∧
      decodeProbBytes? probBytes = some prob ∧ ProbDagWf prob ∧
      sortOff.toNat = prob.hdr.layout.sortOff ∧
      nodeOff.toNat = prob.hdr.layout.nodeOff ∧
      litOff.toNat = prob.hdr.layout.litOff ∧
      nLit.toNat = prob.lits.size ∧
      tid.toNat < prob.nodes.size ∧
      ∀ (r : BitVec 64),
        ((r &&& 1#64) = 1#64 →
          (r >>> (1 : BitVec 64)).toNat < 2 ^ 32 ∧
          dagNatLitAt? (probToDag prob) tid.toNat = some (r >>> (1 : BitVec 64)).toNat) →
        Q (r, ⟨⟩) m

/-- `sc_check_pool_kinds_eq(prob_ptr, node_off, pool_off, a0, a1, want_kind)`: checks all `a1`
children at `pool[a0 ..< a0 + a1]` have `SortKind` matching `want_kind`. -/
def scCheckPoolKindsEqSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, nodeOff, poolOff, a0, a1, wantKind, ⟨⟩⟩ m Q _ =>
    ∃ (prob : SundanceProb) (probBytes : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr probBytes ⋆ R) m ∧
      decodeProbBytes? probBytes = some prob ∧ ProbDagWf prob ∧
      nodeOff.toNat = prob.hdr.layout.nodeOff ∧
      poolOff.toNat = prob.hdr.layout.poolOff ∧
      a0.toNat + a1.toNat ≤ prob.pool.size ∧
      (∀ k < a1.toNat, ∃ pk, prob.pool[a0.toNat + k]? = some pk ∧ pk.toNat < prob.nodes.size) ∧
      ∀ (rc : BitVec 64), (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          ∀ k < a1.toNat, ∃ pk, prob.pool[a0.toNat + k]? = some pk ∧
            ∃ ck, prob.nodes[pk.toNat]? = some ck ∧
            ∃ sk, prob.sorts[ck.sortId.toNat]? = some sk ∧
              sk.kind.toUInt32.toNat = wantKind.toNat) →
        Q (rc, ⟨⟩) m

/-- `sc_check_pool_sorts_eq(prob_ptr, node_off, pool_off, a0, a1, want_sid)`: checks all `a1`
children at `pool[a0 ..< a0 + a1]` have `sortId = want_sid`. -/
def scCheckPoolSortsEqSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, nodeOff, poolOff, a0, a1, wantSid, ⟨⟩⟩ m Q _ =>
    ∃ (prob : SundanceProb) (probBytes : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr probBytes ⋆ R) m ∧
      decodeProbBytes? probBytes = some prob ∧
      nodeOff.toNat = prob.hdr.layout.nodeOff ∧
      poolOff.toNat = prob.hdr.layout.poolOff ∧
      a0.toNat + a1.toNat ≤ prob.pool.size ∧
      (∀ k < a1.toNat, ∃ pk, prob.pool[a0.toNat + k]? = some pk ∧ pk.toNat < prob.nodes.size) ∧
      ∀ (rc : BitVec 64), (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          ∀ k < a1.toNat, ∃ pk, prob.pool[a0.toNat + k]? = some pk ∧
            ∃ ck, prob.nodes[pk.toNat]? = some ck ∧ ck.sortId.toNat = wantSid.toNat) →
        Q (rc, ⟨⟩) m

/-- `sc_check_pool_bv_concat(prob_ptr, node_off, pool_off, a0, a1, rw)`: checks all `a1`
children at `pool[a0 ..< a0 + a1]` have `.bv` sorts whose widths sum to `rw`. -/
def scCheckPoolBvConcatSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, nodeOff, poolOff, a0, a1, rw, ⟨⟩⟩ m Q _ =>
    ∃ (prob : SundanceProb) (probBytes : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr probBytes ⋆ R) m ∧
      decodeProbBytes? probBytes = some prob ∧ ProbDagWf prob ∧
      nodeOff.toNat = prob.hdr.layout.nodeOff ∧
      poolOff.toNat = prob.hdr.layout.poolOff ∧
      a0.toNat + a1.toNat ≤ prob.pool.size ∧ rw.toNat < 2 ^ 32 ∧
      (∀ k < a1.toNat, ∃ pk, prob.pool[a0.toNat + k]? = some pk ∧ pk.toNat < prob.nodes.size) ∧
      ∀ (rc : BitVec 64), (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          (∀ k < a1.toNat, ∃ pk, prob.pool[a0.toNat + k]? = some pk ∧
            ∃ ck, prob.nodes[pk.toNat]? = some ck ∧
            ∃ sk, prob.sorts[ck.sortId.toNat]? = some sk ∧ sk.kind = .bv) ∧
          poolBvWidthSum prob a0.toNat a1.toNat = rw.toNat) →
        Q (rc, ⟨⟩) m

/-- `sc_check_inline1_typed`: establishes `ProbInline1Typed prob n sr` on `rc = 1`. -/
def scCheckInline1TypedSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, i, sortOff, symOff, nodeOff, poolOff, ⟨⟩⟩ m Q _ =>
    ∃ (prob : SundanceProb) (probBytes : List UInt8) (n : NodeRec) (sr : SortRec)
      (R : Mem 64 → Prop),
      (bytes probPtr probBytes ⋆ R) m ∧
      decodeProbBytes? probBytes = some prob ∧ ProbDagWf prob ∧
      i.toNat < prob.nodes.size ∧
      prob.nodes[i.toNat]? = some n ∧ n.ar = .inline1 ∧
      prob.sorts[n.sortId.toNat]? = some sr ∧
      sortOff.toNat = prob.hdr.layout.sortOff ∧
      symOff.toNat = prob.hdr.layout.symOff ∧
      nodeOff.toNat = prob.hdr.layout.nodeOff ∧
      poolOff.toNat = prob.hdr.layout.poolOff ∧
      ∀ (rc : BitVec 64), (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 → ProbInline1Typed prob n sr) →
        Q (rc, ⟨⟩) m

/-- `sc_check_inline2_typed`: establishes `ProbInline2Typed prob n sr` on `rc = 1`. -/
def scCheckInline2TypedSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, i, sortOff, nodeOff, ⟨⟩⟩ m Q _ =>
    ∃ (prob : SundanceProb) (probBytes : List UInt8) (n : NodeRec) (sr : SortRec)
      (R : Mem 64 → Prop),
      (bytes probPtr probBytes ⋆ R) m ∧
      decodeProbBytes? probBytes = some prob ∧ ProbDagWf prob ∧
      i.toNat < prob.nodes.size ∧
      prob.nodes[i.toNat]? = some n ∧ n.ar = .inline2 ∧
      prob.sorts[n.sortId.toNat]? = some sr ∧
      sortOff.toNat = prob.hdr.layout.sortOff ∧
      nodeOff.toNat = prob.hdr.layout.nodeOff ∧
      ∀ (rc : BitVec 64), (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 → ProbInline2Typed prob n sr) →
        Q (rc, ⟨⟩) m

/-- `sc_check_pooled_typed`: establishes `ProbPooledTyped prob n sr` on `rc = 1`. -/
def scCheckPooledTypedSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, i, sortOff, symOff, nodeOff, poolOff, ⟨⟩⟩ m Q _ =>
    ∃ (prob : SundanceProb) (probBytes : List UInt8) (n : NodeRec) (sr : SortRec)
      (R : Mem 64 → Prop),
      (bytes probPtr probBytes ⋆ R) m ∧
      decodeProbBytes? probBytes = some prob ∧ ProbDagWf prob ∧
      i.toNat < prob.nodes.size ∧
      prob.nodes[i.toNat]? = some n ∧ n.ar = .pooled ∧
      prob.sorts[n.sortId.toNat]? = some sr ∧
      sortOff.toNat = prob.hdr.layout.sortOff ∧
      symOff.toNat = prob.hdr.layout.symOff ∧
      nodeOff.toNat = prob.hdr.layout.nodeOff ∧
      poolOff.toNat = prob.hdr.layout.poolOff ∧
      ∀ (rc : BitVec 64), (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 → ProbPooledTyped prob n sr) →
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
theorem scDtHasDtidSpec_xfree : scDtHasDtidSpec.XFree := fun _ _ _ _ _ h => h
theorem scDtSymCountSpec_xfree : scDtSymCountSpec.XFree := fun _ _ _ _ _ h => h
theorem scDtValidateCtorSpec_xfree : scDtValidateCtorSpec.XFree := fun _ _ _ _ _ h => h
theorem scDtSortInhabSpec_xfree : scDtSortInhabSpec.XFree := fun _ _ _ _ _ h => h
theorem scDtCtorInhabSpec_xfree : scDtCtorInhabSpec.XFree := fun _ _ _ _ _ h => h
theorem scValidateDtDeclsSpec_xfree : scValidateDtDeclsSpec.XFree := fun _ _ _ _ _ h => h
theorem scValidateProbExtClosedSpec_xfree : scValidateProbExtClosedSpec.XFree :=
  fun _ _ _ _ _ h => h
theorem scValidateCertNodesSpec_xfree : scValidateCertNodesSpec.XFree := fun _ _ _ _ _ h => h
theorem scValidateStepsSpec_xfree : scValidateStepsSpec.XFree := fun _ _ _ _ _ h => h
theorem scCheckLitTypedSpec_xfree : scCheckLitTypedSpec.XFree := fun _ _ _ _ _ h => h
theorem scCheckBinderPoolSpec_xfree : scCheckBinderPoolSpec.XFree := fun _ _ _ _ _ h => h
theorem scCheckDtTesterSymSpec_xfree : scCheckDtTesterSymSpec.XFree := fun _ _ _ _ _ h => h
theorem scReadNatLitSpec_xfree : scReadNatLitSpec.XFree := fun _ _ _ _ _ h => h
theorem scCheckPoolKindsEqSpec_xfree : scCheckPoolKindsEqSpec.XFree := fun _ _ _ _ _ h => h
theorem scCheckPoolSortsEqSpec_xfree : scCheckPoolSortsEqSpec.XFree := fun _ _ _ _ _ h => h
theorem scCheckPoolBvConcatSpec_xfree : scCheckPoolBvConcatSpec.XFree := fun _ _ _ _ _ h => h
theorem scCheckInline1TypedSpec_xfree : scCheckInline1TypedSpec.XFree := fun _ _ _ _ _ h => h
theorem scCheckInline2TypedSpec_xfree : scCheckInline2TypedSpec.XFree := fun _ _ _ _ _ h => h
theorem scCheckPooledTypedSpec_xfree : scCheckPooledTypedSpec.XFree := fun _ _ _ _ _ h => h
theorem scCheckNodeTypedOneSpec_xfree : scCheckNodeTypedOneSpec.XFree := fun _ _ _ _ _ h => h
theorem scCheckProbTypedSpec_xfree : scCheckProbTypedSpec.XFree := fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Sundance.Proofs.Lib
