/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.Core
public import LeanQbe.T.Examples.Cec.Spec.Header
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Coalesced Specifications for `Driver` (`Spec.Driver`)

Defines all `12` per-function `Driver` contracts matching `Src.Driver.cec_driver_fns` 1-to-1
(`0` `Proofs` imports, `0` theorems, `0` `meta import`, `P-Spec = 0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.Driver

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Bitblast.Ref

/-- Arena partition contract carving `[work_base + 240, work_end)` into aligned slices. -/
@[expose] public def cecComputeLayoutSpec : Spec [i64] [.bool] :=
  fun (cxPtr, ()) m Q _ =>
    ∃ (s : CecCtxState) (tailBs : List UInt8) (R : Mem 64 → Prop),
      cxPtr = s.work_base ∧
      s.work_base.toNat % 8 = 0 ∧
      s.work_base.toNat + cecCtxBytesNat + tailBs.length = s.work_end.toNat ∧
      s.kitten_ok = 0#32 ∧
      (s.n_pi.toNat + 1 + s.n_gates.toNat = s.orig_len.toNat ∧
        s.orig_len.toNat < cecMaxNodesNat) ∧
      ((s.orig_len.toNat + 4 * s.n_out.toNat + 1) / 2) * 2 = s.new_cap.toNat ∧
      s.new_cap.toNat ≤ cecMaxNodesNat + 4 * cecMaxOutNat ∧
      (1 ≤ s.n_out.toNat ∧ s.n_out.toNat ≤ cecMaxOutNat) ∧
      (cecCtxMem cxPtr s ⋆ bytesMem (cxPtr + BitVec.ofNat 64 cecCtxBytesNat) tailBs ⋆ R) m ∧
      ∀ (ok : Bool) (s' : CecCtxState) (b : CecBufs) m',
        (if ok then
          s' = { s with orig_aig := s'.orig_aig, new_aig := s'.new_aig,
                        subst := s'.subst, ht := s'.ht,
                        out_pairs := s'.out_pairs,
                        node_to_local := s'.node_to_local,
                        local_to_node := s'.local_to_node,
                        cone_buf := s'.cone_buf, lits_buf := s'.lits_buf,
                        dimacs_buf := s'.dimacs_buf, sub_work := s'.sub_work,
                        ht_cap := s'.ht_cap, dimacs_cap := s'.dimacs_cap } ∧
          16 ≤ s'.ht_cap.toNat ∧ s'.ht_cap.toNat ≤ 0x10000000 ∧
          (∃ k, s'.ht_cap.toNat = 2 ^ k) ∧
          2 * s'.new_cap.toNat ≤ s'.ht_cap.toNat ∧
          CecLayoutInv s' b ∧
          (cecArenaMem s' b ⋆ R) m'
         else
          s' = { s with ht_cap := s'.ht_cap } ∧
          (cecCtxMem cxPtr s' ⋆
            bytesMem (cxPtr + BitVec.ofNat 64 cecCtxBytesNat) tailBs ⋆ R) m') →
        Q (ok, ()) m'

/-- Initializes `subst[0..n_pi]`, empty `ht`, cleared `node_to_local`, and cursor `cur = n_pi+1`. -/
@[expose] public def cecInitTablesSpec : Spec [i64] [] :=
  fun (cxPtr, ()) m Q _ =>
    ∃ (s : CecCtxState) (newW : List (BitVec 64)) (sub ht n2l : List (BitVec 32))
      (R : Mem 64 → Prop),
      cxPtr = s.work_base ∧
      s.n_pi.toNat + 1 ≤ s.orig_len.toNat ∧
      s.orig_len.toNat ≤ s.new_cap.toNat ∧
      s.new_cap.toNat ≤ cecMaxNodesNat + 4 * cecMaxOutNat ∧
      (newW.length = s.new_cap.toNat ∧ sub.length = s.orig_len.toNat) ∧
      (ht.length = s.ht_cap.toNat ∧ n2l.length = s.new_cap.toNat) ∧
      (16 ≤ s.ht_cap.toNat ∧ s.ht_cap.toNat ≤ 0x10000000) ∧
      2 * s.new_cap.toNat ≤ s.ht_cap.toNat ∧
      (∃ k, s.ht_cap.toNat = 2 ^ k) ∧
      (cecCtxMem cxPtr s ⋆ array64 s.new_aig newW ⋆ array (t := i32) s.subst sub ⋆
        array (t := i32) s.ht ht ⋆ array (t := i32) s.node_to_local n2l ⋆ R) m ∧
      ∀ (s' : CecCtxState) (sub' ht' n2l' : List (BitVec 32)) m',
        let emptyNg : Aig := { A := s.n_pi.toNat, nodes := #[] }
        NewAigInv s' newW emptyNg →
        HtInv s' newW ht' →
        SubstInv s' sub' →
        LocalClearInv s.new_cap.toNat n2l' →
        s' = { s with cur := BitVec.ofNat 32 (s.n_pi.toNat + 1),
                      new_len := BitVec.ofNat 32 (s.n_pi.toNat + 1),
                      out_ok := 0#32,
                      cex_found := 0#32 } →
        (cecCtxMem cxPtr s' ⋆ array64 s.new_aig newW ⋆ array (t := i32) s.subst sub' ⋆
          array (t := i32) s.ht ht' ⋆ array (t := i32) s.node_to_local n2l' ⋆ R) m' →
        Q () m'

/-- Decodes `n_gates` topological AND gate pairs from `prob` into `orig_aig`. -/
@[expose] public def cecParseGatesSpec : Spec [i64] [.bool] :=
  fun (cxPtr, ()) m Q _ =>
    ∃ (s : CecCtxState) (origW : List (BitVec 64)) (probBs : List UInt8) (R : Mem 64 → Prop),
      StreamReadable s.prob_ptr s.pos_ptr s.prob_end probBs ∧
      origW.length = s.orig_len.toNat ∧
      s.n_pi.toNat + 1 + s.n_gates.toNat = s.orig_len.toNat ∧
      s.orig_len.toNat < cecMaxNodesNat ∧
      (cecCtxMem cxPtr s ⋆ array64 s.orig_aig origW ⋆ bytesMem s.prob_ptr probBs ⋆ R) m ∧
      ∀ (ok : Bool) (s' : CecCtxState) (origW' : List (BitVec 64)) m',
        origW'.length = s.orig_len.toNat →
        { s with pos_ptr := s'.pos_ptr } = s' →
        (cecCtxMem cxPtr s' ⋆ array64 s.orig_aig origW' ⋆ bytesMem s.prob_ptr probBs ⋆ R) m' →
        (ok = true →
          StreamReadable s'.prob_ptr s'.pos_ptr s'.prob_end probBs ∧
          ∃ g : Aig, OrigAigInv s' origW' g ∧
            parseGates probBs s.n_pi.toNat s.n_gates.toNat
              (s.pos_ptr.toNat - s.prob_ptr.toNat) 0 #[] =
                some (g.nodes, s'.pos_ptr.toNat - s.prob_ptr.toNat) ∧
            s'.pos_ptr = s.pos_ptr + BitVec.ofNat 64 (8 * s.n_gates.toNat)) →
        Q (ok, ()) m'

/-- Decodes `n_out` miter output literal pairs into `out_pairs` and checks `pos_ptr == prob_end`. -/
@[expose] public def cecParseOutsSpec : Spec [i64] [.bool] :=
  fun (cxPtr, ()) m Q _ =>
    ∃ (s : CecCtxState) (outW : List (BitVec 64)) (probBs : List UInt8) (R : Mem 64 → Prop),
      StreamReadable s.prob_ptr s.pos_ptr s.prob_end probBs ∧
      outW.length = s.n_out.toNat ∧
      1 ≤ s.n_out.toNat ∧ s.n_out.toNat ≤ cecMaxOutNat ∧
      (cecCtxMem cxPtr s ⋆ array64 s.out_pairs outW ⋆ bytesMem s.prob_ptr probBs ⋆ R) m ∧
      ∀ (ok : Bool) (s' : CecCtxState) (outW' : List (BitVec 64)) m',
        outW'.length = s.n_out.toNat →
        { s with pos_ptr := s'.pos_ptr } = s' →
        (cecCtxMem cxPtr s' ⋆ array64 s.out_pairs outW' ⋆ bytesMem s.prob_ptr probBs ⋆ R) m' →
        (ok = true →
          ∃ outs : List (UInt32 × UInt32), OutPairsInv s' outW' outs ∧
            parseOutPairs probBs s.orig_len.toNat s.n_out.toNat
              (s.pos_ptr.toNat - s.prob_ptr.toNat) [] =
                some (outs, s'.pos_ptr.toNat - s.prob_ptr.toNat) ∧
            s'.pos_ptr = s.prob_end) →
        Q (ok, ()) m'

/-- Full `CEC2` header + arena layout + gate/output parsing contract matching `parseCecProb`. -/
@[expose] public def cecParseProblemSpec : Spec [i64] [.bool] :=
  fun (cxPtr, ()) m Q _ =>
    ∃ (s : CecCtxState) (tailBs probBs : List UInt8) (R : Mem 64 → Prop),
      cxPtr = s.work_base ∧
      s.work_base.toNat % 8 = 0 ∧
      s.work_base.toNat + cecCtxBytesNat + tailBs.length = s.work_end.toNat ∧
      StreamReadable s.prob_ptr s.pos_ptr s.prob_end probBs ∧
      s.pos_ptr = s.prob_ptr ∧
      s.kitten_ok = 0#32 ∧
      (cecCtxMem cxPtr s ⋆
        bytesMem (cxPtr + BitVec.ofNat 64 cecCtxBytesNat) tailBs ⋆
        bytesMem s.prob_ptr probBs ⋆ R) m ∧
      ∀ (ok : Bool) (s' : CecCtxState) (b : CecBufs) m',
        (ok = true →
          s' = { s with pos_ptr := s'.pos_ptr, orig_aig := s'.orig_aig,
                        new_aig := s'.new_aig, subst := s'.subst, ht := s'.ht,
                        out_pairs := s'.out_pairs,
                        node_to_local := s'.node_to_local,
                        local_to_node := s'.local_to_node,
                        cone_buf := s'.cone_buf, lits_buf := s'.lits_buf,
                        dimacs_buf := s'.dimacs_buf, sub_work := s'.sub_work,
                        n_pi := s'.n_pi, n_gates := s'.n_gates,
                        orig_len := s'.orig_len, n_out := s'.n_out,
                        cur := s'.cur, new_len := s'.new_len,
                        new_cap := s'.new_cap, ht_cap := s'.ht_cap,
                        dimacs_cap := s'.dimacs_cap,
                        out_ok := 0#32, cex_found := 0#32 } ∧
          ∃ (orig ng : Aig) (outs : List (UInt32 × UInt32)),
            CecModelInv s' b orig ng outs ∧
            SubstOk orig ng (b.sub.map UInt32.ofBitVec).toArray s'.cur.toNat ∧
            parseCecProb probBs = some ⟨orig, outs⟩ ∧
            s'.orig_len.toNat ≤ s'.new_cap.toNat ∧
            (cecArenaMem s' b ⋆ bytesMem s.prob_ptr probBs ⋆ R) m') →
        (ok = false →
          s'.work_base = s.work_base ∧ s'.work_end = s.work_end ∧
          s'.prob_ptr = s.prob_ptr ∧ s'.prob_end = s.prob_end ∧
          s'.hints_ptr = s.hints_ptr ∧ s'.hints_end = s.hints_end ∧
          ∃ rawWork : List UInt8,
            rawWork.length = s.work_end.toNat - s.work_base.toNat ∧
            (bytesMem s.work_base rawWork ⋆ bytesMem s.prob_ptr probBs ⋆ R) m') →
        Q (ok, ()) m'

/-- Deterministic `O(|orig|)` simulation of `orig_aig` on packed PI assignment `bits_ptr`. -/
@[expose] public def cecEvalOrigCexSpec : Spec [i64, i32, i64] [.bool] :=
  fun (cxPtr, nWords, bitsPtr, ()) m Q _ =>
    ∃ (s : CecCtxState) (origW outW : List (BitVec 64)) (l2n : List (BitVec 32))
      (piBytes : List UInt8) (orig : Aig) (outs : List (UInt32 × UInt32)) (R : Mem 64 → Prop),
      OrigAigInv s origW orig ∧
      OutPairsInv s outW outs ∧
      s.orig_len.toNat ≤ l2n.length ∧
      4 * nWords.toNat ≤ piBytes.length ∧
      (cecCtxMem cxPtr s ⋆ array64 s.orig_aig origW ⋆ array64 s.out_pairs outW ⋆
        array (t := i32) s.local_to_node l2n ⋆ bytesMem bitsPtr piBytes ⋆ R) m ∧
      ∀ (ok : Bool) (l2n' : List (BitVec 32)) m',
        l2n'.length = l2n.length →
        (cecCtxMem cxPtr s ⋆ array64 s.orig_aig origW ⋆ array64 s.out_pairs outW ⋆
          array (t := i32) s.local_to_node l2n' ⋆ bytesMem bitsPtr piBytes ⋆ R) m' →
        (ok = true → MiterNonEquiv ⟨orig, outs⟩) →
        Q (ok, ()) m'

/-- `CEC_OP_CEX_PI` hint record parser and deterministic `orig_aig` simulation contract. -/
@[expose] public def cecCheckCexPiSpec : Spec [i64, i32] [.bool] :=
  fun (cxPtr, opLen, ()) m Q _ =>
    ∃ (s : CecCtxState) (origW outW : List (BitVec 64)) (l2n : List (BitVec 32))
      (hintsBs : List UInt8) (orig : Aig) (outs : List (UInt32 × UInt32)) (R : Mem 64 → Prop),
      OrigAigInv s origW orig ∧
      OutPairsInv s outW outs ∧
      s.orig_len.toNat ≤ l2n.length ∧
      StreamReadable s.hints_ptr s.hints_pos s.hints_end hintsBs ∧
      (cecCtxMem cxPtr s ⋆ array64 s.orig_aig origW ⋆ array64 s.out_pairs outW ⋆
        array (t := i32) s.local_to_node l2n ⋆ bytesMem s.hints_ptr hintsBs ⋆ R) m ∧
      ∀ (ok : Bool) (s' : CecCtxState) (l2n' : List (BitVec 32)) m',
        l2n'.length = l2n.length →
        { s with hints_pos := s'.hints_pos, cex_found := s'.cex_found } = s' →
        StreamReadable s'.hints_ptr s'.hints_pos s'.hints_end hintsBs →
        (cecCtxMem cxPtr s' ⋆ array64 s.orig_aig origW ⋆ array64 s.out_pairs outW ⋆
          array (t := i32) s.local_to_node l2n' ⋆ bytesMem s.hints_ptr hintsBs ⋆ R) m' →
        (ok = true →
          4 ≤ opLen.toNat ∧
          s'.cex_found = 1#32 ∧ MiterNonEquiv ⟨orig, outs⟩) →
        (ok = false → s'.cex_found = s.cex_found) →
        Q (ok, ()) m'

/-- Single `CEH2` opcode dispatch (`STRASH`, `EQUIV_SAT`, `OUTPUT_SAT`, `CEX_PI`) contract. -/
@[expose] public def cecExecHintOpSpec : Spec [i64] [.bool] :=
  fun (cxPtr, ()) m Q _ =>
    ∃ (s : CecCtxState) (b : CecBufs) (probBs hintsBs : List UInt8)
      (orig ng : Aig) (outs : List (UInt32 × UInt32)) (R : Mem 64 → Prop),
      cxPtr = s.work_base ∧
      CecExecInv s b probBs hintsBs orig ng outs ∧
      ¬ hintsBs.isEmpty ∧
      (cecFullMem s b probBs hintsBs ⋆ R) m ∧
      ∀ (ok : Bool) (s' : CecCtxState) (b' : CecBufs) (ng' : Aig) m',
        CecExecInv s' b' probBs hintsBs orig ng' outs →
        s'.work_base = s.work_base ∧ s'.work_end = s.work_end ∧
        s'.prob_ptr = s.prob_ptr ∧ s'.prob_end = s.prob_end ∧
        s'.hints_ptr = s.hints_ptr ∧ s'.hints_end = s.hints_end ∧
        s'.n_ops = s.n_ops →
        (cecFullMem s' b' probBs hintsBs ⋆ R) m' →
        Q (ok, ()) m'

/-- Empty-hints full-AIG strashing + miter folding + local SAT refutation fallback contract. -/
@[expose] public def cecCheckEmptyHintsSpec : Spec [i64] [.bool] :=
  fun (cxPtr, ()) m Q _ =>
    ∃ (s : CecCtxState) (b : CecBufs) (probBs hintsBs : List UInt8)
      (orig ng : Aig) (outs : List (UInt32 × UInt32)) (R : Mem 64 → Prop),
      cxPtr = s.work_base ∧
      CecExecInv s b probBs hintsBs orig ng outs ∧
      (cecFullMem s b probBs hintsBs ⋆ R) m ∧
      ∀ (ok : Bool) (s' : CecCtxState) (b' : CecBufs) (ng' : Aig) m',
        CecExecInv s' b' probBs hintsBs orig ng' outs →
        s'.work_base = s.work_base →
        s'.work_end = s.work_end →
        s'.prob_ptr = s.prob_ptr →
        s'.hints_ptr = s.hints_ptr →
        (ok = true → s'.out_ok = 1#32 ∧ MiterEquiv ⟨orig, outs⟩) →
        (cecFullMem s' b' probBs hintsBs ⋆ R) m' →
        Q (ok, ()) m'

/-- Workspace + `CEC2` problem + `CEH2` hints header initialization contract (`cec_init_ctx`). -/
@[expose] public def cecInitCtxSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (workPtr, workCap, probPtr, probLen, hintsPtr, hintsLen, ()) m Q _ =>
    ∃ (workBs probBs hintsBs : List UInt8) (R : Mem 64 → Prop),
      workBs.length = workCap.toNat ∧
      probBs.length = probLen.toNat ∧
      hintsBs.length = hintsLen.toNat ∧
      (bytesMem workPtr workBs ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ R) m ∧
      ∀ (ctxAddr : BitVec 64) m',
        (ctxAddr ≠ 0#64 →
          ∃ (s : CecCtxState) (b : CecBufs) (orig ng : Aig) (outs : List (UInt32 × UInt32)),
            ctxAddr = workPtr ∧
            s.work_base = workPtr ∧
            s.work_end.toNat = workPtr.toNat + workCap.toNat ∧
            s.prob_ptr = probPtr ∧
            (¬ hintsBs.isEmpty → s.hints_ptr = hintsPtr) ∧
            s.out_ok = 0#32 ∧ s.cex_found = 0#32 ∧
            CecExecInv s b probBs hintsBs orig ng outs ∧
            (cecFullMem s b probBs hintsBs ⋆ R) m') →
        (ctxAddr = 0#64 →
          ∃ workBs' : List UInt8, workBs'.length = workCap.toNat ∧
            (bytesMem workPtr workBs' ⋆ bytesMem probPtr probBs ⋆
              bytesMem hintsPtr hintsBs ⋆ R) m') →
        Q (ctxAddr, ()) m'

/-- Execution contract of an initialized `CecCtx` returning `20` (`MiterEquiv`), `10`
(`MiterNonEquiv`), or `0` (`reject/unknown`) while preserving caller byte frames. -/
@[expose] public def cecRunCtxSpec : Spec [i64] [i64] :=
  fun (cxPtr, ()) m Q _ =>
    ∃ (s : CecCtxState) (b : CecBufs) (probBs hintsBs : List UInt8)
      (orig ng : Aig) (outs : List (UInt32 × UInt32)) (R : Mem 64 → Prop),
      cxPtr = s.work_base ∧
      CecExecInv s b probBs hintsBs orig ng outs ∧
      s.work_base.toNat ≤ s.work_end.toNat ∧
      (cecFullMem s b probBs hintsBs ⋆ R) m ∧
      ∀ (res : BitVec 64) (workBs' : List UInt8) m',
        workBs'.length = s.work_end.toNat - s.work_base.toNat →
        (res = cecAccept64 ∨ res = cecSat64 ∨ res = cecReject64) →
        (res = cecAccept64 → MiterEquiv ⟨orig, outs⟩) →
        (res = cecSat64 → MiterNonEquiv ⟨orig, outs⟩) →
        (bytesMem s.work_base workBs' ⋆ bytesMem s.prob_ptr probBs ⋆
          bytesMem s.hints_ptr hintsBs ⋆ R) m' →
        Q (res, ()) m'

/-- Top-level two-buffer CEC v2 soundness contract (`cec_check_bytes`). -/
@[expose] public def cecCheckBytesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (probPtr, probLen, hintsPtr, hintsLen, workPtr, workCap, ()) m Q _ =>
    ∃ (probBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop),
      probBs.length = probLen.toNat ∧
      hintsBs.length = hintsLen.toNat ∧
      workBs.length = workCap.toNat ∧
      (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs ⋆ R) m ∧
      ∀ (res : BitVec 64) (workBs' : List UInt8) m',
        workBs'.length = workCap.toNat →
        (res = cecAccept64 ∨ res = cecSat64 ∨ res = cecReject64) →
        (res = cecAccept64 → ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterEquiv p.toMiter) →
        (res = cecSat64 → ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterNonEquiv p.toMiter) →
        (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs' ⋆ R) m' →
        Q (res, ()) m'

/-- Canonical `12`-row `SpecEntry` table matching `Src.Driver.cec_driver_fns` 1-to-1. -/
@[expose] public def specs : List SpecEntry :=
  [ ⟨"cec_compute_layout", [i64], [.bool], cecComputeLayoutSpec, true⟩
  , ⟨"cec_init_tables", [i64], [], cecInitTablesSpec, true⟩
  , ⟨"cec_parse_gates", [i64], [.bool], cecParseGatesSpec, true⟩
  , ⟨"cec_parse_outs", [i64], [.bool], cecParseOutsSpec, true⟩
  , ⟨"cec_parse_problem", [i64], [.bool], cecParseProblemSpec, true⟩
  , ⟨"cec_eval_orig_cex", [i64, i32, i64], [.bool], cecEvalOrigCexSpec, true⟩
  , ⟨"cec_check_cex_pi", [i64, i32], [.bool], cecCheckCexPiSpec, true⟩
  , ⟨"cec_exec_hint_op", [i64], [.bool], cecExecHintOpSpec, true⟩
  , ⟨"cec_check_empty_hints", [i64], [.bool], cecCheckEmptyHintsSpec, true⟩
  , ⟨"cec_init_ctx", [i64, i64, i64, i64, i64, i64], [i64], cecInitCtxSpec, true⟩
  , ⟨"cec_run_ctx", [i64], [i64], cecRunCtxSpec, true⟩
  , ⟨"cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], cecCheckBytesSpec, true⟩ ]

end LeanQbe.T.Examples.Cec.Spec.Driver
