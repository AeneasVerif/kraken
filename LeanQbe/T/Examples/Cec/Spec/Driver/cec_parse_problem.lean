/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.Driver.Base

/-!
# Specification of `cec_parse_problem` (`Spec.Driver.cec_parse_problem`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.Driver

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Bitblast.Ref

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

end LeanQbe.T.Examples.Cec.Spec.Driver
