/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.Driver.Base

/-!
# Specification of `cec_compute_layout` (`Spec.Driver.cec_compute_layout`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.Driver

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Spec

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

end LeanQbe.T.Examples.Cec.Spec.Driver
