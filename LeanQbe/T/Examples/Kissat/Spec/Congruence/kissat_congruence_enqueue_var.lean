/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base

/-!
# Specification of `kissat_congruence_enqueue_var`
(`Spec.Congruence.kissat_congruence_enqueue_var`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Congruence

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`1` array) specification of
`kissat_congruence_enqueue_var(h, ctrl_off, lit)`. -/
@[expose] def congEnqVarSpec : Spec [i64, i64, i32] [] :=
  fun (hp, ctrl_off, _lit, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (g_len ht_off ht_sz : Nat) (R : Mem 64 → Prop),
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      h.scratch_cap.toNat < dimacsBound ∧
      ArrLensOk h congEnqVarArrs vs ∧
      CongQueueCtx h vs.scratch_buf g_len ctrl_off.toNat ht_off ht_sz ∧
      (Eq (h.At hp) ⋆ ArrSet h congEnqVarArrs vs ⋆ R) m ∧
      ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
        scr'.length = h.scratch_cap.toNat →
        CongQueueCtx h scr' g_len ctrl_off.toNat ht_off ht_sz →
        ((ctrl_off.toNat = 0 ∨ h.scratch_cap.toNat ≤ ctrl_off.toNat) →
          scr' = vs.scratch_buf) →
        (∀ occ_bkt bkt_off tail_off inq_off q_off,
          CongCtrlLayout h vs.scratch_buf g_len ctrl_off.toNat occ_bkt bkt_off tail_off
            inq_off q_off ht_off ht_sz →
          scr'[ctrl_off.toNat]? = some (BitVec.ofNat 32 occ_bkt) ∧
          scr'[ctrl_off.toNat + 1]? = some (BitVec.ofNat 32 bkt_off) ∧
          scr'[ctrl_off.toNat + 2]? = some (BitVec.ofNat 32 inq_off) ∧
          scr'[ctrl_off.toNat + 3]? = some (BitVec.ofNat 32 q_off) ∧
          scr'[ctrl_off.toNat + 4]? = vs.scratch_buf[ctrl_off.toNat + 4]? ∧
          scr'[ctrl_off.toNat + 6]? = some (BitVec.ofNat 32 ht_off) ∧
          scr'[ctrl_off.toNat + 7]? = some (BitVec.ofNat 32 ht_sz) ∧
          scr'[ctrl_off.toNat + 8]? = vs.scratch_buf[ctrl_off.toNat + 8]? ∧
          scr'[ctrl_off.toNat + 9]? = some (BitVec.ofNat 32 tail_off) ∧
          scr'[ctrl_off.toNat + 10]? = vs.scratch_buf[ctrl_off.toNat + 10]? ∧
          scr'[ctrl_off.toNat + 11]? = vs.scratch_buf[ctrl_off.toNat + 11]? ∧
          (∀ idx, idx ≠ ctrl_off.toNat + 5 →
            ¬ (q_off ≤ idx ∧ idx < q_off + occ_bkt) →
            ¬ (inq_off ≤ idx ∧ idx < inq_off + congInqWords h.cur_vars.toNat) →
            scr'[idx]? = vs.scratch_buf[idx]?)) →
        (Eq (h.At hp) ⋆ ArrSet h congEnqVarArrs (vs.set .scratch_buf scr') ⋆ R) m' →
        Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Congruence
