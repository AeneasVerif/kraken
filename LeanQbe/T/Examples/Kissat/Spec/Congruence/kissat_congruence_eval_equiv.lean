/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base

/-!
# Specification of `kissat_congruence_eval_equiv`
(`Spec.Congruence.kissat_congruence_eval_equiv`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Congruence

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`21` arrays) specification of
`kissat_congruence_eval_equiv(h, a, b, next_ep, ctrl_off)`. -/
@[expose] def congEvalEquivSpec : Spec [i64, i32, i32, i32, i64] [i64] :=
  fun (hp, a, b, _next_ep, ctrl_off, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (g_len ht_off ht_sz : Nat) (R : Mem 64 → Prop),
      ArrLensOk h congEvalEquivArrs vs ∧
      CongDenseCore F0 F_cur h vs ∧
      CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr ∧
      a.toNat < 2 * h.cur_vars.toNat ∧ b.toNat < 2 * h.cur_vars.toNat ∧
      LitEquiv (cnfOfClauses F_cur) a.toNat b.toNat ∧
      CongQueueCtx h vs.scratch_buf g_len ctrl_off.toNat ht_off ht_sz ∧
      (Eq (h.At hp) ⋆ ArrSet h congEvalEquivArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        h.CfgEq h' → ArrLensOk h' congEvalEquivArrs vs' →
        CongDenseCore F0 F_cur h' vs' →
        h'.cur_vars = h.cur_vars → h'.fuel = h.fuel → h'.arena_len = h.arena_len →
        h'.tmp_len = h.tmp_len → h'.min_clr_len = h.min_clr_len →
        h'.extend_len = h.extend_len → h'.delayed_len = h.delayed_len → h'.d = h.d →
        arenaClauseRefs vs'.arena h'.arena_len.toNat =
          arenaClauseRefs vs.arena h.arena_len.toNat →
        CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr →
        CongQueueCtx h' vs'.scratch_buf g_len ctrl_off.toNat ht_off ht_sz →
        ((ctrl_off.toNat = 0 ∨ h.scratch_cap.toNat ≤ ctrl_off.toNat) →
          vs'.scratch_buf = vs.scratch_buf) →
        (∀ occ_bkt bkt_off tail_off inq_off q_off,
          CongCtrlLayout h vs.scratch_buf g_len ctrl_off.toNat occ_bkt bkt_off tail_off
            inq_off q_off ht_off ht_sz →
          vs'.scratch_buf[ctrl_off.toNat]? = some (BitVec.ofNat 32 occ_bkt) ∧
          vs'.scratch_buf[ctrl_off.toNat + 1]? = some (BitVec.ofNat 32 bkt_off) ∧
          vs'.scratch_buf[ctrl_off.toNat + 2]? = some (BitVec.ofNat 32 inq_off) ∧
          vs'.scratch_buf[ctrl_off.toNat + 3]? = some (BitVec.ofNat 32 q_off) ∧
          vs'.scratch_buf[ctrl_off.toNat + 4]? = vs.scratch_buf[ctrl_off.toNat + 4]? ∧
          vs'.scratch_buf[ctrl_off.toNat + 6]? = some (BitVec.ofNat 32 ht_off) ∧
          vs'.scratch_buf[ctrl_off.toNat + 7]? = some (BitVec.ofNat 32 ht_sz) ∧
          vs'.scratch_buf[ctrl_off.toNat + 8]? = vs.scratch_buf[ctrl_off.toNat + 8]? ∧
          vs'.scratch_buf[ctrl_off.toNat + 9]? = some (BitVec.ofNat 32 tail_off) ∧
          vs'.scratch_buf[ctrl_off.toNat + 10]? = vs.scratch_buf[ctrl_off.toNat + 10]? ∧
          vs'.scratch_buf[ctrl_off.toNat + 11]? = vs.scratch_buf[ctrl_off.toNat + 11]? ∧
          (∀ idx, idx ≠ ctrl_off.toNat + 5 →
            ¬ (q_off ≤ idx ∧ idx < q_off + occ_bkt) →
            ¬ (inq_off ≤ idx ∧ idx < inq_off + congInqWords h.cur_vars.toNat) →
            vs'.scratch_buf[idx]? = vs.scratch_buf[idx]?)) →
        (r = 0#64 ∨ r = 1#64 ∨ r = 2#64) →
        (r = 2#64 → h'.inconsistent ≠ 0#64 ∧ F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ ArrSet h' congEvalEquivArrs vs' ⋆ R) m' → Q (r, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Congruence
