/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base

/-!
# Specification of `kissat_congruence_worklist_extract`
(`Spec.Congruence.kissat_congruence_worklist_extract`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Congruence

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`24` arrays) specification of
`kissat_congruence_worklist_extract(h, g_len, ctrl_off, tick_lim)`. -/
@[expose] def congWorklistExtractSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (hp, g_len, ctrl_off, _tick_lim, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat) (R : Mem 64 → Prop),
      ArrLensOk h congEvalGateArrs vs ∧
      CongDenseCore F0 F_cur h vs ∧
      CongLitMarksClear h.max_vars.toNat vs.lit_mark ∧
      CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr ∧
      0 < g_len.toNat ∧ g_len.toNat ≤ ctrl_off.toNat ∧
      CongGateSeqOk congAndArityMax F_cur h.cur_vars.toNat vs.scratch_buf g_len.toNat 0 ∧
      CongCtrlLayout h vs.scratch_buf g_len.toNat ctrl_off.toNat occ_bkt bkt_off tail_off
        inq_off q_off ht_off ht_sz ∧
      CongHtInv congAndArityMax F_cur h.cur_vars.toNat vs.scratch_buf vs.scratch_buf
        g_len.toNat ht_off ht_sz ∧
      (Eq (h.At hp) ⋆ ArrSet h congEvalGateArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (ht_sz' : Nat) (m' : Mem 64),
        h.CfgEq h' → ArrLensOk h' congEvalGateArrs vs' →
        CongDenseCore F0 F_cur h' vs' →
        CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
        h'.cur_vars = h.cur_vars → h'.fuel = h.fuel → h'.arena_len = h.arena_len →
        h'.tmp_len = h.tmp_len → h'.min_clr_len = h.min_clr_len →
        h'.extend_len = h.extend_len → h'.delayed_len = h.delayed_len → h'.d = h.d →
        arenaClauseRefs vs'.arena h'.arena_len.toNat =
          arenaClauseRefs vs.arena h.arena_len.toNat →
        CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr →
        CongGateSeqOk congAndArityMax F_cur h'.cur_vars.toNat vs'.scratch_buf g_len.toNat 0 →
        CongCtrlLayout h' vs'.scratch_buf g_len.toNat ctrl_off.toNat occ_bkt bkt_off tail_off
          inq_off q_off ht_off ht_sz' →
        CongHtInv congAndArityMax F_cur h'.cur_vars.toNat vs'.scratch_buf vs'.scratch_buf
          g_len.toNat ht_off ht_sz' →
        (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
        (Eq (h'.At hp) ⋆ ArrSet h' congEvalGateArrs vs' ⋆ R) m' → Q (r, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Congruence
