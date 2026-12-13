/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base

/-!
# Specification of `kissat_congruence_extract_and_clause`
(`Spec.Congruence.kissat_congruence_extract_and_clause`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Congruence

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch

/-- Small-footprint `ArrSet` (`9` arrays) specification of
`kissat_congruence_extract_and_clause(h, usz, g_len, g_cap, tick_lim)`. -/
@[expose] def congExtractAndClauseSpec : Spec [i64, i32, i64, i64, i64] [i64] :=
  fun (hp, usz, g_len, g_cap, _tick_lim, ()) m Q _ =>
    ∃ (maxA : Nat) (F_cur : List (List Nat)) (h : FullHdr) (alen : Nat)
      (ar : List (BitVec 32)) (vs : ArrVals) (R : Mem 64 → Prop),
      maxA ≤ congAndArityMax ∧
      WatchHdrBounds h ∧ CongCapBounds h ∧ ArrLensOk h congExtractAndArrs vs ∧
      ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode
        ar vs.watch_vec vs.watch_stk ∧
      CongLitMarksClear h.max_vars.toNat vs.lit_mark ∧
      3 ≤ usz.toNat ∧ usz.toNat - 1 ≤ maxA ∧ usz.toNat ≤ h.cur_vars.toNat ∧
      g_len.toNat ≤ g_cap.toNat ∧ g_cap.toNat ≤ h.scratch_cap.toNat ∧
      CongGateSeqOk maxA F_cur h.cur_vars.toNat vs.scratch_buf g_len.toNat 0 ∧
      (∀ j < usz.toNat, (vs.work_stk2[j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
      (∀ j < usz.toNat, ∀ j2 < usz.toNat, j ≠ j2 →
        (vs.work_stk2[j]?.getD 0#32).toNat ≠ (vs.work_stk2[j2]?.getD 0#32).toNat) ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause
        ((List.range usz.toNat).map fun j => (vs.work_stk2[j]?.getD 0#32).toNat)) ∧
      (Eq (h.At hp) ⋆ ArrSet h congExtractAndArrs vs ⋆ R) m ∧
      ∀ (ret rsz' : BitVec 64) (tmp' : List (BitVec 32)) (lm' : List (BitVec 8))
        (mclr' wsort' scr' : List (BitVec 32)) (m' : Mem 64),
        let h' := h.set_res_sz rsz'
        let vs' := ((((vs.set .tmp_lits tmp').set .lit_mark lm').set .min_clr mclr').set
          .wsort wsort').set .scratch_buf scr'
        ArrLensOk h' congExtractAndArrs vs' →
        CongLitMarksClear h'.max_vars.toNat lm' →
        g_len.toNat ≤ ret.toNat → ret.toNat ≤ g_cap.toNat →
        (∀ idx < g_len.toNat, scr'[idx]? = vs.scratch_buf[idx]?) →
        (∀ idx, g_cap.toNat ≤ idx → scr'[idx]? = vs.scratch_buf[idx]?) →
        CongGateSeqOk maxA F_cur h.cur_vars.toNat scr' ret.toNat 0 →
        (Eq (h'.At hp) ⋆ ArrSet h' congExtractAndArrs vs' ⋆ R) m' → Q (ret, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Congruence
