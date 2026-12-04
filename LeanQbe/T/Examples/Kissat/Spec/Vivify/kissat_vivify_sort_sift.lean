/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Vivify.Base

/-!
# Specification of `kissat_vivify_sort_sift` (`Spec.Vivify.kissat_vivify_sort_sift`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Vivify

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`10` arrays) specification of `kissat_vivify_sort_sift(h, bn, mode)`:
2-key Shell sort of `red_refs[0 ..< bn)` (`mode = 1, 2`) or incremental literal sort + re-watch +
lexicographic Shell sort (`mode = 10`). -/
@[expose] def vivSortSiftSpec : Spec [i64, i64, i64] [] :=
  fun (hp, bn, mode, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧
      VivCapBounds h ∧
      h.dense_mode = 0#64 ∧
      ArrLensOk h vivSortSiftArrs vs ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
        vs.arena vs.watch_vec vs.watch_stk ∧
      bn.toNat ≤ h.red_cap.toNat ∧
      ((mode = 1#64 ∧ 3 * bn.toNat ≤ h.red_cap.toNat) ∨
       (mode = 2#64 ∧ 2 * bn.toNat ≤ h.scratch_cap.toNat) ∨
       (mode = 10#64 ∧ h.oom = 0#64)) ∧
      (∀ k < bn.toNat, (vs.red_refs[k]?.getD 0#32).toNat ∈
        arenaClauseRefs vs.arena h.arena_len.toNat) ∧
      (Eq (h.At hp) ⋆ ArrSet h vivSortSiftArrs vs ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        h' = ((h.set_wlen h'.wlen).set_wusable h'.wusable).set_oom h'.oom →
        h'.wlen.toNat ≤ h.wcap.toNat →
        ArrLensOk h' vivSortSiftArrs vs' →
        ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat vs'.arena →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat h'.dense_mode
          vs'.arena vs'.watch_vec vs'.watch_stk →
        ArenaPermEq h.arena_len.toNat vs.arena vs'.arena →
        (Spec.Arena.arenaLargeSrchOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena →
          Spec.Arena.arenaLargeSrchOk (arenaClauseRefs vs'.arena h'.arena_len.toNat) vs'.arena) →
        (DenseWatchLargeOk h vs → DenseWatchLargeOk h' vs') →
        (∀ k < bn.toNat, (vs'.red_refs[k]?.getD 0#32).toNat ∈
          arenaClauseRefs vs'.arena h'.arena_len.toNat) →
        (∀ a, a ∉ vivSortSiftArrs → vs' a = vs a) →
        vs'.values = vs.values →
        vs'.level = vs.level →
        (mode ≠ 10#64 → ∃ rr' scr',
          rr'.length = h.red_cap.toNat ∧ scr'.length = h.scratch_cap.toNat ∧
          h' = h ∧ vs' = { vs with red_refs := rr', scratch_buf := scr' }) →
        (Eq (h'.At hp) ⋆ ArrSet h' vivSortSiftArrs vs' ⋆ R) m' →
        Q () m'

theorem vivSortSiftSpec_xfree : Spec.XFree vivSortSiftSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Vivify
