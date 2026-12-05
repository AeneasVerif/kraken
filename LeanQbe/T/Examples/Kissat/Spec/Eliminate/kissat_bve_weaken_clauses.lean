/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.Base

/-!
# Specification of `kissat_bve_weaken_clauses`
(`Spec.Eliminate.kissat_bve_weaken_clauses`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Eliminate

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Gates

/-- Small-footprint `ArrSet` (`12` arrays) specification of
`kissat_bve_weaken_clauses(h, blk_lit, off, cnt)`: pushes each binary/large occurrence in
`scratch_buf[off ..< off + cnt)` to the extension stack, deletes/marks-garbage the clause, sets
`FL_ELIM_C` in `flags`, and pushes active unassigned neighbors onto the BVE heap. -/
@[expose] def bveWeakenClausesSpec : Spec [i64, i32, i32, i32] [.bool] :=
  fun (hp, blk_lit, off, cnt, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      BveWeakenBounds h ∧ ArrLensOk h bveWeakenArrs vs ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      Arena.arenaLargeSrchOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
        vs.arena vs.watch_vec vs.watch_stk ∧
      blk_lit.toNat < 2 * h.cur_vars.toNat ∧
      off.toNat + cnt.toNat ≤ h.scratch_cap.toNat ∧
      off.toNat + cnt.toNat ≤ bveHeapIdx h ∧
      (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat ∧
      (∀ i < cnt.toNat,
        BveWeakItemOk h.cur_vars.toNat h.arena_len.toNat vs.arena
          (vs.scratch_buf[off.toNat + i]?.getD 0#32)) ∧
      (Eq (h.At hp) ⋆ ArrSet h bveWeakenArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        BveWeakenFrame h h' →
        ArrLensOk h' bveWeakenArrs vs' →
        vs'.values = vs.values →
        vs'.level = vs.level →
        vs'.q_stamp = vs.q_stamp →
        vs'.score = vs.score →
        ScrFrame vs.scratch_buf vs'.scratch_buf (bveHeapIdx h) (bveHeapIdx h + 1) →
        (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat →
        ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat vs'.arena →
        Arena.arenaLargeSrchOk (arenaClauseRefs vs'.arena h'.arena_len.toNat) vs'.arena →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat h'.dense_mode
          vs'.arena vs'.watch_vec vs'.watch_stk →
        arenaClauseRefs vs'.arena h'.arena_len.toNat =
          arenaClauseRefs vs.arena h.arena_len.toNat →
        (Eq (h'.At hp) ⋆ ArrSet h' bveWeakenArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

theorem bveWeakenClausesSpec_xfree : Spec.XFree bveWeakenClausesSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Eliminate
