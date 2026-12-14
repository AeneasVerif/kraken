/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Vivify.Base

/-!
# Specification of `kissat_vivify_reestablish` (`Spec.Vivify.kissat_vivify_reestablish`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Vivify

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`14` arrays) specification of `kissat_vivify_reestablish(h, cref)`:
backtracks if needed to restore the 2WL watch invariant on `cref` after literal strengthening,
returning either an unchanged state or a `BacktrackPost` witness (`arena`/`flags` unchanged). -/
@[expose] def vivReestablishSpec : Spec [i64, i32] [] :=
  fun (hp, cref, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.arena_cap.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      h.arena_len.toNat ≤ h.arena_cap.toNat ∧
      h.trail_end.toNat ≤ h.cur_vars.toNat ∧
      h.cur_level.toNat ≤ h.trail_end.toNat ∧
      ArrLensOk h vivReestablishArrs vs ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      BacktrackTrailInv h vs.values vs.level vs.trail vs.trail_pos vs.frame_trail ∧
      cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h vivReestablishArrs vs ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        VivMetaPres h h' →
        ArrLensOk h' vivReestablishArrs vs' →
        vs'.arena = vs.arena →
        vs'.flags = vs.flags →
        vs'.frame_trail = vs.frame_trail →
        (∀ a, a ∉ vivReestablishArrs → vs' a = vs a) →
        h'.cur_level.toNat ≤ h.cur_level.toNat →
        ((h' = h ∧ vs' = vs) ∨
          ∃ target_lvl : BitVec 64,
            target_lvl.toNat < h.cur_level.toNat ∧
            BacktrackPost h vs.values vs.phases_target vs.phases_best vs.level vs.reason
              vs.trail vs.trail_pos vs.frame_trail vs.heap vs.pos target_lvl h'.heap_len
              h'.unassigned h'.q_search_idx h'.q_search_stamp h'.trail_end h'.propagated
              vs'.values vs'.phases_target vs'.phases_best vs'.level vs'.reason vs'.trail
              vs'.trail_pos vs'.heap vs'.pos ∧
            h' = backtrackHdrSet h h'.target_assigned h'.best_assigned h'.heap_len
              h'.unassigned h'.q_search_idx h'.q_search_stamp h'.trail_end h'.propagated
              target_lvl) →
        (Eq (h'.At hp) ⋆ ArrSet h' vivReestablishArrs vs' ⋆ R) m' →
        Q () m'

theorem vivReestablishSpec_xfree : Spec.XFree vivReestablishSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Vivify
