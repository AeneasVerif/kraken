/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Vivify.Base

/-!
# Specification of `kissat_vivify_unreason` (`Spec.Vivify.kissat_vivify_unreason`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Vivify

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`13` arrays) specification of `kissat_vivify_unreason(h, cref)`:
backtracks to level `0` if any active trail literal uses arena clause `cref` as its reason,
guaranteeing `NonActiveReason h' vs' cref.toNat`. -/
@[expose] def vivUnreasonSpec : Spec [i64, i32] [] :=
  fun (hp, cref, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      h.trail_end.toNat ≤ h.cur_vars.toNat ∧
      h.cur_level.toNat ≤ h.trail_end.toNat ∧
      ArrLensOk h vivUnreasonArrs vs ∧
      BacktrackTrailInv h vs.values vs.level vs.trail vs.trail_pos vs.frame_trail ∧
      Level0RsnNone h vs ∧
      (Eq (h.At hp) ⋆ ArrSet h vivUnreasonArrs vs ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        VivMetaPres h h' →
        ArrLensOk h' vivUnreasonArrs vs' →
        NonActiveReason h' vs' cref.toNat →
        h'.cur_level.toNat ≤ h.cur_level.toNat →
        (h.cur_level = 0#64 → h' = h ∧ vs' = vs) →
        vs'.frame_trail = vs.frame_trail →
        (∀ a, a ∉ vivUnreasonArrs → vs' a = vs a) →
        ((h' = h ∧ vs' = vs) ∨
          (h'.cur_level = 0#64 ∧ 0 < h.cur_level.toNat ∧
            BacktrackPost h vs.values vs.phases_target vs.phases_best vs.level vs.reason
              vs.trail vs.trail_pos vs.frame_trail vs.heap vs.pos 0#64 h'.heap_len
              h'.unassigned h'.q_search_idx h'.q_search_stamp h'.trail_end h'.propagated
              vs'.values vs'.phases_target vs'.phases_best vs'.level vs'.reason vs'.trail
              vs'.trail_pos vs'.heap vs'.pos ∧
            h' = backtrackHdrSet h h'.target_assigned h'.best_assigned h'.heap_len
              h'.unassigned h'.q_search_idx h'.q_search_stamp h'.trail_end
              h'.propagated 0#64)) →
        (Eq (h'.At hp) ⋆ ArrSet h' vivUnreasonArrs vs' ⋆ R) m' →
        Q () m'

theorem vivUnreasonSpec_xfree : Spec.XFree vivUnreasonSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Vivify
