/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Vivify.Base

/-!
# Specification of `kissat_vivify_reuse_prefix` (`Spec.Vivify.kissat_vivify_reuse_prefix`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Vivify

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`15` arrays) specification of
`kissat_vivify_reuse_prefix(h, cref, sz)`: prefix-trail reuse keeping the longest shared
decision prefix and backtracking only to `keep_lvl`. -/
@[expose] def vivReusePrefixSpec : Spec [i64, i32, i32] [] :=
  fun (hp, _cref, sz, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      h.trail_end.toNat ≤ h.cur_vars.toNat ∧
      h.cur_level.toNat ≤ h.trail_end.toNat ∧
      sz.toNat ≤ h.max_vars.toNat ∧
      ArrLensOk h vivReusePrefixArrs vs ∧
      BacktrackTrailInv h vs.values vs.level vs.trail vs.trail_pos vs.frame_trail ∧
      (∀ k < sz.toNat, (vs.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
      (Eq (h.At hp) ⋆ ArrSet h vivReusePrefixArrs vs ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        VivMetaPres h h' →
        ArrLensOk h' vivReusePrefixArrs vs' →
        vs'.tmp_lits = vs.tmp_lits →
        vs'.frame_dec = vs.frame_dec →
        vs'.flags = vs.flags →
        vs'.frame_trail = vs.frame_trail →
        (∀ a, a ∉ vivReusePrefixArrs → vs' a = vs a) →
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
        (Eq (h'.At hp) ⋆ ArrSet h' vivReusePrefixArrs vs' ⋆ R) m' →
        Q () m'

theorem vivReusePrefixSpec_xfree : Spec.XFree vivReusePrefixSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Vivify
