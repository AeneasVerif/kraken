/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Vivify.Base

/-!
# Specification of `kissat_vivify_sort_schedule` (`Spec.Vivify.kissat_vivify_sort_schedule`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Vivify

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`4` arrays) specification of `kissat_vivify_sort_schedule(h, bn)`:
dispatches 1-key Shell sort or 2-way `PH_VIV` partition over `red_refs[0 ..< bn)`. -/
@[expose] def vivSortScheduleSpec : Spec [i64, i64] [] :=
  fun (hp, bn, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.arena_cap.toNat < 2 * dimacsBound ∧
      h.red_cap.toNat < 2 * dimacsBound ∧
      h.scratch_cap.toNat < dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      h.arena_len.toNat ≤ h.arena_cap.toNat ∧
      ArrLensOk h vivSortScheduleArrs vs ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      bn.toNat ≤ h.red_cap.toNat ∧
      (∀ k < bn.toNat, (vs.red_refs[k]?.getD 0#32).toNat ∈
        arenaClauseRefs vs.arena h.arena_len.toNat) ∧
      (Eq (h.At hp) ⋆ ArrSet h vivSortScheduleArrs vs ⋆ R) m ∧
      ∀ (rr' scr' : List (BitVec 32)) (m' : Mem 64),
        rr'.length = h.red_cap.toNat →
        scr'.length = h.scratch_cap.toNat →
        (∀ k < bn.toNat, (rr'[k]?.getD 0#32).toNat ∈
          arenaClauseRefs vs.arena h.arena_len.toNat) →
        (Eq (h.At hp) ⋆
          ArrSet h vivSortScheduleArrs { vs with red_refs := rr', scratch_buf := scr' } ⋆ R) m' →
        Q () m'

theorem vivSortScheduleSpec_xfree : Spec.XFree vivSortScheduleSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Vivify
