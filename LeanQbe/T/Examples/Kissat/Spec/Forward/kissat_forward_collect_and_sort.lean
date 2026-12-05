/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Forward.Base

/-!
# Specification of `kissat_forward_collect_and_sort`
(`Spec.Forward.kissat_forward_collect_and_sort`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Forward

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `5`-array specification of `kissat_forward_collect_and_sort(h)`: sweeps
satisfied irredundant large clauses, collects candidate clause refs into `red_refs[0 ..< ncand)`
(`ncand ≤ red_cap / 2`), and bucket-sorts ascending by length, modifying only `arena_garbage` and
`(arena, red_refs, scratch_buf)` (`values` and `flags` read-only). -/
@[expose] def forwardCollectAndSortSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vals : List (BitVec 8))
      (fl ar rr scr : List (BitVec 32)) (R : Mem 64 → Prop),
      CollectSortOk h vals fl ar rr scr ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar ∧
      ArenaVarsNodup h.arena_len.toNat ar ∧
      Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar h.arena_len.toNat) ar ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl ⋆
        array (t := i32) h.arena ar ⋆ array (t := i32) h.red_refs rr ⋆
        array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (ncand ag' ni' nr' : BitVec 64) (fl' ar' rr' scr' : List (BitVec 32)) (m' : Mem 64),
        let h' := ((h.set_arena_garbage ag').set_num_irred ni').set_num_redundant nr'
        CollectSortOk h' vals fl' ar' rr' scr' →
        ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar' →
        ArenaVarsNodup h.arena_len.toNat ar' →
        arenaClauseRefs ar' h.arena_len.toNat = arenaClauseRefs ar h.arena_len.toNat →
        Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar' h.arena_len.toNat) ar' →
        ncand.toNat ≤ h.red_cap.toNat / 2 →
        (∀ i < ncand.toNat,
          (rr'[i]?.getD 0#32).toNat ∈ arenaClauseRefs ar' h.arena_len.toNat) →
        (Eq (h'.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl' ⋆
          array (t := i32) h.arena ar' ⋆ array (t := i32) h.red_refs rr' ⋆
          array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Q (ncand, ()) m'

theorem forwardCollectAndSortSpec_xfree : Spec.XFree forwardCollectAndSortSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Forward
