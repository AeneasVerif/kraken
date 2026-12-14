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

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`5` arrays) specification of `kissat_vivify_sort_sift(h, bn, mode)`:
2-key Shell sort of `red_refs[0 ..< bn)` (`mode = 1, 2`) or literal count-sort + lexicographic
Shell sort (`mode = 10`), without modifying header or watches. -/
@[expose] def vivSortSiftSpec : Spec [i64, i64, i64] [] :=
  fun (hp, bn, mode, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧
      VivCapBounds h ∧
      ArrLensOk h vivSortSiftArrs vs ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      bn.toNat ≤ h.red_cap.toNat ∧
      ((mode = 1#64 ∧ 3 * bn.toNat ≤ h.red_cap.toNat) ∨
       (mode = 2#64 ∧ 2 * bn.toNat ≤ h.scratch_cap.toNat) ∨
       (mode = 10#64)) ∧
      (∀ k < bn.toNat, (vs.red_refs[k]?.getD 0#32).toNat ∈
        arenaClauseRefs vs.arena h.arena_len.toNat) ∧
      (Eq (h.At hp) ⋆ ArrSet h vivSortSiftArrs vs ⋆ R) m ∧
      ∀ (ar' tmp' rr' scr' : List (BitVec 32)) (m' : Mem 64),
        let vs' := (((vs.set .arena ar').set .tmp_lits tmp').set .red_refs rr').set
          .scratch_buf scr'
        ArrLensOk h vivSortSiftArrs vs' →
        ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar' →
        ArenaVarsNodup h.arena_len.toNat ar' →
        ArenaPermEq h.arena_len.toNat vs.arena ar' →
        (Spec.Arena.arenaLargeSrchOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena →
          Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar' h.arena_len.toNat) ar') →
        (∀ k < bn.toNat, (rr'[k]?.getD 0#32).toNat ∈
          arenaClauseRefs ar' h.arena_len.toNat) →
        (mode ≠ 10#64 → ar' = vs.arena ∧ tmp' = vs.tmp_lits) →
        (Eq (h.At hp) ⋆ ArrSet h vivSortSiftArrs vs' ⋆ R) m' →
        Q () m'

theorem vivSortSiftSpec_xfree : Spec.XFree vivSortSiftSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Vivify
