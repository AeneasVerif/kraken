/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Watch.Base

/-!
# Specification of `kissat_has_ternary` (`Spec.Watch.kissat_has_ternary`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Watch

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint (`4`-array, read-only) specification of `kissat_has_ternary(h, a, b, c)`:
scans the shortest watch list among `a, b, c` at level 0 and returns `true` only when a live
non-satisfied clause witnesses `F_cur ⊨ [a, b, c]` for distinct `a, b, c`. -/
@[expose] def hasTernarySpec : Spec [i64, i32, i32, i32] [.bool] :=
  fun (hp, a, b, cl, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      WatchArenaBounds h ∧
      ArrLensOk h hasTernaryArrs vs ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
        vs.arena vs.watch_vec vs.watch_stk ∧
      WatchLevel0ValsSound F_cur h.cur_vars.toNat vs.values ∧
      a.toNat < 2 * h.cur_vars.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h hasTernaryArrs vs ⋆ R) m ∧
      ∀ ok : Bool,
        (ok = true →
          a ≠ b → a ≠ cl → b ≠ cl →
          (cnfOfClauses F_cur).EntailsClause (cnfClause [a.toNat, b.toNat, cl.toNat])) →
        Q (ok, ()) m

end LeanQbe.T.Examples.Kissat.Spec.Watch
