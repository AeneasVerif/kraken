/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Substitute.Base

/-!
# Specification of `kissat_substitute_clauses` (`Spec.Substitute.kissat_substitute_clauses`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Spec.Substitute

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Exact `27`-array (`substClausesArrs`) + `M6HdrExt` specification of
`kissat_substitute_clauses(h)`:
scans all non-garbage arena clauses (`sz ≥ 3`), substitutes literals via `repr` and level-0
`values`,
deduplicates and detects tautologies with `lit_mark` (restoring `LitMarkZero`), marks satisfied,
tautological, or `≤ 2`-literal clauses garbage (recording units and calling
`kissat_new_binary_clause_raw`), shrinks larger clauses in place, assigns units, and propagates via
`kissat_search_propagate`. -/
@[expose] public def substClausesSpec : Spec [i64] [.bool] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SubstHdrBounds h ∧ ArrLensOk h substClausesArrs vs ∧
      SubstRewriteInvW F0 F_cur h vs ∧ DenseWatchLargeOk (h.set_oom 1#64) vs ∧
      (h.oom = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
        arenaWatchLargePairs vs.watch_stk
          (watchOff vs.watch_vec l) (watchSize vs.watch_vec l) = []) ∧
      ReprEquiv F_cur h.cur_vars.toNat vs.repr ∧
      (SubstM6Mem hp h ext substClausesArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → M6ExtW2aRel ext ext' → DenseHdrFrame h h' → SubstHdrBounds h' →
        ArrLensOk h' substClausesArrs vs' →
        SubstRewriteInvW F0 F_cur h' vs' → DenseWatchLargeOk (h'.set_oom 1#64) vs' →
        h'.fuel.toNat ≤ h.fuel.toNat →
        h'.arena_len = h.arena_len →
        h'.first_reducible = h.first_reducible →
        arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat →
        ReprEquiv F_cur h'.cur_vars.toNat vs'.repr →
        (ok = false → F0.Unsat) →
        ((∀ l < 2 * h.cur_vars.toNat,
          arenaWatchLargePairs vs.watch_stk
            (watchOff vs.watch_vec l) (watchSize vs.watch_vec l) = []) →
          ∀ l < 2 * h'.cur_vars.toNat,
            arenaWatchLargePairs vs'.watch_stk
              (watchOff vs'.watch_vec l) (watchSize vs'.watch_vec l) = []) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (SubstM6Mem hp h' ext' substClausesArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Substitute
