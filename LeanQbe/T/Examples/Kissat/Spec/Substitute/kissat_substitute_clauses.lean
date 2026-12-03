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

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Exact `20`-array (`substClausesArrs`) specification of `kissat_substitute_clauses(h)`:
scans all non-garbage arena clauses (`sz ≥ 3`), substitutes literals via `repr`, deduplicates and
detects tautologies with `lit_mark` (restoring `LitMarkZero`), marks tautological or `≤ 2`-literal
clauses garbage (assigning units or adding binaries), and shrinks larger clauses in place with
`PH_SHRK` preservation. -/
@[expose] public def substClausesSpec : Spec [i64] [.bool] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      SubstHdrBounds h ∧ ArrLensOk h substClausesArrs vs ∧
      SubstRewriteInvW F0 F_cur h vs ∧ DenseWatchLargeOk (h.set_oom 1#64) vs ∧
      ReprEquiv F_cur h.cur_vars.toNat vs.repr ∧
      (SubstMem hp h substClausesArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        DenseHdrFrame h h' → SubstHdrBounds h' → ArrLensOk h' substClausesArrs vs' →
        SubstRewriteInvW F0 F_cur h' vs' → DenseWatchLargeOk (h'.set_oom 1#64) vs' →
        h'.fuel = h.fuel →
        h'.arena_len = h.arena_len →
        arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat →
        (ok = false → F0.Unsat) →
        (SubstMem hp h' substClausesArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Substitute
