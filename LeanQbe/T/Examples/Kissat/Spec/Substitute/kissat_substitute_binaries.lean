/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Substitute.Base

/-!
# Specification of `kissat_substitute_binaries` (`Spec.Substitute.kissat_substitute_binaries`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Spec.Substitute

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Exact `22`-array (`substBinsArrs`) specification of `kissat_substitute_binaries(h)`:
rewrites every binary watch slice according to `repr`, deduplicating kept binaries, clearing
`lit_mark`, trimming watch tails, and emitting rewritten units/binaries via `kissat_assign_unit` /
`kissat_new_binary_clause`. -/
@[expose] public def substBinsSpec : Spec [i64] [.bool] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      SubstHdrBounds h ∧ ArrLensOk h substBinsArrs vs ∧
      SubstRewriteInvW F0 F_cur h vs ∧ DenseWatchLargeOk (h.set_oom 1#64) vs ∧
      ReprEquiv F_cur h.cur_vars.toNat vs.repr ∧
      (SubstMem hp h substBinsArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        DenseHdrFrame h h' → SubstHdrBounds h' → ArrLensOk h' substBinsArrs vs' →
        SubstRewriteInvW F0 F_cur h' vs' → DenseWatchLargeOk (h'.set_oom 1#64) vs' →
        h'.fuel = h.fuel →
        h'.arena_len = h.arena_len → vs'.arena = vs.arena →
        ReprEquiv F_cur h'.cur_vars.toNat vs'.repr → (ok = false → F0.Unsat) →
        (SubstMem hp h' substBinsArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Substitute
