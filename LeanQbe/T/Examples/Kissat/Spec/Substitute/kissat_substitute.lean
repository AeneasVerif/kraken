/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Substitute.Base

/-!
# Specification of `kissat_substitute` (`Spec.Substitute.kissat_substitute`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Spec.Substitute

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Exact `31`-array (`substArrs`) + `M6HdrExt` specification of `kissat_substitute(h)`:
backtracks to decision level `0` if needed, runs up to `2` rounds of Tarjan SCC representative
discovery, variable elimination, binary and clause rewriting, sparse collection, and BCP, returning
`1#64` (preserving `SubstSparseInv` at level `0`) or `20#64` (`F0.Unsat`). -/
@[expose] public def substituteSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SubstHdrBounds h ∧ ArrLensOk h substArrs vs ∧
      SubstSparseInv F0 h vs ∧ ((h.oom = 0#64 ∨ h.cur_level ≠ 0#64) → DenseWatchLargeOk h vs) ∧
      (SubstM6Mem hp h ext substArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → M6ExtW2aRel ext ext' → SubstHdrFrame h h' → SubstHdrBounds h' →
        ArrLensOk h' substArrs vs' → SubstSparseInv F0 h' vs' →
        (r = 1#64 → h'.oom = 0#64 → DenseWatchLargeOk h' vs') → h'.cur_level = 0#64 →
        h'.fuel.toNat ≤ h.fuel.toNat → (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (SubstM6Mem hp h' ext' substArrs vs' ⋆ R) m' →
        Q (r, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Substitute
