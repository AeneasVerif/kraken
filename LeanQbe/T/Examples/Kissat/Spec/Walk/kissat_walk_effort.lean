/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk.Base

/-!
# Specification of `kissat_walk_effort` (`Spec.Walk.kissat_walk_effort`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Walk

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Tiers

/-- Read-only `0`-array (`+ M6HdrExt`) specification of `kissat_walk_effort(h, max_flips)`. -/
@[expose] def walkEffortSpec : Spec [i64, i64] [i64] :=
  fun (hp, _, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m ∧
      ∀ (r : BitVec 64) (ext' : List (BitVec 64)) (m' : Mem 64),
        M6Geom hp ext' → M6ExtW2aRel ext ext' →
        (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ R) m' → Q (r, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Walk
