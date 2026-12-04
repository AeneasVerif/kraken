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

/-- Read-only `0`-array specification of `kissat_walk_effort(h, max_flips)`. -/
@[expose] def walkEffortSpec : Spec [i64, i64] [i64] :=
  fun (hp, _, ()) m Q _ =>
    ∃ (h : FullHdr) (R : Mem 64 → Prop),
      (Eq (h.At hp) ⋆ R) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (Eq (h.At hp) ⋆ R) m' → Q (r, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Walk
