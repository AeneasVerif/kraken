/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base

/-!
# Specification of `kissat_def_kitten_propagate_fallback`
(`Spec.Definition.kissat_def_kitten_propagate_fallback`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Definition

open LeanQbe.T

/-- Canonical `FullMem`-free contract for `kissat_def_kitten_propagate_fallback`. -/
@[expose] def defKittenPropagateFallbackSpec : Spec [i64] [i32] :=
  fun (pk, ()) m Q _ =>
    ∃ (slab : List (BitVec 32)) (R : Mem 64 → Prop),
      K6BufOk slab ∧ (array (t := i32) pk slab ⋆ R) m ∧
      ∀ r slab' m',
        K6BufOk slab' → slab'.length = slab.length →
        slab'[khNv]? = slab[khNv]? → slab'[khNc]? = slab[khNc]? →
        slab'[khOrigNc]? = slab[khOrigNc]? → slab'[khAcap]? = slab[khAcap]? →
        (∀ cid < 256, slab'[1888 + cid]? = slab[1888 + cid]? ∧
          slab'[2144 + cid]? = slab[2144 + cid]? ∧
          slab'[2400 + cid]? = slab[2400 + cid]?) →
        (array (t := i32) pk slab' ⋆ R) m' → Q (r, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Definition
