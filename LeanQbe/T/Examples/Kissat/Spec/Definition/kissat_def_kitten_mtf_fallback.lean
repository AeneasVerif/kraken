/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base

/-!
# Specification of `kissat_def_kitten_mtf_fallback`
(`Spec.Definition.kissat_def_kitten_mtf_fallback`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Definition

open LeanQbe.T

/-- Canonical `FullMem`-free contract for `kissat_def_kitten_mtf_fallback`. -/
@[expose] def defKittenMtfFallbackSpec : Spec [i64, i32] [] :=
  fun (pk, _v, ()) m Q _ =>
    ∃ (slab : List (BitVec 32)) (R : Mem 64 → Prop),
      k6Fixed ≤ slab.length ∧ (array (t := i32) pk slab ⋆ R) m ∧
      ∀ slab' m', slab'.length = slab.length →
        (∀ idx < slab.length, idx ≠ khQfirst → idx ≠ khQlast → idx ≠ khQsearch → idx ≠ khQstamp →
          (idx < 160 ∨ 352 ≤ idx) → slab'[idx]? = slab[idx]?) →
        (array (t := i32) pk slab' ⋆ R) m' → Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Definition
