/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base

/-!
# Specification of `kissat_def_kitten_analyze_clause_fallback`
(`Spec.Definition.kissat_def_kitten_analyze_clause_fallback`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Definition

open LeanQbe.T

/-- Canonical `FullMem`-free contract for `kissat_def_kitten_analyze_clause_fallback`. -/
@[expose] def defKittenAnalyzeClauseFallbackSpec : Spec [i64, i32, i32] [] :=
  fun (pk, _cid, _skip_v, ()) m Q _ =>
    ∃ (slab : List (BitVec 32)) (R : Mem 64 → Prop),
      K6BufOk slab ∧ (array (t := i32) pk slab ⋆ R) m ∧
      ∀ slab' m', slab'.length = slab.length →
        (∀ idx < slab.length, idx ≠ khNana → idx ≠ khNkl → idx ≠ khNres → idx ≠ khOpen →
          (idx < 416 ∨ 608 ≤ idx) → (idx < 2784 ∨ 2912 ≤ idx) →
          slab'[idx]? = slab[idx]?) →
        (array (t := i32) pk slab' ⋆ R) m' → Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Definition
