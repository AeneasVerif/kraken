/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base

/-!
# Specification of `kissat_def_kitten_solve_fallback`
(`Spec.Definition.kissat_def_kitten_solve_fallback`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Definition

open LeanQbe.T

/-- Canonical `FullMem`-free contract for `kissat_def_kitten_solve_fallback`. -/
@[expose] def defKittenSolveFallbackSpec : Spec [i64, i64, i32] [i64] :=
  fun (hp, pk, _tick_lim, ()) m Q _ =>
    ∃ (hdrWords : List (BitVec 64)) (slab : List (BitVec 32)) (R : Mem 64 → Prop),
      hdrWords.length = hdrTailLen ∧ K6BufOk slab ∧
      (array64 (hp + 32) hdrWords ⋆ array (t := i32) pk slab ⋆ R) m ∧
      ∀ r fuel' slab' m',
        fuel'.toNat ≤ (hdrWords[hdrFuelIdx]?.getD 0#64).toNat →
        K6BufOk slab' → slab'.length = slab.length →
        slab'[khNv]? = slab[khNv]? →
        (slab[khNc]?.getD 0#32).toNat ≤ (slab'[khNc]?.getD 0#32).toNat →
        slab'[khOrigNc]? = slab[khOrigNc]? → slab'[khAcap]? = slab[khAcap]? →
        (∀ cid < (slab[khNc]?.getD 0#32).toNat, slab'[2400 + cid]? = slab[2400 + cid]?) →
        (array64 (hp + 32) (hdrWords.set hdrFuelIdx fuel') ⋆ array (t := i32) pk slab' ⋆ R) m' →
        Q (r, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Definition
