/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base

/-!
# Specification of `kissat_def_kitten_analyze_fallback`
(`Spec.Definition.kissat_def_kitten_analyze_fallback`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Definition

open LeanQbe.T

/-- Canonical `FullMem`-free contract for `kissat_def_kitten_analyze_fallback`. -/
@[expose] def defKittenAnalyzeFallbackSpec : Spec [i64, i32] [.bool] :=
  fun (pk, _confl_cid, ()) m Q _ =>
    ∃ (slab : List (BitVec 32)) (R : Mem 64 → Prop),
      K6BufOk slab ∧ (array (t := i32) pk slab ⋆ R) m ∧
      ∀ (ok : Bool) slab' m',
        K6BufOk slab' → slab'.length = slab.length →
        slab'[khNv]? = slab[khNv]? → slab'[khOrigNc]? = slab[khOrigNc]? →
        slab'[khAcap]? = slab[khAcap]? →
        (slab[khNc]?.getD 0#32).toNat ≤ (slab'[khNc]?.getD 0#32).toNat →
        (∀ cid < (slab[khNc]?.getD 0#32).toNat, slab'[2400 + cid]? = slab[2400 + cid]?) →
        (array (t := i32) pk slab' ⋆ R) m' → Q (ok, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Definition
