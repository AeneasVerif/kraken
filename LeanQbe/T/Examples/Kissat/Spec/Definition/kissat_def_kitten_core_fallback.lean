/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base

/-!
# Specification of `kissat_def_kitten_core_fallback`
(`Spec.Definition.kissat_def_kitten_core_fallback`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Definition

open LeanQbe.T

/-- Canonical `FullMem`-free contract for `kissat_def_kitten_core_fallback`. -/
@[expose] def defKittenCoreFallbackSpec : Spec [i64] [] :=
  fun (pk, ()) m Q _ =>
    ∃ (slab : List (BitVec 32)) (R : Mem 64 → Prop),
      K6BufOk slab ∧ (array (t := i32) pk slab ⋆ R) m ∧
      ∀ slab' m', slab'.length = slab.length →
        (∀ idx < slab.length,
          (idx < 416 ∨ (480 ≤ idx ∧ idx < 2144) ∨ 2400 ≤ idx) →
          slab'[idx]? = slab[idx]?) →
        (∀ cid < (slab[khNc]?.getD 0#32).toNat,
          let m0 := slab[2144 + cid]?.getD 0#32
          let m1 := slab'[2144 + cid]?.getD 0#32
          (m1 &&& 0xFFFF#32) = (m0 &&& 0xFFFF#32) ∧
            (m1 &&& 0x40000000#32) = (m0 &&& 0x40000000#32)) →
        (array (t := i32) pk slab' ⋆ R) m' → Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Definition
