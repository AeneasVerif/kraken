/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Tiers.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `kissat_add_ticks` (`Spec.Tiers.kissat_add_ticks`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Tiers

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint specification of `kissat_add_ticks(h, ticks)`:
owns only `FullHdr` and `M6HdrExt`, updating them to `addTicksHdr h ticks` and
`addTicksExt h.switched h.probing h.stable ext ticks`. -/
@[expose] def addTicksSpec : Spec [i64, i64] [] :=
  fun (hp, ticks, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m ∧
      ∀ m',
        (Eq ((addTicksHdr h ticks).At hp) ⋆
          array64 (hp - 2304#64) (addTicksExt h.switched h.probing h.stable ext ticks) ⋆ R) m' →
        Q () m'

theorem addTicksSpec_xfree : Spec.XFree addTicksSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Tiers
