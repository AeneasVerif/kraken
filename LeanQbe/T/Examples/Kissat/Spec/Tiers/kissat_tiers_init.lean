/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Tiers.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `kissat_tiers_init` (`Spec.Tiers.kissat_tiers_init`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Tiers

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec.Config

/-- Minimal-footprint specification of `kissat_tiers_init(h)`:
owns `M6HdrExt` (`array64 (hp - 2304#64) ext`) and `h->switched` (`cell64 (hp + 560#64) sw`),
leaves `sw` untouched, and initializes `ext` to `m6InitExt sw`. -/
@[expose] def tiersInitSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (sw : BitVec 64) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6ExtOk ext ∧ (wmMem false hp sw ext ⋆ R) m ∧
      ∀ m', (wmMem false hp sw (m6InitExt sw) ⋆ R) m' → Q () m'

theorem tiersInitSpec_xfree : Spec.XFree tiersInitSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Tiers
