/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Tiers.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `kissat_tiers_ensure_init` (`Spec.Tiers.kissat_tiers_ensure_init`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Tiers

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec.Config

/-- Minimal-footprint specification of `kissat_tiers_ensure_init(h)`:
parameterized over `init` (`init = true` needs only `array64 (hp - 2304#64) ext`; `init = false`
also includes `cell64 (hp + 560#64) sw` for cold initialization) and updates `ext` to
`m6Ensure sw ext`. -/
@[expose] def tiersEnsureInitSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (init : Bool) (sw : BitVec 64) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6ExtOk ext ∧ (init = true → M6ExtInitOk ext) ∧
      (wmMem init hp sw ext ⋆ R) m ∧
      ∀ m', (wmMem init hp sw (m6Ensure sw ext) ⋆ R) m' → Q () m'

theorem tiersEnsureInitSpec_xfree : Spec.XFree tiersEnsureInitSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Tiers
