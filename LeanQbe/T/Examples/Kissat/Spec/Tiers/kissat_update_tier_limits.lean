/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Tiers.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `kissat_update_tier_limits` (`Spec.Tiers.kissat_update_tier_limits`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Tiers

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config

/-- Small-footprint specification of `kissat_update_tier_limits(h)`:
owns only `FullHdr` and `M6HdrExt`, updating at most `h.tier1`, `h.tier2`, and `ext` (≥ word 8). -/
@[expose] def updateTierLimitsSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m ∧
      ∀ (t1' t2' : BitVec 64) (ext' : List (BitVec 64)) (m' : Mem 64),
        M6Geom hp ext' → M6ExtInitOk ext' → (M6ExtInitOk ext → M6ExtW2bPres ext ext') →
        (Eq (((h.set_tier1 t1').set_tier2 t2').At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ R) m' →
        Q () m'

theorem updateTierLimitsSpec_xfree : Spec.XFree updateTierLimitsSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Tiers
