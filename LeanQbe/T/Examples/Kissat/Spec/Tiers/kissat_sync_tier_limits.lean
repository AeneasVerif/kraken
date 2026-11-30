/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Tiers.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `kissat_sync_tier_limits` (`Spec.Tiers.kissat_sync_tier_limits`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Tiers

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint specification of `kissat_sync_tier_limits(h)`:
owns only `FullHdr` and `M6HdrExt`, ensuring initialization and syncing `tier1`/`tier2`. -/
@[expose] def syncTierLimitsSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m ∧
      ∀ m',
        (Eq ((syncTierHdr h.switched h ext).At hp) ⋆
          array64 (hp - 2304#64) (m6Ensure h.switched ext) ⋆ R) m' →
        Q () m'

theorem syncTierLimitsSpec_xfree : Spec.XFree syncTierLimitsSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Tiers
