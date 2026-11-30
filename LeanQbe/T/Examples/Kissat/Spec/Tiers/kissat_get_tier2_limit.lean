/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Tiers.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `kissat_get_tier2_limit` (`Spec.Tiers.kissat_get_tier2_limit`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Tiers

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint specification of `kissat_get_tier2_limit(h, vivify_mode)`:
owns only `FullHdr` and `M6HdrExt`, ensuring initialization and returning `getTier2Val`. -/
@[expose] def getTier2LimitSpec : Spec [i64, .bool] [i64] :=
  fun (hp, vivify_mode, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m ∧
      ∀ m',
        (Eq (h.At hp) ⋆ array64 (hp - 2304#64) (m6Ensure h.switched ext) ⋆ R) m' →
        Q (getTier2Val h.switched ext vivify_mode, ()) m'

theorem getTier2LimitSpec_xfree : Spec.XFree getTier2LimitSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Tiers
