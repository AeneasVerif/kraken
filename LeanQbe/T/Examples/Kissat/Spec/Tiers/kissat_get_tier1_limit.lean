/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Tiers.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `kissat_get_tier1_limit` (`Spec.Tiers.kissat_get_tier1_limit`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Tiers

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint specification of `kissat_get_tier1_limit(h, vivify_mode)`:
owns only `FullHdr` and `M6HdrExt`, ensuring initialization and returning `getTier1Val`. -/
@[expose] def getTier1LimitSpec : Spec [i64, .bool] [i64] :=
  fun (hp, vivify_mode, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m ∧
      ∀ m',
        (Eq (h.At hp) ⋆ array64 (hp - 2304#64) (m6Ensure h.switched ext) ⋆ R) m' →
        Q (getTier1Val h.switched h.stable ext vivify_mode, ()) m'

theorem getTier1LimitSpec_xfree : Spec.XFree getTier1LimitSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Tiers
