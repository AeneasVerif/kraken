/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Vivify.Base

/-!
# Specification of `kissat_vivify_tier_match` (`Spec.Vivify.kissat_vivify_tier_match`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Vivify

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Zero-array header-only specification of `kissat_vivify_tier_match(h, hdr, tier_mode)`:
read-only tier filter predicate. -/
@[expose] def vivTierMatchSpec : Spec [i64, i32, i64] [.bool] :=
  fun (hp, _hdr, _tier_mode, ()) m Q _ =>
    ∃ (h : FullHdr) (R : Mem 64 → Prop),
      (Eq (h.At hp) ⋆ R) m ∧ ∀ r : Bool, Q (r, ()) m

theorem vivTierMatchSpec_xfree : Spec.XFree vivTierMatchSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Vivify
