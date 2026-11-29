/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Internal.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `kissat_calc_scratch_cap` (`Spec.Internal.kissat_calc_scratch_cap`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Internal

open LeanQbe.T

/-- Small-footprint contract for `kissat_calc_scratch_cap(rem)`. -/
@[expose] def kissatCalcScratchCapSpec : Spec [i64] [i64] := fun (rem, ()) m Q _ =>
  ∀ r : BitVec 64, r.toNat ≤ 67108864 → (rem.toNat < 8192 → r = 0#64) →
    4 * r.toNat ≤ rem.toNat / 4 → Q (r, ()) m

theorem kissatCalcScratchCapSpec_xfree : Spec.XFree kissatCalcScratchCapSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Internal
