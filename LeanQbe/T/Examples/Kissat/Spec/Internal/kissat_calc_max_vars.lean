/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Internal.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `kissat_calc_max_vars` (`Spec.Internal.kissat_calc_max_vars`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Internal

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref

/-- Small-footprint contract for `kissat_calc_max_vars(avail, mv, nc, f0)`. -/
@[expose] def kissatCalcMaxVarsSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (avail, mv, nc, f0, ()) m Q _ =>
    mv.toNat < dimacsBound ∧ nc.toNat < dimacsBound ∧
    f0.toNat = fullFixedBytes mv.toNat ∧ f0.toNat + nc.toNat * 40 + 136 ≤ avail.toNat ∧
    ∀ r : BitVec 64, mv.toNat ≤ r.toNat → r.toNat < 2 * dimacsBound →
      fullFixedBytes r.toNat + nc.toNat * 40 + 136 ≤ avail.toNat → Q (r, ()) m

theorem kissatCalcMaxVarsSpec_xfree : Spec.XFree kissatCalcMaxVarsSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Internal
