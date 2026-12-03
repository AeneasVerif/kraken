/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Factor.Base

/-!
# Specification of `kissat_factor_steps_cap` (`Spec.Factor.kissat_factor_steps_cap`)

Pure contract for `kissat_factor_steps_cap(cap)` (`0` `Proof.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Factor

open LeanQbe.T

/-- Canonical pure contract for `kissat_factor_steps_cap(cap)`. -/
@[expose] def factorStepsCapSpec : Spec [i64] [i32] :=
  fun (cap, ()) m Q _ =>
    Q (BitVec.ofNat 32 (factorStepsCap cap.toNat), ()) m

end LeanQbe.T.Examples.Kissat.Spec.Factor
