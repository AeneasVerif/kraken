/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.Base

/-!
# Specification of `vg_expected_mask` (`Vibesat.Spec.XorGaussWasm.vg_expected_mask`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm

open LeanQbe.T

/-- Pure `k ∈ 2..5` XOR truth-table parity mask lookup (`vgExpectedMask`). -/
@[expose] def vgExpectedMaskSpec : Spec [i32, i32] [i32] :=
  fun (k, rhs, ()) m Q _ => Q (vgExpectedMask k rhs, ()) m

theorem vgExpectedMaskSpec_xfree : Spec.XFree vgExpectedMaskSpec := by xfree

end LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
