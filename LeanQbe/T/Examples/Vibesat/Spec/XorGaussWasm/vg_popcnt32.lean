/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.Base

/-!
# Specification of `vg_popcnt32` (`Vibesat.Spec.XorGaussWasm.vg_popcnt32`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm

open LeanQbe.T

/-- Pure SWAR 32-bit Hamming weight (`swarPopcnt32`). -/
@[expose] def vgPopcnt32Spec : Spec [i32] [i32] :=
  fun (x, ()) m Q _ => Q (swarPopcnt32 x, ()) m

theorem vgPopcnt32Spec_xfree : Spec.XFree vgPopcnt32Spec := by xfree

end LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
