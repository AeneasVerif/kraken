/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_popcnt32
public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `vg_popcnt32` (`Vibesat.Proofs.XorGaussWasm.vg_popcnt32`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm

open LeanQbe.T
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm

/-- WP soundness proof for `vg_popcnt32` against `vgPopcnt32Spec`. -/
public theorem vg_popcnt32_wp (Γ : Env) :
    ∀ a m Q X, vgPopcnt32Spec a m Q X → Func.wp Γ Part1.vg_popcnt32_body a m Q X := by
  rintro ⟨x, ⟨⟩⟩ m Q X hQ
  unfold Func.wp Part1.vg_popcnt32_body
  sym =>
    fsteps
    tactic => exact hQ

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
