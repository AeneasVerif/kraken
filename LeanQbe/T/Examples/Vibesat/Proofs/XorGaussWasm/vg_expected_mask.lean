/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_expected_mask
public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `vg_expected_mask` (`Vibesat.Proofs.XorGaussWasm.vg_expected_mask`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm

open LeanQbe.T
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm

/-- WP soundness proof for `vg_expected_mask` against `vgExpectedMaskSpec`. -/
public theorem vg_expected_mask_wp (Γ : Env) :
    ∀ a m Q X, vgExpectedMaskSpec a m Q X → Func.wp Γ Part1.vg_expected_mask_body a m Q X := by
  rintro ⟨k, rhs, ⟨⟩⟩ m Q X hQ
  unfold vgExpectedMaskSpec at hQ
  dsimp only at hQ
  unfold Func.wp Part1.vg_expected_mask_body
  sym =>
    fsteps <;> ftactic => simp_all [vgExpectedMask]

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
