/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_init_header
public import LeanQbe.T.Examples.Kissat.Src.Internal
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `kissat_init_header` (`Proofs.Internal.kissat_init_header`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Internal

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Src.Internal

/-- WP soundness proof for `kissat_init_header`. -/
public theorem kissat_init_header_wp (Γ : Env) :
    ∀ a m Q X, kissatInitHeaderSpec a m Q X →
      Func.wp Γ kissat_init_header_body a m Q X := by
  rintro ⟨hp, mv, max_v, fuel, ⟨⟩⟩ m Q X ⟨hd, R, hm, hQ⟩
  sym =>
    fsteps
    framecalc

end LeanQbe.T.Examples.Kissat.Proofs.Internal
