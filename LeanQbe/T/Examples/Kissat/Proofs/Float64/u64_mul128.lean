/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Float64.u64_mul128
public import LeanQbe.T.Examples.Kissat.Src.Float64
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep

/-!
# WP Soundness Proof for `u64_mul128` (`Proofs.Float64.u64_mul128`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Float64

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Src.Float64

public theorem u64_mul128_wp (Γ : Env) :
    ∀ a m Q X, u64Mul128Spec a m Q X → Func.wp Γ u64_mul128_body a m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ m Q X hQ
  unfold Func.wp u64_mul128_body
  sym =>
    fsteps_nogrp

end LeanQbe.T.Examples.Kissat.Proofs.Float64
