/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_to_u64
public import LeanQbe.T.Examples.Kissat.Src.Float64
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep

/-!
# WP Soundness Proof for `f64u_to_u64` (`Proofs.Float64.f64u_to_u64`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Float64

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Src.Float64

public theorem f64u_to_u64_wp (Γ : Env) :
    ∀ a m Q X, f64uToU64Spec a m Q X → Func.wp Γ f64u_to_u64_body a m Q X := by
  rintro ⟨a, ⟨⟩⟩ m Q X hQ
  unfold Func.wp f64u_to_u64_body
  sym =>
    fsteps_nogrp

end LeanQbe.T.Examples.Kissat.Proofs.Float64
