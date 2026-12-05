/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64s_add
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_add
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_sub
public import LeanQbe.T.Examples.Kissat.Src.Float64
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Float64.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep

/-!
# WP Soundness Proof for `f64s_add` (`Proofs.Float64.f64s_add`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Float64

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Src.Float64

local macro "f64_step" : grind =>
  `(grind| (
    fsteps_nogrp
    all_goals try fcall
    all_goals try ftactic =>
      refine wp_pure_group (fun _ _ => ?_) (fun _ _ => ?_) <;> try rw [Blocks.get_here]))

/-- FrameCalc WP soundness proof for `f64s_add` against `Spec.Float64.f64sAddSpec`. -/
public theorem f64s_add_wp (Γ : Env)
    (hAdd : Γ.Has "f64u_add" f64uAddSpec)
    (hSub : Γ.Has "f64u_sub" f64uSubSpec) :
    ∀ a m Q X, f64sAddSpec a m Q X → Func.wp Γ f64s_add_body a m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ m Q X hQ
  unfold Func.wp f64s_add_body
  sym =>
    f64_step
    all_goals try f64_step
    all_goals try f64_step
    all_goals try f64_step

end LeanQbe.T.Examples.Kissat.Proofs.Float64
