/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Bump
public import LeanQbe.T.Examples.Kissat.Spec.Bump.kissat_rescale_scores_impl
public import LeanQbe.T.Examples.Kissat.Spec.Bump.kissat_rescale_scores
public import LeanQbe.T.Examples.Kissat.Proofs.Bump.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# FrameCalc WP Proof of `kissat_rescale_scores` (`Proofs.Bump.kissat_rescale_scores`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Bump

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Bump
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Bump

/-- Framed WP soundness proof for `kissat_rescale_scores`. -/
public theorem kissat_rescale_scores_wp_framed (Γ : Env)
    (P : BitVec 64 → FullHdr → List (BitVec 64) → (Mem 64 → Prop) → Prop)
    (hImpl : Γ.Has "kissat_rescale_scores_impl" (BumpScoreCallSpecWith P)) :
    ∀ a m Q X, BumpScoreCallSpecWith P a m Q X →
      Func.wp Γ kissat_rescale_scores_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, sc, R, hok, hP, hm, hQ⟩
  unfold Func.wp kissat_rescale_scores_body
  sym =>
    fsteps_nogrp
    ftactic =>
      c0_hcall hImpl
      refine ⟨h, sc, R, hok, hP, hm, fun scinc' sc' m' hlen' hm' => ?_⟩
      sym =>
        fsteps_nogrp
        ftactic => exact hQ scinc' sc' m' hlen' hm'

/-- WP soundness proof for `kissat_rescale_scores` against `rescaleScoresSpec`. -/
public theorem kissat_rescale_scores_wp (Γ : Env)
    (hImpl : Γ.Has "kissat_rescale_scores_impl" rescaleScoresImplSpec) :
    ∀ a m Q X, rescaleScoresSpec a m Q X →
      Func.wp Γ kissat_rescale_scores_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, sc, R, hok, hm, hQ⟩
  exact kissat_rescale_scores_wp_framed Γ (fun _ _ _ _ => True)
    (by
      rintro ⟨hp', ⟨⟩⟩ m0 Q0 X0 ⟨h0, sc0, R0, hok0, _, hm0, hQ0⟩
      exact hImpl (hp', ()) m0 Q0 X0 ⟨h0, sc0, R0, hok0, hm0, hQ0⟩)
    (hp, ()) m Q X ⟨h, sc, R, hok, trivial, hm, hQ⟩

end LeanQbe.T.Examples.Kissat.Proofs.Bump
