/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_tier_match
public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `kissat_vivify_tier_match` (`Proofs.Vivify.kissat_vivify_tier_match`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Src.Vivify

/-- WP soundness proof for `kissat_vivify_tier_match` against `vivTierMatchSpec`. -/
public theorem kissat_vivify_tier_match_wp (Γ : Env) :
    ∀ a m Q X, vivTierMatchSpec a m Q X →
      Func.wp Γ kissat_vivify_tier_match_body a m Q X := by
  rintro ⟨hp, hdr, tier_mode, ⟨⟩⟩ m Q X ⟨h, R, hm, hQ⟩
  unfold Func.wp kissat_vivify_tier_match_body
  sym =>
    fsteps
    all_goals ftactic => exact hQ _

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
