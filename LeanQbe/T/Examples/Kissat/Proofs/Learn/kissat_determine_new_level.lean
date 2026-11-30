/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Learn.kissat_determine_new_level
public import LeanQbe.T.Examples.Kissat.Src.Learn
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `kissat_determine_new_level` (`Proofs.Learn.kissat_determine_new_level`)

FrameCalc WP soundness proof of `Src.Learn.kissat_determine_new_level_body` against
`Spec.Learn.detNewLevelSpec` (`Eq (h.At hp) ⋆ R`, header-only, `0` arrays).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Learn

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Learn
open LeanQbe.T.Examples.Kissat.Src.Learn

/-- FrameCalc WP soundness proof for `kissat_determine_new_level` against `detNewLevelSpec`. -/
public theorem kissat_determine_new_level_wp (Γ : Env) :
    ∀ xs m Q X, detNewLevelSpec xs m Q X →
      Func.wp Γ kissat_determine_new_level_body xs m Q X := by
  rintro ⟨hp, jump, ⟨⟩⟩ m Q X ⟨h, R, hm, hQ⟩
  unfold Func.wp kissat_determine_new_level_body
  sym =>
    fsteps
    · ftactic =>
        have h0 : h.cur_level = 0#64 := by assumption
        simpa [detNewLevel, h0] using hQ
    · ftactic =>
        have hne : h.cur_level ≠ 0#64 := by assumption
        have hle : h.cur_level - 1#64 ≤ jump := by assumption
        simpa [detNewLevel, hne, hle] using hQ
    · ftactic =>
        have hne : h.cur_level ≠ 0#64 := by assumption
        have hnle : ¬ (h.cur_level - 1#64 ≤ jump) := by bv_omega
        have hlt : h.chrono_levels < h.cur_level - 1#64 - jump := by bv_omega
        simpa [detNewLevel, hne, hnle, hlt] using hQ
    · ftactic =>
        have hne : h.cur_level ≠ 0#64 := by assumption
        have hnle : ¬ (h.cur_level - 1#64 ≤ jump) := by bv_omega
        have hnlt : ¬ (h.chrono_levels < h.cur_level - 1#64 - jump) := by bv_omega
        simpa [detNewLevel, hne, hnle, hnlt] using hQ

end LeanQbe.T.Examples.Kissat.Proofs.Learn
