/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Bump
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_mul
public import LeanQbe.T.Examples.Kissat.Spec.Bump.kissat_rescale_scores
public import LeanQbe.T.Examples.Kissat.Spec.Bump.kissat_bump_score_increment
public import LeanQbe.T.Examples.Kissat.Proofs.Bump.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_bump_score_increment`
(`Proofs.Bump.kissat_bump_score_increment`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Bump

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Bump
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Bump

/-- Framed WP soundness proof for `kissat_bump_score_increment`. -/
public theorem kissat_bump_score_increment_wp_framed (Γ : Env)
    (P : BitVec 64 → FullHdr → List (BitVec 64) → (Mem 64 → Prop) → Prop)
    (hP_scinc : ∀ hp h sc R v, P hp h sc R → P hp (h.set_scinc v) sc R)
    (hMul : Γ.Has "f64u_mul" f64uMulSpec)
    (hRescale : Γ.Has "kissat_rescale_scores" (BumpScoreCallSpecWith P)) :
    ∀ a m Q X, BumpScoreCallSpecWith P a m Q X →
      Func.wp Γ kissat_bump_score_increment_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, sc, R, hok, hP, hm, hQ⟩
  unfold Func.wp kissat_bump_score_increment_body
  sym =>
    fsteps_nogrp
    ftactic =>
      c0_hcall hMul
      dsimp only [f64uMulSpec]
      intro ninc
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_group
            (fun _ m2 => ∃ scinc2 sc2, sc2.length = sc.length ∧
              (Eq ((h.set_scinc scinc2).At hp) ⋆ array64 h.score sc2 ⋆ R) m2)
            (fun _ _ m2 ⟨scinc2, sc2, hlen2, hm2⟩ => by
              sym =>
                fsteps_nogrp
                ftactic => exact hQ scinc2 sc2 m2 hlen2 hm2)
            (fun J1 hJ1 => by
              sym =>
                fsteps_nogrp
                · ftactic =>
                    c0_hcall hRescale
                    refine ⟨h.set_scinc ninc, sc, R, ⟨hok.cur_vars_le, hok.sc_lt⟩,
                      hP_scinc hp h sc R ninc hP, by framecalc, fun scinc' sc' m' hlen' hm' => by
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine ⟨scinc', sc', hlen', ?_⟩
                            have hss : (h.set_scinc ninc).set_scinc scinc' = h.set_scinc scinc' :=
                              by cases h; rfl
                            rw [← hss]; exact hm'⟩
                · ftactic => exact ⟨ninc, sc, rfl, by framecalc⟩)

/-- WP soundness proof for `kissat_bump_score_increment` against `bumpScoreIncrementSpec`. -/
public theorem kissat_bump_score_increment_wp (Γ : Env)
    (hMul : Γ.Has "f64u_mul" f64uMulSpec)
    (hRescale : Γ.Has "kissat_rescale_scores" rescaleScoresSpec) :
    ∀ a m Q X, bumpScoreIncrementSpec a m Q X →
      Func.wp Γ kissat_bump_score_increment_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, sc, R, hok, hm, hQ⟩
  exact kissat_bump_score_increment_wp_framed Γ (fun _ _ _ _ => True) (fun _ _ _ _ _ h => h) hMul
    (by
      rintro ⟨hp', ⟨⟩⟩ m0 Q0 X0 ⟨h0, sc0, R0, hok0, _, hm0, hQ0⟩
      exact hRescale (hp', ()) m0 Q0 X0 ⟨h0, sc0, R0, hok0, hm0, hQ0⟩)
    (hp, ()) m Q X ⟨h, sc, R, hok, trivial, hm, hQ⟩

end LeanQbe.T.Examples.Kissat.Proofs.Bump
