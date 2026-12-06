/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Parse.Deps
public import LeanQbe.T.Examples.Kissat.Spec.Parse.kissat_parse_dimacs_body
public import LeanQbe.T.Examples.Kissat.Spec.Parse.kissat_parse_dimacs_body_impl
public import LeanQbe.T.Examples.Kissat.Src.Parse
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# FrameCalc WP Soundness Proof for `kissat_parse_dimacs_body`
(`Proofs.Parse.kissat_parse_dimacs_body`)

Verifies `Src.Parse.kissat_parse_dimacs_body_body` against `Spec.Parse.parseDimacsBodySpec`
(`set_option framecalc.check true`, zero `Proof.*` imports, zero `FullMem`, zero `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Parse

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Src.Parse
open LeanQbe.T.Examples.Kissat.Spec.Parse

/-- Spec-polymorphic wrapper WP for `kissat_parse_dimacs_body` delegating to
`kissat_parse_dimacs_body_impl`. -/
public theorem kissat_parse_dimacs_body_wrap {Sp : Spec [i64, i64] [i64]} {Γ : Env}
    (hImpl : Γ.Has "kissat_parse_dimacs_body_impl" Sp) :
    ∀ a m Q X, Sp a m Q X →
      Func.wp Γ kissat_parse_dimacs_body_body a m Q X := by
  rintro ⟨hp, cend, ⟨⟩⟩ m Q X hspec
  unfold Func.wp kissat_parse_dimacs_body_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ ?_
      dsimp only [LeanQbe.T.vals, Arg.val]
      apply hImpl
      exact hspec

/-- Parametric WP soundness for `kissat_parse_dimacs_body` with frame `F`. -/
public theorem kissat_parse_dimacs_body_framed {F : ParseExtraFrame} {Γ : Env}
    (hImpl : Γ.Has "kissat_parse_dimacs_body_impl" (parseDimacsBodySpecWith F)) :
    ∀ a m Q X, parseDimacsBodySpecWith F a m Q X →
      Func.wp Γ kissat_parse_dimacs_body_body a m Q X := by
  rintro ⟨hp, cend, ⟨⟩⟩ m Q X hspec
  unfold Func.wp kissat_parse_dimacs_body_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ ?_
      dsimp only [LeanQbe.T.vals, Arg.val]
      apply hImpl
      exact hspec

/-- WP soundness proof for `kissat_parse_dimacs_body` against `Spec.Parse.parseDimacsBodySpec`. -/
public theorem kissat_parse_dimacs_body_wp {Γ : Env}
    (hImpl : Γ.Has "kissat_parse_dimacs_body_impl" parseDimacsBodyImplSpec) :
    ∀ a m Q X, parseDimacsBodySpec a m Q X →
      Func.wp Γ kissat_parse_dimacs_body_body a m Q X := by
  rintro ⟨hp, cend, ⟨⟩⟩ m Q X hspec
  unfold Func.wp kissat_parse_dimacs_body_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ ?_
      dsimp only [LeanQbe.T.vals, Arg.val]
      apply hImpl
      exact hspec

end LeanQbe.T.Examples.Kissat.Proofs.Parse
