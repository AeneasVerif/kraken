/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_clause_lines
public import LeanQbe.T.Examples.Kissat.Src.Factor
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# FrameCalc WP Soundness Proof for `kissat_factor_clause_lines`
(`Proofs.Factor.kissat_factor_clause_lines`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Factor

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Factor
open LeanQbe.T.Examples.Kissat.Src.Factor

/-- FrameCalc WP soundness proof for `kissat_factor_clause_lines`. -/
public theorem kissat_factor_clause_lines_wp (Γ : Env) :
    ∀ a m Q X, factorClauseLinesSpec a m Q X →
      Func.wp Γ kissat_factor_clause_lines_body a m Q X := by
  rintro ⟨n, ⟨⟩⟩ m Q X hQ
  unfold factorClauseLinesSpec at hQ
  unfold Func.wp kissat_factor_clause_lines_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hn : n = 0#64 := by assumption
        simpa [factorClauseLines, hn] using hQ
    · ftactic =>
        have hn : n ≠ 0#64 := by assumption
        simpa [factorClauseLines, hn] using hQ

end LeanQbe.T.Examples.Kissat.Proofs.Factor
