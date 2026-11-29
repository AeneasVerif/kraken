/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.kissat_is_ws
public import LeanQbe.T.Examples.Kissat.Src.Dimacs
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `kissat_is_ws` (`Proofs.Dimacs.kissat_is_ws`)
-/

set_option autoImplicit false
set_option framecalc.check false

public section

namespace LeanQbe.T.Examples.Kissat.Proofs.Dimacs

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Dimacs
open LeanQbe.T.Examples.Kissat.Src.Dimacs

theorem kissat_is_ws_wp (Γ : Env) :
    ∀ xs m Q X, kissatIsWsSpec xs m Q X →
      Func.wp Γ kissat_is_ws_body xs m Q X := by
  rintro ⟨b, ⟨⟩⟩ m Q X hQ
  dsimp only [kissatIsWsSpec] at hQ
  sym =>
    fsteps
    all_goals tactic =>
      first
      | (rw [show true = isWsWord b from by simp only [isWsWord, BitVec.ule]; grind]
         exact hQ)
      | (rw [show false = isWsWord b from by simp only [isWsWord, BitVec.ule]; grind]
         exact hQ)

end LeanQbe.T.Examples.Kissat.Proofs.Dimacs
