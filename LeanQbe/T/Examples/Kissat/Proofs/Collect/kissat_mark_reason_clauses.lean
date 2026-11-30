/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_mark_reason_clauses
public import LeanQbe.T.Examples.Kissat.Src.Collect
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `kissat_mark_reason_clauses`
(`Proofs.Collect.kissat_mark_reason_clauses`)
-/

set_option autoImplicit false
set_option framecalc.check false

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Src.Collect

public theorem kissat_mark_reason_clauses_wp (Γ : Env)
    (hImpl : Γ.Has "kissat_mark_reason_clauses_impl" markReasonsSpec) :
    ∀ xs m Q X, markReasonsSpec xs m Q X →
      Func.wp Γ kissat_mark_reason_clauses_body xs m Q X := by
  rintro ⟨hp, set_flag, ⟨⟩⟩ m Q X ⟨h, trl, lvl, rsns, ftrl, ar, R, hpre, hm, hQ⟩
  sym =>
    fsteps
    fcall hImpl
    fsteps
    ftactic =>
      framecalc

end LeanQbe.T.Examples.Kissat.Proofs.Collect
