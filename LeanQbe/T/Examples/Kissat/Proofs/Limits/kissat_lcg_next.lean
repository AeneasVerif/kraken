/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Limits
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_lcg_next
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# FrameCalc WP Proof of `kissat_lcg_next` (`Proofs.Limits.kissat_lcg_next`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Limits

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Limits
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Limits

public theorem kissat_lcg_next_wp (_Γ : Env) :
    ∀ a m Q X, lcgNextSpec a m Q X → Func.wp _Γ kissat_lcg_next_body a m Q X := by
  intro (hp, ()) m Q X ⟨h, R, hm, hQ⟩
  unfold Func.wp kissat_lcg_next_body
  sym =>
    fsteps
    ftactic => (
      simp only [lcgNextVal, lcgMul, lcgInc]
      assumption)

end LeanQbe.T.Examples.Kissat.Proofs.Limits
