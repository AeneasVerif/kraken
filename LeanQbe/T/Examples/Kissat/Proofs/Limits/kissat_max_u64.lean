/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Limits
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_max_u64
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# FrameCalc WP Proof of `kissat_max_u64` (`Proofs.Limits.kissat_max_u64`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Limits

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Limits
open LeanQbe.T.Examples.Kissat.Spec.Limits

public theorem kissat_max_u64_wp (_Γ : Env) :
    ∀ a m Q X, maxU64Spec a m Q X → Func.wp _Γ kissat_max_u64_body a m Q X := by
  intro (a, b, ()) m Q X hQ
  dsimp only [maxU64Spec] at hQ
  unfold Func.wp kissat_max_u64_body
  sym =>
    fsteps
    · ftactic => (
        have hlt : b.toNat < a.toNat := by assumption
        simpa [BitVec.lt_def, hlt] using hQ)
    · ftactic => (
        have hle : ¬ b.toNat < a.toNat := by assumption
        simpa [BitVec.lt_def, hle] using hQ)

end LeanQbe.T.Examples.Kissat.Proofs.Limits
