/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.IntEvalOp26Proofs

/-!
# `GrindCheckers.CommRing.IntEvalStepProofs`: Profile B Cert Opcodes & `crp_int_eval_step_wp`

Combines `eval_step_op01_wp` (`op < 2`) and `eval_step_ge2_int_wp` (`op >= 2`, specialized from
`CrpRpnKit.eval_step_ge2_wp`) to prove `crp_int_eval_step_wp` (`<= std3`, `0` sorry).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open LeanQbe.T

/-- `crp_int_eval_step` satisfies `intEvalStepSpec`. -/
public theorem crp_int_eval_step_wp (Γ : Env)
    (hAdd : Γ.Has "crp_int_op_addsub" intOpAddSubSpec)
    (hNeg : Γ.Has "crp_int_op_neg" intOpNegSpec)
    (hMul : Γ.Has "crp_int_mul_slices" intMulSlicesSpec)
    (hPow : Γ.Has "crp_int_op_pow" intOpPowSpec) :
    ∀ xs m Q X, intEvalStepSpec xs m Q X → Func.wp Γ crp_int_eval_step_body xs m Q X := by
  rintro ⟨work, unit, w, allow_cert, ⟨⟩⟩ mem Q X hspec
  by_cases h2 : (w &&& 255#64).toNat < 2
  · exact eval_step_op01_wp Γ work unit w allow_cert mem Q X h2 hspec
  · exact eval_step_ge2_int_wp Γ hAdd hNeg hMul hPow work unit w allow_cert mem Q X
      (by omega) hspec

end LeanQbe.T.Examples.GrindCheckers.CommRing
