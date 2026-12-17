/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Slvs.Spec.Slvs2CheckSpecs
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckResGuardWp
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Slvs.Proofs.Slvs2CheckResGuardWp`: Reused WPs for `slvs2_check_residuals` &
`slvs2_check_guards`

Discharges `slvs2_check_residuals_wp` and `slvs2_check_guards_wp` directly from the unified
parametric proofs in `KrawczykCheckResGuardWp.lean` (`<= std3`, `0 sorry`, `0` `wp`-unfold).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2ResGuardWp

open LeanQbe.T
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.NumOpt.Slvs.Spec
open LeanQbe.T.Examples.NumOpt.Slvs.Src.Slvs2KrawczykCheck

public theorem slvs2_check_residuals_wp (Γ : Env)
    (hFromF64 : Γ.Has "brep_fb64_from_f64_bits" brepFb64FromF64BitsSpec)
    (hAbsHi : Γ.Has "slvs_ball_abs_hi" slvs2BallAbsHiSpec)
    (hAbsBits : Γ.Has "slvs_ball_abs_hi_f64_bits" slvs2BallAbsHiF64BitsSpec)
    (hSub : Γ.Has "brep_fb64_sub" brepFb64SubSpec)
    (hNonneg : Γ.Has "slvs_ball_nonneg" slvs2BallNonnegSpec) :
    ∀ xs m Q X, slvs2CheckResidualsSpec xs m Q X →
      Func.wp Γ slvs2_check_residuals.body xs m Q X :=
  ResGuardWp.slvsKraw_check_residuals_v2_wp Γ hFromF64 hAbsHi hAbsBits hSub hNonneg

public theorem slvs2_check_guards_wp (Γ : Env)
    (hSgn : Γ.Has "brep_fb64_sgn" brepFb64SgnSpec) :
    ∀ xs m Q X, slvs2CheckGuardsSpec xs m Q X → Func.wp Γ slvs2_check_guards.body xs m Q X :=
  ResGuardWp.slvsKraw_check_guards_v2_wp Γ hSgn

#assert_std3 slvs2_check_residuals_wp
#assert_std3 slvs2_check_guards_wp

end LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2ResGuardWp
