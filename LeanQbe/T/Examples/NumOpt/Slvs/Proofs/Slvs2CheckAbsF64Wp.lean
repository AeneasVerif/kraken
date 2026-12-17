/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Slvs.Spec.Slvs2CheckSpecs
import LeanQbe.T.Examples.NumOpt.Slvs.Src.KrawczykCheck
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckSpecs
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckAbsF64Wp
import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Slvs.Proofs.Slvs2CheckAbsF64Wp`: Reused WP for `slvs_ball_abs_hi_f64_bits`

Discharges `slvs2_ball_abs_hi_f64_bits_wp` directly from
`KrawczykCheckAbsF64Wp.slvs_ball_abs_hi_f64_bits_wp` via `c0_kernel_rfl` (`<= std3`, `0 sorry`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2AbsF64Wp

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Slvs.Spec
open LeanQbe.T.Examples.NumOpt.Slvs.Src.Slvs2KrawczykCheck

public theorem slvs2_ball_abs_hi_f64_bits_wp (Γ : Env) :
    ∀ xs m Q X, slvs2BallAbsHiF64BitsSpec xs m Q X →
      Func.wp Γ slvs_ball_abs_hi_f64_bits.body xs m Q X := by
  have heq : slvs_ball_abs_hi_f64_bits_body =
      Src.KrawczykCheck.slvs_ball_abs_hi_f64_bits_body := by c0_kernel_rfl
  have hspec : slvs2BallAbsHiF64BitsSpec = Specs.slvsBallAbsHiF64BitsSpec := rfl
  simpa [slvs_ball_abs_hi_f64_bits, Src.KrawczykCheck.slvs_ball_abs_hi_f64_bits, heq, hspec] using
    AbsF64Wp.slvs_ball_abs_hi_f64_bits_wp Γ

#assert_std3 slvs2_ball_abs_hi_f64_bits_wp

end LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2AbsF64Wp
