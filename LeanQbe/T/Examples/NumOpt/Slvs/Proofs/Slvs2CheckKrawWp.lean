/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Slvs.Spec.Slvs2CheckSpecs
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckKrawWp
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Slvs.Proofs.Slvs2CheckKrawWp`: Reused WPs for `slvs2_krawczyk_*` Loops

Discharges all `4` Neumann contraction and centered Krawczyk verification functions of
`slvs2KrawczykMod` (`slvs2_krawczyk_row_w`, `slvs2_krawczyk_rj`, `slvs2_krawczyk_row_check`,
`slvs2_krawczyk_verify`) directly from the unified parametric proofs in `KrawczykCheckKrawWp.lean`
(`<= std3`, `0 sorry`, `0` `wp`-unfold).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2KrawWp

open LeanQbe.T
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.NumOpt.Slvs.Spec
open LeanQbe.T.Examples.NumOpt.Slvs.Src.Slvs2KrawczykCheck

public theorem slvs2_krawczyk_row_w_wp (Γ : Env)
    (hFromF64 : Γ.Has "brep_fb64_from_f64_bits" brepFb64FromF64BitsSpec)
    (hMul : Γ.Has "brep_fb64_mul" brepFb64MulSpec)
    (hAdd : Γ.Has "brep_fb64_add" brepFb64AddSpec) :
    ∀ xs m Q X, slvs2KrawczykRowWSpec xs m Q X →
      Func.wp Γ slvs2_krawczyk_row_w.body xs m Q X :=
  KrawWp.slvsKraw_krawczyk_row_w_v2_wp Γ hFromF64 hMul hAdd

public theorem slvs2_krawczyk_rj_wp (Γ : Env)
    (hFromF64 : Γ.Has "brep_fb64_from_f64_bits" brepFb64FromF64BitsSpec)
    (hMul : Γ.Has "brep_fb64_mul" brepFb64MulSpec)
    (hAdd : Γ.Has "brep_fb64_add" brepFb64AddSpec) :
    ∀ xs m Q X, slvs2KrawczykRjSpec xs m Q X →
      Func.wp Γ slvs2_krawczyk_rj.body xs m Q X :=
  KrawWp.slvsKraw_krawczyk_rj_v2_wp Γ hFromF64 hMul hAdd

public theorem slvs2_krawczyk_row_check_wp (Γ : Env)
    (hRowW : Γ.Has "slvs2_krawczyk_row_w" slvs2KrawczykRowWSpec)
    (hRj : Γ.Has "slvs2_krawczyk_rj" slvs2KrawczykRjSpec)
    (hFromF64 : Γ.Has "brep_fb64_from_f64_bits" brepFb64FromF64BitsSpec)
    (hSub : Γ.Has "brep_fb64_sub" brepFb64SubSpec)
    (hNeg : Γ.Has "brep_fb64_neg" brepFb64NegSpec)
    (hAbsHi : Γ.Has "slvs_ball_abs_hi" slvs2BallAbsHiSpec)
    (hAdd : Γ.Has "brep_fb64_add" brepFb64AddSpec)
    (hMul : Γ.Has "brep_fb64_mul" brepFb64MulSpec)
    (hAbsBits : Γ.Has "slvs_ball_abs_hi_f64_bits" slvs2BallAbsHiF64BitsSpec)
    (hNonneg : Γ.Has "slvs_ball_nonneg" slvs2BallNonnegSpec) :
    ∀ xs m Q X, slvs2KrawczykRowCheckSpec xs m Q X →
      Func.wp Γ slvs2_krawczyk_row_check.body xs m Q X :=
  KrawWp.slvsKraw_krawczyk_row_check_v2_wp Γ hRowW hRj hFromF64 hSub hNeg hAbsHi hAdd hMul
    hAbsBits hNonneg

public theorem slvs2_krawczyk_verify_wp (Γ : Env)
    (hRowCheck : Γ.Has "slvs2_krawczyk_row_check" slvs2KrawczykRowCheckSpec) :
    ∀ xs m Q X, slvs2KrawczykVerifySpec xs m Q X →
      Func.wp Γ slvs2_krawczyk_verify.body xs m Q X :=
  KrawWp.slvsKraw_krawczyk_verify_v2_wp Γ hRowCheck

#assert_std3 slvs2_krawczyk_row_w_wp
#assert_std3 slvs2_krawczyk_rj_wp
#assert_std3 slvs2_krawczyk_row_check_wp
#assert_std3 slvs2_krawczyk_verify_wp

end LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2KrawWp
