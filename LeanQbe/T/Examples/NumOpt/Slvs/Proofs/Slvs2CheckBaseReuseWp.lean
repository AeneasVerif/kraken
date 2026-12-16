/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Slvs.Spec.Slvs2CheckSpecs
import LeanQbe.T.Examples.BRep.Src.Tier0
import LeanQbe.T.Examples.BRep.Proofs.Tier0BaseWp
import LeanQbe.T.Examples.BRep.Proofs.Tier0Fb64CoreWp
import LeanQbe.T.Examples.BRep.Proofs.Tier0Fb64AddMulWp
import LeanQbe.T.Examples.BRep.Proofs.Tier0Fb64ArithWp
import LeanQbe.T.Examples.NumOpt.Slvs.Src.KrawczykCheck
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckSpecs
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckBallWp
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckValWp
import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Slvs.Proofs.Slvs2CheckBaseReuseWp`: 17 Reused Base WPs via `c0_kernel_rfl`

Discharges `17` base functions of `slvs2KrawczykMod` directly by kernel definitional equality
(`c0_kernel_rfl`, `<= std3`, `0 sorry`):
* `9` `brep_fb64_*` functions from `BRep/Proofs/Tier0*Wp`,
* `7` `slvs_ball_*` functions from `NumOpt/Slvs/Proofs/KrawczykCheckBallWp`,
* `1` `slvs2_expected_bytes` from `NumOpt/Slvs/Proofs/KrawczykCheckValWp.slvs1_expected_bytes_wp`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2BaseReuseWp

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.NumOpt.Slvs.Spec
open LeanQbe.T.Examples.NumOpt.Slvs.Src.Slvs2KrawczykCheck

public section

theorem slvs2_brep_fb64_set_indet_wp (Γ : Env) :
    ∀ xs m Q X, brepFb64SetIndetSpec xs m Q X →
      Func.wp Γ brep_fb64_set_indet.body xs m Q X := by
  have heq : brep_fb64_set_indet_body = BRep.Src.Tier0.brep_fb64_set_indet_body := by c0_kernel_rfl
  simpa [brep_fb64_set_indet, BRep.Src.Tier0.brep_fb64_set_indet, heq] using
    BRep.Proofs.brep_fb64_set_indet_wp Γ

theorem slvs2_brep_fb64_pack_wp (Γ : Env)
    (hIndet : Γ.Has "brep_fb64_set_indet" brepFb64SetIndetSpec) :
    ∀ xs m Q X, brepFb64PackSpec xs m Q X → Func.wp Γ brep_fb64_pack.body xs m Q X := by
  have heq : brep_fb64_pack_body = BRep.Src.Tier0.brep_fb64_pack_body := by c0_kernel_rfl
  simpa [brep_fb64_pack, BRep.Src.Tier0.brep_fb64_pack, heq] using
    BRep.Proofs.brep_fb64_pack_wp Γ hIndet

theorem slvs2_brep_fb64_from_f64_bits_wp (Γ : Env)
    (hIndet : Γ.Has "brep_fb64_set_indet" brepFb64SetIndetSpec)
    (hPack : Γ.Has "brep_fb64_pack" brepFb64PackSpec) :
    ∀ xs m Q X, brepFb64FromF64BitsSpec xs m Q X →
      Func.wp Γ brep_fb64_from_f64_bits.body xs m Q X := by
  have heq : brep_fb64_from_f64_bits_body = BRep.Src.Tier0.brep_fb64_from_f64_bits_body := by
    c0_kernel_rfl
  simpa [brep_fb64_from_f64_bits, BRep.Src.Tier0.brep_fb64_from_f64_bits, heq] using
    BRep.Proofs.brep_fb64_from_f64_bits_wp Γ hIndet hPack

theorem slvs2_brep_fb64_neg_wp (Γ : Env)
    (hIndet : Γ.Has "brep_fb64_set_indet" brepFb64SetIndetSpec) :
    ∀ xs m Q X, brepFb64NegSpec xs m Q X → Func.wp Γ brep_fb64_neg.body xs m Q X := by
  have heq : brep_fb64_neg_body = BRep.Src.Tier0.brep_fb64_neg_body := by c0_kernel_rfl
  simpa [brep_fb64_neg, BRep.Src.Tier0.brep_fb64_neg, heq] using
    BRep.Proofs.brep_fb64_neg_wp Γ hIndet

theorem slvs2_brep_fb64_sgn_wp (Γ : Env) :
    ∀ xs m Q X, brepFb64SgnSpec xs m Q X → Func.wp Γ brep_fb64_sgn.body xs m Q X := by
  have heq : brep_fb64_sgn_body = BRep.Src.Tier0.brep_fb64_sgn_body := by c0_kernel_rfl
  simpa [brep_fb64_sgn, BRep.Src.Tier0.brep_fb64_sgn, heq] using
    BRep.Proofs.brep_fb64_sgn_wp Γ

theorem slvs2_brep_fb64_add_wp (Γ : Env)
    (hIndet : Γ.Has "brep_fb64_set_indet" brepFb64SetIndetSpec)
    (hPack : Γ.Has "brep_fb64_pack" brepFb64PackSpec) :
    ∀ xs m Q X, brepFb64AddSpec xs m Q X → Func.wp Γ brep_fb64_add.body xs m Q X := by
  have heq : brep_fb64_add_body = BRep.Src.Tier0.brep_fb64_add_body := by c0_kernel_rfl
  simpa [brep_fb64_add, BRep.Src.Tier0.brep_fb64_add, heq] using
    BRep.Proofs.brep_fb64_add_wp Γ hIndet hPack

theorem slvs2_brep_fb64_sub_wp (Γ : Env)
    (hIndet : Γ.Has "brep_fb64_set_indet" brepFb64SetIndetSpec)
    (hPack : Γ.Has "brep_fb64_pack" brepFb64PackSpec) :
    ∀ xs m Q X, brepFb64SubSpec xs m Q X → Func.wp Γ brep_fb64_sub.body xs m Q X := by
  have heq : brep_fb64_sub_body = BRep.Src.Tier0.brep_fb64_sub_body := by c0_kernel_rfl
  simpa [brep_fb64_sub, BRep.Src.Tier0.brep_fb64_sub, heq] using
    BRep.Proofs.brep_fb64_sub_wp Γ hIndet hPack

theorem slvs2_brep_fb64_mul_wp (Γ : Env)
    (hIndet : Γ.Has "brep_fb64_set_indet" brepFb64SetIndetSpec)
    (hPack : Γ.Has "brep_fb64_pack" brepFb64PackSpec) :
    ∀ xs m Q X, brepFb64MulSpec xs m Q X → Func.wp Γ brep_fb64_mul.body xs m Q X := by
  have heq : brep_fb64_mul_body = BRep.Src.Tier0.brep_fb64_mul_body := by c0_kernel_rfl
  simpa [brep_fb64_mul, BRep.Src.Tier0.brep_fb64_mul, heq] using
    BRep.Proofs.brep_fb64_mul_wp Γ hIndet hPack

theorem slvs2_brep_fb64_sqr_wp (Γ : Env)
    (hIndet : Γ.Has "brep_fb64_set_indet" brepFb64SetIndetSpec)
    (hPack : Γ.Has "brep_fb64_pack" brepFb64PackSpec) :
    ∀ xs m Q X, brepFb64SqrSpec xs m Q X → Func.wp Γ brep_fb64_sqr.body xs m Q X := by
  have heq : brep_fb64_sqr_body = BRep.Src.Tier0.brep_fb64_sqr_body := by c0_kernel_rfl
  simpa [brep_fb64_sqr, BRep.Src.Tier0.brep_fb64_sqr, heq] using
    BRep.Proofs.brep_fb64_sqr_wp Γ hIndet hPack

theorem slvs2_ball_nonneg_wp (Γ : Env) :
    ∀ xs m Q X, slvs2BallNonnegSpec xs m Q X → Func.wp Γ slvs_ball_nonneg.body xs m Q X := by
  have heq : slvs_ball_nonneg_body = Src.KrawczykCheck.slvs_ball_nonneg_body := by c0_kernel_rfl
  have hsp : slvs2BallNonnegSpec = Specs.slvsBallNonnegSpec := rfl
  simpa [slvs_ball_nonneg, Src.KrawczykCheck.slvs_ball_nonneg, heq, hsp] using
    BallWp.slvs_ball_nonneg_wp Γ

theorem slvs2_ball_from_f64_rad_wp (Γ : Env)
    (hIndet : Γ.Has "brep_fb64_set_indet" brepFb64SetIndetSpec)
    (hPack : Γ.Has "brep_fb64_pack" brepFb64PackSpec) :
    ∀ xs m Q X, slvs2BallFromF64RadSpec xs m Q X →
      Func.wp Γ slvs_ball_from_f64_rad.body xs m Q X := by
  have heq : slvs_ball_from_f64_rad_body = Src.KrawczykCheck.slvs_ball_from_f64_rad_body := by
    c0_kernel_rfl
  have hsp : slvs2BallFromF64RadSpec = Specs.slvsBallFromF64RadSpec := rfl
  simpa [slvs_ball_from_f64_rad, Src.KrawczykCheck.slvs_ball_from_f64_rad, heq, hsp] using
    BallWp.slvs_ball_from_f64_rad_wp Γ hIndet hPack

theorem slvs2_ball_abs_hi_wp (Γ : Env)
    (hIndet : Γ.Has "brep_fb64_set_indet" brepFb64SetIndetSpec)
    (hPack : Γ.Has "brep_fb64_pack" brepFb64PackSpec) :
    ∀ xs m Q X, slvs2BallAbsHiSpec xs m Q X → Func.wp Γ slvs_ball_abs_hi.body xs m Q X := by
  have heq : slvs_ball_abs_hi_body = Src.KrawczykCheck.slvs_ball_abs_hi_body := by c0_kernel_rfl
  have hsp : slvs2BallAbsHiSpec = Specs.slvsBallAbsHiSpec := rfl
  simpa [slvs_ball_abs_hi, Src.KrawczykCheck.slvs_ball_abs_hi, heq, hsp] using
    BallWp.slvs_ball_abs_hi_wp Γ hIndet hPack

theorem slvs2_div_pow2_ceil_wp (Γ : Env) :
    ∀ xs m Q X, slvs2DivPow2CeilSpec xs m Q X → Func.wp Γ slvs_div_pow2_ceil.body xs m Q X := by
  have heq : slvs_div_pow2_ceil_body = Src.KrawczykCheck.slvs_div_pow2_ceil_body := by c0_kernel_rfl
  have hsp : slvs2DivPow2CeilSpec = Specs.slvsDivPow2CeilSpec := rfl
  simpa [slvs_div_pow2_ceil, Src.KrawczykCheck.slvs_div_pow2_ceil, heq, hsp] using
    BallWp.slvs_div_pow2_ceil_wp Γ

theorem slvs2_ball_inv_wp (Γ : Env)
    (hIndet : Γ.Has "brep_fb64_set_indet" brepFb64SetIndetSpec)
    (hPack : Γ.Has "brep_fb64_pack" brepFb64PackSpec)
    (hDiv : Γ.Has "slvs_div_pow2_ceil" slvs2DivPow2CeilSpec) :
    ∀ xs m Q X, slvs2BallInvSpec xs m Q X → Func.wp Γ slvs_ball_inv.body xs m Q X := by
  have heq : slvs_ball_inv_body = Src.KrawczykCheck.slvs_ball_inv_body := by c0_kernel_rfl
  have hsp : slvs2BallInvSpec = Specs.slvsBallInvSpec := rfl
  have hDiv' : Γ.Has "slvs_div_pow2_ceil" Specs.slvsDivPow2CeilSpec := hDiv
  simpa [slvs_ball_inv, Src.KrawczykCheck.slvs_ball_inv, heq, hsp] using
    BallWp.slvs_ball_inv_wp Γ hIndet hPack hDiv'

theorem slvs2_isqrt_shl_wp (Γ : Env) :
    ∀ xs m Q X, slvs2IsqrtShlSpec xs m Q X → Func.wp Γ slvs_isqrt_shl.body xs m Q X := by
  have heq : slvs_isqrt_shl_body = Src.KrawczykCheck.slvs_isqrt_shl_body := by c0_kernel_rfl
  have hsp : slvs2IsqrtShlSpec = Specs.slvsIsqrtShlSpec := rfl
  simpa [slvs_isqrt_shl, Src.KrawczykCheck.slvs_isqrt_shl, heq, hsp] using
    BallWp.slvs_isqrt_shl_wp Γ

theorem slvs2_ball_sqrt_wp (Γ : Env)
    (hIndet : Γ.Has "brep_fb64_set_indet" brepFb64SetIndetSpec)
    (hPack : Γ.Has "brep_fb64_pack" brepFb64PackSpec)
    (hIsqrt : Γ.Has "slvs_isqrt_shl" slvs2IsqrtShlSpec) :
    ∀ xs m Q X, slvs2BallSqrtSpec xs m Q X → Func.wp Γ slvs_ball_sqrt.body xs m Q X := by
  have heq : slvs_ball_sqrt_body = Src.KrawczykCheck.slvs_ball_sqrt_body := by c0_kernel_rfl
  have hsp : slvs2BallSqrtSpec = Specs.slvsBallSqrtSpec := rfl
  have hIsqrt' : Γ.Has "slvs_isqrt_shl" Specs.slvsIsqrtShlSpec := hIsqrt
  simpa [slvs_ball_sqrt, Src.KrawczykCheck.slvs_ball_sqrt, heq, hsp] using
    BallWp.slvs_ball_sqrt_wp Γ hIndet hPack hIsqrt'

theorem slvs2_expected_bytes_wp (Γ : Env) :
    ∀ xs m Q X, slvs2ExpectedBytesSpec xs m Q X →
      Func.wp Γ slvs2_expected_bytes.body xs m Q X := by
  have heq : slvs2_expected_bytes_body = Src.KrawczykCheck.slvs1_expected_bytes_body := by
    c0_kernel_rfl
  have hsp : slvs2ExpectedBytesSpec = Specs.slvs1ExpectedBytesSpec := rfl
  simpa [slvs2_expected_bytes, Src.KrawczykCheck.slvs1_expected_bytes, heq, hsp] using
    ValWp.slvs1_expected_bytes_wp Γ

end

#assert_std3 slvs2_brep_fb64_set_indet_wp
#assert_std3 slvs2_brep_fb64_pack_wp
#assert_std3 slvs2_brep_fb64_from_f64_bits_wp
#assert_std3 slvs2_brep_fb64_neg_wp
#assert_std3 slvs2_brep_fb64_sgn_wp
#assert_std3 slvs2_brep_fb64_add_wp
#assert_std3 slvs2_brep_fb64_sub_wp
#assert_std3 slvs2_brep_fb64_mul_wp
#assert_std3 slvs2_brep_fb64_sqr_wp
#assert_std3 slvs2_ball_nonneg_wp
#assert_std3 slvs2_ball_from_f64_rad_wp
#assert_std3 slvs2_ball_abs_hi_wp
#assert_std3 slvs2_div_pow2_ceil_wp
#assert_std3 slvs2_ball_inv_wp
#assert_std3 slvs2_isqrt_shl_wp
#assert_std3 slvs2_ball_sqrt_wp
#assert_std3 slvs2_expected_bytes_wp

end LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2BaseReuseWp
