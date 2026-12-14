/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckSpecs
import LeanQbe.T.Examples.BRep.Src.Tier0
import LeanQbe.T.Examples.BRep.Proofs.Tier0BaseWp
import LeanQbe.T.Examples.BRep.Proofs.Tier0Fb64CoreWp
import LeanQbe.T.Examples.BRep.Proofs.Tier0Fb64AddMulWp
import LeanQbe.T.Examples.BRep.Proofs.Tier0Fb64ArithWp
import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Slvs.Proofs.KrawczykCheckBallReuseWp`: 9 Reused `BRep.Src.Tier0` `brep_fb64_*` WPs

Discharges all `9` core `brep_fb64_*` functions inside `slvs1KrawczykMod` (`set_indet`, `pack`,
`from_f64_bits`, `neg`, `sgn`, `add`, `sub`, `mul`, `sqr`) directly from `BRep/Proofs/Tier0*Wp`
via `c0_kernel_rfl` (`<= std3`, `0 sorry`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Slvs.Proofs.BallReuseWp

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.NumOpt.Slvs.Src.KrawczykCheck

public theorem slvs_brep_fb64_set_indet_wp (Γ : Env) :
    ∀ xs m Q X, brepFb64SetIndetSpec xs m Q X →
      Func.wp Γ brep_fb64_set_indet.body xs m Q X := by
  have heq : brep_fb64_set_indet_body = BRep.Src.Tier0.brep_fb64_set_indet_body := by c0_kernel_rfl
  simpa [brep_fb64_set_indet, BRep.Src.Tier0.brep_fb64_set_indet, heq] using
    BRep.Proofs.brep_fb64_set_indet_wp Γ

public theorem slvs_brep_fb64_pack_wp (Γ : Env)
    (hIndet : Γ.Has "brep_fb64_set_indet" brepFb64SetIndetSpec) :
    ∀ xs m Q X, brepFb64PackSpec xs m Q X → Func.wp Γ brep_fb64_pack.body xs m Q X := by
  have heq : brep_fb64_pack_body = BRep.Src.Tier0.brep_fb64_pack_body := by c0_kernel_rfl
  simpa [brep_fb64_pack, BRep.Src.Tier0.brep_fb64_pack, heq] using
    BRep.Proofs.brep_fb64_pack_wp Γ hIndet

public theorem slvs_brep_fb64_from_f64_bits_wp (Γ : Env)
    (hIndet : Γ.Has "brep_fb64_set_indet" brepFb64SetIndetSpec)
    (hPack : Γ.Has "brep_fb64_pack" brepFb64PackSpec) :
    ∀ xs m Q X, brepFb64FromF64BitsSpec xs m Q X →
      Func.wp Γ brep_fb64_from_f64_bits.body xs m Q X := by
  have heq : brep_fb64_from_f64_bits_body = BRep.Src.Tier0.brep_fb64_from_f64_bits_body := by
    c0_kernel_rfl
  simpa [brep_fb64_from_f64_bits, BRep.Src.Tier0.brep_fb64_from_f64_bits, heq] using
    BRep.Proofs.brep_fb64_from_f64_bits_wp Γ hIndet hPack

public theorem slvs_brep_fb64_neg_wp (Γ : Env)
    (hIndet : Γ.Has "brep_fb64_set_indet" brepFb64SetIndetSpec) :
    ∀ xs m Q X, brepFb64NegSpec xs m Q X → Func.wp Γ brep_fb64_neg.body xs m Q X := by
  have heq : brep_fb64_neg_body = BRep.Src.Tier0.brep_fb64_neg_body := by c0_kernel_rfl
  simpa [brep_fb64_neg, BRep.Src.Tier0.brep_fb64_neg, heq] using
    BRep.Proofs.brep_fb64_neg_wp Γ hIndet

public theorem slvs_brep_fb64_sgn_wp (Γ : Env) :
    ∀ xs m Q X, brepFb64SgnSpec xs m Q X → Func.wp Γ brep_fb64_sgn.body xs m Q X := by
  have heq : brep_fb64_sgn_body = BRep.Src.Tier0.brep_fb64_sgn_body := by c0_kernel_rfl
  simpa [brep_fb64_sgn, BRep.Src.Tier0.brep_fb64_sgn, heq] using
    BRep.Proofs.brep_fb64_sgn_wp Γ

public theorem slvs_brep_fb64_add_wp (Γ : Env)
    (hIndet : Γ.Has "brep_fb64_set_indet" brepFb64SetIndetSpec)
    (hPack : Γ.Has "brep_fb64_pack" brepFb64PackSpec) :
    ∀ xs m Q X, brepFb64AddSpec xs m Q X → Func.wp Γ brep_fb64_add.body xs m Q X := by
  have heq : brep_fb64_add_body = BRep.Src.Tier0.brep_fb64_add_body := by c0_kernel_rfl
  simpa [brep_fb64_add, BRep.Src.Tier0.brep_fb64_add, heq] using
    BRep.Proofs.brep_fb64_add_wp Γ hIndet hPack

public theorem slvs_brep_fb64_sub_wp (Γ : Env)
    (hIndet : Γ.Has "brep_fb64_set_indet" brepFb64SetIndetSpec)
    (hPack : Γ.Has "brep_fb64_pack" brepFb64PackSpec) :
    ∀ xs m Q X, brepFb64SubSpec xs m Q X → Func.wp Γ brep_fb64_sub.body xs m Q X := by
  have heq : brep_fb64_sub_body = BRep.Src.Tier0.brep_fb64_sub_body := by c0_kernel_rfl
  simpa [brep_fb64_sub, BRep.Src.Tier0.brep_fb64_sub, heq] using
    BRep.Proofs.brep_fb64_sub_wp Γ hIndet hPack

public theorem slvs_brep_fb64_mul_wp (Γ : Env)
    (hIndet : Γ.Has "brep_fb64_set_indet" brepFb64SetIndetSpec)
    (hPack : Γ.Has "brep_fb64_pack" brepFb64PackSpec) :
    ∀ xs m Q X, brepFb64MulSpec xs m Q X → Func.wp Γ brep_fb64_mul.body xs m Q X := by
  have heq : brep_fb64_mul_body = BRep.Src.Tier0.brep_fb64_mul_body := by c0_kernel_rfl
  simpa [brep_fb64_mul, BRep.Src.Tier0.brep_fb64_mul, heq] using
    BRep.Proofs.brep_fb64_mul_wp Γ hIndet hPack

public theorem slvs_brep_fb64_sqr_wp (Γ : Env)
    (hIndet : Γ.Has "brep_fb64_set_indet" brepFb64SetIndetSpec)
    (hPack : Γ.Has "brep_fb64_pack" brepFb64PackSpec) :
    ∀ xs m Q X, brepFb64SqrSpec xs m Q X → Func.wp Γ brep_fb64_sqr.body xs m Q X := by
  have heq : brep_fb64_sqr_body = BRep.Src.Tier0.brep_fb64_sqr_body := by c0_kernel_rfl
  simpa [brep_fb64_sqr, BRep.Src.Tier0.brep_fb64_sqr, heq] using
    BRep.Proofs.brep_fb64_sqr_wp Γ hIndet hPack

#assert_std3 slvs_brep_fb64_set_indet_wp
#assert_std3 slvs_brep_fb64_pack_wp
#assert_std3 slvs_brep_fb64_from_f64_bits_wp
#assert_std3 slvs_brep_fb64_neg_wp
#assert_std3 slvs_brep_fb64_sgn_wp
#assert_std3 slvs_brep_fb64_add_wp
#assert_std3 slvs_brep_fb64_sub_wp
#assert_std3 slvs_brep_fb64_mul_wp
#assert_std3 slvs_brep_fb64_sqr_wp

end LeanQbe.T.Examples.NumOpt.Slvs.Proofs.BallReuseWp
