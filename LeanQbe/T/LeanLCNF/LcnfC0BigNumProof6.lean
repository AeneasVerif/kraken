/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0BigNumProof3
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.lcnf_int_conv
import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

/-!
# Backwards-Compatible Specialization Shell for `LcnfC0BigNumProof6`

Specializes the `Γ`-parametric WP proof in `Runtime.Proofs.BigNum.lcnf_int_conv` against `rtR1Env`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

section
local notation "r1" => rtR1Env_sat

theorem lcnf_int_conv_wp :
    ∀ xs m Q X, lcnfIntConvSpec xs m Q X → Func.wp rtR1Env lcnf_int_conv.body xs m Q X :=
  Runtime.Proofs.BigNum.lcnf_int_conv_wp rtR1Env (has_lcnf_nat_alloc r1) (has_bn_dec_nat r1)
    (has_bn_require_scratch r1) (has_bn_nat_from_limbs r1) (has_bn_int_from_limbs r1)
    (has_bn_nat_len r1) (has_bn_int_len r1) (has_bn_load_int r1) (has_bn_add_one r1)

end

end LeanQbe.T.LeanLCNF
