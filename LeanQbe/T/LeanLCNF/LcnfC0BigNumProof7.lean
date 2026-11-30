/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0BigNumSpec
import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.lcnf_int_addsub_cmp

/-!
# R11 Compatibility Shell for `lcnf_int_addsub_cmp` (`LcnfC0BigNumProof7`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF

open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

public theorem lcnf_int_addsub_cmp_wp :
    ∀ xs m Q X, lcnfIntAddSubCmpSpec xs m Q X →
      Func.wp rtR1Env lcnf_int_addsub_cmp.body xs m Q X :=
  let s := rtR1Env_sat; Runtime.Proofs.BigNum.lcnf_int_addsub_cmp_wp rtR1Env
    (has_bn_int_len s) (has_bn_require_scratch s) (has_bn_load_int s)
    (has_bn_int_from_limbs s) (has_bn_add s) (has_bn_sub s) (has_bn_cmp s)

end LeanQbe.T.LeanLCNF
