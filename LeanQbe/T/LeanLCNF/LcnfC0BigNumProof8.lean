/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0BigNumSpec
import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.lcnf_int_muldiv

/-!
# R11 Compatibility Shell for `lcnf_int_muldiv` (`LcnfC0BigNumProof8`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF

open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

private abbrev muldivWp := Runtime.Proofs.BigNum.lcnf_int_muldiv_wp

public theorem lcnf_int_muldiv_wp :
    ∀ xs m Q X, lcnfIntMulDivSpec xs m Q X →
      Func.wp rtR1Env lcnf_int_muldiv.body xs m Q X :=
  let s := rtR1Env_sat; muldivWp rtR1Env (has_bn_int_len s) (has_bn_require_scratch s)
    (has_bn_load_int s) (has_bn_int_from_limbs s) (has_bn_mul s) (has_bn_cmp s) (has_bn_copy s)
    (has_bn_divmod s) (has_bn_trim s) (has_bn_add_one s) (has_bn_sub s)

end LeanQbe.T.LeanLCNF
