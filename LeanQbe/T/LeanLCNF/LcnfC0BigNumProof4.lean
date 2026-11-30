/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0BigNumProof3
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.lcnf_nat_arith

/-!
# Backwards-Compatible Specialization Shell for `LcnfC0BigNumProof4`

Specializes `Runtime.Proofs.BigNum.lcnf_nat_arith_wp` and helper wrappers against
`rtR1Env`, and re-exports pure helpers for `LcnfC0BigNumProof5` and `LcnfC0BigNumTest`.
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF

open LeanQbe.T LeanQbe.T.LeanLCNF.Runtime.Proofs LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

private theorem lcnf_nat_arith_r1 :
    ∀ xs m Q X, lcnfNatArithSpec xs m Q X → Func.wp rtR1Env lcnf_nat_arith.body xs m Q X :=
  BigNum.lcnf_nat_arith_wp rtR1Env (has_bn_nat_len rtR1Env_sat)
    (has_bn_require_scratch rtR1Env_sat) (has_bn_load_nat rtR1Env_sat) (has_bn_add rtR1Env_sat)
    (has_bn_cmp rtR1Env_sat) (has_bn_sub rtR1Env_sat) (has_bn_sub_one rtR1Env_sat)
    (has_bn_mul rtR1Env_sat) (has_bn_divmod rtR1Env_sat) (has_bn_nat_from_limbs rtR1Env_sat)

public section

export LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum (
  natRep_and_one_eq_zero_iff natRep_small_shr1_nat mpzMeta_arrSize_nat bv64_encodeNat
  bv64_mul8_of_lt)

theorem bn_nat_pow_call_wp : BigNum.BnNatPowCallWp rtR1Env :=
  BigNum.bn_nat_pow_call_wp rtR1Env (has_bn_nat_pow rtR1Env_sat)
theorem bn_nat_gcd_call_wp : BigNum.BnNatGcdCallWp rtR1Env :=
  BigNum.bn_nat_gcd_call_wp rtR1Env (has_bn_nat_gcd rtR1Env_sat)
theorem lcnf_nat_arith_call_wp : BigNum.LcnfNatArithCallWp rtR1Env :=
  BigNum.lcnf_nat_arith_call_wp rtR1Env (has_lcnf_nat_arith rtR1Env_sat)

theorem lcnf_nat_arith_wp :
    ∀ xs m Q X, lcnfNatArithSpec xs m Q X → Func.wp rtR1Env lcnf_nat_arith.body xs m Q X :=
  lcnf_nat_arith_r1

end

end LeanQbe.T.LeanLCNF
