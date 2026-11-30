/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0BigNumProof2
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2cHelpers
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_nat_pow
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_nat_gcd

/-! # Backwards-Compatible Specialization Shell for `LcnfC0BigNumProof3` -/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF

open LeanQbe.T LeanQbe.T.LeanLCNF.Runtime.Proofs LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

public section

export LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum (
  sep_cast_ac array64_join2 array64_split4 array64_join4 array64_split_len readLimbsVal
  readLimbsVal_eq_of_array64 preservesMeta_refl preservesMeta_trans wp_call_ret0
  limbLenNat_add_one_le limbLenNat_add_le limbLenNat_mul_le limbsVal_msb_nz allFns_of_mem
  info_lshr1_and1 bv64_mul8_add int_add_same_sign int_add_opp_sign_gt cmpResult64Int
  cmpResult64Int_of_same_sign)

theorem bn_nat_pow_wp :
    ∀ xs m Q X, bnNatPowSpec xs m Q X → Func.wp rtR1Env bn_nat_pow.body xs m Q X :=
  BigNum.bn_nat_pow_wp rtR1Env (has_bn_nat_len rtR1Env_sat) (has_bn_load_nat rtR1Env_sat)
    (has_bn_mul rtR1Env_sat) (has_bn_copy rtR1Env_sat) (has_bn_nat_from_limbs rtR1Env_sat)

theorem bn_nat_gcd_wp :
    ∀ xs m Q X, bnNatGcdSpec xs m Q X → Func.wp rtR1Env bn_nat_gcd.body xs m Q X :=
  BigNum.bn_nat_gcd_wp rtR1Env (has_bn_nat_len rtR1Env_sat) (has_bn_require_scratch rtR1Env_sat)
    (has_bn_load_nat rtR1Env_sat) (has_bn_cmp rtR1Env_sat) (has_bn_copy rtR1Env_sat)
    (has_bn_divmod rtR1Env_sat) (has_bn_trim rtR1Env_sat) (has_bn_nat_from_limbs rtR1Env_sat)

theorem bn_load_nat_call_wp : BigNum.BnLoadNatCallWp rtR1Env :=
  BigNum.bn_load_nat_call_wp rtR1Env (has_bn_load_nat rtR1Env_sat)
theorem bn_nat_from_limbs_call_wp : BigNum.BnNatFromLimbsCallWp rtR1Env :=
  BigNum.bn_nat_from_limbs_call_wp rtR1Env (has_bn_nat_from_limbs rtR1Env_sat)
theorem bn_trim_call_wp : BigNum.BnTrimCallWp rtR1Env :=
  BigNum.bn_trim_call_wp rtR1Env (has_bn_trim rtR1Env_sat)
theorem lcnf_nat_alloc_imm1_call_wp : BigNum.LcnfNatAllocImm1CallWp rtR1Env :=
  BigNum.lcnf_nat_alloc_imm1_call_wp rtR1Env (has_lcnf_nat_alloc rtR1Env_sat)
theorem bn_bitwise_call_wp : BigNum.BnBitwiseCallWp rtR1Env :=
  BigNum.bn_bitwise_call_wp rtR1Env (has_bn_bitwise rtR1Env_sat)
theorem bn_shl_call_wp : BigNum.BnShlCallWp rtR1Env :=
  BigNum.bn_shl_call_wp rtR1Env (has_bn_shl rtR1Env_sat)
theorem bn_shr_call_wp : BigNum.BnShrCallWp rtR1Env :=
  BigNum.bn_shr_call_wp rtR1Env (has_bn_shr rtR1Env_sat)
theorem bn_nat_len_rt_call_wp : BigNum.BnNatLenRtCallWp rtR1Env :=
  BigNum.bn_nat_len_rt_call_wp rtR1Env (has_bn_nat_len rtR1Env_sat)
theorem bn_require_scratch_rt_call_wp : BigNum.BnRequireScratchRtCallWp rtR1Env :=
  BigNum.bn_require_scratch_rt_call_wp rtR1Env (has_bn_require_scratch rtR1Env_sat)
theorem wp_jnz_true : BigNum.L2cWpJnzTrue rtR1Env := BigNum.l2c_wp_jnz_true rtR1Env
theorem wp_jnz_false : BigNum.L2cWpJnzFalse rtR1Env := BigNum.l2c_wp_jnz_false rtR1Env
theorem jnz_true : BigNum.L2cJnzTrue := BigNum.l2c_jnz_true
theorem jnz_false : BigNum.L2cJnzFalse := BigNum.l2c_jnz_false
theorem int_bn_int_len_call_wp : BigNum.IntBnIntLenCallWp rtR1Env :=
  BigNum.int_bn_int_len_call_wp rtR1Env (has_bn_int_len rtR1Env_sat)
theorem int_bn_require_scratch_call_wp : BigNum.IntBnRequireScratchCallWp rtR1Env :=
  BigNum.int_bn_require_scratch_call_wp rtR1Env (has_bn_require_scratch rtR1Env_sat)
theorem int_bn_load_int_call_wp : BigNum.IntBnLoadIntCallWp rtR1Env :=
  BigNum.int_bn_load_int_call_wp rtR1Env (has_bn_load_int rtR1Env_sat)
theorem int_bn_int_from_limbs_call_wp : BigNum.IntBnIntFromLimbsCallWp rtR1Env :=
  BigNum.int_bn_int_from_limbs_call_wp rtR1Env (has_bn_int_from_limbs rtR1Env_sat)
theorem bn_max_jnz : BigNum.BnMaxJnz rtR1Env := BigNum.bn_max_jnz rtR1Env

end

end LeanQbe.T.LeanLCNF
