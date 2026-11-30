/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.Arith
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Logic.C0Step
public import LeanQbe.T.Logic.MemLemmas
public import LeanQbe.T.Logic.Rules
public import LeanQbe.T.LeanLCNF.Runtime.Ref.BigNumMath
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath

/-!
# Legacy Compatibility Shell for `LcnfC0BigNumMath`

Re-exports pure definitions from `Runtime.Ref.BigNumMath` and proof lemmas from
`Runtime.Proofs.Lib.BigNumMath`. Retired in Wave 3 (`L7`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF

export LeanQbe.T.LeanLCNF.Runtime.Ref (trimLenLoop cmpLimbsFixed cmpLimbs)

namespace trimLenLoop
export LeanQbe.T.LeanLCNF.Runtime.Ref.trimLenLoop (eq_1 eq_2 eq_def)
end trimLenLoop

namespace cmpLimbsFixed
theorem eq_1 (a b : List (BitVec 64)) : cmpLimbsFixed a b 0 = 0 :=
  LeanQbe.T.LeanLCNF.Runtime.Ref.cmpLimbsFixed.eq_1 a b
theorem eq_2 (a b : List (BitVec 64)) (k : Nat) :
    cmpLimbsFixed a b k.succ =
      if a[k]! < b[k]! then -1 else if b[k]! < a[k]! then 1 else cmpLimbsFixed a b k :=
  LeanQbe.T.LeanLCNF.Runtime.Ref.cmpLimbsFixed.eq_2 a b k
end cmpLimbsFixed

namespace cmpLimbs
theorem eq_1 (a : List (BitVec 64)) (na : Nat) (b : List (BitVec 64)) (nb : Nat) :
    cmpLimbs a na b nb =
      have ta := trimLenLoop a na
      have tb := trimLenLoop b nb
      if ta < tb then -1 else if tb < ta then 1 else cmpLimbsFixed a b ta :=
  LeanQbe.T.LeanLCNF.Runtime.Ref.cmpLimbs.eq_1 a na b nb
end cmpLimbs

export LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib (
  limbsVal_singleton limbsVal_snoc limbsVal_replicate_zero limbsVal_take_zero
  list_take_succ_append limbsVal_take_succ limbsVal_take_lt_pow
  bv64_toNat_pos_of_ne bv64_ne_of_toNat_ne list_getLast!_eq_getLast limbsVal_zero_iff
  trimLenLoop_le trimLenLoop_nonzero trimLenLoop_upper_zero limbsVal_trimLenLoop
  trimLenLoop_eq_zero_iff trimLenLoop_idem getLast_take_ne_zero limbsVal_ge_pow_of_nonzero_last
  cmpLimbsFixed_spec cmpLimbs_spec
  addc64_nat subb64_nat umul128_nat mac_step_nat
  sub_borrow_false_of_le sub_one_borrow_false_of_pos
  testBit_add_pow64 limbsVal_testBit limbsVal_log2 ofNat64_mask_bits
  divmod_bit_step pow_limbs_bound int_signed_val_eq
  int_ediv_emod_of_natAbs int_tdiv_tmod_of_natAbs
  bn_region_to_array64 array64_to_region_len intSmallEnc_toInt)

end LeanQbe.T.LeanLCNF

end
