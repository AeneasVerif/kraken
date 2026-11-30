/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0BigNumProof3
public import LeanQbe.T.LeanLCNF.LcnfC0BigNumProof4
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.lcnf_nat_bits
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.lcnf_nat_slow
import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

/-!
# Backwards-Compatible Specialization Shell for `LcnfC0BigNumProof5`

Specializes the `Γ`-parametric WP proofs in `Runtime.Proofs.BigNum.lcnf_nat_bits` and
`Runtime.Proofs.BigNum.lcnf_nat_slow` against `rtR1Env`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

section
local notation "r1" => rtR1Env_sat

theorem lcnf_nat_bits_wp (xs : Tup Val [i64, i64, i64, i64]) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) (h : lcnfNatBitsSpec xs m Q X) :
    Func.wp rtR1Env lcnf_nat_bits.body xs m Q X :=
  Runtime.Proofs.BigNum.lcnf_nat_bits_wp rtR1Env (has_lcnf_nat_alloc r1) (has_bn_require_scratch r1)
    (has_bn_trim r1) (has_bn_nat_from_limbs r1) (has_bn_nat_len r1) (has_bn_load_nat r1)
    (has_bn_bitwise r1) (has_bn_shl r1) (has_bn_shr r1) xs m Q X h

theorem lcnf_nat_slow_wp (xs : Tup Val [i64, i64, i64, i64]) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) (h : lcnfNatSlowSpec xs m Q X) :
    Func.wp rtR1Env lcnf_nat_slow.body xs m Q X :=
  Runtime.Proofs.BigNum.lcnf_nat_slow_wp rtR1Env (has_bn_nat_pow r1)
    (has_bn_nat_gcd r1) (has_lcnf_nat_arith r1) (has_lcnf_nat_bits r1) xs m Q X h

end

end LeanQbe.T.LeanLCNF
