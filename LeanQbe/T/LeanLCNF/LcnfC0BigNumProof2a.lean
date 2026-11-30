/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0BigNumProof1
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_add
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_add_one
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_sub
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_sub_one
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_bitwise

/-!
# Backwards-Compatible Specialization Shell for `LcnfC0BigNumProof2a`

Specializes the `Γ`-parametric WP proofs in `Runtime.Proofs.BigNum.*` (`bn_add`,
`bn_add_one`, `bn_sub`, `bn_sub_one`, `bn_bitwise`) against `rtR1Env` and re-exports
`array64_append` for legacy downstream callers (`LcnfC0BigNumProof{3..5,}`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF

open LeanQbe.T

export LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum (array64_append)

theorem bn_add_wp :
    ∀ xs m Q X, bnAddSpec xs m Q X → Func.wp rtR1Env bn_add.body xs m Q X :=
  Runtime.Proofs.BigNum.bn_add_wp rtR1Env (Runtime.Spec.BigNum.has_bn_trim rtR1Env_sat)

theorem bn_add_one_wp :
    ∀ xs m Q X, bnAddOneSpec xs m Q X → Func.wp rtR1Env bn_add_one.body xs m Q X :=
  Runtime.Proofs.BigNum.bn_add_one_wp rtR1Env (Runtime.Spec.BigNum.has_bn_trim rtR1Env_sat)

theorem bn_sub_wp :
    ∀ xs m Q X, bnSubSpec xs m Q X → Func.wp rtR1Env bn_sub.body xs m Q X :=
  Runtime.Proofs.BigNum.bn_sub_wp rtR1Env (Runtime.Spec.BigNum.has_bn_trim rtR1Env_sat)

theorem bn_sub_one_wp :
    ∀ xs m Q X, bnSubOneSpec xs m Q X → Func.wp rtR1Env bn_sub_one.body xs m Q X :=
  Runtime.Proofs.BigNum.bn_sub_one_wp rtR1Env (Runtime.Spec.BigNum.has_bn_trim rtR1Env_sat)

theorem bn_bitwise_wp :
    ∀ xs m Q X, bnBitwiseSpec xs m Q X → Func.wp rtR1Env bn_bitwise.body xs m Q X :=
  Runtime.Proofs.BigNum.bn_bitwise_wp rtR1Env (Runtime.Spec.BigNum.has_bn_trim rtR1Env_sat)

end LeanQbe.T.LeanLCNF
