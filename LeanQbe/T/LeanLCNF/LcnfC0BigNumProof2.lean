/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0BigNumProof2a
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_mul
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_shl
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_shr
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_divmod

/-!
# Backwards-Compatible Specialization Shell for `LcnfC0BigNumProof2`

Specializes the `Γ`-parametric WP proofs in `Runtime.Proofs.BigNum.*` (`bn_mul`, `bn_shl`,
`bn_shr`, `bn_divmod`) against `rtR1Env`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF

open LeanQbe.T

theorem bn_mul_wp :
    ∀ xs m Q X, bnMulSpec xs m Q X → Func.wp rtR1Env bn_mul.body xs m Q X :=
  Runtime.Proofs.BigNum.bn_mul_wp rtR1Env
    (Runtime.Spec.BigNum.has_bn_zero rtR1Env_sat)
    (Runtime.Spec.BigNum.has_bn_trim rtR1Env_sat)

theorem bn_shl_wp :
    ∀ xs m Q X, bnShlSpec xs m Q X → Func.wp rtR1Env bn_shl.body xs m Q X :=
  Runtime.Proofs.BigNum.bn_shl_wp rtR1Env (Runtime.Spec.BigNum.has_bn_zero rtR1Env_sat)
    (Runtime.Spec.BigNum.has_bn_copy rtR1Env_sat) (Runtime.Spec.BigNum.has_bn_trim rtR1Env_sat)

theorem bn_shr_wp :
    ∀ xs m Q X, bnShrSpec xs m Q X → Func.wp rtR1Env bn_shr.body xs m Q X :=
  Runtime.Proofs.BigNum.bn_shr_wp rtR1Env
    (Runtime.Spec.BigNum.has_bn_copy rtR1Env_sat)
    (Runtime.Spec.BigNum.has_bn_trim rtR1Env_sat)

theorem bn_divmod_wp :
    ∀ xs m Q X, bnDivModSpec xs m Q X → Func.wp rtR1Env bn_divmod.body xs m Q X :=
  Runtime.Proofs.BigNum.bn_divmod_wp rtR1Env
    (Runtime.Spec.BigNum.has_bn_zero rtR1Env_sat)
    (Runtime.Spec.BigNum.has_bn_cmp_fixed rtR1Env_sat)

end LeanQbe.T.LeanLCNF
