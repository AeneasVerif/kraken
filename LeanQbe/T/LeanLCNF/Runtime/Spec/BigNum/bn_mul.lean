/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.Base

/-!
# Specification of `bn_mul` (`Runtime.Spec.BigNum.bn_mul`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

@[expose] def bnMulSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
    fun (a, na, b, nb, out, ()) m Q _ =>
  ∃ (aXs bXs outXs : List (BitVec 64)) (R : Mem 64 → Prop),
    let prod := limbsVal (aXs.take na.toNat) * limbsVal (bXs.take nb.toNat)
    let tn := limbLenNat prod
    na.toNat ≤ aXs.length ∧ nb.toNat ≤ bXs.length ∧
    na.toNat + nb.toNat ≤ outXs.length ∧ na.toNat + nb.toNat < 2 ^ 64 ∧
    (array64 a aXs ⋆ array64 b bXs ⋆ array64 out outXs ⋆ R) m ∧
    ∀ outXs' m',
      outXs'.length = outXs.length → tn ≤ outXs.length →
      limbsVal (outXs'.take tn) = prod →
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 out outXs' ⋆ R) m' →
      Q (BitVec.ofNat 64 tn, ()) m'

theorem bnMulSpec_xfree : Spec.XFree bnMulSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

end
