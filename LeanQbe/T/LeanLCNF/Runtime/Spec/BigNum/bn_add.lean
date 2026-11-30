/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.Base

/-!
# Specification of `bn_add` (`Runtime.Spec.BigNum.bn_add`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

@[expose] def bnAddSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
    fun (a, na, b, nb, out, ()) m Q _ =>
  ∃ (aXs bXs outXs : List (BitVec 64)) (R : Mem 64 → Prop),
    let sum := limbsVal (aXs.take na.toNat) + limbsVal (bXs.take nb.toNat)
    let tn := limbLenNat sum
    na.toNat ≤ aXs.length ∧ nb.toNat ≤ bXs.length ∧
    max na.toNat nb.toNat + 1 ≤ outXs.length ∧ max na.toNat nb.toNat + 1 < 2 ^ 64 ∧
    (array64 a aXs ⋆ array64 b bXs ⋆ array64 out outXs ⋆ R) m ∧
    ∀ outXs' m',
      outXs'.length = outXs.length → tn ≤ outXs.length →
      limbsVal (outXs'.take tn) = sum →
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 out outXs' ⋆ R) m' →
      Q (BitVec.ofNat 64 tn, ()) m'

theorem bnAddSpec_xfree : Spec.XFree bnAddSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

end
