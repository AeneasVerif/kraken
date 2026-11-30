/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.Base

/-!
# Specification of `bn_sub` (`Runtime.Spec.BigNum.bn_sub`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

@[expose] def bnSubSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
    fun (a, na, b, nb, out, ()) m Q _ =>
  ∃ (aXs bXs outXs : List (BitVec 64)) (R : Mem 64 → Prop),
    let aVal := limbsVal (aXs.take na.toNat)
    let bVal := limbsVal (bXs.take nb.toNat)
    let diff := aVal - bVal
    let tn := limbLenNat diff
    na.toNat ≤ aXs.length ∧ nb.toNat ≤ bXs.length ∧ na.toNat ≤ outXs.length ∧
    bVal ≤ aVal ∧
    (array64 a aXs ⋆ array64 b bXs ⋆ array64 out outXs ⋆ R) m ∧
    ∀ outXs' m',
      outXs'.length = outXs.length → tn ≤ outXs.length →
      limbsVal (outXs'.take tn) = diff →
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 out outXs' ⋆ R) m' →
      Q (BitVec.ofNat 64 tn, ()) m'

theorem bnSubSpec_xfree : Spec.XFree bnSubSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

end
