/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.Base

/-!
# Specification of `bn_shr` (`Runtime.Spec.BigNum.bn_shr`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

@[expose] def bnShrSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
    fun (a, na, ws, bs, out, ()) m Q _ =>
  ∃ (aXs outXs : List (BitVec 64)) (R : Mem 64 → Prop),
    let res := limbsVal (aXs.take na.toNat) >>> (64 * ws.toNat + bs.toNat)
    let tn := limbLenNat res
    na.toNat ≤ aXs.length ∧ bs.toNat < 64 ∧
    (na.toNat ≤ ws.toNat ∨ na.toNat - ws.toNat ≤ outXs.length) ∧
    (array64 a aXs ⋆ array64 out outXs ⋆ R) m ∧
    ∀ outXs' m',
      outXs'.length = outXs.length → tn ≤ outXs.length →
      limbsVal (outXs'.take tn) = res →
      (array64 a aXs ⋆ array64 out outXs' ⋆ R) m' →
      Q (BitVec.ofNat 64 tn, ()) m'

theorem bnShrSpec_xfree : Spec.XFree bnShrSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

end
