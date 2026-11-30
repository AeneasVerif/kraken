/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.Base

/-!
# Specification of `bn_shl` (`Runtime.Spec.BigNum.bn_shl`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

@[expose] def bnShlSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
    fun (a, na, ws, bs, out, ()) m Q _ =>
  ∃ (aXs outXs : List (BitVec 64)) (R : Mem 64 → Prop),
    let res := limbsVal (aXs.take na.toNat) <<< (64 * ws.toNat + bs.toNat)
    let tn := limbLenNat res
    na.toNat ≤ aXs.length ∧ bs.toNat < 64 ∧
    (na.toNat = 0 ∨ ws.toNat + na.toNat + 1 ≤ outXs.length) ∧
    ws.toNat + na.toNat + 1 < 2 ^ 64 ∧
    (array64 a aXs ⋆ array64 out outXs ⋆ R) m ∧
    ∀ outXs' m',
      outXs'.length = outXs.length → tn ≤ outXs.length →
      limbsVal (outXs'.take tn) = res →
      (array64 a aXs ⋆ array64 out outXs' ⋆ R) m' →
      Q (BitVec.ofNat 64 tn, ()) m'

theorem bnShlSpec_xfree : Spec.XFree bnShlSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

end
