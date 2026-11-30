/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.Base

/-!
# Specification of `bn_sub_one` (`Runtime.Spec.BigNum.bn_sub_one`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

@[expose] def bnSubOneSpec : Spec [i64, i64, i64] [i64] := fun (a, na, out, ()) m Q _ =>
  ∃ (aXs outXs : List (BitVec 64)) (R : Mem 64 → Prop),
    let aVal := limbsVal (aXs.take na.toNat)
    let diff := aVal - 1
    let tn := limbLenNat diff
    na.toNat ≤ aXs.length ∧ na.toNat ≤ outXs.length ∧ (na.toNat = 0 ∨ 1 ≤ aVal) ∧
    (array64 a aXs ⋆ array64 out outXs ⋆ R) m ∧
    ∀ outXs' m',
      outXs'.length = outXs.length → tn ≤ outXs.length →
      limbsVal (outXs'.take tn) = diff →
      (array64 a aXs ⋆ array64 out outXs' ⋆ R) m' →
      Q (BitVec.ofNat 64 tn, ()) m'

theorem bnSubOneSpec_xfree : Spec.XFree bnSubOneSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

end
