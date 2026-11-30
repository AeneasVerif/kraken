/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.Base

/-!
# Specification of `bn_add_one` (`Runtime.Spec.BigNum.bn_add_one`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

@[expose] def bnAddOneSpec : Spec [i64, i64, i64] [i64] := fun (a, na, out, ()) m Q _ =>
  ∃ (aXs outXs : List (BitVec 64)) (R : Mem 64 → Prop),
    let sum := limbsVal (aXs.take na.toNat) + 1
    let tn := limbLenNat sum
    na.toNat ≤ aXs.length ∧ na.toNat + 1 ≤ outXs.length ∧ na.toNat + 1 < 2 ^ 64 ∧
    (array64 a aXs ⋆ array64 out outXs ⋆ R) m ∧
    ∀ outXs' m',
      outXs'.length = outXs.length → tn ≤ outXs.length →
      limbsVal (outXs'.take tn) = sum →
      (array64 a aXs ⋆ array64 out outXs' ⋆ R) m' →
      Q (BitVec.ofNat 64 tn, ()) m'

theorem bnAddOneSpec_xfree : Spec.XFree bnAddOneSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

end
