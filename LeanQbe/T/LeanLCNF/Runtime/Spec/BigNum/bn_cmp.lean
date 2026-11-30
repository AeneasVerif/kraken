/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.Base

/-!
# Specification of `bn_cmp` (`Runtime.Spec.BigNum.bn_cmp`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

@[expose] def bnCmpSpec : Spec [i64, i64, i64, i64] [i64] := fun (a, na, b, nb, ()) m Q _ =>
  ∃ (aXs bXs : List (BitVec 64)) (R : Mem 64 → Prop),
    na.toNat ≤ aXs.length ∧ nb.toNat ≤ bXs.length ∧
    (array64 a aXs ⋆ array64 b bXs ⋆ R) m ∧
    Q (cmpResult64 (limbsVal (aXs.take na.toNat)) (limbsVal (bXs.take nb.toNat)), ()) m

theorem bnCmpSpec_xfree : Spec.XFree bnCmpSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

end
