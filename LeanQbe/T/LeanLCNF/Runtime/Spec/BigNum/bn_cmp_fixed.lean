/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.Base

/-!
# Specification of `bn_cmp_fixed` (`Runtime.Spec.BigNum.bn_cmp_fixed`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

@[expose] def bnCmpFixedSpec : Spec [i64, i64, i64] [i64] := fun (a, b, n, ()) m Q _ =>
  ∃ (aXs bXs : List (BitVec 64)) (R : Mem 64 → Prop),
    n.toNat ≤ aXs.length ∧ n.toNat ≤ bXs.length ∧
    (array64 a aXs ⋆ array64 b bXs ⋆ R) m ∧
    Q (cmpResult64 (limbsVal (aXs.take n.toNat)) (limbsVal (bXs.take n.toNat)), ()) m

theorem bnCmpFixedSpec_xfree : Spec.XFree bnCmpFixedSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

end
