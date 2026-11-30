/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.Base

/-!
# Specification of `bn_zero` (`Runtime.Spec.BigNum.bn_zero`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

@[expose] def bnZeroSpec : Spec [i64, i64] [] := fun (dst, n, ()) m Q _ =>
  ∃ (xs : List (BitVec 64)) (R : Mem 64 → Prop),
    n.toNat ≤ xs.length ∧ (array64 dst xs ⋆ R) m ∧
    ∀ m', (array64 dst (List.replicate n.toNat 0#64 ++ xs.drop n.toNat) ⋆ R) m' → Q () m'

theorem bnZeroSpec_xfree : Spec.XFree bnZeroSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

end
