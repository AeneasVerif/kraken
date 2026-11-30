/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.Base

/-!
# Specification of `bn_copy` (`Runtime.Spec.BigNum.bn_copy`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

@[expose] def bnCopySpec : Spec [i64, i64, i64] [] := fun (dst, src, n, ()) m Q _ =>
  ∃ (dstXs srcXs : List (BitVec 64)) (R : Mem 64 → Prop),
    n.toNat ≤ dstXs.length ∧ n.toNat ≤ srcXs.length ∧
    (array64 dst dstXs ⋆ array64 src srcXs ⋆ R) m ∧
    ∀ m',
      (array64 dst (srcXs.take n.toNat ++ dstXs.drop n.toNat) ⋆ array64 src srcXs ⋆ R) m' →
      Q () m'

theorem bnCopySpec_xfree : Spec.XFree bnCopySpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

end
