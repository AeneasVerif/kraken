/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.Base

/-!
# Specification of `bn_trim` (`Runtime.Spec.BigNum.bn_trim`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

@[expose] def bnTrimSpec : Spec [i64, i64] [i64] := fun (buf, n, ()) m Q _ =>
  ∃ (xs : List (BitVec 64)) (R : Mem 64 → Prop),
    n.toNat ≤ xs.length ∧ (array64 buf xs ⋆ R) m ∧
    Q (BitVec.ofNat 64 (trimLenLoop xs n.toNat), ()) m

theorem bnTrimSpec_xfree : Spec.XFree bnTrimSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

end
