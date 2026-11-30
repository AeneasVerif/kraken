/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.Base

/-!
# Specification of `bn_nat_len` (`Runtime.Spec.BigNum.bn_nat_len`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

@[expose] def bnNatLenSpec : Spec [i64] [i64] := fun (a, ()) m Q _ =>
  ∃ (val : Nat) (objs : List LcnfObj) (R : Mem 64 → Prop),
    natRep a val objs ∧ (lcnfHeap objs ⋆ R) m ∧
    Q (BitVec.ofNat 64 (limbLenNat val), ()) m

theorem bnNatLenSpec_xfree : Spec.XFree bnNatLenSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

end
