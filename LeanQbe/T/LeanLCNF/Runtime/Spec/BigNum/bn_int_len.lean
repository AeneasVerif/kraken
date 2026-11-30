/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.Base

/-!
# Specification of `bn_int_len` (`Runtime.Spec.BigNum.bn_int_len`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

@[expose] def bnIntLenSpec : Spec [i64] [i64] := fun (a, ()) m Q _ =>
  ∃ (val : Int) (objs : List LcnfObj) (R : Mem 64 → Prop),
    intRep a val objs ∧ (lcnfHeap objs ⋆ R) m ∧
    Q (BitVec.ofNat 64 (limbLenNat val.natAbs), ()) m

theorem bnIntLenSpec_xfree : Spec.XFree bnIntLenSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

end
