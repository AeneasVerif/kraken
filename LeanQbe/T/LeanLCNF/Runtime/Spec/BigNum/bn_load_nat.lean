/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.Base

/-!
# Specification of `bn_load_nat` (`Runtime.Spec.BigNum.bn_load_nat`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

@[expose] def bnLoadNatSpec : Spec [i64, i64] [i64] := fun (a, dst, ()) m Q _ =>
  ∃ (val : Nat) (objs : List LcnfObj) (dstXs : List (BitVec 64)) (R : Mem 64 → Prop),
    let len := limbLenNat val
    natRep a val objs ∧ len ≤ dstXs.length ∧
    (lcnfHeap objs ⋆ array64 dst dstXs ⋆ R) m ∧
    ∀ dstXs' m',
      dstXs'.length = dstXs.length →
      limbsVal (dstXs'.take len) = val →
      dstXs'.drop len = dstXs.drop len →
      (lcnfHeap objs ⋆ array64 dst dstXs' ⋆ R) m' →
      Q (BitVec.ofNat 64 len, ()) m'

theorem bnLoadNatSpec_xfree : Spec.XFree bnLoadNatSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

end
