/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.Base

/-!
# Specification of `bn_load_int` (`Runtime.Spec.BigNum.bn_load_int`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

@[expose] def bnLoadIntSpec : Spec [i64, i64] [i64] := fun (a, dst, ()) m Q _ =>
  ∃ (val : Int) (objs : List LcnfObj) (dstXs : List (BitVec 64)) (R : Mem 64 → Prop),
    let len := limbLenNat val.natAbs
    let negBit : BitVec 64 := if val < 0 then 1#64 else 0#64
    let info := (BitVec.ofNat 64 len <<< 1) ||| negBit
    intRep a val objs ∧ len ≤ dstXs.length ∧
    (lcnfHeap objs ⋆ array64 dst dstXs ⋆ R) m ∧
    ∀ dstXs' m',
      dstXs'.length = dstXs.length →
      limbsVal (dstXs'.take len) = val.natAbs →
      dstXs'.drop len = dstXs.drop len →
      (lcnfHeap objs ⋆ array64 dst dstXs' ⋆ R) m' →
      Q (info, ()) m'

theorem bnLoadIntSpec_xfree : Spec.XFree bnLoadIntSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

end
