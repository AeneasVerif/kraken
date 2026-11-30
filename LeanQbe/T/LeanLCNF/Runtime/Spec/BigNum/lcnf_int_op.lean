/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.Base
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.lcnf_int_conv
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.lcnf_int_addsub_cmp
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.lcnf_int_muldiv

/-!
# Specification of `lcnf_int_op` (`Runtime.Spec.BigNum.lcnf_int_op`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

@[expose] def lcnfIntOpSpec : Spec [i64, i64, i64, i64] [i64] := fun (rt, op, a, b, ()) m Q _ =>
  ∃ (st : RtC0State) (scr : BitVec 64) (scrLimbs : List (BitVec 64))
    (objs : List LcnfObj) (R : Mem 64 → Prop),
    BigNumRtWf rt st scr scrLimbs ∧
    (bigNumRtInv rt st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m ∧
    (if op.toNat ∈ [1, 2, 3, 9, 13, 16] then
      lcnfIntConvSpec (rt, op, a, ()) m Q (fun _ _ _ _ => False)
    else if op.toNat ∈ [4, 5, 10, 11, 12] then
      lcnfIntAddSubCmpSpec (rt, op, a, b, ()) m Q (fun _ _ _ _ => False)
    else if op.toNat ∈ [6, 7, 8, 14, 15] then
      lcnfIntMulDivSpec (rt, op, a, b, ()) m Q (fun _ _ _ _ => False)
    else False)

theorem lcnfIntOpSpec_xfree : Spec.XFree lcnfIntOpSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

end
