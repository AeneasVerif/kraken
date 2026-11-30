/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.Base

/-!
# Specification of `lcnf_int_conv` (`Runtime.Spec.BigNum.lcnf_int_conv`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

@[expose] def lcnfIntConvSpec : Spec [i64, i64, i64] [i64] := fun (rt, op, a, ()) m Q _ =>
  ∃ (st : RtC0State) (scr : BitVec 64) (scrLimbs : List (BitVec 64))
    (objs : List LcnfObj) (R : Mem 64 → Prop),
    BigNumRtWf rt st scr scrLimbs ∧
    (bigNumRtInv rt st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m ∧
    (if op.toNat = 1 then
      ∃ aVal : Nat, natRep a aVal objs ∧
        ((2 ^ 62 ≤ aVal ∧ aVal < 2 ^ 63) → canAllocBytes st 24) ∧
        ∀ res st' scrLimbs' objs' m',
          st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
          intRep res (aVal : Int) objs' →
          (∀ o ∈ objs, o ∈ objs') →
          (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m'
    else if op.toNat = 13 then
      let z : Int := a.toInt
      ((z < -(2 ^ 62 : Int) ∨ (2 ^ 62 : Int) ≤ z) → canAllocBytes st 24) ∧
      ∀ res st' scrLimbs' objs' m',
        st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
        intRep res z objs' →
        (∀ o ∈ objs, o ∈ objs') →
        (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m'
    else if op.toNat = 16 then
      ∃ z : Int, intRep a z objs ∧
        ∀ m', (bigNumRtInv rt st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m' →
          Q (if (0 : Int) ≤ z then 1#64 else 0#64, ()) m'
    else if op.toNat = 2 then
      ∃ aVal : Nat, natRep a aVal objs ∧
        let z := Int.negSucc aVal
        let tn := limbLenNat (aVal + 1)
        tn ≤ mpzMaxLimbs ∧
        (2 ^ 63 ≤ aVal →
          limbLenNat aVal + 1 ≤ scrLimbs.length ∧
          objs.length ≤ st.workCap ∧ (∀ o ∈ objs, o.Wf) ∧ lcnfHeapClosed objs ∧
          (∀ o ∈ objs, o.addr = a → o.rc = 1#32 → RcSound a objs) ∧
          16 + 8 * tn ≤ st.rem) ∧
        ((aVal < 2 ^ 63 ∧ z < -(2 ^ 62 : Int)) → canAllocBytes st 24) ∧
        ∀ res st' scrLimbs' objs' m',
          st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
          intRep res z objs' →
          (∀ o ∈ objs, o.addr ≠ a → ∃ o' ∈ objs', o'.addr = o.addr ∧ o'.tag = o.tag ∧
            o'.other = o.other ∧ o'.arrSize = o.arrSize ∧ o'.cap = o.cap ∧
            o'.limbs = o.limbs ∧ (o.Wf → o'.Wf)) →
          (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m'
    else if op.toNat = 3 then
      ∃ z : Int, intRep a z objs ∧
        (z ≠ 0 → limbLenNat z.natAbs ≤ scrLimbs.length ∧
          ((-z < -(2 ^ 62 : Int) ∨ (2 ^ 62 : Int) ≤ -z) →
            canAllocBytes st (16 + 8 * limbLenNat z.natAbs))) ∧
        ∀ res st' scrLimbs' objs' m',
          st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
          intRep res (-z) objs' →
          (∀ o ∈ objs, o ∈ objs') →
          (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m'
    else if op.toNat = 9 then
      ∃ z : Int, intRep a z objs ∧
        (z ≠ 0 → limbLenNat z.natAbs ≤ scrLimbs.length ∧
          (2 ^ 63 ≤ z.natAbs → canAllocBytes st (16 + 8 * limbLenNat z.natAbs))) ∧
        ∀ res st' scrLimbs' objs' m',
          st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
          natRep res z.natAbs objs' →
          (∀ o ∈ objs, o ∈ objs') →
          (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m'
    else False)

theorem lcnfIntConvSpec_xfree : Spec.XFree lcnfIntConvSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

end
