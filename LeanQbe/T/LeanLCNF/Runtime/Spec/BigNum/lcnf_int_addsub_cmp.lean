/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.Base

/-!
# Specification of `lcnf_int_addsub_cmp` (`Runtime.Spec.BigNum.lcnf_int_addsub_cmp`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

@[expose] def lcnfIntAddSubCmpSpec : Spec [i64, i64, i64, i64] [i64] :=
    fun (rt, op, a, b, ()) m Q _ =>
  ∃ (st : RtC0State) (scr : BitVec 64) (scrLimbs : List (BitVec 64))
    (objs : List LcnfObj) (aVal bVal : Int) (R : Mem 64 → Prop),
    let na := limbLenNat aVal.natAbs
    let nb := limbLenNat bVal.natAbs
    BigNumRtWf rt st scr scrLimbs ∧
    intRep a aVal objs ∧ intRep b bVal objs ∧
    na + nb + max na nb + 1 ≤ scrLimbs.length ∧
    op.toNat ∈ [4, 5, 10, 11, 12] ∧
    (op.toNat ∈ [4, 5] →
      let z := if op.toNat = 4 then aVal + bVal else aVal - bVal
      let tn := limbLenNat z.natAbs
      tn ≤ mpzMaxLimbs ∧
      ((z < -(2 ^ 62 : Int) ∨ (2 ^ 62 : Int) ≤ z) → canAllocBytes st (16 + 8 * tn))) ∧
    (bigNumRtInv rt st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m ∧
    ∀ res st' scrLimbs' objs' m',
      st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
      (if op.toNat = 4 then intRep res (aVal + bVal) objs' ∧ (∀ o ∈ objs, o ∈ objs')
       else if op.toNat = 5 then intRep res (aVal - bVal) objs' ∧ (∀ o ∈ objs, o ∈ objs')
       else if op.toNat = 10 then res = (if aVal = bVal then 1#64 else 0#64) ∧ objs' = objs
       else if op.toNat = 11 then res = (if aVal < bVal then 1#64 else 0#64) ∧ objs' = objs
       else res = (if aVal ≤ bVal then 1#64 else 0#64) ∧ objs' = objs) →
      (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' →
      Q (res, ()) m'

theorem lcnfIntAddSubCmpSpec_xfree : Spec.XFree lcnfIntAddSubCmpSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

end
