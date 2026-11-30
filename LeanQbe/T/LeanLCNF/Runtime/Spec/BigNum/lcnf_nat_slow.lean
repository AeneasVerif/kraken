/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.Base

/-!
# Specification of `lcnf_nat_slow` (`Runtime.Spec.BigNum.lcnf_nat_slow`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

@[expose] def lcnfNatSlowSpec : Spec [i64, i64, i64, i64] [i64] := fun (rt, op, a, b, ()) m Q _ =>
  ∃ (st : RtC0State) (scr : BitVec 64) (scrLimbs : List (BitVec 64))
    (objs : List LcnfObj) (R : Mem 64 → Prop),
    BigNumRtWf rt st scr scrLimbs ∧
    (bigNumRtInv rt st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m ∧
    (if op.toNat ∈ [1, 2, 3, 4, 5, 6, 7, 8, 17] then
      ∃ aVal bVal, natRep a aVal objs ∧ (op.toNat = 17 ∨ natRep b bVal objs) ∧
        natArithOk op.toNat aVal bVal scrLimbs.length st ∧
        ∀ res st' scrLimbs' objs' m',
          st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
          natArithPost op.toNat aVal bVal res objs objs' →
          (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m'
    else if op.toNat ∈ [9, 10, 11, 12, 13, 14, 15, 19] then
      ∃ aVal, (if op.toNat = 14 then aVal = a.toNat else natRep a aVal objs) ∧
        natBitsOk op.toNat aVal b objs scrLimbs.length st ∧
        ∀ res st' scrLimbs' objs' m',
          st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
          natBitsPost op.toNat aVal b res objs objs' →
          (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m'
    else if op.toNat = 16 then
      ∃ aVal bVal, natRep a aVal objs ∧ natRep b bVal objs ∧
        natPowOk aVal bVal scrLimbs.length st ∧
        ∀ res st' scrLimbs' objs' m',
          st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
          natRep res (aVal ^ bVal) objs' →
          (∀ o ∈ objs, o.addr ≠ res → o ∈ objs') →
          (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m'
    else if op.toNat = 18 then
      ∃ aVal bVal, natRep a aVal objs ∧ natRep b bVal objs ∧
        natGcdOk aVal bVal scrLimbs.length st ∧
        ∀ res st' scrLimbs' objs' m',
          st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
          natRep res (Nat.gcd aVal bVal) objs' →
          (∀ o ∈ objs, o ∈ objs') →
          (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m'
    else False)

theorem lcnfNatSlowSpec_xfree : Spec.XFree lcnfNatSlowSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

end
