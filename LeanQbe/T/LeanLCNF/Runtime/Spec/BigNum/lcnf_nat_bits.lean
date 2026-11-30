/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.Base

/-!
# Specification of `lcnf_nat_bits` (`Runtime.Spec.BigNum.lcnf_nat_bits`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

@[expose] def lcnfNatBitsSpec : Spec [i64, i64, i64, i64] [i64] := fun (rt, op, a, b, ()) m Q _ =>
  ∃ (st : RtC0State) (scr : BitVec 64) (scrLimbs : List (BitVec 64))
    (objs : List LcnfObj) (aVal : Nat) (R : Mem 64 → Prop),
    BigNumRtWf rt st scr scrLimbs ∧
    (if op.toNat = 14 then aVal = a.toNat else natRep a aVal objs) ∧
    natBitsOk op.toNat aVal b objs scrLimbs.length st ∧
    (bigNumRtInv rt st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m ∧
    ∀ res st' scrLimbs' objs' m',
      st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
      natBitsPost op.toNat aVal b res objs objs' →
      (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' →
      Q (res, ()) m'

theorem lcnfNatBitsSpec_xfree : Spec.XFree lcnfNatBitsSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

end
