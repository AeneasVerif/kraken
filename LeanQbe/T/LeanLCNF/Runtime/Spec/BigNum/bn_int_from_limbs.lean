/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.Base

/-!
# Specification of `bn_int_from_limbs` (`Runtime.Spec.BigNum.bn_int_from_limbs`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

@[expose] def bnIntFromLimbsSpec : Spec [i64, i64, i64, i64] [i64] :=
    fun (rt, neg, buf, n, ()) m Q _ =>
  ∃ (st : RtC0State) (bufXs : List (BitVec 64)) (objs : List LcnfObj) (R : Mem 64 → Prop),
    let mag := limbsVal (bufXs.take n.toNat)
    let tn := trimLenLoop bufXs n.toNat
    let val : Int := if tn = 0 then 0 else if neg = 0#64 then (mag : Int) else -(mag : Int)
    n.toNat ≤ bufXs.length ∧ n.toNat ≤ mpzMaxLimbs ∧ st.Bounded48 ∧
    ((val < -(2 ^ 62 : Int) ∨ (2 ^ 62 : Int) ≤ val) →
      st.hasFree (16 + 8 * tn) ∨ 16 + 8 * tn ≤ st.rem) ∧
    (rtC0Inv rt st ⋆ array64 buf bufXs ⋆ lcnfHeap objs ⋆ R) m ∧
    ∀ p st' objs' m',
      st'.PreservesMeta st → st'.rem ≤ st.rem → st'.Bounded48 →
      intRep p val objs' →
      ((-(2 ^ 62 : Int) ≤ val ∧ val < (2 ^ 62 : Int)) → objs' = objs) →
      ((val < -(2 ^ 62 : Int) ∨ (2 ^ 62 : Int) ≤ val) →
        ∃ newObj : LcnfObj, newObj.addr = p ∧ mpzIntCanon newObj val ∧
          objs' = newObj :: objs) →
      (rtC0Inv rt st' ⋆ array64 buf bufXs ⋆ lcnfHeap objs' ⋆ R) m' →
      Q (p, ()) m'

theorem bnIntFromLimbsSpec_xfree : Spec.XFree bnIntFromLimbsSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

end
