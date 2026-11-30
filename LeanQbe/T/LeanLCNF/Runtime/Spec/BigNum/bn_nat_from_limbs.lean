/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.Base

/-!
# Specification of `bn_nat_from_limbs` (`Runtime.Spec.BigNum.bn_nat_from_limbs`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

@[expose] def bnNatFromLimbsSpec : Spec [i64, i64, i64] [i64] := fun (rt, buf, n, ()) m Q _ =>
  ∃ (st : RtC0State) (bufXs : List (BitVec 64)) (objs : List LcnfObj) (R : Mem 64 → Prop),
    let val := limbsVal (bufXs.take n.toNat)
    let tn := trimLenLoop bufXs n.toNat
    n.toNat ≤ bufXs.length ∧ n.toNat ≤ mpzMaxLimbs ∧ st.Bounded48 ∧
    (2 ^ 63 ≤ val → st.hasFree (16 + 8 * tn) ∨ 16 + 8 * tn ≤ st.rem) ∧
    (rtC0Inv rt st ⋆ array64 buf bufXs ⋆ lcnfHeap objs ⋆ R) m ∧
    ∀ p st' objs' m',
      st'.PreservesMeta st → st'.rem ≤ st.rem → st'.Bounded48 →
      natRep p val objs' →
      (val < 2 ^ 63 → objs' = objs) →
      (2 ^ 63 ≤ val → ∃ newObj : LcnfObj, newObj.addr = p ∧ mpzNatCanon newObj val ∧
        objs' = newObj :: objs) →
      (rtC0Inv rt st' ⋆ array64 buf bufXs ⋆ lcnfHeap objs' ⋆ R) m' →
      Q (p, ()) m'

theorem bnNatFromLimbsSpec_xfree : Spec.XFree bnNatFromLimbsSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

end
