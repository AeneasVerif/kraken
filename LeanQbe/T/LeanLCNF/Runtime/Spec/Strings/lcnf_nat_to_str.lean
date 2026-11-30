/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.Base

/-!
# Specification of `lcnf_nat_to_str` (`Runtime.Spec.Strings.lcnf_nat_to_str`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

@[expose] public def lcnfNatToStrSpec : Spec [i64, i64] [i64] := fun (rt, n, ()) m Q X =>
  ∃ (st : RtC0State) (val : Nat) (objs : List LcnfObj) (R : Mem 64 → Prop),
    NatInHeap n val objs ∧
    (∀ o ∈ objs, o.Wf) ∧
    (rtC0Inv rt st ⋆ lcnfHeap objs ⋆ R) m ∧
    let dec := natToDecimalBytes val
    if (n &&& 1#64) ≠ 0#64 then
      let bytes := strAllocBytes (dec.length + 1)
      (st.hasFree bytes ∨ bytes ≤ st.rem) ∧
      ∀ s st' m',
        s ≠ 0#64 → s.toNat % 8 = 0 → st'.PreservesMeta st → st'.rem ≤ st.rem →
        let sObj := mkStrObj s 1#32 (dec.length + 1) dec dec.length
        StrCanon sObj →
        (rtC0Inv rt st' ⋆ lcnfObjMem sObj ⋆ lcnfHeap objs ⋆ R) m' → Q (s, ()) m'
    else
      ∃ nObj, nObj ∈ objs ∧ nObj.addr = n ∧ MpzCanon nObj ∧
        let cn := trimZeroLimbsLen nObj.limbs nObj.arrSize
        (nObj.rc = 1#32 → objs.length ≤ st.workCap ∧ lcnfHeapClosed objs ∧ RcSound n objs) ∧
        if cn = 0 then
          let bytes := strAllocBytes 2
          (st.hasFree bytes ∨ bytes ≤ st.rem) ∧
          ∀ s st' objs' m',
            s ≠ 0#64 → s.toNat % 8 = 0 → st'.PreservesMeta st → st'.rem ≤ st.rem →
            let sObj := mkStrObj s 1#32 2 [UInt8.ofNat 48] 1
            StrCanon sObj → DecObjRel n objs objs' →
            (rtC0Inv rt st' ⋆ lcnfObjMem sObj ⋆ lcnfHeap objs' ⋆ R) m' → Q (s, ()) m'
        else if mpzMaxLimbsNat < cn then
          X "lcnf_panic" [i64, i64] (rt, panicCapCode, ()) m
        else
          let needRem := mpzAllocBytes cn + sarrayAllocBytes (20 * cn) + strAllocBytes (20 * cn + 1)
          needRem ≤ st.rem ∧
          ∀ s st' objs' m',
            s ≠ 0#64 → s.toNat % 8 = 0 → st'.PreservesMeta st → st'.rem ≤ st.rem →
            let sObj := mkStrObj s 1#32 (dec.length + 1) dec dec.length
            StrCanon sObj → DecObjRel n objs objs' →
            (rtC0Inv rt st' ⋆ lcnfObjMem sObj ⋆ lcnfHeap objs' ⋆ R) m' → Q (s, ()) m'

end LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
