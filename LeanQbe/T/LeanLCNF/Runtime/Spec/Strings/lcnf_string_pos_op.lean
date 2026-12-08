/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.Base

/-!
# Specification of `lcnf_string_pos_op` (`Runtime.Spec.Strings.lcnf_string_pos_op`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

@[expose] public def mpzAllocPost (rt : BitVec 64) (st : RtC0State)
    (sObj : LcnfObj) (objs : List LcnfObj) (R : Mem 64 → Prop)
    (newLimbs : List (BitVec 64)) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) : Prop :=
  if 33554429 < newLimbs.length then
    X "lcnf_panic" [i64, i64] (rt, panicCapCode, ()) m
  else
    let reqBytes := mpzAllocBytes newLimbs.length
    (st.hasFree reqBytes ∨ reqBytes ≤ st.rem) ∧
    ∀ r st' m',
      r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta st → st'.rem ≤ st.rem →
      let rObj := mkMpzObj r 1#32 newLimbs
      MpzCanon rObj →
      (rtC0Inv rt st' ⋆ lcnfObjMem rObj ⋆ lcnfObjMem sObj ⋆ lcnfHeap objs ⋆ R) m' →
      Q (r, ()) m'

@[expose] public def lcnfStringPosOpSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, op, s, idxV, endV, ()) m Q X =>
    ∃ (st : RtC0State) (sObj : LcnfObj) (objs : List LcnfObj) (R : Mem 64 → Prop),
      sObj.addr = s ∧ StrCanon sObj ∧
      (∀ o ∈ objs, o.Wf) ∧
      (rtC0Inv rt st ⋆ lcnfObjMem sObj ⋆ lcnfHeap objs ⋆ R) m ∧
      let bs := strPayload sObj
      if op = 1#64 ∧ ((idxV &&& 1#64) = 0#64 ∨ idxV = 0xffffffffffffffff#64) then
        if (idxV &&& 1#64) = 0#64 then
          ∃ iObj ∈ objs, iObj.addr = idxV ∧ MpzCanon iObj ∧
            mpzAllocPost rt st sObj objs R (mpzLimbsSucc (iObj.limbs.take iObj.arrSize)) m Q X
        else
          mpzAllocPost rt st sObj objs R [0x8000000000000000#64] m Q X
      else if op = 0#64 ∨ op = 1#64 ∨ op = 2#64 ∨ op = 4#64 ∨ op = 5#64 then
        ∀ m', (rtC0Inv rt st ⋆ lcnfObjMem sObj ⋆ lcnfHeap objs ⋆ R) m' →
          Q (strPosOpVal op bs idxV endV, ()) m'
      else if op = 3#64 then
        let range := strPosExtractRange bs idxV endV
        let b := range.1
        let e := range.2
        let sub := if b < e then (bs.take e).drop b else []
        let subLen := if b < e then utf8CountFrom (bs.take e) b else 0
        let reqBytes := strAllocBytes (sub.length + 1)
        (st.hasFree reqBytes ∨ reqBytes ≤ st.rem) ∧
        ∀ r st' m',
          r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta st → st'.rem ≤ st.rem →
          let rObj := mkStrObj r 1#32 (sub.length + 1) sub subLen
          StrCanon rObj →
          (rtC0Inv rt st' ⋆ lcnfObjMem rObj ⋆ lcnfObjMem sObj ⋆ lcnfHeap objs ⋆ R) m' →
          Q (r, ()) m'
      else
        X "lcnf_panic" [i64, i64] (rt, 1#64, ()) m

end LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
