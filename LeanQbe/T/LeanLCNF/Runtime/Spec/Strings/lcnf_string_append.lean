/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.Base

/-!
# Specification of `lcnf_string_append` (`Runtime.Spec.Strings.lcnf_string_append`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

@[expose] public def lcnfStringAppendSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, s1, s2, ()) m Q X =>
  ∃ (st : RtC0State) (s1Obj s2Obj : LcnfObj) (objs : List LcnfObj) (R : Mem 64 → Prop),
    s1Obj ∈ objs ∧ s1Obj.addr = s1 ∧ StrCanon s1Obj ∧
    s2Obj ∈ objs ∧ s2Obj.addr = s2 ∧ StrCanon s2Obj ∧
    (∀ o ∈ objs, o.Wf) ∧
    (rtC0Inv rt st ⋆ lcnfHeap objs ⋆ R) m ∧
    let p1 := strPayload s1Obj
    let p2 := strPayload s2Obj
    if p2.length = 0 then
      Q (s1, ()) m
    else if strMaxCap ≤ p1.length + p2.length then
      X "lcnf_panic" [i64, i64] (rt, panicCapCode, ()) m
    else
      let newPayload := p1 ++ p2
      let newLen := (s1Obj.strLen + s2Obj.strLen) % 2 ^ 64
      let inPlace := s1Obj.rc = 1#32 ∧ newPayload.length + 1 ≤ s1Obj.cap
      let newCap :=
        if inPlace then s1Obj.cap else strGrowCap s1Obj.rc s1Obj.cap (newPayload.length + 1)
      let reqBytes := strAllocBytes newCap
      (¬ inPlace → (st.hasFree reqBytes ∨ reqBytes ≤ st.rem) ∧
        (s1Obj.rc = 1#32 → objs.length ≤ st.workCap ∧ lcnfHeapClosed objs ∧ RcSound s1 objs)) ∧
      ∀ r st' objs' m',
        r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta st → st'.rem ≤ st.rem →
        (inPlace →
          r = s1 ∧ st' = st ∧
          objs' = objs.map (fun o =>
            if o.addr = s1 then mkStrObj s1 1#32 s1Obj.cap newPayload newLen else o)) →
        (¬ inPlace → ∃ objs1, DecObjRel s1 objs objs1 ∧
          objs' = mkStrObj r 1#32 newCap newPayload newLen :: objs1) →
        (rtC0Inv rt st' ⋆ lcnfHeap objs' ⋆ R) m' → Q (r, ()) m'

end LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
