/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.Base

/-!
# Specification of `lcnf_string_mk` (`Runtime.Spec.Strings.lcnf_string_mk`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

@[expose] public def lcnfStringMkSpec : Spec [i64, i64] [i64] := fun (rt, cs, ()) m Q X =>
  ∃ (st : RtC0State) (cps : List (BitVec 64)) (objs : List LcnfObj) (R : Mem 64 → Prop),
    IsListInHeap objs cs cps ∧
    (∀ o ∈ objs, o.Wf) ∧
    (cs ≠ 1#64 →
      ∃ o ∈ objs, o.addr = cs ∧
        (o.rc = 1#32 → objs.length ≤ st.workCap ∧ lcnfHeapClosed objs ∧ RcSound cs objs)) ∧
    let bs := utf8EncodeList cps
    (rtC0Inv rt st ⋆ lcnfHeap objs ⋆ R) m ∧
    if strMaxCap ≤ bs.length then
      X "lcnf_panic" [i64, i64] (rt, panicCapCode, ()) m
    else
      let bytes := strAllocBytes (bs.length + 1)
      (st.hasFree bytes ∨ bytes ≤ st.rem) ∧
      ∀ r st' objs' m',
        r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta st → st'.rem ≤ st.rem →
        let rObj := mkStrObj r 1#32 (bs.length + 1) bs (cps.length % 2 ^ 64)
        StrCanon rObj →
        DecObjRel cs objs objs' →
        (rtC0Inv rt st' ⋆ lcnfObjMem rObj ⋆ lcnfHeap objs' ⋆ R) m' → Q (r, ()) m'

end LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
