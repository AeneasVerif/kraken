/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.Base

/-!
# Specification of `lcnf_string_to_list` (`Runtime.Spec.Strings.lcnf_string_to_list`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

@[expose] public def lcnfStringToListSpec : Spec [i64, i64] [i64] := fun (rt, s, ()) m Q _ =>
  ∃ (st : RtC0State) (sObj : LcnfObj) (objs : List LcnfObj) (R : Mem 64 → Prop),
    sObj ∈ objs ∧ sObj.addr = s ∧ StrCanon sObj ∧
    (∀ o ∈ objs, o.Wf) ∧
    (sObj.rc = 1#32 → objs.length ≤ st.workCap ∧ lcnfHeapClosed objs ∧ RcSound s objs) ∧
    let bs := strPayload sObj
    let cps := utf8DecodeFrom bs 0
    24 * cps.length ≤ st.rem ∧
    (rtC0Inv rt st ⋆ lcnfHeap objs ⋆ R) m ∧
    ∀ res st' resObjs objs' m',
      st'.PreservesMeta st → st'.rem ≤ st.rem →
      ExclListMem res cps resObjs →
      DecObjRel s objs objs' →
      (rtC0Inv rt st' ⋆ lcnfHeap resObjs ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m'

public theorem lcnfStringToListSpec_xfree : Spec.XFree lcnfStringToListSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
