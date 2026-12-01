/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.Base

/-!
# Specification of `r2_ensure_excl_array` (`Runtime.Spec.Containers.r2_ensure_excl_array`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

/-- `r2_ensure_excl_array(rt, a, expand) -> r`: COW exclusivity for `Array` (`m_rc == 1` in-place
fast path, `m_rc == 1` expand + shallow `lcnf_free_obj`, shared/persistent copy + `r2_inc_obj`). -/
@[expose] public def r2EnsureExclArraySpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, a, expand, ()) m Q X =>
  ∃ (st : RtC0State) (arrObj : LcnfObj) (childObjs : List LcnfObj) (R : Mem 64 → Prop),
    arrObj.addr = a ∧ ArrCanon arrObj ∧ (∀ y ∈ childObjs, y.Wf) ∧
    (rtC0Inv rt st ⋆ lcnfObjMem arrObj ⋆ lcnfHeap childObjs ⋆ R) m ∧
    (arrObj.rc ≠ 1#32 →
      (∀ f ∈ arrObj.fields, (f &&& 1#64) = 0#64 → ∃ y ∈ childObjs, y.addr = f) ∧
      (∀ y ∈ childObjs, 0 < y.rc.toInt →
        y.rc.toInt + (arrObj.fields.count y.addr : Int) < 2147483648)) ∧
    if expand ≠ 0#64 ∧ arrObj.cap ≤ arrObj.fields.length ∧ arrMaxCap ≤ arrObj.cap then
      X "lcnf_panic" [i64, i64] (rt, panicCapCode, ()) m
    else
      let newCap := arrEnsureCap arrObj.fields.length arrObj.cap expand
      let needAlloc := arrObj.rc ≠ 1#32 ∨ (expand ≠ 0#64 ∧ arrObj.fields.length ≥ arrObj.cap)
      let reqBytes := arrAllocBytes newCap
      (needAlloc → st.hasFree reqBytes ∨ reqBytes ≤ st.rem) ∧
      ∀ r st' childObjs' m',
        r ≠ 0#64 → r.toNat % 8 = 0 →
        st'.PreservesMeta st → st'.rem ≤ st.rem →
        (arrObj.rc = 1#32 → (expand = 0#64 ∨ arrObj.fields.length < arrObj.cap) → st' = st) →
        let rObj := mkArrObj r 1#32 newCap arrObj.fields
        let oldKeep :=
          if arrObj.rc = 1#32 then emp
          else lcnfObjMem (arrObj.withRc (decNonExclRc arrObj.rc))
        EnsureExclArrayOutcome arrObj expand r childObjs childObjs' rObj oldKeep →
        (rtC0Inv rt st' ⋆ lcnfObjMem rObj ⋆ oldKeep ⋆ lcnfHeap childObjs' ⋆ R) m' →
        Q (r, ()) m'

end LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
