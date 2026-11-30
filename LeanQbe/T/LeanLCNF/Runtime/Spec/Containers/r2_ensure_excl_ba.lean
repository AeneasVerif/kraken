/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.Base

/-!
# Specification of `r2_ensure_excl_ba` (`Runtime.Spec.Containers.r2_ensure_excl_ba`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

/-- `r2_ensure_excl_ba(rt, ba, expand) -> r`: COW exclusivity for `ByteArray` (`m_rc == 1` in-place
fast path vs fresh copy + free/dec old), with clean `lcnf_panic(rt, 2)` on max-cap overflow. -/
@[expose] public def r2EnsureExclBaSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, ba, expand, ()) m Q X =>
  ∃ (st : RtC0State) (baObj : LcnfObj) (R : Mem 64 → Prop),
    baObj.addr = ba ∧ BaCanon baObj ∧
    (rtC0Inv rt st ⋆ lcnfObjMem baObj ⋆ R) m ∧
    if expand ≠ 0#64 ∧ baObj.cap ≤ baObj.arrSize ∧ baMaxCap ≤ baObj.cap then
      X "lcnf_panic" [i64, i64] (rt, panicCapCode, ()) m
    else
      let newCap := baEnsureCap baObj.arrSize baObj.cap expand
      let needAlloc := baObj.rc ≠ 1#32 ∨ (expand ≠ 0#64 ∧ baObj.arrSize ≥ baObj.cap)
      let reqBytes := baAllocBytes newCap
      (needAlloc → st.hasFree reqBytes ∨ reqBytes ≤ st.rem) ∧
      ∀ r st' m',
        r ≠ 0#64 → r.toNat % 8 = 0 →
        st'.PreservesMeta st → st'.rem ≤ st.rem →
        (baObj.rc = 1#32 → (expand = 0#64 ∨ baObj.arrSize < baObj.cap) → r = ba ∧ st' = st) →
        (expand ≠ 0#64 → baObj.arrSize < newCap) →
        newCap ≤ baMaxCap →
        let rObj := mkBaObj r 1#32 newCap baObj.scalarData
        let oldKeep :=
          if baObj.rc = 1#32 then emp
          else lcnfObjMem (baObj.withRc (decNonExclRc baObj.rc))
        (rtC0Inv rt st' ⋆ lcnfObjMem rObj ⋆ oldKeep ⋆ R) m' →
        Q (r, ()) m'

end LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
