/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.Base

/-!
# Specification of `lcnf_ba_push` (`Runtime.Spec.Containers.lcnf_ba_push`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

/-- `lcnf_ba_push(rt, ba, b) -> r`: COW append byte (grows cap cleanly, panics on overflow). -/
@[expose] public def lcnfBaPushSpec : Spec [i64, i64, i64] [i64] := fun (rt, ba, b, ()) m Q X =>
  ∃ (st : RtC0State) (baObj : LcnfObj) (R : Mem 64 → Prop),
    baObj.addr = ba ∧ BaCanon baObj ∧
    (rtC0Inv rt st ⋆ lcnfObjMem baObj ⋆ R) m ∧
    if baObj.cap ≤ baObj.arrSize ∧ baMaxCap ≤ baObj.cap then
      X "lcnf_panic" [i64, i64] (rt, panicCapCode, ()) m
    else
      let newCap := baEnsureCap baObj.arrSize baObj.cap 1#64
      let needAlloc := baObj.rc ≠ 1#32 ∨ baObj.arrSize ≥ baObj.cap
      let reqBytes := baAllocBytes newCap
      (needAlloc → st.hasFree reqBytes ∨ reqBytes ≤ st.rem) ∧
      ∀ r st' m',
        r ≠ 0#64 → r.toNat % 8 = 0 →
        st'.PreservesMeta st → st'.rem ≤ st.rem →
        (baObj.rc = 1#32 → baObj.arrSize < baObj.cap → r = ba ∧ st' = st) →
        let rObj := mkBaObj r 1#32 newCap (baObj.scalarData ++ [UInt8.ofNat b.toNat])
        let oldKeep :=
          if baObj.rc = 1#32 then emp
          else lcnfObjMem (baObj.withRc (decNonExclRc baObj.rc))
        BaCanon rObj →
        (rtC0Inv rt st' ⋆ lcnfObjMem rObj ⋆ oldKeep ⋆ R) m' →
        Q (r, ()) m'

end LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
