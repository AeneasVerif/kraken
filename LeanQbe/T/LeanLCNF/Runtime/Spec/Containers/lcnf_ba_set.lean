/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.Base

/-!
# Specification of `lcnf_ba_set` (`Runtime.Spec.Containers.lcnf_ba_set`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

/-- `lcnf_ba_set(rt, ba, idx, b, unboxed) -> r`: COW byte update (in-place when `rc = 1`). -/
@[expose] public def lcnfBaSetSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, ba, idx, b, unboxed, ()) m Q _ =>
    ∃ (st : RtC0State) (baObj : LcnfObj) (R : Mem 64 → Prop),
      baObj.addr = ba ∧ BaCanon baObj ∧
      (rtC0Inv rt st ⋆ lcnfObjMem baObj ⋆ R) m ∧
      let iNat :=
        if unboxed ≠ 0#64 then idx.toNat
        else if (idx &&& 1#64) ≠ 0#64 then (idx >>> 1).toNat
        else baObj.arrSize
      if iNat ≥ baObj.arrSize then
        Q (ba, ()) m
      else
        (baObj.rc ≠ 1#32 →
          st.hasFree (baAllocBytes baObj.cap) ∨ baAllocBytes baObj.cap ≤ st.rem) ∧
        ∀ r st' m',
          r ≠ 0#64 → r.toNat % 8 = 0 →
          st'.PreservesMeta st → st'.rem ≤ st.rem →
          (baObj.rc = 1#32 → r = ba ∧ st' = st) →
          let rObj := mkBaObj r 1#32 baObj.cap (baObj.scalarData.set iNat (UInt8.ofNat b.toNat))
          let oldKeep :=
            if baObj.rc = 1#32 then emp
            else lcnfObjMem (baObj.withRc (decNonExclRc baObj.rc))
          BaCanon rObj →
          (rtC0Inv rt st' ⋆ lcnfObjMem rObj ⋆ oldKeep ⋆ R) m' →
          Q (r, ()) m'

public theorem lcnfBaSetSpec_xfree : Spec.XFree lcnfBaSetSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
