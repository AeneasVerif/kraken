/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.Base

/-!
# Specification of `lcnf_array_get` (`Runtime.Spec.Containers.lcnf_array_get`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

/-- `lcnf_array_get(rt, dv, arr, idx, flags) -> v`: reads element (or `dv` on boxed OOB), with
optional `r2_inc_obj` (`borrowed` = bit 0) and clean `lcnf_panic(rt, 7)` on unboxed OOB. -/
@[expose] public def lcnfArrayGetSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, dv, arr, idx, flags, ()) m Q X =>
    let borrowed := (flags &&& 1#64) ≠ 0#64
    let unboxed := (flags &&& 2#64) ≠ 0#64
    ∃ (arrObj : LcnfObj) (objs : List LcnfObj) (R : Mem 64 → Prop),
      arrObj ∈ objs ∧ arrObj.addr = arr ∧ ArrCanon arrObj ∧ (∀ o ∈ objs, o.Wf) ∧
      (lcnfHeap objs ⋆ R) m ∧
      if unboxed ∧ arrObj.fields.length ≤ idx.toNat then
        X "lcnf_panic" [i64, i64] (rt, panicOobCode, ()) m
      else
        let ret :=
          if unboxed then
            if h : idx.toNat < arrObj.fields.length then arrObj.fields[idx.toNat] else dv
          else if (idx &&& 1#64) ≠ 0#64 then
            if h : (idx >>> 1).toNat < arrObj.fields.length then
              arrObj.fields[(idx >>> 1).toNat]
            else dv
          else dv
        ((¬borrowed ∧ ret ≠ 0#64 ∧ (ret &&& 1#64) = 0#64) → ∃ o ∈ objs, o.addr = ret) ∧
        ∀ m',
          let objs' :=
            if borrowed ∨ ret = 0#64 ∨ (ret &&& 1#64) ≠ 0#64 then objs
            else objs.map fun o => if o.addr = ret then o.withRc (incRcVal o.rc) else o
          (borrowed → m' = m) →
          (lcnfHeap objs' ⋆ R) m' →
          Q (ret, ()) m'

end LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
