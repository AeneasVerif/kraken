/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.Base

/-!
# Specification of `lcnf_ba_get` (`Runtime.Spec.Containers.lcnf_ba_get`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

/-- `lcnf_ba_get(rt, ba, idx, unboxed) -> b`: bounds-checked byte load (`0` if OOB). -/
@[expose] public def lcnfBaGetSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (_rt, ba, idx, unboxed, ()) m Q _ =>
  ∃ (baObj : LcnfObj) (R : Mem 64 → Prop),
    baObj.addr = ba ∧ BaCanon baObj ∧
    (lcnfObjMem baObj ⋆ R) m ∧
    Q (baGetVal baObj.scalarData idx unboxed, ()) m

public theorem lcnfBaGetSpec_xfree : Spec.XFree lcnfBaGetSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
