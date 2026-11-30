/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.Base

/-!
# Specification of `lcnf_oob` (`Runtime.Spec.Containers.lcnf_oob`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

/-- `lcnf_oob(rt, dv) -> dv`: increments default value `dv` and returns it. -/
@[expose] public def lcnfOobSpec : Spec [i64, i64] [i64] := fun (_rt, dv, ()) m Q _ =>
  if dv = 0#64 ∨ (dv &&& 1#64) ≠ 0#64 then
    Q (dv, ()) m
  else
    ∃ (obj : LcnfObj) (R : Mem 64 → Prop),
      obj.addr = dv ∧ obj.Wf ∧ (lcnfObjMem obj ⋆ R) m ∧
      ∀ m', (lcnfObjMem (obj.withRc (incRcVal obj.rc)) ⋆ R) m' → Q (dv, ()) m'

public theorem lcnfOobSpec_xfree : Spec.XFree lcnfOobSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
