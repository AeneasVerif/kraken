/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.Base

/-!
# Specification of `r2_inc_obj` (`Runtime.Spec.Containers.r2_inc_obj`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

/-- `r2_inc_obj(o) -> ()`: increments non-zero, unsaturated `m_rc`; no-op on 0 or scalar. -/
@[expose] public def r2IncObjSpec : Spec [i64] [] := fun (o, ()) m Q _ =>
  if o = 0#64 ∨ (o &&& 1#64) ≠ 0#64 then
    Q () m
  else
    ∃ (obj : LcnfObj) (R : Mem 64 → Prop),
      obj.addr = o ∧ obj.Wf ∧ (lcnfObjMem obj ⋆ R) m ∧
      ∀ m', (lcnfObjMem (obj.withRc (incRcVal obj.rc)) ⋆ R) m' → Q () m'

public theorem r2IncObjSpec_xfree : Spec.XFree r2IncObjSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
