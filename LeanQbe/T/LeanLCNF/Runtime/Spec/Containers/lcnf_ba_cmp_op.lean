/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.Base

/-!
# Specification of `lcnf_ba_cmp_op` (`Runtime.Spec.Containers.lcnf_ba_cmp_op`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

/-- `lcnf_ba_cmp_op(rt, op, a, b) -> res`: byte-array equality / `<` / `Ordering` compare. -/
@[expose] public def lcnfBaCmpOpSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (_rt, op, a, b, ()) m Q _ =>
  ∃ (aObj bObj : LcnfObj) (RA RB : Mem 64 → Prop),
    aObj.addr = a ∧ bObj.addr = b ∧ BaCanon aObj ∧ BaCanon bObj ∧
    (lcnfObjMem aObj ⋆ RA) m ∧ (lcnfObjMem bObj ⋆ RB) m ∧
    Q (baCmpOpVal op a b aObj.scalarData bObj.scalarData, ()) m

public theorem lcnfBaCmpOpSpec_xfree : Spec.XFree lcnfBaCmpOpSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
