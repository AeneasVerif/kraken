/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.Base

/-!
# Specification of `lcnf_ba_empty` (`Runtime.Spec.Containers.lcnf_ba_empty`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

/-- `lcnf_ba_empty(rt) -> p`: returns cached persistent empty `ByteArray` (`s.ba_empty`),
lazily allocating and marking persistent on first call. -/
@[expose] public def lcnfBaEmptySpec : Spec [i64] [i64] := fun (rt, ()) m Q _ =>
  ∃ (st : RtC0State) (R : Mem 64 → Prop),
    (rtC0Inv rt st ⋆ R) m ∧
    if st.hdr.s_ba_empty ≠ 0#64 then
      Q (st.hdr.s_ba_empty, ()) m
    else
      1 ≤ st.workCap ∧ (st.hasFree 24 ∨ 24 ≤ st.rem) ∧
      ∀ p st' m',
        p ≠ 0#64 → p.toNat % 8 = 0 →
        st'.PreservesMetaExceptBaEmpty st → st'.rem ≤ st.rem →
        st'.hdr.s_ba_empty = p →
        let emptyObj := mkBaObj p 0#32 0 []
        (rtC0Inv rt st' ⋆ lcnfObjMem emptyObj ⋆ R) m' →
        Q (p, ()) m'

public theorem lcnfBaEmptySpec_xfree : Spec.XFree lcnfBaEmptySpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
