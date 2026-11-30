/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.Base

/-!
# Specification of `lcnf_array_mk_empty` (`Runtime.Spec.Containers.lcnf_array_mk_empty`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

/-- `lcnf_array_mk_empty(rt, cap) -> p`: allocates empty `Array` with capacity `cap`. -/
@[expose] public def lcnfArrayMkEmptySpec : Spec [i64, i64] [i64] := fun (rt, cap, ()) m Q X =>
  let c := if (cap &&& 1#64) ≠ 0#64 then (cap >>> 1).toNat else 0
  if c ≤ arrMaxCap then
    ∃ (st : RtC0State) (R : Mem 64 → Prop),
      (st.hasFree (arrAllocBytes c) ∨ arrAllocBytes c ≤ st.rem) ∧
      (rtC0Inv rt st ⋆ R) m ∧
      ∀ p st' m',
        p ≠ 0#64 → p.toNat % 8 = 0 →
        st'.PreservesMeta st → st'.rem ≤ st.rem →
        let arrObj := mkArrObj p 1#32 c []
        ArrCanon arrObj →
        (rtC0Inv rt st' ⋆ lcnfObjMem arrObj ⋆ R) m' →
        Q (p, ()) m'
  else
    X "lcnf_panic" [i64, i64] (rt, panicCapCode, ()) m

end LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
