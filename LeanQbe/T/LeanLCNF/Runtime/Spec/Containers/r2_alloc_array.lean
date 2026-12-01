/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.Base

/-!
# Specification of `r2_alloc_array` (`Runtime.Spec.Containers.r2_alloc_array`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

/-- `r2_alloc_array(rt, size, cap) -> p`: allocates `Array` header + uninit `8 * cap` payload,
or exits cleanly via `lcnf_panic(rt, 2)` when `size > cap ∨ cap > arrMaxCap`. -/
@[expose] public def r2AllocArraySpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, size, cap, ()) m Q X =>
  if size.toNat ≤ cap.toNat ∧ cap.toNat ≤ arrMaxCap then
    ∃ (st : RtC0State) (R : Mem 64 → Prop),
      let bytes := arrAllocBytes cap.toNat
      (st.hasFree bytes ∨ bytes ≤ st.rem) ∧
      (rtC0Inv rt st ⋆ R) m ∧
      ∀ p st' m',
        p ≠ 0#64 → p.toNat % 8 = 0 →
        st'.PreservesMeta st → st'.rem ≤ st.rem → st.rem - bytes ≤ st'.rem →
        (rtC0Inv rt st' ⋆ cell64 p arrHeaderWord ⋆
          cell64 (p + 8#64) size ⋆ cell64 (p + 16#64) cap ⋆
          region (p + 24#64) (8 * cap.toNat) ⋆ R) m' →
        Q (p, ()) m'
  else
    X "lcnf_panic" [i64, i64] (rt, panicCapCode, ()) m

end LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
