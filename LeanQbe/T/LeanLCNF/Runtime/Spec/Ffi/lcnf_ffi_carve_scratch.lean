/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.Base

/-!
# Specification of `lcnf_ffi_carve_scratch` (`Runtime.Spec.Ffi.lcnf_ffi_carve_scratch`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

/-- `lcnf_ffi_carve_scratch(rt, reqBytes) -> wptr`:
Top-down carve from `s_end`. Returns `0#64` with state unchanged on OOM/invalid request
(`XPost := False`, never panics); on success returns 8B-aligned `wptr ≠ 0#64` and splits
`rtC0Inv` into reduced-`s_end` `rtC0Inv rt stCarved ⋆ region wptr wcap ⋆ region wend tailPad`. -/
@[expose] public def ffiCarveScratchSpec : Spec [i64, i64] [i64] := fun (rt, reqBytes, ()) m Q _ =>
  ∃ (st : RtC0State) (R : Mem 64 → Prop),
    (rtC0Inv rt st ⋆ R) m ∧
    if hok : ffiCarveOk st reqBytes then
      let wend := ffiCarveWend st.hdr.s_end
      let wcap := ffiCarveWcap reqBytes
      let wptr := ffiCarveWptr st reqBytes
      let hle : st.hdr.s_cur.toNat ≤ wptr.toNat := (ffiCarveWptr_props hok).2.2.2.2.1
      let stCarved := st.withEnd wptr hle
      let tailPad := st.hdr.s_end.toNat - wend.toNat
      ∀ m',
        wptr ≠ 0#64 → wptr.toNat % 8 = 0 →
        reqBytes.toNat ≤ wcap →
        stCarved.PreservesMetaExceptEnd st →
        stCarved.hdr.s_end = wptr →
        (rtC0Inv rt stCarved ⋆ region wptr wcap ⋆ region wend tailPad ⋆ R) m' →
        Q (wptr, ()) m'
    else
      Q (0#64, ()) m

public theorem ffiCarveScratchSpec_xfree : Spec.XFree ffiCarveScratchSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
