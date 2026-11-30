/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.Base

/-!
# Specification of `lcnf_ffi_mk_ok` (`Runtime.Spec.Ffi.lcnf_ffi_mk_ok`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

/-- `lcnf_ffi_mk_ok(rt, val) -> res`: allocates `FfiRes.ok(val)` (`16` B) when `16 ≤ st.rem`,
or returns `5#64 = FfiRes.oom` with memory unchanged (non-aborting OOM). -/
@[expose] public def ffiMkOkSpec : Spec [i64, i64] [i64] := fun (rt, val, ()) m Q _ =>
  ∃ (st : RtC0State) (R : Mem 64 → Prop),
    (rtC0Inv rt st ⋆ R) m ∧
    if 16 ≤ st.rem then
      ∀ p st' m',
        p ≠ 0#64 → p.toNat % 8 = 0 →
        st'.PreservesMeta st → st'.rem ≤ st.rem → st.rem - 16 ≤ st'.rem →
        FfiResOkCanon (mkFfiResOkObj p val) val →
        (rtC0Inv rt st' ⋆ lcnfObjMem (mkFfiResOkObj p val) ⋆ R) m' →
        Q (p, ()) m'
    else
      Q (ffiResOomWord, ()) m

public theorem ffiMkOkSpec_xfree : Spec.XFree ffiMkOkSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
