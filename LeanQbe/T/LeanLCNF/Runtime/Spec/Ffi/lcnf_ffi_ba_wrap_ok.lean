/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.Base

/-!
# Specification of `lcnf_ffi_ba_wrap_ok` (`Runtime.Spec.Ffi.lcnf_ffi_ba_wrap_ok`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

/-- `lcnf_ffi_ba_wrap_ok(rt, srcPtr, len) -> res`: allocates `FfiRes.ok(ba)` copying `len` bytes
from `srcPtr`, or returns `5#64 = FfiRes.oom` with `0` allocations on OOM (non-aborting). -/
@[expose] public def ffiBaWrapOkSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, srcPtr, len, ()) m Q _ =>
  ∃ (st : RtC0State) (srcData : List UInt8) (R : Mem 64 → Prop),
    srcData.length = len.toNat ∧
    (rtC0Inv rt st ⋆ bytes srcPtr srcData ⋆ R) m ∧
    if len.toNat ≤ ffiBaMaxCap ∧ baAllocBytes len.toNat + 16 ≤ st.rem then
      ∀ p ba st' m',
        p ≠ 0#64 → p.toNat % 8 = 0 → ba ≠ 0#64 → ba.toNat % 8 = 0 →
        st'.PreservesMeta st → st'.rem ≤ st.rem →
        st.rem - (baAllocBytes len.toNat + 16) ≤ st'.rem →
        let baObj := mkBaObj ba 1#32 len.toNat srcData
        let okObj := mkFfiResOkObj p ba
        BaCanon baObj → FfiResOkCanon okObj ba →
        (rtC0Inv rt st' ⋆ lcnfObjMem okObj ⋆ lcnfObjMem baObj ⋆ bytes srcPtr srcData ⋆ R) m' →
        Q (p, ()) m'
    else
      Q (ffiResOomWord, ()) m

public theorem ffiBaWrapOkSpec_xfree : Spec.XFree ffiBaWrapOkSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
