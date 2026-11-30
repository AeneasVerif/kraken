/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.Base

/-!
# Specification of `lcnf_ffi_ba_of_bytes` (`Runtime.Spec.Ffi.lcnf_ffi_ba_of_bytes`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

/-- `lcnf_ffi_ba_of_bytes(rt, srcPtr, len) -> p`: allocates canonical `ByteArray` copying `len`
bytes from `srcPtr`, or returns `0#64` on OOM / `len > baMaxCap` (non-aborting). -/
@[expose] public def ffiBaOfBytesSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, srcPtr, len, ()) m Q _ =>
  ∃ (st : RtC0State) (srcData : List UInt8) (R : Mem 64 → Prop),
    srcData.length = len.toNat ∧
    (rtC0Inv rt st ⋆ bytes srcPtr srcData ⋆ R) m ∧
    if len.toNat ≤ ffiBaMaxCap ∧ baAllocBytes len.toNat ≤ st.rem then
      ∀ p st' m',
        p ≠ 0#64 → p.toNat % 8 = 0 →
        st'.PreservesMeta st → st'.rem ≤ st.rem →
        st.rem - baAllocBytes len.toNat ≤ st'.rem →
        let baObj := mkBaObj p 1#32 len.toNat srcData
        BaCanon baObj →
        (rtC0Inv rt st' ⋆ lcnfObjMem baObj ⋆ bytes srcPtr srcData ⋆ R) m' →
        Q (p, ()) m'
    else
      Q (0#64, ()) m

public theorem ffiBaOfBytesSpec_xfree : Spec.XFree ffiBaOfBytesSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
