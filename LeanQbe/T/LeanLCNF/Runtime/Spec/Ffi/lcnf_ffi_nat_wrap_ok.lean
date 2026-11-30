/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.Base

/-!
# Specification of `lcnf_ffi_nat_wrap_ok` (`Runtime.Spec.Ffi.lcnf_ffi_nat_wrap_ok`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

/-- `lcnf_ffi_nat_wrap_ok(rt, srcPtr, len) -> res`:
Wraps `lcnf_ffi_nat_of_bytes` into `FfiRes Nat` with combined headroom pre-check:
returns `FfiRes.ok(val)` on success, or `5#64 = FfiRes.oom` with `0` allocations on OOM. -/
@[expose] public def ffiNatWrapOkSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, srcPtr, len, ()) m Q _ =>
  ∃ (st : RtC0State) (srcData : List UInt8) (R : Mem 64 → Prop),
    srcData.length = len.toNat ∧
    (rtC0Inv rt st ⋆ bytes srcPtr srcData ⋆ R) m ∧
    if len.toNat ≤ 7 then
      if 16 ≤ st.rem then
        let v := boxNat (natOfBytesS srcData)
        ∀ p st' m',
          p ≠ 0#64 → p.toNat % 8 = 0 →
          st'.PreservesMeta st → st'.rem ≤ st.rem → st.rem - 16 ≤ st'.rem →
          FfiResOkCanon (mkFfiResOkObj p v) v →
          (rtC0Inv rt st' ⋆ lcnfObjMem (mkFfiResOkObj p v) ⋆ bytes srcPtr srcData ⋆ R) m' →
          Q (p, ()) m'
      else
        Q (ffiResOomWord, ()) m
    else if len.toNat ≤ ffiNatMaxBytes ∧ natSAllocBytes len.toNat + 16 ≤ st.rem then
      ∀ p natP st' newObj m',
        p ≠ 0#64 → p.toNat % 8 = 0 →
        natP ≠ 0#64 → natP.toNat % 8 = 0 → (natP &&& 1#64) = 0#64 →
        st'.PreservesMeta st → st'.rem ≤ st.rem →
        st.rem - (natSAllocBytes len.toNat + 16) ≤ st'.rem →
        newObj.addr = natP →
        RtMpzNatCanon newObj (natOfBytesS srcData) →
        MpzCanon newObj →
        FfiResOkCanon (mkFfiResOkObj p natP) natP →
        (rtC0Inv rt st' ⋆ lcnfObjMem (mkFfiResOkObj p natP) ⋆ lcnfObjMem newObj ⋆
          bytes srcPtr srcData ⋆ R) m' →
        Q (p, ()) m'
    else
      Q (ffiResOomWord, ()) m

public theorem ffiNatWrapOkSpec_xfree : Spec.XFree ffiNatWrapOkSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
