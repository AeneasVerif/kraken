/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.Base

/-!
# Specification of `lcnf_ffi_nat_of_bytes` (`Runtime.Spec.Ffi.lcnf_ffi_nat_of_bytes`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

/-- `lcnf_ffi_nat_of_bytes(rt, srcPtr, len) -> w`:
Constructs canonical sentineled `Nat` representing `natOfBytesS srcData`:
- `len ≤ 7`: zero heap allocation, returns tagged `boxNat (natOfBytesS srcData)`.
- `8 ≤ len ≤ ffiNatMaxBytes` and `natSAllocBytes len ≤ st.rem`: allocates canonical `MPZ`
  (`RtMpzNatCanon` & `MpzCanon` automatically via sentinel `0x01` byte!).
- Otherwise: returns `0#64` with memory unchanged (non-aborting OOM). -/
@[expose] public def ffiNatOfBytesSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, srcPtr, len, ()) m Q _ =>
  ∃ (st : RtC0State) (srcData : List UInt8) (R : Mem 64 → Prop),
    srcData.length = len.toNat ∧
    (rtC0Inv rt st ⋆ bytes srcPtr srcData ⋆ R) m ∧
    if len.toNat ≤ 7 then
      Q (boxNat (natOfBytesS srcData), ()) m
    else if len.toNat ≤ ffiNatMaxBytes ∧ natSAllocBytes len.toNat ≤ st.rem then
      ∀ p st' newObj m',
        p ≠ 0#64 → p.toNat % 8 = 0 → (p &&& 1#64) = 0#64 →
        st'.PreservesMeta st → st'.rem ≤ st.rem →
        st.rem - natSAllocBytes len.toNat ≤ st'.rem →
        newObj.addr = p →
        RtMpzNatCanon newObj (natOfBytesS srcData) →
        MpzCanon newObj →
        (rtC0Inv rt st' ⋆ lcnfObjMem newObj ⋆ bytes srcPtr srcData ⋆ R) m' →
        Q (p, ()) m'
    else
      Q (0#64, ()) m

public theorem ffiNatOfBytesSpec_xfree : Spec.XFree ffiNatOfBytesSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
