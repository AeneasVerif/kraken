/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.Base

/-!
# Specification of `lcnf_ffi_ba_to_nat_s` (`Runtime.Spec.Ffi.lcnf_ffi_ba_to_nat_s`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

/-- `lcnf_ffi_ba_to_nat_s(rt, ba) -> res`: `O(N)` conversion from borrowed `ByteArray` to
`FfiRes Nat` encoding `natOfBytesS baObj.scalarData`. -/
@[expose] public def ffiBaToNatSSpec : Spec [i64, i64] [i64] := fun (rt, ba, ()) m Q _ =>
  ∃ (st : RtC0State) (baObj : LcnfObj) (R : Mem 64 → Prop),
    baObj.addr = ba ∧ BaCanon baObj ∧
    (rtC0Inv rt st ⋆ lcnfObjMem baObj ⋆ R) m ∧
    let bs := baObj.scalarData
    if bs.length ≤ 7 then
      if 16 ≤ st.rem then
        let v := boxNat (natOfBytesS bs)
        ∀ p st' m',
          p ≠ 0#64 → p.toNat % 8 = 0 →
          st'.PreservesMeta st → st'.rem ≤ st.rem → st.rem - 16 ≤ st'.rem →
          FfiResOkCanon (mkFfiResOkObj p v) v →
          (rtC0Inv rt st' ⋆ lcnfObjMem (mkFfiResOkObj p v) ⋆ lcnfObjMem baObj ⋆ R) m' →
          Q (p, ()) m'
      else
        Q (ffiResOomWord, ()) m
    else if natSAllocBytes bs.length + 16 ≤ st.rem then
      ∀ p natP st' newObj m',
        p ≠ 0#64 → p.toNat % 8 = 0 →
        natP ≠ 0#64 → natP.toNat % 8 = 0 → (natP &&& 1#64) = 0#64 →
        st'.PreservesMeta st → st'.rem ≤ st.rem →
        st.rem - (natSAllocBytes bs.length + 16) ≤ st'.rem →
        newObj.addr = natP →
        RtMpzNatCanon newObj (natOfBytesS bs) →
        MpzCanon newObj →
        FfiResOkCanon (mkFfiResOkObj p natP) natP →
        (rtC0Inv rt st' ⋆ lcnfObjMem (mkFfiResOkObj p natP) ⋆ lcnfObjMem newObj ⋆
          lcnfObjMem baObj ⋆ R) m' →
        Q (p, ()) m'
    else
      Q (ffiResOomWord, ()) m

public theorem ffiBaToNatSSpec_xfree : Spec.XFree ffiBaToNatSSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
