/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.Base

/-!
# Specification of `lcnf_ffi_nat_s_to_ba` (`Runtime.Spec.Ffi.lcnf_ffi_nat_s_to_ba`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

/-- `lcnf_ffi_nat_s_to_ba(rt, a) -> res`: `O(N)` conversion from borrowed sentineled `Nat` to
`FfiRes ByteArray`:
- invalid sentinel -> `3#64 = FfiRes.invalidInput` (0 alloc)
- tagged (`L ≤ 7`) with missing scratch -> `5#64 = FfiRes.oom` (0 alloc)
- valid & sufficient headroom -> `FfiRes.ok(ba)` with `ba.scalarData = bs`
- valid & OOM -> `5#64 = FfiRes.oom` (0 alloc) -/
@[expose] public def ffiNatSToBaSpec : Spec [i64, i64] [i64] := fun (rt, a, ()) m Q _ =>
  ∃ (st : RtC0State) (scr : BitVec 64) (scrLimbs : List (BitVec 64))
      (val : Nat) (objs : List LcnfObj) (R : Mem 64 → Prop),
    scrLimbs.length < 2 ^ 64 ∧
    RtNatRep a val objs ∧
    (rtC0Inv rt st ⋆
      cell64 (rt + 33672#64) scr ⋆
      cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
      array64 scr scrLimbs ⋆
      lcnfHeap objs ⋆ R) m ∧
    match bytesOfNatS val with
    | none => Q (ffiResInvalidInputWord, ()) m
    | some bs =>
      if bs.length ≤ 7 ∧ (scr = 0#64 ∨ scrLimbs.length = 0) then
        Q (ffiResOomWord, ()) m
      else
        let scrLimbs' :=
          if bs.length ≤ 7 then scrLimbs.set 0 (BitVec.ofNat 64 (natOfBytesS bs))
          else scrLimbs
        if bs.length ≤ ffiBaMaxCap ∧ baAllocBytes bs.length + 16 ≤ st.rem then
          ∀ p ba st' m',
            p ≠ 0#64 → p.toNat % 8 = 0 → ba ≠ 0#64 → ba.toNat % 8 = 0 →
            st'.PreservesMeta st → st'.rem ≤ st.rem →
            st.rem - (baAllocBytes bs.length + 16) ≤ st'.rem →
            let baObj := mkBaObj ba 1#32 bs.length bs
            let okObj := mkFfiResOkObj p ba
            BaCanon baObj → FfiResOkCanon okObj ba →
            (rtC0Inv rt st' ⋆
              cell64 (rt + 33672#64) scr ⋆
              cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
              array64 scr scrLimbs' ⋆
              lcnfObjMem okObj ⋆ lcnfObjMem baObj ⋆ lcnfHeap objs ⋆ R) m' →
            Q (p, ()) m'
        else
          ∀ m',
            (rtC0Inv rt st ⋆
              cell64 (rt + 33672#64) scr ⋆
              cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
              array64 scr scrLimbs' ⋆
              lcnfHeap objs ⋆ R) m' →
            Q (ffiResOomWord, ()) m'

public theorem ffiNatSToBaSpec_xfree : Spec.XFree ffiNatSToBaSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
