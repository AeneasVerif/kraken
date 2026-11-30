/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.FfiPilot.Base

/-!
# Specification of `lcnf_c0_xor_nat` (`Runtime.Spec.FfiPilot.lcnf_c0_xor_nat`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.FfiPilot

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
open LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Plain

/-- Specification for `lcnf_c0_xor_nat(rt, a, key)`. -/
@[expose] public def pilotXorNatSpec : Spec [i64, i64, i8] [i64] := fun (rt, a, key, ()) m Q _ =>
  ∃ (st : RtC0State) (scr : BitVec 64) (scrLimbs : List (BitVec 64))
    (val : Nat) (objs : List LcnfObj) (R : Mem 64 → Prop),
    scrLimbs.length < 2 ^ 64 ∧
    RtNatRep a val objs ∧
    (rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
      cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
      array64 scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m ∧
    match bytesOfNatS val with
    | none => Q (ffiResInvalidInputWord, ()) m
    | some bs =>
      if (a &&& 1#64) ≠ 0#64 ∧ 0 < bs.length ∧ (scr = 0#64 ∨ scrLimbs.length = 0) then
        Q (ffiResOomWord, ()) m
      else
        ((a &&& 1#64) ≠ 0#64 → scr.toNat + 8 < 2 ^ 64) ∧
        ((a &&& 1#64) = 0#64 → a.toNat + 16 + bs.length < 2 ^ 64) ∧
        let outNat := natOfBytesS (bs.map (· ^^^ UInt8.ofNat key.toNat))
        if pilotXorNatOk st bs.length then
          if bs.length ≤ 7 then
            ∀ p st' scrLimbs' m',
              p ≠ 0#64 → p.toNat % 8 = 0 →
              scrLimbs'.length = scrLimbs.length →
              st'.PreservesMetaExceptEnd st → st'.hdr.s_end = st.hdr.s_end →
              st'.rem ≤ st.rem → st.rem - 16 ≤ st'.rem →
              FfiResOkCanon (mkFfiResOkObj p (boxNat outNat)) (boxNat outNat) →
              (rtC0Inv rt st' ⋆ lcnfObjMem (mkFfiResOkObj p (boxNat outNat)) ⋆
                cell64 (rt + 33672#64) scr ⋆
                cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs'.length) ⋆
                array64 scr scrLimbs' ⋆ lcnfHeap objs ⋆ R) m' →
              Q (p, ()) m'
          else
            ∀ p natP st' newObj scrLimbs' m',
              p ≠ 0#64 → p.toNat % 8 = 0 →
              natP ≠ 0#64 → natP.toNat % 8 = 0 → (natP &&& 1#64) = 0#64 →
              scrLimbs'.length = scrLimbs.length →
              st'.PreservesMetaExceptEnd st → st'.hdr.s_end = st.hdr.s_end →
              st'.rem ≤ st.rem → st.rem - (natSAllocBytes bs.length + 16) ≤ st'.rem →
              RtMpzNatCanon newObj outNat → newObj.addr = natP → MpzCanon newObj →
              FfiResOkCanon (mkFfiResOkObj p natP) natP →
              (rtC0Inv rt st' ⋆ lcnfObjMem (mkFfiResOkObj p natP) ⋆
                lcnfObjMem newObj ⋆ cell64 (rt + 33672#64) scr ⋆
                cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs'.length) ⋆
                array64 scr scrLimbs' ⋆ lcnfHeap objs ⋆ R) m' →
              Q (p, ()) m'
        else
          ∀ st' scrLimbs' m',
            scrLimbs'.length = scrLimbs.length →
            st'.PreservesMetaExceptEnd st → st'.hdr.s_end = st.hdr.s_end →
            st'.rem = st.rem →
            (rtC0Inv rt st' ⋆ cell64 (rt + 33672#64) scr ⋆
              cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs'.length) ⋆
              array64 scr scrLimbs' ⋆ lcnfHeap objs ⋆ R) m' →
            Q (ffiResOomWord, ()) m'

public theorem pilotXorNatSpec_xfree : Spec.XFree pilotXorNatSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.FfiPilot
