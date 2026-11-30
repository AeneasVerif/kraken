/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.FfiPilot.Base

/-!
# Specification of `lcnf_c0_xor_ba` (`Runtime.Spec.FfiPilot.lcnf_c0_xor_ba`)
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

/-- Specification for `lcnf_c0_xor_ba(rt, ba, key)`. -/
@[expose] public def pilotXorBASpec : Spec [i64, i64, i8] [i64] := fun (rt, ba, key, ()) m Q _ =>
  ∃ (st : RtC0State) (baObj : LcnfObj) (R : Mem 64 → Prop),
    baObj.addr = ba ∧ BaCanon baObj ∧
    baObj.addr.toNat + 24 + baObj.scalarData.length < 2 ^ 64 ∧
    (rtC0Inv rt st ⋆ lcnfObjMem baObj ⋆ R) m ∧
    let len := baObj.scalarData.length
    let outData := baObj.scalarData.map (· ^^^ UInt8.ofNat key.toNat)
    if pilotXorBaOk st len then
      ∀ p baNew st' m',
        p ≠ 0#64 → p.toNat % 8 = 0 →
        baNew ≠ 0#64 → baNew.toNat % 8 = 0 →
        st'.PreservesMetaExceptEnd st → st'.hdr.s_end = st.hdr.s_end →
        st'.rem ≤ st.rem → st.rem - (baAllocBytes len + 16) ≤ st'.rem →
        let newBaObj := mkBaObj baNew 1#32 len outData
        let okObj := mkFfiResOkObj p baNew
        BaCanon newBaObj → FfiResOkCanon okObj baNew →
        (rtC0Inv rt st' ⋆ lcnfObjMem okObj ⋆ lcnfObjMem newBaObj ⋆ lcnfObjMem baObj ⋆ R) m' →
        Q (p, ()) m'
    else
      ∀ st' m',
        st'.PreservesMetaExceptEnd st → st'.hdr.s_end = st.hdr.s_end →
        st'.rem = st.rem →
        (rtC0Inv rt st' ⋆ lcnfObjMem baObj ⋆ R) m' →
        Q (ffiResOomWord, ()) m'

public theorem pilotXorBASpec_xfree : Spec.XFree pilotXorBASpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.FfiPilot
