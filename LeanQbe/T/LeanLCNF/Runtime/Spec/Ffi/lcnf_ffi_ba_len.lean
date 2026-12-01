/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.Base

/-!
# Specification of `lcnf_ffi_ba_len` (`Runtime.Spec.Ffi.lcnf_ffi_ba_len`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

/-- `lcnf_ffi_ba_len(ba) -> len`: reads exact byte length of a canonical `ByteArray`. -/
@[expose] public def ffiBaLenSpec : Spec [i64] [i64] := fun (ba, ()) m Q _ =>
  ∃ (baObj : LcnfObj) (R : Mem 64 → Prop),
    baObj.addr = ba ∧ BaCanon baObj ∧ (lcnfObjMem baObj ⋆ R) m ∧
    Q (BitVec.ofNat 64 baObj.scalarData.length, ()) m

public theorem ffiBaLenSpec_xfree : Spec.XFree ffiBaLenSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
