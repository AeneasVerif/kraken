/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.Base

/-!
# Specification of `lcnf_ffi_nat_bytes_len` (`Runtime.Spec.Ffi.lcnf_ffi_nat_bytes_len`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

/-- `lcnf_ffi_nat_bytes_len(a) -> len`: validates sentineled `Nat` (tagged or boxed MPZ),
returning exact byte length `bs.length` if `bytesOfNatS val = some bs`, else `ffiInvalidLen`. -/
@[expose] public def ffiNatBytesLenSpec : Spec [i64] [i64] := fun (a, ()) m Q _ =>
  ∃ (val : Nat) (objs : List LcnfObj) (R : Mem 64 → Prop),
    RtNatRep a val objs ∧ (lcnfHeap objs ⋆ R) m ∧
    match bytesOfNatS val with
    | some bs => Q (BitVec.ofNat 64 bs.length, ()) m
    | none => Q (ffiInvalidLen, ()) m

public theorem ffiNatBytesLenSpec_xfree : Spec.XFree ffiNatBytesLenSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
