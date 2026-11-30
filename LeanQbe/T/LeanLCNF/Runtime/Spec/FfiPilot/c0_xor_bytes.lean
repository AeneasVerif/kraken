/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.FfiPilot.Base

/-!
# Specification of `c0_xor_bytes` (`Runtime.Spec.FfiPilot.c0_xor_bytes`)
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

/-- Specification for `c0_xor_bytes(in_ptr, in_len, out_ptr, out_cap, key_u8, flags)`:
returns `(status << 56) | out_len`, with `status = 0` on success, `2` on nonzero `flags`, and
`1` on length/capacity/overflow bounds violation. -/
@[expose] public def c0XorBytesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (inPtr, inLen, outPtr, outCap, keyU8, flags, ()) m Q _ =>
    if flags ≠ 0#64 then
      Q (2#64 <<< 56#64, ()) m
    else if inLen.toNat > 0x00ffffffffffffff ∨ inLen.toNat > outCap.toNat ∨
        inPtr.toNat + inLen.toNat ≥ 2 ^ 64 ∨ outPtr.toNat + outCap.toNat ≥ 2 ^ 64 then
      Q (1#64 <<< 56#64, ()) m
    else
      ∃ (inData : List UInt8) (R : Mem 64 → Prop),
        inData.length = inLen.toNat ∧
        (bytes inPtr inData ⋆ region outPtr outCap.toNat ⋆ R) m ∧
        ∀ m',
          (bytes inPtr inData ⋆
            bytes outPtr (inData.map (· ^^^ UInt8.ofNat keyU8.toNat)) ⋆
            region (outPtr + inLen) (outCap.toNat - inLen.toNat) ⋆ R) m' →
          Q (inLen, ()) m'

public theorem c0XorBytesSpec_xfree : Spec.XFree c0XorBytesSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.FfiPilot
