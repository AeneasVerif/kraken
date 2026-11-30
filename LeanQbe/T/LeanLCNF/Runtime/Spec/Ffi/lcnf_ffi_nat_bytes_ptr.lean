/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.Base

/-!
# Specification of `lcnf_ffi_nat_bytes_ptr` (`Runtime.Spec.Ffi.lcnf_ffi_nat_bytes_ptr`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

/-- `lcnf_ffi_nat_bytes_ptr(rt, a) -> ptr`:
- For `L ≤ 7` (tagged scalar): stages `a >> 1` into `rt->scratch[0]` (returning `0#64` if
  `scr = 0 ∨ scrLimbs = []`) and returns `scr`.
- For `L ≥ 8` (boxed `MPZ`): zero-copy returns `a + 16#64` without touching memory. -/
@[expose] public def ffiNatBytesPtrSpec : Spec [i64, i64] [i64] := fun (rt, a, ()) m Q _ =>
  if (a &&& 1#64) ≠ 0#64 then
    ∃ (scr : BitVec 64) (scrLimbs : List (BitVec 64)) (R : Mem 64 → Prop),
      scrLimbs.length < 2 ^ 64 ∧
      (cell64 (rt + 33672#64) scr ⋆
        cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
        array64 scr scrLimbs ⋆ R) m ∧
      if scr = 0#64 ∨ scrLimbs.length = 0 then
        Q (0#64, ()) m
      else
        ∀ m',
          (cell64 (rt + 33672#64) scr ⋆
            cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
            array64 scr (scrLimbs.set 0 (a >>> 1)) ⋆ R) m' →
          Q (scr, ()) m'
  else
    Q (a + 16#64, ()) m

public theorem ffiNatBytesPtrSpec_xfree : Spec.XFree ffiNatBytesPtrSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
