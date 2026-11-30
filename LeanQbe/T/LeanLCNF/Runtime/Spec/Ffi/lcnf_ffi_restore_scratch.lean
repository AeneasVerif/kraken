/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.Base

/-!
# Specification of `lcnf_ffi_restore_scratch` (`Runtime.Spec.Ffi.lcnf_ffi_restore_scratch`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

/-- `lcnf_ffi_restore_scratch(rt, savedEnd) -> ()`:
Restores `r->s.end = savedEnd` and merges the carved scratch `[wptr, wend)` and alignment pad
`[wend, savedEnd)` back into `stMid`'s bump arena with 100% reclaim. -/
@[expose] public def ffiRestoreScratchSpec : Spec [i64, i64] [] := fun (rt, savedEnd, ()) m Q _ =>
  ∃ (stMid : RtC0State) (wptr wend : BitVec 64) (wcap tailPad : Nat) (R : Mem 64 → Prop),
    stMid.hdr.s_end = wptr ∧
    wptr + BitVec.ofNat 64 wcap = wend ∧
    wptr.toNat + wcap = wend.toNat ∧
    wend.toNat + tailPad = savedEnd.toNat ∧
    (rtC0Inv rt stMid ⋆ region wptr wcap ⋆ region wend tailPad ⋆ R) m ∧
    ∀ stRestored m',
      stRestored.PreservesMetaExceptEnd stMid →
      stRestored.hdr.s_end = savedEnd →
      stRestored.rem = stMid.rem + wcap + tailPad →
      (rtC0Inv rt stRestored ⋆ R) m' →
      Q () m'

public theorem ffiRestoreScratchSpec_xfree : Spec.XFree ffiRestoreScratchSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
