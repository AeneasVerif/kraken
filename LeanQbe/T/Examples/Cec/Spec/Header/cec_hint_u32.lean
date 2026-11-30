/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.Header.Base

/-!
# Specification of `cec_hint_u32` (`Spec.Header.cec_hint_u32`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.Header

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Spec

/-- Hints stream `u32` reader contract for `cec_hint_u32(cx)`. -/
@[expose] public def cecHintU32Spec : Spec [i64] [.bool, i32] :=
  fun (cxPtr, ()) m Q _ =>
    ∃ (s : CecCtxState) (bs : List UInt8) (R : Mem 64 → Prop),
      s.hints_ptr.toNat ≤ s.hints_pos.toNat ∧
      s.hints_end.toNat = s.hints_ptr.toNat + bs.length ∧
      (cecCtxMem cxPtr s ⋆ bytesMem s.hints_ptr bs ⋆ R) m ∧
      (if s.hints_pos.toNat ≤ s.hints_end.toNat ∧ 4 ≤ s.hints_end.toNat - s.hints_pos.toNat then
        let v := (rd32At bs (s.hints_pos.toNat - s.hints_ptr.toNat)).toBitVec
        let s' := { s with hints_pos := s.hints_pos + 4#64 }
        ∀ m', (cecCtxMem cxPtr s' ⋆ bytesMem s.hints_ptr bs ⋆ R) m' → Q (true, v, ()) m'
       else
        Q (false, 0#32, ()) m)

end LeanQbe.T.Examples.Cec.Spec.Header
