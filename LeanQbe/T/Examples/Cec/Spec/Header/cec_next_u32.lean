/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.Header.Base

/-!
# Specification of `cec_next_u32` (`Spec.Header.cec_next_u32`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.Header

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Spec

/-- Problem stream `u32` reader contract for `cec_next_u32(cx)`. -/
@[expose] public def cecNextU32Spec : Spec [i64] [.bool, i32] :=
  fun (cxPtr, ()) m Q _ =>
    ∃ (s : CecCtxState) (bs : List UInt8) (R : Mem 64 → Prop),
      s.prob_ptr.toNat ≤ s.pos_ptr.toNat ∧
      s.prob_end.toNat = s.prob_ptr.toNat + bs.length ∧
      (cecCtxMem cxPtr s ⋆ bytesMem s.prob_ptr bs ⋆ R) m ∧
      (if s.pos_ptr.toNat ≤ s.prob_end.toNat ∧ 4 ≤ s.prob_end.toNat - s.pos_ptr.toNat then
        let v := (rd32At bs (s.pos_ptr.toNat - s.prob_ptr.toNat)).toBitVec
        let s' := { s with pos_ptr := s.pos_ptr + 4#64 }
        ∀ m', (cecCtxMem cxPtr s' ⋆ bytesMem s.prob_ptr bs ⋆ R) m' → Q (true, v, ()) m'
       else
        Q (false, 0#32, ()) m)

end LeanQbe.T.Examples.Cec.Spec.Header
