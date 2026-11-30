/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.Header.Base

/-!
# Specification of `cec_read_cone` (`Spec.Header.cec_read_cone`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.Header

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Spec

/-- Hints cone parser and strict monotonicity validator contract for `cec_read_cone(cx, n_cone)`. -/
@[expose] public def cecReadConeSpec : Spec [i64, i32] [.bool] :=
  fun (cxPtr, nCone, ()) m Q _ =>
    ∃ (s : CecCtxState) (bs : List UInt8) (cone : List (BitVec 32)) (R : Mem 64 → Prop),
      StreamReadable s.hints_ptr s.hints_pos s.hints_end bs ∧
      s.new_len.toNat ≤ cone.length ∧
      (cecCtxMem cxPtr s ⋆ array (t := i32) s.cone_buf cone ⋆
        bytesMem s.hints_ptr bs ⋆ R) m ∧
      ∀ (ok : Bool) (s' : CecCtxState) (cone' : List (BitVec 32)) m',
        (cecCtxMem cxPtr s' ⋆ array (t := i32) s.cone_buf cone' ⋆
          bytesMem s.hints_ptr bs ⋆ R) m' →
        cone'.length = cone.length →
        (ok = true →
          s'.hints_pos = s.hints_pos + BitVec.ofNat 64 (4 * nCone.toNat) ∧
          { s with hints_pos := s'.hints_pos } = s' ∧
          readConeOk bs (s.hints_pos.toNat - s.hints_ptr.toNat)
            s.n_pi.toNat s.new_len.toNat nCone.toNat cone') →
        (ok = false →
          { s with hints_pos := s'.hints_pos } = s' ∧
          s.hints_ptr.toNat ≤ s'.hints_pos.toNat ∧
          s'.hints_pos.toNat ≤ s.hints_end.toNat) →
        Q (ok, ()) m'

end LeanQbe.T.Examples.Cec.Spec.Header
