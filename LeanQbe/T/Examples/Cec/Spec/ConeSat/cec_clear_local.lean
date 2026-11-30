/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ConeSat.Base

/-!
# Specification of `cec_clear_local` (`Spec.ConeSat.cec_clear_local`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.ConeSat

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Spec

/-- `O(|cone|)` stamp-free clear contract restoring `LocalClearInv` (`cec_clear_local(cx, nv)`). -/
@[expose] public def cecClearLocalSpec : Spec [i64, i32] [] :=
  fun (cxPtr, nv, ()) m Q _ =>
    ∃ (s : CecCtxState) (n2l l2n : List (BitVec 32)) (R : Mem 64 → Prop),
      ConePartialMap s.new_len.toNat s.new_cap.toNat nv.toNat n2l l2n ∧
      (cecCtxMem cxPtr s ⋆ array (t := i32) s.node_to_local n2l ⋆
        array (t := i32) s.local_to_node l2n ⋆ R) m ∧
      ∀ (n2l' : List (BitVec 32)) m',
        LocalClearInv s.new_cap.toNat n2l' →
        (cecCtxMem cxPtr s ⋆ array (t := i32) s.node_to_local n2l' ⋆
          array (t := i32) s.local_to_node l2n ⋆ R) m' →
        Q () m'

end LeanQbe.T.Examples.Cec.Spec.ConeSat
