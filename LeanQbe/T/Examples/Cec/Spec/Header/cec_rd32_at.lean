/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.Header.Base

/-!
# Specification of `cec_rd32_at` (`Spec.Header.cec_rd32_at`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.Header

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Spec

/-- Bounded little-endian `u32` peek contract for `cec_rd32_at(pos, end)`. -/
@[expose] public def cecRd32AtSpec : Spec [i64, i64] [.bool, i32] :=
  fun (pos, endPtr, ()) m Q _ =>
    ∃ (bufBase : BitVec 64) (bs : List UInt8) (R : Mem 64 → Prop),
      bufBase.toNat ≤ pos.toNat ∧
      endPtr.toNat = bufBase.toNat + bs.length ∧
      (bytesMem bufBase bs ⋆ R) m ∧
      (if pos.toNat ≤ endPtr.toNat ∧ 4 ≤ endPtr.toNat - pos.toNat then
        Q (true, (rd32At bs (pos.toNat - bufBase.toNat)).toBitVec, ()) m
       else
        Q (false, 0#32, ()) m)

end LeanQbe.T.Examples.Cec.Spec.Header
