/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.Header.Base

/-!
# Specification of `cec_rd32` (`Spec.Header.cec_rd32`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.Header

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Spec

/-- Exact little-endian `32`-bit read contract for `cec_rd32(p)`. -/
@[expose] public def cecRd32Spec : Spec [i64] [i32] :=
  fun (p, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      4 ≤ bs.length ∧
      (bytesMem p bs ⋆ R) m ∧
      Q ((rd32At bs 0).toBitVec, ()) m

end LeanQbe.T.Examples.Cec.Spec.Header
