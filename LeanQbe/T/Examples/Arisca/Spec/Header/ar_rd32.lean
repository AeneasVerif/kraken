/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Header.Base

/-!
# Specification of `ar_rd32` (`Arisca.Spec.Header.ar_rd32`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Header

open LeanQbe.T
open LeanQbe.T.Examples.Arisca.Spec

/-- WP specification for `ar_rd32(p)`. -/
@[expose] def arRd32Spec : Spec [i64] [i32] :=
  fun ⟨p, ⟨⟩⟩ m Q _ =>
    ∃ (base : BitVec 64) (bs : List UInt8) (off : Nat) (R : Mem 64 → Prop),
      p = base + BitVec.ofNat 64 off ∧
      off + 4 ≤ bs.length ∧
      bs.length ≤ 2 ^ 64 ∧
      (bytes base bs ⋆ R) m ∧
      Q (BitVec.ofNat 32 (u32LE (bs.getD off 0) (bs.getD (off + 1) 0)
        (bs.getD (off + 2) 0) (bs.getD (off + 3) 0)), ⟨⟩) m

theorem arRd32Spec_xfree : Spec.XFree arRd32Spec := by xfree

end LeanQbe.T.Examples.Arisca.Spec.Header

end
