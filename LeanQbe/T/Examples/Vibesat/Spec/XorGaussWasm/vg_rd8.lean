/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.Base

/-!
# Specification of `vg_rd8` (`Vibesat.Spec.XorGaussWasm.vg_rd8`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm

open LeanQbe.T

/-- Read zero-extended `u8` at `memBase + off` inside Wasm linear memory `wmem`. -/
@[expose] def vgRd8Spec : Spec [i64, i64] [i32] :=
  fun (memBase, off, ()) m Q _ =>
    ∃ (wmem : List UInt8) (R : Mem 64 → Prop),
      off.toNat + 1 ≤ wmem.length ∧ wmem.length < 2 ^ 64 ∧
      (wasmMemBytes memBase wmem ⋆ R) m ∧
      Q (BitVec.ofNat 32 (rdU8 wmem off.toNat).toNat, ()) m

theorem vgRd8Spec_xfree : Spec.XFree vgRd8Spec := by xfree

end LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
