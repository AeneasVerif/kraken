/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.Base

/-!
# Specification of `vg_rd16` (`Vibesat.Spec.XorGaussWasm.vg_rd16`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm

open LeanQbe.T

/-- Read zero-extended little-endian `u16` at `memBase + off` inside Wasm linear memory. -/
@[expose] def vgRd16Spec : Spec [i64, i64] [i32] :=
  fun (memBase, off, ()) m Q _ =>
    ∃ (wmem : List UInt8) (R : Mem 64 → Prop),
      off.toNat + 2 ≤ wmem.length ∧ wmem.length < 2 ^ 64 ∧
      (wasmMemBytes memBase wmem ⋆ R) m ∧
      Q (rdU16At wmem off.toNat, ()) m

theorem vgRd16Spec_xfree : Spec.XFree vgRd16Spec := by xfree

end LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
