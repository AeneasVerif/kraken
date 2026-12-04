/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.Base

/-!
# Specification of `vg_wr8` (`Vibesat.Spec.XorGaussWasm.vg_wr8`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm

open LeanQbe.T

/-- Write `u8` at `memBase + off` inside Wasm linear memory `wmem`. -/
@[expose] def vgWr8Spec : Spec [i64, i64, i32] [] :=
  fun (memBase, off, v, ()) m Q _ =>
    ∃ (wmem : List UInt8) (R : Mem 64 → Prop),
      off.toNat + 1 ≤ wmem.length ∧ wmem.length < 2 ^ 64 ∧
      (wasmMemBytes memBase wmem ⋆ R) m ∧
      ∀ wmem' m', wmem'.length = wmem.length →
        rdU8 wmem' off.toNat = UInt8.ofBitVec (v.truncate 8) →
        (∀ i < wmem.length, i ≠ off.toNat → wmem'[i]? = wmem[i]?) →
        (wasmMemBytes memBase wmem' ⋆ R) m' → Q () m'

theorem vgWr8Spec_xfree : Spec.XFree vgWr8Spec := by xfree

end LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
