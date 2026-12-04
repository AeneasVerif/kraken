/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.Base

/-!
# Specification of `vg_wr16` (`Vibesat.Spec.XorGaussWasm.vg_wr16`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm

open LeanQbe.T

/-- Write little-endian `u16` (`v &&& 0xFFFF`) at `memBase + off` inside Wasm linear memory. -/
@[expose] def vgWr16Spec : Spec [i64, i64, i32] [] :=
  fun (memBase, off, v, ()) m Q _ =>
    ∃ (wmem : List UInt8) (R : Mem 64 → Prop),
      off.toNat + 2 ≤ wmem.length ∧ wmem.length < 2 ^ 64 ∧
      (wasmMemBytes memBase wmem ⋆ R) m ∧
      ∀ wmem' m', wmem'.length = wmem.length →
        rdU16At wmem' off.toNat = (v &&& 0xFFFF#32) →
        (∀ i < wmem.length, (i < off.toNat ∨ off.toNat + 2 ≤ i) → wmem'[i]? = wmem[i]?) →
        (wasmMemBytes memBase wmem' ⋆ R) m' → Q () m'

theorem vgWr16Spec_xfree : Spec.XFree vgWr16Spec := by xfree

end LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
