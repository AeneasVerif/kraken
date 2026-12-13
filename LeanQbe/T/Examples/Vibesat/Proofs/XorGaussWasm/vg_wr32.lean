/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_wr32
public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `vg_wr32` (`Vibesat.Proofs.XorGaussWasm.vg_wr32`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm

/-- WP soundness proof for `vg_wr32` against `vgWr32Spec`. -/
public theorem vg_wr32_wp (Γ : Env) :
    ∀ a m Q X, vgWr32Spec a m Q X → Func.wp Γ Part1.vg_wr32_body a m Q X := by
  rintro ⟨memBase, off, v, ⟨⟩⟩ m Q X ⟨wmem, R, hoff, hlen, hm, hQ⟩
  unfold wasmMemBytes at hm
  unfold Func.wp Part1.vg_wr32_body
  sym =>
    fsteps
    tactic =>
      rename_i m' pk hpk_eq hpk_len hm'
      refine hQ pk m' hpk_len ?_ ?_ hm'
      · rw [hpk_eq, take_toBytes4_drop_eq_wrU32Bytes]
        exact rdU32At_wrU32Bytes_self hoff
      · intro i _ hout
        rw [hpk_eq, take_toBytes4_drop_eq_wrU32Bytes]
        exact wrU32Bytes_getElem?_ne hoff hout

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
