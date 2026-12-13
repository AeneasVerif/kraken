/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_wr8
public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `vg_wr8` (`Vibesat.Proofs.XorGaussWasm.vg_wr8`)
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

/-- WP soundness proof for `vg_wr8` against `vgWr8Spec`. -/
public theorem vg_wr8_wp (Γ : Env) :
    ∀ a m Q X, vgWr8Spec a m Q X → Func.wp Γ Part1.vg_wr8_body a m Q X := by
  rintro ⟨memBase, off, v, ⟨⟩⟩ m Q X ⟨wmem, R, hoff, hlen, hm, hQ⟩
  unfold Func.wp Part1.vg_wr8_body
  sym =>
    fsteps
    tactic =>
      rename_i m' pk hpk_eq hpk_len hm'
      rw [take_toBytes1_drop_eq_set (by omega)] at hpk_eq
      refine hQ pk m' hpk_len ?_ ?_ hm'
      · simp [hpk_eq, rdU8, List.getElem?_set_self (by omega : off.toNat < wmem.length)]
      · intro i _ hne
        rw [hpk_eq, List.getElem?_set_ne (Ne.symm hne)]

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
