/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_rd16
public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `vg_rd16` (`Vibesat.Proofs.XorGaussWasm.vg_rd16`)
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

/-- WP soundness proof for `vg_rd16` against `vgRd16Spec`. -/
public theorem vg_rd16_wp (Γ : Env) :
    ∀ a m Q X, vgRd16Spec a m Q X → Func.wp Γ Part1.vg_rd16_body a m Q X := by
  rintro ⟨memBase, off, ⟨⟩⟩ m Q X ⟨wmem, R, hoff, hlen, hm, hQ⟩
  unfold Func.wp Part1.vg_rd16_body
  sym =>
    fsteps
    tactic =>
      refine Eq.mpr ?_ hQ
      congr 2
      change (BitVec.setWidth 32
        (BitVec.ofInt 16 (Int.ofBytes (List.take 2 (List.drop off.toNat wmem))))) = _
      rw [int_ofBytes_take2_drop_eq_rdU16At hoff]
      have hlt := rdU16At_lt16 wmem off.toNat
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide : 2 ^ 16 < 2 ^ 32))]

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
