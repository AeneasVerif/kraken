/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_rd32
public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `vg_rd32` (`Vibesat.Proofs.XorGaussWasm.vg_rd32`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm

/-- WP soundness proof for `vg_rd32` against `vgRd32Spec`. -/
public theorem vg_rd32_wp (Γ : Env) :
    ∀ a m Q X, vgRd32Spec a m Q X → Func.wp Γ Part1.vg_rd32_body a m Q X := by
  rintro ⟨memBase, off, ⟨⟩⟩ m Q X ⟨wmem, R, hoff, hlen, hm, hQ⟩
  unfold wasmMemBytes at hm
  unfold Func.wp Part1.vg_rd32_body
  sym =>
    fsteps
    tactic =>
      refine Eq.mpr ?_ hQ
      congr 2
      have h4 : (wmem.drop off.toNat).take 4 =
          [wmem[off.toNat]'(by omega), wmem[off.toNat + 1]'(by omega),
           wmem[off.toNat + 2]'(by omega), wmem[off.toNat + 3]'(by omega)] := by
        rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
          List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
          List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
          List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero]
      dsimp only [rdU32At, rdU8]
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
        List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
      simp only [Option.getD_some]
      change (BitVec.ofInt 32 (Int.ofBytes (List.take 4 (List.drop off.toNat wmem)))) = _
      rw [h4]
      apply BitVec.eq_of_toNat_eq
      have h0 := (wmem[off.toNat]'(by omega)).toNat_lt
      have h1 := (wmem[off.toNat + 1]'(by omega)).toNat_lt
      have h2 := (wmem[off.toNat + 2]'(by omega)).toNat_lt
      have h3 := (wmem[off.toNat + 3]'(by omega)).toNat_lt
      have hof : Int.ofBytes [wmem[off.toNat]'(by omega), wmem[off.toNat + 1]'(by omega),
          wmem[off.toNat + 2]'(by omega), wmem[off.toNat + 3]'(by omega)] =
          ((wmem[off.toNat]'(by omega)).toNat + 256 * (wmem[off.toNat + 1]'(by omega)).toNat +
           65536 * (wmem[off.toNat + 2]'(by omega)).toNat +
           16777216 * (wmem[off.toNat + 3]'(by omega)).toNat : Nat) := by
        simp [Int.ofBytes]; omega
      rw [hof, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
      have hlt32 : (wmem[off.toNat]'(by omega)).toNat +
          256 * (wmem[off.toNat + 1]'(by omega)).toNat +
          65536 * (wmem[off.toNat + 2]'(by omega)).toNat +
          16777216 * (wmem[off.toNat + 3]'(by omega)).toNat < 2 ^ 32 := by omega
      simp [Nat.mod_eq_of_lt hlt32]
      omega

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
