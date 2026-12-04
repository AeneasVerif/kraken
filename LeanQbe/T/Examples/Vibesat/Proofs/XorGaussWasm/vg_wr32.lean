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
      · let ys := Int.toBytes 4 v.toInt
        have hys_len : ys.length = 4 := Int.toBytes_length 4 v.toInt
        have h0 : pk[off.toNat]? = ys[0]? := by
          rw [hpk_eq, ← Nat.add_zero off.toNat]
          exact list_splice_getElem? (by rw [hys_len]; omega) (by rw [hys_len]; omega)
        have h1 : pk[off.toNat + 1]? = ys[1]? := by
          rw [hpk_eq]
          exact list_splice_getElem? (by rw [hys_len]; omega) (by rw [hys_len]; omega)
        have h2 : pk[off.toNat + 2]? = ys[2]? := by
          rw [hpk_eq]
          exact list_splice_getElem? (by rw [hys_len]; omega) (by rw [hys_len]; omega)
        have h3 : pk[off.toNat + 3]? = ys[3]? := by
          rw [hpk_eq]
          exact list_splice_getElem? (by rw [hys_len]; omega) (by rw [hys_len]; omega)
        obtain ⟨b0, b1, b2, b3, hy_eq⟩ : ∃ b0 b1 b2 b3, ys = [b0, b1, b2, b3] := by
          match ys, hys_len with
          | [b0, b1, b2, b3], _ => exact ⟨b0, b1, b2, b3, rfl⟩
        have hbv : BitVec.ofInt 32 (Int.ofBytes [b0, b1, b2, b3]) = v := by
          rw [← hy_eq]; exact BitVec.ofInt_ofBytes_toBytes 32 4 rfl v
        have hof : Int.ofBytes [b0, b1, b2, b3] =
            ((b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat : Nat) : Int) := by
          simp [Int.ofBytes]; omega
        unfold rdU32At rdU8
        rw [h0, h1, h2, h3, hy_eq]
        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        rw [← hbv, hof, BitVec.ofInt_natCast]
      · intro i hi hout
        have hys_len : (Int.toBytes 4 v.toInt).length = 4 := Int.toBytes_length 4 v.toInt
        rw [hpk_eq]
        exact list_splice_getElem?_outside (bs := wmem) (ys := Int.toBytes 4 v.toInt)
          (by omega) hi (by rw [hys_len]; exact hout)

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
