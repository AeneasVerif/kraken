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
  unfold wasmMemBytes at hm
  unfold Func.wp Part1.vg_wr8_body
  sym =>
    fsteps
    tactic =>
      rename_i m' pk hpk_eq hpk_len hm'
      refine hQ pk m' hpk_len ?_ ?_ hm'
      · let ys := Int.toBytes 1 (v.truncate 8).toInt
        have hys_len : ys.length = 1 := Int.toBytes_length 1 (v.truncate 8).toInt
        have h0 : pk[off.toNat]? = ys[0]? := by
          rw [hpk_eq, ← Nat.add_zero off.toNat]
          exact list_splice_getElem? (by rw [hys_len]; omega) (by rw [hys_len]; omega)
        obtain ⟨b0, hy_eq⟩ : ∃ b0, ys = [b0] := by
          match ys, hys_len with
          | [b0], _ => exact ⟨b0, rfl⟩
        have hbv : BitVec.ofInt 8 (Int.ofBytes [b0]) = v.truncate 8 := by
          rw [← hy_eq]; exact BitVec.ofInt_ofBytes_toBytes 8 1 rfl (v.truncate 8)
        have hof : Int.ofBytes [b0] = (b0.toNat : Int) := by simp [Int.ofBytes]
        unfold rdU8
        rw [h0, hy_eq, List.getElem?_cons_zero, Option.getD_some]
        apply UInt8.toBitVec_inj.mp
        apply BitVec.eq_of_toNat_eq
        have hb0 : b0.toNat = (v.truncate 8).toNat := by
          have := congrArg BitVec.toNat hbv
          rw [hof, BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt b0.toNat_lt] at this
          exact this
        simpa only [UInt8.toNat_toBitVec] using hb0
      · intro i hi hne
        have hys_len : (Int.toBytes 1 (v.truncate 8).toInt).length = 1 :=
          Int.toBytes_length 1 (v.truncate 8).toInt
        rw [hpk_eq]
        exact list_splice_getElem?_outside (bs := wmem)
          (ys := Int.toBytes 1 (v.truncate 8).toInt) (by omega) hi (by rw [hys_len]; omega)

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
