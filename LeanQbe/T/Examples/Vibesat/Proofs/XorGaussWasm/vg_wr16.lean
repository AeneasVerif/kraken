/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_wr16
public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `vg_wr16` (`Vibesat.Proofs.XorGaussWasm.vg_wr16`)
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

/-- WP soundness proof for `vg_wr16` against `vgWr16Spec`. -/
public theorem vg_wr16_wp (Γ : Env) :
    ∀ a m Q X, vgWr16Spec a m Q X → Func.wp Γ Part1.vg_wr16_body a m Q X := by
  rintro ⟨memBase, off, v, ⟨⟩⟩ m Q X ⟨wmem, R, hoff, hlen, hm, hQ⟩
  unfold wasmMemBytes at hm
  unfold Func.wp Part1.vg_wr16_body
  sym =>
    fsteps
    tactic =>
      rename_i m' pk hpk_eq hpk_len hm'
      refine hQ pk m' hpk_len ?_ ?_ hm'
      · let ys := Int.toBytes 2 (v.truncate 16).toInt
        have hys_len : ys.length = 2 := Int.toBytes_length 2 (v.truncate 16).toInt
        have h0 : pk[off.toNat]? = ys[0]? := by
          rw [hpk_eq, ← Nat.add_zero off.toNat]
          exact list_splice_getElem? (by rw [hys_len]; omega) (by rw [hys_len]; omega)
        have h1 : pk[off.toNat + 1]? = ys[1]? := by
          rw [hpk_eq]
          exact list_splice_getElem? (by rw [hys_len]; omega) (by rw [hys_len]; omega)
        obtain ⟨b0, b1, hy_eq⟩ : ∃ b0 b1, ys = [b0, b1] := by
          match ys, hys_len with
          | [b0, b1], _ => exact ⟨b0, b1, rfl⟩
        have hbv : BitVec.ofInt 16 (Int.ofBytes [b0, b1]) = v.truncate 16 := by
          rw [← hy_eq]; exact BitVec.ofInt_ofBytes_toBytes 16 2 rfl (v.truncate 16)
        have hof : Int.ofBytes [b0, b1] = ((b0.toNat + 256 * b1.toNat : Nat) : Int) := by
          simp [Int.ofBytes]; omega
        unfold rdU16At rdU8
        rw [h0, h1, hy_eq]
        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        have htr : (v.truncate 16).toNat = v.toNat % 2 ^ 16 := by
          rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
        have hb01 : b0.toNat + 256 * b1.toNat = (v.truncate 16).toNat := by
          have := congrArg BitVec.toNat hbv
          rw [hof, BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
            have := b0.toNat_lt; have := b1.toNat_lt; omega)] at this
          exact this
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, BitVec.toNat_and,
          show (0xFFFF#32 : BitVec 32).toNat = 2 ^ 16 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod, hb01, htr,
          Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
      · intro i hi hout
        have hys_len : (Int.toBytes 2 (v.truncate 16).toInt).length = 2 :=
          Int.toBytes_length 2 (v.truncate 16).toInt
        rw [hpk_eq]
        exact list_splice_getElem?_outside (bs := wmem)
          (ys := Int.toBytes 2 (v.truncate 16).toInt) (by omega) hi (by rw [hys_len]; exact hout)

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
