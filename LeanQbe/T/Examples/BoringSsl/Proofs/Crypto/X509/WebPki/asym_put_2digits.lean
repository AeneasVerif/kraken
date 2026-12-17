/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 WP Proof for `asym_put_2digits`

Proves `asym_put_2digits_wp` against `asymPut2DigitsSpec` (division-free 2-digit ASCII formatter
used by `bssl_utc_time14_from_posix`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref.WebPki
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
open scoped LeanQbe.T.FC

/-- Canonical FrameCalc V2.9 WP proof for `asym_put_2digits`. -/
public theorem asym_put_2digits_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, asymPut2DigitsSpec a m Q X →
      Func.wpRoInd ro Γ Ψ asym_put_2digits_body a m Q X := by
  rintro ⟨dstPtr, v, ⟨⟩⟩ m Q X ⟨hvLt, R, hmReg, hQ⟩
  unfold Func.wpRoInd asym_put_2digits_body
  refine wpRoInd_loop_pure (α := Nat × Nat)
    (proj := fun qr => (BitVec.ofNat 64 qr.1, BitVec.ofNat 64 qr.2, ()))
    (μ := fun qr => qr.2)
    (Inv := fun qr => qr.1 * 10 + qr.2 = v.toNat)
    (hentry := fun J hJ => by
      have hvEq : BitVec.ofNat 64 v.toNat = v := by simp
      have h0Eq : BitVec.ofNat 64 0 = (0 : BitVec 64) := rfl
      have h0 := hJ (0, v.toNat) (by simp)
      rwa [hvEq, h0Eq] at h0)
    (hbody := fun J ⟨q, r⟩ hInv ih => by
      simp only [Blocks.get]
      dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
        liftCmp, CmpOp.evalBits, i8, i32, i64]
      have hqLt : q < 10 := by omega
      have hrLt : r < 100 := by omega
      have hUge : (10 : BitVec 64).ule (BitVec.ofNat 64 r) = decide (10 ≤ r) := by
        simp only [BitVec.ule, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : r < 2 ^ 64), show (10 : BitVec 64).toNat = 10 from rfl]
      rw [hUge]
      by_cases hge : 10 ≤ r
      · refine ⟨fun _ => ?_, fun hf => absurd ((decide_eq_true hge).symm.trans hf) (by decide)⟩
        have hSub : BitVec.ofNat 64 r - (10 : BitVec 64) = BitVec.ofNat 64 (r - 10) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub_of_le (by
            rw [BitVec.le_def]; simp [Nat.mod_eq_of_lt (by omega : r < 2 ^ 64)]; omega)]
          simp [Nat.mod_eq_of_lt (by omega : r < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : r - 10 < 2 ^ 64)]
        rw [hSub, show (1 : BitVec 64) = 1#64 from rfl, bv64_add_one_eq q (by omega)]
        exact ih (q + 1, r - 10) (by omega) (by omega)
      · refine ⟨fun ht => absurd ((decide_eq_false hge).symm.trans ht) (by decide), fun _ => ?_⟩
        have hqEq : q = (v.toNat / 10) % 10 := by omega
        have hrEq : r = v.toNat % 10 := by omega
        have hmSplit : (region dstPtr 1 ⋆ (region (dstPtr + 1#64) 1 ⋆ R)) m := by
          rw [show (2 : Nat) = 1 + 1 from rfl, region_split (a := dstPtr) (by decide)] at hmReg
          fperm hmReg
        obtain ⟨b0, hb0⟩ := region_to_cell8 hmSplit
        obtain ⟨b1, hb1⟩ := region_to_cell8 (by fperm hb0 :
          (region (dstPtr + 1#64) 1 ⋆ (cell8 dstPtr b0 ⋆ R)) m)
        have h0s : dstPtr + BitVec.signExtend 64 (0 : BitVec 32) = dstPtr := by
          rw [show (0 : BitVec 32) = 0#32 from rfl, Base.bv64_signExtend_zero, BitVec.add_zero]
        have h1s : dstPtr + BitVec.signExtend 64 (1 : BitVec 32) = dstPtr + 1#64 := by
          rw [show (1 : BitVec 32) = 1#32 from rfl, Base.bv64_signExtend_one]
        rw [h0s]
        let v0 : BitVec 8 := BitVec.setWidth 8 (48#32 + BitVec.setWidth 32 (BitVec.ofNat 64 q))
        let v1 : BitVec 8 := BitVec.setWidth 8 (48#32 + BitVec.setWidth 32 (BitVec.ofNat 64 r))
        have hv0 : v0 = (UInt8.ofNat (0x30 + (v.toNat / 10) % 10)).toBitVec := by
          apply BitVec.eq_of_toNat_eq; rw [← hqEq]
          dsimp only [v0]
          simp [Nat.mod_eq_of_lt (by omega : q < 2 ^ 32),
            Nat.mod_eq_of_lt (by omega : 48 + q < 2 ^ 32),
            Nat.mod_eq_of_lt (by omega : 48 + q < 256)]
        have hv1 : v1 = (UInt8.ofNat (0x30 + v.toNat % 10)).toBitVec := by
          apply BitVec.eq_of_toNat_eq; rw [← hrEq]
          dsimp only [v1]
          simp [Nat.mod_eq_of_lt (by omega : r < 2 ^ 32),
            Nat.mod_eq_of_lt (by omega : 48 + r < 2 ^ 32),
            Nat.mod_eq_of_lt (by omega : 48 + r < 256)]
        obtain ⟨hs0, hm1⟩ := store_cell (t := i8) v0 (by decide) (by fperm hb1 :
          (cell8 dstPtr b0 ⋆ (cell8 (dstPtr + 1#64) b1 ⋆ R)) m)
        refine ⟨hs0, ?_⟩
        rw [h1s]
        obtain ⟨hs1, hm2⟩ := store_cell (t := i8) v1 (by decide) (by fperm hm1 :
          (cell8 (dstPtr + 1#64) b1 ⋆ (cell8 dstPtr v0 ⋆ R)) _)
        refine ⟨hs1, hQ _ ?_⟩
        unfold enc2Ascii
        rw [show [UInt8.ofNat (0x30 + (v.toNat / 10) % 10), UInt8.ofNat (0x30 + v.toNat % 10)] =
            [UInt8.ofNat (0x30 + (v.toNat / 10) % 10)] ++ [UInt8.ofNat (0x30 + v.toNat % 10)]
            from rfl,
          Mem.At_append_sep _ _ dstPtr (by simp)]
        dsimp only [List.length_singleton]
        rw [show BitVec.ofNat 64 1 = 1#64 from rfl, ← cell8_eq_byte_At, ← cell8_eq_byte_At,
          ← hv0, ← hv1]
        change (cell8 (dstPtr + 1#64) v1 ⋆ (cell8 dstPtr v0 ⋆ R)) _ at hm2
        fperm hm2)

#assert_std3 asym_put_2digits_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki
