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
# FrameCalc V2.9 WP Proof for `asym_udivrem_bits`

Proves `asym_udivrem_bits_wp` against `asymUdivremBitsSpec` (DOIT-safe division-free binary
shift-subtract divider backing `bssl_utc_time14_from_posix`).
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

private theorem bv64_or_pow2_eq_add (q : Nat) (b : Nat)
    (hdiv : q % 2 ^ (b + 1) = 0) (hlt : q + 2 ^ b < 2 ^ 64) (hb : b < 64) :
    BitVec.ofNat 64 q ||| ((1 : BitVec 64) <<< b) = BitVec.ofNat 64 (q + 2 ^ b) := by
  have hk : ∃ k, q = k * 2 ^ (b + 1) :=
    ⟨q / 2 ^ (b + 1), by
      have := Nat.div_add_mod q (2 ^ (b + 1))
      rw [hdiv, Nat.add_zero, Nat.mul_comm] at this; exact this.symm⟩
  rcases hk with ⟨k, rfl⟩
  have hlor : (k * 2 ^ (b + 1)) ||| 2 ^ b = k * 2 ^ (b + 1) + 2 ^ b := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_or, Nat.testBit_two_pow]
    have hmul : k * 2 ^ (b + 1) = (k * 2) * 2 ^ b := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ b) 2, Nat.mul_assoc]
    have hadd : k * 2 ^ (b + 1) + 2 ^ b = (k * 2 + 1) * 2 ^ b := by
      rw [Nat.add_mul, Nat.one_mul, ← hmul]
    rw [hadd, hmul, Nat.mul_comm (k * 2) (2 ^ b), Nat.mul_comm (k * 2 + 1) (2 ^ b),
      Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul]
    by_cases hbi : b ≤ i
    · by_cases heq : b = i
      · subst heq; simp [Nat.testBit_zero]
      · have hgt : 0 < i - b := by omega
        obtain ⟨j, hj⟩ : ∃ j, i - b = j + 1 := ⟨i - b - 1, by omega⟩
        simp only [hbi, decide_true, Bool.true_and, show decide (b = i) = false from
          decide_eq_false heq, Bool.or_false, hj, Nat.testBit_succ]
        rw [Nat.add_comm (k * 2) 1, Nat.mul_comm k 2, Nat.mul_div_cancel_left _ (by decide),
          Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (by decide : 1 < 2), Nat.zero_add]
    · have hne : b ≠ i := by omega
      simp [show ¬ (b ≤ i) from hbi, hne]
  apply BitVec.eq_of_toNat_eq
  have hpowLt : 2 ^ b < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hb
  have hsh : ((1 : BitVec 64) <<< b).toNat = 2 ^ b := by
    simp only [BitVec.toNat_shiftLeft, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.one_shiftLeft, Nat.mod_eq_of_lt hpowLt]
  simp only [BitVec.toNat_or, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : k * 2 ^ (b + 1) < 2 ^ 64), hsh, Nat.mod_eq_of_lt hlt, hlor]

/-- Canonical FrameCalc V2.9 WP proof for `asym_udivrem_bits`. -/
public theorem asym_udivrem_bits_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, asymUdivremBitsSpec a m Q X →
      Func.wpRoInd ro Γ Ψ asym_udivrem_bits_body a m Q X := by
  rintro ⟨x, d, bits, outRemPtr, ⟨⟩⟩ m Q X ⟨hdPos, hbitsLe, hdFit, hxLt, R, hmReg, hQ⟩
  unfold Func.wpRoInd asym_udivrem_bits_body
  refine wpRoInd_loop_pure (α := Nat × Nat × Nat)
    (proj := fun s => (BitVec.ofNat 64 s.1, BitVec.ofNat 64 s.2.1, BitVec.ofNat 32 s.2.2, ()))
    (μ := fun s => s.2.2)
    (Inv := fun s => s.2.2 ≤ bits.toNat ∧
      s.1 % 2 ^ s.2.2 = 0 ∧ s.1 + 2 ^ s.2.2 ≤ 2 ^ bits.toNat ∧
      s.2.1 < d.toNat * 2 ^ s.2.2 ∧
      udivremBitsAux s.2.2 d.toNat s.1 s.2.1 = udivremBits x.toNat d.toNat bits.toNat)
    (hentry := fun J hJ => by
      have hxEq : BitVec.ofNat 64 x.toNat = x := by simp
      have hbEq : BitVec.ofNat 32 bits.toNat = bits := by simp
      have h0Eq : BitVec.ofNat 64 0 = (0 : BitVec 64) := rfl
      have h0 := hJ (0, x.toNat, bits.toNat) ⟨Nat.le_refl _, by simp, by simp, hxLt, rfl⟩
      rwa [h0Eq, hxEq, hbEq] at h0)
    (hbody := fun J ⟨q, r, b⟩ ⟨hbLe, hqDiv, hqBound, hrLt, hInv⟩ ih => by
      simp only [Blocks.get]
      dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
        liftCmp, CmpOp.evalBits, i32, i64]
      dsimp only at hbLe hqDiv hqBound hrLt hInv
      have hbLt64 : b < 64 := by omega
      have hUgt : (0 : BitVec 32).ult (BitVec.ofNat 32 b) = decide (0 < b) := by
        simp only [BitVec.ult, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : b < 2 ^ 32), show (0 : BitVec 32).toNat = 0 from rfl]
      rw [hUgt]
      cases b with
      | zero =>
        simp only [Nat.lt_irrefl, decide_false]
        refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
        obtain ⟨r0, hm0⟩ := region_to_cell64 hmReg
        obtain ⟨hs, hm'⟩ := store_cell64 (BitVec.ofNat 64 r) hm0
        refine ⟨hs, ?_⟩
        simp only [udivremBitsAux] at hInv
        have hqEq : q = (udivremBits x.toNat d.toNat bits.toNat).1 := by rw [← hInv]
        have hrEq : r = (udivremBits x.toNat d.toNat bits.toNat).2 := by rw [← hInv]
        rw [hrEq] at hm'; rw [hqEq, hrEq]
        exact hQ _ hm'
      | succ b' =>
        simp only [Nat.zero_lt_succ, decide_true]
        refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
        have hbSub : BitVec.ofNat 32 (b' + 1) - (1 : BitVec 32) = BitVec.ofNat 32 b' := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub_of_le (by
            rw [BitVec.le_def]; simp [Nat.mod_eq_of_lt (by omega : b' + 1 < 2 ^ 32)])]
          simp [Nat.mod_eq_of_lt (by omega : b' + 1 < 2 ^ 32),
            Nat.mod_eq_of_lt (by omega : b' < 2 ^ 32)]
        have hzext : BitVec.setWidth 64 (BitVec.ofNat 32 b') = BitVec.ofNat 64 b' := by
          apply BitVec.eq_of_toNat_eq
          simp [Base.bv_zext_toNat (m := 32) (n := 64) (by decide),
            Nat.mod_eq_of_lt (by omega : b' < 2 ^ 32), Nat.mod_eq_of_lt (by omega : b' < 2 ^ 64)]
        have hstepLt : d.toNat * 2 ^ b' < 2 ^ 64 := by
          have hle : 2 ^ b' ≤ 2 ^ bits.toNat := Nat.pow_le_pow_right (by decide) (by omega)
          have := Nat.mul_le_mul_left d.toNat hle; omega
        have hrFit : r < 2 ^ 64 := by
          have hle : 2 ^ (b' + 1) ≤ 2 ^ bits.toNat := Nat.pow_le_pow_right (by decide) (by omega)
          have := Nat.mul_le_mul_left d.toNat hle; omega
        have hpow2 : 2 ^ (b' + 1) = 2 ^ b' + 2 ^ b' := by rw [Nat.pow_succ, Nat.mul_two]
        have hpowD : d.toNat * 2 ^ (b' + 1) = d.toNat * 2 ^ b' + d.toNat * 2 ^ b' := by
          rw [hpow2, Nat.mul_add]
        have hqFit : q + 2 ^ b' < 2 ^ 64 := by
          have hle : 2 ^ bits.toNat ≤ d.toNat * 2 ^ bits.toNat :=
            Nat.le_mul_of_pos_left _ hdPos
          omega
        have hqMod' : q % 2 ^ b' = 0 := by
          have hm : q % (2 ^ b' * 2) = 0 := by rwa [← Nat.pow_succ]
          exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_mul_right (2 ^ b') 2)
            (Nat.dvd_of_mod_eq_zero hm))
        rw [hbSub, hzext]
        rintro ⟨J1, ⟨⟩⟩ hJ1
        have hJ1Go : ∀ q' r',
            q' % 2 ^ b' = 0 → q' + 2 ^ b' ≤ 2 ^ bits.toNat → r' < d.toNat * 2 ^ b' →
            udivremBitsAux b' d.toNat q' r' = udivremBits x.toNat d.toNat bits.toNat →
            J1 (BitVec.ofNat 64 q', BitVec.ofNat 64 r', ()) m := by
          intro q' r' hq'm hq'b hr'l hI'
          exact hJ1.1 (BitVec.ofNat 64 q', BitVec.ofNat 64 r', ()) m
            (ih (q', r', b') (by dsimp only; omega) ⟨by dsimp only; omega, hq'm, hq'b, hr'l, hI'⟩)
        have hbMod : (BitVec.ofNat 64 b').toNat % 64 = b' := by
          simp [Nat.mod_eq_of_lt (by omega : b' < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b' < 64)]
        have hshD' : d <<< ((BitVec.ofNat 64 b').toNat % 64) =
            BitVec.ofNat 64 (d.toNat * 2 ^ b') := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_shiftLeft, hbMod, Nat.shiftLeft_eq, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hstepLt]
        rw [hshD']
        have hUge : (BitVec.ofNat 64 (d.toNat * 2 ^ b')).ule (BitVec.ofNat 64 r) =
            decide (d.toNat * 2 ^ b' ≤ r) := by
          simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrFit,
            Nat.mod_eq_of_lt hstepLt]
        rw [hUge]
        unfold udivremBitsAux at hInv
        by_cases hge : r ≥ d.toNat * 2 ^ b'
        · simp only [hge, decide_true, ↓reduceIte] at hInv
          refine ⟨fun _ => ?_, fun hf => absurd ((decide_eq_true hge).symm.trans hf) (by decide)⟩
          have hSubR : BitVec.ofNat 64 r - BitVec.ofNat 64 (d.toNat * 2 ^ b') =
              BitVec.ofNat 64 (r - d.toNat * 2 ^ b') := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_sub_of_le (by
              rw [BitVec.le_def]; simp [Nat.mod_eq_of_lt hrFit, Nat.mod_eq_of_lt hstepLt]; omega)]
            simp [Nat.mod_eq_of_lt hrFit, Nat.mod_eq_of_lt hstepLt,
              Nat.mod_eq_of_lt (by omega : r - d.toNat * 2 ^ b' < 2 ^ 64)]
          rw [hSubR, hbMod, bv64_or_pow2_eq_add q b' hqDiv hqFit (by omega)]
          have hqAddMod : (q + 2 ^ b') % 2 ^ b' = 0 := by
            rw [Nat.add_mod, hqMod', Nat.mod_self]; simp
          exact hJ1Go (q + 2 ^ b') (r - d.toNat * 2 ^ b') hqAddMod (by omega) (by omega) hInv
        · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte] at hInv
          refine ⟨fun ht => absurd ((decide_eq_false hge).symm.trans ht) (by decide), fun _ => ?_⟩
          exact hJ1Go q r hqMod' (by omega) (by omega) hInv)

#assert_std3 asym_udivrem_bits_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki
