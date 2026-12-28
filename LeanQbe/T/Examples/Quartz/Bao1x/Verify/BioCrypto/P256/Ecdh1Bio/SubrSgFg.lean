/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio.SubrDivsteps
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# `sg_update_fg` (`0xb54`) & `sg_fg_68_32` (`0x3a8`) CT Specs (`Ecdh1Bio.SubrSgFg`)

1. Signed 9-word two's-complement value `evalWords32Int` and exact 32-bit signed-unsigned
   (`MULHSU`) & signed-signed (`MULH`) MAC carry lemmas (shared with `SubrSgDe`).
2. Unified CT correctness proof of `sg_update_fg` (`0xb54..0xbec`) covering BOTH disjoint
   (`dst = f_new = 104(sp)`) and in-place (`dst = g = 32(sp)`) calls in one loop induction.
3. Tail-call wrapper `sg_fg_68_32` (`0x3a8..0x3ae`) and fast `EcdhPureLeakOk` certificates.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

@[expose] public section

/-! ## 1. Signed Multi-Word Value & Exact `MULHSU` / `MULH` Carry Lemmas -/

/-- Exact signed two's-complement integer value of a non-empty little-endian 32-bit word list
(top limb interpreted as signed `Int32`, all lower limbs unsigned `UInt32`). -/
noncomputable def evalWords32Int : List (BitVec 32) → Int
  | [] => 0
  | [w] => w.toInt
  | w :: rest => (w.toNat : Int) + 2 ^ 32 * evalWords32Int rest

theorem evalWords32Int_snoc_zero (xs : List (BitVec 32)) :
    evalWords32Int (xs ++ [0#32]) = (evalWords32 xs : Int) := by
  induction xs with
  | nil => rfl
  | cons w rest ih =>
    cases rest with
    | nil =>
      change (w.toNat : Int) + 2 ^ 32 * (0#32 : BitVec 32).toInt =
        ((w.toNat + 2 ^ 32 * 0 : Nat) : Int)
      simp
    | cons w2 rest2 =>
      change (w.toNat : Int) + 2 ^ 32 * evalWords32Int ((w2 :: rest2) ++ [0#32]) =
        ((w.toNat + 2 ^ 32 * evalWords32 (w2 :: rest2) : Nat) : Int)
      rw [ih]
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
      rfl

theorem evalWords32Int_p256Words9 : evalWords32Int p256Words9 = (p256 : Int) := by
  decide

theorem evalWords32Int_mod_pow32 (w : BitVec 32) (rest : List (BitVec 32)) (h : rest ≠ []) :
    BitVec.ofInt 32 (evalWords32Int (w :: rest)) = w := by
  cases rest with
  | nil => exact absurd rfl h
  | cons w2 rest2 =>
    change BitVec.ofInt 32 ((w.toNat : Int) + 2 ^ 32 * evalWords32Int (w2 :: rest2)) = w
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt]
    have hw := w.isLt
    have hmul : ((w.toNat : Int) + 2 ^ 32 * evalWords32Int (w2 :: rest2)) % ((2 ^ 32 : Nat) : Int) =
        (w.toNat : Int) := by
      have h2 : ((2 ^ 32 : Nat) : Int) = 2 ^ 32 := by decide
      rw [h2, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hmul]
    exact Int.toNat_natCast w.toNat

theorem evalWords32Int_top_signBit {ws : List (BitVec 32)} (h9 : ws.length = 9) :
    (ws[8]'(by omega)).ushiftRight 31 = if evalWords32Int ws < 0 then 1#32 else 0#32 := by
  match ws, h9 with
  | [w0, w1, w2, w3, w4, w5, w6, w7, w8], _ =>
    dsimp only [List.getElem_cons_succ, List.getElem_cons_zero, evalWords32Int]
    have h0 := w0.isLt
    have h1 := w1.isLt
    have h2 := w2.isLt
    have h3 := w3.isLt
    have h4 := w4.isLt
    have h5 := w5.isLt
    have h6 := w6.isLt
    have h7 := w7.isLt
    have h8 := w8.isLt
    have hmsb : w8.ushiftRight 31 = if w8.toInt < 0 then 1#32 else 0#32 := by
      rw [BitVec.toInt_eq_toNat_cond]
      apply BitVec.eq_of_toNat_eq
      change (w8 >>> 31).toNat = _
      rw [BitVec.toNat_ushiftRight]
      split
      · simp only [show ¬((w8.toNat : Int) < 0) by omega, ↓reduceIte]
        rw [Nat.shiftRight_eq_div_pow]
        have : w8.toNat < 2 ^ 31 := by omega
        exact Nat.div_eq_of_lt this
      · simp only [show (w8.toNat : Int) - ((2 ^ 32 : Nat) : Int) < 0 by omega, ↓reduceIte]
        rw [Nat.shiftRight_eq_div_pow]
        change w8.toNat / 2 ^ 31 = 1
        omega
    rw [hmsb]
    have hiff : w8.toInt < 0 ↔
        (w0.toNat : Int) + 2 ^ 32 * ((w1.toNat : Int) + 2 ^ 32 * ((w2.toNat : Int) +
        2 ^ 32 * ((w3.toNat : Int) + 2 ^ 32 * ((w4.toNat : Int) + 2 ^ 32 * ((w5.toNat : Int) +
        2 ^ 32 * ((w6.toNat : Int) + 2 ^ 32 * ((w7.toNat : Int) +
        2 ^ 32 * w8.toInt))))))) < 0 := by omega
    simp only [hiff]
    rfl

private theorem bv64_split_toInt' (p : BitVec 64) :
    p.toInt = ((p.extractLsb' 0 32).toNat : Int) + 2 ^ 32 * (p.extractLsb' 32 32).toInt := by
  have hp := p.isLt
  have hlo : (p.extractLsb' 0 32).toNat = p.toNat % 2 ^ 32 := by
    simp [BitVec.extractLsb']
  have hhi : (p.extractLsb' 32 32).toNat = p.toNat / 2 ^ 32 := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, hlo, hhi]
  split <;> split <;> omega

private theorem bv32_signExtend64_mod32' (x : BitVec 32) :
    (x.signExtend 64).toNat % 2 ^ 32 = x.toNat := by
  have := x.isLt
  rw [BitVec.toNat_signExtend, BitVec.toNat_setWidth]
  cases x.msb <;> simp <;> omega

theorem bv32_mulhsu_exact_pub (a b : BitVec 32) :
    a.toInt * (b.toNat : Int) = ((a * b).toNat : Int) + 2 ^ 32 * (rvMulhsu a b).toInt := by
  let p : BitVec 64 := a.signExtend 64 * b.zeroExtend 64
  have hlo : p.extractLsb' 0 32 = a * b := by
    apply BitVec.eq_of_toNat_eq
    change ((a.signExtend 64).toNat * (b.setWidth 64).toNat % 2 ^ 64) % 2 ^ 32 =
      a.toNat * b.toNat % 2 ^ 32
    have h64 : 2 ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
    have hb : (b.setWidth 64).toNat = b.toNat := by
      rw [BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide))
    rw [h64, Nat.mod_mul_right_mod, Nat.mul_mod, bv32_signExtend64_mod32', hb,
      Nat.mod_eq_of_lt b.isLt]
  have hpInt : p.toInt = a.toInt * (b.toNat : Int) := by
    have ha : -2 ^ 31 ≤ a.toInt ∧ a.toInt < 2 ^ 31 := by
      rw [BitVec.toInt_eq_toNat_cond]
      have := a.isLt
      split <;> omega
    have hb : 0 ≤ (b.toNat : Int) ∧ (b.toNat : Int) < 2 ^ 32 :=
      ⟨Int.natCast_nonneg _, by have := b.isLt; omega⟩
    have hloB : -2 ^ 63 ≤ a.toInt * (b.toNat : Int) := by
      have h1 := Int.mul_le_mul_of_nonneg_right ha.1 hb.1
      omega
    have hhiB : a.toInt * (b.toNat : Int) < 2 ^ 33 * 2 ^ 30 := by
      have h1 := Int.mul_le_mul_of_nonneg_right (show a.toInt ≤ 2 ^ 31 - 1 by omega) hb.1
      omega
    have hse : (a.signExtend 64).toInt = a.toInt := by
      rw [BitVec.toInt_signExtend]
      simp only [Nat.min_eq_right (by decide : 32 ≤ 64), Int.bmod_def]
      omega
    have hze : (b.zeroExtend 64).toInt = (b.toNat : Int) := by
      change (b.setWidth 64).toInt = (b.toNat : Int)
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide : 2 ^ 32 < 2 ^ 64))]
      have := b.isLt
      omega
    rw [show p.toInt = ((a.signExtend 64).toInt * (b.zeroExtend 64).toInt).bmod (2 ^ 64) from
      BitVec.toInt_mul _ _, hse, hze, Int.bmod_def]
    omega
  have hs := bv64_split_toInt' p
  rw [hpInt, hlo] at hs
  exact hs

theorem bv32_mulh_exact_pub (a b : BitVec 32) (hno : a.toInt * b.toInt < 2 ^ 63) :
    a.toInt * b.toInt = ((a * b).toNat : Int) + 2 ^ 32 * (rvMulh a b).toInt := by
  let p : BitVec 64 := a.signExtend 64 * b.signExtend 64
  have hlo : p.extractLsb' 0 32 = a * b := by
    apply BitVec.eq_of_toNat_eq
    change ((a.signExtend 64).toNat * (b.signExtend 64).toNat % 2 ^ 64) % 2 ^ 32 =
      a.toNat * b.toNat % 2 ^ 32
    have h64 : 2 ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
    rw [h64, Nat.mod_mul_right_mod, Nat.mul_mod, bv32_signExtend64_mod32',
      bv32_signExtend64_mod32']
  have hpInt : p.toInt = a.toInt * b.toInt := by
    have ha : -2 ^ 31 ≤ a.toInt ∧ a.toInt < 2 ^ 31 := by
      rw [BitVec.toInt_eq_toNat_cond]
      have := a.isLt
      split <;> omega
    have hb : -2 ^ 31 ≤ b.toInt ∧ b.toInt < 2 ^ 31 := by
      rw [BitVec.toInt_eq_toNat_cond]
      have := b.isLt
      split <;> omega
    have hloB : -(2 ^ 62 : Int) ≤ a.toInt * b.toInt := by
      have habs : (a.toInt * b.toInt).natAbs ≤ 2 ^ 62 := by
        rw [Int.natAbs_mul]
        have : a.toInt.natAbs ≤ 2 ^ 31 := by omega
        have : b.toInt.natAbs ≤ 2 ^ 31 := by omega
        exact Nat.le_trans (Nat.mul_le_mul ‹_› ‹_›) (by decide)
      omega
    have hse : ∀ x : BitVec 32, (x.signExtend 64).toInt = x.toInt := fun x => by
      have hx : -2 ^ 31 ≤ x.toInt ∧ x.toInt < 2 ^ 31 := by
        rw [BitVec.toInt_eq_toNat_cond]
        have := x.isLt
        split <;> omega
      rw [BitVec.toInt_signExtend]
      simp only [Nat.min_eq_right (by decide : 32 ≤ 64), Int.bmod_def]
      omega
    rw [show p.toInt = ((a.signExtend 64).toInt * (b.signExtend 64).toInt).bmod (2 ^ 64) from
      BitVec.toInt_mul _ _, hse a, hse b, Int.bmod_def]
    omega
  have hs := bv64_split_toInt' p
  rw [hpInt, hlo] at hs
  exact hs

theorem bv32_sshiftRight_31_toInt (x : BitVec 32) :
    (x.sshiftRight 31).toInt = if x.toInt < 0 then -1 else 0 := by
  have hx := x.isLt
  rw [BitVec.toInt_sshiftRight, BitVec.toInt_eq_toNat_cond]
  split
  · simp only [show ¬((x.toNat : Int) < 0) by omega, ↓reduceIte]
    rw [Int.shiftRight_eq_div_pow]
    exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  · simp only [show (x.toNat : Int) - ((2 ^ 32 : Nat) : Int) < 0 by omega, ↓reduceIte]
    rw [Int.shiftRight_eq_div_pow]
    have h2 : ((2 ^ 32 : Nat) : Int) = 2 ^ 32 := by decide
    rw [h2]
    omega

theorem bv32_toInt_add_of_bounds {a b : BitVec 32}
    (hlo : -(2 ^ 31 : Int) ≤ a.toInt + b.toInt) (hhi : a.toInt + b.toInt < 2 ^ 31) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [BitVec.toInt_add, Int.bmod_def]
  omega

theorem bv32_mac2_init_exact {s0 s1 a3 a4 : BitVec 32}
    (huv : s0.toInt.natAbs + s1.toInt.natAbs ≤ 2 ^ 30) :
    let p0 := s0 * a3
    let p1 := s1 * a4
    let lo := p0 + p1
    let c := cond (lo.ult p1) 1#32 0#32
    let hi := rvMulhsu s0 a3 + rvMulhsu s1 a4 + c
    (lo.toNat : Int) + 2 ^ 32 * hi.toInt =
      s0.toInt * (a3.toNat : Int) + s1.toInt * (a4.toNat : Int) ∧
    hi.toInt.natAbs ≤ 2 ^ 30 := by
  dsimp only
  have hm0 := bv32_mulhsu_exact_pub s0 a3
  have hm1 := bv32_mulhsu_exact_pub s1 a4
  have ⟨hc, hcb⟩ := bv32_add_carry_nat (s0 * a3) (s1 * a4)
  have hhi0 : (rvMulhsu s0 a3).toInt.natAbs ≤ s0.toInt.natAbs := by
    have := a3.isLt
    have := (s0 * a3).isLt
    have hmul : (s0.toInt * (a3.toNat : Int)).natAbs ≤ s0.toInt.natAbs * (2 ^ 32 - 1) := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  have hhi1 : (rvMulhsu s1 a4).toInt.natAbs ≤ s1.toInt.natAbs := by
    have := a4.isLt
    have := (s1 * a4).isLt
    have hmul : (s1.toInt * (a4.toNat : Int)).natAbs ≤ s1.toInt.natAbs * (2 ^ 32 - 1) := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  have hcInt : (cond ((s0 * a3 + s1 * a4).ult (s1 * a4)) 1#32 0#32).toInt =
      ((cond ((s0 * a3 + s1 * a4).ult (s1 * a4)) 1#32 0#32).toNat : Int) := by
    cases ((s0 * a3 + s1 * a4).ult (s1 * a4)) <;> decide
  have hsum1 : (rvMulhsu s0 a3 + rvMulhsu s1 a4).toInt =
      (rvMulhsu s0 a3).toInt + (rvMulhsu s1 a4).toInt :=
    bv32_toInt_add_of_bounds (by omega) (by omega)
  have hsum2 : (rvMulhsu s0 a3 + rvMulhsu s1 a4 +
      cond ((s0 * a3 + s1 * a4).ult (s1 * a4)) 1#32 0#32).toInt =
      (rvMulhsu s0 a3).toInt + (rvMulhsu s1 a4).toInt +
      ((cond ((s0 * a3 + s1 * a4).ult (s1 * a4)) 1#32 0#32).toNat : Int) := by
    rw [bv32_toInt_add_of_bounds (by rw [hsum1, hcInt]; omega) (by rw [hsum1, hcInt]; omega),
      hsum1, hcInt]
  have hEq : ((s0 * a3 + s1 * a4).toNat : Int) +
      2 ^ 32 * (rvMulhsu s0 a3 + rvMulhsu s1 a4 +
        cond ((s0 * a3 + s1 * a4).ult (s1 * a4)) 1#32 0#32).toInt =
      s0.toInt * (a3.toNat : Int) + s1.toInt * (a4.toNat : Int) := by
    rw [hsum2]
    omega
  refine ⟨hEq, ?_⟩
  have ha3 := a3.isLt
  have ha4 := a4.isLt
  have hlo := (s0 * a3 + s1 * a4).isLt
  have hprod : (s0.toInt * (a3.toNat : Int) + s1.toInt * (a4.toNat : Int)).natAbs ≤
      2 ^ 30 * (2 ^ 32 - 1) := by
    have h1 : (s0.toInt * (a3.toNat : Int)).natAbs ≤ s0.toInt.natAbs * (2 ^ 32 - 1) := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul_left _ (by omega)
    have h2 : (s1.toInt * (a4.toNat : Int)).natAbs ≤ s1.toInt.natAbs * (2 ^ 32 - 1) := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul_left _ (by omega)
    have h3 := Nat.mul_le_mul_right (2 ^ 32 - 1) huv
    rw [Nat.add_mul] at h3
    omega
  omega

theorem bv32_mac2_step_exact {s0 s1 a3 a4 t0 : BitVec 32}
    (huv : s0.toInt.natAbs + s1.toInt.natAbs ≤ 2 ^ 30) (ht0 : t0.toInt.natAbs ≤ 2 ^ 30) :
    let p := s0 * a3 + s1 * a4
    let c1 := cond (p.ult (s1 * a4)) 1#32 0#32
    let lo := p + t0
    let c2 := cond (lo.ult t0) 1#32 0#32
    let hi := t0.sshiftRight 31 + (rvMulhsu s0 a3 + rvMulhsu s1 a4) + c1 + c2
    (lo.toNat : Int) + 2 ^ 32 * hi.toInt =
      s0.toInt * (a3.toNat : Int) + s1.toInt * (a4.toNat : Int) + t0.toInt ∧
    hi.toInt.natAbs ≤ 2 ^ 30 := by
  dsimp only
  have hm0 := bv32_mulhsu_exact_pub s0 a3
  have hm1 := bv32_mulhsu_exact_pub s1 a4
  have ⟨hc1, hcb1⟩ := bv32_add_carry_nat (s0 * a3) (s1 * a4)
  have ⟨hc2, hcb2⟩ := bv32_add_carry_nat (s0 * a3 + s1 * a4) t0
  have hsign := bv32_sshiftRight_31_toInt t0
  have ht0Split : (t0.toNat : Int) + 2 ^ 32 * (t0.sshiftRight 31).toInt = t0.toInt := by
    rw [hsign, BitVec.toInt_eq_toNat_cond]
    have := t0.isLt
    split <;> simp <;> omega
  have hhi0 : (rvMulhsu s0 a3).toInt.natAbs ≤ s0.toInt.natAbs := by
    have := a3.isLt
    have := (s0 * a3).isLt
    have hmul : (s0.toInt * (a3.toNat : Int)).natAbs ≤ s0.toInt.natAbs * (2 ^ 32 - 1) := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  have hhi1 : (rvMulhsu s1 a4).toInt.natAbs ≤ s1.toInt.natAbs := by
    have := a4.isLt
    have := (s1 * a4).isLt
    have hmul : (s1.toInt * (a4.toNat : Int)).natAbs ≤ s1.toInt.natAbs * (2 ^ 32 - 1) := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  have hc1Int : (cond ((s0 * a3 + s1 * a4).ult (s1 * a4)) 1#32 0#32).toInt =
      ((cond ((s0 * a3 + s1 * a4).ult (s1 * a4)) 1#32 0#32).toNat : Int) := by
    cases ((s0 * a3 + s1 * a4).ult (s1 * a4)) <;> decide
  have hc2Int : (cond ((s0 * a3 + s1 * a4 + t0).ult t0) 1#32 0#32).toInt =
      ((cond ((s0 * a3 + s1 * a4 + t0).ult t0) 1#32 0#32).toNat : Int) := by
    cases ((s0 * a3 + s1 * a4 + t0).ult t0) <;> decide
  have hsA : (rvMulhsu s0 a3 + rvMulhsu s1 a4).toInt =
      (rvMulhsu s0 a3).toInt + (rvMulhsu s1 a4).toInt :=
    bv32_toInt_add_of_bounds (by omega) (by omega)
  have hsB : (t0.sshiftRight 31 + (rvMulhsu s0 a3 + rvMulhsu s1 a4)).toInt =
      (t0.sshiftRight 31).toInt + (rvMulhsu s0 a3).toInt + (rvMulhsu s1 a4).toInt := by
    rw [bv32_toInt_add_of_bounds (by rw [hsA, hsign]; split <;> omega)
      (by rw [hsA, hsign]; split <;> omega), hsA, Int.add_assoc]
  have hsC : (t0.sshiftRight 31 + (rvMulhsu s0 a3 + rvMulhsu s1 a4) +
      cond ((s0 * a3 + s1 * a4).ult (s1 * a4)) 1#32 0#32).toInt =
      (t0.sshiftRight 31).toInt + (rvMulhsu s0 a3).toInt + (rvMulhsu s1 a4).toInt +
      ((cond ((s0 * a3 + s1 * a4).ult (s1 * a4)) 1#32 0#32).toNat : Int) := by
    rw [bv32_toInt_add_of_bounds (by rw [hsB, hc1Int, hsign]; split <;> omega)
      (by rw [hsB, hc1Int, hsign]; split <;> omega), hsB, hc1Int]
  have hsD : (t0.sshiftRight 31 + (rvMulhsu s0 a3 + rvMulhsu s1 a4) +
      cond ((s0 * a3 + s1 * a4).ult (s1 * a4)) 1#32 0#32 +
      cond ((s0 * a3 + s1 * a4 + t0).ult t0) 1#32 0#32).toInt =
      (t0.sshiftRight 31).toInt + (rvMulhsu s0 a3).toInt + (rvMulhsu s1 a4).toInt +
      ((cond ((s0 * a3 + s1 * a4).ult (s1 * a4)) 1#32 0#32).toNat : Int) +
      ((cond ((s0 * a3 + s1 * a4 + t0).ult t0) 1#32 0#32).toNat : Int) := by
    rw [bv32_toInt_add_of_bounds (by rw [hsC, hc2Int, hsign]; split <;> omega)
      (by rw [hsC, hc2Int, hsign]; split <;> omega), hsC, hc2Int]
  have hEq : ((s0 * a3 + s1 * a4 + t0).toNat : Int) +
      2 ^ 32 * (t0.sshiftRight 31 + (rvMulhsu s0 a3 + rvMulhsu s1 a4) +
        cond ((s0 * a3 + s1 * a4).ult (s1 * a4)) 1#32 0#32 +
        cond ((s0 * a3 + s1 * a4 + t0).ult t0) 1#32 0#32).toInt =
      s0.toInt * (a3.toNat : Int) + s1.toInt * (a4.toNat : Int) + t0.toInt := by
    rw [hsD]
    omega
  refine ⟨hEq, ?_⟩
  have hlo := (s0 * a3 + s1 * a4 + t0).isLt
  have hprod : (s0.toInt * (a3.toNat : Int) + s1.toInt * (a4.toNat : Int)).natAbs ≤
      2 ^ 30 * (2 ^ 32 - 1) := by
    have h1 : (s0.toInt * (a3.toNat : Int)).natAbs ≤ s0.toInt.natAbs * (2 ^ 32 - 1) := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      have := a3.isLt
      exact Nat.mul_le_mul_left _ (by omega)
    have h2 : (s1.toInt * (a4.toNat : Int)).natAbs ≤ s1.toInt.natAbs * (2 ^ 32 - 1) := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      have := a4.isLt
      exact Nat.mul_le_mul_left _ (by omega)
    have h3 := Nat.mul_le_mul_right (2 ^ 32 - 1) huv
    rw [Nat.add_mul] at h3
    omega
  omega

theorem bv32_mac2_last_exact {s0 s1 a3 a4 t0 : BitVec 32}
    (huv : s0.toInt.natAbs + s1.toInt.natAbs ≤ 2 ^ 30)
    (ha3 : a3.toInt.natAbs ≤ 2 ^ 28) (ha4 : a4.toInt.natAbs ≤ 2 ^ 28)
    (_ht0 : t0.toInt.natAbs ≤ 2 ^ 30) :
    let p := s0 * a3 + s1 * a4
    let c1 := cond (p.ult (s1 * a4)) 1#32 0#32
    let lo := p + t0
    let c2 := cond (lo.ult t0) 1#32 0#32
    let hi := t0.sshiftRight 31 + (rvMulh s0 a3 + rvMulh s1 a4) + c1 + c2
    (lo.toNat : Int) + 2 ^ 32 * hi.toInt =
      s0.toInt * a3.toInt + s1.toInt * a4.toInt + t0.toInt ∧
    hi.toInt.natAbs ≤ 2 ^ 28 := by
  dsimp only
  have hp0 : (s0.toInt * a3.toInt).natAbs ≤ 2 ^ 30 * 2 ^ 28 := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (by omega) ha3
  have hp1 : (s1.toInt * a4.toInt).natAbs ≤ 2 ^ 30 * 2 ^ 28 := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (by omega) ha4
  have hm0 := bv32_mulh_exact_pub s0 a3 (by omega)
  have hm1 := bv32_mulh_exact_pub s1 a4 (by omega)
  have ⟨hc1, hcb1⟩ := bv32_add_carry_nat (s0 * a3) (s1 * a4)
  have ⟨hc2, hcb2⟩ := bv32_add_carry_nat (s0 * a3 + s1 * a4) t0
  have hsign := bv32_sshiftRight_31_toInt t0
  have ht0Split : (t0.toNat : Int) + 2 ^ 32 * (t0.sshiftRight 31).toInt = t0.toInt := by
    rw [hsign, BitVec.toInt_eq_toNat_cond]
    have := t0.isLt
    split <;> simp <;> omega
  have hhi0 : (rvMulh s0 a3).toInt.natAbs ≤ 2 ^ 27 := by
    have := (s0 * a3).isLt
    omega
  have hhi1 : (rvMulh s1 a4).toInt.natAbs ≤ 2 ^ 27 := by
    have := (s1 * a4).isLt
    omega
  have hc1Int : (cond ((s0 * a3 + s1 * a4).ult (s1 * a4)) 1#32 0#32).toInt =
      ((cond ((s0 * a3 + s1 * a4).ult (s1 * a4)) 1#32 0#32).toNat : Int) := by
    cases ((s0 * a3 + s1 * a4).ult (s1 * a4)) <;> decide
  have hc2Int : (cond ((s0 * a3 + s1 * a4 + t0).ult t0) 1#32 0#32).toInt =
      ((cond ((s0 * a3 + s1 * a4 + t0).ult t0) 1#32 0#32).toNat : Int) := by
    cases ((s0 * a3 + s1 * a4 + t0).ult t0) <;> decide
  have hsA : (rvMulh s0 a3 + rvMulh s1 a4).toInt = (rvMulh s0 a3).toInt + (rvMulh s1 a4).toInt :=
    bv32_toInt_add_of_bounds (by omega) (by omega)
  have hsB : (t0.sshiftRight 31 + (rvMulh s0 a3 + rvMulh s1 a4)).toInt =
      (t0.sshiftRight 31).toInt + (rvMulh s0 a3).toInt + (rvMulh s1 a4).toInt := by
    rw [bv32_toInt_add_of_bounds (by rw [hsA, hsign]; split <;> omega)
      (by rw [hsA, hsign]; split <;> omega), hsA, Int.add_assoc]
  have hsC : (t0.sshiftRight 31 + (rvMulh s0 a3 + rvMulh s1 a4) +
      cond ((s0 * a3 + s1 * a4).ult (s1 * a4)) 1#32 0#32).toInt =
      (t0.sshiftRight 31).toInt + (rvMulh s0 a3).toInt + (rvMulh s1 a4).toInt +
      ((cond ((s0 * a3 + s1 * a4).ult (s1 * a4)) 1#32 0#32).toNat : Int) := by
    rw [bv32_toInt_add_of_bounds (by rw [hsB, hc1Int, hsign]; split <;> omega)
      (by rw [hsB, hc1Int, hsign]; split <;> omega), hsB, hc1Int]
  have hsD : (t0.sshiftRight 31 + (rvMulh s0 a3 + rvMulh s1 a4) +
      cond ((s0 * a3 + s1 * a4).ult (s1 * a4)) 1#32 0#32 +
      cond ((s0 * a3 + s1 * a4 + t0).ult t0) 1#32 0#32).toInt =
      (t0.sshiftRight 31).toInt + (rvMulh s0 a3).toInt + (rvMulh s1 a4).toInt +
      ((cond ((s0 * a3 + s1 * a4).ult (s1 * a4)) 1#32 0#32).toNat : Int) +
      ((cond ((s0 * a3 + s1 * a4 + t0).ult t0) 1#32 0#32).toNat : Int) := by
    rw [bv32_toInt_add_of_bounds (by rw [hsC, hc2Int, hsign]; split <;> omega)
      (by rw [hsC, hc2Int, hsign]; split <;> omega), hsC, hc2Int]
  have hEq : ((s0 * a3 + s1 * a4 + t0).toNat : Int) +
      2 ^ 32 * (t0.sshiftRight 31 + (rvMulh s0 a3 + rvMulh s1 a4) +
        cond ((s0 * a3 + s1 * a4).ult (s1 * a4)) 1#32 0#32 +
        cond ((s0 * a3 + s1 * a4 + t0).ult t0) 1#32 0#32).toInt =
      s0.toInt * a3.toInt + s1.toInt * a4.toInt + t0.toInt := by
    rw [hsD]
    omega
  refine ⟨hEq, ?_⟩
  have hlo := (s0 * a3 + s1 * a4 + t0).isLt
  omega

private theorem bv32_shift30_word (prev cur : BitVec 32) :
    (((prev.ushiftRight 16).ushiftRight 14) ||| (cur <<< 2)).toNat =
      prev.toNat / 2 ^ 30 + 4 * (cur.toNat % 2 ^ 30) := by
  have h16 : ((prev.ushiftRight 16).ushiftRight 14).toNat = prev.toNat / 2 ^ 30 := by
    change ((prev >>> 16) >>> 14).toNat = prev.toNat / 2 ^ 30
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have := prev.isLt; omega
  have h2 : (cur <<< 2).toNat = (cur.toNat % 2 ^ 30) * 4 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have := cur.isLt; omega
  have hadd : ((prev.ushiftRight 16).ushiftRight 14) ||| (cur <<< 2) =
      ((prev.ushiftRight 16).ushiftRight 14) + (cur <<< 2) := by
    have hz : ((prev.ushiftRight 16).ushiftRight 14) &&& (cur <<< 2) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
      by_cases h2k : k < 2
      · simp [h2k]
      · simp only [h2k, decide_false, Bool.not_false, Bool.and_eq_false_iff]
        left
        change ((prev >>> 16) >>> 14).getLsbD k = false
        rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight]
        exact BitVec.getLsbD_of_ge prev (16 + (14 + k)) (by omega)
    exact (BitVec.add_eq_or_of_and_eq_zero _ _ hz).symm
  rw [hadd, BitVec.toNat_add, h16, h2]
  have := prev.isLt; have := cur.isLt
  omega

private theorem bv32_shift30_top {prev hi : BitVec 32} (hhi : hi.toInt.natAbs ≤ 2 ^ 28) :
    (((prev.ushiftRight 16).ushiftRight 14) ||| (hi <<< 2)).toInt =
      (prev.toNat / 2 ^ 30 : Int) + 4 * hi.toInt := by
  have hhi0 := hi.isLt
  have hp := prev.isLt
  have hor : (((prev.ushiftRight 16).ushiftRight 14) ||| (hi <<< 2)).toNat =
      prev.toNat / 2 ^ 30 + 4 * (hi.toNat % 2 ^ 30) := bv32_shift30_word prev hi
  rw [BitVec.toInt_eq_toNat_cond] at hhi ⊢
  rw [BitVec.toInt_eq_toNat_cond, hor]
  split <;> split at hhi <;> omega

/-! ## 2. `sg_update_fg` (`0xb54..0xbec`) CT Spec -/

/-- Init ALU block of `sg_update_fg` (`0xb58..0xb7b`, 36 B). -/
noncomputable def sgFgInitOps : List (Nat × Operation) :=
  [(4, .MUL .t2 .s0 .a3), (4, .MULHSU .gp .s0 .a3), (4, .MUL .a3 .s1 .a4),
   (4, .MULHSU .tp .s1 .a4), (2, .ADD .t2 .t2 .a3), (2, .ADDI .a1 .a1 (.int64 4)),
   (4, .SLTU .a3 .t2 .a3), (2, .ADDI .a2 .a2 (.int64 4)), (2, .ADDI .t1 .t1 (.int64 (-1))),
   (4, .ADD .t0 .gp .tp), (4, .ADD .t0 .t0 .a3)]

/-- Mid-limb high-product ALU ops (`0xb88..0xb93`, 12 B). -/
noncomputable def sgFgMidMulOps : List (Nat × Operation) :=
  [(4, .MULHSU .gp .s0 .a3), (4, .MUL .a3 .s1 .a4), (4, .MULHSU .tp .s1 .a4)]

/-- Top-limb signed high-product ALU ops (`0xbe0..0xbeb`, 12 B). -/
noncomputable def sgFgLastMulOps : List (Nat × Operation) :=
  [(4, .MULH .gp .s0 .a3), (4, .MUL .a3 .s1 .a4), (4, .MULH .tp .s1 .a4)]

/-- Join ALU ops of `sg_update_fg` (`0xb94..0xbbf`, 44 B). -/
noncomputable def sgFgJoinOps : List (Nat × Operation) :=
  [(2, .ADD .a5 .a5 .a3), (2, .ADDI .a1 .a1 (.int64 4)), (4, .SLTU .a3 .a5 .a3),
   (2, .ADD .a5 .a5 .t0), (2, .ADDI .a2 .a2 (.int64 4)), (4, .SLTU .a4 .a5 .t0),
   (4, .SRAI .t0 .t0 31), (2, .ADD .gp .gp .tp), (2, .ADD .t0 .t0 .gp),
   (2, .ADD .t0 .t0 .a3), (2, .ADD .t0 .t0 .a4),
   (4, .SRLI .t2 .t2 16), (4, .SRLI .t2 .t2 14), (4, .SLLI .a3 .a5 2), (4, .OR .t2 .t2 .a3)]

/-- Split `sgFgJoinOps` (15 ops) into 3 fast sub-blocks (`≤ 6` ops each). -/
noncomputable def sgFgJoinOps1 : List (Nat × Operation) :=
  [(2, .ADD .a5 .a5 .a3), (2, .ADDI .a1 .a1 (.int64 4)), (4, .SLTU .a3 .a5 .a3),
   (2, .ADD .a5 .a5 .t0), (2, .ADDI .a2 .a2 (.int64 4)), (4, .SLTU .a4 .a5 .t0)]

noncomputable def sgFgJoinOps2 : List (Nat × Operation) :=
  [(4, .SRAI .t0 .t0 31), (2, .ADD .gp .gp .tp), (2, .ADD .t0 .t0 .gp),
   (2, .ADD .t0 .t0 .a3), (2, .ADD .t0 .t0 .a4)]

noncomputable def sgFgJoinOps3 : List (Nat × Operation) :=
  [(4, .SRLI .t2 .t2 16), (4, .SRLI .t2 .t2 14), (4, .SLLI .a3 .a5 2), (4, .OR .t2 .t2 .a3)]

private theorem sgFg_join_step {d : MachineData 32} {tr : LeakTrace 32}
    {post : MachineStateCT 32 → Prop}
    (hcont : ∀ rf' : RegFile 32, rf' = evalAluOps d.regs sgFgJoinOps →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32) post
        ⟨⟨{ d with regs := rf' }, pcAt 0#32 0xbc0⟩,
          tr ++ aluBlockLeak 0#32 0xb94 sgFgJoinOps⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32) post
      ⟨⟨d, pcAt 0#32 0xb94⟩, tr⟩ := by
  refine ecdh_aluBlock_step (byteLen := 16) sgFgJoinOps1
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine ecdh_aluBlock_step (byteLen := 12) sgFgJoinOps2
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine ecdh_aluBlock_step (byteLen := 16) sgFgJoinOps3
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  have hrf : evalAluOps (evalAluOps (evalAluOps d.regs sgFgJoinOps1) sgFgJoinOps2) sgFgJoinOps3 =
      evalAluOps d.regs sgFgJoinOps := by
    have hsp : sgFgJoinOps = sgFgJoinOps1 ++ sgFgJoinOps2 ++ sgFgJoinOps3 := rfl
    rw [hsp, evalAluOps_append, evalAluOps_append]
  have hlk : tr ++ aluBlockLeak 0#32 0xb94 sgFgJoinOps1 ++
      aluBlockLeak 0#32 (0xb94 + blockByteSize sgFgJoinOps1) sgFgJoinOps2 ++
      aluBlockLeak 0#32 (0xb94 + blockByteSize sgFgJoinOps1 + blockByteSize sgFgJoinOps2)
        sgFgJoinOps3 = tr ++ aluBlockLeak 0#32 0xb94 sgFgJoinOps := by
    dsimp only [sgFgJoinOps, sgFgJoinOps1, sgFgJoinOps2, sgFgJoinOps3, aluBlockLeak, blockByteSize]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hpc : 0xb94 + blockByteSize sgFgJoinOps1 + blockByteSize sgFgJoinOps2 +
      blockByteSize sgFgJoinOps3 = 0xbc0 := rfl
  rw [hrf, hlk, hpc]
  exact hcont _ rfl

/-- Post-store loop increment ALU ops (`0xbc4..0xbcb`, 8 B). -/
noncomputable def sgFgPostOps : List (Nat × Operation) :=
  [(2, .ADD .t2 .x0 .a5), (2, .ADDI .a0 .a0 (.int64 4)), (4, .ADDI .t1 .t1 (.int64 (-1)))]

/-- Epilogue ALU ops of `sg_update_fg` (`0xbd0..0xbdb`, 12 B). -/
noncomputable def sgFgEpiOps : List (Nat × Operation) :=
  [(4, .SRLI .a5 .t2 16), (2, .SRLI .a5 .a5 14), (2, .SLLI .t0 .t0 2), (4, .OR .a5 .a5 .t0)]

/-- Leakage of one iteration `k` (`k = 7..0`, `k = 0` is top signed limb) of `sg_update_fg`. -/
noncomputable def sgFgIterLeak (dstCur fCur gCur : BitVec 32) (isLast : Bool) : LeakTrace 32 :=
  [.fetch 0xb7c#32 2, .load fCur .W32, .fetch 0xb7e#32 2, .load gCur .W32,
   .fetch 0xb80#32 4, .fetch 0xb84#32 4, .branch isLast] ++
  (if isLast then aluBlockLeak 0#32 0xbe0 sgFgLastMulOps ++ [.fetch 0xbec#32 2, .jump]
   else aluBlockLeak 0#32 0xb88 sgFgMidMulOps) ++
  aluBlockLeak 0#32 0xb94 sgFgJoinOps ++
  [.fetch 0xbc0#32 4, .store dstCur .W32] ++
  aluBlockLeak 0#32 0xbc4 sgFgPostOps ++
  [.fetch 0xbcc#32 4, .branch (!isLast)]

/-- Loop leakage of `sg_update_fg` for `n` remaining limbs (`n = 8` down to `1`). -/
noncomputable def sgFgLoopLeak (dstCur fCur gCur : BitVec 32) : Nat → LeakTrace 32
  | 0 => []
  | k + 1 =>
    sgFgIterLeak dstCur fCur gCur (decide (k = 0)) ++
    sgFgLoopLeak (dstCur + 4#32) (fCur + 4#32) (gCur + 4#32) k

/-- Full `CtProfile.bao1x` leakage of `sg_update_fg` (`0xb54..0xbec`). -/
noncomputable def sgUpdateFgLeak (dstPtr fPtr gPtr ra : BitVec 32) : LeakTrace 32 :=
  [.fetch 0xb54#32 2, .load fPtr .W32, .fetch 0xb56#32 2, .load gPtr .W32] ++
  aluBlockLeak 0#32 0xb58 sgFgInitOps ++
  sgFgLoopLeak dstPtr (fPtr + 4#32) (gPtr + 4#32) 8 ++
  aluBlockLeak 0#32 0xbd0 sgFgEpiOps ++
  [.fetch 0xbdc#32 2, .store (dstPtr + 32#32) .W32,
   .fetch 0xbde#32 2, .jalr (ra &&& ~~~1#32)]

private theorem evalAluOps_sgFgInitA (rf : RegFile 32) :
    let rf' := evalAluOps rf
      [(4, .MUL .t2 .s0 .a3), (4, .MULHSU .gp .s0 .a3), (4, .MUL .a3 .s1 .a4),
       (4, .MULHSU .tp .s1 .a4), (2, .ADD .t2 .t2 .a3), (2, .ADDI .a1 .a1 (.int64 4))]
    rf'.get .t2 = rf.get .s0 * rf.get .a3 + rf.get .s1 * rf.get .a4 ∧
    rf'.get .a3 = rf.get .s1 * rf.get .a4 ∧
    rf'.get .gp = rvMulhsu (rf.get .s0) (rf.get .a3) ∧
    rf'.get .tp = rvMulhsu (rf.get .s1) (rf.get .a4) ∧
    rf'.get .a0 = rf.get .a0 ∧ rf'.get .a1 = rf.get .a1 + 4#32 ∧
    rf'.get .a2 = rf.get .a2 ∧ rf'.get .t1 = rf.get .t1 ∧
    rf'.get .s0 = rf.get .s0 ∧ rf'.get .s1 = rf.get .s1 ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra := by
  cases rf
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem evalAluOps_sgFgInitB (rf : RegFile 32) :
    let rf' := evalAluOps rf
      [(4, .SLTU .a3 .t2 .a3), (2, .ADDI .a2 .a2 (.int64 4)), (2, .ADDI .t1 .t1 (.int64 (-1))),
       (4, .ADD .t0 .gp .tp), (4, .ADD .t0 .t0 .a3)]
    rf'.get .t2 = rf.get .t2 ∧
    rf'.get .t0 = rf.get .gp + rf.get .tp + cond ((rf.get .t2).ult (rf.get .a3)) 1#32 0#32 ∧
    rf'.get .a0 = rf.get .a0 ∧ rf'.get .a1 = rf.get .a1 ∧
    rf'.get .a2 = rf.get .a2 + 4#32 ∧
    rf'.get .t1 = rf.get .t1 + (-1 : Int64).toBitVec.setWidth 32 ∧
    rf'.get .s0 = rf.get .s0 ∧ rf'.get .s1 = rf.get .s1 ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra := by
  dsimp only [evalAluOps, evalAluOp32]
  have h4 : BitVec.setWidth 32 (4 : Int64).toBitVec = 4#32 := by decide
  rw [h4]
  simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
    not_false_eq_true, and_self]

private theorem evalAluOps_sgFgInit (rf : RegFile 32) :
    let s0 := rf.get .s0
    let s1 := rf.get .s1
    let a3 := rf.get .a3
    let a4 := rf.get .a4
    let lo := s0 * a3 + s1 * a4
    let c := cond (lo.ult (s1 * a4)) 1#32 0#32
    let hi := rvMulhsu s0 a3 + rvMulhsu s1 a4 + c
    let rf' := evalAluOps rf sgFgInitOps
    rf'.get .t2 = lo ∧ rf'.get .t0 = hi ∧
    rf'.get .a0 = rf.get .a0 ∧ rf'.get .a1 = rf.get .a1 + 4#32 ∧
    rf'.get .a2 = rf.get .a2 + 4#32 ∧
    rf'.get .t1 = rf.get .t1 + (-1 : Int64).toBitVec.setWidth 32 ∧
    rf'.get .s0 = s0 ∧ rf'.get .s1 = s1 ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra := by
  have hsp : sgFgInitOps =
      [(4, .MUL .t2 .s0 .a3), (4, .MULHSU .gp .s0 .a3), (4, .MUL .a3 .s1 .a4),
       (4, .MULHSU .tp .s1 .a4), (2, .ADD .t2 .t2 .a3), (2, .ADDI .a1 .a1 (.int64 4))] ++
      [(4, .SLTU .a3 .t2 .a3), (2, .ADDI .a2 .a2 (.int64 4)), (2, .ADDI .t1 .t1 (.int64 (-1))),
       (4, .ADD .t0 .gp .tp), (4, .ADD .t0 .t0 .a3)] := rfl
  rw [hsp, evalAluOps_append]
  have hA := evalAluOps_sgFgInitA rf
  dsimp only at hA
  have hB := evalAluOps_sgFgInitB (evalAluOps rf
      [(4, .MUL .t2 .s0 .a3), (4, .MULHSU .gp .s0 .a3), (4, .MUL .a3 .s1 .a4),
       (4, .MULHSU .tp .s1 .a4), (2, .ADD .t2 .t2 .a3), (2, .ADDI .a1 .a1 (.int64 4))])
  dsimp only at hB
  exact ⟨hB.1.trans hA.1, by rw [hB.2.1, hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1],
    hB.2.2.1.trans hA.2.2.2.2.1, hB.2.2.2.1.trans hA.2.2.2.2.2.1,
    by rw [hB.2.2.2.2.1, hA.2.2.2.2.2.2.1], by rw [hB.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.1],
    hB.2.2.2.2.2.2.1.trans hA.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.1.trans hA.2.2.2.2.2.2.2.2.2.1,
    hB.2.2.2.2.2.2.2.2.1.trans hA.2.2.2.2.2.2.2.2.2.2.1,
    hB.2.2.2.2.2.2.2.2.2.trans hA.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem evalAluOps_sgFgJoinA (rf : RegFile 32) :
    let p := rf.get .a5 + rf.get .a3
    let lo := p + rf.get .t0
    let rf' := evalAluOps rf
      [(2, .ADD .a5 .a5 .a3), (2, .ADDI .a1 .a1 (.int64 4)), (4, .SLTU .a3 .a5 .a3),
       (2, .ADD .a5 .a5 .t0), (2, .ADDI .a2 .a2 (.int64 4)), (4, .SLTU .a4 .a5 .t0)]
    rf'.get .a5 = lo ∧ rf'.get .a3 = cond (p.ult (rf.get .a3)) 1#32 0#32 ∧
    rf'.get .a4 = cond (lo.ult (rf.get .t0)) 1#32 0#32 ∧
    rf'.get .t0 = rf.get .t0 ∧ rf'.get .t2 = rf.get .t2 ∧
    rf'.get .gp = rf.get .gp ∧ rf'.get .tp = rf.get .tp ∧
    rf'.get .a0 = rf.get .a0 ∧ rf'.get .a1 = rf.get .a1 + 4#32 ∧
    rf'.get .a2 = rf.get .a2 + 4#32 ∧ rf'.get .t1 = rf.get .t1 ∧
    rf'.get .s0 = rf.get .s0 ∧ rf'.get .s1 = rf.get .s1 ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra := by
  cases rf
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem evalAluOps_sgFgJoinB (rf : RegFile 32) :
    let rf' := evalAluOps rf
      [(4, .SRAI .t0 .t0 31), (2, .ADD .gp .gp .tp), (2, .ADD .t0 .t0 .gp),
       (2, .ADD .t0 .t0 .a3), (2, .ADD .t0 .t0 .a4),
       (4, .SRLI .t2 .t2 16), (4, .SRLI .t2 .t2 14), (4, .SLLI .a3 .a5 2), (4, .OR .t2 .t2 .a3)]
    rf'.get .t2 = (((rf.get .t2).ushiftRight 16).ushiftRight 14) ||| (rf.get .a5 <<< 2) ∧
    rf'.get .a5 = rf.get .a5 ∧
    rf'.get .t0 =
      (rf.get .t0).sshiftRight 31 + (rf.get .gp + rf.get .tp) + rf.get .a3 + rf.get .a4 ∧
    rf'.get .a0 = rf.get .a0 ∧ rf'.get .a1 = rf.get .a1 ∧
    rf'.get .a2 = rf.get .a2 ∧ rf'.get .t1 = rf.get .t1 ∧
    rf'.get .s0 = rf.get .s0 ∧ rf'.get .s1 = rf.get .s1 ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra := by
  cases rf
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem evalAluOps_sgFgMulPart (isLast : Bool) (rf : RegFile 32) :
    let rf1 := evalAluOps (evalAluOps rf [(4, .MUL .a5 .s0 .a3)])
      (if isLast then sgFgLastMulOps else sgFgMidMulOps)
    rf1.get .a5 = rf.get .s0 * rf.get .a3 ∧
    rf1.get .a3 = rf.get .s1 * rf.get .a4 ∧
    rf1.get .gp = (if isLast then rvMulh (rf.get .s0) (rf.get .a3)
                   else rvMulhsu (rf.get .s0) (rf.get .a3)) ∧
    rf1.get .tp = (if isLast then rvMulh (rf.get .s1) (rf.get .a4)
                   else rvMulhsu (rf.get .s1) (rf.get .a4)) ∧
    rf1.get .t0 = rf.get .t0 ∧ rf1.get .t2 = rf.get .t2 ∧
    rf1.get .a0 = rf.get .a0 ∧ rf1.get .a1 = rf.get .a1 ∧
    rf1.get .a2 = rf.get .a2 ∧ rf1.get .t1 = rf.get .t1 ∧
    rf1.get .s0 = rf.get .s0 ∧ rf1.get .s1 = rf.get .s1 ∧
    rf1.get .sp = rf.get .sp ∧ rf1.get .ra = rf.get .ra := by
  cases isLast <;>
    (cases rf; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

private theorem evalAluOps_sgFgBody (isLast : Bool) (rf : RegFile 32) :
    let s0 := rf.get .s0
    let s1 := rf.get .s1
    let a3 := rf.get .a3
    let a4 := rf.get .a4
    let t0 := rf.get .t0
    let t2 := rf.get .t2
    let p := s0 * a3 + s1 * a4
    let c1 := cond (p.ult (s1 * a4)) 1#32 0#32
    let lo := p + t0
    let c2 := cond (lo.ult t0) 1#32 0#32
    let hi := t0.sshiftRight 31 +
      ((if isLast then rvMulh s0 a3 else rvMulhsu s0 a3) +
       (if isLast then rvMulh s1 a4 else rvMulhsu s1 a4)) + c1 + c2
    let outW := ((t2.ushiftRight 16).ushiftRight 14) ||| (lo <<< 2)
    let rf1 := evalAluOps (evalAluOps (evalAluOps rf [(4, .MUL .a5 .s0 .a3)])
      (if isLast then sgFgLastMulOps else sgFgMidMulOps)) sgFgJoinOps
    rf1.get .t2 = outW ∧ rf1.get .a5 = lo ∧ rf1.get .t0 = hi ∧
    rf1.get .a0 = rf.get .a0 ∧ rf1.get .a1 = rf.get .a1 + 4#32 ∧
    rf1.get .a2 = rf.get .a2 + 4#32 ∧ rf1.get .t1 = rf.get .t1 ∧
    rf1.get .s0 = s0 ∧ rf1.get .s1 = s1 ∧
    rf1.get .sp = rf.get .sp ∧ rf1.get .ra = rf.get .ra := by
  have hsp : sgFgJoinOps =
      [(2, .ADD .a5 .a5 .a3), (2, .ADDI .a1 .a1 (.int64 4)), (4, .SLTU .a3 .a5 .a3),
       (2, .ADD .a5 .a5 .t0), (2, .ADDI .a2 .a2 (.int64 4)), (4, .SLTU .a4 .a5 .t0)] ++
      [(4, .SRAI .t0 .t0 31), (2, .ADD .gp .gp .tp), (2, .ADD .t0 .t0 .gp),
       (2, .ADD .t0 .t0 .a3), (2, .ADD .t0 .t0 .a4),
       (4, .SRLI .t2 .t2 16), (4, .SRLI .t2 .t2 14), (4, .SLLI .a3 .a5 2), (4, .OR .t2 .t2 .a3)] :=
         rfl
  dsimp only
  rw [hsp, evalAluOps_append]
  have hM := evalAluOps_sgFgMulPart isLast rf
  dsimp only at hM
  let r1 := evalAluOps (evalAluOps rf [(4, .MUL .a5 .s0 .a3)])
    (if isLast then sgFgLastMulOps else sgFgMidMulOps)
  have hA := evalAluOps_sgFgJoinA r1
  dsimp only at hA
  have hB := evalAluOps_sgFgJoinB (evalAluOps r1
      [(2, .ADD .a5 .a5 .a3), (2, .ADDI .a1 .a1 (.int64 4)), (4, .SLTU .a3 .a5 .a3),
       (2, .ADD .a5 .a5 .t0), (2, .ADDI .a2 .a2 (.int64 4)), (4, .SLTU .a4 .a5 .t0)])
  dsimp only at hB
  exact ⟨by rw [hB.1, hA.1, hA.2.2.2.2.1, hM.1, hM.2.1, hM.2.2.2.2.1, hM.2.2.2.2.2.1],
    by rw [hB.2.1, hA.1, hM.1, hM.2.1, hM.2.2.2.2.1],
    by rw [hB.2.2.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.2.1, hA.2.2.2.2.2.2.1,
           hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2.1],
    hB.2.2.2.1.trans (hA.2.2.2.2.2.2.2.1.trans hM.2.2.2.2.2.2.1),
    by rw [hB.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.1],
    by rw [hB.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2.1],
    hB.2.2.2.2.2.2.1.trans (hA.2.2.2.2.2.2.2.2.2.2.1.trans hM.2.2.2.2.2.2.2.2.2.1),
    hB.2.2.2.2.2.2.2.1.trans (hA.2.2.2.2.2.2.2.2.2.2.2.1.trans hM.2.2.2.2.2.2.2.2.2.2.1),
    hB.2.2.2.2.2.2.2.2.1.trans (hA.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hM.2.2.2.2.2.2.2.2.2.2.2.1),
    hB.2.2.2.2.2.2.2.2.2.1.trans
      (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hM.2.2.2.2.2.2.2.2.2.2.2.2.1),
    hB.2.2.2.2.2.2.2.2.2.2.trans
      (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hM.2.2.2.2.2.2.2.2.2.2.2.2.2)⟩

private theorem evalAluOps_sgFgPost (rf : RegFile 32) :
    let rf' := evalAluOps rf sgFgPostOps
    rf'.get .t2 = rf.get .a5 ∧ rf'.get .t0 = rf.get .t0 ∧
    rf'.get .a0 = rf.get .a0 + 4#32 ∧ rf'.get .a1 = rf.get .a1 ∧
    rf'.get .a2 = rf.get .a2 ∧
    rf'.get .t1 = rf.get .t1 + (-1 : Int64).toBitVec.setWidth 32 ∧
    rf'.get .s0 = rf.get .s0 ∧ rf'.get .s1 = rf.get .s1 ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra := by
  cases rf
  dsimp only [sgFgPostOps, evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
  rw [BitVec.zero_add]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem evalAluOps_sgFgEpi (rf : RegFile 32) :
    let rf' := evalAluOps rf sgFgEpiOps
    rf'.get .a5 = (((rf.get .t2).ushiftRight 16).ushiftRight 14) ||| (rf.get .t0 <<< 2) ∧
    rf'.get .a0 = rf.get .a0 ∧ rf'.get .s0 = rf.get .s0 ∧ rf'.get .s1 = rf.get .s1 ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra := by
  cases rf
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Unified memory predicate for `sg_update_fg`: handles both disjoint (`inplace = false`) and
in-place (`inplace = true`, `dst = g`, where `gCur = dstCur + 4`) in one loop. -/
noncomputable def sgFgMem (inplace : Bool) (dstCur fCur gCur prevDst : BitVec 32)
    (dstRest fsRest gsRest : List (BitVec 32)) : Mem 32 → Prop :=
  if inplace then
    Eq ((UInt32.ofBitVec prevDst).At dstCur) ⋆
    wordsAt (dstCur + 4#32) gsRest ⋆
    wordsAt fCur fsRest
  else
    Eq ((UInt32.ofBitVec prevDst).At dstCur) ⋆
    wordsAt (dstCur + 4#32) dstRest ⋆
    wordsAt fCur fsRest ⋆
    wordsAt gCur gsRest

/-- Post-loop memory predicate of `sg_update_fg` (`out` written at `dstCur`, `fsRest` preserved,
and `gsRest` preserved in the disjoint case). -/
noncomputable def sgFgMemOut (inplace : Bool) (dstCur fCur gCur : BitVec 32)
    (out fsRest gsRest : List (BitVec 32)) : Mem 32 → Prop :=
  if inplace then
    wordsAt dstCur out ⋆ wordsAt fCur fsRest
  else
    wordsAt dstCur out ⋆ wordsAt fCur fsRest ⋆ wordsAt gCur gsRest

private theorem ecdhImg_decodeAt_slice2 {off : Nat} {ins : Instr}
    (he : off % 2 = 0) (hlt : off + 2 ≤ 3054) (hno4 : ¬(off + 4 ≤ 3054))
    (hlen : (bioSliceHws p256_ecdh_1core off (off + 2)).length = 1)
    (h : decodeHwsAt (bioSliceHws p256_ecdh_1core off (off + 2)) 0 = some (2, ins)) :
    decodeAt ecdhImg off = some (2, ins) := by
  have h1527 : bioRegionsHwLen p256_ecdh_1core.textRegions = 1527 := by decide
  have hsub : SubImageAt ecdhImg
      (bioHalfwordsToBytes (bioSliceHws p256_ecdh_1core off (off + 2))) 0#32
      (BitVec.ofNat 32 off) :=
    subImageAt_bioImage_of_hwSlice he (by rw [h1527]; decide)
      (by rw [hlen, h1527]; omega)
      (by rw [hlen]; unfold bioSliceHws; rw [show (off + 2 - off) / 2 = 1 by omega])
  have hdec := decodeAt_of_hws (off := 0) (by decide) h
  have hsz2 : (bioHalfwordsToBytes (bioSliceHws p256_ecdh_1core off (off + 2))).size = 2 := by
    rw [size_bioHalfwordsToBytes, hlen]
  have hu16 := hsub.readU16LE_eq (off := 0) (by rw [hsz2]; decide)
  have hbase : (BitVec.ofNat 32 off).toNat - (0#32 : BitVec 32).toNat + 0 = off := by
    simp [BitVec.toNat_ofNat]; omega
  rw [hbase] at hu16
  unfold decodeAt at hdec ⊢
  rw [hsz2] at hdec
  rw [ecdhImg_size]
  simp only [show (0 : Nat) + 2 ≤ 2 by decide, show ¬((0 : Nat) + 4 ≤ 2) by decide,
    ↓reduceIte, hlt, hno4, ite_eq_left he] at hdec ⊢
  rw [hu16]
  exact hdec

private theorem sgFg_hdLw1 : decodeAt ecdhImg 0xb7c = some (2, ⟨.LW .a3 ⟨.a1, .int64 0⟩⟩) :=
  ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel)
private theorem sgFg_hdLw2 : decodeAt ecdhImg 0xb7e = some (2, ⟨.LW .a4 ⟨.a2, .int64 0⟩⟩) :=
  ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel)
private theorem sgFg_hdBeq : decodeAt ecdhImg 0xb84 = some (4, ⟨.BEQ .t1 .x0 (.int64 92)⟩) :=
  ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel)
private theorem sgFg_hdJ : decodeAt ecdhImg 0xbec = some (2, ⟨.JAL .x0 (.int64 (-88))⟩) :=
  ecdhImg_decodeAt_slice2 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
private theorem sgFg_hdSw : decodeAt ecdhImg 0xbc0 = some (4, ⟨.SW .t2 ⟨.a0, .int64 0⟩⟩) :=
  ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel)
private theorem sgFg_hdBge : decodeAt ecdhImg 0xbcc = some (4, ⟨.BGE .t1 .x0 (.int64 (-80))⟩) :=
  ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel)
private theorem sgFg_hdSwE : decodeAt ecdhImg 0xbdc = some (2, ⟨.SW .a5 ⟨.a0, .int64 0⟩⟩) :=
  ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel)
private theorem sgFg_hdRet : decodeAt ecdhImg 0xbde = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) :=
  ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel)

private theorem sgFg_loop_spec (inplace : Bool) {s0v s1v : BitVec 32}
    (huv : s0v.toInt.natAbs + s1v.toInt.natAbs ≤ 2 ^ 30) :
    ∀ (k : Nat), k < 8 →
      ∀ (dstCur fCur gCur prevDst t2v t0v : BitVec 32)
        (dstRest fsRest gsRest : List (BitVec 32))
        (d : MachineData 32) (F : Mem 32 → Prop) (tr : LeakTrace 32),
        dstRest.length = k + 1 → (hfLen : fsRest.length = k + 1) → (hgLen : gsRest.length = k + 1) →
        (inplace = true → gCur = dstCur + 4#32) →
        isAligned .W32 dstCur = true → isAligned .W32 fCur = true → isAligned .W32 gCur = true →
        t0v.toInt.natAbs ≤ 2 ^ 30 →
        (fsRest[k]'(by omega)).toInt.natAbs ≤ 2 ^ 28 →
        (gsRest[k]'(by omega)).toInt.natAbs ≤ 2 ^ 28 →
        d.regs.get .a0 = dstCur → d.regs.get .a1 = fCur → d.regs.get .a2 = gCur →
        d.regs.get .t1 = BitVec.ofNat 32 k → d.regs.get .t2 = t2v → d.regs.get .t0 = t0v →
        d.regs.get .s0 = s0v → d.regs.get .s1 = s1v →
        (d.dmem =⋆ sgFgMem inplace dstCur fCur gCur prevDst dstRest fsRest gsRest ⋆ F) →
        Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
          (fun st =>
            st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
            st.ms.data.regs.get .s0 = s0v ∧ st.ms.data.regs.get .s1 = s1v ∧
            st.ms.data.regs.get .sp = d.regs.get .sp ∧ st.ms.data.regs.get .ra = d.regs.get .ra ∧
            (∃ out : List (BitVec 32), out.length = k + 2 ∧
              (2 ^ 30 : Int) * evalWords32Int out =
                (t2v.toNat : Int) - (t2v.toNat % 2 ^ 30 : Int) +
                2 ^ 32 * (t0v.toInt + s0v.toInt * evalWords32Int fsRest +
                  s1v.toInt * evalWords32Int gsRest) ∧
              (st.ms.data.dmem =⋆ sgFgMemOut inplace dstCur fCur gCur out fsRest gsRest ⋆ F)) ∧
            st.leak = tr ++ sgFgLoopLeak dstCur fCur gCur (k + 1) ++
              aluBlockLeak 0#32 0xbd0 sgFgEpiOps ++
              [.fetch 0xbdc#32 2, .store (dstCur + BitVec.ofNat 32 (4 * (k + 1))) .W32,
               .fetch 0xbde#32 2, .jalr ((d.regs.get .ra) &&& ~~~1#32)])
          ⟨⟨d, pcAt 0#32 0xb7c⟩, tr⟩ := by
  have hdLw1 := sgFg_hdLw1; have hdLw2 := sgFg_hdLw2; have hdBeq := sgFg_hdBeq
  have hdJ := sgFg_hdJ; have hdSw := sgFg_hdSw; have hdBge := sgFg_hdBge
  have hdSwE := sgFg_hdSwE; have hdRet := sgFg_hdRet
  have hMulLen : (bioSliceHws p256_ecdh_1core 0xb80 0xb84).length * 2 = 4 := by decide
  have hMulBlk : decodeHwsAluBlock (bioSliceHws p256_ecdh_1core 0xb80 0xb84) 0 1 =
      some [(4, .MUL .a5 .s0 .a3)] := by decide +kernel
  have hMidLen : (bioSliceHws p256_ecdh_1core 0xb88 0xb94).length * 2 = 12 := by decide
  have hMidBlk : decodeHwsAluBlock (bioSliceHws p256_ecdh_1core 0xb88 0xb94) 0
      sgFgMidMulOps.length = some sgFgMidMulOps := by decide +kernel
  have hLastLen : (bioSliceHws p256_ecdh_1core 0xbe0 0xbec).length * 2 = 12 := by decide
  have hLastBlk : decodeHwsAluBlock (bioSliceHws p256_ecdh_1core 0xbe0 0xbec) 0
      sgFgLastMulOps.length = some sgFgLastMulOps := by decide +kernel
  have hPostLen : (bioSliceHws p256_ecdh_1core 0xbc4 0xbcc).length * 2 = 8 := by decide
  have hPostBlk : decodeHwsAluBlock (bioSliceHws p256_ecdh_1core 0xbc4 0xbcc) 0
      sgFgPostOps.length = some sgFgPostOps := by decide +kernel
  have hEpiLen : (bioSliceHws p256_ecdh_1core 0xbd0 0xbdc).length * 2 = 12 := by decide
  have hEpiBlk : decodeHwsAluBlock (bioSliceHws p256_ecdh_1core 0xbd0 0xbdc) 0
      sgFgEpiOps.length = some sgFgEpiOps := by decide +kernel
  intro k
  induction k with
  | zero =>
    intro _ dstCur fCur gCur prevDst t2v t0v dstRest fsRest gsRest d F tr
      hdLen hfLen hgLen hinp hdAl hfAl hgAl ht0B hfB hgB ha0 ha1 ha2 ht1 ht2 ht0 hs0 hs1 hmem
    match dstRest, fsRest, gsRest, hdLen, hfLen, hgLen with
    | [dw], [fw], [gw], _, _, _ =>
      dsimp only [List.getElem_cons_zero] at hfB hgB
      rcases d with ⟨rf, dm, csrs⟩
      dsimp only at ha0 ha1 ha2 ht1 ht2 ht0 hs0 hs1 hmem
      have hlwF : dm =⋆ Eq ((UInt32.ofBitVec fw).At fCur) ⋆
          (if inplace then Eq ((UInt32.ofBitVec prevDst).At dstCur) ⋆
            Eq ((UInt32.ofBitVec gw).At (dstCur + 4#32)) ⋆ Eq ∅ ⋆ Eq ∅ ⋆ F
           else Eq ((UInt32.ofBitVec prevDst).At dstCur) ⋆
            Eq ((UInt32.ofBitVec dw).At (dstCur + 4#32)) ⋆ Eq ∅ ⋆ Eq ∅ ⋆
            Eq ((UInt32.ofBitVec gw).At gCur) ⋆ Eq ∅ ⋆ F) := by
        cases inplace <;>
          (simp only [Bool.false_eq_true, ↓reduceIte, sgFgMem, wordsAt] at hmem ⊢; ecancel)
      refine reloc_lw_off (sz := 2) (off := 0) (rd := .a3) (rs1 := .a1) (v := fw)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide) hdLw1
        (by dsimp only; rw [ha1, BitVec.add_zero]; exact hlwF)
        (by dsimp only; rw [ha1, BitVec.add_zero]; exact hfAl) ?_
      have hlwG : dm =⋆ Eq ((UInt32.ofBitVec gw).At gCur) ⋆
          (if inplace then Eq ((UInt32.ofBitVec prevDst).At dstCur) ⋆
            Eq ((UInt32.ofBitVec fw).At fCur) ⋆ Eq ∅ ⋆ Eq ∅ ⋆ F
           else Eq ((UInt32.ofBitVec prevDst).At dstCur) ⋆
            Eq ((UInt32.ofBitVec dw).At (dstCur + 4#32)) ⋆ Eq ∅ ⋆
            Eq ((UInt32.ofBitVec fw).At fCur) ⋆ Eq ∅ ⋆ Eq ∅ ⋆ F) := by
        cases inplace with
        | true => rw [hinp rfl]; simp only [↓reduceIte, sgFgMem, wordsAt] at hmem ⊢; ecancel
        | false => simp only [Bool.false_eq_true, ↓reduceIte, sgFgMem, wordsAt] at hmem ⊢; ecancel
      refine reloc_lw_off (sz := 2) (off := 0) (rd := .a4) (rs1 := .a2) (v := gw)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide) hdLw2
        (by dsimp only; rw [RegFile.get_set_of_ne _ (by decide), ha2, BitVec.add_zero]; exact hlwG)
        (by dsimp only; rw [RegFile.get_set_of_ne _ (by decide), ha2,
          BitVec.add_zero]; exact hgAl) ?_
      let rf0 := (rf.set .a3 fw).set .a4 gw
      refine ecdh_aluBlock_step (byteLen := 4) [(4, .MUL .a5 .s0 .a3)]
        (by decide) (by decide) hMulLen hMulBlk ?_
      have ht1Eq : (evalAluOps rf0 [(4, .MUL .a5 .s0 .a3)]).get .t1 = 0#32 := by
        dsimp only [evalAluOps, evalAluOp32, rf0]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), ht1]
      have hbeqT : ((evalAluOps rf0 [(4, .MUL .a5 .s0 .a3)]).get .t1 ==
          (evalAluOps rf0 [(4, .MUL .a5 .s0 .a3)]).get .x0) = true := by
        rw [ht1Eq, RegFile.get_x0]
        rfl
      refine reloc_beq_step (off := 0xb84) (sz := 4) (rs1 := .t1) (rs2 := .x0) (delta := 92)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide) hdBeq
        (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) ?_
      dsimp only
      rw [hbeqT]
      simp only [↓reduceIte]
      have hpcBe0 : pcAt 0#32 (((0xb84 : Nat) : Int) + (92 : Int64).toInt).toNat =
          pcAt 0#32 0xbe0 := by unfold pcAt; decide
      rw [hpcBe0]
      refine ecdh_aluBlock_step (byteLen := 12) sgFgLastMulOps
        (by decide) (by decide) hLastLen hLastBlk ?_
      have hpcBec : 0xbe0 + blockByteSize sgFgLastMulOps = 0xbec := rfl
      rw [hpcBec]
      refine reloc_jal_step (off := 0xbec) (sz := 2) (rd := .x0) (delta := -88)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide) hdJ
        (by decide) (by decide) (by decide) ?_
      rw [RegFile.set_x0]
      have hpcB94 : pcAt 0#32 (((0xbec : Nat) : Int) + (-88 : Int64).toInt).toNat =
          pcAt 0#32 0xb94 := by unfold pcAt; decide
      rw [hpcB94]
      refine sgFg_join_step fun rfJ hrfJ => ?_
      have hbd := evalAluOps_sgFgBody true rf0
      dsimp only [rf0] at hrfJ hbd
      simp only [↓reduceIte] at hbd
      rw [← hrfJ] at hbd
      have hrf0 : rf0.get .s0 = s0v ∧ rf0.get .s1 = s1v ∧ rf0.get .a3 = fw ∧
          rf0.get .a4 = gw ∧ rf0.get .t0 = t0v ∧ rf0.get .t2 = t2v ∧
          rf0.get .a0 = dstCur ∧ rf0.get .t1 = 0#32 ∧
          rf0.get .sp = rf.get .sp ∧ rf0.get .ra = rf.get .ra := by
        refine ⟨by
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hs0],
          by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hs1],
          by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)],
          RegFile.get_set_same _ (by decide) _,
          by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), ht0],
          by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), ht2],
          by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), ha0],
          by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), ht1],
          by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)],
          by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]⟩
      have hswPre : dm =⋆ Eq ((UInt32.ofBitVec prevDst).At dstCur) ⋆
          (if inplace then Eq ((UInt32.ofBitVec gw).At (dstCur + 4#32)) ⋆ Eq ∅ ⋆
            Eq ((UInt32.ofBitVec fw).At fCur) ⋆ Eq ∅ ⋆ F
           else Eq ((UInt32.ofBitVec dw).At (dstCur + 4#32)) ⋆ Eq ∅ ⋆
            Eq ((UInt32.ofBitVec fw).At fCur) ⋆ Eq ∅ ⋆
            Eq ((UInt32.ofBitVec gw).At gCur) ⋆ Eq ∅ ⋆ F) := by
        cases inplace <;>
          (simp only [Bool.false_eq_true, ↓reduceIte, sgFgMem, wordsAt] at hmem ⊢; ecancel)
      refine reloc_sw_off (sz := 4) (off := 0) (rs2 := .t2) (rs1 := .a0) (old := prevDst)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide) hdSw
        (by dsimp only; rw [hbd.2.2.2.1, hrf0.2.2.2.2.2.2.1, BitVec.add_zero]; exact hswPre)
        (by dsimp only; rw [hbd.2.2.2.1, hrf0.2.2.2.2.2.2.1, BitVec.add_zero]; exact hdAl)
        fun dm1 hdm1 => ?_
      rw [hbd.2.2.2.1, hrf0.2.2.2.2.2.2.1, BitVec.add_zero] at hdm1
      refine ecdh_aluBlock_step (byteLen := 8) sgFgPostOps
        (by decide) (by decide) hPostLen hPostBlk ?_
      have hpcBcc : 0xbc0 + 4 + blockByteSize sgFgPostOps = 0xbcc := rfl
      rw [hpcBcc]
      have hpo := evalAluOps_sgFgPost rfJ
      have ht1Neg : (evalAluOps rfJ sgFgPostOps).get .t1 = 0xffffffff#32 := by
        rw [hpo.2.2.2.2.2.1, hbd.2.2.2.2.2.2.1, hrf0.2.2.2.2.2.2.2.1]
        decide
      have hbgeF : (!((evalAluOps rfJ sgFgPostOps).get .t1).slt
          ((evalAluOps rfJ sgFgPostOps).get .x0)) = false := by
        rw [ht1Neg, RegFile.get_x0]
        decide
      refine reloc_bge_step (off := 0xbcc) (sz := 4) (rs1 := .t1) (rs2 := .x0) (delta := -80)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide) hdBge
        (fun h => by rw [hbgeF] at h; cases h) (fun h => by rw [hbgeF] at h; cases h)
        (fun h => by rw [hbgeF] at h; cases h) ?_
      dsimp only
      rw [hbgeF]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ecdh_aluBlock_step (byteLen := 12) sgFgEpiOps
        (by decide) (by decide) hEpiLen hEpiBlk ?_
      have hpcBdc : 0xbcc + 4 + blockByteSize sgFgEpiOps = 0xbdc := rfl
      rw [hpcBdc]
      let rfP := evalAluOps rfJ sgFgPostOps
      let rfE := evalAluOps rfP sgFgEpiOps
      have hepi := evalAluOps_sgFgEpi rfP
      have ha0E : rfE.get .a0 = dstCur + 4#32 := by
        rw [hepi.2.1, hpo.2.2.1, hbd.2.2.2.1, hrf0.2.2.2.2.2.2.1]
      have hsw2Pre : dm1 =⋆ Eq ((UInt32.ofBitVec (if inplace then gw else dw)).At (dstCur + 4#32)) ⋆
          (if inplace then Eq ((UInt32.ofBitVec (rfJ.get .t2)).At dstCur) ⋆ Eq ∅ ⋆
            Eq ((UInt32.ofBitVec fw).At fCur) ⋆ Eq ∅ ⋆ F
           else Eq ((UInt32.ofBitVec (rfJ.get .t2)).At dstCur) ⋆ Eq ∅ ⋆
            Eq ((UInt32.ofBitVec fw).At fCur) ⋆ Eq ∅ ⋆
            Eq ((UInt32.ofBitVec gw).At gCur) ⋆ Eq ∅ ⋆ F) := by
        cases inplace <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hdm1 ⊢; ecancel)
      refine reloc_sw_off (sz := 2) (off := 0) (rs2 := .a5) (rs1 := .a0)
        (old := if inplace then gw else dw)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide) hdSwE
        (by dsimp only; rw [ha0E, BitVec.add_zero]; exact hsw2Pre)
        (by dsimp only; rw [ha0E, BitVec.add_zero]; exact isAligned32_add_const hdAl 4 (by decide))
        fun dm2 hdm2 => ?_
      rw [ha0E, BitVec.add_zero] at hdm2
      refine reloc_ret_step (off := 0xbde) (sz := 2)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide) hdRet ?_
      have hraE : rfE.get .ra = rf.get .ra :=
        hepi.2.2.2.2.2.trans (hpo.2.2.2.2.2.2.2.2.2.trans
          (hbd.2.2.2.2.2.2.2.2.2.2.trans hrf0.2.2.2.2.2.2.2.2.2))
      have hspE : rfE.get .sp = rf.get .sp :=
        hepi.2.2.2.2.1.trans (hpo.2.2.2.2.2.2.2.2.1.trans
          (hbd.2.2.2.2.2.2.2.2.2.1.trans hrf0.2.2.2.2.2.2.2.2.1))
      have hs0E : rfE.get .s0 = s0v :=
        hepi.2.2.1.trans (hpo.2.2.2.2.2.2.1.trans (hbd.2.2.2.2.2.2.2.1.trans hrf0.1))
      have hs1E : rfE.get .s1 = s1v :=
        hepi.2.2.2.1.trans (hpo.2.2.2.2.2.2.2.1.trans (hbd.2.2.2.2.2.2.2.2.1.trans hrf0.2.1))
      have hmac := bv32_mac2_last_exact (s0 := s0v) (s1 := s1v) (a3 := fw) (a4 := gw) (t0 := t0v)
        huv hfB hgB ht0B
      have hw0Eq : (rfJ.get .t2).toNat =
          t2v.toNat / 2 ^ 30 + 4 * ((rfJ.get .a5).toNat % 2 ^ 30) := by
        rw [hbd.1, hbd.2.1, hrf0.1, hrf0.2.1, hrf0.2.2.1, hrf0.2.2.2.1, hrf0.2.2.2.2.1,
          hrf0.2.2.2.2.2.1]
        exact bv32_shift30_word t2v _
      have hw1Eq : (rfE.get .a5).toInt =
          ((rfJ.get .a5).toNat / 2 ^ 30 : Int) + 4 * (rfJ.get .t0).toInt := by
        rw [hepi.1, hpo.1, hpo.2.1]
        refine bv32_shift30_top ?_
        rw [hbd.2.2.1, hrf0.1, hrf0.2.1, hrf0.2.2.1, hrf0.2.2.2.1, hrf0.2.2.2.2.1]
        exact hmac.2
      have hloHi : ((rfJ.get .a5).toNat : Int) + 2 ^ 32 * (rfJ.get .t0).toInt =
          s0v.toInt * fw.toInt + s1v.toInt * gw.toInt + t0v.toInt := by
        rw [hbd.2.1, hbd.2.2.1, hrf0.1, hrf0.2.1, hrf0.2.2.1, hrf0.2.2.2.1, hrf0.2.2.2.2.1]
        exact hmac.1
      refine .done _ ⟨by rw [hraE], hs0E, hs1E, hspE, hraE,
        ⟨[rfJ.get .t2, rfE.get .a5], rfl, ?_, ?_⟩, ?_⟩
      · dsimp only [evalWords32Int]
        rw [hw0Eq, hw1Eq]
        have := Nat.div_add_mod t2v.toNat (2 ^ 30)
        have := Nat.div_add_mod (rfJ.get .a5).toNat (2 ^ 30)
        omega
      · cases inplace <;>
          (dsimp only [rfE, rfP] at hdm2 ⊢
           simp only [Bool.false_eq_true, ↓reduceIte, sgFgMemOut, wordsAt] at hdm2 ⊢
           ecancel)
      · dsimp only
        rw [hraE, ha1, RegFile.get_set_of_ne _ (by decide), ha2, ha0E,
          hbd.2.2.2.1, hrf0.2.2.2.2.2.2.1]
        dsimp only [sgFgLoopLeak, sgFgIterLeak]
        simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add,
          BitVec.add_zero]
        rfl
  | succ j ih =>
    intro hlt dstCur fCur gCur prevDst t2v t0v dstRest fsRest gsRest d F tr
      hdLen hfLen hgLen hinp hdAl hfAl hgAl ht0B hfB hgB ha0 ha1 ha2 ht1 ht2 ht0 hs0 hs1 hmem
    match dstRest, fsRest, gsRest, hdLen, hfLen, hgLen with
    | dw :: dr, fw :: fr, gw :: gr, hdr, hfr, hgr =>
      dsimp only [List.getElem_cons_succ] at hfB hgB
      rcases d with ⟨rf, dm, csrs⟩
      dsimp only at ha0 ha1 ha2 ht1 ht2 ht0 hs0 hs1 hmem
      have hlwF : dm =⋆ Eq ((UInt32.ofBitVec fw).At fCur) ⋆
          (if inplace then Eq ((UInt32.ofBitVec prevDst).At dstCur) ⋆
            Eq ((UInt32.ofBitVec gw).At (dstCur + 4#32)) ⋆
            wordsAt (dstCur + 4#32 + 4#32) gr ⋆ wordsAt (fCur + 4#32) fr ⋆ F
           else Eq ((UInt32.ofBitVec prevDst).At dstCur) ⋆
            Eq ((UInt32.ofBitVec dw).At (dstCur + 4#32)) ⋆
            wordsAt (dstCur + 4#32 + 4#32) dr ⋆ wordsAt (fCur + 4#32) fr ⋆
            Eq ((UInt32.ofBitVec gw).At gCur) ⋆ wordsAt (gCur + 4#32) gr ⋆ F) := by
        cases inplace <;>
          (simp only [Bool.false_eq_true, ↓reduceIte, sgFgMem, wordsAt] at hmem ⊢; ecancel)
      refine reloc_lw_off (sz := 2) (off := 0) (rd := .a3) (rs1 := .a1) (v := fw)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide) hdLw1
        (by dsimp only; rw [ha1, BitVec.add_zero]; exact hlwF)
        (by dsimp only; rw [ha1, BitVec.add_zero]; exact hfAl) ?_
      have hlwG : dm =⋆ Eq ((UInt32.ofBitVec gw).At gCur) ⋆
          (if inplace then Eq ((UInt32.ofBitVec prevDst).At dstCur) ⋆
            wordsAt (dstCur + 4#32 + 4#32) gr ⋆ Eq ((UInt32.ofBitVec fw).At fCur) ⋆
            wordsAt (fCur + 4#32) fr ⋆ F
           else Eq ((UInt32.ofBitVec prevDst).At dstCur) ⋆
            Eq ((UInt32.ofBitVec dw).At (dstCur + 4#32)) ⋆
            wordsAt (dstCur + 4#32 + 4#32) dr ⋆ Eq ((UInt32.ofBitVec fw).At fCur) ⋆
            wordsAt (fCur + 4#32) fr ⋆ wordsAt (gCur + 4#32) gr ⋆ F) := by
        cases inplace with
        | true => rw [hinp rfl]; simp only [↓reduceIte, sgFgMem, wordsAt] at hmem ⊢; ecancel
        | false => simp only [Bool.false_eq_true, ↓reduceIte, sgFgMem, wordsAt] at hmem ⊢; ecancel
      refine reloc_lw_off (sz := 2) (off := 0) (rd := .a4) (rs1 := .a2) (v := gw)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide) hdLw2
        (by dsimp only; rw [RegFile.get_set_of_ne _ (by decide), ha2, BitVec.add_zero]; exact hlwG)
        (by dsimp only; rw [RegFile.get_set_of_ne _ (by decide), ha2,
          BitVec.add_zero]; exact hgAl) ?_
      let rf0 := (rf.set .a3 fw).set .a4 gw
      refine ecdh_aluBlock_step (byteLen := 4) [(4, .MUL .a5 .s0 .a3)]
        (by decide) (by decide) hMulLen hMulBlk ?_
      have ht1Eq : (evalAluOps rf0 [(4, .MUL .a5 .s0 .a3)]).get .t1 = BitVec.ofNat 32 (j + 1) := by
        dsimp only [evalAluOps, evalAluOp32, rf0]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), ht1]
      have hbeqF : ((evalAluOps rf0 [(4, .MUL .a5 .s0 .a3)]).get .t1 ==
          (evalAluOps rf0 [(4, .MUL .a5 .s0 .a3)]).get .x0) = false := by
        rw [ht1Eq, RegFile.get_x0, beq_eq_false_iff_ne]
        intro h
        have := congrArg BitVec.toNat h
        simp [BitVec.toNat_ofNat] at this
        omega
      refine reloc_beq_step (off := 0xb84) (sz := 4) (rs1 := .t1) (rs2 := .x0) (delta := 92)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide) hdBeq
        (fun h => by rw [hbeqF] at h; cases h) (fun h => by rw [hbeqF] at h; cases h)
        (fun h => by rw [hbeqF] at h; cases h) ?_
      dsimp only
      rw [hbeqF]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ecdh_aluBlock_step (byteLen := 12) sgFgMidMulOps
        (by decide) (by decide) hMidLen hMidBlk ?_
      have hpcB94 : 0xb84 + 4 + blockByteSize sgFgMidMulOps = 0xb94 := rfl
      rw [hpcB94]
      refine sgFg_join_step fun rfJ hrfJ => ?_
      have hbd := evalAluOps_sgFgBody false rf0
      dsimp only [rf0] at hrfJ hbd
      simp only [Bool.false_eq_true, ↓reduceIte] at hbd
      rw [← hrfJ] at hbd
      have hrf0 : rf0.get .s0 = s0v ∧ rf0.get .s1 = s1v ∧ rf0.get .a3 = fw ∧
          rf0.get .a4 = gw ∧ rf0.get .t0 = t0v ∧ rf0.get .t2 = t2v ∧
          rf0.get .a0 = dstCur ∧ rf0.get .a1 = fCur ∧ rf0.get .a2 = gCur ∧
          rf0.get .t1 = BitVec.ofNat 32 (j + 1) ∧
          rf0.get .sp = rf.get .sp ∧ rf0.get .ra = rf.get .ra := by
        refine ⟨by
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hs0],
          by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hs1],
          by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)],
          RegFile.get_set_same _ (by decide) _,
          by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), ht0],
          by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), ht2],
          by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), ha0],
          by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), ha1],
          by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), ha2],
          by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), ht1],
          by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)],
          by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]⟩
      have hswPre : dm =⋆ Eq ((UInt32.ofBitVec prevDst).At dstCur) ⋆
          (if inplace then Eq ((UInt32.ofBitVec gw).At (dstCur + 4#32)) ⋆
            wordsAt (dstCur + 4#32 + 4#32) gr ⋆ Eq ((UInt32.ofBitVec fw).At fCur) ⋆
            wordsAt (fCur + 4#32) fr ⋆ F
           else Eq ((UInt32.ofBitVec dw).At (dstCur + 4#32)) ⋆
            wordsAt (dstCur + 4#32 + 4#32) dr ⋆ Eq ((UInt32.ofBitVec fw).At fCur) ⋆
            wordsAt (fCur + 4#32) fr ⋆ Eq ((UInt32.ofBitVec gw).At gCur) ⋆
            wordsAt (gCur + 4#32) gr ⋆ F) := by
        cases inplace <;>
          (simp only [Bool.false_eq_true, ↓reduceIte, sgFgMem, wordsAt] at hmem ⊢; ecancel)
      refine reloc_sw_off (sz := 4) (off := 0) (rs2 := .t2) (rs1 := .a0) (old := prevDst)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide) hdSw
        (by dsimp only; rw [hbd.2.2.2.1, hrf0.2.2.2.2.2.2.1, BitVec.add_zero]; exact hswPre)
        (by dsimp only; rw [hbd.2.2.2.1, hrf0.2.2.2.2.2.2.1, BitVec.add_zero]; exact hdAl)
        fun dm1 hdm1 => ?_
      rw [hbd.2.2.2.1, hrf0.2.2.2.2.2.2.1, BitVec.add_zero] at hdm1
      refine ecdh_aluBlock_step (byteLen := 8) sgFgPostOps
        (by decide) (by decide) hPostLen hPostBlk ?_
      have hpcBcc : 0xbc0 + 4 + blockByteSize sgFgPostOps = 0xbcc := rfl
      rw [hpcBcc]
      let rfP := evalAluOps rfJ sgFgPostOps
      have hpo := evalAluOps_sgFgPost rfJ
      have ht1Next : rfP.get .t1 = BitVec.ofNat 32 j := by
        rw [hpo.2.2.2.2.2.1, hbd.2.2.2.2.2.2.1, hrf0.2.2.2.2.2.2.2.2.2.1]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, show ((-1 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 1 from rfl,
          BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      have hbgeT : (!(rfP.get .t1).slt (rfP.get .x0)) = true := by
        rw [ht1Next, RegFile.get_x0]
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      refine reloc_bge_step (off := 0xbcc) (sz := 4) (rs1 := .t1) (rs2 := .x0) (delta := -80)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide) hdBge
        (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) ?_
      dsimp only
      rw [hbgeT]
      simp only [↓reduceIte]
      have hpcBack : pcAt 0#32 (((0xbcc : Nat) : Int) + (-80 : Int64).toInt).toNat =
          pcAt 0#32 0xb7c := by unfold pcAt; decide
      rw [hpcBack]
      have hmac := bv32_mac2_step_exact (s0 := s0v) (s1 := s1v) (a3 := fw) (a4 := gw) (t0 := t0v)
        huv ht0B
      have ht0NextB : (rfJ.get .t0).toInt.natAbs ≤ 2 ^ 30 := by
        rw [hbd.2.2.1, hrf0.1, hrf0.2.1, hrf0.2.2.1, hrf0.2.2.2.1, hrf0.2.2.2.2.1]
        exact hmac.2
      let Fnext : Mem 32 → Prop :=
        if inplace then
          Eq ((UInt32.ofBitVec (rfJ.get .t2)).At dstCur) ⋆ Eq ((UInt32.ofBitVec fw).At fCur) ⋆ F
        else
          Eq ((UInt32.ofBitVec (rfJ.get .t2)).At dstCur) ⋆ Eq ((UInt32.ofBitVec fw).At fCur) ⋆
          Eq ((UInt32.ofBitVec gw).At gCur) ⋆ F
      have hmemNext : dm1 =⋆ sgFgMem inplace (dstCur + 4#32) (fCur + 4#32) (gCur + 4#32)
          (if inplace then gw else dw) dr fr gr ⋆ Fnext := by
        cases inplace <;>
          (simp only [Bool.false_eq_true, ↓reduceIte, sgFgMem, Fnext] at hdm1 ⊢; ecancel)
      refine eventually_trans _ _ _ _
        (ih (by omega) (dstCur + 4#32) (fCur + 4#32) (gCur + 4#32) (if inplace then gw else dw)
          (rfJ.get .a5) (rfJ.get .t0) dr fr gr ⟨rfP, dm1, csrs⟩ Fnext _
          (Nat.succ.inj hdr) (Nat.succ.inj hfr) (Nat.succ.inj hgr)
          (fun hi => by rw [hinp hi])
          (isAligned32_add_const hdAl 4 (by decide))
          (isAligned32_add_const hfAl 4 (by decide))
          (isAligned32_add_const hgAl 4 (by decide))
          ht0NextB hfB hgB
          (by rw [hpo.2.2.1, hbd.2.2.2.1, hrf0.2.2.2.2.2.2.1])
          (by rw [hpo.2.2.2.1, hbd.2.2.2.2.1, hrf0.2.2.2.2.2.2.2.1])
          (by rw [hpo.2.2.2.2.1, hbd.2.2.2.2.2.1, hrf0.2.2.2.2.2.2.2.2.1])
          ht1Next hpo.1 hpo.2.1
          (by rw [hpo.2.2.2.2.2.2.1, hbd.2.2.2.2.2.2.2.1, hrf0.1])
          (by rw [hpo.2.2.2.2.2.2.2.1, hbd.2.2.2.2.2.2.2.2.1, hrf0.2.1])
          hmemNext)
        fun st ⟨hpc, hs0f, hs1f, hspf, hraf, ⟨outR, houtLen, houtEq, hdmf⟩, hlkf⟩ => ?_
      have hraP : rfP.get .ra = rf.get .ra :=
        hpo.2.2.2.2.2.2.2.2.2.trans (hbd.2.2.2.2.2.2.2.2.2.2.trans hrf0.2.2.2.2.2.2.2.2.2.2.2)
      have hspP : rfP.get .sp = rf.get .sp :=
        hpo.2.2.2.2.2.2.2.2.1.trans (hbd.2.2.2.2.2.2.2.2.2.1.trans hrf0.2.2.2.2.2.2.2.2.2.2.1)
      have hw0Eq : (rfJ.get .t2).toNat =
          t2v.toNat / 2 ^ 30 + 4 * ((rfJ.get .a5).toNat % 2 ^ 30) := by
        rw [hbd.1, hbd.2.1, hrf0.1, hrf0.2.1, hrf0.2.2.1, hrf0.2.2.2.1, hrf0.2.2.2.2.1,
          hrf0.2.2.2.2.2.1]
        exact bv32_shift30_word t2v _
      have hloHi : ((rfJ.get .a5).toNat : Int) + 2 ^ 32 * (rfJ.get .t0).toInt =
          s0v.toInt * (fw.toNat : Int) + s1v.toInt * (gw.toNat : Int) + t0v.toInt := by
        rw [hbd.2.1, hbd.2.2.1, hrf0.1, hrf0.2.1, hrf0.2.2.1, hrf0.2.2.2.1, hrf0.2.2.2.2.1]
        exact hmac.1
      have hfrNe : fr ≠ [] := by intro h; rw [h] at hfr; cases hfr
      have hgrNe : gr ≠ [] := by intro h; rw [h] at hgr; cases hgr
      have houtNe : outR ≠ [] := by intro h; rw [h] at houtLen; cases houtLen
      have hevalOut : evalWords32Int (rfJ.get .t2 :: outR) =
          ((rfJ.get .t2).toNat : Int) + 2 ^ 32 * evalWords32Int outR := by
        cases outR with | nil => exact absurd rfl houtNe | cons _ _ => rfl
      have hevalF : evalWords32Int (fw :: fr) = (fw.toNat : Int) + 2 ^ 32 * evalWords32Int fr := by
        cases fr with | nil => exact absurd rfl hfrNe | cons _ _ => rfl
      have hevalG : evalWords32Int (gw :: gr) = (gw.toNat : Int) + 2 ^ 32 * evalWords32Int gr := by
        cases gr with | nil => exact absurd rfl hgrNe | cons _ _ => rfl
      refine .done _ ⟨by rw [hpc, hraP], hs0f, hs1f, by rw [hspf, hspP], by rw [hraf, hraP],
        ⟨rfJ.get .t2 :: outR, by simp [houtLen], ?_, ?_⟩, ?_⟩
      · rw [hevalOut, hevalF, hevalG, hw0Eq]
        have := Nat.div_add_mod t2v.toNat (2 ^ 30)
        have := Nat.div_add_mod (rfJ.get .a5).toNat (2 ^ 30)
        grind
      · cases inplace <;>
          (simp only [Bool.false_eq_true, ↓reduceIte, sgFgMemOut, Fnext,
            wordsAt] at hdmf ⊢; ecancel)
      · dsimp only at hlkf ⊢
        rw [hlkf, hraP, ha1, RegFile.get_set_of_ne _ (by decide), ha2,
          hbd.2.2.2.1, hrf0.2.2.2.2.2.2.1]
        have hstOff : dstCur + 4#32 + BitVec.ofNat 32 (4 * (j + 1)) =
            dstCur + BitVec.ofNat 32 (4 * (j + 1 + 1)) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        rw [hstOff]
        dsimp only [sgFgLoopLeak, sgFgIterLeak]
        simp only [Nat.succ_ne_zero, decide_false, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
          List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add, BitVec.add_zero]
        rfl

/-- **`sg_update_fg` (`0xb54`) Unified CT Spec:** computes exact 9-word signed
`out = (u * f + v * g) / 2^30` for both disjoint (`inplace = false`) and in-place
(`inplace = true`, `dstPtr = gPtr`) targets, preserving `s0, s1, sp, ra`. -/
theorem ecdh_sgUpdateFg_spec (inplace : Bool) {dstPtr fPtr gPtr s0v s1v : BitVec 32}
    {dst fs gs : List (BitVec 32)} {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hdLen : dst.length = 9) (hfLen : fs.length = 9) (hgLen : gs.length = 9)
    (hinp : inplace = true → gPtr = dstPtr)
    (hdAl : isAligned .W32 dstPtr = true) (hfAl : isAligned .W32 fPtr = true)
    (hgAl : isAligned .W32 gPtr = true)
    (huv : s0v.toInt.natAbs + s1v.toInt.natAbs ≤ 2 ^ 30)
    (hfTop : (fs[8]'(by omega)).toInt.natAbs ≤ 2 ^ 28)
    (hgTop : (gs[8]'(by omega)).toInt.natAbs ≤ 2 ^ 28)
    (hdvd : (2 ^ 30 : Int) ∣ s0v.toInt * evalWords32Int fs + s1v.toInt * evalWords32Int gs)
    (ha0 : d.regs.get .a0 = dstPtr) (ha1 : d.regs.get .a1 = fPtr) (ha2 : d.regs.get .a2 = gPtr)
    (ht1 : d.regs.get .t1 = 8#32) (hs0 : d.regs.get .s0 = s0v) (hs1 : d.regs.get .s1 = s1v)
    (hmem : d.dmem =⋆
      (if inplace then wordsAt fPtr fs ⋆ wordsAt gPtr gs ⋆ R
       else wordsAt dstPtr dst ⋆ wordsAt fPtr fs ⋆ wordsAt gPtr gs ⋆ R)) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .s0 = s0v ∧ st.ms.data.regs.get .s1 = s1v ∧
        st.ms.data.regs.get .sp = d.regs.get .sp ∧ st.ms.data.regs.get .ra = d.regs.get .ra ∧
        (∃ out : List (BitVec 32), out.length = 9 ∧
          (2 ^ 30 : Int) * evalWords32Int out =
            s0v.toInt * evalWords32Int fs + s1v.toInt * evalWords32Int gs ∧
          (st.ms.data.dmem =⋆
            (if inplace then wordsAt dstPtr out ⋆ wordsAt fPtr fs ⋆ R
             else wordsAt dstPtr out ⋆ wordsAt fPtr fs ⋆ wordsAt gPtr gs ⋆ R))) ∧
        st.leak = tr ++ sgUpdateFgLeak dstPtr fPtr gPtr (d.regs.get .ra))
      ⟨⟨d, pcAt 0xb54#32 0⟩, tr⟩ := by
  have hpc0 : pcAt 0xb54#32 0 = pcAt 0#32 0xb54 := by unfold pcAt; simp
  rw [hpc0]
  match dst, fs, gs, hdLen, hfLen, hgLen with
  | d0 :: dr, f0 :: fr, g0 :: gr, hdr, hfr, hgr =>
    dsimp only [List.getElem_cons_succ] at hfTop hgTop
    rcases d with ⟨rf, dm, csrs⟩
    dsimp only at ha0 ha1 ha2 ht1 hs0 hs1 hmem
    have hlwF0 : dm =⋆ Eq ((UInt32.ofBitVec f0).At fPtr) ⋆
        (if inplace then wordsAt (fPtr + 4#32) fr ⋆ Eq ((UInt32.ofBitVec g0).At gPtr) ⋆
          wordsAt (gPtr + 4#32) gr ⋆ R
         else Eq ((UInt32.ofBitVec d0).At dstPtr) ⋆ wordsAt (dstPtr + 4#32) dr ⋆
          wordsAt (fPtr + 4#32) fr ⋆ Eq ((UInt32.ofBitVec g0).At gPtr) ⋆
          wordsAt (gPtr + 4#32) gr ⋆ R) := by
      cases inplace <;> (simp only [Bool.false_eq_true, ↓reduceIte, wordsAt] at hmem ⊢; ecancel)
    refine reloc_lw_off (sz := 2) (off := 0) (rd := .a3) (rs1 := .a1) (v := f0)
      (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
      (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
      (by dsimp only; rw [ha1, BitVec.add_zero]; exact hlwF0)
      (by dsimp only; rw [ha1, BitVec.add_zero]; exact hfAl) ?_
    have hlwG0 : dm =⋆ Eq ((UInt32.ofBitVec g0).At gPtr) ⋆
        (if inplace then Eq ((UInt32.ofBitVec f0).At fPtr) ⋆ wordsAt (fPtr + 4#32) fr ⋆
          wordsAt (gPtr + 4#32) gr ⋆ R
         else Eq ((UInt32.ofBitVec d0).At dstPtr) ⋆ wordsAt (dstPtr + 4#32) dr ⋆
          Eq ((UInt32.ofBitVec f0).At fPtr) ⋆ wordsAt (fPtr + 4#32) fr ⋆
          wordsAt (gPtr + 4#32) gr ⋆ R) := by
      cases inplace <;> (simp only [Bool.false_eq_true, ↓reduceIte, wordsAt] at hmem ⊢; ecancel)
    refine reloc_lw_off (sz := 2) (off := 0) (rd := .a4) (rs1 := .a2) (v := g0)
      (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
      (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
      (by dsimp only; rw [RegFile.get_set_of_ne _ (by decide), ha2, BitVec.add_zero]; exact hlwG0)
      (by dsimp only; rw [RegFile.get_set_of_ne _ (by decide), ha2, BitVec.add_zero]; exact hgAl) ?_
    let initOpsA : List (Nat × Operation) :=
      [(4, .MUL .t2 .s0 .a3), (4, .MULHSU .gp .s0 .a3), (4, .MUL .a3 .s1 .a4),
       (4, .MULHSU .tp .s1 .a4), (2, .ADD .t2 .t2 .a3), (2, .ADDI .a1 .a1 (.int64 4))]
    let initOpsB : List (Nat × Operation) :=
      [(4, .SLTU .a3 .t2 .a3), (2, .ADDI .a2 .a2 (.int64 4)), (2, .ADDI .t1 .t1 (.int64 (-1))),
       (4, .ADD .t0 .gp .tp), (4, .ADD .t0 .t0 .a3)]
    refine ecdh_aluBlock_step (byteLen := 20) initOpsA
      (by decide) (by decide) (by decide) (by decide +kernel) ?_
    refine ecdh_aluBlock_step (byteLen := 16) initOpsB
      (by decide) (by decide) (by decide) (by decide +kernel) ?_
    have hinitEq : evalAluOps (evalAluOps ((rf.set .a3 f0).set .a4 g0) initOpsA) initOpsB =
        evalAluOps ((rf.set .a3 f0).set .a4 g0) sgFgInitOps := by
      have hsp : sgFgInitOps = initOpsA ++ initOpsB := rfl
      rw [hsp, evalAluOps_append]
    rw [hinitEq]
    have hpcB7c : 0xb54 + 2 + 2 + blockByteSize initOpsA + blockByteSize initOpsB = 0xb7c := rfl
    rw [hpcB7c]
    let rf0 := (rf.set .a3 f0).set .a4 g0
    let rf1 := evalAluOps rf0 sgFgInitOps
    have hin := evalAluOps_sgFgInit rf0
    have hrf0 : rf0.get .s0 = s0v ∧ rf0.get .s1 = s1v ∧ rf0.get .a3 = f0 ∧ rf0.get .a4 = g0 ∧
        rf0.get .a0 = dstPtr ∧ rf0.get .a1 = fPtr ∧ rf0.get .a2 = gPtr ∧ rf0.get .t1 = 8#32 ∧
        rf0.get .sp = rf.get .sp ∧ rf0.get .ra = rf.get .ra := by
      refine ⟨by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hs0],
        by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hs1],
        by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)],
        RegFile.get_set_same _ (by decide) _,
        by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), ha0],
        by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), ha1],
        by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), ha2],
        by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), ht1],
        by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)],
        by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]⟩
    have hmac0 := bv32_mac2_init_exact (s0 := s0v) (s1 := s1v) (a3 := f0) (a4 := g0) huv
    let F0 : Mem 32 → Prop :=
      if inplace then Eq ((UInt32.ofBitVec f0).At fPtr) ⋆ R
      else Eq ((UInt32.ofBitVec f0).At fPtr) ⋆ Eq ((UInt32.ofBitVec g0).At gPtr) ⋆ R
    have hmem0 : dm =⋆ sgFgMem inplace dstPtr (fPtr + 4#32) (gPtr + 4#32)
        (if inplace then g0 else d0) dr fr gr ⋆ F0 := by
      cases inplace with
      | true =>
          rw [hinp rfl] at hmem; simp only [↓reduceIte, sgFgMem, F0, wordsAt] at hmem ⊢; ecancel
      | false => simp only [Bool.false_eq_true, ↓reduceIte, sgFgMem, F0, wordsAt] at hmem ⊢; ecancel
    refine eventually_trans _ _ _ _
      (sgFg_loop_spec inplace huv 7 (by decide) dstPtr (fPtr + 4#32) (gPtr + 4#32)
        (if inplace then g0 else d0) (rf1.get .t2) (rf1.get .t0) dr fr gr ⟨rf1, dm, csrs⟩ F0 _
        (Nat.succ.inj hdr) (Nat.succ.inj hfr) (Nat.succ.inj hgr)
        (fun hi => by rw [hinp hi]) hdAl
        (isAligned32_add_const hfAl 4 (by decide)) (isAligned32_add_const hgAl 4 (by decide))
        (by rw [hin.2.1, hrf0.1, hrf0.2.1, hrf0.2.2.1, hrf0.2.2.2.1]; exact hmac0.2)
        hfTop hgTop
        (by rw [hin.2.2.1, hrf0.2.2.2.2.1])
        (by rw [hin.2.2.2.1, hrf0.2.2.2.2.2.1])
        (by rw [hin.2.2.2.2.1, hrf0.2.2.2.2.2.2.1])
        (by rw [hin.2.2.2.2.2.1, hrf0.2.2.2.2.2.2.2.1]; decide)
        rfl rfl
        (by rw [hin.2.2.2.2.2.2.1, hrf0.1])
        (by rw [hin.2.2.2.2.2.2.2.1, hrf0.2.1])
        hmem0)
      fun st ⟨hpc, hs0f, hs1f, hspf, hraf, ⟨out, houtLen, houtEq, hdmf⟩, hlkf⟩ => ?_
    have hra1 : rf1.get .ra = rf.get .ra := hin.2.2.2.2.2.2.2.2.2.trans hrf0.2.2.2.2.2.2.2.2.2
    have hsp1 : rf1.get .sp = rf.get .sp := hin.2.2.2.2.2.2.2.2.1.trans hrf0.2.2.2.2.2.2.2.2.1
    have hfrNe : fr ≠ [] := by intro h; rw [h] at hfr; cases hfr
    have hgrNe : gr ≠ [] := by intro h; rw [h] at hgr; cases hgr
    have hevalF : evalWords32Int (f0 :: fr) = (f0.toNat : Int) + 2 ^ 32 * evalWords32Int fr := by
      cases fr with | nil => exact absurd rfl hfrNe | cons _ _ => rfl
    have hevalG : evalWords32Int (g0 :: gr) = (g0.toNat : Int) + 2 ^ 32 * evalWords32Int gr := by
      cases gr with | nil => exact absurd rfl hgrNe | cons _ _ => rfl
    have hloHi0 : ((rf1.get .t2).toNat : Int) + 2 ^ 32 * (rf1.get .t0).toInt =
        s0v.toInt * (f0.toNat : Int) + s1v.toInt * (g0.toNat : Int) := by
      rw [hin.1, hin.2.1, hrf0.1, hrf0.2.1, hrf0.2.2.1, hrf0.2.2.2.1]
      exact hmac0.1
    have hmod0 : ((rf1.get .t2).toNat : Int) % (2 ^ 30 : Int) = 0 := by
      rcases hdvd with ⟨q, hq⟩
      rw [hevalF, hevalG] at hq
      have h1 : s0v.toInt * ((f0.toNat : Int) + 2 ^ 32 * evalWords32Int fr) +
          s1v.toInt * ((g0.toNat : Int) + 2 ^ 32 * evalWords32Int gr) =
          (s0v.toInt * (f0.toNat : Int) + s1v.toInt * (g0.toNat : Int)) +
          2 ^ 32 * (s0v.toInt * evalWords32Int fr + s1v.toInt * evalWords32Int gr) := by grind
      rw [h1, ← hloHi0] at hq
      omega
    refine .done _ ⟨by rw [hpc, hra1], hs0f, hs1f, by rw [hspf, hsp1], by rw [hraf, hra1],
      ⟨out, houtLen, ?_, ?_⟩, ?_⟩
    · rw [hevalF, hevalG]
      rw [hmod0] at houtEq
      grind
    · cases inplace <;>
        (simp only [Bool.false_eq_true, ↓reduceIte, sgFgMemOut, F0, wordsAt] at hdmf ⊢; ecancel)
    · dsimp only at hlkf
      rw [hlkf, hra1, ha1, RegFile.get_set_of_ne _ (by decide), ha2]
      dsimp only [sgUpdateFgLeak, initOpsA, initOpsB, sgFgInitOps, aluBlockLeak, blockByteSize]
      simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add,
        BitVec.add_zero]

/-! ## 3. `sg_fg_68_32` (`0x3a8..0x3ae`) Wrapper & `EcdhPureLeakOk` Certs -/

/-- Full `CtProfile.bao1x` leakage of `sg_fg_68_32` (`0x3a8..0x3ae` → `sg_update_fg`). -/
noncomputable def sgFg6832Leak (sp0 dstPtr ra : BitVec 32) : LeakTrace 32 :=
  aluBlockLeak 0#32 0x3a8 [(2, .ADDI .t1 .x0 (.int64 8)),
    (2, .ADDI .a1 .sp (.int64 68)), (2, .ADDI .a2 .sp (.int64 32))] ++
  [.fetch 0x3ae#32 2, .jump] ++
  sgUpdateFgLeak dstPtr (sp0 + 68#32) (sp0 + 32#32) ra

theorem ecdh_sgFg6832_spec (inplace : Bool) {sp0 dstPtr s0v s1v : BitVec 32}
    {dst fs gs : List (BitVec 32)} {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hdLen : dst.length = 9) (hfLen : fs.length = 9) (hgLen : gs.length = 9)
    (hinp : inplace = true → sp0 + 32#32 = dstPtr)
    (hspAl : isAligned .W32 sp0 = true) (hdAl : isAligned .W32 dstPtr = true)
    (huv : s0v.toInt.natAbs + s1v.toInt.natAbs ≤ 2 ^ 30)
    (hfTop : (fs[8]'(by omega)).toInt.natAbs ≤ 2 ^ 28)
    (hgTop : (gs[8]'(by omega)).toInt.natAbs ≤ 2 ^ 28)
    (hdvd : (2 ^ 30 : Int) ∣ s0v.toInt * evalWords32Int fs + s1v.toInt * evalWords32Int gs)
    (hsp : d.regs.get .sp = sp0) (ha0 : d.regs.get .a0 = dstPtr)
    (hs0 : d.regs.get .s0 = s0v) (hs1 : d.regs.get .s1 = s1v)
    (hmem : d.dmem =⋆
      (if inplace then wordsAt (sp0 + 68#32) fs ⋆ wordsAt (sp0 + 32#32) gs ⋆ R
       else wordsAt dstPtr dst ⋆ wordsAt (sp0 + 68#32) fs ⋆ wordsAt (sp0 + 32#32) gs ⋆ R)) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .s0 = s0v ∧ st.ms.data.regs.get .s1 = s1v ∧
        st.ms.data.regs.get .sp = sp0 ∧ st.ms.data.regs.get .ra = d.regs.get .ra ∧
        (∃ out : List (BitVec 32), out.length = 9 ∧
          (2 ^ 30 : Int) * evalWords32Int out =
            s0v.toInt * evalWords32Int fs + s1v.toInt * evalWords32Int gs ∧
          (st.ms.data.dmem =⋆
            (if inplace then wordsAt dstPtr out ⋆ wordsAt (sp0 + 68#32) fs ⋆ R
             else wordsAt dstPtr out ⋆ wordsAt (sp0 + 68#32) fs ⋆
               wordsAt (sp0 + 32#32) gs ⋆ R))) ∧
        st.leak = tr ++ sgFg6832Leak sp0 dstPtr (d.regs.get .ra))
      ⟨⟨d, pcAt 0x3a8#32 0⟩, tr⟩ := by
  have hpc0 : pcAt 0x3a8#32 0 = pcAt 0#32 0x3a8 := by unfold pcAt; simp
  rw [hpc0]
  let proOps : List (Nat × Operation) :=
    [(2, .ADDI .t1 .x0 (.int64 8)), (2, .ADDI .a1 .sp (.int64 68)),
     (2, .ADDI .a2 .sp (.int64 32))]
  refine ecdh_aluBlock_step (byteLen := 6) proOps
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  have hpc3ae : 0x3a8 + blockByteSize proOps = 0x3ae := rfl
  rw [hpc3ae]
  refine reloc_jal_step (off := 0x3ae) (sz := 2) (rd := .x0) (delta := 0x7a6)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  rw [RegFile.set_x0]
  have hpcB54 : pcAt 0#32 (((0x3ae : Nat) : Int) + (0x7a6 : Int64).toInt).toNat =
      pcAt 0xb54#32 0 := by unfold pcAt; decide
  rw [hpcB54]
  have hpro : ∀ rf : RegFile 32,
      let rf' := evalAluOps rf proOps
      rf'.get .a0 = rf.get .a0 ∧ rf'.get .a1 = rf.get .sp + 68#32 ∧
      rf'.get .a2 = rf.get .sp + 32#32 ∧ rf'.get .t1 = 8#32 ∧
      rf'.get .s0 = rf.get .s0 ∧ rf'.get .s1 = rf.get .s1 ∧
      rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra := fun rf => by
    cases rf
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hp := hpro d.regs
  refine eventually_trans _ _ _ _
    (ecdh_sgUpdateFg_spec inplace hdLen hfLen hgLen hinp hdAl
      (isAligned32_add_const hspAl 68 (by decide))
      (isAligned32_add_const hspAl 32 (by decide))
      huv hfTop hgTop hdvd
      (hp.1.trans ha0) (hp.2.1.trans (by rw [hsp])) (hp.2.2.1.trans (by rw [hsp]))
      hp.2.2.2.1 (hp.2.2.2.2.1.trans hs0) (hp.2.2.2.2.2.1.trans hs1) hmem)
    fun st ⟨hpc, hs0f, hs1f, hspf, hraf, hout, hlkf⟩ =>
      .done _ ⟨by rw [hpc, hp.2.2.2.2.2.2.2], hs0f, hs1f,
        by rw [hspf, hp.2.2.2.2.2.2.1, hsp], by rw [hraf, hp.2.2.2.2.2.2.2], hout, ?_⟩
  rw [hlkf, hp.2.2.2.2.2.2.2]
  dsimp only [sgFg6832Leak, proOps]
  simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add]

theorem ecdhPureLeakOk_sgUpdateFg {dstPtr fPtr gPtr ra : BitVec 32}
    (hd : 0x0d30 ≤ dstPtr.toNat ∧ dstPtr.toNat + 36 ≤ 0x1000) :
    EcdhPureLeakOk (sgUpdateFgLeak dstPtr fPtr gPtr ra) := by
  have hloop : ∀ (n : Nat) (dp fp gp : BitVec 32),
      0x0d30 ≤ dp.toNat ∧ dp.toNat + 4 * n ≤ 0x1000 →
      EcdhPureLeakOk (sgFgLoopLeak dp fp gp n) := by
    have hmid : EcdhPureLeakOk (aluBlockLeak 0#32 0xb88 sgFgMidMulOps) :=
      ecdhPureLeakOk_aluBlock (by decide +kernel)
    have hlast : EcdhPureLeakOk (aluBlockLeak 0#32 0xbe0 sgFgLastMulOps) :=
      ecdhPureLeakOk_aluBlock (by decide +kernel)
    have hjoin : EcdhPureLeakOk (aluBlockLeak 0#32 0xb94 sgFgJoinOps) :=
      ecdhPureLeakOk_aluBlock (by decide +kernel)
    have hpost : EcdhPureLeakOk (aluBlockLeak 0#32 0xbc4 sgFgPostOps) :=
      ecdhPureLeakOk_aluBlock (by decide +kernel)
    intro n
    induction n with
    | zero => intro _ _ _ _; trivial
    | succ k ih =>
      intro dp fp gp hdp
      dsimp only [sgFgLoopLeak, sgFgIterLeak]
      refine EcdhPureLeakOk.append ?_ (ih _ _ _ (stackRange_of_off (lim :=
        4 * (k + 1)) hdp (by omega)))
      refine EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
        (EcdhPureLeakOk.append (EcdhPureLeakOk.append
          (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                         decide +kernel) (fun _ _ h => by simp at h))
          (by split
              · exact EcdhPureLeakOk.append hlast
                  (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                                 decide +kernel) (fun _ _ h => by simp at h))
              · exact hmid))
          hjoin)
          (ecdhPureLeakOk_of_fetch_store (by dsimp only [fetchPcsOfLeak]
                                             decide +kernel) fun a w h => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
              LeakEvent.store.injEq] at h
            rcases h with ⟨rfl, _⟩
            exact ⟨hdp.1, by omega⟩))
          hpost)
          (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                         decide +kernel) (fun _ _ h => by simp at h))
  unfold sgUpdateFgLeak
  have h32 := stackOff_in_range hd (k := 32) (by decide)
  refine EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
    (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                   decide +kernel) (fun _ _ h => by simp at h))
    (ecdhPureLeakOk_aluBlock (by decide +kernel)))
    (hloop 8 dstPtr (fPtr + 4#32) (gPtr + 4#32) ⟨hd.1, by omega⟩))
    (ecdhPureLeakOk_aluBlock (by decide +kernel)))
    (ecdhPureLeakOk_of_fetch_store (by dsimp only [fetchPcsOfLeak]
                                       decide +kernel) fun a w h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
        LeakEvent.store.injEq] at h
      rcases h with ⟨rfl, _⟩
      exact h32)

theorem ecdhPureLeakOk_sgFg6832 {sp0 dstPtr ra : BitVec 32}
    (hd : 0x0d30 ≤ dstPtr.toNat ∧ dstPtr.toNat + 36 ≤ 0x1000) :
    EcdhPureLeakOk (sgFg6832Leak sp0 dstPtr ra) :=
  EcdhPureLeakOk.append (EcdhPureLeakOk.append
    (ecdhPureLeakOk_aluBlock (by decide +kernel))
    (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                   decide +kernel) (fun _ _ h => by simp at h)))
    (ecdhPureLeakOk_sgUpdateFg hd)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio
