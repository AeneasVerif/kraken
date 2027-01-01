/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio.SubrDivsteps
import Kraken.RISCV.Regs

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
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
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
      rw [show ((2 ^ 32 : Nat) : Int) = 2 ^ 32 by decide,
        Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hmul]
    exact Int.toNat_natCast w.toNat

theorem evalWords32Int_top_signBit {ws : List (BitVec 32)} (h9 : ws.length = 9) :
    (ws[8]'(by omega)).ushiftRight 31 = if evalWords32Int ws < 0 then 1#32 else 0#32 := by
  match ws, h9 with
  | [w0, w1, w2, w3, w4, w5, w6, w7, w8], _ =>
    dsimp only [List.getElem_cons_succ, List.getElem_cons_zero, evalWords32Int]
    have := w0.isLt
    have := w1.isLt
    have := w2.isLt
    have := w3.isLt
    have := w4.isLt
    have := w5.isLt
    have := w6.isLt
    have := w7.isLt
    have := w8.isLt
    have hmsb : w8.ushiftRight 31 = if w8.toInt < 0 then 1#32 else 0#32 := by
      rw [BitVec.toInt_eq_toNat_cond]
      apply BitVec.eq_of_toNat_eq
      change (w8 >>> 31).toNat = _
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      split
      · simp only [show ¬((w8.toNat : Int) < 0) by omega, ↓reduceIte]
        exact Nat.div_eq_of_lt (by omega)
      · simp only [show (w8.toNat : Int) - ((2 ^ 32 : Nat) : Int) < 0 by omega, ↓reduceIte]
        change w8.toNat / 2 ^ 31 = 1
        omega
    rw [hmsb]
    have hiff : w8.toInt < 0 ↔
        (w0.toNat : Int) + 2 ^ 32 * ((w1.toNat : Int) + 2 ^ 32 * ((w2.toNat : Int) +
        2 ^ 32 * ((w3.toNat : Int) + 2 ^ 32 * ((w4.toNat : Int) + 2 ^ 32 * ((w5.toNat : Int) +
        2 ^ 32 * ((w6.toNat : Int) + 2 ^ 32 * ((w7.toNat : Int) +
        2 ^ 32 * w8.toInt))))))) < 0 := by
      omega
    simp only [hiff]
    rfl

private theorem bv64_split_toInt' (p : BitVec 64) :
    p.toInt = ((p.extractLsb' 0 32).toNat : Int) + 2 ^ 32 * (p.extractLsb' 32 32).toInt := by
  have hp := p.isLt
  have hlo : (p.extractLsb' 0 32).toNat = p.toNat % 2 ^ 32 := by simp [BitVec.extractLsb']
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

private theorem bv32_toInt_range (x : BitVec 32) : -2 ^ 31 ≤ x.toInt ∧ x.toInt < 2 ^ 31 := by
  rw [BitVec.toInt_eq_toNat_cond]
  have := x.isLt
  split <;> omega

private theorem bv32_signExtend64_toInt (x : BitVec 32) : (x.signExtend 64).toInt = x.toInt := by
  have := bv32_toInt_range x
  rw [BitVec.toInt_signExtend]
  simp only [Nat.min_eq_right (by decide : 32 ≤ 64), Int.bmod_def]
  omega

theorem bv32_mulhsu_exact_pub (a b : BitVec 32) :
    a.toInt * (b.toNat : Int) = ((a * b).toNat : Int) + 2 ^ 32 * (rvMulhsu a b).toInt := by
  let p : BitVec 64 := a.signExtend 64 * b.zeroExtend 64
  have hb64 : (b.setWidth 64).toNat = b.toNat := by
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide))
  have hlo : p.extractLsb' 0 32 = a * b := by
    apply BitVec.eq_of_toNat_eq
    change ((a.signExtend 64).toNat * (b.setWidth 64).toNat % 2 ^ 64) % 2 ^ 32 =
      a.toNat * b.toNat % 2 ^ 32
    rw [show 2 ^ 64 = 2 ^ 32 * 2 ^ 32 by decide, Nat.mod_mul_right_mod, Nat.mul_mod,
      bv32_signExtend64_mod32', hb64, Nat.mod_eq_of_lt b.isLt]
  have hpInt : p.toInt = a.toInt * (b.toNat : Int) := by
    have ha := bv32_toInt_range a
    have hb := b.isLt
    have hloB := Int.mul_le_mul_of_nonneg_right ha.1 (Int.natCast_nonneg b.toNat)
    have hhiB := Int.mul_le_mul_of_nonneg_right (show a.toInt ≤ 2 ^ 31 - 1 by omega)
      (Int.natCast_nonneg b.toNat)
    have hze : (b.zeroExtend 64).toInt = (b.toNat : Int) := by
      change (b.setWidth 64).toInt = (b.toNat : Int)
      rw [BitVec.toInt_eq_toNat_cond, hb64]
      omega
    rw [show p.toInt = ((a.signExtend 64).toInt * (b.zeroExtend 64).toInt).bmod (2 ^ 64) from
      BitVec.toInt_mul _ _, bv32_signExtend64_toInt, hze, Int.bmod_def]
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
    rw [show 2 ^ 64 = 2 ^ 32 * 2 ^ 32 by decide, Nat.mod_mul_right_mod, Nat.mul_mod,
      bv32_signExtend64_mod32', bv32_signExtend64_mod32']
  have hpInt : p.toInt = a.toInt * b.toInt := by
    have ha := bv32_toInt_range a
    have hb := bv32_toInt_range b
    have habs : (a.toInt * b.toInt).natAbs ≤ 2 ^ 62 := by
      rw [Int.natAbs_mul]
      exact Nat.le_trans
        (Nat.mul_le_mul (show a.toInt.natAbs ≤ 2 ^ 31 by omega)
          (show b.toInt.natAbs ≤ 2 ^ 31 by omega)) (by decide)
    rw [show p.toInt = ((a.signExtend 64).toInt * (b.signExtend 64).toInt).bmod (2 ^ 64) from
      BitVec.toInt_mul _ _, bv32_signExtend64_toInt, bv32_signExtend64_toInt, Int.bmod_def]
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
    rw [Int.shiftRight_eq_div_pow, show ((2 ^ 32 : Nat) : Int) = 2 ^ 32 by decide]
    omega

theorem bv32_toInt_add_of_bounds {a b : BitVec 32}
    (hlo : -(2 ^ 31 : Int) ≤ a.toInt + b.toInt) (hhi : a.toInt + b.toInt < 2 ^ 31) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [BitVec.toInt_add, Int.bmod_def]
  omega

private theorem bv32_cond_toInt (b : Bool) :
    (cond b 1#32 0#32).toInt = ((cond b 1#32 0#32).toNat : Int) := by
  cases b <;> decide

private theorem bv32_mulhsu_hi_bound (s a : BitVec 32) :
    (s.toInt * (a.toNat : Int)).natAbs ≤ s.toInt.natAbs * (2 ^ 32 - 1) ∧
    (rvMulhsu s a).toInt.natAbs ≤ s.toInt.natAbs := by
  have hm := bv32_mulhsu_exact_pub s a
  have := a.isLt
  have := (s * a).isLt
  have h1 : (s.toInt * (a.toNat : Int)).natAbs ≤ s.toInt.natAbs * (2 ^ 32 - 1) := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ (by omega)
  exact ⟨h1, by omega⟩

private theorem bv32_mac2_hi_toInt {h0 h1 t0 : BitVec 32} {c1 c2 : Bool}
    (hb : h0.toInt.natAbs + h1.toInt.natAbs ≤ 2 ^ 30) :
    (t0.sshiftRight 31 + (h0 + h1) + cond c1 1#32 0#32 + cond c2 1#32 0#32).toInt =
      (t0.sshiftRight 31).toInt + h0.toInt + h1.toInt +
      ((cond c1 1#32 0#32).toNat : Int) + ((cond c2 1#32 0#32).toNat : Int) := by
  have hsign := bv32_sshiftRight_31_toInt t0
  have hc1 := bv32_cond_toInt c1
  have hc2 := bv32_cond_toInt c2
  have hb1 : (cond c1 1#32 0#32).toNat ≤ 1 := by cases c1 <;> decide
  have hb2 : (cond c2 1#32 0#32).toNat ≤ 1 := by cases c2 <;> decide
  have hsr : -1 ≤ (t0.sshiftRight 31).toInt ∧ (t0.sshiftRight 31).toInt ≤ 0 := by
    rw [hsign]
    split <;> omega
  have hsA : (h0 + h1).toInt = h0.toInt + h1.toInt :=
    bv32_toInt_add_of_bounds (by omega) (by omega)
  have hsB : (t0.sshiftRight 31 + (h0 + h1)).toInt =
      (t0.sshiftRight 31).toInt + h0.toInt + h1.toInt := by
    rw [bv32_toInt_add_of_bounds (by rw [hsA]; omega) (by rw [hsA]; omega), hsA, Int.add_assoc]
  have hsC : (t0.sshiftRight 31 + (h0 + h1) + cond c1 1#32 0#32).toInt =
      (t0.sshiftRight 31).toInt + h0.toInt + h1.toInt + ((cond c1 1#32 0#32).toNat : Int) := by
    rw [bv32_toInt_add_of_bounds (by rw [hsB, hc1]; omega) (by rw [hsB, hc1]; omega), hsB, hc1]
  rw [bv32_toInt_add_of_bounds (by rw [hsC, hc2]; omega) (by rw [hsC, hc2]; omega), hsC, hc2]

private theorem bv32_t0_split (t0 : BitVec 32) :
    (t0.toNat : Int) + 2 ^ 32 * (t0.sshiftRight 31).toInt = t0.toInt := by
  rw [bv32_sshiftRight_31_toInt, BitVec.toInt_eq_toNat_cond]
  have := t0.isLt
  split <;> simp <;> omega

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
  have ⟨hp0, hhi0⟩ := bv32_mulhsu_hi_bound s0 a3
  have ⟨hp1, hhi1⟩ := bv32_mulhsu_hi_bound s1 a4
  have hcInt := bv32_cond_toInt ((s0 * a3 + s1 * a4).ult (s1 * a4))
  have hs1 : (rvMulhsu s0 a3 + rvMulhsu s1 a4).toInt =
      (rvMulhsu s0 a3).toInt + (rvMulhsu s1 a4).toInt :=
    bv32_toInt_add_of_bounds (by omega) (by omega)
  have hs2 : (rvMulhsu s0 a3 + rvMulhsu s1 a4 +
      cond ((s0 * a3 + s1 * a4).ult (s1 * a4)) 1#32 0#32).toInt =
      (rvMulhsu s0 a3).toInt + (rvMulhsu s1 a4).toInt +
      ((cond ((s0 * a3 + s1 * a4).ult (s1 * a4)) 1#32 0#32).toNat : Int) := by
    rw [bv32_toInt_add_of_bounds (by rw [hs1, hcInt]; omega) (by rw [hs1, hcInt]; omega),
      hs1, hcInt]
  have hlo := (s0 * a3 + s1 * a4).isLt
  have h3 := Nat.mul_le_mul_right (2 ^ 32 - 1) huv
  rw [Nat.add_mul] at h3
  rw [hs2]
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
  have ht0Split := bv32_t0_split t0
  have ⟨hp0, hhi0⟩ := bv32_mulhsu_hi_bound s0 a3
  have ⟨hp1, hhi1⟩ := bv32_mulhsu_hi_bound s1 a4
  have hsD := bv32_mac2_hi_toInt (h0 := rvMulhsu s0 a3) (h1 := rvMulhsu s1 a4) (t0 := t0)
    (c1 := (s0 * a3 + s1 * a4).ult (s1 * a4))
    (c2 := (s0 * a3 + s1 * a4 + t0).ult t0) (by omega)
  have hlo := (s0 * a3 + s1 * a4 + t0).isLt
  have h3 := Nat.mul_le_mul_right (2 ^ 32 - 1) huv
  rw [Nat.add_mul] at h3
  rw [hsD]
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
  have ht0Split := bv32_t0_split t0
  have := (s0 * a3).isLt
  have := (s1 * a4).isLt
  have := (s0 * a3 + s1 * a4 + t0).isLt
  have hsD := bv32_mac2_hi_toInt (h0 := rvMulh s0 a3) (h1 := rvMulh s1 a4) (t0 := t0)
    (c1 := (s0 * a3 + s1 * a4).ult (s1 * a4))
    (c2 := (s0 * a3 + s1 * a4 + t0).ult t0) (by omega)
  rw [hsD]
  omega

private theorem bv32_shift30_word (prev cur : BitVec 32) :
    (((prev.ushiftRight 16).ushiftRight 14) ||| (cur <<< 2)).toNat =
      prev.toNat / 2 ^ 30 + 4 * (cur.toNat % 2 ^ 30) := by
  have h16 : ((prev.ushiftRight 16).ushiftRight 14).toNat = prev.toNat / 2 ^ 30 := by
    change ((prev >>> 16) >>> 14).toNat = prev.toNat / 2 ^ 30
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have := prev.isLt
    omega
  have h2 : (cur <<< 2).toNat = (cur.toNat % 2 ^ 30) * 4 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have := cur.isLt
    omega
  have hadd : ((prev.ushiftRight 16).ushiftRight 14) ||| (cur <<< 2) =
      ((prev.ushiftRight 16).ushiftRight 14) + (cur <<< 2) := by
    refine (BitVec.add_eq_or_of_and_eq_zero _ _ ?_).symm
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
    by_cases h2k : k < 2
    · simp [h2k]
    · simp only [h2k, decide_false, Bool.not_false, Bool.and_eq_false_iff]
      left
      change ((prev >>> 16) >>> 14).getLsbD k = false
      rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight]
      exact BitVec.getLsbD_of_ge prev (16 + (14 + k)) (by omega)
  rw [hadd, BitVec.toNat_add, h16, h2]
  have := prev.isLt
  have := cur.isLt
  omega

private theorem bv32_shift30_top {prev hi : BitVec 32} (hhi : hi.toInt.natAbs ≤ 2 ^ 28) :
    (((prev.ushiftRight 16).ushiftRight 14) ||| (hi <<< 2)).toInt =
      (prev.toNat / 2 ^ 30 : Int) + 4 * hi.toInt := by
  have := hi.isLt
  have := prev.isLt
  have hor := bv32_shift30_word prev hi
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
  rw [hrf, hlk, show 0xb94 + blockByteSize sgFgJoinOps1 + blockByteSize sgFgJoinOps2 +
      blockByteSize sgFgJoinOps3 = 0xbc0 from rfl]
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
  cases rf
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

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
  cases isLast <;> (cases rf; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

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
    subImageAt_bioImage_of_hwSlice he (by rw [h1527]; decide) (by rw [hlen, h1527]; omega)
      (by
        rw [hlen]
        unfold bioSliceHws
        rw [show (off + 2 - off) / 2 = 1 by omega])
  have hdec := decodeAt_of_hws (off := 0) (by decide) h
  have hsz2 : (bioHalfwordsToBytes (bioSliceHws p256_ecdh_1core off (off + 2))).size = 2 := by
    rw [size_bioHalfwordsToBytes, hlen]
  have hu16 := hsub.readU16LE_eq (off := 0) (by rw [hsz2]; decide)
  rw [show (BitVec.ofNat 32 off).toNat - (0#32 : BitVec 32).toNat + 0 = off by
    simp [BitVec.toNat_ofNat]; omega] at hu16
  unfold decodeAt at hdec ⊢
  rw [hsz2] at hdec
  rw [ecdhImg_size]
  simp only [show (0 : Nat) + 2 ≤ 2 by decide, show ¬((0 : Nat) + 4 ≤ 2) by decide,
    ↓reduceIte, hlt, hno4, ite_eq_left he] at hdec ⊢
  rw [hu16]
  exact hdec

private theorem sgFg_iter_step (inplace : Bool) {k : Nat} (hk : k < 8)
    {dstCur fCur gCur prevDst t2v t0v s0v s1v dw fw gw : BitVec 32}
    {dr fr gr : List (BitVec 32)} {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {F : Mem 32 → Prop} {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (hinp : inplace = true → gCur = dstCur + 4#32)
    (hdAl : isAligned .W32 dstCur = true) (hfAl : isAligned .W32 fCur = true)
    (hgAl : isAligned .W32 gCur = true)
    (ha0 : rf.get .a0 = dstCur) (ha1 : rf.get .a1 = fCur) (ha2 : rf.get .a2 = gCur)
    (ht1 : rf.get .t1 = BitVec.ofNat 32 k) (ht2 : rf.get .t2 = t2v) (ht0 : rf.get .t0 = t0v)
    (hs0 : rf.get .s0 = s0v) (hs1 : rf.get .s1 = s1v)
    (hmem : dm =⋆ sgFgMem inplace dstCur fCur gCur prevDst (dw :: dr) (fw :: fr) (gw :: gr) ⋆ F)
    (hcont : ∀ (rfJ : RegFile 32) (dm1 : Mem 32),
      let isLast := decide (k = 0)
      let p := s0v * fw + s1v * gw
      let c1 := cond (p.ult (s1v * gw)) 1#32 0#32
      let lo := p + t0v
      let c2 := cond (lo.ult t0v) 1#32 0#32
      let hi := t0v.sshiftRight 31 +
        ((if isLast then rvMulh s0v fw else rvMulhsu s0v fw) +
         (if isLast then rvMulh s1v gw else rvMulhsu s1v gw)) + c1 + c2
      let outW := ((t2v.ushiftRight 16).ushiftRight 14) ||| (lo <<< 2)
      let rfP := evalAluOps rfJ sgFgPostOps
      rfJ.get .t2 = outW → rfJ.get .a5 = lo → rfJ.get .t0 = hi →
      rfP.get .t2 = lo → rfP.get .t0 = hi →
      rfP.get .a0 = dstCur + 4#32 → rfP.get .a1 = fCur + 4#32 → rfP.get .a2 = gCur + 4#32 →
      rfP.get .t1 = BitVec.ofNat 32 k + (-1 : Int64).toBitVec.setWidth 32 →
      rfP.get .s0 = s0v → rfP.get .s1 = s1v →
      rfP.get .sp = rf.get .sp → rfP.get .ra = rf.get .ra →
      (dm1 =⋆ Eq ((UInt32.ofBitVec outW).At dstCur) ⋆
        (if inplace then
          Eq ((UInt32.ofBitVec gw).At (dstCur + 4#32)) ⋆ wordsAt (dstCur + 4#32 + 4#32) gr ⋆
          Eq ((UInt32.ofBitVec fw).At fCur) ⋆ wordsAt (fCur + 4#32) fr ⋆ F
         else
          Eq ((UInt32.ofBitVec dw).At (dstCur + 4#32)) ⋆ wordsAt (dstCur + 4#32 + 4#32) dr ⋆
          Eq ((UInt32.ofBitVec fw).At fCur) ⋆ wordsAt (fCur + 4#32) fr ⋆
          Eq ((UInt32.ofBitVec gw).At gCur) ⋆ wordsAt (gCur + 4#32) gr ⋆ F)) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32) post
        ⟨⟨⟨rfP, dm1, csrs⟩, if isLast then pcAt 0#32 0xbd0 else pcAt 0#32 0xb7c⟩,
          tr ++ sgFgIterLeak dstCur fCur gCur isLast⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32) post
      ⟨⟨⟨rf, dm, csrs⟩, pcAt 0#32 0xb7c⟩, tr⟩ := by
  have hlwF : dm =⋆ Eq ((UInt32.ofBitVec fw).At fCur) ⋆
      (if inplace then
        Eq ((UInt32.ofBitVec prevDst).At dstCur) ⋆ Eq ((UInt32.ofBitVec gw).At (dstCur + 4#32)) ⋆
        wordsAt (dstCur + 4#32 + 4#32) gr ⋆ wordsAt (fCur + 4#32) fr ⋆ F
       else
        Eq ((UInt32.ofBitVec prevDst).At dstCur) ⋆ Eq ((UInt32.ofBitVec dw).At (dstCur + 4#32)) ⋆
        wordsAt (dstCur + 4#32 + 4#32) dr ⋆ wordsAt (fCur + 4#32) fr ⋆
        Eq ((UInt32.ofBitVec gw).At gCur) ⋆ wordsAt (gCur + 4#32) gr ⋆ F) := by
    cases inplace <;>
      (simp only [Bool.false_eq_true, ↓reduceIte, sgFgMem, wordsAt] at hmem ⊢; ecancel)
  refine reloc_lw_off (sz := 2) (off := 0) (rd := .a3) (rs1 := .a1) (v := fw)
    (by decide)
    (by
      rw [ecdhImg_size]
      decide)
    (by
      rw [ecdhImg_size]
      decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by
      dsimp only
      rw [ha1, BitVec.add_zero]
      exact hlwF)
    (by
      dsimp only
      rw [ha1, BitVec.add_zero]
      exact hfAl) ?_
  have hlwG : dm =⋆ Eq ((UInt32.ofBitVec gw).At gCur) ⋆
      (if inplace then
        Eq ((UInt32.ofBitVec prevDst).At dstCur) ⋆ wordsAt (dstCur + 4#32 + 4#32) gr ⋆
        Eq ((UInt32.ofBitVec fw).At fCur) ⋆ wordsAt (fCur + 4#32) fr ⋆ F
       else
        Eq ((UInt32.ofBitVec prevDst).At dstCur) ⋆ Eq ((UInt32.ofBitVec dw).At (dstCur + 4#32)) ⋆
        wordsAt (dstCur + 4#32 + 4#32) dr ⋆ Eq ((UInt32.ofBitVec fw).At fCur) ⋆
        wordsAt (fCur + 4#32) fr ⋆ wordsAt (gCur + 4#32) gr ⋆ F) := by
    cases inplace with
    | true => rw [hinp rfl]; simp only [↓reduceIte, sgFgMem, wordsAt] at hmem ⊢; ecancel
    | false => simp only [Bool.false_eq_true, ↓reduceIte, sgFgMem, wordsAt] at hmem ⊢; ecancel
  refine reloc_lw_off (sz := 2) (off := 0) (rd := .a4) (rs1 := .a2) (v := gw)
    (by decide)
    (by
      rw [ecdhImg_size]
      decide)
    (by
      rw [ecdhImg_size]
      decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by
      dsimp only
      rw [RegFile.get_set_of_ne _ (by decide), ha2, BitVec.add_zero]
      exact hlwG)
    (by
      dsimp only
      rw [RegFile.get_set_of_ne _ (by decide), ha2, BitVec.add_zero]
      exact hgAl) ?_
  let rf0 := (rf.set .a3 fw).set .a4 gw
  refine ecdh_aluBlock_step (byteLen := 4) [(4, .MUL .a5 .s0 .a3)]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  have ht1Eq : (evalAluOps rf0 [(4, .MUL .a5 .s0 .a3)]).get .t1 = BitVec.ofNat 32 k := by
    cases rf
    exact ht1
  have hbeq : ((evalAluOps rf0 [(4, .MUL .a5 .s0 .a3)]).get .t1 ==
      (evalAluOps rf0 [(4, .MUL .a5 .s0 .a3)]).get .x0) = decide (k = 0) := by
    rw [ht1Eq, RegFile.get_x0]
    cases k with
    | zero => decide
    | succ j =>
      simp only [Nat.succ_ne_zero, decide_false, beq_eq_false_iff_ne]
      intro h
      have := congrArg BitVec.toNat h
      simp [BitVec.toNat_ofNat] at this
      omega
  refine reloc_beq_step (off := 0xb84) (sz := 4) (rs1 := .t1) (rs2 := .x0) (delta := 92)
    (by decide)
    (by
      rw [ecdhImg_size]
      decide)
    (by
      rw [ecdhImg_size]
      decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) ?_
  dsimp only
  rw [hbeq]
  have hrf0 : rf0.get .s0 = s0v ∧ rf0.get .s1 = s1v ∧ rf0.get .a3 = fw ∧ rf0.get .a4 = gw ∧
      rf0.get .t0 = t0v ∧ rf0.get .t2 = t2v ∧ rf0.get .a0 = dstCur ∧ rf0.get .a1 = fCur ∧
      rf0.get .a2 = gCur ∧ rf0.get .t1 = BitVec.ofNat 32 k ∧
      rf0.get .sp = rf.get .sp ∧ rf0.get .ra = rf.get .ra := by
    cases rf
    exact ⟨hs0, hs1, rfl, rfl, ht0, ht2, ha0, ha1, ha2, ht1, rfl, rfl⟩
  have hjoin : ∀ (trM : LeakTrace 32),
      trM = tr ++ [.fetch 0xb7c#32 2, .load fCur .W32, .fetch 0xb7e#32 2, .load gCur .W32,
        .fetch 0xb80#32 4, .fetch 0xb84#32 4, .branch (decide (k = 0))] ++
        (if decide (k = 0) then aluBlockLeak 0#32 0xbe0 sgFgLastMulOps ++ [.fetch 0xbec#32 2, .jump]
         else aluBlockLeak 0#32 0xb88 sgFgMidMulOps) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32) post
        ⟨⟨⟨evalAluOps (evalAluOps rf0 [(4, .MUL .a5 .s0 .a3)])
            (if decide (k = 0) then sgFgLastMulOps else sgFgMidMulOps), dm, csrs⟩,
          pcAt 0#32 0xb94⟩, trM⟩ := fun trM htrM => by
    refine sgFg_join_step fun rfJ hrfJ => ?_
    have hbd := evalAluOps_sgFgBody (decide (k = 0)) rf0
    rw [← hrfJ] at hbd
    have hswPre : dm =⋆ Eq ((UInt32.ofBitVec prevDst).At dstCur) ⋆
        (if inplace then
          Eq ((UInt32.ofBitVec gw).At (dstCur + 4#32)) ⋆ wordsAt (dstCur + 4#32 + 4#32) gr ⋆
          Eq ((UInt32.ofBitVec fw).At fCur) ⋆ wordsAt (fCur + 4#32) fr ⋆ F
         else
          Eq ((UInt32.ofBitVec dw).At (dstCur + 4#32)) ⋆ wordsAt (dstCur + 4#32 + 4#32) dr ⋆
          Eq ((UInt32.ofBitVec fw).At fCur) ⋆ wordsAt (fCur + 4#32) fr ⋆
          Eq ((UInt32.ofBitVec gw).At gCur) ⋆ wordsAt (gCur + 4#32) gr ⋆ F) := by
      cases inplace <;>
        (simp only [Bool.false_eq_true, ↓reduceIte, sgFgMem, wordsAt] at hmem ⊢; ecancel)
    have ha0J : rfJ.get .a0 = dstCur := hbd.2.2.2.1.trans hrf0.2.2.2.2.2.2.1
    refine reloc_sw_off (sz := 4) (off := 0) (rs2 := .t2) (rs1 := .a0) (old := prevDst)
      (by decide)
      (by
        rw [ecdhImg_size]
        decide)
      (by
        rw [ecdhImg_size]
        decide)
      (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
      (by
        dsimp only
        rw [ha0J, BitVec.add_zero]
        exact hswPre)
      (by dsimp only; rw [ha0J, BitVec.add_zero]; exact hdAl) fun dm1 hdm1 => ?_
    rw [ha0J, BitVec.add_zero] at hdm1
    refine ecdh_aluBlock_step (byteLen := 8) sgFgPostOps
      (by decide) (by decide) (by decide) (by decide +kernel) ?_
    rw [show 0xbc0 + 4 + blockByteSize sgFgPostOps = 0xbcc from rfl]
    let rfP := evalAluOps rfJ sgFgPostOps
    have hpo := evalAluOps_sgFgPost rfJ
    have ht1P : rfP.get .t1 = BitVec.ofNat 32 k + (-1 : Int64).toBitVec.setWidth 32 := by
      rw [hpo.2.2.2.2.2.1, hbd.2.2.2.2.2.2.1, hrf0.2.2.2.2.2.2.2.2.2.1]
    have hbge : (!(rfP.get .t1).slt (rfP.get .x0)) = !(decide (k = 0)) := by
      rw [ht1P, RegFile.get_x0]
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine reloc_bge_step (off := 0xbcc) (sz := 4) (rs1 := .t1) (rs2 := .x0) (delta := -80)
      (by decide)
      (by
        rw [ecdhImg_size]
        decide)
      (by
        rw [ecdhImg_size]
        decide)
      (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
      (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) ?_
    dsimp only
    rw [hbge]
    have hpcNext : (if (!decide (k = 0)) = true then
          pcAt 0#32 (((0xbcc : Nat) : Int) + (-80 : Int64).toInt).toNat
          else pcAt 0#32 (0xbcc + 4)) =
        if decide (k = 0) = true then pcAt 0#32 0xbd0 else pcAt 0#32 0xb7c := by
      cases decide (k = 0) <;> (unfold pcAt; decide)
    rw [hpcNext]
    have htrFin : trM ++ aluBlockLeak 0#32 0xb94 sgFgJoinOps ++
        [.fetch (0#32 + BitVec.ofNat 32 0xbc0) 4, .store (rfJ.get .a0 + 0#32) .W32] ++
        aluBlockLeak 0#32 (0xbc0 + 4) sgFgPostOps ++
        [.fetch (0#32 + BitVec.ofNat 32 0xbcc) 4, .branch (!decide (k = 0))] =
        tr ++ sgFgIterLeak dstCur fCur gCur (decide (k = 0)) := by
      rw [htrM, ha0J]
      dsimp only [sgFgIterLeak]
      simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add,
        BitVec.add_zero]
    rw [htrFin]
    have hbd' := hbd
    rw [hrf0.1, hrf0.2.1, hrf0.2.2.1, hrf0.2.2.2.1, hrf0.2.2.2.2.1, hrf0.2.2.2.2.2.1] at hbd'
    rw [hbd'.1] at hdm1
    exact hcont rfJ dm1 hbd'.1 hbd'.2.1 hbd'.2.2.1 (hpo.1.trans hbd'.2.1) (hpo.2.1.trans hbd'.2.2.1)
      (hpo.2.2.1.trans (by rw [ha0J]))
      (hpo.2.2.2.1.trans (hbd.2.2.2.2.1.trans (by rw [hrf0.2.2.2.2.2.2.2.1])))
      (hpo.2.2.2.2.1.trans (hbd.2.2.2.2.2.1.trans (by rw [hrf0.2.2.2.2.2.2.2.2.1])))
      ht1P (hpo.2.2.2.2.2.2.1.trans (hbd.2.2.2.2.2.2.2.1.trans hrf0.1))
      (hpo.2.2.2.2.2.2.2.1.trans (hbd.2.2.2.2.2.2.2.2.1.trans hrf0.2.1))
      (hpo.2.2.2.2.2.2.2.2.1.trans (hbd.2.2.2.2.2.2.2.2.2.1.trans hrf0.2.2.2.2.2.2.2.2.2.2.1))
      (hpo.2.2.2.2.2.2.2.2.2.trans (hbd.2.2.2.2.2.2.2.2.2.2.trans hrf0.2.2.2.2.2.2.2.2.2.2.2))
      hdm1
  cases hk0 : decide (k = 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ecdh_aluBlock_step (byteLen := 12) sgFgMidMulOps
      (by decide) (by decide) (by decide) (by decide +kernel) ?_
    rw [show 0xb84 + 4 + blockByteSize sgFgMidMulOps = 0xb94 from rfl]
    simp only [hk0, Bool.false_eq_true, ↓reduceIte] at hjoin
    refine hjoin _ ?_
    rw [ha1, RegFile.get_set_of_ne _ (by decide), ha2]
    simp only [aluBlockLeak, List.append_assoc, List.cons_append, List.nil_append,
      BitVec.zero_add, BitVec.add_zero]
  · simp only [↓reduceIte]
    rw [show pcAt 0#32 (((0xb84 : Nat) : Int) + (92 : Int64).toInt).toNat = pcAt 0#32 0xbe0 by
      unfold pcAt; decide]
    refine ecdh_aluBlock_step (byteLen := 12) sgFgLastMulOps
      (by decide) (by decide) (by decide) (by decide +kernel) ?_
    rw [show 0xbe0 + blockByteSize sgFgLastMulOps = 0xbec from rfl]
    refine reloc_jal_step (off := 0xbec) (sz := 2) (rd := .x0) (delta := -88)
      (by decide)
      (by
        rw [ecdhImg_size]
        decide)
      (by
        rw [ecdhImg_size]
        decide)
      (ecdhImg_decodeAt_slice2 (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
      (by decide) (by decide) (by decide) ?_
    rw [RegFile.set_x0,
      show pcAt 0#32 (((0xbec : Nat) : Int) + (-88 : Int64).toInt).toNat = pcAt 0#32 0xb94 by
        unfold pcAt; decide]
    simp only [hk0, ↓reduceIte] at hjoin
    refine hjoin _ ?_
    rw [ha1, RegFile.get_set_of_ne _ (by decide), ha2]
    simp only [aluBlockLeak, List.append_assoc, List.cons_append, List.nil_append,
      BitVec.zero_add, BitVec.add_zero]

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
      refine sgFg_iter_step inplace (by decide) hinp hdAl hfAl hgAl ha0 ha1 ha2 ht1 ht2 ht0
        hs0 hs1 hmem fun rfJ dm1 ht2J ha5J ht0J ht2P ht0P ha0P _ _ _ hs0P hs1P hspP hraP hdm1 => ?_
      simp only [decide_true, ↓reduceIte] at ht0J ht0P ⊢
      refine ecdh_aluBlock_step (byteLen := 12) sgFgEpiOps
        (by decide) (by decide) (by decide) (by decide +kernel) ?_
      rw [show 0xbd0 + blockByteSize sgFgEpiOps = 0xbdc from rfl]
      let rfP := evalAluOps rfJ sgFgPostOps
      let rfE := evalAluOps rfP sgFgEpiOps
      have hepi := evalAluOps_sgFgEpi rfP
      have ha0E : rfE.get .a0 = dstCur + 4#32 := hepi.2.1.trans ha0P
      have hsw2Pre : dm1 =⋆ Eq ((UInt32.ofBitVec (if inplace then gw else dw)).At (dstCur + 4#32)) ⋆
          (if inplace then Eq ((UInt32.ofBitVec (rfJ.get .t2)).At dstCur) ⋆ Eq ∅ ⋆
            Eq ((UInt32.ofBitVec fw).At fCur) ⋆ Eq ∅ ⋆ F
           else Eq ((UInt32.ofBitVec (rfJ.get .t2)).At dstCur) ⋆ Eq ∅ ⋆
            Eq ((UInt32.ofBitVec fw).At fCur) ⋆ Eq ∅ ⋆
            Eq ((UInt32.ofBitVec gw).At gCur) ⋆ Eq ∅ ⋆ F) := by
        rw [← ht2J] at hdm1
        cases inplace <;> (simp only [Bool.false_eq_true, ↓reduceIte, wordsAt] at hdm1 ⊢; ecancel)
      refine reloc_sw_off (sz := 2) (off := 0) (rs2 := .a5) (rs1 := .a0)
        (old := if inplace then gw else dw)
        (by decide)
        (by
          rw [ecdhImg_size]
          decide)
        (by
          rw [ecdhImg_size]
          decide)
        (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
        (by
          dsimp only
          rw [ha0E, BitVec.add_zero]
          exact hsw2Pre)
        (by
          dsimp only
          rw [ha0E, BitVec.add_zero]
          exact isAligned32_add_const hdAl 4 (by decide))
        fun dm2 hdm2 => ?_
      rw [ha0E, BitVec.add_zero] at hdm2
      refine reloc_ret_step (off := 0xbde) (sz := 2)
        (by decide)
        (by
          rw [ecdhImg_size]
          decide)
        (by
          rw [ecdhImg_size]
          decide)
        (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel)) ?_
      have hmac := bv32_mac2_last_exact (s0 := s0v) (s1 := s1v) (a3 := fw) (a4 := gw) (t0 := t0v)
        huv hfB hgB ht0B
      have hw0Eq : (rfJ.get .t2).toNat =
          t2v.toNat / 2 ^ 30 + 4 * ((rfJ.get .a5).toNat % 2 ^ 30) := by
        rw [ht2J, ha5J]
        exact bv32_shift30_word t2v _
      have hw1Eq : (rfE.get .a5).toInt =
          ((rfJ.get .a5).toNat / 2 ^ 30 : Int) + 4 * (rfJ.get .t0).toInt := by
        rw [hepi.1, ht2P, ht0P, ← ht0J, ← ha5J]
        exact bv32_shift30_top (by rw [ht0J]; exact hmac.2)
      refine .done _ ⟨by rw [hepi.2.2.2.2.2.trans hraP], hepi.2.2.1.trans hs0P,
        hepi.2.2.2.1.trans hs1P, hepi.2.2.2.2.1.trans hspP, hepi.2.2.2.2.2.trans hraP,
        ⟨[rfJ.get .t2, rfE.get .a5], rfl, ?_, ?_⟩, ?_⟩
      · dsimp only [evalWords32Int]
        rw [hw0Eq, hw1Eq]
        have := Nat.div_add_mod t2v.toNat (2 ^ 30)
        have := Nat.div_add_mod (rfJ.get .a5).toNat (2 ^ 30)
        have hloHi : ((rfJ.get .a5).toNat : Int) + 2 ^ 32 * (rfJ.get .t0).toInt =
            s0v.toInt * fw.toInt + s1v.toInt * gw.toInt + t0v.toInt := by
          rw [ha5J, ht0J]
          exact hmac.1
        omega
      · cases inplace <;>
          (dsimp only [rfE, rfP] at hdm2 ⊢
           simp only [Bool.false_eq_true, ↓reduceIte, sgFgMemOut, wordsAt] at hdm2 ⊢
           ecancel)
      · dsimp only
        rw [hepi.2.2.2.2.2.trans hraP, ha0E]
        dsimp only [sgFgLoopLeak]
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
      refine sgFg_iter_step inplace hlt hinp hdAl hfAl hgAl ha0 ha1 ha2 ht1 ht2 ht0
        hs0 hs1 hmem fun rfJ dm1 ht2J ha5J ht0J ht2P ht0P ha0P ha1P ha2P ht1P hs0P hs1P hspP hraP
          hdm1 => ?_
      simp only [Nat.succ_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte] at ht0J ht0P ⊢
      let rfP := evalAluOps rfJ sgFgPostOps
      have ht1Next : rfP.get .t1 = BitVec.ofNat 32 j := by
        rw [ht1P]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, show ((-1 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 1 from rfl,
          BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      have hmac := bv32_mac2_step_exact (s0 := s0v) (s1 := s1v) (a3 := fw) (a4 := gw) (t0 := t0v)
        huv ht0B
      let Fnext : Mem 32 → Prop :=
        if inplace then
          Eq ((UInt32.ofBitVec (rfJ.get .t2)).At dstCur) ⋆ Eq ((UInt32.ofBitVec fw).At fCur) ⋆ F
        else
          Eq ((UInt32.ofBitVec (rfJ.get .t2)).At dstCur) ⋆ Eq ((UInt32.ofBitVec fw).At fCur) ⋆
          Eq ((UInt32.ofBitVec gw).At gCur) ⋆ F
      have hmemNext : dm1 =⋆ sgFgMem inplace (dstCur + 4#32) (fCur + 4#32) (gCur + 4#32)
          (if inplace then gw else dw) dr fr gr ⋆ Fnext := by
        rw [← ht2J] at hdm1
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
          (by rw [ht0J]; exact hmac.2) hfB hgB ha0P ha1P ha2P ht1Next
          (ht2P.trans ha5J.symm) (ht0P.trans ht0J.symm) hs0P hs1P hmemNext)
        fun st ⟨hpc, hs0f, hs1f, hspf, hraf, ⟨outR, houtLen, houtEq, hdmf⟩, hlkf⟩ => ?_
      have hw0Eq : (rfJ.get .t2).toNat =
          t2v.toNat / 2 ^ 30 + 4 * ((rfJ.get .a5).toNat % 2 ^ 30) := by
        rw [ht2J, ha5J]
        exact bv32_shift30_word t2v _
      have hevalCons : ∀ {w : BitVec 32} {ws : List (BitVec 32)}, ws.length ≠ 0 →
          evalWords32Int (w :: ws) = (w.toNat : Int) + 2 ^ 32 * evalWords32Int ws := by
        intro w ws hne
        cases ws with
        | nil => exact absurd rfl hne
        | cons _ _ => rfl
      refine .done _ ⟨by rw [hpc, hraP], hs0f, hs1f, by rw [hspf, hspP], by rw [hraf, hraP],
        ⟨rfJ.get .t2 :: outR, by simp [houtLen], ?_, ?_⟩, ?_⟩
      · rw [hevalCons (by simp [houtLen]), hevalCons (by simp [Nat.succ.inj hfr]),
          hevalCons (by simp [Nat.succ.inj hgr]), hw0Eq]
        have := Nat.div_add_mod t2v.toNat (2 ^ 30)
        have := Nat.div_add_mod (rfJ.get .a5).toNat (2 ^ 30)
        have hloHi : ((rfJ.get .a5).toNat : Int) + 2 ^ 32 * (rfJ.get .t0).toInt =
            s0v.toInt * (fw.toNat : Int) + s1v.toInt * (gw.toNat : Int) + t0v.toInt := by
          rw [ha5J, ht0J]
          exact hmac.1
        grind
      · cases inplace <;>
          (simp only [Bool.false_eq_true, ↓reduceIte, sgFgMemOut, Fnext,
            wordsAt] at hdmf ⊢; ecancel)
      · dsimp only at hlkf ⊢
        rw [hlkf, hraP, show dstCur + 4#32 + BitVec.ofNat 32 (4 * (j + 1)) =
            dstCur + BitVec.ofNat 32 (4 * (j + 1 + 1)) by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega]
        dsimp only [sgFgLoopLeak]
        simp only [Nat.succ_ne_zero, decide_false, List.append_assoc]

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
  rw [show pcAt 0xb54#32 0 = pcAt 0#32 0xb54 by unfold pcAt; simp]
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
      (by decide)
      (by
        rw [ecdhImg_size]
        decide)
      (by
        rw [ecdhImg_size]
        decide)
      (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
      (by
        dsimp only
        rw [ha1, BitVec.add_zero]
        exact hlwF0)
      (by
        dsimp only
        rw [ha1, BitVec.add_zero]
        exact hfAl) ?_
    have hlwG0 : dm =⋆ Eq ((UInt32.ofBitVec g0).At gPtr) ⋆
        (if inplace then Eq ((UInt32.ofBitVec f0).At fPtr) ⋆ wordsAt (fPtr + 4#32) fr ⋆
          wordsAt (gPtr + 4#32) gr ⋆ R
         else Eq ((UInt32.ofBitVec d0).At dstPtr) ⋆ wordsAt (dstPtr + 4#32) dr ⋆
          Eq ((UInt32.ofBitVec f0).At fPtr) ⋆ wordsAt (fPtr + 4#32) fr ⋆
          wordsAt (gPtr + 4#32) gr ⋆ R) := by
      cases inplace <;> (simp only [Bool.false_eq_true, ↓reduceIte, wordsAt] at hmem ⊢; ecancel)
    refine reloc_lw_off (sz := 2) (off := 0) (rd := .a4) (rs1 := .a2) (v := g0)
      (by decide)
      (by
        rw [ecdhImg_size]
        decide)
      (by
        rw [ecdhImg_size]
        decide)
      (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
      (by
        dsimp only
        rw [RegFile.get_set_of_ne _ (by decide), ha2, BitVec.add_zero]
        exact hlwG0)
      (by
        dsimp only
        rw [RegFile.get_set_of_ne _ (by decide), ha2, BitVec.add_zero]
        exact hgAl) ?_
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
    rw [show evalAluOps (evalAluOps ((rf.set .a3 f0).set .a4 g0) initOpsA) initOpsB =
        evalAluOps ((rf.set .a3 f0).set .a4 g0) sgFgInitOps by
      have hsp : sgFgInitOps = initOpsA ++ initOpsB := rfl
      rw [hsp, evalAluOps_append],
      show 0xb54 + 2 + 2 + blockByteSize initOpsA + blockByteSize initOpsB = 0xb7c from rfl]
    let rf0 := (rf.set .a3 f0).set .a4 g0
    let rf1 := evalAluOps rf0 sgFgInitOps
    have hin := evalAluOps_sgFgInit rf0
    have hrf0 : rf0.get .s0 = s0v ∧ rf0.get .s1 = s1v ∧ rf0.get .a3 = f0 ∧ rf0.get .a4 = g0 ∧
        rf0.get .a0 = dstPtr ∧ rf0.get .a1 = fPtr ∧ rf0.get .a2 = gPtr ∧ rf0.get .t1 = 8#32 ∧
        rf0.get .sp = rf.get .sp ∧ rf0.get .ra = rf.get .ra := by
      cases rf
      exact ⟨hs0, hs1, rfl, rfl, ha0, ha1, ha2, ht1, rfl, rfl⟩
    have hmac0 := bv32_mac2_init_exact (s0 := s0v) (s1 := s1v) (a3 := f0) (a4 := g0) huv
    let F0 : Mem 32 → Prop :=
      if inplace then Eq ((UInt32.ofBitVec f0).At fPtr) ⋆ R
      else Eq ((UInt32.ofBitVec f0).At fPtr) ⋆ Eq ((UInt32.ofBitVec g0).At gPtr) ⋆ R
    have hmem0 : dm =⋆ sgFgMem inplace dstPtr (fPtr + 4#32) (gPtr + 4#32)
        (if inplace then g0 else d0) dr fr gr ⋆ F0 := by
      cases inplace with
      | true =>
        rw [hinp rfl] at hmem
        simp only [↓reduceIte, sgFgMem, F0, wordsAt] at hmem ⊢
        ecancel
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, sgFgMem, F0, wordsAt] at hmem ⊢
        ecancel
    refine eventually_trans _ _ _ _
      (sgFg_loop_spec inplace huv 7 (by decide) dstPtr (fPtr + 4#32) (gPtr + 4#32)
        (if inplace then g0 else d0) (rf1.get .t2) (rf1.get .t0) dr fr gr ⟨rf1, dm, csrs⟩ F0 _
        (Nat.succ.inj hdr) (Nat.succ.inj hfr) (Nat.succ.inj hgr)
        (fun hi => by rw [hinp hi]) hdAl
        (isAligned32_add_const hfAl 4 (by decide)) (isAligned32_add_const hgAl 4 (by decide))
        (by
          rw [hin.2.1, hrf0.1, hrf0.2.1, hrf0.2.2.1, hrf0.2.2.2.1]
          exact hmac0.2)
        hfTop hgTop
        (hin.2.2.1.trans hrf0.2.2.2.2.1)
        (by rw [hin.2.2.2.1, hrf0.2.2.2.2.2.1])
        (by rw [hin.2.2.2.2.1, hrf0.2.2.2.2.2.2.1])
        (by
          rw [hin.2.2.2.2.2.1, hrf0.2.2.2.2.2.2.2.1]
          decide)
        rfl rfl (hin.2.2.2.2.2.2.1.trans hrf0.1) (hin.2.2.2.2.2.2.2.1.trans hrf0.2.1) hmem0)
      fun st ⟨hpc, hs0f, hs1f, hspf, hraf, ⟨out, houtLen, houtEq, hdmf⟩, hlkf⟩ => ?_
    have hra1 : rf1.get .ra = rf.get .ra := hin.2.2.2.2.2.2.2.2.2.trans hrf0.2.2.2.2.2.2.2.2.2
    have hsp1 : rf1.get .sp = rf.get .sp := hin.2.2.2.2.2.2.2.2.1.trans hrf0.2.2.2.2.2.2.2.2.1
    have hevalF : evalWords32Int (f0 :: fr) = (f0.toNat : Int) + 2 ^ 32 * evalWords32Int fr := by
      cases fr with | nil => cases hfr | cons _ _ => rfl
    have hevalG : evalWords32Int (g0 :: gr) = (g0.toNat : Int) + 2 ^ 32 * evalWords32Int gr := by
      cases gr with | nil => cases hgr | cons _ _ => rfl
    have hloHi0 : ((rf1.get .t2).toNat : Int) + 2 ^ 32 * (rf1.get .t0).toInt =
        s0v.toInt * (f0.toNat : Int) + s1v.toInt * (g0.toNat : Int) := by
      rw [hin.1, hin.2.1, hrf0.1, hrf0.2.1, hrf0.2.2.1, hrf0.2.2.2.1]
      exact hmac0.1
    have hmod0 : ((rf1.get .t2).toNat : Int) % (2 ^ 30 : Int) = 0 := by
      rcases hdvd with ⟨q, hq⟩
      rw [hevalF, hevalG] at hq
      grind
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
  rw [show pcAt 0x3a8#32 0 = pcAt 0#32 0x3a8 by unfold pcAt; simp]
  let proOps : List (Nat × Operation) :=
    [(2, .ADDI .t1 .x0 (.int64 8)), (2, .ADDI .a1 .sp (.int64 68)),
     (2, .ADDI .a2 .sp (.int64 32))]
  refine ecdh_aluBlock_step (byteLen := 6) proOps
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  rw [show 0x3a8 + blockByteSize proOps = 0x3ae from rfl]
  refine reloc_jal_step (off := 0x3ae) (sz := 2) (rd := .x0) (delta := 0x7a6)
    (by decide)
    (by
      rw [ecdhImg_size]
      decide)
    (by
      rw [ecdhImg_size]
      decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  rw [RegFile.set_x0,
    show pcAt 0#32 (((0x3ae : Nat) : Int) + (0x7a6 : Int64).toInt).toNat = pcAt 0xb54#32 0 by
      unfold pcAt; decide]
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
          (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
            (fun _ _ h => by simp at h))
          (by split
              · exact EcdhPureLeakOk.append hlast
                  (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
                    (fun _ _ h => by simp at h))
              · exact hmid))
          hjoin)
          (ecdhPureLeakOk_of_fetch_store (by dsimp only [fetchPcsOfLeak]; decide +kernel)
            fun a w h => by
              simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
                LeakEvent.store.injEq] at h
              rcases h with ⟨rfl, _⟩
              exact ⟨hdp.1, by omega⟩))
          hpost)
          (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
            (fun _ _ h => by simp at h))
  unfold sgUpdateFgLeak
  have h32 := stackOff_in_range hd (k := 32) (by decide)
  refine EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
    (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
      (fun _ _ h => by simp at h))
    (ecdhPureLeakOk_aluBlock (by decide +kernel)))
    (hloop 8 dstPtr (fPtr + 4#32) (gPtr + 4#32) ⟨hd.1, by omega⟩))
    (ecdhPureLeakOk_aluBlock (by decide +kernel)))
    (ecdhPureLeakOk_of_fetch_store (by dsimp only [fetchPcsOfLeak]; decide +kernel) fun a w h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
        LeakEvent.store.injEq] at h
      rcases h with ⟨rfl, _⟩
      exact h32)

theorem ecdhPureLeakOk_sgFg6832 {sp0 dstPtr ra : BitVec 32}
    (hd : 0x0d30 ≤ dstPtr.toNat ∧ dstPtr.toNat + 36 ≤ 0x1000) :
    EcdhPureLeakOk (sgFg6832Leak sp0 dstPtr ra) :=
  EcdhPureLeakOk.append (EcdhPureLeakOk.append
    (ecdhPureLeakOk_aluBlock (by decide +kernel))
    (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
      (fun _ _ h => by simp at h)))
    (ecdhPureLeakOk_sgUpdateFg hd)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio
