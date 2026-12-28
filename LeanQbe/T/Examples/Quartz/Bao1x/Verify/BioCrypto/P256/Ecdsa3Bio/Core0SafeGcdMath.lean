/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio.Core0Utils

/-!
# Core 0 SafeGCD mod-P Signed Carry Arithmetic (`P256.Ecdsa3Bio.Core0SafeGcdMath`)

Pure signed 32-bit `SRAI 31`, `MULHSU`, carry-propagation, 8-limb MAC loop, and 8-limb Solinas
fold-pass specifications for `p256_3core_c0` `sg_update_de_p`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio

open Kraken.RISCV
open LeanQbe.T.LimbGrind
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

/-! ## 1. Signed 32-bit `SRAI 31`, `MULHSU`, and Carry-Propagation Identities -/

theorem bv32_toInt_eq_toNat (x : BitVec 32) :
    x.toInt = if x.toNat < 2 ^ 31 then (x.toNat : Int) else (x.toNat : Int) - 2 ^ 32 := by
  rw [BitVec.toInt_eq_toNat_cond]
  by_cases h : 2 * x.toNat < 2 ^ 32
  · simp [h, show x.toNat < 2 ^ 31 by omega]
  · simp [h, show ¬ x.toNat < 2 ^ 31 by omega]

theorem bv32_sshiftRight31 (x : BitVec 32) :
    ((x.toNat : Int) + (x.sshiftRight 31).toInt * 2 ^ 32 = x.toInt) ∧
    ((x.sshiftRight 31).toInt = 0 ∨ (x.sshiftRight 31).toInt = -1) := by
  have hx := x.isLt
  have hsr : (x.sshiftRight 31).toInt = x.toInt / (2 ^ 31 : Int) := by
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
    rfl
  rw [hsr, bv32_toInt_eq_toNat x]
  by_cases h : x.toNat < 2 ^ 31
  · simp only [h, ↓reduceIte]
    have hd : (x.toNat : Int) / (2 ^ 31 : Int) = 0 := by omega
    rw [hd]
    exact ⟨by omega, Or.inl rfl⟩
  · simp only [h, ↓reduceIte]
    have hd : ((x.toNat : Int) - 2 ^ 32) / (2 ^ 31 : Int) = -1 := by omega
    rw [hd]
    exact ⟨by omega, Or.inr rfl⟩

theorem bv32_neg_toInt (c : BitVec 32)
    (hlo : -(2 ^ 30 : Int) ≤ c.toInt) (hhi : c.toInt ≤ 2 ^ 30) :
    (0#32 - c).toInt = -c.toInt := by
  have hc := c.isLt
  have hsub : (0#32 - c).toNat = (2 ^ 32 - c.toNat) % 2 ^ 32 := by simp
  rw [bv32_toInt_eq_toNat c] at hlo hhi ⊢
  rw [bv32_toInt_eq_toNat (0#32 - c), hsub]
  by_cases h0 : c.toNat = 0
  · simp [h0]
  · by_cases h : c.toNat < 2 ^ 31
    · simp only [h, ↓reduceIte] at hlo hhi ⊢
      have h1 : (2 ^ 32 - c.toNat) % 2 ^ 32 = 2 ^ 32 - c.toNat := by omega
      rw [h1]
      have h2 : ¬ 2 ^ 32 - c.toNat < 2 ^ 31 := by omega
      simp only [h2, ↓reduceIte]
      omega
    · simp only [h, ↓reduceIte] at hlo hhi ⊢
      have h1 : (2 ^ 32 - c.toNat) % 2 ^ 32 = 2 ^ 32 - c.toNat := by omega
      rw [h1]
      have h2 : 2 ^ 32 - c.toNat < 2 ^ 31 := by omega
      simp only [h2, ↓reduceIte]
      omega

theorem bv32_rvMulhsu_spec (a b : BitVec 32) :
    ((a * b).toNat : Int) + (rvMulhsu a b).toInt * 2 ^ 32 = a.toInt * (b.toNat : Int) := by
  unfold rvMulhsu
  let P : BitVec 64 := a.signExtend 64 * b.zeroExtend 64
  have ha_lo : -(2 ^ 31 : Int) ≤ a.toInt := by
    rw [bv32_toInt_eq_toNat]
    have := a.isLt
    split <;> omega
  have ha_hi : a.toInt < 2 ^ 31 := by
    rw [bv32_toInt_eq_toNat]
    have := a.isLt
    split <;> omega
  have hb_lt : (b.toNat : Int) < 2 ^ 32 := by exact_mod_cast b.isLt
  have hb_ext_nat : (b.zeroExtend 64).toNat = b.toNat := by
    change (b.setWidth 64).toNat = b.toNat
    rw [BitVec.toNat_setWidth]
    have := b.isLt
    omega
  have hb_ext_int : (b.zeroExtend 64).toInt = (b.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, hb_ext_nat]
    have := b.isLt
    simp [show 2 * b.toNat < 2 ^ 64 by omega]
  have hP_int : P.toInt = a.toInt * (b.toNat : Int) := by
    dsimp only [P]
    rw [BitVec.toInt_mul, BitVec.toInt_signExtend_of_le (by decide), hb_ext_int]
    have hlo : -(2 ^ 63 : Int) ≤ a.toInt * (b.toNat : Int) := by
      have h1 : -(2 ^ 31 : Int) * (b.toNat : Int) ≤ a.toInt * (b.toNat : Int) :=
        Int.mul_le_mul_of_nonneg_right ha_lo (by omega)
      have h2 : -(2 ^ 63 : Int) ≤ -(2 ^ 31 : Int) * (b.toNat : Int) := by
        have := Int.mul_le_mul_of_nonpos_left (by decide : -(2 ^ 31 : Int) ≤ 0)
          (show (b.toNat : Int) ≤ 2 ^ 32 by omega)
        omega
      omega
    have hhi : a.toInt * (b.toNat : Int) < 2 ^ 63 := by
      have h1 : a.toInt * (b.toNat : Int) ≤ (2 ^ 31 : Int) * (b.toNat : Int) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      have h2 : (2 ^ 31 : Int) * (b.toNat : Int) < (2 ^ 31 : Int) * (2 ^ 32 : Int) :=
        Int.mul_lt_mul_of_pos_left hb_lt (by decide)
      omega
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hlo_eq : P.setWidth 32 = a * b := by
    apply BitVec.eq_of_toNat_eq
    dsimp only [P]
    rw [BitVec.toNat_setWidth, BitVec.toNat_mul, BitVec.toNat_mul, hb_ext_nat]
    have hsa : (a.signExtend 64).toNat % 2 ^ 32 = a.toNat := by
      have ha_lt := a.isLt
      have hti := BitVec.toInt_signExtend_of_le (x := a) (by decide : 32 ≤ 64)
      rw [BitVec.toInt_eq_toNat_cond, bv32_toInt_eq_toNat] at hti
      have hs_lt := (a.signExtend 64).isLt
      split at hti <;> split at hti <;> omega
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), Nat.mul_mod, hsa,
      Nat.mod_eq_of_lt b.isLt]
  have hhi_nat : (P.extractLsb' 32 32).toNat = P.toNat / 2 ^ 32 := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    have := P.isLt
    omega
  have hlo_nat : (P.setWidth 32).toNat = P.toNat % 2 ^ 32 := BitVec.toNat_setWidth _ _
  have hsplit :
      ((P.setWidth 32).toNat : Int) + (P.extractLsb' 32 32).toInt * 2 ^ 32 = P.toInt := by
    have hPlt := P.isLt
    rw [hlo_nat, bv32_toInt_eq_toNat (P.extractLsb' 32 32), hhi_nat, BitVec.toInt_eq_toNat_cond P]
    by_cases h : 2 * P.toNat < 2 ^ 64
    · simp only [h, ↓reduceIte, show P.toNat / 2 ^ 32 < 2 ^ 31 by omega]
      omega
    · simp only [h, ↓reduceIte, show ¬ P.toNat / 2 ^ 32 < 2 ^ 31 by omega]
      omega
  rw [← hP_int, ← hlo_eq]
  exact hsplit

/-! ## 2. Signed Limb Step Specs (`sgPropStep`, `sgAddTermStep`, `sgMacStepLimb`) -/

/-- Single signed carry-addition step: `(w + c) mod 2^32` and signed carry-out `c.sra31 + carry`. -/
noncomputable def sgPropStep (w c : BitVec 32) : BitVec 32 × BitVec 32 :=
  let w' := w + c
  let k : BitVec 32 := if w'.ult c then 1#32 else 0#32
  (w', c.sshiftRight 31 + k)

theorem sgPropStep_spec (w c : BitVec 32) :
    let p := sgPropStep w c
    ((p.1.toNat : Int) + p.2.toInt * 2 ^ 32 = (w.toNat : Int) + c.toInt) ∧
    (-1 ≤ p.2.toInt ∧ p.2.toInt ≤ 1) := by
  unfold sgPropStep
  dsimp only
  have hadd := bv32_add_carry w c
  have ⟨hsr, hsr_val⟩ := bv32_sshiftRight31 c
  have hk_nat : (if (w + c).ult c then 1#32 else 0#32).toNat = if (w + c).ult c then 1 else 0 :=
    bv32_ult_toNat _ _
  have hk_le : (if (w + c).ult c then 1 else 0) ≤ 1 := by split <;> omega
  let k : BitVec 32 := if (w + c).ult c then 1#32 else 0#32
  have hk_int : k.toInt = (if (w + c).ult c then 1 else 0 : Nat) := by
    rw [bv32_toInt_eq_toNat k, hk_nat]
    split <;> omega
  have hsum_int : (c.sshiftRight 31 + k).toInt = (c.sshiftRight 31).toInt + k.toInt := by
    rw [BitVec.toInt_add]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [hsum_int, hk_int]
  exact ⟨by omega, by omega⟩

/-- Single signed carry + term step (`.Lsg_add_term`): `w + c + term`, `termSgn = term.sra31`. -/
noncomputable def sgAddTermStep (w c term termSgn : BitVec 32) : BitVec 32 × BitVec 32 :=
  let s1 := w + c
  let k1 : BitVec 32 := if s1.ult c then 1#32 else 0#32
  let c1 := c.sshiftRight 31 + k1
  let s2 := s1 + term
  let k2 : BitVec 32 := if s2.ult term then 1#32 else 0#32
  (s2, c1 + termSgn + k2)

theorem sgAddTermStep_spec (w c term : BitVec 32) :
    let p := sgAddTermStep w c term (term.sshiftRight 31)
    ((p.1.toNat : Int) + p.2.toInt * 2 ^ 32 = (w.toNat : Int) + c.toInt + term.toInt) ∧
    (-2 ≤ p.2.toInt ∧ p.2.toInt ≤ 2) := by
  unfold sgAddTermStep
  dsimp only
  have ⟨hp1, hbd1⟩ := sgPropStep_spec w c
  unfold sgPropStep at hp1 hbd1
  dsimp only at hp1 hbd1
  have hadd2 := bv32_add_carry (w + c) term
  have ⟨hsrT, hsrT_val⟩ := bv32_sshiftRight31 term
  let c1 := c.sshiftRight 31 + if (w + c).ult c then 1#32 else 0#32
  have hbd1' : -1 ≤ c1.toInt ∧ c1.toInt ≤ 1 := hbd1
  have hp1' : ((w + c).toNat : Int) + c1.toInt * 2 ^ 32 = (w.toNat : Int) + c.toInt := hp1
  let k2 : BitVec 32 := if (w + c + term).ult term then 1#32 else 0#32
  have hk2_int : k2.toInt = (if (w + c + term).ult term then 1 else 0 : Nat) := by
    rw [bv32_toInt_eq_toNat k2, bv32_ult_toNat]
    split <;> omega
  have hle2 : (if (w + c + term).ult term then 1 else 0 : Nat) ≤ 1 := by split <;> omega
  have hc1t : (c1 + term.sshiftRight 31).toInt = c1.toInt + (term.sshiftRight 31).toInt := by
    rw [BitVec.toInt_add]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hc2 : (c1 + term.sshiftRight 31 + k2).toInt =
      c1.toInt + (term.sshiftRight 31).toInt + k2.toInt := by
    rw [BitVec.toInt_add, hc1t]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [hc2, hk2_int]
  exact ⟨by omega, by omega⟩

/-- Single MAC limb step matching `sg_update_de_p` (`0x548..0x576`). -/
noncomputable def sgMacStepLimb (u v di ei c : BitVec 32) : BitVec 32 × BitVec 32 :=
  let lo1 := u * di
  let hi1 := rvMulhsu u di
  let lo2 := v * ei
  let hi2 := rvMulhsu v ei
  let s1 := lo1 + lo2
  let k1 : BitVec 32 := if s1.ult lo2 then 1#32 else 0#32
  let s2 := s1 + c
  let k2 : BitVec 32 := if s2.ult c then 1#32 else 0#32
  let c' := c.sshiftRight 31 + (hi1 + hi2) + k1 + k2
  (s2, c')

private theorem mulhsu_hi_natAbs_le (u di : BitVec 32) :
    (rvMulhsu u di).toInt.natAbs ≤ u.toInt.natAbs := by
  have hm := bv32_rvMulhsu_spec u di
  have h1 : (0 : Int) ≤ ((u * di).toNat : Int) ∧ ((u * di).toNat : Int) < 2 ^ 32 :=
    ⟨by omega, by exact_mod_cast (u * di).isLt⟩
  have hdi : di.toNat ≤ 2 ^ 32 - 1 := by
    have := di.isLt
    omega
  have hle : u.toInt.natAbs * di.toNat ≤ u.toInt.natAbs * (2 ^ 32 - 1) :=
    Nat.mul_le_mul_left _ hdi
  have hmul : (u.toInt * (di.toNat : Int)).natAbs = u.toInt.natAbs * di.toNat :=
    Int.natAbs_mul _ _
  have hab : (u.toInt * (di.toNat : Int)).natAbs ≤ u.toInt.natAbs * (2 ^ 32 - 1) := by omega
  have habI : -((u.toInt.natAbs : Int) * (2 ^ 32 - 1)) ≤ u.toInt * (di.toNat : Int) ∧
      u.toInt * (di.toNat : Int) ≤ (u.toInt.natAbs : Int) * (2 ^ 32 - 1) := by
    have h1' : ((u.toInt * (di.toNat : Int)).natAbs : Int) ≤
        ((u.toInt.natAbs * (2 ^ 32 - 1) : Nat) : Int) := Int.ofNat_le.mpr hab
    rw [Int.natCast_mul] at h1'
    have h2' : ((2 ^ 32 - 1 : Nat) : Int) = 2 ^ 32 - 1 := by decide
    rw [h2'] at h1'
    omega
  omega

private theorem bv32_toInt_add_of_range (a b : BitVec 32)
    (hlo : -(2 ^ 31 : Int) ≤ a.toInt + b.toInt) (hhi : a.toInt + b.toInt < 2 ^ 31) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [BitVec.toInt_add]
  exact Int.bmod_eq_of_le hlo hhi

private theorem sgMac_prod_bound (u v di ei : BitVec 32)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30) :
    -(2 ^ 30 : Int) * (2 ^ 32 - 1) ≤
      u.toInt * (di.toNat : Int) + v.toInt * (ei.toNat : Int) ∧
    u.toInt * (di.toNat : Int) + v.toInt * (ei.toNat : Int) ≤ (2 ^ 30 : Int) * (2 ^ 32 - 1) := by
  have hdi := di.isLt
  have hei := ei.isLt
  have h1 := Nat.mul_le_mul_left u.toInt.natAbs (by omega : di.toNat ≤ 2 ^ 32 - 1)
  have h2 := Nat.mul_le_mul_left v.toInt.natAbs (by omega : ei.toNat ≤ 2 ^ 32 - 1)
  have h3 := Nat.mul_le_mul_right (2 ^ 32 - 1) huv
  rw [Nat.add_mul] at h3
  have hu_eq : (u.toInt * (di.toNat : Int)).natAbs = u.toInt.natAbs * di.toNat :=
    Int.natAbs_mul _ _
  have hv_eq : (v.toInt * (ei.toNat : Int)).natAbs = v.toInt.natAbs * ei.toNat :=
    Int.natAbs_mul _ _
  have hs :
      (((u.toInt * (di.toNat : Int)).natAbs + (v.toInt * (ei.toNat : Int)).natAbs : Nat) : Int) ≤
      ((2 ^ 30 * (2 ^ 32 - 1) : Nat) : Int) := Int.ofNat_le.mpr (by omega)
  have hs' : ((u.toInt * (di.toNat : Int)).natAbs : Int) +
      ((v.toInt * (ei.toNat : Int)).natAbs : Int) ≤ (2 ^ 30 : Int) * (2 ^ 32 - 1) := by
    have hc' : ((2 ^ 30 * (2 ^ 32 - 1) : Nat) : Int) = (2 ^ 30 : Int) * (2 ^ 32 - 1) := by decide
    rw [hc', Int.natCast_add] at hs
    exact hs
  have hab1 : -((u.toInt * (di.toNat : Int)).natAbs : Int) ≤ u.toInt * (di.toNat : Int) ∧
      u.toInt * (di.toNat : Int) ≤ ((u.toInt * (di.toNat : Int)).natAbs : Int) := by omega
  have hab2 : -((v.toInt * (ei.toNat : Int)).natAbs : Int) ≤ v.toInt * (ei.toNat : Int) ∧
      v.toInt * (ei.toNat : Int) ≤ ((v.toInt * (ei.toNat : Int)).natAbs : Int) := by omega
  omega

theorem sgMacStepLimb_spec (u v di ei c : BitVec 32)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hc : -(2 ^ 30 : Int) ≤ c.toInt ∧ c.toInt ≤ 2 ^ 30) :
    let p := sgMacStepLimb u v di ei c
    ((p.1.toNat : Int) + p.2.toInt * 2 ^ 32 =
      u.toInt * (di.toNat : Int) + v.toInt * (ei.toNat : Int) + c.toInt) ∧
    (-(2 ^ 30 : Int) ≤ p.2.toInt ∧ p.2.toInt ≤ 2 ^ 30) := by
  unfold sgMacStepLimb
  dsimp only
  have hhi1_abs := mulhsu_hi_natAbs_le u di
  have hhi2_abs := mulhsu_hi_natAbs_le v ei
  have hhi_sum : -(2 ^ 30 : Int) ≤ (rvMulhsu u di).toInt + (rvMulhsu v ei).toInt ∧
      (rvMulhsu u di).toInt + (rvMulhsu v ei).toInt ≤ 2 ^ 30 := by omega
  have ⟨hsr, hsr_val⟩ := bv32_sshiftRight31 c
  have hsr_bd : -1 ≤ (c.sshiftRight 31).toInt ∧ (c.sshiftRight 31).toInt ≤ 0 := by
    rcases hsr_val with h | h <;> omega
  let k1 : BitVec 32 := if (u * di + v * ei).ult (v * ei) then 1#32 else 0#32
  let k2 : BitVec 32 := if (u * di + v * ei + c).ult c then 1#32 else 0#32
  have hk1 : k1.toInt = if (u * di + v * ei).ult (v * ei) then 1 else 0 := by
    rw [bv32_toInt_eq_toNat k1, bv32_ult_toNat]
    split <;> omega
  have hk2 : k2.toInt = if (u * di + v * ei + c).ult c then 1 else 0 := by
    rw [bv32_toInt_eq_toNat k2, bv32_ult_toNat]
    split <;> omega
  have hk1_bd : (0 : Int) ≤ k1.toInt ∧ k1.toInt ≤ 1 := by
    rw [hk1]
    split <;> omega
  have hk2_bd : (0 : Int) ≤ k2.toInt ∧ k2.toInt ≤ 1 := by
    rw [hk2]
    split <;> omega
  have h12 : (rvMulhsu u di + rvMulhsu v ei).toInt =
      (rvMulhsu u di).toInt + (rvMulhsu v ei).toInt :=
    bv32_toInt_add_of_range _ _ (by omega) (by omega)
  have h3 : (c.sshiftRight 31 + (rvMulhsu u di + rvMulhsu v ei)).toInt =
      (c.sshiftRight 31).toInt + (rvMulhsu u di).toInt + (rvMulhsu v ei).toInt := by
    rw [bv32_toInt_add_of_range _ _ (by rw [h12]; omega) (by rw [h12]; omega), h12, Int.add_assoc]
  have h4 : (c.sshiftRight 31 + (rvMulhsu u di + rvMulhsu v ei) + k1).toInt =
      (c.sshiftRight 31).toInt + (rvMulhsu u di).toInt + (rvMulhsu v ei).toInt + k1.toInt := by
    rw [bv32_toInt_add_of_range _ _ (by rw [h3]; omega) (by rw [h3]; omega), h3]
  have h5 : (c.sshiftRight 31 + (rvMulhsu u di + rvMulhsu v ei) + k1 + k2).toInt =
      (c.sshiftRight 31).toInt + (rvMulhsu u di).toInt + (rvMulhsu v ei).toInt + k1.toInt +
        k2.toInt := by
    rw [bv32_toInt_add_of_range _ _ (by rw [h4]; omega) (by rw [h4]; omega), h4]
  have hm1 := bv32_rvMulhsu_spec u di
  have hm2 := bv32_rvMulhsu_spec v ei
  have ha1 : ((u * di + v * ei).toNat : Int) + k1.toInt * 2 ^ 32 =
      ((u * di).toNat : Int) + ((v * ei).toNat : Int) := by
    have h := bv32_add_carry (u * di) (v * ei)
    rw [hk1]
    by_cases hb : (u * di + v * ei).ult (v * ei) = true
    · simp only [hb, ↓reduceIte] at h ⊢
      omega
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h ⊢
      omega
  have ha2 : ((u * di + v * ei + c).toNat : Int) + k2.toInt * 2 ^ 32 =
      ((u * di + v * ei).toNat : Int) + (c.toNat : Int) := by
    have h := bv32_add_carry (u * di + v * ei) c
    rw [hk2]
    by_cases hb : (u * di + v * ei + c).ult c = true
    · simp only [hb, ↓reduceIte] at h ⊢
      omega
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h ⊢
      omega
  have heq : ((u * di + v * ei + c).toNat : Int) +
      (c.sshiftRight 31 + (rvMulhsu u di + rvMulhsu v ei) + k1 + k2).toInt * 2 ^ 32 =
      u.toInt * (di.toNat : Int) + v.toInt * (ei.toNat : Int) + c.toInt := by
    rw [h5]
    have hd : ∀ a b d e f : Int, (a + b + d + e + f) * 2 ^ 32 =
        a * 2 ^ 32 + b * 2 ^ 32 + d * 2 ^ 32 + e * 2 ^ 32 + f * 2 ^ 32 := by
      intro a b d e f
      omega
    rw [hd]
    clear hhi1_abs hhi2_abs hhi_sum hk1 hk2 hk1_bd hk2_bd hsr_bd h12 h3 h4 h5 huv hc hsr_val
    omega
  have hprod_bd := sgMac_prod_bound u v di ei huv
  have hlt_s2 : (0 : Int) ≤ ((u * di + v * ei + c).toNat : Int) ∧
      ((u * di + v * ei + c).toNat : Int) < 2 ^ 32 :=
    ⟨by omega, by exact_mod_cast (u * di + v * ei + c).isLt⟩
  have hbd_c' : -(2 ^ 30 : Int) ≤
      (c.sshiftRight 31 + (rvMulhsu u di + rvMulhsu v ei) + k1 + k2).toInt ∧
      (c.sshiftRight 31 + (rvMulhsu u di + rvMulhsu v ei) + k1 + k2).toInt ≤ 2 ^ 30 := by
    clear hm1 hm2 ha1 ha2 hsr hsr_val hhi1_abs hhi2_abs hhi_sum hk1 hk2 hk1_bd hk2_bd
      hsr_bd h12 h3 h4 h5
    omega
  exact ⟨heq, hbd_c'⟩

/-! ## 3. 8-Limb Fold Pass & MAC Loop Algebraic Specifications -/

/-- Pure 8-limb signed Solinas fold pass matching `0x586..0x5bc`. -/
noncomputable def sgFoldPassLimbs (ws : List (BitVec 32)) (c : BitVec 32) :
    List (BitVec 32) × BitVec 32 :=
  match ws with
  | [w0, w1, w2, w3, w4, w5, w6, w7] =>
    let negC := 0#32 - c
    let negCSgn := negC.sshiftRight 31
    let cSgn := c.sshiftRight 31
    let p0 := sgPropStep w0 c
    let p1 := sgPropStep w1 p0.2
    let p2 := sgPropStep w2 p1.2
    let p3 := sgAddTermStep w3 p2.2 negC negCSgn
    let p4 := sgPropStep w4 p3.2
    let p5 := sgPropStep w5 p4.2
    let p6 := sgAddTermStep w6 p5.2 negC negCSgn
    let p7 := sgAddTermStep w7 p6.2 c cSgn
    ([p0.1, p1.1, p2.1, p3.1, p4.1, p5.1, p6.1, p7.1], p7.2)
  | _ => (ws, c)

theorem sgFoldPass_spec {ws : List (BitVec 32)} {c : BitVec 32}
    (hws : ws.length = 8) (hc : -(2 ^ 30 : Int) ≤ c.toInt ∧ c.toInt ≤ 2 ^ 30) :
    let res := sgFoldPassLimbs ws c
    res.1.length = 8 ∧
    ((eval8 res.1 : Int) + res.2.toInt * 2 ^ 256 =
      (eval8 ws : Int) + c.toInt * (p256Delta : Int)) ∧
    (-2 ≤ res.2.toInt ∧ res.2.toInt ≤ 2) := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3,
    _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try simp at hws
  unfold sgFoldPassLimbs
  dsimp only
  obtain ⟨p0, hp0⟩ : ∃ p, sgPropStep w0 c = p := ⟨_, rfl⟩
  obtain ⟨p1, hp1⟩ : ∃ p, sgPropStep w1 p0.2 = p := ⟨_, rfl⟩
  obtain ⟨p2, hp2⟩ : ∃ p, sgPropStep w2 p1.2 = p := ⟨_, rfl⟩
  obtain ⟨p3, hp3⟩ : ∃ p, sgAddTermStep w3 p2.2 (0#32 - c) ((0#32 - c).sshiftRight 31) = p :=
    ⟨_, rfl⟩
  obtain ⟨p4, hp4⟩ : ∃ p, sgPropStep w4 p3.2 = p := ⟨_, rfl⟩
  obtain ⟨p5, hp5⟩ : ∃ p, sgPropStep w5 p4.2 = p := ⟨_, rfl⟩
  obtain ⟨p6, hp6⟩ : ∃ p, sgAddTermStep w6 p5.2 (0#32 - c) ((0#32 - c).sshiftRight 31) = p :=
    ⟨_, rfl⟩
  obtain ⟨p7, hp7⟩ : ∃ p, sgAddTermStep w7 p6.2 c (c.sshiftRight 31) = p := ⟨_, rfl⟩
  rw [hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7]
  have hneg := bv32_neg_toInt c hc.1 hc.2
  have e0 : (p0.1.toNat : Int) + p0.2.toInt * 2 ^ 32 = (w0.toNat : Int) + c.toInt := by
    rw [← hp0]
    exact (sgPropStep_spec w0 c).1
  have e1 : (p1.1.toNat : Int) + p1.2.toInt * 2 ^ 32 = (w1.toNat : Int) + p0.2.toInt := by
    rw [← hp1]
    exact (sgPropStep_spec w1 p0.2).1
  have e2 : (p2.1.toNat : Int) + p2.2.toInt * 2 ^ 32 = (w2.toNat : Int) + p1.2.toInt := by
    rw [← hp2]
    exact (sgPropStep_spec w2 p1.2).1
  have e3 : (p3.1.toNat : Int) + p3.2.toInt * 2 ^ 32 = (w3.toNat : Int) + p2.2.toInt - c.toInt := by
    have h := (sgAddTermStep_spec w3 p2.2 (0#32 - c)).1
    rw [hp3, hneg] at h
    omega
  have e4 : (p4.1.toNat : Int) + p4.2.toInt * 2 ^ 32 = (w4.toNat : Int) + p3.2.toInt := by
    rw [← hp4]
    exact (sgPropStep_spec w4 p3.2).1
  have e5 : (p5.1.toNat : Int) + p5.2.toInt * 2 ^ 32 = (w5.toNat : Int) + p4.2.toInt := by
    rw [← hp5]
    exact (sgPropStep_spec w5 p4.2).1
  have e6 : (p6.1.toNat : Int) + p6.2.toInt * 2 ^ 32 = (w6.toNat : Int) + p5.2.toInt - c.toInt := by
    have h := (sgAddTermStep_spec w6 p5.2 (0#32 - c)).1
    rw [hp6, hneg] at h
    omega
  have ⟨e7, hbd7⟩ :
      ((p7.1.toNat : Int) + p7.2.toInt * 2 ^ 32 = (w7.toNat : Int) + p6.2.toInt + c.toInt) ∧
      (-2 ≤ p7.2.toInt ∧ p7.2.toInt ≤ 2) := by
    rw [← hp7]
    exact sgAddTermStep_spec w7 p6.2 c
  refine ⟨rfl, ?_, hbd7⟩
  rw [eval8_8, eval8_8]
  have hdelta : (p256Delta : Int) = 2 ^ 224 - 2 ^ 192 - 2 ^ 96 + 1 := by decide
  rw [hdelta]
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
  clear hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hneg hc hbd7 hdelta
  grind

/-- Pure 8-limb MAC loop `(limbs, carry)` of `sg_update_de_p`. -/
noncomputable def sgMacLoopLimbs (u v : BitVec 32) :
    List (BitVec 32) → List (BitVec 32) → BitVec 32 → List (BitVec 32) × BitVec 32
  | di :: ds, ei :: es, c =>
    let p := sgMacStepLimb u v di ei c
    let rest := sgMacLoopLimbs u v ds es p.2
    (p.1 :: rest.1, rest.2)
  | _, _, c => ([], c)

theorem sgMacLoopLimbs_spec (u v : BitVec 32)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30) :
    ∀ (ds es : List (BitVec 32)) (c : BitVec 32),
      ds.length = es.length → -(2 ^ 30 : Int) ≤ c.toInt ∧ c.toInt ≤ 2 ^ 30 →
      let r := sgMacLoopLimbs u v ds es c
      r.1.length = ds.length ∧
      (-(2 ^ 30 : Int) ≤ r.2.toInt ∧ r.2.toInt ≤ 2 ^ 30) ∧
      ((eval8 r.1 : Int) + r.2.toInt * (2 ^ 32 : Int) ^ ds.length =
        u.toInt * (eval8 ds : Int) + v.toInt * (eval8 es : Int) + c.toInt) := by
  intro ds
  induction ds with
  | nil =>
    intro es c hlen hc
    cases es with
    | nil => exact ⟨rfl, hc, by simp [sgMacLoopLimbs, eval8, evalRadix]⟩
    | cons _ _ => simp at hlen
  | cons di ds' ih =>
    intro es c hlen hc
    cases es with
    | nil => simp at hlen
    | cons ei es' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have ⟨hst, hc1⟩ := sgMacStepLimb_spec u v di ei c huv hc
      have ⟨hl', hc', hev'⟩ := ih es' (sgMacStepLimb u v di ei c).2 hlen hc1
      refine ⟨by simpa [sgMacLoopLimbs] using hl', hc', ?_⟩
      simp only [sgMacLoopLimbs, eval8, evalRadix, List.map_cons, List.length_cons] at hev' ⊢
      simp only [Int.natCast_add, Int.natCast_mul] at hev' ⊢
      have hpow : ((2 ^ 32 : Int) ^ (ds'.length + 1)) =
          2 ^ 32 * ((2 ^ 32 : Int) ^ ds'.length) := by
        rw [Int.pow_succ, Int.mul_comm]
      have hc2 : ((2 ^ 32 : Nat) : Int) = (2 ^ 32 : Int) := by decide
      rw [hpow, hc2]
      grind

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio
