/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0VerifierCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0CfgScan

/-!
# Decoder Classification & Single-Step `Boot0Step` Effect Closure (`<= std3`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0CfgStepCases`)

Proves the decoder classification (`decode32_classify`, `decode16_classify`),
generic `evalEffectsMmio` PC/`mtvec` effect closure (`execDecoded_step_cases`,
`boot0Step_step_cases`), and pure-GMP fast fetch-decode bridge
(`boot0FetchDecodeFast`, `boot0FetchDecode_eq_fast`, `boot0FetchDecode_of_fast`)
used by `Boot0CfgNonEscape` and `Boot0CfgAndPolicyProof`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV

public section
theorem bv_extractLsb'_toNat {w : Nat} (x : BitVec w) (s len : Nat) :
    (x.extractLsb' s len).toNat = (x.toNat / 2 ^ s) % 2 ^ len := by
  simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]

private theorem bv_signExtend_64_setWidth_32 {k : Nat} (hk1 : 1 ≤ k) (hk32 : k ≤ 32)
  (x : BitVec k) :
    ((Int64.ofBitVec (x.signExtend 64)).toBitVec.setWidth 32).toNat =
      if x.toNat ≥ 2 ^ (k - 1) then x.toNat + (0x100000000 - 2 ^ k) else x.toNat := by
  have hEq : (Int64.ofBitVec (x.signExtend 64)).toBitVec.setWidth 32 = x.signExtend 32 := by
    rw [Int64.toBitVec_ofBitVec]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
      BitVec.getLsbD_signExtend, show i < 64 by omega]
  rw [hEq]
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    have hk : k = (k - 1) + 1 := by omega
    conv => lhs; rw [hk]
    rw [Nat.pow_succ, Nat.mul_comm]
  have hMsb : x.msb = decide (x.toNat ≥ 2 ^ (k - 1)) := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_eq_getElem (by omega),
      BitVec.getElem_eq_testBit_toNat,
        Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hlt := x.isLt
    by_cases hge : x.toNat ≥ 2 ^ (k - 1)
    · have hd1 : x.toNat / 2 ^ (k - 1) = 1 := by
        have h1 : 1 ≤ x.toNat / 2 ^ (k - 1) := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
          (by omega)
        have h2 : x.toNat / 2 ^ (k - 1) < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
          (by omega)
        omega
      rw [hd1]; simp [hge]
    · have hd0 : x.toNat / 2 ^ (k - 1) = 0 := Nat.div_eq_of_lt (by omega)
      rw [hd0]; simp [hge]
  have hSE : (x.signExtend 32).toNat = if x.msb then x.toNat + (2 ^ 32 - 2 ^ k) else x.toNat := by
    rw [BitVec.signExtend, BitVec.toNat_ofInt, BitVec.toInt_eq_toNat_cond]
    have hlt := x.isLt
    have h2k : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hk32
    by_cases hge : x.toNat ≥ 2 ^ (k - 1)
    · have hmsbT : x.msb = true := by rw [hMsb]; simp [hge]
      have hnotlt : ¬(2 * x.toNat < 2 ^ k) := by omega
      simp only [hmsbT, hnotlt, ↓reduceIte]
      have hMod : ((x.toNat : Int) - ((2 ^ k : Nat) : Int)) % ((2 ^ 32 : Nat) : Int) =
          ((x.toNat + (2 ^ 32 - 2 ^ k) : Nat) : Int) := by
        have hEqZ : ((x.toNat : Int) - ((2 ^ k : Nat) : Int)) =
            ((x.toNat + (2 ^ 32 - 2 ^ k) : Nat) : Int) + (-1 : Int) * ((2 ^ 32 : Nat) : Int) :=
              by omega
        rw [hEqZ, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [hMod]; exact Int.toNat_natCast _
    · have hmsbF : x.msb = false := by rw [hMsb]; simp [hge]
      have hlt2 : 2 * x.toNat < 2 ^ k := by omega
      simp only [hmsbF, hlt2, Bool.false_eq_true, ↓reduceIte]
      have hMod : ((x.toNat : Int) % ((2 ^ 32 : Nat) : Int)) = (x.toNat : Int) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [hMod]; exact Int.toNat_natCast _
  rw [hSE, hMsb]
  by_cases hge : x.toNat ≥ 2 ^ (k - 1) <;> simp [hge]

private theorem bv_append_toNat {m n : Nat} (a : BitVec m) (b : BitVec n) :
    (a ++ b).toNat = b.toNat + a.toNat * 2 ^ n := by
  rw [BitVec.toNat_append]
  exact or_shiftLeft_eq_add b.toNat a.toNat n b.isLt

private theorem immI32Nat_eq (w : BitVec 32) :
    ((rvImmI w).toBitVec.setWidth 32).toNat = immI32Nat w.toNat := by
  unfold rvImmI immI32Nat
  rw [bv_signExtend_64_setWidth_32 (by decide) (by decide)]
  have hex : (w.extractLsb' 20 12).toNat = w.toNat / 0x100000 := by
    rw [bv_extractLsb'_toNat]
    have hlt := w.isLt
    have hdiv : w.toNat / 2 ^ 20 < 2 ^ 12 := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)
    rw [Nat.mod_eq_of_lt hdiv]
  rw [hex]
  simp only [natDiv_eq, natAdd_eq]
  by_cases h : w.toNat / 0x100000 ≥ 2048
  · simp only [h, ↓reduceIte, show Nat.ble 2048 (w.toNat / 0x100000) =
      true from Nat.ble_eq_true_of_le h]
  · simp only [h, ↓reduceIte, show Nat.ble 2048 (w.toNat / 0x100000) = false from by
      cases hb : Nat.ble 2048 (w.toNat / 0x100000) with
      | false => rfl
      | true => have := Nat.le_of_ble_eq_true hb; omega]

private theorem immJ32Nat_eq (w : BitVec 32) :
    ((rvImmJ w).toBitVec.setWidth 32).toNat = immJ32Nat w.toNat := by
  unfold rvImmJ immJ32Nat
  rw [bv_signExtend_64_setWidth_32 (by decide) (by decide)]
  simp only [bv_append_toNat, bv_extractLsb'_toNat, BitVec.toNat_ofNat, natDiv_eq, natMod_eq,
    natAdd_eq, natMul_eq]
  have hlt := w.isLt
  have hs : (w.toNat / 2 ^ 31) % 2 = w.toNat / 0x80000000 := by
    have : w.toNat / 0x80000000 < 2 := by omega
    rw [show (2 ^ 31 : Nat) = 0x80000000 from rfl, Nat.mod_eq_of_lt this]
  rw [show (2 ^ 1 : Nat) = 2 from rfl, hs]
  have hraw : 0 % 2 + ((w.toNat / 2 ^ 21) % 2 ^ 10) * 2 +
      ((w.toNat / 2 ^ 20) % 2) * 2 ^ (10 + 1) +
      ((w.toNat / 2 ^ 12) % 2 ^ 8) * 2 ^ (1 + (10 + 1)) +
      (w.toNat / 0x80000000) * 2 ^ (8 + (1 + (10 + 1))) =
      (w.toNat / 0x80000000) * 0x100000 + ((w.toNat / 0x1000) % 256) * 0x1000 +
      ((w.toNat / 0x100000) % 2) * 0x800 + ((w.toNat / 0x200000) % 1024) * 2 := by omega
  rw [hraw]
  have hs01 : w.toNat / 0x80000000 = 0 ∨ w.toNat / 0x80000000 = 1 := by omega
  rcases hs01 with h0 | h1
  · rw [h0]; simp only [Nat.zero_mul, Nat.zero_add]
    have hlt20 : ¬(((w.toNat / 0x1000) % 256) * 0x1000 + ((w.toNat / 0x100000) % 2) * 0x800 +
        ((w.toNat / 0x200000) % 1024) * 2 ≥ 2 ^ 20) := by omega
    simp only [hlt20, ↓reduceIte]; omega
  · rw [h1]; simp only [Nat.one_mul]
    have hge20 : 0x100000 + ((w.toNat / 0x1000) % 256) * 0x1000 +
      ((w.toNat / 0x100000) % 2) * 0x800 +
        ((w.toNat / 0x200000) % 1024) * 2 ≥ 2 ^ 20 := by omega
    simp only [hge20, ↓reduceIte]; omega

private theorem immB32Nat_eq (w : BitVec 32) :
    ((rvImmB w).toBitVec.setWidth 32).toNat = immB32Nat w.toNat := by
  unfold rvImmB immB32Nat
  rw [bv_signExtend_64_setWidth_32 (by decide) (by decide)]
  simp only [bv_append_toNat, bv_extractLsb'_toNat, BitVec.toNat_ofNat, natDiv_eq, natMod_eq,
    natAdd_eq, natMul_eq]
  have hlt := w.isLt
  have hs : (w.toNat / 2 ^ 31) % 2 = w.toNat / 0x80000000 := by
    have : w.toNat / 0x80000000 < 2 := by omega
    rw [show (2 ^ 31 : Nat) = 0x80000000 from rfl, Nat.mod_eq_of_lt this]
  rw [show (2 ^ 1 : Nat) = 2 from rfl, hs]
  have hraw : 0 % 2 + ((w.toNat / 2 ^ 8) % 2 ^ 4) * 2 +
      ((w.toNat / 2 ^ 25) % 2 ^ 6) * 2 ^ (4 + 1) +
      ((w.toNat / 2 ^ 7) % 2) * 2 ^ (6 + (4 + 1)) +
      (w.toNat / 0x80000000) * 2 ^ (1 + (6 + (4 + 1))) =
      (w.toNat / 0x80000000) * 0x1000 + ((w.toNat / 128) % 2) * 0x800 +
      ((w.toNat / 0x2000000) % 64) * 32 + ((w.toNat / 256) % 16) * 2 := by omega
  rw [hraw]
  have hs01 : w.toNat / 0x80000000 = 0 ∨ w.toNat / 0x80000000 = 1 := by omega
  rcases hs01 with h0 | h1
  · rw [h0]; simp only [Nat.zero_mul, Nat.zero_add]
    have hlt12 : ¬(((w.toNat / 128) % 2) * 0x800 + ((w.toNat / 0x2000000) % 64) * 32 +
        ((w.toNat / 256) % 16) * 2 ≥ 2 ^ 12) := by omega
    simp only [hlt12, ↓reduceIte]; omega
  · rw [h1]; simp only [Nat.one_mul]
    have hge12 : 0x1000 + ((w.toNat / 128) % 2) * 0x800 + ((w.toNat / 0x2000000) % 64) * 32 +
        ((w.toNat / 256) % 16) * 2 ≥ 2 ^ 12 := by omega
    simp only [hge12, ↓reduceIte]; omega

private theorem bv_extractLsb'_append_hi {m n s len : Nat} (a : BitVec m) (b : BitVec n)
    (hs : n ≤ s) :
    (a ++ b).extractLsb' s len = a.extractLsb' (s - n) len := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_append]
  have hge : ¬(s + i < n) := by omega
  simp [hge, show s + i - n = s - n + i by omega]

private theorem bv_extractLsb'_append_lo {m n s len : Nat} (a : BitVec m) (b : BitVec n)
    (h : s + len ≤ n) :
    (a ++ b).extractLsb' s len = b.extractLsb' s len := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_append]
  have hlt : s + i < n := by omega
  simp [hlt]

private theorem bv_extractLsb'_self {n : Nat} (a : BitVec n) : a.extractLsb' 0 n = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem rvImmJ_encJ (imm : BitVec 21) (rd : BitVec 5) (hEven : imm.getLsbD 0 = false) :
    rvImmJ (encJ imm rd) = Int64.ofBitVec (imm.signExtend 64) := by
  unfold rvImmJ
  have h31 : (encJ imm rd).extractLsb' 31 1 = imm.extractLsb' 20 1 := by
    unfold encJ; rw [bv_extractLsb'_append_hi _ _ (by decide)]; exact bv_extractLsb'_self _
  have h21 : (encJ imm rd).extractLsb' 21 10 = imm.extractLsb' 1 10 := by
    unfold encJ
    rw [bv_extractLsb'_append_lo _ _ (by decide), bv_extractLsb'_append_hi _ _ (by decide)]
    exact bv_extractLsb'_self _
  have h20 : (encJ imm rd).extractLsb' 20 1 = imm.extractLsb' 11 1 := by
    unfold encJ
    rw [bv_extractLsb'_append_lo _ _ (by decide), bv_extractLsb'_append_lo _ _ (by decide),
      bv_extractLsb'_append_hi _ _ (by decide)]; exact bv_extractLsb'_self _
  have h12 : (encJ imm rd).extractLsb' 12 8 = imm.extractLsb' 12 8 := by
    unfold encJ
    rw [bv_extractLsb'_append_lo _ _ (by decide), bv_extractLsb'_append_lo _ _ (by decide),
      bv_extractLsb'_append_lo _ _ (by decide), bv_extractLsb'_append_hi _ _ (by decide)]
    exact bv_extractLsb'_self _
  dsimp only
  rw [h31, h12, h20, h21]
  congr 1; congr 1
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h1 : i < 1
  · have hi0 : i = 0 := by omega
    subst hi0
    simp only [show (0 : Nat) < 1 from by decide, show (0 : Nat) < 11 from by decide,
      show (0 : Nat) < 12 from by decide, show (0 : Nat) < 20 from by decide, ↓reduceIte]
    exact hEven.symm
  · by_cases h11 : i < 11
    · simp only [show i < 11 by omega, show i < 12 by omega, show i < 20 by omega, h1, ↓reduceIte,
        show i - 1 < 10 by omega, decide_true, Bool.true_and, show 1 + (i - 1) = i by omega]
    · by_cases h12' : i < 12
      · simp only [h11, show i < 12 by omega, show i < 20 by omega, ↓reduceIte,
          show i - 11 < 1 by omega, decide_true, Bool.true_and, show 11 + (i - 11) = i by omega]
      · by_cases h20' : i < 20
        · simp only [h12', show i < 20 by omega, ↓reduceIte,
            show i - 12 < 8 by omega, decide_true, Bool.true_and, show 12 + (i - 12) = i by omega]
        · simp only [h20', ↓reduceIte,
            show i - 20 < 1 by omega, decide_true, Bool.true_and, show 20 + (i - 20) = i by omega]

private theorem rvImmB_encB (imm : BitVec 13) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
  (hEven : imm.getLsbD 0 = false) :
    rvImmB (encB imm rs2 rs1 f3) = Int64.ofBitVec (imm.signExtend 64) := by
  unfold rvImmB
  have h31 : (encB imm rs2 rs1 f3).extractLsb' 31 1 = imm.extractLsb' 12 1 := by
    unfold encB; rw [bv_extractLsb'_append_hi _ _ (by decide)]; exact bv_extractLsb'_self _
  have h25 : (encB imm rs2 rs1 f3).extractLsb' 25 6 = imm.extractLsb' 5 6 := by
    unfold encB
    rw [bv_extractLsb'_append_lo _ _ (by decide), bv_extractLsb'_append_hi _ _ (by decide)]
    exact bv_extractLsb'_self _
  have h8 : (encB imm rs2 rs1 f3).extractLsb' 8 4 = imm.extractLsb' 1 4 := by
    unfold encB
    rw [bv_extractLsb'_append_lo _ _ (by decide), bv_extractLsb'_append_lo _ _ (by decide),
      bv_extractLsb'_append_lo _ _ (by decide), bv_extractLsb'_append_lo _ _ (by decide),
      bv_extractLsb'_append_lo _ _ (by decide), bv_extractLsb'_append_hi _ _ (by decide)]
    exact bv_extractLsb'_self _
  have h7 : (encB imm rs2 rs1 f3).extractLsb' 7 1 = imm.extractLsb' 11 1 := by
    unfold encB
    rw [bv_extractLsb'_append_lo _ _ (by decide), bv_extractLsb'_append_lo _ _ (by decide),
      bv_extractLsb'_append_lo _ _ (by decide), bv_extractLsb'_append_lo _ _ (by decide),
      bv_extractLsb'_append_lo _ _ (by decide), bv_extractLsb'_append_lo _ _ (by decide),
      bv_extractLsb'_append_hi _ _ (by decide)]; exact bv_extractLsb'_self _
  dsimp only
  rw [h31, h7, h25, h8]
  congr 1; congr 1
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h1 : i < 1
  · have hi0 : i = 0 := by omega
    subst hi0
    simp only [show (0 : Nat) < 1 from by decide, show (0 : Nat) < 5 from by decide,
      show (0 : Nat) < 11 from by decide, show (0 : Nat) < 12 from by decide, ↓reduceIte]
    exact hEven.symm
  · by_cases h5 : i < 5
    · simp only [show i < 5 by omega, show i < 11 by omega, show i < 12 by omega, h1, ↓reduceIte,
        show i - 1 < 4 by omega, decide_true, Bool.true_and, show 1 + (i - 1) = i by omega]
    · by_cases h11 : i < 11
      · simp only [h5, show i < 11 by omega, show i < 12 by omega, ↓reduceIte,
          show i - 5 < 6 by omega, decide_true, Bool.true_and, show 5 + (i - 5) = i by omega]
      · by_cases h12 : i < 12
        · simp only [h11, show i < 12 by omega, ↓reduceIte,
            show i - 11 < 1 by omega, decide_true, Bool.true_and, show 11 + (i - 11) = i by omega]
        · simp only [h12, ↓reduceIte,
            show i - 12 < 1 by omega, decide_true, Bool.true_and, show 12 + (i - 12) = i by omega]

private theorem signExtend_signExtend {a b c : Nat} (ha1 : 1 ≤ a) (hab : a ≤ b) (_hbc : b ≤ c)
  (x : BitVec a) :
    (x.signExtend b).signExtend c = x.signExtend c := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and]
  by_cases hia : i < a
  · simp [hia, show i < b by omega]
  · by_cases hib : i < b
    · simp [hia, hib]
    · simp only [hia, hib, ↓reduceIte, BitVec.msb_signExtend]
      by_cases hba : b ≤ a
      · have hEq : b = a := by omega
        subst hEq; simp [show 0 < b by omega, BitVec.getMsbD_eq_getLsbD, BitVec.msb_eq_getLsbD_last]
      · simp [show 0 < b by omega, hba]

private theorem cImmJ32Nat_eq (h : BitVec 16) (rd : BitVec 5) :
    let raw12 : BitVec 12 :=
      h.extractLsb' 12 1 ++ (h.extractLsb' 8 1 ++ (h.extractLsb' 9 2 ++ (h.extractLsb' 6 1 ++
       (h.extractLsb' 7 1 ++ (h.extractLsb' 2 1 ++ (h.extractLsb' 11 1 ++
         (h.extractLsb' 3 3 ++ 0#1)))))))
    ((rvImmJ (encJ (raw12.signExtend 21) rd)).toBitVec.setWidth 32).toNat = cImmJ32Nat h.toNat := by
  intro raw12
  have hEv : (raw12.signExtend 21).getLsbD 0 = false := by
    rw [BitVec.getLsbD_signExtend]
    simp only [show (0 : Nat) < 21 from by decide, show (0 : Nat) < 12 from by decide, decide_true,
      Bool.true_and, ↓reduceIte]
    simp only [raw12, BitVec.getLsbD_append]
    rfl
  rw [rvImmJ_encJ _ rd hEv, signExtend_signExtend (by decide) (by decide) (by decide),
      bv_signExtend_64_setWidth_32 (by decide) (by decide)]
  unfold cImmJ32Nat
  have hraw : raw12.toNat =
      ((h.toNat / 4096) % 2) * 2048 + ((h.toNat / 256) % 2) * 1024 + ((h.toNat / 512) % 4) * 256 +
      ((h.toNat / 64) % 2) * 128 + ((h.toNat / 128) % 2) * 64 + ((h.toNat / 4) % 2) * 32 +
      ((h.toNat / 2048) % 2) * 16 + ((h.toNat / 8) % 8) * 2 := by
    change (h.extractLsb' 12 1 ++ (h.extractLsb' 8 1 ++ (h.extractLsb' 9 2 ++ (h.extractLsb' 6 1 ++
       (h.extractLsb' 7 1 ++ (h.extractLsb' 2 1 ++ (h.extractLsb' 11 1 ++
         (h.extractLsb' 3 3 ++ 0#1)))))))).toNat = _
    repeat rw [bv_append_toNat]
    simp only [bv_extractLsb'_toNat, BitVec.toNat_ofNat, Nat.reduceAdd, Nat.reducePow, Nat.zero_mod,
      Nat.zero_add]
    ac_rfl
  rw [hraw]; simp only [natDiv_eq, natMod_eq, natAdd_eq, natMul_eq]
  have hs01 : (h.toNat / 4096) % 2 = 0 ∨ (h.toNat / 4096) % 2 = 1 := by omega
  rcases hs01 with h0 | h1
  · rw [h0]; simp only [Nat.zero_mul, Nat.zero_add]
    have hlt11 : ¬(((h.toNat / 256) % 2) * 1024 + ((h.toNat / 512) % 4) * 256 +
      ((h.toNat / 64) % 2) * 128 + ((h.toNat / 128) % 2) * 64 + ((h.toNat / 4) % 2) * 32 +
      ((h.toNat / 2048) % 2) * 16 + ((h.toNat / 8) % 8) * 2 ≥ 2 ^ 11) := by omega
    simp only [hlt11, ↓reduceIte]; omega
  · rw [h1]; simp only [Nat.one_mul]
    have hge11 : 2048 + ((h.toNat / 256) % 2) * 1024 + ((h.toNat / 512) % 4) * 256 +
      ((h.toNat / 64) % 2) * 128 + ((h.toNat / 128) % 2) * 64 + ((h.toNat / 4) % 2) * 32 +
      ((h.toNat / 2048) % 2) * 16 + ((h.toNat / 8) % 8) * 2 ≥ 2 ^ 11 := by omega
    simp only [hge11, ↓reduceIte]; omega

private theorem cImmB32Nat_eq (h : BitVec 16) (rs2 rs1 : BitVec 5) (f3 : BitVec 3) :
    let raw9 : BitVec 9 :=
      h.extractLsb' 12 1 ++ (h.extractLsb' 5 2 ++ (h.extractLsb' 2 1 ++ (h.extractLsb' 10 2 ++
       (h.extractLsb' 3 2 ++ 0#1))))
    ((rvImmB (encB (raw9.signExtend 13) rs2 rs1 f3)).toBitVec.setWidth 32).toNat =
      cImmB32Nat h.toNat := by
  intro raw9
  have hEv : (raw9.signExtend 13).getLsbD 0 = false := by
    rw [BitVec.getLsbD_signExtend]
    simp only [show (0 : Nat) < 13 from by decide, show (0 : Nat) < 9 from by decide, decide_true,
      Bool.true_and, ↓reduceIte]
    simp only [raw9, BitVec.getLsbD_append]
    rfl
  rw [rvImmB_encB _ rs2 rs1 f3 hEv, signExtend_signExtend (by decide) (by decide) (by decide),
      bv_signExtend_64_setWidth_32 (by decide) (by decide)]
  unfold cImmB32Nat
  have hraw : raw9.toNat =
      ((h.toNat / 4096) % 2) * 256 + ((h.toNat / 32) % 4) * 64 + ((h.toNat / 4) % 2) * 32 +
      ((h.toNat / 1024) % 4) * 8 + ((h.toNat / 8) % 4) * 2 := by
    change (h.extractLsb' 12 1 ++ (h.extractLsb' 5 2 ++ (h.extractLsb' 2 1 ++ (h.extractLsb' 10 2 ++
       (h.extractLsb' 3 2 ++ 0#1))))).toNat = _
    repeat rw [bv_append_toNat]
    simp only [bv_extractLsb'_toNat, BitVec.toNat_ofNat, Nat.reduceAdd, Nat.reducePow, Nat.zero_mod,
      Nat.zero_add]
    ac_rfl
  rw [hraw]; simp only [natDiv_eq, natMod_eq, natAdd_eq, natMul_eq]
  have hs01 : (h.toNat / 4096) % 2 = 0 ∨ (h.toNat / 4096) % 2 = 1 := by omega
  rcases hs01 with h0 | h1
  · rw [h0]; simp only [Nat.zero_mul, Nat.zero_add]
    have hlt8 : ¬(((h.toNat / 32) % 4) * 64 + ((h.toNat / 4) % 2) * 32 +
      ((h.toNat / 1024) % 4) * 8 + ((h.toNat / 8) % 4) * 2 ≥ 2 ^ 8) := by omega
    simp only [hlt8, ↓reduceIte]; omega
  · rw [h1]; simp only [Nat.one_mul]
    have hge8 : 256 + ((h.toNat / 32) % 4) * 64 + ((h.toNat / 4) % 2) * 32 +
      ((h.toNat / 1024) % 4) * 8 + ((h.toNat / 8) % 4) * 2 ≥ 2 ^ 8 := by omega
    simp only [hge8, ↓reduceIte]; omega

/-! ### Decoder Classification (`decode32`, `decode16`) & Single-Step `Boot0Step` Effect Closure -/

/-- Control-flow / `mtvec` effect classification of a decoded `Operation`. -/
inductive OpCfClass where
  | fallthroughNoMtvec
  | auipc (rd : Reg) (imm : Int64)
  | jal (rd : Reg) (imm : Int64)
  | jalr (rd rs1 : Reg) (imm : Int64)
  | branch (imm : Int64)
  | csrMtvec (op : Operation)
  | mret
  | trap

@[expose] def classifyOp : Operation → OpCfClass
  | .AUIPC rd t => match t with | .int64 imm => .auipc rd imm | _ => .fallthroughNoMtvec
  | .JAL rd t => match t with | .int64 imm => .jal rd imm | _ => .trap
  | .JALR rd rs1 t => match t with | .int64 imm => .jalr rd rs1 imm | _ => .trap
  | .BEQ _ _ t | .BNE _ _ t | .BLT _ _ t | .BGE _ _ t
  | .BLTU _ _ t | .BGEU _ _ t => match t with | .int64 imm => .branch imm | _ => .trap
  | .MRET => .mret
  | .ECALL | .EBREAK => .trap
  | op@(.CSRRW _ _ csr) | op@(.CSRRS _ _ csr) | op@(.CSRRC _ _ csr)
  | op@(.CSRRWI _ _ csr) | op@(.CSRRSI _ _ csr) | op@(.CSRRCI _ _ csr) =>
    if csr == 0x305#12 then .csrMtvec op else .fallthroughNoMtvec
  | _ => .fallthroughNoMtvec

theorem rvOpcode_toNat (w : BitVec 32) : (rvOpcode w).toNat = w.toNat % 128 := by
  unfold rvOpcode; rw [bv_extractLsb'_toNat]; simp only [Nat.pow_zero, Nat.div_one]

private theorem rvFunct3_toNat (w : BitVec 32) : (rvFunct3 w).toNat = (w.toNat / 4096) % 8 := by
  unfold rvFunct3; rw [bv_extractLsb'_toNat]

private theorem rvRd_toNat (w : BitVec 32) : (rvRd w).toNat = (w.toNat / 128) % 32 := by
  unfold rvRd; rw [bv_extractLsb'_toNat]

private theorem rvRs1_toNat (w : BitVec 32) : (rvRs1 w).toNat = (w.toNat / 32768) % 32 := by
  unfold rvRs1; rw [bv_extractLsb'_toNat]

private theorem rvImmU_shl12 (w : BitVec 32) :
    (((rvImmU w).toBitVec.setWidth 32) <<< 12).toNat = w.toNat - w.toNat % 4096 := by
  unfold rvImmU
  have hlt := w.isLt
  have hex : (w.extractLsb' 12 20).toNat = w.toNat / 4096 := by
    rw [bv_extractLsb'_toNat]
    have hdiv : w.toNat / 2 ^ 12 < 2 ^ 20 := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)
    rw [Nat.mod_eq_of_lt hdiv]
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth]
  have h64 : (Int64.ofNat (w.extractLsb' 12 20).toNat).toBitVec.toNat = w.toNat / 4096 := by
    rw [hex]; change (w.toNat / 4096) % 2 ^ 64 = w.toNat / 4096
    exact Nat.mod_eq_of_lt (by omega)
  rw [h64, Nat.mod_eq_of_lt (show w.toNat / 4096 < 2 ^ 32 by omega), Nat.shiftLeft_eq]
  have hmul : (w.toNat / 4096) * 2 ^ 12 = w.toNat - w.toNat % 4096 := by omega
  rw [hmul, Nat.mod_eq_of_lt (by omega)]

private theorem ite_some_elim {α : Type} {c : Bool} {a b : Option α} {x : α}
    (h : (if c = true then a else b) = some x) :
    (c = true ∧ a = some x) ∨ (c = false ∧ b = some x) := by
  cases c with
  | true => exact Or.inl ⟨rfl, h⟩
  | false => exact Or.inr ⟨rfl, h⟩

theorem decodeBranch_classify {w : BitVec 32} {op : Operation}
    (h : decodeBranch w = some ⟨op⟩) :
    classifyOp op = .branch (rvImmB w) := by
  unfold decodeBranch at h; dsimp only at h
  split at h; · injection h with hi; injection hi with ho; subst ho; rfl
  split at h; · injection h with hi; injection hi with ho; subst ho; rfl
  split at h; · injection h with hi; injection hi with ho; subst ho; rfl
  split at h; · injection h with hi; injection hi with ho; subst ho; rfl
  split at h; · injection h with hi; injection hi with ho; subst ho; rfl
  split at h; · injection h with hi; injection hi with ho; subst ho; rfl
  cases h

private theorem decodeLoad_nonCf {w : BitVec 32} {op : Operation}
    (h : decodeLoad .RV32 w = some ⟨op⟩) : classifyOp op = .fallthroughNoMtvec := by
  unfold decodeLoad at h; dsimp only at h
  split at h; · injection h with hi; injection hi with ho; subst ho; rfl
  split at h; · injection h with hi; injection hi with ho; subst ho; rfl
  split at h; · injection h with hi; injection hi with ho; subst ho; rfl
  split at h; · cases h
  split at h; · injection h with hi; injection hi with ho; subst ho; rfl
  split at h; · injection h with hi; injection hi with ho; subst ho; rfl
  split at h; · cases h
  cases h

private theorem decodeStore_nonCf {w : BitVec 32} {op : Operation}
    (h : decodeStore .RV32 w = some ⟨op⟩) : classifyOp op = .fallthroughNoMtvec := by
  unfold decodeStore at h; dsimp only at h
  split at h; · injection h with hi; injection hi with ho; subst ho; rfl
  split at h; · injection h with hi; injection hi with ho; subst ho; rfl
  split at h; · injection h with hi; injection hi with ho; subst ho; rfl
  split at h; · cases h
  cases h

private theorem decodeOpImm_nonCf {w : BitVec 32} {op : Operation}
    (h : decodeOpImm .RV32 w = some ⟨op⟩) : classifyOp op = .fallthroughNoMtvec := by
  unfold decodeOpImm at h; dsimp only at h
  split at h; · injection h with hi; injection hi with ho; subst ho; rfl
  split at h; · injection h with hi; injection hi with ho; subst ho; rfl
  split at h; · injection h with hi; injection hi with ho; subst ho; rfl
  split at h; · injection h with hi; injection hi with ho; subst ho; rfl
  split at h; · injection h with hi; injection hi with ho; subst ho; rfl
  split at h; · injection h with hi; injection hi with ho; subst ho; rfl
  split at h
  · split at h; · injection h with hi; injection hi with ho; subst ho; rfl
    · cases h
  split at h
  · split at h; · injection h with hi; injection hi with ho; subst ho; rfl
    split at h; · injection h with hi; injection hi with ho; subst ho; rfl
    cases h
  cases h

private theorem decodeOpReg_nonCf {w : BitVec 32} {op : Operation}
    (h : decodeOpReg w = some ⟨op⟩) : classifyOp op = .fallthroughNoMtvec := by
  unfold decodeOpReg at h; dsimp only at h
  split at h
  · split at h; · injection h with hi; injection hi with ho; subst ho; rfl
    split at h; · injection h with hi; injection hi with ho; subst ho; rfl
    split at h; · injection h with hi; injection hi with ho; subst ho; rfl
    split at h; · injection h with hi; injection hi with ho; subst ho; rfl
    split at h; · injection h with hi; injection hi with ho; subst ho; rfl
    split at h; · injection h with hi; injection hi with ho; subst ho; rfl
    split at h; · injection h with hi; injection hi with ho; subst ho; rfl
    injection h with hi; injection hi with ho; subst ho; rfl
  split at h
  · split at h; · injection h with hi; injection hi with ho; subst ho; rfl
    split at h; · injection h with hi; injection hi with ho; subst ho; rfl
    cases h
  split at h
  · split at h; · injection h with hi; injection hi with ho; subst ho; rfl
    split at h; · injection h with hi; injection hi with ho; subst ho; rfl
    split at h; · injection h with hi; injection hi with ho; subst ho; rfl
    split at h; · injection h with hi; injection hi with ho; subst ho; rfl
    split at h; · injection h with hi; injection hi with ho; subst ho; rfl
    split at h; · injection h with hi; injection hi with ho; subst ho; rfl
    split at h; · injection h with hi; injection hi with ho; subst ho; rfl
    injection h with hi; injection hi with ho; subst ho; rfl
  cases h

private theorem decodeMiscMem_nonCf {w : BitVec 32} {op : Operation}
    (h : decodeMiscMem w = some ⟨op⟩) : classifyOp op = .fallthroughNoMtvec := by
  unfold decodeMiscMem at h; dsimp only at h
  split at h; · injection h with hi; injection hi with ho; subst ho; rfl
  split at h; · injection h with hi; injection hi with ho; subst ho; rfl
  split at h; · injection h with hi; injection hi with ho; subst ho; rfl
  cases h

private theorem decodeAmo_nonCf {w : BitVec 32} {op : Operation}
    (h : decodeAmo w = some ⟨op⟩) : classifyOp op = .fallthroughNoMtvec := by
  unfold decodeAmo at h; dsimp only at h
  rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
      · injection h with hi; injection hi with ho; subst ho; rfl
      · cases h
    rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
    · injection h with hi; injection hi with ho; subst ho; rfl
    rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
    · injection h with hi; injection hi with ho; subst ho; rfl
    rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
    · injection h with hi; injection hi with ho; subst ho; rfl
    rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
    · injection h with hi; injection hi with ho; subst ho; rfl
    rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
    · injection h with hi; injection hi with ho; subst ho; rfl
    rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
    · injection h with hi; injection hi with ho; subst ho; rfl
    rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
    · injection h with hi; injection hi with ho; subst ho; rfl
    rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
    · injection h with hi; injection hi with ho; subst ho; rfl
    rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
    · injection h with hi; injection hi with ho; subst ho; rfl
    rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
    · injection h with hi; injection hi with ho; subst ho; rfl
    cases h
  · cases h

theorem decode32_classify {w : BitVec 32} {op : Operation}
    (h : decode32 .RV32 w = some ⟨op⟩) :
    match classifyOp op with
    | .fallthroughNoMtvec => True
    | .auipc rd imm =>
      w.toNat % 128 = 0x17 ∧
      rd = Reg.ofBitVec5 (BitVec.ofNat 5 ((w.toNat / 128) % 32)) ∧
      ((imm.toBitVec.setWidth 32) <<< 12).toNat = w.toNat - w.toNat % 4096
    | .jal rd imm =>
      w.toNat % 128 = 0x6f ∧
      rd = Reg.ofBitVec5 (BitVec.ofNat 5 ((w.toNat / 128) % 32)) ∧
      (imm.toBitVec.setWidth 32).toNat = immJ32Nat w.toNat
    | .jalr rd rs1 imm =>
      w.toNat % 128 = 0x67 ∧ (w.toNat / 4096) % 8 = 0 ∧
      rd = Reg.ofBitVec5 (BitVec.ofNat 5 ((w.toNat / 128) % 32)) ∧
      rs1 = Reg.ofBitVec5 (BitVec.ofNat 5 ((w.toNat / 32768) % 32)) ∧
      (imm.toBitVec.setWidth 32).toNat = immI32Nat w.toNat
    | .branch imm =>
      w.toNat % 128 = 0x63 ∧ (imm.toBitVec.setWidth 32).toNat = immB32Nat w.toNat
    | .csrMtvec _ =>
      w.toNat % 128 = 0x73 ∧ (w.toNat / 4096) % 8 ≠ 0 ∧ w.toNat / 0x100000 = 0x305
    | .mret => w.toNat = 0x30200073
    | .trap => True := by
  unfold decode32 at h; dsimp only at h
  have hOpEq : ∀ k : BitVec 7, (rvOpcode w == k) = true → w.toNat % 128 = k.toNat := by
    intro k hk; rw [← rvOpcode_toNat, beq_iff_eq.mp hk]
  have hRdEq : rvRd w = BitVec.ofNat 5 ((w.toNat / 128) % 32) := by
    apply BitVec.eq_of_toNat_eq
    rw [rvRd_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  have hRs1Eq : rvRs1 w = BitVec.ofNat 5 ((w.toNat / 32768) % 32) := by
    apply BitVec.eq_of_toNat_eq
    rw [rvRs1_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
  · injection h with hi; injection hi with ho; subst ho; trivial
  rcases ite_some_elim h with ⟨hAu, h⟩ | ⟨_, h⟩
  · injection h with hi; injection hi with ho; subst ho
    exact ⟨hOpEq _ hAu, by rw [hRdEq], rvImmU_shl12 w⟩
  rcases ite_some_elim h with ⟨hJal, h⟩ | ⟨_, h⟩
  · injection h with hi; injection hi with ho; subst ho
    exact ⟨hOpEq _ hJal, by rw [hRdEq], immJ32Nat_eq w⟩
  rcases ite_some_elim h with ⟨hJalr, h⟩ | ⟨_, h⟩
  · rcases ite_some_elim h with ⟨hf3, h⟩ | ⟨_, h⟩
    · injection h with hi; injection hi with ho; subst ho
      exact ⟨hOpEq _ hJalr, by rw [← rvFunct3_toNat, beq_iff_eq.mp hf3]; rfl,
             by rw [hRdEq], by rw [hRs1Eq], immI32Nat_eq w⟩
    · cases h
  rcases ite_some_elim h with ⟨hBr, h⟩ | ⟨_, h⟩
  · rw [decodeBranch_classify h]; exact ⟨hOpEq _ hBr, immB32Nat_eq w⟩
  rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩; · rw [decodeLoad_nonCf h]; trivial
  rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩; · rw [decodeStore_nonCf h]; trivial
  rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩; · rw [decodeOpImm_nonCf h]; trivial
  rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩; · unfold decodeOpImm32 at h; cases h
  rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩; · rw [decodeOpReg_nonCf h]; trivial
  rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩; · unfold decodeOpReg32 at h; cases h
  rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩; · rw [decodeMiscMem_nonCf h]; trivial
  rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩; · rw [decodeAmo_nonCf h]; trivial
  rcases ite_some_elim h with ⟨hSys, h⟩ | ⟨_, h⟩
  · have hOp := hOpEq _ hSys
    unfold decodeSystem at h; dsimp only at h
    rcases ite_some_elim h with ⟨_, h⟩ | ⟨hnf0, h⟩
    · rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
      · injection h with hi; injection hi with ho; subst ho; trivial
      rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
      · injection h with hi; injection hi with ho; subst ho; trivial
      rcases ite_some_elim h with ⟨hm, h⟩ | ⟨_, h⟩
      · injection h with hi; injection hi with ho; subst ho
        exact congrArg BitVec.toNat (beq_iff_eq.mp hm)
      rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
      · injection h with hi; injection hi with ho; subst ho; trivial
      cases h
    · have hf3Ne : (w.toNat / 4096) % 8 ≠ 0 := by
        intro hz
        have h0 : rvFunct3 w = 0#3 := BitVec.eq_of_toNat_eq (by rw [rvFunct3_toNat]; exact hz)
        rw [h0] at hnf0; cases hnf0
      have hCsrNat : (w.extractLsb' 20 12).toNat = w.toNat / 0x100000 := by
        rw [bv_extractLsb'_toNat]; have hlt := w.isLt
        rw [Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega))]
      have hCsrCase : ∀ (op' : Operation),
          classifyOp op' = (if w.extractLsb' 20 12 == 0x305#12 then .csrMtvec op' else
            .fallthroughNoMtvec) →
          match classifyOp op' with
          | .fallthroughNoMtvec => True
          | .auipc rd imm =>
            w.toNat % 128 = 0x17 ∧ rd = Reg.ofBitVec5 (BitVec.ofNat 5 ((w.toNat / 128) % 32)) ∧
              ((imm.toBitVec.setWidth 32) <<< 12).toNat = w.toNat - w.toNat % 4096
          | .jal rd imm =>
            w.toNat % 128 = 0x6f ∧ rd = Reg.ofBitVec5 (BitVec.ofNat 5 ((w.toNat / 128) % 32)) ∧
              (imm.toBitVec.setWidth 32).toNat = immJ32Nat w.toNat
          | .jalr rd rs1 imm =>
            w.toNat % 128 = 0x67 ∧ (w.toNat / 4096) % 8 = 0 ∧ rd =
              Reg.ofBitVec5 (BitVec.ofNat 5 ((w.toNat / 128) % 32)) ∧ rs1 =
              Reg.ofBitVec5 (BitVec.ofNat 5 ((w.toNat / 32768) % 32)) ∧
              (imm.toBitVec.setWidth 32).toNat = immI32Nat w.toNat
          | .branch imm =>
            w.toNat % 128 = 0x63 ∧ (imm.toBitVec.setWidth 32).toNat = immB32Nat w.toNat
          | .csrMtvec _ =>
            w.toNat % 128 = 0x73 ∧ (w.toNat / 4096) % 8 ≠ 0 ∧ w.toNat / 0x100000 = 0x305
          | .mret => w.toNat = 0x30200073
          | .trap => True := by
        intro op' hcl
        rw [hcl]
        by_cases h305 : (w.extractLsb' 20 12 == 0x305#12) = true
        · simp only [h305, ↓reduceIte]; refine ⟨hOp, hf3Ne, ?_⟩
          rw [← hCsrNat, beq_iff_eq.mp h305]; rfl
        · simp only [h305]; trivial
      rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
      · injection h with hi; injection hi with ho; subst ho; exact hCsrCase _ rfl
      rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
      · injection h with hi; injection hi with ho; subst ho; exact hCsrCase _ rfl
      rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
      · injection h with hi; injection hi with ho; subst ho; exact hCsrCase _ rfl
      rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
      · injection h with hi; injection hi with ho; subst ho; exact hCsrCase _ rfl
      rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
      · injection h with hi; injection hi with ho; subst ho; exact hCsrCase _ rfl
      rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
      · injection h with hi; injection hi with ho; subst ho; exact hCsrCase _ rfl
      cases h
  · cases h

private def isInt64Expr : ConstExpr → Prop
  | .int64 _ => True
  | _ => False

private def OpTargetsInt64 : Operation → Prop
  | .JAL _ t | .JALR _ _ t | .BEQ _ _ t | .BNE _ _ t
  | .BLT _ _ t | .BGE _ _ t | .BLTU _ _ t | .BGEU _ _ t => isInt64Expr t
  | _ => True

private theorem opTargetsInt64_of_nonCf {op : Operation}
    (h : classifyOp op = .fallthroughNoMtvec) : OpTargetsInt64 op := by
  cases op with
  | JAL _ t | JALR _ _ t | BEQ _ _ t | BNE _ _ t | BLT _ _ t | BGE _ _ t | BLTU _ _ t
  | BGEU _ _ t =>
    cases t <;> cases h
  | _ => trivial

private theorem decode32_targets_int64 {w : BitVec 32} {op : Operation}
    (h : decode32 .RV32 w = some ⟨op⟩) : OpTargetsInt64 op := by
  unfold decode32 at h; dsimp only at h
  rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
  · injection h with hi; injection hi with ho; subst ho; trivial
  rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
  · injection h with hi; injection hi with ho; subst ho; trivial
  rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
  · injection h with hi; injection hi with ho; subst ho; trivial
  rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
    · injection h with hi; injection hi with ho; subst ho; trivial
    · cases h
  rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
  · unfold decodeBranch at h; dsimp only at h
    rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
    · injection h with hi; injection hi with ho; subst ho; trivial
    rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
    · injection h with hi; injection hi with ho; subst ho; trivial
    rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
    · injection h with hi; injection hi with ho; subst ho; trivial
    rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
    · injection h with hi; injection hi with ho; subst ho; trivial
    rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
    · injection h with hi; injection hi with ho; subst ho; trivial
    rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
    · injection h with hi; injection hi with ho; subst ho; trivial
    cases h
  rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩; · exact opTargetsInt64_of_nonCf (decodeLoad_nonCf h)
  rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩; · exact opTargetsInt64_of_nonCf (decodeStore_nonCf h)
  rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩; · exact opTargetsInt64_of_nonCf (decodeOpImm_nonCf h)
  rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩; · unfold decodeOpImm32 at h; cases h
  rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩; · exact opTargetsInt64_of_nonCf (decodeOpReg_nonCf h)
  rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩; · unfold decodeOpReg32 at h; cases h
  rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
  · exact opTargetsInt64_of_nonCf (decodeMiscMem_nonCf h)
  rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩; · exact opTargetsInt64_of_nonCf (decodeAmo_nonCf h)
  rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
  · unfold decodeSystem at h; dsimp only at h
    rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
      · injection h with hi; injection hi with ho; subst ho; trivial
      rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
      · injection h with hi; injection hi with ho; subst ho; trivial
      rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
      · injection h with hi; injection hi with ho; subst ho; trivial
      rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
      · injection h with hi; injection hi with ho; subst ho; trivial
      cases h
    · rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
      · injection h with hi; injection hi with ho; subst ho; trivial
      rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
      · injection h with hi; injection hi with ho; subst ho; trivial
      rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
      · injection h with hi; injection hi with ho; subst ho; trivial
      rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
      · injection h with hi; injection hi with ho; subst ho; trivial
      rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
      · injection h with hi; injection hi with ho; subst ho; trivial
      rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
      · injection h with hi; injection hi with ho; subst ho; trivial
      cases h
  · cases h

private theorem boot0FetchDecode_targets_int64 {pc : BitVec 32} {sz : Nat} {op : Operation}
    (h : boot0FetchDecode pc = some (sz, ⟨op⟩)) : OpTargetsInt64 op := by
  unfold boot0FetchDecode fetchDecodeFast at h
  split at h
  · split at h
    · split at h
      · split at h
        · simp only [Option.map_eq_some_iff] at h; rcases h with ⟨⟨o⟩, hdo, hp⟩
          injection hp with _ hi; injection hi with ho; subst ho
          exact decode32_targets_int64 hdo
        · cases h
      · simp only [Option.map_eq_some_iff] at h; rcases h with ⟨⟨o⟩, hdo, hp⟩
        injection hp with _ hi; injection hi with ho; subst ho
        unfold decode16 at hdo
        cases he : expandRvc .RV32 _ with
        | none => rw [he] at hdo; cases hdo
        | some w =>
          rw [he] at hdo; simp only [Option.bind_some] at hdo; exact decode32_targets_int64 hdo
    · cases h
  · cases h

private theorem rvOpcode_encR (f7 : BitVec 7) (rs2 rs1 : BitVec 5) (f3 : BitVec 3) (rd : BitVec 5)
  (op : BitVec 7) :
    rvOpcode (encR f7 rs2 rs1 f3 rd op) = op := by
  unfold rvOpcode encR
  rw [bv_extractLsb'_append_lo _ _ (by decide), bv_extractLsb'_append_lo _ _ (by decide),
      bv_extractLsb'_append_lo _ _ (by decide), bv_extractLsb'_append_lo _ _ (by decide),
      bv_extractLsb'_append_lo _ _ (by decide)]
  exact bv_extractLsb'_self _

private theorem rvOpcode_encI (imm : BitVec 12) (rs1 : BitVec 5) (f3 : BitVec 3) (rd : BitVec 5)
  (op : BitVec 7) :
    rvOpcode (encI imm rs1 f3 rd op) = op := by
  unfold rvOpcode encI
  rw [bv_extractLsb'_append_lo _ _ (by decide), bv_extractLsb'_append_lo _ _ (by decide),
      bv_extractLsb'_append_lo _ _ (by decide), bv_extractLsb'_append_lo _ _ (by decide)]
  exact bv_extractLsb'_self _

private theorem rvOpcode_encS (imm : BitVec 12) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
  (op : BitVec 7) :
    rvOpcode (encS imm rs2 rs1 f3 op) = op := by
  unfold rvOpcode encS
  rw [bv_extractLsb'_append_lo _ _ (by decide), bv_extractLsb'_append_lo _ _ (by decide),
      bv_extractLsb'_append_lo _ _ (by decide), bv_extractLsb'_append_lo _ _ (by decide),
      bv_extractLsb'_append_lo _ _ (by decide)]
  exact bv_extractLsb'_self _

private theorem rvOpcode_encU (imm : BitVec 20) (rd : BitVec 5) (op : BitVec 7) :
    rvOpcode (encU imm rd op) = op := by
  unfold rvOpcode encU
  rw [bv_extractLsb'_append_lo _ _ (by decide), bv_extractLsb'_append_lo _ _ (by decide)]
  exact bv_extractLsb'_self _

theorem rvOpcode_encB (imm : BitVec 13) (rs2 rs1 : BitVec 5) (f3 : BitVec 3) :
    rvOpcode (encB imm rs2 rs1 f3) = opBranch := by
  unfold rvOpcode encB
  rw [bv_extractLsb'_append_lo _ _ (by decide), bv_extractLsb'_append_lo _ _ (by decide),
      bv_extractLsb'_append_lo _ _ (by decide), bv_extractLsb'_append_lo _ _ (by decide),
      bv_extractLsb'_append_lo _ _ (by decide), bv_extractLsb'_append_lo _ _ (by decide),
      bv_extractLsb'_append_lo _ _ (by decide)]
  exact bv_extractLsb'_self _

theorem rvOpcode_encJ (imm : BitVec 21) (rd : BitVec 5) :
    rvOpcode (encJ imm rd) = opJal := by
  unfold rvOpcode encJ
  rw [bv_extractLsb'_append_lo _ _ (by decide), bv_extractLsb'_append_lo _ _ (by decide),
      bv_extractLsb'_append_lo _ _ (by decide), bv_extractLsb'_append_lo _ _ (by decide),
      bv_extractLsb'_append_lo _ _ (by decide)]
  exact bv_extractLsb'_self _

theorem decode32_encI_jalr (rs1 rd : BitVec 5) :
    decode32 .RV32 (encI 0#12 rs1 0#3 rd opJalr) =
      some ⟨.JALR (Reg.ofBitVec5 rd) (Reg.ofBitVec5 rs1) (.int64 0)⟩ := by
  unfold decode32
  rw [rvOpcode_encI]
  have hf3 : rvFunct3 (encI 0#12 rs1 0#3 rd opJalr) = 0#3 := by
    unfold rvFunct3 encI
    rw [bv_extractLsb'_append_lo _ _ (by decide), bv_extractLsb'_append_lo _ _ (by decide),
        bv_extractLsb'_append_hi _ _ (by decide)]
    exact bv_extractLsb'_self _
  have hrd : rvRd (encI 0#12 rs1 0#3 rd opJalr) = rd := by
    unfold rvRd encI
    rw [bv_extractLsb'_append_lo _ _ (by decide), bv_extractLsb'_append_lo _ _ (by decide),
        bv_extractLsb'_append_lo _ _ (by decide), bv_extractLsb'_append_hi _ _ (by decide)]
    exact bv_extractLsb'_self _
  have hrs1 : rvRs1 (encI 0#12 rs1 0#3 rd opJalr) = rs1 := by
    unfold rvRs1 encI
    rw [bv_extractLsb'_append_lo _ _ (by decide), bv_extractLsb'_append_hi _ _ (by decide)]
    exact bv_extractLsb'_self _
  have himm : rvImmI (encI 0#12 rs1 0#3 rd opJalr) = 0 := by
    unfold rvImmI
    have h20 : (encI 0#12 rs1 0#3 rd opJalr).extractLsb' 20 12 = 0#12 := by
      unfold encI; rw [bv_extractLsb'_append_hi _ _ (by decide)]; exact bv_extractLsb'_self _
    rw [h20]; rfl
  simp only [show (opJalr == opLui) = false from rfl, show (opJalr == opAuipc) = false from rfl,
    show (opJalr == opJal) = false from rfl, show (opJalr == opJalr) = true from rfl,
    Bool.false_eq_true, ↓reduceIte, hf3, hrd, hrs1, himm]; rfl

private theorem decode32_nonCf_of_op {w : BitVec 32} {op : Operation}
    (h : decode32 .RV32 w = some ⟨op⟩)
    (hOp : rvOpcode w = opImm ∨ rvOpcode w = opLoad ∨ rvOpcode w = opStore ∨ rvOpcode w = opLui ∨
      rvOpcode w = opReg) :
    classifyOp op = .fallthroughNoMtvec := by
  unfold decode32 at h
  rcases hOp with h1 | h1 | h1 | h1 | h1 <;> rw [h1] at h
  · simp only [show (opImm == opLui) = false from rfl, show (opImm == opAuipc) = false from rfl,
      show (opImm == opJal) = false from rfl, show (opImm == opJalr) = false from rfl,
      show (opImm == opBranch) = false from rfl, show (opImm == opLoad) = false from rfl,
      show (opImm == opStore) = false from rfl, show (opImm == opImm) = true from rfl,
      Bool.false_eq_true, ↓reduceIte] at h
    exact decodeOpImm_nonCf h
  · simp only [show (opLoad == opLui) = false from rfl, show (opLoad == opAuipc) = false from rfl,
      show (opLoad == opJal) = false from rfl, show (opLoad == opJalr) = false from rfl,
      show (opLoad == opBranch) = false from rfl, show (opLoad == opLoad) = true from rfl,
      Bool.false_eq_true, ↓reduceIte] at h
    exact decodeLoad_nonCf h
  · simp only [show (opStore == opLui) = false from rfl, show (opStore == opAuipc) = false from rfl,
      show (opStore == opJal) = false from rfl, show (opStore == opJalr) = false from rfl,
      show (opStore == opBranch) = false from rfl, show (opStore == opLoad) = false from rfl,
      show (opStore == opStore) = true from rfl, Bool.false_eq_true, ↓reduceIte] at h
    exact decodeStore_nonCf h
  · simp only [show (opLui == opLui) = true from rfl, ↓reduceIte] at h
    injection h with hi; injection hi with ho; subst ho; rfl
  · simp only [show (opReg == opLui) = false from rfl, show (opReg == opAuipc) = false from rfl,
      show (opReg == opJal) = false from rfl, show (opReg == opJalr) = false from rfl,
      show (opReg == opBranch) = false from rfl, show (opReg == opLoad) = false from rfl,
      show (opReg == opStore) = false from rfl, show (opReg == opImm) = false from rfl,
      show (opReg == opImm32) = false from rfl, show (opReg == opReg) = true from rfl,
      Bool.false_eq_true, ↓reduceIte] at h
    exact decodeOpReg_nonCf h

private theorem ite_arg_elim {α β : Type} {f : α → β} {c : Bool} {a b : α} {y : β}
    (h : f (if c = true then a else b) = y) :
    (c = true ∧ f a = y) ∨ (c = false ∧ f b = y) := by
  cases c with
  | true => exact Or.inl ⟨rfl, h⟩
  | false => exact Or.inr ⟨rfl, h⟩

theorem decode16_classify {h : BitVec 16} {op : Operation}
    (hd : decode16 .RV32 h = some ⟨op⟩) :
    match classifyOp op with
    | .fallthroughNoMtvec => True
    | .jal _rd imm =>
      h.toNat % 4 = 1 ∧ (h.toNat / 8192 = 1 ∨ h.toNat / 8192 = 5) ∧
      (imm.toBitVec.setWidth 32).toNat = cImmJ32Nat h.toNat
    | .branch imm =>
      h.toNat % 4 = 1 ∧ (h.toNat / 8192 = 6 ∨ h.toNat / 8192 = 7) ∧
      (imm.toBitVec.setWidth 32).toNat = cImmB32Nat h.toNat
    | .jalr rd rs1 imm =>
      h.toNat % 4 = 2 ∧ h.toNat / 8192 = 4 ∧ (h.toNat / 4) % 32 = 0 ∧
      imm = 0 ∧
      rs1 = Reg.ofBitVec5 (BitVec.ofNat 5 ((h.toNat / 128) % 32)) ∧
      (h.toNat / 128) % 32 ≠ 0 ∧
      rd = (if (h.toNat / 4096) % 2 == 0 then .x0 else .ra)
    | .trap => True
    | .auipc _ _ | .csrMtvec _ | .mret => False := by
  unfold decode16 expandRvc at hd
  cases hLeg : rvcLegal h with
  | false => rw [hLeg] at hd; simp at hd
  | true =>
    rw [hLeg] at hd
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.bind_some] at hd
    have hqNat : (h.extractLsb' 0 2).toNat = h.toNat % 4 := by
      rw [bv_extractLsb'_toNat]; simp only [Nat.pow_zero, Nat.div_one]
    have hf3Nat : (h.extractLsb' 13 3).toNat = h.toNat / 8192 := by
      rw [bv_extractLsb'_toNat]; have := h.isLt
      rw [Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega))]
    have hrs2Nat : (h.extractLsb' 2 5).toNat = (h.toNat / 4) % 32 := by rw [bv_extractLsb'_toNat]
    have hrdNat : (h.extractLsb' 7 5).toNat = (h.toNat / 128) % 32 := by rw [bv_extractLsb'_toNat]
    have hb12Nat : (h.extractLsb' 12 1).toNat = (h.toNat / 4096) % 2 := by rw [bv_extractLsb'_toNat]
    have hNonCf : ∀ {w : BitVec 32},
        decode32 .RV32 w = some ⟨op⟩ →
        (rvOpcode w = opImm ∨ rvOpcode w = opLoad ∨ rvOpcode w = opStore ∨ rvOpcode w = opLui ∨
          rvOpcode w = opReg) →
        match classifyOp op with
        | .fallthroughNoMtvec => True
        | .jal _ imm =>
          h.toNat % 4 = 1 ∧ (h.toNat / 8192 = 1 ∨ h.toNat / 8192 = 5) ∧
          (imm.toBitVec.setWidth 32).toNat = cImmJ32Nat h.toNat
        | .branch imm =>
          h.toNat % 4 = 1 ∧ (h.toNat / 8192 = 6 ∨ h.toNat / 8192 = 7) ∧
          (imm.toBitVec.setWidth 32).toNat = cImmB32Nat h.toNat
        | .jalr rd rs1 imm =>
          h.toNat % 4 = 2 ∧ h.toNat / 8192 = 4 ∧ (h.toNat / 4) % 32 = 0 ∧
          imm = 0 ∧
          rs1 = Reg.ofBitVec5 (BitVec.ofNat 5 ((h.toNat / 128) % 32)) ∧
          (h.toNat / 128) % 32 ≠ 0 ∧
          rd = (if (h.toNat / 4096) % 2 == 0 then .x0 else .ra)
        | .trap => True
        | .auipc _ _ | .csrMtvec _ | .mret => False := by
      intro w hw hOp; rw [decode32_nonCf_of_op hw hOp]; trivial
    -- Split by `op = h.extractLsb' 0 2` using zero-simp `ite_arg_elim`
    rcases ite_arg_elim (f := decode32 .RV32) hd with ⟨_, hd⟩ | ⟨hq0f, hd⟩
    · -- q = 0
      rcases ite_arg_elim (f := decode32 .RV32) hd with ⟨_, hd⟩ | ⟨_, hd⟩
      · exact hNonCf hd (Or.inl (rvOpcode_encI ..))
      · rcases ite_arg_elim (f := decode32 .RV32) hd with ⟨_, hd⟩ | ⟨_, hd⟩
        · exact hNonCf hd (Or.inr (Or.inl (rvOpcode_encI ..)))
        · exact hNonCf hd (Or.inr (Or.inr (Or.inl (rvOpcode_encS ..))))
    · rcases ite_arg_elim (f := decode32 .RV32) hd with ⟨hq1, hd⟩ | ⟨hq1f, hd⟩
      · -- q = 1
        have hq1N : h.toNat % 4 = 1 := by rw [← hqNat, beq_iff_eq.mp hq1]; rfl
        rcases ite_arg_elim (f := decode32 .RV32) hd with ⟨_, hd⟩ | ⟨hn0, hd⟩
        · exact hNonCf hd (Or.inl (rvOpcode_encI ..))
        · rcases ite_arg_elim (f := decode32 .RV32) hd with ⟨hf1, hd⟩ | ⟨hn1, hd⟩
          · -- c.jal (f3 = 1)
            have hf1N : h.toNat / 8192 = 1 := by rw [← hf3Nat, beq_iff_eq.mp hf1]; rfl
            unfold decode32 at hd
            rw [rvOpcode_encJ] at hd
            simp only [show (opJal == opLui) = false from rfl,
              show (opJal == opAuipc) = false from rfl,
              show (opJal == opJal) = true from rfl, Bool.false_eq_true, ↓reduceIte] at hd
            injection hd with hi; injection hi with ho; subst ho
            exact ⟨hq1N, Or.inl hf1N, cImmJ32Nat_eq h 1#5⟩
          · rcases ite_arg_elim (f := decode32 .RV32) hd with ⟨_, hd⟩ | ⟨hn2, hd⟩
            · exact hNonCf hd (Or.inl (rvOpcode_encI ..))
            · rcases ite_arg_elim (f := decode32 .RV32) hd with ⟨_, hd⟩ | ⟨hn3, hd⟩
              · rcases ite_arg_elim (f := decode32 .RV32) hd with ⟨_, hd⟩ | ⟨_, hd⟩
                · exact hNonCf hd (Or.inl (rvOpcode_encI ..))
                · exact hNonCf hd (Or.inr (Or.inr (Or.inr (Or.inl (rvOpcode_encU ..)))))
              · rcases ite_arg_elim (f := decode32 .RV32) hd with ⟨_, hd⟩ | ⟨hn4, hd⟩
                · rcases ite_arg_elim (f := decode32 .RV32) hd with ⟨_, hd⟩ | ⟨_, hd⟩
                  · exact hNonCf hd (Or.inl (rvOpcode_encI ..))
                  · rcases ite_arg_elim (f := decode32 .RV32) hd with ⟨_, hd⟩ | ⟨_, hd⟩
                    · exact hNonCf hd (Or.inl (rvOpcode_encI ..))
                    · rcases ite_arg_elim (f := decode32 .RV32) hd with ⟨_, hd⟩ | ⟨_, hd⟩
                      · exact hNonCf hd (Or.inl (rvOpcode_encI ..))
                      · exact hNonCf hd (Or.inr (Or.inr (Or.inr (Or.inr (rvOpcode_encR ..)))))
                · rcases ite_arg_elim (f := decode32 .RV32) hd with ⟨hf5, hd⟩ | ⟨hn5, hd⟩
                  · -- c.j (f3 = 5)
                    have hf5N : h.toNat / 8192 = 5 := by rw [← hf3Nat, beq_iff_eq.mp hf5]; rfl
                    unfold decode32 at hd
                    rw [rvOpcode_encJ] at hd
                    simp only [show (opJal == opLui) = false from rfl,
                      show (opJal == opAuipc) = false from rfl,
                      show (opJal == opJal) = true from rfl, Bool.false_eq_true, ↓reduceIte] at hd
                    injection hd with hi; injection hi with ho; subst ho
                    exact ⟨hq1N, Or.inr hf5N, cImmJ32Nat_eq h 0#5⟩
                  · -- c.beqz / c.bnez (f3 = 6 or 7)
                    have hf67 : h.toNat / 8192 = 6 ∨ h.toNat / 8192 = 7 := by
                      have hlt8 : (h.extractLsb' 13 3).toNat < 8 := (h.extractLsb' 13 3).isLt
                      rw [hf3Nat] at hlt8
                      have hne : ∀ k : Nat, k < 8 → (h.extractLsb' 13 3 == BitVec.ofNat 3 k) =
                        false → h.toNat / 8192 ≠ k := by
                        intro k hk hnk heq
                        have hEq : h.extractLsb' 13 3 = BitVec.ofNat 3 k :=
                          BitVec.eq_of_toNat_eq (by
                            rw [hf3Nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
                            exact heq)
                        rw [hEq, beq_self_eq_true] at hnk; cases hnk
                      have := hne 0 (by decide) hn0; have := hne 1 (by decide) hn1
                      have := hne 2 (by decide) hn2; have := hne 3 (by decide) hn3
                      have := hne 4 (by decide) hn4; have := hne 5 (by decide) hn5; omega
                    unfold decode32 at hd
                    rw [rvOpcode_encB] at hd
                    simp only [show (opBranch == opLui) = false from rfl,
                      show (opBranch == opAuipc) = false from rfl,
                      show (opBranch == opJal) = false from rfl, show (opBranch == opJalr) =
                        false from rfl,
                      show (opBranch == opBranch) =
                        true from rfl, Bool.false_eq_true, ↓reduceIte] at hd
                    rw [decodeBranch_classify hd]
                    exact ⟨hq1N, hf67, cImmB32Nat_eq h 0#5 (1#2 ++ h.extractLsb' 7 3)
                      (BitVec.zeroExtend 3 ((h.extractLsb' 13 3).extractLsb' 0 1))⟩
      · rcases ite_arg_elim (f := decode32 .RV32) hd with ⟨hq2, hd⟩ | ⟨hq2f, hd⟩
        · -- q = 2
          have hq2N : h.toNat % 4 = 2 := by rw [← hqNat, beq_iff_eq.mp hq2]; rfl
          rcases ite_arg_elim (f := decode32 .RV32) hd with ⟨_, hd⟩ | ⟨_, hd⟩
          · exact hNonCf hd (Or.inl (rvOpcode_encI ..))
          · rcases ite_arg_elim (f := decode32 .RV32) hd with ⟨_, hd⟩ | ⟨_, hd⟩
            · exact hNonCf hd (Or.inr (Or.inl (rvOpcode_encI ..)))
            · rcases ite_arg_elim (f := decode32 .RV32) hd with ⟨hf4, hd⟩ | ⟨_, hd⟩
              · -- f3 = 4
                have hf4N : h.toNat / 8192 = 4 := by rw [← hf3Nat, beq_iff_eq.mp hf4]; rfl
                rcases ite_arg_elim (f := decode32 .RV32) hd with ⟨hrs2z, hd⟩ | ⟨_, hd⟩
                · -- rs2 = 0
                  have hrs2N : (h.toNat / 4) % 32 = 0 := by rw [← hrs2Nat, beq_iff_eq.mp hrs2z]; rfl
                  have hrdBv : h.extractLsb' 7 5 = BitVec.ofNat 5 ((h.toNat / 128) % 32) := by
                    apply BitVec.eq_of_toNat_eq
                    rw [hrdNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
                  rcases ite_arg_elim (f := decode32 .RV32) hd with ⟨hb12nz, hd⟩ | ⟨hb12z, hd⟩
                  · -- b12 != 0
                    have hb12N : (h.toNat / 4096) % 2 = 1 := by
                      have hlt2 : (h.toNat / 4096) % 2 < 2 := Nat.mod_lt _ (by decide)
                      by_cases h1 : (h.toNat / 4096) % 2 = 1
                      · exact h1
                      · exfalso
                        have hz : (h.toNat / 4096) % 2 = 0 := by omega
                        have h0 : h.extractLsb' 12 1 = 0#1 :=
                          by apply BitVec.eq_of_toNat_eq; rw [hb12Nat, hz]; rfl
                        rw [h0] at hb12nz; simp at hb12nz
                    rcases ite_arg_elim (f := decode32 .RV32) hd with ⟨hrdnz, hd⟩ | ⟨_, hd⟩
                    · -- rd != 0 (c.jalr)
                      have hrdNe0 : (h.toNat / 128) % 32 ≠ 0 := by
                        intro hz
                        have h0 : h.extractLsb' 7 5 = 0#5 :=
                          by apply BitVec.eq_of_toNat_eq; rw [hrdNat, hz]; rfl
                        rw [h0] at hrdnz; simp at hrdnz
                      rw [decode32_encI_jalr] at hd
                      injection hd with hi; injection hi with ho; subst ho
                      exact ⟨hq2N, hf4N, hrs2N, rfl, by rw [hrdBv], hrdNe0, by simp [hb12N]; rfl⟩
                    · -- rd = 0 (c.ebreak -> 0x00100073)
                      have hEb : decode32 .RV32 0x00100073#32 = some ⟨.EBREAK⟩ := by decide
                      rw [hEb] at hd; injection hd with hi; injection hi with ho; subst ho; trivial
                  · -- b12 = 0 (c.jr)
                    have hb12Eq : h.extractLsb' 12 1 = 0#1 := by
                      cases hb : (h.extractLsb' 12 1 == 0#1) with
                      | true => exact beq_iff_eq.mp hb
                      | false => exfalso; simp [bne, hb] at hb12z
                    have hb12N : (h.toNat / 4096) % 2 = 0 := by rw [← hb12Nat, hb12Eq]; rfl
                    have hrdNe0 : (h.toNat / 128) % 32 ≠ 0 := by
                      intro hz
                      have hrd0 : h.extractLsb' 7 5 = 0#5 :=
                        by apply BitVec.eq_of_toNat_eq; rw [hrdNat, hz]; rfl
                      have hb12f : h.getLsbD 12 = false := by
                        have := congrArg (fun v : BitVec 1 => v.getLsbD 0) hb12Eq
                        simpa [BitVec.getLsbD_extractLsb'] using this
                      unfold rvcLegal at hLeg
                      simp only [beq_iff_eq.mp hq2, beq_iff_eq.mp hf4, beq_iff_eq.mp hrs2z, hrd0,
                        hb12f] at hLeg
                      cases hLeg
                    rw [decode32_encI_jalr] at hd
                    injection hd with hi; injection hi with ho; subst ho
                    exact ⟨hq2N, hf4N, hrs2N, rfl, by rw [hrdBv], hrdNe0, by simp [hb12N]; rfl⟩
                · exact hNonCf hd (Or.inr (Or.inr (Or.inr (Or.inr (rvOpcode_encR ..)))))
              · exact hNonCf hd (Or.inr (Or.inr (Or.inl (rvOpcode_encS ..))))
        · -- q = 3 impossible for rvcLegal = true
          unfold rvcLegal at hLeg
          simp only [hq0f, hq1f, hq2f, Bool.false_eq_true, ↓reduceIte] at hLeg

/-! ### Generic `evalEffectsMmio` PC & `mtvec` Step Characterization -/

private theorem evalEffectsMmio_require_access {env : MmioEnv 32}
    {stIn : MachineState 32} {tick uCause : Nat} {log : List (MmioEvent 32)}
    {acc : Std.Rco (Kraken.AddressBound 32) → (Unit → Effects 32) → Effects 32}
    (hAcc : ∀ sp ok, evalEffectsMmio .M env stIn tick log (acc sp ok) uCause =
      evalEffectsMmio .M env stIn tick log (ok ()) uCause)
    (addr bytes : BitVec 32) (ok : Unit → Effects 32) :
    evalEffectsMmio .M env stIn tick log (Kraken.require_access acc addr bytes ok) uCause =
      evalEffectsMmio .M env stIn tick log (ok ()) uCause := by
  unfold Kraken.require_access; dsimp only; split
  · exact hAcc _ _
  · rw [hAcc, hAcc]

private theorem evalEffectsMmio_load_elim {env : MmioEnv 32}
    {stIn : MachineState 32} {tick uCause : Nat} {log : List (MmioEvent 32)}
    {d : MachineData 32} {addr : BitVec 32} {mw : MemWidth}
    {ret : mw.type → MachineData 32 → Effects 32}
    {mach' : MachineState 32} {log' : List (MmioEvent 32)}
    (h : evalEffectsMmio .M env stIn tick log (d.load addr mw ret) uCause =
      some (mach', log')) :
    (mach'.pc = pc64 (stIn.data.csrs.mtvec &&& ~~~3#32) ∧
      mach'.data.csrs.mtvec = stIn.data.csrs.mtvec) ∨
    (∃ val d' log1, d'.csrs.mtvec = d.csrs.mtvec ∧
      evalEffectsMmio .M env stIn tick log1 (ret val d') uCause = some (mach', log')) := by
  unfold MachineData.load at h
  split at h
  · dsimp only [evalEffectsMmio, mModeTrap] at h; injection h with hp; injection hp with hm _
    subst hm; exact Or.inl ⟨rfl, rfl⟩
  · rw [evalEffectsMmio_require_access (acc := Kraken.Effects.require_read_access) (fun _ _ =>
      rfl)] at h
    cases hm : Mem.loadInt d.dmem addr mw.bytes with
    | some i => rw [hm] at h; exact Or.inr ⟨_, d, log, rfl, h⟩
    | none => rw [hm] at h; dsimp only [evalEffectsMmio] at h; exact Or.inr ⟨_, _, _, rfl, h⟩

private theorem evalEffectsMmio_store_elim {env : MmioEnv 32}
    {stIn : MachineState 32} {tick uCause : Nat} {log : List (MmioEvent 32)}
    {d : MachineData 32} {addr : BitVec 32} {mw : MemWidth} {v : mw.type}
    {ret : MachineData 32 → Effects 32}
    {mach' : MachineState 32} {log' : List (MmioEvent 32)}
    (h : evalEffectsMmio .M env stIn tick log (d.store addr v ret) uCause =
      some (mach', log')) :
    (mach'.pc = pc64 (stIn.data.csrs.mtvec &&& ~~~3#32) ∧
      mach'.data.csrs.mtvec = stIn.data.csrs.mtvec) ∨
    (∃ d' log1, d'.csrs.mtvec = d.csrs.mtvec ∧
      evalEffectsMmio .M env stIn tick log1 (ret d') uCause = some (mach', log')) := by
  unfold MachineData.store at h
  split at h
  · dsimp only [evalEffectsMmio, mModeTrap] at h; injection h with hp; injection hp with hm _
    subst hm; exact Or.inl ⟨rfl, rfl⟩
  · rw [evalEffectsMmio_require_access (acc := Kraken.Effects.require_write_access) (fun _ _ =>
      rfl)] at h
    cases hm : Mem.loadInt d.dmem addr mw.bytes with
    | some _ =>
      rw [hm] at h; dsimp only at h
      exact Or.inr ⟨{ d with dmem := Mem.storeInt d.dmem addr mw.bytes v.toInt }, log, rfl, h⟩
    | none => rw [hm] at h; dsimp only [evalEffectsMmio] at h; exact Or.inr ⟨_, _, rfl, h⟩

private theorem evalEffectsMmio_jmp_elim {env : MmioEnv 32}
    {stIn : MachineState 32} {tick uCause : Nat} {log : List (MmioEvent 32)}
    {d' : MachineData 32} {tgt : Int64}
    {mach' : MachineState 32} {log' : List (MmioEvent 32)}
    (h : evalEffectsMmio .M env stIn tick log
      (let tgtWord : BitVec 32 := tgt.toBitVec.setWidth 32
       if tgtWord.toNat % 2 = 0 then .done ⟨d', Int64.ofBitVec (tgtWord.zeroExtend 64)⟩
       else .gp_unaligned tgtWord 2) uCause = some (mach', log')) :
    (mach'.pc = pc64 (stIn.data.csrs.mtvec &&& ~~~3#32) ∧
      mach'.data.csrs.mtvec = stIn.data.csrs.mtvec) ∨
    (mach'.pc = pc64 (tgt.toBitVec.setWidth 32) ∧ mach'.data = d') := by
  dsimp only at h
  split at h
  · dsimp only [evalEffectsMmio] at h; injection h with hp; injection hp with hm _
    subst hm; exact Or.inr ⟨rfl, rfl⟩
  · dsimp only [evalEffectsMmio, mModeTrap] at h; injection h with hp; injection hp with hm _
    subst hm; exact Or.inl ⟨rfl, rfl⟩

private theorem csrWrite_mtvec_ne (c : CsrFile 32) {csr : BitVec 12} (v : BitVec 32)
    (hne : csr ≠ 0x305#12) : (c.write csr v).mtvec = c.mtvec := by
  unfold CsrFile.write
  split; · rfl
  split; · rfl
  split; · rename_i _ _ h305; exact absurd (beq_iff_eq.mp h305) hne
  split; · rfl
  split; · rfl
  split; · rfl
  split; · rfl
  split; · rfl
  rfl

@[expose] def OpStepPost (pc : BitVec 32) (sz : Nat) (op : Operation)
    (dIn dOut : MachineData 32) (pcOut : BitVec 32) : Prop :=
  match classifyOp op with
  | .fallthroughNoMtvec =>
    pcOut = pc + BitVec.ofNat 32 sz ∧ dOut.csrs.mtvec = dIn.csrs.mtvec
  | .auipc rd imm =>
    pcOut = pc + BitVec.ofNat 32 sz ∧
    dOut.csrs.mtvec = dIn.csrs.mtvec ∧
    dOut.regs.get rd = (if rd = .x0 then 0#32 else pc + ((imm.toBitVec.setWidth 32) <<< 12))
  | .jal _ imm =>
    pcOut = pc + imm.toBitVec.setWidth 32 ∧
    dOut.csrs.mtvec = dIn.csrs.mtvec
  | .jalr _ rs1 imm =>
    pcOut = (dIn.regs.get rs1 + imm.toBitVec.setWidth 32) &&& ~~~1#32 ∧
    dOut.csrs.mtvec = dIn.csrs.mtvec
  | .branch imm =>
    (pcOut = pc + BitVec.ofNat 32 sz ∨ pcOut = pc + imm.toBitVec.setWidth 32) ∧
    dOut.csrs.mtvec = dIn.csrs.mtvec
  | .csrMtvec _ =>
    pcOut = pc + BitVec.ofNat 32 sz ∧
    (op = .CSRRW .x0 .t0 0x305#12 → dOut.csrs.mtvec = dIn.regs.get .t0)
  | .mret =>
    pcOut = dIn.csrs.mepc &&& ~~~1#32 ∧
    dOut.csrs.mtvec = dIn.csrs.mtvec
  | .trap => False

private theorem pc64_add_int64_setWidth (pc : BitVec 32) (i : Int64) :
    (pc64 pc + i).toBitVec.setWidth 32 = pc + i.toBitVec.setWidth 32 := by
  unfold pc64; apply BitVec.eq_of_toNat_eq
  change ((pc.setWidth 64 + i.toBitVec).setWidth 32).toNat = (pc + i.toBitVec.setWidth 32).toNat
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add]
  have hlt := pc.isLt
  rw [Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide)),
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64),
      Nat.add_mod, Nat.mod_eq_of_lt hlt]

private def StepCasePost (pc : BitVec 32) (sz : Nat) (op : Operation)
    (dIn : MachineData 32) (mach' : MachineState 32) : Prop :=
  mach'.pc = pc64 (mach'.pc.toBitVec.setWidth 32) ∧
  ((mach'.pc.toBitVec.setWidth 32 = dIn.csrs.mtvec &&& ~~~3#32 ∧
    mach'.data.csrs.mtvec = dIn.csrs.mtvec) ∨
   OpStepPost pc sz op dIn mach'.data (mach'.pc.toBitVec.setWidth 32))

private theorem stepCasePost_of_trap {pc : BitVec 32} {sz : Nat} {op : Operation}
    {dIn : MachineData 32} {mach' : MachineState 32}
    (h1 : mach'.pc = pc64 (dIn.csrs.mtvec &&& ~~~3#32))
    (h2 : mach'.data.csrs.mtvec = dIn.csrs.mtvec) :
    StepCasePost pc sz op dIn mach' :=
  ⟨by rw [h1, pc32_pc64], Or.inl ⟨by rw [h1, pc32_pc64], h2⟩⟩

private theorem stepCasePost_of_unimp {env : MmioEnv 32} {dIn : MachineData 32}
    {pc : BitVec 32} {tick sz uCause : Nat} {log log' : List (MmioEvent 32)}
    {op : Operation} {mach' : MachineState 32} {msg : String}
    (h : evalEffectsMmio .M env ⟨dIn, pc64 pc⟩ tick log (.unimplemented msg) uCause =
      some (mach', log')) :
    StepCasePost pc sz op dIn mach' := by
  dsimp only [evalEffectsMmio, mModeTrap] at h
  split at h
  · cases h
  · injection h with hp; injection hp with hm _; subst hm
    exact stepCasePost_of_trap rfl rfl

private theorem stepCasePost_of_done {env : MmioEnv 32} {dIn d' : MachineData 32}
    {pc : BitVec 32} {tick sz uCause : Nat} {log log' : List (MmioEvent 32)}
    {op : Operation} {mach' : MachineState 32}
    (h : evalEffectsMmio .M env ⟨dIn, pc64 pc⟩ tick log (.done ⟨d',
      pc64 (pc + BitVec.ofNat 32 sz)⟩) uCause = some (mach', log'))
    (hcl : classifyOp op = .fallthroughNoMtvec)
    (hmt : d'.csrs.mtvec = dIn.csrs.mtvec) :
    StepCasePost pc sz op dIn mach' := by
  dsimp only [evalEffectsMmio] at h; injection h with hp; injection hp with hm _; subst hm
  refine ⟨by rw [pc32_pc64], Or.inr ?_⟩
  unfold OpStepPost; rw [hcl]; exact ⟨by rw [pc32_pc64], hmt⟩

private theorem evalEffectsMmio_ite_elim_cs {env : MmioEnv 32} {st : MachineState 32}
    {tick uCause : Nat} {log : List (MmioEvent 32)} {p : Prop} [Decidable p]
    {a b : Effects 32} {res : Option (MachineState 32 × List (MmioEvent 32))}
    (h : evalEffectsMmio .M env st tick log (if p then a else b) uCause = res) :
    evalEffectsMmio .M env st tick log a uCause = res ∨
    evalEffectsMmio .M env st tick log b uCause = res := by
  by_cases hp : p
  · left; simp only [hp, ↓reduceIte] at h; exact h
  · right; simp only [hp, ↓reduceIte] at h; exact h

private theorem execDecoded_step_cases {env : MmioEnv 32} {dIn : MachineData 32}
    {pc : BitVec 32} {tick sz uCause : Nat} {log log' : List (MmioEvent 32)}
    {op : Operation} {mach' : MachineState 32}
    (hTgt64 : OpTargetsInt64 op)
    (hRes : evalEffectsMmio .M env ⟨dIn, pc64 pc⟩ tick log
      (execDecoded bao1xCfg ⟨dIn, pc64 pc⟩ sz ⟨op⟩ .done) uCause = some (mach', log')) :
    StepCasePost pc sz op dIn mach' := by
  unfold execDecoded Instr.interp at hRes
  dsimp only [evalEffectsMmio, bao1xCfg, Config.rv32imacM, Config.priv, Config.bits, Config.ialign,
    Config.hasC, Config.hasM, Config.hasA, Config.hasZicsr, Config.hasCflush, Xlen.bits] at hRes
  have hNxtPc : Int64.ofBitVec (((pc64 pc).toBitVec.setWidth 32 +
    BitVec.ofNat 32 sz).zeroExtend 64) =
      pc64 (pc + BitVec.ofNat 32 sz) := by rw [pc32_pc64]; rfl
  rw [hNxtPc] at hRes
  cases op with
  | LUI _ _ | ADDI _ _ _ | SLTI _ _ _ | SLTIU _ _ _ | XORI _ _ _ | ORI _ _ _ | ANDI _ _ _
  | ADD _ _ _ | SUB _ _ _ | SLL _ _ _ | SLT _ _ _ | SLTU _ _ _ | XOR _ _ _
  | SRL _ _ _ | SRA _ _ _ | OR _ _ _ | AND _ _ _
  | MUL _ _ _ | MULH _ _ _ | MULHSU _ _ _ | MULHU _ _ _
  | DIV _ _ _ | DIVU _ _ _ | REM _ _ _ | REMU _ _ _
  | FENCE _ _ | FENCE_I | WFI | CFLUSH_D_L1 =>
    dsimp only [Operation.interp, MachineData.setReg] at hRes
    exact stepCasePost_of_done hRes rfl rfl
  | LD _ _ | LWU _ _ | SD _ _ | ADDIW _ _ _ | SLLIW _ _ _ | SRLIW _ _ _ | SRAIW _ _ _
  | ADDW _ _ _ | SUBW _ _ _ | SLLW _ _ _ | SRLW _ _ _ | SRAW _ _ _
  | MULW _ _ _ | DIVW _ _ _ | DIVUW _ _ _ | REMW _ _ _ | REMUW _ _ _
  | ECALL | EBREAK =>
    dsimp only [Operation.interp, evalWordOp] at hRes
    exact stepCasePost_of_unimp hRes
  | SLLI _ _ sh | SRLI _ _ sh | SRAI _ _ sh =>
    dsimp only [Operation.interp, MachineData.setReg, Config.bits, Xlen.bits] at hRes
    cases hSh : decide (sh < 32) with
    | false => rw [hSh] at hRes; exact stepCasePost_of_unimp hRes
    | true => rw [hSh] at hRes; exact stepCasePost_of_done hRes rfl rfl
  | AUIPC rd imm =>
    cases imm with
    | int64 i =>
      dsimp only [Operation.interp, MachineData.setReg, evalEffectsMmio, ConstExpr.interp!,
        Config.rv32imacM, Config.bits, Xlen.bits] at hRes
      injection hRes with hp; injection hp with hm _; subst hm
      refine ⟨by dsimp only; rw [pc32_pc64], Or.inr ?_⟩
      unfold OpStepPost; dsimp only [classifyOp]
      refine ⟨by rw [pc32_pc64], rfl, ?_⟩
      rw [pc32_pc64]
      have hSE : (((i.toBitVec.setWidth 32) <<< 12).signExtend 32) =
        (i.toBitVec.setWidth 32) <<< 12 := by
        apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk]
      rw [hSE]
      cases rd <;> simp only [↓reduceIte, reduceCtorEq] <;> rfl
    | _ =>
      dsimp only [Operation.interp, MachineData.setReg] at hRes
      exact stepCasePost_of_done hRes rfl rfl
  | JAL rd target =>
    cases target with
    | int64 i =>
      dsimp only [Operation.interp, MachineData.setReg, ConstExpr.evalBranchTarget] at hRes
      rcases evalEffectsMmio_jmp_elim hRes with ⟨ht1, ht2⟩ | ⟨hj1, hj2⟩
      · exact stepCasePost_of_trap ht1 ht2
      · refine ⟨by rw [hj1, pc32_pc64], Or.inr ?_⟩
        unfold OpStepPost; dsimp only [classifyOp]
        exact ⟨by rw [hj1, pc32_pc64, pc64_add_int64_setWidth], by rw [hj2]⟩
    | _ => exact False.elim hTgt64
  | JALR rd rs1 off =>
    cases off with
    | int64 i =>
      dsimp only [Operation.interp, MachineData.setReg, ConstExpr.interp!, Config.rv32imacM,
        Config.bits, Xlen.bits] at hRes
      rcases evalEffectsMmio_jmp_elim hRes with ⟨ht1, ht2⟩ | ⟨hj1, hj2⟩
      · exact stepCasePost_of_trap ht1 ht2
      · refine ⟨by rw [hj1, pc32_pc64], Or.inr ?_⟩
        unfold OpStepPost; dsimp only [classifyOp]
        exact ⟨by rw [hj1, pc32_pc64]; exact pc32_pc64 _, by rw [hj2]⟩
    | _ => exact False.elim hTgt64
  | BEQ _ _ target | BNE _ _ target | BLT _ _ target
  | BGE _ _ target | BLTU _ _ target | BGEU _ _ target =>
    cases target with
    | int64 i =>
      dsimp only [Operation.interp, ConstExpr.evalBranchTarget] at hRes
      rcases evalEffectsMmio_ite_elim_cs hRes with hRes | hRes
      · rcases evalEffectsMmio_jmp_elim hRes with ⟨ht1, ht2⟩ | ⟨hj1, hj2⟩
        · exact stepCasePost_of_trap ht1 ht2
        · refine ⟨by rw [hj1, pc32_pc64], Or.inr ?_⟩
          unfold OpStepPost; dsimp only [classifyOp]
          exact ⟨Or.inr (by rw [hj1, pc32_pc64, pc64_add_int64_setWidth]), by rw [hj2]⟩
      · dsimp only [evalEffectsMmio] at hRes; injection hRes with hp; injection hp with hm _
        subst hm
        refine ⟨by rw [pc32_pc64], Or.inr ?_⟩
        unfold OpStepPost; dsimp only [classifyOp]
        exact ⟨Or.inl (by rw [pc32_pc64]), rfl⟩
    | _ => exact False.elim hTgt64
  | LB _ _ | LH _ _ | LW _ _ | LBU _ _ | LHU _ _ | LR_W _ _ =>
    dsimp only [Operation.interp] at hRes
    rcases evalEffectsMmio_load_elim hRes with ⟨ht1, ht2⟩ | ⟨_, d', _, hmt, hev⟩
    · exact stepCasePost_of_trap ht1 ht2
    · dsimp only [MachineData.setReg] at hev; exact stepCasePost_of_done hev rfl hmt
  | SB _ _ | SH _ _ | SW _ _ =>
    dsimp only [Operation.interp] at hRes
    rcases evalEffectsMmio_store_elim hRes with ⟨ht1, ht2⟩ | ⟨d', _, hmt, hev⟩
    · exact stepCasePost_of_trap ht1 ht2
    · exact stepCasePost_of_done hev rfl hmt
  | SC_W _ _ _ =>
    dsimp only [Operation.interp, MachineData.setReg] at hRes
    rcases evalEffectsMmio_ite_elim_cs hRes with hRes | hRes
    · dsimp only [evalEffectsMmio, mModeTrap] at hRes
      injection hRes with hp; injection hp with hm _; subst hm
      exact stepCasePost_of_trap rfl rfl
    · rcases evalEffectsMmio_ite_elim_cs hRes with hRes | hRes
      · rcases evalEffectsMmio_store_elim hRes with ⟨ht1, ht2⟩ | ⟨d', _, hmt, hev⟩
        · exact stepCasePost_of_trap ht1 ht2
        · exact stepCasePost_of_done hev rfl hmt
      · exact stepCasePost_of_done hRes rfl rfl
  | AMO_W _ _ _ _ =>
    dsimp only [Operation.interp] at hRes
    rcases evalEffectsMmio_load_elim hRes with ⟨ht1, ht2⟩ | ⟨_, d', _, hmt1, hev1⟩
    · exact stepCasePost_of_trap ht1 ht2
    · rcases evalEffectsMmio_store_elim hev1 with ⟨ht1, ht2⟩ | ⟨d'', _, hmt2, hev2⟩
      · exact stepCasePost_of_trap ht1 ht2
      · dsimp only [MachineData.setReg] at hev2
        exact stepCasePost_of_done hev2 rfl (hmt2.trans hmt1)
  | CSRRW rd rs1 csr =>
    dsimp only [Operation.interp, MachineData.setReg, Config.rv32imacM, Config.priv] at hRes
    cases hAcc : csrAccessible .M csr true with
    | false => rw [hAcc] at hRes; exact stepCasePost_of_unimp hRes
    | true =>
      rw [hAcc] at hRes; dsimp only [evalEffectsMmio] at hRes
      injection hRes with hp; injection hp with hm _; subst hm
      by_cases hc : (csr == 0x305#12) = true
      · refine ⟨by rw [pc32_pc64], Or.inr ?_⟩
        unfold OpStepPost; dsimp only [classifyOp]; simp only [hc, ↓reduceIte]
        refine ⟨by rw [pc32_pc64], fun hEq => ?_⟩
        injection hEq with _ hrs hcsr; subst hrs; subst hcsr; rfl
      · refine ⟨by rw [pc32_pc64], Or.inr ?_⟩
        unfold OpStepPost; dsimp only [classifyOp]; simp only [hc]
        exact ⟨by rw [pc32_pc64], csrWrite_mtvec_ne _ _ (fun heq => hc (by simp [heq]))⟩
  | CSRRS _ rs1 csr | CSRRC _ rs1 csr =>
    dsimp only [Operation.interp, MachineData.setReg, Config.rv32imacM, Config.priv] at hRes
    cases hAcc : csrAccessible .M csr (rs1 != .x0) with
    | false => rw [hAcc] at hRes; exact stepCasePost_of_unimp hRes
    | true =>
      rw [hAcc] at hRes; dsimp only [evalEffectsMmio] at hRes
      injection hRes with hp; injection hp with hm _; subst hm
      by_cases hc : (csr == 0x305#12) = true
      · refine ⟨by rw [pc32_pc64], Or.inr ?_⟩
        unfold OpStepPost; dsimp only [classifyOp]; simp only [hc, ↓reduceIte]
        exact ⟨by rw [pc32_pc64], fun hEq => by cases hEq⟩
      · refine ⟨by rw [pc32_pc64], Or.inr ?_⟩
        unfold OpStepPost; dsimp only [classifyOp]; simp only [hc]
        refine ⟨by rw [pc32_pc64], ?_⟩
        by_cases h0 : (rs1 == .x0) = true
        · simp only [h0, ↓reduceIte]
        · simp only [h0]
          exact csrWrite_mtvec_ne _ _ (fun heq => hc (by simp [heq]))
  | CSRRWI _ _ csr =>
    dsimp only [Operation.interp, MachineData.setReg, Config.rv32imacM, Config.priv] at hRes
    cases hAcc : csrAccessible .M csr true with
    | false => rw [hAcc] at hRes; exact stepCasePost_of_unimp hRes
    | true =>
      rw [hAcc] at hRes; dsimp only [evalEffectsMmio] at hRes
      injection hRes with hp; injection hp with hm _; subst hm
      by_cases hc : (csr == 0x305#12) = true
      · refine ⟨by rw [pc32_pc64], Or.inr ?_⟩
        unfold OpStepPost; dsimp only [classifyOp]; simp only [hc, ↓reduceIte]
        exact ⟨by rw [pc32_pc64], fun hEq => by cases hEq⟩
      · refine ⟨by rw [pc32_pc64], Or.inr ?_⟩
        unfold OpStepPost; dsimp only [classifyOp]; simp only [hc]
        exact ⟨by rw [pc32_pc64], csrWrite_mtvec_ne _ _ (fun heq => hc (by simp [heq]))⟩
  | CSRRSI _ uimm csr | CSRRCI _ uimm csr =>
    dsimp only [Operation.interp, MachineData.setReg, Config.rv32imacM, Config.priv] at hRes
    cases hAcc : csrAccessible .M csr (uimm % 32 != 0) with
    | false => rw [hAcc] at hRes; exact stepCasePost_of_unimp hRes
    | true =>
      rw [hAcc] at hRes; dsimp only [evalEffectsMmio] at hRes
      injection hRes with hp; injection hp with hm _; subst hm
      by_cases hc : (csr == 0x305#12) = true
      · refine ⟨by rw [pc32_pc64], Or.inr ?_⟩
        unfold OpStepPost; dsimp only [classifyOp]; simp only [hc, ↓reduceIte]
        exact ⟨by rw [pc32_pc64], fun hEq => by cases hEq⟩
      · refine ⟨by rw [pc32_pc64], Or.inr ?_⟩
        unfold OpStepPost; dsimp only [classifyOp]; simp only [hc]
        refine ⟨by rw [pc32_pc64], ?_⟩
        by_cases h0 : (uimm % 32 == 0) = true
        · simp only [h0, ↓reduceIte]
        · simp only [h0]
          exact csrWrite_mtvec_ne _ _ (fun heq => hc (by simp [heq]))
  | MRET =>
    dsimp only [Operation.interp, Config.rv32imacM, Config.bits] at hRes
    by_cases hMpp : ((dIn.csrs.mstatus.ushiftRight 11 &&& 3#32) != 3#32) = true
    · simp only [hMpp, ↓reduceIte, evalEffectsMmio, beq_self_eq_true] at hRes; cases hRes
    · simp only [hMpp, Bool.false_eq_true, ↓reduceIte] at hRes
      rcases evalEffectsMmio_jmp_elim hRes with ⟨ht1, ht2⟩ | ⟨hj1, hj2⟩
      · exact stepCasePost_of_trap ht1 ht2
      · refine ⟨by rw [hj1, pc32_pc64], Or.inr ?_⟩
        unfold OpStepPost; dsimp only [classifyOp]
        exact ⟨by rw [hj1, pc32_pc64]; exact pc32_pc64 _, by rw [hj2]⟩

private theorem stepB_none_is_trap (cfg : Config) (img : ByteArray) {base : BitVec cfg.bits}
    {dIn : MachineData cfg.bits} {pc : Int64}
    (hInImg : pcInImage base img.size pc)
    (hKr : Kraken.RISCV.fetchDecode cfg img base pc = none) :
    (∃ msg, stepB cfg img base ⟨dIn, pc⟩ .done = .unimplemented msg) ∨
    (∃ addr a, stepB cfg img base ⟨dIn, pc⟩ .done = .gp_unaligned addr a) := by
  unfold Kraken.RISCV.fetchDecode at hKr
  unfold Kraken.RISCV.stepB
  dsimp only at hKr ⊢
  simp only [hInImg, ↓reduceIte] at hKr ⊢
  by_cases hAl : pc.toUInt64.toNat % cfg.ialign = 0
  · simp only [hAl, ↓reduceIte] at hKr ⊢
    by_cases h2 : pc.toUInt64.toNat - base.toNat + 2 ≤ img.size
    · simp only [h2, ↓reduceIte] at hKr ⊢
      by_cases h32 : ((readU16LE img (pc.toUInt64.toNat - base.toNat)).extractLsb' 0 2 == 3#2) =
        true
      · simp only [h32, ↓reduceIte] at hKr ⊢
        by_cases h4 : pc.toUInt64.toNat - base.toNat + 4 ≤ img.size
        · simp only [h4, ↓reduceIte] at hKr ⊢
          cases hd32 : decode32 cfg.xlen (readU32LE img (pc.toUInt64.toNat - base.toNat)) with
          | some ins => rw [hd32] at hKr; cases hKr
          | none => exact Or.inl ⟨_, rfl⟩
        · simp only [h4, ↓reduceIte]; exact Or.inl ⟨_, rfl⟩
      · simp only [h32, Bool.false_eq_true, ↓reduceIte] at hKr ⊢
        by_cases hC : cfg.hasC = true
        · simp only [hC, ↓reduceIte] at hKr ⊢
          cases hd16 : decode16 cfg.xlen (readU16LE img (pc.toUInt64.toNat - base.toNat)) with
          | some ins => rw [hd16] at hKr; cases hKr
          | none => exact Or.inl ⟨_, rfl⟩
        · simp only [hC]; exact Or.inl ⟨_, rfl⟩
    · simp only [h2, ↓reduceIte]; exact Or.inl ⟨_, rfl⟩
  · simp only [hAl, ↓reduceIte]; exact Or.inr ⟨_, _, rfl⟩

/-- Parameterized single-step PC & `mtvec` characterization (abstracted over `img` so `cases op`
never touches `bao1xBoot0Bytes`!). -/
private theorem boot0Step_step_cases_gen (img : ByteArray)
    (hFetch : ∀ pc, boot0FetchDecode pc = Kraken.RISCV.fetchDecode bao1xCfg img BOOT0_START
      (pc64 pc))
    (hStepB : ∀ pc sz ins d, boot0FetchDecode pc = some (sz, ins) →
      stepB bao1xCfg img BOOT0_START ⟨d, pc64 pc⟩ .done = execDecoded bao1xCfg ⟨d,
        pc64 pc⟩ sz ins .done)
    {env : MmioEnv 32} {st st' : MmioState 32} {pc : BitVec 32}
    (hPc : st.mach.pc = pc64 pc) (hStep : MmioByteStep bao1xCfg img BOOT0_START env st st') :
    st'.mach.pc = pc64 (pc32 st') ∧
    ((pc32 st' = st.mach.data.csrs.mtvec &&& ~~~3#32 ∧
      st'.mach.data.csrs.mtvec = st.mach.data.csrs.mtvec) ∨
     ∃ sz op, boot0FetchDecode pc = some (sz, ⟨op⟩) ∧
       OpStepPost pc sz op st.mach.data st'.mach.data (pc32 st')) := by
  rcases hStep with ⟨hInImg, hEval⟩
  dsimp only at hEval
  cases hRes : evalEffectsMmio bao1xCfg.priv env
      ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
        st.mach.pc⟩
      st.tick st.mmioLog
      (stepB bao1xCfg img BOOT0_START
        ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
          st.mach.pc⟩ .done)
      (unalignedCauseOfStep bao1xCfg img BOOT0_START st.mach.pc) with
  | none => rw [hRes] at hEval; exact False.elim hEval
  | some pair =>
    rcases pair with ⟨mach', log'⟩
    rw [hRes] at hEval; subst hEval
    have hPcEq : st.mach.pc = pc64 pc := hPc
    rw [hPcEq] at hRes hInImg
    let dIn : MachineData 32 :=
      { st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } }
    cases hd : boot0FetchDecode pc with
    | none =>
      have hKr : Kraken.RISCV.fetchDecode bao1xCfg img BOOT0_START (pc64 pc) = none :=
        (hFetch pc).symm.trans hd
      rcases stepB_none_is_trap bao1xCfg img (dIn := dIn) hInImg hKr with ⟨msg, hUn⟩ | ⟨addr, al,
        hGp⟩
      · rw [hUn] at hRes; dsimp only [evalEffectsMmio, mModeTrap] at hRes
        split at hRes
        · cases hRes
        · injection hRes with hp; injection hp with hm _; subst hm
          exact ⟨by unfold pc32; rw [show (Int64.ofBitVec
            ((st.mach.data.csrs.mtvec &&& ~~~3#32).zeroExtend 64)).toBitVec.setWidth 32 =
            st.mach.data.csrs.mtvec &&& ~~~3#32 from pc32_pc64 _]; rfl,
                 Or.inl ⟨by unfold pc32; exact pc32_pc64 _, rfl⟩⟩
      · rw [hGp] at hRes; dsimp only [evalEffectsMmio, mModeTrap] at hRes
        injection hRes with hp; injection hp with hm _; subst hm
        exact ⟨by unfold pc32; rw [show (Int64.ofBitVec
          ((st.mach.data.csrs.mtvec &&& ~~~3#32).zeroExtend 64)).toBitVec.setWidth 32 =
          st.mach.data.csrs.mtvec &&& ~~~3#32 from pc32_pc64 _]; rfl,
               Or.inl ⟨by unfold pc32; exact pc32_pc64 _, rfl⟩⟩
    | some p =>
      rcases p with ⟨sz, ⟨op⟩⟩
      rw [hStepB pc sz ⟨op⟩ dIn hd] at hRes
      obtain ⟨hC, hBody⟩ := execDecoded_step_cases (boot0FetchDecode_targets_int64 hd) hRes
      refine ⟨hC, ?_⟩
      rcases hBody with hTr | hOp
      · exact Or.inl hTr
      · exact Or.inr ⟨sz, op, rfl, hOp⟩

theorem boot0Step_step_cases {env : MmioEnv 32} {st st' : MmioState 32} {pc : BitVec 32}
    (hPc : st.mach.pc = pc64 pc) (hStep : Boot0Step env st st') :
    st'.mach.pc = pc64 (pc32 st') ∧
    ((pc32 st' = st.mach.data.csrs.mtvec &&& ~~~3#32 ∧
      st'.mach.data.csrs.mtvec = st.mach.data.csrs.mtvec) ∨
     ∃ sz op, boot0FetchDecode pc = some (sz, ⟨op⟩) ∧
       OpStepPost pc sz op st.mach.data st'.mach.data (pc32 st')) :=
  boot0Step_step_cases_gen bao1xBoot0Bytes boot0FetchDecode_eq_kraken
    (fun _ _ _ d hd => stepB_of_boot0FetchDecode hd d) hPc hStep

/-! ## 3. Whole-Binary CFG Certificates & Non-Escape Theorem
  (`bao1xBoot0_whole_binary_nonEscape`) -/

/-- Pure-GMP fast fetch-decode on `[0x6000_0000, 0x6001_4004)` (1000x faster than `boot0ByteAt`). -/
@[expose] def boot0FetchDecodeFast (pc : BitVec 32) : Option (Nat × Kraken.RISCV.Instr) :=
  fetchDecodeFast
    (fun off => BitVec.ofNat 16 (rawU32Fast off % 65536))
    (fun off => BitVec.ofNat 32 (rawU32Fast off))
    pc

theorem boot0FetchDecode_eq_fast (pc : BitVec 32)
    (hLo : BOOT0_START.toNat ≤ pc.toNat)
    (hLt : pc.toNat - BOOT0_START.toNat < 0x14004)
    (hEven : pc.toNat % 2 = 0) :
    boot0FetchDecode pc = boot0FetchDecodeFast pc := by
  have hOffEven : (pc.toNat - BOOT0_START.toNat) % 2 = 0 := by
    have hB : BOOT0_START.toNat = 0x60000000 := rfl; omega
  have h16 : boot0U16At (pc.toNat - BOOT0_START.toNat) =
      BitVec.ofNat 16 (rawU32Fast (pc.toNat - BOOT0_START.toNat) % 65536) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)),
        rawU32Fast_mod65536 _ hLt hOffEven]
  have h32 : boot0U32At (pc.toNat - BOOT0_START.toNat) =
      BitVec.ofNat 32 (rawU32Fast (pc.toNat - BOOT0_START.toNat)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, ← boot0U32At_toNat _ hLt hOffEven,
        Nat.mod_eq_of_lt (boot0U32At _).isLt]
  unfold boot0FetchDecode boot0FetchDecodeFast fetchDecodeFast
  rw [h16, h32]

theorem boot0FetchDecode_of_fast {pc : BitVec 32} {res : Option (Nat × Kraken.RISCV.Instr)}
    (hLo : BOOT0_START.toNat ≤ pc.toNat)
    (hLt : pc.toNat - BOOT0_START.toNat < 0x14004)
    (hEven : pc.toNat % 2 = 0)
    (hFast : boot0FetchDecodeFast pc = res) :
    boot0FetchDecode pc = res :=
  (boot0FetchDecode_eq_fast pc hLo hLt hEven).trans hFast

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
