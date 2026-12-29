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
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]

private theorem nat_lt2_cases {n : Nat} (h : n < 2) : n = 0 ∨ n = 1 := by
  cases n with
  | zero => exact Or.inl rfl
  | succ n =>
    cases n with
    | zero => exact Or.inr rfl
    | succ n => exact absurd h (Nat.not_lt.mpr (Nat.add_le_add_right (Nat.zero_le n) 2))

private theorem nat_div_lt_of_lt_mul {a b c : Nat} (h : a < b * c) : a / c < b :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm b c ▸ h)

private theorem nat_ble_false_of_lt {a b : Nat} (h : b < a) : Nat.ble a b = false := by
  cases hb : Nat.ble a b with
  | false => rfl
  | true => exact absurd (Nat.le_of_ble_eq_true hb) (Nat.not_le_of_gt h)

private theorem nat_sub_even {a b : Nat} (ha : a % 2 = 0) (hb : b % 2 = 0) :
    (a - b) % 2 = 0 := by
  have h1 := Nat.div_add_mod a 2
  have h2 := Nat.div_add_mod b 2
  rw [ha, Nat.add_zero] at h1
  rw [hb, Nat.add_zero] at h2
  have hsub : a - b = 2 * (a / 2 - b / 2) := by
    rw [Nat.mul_sub, h1, h2]
  rw [hsub, Nat.mul_mod_right]

private theorem extract_append_ge_cs {m n s len : Nat} (a : BitVec m) (b : BitVec n)
    (hs : n ≤ s) : (a ++ b).extractLsb' s len = a.extractLsb' (s - n) len := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hge : ¬(s + i < n) := Nat.not_lt.mpr (Nat.le_trans hs (Nat.le_add_right s i))
  have heq : s + i - n = s - n + i := Nat.sub_add_comm hs
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
    hge, ↓reduceIte, heq]

private theorem extract_append_lt_cs {m n s len : Nat} (a : BitVec m) (b : BitVec n)
    (h : s + len ≤ n) : (a ++ b).extractLsb' s len = b.extractLsb' s len := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hlt : s + i < n := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi s) h
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
    hlt, ↓reduceIte]

private theorem extract_append_eq_cs {w s a b m : Nat} (x : BitVec w) (y : BitVec m) :
    x.extractLsb' (s + b) a ++ (x.extractLsb' s b ++ y) =
    (x.extractLsb' s (a + b) ++ y).cast (Nat.add_assoc a b m) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases him : i < m
  · have himb : i < b + m := Nat.lt_of_lt_of_le him (Nat.le_add_left m b)
    simp only [him, himb, ↓reduceIte]
  · have hgeM : m ≤ i := Nat.le_of_not_lt him
    by_cases himb : i < b + m
    · have hltB : i - m < b :=
        Nat.sub_lt_left_of_lt_add hgeM (by rw [Nat.add_comm]; exact himb)
      have hltAB : i - m < a + b := Nat.lt_of_lt_of_le hltB (Nat.le_add_left b a)
      simp only [him, himb, hltB, hltAB, ↓reduceIte, decide_true, Bool.true_and]
    · have hgeBM : b + m ≤ i := Nat.le_of_not_lt himb
      have hltA : i - (b + m) < a :=
        Nat.sub_lt_left_of_lt_add hgeBM (by rw [Nat.add_comm]; exact hi)
      have hltAB : i - m < a + b :=
        Nat.sub_lt_left_of_lt_add hgeM (by rw [show m + (a + b) = a + (b + m) by ac_rfl]; exact hi)
      have hadd : s + b + (i - (b + m)) = s + (i - m) := by
        rw [Nat.add_assoc, Nat.sub_add_eq, Nat.sub_right_comm,
          Nat.add_sub_of_le (Nat.le_sub_of_add_le hgeBM)]
      simp only [him, himb, hltA, hltAB, ↓reduceIte, decide_true, Bool.true_and, hadd]

private theorem bv_extract1_append_zero {n : Nat} (x : BitVec (n + 1))
    (hEven : x.getLsbD 0 = false) : x.extractLsb' 1 n ++ 0#1 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  cases i with
  | zero =>
    simp only [show (0 : Nat) < 1 from by decide, ↓reduceIte, BitVec.getLsbD_zero]
    exact hEven.symm
  | succ j =>
    have hnot : ¬(j + 1 < 1) := Nat.not_lt.mpr (Nat.succ_le_succ (Nat.zero_le j))
    have hj : j < n := Nat.lt_of_succ_lt_succ hi
    simp only [hnot, ↓reduceIte, Nat.add_sub_cancel, hj, decide_true, Bool.true_and,
      Nat.add_comm 1 j]

private theorem bv_signExtend_64_setWidth_32 {k : Nat} (hk1 : 1 ≤ k) (hk32 : k ≤ 32)
    (x : BitVec k) :
    ((Int64.ofBitVec (x.signExtend 64)).toBitVec.setWidth 32).toNat =
      if x.toNat ≥ 2 ^ (k - 1) then x.toNat + (0x100000000 - 2 ^ k) else x.toNat := by
  have hEq : (Int64.ofBitVec (x.signExtend 64)).toBitVec.setWidth 32 = x.signExtend 32 := by
    rw [Int64.toBitVec_ofBitVec]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi64 : i < 64 := Nat.lt_trans hi (by decide)
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
      BitVec.getLsbD_signExtend, hi64]
  rw [hEq]
  have hkEq : k - 1 + 1 = k := Nat.sub_add_cancel hk1
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv => lhs; rw [← hkEq]
    rw [Nat.pow_succ, Nat.mul_comm]
  have hlt := x.isLt
  have hMsb : x.msb = decide (x.toNat ≥ 2 ^ (k - 1)) := by
    have hkm1 : k - 1 < k := Nat.sub_lt hk1 (by decide)
    rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_eq_getElem hkm1,
      BitVec.getElem_eq_testBit_toNat, Nat.testBit, Nat.shiftRight_eq_div_pow]
    by_cases hge : x.toNat ≥ 2 ^ (k - 1)
    · have h1 : 1 ≤ x.toNat / 2 ^ (k - 1) :=
        (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by rw [Nat.one_mul]; exact hge)
      have h2 : x.toNat / 2 ^ (k - 1) < 2 :=
        (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by rw [← hpow]; exact hlt)
      have hd1 : x.toNat / 2 ^ (k - 1) = 1 :=
        Nat.le_antisymm (Nat.le_of_lt_succ h2) h1
      rw [hd1, decide_eq_true hge]; rfl
    · have hd0 : x.toNat / 2 ^ (k - 1) = 0 := Nat.div_eq_of_lt (Nat.lt_of_not_ge hge)
      rw [hd0, decide_eq_false hge]; rfl
  have h2k : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hk32
  have hSE : (x.signExtend 32).toNat =
      if x.msb then x.toNat + (2 ^ 32 - 2 ^ k) else x.toNat := by
    rw [BitVec.signExtend, BitVec.toNat_ofInt, BitVec.toInt_eq_toNat_cond]
    by_cases hge : x.toNat ≥ 2 ^ (k - 1)
    · have hmsbT : x.msb = true := by rw [hMsb]; exact decide_eq_true hge
      have hnotlt : ¬(2 * x.toNat < 2 ^ k) :=
        Nat.not_lt.mpr (by rw [hpow]; exact Nat.mul_le_mul_left 2 hge)
      simp only [hmsbT, hnotlt, ↓reduceIte]
      have hSubLe : x.toNat + (2 ^ 32 - 2 ^ k) < 2 ^ 32 := by
        have h1 : x.toNat + (2 ^ 32 - 2 ^ k) < 2 ^ k + (2 ^ 32 - 2 ^ k) :=
          Nat.add_lt_add_right hlt _
        rwa [Nat.add_sub_of_le h2k] at h1
      have hEqZ : ((x.toNat : Int) - ((2 ^ k : Nat) : Int)) =
          ((x.toNat + (2 ^ 32 - 2 ^ k) : Nat) : Int) + (-1 : Int) * ((2 ^ 32 : Nat) : Int) := by
        have hAddNat : x.toNat + (2 ^ 32 - 2 ^ k) + 2 ^ k = x.toNat + 2 ^ 32 := by
          rw [Nat.add_assoc, Nat.sub_add_cancel h2k]
        have hAddZ : ((x.toNat + (2 ^ 32 - 2 ^ k) : Nat) : Int) + ((2 ^ k : Nat) : Int) =
            (x.toNat : Int) + ((2 ^ 32 : Nat) : Int) := by
          rw [← Int.natCast_add, ← Int.natCast_add, hAddNat]
        rw [Int.neg_mul, Int.one_mul, ← Int.sub_eq_add_neg]
        apply Int.sub_eq_iff_eq_add.mpr
        rw [Int.sub_eq_add_neg, Int.add_assoc, Int.add_comm (-((2 ^ 32 : Nat) : Int)),
          ← Int.add_assoc, hAddZ, Int.add_assoc, Int.add_right_neg, Int.add_zero]
      rw [hEqZ, Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hSubLe), Int.toNat_natCast]
    · have hmsbF : x.msb = false := by rw [hMsb]; exact decide_eq_false hge
      have hlt2 : 2 * x.toNat < 2 ^ k := by
        rw [hpow]; exact Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge hge) (by decide)
      simp only [hmsbF, hlt2, Bool.false_eq_true, ↓reduceIte]
      rw [Int.emod_eq_of_lt (Int.natCast_nonneg _)
        (Int.ofNat_lt.mpr (Nat.lt_of_lt_of_le hlt h2k)), Int.toNat_natCast]
  rw [hSE, hMsb]
  by_cases hge : x.toNat ≥ 2 ^ (k - 1)
  · simp only [hge, ↓reduceIte]; rfl
  · simp only [hge, ↓reduceIte]; rfl

private theorem bv_append_toNat {m n : Nat} (a : BitVec m) (b : BitVec n) :
    (a ++ b).toNat = b.toNat + a.toNat * 2 ^ n := by
  rw [BitVec.toNat_append]
  exact or_shiftLeft_eq_add b.toNat a.toNat n b.isLt

private theorem sign_branch_eq {s M r d : Nat} (hs : s < 2) (hr : r < M) :
    (if s * M + r ≥ M then s * M + r + d else s * M + r) =
      match Nat.beq s 1 with | true => (s * M + r) + d | false => s * M + r := by
  rcases nat_lt2_cases hs with rfl | rfl
  · simp only [Nat.zero_mul, Nat.zero_add, Nat.not_le_of_gt hr, ↓reduceIte]
  · simp only [Nat.one_mul, Nat.le_add_right M r, ↓reduceIte]

private theorem immI32Nat_eq (w : BitVec 32) :
    ((rvImmI w).toBitVec.setWidth 32).toNat = immI32Nat w.toNat := by
  unfold rvImmI immI32Nat
  rw [bv_signExtend_64_setWidth_32 (by decide) (by decide)]
  have hex : (w.extractLsb' 20 12).toNat = w.toNat / 0x100000 := by
    rw [bv_extractLsb'_toNat]
    exact Nat.mod_eq_of_lt (nat_div_lt_of_lt_mul w.isLt)
  rw [hex, show (0x100000000 - 2 ^ 12 : Nat) = 0xFFFFF000 from by decide]
  simp only [natDiv_eq, natAdd_eq]
  by_cases h : w.toNat / 0x100000 ≥ 2048
  · simp only [h, ↓reduceIte, Nat.ble_eq_true_of_le h]
  · simp only [h, ↓reduceIte, nat_ble_false_of_lt (Nat.lt_of_not_ge h)]

private theorem immJ32Nat_eq (w : BitVec 32) :
    ((rvImmJ w).toBitVec.setWidth 32).toNat = immJ32Nat w.toNat := by
  unfold rvImmJ immJ32Nat
  rw [bv_signExtend_64_setWidth_32 (by decide) (by decide)]
  let lo : BitVec 20 :=
    w.extractLsb' 12 8 ++ (w.extractLsb' 20 1 ++ (w.extractLsb' 21 10 ++ 0#1))
  have hEq :
      (w.extractLsb' 31 1 ++ (w.extractLsb' 12 8 ++ (w.extractLsb' 20 1 ++
        (w.extractLsb' 21 10 ++ 0#1)))).toNat =
      (w.extractLsb' 31 1).toNat * 2 ^ 20 + lo.toNat := by
    change (w.extractLsb' 31 1 ++ lo).toNat = _
    rw [bv_append_toNat, Nat.add_comm]
  have hs : (w.extractLsb' 31 1).toNat = w.toNat / 0x80000000 := by
    rw [bv_extractLsb'_toNat]
    exact Nat.mod_eq_of_lt (nat_div_lt_of_lt_mul (b := 2) w.isLt)
  have hlo : lo.toNat =
      ((w.toNat / 0x1000) % 256) * 0x1000 +
      (((w.toNat / 0x100000) % 2) * 0x800 + ((w.toNat / 0x200000) % 1024) * 2) := by
    dsimp only [lo]
    repeat rw [bv_append_toNat]
    simp only [bv_extractLsb'_toNat, BitVec.toNat_ofNat, Nat.reduceAdd, Nat.reducePow, Nat.zero_mod,
      Nat.zero_add]
    ac_rfl
  rw [hEq, hs, show (2 ^ 20 : Nat) = 0x100000 from rfl,
      show (0x100000000 - 2 ^ 21 : Nat) = 0xFFE00000 from by decide]
  have hBr := sign_branch_eq (s := w.toNat / 0x80000000) (M := 0x100000)
    (r := lo.toNat) (d := 0xFFE00000) (nat_div_lt_of_lt_mul (b := 2) w.isLt) lo.isLt
  rw [hBr, hlo]; simp only [natDiv_eq, natMod_eq, natAdd_eq, natMul_eq]
  rw [← Nat.add_assoc]; rfl

private theorem immB32Nat_eq (w : BitVec 32) :
    ((rvImmB w).toBitVec.setWidth 32).toNat = immB32Nat w.toNat := by
  unfold rvImmB immB32Nat
  rw [bv_signExtend_64_setWidth_32 (by decide) (by decide)]
  let lo : BitVec 12 :=
    w.extractLsb' 7 1 ++ (w.extractLsb' 25 6 ++ (w.extractLsb' 8 4 ++ 0#1))
  have hEq :
      (w.extractLsb' 31 1 ++ (w.extractLsb' 7 1 ++ (w.extractLsb' 25 6 ++
        (w.extractLsb' 8 4 ++ 0#1)))).toNat =
      (w.extractLsb' 31 1).toNat * 2 ^ 12 + lo.toNat := by
    change (w.extractLsb' 31 1 ++ lo).toNat = _
    rw [bv_append_toNat, Nat.add_comm]
  have hs : (w.extractLsb' 31 1).toNat = w.toNat / 0x80000000 := by
    rw [bv_extractLsb'_toNat]
    exact Nat.mod_eq_of_lt (nat_div_lt_of_lt_mul (b := 2) w.isLt)
  have hlo : lo.toNat =
      ((w.toNat / 128) % 2) * 0x800 +
      (((w.toNat / 0x2000000) % 64) * 32 + ((w.toNat / 256) % 16) * 2) := by
    dsimp only [lo]
    repeat rw [bv_append_toNat]
    simp only [bv_extractLsb'_toNat, BitVec.toNat_ofNat, Nat.reduceAdd, Nat.reducePow, Nat.zero_mod,
      Nat.zero_add]
    ac_rfl
  rw [hEq, hs, show (2 ^ 12 : Nat) = 0x1000 from rfl,
      show (0x100000000 - 2 ^ 13 : Nat) = 0xFFFFE000 from by decide]
  have hBr := sign_branch_eq (s := w.toNat / 0x80000000) (M := 0x1000)
    (r := lo.toNat) (d := 0xFFFFE000) (nat_div_lt_of_lt_mul (b := 2) w.isLt) lo.isLt
  rw [hBr, hlo]; simp only [natDiv_eq, natMod_eq, natAdd_eq, natMul_eq]
  rw [← Nat.add_assoc]; rfl

private theorem bv_extractLsb'_self {n : Nat} (a : BitVec n) : a.extractLsb' 0 n = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]

private theorem rvImmJ_encJ (imm : BitVec 21) (rd : BitVec 5) (hEven : imm.getLsbD 0 = false) :
    rvImmJ (encJ imm rd) = Int64.ofBitVec (imm.signExtend 64) := by
  unfold rvImmJ
  have h31 : (encJ imm rd).extractLsb' 31 1 = imm.extractLsb' 20 1 := by
    unfold encJ; rw [extract_append_ge_cs _ _ (by decide)]; exact bv_extractLsb'_self _
  have h21 : (encJ imm rd).extractLsb' 21 10 = imm.extractLsb' 1 10 := by
    unfold encJ
    rw [extract_append_lt_cs _ _ (by decide), extract_append_ge_cs _ _ (by decide)]
    exact bv_extractLsb'_self _
  have h20 : (encJ imm rd).extractLsb' 20 1 = imm.extractLsb' 11 1 := by
    unfold encJ
    rw [extract_append_lt_cs _ _ (by decide), extract_append_lt_cs _ _ (by decide),
      extract_append_ge_cs _ _ (by decide)]; exact bv_extractLsb'_self _
  have h12 : (encJ imm rd).extractLsb' 12 8 = imm.extractLsb' 12 8 := by
    unfold encJ
    rw [extract_append_lt_cs _ _ (by decide), extract_append_lt_cs _ _ (by decide),
      extract_append_lt_cs _ _ (by decide), extract_append_ge_cs _ _ (by decide)]
    exact bv_extractLsb'_self _
  dsimp only
  rw [h31, h12, h20, h21]
  congr 1; congr 1
  refine (extract_append_eq_cs (s := 12) (a := 1) (b := 8) imm _).trans ?_
  refine (extract_append_eq_cs (s := 11) (a := 9) (b := 1) imm _).trans ?_
  refine (extract_append_eq_cs (s := 1) (a := 10) (b := 10) imm _).trans ?_
  exact bv_extract1_append_zero imm hEven

private theorem rvImmB_encB (imm : BitVec 13) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (hEven : imm.getLsbD 0 = false) :
    rvImmB (encB imm rs2 rs1 f3) = Int64.ofBitVec (imm.signExtend 64) := by
  unfold rvImmB
  have h31 : (encB imm rs2 rs1 f3).extractLsb' 31 1 = imm.extractLsb' 12 1 := by
    unfold encB; rw [extract_append_ge_cs _ _ (by decide)]; exact bv_extractLsb'_self _
  have h25 : (encB imm rs2 rs1 f3).extractLsb' 25 6 = imm.extractLsb' 5 6 := by
    unfold encB
    rw [extract_append_lt_cs _ _ (by decide), extract_append_ge_cs _ _ (by decide)]
    exact bv_extractLsb'_self _
  have h8 : (encB imm rs2 rs1 f3).extractLsb' 8 4 = imm.extractLsb' 1 4 := by
    unfold encB
    rw [extract_append_lt_cs _ _ (by decide), extract_append_lt_cs _ _ (by decide),
      extract_append_lt_cs _ _ (by decide), extract_append_lt_cs _ _ (by decide),
      extract_append_lt_cs _ _ (by decide), extract_append_ge_cs _ _ (by decide)]
    exact bv_extractLsb'_self _
  have h7 : (encB imm rs2 rs1 f3).extractLsb' 7 1 = imm.extractLsb' 11 1 := by
    unfold encB
    rw [extract_append_lt_cs _ _ (by decide), extract_append_lt_cs _ _ (by decide),
      extract_append_lt_cs _ _ (by decide), extract_append_lt_cs _ _ (by decide),
      extract_append_lt_cs _ _ (by decide), extract_append_lt_cs _ _ (by decide),
      extract_append_ge_cs _ _ (by decide)]; exact bv_extractLsb'_self _
  dsimp only
  rw [h31, h7, h25, h8]
  congr 1; congr 1
  refine (extract_append_eq_cs (s := 11) (a := 1) (b := 1) imm _).trans ?_
  refine (extract_append_eq_cs (s := 5) (a := 2) (b := 6) imm _).trans ?_
  refine (extract_append_eq_cs (s := 1) (a := 8) (b := 4) imm _).trans ?_
  exact bv_extract1_append_zero imm hEven

private theorem signExtend_signExtend {a b c : Nat} (ha1 : 1 ≤ a) (hab : a ≤ b) (_hbc : b ≤ c)
    (x : BitVec a) :
    (x.signExtend b).signExtend c = x.signExtend c := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and]
  by_cases hia : i < a
  · have hib : i < b := Nat.lt_of_lt_of_le hia hab
    simp only [hia, hib, ↓reduceIte, decide_true, Bool.true_and]
  · by_cases hib : i < b
    · simp only [hia, hib, ↓reduceIte, decide_true, Bool.true_and]
    · have hbPos : 0 < b := Nat.lt_of_lt_of_le ha1 hab
      simp only [hia, hib, ↓reduceIte, BitVec.msb_signExtend]
      by_cases hba : b ≤ a
      · have hEq : b = a := Nat.le_antisymm hba hab
        subst hEq
        simp only [hbPos, decide_true, Bool.true_and, Nat.le_refl, ↓reduceIte,
          BitVec.getMsbD_eq_getLsbD, BitVec.msb_eq_getLsbD_last, Nat.sub_self, Nat.sub_zero]
      · simp only [hbPos, decide_true, Bool.true_and, hba, ↓reduceIte]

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
  let lo : BitVec 11 :=
    h.extractLsb' 8 1 ++ (h.extractLsb' 9 2 ++ (h.extractLsb' 6 1 ++
      (h.extractLsb' 7 1 ++ (h.extractLsb' 2 1 ++ (h.extractLsb' 11 1 ++
        (h.extractLsb' 3 3 ++ 0#1))))))
  have hraw : raw12.toNat = ((h.toNat / 4096) % 2) * 2048 + lo.toNat := by
    change (h.extractLsb' 12 1 ++ lo).toNat = _
    rw [bv_append_toNat, bv_extractLsb'_toNat, Nat.add_comm]
  have hlo : lo.toNat =
      ((h.toNat / 256) % 2) * 1024 +
        (((h.toNat / 512) % 4) * 256 + ((h.toNat / 64) % 2) * 128) +
        ((((h.toNat / 128) % 2) * 64 + ((h.toNat / 4) % 2) * 32) +
          (((h.toNat / 2048) % 2) * 16 + ((h.toNat / 8) % 8) * 2)) := by
    dsimp only [lo]
    repeat rw [bv_append_toNat]
    simp only [bv_extractLsb'_toNat, BitVec.toNat_ofNat, Nat.reduceAdd, Nat.reducePow, Nat.zero_mod,
      Nat.zero_add]
    ac_rfl
  rw [hraw, show (2 ^ 11 : Nat) = 2048 from rfl,
      show (0x100000000 - 2 ^ 12 : Nat) = 0xFFFFF000 from by decide]
  have hBr := sign_branch_eq (s := (h.toNat / 4096) % 2) (M := 2048)
    (r := lo.toNat) (d := 0xFFFFF000) (Nat.mod_lt _ (by decide)) lo.isLt
  rw [hBr, hlo]
  simp only [natDiv_eq, natMod_eq, natAdd_eq, natMul_eq]
  have hAssoc : ∀ a b c d : Nat, a + (b + c + d) = (a + b + c) + d := fun _ _ _ _ => by
    ac_rfl
  rw [hAssoc]; rfl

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
  let lo : BitVec 8 :=
    h.extractLsb' 5 2 ++ (h.extractLsb' 2 1 ++ (h.extractLsb' 10 2 ++
      (h.extractLsb' 3 2 ++ 0#1)))
  have hraw : raw9.toNat = ((h.toNat / 4096) % 2) * 256 + lo.toNat := by
    change (h.extractLsb' 12 1 ++ lo).toNat = _
    rw [bv_append_toNat, bv_extractLsb'_toNat, Nat.add_comm]
  have hlo : lo.toNat =
      ((h.toNat / 32) % 4) * 64 +
        (((h.toNat / 4) % 2) * 32 +
          (((h.toNat / 1024) % 4) * 8 + ((h.toNat / 8) % 4) * 2)) := by
    dsimp only [lo]
    repeat rw [bv_append_toNat]
    simp only [bv_extractLsb'_toNat, BitVec.toNat_ofNat, Nat.reduceAdd, Nat.reducePow, Nat.zero_mod,
      Nat.zero_add]
    ac_rfl
  rw [hraw, show (2 ^ 8 : Nat) = 256 from rfl,
      show (0x100000000 - 2 ^ 9 : Nat) = 0xFFFFFE00 from by decide]
  have hBr := sign_branch_eq (s := (h.toNat / 4096) % 2) (M := 256)
    (r := lo.toNat) (d := 0xFFFFFE00) (Nat.mod_lt _ (by decide)) lo.isLt
  rw [hBr, hlo]
  simp only [natDiv_eq, natMod_eq, natAdd_eq, natMul_eq]
  rw [← Nat.add_assoc]; rfl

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
  have hdiv : w.toNat / 2 ^ 12 < 2 ^ 20 := nat_div_lt_of_lt_mul hlt
  have hex : (w.extractLsb' 12 20).toNat = w.toNat / 4096 := by
    rw [bv_extractLsb'_toNat, Nat.mod_eq_of_lt hdiv]
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth]
  have h64 : (Int64.ofNat (w.extractLsb' 12 20).toNat).toBitVec.toNat = w.toNat / 4096 := by
    rw [hex]; change (w.toNat / 4096) % 2 ^ 64 = w.toNat / 4096
    exact Nat.mod_eq_of_lt (Nat.lt_trans hdiv (by decide))
  rw [h64, Nat.mod_eq_of_lt (Nat.lt_trans hdiv (by decide)), Nat.shiftLeft_eq]
  have hmul : (w.toNat / 4096) * 2 ^ 12 = w.toNat - w.toNat % 4096 :=
    Nat.eq_sub_of_add_eq
      (by rw [show (2 ^ 12 : Nat) = 4096 from rfl, Nat.mul_comm, Nat.div_add_mod])
  rw [hmul, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlt)]

private def isInt64Expr : ConstExpr → Prop
  | .int64 _ => True
  | _ => False

private def OpTargetsInt64 : Operation → Prop
  | .JAL _ t | .JALR _ _ t | .BEQ _ _ t | .BNE _ _ t
  | .BLT _ _ t | .BGE _ _ t | .BLTU _ _ t | .BGEU _ _ t => isInt64Expr t
  | _ => True

private theorem decode_if_nonCf {c : Bool} {op op0 : Operation} {e : Option Instr}
    (h : (if c = true then some ⟨op0⟩ else e) = some ⟨op⟩)
    (h0 : OpTargetsInt64 op0 ∧ classifyOp op0 = .fallthroughNoMtvec)
    (he : e = some ⟨op⟩ → OpTargetsInt64 op ∧ classifyOp op = .fallthroughNoMtvec) :
    OpTargetsInt64 op ∧ classifyOp op = .fallthroughNoMtvec := by
  cases c with
  | true => injection h with hi; injection hi with ho; subst ho; exact h0
  | false => exact he h

private theorem decode_if_none {c : Bool} {op : Operation} {e : Option Instr}
    (h : (if c = true then none else e) = some ⟨op⟩)
    (he : e = some ⟨op⟩ → OpTargetsInt64 op ∧ classifyOp op = .fallthroughNoMtvec) :
    OpTargetsInt64 op ∧ classifyOp op = .fallthroughNoMtvec := by
  cases c with
  | true => cases h
  | false => exact he h

private theorem decodeBranch_full {w : BitVec 32} {op : Operation}
    (h : decodeBranch w = some ⟨op⟩) :
    OpTargetsInt64 op ∧ classifyOp op = .branch (rvImmB w) := by
  unfold decodeBranch at h
  generalize rvFunct3 w = f3, Reg.ofBitVec5 (rvRs1 w) = rs1,
    Reg.ofBitVec5 (rvRs2 w) = rs2, rvImmB w = imm at h
  dsimp only at h
  have step : ∀ {c : Bool} {op0 : Operation} {e : Option Instr},
      (if c = true then some ⟨op0⟩ else e) = some ⟨op⟩ →
      (OpTargetsInt64 op0 ∧ classifyOp op0 = .branch imm) →
      (e = some ⟨op⟩ → OpTargetsInt64 op ∧ classifyOp op = .branch imm) →
      OpTargetsInt64 op ∧ classifyOp op = .branch imm := by
    intro c op0 e h' h0 he
    cases c with
    | true => injection h' with hi; injection hi with ho; subst ho; exact h0
    | false => exact he h'
  exact step h ⟨trivial, rfl⟩ fun h => step h ⟨trivial, rfl⟩ fun h =>
    step h ⟨trivial, rfl⟩ fun h => step h ⟨trivial, rfl⟩ fun h =>
    step h ⟨trivial, rfl⟩ fun h => step h ⟨trivial, rfl⟩ fun h => by cases h

theorem decodeBranch_classify {w : BitVec 32} {op : Operation}
    (h : decodeBranch w = some ⟨op⟩) :
    classifyOp op = .branch (rvImmB w) := (decodeBranch_full h).2

private theorem decodeLoad_nonCf {w : BitVec 32} {op : Operation}
    (h : decodeLoad .RV32 w = some ⟨op⟩) :
    OpTargetsInt64 op ∧ classifyOp op = .fallthroughNoMtvec := by
  unfold decodeLoad at h
  generalize rvFunct3 w = f3, Reg.ofBitVec5 (rvRd w) = rd,
    MemExpr.mk (Reg.ofBitVec5 (rvRs1 w)) (.int64 (rvImmI w)) = me at h
  dsimp only at h
  exact decode_if_nonCf h ⟨trivial, rfl⟩ fun h => decode_if_nonCf h ⟨trivial, rfl⟩ fun h =>
    decode_if_nonCf h ⟨trivial, rfl⟩ fun h => decode_if_none h fun h =>
    decode_if_nonCf h ⟨trivial, rfl⟩ fun h => decode_if_nonCf h ⟨trivial, rfl⟩ fun h =>
    decode_if_none h fun h => by cases h

private theorem decodeStore_nonCf {w : BitVec 32} {op : Operation}
    (h : decodeStore .RV32 w = some ⟨op⟩) :
    OpTargetsInt64 op ∧ classifyOp op = .fallthroughNoMtvec := by
  unfold decodeStore at h
  generalize rvFunct3 w = f3, Reg.ofBitVec5 (rvRs2 w) = rs2,
    MemExpr.mk (Reg.ofBitVec5 (rvRs1 w)) (.int64 (rvImmS w)) = me at h
  dsimp only at h
  exact decode_if_nonCf h ⟨trivial, rfl⟩ fun h => decode_if_nonCf h ⟨trivial, rfl⟩ fun h =>
    decode_if_nonCf h ⟨trivial, rfl⟩ fun h => decode_if_none h fun h => by cases h

private theorem decodeOpImm_nonCf {w : BitVec 32} {op : Operation}
    (h : decodeOpImm .RV32 w = some ⟨op⟩) :
    OpTargetsInt64 op ∧ classifyOp op = .fallthroughNoMtvec := by
  unfold decodeOpImm at h
  generalize rvFunct3 w = f3, Reg.ofBitVec5 (rvRd w) = rd, Reg.ofBitVec5 (rvRs1 w) = rs1,
    rvImmI w = imm, rvFunct7 w = f7, (w.extractLsb' 20 5).toNat = sh at h
  dsimp only at h
  exact decode_if_nonCf h ⟨trivial, rfl⟩ fun h => decode_if_nonCf h ⟨trivial, rfl⟩ fun h =>
    decode_if_nonCf h ⟨trivial, rfl⟩ fun h => decode_if_nonCf h ⟨trivial, rfl⟩ fun h =>
    decode_if_nonCf h ⟨trivial, rfl⟩ fun h => decode_if_nonCf h ⟨trivial, rfl⟩ fun h => by
      cases hc1 : (f3 == 1#3) with
      | true =>
        simp only [hc1, ↓reduceIte] at h
        exact decode_if_nonCf h ⟨trivial, rfl⟩ fun h => by cases h
      | false =>
        simp only [hc1, Bool.false_eq_true, ↓reduceIte] at h
        cases hc5 : (f3 == 5#3) with
        | true =>
          simp only [hc5, ↓reduceIte] at h
          exact decode_if_nonCf h ⟨trivial, rfl⟩ fun h =>
            decode_if_nonCf h ⟨trivial, rfl⟩ fun h => by cases h
        | false => simp only [hc5, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem decodeOpReg_nonCf {w : BitVec 32} {op : Operation}
    (h : decodeOpReg w = some ⟨op⟩) :
    OpTargetsInt64 op ∧ classifyOp op = .fallthroughNoMtvec := by
  unfold decodeOpReg at h
  generalize Reg.ofBitVec5 (rvRd w) = rd, Reg.ofBitVec5 (rvRs1 w) = rs1,
    Reg.ofBitVec5 (rvRs2 w) = rs2, rvFunct3 w = f3, rvFunct7 w = f7 at h
  dsimp only at h
  cases hf70 : (f7 == 0#7) with
  | true =>
    simp only [hf70, ↓reduceIte] at h
    exact decode_if_nonCf h ⟨trivial, rfl⟩ fun h => decode_if_nonCf h ⟨trivial, rfl⟩ fun h =>
      decode_if_nonCf h ⟨trivial, rfl⟩ fun h => decode_if_nonCf h ⟨trivial, rfl⟩ fun h =>
      decode_if_nonCf h ⟨trivial, rfl⟩ fun h => decode_if_nonCf h ⟨trivial, rfl⟩ fun h =>
      decode_if_nonCf h ⟨trivial, rfl⟩ fun h => by
        injection h with hi; injection hi with ho; subst ho; exact ⟨trivial, rfl⟩
  | false =>
    simp only [hf70, Bool.false_eq_true, ↓reduceIte] at h
    cases hf7s : (f7 == 0b0100000#7) with
    | true =>
      simp only [hf7s, ↓reduceIte] at h
      exact decode_if_nonCf h ⟨trivial, rfl⟩ fun h =>
        decode_if_nonCf h ⟨trivial, rfl⟩ fun h => by cases h
    | false =>
      simp only [hf7s, Bool.false_eq_true, ↓reduceIte] at h
      cases hf7m : (f7 == 1#7) with
      | true =>
        simp only [hf7m, ↓reduceIte] at h
        exact decode_if_nonCf h ⟨trivial, rfl⟩ fun h => decode_if_nonCf h ⟨trivial, rfl⟩ fun h =>
          decode_if_nonCf h ⟨trivial, rfl⟩ fun h => decode_if_nonCf h ⟨trivial, rfl⟩ fun h =>
          decode_if_nonCf h ⟨trivial, rfl⟩ fun h => decode_if_nonCf h ⟨trivial, rfl⟩ fun h =>
          decode_if_nonCf h ⟨trivial, rfl⟩ fun h => by
            injection h with hi; injection hi with ho; subst ho; exact ⟨trivial, rfl⟩
      | false => simp only [hf7m, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem decodeMiscMem_nonCf {w : BitVec 32} {op : Operation}
    (h : decodeMiscMem w = some ⟨op⟩) :
    OpTargetsInt64 op ∧ classifyOp op = .fallthroughNoMtvec := by
  unfold decodeMiscMem at h
  generalize rvFunct3 w = f3, w.extractLsb' 24 4 = p, w.extractLsb' 20 4 = s at h
  dsimp only at h
  exact decode_if_nonCf h ⟨trivial, rfl⟩ fun h => decode_if_nonCf h ⟨trivial, rfl⟩ fun h =>
    decode_if_nonCf h ⟨trivial, rfl⟩ fun h => by cases h

private theorem decodeAmo_nonCf {w : BitVec 32} {op : Operation}
    (h : decodeAmo w = some ⟨op⟩) :
    OpTargetsInt64 op ∧ classifyOp op = .fallthroughNoMtvec := by
  unfold decodeAmo at h
  generalize rvFunct3 w = f3, w.extractLsb' 27 5 = f5, Reg.ofBitVec5 (rvRd w) = rd,
    Reg.ofBitVec5 (rvRs1 w) = rs1, rvRs2 w = rs2b at h
  dsimp only at h
  cases hf3 : (f3 == 2#3) with
  | false => simp only [hf3, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | true =>
    simp only [hf3, ↓reduceIte] at h
    generalize Reg.ofBitVec5 rs2b = rs2 at h
    cases hf5 : (f5 == 0b00010#5) with
    | true =>
      simp only [hf5, ↓reduceIte] at h
      exact decode_if_nonCf h ⟨trivial, rfl⟩ fun h => by cases h
    | false =>
      simp only [hf5, Bool.false_eq_true, ↓reduceIte] at h
      exact decode_if_nonCf h ⟨trivial, rfl⟩ fun h => decode_if_nonCf h ⟨trivial, rfl⟩ fun h =>
        decode_if_nonCf h ⟨trivial, rfl⟩ fun h => decode_if_nonCf h ⟨trivial, rfl⟩ fun h =>
        decode_if_nonCf h ⟨trivial, rfl⟩ fun h => decode_if_nonCf h ⟨trivial, rfl⟩ fun h =>
        decode_if_nonCf h ⟨trivial, rfl⟩ fun h => decode_if_nonCf h ⟨trivial, rfl⟩ fun h =>
        decode_if_nonCf h ⟨trivial, rfl⟩ fun h => decode_if_nonCf h ⟨trivial, rfl⟩ fun h => by
          cases h

private def Decode32Post (w : BitVec 32) (op : Operation) : Prop :=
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
  | .trap => True

private theorem decode32Post_of_nonCf {w : BitVec 32} {op : Operation}
    (h : OpTargetsInt64 op ∧ classifyOp op = .fallthroughNoMtvec) :
    OpTargetsInt64 op ∧ Decode32Post w op :=
  ⟨h.1, by unfold Decode32Post; rw [h.2]; trivial⟩

private theorem decodeSystem_full {w : BitVec 32} {op : Operation}
    (hOp : w.toNat % 128 = 0x73) (h : decodeSystem w = some ⟨op⟩) :
    OpTargetsInt64 op ∧ Decode32Post w op := by
  unfold decodeSystem at h
  dsimp only at h
  cases hf0 : (rvFunct3 w == 0#3) with
  | true =>
    simp only [hf0, ↓reduceIte] at h
    cases hc1 : (w == 0x00000073#32) with
    | true =>
      simp only [hc1, ↓reduceIte] at h
      injection h with hi; injection hi with ho; subst ho; exact ⟨trivial, trivial⟩
    | false =>
      simp only [hc1, Bool.false_eq_true, ↓reduceIte] at h
      cases hc2 : (w == 0x00100073#32) with
      | true =>
        simp only [hc2, ↓reduceIte] at h
        injection h with hi; injection hi with ho; subst ho; exact ⟨trivial, trivial⟩
      | false =>
        simp only [hc2, Bool.false_eq_true, ↓reduceIte] at h
        cases hm : (w == 0x30200073#32) with
        | true =>
          simp only [hm, ↓reduceIte] at h; injection h with hi; injection hi with ho; subst ho
          exact ⟨trivial, congrArg BitVec.toNat (beq_iff_eq.mp hm)⟩
        | false =>
          simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
          cases hc4 : (w == 0x10500073#32) with
          | true =>
            simp only [hc4, ↓reduceIte] at h; injection h with hi; injection hi with ho; subst ho
            exact ⟨trivial, trivial⟩
          | false => simp only [hc4, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | false =>
    simp only [hf0, Bool.false_eq_true, ↓reduceIte] at h
    have hf3Ne : (w.toNat / 4096) % 8 ≠ 0 := by
      intro hz
      have h0 : rvFunct3 w = 0#3 := BitVec.eq_of_toNat_eq (by rw [rvFunct3_toNat]; exact hz)
      rw [h0] at hf0; cases hf0
    have hCsrNat : (w.extractLsb' 20 12).toNat = w.toNat / 0x100000 := by
      rw [bv_extractLsb'_toNat]
      exact Nat.mod_eq_of_lt (nat_div_lt_of_lt_mul (b := 2 ^ 12) w.isLt)
    have hCsr : ∀ (op' : Operation), OpTargetsInt64 op' →
        classifyOp op' =
          (if w.extractLsb' 20 12 == 0x305#12 then .csrMtvec op' else .fallthroughNoMtvec) →
        OpTargetsInt64 op' ∧ Decode32Post w op' := by
      intro op' ht hcl
      refine ⟨ht, ?_⟩
      unfold Decode32Post; rw [hcl]
      cases h305 : (w.extractLsb' 20 12 == 0x305#12) with
      | true =>
        refine ⟨hOp, hf3Ne, ?_⟩
        rw [← hCsrNat, beq_iff_eq.mp h305]; rfl
      | false => trivial
    generalize rvFunct3 w = f3, Reg.ofBitVec5 (rvRd w) = rd, rvRs1 w = rs1b at h
    have step : ∀ {c : Bool} {op0 : Operation} {e : Option Instr},
        (if c = true then some ⟨op0⟩ else e) = some ⟨op⟩ →
        (OpTargetsInt64 op0 ∧ Decode32Post w op0) →
        (e = some ⟨op⟩ → OpTargetsInt64 op ∧ Decode32Post w op) →
        OpTargetsInt64 op ∧ Decode32Post w op := by
      intro c op0 e h' h0 he
      cases c with
      | true => injection h' with hi; injection hi with ho; subst ho; exact h0
      | false => exact he h'
    exact step h (hCsr _ trivial rfl) fun h => step h (hCsr _ trivial rfl) fun h =>
      step h (hCsr _ trivial rfl) fun h => step h (hCsr _ trivial rfl) fun h =>
      step h (hCsr _ trivial rfl) fun h => step h (hCsr _ trivial rfl) fun h => by cases h

private theorem decode32_full {w : BitVec 32} {op : Operation}
    (h : decode32 .RV32 w = some ⟨op⟩) :
    OpTargetsInt64 op ∧ Decode32Post w op := by
  unfold decode32 at h
  dsimp only at h
  have hOpEq : ∀ k : BitVec 7, (rvOpcode w == k) = true → w.toNat % 128 = k.toNat := by
    intro k hk; rw [← rvOpcode_toNat, beq_iff_eq.mp hk]
  have hRdEq : rvRd w = BitVec.ofNat 5 ((w.toNat / 128) % 32) := by
    apply BitVec.eq_of_toNat_eq
    rw [rvRd_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  have hRs1Eq : rvRs1 w = BitVec.ofNat 5 ((w.toNat / 32768) % 32) := by
    apply BitVec.eq_of_toNat_eq
    rw [rvRs1_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  cases h1 : (rvOpcode w == opLui) with
  | true =>
    simp only [h1, ↓reduceIte] at h
    injection h with hi; injection hi with ho; subst ho; exact ⟨trivial, trivial⟩
  | false =>
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    cases h2 : (rvOpcode w == opAuipc) with
    | true =>
      simp only [h2, ↓reduceIte] at h; injection h with hi; injection hi with ho; subst ho
      exact ⟨trivial, hOpEq _ h2, by rw [hRdEq], rvImmU_shl12 w⟩
    | false =>
      simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      cases h3 : (rvOpcode w == opJal) with
      | true =>
        simp only [h3, ↓reduceIte] at h; injection h with hi; injection hi with ho; subst ho
        exact ⟨trivial, hOpEq _ h3, by rw [hRdEq], immJ32Nat_eq w⟩
      | false =>
        simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
        cases h4 : (rvOpcode w == opJalr) with
        | true =>
          simp only [h4, ↓reduceIte] at h
          cases hf3 : (rvFunct3 w == 0#3) with
          | false => simp only [hf3, Bool.false_eq_true, ↓reduceIte] at h; cases h
          | true =>
            simp only [hf3, ↓reduceIte] at h; injection h with hi; injection hi with ho; subst ho
            exact ⟨trivial, hOpEq _ h4, by rw [← rvFunct3_toNat, beq_iff_eq.mp hf3]; rfl,
              by rw [hRdEq], by rw [hRs1Eq], immI32Nat_eq w⟩
        | false =>
          simp only [h4, Bool.false_eq_true, ↓reduceIte] at h
          cases h5 : (rvOpcode w == opBranch) with
          | true =>
            simp only [h5, ↓reduceIte] at h; rcases decodeBranch_full h with ⟨ht, hcl⟩
            exact ⟨ht, by unfold Decode32Post; rw [hcl]; exact ⟨hOpEq _ h5, immB32Nat_eq w⟩⟩
          | false =>
            simp only [h5, Bool.false_eq_true, ↓reduceIte] at h
            cases h6 : (rvOpcode w == opLoad) with
            | true =>
              simp only [h6, ↓reduceIte] at h; exact decode32Post_of_nonCf (decodeLoad_nonCf h)
            | false =>
              simp only [h6, Bool.false_eq_true, ↓reduceIte] at h
              cases h7 : (rvOpcode w == opStore) with
              | true =>
                simp only [h7, ↓reduceIte] at h; exact decode32Post_of_nonCf (decodeStore_nonCf h)
              | false =>
                simp only [h7, Bool.false_eq_true, ↓reduceIte] at h
                cases h8 : (rvOpcode w == opImm) with
                | true =>
                  simp only [h8, ↓reduceIte] at h; exact decode32Post_of_nonCf (decodeOpImm_nonCf h)
                | false =>
                  simp only [h8, Bool.false_eq_true, ↓reduceIte] at h
                  cases h9 : (rvOpcode w == opImm32) with
                  | true => simp only [h9, ↓reduceIte] at h; unfold decodeOpImm32 at h; cases h
                  | false =>
                    simp only [h9, Bool.false_eq_true, ↓reduceIte] at h
                    cases h10 : (rvOpcode w == opReg) with
                    | true =>
                      simp only [h10, ↓reduceIte] at h
                      exact decode32Post_of_nonCf (decodeOpReg_nonCf h)
                    | false =>
                      simp only [h10, Bool.false_eq_true, ↓reduceIte] at h
                      cases h11 : (rvOpcode w == opReg32) with
                      | true => simp only [h11, ↓reduceIte] at h; unfold decodeOpReg32 at h; cases h
                      | false =>
                        simp only [h11, Bool.false_eq_true, ↓reduceIte] at h
                        cases h12 : (rvOpcode w == opMiscMem) with
                        | true =>
                          simp only [h12, ↓reduceIte] at h
                          exact decode32Post_of_nonCf (decodeMiscMem_nonCf h)
                        | false =>
                          simp only [h12, Bool.false_eq_true, ↓reduceIte] at h
                          cases h13 : (rvOpcode w == opAmo) with
                          | true =>
                            simp only [h13, ↓reduceIte] at h
                            exact decode32Post_of_nonCf (decodeAmo_nonCf h)
                          | false =>
                            simp only [h13, Bool.false_eq_true, ↓reduceIte] at h
                            cases h14 : (rvOpcode w == opSystem) with
                            | true =>
                              simp only [h14, ↓reduceIte] at h
                              exact decodeSystem_full (hOpEq _ h14) h
                            | false => simp only [h14, Bool.false_eq_true, ↓reduceIte] at h; cases h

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
    | .trap => True :=
  (decode32_full h).2

private theorem boot0FetchDecode_targets_int64 {pc : BitVec 32} {sz : Nat} {op : Operation}
    (h : boot0FetchDecode pc = some (sz, ⟨op⟩)) : OpTargetsInt64 op := by
  unfold boot0FetchDecode fetchDecodeFast at h
  by_cases h1 : BOOT0_START.toNat ≤ pc.toNat ∧ pc.toNat < BOOT0_START.toNat + bao1xBoot0Size ∧
      pc.toNat % 2 = 0
  · simp only [h1] at h
    by_cases h2 : pc.toNat - BOOT0_START.toNat + 2 ≤ bao1xBoot0Size
    · simp only [h2, ↓reduceIte] at h
      cases h3 : ((boot0U16At (pc.toNat - BOOT0_START.toNat)).extractLsb' 0 2 == 3#2) with
      | true =>
        simp only [h3, ↓reduceIte] at h
        by_cases h4 : pc.toNat - BOOT0_START.toNat + 4 ≤ bao1xBoot0Size
        · simp only [h4, ↓reduceIte] at h
          cases hd : decode32 .RV32 (boot0U32At (pc.toNat - BOOT0_START.toNat)) with
          | none => rw [hd] at h; cases h
          | some ins =>
            rw [hd] at h; injection h with hp; injection hp with _ hi
            cases ins; injection hi with ho; subst ho; exact (decode32_full hd).1
        · simp only [h4, ↓reduceIte] at h; cases h
      | false =>
        simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
        cases hd : decode16 .RV32 (boot0U16At (pc.toNat - BOOT0_START.toNat)) with
        | none => rw [hd] at h; cases h
        | some ins =>
          rw [hd] at h; injection h with hp; injection hp with _ hi
          cases ins; injection hi with ho; subst ho
          unfold decode16 at hd
          cases he : expandRvc .RV32 _ with
          | none => rw [he] at hd; cases hd
          | some w =>
            rw [he] at hd; exact (decode32_full hd).1
    · simp only [h2, ↓reduceIte] at h; cases h
  · simp only [h1, ↓reduceIte] at h; cases h

private theorem rvOpcode_encR (f7 : BitVec 7) (rs2 rs1 : BitVec 5) (f3 : BitVec 3) (rd : BitVec 5)
    (op : BitVec 7) :
    rvOpcode (encR f7 rs2 rs1 f3 rd op) = op := by
  unfold rvOpcode encR
  rw [extract_append_lt_cs _ _ (by decide), extract_append_lt_cs _ _ (by decide),
      extract_append_lt_cs _ _ (by decide), extract_append_lt_cs _ _ (by decide),
      extract_append_lt_cs _ _ (by decide)]
  exact bv_extractLsb'_self _

private theorem rvOpcode_encI (imm : BitVec 12) (rs1 : BitVec 5) (f3 : BitVec 3) (rd : BitVec 5)
    (op : BitVec 7) :
    rvOpcode (encI imm rs1 f3 rd op) = op := by
  unfold rvOpcode encI
  rw [extract_append_lt_cs _ _ (by decide), extract_append_lt_cs _ _ (by decide),
      extract_append_lt_cs _ _ (by decide), extract_append_lt_cs _ _ (by decide)]
  exact bv_extractLsb'_self _

private theorem rvOpcode_encS (imm : BitVec 12) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (op : BitVec 7) :
    rvOpcode (encS imm rs2 rs1 f3 op) = op := by
  unfold rvOpcode encS
  rw [extract_append_lt_cs _ _ (by decide), extract_append_lt_cs _ _ (by decide),
      extract_append_lt_cs _ _ (by decide), extract_append_lt_cs _ _ (by decide),
      extract_append_lt_cs _ _ (by decide)]
  exact bv_extractLsb'_self _

private theorem rvOpcode_encU (imm : BitVec 20) (rd : BitVec 5) (op : BitVec 7) :
    rvOpcode (encU imm rd op) = op := by
  unfold rvOpcode encU
  rw [extract_append_lt_cs _ _ (by decide), extract_append_lt_cs _ _ (by decide)]
  exact bv_extractLsb'_self _

theorem rvOpcode_encB (imm : BitVec 13) (rs2 rs1 : BitVec 5) (f3 : BitVec 3) :
    rvOpcode (encB imm rs2 rs1 f3) = opBranch := by
  unfold rvOpcode encB
  rw [extract_append_lt_cs _ _ (by decide), extract_append_lt_cs _ _ (by decide),
      extract_append_lt_cs _ _ (by decide), extract_append_lt_cs _ _ (by decide),
      extract_append_lt_cs _ _ (by decide), extract_append_lt_cs _ _ (by decide),
      extract_append_lt_cs _ _ (by decide)]
  exact bv_extractLsb'_self _

theorem rvOpcode_encJ (imm : BitVec 21) (rd : BitVec 5) :
    rvOpcode (encJ imm rd) = opJal := by
  unfold rvOpcode encJ
  rw [extract_append_lt_cs _ _ (by decide), extract_append_lt_cs _ _ (by decide),
      extract_append_lt_cs _ _ (by decide), extract_append_lt_cs _ _ (by decide),
      extract_append_lt_cs _ _ (by decide)]
  exact bv_extractLsb'_self _

theorem decode32_encI_jalr (rs1 rd : BitVec 5) :
    decode32 .RV32 (encI 0#12 rs1 0#3 rd opJalr) =
      some ⟨.JALR (Reg.ofBitVec5 rd) (Reg.ofBitVec5 rs1) (.int64 0)⟩ := by
  unfold decode32
  rw [rvOpcode_encI]
  have hf3 : rvFunct3 (encI 0#12 rs1 0#3 rd opJalr) = 0#3 := by
    unfold rvFunct3 encI
    rw [extract_append_lt_cs _ _ (by decide), extract_append_lt_cs _ _ (by decide),
        extract_append_ge_cs _ _ (by decide)]
    exact bv_extractLsb'_self _
  have hrd : rvRd (encI 0#12 rs1 0#3 rd opJalr) = rd := by
    unfold rvRd encI
    rw [extract_append_lt_cs _ _ (by decide), extract_append_lt_cs _ _ (by decide),
        extract_append_lt_cs _ _ (by decide), extract_append_ge_cs _ _ (by decide)]
    exact bv_extractLsb'_self _
  have hrs1 : rvRs1 (encI 0#12 rs1 0#3 rd opJalr) = rs1 := by
    unfold rvRs1 encI
    rw [extract_append_lt_cs _ _ (by decide), extract_append_ge_cs _ _ (by decide)]
    exact bv_extractLsb'_self _
  have himm : rvImmI (encI 0#12 rs1 0#3 rd opJalr) = 0 := by
    unfold rvImmI
    have h20 : (encI 0#12 rs1 0#3 rd opJalr).extractLsb' 20 12 = 0#12 := by
      unfold encI; rw [extract_append_ge_cs _ _ (by decide)]; exact bv_extractLsb'_self _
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
  · exact (decodeOpImm_nonCf h).2
  · exact (decodeLoad_nonCf h).2
  · exact (decodeStore_nonCf h).2
  · injection h with hi; injection hi with ho; subst ho; rfl
  · exact (decodeOpReg_nonCf h).2

private theorem decode32_encJ_eq {imm : BitVec 21} {rd : BitVec 5} {op : Operation}
    (h : decode32 .RV32 (encJ imm rd) = some ⟨op⟩) :
    op = .JAL (Reg.ofBitVec5 (rvRd (encJ imm rd))) (.int64 (rvImmJ (encJ imm rd))) := by
  unfold decode32 at h; rw [rvOpcode_encJ] at h
  injection h with hi; injection hi with ho; exact ho.symm

private theorem decode32_encB_classify {imm : BitVec 13} {rs2 rs1 : BitVec 5} {f3 : BitVec 3}
    {op : Operation} (h : decode32 .RV32 (encB imm rs2 rs1 f3) = some ⟨op⟩) :
    classifyOp op = .branch (rvImmB (encB imm rs2 rs1 f3)) := by
  unfold decode32 at h; rw [rvOpcode_encB] at h
  exact decodeBranch_classify h

private theorem f3_6_or_7 {f3 : BitVec 3}
    (h0 : (f3 == 0#3) = false) (h1 : (f3 == 1#3) = false) (h2 : (f3 == 2#3) = false)
    (h3 : (f3 == 3#3) = false) (h4 : (f3 == 4#3) = false) (h5 : (f3 == 5#3) = false) :
    f3.toNat = 6 ∨ f3.toNat = 7 := by
  have hne : ∀ k : Nat, k < 8 → (f3 == BitVec.ofNat 3 k) = false → f3.toNat ≠ k := by
    intro k hk hnk heq
    have hEq : f3 = BitVec.ofNat 3 k :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]; exact heq)
    rw [hEq, beq_self_eq_true] at hnk; cases hnk
  have hlt := f3.isLt
  cases hv : f3.toNat with
  | zero => exact absurd hv (hne 0 (by decide) h0)
  | succ n => cases n with
    | zero => exact absurd hv (hne 1 (by decide) h1)
    | succ n => cases n with
      | zero => exact absurd hv (hne 2 (by decide) h2)
      | succ n => cases n with
        | zero => exact absurd hv (hne 3 (by decide) h3)
        | succ n => cases n with
          | zero => exact absurd hv (hne 4 (by decide) h4)
          | succ n => cases n with
            | zero => exact absurd hv (hne 5 (by decide) h5)
            | succ n => cases n with
              | zero => exact Or.inl rfl
              | succ n => cases n with
                | zero => exact Or.inr rfl
                | succ n =>
                  rw [hv] at hlt
                  exact absurd hlt (Nat.not_lt.mpr (Nat.add_le_add_right (Nat.zero_le n) 8))

private theorem expandRvc_classify_word
    (op : BitVec 2) (f3 : BitVec 3) (b12 : BitVec 1) (rd rs2 rs1p rs2p : BitVec 5)
    (ciImm lwImm addi4Imm addi16Imm lwspImm swspImm : BitVec 12)
    (jImm21 : BitVec 21) (bImm13 : BitVec 13) (sub c6_5 : BitVec 2)
    {ins : Operation}
    (hd : decode32 .RV32
      (if op == 0#2 then
        if f3 == 0#3 then encI addi4Imm 2#5 0#3 rs2p opImm
        else if f3 == 2#3 then encI lwImm rs1p 2#3 rs2p opLoad
        else encS lwImm rs2p rs1p 2#3 opStore
      else if op == 1#2 then
        if f3 == 0#3 then encI ciImm rd 0#3 rd opImm
        else if f3 == 1#3 then encJ jImm21 1#5
        else if f3 == 2#3 then encI ciImm 0#5 0#3 rd opImm
        else if f3 == 3#3 then
          if rd == 2#5 then encI addi16Imm 2#5 0#3 2#5 opImm
          else encU (BitVec.signExtend 20 (b12 ++ rs2)) rd opLui
        else if f3 == 4#3 then
          if sub == 0#2 then encI (0#7 ++ rs2) rs1p 5#3 rs1p opImm
          else if sub == 1#2 then encI (0b0100000#7 ++ rs2) rs1p 5#3 rs1p opImm
          else if sub == 2#2 then encI ciImm rs1p 7#3 rs1p opImm
          else
            let caF7 : BitVec 7 := if c6_5 == 0#2 then 0b0100000#7 else 0#7
            let caF3 : BitVec 3 :=
              if c6_5 == 0#2 then 0#3 else if c6_5 == 1#2 then 4#3
              else if c6_5 == 2#2 then 6#3 else 7#3
            encR caF7 rs2p rs1p caF3 rs1p opReg
        else if f3 == 5#3 then encJ jImm21 0#5
        else encB bImm13 0#5 rs1p (BitVec.zeroExtend 3 (f3.extractLsb' 0 1))
      else if op == 2#2 then
        if f3 == 0#3 then encI (0#7 ++ rs2) rd 1#3 rd opImm
        else if f3 == 2#3 then encI lwspImm 2#5 2#3 rd opLoad
        else if f3 == 4#3 then
          if rs2 == 0#5 then
            if b12 != 0#1 then
              if rd != 0#5 then encI 0#12 rd 0#3 1#5 opJalr
              else 0x00100073#32
            else encI 0#12 rd 0#3 0#5 opJalr
          else encR 0#7 rs2 (if b12 != 0#1 then rd else 0#5) 0#3 rd opReg
        else encS swspImm rs2 2#5 2#3 opStore
      else 0#32) = some ⟨ins⟩) :
    classifyOp ins = .fallthroughNoMtvec ∨
    (op = 1#2 ∧ f3 = 1#3 ∧ decode32 .RV32 (encJ jImm21 1#5) = some ⟨ins⟩) ∨
    (op = 1#2 ∧ f3 = 5#3 ∧ decode32 .RV32 (encJ jImm21 0#5) = some ⟨ins⟩) ∨
    (op = 1#2 ∧ (f3.toNat = 6 ∨ f3.toNat = 7) ∧
      decode32 .RV32 (encB bImm13 0#5 rs1p (BitVec.zeroExtend 3 (f3.extractLsb' 0 1))) =
        some ⟨ins⟩) ∨
    (op = 2#2 ∧ f3 = 4#3 ∧ rs2 = 0#5 ∧
      ((b12 != 0#1) = true ∧ (rd != 0#5) = true ∧
          ins = .JALR .ra (Reg.ofBitVec5 rd) (.int64 0) ∨
       (b12 != 0#1) = true ∧ (rd != 0#5) = false ∧ ins = .EBREAK ∨
       (b12 != 0#1) = false ∧ ins = .JALR .x0 (Reg.ofBitVec5 rd) (.int64 0))) ∨
    ((op == 0#2) = false ∧ (op == 1#2) = false ∧ (op == 2#2) = false) := by
  cases hq0 : (op == 0#2) with
  | true =>
    simp only [hq0, ↓reduceIte] at hd
    cases hf0 : (f3 == 0#3) with
    | true =>
      simp only [hf0, ↓reduceIte] at hd
      exact Or.inl (decode32_nonCf_of_op hd (Or.inl (rvOpcode_encI ..)))
    | false =>
      simp only [hf0, Bool.false_eq_true, ↓reduceIte] at hd
      cases hf2 : (f3 == 2#3) with
      | true =>
        simp only [hf2, ↓reduceIte] at hd
        exact Or.inl (decode32_nonCf_of_op hd (Or.inr (Or.inl (rvOpcode_encI ..))))
      | false =>
        simp only [hf2, Bool.false_eq_true, ↓reduceIte] at hd
        exact Or.inl (decode32_nonCf_of_op hd (Or.inr (Or.inr (Or.inl (rvOpcode_encS ..)))))
  | false =>
    simp only [hq0, Bool.false_eq_true, ↓reduceIte] at hd
    cases hq1 : (op == 1#2) with
    | true =>
      simp only [hq1, ↓reduceIte] at hd
      have hq1e := beq_iff_eq.mp hq1
      cases hf0 : (f3 == 0#3) with
      | true =>
        simp only [hf0, ↓reduceIte] at hd
        exact Or.inl (decode32_nonCf_of_op hd (Or.inl (rvOpcode_encI ..)))
      | false =>
        simp only [hf0, Bool.false_eq_true, ↓reduceIte] at hd
        cases hf1 : (f3 == 1#3) with
        | true =>
          simp only [hf1, ↓reduceIte] at hd
          exact Or.inr (Or.inl ⟨hq1e, beq_iff_eq.mp hf1, hd⟩)
        | false =>
          simp only [hf1, Bool.false_eq_true, ↓reduceIte] at hd
          cases hf2 : (f3 == 2#3) with
          | true =>
            simp only [hf2, ↓reduceIte] at hd
            exact Or.inl (decode32_nonCf_of_op hd (Or.inl (rvOpcode_encI ..)))
          | false =>
            simp only [hf2, Bool.false_eq_true, ↓reduceIte] at hd
            cases hf3 : (f3 == 3#3) with
            | true =>
              simp only [hf3, ↓reduceIte] at hd
              cases hrd2 : (rd == 2#5) with
              | true =>
                simp only [hrd2, ↓reduceIte] at hd
                exact Or.inl (decode32_nonCf_of_op hd (Or.inl (rvOpcode_encI ..)))
              | false =>
                simp only [hrd2, Bool.false_eq_true, ↓reduceIte] at hd
                exact Or.inl (decode32_nonCf_of_op hd
                  (Or.inr (Or.inr (Or.inr (Or.inl (rvOpcode_encU ..))))))
            | false =>
              simp only [hf3, Bool.false_eq_true, ↓reduceIte] at hd
              cases hf4 : (f3 == 4#3) with
              | true =>
                simp only [hf4, ↓reduceIte] at hd
                cases hs0 : (sub == 0#2) with
                | true =>
                  simp only [hs0, ↓reduceIte] at hd
                  exact Or.inl (decode32_nonCf_of_op hd (Or.inl (rvOpcode_encI ..)))
                | false =>
                  simp only [hs0, Bool.false_eq_true, ↓reduceIte] at hd
                  cases hs1 : (sub == 1#2) with
                  | true =>
                    simp only [hs1, ↓reduceIte] at hd
                    exact Or.inl (decode32_nonCf_of_op hd (Or.inl (rvOpcode_encI ..)))
                  | false =>
                    simp only [hs1, Bool.false_eq_true, ↓reduceIte] at hd
                    cases hs2 : (sub == 2#2) with
                    | true =>
                      simp only [hs2, ↓reduceIte] at hd
                      exact Or.inl (decode32_nonCf_of_op hd (Or.inl (rvOpcode_encI ..)))
                    | false =>
                      simp only [hs2, Bool.false_eq_true, ↓reduceIte] at hd
                      exact Or.inl (decode32_nonCf_of_op hd
                        (Or.inr (Or.inr (Or.inr (Or.inr (rvOpcode_encR ..))))))
              | false =>
                simp only [hf4, Bool.false_eq_true, ↓reduceIte] at hd
                cases hf5 : (f3 == 5#3) with
                | true =>
                  simp only [hf5, ↓reduceIte] at hd
                  exact Or.inr (Or.inr (Or.inl ⟨hq1e, beq_iff_eq.mp hf5, hd⟩))
                | false =>
                  simp only [hf5, Bool.false_eq_true, ↓reduceIte] at hd
                  exact Or.inr (Or.inr (Or.inr (Or.inl
                    ⟨hq1e, f3_6_or_7 hf0 hf1 hf2 hf3 hf4 hf5, hd⟩)))
    | false =>
      simp only [hq1, Bool.false_eq_true, ↓reduceIte] at hd
      cases hq2 : (op == 2#2) with
      | false => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))
      | true =>
        simp only [hq2, ↓reduceIte] at hd
        have hq2e := beq_iff_eq.mp hq2
        cases hf0 : (f3 == 0#3) with
        | true =>
          simp only [hf0, ↓reduceIte] at hd
          exact Or.inl (decode32_nonCf_of_op hd (Or.inl (rvOpcode_encI ..)))
        | false =>
          simp only [hf0, Bool.false_eq_true, ↓reduceIte] at hd
          cases hf2 : (f3 == 2#3) with
          | true =>
            simp only [hf2, ↓reduceIte] at hd
            exact Or.inl (decode32_nonCf_of_op hd (Or.inr (Or.inl (rvOpcode_encI ..))))
          | false =>
            simp only [hf2, Bool.false_eq_true, ↓reduceIte] at hd
            cases hf4 : (f3 == 4#3) with
            | false =>
              simp only [hf4, Bool.false_eq_true, ↓reduceIte] at hd
              exact Or.inl (decode32_nonCf_of_op hd (Or.inr (Or.inr (Or.inl (rvOpcode_encS ..)))))
            | true =>
              simp only [hf4, ↓reduceIte] at hd
              cases hrs2 : (rs2 == 0#5) with
              | false =>
                simp only [hrs2, Bool.false_eq_true, ↓reduceIte] at hd
                exact Or.inl (decode32_nonCf_of_op hd
                  (Or.inr (Or.inr (Or.inr (Or.inr (rvOpcode_encR ..))))))
              | true =>
                simp only [hrs2, ↓reduceIte] at hd
                cases hb12 : (b12 != 0#1) with
                | true =>
                  simp only [hb12, ↓reduceIte] at hd
                  cases hrd : (rd != 0#5) with
                  | true =>
                    simp only [hrd, ↓reduceIte, decode32_encI_jalr] at hd
                    injection hd with hi; injection hi with ho
                    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                      ⟨hq2e, beq_iff_eq.mp hf4, beq_iff_eq.mp hrs2,
                        Or.inl ⟨rfl, rfl, ho.symm⟩⟩))))
                  | false =>
                    simp only [hrd, Bool.false_eq_true, ↓reduceIte] at hd
                    have hEb : decode32 .RV32 0x00100073#32 = some ⟨.EBREAK⟩ := by decide
                    rw [hEb] at hd; injection hd with hi; injection hi with ho
                    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                      ⟨hq2e, beq_iff_eq.mp hf4, beq_iff_eq.mp hrs2,
                        Or.inr (Or.inl ⟨rfl, rfl, ho.symm⟩)⟩))))
                | false =>
                  simp only [hb12, Bool.false_eq_true, ↓reduceIte, decode32_encI_jalr] at hd
                  injection hd with hi; injection hi with ho
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                    ⟨hq2e, beq_iff_eq.mp hf4, beq_iff_eq.mp hrs2,
                      Or.inr (Or.inr ⟨rfl, ho.symm⟩)⟩))))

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
  | false => rw [hLeg] at hd; cases hd
  | true =>
    rw [hLeg] at hd
    dsimp only [Bool.not_true, Option.bind_some] at hd
    have hqNat : (h.extractLsb' 0 2).toNat = h.toNat % 4 := by
      rw [bv_extractLsb'_toNat]; simp only [Nat.pow_zero, Nat.div_one]
    have hf3Nat : (h.extractLsb' 13 3).toNat = h.toNat / 8192 := by
      rw [bv_extractLsb'_toNat]
      exact Nat.mod_eq_of_lt (nat_div_lt_of_lt_mul (b := 8) h.isLt)
    have hrs2Nat : (h.extractLsb' 2 5).toNat = (h.toNat / 4) % 32 := by rw [bv_extractLsb'_toNat]
    have hrdNat : (h.extractLsb' 7 5).toNat = (h.toNat / 128) % 32 := by rw [bv_extractLsb'_toNat]
    have hb12Nat : (h.extractLsb' 12 1).toNat = (h.toNat / 4096) % 2 := by rw [bv_extractLsb'_toNat]
    rcases expandRvc_classify_word (h.extractLsb' 0 2) (h.extractLsb' 13 3) (h.extractLsb' 12 1)
      (h.extractLsb' 7 5) (h.extractLsb' 2 5) (1#2 ++ h.extractLsb' 7 3)
      (1#2 ++ h.extractLsb' 2 3) _ _ _ _ _ _ _ _ (h.extractLsb' 10 2) (h.extractLsb' 5 2) hd with
      hNon | ⟨hq1, hf1, hJ1⟩ | ⟨hq1, hf5, hJ5⟩ | ⟨hq1, hf67, hBr⟩ |
      ⟨hq2, hf4, hrs2, hJalr⟩ | ⟨hq0f, hq1f, hq2f⟩
    · rw [hNon]; trivial
    · have ho := decode32_encJ_eq hJ1; subst ho
      exact ⟨by rw [← hqNat, hq1]; rfl, Or.inl (by rw [← hf3Nat, hf1]; rfl), cImmJ32Nat_eq h 1#5⟩
    · have ho := decode32_encJ_eq hJ5; subst ho
      exact ⟨by rw [← hqNat, hq1]; rfl, Or.inr (by rw [← hf3Nat, hf5]; rfl), cImmJ32Nat_eq h 0#5⟩
    · rw [decode32_encB_classify hBr]
      exact ⟨by rw [← hqNat, hq1]; rfl, by rwa [hf3Nat] at hf67,
        cImmB32Nat_eq h 0#5 (1#2 ++ h.extractLsb' 7 3)
          (BitVec.zeroExtend 3 ((h.extractLsb' 13 3).extractLsb' 0 1))⟩
    · have hq2N : h.toNat % 4 = 2 := by rw [← hqNat, hq2]; rfl
      have hf4N : h.toNat / 8192 = 4 := by rw [← hf3Nat, hf4]; rfl
      have hrs2N : (h.toNat / 4) % 32 = 0 := by rw [← hrs2Nat, hrs2]; rfl
      have hrdBv : h.extractLsb' 7 5 = BitVec.ofNat 5 ((h.toNat / 128) % 32) := by
        apply BitVec.eq_of_toNat_eq
        rw [hrdNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
      rcases hJalr with ⟨hb12nz, hrdnz, ho⟩ | ⟨_, _, ho⟩ | ⟨hb12z, ho⟩
      · subst ho
        have hb12N : (h.toNat / 4096) % 2 = 1 := by
          rcases nat_lt2_cases (Nat.mod_lt (h.toNat / 4096) (by decide)) with hz | h1
          · have h0 : h.extractLsb' 12 1 = 0#1 :=
              BitVec.eq_of_toNat_eq (by rw [hb12Nat, hz]; rfl)
            rw [h0] at hb12nz; cases hb12nz
          · exact h1
        have hrdNe0 : (h.toNat / 128) % 32 ≠ 0 := by
          intro hz
          have h0 : h.extractLsb' 7 5 = 0#5 := BitVec.eq_of_toNat_eq (by rw [hrdNat, hz]; rfl)
          rw [h0] at hrdnz; cases hrdnz
        exact ⟨hq2N, hf4N, hrs2N, rfl, by rw [hrdBv], hrdNe0, by rw [hb12N]; rfl⟩
      · subst ho; trivial
      · subst ho
        have hb12Eq : h.extractLsb' 12 1 = 0#1 := by
          cases hb : (h.extractLsb' 12 1 == 0#1) with
          | true => exact beq_iff_eq.mp hb
          | false => rw [bne, hb] at hb12z; cases hb12z
        have hb12N : (h.toNat / 4096) % 2 = 0 := by rw [← hb12Nat, hb12Eq]; rfl
        have hrdNe0 : (h.toNat / 128) % 32 ≠ 0 := by
          intro hz
          have hrd0 : h.extractLsb' 7 5 = 0#5 := BitVec.eq_of_toNat_eq (by rw [hrdNat, hz]; rfl)
          have hb12f : h.getLsbD 12 = false := by
            have := congrArg (fun v : BitVec 1 => v.getLsbD 0) hb12Eq
            simpa only [BitVec.getLsbD_extractLsb', show (0 : Nat) < 1 from by decide,
              decide_true, Bool.true_and, Nat.add_zero, BitVec.getLsbD_zero] using this
          unfold rvcLegal at hLeg
          simp only [hq2, hf4, hrs2, hrd0, hb12f] at hLeg
          cases hLeg
        exact ⟨hq2N, hf4N, hrs2N, rfl, by rw [hrdBv], hrdNe0, by rw [hb12N]; rfl⟩
    · unfold rvcLegal at hLeg
      simp only [hq0f, hq1f, hq2f, Bool.false_eq_true, ↓reduceIte] at hLeg

/-! ### Generic `evalEffectsMmio` PC & `mtvec` Step Characterization -/

private theorem ite_mtvec {c : Bool} {a b : CsrFile 32} {v : BitVec 32}
    (ha : a.mtvec = v) (hb : b.mtvec = v) : (if c = true then a else b).mtvec = v := by
  cases c with | true => exact ha | false => exact hb

private theorem csrWrite_mtvec_ne (c : CsrFile 32) {csr : BitVec 12} (v : BitVec 32)
    (hne : csr ≠ 0x305#12) : (c.write csr v).mtvec = c.mtvec := by
  unfold CsrFile.write
  refine ite_mtvec rfl (ite_mtvec rfl ?_)
  cases h305 : (csr == 0x305#12) with
  | true => exact absurd (beq_iff_eq.mp h305) hne
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ite_mtvec rfl (ite_mtvec rfl (ite_mtvec rfl (ite_mtvec rfl (ite_mtvec rfl rfl))))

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

private theorem evalEffectsMmio_done_eq {env : MmioEnv 32} {st s' : MachineState 32}
    {tick uCause : Nat} {log : List (MmioEvent 32)} :
    evalEffectsMmio .M env st tick log (.done s') uCause = some (s', log) := rfl

private theorem evalEffectsMmio_exec_eq {env : MmioEnv 32} {st : MachineState 32}
    {tick uCause : Nat} {log : List (MmioEvent 32)} {r : Std.Rco Int64} {k : Unit → Effects 32} :
    evalEffectsMmio .M env st tick log (.require_exec_access r k) uCause =
      evalEffectsMmio .M env st tick log (k ()) uCause := rfl

private theorem evalEffectsMmio_gp_elim {env : MmioEnv 32} {st : MachineState 32}
    {tick uCause : Nat} {log log' : List (MmioEvent 32)} {addr : BitVec 32} {al : Nat}
    {mach' : MachineState 32}
    (h : evalEffectsMmio .M env st tick log (.gp_unaligned addr al) uCause = some (mach', log')) :
    mach'.pc = pc64 (st.data.csrs.mtvec &&& ~~~3#32) ∧
    mach'.data.csrs.mtvec = st.data.csrs.mtvec := by
  change some (mModeTrap st uCause addr, log) = some (mach', log') at h
  injection h with hp; injection hp with hm _; subst hm; exact ⟨rfl, rfl⟩

private theorem evalEffectsMmio_unimp_elim {env : MmioEnv 32} {st : MachineState 32}
    {tick uCause : Nat} {log log' : List (MmioEvent 32)} {msg : String} {mach' : MachineState 32}
    (h : evalEffectsMmio .M env st tick log (.unimplemented msg) uCause = some (mach', log')) :
    mach'.pc = pc64 (st.data.csrs.mtvec &&& ~~~3#32) ∧
    mach'.data.csrs.mtvec = st.data.csrs.mtvec := by
  change (if !isMModeTrapMsg msg then none else
    let pcWord := st.pc.toBitVec.setWidth 32
    let (cause, tval) :=
      if msg == "ecall" then (11, 0#32)
      else if msg == "ebreak" then (3, pcWord)
      else (2, 0#32)
    some (mModeTrap st cause tval, log)) = some (mach', log') at h
  cases hm : isMModeTrapMsg msg with
  | false => rw [hm] at h; cases h
  | true =>
    rw [hm] at h
    injection h with hp; injection hp with hme _; subst hme; exact ⟨rfl, rfl⟩

private theorem stepCasePost_of_unimp {env : MmioEnv 32} {dIn : MachineData 32}
    {pc : BitVec 32} {tick sz uCause : Nat} {log log' : List (MmioEvent 32)}
    {op : Operation} {mach' : MachineState 32} {msg : String}
    (h : evalEffectsMmio .M env ⟨dIn, pc64 pc⟩ tick log (.unimplemented msg) uCause =
      some (mach', log')) :
    StepCasePost pc sz op dIn mach' := by
  rcases evalEffectsMmio_unimp_elim h with ⟨h1, h2⟩
  exact stepCasePost_of_trap h1 h2

private theorem stepCasePost_of_done {env : MmioEnv 32} {dIn d' : MachineData 32}
    {pc : BitVec 32} {tick sz uCause : Nat} {log log' : List (MmioEvent 32)}
    {op : Operation} {mach' : MachineState 32}
    (h : evalEffectsMmio .M env ⟨dIn, pc64 pc⟩ tick log (.done ⟨d',
      pc64 (pc + BitVec.ofNat 32 sz)⟩) uCause = some (mach', log'))
    (hcl : classifyOp op = .fallthroughNoMtvec)
    (hmt : d'.csrs.mtvec = dIn.csrs.mtvec) :
    StepCasePost pc sz op dIn mach' := by
  rw [evalEffectsMmio_done_eq] at h
  injection h with hp; injection hp with hm _; subst hm
  refine ⟨by rw [pc32_pc64], Or.inr ?_⟩
  unfold OpStepPost; rw [hcl]; exact ⟨by rw [pc32_pc64], hmt⟩

private theorem stepCasePost_of_branch {env : MmioEnv 32} {dIn : MachineData 32}
    {pc : BitVec 32} {tick sz uCause : Nat} {log log' : List (MmioEvent 32)}
    {op : Operation} {mach' : MachineState 32} {c : Bool} {i : Int64}
    (hcl : classifyOp op = .branch i)
    (h : evalEffectsMmio .M env ⟨dIn, pc64 pc⟩ tick log
      (if c = true then
        let tgtWord : BitVec 32 := (pc64 pc + i).toBitVec.setWidth 32
        if tgtWord.toNat % 2 = 0 then .done ⟨dIn, Int64.ofBitVec (tgtWord.zeroExtend 64)⟩
        else .gp_unaligned tgtWord 2
      else .done ⟨dIn, pc64 (pc + BitVec.ofNat 32 sz)⟩) uCause = some (mach', log')) :
    StepCasePost pc sz op dIn mach' := by
  cases c with
  | true =>
    simp only [↓reduceIte] at h
    rcases evalEffectsMmio_jmp_elim h with ⟨ht1, ht2⟩ | ⟨hj1, hj2⟩
    · exact stepCasePost_of_trap ht1 ht2
    · refine ⟨by rw [hj1, pc32_pc64], Or.inr ?_⟩
      unfold OpStepPost; rw [hcl]
      exact ⟨Or.inr (by rw [hj1, pc32_pc64, pc64_add_int64_setWidth32]), by rw [hj2]⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, evalEffectsMmio_done_eq] at h
    injection h with hp; injection hp with hm _; subst hm
    refine ⟨by rw [pc32_pc64], Or.inr ?_⟩
    unfold OpStepPost; rw [hcl]; exact ⟨Or.inl (by rw [pc32_pc64]), rfl⟩

private theorem stepCasePost_of_csr {env : MmioEnv 32} {dIn : MachineData 32}
    {pc : BitVec 32} {tick sz uCause : Nat} {log log' : List (MmioEvent 32)}
    {op : Operation} {mach' : MachineState 32} {csr : BitVec 12} {acc : Bool}
    {d' : MachineData 32} {msg : String}
    (hcl : classifyOp op = if csr == 0x305#12 then .csrMtvec op else .fallthroughNoMtvec)
    (h : evalEffectsMmio .M env ⟨dIn, pc64 pc⟩ tick log
      (match acc with
       | false => .unimplemented msg
       | true => .done ⟨d', pc64 (pc + BitVec.ofNat 32 sz)⟩) uCause = some (mach', log'))
    (hNe : csr ≠ 0x305#12 → d'.csrs.mtvec = dIn.csrs.mtvec)
    (hEq : csr = 0x305#12 → op = .CSRRW .x0 .t0 0x305#12 → d'.csrs.mtvec = dIn.regs.get .t0) :
    StepCasePost pc sz op dIn mach' := by
  cases acc with
  | false => exact stepCasePost_of_unimp h
  | true =>
    rw [evalEffectsMmio_done_eq] at h
    injection h with hp; injection hp with hm _; subst hm
    refine ⟨by rw [pc32_pc64], Or.inr ?_⟩
    unfold OpStepPost; rw [hcl]
    cases hc : (csr == 0x305#12) with
    | true => exact ⟨by rw [pc32_pc64], hEq (beq_iff_eq.mp hc)⟩
    | false =>
      exact ⟨by rw [pc32_pc64], hNe fun heq => by rw [heq, beq_self_eq_true] at hc; cases hc⟩

private theorem regFile_get_set_self (regs : RegFile 32) (rd : Reg) (v : BitVec 32) :
    (regs.set rd v).get rd = if rd = .x0 then 0#32 else v := by
  cases rd <;> rfl

private theorem stepCasePost_of_load {env : MmioEnv 32} {dIn : MachineData 32}
    {pc : BitVec 32} {tick sz uCause : Nat} {log log' : List (MmioEvent 32)}
    {op : Operation} {mach' : MachineState 32} {addr : BitVec 32} {mw : MemWidth}
    {rd : Reg} {f : mw.type → BitVec 32}
    (hcl : classifyOp op = .fallthroughNoMtvec)
    (h : evalEffectsMmio .M env ⟨dIn, pc64 pc⟩ tick log
      (dIn.load addr mw fun v d' =>
        d'.setReg rd (f v) fun d'' => .done ⟨d'', pc64 (pc + BitVec.ofNat 32 sz)⟩) uCause =
      some (mach', log')) :
    StepCasePost pc sz op dIn mach' := by
  rcases evalEffectsMmio_load_elim h with ⟨ht1, ht2⟩ | ⟨_, d', _, hmt, hev⟩
  · exact stepCasePost_of_trap ht1 ht2
  · dsimp only [MachineData.setReg] at hev; exact stepCasePost_of_done hev hcl hmt

private theorem stepCasePost_of_store {env : MmioEnv 32} {dIn : MachineData 32}
    {pc : BitVec 32} {tick sz uCause : Nat} {log log' : List (MmioEvent 32)}
    {op : Operation} {mach' : MachineState 32} {addr : BitVec 32} {mw : MemWidth}
    {v : mw.type}
    (hcl : classifyOp op = .fallthroughNoMtvec)
    (h : evalEffectsMmio .M env ⟨dIn, pc64 pc⟩ tick log
      (dIn.store addr v fun d' => .done ⟨d', pc64 (pc + BitVec.ofNat 32 sz)⟩) uCause =
      some (mach', log')) :
    StepCasePost pc sz op dIn mach' := by
  rcases evalEffectsMmio_store_elim h with ⟨ht1, ht2⟩ | ⟨d', _, hmt, hev⟩
  · exact stepCasePost_of_trap ht1 ht2
  · exact stepCasePost_of_done hev hcl hmt

private theorem execDecoded_step_cases {env : MmioEnv 32} {dIn : MachineData 32}
    {pc : BitVec 32} {tick sz uCause : Nat} {log log' : List (MmioEvent 32)}
    {op : Operation} {mach' : MachineState 32}
    (hTgt64 : OpTargetsInt64 op)
    (hRes : evalEffectsMmio .M env ⟨dIn, pc64 pc⟩ tick log
      (execDecoded bao1xCfg ⟨dIn, pc64 pc⟩ sz ⟨op⟩ .done) uCause = some (mach', log')) :
    StepCasePost pc sz op dIn mach' := by
  unfold execDecoded Instr.interp at hRes
  dsimp only [bao1xCfg, Config.rv32imacM, Config.priv, Config.bits, Config.ialign,
    Config.hasC, Config.hasM, Config.hasA, Config.hasZicsr, Config.hasCflush, Xlen.bits] at hRes
  have hNxtPc : Int64.ofBitVec (((pc64 pc).toBitVec.setWidth 32 +
      BitVec.ofNat 32 sz).zeroExtend 64) = pc64 (pc + BitVec.ofNat 32 sz) := by
    rw [pc32_pc64]; rfl
  rw [hNxtPc, evalEffectsMmio_exec_eq] at hRes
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
      dsimp only [Operation.interp, MachineData.setReg, ConstExpr.interp!,
        Config.rv32imacM, Config.bits, Xlen.bits] at hRes
      rw [evalEffectsMmio_done_eq] at hRes
      injection hRes with hp; injection hp with hm _; subst hm
      refine ⟨by dsimp only; rw [pc32_pc64], Or.inr ?_⟩
      unfold OpStepPost; dsimp only [classifyOp]
      refine ⟨by rw [pc32_pc64], rfl, ?_⟩
      rw [pc32_pc64]
      have hSE : (((i.toBitVec.setWidth 32) <<< 12).signExtend 32) =
          (i.toBitVec.setWidth 32) <<< 12 := BitVec.signExtend_eq _
      rw [hSE, regFile_get_set_self]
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
        exact ⟨by rw [hj1, pc32_pc64, pc64_add_int64_setWidth32], by rw [hj2]⟩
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
      exact stepCasePost_of_branch rfl hRes
    | _ => exact False.elim hTgt64
  | LB _ _ | LH _ _ | LW _ _ | LBU _ _ | LHU _ _ =>
    dsimp only [Operation.interp] at hRes
    exact stepCasePost_of_load rfl hRes
  | LR_W _ _ =>
    dsimp only [Operation.interp] at hRes
    rcases evalEffectsMmio_load_elim hRes with ⟨ht1, ht2⟩ | ⟨_, d', _, hmt, hev⟩
    · exact stepCasePost_of_trap ht1 ht2
    · dsimp only [MachineData.setReg] at hev; exact stepCasePost_of_done hev rfl hmt
  | SB _ _ | SH _ _ | SW _ _ =>
    dsimp only [Operation.interp] at hRes
    exact stepCasePost_of_store rfl hRes
  | SC_W _ rs1 _ =>
    dsimp only [Operation.interp, MachineData.setReg] at hRes
    cases hAl : (!isAligned .W32 (dIn.regs.get rs1)) with
    | true =>
      simp only [hAl, ↓reduceIte] at hRes
      rcases evalEffectsMmio_gp_elim hRes with ⟨h1, h2⟩
      exact stepCasePost_of_trap h1 h2
    | false =>
      simp only [hAl, Bool.false_eq_true, ↓reduceIte] at hRes
      cases hRv : dIn.csrs.lrRes with
      | true =>
        simp only [hRv, ↓reduceIte] at hRes
        rcases evalEffectsMmio_store_elim hRes with ⟨ht1, ht2⟩ | ⟨d', _, hmt, hev⟩
        · exact stepCasePost_of_trap ht1 ht2
        · exact stepCasePost_of_done hev rfl hmt
      | false =>
        simp only [hRv, Bool.false_eq_true, ↓reduceIte] at hRes
        exact stepCasePost_of_done hRes rfl rfl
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
    exact stepCasePost_of_csr rfl hRes (fun hne => csrWrite_mtvec_ne _ _ hne)
      (fun _ hEq => by injection hEq with _ hrs hcsr; subst hrs; subst hcsr; rfl)
  | CSRRS _ rs1 csr | CSRRC _ rs1 csr =>
    dsimp only [Operation.interp, MachineData.setReg, Config.rv32imacM, Config.priv] at hRes
    exact stepCasePost_of_csr rfl hRes
      (fun hne => by
        cases (rs1 == .x0) with
        | true => rfl
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact csrWrite_mtvec_ne _ _ hne)
      (fun _ hEq => by cases hEq)
  | CSRRWI _ _ csr =>
    dsimp only [Operation.interp, MachineData.setReg, Config.rv32imacM, Config.priv] at hRes
    exact stepCasePost_of_csr rfl hRes (fun hne => csrWrite_mtvec_ne _ _ hne)
      (fun _ hEq => by cases hEq)
  | CSRRSI _ uimm csr | CSRRCI _ uimm csr =>
    dsimp only [Operation.interp, MachineData.setReg, Config.rv32imacM, Config.priv] at hRes
    exact stepCasePost_of_csr rfl hRes
      (fun hne => by
        cases (uimm % 32 == 0) with
        | true => rfl
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact csrWrite_mtvec_ne _ _ hne)
      (fun _ hEq => by cases hEq)
  | MRET =>
    dsimp only [Operation.interp, Config.rv32imacM, Config.bits] at hRes
    cases hMpp : ((dIn.csrs.mstatus.ushiftRight 11 &&& 3#32) != 3#32) with
    | true => simp only [hMpp, ↓reduceIte] at hRes; cases hRes
    | false =>
      simp only [hMpp, Bool.false_eq_true, ↓reduceIte] at hRes
      rcases evalEffectsMmio_jmp_elim hRes with ⟨ht1, ht2⟩ | ⟨hj1, hj2⟩
      · exact stepCasePost_of_trap ht1 ht2
      · refine ⟨by rw [hj1, pc32_pc64], Or.inr ?_⟩
        unfold OpStepPost; dsimp only [classifyOp]
        exact ⟨by rw [hj1, pc32_pc64]; exact pc32_pc64 _, by rw [hj2]⟩
  | _ =>
    dsimp only [Operation.interp, Config.hasZbb, Config.hasZba, Config.hasZbs,
      Config.hasZbkb, Config.hasZbkc, Config.hasZicond] at hRes
    exact stepCasePost_of_unimp hRes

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
  generalize pc.toUInt64.toNat - base.toNat = off at hKr ⊢
  by_cases hAl : pc.toUInt64.toNat % cfg.ialign = 0
  · simp only [hAl, ↓reduceIte] at hKr ⊢
    by_cases h2 : off + 2 ≤ img.size
    · simp only [h2, ↓reduceIte] at hKr ⊢
      cases h32 : ((readU16LE img off).extractLsb' 0 2 == 3#2) with
      | true =>
        simp only [h32, ↓reduceIte] at hKr ⊢
        by_cases h4 : off + 4 ≤ img.size
        · simp only [h4, ↓reduceIte] at hKr ⊢
          cases hExt : cfg.hasExt32 with
          | false =>
            simp only [hExt] at hKr ⊢
            cases hd32 : decode32 cfg.xlen (readU32LE img off) with
            | some ins => rw [hd32] at hKr; cases hKr
            | none => exact Or.inl ⟨_, rfl⟩
          | true =>
            simp only [hExt] at hKr ⊢
            cases hd32 : decode32With cfg (readU32LE img off) with
            | some ins => rw [hd32] at hKr; cases hKr
            | none => exact Or.inl ⟨_, rfl⟩
        · simp only [h4, ↓reduceIte]; exact Or.inl ⟨_, rfl⟩
      | false =>
        simp only [h32, Bool.false_eq_true, ↓reduceIte] at hKr ⊢
        cases hC : cfg.hasC with
        | true =>
          simp only [hC, ↓reduceIte] at hKr ⊢
          cases hd16 : decode16 cfg.xlen (readU16LE img off) with
          | some ins => rw [hd16] at hKr; cases hKr
          | none => exact Or.inl ⟨_, rfl⟩
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact Or.inl ⟨_, rfl⟩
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
      · rw [hUn] at hRes
        rcases evalEffectsMmio_unimp_elim hRes with ⟨h1, h2⟩
        exact ⟨by unfold pc32; rw [h1, pc32_pc64],
          Or.inl ⟨by unfold pc32; rw [h1, pc32_pc64], h2⟩⟩
      · rw [hGp] at hRes
        rcases evalEffectsMmio_gp_elim hRes with ⟨h1, h2⟩
        exact ⟨by unfold pc32; rw [h1, pc32_pc64],
          Or.inl ⟨by unfold pc32; rw [h1, pc32_pc64], h2⟩⟩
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

private theorem boot0FetchDecode_eq_fast (pc : BitVec 32)
    (_hLo : BOOT0_START.toNat ≤ pc.toNat)
    (hLt : pc.toNat - BOOT0_START.toNat < 0x14004)
    (hEven : pc.toNat % 2 = 0) :
    boot0FetchDecode pc = boot0FetchDecodeFast pc := by
  have hOffEven : (pc.toNat - BOOT0_START.toNat) % 2 = 0 :=
    nat_sub_even hEven rfl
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
