/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.PicoDecodeBridge32

/-!
# 16-Bit RV32C Instruction Decode Equivalence (`PicoRv32.Decode` ↔ `BioIsa.bioDecode`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.PicoDecodeBridge16`)

Proves bit-for-bit agreement between `qPicoRv32`'s RV32C expander + two-stage decoder
(`picoExpandRvc`, `picoDecodeAll`, `PicoFastMul.decodeMulKind`) and `BioIsa.Decode.bioDecode`
on all 16-bit compressed encodings (`m[1:0] ≠ 2'b11`), factored by quadrant (`0, 1, 2`) and
`funct3` (`m[15:13]`) with zero `decide` over large domains and zero split bombs.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoFastMul
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Decode
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

public section

/-! ## 1. BitVec Extraction, Concatenation & Compressed Expansion Helpers -/

private theorem bv1_app_bv5_ne_zero (a : BitVec 1) (b : BitVec 5) :
    ((a ++ b) != 0#6) = ((a != 0#1) || (b != 0#5)) := by
  revert a b; decide

private theorem bv_sext_lsb0_of_app0 {n k : Nat} (x : BitVec n) (hk : 0 < k) :
    (BitVec.signExtend k (x ++ 0#1)).getLsbD 0 = false := by
  rw [BitVec.getLsbD_signExtend]
  simp only [hk, decide_true, Bool.true_and, Nat.zero_lt_succ, ↓reduceIte,
    BitVec.getLsbD_append, Nat.lt_one_iff, BitVec.getLsbD_zero]

private theorem nat_lt_add_of_sub_lt {i c b : Nat} (hle : c ≤ i) (h : i - c < b) :
    i < b + c :=
  Nat.sub_add_cancel hle ▸ Nat.add_lt_add_right h c

private theorem bv_sext_cast {a b : Nat} (h : a = b) (x : BitVec a) (k : Nat) :
    (x.cast h).signExtend k = x.signExtend k := by
  subst h; rfl

private theorem bv_extract_cast {n m : Nat} (h : n = m) (x : BitVec n) (s len : Nat) :
    (x.cast h).extractLsb' s len = x.extractLsb' s len := by
  subst h; rfl

private theorem ite_doExpand {α : Type} (a b : α) :
    (if (1#1 != 0#1 && 1#1 != 0#1) = true then a else b) = a := rfl

private theorem bv_app_assoc {a b c : Nat} (x : BitVec a) (y : BitVec b) (z : BitVec c) :
    ((x ++ y) ++ z) = (x ++ (y ++ z)).cast (Nat.add_assoc a b c).symm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_cast]
  by_cases h3 : i < c
  · have h23 : i < b + c := Nat.lt_of_lt_of_le h3 (Nat.le_add_left c b)
    simp only [h3, h23, ↓reduceIte]
  · by_cases h23 : i < b + c
    · have h2 : i - c < b :=
        Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h3) (Nat.add_comm b c ▸ h23)
      simp only [h3, h23, h2, ↓reduceIte]
    · have h2 : ¬(i - c < b) := fun h => h23 (nat_lt_add_of_sub_lt (Nat.le_of_not_lt h3) h)
      have hsub : i - c - b = i - (b + c) := by rw [Nat.sub_sub, Nat.add_comm]
      simp only [h3, h23, h2, hsub, ↓reduceIte]

private theorem bv_app_assoc_r {a b c d : Nat} (x : BitVec a) (y : BitVec b) (z : BitVec c)
    (h : a + (b + c) = d) (h' : (a + b) + c = d) :
    (x ++ (y ++ z)).cast h = ((x ++ y) ++ z).cast h' := by
  rw [bv_app_assoc, BitVec.cast_cast]

private theorem bv_extract_concat {w s n m : Nat} (x : BitVec w) :
    x.extractLsb' (s + m) n ++ x.extractLsb' s m = x.extractLsb' s (n + m) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases hm : i < m
  · simp only [hm, hi, ↓reduceIte, decide_true, Bool.true_and]
  · have hle : m ≤ i := Nat.le_of_not_lt hm
    have hn : i - m < n := Nat.sub_lt_left_of_lt_add hle (Nat.add_comm n m ▸ hi)
    have hadd : s + m + (i - m) = s + i := by rw [Nat.add_assoc, Nat.add_sub_of_le hle]
    simp only [hm, hn, hi, hadd, ↓reduceIte, decide_true, Bool.true_and]

private theorem bv_extract_full {w : Nat} (x : BitVec w) : x.extractLsb' 0 w = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]

private theorem bv_extract1_app0_of_lsb0 {n : Nat} (x : BitVec (n + 1))
    (h0 : x.getLsbD 0 = false) : x.extractLsb' 1 n ++ 0#1 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  cases i with
  | zero =>
    simp only [Nat.lt_one_iff, ↓reduceIte, BitVec.getLsbD_zero, h0]
  | succ k =>
    have hlt : k < n := Nat.lt_of_succ_lt_succ hi
    have hnot : ¬(k + 1 < 1) := Nat.not_lt.mpr (Nat.succ_le_succ (Nat.zero_le k))
    have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
    have hadd : 1 + k = k + 1 := Nat.add_comm 1 k
    simp only [hnot, ↓reduceIte, hsub, hlt, decide_true, Bool.true_and, hadd]

private theorem bv_extract10_3_eq (m : BitVec 32) :
    m.extractLsb' 10 3 = m.extractLsb' 12 1 ++ m.extractLsb' 10 2 :=
  (bv_extract_concat (w := 32) (s := 10) (n := 1) (m := 2) m).symm

private theorem bv_extract11_1_eq (m : BitVec 32) :
    m.extractLsb' 11 1 = (m.extractLsb' 10 2).extractLsb' 1 1 := by
  rw [extract_extract m (by decide)]

private theorem bv_sext_append_zero {a z k : Nat} (x : BitVec a) (ha : 0 < a) (hk : z ≤ k) :
    (x ++ 0#z).signExtend k = (x.signExtend (k - z) ++ 0#z).cast (Nat.sub_add_cancel hk) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_signExtend, BitVec.getLsbD_cast, BitVec.getLsbD_append, hi,
    decide_true, Bool.true_and]
  by_cases hz : i < z
  · have haz : i < a + z := Nat.lt_of_lt_of_le hz (Nat.le_add_left z a)
    simp only [hz, haz, ↓reduceIte, BitVec.getLsbD_zero]
  · have hle : z ≤ i := Nat.le_of_not_lt hz
    have hikz : i - z < k - z := Nat.sub_lt_sub_right hle hi
    simp only [hz, ↓reduceIte, hikz, decide_true, Bool.true_and]
    by_cases hia : i - z < a
    · have haz : i < a + z := nat_lt_add_of_sub_lt hle hia
      simp only [haz, hia, ↓reduceIte]
    · have haz : ¬(i < a + z) := fun h =>
        hia (Nat.sub_lt_left_of_lt_add hle (Nat.add_comm a z ▸ h))
      have hmsb : (x ++ 0#z).msb = x.msb := by
        simp only [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_append]
        have h1 : ¬(a + z - 1 < z) := Nat.not_lt.mpr (by
          have : a - 1 + z = a + z - 1 := by
            rw [Nat.add_comm a z, Nat.add_sub_assoc ha, Nat.add_comm]
          rw [← this]; exact Nat.le_add_left z (a - 1))
        have h2 : a + z - 1 - z = a - 1 := by
          rw [Nat.sub_sub, Nat.add_comm 1 z, ← Nat.sub_sub, Nat.add_sub_cancel]
        simp only [h1, ↓reduceIte, h2]
      simp only [haz, hia, ↓reduceIte, hmsb]

private theorem bv_extract_cImm16_addi16 (m : BitVec 32) :
    BitVec.signExtend 12
      (m.extractLsb' 12 1 ++ (m.extractLsb' 3 2 ++ (m.extractLsb' 5 1 ++
        (m.extractLsb' 2 1 ++ (m.extractLsb' 6 1 ++ 0#4))))) =
    (BitVec.signExtend 8
      (m.extractLsb' 12 1 ++ (m.extractLsb' 3 2 ++ (m.extractLsb' 5 1 ++
        (m.extractLsb' 2 1 ++ m.extractLsb' 6 1)))) ++ 0#4) := by
  have hassoc :
      (m.extractLsb' 12 1 ++ (m.extractLsb' 3 2 ++ (m.extractLsb' 5 1 ++
        (m.extractLsb' 2 1 ++ (m.extractLsb' 6 1 ++ 0#4))))) =
      (((m.extractLsb' 12 1 ++ (m.extractLsb' 3 2 ++ (m.extractLsb' 5 1 ++
        (m.extractLsb' 2 1 ++ m.extractLsb' 6 1)))).cast (by decide) : BitVec 6) ++ 0#4).cast
          (by decide) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_cast]
    by_cases h4 : i < 4
    · have h5 : i < 5 := Nat.lt_of_lt_of_le h4 (by decide)
      have h6 : i < 6 := Nat.lt_of_lt_of_le h4 (by decide)
      have h7 : i < 7 := Nat.lt_of_lt_of_le h4 (by decide)
      have h9 : i < 9 := Nat.lt_of_lt_of_le h4 (by decide)
      simp only [h4, h5, h6, h7, h9, ↓reduceIte]
    · have hle : 4 ≤ i := Nat.le_of_not_lt h4
      have h5 : (i < 5) ↔ (i - 4 < 1) :=
        ⟨fun h => Nat.sub_lt_left_of_lt_add hle (Nat.add_comm 1 4 ▸ h),
         fun h => nat_lt_add_of_sub_lt hle h⟩
      have h6 : (i < 6) ↔ (i - 4 < 2) :=
        ⟨fun h => Nat.sub_lt_left_of_lt_add hle (Nat.add_comm 2 4 ▸ h),
         fun h => nat_lt_add_of_sub_lt hle h⟩
      have h7 : (i < 7) ↔ (i - 4 < 3) :=
        ⟨fun h => Nat.sub_lt_left_of_lt_add hle (Nat.add_comm 3 4 ▸ h),
         fun h => nat_lt_add_of_sub_lt hle h⟩
      have h9 : (i < 9) ↔ (i - 4 < 5) :=
        ⟨fun h => Nat.sub_lt_left_of_lt_add hle (Nat.add_comm 5 4 ▸ h),
         fun h => nat_lt_add_of_sub_lt hle h⟩
      simp only [h4, ↓reduceIte, h5, h6, h7, h9, Nat.sub_sub]
  rw [hassoc, bv_sext_cast,
    bv_sext_append_zero (a := 6) (z := 4) (k := 12) _ (by decide) (by decide),
    BitVec.cast_eq, bv_sext_cast]

private theorem bv_sext_sext_32 {a b : Nat} (x : BitVec a) (ha0 : 0 < a) (hab : a ≤ b) :
    (x.signExtend b).signExtend 32 = x.signExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and,
    BitVec.msb_eq_getLsbD_last]
  by_cases ha : i < a
  · have hltb : i < b := Nat.lt_of_lt_of_le ha hab
    simp only [ha, hltb, decide_true, Bool.true_and, ↓reduceIte]
  · by_cases hltb : i < b
    · simp only [ha, hltb, decide_true, Bool.true_and, ↓reduceIte]
    · have hb0 : 0 < b := Nat.lt_of_lt_of_le ha0 hab
      have hbpos : b - 1 < b := Nat.sub_lt hb0 Nat.zero_lt_one
      by_cases hba : b - 1 < a
      · have hle : b ≤ a := by
          have h1 : b - 1 + 1 = b := Nat.sub_add_cancel hb0
          exact Nat.le_of_lt_succ (h1 ▸ Nat.add_lt_add_right hba 1)
        have heq : b = a := Nat.le_antisymm hle hab
        subst heq
        simp only [ha, hba, decide_true, Bool.true_and, ↓reduceIte]
      · simp only [ha, hltb, hba, hbpos, decide_true, Bool.true_and, ↓reduceIte]

private theorem bv_c_jal_raw_eq (m : BitVec 32) :
    m.extractLsb' 12 1 ++ (m.extractLsb' 8 1 ++ (m.extractLsb' 9 2 ++
      (m.extractLsb' 6 1 ++ (m.extractLsb' 7 1 ++ (m.extractLsb' 2 1 ++
        (m.extractLsb' 11 1 ++ (m.extractLsb' 3 3 ++ 0#1))))))) =
    ((m.extractLsb' 12 1 ++ (m.extractLsb' 8 1 ++ (m.extractLsb' 9 2 ++
      (m.extractLsb' 6 1 ++ (m.extractLsb' 7 1 ++ (m.extractLsb' 2 1 ++
        (m.extractLsb' 11 1 ++ m.extractLsb' 3 3))))))).cast (by decide) : BitVec 11) ++ 0#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_cast]
  cases i with
  | zero => rfl
  | succ k =>
    have hnot : ¬(k + 1 < 1) := Nat.not_lt.mpr (Nat.succ_le_succ (Nat.zero_le k))
    simp only [hnot, ↓reduceIte, Nat.succ_lt_succ_iff,
      Nat.succ_sub_succ_eq_sub, Nat.sub_zero]

private theorem bv_c_jal_imm_eq (m : BitVec 32) :
    (((((m.extractLsb' 12 1 ++ (m.extractLsb' 8 1 ++ (m.extractLsb' 9 2 ++
        (m.extractLsb' 6 1 ++ (m.extractLsb' 7 1 ++ (m.extractLsb' 2 1 ++
          (m.extractLsb' 11 1 ++ m.extractLsb' 3 3))))))).cast (by decide) :
            BitVec 11).signExtend 31) ++
      0#1 : BitVec 32)) =
    ((Int64.ofBitVec
      ((BitVec.signExtend 21
        (m.extractLsb' 12 1 ++ (m.extractLsb' 8 1 ++ (m.extractLsb' 9 2 ++
          (m.extractLsb' 6 1 ++ (m.extractLsb' 7 1 ++ (m.extractLsb' 2 1 ++
            (m.extractLsb' 11 1 ++
              (m.extractLsb' 3 3 ++ 0#1))))))))).signExtend 64)).toBitVec.setWidth 32) := by
  rw [bv_setWidth_signExtend_32_64, bv_sext_sext_32 _ (by decide) (by decide),
    bv_immJ_append0 _ (by decide), bv_c_jal_raw_eq m]

private theorem bv_c_br_raw_eq (m : BitVec 32) :
    m.extractLsb' 12 1 ++ (m.extractLsb' 5 2 ++ (m.extractLsb' 2 1 ++
      (m.extractLsb' 10 2 ++ (m.extractLsb' 3 2 ++ 0#1)))) =
    ((m.extractLsb' 12 1 ++ (m.extractLsb' 5 2 ++ (m.extractLsb' 2 1 ++
      (m.extractLsb' 10 2 ++ m.extractLsb' 3 2)))).cast (by decide) : BitVec 8) ++ 0#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_cast]
  cases i with
  | zero => rfl
  | succ k =>
    have hnot : ¬(k + 1 < 1) := Nat.not_lt.mpr (Nat.succ_le_succ (Nat.zero_le k))
    simp only [hnot, ↓reduceIte, Nat.succ_lt_succ_iff,
      Nat.succ_sub_succ_eq_sub, Nat.sub_zero]

private theorem bv_c_br_reassemble (cb12 : BitVec 12) :
    ((cb12.extractLsb' 11 1 ++ (cb12.extractLsb' 10 1 ++ (cb12.extractLsb' 4 6 ++
      (cb12.extractLsb' 0 4 ++ 0#1)))).cast (by decide) : BitVec 13) = cb12 ++ 0#1 := by
  have h1 : cb12.extractLsb' 4 6 ++ (cb12.extractLsb' 0 4 ++ 0#1) =
      ((cb12.extractLsb' 4 6 ++ cb12.extractLsb' 0 4) ++ 0#1).cast (by decide) :=
    (bv_app_assoc _ _ _).symm
  have h2 : cb12.extractLsb' 10 1 ++ (cb12.extractLsb' 0 10 ++ 0#1) =
      ((cb12.extractLsb' 10 1 ++ cb12.extractLsb' 0 10) ++ 0#1).cast (by decide) :=
    (bv_app_assoc _ _ _).symm
  have h3 : cb12.extractLsb' 11 1 ++ (cb12.extractLsb' 0 11 ++ 0#1) =
      ((cb12.extractLsb' 11 1 ++ cb12.extractLsb' 0 11) ++ 0#1).cast (by decide) :=
    (bv_app_assoc _ _ _).symm
  rw [h1, bv_extract_concat (s := 0) (n := 6) (m := 4) cb12]
  rw [show ((cb12.extractLsb' 0 10 ++ 0#1).cast (by decide) : BitVec (6 + (4 + 1))) =
      cb12.extractLsb' 0 10 ++ 0#1 from rfl]
  rw [h2, bv_extract_concat (s := 0) (n := 1) (m := 10) cb12]
  rw [show ((cb12.extractLsb' 0 11 ++ 0#1).cast (by decide) : BitVec (1 + (10 + 1))) =
      cb12.extractLsb' 0 11 ++ 0#1 from rfl]
  rw [h3, bv_extract_concat (s := 0) (n := 1) (m := 11) cb12, bv_extract_full cb12]
  rfl

private theorem bv_c_br_imm_eq (m : BitVec 32) :
    let cb12 : BitVec 12 :=
      ((m.extractLsb' 12 1 ++ (m.extractLsb' 5 2 ++ (m.extractLsb' 2 1 ++
        (m.extractLsb' 10 2 ++ m.extractLsb' 3 2)))).cast (by decide) : BitVec 8).signExtend 12
    ((cb12.extractLsb' 11 1 ++ (cb12.extractLsb' 10 1 ++ (cb12.extractLsb' 4 6 ++
      (cb12.extractLsb' 0 4 ++ 0#1)))).cast (by decide) : BitVec 13).signExtend 32 =
    ((Int64.ofBitVec
      ((BitVec.signExtend 13
        (m.extractLsb' 12 1 ++ (m.extractLsb' 5 2 ++ (m.extractLsb' 2 1 ++
          (m.extractLsb' 10 2 ++
            (m.extractLsb' 3 2 ++ 0#1)))))).signExtend 64)).toBitVec.setWidth 32) := by
  intro cb12
  rw [bv_setWidth_signExtend_32_64, bv_sext_sext_32 _ (by decide) (by decide),
    bv_c_br_reassemble cb12, bv_c_br_raw_eq m]
  have h13 : (cb12 ++ 0#1 : BitVec 13) =
      (((m.extractLsb' 12 1 ++ (m.extractLsb' 5 2 ++ (m.extractLsb' 2 1 ++
        (m.extractLsb' 10 2 ++ m.extractLsb' 3 2)))).cast (by decide) : BitVec 8) ++ 0#1).signExtend
          13 := by
    rw [bv_sext_append_zero (a := 8) (z := 1) (k := 13) _ (by decide) (by decide), BitVec.cast_eq]
  rw [h13, bv_sext_sext_32 _ (by decide) (by decide)]

/-! ## 2. `enc*` Field-Extraction Cancellation Lemmas -/

private theorem rvOpcode_encI (imm12 : BitVec 12) (rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) : rvOpcode (encI imm12 rs1 f3 rd op) = op := by
  unfold rvOpcode encI
  rw [extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide),
    extract_append_lt _ _ (by decide), extract_append_lo]

private theorem rvRd_encI (imm12 : BitVec 12) (rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) : rvRd (encI imm12 rs1 f3 rd op) = rd := by
  unfold rvRd encI
  rw [extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide),
    extract_append_lt _ _ (by decide), extract_append_hi]

private theorem rvFunct3_encI (imm12 : BitVec 12) (rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) : rvFunct3 (encI imm12 rs1 f3 rd op) = f3 := by
  unfold rvFunct3 encI
  rw [extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide), extract_append_hi]

private theorem rvRs1_encI (imm12 : BitVec 12) (rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) : rvRs1 (encI imm12 rs1 f3 rd op) = rs1 := by
  unfold rvRs1 encI
  rw [extract_append_lt _ _ (by decide), extract_append_hi]

private theorem rvImmI_encI (imm12 : BitVec 12) (rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) :
    rvImmI (encI imm12 rs1 f3 rd op) = Int64.ofBitVec (imm12.signExtend 64) := by
  unfold rvImmI encI; rw [extract_append_hi]

private theorem rvFunct7_encI_sh (f7 : BitVec 7) (sh5 : BitVec 5) (rs1 : BitVec 5)
    (f3 : BitVec 3) (rd : BitVec 5) (op : BitVec 7) :
    rvFunct7 (encI (f7 ++ sh5) rs1 f3 rd op) = f7 := by
  unfold rvFunct7 encI; rw [extract_append_ge _ _ (by decide)]; exact extract_append_hi f7 sh5

private theorem rvSh5_encI_sh (f7 : BitVec 7) (sh5 : BitVec 5) (rs1 : BitVec 5)
    (f3 : BitVec 3) (rd : BitVec 5) (op : BitVec 7) :
    (encI (f7 ++ sh5) rs1 f3 rd op).extractLsb' 20 5 = sh5 := by
  unfold encI; rw [extract_append_ge _ _ (by decide)]; exact extract_append_lo f7 sh5

private theorem rvOpcode_encS (imm12 : BitVec 12) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (op : BitVec 7) : rvOpcode (encS imm12 rs2 rs1 f3 op) = op := by
  unfold rvOpcode encS
  rw [extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide),
    extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide), extract_append_lo]

private theorem rvFunct3_encS (imm12 : BitVec 12) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (op : BitVec 7) : rvFunct3 (encS imm12 rs2 rs1 f3 op) = f3 := by
  unfold rvFunct3 encS
  rw [extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide),
    extract_append_lt _ _ (by decide), extract_append_hi]

private theorem rvRs1_encS (imm12 : BitVec 12) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (op : BitVec 7) : rvRs1 (encS imm12 rs2 rs1 f3 op) = rs1 := by
  unfold rvRs1 encS
  rw [extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide), extract_append_hi]

private theorem rvRs2_encS (imm12 : BitVec 12) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (op : BitVec 7) : rvRs2 (encS imm12 rs2 rs1 f3 op) = rs2 := by
  unfold rvRs2 encS
  rw [extract_append_lt _ _ (by decide), extract_append_hi]

private theorem rvImmS_encS (imm12 : BitVec 12) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (op : BitVec 7) :
    rvImmS (encS imm12 rs2 rs1 f3 op) = Int64.ofBitVec (imm12.signExtend 64) := by
  unfold rvImmS encS; dsimp only
  rw [extract_append_hi, extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide),
    extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide), extract_append_hi,
    bv_extract_concat (s := 0) (n := 7) (m := 5) imm12, bv_extract_full imm12]

private theorem rvOpcode_encR (f7 : BitVec 7) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) : rvOpcode (encR f7 rs2 rs1 f3 rd op) = op := by
  unfold rvOpcode encR
  rw [extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide),
    extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide), extract_append_lo]

private theorem rvRd_encR (f7 : BitVec 7) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) : rvRd (encR f7 rs2 rs1 f3 rd op) = rd := by
  unfold rvRd encR
  rw [extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide),
    extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide), extract_append_hi]

private theorem rvFunct3_encR (f7 : BitVec 7) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) : rvFunct3 (encR f7 rs2 rs1 f3 rd op) = f3 := by
  unfold rvFunct3 encR
  rw [extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide),
    extract_append_lt _ _ (by decide), extract_append_hi]

private theorem rvRs1_encR (f7 : BitVec 7) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) : rvRs1 (encR f7 rs2 rs1 f3 rd op) = rs1 := by
  unfold rvRs1 encR
  rw [extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide), extract_append_hi]

private theorem rvRs2_encR (f7 : BitVec 7) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) : rvRs2 (encR f7 rs2 rs1 f3 rd op) = rs2 := by
  unfold rvRs2 encR
  rw [extract_append_lt _ _ (by decide), extract_append_hi]

private theorem rvFunct7_encR (f7 : BitVec 7) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) : rvFunct7 (encR f7 rs2 rs1 f3 rd op) = f7 := by
  unfold rvFunct7 encR; rw [extract_append_hi]

private theorem rvOpcode_encU (imm20 : BitVec 20) (rd : BitVec 5) (op : BitVec 7) :
    rvOpcode (encU imm20 rd op) = op := by
  unfold rvOpcode encU; rw [extract_append_lt _ _ (by decide), extract_append_lo]

private theorem rvRd_encU (imm20 : BitVec 20) (rd : BitVec 5) (op : BitVec 7) :
    rvRd (encU imm20 rd op) = rd := by
  unfold rvRd encU; rw [extract_append_lt _ _ (by decide), extract_append_hi]

private theorem rvImmU_encU (imm20 : BitVec 20) (rd : BitVec 5) (op : BitVec 7) :
    rvImmU (encU imm20 rd op) = Int64.ofNat imm20.toNat := by
  unfold rvImmU encU; rw [extract_append_hi]

private theorem rvOpcode_encJ (imm21 : BitVec 21) (rd : BitVec 5) :
    rvOpcode (encJ imm21 rd) = opJal := by
  unfold rvOpcode encJ
  rw [extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide),
    extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide), extract_append_lo]

private theorem rvRd_encJ (imm21 : BitVec 21) (rd : BitVec 5) :
    rvRd (encJ imm21 rd) = rd := by
  unfold rvRd encJ
  rw [extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide),
    extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide), extract_append_hi]

private theorem rvImmJ_encJ (imm21 : BitVec 21) (rd : BitVec 5) (h0 : imm21.getLsbD 0 = false) :
    rvImmJ (encJ imm21 rd) = Int64.ofBitVec (imm21.signExtend 64) := by
  unfold rvImmJ encJ; dsimp only
  rw [extract_append_hi,
    extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide),
    extract_append_lt _ _ (by decide), extract_append_hi,
    extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide), extract_append_hi,
    extract_append_lt _ _ (by decide), extract_append_hi]
  congr 2
  have h1 : imm21.extractLsb' 11 1 ++ (imm21.extractLsb' 1 10 ++ 0#1) =
      ((imm21.extractLsb' 11 1 ++ imm21.extractLsb' 1 10) ++ 0#1).cast (by decide) :=
    (bv_app_assoc _ _ _).symm
  have h2 : imm21.extractLsb' 12 8 ++ (imm21.extractLsb' 1 11 ++ 0#1) =
      ((imm21.extractLsb' 12 8 ++ imm21.extractLsb' 1 11) ++ 0#1).cast (by decide) :=
    (bv_app_assoc _ _ _).symm
  have h3 : imm21.extractLsb' 20 1 ++ (imm21.extractLsb' 1 19 ++ 0#1) =
      ((imm21.extractLsb' 20 1 ++ imm21.extractLsb' 1 19) ++ 0#1).cast (by decide) :=
    (bv_app_assoc _ _ _).symm
  rw [h1, bv_extract_concat (s := 1) (n := 1) (m := 10) imm21]
  rw [show ((imm21.extractLsb' 1 11 ++ 0#1).cast (by decide) : BitVec (1 + (10 + 1))) =
      imm21.extractLsb' 1 11 ++ 0#1 from rfl]
  rw [h2, bv_extract_concat (s := 1) (n := 8) (m := 11) imm21]
  rw [show ((imm21.extractLsb' 1 19 ++ 0#1).cast (by decide) : BitVec (8 + (11 + 1))) =
      imm21.extractLsb' 1 19 ++ 0#1 from rfl]
  rw [h3, bv_extract_concat (s := 1) (n := 1) (m := 19) imm21]
  rw [show ((imm21.extractLsb' 1 20 ++ 0#1).cast (by decide) : BitVec (1 + (19 + 1))) =
      imm21.extractLsb' 1 20 ++ 0#1 from rfl]
  exact bv_extract1_app0_of_lsb0 imm21 h0

private theorem rvOpcode_encB (imm13 : BitVec 13) (rs2 rs1 : BitVec 5) (f3 : BitVec 3) :
    rvOpcode (encB imm13 rs2 rs1 f3) = opBranch := by
  unfold rvOpcode encB
  rw [extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide),
    extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide),
    extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide), extract_append_lo]

private theorem rvFunct3_encB (imm13 : BitVec 13) (rs2 rs1 : BitVec 5) (f3 : BitVec 3) :
    rvFunct3 (encB imm13 rs2 rs1 f3) = f3 := by
  unfold rvFunct3 encB
  rw [extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide),
    extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide), extract_append_hi]

private theorem rvRs1_encB (imm13 : BitVec 13) (rs2 rs1 : BitVec 5) (f3 : BitVec 3) :
    rvRs1 (encB imm13 rs2 rs1 f3) = rs1 := by
  unfold rvRs1 encB
  rw [extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide),
    extract_append_lt _ _ (by decide), extract_append_hi]

private theorem rvRs2_encB (imm13 : BitVec 13) (rs2 rs1 : BitVec 5) (f3 : BitVec 3) :
    rvRs2 (encB imm13 rs2 rs1 f3) = rs2 := by
  unfold rvRs2 encB
  rw [extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide), extract_append_hi]

private theorem rvImmB_encB (imm13 : BitVec 13) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (h0 : imm13.getLsbD 0 = false) :
    rvImmB (encB imm13 rs2 rs1 f3) = Int64.ofBitVec (imm13.signExtend 64) := by
  unfold rvImmB encB; dsimp only
  rw [extract_append_hi,
    extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide),
    extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide),
    extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide), extract_append_hi,
    extract_append_lt _ _ (by decide), extract_append_hi,
    extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide),
    extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide),
    extract_append_lt _ _ (by decide), extract_append_hi]
  congr 2
  have h1 : imm13.extractLsb' 5 6 ++ (imm13.extractLsb' 1 4 ++ 0#1) =
      ((imm13.extractLsb' 5 6 ++ imm13.extractLsb' 1 4) ++ 0#1).cast (by decide) :=
    (bv_app_assoc _ _ _).symm
  have h2 : imm13.extractLsb' 11 1 ++ (imm13.extractLsb' 1 10 ++ 0#1) =
      ((imm13.extractLsb' 11 1 ++ imm13.extractLsb' 1 10) ++ 0#1).cast (by decide) :=
    (bv_app_assoc _ _ _).symm
  have h3 : imm13.extractLsb' 12 1 ++ (imm13.extractLsb' 1 11 ++ 0#1) =
      ((imm13.extractLsb' 12 1 ++ imm13.extractLsb' 1 11) ++ 0#1).cast (by decide) :=
    (bv_app_assoc _ _ _).symm
  rw [h1, bv_extract_concat (s := 1) (n := 6) (m := 4) imm13]
  rw [show ((imm13.extractLsb' 1 10 ++ 0#1).cast (by decide) : BitVec (6 + (4 + 1))) =
      imm13.extractLsb' 1 10 ++ 0#1 from rfl]
  rw [h2, bv_extract_concat (s := 1) (n := 1) (m := 10) imm13]
  rw [show ((imm13.extractLsb' 1 11 ++ 0#1).cast (by decide) : BitVec (1 + (10 + 1))) =
      imm13.extractLsb' 1 11 ++ 0#1 from rfl]
  rw [h3, bv_extract_concat (s := 1) (n := 1) (m := 11) imm13]
  rw [show ((imm13.extractLsb' 1 12 ++ 0#1).cast (by decide) : BitVec (1 + (11 + 1))) =
      imm13.extractLsb' 1 12 ++ 0#1 from rfl]
  exact bv_extract1_app0_of_lsb0 imm13 h0

/-! ## 3. Shared Properties of `picoExpandRvc` & Compressed Decode Builders -/

private theorem lo7_ite (c : Bool) (a b : BitVec 32) (t : BitVec 7)
    (ha : a.extractLsb' 0 7 = t) (hb : b.extractLsb' 0 7 = t) :
    (if c = true then a else b).extractLsb' 0 7 = t := by
  cases c <;> assumption

private theorem lo7_app12 {n : Nat} (x : BitVec n) (m : BitVec 32) (h : n + 12 = 32) :
    ((x ++ m.extractLsb' 0 12).cast h).extractLsb' 0 7 = m.extractLsb' 0 7 := by
  rw [bv_extract_cast, extract_append_lt _ _ (by decide), extract_extract m (by decide)]

private theorem lo7_cI (a : BitVec 12) (b : BitVec 5) (c : BitVec 3) (m : BitVec 32) :
    ((a ++ (b ++ (c ++ m.extractLsb' 0 12))).cast (by decide) : BitVec 32).extractLsb' 0 7 =
      m.extractLsb' 0 7 := by
  rw [BitVec.cast_eq, extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide),
    extract_append_lt _ _ (by decide), extract_extract m (by decide)]

private theorem lo7_cR (a : BitVec 7) (b : BitVec 10) (c : BitVec 3) (m : BitVec 32) :
    ((a ++ (b ++ (c ++ m.extractLsb' 0 12))).cast (by decide) : BitVec 32).extractLsb' 0 7 =
      m.extractLsb' 0 7 := by
  rw [BitVec.cast_eq, extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide),
    extract_append_lt _ _ (by decide), extract_extract m (by decide)]

private theorem lo7_cS (a : BitVec 7) (b : BitVec 10) (c : BitVec 3) (d : BitVec 5)
    (m : BitVec 32) :
    ((a ++ (b ++ (c ++ (d ++ m.extractLsb' 0 7)))).cast (by decide) : BitVec 32).extractLsb' 0 7 =
      m.extractLsb' 0 7 := by
  rw [BitVec.cast_eq, extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide),
    extract_append_lt _ _ (by decide), extract_append_lo]

private theorem lo7_cB (a : BitVec 1) (b : BitVec 6) (c : BitVec 10) (d : BitVec 3)
    (e : BitVec 4) (f : BitVec 1) (m : BitVec 32) :
    ((a ++ (b ++ (c ++ (d ++ (e ++ (f ++ m.extractLsb' 0 7)))))).cast (by decide) :
        BitVec 32).extractLsb' 0 7 = m.extractLsb' 0 7 := by
  rw [BitVec.cast_eq, extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide),
    extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide),
    extract_append_lt _ _ (by decide), extract_append_lo]

/-- `picoExpandRvc` preserves `m[6:0]` on every input word `m`. -/
theorem picoExpandRvc_lo7 (m : BitVec 32) :
    (picoExpandRvc m).extractLsb' 0 7 = m.extractLsb' 0 7 := by
  dsimp only [picoExpandRvc, expandRvcMemEval]
  rw [ite_doExpand, ite_self]
  apply lo7_ite
  · apply lo7_ite _ _ _ _ (lo7_cI _ _ _ m)
    apply lo7_ite _ _ _ _ (lo7_cI _ _ _ m)
    exact lo7_ite _ _ _ _ (lo7_cS _ _ _ _ m) rfl
  · apply lo7_ite
    · apply lo7_ite _ _ _ _ (lo7_cI _ _ _ m)
      apply lo7_ite
      · exact lo7_ite _ _ _ _ (lo7_cI _ _ _ m) (lo7_app12 _ m (by decide))
      · apply lo7_ite
        · apply lo7_ite _ _ _ _ (lo7_cR _ _ _ m)
          apply lo7_ite _ _ _ _ (lo7_cR _ _ _ m)
          apply lo7_ite _ _ _ _ (lo7_cI _ _ _ m)
          exact lo7_ite _ _ _ _ (lo7_cR _ _ _ m) rfl
        · exact lo7_ite _ _ _ _ (lo7_cB _ _ _ _ _ _ m) rfl
    · apply lo7_ite
      · apply lo7_ite _ _ _ _ (lo7_cR _ _ _ m)
        apply lo7_ite _ _ _ _ (lo7_cI _ _ _ m)
        apply lo7_ite
        · apply lo7_ite _ _ _ _ (lo7_cI _ _ _ m)
          apply lo7_ite _ _ _ _ (lo7_cR _ _ _ m)
          apply lo7_ite _ _ _ _ (lo7_cI _ _ _ m)
          exact lo7_ite _ _ _ _ (lo7_cR _ _ _ m) rfl
        · exact lo7_ite _ _ _ _ (lo7_cS _ _ _ _ m) rfl
      · rfl

/-- On any compressed word (`m[1:0] ≠ 3#2`), `picoExpandRvc m` never matches a 32-bit opcode
ending in `2'b11` (in particular, `decodeMulKind = none` and `instr_fence = 0`). -/
private theorem expand_op_ne_of_compr {m : BitVec 32} (hc : m.extractLsb' 0 2 ≠ 3#2)
    (op : BitVec 7) (hop : op.extractLsb' 0 2 = 3#2) :
    ((picoExpandRvc m).extractLsb' 0 7 == op) = false := by
  rw [picoExpandRvc_lo7]
  exact beq_false_of_ne (bv_op_ne_of_compr hc op hop)

private theorem decodeMulKind_of_compr {m : BitVec 32} (hc : m.extractLsb' 0 2 ≠ 3#2) :
    decodeMulKind (picoExpandRvc m) = none := by
  have hne := expand_op_ne_of_compr hc 0x33#7 rfl
  unfold decodeMulKind isPcpiMulOpcode
  rw [hne]; rfl

private theorem bioDecode16_eq_some {m : BitVec 32} {ins : Instr}
    (hc : m.extractLsb' 0 2 ≠ 3#2) (hd : decode16 .RV32 (m.extractLsb' 0 16) = some ins)
    (hs : isBioSupportedOp ins.op = true) :
    bioDecode (m.extractLsb' 0 16) m =
      some { instr := ins, size := 2,
             raddr1 := (rvcDecodedRs (m.extractLsb' 0 16)).1,
             raddr2 := (rvcDecodedRs (m.extractLsb' 0 16)).2,
             ren1 := !isJalOp ins.op, ren2 := opRen2 ins.op,
             rd := bioDestReg ins.op .x0 } := by
  unfold bioDecode
  rw [bv_extract_lo16_lo2, beq_false_of_ne hc, hd]; dsimp only; rw [hs]; rfl

private theorem bioDecode16_eq_none_of_none {m : BitVec 32}
    (hc : m.extractLsb' 0 2 ≠ 3#2) (hd : decode16 .RV32 (m.extractLsb' 0 16) = none) :
    bioDecode (m.extractLsb' 0 16) m = none := by
  unfold bioDecode
  rw [bv_extract_lo16_lo2, beq_false_of_ne hc, hd]; rfl

private theorem bioDecode16_eq_none_of_unsup {m : BitVec 32} {ins : Instr}
    (hc : m.extractLsb' 0 2 ≠ 3#2) (hd : decode16 .RV32 (m.extractLsb' 0 16) = some ins)
    (hu : isBioSupportedOp ins.op = false) :
    bioDecode (m.extractLsb' 0 16) m = none := by
  unfold bioDecode
  rw [bv_extract_lo16_lo2, beq_false_of_ne hc, hd]; dsimp only; rw [hu]; rfl

private theorem decode16_none_of_illegal {m : BitVec 32}
    (h : rvcLegal (m.extractLsb' 0 16) = false) :
    decode16 .RV32 (m.extractLsb' 0 16) = none := by
  unfold decode16 expandRvc; rw [h]; rfl

private theorem extract_cI_f3 (imm12 : BitVec 12) (b : BitVec 5) (f3 : BitVec 3) (lo : BitVec 12) :
    ((imm12 ++ (b ++ (f3 ++ lo))).cast (by decide) : BitVec 32).extractLsb' 12 3 = f3 := by
  rw [BitVec.cast_eq, extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide),
    extract_append_hi]

private theorem extract_cI_imm (imm12 : BitVec 12) (b : BitVec 5) (f3 : BitVec 3) (lo : BitVec 12) :
    ((imm12 ++ (b ++ (f3 ++ lo))).cast (by decide) : BitVec 32).extractLsb' 20 12 = imm12 := by
  rw [BitVec.cast_eq, extract_append_hi]

private theorem extract_cR_f3 (f7 : BitVec 7) (b : BitVec 10) (f3 : BitVec 3) (lo : BitVec 12) :
    ((f7 ++ (b ++ (f3 ++ lo))).cast (by decide) : BitVec 32).extractLsb' 12 3 = f3 := by
  rw [BitVec.cast_eq, extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide),
    extract_append_hi]

private theorem extract_cR_f7 (f7 : BitVec 7) (b : BitVec 10) (f3 : BitVec 3) (lo : BitVec 12) :
    ((f7 ++ (b ++ (f3 ++ lo))).cast (by decide) : BitVec 32).extractLsb' 25 7 = f7 := by
  rw [BitVec.cast_eq, extract_append_hi]

private theorem extract_cS_f3 (hi7 : BitVec 7) (b : BitVec 10) (f3 : BitVec 3) (lo5 : BitVec 5)
    (lo7 : BitVec 7) :
    ((hi7 ++ (b ++ (f3 ++ (lo5 ++ lo7)))).cast (by decide) : BitVec 32).extractLsb' 12 3 = f3 := by
  rw [BitVec.cast_eq, extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide),
    extract_append_hi]

private theorem extract_cS_imm (imm12 : BitVec 12) (b : BitVec 10) (f3 : BitVec 3)
    (lo7 : BitVec 7) :
    let w : BitVec 32 :=
      (imm12.extractLsb' 5 7 ++ (b ++ (f3 ++ (imm12.extractLsb' 0 5 ++ lo7)))).cast (by decide)
    ((w.extractLsb' 25 7 ++ w.extractLsb' 7 5).cast (by decide) : BitVec 12) = imm12 := by
  intro w
  have hhi : w.extractLsb' 25 7 = imm12.extractLsb' 5 7 := by
    dsimp only [w]; rw [BitVec.cast_eq, extract_append_hi]
  have hlo : w.extractLsb' 7 5 = imm12.extractLsb' 0 5 := by
    dsimp only [w]
    rw [BitVec.cast_eq, extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide),
      extract_append_lt _ _ (by decide), extract_append_hi]
  rw [hhi, hlo, BitVec.cast_eq, bv_extract_concat (s := 0) (n := 7) (m := 5) imm12,
    bv_extract_full imm12]

private theorem lo16_sub (m : BitVec 32) (s len : Nat) (h : s + len ≤ 16) :
    (m.extractLsb' 0 16).extractLsb' s len = m.extractLsb' s len :=
  bv_extract_lo16_sub m s len h

private theorem lo16_b12 (m : BitVec 32) :
    (m.extractLsb' 0 16).getLsbD 12 = (m.extractLsb' 12 1 != 0#1) :=
  bv_extract_lo16_getLsbD m 12 (by decide)

/-- Closed-form `DecodeStage1Out` record for a 16-bit compressed instruction. -/
private def mkS1
    (lui jal jalr br ld st ai ar : BitVec 1)
    (immJ : BitVec 31) (rd rs1 rs2 : BitVec 5) : DecodeStage1Out :=
  { instr_lui := lui, instr_auipc := 0#1, instr_jal := jal, instr_jalr := jalr
  , is_beq_bne_blt_bge_bltu_bgeu := br, is_lb_lh_lw_lbu_lhu := ld, is_sb_sh_sw := st
  , is_alu_reg_imm := ai, is_alu_reg_reg := ar
  , decoded_imm_j_hi := immJ, decoded_rd := rd, decoded_rs1 := rs1, decoded_rs2 := rs2
  , compressed_instr := 1#1 }

private def cImmJ16 (m : BitVec 32) : BitVec 31 :=
  ((m.extractLsb' 12 1 ++ (m.extractLsb' 8 1 ++ (m.extractLsb' 9 2 ++
    (m.extractLsb' 6 1 ++ (m.extractLsb' 7 1 ++ (m.extractLsb' 2 1 ++
      (m.extractLsb' 11 1 ++ m.extractLsb' 3 3))))))).cast (by decide) : BitVec 11).signExtend 31

private theorem exact16_trap {m : BitVec 32} {rd rs1 rs2 : BitVec 5}
    (hc : m.extractLsb' 0 2 ≠ 3#2)
    (hleg : rvcLegal (m.extractLsb' 0 16) = false)
    (hs1 : decodeStage1Eval m = mkS1 0#1 0#1 0#1 0#1 0#1 0#1 0#1 0#1 (cImmJ16 m) rd rs1 rs2) :
    PicoDecodeExact m := by
  have hfence := expand_op_ne_of_compr hc 0x0f#7 rfl
  unfold PicoDecodeExact
  rw [bioDecode16_eq_none_of_none hc (decode16_none_of_illegal hleg), picoDecodeAll_eq_direct, hs1]
  refine ⟨?_, decodeMulKind_of_compr hc⟩
  unfold instrTrapEval picoDecodeDirect mkS1; dsimp only; rw [hfence]; rfl

private theorem exact16_unsup {m : BitVec 32} {ins : Instr} {rd rs1 rs2 : BitVec 5}
    (hc : m.extractLsb' 0 2 ≠ 3#2)
    (hd16 : decode16 .RV32 (m.extractLsb' 0 16) = some ins)
    (hu : isBioSupportedOp ins.op = false)
    (hs1 : decodeStage1Eval m = mkS1 0#1 0#1 0#1 0#1 0#1 0#1 0#1 0#1 (cImmJ16 m) rd rs1 rs2) :
    PicoDecodeExact m := by
  have hfence := expand_op_ne_of_compr hc 0x0f#7 rfl
  unfold PicoDecodeExact
  rw [bioDecode16_eq_none_of_unsup hc hd16 hu, picoDecodeAll_eq_direct, hs1]
  refine ⟨?_, decodeMulKind_of_compr hc⟩
  unfold instrTrapEval picoDecodeDirect mkS1; dsimp only; rw [hfence]; rfl

private theorem exact16_aluImm {m : BitVec 32} {rd5 rs1_5 : BitVec 5} {imm12 : BitVec 12}
    (k : PicoAluImmKind) (f3 : BitVec 3)
    (hkf : (k = .addi ∧ f3 = 0#3) ∨ (k = .andi ∧ f3 = 7#3))
    (hc : m.extractLsb' 0 2 ≠ 3#2)
    (hexp : expandRvc .RV32 (m.extractLsb' 0 16) = some (encI imm12 rs1_5 f3 rd5 opImm))
    (hrvc : rvcDecodedRs (m.extractLsb' 0 16) = (Reg.ofBitVec5 rs1_5, .x0))
    (hs1 : decodeStage1Eval m = mkS1 0#1 0#1 0#1 0#1 0#1 0#1 1#1 0#1 (cImmJ16 m) rd5 rs1_5 0#5)
    (hmq_f3 : (picoExpandRvc m).extractLsb' 12 3 = f3)
    (hmq_imm : (picoExpandRvc m).extractLsb' 20 12 = imm12) :
    PicoDecodeExact m := by
  have hfence := expand_op_ne_of_compr hc 0x0f#7 rfl
  rcases hkf with ⟨hk, hf3⟩ | ⟨hk, hf3⟩ <;> (
    have hd16 : decode16 .RV32 (m.extractLsb' 0 16) =
        some ⟨PicoAluImmKind.toOp k (Reg.ofBitVec5 rd5) (Reg.ofBitVec5 rs1_5)
          (Int64.ofBitVec (imm12.signExtend 64))⟩ := by
      subst hk; subst hf3
      unfold decode16; rw [hexp]; dsimp only [Option.bind]
      unfold decode32 decodeOpImm
      rw [rvOpcode_encI, rvFunct3_encI, rvRd_encI, rvRs1_encI, rvImmI_encI]; rfl
    have hbio : isBioSupportedOp (PicoAluImmKind.toOp k (Reg.ofBitVec5 rd5)
        (Reg.ofBitVec5 rs1_5) (Int64.ofBitVec (imm12.signExtend 64))) = true := by
      subst hk; rfl
    unfold PicoDecodeExact
    rw [bioDecode16_eq_some hc hd16 hbio, picoDecodeAll_eq_direct, hs1]
    refine ⟨?_, PicoOpSpec.aluImm k (Reg.ofBitVec5 rd5) (Reg.ofBitVec5 rs1_5)
      (Int64.ofBitVec (imm12.signExtend 64)) rfl ?_ ?_ ?_ ?_ rfl rfl rfl rfl ?_ ?_ rfl ?_⟩
    · subst hk; subst hf3
      unfold PicoPortsMatch picoRen2 picoEffectiveRd instrTrapEval picoDecodeDirect mkS1
        bioDestReg PicoAluImmKind.toOp
      dsimp only; rw [hrvc, hmq_f3, hfence, bv_ofBitVec5_eq_zero_iff]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (Reg.toBitVec5_ofBitVec5 rd5).symm
    · exact (Reg.toBitVec5_ofBitVec5 rs1_5).symm
    · change BitVec.signExtend 32 ((picoExpandRvc m).extractLsb' 20 12) = _
      rw [hmq_imm, bv_setWidth_signExtend_32_64]
    · subst hk; subst hf3
      unfold instrTrapEval picoDecodeDirect mkS1; dsimp only; rw [hmq_f3, hfence]; rfl
    · subst hk; subst hf3
      unfold picoDecodeDirect mkS1; dsimp only; rw [hmq_f3]; rfl
    · subst hk; subst hf3
      unfold picoDecodeDirect mkS1; dsimp only; rw [hmq_f3]; rfl
    · subst hk; subst hf3
      unfold PicoAluImmFlags picoDecodeDirect mkS1; dsimp only; rw [hmq_f3]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl⟩)

private theorem exact16_lw {m : BitVec 32} {rd5 rs1_5 : BitVec 5} {imm12 : BitVec 12}
    (hc : m.extractLsb' 0 2 ≠ 3#2)
    (hexp : expandRvc .RV32 (m.extractLsb' 0 16) = some (encI imm12 rs1_5 2#3 rd5 opLoad))
    (hrvc : rvcDecodedRs (m.extractLsb' 0 16) = (Reg.ofBitVec5 rs1_5, .x0))
    (hs1 : decodeStage1Eval m = mkS1 0#1 0#1 0#1 0#1 1#1 0#1 0#1 0#1 (cImmJ16 m) rd5 rs1_5 0#5)
    (hmq_f3 : (picoExpandRvc m).extractLsb' 12 3 = 2#3)
    (hmq_imm : (picoExpandRvc m).extractLsb' 20 12 = imm12) :
    PicoDecodeExact m := by
  have hfence := expand_op_ne_of_compr hc 0x0f#7 rfl
  have hd16 : decode16 .RV32 (m.extractLsb' 0 16) =
      some ⟨.LW (Reg.ofBitVec5 rd5)
        { base := Reg.ofBitVec5 rs1_5,
          offset := .int64 (Int64.ofBitVec (imm12.signExtend 64)) }⟩ := by
    unfold decode16; rw [hexp]; dsimp only [Option.bind]
    unfold decode32 decodeLoad
    rw [rvOpcode_encI, rvFunct3_encI, rvRd_encI, rvRs1_encI, rvImmI_encI]; rfl
  unfold PicoDecodeExact
  rw [bioDecode16_eq_some hc hd16 rfl, picoDecodeAll_eq_direct, hs1]
  refine ⟨?_, PicoOpSpec.load .lw (Reg.ofBitVec5 rd5) (Reg.ofBitVec5 rs1_5)
    (Int64.ofBitVec (imm12.signExtend 64)) rfl ?_ ?_ ?_ ?_ rfl rfl rfl rfl ?_⟩
  · unfold PicoPortsMatch picoRen2 picoEffectiveRd instrTrapEval picoDecodeDirect mkS1 bioDestReg
    dsimp only; rw [hrvc, hmq_f3, hfence, bv_ofBitVec5_eq_zero_iff]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact (Reg.toBitVec5_ofBitVec5 rd5).symm
  · exact (Reg.toBitVec5_ofBitVec5 rs1_5).symm
  · change BitVec.signExtend 32 ((picoExpandRvc m).extractLsb' 20 12) = _
    rw [hmq_imm, bv_setWidth_signExtend_32_64]
  · unfold instrTrapEval picoDecodeDirect mkS1; dsimp only; rw [hmq_f3, hfence]; rfl
  · unfold PicoLoadFlags picoDecodeDirect mkS1; dsimp only; rw [hmq_f3]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem exact16_sw {m : BitVec 32} {rs1_5 rs2_5 : BitVec 5} {imm12 : BitVec 12}
    (hc : m.extractLsb' 0 2 ≠ 3#2)
    (hexp : expandRvc .RV32 (m.extractLsb' 0 16) = some (encS imm12 rs2_5 rs1_5 2#3 opStore))
    (hrvc : rvcDecodedRs (m.extractLsb' 0 16) = (Reg.ofBitVec5 rs1_5, Reg.ofBitVec5 rs2_5))
    (hs1 : decodeStage1Eval m = mkS1 0#1 0#1 0#1 0#1 0#1 1#1 0#1 0#1 (cImmJ16 m) 0#5 rs1_5 rs2_5)
    (hmq_f3 : (picoExpandRvc m).extractLsb' 12 3 = 2#3)
    (hmq_imm : (((picoExpandRvc m).extractLsb' 25 7 ++ (picoExpandRvc m).extractLsb' 7 5).cast
        (by decide) : BitVec 12) = imm12) :
    PicoDecodeExact m := by
  have hfence := expand_op_ne_of_compr hc 0x0f#7 rfl
  have hd16 : decode16 .RV32 (m.extractLsb' 0 16) =
      some ⟨.SW (Reg.ofBitVec5 rs2_5)
        { base := Reg.ofBitVec5 rs1_5,
          offset := .int64 (Int64.ofBitVec (imm12.signExtend 64)) }⟩ := by
    unfold decode16; rw [hexp]; dsimp only [Option.bind]
    unfold decode32 decodeStore
    rw [rvOpcode_encS, rvFunct3_encS, rvRs1_encS, rvRs2_encS, rvImmS_encS]; rfl
  unfold PicoDecodeExact
  rw [bioDecode16_eq_some hc hd16 rfl, picoDecodeAll_eq_direct, hs1]
  refine ⟨?_, PicoOpSpec.store .sw (Reg.ofBitVec5 rs1_5) (Reg.ofBitVec5 rs2_5)
    (Int64.ofBitVec (imm12.signExtend 64)) rfl ?_ ?_ ?_ ?_ rfl rfl rfl rfl rfl rfl rfl ?_⟩
  · unfold PicoPortsMatch picoRen2 picoEffectiveRd instrTrapEval picoDecodeDirect mkS1
    dsimp only; rw [hrvc, hmq_f3, hfence]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact (Reg.toBitVec5_ofBitVec5 rs1_5).symm
  · exact (Reg.toBitVec5_ofBitVec5 rs2_5).symm
  · change BitVec.signExtend 32
      ((((picoExpandRvc m).extractLsb' 25 7 ++ (picoExpandRvc m).extractLsb' 7 5).cast
        (by decide) : BitVec 12)) = _
    rw [hmq_imm, bv_setWidth_signExtend_32_64]
  · unfold instrTrapEval picoDecodeDirect mkS1; dsimp only; rw [hmq_f3, hfence]; rfl
  · unfold PicoStoreFlags picoDecodeDirect mkS1; dsimp only; rw [hmq_f3]
    exact ⟨rfl, rfl, rfl⟩

private theorem exact16_shiftImm {m : BitVec 32} {rd5 sh5 : BitVec 5}
    (k : PicoShiftImmKind) (f3 : BitVec 3) (f7 : BitVec 7)
    (hkf : (k = .slli ∧ f3 = 1#3 ∧ f7 = 0#7) ∨ (k = .srli ∧ f3 = 5#3 ∧ f7 = 0#7) ∨
      (k = .srai ∧ f3 = 5#3 ∧ f7 = 0x20#7))
    (hc : m.extractLsb' 0 2 ≠ 3#2)
    (hexp : expandRvc .RV32 (m.extractLsb' 0 16) = some (encI (f7 ++ sh5) rd5 f3 rd5 opImm))
    (hrvc : rvcDecodedRs (m.extractLsb' 0 16) = (Reg.ofBitVec5 rd5, Reg.ofBitVec5 sh5))
    (hs1 : decodeStage1Eval m = mkS1 0#1 0#1 0#1 0#1 0#1 0#1 1#1 0#1 (cImmJ16 m) rd5 rd5 sh5)
    (hmq_f3 : (picoExpandRvc m).extractLsb' 12 3 = f3)
    (hmq_f7 : (picoExpandRvc m).extractLsb' 25 7 = f7) :
    PicoDecodeExact m := by
  have hfence := expand_op_ne_of_compr hc 0x0f#7 rfl
  rcases hkf with ⟨hk, hf3, hf7⟩ | ⟨hk, hf3, hf7⟩ | ⟨hk, hf3, hf7⟩ <;> (
    have hd16 : decode16 .RV32 (m.extractLsb' 0 16) =
        some ⟨PicoShiftImmKind.toOp k (Reg.ofBitVec5 rd5) (Reg.ofBitVec5 rd5) sh5.toNat⟩ := by
      subst hk; subst hf3; subst hf7
      unfold decode16; rw [hexp]; dsimp only [Option.bind]
      unfold decode32 decodeOpImm
      rw [rvOpcode_encI, rvFunct3_encI, rvRd_encI, rvRs1_encI, rvFunct7_encI_sh,
        rvSh5_encI_sh]; rfl
    have hbio : isBioSupportedOp (PicoShiftImmKind.toOp k (Reg.ofBitVec5 rd5)
        (Reg.ofBitVec5 rd5) sh5.toNat) = true := by
      subst hk; rfl
    unfold PicoDecodeExact
    rw [bioDecode16_eq_some hc hd16 hbio, picoDecodeAll_eq_direct, hs1]
    refine ⟨?_, PicoOpSpec.shiftImm k (Reg.ofBitVec5 rd5) (Reg.ofBitVec5 rd5) sh5
      rfl ?_ ?_ rfl ?_ rfl rfl rfl rfl ?_ ?_ rfl ?_⟩
    · subst hk; subst hf3; subst hf7
      unfold PicoPortsMatch picoRen2 picoEffectiveRd instrTrapEval picoDecodeDirect mkS1
        bioDestReg PicoShiftImmKind.toOp
      dsimp only; rw [hrvc, hmq_f3, hmq_f7, hfence, bv_ofBitVec5_eq_zero_iff]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (Reg.toBitVec5_ofBitVec5 rd5).symm
    · exact (Reg.toBitVec5_ofBitVec5 rd5).symm
    · subst hk; subst hf3; subst hf7
      unfold instrTrapEval picoDecodeDirect mkS1; dsimp only; rw [hmq_f3, hmq_f7, hfence]; rfl
    · subst hk; subst hf3; subst hf7
      unfold picoDecodeDirect mkS1; dsimp only; rw [hmq_f3]; rfl
    · subst hk; subst hf3; subst hf7
      unfold picoDecodeDirect mkS1; dsimp only; rw [hmq_f3, hmq_f7]; rfl
    · subst hk; subst hf3; subst hf7
      unfold PicoShiftImmFlags picoDecodeDirect mkS1; dsimp only; rw [hmq_f3, hmq_f7]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

private theorem exact16_aluReg {m : BitVec 32} {rd5 rs1_5 rs2_5 : BitVec 5}
    (k : PicoAluRegKind) (f3 : BitVec 3) (f7 : BitVec 7)
    (hkf : (k = .add ∧ f3 = 0#3 ∧ f7 = 0#7) ∨ (k = .sub ∧ f3 = 0#3 ∧ f7 = 0x20#7) ∨
      (k = .xor ∧ f3 = 4#3 ∧ f7 = 0#7) ∨ (k = .or ∧ f3 = 6#3 ∧ f7 = 0#7) ∨
      (k = .and ∧ f3 = 7#3 ∧ f7 = 0#7))
    (hc : m.extractLsb' 0 2 ≠ 3#2)
    (hexp : expandRvc .RV32 (m.extractLsb' 0 16) = some (encR f7 rs2_5 rs1_5 f3 rd5 opReg))
    (hrvc : rvcDecodedRs (m.extractLsb' 0 16) = (Reg.ofBitVec5 rs1_5, Reg.ofBitVec5 rs2_5))
    (hs1 : decodeStage1Eval m = mkS1 0#1 0#1 0#1 0#1 0#1 0#1 0#1 1#1 (cImmJ16 m) rd5 rs1_5 rs2_5)
    (hmq_f3 : (picoExpandRvc m).extractLsb' 12 3 = f3)
    (hmq_f7 : (picoExpandRvc m).extractLsb' 25 7 = f7) :
    PicoDecodeExact m := by
  have hfence := expand_op_ne_of_compr hc 0x0f#7 rfl
  rcases hkf with ⟨hk, hf3, hf7⟩ | ⟨hk, hf3, hf7⟩ | ⟨hk, hf3, hf7⟩ | ⟨hk, hf3, hf7⟩ |
      ⟨hk, hf3, hf7⟩ <;> (
    have hd16 : decode16 .RV32 (m.extractLsb' 0 16) =
        some ⟨PicoAluRegKind.toOp k (Reg.ofBitVec5 rd5) (Reg.ofBitVec5 rs1_5)
          (Reg.ofBitVec5 rs2_5)⟩ := by
      subst hk; subst hf3; subst hf7
      unfold decode16; rw [hexp]; dsimp only [Option.bind]
      unfold decode32 decodeOpReg
      rw [rvOpcode_encR, rvFunct7_encR, rvFunct3_encR, rvRd_encR, rvRs1_encR, rvRs2_encR]; rfl
    have hbio : isBioSupportedOp (PicoAluRegKind.toOp k (Reg.ofBitVec5 rd5)
        (Reg.ofBitVec5 rs1_5) (Reg.ofBitVec5 rs2_5)) = true := by
      subst hk; rfl
    unfold PicoDecodeExact
    rw [bioDecode16_eq_some hc hd16 hbio, picoDecodeAll_eq_direct, hs1]
    refine ⟨?_, PicoOpSpec.aluReg k (Reg.ofBitVec5 rd5) (Reg.ofBitVec5 rs1_5) (Reg.ofBitVec5 rs2_5)
      rfl ?_ ?_ ?_ ?_ rfl rfl rfl rfl rfl rfl rfl rfl ?_⟩
    · subst hk; subst hf3; subst hf7
      unfold PicoPortsMatch picoRen2 picoEffectiveRd instrTrapEval picoDecodeDirect mkS1
        bioDestReg PicoAluRegKind.toOp
      dsimp only; rw [hrvc, hmq_f3, hmq_f7, hfence, bv_ofBitVec5_eq_zero_iff]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (Reg.toBitVec5_ofBitVec5 rd5).symm
    · exact (Reg.toBitVec5_ofBitVec5 rs1_5).symm
    · exact (Reg.toBitVec5_ofBitVec5 rs2_5).symm
    · subst hk; subst hf3; subst hf7
      unfold instrTrapEval picoDecodeDirect mkS1; dsimp only; rw [hmq_f3, hmq_f7, hfence]; rfl
    · subst hk; subst hf3; subst hf7
      unfold PicoAluRegFlags picoDecodeDirect mkS1; dsimp only; rw [hmq_f3, hmq_f7]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl⟩)

private theorem exact16_jal {m : BitVec 32} {rd5 : BitVec 5}
    (hc : m.extractLsb' 0 2 ≠ 3#2)
    (hexp : expandRvc .RV32 (m.extractLsb' 0 16) =
      some (encJ (BitVec.signExtend 21
        (m.extractLsb' 12 1 ++ (m.extractLsb' 8 1 ++ (m.extractLsb' 9 2 ++
          (m.extractLsb' 6 1 ++ (m.extractLsb' 7 1 ++ (m.extractLsb' 2 1 ++
            (m.extractLsb' 11 1 ++ (m.extractLsb' 3 3 ++ 0#1))))))))) rd5))
    (hrvc : rvcDecodedRs (m.extractLsb' 0 16) = (.x0, .x0))
    (hs1 : decodeStage1Eval m = mkS1 0#1 1#1 0#1 0#1 0#1 0#1 0#1 0#1 (cImmJ16 m) rd5 0#5 0#5) :
    PicoDecodeExact m := by
  let jImm21 : BitVec 21 := BitVec.signExtend 21
    (m.extractLsb' 12 1 ++ (m.extractLsb' 8 1 ++ (m.extractLsb' 9 2 ++
      (m.extractLsb' 6 1 ++ (m.extractLsb' 7 1 ++ (m.extractLsb' 2 1 ++
        (m.extractLsb' 11 1 ++ (m.extractLsb' 3 3 ++ 0#1))))))))
  have h0 : jImm21.getLsbD 0 = false := by
    dsimp only [jImm21]; rw [bv_c_jal_raw_eq m]; exact bv_sext_lsb0_of_app0 _ (by decide)
  have hd16 : decode16 .RV32 (m.extractLsb' 0 16) =
      some ⟨.JAL (Reg.ofBitVec5 rd5) (.int64 (Int64.ofBitVec (jImm21.signExtend 64)))⟩ := by
    unfold decode16; rw [hexp]; dsimp only [Option.bind]
    unfold decode32; rw [rvOpcode_encJ, rvRd_encJ, rvImmJ_encJ jImm21 rd5 h0]; rfl
  unfold PicoDecodeExact
  rw [bioDecode16_eq_some hc hd16 rfl, picoDecodeAll_eq_direct, hs1]
  refine ⟨?_, PicoOpSpec.jal (Reg.ofBitVec5 rd5) (Int64.ofBitVec (jImm21.signExtend 64)) rfl
    (Reg.toBitVec5_ofBitVec5 rd5).symm ?_ rfl⟩
  · unfold PicoPortsMatch picoRen2 picoEffectiveRd instrTrapEval picoDecodeDirect mkS1 bioDestReg
    dsimp only; rw [hrvc, bv_ofBitVec5_eq_zero_iff]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact bv_c_jal_imm_eq m

private theorem exact16_jalr {m : BitVec 32} {rd5 rs1_5 : BitVec 5}
    (hc : m.extractLsb' 0 2 ≠ 3#2)
    (hexp : expandRvc .RV32 (m.extractLsb' 0 16) = some (encI 0#12 rs1_5 0#3 rd5 opJalr))
    (hrvc : rvcDecodedRs (m.extractLsb' 0 16) = (Reg.ofBitVec5 rs1_5, .x0))
    (hs1 : decodeStage1Eval m = mkS1 0#1 0#1 1#1 0#1 0#1 0#1 0#1 0#1 (cImmJ16 m) rd5 rs1_5 0#5)
    (hmq_imm : (picoExpandRvc m).extractLsb' 20 12 = 0#12) :
    PicoDecodeExact m := by
  have hd16 : decode16 .RV32 (m.extractLsb' 0 16) =
      some ⟨.JALR (Reg.ofBitVec5 rd5) (Reg.ofBitVec5 rs1_5) (.int64 0)⟩ := by
    unfold decode16; rw [hexp]; dsimp only [Option.bind]
    unfold decode32; rw [rvOpcode_encI, rvFunct3_encI, rvRd_encI, rvRs1_encI, rvImmI_encI]; rfl
  unfold PicoDecodeExact
  rw [bioDecode16_eq_some hc hd16 rfl, picoDecodeAll_eq_direct, hs1]
  refine ⟨?_, PicoOpSpec.jalr (Reg.ofBitVec5 rd5) (Reg.ofBitVec5 rs1_5) 0 rfl
    (Reg.toBitVec5_ofBitVec5 rd5).symm (Reg.toBitVec5_ofBitVec5 rs1_5).symm ?_
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩
  · unfold PicoPortsMatch picoRen2 picoEffectiveRd instrTrapEval picoDecodeDirect mkS1 bioDestReg
    dsimp only; rw [hrvc, bv_ofBitVec5_eq_zero_iff]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · change BitVec.signExtend 32 ((picoExpandRvc m).extractLsb' 20 12) = _
    rw [hmq_imm]; rfl

private theorem exact16_lui {m : BitVec 32} {rd5 : BitVec 5} {u20 : BitVec 20}
    (hc : m.extractLsb' 0 2 ≠ 3#2)
    (hexp : expandRvc .RV32 (m.extractLsb' 0 16) = some (encU u20 rd5 opLui))
    (hrvc : rvcDecodedRs (m.extractLsb' 0 16) = (.x0, .x0))
    (hs1 : decodeStage1Eval m = mkS1 1#1 0#1 0#1 0#1 0#1 0#1 0#1 0#1 (cImmJ16 m) rd5 0#5 0#5)
    (hmq_hi : (picoExpandRvc m).extractLsb' 12 20 = u20) :
    PicoDecodeExact m := by
  have hd16 : decode16 .RV32 (m.extractLsb' 0 16) =
      some ⟨.LUI (Reg.ofBitVec5 rd5) (.int64 (Int64.ofNat u20.toNat))⟩ := by
    unfold decode16; rw [hexp]; dsimp only [Option.bind]
    unfold decode32; rw [rvOpcode_encU, rvRd_encU, rvImmU_encU]; rfl
  unfold PicoDecodeExact
  rw [bioDecode16_eq_some hc hd16 rfl, picoDecodeAll_eq_direct, hs1]
  refine ⟨?_, PicoOpSpec.lui (Reg.ofBitVec5 rd5) (Int64.ofNat u20.toNat) rfl
    (Reg.toBitVec5_ofBitVec5 rd5).symm ?_ rfl rfl rfl rfl rfl rfl rfl rfl⟩
  · unfold PicoPortsMatch picoRen2 picoEffectiveRd instrTrapEval picoDecodeDirect mkS1 bioDestReg
    dsimp only; rw [hrvc, bv_ofBitVec5_eq_zero_iff]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · change (((picoExpandRvc m).extractLsb' 12 20 ++ 0#12).cast (by decide) : BitVec 32) = _
    rw [hmq_hi, BitVec.cast_eq]
    exact (bv_immU_shift12 u20).symm

private theorem exact16_branch {m : BitVec 32} {rs1_5 : BitVec 5}
    (k : PicoBranchKind) (f3 : BitVec 3)
    (hkf : (k = .beq ∧ f3 = 0#3) ∨ (k = .bne ∧ f3 = 1#3))
    (hc : m.extractLsb' 0 2 ≠ 3#2)
    (hexp : expandRvc .RV32 (m.extractLsb' 0 16) =
      some (encB (BitVec.signExtend 13
        (m.extractLsb' 12 1 ++ (m.extractLsb' 5 2 ++ (m.extractLsb' 2 1 ++
          (m.extractLsb' 10 2 ++ (m.extractLsb' 3 2 ++ 0#1)))))) 0#5 rs1_5 f3))
    (hrvc : rvcDecodedRs (m.extractLsb' 0 16) = (Reg.ofBitVec5 rs1_5, .x0))
    (hs1 : decodeStage1Eval m = mkS1 0#1 0#1 0#1 1#1 0#1 0#1 0#1 0#1 (cImmJ16 m) 0#5 rs1_5 0#5)
    (hmq : picoExpandRvc m =
      let cb12 : BitVec 12 :=
        ((m.extractLsb' 12 1 ++ (m.extractLsb' 5 2 ++ (m.extractLsb' 2 1 ++
          (m.extractLsb' 10 2 ++ m.extractLsb' 3 2)))).cast (by decide) : BitVec 8).signExtend 12
      (cb12.extractLsb' 11 1 ++ (cb12.extractLsb' 4 6 ++ (m.extractLsb' 15 10 ++
        (f3 ++ (cb12.extractLsb' 0 4 ++ (cb12.extractLsb' 10 1 ++ m.extractLsb' 0 7)))))).cast
        (by decide)) :
    PicoDecodeExact m := by
  have hfence := expand_op_ne_of_compr hc 0x0f#7 rfl
  let bImm13 : BitVec 13 := BitVec.signExtend 13
    (m.extractLsb' 12 1 ++ (m.extractLsb' 5 2 ++ (m.extractLsb' 2 1 ++
      (m.extractLsb' 10 2 ++ (m.extractLsb' 3 2 ++ 0#1)))))
  have h0 : bImm13.getLsbD 0 = false := by
    dsimp only [bImm13]; rw [bv_c_br_raw_eq m]; exact bv_sext_lsb0_of_app0 _ (by decide)
  let cb12 : BitVec 12 :=
    ((m.extractLsb' 12 1 ++ (m.extractLsb' 5 2 ++ (m.extractLsb' 2 1 ++
      (m.extractLsb' 10 2 ++ m.extractLsb' 3 2)))).cast (by decide) : BitVec 8).signExtend 12
  have hmq_f3 : (picoExpandRvc m).extractLsb' 12 3 = f3 := by
    rw [hmq, BitVec.cast_eq, extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide),
      extract_append_lt _ _ (by decide), extract_append_hi]
  have hmq_31 : (picoExpandRvc m).extractLsb' 31 1 = cb12.extractLsb' 11 1 := by
    rw [hmq, BitVec.cast_eq, extract_append_hi]
  have hmq_7 : (picoExpandRvc m).extractLsb' 7 1 = cb12.extractLsb' 10 1 := by
    rw [hmq, BitVec.cast_eq, extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide),
      extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide),
      extract_append_lt _ _ (by decide), extract_append_hi]
  have hmq_25 : (picoExpandRvc m).extractLsb' 25 6 = cb12.extractLsb' 4 6 := by
    rw [hmq, BitVec.cast_eq, extract_append_lt _ _ (by decide), extract_append_hi]
  have hmq_8 : (picoExpandRvc m).extractLsb' 8 4 = cb12.extractLsb' 0 4 := by
    rw [hmq, BitVec.cast_eq, extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide),
      extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide), extract_append_hi]
  rcases hkf with ⟨hk, hf3⟩ | ⟨hk, hf3⟩ <;> (
    have hd16 : decode16 .RV32 (m.extractLsb' 0 16) =
        some ⟨PicoBranchKind.toOp k (Reg.ofBitVec5 rs1_5) .x0
          (Int64.ofBitVec (bImm13.signExtend 64))⟩ := by
      subst hk; subst hf3
      unfold decode16; rw [hexp]; dsimp only [Option.bind]
      unfold decode32 decodeBranch
      rw [rvOpcode_encB, rvFunct3_encB, rvRs1_encB, rvRs2_encB,
        rvImmB_encB bImm13 0#5 rs1_5 _ h0]; rfl
    have hbio : isBioSupportedOp (PicoBranchKind.toOp k (Reg.ofBitVec5 rs1_5) .x0
        (Int64.ofBitVec (bImm13.signExtend 64))) = true := by
      subst hk; rfl
    unfold PicoDecodeExact
    rw [bioDecode16_eq_some hc hd16 hbio, picoDecodeAll_eq_direct, hs1]
    refine ⟨?_, PicoOpSpec.branch k (Reg.ofBitVec5 rs1_5) .x0
      (Int64.ofBitVec (bImm13.signExtend 64)) rfl (Reg.toBitVec5_ofBitVec5 rs1_5).symm rfl ?_ ?_
      rfl rfl rfl rfl rfl rfl rfl rfl ?_⟩
    · subst hk; subst hf3
      unfold PicoPortsMatch picoRen2 picoEffectiveRd instrTrapEval picoDecodeDirect mkS1
      dsimp only; rw [hrvc, hmq_f3, hfence]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · change BitVec.signExtend 32
        ((((picoExpandRvc m).extractLsb' 31 1 ++ ((picoExpandRvc m).extractLsb' 7 1 ++
          ((picoExpandRvc m).extractLsb' 25 6 ++
            ((picoExpandRvc m).extractLsb' 8 4 ++ 0#1)))).cast (by decide) : BitVec 13)) = _
      rw [hmq_31, hmq_7, hmq_25, hmq_8]
      exact bv_c_br_imm_eq m
    · subst hk; subst hf3
      unfold instrTrapEval picoDecodeDirect mkS1; dsimp only; rw [hmq_f3, hfence]; rfl
    · subst hk; subst hf3
      unfold PicoBranchFlags picoDecodeDirect mkS1; dsimp only; rw [hmq_f3]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

/-! ## 4. Quadrant 0 (`m[1:0] = 0#2`): `C.ADDI4SPN`, `C.LW`, `C.SW` -/

private theorem picoExpandRvc_q0 {m : BitVec 32} (hq : m.extractLsb' 0 2 = 0#2) :
    picoExpandRvc m =
      let f3 := m.extractLsb' 13 3
      let addi4Imm : BitVec 12 :=
        (0#2 ++ (m.extractLsb' 7 4 ++ (m.extractLsb' 11 2 ++
          (m.extractLsb' 5 1 ++ (m.extractLsb' 6 1 ++ 0#2))))).cast (by decide)
      let lswImm : BitVec 12 :=
        (0#5 ++ (m.extractLsb' 5 1 ++ (m.extractLsb' 10 3 ++
          (m.extractLsb' 6 1 ++ 0#2)))).cast (by decide)
      if f3 == 0#3 then
        (addi4Imm ++ (m.extractLsb' 15 5 ++ (0#3 ++ m.extractLsb' 0 12))).cast (by decide)
      else if f3 == 2#3 then
        (lswImm ++ (m.extractLsb' 15 5 ++ (2#3 ++ m.extractLsb' 0 12))).cast (by decide)
      else if f3 == 6#3 then
        (lswImm.extractLsb' 5 7 ++ (m.extractLsb' 15 10 ++
          (2#3 ++ (lswImm.extractLsb' 0 5 ++ m.extractLsb' 0 7)))).cast (by decide)
      else m := by
  dsimp only [picoExpandRvc, expandRvcMemEval]; rw [ite_doExpand, ite_self, hq]; rfl

private theorem picoExpandRvc_q1 {m : BitVec 32} (hq : m.extractLsb' 0 2 = 1#2) :
    picoExpandRvc m =
      let f3 := m.extractLsb' 13 3
      let ciImm : BitVec 12 := (m.extractLsb' 12 1 ++ m.extractLsb' 2 5).signExtend 12
      let addi16Imm : BitVec 12 :=
        ((m.extractLsb' 12 1 ++ (m.extractLsb' 3 2 ++ (m.extractLsb' 5 1 ++
          (m.extractLsb' 2 1 ++ (m.extractLsb' 6 1 ++ 0#4))))).cast (by decide) :
            BitVec 10).signExtend 12
      let cluiImm : BitVec 20 := (m.extractLsb' 12 1 ++ m.extractLsb' 2 5).signExtend 20
      let cbImm12 : BitVec 12 :=
        ((m.extractLsb' 12 1 ++ (m.extractLsb' 5 2 ++ (m.extractLsb' 2 1 ++
          (m.extractLsb' 10 2 ++ m.extractLsb' 3 2)))).cast (by decide) : BitVec 8).signExtend 12
      let q1AluF3 : BitVec 3 :=
        if m.extractLsb' 5 2 == 0#2 then 0#3
        else if m.extractLsb' 5 2 == 1#2 then 4#3
        else if m.extractLsb' 5 2 == 2#2 then 6#3
        else 7#3
      let q1AluF7 : BitVec 7 := if m.extractLsb' 5 2 == 0#2 then 0x20#7 else 0#7
      let q1F34 : BitVec 32 :=
        if m.extractLsb' 10 2 == 0#2 then
          (0#7 ++ (m.extractLsb' 15 10 ++ (5#3 ++ m.extractLsb' 0 12))).cast (by decide)
        else if m.extractLsb' 10 2 == 1#2 then
          (0x20#7 ++ (m.extractLsb' 15 10 ++ (5#3 ++ m.extractLsb' 0 12))).cast (by decide)
        else if m.extractLsb' 10 2 == 2#2 then
          (ciImm ++ (m.extractLsb' 15 5 ++ (7#3 ++ m.extractLsb' 0 12))).cast (by decide)
        else if m.extractLsb' 10 3 == 3#3 then
          (q1AluF7 ++ (m.extractLsb' 15 10 ++ (q1AluF3 ++ m.extractLsb' 0 12))).cast (by decide)
        else m
      let q1BrF3 : BitVec 3 := if f3 == 6#3 then 0#3 else 1#3
      let q1Br : BitVec 32 :=
        (cbImm12.extractLsb' 11 1 ++ (cbImm12.extractLsb' 4 6 ++ (m.extractLsb' 15 10 ++
          (q1BrF3 ++ (cbImm12.extractLsb' 0 4 ++ (cbImm12.extractLsb' 10 1 ++
            m.extractLsb' 0 7)))))).cast (by decide)
      if (f3 == 0#3) || (f3 == 2#3) then
        (ciImm ++ (m.extractLsb' 15 5 ++ (0#3 ++ m.extractLsb' 0 12))).cast (by decide)
      else if f3 == 3#3 then
        if m.extractLsb' 7 5 == 2#5 then
          (addi16Imm ++ (m.extractLsb' 15 5 ++ (0#3 ++ m.extractLsb' 0 12))).cast (by decide)
        else
          (cluiImm ++ m.extractLsb' 0 12).cast (by decide)
      else if f3 == 4#3 then q1F34
      else if (f3 == 6#3) || (f3 == 7#3) then q1Br
      else m := by
  dsimp only [picoExpandRvc, expandRvcMemEval]; rw [ite_doExpand, ite_self, hq]; rfl

private theorem picoExpandRvc_q1_f34 {m : BitVec 32} (hq : m.extractLsb' 0 2 = 1#2)
    (hf : m.extractLsb' 13 3 = 4#3) :
    picoExpandRvc m =
      let ciImm : BitVec 12 := (m.extractLsb' 12 1 ++ m.extractLsb' 2 5).signExtend 12
      let q1AluF3 : BitVec 3 :=
        if m.extractLsb' 5 2 == 0#2 then 0#3
        else if m.extractLsb' 5 2 == 1#2 then 4#3
        else if m.extractLsb' 5 2 == 2#2 then 6#3
        else 7#3
      let q1AluF7 : BitVec 7 := if m.extractLsb' 5 2 == 0#2 then 0x20#7 else 0#7
      if m.extractLsb' 10 2 == 0#2 then
        (0#7 ++ (m.extractLsb' 15 10 ++ (5#3 ++ m.extractLsb' 0 12))).cast (by decide)
      else if m.extractLsb' 10 2 == 1#2 then
        (0x20#7 ++ (m.extractLsb' 15 10 ++ (5#3 ++ m.extractLsb' 0 12))).cast (by decide)
      else if m.extractLsb' 10 2 == 2#2 then
        (ciImm ++ (m.extractLsb' 15 5 ++ (7#3 ++ m.extractLsb' 0 12))).cast (by decide)
      else if m.extractLsb' 10 3 == 3#3 then
        (q1AluF7 ++ (m.extractLsb' 15 10 ++ (q1AluF3 ++ m.extractLsb' 0 12))).cast (by decide)
      else m := by
  rw [picoExpandRvc_q1 hq]; dsimp only; rw [hf]; rfl

private theorem picoExpandRvc_q2 {m : BitVec 32} (hq : m.extractLsb' 0 2 = 2#2) :
    picoExpandRvc m =
      let f3 := m.extractLsb' 13 3
      let lwspImm : BitVec 12 :=
        (0#4 ++ (m.extractLsb' 2 2 ++ (m.extractLsb' 12 1 ++
          (m.extractLsb' 4 3 ++ 0#2)))).cast (by decide)
      let swspImm : BitVec 12 :=
        (0#4 ++ (m.extractLsb' 7 2 ++ (m.extractLsb' 9 4 ++ 0#2))).cast (by decide)
      let m12 := m.extractLsb' 12 1 != 0#1
      let rdZ := m.extractLsb' 7 5 == 0#5
      let rs2Z := m.extractLsb' 2 5 == 0#5
      let q2F34 : BitVec 32 :=
        if !m12 && rs2Z then
          (0#12 ++ (m.extractLsb' 15 5 ++ (0#3 ++ m.extractLsb' 0 12))).cast (by decide)
        else if !m12 && !rs2Z then
          (0#7 ++ (m.extractLsb' 15 10 ++ (0#3 ++ m.extractLsb' 0 12))).cast (by decide)
        else if m12 && !rdZ && rs2Z then
          (0#12 ++ (m.extractLsb' 15 5 ++ (0#3 ++ m.extractLsb' 0 12))).cast (by decide)
        else if m12 && !rs2Z then
          (0#7 ++ (m.extractLsb' 15 10 ++ (0#3 ++ m.extractLsb' 0 12))).cast (by decide)
        else m
      if f3 == 0#3 then
        (0#7 ++ (m.extractLsb' 15 10 ++ (1#3 ++ m.extractLsb' 0 12))).cast (by decide)
      else if f3 == 2#3 then
        (lwspImm ++ (m.extractLsb' 15 5 ++ (2#3 ++ m.extractLsb' 0 12))).cast (by decide)
      else if f3 == 4#3 then q2F34
      else if f3 == 6#3 then
        (swspImm.extractLsb' 5 7 ++ (m.extractLsb' 15 10 ++
          (2#3 ++ (swspImm.extractLsb' 0 5 ++ m.extractLsb' 0 7)))).cast (by decide)
      else m := by
  dsimp only [picoExpandRvc, expandRvcMemEval]; rw [ite_doExpand, ite_self, hq]; rfl

private theorem picoExpandRvc_q2_f34 {m : BitVec 32} (hq : m.extractLsb' 0 2 = 2#2)
    (hf : m.extractLsb' 13 3 = 4#3) :
    picoExpandRvc m =
      let m12 := m.extractLsb' 12 1 != 0#1
      let rdZ := m.extractLsb' 7 5 == 0#5
      let rs2Z := m.extractLsb' 2 5 == 0#5
      if !m12 && rs2Z then
        (0#12 ++ (m.extractLsb' 15 5 ++ (0#3 ++ m.extractLsb' 0 12))).cast (by decide)
      else if !m12 && !rs2Z then
        (0#7 ++ (m.extractLsb' 15 10 ++ (0#3 ++ m.extractLsb' 0 12))).cast (by decide)
      else if m12 && !rdZ && rs2Z then
        (0#12 ++ (m.extractLsb' 15 5 ++ (0#3 ++ m.extractLsb' 0 12))).cast (by decide)
      else if m12 && !rs2Z then
        (0#7 ++ (m.extractLsb' 15 10 ++ (0#3 ++ m.extractLsb' 0 12))).cast (by decide)
      else m := by
  rw [picoExpandRvc_q2 hq]; dsimp only; rw [hf]; rfl

private theorem picoDecode16_q0 {m : BitVec 32} (hq : m.extractLsb' 0 2 = 0#2) :
    PicoDecodeExact m := by
  have hc : m.extractLsb' 0 2 ≠ 3#2 := by rw [hq]; decide
  rcases QuartzSimp.bv3_cases (m.extractLsb' 13 3) with
    hf | hf | hf | hf | hf | hf | hf | hf
  · -- f3 = 0: C.ADDI4SPN
    by_cases hnz : m.extractLsb' 5 8 = 0#8
    · exact exact16_trap hc
        (by unfold rvcLegal; rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide),
              lo16_sub m 5 8 (by decide), hq, hf, hnz]; rfl)
        (by dsimp only [decodeStage1Eval, mkS1, cImmJ16]; rw [hq, hf, hnz]; rfl)
    · have hbnz : (m.extractLsb' 5 8 != 0#8) = true := by
        unfold bne; rw [beq_false_of_ne hnz]; rfl
      let imm12 : BitVec 12 :=
        0#2 ++ (m.extractLsb' 7 4 ++ (m.extractLsb' 11 2 ++
          (m.extractLsb' 5 1 ++ (m.extractLsb' 6 1 ++ 0#2))))
      let r2p : BitVec 5 := 1#2 ++ m.extractLsb' 2 3
      have hmq : picoExpandRvc m =
          (imm12 ++ (m.extractLsb' 15 5 ++ (0#3 ++ m.extractLsb' 0 12))).cast (by decide) := by
        rw [picoExpandRvc_q0 hq]; dsimp only; rw [hf]; rfl
      exact exact16_aluImm .addi 0#3 (Or.inl ⟨rfl, rfl⟩) hc
        (by unfold expandRvc rvcLegal
            rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide),
              lo16_sub m 5 8 (by decide), lo16_sub m 7 4 (by decide), lo16_sub m 11 2 (by decide),
              lo16_sub m 5 1 (by decide), lo16_sub m 6 1 (by decide), lo16_sub m 2 3 (by decide),
              hq, hf, hbnz]; rfl)
        (by unfold rvcDecodedRs
            rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide), hq, hf]; rfl)
        (by dsimp only [decodeStage1Eval, mkS1, cImmJ16]; rw [hq, hf, hbnz]; rfl)
        (by rw [hmq]; exact extract_cI_f3 _ _ _ _)
        (by rw [hmq]; exact extract_cI_imm _ _ _ _)
  · exact exact16_trap hc
      (by unfold rvcLegal; rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide),
            hq, hf]; rfl)
      (by dsimp only [decodeStage1Eval, mkS1, cImmJ16]; rw [hq, hf]; rfl)
  · -- f3 = 2: C.LW
    let imm12 : BitVec 12 :=
      0#5 ++ (m.extractLsb' 5 1 ++ (m.extractLsb' 10 3 ++ (m.extractLsb' 6 1 ++ 0#2)))
    let r1p : BitVec 5 := 1#2 ++ m.extractLsb' 7 3
    let r2p : BitVec 5 := 1#2 ++ m.extractLsb' 2 3
    have hmq : picoExpandRvc m =
        (imm12 ++ (m.extractLsb' 15 5 ++ (2#3 ++ m.extractLsb' 0 12))).cast (by decide) := by
      rw [picoExpandRvc_q0 hq]; dsimp only; rw [hf]; rfl
    exact exact16_lw hc
      (by unfold expandRvc rvcLegal
          rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide),
            lo16_sub m 5 1 (by decide), lo16_sub m 10 3 (by decide), lo16_sub m 6 1 (by decide),
            lo16_sub m 7 3 (by decide), lo16_sub m 2 3 (by decide), hq, hf]; rfl)
      (by unfold rvcDecodedRs
          rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide),
            lo16_sub m 7 3 (by decide), hq, hf]; rfl)
      (by dsimp only [decodeStage1Eval, mkS1, cImmJ16]; rw [hq, hf]; rfl)
      (by rw [hmq]; exact extract_cI_f3 _ _ _ _)
      (by rw [hmq]; exact extract_cI_imm _ _ _ _)
  · exact exact16_trap hc
      (by unfold rvcLegal; rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide),
            hq, hf]; rfl)
      (by dsimp only [decodeStage1Eval, mkS1, cImmJ16]; rw [hq, hf]; rfl)
  · exact exact16_trap hc
      (by unfold rvcLegal; rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide),
            hq, hf]; rfl)
      (by dsimp only [decodeStage1Eval, mkS1, cImmJ16]; rw [hq, hf]; rfl)
  · exact exact16_trap hc
      (by unfold rvcLegal; rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide),
            hq, hf]; rfl)
      (by dsimp only [decodeStage1Eval, mkS1, cImmJ16]; rw [hq, hf]; rfl)
  · -- f3 = 6: C.SW
    let imm12 : BitVec 12 :=
      0#5 ++ (m.extractLsb' 5 1 ++ (m.extractLsb' 10 3 ++ (m.extractLsb' 6 1 ++ 0#2)))
    let r1p : BitVec 5 := 1#2 ++ m.extractLsb' 7 3
    let r2p : BitVec 5 := 1#2 ++ m.extractLsb' 2 3
    have hmq : picoExpandRvc m =
        (imm12.extractLsb' 5 7 ++ (m.extractLsb' 15 10 ++
          (2#3 ++ (imm12.extractLsb' 0 5 ++ m.extractLsb' 0 7)))).cast (by decide) := by
      rw [picoExpandRvc_q0 hq]; dsimp only; rw [hf]; rfl
    exact exact16_sw hc
      (by unfold expandRvc rvcLegal
          rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide),
            lo16_sub m 5 1 (by decide), lo16_sub m 10 3 (by decide), lo16_sub m 6 1 (by decide),
            lo16_sub m 7 3 (by decide), lo16_sub m 2 3 (by decide), hq, hf]; rfl)
      (by unfold rvcDecodedRs
          rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide),
            lo16_sub m 7 3 (by decide), lo16_sub m 2 3 (by decide), hq, hf]; rfl)
      (by dsimp only [decodeStage1Eval, mkS1, cImmJ16]; rw [hq, hf]; rfl)
      (by rw [hmq]; exact extract_cS_f3 _ _ _ _ _)
      (by rw [hmq]; exact extract_cS_imm imm12 _ 2#3 _)
  · exact exact16_trap hc
      (by unfold rvcLegal; rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide),
            hq, hf]; rfl)
      (by dsimp only [decodeStage1Eval, mkS1, cImmJ16]; rw [hq, hf]; rfl)

/-! ## 5. Quadrant 1 (`m[1:0] = 1#2`) -/

private theorem picoDecode16_q1_f34 {m : BitVec 32} (hq : m.extractLsb' 0 2 = 1#2)
    (hf : m.extractLsb' 13 3 = 4#3) : PicoDecodeExact m := by
  have hc : m.extractLsb' 0 2 ≠ 3#2 := by rw [hq]; decide
  let r1p : BitVec 5 := 1#2 ++ m.extractLsb' 7 3
  let r2p : BitVec 5 := 1#2 ++ m.extractLsb' 2 3
  rcases QuartzSimp.bv2_cases (m.extractLsb' 10 2) with hsub | hsub | hsub | hsub
  · -- sub = 0: C.SRLI
    have h11 : m.extractLsb' 11 1 = 0#1 := by rw [bv_extract11_1_eq, hsub]; rfl
    rcases QuartzSimp.bv1_cases (m.extractLsb' 12 1) with hb12 | hb12
    · have h10_3 : m.extractLsb' 10 3 = 0#3 := by rw [bv_extract10_3_eq, hb12, hsub]; rfl
      have hmq : picoExpandRvc m =
          (0#7 ++ (m.extractLsb' 15 10 ++ (5#3 ++ m.extractLsb' 0 12))).cast (by decide) := by
        rw [picoExpandRvc_q1_f34 hq hf]; dsimp only; rw [hsub]; rfl
      exact exact16_shiftImm .srli 5#3 0#7 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hc
        (by unfold expandRvc rvcLegal
            rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide),
              lo16_sub m 10 2 (by decide), lo16_b12, lo16_sub m 7 3 (by decide),
              lo16_sub m 2 5 (by decide), hq, hf, hsub, hb12]; rfl)
        (by unfold rvcDecodedRs
            rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide),
              lo16_sub m 10 2 (by decide), lo16_sub m 7 3 (by decide),
              lo16_sub m 2 5 (by decide), hq, hf, hsub]; rfl)
        (by dsimp only [decodeStage1Eval, mkS1, cImmJ16]; rw [hq, hf, hsub, h11, hb12, h10_3]; rfl)
        (by rw [hmq]; exact extract_cR_f3 _ _ _ _)
        (by rw [hmq]; exact extract_cR_f7 _ _ _ _)
    · have h10_3 : m.extractLsb' 10 3 = 4#3 := by rw [bv_extract10_3_eq, hb12, hsub]; rfl
      exact exact16_trap hc
        (by unfold rvcLegal
            rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide),
              lo16_sub m 10 2 (by decide), lo16_b12, hq, hf, hsub, hb12]; rfl)
        (by dsimp only [decodeStage1Eval, mkS1, cImmJ16]; rw [hq, hf, hsub, h11, hb12, h10_3]; rfl)
  · -- sub = 1: C.SRAI
    have h11 : m.extractLsb' 11 1 = 0#1 := by rw [bv_extract11_1_eq, hsub]; rfl
    rcases QuartzSimp.bv1_cases (m.extractLsb' 12 1) with hb12 | hb12
    · have h10_3 : m.extractLsb' 10 3 = 1#3 := by rw [bv_extract10_3_eq, hb12, hsub]; rfl
      have hmq : picoExpandRvc m =
          (0x20#7 ++ (m.extractLsb' 15 10 ++ (5#3 ++ m.extractLsb' 0 12))).cast (by decide) := by
        rw [picoExpandRvc_q1_f34 hq hf]; dsimp only; rw [hsub]; rfl
      exact exact16_shiftImm .srai 5#3 0x20#7 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) hc
        (by unfold expandRvc rvcLegal
            rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide),
              lo16_sub m 10 2 (by decide), lo16_b12, lo16_sub m 7 3 (by decide),
              lo16_sub m 2 5 (by decide), hq, hf, hsub, hb12]; rfl)
        (by unfold rvcDecodedRs
            rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide),
              lo16_sub m 10 2 (by decide), lo16_sub m 7 3 (by decide),
              lo16_sub m 2 5 (by decide), hq, hf, hsub]; rfl)
        (by dsimp only [decodeStage1Eval, mkS1, cImmJ16]; rw [hq, hf, hsub, h11, hb12, h10_3]; rfl)
        (by rw [hmq]; exact extract_cR_f3 _ _ _ _)
        (by rw [hmq]; exact extract_cR_f7 _ _ _ _)
    · have h10_3 : m.extractLsb' 10 3 = 5#3 := by rw [bv_extract10_3_eq, hb12, hsub]; rfl
      exact exact16_trap hc
        (by unfold rvcLegal
            rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide),
              lo16_sub m 10 2 (by decide), lo16_b12, hq, hf, hsub, hb12]; rfl)
        (by dsimp only [decodeStage1Eval, mkS1, cImmJ16]; rw [hq, hf, hsub, h11, hb12, h10_3]; rfl)
  · -- sub = 2: C.ANDI
    have h11 : m.extractLsb' 11 1 = 1#1 := by rw [bv_extract11_1_eq, hsub]; rfl
    have h10_3_ne : (m.extractLsb' 10 3 == 3#3) = false := by
      rw [bv_extract10_3_eq, hsub]; generalize m.extractLsb' 12 1 = b; revert b; decide
    let ciImm : BitVec 12 := (m.extractLsb' 12 1 ++ m.extractLsb' 2 5).signExtend 12
    have hmq : picoExpandRvc m =
        (ciImm ++ (m.extractLsb' 15 5 ++ (7#3 ++ m.extractLsb' 0 12))).cast (by decide) := by
      rw [picoExpandRvc_q1_f34 hq hf]; dsimp only; rw [hsub]; rfl
    exact exact16_aluImm .andi 7#3 (Or.inr ⟨rfl, rfl⟩) hc
      (by unfold expandRvc rvcLegal
          rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide),
            lo16_sub m 10 2 (by decide), lo16_sub m 12 1 (by decide), lo16_sub m 2 5 (by decide),
            lo16_sub m 7 3 (by decide), hq, hf, hsub]; rfl)
      (by unfold rvcDecodedRs
          rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide),
            lo16_sub m 10 2 (by decide), lo16_sub m 7 3 (by decide), hq, hf, hsub]; rfl)
      (by dsimp only [decodeStage1Eval, mkS1, cImmJ16]; rw [hq, hf, hsub, h11, h10_3_ne]; rfl)
      (by rw [hmq]; exact extract_cI_f3 _ _ _ _)
      (by rw [hmq]; exact extract_cI_imm _ _ _ _)
  · -- sub = 3: C.SUB/XOR/OR/AND
    have h11 : m.extractLsb' 11 1 = 1#1 := by rw [bv_extract11_1_eq, hsub]; rfl
    rcases QuartzSimp.bv1_cases (m.extractLsb' 12 1) with hb12 | hb12
    · have h10_3 : m.extractLsb' 10 3 = 3#3 := by rw [bv_extract10_3_eq, hb12, hsub]; rfl
      have hrvc : rvcDecodedRs (m.extractLsb' 0 16) = (Reg.ofBitVec5 r1p, Reg.ofBitVec5 r2p) := by
        unfold rvcDecodedRs
        rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide),
          lo16_sub m 10 2 (by decide), lo16_sub m 7 3 (by decide), lo16_sub m 2 3 (by decide),
          hq, hf, hsub]; rfl
      have hs1 : decodeStage1Eval m =
          mkS1 0#1 0#1 0#1 0#1 0#1 0#1 0#1 1#1 (cImmJ16 m) r1p r1p r2p := by
        dsimp only [decodeStage1Eval, mkS1, cImmJ16]; rw [hq, hf, hsub, h11, hb12, h10_3]; rfl
      rcases QuartzSimp.bv2_cases (m.extractLsb' 5 2) with hc5 | hc5 | hc5 | hc5
      · have hmq : picoExpandRvc m =
            (0x20#7 ++ (m.extractLsb' 15 10 ++ (0#3 ++ m.extractLsb' 0 12))).cast (by decide) := by
          rw [picoExpandRvc_q1_f34 hq hf]; dsimp only; rw [hsub, h10_3, hc5]; rfl
        exact exact16_aluReg .sub 0#3 0x20#7 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hc
          (by unfold expandRvc rvcLegal
              rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide),
                lo16_sub m 10 2 (by decide), lo16_b12, lo16_sub m 5 2 (by decide),
                lo16_sub m 7 3 (by decide), lo16_sub m 2 3 (by decide),
                hq, hf, hsub, hb12, hc5]; rfl)
          hrvc hs1 (by rw [hmq]; exact extract_cR_f3 _ _ _ _)
          (by rw [hmq]; exact extract_cR_f7 _ _ _ _)
      · have hmq : picoExpandRvc m =
            (0#7 ++ (m.extractLsb' 15 10 ++ (4#3 ++ m.extractLsb' 0 12))).cast (by decide) := by
          rw [picoExpandRvc_q1_f34 hq hf]; dsimp only; rw [hsub, h10_3, hc5]; rfl
        exact exact16_aluReg .xor 4#3 0#7 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) hc
          (by unfold expandRvc rvcLegal
              rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide),
                lo16_sub m 10 2 (by decide), lo16_b12, lo16_sub m 5 2 (by decide),
                lo16_sub m 7 3 (by decide), lo16_sub m 2 3 (by decide),
                hq, hf, hsub, hb12, hc5]; rfl)
          hrvc hs1 (by rw [hmq]; exact extract_cR_f3 _ _ _ _)
          (by rw [hmq]; exact extract_cR_f7 _ _ _ _)
      · have hmq : picoExpandRvc m =
            (0#7 ++ (m.extractLsb' 15 10 ++ (6#3 ++ m.extractLsb' 0 12))).cast (by decide) := by
          rw [picoExpandRvc_q1_f34 hq hf]; dsimp only; rw [hsub, h10_3, hc5]; rfl
        exact exact16_aluReg .or 6#3 0#7 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) hc
          (by unfold expandRvc rvcLegal
              rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide),
                lo16_sub m 10 2 (by decide), lo16_b12, lo16_sub m 5 2 (by decide),
                lo16_sub m 7 3 (by decide), lo16_sub m 2 3 (by decide),
                hq, hf, hsub, hb12, hc5]; rfl)
          hrvc hs1 (by rw [hmq]; exact extract_cR_f3 _ _ _ _)
          (by rw [hmq]; exact extract_cR_f7 _ _ _ _)
      · have hmq : picoExpandRvc m =
            (0#7 ++ (m.extractLsb' 15 10 ++ (7#3 ++ m.extractLsb' 0 12))).cast (by decide) := by
          rw [picoExpandRvc_q1_f34 hq hf]; dsimp only; rw [hsub, h10_3, hc5]; rfl
        exact exact16_aluReg .and 7#3 0#7 (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) hc
          (by unfold expandRvc rvcLegal
              rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide),
                lo16_sub m 10 2 (by decide), lo16_b12, lo16_sub m 5 2 (by decide),
                lo16_sub m 7 3 (by decide), lo16_sub m 2 3 (by decide),
                hq, hf, hsub, hb12, hc5]; rfl)
          hrvc hs1 (by rw [hmq]; exact extract_cR_f3 _ _ _ _)
          (by rw [hmq]; exact extract_cR_f7 _ _ _ _)
    · have h10_3 : m.extractLsb' 10 3 = 7#3 := by rw [bv_extract10_3_eq, hb12, hsub]; rfl
      exact exact16_trap hc
        (by unfold rvcLegal
            rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide),
              lo16_sub m 10 2 (by decide), lo16_b12, hq, hf, hsub, hb12]; rfl)
        (by dsimp only [decodeStage1Eval, mkS1, cImmJ16]; rw [hq, hf, hsub, h11, hb12, h10_3]; rfl)

private theorem picoDecode16_q1 {m : BitVec 32} (hq : m.extractLsb' 0 2 = 1#2) :
    PicoDecodeExact m := by
  have hc : m.extractLsb' 0 2 ≠ 3#2 := by rw [hq]; decide
  let rd5 : BitVec 5 := m.extractLsb' 7 5
  let r1p : BitVec 5 := 1#2 ++ m.extractLsb' 7 3
  let ciImm : BitVec 12 := (m.extractLsb' 12 1 ++ m.extractLsb' 2 5).signExtend 12
  rcases QuartzSimp.bv3_cases (m.extractLsb' 13 3) with
    hf | hf | hf | hf | hf | hf | hf | hf
  · -- f3 = 0: C.NOP / C.ADDI
    have hmq : picoExpandRvc m =
        (ciImm ++ (m.extractLsb' 15 5 ++ (0#3 ++ m.extractLsb' 0 12))).cast (by decide) := by
      rw [picoExpandRvc_q1 hq]; dsimp only; rw [hf]; rfl
    exact exact16_aluImm .addi 0#3 (Or.inl ⟨rfl, rfl⟩) hc
      (by unfold expandRvc rvcLegal
          rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide),
            lo16_sub m 12 1 (by decide), lo16_sub m 2 5 (by decide),
            lo16_sub m 7 5 (by decide), hq, hf]; rfl)
      (by unfold rvcDecodedRs
          rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide),
            lo16_sub m 7 5 (by decide), hq, hf]; rfl)
      (by dsimp only [decodeStage1Eval, mkS1, cImmJ16]; rw [hq, hf]; rfl)
      (by rw [hmq]; exact extract_cI_f3 _ _ _ _)
      (by rw [hmq]; exact extract_cI_imm _ _ _ _)
  · -- f3 = 1: C.JAL
    exact exact16_jal hc
      (by unfold expandRvc rvcLegal
          rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide),
            lo16_sub m 12 1 (by decide), lo16_sub m 8 1 (by decide), lo16_sub m 9 2 (by decide),
            lo16_sub m 6 1 (by decide), lo16_sub m 7 1 (by decide), lo16_sub m 2 1 (by decide),
            lo16_sub m 11 1 (by decide), lo16_sub m 3 3 (by decide), hq, hf]; rfl)
      (by unfold rvcDecodedRs
          rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide), hq, hf]; rfl)
      (by dsimp only [decodeStage1Eval, mkS1, cImmJ16]; rw [hq, hf]; rfl)
  · -- f3 = 2: C.LI
    have hmq : picoExpandRvc m =
        (ciImm ++ (m.extractLsb' 15 5 ++ (0#3 ++ m.extractLsb' 0 12))).cast (by decide) := by
      rw [picoExpandRvc_q1 hq]; dsimp only; rw [hf]; rfl
    exact exact16_aluImm .addi 0#3 (Or.inl ⟨rfl, rfl⟩) hc
      (by unfold expandRvc rvcLegal
          rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide),
            lo16_sub m 12 1 (by decide), lo16_sub m 2 5 (by decide),
            lo16_sub m 7 5 (by decide), hq, hf]; rfl)
      (by unfold rvcDecodedRs
          rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide), hq, hf]; rfl)
      (by dsimp only [decodeStage1Eval, mkS1, cImmJ16]; rw [hq, hf]; rfl)
      (by rw [hmq]; exact extract_cI_f3 _ _ _ _)
      (by rw [hmq]; exact extract_cI_imm _ _ _ _)
  · -- f3 = 3: C.ADDI16SP / C.LUI
    cases hnz : ((m.extractLsb' 12 1 != 0#1) || (m.extractLsb' 2 5 != 0#5))
    · have hnz6 : (m.extractLsb' 12 1 ++ m.extractLsb' 2 5 != 0#6) = false := by
        rw [bv1_app_bv5_ne_zero, hnz]
      exact exact16_trap hc
        (by unfold rvcLegal
            rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide),
              lo16_sub m 12 1 (by decide), lo16_sub m 2 5 (by decide), hq, hf, hnz6]; rfl)
        (by dsimp only [decodeStage1Eval, mkS1, cImmJ16]; rw [hq, hf, hnz]; rfl)
    · have hnz6 : (m.extractLsb' 12 1 ++ m.extractLsb' 2 5 != 0#6) = true := by
        rw [bv1_app_bv5_ne_zero, hnz]
      by_cases hrd2 : m.extractLsb' 7 5 = 2#5
      · -- C.ADDI16SP
        let imm12 : BitVec 12 := BitVec.signExtend 8
          (m.extractLsb' 12 1 ++ (m.extractLsb' 3 2 ++ (m.extractLsb' 5 1 ++
            (m.extractLsb' 2 1 ++ m.extractLsb' 6 1)))) ++ 0#4
        have hmq : picoExpandRvc m =
            (imm12 ++ (m.extractLsb' 15 5 ++ (0#3 ++ m.extractLsb' 0 12))).cast (by decide) := by
          rw [picoExpandRvc_q1 hq]; dsimp only
          rw [hf, hrd2, bv_sext_cast, bv_extract_cImm16_addi16]; rfl
        exact exact16_aluImm .addi 0#3 (Or.inl ⟨rfl, rfl⟩) hc
          (by unfold expandRvc rvcLegal
              rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide),
                lo16_sub m 12 1 (by decide), lo16_sub m 2 5 (by decide),
                lo16_sub m 7 5 (by decide), lo16_sub m 3 2 (by decide),
                lo16_sub m 5 1 (by decide), lo16_sub m 2 1 (by decide),
                lo16_sub m 6 1 (by decide), hq, hf, hnz6, hrd2]; rfl)
          (by unfold rvcDecodedRs
              rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide),
                lo16_sub m 7 5 (by decide), hq, hf, hrd2]; rfl)
          (by dsimp only [decodeStage1Eval, mkS1, cImmJ16]; rw [hq, hf, hnz, hrd2]; rfl)
          (by rw [hmq]; exact extract_cI_f3 _ _ _ _)
          (by rw [hmq]; exact extract_cI_imm _ _ _ _)
      · -- C.LUI
        have hbrd2 : (m.extractLsb' 7 5 == 2#5) = false := beq_false_of_ne hrd2
        have hbrd2n : (m.extractLsb' 7 5 != 2#5) = true := by unfold bne; rw [hbrd2]; rfl
        let u20 : BitVec 20 := (m.extractLsb' 12 1 ++ m.extractLsb' 2 5).signExtend 20
        have hmq : picoExpandRvc m = (u20 ++ m.extractLsb' 0 12).cast (by decide) := by
          rw [picoExpandRvc_q1 hq]; dsimp only; rw [hf, hbrd2]; rfl
        exact exact16_lui hc
          (by unfold expandRvc rvcLegal
              rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide),
                lo16_sub m 12 1 (by decide), lo16_sub m 2 5 (by decide),
                lo16_sub m 7 5 (by decide), hq, hf, hnz6]
              dsimp only; rw [hbrd2]; rfl)
          (by dsimp only [rvcDecodedRs]
              rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide),
                lo16_sub m 7 5 (by decide), hq, hf, hbrd2]; rfl)
          (by dsimp only [decodeStage1Eval, mkS1, cImmJ16]; rw [hq, hf, hnz, hbrd2, hbrd2n]; rfl)
          (by rw [hmq, BitVec.cast_eq, extract_append_hi])
  · exact picoDecode16_q1_f34 hq hf
  · -- f3 = 5: C.J
    exact exact16_jal hc
      (by unfold expandRvc rvcLegal
          rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide),
            lo16_sub m 12 1 (by decide), lo16_sub m 8 1 (by decide), lo16_sub m 9 2 (by decide),
            lo16_sub m 6 1 (by decide), lo16_sub m 7 1 (by decide), lo16_sub m 2 1 (by decide),
            lo16_sub m 11 1 (by decide), lo16_sub m 3 3 (by decide), hq, hf]; rfl)
      (by unfold rvcDecodedRs
          rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide), hq, hf]; rfl)
      (by dsimp only [decodeStage1Eval, mkS1, cImmJ16]; rw [hq, hf]; rfl)
  · -- f3 = 6: C.BEQZ
    exact exact16_branch .beq 0#3 (Or.inl ⟨rfl, rfl⟩) hc
      (by unfold expandRvc rvcLegal
          rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide),
            lo16_sub m 12 1 (by decide), lo16_sub m 5 2 (by decide), lo16_sub m 2 1 (by decide),
            lo16_sub m 10 2 (by decide), lo16_sub m 3 2 (by decide), lo16_sub m 7 3 (by decide),
            hq, hf]; rfl)
      (by unfold rvcDecodedRs
          rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide),
            lo16_sub m 7 3 (by decide), hq, hf]; rfl)
      (by dsimp only [decodeStage1Eval, mkS1, cImmJ16]; rw [hq, hf]; rfl)
      (by rw [picoExpandRvc_q1 hq]; dsimp only; rw [hf]; rfl)
  · -- f3 = 7: C.BNEZ
    exact exact16_branch .bne 1#3 (Or.inr ⟨rfl, rfl⟩) hc
      (by unfold expandRvc rvcLegal
          rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide),
            lo16_sub m 12 1 (by decide), lo16_sub m 5 2 (by decide), lo16_sub m 2 1 (by decide),
            lo16_sub m 10 2 (by decide), lo16_sub m 3 2 (by decide), lo16_sub m 7 3 (by decide),
            hq, hf]; rfl)
      (by unfold rvcDecodedRs
          rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide),
            lo16_sub m 7 3 (by decide), hq, hf]; rfl)
      (by dsimp only [decodeStage1Eval, mkS1, cImmJ16]; rw [hq, hf]; rfl)
      (by rw [picoExpandRvc_q1 hq]; dsimp only; rw [hf]; rfl)

/-! ## 6. Quadrant 2 (`m[1:0] = 2#2`) -/

private theorem picoDecode16_q2_f34 {m : BitVec 32} (hq : m.extractLsb' 0 2 = 2#2)
    (hf : m.extractLsb' 13 3 = 4#3) : PicoDecodeExact m := by
  have hc : m.extractLsb' 0 2 ≠ 3#2 := by rw [hq]; decide
  let rd5 : BitVec 5 := m.extractLsb' 7 5
  let rs25 : BitVec 5 := m.extractLsb' 2 5
  rcases QuartzSimp.bv1_cases (m.extractLsb' 12 1) with hb12 | hb12
  · by_cases hrs2 : m.extractLsb' 2 5 = 0#5
    · by_cases hrd : m.extractLsb' 7 5 = 0#5
      · -- b12=0, rs2=0, rd=0: illegal
        exact exact16_trap hc
          (by unfold rvcLegal
              rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide), lo16_b12,
                lo16_sub m 2 5 (by decide), lo16_sub m 7 5 (by decide), hq, hf, hb12, hrs2, hrd]
              rfl)
          (by dsimp only [decodeStage1Eval, mkS1, cImmJ16]; rw [hq, hf, hb12, hrs2, hrd]; rfl)
      · -- b12=0, rs2=0, rd≠0: C.JR
        have hbrd : (m.extractLsb' 7 5 != 0#5) = true := by
          unfold bne; rw [beq_false_of_ne hrd]; rfl
        have hmq : picoExpandRvc m =
            (0#12 ++ (m.extractLsb' 15 5 ++ (0#3 ++ m.extractLsb' 0 12))).cast (by decide) := by
          rw [picoExpandRvc_q2_f34 hq hf]; dsimp only; rw [hb12, hrs2]; rfl
        exact exact16_jalr hc
          (by unfold expandRvc rvcLegal
              rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide), lo16_b12,
                lo16_sub m 12 1 (by decide), lo16_sub m 2 5 (by decide),
                lo16_sub m 7 5 (by decide), hq, hf, hb12, hrs2, hbrd]; rfl)
          (by unfold rvcDecodedRs
              rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide),
                lo16_sub m 2 5 (by decide), lo16_sub m 7 5 (by decide), hq, hf, hrs2]; rfl)
          (by dsimp only [decodeStage1Eval, mkS1, cImmJ16]; rw [hq, hf, hb12, hrs2, hbrd]; rfl)
          (by rw [hmq]; exact extract_cI_imm _ _ _ _)
    · -- b12=0, rs2≠0: C.MV
      have hbrs2 : (m.extractLsb' 2 5 == 0#5) = false := beq_false_of_ne hrs2
      have hbrs2n : (m.extractLsb' 2 5 != 0#5) = true := by unfold bne; rw [hbrs2]; rfl
      have hmq : picoExpandRvc m =
          (0#7 ++ (m.extractLsb' 15 10 ++ (0#3 ++ m.extractLsb' 0 12))).cast (by decide) := by
        rw [picoExpandRvc_q2_f34 hq hf]; dsimp only; rw [hb12, hbrs2]; rfl
      exact exact16_aluReg .add 0#3 0#7 (Or.inl ⟨rfl, rfl, rfl⟩) hc
        (by unfold expandRvc rvcLegal
            rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide), lo16_b12,
              lo16_sub m 12 1 (by decide), lo16_sub m 2 5 (by decide), lo16_sub m 7 5 (by decide),
              hq, hf, hb12]
            dsimp only; rw [hbrs2, hbrs2n]; rfl)
        (by dsimp only [rvcDecodedRs]
            rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide), lo16_b12,
              lo16_sub m 2 5 (by decide), hq, hf, hb12, hbrs2]; rfl)
        (by dsimp only [decodeStage1Eval, mkS1, cImmJ16]
            rw [hq, hf, hb12, hbrs2, hbrs2n]; simp only [Bool.and_false]; rfl)
        (by rw [hmq]; exact extract_cR_f3 _ _ _ _)
        (by rw [hmq]; exact extract_cR_f7 _ _ _ _)
  · by_cases hrs2 : m.extractLsb' 2 5 = 0#5
    · by_cases hrd : m.extractLsb' 7 5 = 0#5
      · -- b12=1, rs2=0, rd=0: C.EBREAK
        have hexp : expandRvc .RV32 (m.extractLsb' 0 16) = some 0x00100073#32 := by
          unfold expandRvc rvcLegal
          rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide), lo16_b12,
            lo16_sub m 12 1 (by decide), lo16_sub m 2 5 (by decide), lo16_sub m 7 5 (by decide),
            hq, hf, hb12, hrs2, hrd]; rfl
        have hd16 : decode16 .RV32 (m.extractLsb' 0 16) = some ⟨.EBREAK⟩ := by
          unfold decode16; rw [hexp]; decide
        exact exact16_unsup hc hd16 rfl
          (by dsimp only [decodeStage1Eval, mkS1, cImmJ16]; rw [hq, hf, hb12, hrs2, hrd]; rfl)
      · -- b12=1, rs2=0, rd≠0: C.JALR
        have hbrd : (m.extractLsb' 7 5 == 0#5) = false := beq_false_of_ne hrd
        have hbrdn : (m.extractLsb' 7 5 != 0#5) = true := by unfold bne; rw [hbrd]; rfl
        have hmq : picoExpandRvc m =
            (0#12 ++ (m.extractLsb' 15 5 ++ (0#3 ++ m.extractLsb' 0 12))).cast (by decide) := by
          rw [picoExpandRvc_q2_f34 hq hf]; dsimp only; rw [hb12, hrs2, hbrd]; rfl
        exact exact16_jalr hc
          (by unfold expandRvc rvcLegal
              rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide), lo16_b12,
                lo16_sub m 12 1 (by decide), lo16_sub m 2 5 (by decide),
                lo16_sub m 7 5 (by decide), hq, hf, hb12, hrs2]
              dsimp only; rw [hbrdn]; rfl)
          (by unfold rvcDecodedRs
              rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide),
                lo16_sub m 2 5 (by decide), lo16_sub m 7 5 (by decide), hq, hf, hrs2]; rfl)
          (by dsimp only [decodeStage1Eval, mkS1, cImmJ16]; rw [hq, hf, hb12, hrs2, hbrdn]; rfl)
          (by rw [hmq]; exact extract_cI_imm _ _ _ _)
    · -- b12=1, rs2≠0: C.ADD
      have hbrs2 : (m.extractLsb' 2 5 == 0#5) = false := beq_false_of_ne hrs2
      have hbrs2n : (m.extractLsb' 2 5 != 0#5) = true := by unfold bne; rw [hbrs2]; rfl
      have hmq : picoExpandRvc m =
          (0#7 ++ (m.extractLsb' 15 10 ++ (0#3 ++ m.extractLsb' 0 12))).cast (by decide) := by
        rw [picoExpandRvc_q2_f34 hq hf]; dsimp only
        rw [hb12, hbrs2]; simp only [Bool.and_false]; rfl
      exact exact16_aluReg .add 0#3 0#7 (Or.inl ⟨rfl, rfl, rfl⟩) hc
        (by unfold expandRvc rvcLegal
            rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide), lo16_b12,
              lo16_sub m 12 1 (by decide), lo16_sub m 2 5 (by decide), lo16_sub m 7 5 (by decide),
              hq, hf, hb12]
            dsimp only; rw [hbrs2, hbrs2n]; rfl)
        (by dsimp only [rvcDecodedRs]
            rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide), lo16_b12,
              lo16_sub m 2 5 (by decide), lo16_sub m 7 5 (by decide), hq, hf, hb12, hbrs2]; rfl)
        (by dsimp only [decodeStage1Eval, mkS1, cImmJ16]
            rw [hq, hf, hb12, hbrs2, hbrs2n]; simp only [Bool.and_false]; rfl)
        (by rw [hmq]; exact extract_cR_f3 _ _ _ _)
        (by rw [hmq]; exact extract_cR_f7 _ _ _ _)

private theorem picoDecode16_q2 {m : BitVec 32} (hq : m.extractLsb' 0 2 = 2#2) :
    PicoDecodeExact m := by
  have hc : m.extractLsb' 0 2 ≠ 3#2 := by rw [hq]; decide
  let rd5 : BitVec 5 := m.extractLsb' 7 5
  let rs25 : BitVec 5 := m.extractLsb' 2 5
  rcases QuartzSimp.bv3_cases (m.extractLsb' 13 3) with
    hf | hf | hf | hf | hf | hf | hf | hf
  · -- f3 = 0: C.SLLI
    rcases QuartzSimp.bv1_cases (m.extractLsb' 12 1) with hb12 | hb12
    · have hmq : picoExpandRvc m =
          (0#7 ++ (m.extractLsb' 15 10 ++ (1#3 ++ m.extractLsb' 0 12))).cast (by decide) := by
        rw [picoExpandRvc_q2 hq]; dsimp only; rw [hf]; rfl
      exact exact16_shiftImm .slli 1#3 0#7 (Or.inl ⟨rfl, rfl, rfl⟩) hc
        (by unfold expandRvc rvcLegal
            rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide), lo16_b12,
              lo16_sub m 7 5 (by decide), lo16_sub m 2 5 (by decide), hq, hf, hb12]; rfl)
        (by unfold rvcDecodedRs
            rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide),
              lo16_sub m 7 5 (by decide), lo16_sub m 2 5 (by decide), hq, hf]; rfl)
        (by dsimp only [decodeStage1Eval, mkS1, cImmJ16]; rw [hq, hf, hb12]; rfl)
        (by rw [hmq]; exact extract_cR_f3 _ _ _ _)
        (by rw [hmq]; exact extract_cR_f7 _ _ _ _)
    · exact exact16_trap hc
        (by unfold rvcLegal
            rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide), lo16_b12,
              hq, hf, hb12]; rfl)
        (by dsimp only [decodeStage1Eval, mkS1, cImmJ16]; rw [hq, hf, hb12]; rfl)
  · exact exact16_trap hc
      (by unfold rvcLegal; rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide),
            hq, hf]; rfl)
      (by dsimp only [decodeStage1Eval, mkS1, cImmJ16]; rw [hq, hf]; rfl)
  · -- f3 = 2: C.LWSP
    by_cases hrd : m.extractLsb' 7 5 = 0#5
    · exact exact16_trap hc
        (by unfold rvcLegal
            rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide),
              lo16_sub m 7 5 (by decide), hq, hf, hrd]; rfl)
        (by dsimp only [decodeStage1Eval, mkS1, cImmJ16]; rw [hq, hf, hrd]; rfl)
    · have hbrd : (m.extractLsb' 7 5 != 0#5) = true := by
        unfold bne; rw [beq_false_of_ne hrd]; rfl
      let imm12 : BitVec 12 :=
        0#4 ++ (m.extractLsb' 2 2 ++ (m.extractLsb' 12 1 ++ (m.extractLsb' 4 3 ++ 0#2)))
      have hmq : picoExpandRvc m =
          (imm12 ++ (m.extractLsb' 15 5 ++ (2#3 ++ m.extractLsb' 0 12))).cast (by decide) := by
        rw [picoExpandRvc_q2 hq]; dsimp only; rw [hf]; rfl
      exact exact16_lw hc
        (by unfold expandRvc rvcLegal
            rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide),
              lo16_sub m 7 5 (by decide), lo16_sub m 2 2 (by decide), lo16_sub m 12 1 (by decide),
              lo16_sub m 4 3 (by decide), hq, hf, hbrd]; rfl)
        (by unfold rvcDecodedRs
            rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide), hq, hf]; rfl)
        (by dsimp only [decodeStage1Eval, mkS1, cImmJ16]; rw [hq, hf, hbrd]; rfl)
        (by rw [hmq]; exact extract_cI_f3 _ _ _ _)
        (by rw [hmq]; exact extract_cI_imm _ _ _ _)
  · exact exact16_trap hc
      (by unfold rvcLegal; rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide),
            hq, hf]; rfl)
      (by dsimp only [decodeStage1Eval, mkS1, cImmJ16]; rw [hq, hf]; rfl)
  · exact picoDecode16_q2_f34 hq hf
  · exact exact16_trap hc
      (by unfold rvcLegal; rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide),
            hq, hf]; rfl)
      (by dsimp only [decodeStage1Eval, mkS1, cImmJ16]; rw [hq, hf]; rfl)
  · -- f3 = 6: C.SWSP
    let imm12 : BitVec 12 := 0#4 ++ (m.extractLsb' 7 2 ++ (m.extractLsb' 9 4 ++ 0#2))
    have hmq : picoExpandRvc m =
        (imm12.extractLsb' 5 7 ++ (m.extractLsb' 15 10 ++
          (2#3 ++ (imm12.extractLsb' 0 5 ++ m.extractLsb' 0 7)))).cast (by decide) := by
      rw [picoExpandRvc_q2 hq]; dsimp only; rw [hf]; rfl
    exact exact16_sw hc
      (by unfold expandRvc rvcLegal
          rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide),
            lo16_sub m 7 2 (by decide), lo16_sub m 9 4 (by decide), lo16_sub m 2 5 (by decide),
            hq, hf]; rfl)
      (by unfold rvcDecodedRs
          rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide),
            lo16_sub m 2 5 (by decide), hq, hf]; rfl)
      (by dsimp only [decodeStage1Eval, mkS1, cImmJ16]; rw [hq, hf]; rfl)
      (by rw [hmq]; exact extract_cS_f3 _ _ _ _ _)
      (by rw [hmq]; exact extract_cS_imm imm12 _ 2#3 _)
  · exact exact16_trap hc
      (by unfold rvcLegal; rw [lo16_sub m 0 2 (by decide), lo16_sub m 13 3 (by decide),
            hq, hf]; rfl)
      (by dsimp only [decodeStage1Eval, mkS1, cImmJ16]; rw [hq, hf]; rfl)

/-! ## 7. Master 16-Bit RV32C Decode Bridge & Upper-Halfword Independence -/

/-- Master 16-bit RV32C decode bridge theorem: exact agreement between `qPicoRv32`'s
compressed expander + two-stage decoder and `BioIsa.bioDecode` on all compressed halfwords
(`m[1:0] ≠ 3#2`). -/
theorem picoDecode16_exact (m : BitVec 32) (hc : m.extractLsb' 0 2 ≠ 3#2) :
    PicoDecodeExact m := by
  rcases QuartzSimp.bv2_cases (m.extractLsb' 0 2) with hq | hq | hq | hq
  · exact picoDecode16_q0 hq
  · exact picoDecode16_q1 hq
  · exact picoDecode16_q2 hq
  · exact absurd hq hc

private def decodeStage1_16 (lo16 : BitVec 16) : DecodeStage1Out :=
  let q := lo16.extractLsb' 0 2
  let f3 := lo16.extractLsb' 13 3
  let b12 := lo16.extractLsb' 12 1 != 0#1
  let rd5 := lo16.extractLsb' 7 5
  let rs2_5 := lo16.extractLsb' 2 5
  let r1p : BitVec 5 := (1#2 ++ lo16.extractLsb' 7 3).cast (by decide)
  let r2p : BitVec 5 := (1#2 ++ lo16.extractLsb' 2 3).cast (by decide)
  let immJ16 : BitVec 31 :=
    ((lo16.extractLsb' 12 1 ++ (lo16.extractLsb' 8 1 ++ (lo16.extractLsb' 9 2 ++
      (lo16.extractLsb' 6 1 ++ (lo16.extractLsb' 7 1 ++ (lo16.extractLsb' 2 1 ++
        (lo16.extractLsb' 11 1 ++ lo16.extractLsb' 3 3))))))).cast (by decide) :
          BitVec 11).signExtend 31
  let q0 := q == 0#2
  let q1 := q == 1#2
  let q2 := q == 2#2
  let cAddi4spn := q0 && (f3 == 0#3)
  let cLw       := q0 && (f3 == 2#3)
  let cSw       := q0 && (f3 == 6#3)
  let cAddi     := q1 && (f3 == 0#3)
  let cJal      := q1 && (f3 == 1#3)
  let cLi       := q1 && (f3 == 2#3)
  let cImmNz    := b12 || (rs2_5 != 0#5)
  let cAddi16sp := q1 && (f3 == 3#3) && cImmNz && (rd5 == 2#5)
  let cLui      := q1 && (f3 == 3#3) && cImmNz && (rd5 != 2#5)
  let cSr       := q1 && (f3 == 4#3) && !(lo16.extractLsb' 11 1 != 0#1) && !b12
  let cAndi     := q1 && (f3 == 4#3) && (lo16.extractLsb' 10 2 == 2#2)
  let cAluReg   := q1 && (f3 == 4#3) && (lo16.extractLsb' 10 3 == 3#3)
  let cJ        := q1 && (f3 == 5#3)
  let cBr       := q1 && ((f3 == 6#3) || (f3 == 7#3))
  let cSlli     := q2 && (f3 == 0#3) && !b12
  let cLwsp     := q2 && (f3 == 2#3) && (rd5 != 0#5)
  let cJr       := q2 && (f3 == 4#3) && !b12 && (rd5 != 0#5) && (rs2_5 == 0#5)
  let cMv       := q2 && (f3 == 4#3) && !b12 && (rs2_5 != 0#5)
  let cJalr     := q2 && (f3 == 4#3) && b12 && (rd5 != 0#5) && (rs2_5 == 0#5)
  let cAdd      := q2 && (f3 == 4#3) && b12 && (rs2_5 != 0#5)
  let cSwsp     := q2 && (f3 == 6#3)
  let cRd :=
    if cAddi4spn || cLw then r2p
    else if cAddi || cLi || cAddi16sp || cLui || cSlli || cLwsp || cMv || cAdd then rd5
    else if cJal || cJalr then 1#5
    else if cSr || cAndi || cAluReg then r1p
    else 0#5
  let cRs1 :=
    if cAddi4spn || cLwsp || cSwsp then 2#5
    else if cLw || cSw || cSr || cAndi || cAluReg || cBr then r1p
    else if cAddi || cAddi16sp || cSlli || cJr || cJalr || cAdd then rd5
    else 0#5
  let cRs2 :=
    if cSw || cAluReg then r2p
    else if cSr || cSlli || cMv || cAdd || cSwsp then rs2_5
    else 0#5
  { instr_lui := BitVec.ofBool cLui
  , instr_auipc := 0#1
  , instr_jal := BitVec.ofBool (cJal || cJ)
  , instr_jalr := BitVec.ofBool (cJr || cJalr)
  , is_beq_bne_blt_bge_bltu_bgeu := BitVec.ofBool cBr
  , is_lb_lh_lw_lbu_lhu := BitVec.ofBool (cLw || cLwsp)
  , is_sb_sh_sw := BitVec.ofBool (cSw || cSwsp)
  , is_alu_reg_imm := BitVec.ofBool (
      (cAddi4spn && (lo16.extractLsb' 5 8 != 0#8)) || cAddi || cLi || cAddi16sp ||
      cSr || cAndi || cSlli)
  , is_alu_reg_reg := BitVec.ofBool (cAluReg || cMv || cAdd)
  , decoded_imm_j_hi := immJ16
  , decoded_rd := cRd
  , decoded_rs1 := cRs1
  , decoded_rs2 := cRs2
  , compressed_instr := 1#1 }

private theorem decodeStage1Eval_eq_16 (lo16 hi : BitVec 16)
    (hc : lo16.extractLsb' 0 2 ≠ 3#2) :
    decodeStage1Eval (hi ++ lo16) = decodeStage1_16 lo16 := by
  have hb : (lo16.extractLsb' 0 2 != 3#2) = true := by
    unfold bne; rw [beq_false_of_ne hc]; rfl
  unfold decodeStage1Eval decodeStage1_16; dsimp only
  rw [extract_append_lt hi lo16 (s := 0) (len := 2) (by decide),
    extract_append_lt hi lo16 (s := 13) (len := 3) (by decide),
    extract_append_lt hi lo16 (s := 12) (len := 1) (by decide),
    extract_append_lt hi lo16 (s := 7) (len := 5) (by decide),
    extract_append_lt hi lo16 (s := 2) (len := 5) (by decide),
    extract_append_lt hi lo16 (s := 7) (len := 3) (by decide),
    extract_append_lt hi lo16 (s := 2) (len := 3) (by decide),
    extract_append_lt hi lo16 (s := 8) (len := 1) (by decide),
    extract_append_lt hi lo16 (s := 9) (len := 2) (by decide),
    extract_append_lt hi lo16 (s := 6) (len := 1) (by decide),
    extract_append_lt hi lo16 (s := 7) (len := 1) (by decide),
    extract_append_lt hi lo16 (s := 2) (len := 1) (by decide),
    extract_append_lt hi lo16 (s := 11) (len := 1) (by decide),
    extract_append_lt hi lo16 (s := 3) (len := 3) (by decide),
    extract_append_lt hi lo16 (s := 10) (len := 2) (by decide),
    extract_append_lt hi lo16 (s := 10) (len := 3) (by decide),
    extract_append_lt hi lo16 (s := 5) (len := 8) (by decide),
    hb]
  rfl

/-- On compressed instructions (`lo16[1:0] ≠ 3#2`), `decodeStage1Eval (hi ++ lo16)` depends only
on `lo16` (independent of `hi`). -/
theorem decodeStage1Eval_compressed_indep (lo16 hi1 hi2 : BitVec 16)
    (hc : lo16.extractLsb' 0 2 ≠ 3#2) :
    decodeStage1Eval (hi1 ++ lo16) = decodeStage1Eval (hi2 ++ lo16) := by
  rw [decodeStage1Eval_eq_16 lo16 hi1 hc, decodeStage1Eval_eq_16 lo16 hi2 hc]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
