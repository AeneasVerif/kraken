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

/-! ## 1. BitVec Extraction & Compressed Expansion Helpers -/

private theorem bv1_app_bv5_ne_zero (a : BitVec 1) (b : BitVec 5) :
    ((a ++ b) != 0#6) = ((a != 0#1) || (b != 0#5)) := by
  revert a b; decide

private theorem ofBv5_0 : Reg.ofBitVec5 0#5 = .x0 := rfl
private theorem ofBv5_1 : Reg.ofBitVec5 1#5 = .x1 := rfl
private theorem ofBv5_2 : Reg.ofBitVec5 2#5 = .x2 := rfl

private theorem bv_setWidth_sext_32_64 {n : Nat} (x : BitVec n) :
    (x.signExtend 64).setWidth 32 = x.signExtend 32 := by
  simpa using bv_setWidth_signExtend_32_64 x

private theorem getLsbD_12_of_extract (m : BitVec 32) (b : BitVec 1)
    (h : m.extractLsb' 12 1 = b) : m[12] = (b != 0#1) := by
  have h1 : m.getLsbD 12 = (b != 0#1) := by
    rw [← QuartzSimp.bv1_ofBool_ne_zero (m.getLsbD 12), ← QuartzSimp.bv1_extract_eq_ofBool, h]
  simpa using h1

private theorem bv_sext_lsb0_of_app0 {n k : Nat} (x : BitVec n) (hk : 0 < k) :
    (BitVec.signExtend k (x ++ 0#1)).getLsbD 0 = false := by
  rw [BitVec.getLsbD_signExtend]; simp [hk, BitVec.getElem_append]

private theorem bv_extract10_3_eq (m : BitVec 32) :
    m.extractLsb' 10 3 = m.extractLsb' 12 1 ++ m.extractLsb' 10 2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  match i, hi with
  | 0, _ | 1, _ | 2, _ => simp
  | _ + 3, hi => omega

private theorem bv_extract11_1_eq (m : BitVec 32) :
    m.extractLsb' 11 1 = (m.extractLsb' 10 2).extractLsb' 1 1 := by
  rw [extract_extract m (by omega)]

private theorem bv_extract_cImm16_addi16 (m : BitVec 32) :
    BitVec.signExtend 12
      (m.extractLsb' 12 1 ++ (m.extractLsb' 3 2 ++ (m.extractLsb' 5 1 ++
        (m.extractLsb' 2 1 ++ (m.extractLsb' 6 1 ++ 0#4))))) =
    (BitVec.signExtend 8
      (m.extractLsb' 12 1 ++ (m.extractLsb' 3 2 ++ (m.extractLsb' 5 1 ++
        (m.extractLsb' 2 1 ++ m.extractLsb' 6 1)))) ++ 0#4) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_signExtend, BitVec.getLsbD_append, BitVec.msb_eq_getLsbD_last]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ =>
    simp
  | _ + 12, hi => omega

private theorem bv_sext_sext_32 {a b : Nat} (x : BitVec a) (ha0 : 0 < a) (hab : a ≤ b) :
    (x.signExtend b).signExtend 32 = x.signExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and,
    BitVec.msb_eq_getLsbD_last]
  by_cases ha : i < a
  · have hltb : i < b := by omega
    simp [ha, hltb]
  · by_cases hltb : i < b
    · simp [ha, hltb]
    · have hbpos : b - 1 < b := by omega
      by_cases hba : b - 1 < a
      · have heq : b = a := by omega
        subst heq
        simp [ha, hba]
      · simp [ha, hltb, hba, hbpos]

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
    bv_immJ_append0 _ (by decide)]
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_cast]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ => rfl
  | _ + 12, hi => omega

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
  rw [bv_setWidth_signExtend_32_64, bv_sext_sext_32 _ (by decide) (by decide)]
  have h13 : ((cb12.extractLsb' 11 1 ++ (cb12.extractLsb' 10 1 ++ (cb12.extractLsb' 4 6 ++
      (cb12.extractLsb' 0 4 ++ 0#1)))).cast (by decide) : BitVec 13) =
      (m.extractLsb' 12 1 ++ (m.extractLsb' 5 2 ++ (m.extractLsb' 2 1 ++
        (m.extractLsb' 10 2 ++ (m.extractLsb' 3 2 ++ 0#1))))).signExtend 13 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [cb12, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_signExtend,
      BitVec.getLsbD_cast, BitVec.msb_eq_getLsbD_last]
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ =>
      simp
    | _ + 13, hi => omega
  rw [h13, bv_sext_sext_32 _ (by decide) (by decide)]

/-! ## 2. `enc*` Field-Extraction Cancellation Lemmas -/

private theorem rvOpcode_encI (imm12 : BitVec 12) (rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) : rvOpcode (encI imm12 rs1 f3 rd op) = op := by
  unfold rvOpcode encI
  rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
    extract_append_lt _ _ (by omega), extract_append_lo]

private theorem rvRd_encI (imm12 : BitVec 12) (rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) : rvRd (encI imm12 rs1 f3 rd op) = rd := by
  unfold rvRd encI
  rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
    extract_append_lt _ _ (by omega), extract_append_hi]

private theorem rvFunct3_encI (imm12 : BitVec 12) (rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) : rvFunct3 (encI imm12 rs1 f3 rd op) = f3 := by
  unfold rvFunct3 encI
  rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega), extract_append_hi]

private theorem rvRs1_encI (imm12 : BitVec 12) (rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) : rvRs1 (encI imm12 rs1 f3 rd op) = rs1 := by
  unfold rvRs1 encI
  rw [extract_append_lt _ _ (by omega), extract_append_hi]

private theorem rvImmI_encI (imm12 : BitVec 12) (rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) :
    rvImmI (encI imm12 rs1 f3 rd op) = Int64.ofBitVec (imm12.signExtend 64) := by
  unfold rvImmI encI; rw [extract_append_hi]

private theorem rvFunct7_encI_sh (f7 : BitVec 7) (sh5 : BitVec 5) (rs1 : BitVec 5)
    (f3 : BitVec 3) (rd : BitVec 5) (op : BitVec 7) :
    rvFunct7 (encI (f7 ++ sh5) rs1 f3 rd op) = f7 := by
  unfold rvFunct7 encI; rw [extract_append_ge _ _ (by omega)]; exact extract_append_hi f7 sh5

private theorem rvSh5_encI_sh (f7 : BitVec 7) (sh5 : BitVec 5) (rs1 : BitVec 5)
    (f3 : BitVec 3) (rd : BitVec 5) (op : BitVec 7) :
    (encI (f7 ++ sh5) rs1 f3 rd op).extractLsb' 20 5 = sh5 := by
  unfold encI; rw [extract_append_ge _ _ (by omega)]; exact extract_append_lo f7 sh5

private theorem rvOpcode_encS (imm12 : BitVec 12) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (op : BitVec 7) : rvOpcode (encS imm12 rs2 rs1 f3 op) = op := by
  unfold rvOpcode encS
  rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
    extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega), extract_append_lo]

private theorem rvFunct3_encS (imm12 : BitVec 12) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (op : BitVec 7) : rvFunct3 (encS imm12 rs2 rs1 f3 op) = f3 := by
  unfold rvFunct3 encS
  rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
    extract_append_lt _ _ (by omega), extract_append_hi]

private theorem rvRs1_encS (imm12 : BitVec 12) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (op : BitVec 7) : rvRs1 (encS imm12 rs2 rs1 f3 op) = rs1 := by
  unfold rvRs1 encS
  rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega), extract_append_hi]

private theorem rvRs2_encS (imm12 : BitVec 12) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (op : BitVec 7) : rvRs2 (encS imm12 rs2 rs1 f3 op) = rs2 := by
  unfold rvRs2 encS
  rw [extract_append_lt _ _ (by omega), extract_append_hi]

private theorem rvImmS_encS (imm12 : BitVec 12) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (op : BitVec 7) :
    rvImmS (encS imm12 rs2 rs1 f3 op) = Int64.ofBitVec (imm12.signExtend 64) := by
  unfold rvImmS encS
  dsimp only
  rw [extract_append_hi, extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
    extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega), extract_append_hi]
  congr 2
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h5 : i < 5
  · simp [h5]
  · have h7 : i - 5 < 7 := by omega
    have hadd : 5 + (i - 5) = i := by omega
    simp [h5, h7, hadd]

private theorem rvOpcode_encR (f7 : BitVec 7) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) : rvOpcode (encR f7 rs2 rs1 f3 rd op) = op := by
  unfold rvOpcode encR
  rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
    extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega), extract_append_lo]

private theorem rvRd_encR (f7 : BitVec 7) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) : rvRd (encR f7 rs2 rs1 f3 rd op) = rd := by
  unfold rvRd encR
  rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
    extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega), extract_append_hi]

private theorem rvFunct3_encR (f7 : BitVec 7) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) : rvFunct3 (encR f7 rs2 rs1 f3 rd op) = f3 := by
  unfold rvFunct3 encR
  rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
    extract_append_lt _ _ (by omega), extract_append_hi]

private theorem rvRs1_encR (f7 : BitVec 7) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) : rvRs1 (encR f7 rs2 rs1 f3 rd op) = rs1 := by
  unfold rvRs1 encR
  rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega), extract_append_hi]

private theorem rvRs2_encR (f7 : BitVec 7) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) : rvRs2 (encR f7 rs2 rs1 f3 rd op) = rs2 := by
  unfold rvRs2 encR
  rw [extract_append_lt _ _ (by omega), extract_append_hi]

private theorem rvFunct7_encR (f7 : BitVec 7) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) : rvFunct7 (encR f7 rs2 rs1 f3 rd op) = f7 := by
  unfold rvFunct7 encR; rw [extract_append_hi]

private theorem rvOpcode_encU (imm20 : BitVec 20) (rd : BitVec 5) (op : BitVec 7) :
    rvOpcode (encU imm20 rd op) = op := by
  unfold rvOpcode encU; rw [extract_append_lt _ _ (by omega), extract_append_lo]

private theorem rvRd_encU (imm20 : BitVec 20) (rd : BitVec 5) (op : BitVec 7) :
    rvRd (encU imm20 rd op) = rd := by
  unfold rvRd encU; rw [extract_append_lt _ _ (by omega), extract_append_hi]

private theorem rvImmU_encU (imm20 : BitVec 20) (rd : BitVec 5) (op : BitVec 7) :
    rvImmU (encU imm20 rd op) = Int64.ofNat imm20.toNat := by
  unfold rvImmU encU; rw [extract_append_hi]

private theorem rvOpcode_encJ (imm21 : BitVec 21) (rd : BitVec 5) :
    rvOpcode (encJ imm21 rd) = opJal := by
  unfold rvOpcode encJ
  rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
    extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega), extract_append_lo]

private theorem rvRd_encJ (imm21 : BitVec 21) (rd : BitVec 5) :
    rvRd (encJ imm21 rd) = rd := by
  unfold rvRd encJ
  rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
    extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega), extract_append_hi]

private theorem rvImmJ_encJ (imm21 : BitVec 21) (rd : BitVec 5) (h0 : imm21.getLsbD 0 = false) :
    rvImmJ (encJ imm21 rd) = Int64.ofBitVec (imm21.signExtend 64) := by
  unfold rvImmJ encJ
  dsimp only
  rw [extract_append_hi,
    extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
    extract_append_lt _ _ (by omega), extract_append_hi,
    extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega), extract_append_hi,
    extract_append_lt _ _ (by omega), extract_append_hi]
  congr 2
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  match i, hi with
  | 0, _ => simp only [BitVec.getLsbD_zero, Nat.lt_add_left_iff_pos]; simpa using h0.symm
  | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _
  | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ => simp
  | _ + 21, hi => omega

private theorem rvOpcode_encB (imm13 : BitVec 13) (rs2 rs1 : BitVec 5) (f3 : BitVec 3) :
    rvOpcode (encB imm13 rs2 rs1 f3) = opBranch := by
  unfold rvOpcode encB
  rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
    extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
    extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega), extract_append_lo]

private theorem rvFunct3_encB (imm13 : BitVec 13) (rs2 rs1 : BitVec 5) (f3 : BitVec 3) :
    rvFunct3 (encB imm13 rs2 rs1 f3) = f3 := by
  unfold rvFunct3 encB
  rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
    extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega), extract_append_hi]

private theorem rvRs1_encB (imm13 : BitVec 13) (rs2 rs1 : BitVec 5) (f3 : BitVec 3) :
    rvRs1 (encB imm13 rs2 rs1 f3) = rs1 := by
  unfold rvRs1 encB
  rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
    extract_append_lt _ _ (by omega), extract_append_hi]

private theorem rvRs2_encB (imm13 : BitVec 13) (rs2 rs1 : BitVec 5) (f3 : BitVec 3) :
    rvRs2 (encB imm13 rs2 rs1 f3) = rs2 := by
  unfold rvRs2 encB
  rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega), extract_append_hi]

private theorem rvImmB_encB (imm13 : BitVec 13) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (h0 : imm13.getLsbD 0 = false) :
    rvImmB (encB imm13 rs2 rs1 f3) = Int64.ofBitVec (imm13.signExtend 64) := by
  unfold rvImmB encB
  dsimp only
  rw [extract_append_hi,
    extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
    extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
    extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega), extract_append_hi,
    extract_append_lt _ _ (by omega), extract_append_hi,
    extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
    extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
    extract_append_lt _ _ (by omega), extract_append_hi]
  congr 2
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  match i, hi with
  | 0, _ => simp only [BitVec.getLsbD_zero, Nat.lt_add_left_iff_pos]; simpa using h0.symm
  | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ => simp
  | _ + 13, hi => omega

/-! ## 3. Shared Properties of `picoExpandRvc` on Compressed Words -/

/-- `picoExpandRvc` preserves `m[6:0]` on every input word `m`. -/
theorem picoExpandRvc_lo7 (m : BitVec 32) :
    (picoExpandRvc m).extractLsb' 0 7 = m.extractLsb' 0 7 := by
  have h12 : ∀ (x : BitVec 20),
      (x ++ m.extractLsb' 0 12).extractLsb' 0 7 = m.extractLsb' 0 7 := fun x => by
    rw [extract_append_lt _ _ (by omega), extract_extract m (by omega)]
  have hI : ∀ (a : BitVec 12) (b : BitVec 5) (c : BitVec 3),
      (a ++ (b ++ (c ++ m.extractLsb' 0 12))).extractLsb' 0 7 = m.extractLsb' 0 7 := fun a b c => by
    rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
      extract_append_lt _ _ (by omega), extract_extract m (by omega)]
  have hR : ∀ (a : BitVec 7) (b : BitVec 10) (c : BitVec 3),
      (a ++ (b ++ (c ++ m.extractLsb' 0 12))).extractLsb' 0 7 = m.extractLsb' 0 7 := fun a b c => by
    rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
      extract_append_lt _ _ (by omega), extract_extract m (by omega)]
  have hS : ∀ (a : BitVec 7) (b : BitVec 10) (c : BitVec 3) (d : BitVec 5),
      (a ++ (b ++ (c ++ (d ++ m.extractLsb' 0 7)))).extractLsb' 0 7 = m.extractLsb' 0 7 :=
        fun a b c d => by
    rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
      extract_append_lt _ _ (by omega), extract_append_lo]
  have hB : ∀ (a : BitVec 1) (b : BitVec 6) (c : BitVec 10) (d : BitVec 3) (e : BitVec 4)
      (f : BitVec 1),
      (a ++ (b ++ (c ++ (d ++ (e ++ (f ++ m.extractLsb' 0 7)))))).extractLsb' 0 7 =
        m.extractLsb' 0 7 := fun a b c d e f => by
    rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
      extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
      extract_append_lt _ _ (by omega), extract_append_lo]
  rcases QuartzSimp.bv2_cases (m.extractLsb' 0 2) with hq | hq | hq | hq
  · rcases QuartzSimp.bv3_cases (m.extractLsb' 13 3) with hf | hf | hf | hf | hf | hf | hf | hf
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hI]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hI]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hS]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf]
  · rcases QuartzSimp.bv3_cases (m.extractLsb' 13 3) with hf | hf | hf | hf | hf | hf | hf | hf
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hI]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hI]
    · by_cases hr : m.extractLsb' 7 5 = 2#5
      · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hr, hI]
      · simp [picoExpandRvc, expandRvcMemEval, hq, hf, beq_false_of_ne hr, h12]
    · rcases QuartzSimp.bv2_cases (m.extractLsb' 10 2) with hs | hs | hs | hs
      · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hs, hR]
      · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hs, hR]
      · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hs, hI]
      · by_cases h10 : m.extractLsb' 10 3 = 3#3
        · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hs, h10, hR]
        · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hs, beq_false_of_ne h10]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hB]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hB]
  · rcases QuartzSimp.bv3_cases (m.extractLsb' 13 3) with hf | hf | hf | hf | hf | hf | hf | hf
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hR]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hI]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf]
    · rcases QuartzSimp.bv1_cases (m.extractLsb' 12 1) with hb | hb
      · by_cases hr2 : m.extractLsb' 2 5 = 0#5
        · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hb, hr2, hI]
        · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hb, beq_false_of_ne hr2, hR]
      · by_cases hr2 : m.extractLsb' 2 5 = 0#5
        · by_cases hrd : m.extractLsb' 7 5 = 0#5
          · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hb, hr2, hrd]
          · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hb, hr2, beq_false_of_ne hrd, hI]
        · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hb, beq_false_of_ne hr2, hR]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf, hS]
    · simp [picoExpandRvc, expandRvcMemEval, hq, hf]
  · simp [picoExpandRvc, expandRvcMemEval, hq]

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
  simp [decodeMulKind, isPcpiMulOpcode, hne]

private theorem bioDecode16_eq_some {m : BitVec 32} {ins : Instr}
    (hc : m.extractLsb' 0 2 ≠ 3#2) (hd : decode16 .RV32 (m.extractLsb' 0 16) = some ins)
    (hs : isBioSupportedOp ins.op = true) :
    bioDecode (m.extractLsb' 0 16) m =
      some { instr := ins, size := 2,
             raddr1 := (rvcDecodedRs (m.extractLsb' 0 16)).1,
             raddr2 := (rvcDecodedRs (m.extractLsb' 0 16)).2,
             ren1 := !isJalOp ins.op, ren2 := opRen2 ins.op,
             rd := bioDestReg ins.op .x0 } := by
  simp [bioDecode, hc, hd, hs]

private theorem bioDecode16_eq_some_explicit {m : BitVec 32} {ins : Instr}
    (j r2 : Bool) (rdOut : Option Reg)
    (hc : m.extractLsb' 0 2 ≠ 3#2) (hd : decode16 .RV32 (m.extractLsb' 0 16) = some ins)
    (hs : isBioSupportedOp ins.op = true)
    (hj : isJalOp ins.op = j) (hr2 : opRen2 ins.op = r2)
    (hrd : bioDestReg ins.op .x0 = rdOut) :
    bioDecode (m.extractLsb' 0 16) m =
      some { instr := ins, size := 2,
             raddr1 := (rvcDecodedRs (m.extractLsb' 0 16)).1,
             raddr2 := (rvcDecodedRs (m.extractLsb' 0 16)).2,
             ren1 := !j, ren2 := r2, rd := rdOut } := by
  rw [bioDecode16_eq_some hc hd hs, hj, hr2, hrd]

private theorem bioDecode16_eq_none_of_none {m : BitVec 32}
    (hc : m.extractLsb' 0 2 ≠ 3#2) (hd : decode16 .RV32 (m.extractLsb' 0 16) = none) :
    bioDecode (m.extractLsb' 0 16) m = none := by
  simp [bioDecode, hc, hd]

private theorem bioDecode16_eq_none_of_unsup {m : BitVec 32} {ins : Instr}
    (hc : m.extractLsb' 0 2 ≠ 3#2) (hd : decode16 .RV32 (m.extractLsb' 0 16) = some ins)
    (hu : isBioSupportedOp ins.op = false) :
    bioDecode (m.extractLsb' 0 16) m = none := by
  simp [bioDecode, hc, hd, hu]

private theorem extract_cI_f3 (imm12 : BitVec 12) (b : BitVec 5) (f3 : BitVec 3) (lo : BitVec 12) :
    ((imm12 ++ (b ++ (f3 ++ lo))).cast (by decide) : BitVec 32).extractLsb' 12 3 = f3 := by
  rw [BitVec.cast_eq, extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
    extract_append_hi]

private theorem extract_cI_imm (imm12 : BitVec 12) (b : BitVec 5) (f3 : BitVec 3) (lo : BitVec 12) :
    ((imm12 ++ (b ++ (f3 ++ lo))).cast (by decide) : BitVec 32).extractLsb' 20 12 = imm12 := by
  rw [BitVec.cast_eq, extract_append_hi]

private theorem extract_cR_f3 (f7 : BitVec 7) (b : BitVec 10) (f3 : BitVec 3) (lo : BitVec 12) :
    ((f7 ++ (b ++ (f3 ++ lo))).cast (by decide) : BitVec 32).extractLsb' 12 3 = f3 := by
  rw [BitVec.cast_eq, extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
    extract_append_hi]

private theorem extract_cR_f7 (f7 : BitVec 7) (b : BitVec 10) (f3 : BitVec 3) (lo : BitVec 12) :
    ((f7 ++ (b ++ (f3 ++ lo))).cast (by decide) : BitVec 32).extractLsb' 25 7 = f7 := by
  rw [BitVec.cast_eq, extract_append_hi]

private theorem extract_cS_f3 (hi7 : BitVec 7) (b : BitVec 10) (f3 : BitVec 3) (lo5 : BitVec 5)
    (lo7 : BitVec 7) :
    ((hi7 ++ (b ++ (f3 ++ (lo5 ++ lo7)))).cast (by decide) : BitVec 32).extractLsb' 12 3 = f3 := by
  rw [BitVec.cast_eq, extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
    extract_append_hi]

private theorem extract_cS_imm (imm12 : BitVec 12) (b : BitVec 10) (f3 : BitVec 3) (lo7 :
  BitVec 7) :
    let w : BitVec 32 :=
      (imm12.extractLsb' 5 7 ++ (b ++ (f3 ++ (imm12.extractLsb' 0 5 ++ lo7)))).cast (by decide)
    ((w.extractLsb' 25 7 ++ w.extractLsb' 7 5).cast (by decide) : BitVec 12) = imm12 := by
  intro w
  have hhi : w.extractLsb' 25 7 = imm12.extractLsb' 5 7 := by
    dsimp only [w]; rw [BitVec.cast_eq, extract_append_hi]
  have hlo : w.extractLsb' 7 5 = imm12.extractLsb' 0 5 := by
    dsimp only [w]
    rw [BitVec.cast_eq, extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
      extract_append_lt _ _ (by omega), extract_append_hi]
  rw [hhi, hlo]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h5 : i < 5
  · simp [h5]
  · have h7 : i - 5 < 7 := by omega
    have hadd : 5 + (i - 5) = i := by omega
    simp [h5, h7, hadd]

/-! ## 4. Quadrant 0 (`m[1:0] = 0#2`): `C.ADDI4SPN`, `C.LW`, `C.SW` -/

private theorem picoDecode16_q0 {m : BitVec 32} (hq : m.extractLsb' 0 2 = 0#2) :
    PicoDecodeExact m := by
  have hc : m.extractLsb' 0 2 ≠ 3#2 := by rw [hq]; decide
  have hfence : ((picoExpandRvc m).extractLsb' 0 7 == 0x0f#7) = false :=
    expand_op_ne_of_compr hc 0x0f#7 rfl
  have hmulN := decodeMulKind_of_compr hc
  rcases QuartzSimp.bv3_cases (m.extractLsb' 13 3) with
    hf | hf | hf | hf | hf | hf | hf | hf
  · -- f3 = 0: C.ADDI4SPN
    by_cases hnz : m.extractLsb' 5 8 = 0#8
    · have hnone : decode16 .RV32 (m.extractLsb' 0 16) = none := by
        simp [decode16, expandRvc, rvcLegal, hq, hf, hnz]
      unfold PicoDecodeExact
      rw [bioDecode16_eq_none_of_none hc hnone, picoDecodeAll_eq_direct]
      exact ⟨by simp [picoDecodeDirect, decodeStage1Eval, instrTrapEval, hq, hf, hnz, hfence],
        hmulN⟩
    · have hbnz : (m.extractLsb' 5 8 != 0#8) = true := by simp [bne, beq_false_of_ne hnz]
      let imm12 : BitVec 12 :=
        0#2 ++ (m.extractLsb' 7 4 ++ (m.extractLsb' 11 2 ++
          (m.extractLsb' 5 1 ++ (m.extractLsb' 6 1 ++ 0#2))))
      let r2p : BitVec 5 := 1#2 ++ m.extractLsb' 2 3
      have hexp : expandRvc .RV32 (m.extractLsb' 0 16) = some (encI imm12 2#5 0#3 r2p opImm) := by
        simp [expandRvc, rvcLegal, hq, hf, hbnz, imm12, r2p]
      have hd16 : decode16 .RV32 (m.extractLsb' 0 16) =
          some ⟨.ADDI (Reg.ofBitVec5 r2p) .x2 (.int64 (Int64.ofBitVec (imm12.signExtend 64)))⟩ := by
        unfold decode16; rw [hexp]; dsimp only [Option.bind]
        unfold decode32 decodeOpImm
        rw [rvOpcode_encI, rvFunct3_encI, rvRd_encI, rvRs1_encI, rvImmI_encI]; rfl
      have hmq : picoExpandRvc m =
          (imm12 ++ (m.extractLsb' 15 5 ++ (0#3 ++ m.extractLsb' 0 12))).cast (by decide) := by
        simp [picoExpandRvc, expandRvcMemEval, hq, hf, imm12]
      have hmq_f3 : (picoExpandRvc m).extractLsb' 12 3 = 0#3 := by
        rw [hmq]; exact extract_cI_f3 _ _ _ _
      have hmq_imm : (picoExpandRvc m).extractLsb' 20 12 = imm12 := by
        rw [hmq]; exact extract_cI_imm _ _ _ _
      unfold PicoDecodeExact
      rw [bioDecode16_eq_some_explicit false false
        (if Reg.ofBitVec5 r2p == .x0 then none else some (Reg.ofBitVec5 r2p)) hc hd16 rfl rfl rfl
          rfl, picoDecodeAll_eq_direct]
      refine ⟨?_, PicoOpSpec.aluImm .addi (Reg.ofBitVec5 r2p) .x2
        (Int64.ofBitVec (imm12.signExtend 64)) rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
      · simp [PicoPortsMatch, picoDecodeDirect, decodeStage1Eval, instrTrapEval, picoRen2,
          picoEffectiveRd, rvcDecodedRs, hq, hf, hbnz, hmq_f3, hfence,
          isMulOp, r2p, bv_ofBitVec5_eq_zero_iff, ofBv5_0, ofBv5_2]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, r2p, Reg.toBitVec5_ofBitVec5]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]; rfl
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hbnz, hmq_imm, bv_setWidth_sext_32_64]
      · simp [picoDecodeDirect, decodeStage1Eval, instrTrapEval, hq, hf, hbnz, hmq_f3, hfence]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hbnz, hmq_f3]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hbnz, hmq_f3]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
      · simp [PicoAluImmFlags, picoDecodeDirect, decodeStage1Eval, hq, hf, hbnz, hmq_f3]; decide
  · unfold PicoDecodeExact
    rw [bioDecode16_eq_none_of_none hc (by simp [decode16, expandRvc, rvcLegal, hq, hf]),
      picoDecodeAll_eq_direct]
    exact ⟨by simp [picoDecodeDirect, decodeStage1Eval, instrTrapEval, hq, hf, hfence], hmulN⟩
  · -- f3 = 2: C.LW
    let imm12 : BitVec 12 :=
      0#5 ++ (m.extractLsb' 5 1 ++ (m.extractLsb' 10 3 ++ (m.extractLsb' 6 1 ++ 0#2)))
    let r1p : BitVec 5 := 1#2 ++ m.extractLsb' 7 3
    let r2p : BitVec 5 := 1#2 ++ m.extractLsb' 2 3
    have hexp : expandRvc .RV32 (m.extractLsb' 0 16) = some (encI imm12 r1p 2#3 r2p opLoad) := by
      simp [expandRvc, rvcLegal, hq, hf, imm12, r1p, r2p]
    have hd16 : decode16 .RV32 (m.extractLsb' 0 16) =
        some ⟨.LW (Reg.ofBitVec5 r2p)
          { base := Reg.ofBitVec5 r1p,
            offset := .int64 (Int64.ofBitVec (imm12.signExtend 64)) }⟩ := by
      unfold decode16; rw [hexp]; dsimp only [Option.bind]
      unfold decode32 decodeLoad
      rw [rvOpcode_encI, rvFunct3_encI, rvRd_encI, rvRs1_encI, rvImmI_encI]; rfl
    have hmq : picoExpandRvc m =
        (imm12 ++ (m.extractLsb' 15 5 ++ (2#3 ++ m.extractLsb' 0 12))).cast (by decide) := by
      simp [picoExpandRvc, expandRvcMemEval, hq, hf, imm12]
    have hmq_f3 : (picoExpandRvc m).extractLsb' 12 3 = 2#3 := by
      rw [hmq]; exact extract_cI_f3 _ _ _ _
    have hmq_imm : (picoExpandRvc m).extractLsb' 20 12 = imm12 := by
      rw [hmq]; exact extract_cI_imm _ _ _ _
    unfold PicoDecodeExact
    rw [bioDecode16_eq_some_explicit false false
      (if Reg.ofBitVec5 r2p == .x0 then none else some (Reg.ofBitVec5 r2p)) hc hd16 rfl rfl rfl rfl,
        picoDecodeAll_eq_direct]
    refine ⟨?_, PicoOpSpec.load .lw (Reg.ofBitVec5 r2p) (Reg.ofBitVec5 r1p)
      (Int64.ofBitVec (imm12.signExtend 64)) rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · simp [PicoPortsMatch, picoDecodeDirect, decodeStage1Eval, instrTrapEval, picoRen2,
        picoEffectiveRd, rvcDecodedRs, hq, hf, hmq_f3, hfence,
        isMulOp, r2p, bv_ofBitVec5_eq_zero_iff, ofBv5_0]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, r2p, Reg.toBitVec5_ofBitVec5]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, r1p, Reg.toBitVec5_ofBitVec5]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hmq_imm, bv_setWidth_sext_32_64]
    · simp [picoDecodeDirect, decodeStage1Eval, instrTrapEval, hq, hf, hmq_f3, hfence]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
    · simp [PicoLoadFlags, picoDecodeDirect, decodeStage1Eval, hq, hf, hmq_f3]; decide
  · unfold PicoDecodeExact
    rw [bioDecode16_eq_none_of_none hc (by simp [decode16, expandRvc, rvcLegal, hq, hf]),
      picoDecodeAll_eq_direct]
    exact ⟨by simp [picoDecodeDirect, decodeStage1Eval, instrTrapEval, hq, hf, hfence], hmulN⟩
  · unfold PicoDecodeExact
    rw [bioDecode16_eq_none_of_none hc (by simp [decode16, expandRvc, rvcLegal, hq, hf]),
      picoDecodeAll_eq_direct]
    exact ⟨by simp [picoDecodeDirect, decodeStage1Eval, instrTrapEval, hq, hf, hfence], hmulN⟩
  · unfold PicoDecodeExact
    rw [bioDecode16_eq_none_of_none hc (by simp [decode16, expandRvc, rvcLegal, hq, hf]),
      picoDecodeAll_eq_direct]
    exact ⟨by simp [picoDecodeDirect, decodeStage1Eval, instrTrapEval, hq, hf, hfence], hmulN⟩
  · -- f3 = 6: C.SW
    let imm12 : BitVec 12 :=
      0#5 ++ (m.extractLsb' 5 1 ++ (m.extractLsb' 10 3 ++ (m.extractLsb' 6 1 ++ 0#2)))
    let r1p : BitVec 5 := 1#2 ++ m.extractLsb' 7 3
    let r2p : BitVec 5 := 1#2 ++ m.extractLsb' 2 3
    have hexp : expandRvc .RV32 (m.extractLsb' 0 16) = some (encS imm12 r2p r1p 2#3 opStore) := by
      simp [expandRvc, rvcLegal, hq, hf, imm12, r1p, r2p]
    have hd16 : decode16 .RV32 (m.extractLsb' 0 16) =
        some ⟨.SW (Reg.ofBitVec5 r2p)
          { base := Reg.ofBitVec5 r1p,
            offset := .int64 (Int64.ofBitVec (imm12.signExtend 64)) }⟩ := by
      unfold decode16; rw [hexp]; dsimp only [Option.bind]
      unfold decode32 decodeStore
      rw [rvOpcode_encS, rvFunct3_encS, rvRs1_encS, rvRs2_encS, rvImmS_encS]; rfl
    have hmq : picoExpandRvc m =
        (imm12.extractLsb' 5 7 ++ (m.extractLsb' 15 10 ++
          (2#3 ++ (imm12.extractLsb' 0 5 ++ m.extractLsb' 0 7)))).cast (by decide) := by
      simp [picoExpandRvc, expandRvcMemEval, hq, hf, imm12]
    have hmq_f3 : (picoExpandRvc m).extractLsb' 12 3 = 2#3 := by
      rw [hmq]; exact extract_cS_f3 _ _ _ _ _
    have hmq_imm : (((picoExpandRvc m).extractLsb' 25 7 ++ (picoExpandRvc m).extractLsb' 7 5).cast
        (by decide) : BitVec 12) = imm12 := by
      rw [hmq]; exact extract_cS_imm imm12 _ 2#3 _
    unfold PicoDecodeExact
    rw [bioDecode16_eq_some_explicit false true none hc hd16 rfl rfl rfl rfl,
      picoDecodeAll_eq_direct]
    refine ⟨?_, PicoOpSpec.store .sw (Reg.ofBitVec5 r1p) (Reg.ofBitVec5 r2p)
      (Int64.ofBitVec (imm12.signExtend 64)) rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · simp [PicoPortsMatch, picoDecodeDirect, decodeStage1Eval, instrTrapEval, picoRen2,
        picoEffectiveRd, rvcDecodedRs, hq, hf, hmq_f3, hfence,
        isMulOp]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, r1p, Reg.toBitVec5_ofBitVec5]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, r2p, Reg.toBitVec5_ofBitVec5]
    · simp only [picoDecodeDirect, decodeStage1Eval, hq, hf, hmq_imm]
      exact (bv_setWidth_signExtend_32_64 _).symm
    · simp [picoDecodeDirect, decodeStage1Eval, instrTrapEval, hq, hf, hmq_f3, hfence]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
    · simp [PicoStoreFlags, picoDecodeDirect, decodeStage1Eval, hq, hf, hmq_f3]; decide
  · unfold PicoDecodeExact
    rw [bioDecode16_eq_none_of_none hc (by simp [decode16, expandRvc, rvcLegal, hq, hf]),
      picoDecodeAll_eq_direct]
    exact ⟨by simp [picoDecodeDirect, decodeStage1Eval, instrTrapEval, hq, hf, hfence], hmulN⟩

/-! ## 5. Quadrant 1 (`m[1:0] = 1#2`) -/

private theorem picoDecode16_q1_f34 {m : BitVec 32} (hq : m.extractLsb' 0 2 = 1#2)
    (hf : m.extractLsb' 13 3 = 4#3) : PicoDecodeExact m := by
  have hc : m.extractLsb' 0 2 ≠ 3#2 := by rw [hq]; decide
  have hfence : ((picoExpandRvc m).extractLsb' 0 7 == 0x0f#7) = false :=
    expand_op_ne_of_compr hc 0x0f#7 rfl
  have hmulN := decodeMulKind_of_compr hc
  let r1p : BitVec 5 := 1#2 ++ m.extractLsb' 7 3
  let r2p : BitVec 5 := 1#2 ++ m.extractLsb' 2 3
  rcases QuartzSimp.bv2_cases (m.extractLsb' 10 2) with hsub | hsub | hsub | hsub
  · -- sub = 0: C.SRLI
    have h11 : m.extractLsb' 11 1 = 0#1 := by rw [bv_extract11_1_eq, hsub]; rfl
    rcases QuartzSimp.bv1_cases (m.extractLsb' 12 1) with hb12 | hb12
    · have h10_3 : m.extractLsb' 10 3 = 0#3 := by rw [bv_extract10_3_eq, hb12, hsub]; rfl
      have hm12 : m[12] = false := getLsbD_12_of_extract m 0#1 hb12
      have hexp : expandRvc .RV32 (m.extractLsb' 0 16) =
          some (encI (0#7 ++ m.extractLsb' 2 5) r1p 5#3 r1p opImm) := by
        simp [expandRvc, rvcLegal, hq, hf, hsub, hm12, r1p]
      have hd16 : decode16 .RV32 (m.extractLsb' 0 16) =
          some ⟨.SRLI (Reg.ofBitVec5 r1p) (Reg.ofBitVec5 r1p) (m.extractLsb' 2 5).toNat⟩ := by
        unfold decode16; rw [hexp]; dsimp only [Option.bind]
        unfold decode32 decodeOpImm
        rw [rvOpcode_encI, rvFunct3_encI, rvRd_encI, rvRs1_encI, rvFunct7_encI_sh,
          rvSh5_encI_sh]; rfl
      have hmq : picoExpandRvc m =
          (0#7 ++ (m.extractLsb' 15 10 ++ (5#3 ++ m.extractLsb' 0 12))).cast (by decide) := by
        simp [picoExpandRvc, expandRvcMemEval, hq, hf, hsub]
      have hmq_f3 : (picoExpandRvc m).extractLsb' 12 3 = 5#3 := by
        rw [hmq]; exact extract_cR_f3 _ _ _ _
      have hmq_f7 : (picoExpandRvc m).extractLsb' 25 7 = 0#7 := by
        rw [hmq]; exact extract_cR_f7 _ _ _ _
      unfold PicoDecodeExact
      rw [bioDecode16_eq_some_explicit false false
        (if Reg.ofBitVec5 r1p == .x0 then none else some (Reg.ofBitVec5 r1p)) hc hd16 rfl rfl rfl
          rfl, picoDecodeAll_eq_direct]
      refine ⟨?_, PicoOpSpec.shiftImm .srli (Reg.ofBitVec5 r1p) (Reg.ofBitVec5 r1p)
        (m.extractLsb' 2 5) rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
      · simp [PicoPortsMatch, picoDecodeDirect, decodeStage1Eval, instrTrapEval, picoRen2,
          picoEffectiveRd, rvcDecodedRs, hq, hf, hsub, h11, hb12, h10_3,
          hmq_f3, hmq_f7, hfence, isMulOp, r1p,
          bv_ofBitVec5_eq_zero_iff]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hsub, h11, hb12, h10_3, r1p,
          Reg.toBitVec5_ofBitVec5]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hsub, h11, hb12, h10_3, r1p,
          Reg.toBitVec5_ofBitVec5]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hsub, h11, hb12, h10_3]
      · simp [picoDecodeDirect, decodeStage1Eval, instrTrapEval, hq, hf, hsub, h11, hb12, h10_3,
          hmq_f3, hmq_f7, hfence]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hsub, h11, hb12, h10_3, hmq_f3]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hsub, h11, hb12, h10_3, hmq_f3, hmq_f7]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
      · simp [PicoShiftImmFlags, picoDecodeDirect, decodeStage1Eval, hq, hf, hsub, h11, hb12,
          h10_3, hmq_f3, hmq_f7]; decide
    · have h10_3 : m.extractLsb' 10 3 = 4#3 := by rw [bv_extract10_3_eq, hb12, hsub]; rfl
      have hm12 : m[12] = true := getLsbD_12_of_extract m 1#1 hb12
      unfold PicoDecodeExact
      rw [bioDecode16_eq_none_of_none hc (by simp [decode16, expandRvc, rvcLegal, hq, hf, hsub,
        hm12]),
        picoDecodeAll_eq_direct]
      exact ⟨by simp [picoDecodeDirect, decodeStage1Eval, instrTrapEval, hq, hf, hsub, h11, hb12,
        h10_3, hfence], hmulN⟩
  · -- sub = 1: C.SRAI
    have h11 : m.extractLsb' 11 1 = 0#1 := by rw [bv_extract11_1_eq, hsub]; rfl
    rcases QuartzSimp.bv1_cases (m.extractLsb' 12 1) with hb12 | hb12
    · have h10_3 : m.extractLsb' 10 3 = 1#3 := by rw [bv_extract10_3_eq, hb12, hsub]; rfl
      have hm12 : m[12] = false := getLsbD_12_of_extract m 0#1 hb12
      have hexp : expandRvc .RV32 (m.extractLsb' 0 16) =
          some (encI (0x20#7 ++ m.extractLsb' 2 5) r1p 5#3 r1p opImm) := by
        simp [expandRvc, rvcLegal, hq, hf, hsub, hm12, r1p]
      have hd16 : decode16 .RV32 (m.extractLsb' 0 16) =
          some ⟨.SRAI (Reg.ofBitVec5 r1p) (Reg.ofBitVec5 r1p) (m.extractLsb' 2 5).toNat⟩ := by
        unfold decode16; rw [hexp]; dsimp only [Option.bind]
        unfold decode32 decodeOpImm
        rw [rvOpcode_encI, rvFunct3_encI, rvRd_encI, rvRs1_encI, rvFunct7_encI_sh,
          rvSh5_encI_sh]; rfl
      have hmq : picoExpandRvc m =
          (0x20#7 ++ (m.extractLsb' 15 10 ++ (5#3 ++ m.extractLsb' 0 12))).cast (by decide) := by
        simp [picoExpandRvc, expandRvcMemEval, hq, hf, hsub]
      have hmq_f3 : (picoExpandRvc m).extractLsb' 12 3 = 5#3 := by
        rw [hmq]; exact extract_cR_f3 _ _ _ _
      have hmq_f7 : (picoExpandRvc m).extractLsb' 25 7 = 0x20#7 := by
        rw [hmq]; exact extract_cR_f7 _ _ _ _
      unfold PicoDecodeExact
      rw [bioDecode16_eq_some_explicit false false
        (if Reg.ofBitVec5 r1p == .x0 then none else some (Reg.ofBitVec5 r1p)) hc hd16 rfl rfl rfl
          rfl, picoDecodeAll_eq_direct]
      refine ⟨?_, PicoOpSpec.shiftImm .srai (Reg.ofBitVec5 r1p) (Reg.ofBitVec5 r1p)
        (m.extractLsb' 2 5) rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
      · simp [PicoPortsMatch, picoDecodeDirect, decodeStage1Eval, instrTrapEval, picoRen2,
          picoEffectiveRd, rvcDecodedRs, hq, hf, hsub, h11, hb12, h10_3,
          hmq_f3, hmq_f7, hfence, isMulOp, r1p,
          bv_ofBitVec5_eq_zero_iff]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hsub, h11, hb12, h10_3, r1p,
          Reg.toBitVec5_ofBitVec5]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hsub, h11, hb12, h10_3, r1p,
          Reg.toBitVec5_ofBitVec5]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hsub, h11, hb12, h10_3]
      · simp [picoDecodeDirect, decodeStage1Eval, instrTrapEval, hq, hf, hsub, h11, hb12, h10_3,
          hmq_f3, hmq_f7, hfence]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hsub, h11, hb12, h10_3, hmq_f3]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hsub, h11, hb12, h10_3, hmq_f3, hmq_f7]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
      · simp [PicoShiftImmFlags, picoDecodeDirect, decodeStage1Eval, hq, hf, hsub, h11, hb12,
          h10_3, hmq_f3, hmq_f7]; decide
    · have h10_3 : m.extractLsb' 10 3 = 5#3 := by rw [bv_extract10_3_eq, hb12, hsub]; rfl
      have hm12 : m[12] = true := getLsbD_12_of_extract m 1#1 hb12
      unfold PicoDecodeExact
      rw [bioDecode16_eq_none_of_none hc (by simp [decode16, expandRvc, rvcLegal, hq, hf, hsub,
        hm12]),
        picoDecodeAll_eq_direct]
      exact ⟨by simp [picoDecodeDirect, decodeStage1Eval, instrTrapEval, hq, hf, hsub, h11, hb12,
        h10_3, hfence], hmulN⟩
  · -- sub = 2: C.ANDI
    have h11 : m.extractLsb' 11 1 = 1#1 := by rw [bv_extract11_1_eq, hsub]; rfl
    have h10_3_ne : (m.extractLsb' 10 3 == 3#3) = false := by
      rw [bv_extract10_3_eq, hsub]; generalize m.extractLsb' 12 1 = b; revert b; decide
    let ciImm : BitVec 12 := (m.extractLsb' 12 1 ++ m.extractLsb' 2 5).signExtend 12
    have hexp : expandRvc .RV32 (m.extractLsb' 0 16) = some (encI ciImm r1p 7#3 r1p opImm) := by
      simp [expandRvc, rvcLegal, hq, hf, hsub, ciImm, r1p]
    have hd16 : decode16 .RV32 (m.extractLsb' 0 16) =
        some ⟨.ANDI (Reg.ofBitVec5 r1p) (Reg.ofBitVec5 r1p)
          (.int64 (Int64.ofBitVec (ciImm.signExtend 64)))⟩ := by
      unfold decode16; rw [hexp]; dsimp only [Option.bind]
      unfold decode32 decodeOpImm
      rw [rvOpcode_encI, rvFunct3_encI, rvRd_encI, rvRs1_encI, rvImmI_encI]; rfl
    have hmq : picoExpandRvc m =
        (ciImm ++ (m.extractLsb' 15 5 ++ (7#3 ++ m.extractLsb' 0 12))).cast (by decide) := by
      simp [picoExpandRvc, expandRvcMemEval, hq, hf, hsub, ciImm]
    have hmq_f3 : (picoExpandRvc m).extractLsb' 12 3 = 7#3 := by
      rw [hmq]; exact extract_cI_f3 _ _ _ _
    have hmq_imm : (picoExpandRvc m).extractLsb' 20 12 = ciImm := by
      rw [hmq]; exact extract_cI_imm _ _ _ _
    unfold PicoDecodeExact
    rw [bioDecode16_eq_some_explicit false false
      (if Reg.ofBitVec5 r1p == .x0 then none else some (Reg.ofBitVec5 r1p)) hc hd16 rfl rfl rfl rfl,
        picoDecodeAll_eq_direct]
    refine ⟨?_, PicoOpSpec.aluImm .andi (Reg.ofBitVec5 r1p) (Reg.ofBitVec5 r1p)
      (Int64.ofBitVec (ciImm.signExtend 64)) rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · simp [PicoPortsMatch, picoDecodeDirect, decodeStage1Eval, instrTrapEval, picoRen2,
        picoEffectiveRd, rvcDecodedRs, hq, hf, hsub, h11, h10_3_ne,
        hmq_f3, hfence, isMulOp, r1p, bv_ofBitVec5_eq_zero_iff, ofBv5_0]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hsub, h11, h10_3_ne, r1p,
        Reg.toBitVec5_ofBitVec5]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hsub, h11, h10_3_ne, r1p,
        Reg.toBitVec5_ofBitVec5]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hsub, h11, h10_3_ne, hmq_imm,
        bv_setWidth_sext_32_64]
    · simp [picoDecodeDirect, decodeStage1Eval, instrTrapEval, hq, hf, hsub, h11, h10_3_ne,
        hmq_f3, hfence]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hsub, h11, h10_3_ne, hmq_f3]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hsub, h11, h10_3_ne, hmq_f3]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
    · simp [PicoAluImmFlags, picoDecodeDirect, decodeStage1Eval, hq, hf, hsub, h11, h10_3_ne,
        hmq_f3]; decide
  · -- sub = 3: C.SUB/XOR/OR/AND
    have h11 : m.extractLsb' 11 1 = 1#1 := by rw [bv_extract11_1_eq, hsub]; rfl
    rcases QuartzSimp.bv1_cases (m.extractLsb' 12 1) with hb12 | hb12
    · have h10_3 : m.extractLsb' 10 3 = 3#3 := by rw [bv_extract10_3_eq, hb12, hsub]; rfl
      have hm12 : m[12] = false := getLsbD_12_of_extract m 0#1 hb12
      have hgoCa : ∀ (k : PicoAluRegKind) (f3 : BitVec 3) (f7 : BitVec 7),
          decode16 .RV32 (m.extractLsb' 0 16) =
            some ⟨k.toOp (Reg.ofBitVec5 r1p) (Reg.ofBitVec5 r1p) (Reg.ofBitVec5 r2p)⟩ →
          (picoExpandRvc m).extractLsb' 12 3 = f3 →
          (picoExpandRvc m).extractLsb' 25 7 = f7 →
          PicoAluRegFlags (picoDecodeDirect (decodeStage1Eval m) (picoExpandRvc m)) k →
          instrTrapEval (picoDecodeDirect (decodeStage1Eval m) (picoExpandRvc m)) = 0#1 →
          PicoDecodeExact m := by
        intro k _ _ hd16 _ _ hfl htr
        have hsup : isBioSupportedOp (k.toOp (Reg.ofBitVec5 r1p) (Reg.ofBitVec5 r1p)
            (Reg.ofBitVec5 r2p)) = true := by cases k <;> rfl
        have hjal : isJalOp (k.toOp (Reg.ofBitVec5 r1p) (Reg.ofBitVec5 r1p)
            (Reg.ofBitVec5 r2p)) = false := by cases k <;> rfl
        have hren2 : opRen2 (k.toOp (Reg.ofBitVec5 r1p) (Reg.ofBitVec5 r1p)
            (Reg.ofBitVec5 r2p)) = true := by cases k <;> rfl
        have hrd : bioDestReg (k.toOp (Reg.ofBitVec5 r1p) (Reg.ofBitVec5 r1p)
            (Reg.ofBitVec5 r2p)) .x0 =
            if Reg.ofBitVec5 r1p == .x0 then none else some (Reg.ofBitVec5 r1p) := by
          cases k <;> rfl
        have hmul : isMulOp (k.toOp (Reg.ofBitVec5 r1p) (Reg.ofBitVec5 r1p)
            (Reg.ofBitVec5 r2p)) = false := by cases k <;> rfl
        unfold PicoDecodeExact
        rw [bioDecode16_eq_some hc hd16 hsup, picoDecodeAll_eq_direct]
        refine ⟨?_, PicoOpSpec.aluReg k (Reg.ofBitVec5 r1p) (Reg.ofBitVec5 r1p)
          (Reg.ofBitVec5 r2p) rfl ?_ ?_ ?_ htr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hfl⟩
        · unfold PicoPortsMatch
          rw [hjal, hren2, hrd, hmul, htr]
          simp [picoDecodeDirect, decodeStage1Eval, picoRen2, picoEffectiveRd, rvcDecodedRs,
            hq, hf, hsub, h11, hb12, h10_3, r1p, bv_ofBitVec5_eq_zero_iff]
        · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hsub, h11, hb12, h10_3, r1p,
            Reg.toBitVec5_ofBitVec5]
        · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hsub, h11, hb12, h10_3, r1p,
            Reg.toBitVec5_ofBitVec5]
        · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hsub, h11, hb12, h10_3, r2p,
            Reg.toBitVec5_ofBitVec5]
        all_goals simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hsub, h11, hb12, h10_3]
      rcases QuartzSimp.bv2_cases (m.extractLsb' 5 2) with hc5 | hc5 | hc5 | hc5
      · have hmq : picoExpandRvc m =
            (0x20#7 ++ (m.extractLsb' 15 10 ++ (0#3 ++ m.extractLsb' 0 12))).cast (by decide) := by
          simp [picoExpandRvc, expandRvcMemEval, hq, hf, hsub, h10_3, hc5]
        have hf3 : (picoExpandRvc m).extractLsb' 12 3 = 0#3 := by
          rw [hmq]; exact extract_cR_f3 _ _ _ _
        have hf7 : (picoExpandRvc m).extractLsb' 25 7 = 0x20#7 := by
          rw [hmq]; exact extract_cR_f7 _ _ _ _
        exact hgoCa .sub 0#3 0x20#7 (by
            have hexp : expandRvc .RV32 (m.extractLsb' 0 16) =
              some (encR 0x20#7 r2p r1p 0#3 r1p opReg) := by
              simp [expandRvc, rvcLegal, hq, hf, hsub, hm12, hc5, r1p, r2p]
            unfold decode16; rw [hexp]; dsimp only [Option.bind]
            unfold decode32 decodeOpReg
            rw [rvOpcode_encR, rvFunct7_encR, rvFunct3_encR, rvRd_encR, rvRs1_encR,
              rvRs2_encR]; rfl)
          hf3 hf7
          (by simp [PicoAluRegFlags, picoDecodeDirect, decodeStage1Eval, hq, hf, hsub, h11, hb12,
            h10_3, hf3, hf7]; decide)
          (by simp [picoDecodeDirect, decodeStage1Eval, instrTrapEval, hq, hf, hsub, h11, hb12,
            h10_3, hf3, hf7, hfence])
      · have hmq : picoExpandRvc m =
            (0#7 ++ (m.extractLsb' 15 10 ++ (4#3 ++ m.extractLsb' 0 12))).cast (by decide) := by
          simp [picoExpandRvc, expandRvcMemEval, hq, hf, hsub, h10_3, hc5]
        have hf3 : (picoExpandRvc m).extractLsb' 12 3 = 4#3 := by
          rw [hmq]; exact extract_cR_f3 _ _ _ _
        have hf7 : (picoExpandRvc m).extractLsb' 25 7 = 0#7 := by
          rw [hmq]; exact extract_cR_f7 _ _ _ _
        exact hgoCa .xor 4#3 0#7 (by
            have hexp : expandRvc .RV32 (m.extractLsb' 0 16) =
              some (encR 0#7 r2p r1p 4#3 r1p opReg) := by
              simp [expandRvc, rvcLegal, hq, hf, hsub, hm12, hc5, r1p, r2p]
            unfold decode16; rw [hexp]; dsimp only [Option.bind]
            unfold decode32 decodeOpReg
            rw [rvOpcode_encR, rvFunct7_encR, rvFunct3_encR, rvRd_encR, rvRs1_encR,
              rvRs2_encR]; rfl)
          hf3 hf7
          (by simp [PicoAluRegFlags, picoDecodeDirect, decodeStage1Eval, hq, hf, hsub, h11, hb12,
            h10_3, hf3, hf7]; decide)
          (by simp [picoDecodeDirect, decodeStage1Eval, instrTrapEval, hq, hf, hsub, h11, hb12,
            h10_3, hf3, hf7, hfence])
      · have hmq : picoExpandRvc m =
            (0#7 ++ (m.extractLsb' 15 10 ++ (6#3 ++ m.extractLsb' 0 12))).cast (by decide) := by
          simp [picoExpandRvc, expandRvcMemEval, hq, hf, hsub, h10_3, hc5]
        have hf3 : (picoExpandRvc m).extractLsb' 12 3 = 6#3 := by
          rw [hmq]; exact extract_cR_f3 _ _ _ _
        have hf7 : (picoExpandRvc m).extractLsb' 25 7 = 0#7 := by
          rw [hmq]; exact extract_cR_f7 _ _ _ _
        exact hgoCa .or 6#3 0#7 (by
            have hexp : expandRvc .RV32 (m.extractLsb' 0 16) =
              some (encR 0#7 r2p r1p 6#3 r1p opReg) := by
              simp [expandRvc, rvcLegal, hq, hf, hsub, hm12, hc5, r1p, r2p]
            unfold decode16; rw [hexp]; dsimp only [Option.bind]
            unfold decode32 decodeOpReg
            rw [rvOpcode_encR, rvFunct7_encR, rvFunct3_encR, rvRd_encR, rvRs1_encR,
              rvRs2_encR]; rfl)
          hf3 hf7
          (by simp [PicoAluRegFlags, picoDecodeDirect, decodeStage1Eval, hq, hf, hsub, h11, hb12,
            h10_3, hf3, hf7]; decide)
          (by simp [picoDecodeDirect, decodeStage1Eval, instrTrapEval, hq, hf, hsub, h11, hb12,
            h10_3, hf3, hf7, hfence])
      · have hmq : picoExpandRvc m =
            (0#7 ++ (m.extractLsb' 15 10 ++ (7#3 ++ m.extractLsb' 0 12))).cast (by decide) := by
          simp [picoExpandRvc, expandRvcMemEval, hq, hf, hsub, h10_3, hc5]
        have hf3 : (picoExpandRvc m).extractLsb' 12 3 = 7#3 := by
          rw [hmq]; exact extract_cR_f3 _ _ _ _
        have hf7 : (picoExpandRvc m).extractLsb' 25 7 = 0#7 := by
          rw [hmq]; exact extract_cR_f7 _ _ _ _
        exact hgoCa .and 7#3 0#7 (by
            have hexp : expandRvc .RV32 (m.extractLsb' 0 16) =
              some (encR 0#7 r2p r1p 7#3 r1p opReg) := by
              simp [expandRvc, rvcLegal, hq, hf, hsub, hm12, hc5, r1p, r2p]
            unfold decode16; rw [hexp]; dsimp only [Option.bind]
            unfold decode32 decodeOpReg
            rw [rvOpcode_encR, rvFunct7_encR, rvFunct3_encR, rvRd_encR, rvRs1_encR,
              rvRs2_encR]; rfl)
          hf3 hf7
          (by simp [PicoAluRegFlags, picoDecodeDirect, decodeStage1Eval, hq, hf, hsub, h11, hb12,
            h10_3, hf3, hf7]; decide)
          (by simp [picoDecodeDirect, decodeStage1Eval, instrTrapEval, hq, hf, hsub, h11, hb12,
            h10_3, hf3, hf7, hfence])
    · have h10_3 : m.extractLsb' 10 3 = 7#3 := by rw [bv_extract10_3_eq, hb12, hsub]; rfl
      have hm12 : m[12] = true := getLsbD_12_of_extract m 1#1 hb12
      unfold PicoDecodeExact
      rw [bioDecode16_eq_none_of_none hc (by simp [decode16, expandRvc, rvcLegal, hq, hf, hsub,
        hm12]),
        picoDecodeAll_eq_direct]
      exact ⟨by simp [picoDecodeDirect, decodeStage1Eval, instrTrapEval, hq, hf, hsub, h11, hb12,
        h10_3, hfence], hmulN⟩

private theorem picoDecode16_q1 {m : BitVec 32} (hq : m.extractLsb' 0 2 = 1#2) :
    PicoDecodeExact m := by
  have hc : m.extractLsb' 0 2 ≠ 3#2 := by rw [hq]; decide
  have hfence : ((picoExpandRvc m).extractLsb' 0 7 == 0x0f#7) = false :=
    expand_op_ne_of_compr hc 0x0f#7 rfl
  have hmulN := decodeMulKind_of_compr hc
  let rd5 : BitVec 5 := m.extractLsb' 7 5
  let r1p : BitVec 5 := 1#2 ++ m.extractLsb' 7 3
  let ciImm : BitVec 12 := (m.extractLsb' 12 1 ++ m.extractLsb' 2 5).signExtend 12
  rcases QuartzSimp.bv3_cases (m.extractLsb' 13 3) with
    hf | hf | hf | hf | hf | hf | hf | hf
  · -- f3 = 0: C.NOP / C.ADDI
    have hexp : expandRvc .RV32 (m.extractLsb' 0 16) = some (encI ciImm rd5 0#3 rd5 opImm) := by
      simp [expandRvc, rvcLegal, hq, hf, ciImm, rd5]
    have hd16 : decode16 .RV32 (m.extractLsb' 0 16) =
        some ⟨.ADDI (Reg.ofBitVec5 rd5) (Reg.ofBitVec5 rd5)
          (.int64 (Int64.ofBitVec (ciImm.signExtend 64)))⟩ := by
      unfold decode16; rw [hexp]; dsimp only [Option.bind]
      unfold decode32 decodeOpImm
      rw [rvOpcode_encI, rvFunct3_encI, rvRd_encI, rvRs1_encI, rvImmI_encI]; rfl
    have hmq : picoExpandRvc m =
        (ciImm ++ (m.extractLsb' 15 5 ++ (0#3 ++ m.extractLsb' 0 12))).cast (by decide) := by
      simp [picoExpandRvc, expandRvcMemEval, hq, hf, ciImm]
    have hmq_f3 : (picoExpandRvc m).extractLsb' 12 3 = 0#3 := by
      rw [hmq]; exact extract_cI_f3 _ _ _ _
    have hmq_imm : (picoExpandRvc m).extractLsb' 20 12 = ciImm := by
      rw [hmq]; exact extract_cI_imm _ _ _ _
    unfold PicoDecodeExact
    rw [bioDecode16_eq_some_explicit false false
      (if Reg.ofBitVec5 rd5 == .x0 then none else some (Reg.ofBitVec5 rd5)) hc hd16 rfl rfl rfl rfl,
        picoDecodeAll_eq_direct]
    refine ⟨?_, PicoOpSpec.aluImm .addi (Reg.ofBitVec5 rd5) (Reg.ofBitVec5 rd5)
      (Int64.ofBitVec (ciImm.signExtend 64)) rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · simp [PicoPortsMatch, picoDecodeDirect, decodeStage1Eval, instrTrapEval, picoRen2,
        picoEffectiveRd, rvcDecodedRs, hq, hf, hmq_f3, hfence,
        isMulOp, rd5, bv_ofBitVec5_eq_zero_iff, ofBv5_0]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, rd5, Reg.toBitVec5_ofBitVec5]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, rd5, Reg.toBitVec5_ofBitVec5]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hmq_imm, bv_setWidth_sext_32_64]
    · simp [picoDecodeDirect, decodeStage1Eval, instrTrapEval, hq, hf, hmq_f3, hfence]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hmq_f3]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hmq_f3]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
    · simp [PicoAluImmFlags, picoDecodeDirect, decodeStage1Eval, hq, hf, hmq_f3]; decide
  · -- f3 = 1: C.JAL
    let jImm21 : BitVec 21 := BitVec.signExtend 21
      (m.extractLsb' 12 1 ++ (m.extractLsb' 8 1 ++ (m.extractLsb' 9 2 ++
        (m.extractLsb' 6 1 ++ (m.extractLsb' 7 1 ++ (m.extractLsb' 2 1 ++
          (m.extractLsb' 11 1 ++ (m.extractLsb' 3 3 ++ 0#1))))))))
    have h0 : jImm21.getLsbD 0 = false := by
      have hassoc : m.extractLsb' 12 1 ++ (m.extractLsb' 8 1 ++ (m.extractLsb' 9 2 ++
          (m.extractLsb' 6 1 ++ (m.extractLsb' 7 1 ++ (m.extractLsb' 2 1 ++
            (m.extractLsb' 11 1 ++ (m.extractLsb' 3 3 ++ 0#1))))))) =
          ((m.extractLsb' 12 1 ++ (m.extractLsb' 8 1 ++ (m.extractLsb' 9 2 ++
            (m.extractLsb' 6 1 ++ (m.extractLsb' 7 1 ++ (m.extractLsb' 2 1 ++
              (m.extractLsb' 11 1 ++ m.extractLsb' 3 3))))))).cast (by decide) : BitVec 11) ++
                0#1 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_append, BitVec.getLsbD_cast]
        match i, hi with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ => rfl
        | _ + 12, hi => omega
      dsimp only [jImm21]; rw [hassoc]; exact bv_sext_lsb0_of_app0 _ (by decide)
    have hexp : expandRvc .RV32 (m.extractLsb' 0 16) = some (encJ jImm21 1#5) := by
      simp [expandRvc, rvcLegal, hq, hf, jImm21]
    have hd16 : decode16 .RV32 (m.extractLsb' 0 16) =
        some ⟨.JAL .x1 (.int64 (Int64.ofBitVec (jImm21.signExtend 64)))⟩ := by
      unfold decode16; rw [hexp]; dsimp only [Option.bind]
      unfold decode32; rw [rvOpcode_encJ, rvRd_encJ, rvImmJ_encJ jImm21 1#5 h0]; rfl
    unfold PicoDecodeExact
    rw [bioDecode16_eq_some_explicit true false (some .x1) hc hd16 rfl rfl rfl rfl,
      picoDecodeAll_eq_direct]
    refine ⟨?_, PicoOpSpec.jal .x1 (Int64.ofBitVec (jImm21.signExtend 64)) rfl ?_ ?_ ?_⟩
    · simp [PicoPortsMatch, picoDecodeDirect, decodeStage1Eval, instrTrapEval, picoRen2,
        picoEffectiveRd, rvcDecodedRs, hq, hf, hfence,
        isMulOp]; decide
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]; rfl
    · simp only [picoDecodeDirect, decodeStage1Eval, hq, hf, jImm21]
      exact bv_c_jal_imm_eq m
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
  · -- f3 = 2: C.LI
    have hexp : expandRvc .RV32 (m.extractLsb' 0 16) = some (encI ciImm 0#5 0#3 rd5 opImm) := by
      simp [expandRvc, rvcLegal, hq, hf, ciImm, rd5]
    have hd16 : decode16 .RV32 (m.extractLsb' 0 16) =
        some ⟨.ADDI (Reg.ofBitVec5 rd5) .x0 (.int64 (Int64.ofBitVec (ciImm.signExtend 64)))⟩ := by
      unfold decode16; rw [hexp]; dsimp only [Option.bind]
      unfold decode32 decodeOpImm
      rw [rvOpcode_encI, rvFunct3_encI, rvRd_encI, rvRs1_encI, rvImmI_encI]; rfl
    have hmq : picoExpandRvc m =
        (ciImm ++ (m.extractLsb' 15 5 ++ (0#3 ++ m.extractLsb' 0 12))).cast (by decide) := by
      simp [picoExpandRvc, expandRvcMemEval, hq, hf, ciImm]
    have hmq_f3 : (picoExpandRvc m).extractLsb' 12 3 = 0#3 := by
      rw [hmq]; exact extract_cI_f3 _ _ _ _
    have hmq_imm : (picoExpandRvc m).extractLsb' 20 12 = ciImm := by
      rw [hmq]; exact extract_cI_imm _ _ _ _
    unfold PicoDecodeExact
    rw [bioDecode16_eq_some_explicit false false
      (if Reg.ofBitVec5 rd5 == .x0 then none else some (Reg.ofBitVec5 rd5)) hc hd16 rfl rfl rfl rfl,
        picoDecodeAll_eq_direct]
    refine ⟨?_, PicoOpSpec.aluImm .addi (Reg.ofBitVec5 rd5) .x0
      (Int64.ofBitVec (ciImm.signExtend 64)) rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · simp [PicoPortsMatch, picoDecodeDirect, decodeStage1Eval, instrTrapEval, picoRen2,
        picoEffectiveRd, rvcDecodedRs, hq, hf, hmq_f3, hfence,
        isMulOp, rd5, bv_ofBitVec5_eq_zero_iff, ofBv5_0]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, rd5, Reg.toBitVec5_ofBitVec5]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]; rfl
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hmq_imm, bv_setWidth_sext_32_64]
    · simp [picoDecodeDirect, decodeStage1Eval, instrTrapEval, hq, hf, hmq_f3, hfence]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hmq_f3]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hmq_f3]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
    · simp [PicoAluImmFlags, picoDecodeDirect, decodeStage1Eval, hq, hf, hmq_f3]; decide
  · -- f3 = 3: C.ADDI16SP / C.LUI
    cases hnz : ((m.extractLsb' 12 1 != 0#1) || (m.extractLsb' 2 5 != 0#5))
    · have hnz6 : (m.extractLsb' 12 1 ++ m.extractLsb' 2 5 != 0#6) = false := by
        rw [bv1_app_bv5_ne_zero, hnz]
      unfold PicoDecodeExact
      rw [bioDecode16_eq_none_of_none hc (by simp [decode16, expandRvc, rvcLegal, hq, hf, hnz6]),
        picoDecodeAll_eq_direct]
      exact ⟨by simp [picoDecodeDirect, decodeStage1Eval, instrTrapEval, hq, hf, hnz, hfence],
        hmulN⟩
    · have hnz6 : (m.extractLsb' 12 1 ++ m.extractLsb' 2 5 != 0#6) = true := by
        rw [bv1_app_bv5_ne_zero, hnz]
      by_cases hrd2 : m.extractLsb' 7 5 = 2#5
      · -- C.ADDI16SP
        let imm12 : BitVec 12 := BitVec.signExtend 8
          (m.extractLsb' 12 1 ++ (m.extractLsb' 3 2 ++ (m.extractLsb' 5 1 ++
            (m.extractLsb' 2 1 ++ m.extractLsb' 6 1)))) ++ 0#4
        have hexp : expandRvc .RV32 (m.extractLsb' 0 16) = some (encI imm12 2#5 0#3 2#5 opImm) := by
          simp [expandRvc, rvcLegal, hq, hf, hnz6, hrd2, imm12]
        have hd16 : decode16 .RV32 (m.extractLsb' 0 16) =
            some ⟨.ADDI .x2 .x2 (.int64 (Int64.ofBitVec (imm12.signExtend 64)))⟩ := by
          unfold decode16; rw [hexp]; dsimp only [Option.bind]
          unfold decode32 decodeOpImm
          rw [rvOpcode_encI, rvFunct3_encI, rvRd_encI, rvRs1_encI, rvImmI_encI]; rfl
        have hmq : picoExpandRvc m =
            (imm12 ++ (m.extractLsb' 15 5 ++ (0#3 ++ m.extractLsb' 0 12))).cast (by decide) := by
          simp only [picoExpandRvc, expandRvcMemEval, hq, hf, hrd2, imm12, BitVec.cast_eq]
          simp only [beq_self_eq_true, ↓reduceIte, Bool.and_true, QuartzSimp.bv1_one_ne_zero]
          have hne0 : (1#2 == 0#2) = false := rfl
          have hf0 : (3#3 == 0#3) = false := rfl
          have hf2 : (3#3 == 2#3) = false := rfl
          simp only [hne0, hf0, hf2, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
          rw [bv_extract_cImm16_addi16]
        have hmq_f3 : (picoExpandRvc m).extractLsb' 12 3 = 0#3 := by
          rw [hmq]; exact extract_cI_f3 _ _ _ _
        have hmq_imm : (picoExpandRvc m).extractLsb' 20 12 = imm12 := by
          rw [hmq]; exact extract_cI_imm _ _ _ _
        unfold PicoDecodeExact
        rw [bioDecode16_eq_some_explicit false false (some .x2) hc hd16 rfl rfl rfl rfl,
          picoDecodeAll_eq_direct]
        refine ⟨?_, PicoOpSpec.aluImm .addi .x2 .x2 (Int64.ofBitVec (imm12.signExtend 64))
          rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
        · simp [PicoPortsMatch, picoDecodeDirect, decodeStage1Eval, instrTrapEval, picoRen2,
            picoEffectiveRd, rvcDecodedRs, hq, hf, hnz, hrd2, hmq_f3, hfence,
            isMulOp]; decide
        · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hnz, hrd2]; rfl
        · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hnz, hrd2]; rfl
        · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hnz, hrd2, hmq_imm,
            bv_setWidth_sext_32_64]
        · simp [picoDecodeDirect, decodeStage1Eval, instrTrapEval, hq, hf, hnz, hrd2, hmq_f3,
            hfence]
        · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
        · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
        · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hnz, hrd2]
        · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
        · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hnz, hrd2, hmq_f3]
        · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hnz, hrd2, hmq_f3]
        · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
        · simp [PicoAluImmFlags, picoDecodeDirect, decodeStage1Eval, hq, hf, hnz, hrd2,
            hmq_f3]; decide
      · -- C.LUI
        have hbrd2 : (m.extractLsb' 7 5 == 2#5) = false := beq_false_of_ne hrd2
        have hbrd2n : (m.extractLsb' 7 5 != 2#5) = true := by simp [bne, hbrd2]
        let u20 : BitVec 20 := (m.extractLsb' 12 1 ++ m.extractLsb' 2 5).signExtend 20
        have hexp : expandRvc .RV32 (m.extractLsb' 0 16) = some (encU u20 rd5 opLui) := by
          simp [expandRvc, rvcLegal, hq, hf, hnz6, hbrd2, u20, rd5]
        have hd16 : decode16 .RV32 (m.extractLsb' 0 16) =
            some ⟨.LUI (Reg.ofBitVec5 rd5) (.int64 (Int64.ofNat u20.toNat))⟩ := by
          unfold decode16; rw [hexp]; dsimp only [Option.bind]
          unfold decode32; rw [rvOpcode_encU, rvRd_encU, rvImmU_encU]; rfl
        have hmq : picoExpandRvc m = (u20 ++ m.extractLsb' 0 12).cast (by decide) := by
          simp [picoExpandRvc, expandRvcMemEval, hq, hf, hbrd2, u20]
        have hmq_hi : (picoExpandRvc m).extractLsb' 12 20 = u20 := by
          rw [hmq, BitVec.cast_eq, extract_append_hi]
        unfold PicoDecodeExact
        rw [bioDecode16_eq_some_explicit false false
          (if Reg.ofBitVec5 rd5 == .x0 then none else some (Reg.ofBitVec5 rd5)) hc hd16 rfl rfl rfl
            rfl, picoDecodeAll_eq_direct]
        refine ⟨?_, PicoOpSpec.lui (Reg.ofBitVec5 rd5) (Int64.ofNat u20.toNat)
          rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
        · simp [PicoPortsMatch, picoDecodeDirect, decodeStage1Eval, instrTrapEval, picoRen2,
            picoEffectiveRd, rvcDecodedRs, hq, hf, hnz, hbrd2, hbrd2n, hfence,
            isMulOp, rd5, bv_ofBitVec5_eq_zero_iff, ofBv5_0]
        · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hnz, hbrd2, hbrd2n, rd5,
            Reg.toBitVec5_ofBitVec5]
        · simp only [picoDecodeDirect, decodeStage1Eval, hq, hf, hnz, hbrd2, hbrd2n, hmq_hi]
          exact (bv_immU_shift12 u20).symm
        all_goals simp [picoDecodeDirect, decodeStage1Eval, instrTrapEval, hq, hf, hnz, hbrd2,
          hbrd2n, hfence]
  · exact picoDecode16_q1_f34 hq hf
  · -- f3 = 5: C.J
    let jImm21 : BitVec 21 := BitVec.signExtend 21
      (m.extractLsb' 12 1 ++ (m.extractLsb' 8 1 ++ (m.extractLsb' 9 2 ++
        (m.extractLsb' 6 1 ++ (m.extractLsb' 7 1 ++ (m.extractLsb' 2 1 ++
          (m.extractLsb' 11 1 ++ (m.extractLsb' 3 3 ++ 0#1))))))))
    have h0 : jImm21.getLsbD 0 = false := by
      have hassoc : m.extractLsb' 12 1 ++ (m.extractLsb' 8 1 ++ (m.extractLsb' 9 2 ++
          (m.extractLsb' 6 1 ++ (m.extractLsb' 7 1 ++ (m.extractLsb' 2 1 ++
            (m.extractLsb' 11 1 ++ (m.extractLsb' 3 3 ++ 0#1))))))) =
          ((m.extractLsb' 12 1 ++ (m.extractLsb' 8 1 ++ (m.extractLsb' 9 2 ++
            (m.extractLsb' 6 1 ++ (m.extractLsb' 7 1 ++ (m.extractLsb' 2 1 ++
              (m.extractLsb' 11 1 ++ m.extractLsb' 3 3))))))).cast (by decide) : BitVec 11) ++
                0#1 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_append, BitVec.getLsbD_cast]
        match i, hi with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ => rfl
        | _ + 12, hi => omega
      dsimp only [jImm21]; rw [hassoc]; exact bv_sext_lsb0_of_app0 _ (by decide)
    have hexp : expandRvc .RV32 (m.extractLsb' 0 16) = some (encJ jImm21 0#5) := by
      simp [expandRvc, rvcLegal, hq, hf, jImm21]
    have hd16 : decode16 .RV32 (m.extractLsb' 0 16) =
        some ⟨.JAL .x0 (.int64 (Int64.ofBitVec (jImm21.signExtend 64)))⟩ := by
      unfold decode16; rw [hexp]; dsimp only [Option.bind]
      unfold decode32; rw [rvOpcode_encJ, rvRd_encJ, rvImmJ_encJ jImm21 0#5 h0]; rfl
    unfold PicoDecodeExact
    rw [bioDecode16_eq_some_explicit true false none hc hd16 rfl rfl rfl rfl,
      picoDecodeAll_eq_direct]
    refine ⟨?_, PicoOpSpec.jal .x0 (Int64.ofBitVec (jImm21.signExtend 64)) rfl ?_ ?_ ?_⟩
    · simp [PicoPortsMatch, picoDecodeDirect, decodeStage1Eval, instrTrapEval, picoRen2,
        picoEffectiveRd, rvcDecodedRs, hq, hf, hfence,
        isMulOp, ofBv5_0]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]; rfl
    · simp only [picoDecodeDirect, decodeStage1Eval, hq, hf, jImm21]
      exact bv_c_jal_imm_eq m
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
  · -- f3 = 6: C.BEQZ
    let bImm13 : BitVec 13 := BitVec.signExtend 13
      (m.extractLsb' 12 1 ++ (m.extractLsb' 5 2 ++ (m.extractLsb' 2 1 ++
        (m.extractLsb' 10 2 ++ (m.extractLsb' 3 2 ++ 0#1)))))
    have h0 : bImm13.getLsbD 0 = false := by
      have hassoc : m.extractLsb' 12 1 ++ (m.extractLsb' 5 2 ++ (m.extractLsb' 2 1 ++
          (m.extractLsb' 10 2 ++ (m.extractLsb' 3 2 ++ 0#1)))) =
          ((m.extractLsb' 12 1 ++ (m.extractLsb' 5 2 ++ (m.extractLsb' 2 1 ++
            (m.extractLsb' 10 2 ++ m.extractLsb' 3 2)))).cast (by decide) : BitVec 8) ++ 0#1 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_append, BitVec.getLsbD_cast]
        match i, hi with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl
        | _ + 9, hi => omega
      dsimp only [bImm13]; rw [hassoc]; exact bv_sext_lsb0_of_app0 _ (by decide)
    have hexp : expandRvc .RV32 (m.extractLsb' 0 16) = some (encB bImm13 0#5 r1p 0#3) := by
      simp [expandRvc, rvcLegal, hq, hf, bImm13, r1p]
    have hd16 : decode16 .RV32 (m.extractLsb' 0 16) =
        some ⟨.BEQ (Reg.ofBitVec5 r1p) .x0 (.int64 (Int64.ofBitVec (bImm13.signExtend 64)))⟩ := by
      unfold decode16; rw [hexp]; dsimp only [Option.bind]
      unfold decode32 decodeBranch
      rw [rvOpcode_encB, rvFunct3_encB, rvRs1_encB, rvRs2_encB,
        rvImmB_encB bImm13 0#5 r1p 0#3 h0]; rfl
    let cb12 : BitVec 12 :=
      ((m.extractLsb' 12 1 ++ (m.extractLsb' 5 2 ++ (m.extractLsb' 2 1 ++
        (m.extractLsb' 10 2 ++ m.extractLsb' 3 2)))).cast (by decide) : BitVec 8).signExtend 12
    have hmq : picoExpandRvc m =
        (cb12.extractLsb' 11 1 ++ (cb12.extractLsb' 4 6 ++ (m.extractLsb' 15 10 ++
          (0#3 ++ (cb12.extractLsb' 0 4 ++ (cb12.extractLsb' 10 1 ++ m.extractLsb' 0 7)))))).cast
          (by decide) := by
      simp [picoExpandRvc, expandRvcMemEval, hq, hf, cb12]
    have hmq_f3 : (picoExpandRvc m).extractLsb' 12 3 = 0#3 := by
      rw [hmq, BitVec.cast_eq, extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
        extract_append_lt _ _ (by omega), extract_append_hi]
    have hmq_31 : (picoExpandRvc m).extractLsb' 31 1 = cb12.extractLsb' 11 1 := by
      rw [hmq, BitVec.cast_eq, extract_append_hi]
    have hmq_7 : (picoExpandRvc m).extractLsb' 7 1 = cb12.extractLsb' 10 1 := by
      rw [hmq, BitVec.cast_eq, extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
        extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
        extract_append_lt _ _ (by omega), extract_append_hi]
    have hmq_25 : (picoExpandRvc m).extractLsb' 25 6 = cb12.extractLsb' 4 6 := by
      rw [hmq, BitVec.cast_eq, extract_append_lt _ _ (by omega), extract_append_hi]
    have hmq_8 : (picoExpandRvc m).extractLsb' 8 4 = cb12.extractLsb' 0 4 := by
      rw [hmq, BitVec.cast_eq, extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
        extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega), extract_append_hi]
    unfold PicoDecodeExact
    rw [bioDecode16_eq_some_explicit false true none hc hd16 rfl rfl rfl rfl,
      picoDecodeAll_eq_direct]
    refine ⟨?_, PicoOpSpec.branch .beq (Reg.ofBitVec5 r1p) .x0
      (Int64.ofBitVec (bImm13.signExtend 64)) rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · simp [PicoPortsMatch, picoDecodeDirect, decodeStage1Eval, instrTrapEval, picoRen2,
        picoEffectiveRd, rvcDecodedRs, hq, hf, hmq_f3, hfence,
        isMulOp, ofBv5_0]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, r1p, Reg.toBitVec5_ofBitVec5]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]; rfl
    · simp only [picoDecodeDirect, decodeStage1Eval, hq, hf, hmq_31, hmq_7, hmq_25, hmq_8, bImm13]
      exact bv_c_br_imm_eq m
    · simp [picoDecodeDirect, decodeStage1Eval, instrTrapEval, hq, hf, hmq_f3, hfence]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
    · simp [PicoBranchFlags, picoDecodeDirect, decodeStage1Eval, hq, hf, hmq_f3]; decide
  · -- f3 = 7: C.BNEZ
    let bImm13 : BitVec 13 := BitVec.signExtend 13
      (m.extractLsb' 12 1 ++ (m.extractLsb' 5 2 ++ (m.extractLsb' 2 1 ++
        (m.extractLsb' 10 2 ++ (m.extractLsb' 3 2 ++ 0#1)))))
    have h0 : bImm13.getLsbD 0 = false := by
      have hassoc : m.extractLsb' 12 1 ++ (m.extractLsb' 5 2 ++ (m.extractLsb' 2 1 ++
          (m.extractLsb' 10 2 ++ (m.extractLsb' 3 2 ++ 0#1)))) =
          ((m.extractLsb' 12 1 ++ (m.extractLsb' 5 2 ++ (m.extractLsb' 2 1 ++
            (m.extractLsb' 10 2 ++ m.extractLsb' 3 2)))).cast (by decide) : BitVec 8) ++ 0#1 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_append, BitVec.getLsbD_cast]
        match i, hi with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl
        | _ + 9, hi => omega
      dsimp only [bImm13]; rw [hassoc]; exact bv_sext_lsb0_of_app0 _ (by decide)
    have hexp : expandRvc .RV32 (m.extractLsb' 0 16) = some (encB bImm13 0#5 r1p 1#3) := by
      simp [expandRvc, rvcLegal, hq, hf, bImm13, r1p]
    have hd16 : decode16 .RV32 (m.extractLsb' 0 16) =
        some ⟨.BNE (Reg.ofBitVec5 r1p) .x0 (.int64 (Int64.ofBitVec (bImm13.signExtend 64)))⟩ := by
      unfold decode16; rw [hexp]; dsimp only [Option.bind]
      unfold decode32 decodeBranch
      rw [rvOpcode_encB, rvFunct3_encB, rvRs1_encB, rvRs2_encB,
        rvImmB_encB bImm13 0#5 r1p 1#3 h0]; rfl
    let cb12 : BitVec 12 :=
      ((m.extractLsb' 12 1 ++ (m.extractLsb' 5 2 ++ (m.extractLsb' 2 1 ++
        (m.extractLsb' 10 2 ++ m.extractLsb' 3 2)))).cast (by decide) : BitVec 8).signExtend 12
    have hmq : picoExpandRvc m =
        (cb12.extractLsb' 11 1 ++ (cb12.extractLsb' 4 6 ++ (m.extractLsb' 15 10 ++
          (1#3 ++ (cb12.extractLsb' 0 4 ++ (cb12.extractLsb' 10 1 ++ m.extractLsb' 0 7)))))).cast
          (by decide) := by
      simp [picoExpandRvc, expandRvcMemEval, hq, hf, cb12]
    have hmq_f3 : (picoExpandRvc m).extractLsb' 12 3 = 1#3 := by
      rw [hmq, BitVec.cast_eq, extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
        extract_append_lt _ _ (by omega), extract_append_hi]
    have hmq_31 : (picoExpandRvc m).extractLsb' 31 1 = cb12.extractLsb' 11 1 := by
      rw [hmq, BitVec.cast_eq, extract_append_hi]
    have hmq_7 : (picoExpandRvc m).extractLsb' 7 1 = cb12.extractLsb' 10 1 := by
      rw [hmq, BitVec.cast_eq, extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
        extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
        extract_append_lt _ _ (by omega), extract_append_hi]
    have hmq_25 : (picoExpandRvc m).extractLsb' 25 6 = cb12.extractLsb' 4 6 := by
      rw [hmq, BitVec.cast_eq, extract_append_lt _ _ (by omega), extract_append_hi]
    have hmq_8 : (picoExpandRvc m).extractLsb' 8 4 = cb12.extractLsb' 0 4 := by
      rw [hmq, BitVec.cast_eq, extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
        extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega), extract_append_hi]
    unfold PicoDecodeExact
    rw [bioDecode16_eq_some_explicit false true none hc hd16 rfl rfl rfl rfl,
      picoDecodeAll_eq_direct]
    refine ⟨?_, PicoOpSpec.branch .bne (Reg.ofBitVec5 r1p) .x0
      (Int64.ofBitVec (bImm13.signExtend 64)) rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · simp [PicoPortsMatch, picoDecodeDirect, decodeStage1Eval, instrTrapEval, picoRen2,
        picoEffectiveRd, rvcDecodedRs, hq, hf, hmq_f3, hfence,
        isMulOp, ofBv5_0]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, r1p, Reg.toBitVec5_ofBitVec5]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]; rfl
    · simp only [picoDecodeDirect, decodeStage1Eval, hq, hf, hmq_31, hmq_7, hmq_25, hmq_8, bImm13]
      exact bv_c_br_imm_eq m
    · simp [picoDecodeDirect, decodeStage1Eval, instrTrapEval, hq, hf, hmq_f3, hfence]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
    · simp [PicoBranchFlags, picoDecodeDirect, decodeStage1Eval, hq, hf, hmq_f3]; decide

/-! ## 6. Quadrant 2 (`m[1:0] = 2#2`) -/

private theorem picoDecode16_q2_f34 {m : BitVec 32} (hq : m.extractLsb' 0 2 = 2#2)
    (hf : m.extractLsb' 13 3 = 4#3) : PicoDecodeExact m := by
  have hc : m.extractLsb' 0 2 ≠ 3#2 := by rw [hq]; decide
  have hfence : ((picoExpandRvc m).extractLsb' 0 7 == 0x0f#7) = false :=
    expand_op_ne_of_compr hc 0x0f#7 rfl
  have hmulN := decodeMulKind_of_compr hc
  let rd5 : BitVec 5 := m.extractLsb' 7 5
  let rs25 : BitVec 5 := m.extractLsb' 2 5
  rcases QuartzSimp.bv1_cases (m.extractLsb' 12 1) with hb12 | hb12
  · have hm12 : m[12] = false := getLsbD_12_of_extract m 0#1 hb12
    by_cases hrs2 : m.extractLsb' 2 5 = 0#5
    · by_cases hrd : m.extractLsb' 7 5 = 0#5
      · -- b12=0, rs2=0, rd=0: illegal
        unfold PicoDecodeExact
        rw [bioDecode16_eq_none_of_none hc (by simp [decode16, expandRvc, rvcLegal, hq, hf, hm12,
          hrs2, hrd]),
          picoDecodeAll_eq_direct]
        exact ⟨by simp [picoDecodeDirect, decodeStage1Eval, instrTrapEval, hq, hf, hb12, hrs2, hrd,
          hfence], hmulN⟩
      · -- b12=0, rs2=0, rd≠0: C.JR
        have hbrd : (m.extractLsb' 7 5 != 0#5) = true := by simp [bne, beq_false_of_ne hrd]
        have hexp : expandRvc .RV32 (m.extractLsb' 0 16) = some (encI 0#12 rd5 0#3 0#5 opJalr) := by
          simp [expandRvc, rvcLegal, hq, hf, hb12, hrs2, hbrd, rd5]
        have hd16 : decode16 .RV32 (m.extractLsb' 0 16) =
            some ⟨.JALR .x0 (Reg.ofBitVec5 rd5) (.int64 0)⟩ := by
          unfold decode16; rw [hexp]; dsimp only [Option.bind]
          unfold decode32; rw [rvOpcode_encI, rvFunct3_encI, rvRd_encI, rvRs1_encI,
            rvImmI_encI]; rfl
        have hmq : picoExpandRvc m =
            (0#12 ++ (m.extractLsb' 15 5 ++ (0#3 ++ m.extractLsb' 0 12))).cast (by decide) := by
          simp [picoExpandRvc, expandRvcMemEval, hq, hf, hb12, hrs2]
        have hmq_imm : (picoExpandRvc m).extractLsb' 20 12 = 0#12 := by
          rw [hmq]; exact extract_cI_imm _ _ _ _
        unfold PicoDecodeExact
        rw [bioDecode16_eq_some_explicit false false none hc hd16 rfl rfl rfl rfl,
          picoDecodeAll_eq_direct]
        refine ⟨?_,
          PicoOpSpec.jalr .x0 (Reg.ofBitVec5 rd5) 0 rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
        · simp [PicoPortsMatch, picoDecodeDirect, decodeStage1Eval, instrTrapEval, picoRen2,
            picoEffectiveRd, rvcDecodedRs, hq, hf, hb12, hrs2, hbrd, hfence,
            isMulOp, ofBv5_0]
        · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hb12, hrs2, hbrd]; rfl
        · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hb12, hrs2, hbrd, rd5,
            Reg.toBitVec5_ofBitVec5]
        · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hb12, hrs2, hbrd, hmq_imm]
        all_goals simp [picoDecodeDirect, decodeStage1Eval, instrTrapEval, hq, hf, hb12, hrs2,
          hbrd, hfence]
    · -- b12=0, rs2≠0: C.MV
      have hbrs2 : (m.extractLsb' 2 5 == 0#5) = false := beq_false_of_ne hrs2
      have hbrs2n : (m.extractLsb' 2 5 != 0#5) = true := by simp [bne, hbrs2]
      have hexp : expandRvc .RV32 (m.extractLsb' 0 16) =
        some (encR 0#7 rs25 0#5 0#3 rd5 opReg) := by
        simp [expandRvc, rvcLegal, hq, hf, hb12, hbrs2, hbrs2n, rd5, rs25]
      have hd16 : decode16 .RV32 (m.extractLsb' 0 16) =
          some ⟨.ADD (Reg.ofBitVec5 rd5) .x0 (Reg.ofBitVec5 rs25)⟩ := by
        unfold decode16; rw [hexp]; dsimp only [Option.bind]
        unfold decode32 decodeOpReg
        rw [rvOpcode_encR, rvFunct7_encR, rvFunct3_encR, rvRd_encR, rvRs1_encR, rvRs2_encR]; rfl
      have hmq : picoExpandRvc m =
          (0#7 ++ (m.extractLsb' 15 10 ++ (0#3 ++ m.extractLsb' 0 12))).cast (by decide) := by
        simp [picoExpandRvc, expandRvcMemEval, hq, hf, hb12, hbrs2]
      have hmq_f3 : (picoExpandRvc m).extractLsb' 12 3 = 0#3 := by
        rw [hmq]; exact extract_cR_f3 _ _ _ _
      have hmq_f7 : (picoExpandRvc m).extractLsb' 25 7 = 0#7 := by
        rw [hmq]; exact extract_cR_f7 _ _ _ _
      unfold PicoDecodeExact
      rw [bioDecode16_eq_some_explicit false true
        (if Reg.ofBitVec5 rd5 == .x0 then none else some (Reg.ofBitVec5 rd5)) hc hd16 rfl rfl rfl
          rfl, picoDecodeAll_eq_direct]
      refine ⟨?_, PicoOpSpec.aluReg .add (Reg.ofBitVec5 rd5) .x0 (Reg.ofBitVec5 rs25)
        rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
      · simp [PicoPortsMatch, picoDecodeDirect, decodeStage1Eval, instrTrapEval, picoRen2,
          picoEffectiveRd, rvcDecodedRs, hq, hf, hb12, hbrs2, hbrs2n,
          hm12, hmq_f3, hmq_f7, hfence, isMulOp, rd5,
          bv_ofBitVec5_eq_zero_iff, ofBv5_0]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hb12, hbrs2, hbrs2n, rd5,
          Reg.toBitVec5_ofBitVec5]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hb12, hbrs2, hbrs2n]; rfl
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hb12, hbrs2, hbrs2n, rs25,
          Reg.toBitVec5_ofBitVec5]
      · simp [picoDecodeDirect, decodeStage1Eval, instrTrapEval, hq, hf, hb12, hbrs2, hbrs2n,
          hmq_f3, hmq_f7, hfence]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hb12, hbrs2, hbrs2n]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hb12, hbrs2, hbrs2n]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hb12, hbrs2, hbrs2n]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
      · simp [PicoAluRegFlags, picoDecodeDirect, decodeStage1Eval, hq, hf, hb12, hbrs2, hbrs2n,
          hmq_f3, hmq_f7]; decide
  · have hm12 : m[12] = true := getLsbD_12_of_extract m 1#1 hb12
    by_cases hrs2 : m.extractLsb' 2 5 = 0#5
    · by_cases hrd : m.extractLsb' 7 5 = 0#5
      · -- b12=1, rs2=0, rd=0: C.EBREAK
        have hexp : expandRvc .RV32 (m.extractLsb' 0 16) = some 0x00100073#32 := by
          simp [expandRvc, rvcLegal, hq, hf, hm12, hb12, hrs2, hrd]
        have hd16 : decode16 .RV32 (m.extractLsb' 0 16) = some ⟨.EBREAK⟩ := by
          unfold decode16; rw [hexp]; decide
        unfold PicoDecodeExact
        rw [bioDecode16_eq_none_of_unsup hc hd16 rfl, picoDecodeAll_eq_direct]
        exact ⟨by simp [picoDecodeDirect, decodeStage1Eval, instrTrapEval, hq, hf, hb12, hrs2,
          hrd, hfence], hmulN⟩
      · -- b12=1, rs2=0, rd≠0: C.JALR
        have hbrd : (m.extractLsb' 7 5 == 0#5) = false := beq_false_of_ne hrd
        have hbrdn : (m.extractLsb' 7 5 != 0#5) = true := by simp [bne, hbrd]
        have hexp : expandRvc .RV32 (m.extractLsb' 0 16) = some (encI 0#12 rd5 0#3 1#5 opJalr) := by
          simp [expandRvc, rvcLegal, hq, hf, hb12, hrs2, hbrdn, rd5]
        have hd16 : decode16 .RV32 (m.extractLsb' 0 16) =
            some ⟨.JALR .x1 (Reg.ofBitVec5 rd5) (.int64 0)⟩ := by
          unfold decode16; rw [hexp]; dsimp only [Option.bind]
          unfold decode32; rw [rvOpcode_encI, rvFunct3_encI, rvRd_encI, rvRs1_encI,
            rvImmI_encI]; rfl
        have hmq : picoExpandRvc m =
            (0#12 ++ (m.extractLsb' 15 5 ++ (0#3 ++ m.extractLsb' 0 12))).cast (by decide) := by
          simp [picoExpandRvc, expandRvcMemEval, hq, hf, hb12, hrs2, hbrd]
        have hmq_imm : (picoExpandRvc m).extractLsb' 20 12 = 0#12 := by
          rw [hmq]; exact extract_cI_imm _ _ _ _
        unfold PicoDecodeExact
        rw [bioDecode16_eq_some_explicit false false (some .x1) hc hd16 rfl rfl rfl rfl,
          picoDecodeAll_eq_direct]
        refine ⟨?_,
          PicoOpSpec.jalr .x1 (Reg.ofBitVec5 rd5) 0 rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
        · simp [PicoPortsMatch, picoDecodeDirect, decodeStage1Eval, instrTrapEval, picoRen2,
            picoEffectiveRd, rvcDecodedRs, hq, hf, hb12, hrs2, hbrdn,
            hfence, isMulOp]; decide
        · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hb12, hrs2, hbrdn]; rfl
        · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hb12, hrs2, hbrdn, rd5,
            Reg.toBitVec5_ofBitVec5]
        · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hb12, hrs2, hbrdn, hmq_imm]
        all_goals simp [picoDecodeDirect, decodeStage1Eval, instrTrapEval, hq, hf, hb12, hrs2,
          hbrdn, hfence]
    · -- b12=1, rs2≠0: C.ADD
      have hbrs2 : (m.extractLsb' 2 5 == 0#5) = false := beq_false_of_ne hrs2
      have hbrs2n : (m.extractLsb' 2 5 != 0#5) = true := by simp [bne, hbrs2]
      have hexp : expandRvc .RV32 (m.extractLsb' 0 16) =
        some (encR 0#7 rs25 rd5 0#3 rd5 opReg) := by
        simp [expandRvc, rvcLegal, hq, hf, hb12, hbrs2, hbrs2n, rd5, rs25]
      have hd16 : decode16 .RV32 (m.extractLsb' 0 16) =
          some ⟨.ADD (Reg.ofBitVec5 rd5) (Reg.ofBitVec5 rd5) (Reg.ofBitVec5 rs25)⟩ := by
        unfold decode16; rw [hexp]; dsimp only [Option.bind]
        unfold decode32 decodeOpReg
        rw [rvOpcode_encR, rvFunct7_encR, rvFunct3_encR, rvRd_encR, rvRs1_encR, rvRs2_encR]; rfl
      have hmq : picoExpandRvc m =
          (0#7 ++ (m.extractLsb' 15 10 ++ (0#3 ++ m.extractLsb' 0 12))).cast (by decide) := by
        simp [picoExpandRvc, expandRvcMemEval, hq, hf, hb12, hbrs2]
      have hmq_f3 : (picoExpandRvc m).extractLsb' 12 3 = 0#3 := by
        rw [hmq]; exact extract_cR_f3 _ _ _ _
      have hmq_f7 : (picoExpandRvc m).extractLsb' 25 7 = 0#7 := by
        rw [hmq]; exact extract_cR_f7 _ _ _ _
      unfold PicoDecodeExact
      rw [bioDecode16_eq_some_explicit false true
        (if Reg.ofBitVec5 rd5 == .x0 then none else some (Reg.ofBitVec5 rd5)) hc hd16 rfl rfl rfl
          rfl, picoDecodeAll_eq_direct]
      refine ⟨?_, PicoOpSpec.aluReg .add (Reg.ofBitVec5 rd5) (Reg.ofBitVec5 rd5)
        (Reg.ofBitVec5 rs25) rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
      · simp [PicoPortsMatch, picoDecodeDirect, decodeStage1Eval, instrTrapEval, picoRen2,
          picoEffectiveRd, rvcDecodedRs, hq, hf, hb12, hbrs2, hbrs2n,
          hm12, hmq_f3, hmq_f7, hfence, isMulOp, rd5,
          bv_ofBitVec5_eq_zero_iff]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hb12, hbrs2, hbrs2n, rd5,
          Reg.toBitVec5_ofBitVec5]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hb12, hbrs2, hbrs2n, rd5,
          Reg.toBitVec5_ofBitVec5]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hb12, hbrs2, hbrs2n, rs25,
          Reg.toBitVec5_ofBitVec5]
      · simp [picoDecodeDirect, decodeStage1Eval, instrTrapEval, hq, hf, hb12, hbrs2, hbrs2n,
          hmq_f3, hmq_f7, hfence]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hb12, hbrs2, hbrs2n]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hb12, hbrs2, hbrs2n]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hb12, hbrs2, hbrs2n]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
      · simp [PicoAluRegFlags, picoDecodeDirect, decodeStage1Eval, hq, hf, hb12, hbrs2, hbrs2n,
          hmq_f3, hmq_f7]; decide

private theorem picoDecode16_q2 {m : BitVec 32} (hq : m.extractLsb' 0 2 = 2#2) :
    PicoDecodeExact m := by
  have hc : m.extractLsb' 0 2 ≠ 3#2 := by rw [hq]; decide
  have hfence : ((picoExpandRvc m).extractLsb' 0 7 == 0x0f#7) = false :=
    expand_op_ne_of_compr hc 0x0f#7 rfl
  have hmulN := decodeMulKind_of_compr hc
  let rd5 : BitVec 5 := m.extractLsb' 7 5
  let rs25 : BitVec 5 := m.extractLsb' 2 5
  rcases QuartzSimp.bv3_cases (m.extractLsb' 13 3) with
    hf | hf | hf | hf | hf | hf | hf | hf
  · -- f3 = 0: C.SLLI
    rcases QuartzSimp.bv1_cases (m.extractLsb' 12 1) with hb12 | hb12
    · have hm12 : m[12] = false := getLsbD_12_of_extract m 0#1 hb12
      have hexp : expandRvc .RV32 (m.extractLsb' 0 16) =
          some (encI (0#7 ++ rs25) rd5 1#3 rd5 opImm) := by
        simp [expandRvc, rvcLegal, hq, hf, hm12, rd5, rs25]
      have hd16 : decode16 .RV32 (m.extractLsb' 0 16) =
          some ⟨.SLLI (Reg.ofBitVec5 rd5) (Reg.ofBitVec5 rd5) rs25.toNat⟩ := by
        unfold decode16; rw [hexp]; dsimp only [Option.bind]
        unfold decode32 decodeOpImm
        rw [rvOpcode_encI, rvFunct3_encI, rvRd_encI, rvRs1_encI, rvFunct7_encI_sh,
          rvSh5_encI_sh]; rfl
      have hmq : picoExpandRvc m =
          (0#7 ++ (m.extractLsb' 15 10 ++ (1#3 ++ m.extractLsb' 0 12))).cast (by decide) := by
        simp [picoExpandRvc, expandRvcMemEval, hq, hf]
      have hmq_f3 : (picoExpandRvc m).extractLsb' 12 3 = 1#3 := by
        rw [hmq]; exact extract_cR_f3 _ _ _ _
      have hmq_f7 : (picoExpandRvc m).extractLsb' 25 7 = 0#7 := by
        rw [hmq]; exact extract_cR_f7 _ _ _ _
      unfold PicoDecodeExact
      rw [bioDecode16_eq_some_explicit false false
        (if Reg.ofBitVec5 rd5 == .x0 then none else some (Reg.ofBitVec5 rd5)) hc hd16 rfl rfl rfl
          rfl, picoDecodeAll_eq_direct]
      refine ⟨?_, PicoOpSpec.shiftImm .slli (Reg.ofBitVec5 rd5) (Reg.ofBitVec5 rd5) rs25
        rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
      · simp [PicoPortsMatch, picoDecodeDirect, decodeStage1Eval, instrTrapEval, picoRen2,
          picoEffectiveRd, rvcDecodedRs, hq, hf, hb12, hmq_f3, hmq_f7,
          hfence, isMulOp, rd5, bv_ofBitVec5_eq_zero_iff]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hb12, rd5, Reg.toBitVec5_ofBitVec5]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hb12, rd5, Reg.toBitVec5_ofBitVec5]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hb12, rs25]
      · simp [picoDecodeDirect, decodeStage1Eval, instrTrapEval, hq, hf, hb12, hmq_f3, hmq_f7,
          hfence]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hb12, hmq_f3]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hb12, hmq_f3, hmq_f7]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
      · simp [PicoShiftImmFlags, picoDecodeDirect, decodeStage1Eval, hq, hf, hb12, hmq_f3,
          hmq_f7]; decide
    · have hm12 : m[12] = true := getLsbD_12_of_extract m 1#1 hb12
      unfold PicoDecodeExact
      rw [bioDecode16_eq_none_of_none hc (by simp [decode16, expandRvc, rvcLegal, hq, hf, hm12]),
        picoDecodeAll_eq_direct]
      exact ⟨by simp [picoDecodeDirect, decodeStage1Eval, instrTrapEval, hq, hf, hb12, hfence],
        hmulN⟩
  · unfold PicoDecodeExact
    rw [bioDecode16_eq_none_of_none hc (by simp [decode16, expandRvc, rvcLegal, hq, hf]),
      picoDecodeAll_eq_direct]
    exact ⟨by simp [picoDecodeDirect, decodeStage1Eval, instrTrapEval, hq, hf, hfence], hmulN⟩
  · -- f3 = 2: C.LWSP
    by_cases hrd : m.extractLsb' 7 5 = 0#5
    · unfold PicoDecodeExact
      rw [bioDecode16_eq_none_of_none hc (by simp [decode16, expandRvc, rvcLegal, hq, hf, hrd]),
        picoDecodeAll_eq_direct]
      exact ⟨by simp [picoDecodeDirect, decodeStage1Eval, instrTrapEval, hq, hf, hrd, hfence],
        hmulN⟩
    · have hbrd : (m.extractLsb' 7 5 != 0#5) = true := by simp [bne, beq_false_of_ne hrd]
      let imm12 : BitVec 12 :=
        0#4 ++ (m.extractLsb' 2 2 ++ (m.extractLsb' 12 1 ++ (m.extractLsb' 4 3 ++ 0#2)))
      have hexp : expandRvc .RV32 (m.extractLsb' 0 16) = some (encI imm12 2#5 2#3 rd5 opLoad) := by
        simp [expandRvc, rvcLegal, hq, hf, hbrd, imm12, rd5]
      have hd16 : decode16 .RV32 (m.extractLsb' 0 16) =
          some ⟨.LW (Reg.ofBitVec5 rd5)
            { base := .x2, offset := .int64 (Int64.ofBitVec (imm12.signExtend 64)) }⟩ := by
        unfold decode16; rw [hexp]; dsimp only [Option.bind]
        unfold decode32 decodeLoad
        rw [rvOpcode_encI, rvFunct3_encI, rvRd_encI, rvRs1_encI, rvImmI_encI]; rfl
      have hmq : picoExpandRvc m =
          (imm12 ++ (m.extractLsb' 15 5 ++ (2#3 ++ m.extractLsb' 0 12))).cast (by decide) := by
        simp [picoExpandRvc, expandRvcMemEval, hq, hf, imm12]
      have hmq_f3 : (picoExpandRvc m).extractLsb' 12 3 = 2#3 := by
        rw [hmq]; exact extract_cI_f3 _ _ _ _
      have hmq_imm : (picoExpandRvc m).extractLsb' 20 12 = imm12 := by
        rw [hmq]; exact extract_cI_imm _ _ _ _
      unfold PicoDecodeExact
      rw [bioDecode16_eq_some_explicit false false
        (if Reg.ofBitVec5 rd5 == .x0 then none else some (Reg.ofBitVec5 rd5)) hc hd16 rfl rfl rfl
          rfl, picoDecodeAll_eq_direct]
      refine ⟨?_, PicoOpSpec.load .lw (Reg.ofBitVec5 rd5) .x2
        (Int64.ofBitVec (imm12.signExtend 64)) rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
      · simp [PicoPortsMatch, picoDecodeDirect, decodeStage1Eval, instrTrapEval, picoRen2,
          picoEffectiveRd, rvcDecodedRs, hq, hf, hbrd, hmq_f3, hfence,
          isMulOp, rd5, bv_ofBitVec5_eq_zero_iff, ofBv5_0, ofBv5_2]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hbrd, rd5, Reg.toBitVec5_ofBitVec5]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hbrd]; rfl
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hbrd, hmq_imm, bv_setWidth_sext_32_64]
      · simp [picoDecodeDirect, decodeStage1Eval, instrTrapEval, hq, hf, hbrd, hmq_f3, hfence]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
      · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, hbrd]
      · simp [PicoLoadFlags, picoDecodeDirect, decodeStage1Eval, hq, hf, hbrd, hmq_f3]; decide
  · unfold PicoDecodeExact
    rw [bioDecode16_eq_none_of_none hc (by simp [decode16, expandRvc, rvcLegal, hq, hf]),
      picoDecodeAll_eq_direct]
    exact ⟨by simp [picoDecodeDirect, decodeStage1Eval, instrTrapEval, hq, hf, hfence], hmulN⟩
  · exact picoDecode16_q2_f34 hq hf
  · unfold PicoDecodeExact
    rw [bioDecode16_eq_none_of_none hc (by simp [decode16, expandRvc, rvcLegal, hq, hf]),
      picoDecodeAll_eq_direct]
    exact ⟨by simp [picoDecodeDirect, decodeStage1Eval, instrTrapEval, hq, hf, hfence], hmulN⟩
  · -- f3 = 6: C.SWSP
    let imm12 : BitVec 12 := 0#4 ++ (m.extractLsb' 7 2 ++ (m.extractLsb' 9 4 ++ 0#2))
    have hexp : expandRvc .RV32 (m.extractLsb' 0 16) = some (encS imm12 rs25 2#5 2#3 opStore) := by
      simp [expandRvc, rvcLegal, hq, hf, imm12, rs25]
    have hd16 : decode16 .RV32 (m.extractLsb' 0 16) =
        some ⟨.SW (Reg.ofBitVec5 rs25)
          { base := .x2, offset := .int64 (Int64.ofBitVec (imm12.signExtend 64)) }⟩ := by
      unfold decode16; rw [hexp]; dsimp only [Option.bind]
      unfold decode32 decodeStore
      rw [rvOpcode_encS, rvFunct3_encS, rvRs1_encS, rvRs2_encS, rvImmS_encS]; rfl
    have hmq : picoExpandRvc m =
        (imm12.extractLsb' 5 7 ++ (m.extractLsb' 15 10 ++
          (2#3 ++ (imm12.extractLsb' 0 5 ++ m.extractLsb' 0 7)))).cast (by decide) := by
      simp [picoExpandRvc, expandRvcMemEval, hq, hf, imm12]
    have hmq_f3 : (picoExpandRvc m).extractLsb' 12 3 = 2#3 := by
      rw [hmq]; exact extract_cS_f3 _ _ _ _ _
    have hmq_imm : (((picoExpandRvc m).extractLsb' 25 7 ++ (picoExpandRvc m).extractLsb' 7 5).cast
        (by decide) : BitVec 12) = imm12 := by
      rw [hmq]; exact extract_cS_imm imm12 _ 2#3 _
    unfold PicoDecodeExact
    rw [bioDecode16_eq_some_explicit false true none hc hd16 rfl rfl rfl rfl,
      picoDecodeAll_eq_direct]
    refine ⟨?_, PicoOpSpec.store .sw .x2 (Reg.ofBitVec5 rs25)
      (Int64.ofBitVec (imm12.signExtend 64)) rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · simp [PicoPortsMatch, picoDecodeDirect, decodeStage1Eval, instrTrapEval, picoRen2,
        picoEffectiveRd, rvcDecodedRs, hq, hf, hmq_f3, hfence,
        isMulOp, ofBv5_2]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]; rfl
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf, rs25, Reg.toBitVec5_ofBitVec5]
    · simp only [picoDecodeDirect, decodeStage1Eval, hq, hf, hmq_imm]
      exact (bv_setWidth_signExtend_32_64 _).symm
    · simp [picoDecodeDirect, decodeStage1Eval, instrTrapEval, hq, hf, hmq_f3, hfence]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
    · simp [picoDecodeDirect, decodeStage1Eval, hq, hf]
    · simp [PicoStoreFlags, picoDecodeDirect, decodeStage1Eval, hq, hf, hmq_f3]; decide
  · unfold PicoDecodeExact
    rw [bioDecode16_eq_none_of_none hc (by simp [decode16, expandRvc, rvcLegal, hq, hf]),
      picoDecodeAll_eq_direct]
    exact ⟨by simp [picoDecodeDirect, decodeStage1Eval, instrTrapEval, hq, hf, hfence], hmulN⟩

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

/-- On compressed instructions (`lo16[1:0] ≠ 3#2`), `decodeStage1Eval (hi ++ lo16)` depends only
on `lo16` (independent of `hi`). -/
theorem decodeStage1Eval_compressed_indep (lo16 hi1 hi2 : BitVec 16)
    (hc : lo16.extractLsb' 0 2 ≠ 3#2) :
    decodeStage1Eval (hi1 ++ lo16) = decodeStage1Eval (hi2 ++ lo16) := by
  have hlt : ∀ (s len : Nat), s + len ≤ 16 →
      (hi1 ++ lo16).extractLsb' s len = lo16.extractLsb' s len ∧
      (hi2 ++ lo16).extractLsb' s len = lo16.extractLsb' s len := fun s len h =>
    ⟨extract_append_lt hi1 lo16 h, extract_append_lt hi2 lo16 h⟩
  have hb : (lo16.extractLsb' 0 2 != 3#2) = true := by simp [bne, beq_false_of_ne hc]
  unfold decodeStage1Eval
  simp only [(hlt 0 2 (by omega)).1, (hlt 0 2 (by omega)).2,
    (hlt 13 3 (by omega)).1, (hlt 13 3 (by omega)).2,
    (hlt 12 1 (by omega)).1, (hlt 12 1 (by omega)).2,
    (hlt 7 5 (by omega)).1, (hlt 7 5 (by omega)).2,
    (hlt 2 5 (by omega)).1, (hlt 2 5 (by omega)).2,
    (hlt 7 3 (by omega)).1, (hlt 7 3 (by omega)).2,
    (hlt 2 3 (by omega)).1, (hlt 2 3 (by omega)).2,
    (hlt 8 1 (by omega)).1, (hlt 8 1 (by omega)).2,
    (hlt 9 2 (by omega)).1, (hlt 9 2 (by omega)).2,
    (hlt 6 1 (by omega)).1, (hlt 6 1 (by omega)).2,
    (hlt 7 1 (by omega)).1, (hlt 7 1 (by omega)).2,
    (hlt 2 1 (by omega)).1, (hlt 2 1 (by omega)).2,
    (hlt 11 1 (by omega)).1, (hlt 11 1 (by omega)).2,
    (hlt 3 3 (by omega)).1, (hlt 3 3 (by omega)).2,
    (hlt 10 2 (by omega)).1, (hlt 10 2 (by omega)).2,
    (hlt 10 3 (by omega)).1, (hlt 10 3 (by omega)).2,
    (hlt 5 8 (by omega)).1, (hlt 5 8 (by omega)).2,
    hb, ↓reduceIte]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
