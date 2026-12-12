/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.PicoDecodeSpec

/-!
# 32-Bit Instruction Decode Equivalence (`PicoRv32.Decode` ↔ `BioIsa.bioDecode`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.PicoDecodeBridge32`)

Proves bit-for-bit agreement between `qPicoRv32`'s two-stage decoder (`picoDecodeAll` +
`PicoFastMul.decodeMulKind`) and `BioIsa.Decode.bioDecode` on all 32-bit encodings
(`m[1:0] = 2'b11`), factored by major opcode (`m[6:0]`) with zero simp/split bombs.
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

/-- Unified per-word decode correctness statement covering both illegal (`none`) and legal
(`some d`) encodings. -/
@[expose] def PicoDecodeExact (m : BitVec 32) : Prop :=
  match bioDecode (m.extractLsb' 0 16) m with
  | none =>
    instrTrapEval (picoDecodeAll m) = 1#1 ∧ decodeMulKind (picoExpandRvc m) = none
  | some d =>
    PicoPortsMatch (picoDecodeAll m) d ∧
    PicoOpSpec (picoDecodeAll m) (picoExpandRvc m) d.instr.op

/-- `picoExpandRvc` is the identity on 32-bit instructions (`m[1:0] = 3#2`). -/
theorem picoExpandRvc_of_32 {m : BitVec 32} (h32 : m.extractLsb' 0 2 = 3#2) :
    picoExpandRvc m = m := by
  simp [picoExpandRvc, expandRvcMemEval, h32]

private def decodeStage1_32 (m : BitVec 32) : DecodeStage1Out :=
  let op := m.extractLsb' 0 7
  { instr_lui := BitVec.ofBool (op == 0x37#7)
  , instr_auipc := BitVec.ofBool (op == 0x17#7)
  , instr_jal := BitVec.ofBool (op == 0x6f#7)
  , instr_jalr := BitVec.ofBool ((op == 0x67#7) && (m.extractLsb' 12 3 == 0#3))
  , is_beq_bne_blt_bge_bltu_bgeu := BitVec.ofBool (op == 0x63#7)
  , is_lb_lh_lw_lbu_lhu := BitVec.ofBool (op == 0x03#7)
  , is_sb_sh_sw := BitVec.ofBool (op == 0x23#7)
  , is_alu_reg_imm := BitVec.ofBool (op == 0x13#7)
  , is_alu_reg_reg := BitVec.ofBool (op == 0x33#7)
  , decoded_imm_j_hi := ((m.extractLsb' 31 1 ++ (m.extractLsb' 12 8 ++
      (m.extractLsb' 20 1 ++ m.extractLsb' 21 10))).cast (by decide) : BitVec 20).signExtend 31
  , decoded_rd := m.extractLsb' 7 5
  , decoded_rs1 := m.extractLsb' 15 5
  , decoded_rs2 := m.extractLsb' 20 5
  , compressed_instr := 0#1 }

private theorem decodeStage1Eval_32 {m : BitVec 32} (h32 : m.extractLsb' 0 2 = 3#2) :
    decodeStage1Eval m = decodeStage1_32 m := by
  unfold decodeStage1Eval decodeStage1_32
  rw [h32]
  rfl

private theorem picoDecodeAll_32 {m : BitVec 32} (h32 : m.extractLsb' 0 2 = 3#2) :
    picoDecodeAll m = picoDecodeDirect (decodeStage1_32 m) m := by
  rw [picoDecodeAll_eq_direct, decodeStage1Eval_32 h32, picoExpandRvc_of_32 h32]

private theorem lo16_ne_cebreak_of_32 {m : BitVec 32} (h32 : m.extractLsb' 0 2 = 3#2) :
    (m.extractLsb' 0 16 == 0x9002#16) = false := by
  apply beq_false_of_ne
  intro h
  have h2 : (m.extractLsb' 0 16).extractLsb' 0 2 = (0x9002#16).extractLsb' 0 2 :=
    congrArg (BitVec.extractLsb' 0 2) h
  rw [bv_extract_lo16_lo2, h32] at h2
  exact absurd h2 (by decide)

private theorem bioDecode32_eq_some {m : BitVec 32} {ins : Instr}
    (h32 : m.extractLsb' 0 2 = 3#2) (hd : decode32 .RV32 m = some ins)
    (hs : isBioSupportedOp ins.op = true) :
    bioDecode (m.extractLsb' 0 16) m =
      some { instr := ins, size := 4, raddr1 := Reg.ofBitVec5 (rvRs1 m),
             raddr2 := Reg.ofBitVec5 (rvRs2 m), ren1 := !isJalOp ins.op,
             ren2 := opRen2 ins.op, rd := bioDestReg ins.op (Reg.ofBitVec5 (rvRd m)) } := by
  simp [bioDecode, h32, hd, hs]

private theorem bioDecode32_eq_some_rd {m : BitVec 32} {ins : Instr}
    (j r2 : Bool)
    (h32 : m.extractLsb' 0 2 = 3#2) (hd : decode32 .RV32 m = some ins)
    (hs : isBioSupportedOp ins.op = true)
    (hj : isJalOp ins.op = j) (hr2 : opRen2 ins.op = r2)
    (hrd : bioDestReg ins.op (Reg.ofBitVec5 (rvRd m)) =
      if Reg.ofBitVec5 (rvRd m) == .x0 then none else some (Reg.ofBitVec5 (rvRd m))) :
    bioDecode (m.extractLsb' 0 16) m =
      some { instr := ins, size := 4, raddr1 := Reg.ofBitVec5 (rvRs1 m),
             raddr2 := Reg.ofBitVec5 (rvRs2 m), ren1 := !j, ren2 := r2,
             rd := if Reg.ofBitVec5 (rvRd m) == .x0 then none else some
               (Reg.ofBitVec5 (rvRd m)) } := by
  rw [bioDecode32_eq_some h32 hd hs, hj, hr2, hrd]

private theorem bioDecode32_eq_none_of_none {m : BitVec 32}
    (h32 : m.extractLsb' 0 2 = 3#2) (hd : decode32 .RV32 m = none) :
    bioDecode (m.extractLsb' 0 16) m = none := by
  simp [bioDecode, h32, hd]

private theorem bioDecode32_eq_none_of_unsup {m : BitVec 32} {ins : Instr}
    (h32 : m.extractLsb' 0 2 = 3#2) (hd : decode32 .RV32 m = some ins)
    (hu : isBioSupportedOp ins.op = false) :
    bioDecode (m.extractLsb' 0 16) m = none := by
  simp [bioDecode, h32, hd, hu]

private theorem isBioSupportedOp_decodeAmo_false (m : BitVec 32) (ins : Instr)
    (h : decodeAmo m = some ins) : isBioSupportedOp ins.op = false := by
  unfold decodeAmo at h
  cases h3 : (rvFunct3 m == 2#3)
  · simp [h3] at h
  · simp only [h3, ↓reduceIte] at h
    generalize m.extractLsb' 27 5 = f5 at h
    generalize rvRs2 m = r2 at h
    revert h
    have hcases : ∀ (f5 : BitVec 5),
        f5 = 0b00010#5 ∨ f5 = 0b00011#5 ∨ f5 = 0b00001#5 ∨ f5 = 0b00000#5 ∨
        f5 = 0b00100#5 ∨ f5 = 0b01100#5 ∨ f5 = 0b01000#5 ∨ f5 = 0b10000#5 ∨
        f5 = 0b10100#5 ∨ f5 = 0b11000#5 ∨ f5 = 0b11100#5 ∨
        (f5 ≠ 0b00010#5 ∧ f5 ≠ 0b00011#5 ∧ f5 ≠ 0b00001#5 ∧ f5 ≠ 0b00000#5 ∧
         f5 ≠ 0b00100#5 ∧ f5 ≠ 0b01100#5 ∧ f5 ≠ 0b01000#5 ∧ f5 ≠ 0b10000#5 ∧
         f5 ≠ 0b10100#5 ∧ f5 ≠ 0b11000#5 ∧ f5 ≠ 0b11100#5) := by
      intro x; revert x; decide
    rcases hcases f5 with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    · intro h; cases hr : (r2 == 0#5)
      · simp [hr] at h
      · simp only [hr, ↓reduceIte] at h; cases h; rfl
    · intro h; cases h; rfl
    · intro h; cases h; rfl
    · intro h; cases h; rfl
    · intro h; cases h; rfl
    · intro h; cases h; rfl
    · intro h; cases h; rfl
    · intro h; cases h; rfl
    · intro h; cases h; rfl
    · intro h; cases h; rfl
    · intro h; cases h; rfl
    · intro h
      simp only [beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3, beq_false_of_ne h4,
        beq_false_of_ne h5, beq_false_of_ne h6, beq_false_of_ne h7, beq_false_of_ne h8,
        beq_false_of_ne h9, beq_false_of_ne h10, beq_false_of_ne h11] at h
      cases h

private theorem isBioSupportedOp_decodeSystem_false (m : BitVec 32) (ins : Instr)
    (h : decodeSystem m = some ins) : isBioSupportedOp ins.op = false := by
  unfold decodeSystem at h
  rcases QuartzSimp.bv3_cases (rvFunct3 m) with
    hf | hf | hf | hf | hf | hf | hf | hf
  · rw [hf] at h
    cases h1 : (m == 0x00000073#32)
    · rw [h1] at h
      cases h2 : (m == 0x00100073#32)
      · rw [h2] at h
        cases h3 : (m == 0x30200073#32)
        · rw [h3] at h
          cases h4 : (m == 0x10500073#32)
          · rw [h4] at h; cases h
          · rw [h4] at h; cases h; rfl
        · rw [h3] at h; cases h; rfl
      · rw [h2] at h; cases h; rfl
    · rw [h1] at h; cases h; rfl
  · rw [hf] at h; cases h; rfl
  · rw [hf] at h; cases h; rfl
  · rw [hf] at h; cases h; rfl
  · rw [hf] at h; cases h
  · rw [hf] at h; cases h; rfl
  · rw [hf] at h; cases h; rfl
  · rw [hf] at h; cases h; rfl

private theorem bv_app_assoc_j (a : BitVec 1) (b : BitVec 8) (c : BitVec 1)
    (d : BitVec 10) (e : BitVec 1) :
    ((a ++ (b ++ (c ++ d))).cast (by decide) : BitVec 20) ++ e =
      a ++ (b ++ (c ++ (d ++ e))) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_cast]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _
  | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ => rfl
  | _ + 21, hi => omega

private theorem jal32_imm_eq (m : BitVec 32) :
    (((((m.extractLsb' 31 1 ++ (m.extractLsb' 12 8 ++
        (m.extractLsb' 20 1 ++ m.extractLsb' 21 10))).cast (by decide) :
          BitVec 20).signExtend 31) ++
      0#1 : BitVec 32)) = (rvImmJ m).toBitVec.setWidth 32 := by
  unfold rvImmJ
  rw [bv_setWidth_signExtend_32_64, bv_immJ_append0 _ (by decide), bv_app_assoc_j]

private theorem picoDecode32_lui {m : BitVec 32} (h32 : m.extractLsb' 0 2 = 3#2)
    (hop : m.extractLsb' 0 7 = 0x37#7) : PicoDecodeExact m := by
  have hdec : decode32 .RV32 m =
      some ⟨.LUI (Reg.ofBitVec5 (rvRd m)) (.int64 (rvImmU m))⟩ := by
    unfold decode32 rvOpcode; rw [hop]; rfl
  unfold PicoDecodeExact
  rw [bioDecode32_eq_some_rd false false h32 hdec rfl rfl rfl rfl, picoDecodeAll_32 h32,
    picoExpandRvc_of_32 h32]
  constructor
  · simp [PicoPortsMatch, picoDecodeDirect, decodeStage1_32, instrTrapEval, picoRen2,
      picoEffectiveRd, hop, rvRs1, rvRs2, rvRd, isMulOp, bv_ofBitVec5_eq_zero_iff]
  · refine PicoOpSpec.lui (Reg.ofBitVec5 (rvRd m)) (rvImmU m) rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [picoDecodeDirect, decodeStage1_32, rvRd]; exact (Reg.toBitVec5_ofBitVec5 _).symm
    · simp only [picoDecodeDirect, decodeStage1_32, hop, rvImmU]; exact (bv_immU_shift12 _).symm
    all_goals simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop]

private theorem picoDecode32_auipc {m : BitVec 32} (h32 : m.extractLsb' 0 2 = 3#2)
    (hop : m.extractLsb' 0 7 = 0x17#7) : PicoDecodeExact m := by
  have hdec : decode32 .RV32 m =
      some ⟨.AUIPC (Reg.ofBitVec5 (rvRd m)) (.int64 (rvImmU m))⟩ := by
    unfold decode32 rvOpcode; rw [hop]; rfl
  unfold PicoDecodeExact
  rw [bioDecode32_eq_some_rd false false h32 hdec rfl rfl rfl rfl, picoDecodeAll_32 h32,
    picoExpandRvc_of_32 h32]
  constructor
  · simp [PicoPortsMatch, picoDecodeDirect, decodeStage1_32, instrTrapEval, picoRen2,
      picoEffectiveRd, hop, rvRs1, rvRs2, rvRd, isMulOp, bv_ofBitVec5_eq_zero_iff]
  · refine PicoOpSpec.auipc (Reg.ofBitVec5 (rvRd m)) (rvImmU m) rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [picoDecodeDirect, decodeStage1_32, rvRd]; exact (Reg.toBitVec5_ofBitVec5 _).symm
    · simp only [picoDecodeDirect, decodeStage1_32, hop, rvImmU]; exact (bv_immU_shift12 _).symm
    all_goals simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop]

private theorem picoDecode32_jal {m : BitVec 32} (h32 : m.extractLsb' 0 2 = 3#2)
    (hop : m.extractLsb' 0 7 = 0x6f#7) : PicoDecodeExact m := by
  have hdec : decode32 .RV32 m =
      some ⟨.JAL (Reg.ofBitVec5 (rvRd m)) (.int64 (rvImmJ m))⟩ := by
    unfold decode32 rvOpcode; rw [hop]; rfl
  unfold PicoDecodeExact
  rw [bioDecode32_eq_some_rd true false h32 hdec rfl rfl rfl rfl, picoDecodeAll_32 h32,
    picoExpandRvc_of_32 h32]
  constructor
  · simp [PicoPortsMatch, picoDecodeDirect, decodeStage1_32, instrTrapEval, picoRen2,
      picoEffectiveRd, hop, rvRs1, rvRs2, rvRd, isMulOp, bv_ofBitVec5_eq_zero_iff]
  · refine PicoOpSpec.jal (Reg.ofBitVec5 (rvRd m)) (rvImmJ m) rfl ?_ ?_ ?_
    · simp only [picoDecodeDirect, decodeStage1_32, rvRd]; exact (Reg.toBitVec5_ofBitVec5 _).symm
    · simp only [picoDecodeDirect, decodeStage1_32]; exact jal32_imm_eq m
    · simp [picoDecodeDirect, decodeStage1_32, hop]

private theorem picoDecode32_jalr {m : BitVec 32} (h32 : m.extractLsb' 0 2 = 3#2)
    (hop : m.extractLsb' 0 7 = 0x67#7) : PicoDecodeExact m := by
  unfold PicoDecodeExact
  by_cases hf3 : m.extractLsb' 12 3 = 0#3
  · have hdec : decode32 .RV32 m =
        some ⟨.JALR (Reg.ofBitVec5 (rvRd m)) (Reg.ofBitVec5 (rvRs1 m)) (.int64 (rvImmI m))⟩ := by
      unfold decode32 rvOpcode rvFunct3; rw [hop, hf3]; rfl
    rw [bioDecode32_eq_some_rd false false h32 hdec rfl rfl rfl rfl, picoDecodeAll_32 h32,
      picoExpandRvc_of_32 h32]
    constructor
    · simp [PicoPortsMatch, picoDecodeDirect, decodeStage1_32, instrTrapEval, picoRen2,
        picoEffectiveRd, hop, hf3, rvRs1, rvRs2, rvRd, isMulOp, bv_ofBitVec5_eq_zero_iff]
    · refine PicoOpSpec.jalr (Reg.ofBitVec5 (rvRd m)) (Reg.ofBitVec5 (rvRs1 m)) (rvImmI m)
        rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · simp only [picoDecodeDirect, decodeStage1_32, rvRd]; exact (Reg.toBitVec5_ofBitVec5 _).symm
      · simp only [picoDecodeDirect, decodeStage1_32, rvRs1]; exact (Reg.toBitVec5_ofBitVec5 _).symm
      · simp only [picoDecodeDirect, decodeStage1_32, hop, hf3, rvImmI]
        exact (bv_setWidth_signExtend_32_64 _).symm
      all_goals simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf3]
  · have hbf3 : (m.extractLsb' 12 3 == 0#3) = false := beq_false_of_ne hf3
    have hdec : decode32 .RV32 m = none := by
      unfold decode32 rvOpcode rvFunct3; rw [hop, hbf3]; rfl
    rw [bioDecode32_eq_none_of_none h32 hdec, picoDecodeAll_32 h32, picoExpandRvc_of_32 h32]
    simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hbf3,
      decodeMulKind, isPcpiMulOpcode]

private theorem picoDecode32_branch {m : BitVec 32} (h32 : m.extractLsb' 0 2 = 3#2)
    (hop : m.extractLsb' 0 7 = 0x63#7) : PicoDecodeExact m := by
  have hgo : ∀ (k : PicoBranchKind) (f3 : BitVec 3),
      m.extractLsb' 12 3 = f3 →
      decode32 .RV32 m =
        some ⟨k.toOp (Reg.ofBitVec5 (rvRs1 m)) (Reg.ofBitVec5 (rvRs2 m)) (rvImmB m)⟩ →
      PicoBranchFlags (picoDecodeDirect (decodeStage1_32 m) m) k →
      instrTrapEval (picoDecodeDirect (decodeStage1_32 m) m) = 0#1 →
      PicoDecodeExact m := by
    intro k f3 _ hdec hfl htr
    have hsup : isBioSupportedOp (k.toOp (Reg.ofBitVec5 (rvRs1 m)) (Reg.ofBitVec5 (rvRs2 m))
        (rvImmB m)) = true := by cases k <;> rfl
    have hjal : isJalOp (k.toOp (Reg.ofBitVec5 (rvRs1 m)) (Reg.ofBitVec5 (rvRs2 m))
        (rvImmB m)) = false := by cases k <;> rfl
    have hren2 : opRen2 (k.toOp (Reg.ofBitVec5 (rvRs1 m)) (Reg.ofBitVec5 (rvRs2 m))
        (rvImmB m)) = true := by cases k <;> rfl
    have hrd : bioDestReg (k.toOp (Reg.ofBitVec5 (rvRs1 m)) (Reg.ofBitVec5 (rvRs2 m))
        (rvImmB m)) (Reg.ofBitVec5 (rvRd m)) = none := by cases k <;> rfl
    have hmul : isMulOp (k.toOp (Reg.ofBitVec5 (rvRs1 m)) (Reg.ofBitVec5 (rvRs2 m))
        (rvImmB m)) = false := by cases k <;> rfl
    unfold PicoDecodeExact
    rw [bioDecode32_eq_some h32 hdec hsup, picoDecodeAll_32 h32, picoExpandRvc_of_32 h32]
    refine ⟨?_, PicoOpSpec.branch k _ _ (rvImmB m) rfl ?_ ?_ ?_ htr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hfl⟩
    · unfold PicoPortsMatch
      rw [hjal, hren2, hrd, hmul, htr]
      simp [picoDecodeDirect, decodeStage1_32, picoRen2, picoEffectiveRd, hop, rvRs1, rvRs2]
    · simp only [picoDecodeDirect, decodeStage1_32, rvRs1]; exact (Reg.toBitVec5_ofBitVec5 _).symm
    · simp only [picoDecodeDirect, decodeStage1_32, rvRs2]; exact (Reg.toBitVec5_ofBitVec5 _).symm
    · simp only [picoDecodeDirect, decodeStage1_32, hop, rvImmB]
      exact (bv_setWidth_signExtend_32_64 _).symm
    all_goals simp [picoDecodeDirect, decodeStage1_32, hop]
  have hfail : ∀ f3 : BitVec 3, m.extractLsb' 12 3 = f3 →
      decode32 .RV32 m = none →
      instrTrapEval (picoDecodeDirect (decodeStage1_32 m) m) = 1#1 → PicoDecodeExact m := by
    intro _ _ hdec htr
    unfold PicoDecodeExact
    rw [bioDecode32_eq_none_of_none h32 hdec, picoDecodeAll_32 h32, picoExpandRvc_of_32 h32]
    exact ⟨htr, by simp [decodeMulKind, isPcpiMulOpcode, hop]⟩
  rcases QuartzSimp.bv3_cases (m.extractLsb' 12 3) with
    hf | hf | hf | hf | hf | hf | hf | hf
  · exact hgo .beq 0#3 hf (by unfold decode32 decodeBranch rvOpcode rvFunct3; rw [hop, hf]; rfl)
      (by simp [PicoBranchFlags, picoDecodeDirect, decodeStage1_32, hop, hf]; decide)
      (by simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf])
  · exact hgo .bne 1#3 hf (by unfold decode32 decodeBranch rvOpcode rvFunct3; rw [hop, hf]; rfl)
      (by simp [PicoBranchFlags, picoDecodeDirect, decodeStage1_32, hop, hf]; decide)
      (by simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf])
  · exact hfail 2#3 hf (by unfold decode32 decodeBranch rvOpcode rvFunct3; rw [hop, hf]; rfl)
      (by simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf])
  · exact hfail 3#3 hf (by unfold decode32 decodeBranch rvOpcode rvFunct3; rw [hop, hf]; rfl)
      (by simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf])
  · exact hgo .blt 4#3 hf (by unfold decode32 decodeBranch rvOpcode rvFunct3; rw [hop, hf]; rfl)
      (by simp [PicoBranchFlags, picoDecodeDirect, decodeStage1_32, hop, hf]; decide)
      (by simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf])
  · exact hgo .bge 5#3 hf (by unfold decode32 decodeBranch rvOpcode rvFunct3; rw [hop, hf]; rfl)
      (by simp [PicoBranchFlags, picoDecodeDirect, decodeStage1_32, hop, hf]; decide)
      (by simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf])
  · exact hgo .bltu 6#3 hf (by unfold decode32 decodeBranch rvOpcode rvFunct3; rw [hop, hf]; rfl)
      (by simp [PicoBranchFlags, picoDecodeDirect, decodeStage1_32, hop, hf]; decide)
      (by simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf])
  · exact hgo .bgeu 7#3 hf (by unfold decode32 decodeBranch rvOpcode rvFunct3; rw [hop, hf]; rfl)
      (by simp [PicoBranchFlags, picoDecodeDirect, decodeStage1_32, hop, hf]; decide)
      (by simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf])

private theorem picoDecode32_load {m : BitVec 32} (h32 : m.extractLsb' 0 2 = 3#2)
    (hop : m.extractLsb' 0 7 = 0x03#7) : PicoDecodeExact m := by
  have hgo : ∀ (k : PicoLoadKind) (f3 : BitVec 3),
      m.extractLsb' 12 3 = f3 →
      decode32 .RV32 m =
        some ⟨k.toOp (Reg.ofBitVec5 (rvRd m)) (Reg.ofBitVec5 (rvRs1 m)) (rvImmI m)⟩ →
      PicoLoadFlags (picoDecodeDirect (decodeStage1_32 m) m) k →
      instrTrapEval (picoDecodeDirect (decodeStage1_32 m) m) = 0#1 →
      PicoDecodeExact m := by
    intro k _ _ hdec hfl htr
    have hsup : isBioSupportedOp (k.toOp (Reg.ofBitVec5 (rvRd m)) (Reg.ofBitVec5 (rvRs1 m))
        (rvImmI m)) = true := by cases k <;> rfl
    have hjal : isJalOp (k.toOp (Reg.ofBitVec5 (rvRd m)) (Reg.ofBitVec5 (rvRs1 m))
        (rvImmI m)) = false := by cases k <;> rfl
    have hren2 : opRen2 (k.toOp (Reg.ofBitVec5 (rvRd m)) (Reg.ofBitVec5 (rvRs1 m))
        (rvImmI m)) = false := by cases k <;> rfl
    have hrd : bioDestReg (k.toOp (Reg.ofBitVec5 (rvRd m)) (Reg.ofBitVec5 (rvRs1 m))
        (rvImmI m)) (Reg.ofBitVec5 (rvRd m)) =
        if Reg.ofBitVec5 (rvRd m) == .x0 then none else some (Reg.ofBitVec5 (rvRd m)) := by
      cases k <;> rfl
    have hmul : isMulOp (k.toOp (Reg.ofBitVec5 (rvRd m)) (Reg.ofBitVec5 (rvRs1 m))
        (rvImmI m)) = false := by cases k <;> rfl
    unfold PicoDecodeExact
    rw [bioDecode32_eq_some h32 hdec hsup, picoDecodeAll_32 h32, picoExpandRvc_of_32 h32]
    refine ⟨?_, PicoOpSpec.load k _ _ (rvImmI m) rfl ?_ ?_ ?_ htr ?_ ?_ ?_ ?_ hfl⟩
    · unfold PicoPortsMatch
      rw [hjal, hren2, hrd, hmul, htr]
      simp [picoDecodeDirect, decodeStage1_32, picoRen2, picoEffectiveRd, hop,
        rvRs1, rvRs2, rvRd, bv_ofBitVec5_eq_zero_iff]
    · simp only [picoDecodeDirect, decodeStage1_32, rvRd]; exact (Reg.toBitVec5_ofBitVec5 _).symm
    · simp only [picoDecodeDirect, decodeStage1_32, rvRs1]; exact (Reg.toBitVec5_ofBitVec5 _).symm
    · simp only [picoDecodeDirect, decodeStage1_32, hop, rvImmI]
      exact (bv_setWidth_signExtend_32_64 _).symm
    all_goals simp [picoDecodeDirect, decodeStage1_32, hop]
  have hfail : ∀ f3 : BitVec 3, m.extractLsb' 12 3 = f3 →
      decode32 .RV32 m = none →
      instrTrapEval (picoDecodeDirect (decodeStage1_32 m) m) = 1#1 → PicoDecodeExact m := by
    intro _ _ hdec htr
    unfold PicoDecodeExact
    rw [bioDecode32_eq_none_of_none h32 hdec, picoDecodeAll_32 h32, picoExpandRvc_of_32 h32]
    exact ⟨htr, by simp [decodeMulKind, isPcpiMulOpcode, hop]⟩
  rcases QuartzSimp.bv3_cases (m.extractLsb' 12 3) with
    hf | hf | hf | hf | hf | hf | hf | hf
  · exact hgo .lb 0#3 hf (by unfold decode32 decodeLoad rvOpcode rvFunct3; rw [hop, hf]; rfl)
      (by simp [PicoLoadFlags, picoDecodeDirect, decodeStage1_32, hop, hf]; decide)
      (by simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf])
  · exact hgo .lh 1#3 hf (by unfold decode32 decodeLoad rvOpcode rvFunct3; rw [hop, hf]; rfl)
      (by simp [PicoLoadFlags, picoDecodeDirect, decodeStage1_32, hop, hf]; decide)
      (by simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf])
  · exact hgo .lw 2#3 hf (by unfold decode32 decodeLoad rvOpcode rvFunct3; rw [hop, hf]; rfl)
      (by simp [PicoLoadFlags, picoDecodeDirect, decodeStage1_32, hop, hf]; decide)
      (by simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf])
  · exact hfail 3#3 hf (by unfold decode32 decodeLoad rvOpcode rvFunct3; rw [hop, hf]; rfl)
      (by simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf])
  · exact hgo .lbu 4#3 hf (by unfold decode32 decodeLoad rvOpcode rvFunct3; rw [hop, hf]; rfl)
      (by simp [PicoLoadFlags, picoDecodeDirect, decodeStage1_32, hop, hf]; decide)
      (by simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf])
  · exact hgo .lhu 5#3 hf (by unfold decode32 decodeLoad rvOpcode rvFunct3; rw [hop, hf]; rfl)
      (by simp [PicoLoadFlags, picoDecodeDirect, decodeStage1_32, hop, hf]; decide)
      (by simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf])
  · exact hfail 6#3 hf (by unfold decode32 decodeLoad rvOpcode rvFunct3; rw [hop, hf]; rfl)
      (by simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf])
  · exact hfail 7#3 hf (by unfold decode32 decodeLoad rvOpcode rvFunct3; rw [hop, hf]; rfl)
      (by simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf])

private theorem picoDecode32_store {m : BitVec 32} (h32 : m.extractLsb' 0 2 = 3#2)
    (hop : m.extractLsb' 0 7 = 0x23#7) : PicoDecodeExact m := by
  have hgo : ∀ (k : PicoStoreKind) (f3 : BitVec 3),
      m.extractLsb' 12 3 = f3 →
      decode32 .RV32 m =
        some ⟨k.toOp (Reg.ofBitVec5 (rvRs1 m)) (Reg.ofBitVec5 (rvRs2 m)) (rvImmS m)⟩ →
      PicoStoreFlags (picoDecodeDirect (decodeStage1_32 m) m) k →
      instrTrapEval (picoDecodeDirect (decodeStage1_32 m) m) = 0#1 →
      PicoDecodeExact m := by
    intro k _ _ hdec hfl htr
    have hsup : isBioSupportedOp (k.toOp (Reg.ofBitVec5 (rvRs1 m)) (Reg.ofBitVec5 (rvRs2 m))
        (rvImmS m)) = true := by cases k <;> rfl
    have hjal : isJalOp (k.toOp (Reg.ofBitVec5 (rvRs1 m)) (Reg.ofBitVec5 (rvRs2 m))
        (rvImmS m)) = false := by cases k <;> rfl
    have hren2 : opRen2 (k.toOp (Reg.ofBitVec5 (rvRs1 m)) (Reg.ofBitVec5 (rvRs2 m))
        (rvImmS m)) = true := by cases k <;> rfl
    have hrd : bioDestReg (k.toOp (Reg.ofBitVec5 (rvRs1 m)) (Reg.ofBitVec5 (rvRs2 m))
        (rvImmS m)) (Reg.ofBitVec5 (rvRd m)) = none := by cases k <;> rfl
    have hmul : isMulOp (k.toOp (Reg.ofBitVec5 (rvRs1 m)) (Reg.ofBitVec5 (rvRs2 m))
        (rvImmS m)) = false := by cases k <;> rfl
    unfold PicoDecodeExact
    rw [bioDecode32_eq_some h32 hdec hsup, picoDecodeAll_32 h32, picoExpandRvc_of_32 h32]
    refine ⟨?_, PicoOpSpec.store k _ _ (rvImmS m) rfl ?_ ?_ ?_ htr ?_ ?_ ?_ ?_ ?_ ?_ ?_ hfl⟩
    · unfold PicoPortsMatch
      rw [hjal, hren2, hrd, hmul, htr]
      simp [picoDecodeDirect, decodeStage1_32, picoRen2, picoEffectiveRd, hop, rvRs1, rvRs2]
    · simp only [picoDecodeDirect, decodeStage1_32, rvRs1]; exact (Reg.toBitVec5_ofBitVec5 _).symm
    · simp only [picoDecodeDirect, decodeStage1_32, rvRs2]; exact (Reg.toBitVec5_ofBitVec5 _).symm
    · simp only [picoDecodeDirect, decodeStage1_32, hop, rvImmS]
      exact (bv_setWidth_signExtend_32_64 _).symm
    all_goals simp [picoDecodeDirect, decodeStage1_32, hop]
  rcases QuartzSimp.bv3_cases (m.extractLsb' 12 3) with
    hf | hf | hf | hf | hf | hf | hf | hf
  · exact hgo .sb 0#3 hf (by unfold decode32 decodeStore rvOpcode rvFunct3; rw [hop, hf]; rfl)
      (by simp [PicoStoreFlags, picoDecodeDirect, decodeStage1_32, hop, hf]; decide)
      (by simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf])
  · exact hgo .sh 1#3 hf (by unfold decode32 decodeStore rvOpcode rvFunct3; rw [hop, hf]; rfl)
      (by simp [PicoStoreFlags, picoDecodeDirect, decodeStage1_32, hop, hf]; decide)
      (by simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf])
  · exact hgo .sw 2#3 hf (by unfold decode32 decodeStore rvOpcode rvFunct3; rw [hop, hf]; rfl)
      (by simp [PicoStoreFlags, picoDecodeDirect, decodeStage1_32, hop, hf]; decide)
      (by simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf])
  all_goals
    unfold PicoDecodeExact
    rw [bioDecode32_eq_none_of_none h32
        (by unfold decode32 decodeStore rvOpcode rvFunct3; rw [hop, hf]; rfl),
      picoDecodeAll_32 h32, picoExpandRvc_of_32 h32]
    simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf, decodeMulKind, isPcpiMulOpcode]

private theorem picoDecode32_opImm {m : BitVec 32} (h32 : m.extractLsb' 0 2 = 3#2)
    (hop : m.extractLsb' 0 7 = 0x13#7) : PicoDecodeExact m := by
  have hgoAi : ∀ (k : PicoAluImmKind) (f3 : BitVec 3),
      m.extractLsb' 12 3 = f3 →
      decode32 .RV32 m =
        some ⟨k.toOp (Reg.ofBitVec5 (rvRd m)) (Reg.ofBitVec5 (rvRs1 m)) (rvImmI m)⟩ →
      PicoAluImmFlags (picoDecodeDirect (decodeStage1_32 m) m) k →
      instrTrapEval (picoDecodeDirect (decodeStage1_32 m) m) = 0#1 →
      (picoDecodeDirect (decodeStage1_32 m) m).cls.is_jalr_addi_slti_sltiu_xori_ori_andi = 1#1 →
      (picoDecodeDirect (decodeStage1_32 m) m).cls.is_slli_srli_srai = 0#1 →
      PicoDecodeExact m := by
    intro k _ _ hdec hfl htr hja hsh
    have hsup : isBioSupportedOp (k.toOp (Reg.ofBitVec5 (rvRd m)) (Reg.ofBitVec5 (rvRs1 m))
        (rvImmI m)) = true := by cases k <;> rfl
    have hjal : isJalOp (k.toOp (Reg.ofBitVec5 (rvRd m)) (Reg.ofBitVec5 (rvRs1 m))
        (rvImmI m)) = false := by cases k <;> rfl
    have hren2 : opRen2 (k.toOp (Reg.ofBitVec5 (rvRd m)) (Reg.ofBitVec5 (rvRs1 m))
        (rvImmI m)) = false := by cases k <;> rfl
    have hrd : bioDestReg (k.toOp (Reg.ofBitVec5 (rvRd m)) (Reg.ofBitVec5 (rvRs1 m))
        (rvImmI m)) (Reg.ofBitVec5 (rvRd m)) =
        if Reg.ofBitVec5 (rvRd m) == .x0 then none else some (Reg.ofBitVec5 (rvRd m)) := by
      cases k <;> rfl
    have hmul : isMulOp (k.toOp (Reg.ofBitVec5 (rvRd m)) (Reg.ofBitVec5 (rvRs1 m))
        (rvImmI m)) = false := by cases k <;> rfl
    unfold PicoDecodeExact
    rw [bioDecode32_eq_some h32 hdec hsup, picoDecodeAll_32 h32, picoExpandRvc_of_32 h32]
    refine ⟨?_, PicoOpSpec.aluImm k _ _ (rvImmI m) rfl ?_ ?_ ?_ htr ?_ ?_ ?_ ?_ hja hsh ?_ hfl⟩
    · unfold PicoPortsMatch
      rw [hjal, hren2, hrd, hmul, htr]
      have hr2 : picoRen2 (picoDecodeDirect (decodeStage1_32 m) m) = false := by
        simp [picoRen2, hja]
      rw [hr2]
      simp [picoDecodeDirect, decodeStage1_32, picoEffectiveRd, hop, rvRs1, rvRs2, rvRd,
        bv_ofBitVec5_eq_zero_iff]
    · simp only [picoDecodeDirect, decodeStage1_32, rvRd]; exact (Reg.toBitVec5_ofBitVec5 _).symm
    · simp only [picoDecodeDirect, decodeStage1_32, rvRs1]; exact (Reg.toBitVec5_ofBitVec5 _).symm
    · simp only [picoDecodeDirect, decodeStage1_32, hop, rvImmI]
      exact (bv_setWidth_signExtend_32_64 _).symm
    all_goals simp [picoDecodeDirect, decodeStage1_32, hop]
  have hgoSh : ∀ (k : PicoShiftImmKind) (f3 : BitVec 3) (f7 : BitVec 7),
      m.extractLsb' 12 3 = f3 → m.extractLsb' 25 7 = f7 →
      decode32 .RV32 m =
        some ⟨k.toOp (Reg.ofBitVec5 (rvRd m)) (Reg.ofBitVec5 (rvRs1 m)) (m.extractLsb' 20 5).toNat⟩
          →
      PicoShiftImmFlags (picoDecodeDirect (decodeStage1_32 m) m) k →
      instrTrapEval (picoDecodeDirect (decodeStage1_32 m) m) = 0#1 →
      (picoDecodeDirect (decodeStage1_32 m) m).cls.is_jalr_addi_slti_sltiu_xori_ori_andi = 0#1 →
      (picoDecodeDirect (decodeStage1_32 m) m).cls.is_slli_srli_srai = 1#1 →
      PicoDecodeExact m := by
    intro k _ _ _ _ hdec hfl htr hja hsh
    have hsup : isBioSupportedOp (k.toOp (Reg.ofBitVec5 (rvRd m)) (Reg.ofBitVec5 (rvRs1 m))
        (m.extractLsb' 20 5).toNat) = true := by cases k <;> rfl
    have hjal : isJalOp (k.toOp (Reg.ofBitVec5 (rvRd m)) (Reg.ofBitVec5 (rvRs1 m))
        (m.extractLsb' 20 5).toNat) = false := by cases k <;> rfl
    have hren2 : opRen2 (k.toOp (Reg.ofBitVec5 (rvRd m)) (Reg.ofBitVec5 (rvRs1 m))
        (m.extractLsb' 20 5).toNat) = false := by cases k <;> rfl
    have hrd : bioDestReg (k.toOp (Reg.ofBitVec5 (rvRd m)) (Reg.ofBitVec5 (rvRs1 m))
        (m.extractLsb' 20 5).toNat) (Reg.ofBitVec5 (rvRd m)) =
        if Reg.ofBitVec5 (rvRd m) == .x0 then none else some (Reg.ofBitVec5 (rvRd m)) := by
      cases k <;> rfl
    have hmul : isMulOp (k.toOp (Reg.ofBitVec5 (rvRd m)) (Reg.ofBitVec5 (rvRs1 m))
        (m.extractLsb' 20 5).toNat) = false := by cases k <;> rfl
    unfold PicoDecodeExact
    rw [bioDecode32_eq_some h32 hdec hsup, picoDecodeAll_32 h32, picoExpandRvc_of_32 h32]
    refine ⟨?_,
      PicoOpSpec.shiftImm k _ _ (m.extractLsb' 20 5) rfl ?_ ?_ ?_ htr ?_ ?_ ?_ ?_ hja hsh ?_ hfl⟩
    · unfold PicoPortsMatch
      rw [hjal, hren2, hrd, hmul, htr]
      have hr2 : picoRen2 (picoDecodeDirect (decodeStage1_32 m) m) = false := by
        simp [picoRen2, hsh]
      rw [hr2]
      simp [picoDecodeDirect, decodeStage1_32, picoEffectiveRd, hop, rvRs1, rvRs2, rvRd,
        bv_ofBitVec5_eq_zero_iff]
    · simp only [picoDecodeDirect, decodeStage1_32, rvRd]; exact (Reg.toBitVec5_ofBitVec5 _).symm
    · simp only [picoDecodeDirect, decodeStage1_32, rvRs1]; exact (Reg.toBitVec5_ofBitVec5 _).symm
    all_goals simp [picoDecodeDirect, decodeStage1_32, hop]
  rcases QuartzSimp.bv3_cases (m.extractLsb' 12 3) with
    hf | hf | hf | hf | hf | hf | hf | hf
  · exact hgoAi .addi 0#3 hf (by unfold decode32 decodeOpImm rvOpcode rvFunct3; rw [hop, hf]; rfl)
      (by simp [PicoAluImmFlags, picoDecodeDirect, decodeStage1_32, hop, hf]; decide)
      (by simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf])
      (by simp [picoDecodeDirect, decodeStage1_32, hop, hf])
      (by simp [picoDecodeDirect, decodeStage1_32, hop, hf])
  · by_cases hf7 : m.extractLsb' 25 7 = 0#7
    · exact hgoSh .slli 1#3 0#7 hf hf7
        (by unfold decode32 decodeOpImm rvOpcode rvFunct3 rvFunct7; rw [hop, hf, hf7]; rfl)
        (by simp [PicoShiftImmFlags, picoDecodeDirect, decodeStage1_32, hop, hf, hf7]; decide)
        (by simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf, hf7])
        (by simp [picoDecodeDirect, decodeStage1_32, hop, hf])
        (by simp [picoDecodeDirect, decodeStage1_32, hop, hf, hf7])
    · have hbf7 : (m.extractLsb' 25 7 == 0#7) = false := beq_false_of_ne hf7
      unfold PicoDecodeExact
      rw [bioDecode32_eq_none_of_none h32
          (by unfold decode32 decodeOpImm rvOpcode rvFunct3 rvFunct7; dsimp only; rw [hop, hf,
            hbf7]; rfl),
        picoDecodeAll_32 h32, picoExpandRvc_of_32 h32]
      simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf, hbf7,
        decodeMulKind, isPcpiMulOpcode]
  · exact hgoAi .slti 2#3 hf (by unfold decode32 decodeOpImm rvOpcode rvFunct3; rw [hop, hf]; rfl)
      (by simp [PicoAluImmFlags, picoDecodeDirect, decodeStage1_32, hop, hf]; decide)
      (by simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf])
      (by simp [picoDecodeDirect, decodeStage1_32, hop, hf])
      (by simp [picoDecodeDirect, decodeStage1_32, hop, hf])
  · exact hgoAi .sltiu 3#3 hf (by unfold decode32 decodeOpImm rvOpcode rvFunct3; rw [hop, hf]; rfl)
      (by simp [PicoAluImmFlags, picoDecodeDirect, decodeStage1_32, hop, hf]; decide)
      (by simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf])
      (by simp [picoDecodeDirect, decodeStage1_32, hop, hf])
      (by simp [picoDecodeDirect, decodeStage1_32, hop, hf])
  · exact hgoAi .xori 4#3 hf (by unfold decode32 decodeOpImm rvOpcode rvFunct3; rw [hop, hf]; rfl)
      (by simp [PicoAluImmFlags, picoDecodeDirect, decodeStage1_32, hop, hf]; decide)
      (by simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf])
      (by simp [picoDecodeDirect, decodeStage1_32, hop, hf])
      (by simp [picoDecodeDirect, decodeStage1_32, hop, hf])
  · by_cases hf7z : m.extractLsb' 25 7 = 0#7
    · exact hgoSh .srli 5#3 0#7 hf hf7z
        (by unfold decode32 decodeOpImm rvOpcode rvFunct3 rvFunct7; rw [hop, hf, hf7z]; rfl)
        (by simp [PicoShiftImmFlags, picoDecodeDirect, decodeStage1_32, hop, hf, hf7z]; decide)
        (by simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf, hf7z])
        (by simp [picoDecodeDirect, decodeStage1_32, hop, hf])
        (by simp [picoDecodeDirect, decodeStage1_32, hop, hf, hf7z])
    · by_cases hf7s : m.extractLsb' 25 7 = 0x20#7
      · exact hgoSh .srai 5#3 0x20#7 hf hf7s
          (by unfold decode32 decodeOpImm rvOpcode rvFunct3 rvFunct7; rw [hop, hf, hf7s]; rfl)
          (by simp [PicoShiftImmFlags, picoDecodeDirect, decodeStage1_32, hop, hf, hf7s]; decide)
          (by simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf, hf7s])
          (by simp [picoDecodeDirect, decodeStage1_32, hop, hf])
          (by simp [picoDecodeDirect, decodeStage1_32, hop, hf, hf7s])
      · have hbf7z : (m.extractLsb' 25 7 == 0#7) = false := beq_false_of_ne hf7z
        have hbf7s : (m.extractLsb' 25 7 == 0x20#7) = false := beq_false_of_ne hf7s
        unfold PicoDecodeExact
        rw [bioDecode32_eq_none_of_none h32
            (by unfold decode32 decodeOpImm rvOpcode rvFunct3 rvFunct7; dsimp only; rw [hop, hf,
              hbf7z, hbf7s]; rfl),
          picoDecodeAll_32 h32, picoExpandRvc_of_32 h32]
        simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf, hbf7z, hbf7s,
          decodeMulKind, isPcpiMulOpcode]
  · exact hgoAi .ori 6#3 hf (by unfold decode32 decodeOpImm rvOpcode rvFunct3; rw [hop, hf]; rfl)
      (by simp [PicoAluImmFlags, picoDecodeDirect, decodeStage1_32, hop, hf]; decide)
      (by simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf])
      (by simp [picoDecodeDirect, decodeStage1_32, hop, hf])
      (by simp [picoDecodeDirect, decodeStage1_32, hop, hf])
  · exact hgoAi .andi 7#3 hf (by unfold decode32 decodeOpImm rvOpcode rvFunct3; rw [hop, hf]; rfl)
      (by simp [PicoAluImmFlags, picoDecodeDirect, decodeStage1_32, hop, hf]; decide)
      (by simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf])
      (by simp [picoDecodeDirect, decodeStage1_32, hop, hf])
      (by simp [picoDecodeDirect, decodeStage1_32, hop, hf])

private theorem picoDecode32_opReg {m : BitVec 32} (h32 : m.extractLsb' 0 2 = 3#2)
    (hop : m.extractLsb' 0 7 = 0x33#7) : PicoDecodeExact m := by
  have h16 := lo16_ne_cebreak_of_32 h32
  have hgoAr : ∀ (k : PicoAluRegKind) (f3 : BitVec 3) (f7 : BitVec 7),
      m.extractLsb' 12 3 = f3 → m.extractLsb' 25 7 = f7 →
      decode32 .RV32 m =
        some ⟨k.toOp (Reg.ofBitVec5 (rvRd m)) (Reg.ofBitVec5 (rvRs1 m)) (Reg.ofBitVec5 (rvRs2 m))⟩ →
      PicoAluRegFlags (picoDecodeDirect (decodeStage1_32 m) m) k →
      instrTrapEval (picoDecodeDirect (decodeStage1_32 m) m) = 0#1 →
      PicoDecodeExact m := by
    intro k _ _ _ _ hdec hfl htr
    have hsup : isBioSupportedOp (k.toOp (Reg.ofBitVec5 (rvRd m)) (Reg.ofBitVec5 (rvRs1 m))
        (Reg.ofBitVec5 (rvRs2 m))) = true := by cases k <;> rfl
    have hjal : isJalOp (k.toOp (Reg.ofBitVec5 (rvRd m)) (Reg.ofBitVec5 (rvRs1 m))
        (Reg.ofBitVec5 (rvRs2 m))) = false := by cases k <;> rfl
    have hren2 : opRen2 (k.toOp (Reg.ofBitVec5 (rvRd m)) (Reg.ofBitVec5 (rvRs1 m))
        (Reg.ofBitVec5 (rvRs2 m))) = true := by cases k <;> rfl
    have hrd : bioDestReg (k.toOp (Reg.ofBitVec5 (rvRd m)) (Reg.ofBitVec5 (rvRs1 m))
        (Reg.ofBitVec5 (rvRs2 m))) (Reg.ofBitVec5 (rvRd m)) =
        if Reg.ofBitVec5 (rvRd m) == .x0 then none else some (Reg.ofBitVec5 (rvRd m)) := by
      cases k <;> rfl
    have hmul : isMulOp (k.toOp (Reg.ofBitVec5 (rvRd m)) (Reg.ofBitVec5 (rvRs1 m))
        (Reg.ofBitVec5 (rvRs2 m))) = false := by cases k <;> rfl
    unfold PicoDecodeExact
    rw [bioDecode32_eq_some h32 hdec hsup, picoDecodeAll_32 h32, picoExpandRvc_of_32 h32]
    refine ⟨?_, PicoOpSpec.aluReg k _ _ _ rfl ?_ ?_ ?_ htr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hfl⟩
    · unfold PicoPortsMatch
      rw [hjal, hren2, hrd, hmul, htr]
      simp [picoRen2, picoDecodeDirect, decodeStage1_32, picoEffectiveRd, hop,
        rvRs1, rvRs2, rvRd, bv_ofBitVec5_eq_zero_iff]
    · simp only [picoDecodeDirect, decodeStage1_32, rvRd]; exact (Reg.toBitVec5_ofBitVec5 _).symm
    · simp only [picoDecodeDirect, decodeStage1_32, rvRs1]; exact (Reg.toBitVec5_ofBitVec5 _).symm
    · simp only [picoDecodeDirect, decodeStage1_32, rvRs2]; exact (Reg.toBitVec5_ofBitVec5 _).symm
    all_goals simp [picoDecodeDirect, decodeStage1_32, hop]
  have hgoMul : ∀ (k : MulKind) (f3 : BitVec 3),
      m.extractLsb' 12 3 = f3 → m.extractLsb' 25 7 = 1#7 →
      decode32 .RV32 m =
        some ⟨mulKindToOp k (Reg.ofBitVec5 (rvRd m)) (Reg.ofBitVec5 (rvRs1 m))
          (Reg.ofBitVec5 (rvRs2 m))⟩ →
      decodeMulKind m = some k →
      PicoDecodeExact m := by
    intro k _ _ hf7 hdec hmk
    have hsup : isBioSupportedOp (mulKindToOp k (Reg.ofBitVec5 (rvRd m)) (Reg.ofBitVec5 (rvRs1 m))
        (Reg.ofBitVec5 (rvRs2 m))) = true := by cases k <;> rfl
    have hjal : isJalOp (mulKindToOp k (Reg.ofBitVec5 (rvRd m)) (Reg.ofBitVec5 (rvRs1 m))
        (Reg.ofBitVec5 (rvRs2 m))) = false := by cases k <;> rfl
    have hren2 : opRen2 (mulKindToOp k (Reg.ofBitVec5 (rvRd m)) (Reg.ofBitVec5 (rvRs1 m))
        (Reg.ofBitVec5 (rvRs2 m))) = true := by cases k <;> rfl
    have hrd : bioDestReg (mulKindToOp k (Reg.ofBitVec5 (rvRd m)) (Reg.ofBitVec5 (rvRs1 m))
        (Reg.ofBitVec5 (rvRs2 m))) (Reg.ofBitVec5 (rvRd m)) =
        if Reg.ofBitVec5 (rvRd m) == .x0 then none else some (Reg.ofBitVec5 (rvRd m)) := by
      cases k <;> rfl
    have hmul : isMulOp (mulKindToOp k (Reg.ofBitVec5 (rvRd m)) (Reg.ofBitVec5 (rvRs1 m))
        (Reg.ofBitVec5 (rvRs2 m))) = true := by cases k <;> rfl
    unfold PicoDecodeExact
    rw [bioDecode32_eq_some h32 hdec hsup, picoDecodeAll_32 h32, picoExpandRvc_of_32 h32]
    refine ⟨?_, PicoOpSpec.mul k _ _ _ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ hmk⟩
    · unfold PicoPortsMatch
      rw [hjal, hren2, hrd, hmul]
      simp [picoRen2, picoDecodeDirect, decodeStage1_32, instrTrapEval, picoEffectiveRd,
        hop, hf7, rvRs1, rvRs2, rvRd, bv_ofBitVec5_eq_zero_iff]
    · simp only [picoDecodeDirect, decodeStage1_32, rvRd]; exact (Reg.toBitVec5_ofBitVec5 _).symm
    · simp only [picoDecodeDirect, decodeStage1_32, rvRs1]; exact (Reg.toBitVec5_ofBitVec5 _).symm
    · simp only [picoDecodeDirect, decodeStage1_32, rvRs2]; exact (Reg.toBitVec5_ofBitVec5 _).symm
    · simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf7]
    · simp [picoDecodeDirect, decodeStage1_32, hop, h16]
    · simp [picoDecodeDirect, decodeStage1_32, hop]
    · simp [picoDecodeDirect, decodeStage1_32, hop]
  by_cases hf7z : m.extractLsb' 25 7 = 0#7
  · rcases QuartzSimp.bv3_cases (m.extractLsb' 12 3) with
      hf | hf | hf | hf | hf | hf | hf | hf
    · exact hgoAr .add 0#3 0#7 hf hf7z
        (by unfold decode32 decodeOpReg rvOpcode rvFunct3 rvFunct7; rw [hop, hf, hf7z]; rfl)
        (by simp [PicoAluRegFlags, picoDecodeDirect, decodeStage1_32, hop, hf, hf7z]; decide)
        (by simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf, hf7z])
    · exact hgoAr .sll 1#3 0#7 hf hf7z
        (by unfold decode32 decodeOpReg rvOpcode rvFunct3 rvFunct7; rw [hop, hf, hf7z]; rfl)
        (by simp [PicoAluRegFlags, picoDecodeDirect, decodeStage1_32, hop, hf, hf7z]; decide)
        (by simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf, hf7z])
    · exact hgoAr .slt 2#3 0#7 hf hf7z
        (by unfold decode32 decodeOpReg rvOpcode rvFunct3 rvFunct7; rw [hop, hf, hf7z]; rfl)
        (by simp [PicoAluRegFlags, picoDecodeDirect, decodeStage1_32, hop, hf, hf7z]; decide)
        (by simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf, hf7z])
    · exact hgoAr .sltu 3#3 0#7 hf hf7z
        (by unfold decode32 decodeOpReg rvOpcode rvFunct3 rvFunct7; rw [hop, hf, hf7z]; rfl)
        (by simp [PicoAluRegFlags, picoDecodeDirect, decodeStage1_32, hop, hf, hf7z]; decide)
        (by simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf, hf7z])
    · exact hgoAr .xor 4#3 0#7 hf hf7z
        (by unfold decode32 decodeOpReg rvOpcode rvFunct3 rvFunct7; rw [hop, hf, hf7z]; rfl)
        (by simp [PicoAluRegFlags, picoDecodeDirect, decodeStage1_32, hop, hf, hf7z]; decide)
        (by simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf, hf7z])
    · exact hgoAr .srl 5#3 0#7 hf hf7z
        (by unfold decode32 decodeOpReg rvOpcode rvFunct3 rvFunct7; rw [hop, hf, hf7z]; rfl)
        (by simp [PicoAluRegFlags, picoDecodeDirect, decodeStage1_32, hop, hf, hf7z]; decide)
        (by simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf, hf7z])
    · exact hgoAr .or 6#3 0#7 hf hf7z
        (by unfold decode32 decodeOpReg rvOpcode rvFunct3 rvFunct7; rw [hop, hf, hf7z]; rfl)
        (by simp [PicoAluRegFlags, picoDecodeDirect, decodeStage1_32, hop, hf, hf7z]; decide)
        (by simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf, hf7z])
    · exact hgoAr .and 7#3 0#7 hf hf7z
        (by unfold decode32 decodeOpReg rvOpcode rvFunct3 rvFunct7; rw [hop, hf, hf7z]; rfl)
        (by simp [PicoAluRegFlags, picoDecodeDirect, decodeStage1_32, hop, hf, hf7z]; decide)
        (by simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf, hf7z])
  · by_cases hf7s : m.extractLsb' 25 7 = 0x20#7
    · rcases QuartzSimp.bv3_cases (m.extractLsb' 12 3) with
        hf | hf | hf | hf | hf | hf | hf | hf
      · exact hgoAr .sub 0#3 0x20#7 hf hf7s
          (by unfold decode32 decodeOpReg rvOpcode rvFunct3 rvFunct7; rw [hop, hf, hf7s]; rfl)
          (by simp [PicoAluRegFlags, picoDecodeDirect, decodeStage1_32, hop, hf, hf7s]; decide)
          (by simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf, hf7s])
      · unfold PicoDecodeExact
        rw [bioDecode32_eq_none_of_none h32
            (by unfold decode32 decodeOpReg rvOpcode rvFunct3 rvFunct7; rw [hop, hf, hf7s]; rfl),
          picoDecodeAll_32 h32, picoExpandRvc_of_32 h32]
        simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf, hf7s, decodeMulKind,
          isPcpiMulOpcode]
      · unfold PicoDecodeExact
        rw [bioDecode32_eq_none_of_none h32
            (by unfold decode32 decodeOpReg rvOpcode rvFunct3 rvFunct7; rw [hop, hf, hf7s]; rfl),
          picoDecodeAll_32 h32, picoExpandRvc_of_32 h32]
        simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf, hf7s, decodeMulKind,
          isPcpiMulOpcode]
      · unfold PicoDecodeExact
        rw [bioDecode32_eq_none_of_none h32
            (by unfold decode32 decodeOpReg rvOpcode rvFunct3 rvFunct7; rw [hop, hf, hf7s]; rfl),
          picoDecodeAll_32 h32, picoExpandRvc_of_32 h32]
        simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf, hf7s, decodeMulKind,
          isPcpiMulOpcode]
      · unfold PicoDecodeExact
        rw [bioDecode32_eq_none_of_none h32
            (by unfold decode32 decodeOpReg rvOpcode rvFunct3 rvFunct7; rw [hop, hf, hf7s]; rfl),
          picoDecodeAll_32 h32, picoExpandRvc_of_32 h32]
        simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf, hf7s, decodeMulKind,
          isPcpiMulOpcode]
      · exact hgoAr .sra 5#3 0x20#7 hf hf7s
          (by unfold decode32 decodeOpReg rvOpcode rvFunct3 rvFunct7; rw [hop, hf, hf7s]; rfl)
          (by simp [PicoAluRegFlags, picoDecodeDirect, decodeStage1_32, hop, hf, hf7s]; decide)
          (by simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf, hf7s])
      · unfold PicoDecodeExact
        rw [bioDecode32_eq_none_of_none h32
            (by unfold decode32 decodeOpReg rvOpcode rvFunct3 rvFunct7; rw [hop, hf, hf7s]; rfl),
          picoDecodeAll_32 h32, picoExpandRvc_of_32 h32]
        simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf, hf7s, decodeMulKind,
          isPcpiMulOpcode]
      · unfold PicoDecodeExact
        rw [bioDecode32_eq_none_of_none h32
            (by unfold decode32 decodeOpReg rvOpcode rvFunct3 rvFunct7; rw [hop, hf, hf7s]; rfl),
          picoDecodeAll_32 h32, picoExpandRvc_of_32 h32]
        simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf, hf7s, decodeMulKind,
          isPcpiMulOpcode]
    · by_cases hf7m : m.extractLsb' 25 7 = 1#7
      · rcases QuartzSimp.bv3_cases (m.extractLsb' 12 3) with
          hf | hf | hf | hf | hf | hf | hf | hf
        · exact hgoMul .mul 0#3 hf hf7m
            (by unfold decode32 decodeOpReg rvOpcode rvFunct3 rvFunct7; rw [hop, hf, hf7m]; rfl)
            (by simp [decodeMulKind, isPcpiMulOpcode, hop, hf, hf7m])
        · exact hgoMul .mulh 1#3 hf hf7m
            (by unfold decode32 decodeOpReg rvOpcode rvFunct3 rvFunct7; rw [hop, hf, hf7m]; rfl)
            (by simp [decodeMulKind, isPcpiMulOpcode, hop, hf, hf7m])
        · exact hgoMul .mulhsu 2#3 hf hf7m
            (by unfold decode32 decodeOpReg rvOpcode rvFunct3 rvFunct7; rw [hop, hf, hf7m]; rfl)
            (by simp [decodeMulKind, isPcpiMulOpcode, hop, hf, hf7m])
        · exact hgoMul .mulhu 3#3 hf hf7m
            (by unfold decode32 decodeOpReg rvOpcode rvFunct3 rvFunct7; rw [hop, hf, hf7m]; rfl)
            (by simp [decodeMulKind, isPcpiMulOpcode, hop, hf, hf7m])
        all_goals
          unfold PicoDecodeExact
          rw [bioDecode32_eq_none_of_unsup h32
              (by unfold decode32 decodeOpReg rvOpcode rvFunct3 rvFunct7; rw [hop, hf,
                hf7m]; rfl) rfl,
            picoDecodeAll_32 h32, picoExpandRvc_of_32 h32]
          simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf, hf7m,
            decodeMulKind, isPcpiMulOpcode]
      · have hbf7z : (m.extractLsb' 25 7 == 0#7) = false := beq_false_of_ne hf7z
        have hbf7s : (m.extractLsb' 25 7 == 0x20#7) = false := beq_false_of_ne hf7s
        have hbf7m : (m.extractLsb' 25 7 == 1#7) = false := beq_false_of_ne hf7m
        unfold PicoDecodeExact
        rw [bioDecode32_eq_none_of_none h32
            (by unfold decode32 decodeOpReg rvOpcode rvFunct7; dsimp only; rw [hop, hbf7z, hbf7s,
              hbf7m]; rfl),
          picoDecodeAll_32 h32, picoExpandRvc_of_32 h32]
        simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hbf7z, hbf7s, hbf7m,
          decodeMulKind, isPcpiMulOpcode]

private theorem picoDecode32_miscMem {m : BitVec 32} (h32 : m.extractLsb' 0 2 = 3#2)
    (hop : m.extractLsb' 0 7 = 0x0f#7) : PicoDecodeExact m := by
  by_cases hf3 : m.extractLsb' 12 3 = 0#3
  · have hdec : decode32 .RV32 m =
        some ⟨.FENCE (m.extractLsb' 24 4) (m.extractLsb' 20 4)⟩ := by
      unfold decode32 decodeMiscMem rvOpcode rvFunct3; rw [hop, hf3]; rfl
    unfold PicoDecodeExact
    rw [bioDecode32_eq_some_rd false true h32 hdec rfl rfl rfl rfl, picoDecodeAll_32 h32,
      picoExpandRvc_of_32 h32]
    constructor
    · simp [PicoPortsMatch, picoDecodeDirect, decodeStage1_32, instrTrapEval, picoRen2,
        picoEffectiveRd, hop, hf3, rvRs1, rvRs2, rvRd, isMulOp, bv_ofBitVec5_eq_zero_iff]
    · refine PicoOpSpec.fence (m.extractLsb' 24 4) (m.extractLsb' 20 4) rfl
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hf3]
  · have hbf3 : (m.extractLsb' 12 3 == 0#3) = false := beq_false_of_ne hf3
    have hnone : bioDecode (m.extractLsb' 0 16) m = none := by
      by_cases hf1 : m.extractLsb' 12 3 = 1#3
      · exact bioDecode32_eq_none_of_unsup h32
          (by unfold decode32 decodeMiscMem rvOpcode rvFunct3; rw [hop, hf1]; rfl) rfl
      · by_cases hcf : m = 0x0000500f#32
        · exact bioDecode32_eq_none_of_unsup h32 (ins := ⟨.CFLUSH_D_L1⟩) (by subst hcf; decide) rfl
        · exact bioDecode32_eq_none_of_none h32
            (by unfold decode32 decodeMiscMem rvOpcode rvFunct3; dsimp only
                rw [hop, hbf3, beq_false_of_ne hf1, beq_false_of_ne hcf]; rfl)
    unfold PicoDecodeExact
    rw [hnone, picoDecodeAll_32 h32, picoExpandRvc_of_32 h32]
    simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hop, hbf3,
      decodeMulKind, isPcpiMulOpcode]

/-- Master 32-bit decode bridge theorem: exact agreement between `qPicoRv32`'s decoder +
`PicoFastMul.decodeMulKind` and `BioIsa.bioDecode` for every 32-bit word `m` (`m[1:0] = 3#2`). -/
theorem picoDecode32_exact (m : BitVec 32) (h32 : m.extractLsb' 0 2 = 3#2) :
    PicoDecodeExact m := by
  by_cases h1 : m.extractLsb' 0 7 = 0x37#7
  · exact picoDecode32_lui h32 h1
  by_cases h2 : m.extractLsb' 0 7 = 0x17#7
  · exact picoDecode32_auipc h32 h2
  by_cases h3 : m.extractLsb' 0 7 = 0x6f#7
  · exact picoDecode32_jal h32 h3
  by_cases h4 : m.extractLsb' 0 7 = 0x67#7
  · exact picoDecode32_jalr h32 h4
  by_cases h5 : m.extractLsb' 0 7 = 0x63#7
  · exact picoDecode32_branch h32 h5
  by_cases h6 : m.extractLsb' 0 7 = 0x03#7
  · exact picoDecode32_load h32 h6
  by_cases h7 : m.extractLsb' 0 7 = 0x23#7
  · exact picoDecode32_store h32 h7
  by_cases h8 : m.extractLsb' 0 7 = 0x13#7
  · exact picoDecode32_opImm h32 h8
  by_cases h9 : m.extractLsb' 0 7 = 0x33#7
  · exact picoDecode32_opReg h32 h9
  by_cases h10 : m.extractLsb' 0 7 = 0x0f#7
  · exact picoDecode32_miscMem h32 h10
  have hb1 : (m.extractLsb' 0 7 == 0x37#7) = false := beq_false_of_ne h1
  have hb2 : (m.extractLsb' 0 7 == 0x17#7) = false := beq_false_of_ne h2
  have hb3 : (m.extractLsb' 0 7 == 0x6f#7) = false := beq_false_of_ne h3
  have hb4 : (m.extractLsb' 0 7 == 0x67#7) = false := beq_false_of_ne h4
  have hb5 : (m.extractLsb' 0 7 == 0x63#7) = false := beq_false_of_ne h5
  have hb6 : (m.extractLsb' 0 7 == 0x03#7) = false := beq_false_of_ne h6
  have hb7 : (m.extractLsb' 0 7 == 0x23#7) = false := beq_false_of_ne h7
  have hb8 : (m.extractLsb' 0 7 == 0x13#7) = false := beq_false_of_ne h8
  have hb9 : (m.extractLsb' 0 7 == 0x33#7) = false := beq_false_of_ne h9
  have hb10 : (m.extractLsb' 0 7 == 0x0f#7) = false := beq_false_of_ne h10
  have hnone : bioDecode (m.extractLsb' 0 16) m = none := by
    by_cases ha : m.extractLsb' 0 7 = opAmo
    · cases hda : decodeAmo m with
      | none =>
        exact bioDecode32_eq_none_of_none h32
          (by unfold decode32 rvOpcode; rw [ha]; exact hda)
      | some ins =>
        exact bioDecode32_eq_none_of_unsup h32
          (by unfold decode32 rvOpcode; rw [ha]; exact hda)
          (isBioSupportedOp_decodeAmo_false m ins hda)
    · by_cases hs : m.extractLsb' 0 7 = opSystem
      · cases hds : decodeSystem m with
        | none =>
          exact bioDecode32_eq_none_of_none h32
            (by unfold decode32 rvOpcode; rw [hs]; exact hds)
        | some ins =>
          exact bioDecode32_eq_none_of_unsup h32
            (by unfold decode32 rvOpcode; rw [hs]; exact hds)
            (isBioSupportedOp_decodeSystem_false m ins hds)
      · exact bioDecode32_eq_none_of_none h32 (by
          unfold decode32 rvOpcode
          change (if (m.extractLsb' 0 7 == 0x37#7) = true then _
            else if (m.extractLsb' 0 7 == 0x17#7) = true then _
            else if (m.extractLsb' 0 7 == 0x6f#7) = true then _
            else if (m.extractLsb' 0 7 == 0x67#7) = true then _
            else if (m.extractLsb' 0 7 == 0x63#7) = true then _
            else if (m.extractLsb' 0 7 == 0x03#7) = true then _
            else if (m.extractLsb' 0 7 == 0x23#7) = true then _
            else if (m.extractLsb' 0 7 == 0x13#7) = true then _
            else if (m.extractLsb' 0 7 == opImm32) = true then decodeOpImm32 .RV32 m
            else if (m.extractLsb' 0 7 == 0x33#7) = true then _
            else if (m.extractLsb' 0 7 == opReg32) = true then decodeOpReg32 .RV32 m
            else if (m.extractLsb' 0 7 == 0x0f#7) = true then _
            else if (m.extractLsb' 0 7 == opAmo) = true then _
            else if (m.extractLsb' 0 7 == opSystem) = true then _
            else none) = none
          rw [hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10,
            beq_false_of_ne ha, beq_false_of_ne hs]
          simp [decodeOpImm32, decodeOpReg32])
  unfold PicoDecodeExact
  rw [hnone, picoDecodeAll_32 h32, picoExpandRvc_of_32 h32]
  simp [picoDecodeDirect, decodeStage1_32, instrTrapEval, hb1, hb2, hb3, hb4, hb5,
    hb6, hb7, hb8, hb9, hb10, decodeMulKind, isPcpiMulOpcode]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
