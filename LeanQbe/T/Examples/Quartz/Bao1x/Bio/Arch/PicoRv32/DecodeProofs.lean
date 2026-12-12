/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kraken.RISCV.Syntax
public import Kraken.RISCV.Decode
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoFastMul
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Types
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Decode
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp

/-!
# Baochip-1x BIO PicoRV32 Instruction Decoder Proofs & `Kraken.RISCV` Bridge
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.DecodeProofs`)

Zero-`sorry`, zero-`native_decide`, zero-`bv_decide` (`<= std3`) theorems directly over the live
Quartz decoder functions (`Decode.expandRvcMemFn`, `Decode.decodeStage1Fn`,
`Decode.decodeStage2Fn`, `Decode.instrTrapFn`, `Decode.stepDecodeFn`):

1. **Live 2-cycle & 3-cycle Decode Pipeline (`decodePipe2`, `decodePipe3`):**
   - `stepDecodeLive_eq`, `decodePipe2_eq`, and `decodePipe2_word32` give exact closed-form
     equations for all decoded registers, independent of prior decoder state.
2. **Complete Per-Form Decoded Control Signals (all 38 RV32I forms + 4 RV32M multiply forms):**
   `LUI`, `AUIPC`, `JAL`, `JALR`, `BEQ`/`BNE`/`BLT`/`BGE`/`BLTU`/`BGEU`,
   `LB`/`LH`/`LW`/`LBU`/`LHU`, `SB`/`SH`/`SW`,
   `ADDI`/`SLTI`/`SLTIU`/`XORI`/`ORI`/`ANDI`, `SLLI`/`SRLI`/`SRAI`,
   `ADD`/`SUB`/`SLL`/`SLT`/`SLTU`/`XOR`/`SRL`/`SRA`/`OR`/`AND`, `FENCE`,
   and RV32M `MUL`/`MULH`/`MULHSU`/`MULHU` (routed via PCPI to `PicoFastMul`).
3. **Trapping Encodings:**
   - `ECALL`, `EBREAK`, `C.EBREAK` (`instrTrap = 1`, `instr_ecall_ebreak = 1`).
   - RV32M `DIV`/`DIVU`/`REM`/`REMU` (`instrTrap = 1`, `instr_ecall_ebreak = 0`,
     `PicoFastMul.decodeMulKind = none` → PCPI timeout trap).
   - Unsupported major opcodes (`instrTrap = 1`, `PicoFastMul.decodeMulKind = none`).
4. **Bridge to `Kraken.RISCV.decode32 .RV32`:**
   - Exact immediate extraction agreement (`pico_imm_agrees_kraken`).
   - Every 32-bit word decoded by `Kraken.RISCV.decode32 .RV32` agrees with
     `classifyKrakenOp` (`kraken_decode32_agrees_pico`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.DecodeProofs

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoFastMul
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Decode

public section

/-! ## 1. Shared BitVec & 1-Bit Boolean Helpers -/

theorem bv_extract_extract {w s1 len1 s2 len2 : Nat} (x : BitVec w)
    (h : s2 + len2 ≤ len1) :
    (x.extractLsb' s1 len1).extractLsb' s2 len2 = x.extractLsb' (s1 + s2) len2 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 : s2 + i < len1 := by omega
  have h2 : s1 + (s2 + i) = s1 + s2 + i := by omega
  simp [hi, h1, h2]

theorem bv_extract_append_lo_le {n m start len : Nat} (hi : BitVec n) (lo : BitVec m)
    (h : start + len ≤ m) :
    (hi ++ lo).extractLsb' start len = lo.extractLsb' start len := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  have hm : start + i < m := by omega
  simp [BitVec.getLsbD_append, hi', hm]

theorem bv_extract_append_lo {n m len : Nat} (hi : BitVec n) (lo : BitVec m)
    (h : len ≤ m) :
    (hi ++ lo).extractLsb' 0 len = lo.extractLsb' 0 len :=
  bv_extract_append_lo_le hi lo (by omega)

theorem bv_extract_append_hi {n m start len : Nat} (hi : BitVec n) (lo : BitVec m)
    (h : m ≤ start) :
    (hi ++ lo).extractLsb' start len = hi.extractLsb' (start - m) len := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  have hge : ¬ (start + i < m) := by omega
  have hsub : start + i - m = start - m + i := by omega
  simp [BitVec.getLsbD_append, hi', hge, hsub]

theorem bv_extract_self {n : Nat} (x : BitVec n) : x.extractLsb' 0 n = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

theorem bv_sext_64_setWidth_32 {w : Nat} (x : BitVec w) :
    (x.signExtend 64).setWidth 32 = x.signExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and,
    show i < 64 by omega]

theorem bv_sext_31_append_zero (x : BitVec 20) :
    (x.signExtend 31 ++ 0#1 : BitVec 32) = (x ++ 0#1 : BitVec 21).signExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases i with
  | zero =>
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_signExtend]
    rfl
  | succ k =>
    have hk : k < 31 := by omega
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_signExtend, hi, hk, decide_true,
      Bool.true_and, show ¬(k + 1 < 1) by omega, ↓reduceIte, Nat.add_sub_cancel]
    by_cases h20 : k < 20
    · have h21 : k + 1 < 21 := by omega
      simp [h20, h21]
    · have h21 : ¬ (k + 1 < 21) := by omega
      simp only [h20, h21, ↓reduceIte, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_append]
      rfl

theorem bv1_ofBool_and (a b : Bool) :
    (BitVec.ofBool a &&& BitVec.ofBool b) = BitVec.ofBool (a && b) := by
  cases a <;> cases b <;> rfl

theorem bv1_ofBool_or (a b : Bool) :
    (BitVec.ofBool a ||| BitVec.ofBool b) = BitVec.ofBool (a || b) := by
  cases a <;> cases b <;> rfl

theorem bv1_ofBool_not (a : Bool) :
    (BitVec.ofBool (BitVec.ofBool a == 0#1)) = BitVec.ofBool (!a) := by
  cases a <;> rfl

theorem bv1_ofBool_bne_zero (a : Bool) :
    ((BitVec.ofBool a != 0#1) : Bool) = a := by
  cases a <;> rfl

theorem bv1_ofBool_ite {α : Type} (c : Bool) (a b : α) :
    (if (BitVec.ofBool c != 0#1) = true then a else b) = (if c = true then a else b) := by
  cases c <;> rfl

theorem bv1_eq_ofBool (x : BitVec 1) : x = BitVec.ofBool (x != 0#1) := by
  rcases bv1_cases x with rfl | rfl <;> rfl

theorem bv2_cases (b : BitVec 2) : b = 0#2 ∨ b = 1#2 ∨ b = 2#2 ∨ b = 3#2 := by
  have hlt := b.isLt
  match h : b.toNat with
  | 0 => exact Or.inl (BitVec.eq_of_toNat_eq h)
  | 1 => exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
  | 2 => exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))
  | 3 => exact Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq h)))
  | n + 4 => omega

theorem bv3_cases (b : BitVec 3) :
    b = 0#3 ∨ b = 1#3 ∨ b = 2#3 ∨ b = 3#3 ∨ b = 4#3 ∨ b = 5#3 ∨ b = 6#3 ∨ b = 7#3 := by
  have hlt := b.isLt
  match h : b.toNat with
  | 0 => exact Or.inl (BitVec.eq_of_toNat_eq h)
  | 1 => exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
  | 2 => exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))
  | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))
  | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))
  | 5 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))))
  | 6 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
           (Or.inl (BitVec.eq_of_toNat_eq h)))))))
  | 7 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
           (Or.inr (BitVec.eq_of_toNat_eq h)))))))
  | n + 8 => omega

/-! ## 2. Live Quartz Evaluation Wrappers (`decodePipe2`, `decodePipe3`) -/

/-- Live evaluation of `Decode.expandRvcMemFn`. -/
@[expose] def expandRvcMemLive (cur m : BitVec 32) (xfer done doInst : BitVec 1) : BitVec 32 :=
  evalQFns Decode.expandRvcMemFn
    (ExpandRvcMemIn.toQ { cur_rdata_q := cur, mem_rdata_latched := m,
                          mem_xfer := xfer, mem_done := done, mem_do_inst := doInst })

/-- Live evaluation of `Decode.decodeStage1Fn`. -/
@[expose] def decodeStage1Live (m : BitVec 32) : DecodeStage1Out :=
  DecodeStage1Out.ofQ (evalQFns Decode.decodeStage1Fn m)

/-- Live evaluation of `Decode.decodeStage2Fn`. -/
@[expose] def decodeStage2Live (d : PicoDecState) (mq : BitVec 32) : DecodeStage2Out :=
  DecodeStage2Out.ofQ
    (evalQFns Decode.decodeStage2Fn (DecodeStage2In.toQ { dec := d, mem_rdata_q := mq }))

/-- Live evaluation of `Decode.instrTrapFn`. -/
@[expose] def instrTrapLive (d : PicoDecState) : BitVec 1 :=
  evalQFns Decode.instrTrapFn (PicoDecState.toQ d)

/-- Live evaluation of `Decode.stepDecodeFn`. -/
@[expose] def stepDecodeLive (inp : StepDecodeIn) : StepDecodeOut :=
  StepDecodeOut.ofQ (evalQFns Decode.stepDecodeFn (StepDecodeIn.toQ inp))

/-- Two-cycle live decode pipeline matching PicoRV32 instruction fetch + stage-2 decode. -/
@[expose] def decodePipe2 (dec0 : PicoDecState) (pcpi0 curMq word : BitVec 32) :
    StepDecodeOut :=
  let mq1 := expandRvcMemLive curMq word 1#1 1#1 1#1
  let s1 := stepDecodeLive {
    resetn := 1#1, dec := dec0, pcpi_insn := pcpi0,
    mem_rdata_q := curMq, mem_rdata_latched := word,
    mem_do_rinst_done := 1#1, next_decoder_trigger := 1#1, next_decoder_pseudo := 0#1 }
  stepDecodeLive {
    resetn := 1#1, dec := s1.dec, pcpi_insn := s1.pcpi_insn,
    mem_rdata_q := mq1, mem_rdata_latched := word,
    mem_do_rinst_done := 0#1, next_decoder_trigger := 0#1, next_decoder_pseudo := 0#1 }

/-- Three-cycle live decode pipeline: `decodePipe2` followed by the `cpu_state_ld_rs1` tick
that populates derived class flags ready for `cpu_state_exec` / `ldmem`. -/
@[expose] def decodePipe3 (dec0 : PicoDecState) (pcpi0 curMq word : BitVec 32) :
    StepDecodeOut :=
  let s2 := decodePipe2 dec0 pcpi0 curMq word
  stepDecodeLive {
    resetn := 1#1, dec := s2.dec, pcpi_insn := s2.pcpi_insn,
    mem_rdata_q := s2.pcpi_insn, mem_rdata_latched := word,
    mem_do_rinst_done := 0#1, next_decoder_trigger := 0#1, next_decoder_pseudo := 0#1 }

/-! ## 3. Exact Symbolic Reduction Lemmas for Live Decoder Functions -/

/-- Any 32-bit word (`word[1:0] == 3#2`) passes through `expandRvcMemLive` unchanged on xfer. -/
theorem expandRvcMemLive_word32 (cur w : BitVec 32) (done doInst : BitVec 1)
    (h32 : w.extractLsb' 0 2 = 3#2) :
    expandRvcMemLive cur w 1#1 done doInst = w := by
  unfold expandRvcMemLive evalQFns Decode.expandRvcMemFn Decode.expandRvcMem
  dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QType.structGetAt, ExpandRvcMemIn.toQ]
  simp only [h32, show (3#2 == 0#2) = false by rfl, show (3#2 == 1#2) = false by rfl,
    show (3#2 == 2#2) = false by rfl, bv1_ofBool_ite, Bool.false_eq_true, ↓reduceIte, ite_self]
  rfl

/-- Exact symbolic stage-1 decode of any 32-bit word (`w[1:0] = 3#2`). -/
theorem decodeStage1Live_word32 (w : BitVec 32) (h32 : w.extractLsb' 0 2 = 3#2) :
    decodeStage1Live w =
      let op := w.extractLsb' 0 7
      let f3 := w.extractLsb' 12 3
      { instr_lui := BitVec.ofBool (op == 0x37#7)
        instr_auipc := BitVec.ofBool (op == 0x17#7)
        instr_jal := BitVec.ofBool (op == 0x6f#7)
        instr_jalr := BitVec.ofBool ((op == 0x67#7) && (f3 == 0#3))
        is_beq_bne_blt_bge_bltu_bgeu := BitVec.ofBool (op == 0x63#7)
        is_lb_lh_lw_lbu_lhu := BitVec.ofBool (op == 0x03#7)
        is_sb_sh_sw := BitVec.ofBool (op == 0x23#7)
        is_alu_reg_imm := BitVec.ofBool (op == 0x13#7)
        is_alu_reg_reg := BitVec.ofBool (op == 0x33#7)
        decoded_imm_j_hi :=
          (w.extractLsb' 31 1 ++ (w.extractLsb' 12 8 ++
            (w.extractLsb' 20 1 ++ w.extractLsb' 21 10))).signExtend 31
        decoded_rd := w.extractLsb' 7 5
        decoded_rs1 := w.extractLsb' 15 5
        decoded_rs2 := w.extractLsb' 20 5
        compressed_instr := 0#1 } := by
  unfold decodeStage1Live evalQFns Decode.decodeStage1Fn Decode.decodeStage1
  dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QType.structGetAt, QPath.upd, QType.structUpdAt, DecodeStage1Out.ofQ]
  simp only [h32, beq_self_eq_true, bv1_ofBool_not, bv1_ofBool_and, bv1_ofBool_ite,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- Exact symbolic stage-2 decode formula for any `(d, mq)`. -/
theorem decodeStage2Live_eq (d : PicoDecState) (mq : BitVec 32) :
    decodeStage2Live d mq =
      let op := mq.extractLsb' 0 7
      let f3 := mq.extractLsb' 12 3
      let f7 := mq.extractLsb' 25 7
      let f7z := f7 == 0#7
      let f7s := f7 == 0x20#7
      let isBr := d.cls.is_beq_bne_blt_bge_bltu_bgeu != 0#1
      let isLd := d.cls.is_lb_lh_lw_lbu_lhu != 0#1
      let isSt := d.cls.is_sb_sh_sw != 0#1
      let isAi := d.cls.is_alu_reg_imm != 0#1
      let isAr := d.cls.is_alu_reg_reg != 0#1
      let iSlli := isAi && (f3 == 1#3) && f7z
      let iSrli := isAi && (f3 == 5#3) && f7z
      let iSrai := isAi && (f3 == 5#3) && f7s
      let iEcall :=
        ((op == 0x73#7) && (mq.extractLsb' 21 11 == 0#11) && (mq.extractLsb' 7 13 == 0#13)) ||
        (mq.extractLsb' 0 16 == 0x9002#16)
      let iFence := (op == 0x0f#7) && (f3 == 0#3)
      let isJalrAluImm :=
        (d.flow.instr_jalr != 0#1) ||
        (isAi && ((f3 == 0#3) || (f3 == 2#3) || (f3 == 3#3) ||
                  (f3 == 4#3) || (f3 == 6#3) || (f3 == 7#3)))
      let decImm :=
        if d.flow.instr_jal != 0#1 then d.decoded_imm_j_hi ++ 0#1
        else if (d.flow.instr_lui != 0#1) || (d.flow.instr_auipc != 0#1) then
          mq.extractLsb' 12 20 ++ 0#12
        else if (d.flow.instr_jalr != 0#1) || isLd || isAi then
          (mq.extractLsb' 20 12).signExtend 32
        else if isBr then
          (mq.extractLsb' 31 1 ++ (mq.extractLsb' 7 1 ++ (mq.extractLsb' 25 6 ++
            (mq.extractLsb' 8 4 ++ 0#1)))).signExtend 32
        else if isSt then
          (mq.extractLsb' 25 7 ++ mq.extractLsb' 7 5).signExtend 32
        else 0#32
      { instr_beq  := BitVec.ofBool (isBr && (f3 == 0#3))
        instr_bne  := BitVec.ofBool (isBr && (f3 == 1#3))
        instr_blt  := BitVec.ofBool (isBr && (f3 == 4#3))
        instr_bge  := BitVec.ofBool (isBr && (f3 == 5#3))
        instr_bltu := BitVec.ofBool (isBr && (f3 == 6#3))
        instr_bgeu := BitVec.ofBool (isBr && (f3 == 7#3))
        instr_ecall_ebreak := BitVec.ofBool iEcall
        instr_fence := BitVec.ofBool iFence
        mem :=
          { instr_lb  := BitVec.ofBool (isLd && (f3 == 0#3))
            instr_lh  := BitVec.ofBool (isLd && (f3 == 1#3))
            instr_lw  := BitVec.ofBool (isLd && (f3 == 2#3))
            instr_lbu := BitVec.ofBool (isLd && (f3 == 4#3))
            instr_lhu := BitVec.ofBool (isLd && (f3 == 5#3))
            instr_sb  := BitVec.ofBool (isSt && (f3 == 0#3))
            instr_sh  := BitVec.ofBool (isSt && (f3 == 1#3))
            instr_sw  := BitVec.ofBool (isSt && (f3 == 2#3)) }
        aluImm :=
          { instr_addi  := BitVec.ofBool (isAi && (f3 == 0#3))
            instr_slti  := BitVec.ofBool (isAi && (f3 == 2#3))
            instr_sltiu := BitVec.ofBool (isAi && (f3 == 3#3))
            instr_xori  := BitVec.ofBool (isAi && (f3 == 4#3))
            instr_ori   := BitVec.ofBool (isAi && (f3 == 6#3))
            instr_andi  := BitVec.ofBool (isAi && (f3 == 7#3))
            instr_slli  := BitVec.ofBool iSlli
            instr_srli  := BitVec.ofBool iSrli
            instr_srai  := BitVec.ofBool iSrai }
        aluReg :=
          { instr_add  := BitVec.ofBool (isAr && (f3 == 0#3) && f7z)
            instr_sub  := BitVec.ofBool (isAr && (f3 == 0#3) && f7s)
            instr_sll  := BitVec.ofBool (isAr && (f3 == 1#3) && f7z)
            instr_slt  := BitVec.ofBool (isAr && (f3 == 2#3) && f7z)
            instr_sltu := BitVec.ofBool (isAr && (f3 == 3#3) && f7z)
            instr_xor  := BitVec.ofBool (isAr && (f3 == 4#3) && f7z)
            instr_srl  := BitVec.ofBool (isAr && (f3 == 5#3) && f7z)
            instr_sra  := BitVec.ofBool (isAr && (f3 == 5#3) && f7s)
            instr_or   := BitVec.ofBool (isAr && (f3 == 6#3) && f7z)
            instr_and  := BitVec.ofBool (isAr && (f3 == 7#3) && f7z) }
        is_slli_srli_srai := BitVec.ofBool (iSlli || iSrli || iSrai)
        is_jalr_addi_slti_sltiu_xori_ori_andi := BitVec.ofBool isJalrAluImm
        decoded_imm := decImm } := by
  unfold decodeStage2Live evalQFns Decode.decodeStage2Fn Decode.decodeStage2
  dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QType.structGetAt, QPath.upd, QType.structUpdAt, DecodeStage2In.toQ,
    DecodeStage2Out.ofQ, PicoDecState.toQ, PicoInstrFlow.toQ, PicoClassFlags.toQ,
    PicoInstrMem.ofQ, PicoInstrAluImm.ofQ, PicoInstrAluReg.ofQ]
  rcases d with ⟨rd, rs1, rs2, imm, immJ, trig, ptrig, compr,
    ⟨fLui, fAui, fJal, fJalr, fBeq, fBne, fBlt, fBge, fBltu, fBgeu, fEc, fFn⟩,
    m, ai, ar,
    ⟨cLaj, cLd, cSh, cJai, cSt, cAdd, cSlt, cSltu, cBr, cLu, cAi, cAr, cCmp⟩⟩
  dsimp only
  rw [bv1_eq_ofBool fLui, bv1_eq_ofBool fAui, bv1_eq_ofBool fJal, bv1_eq_ofBool fJalr,
      bv1_eq_ofBool cBr, bv1_eq_ofBool cLd, bv1_eq_ofBool cSt, bv1_eq_ofBool cAi,
      bv1_eq_ofBool cAr]
  simp only [bv1_ofBool_and, bv1_ofBool_or, bv1_ofBool_bne_zero, Bool.and_assoc, Bool.or_assoc]
  rfl

/-- Exact symbolic formula for `instrTrapLive`. -/
theorem instrTrapLive_eq (d : PicoDecState) :
    instrTrapLive d =
      let fl := d.flow; let m := d.mem; let ai := d.aluImm; let ar := d.aluReg
      let anyFlow :=
        (fl.instr_lui != 0#1) || (fl.instr_auipc != 0#1) || (fl.instr_jal != 0#1) ||
        (fl.instr_jalr != 0#1) || (fl.instr_beq != 0#1) || (fl.instr_bne != 0#1) ||
        (fl.instr_blt != 0#1) || (fl.instr_bge != 0#1) || (fl.instr_bltu != 0#1) ||
        (fl.instr_bgeu != 0#1) || (fl.instr_fence != 0#1)
      let anyMem :=
        (m.instr_lb != 0#1) || (m.instr_lh != 0#1) || (m.instr_lw != 0#1) ||
        (m.instr_lbu != 0#1) || (m.instr_lhu != 0#1) ||
        (m.instr_sb != 0#1) || (m.instr_sh != 0#1) || (m.instr_sw != 0#1)
      let anyAi :=
        (ai.instr_addi != 0#1) || (ai.instr_slti != 0#1) || (ai.instr_sltiu != 0#1) ||
        (ai.instr_xori != 0#1) || (ai.instr_ori != 0#1) || (ai.instr_andi != 0#1) ||
        (ai.instr_slli != 0#1) || (ai.instr_srli != 0#1) || (ai.instr_srai != 0#1)
      let anyAr :=
        (ar.instr_add != 0#1) || (ar.instr_sub != 0#1) || (ar.instr_sll != 0#1) ||
        (ar.instr_slt != 0#1) || (ar.instr_sltu != 0#1) || (ar.instr_xor != 0#1) ||
        (ar.instr_srl != 0#1) || (ar.instr_sra != 0#1) || (ar.instr_or != 0#1) ||
        (ar.instr_and != 0#1)
      BitVec.ofBool (!(anyFlow || anyMem || anyAi || anyAr)) := by
  unfold instrTrapLive evalQFns Decode.instrTrapFn Decode.instrTrap
  dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QType.structGetAt, PicoDecState.toQ, PicoInstrFlow.toQ, PicoInstrMem.toQ,
    PicoInstrAluImm.toQ, PicoInstrAluReg.toQ]
  rcases d with ⟨_, _, _, _, _, _, _, _,
    ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, _, f12⟩,
    ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩,
    ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9⟩,
    ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩, _⟩
  dsimp only
  rw [bv1_eq_ofBool f1, bv1_eq_ofBool f2, bv1_eq_ofBool f3, bv1_eq_ofBool f4,
      bv1_eq_ofBool f5, bv1_eq_ofBool f6, bv1_eq_ofBool f7, bv1_eq_ofBool f8,
      bv1_eq_ofBool f9, bv1_eq_ofBool f10, bv1_eq_ofBool f12,
      bv1_eq_ofBool m1, bv1_eq_ofBool m2, bv1_eq_ofBool m3, bv1_eq_ofBool m4,
      bv1_eq_ofBool m5, bv1_eq_ofBool m6, bv1_eq_ofBool m7, bv1_eq_ofBool m8,
      bv1_eq_ofBool i1, bv1_eq_ofBool i2, bv1_eq_ofBool i3, bv1_eq_ofBool i4,
      bv1_eq_ofBool i5, bv1_eq_ofBool i6, bv1_eq_ofBool i7, bv1_eq_ofBool i8,
      bv1_eq_ofBool i9,
      bv1_eq_ofBool r1, bv1_eq_ofBool r2, bv1_eq_ofBool r3, bv1_eq_ofBool r4,
      bv1_eq_ofBool r5, bv1_eq_ofBool r6, bv1_eq_ofBool r7, bv1_eq_ofBool r8,
      bv1_eq_ofBool r9, bv1_eq_ofBool r10]
  simp only [bv1_ofBool_or, bv1_ofBool_not, bv1_ofBool_bne_zero, Bool.or_assoc]

/-- Exact symbolic step equation for `stepDecodeLive`. -/
theorem stepDecodeLive_eq (inp : StepDecodeIn) :
    stepDecodeLive inp =
      let d := inp.dec
      let rstn := inp.resetn != 0#1
      let trig1 := inp.mem_do_rinst_done != 0#1
      let trig2 := (d.decoder_trigger != 0#1) && !(d.decoder_pseudo_trigger != 0#1)
      let st1 := decodeStage1Live inp.mem_rdata_latched
      let st2 := decodeStage2Live d inp.mem_rdata_q
      let fl := d.flow; let m := d.mem; let ai := d.aluImm; let ar := d.aluReg; let cl := d.cls
      let drvLaj := fl.instr_lui ||| (fl.instr_auipc ||| fl.instr_jal)
      let drvAdd :=
        fl.instr_lui ||| (fl.instr_auipc ||| (fl.instr_jal |||
        (fl.instr_jalr ||| (ai.instr_addi ||| (ar.instr_add ||| ar.instr_sub)))))
      let drvSlt := ai.instr_slti ||| (fl.instr_blt ||| ar.instr_slt)
      let drvSltu := ai.instr_sltiu ||| (fl.instr_bltu ||| ar.instr_sltu)
      let drvLu := m.instr_lbu ||| (m.instr_lhu ||| m.instr_lw)
      let drvCmp :=
        cl.is_beq_bne_blt_bge_bltu_bgeu |||
        (ai.instr_slti ||| (ar.instr_slt ||| (ai.instr_sltiu ||| ar.instr_sltu)))
      { dec :=
          { decoded_rd := if trig1 then st1.decoded_rd else d.decoded_rd
            decoded_rs1 := if trig1 then st1.decoded_rs1 else d.decoded_rs1
            decoded_rs2 := if trig1 then st1.decoded_rs2 else d.decoded_rs2
            decoded_imm := if trig2 then st2.decoded_imm else d.decoded_imm
            decoded_imm_j_hi := if trig1 then st1.decoded_imm_j_hi else d.decoded_imm_j_hi
            decoder_trigger := inp.next_decoder_trigger
            decoder_pseudo_trigger := inp.next_decoder_pseudo
            compressed_instr := if trig1 then st1.compressed_instr else d.compressed_instr
            flow :=
              { instr_lui := if trig1 then st1.instr_lui else fl.instr_lui
                instr_auipc := if trig1 then st1.instr_auipc else fl.instr_auipc
                instr_jal := if trig1 then st1.instr_jal else fl.instr_jal
                instr_jalr := if trig1 then st1.instr_jalr else fl.instr_jalr
                instr_beq :=
                  if !rstn then 0#1 else if trig2 then st2.instr_beq else fl.instr_beq
                instr_bne :=
                  if !rstn then 0#1 else if trig2 then st2.instr_bne else fl.instr_bne
                instr_blt :=
                  if !rstn then 0#1 else if trig2 then st2.instr_blt else fl.instr_blt
                instr_bge :=
                  if !rstn then 0#1 else if trig2 then st2.instr_bge else fl.instr_bge
                instr_bltu :=
                  if !rstn then 0#1 else if trig2 then st2.instr_bltu else fl.instr_bltu
                instr_bgeu :=
                  if !rstn then 0#1 else if trig2 then st2.instr_bgeu else fl.instr_bgeu
                instr_ecall_ebreak :=
                  if trig2 then st2.instr_ecall_ebreak else fl.instr_ecall_ebreak
                instr_fence :=
                  if !rstn then 0#1 else if trig2 then st2.instr_fence else fl.instr_fence }
            mem := if trig2 then st2.mem else m
            aluImm :=
              { instr_addi :=
                  if !rstn then 0#1 else if trig2 then st2.aluImm.instr_addi else ai.instr_addi
                instr_slti :=
                  if !rstn then 0#1 else if trig2 then st2.aluImm.instr_slti else ai.instr_slti
                instr_sltiu :=
                  if !rstn then 0#1 else if trig2 then st2.aluImm.instr_sltiu else ai.instr_sltiu
                instr_xori :=
                  if !rstn then 0#1 else if trig2 then st2.aluImm.instr_xori else ai.instr_xori
                instr_ori :=
                  if !rstn then 0#1 else if trig2 then st2.aluImm.instr_ori else ai.instr_ori
                instr_andi :=
                  if !rstn then 0#1 else if trig2 then st2.aluImm.instr_andi else ai.instr_andi
                instr_slli := if trig2 then st2.aluImm.instr_slli else ai.instr_slli
                instr_srli := if trig2 then st2.aluImm.instr_srli else ai.instr_srli
                instr_srai := if trig2 then st2.aluImm.instr_srai else ai.instr_srai }
            aluReg :=
              if !rstn then
                { instr_add := 0#1, instr_sub := 0#1, instr_sll := 0#1, instr_slt := 0#1
                  instr_sltu := 0#1, instr_xor := 0#1, instr_srl := 0#1, instr_sra := 0#1
                  instr_or := 0#1, instr_and := 0#1 }
              else if trig2 then st2.aluReg else ar
            cls :=
              { is_lui_auipc_jal := drvLaj
                is_lb_lh_lw_lbu_lhu :=
                  if trig1 then st1.is_lb_lh_lw_lbu_lhu else cl.is_lb_lh_lw_lbu_lhu
                is_slli_srli_srai :=
                  if trig2 then st2.is_slli_srli_srai else cl.is_slli_srli_srai
                is_jalr_addi_slti_sltiu_xori_ori_andi :=
                  if trig2 then st2.is_jalr_addi_slti_sltiu_xori_ori_andi
                  else cl.is_jalr_addi_slti_sltiu_xori_ori_andi
                is_sb_sh_sw := if trig1 then st1.is_sb_sh_sw else cl.is_sb_sh_sw
                is_lui_auipc_jal_jalr_addi_add_sub := if trig2 then 0#1 else drvAdd
                is_slti_blt_slt := drvSlt
                is_sltiu_bltu_sltu := drvSltu
                is_beq_bne_blt_bge_bltu_bgeu :=
                  if !rstn then 0#1
                  else if trig1 then st1.is_beq_bne_blt_bge_bltu_bgeu
                  else cl.is_beq_bne_blt_bge_bltu_bgeu
                is_lbu_lhu_lw := drvLu
                is_alu_reg_imm := if trig1 then st1.is_alu_reg_imm else cl.is_alu_reg_imm
                is_alu_reg_reg := if trig1 then st1.is_alu_reg_reg else cl.is_alu_reg_reg
                is_compare := if !rstn then 0#1 else if trig2 then 0#1 else drvCmp } }
        pcpi_insn := if trig2 then inp.mem_rdata_q else inp.pcpi_insn } := by
  have hs1 : ∀ x : BitVec 32,
      (Decode.decodeStage1Fn QType.interp QType.interpFn).interp x =
      DecodeStage1Out.toQ (decodeStage1Live x) := fun x => by
    unfold decodeStage1Live evalQFns; rw [DecodeStage1Out.toQ_ofQ]
  have hs2 : ∀ x : DecodeStage2In.qtype.interp,
      (Decode.decodeStage2Fn QType.interp QType.interpFn).interp x =
      DecodeStage2Out.toQ
        (decodeStage2Live (DecodeStage2In.ofQ x).dec (DecodeStage2In.ofQ x).mem_rdata_q) := by
    intro x; unfold decodeStage2Live evalQFns; rw [DecodeStage2Out.toQ_ofQ]
    have hx : DecodeStage2In.toQ (DecodeStage2In.ofQ x) = x := DecodeStage2In.toQ_ofQ x
    rw [← hx]; rfl
  unfold stepDecodeLive evalQFns Decode.stepDecodeFn
  rw [bindQFns_interp, bindQFns_interp]
  rw [show (Decode.decodeStage1Fn QType.interp QType.interpFn).interp =
        fun x => DecodeStage1Out.toQ (decodeStage1Live x) from funext hs1]
  rw [show (Decode.decodeStage2Fn QType.interp QType.interpFn).interp =
        fun x => DecodeStage2Out.toQ
          (decodeStage2Live (DecodeStage2In.ofQ x).dec (DecodeStage2In.ofQ x).mem_rdata_q)
      from funext hs2]
  dsimp only [QFns.interp]
  refine qLet (P := fun res => StepDecodeOut.ofQ res = _) fun rstnV hrstnV =>
    qLet (P := fun res => StepDecodeOut.ofQ res = _) fun dV hdV =>
    qLet (P := fun res => StepDecodeOut.ofQ res = _) fun flV hflV =>
    qLet (P := fun res => StepDecodeOut.ofQ res = _) fun mV hmV =>
    qLet (P := fun res => StepDecodeOut.ofQ res = _) fun aiV haiV =>
    qLet (P := fun res => StepDecodeOut.ofQ res = _) fun arV harV =>
    qLet (P := fun res => StepDecodeOut.ofQ res = _) fun clV hclV =>
    qLet (P := fun res => StepDecodeOut.ofQ res = _) fun t1V ht1V =>
    qLet (P := fun res => StepDecodeOut.ofQ res = _) fun t2V ht2V =>
    qLet (P := fun res => StepDecodeOut.ofQ res = _) fun s1V hs1V =>
    qBind (P := fun res => StepDecodeOut.ofQ res = _) fun s2V hs2V =>
    qLet (P := fun res => StepDecodeOut.ofQ res = _) fun drvLaj hdrvLaj =>
    qLet (P := fun res => StepDecodeOut.ofQ res = _) fun drvAdd hdrvAdd =>
    qLet (P := fun res => StepDecodeOut.ofQ res = _) fun drvSlt hdrvSlt =>
    qLet (P := fun res => StepDecodeOut.ofQ res = _) fun drvSltu hdrvSltu =>
    qLet (P := fun res => StepDecodeOut.ofQ res = _) fun drvLu hdrvLu =>
    qLet (P := fun res => StepDecodeOut.ofQ res = _) fun drvCmp hdrvCmp =>
    qBind (P := fun res => StepDecodeOut.ofQ res = _) fun flNext hflNext =>
    qLet (P := fun res => StepDecodeOut.ofQ res = _) fun memNext hmemNext =>
    qLet (P := fun res => StepDecodeOut.ofQ res = _) fun s2Ai hs2Ai =>
    qBind (P := fun res => StepDecodeOut.ofQ res = _) fun aiNext haiNext =>
    qBind (P := fun res => StepDecodeOut.ofQ res = _) fun zeroAr hzeroAr =>
    qLet (P := fun res => StepDecodeOut.ofQ res = _) fun arNext harNext =>
    qBind (P := fun res => StepDecodeOut.ofQ res = _) fun clsNext hclsNext =>
    qBind (P := fun res => StepDecodeOut.ofQ res = _) fun decNext hdecNext =>
    qLet (P := fun res => StepDecodeOut.ofQ res = _) fun pcpiNext hpcpiNext => ?_
  have hrstnEq : rstnV = inp.resetn := hrstnV
  have hdEq : dV = PicoDecState.toQ inp.dec := hdV
  have hflEq : flV = PicoInstrFlow.toQ inp.dec.flow := by rw [hflV, hdEq]; rfl
  have hmEq : mV = PicoInstrMem.toQ inp.dec.mem := by rw [hmV, hdEq]; rfl
  have haiEq : aiV = PicoInstrAluImm.toQ inp.dec.aluImm := by rw [haiV, hdEq]; rfl
  have harEq : arV = PicoInstrAluReg.toQ inp.dec.aluReg := by rw [harV, hdEq]; rfl
  have hclEq : clV = PicoClassFlags.toQ inp.dec.cls := by rw [hclV, hdEq]; rfl
  have ht1Eq : t1V = inp.mem_do_rinst_done := ht1V
  have ht2Eq : t2V = BitVec.ofBool
      ((inp.dec.decoder_trigger != 0#1) && !(inp.dec.decoder_pseudo_trigger != 0#1)) := by
    rw [ht2V, hdEq]
    change (inp.dec.decoder_trigger &&& BitVec.ofBool (inp.dec.decoder_pseudo_trigger == 0#1)) = _
    rcases bv1_cases inp.dec.decoder_trigger with h1 | h1 <;>
      rcases bv1_cases inp.dec.decoder_pseudo_trigger with h2 | h2 <;>
      simp [h1, h2]
  have hs1Eq : s1V = DecodeStage1Out.toQ (decodeStage1Live inp.mem_rdata_latched) := hs1V
  have hs2Eq : s2V = DecodeStage2Out.toQ (decodeStage2Live inp.dec inp.mem_rdata_q) := by
    rw [hs2V]; change _ = DecodeStage2Out.toQ (decodeStage2Live inp.dec inp.mem_rdata_q)
    rw [hdEq]; rfl
  subst hrstnEq hdEq hflEq hmEq haiEq harEq hclEq ht1Eq ht2Eq hs1Eq hs2Eq
  generalize decodeStage1Live inp.mem_rdata_latched = v1 at *
  generalize decodeStage2Live inp.dec inp.mem_rdata_q = v2 at *
  have h1 : drvLaj =
      inp.dec.flow.instr_lui ||| (inp.dec.flow.instr_auipc ||| inp.dec.flow.instr_jal) := hdrvLaj
  have h2 : drvAdd =
      inp.dec.flow.instr_lui ||| (inp.dec.flow.instr_auipc ||| (inp.dec.flow.instr_jal |||
      (inp.dec.flow.instr_jalr ||| (inp.dec.aluImm.instr_addi |||
        (inp.dec.aluReg.instr_add ||| inp.dec.aluReg.instr_sub))))) := hdrvAdd
  have h3 : drvSlt =
      inp.dec.aluImm.instr_slti ||| (inp.dec.flow.instr_blt ||| inp.dec.aluReg.instr_slt) := hdrvSlt
  have h4 : drvSltu =
      inp.dec.aluImm.instr_sltiu ||| (inp.dec.flow.instr_bltu ||| inp.dec.aluReg.instr_sltu) :=
    hdrvSltu
  have h5 : drvLu =
      inp.dec.mem.instr_lbu ||| (inp.dec.mem.instr_lhu ||| inp.dec.mem.instr_lw) := hdrvLu
  have h6 : drvCmp =
      inp.dec.cls.is_beq_bne_blt_bge_bltu_bgeu |||
      (inp.dec.aluImm.instr_slti ||| (inp.dec.aluReg.instr_slt |||
        (inp.dec.aluImm.instr_sltiu ||| inp.dec.aluReg.instr_sltu))) := hdrvCmp
  have hs2AiEq : s2Ai = PicoInstrAluImm.toQ v2.aluImm := hs2Ai
  have hzeroArEq : zeroAr =
      PicoInstrAluReg.toQ ⟨0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1⟩ := hzeroAr
  subst h1 h2 h3 h4 h5 h6 hs2AiEq hzeroArEq
  generalize
    ((inp.dec.decoder_trigger != 0#1) && !(inp.dec.decoder_pseudo_trigger != 0#1)) = b2 at *
  change ({ dec := PicoDecState.ofQ decNext, pcpi_insn := pcpiNext } : StepDecodeOut) = _
  have hD : PicoDecState.ofQ decNext =
      { decoded_rd := (PicoDecState.ofQ decNext).decoded_rd
        decoded_rs1 := (PicoDecState.ofQ decNext).decoded_rs1
        decoded_rs2 := (PicoDecState.ofQ decNext).decoded_rs2
        decoded_imm := (PicoDecState.ofQ decNext).decoded_imm
        decoded_imm_j_hi := (PicoDecState.ofQ decNext).decoded_imm_j_hi
        decoder_trigger := (PicoDecState.ofQ decNext).decoder_trigger
        decoder_pseudo_trigger := (PicoDecState.ofQ decNext).decoder_pseudo_trigger
        compressed_instr := (PicoDecState.ofQ decNext).compressed_instr
        flow := PicoInstrFlow.ofQ flNext
        mem := PicoInstrMem.ofQ memNext
        aluImm := PicoInstrAluImm.ofQ aiNext
        aluReg := PicoInstrAluReg.ofQ arNext
        cls := PicoClassFlags.ofQ clsNext } := by rw [hdecNext]; rfl
  rw [hD]
  congr 1
  · rcases inp with ⟨rstn, dec, pcpi, mq, mlat, t1, nt, np⟩
    dsimp only
    congr 1
    · rcases bv1_cases t1 with rfl | rfl <;> (rw [hdecNext]; rfl)
    · rcases bv1_cases t1 with rfl | rfl <;> (rw [hdecNext]; rfl)
    · rcases bv1_cases t1 with rfl | rfl <;> (rw [hdecNext]; rfl)
    · cases b2 <;> (rw [hdecNext]; rfl)
    · rcases bv1_cases t1 with rfl | rfl <;> (rw [hdecNext]; rfl)
    · rw [hdecNext]; rfl
    · rw [hdecNext]; rfl
    · rcases bv1_cases t1 with rfl | rfl <;> (rw [hdecNext]; rfl)
    · dsimp only [PicoInstrFlow.ofQ]; congr 1
      · rcases bv1_cases t1 with rfl | rfl <;> (rw [hflNext]; rfl)
      · rcases bv1_cases t1 with rfl | rfl <;> (rw [hflNext]; rfl)
      · rcases bv1_cases t1 with rfl | rfl <;> (rw [hflNext]; rfl)
      · rcases bv1_cases t1 with rfl | rfl <;> (rw [hflNext]; rfl)
      · rcases bv1_cases rstn with rfl | rfl <;> cases b2 <;> (rw [hflNext]; rfl)
      · rcases bv1_cases rstn with rfl | rfl <;> cases b2 <;> (rw [hflNext]; rfl)
      · rcases bv1_cases rstn with rfl | rfl <;> cases b2 <;> (rw [hflNext]; rfl)
      · rcases bv1_cases rstn with rfl | rfl <;> cases b2 <;> (rw [hflNext]; rfl)
      · rcases bv1_cases rstn with rfl | rfl <;> cases b2 <;> (rw [hflNext]; rfl)
      · rcases bv1_cases rstn with rfl | rfl <;> cases b2 <;> (rw [hflNext]; rfl)
      · cases b2 <;> (rw [hflNext]; rfl)
      · rcases bv1_cases rstn with rfl | rfl <;> cases b2 <;> (rw [hflNext]; rfl)
    · cases b2 <;> (rw [hmemNext]; rfl)
    · dsimp only [PicoInstrAluImm.ofQ]; congr 1
      · rcases bv1_cases rstn with rfl | rfl <;> cases b2 <;> (rw [haiNext]; rfl)
      · rcases bv1_cases rstn with rfl | rfl <;> cases b2 <;> (rw [haiNext]; rfl)
      · rcases bv1_cases rstn with rfl | rfl <;> cases b2 <;> (rw [haiNext]; rfl)
      · rcases bv1_cases rstn with rfl | rfl <;> cases b2 <;> (rw [haiNext]; rfl)
      · rcases bv1_cases rstn with rfl | rfl <;> cases b2 <;> (rw [haiNext]; rfl)
      · rcases bv1_cases rstn with rfl | rfl <;> cases b2 <;> (rw [haiNext]; rfl)
      · cases b2 <;> (rw [haiNext]; rfl)
      · cases b2 <;> (rw [haiNext]; rfl)
      · cases b2 <;> (rw [haiNext]; rfl)
    · rcases bv1_cases rstn with rfl | rfl <;> cases b2 <;> (rw [harNext]; rfl)
    · dsimp only [PicoClassFlags.ofQ]; congr 1
      · rw [hclsNext]; rfl
      · rcases bv1_cases t1 with rfl | rfl <;> (rw [hclsNext]; rfl)
      · cases b2 <;> (rw [hclsNext]; rfl)
      · cases b2 <;> (rw [hclsNext]; rfl)
      · rcases bv1_cases t1 with rfl | rfl <;> (rw [hclsNext]; rfl)
      · cases b2 <;> (rw [hclsNext]; rfl)
      · rw [hclsNext]; rfl
      · rw [hclsNext]; rfl
      · rcases bv1_cases rstn with rfl | rfl <;> rcases bv1_cases t1 with rfl | rfl <;>
          (rw [hclsNext]; rfl)
      · rw [hclsNext]; rfl
      · rcases bv1_cases t1 with rfl | rfl <;> (rw [hclsNext]; rfl)
      · rcases bv1_cases t1 with rfl | rfl <;> (rw [hclsNext]; rfl)
      · rcases bv1_cases rstn with rfl | rfl <;> cases b2 <;> (rw [hclsNext]; rfl)
  · cases b2 <;> (rw [hpcpiNext]; rfl)

/-- Canonical stage-1 `PicoDecState` wrapper from `s1 : DecodeStage1Out`. -/
@[expose] def mkStage1Dec (s1 : DecodeStage1Out) : PicoDecState :=
  { decoded_rd := s1.decoded_rd
    decoded_rs1 := s1.decoded_rs1
    decoded_rs2 := s1.decoded_rs2
    decoded_imm := 0#32
    decoded_imm_j_hi := s1.decoded_imm_j_hi
    decoder_trigger := 1#1
    decoder_pseudo_trigger := 0#1
    compressed_instr := s1.compressed_instr
    flow :=
      { instr_lui := s1.instr_lui, instr_auipc := s1.instr_auipc
        instr_jal := s1.instr_jal, instr_jalr := s1.instr_jalr
        instr_beq := 0#1, instr_bne := 0#1, instr_blt := 0#1, instr_bge := 0#1
        instr_bltu := 0#1, instr_bgeu := 0#1, instr_ecall_ebreak := 0#1, instr_fence := 0#1 }
    mem :=
      { instr_lb := 0#1, instr_lh := 0#1, instr_lw := 0#1, instr_lbu := 0#1, instr_lhu := 0#1
        instr_sb := 0#1, instr_sh := 0#1, instr_sw := 0#1 }
    aluImm :=
      { instr_addi := 0#1, instr_slti := 0#1, instr_sltiu := 0#1, instr_xori := 0#1
        instr_ori := 0#1, instr_andi := 0#1, instr_slli := 0#1, instr_srli := 0#1
        instr_srai := 0#1 }
    aluReg :=
      { instr_add := 0#1, instr_sub := 0#1, instr_sll := 0#1, instr_slt := 0#1
        instr_sltu := 0#1, instr_xor := 0#1, instr_srl := 0#1, instr_sra := 0#1
        instr_or := 0#1, instr_and := 0#1 }
    cls :=
      { is_lui_auipc_jal := 0#1
        is_lb_lh_lw_lbu_lhu := s1.is_lb_lh_lw_lbu_lhu
        is_slli_srli_srai := 0#1
        is_jalr_addi_slti_sltiu_xori_ori_andi := 0#1
        is_sb_sh_sw := s1.is_sb_sh_sw
        is_lui_auipc_jal_jalr_addi_add_sub := 0#1
        is_slti_blt_slt := 0#1
        is_sltiu_bltu_sltu := 0#1
        is_beq_bne_blt_bge_bltu_bgeu := s1.is_beq_bne_blt_bge_bltu_bgeu
        is_lbu_lhu_lw := 0#1
        is_alu_reg_imm := s1.is_alu_reg_imm
        is_alu_reg_reg := s1.is_alu_reg_reg
        is_compare := 0#1 } }

/-- Exact 2-cycle pipeline equation relating `decodePipe2` to `expandRvcMemLive`,
`decodeStage1Live`, and `decodeStage2Live` (independent of initial `dec0`/`pcpi0`/`curMq`). -/
theorem decodePipe2_eq (dec0 : PicoDecState) (pcpi0 curMq word : BitVec 32) :
    let mq1 := expandRvcMemLive curMq word 1#1 1#1 1#1
    let s1 := decodeStage1Live word
    let s2 := decodeStage2Live (mkStage1Dec s1) mq1
    let r2 := decodePipe2 dec0 pcpi0 curMq word
    r2.pcpi_insn = mq1 ∧
    r2.dec.decoded_rd = s1.decoded_rd ∧
    r2.dec.decoded_rs1 = s1.decoded_rs1 ∧
    r2.dec.decoded_rs2 = s1.decoded_rs2 ∧
    r2.dec.decoded_imm = s2.decoded_imm ∧
    r2.dec.decoded_imm_j_hi = s1.decoded_imm_j_hi ∧
    r2.dec.decoder_trigger = 0#1 ∧
    r2.dec.decoder_pseudo_trigger = 0#1 ∧
    r2.dec.compressed_instr = s1.compressed_instr ∧
    r2.dec.flow =
      { instr_lui := s1.instr_lui, instr_auipc := s1.instr_auipc
        instr_jal := s1.instr_jal, instr_jalr := s1.instr_jalr
        instr_beq := s2.instr_beq, instr_bne := s2.instr_bne
        instr_blt := s2.instr_blt, instr_bge := s2.instr_bge
        instr_bltu := s2.instr_bltu, instr_bgeu := s2.instr_bgeu
        instr_ecall_ebreak := s2.instr_ecall_ebreak, instr_fence := s2.instr_fence } ∧
    r2.dec.mem = s2.mem ∧
    r2.dec.aluImm = s2.aluImm ∧
    r2.dec.aluReg = s2.aluReg ∧
    r2.dec.cls.is_lui_auipc_jal = (s1.instr_lui ||| (s1.instr_auipc ||| s1.instr_jal)) ∧
    r2.dec.cls.is_lb_lh_lw_lbu_lhu = s1.is_lb_lh_lw_lbu_lhu ∧
    r2.dec.cls.is_slli_srli_srai = s2.is_slli_srli_srai ∧
    r2.dec.cls.is_jalr_addi_slti_sltiu_xori_ori_andi = s2.is_jalr_addi_slti_sltiu_xori_ori_andi ∧
    r2.dec.cls.is_sb_sh_sw = s1.is_sb_sh_sw ∧
    r2.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = s1.is_beq_bne_blt_bge_bltu_bgeu ∧
    r2.dec.cls.is_alu_reg_imm = s1.is_alu_reg_imm ∧
    r2.dec.cls.is_alu_reg_reg = s1.is_alu_reg_reg := by
  intro mq1 s1 s2 r2
  have hS2Dep : ∀ (mq : BitVec 32) (dA dB : PicoDecState),
      dA.flow.instr_lui = dB.flow.instr_lui →
      dA.flow.instr_auipc = dB.flow.instr_auipc →
      dA.flow.instr_jal = dB.flow.instr_jal →
      dA.flow.instr_jalr = dB.flow.instr_jalr →
      dA.decoded_imm_j_hi = dB.decoded_imm_j_hi →
      dA.cls.is_beq_bne_blt_bge_bltu_bgeu = dB.cls.is_beq_bne_blt_bge_bltu_bgeu →
      dA.cls.is_lb_lh_lw_lbu_lhu = dB.cls.is_lb_lh_lw_lbu_lhu →
      dA.cls.is_sb_sh_sw = dB.cls.is_sb_sh_sw →
      dA.cls.is_alu_reg_imm = dB.cls.is_alu_reg_imm →
      dA.cls.is_alu_reg_reg = dB.cls.is_alu_reg_reg →
      decodeStage2Live dA mq = decodeStage2Live dB mq := by
    intro mq dA dB h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    rw [decodeStage2Live_eq, decodeStage2Live_eq, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  dsimp only [r2, decodePipe2, mq1, s1, s2]
  generalize expandRvcMemLive curMq word 1#1 1#1 1#1 = vm
  generalize hs1Def : decodeStage1Live word = v1
  generalize hmidDef : stepDecodeLive {
    resetn := 1#1, dec := dec0, pcpi_insn := pcpi0,
    mem_rdata_q := curMq, mem_rdata_latched := word,
    mem_do_rinst_done := 1#1, next_decoder_trigger := 1#1, next_decoder_pseudo := 0#1 } = mid
  have hmid : mid.dec.decoder_trigger = 1#1 ∧ mid.dec.decoder_pseudo_trigger = 0#1 ∧
      mid.dec.decoded_rd = v1.decoded_rd ∧ mid.dec.decoded_rs1 = v1.decoded_rs1 ∧
      mid.dec.decoded_rs2 = v1.decoded_rs2 ∧ mid.dec.decoded_imm_j_hi = v1.decoded_imm_j_hi ∧
      mid.dec.compressed_instr = v1.compressed_instr ∧
      mid.dec.flow.instr_lui = v1.instr_lui ∧ mid.dec.flow.instr_auipc = v1.instr_auipc ∧
      mid.dec.flow.instr_jal = v1.instr_jal ∧ mid.dec.flow.instr_jalr = v1.instr_jalr ∧
      mid.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = v1.is_beq_bne_blt_bge_bltu_bgeu ∧
      mid.dec.cls.is_lb_lh_lw_lbu_lhu = v1.is_lb_lh_lw_lbu_lhu ∧
      mid.dec.cls.is_sb_sh_sw = v1.is_sb_sh_sw ∧
      mid.dec.cls.is_alu_reg_imm = v1.is_alu_reg_imm ∧
      mid.dec.cls.is_alu_reg_reg = v1.is_alu_reg_reg := by
    rw [← hmidDef, stepDecodeLive_eq]
    dsimp only
    rw [hs1Def]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [stepDecodeLive_eq]
  rcases hmid with ⟨ht, hp, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  have hS2Eq : decodeStage2Live mid.dec vm = decodeStage2Live (mkStage1Dec v1) vm :=
    hS2Dep vm mid.dec (mkStage1Dec v1) h6 h7 h8 h9 h4 h10 h11 h12 h13 h14
  dsimp only
  rw [ht, hp, hS2Eq, hs1Def, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
  generalize decodeStage2Live (mkStage1Dec v1) vm = v2
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl⟩

/-- Closed-form 2-cycle decode of ANY 32-bit word `w` (`w[1:0] = 3#2`). -/
theorem decodePipe2_word32 (dec0 : PicoDecState) (pcpi0 curMq w : BitVec 32)
    (h32 : w.extractLsb' 0 2 = 3#2) :
    let op := w.extractLsb' 0 7
    let f3 := w.extractLsb' 12 3
    let f7 := w.extractLsb' 25 7
    let f7z := f7 == 0#7
    let f7s := f7 == 0x20#7
    let isBr := op == 0x63#7
    let isLd := op == 0x03#7
    let isSt := op == 0x23#7
    let isAi := op == 0x13#7
    let isAr := op == 0x33#7
    let isLui := op == 0x37#7
    let isAui := op == 0x17#7
    let isJal := op == 0x6f#7
    let isJalr := (op == 0x67#7) && (f3 == 0#3)
    let iSlli := isAi && (f3 == 1#3) && f7z
    let iSrli := isAi && (f3 == 5#3) && f7z
    let iSrai := isAi && (f3 == 5#3) && f7s
    let iEcall := (op == 0x73#7) && (w.extractLsb' 21 11 == 0#11) && (w.extractLsb' 7 13 == 0#13)
    let iFence := (op == 0x0f#7) && (f3 == 0#3)
    let immJHi :=
      (w.extractLsb' 31 1 ++ (w.extractLsb' 12 8 ++
        (w.extractLsb' 20 1 ++ w.extractLsb' 21 10))).signExtend 31
    let decImm :=
      if isJal then immJHi ++ 0#1
      else if isLui || isAui then w.extractLsb' 12 20 ++ 0#12
      else if isJalr || isLd || isAi then (w.extractLsb' 20 12).signExtend 32
      else if isBr then
        (w.extractLsb' 31 1 ++ (w.extractLsb' 7 1 ++ (w.extractLsb' 25 6 ++
          (w.extractLsb' 8 4 ++ 0#1)))).signExtend 32
      else if isSt then (w.extractLsb' 25 7 ++ w.extractLsb' 7 5).signExtend 32
      else 0#32
    let r2 := decodePipe2 dec0 pcpi0 curMq w
    r2.pcpi_insn = w ∧
    r2.dec.decoded_rd = w.extractLsb' 7 5 ∧
    r2.dec.decoded_rs1 = w.extractLsb' 15 5 ∧
    r2.dec.decoded_rs2 = w.extractLsb' 20 5 ∧
    r2.dec.decoded_imm = decImm ∧
    r2.dec.decoded_imm_j_hi = immJHi ∧
    r2.dec.compressed_instr = 0#1 ∧
    r2.dec.flow =
      { instr_lui := BitVec.ofBool isLui, instr_auipc := BitVec.ofBool isAui
        instr_jal := BitVec.ofBool isJal, instr_jalr := BitVec.ofBool isJalr
        instr_beq := BitVec.ofBool (isBr && (f3 == 0#3))
        instr_bne := BitVec.ofBool (isBr && (f3 == 1#3))
        instr_blt := BitVec.ofBool (isBr && (f3 == 4#3))
        instr_bge := BitVec.ofBool (isBr && (f3 == 5#3))
        instr_bltu := BitVec.ofBool (isBr && (f3 == 6#3))
        instr_bgeu := BitVec.ofBool (isBr && (f3 == 7#3))
        instr_ecall_ebreak := BitVec.ofBool iEcall
        instr_fence := BitVec.ofBool iFence } ∧
    r2.dec.mem =
      { instr_lb := BitVec.ofBool (isLd && (f3 == 0#3))
        instr_lh := BitVec.ofBool (isLd && (f3 == 1#3))
        instr_lw := BitVec.ofBool (isLd && (f3 == 2#3))
        instr_lbu := BitVec.ofBool (isLd && (f3 == 4#3))
        instr_lhu := BitVec.ofBool (isLd && (f3 == 5#3))
        instr_sb := BitVec.ofBool (isSt && (f3 == 0#3))
        instr_sh := BitVec.ofBool (isSt && (f3 == 1#3))
        instr_sw := BitVec.ofBool (isSt && (f3 == 2#3)) } ∧
    r2.dec.aluImm =
      { instr_addi := BitVec.ofBool (isAi && (f3 == 0#3))
        instr_slti := BitVec.ofBool (isAi && (f3 == 2#3))
        instr_sltiu := BitVec.ofBool (isAi && (f3 == 3#3))
        instr_xori := BitVec.ofBool (isAi && (f3 == 4#3))
        instr_ori := BitVec.ofBool (isAi && (f3 == 6#3))
        instr_andi := BitVec.ofBool (isAi && (f3 == 7#3))
        instr_slli := BitVec.ofBool iSlli
        instr_srli := BitVec.ofBool iSrli
        instr_srai := BitVec.ofBool iSrai } ∧
    r2.dec.aluReg =
      { instr_add := BitVec.ofBool (isAr && (f3 == 0#3) && f7z)
        instr_sub := BitVec.ofBool (isAr && (f3 == 0#3) && f7s)
        instr_sll := BitVec.ofBool (isAr && (f3 == 1#3) && f7z)
        instr_slt := BitVec.ofBool (isAr && (f3 == 2#3) && f7z)
        instr_sltu := BitVec.ofBool (isAr && (f3 == 3#3) && f7z)
        instr_xor := BitVec.ofBool (isAr && (f3 == 4#3) && f7z)
        instr_srl := BitVec.ofBool (isAr && (f3 == 5#3) && f7z)
        instr_sra := BitVec.ofBool (isAr && (f3 == 5#3) && f7s)
        instr_or := BitVec.ofBool (isAr && (f3 == 6#3) && f7z)
        instr_and := BitVec.ofBool (isAr && (f3 == 7#3) && f7z) } ∧
    r2.dec.cls.is_lui_auipc_jal = BitVec.ofBool (isLui || isAui || isJal) ∧
    r2.dec.cls.is_lb_lh_lw_lbu_lhu = BitVec.ofBool isLd ∧
    r2.dec.cls.is_slli_srli_srai = BitVec.ofBool (iSlli || iSrli || iSrai) ∧
    r2.dec.cls.is_jalr_addi_slti_sltiu_xori_ori_andi =
      BitVec.ofBool (isJalr || (isAi && ((f3 == 0#3) || (f3 == 2#3) || (f3 == 3#3) ||
                                         (f3 == 4#3) || (f3 == 6#3) || (f3 == 7#3)))) ∧
    r2.dec.cls.is_sb_sh_sw = BitVec.ofBool isSt ∧
    r2.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = BitVec.ofBool isBr ∧
    r2.dec.cls.is_alu_reg_imm = BitVec.ofBool isAi ∧
    r2.dec.cls.is_alu_reg_reg = BitVec.ofBool isAr := by
  have hNe9002 : (w.extractLsb' 0 16 == 0x9002#16) = false := by
    rw [beq_eq_false_iff_ne]
    intro heq
    have h0 := congrArg (fun x => x.extractLsb' 0 2) heq
    rw [bv_extract_extract w (by decide), h32] at h0
    exact absurd h0 (by decide)
  have hp := decodePipe2_eq dec0 pcpi0 curMq w
  dsimp only at hp
  rw [expandRvcMemLive_word32 _ _ _ _ h32, decodeStage1Live_word32 _ h32,
      decodeStage2Live_eq] at hp
  dsimp only [mkStage1Dec] at hp
  simp only [bv1_ofBool_bne_zero, bv1_ofBool_or, hNe9002, Bool.or_false, Bool.or_assoc] at hp ⊢
  rcases hp with ⟨hP, hRd, hRs1, hRs2, hImm, hImmJ, _, _, hCmp, hFl, hMem, hAi, hAr,
    hLaj, hLd, hSh, hJai, hSt, hBr, hCAi, hCAr⟩
  exact ⟨hP, hRd, hRs1, hRs2, hImm, hImmJ, hCmp, hFl, hMem, hAi, hAr,
    hLaj, hLd, hSh, hJai, hSt, hBr, hCAi, hCAr⟩

/-! ## 4. Exact Field-Extraction Lemmas for Canonical `Kraken.RISCV.enc*` Formats -/

theorem encU_fields (imm20 : BitVec 20) (rd : BitVec 5) (op : BitVec 7) :
    let w := encU imm20 rd op
    w.extractLsb' 0 7 = op ∧ w.extractLsb' 7 5 = rd ∧ w.extractLsb' 12 20 = imm20 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [encU, bv_extract_append_lo _ _ (by decide), bv_extract_append_lo _ _ (by decide),
      bv_extract_self]
  · rw [encU, bv_extract_append_lo_le _ _ (by decide), bv_extract_append_hi _ _ (by decide),
      show 7 - 7 = 0 by rfl, bv_extract_self]
  · rw [encU, bv_extract_append_hi _ _ (by decide), show 12 - 12 = 0 by rfl, bv_extract_self]

theorem encI_fields (imm12 : BitVec 12) (rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) :
    let w := encI imm12 rs1 f3 rd op
    w.extractLsb' 0 7 = op ∧ w.extractLsb' 7 5 = rd ∧ w.extractLsb' 12 3 = f3 ∧
    w.extractLsb' 15 5 = rs1 ∧ w.extractLsb' 20 12 = imm12 ∧
    w.extractLsb' 20 5 = imm12.extractLsb' 0 5 ∧
    w.extractLsb' 25 7 = imm12.extractLsb' 5 7 := by
  have h0 : (encI imm12 rs1 f3 rd op).extractLsb' 0 7 = op := by
    rw [encI, bv_extract_append_lo _ _ (by decide), bv_extract_append_lo _ _ (by decide),
      bv_extract_append_lo _ _ (by decide), bv_extract_append_lo _ _ (by decide), bv_extract_self]
  have h1 : (encI imm12 rs1 f3 rd op).extractLsb' 7 5 = rd := by
    rw [encI, bv_extract_append_lo_le _ _ (by decide), bv_extract_append_lo_le _ _ (by decide),
      bv_extract_append_lo_le _ _ (by decide), bv_extract_append_hi _ _ (by decide),
      show 7 - 7 = 0 by rfl, bv_extract_self]
  have h2 : (encI imm12 rs1 f3 rd op).extractLsb' 12 3 = f3 := by
    rw [encI, bv_extract_append_lo_le _ _ (by decide), bv_extract_append_lo_le _ _ (by decide),
      bv_extract_append_hi _ _ (by decide), show 12 - 12 = 0 by rfl, bv_extract_self]
  have h3 : (encI imm12 rs1 f3 rd op).extractLsb' 15 5 = rs1 := by
    rw [encI, bv_extract_append_lo_le _ _ (by decide), bv_extract_append_hi _ _ (by decide),
      show 15 - 15 = 0 by rfl, bv_extract_self]
  have h4 : (encI imm12 rs1 f3 rd op).extractLsb' 20 12 = imm12 := by
    rw [encI, bv_extract_append_hi _ _ (by decide), show 20 - 20 = 0 by rfl, bv_extract_self]
  have h5 : (encI imm12 rs1 f3 rd op).extractLsb' 20 5 = imm12.extractLsb' 0 5 := by
    have h := congrArg (BitVec.extractLsb' 0 5) h4
    rw [bv_extract_extract _ (by decide)] at h; exact h
  have h6 : (encI imm12 rs1 f3 rd op).extractLsb' 25 7 = imm12.extractLsb' 5 7 := by
    have h := congrArg (BitVec.extractLsb' 5 7) h4
    rw [bv_extract_extract _ (by decide)] at h; exact h
  exact ⟨h0, h1, h2, h3, h4, h5, h6⟩

theorem encR_fields (f7 : BitVec 7) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) :
    let w := encR f7 rs2 rs1 f3 rd op
    w.extractLsb' 0 7 = op ∧ w.extractLsb' 7 5 = rd ∧ w.extractLsb' 12 3 = f3 ∧
    w.extractLsb' 15 5 = rs1 ∧ w.extractLsb' 20 5 = rs2 ∧ w.extractLsb' 25 7 = f7 := by
  have h0 : (encR f7 rs2 rs1 f3 rd op).extractLsb' 0 7 = op := by
    rw [encR, bv_extract_append_lo _ _ (by decide), bv_extract_append_lo _ _ (by decide),
      bv_extract_append_lo _ _ (by decide), bv_extract_append_lo _ _ (by decide),
      bv_extract_append_lo _ _ (by decide), bv_extract_self]
  have h1 : (encR f7 rs2 rs1 f3 rd op).extractLsb' 7 5 = rd := by
    rw [encR, bv_extract_append_lo_le _ _ (by decide), bv_extract_append_lo_le _ _ (by decide),
      bv_extract_append_lo_le _ _ (by decide), bv_extract_append_lo_le _ _ (by decide),
      bv_extract_append_hi _ _ (by decide), show 7 - 7 = 0 by rfl, bv_extract_self]
  have h2 : (encR f7 rs2 rs1 f3 rd op).extractLsb' 12 3 = f3 := by
    rw [encR, bv_extract_append_lo_le _ _ (by decide), bv_extract_append_lo_le _ _ (by decide),
      bv_extract_append_lo_le _ _ (by decide), bv_extract_append_hi _ _ (by decide),
      show 12 - 12 = 0 by rfl, bv_extract_self]
  have h3 : (encR f7 rs2 rs1 f3 rd op).extractLsb' 15 5 = rs1 := by
    rw [encR, bv_extract_append_lo_le _ _ (by decide), bv_extract_append_lo_le _ _ (by decide),
      bv_extract_append_hi _ _ (by decide), show 15 - 15 = 0 by rfl, bv_extract_self]
  have h4 : (encR f7 rs2 rs1 f3 rd op).extractLsb' 20 5 = rs2 := by
    rw [encR, bv_extract_append_lo_le _ _ (by decide), bv_extract_append_hi _ _ (by decide),
      show 20 - 20 = 0 by rfl, bv_extract_self]
  have h5 : (encR f7 rs2 rs1 f3 rd op).extractLsb' 25 7 = f7 := by
    rw [encR, bv_extract_append_hi _ _ (by decide), show 25 - 25 = 0 by rfl, bv_extract_self]
  exact ⟨h0, h1, h2, h3, h4, h5⟩

theorem encS_fields (imm12 : BitVec 12) (rs2 rs1 : BitVec 5) (f3 : BitVec 3) (op : BitVec 7) :
    let w := encS imm12 rs2 rs1 f3 op
    w.extractLsb' 0 7 = op ∧ w.extractLsb' 12 3 = f3 ∧ w.extractLsb' 15 5 = rs1 ∧
    w.extractLsb' 20 5 = rs2 ∧ (w.extractLsb' 25 7 ++ w.extractLsb' 7 5) = imm12 := by
  have hEq : encS imm12 rs2 rs1 f3 op =
      encR (imm12.extractLsb' 5 7) rs2 rs1 f3 (imm12.extractLsb' 0 5) op := rfl
  rw [hEq]
  have ⟨h0, h1, h2, h3, h4, h5⟩ :=
    encR_fields (imm12.extractLsb' 5 7) rs2 rs1 f3 (imm12.extractLsb' 0 5) op
  refine ⟨h0, h2, h3, h4, ?_⟩
  rw [h5, h1]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h5' : i < 5
  · simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', h5', ↓reduceIte,
      decide_true, Bool.true_and, Nat.zero_add]
  · simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', h5', ↓reduceIte,
      show i - 5 < 7 by omega, decide_true, Bool.true_and, show 5 + (i - 5) = i by omega]

theorem encB_fields (imm13 : BitVec 13) (rs2 rs1 : BitVec 5) (f3 : BitVec 3) :
    let w := encB imm13 rs2 rs1 f3
    w.extractLsb' 0 7 = opBranch ∧ w.extractLsb' 12 3 = f3 ∧
    w.extractLsb' 15 5 = rs1 ∧ w.extractLsb' 20 5 = rs2 ∧
    (w.extractLsb' 31 1 ++ (w.extractLsb' 7 1 ++ (w.extractLsb' 25 6 ++
      (w.extractLsb' 8 4 ++ 0#1)))) = (imm13.extractLsb' 1 12 ++ 0#1) := by
  have h0 : (encB imm13 rs2 rs1 f3).extractLsb' 0 7 = opBranch := by
    rw [encB, bv_extract_append_lo _ _ (by decide), bv_extract_append_lo _ _ (by decide),
      bv_extract_append_lo _ _ (by decide), bv_extract_append_lo _ _ (by decide),
      bv_extract_append_lo _ _ (by decide), bv_extract_append_lo _ _ (by decide),
      bv_extract_append_lo _ _ (by decide), bv_extract_self]
  have hw7 : (encB imm13 rs2 rs1 f3).extractLsb' 7 1 = imm13.extractLsb' 11 1 := by
    rw [encB, bv_extract_append_lo_le _ _ (by decide), bv_extract_append_lo_le _ _ (by decide),
      bv_extract_append_lo_le _ _ (by decide), bv_extract_append_lo_le _ _ (by decide),
      bv_extract_append_lo_le _ _ (by decide), bv_extract_append_lo_le _ _ (by decide),
      bv_extract_append_hi _ _ (by decide), show 7 - 7 = 0 by rfl, bv_extract_self]
  have hw8 : (encB imm13 rs2 rs1 f3).extractLsb' 8 4 = imm13.extractLsb' 1 4 := by
    rw [encB, bv_extract_append_lo_le _ _ (by decide), bv_extract_append_lo_le _ _ (by decide),
      bv_extract_append_lo_le _ _ (by decide), bv_extract_append_lo_le _ _ (by decide),
      bv_extract_append_lo_le _ _ (by decide), bv_extract_append_hi _ _ (by decide),
      show 8 - 8 = 0 by rfl, bv_extract_self]
  have h2 : (encB imm13 rs2 rs1 f3).extractLsb' 12 3 = f3 := by
    rw [encB, bv_extract_append_lo_le _ _ (by decide), bv_extract_append_lo_le _ _ (by decide),
      bv_extract_append_lo_le _ _ (by decide), bv_extract_append_lo_le _ _ (by decide),
      bv_extract_append_hi _ _ (by decide), show 12 - 12 = 0 by rfl, bv_extract_self]
  have h3 : (encB imm13 rs2 rs1 f3).extractLsb' 15 5 = rs1 := by
    rw [encB, bv_extract_append_lo_le _ _ (by decide), bv_extract_append_lo_le _ _ (by decide),
      bv_extract_append_lo_le _ _ (by decide), bv_extract_append_hi _ _ (by decide),
      show 15 - 15 = 0 by rfl, bv_extract_self]
  have h4 : (encB imm13 rs2 rs1 f3).extractLsb' 20 5 = rs2 := by
    rw [encB, bv_extract_append_lo_le _ _ (by decide), bv_extract_append_lo_le _ _ (by decide),
      bv_extract_append_hi _ _ (by decide), show 20 - 20 = 0 by rfl, bv_extract_self]
  have hw25 : (encB imm13 rs2 rs1 f3).extractLsb' 25 6 = imm13.extractLsb' 5 6 := by
    rw [encB, bv_extract_append_lo_le _ _ (by decide), bv_extract_append_hi _ _ (by decide),
      show 25 - 25 = 0 by rfl, bv_extract_self]
  have hw31 : (encB imm13 rs2 rs1 f3).extractLsb' 31 1 = imm13.extractLsb' 12 1 := by
    rw [encB, bv_extract_append_hi _ _ (by decide), show 31 - 31 = 0 by rfl, bv_extract_self]
  refine ⟨h0, h2, h3, h4, ?_⟩
  rw [hw31, hw7, hw25, hw8]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hc : i = 0 ∨ (1 ≤ i ∧ i < 5) ∨ (5 ≤ i ∧ i < 11) ∨ i = 11 ∨ i = 12 := by omega
  rcases hc with rfl | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | rfl | rfl
  · simp only [BitVec.getLsbD_append]; rfl
  · simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
      show ¬(i < 1) by omega, show i - 1 < 4 by omega, show i - 1 < 12 by omega,
      show i < 5 by omega, show i < 11 by omega, show i < 12 by omega,
      ↓reduceIte, decide_true, Bool.true_and, show 1 + (i - 1) = i by omega]
  · simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
      show ¬(i < 1) by omega, show ¬(i < 5) by omega, show i < 11 by omega, show i < 12 by omega,
      show i - 5 < 6 by omega, show i - 1 < 12 by omega,
      ↓reduceIte, decide_true, Bool.true_and,
      show 5 + (i - 5) = i by omega, show 1 + (i - 1) = i by omega]
  · simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    rfl
  · simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    rfl

theorem encJ_fields (imm21 : BitVec 21) (rd : BitVec 5) :
    let w := encJ imm21 rd
    w.extractLsb' 0 7 = opJal ∧ w.extractLsb' 7 5 = rd ∧
    (w.extractLsb' 31 1 ++ (w.extractLsb' 12 8 ++
      (w.extractLsb' 20 1 ++ w.extractLsb' 21 10))) = imm21.extractLsb' 1 20 := by
  have h0 : (encJ imm21 rd).extractLsb' 0 7 = opJal := by
    rw [encJ, bv_extract_append_lo _ _ (by decide), bv_extract_append_lo _ _ (by decide),
      bv_extract_append_lo _ _ (by decide), bv_extract_append_lo _ _ (by decide),
      bv_extract_append_lo _ _ (by decide), bv_extract_self]
  have h1 : (encJ imm21 rd).extractLsb' 7 5 = rd := by
    rw [encJ, bv_extract_append_lo_le _ _ (by decide), bv_extract_append_lo_le _ _ (by decide),
      bv_extract_append_lo_le _ _ (by decide), bv_extract_append_lo_le _ _ (by decide),
      bv_extract_append_hi _ _ (by decide), show 7 - 7 = 0 by rfl, bv_extract_self]
  have hw12 : (encJ imm21 rd).extractLsb' 12 8 = imm21.extractLsb' 12 8 := by
    rw [encJ, bv_extract_append_lo_le _ _ (by decide), bv_extract_append_lo_le _ _ (by decide),
      bv_extract_append_lo_le _ _ (by decide), bv_extract_append_hi _ _ (by decide),
      show 12 - 12 = 0 by rfl, bv_extract_self]
  have hw20 : (encJ imm21 rd).extractLsb' 20 1 = imm21.extractLsb' 11 1 := by
    rw [encJ, bv_extract_append_lo_le _ _ (by decide), bv_extract_append_lo_le _ _ (by decide),
      bv_extract_append_hi _ _ (by decide), show 20 - 20 = 0 by rfl, bv_extract_self]
  have hw21 : (encJ imm21 rd).extractLsb' 21 10 = imm21.extractLsb' 1 10 := by
    rw [encJ, bv_extract_append_lo_le _ _ (by decide), bv_extract_append_hi _ _ (by decide),
      show 21 - 21 = 0 by rfl, bv_extract_self]
  have hw31 : (encJ imm21 rd).extractLsb' 31 1 = imm21.extractLsb' 20 1 := by
    rw [encJ, bv_extract_append_hi _ _ (by decide), show 31 - 31 = 0 by rfl, bv_extract_self]
  refine ⟨h0, h1, ?_⟩
  rw [hw31, hw21, hw20, hw12]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hc : i < 10 ∨ i = 10 ∨ (11 ≤ i ∧ i < 19) ∨ i = 19 := by omega
  rcases hc with hlt | rfl | ⟨h1', h2'⟩ | rfl
  · simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hlt, hi,
      show i < 11 by omega, show i < 19 by omega, ↓reduceIte, decide_true, Bool.true_and]
  · simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']; rfl
  · simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hi,
      show ¬(i < 11) by omega, show i < 19 by omega, show i - 11 < 8 by omega,
      ↓reduceIte, decide_true, Bool.true_and, show 12 + (i - 11) = 1 + i by omega]
  · simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']; rfl

private theorem op_low2_32 {w : BitVec 32} {op : BitVec 7}
    (hop : w.extractLsb' 0 7 = op) (hlo : op.extractLsb' 0 2 = 3#2) :
    w.extractLsb' 0 2 = 3#2 := by
  have := bv_extract_extract w (s1 := 0) (len1 := 7) (s2 := 0) (len2 := 2) (by decide)
  rw [hop, hlo] at this; exact this.symm

/-! ## 5. Complete RV32I Decoded Control-Signal Lemmas (All 38 Forms) -/

/-- `LUI rd, imm20`: exact 2-cycle decoded control signals (`instr_lui = 1`, `instrTrap = 0`). -/
theorem decode_lui (dec0 : PicoDecState) (pcpi0 curMq : BitVec 32)
    (imm20 : BitVec 20) (rd : BitVec 5) :
    let w := encU imm20 rd opLui
    let out := decodePipe2 dec0 pcpi0 curMq w
    out.dec.flow.instr_lui = 1#1 ∧
    out.dec.cls.is_lui_auipc_jal = 1#1 ∧
    out.dec.decoded_rd = rd ∧
    out.dec.decoded_imm = imm20 ++ 0#12 ∧
    out.dec.compressed_instr = 0#1 ∧
    instrTrapLive out.dec = 0#1 := by
  intro w out
  have ⟨hop, hrd, himm⟩ :
      w.extractLsb' 0 7 = opLui ∧ w.extractLsb' 7 5 = rd ∧ w.extractLsb' 12 20 = imm20 :=
    encU_fields imm20 rd opLui
  have hp := decodePipe2_word32 dec0 pcpi0 curMq w (op_low2_32 hop rfl)
  dsimp only [w] at hp
  rcases hp with ⟨_, hRd, _, _, hImm, _, hCmp, hFl, hMem, hAi, hAr, hLaj, _, _, _, _, _, _, _⟩
  simp only [hop, hrd, himm] at hRd hImm hFl hMem hAi hAr hLaj
  exact ⟨by rw [hFl]; rfl, by rw [hLaj]; rfl, hRd, by rw [hImm]; rfl, hCmp,
    by rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]; rfl⟩

/-- `AUIPC rd, imm20`: exact 2-cycle decoded control signals (`instr_auipc = 1`, `instrTrap = 0`).
-/
theorem decode_auipc (dec0 : PicoDecState) (pcpi0 curMq : BitVec 32)
    (imm20 : BitVec 20) (rd : BitVec 5) :
    let w := encU imm20 rd opAuipc
    let out := decodePipe2 dec0 pcpi0 curMq w
    out.dec.flow.instr_auipc = 1#1 ∧
    out.dec.cls.is_lui_auipc_jal = 1#1 ∧
    out.dec.decoded_rd = rd ∧
    out.dec.decoded_imm = imm20 ++ 0#12 ∧
    out.dec.compressed_instr = 0#1 ∧
    instrTrapLive out.dec = 0#1 := by
  intro w out
  have ⟨hop, hrd, himm⟩ :
      w.extractLsb' 0 7 = opAuipc ∧ w.extractLsb' 7 5 = rd ∧ w.extractLsb' 12 20 = imm20 :=
    encU_fields imm20 rd opAuipc
  have hp := decodePipe2_word32 dec0 pcpi0 curMq w (op_low2_32 hop rfl)
  dsimp only [w] at hp
  rcases hp with ⟨_, hRd, _, _, hImm, _, hCmp, hFl, hMem, hAi, hAr, hLaj, _, _, _, _, _, _, _⟩
  simp only [hop, hrd, himm] at hRd hImm hFl hMem hAi hAr hLaj
  exact ⟨by rw [hFl]; rfl, by rw [hLaj]; rfl, hRd, by rw [hImm]; rfl, hCmp,
    by rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]; rfl⟩

/-- `JAL rd, imm21`: exact 2-cycle decoded control signals (`instr_jal = 1`, `instrTrap = 0`). -/
theorem decode_jal (dec0 : PicoDecState) (pcpi0 curMq : BitVec 32)
    (imm21 : BitVec 21) (rd : BitVec 5) :
    let w := encJ imm21 rd
    let out := decodePipe2 dec0 pcpi0 curMq w
    out.dec.flow.instr_jal = 1#1 ∧
    out.dec.cls.is_lui_auipc_jal = 1#1 ∧
    out.dec.decoded_rd = rd ∧
    out.dec.decoded_imm_j_hi = (imm21.extractLsb' 1 20).signExtend 31 ∧
    out.dec.decoded_imm = (imm21.extractLsb' 1 20 ++ 0#1).signExtend 32 ∧
    out.dec.compressed_instr = 0#1 ∧
    instrTrapLive out.dec = 0#1 := by
  intro w out
  have ⟨hop, hrd, himmJ⟩ :
      w.extractLsb' 0 7 = opJal ∧ w.extractLsb' 7 5 = rd ∧
      (w.extractLsb' 31 1 ++ (w.extractLsb' 12 8 ++
        (w.extractLsb' 20 1 ++ w.extractLsb' 21 10))) = imm21.extractLsb' 1 20 :=
    encJ_fields imm21 rd
  have hp := decodePipe2_word32 dec0 pcpi0 curMq w (op_low2_32 hop rfl)
  dsimp only [w] at hp
  rcases hp with ⟨_, hRd, _, _, hImm, hImmJ, hCmp, hFl, hMem, hAi, hAr, hLaj, _, _, _, _, _, _, _⟩
  simp only [hop, hrd, himmJ] at hRd hImm hImmJ hFl hMem hAi hAr hLaj
  exact ⟨by rw [hFl]; rfl, by rw [hLaj]; rfl, hRd, hImmJ,
    by rw [hImm]; exact bv_sext_31_append_zero (imm21.extractLsb' 1 20), hCmp,
    by rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]; rfl⟩

/-- `JALR rd, rs1, imm12`: exact 2-cycle decoded control signals (`instr_jalr = 1`,
`instrTrap = 0`). -/
theorem decode_jalr (dec0 : PicoDecState) (pcpi0 curMq : BitVec 32)
    (imm12 : BitVec 12) (rs1 rd : BitVec 5) :
    let w := encI imm12 rs1 0#3 rd opJalr
    let out := decodePipe2 dec0 pcpi0 curMq w
    out.dec.flow.instr_jalr = 1#1 ∧
    out.dec.cls.is_jalr_addi_slti_sltiu_xori_ori_andi = 1#1 ∧
    out.dec.decoded_rd = rd ∧
    out.dec.decoded_rs1 = rs1 ∧
    out.dec.decoded_imm = imm12.signExtend 32 ∧
    out.dec.compressed_instr = 0#1 ∧
    instrTrapLive out.dec = 0#1 := by
  intro w out
  have ⟨hop, hrd, hf3, hrs1, himm, _, _⟩ :
      w.extractLsb' 0 7 = opJalr ∧ w.extractLsb' 7 5 = rd ∧ w.extractLsb' 12 3 = 0#3 ∧
      w.extractLsb' 15 5 = rs1 ∧ w.extractLsb' 20 12 = imm12 ∧
      w.extractLsb' 20 5 = imm12.extractLsb' 0 5 ∧
      w.extractLsb' 25 7 = imm12.extractLsb' 5 7 :=
    encI_fields imm12 rs1 0#3 rd opJalr
  have hp := decodePipe2_word32 dec0 pcpi0 curMq w (op_low2_32 hop rfl)
  dsimp only [w] at hp
  rcases hp with ⟨_, hRd, hRs1, _, hImm, _, hCmp, hFl, hMem, hAi, hAr, _, _, _, hJai, _, _, _, _⟩
  simp only [hop, hrd, hf3, hrs1, himm] at hRd hRs1 hImm hFl hMem hAi hAr hJai
  exact ⟨by rw [hFl]; rfl, by rw [hJai]; rfl, hRd, hRs1, by rw [hImm]; rfl, hCmp,
    by rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]; rfl⟩

/-- All 6 RV32I conditional branches (`BEQ`, `BNE`, `BLT`, `BGE`, `BLTU`, `BGEU`). -/
theorem decode_branch (dec0 : PicoDecState) (pcpi0 curMq : BitVec 32)
    (imm13 : BitVec 13) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (hf3 : f3 = 0#3 ∨ f3 = 1#3 ∨ f3 = 4#3 ∨ f3 = 5#3 ∨ f3 = 6#3 ∨ f3 = 7#3) :
    let w := encB imm13 rs2 rs1 f3
    let out := decodePipe2 dec0 pcpi0 curMq w
    out.dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 1#1 ∧
    out.dec.flow.instr_beq = BitVec.ofBool (f3 == 0#3) ∧
    out.dec.flow.instr_bne = BitVec.ofBool (f3 == 1#3) ∧
    out.dec.flow.instr_blt = BitVec.ofBool (f3 == 4#3) ∧
    out.dec.flow.instr_bge = BitVec.ofBool (f3 == 5#3) ∧
    out.dec.flow.instr_bltu = BitVec.ofBool (f3 == 6#3) ∧
    out.dec.flow.instr_bgeu = BitVec.ofBool (f3 == 7#3) ∧
    out.dec.decoded_rs1 = rs1 ∧
    out.dec.decoded_rs2 = rs2 ∧
    out.dec.decoded_imm = (imm13.extractLsb' 1 12 ++ 0#1).signExtend 32 ∧
    instrTrapLive out.dec = 0#1 := by
  intro w out
  have ⟨hop, hF3, hrs1, hrs2, himmB⟩ :
      w.extractLsb' 0 7 = opBranch ∧ w.extractLsb' 12 3 = f3 ∧
      w.extractLsb' 15 5 = rs1 ∧ w.extractLsb' 20 5 = rs2 ∧
      (w.extractLsb' 31 1 ++ (w.extractLsb' 7 1 ++ (w.extractLsb' 25 6 ++
        (w.extractLsb' 8 4 ++ 0#1)))) = (imm13.extractLsb' 1 12 ++ 0#1) :=
    encB_fields imm13 rs2 rs1 f3
  have hp := decodePipe2_word32 dec0 pcpi0 curMq w (op_low2_32 hop rfl)
  dsimp only [w] at hp
  rcases hp with ⟨_, _, hRs1, hRs2, hImm, _, _, hFl, hMem, hAi, hAr, _, _, _, _, _, hBr, _, _⟩
  simp only [hop, hF3, hrs1, hrs2, himmB] at hRs1 hRs2 hImm hFl hMem hAi hAr hBr
  refine ⟨by rw [hBr]; rfl, by rw [hFl]; rfl, by rw [hFl]; rfl, by rw [hFl]; rfl,
    by rw [hFl]; rfl, by rw [hFl]; rfl, by rw [hFl]; rfl, hRs1, hRs2, by rw [hImm]; rfl, ?_⟩
  rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]
  rcases hf3 with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- All 5 RV32I loads (`LB`, `LH`, `LW`, `LBU`, `LHU`). -/
theorem decode_load (dec0 : PicoDecState) (pcpi0 curMq : BitVec 32)
    (imm12 : BitVec 12) (rs1 rd : BitVec 5) (f3 : BitVec 3)
    (hf3 : f3 = 0#3 ∨ f3 = 1#3 ∨ f3 = 2#3 ∨ f3 = 4#3 ∨ f3 = 5#3) :
    let w := encI imm12 rs1 f3 rd opLoad
    let out := decodePipe2 dec0 pcpi0 curMq w
    out.dec.cls.is_lb_lh_lw_lbu_lhu = 1#1 ∧
    out.dec.mem.instr_lb = BitVec.ofBool (f3 == 0#3) ∧
    out.dec.mem.instr_lh = BitVec.ofBool (f3 == 1#3) ∧
    out.dec.mem.instr_lw = BitVec.ofBool (f3 == 2#3) ∧
    out.dec.mem.instr_lbu = BitVec.ofBool (f3 == 4#3) ∧
    out.dec.mem.instr_lhu = BitVec.ofBool (f3 == 5#3) ∧
    out.dec.decoded_rd = rd ∧
    out.dec.decoded_rs1 = rs1 ∧
    out.dec.decoded_imm = imm12.signExtend 32 ∧
    instrTrapLive out.dec = 0#1 := by
  intro w out
  have ⟨hop, hrd, hF3, hrs1, himm, _, _⟩ :
      w.extractLsb' 0 7 = opLoad ∧ w.extractLsb' 7 5 = rd ∧ w.extractLsb' 12 3 = f3 ∧
      w.extractLsb' 15 5 = rs1 ∧ w.extractLsb' 20 12 = imm12 ∧
      w.extractLsb' 20 5 = imm12.extractLsb' 0 5 ∧
      w.extractLsb' 25 7 = imm12.extractLsb' 5 7 :=
    encI_fields imm12 rs1 f3 rd opLoad
  have hp := decodePipe2_word32 dec0 pcpi0 curMq w (op_low2_32 hop rfl)
  dsimp only [w] at hp
  rcases hp with ⟨_, hRd, hRs1, _, hImm, _, _, hFl, hMem, hAi, hAr, _, hLd, _, _, _, _, _, _⟩
  simp only [hop, hrd, hF3, hrs1, himm] at hRd hRs1 hImm hFl hMem hAi hAr hLd
  refine ⟨by rw [hLd]; rfl, by rw [hMem]; rfl, by rw [hMem]; rfl, by rw [hMem]; rfl,
    by rw [hMem]; rfl, by rw [hMem]; rfl, hRd, hRs1, by rw [hImm]; rfl, ?_⟩
  rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]
  rcases hf3 with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- All 3 RV32I stores (`SB`, `SH`, `SW`). -/
theorem decode_store (dec0 : PicoDecState) (pcpi0 curMq : BitVec 32)
    (imm12 : BitVec 12) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (hf3 : f3 = 0#3 ∨ f3 = 1#3 ∨ f3 = 2#3) :
    let w := encS imm12 rs2 rs1 f3 opStore
    let out := decodePipe2 dec0 pcpi0 curMq w
    out.dec.cls.is_sb_sh_sw = 1#1 ∧
    out.dec.mem.instr_sb = BitVec.ofBool (f3 == 0#3) ∧
    out.dec.mem.instr_sh = BitVec.ofBool (f3 == 1#3) ∧
    out.dec.mem.instr_sw = BitVec.ofBool (f3 == 2#3) ∧
    out.dec.decoded_rs1 = rs1 ∧
    out.dec.decoded_rs2 = rs2 ∧
    out.dec.decoded_imm = imm12.signExtend 32 ∧
    instrTrapLive out.dec = 0#1 := by
  intro w out
  have ⟨hop, hF3, hrs1, hrs2, himmS⟩ :
      w.extractLsb' 0 7 = opStore ∧ w.extractLsb' 12 3 = f3 ∧ w.extractLsb' 15 5 = rs1 ∧
      w.extractLsb' 20 5 = rs2 ∧ (w.extractLsb' 25 7 ++ w.extractLsb' 7 5) = imm12 :=
    encS_fields imm12 rs2 rs1 f3 opStore
  have hp := decodePipe2_word32 dec0 pcpi0 curMq w (op_low2_32 hop rfl)
  dsimp only [w] at hp
  rcases hp with ⟨_, _, hRs1, hRs2, hImm, _, _, hFl, hMem, hAi, hAr, _, _, _, _, hSt, _, _, _⟩
  simp only [hop, hF3, hrs1, hrs2, himmS] at hRs1 hRs2 hImm hFl hMem hAi hAr hSt
  refine ⟨by rw [hSt]; rfl, by rw [hMem]; rfl, by rw [hMem]; rfl, by rw [hMem]; rfl,
    hRs1, hRs2, by rw [hImm]; rfl, ?_⟩
  rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]
  rcases hf3 with rfl | rfl | rfl <;> rfl

/-- All 6 RV32I non-shift ALU-immediate instructions (`ADDI`, `SLTI`, `SLTIU`, `XORI`, `ORI`,
`ANDI`). -/
theorem decode_opImm (dec0 : PicoDecState) (pcpi0 curMq : BitVec 32)
    (imm12 : BitVec 12) (rs1 rd : BitVec 5) (f3 : BitVec 3)
    (hf3 : f3 = 0#3 ∨ f3 = 2#3 ∨ f3 = 3#3 ∨ f3 = 4#3 ∨ f3 = 6#3 ∨ f3 = 7#3) :
    let w := encI imm12 rs1 f3 rd opImm
    let out := decodePipe2 dec0 pcpi0 curMq w
    out.dec.cls.is_alu_reg_imm = 1#1 ∧
    out.dec.cls.is_jalr_addi_slti_sltiu_xori_ori_andi = 1#1 ∧
    out.dec.cls.is_slli_srli_srai = 0#1 ∧
    out.dec.aluImm.instr_addi = BitVec.ofBool (f3 == 0#3) ∧
    out.dec.aluImm.instr_slti = BitVec.ofBool (f3 == 2#3) ∧
    out.dec.aluImm.instr_sltiu = BitVec.ofBool (f3 == 3#3) ∧
    out.dec.aluImm.instr_xori = BitVec.ofBool (f3 == 4#3) ∧
    out.dec.aluImm.instr_ori = BitVec.ofBool (f3 == 6#3) ∧
    out.dec.aluImm.instr_andi = BitVec.ofBool (f3 == 7#3) ∧
    out.dec.decoded_rd = rd ∧
    out.dec.decoded_rs1 = rs1 ∧
    out.dec.decoded_imm = imm12.signExtend 32 ∧
    instrTrapLive out.dec = 0#1 := by
  intro w out
  have ⟨hop, hrd, hF3, hrs1, himm, _, _⟩ :
      w.extractLsb' 0 7 = opImm ∧ w.extractLsb' 7 5 = rd ∧ w.extractLsb' 12 3 = f3 ∧
      w.extractLsb' 15 5 = rs1 ∧ w.extractLsb' 20 12 = imm12 ∧
      w.extractLsb' 20 5 = imm12.extractLsb' 0 5 ∧
      w.extractLsb' 25 7 = imm12.extractLsb' 5 7 :=
    encI_fields imm12 rs1 f3 rd opImm
  have hp := decodePipe2_word32 dec0 pcpi0 curMq w (op_low2_32 hop rfl)
  dsimp only [w] at hp
  rcases hp with ⟨_, hRd, hRs1, _, hImm, _, _, hFl, hMem, hAi, hAr, _, _, hSh, hJai, _, _, hCAi, _⟩
  simp only [hop, hrd, hF3, hrs1, himm] at hRd hRs1 hImm hFl hMem hAi hAr hSh hJai hCAi
  refine ⟨by rw [hCAi]; rfl,
    by rw [hJai]; rcases hf3 with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl,
    by rw [hSh]; rcases hf3 with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl,
    by rw [hAi]; rfl, by rw [hAi]; rfl, by rw [hAi]; rfl, by rw [hAi]; rfl,
    by rw [hAi]; rfl, by rw [hAi]; rfl, hRd, hRs1, by rw [hImm]; rfl, ?_⟩
  rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]
  rcases hf3 with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- All 3 RV32I shift-immediate instructions (`SLLI`, `SRLI`, `SRAI`). -/
theorem decode_shiftImm (dec0 : PicoDecState) (pcpi0 curMq : BitVec 32)
    (f7 : BitVec 7) (shamt rs1 rd : BitVec 5) (f3 : BitVec 3)
    (hCase : (f3 = 1#3 ∧ f7 = 0#7) ∨ (f3 = 5#3 ∧ f7 = 0#7) ∨ (f3 = 5#3 ∧ f7 = 0x20#7)) :
    let w := encI (f7 ++ shamt) rs1 f3 rd opImm
    let out := decodePipe2 dec0 pcpi0 curMq w
    out.dec.cls.is_alu_reg_imm = 1#1 ∧
    out.dec.cls.is_slli_srli_srai = 1#1 ∧
    out.dec.cls.is_jalr_addi_slti_sltiu_xori_ori_andi = 0#1 ∧
    out.dec.aluImm.instr_slli = BitVec.ofBool ((f3 == 1#3) && (f7 == 0#7)) ∧
    out.dec.aluImm.instr_srli = BitVec.ofBool ((f3 == 5#3) && (f7 == 0#7)) ∧
    out.dec.aluImm.instr_srai = BitVec.ofBool ((f3 == 5#3) && (f7 == 0x20#7)) ∧
    out.dec.decoded_rd = rd ∧
    out.dec.decoded_rs1 = rs1 ∧
    out.dec.decoded_rs2 = shamt ∧
    instrTrapLive out.dec = 0#1 := by
  intro w out
  have ⟨hop, hrd, hF3, hrs1, _, hrs2, hF7⟩ :
      w.extractLsb' 0 7 = opImm ∧ w.extractLsb' 7 5 = rd ∧ w.extractLsb' 12 3 = f3 ∧
      w.extractLsb' 15 5 = rs1 ∧ w.extractLsb' 20 12 = (f7 ++ shamt) ∧
      w.extractLsb' 20 5 = (f7 ++ shamt).extractLsb' 0 5 ∧
      w.extractLsb' 25 7 = (f7 ++ shamt).extractLsb' 5 7 :=
    encI_fields (f7 ++ shamt) rs1 f3 rd opImm
  rw [bv_extract_append_lo _ _ (by decide), bv_extract_self] at hrs2
  rw [bv_extract_append_hi _ _ (by decide), show 5 - 5 = 0 by rfl, bv_extract_self] at hF7
  have hp := decodePipe2_word32 dec0 pcpi0 curMq w (op_low2_32 hop rfl)
  dsimp only [w] at hp
  rcases hp with ⟨_, hRd, hRs1, hRs2, _, _, _, hFl, hMem, hAi, hAr, _, _, hSh, hJai, _, _, hCAi, _⟩
  simp only [hop, hrd, hF3, hrs1, hrs2, hF7] at hRd hRs1 hRs2 hFl hMem hAi hAr hSh hJai hCAi
  refine ⟨by rw [hCAi]; rfl,
    by rw [hSh]; rcases hCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl,
    by rw [hJai]; rcases hCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl,
    by rw [hAi]; rfl, by rw [hAi]; rfl, by rw [hAi]; rfl, hRd, hRs1, hRs2, ?_⟩
  rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]
  rcases hCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/-- All 10 RV32I register-register ALU instructions (`ADD`, `SUB`, `SLL`, `SLT`, `SLTU`, `XOR`,
`SRL`, `SRA`, `OR`, `AND`). -/
theorem decode_opReg (dec0 : PicoDecState) (pcpi0 curMq : BitVec 32)
    (f7 : BitVec 7) (rs2 rs1 : BitVec 5) (f3 : BitVec 3) (rd : BitVec 5)
    (hCase : (f7 = 0#7) ∨ (f7 = 0x20#7 ∧ (f3 = 0#3 ∨ f3 = 5#3))) :
    let w := encR f7 rs2 rs1 f3 rd opReg
    let out := decodePipe2 dec0 pcpi0 curMq w
    out.dec.cls.is_alu_reg_reg = 1#1 ∧
    out.dec.aluReg.instr_add  = BitVec.ofBool ((f3 == 0#3) && (f7 == 0#7)) ∧
    out.dec.aluReg.instr_sub  = BitVec.ofBool ((f3 == 0#3) && (f7 == 0x20#7)) ∧
    out.dec.aluReg.instr_sll  = BitVec.ofBool ((f3 == 1#3) && (f7 == 0#7)) ∧
    out.dec.aluReg.instr_slt  = BitVec.ofBool ((f3 == 2#3) && (f7 == 0#7)) ∧
    out.dec.aluReg.instr_sltu = BitVec.ofBool ((f3 == 3#3) && (f7 == 0#7)) ∧
    out.dec.aluReg.instr_xor  = BitVec.ofBool ((f3 == 4#3) && (f7 == 0#7)) ∧
    out.dec.aluReg.instr_srl  = BitVec.ofBool ((f3 == 5#3) && (f7 == 0#7)) ∧
    out.dec.aluReg.instr_sra  = BitVec.ofBool ((f3 == 5#3) && (f7 == 0x20#7)) ∧
    out.dec.aluReg.instr_or   = BitVec.ofBool ((f3 == 6#3) && (f7 == 0#7)) ∧
    out.dec.aluReg.instr_and  = BitVec.ofBool ((f3 == 7#3) && (f7 == 0#7)) ∧
    out.dec.decoded_rd = rd ∧
    out.dec.decoded_rs1 = rs1 ∧
    out.dec.decoded_rs2 = rs2 ∧
    instrTrapLive out.dec = 0#1 := by
  intro w out
  have ⟨hop, hrd, hF3, hrs1, hrs2, hF7⟩ :
      w.extractLsb' 0 7 = opReg ∧ w.extractLsb' 7 5 = rd ∧ w.extractLsb' 12 3 = f3 ∧
      w.extractLsb' 15 5 = rs1 ∧ w.extractLsb' 20 5 = rs2 ∧ w.extractLsb' 25 7 = f7 :=
    encR_fields f7 rs2 rs1 f3 rd opReg
  have hp := decodePipe2_word32 dec0 pcpi0 curMq w (op_low2_32 hop rfl)
  dsimp only [w] at hp
  rcases hp with ⟨_, hRd, hRs1, hRs2, _, _, _, hFl, hMem, hAi, hAr, _, _, _, _, _, _, _, hCAr⟩
  simp only [hop, hrd, hF3, hrs1, hrs2, hF7] at hRd hRs1 hRs2 hFl hMem hAi hAr hCAr
  refine ⟨by rw [hCAr]; rfl, by rw [hAr]; rfl, by rw [hAr]; rfl, by rw [hAr]; rfl,
    by rw [hAr]; rfl, by rw [hAr]; rfl, by rw [hAr]; rfl, by rw [hAr]; rfl, by rw [hAr]; rfl,
    by rw [hAr]; rfl, by rw [hAr]; rfl, hRd, hRs1, hRs2, ?_⟩
  rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]
  rcases hCase with rfl | ⟨rfl, rfl | rfl⟩
  · have hf3lt := f3.isLt
    match h : f3.toNat with
    | 0 => have : f3 = 0#3 := BitVec.eq_of_toNat_eq h; subst this; rfl
    | 1 => have : f3 = 1#3 := BitVec.eq_of_toNat_eq h; subst this; rfl
    | 2 => have : f3 = 2#3 := BitVec.eq_of_toNat_eq h; subst this; rfl
    | 3 => have : f3 = 3#3 := BitVec.eq_of_toNat_eq h; subst this; rfl
    | 4 => have : f3 = 4#3 := BitVec.eq_of_toNat_eq h; subst this; rfl
    | 5 => have : f3 = 5#3 := BitVec.eq_of_toNat_eq h; subst this; rfl
    | 6 => have : f3 = 6#3 := BitVec.eq_of_toNat_eq h; subst this; rfl
    | 7 => have : f3 = 7#3 := BitVec.eq_of_toNat_eq h; subst this; rfl
    | n + 8 => omega
  · rfl
  · rfl

/-- `FENCE` (`opcode = 0x0f`, `funct3 = 0`): decoded with `instr_fence = 1`, `instrTrap = 0`. -/
theorem decode_fence (dec0 : PicoDecState) (pcpi0 curMq w : BitVec 32)
    (hop : w.extractLsb' 0 7 = opMiscMem) (hf3 : w.extractLsb' 12 3 = 0#3) :
    let out := decodePipe2 dec0 pcpi0 curMq w
    out.dec.flow.instr_fence = 1#1 ∧
    instrTrapLive out.dec = 0#1 := by
  intro out
  have hp := decodePipe2_word32 dec0 pcpi0 curMq w (op_low2_32 hop rfl)
  dsimp only at hp
  rcases hp with ⟨_, _, _, _, _, _, _, hFl, hMem, hAi, hAr, _, _, _, _, _, _, _, _⟩
  simp only [hop, hf3] at hFl hMem hAi hAr
  exact ⟨by rw [hFl]; rfl, by rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]; rfl⟩

/-! ## 6. RV32M Multiply Subset (PCPI Dispatch) & Trapping Encodings -/

/-- All 4 RV32M multiply instructions (`MUL`, `MULH`, `MULHSU`, `MULHU`): decoded with
`instrTrap = 1`, `instr_ecall_ebreak = 0`, `pcpi_insn = word`, and accepted by
`PicoFastMul.decodeMulKind`. -/
theorem decode_rv32m_mul (dec0 : PicoDecState) (pcpi0 curMq : BitVec 32)
    (rs2 rs1 : BitVec 5) (f3 : BitVec 3) (rd : BitVec 5)
    (hf3 : f3 = 0#3 ∨ f3 = 1#3 ∨ f3 = 2#3 ∨ f3 = 3#3) :
    let w := encR 1#7 rs2 rs1 f3 rd opReg
    let out := decodePipe2 dec0 pcpi0 curMq w
    instrTrapLive out.dec = 1#1 ∧
    out.dec.flow.instr_ecall_ebreak = 0#1 ∧
    out.pcpi_insn = w ∧
    out.dec.decoded_rd = rd ∧
    out.dec.decoded_rs1 = rs1 ∧
    out.dec.decoded_rs2 = rs2 ∧
    PicoFastMul.decodeMulKind out.pcpi_insn =
      some (if f3 == 0#3 then .mul else if f3 == 1#3 then .mulh
            else if f3 == 2#3 then .mulhsu else .mulhu) := by
  intro w out
  have ⟨hop, hrd, hF3, hrs1, hrs2, hF7⟩ :
      w.extractLsb' 0 7 = opReg ∧ w.extractLsb' 7 5 = rd ∧ w.extractLsb' 12 3 = f3 ∧
      w.extractLsb' 15 5 = rs1 ∧ w.extractLsb' 20 5 = rs2 ∧ w.extractLsb' 25 7 = 1#7 :=
    encR_fields 1#7 rs2 rs1 f3 rd opReg
  have hp := decodePipe2_word32 dec0 pcpi0 curMq w (op_low2_32 hop rfl)
  dsimp only [w] at hp
  rcases hp with ⟨hPcpi, hRd, hRs1, hRs2, _, _, _, hFl, hMem, hAi, hAr, _, _, _, _, _, _, _, _⟩
  simp only [hop, hrd, hF3, hrs1, hrs2, hF7] at hRd hRs1 hRs2 hFl hMem hAi hAr
  refine ⟨by rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]
             rcases hf3 with rfl | rfl | rfl | rfl <;> rfl,
    by rw [hFl]; rfl, hPcpi, hRd, hRs1, hRs2, ?_⟩
  rw [hPcpi]; unfold PicoFastMul.decodeMulKind PicoFastMul.isPcpiMulOpcode
  simp only [hop, hF7, hF3]
  rcases hf3 with rfl | rfl | rfl | rfl <;> rfl

/-- `ECALL` (`0x00000073`): traps immediately (`instrTrap = 1`, `instr_ecall_ebreak = 1`). -/
theorem decode_ecall_traps (dec0 : PicoDecState) (pcpi0 curMq : BitVec 32) :
    let out := decodePipe2 dec0 pcpi0 curMq 0x00000073#32
    instrTrapLive out.dec = 1#1 ∧ out.dec.flow.instr_ecall_ebreak = 1#1 := by
  intro out
  have hp := decodePipe2_word32 dec0 pcpi0 curMq 0x00000073#32 rfl
  rcases hp with ⟨_, _, _, _, _, _, _, hFl, hMem, hAi, hAr, _, _, _, _, _, _, _, _⟩
  exact ⟨by rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]; rfl, by rw [hFl]; rfl⟩

/-- `EBREAK` (`0x00100073`): traps immediately (`instrTrap = 1`, `instr_ecall_ebreak = 1`). -/
theorem decode_ebreak_traps (dec0 : PicoDecState) (pcpi0 curMq : BitVec 32) :
    let out := decodePipe2 dec0 pcpi0 curMq 0x00100073#32
    instrTrapLive out.dec = 1#1 ∧ out.dec.flow.instr_ecall_ebreak = 1#1 := by
  intro out
  have hp := decodePipe2_word32 dec0 pcpi0 curMq 0x00100073#32 rfl
  rcases hp with ⟨_, _, _, _, _, _, _, hFl, hMem, hAi, hAr, _, _, _, _, _, _, _, _⟩
  exact ⟨by rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]; rfl, by rw [hFl]; rfl⟩

/-- `C.EBREAK` (`0x9002`, with arbitrary upper 16 bits): traps immediately
(`instrTrap = 1`, `instr_ecall_ebreak = 1`, `compressed_instr = 1`). -/
theorem decode_cebreak_traps (dec0 : PicoDecState) (pcpi0 curMq : BitVec 32) (hi : BitVec 16) :
    let out := decodePipe2 dec0 pcpi0 curMq (hi ++ 0x9002#16)
    instrTrapLive out.dec = 1#1 ∧
    out.dec.flow.instr_ecall_ebreak = 1#1 ∧
    out.dec.compressed_instr = 1#1 := by
  intro out
  have hlo : (hi ++ 0x9002#16).extractLsb' 0 16 = 0x9002#16 := by
    rw [bv_extract_append_lo _ _ (by decide), bv_extract_self]
  have hex : ∀ s len, s + len ≤ 16 →
      (hi ++ 0x9002#16).extractLsb' s len = (0x9002#16).extractLsb' s len := by
    intro s len h
    have := bv_extract_extract (hi ++ 0x9002#16) (s1 := 0) (len1 := 16) (s2 := s) (len2 := len) h
    rw [hlo, Nat.zero_add] at this; exact this.symm
  have hq   := hex 0 2 (by decide)
  have hf3  := hex 13 3 (by decide)
  have hb12 := hex 12 1 (by decide)
  have hrd  := hex 7 5 (by decide)
  have hrs2 := hex 2 5 (by decide)
  have hop  := hex 0 7 (by decide)
  have hb11 := hex 11 1 (by decide)
  have h102 := hex 10 2 (by decide)
  have h103 := hex 10 3 (by decide)
  have h58  := hex 5 8 (by decide)
  have hExp : expandRvcMemLive curMq (hi ++ 0x9002#16) 1#1 1#1 1#1 = hi ++ 0x9002#16 := by
    unfold expandRvcMemLive evalQFns Decode.expandRvcMemFn Decode.expandRvcMem
    dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
      QPath.get, QType.structGetAt, ExpandRvcMemIn.toQ]
    simp only [hq, hf3, hb12, hrd, hrs2, bv1_ofBool_not, bv1_ofBool_and, bv1_ofBool_ite]
    rfl
  have hS1 : (decodeStage1Live (hi ++ 0x9002#16)).compressed_instr = 1#1 ∧
      (decodeStage1Live (hi ++ 0x9002#16)).instr_lui = 0#1 ∧
      (decodeStage1Live (hi ++ 0x9002#16)).instr_auipc = 0#1 ∧
      (decodeStage1Live (hi ++ 0x9002#16)).instr_jal = 0#1 ∧
      (decodeStage1Live (hi ++ 0x9002#16)).instr_jalr = 0#1 ∧
      (decodeStage1Live (hi ++ 0x9002#16)).is_beq_bne_blt_bge_bltu_bgeu = 0#1 ∧
      (decodeStage1Live (hi ++ 0x9002#16)).is_lb_lh_lw_lbu_lhu = 0#1 ∧
      (decodeStage1Live (hi ++ 0x9002#16)).is_sb_sh_sw = 0#1 ∧
      (decodeStage1Live (hi ++ 0x9002#16)).is_alu_reg_imm = 0#1 ∧
      (decodeStage1Live (hi ++ 0x9002#16)).is_alu_reg_reg = 0#1 := by
    unfold decodeStage1Live evalQFns Decode.decodeStage1Fn Decode.decodeStage1
    dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
      QPath.get, QType.structGetAt, QPath.upd, QType.structUpdAt, DecodeStage1Out.ofQ]
    simp only [hq, hf3, hb12, hrd, hrs2, hb11, h102, h103, h58]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hp := decodePipe2_eq dec0 pcpi0 curMq (hi ++ 0x9002#16)
  dsimp only at hp
  rw [hExp, decodeStage2Live_eq] at hp
  dsimp only [mkStage1Dec] at hp
  rcases hS1 with ⟨hC, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  rcases hp with ⟨_, _, _, _, _, _, _, _, hCmp, hFl, hMem, hAi, hAr, _, _, _, _, _, _, _, _⟩
  simp only [hC, h1, h2, h3, h4, h5, h6, h7, h8, h9, hlo, hop] at hCmp hFl hMem hAi hAr
  exact ⟨by rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]; rfl, by rw [hFl]; rfl, hCmp⟩

/-- RV32M divide/remainder (`DIV`, `DIVU`, `REM`, `REMU`) are unimplemented (`ENABLE_DIV = 0`):
decoded with `instrTrap = 1`, `instr_ecall_ebreak = 0`, and rejected by `PicoFastMul.decodeMulKind`,
so they time out to `cpu_state_trap`. -/
theorem decode_rv32m_div_traps (dec0 : PicoDecState) (pcpi0 curMq : BitVec 32)
    (rs2 rs1 : BitVec 5) (f3 : BitVec 3) (rd : BitVec 5)
    (hf3 : f3 = 4#3 ∨ f3 = 5#3 ∨ f3 = 6#3 ∨ f3 = 7#3) :
    let w := encR 1#7 rs2 rs1 f3 rd opReg
    let out := decodePipe2 dec0 pcpi0 curMq w
    instrTrapLive out.dec = 1#1 ∧
    out.dec.flow.instr_ecall_ebreak = 0#1 ∧
    PicoFastMul.decodeMulKind out.pcpi_insn = none := by
  intro w out
  have ⟨hop, _, hF3, _, _, hF7⟩ :
      w.extractLsb' 0 7 = opReg ∧ w.extractLsb' 7 5 = rd ∧ w.extractLsb' 12 3 = f3 ∧
      w.extractLsb' 15 5 = rs1 ∧ w.extractLsb' 20 5 = rs2 ∧ w.extractLsb' 25 7 = 1#7 :=
    encR_fields 1#7 rs2 rs1 f3 rd opReg
  have hp := decodePipe2_word32 dec0 pcpi0 curMq w (op_low2_32 hop rfl)
  dsimp only [w] at hp
  rcases hp with ⟨hPcpi, _, _, _, _, _, _, hFl, hMem, hAi, hAr, _, _, _, _, _, _, _, _⟩
  simp only [hop, hF3, hF7] at hFl hMem hAi hAr
  refine ⟨by rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]
             rcases hf3 with rfl | rfl | rfl | rfl <;> rfl,
    by rw [hFl]; rfl, ?_⟩
  rw [hPcpi]; unfold PicoFastMul.decodeMulKind PicoFastMul.isPcpiMulOpcode
  simp only [hop, hF7, hF3]
  rcases hf3 with rfl | rfl | rfl | rfl <;> rfl

/-- Any 32-bit word (`w[1:0] = 3#2`) whose major opcode is outside the 10 BIO-supported opcodes
sets `instrTrap = 1` and is rejected by `PicoFastMul.decodeMulKind`. -/
theorem decode_unsupported_opcode_traps (dec0 : PicoDecState) (pcpi0 curMq w : BitVec 32)
    (h32 : w.extractLsb' 0 2 = 3#2)
    (hLui : w.extractLsb' 0 7 ≠ opLui) (hAui : w.extractLsb' 0 7 ≠ opAuipc)
    (hJal : w.extractLsb' 0 7 ≠ opJal) (hJalr : w.extractLsb' 0 7 ≠ opJalr)
    (hBr  : w.extractLsb' 0 7 ≠ opBranch) (hLd : w.extractLsb' 0 7 ≠ opLoad)
    (hSt  : w.extractLsb' 0 7 ≠ opStore) (hAi : w.extractLsb' 0 7 ≠ opImm)
    (hAr  : w.extractLsb' 0 7 ≠ opReg) (hMm : w.extractLsb' 0 7 ≠ opMiscMem) :
    let out := decodePipe2 dec0 pcpi0 curMq w
    instrTrapLive out.dec = 1#1 ∧
    PicoFastMul.decodeMulKind out.pcpi_insn = none := by
  intro out
  have hp := decodePipe2_word32 dec0 pcpi0 curMq w h32
  rcases hp with ⟨hPcpi, _, _, _, _, _, _, hFl, hMem, hImmF, hRegF, _, _, _, _, _, _, _, _⟩
  have hbLui  : (w.extractLsb' 0 7 == 0x37#7) = false := beq_false_of_ne hLui
  have hbAui  : (w.extractLsb' 0 7 == 0x17#7) = false := beq_false_of_ne hAui
  have hbJal  : (w.extractLsb' 0 7 == 0x6f#7) = false := beq_false_of_ne hJal
  have hbJalr : (w.extractLsb' 0 7 == 0x67#7) = false := beq_false_of_ne hJalr
  have hbBr   : (w.extractLsb' 0 7 == 0x63#7) = false := beq_false_of_ne hBr
  have hbLd   : (w.extractLsb' 0 7 == 0x03#7) = false := beq_false_of_ne hLd
  have hbSt   : (w.extractLsb' 0 7 == 0x23#7) = false := beq_false_of_ne hSt
  have hbAi   : (w.extractLsb' 0 7 == 0x13#7) = false := beq_false_of_ne hAi
  have hbAr   : (w.extractLsb' 0 7 == 0x33#7) = false := beq_false_of_ne hAr
  have hbMm   : (w.extractLsb' 0 7 == 0x0f#7) = false := beq_false_of_ne hMm
  simp only [hbLui, hbAui, hbJal, hbJalr, hbBr, hbLd, hbSt, hbAi, hbAr,
    hbMm] at hFl hMem hImmF hRegF
  refine ⟨by rw [instrTrapLive_eq, hFl, hMem, hImmF, hRegF]; rfl, ?_⟩
  rw [hPcpi]; unfold PicoFastMul.decodeMulKind PicoFastMul.isPcpiMulOpcode
  simp only [hbAr]; rfl

/-! ## 7. Bridge to `Kraken.RISCV.decode32 .RV32` -/

/-- BIO core execution dispatch classification for a decoded 32-bit `Kraken.RISCV.Instr`. -/
inductive BioCoreDispatch where
  | nativeRv32I
  | pcpiMul (k : MulKind)
  | trapEcallEbreak
  | trapUnsupported
  deriving DecidableEq, Repr

/-- Classify a `Kraken.RISCV.Operation` into its BIO PicoRV32 dispatch category. -/
@[expose] def classifyKrakenOp : Kraken.RISCV.Operation → BioCoreDispatch
  | .LUI _ _ | .AUIPC _ _ | .JAL _ _ | .JALR _ _ _
  | .BEQ _ _ _ | .BNE _ _ _ | .BLT _ _ _ | .BGE _ _ _ | .BLTU _ _ _ | .BGEU _ _ _
  | .LB _ _ | .LH _ _ | .LW _ _ | .LBU _ _ | .LHU _ _
  | .SB _ _ | .SH _ _ | .SW _ _
  | .ADDI _ _ _ | .SLTI _ _ _ | .SLTIU _ _ _ | .XORI _ _ _ | .ORI _ _ _ | .ANDI _ _ _
  | .SLLI _ _ _ | .SRLI _ _ _ | .SRAI _ _ _
  | .ADD _ _ _ | .SUB _ _ _ | .SLL _ _ _ | .SLT _ _ _ | .SLTU _ _ _
  | .XOR _ _ _ | .SRL _ _ _ | .SRA _ _ _ | .OR _ _ _ | .AND _ _ _
  | .FENCE _ _ => .nativeRv32I
  | .MUL _ _ _ => .pcpiMul .mul
  | .MULH _ _ _ => .pcpiMul .mulh
  | .MULHSU _ _ _ => .pcpiMul .mulhsu
  | .MULHU _ _ _ => .pcpiMul .mulhu
  | .ECALL | .EBREAK => .trapEcallEbreak
  | _ => .trapUnsupported

/-- Immediate extraction agreement between PicoRV32 stage-1/2 and `Kraken.RISCV.rvImm*`
(projected to 32 bits). -/
theorem pico_imm_agrees_kraken (w : BitVec 32) :
    (w.extractLsb' 20 12).signExtend 32 = (Kraken.RISCV.rvImmI w).toBitVec.setWidth 32 ∧
    (w.extractLsb' 25 7 ++ w.extractLsb' 7 5).signExtend 32 =
      (Kraken.RISCV.rvImmS w).toBitVec.setWidth 32 ∧
    (w.extractLsb' 31 1 ++ (w.extractLsb' 7 1 ++ (w.extractLsb' 25 6 ++
      (w.extractLsb' 8 4 ++ 0#1)))).signExtend 32 =
      (Kraken.RISCV.rvImmB w).toBitVec.setWidth 32 ∧
    ((w.extractLsb' 31 1 ++ (w.extractLsb' 12 8 ++
      (w.extractLsb' 20 1 ++ w.extractLsb' 21 10))).signExtend 31 ++ 0#1) =
      (Kraken.RISCV.rvImmJ w).toBitVec.setWidth 32 := by
  simp only [Kraken.RISCV.rvImmI, Kraken.RISCV.rvImmS, Kraken.RISCV.rvImmB, Kraken.RISCV.rvImmJ,
    Int64.toBitVec_ofBitVec, bv_sext_64_setWidth_32]
  refine ⟨trivial, trivial, trivial, ?_⟩
  have hApp : (w.extractLsb' 31 1 ++ (w.extractLsb' 12 8 ++
      (w.extractLsb' 20 1 ++ w.extractLsb' 21 10))) ++ 0#1 =
      w.extractLsb' 31 1 ++ (w.extractLsb' 12 8 ++
      (w.extractLsb' 20 1 ++ (w.extractLsb' 21 10 ++ 0#1))) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hc : i = 0 ∨ (1 ≤ i ∧ i < 11) ∨ i = 11 ∨ (12 ≤ i ∧ i < 20) ∨ i = 20 := by omega
    rcases hc with rfl | ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩ | rfl
    · simp only [BitVec.getLsbD_append]; rfl
    · simp only [BitVec.getLsbD_append, show ¬(i < 1) by omega, show i < 11 by omega,
        show i < 12 by omega, show i < 20 by omega, show i - 1 < 10 by omega,
        show i - 1 < 11 by omega, show i - 1 < 19 by omega, ↓reduceIte]
    · simp only [BitVec.getLsbD_append]; rfl
    · simp only [BitVec.getLsbD_append, show ¬(i < 1) by omega, show ¬(i < 12) by omega,
        show i < 20 by omega, show ¬(i - 1 < 11) by omega, show i - 1 < 19 by omega,
        ↓reduceIte, show i - 1 - 11 = i - 12 by omega]
    · simp only [BitVec.getLsbD_append]; rfl
  rw [bv_sext_31_append_zero, hApp]

private theorem classifyKrakenOp_decodeAmo (w : BitVec 32) (instr : Kraken.RISCV.Instr)
    (h : Kraken.RISCV.decodeAmo w = some instr) :
    classifyKrakenOp instr.op = .trapUnsupported := by
  unfold Kraken.RISCV.decodeAmo Kraken.RISCV.rvFunct3 at h
  dsimp only at h
  by_cases hf3 : (w.extractLsb' 12 3 == 2#3) = true
  · simp only [hf3, ↓reduceIte] at h
    by_cases h2 : (w.extractLsb' 27 5 == 2#5) = true
    · simp only [h2, ↓reduceIte] at h
      by_cases hrs2 : (rvRs2 w == 0#5) = true
      · simp only [hrs2, ↓reduceIte, Option.some.injEq] at h; subst h; rfl
      · simp [hrs2] at h
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h3 : (w.extractLsb' 27 5 == 3#5) = true
      · simp only [h3, ↓reduceIte, Option.some.injEq] at h; subst h; rfl
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h1 : (w.extractLsb' 27 5 == 1#5) = true
        · simp only [h1, ↓reduceIte, Option.some.injEq] at h; subst h; rfl
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
          by_cases h0 : (w.extractLsb' 27 5 == 0#5) = true
          · simp only [h0, ↓reduceIte, Option.some.injEq] at h; subst h; rfl
          · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
            by_cases h4 : (w.extractLsb' 27 5 == 4#5) = true
            · simp only [h4, ↓reduceIte, Option.some.injEq] at h; subst h; rfl
            · simp only [h4, Bool.false_eq_true, ↓reduceIte] at h
              by_cases h12 : (w.extractLsb' 27 5 == 12#5) = true
              · simp only [h12, ↓reduceIte, Option.some.injEq] at h; subst h; rfl
              · simp only [h12, Bool.false_eq_true, ↓reduceIte] at h
                by_cases h8 : (w.extractLsb' 27 5 == 8#5) = true
                · simp only [h8, ↓reduceIte, Option.some.injEq] at h; subst h; rfl
                · simp only [h8, Bool.false_eq_true, ↓reduceIte] at h
                  by_cases h16 : (w.extractLsb' 27 5 == 16#5) = true
                  · simp only [h16, ↓reduceIte, Option.some.injEq] at h; subst h; rfl
                  · simp only [h16, Bool.false_eq_true, ↓reduceIte] at h
                    by_cases h20 : (w.extractLsb' 27 5 == 20#5) = true
                    · simp only [h20, ↓reduceIte, Option.some.injEq] at h; subst h; rfl
                    · simp only [h20, Bool.false_eq_true, ↓reduceIte] at h
                      by_cases h24 : (w.extractLsb' 27 5 == 24#5) = true
                      · simp only [h24, ↓reduceIte, Option.some.injEq] at h; subst h; rfl
                      · simp only [h24, Bool.false_eq_true, ↓reduceIte] at h
                        by_cases h28 : (w.extractLsb' 27 5 == 28#5) = true
                        · simp only [h28, ↓reduceIte, Option.some.injEq] at h; subst h; rfl
                        · simp [h28] at h
  · simp [hf3] at h

private abbrev krakenAgreesGoal (out : StepDecodeOut) (op : Kraken.RISCV.Operation) : Prop :=
  match classifyKrakenOp op with
  | .nativeRv32I => instrTrapLive out.dec = 0#1
  | .pcpiMul k =>
      instrTrapLive out.dec = 1#1 ∧ out.dec.flow.instr_ecall_ebreak = 0#1 ∧
      PicoFastMul.decodeMulKind out.pcpi_insn = some k
  | .trapEcallEbreak =>
      instrTrapLive out.dec = 1#1 ∧ out.dec.flow.instr_ecall_ebreak = 1#1
  | .trapUnsupported =>
      instrTrapLive out.dec = 1#1 ∧ out.dec.flow.instr_ecall_ebreak = 0#1 ∧
      PicoFastMul.decodeMulKind out.pcpi_insn = none

private theorem kraken_agrees_branch (dec0 : PicoDecState) (pcpi0 curMq w : BitVec 32)
    (instr : Kraken.RISCV.Instr) (hop : w.extractLsb' 0 7 = opBranch)
    (hDec : Kraken.RISCV.decodeBranch w = some instr) :
    krakenAgreesGoal (decodePipe2 dec0 pcpi0 curMq w) instr.op := by
  have hp := decodePipe2_word32 dec0 pcpi0 curMq w (op_low2_32 hop rfl)
  rcases hp with ⟨_, _, _, _, _, _, _, hFl, hMem, hAi, hAr, _, _, _, _, _, _, _, _⟩
  unfold Kraken.RISCV.decodeBranch Kraken.RISCV.rvFunct3 at hDec; dsimp only at hDec
  rcases bv3_cases (w.extractLsb' 12 3) with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0
  · rw [h0] at hDec; cases hDec
    dsimp only [krakenAgreesGoal, classifyKrakenOp]
    rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]; simp only [hop, h0]; rfl
  · rw [h0] at hDec; cases hDec
    dsimp only [krakenAgreesGoal, classifyKrakenOp]
    rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]; simp only [hop, h0]; rfl
  · rw [h0] at hDec; cases hDec
  · rw [h0] at hDec; cases hDec
  · rw [h0] at hDec; cases hDec
    dsimp only [krakenAgreesGoal, classifyKrakenOp]
    rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]; simp only [hop, h0]; rfl
  · rw [h0] at hDec; cases hDec
    dsimp only [krakenAgreesGoal, classifyKrakenOp]
    rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]; simp only [hop, h0]; rfl
  · rw [h0] at hDec; cases hDec
    dsimp only [krakenAgreesGoal, classifyKrakenOp]
    rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]; simp only [hop, h0]; rfl
  · rw [h0] at hDec; cases hDec
    dsimp only [krakenAgreesGoal, classifyKrakenOp]
    rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]; simp only [hop, h0]; rfl

private theorem kraken_agrees_load (dec0 : PicoDecState) (pcpi0 curMq w : BitVec 32)
    (instr : Kraken.RISCV.Instr) (hop : w.extractLsb' 0 7 = opLoad)
    (hDec : Kraken.RISCV.decodeLoad .RV32 w = some instr) :
    krakenAgreesGoal (decodePipe2 dec0 pcpi0 curMq w) instr.op := by
  have hp := decodePipe2_word32 dec0 pcpi0 curMq w (op_low2_32 hop rfl)
  rcases hp with ⟨_, _, _, _, _, _, _, hFl, hMem, hAi, hAr, _, _, _, _, _, _, _, _⟩
  unfold Kraken.RISCV.decodeLoad Kraken.RISCV.rvFunct3 at hDec; dsimp only at hDec
  rcases bv3_cases (w.extractLsb' 12 3) with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0
  · rw [h0] at hDec; cases hDec
    dsimp only [krakenAgreesGoal, classifyKrakenOp]
    rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]; simp only [hop, h0]; rfl
  · rw [h0] at hDec; cases hDec
    dsimp only [krakenAgreesGoal, classifyKrakenOp]
    rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]; simp only [hop, h0]; rfl
  · rw [h0] at hDec; cases hDec
    dsimp only [krakenAgreesGoal, classifyKrakenOp]
    rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]; simp only [hop, h0]; rfl
  · rw [h0] at hDec; cases hDec
  · rw [h0] at hDec; cases hDec
    dsimp only [krakenAgreesGoal, classifyKrakenOp]
    rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]; simp only [hop, h0]; rfl
  · rw [h0] at hDec; cases hDec
    dsimp only [krakenAgreesGoal, classifyKrakenOp]
    rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]; simp only [hop, h0]; rfl
  · rw [h0] at hDec; cases hDec
  · rw [h0] at hDec; cases hDec

private theorem kraken_agrees_store (dec0 : PicoDecState) (pcpi0 curMq w : BitVec 32)
    (instr : Kraken.RISCV.Instr) (hop : w.extractLsb' 0 7 = opStore)
    (hDec : Kraken.RISCV.decodeStore .RV32 w = some instr) :
    krakenAgreesGoal (decodePipe2 dec0 pcpi0 curMq w) instr.op := by
  have hp := decodePipe2_word32 dec0 pcpi0 curMq w (op_low2_32 hop rfl)
  rcases hp with ⟨_, _, _, _, _, _, _, hFl, hMem, hAi, hAr, _, _, _, _, _, _, _, _⟩
  unfold Kraken.RISCV.decodeStore Kraken.RISCV.rvFunct3 at hDec; dsimp only at hDec
  rcases bv3_cases (w.extractLsb' 12 3) with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0
  · rw [h0] at hDec; cases hDec
    dsimp only [krakenAgreesGoal, classifyKrakenOp]
    rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]; simp only [hop, h0]; rfl
  · rw [h0] at hDec; cases hDec
    dsimp only [krakenAgreesGoal, classifyKrakenOp]
    rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]; simp only [hop, h0]; rfl
  · rw [h0] at hDec; cases hDec
    dsimp only [krakenAgreesGoal, classifyKrakenOp]
    rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]; simp only [hop, h0]; rfl
  · rw [h0] at hDec; cases hDec
  · rw [h0] at hDec; cases hDec
  · rw [h0] at hDec; cases hDec
  · rw [h0] at hDec; cases hDec
  · rw [h0] at hDec; cases hDec

private theorem kraken_agrees_opImm (dec0 : PicoDecState) (pcpi0 curMq w : BitVec 32)
    (instr : Kraken.RISCV.Instr) (hop : w.extractLsb' 0 7 = opImm)
    (hDec : Kraken.RISCV.decodeOpImm .RV32 w = some instr) :
    krakenAgreesGoal (decodePipe2 dec0 pcpi0 curMq w) instr.op := by
  have hp := decodePipe2_word32 dec0 pcpi0 curMq w (op_low2_32 hop rfl)
  rcases hp with ⟨_, _, _, _, _, _, _, hFl, hMem, hAi, hAr, _, _, _, _, _, _, _, _⟩
  unfold Kraken.RISCV.decodeOpImm Kraken.RISCV.rvFunct3 Kraken.RISCV.rvFunct7 at hDec
  dsimp only at hDec
  rcases bv3_cases (w.extractLsb' 12 3) with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0
  · rw [h0] at hDec; cases hDec
    dsimp only [krakenAgreesGoal, classifyKrakenOp]
    rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]; simp only [hop, h0]; rfl
  · rw [h0] at hDec
    by_cases hf7 : (w.extractLsb' 25 7 == 0#7) = true
    · have hf7' : w.extractLsb' 25 7 = 0#7 := eq_of_beq hf7
      rw [hf7'] at hDec; cases hDec
      dsimp only [krakenAgreesGoal, classifyKrakenOp]
      rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]; simp only [hop, h0, hf7']; rfl
    · have hf7f : (w.extractLsb' 25 7 == 0#7) = false := Bool.eq_false_iff.mpr hf7
      simp only [hf7f] at hDec; cases hDec
  · rw [h0] at hDec; cases hDec
    dsimp only [krakenAgreesGoal, classifyKrakenOp]
    rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]; simp only [hop, h0]; rfl
  · rw [h0] at hDec; cases hDec
    dsimp only [krakenAgreesGoal, classifyKrakenOp]
    rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]; simp only [hop, h0]; rfl
  · rw [h0] at hDec; cases hDec
    dsimp only [krakenAgreesGoal, classifyKrakenOp]
    rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]; simp only [hop, h0]; rfl
  · rw [h0] at hDec
    by_cases hf7 : (w.extractLsb' 25 7 == 0#7) = true
    · have hf7' : w.extractLsb' 25 7 = 0#7 := eq_of_beq hf7
      rw [hf7'] at hDec; cases hDec
      dsimp only [krakenAgreesGoal, classifyKrakenOp]
      rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]; simp only [hop, h0, hf7']; rfl
    · have hf7f : (w.extractLsb' 25 7 == 0#7) = false := Bool.eq_false_iff.mpr hf7
      by_cases hf7s : (w.extractLsb' 25 7 == 0x20#7) = true
      · have hf7' : w.extractLsb' 25 7 = 0x20#7 := eq_of_beq hf7s
        rw [hf7'] at hDec; cases hDec
        dsimp only [krakenAgreesGoal, classifyKrakenOp]
        rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]; simp only [hop, h0, hf7']; rfl
      · have hf7sf : (w.extractLsb' 25 7 == 0x20#7) = false := Bool.eq_false_iff.mpr hf7s
        simp only [hf7f, hf7sf] at hDec; cases hDec
  · rw [h0] at hDec; cases hDec
    dsimp only [krakenAgreesGoal, classifyKrakenOp]
    rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]; simp only [hop, h0]; rfl
  · rw [h0] at hDec; cases hDec
    dsimp only [krakenAgreesGoal, classifyKrakenOp]
    rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]; simp only [hop, h0]; rfl

private theorem kraken_agrees_opReg (dec0 : PicoDecState) (pcpi0 curMq w : BitVec 32)
    (instr : Kraken.RISCV.Instr) (hop : w.extractLsb' 0 7 = opReg)
    (hDec : Kraken.RISCV.decodeOpReg w = some instr) :
    krakenAgreesGoal (decodePipe2 dec0 pcpi0 curMq w) instr.op := by
  have hp := decodePipe2_word32 dec0 pcpi0 curMq w (op_low2_32 hop rfl)
  rcases hp with ⟨hPcpi, _, _, _, _, _, _, hFl, hMem, hAi, hAr, _, _, _, _, _, _, _, _⟩
  unfold Kraken.RISCV.decodeOpReg Kraken.RISCV.rvFunct3 Kraken.RISCV.rvFunct7 at hDec
  dsimp only at hDec
  by_cases hf7 : (w.extractLsb' 25 7 == 0#7) = true
  · simp only [hf7, ↓reduceIte] at hDec
    have hf7' : w.extractLsb' 25 7 = 0#7 := eq_of_beq hf7
    rcases bv3_cases (w.extractLsb' 12 3) with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 <;>
      (rw [h0] at hDec; cases hDec; dsimp only [krakenAgreesGoal, classifyKrakenOp]
       rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]; simp only [hop, hf7', h0]; rfl)
  · simp only [hf7, Bool.false_eq_true, ↓reduceIte] at hDec
    by_cases hf7s : (w.extractLsb' 25 7 == 0x20#7) = true
    · simp only [hf7s, ↓reduceIte] at hDec
      have hf7' : w.extractLsb' 25 7 = 0x20#7 := eq_of_beq hf7s
      rcases bv3_cases (w.extractLsb' 12 3) with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0
      · rw [h0] at hDec; cases hDec
        dsimp only [krakenAgreesGoal, classifyKrakenOp]
        rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]; simp only [hop, hf7', h0]; rfl
      · rw [h0] at hDec; cases hDec
      · rw [h0] at hDec; cases hDec
      · rw [h0] at hDec; cases hDec
      · rw [h0] at hDec; cases hDec
      · rw [h0] at hDec; cases hDec
        dsimp only [krakenAgreesGoal, classifyKrakenOp]
        rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]; simp only [hop, hf7', h0]; rfl
      · rw [h0] at hDec; cases hDec
      · rw [h0] at hDec; cases hDec
    · simp only [hf7s, Bool.false_eq_true, ↓reduceIte] at hDec
      by_cases hf7m : (w.extractLsb' 25 7 == 1#7) = true
      · simp only [hf7m, ↓reduceIte] at hDec
        have hf7' : w.extractLsb' 25 7 = 1#7 := eq_of_beq hf7m
        rcases bv3_cases (w.extractLsb' 12 3) with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 <;>
          (rw [h0] at hDec; cases hDec; dsimp only [krakenAgreesGoal, classifyKrakenOp]
           exact ⟨by rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]; simp only [hop, hf7', h0]; rfl,
             by rw [hFl]; simp only [hop]; rfl,
             by rw [hPcpi]; unfold PicoFastMul.decodeMulKind PicoFastMul.isPcpiMulOpcode
                simp only [hop, hf7', h0]; rfl⟩)
      · simp only [hf7m, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hDec

private theorem kraken_agrees_miscMem (dec0 : PicoDecState) (pcpi0 curMq w : BitVec 32)
    (instr : Kraken.RISCV.Instr) (hop : w.extractLsb' 0 7 = opMiscMem)
    (hDec : Kraken.RISCV.decodeMiscMem w = some instr) :
    krakenAgreesGoal (decodePipe2 dec0 pcpi0 curMq w) instr.op := by
  have hp := decodePipe2_word32 dec0 pcpi0 curMq w (op_low2_32 hop rfl)
  rcases hp with ⟨hPcpi, _, _, _, _, _, _, hFl, hMem, hAi, hAr, _, _, _, _, _, _, _, _⟩
  unfold Kraken.RISCV.decodeMiscMem Kraken.RISCV.rvFunct3 at hDec; dsimp only at hDec
  by_cases hf0 : (w.extractLsb' 12 3 == 0#3) = true
  · simp only [hf0, ↓reduceIte, Option.some.injEq] at hDec; subst hDec
    have h0 : w.extractLsb' 12 3 = 0#3 := eq_of_beq hf0
    dsimp only [krakenAgreesGoal, classifyKrakenOp]
    rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]; simp only [hop, h0]; rfl
  · simp only [hf0, Bool.false_eq_true, ↓reduceIte] at hDec
    by_cases hf1 : (w.extractLsb' 12 3 == 1#3) = true
    · simp only [hf1, ↓reduceIte, Option.some.injEq] at hDec; subst hDec
      have h1 : w.extractLsb' 12 3 = 1#3 := eq_of_beq hf1
      dsimp only [krakenAgreesGoal, classifyKrakenOp]
      exact ⟨by rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]; simp only [hop, h1]; rfl,
        by rw [hFl]; simp only [hop]; rfl,
        by rw [hPcpi]; unfold PicoFastMul.decodeMulKind PicoFastMul.isPcpiMulOpcode
           simp only [hop]; rfl⟩
    · simp only [hf1, Bool.false_eq_true, ↓reduceIte] at hDec
      by_cases hcf : (w == 0x0000500f#32) = true
      · simp only [hcf, ↓reduceIte, Option.some.injEq] at hDec; subst hDec
        have hw : w = 0x0000500f#32 := eq_of_beq hcf; subst hw
        dsimp only [krakenAgreesGoal, classifyKrakenOp]
        exact ⟨by rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]; rfl,
          by rw [hFl]; rfl, by rw [hPcpi]; rfl⟩
      · simp only [hcf, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hDec

private theorem kraken_agrees_system (dec0 : PicoDecState) (pcpi0 curMq w : BitVec 32)
    (instr : Kraken.RISCV.Instr) (hop : w.extractLsb' 0 7 = opSystem)
    (hDec : Kraken.RISCV.decodeSystem w = some instr) :
    krakenAgreesGoal (decodePipe2 dec0 pcpi0 curMq w) instr.op := by
  have hp := decodePipe2_word32 dec0 pcpi0 curMq w (op_low2_32 hop rfl)
  rcases hp with ⟨hPcpi, _, _, _, _, _, _, hFl, hMem, hAi, hAr, _, _, _, _, _, _, _, _⟩
  unfold Kraken.RISCV.decodeSystem Kraken.RISCV.rvFunct3 at hDec; dsimp only at hDec
  by_cases hf0 : (w.extractLsb' 12 3 == 0#3) = true
  · simp only [hf0, ↓reduceIte] at hDec
    by_cases hec : (w == 0x00000073#32) = true
    · simp only [hec, ↓reduceIte, Option.some.injEq] at hDec; subst hDec
      have hw : w = 0x00000073#32 := eq_of_beq hec; subst hw
      exact decode_ecall_traps dec0 pcpi0 curMq
    · simp only [hec, Bool.false_eq_true, ↓reduceIte] at hDec
      by_cases heb : (w == 0x00100073#32) = true
      · simp only [heb, ↓reduceIte, Option.some.injEq] at hDec; subst hDec
        have hw : w = 0x00100073#32 := eq_of_beq heb; subst hw
        exact decode_ebreak_traps dec0 pcpi0 curMq
      · simp only [heb, Bool.false_eq_true, ↓reduceIte] at hDec
        by_cases hmr : (w == 0x30200073#32) = true
        · simp only [hmr, ↓reduceIte, Option.some.injEq] at hDec; subst hDec
          have hw : w = 0x30200073#32 := eq_of_beq hmr; subst hw
          dsimp only [krakenAgreesGoal, classifyKrakenOp]
          exact ⟨by rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]; rfl,
            by rw [hFl]; rfl, by rw [hPcpi]; rfl⟩
        · simp only [hmr, Bool.false_eq_true, ↓reduceIte] at hDec
          by_cases hwfi : (w == 0x10500073#32) = true
          · simp only [hwfi, ↓reduceIte, Option.some.injEq] at hDec; subst hDec
            have hw : w = 0x10500073#32 := eq_of_beq hwfi; subst hw
            dsimp only [krakenAgreesGoal, classifyKrakenOp]
            exact ⟨by rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]; rfl,
              by rw [hFl]; rfl, by rw [hPcpi]; rfl⟩
          · simp only [hwfi, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hDec
  · simp only [hf0, Bool.false_eq_true, ↓reduceIte] at hDec
    have hCsrBit : (w.extractLsb' 7 13 == 0#13) = false := by
      rw [beq_eq_false_iff_ne]; intro hz
      have h12 := congrArg (fun x => x.extractLsb' 5 3) hz
      rw [bv_extract_extract w (by decide)] at h12
      exact hf0 (beq_iff_eq.mpr h12)
    have hCls : classifyKrakenOp instr.op = .trapUnsupported := by
      rcases bv3_cases (w.extractLsb' 12 3) with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0
      · exact absurd (beq_iff_eq.mpr h0) hf0
      · rw [h0] at hDec; cases hDec; rfl
      · rw [h0] at hDec; cases hDec; rfl
      · rw [h0] at hDec; cases hDec; rfl
      · rw [h0] at hDec; cases hDec
      · rw [h0] at hDec; cases hDec; rfl
      · rw [h0] at hDec; cases hDec; rfl
      · rw [h0] at hDec; cases hDec; rfl
    dsimp only [krakenAgreesGoal]; rw [hCls]
    exact ⟨by rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]; simp only [hop]; rfl,
      by rw [hFl]; simp only [hop, hCsrBit, Bool.and_false]; rfl,
      by rw [hPcpi]; unfold PicoFastMul.decodeMulKind PicoFastMul.isPcpiMulOpcode
         simp only [hop]; rfl⟩

/-- **Kraken `decode32 .RV32` Bridge (`kraken_decode32_agrees_pico`):**
For every 32-bit word `w` decoded by `Kraken.RISCV.decode32 .RV32 w = some instr`,
the live 2-cycle PicoRV32 decoder agrees with `classifyKrakenOp instr.op`. -/
theorem kraken_decode32_agrees_pico (dec0 : PicoDecState) (pcpi0 curMq w : BitVec 32)
    (instr : Kraken.RISCV.Instr)
    (hDec : Kraken.RISCV.decode32 .RV32 w = some instr) :
    let out := decodePipe2 dec0 pcpi0 curMq w
    match classifyKrakenOp instr.op with
    | .nativeRv32I => instrTrapLive out.dec = 0#1
    | .pcpiMul k =>
        instrTrapLive out.dec = 1#1 ∧ out.dec.flow.instr_ecall_ebreak = 0#1 ∧
        PicoFastMul.decodeMulKind out.pcpi_insn = some k
    | .trapEcallEbreak =>
        instrTrapLive out.dec = 1#1 ∧ out.dec.flow.instr_ecall_ebreak = 1#1
    | .trapUnsupported =>
        instrTrapLive out.dec = 1#1 ∧ out.dec.flow.instr_ecall_ebreak = 0#1 ∧
        PicoFastMul.decodeMulKind out.pcpi_insn = none := by
  change krakenAgreesGoal (decodePipe2 dec0 pcpi0 curMq w) instr.op
  unfold Kraken.RISCV.decode32 Kraken.RISCV.rvOpcode at hDec
  dsimp only at hDec
  by_cases hLui : (w.extractLsb' 0 7 == opLui) = true
  · simp only [hLui, ↓reduceIte, Option.some.injEq] at hDec; subst hDec
    have hop : w.extractLsb' 0 7 = opLui := eq_of_beq hLui
    have hp := decodePipe2_word32 dec0 pcpi0 curMq w (op_low2_32 hop rfl)
    rcases hp with ⟨_, _, _, _, _, _, _, hFl, hMem, hAi, hAr, _, _, _, _, _, _, _, _⟩
    dsimp only [krakenAgreesGoal, classifyKrakenOp]
    rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]; simp only [hop]; rfl
  · simp only [hLui, Bool.false_eq_true, ↓reduceIte] at hDec
    by_cases hAui : (w.extractLsb' 0 7 == opAuipc) = true
    · simp only [hAui, ↓reduceIte, Option.some.injEq] at hDec; subst hDec
      have hop : w.extractLsb' 0 7 = opAuipc := eq_of_beq hAui
      have hp := decodePipe2_word32 dec0 pcpi0 curMq w (op_low2_32 hop rfl)
      rcases hp with ⟨_, _, _, _, _, _, _, hFl, hMem, hAi, hAr, _, _, _, _, _, _, _, _⟩
      dsimp only [krakenAgreesGoal, classifyKrakenOp]
      rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]; simp only [hop]; rfl
    · simp only [hAui, Bool.false_eq_true, ↓reduceIte] at hDec
      by_cases hJal : (w.extractLsb' 0 7 == opJal) = true
      · simp only [hJal, ↓reduceIte, Option.some.injEq] at hDec; subst hDec
        have hop : w.extractLsb' 0 7 = opJal := eq_of_beq hJal
        have hp := decodePipe2_word32 dec0 pcpi0 curMq w (op_low2_32 hop rfl)
        rcases hp with ⟨_, _, _, _, _, _, _, hFl, hMem, hAi, hAr, _, _, _, _, _, _, _, _⟩
        dsimp only [krakenAgreesGoal, classifyKrakenOp]
        rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]; simp only [hop]; rfl
      · simp only [hJal, Bool.false_eq_true, ↓reduceIte] at hDec
        by_cases hJalr : (w.extractLsb' 0 7 == opJalr) = true
        · simp only [hJalr, ↓reduceIte] at hDec
          by_cases hf3 : (rvFunct3 w == 0#3) = true
          · simp only [hf3, ↓reduceIte, Option.some.injEq] at hDec; subst hDec
            have hop : w.extractLsb' 0 7 = opJalr := eq_of_beq hJalr
            have hf3' : w.extractLsb' 12 3 = 0#3 := eq_of_beq hf3
            have hp := decodePipe2_word32 dec0 pcpi0 curMq w (op_low2_32 hop rfl)
            rcases hp with ⟨_, _, _, _, _, _, _, hFl, hMem, hAi, hAr, _, _, _, _, _, _, _, _⟩
            dsimp only [krakenAgreesGoal, classifyKrakenOp]
            rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]; simp only [hop, hf3']; rfl
          · simp only [hf3, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hDec
        · simp only [hJalr, Bool.false_eq_true, ↓reduceIte] at hDec
          by_cases hBr : (w.extractLsb' 0 7 == opBranch) = true
          · simp only [hBr, ↓reduceIte] at hDec
            exact kraken_agrees_branch dec0 pcpi0 curMq w instr (eq_of_beq hBr) hDec
          · simp only [hBr, Bool.false_eq_true, ↓reduceIte] at hDec
            by_cases hLd : (w.extractLsb' 0 7 == opLoad) = true
            · simp only [hLd, ↓reduceIte] at hDec
              exact kraken_agrees_load dec0 pcpi0 curMq w instr (eq_of_beq hLd) hDec
            · simp only [hLd, Bool.false_eq_true, ↓reduceIte] at hDec
              by_cases hSt : (w.extractLsb' 0 7 == opStore) = true
              · simp only [hSt, ↓reduceIte] at hDec
                exact kraken_agrees_store dec0 pcpi0 curMq w instr (eq_of_beq hSt) hDec
              · simp only [hSt, Bool.false_eq_true, ↓reduceIte] at hDec
                by_cases hOi : (w.extractLsb' 0 7 == opImm) = true
                · simp only [hOi, ↓reduceIte] at hDec
                  exact kraken_agrees_opImm dec0 pcpi0 curMq w instr (eq_of_beq hOi) hDec
                · simp only [hOi, Bool.false_eq_true, ↓reduceIte] at hDec
                  by_cases hOi32 : (w.extractLsb' 0 7 == opImm32) = true
                  · simp only [hOi32, ↓reduceIte, Kraken.RISCV.decodeOpImm32, reduceCtorEq] at hDec
                  · simp only [hOi32, Bool.false_eq_true, ↓reduceIte] at hDec
                    by_cases hOr : (w.extractLsb' 0 7 == opReg) = true
                    · simp only [hOr, ↓reduceIte] at hDec
                      exact kraken_agrees_opReg dec0 pcpi0 curMq w instr (eq_of_beq hOr) hDec
                    · simp only [hOr, Bool.false_eq_true, ↓reduceIte] at hDec
                      by_cases hOr32 : (w.extractLsb' 0 7 == opReg32) = true
                      · simp only [hOr32, ↓reduceIte, Kraken.RISCV.decodeOpReg32,
                          reduceCtorEq] at hDec
                      · simp only [hOr32, Bool.false_eq_true, ↓reduceIte] at hDec
                        by_cases hMm : (w.extractLsb' 0 7 == opMiscMem) = true
                        · simp only [hMm, ↓reduceIte] at hDec
                          exact kraken_agrees_miscMem dec0 pcpi0 curMq w instr (eq_of_beq hMm) hDec
                        · simp only [hMm, Bool.false_eq_true, ↓reduceIte] at hDec
                          by_cases hAmo : (w.extractLsb' 0 7 == opAmo) = true
                          · simp only [hAmo, ↓reduceIte] at hDec
                            have hop : w.extractLsb' 0 7 = opAmo := eq_of_beq hAmo
                            have hp := decodePipe2_word32 dec0 pcpi0 curMq w (op_low2_32 hop rfl)
                            rcases hp with ⟨hPcpi, _, _, _, _, _, _, hFl, hMem, hAi, hAr,
                              _, _, _, _, _, _, _, _⟩
                            dsimp only [krakenAgreesGoal]
                            rw [classifyKrakenOp_decodeAmo w instr hDec]
                            exact ⟨by rw [instrTrapLive_eq, hFl, hMem, hAi, hAr]
                                      simp only [hop]; rfl,
                              by rw [hFl]; simp only [hop]; rfl,
                              by rw [hPcpi]; unfold PicoFastMul.decodeMulKind
                                   PicoFastMul.isPcpiMulOpcode
                                 simp only [hop]; rfl⟩
                          · simp only [hAmo, Bool.false_eq_true, ↓reduceIte] at hDec
                            by_cases hSys : (w.extractLsb' 0 7 == opSystem) = true
                            · simp only [hSys, ↓reduceIte] at hDec
                              exact kraken_agrees_system dec0 pcpi0 curMq w instr
                                (eq_of_beq hSys) hDec
                            · simp only [hSys, Bool.false_eq_true, ↓reduceIte,
                                reduceCtorEq] at hDec

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.DecodeProofs
