/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoFastMul
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Decode
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.PicoDecodeEval

/-!
# Shared Decode Bridge Specification Types & BitVec Extraction Helpers
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.PicoDecodeSpec`)

Defines the factored 12-class decode specification `PicoOpSpec`, port-signal agreement
`PicoPortsMatch`, and reusable `BitVec` extraction/sign-extension helpers shared by
`PicoDecodeBridge32` and `PicoDecodeBridge16`.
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

/-! ## 1. Hardware Legality & Effective Writeback Destination -/

/-- Effective writeback destination register of `qPicoRv32` (`none` for branches, stores,
and `decoded_rd = 0#5`; `some (Reg.ofBitVec5 decoded_rd)` otherwise). -/
@[expose] def picoEffectiveRd (dec : PicoDecState) : Option Reg :=
  if (dec.cls.is_beq_bne_blt_bge_bltu_bgeu != 0#1) ||
     (dec.cls.is_sb_sh_sw != 0#1) ||
     (dec.decoded_rd == 0#5) then none
  else some (Reg.ofBitVec5 dec.decoded_rd)

/-- Hardware instruction legality predicate: accepted either by the base decoder
(`instr_trap = 0`) or by `picorv32_pcpi_fast_mul` (`decodeMulKind = some _`). -/
@[expose] noncomputable def picoIsLegal (m : BitVec 32) : Bool :=
  (instrTrapEval (picoDecodeAll m) == 0#1) ||
  (decodeMulKind (picoExpandRvc m)).isSome

/-- Exact register-file port and size agreement between `PicoDecState` and `DecodedBioInstr`. -/
@[expose] def PicoPortsMatch (dec : PicoDecState) (d : DecodedBioInstr) : Prop :=
  dec.compressed_instr = BitVec.ofBool (d.size == 2) ∧
  d.size = (if dec.compressed_instr != 0#1 then 2 else 4) ∧
  Reg.ofBitVec5 dec.decoded_rs1 = d.raddr1 ∧
  Reg.ofBitVec5 dec.decoded_rs2 = d.raddr2 ∧
  (dec.flow.instr_jal == 0#1) = d.ren1 ∧
  picoRen2 dec = d.ren2 ∧
  picoEffectiveRd dec = d.rd ∧
  instrTrapEval dec = BitVec.ofBool (isMulOp d.instr.op)

/-! ## 2. Factored 12-Class Decoded Flag & Immediate Specification (`PicoOpSpec`) -/

/-- Branch sub-kind (`BEQ..BGEU`). -/
inductive PicoBranchKind where
  | beq | bne | blt | bge | bltu | bgeu
  deriving DecidableEq, Repr

/-- Load sub-kind (`LB..LHU`). -/
inductive PicoLoadKind where
  | lb | lh | lw | lbu | lhu
  deriving DecidableEq, Repr

/-- Store sub-kind (`SB..SW`). -/
inductive PicoStoreKind where
  | sb | sh | sw
  deriving DecidableEq, Repr

/-- Non-shift ALU-immediate sub-kind (`ADDI..ANDI`). -/
inductive PicoAluImmKind where
  | addi | slti | sltiu | xori | ori | andi
  deriving DecidableEq, Repr

/-- Immediate-shift sub-kind (`SLLI..SRAI`). -/
inductive PicoShiftImmKind where
  | slli | srli | srai
  deriving DecidableEq, Repr

/-- Register-register ALU sub-kind (`ADD..AND`). -/
inductive PicoAluRegKind where
  | add | sub | sll | slt | sltu | xor | srl | sra | or | and
  deriving DecidableEq, Repr

@[expose] def PicoBranchKind.toOp (k : PicoBranchKind) (rs1 rs2 : Reg) (imm64 : Int64) :
    Operation :=
  match k with
  | .beq  => .BEQ  rs1 rs2 (.int64 imm64)
  | .bne  => .BNE  rs1 rs2 (.int64 imm64)
  | .blt  => .BLT  rs1 rs2 (.int64 imm64)
  | .bge  => .BGE  rs1 rs2 (.int64 imm64)
  | .bltu => .BLTU rs1 rs2 (.int64 imm64)
  | .bgeu => .BGEU rs1 rs2 (.int64 imm64)

@[expose] def PicoLoadKind.toOp (k : PicoLoadKind) (rd rs1 : Reg) (imm64 : Int64) :
    Operation :=
  let src : MemExpr := { base := rs1, offset := .int64 imm64 }
  match k with
  | .lb  => .LB  rd src
  | .lh  => .LH  rd src
  | .lw  => .LW  rd src
  | .lbu => .LBU rd src
  | .lhu => .LHU rd src

@[expose] def PicoStoreKind.toOp (k : PicoStoreKind) (rs1 rs2 : Reg) (imm64 : Int64) :
    Operation :=
  let dst : MemExpr := { base := rs1, offset := .int64 imm64 }
  match k with
  | .sb => .SB rs2 dst
  | .sh => .SH rs2 dst
  | .sw => .SW rs2 dst

@[expose] def PicoAluImmKind.toOp (k : PicoAluImmKind) (rd rs1 : Reg) (imm64 : Int64) :
    Operation :=
  match k with
  | .addi  => .ADDI  rd rs1 (.int64 imm64)
  | .slti  => .SLTI  rd rs1 (.int64 imm64)
  | .sltiu => .SLTIU rd rs1 (.int64 imm64)
  | .xori  => .XORI  rd rs1 (.int64 imm64)
  | .ori   => .ORI   rd rs1 (.int64 imm64)
  | .andi  => .ANDI  rd rs1 (.int64 imm64)

@[expose] def PicoShiftImmKind.toOp (k : PicoShiftImmKind) (rd rs1 : Reg) (sh : Nat) :
    Operation :=
  match k with
  | .slli => .SLLI rd rs1 sh
  | .srli => .SRLI rd rs1 sh
  | .srai => .SRAI rd rs1 sh

@[expose] def PicoAluRegKind.toOp (k : PicoAluRegKind) (rd rs1 rs2 : Reg) : Operation :=
  match k with
  | .add  => .ADD  rd rs1 rs2
  | .sub  => .SUB  rd rs1 rs2
  | .sll  => .SLL  rd rs1 rs2
  | .slt  => .SLT  rd rs1 rs2
  | .sltu => .SLTU rd rs1 rs2
  | .xor  => .XOR  rd rs1 rs2
  | .srl  => .SRL  rd rs1 rs2
  | .sra  => .SRA  rd rs1 rs2
  | .or   => .OR   rd rs1 rs2
  | .and  => .AND  rd rs1 rs2

@[expose] def mulKindToOp (k : MulKind) (rd rs1 rs2 : Reg) : Operation :=
  match k with
  | .mul    => .MUL    rd rs1 rs2
  | .mulh   => .MULH   rd rs1 rs2
  | .mulhsu => .MULHSU rd rs1 rs2
  | .mulhu  => .MULHU  rd rs1 rs2

/-- Exact flag characterization for branch sub-kind `k`. -/
@[expose] def PicoBranchFlags (dec : PicoDecState) (k : PicoBranchKind) : Prop :=
  dec.flow.instr_beq  = BitVec.ofBool (k == .beq) ∧
  dec.flow.instr_bne  = BitVec.ofBool (k == .bne) ∧
  dec.flow.instr_blt  = BitVec.ofBool (k == .blt) ∧
  dec.flow.instr_bge  = BitVec.ofBool (k == .bge) ∧
  dec.flow.instr_bltu = BitVec.ofBool (k == .bltu) ∧
  dec.flow.instr_bgeu = BitVec.ofBool (k == .bgeu) ∧
  dec.cls.is_slti_blt_slt = BitVec.ofBool (k == .blt) ∧
  dec.cls.is_sltiu_bltu_sltu = BitVec.ofBool (k == .bltu) ∧
  dec.cls.is_compare = 1#1 ∧
  dec.cls.is_lui_auipc_jal_jalr_addi_add_sub = 0#1

/-- Exact flag characterization for load sub-kind `k`. -/
@[expose] def PicoLoadFlags (dec : PicoDecState) (k : PicoLoadKind) : Prop :=
  dec.mem.instr_lb  = BitVec.ofBool (k == .lb) ∧
  dec.mem.instr_lh  = BitVec.ofBool (k == .lh) ∧
  dec.mem.instr_lw  = BitVec.ofBool (k == .lw) ∧
  dec.mem.instr_lbu = BitVec.ofBool (k == .lbu) ∧
  dec.mem.instr_lhu = BitVec.ofBool (k == .lhu) ∧
  dec.cls.is_lbu_lhu_lw = BitVec.ofBool (k == .lbu || k == .lhu || k == .lw)

/-- Exact flag characterization for store sub-kind `k`. -/
@[expose] def PicoStoreFlags (dec : PicoDecState) (k : PicoStoreKind) : Prop :=
  dec.mem.instr_sb = BitVec.ofBool (k == .sb) ∧
  dec.mem.instr_sh = BitVec.ofBool (k == .sh) ∧
  dec.mem.instr_sw = BitVec.ofBool (k == .sw)

/-- Exact flag characterization for ALU-immediate sub-kind `k`. -/
@[expose] def PicoAluImmFlags (dec : PicoDecState) (k : PicoAluImmKind) : Prop :=
  dec.cls.is_lui_auipc_jal_jalr_addi_add_sub = BitVec.ofBool (k == .addi) ∧
  dec.aluReg.instr_sub = 0#1 ∧
  dec.cls.is_compare = BitVec.ofBool (k == .slti || k == .sltiu) ∧
  dec.flow.instr_beq = 0#1 ∧ dec.flow.instr_bne = 0#1 ∧
  dec.flow.instr_bge = 0#1 ∧ dec.flow.instr_bgeu = 0#1 ∧
  dec.cls.is_slti_blt_slt = BitVec.ofBool (k == .slti) ∧
  dec.cls.is_sltiu_bltu_sltu = BitVec.ofBool (k == .sltiu) ∧
  dec.aluImm.instr_xori = BitVec.ofBool (k == .xori) ∧ dec.aluReg.instr_xor = 0#1 ∧
  dec.aluImm.instr_ori  = BitVec.ofBool (k == .ori)  ∧ dec.aluReg.instr_or  = 0#1 ∧
  dec.aluImm.instr_andi = BitVec.ofBool (k == .andi) ∧ dec.aluReg.instr_and = 0#1 ∧
  dec.aluImm.instr_slli = 0#1 ∧ dec.aluReg.instr_sll = 0#1 ∧
  dec.aluImm.instr_srli = 0#1 ∧ dec.aluReg.instr_srl = 0#1 ∧
  dec.aluImm.instr_srai = 0#1 ∧ dec.aluReg.instr_sra = 0#1

/-- Exact flag characterization for immediate-shift sub-kind `k`. -/
@[expose] def PicoShiftImmFlags (dec : PicoDecState) (k : PicoShiftImmKind) : Prop :=
  dec.cls.is_lui_auipc_jal_jalr_addi_add_sub = 0#1 ∧
  dec.cls.is_compare = 0#1 ∧
  dec.aluImm.instr_xori = 0#1 ∧ dec.aluReg.instr_xor = 0#1 ∧
  dec.aluImm.instr_ori  = 0#1 ∧ dec.aluReg.instr_or  = 0#1 ∧
  dec.aluImm.instr_andi = 0#1 ∧ dec.aluReg.instr_and = 0#1 ∧
  dec.aluImm.instr_slli = BitVec.ofBool (k == .slli) ∧ dec.aluReg.instr_sll = 0#1 ∧
  dec.aluImm.instr_srli = BitVec.ofBool (k == .srli) ∧ dec.aluReg.instr_srl = 0#1 ∧
  dec.aluImm.instr_srai = BitVec.ofBool (k == .srai) ∧ dec.aluReg.instr_sra = 0#1

/-- Exact flag characterization for register-register ALU sub-kind `k`. -/
@[expose] def PicoAluRegFlags (dec : PicoDecState) (k : PicoAluRegKind) : Prop :=
  dec.cls.is_lui_auipc_jal_jalr_addi_add_sub = BitVec.ofBool (k == .add || k == .sub) ∧
  dec.aluReg.instr_sub = BitVec.ofBool (k == .sub) ∧
  dec.cls.is_compare = BitVec.ofBool (k == .slt || k == .sltu) ∧
  dec.flow.instr_beq = 0#1 ∧ dec.flow.instr_bne = 0#1 ∧
  dec.flow.instr_bge = 0#1 ∧ dec.flow.instr_bgeu = 0#1 ∧
  dec.cls.is_slti_blt_slt = BitVec.ofBool (k == .slt) ∧
  dec.cls.is_sltiu_bltu_sltu = BitVec.ofBool (k == .sltu) ∧
  dec.aluImm.instr_xori = 0#1 ∧ dec.aluReg.instr_xor = BitVec.ofBool (k == .xor) ∧
  dec.aluImm.instr_ori  = 0#1 ∧ dec.aluReg.instr_or  = BitVec.ofBool (k == .or) ∧
  dec.aluImm.instr_andi = 0#1 ∧ dec.aluReg.instr_and = BitVec.ofBool (k == .and) ∧
  dec.aluImm.instr_slli = 0#1 ∧ dec.aluReg.instr_sll = BitVec.ofBool (k == .sll) ∧
  dec.aluImm.instr_srli = 0#1 ∧ dec.aluReg.instr_srl = BitVec.ofBool (k == .srl) ∧
  dec.aluImm.instr_srai = 0#1 ∧ dec.aluReg.instr_sra = BitVec.ofBool (k == .sra)

/-- Factored 12-class specification tying `qPicoRv32`'s decoded flags and immediates to
`Kraken.RISCV.Operation` (eliminates 41-way split bombs in M2 and M3). -/
inductive PicoOpSpec (dec : PicoDecState) (mq : BitVec 32) (op : Operation) : Prop where
  | lui (rd : Reg) (imm64 : Int64)
      (hop : op = .LUI rd (.int64 imm64))
      (hrd : dec.decoded_rd = rd.toBitVec5)
      (himm : dec.decoded_imm = (imm64.toBitVec.setWidth 32) <<< 12)
      (htrap : instrTrapEval dec = 0#1)
      (hlui : dec.flow.instr_lui = 1#1)
      (hjal : dec.flow.instr_jal = 0#1) (hjalr : dec.flow.instr_jalr = 0#1)
      (hcls1 : dec.cls.is_lui_auipc_jal = 1#1)
      (hbr : dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 0#1)
      (hadd : dec.cls.is_lui_auipc_jal_jalr_addi_add_sub = 1#1)
      (hsub : dec.aluReg.instr_sub = 0#1)
  | auipc (rd : Reg) (imm64 : Int64)
      (hop : op = .AUIPC rd (.int64 imm64))
      (hrd : dec.decoded_rd = rd.toBitVec5)
      (himm : dec.decoded_imm = (imm64.toBitVec.setWidth 32) <<< 12)
      (htrap : instrTrapEval dec = 0#1)
      (hlui : dec.flow.instr_lui = 0#1) (hauipc : dec.flow.instr_auipc = 1#1)
      (hjal : dec.flow.instr_jal = 0#1) (hjalr : dec.flow.instr_jalr = 0#1)
      (hcls1 : dec.cls.is_lui_auipc_jal = 1#1)
      (hbr : dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 0#1)
      (hadd : dec.cls.is_lui_auipc_jal_jalr_addi_add_sub = 1#1)
      (hsub : dec.aluReg.instr_sub = 0#1)
  | jal (rd : Reg) (imm64 : Int64)
      (hop : op = .JAL rd (.int64 imm64))
      (hrd : dec.decoded_rd = rd.toBitVec5)
      (himm : (dec.decoded_imm_j_hi ++ 0#1 : BitVec 32) = imm64.toBitVec.setWidth 32)
      (hjal : dec.flow.instr_jal = 1#1)
  | jalr (rd rs1 : Reg) (imm64 : Int64)
      (hop : op = .JALR rd rs1 (.int64 imm64))
      (hrd : dec.decoded_rd = rd.toBitVec5)
      (hrs1 : dec.decoded_rs1 = rs1.toBitVec5)
      (himm : dec.decoded_imm = imm64.toBitVec.setWidth 32)
      (htrap : instrTrapEval dec = 0#1)
      (hjal : dec.flow.instr_jal = 0#1) (hjalr : dec.flow.instr_jalr = 1#1)
      (hlui : dec.cls.is_lui_auipc_jal = 0#1) (hld : dec.cls.is_lb_lh_lw_lbu_lhu = 0#1)
      (himmCls : dec.cls.is_jalr_addi_slti_sltiu_xori_ori_andi = 1#1)
      (hshCls : dec.cls.is_slli_srli_srai = 0#1)
      (hbr : dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 0#1)
      (hadd : dec.cls.is_lui_auipc_jal_jalr_addi_add_sub = 1#1)
      (hsub : dec.aluReg.instr_sub = 0#1)
  | branch (k : PicoBranchKind) (rs1 rs2 : Reg) (imm64 : Int64)
      (hop : op = k.toOp rs1 rs2 imm64)
      (hrs1 : dec.decoded_rs1 = rs1.toBitVec5)
      (hrs2 : dec.decoded_rs2 = rs2.toBitVec5)
      (himm : dec.decoded_imm = imm64.toBitVec.setWidth 32)
      (htrap : instrTrapEval dec = 0#1)
      (hjal : dec.flow.instr_jal = 0#1) (hjalr : dec.flow.instr_jalr = 0#1)
      (hlui : dec.cls.is_lui_auipc_jal = 0#1) (hld : dec.cls.is_lb_lh_lw_lbu_lhu = 0#1)
      (himmCls : dec.cls.is_jalr_addi_slti_sltiu_xori_ori_andi = 0#1)
      (hshCls : dec.cls.is_slli_srli_srai = 0#1)
      (hst : dec.cls.is_sb_sh_sw = 0#1)
      (hbr : dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 1#1)
      (hfl : PicoBranchFlags dec k)
  | load (k : PicoLoadKind) (rd rs1 : Reg) (imm64 : Int64)
      (hop : op = k.toOp rd rs1 imm64)
      (hrd : dec.decoded_rd = rd.toBitVec5)
      (hrs1 : dec.decoded_rs1 = rs1.toBitVec5)
      (himm : dec.decoded_imm = imm64.toBitVec.setWidth 32)
      (htrap : instrTrapEval dec = 0#1)
      (hjal : dec.flow.instr_jal = 0#1) (hjalr : dec.flow.instr_jalr = 0#1)
      (hlui : dec.cls.is_lui_auipc_jal = 0#1)
      (hld : dec.cls.is_lb_lh_lw_lbu_lhu = 1#1)
      (hfl : PicoLoadFlags dec k)
  | store (k : PicoStoreKind) (rs1 rs2 : Reg) (imm64 : Int64)
      (hop : op = k.toOp rs1 rs2 imm64)
      (hrs1 : dec.decoded_rs1 = rs1.toBitVec5)
      (hrs2 : dec.decoded_rs2 = rs2.toBitVec5)
      (himm : dec.decoded_imm = imm64.toBitVec.setWidth 32)
      (htrap : instrTrapEval dec = 0#1)
      (hjal : dec.flow.instr_jal = 0#1) (hjalr : dec.flow.instr_jalr = 0#1)
      (hlui : dec.cls.is_lui_auipc_jal = 0#1) (hld : dec.cls.is_lb_lh_lw_lbu_lhu = 0#1)
      (himmCls : dec.cls.is_jalr_addi_slti_sltiu_xori_ori_andi = 0#1)
      (hshCls : dec.cls.is_slli_srli_srai = 0#1)
      (hst : dec.cls.is_sb_sh_sw = 1#1)
      (hfl : PicoStoreFlags dec k)
  | aluImm (k : PicoAluImmKind) (rd rs1 : Reg) (imm64 : Int64)
      (hop : op = k.toOp rd rs1 imm64)
      (hrd : dec.decoded_rd = rd.toBitVec5)
      (hrs1 : dec.decoded_rs1 = rs1.toBitVec5)
      (himm : dec.decoded_imm = imm64.toBitVec.setWidth 32)
      (htrap : instrTrapEval dec = 0#1)
      (hjal : dec.flow.instr_jal = 0#1) (hjalr : dec.flow.instr_jalr = 0#1)
      (hlui : dec.cls.is_lui_auipc_jal = 0#1) (hld : dec.cls.is_lb_lh_lw_lbu_lhu = 0#1)
      (himmCls : dec.cls.is_jalr_addi_slti_sltiu_xori_ori_andi = 1#1)
      (hshCls : dec.cls.is_slli_srli_srai = 0#1)
      (hbr : dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 0#1)
      (hfl : PicoAluImmFlags dec k)
  | shiftImm (k : PicoShiftImmKind) (rd rs1 : Reg) (sh : BitVec 5)
      (hop : op = k.toOp rd rs1 sh.toNat)
      (hrd : dec.decoded_rd = rd.toBitVec5)
      (hrs1 : dec.decoded_rs1 = rs1.toBitVec5)
      (hsh : dec.decoded_rs2 = sh)
      (htrap : instrTrapEval dec = 0#1)
      (hjal : dec.flow.instr_jal = 0#1) (hjalr : dec.flow.instr_jalr = 0#1)
      (hlui : dec.cls.is_lui_auipc_jal = 0#1) (hld : dec.cls.is_lb_lh_lw_lbu_lhu = 0#1)
      (himmCls : dec.cls.is_jalr_addi_slti_sltiu_xori_ori_andi = 0#1)
      (hshCls : dec.cls.is_slli_srli_srai = 1#1)
      (hbr : dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 0#1)
      (hfl : PicoShiftImmFlags dec k)
  | aluReg (k : PicoAluRegKind) (rd rs1 rs2 : Reg)
      (hop : op = k.toOp rd rs1 rs2)
      (hrd : dec.decoded_rd = rd.toBitVec5)
      (hrs1 : dec.decoded_rs1 = rs1.toBitVec5)
      (hrs2 : dec.decoded_rs2 = rs2.toBitVec5)
      (htrap : instrTrapEval dec = 0#1)
      (hjal : dec.flow.instr_jal = 0#1) (hjalr : dec.flow.instr_jalr = 0#1)
      (hlui : dec.cls.is_lui_auipc_jal = 0#1) (hld : dec.cls.is_lb_lh_lw_lbu_lhu = 0#1)
      (himmCls : dec.cls.is_jalr_addi_slti_sltiu_xori_ori_andi = 0#1)
      (hshCls : dec.cls.is_slli_srli_srai = 0#1)
      (hst : dec.cls.is_sb_sh_sw = 0#1)
      (hbr : dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 0#1)
      (hfl : PicoAluRegFlags dec k)
  | mul (k : MulKind) (rd rs1 rs2 : Reg)
      (hop : op = mulKindToOp k rd rs1 rs2)
      (hrd : dec.decoded_rd = rd.toBitVec5)
      (hrs1 : dec.decoded_rs1 = rs1.toBitVec5)
      (hrs2 : dec.decoded_rs2 = rs2.toBitVec5)
      (htrap : instrTrapEval dec = 1#1)
      (hecall : dec.flow.instr_ecall_ebreak = 0#1)
      (hjal : dec.flow.instr_jal = 0#1) (hjalr : dec.flow.instr_jalr = 0#1)
      (hmul : decodeMulKind mq = some k)
  | fence (pred succ : BitVec 4)
      (hop : op = .FENCE pred succ)
      (htrap : instrTrapEval dec = 0#1)
      (hfence : dec.flow.instr_fence = 1#1)
      (hjal : dec.flow.instr_jal = 0#1) (hjalr : dec.flow.instr_jalr = 0#1)
      (hlui : dec.cls.is_lui_auipc_jal = 0#1) (hld : dec.cls.is_lb_lh_lw_lbu_lhu = 0#1)
      (himmCls : dec.cls.is_jalr_addi_slti_sltiu_xori_ori_andi = 0#1)
      (hshCls : dec.cls.is_slli_srli_srai = 0#1)
      (hst : dec.cls.is_sb_sh_sw = 0#1)
      (hbr : dec.cls.is_beq_bne_blt_bge_bltu_bgeu = 0#1)

/-! ## 3. Shared `BitVec` Extraction & Sign-Extension Helpers (`<= std3`) -/

theorem extract_append_lo {n m : Nat} (a : BitVec n) (b : BitVec m) :
    (a ++ b).extractLsb' 0 m = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_append, hi]

theorem extract_append_hi {n m : Nat} (a : BitVec n) (b : BitVec m) :
    (a ++ b).extractLsb' m n = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  have h2 : ¬(m + i < m) := by omega
  simp [hi, h2]

theorem extract_append_lt {n m s len : Nat} (a : BitVec n) (b : BitVec m) (h : s + len ≤ m) :
    (a ++ b).extractLsb' s len = b.extractLsb' s len := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  have h1 : s + i < m := by omega
  simp [hi, h1]

theorem extract_append_ge {n m s len : Nat} (a : BitVec n) (b : BitVec m) (h : m ≤ s) :
    (a ++ b).extractLsb' s len = a.extractLsb' (s - m) len := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  have h1 : ¬(s + i < m) := by omega
  have h2 : s + i - m = s - m + i := by omega
  simp [hi, h1, h2]

theorem extract_extract {w s1 len1 s2 len2 : Nat} (x : BitVec w) (h : s2 + len2 ≤ len1) :
    (x.extractLsb' s1 len1).extractLsb' s2 len2 = x.extractLsb' (s1 + s2) len2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb']
  have h1 : s2 + i < len1 := by omega
  have h2 : s1 + (s2 + i) = s1 + s2 + i := by omega
  simp [hi, h1, h2]

theorem bv_setWidth_signExtend_32_64 {n : Nat} (x : BitVec n) :
    ((Int64.ofBitVec (x.signExtend 64)).toBitVec.setWidth 32) = x.signExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Int64.toBitVec_ofBitVec, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi]
  have h64 : i < 64 := by omega
  simp [h64]

theorem bv_immU_shift12 (u20 : BitVec 20) :
    ((Int64.ofNat u20.toNat).toBitVec.setWidth 32) <<< 12 = (u20 ++ 0#12) := by
  have hmod : u20.toNat % 18446744073709551616 = u20.toNat :=
    Nat.mod_eq_of_lt (Nat.lt_trans u20.isLt (by decide))
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
    BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  by_cases h12 : i < 12
  · simp [h12]
  · have h32 : i - 12 < 32 := by omega
    simp [h12, h32, BitVec.getLsbD, hmod]

theorem bv_immJ_append0 {n : Nat} (x : BitVec n) (hpos : 0 < n) :
    ((x.signExtend 31 ++ 0#1 : BitVec 32)) = (x ++ 0#1).signExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and]
  by_cases h0 : i = 0
  · subst h0; simp
  · have h1 : ¬(i < 1) := by omega
    have h31 : i - 1 < 31 := by omega
    simp only [h1, ↓reduceIte, h31, decide_true, Bool.true_and]
    by_cases hlt : i < n + 1
    · have hlt' : i - 1 < n := by omega
      simp [hlt, hlt']
    · have hlt' : ¬(i - 1 < n) := by omega
      have hmsb : (x ++ 0#1).msb = x.msb := by
        simp only [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_append]
        have hn1 : n + 1 - 1 = n := by omega
        have hnot : ¬(n < 1) := by omega
        rw [hn1]
        simp [hnot]
      simp [hlt, hlt', hmsb]

theorem bv_ofBitVec5_eq_zero_iff (b : BitVec 5) :
    (Reg.ofBitVec5 b == .x0) = (b == 0#5) := by
  revert b; decide

theorem bv_ofBitVec5_inj_eq (b : BitVec 5) :
    (if b == 0#5 then none else some (Reg.ofBitVec5 b)) =
      (if Reg.ofBitVec5 b == .x0 then none else some (Reg.ofBitVec5 b)) := by
  rw [bv_ofBitVec5_eq_zero_iff]

theorem bv_extract_lo16_lo2 (m : BitVec 32) :
    (m.extractLsb' 0 16).extractLsb' 0 2 = m.extractLsb' 0 2 :=
  extract_extract m (by omega)

theorem bv_extract_lo16_sub (m : BitVec 32) (s len : Nat) (h : s + len ≤ 16) :
    (m.extractLsb' 0 16).extractLsb' s len = m.extractLsb' s len := by
  simpa using extract_extract m (s1 := 0) (len1 := 16) (s2 := s) (len2 := len) h

theorem bv_extract_lo16_getLsbD (m : BitVec 32) (k : Nat) (hk : k < 16) :
    (m.extractLsb' 0 16).getLsbD k = (m.extractLsb' k 1 != 0#1) := by
  have h1 : (m.extractLsb' k 1 != 0#1) = m.getLsbD k := by
    rw [QuartzSimp.bv1_extract_eq_ofBool, QuartzSimp.bv1_ofBool_ne_zero]
  rw [h1, BitVec.getLsbD_extractLsb']
  simp [hk]

theorem bv_extract_lo2_of_lo7 (m : BitVec 32) :
    (m.extractLsb' 0 7).extractLsb' 0 2 = m.extractLsb' 0 2 :=
  extract_extract m (by omega)

/-- If `m[1:0] ≠ 3#2`, then `m[6:0]` can never equal any 32-bit opcode ending in `2'b11`. -/
theorem bv_op_ne_of_compr {m : BitVec 32} (hc : m.extractLsb' 0 2 ≠ 3#2)
    (op : BitVec 7) (hop : op.extractLsb' 0 2 = 3#2) :
    m.extractLsb' 0 7 ≠ op := by
  intro heq
  apply hc
  rw [← bv_extract_lo2_of_lo7 m, heq, hop]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
