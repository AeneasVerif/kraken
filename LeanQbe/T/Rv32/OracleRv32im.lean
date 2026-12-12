/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Rv32.OracleRv32imBase

/-!
# Independent RV32IM Oracle Agreement & Live Quartz Hardware Refinement (`OracleRv32im`)

Bridges two completely independent RV32IM specifications inside Lean 4 (`<= std3`):
- **Kraken RISC-V (`Kraken.RISCV.ByteSem.byteStep1 .rv32im`)**: Harvard byte-fetching
  omnisemantic specification over a raw instruction image `img : ByteArray` at `baseAddr`
  and partial byte-addressed data memory `k.data.dmem : Mem 32`.
- **Quartz RV32IM (`Quartz.Rv32im.Isa.rv32imFullStep`, `Quartz.Rv32im.Cpu.rv32imFullCore`)**:
  von Neumann total-memory single-cycle RV32IM specification and live sequential hardware
  circuit (`rv32imFullCore.stepFn`, already proved equivalent to `rv32imFullStepFetchWithRst`
  in `Quartz.Rv32im.Refinement.rv32imFullCore_step_equiv_spec`).

## Main Exports (all `<= std3`)
1. `Rv32imRel` (re-exported from `OracleRv32imBase`): State coupling relation linking
   `q : Rv32FullState` and `k : Kraken.RISCV.MachineState 32` (not trapped, zero-extended
   32-bit PC agreement, register file agreement on all 32 GPRs, partial data-memory
   agreement, code image residency in `q.mem`, and data/code disjointness).
2. `kraken_agrees_with_rv32imFullStep`: Independent single-step oracle agreement across
   every 32-bit RV32IM instruction (all RV32I integer/branch/jump/load/store/FENCE +
   all 8 RV32M `MUL/MULH/MULHSU/MULHU/DIV/DIVU/REM/REMU`).
   Note: Zifencei `FENCE.I` (`0x0000100f#32`) is excluded via `ins.op ≠ .FENCE_I` /
   `NoFenceI img baseAddr` because `Kraken.RISCV.decode32` accepts Zifencei as a NOP
   while strict base-RV32IM `Quartz.Rv32im` traps `0x0000100f#32` as illegal.
3. `rv32imFullCore_refines_kraken_riscv`: Single-cycle conditional forward simulation of
   the live Quartz `rv32imFullCore` sequential hardware circuit against `byteStep1 .rv32im`.
4. `rv32imFullCore_sound_of_kraken_eventually`: Multi-step `Eventually` elimination for
   live `rv32imFullCore` executions reaching return address `ra` outside
   `[baseAddr, baseAddr + img.size)`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Rv32.OracleRv32im

open Std.ExtHashMap
open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
open LeanQbe.T.Examples.Quartz.Rv32im.Isa
open LeanQbe.T.Examples.Quartz.Rv32im.Cpu
open LeanQbe.T.Examples.Quartz.Rv32im.Refinement

/-! ## 5. Per-Opcode Agreement (`execDecoded_agrees_with_rv32imFullStep`) -/

/-! ### Shared `decodeRv32imStrict` Opcode-Classification Helpers -/

private theorem dec_isEcall_false {word : BitVec 32} {c : BitVec 7}
    (hop : instrOpcode word = c) (hne : c ≠ 0x73#7 := by decide) :
    (decodeRv32imStrict word).base.isEcall = false := by
  have hec : (word == instrEcall) = false := ne_ecall_of_opcode (hop ▸ hne)
  dsimp only [decodeRv32imStrict]; cases isMulDivInstr word <;>
    simp only [decodeRv32iStrict, hec] <;> rfl

private theorem dec_isEbreak_false {word : BitVec 32} {c : BitVec 7}
    (hop : instrOpcode word = c) (hne : c ≠ 0x73#7 := by decide) :
    (decodeRv32imStrict word).base.isEbreak = false := by
  have heb : (word == instrEbreak) = false := ne_ebreak_of_opcode (hop ▸ hne)
  dsimp only [decodeRv32imStrict]; cases isMulDivInstr word <;>
    simp only [decodeRv32iStrict, heb] <;> rfl

private theorem dec_isLoad_false {word : BitVec 32} {c : BitVec 7}
    (hop : instrOpcode word = c) (hne : c ≠ opcLoad := by decide) :
    (decodeRv32imStrict word).base.isLoad = false := by
  have h : (instrOpcode word == opcLoad) = false := beq_false_of_ne (hop ▸ hne)
  dsimp only [decodeRv32imStrict]; cases isMulDivInstr word <;>
    simp only [decodeRv32iStrict, h, Bool.false_and] <;> rfl

private theorem dec_isStore_false {word : BitVec 32} {c : BitVec 7}
    (hop : instrOpcode word = c) (hne : c ≠ opcStore := by decide) :
    (decodeRv32imStrict word).base.isStore = false := by
  have h : (instrOpcode word == opcStore) = false := beq_false_of_ne (hop ▸ hne)
  dsimp only [decodeRv32imStrict]; cases isMulDivInstr word <;>
    simp only [decodeRv32iStrict, h, Bool.false_and] <;> rfl

private theorem dec_isLui_false {word : BitVec 32} {c : BitVec 7}
    (hop : instrOpcode word = c) (hne : c ≠ opcLui := by decide) :
    (decodeRv32imStrict word).base.isLui = false := by
  have h : (instrOpcode word == opcLui) = false := beq_false_of_ne (hop ▸ hne)
  dsimp only [decodeRv32imStrict]; cases isMulDivInstr word <;>
    simp only [decodeRv32iStrict, h] <;> rfl

private theorem dec_isAuipc_false {word : BitVec 32} {c : BitVec 7}
    (hop : instrOpcode word = c) (hne : c ≠ opcAuipc := by decide) :
    (decodeRv32imStrict word).base.isAuipc = false := by
  have h : (instrOpcode word == opcAuipc) = false := beq_false_of_ne (hop ▸ hne)
  dsimp only [decodeRv32imStrict]; cases isMulDivInstr word <;>
    simp only [decodeRv32iStrict, h] <;> rfl

private theorem dec_isJal_false {word : BitVec 32} {c : BitVec 7}
    (hop : instrOpcode word = c) (hne : c ≠ opcJal := by decide) :
    (decodeRv32imStrict word).base.isJal = false := by
  have h : (instrOpcode word == opcJal) = false := beq_false_of_ne (hop ▸ hne)
  dsimp only [decodeRv32imStrict]; cases isMulDivInstr word <;>
    simp only [decodeRv32iStrict, h] <;> rfl

private theorem dec_isJalr_false {word : BitVec 32} {c : BitVec 7}
    (hop : instrOpcode word = c) (hne : c ≠ opcJalr := by decide) :
    (decodeRv32imStrict word).base.isJalr = false := by
  have h : (instrOpcode word == opcJalr) = false := beq_false_of_ne (hop ▸ hne)
  dsimp only [decodeRv32imStrict]; cases isMulDivInstr word <;>
    simp only [decodeRv32iStrict, h, Bool.false_and] <;> rfl

private theorem dec_isBranch_false {word : BitVec 32} {c : BitVec 7}
    (hop : instrOpcode word = c) (hne : c ≠ opcBranch := by decide) :
    (decodeRv32imStrict word).base.isBranch = false := by
  have h : (instrOpcode word == opcBranch) = false := beq_false_of_ne (hop ▸ hne)
  dsimp only [decodeRv32imStrict]; cases isMulDivInstr word <;>
    simp only [decodeRv32iStrict, h, Bool.false_and] <;> rfl

private theorem dec_regWe_false {word : BitVec 32} {c : BitVec 7}
    (hop : instrOpcode word = c)
    (hneOp : c ≠ opcOp := by decide) (hneImm : c ≠ opcOpImm := by decide)
    (hneLui : c ≠ opcLui := by decide) (hneAuipc : c ≠ opcAuipc := by decide)
    (hneJal : c ≠ opcJal := by decide) (hneJalr : c ≠ opcJalr := by decide)
    (hneLoad : c ≠ opcLoad := by decide) :
    (decodeRv32imStrict word).base.regWe = false := by
  have hOp : (instrOpcode word == opcOp) = false := beq_false_of_ne (hop ▸ hneOp)
  have hImm : (instrOpcode word == opcOpImm) = false := beq_false_of_ne (hop ▸ hneImm)
  have hLui : (instrOpcode word == opcLui) = false := beq_false_of_ne (hop ▸ hneLui)
  have hAuipc : (instrOpcode word == opcAuipc) = false := beq_false_of_ne (hop ▸ hneAuipc)
  have hJal : (instrOpcode word == opcJal) = false := beq_false_of_ne (hop ▸ hneJal)
  have hJalr : (instrOpcode word == opcJalr) = false := beq_false_of_ne (hop ▸ hneJalr)
  have hLoad : (instrOpcode word == opcLoad) = false := beq_false_of_ne (hop ▸ hneLoad)
  simp only [decodeRv32imStrict, decodeRv32iStrict, isMulDivInstr, hOp, hImm, hLui, hAuipc,
    hJal, hJalr, hLoad, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]

private theorem dec_imm_eq_immI {word : BitVec 32} {c : BitVec 7}
    (hop : instrOpcode word = c)
    (hneLui : c ≠ opcLui := by decide) (hneAuipc : c ≠ opcAuipc := by decide)
    (hneJal : c ≠ opcJal := by decide) (hneBr : c ≠ opcBranch := by decide)
    (hneSt : c ≠ opcStore := by decide) :
    (decodeRv32imStrict word).base.imm = immI word := by
  have hLui : (instrOpcode word == opcLui) = false := beq_false_of_ne (hop ▸ hneLui)
  have hAuipc : (instrOpcode word == opcAuipc) = false := beq_false_of_ne (hop ▸ hneAuipc)
  have hJal : (instrOpcode word == opcJal) = false := beq_false_of_ne (hop ▸ hneJal)
  have hBr : (instrOpcode word == opcBranch) = false := beq_false_of_ne (hop ▸ hneBr)
  have hSt : (instrOpcode word == opcStore) = false := beq_false_of_ne (hop ▸ hneSt)
  dsimp only [decodeRv32imStrict]; cases isMulDivInstr word <;>
    simp only [decodeRv32iStrict, hLui, hAuipc, hJal, hBr, hSt,
      Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]

private theorem dec_isMulDiv_false_of_ne {word : BitVec 32} {c : BitVec 7}
    (hop : instrOpcode word = c) (hne : c ≠ opcOp := by decide) :
    isMulDivInstr word = false := by
  simp only [isMulDivInstr, beq_false_of_ne (hop ▸ hne), Bool.false_and]

private theorem dec_lui_wb (q : Rv32FullState) {word : BitVec 32}
    (hop : instrOpcode word = opcLui) :
    let d := decodeRv32imStrict word
    let rs1Val := readReg q.regs (rvRs1 word)
    let rs2Val := readReg q.regs (rvRs2 word)
    let aluB := if d.base.useImm then d.base.imm else rs2Val
    let execRes := if d.isMulDiv then MulDivOp.eval d.mulDivOp rs1Val rs2Val
                   else AluOp.eval d.base.aluOp rs1Val aluB
    (if d.base.isLui then d.base.imm
     else if d.base.isAuipc then q.pc + d.base.imm
     else execRes) = immU word := by
  simp only [decodeRv32imStrict, decodeRv32iStrict, dec_isMulDiv_false_of_ne hop,
    hop, beq_self_eq_true, Bool.true_or, Bool.false_eq_true, ↓reduceIte]

private theorem dec_auipc_wb (q : Rv32FullState) {word : BitVec 32}
    (hop : instrOpcode word = opcAuipc) :
    let d := decodeRv32imStrict word
    let rs1Val := readReg q.regs (rvRs1 word)
    let rs2Val := readReg q.regs (rvRs2 word)
    let aluB := if d.base.useImm then d.base.imm else rs2Val
    let execRes := if d.isMulDiv then MulDivOp.eval d.mulDivOp rs1Val rs2Val
                   else AluOp.eval d.base.aluOp rs1Val aluB
    (if d.base.isLui then d.base.imm
     else if d.base.isAuipc then q.pc + d.base.imm
     else execRes) = q.pc + immU word := by
  have hne : (opcAuipc == opcLui) = false := rfl
  simp only [decodeRv32imStrict, decodeRv32iStrict, dec_isMulDiv_false_of_ne hop,
    hop, hne, beq_self_eq_true, Bool.or_true, Bool.false_eq_true, ↓reduceIte]

private theorem execDecoded_lui {img : ByteArray} {baseAddr : BitVec 32}
    {word : BitVec 32} {q : Rv32FullState} {k : Kraken.RISCV.MachineState 32}
    {post : Kraken.RISCV.MachineState 32 → Prop}
    (hrel : Rv32imRel img baseAddr q k)
    (halign : q.pc.toNat % 4 = 0)
    (hop : rvOpcode word = opLui)
    (hexec : (execDecoded .rv32im k 4
      ⟨.LUI (Reg.ofBitVec5 (rvRd word)) (.int64 (rvImmU word))⟩ .done).All post) :
    let q' := (rv32imFullStep q word).1
    q'.trapped = false ∧ ∃ k', post k' ∧ Rv32imRel img baseAddr q' k' := by
  have hop' : instrOpcode word = opcLui := hop
  dsimp only [execDecoded, Instr.interp, Operation.interp, MachineData.setReg, ConstExpr.interp!,
    Kraken.Effects.All, Config.rv32im, Config.bits] at hexec
  rw [rvImmU_shl12, BitVec.signExtend_eq, ← hrel.pcEq] at hexec
  have hq := rv32imFullStep_simple_reg q word (immU word) halign
    (by simp only [decodeRv32imStrict, decodeRv32iStrict, dec_isMulDiv_false_of_ne hop', hop',
          beq_self_eq_true, Bool.or_true, Bool.true_or, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte])
    (dec_isEcall_false hop') (dec_isEbreak_false hop')
    (dec_isLoad_false hop') (dec_isStore_false hop')
    (dec_isJal_false hop') (dec_isJalr_false hop') (dec_isBranch_false hop')
    (by simp only [decodeRv32imStrict, decodeRv32iStrict, dec_isMulDiv_false_of_ne hop', hop',
          beq_self_eq_true, Bool.or_true, Bool.true_or, Bool.true_and, Bool.false_eq_true,
          ↓reduceIte]; rfl)
    (dec_lui_wb q hop')
  rw [hq]
  exact ⟨rfl, _, hexec, rel_nextPc_setReg hrel (rvRd word) (immU word) _ _ _⟩

private theorem execDecoded_auipc {img : ByteArray} {baseAddr : BitVec 32}
    {word : BitVec 32} {q : Rv32FullState} {k : Kraken.RISCV.MachineState 32}
    {post : Kraken.RISCV.MachineState 32 → Prop}
    (hrel : Rv32imRel img baseAddr q k)
    (halign : q.pc.toNat % 4 = 0)
    (hop : rvOpcode word = opAuipc)
    (hexec : (execDecoded .rv32im k 4
      ⟨.AUIPC (Reg.ofBitVec5 (rvRd word)) (.int64 (rvImmU word))⟩ .done).All post) :
    let q' := (rv32imFullStep q word).1
    q'.trapped = false ∧ ∃ k', post k' ∧ Rv32imRel img baseAddr q' k' := by
  have hop' : instrOpcode word = opcAuipc := hop
  dsimp only [execDecoded, Instr.interp, Operation.interp, MachineData.setReg, ConstExpr.interp!,
    Kraken.Effects.All, Config.rv32im, Config.bits] at hexec
  rw [rvImmU_shl12, BitVec.signExtend_eq, ← hrel.pcEq] at hexec
  have hq := rv32imFullStep_simple_reg q word (q.pc + immU word) halign
    (by simp only [decodeRv32imStrict, decodeRv32iStrict, dec_isMulDiv_false_of_ne hop', hop',
          beq_self_eq_true, Bool.or_true, Bool.true_or, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte])
    (dec_isEcall_false hop') (dec_isEbreak_false hop')
    (dec_isLoad_false hop') (dec_isStore_false hop')
    (dec_isJal_false hop') (dec_isJalr_false hop') (dec_isBranch_false hop')
    (by simp only [decodeRv32imStrict, decodeRv32iStrict, dec_isMulDiv_false_of_ne hop', hop',
          beq_self_eq_true, Bool.or_true, Bool.true_or, Bool.true_and, Bool.false_eq_true,
          ↓reduceIte]; rfl)
    (dec_auipc_wb q hop')
  rw [hq]
  exact ⟨rfl, _, hexec, rel_nextPc_setReg hrel (rvRd word) (q.pc + immU word) _ _ _⟩

private theorem execDecoded_jal {img : ByteArray} {baseAddr : BitVec 32}
    {word : BitVec 32} {q : Rv32FullState} {k : Kraken.RISCV.MachineState 32}
    {post : Kraken.RISCV.MachineState 32 → Prop}
    (hrel : Rv32imRel img baseAddr q k)
    (halign : q.pc.toNat % 4 = 0)
    (hop : rvOpcode word = opJal)
    (hexec : (execDecoded .rv32im k 4
      ⟨.JAL (Reg.ofBitVec5 (rvRd word)) (.int64 (rvImmJ word))⟩ .done).All post) :
    let q' := (rv32imFullStep q word).1
    q'.trapped = false ∧ ∃ k', post k' ∧ Rv32imRel img baseAddr q' k' := by
  have hop' : instrOpcode word = opcJal := hop
  dsimp only [execDecoded, Instr.interp, Operation.interp, MachineData.setReg,
    ConstExpr.evalBranchTarget, Kraken.Effects.All, Config.rv32im, Config.bits,
    Config.ialign, Xlen.bits] at hexec
  simp only [Bool.false_eq_true, ↓reduceIte] at hexec
  rw [int64_ofBitVec_zeroExtend_setWidth, ← hrel.pcEq] at hexec
  by_cases hal : ((k.pc + rvImmJ word).toBitVec.setWidth 32).toNat % 4 = 0
  · simp only [hal, ↓reduceIte] at hexec
    dsimp only [Kraken.Effects.All] at hexec
    have htgtEq : q.pc + immJ word = (k.pc + rvImmJ word).toBitVec.setWidth 32 := by
      rw [int64_add_setWidth32, ← hrel.pcEq, rvImmJ_setWidth32]
    have htgtNat : (q.pc + immJ word).toNat % 4 = 0 := by
      rw [htgtEq]; exact hal
    have hq := rv32imFullStep_jal_red q word halign htgtNat
      (by simp only [decodeRv32imStrict, decodeRv32iStrict, dec_isMulDiv_false_of_ne hop', hop',
            beq_self_eq_true, Bool.or_true, Bool.true_or, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte])
      (dec_isEcall_false hop') (dec_isEbreak_false hop')
      (dec_isLoad_false hop') (dec_isStore_false hop')
      (dec_isLui_false hop') (dec_isAuipc_false hop')
      (by simp only [decodeRv32imStrict, decodeRv32iStrict, dec_isMulDiv_false_of_ne hop', hop',
            beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])
      (by simp only [decodeRv32imStrict, decodeRv32iStrict, dec_isMulDiv_false_of_ne hop', hop',
            beq_self_eq_true, Bool.or_true, Bool.true_or, Bool.true_and, Bool.false_eq_true,
            ↓reduceIte]; rfl)
      (by have h1 : (opcJal == opcLui) = false := rfl
          have h2 : (opcJal == opcAuipc) = false := rfl
          simp only [decodeRv32imStrict, decodeRv32iStrict, dec_isMulDiv_false_of_ne hop', hop',
            h1, h2, beq_self_eq_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte])
    rw [hq]
    refine ⟨rfl, _, hexec, ?_⟩
    exact
      { notTrapped := rfl
        pcEq := by rw [int64_ofBitVec_zeroExtend_setWidth, htgtEq]
        pcBound := int64_ofBitVec_zeroExtend_lt _
        regsEq := regsEq_writeReg hrel.regsEq (rvRd word) (q.pc + 4#32)
        dmemEq := hrel.dmemEq
        codeEq := hrel.codeEq
        dmemDisjointCode := hrel.dmemDisjointCode }
  · simp only [hal, ↓reduceIte] at hexec
    exact hexec.elim

private theorem execDecoded_jalr {img : ByteArray} {baseAddr : BitVec 32}
    {word : BitVec 32} {q : Rv32FullState} {k : Kraken.RISCV.MachineState 32}
    {post : Kraken.RISCV.MachineState 32 → Prop}
    (hrel : Rv32imRel img baseAddr q k)
    (halign : q.pc.toNat % 4 = 0)
    (hop : rvOpcode word = opJalr)
    (hf3 : rvFunct3 word = 0#3)
    (hexec : (execDecoded .rv32im k 4
      ⟨.JALR (Reg.ofBitVec5 (rvRd word)) (Reg.ofBitVec5 (rvRs1 word)) (.int64 (rvImmI word))⟩
      .done).All post) :
    let q' := (rv32imFullStep q word).1
    q'.trapped = false ∧ ∃ k', post k' ∧ Rv32imRel img baseAddr q' k' := by
  have hop' : instrOpcode word = opcJalr := hop
  have hf3' : instrFunct3 word = 0#3 := hf3
  dsimp only [execDecoded, Instr.interp, Operation.interp, MachineData.setReg, ConstExpr.interp!,
    Kraken.Effects.All, Config.rv32im, Config.bits, Config.ialign, Xlen.bits] at hexec
  simp only [Bool.false_eq_true, ↓reduceIte] at hexec
  rw [int64_ofBitVec_zeroExtend_setWidth, ← hrel.pcEq, rvImmI_setWidth32,
    ← hrel.readReg_eq (rvRs1 word)] at hexec
  let tgt : BitVec 32 := (readReg q.regs (rvRs1 word) + immI word) &&& ~~~1#32
  by_cases hbit1 : tgt.getLsbD 1 = true
  · simp only [tgt] at hbit1
    simp only [hbit1, ↓reduceIte] at hexec
    exact hexec.elim
  · have hbit1' : ((readReg q.regs (rvRs1 word) + immI word) &&& ~~~1#32).getLsbD 1 = false :=
      Bool.eq_false_iff.mpr hbit1
    have hbit0 : tgt.toNat % 2 = 0 := by
      have h0 : tgt.getLsbD 0 = false := by simp [tgt]
      simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_zero,
        Nat.div_one, Nat.one_and_eq_mod_two, bne_eq_false_iff_eq] at h0
      exact h0
    have hdiv2 : (tgt.toNat / 2) % 2 = 0 := by
      have h1 : tgt.getLsbD 1 = false := hbit1'
      simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_one,
        Nat.one_and_eq_mod_two, bne_eq_false_iff_eq] at h1
      exact h1
    have hal : tgt.toNat % 4 = 0 := by omega
    have hal' : ((readReg q.regs (rvRs1 word) + immI word) &&& ~~~1#32).toNat % 4 = 0 := hal
    simp only [hbit1', hal', Bool.false_eq_true, ↓reduceIte] at hexec
    dsimp only [Kraken.Effects.All] at hexec
    have hq := rv32imFullStep_jalr_red q word halign hal
      (by simp only [decodeRv32imStrict, decodeRv32iStrict, dec_isMulDiv_false_of_ne hop', hop',
            hf3', beq_self_eq_true, Bool.true_and, Bool.or_true, Bool.true_or, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte])
      (dec_isEcall_false hop') (dec_isEbreak_false hop')
      (dec_isLoad_false hop') (dec_isStore_false hop')
      (dec_isLui_false hop') (dec_isAuipc_false hop') (dec_isJal_false hop')
      (by simp only [decodeRv32imStrict, decodeRv32iStrict, dec_isMulDiv_false_of_ne hop', hop',
            hf3', beq_self_eq_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte])
      (by simp only [decodeRv32imStrict, decodeRv32iStrict, dec_isMulDiv_false_of_ne hop', hop',
            hf3', beq_self_eq_true, Bool.true_and, Bool.or_true, Bool.true_or, Bool.false_eq_true,
            ↓reduceIte]; rfl)
      (dec_imm_eq_immI hop')
    rw [hq]
    refine ⟨rfl, _, hexec, ?_⟩
    exact
      { notTrapped := rfl
        pcEq := (int64_ofBitVec_zeroExtend_setWidth tgt).symm
        pcBound := int64_ofBitVec_zeroExtend_lt tgt
        regsEq := by
          dsimp only
          rw [int64_ofBitVec_zeroExtend_setWidth]
          exact regsEq_writeReg hrel.regsEq (rvRd word) (q.pc + 4#32)
        dmemEq := hrel.dmemEq
        codeEq := hrel.codeEq
        dmemDisjointCode := hrel.dmemDisjointCode }

private theorem execDecoded_branch_aux {img : ByteArray} {baseAddr : BitVec 32}
    {word : BitVec 32} {q : Rv32FullState} {k : Kraken.RISCV.MachineState 32}
    {post : Kraken.RISCV.MachineState 32 → Prop}
    (hrel : Rv32imRel img baseAddr q k)
    (halign : q.pc.toNat % 4 = 0)
    (hop : rvOpcode word = opBranch)
    (hf3Not2 : rvFunct3 word ≠ 2#3)
    (hf3Not3 : rvFunct3 word ≠ 3#3)
    (cond : Bool)
    (hcond : BranchOp.eval (BranchOp.ofBv (rvFunct3 word))
      (readReg q.regs (rvRs1 word)) (readReg q.regs (rvRs2 word)) = cond)
    (hexec :
      Kraken.Effects.All post
        (if cond = true then
          let tgt := (k.pc + rvImmB word).toBitVec.setWidth 32
          if tgt.toNat % 4 = 0 then
            .done ⟨k.data, Int64.ofBitVec (tgt.zeroExtend 64)⟩
          else .gp_unaligned tgt 4
        else
          .done ⟨k.data, Int64.ofBitVec (((k.pc.toBitVec.setWidth 32) + 4#32).zeroExtend 64)⟩)) :
    let q' := (rv32imFullStep q word).1
    q'.trapped = false ∧ ∃ k', post k' ∧ Rv32imRel img baseAddr q' k' := by
  have hop' : instrOpcode word = opcBranch := hop
  have hne2 : (instrFunct3 word != 2#3) = true := bne_iff_ne.mpr hf3Not2
  have hne3 : (instrFunct3 word != 3#3) = true := bne_iff_ne.mpr hf3Not3
  have hdBr : (decodeRv32imStrict word).base.branchOp = BranchOp.ofBv (rvFunct3 word) := by
    simp only [decodeRv32imStrict, decodeRv32iStrict, dec_isMulDiv_false_of_ne hop', hop',
      hne2, hne3, beq_self_eq_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte]; rfl
  have hIll : (decodeRv32imStrict word).base.isIllegal = false := by
    simp only [decodeRv32imStrict, decodeRv32iStrict, dec_isMulDiv_false_of_ne hop', hop',
      hne2, hne3, beq_self_eq_true, Bool.true_and, Bool.or_true, Bool.true_or, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
  have hIsBr : (decodeRv32imStrict word).base.isBranch = true := by
    simp only [decodeRv32imStrict, decodeRv32iStrict, dec_isMulDiv_false_of_ne hop', hop',
      hne2, hne3, beq_self_eq_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
  have hImm : (decodeRv32imStrict word).base.imm = immB word := by
    have h1 : (opcBranch == opcLui) = false := rfl
    have h2 : (opcBranch == opcAuipc) = false := rfl
    have h3 : (opcBranch == opcJal) = false := rfl
    simp only [decodeRv32imStrict, decodeRv32iStrict, dec_isMulDiv_false_of_ne hop', hop',
      h1, h2, h3, hne2, hne3, beq_self_eq_true, Bool.true_and, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte]
  cases cond
  · simp only [Bool.false_eq_true, ↓reduceIte] at hexec
    dsimp only [Kraken.Effects.All] at hexec
    have hq := rv32imFullStep_branch_red q word false halign (fun h => by cases h)
      hIll (dec_isEcall_false hop') (dec_isEbreak_false hop')
      (dec_isLoad_false hop') (dec_isStore_false hop')
      (dec_isJal_false hop') (dec_isJalr_false hop')
      hIsBr (dec_regWe_false hop') hImm (by rw [hdBr]; exact hcond)
    rw [hq]
    refine ⟨rfl, _, hexec, ?_⟩
    exact
      { notTrapped := rfl
        pcEq := by
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [int64_ofBitVec_zeroExtend_setWidth, hrel.pcEq]
        pcBound := int64_ofBitVec_zeroExtend_lt _
        regsEq := hrel.regsEq
        dmemEq := hrel.dmemEq
        codeEq := hrel.codeEq
        dmemDisjointCode := hrel.dmemDisjointCode }
  · simp only [↓reduceIte] at hexec
    by_cases hal : ((k.pc + rvImmB word).toBitVec.setWidth 32).toNat % 4 = 0
    · simp only [hal, ↓reduceIte] at hexec
      dsimp only [Kraken.Effects.All] at hexec
      have htgtEq : q.pc + immB word = (k.pc + rvImmB word).toBitVec.setWidth 32 := by
        rw [int64_add_setWidth32, ← hrel.pcEq, rvImmB_setWidth32]
      have htgtNat : (q.pc + immB word).toNat % 4 = 0 := by
        rw [htgtEq]; exact hal
      have hq := rv32imFullStep_branch_red q word true halign (fun _ => htgtNat)
        hIll (dec_isEcall_false hop') (dec_isEbreak_false hop')
        (dec_isLoad_false hop') (dec_isStore_false hop')
        (dec_isJal_false hop') (dec_isJalr_false hop')
        hIsBr (dec_regWe_false hop') hImm (by rw [hdBr]; exact hcond)
      rw [hq]
      refine ⟨rfl, _, hexec, ?_⟩
      exact
        { notTrapped := rfl
          pcEq := by simp only [↓reduceIte]; rw [int64_ofBitVec_zeroExtend_setWidth, htgtEq]
          pcBound := int64_ofBitVec_zeroExtend_lt _
          regsEq := hrel.regsEq
          dmemEq := hrel.dmemEq
          codeEq := hrel.codeEq
          dmemDisjointCode := hrel.dmemDisjointCode }
    · simp only [hal, ↓reduceIte] at hexec
      exact hexec.elim

private theorem execDecoded_branch {img : ByteArray} {baseAddr : BitVec 32}
    {word : BitVec 32} {ins : Instr} {q : Rv32FullState} {k : Kraken.RISCV.MachineState 32}
    {post : Kraken.RISCV.MachineState 32 → Prop}
    (hrel : Rv32imRel img baseAddr q k)
    (halign : q.pc.toNat % 4 = 0)
    (hop : rvOpcode word = opBranch)
    (hdec : decodeBranch word = some ins)
    (hexec : (execDecoded .rv32im k 4 ins .done).All post) :
    let q' := (rv32imFullStep q word).1
    q'.trapped = false ∧ ∃ k', post k' ∧ Rv32imRel img baseAddr q' k' := by
  unfold decodeBranch at hdec
  dsimp only at hdec
  by_cases hf0 : (rvFunct3 word == 0#3) = true
  · rw [ite_eq_left hf0] at hdec; cases hdec
    have hf3 : rvFunct3 word = 0#3 := beq_iff_eq.mp hf0
    dsimp only [execDecoded, Instr.interp, Operation.interp, ConstExpr.evalBranchTarget,
      Kraken.Effects.All, Config.rv32im, Config.bits, Config.ialign] at hexec
    simp only [Bool.false_eq_true, ↓reduceIte] at hexec
    rw [← hrel.readReg_eq (rvRs1 word), ← hrel.readReg_eq (rvRs2 word)] at hexec
    exact execDecoded_branch_aux hrel halign hop (by rw [hf3]; decide) (by rw [hf3]; decide)
      (readReg q.regs (rvRs1 word) == readReg q.regs (rvRs2 word)) (by rw [hf3]; rfl) hexec
  · rw [ite_eq_right hf0] at hdec
    by_cases hf1 : (rvFunct3 word == 1#3) = true
    · rw [ite_eq_left hf1] at hdec; cases hdec
      have hf3 : rvFunct3 word = 1#3 := beq_iff_eq.mp hf1
      dsimp only [execDecoded, Instr.interp, Operation.interp, ConstExpr.evalBranchTarget,
        Kraken.Effects.All, Config.rv32im, Config.bits, Config.ialign] at hexec
      simp only [Bool.false_eq_true, ↓reduceIte] at hexec
      rw [← hrel.readReg_eq (rvRs1 word), ← hrel.readReg_eq (rvRs2 word)] at hexec
      exact execDecoded_branch_aux hrel halign hop (by rw [hf3]; decide) (by rw [hf3]; decide)
        (readReg q.regs (rvRs1 word) != readReg q.regs (rvRs2 word)) (by rw [hf3]; rfl) hexec
    · rw [ite_eq_right hf1] at hdec
      by_cases hf4 : (rvFunct3 word == 4#3) = true
      · rw [ite_eq_left hf4] at hdec; cases hdec
        have hf3 : rvFunct3 word = 4#3 := beq_iff_eq.mp hf4
        dsimp only [execDecoded, Instr.interp, Operation.interp, ConstExpr.evalBranchTarget,
          Kraken.Effects.All, Config.rv32im, Config.bits, Config.ialign] at hexec
        simp only [Bool.false_eq_true, ↓reduceIte] at hexec
        rw [← hrel.readReg_eq (rvRs1 word), ← hrel.readReg_eq (rvRs2 word)] at hexec
        exact execDecoded_branch_aux hrel halign hop (by rw [hf3]; decide) (by rw [hf3]; decide)
          ((readReg q.regs (rvRs1 word)).slt (readReg q.regs (rvRs2 word))) (by rw [hf3]; rfl) hexec
      · rw [ite_eq_right hf4] at hdec
        by_cases hf5 : (rvFunct3 word == 5#3) = true
        · rw [ite_eq_left hf5] at hdec; cases hdec
          have hf3 : rvFunct3 word = 5#3 := beq_iff_eq.mp hf5
          dsimp only [execDecoded, Instr.interp, Operation.interp, ConstExpr.evalBranchTarget,
            Kraken.Effects.All, Config.rv32im, Config.bits, Config.ialign] at hexec
          simp only [Bool.false_eq_true, ↓reduceIte] at hexec
          rw [← hrel.readReg_eq (rvRs1 word), ← hrel.readReg_eq (rvRs2 word)] at hexec
          exact execDecoded_branch_aux hrel halign hop (by rw [hf3]; decide) (by rw [hf3]; decide)
            (!((readReg q.regs (rvRs1 word)).slt (readReg q.regs (rvRs2 word))))
            (by rw [hf3]; exact branchOp_eval_bge _ _) hexec
        · rw [ite_eq_right hf5] at hdec
          by_cases hf6 : (rvFunct3 word == 6#3) = true
          · rw [ite_eq_left hf6] at hdec; cases hdec
            have hf3 : rvFunct3 word = 6#3 := beq_iff_eq.mp hf6
            dsimp only [execDecoded, Instr.interp, Operation.interp, ConstExpr.evalBranchTarget,
              Kraken.Effects.All, Config.rv32im, Config.bits, Config.ialign] at hexec
            simp only [Bool.false_eq_true, ↓reduceIte] at hexec
            rw [← hrel.readReg_eq (rvRs1 word), ← hrel.readReg_eq (rvRs2 word)] at hexec
            exact execDecoded_branch_aux hrel halign hop (by rw [hf3]; decide) (by rw [hf3]; decide)
              ((readReg q.regs (rvRs1 word)).ult (readReg q.regs (rvRs2 word)))
              (by rw [hf3]; rfl) hexec
          · rw [ite_eq_right hf6] at hdec
            by_cases hf7 : (rvFunct3 word == 7#3) = true
            · rw [ite_eq_left hf7] at hdec; cases hdec
              have hf3 : rvFunct3 word = 7#3 := beq_iff_eq.mp hf7
              dsimp only [execDecoded, Instr.interp, Operation.interp, ConstExpr.evalBranchTarget,
                Kraken.Effects.All, Config.rv32im, Config.bits, Config.ialign] at hexec
              simp only [Bool.false_eq_true, ↓reduceIte] at hexec
              rw [← hrel.readReg_eq (rvRs1 word), ← hrel.readReg_eq (rvRs2 word)] at hexec
              exact execDecoded_branch_aux hrel halign hop
                (by rw [hf3]; decide) (by rw [hf3]; decide)
                (!((readReg q.regs (rvRs1 word)).ult (readReg q.regs (rvRs2 word))))
                (by rw [hf3]; exact branchOp_eval_bgeu _ _) hexec
            · rw [ite_eq_right hf7] at hdec; cases hdec

private theorem execDecoded_load {img : ByteArray} {baseAddr : BitVec 32}
    {word : BitVec 32} {ins : Instr} {q : Rv32FullState} {k : Kraken.RISCV.MachineState 32}
    {post : Kraken.RISCV.MachineState 32 → Prop}
    (hrel : Rv32imRel img baseAddr q k)
    (halign : q.pc.toNat % 4 = 0)
    (hop : rvOpcode word = opLoad)
    (hdec : decodeLoad .RV32 word = some ins)
    (hexec : (execDecoded .rv32im k 4 ins .done).All post) :
    let q' := (rv32imFullStep q word).1
    q'.trapped = false ∧ ∃ k', post k' ∧ Rv32imRel img baseAddr q' k' := by
  have hop' : instrOpcode word = opcLoad := hop
  let addr : BitVec 32 := readReg q.regs (rvRs1 word) + immI word
  letI : Kraken.Labels := ⟨fun _ => none⟩
  have haddrEval :
      ({ base := Reg.ofBitVec5 (rvRs1 word), offset := .int64 (rvImmI word) } : MemExpr).eval
        k.data.regs ⟨k.pc, Int64.ofBitVec (((k.pc.toBitVec.setWidth 32) + 4#32).zeroExtend 64)⟩ =
      addr := by
    simp only [MemExpr.eval, ConstExpr.interp!, ← hrel.readReg_eq (rvRs1 word),
      rvImmI_setWidth32, addr]
  have hloadRed (hf3Valid : (instrFunct3 word == 0#3 || instrFunct3 word == 1#3 ||
      instrFunct3 word == 2#3 || instrFunct3 word == 4#3 || instrFunct3 word == 5#3) = true)
      (hmis : memAddrMisaligned ((rvFunct3 word).extractLsb' 0 2) addr = false) :=
    rv32imFullStep_load_red q word halign
      (by simp only [decodeRv32imStrict, decodeRv32iStrict, dec_isMulDiv_false_of_ne hop', hop',
            hf3Valid, beq_self_eq_true, Bool.true_and, Bool.or_true, Bool.true_or, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte])
      (dec_isEcall_false hop') (dec_isEbreak_false hop')
      (by simp only [decodeRv32imStrict, decodeRv32iStrict, dec_isMulDiv_false_of_ne hop', hop',
            hf3Valid, beq_self_eq_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte])
      (dec_isStore_false hop') (dec_isLui_false hop') (dec_isAuipc_false hop')
      (dec_isJal_false hop') (dec_isJalr_false hop') (dec_isBranch_false hop')
      (by simp only [decodeRv32imStrict, decodeRv32iStrict, dec_isMulDiv_false_of_ne hop', hop',
            hf3Valid, beq_self_eq_true, Bool.true_and, Bool.or_true, Bool.false_eq_true,
            ↓reduceIte]; rfl)
      (dec_imm_eq_immI hop')
      hmis
  unfold decodeLoad at hdec
  dsimp only at hdec
  by_cases hf0 : (rvFunct3 word == 0#3) = true
  · rw [ite_eq_left hf0] at hdec; cases hdec
    have hf3 : instrFunct3 word = 0#3 := beq_iff_eq.mp hf0
    dsimp only [execDecoded, Instr.interp, Operation.interp, MachineData.load, MachineData.setReg,
      isAligned, Kraken.Effects.All, Config.rv32im, Config.bits, MemWidth.bytes,
      MemWidth.bits] at hexec
    simp only [haddrEval, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Kraken.Effects.All_require_read_access] at hexec
    cases hl : Mem.loadInt k.data.dmem addr 1 with
    | none => rw [hl] at hexec; exact hexec.elim
    | some i =>
      rw [hl] at hexec
      dsimp only [Kraken.Effects.All] at hexec
      rw [loadInt_W8_eq hrel.dmemEq hl, ← hrel.pcEq] at hexec
      have hq := hloadRed (by simp [hf3])
        (by simp [show rvFunct3 word = 0#3 from hf3, memAddrMisaligned])
      rw [hq, show rvFunct3 word = 0#3 from hf3]
      exact ⟨rfl, _, hexec, rel_nextPc_setReg hrel (rvRd word) _ _ _ _⟩
  · rw [ite_eq_right hf0] at hdec
    by_cases hf1 : (rvFunct3 word == 1#3) = true
    · rw [ite_eq_left hf1] at hdec; cases hdec
      have hf3 : instrFunct3 word = 1#3 := beq_iff_eq.mp hf1
      dsimp only [execDecoded, Instr.interp, Operation.interp, MachineData.load, MachineData.setReg,
        isAligned, Kraken.Effects.All, Config.rv32im, Config.bits, MemWidth.bytes,
        MemWidth.bits] at hexec
      rw [haddrEval] at hexec
      by_cases hlsb : addr.getLsbD 0 = true
      · simp only [hlsb, Bool.not_true, Bool.not_false, ↓reduceIte] at hexec
        exact hexec.elim
      · have hlsbF : addr.getLsbD 0 = false := Bool.eq_false_iff.mpr hlsb
        simp only [hlsbF, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Kraken.Effects.All_require_read_access] at hexec
        cases hl : Mem.loadInt k.data.dmem addr 2 with
        | none => rw [hl] at hexec; exact hexec.elim
        | some i =>
          rw [hl] at hexec
          dsimp only [Kraken.Effects.All] at hexec
          rw [loadInt_W16_eq hrel.dmemEq hl, ← hrel.pcEq] at hexec
          have hmis : (addr.extractLsb' 0 1 != 0#1) = false := by
            rw [extractLsb'_0_1_bne_iff_getLsbD, hlsbF]
          have hq := hloadRed (by simp [hf3])
            (by simp [show rvFunct3 word = 1#3 from hf3, memAddrMisaligned, hmis])
          rw [hq, show rvFunct3 word = 1#3 from hf3]
          exact ⟨rfl, _, hexec, rel_nextPc_setReg hrel (rvRd word) _ _ _ _⟩
    · rw [ite_eq_right hf1] at hdec
      by_cases hf2 : (rvFunct3 word == 2#3) = true
      · rw [ite_eq_left hf2] at hdec; cases hdec
        have hf3 : instrFunct3 word = 2#3 := beq_iff_eq.mp hf2
        dsimp only [execDecoded, Instr.interp, Operation.interp, MachineData.load,
          MachineData.setReg, isAligned, Kraken.Effects.All, Config.rv32im, Config.bits,
          MemWidth.bytes, MemWidth.bits] at hexec
        rw [haddrEval] at hexec
        by_cases hal : (addr.extractLsb' 0 2 == 0#2) = true
        · simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Kraken.Effects.All_require_read_access] at hexec
          cases hl : Mem.loadInt k.data.dmem addr 4 with
          | none => rw [hl] at hexec; exact hexec.elim
          | some i =>
            rw [hl] at hexec
            dsimp only [Kraken.Effects.All] at hexec
            rw [loadInt_W32_eq hrel.dmemEq hl, BitVec.signExtend_eq, ← hrel.pcEq] at hexec
            have hmis : (addr.extractLsb' 0 2 != 0#2) = false := by
              rw [beq_iff_eq.mp hal]; rfl
            have hq := hloadRed (by simp [hf3])
              (by simp [show rvFunct3 word = 2#3 from hf3, memAddrMisaligned, hmis])
            rw [hq, show rvFunct3 word = 2#3 from hf3]
            exact ⟨rfl, _, hexec, rel_nextPc_setReg hrel (rvRd word) _ _ _ _⟩
        · have halF : (addr.extractLsb' 0 2 == 0#2) = false := Bool.eq_false_iff.mpr hal
          simp only [halF, Bool.not_false, ↓reduceIte] at hexec
          exact hexec.elim
      · rw [ite_eq_right hf2] at hdec
        by_cases hf3 : (rvFunct3 word == 3#3) = true
        · rw [ite_eq_left hf3] at hdec; cases hdec
        · rw [ite_eq_right hf3] at hdec
          by_cases hf4 : (rvFunct3 word == 4#3) = true
          · rw [ite_eq_left hf4] at hdec; cases hdec
            have hf3eq : instrFunct3 word = 4#3 := beq_iff_eq.mp hf4
            dsimp only [execDecoded, Instr.interp, Operation.interp, MachineData.load,
              MachineData.setReg, isAligned, Kraken.Effects.All, Config.rv32im, Config.bits,
              MemWidth.bytes, MemWidth.bits] at hexec
            simp only [haddrEval, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              Kraken.Effects.All_require_read_access] at hexec
            cases hl : Mem.loadInt k.data.dmem addr 1 with
            | none => rw [hl] at hexec; exact hexec.elim
            | some i =>
              rw [hl] at hexec
              dsimp only [Kraken.Effects.All] at hexec
              rw [loadInt_W8_eq hrel.dmemEq hl, ← hrel.pcEq] at hexec
              have hq := hloadRed (by simp [hf3eq])
                (by simp [show rvFunct3 word = 4#3 from hf3eq, memAddrMisaligned])
              rw [hq, show rvFunct3 word = 4#3 from hf3eq]
              exact ⟨rfl, _, hexec, rel_nextPc_setReg hrel (rvRd word) _ _ _ _⟩
          · rw [ite_eq_right hf4] at hdec
            by_cases hf5 : (rvFunct3 word == 5#3) = true
            · rw [ite_eq_left hf5] at hdec; cases hdec
              have hf3eq : instrFunct3 word = 5#3 := beq_iff_eq.mp hf5
              dsimp only [execDecoded, Instr.interp, Operation.interp, MachineData.load,
                MachineData.setReg, isAligned, Kraken.Effects.All, Config.rv32im, Config.bits,
                MemWidth.bytes, MemWidth.bits] at hexec
              rw [haddrEval] at hexec
              by_cases hlsb : addr.getLsbD 0 = true
              · simp only [hlsb, Bool.not_true, Bool.not_false, ↓reduceIte] at hexec
                exact hexec.elim
              · have hlsbF : addr.getLsbD 0 = false := Bool.eq_false_iff.mpr hlsb
                simp only [hlsbF, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  Kraken.Effects.All_require_read_access] at hexec
                cases hl : Mem.loadInt k.data.dmem addr 2 with
                | none => rw [hl] at hexec; exact hexec.elim
                | some i =>
                  rw [hl] at hexec
                  dsimp only [Kraken.Effects.All] at hexec
                  rw [loadInt_W16_eq hrel.dmemEq hl, ← hrel.pcEq] at hexec
                  have hmis : (addr.extractLsb' 0 1 != 0#1) = false := by
                    rw [extractLsb'_0_1_bne_iff_getLsbD, hlsbF]
                  have hq := hloadRed (by simp [hf3eq])
                    (by simp [show rvFunct3 word = 5#3 from hf3eq, memAddrMisaligned, hmis])
                  rw [hq, show rvFunct3 word = 5#3 from hf3eq]
                  exact ⟨rfl, _, hexec, rel_nextPc_setReg hrel (rvRd word) _ _ _ _⟩
            · rw [ite_eq_right hf5] at hdec
              by_cases hf6 : (rvFunct3 word == 6#3) = true
              · rw [ite_eq_left hf6] at hdec; cases hdec
              · rw [ite_eq_right hf6] at hdec; cases hdec

private theorem execDecoded_store {img : ByteArray} {baseAddr : BitVec 32}
    {word : BitVec 32} {ins : Instr} {q : Rv32FullState} {k : Kraken.RISCV.MachineState 32}
    {post : Kraken.RISCV.MachineState 32 → Prop}
    (hrel : Rv32imRel img baseAddr q k)
    (halign : q.pc.toNat % 4 = 0)
    (hop : rvOpcode word = opStore)
    (hdec : decodeStore .RV32 word = some ins)
    (hexec : (execDecoded .rv32im k 4 ins .done).All post) :
    let q' := (rv32imFullStep q word).1
    q'.trapped = false ∧ ∃ k', post k' ∧ Rv32imRel img baseAddr q' k' := by
  have hop' : instrOpcode word = opcStore := hop
  let addr : BitVec 32 := readReg q.regs (rvRs1 word) + immS word
  let rs2Val : BitVec 32 := readReg q.regs (rvRs2 word)
  letI : Kraken.Labels := ⟨fun _ => none⟩
  have haddrEval :
      ({ base := Reg.ofBitVec5 (rvRs1 word), offset := .int64 (rvImmS word) } : MemExpr).eval
        k.data.regs ⟨k.pc, Int64.ofBitVec (((k.pc.toBitVec.setWidth 32) + 4#32).zeroExtend 64)⟩ =
      addr := by
    simp only [MemExpr.eval, ConstExpr.interp!, ← hrel.readReg_eq (rvRs1 word),
      rvImmS_setWidth32, addr]
  have hstoreRed (hf3Valid : (instrFunct3 word == 0#3 || instrFunct3 word == 1#3 ||
      instrFunct3 word == 2#3) = true)
      (hmis : memAddrMisaligned ((rvFunct3 word).extractLsb' 0 2) addr = false) :=
    rv32imFullStep_store_red q word halign
      (by simp only [decodeRv32imStrict, decodeRv32iStrict, dec_isMulDiv_false_of_ne hop', hop',
            hf3Valid, beq_self_eq_true, Bool.true_and, Bool.or_true, Bool.true_or, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte])
      (dec_isEcall_false hop') (dec_isEbreak_false hop')
      (dec_isLoad_false hop')
      (by simp only [decodeRv32imStrict, decodeRv32iStrict, dec_isMulDiv_false_of_ne hop', hop',
            hf3Valid, beq_self_eq_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte])
      (dec_isJal_false hop') (dec_isJalr_false hop') (dec_isBranch_false hop')
      (dec_regWe_false hop')
      (by have h1 : (opcStore == opcLui) = false := rfl
          have h2 : (opcStore == opcAuipc) = false := rfl
          have h3 : (opcStore == opcJal) = false := rfl
          have h4 : (opcStore == opcBranch) = false := rfl
          simp only [decodeRv32imStrict, decodeRv32iStrict, dec_isMulDiv_false_of_ne hop', hop',
            h1, h2, h3, h4, hf3Valid, beq_self_eq_true, Bool.true_and, Bool.false_and,
            Bool.false_or, Bool.false_eq_true, ↓reduceIte])
      hmis
  unfold decodeStore at hdec
  dsimp only at hdec
  by_cases hf0 : (rvFunct3 word == 0#3) = true
  · rw [ite_eq_left hf0] at hdec; cases hdec
    have hf3 : instrFunct3 word = 0#3 := beq_iff_eq.mp hf0
    dsimp only [execDecoded, Instr.interp, Operation.interp, MachineData.store, isAligned,
      Kraken.Effects.All, Config.rv32im, Config.bits, MemWidth.bytes, MemWidth.bits] at hexec
    simp only [haddrEval, ← hrel.readReg_eq (rvRs2 word), Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, Kraken.Effects.All_require_write_access] at hexec
    cases hl : Mem.loadInt k.data.dmem addr 1 with
    | none => rw [hl] at hexec; exact hexec.elim
    | some i =>
      rw [hl] at hexec
      dsimp only [Kraken.Effects.All] at hexec
      obtain ⟨hdmem', hcode', hdisj'⟩ :=
        store_preserves_mem_rel hrel.dmemEq hrel.codeEq hrel.dmemDisjointCode rs2Val (mw := .W8)
          (Or.inl rfl) hl
      have hq := hstoreRed (by simp [hf3])
        (by simp [show rvFunct3 word = 0#3 from hf3, memAddrMisaligned])
      rw [hq, show rvFunct3 word = 0#3 from hf3]
      refine ⟨rfl, _, hexec, ?_⟩
      exact
        { notTrapped := rfl
          pcEq := by rw [int64_ofBitVec_zeroExtend_setWidth, hrel.pcEq]
          pcBound := int64_ofBitVec_zeroExtend_lt _
          regsEq := hrel.regsEq
          dmemEq := hdmem'
          codeEq := hcode'
          dmemDisjointCode := hdisj' }
  · rw [ite_eq_right hf0] at hdec
    by_cases hf1 : (rvFunct3 word == 1#3) = true
    · rw [ite_eq_left hf1] at hdec; cases hdec
      have hf3 : instrFunct3 word = 1#3 := beq_iff_eq.mp hf1
      dsimp only [execDecoded, Instr.interp, Operation.interp, MachineData.store, isAligned,
        Kraken.Effects.All, Config.rv32im, Config.bits, MemWidth.bytes, MemWidth.bits] at hexec
      rw [haddrEval, ← hrel.readReg_eq (rvRs2 word)] at hexec
      by_cases hlsb : addr.getLsbD 0 = true
      · simp only [hlsb, Bool.not_true, Bool.not_false, ↓reduceIte] at hexec
        exact hexec.elim
      · have hlsbF : addr.getLsbD 0 = false := Bool.eq_false_iff.mpr hlsb
        simp only [hlsbF, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Kraken.Effects.All_require_write_access] at hexec
        cases hl : Mem.loadInt k.data.dmem addr 2 with
        | none => rw [hl] at hexec; exact hexec.elim
        | some i =>
          rw [hl] at hexec
          dsimp only [Kraken.Effects.All] at hexec
          obtain ⟨hdmem', hcode', hdisj'⟩ :=
            store_preserves_mem_rel hrel.dmemEq hrel.codeEq hrel.dmemDisjointCode rs2Val
              (mw := .W16)
              (Or.inr (Or.inl rfl)) hl
          have hmis : (addr.extractLsb' 0 1 != 0#1) = false := by
            rw [extractLsb'_0_1_bne_iff_getLsbD, hlsbF]
          have hq := hstoreRed (by simp [hf3])
            (by simp [show rvFunct3 word = 1#3 from hf3, memAddrMisaligned, hmis])
          rw [hq, show rvFunct3 word = 1#3 from hf3]
          refine ⟨rfl, _, hexec, ?_⟩
          exact
            { notTrapped := rfl
              pcEq := by rw [int64_ofBitVec_zeroExtend_setWidth, hrel.pcEq]
              pcBound := int64_ofBitVec_zeroExtend_lt _
              regsEq := hrel.regsEq
              dmemEq := hdmem'
              codeEq := hcode'
              dmemDisjointCode := hdisj' }
    · rw [ite_eq_right hf1] at hdec
      by_cases hf2 : (rvFunct3 word == 2#3) = true
      · rw [ite_eq_left hf2] at hdec; cases hdec
        have hf3 : instrFunct3 word = 2#3 := beq_iff_eq.mp hf2
        dsimp only [execDecoded, Instr.interp, Operation.interp, MachineData.store, isAligned,
          Kraken.Effects.All, Config.rv32im, Config.bits, MemWidth.bytes, MemWidth.bits] at hexec
        rw [haddrEval, ← hrel.readReg_eq (rvRs2 word)] at hexec
        by_cases hal : (addr.extractLsb' 0 2 == 0#2) = true
        · simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Kraken.Effects.All_require_write_access] at hexec
          cases hl : Mem.loadInt k.data.dmem addr 4 with
          | none => rw [hl] at hexec; exact hexec.elim
          | some i =>
            rw [hl] at hexec
            dsimp only [Kraken.Effects.All] at hexec
            obtain ⟨hdmem', hcode', hdisj'⟩ :=
              store_preserves_mem_rel hrel.dmemEq hrel.codeEq hrel.dmemDisjointCode rs2Val
                (mw := .W32)
                (Or.inr (Or.inr rfl)) hl
            have hmis : (addr.extractLsb' 0 2 != 0#2) = false := by
              rw [beq_iff_eq.mp hal]; rfl
            have hq := hstoreRed (by simp [hf3])
              (by simp [show rvFunct3 word = 2#3 from hf3, memAddrMisaligned, hmis])
            rw [hq, show rvFunct3 word = 2#3 from hf3]
            refine ⟨rfl, _, hexec, ?_⟩
            exact
              { notTrapped := rfl
                pcEq := by rw [int64_ofBitVec_zeroExtend_setWidth, hrel.pcEq]
                pcBound := int64_ofBitVec_zeroExtend_lt _
                regsEq := hrel.regsEq
                dmemEq := hdmem'
                codeEq := hcode'
                dmemDisjointCode := hdisj' }
        · have halF : (addr.extractLsb' 0 2 == 0#2) = false := Bool.eq_false_iff.mpr hal
          simp only [halF, Bool.not_false, ↓reduceIte] at hexec
          exact hexec.elim
      · rw [ite_eq_right hf2] at hdec
        by_cases hf3 : (rvFunct3 word == 3#3) = true
        · rw [ite_eq_left hf3] at hdec; cases hdec
        · rw [ite_eq_right hf3] at hdec; cases hdec

private theorem execDecoded_opImm {img : ByteArray} {baseAddr : BitVec 32}
    {word : BitVec 32} {ins : Instr} {q : Rv32FullState} {k : Kraken.RISCV.MachineState 32}
    {post : Kraken.RISCV.MachineState 32 → Prop}
    (hrel : Rv32imRel img baseAddr q k)
    (halign : q.pc.toNat % 4 = 0)
    (hop : rvOpcode word = opImm)
    (hdec : decodeOpImm .RV32 word = some ins)
    (hexec : (execDecoded .rv32im k 4 ins .done).All post) :
    let q' := (rv32imFullStep q word).1
    q'.trapped = false ∧ ∃ k', post k' ∧ Rv32imRel img baseAddr q' k' := by
  have hop' : instrOpcode word = opcOpImm := hop
  have hopImmRed (hValid : (if instrFunct3 word == 1#3 then instrFunct7 word == 0x00#7
      else if instrFunct3 word == 5#3 then
        (instrFunct7 word == 0x00#7 || instrFunct7 word == 0x20#7)
      else true) = true) (op : AluOp) (val : BitVec 32)
      (hOp : AluOp.ofBv
        (BitVec.ofBool (instrFunct3 word == 5#3 && instrFunct7 word == 0x20#7) ++
          instrFunct3 word) = op)
      (hVal : AluOp.eval op (readReg q.regs (rvRs1 word)) (immI word) = val) :
      (rv32imFullStep q word).1 =
        { pc := q.pc + 4#32
          regs := if rvRd word != 0#5 then writeReg q.regs (rvRd word) val else q.regs
          mem := q.mem, mtvec := q.mtvec, mepc := q.mepc, mcause := q.mcause,
          mtval := q.mtval, trapped := false } := by
    apply rv32imFullStep_simple_reg q word val halign
    · simp only [decodeRv32imStrict, decodeRv32iStrict, dec_isMulDiv_false_of_ne hop', hop',
        hValid, beq_self_eq_true, Bool.true_and, Bool.or_true, Bool.true_or, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]
    · exact dec_isEcall_false hop'
    · exact dec_isEbreak_false hop'
    · exact dec_isLoad_false hop'
    · exact dec_isStore_false hop'
    · exact dec_isJal_false hop'
    · exact dec_isJalr_false hop'
    · exact dec_isBranch_false hop'
    · simp only [decodeRv32imStrict, decodeRv32iStrict, dec_isMulDiv_false_of_ne hop', hop',
        hValid, beq_self_eq_true, Bool.true_and, Bool.or_true, Bool.true_or, Bool.false_eq_true,
        ↓reduceIte]; rfl
    · have hne1 : (opcOpImm == opcOp) = false := rfl
      have hne2 : (opcOpImm == opcBranch) = false := rfl
      have hne3 : (opcOpImm == opcLui) = false := rfl
      have hne4 : (opcOpImm == opcAuipc) = false := rfl
      have hne5 : (opcOpImm == opcJal) = false := rfl
      have hne6 : (opcOpImm == opcStore) = false := rfl
      simp only [decodeRv32imStrict, decodeRv32iStrict, dec_isMulDiv_false_of_ne hop', hop',
        hValid, hne1, hne2, hne3, hne4, hne5, hne6, beq_self_eq_true, Bool.true_and,
        Bool.false_and, Bool.false_or, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hOp]
      exact hVal
  unfold decodeOpImm at hdec
  dsimp only at hdec
  by_cases hf0 : (rvFunct3 word == 0#3) = true
  · rw [ite_eq_left hf0] at hdec; cases hdec
    have hf3 : instrFunct3 word = 0#3 := beq_iff_eq.mp hf0
    dsimp only [execDecoded, Instr.interp, Operation.interp, MachineData.setReg, ConstExpr.interp!,
      Kraken.Effects.All, Config.rv32im, Config.bits, Xlen.bits] at hexec
    simp only [← hrel.readReg_eq (rvRs1 word), rvImmI_setWidth32, ← hrel.pcEq] at hexec
    rw [hopImmRed (by simp [hf3]) .add _
      (by rw [hf3, show (0#3 == 5#3) = false from rfl, Bool.false_and]; rfl) rfl]
    exact ⟨rfl, _, hexec, rel_nextPc_setReg hrel (rvRd word) _ _ _ _⟩
  · rw [ite_eq_right hf0] at hdec
    by_cases hf2 : (rvFunct3 word == 2#3) = true
    · rw [ite_eq_left hf2] at hdec; cases hdec
      have hf3 : instrFunct3 word = 2#3 := beq_iff_eq.mp hf2
      dsimp only [execDecoded, Instr.interp, Operation.interp, MachineData.setReg,
        ConstExpr.interp!, Kraken.Effects.All, Config.rv32im, Config.bits, Xlen.bits] at hexec
      simp only [← hrel.readReg_eq (rvRs1 word), rvImmI_setWidth32, ← hrel.pcEq] at hexec
      rw [hopImmRed (by simp [hf3]) .slt _
        (by rw [hf3, show (2#3 == 5#3) = false from rfl, Bool.false_and]; rfl) rfl]
      exact ⟨rfl, _, hexec, rel_nextPc_setReg hrel (rvRd word) _ _ _ _⟩
    · rw [ite_eq_right hf2] at hdec
      by_cases hf3 : (rvFunct3 word == 3#3) = true
      · rw [ite_eq_left hf3] at hdec; cases hdec
        have hf3e : instrFunct3 word = 3#3 := beq_iff_eq.mp hf3
        dsimp only [execDecoded, Instr.interp, Operation.interp, MachineData.setReg,
          ConstExpr.interp!, Kraken.Effects.All, Config.rv32im, Config.bits, Xlen.bits] at hexec
        simp only [← hrel.readReg_eq (rvRs1 word), rvImmI_setWidth32, ← hrel.pcEq] at hexec
        rw [hopImmRed (by simp [hf3e]) .sltu _
          (by rw [hf3e, show (3#3 == 5#3) = false from rfl, Bool.false_and]; rfl) rfl]
        exact ⟨rfl, _, hexec, rel_nextPc_setReg hrel (rvRd word) _ _ _ _⟩
      · rw [ite_eq_right hf3] at hdec
        by_cases hf4 : (rvFunct3 word == 4#3) = true
        · rw [ite_eq_left hf4] at hdec; cases hdec
          have hf3e : instrFunct3 word = 4#3 := beq_iff_eq.mp hf4
          dsimp only [execDecoded, Instr.interp, Operation.interp, MachineData.setReg,
            ConstExpr.interp!, Kraken.Effects.All, Config.rv32im, Config.bits, Xlen.bits] at hexec
          simp only [← hrel.readReg_eq (rvRs1 word), rvImmI_setWidth32, ← hrel.pcEq] at hexec
          rw [hopImmRed (by simp [hf3e]) .xor _
            (by rw [hf3e, show (4#3 == 5#3) = false from rfl, Bool.false_and]; rfl) rfl]
          exact ⟨rfl, _, hexec, rel_nextPc_setReg hrel (rvRd word) _ _ _ _⟩
        · rw [ite_eq_right hf4] at hdec
          by_cases hf6 : (rvFunct3 word == 6#3) = true
          · rw [ite_eq_left hf6] at hdec; cases hdec
            have hf3e : instrFunct3 word = 6#3 := beq_iff_eq.mp hf6
            dsimp only [execDecoded, Instr.interp, Operation.interp, MachineData.setReg,
              ConstExpr.interp!, Kraken.Effects.All, Config.rv32im, Config.bits,
              Xlen.bits] at hexec
            simp only [← hrel.readReg_eq (rvRs1 word), rvImmI_setWidth32, ← hrel.pcEq] at hexec
            rw [hopImmRed (by simp [hf3e]) .or _
              (by rw [hf3e, show (6#3 == 5#3) = false from rfl, Bool.false_and]; rfl) rfl]
            exact ⟨rfl, _, hexec, rel_nextPc_setReg hrel (rvRd word) _ _ _ _⟩
          · rw [ite_eq_right hf6] at hdec
            by_cases hf7 : (rvFunct3 word == 7#3) = true
            · rw [ite_eq_left hf7] at hdec; cases hdec
              have hf3e : instrFunct3 word = 7#3 := beq_iff_eq.mp hf7
              dsimp only [execDecoded, Instr.interp, Operation.interp, MachineData.setReg,
                ConstExpr.interp!, Kraken.Effects.All, Config.rv32im, Config.bits,
                Xlen.bits] at hexec
              simp only [← hrel.readReg_eq (rvRs1 word), rvImmI_setWidth32, ← hrel.pcEq] at hexec
              rw [hopImmRed (by simp [hf3e]) .and _
                (by rw [hf3e, show (7#3 == 5#3) = false from rfl, Bool.false_and]; rfl) rfl]
              exact ⟨rfl, _, hexec, rel_nextPc_setReg hrel (rvRd word) _ _ _ _⟩
            · rw [ite_eq_right hf7] at hdec
              by_cases hf1 : (rvFunct3 word == 1#3) = true
              · rw [ite_eq_left hf1] at hdec
                by_cases hf7z : (rvFunct7 word == 0#7) = true
                · rw [ite_eq_left hf7z] at hdec; cases hdec
                  have hf3e : instrFunct3 word = 1#3 := beq_iff_eq.mp hf1
                  have hf7e : instrFunct7 word = 0x00#7 := beq_iff_eq.mp hf7z
                  have hlt32 : (word.extractLsb' 20 5).toNat < 32 :=
                    (word.extractLsb' 20 5).isLt
                  dsimp only [execDecoded, Instr.interp, Operation.interp, MachineData.setReg,
                    Kraken.Effects.All, Config.rv32im, Config.bits, Xlen.bits] at hexec
                  simp only [decide_eq_true hlt32] at hexec
                  dsimp only [Kraken.Effects.All] at hexec
                  rw [← hrel.readReg_eq (rvRs1 word), ← hrel.pcEq] at hexec
                  rw [hopImmRed (by simp [hf3e, hf7e]) .sll _
                    (by rw [hf3e, show (1#3 == 5#3) = false from rfl, Bool.false_and]; rfl)
                    (by simp only [AluOp.eval, shamt_immI]; rfl)]
                  exact ⟨rfl, _, hexec, rel_nextPc_setReg hrel (rvRd word) _ _ _ _⟩
                · rw [ite_eq_right hf7z] at hdec; cases hdec
              · rw [ite_eq_right hf1] at hdec
                by_cases hf5 : (rvFunct3 word == 5#3) = true
                · rw [ite_eq_left hf5] at hdec
                  have hf3e : instrFunct3 word = 5#3 := beq_iff_eq.mp hf5
                  have hlt32 : (word.extractLsb' 20 5).toNat < 32 :=
                    (word.extractLsb' 20 5).isLt
                  by_cases hf7z : (rvFunct7 word == 0#7) = true
                  · rw [ite_eq_left hf7z] at hdec; cases hdec
                    have hf7e : instrFunct7 word = 0x00#7 := beq_iff_eq.mp hf7z
                    dsimp only [execDecoded, Instr.interp, Operation.interp, MachineData.setReg,
                      Kraken.Effects.All, Config.rv32im, Config.bits, Xlen.bits] at hexec
                    simp only [decide_eq_true hlt32] at hexec
                    dsimp only [Kraken.Effects.All] at hexec
                    rw [← hrel.readReg_eq (rvRs1 word), ← hrel.pcEq] at hexec
                    rw [hopImmRed (by simp [hf3e, hf7e]) .srl _ (by rw [hf3e, hf7e]; rfl)
                      (by simp only [AluOp.eval, shamt_immI]; rfl)]
                    exact ⟨rfl, _, hexec, rel_nextPc_setReg hrel (rvRd word) _ _ _ _⟩
                  · rw [ite_eq_right hf7z] at hdec
                    by_cases hf7a : (rvFunct7 word == 0b0100000#7) = true
                    · rw [ite_eq_left hf7a] at hdec; cases hdec
                      have hf7e : instrFunct7 word = 0x20#7 := beq_iff_eq.mp hf7a
                      dsimp only [execDecoded, Instr.interp, Operation.interp, MachineData.setReg,
                        Kraken.Effects.All, Config.rv32im, Config.bits, Xlen.bits] at hexec
                      simp only [decide_eq_true hlt32] at hexec
                      dsimp only [Kraken.Effects.All] at hexec
                      rw [← hrel.readReg_eq (rvRs1 word), ← hrel.pcEq] at hexec
                      rw [hopImmRed (by simp [hf3e, hf7e]) .sra _ (by rw [hf3e, hf7e]; rfl)
                        (by simp only [AluOp.eval, shamt_immI]; rfl)]
                      exact ⟨rfl, _, hexec, rel_nextPc_setReg hrel (rvRd word) _ _ _ _⟩
                    · rw [ite_eq_right hf7a] at hdec; cases hdec
                · rw [ite_eq_right hf5] at hdec; cases hdec

private theorem bv3_cases (x : BitVec 3) :
    x = 0#3 ∨ x = 1#3 ∨ x = 2#3 ∨ x = 3#3 ∨ x = 4#3 ∨ x = 5#3 ∨ x = 6#3 ∨ x = 7#3 := by
  have hlt : x.toNat < 8 := x.isLt
  have hmk : BitVec.ofNat 3 x.toNat = x := BitVec.eq_of_toNat_eq (by simp)
  rw [← hmk]
  match x.toNat, hlt with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | 5, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  | 6, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  | 7, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))

private theorem execDecoded_opReg {img : ByteArray} {baseAddr : BitVec 32}
    {word : BitVec 32} {ins : Instr} {q : Rv32FullState} {k : Kraken.RISCV.MachineState 32}
    {post : Kraken.RISCV.MachineState 32 → Prop}
    (hrel : Rv32imRel img baseAddr q k)
    (halign : q.pc.toNat % 4 = 0)
    (hop : rvOpcode word = opReg)
    (hdec : decodeOpReg word = some ins)
    (hexec : (execDecoded .rv32im k 4 ins .done).All post) :
    let q' := (rv32imFullStep q word).1
    q'.trapped = false ∧ ∃ k', post k' ∧ Rv32imRel img baseAddr q' k' := by
  have hop' : instrOpcode word = opcOp := hop
  unfold decodeOpReg at hdec
  dsimp only at hdec
  by_cases hf7z : (rvFunct7 word == 0#7) = true
  · rw [ite_eq_left hf7z] at hdec
    have hf7e : instrFunct7 word = 0x00#7 := beq_iff_eq.mp hf7z
    have hnotM : isMulDivInstr word = false := by
      simp only [isMulDivInstr, hop', hf7e, funct7MulDiv]; rfl
    have hq0 : (rv32imFullStep q word).1 =
        { pc := q.pc + 4#32
          regs := if rvRd word != 0#5 then writeReg q.regs (rvRd word)
            (AluOp.eval (AluOp.ofBv (0#1 ++ rvFunct3 word))
              (readReg q.regs (rvRs1 word)) (readReg q.regs (rvRs2 word))) else q.regs
          mem := q.mem, mtvec := q.mtvec, mepc := q.mepc, mcause := q.mcause,
          mtval := q.mtval, trapped := false } := by
      have hf3Valid : (((instrFunct3 word == 0#3 || instrFunct3 word == 5#3) && true) ||
          (instrFunct3 word != 0#3 && instrFunct3 word != 5#3 && true)) = true := by
        rcases bv3_cases (instrFunct3 word) with h | h | h | h | h | h | h | h <;> simp [h]
      apply rv32imFullStep_simple_reg q word _ halign
      · simp only [decodeRv32imStrict, decodeRv32iStrict, hnotM, hop', hf7e,
          beq_self_eq_true, Bool.true_or, Bool.true_and, hf3Valid, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte]
      · exact dec_isEcall_false hop'
      · exact dec_isEbreak_false hop'
      · exact dec_isLoad_false hop'
      · exact dec_isStore_false hop'
      · exact dec_isJal_false hop'
      · exact dec_isJalr_false hop'
      · exact dec_isBranch_false hop'
      · simp only [decodeRv32imStrict, decodeRv32iStrict, hnotM, hop', hf7e,
          beq_self_eq_true, Bool.true_or, Bool.true_and, hf3Valid, Bool.false_eq_true,
          ↓reduceIte]; rfl
      · have hne1 : (opcOp == opcOpImm) = false := rfl
        have hne2 : (opcOp == opcLui) = false := rfl
        have hne3 : (opcOp == opcAuipc) = false := rfl
        have hne4 : (0x00#7 == 0x20#7) = false := rfl
        simp only [decodeRv32imStrict, decodeRv32iStrict, hnotM, hop', hf7e,
          hne1, hne2, hne3, hne4, beq_self_eq_true, Bool.true_or, Bool.true_and,
          Bool.false_and, Bool.and_false, Bool.or_false, hf3Valid, Bool.false_eq_true, ↓reduceIte]
        rfl
    rcases bv3_cases (rvFunct3 word) with hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 <;>
    · rw [hf3] at hdec
      cases hdec
      dsimp only [execDecoded, Instr.interp, Operation.interp, MachineData.setReg,
        Kraken.Effects.All, Config.rv32im, Config.bits] at hexec
      rw [← hrel.readReg_eq (rvRs1 word), ← hrel.readReg_eq (rvRs2 word), ← hrel.pcEq] at hexec
      rw [hq0, hf3]
      dsimp only [AluOp.ofBv, AluOp.eval]
      try rw [and_31_toNat]
      exact ⟨rfl, _, hexec, rel_nextPc_setReg hrel (rvRd word) _ _ _ _⟩
  · rw [ite_eq_right hf7z] at hdec
    by_cases hf7a : (rvFunct7 word == 0b0100000#7) = true
    · rw [ite_eq_left hf7a] at hdec
      have hf7e : instrFunct7 word = 0x20#7 := beq_iff_eq.mp hf7a
      have hnotM : isMulDivInstr word = false := by
        simp only [isMulDivInstr, hop', hf7e, funct7MulDiv]; rfl
      by_cases hf0 : (rvFunct3 word == 0#3) = true
      · rw [ite_eq_left hf0] at hdec; cases hdec
        have hf3e : instrFunct3 word = 0#3 := beq_iff_eq.mp hf0
        dsimp only [execDecoded, Instr.interp, Operation.interp, MachineData.setReg,
          Kraken.Effects.All, Config.rv32im, Config.bits] at hexec
        rw [← hrel.readReg_eq (rvRs1 word), ← hrel.readReg_eq (rvRs2 word), ← hrel.pcEq] at hexec
        have hq := rv32imFullStep_simple_reg q word
          (readReg q.regs (rvRs1 word) - readReg q.regs (rvRs2 word)) halign
          (by simp only [decodeRv32imStrict, decodeRv32iStrict, hnotM, hop', hf3e, hf7e,
                beq_self_eq_true, Bool.true_or, Bool.or_true, Bool.true_and, Bool.not_true,
                Bool.false_eq_true, ↓reduceIte])
          (dec_isEcall_false hop') (dec_isEbreak_false hop')
          (dec_isLoad_false hop') (dec_isStore_false hop')
          (dec_isJal_false hop') (dec_isJalr_false hop') (dec_isBranch_false hop')
          (by simp only [decodeRv32imStrict, decodeRv32iStrict, hnotM, hop', hf3e, hf7e,
                beq_self_eq_true, Bool.true_or, Bool.or_true, Bool.true_and, Bool.false_eq_true,
                ↓reduceIte]; rfl)
          (by have hne1 : (opcOp == opcOpImm) = false := rfl
              have hne2 : (opcOp == opcLui) = false := rfl
              have hne3 : (opcOp == opcAuipc) = false := rfl
              have hne4 : (0x20#7 == 0x00#7) = false := rfl
              simp only [decodeRv32imStrict, decodeRv32iStrict, hnotM, hop', hf3e, hf7e,
                hne1, hne2, hne3, hne4, beq_self_eq_true, Bool.true_and, Bool.false_and,
                Bool.or_true, Bool.true_or, Bool.or_false, Bool.false_eq_true,
                ↓reduceIte]; rfl)
        rw [hq]
        exact ⟨rfl, _, hexec, rel_nextPc_setReg hrel (rvRd word) _ _ _ _⟩
      · rw [ite_eq_right hf0] at hdec
        by_cases hf5 : (rvFunct3 word == 5#3) = true
        · rw [ite_eq_left hf5] at hdec; cases hdec
          have hf3e : instrFunct3 word = 5#3 := beq_iff_eq.mp hf5
          dsimp only [execDecoded, Instr.interp, Operation.interp, MachineData.setReg,
            Kraken.Effects.All, Config.rv32im, Config.bits] at hexec
          rw [← hrel.readReg_eq (rvRs1 word), ← hrel.readReg_eq (rvRs2 word), ← hrel.pcEq] at hexec
          have hq := rv32imFullStep_simple_reg q word
            ((readReg q.regs (rvRs1 word)).sshiftRight
              ((readReg q.regs (rvRs2 word)).toNat % 32)) halign
            (by simp only [decodeRv32imStrict, decodeRv32iStrict, hnotM, hop', hf3e, hf7e,
                  beq_self_eq_true, Bool.true_or, Bool.or_true, Bool.true_and, Bool.not_true,
                  Bool.false_eq_true, ↓reduceIte])
            (dec_isEcall_false hop') (dec_isEbreak_false hop')
            (dec_isLoad_false hop') (dec_isStore_false hop')
            (dec_isJal_false hop') (dec_isJalr_false hop') (dec_isBranch_false hop')
            (by simp only [decodeRv32imStrict, decodeRv32iStrict, hnotM, hop', hf3e, hf7e,
                  beq_self_eq_true, Bool.true_or, Bool.or_true, Bool.true_and, Bool.false_eq_true,
                  ↓reduceIte]; rfl)
            (by
              have hne1 : (opcOp == opcOpImm) = false := rfl
              have hne2 : (opcOp == opcLui) = false := rfl
              have hne3 : (opcOp == opcAuipc) = false := rfl
              have hne4 : (0x20#7 == 0x00#7) = false := rfl
              have hne6 : (5#3 == 0#3) = false := rfl
              simp only [decodeRv32imStrict, decodeRv32iStrict, hnotM, hop', hf3e, hf7e,
                hne1, hne2, hne3, hne4, hne6, beq_self_eq_true, Bool.true_and,
                Bool.false_and, Bool.or_true, Bool.true_or, Bool.or_false, Bool.false_or,
                Bool.false_eq_true, ↓reduceIte]
              dsimp only [AluOp.ofBv, AluOp.eval]
              rw [and_31_toNat]
              rfl)
          rw [hq]
          exact ⟨rfl, _, hexec, rel_nextPc_setReg hrel (rvRd word) _ _ _ _⟩
        · rw [ite_eq_right hf5] at hdec; cases hdec
    · rw [ite_eq_right hf7a] at hdec
      by_cases hf7m : (rvFunct7 word == 1#7) = true
      · rw [ite_eq_left hf7m] at hdec
        have hf7e : instrFunct7 word = funct7MulDiv := beq_iff_eq.mp hf7m
        have hIsM : isMulDivInstr word = true := by
          simp only [isMulDivInstr, hop', hf7e, beq_self_eq_true, Bool.true_and]
        have hqM : (rv32imFullStep q word).1 =
            { pc := q.pc + 4#32
              regs := if rvRd word != 0#5 then writeReg q.regs (rvRd word)
                (MulDivOp.eval (MulDivOp.ofBv (rvFunct3 word))
                  (readReg q.regs (rvRs1 word)) (readReg q.regs (rvRs2 word))) else q.regs
              mem := q.mem, mtvec := q.mtvec, mepc := q.mepc, mcause := q.mcause,
              mtval := q.mtval, trapped := false } := by
          apply rv32imFullStep_simple_reg q word _ halign
          · simp only [decodeRv32imStrict, hIsM, ↓reduceIte]
          · exact dec_isEcall_false hop'
          · exact dec_isEbreak_false hop'
          · exact dec_isLoad_false hop'
          · exact dec_isStore_false hop'
          · exact dec_isJal_false hop'
          · exact dec_isJalr_false hop'
          · exact dec_isBranch_false hop'
          · simp only [decodeRv32imStrict, hIsM, ↓reduceIte]; rfl
          · have hne1 : (opcOp == opcLui) = false := rfl
            have hne2 : (opcOp == opcAuipc) = false := rfl
            simp only [decodeRv32imStrict, decodeRv32iStrict, hIsM, hop', hne1, hne2,
              Bool.false_eq_true, ↓reduceIte]; rfl
        rcases bv3_cases (rvFunct3 word) with hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 <;>
        · rw [hf3] at hdec
          cases hdec
          dsimp only [execDecoded, Instr.interp, Operation.interp, MachineData.setReg,
            Kraken.Effects.All, Config.rv32im, Config.bits] at hexec
          rw [← hrel.readReg_eq (rvRs1 word), ← hrel.readReg_eq (rvRs2 word), ← hrel.pcEq] at hexec
          try simp only [rvMulh_eq, rvMulhsu_eq, rvMulhu_eq, rvDiv_eq, rvDivu_eq, rvRem_eq,
            rvRemu_eq] at hexec
          rw [hqM, hf3]
          dsimp only [MulDivOp.ofBv]
          exact ⟨rfl, _, hexec, rel_nextPc_setReg hrel (rvRd word) _ _ _ _⟩
      · rw [ite_eq_right hf7m] at hdec; cases hdec

private theorem execDecoded_miscMem {img : ByteArray} {baseAddr : BitVec 32}
    {word : BitVec 32} {ins : Instr} {q : Rv32FullState} {k : Kraken.RISCV.MachineState 32}
    {post : Kraken.RISCV.MachineState 32 → Prop}
    (hrel : Rv32imRel img baseAddr q k)
    (halign : q.pc.toNat % 4 = 0)
    (hop : rvOpcode word = opMiscMem)
    (hdec : decodeMiscMem word = some ins)
    (hnofencei : ins.op ≠ .FENCE_I)
    (hexec : (execDecoded .rv32im k 4 ins .done).All post) :
    let q' := (rv32imFullStep q word).1
    q'.trapped = false ∧ ∃ k', post k' ∧ Rv32imRel img baseAddr q' k' := by
  have hop' : instrOpcode word = opcMiscMem := hop
  unfold decodeMiscMem at hdec
  dsimp only at hdec
  by_cases hfn : (rvFunct3 word == 0#3) = true
  · rw [ite_eq_left hfn] at hdec; cases hdec
    have hf3 : instrFunct3 word = 0#3 := beq_iff_eq.mp hfn
    dsimp only [execDecoded, Instr.interp, Operation.interp, Kraken.Effects.All,
      Config.rv32im, Config.bits] at hexec
    have hq := rv32imFullStep_nop_red q word halign
      (by simp only [decodeRv32imStrict, decodeRv32iStrict, dec_isMulDiv_false_of_ne hop', hop',
            hf3, beq_self_eq_true, Bool.true_and, Bool.or_true, Bool.true_or, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte])
      (dec_isEcall_false hop') (dec_isEbreak_false hop')
      (dec_isLoad_false hop') (dec_isStore_false hop')
      (dec_isJal_false hop') (dec_isJalr_false hop') (dec_isBranch_false hop')
      (dec_regWe_false hop')
    rw [hq]
    refine ⟨rfl, _, hexec, ?_⟩
    exact
      { notTrapped := rfl
        pcEq := by rw [int64_ofBitVec_zeroExtend_setWidth, hrel.pcEq]
        pcBound := int64_ofBitVec_zeroExtend_lt _
        regsEq := hrel.regsEq
        dmemEq := hrel.dmemEq
        codeEq := hrel.codeEq
        dmemDisjointCode := hrel.dmemDisjointCode }
  · rw [ite_eq_right hfn] at hdec
    by_cases hfi : (rvFunct3 word == 1#3) = true
    · rw [ite_eq_left hfi] at hdec; cases hdec
      exact absurd rfl hnofencei
    · rw [ite_eq_right hfi] at hdec
      by_cases hcf : (word == 0x0000500f#32) = true
      · rw [ite_eq_left hcf] at hdec; cases hdec
        dsimp only [execDecoded, Instr.interp, Operation.interp, Config.rv32im,
          Kraken.Effects.All] at hexec
      · rw [ite_eq_right hcf] at hdec; cases hdec

private theorem decodeSystem_not_all_rv32im {word : BitVec 32} {ins : Instr}
    {k : Kraken.RISCV.MachineState 32} {post : Kraken.RISCV.MachineState 32 → Prop}
    (hdec : decodeSystem word = some ins)
    (hexec : (execDecoded .rv32im k 4 ins .done).All post) : False := by
  unfold decodeSystem at hdec; dsimp only at hdec
  by_cases hf0 : (rvFunct3 word == 0#3) = true
  · rw [ite_eq_left hf0] at hdec
    by_cases h1 : (word == 0x00000073#32) = true
    · rw [ite_eq_left h1] at hdec; cases hdec; exact hexec
    · rw [ite_eq_right h1] at hdec
      by_cases h2 : (word == 0x00100073#32) = true
      · rw [ite_eq_left h2] at hdec; cases hdec; exact hexec
      · rw [ite_eq_right h2] at hdec
        by_cases h3 : (word == 0x30200073#32) = true
        · rw [ite_eq_left h3] at hdec; cases hdec; exact hexec
        · rw [ite_eq_right h3] at hdec
          by_cases h4 : (word == 0x10500073#32) = true
          · rw [ite_eq_left h4] at hdec; cases hdec; exact hexec
          · rw [ite_eq_right h4] at hdec; cases hdec
  · rw [ite_eq_right hf0] at hdec
    by_cases h1 : (rvFunct3 word == 1#3) = true
    · rw [ite_eq_left h1] at hdec; cases hdec; exact hexec
    · rw [ite_eq_right h1] at hdec
      by_cases h2 : (rvFunct3 word == 2#3) = true
      · rw [ite_eq_left h2] at hdec; cases hdec; exact hexec
      · rw [ite_eq_right h2] at hdec
        by_cases h3 : (rvFunct3 word == 3#3) = true
        · rw [ite_eq_left h3] at hdec; cases hdec; exact hexec
        · rw [ite_eq_right h3] at hdec
          by_cases h5 : (rvFunct3 word == 5#3) = true
          · rw [ite_eq_left h5] at hdec; cases hdec; exact hexec
          · rw [ite_eq_right h5] at hdec
            by_cases h6 : (rvFunct3 word == 6#3) = true
            · rw [ite_eq_left h6] at hdec; cases hdec; exact hexec
            · rw [ite_eq_right h6] at hdec
              by_cases h7 : (rvFunct3 word == 7#3) = true
              · rw [ite_eq_left h7] at hdec; cases hdec; exact hexec
              · rw [ite_eq_right h7] at hdec; cases hdec

private theorem ite_eq_some_cases {α : Type _} {c : Bool} {t e : Option α} {x : α}
    (h : (if c = true then t else e) = some x) :
    (c = true ∧ t = some x) ∨ (c ≠ true ∧ e = some x) := by
  by_cases hc : c = true
  · rw [ite_eq_left hc] at h; exact Or.inl ⟨hc, h⟩
  · rw [ite_eq_right hc] at h; exact Or.inr ⟨hc, h⟩

private theorem decodeAmo_not_all_rv32im {word : BitVec 32} {ins : Instr}
    {k : Kraken.RISCV.MachineState 32} {post : Kraken.RISCV.MachineState 32 → Prop}
    (hdec : decodeAmo word = some ins)
    (hexec : (execDecoded .rv32im k 4 ins .done).All post) : False := by
  unfold decodeAmo at hdec; dsimp only at hdec
  rcases ite_eq_some_cases hdec with ⟨_, hdec⟩ | ⟨_, hdec⟩
  · rcases ite_eq_some_cases hdec with ⟨_, hdec⟩ | ⟨_, hdec⟩
    · rcases ite_eq_some_cases hdec with ⟨_, hdec⟩ | ⟨_, hdec⟩
      · cases hdec; exact hexec
      · cases hdec
    · repeat (rcases ite_eq_some_cases hdec with ⟨_, hdec⟩ | ⟨_, hdec⟩; · (cases hdec; exact hexec))
      cases hdec
  · cases hdec

private theorem decodeSystem_ne_fenceI {word : BitVec 32} {ins : Instr}
    (hdec : decodeSystem word = some ins) : ins.op ≠ .FENCE_I := by
  intro hfi; unfold decodeSystem at hdec; dsimp only at hdec
  rcases ite_eq_some_cases hdec with ⟨_, hdec⟩ | ⟨_, hdec⟩
  · repeat (rcases ite_eq_some_cases hdec with ⟨_, hdec⟩ | ⟨_, hdec⟩; · (cases hdec; cases hfi))
    cases hdec
  · repeat (rcases ite_eq_some_cases hdec with ⟨_, hdec⟩ | ⟨_, hdec⟩; · (cases hdec; cases hfi))
    cases hdec

private theorem decodeAmo_ne_fenceI {word : BitVec 32} {ins : Instr}
    (hdec : decodeAmo word = some ins) : ins.op ≠ .FENCE_I := by
  intro hfi; unfold decodeAmo at hdec; dsimp only at hdec
  rcases ite_eq_some_cases hdec with ⟨_, hdec⟩ | ⟨_, hdec⟩
  · rcases ite_eq_some_cases hdec with ⟨_, hdec⟩ | ⟨_, hdec⟩
    · rcases ite_eq_some_cases hdec with ⟨_, hdec⟩ | ⟨_, hdec⟩
      · cases hdec; cases hfi
      · cases hdec
    · repeat (rcases ite_eq_some_cases hdec with ⟨_, hdec⟩ | ⟨_, hdec⟩; · (cases hdec; cases hfi))
      cases hdec
  · cases hdec

/-- Core single-word agreement between `Kraken.RISCV.execDecoded .rv32im` and
`Quartz.Rv32im.Isa.rv32imFullStep` across every RV32IM instruction
(excluding Zifencei `FENCE.I`). -/
private theorem execDecoded_agrees_with_rv32imFullStep
    (img : ByteArray) (baseAddr : BitVec 32)
    (word : BitVec 32) (ins : Instr)
    (q : Rv32FullState) (k : Kraken.RISCV.MachineState 32)
    (post : Kraken.RISCV.MachineState 32 → Prop)
    (hrel : Rv32imRel img baseAddr q k)
    (halign : q.pc.toNat % 4 = 0)
    (hdec : decode32 .RV32 word = some ins)
    (hnofencei : ins.op ≠ .FENCE_I)
    (hexec : (execDecoded .rv32im k 4 ins .done).All post) :
    let q' := (rv32imFullStep q word).1
    q'.trapped = false ∧ ∃ k', post k' ∧ Rv32imRel img baseAddr q' k' := by
  unfold decode32 at hdec
  dsimp only at hdec
  by_cases h1 : (rvOpcode word == opLui) = true
  · rw [ite_eq_left h1] at hdec; cases hdec
    exact execDecoded_lui hrel halign (beq_iff_eq.mp h1) hexec
  · rw [ite_eq_right h1] at hdec
    by_cases h2 : (rvOpcode word == opAuipc) = true
    · rw [ite_eq_left h2] at hdec; cases hdec
      exact execDecoded_auipc hrel halign (beq_iff_eq.mp h2) hexec
    · rw [ite_eq_right h2] at hdec
      by_cases h3 : (rvOpcode word == opJal) = true
      · rw [ite_eq_left h3] at hdec; cases hdec
        exact execDecoded_jal hrel halign (beq_iff_eq.mp h3) hexec
      · rw [ite_eq_right h3] at hdec
        by_cases h4 : (rvOpcode word == opJalr) = true
        · rw [ite_eq_left h4] at hdec
          by_cases hf3 : (rvFunct3 word == 0#3) = true
          · rw [ite_eq_left hf3] at hdec; cases hdec
            exact execDecoded_jalr hrel halign (beq_iff_eq.mp h4) (beq_iff_eq.mp hf3) hexec
          · rw [ite_eq_right hf3] at hdec; cases hdec
        · rw [ite_eq_right h4] at hdec
          by_cases h5 : (rvOpcode word == opBranch) = true
          · rw [ite_eq_left h5] at hdec
            exact execDecoded_branch hrel halign (beq_iff_eq.mp h5) hdec hexec
          · rw [ite_eq_right h5] at hdec
            by_cases h6 : (rvOpcode word == opLoad) = true
            · rw [ite_eq_left h6] at hdec
              exact execDecoded_load hrel halign (beq_iff_eq.mp h6) hdec hexec
            · rw [ite_eq_right h6] at hdec
              by_cases h7 : (rvOpcode word == opStore) = true
              · rw [ite_eq_left h7] at hdec
                exact execDecoded_store hrel halign (beq_iff_eq.mp h7) hdec hexec
              · rw [ite_eq_right h7] at hdec
                by_cases h8 : (rvOpcode word == opImm) = true
                · rw [ite_eq_left h8] at hdec
                  exact execDecoded_opImm hrel halign (beq_iff_eq.mp h8) hdec hexec
                · rw [ite_eq_right h8] at hdec
                  by_cases h9 : (rvOpcode word == opImm32) = true
                  · rw [ite_eq_left h9] at hdec; cases hdec
                  · rw [ite_eq_right h9] at hdec
                    by_cases h10 : (rvOpcode word == opReg) = true
                    · rw [ite_eq_left h10] at hdec
                      exact execDecoded_opReg hrel halign (beq_iff_eq.mp h10) hdec hexec
                    · rw [ite_eq_right h10] at hdec
                      by_cases h11 : (rvOpcode word == opReg32) = true
                      · rw [ite_eq_left h11] at hdec; cases hdec
                      · rw [ite_eq_right h11] at hdec
                        by_cases h12 : (rvOpcode word == opMiscMem) = true
                        · rw [ite_eq_left h12] at hdec
                          exact execDecoded_miscMem hrel halign (beq_iff_eq.mp h12)
                            hdec hnofencei hexec
                        · rw [ite_eq_right h12] at hdec
                          by_cases h13 : (rvOpcode word == opAmo) = true
                          · rw [ite_eq_left h13] at hdec
                            exact False.elim (decodeAmo_not_all_rv32im hdec hexec)
                          · rw [ite_eq_right h13] at hdec
                            by_cases h14 : (rvOpcode word == opSystem) = true
                            · rw [ite_eq_left h14] at hdec
                              exact False.elim (decodeSystem_not_all_rv32im hdec hexec)
                            · rw [ite_eq_right h14] at hdec; cases hdec

private theorem decode32_ne_fenceI_of_word_ne {word : BitVec 32} {ins : Instr}
    (hdec : decode32 .RV32 word = some ins)
    (hne : ¬ (rvOpcode word = opMiscMem ∧ rvFunct3 word = 1#3)) :
    ins.op ≠ .FENCE_I := by
  intro hfi
  unfold decode32 at hdec
  dsimp only at hdec
  by_cases h1 : (rvOpcode word == opLui) = true
  · rw [ite_eq_left h1] at hdec; cases hdec; cases hfi
  · rw [ite_eq_right h1] at hdec
    by_cases h2 : (rvOpcode word == opAuipc) = true
    · rw [ite_eq_left h2] at hdec; cases hdec; cases hfi
    · rw [ite_eq_right h2] at hdec
      by_cases h3 : (rvOpcode word == opJal) = true
      · rw [ite_eq_left h3] at hdec; cases hdec; cases hfi
      · rw [ite_eq_right h3] at hdec
        by_cases h4 : (rvOpcode word == opJalr) = true
        · rw [ite_eq_left h4] at hdec
          rcases ite_eq_some_cases hdec with ⟨_, hdec⟩ | ⟨_, hdec⟩ <;> (cases hdec; try cases hfi)
        · rw [ite_eq_right h4] at hdec
          by_cases h5 : (rvOpcode word == opBranch) = true
          · rw [ite_eq_left h5] at hdec
            unfold decodeBranch at hdec; dsimp only at hdec
            rcases bv3_cases (rvFunct3 word) with hf | hf | hf | hf | hf | hf | hf | hf <;>
              (rw [hf] at hdec; simp at hdec; try (cases hdec; cases hfi))
          · rw [ite_eq_right h5] at hdec
            by_cases h6 : (rvOpcode word == opLoad) = true
            · rw [ite_eq_left h6] at hdec
              unfold decodeLoad at hdec; dsimp only at hdec
              rcases bv3_cases (rvFunct3 word) with hf | hf | hf | hf | hf | hf | hf | hf <;>
                (rw [hf] at hdec; simp at hdec; try (cases hdec; cases hfi))
            · rw [ite_eq_right h6] at hdec
              by_cases h7 : (rvOpcode word == opStore) = true
              · rw [ite_eq_left h7] at hdec
                unfold decodeStore at hdec; dsimp only at hdec
                rcases bv3_cases (rvFunct3 word) with hf | hf | hf | hf | hf | hf | hf | hf <;>
                  (rw [hf] at hdec; simp at hdec; try (cases hdec; cases hfi))
              · rw [ite_eq_right h7] at hdec
                by_cases h8 : (rvOpcode word == opImm) = true
                · rw [ite_eq_left h8] at hdec
                  unfold decodeOpImm at hdec; dsimp only at hdec
                  by_cases hf0 : (rvFunct3 word == 0#3) = true
                  · rw [ite_eq_left hf0] at hdec; cases hdec; cases hfi
                  · rw [ite_eq_right hf0] at hdec
                    by_cases hf2 : (rvFunct3 word == 2#3) = true
                    · rw [ite_eq_left hf2] at hdec; cases hdec; cases hfi
                    · rw [ite_eq_right hf2] at hdec
                      by_cases hf3 : (rvFunct3 word == 3#3) = true
                      · rw [ite_eq_left hf3] at hdec; cases hdec; cases hfi
                      · rw [ite_eq_right hf3] at hdec
                        by_cases hf4 : (rvFunct3 word == 4#3) = true
                        · rw [ite_eq_left hf4] at hdec; cases hdec; cases hfi
                        · rw [ite_eq_right hf4] at hdec
                          by_cases hf6 : (rvFunct3 word == 6#3) = true
                          · rw [ite_eq_left hf6] at hdec; cases hdec; cases hfi
                          · rw [ite_eq_right hf6] at hdec
                            by_cases hf7 : (rvFunct3 word == 7#3) = true
                            · rw [ite_eq_left hf7] at hdec; cases hdec; cases hfi
                            · rw [ite_eq_right hf7] at hdec
                              by_cases hf1 : (rvFunct3 word == 1#3) = true
                              · rw [ite_eq_left hf1] at hdec
                                rcases ite_eq_some_cases hdec with ⟨_, hdec⟩ | ⟨_, hdec⟩ <;>
                                  (cases hdec; try cases hfi)
                              · rw [ite_eq_right hf1] at hdec
                                by_cases hf5 : (rvFunct3 word == 5#3) = true
                                · rw [ite_eq_left hf5] at hdec
                                  rcases ite_eq_some_cases hdec with ⟨_, hdec⟩ | ⟨_, hdec⟩
                                  · cases hdec; cases hfi
                                  · rcases ite_eq_some_cases hdec with ⟨_, hdec⟩ | ⟨_, hdec⟩ <;>
                                      (cases hdec; try cases hfi)
                                · rw [ite_eq_right hf5] at hdec; cases hdec
                · rw [ite_eq_right h8] at hdec
                  by_cases h9 : (rvOpcode word == opImm32) = true
                  · rw [ite_eq_left h9] at hdec; cases hdec
                  · rw [ite_eq_right h9] at hdec
                    by_cases h10 : (rvOpcode word == opReg) = true
                    · rw [ite_eq_left h10] at hdec
                      unfold decodeOpReg at hdec; dsimp only at hdec
                      by_cases hf7z : (rvFunct7 word == 0#7) = true
                      · rw [ite_eq_left hf7z] at hdec
                        rcases bv3_cases (rvFunct3 word) with
                          hf | hf | hf | hf | hf | hf | hf | hf <;>
                          (rw [hf] at hdec; simp at hdec; cases hdec; cases hfi)
                      · rw [ite_eq_right hf7z] at hdec
                        by_cases hf7a : (rvFunct7 word == 0b0100000#7) = true
                        · rw [ite_eq_left hf7a] at hdec
                          rcases bv3_cases (rvFunct3 word) with
                            hf | hf | hf | hf | hf | hf | hf | hf <;>
                            (rw [hf] at hdec; simp at hdec; try (cases hdec; cases hfi))
                        · rw [ite_eq_right hf7a] at hdec
                          by_cases hf7m : (rvFunct7 word == 1#7) = true
                          · rw [ite_eq_left hf7m] at hdec
                            rcases bv3_cases (rvFunct3 word) with
                              hf | hf | hf | hf | hf | hf | hf | hf <;>
                              (rw [hf] at hdec; simp at hdec; cases hdec; cases hfi)
                          · rw [ite_eq_right hf7m] at hdec; cases hdec
                    · rw [ite_eq_right h10] at hdec
                      by_cases h11 : (rvOpcode word == opReg32) = true
                      · rw [ite_eq_left h11] at hdec; cases hdec
                      · rw [ite_eq_right h11] at hdec
                        by_cases h12 : (rvOpcode word == opMiscMem) = true
                        · rw [ite_eq_left h12] at hdec
                          unfold decodeMiscMem at hdec
                          dsimp only at hdec
                          rcases ite_eq_some_cases hdec with ⟨_, hdec⟩ | ⟨_, hdec⟩
                          · cases hdec; cases hfi
                          · rcases ite_eq_some_cases hdec with ⟨heq, _⟩ | ⟨_, hdec⟩
                            · exact hne ⟨beq_iff_eq.mp h12, beq_iff_eq.mp heq⟩
                            · rcases ite_eq_some_cases hdec with ⟨_, hdec⟩ | ⟨_, hdec⟩
                              · cases hdec; cases hfi
                              · cases hdec
                        · rw [ite_eq_right h12] at hdec
                          by_cases h13 : (rvOpcode word == opAmo) = true
                          · rw [ite_eq_left h13] at hdec
                            exact decodeAmo_ne_fenceI hdec hfi
                          · rw [ite_eq_right h13] at hdec
                            by_cases h14 : (rvOpcode word == opSystem) = true
                            · rw [ite_eq_left h14] at hdec
                              exact decodeSystem_ne_fenceI hdec hfi
                            · rw [ite_eq_right h14] at hdec; cases hdec

/-! ## 6. Theorem 1 — Independent Oracle Agreement (`kraken_agrees_with_rv32imFullStep`) -/

private theorem byteStep1_rv32im_in_image {img : ByteArray} {baseAddr : BitVec 32}
    {k : Kraken.RISCV.MachineState 32} {post : Kraken.RISCV.MachineState 32 → Prop}
    (hin : pcInImage baseAddr img.size k.pc)
    (hstep : byteStep1 .rv32im img baseAddr k post) :
    let off := k.pc.toUInt64.toNat - baseAddr.toNat
    k.pc.toUInt64.toNat % 4 = 0 ∧
    off + 4 ≤ img.size ∧
    ∃ ins, decode32 .RV32 (readU32LE img off) = some ins ∧
      (execDecoded .rv32im k 4 ins .done).All post := by
  unfold byteStep1 stepB at hstep
  dsimp only [Config.rv32im, Config.ialign] at hstep
  simp only [hin, ↓reduceIte, Bool.false_eq_true] at hstep
  by_cases hal : k.pc.toUInt64.toNat % 4 = 0
  · simp only [hal, ↓reduceIte] at hstep
    by_cases h2 : k.pc.toUInt64.toNat - baseAddr.toNat + 2 ≤ img.size
    · simp only [h2, ↓reduceIte] at hstep
      by_cases h32 :
          ((readU16LE img (k.pc.toUInt64.toNat - baseAddr.toNat)).extractLsb' 0 2 == 3#2) = true
      · rw [ite_eq_left h32] at hstep
        by_cases h4 : k.pc.toUInt64.toNat - baseAddr.toNat + 4 ≤ img.size
        · simp only [h4, ↓reduceIte] at hstep
          cases hdec : decode32 .RV32 (readU32LE img (k.pc.toUInt64.toNat - baseAddr.toNat)) with
          | none => rw [hdec] at hstep; exact hstep.elim
          | some ins =>
            rw [hdec] at hstep
            exact ⟨hal, h4, ins, hdec, hstep⟩
        · simp only [h4, ↓reduceIte] at hstep; exact hstep.elim
      · rw [ite_eq_right h32] at hstep; exact hstep.elim
    · simp only [h2, ↓reduceIte] at hstep; exact hstep.elim
  · simp only [hal, ↓reduceIte] at hstep; exact hstep.elim

/-- **Theorem 1 — Independent Oracle Agreement (`<= std3`):**
For every 32-bit RV32IM instruction word `word` (excluding Zifencei `FENCE.I`), if
`q : Rv32FullState` and `k : Kraken.RISCV.MachineState 32` are coupled by `Rv32imRel img baseAddr`,
`k.pc` lies in `[baseAddr, baseAddr + img.size)`, `fetchInstr q.mem q.pc = word`,
`decode32 .RV32 word = some ins`, and `byteStep1 .rv32im img baseAddr k post` holds,
then `rv32imFullStep q word` does NOT trap (`q'.trapped = false`) and preserves `Rv32imRel`
into a post-state `k'` satisfying `post k'`. -/
theorem kraken_agrees_with_rv32imFullStep
    (img : ByteArray) (baseAddr : BitVec 32)
    (word : BitVec 32) (ins : Instr)
    (q : Rv32FullState) (k : Kraken.RISCV.MachineState 32)
    (post : Kraken.RISCV.MachineState 32 → Prop)
    (hrel : Rv32imRel img baseAddr q k)
    (hin : pcInImage baseAddr img.size k.pc)
    (hfetch : fetchInstr q.mem q.pc = word)
    (hdec : decode32 .RV32 word = some ins)
    (hnofencei : ins.op ≠ .FENCE_I)
    (hstep : byteStep1 .rv32im img baseAddr k post) :
    let q' := (rv32imFullStep q word).1
    q'.trapped = false ∧ ∃ k', post k' ∧ Rv32imRel img baseAddr q' k' := by
  obtain ⟨hal, h4, ins', hdec', hexec⟩ := byteStep1_rv32im_in_image hin hstep
  have hwordEq : word = readU32LE img (k.pc.toUInt64.toNat - baseAddr.toNat) :=
    hfetch.symm.trans (readWord_eq_readU32LE hrel hin h4)
  rw [← hwordEq, hdec] at hdec'
  cases hdec'
  have hqAlign : q.pc.toNat % 4 = 0 := by rwa [← hrel.kpc_toNat]
  exact execDecoded_agrees_with_rv32imFullStep img baseAddr word ins q k post
    hrel hqAlign hdec hnofencei hexec

/-! ## 7. Theorem 2 — Single-Step Live Quartz Hardware Refinement -/

private theorem rv32imFullStep_trap_eq_trapped (s : Rv32FullState) (instr : BitVec 32) :
    (rv32imFullStep s instr).2.trap = (rv32imFullStep s instr).1.trapped := rfl

/-- Closed-loop hardware step wrapper equivalence to `rv32imFullStepFetch`
(keeps `rv32imFullCore.stepFn` abstract during downstream rewrites). -/
private theorem rv32imFullCoreStepWithMem_equiv_spec (st : rv32imFullStateTy.interp) (mem : Mem32) :
    fullStateToSpec (rv32imFullCoreStepWithMem st mem).1 (rv32imFullCoreStepWithMem st mem).2.1 =
      (rv32imFullStepFetch (fullStateToSpec st mem)).1 ∧
    (rv32imFullCoreStepWithMem st mem).2.2 =
      (rv32imFullStepFetch (fullStateToSpec st mem)).2 :=
  rv32imFullCore_step_equiv_spec st mem false

private theorem rv32imFullStepFetch_refines_kraken_riscv
    (img : ByteArray) (baseAddr : BitVec 32)
    (s s' : Rv32FullState) (out : Rv32FullOut)
    (k : Kraken.RISCV.MachineState 32)
    (post : Kraken.RISCV.MachineState 32 → Prop)
    (hSt : s' = (rv32imFullStepFetch s).1)
    (hOut : out = (rv32imFullStepFetch s).2)
    (hrel : Rv32imRel img baseAddr s k)
    (hin : pcInImage baseAddr img.size k.pc)
    (hnofencei : NoFenceI img baseAddr)
    (hstep : byteStep1 .rv32im img baseAddr k post) :
    out.trap = false ∧
    ∃ k', post k' ∧ Rv32imRel img baseAddr s' k' := by
  obtain ⟨hal, h4, ins, hdecImg, _⟩ := byteStep1_rv32im_in_image hin hstep
  let off := k.pc.toUInt64.toNat - baseAddr.toNat
  have hfetchEq : fetchInstr s.mem s.pc = readU32LE img off :=
    readWord_eq_readU32LE hrel hin h4
  have hdec : decode32 .RV32 (fetchInstr s.mem s.pc) = some ins := by
    rw [hfetchEq]; exact hdecImg
  have hmodOff : (baseAddr.toNat + off) % 4 = 0 := by
    have hge : baseAddr.toNat ≤ k.pc.toUInt64.toNat := hin.2.1
    simpa [off, Nat.add_sub_of_le hge] using hal
  have hwordNe : ¬ (rvOpcode (fetchInstr s.mem s.pc) = opMiscMem ∧
      rvFunct3 (fetchInstr s.mem s.pc) = 1#3) := by
    rw [hfetchEq]; exact hnofencei off hmodOff h4
  have hnoFI : ins.op ≠ .FENCE_I := decode32_ne_fenceI_of_word_ne hdec hwordNe
  obtain ⟨hnt, k', hpost', hrel'⟩ :=
    kraken_agrees_with_rv32imFullStep img baseAddr (fetchInstr s.mem s.pc) ins s k post
      hrel hin rfl hdec hnoFI hstep
  rw [hSt, hOut]
  exact ⟨(rv32imFullStep_trap_eq_trapped s (fetchInstr s.mem s.pc)).trans hnt, k', hpost', hrel'⟩

/-- **Theorem 2 — Single-Step Conditional Forward Simulation of Live Quartz Hardware (`<= std3`):**
Composes `Quartz.Rv32im.Refinement.rv32imFullCore_step_equiv_spec` with Theorem 1:
for any live `rv32imFullCore` hardware state `st` + external memory `mem` (`rst = false`)
coupled to `k : Kraken.RISCV.MachineState 32` inside `[baseAddr, baseAddr + img.size)`
under `NoFenceI img baseAddr`, every safe `byteStep1 .rv32im img baseAddr k post` step is
simulated without trapping by one clock cycle of `rv32imFullCore.stepFn`. -/
theorem rv32imFullCore_refines_kraken_riscv
    (img : ByteArray) (baseAddr : BitVec 32)
    (st : rv32imFullStateTy.interp) (mem : Mem32)
    (k : Kraken.RISCV.MachineState 32)
    (post : Kraken.RISCV.MachineState 32 → Prop)
    (hrel : Rv32imRel img baseAddr (fullStateToSpec st mem) k)
    (hin : pcInImage baseAddr img.size k.pc)
    (hnofencei : NoFenceI img baseAddr)
    (hstep : byteStep1 .rv32im img baseAddr k post) :
    let res := rv32imFullCoreStepWithMem st mem
    res.2.2.trap = false ∧
    ∃ k', post k' ∧ Rv32imRel img baseAddr (fullStateToSpec res.1 res.2.1) k' :=
  let h := rv32imFullCoreStepWithMem_equiv_spec st mem
  rv32imFullStepFetch_refines_kraken_riscv img baseAddr
    (fullStateToSpec st mem)
    (fullStateToSpec (rv32imFullCoreStepWithMem st mem).1 (rv32imFullCoreStepWithMem st mem).2.1)
    (rv32imFullCoreStepWithMem st mem).2.2 k post h.1 h.2 hrel hin hnofencei hstep

/-! ## 8. Theorem 3 — Multi-Step `Eventually` Elimination -/

private theorem pcInImage_of_eventually_ne {cfg : Config} {img : ByteArray}
    {baseAddr : BitVec cfg.bits} {ra : Int64} {P : MachineState cfg.bits → Prop}
    {k : MachineState cfg.bits}
    (hev : Eventually (byteStep1 cfg img baseAddr) (fun st => st.pc = ra ∧ P st) k)
    (hne : k.pc ≠ ra) :
    pcInImage baseAddr img.size k.pc := by
  induction hev with
  | done s hp => exact absurd hp.1 hne
  | step s mid_p hs _ ih =>
    by_cases hin : pcInImage baseAddr img.size s.pc
    · exact hin
    · exfalso
      have hstut : mid_p s := by
        unfold byteStep1 stepB at hs
        simp only [hin, ↓reduceIte] at hs
        exact hs
      exact hin (ih s hstut hne)

private theorem step_of_eventually_ne {cfg : Config} {img : ByteArray}
    {baseAddr : BitVec cfg.bits} {ra : Int64} {P : MachineState cfg.bits → Prop}
    {k : MachineState cfg.bits}
    (hev : Eventually (byteStep1 cfg img baseAddr) (fun st => st.pc = ra ∧ P st) k)
    (hne : k.pc ≠ ra) :
    ∃ mid_p, byteStep1 cfg img baseAddr k mid_p ∧
      ∀ m, mid_p m → Eventually (byteStep1 cfg img baseAddr) (fun st => st.pc = ra ∧ P st) m := by
  cases hev with
  | done _ hp => exact absurd hp.1 hne
  | step _ mid_p hs hcont => exact ⟨mid_p, hs, hcont⟩

/-- **Theorem 3 — Multi-Step `Eventually` Elimination (`<= std3`):**
Given any `Eventually (byteStep1 .rv32im img baseAddr)
(fun st => st.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ P st) k0`
(with `ra` outside `[baseAddr, baseAddr + img.size)` and `NoFenceI img baseAddr`):
for ANY `n`-cycle execution of live `rv32imFullCore` starting from `(st0, mem0)` coupled to `k0`
whose first hit of `pc = ra` occurs at cycle `n`, there exists `kN` satisfying `P kN` and
`Rv32imRel img baseAddr (fullStateToSpec stN memN) kN`. -/
theorem rv32imFullCore_sound_of_kraken_eventually
    (img : ByteArray) (baseAddr ra : BitVec 32)
    (P : Kraken.RISCV.MachineState 32 → Prop)
    (hout : ¬ pcInImage baseAddr img.size (Int64.ofBitVec (ra.zeroExtend 64)))
    (hnofencei : NoFenceI img baseAddr)
    (st0 : rv32imFullStateTy.interp) (mem0 : Mem32)
    (k0 : Kraken.RISCV.MachineState 32)
    (hrel0 : Rv32imRel img baseAddr (fullStateToSpec st0 mem0) k0)
    (hev : Eventually (byteStep1 .rv32im img baseAddr)
      (fun st => st.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ P st) k0)
    (n : Nat)
    (hbefore : ∀ t < n, (fullStateToSpec (rv32imFullCoreRunN st0 mem0 t).1
      (rv32imFullCoreRunN st0 mem0 t).2).pc ≠ ra)
    (hat : (fullStateToSpec (rv32imFullCoreRunN st0 mem0 n).1
      (rv32imFullCoreRunN st0 mem0 n).2).pc = ra) :
    let (stN, memN) := rv32imFullCoreRunN st0 mem0 n
    ∃ kN, P kN ∧ Rv32imRel img baseAddr (fullStateToSpec stN memN) kN := by
  induction n generalizing st0 mem0 k0 with
  | zero =>
    dsimp only [rv32imFullCoreRunN] at hat ⊢
    have hkpc : k0.pc = Int64.ofBitVec (ra.zeroExtend 64) := by
      rw [hrel0.kpc_eq, hat]
    exact ⟨k0, byte_eventually_sound_at_ra hout hev (.refl (cfg := .rv32im) k0) hkpc, hrel0⟩
  | succ n ih =>
    have hpc0Ne : (fullStateToSpec st0 mem0).pc ≠ ra := hbefore 0 (Nat.zero_lt_succ n)
    have hkpc0Ne : k0.pc ≠ Int64.ofBitVec (ra.zeroExtend 64) := by
      intro heq
      apply hpc0Ne
      rw [hrel0.pcEq, heq, int64_ofBitVec_zeroExtend_setWidth]
    have hin0 : pcInImage baseAddr img.size k0.pc := pcInImage_of_eventually_ne hev hkpc0Ne
    obtain ⟨mid_p, hstep0, hcont0⟩ := step_of_eventually_ne hev hkpc0Ne
    obtain ⟨_, k1, hmid1, hrel1⟩ :=
      rv32imFullCore_refines_kraken_riscv img baseAddr st0 mem0 k0 mid_p hrel0 hin0 hnofencei hstep0
    let stepRes := rv32imFullCoreStepWithMem st0 mem0
    have hbefore' : ∀ t < n, (fullStateToSpec (rv32imFullCoreRunN stepRes.1 stepRes.2.1 t).1
        (rv32imFullCoreRunN stepRes.1 stepRes.2.1 t).2).pc ≠ ra := fun t ht =>
      hbefore (t + 1) (Nat.succ_lt_succ ht)
    have hat' : (fullStateToSpec (rv32imFullCoreRunN stepRes.1 stepRes.2.1 n).1
        (rv32imFullCoreRunN stepRes.1 stepRes.2.1 n).2).pc = ra := hat
    exact ih stepRes.1 stepRes.2.1 k1 hrel1 (hcont0 k1 hmid1) hbefore' hat'

/-- **Total-Correctness Corollary (`<= std3`):**
Every `Eventually (byteStep1 .rv32im img baseAddr) (fun st => st.pc = ra64 ∧ P st) k0` witness
guarantees that live `rv32imFullCore` terminates at `pc = ra` in some finite `n` cycles with
`P kN` and `Rv32imRel img baseAddr (fullStateToSpec stN memN) kN`. -/
theorem rv32imFullCore_terminates_of_kraken_eventually
    (img : ByteArray) (baseAddr ra : BitVec 32)
    (P : Kraken.RISCV.MachineState 32 → Prop)
    (hout : ¬ pcInImage baseAddr img.size (Int64.ofBitVec (ra.zeroExtend 64)))
    (hnofencei : NoFenceI img baseAddr)
    (st0 : rv32imFullStateTy.interp) (mem0 : Mem32)
    (k0 : Kraken.RISCV.MachineState 32)
    (hrel0 : Rv32imRel img baseAddr (fullStateToSpec st0 mem0) k0)
    (hev : Eventually (byteStep1 .rv32im img baseAddr)
      (fun st => st.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ P st) k0) :
    ∃ n : Nat,
      let (stN, memN) := rv32imFullCoreRunN st0 mem0 n
      (fullStateToSpec stN memN).pc = ra ∧
      (∀ t < n, (fullStateToSpec (rv32imFullCoreRunN st0 mem0 t).1
        (rv32imFullCoreRunN st0 mem0 t).2).pc ≠ ra) ∧
      ∃ kN, P kN ∧ Rv32imRel img baseAddr (fullStateToSpec stN memN) kN := by
  induction hev generalizing st0 mem0 with
  | done k hp =>
    refine ⟨0, ?_, (fun _ ht => nomatch ht), ⟨k, hp.2, hrel0⟩⟩
    change (fullStateToSpec st0 mem0).pc = ra
    rw [hrel0.pcEq, hp.1, int64_ofBitVec_zeroExtend_setWidth]
  | step k mid_p hstep hcont ih =>
    by_cases hpc : (fullStateToSpec st0 mem0).pc = ra
    · refine ⟨0, hpc, (fun _ ht => nomatch ht), ⟨k, ?_, hrel0⟩⟩
      have hkpc : k.pc = Int64.ofBitVec (ra.zeroExtend 64) := by rw [hrel0.kpc_eq, hpc]
      exact byte_eventually_sound_at_ra hout (.step k mid_p hstep hcont)
        (.refl (cfg := .rv32im) k) hkpc
    · have hkpcNe : k.pc ≠ Int64.ofBitVec (ra.zeroExtend 64) := by
        intro heq; apply hpc; rw [hrel0.pcEq, heq, int64_ofBitVec_zeroExtend_setWidth]
      have hin : pcInImage baseAddr img.size k.pc :=
        pcInImage_of_eventually_ne (.step k mid_p hstep hcont) hkpcNe
      obtain ⟨_, k1, hmid1, hrel1⟩ :=
        rv32imFullCore_refines_kraken_riscv img baseAddr st0 mem0 k mid_p hrel0 hin hnofencei hstep
      let stepRes := rv32imFullCoreStepWithMem st0 mem0
      obtain ⟨n', hat', hbef', kN, hPN, hrelN⟩ := ih k1 hmid1 stepRes.1 stepRes.2.1 hrel1
      refine ⟨n' + 1, hat', ?_, ⟨kN, hPN, hrelN⟩⟩
      intro t ht
      cases t with
      | zero => exact hpc
      | succ t' => exact hbef' t' (Nat.lt_of_succ_lt_succ ht)

/-! ## 9. Strict Axiom Hygiene Audit (`<= std3`) -/

/--
info: 'LeanQbe.T.Rv32.OracleRv32im.kraken_agrees_with_rv32imFullStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanQbe.T.Rv32.OracleRv32im.kraken_agrees_with_rv32imFullStep

/--
info: 'LeanQbe.T.Rv32.OracleRv32im.rv32imFullCore_refines_kraken_riscv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanQbe.T.Rv32.OracleRv32im.rv32imFullCore_refines_kraken_riscv

/-- info:
'LeanQbe.T.Rv32.OracleRv32im.rv32imFullCore_sound_of_kraken_eventually' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.OracleRv32im.rv32imFullCore_sound_of_kraken_eventually

/-- info:
'LeanQbe.T.Rv32.OracleRv32im.rv32imFullCore_terminates_of_kraken_eventually' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.OracleRv32im.rv32imFullCore_terminates_of_kraken_eventually

end LeanQbe.T.Rv32.OracleRv32im
