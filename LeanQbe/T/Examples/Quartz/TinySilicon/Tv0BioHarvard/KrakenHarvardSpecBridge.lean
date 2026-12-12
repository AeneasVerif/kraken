/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kraken.RISCV.Syntax
public import Kraken.RISCV.Decode
public import Kraken.RISCV.Semantics
public import Kraken.RISCV.Regs
public import Kraken.RISCV.ByteSem
public import Kraken.Mem
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Spec
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Core
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.KrakenRefinement
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.SpecV3
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SpecHarvard
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Architectural Spec-to-Kraken Bridge for `TV0Bio-Harvard` (`RV32IMC + Zbb 1.0 + Zifencei`)
(`LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.KrakenHarvardSpecBridge`)

Pure Tier-0 (`<= std3`, `0` `sorry`, `0` warnings, `#assert_std3` on every public theorem)
bridge refining `SpecHarvard.tv0HarvardStep` directly to `Kraken.RISCV.execDecoded .rv32imczbb`
across ALL 10 RV32EC opcode families, ALL 8 `RV32M` ops (`MUL*`, `DIV*`, `REM*`), ALL 18 ratified
`Zbb 1.0` ops, `FENCE`, and `FENCE.I` over `x0..x15`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.KrakenHarvardSpecBridge

open LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
  (AluOp BranchOp instrOpcode instrRd instrFunct3 instrRs1 instrRs2 instrFunct7
   immI immS immB immU immJ opcLui opcAuipc opcJal opcJalr opcBranch opcOpImm opcOp)
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Spec (Tv0ArchState Tv0MemOp)
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.KrakenRefinement
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.SpecV3
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SpecHarvard

@[expose] public section

/-! ## 1. `RV32IMC + Zbb + Zba + Zbs + Zbkb + Zbkc + Zicond + Zifencei` Instruction Filter -/

/-- Canonical Kraken config for `TV0Bio-Harvard`
(`RV32IMC + Zbb + Zba + Zbs + Zbkb + Zbkc + Zicond`). -/
abbrev rv32imcbkcCfg : Kraken.RISCV.Config := Kraken.RISCV.Config.rv32imcbkc

/-- All 8 `RV32M` + 2 `Zbkc` instructions over `x0..x15`. -/
def isTv0HarvardMulDivBool (ins : Kraken.RISCV.Instr) : Bool :=
  match ins.op with
  | .MUL rd rs1 rs2 | .MULH rd rs1 rs2 | .MULHSU rd rs1 rs2 | .MULHU rd rs1 rs2
  | .DIV rd rs1 rs2 | .DIVU rd rs1 rs2 | .REM rd rs1 rs2 | .REMU rd rs1 rs2
  | .CLMUL rd rs1 rs2 | .CLMULH rd rs1 rs2 =>
      isRv32eReg rd && isRv32eReg rs1 && isRv32eReg rs2
  | _ => false

/-- All 36 single-cycle `Zbb + Zba + Zbs + Zbkb + Zicond` instructions over `x0..x15`. -/
def isTv0HarvardZbbBool (ins : Kraken.RISCV.Instr) : Bool :=
  match ins.op with
  | .ANDN rd rs1 rs2 | .ORN rd rs1 rs2 | .XNOR rd rs1 rs2
  | .MIN rd rs1 rs2 | .MINU rd rs1 rs2 | .MAX rd rs1 rs2 | .MAXU rd rs1 rs2
  | .ROL rd rs1 rs2 | .ROR rd rs1 rs2
  | .SH1ADD rd rs1 rs2 | .SH2ADD rd rs1 rs2 | .SH3ADD rd rs1 rs2
  | .BCLR rd rs1 rs2 | .BEXT rd rs1 rs2 | .BINV rd rs1 rs2 | .BSET rd rs1 rs2
  | .PACK rd rs1 rs2 | .PACKH rd rs1 rs2
  | .CZERO_EQZ rd rs1 rs2 | .CZERO_NEZ rd rs1 rs2 =>
      isRv32eReg rd && isRv32eReg rs1 && isRv32eReg rs2
  | .CLZ rd rs1 | .CTZ rd rs1 | .CPOP rd rs1
  | .SEXT_B rd rs1 | .SEXT_H rd rs1 | .ZEXT_H rd rs1
  | .ORC_B rd rs1 | .REV8 rd rs1
  | .BREV8 rd rs1 | .ZIP rd rs1 | .UNZIP rd rs1 =>
      isRv32eReg rd && isRv32eReg rs1
  | .RORI rd rs1 shamt
  | .BCLRI rd rs1 shamt | .BEXTI rd rs1 shamt | .BINVI rd rs1 shamt | .BSETI rd rs1 shamt =>
      isRv32eReg rd && isRv32eReg rs1 && decide (shamt < 32)
  | _ => false

/-- `FENCE.I` instruction filter. -/
def isTv0HarvardFenceIBool (ins : Kraken.RISCV.Instr) : Bool :=
  match ins.op with
  | .FENCE_I => true
  | _ => false

/-- Complete `TV0Bio-Harvard` instruction filter. -/
def isTv0HarvardInstrBool (ins : Kraken.RISCV.Instr) : Bool :=
  isTv0Rv32eInstrBool ins || isTv0HarvardMulDivBool ins ||
  isTv0HarvardZbbBool ins || isTv0HarvardFenceIBool ins

def isTv0HarvardInstr (ins : Kraken.RISCV.Instr) : Prop :=
  isTv0HarvardInstrBool ins = true

/-! ## 2. Shared BitVec, Register-File, & Decoder Inversion Helpers (`<= std3`) -/

private theorem bv1_cases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by revert x; decide

private theorem bv3_cases (x : BitVec 3) :
    x = 0#3 ∨ x = 1#3 ∨ x = 2#3 ∨ x = 3#3 ∨
    x = 4#3 ∨ x = 5#3 ∨ x = 6#3 ∨ x = 7#3 := by revert x; decide

private theorem rvRd_eq (w : BitVec 32) : Kraken.RISCV.rvRd w = instrRd w := rfl
private theorem rvRs1_eq (w : BitVec 32) : Kraken.RISCV.rvRs1 w = instrRs1 w := rfl
private theorem rvRs2_eq (w : BitVec 32) : Kraken.RISCV.rvRs2 w = instrRs2 w := rfl
private theorem rvFunct3_eq (w : BitVec 32) : Kraken.RISCV.rvFunct3 w = instrFunct3 w := rfl
private theorem rvFunct7_eq (w : BitVec 32) : Kraken.RISCV.rvFunct7 w = instrFunct7 w := rfl

private theorem isRv32eReg_iff_lt16 (r : BitVec 5) :
    isRv32eReg (Kraken.RISCV.Reg.ofBitVec5 r) = true ↔ r.toNat < 16 := by
  have hToNat : (Kraken.RISCV.Reg.ofBitVec5 r).toNat = r.toNat := by revert r; decide
  simp [isRv32eReg, hToNat]

private theorem isLegalReg_of_lt16 (r : BitVec 5) (h : r.toNat < 16) :
    Spec.isLegalReg r = true := by
  simp [Spec.isLegalReg, Spec.isGprIdx, h]

private theorem bv5_lt16_cases (x : BitVec 5) (hx : x.toNat < 16) :
    x = 0#5 ∨ x = 1#5 ∨ x = 2#5 ∨ x = 3#5 ∨ x = 4#5 ∨ x = 5#5 ∨ x = 6#5 ∨ x = 7#5 ∨
    x = 8#5 ∨ x = 9#5 ∨ x = 10#5 ∨ x = 11#5 ∨ x = 12#5 ∨ x = 13#5 ∨ x = 14#5 ∨ x = 15#5 := by
  revert x hx; decide

private theorem reg_ofBitVec5_eq_ofFin (r : BitVec 5) (h : r.toNat < 16) :
    Kraken.RISCV.Reg.ofBitVec5 r = Kraken.RISCV.Reg.ofFin ⟨r.toNat, by omega⟩ := by
  revert r h; decide

private theorem readRegBio_eq_kraken {s : Tv0ArchState} {kst : Kraken.RISCV.MachineState 32}
    (hRel : archRel s kst) (bioIn : BitVec 8) (cyc : BitVec 32)
    (r : BitVec 5) (hr : r.toNat < 16) :
    Spec.readRegBio s bioIn cyc r = kst.data.regs.get (Kraken.RISCV.Reg.ofBitVec5 r) := by
  unfold Spec.readRegBio
  simp only [hr, ↓reduceDIte]
  rw [reg_ofBitVec5_eq_ofFin r hr]
  by_cases h0 : (r == 0#5) = true
  · have hr0 : r = 0#5 := beq_iff_eq.mp h0
    subst hr0; rfl
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]; exact hRel.2.2.2 ⟨r.toNat, hr⟩

private theorem regFile_get_set_fin16 (rf : Kraken.RISCV.RegFile 32)
    (rd : BitVec 5) (hrd : rd.toNat < 16) (v : BitVec 32) (i : Fin 16) :
    (rf.set (Kraken.RISCV.Reg.ofBitVec5 rd) v).get (Kraken.RISCV.Reg.ofFin ⟨i.val, by omega⟩) =
      if rd == 0#5 then rf.get (Kraken.RISCV.Reg.ofFin ⟨i.val, by omega⟩)
      else if i.val == rd.toNat then v
      else rf.get (Kraken.RISCV.Reg.ofFin ⟨i.val, by omega⟩) := by
  rcases i with ⟨iv, hiv⟩
  have hrdCases := bv5_lt16_cases rd hrd
  have hiCases : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 ∨ iv = 4 ∨ iv = 5 ∨ iv = 6 ∨ iv = 7 ∨
      iv = 8 ∨ iv = 9 ∨ iv = 10 ∨ iv = 11 ∨ iv = 12 ∨ iv = 13 ∨ iv = 14 ∨ iv = 15 := by omega
  rcases hrdCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hiCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rfl

private theorem archRel_writeRegBio {s : Tv0ArchState} {kst : Kraken.RISCV.MachineState 32}
    (hRel : archRel s kst) (rd : BitVec 5) (hrd : rd.toNat < 16) (v nextPc : BitVec 32)
    (hEv : nextPc.getLsbD 0 = false) (dmem' : Mem 32) :
    archRel
      { Spec.writeRegBio { s with halted := false, qwaitReq := false } rd v with pc := nextPc }
      ⟨{ kst.data with regs := kst.data.regs.set (Kraken.RISCV.Reg.ofBitVec5 rd) v,
                        dmem := dmem' },
        Int64.ofBitVec (nextPc.zeroExtend 64)⟩ := by
  refine ⟨?_, hEv, rfl, ?_⟩
  · unfold Spec.writeRegBio
    by_cases h0 : (rd == 0#5) = true
    · simp [h0]
    · simp [h0, hrd]
  · intro i
    rw [regFile_get_set_fin16 kst.data.regs rd hrd v i]
    unfold Spec.writeRegBio
    by_cases h0 : (rd == 0#5) = true
    · simp only [h0, ↓reduceIte]; exact hRel.2.2.2 i
    · simp only [h0, hrd, Bool.false_eq_true, ↓reduceIte]
      by_cases hi : (i.val == rd.toNat) = true
      · simp [hi]
      · simp only [hi, Bool.false_eq_true, ↓reduceIte]; exact hRel.2.2.2 i

private theorem bv32_getLsbD0_iff_mod2 (x : BitVec 32) :
    x.getLsbD 0 = false ↔ x.toNat % 2 = 0 := by
  simp only [BitVec.getLsbD, Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one x.toNat with h | h <;> simp [h]

private theorem pcNextSeq_even (s : Tv0ArchState) (hEv : s.pc.getLsbD 0 = false) (ic : Bool) :
    (s.pc + if ic then 2#32 else 4#32).getLsbD 0 = false := by
  rw [bv32_getLsbD0_iff_mod2] at hEv ⊢
  rw [BitVec.toNat_add]
  cases ic <;> simp <;> omega

private theorem execDecoded_nextPc_eq (s : Tv0ArchState) (kst : Kraken.RISCV.MachineState 32)
    (hRel : archRel s kst) (isComp : BitVec 1) :
    Int64.ofBitVec
      (((kst.pc.toBitVec.setWidth 32) +
        BitVec.ofNat 32 (if isComp == 1#1 then 2 else 4)).zeroExtend 64) =
    Int64.ofBitVec ((s.pc + if isComp == 1#1 then 2#32 else 4#32).zeroExtend 64) := by
  have hPc32 : kst.pc.toBitVec.setWidth 32 = s.pc := by
    rw [hRel.2.2.1]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 : (Int64.ofBitVec (s.pc.zeroExtend 64)).toBitVec = s.pc.zeroExtend 64 := rfl
    rw [h1]; simp [hi]
  rw [hPc32]
  rcases bv1_cases isComp with rfl | rfl <;> rfl

private theorem ite_eq_right {α : Type} {c : Bool} {t f : α} (h : ¬(c = true)) :
    (if c = true then t else f) = f := by
  cases c
  · rfl
  · exact absurd rfl h

private theorem execDecoded_setReg_goal
    (s : Tv0ArchState) (kst : Kraken.RISCV.MachineState 32) (isComp : BitVec 1)
    (rd : BitVec 5) (hrd : rd.toNat < 16) (val : BitVec 32)
    (post : Kraken.RISCV.MachineState 32 → Prop)
    (hRel : archRel s kst)
    (hExec : post ⟨{ kst.data with regs := kst.data.regs.set (Kraken.RISCV.Reg.ofBitVec5 rd) val },
      Int64.ofBitVec (((kst.pc.toBitVec.setWidth 32) +
        BitVec.ofNat 32 (if isComp == 1#1 then 2 else 4)).zeroExtend 64)⟩) :
    ∃ kst',
      archRel { Spec.writeRegBio { s with halted := false, qwaitReq := false } rd val with
                  pc := s.pc + if isComp == 1#1 then 2#32 else 4#32 } kst' ∧
      kst'.data.dmem = applyTv0MemOp kst.data.dmem {} ∧ post kst' := by
  rw [execDecoded_nextPc_eq s kst hRel isComp] at hExec
  exact ⟨_, archRel_writeRegBio hRel rd hrd val _ (pcNextSeq_even s hRel.2.1 (isComp == 1#1))
    kst.data.dmem, rfl, hExec⟩

private theorem kraken_execDecoded_zbb_eq_rv32ic_of_rv32e
    (kst : Kraken.RISCV.MachineState 32) (sz : Nat) (ins : Kraken.RISCV.Instr)
    (hRv32e : isTv0Rv32eInstr ins) :
    Kraken.RISCV.execDecoded rv32imcbkcCfg kst sz ins .done =
      Kraken.RISCV.execDecoded rv32icCfg kst sz ins .done := by
  rcases ins with ⟨op⟩
  cases op <;> first | rfl | (simp [isTv0Rv32eInstr, isTv0Rv32eInstrBool] at hRv32e)

private noncomputable def optIsHarvardNonBase : Option Kraken.RISCV.Instr → Bool
  | some ins =>
      isTv0HarvardMulDivBool ins || isTv0HarvardFenceIBool ins || isTv0HarvardZbbBool ins
  | none => false

private theorem decode32_not_amo_or_sys_harvard (word : BitVec 32) :
    optIsHarvardNonBase (Kraken.RISCV.decodeAmo word) = false ∧
    optIsHarvardNonBase (Kraken.RISCV.decodeSystem word) = false := by
  constructor
  · dsimp only [Kraken.RISCV.decodeAmo]
    simp only [apply_ite optIsHarvardNonBase, optIsHarvardNonBase.eq_1,
      optIsHarvardNonBase.eq_2, isTv0HarvardMulDivBool, isTv0HarvardFenceIBool,
      isTv0HarvardZbbBool, Bool.or_self, ite_self]
  · dsimp only [Kraken.RISCV.decodeSystem]
    simp only [apply_ite optIsHarvardNonBase, optIsHarvardNonBase.eq_1,
      optIsHarvardNonBase.eq_2, isTv0HarvardMulDivBool, isTv0HarvardFenceIBool,
      isTv0HarvardZbbBool, Bool.or_self, ite_self]

/-- Fast single-pass inversion of `Kraken.RISCV.decode32 .RV32`: every decoded Harvard instruction
is either a base RV32E instruction, one of the 8 `RV32M` ops (`f7 = 1#7`), or `FENCE.I`! -/
private theorem decode32_harvard_inv (word : BitVec 32) (ins : Kraken.RISCV.Instr)
    (hDec : Kraken.RISCV.decode32 .RV32 word = some ins)
    (hNotBase : isTv0Rv32eInstrBool ins = false)
    (hLegal : isTv0HarvardInstr ins) :
    (instrOpcode word = opcOp ∧ instrFunct7 word = 1#7 ∧
      Kraken.RISCV.decodeOpReg word = some ins) ∨
    (instrOpcode word = Spec.opcMiscM ∧ instrFunct3 word = 1#3 ∧ ins = ⟨.FENCE_I⟩) := by
  have hBad : isTv0HarvardMulDivBool ins = false → isTv0HarvardFenceIBool ins = false →
      isTv0HarvardZbbBool ins = false → False := by
    intro hm hfi hz
    unfold isTv0HarvardInstr isTv0HarvardInstrBool at hLegal
    simp [hNotBase, hm, hfi, hz] at hLegal
  unfold Kraken.RISCV.decode32 at hDec; dsimp only at hDec
  by_cases h1 : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opLui) = true
  · simp [h1] at hDec; subst hDec; exact (hBad rfl rfl rfl).elim
  rw [ite_eq_right h1] at hDec
  by_cases h2 : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opAuipc) = true
  · simp [h2] at hDec; subst hDec; exact (hBad rfl rfl rfl).elim
  rw [ite_eq_right h2] at hDec
  by_cases h3 : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opJal) = true
  · simp [h3] at hDec; subst hDec; exact (hBad rfl rfl rfl).elim
  rw [ite_eq_right h3] at hDec
  by_cases h4 : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opJalr) = true
  · simp only [h4, ↓reduceIte] at hDec
    split at hDec; · cases hDec; exact (hBad rfl rfl rfl).elim
    cases hDec
  rw [ite_eq_right h4] at hDec
  by_cases h5 : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opBranch) = true
  · simp only [h5, ↓reduceIte, Kraken.RISCV.decodeBranch] at hDec
    rcases bv3_cases (Kraken.RISCV.rvFunct3 word) with hf | hf | hf | hf | hf | hf | hf | hf <;>
      (simp [hf] at hDec; try (subst hDec; exact (hBad rfl rfl rfl).elim))
  rw [ite_eq_right h5] at hDec
  by_cases h6 : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opLoad) = true
  · simp only [h6, ↓reduceIte, Kraken.RISCV.decodeLoad] at hDec
    rcases bv3_cases (Kraken.RISCV.rvFunct3 word) with hf | hf | hf | hf | hf | hf | hf | hf <;>
      (simp [hf] at hDec; try (subst hDec; exact (hBad rfl rfl rfl).elim))
  rw [ite_eq_right h6] at hDec
  by_cases h7 : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opStore) = true
  · simp only [h7, ↓reduceIte, Kraken.RISCV.decodeStore] at hDec
    rcases bv3_cases (Kraken.RISCV.rvFunct3 word) with hf | hf | hf | hf | hf | hf | hf | hf <;>
      (simp [hf] at hDec; try (subst hDec; exact (hBad rfl rfl rfl).elim))
  rw [ite_eq_right h7] at hDec
  by_cases h8 : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opImm) = true
  · simp only [h8, ↓reduceIte, Kraken.RISCV.decodeOpImm] at hDec
    rcases bv3_cases (Kraken.RISCV.rvFunct3 word) with hf | hf | hf | hf | hf | hf | hf | hf
    · simp [hf] at hDec; subst hDec; exact (hBad rfl rfl rfl).elim
    · simp only [hf, show (1#3 == 0#3) = false from rfl, show (1#3 == 2#3) = false from rfl,
        show (1#3 == 3#3) = false from rfl, show (1#3 == 4#3) = false from rfl,
        show (1#3 == 6#3) = false from rfl, show (1#3 == 7#3) = false from rfl,
        show (1#3 == 1#3) = true from rfl, Bool.false_eq_true, ↓reduceIte] at hDec
      split at hDec; · cases hDec; exact (hBad rfl rfl rfl).elim
      cases hDec
    · simp [hf] at hDec; subst hDec; exact (hBad rfl rfl rfl).elim
    · simp [hf] at hDec; subst hDec; exact (hBad rfl rfl rfl).elim
    · simp [hf] at hDec; subst hDec; exact (hBad rfl rfl rfl).elim
    · simp only [hf, show (5#3 == 0#3) = false from rfl, show (5#3 == 2#3) = false from rfl,
        show (5#3 == 3#3) = false from rfl, show (5#3 == 4#3) = false from rfl,
        show (5#3 == 6#3) = false from rfl, show (5#3 == 7#3) = false from rfl,
        show (5#3 == 1#3) = false from rfl, show (5#3 == 5#3) = true from rfl,
        Bool.false_eq_true, ↓reduceIte] at hDec
      split at hDec; · cases hDec; exact (hBad rfl rfl rfl).elim
      split at hDec; · cases hDec; exact (hBad rfl rfl rfl).elim
      cases hDec
    · simp [hf] at hDec; subst hDec; exact (hBad rfl rfl rfl).elim
    · simp [hf] at hDec; subst hDec; exact (hBad rfl rfl rfl).elim
  rw [ite_eq_right h8] at hDec
  by_cases h9 : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opImm32) = true
  · simp [h9, Kraken.RISCV.decodeOpImm32] at hDec
  rw [ite_eq_right h9] at hDec
  by_cases h10 : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opReg) = true
  · simp only [h10, ↓reduceIte] at hDec
    left; refine ⟨beq_iff_eq.mp h10, ?_, hDec⟩
    unfold Kraken.RISCV.decodeOpReg at hDec; dsimp only at hDec
    by_cases hf0 : (Kraken.RISCV.rvFunct7 word == 0#7) = true
    · simp only [hf0, ↓reduceIte] at hDec
      rcases bv3_cases (Kraken.RISCV.rvFunct3 word) with hf | hf | hf | hf | hf | hf | hf | hf <;>
        (simp [hf] at hDec; subst hDec; exact (hBad rfl rfl rfl).elim)
    rw [ite_eq_right hf0] at hDec
    by_cases hf20 : (Kraken.RISCV.rvFunct7 word == 0b0100000#7) = true
    · simp only [hf20, ↓reduceIte] at hDec
      rcases bv3_cases (Kraken.RISCV.rvFunct3 word) with hf | hf | hf | hf | hf | hf | hf | hf <;>
        (simp [hf] at hDec; try (subst hDec; exact (hBad rfl rfl rfl).elim))
    rw [ite_eq_right hf20] at hDec
    by_cases hf1 : (Kraken.RISCV.rvFunct7 word == 1#7) = true
    · exact beq_iff_eq.mp hf1
    · simp [hf1] at hDec
  rw [ite_eq_right h10] at hDec
  by_cases h11 : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opReg32) = true
  · simp [h11, Kraken.RISCV.decodeOpReg32] at hDec
  rw [ite_eq_right h11] at hDec
  by_cases h12 : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opMiscMem) = true
  · simp only [h12, ↓reduceIte, Kraken.RISCV.decodeMiscMem] at hDec
    by_cases hf0 : (Kraken.RISCV.rvFunct3 word == 0#3) = true
    · simp [hf0] at hDec; subst hDec; exact (hBad rfl rfl rfl).elim
    rw [ite_eq_right hf0] at hDec
    by_cases hf1 : (Kraken.RISCV.rvFunct3 word == 1#3) = true
    · simp only [hf1, ↓reduceIte] at hDec
      cases hDec; exact Or.inr ⟨beq_iff_eq.mp h12, beq_iff_eq.mp hf1, rfl⟩
    · rw [ite_eq_right hf1] at hDec
      split at hDec
      · cases hDec; exact (hBad rfl rfl rfl).elim
      · cases hDec
  rw [ite_eq_right h12] at hDec
  by_cases hAmo : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opAmo) = true
  · exfalso
    simp only [hAmo, ↓reduceIte] at hDec
    have hF := (decode32_not_amo_or_sys_harvard word).1
    rw [hDec] at hF
    simp only [optIsHarvardNonBase, Bool.or_eq_false_iff] at hF
    exact hBad hF.1.1 hF.1.2 hF.2
  rw [ite_eq_right hAmo] at hDec
  by_cases h13 : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opSystem) = true
  · exfalso
    simp only [h13, ↓reduceIte] at hDec
    have hF := (decode32_not_amo_or_sys_harvard word).2
    rw [hDec] at hF
    simp only [optIsHarvardNonBase, Bool.or_eq_false_iff] at hF
    exact hBad hF.1.1 hF.1.2 hF.2
  · simp [h13] at hDec

private theorem decode32Zbb_not_rv32e (word : BitVec 32) (ins : Kraken.RISCV.Instr)
    (h : Kraken.RISCV.decode32Zbb .RV32 word = some ins) :
    isTv0Rv32eInstrBool ins = false ∧ isTv0HarvardMulDivBool ins = false ∧
    isTv0HarvardFenceIBool ins = false := by
  unfold Kraken.RISCV.decode32Zbb at h; dsimp only at h
  split at h
  · split at h
    · split at h; · cases h; exact ⟨rfl, rfl, rfl⟩
      split at h; · cases h; exact ⟨rfl, rfl, rfl⟩
      split at h; · cases h; exact ⟨rfl, rfl, rfl⟩
      cases h
    · split at h
      · split at h; · cases h; exact ⟨rfl, rfl, rfl⟩
        split at h; · cases h; exact ⟨rfl, rfl, rfl⟩
        split at h; · cases h; exact ⟨rfl, rfl, rfl⟩
        split at h; · cases h; exact ⟨rfl, rfl, rfl⟩
        cases h
      · split at h
        · split at h; · cases h; exact ⟨rfl, rfl, rfl⟩
          split at h; · cases h; exact ⟨rfl, rfl, rfl⟩
          cases h
        · split at h; · cases h; exact ⟨rfl, rfl, rfl⟩
          cases h
  · split at h; · cases h
    split at h
    · split at h
      · split at h; · cases h; exact ⟨rfl, rfl, rfl⟩
        split at h; · cases h; exact ⟨rfl, rfl, rfl⟩
        split at h; · cases h; exact ⟨rfl, rfl, rfl⟩
        split at h; · cases h; exact ⟨rfl, rfl, rfl⟩
        split at h; · cases h; exact ⟨rfl, rfl, rfl⟩
        cases h
      · split at h
        · split at h; · cases h; exact ⟨rfl, rfl, rfl⟩
          split at h; · cases h; exact ⟨rfl, rfl, rfl⟩
          split at h; · cases h; exact ⟨rfl, rfl, rfl⟩
          cases h
        · cases h
    · cases h

private theorem decode32_rv32e_no_ext (word : BitVec 32) (ins : Kraken.RISCV.Instr)
    (hDec : Kraken.RISCV.decode32 .RV32 word = some ins) (hRv32e : isTv0Rv32eInstr ins) :
    (instrOpcode word = opcOpImm →
      isHarvardZbbImm (instrFunct3 word) (instrFunct7 word) (instrRs2 word) = false) ∧
    (instrOpcode word = opcOp →
      isHarvardZbbReg (instrFunct3 word) (instrFunct7 word) (instrRs2 word) = false ∧
      isHarvardMulDiv (instrFunct7 word) = false ∧
      isHarvardClmul (instrFunct3 word) (instrFunct7 word) = false) ∧
    (instrOpcode word = Spec.opcMiscM → instrFunct3 word ≠ 1#3) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hOpc
    unfold Kraken.RISCV.decode32 at hDec
    have hOpEq : Kraken.RISCV.rvOpcode word = Kraken.RISCV.opImm := hOpc
    rw [hOpEq] at hDec
    simp only [show (Kraken.RISCV.opImm == Kraken.RISCV.opLui) = false from rfl,
      show (Kraken.RISCV.opImm == Kraken.RISCV.opAuipc) = false from rfl,
      show (Kraken.RISCV.opImm == Kraken.RISCV.opJal) = false from rfl,
      show (Kraken.RISCV.opImm == Kraken.RISCV.opJalr) = false from rfl,
      show (Kraken.RISCV.opImm == Kraken.RISCV.opBranch) = false from rfl,
      show (Kraken.RISCV.opImm == Kraken.RISCV.opLoad) = false from rfl,
      show (Kraken.RISCV.opImm == Kraken.RISCV.opStore) = false from rfl,
      show (Kraken.RISCV.opImm == Kraken.RISCV.opImm) = true from rfl,
      Bool.false_eq_true, ↓reduceIte] at hDec
    unfold Kraken.RISCV.decodeOpImm at hDec; dsimp only at hDec
    rw [rvFunct3_eq, rvFunct7_eq] at hDec
    rcases bv3_cases (instrFunct3 word) with hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3
    · rw [hf3]; rfl
    · rw [hf3] at hDec ⊢
      by_cases hf7 : (instrFunct7 word == 0#7) = true
      · unfold isHarvardZbbImm; rw [beq_iff_eq.mp hf7]
        generalize instrRs2 word = r2; revert r2; decide
      · simp [hf7] at hDec
    · rw [hf3]; rfl
    · rw [hf3]; rfl
    · rw [hf3]; rfl
    · rw [hf3] at hDec ⊢
      by_cases hf70 : (instrFunct7 word == 0#7) = true
      · unfold isHarvardZbbImm; rw [beq_iff_eq.mp hf70]
        generalize instrRs2 word = r2; revert r2; decide
      · by_cases hf720 : (instrFunct7 word == 0b0100000#7) = true
        · unfold isHarvardZbbImm; rw [beq_iff_eq.mp hf720]
          generalize instrRs2 word = r2; revert r2; decide
        · simp [hf70, hf720] at hDec
    · rw [hf3]; rfl
    · rw [hf3]; rfl
  · intro hOpc
    unfold Kraken.RISCV.decode32 at hDec
    have hOpEq : Kraken.RISCV.rvOpcode word = Kraken.RISCV.opReg := hOpc
    rw [hOpEq] at hDec
    simp only [show (Kraken.RISCV.opReg == Kraken.RISCV.opLui) = false from rfl,
      show (Kraken.RISCV.opReg == Kraken.RISCV.opAuipc) = false from rfl,
      show (Kraken.RISCV.opReg == Kraken.RISCV.opJal) = false from rfl,
      show (Kraken.RISCV.opReg == Kraken.RISCV.opJalr) = false from rfl,
      show (Kraken.RISCV.opReg == Kraken.RISCV.opBranch) = false from rfl,
      show (Kraken.RISCV.opReg == Kraken.RISCV.opLoad) = false from rfl,
      show (Kraken.RISCV.opReg == Kraken.RISCV.opStore) = false from rfl,
      show (Kraken.RISCV.opReg == Kraken.RISCV.opImm) = false from rfl,
      show (Kraken.RISCV.opReg == Kraken.RISCV.opImm32) = false from rfl,
      show (Kraken.RISCV.opReg == Kraken.RISCV.opReg) = true from rfl,
      Bool.false_eq_true, ↓reduceIte] at hDec
    unfold Kraken.RISCV.decodeOpReg at hDec; dsimp only at hDec
    rw [rvFunct3_eq, rvFunct7_eq] at hDec
    by_cases hf70 : (instrFunct7 word == 0#7) = true
    · rw [beq_iff_eq.mp hf70]; exact ⟨rfl, rfl, rfl⟩
    · rw [ite_eq_right hf70] at hDec
      by_cases hf720 : (instrFunct7 word == 0b0100000#7) = true
      · rw [beq_iff_eq.mp hf720] at hDec ⊢
        simp only [show (0b0100000#7 == 0b0100000#7) = true from rfl, ↓reduceIte] at hDec
        rcases bv3_cases (instrFunct3 word) with hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3
        · rw [hf3]; exact ⟨rfl, rfl, rfl⟩
        · simp [hf3] at hDec
        · simp [hf3] at hDec
        · simp [hf3] at hDec
        · simp [hf3] at hDec
        · rw [hf3]; exact ⟨rfl, rfl, rfl⟩
        · simp [hf3] at hDec
        · simp [hf3] at hDec
      · rw [ite_eq_right hf720] at hDec
        by_cases hf71 : (instrFunct7 word == 1#7) = true
        · simp only [hf71, ↓reduceIte] at hDec
          rcases bv3_cases (instrFunct3 word) with hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 <;>
            (simp [hf3] at hDec; subst hDec;
             simp [isTv0Rv32eInstr, isTv0Rv32eInstrBool] at hRv32e)
        · simp [hf71] at hDec
  · intro hOpc hf1
    unfold Kraken.RISCV.decode32 at hDec
    have hOpEq : Kraken.RISCV.rvOpcode word = Kraken.RISCV.opMiscMem := hOpc
    rw [hOpEq] at hDec
    simp only [show (Kraken.RISCV.opMiscMem == Kraken.RISCV.opLui) = false from rfl,
      show (Kraken.RISCV.opMiscMem == Kraken.RISCV.opAuipc) = false from rfl,
      show (Kraken.RISCV.opMiscMem == Kraken.RISCV.opJal) = false from rfl,
      show (Kraken.RISCV.opMiscMem == Kraken.RISCV.opJalr) = false from rfl,
      show (Kraken.RISCV.opMiscMem == Kraken.RISCV.opBranch) = false from rfl,
      show (Kraken.RISCV.opMiscMem == Kraken.RISCV.opLoad) = false from rfl,
      show (Kraken.RISCV.opMiscMem == Kraken.RISCV.opStore) = false from rfl,
      show (Kraken.RISCV.opMiscMem == Kraken.RISCV.opImm) = false from rfl,
      show (Kraken.RISCV.opMiscMem == Kraken.RISCV.opImm32) = false from rfl,
      show (Kraken.RISCV.opMiscMem == Kraken.RISCV.opReg) = false from rfl,
      show (Kraken.RISCV.opMiscMem == Kraken.RISCV.opReg32) = false from rfl,
      show (Kraken.RISCV.opMiscMem == Kraken.RISCV.opMiscMem) = true from rfl,
      Bool.false_eq_true, ↓reduceIte] at hDec
    unfold Kraken.RISCV.decodeMiscMem at hDec; dsimp only at hDec
    rw [rvFunct3_eq, hf1] at hDec
    simp only [show (1#3 == 0#3) = false from rfl, show (1#3 == 1#3) = true from rfl,
      Bool.false_eq_true, ↓reduceIte] at hDec
    cases hDec; simp [isTv0Rv32eInstr, isTv0Rv32eInstrBool] at hRv32e

private theorem tv0HarvardStep_eq_v2_of_base (s : Tv0ArchState) (word : BitVec 32)
    (iv ic : Bool) (rdata : BitVec 32) (bioIn : BitVec 8) (cyc mdRes : BitVec 32)
    (hNoZI : instrOpcode word = opcOpImm →
      isHarvardZbbImm (instrFunct3 word) (instrFunct7 word) (instrRs2 word) = false)
    (hNoOp : instrOpcode word = opcOp →
      isHarvardZbbReg (instrFunct3 word) (instrFunct7 word) (instrRs2 word) = false ∧
      isHarvardMulDiv (instrFunct7 word) = false ∧
      isHarvardClmul (instrFunct3 word) (instrFunct7 word) = false)
    (hNoFI : instrOpcode word = Spec.opcMiscM → instrFunct3 word ≠ 1#3) :
    let r := tv0HarvardStepWithMulDiv s word iv ic rdata bioIn cyc mdRes
    let v2 := Spec.tv0Step s word iv ic rdata bioIn cyc
    r.1 = v2.1 ∧ r.2.memOp = v2.2 := by
  unfold tv0HarvardStepWithMulDiv Spec.tv0Step
  cases s.halted
  · cases iv
    · exact ⟨rfl, rfl⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : (instrOpcode word == opcLui) = true
      · simp only [h1, ↓reduceIte]; cases Spec.isLegalReg (instrRd word) <;> exact ⟨rfl, rfl⟩
      simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (instrOpcode word == opcAuipc) = true
      · simp only [h2, ↓reduceIte]; cases Spec.isLegalReg (instrRd word) <;> exact ⟨rfl, rfl⟩
      simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : (instrOpcode word == opcJal) = true
      · simp only [h3, ↓reduceIte]
        cases Spec.isLegalReg (instrRd word) <;>
          cases (s.pc + immJ word).getLsbD 0 <;> exact ⟨rfl, rfl⟩
      simp only [h3, Bool.false_eq_true, ↓reduceIte]
      by_cases h4 : (instrOpcode word == opcJalr) = true
      · simp only [h4, ↓reduceIte]
        have hTgt0 : ((Spec.readRegBio s bioIn cyc (instrRs1 word) + immI word) &&&
            0xFFFFFFFE#32).getLsbD 0 = false := by simp
        simp only [hTgt0, Bool.or_false]
        cases hf3 : (instrFunct3 word == 0#3) <;> cases Spec.isLegalReg (instrRs1 word) <;>
          cases Spec.isLegalReg (instrRd word) <;> simp [bne, hf3]
      simp only [h4, Bool.false_eq_true, ↓reduceIte]
      by_cases h5 : (instrOpcode word == opcBranch) = true
      · simp only [h5, ↓reduceIte]
        cases isValidBranchF3 (instrFunct3 word) <;> cases Spec.isLegalReg (instrRs1 word) <;>
          cases Spec.isLegalReg (instrRs2 word) <;> try exact ⟨rfl, rfl⟩
        simp only [Bool.not_true, Bool.false_or, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
        cases (BranchOp.ofBv (instrFunct3 word)).eval
            (Spec.readRegBio s bioIn cyc (instrRs1 word))
            (Spec.readRegBio s bioIn cyc (instrRs2 word)) <;>
          cases (s.pc + immB word).getLsbD 0 <;> exact ⟨rfl, rfl⟩
      simp only [h5, Bool.false_eq_true, ↓reduceIte]
      by_cases h6 : (instrOpcode word == Spec.opcLoad) = true
      · simp only [h6, ↓reduceIte]
        cases isValidLoadF3 (instrFunct3 word) <;> cases Spec.isLegalReg (instrRs1 word) <;>
          cases Spec.isLegalReg (instrRd word) <;>
          cases Spec.memAligned (Spec.readRegBio s bioIn cyc (instrRs1 word) + immI word)
            (instrFunct3 word) <;> exact ⟨rfl, rfl⟩
      simp only [h6, Bool.false_eq_true, ↓reduceIte]
      by_cases h7 : (instrOpcode word == Spec.opcStore) = true
      · simp only [h7, ↓reduceIte]
        cases isValidStoreF3 (instrFunct3 word) <;> cases Spec.isLegalReg (instrRs1 word) <;>
          cases Spec.isLegalReg (instrRs2 word) <;>
          cases Spec.memAligned (Spec.readRegBio s bioIn cyc (instrRs1 word) + immS word)
            (instrFunct3 word) <;> exact ⟨rfl, rfl⟩
      simp only [h7, Bool.false_eq_true, ↓reduceIte]
      by_cases h8 : (instrOpcode word == opcOpImm) = true
      · simp only [h8, ↓reduceIte, hNoZI (beq_iff_eq.mp h8), Bool.false_eq_true]
        cases Spec.isLegalReg (instrRd word) <;> cases Spec.isLegalReg (instrRs1 word)
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          have hSh : (instrFunct3 word != 1#3 && instrFunct3 word != 5#3 ||
              instrFunct3 word == 1#3 && instrFunct7 word == 0#7 ||
              instrFunct3 word == 5#3 && (instrFunct7 word == 0#7 || instrFunct7 word == 32#7)) =
            !((instrFunct3 word == 1#3 || instrFunct3 word == 5#3) &&
              !(instrFunct3 word == 1#3 && instrFunct7 word == 0#7 ||
                instrFunct3 word == 5#3 &&
                  (instrFunct7 word == 0#7 || instrFunct7 word == 32#7))) := by
            generalize instrFunct3 word = f3; generalize instrFunct7 word = f7
            revert f3 f7; decide
          rw [hSh]
          cases ((instrFunct3 word == 1#3 || instrFunct3 word == 5#3) &&
            !(instrFunct3 word == 1#3 && instrFunct7 word == 0#7 ||
              instrFunct3 word == 5#3 && (instrFunct7 word == 0#7 || instrFunct7 word == 32#7))) <;>
            exact ⟨rfl, rfl⟩
      simp only [h8, Bool.false_eq_true, ↓reduceIte]
      by_cases h9 : (instrOpcode word == opcOp) = true
      · obtain ⟨hNoZR, hNoM, hNoC⟩ := hNoOp (beq_iff_eq.mp h9)
        simp only [h9, hNoZR, hNoM, hNoC, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
        cases (instrFunct7 word == 0#7 ||
            instrFunct7 word == 32#7 && (instrFunct3 word == 0#3 || instrFunct3 word == 5#3)) <;>
          cases Spec.isLegalReg (instrRd word) <;>
          cases Spec.isLegalReg (instrRs1 word) <;>
          cases Spec.isLegalReg (instrRs2 word) <;> exact ⟨rfl, rfl⟩
      simp only [h9, Bool.false_eq_true, ↓reduceIte]
      by_cases h10 : (instrOpcode word == Spec.opcMiscM) = true
      · simp only [h10, ↓reduceIte]
        have hne1 : (instrFunct3 word == 1#3) = false :=
          beq_false_of_ne (hNoFI (beq_iff_eq.mp h10))
        cases (instrFunct3 word == 0#3) <;> simp [hne1]
      simp only [h10, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, trivial⟩
  · exact ⟨rfl, rfl⟩

/-! ## 3. Modular Per-Extension Spec-to-Kraken Lemmas (`<= std3`) -/

private theorem tv0HarvardStep_refines_kraken_muldiv
    (s : Tv0ArchState) (kst : Kraken.RISCV.MachineState 32)
    (word : BitVec 32) (isComp : BitVec 1) (ins : Kraken.RISCV.Instr)
    (post : Kraken.RISCV.MachineState 32 → Prop) (bioIn : BitVec 8) (cyc : BitVec 32)
    (hRel : archRel s kst) (hOpc : instrOpcode word = opcOp) (hF7 : instrFunct7 word = 1#7)
    (hDecM : Kraken.RISCV.decodeOpReg word = some ins)
    (hLegal : isTv0HarvardInstr ins)
    (hExec : (Kraken.RISCV.execDecoded rv32imcbkcCfg kst
                (if isComp == 1#1 then 2 else 4) ins .done).All post) :
    let addr := Spec.readRegBio s bioIn cyc (instrRs1 word) + immI word
    let res := tv0HarvardStep s word true (isComp == 1#1)
                 (memWord32 kst.data.dmem addr (instrFunct3 word)) bioIn cyc
    ∃ kst', archRel res.1 kst' ∧
      kst'.data.dmem = applyTv0MemOp kst.data.dmem res.2.memOp ∧ post kst' := by
  dsimp only
  unfold Kraken.RISCV.decodeOpReg at hDecM; dsimp only at hDecM
  rw [rvFunct7_eq, rvFunct3_eq, hF7] at hDecM
  simp only [show (1#7 == 0#7) = false from rfl, show (1#7 == 0b0100000#7) = false from rfl,
    show (1#7 == 1#7) = true from rfl, Bool.false_eq_true, ↓reduceIte] at hDecM
  rcases bv3_cases (instrFunct3 word) with hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 <;>
  · rw [hf3] at hDecM
    simp (config := { decide := true }) only [↓reduceIte] at hDecM
    cases hDecM
    simp only [isTv0HarvardInstr, isTv0HarvardInstrBool, isTv0Rv32eInstrBool,
      isTv0HarvardMulDivBool, isTv0HarvardZbbBool, isTv0HarvardFenceIBool,
      Bool.false_or, Bool.or_false, Bool.and_eq_true, rvRd_eq, rvRs1_eq, rvRs2_eq,
      isRv32eReg_iff_lt16] at hLegal
    obtain ⟨⟨hrd, hr1⟩, hr2⟩ := hLegal
    unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
      Kraken.RISCV.MachineData.setReg at hExec
    dsimp only [rv32imcbkcCfg, Kraken.RISCV.Config.rv32imcbkc, Kraken.RISCV.Config.bits,
      Kraken.RISCV.Xlen.bits, Kraken.Effects.All] at hExec
    rw [rvRd_eq, rvRs1_eq, rvRs2_eq] at hExec
    unfold tv0HarvardStep tv0HarvardStepWithMulDiv
    simp only [hRel.1, hOpc, hF7, hf3, isHarvardMulDiv, isHarvardClmul,
      rvMulDivClmulEval, rvMulDivEval,
      isLegalReg_of_lt16 _ hrd, isLegalReg_of_lt16 _ hr1, isLegalReg_of_lt16 _ hr2,
      show (opcOp == opcLui) = false from rfl, show (opcOp == opcAuipc) = false from rfl,
      show (opcOp == opcJal) = false from rfl, show (opcOp == opcJalr) = false from rfl,
      show (opcOp == opcBranch) = false from rfl, show (opcOp == Spec.opcLoad) = false from rfl,
      show (opcOp == Spec.opcStore) = false from rfl, show (opcOp == opcOpImm) = false from rfl,
      show (opcOp == opcOp) = true from rfl, show (1#7 == 1#7) = true from rfl,
      Bool.not_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    simp (config := { decide := true }) only [↓reduceIte]
    rw [readRegBio_eq_kraken hRel bioIn cyc _ hr1, readRegBio_eq_kraken hRel bioIn cyc _ hr2]
    exact execDecoded_setReg_goal s kst isComp _ hrd _ post hRel hExec

private theorem pack32_zero_eq_zextH32 (a : BitVec 32) : pack32 a 0#32 = zextH32 a := by
  unfold pack32 zextH32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.zeroExtend,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_zero]
  by_cases h16 : i < 16 <;> simp [h16, hi]

private theorem tv0HarvardStep_refines_kraken_zbbReg
    (s : Tv0ArchState) (kst : Kraken.RISCV.MachineState 32)
    (word : BitVec 32) (isComp : BitVec 1) (ins : Kraken.RISCV.Instr)
    (post : Kraken.RISCV.MachineState 32 → Prop) (bioIn : BitVec 8) (cyc : BitVec 32)
    (hRel : archRel s kst) (hOpR : instrOpcode word = opcOp)
    (hDec : Kraken.RISCV.decode32Zbb .RV32 word = some ins)
    (hIsZbb : isTv0HarvardZbbBool ins = true)
    (hExec : (Kraken.RISCV.execDecoded rv32imcbkcCfg kst
                (if isComp == 1#1 then 2 else 4) ins .done).All post) :
    let addr := Spec.readRegBio s bioIn cyc (instrRs1 word) + immI word
    let res := tv0HarvardStep s word true (isComp == 1#1)
                 (memWord32 kst.data.dmem addr (instrFunct3 word)) bioIn cyc
    ∃ kst', archRel res.1 kst' ∧
      kst'.data.dmem = applyTv0MemOp kst.data.dmem res.2.memOp ∧ post kst' := by
  dsimp only
  unfold Kraken.RISCV.decode32Zbb at hDec
  dsimp only at hDec
  have hOpEq : Kraken.RISCV.rvOpcode word = Kraken.RISCV.opReg := hOpR
  rw [hOpEq, rvRd_eq, rvRs1_eq, rvRs2_eq, rvFunct3_eq, rvFunct7_eq] at hDec
  simp only [show (Kraken.RISCV.opReg == Kraken.RISCV.opReg) = true from rfl, ↓reduceIte] at hDec
  by_cases hf20 : (instrFunct7 word == 0x20#7) = true
  · have hf20' := beq_iff_eq.mp hf20
    simp only [hf20, ↓reduceIte] at hDec
    rcases bv3_cases (instrFunct3 word) with hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3
    all_goals
      rw [hf3] at hDec
      simp (config := { decide := true }) only [↓reduceIte] at hDec
      cases hDec
    all_goals
      simp only [isTv0HarvardZbbBool, Bool.and_eq_true, isRv32eReg_iff_lt16] at hIsZbb
      obtain ⟨⟨hrd, hr1⟩, hr2⟩ := hIsZbb
      unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
        Kraken.RISCV.MachineData.setReg at hExec
      dsimp only [rv32imcbkcCfg, Kraken.RISCV.Config.rv32imcbkc, Kraken.RISCV.Config.bits,
        Kraken.RISCV.Xlen.bits, Kraken.Effects.All] at hExec
      unfold tv0HarvardStep tv0HarvardStepWithMulDiv
      simp only [hRel.1, hOpR, hf20', hf3, isHarvardMulDiv, isHarvardClmul, isHarvardZbbReg,
        evalHarvardZbbReg, isLegalReg_of_lt16 _ hrd, isLegalReg_of_lt16 _ hr1,
        isLegalReg_of_lt16 _ hr2, andn32, orn32, xnor32]
      simp (config := { decide := true }) only [↓reduceIte]
      rw [readRegBio_eq_kraken hRel bioIn cyc _ hr1, readRegBio_eq_kraken hRel bioIn cyc _ hr2]
      exact execDecoded_setReg_goal s kst isComp _ hrd _ post hRel hExec
  · rw [ite_eq_right hf20] at hDec
    by_cases hf05 : (instrFunct7 word == 0x05#7) = true
    · have hf05' := beq_iff_eq.mp hf05
      simp only [hf05, ↓reduceIte] at hDec
      rcases bv3_cases (instrFunct3 word) with hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3
      all_goals
        rw [hf3] at hDec
        simp (config := { decide := true }) only [↓reduceIte] at hDec
        cases hDec
      all_goals
        simp only [isTv0HarvardZbbBool, Bool.and_eq_true, isRv32eReg_iff_lt16] at hIsZbb
        obtain ⟨⟨hrd, hr1⟩, hr2⟩ := hIsZbb
        unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
          Kraken.RISCV.MachineData.setReg at hExec
        dsimp only [rv32imcbkcCfg, Kraken.RISCV.Config.rv32imcbkc, Kraken.RISCV.Config.bits,
          Kraken.RISCV.Xlen.bits, Kraken.Effects.All] at hExec
        unfold tv0HarvardStep tv0HarvardStepWithMulDiv
        simp only [hRel.1, hOpR, hf05', hf3, isHarvardMulDiv, isHarvardClmul, isHarvardZbbReg,
          evalHarvardZbbReg, isLegalReg_of_lt16 _ hrd, isLegalReg_of_lt16 _ hr1,
          isLegalReg_of_lt16 _ hr2, min32, minu32, max32, maxu32]
        simp (config := { decide := true }) only [↓reduceIte]
        rw [readRegBio_eq_kraken hRel bioIn cyc _ hr1, readRegBio_eq_kraken hRel bioIn cyc _ hr2]
        exact execDecoded_setReg_goal s kst isComp _ hrd _ post hRel hExec
    · rw [ite_eq_right hf05] at hDec
      by_cases hf30 : (instrFunct7 word == 0x30#7) = true
      · have hf30' := beq_iff_eq.mp hf30
        simp only [hf30, ↓reduceIte] at hDec
        rcases bv3_cases (instrFunct3 word) with hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3
        all_goals
          rw [hf3] at hDec
          simp (config := { decide := true }) only [↓reduceIte] at hDec
          cases hDec
        all_goals
          simp only [isTv0HarvardZbbBool, Bool.and_eq_true, isRv32eReg_iff_lt16] at hIsZbb
          obtain ⟨⟨hrd, hr1⟩, hr2⟩ := hIsZbb
          unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
            Kraken.RISCV.MachineData.setReg at hExec
          dsimp only [rv32imcbkcCfg, Kraken.RISCV.Config.rv32imcbkc, Kraken.RISCV.Config.bits,
            Kraken.RISCV.Xlen.bits, Kraken.Effects.All] at hExec
          unfold tv0HarvardStep tv0HarvardStepWithMulDiv
          simp only [hRel.1, hOpR, hf30', hf3, isHarvardMulDiv, isHarvardClmul, isHarvardZbbReg,
            evalHarvardZbbReg, isLegalReg_of_lt16 _ hrd, isLegalReg_of_lt16 _ hr1,
            isLegalReg_of_lt16 _ hr2]
          simp (config := { decide := true }) only [↓reduceIte]
          rw [readRegBio_eq_kraken hRel bioIn cyc _ hr1, readRegBio_eq_kraken hRel bioIn cyc _ hr2]
          first
          | (rw [rol32_eq_kraken]
             exact execDecoded_setReg_goal s kst isComp _ hrd _ post hRel hExec)
          | (rw [ror32_eq_kraken]
             exact execDecoded_setReg_goal s kst isComp _ hrd _ post hRel hExec)
      · rw [ite_eq_right hf30] at hDec
        by_cases hzh : (instrFunct7 word == 0x04#7 && instrFunct3 word == 4#3 &&
            instrRs2 word == 0#5) = true
        · simp only [hzh, ↓reduceIte] at hDec
          cases hDec
          simp only [Bool.and_eq_true] at hzh
          have hf04' := beq_iff_eq.mp hzh.1.1
          have hf4' := beq_iff_eq.mp hzh.1.2
          have hr20 := beq_iff_eq.mp hzh.2
          simp only [isTv0HarvardZbbBool, Bool.and_eq_true, isRv32eReg_iff_lt16] at hIsZbb
          obtain ⟨hrd, hr1⟩ := hIsZbb
          unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
            Kraken.RISCV.MachineData.setReg at hExec
          dsimp only [rv32imcbkcCfg, Kraken.RISCV.Config.rv32imcbkc, Kraken.RISCV.Config.bits,
            Kraken.RISCV.Xlen.bits, Kraken.Effects.All] at hExec
          unfold tv0HarvardStep tv0HarvardStepWithMulDiv
          simp only [hRel.1, hOpR, hf04', hf4', hr20, isHarvardMulDiv, isHarvardClmul,
            isHarvardZbbReg, evalHarvardZbbReg, isLegalReg_of_lt16 _ hrd, isLegalReg_of_lt16 _ hr1,
            show Spec.isLegalReg 0#5 = true from rfl,
            show Spec.readRegBio s bioIn cyc 0#5 = 0#32 from rfl]
          simp (config := { decide := true }) only [↓reduceIte]
          rw [readRegBio_eq_kraken hRel bioIn cyc _ hr1, pack32_zero_eq_zextH32, zextH32_eq_kraken]
          exact execDecoded_setReg_goal s kst isComp _ hrd _ post hRel hExec
        · simp [hzh] at hDec

private theorem tv0HarvardStep_refines_kraken_zbbImm
    (s : Tv0ArchState) (kst : Kraken.RISCV.MachineState 32)
    (word : BitVec 32) (isComp : BitVec 1) (ins : Kraken.RISCV.Instr)
    (post : Kraken.RISCV.MachineState 32 → Prop) (bioIn : BitVec 8) (cyc : BitVec 32)
    (hRel : archRel s kst) (hOpI : instrOpcode word = opcOpImm)
    (hDec : Kraken.RISCV.decode32Zbb .RV32 word = some ins)
    (hIsZbb : isTv0HarvardZbbBool ins = true)
    (hExec : (Kraken.RISCV.execDecoded rv32imcbkcCfg kst
                (if isComp == 1#1 then 2 else 4) ins .done).All post) :
    let addr := Spec.readRegBio s bioIn cyc (instrRs1 word) + immI word
    let res := tv0HarvardStep s word true (isComp == 1#1)
                 (memWord32 kst.data.dmem addr (instrFunct3 word)) bioIn cyc
    ∃ kst', archRel res.1 kst' ∧
      kst'.data.dmem = applyTv0MemOp kst.data.dmem res.2.memOp ∧ post kst' := by
  dsimp only
  unfold Kraken.RISCV.decode32Zbb at hDec; dsimp only at hDec
  have hOpEq : Kraken.RISCV.rvOpcode word = Kraken.RISCV.opImm := hOpI
  rw [hOpEq, rvRd_eq, rvRs1_eq, rvFunct3_eq, rvFunct7_eq] at hDec
  simp only [show (Kraken.RISCV.opImm == Kraken.RISCV.opReg) = false from rfl,
    show (Kraken.RISCV.opImm == Kraken.RISCV.opReg32) = false from rfl,
    show (Kraken.RISCV.opImm == Kraken.RISCV.opImm) = true from rfl,
    Bool.false_eq_true, ↓reduceIte] at hDec
  have hImm12 : word.extractLsb' 20 12 = instrFunct7 word ++ instrRs2 word := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [instrFunct7, instrRs2, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    by_cases h5 : i < 5
    · simp [h5, hi]
    · simp [h5, hi, show i - 5 < 7 by omega, show 25 + (i - 5) = 20 + i by omega]
  rw [hImm12] at hDec
  by_cases hf1 : (instrFunct3 word == 1#3) = true
  · have hf1' := beq_iff_eq.mp hf1
    simp only [hf1, ↓reduceIte] at hDec
    cases h600 : (instrFunct7 word ++ instrRs2 word == 0x600#12) <;>
      cases h601 : (instrFunct7 word ++ instrRs2 word == 0x601#12) <;>
      cases h602 : (instrFunct7 word ++ instrRs2 word == 0x602#12) <;>
      cases h604 : (instrFunct7 word ++ instrRs2 word == 0x604#12) <;>
      cases h605 : (instrFunct7 word ++ instrRs2 word == 0x605#12)
    all_goals
      simp only [h600, h601, h602, h604, h605, Bool.false_eq_true, ↓reduceIte] at hDec
      try cases hDec
    all_goals
      simp only [isTv0HarvardZbbBool, Bool.and_eq_true, isRv32eReg_iff_lt16] at hIsZbb
      obtain ⟨hrd, hr1⟩ := hIsZbb
      unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
        Kraken.RISCV.MachineData.setReg at hExec
      dsimp only [rv32imcbkcCfg, Kraken.RISCV.Config.rv32imcbkc, Kraken.RISCV.Config.bits,
        Kraken.RISCV.Xlen.bits, Kraken.Effects.All] at hExec
      unfold tv0HarvardStep tv0HarvardStepWithMulDiv
      simp only [hRel.1, hOpI, hf1', isHarvardZbbImm, evalHarvardZbbImm,
        h600, h601, h602, h604, h605, isLegalReg_of_lt16 _ hrd, isLegalReg_of_lt16 _ hr1]
      simp (config := { decide := true }) only [↓reduceIte]
      rw [readRegBio_eq_kraken hRel bioIn cyc _ hr1]
      first
      | (rw [clz32_eq_kraken]; exact execDecoded_setReg_goal s kst isComp _ hrd _ post hRel hExec)
      | (rw [ctz32_eq_kraken]; exact execDecoded_setReg_goal s kst isComp _ hrd _ post hRel hExec)
      | (unfold cpop32; exact execDecoded_setReg_goal s kst isComp _ hrd _ post hRel hExec)
      | (rw [sextB32_eq_kraken]; exact execDecoded_setReg_goal s kst isComp _ hrd _ post hRel hExec)
      | (rw [sextH32_eq_kraken]; exact execDecoded_setReg_goal s kst isComp _ hrd _ post hRel hExec)
  · rw [ite_eq_right hf1] at hDec
    by_cases hf5 : (instrFunct3 word == 5#3) = true
    · have hf5' := beq_iff_eq.mp hf5
      simp only [hf5, ↓reduceIte] at hDec
      cases h287 : (instrFunct7 word ++ instrRs2 word == 0x287#12) <;>
        cases h698 : (instrFunct7 word ++ instrRs2 word == 0x698#12) <;>
        cases hf30 : (instrFunct7 word == 0x30#7)
      all_goals
        simp only [h287, h698, hf30, Bool.false_eq_true, ↓reduceIte] at hDec
        try (cases hDec; done)
      all_goals
        have hEqI := Option.some.inj hDec
        subst hEqI
        simp only [isTv0HarvardZbbBool, Bool.and_eq_true, isRv32eReg_iff_lt16] at hIsZbb
        unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
          Kraken.RISCV.MachineData.setReg at hExec
        dsimp only [rv32imcbkcCfg, Kraken.RISCV.Config.rv32imcbkc, Kraken.RISCV.Config.bits,
          Kraken.RISCV.Xlen.bits, Kraken.Effects.All] at hExec
        unfold tv0HarvardStep tv0HarvardStepWithMulDiv
        first
        | (obtain ⟨hrd, hr1⟩ := hIsZbb
           have hEq12 : instrFunct7 word ++ instrRs2 word = 0x287#12 := beq_iff_eq.mp h287
           have hf7 : instrFunct7 word = 0x14#7 := by
             have h1 := congrArg (·.extractLsb' 5 7) hEq12
             have h2 : (instrFunct7 word ++ instrRs2 word).extractLsb' 5 7 = instrFunct7 word := by
               apply BitVec.eq_of_getLsbD_eq; intro k hk
               rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
               simp [hk, show ¬(5 + k < 5) by omega]
             rwa [h2] at h1
           simp only [hRel.1, hOpI, hf5', isHarvardZbbImm, evalHarvardZbbImm,
             hEq12, isLegalReg_of_lt16 _ hrd, isLegalReg_of_lt16 _ hr1]
           simp only [hf7]
           simp (config := { decide := true }) only [↓reduceIte]
           rw [readRegBio_eq_kraken hRel bioIn cyc _ hr1, orcB32_eq_kraken]
           exact execDecoded_setReg_goal s kst isComp _ hrd _ post hRel hExec)
        | (obtain ⟨hrd, hr1⟩ := hIsZbb
           have hEq12 : instrFunct7 word ++ instrRs2 word = 0x698#12 := beq_iff_eq.mp h698
           have hf7 : instrFunct7 word = 0x34#7 := by
             have h1 := congrArg (·.extractLsb' 5 7) hEq12
             have h2 : (instrFunct7 word ++ instrRs2 word).extractLsb' 5 7 = instrFunct7 word := by
               apply BitVec.eq_of_getLsbD_eq; intro k hk
               rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
               simp [hk, show ¬(5 + k < 5) by omega]
             rwa [h2] at h1
           simp only [hRel.1, hOpI, hf5', isHarvardZbbImm, evalHarvardZbbImm,
             hEq12, isLegalReg_of_lt16 _ hrd, isLegalReg_of_lt16 _ hr1]
           simp only [hf7]
           simp (config := { decide := true }) only [↓reduceIte]
           rw [readRegBio_eq_kraken hRel bioIn cyc _ hr1, rev8_32_eq_kraken]
           exact execDecoded_setReg_goal s kst isComp _ hrd _ post hRel hExec)
        | (obtain ⟨⟨hrd, hr1⟩, _⟩ := hIsZbb
           have hLt32 : (word.extractLsb' 20 5).toNat < 32 := (word.extractLsb' 20 5).isLt
           simp only [hLt32, decide_true] at hExec
           have hf30Eq : instrFunct7 word = 0x30#7 := beq_iff_eq.mp hf30
           have hNe287 : (0x30#7 ++ instrRs2 word == 0x287#12) = false := by
             generalize instrRs2 word = r2; revert r2; decide
           have hNe698 : (0x30#7 ++ instrRs2 word == 0x698#12) = false := by
             generalize instrRs2 word = r2; revert r2; decide
           have hNe687 : (0x30#7 ++ instrRs2 word == 0x687#12) = false := by
             generalize instrRs2 word = r2; revert r2; decide
           have hNe08F : (0x30#7 ++ instrRs2 word == 0x08F#12) = false := by
             generalize instrRs2 word = r2; revert r2; decide
           simp only [hRel.1, hOpI, hf5', isHarvardZbbImm, evalHarvardZbbImm,
             hf30Eq, hNe287, hNe698, hNe687, hNe08F,
             isLegalReg_of_lt16 _ hrd, isLegalReg_of_lt16 _ hr1]
           simp (config := { decide := true }) only [↓reduceIte]
           rw [readRegBio_eq_kraken hRel bioIn cyc _ hr1, ror32_eq_kraken]
           have hZ : ((instrRs2 word).zeroExtend 32).toNat % 32 =
               (word.extractLsb' 20 5).toNat := by
             simp only [instrRs2, BitVec.zeroExtend, BitVec.toNat_setWidth]
             have hlt := (word.extractLsb' 20 5).isLt
             rw [Nat.mod_eq_of_lt (by omega : (word.extractLsb' 20 5).toNat < 2 ^ 32)]
             exact Nat.mod_eq_of_lt hlt
           rw [hZ]
           exact execDecoded_setReg_goal s kst isComp _ hrd _ post hRel hExec)
    · simp [hf5] at hDec

private theorem zext32_rs2_mod32 (word : BitVec 32) :
    ((instrRs2 word).zeroExtend 32).toNat % 32 = (word.extractLsb' 20 5).toNat := by
  simp only [instrRs2, BitVec.zeroExtend, BitVec.toNat_setWidth]
  have hlt := (word.extractLsb' 20 5).isLt
  rw [Nat.mod_eq_of_lt (by omega : (word.extractLsb' 20 5).toNat < 2 ^ 32)]
  exact Nat.mod_eq_of_lt hlt

private theorem tv0HarvardStep_refines_kraken_zba
    (s : Tv0ArchState) (kst : Kraken.RISCV.MachineState 32)
    (word : BitVec 32) (isComp : BitVec 1) (ins : Kraken.RISCV.Instr)
    (post : Kraken.RISCV.MachineState 32 → Prop) (bioIn : BitVec 8) (cyc : BitVec 32)
    (hRel : archRel s kst) (hDec : Kraken.RISCV.decode32Zba word = some ins)
    (hLegal : isTv0HarvardInstr ins)
    (hExec : (Kraken.RISCV.execDecoded rv32imcbkcCfg kst
                (if isComp == 1#1 then 2 else 4) ins .done).All post) :
    let addr := Spec.readRegBio s bioIn cyc (instrRs1 word) + immI word
    let res := tv0HarvardStep s word true (isComp == 1#1)
                 (memWord32 kst.data.dmem addr (instrFunct3 word)) bioIn cyc
    ∃ kst', archRel res.1 kst' ∧
      kst'.data.dmem = applyTv0MemOp kst.data.dmem res.2.memOp ∧ post kst' := by
  dsimp only; unfold Kraken.RISCV.decode32Zba at hDec; dsimp only at hDec
  rw [rvRd_eq, rvRs1_eq, rvRs2_eq, rvFunct3_eq, rvFunct7_eq] at hDec
  by_cases hc :
      (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opReg && instrFunct7 word == 0x10#7) = true
  · simp only [hc, ↓reduceIte] at hDec
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    rcases bv3_cases (instrFunct3 word) with hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3
    all_goals
      rw [hf3] at hDec; simp (config := { decide := true }) only [↓reduceIte] at hDec; cases hDec
    all_goals
      simp only [isTv0HarvardInstr, isTv0HarvardInstrBool, isTv0Rv32eInstrBool,
        isTv0HarvardMulDivBool, isTv0HarvardZbbBool, isTv0HarvardFenceIBool,
        Bool.false_or, Bool.or_false, Bool.and_eq_true, isRv32eReg_iff_lt16] at hLegal
      obtain ⟨⟨hrd, hr1⟩, hr2⟩ := hLegal
      unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
        Kraken.RISCV.MachineData.setReg at hExec
      dsimp only [rv32imcbkcCfg, Kraken.RISCV.Config.rv32imcbkc, Kraken.RISCV.Config.bits,
        Kraken.RISCV.Xlen.bits, Kraken.Effects.All] at hExec
      unfold tv0HarvardStep tv0HarvardStepWithMulDiv
      simp only [hRel.1, show instrOpcode word = opcOp from hc.1, hc.2, hf3,
        isHarvardMulDiv, isHarvardClmul, isHarvardZbbReg, evalHarvardZbbReg,
        isLegalReg_of_lt16 _ hrd, isLegalReg_of_lt16 _ hr1, isLegalReg_of_lt16 _ hr2,
        sh1add32, sh2add32, sh3add32]
      simp (config := { decide := true }) only [↓reduceIte]
      rw [readRegBio_eq_kraken hRel bioIn cyc _ hr1, readRegBio_eq_kraken hRel bioIn cyc _ hr2]
      exact execDecoded_setReg_goal s kst isComp _ hrd _ post hRel hExec
  · simp [hc] at hDec

private theorem bv_hi7_of_append (f7 : BitVec 7) (r2 : BitVec 5) :
    (f7 ++ r2).extractLsb' 5 7 = f7 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hk, show ¬(5 + k < 5) by omega]

private theorem bv_append_ne_c12 (f7 : BitVec 7) (r2 : BitVec 5) (c : BitVec 12)
    (hc : c.extractLsb' 5 7 ≠ f7) : (f7 ++ r2 == c) = false := by
  cases heq : (f7 ++ r2 == c)
  · rfl
  · exfalso; apply hc
    have h1 := congrArg (·.extractLsb' 5 7) (beq_iff_eq.mp heq)
    rw [bv_hi7_of_append] at h1; exact h1.symm

private theorem tv0HarvardStep_refines_kraken_zbs
    (s : Tv0ArchState) (kst : Kraken.RISCV.MachineState 32)
    (word : BitVec 32) (isComp : BitVec 1) (ins : Kraken.RISCV.Instr)
    (post : Kraken.RISCV.MachineState 32 → Prop) (bioIn : BitVec 8) (cyc : BitVec 32)
    (hRel : archRel s kst) (hDec : Kraken.RISCV.decode32Zbs .RV32 word = some ins)
    (hLegal : isTv0HarvardInstr ins)
    (hExec : (Kraken.RISCV.execDecoded rv32imcbkcCfg kst
                (if isComp == 1#1 then 2 else 4) ins .done).All post) :
    let addr := Spec.readRegBio s bioIn cyc (instrRs1 word) + immI word
    let res := tv0HarvardStep s word true (isComp == 1#1)
                 (memWord32 kst.data.dmem addr (instrFunct3 word)) bioIn cyc
    ∃ kst', archRel res.1 kst' ∧
      kst'.data.dmem = applyTv0MemOp kst.data.dmem res.2.memOp ∧ post kst' := by
  dsimp only; unfold Kraken.RISCV.decode32Zbs at hDec; dsimp only at hDec
  rw [rvRd_eq, rvRs1_eq, rvRs2_eq, rvFunct3_eq, rvFunct7_eq] at hDec
  by_cases hopR : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opReg) = true
  · have hOpR : instrOpcode word = opcOp := beq_iff_eq.mp hopR
    simp only [hopR, ↓reduceIte] at hDec
    have hF : (instrFunct3 word = 1#3 ∧ (instrFunct7 word = 0x14#7 ∨ instrFunct7 word = 0x24#7 ∨
        instrFunct7 word = 0x34#7)) ∨ (instrFunct3 word = 5#3 ∧ instrFunct7 word = 0x24#7) := by
      split at hDec
      · rename_i hf1
        split at hDec; · rename_i hf7; exact Or.inl ⟨beq_iff_eq.mp hf1, Or.inl (beq_iff_eq.mp hf7)⟩
        split at hDec
        · rename_i _ hf7; exact Or.inl ⟨beq_iff_eq.mp hf1, Or.inr (Or.inl (beq_iff_eq.mp hf7))⟩
        split at hDec
        · rename_i _ _ hf7
          exact Or.inl ⟨beq_iff_eq.mp hf1, Or.inr (Or.inr (beq_iff_eq.mp hf7))⟩
        cases hDec
      · split at hDec
        · rename_i _ hf5; simp only [Bool.and_eq_true, beq_iff_eq] at hf5; exact Or.inr hf5
        · cases hDec
    rcases hF with ⟨hf3, hf7 | hf7 | hf7⟩ | ⟨hf3, hf7⟩
    all_goals
      rw [hf3, hf7] at hDec
      simp (config := { decide := true }) only [↓reduceIte] at hDec; cases hDec
      simp only [isTv0HarvardInstr, isTv0HarvardInstrBool, isTv0Rv32eInstrBool,
        isTv0HarvardMulDivBool, isTv0HarvardZbbBool, isTv0HarvardFenceIBool,
        Bool.false_or, Bool.or_false, Bool.and_eq_true, isRv32eReg_iff_lt16] at hLegal
      obtain ⟨⟨hrd, hr1⟩, hr2⟩ := hLegal
      unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
        Kraken.RISCV.MachineData.setReg at hExec
      dsimp only [rv32imcbkcCfg, Kraken.RISCV.Config.rv32imcbkc, Kraken.RISCV.Config.bits,
        Kraken.RISCV.Xlen.bits, Kraken.Effects.All] at hExec
      unfold tv0HarvardStep tv0HarvardStepWithMulDiv
      simp only [hRel.1, hOpR, hf3, hf7, isHarvardMulDiv, isHarvardClmul, isHarvardZbbReg,
        evalHarvardZbbReg, isLegalReg_of_lt16 _ hrd, isLegalReg_of_lt16 _ hr1,
        isLegalReg_of_lt16 _ hr2]
      simp (config := { decide := true }) only [↓reduceIte]
      rw [readRegBio_eq_kraken hRel bioIn cyc _ hr1, readRegBio_eq_kraken hRel bioIn cyc _ hr2]
      first
      | (rw [bset32_eq_kraken]; exact execDecoded_setReg_goal s kst isComp _ hrd _ post hRel hExec)
      | (rw [bclr32_eq_kraken]; exact execDecoded_setReg_goal s kst isComp _ hrd _ post hRel hExec)
      | (rw [binv32_eq_kraken]; exact execDecoded_setReg_goal s kst isComp _ hrd _ post hRel hExec)
      | (rw [bext32_eq_kraken]; exact execDecoded_setReg_goal s kst isComp _ hrd _ post hRel hExec)
  · rw [ite_eq_right hopR] at hDec
    by_cases hopI : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opImm) = true
    · have hOpI : instrOpcode word = opcOpImm := beq_iff_eq.mp hopI
      simp only [hopI, ↓reduceIte] at hDec
      have hF : (instrFunct3 word = 1#3 ∧ (instrFunct7 word = 0x14#7 ∨ instrFunct7 word = 0x24#7 ∨
          instrFunct7 word = 0x34#7)) ∨ (instrFunct3 word = 5#3 ∧ instrFunct7 word = 0x24#7) := by
        split at hDec
        · rename_i hf1
          split at hDec
          · rename_i hf7; exact Or.inl ⟨beq_iff_eq.mp hf1, Or.inl (beq_iff_eq.mp hf7)⟩
          split at hDec
          · rename_i _ hf7; exact Or.inl ⟨beq_iff_eq.mp hf1, Or.inr (Or.inl (beq_iff_eq.mp hf7))⟩
          split at hDec
          · rename_i _ _ hf7
            exact Or.inl ⟨beq_iff_eq.mp hf1, Or.inr (Or.inr (beq_iff_eq.mp hf7))⟩
          cases hDec
        · split at hDec
          · rename_i _ hf5; simp only [Bool.and_eq_true, beq_iff_eq] at hf5; exact Or.inr hf5
          · cases hDec
      have hLt32 : (word.extractLsb' 20 5).toNat < 32 := (word.extractLsb' 20 5).isLt
      rcases hF with ⟨hf3, hf7 | hf7 | hf7⟩ | ⟨hf3, hf7⟩
      · rw [hf3, hf7] at hDec; simp (config := { decide := true }) only [↓reduceIte] at hDec
        have hEqI := Option.some.inj hDec; subst hEqI
        simp only [isTv0HarvardInstr, isTv0HarvardInstrBool, isTv0Rv32eInstrBool,
          isTv0HarvardMulDivBool, isTv0HarvardZbbBool, isTv0HarvardFenceIBool,
          Bool.false_or, Bool.or_false, Bool.and_eq_true, isRv32eReg_iff_lt16] at hLegal
        obtain ⟨⟨hrd, hr1⟩, _⟩ := hLegal
        unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
          Kraken.RISCV.MachineData.setReg at hExec
        dsimp only [rv32imcbkcCfg, Kraken.RISCV.Config.rv32imcbkc, Kraken.RISCV.Config.bits,
          Kraken.RISCV.Xlen.bits, Kraken.Effects.All] at hExec
        simp only [hLt32, decide_true] at hExec
        unfold tv0HarvardStep tv0HarvardStepWithMulDiv
        simp only [hRel.1, hOpI, hf3, hf7, isHarvardZbbImm, evalHarvardZbbImm,
          isLegalReg_of_lt16 _ hrd, isLegalReg_of_lt16 _ hr1,
          bv_append_ne_c12 0x14#7 _ 0x600#12 (by decide),
          bv_append_ne_c12 0x14#7 _ 0x601#12 (by decide),
          bv_append_ne_c12 0x14#7 _ 0x602#12 (by decide),
          bv_append_ne_c12 0x14#7 _ 0x604#12 (by decide),
          bv_append_ne_c12 0x14#7 _ 0x605#12 (by decide),
          bv_append_ne_c12 0x14#7 _ 0x08F#12 (by decide)]
        simp (config := { decide := true }) only [↓reduceIte]
        rw [readRegBio_eq_kraken hRel bioIn cyc _ hr1, bset32_eq_kraken, zext32_rs2_mod32]
        exact execDecoded_setReg_goal s kst isComp _ hrd _ post hRel hExec
      · rw [hf3, hf7] at hDec; simp (config := { decide := true }) only [↓reduceIte] at hDec
        have hEqI := Option.some.inj hDec; subst hEqI
        simp only [isTv0HarvardInstr, isTv0HarvardInstrBool, isTv0Rv32eInstrBool,
          isTv0HarvardMulDivBool, isTv0HarvardZbbBool, isTv0HarvardFenceIBool,
          Bool.false_or, Bool.or_false, Bool.and_eq_true, isRv32eReg_iff_lt16] at hLegal
        obtain ⟨⟨hrd, hr1⟩, _⟩ := hLegal
        unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
          Kraken.RISCV.MachineData.setReg at hExec
        dsimp only [rv32imcbkcCfg, Kraken.RISCV.Config.rv32imcbkc, Kraken.RISCV.Config.bits,
          Kraken.RISCV.Xlen.bits, Kraken.Effects.All] at hExec
        simp only [hLt32, decide_true] at hExec
        unfold tv0HarvardStep tv0HarvardStepWithMulDiv
        simp only [hRel.1, hOpI, hf3, hf7, isHarvardZbbImm, evalHarvardZbbImm,
          isLegalReg_of_lt16 _ hrd, isLegalReg_of_lt16 _ hr1,
          bv_append_ne_c12 0x24#7 _ 0x600#12 (by decide),
          bv_append_ne_c12 0x24#7 _ 0x601#12 (by decide),
          bv_append_ne_c12 0x24#7 _ 0x602#12 (by decide),
          bv_append_ne_c12 0x24#7 _ 0x604#12 (by decide),
          bv_append_ne_c12 0x24#7 _ 0x605#12 (by decide),
          bv_append_ne_c12 0x24#7 _ 0x08F#12 (by decide)]
        simp (config := { decide := true }) only [↓reduceIte]
        rw [readRegBio_eq_kraken hRel bioIn cyc _ hr1, bclr32_eq_kraken, zext32_rs2_mod32]
        exact execDecoded_setReg_goal s kst isComp _ hrd _ post hRel hExec
      · rw [hf3, hf7] at hDec; simp (config := { decide := true }) only [↓reduceIte] at hDec
        have hEqI := Option.some.inj hDec; subst hEqI
        simp only [isTv0HarvardInstr, isTv0HarvardInstrBool, isTv0Rv32eInstrBool,
          isTv0HarvardMulDivBool, isTv0HarvardZbbBool, isTv0HarvardFenceIBool,
          Bool.false_or, Bool.or_false, Bool.and_eq_true, isRv32eReg_iff_lt16] at hLegal
        obtain ⟨⟨hrd, hr1⟩, _⟩ := hLegal
        unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
          Kraken.RISCV.MachineData.setReg at hExec
        dsimp only [rv32imcbkcCfg, Kraken.RISCV.Config.rv32imcbkc, Kraken.RISCV.Config.bits,
          Kraken.RISCV.Xlen.bits, Kraken.Effects.All] at hExec
        simp only [hLt32, decide_true] at hExec
        unfold tv0HarvardStep tv0HarvardStepWithMulDiv
        simp only [hRel.1, hOpI, hf3, hf7, isHarvardZbbImm, evalHarvardZbbImm,
          isLegalReg_of_lt16 _ hrd, isLegalReg_of_lt16 _ hr1,
          bv_append_ne_c12 0x34#7 _ 0x600#12 (by decide),
          bv_append_ne_c12 0x34#7 _ 0x601#12 (by decide),
          bv_append_ne_c12 0x34#7 _ 0x602#12 (by decide),
          bv_append_ne_c12 0x34#7 _ 0x604#12 (by decide),
          bv_append_ne_c12 0x34#7 _ 0x605#12 (by decide),
          bv_append_ne_c12 0x34#7 _ 0x08F#12 (by decide)]
        simp (config := { decide := true }) only [↓reduceIte]
        rw [readRegBio_eq_kraken hRel bioIn cyc _ hr1, binv32_eq_kraken, zext32_rs2_mod32]
        exact execDecoded_setReg_goal s kst isComp _ hrd _ post hRel hExec
      · rw [hf3, hf7] at hDec; simp (config := { decide := true }) only [↓reduceIte] at hDec
        have hEqI := Option.some.inj hDec; subst hEqI
        simp only [isTv0HarvardInstr, isTv0HarvardInstrBool, isTv0Rv32eInstrBool,
          isTv0HarvardMulDivBool, isTv0HarvardZbbBool, isTv0HarvardFenceIBool,
          Bool.false_or, Bool.or_false, Bool.and_eq_true, isRv32eReg_iff_lt16] at hLegal
        obtain ⟨⟨hrd, hr1⟩, _⟩ := hLegal
        unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
          Kraken.RISCV.MachineData.setReg at hExec
        dsimp only [rv32imcbkcCfg, Kraken.RISCV.Config.rv32imcbkc, Kraken.RISCV.Config.bits,
          Kraken.RISCV.Xlen.bits, Kraken.Effects.All] at hExec
        simp only [hLt32, decide_true] at hExec
        unfold tv0HarvardStep tv0HarvardStepWithMulDiv
        simp only [hRel.1, hOpI, hf3, hf7, isHarvardZbbImm, evalHarvardZbbImm,
          isLegalReg_of_lt16 _ hrd, isLegalReg_of_lt16 _ hr1,
          bv_append_ne_c12 0x24#7 _ 0x287#12 (by decide),
          bv_append_ne_c12 0x24#7 _ 0x698#12 (by decide),
          bv_append_ne_c12 0x24#7 _ 0x687#12 (by decide),
          bv_append_ne_c12 0x24#7 _ 0x08F#12 (by decide)]
        simp (config := { decide := true }) only [↓reduceIte]
        rw [readRegBio_eq_kraken hRel bioIn cyc _ hr1, bext32_eq_kraken, zext32_rs2_mod32]
        exact execDecoded_setReg_goal s kst isComp _ hrd _ post hRel hExec
    · simp [hopI] at hDec

private theorem tv0HarvardStep_refines_kraken_zbkb
    (s : Tv0ArchState) (kst : Kraken.RISCV.MachineState 32)
    (word : BitVec 32) (isComp : BitVec 1) (ins : Kraken.RISCV.Instr)
    (post : Kraken.RISCV.MachineState 32 → Prop) (bioIn : BitVec 8) (cyc : BitVec 32)
    (hRel : archRel s kst) (hDec : Kraken.RISCV.decode32Zbkb .RV32 word = some ins)
    (hLegal : isTv0HarvardInstr ins)
    (hExec : (Kraken.RISCV.execDecoded rv32imcbkcCfg kst
                (if isComp == 1#1 then 2 else 4) ins .done).All post) :
    let addr := Spec.readRegBio s bioIn cyc (instrRs1 word) + immI word
    let res := tv0HarvardStep s word true (isComp == 1#1)
                 (memWord32 kst.data.dmem addr (instrFunct3 word)) bioIn cyc
    ∃ kst', archRel res.1 kst' ∧
      kst'.data.dmem = applyTv0MemOp kst.data.dmem res.2.memOp ∧ post kst' := by
  dsimp only; unfold Kraken.RISCV.decode32Zbkb at hDec; dsimp only at hDec
  rw [rvRd_eq, rvRs1_eq, rvRs2_eq, rvFunct3_eq, rvFunct7_eq] at hDec
  have hImm12 : word.extractLsb' 20 12 = instrFunct7 word ++ instrRs2 word := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [instrFunct7, instrRs2, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    by_cases h5 : i < 5
    · simp [h5, hi]
    · simp [h5, hi, show i - 5 < 7 by omega, show 25 + (i - 5) = 20 + i by omega]
  rw [hImm12] at hDec
  by_cases hopR :
      (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opReg && instrFunct7 word == 0x04#7) = true
  · simp only [hopR, ↓reduceIte] at hDec
    simp only [Bool.and_eq_true, beq_iff_eq] at hopR
    by_cases hf4 : (instrFunct3 word == 4#3) = true
    · have hf4' := beq_iff_eq.mp hf4
      simp only [hf4, ↓reduceIte] at hDec
      cases hr0 : (instrRs2 word == 0#5) <;>
        simp only [hr0, Bool.false_eq_true, ↓reduceIte] at hDec <;> cases hDec
      · simp only [isTv0HarvardInstr, isTv0HarvardInstrBool, isTv0Rv32eInstrBool,
          isTv0HarvardMulDivBool, isTv0HarvardZbbBool, isTv0HarvardFenceIBool,
          Bool.false_or, Bool.or_false, Bool.and_eq_true, isRv32eReg_iff_lt16] at hLegal
        obtain ⟨⟨hrd, hr1⟩, hr2⟩ := hLegal
        unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
          Kraken.RISCV.MachineData.setReg at hExec
        dsimp only [rv32imcbkcCfg, Kraken.RISCV.Config.rv32imcbkc, Kraken.RISCV.Config.bits,
          Kraken.RISCV.Xlen.bits, Kraken.Effects.All] at hExec
        unfold tv0HarvardStep tv0HarvardStepWithMulDiv
        simp only [hRel.1, show instrOpcode word = opcOp from hopR.1, hopR.2, hf4',
          isHarvardMulDiv, isHarvardClmul, isHarvardZbbReg, evalHarvardZbbReg,
          isLegalReg_of_lt16 _ hrd, isLegalReg_of_lt16 _ hr1, isLegalReg_of_lt16 _ hr2]
        simp (config := { decide := true }) only [↓reduceIte]
        rw [readRegBio_eq_kraken hRel bioIn cyc _ hr1, readRegBio_eq_kraken hRel bioIn cyc _ hr2,
          pack32_eq_kraken]
        exact execDecoded_setReg_goal s kst isComp _ hrd _ post hRel hExec
      · have hr20 := beq_iff_eq.mp hr0
        simp only [isTv0HarvardInstr, isTv0HarvardInstrBool, isTv0Rv32eInstrBool,
          isTv0HarvardMulDivBool, isTv0HarvardZbbBool, isTv0HarvardFenceIBool,
          Bool.false_or, Bool.or_false, Bool.and_eq_true, isRv32eReg_iff_lt16] at hLegal
        obtain ⟨hrd, hr1⟩ := hLegal
        unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
          Kraken.RISCV.MachineData.setReg at hExec
        dsimp only [rv32imcbkcCfg, Kraken.RISCV.Config.rv32imcbkc, Kraken.RISCV.Config.bits,
          Kraken.RISCV.Xlen.bits, Kraken.Effects.All] at hExec
        unfold tv0HarvardStep tv0HarvardStepWithMulDiv
        simp only [hRel.1, show instrOpcode word = opcOp from hopR.1, hopR.2, hf4', hr20,
          isHarvardMulDiv, isHarvardClmul, isHarvardZbbReg, evalHarvardZbbReg,
          isLegalReg_of_lt16 _ hrd, isLegalReg_of_lt16 _ hr1,
          show Spec.isLegalReg 0#5 = true from rfl,
          show Spec.readRegBio s bioIn cyc 0#5 = 0#32 from rfl]
        simp (config := { decide := true }) only [↓reduceIte]
        rw [readRegBio_eq_kraken hRel bioIn cyc _ hr1, pack32_zero_eq_zextH32, zextH32_eq_kraken]
        exact execDecoded_setReg_goal s kst isComp _ hrd _ post hRel hExec
    · rw [ite_eq_right hf4] at hDec
      by_cases hf7 : (instrFunct3 word == 7#3) = true
      · have hf7' := beq_iff_eq.mp hf7
        simp only [hf7, ↓reduceIte] at hDec; cases hDec
        simp only [isTv0HarvardInstr, isTv0HarvardInstrBool, isTv0Rv32eInstrBool,
          isTv0HarvardMulDivBool, isTv0HarvardZbbBool, isTv0HarvardFenceIBool,
          Bool.false_or, Bool.or_false, Bool.and_eq_true, isRv32eReg_iff_lt16] at hLegal
        obtain ⟨⟨hrd, hr1⟩, hr2⟩ := hLegal
        unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
          Kraken.RISCV.MachineData.setReg at hExec
        dsimp only [rv32imcbkcCfg, Kraken.RISCV.Config.rv32imcbkc, Kraken.RISCV.Config.bits,
          Kraken.RISCV.Xlen.bits, Kraken.Effects.All] at hExec
        unfold tv0HarvardStep tv0HarvardStepWithMulDiv
        simp only [hRel.1, show instrOpcode word = opcOp from hopR.1, hopR.2, hf7',
          isHarvardMulDiv, isHarvardClmul, isHarvardZbbReg, evalHarvardZbbReg,
          isLegalReg_of_lt16 _ hrd, isLegalReg_of_lt16 _ hr1, isLegalReg_of_lt16 _ hr2]
        simp (config := { decide := true }) only [↓reduceIte]
        rw [readRegBio_eq_kraken hRel bioIn cyc _ hr1, readRegBio_eq_kraken hRel bioIn cyc _ hr2,
          packh32_eq_kraken]
        exact execDecoded_setReg_goal s kst isComp _ hrd _ post hRel hExec
      · simp [hf7] at hDec
  · rw [ite_eq_right hopR] at hDec
    by_cases hopI : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opImm) = true
    · have hOpI : instrOpcode word = opcOpImm := beq_iff_eq.mp hopI
      simp only [hopI, ↓reduceIte] at hDec
      by_cases hbr :
          (instrFunct3 word == 5#3 && instrFunct7 word ++ instrRs2 word == 0x687#12) = true
      · simp only [hbr, ↓reduceIte] at hDec; cases hDec
        simp only [Bool.and_eq_true, beq_iff_eq] at hbr
        simp only [isTv0HarvardInstr, isTv0HarvardInstrBool, isTv0Rv32eInstrBool,
          isTv0HarvardMulDivBool, isTv0HarvardZbbBool, isTv0HarvardFenceIBool,
          Bool.false_or, Bool.or_false, Bool.and_eq_true, isRv32eReg_iff_lt16] at hLegal
        obtain ⟨hrd, hr1⟩ := hLegal
        unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
          Kraken.RISCV.MachineData.setReg at hExec
        dsimp only [rv32imcbkcCfg, Kraken.RISCV.Config.rv32imcbkc, Kraken.RISCV.Config.bits,
          Kraken.RISCV.Xlen.bits, Kraken.Effects.All] at hExec
        unfold tv0HarvardStep tv0HarvardStepWithMulDiv
        have hf7 : instrFunct7 word = 0x34#7 := by
          have h1 := congrArg (·.extractLsb' 5 7) hbr.2
          rwa [bv_hi7_of_append] at h1
        simp only [hRel.1, hOpI, hbr.1, isHarvardZbbImm, evalHarvardZbbImm,
          isLegalReg_of_lt16 _ hrd, isLegalReg_of_lt16 _ hr1]
        rw [hbr.2, hf7]
        simp (config := { decide := true }) only [↓reduceIte]
        rw [readRegBio_eq_kraken hRel bioIn cyc _ hr1, brev8_32_eq_kraken]
        exact execDecoded_setReg_goal s kst isComp _ hrd _ post hRel hExec
      · rw [ite_eq_right hbr] at hDec
        by_cases hzip :
            (instrFunct3 word == 1#3 && instrFunct7 word ++ instrRs2 word == 0x08F#12) = true
        · simp only [hzip, ↓reduceIte] at hDec; cases hDec
          simp only [Bool.and_eq_true, beq_iff_eq] at hzip
          simp only [isTv0HarvardInstr, isTv0HarvardInstrBool, isTv0Rv32eInstrBool,
            isTv0HarvardMulDivBool, isTv0HarvardZbbBool, isTv0HarvardFenceIBool,
            Bool.false_or, Bool.or_false, Bool.and_eq_true, isRv32eReg_iff_lt16] at hLegal
          obtain ⟨hrd, hr1⟩ := hLegal
          unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
            Kraken.RISCV.MachineData.setReg at hExec
          dsimp only [rv32imcbkcCfg, Kraken.RISCV.Config.rv32imcbkc, Kraken.RISCV.Config.bits,
            Kraken.RISCV.Xlen.bits, Kraken.Effects.All] at hExec
          simp only [BitVec.setWidth_eq, BitVec.zeroExtend] at hExec
          unfold tv0HarvardStep tv0HarvardStepWithMulDiv
          simp only [hRel.1, hOpI, hzip.1, isHarvardZbbImm, evalHarvardZbbImm, hzip.2,
            isLegalReg_of_lt16 _ hrd, isLegalReg_of_lt16 _ hr1, zip32]
          simp (config := { decide := true }) only [↓reduceIte]
          rw [readRegBio_eq_kraken hRel bioIn cyc _ hr1]
          exact execDecoded_setReg_goal s kst isComp _ hrd _ post hRel hExec
        · rw [ite_eq_right hzip] at hDec
          by_cases hunz :
              (instrFunct3 word == 5#3 && instrFunct7 word ++ instrRs2 word == 0x08F#12) = true
          · simp only [hunz, ↓reduceIte] at hDec; cases hDec
            simp only [Bool.and_eq_true, beq_iff_eq] at hunz
            simp only [isTv0HarvardInstr, isTv0HarvardInstrBool, isTv0Rv32eInstrBool,
              isTv0HarvardMulDivBool, isTv0HarvardZbbBool, isTv0HarvardFenceIBool,
              Bool.false_or, Bool.or_false, Bool.and_eq_true, isRv32eReg_iff_lt16] at hLegal
            obtain ⟨hrd, hr1⟩ := hLegal
            unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
              Kraken.RISCV.MachineData.setReg at hExec
            dsimp only [rv32imcbkcCfg, Kraken.RISCV.Config.rv32imcbkc, Kraken.RISCV.Config.bits,
              Kraken.RISCV.Xlen.bits, Kraken.Effects.All] at hExec
            simp only [BitVec.setWidth_eq, BitVec.zeroExtend] at hExec
            unfold tv0HarvardStep tv0HarvardStepWithMulDiv
            have hf7 : instrFunct7 word = 0x04#7 := by
              have h1 := congrArg (·.extractLsb' 5 7) hunz.2
              rwa [bv_hi7_of_append] at h1
            simp only [hRel.1, hOpI, hunz.1, isHarvardZbbImm, evalHarvardZbbImm,
              isLegalReg_of_lt16 _ hrd, isLegalReg_of_lt16 _ hr1, unzip32]
            rw [hunz.2, hf7]
            simp (config := { decide := true }) only [↓reduceIte]
            rw [readRegBio_eq_kraken hRel bioIn cyc _ hr1]
            exact execDecoded_setReg_goal s kst isComp _ hrd _ post hRel hExec
          · simp [hunz] at hDec
    · simp [hopI] at hDec

private theorem tv0HarvardStep_refines_kraken_zbkc
    (s : Tv0ArchState) (kst : Kraken.RISCV.MachineState 32)
    (word : BitVec 32) (isComp : BitVec 1) (ins : Kraken.RISCV.Instr)
    (post : Kraken.RISCV.MachineState 32 → Prop) (bioIn : BitVec 8) (cyc : BitVec 32)
    (hRel : archRel s kst) (hDec : Kraken.RISCV.decode32Zbkc word = some ins)
    (hLegal : isTv0HarvardInstr ins)
    (hExec : (Kraken.RISCV.execDecoded rv32imcbkcCfg kst
                (if isComp == 1#1 then 2 else 4) ins .done).All post) :
    let addr := Spec.readRegBio s bioIn cyc (instrRs1 word) + immI word
    let res := tv0HarvardStep s word true (isComp == 1#1)
                 (memWord32 kst.data.dmem addr (instrFunct3 word)) bioIn cyc
    ∃ kst', archRel res.1 kst' ∧
      kst'.data.dmem = applyTv0MemOp kst.data.dmem res.2.memOp ∧ post kst' := by
  dsimp only; unfold Kraken.RISCV.decode32Zbkc at hDec; dsimp only at hDec
  rw [rvRd_eq, rvRs1_eq, rvRs2_eq, rvFunct3_eq, rvFunct7_eq] at hDec
  by_cases hc :
      (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opReg && instrFunct7 word == 0x05#7) = true
  · simp only [hc, ↓reduceIte] at hDec
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    rcases bv3_cases (instrFunct3 word) with hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3
    all_goals
      rw [hf3] at hDec; simp (config := { decide := true }) only [↓reduceIte] at hDec; cases hDec
    all_goals
      simp only [isTv0HarvardInstr, isTv0HarvardInstrBool, isTv0Rv32eInstrBool,
        isTv0HarvardMulDivBool, isTv0HarvardZbbBool, isTv0HarvardFenceIBool,
        Bool.false_or, Bool.or_false, Bool.and_eq_true, isRv32eReg_iff_lt16] at hLegal
      obtain ⟨⟨hrd, hr1⟩, hr2⟩ := hLegal
      unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
        Kraken.RISCV.MachineData.setReg at hExec
      dsimp only [rv32imcbkcCfg, Kraken.RISCV.Config.rv32imcbkc, Kraken.RISCV.Config.bits,
        Kraken.RISCV.Xlen.bits, Kraken.Effects.All] at hExec
      unfold tv0HarvardStep tv0HarvardStepWithMulDiv
      simp only [hRel.1, show instrOpcode word = opcOp from hc.1, hc.2, hf3,
        isHarvardMulDiv, isHarvardClmul, rvMulDivClmulEval,
        isLegalReg_of_lt16 _ hrd, isLegalReg_of_lt16 _ hr1, isLegalReg_of_lt16 _ hr2]
      simp (config := { decide := true }) only [↓reduceIte]
      rw [readRegBio_eq_kraken hRel bioIn cyc _ hr1, readRegBio_eq_kraken hRel bioIn cyc _ hr2]
      exact execDecoded_setReg_goal s kst isComp _ hrd _ post hRel hExec
  · simp [hc] at hDec

private theorem tv0HarvardStep_refines_kraken_zicond
    (s : Tv0ArchState) (kst : Kraken.RISCV.MachineState 32)
    (word : BitVec 32) (isComp : BitVec 1) (ins : Kraken.RISCV.Instr)
    (post : Kraken.RISCV.MachineState 32 → Prop) (bioIn : BitVec 8) (cyc : BitVec 32)
    (hRel : archRel s kst) (hDec : Kraken.RISCV.decode32Zicond word = some ins)
    (hLegal : isTv0HarvardInstr ins)
    (hExec : (Kraken.RISCV.execDecoded rv32imcbkcCfg kst
                (if isComp == 1#1 then 2 else 4) ins .done).All post) :
    let addr := Spec.readRegBio s bioIn cyc (instrRs1 word) + immI word
    let res := tv0HarvardStep s word true (isComp == 1#1)
                 (memWord32 kst.data.dmem addr (instrFunct3 word)) bioIn cyc
    ∃ kst', archRel res.1 kst' ∧
      kst'.data.dmem = applyTv0MemOp kst.data.dmem res.2.memOp ∧ post kst' := by
  dsimp only; unfold Kraken.RISCV.decode32Zicond at hDec; dsimp only at hDec
  rw [rvRd_eq, rvRs1_eq, rvRs2_eq, rvFunct3_eq, rvFunct7_eq] at hDec
  by_cases hc :
      (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opReg && instrFunct7 word == 0x07#7) = true
  · simp only [hc, ↓reduceIte] at hDec
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    rcases bv3_cases (instrFunct3 word) with hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3
    all_goals
      rw [hf3] at hDec; simp (config := { decide := true }) only [↓reduceIte] at hDec; cases hDec
    all_goals
      simp only [isTv0HarvardInstr, isTv0HarvardInstrBool, isTv0Rv32eInstrBool,
        isTv0HarvardMulDivBool, isTv0HarvardZbbBool, isTv0HarvardFenceIBool,
        Bool.false_or, Bool.or_false, Bool.and_eq_true, isRv32eReg_iff_lt16] at hLegal
      obtain ⟨⟨hrd, hr1⟩, hr2⟩ := hLegal
      unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
        Kraken.RISCV.MachineData.setReg at hExec
      dsimp only [rv32imcbkcCfg, Kraken.RISCV.Config.rv32imcbkc, Kraken.RISCV.Config.bits,
        Kraken.RISCV.Xlen.bits, Kraken.Effects.All] at hExec
      unfold tv0HarvardStep tv0HarvardStepWithMulDiv
      simp only [hRel.1, show instrOpcode word = opcOp from hc.1, hc.2, hf3,
        isHarvardMulDiv, isHarvardClmul, isHarvardZbbReg, evalHarvardZbbReg,
        isLegalReg_of_lt16 _ hrd, isLegalReg_of_lt16 _ hr1, isLegalReg_of_lt16 _ hr2,
        czeroEqz32, czeroNez32]
      simp (config := { decide := true }) only [↓reduceIte]
      rw [readRegBio_eq_kraken hRel bioIn cyc _ hr1, readRegBio_eq_kraken hRel bioIn cyc _ hr2]
      exact execDecoded_setReg_goal s kst isComp _ hrd _ post hRel hExec
  · simp [hc] at hDec

private theorem opt_orElse_cases {α : Type} {a b : Option α} {x : α}
    (h : (a <|> b) = some x) : a = some x ∨ b = some x := by
  cases a with
  | some y => left; exact h
  | none => right; exact h

/-- **Master Spec-to-Kraken Theorem (`tv0HarvardStep_refines_kraken_exec`, `<= std3`):**
Refines `SpecHarvard.tv0HarvardStep` directly to `Kraken.RISCV.execDecoded .rv32imcbkc` across
ALL RV32EC + ALL 8 `RV32M` + ALL 18 `Zbb` + 3 `Zba` + 8 `Zbs` + 5 `Zbkb` + 2 `Zbkc` + 2 `Zicond`
+ `FENCE` + `FENCE.I`! -/
theorem tv0HarvardStep_refines_kraken_exec
    (s : Tv0ArchState) (kst : Kraken.RISCV.MachineState 32)
    (word : BitVec 32) (isComp : BitVec 1) (ins : Kraken.RISCV.Instr)
    (post : Kraken.RISCV.MachineState 32 → Prop)
    (bioIn : BitVec 8) (cyc : BitVec 32)
    (hRel : archRel s kst)
    (hDec : Kraken.RISCV.decode32With rv32imcbkcCfg word = some ins)
    (hLegal : isTv0HarvardInstr ins)
    (hExec : (Kraken.RISCV.execDecoded rv32imcbkcCfg kst
                (if isComp == 1#1 then 2 else 4) ins .done).All post) :
    let addr := Spec.readRegBio s bioIn cyc (instrRs1 word) + immI word
    let res := tv0HarvardStep s word true (isComp == 1#1)
                 (memWord32 kst.data.dmem addr (instrFunct3 word)) bioIn cyc
    ∃ kst', archRel res.1 kst' ∧
      kst'.data.dmem = applyTv0MemOp kst.data.dmem res.2.memOp ∧ post kst' := by
  dsimp only
  unfold Kraken.RISCV.decode32With at hDec
  dsimp only [rv32imcbkcCfg, Kraken.RISCV.Config.rv32imcbkc, ↓reduceIte] at hDec
  rcases opt_orElse_cases hDec with hD32 | hDec
  · by_cases hBase : isTv0Rv32eInstrBool ins = true
    · have hBaseP : isTv0Rv32eInstr ins := hBase
      have hExec2 : (Kraken.RISCV.execDecoded rv32icCfg kst
          (if isComp == 1#1 then 2 else 4) ins .done).All post := by
        rw [← kraken_execDecoded_zbb_eq_rv32ic_of_rv32e kst _ ins hBaseP]; exact hExec
      obtain ⟨hNoZI, hNoOp, hNoFI⟩ := decode32_rv32e_no_ext word ins hD32 hBaseP
      have hEqV2 := tv0HarvardStep_eq_v2_of_base s word true (isComp == 1#1)
        (memWord32 kst.data.dmem (Spec.readRegBio s bioIn cyc (instrRs1 word) + immI word)
          (instrFunct3 word))
        bioIn cyc
        (rvMulDivClmulEval (isHarvardClmul (instrFunct3 word) (instrFunct7 word))
          (instrFunct3 word)
          (Spec.readRegBio s bioIn cyc (instrRs1 word))
          (Spec.readRegBio s bioIn cyc (instrRs2 word)))
        hNoZI hNoOp hNoFI
      dsimp only [tv0HarvardStep] at hEqV2 ⊢
      rw [hEqV2.1, hEqV2.2]
      exact tv0Step_refines_kraken_execDecoded s kst word isComp ins post bioIn cyc
        hRel hD32 hBaseP hExec2
    · rcases decode32_harvard_inv word ins hD32 (Bool.eq_false_iff.mpr hBase) hLegal with
        ⟨hOpc, hF7, hDecM⟩ | ⟨hOpc, hF3, hFI⟩
      · exact tv0HarvardStep_refines_kraken_muldiv s kst word isComp ins post bioIn cyc
          hRel hOpc hF7 hDecM hLegal hExec
      · subst hFI
        unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp
          Kraken.RISCV.Operation.interp at hExec
        dsimp only [rv32imcbkcCfg, Kraken.RISCV.Config.rv32imcbkc, Kraken.RISCV.Config.bits,
          Kraken.RISCV.Xlen.bits, Kraken.Effects.All] at hExec
        rw [execDecoded_nextPc_eq s kst hRel isComp] at hExec
        unfold tv0HarvardStep tv0HarvardStepWithMulDiv
        simp only [hRel.1, hOpc, hF3]
        simp (config := { decide := true }) only [↓reduceIte]
        exact ⟨⟨kst.data,
          Int64.ofBitVec ((s.pc + if isComp == 1#1 then 2#32 else 4#32).zeroExtend 64)⟩,
          ⟨rfl, pcNextSeq_even s hRel.2.1 (isComp == 1#1), rfl, hRel.2.2.2⟩, rfl, hExec⟩
  rcases opt_orElse_cases hDec with hZbb | hDec
  · obtain ⟨hNotE, hNotM, hNotFI⟩ := decode32Zbb_not_rv32e word ins hZbb
    have hIsZbb : isTv0HarvardZbbBool ins = true := by
      unfold isTv0HarvardInstr isTv0HarvardInstrBool at hLegal
      simpa [hNotE, hNotM, hNotFI] using hLegal
    by_cases hOpR : instrOpcode word = opcOp
    · exact tv0HarvardStep_refines_kraken_zbbReg s kst word isComp ins post bioIn cyc
        hRel hOpR hZbb hIsZbb hExec
    · by_cases hOpI : instrOpcode word = opcOpImm
      · exact tv0HarvardStep_refines_kraken_zbbImm s kst word isComp ins post bioIn cyc
          hRel hOpI hZbb hIsZbb hExec
      · exfalso
        unfold Kraken.RISCV.decode32Zbb at hZbb; dsimp only at hZbb
        have h1 : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opReg) = false := beq_false_of_ne hOpR
        have h2 : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opImm) = false := beq_false_of_ne hOpI
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hZbb
        by_cases h32 : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opReg32) = true <;>
          simp [h32] at hZbb
  rcases opt_orElse_cases hDec with hZba | hDec
  · exact tv0HarvardStep_refines_kraken_zba s kst word isComp ins post bioIn cyc
      hRel hZba hLegal hExec
  rcases opt_orElse_cases hDec with hZbs | hDec
  · exact tv0HarvardStep_refines_kraken_zbs s kst word isComp ins post bioIn cyc
      hRel hZbs hLegal hExec
  rcases opt_orElse_cases hDec with hZbkb | hDec
  · exact tv0HarvardStep_refines_kraken_zbkb s kst word isComp ins post bioIn cyc
      hRel hZbkb hLegal hExec
  rcases opt_orElse_cases hDec with hZbkc | hZic
  · exact tv0HarvardStep_refines_kraken_zbkc s kst word isComp ins post bioIn cyc
      hRel hZbkc hLegal hExec
  · exact tv0HarvardStep_refines_kraken_zicond s kst word isComp ins post bioIn cyc
      hRel hZic hLegal hExec

#assert_std3 tv0HarvardStep_refines_kraken_exec

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.KrakenHarvardSpecBridge
