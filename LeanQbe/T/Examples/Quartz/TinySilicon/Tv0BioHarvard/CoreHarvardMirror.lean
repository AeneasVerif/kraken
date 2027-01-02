/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Spec
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Core
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.SpecV3
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.CoreV3
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SpecHarvard
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.CoreHarvard
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Functional Mirror & Per-Opcode ISA Refinement for `qTv0CoreHarvard`
(`LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.CoreHarvardMirror`)

Pure Tier-0 (`<= std3`, `0` `sorry`, `0` warnings, `#assert_std3` on every public theorem)
pure-Lean functional mirror `coreHarvardExecMirror` of `qTv0CoreHarvard.interp`, proving
`coreHarvardExecMirror_refines_spec` across ALL 10 RV32E opcode families, ALL 18 `Zbb 1.0` ops,
ALL 8 `RV32M` ops, `FENCE`/`FENCE.I`, `BIO-Light`, and fail-closed `HALT`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.CoreHarvardMirror

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
open LeanQbe.T.Examples.Quartz.Examples.Rv32iAlu
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Spec
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Core
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.SpecV3
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.CoreV3
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SpecHarvard
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.CoreHarvard

@[expose] public section

/-! ## 1. Hardware-to-Spec Effect Projection & Functional Mirror -/

/-- Project `Tv0CoreHarvardOut` onto `HarvardStepEffects`. -/
def coreHarvardOutToEffects (out : Tv0CoreHarvardOut) : HarvardStepEffects where
  memOp :=
    { isLoad  := out.memIsLoad == 1#1
    , isStore := out.memIsStore == 1#1
    , addr    := out.memAddr
    , wdata   := out.memWdata
    , wstrb   := out.memWstrb
    , funct3  := out.memF3 }
  fenceI   := out.fenceI == 1#1
  mulDiv   :=
    { req     := out.mulDivReq == 1#1
    , isClmul := out.mulDivIsClmul == 1#1
    , f3      := out.mulDivF3
    , opA     := out.mulDivOpA
    , opB     := out.mulDivOpB }
  isMulDiv := out.mulDivReq == 1#1
  isDiv    := (out.mulDivReq == 1#1) && !(out.mulDivIsClmul == 1#1) && out.mulDivF3.getLsbD 2

/-- Pure Lean functional mirror of `qTv0CoreHarvard.interp` when `rstN = 1`, `en = 1`,
`halted = 0`, `instrValid = 1`, `irqTake = 0`, `dbgEn = 0`, and `instr ≠ 0x30200073#32` (`MRET`). -/
noncomputable def coreHarvardExecMirror (st : tv0CoreHarvardStateTy.interp) (instr : BitVec 32)
    (isComp : BitVec 1) (rdata mulDivResult : BitVec 32)
    (bioIn : BitVec 24) (cyc : BitVec 32) :
    tv0CoreHarvardStateTy.interp × Tv0CoreHarvardOut :=
  let (regs, pcHi, _halted, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, _) := st
  let pc : BitVec 32 := (0#11 ++ pcHi) ++ 0#1
  let opc   := instrOpcode instr
  let rd    := instrRd instr
  let f3    := instrFunct3 instr
  let rs1   := instrRs1 instr
  let rs2   := instrRs2 instr
  let f7    := instrFunct7 instr
  let imm12 := instr.extractLsb' 20 12
  let v1 := readRegBio24 st bioIn cyc rs1
  let v2 := readRegBio24 st bioIn cyc rs2
  let rdOk  := Spec.isLegalReg rd
  let rs1Ok := Spec.isLegalReg rs1
  let rs2Ok := Spec.isLegalReg rs2
  let isLui    := opc == opcLui
  let isAuipc  := opc == opcAuipc
  let isJal    := opc == opcJal
  let isJalr   := opc == opcJalr
  let isBranch := opc == opcBranch
  let isLoad   := opc == Spec.opcLoad
  let isStore  := opc == Spec.opcStore
  let isOpImm  := opc == opcOpImm
  let isOp     := opc == opcOp
  let isFence  := opc == Spec.opcMiscM
  let isZbbClz   := f3 == 1#3 && imm12 == 0x600#12
  let isZbbCtz   := f3 == 1#3 && imm12 == 0x601#12
  let isZbbCpop  := f3 == 1#3 && imm12 == 0x602#12
  let isZbbSextB := f3 == 1#3 && imm12 == 0x604#12
  let isZbbSextH := f3 == 1#3 && imm12 == 0x605#12
  let isZbkbZip  := f3 == 1#3 && imm12 == 0x08F#12
  let isZbsBseti := f3 == 1#3 && f7 == 0x14#7
  let isZbsBclri := f3 == 1#3 && f7 == 0x24#7
  let isZbsBinvi := f3 == 1#3 && f7 == 0x34#7
  let isZbbRori  := f3 == 5#3 && f7 == 0x30#7
  let isZbsBexti := f3 == 5#3 && f7 == 0x24#7
  let isZbbOrcB  := f3 == 5#3 && imm12 == 0x287#12
  let isZbbRev8  := f3 == 5#3 && imm12 == 0x698#12
  let isZbkbBrev := f3 == 5#3 && imm12 == 0x687#12
  let isZbkbUnzp := f3 == 5#3 && imm12 == 0x08F#12
  let isZbbImm   := isZbbClz || isZbbCtz || isZbbCpop || isZbbSextB || isZbbSextH ||
                    isZbkbZip || isZbsBseti || isZbsBclri || isZbsBinvi ||
                    isZbbRori || isZbsBexti || isZbbOrcB || isZbbRev8 || isZbkbBrev || isZbkbUnzp
  let isZbbAndn  := f7 == 0x20#7 && f3 == 7#3
  let isZbbOrn   := f7 == 0x20#7 && f3 == 6#3
  let isZbbXnor  := f7 == 0x20#7 && f3 == 4#3
  let isZbbMin   := f7 == 0x05#7 && f3 == 4#3
  let isZbbMinu  := f7 == 0x05#7 && f3 == 5#3
  let isZbbMax   := f7 == 0x05#7 && f3 == 6#3
  let isZbbMaxu  := f7 == 0x05#7 && f3 == 7#3
  let isZbbRol   := f7 == 0x30#7 && f3 == 1#3
  let isZbbRor   := f7 == 0x30#7 && f3 == 5#3
  let isZbkbPack := f7 == 0x04#7 && f3 == 4#3
  let isZbkbPkh  := f7 == 0x04#7 && f3 == 7#3
  let isZbaSh1   := f7 == 0x10#7 && f3 == 2#3
  let isZbaSh2   := f7 == 0x10#7 && f3 == 4#3
  let isZbaSh3   := f7 == 0x10#7 && f3 == 6#3
  let isZbsBset  := f7 == 0x14#7 && f3 == 1#3
  let isZbsBclr  := f7 == 0x24#7 && f3 == 1#3
  let isZbsBext  := f7 == 0x24#7 && f3 == 5#3
  let isZbsBinv  := f7 == 0x34#7 && f3 == 1#3
  let isZicEqz   := f7 == 0x07#7 && f3 == 5#3
  let isZicNez   := f7 == 0x07#7 && f3 == 7#3
  let isZbbReg   := isZbbAndn || isZbbOrn || isZbbXnor || isZbbMin || isZbbMinu ||
                    isZbbMax || isZbbMaxu || isZbbRol || isZbbRor || isZbkbPack || isZbkbPkh ||
                    isZbaSh1 || isZbaSh2 || isZbaSh3 || isZbsBset || isZbsBclr ||
                    isZbsBext || isZbsBinv || isZicEqz || isZicNez
  let isMulDivOp := f7 == 1#7
  let isClmulOp  := f7 == 0x05#7 && (f3 == 1#3 || f3 == 3#3)
  let aluBit3 : BitVec 1 :=
    if isOp then f7.extractLsb' 5 1
    else if isOpImm && f3 == 5#3 then f7.extractLsb' 5 1
    else 0#1
  let baseAlu6 : BitVec 6 := (0#2 ++ aluBit3) ++ f3
  let zbbImmOp6 : BitVec 6 :=
    if isZbbClz then 21#6
    else if isZbbCtz then 22#6
    else if isZbbCpop then 26#6
    else if isZbbSextB then 23#6
    else if isZbbSextH then 24#6
    else if isZbkbZip then 40#6
    else if isZbsBseti then 35#6
    else if isZbsBclri then 36#6
    else if isZbsBinvi then 37#6
    else if isZbbOrcB then 31#6
    else if isZbbRev8 then 25#6
    else if isZbkbBrev then 39#6
    else if isZbkbUnzp then 41#6
    else if isZbsBexti then 38#6
    else 20#6
  let zbbRegOp6 : BitVec 6 :=
    if isZbbAndn then 16#6
    else if isZbbOrn then 17#6
    else if isZbbXnor then 18#6
    else if isZbbMin then 27#6
    else if isZbbMinu then 28#6
    else if isZbbMax then 29#6
    else if isZbbMaxu then 30#6
    else if isZbbRol then 19#6
    else if isZbbRor then 20#6
    else if isZbaSh1 then 32#6
    else if isZbaSh2 then 33#6
    else if isZbaSh3 then 34#6
    else if isZbsBset then 35#6
    else if isZbsBclr then 36#6
    else if isZbsBext then 38#6
    else if isZbsBinv then 37#6
    else if isZicEqz then 44#6
    else if isZicNez then 45#6
    else if isZbkbPkh then 43#6
    else 42#6
  let aluOp6 : BitVec 6 :=
    if isBranch then 8#6
    else if isOpImm && isZbbImm then zbbImmOp6
    else if isOp && isZbbReg then zbbRegOp6
    else baseAlu6
  let aluOpB :=
    if isOpImm then immI instr
    else v2
  let aluRes := evalAluHarvard aluOp6 v1 aluOpB
  let brCond := if isBranch && isValidBranchF3 f3 then (BranchOp.ofBv f3).eval v1 v2 else false
  let pcInc : BitVec 32 := if isComp == 1#1 then 2#32 else 4#32
  let pcNextSeq := pc + pcInc
  let addrUsePc := isAuipc || isJal || isBranch
  let addrBase  := if addrUsePc then pc else v1
  let addrOff   :=
    if isAuipc then immU instr
    else if isJal then immJ instr
    else if isBranch then immB instr
    else if isStore then immS instr
    else immI instr
  let effAddr := addrBase + addrOff
  let jalrTgt := effAddr &&& 0xFFFFFFFE#32
  let memOff  := effAddr.extractLsb' 0 2
  let memAlOk := Spec.memAligned effAddr f3
  let isImmShift := f3 == 1#3 || f3 == 5#3
  let immShiftOk := (f3 == 1#3 && f7 == 0#7) || (f3 == 5#3 && (f7 == 0#7 || f7 == 32#7))
  let opF7Ok     := f7 == 0#7 || (f7 == 32#7 && (f3 == 0#3 || f3 == 5#3))
  let okLui    := isLui && rdOk
  let okAuipc  := isAuipc && rdOk
  let okJal    := isJal && rdOk && !effAddr.getLsbD 0
  let okJalr   := isJalr && f3 == 0#3 && rs1Ok && rdOk
  let okBranch := isBranch && isValidBranchF3 f3 && rs1Ok && rs2Ok &&
                  (!brCond || !effAddr.getLsbD 0)
  let okLoad   := isLoad && isValidLoadF3 f3 && rs1Ok && rdOk && memAlOk
  let okStore  := isStore && isValidStoreF3 f3 && rs1Ok && rs2Ok && memAlOk
  let okOpImm  := isOpImm && rs1Ok && rdOk && (!isImmShift || immShiftOk || isZbbImm)
  let okZbbReg := isOp && isZbbReg && rdOk && rs1Ok && rs2Ok
  let okMulDiv := isOp && (isMulDivOp || isClmulOp) && rdOk && rs1Ok && rs2Ok
  let okBaseOp := isOp && opF7Ok && rdOk && rs1Ok && rs2Ok
  let okOp     := okBaseOp || okZbbReg || okMulDiv
  let okFence  := isFence && f3 == 0#3
  let okFenceI := isFence && f3 == 1#3
  let instrOk  := okLui || okAuipc || okJal || okJalr || okBranch ||
                  okLoad || okStore || okOpImm || okOp || okFence || okFenceI
  let ldVal := Spec.extractLoadData rdata memOff f3
  let (stWd, stWs) := Spec.alignStoreData v2 memOff f3
  let doWb := instrOk && (okLui || okAuipc || okJal || okJalr || okLoad || okOpImm || okOp)
  let wbVal :=
    if okLui then immU instr
    else if okAuipc then effAddr
    else if okJal || okJalr then pcNextSeq
    else if okLoad then ldVal
    else if okMulDiv then mulDivResult
    else aluRes
  let nextPcFull :=
    if okJal then effAddr
    else if okJalr then jalrTgt
    else if okBranch && brCond then effAddr
    else pcNextSeq
  let wrGpr := doWb && rd.toNat < 16 && rd != 0#5
  let rdIdx4 := (rd.extractLsb' 0 4 - 1#4).toNat
  let regsUpd := if wrGpr then regs.modify rdIdx4 (fun _ => wbVal) else regs
  let wb8 := wbVal.extractLsb' 0 8
  let bioOutLo8 := bioOut.extractLsb' 0 8
  let bioOutHi3 := bioOut.extractLsb' 8 3
  let bioOutUpd : BitVec 11 :=
    if doWb && rd == 21#5 then
      wbVal.extractLsb' 8 3 ++ ((bioOutLo8 &&& ~~~bioMask) ||| (wb8 &&& bioMask))
    else if doWb && rd == 22#5 then
      (bioOutHi3 ||| wbVal.extractLsb' 8 3) ++ (bioOutLo8 ||| (wb8 &&& bioMask))
    else if doWb && rd == 23#5 then
      (bioOutHi3 &&& wbVal.extractLsb' 8 3) ++ (bioOutLo8 &&& (wb8 ||| ~~~bioMask))
    else bioOut
  let bioDirUpd  := if doWb && rd == 24#5 then wb8 else bioDir
  let bioMaskUpd := if doWb && rd == 25#5 then wb8 else bioMask
  let qwReqUpd   := BitVec.ofBool (doWb && rd == 20#5)
  let qwMskUpd   := if doWb && rd == 20#5 then wbVal.extractLsb' 0 4 else qwaitMsk
  let stNext : tv0CoreHarvardStateTy.interp :=
    if !instrOk then
      (regs, pcHi, 1#1, bioOut, bioDir, bioMask, 0#1, qwaitMsk, ())
    else
      (regsUpd, nextPcFull.extractLsb' 1 20, 0#1, bioOutUpd, bioDirUpd, bioMaskUpd,
        qwReqUpd, qwMskUpd, ())
  let out : Tv0CoreHarvardOut :=
    { pc            := pc
    , memIsLoad     := BitVec.ofBool okLoad
    , memIsStore    := BitVec.ofBool okStore
    , memAddr       := if okLoad || okStore then effAddr else 0#32
    , memWdata      := if okStore then stWd else 0#32
    , memWstrb      := if okStore then stWs else 0#4
    , memF3         := if okLoad || okStore then f3 else 0#3
    , halted        := 0#1
    , bioOut        := bioOut
    , bioDir        := bioDir
    , qwaitReq      := qwaitReq
    , qwaitMsk      := qwaitMsk
    , mulDivReq     := BitVec.ofBool okMulDiv
    , mulDivIsClmul := BitVec.ofBool (okMulDiv && isClmulOp)
    , mulDivF3      := if okMulDiv then f3 else 0#3
    , mulDivOpA     := if okMulDiv then v1 else 0#32
    , mulDivOpB     := if okMulDiv then v2 else 0#32
    , fenceI        := BitVec.ofBool okFenceI
    , isMret        := 0#1
    , isEbreakTrap  := 0#1
    , isWfi         := 0#1
    , csrWe         := 0#1
    , csrAddr       := 0#12
    , csrWdata      := 0#32
    , nextPcFull    := if instrOk then nextPcFull else pc }
  (stNext, out)

/-! ## 2. BitVec Algebra, Decode, & Register-Write Helpers (`<= std3`) -/

private theorem bv32_reconstruct_even (x : BitVec 32)
    (h0 : x.getLsbD 0 = false) (hXip : x.extractLsb' 21 11 = 0#11) :
    ((0#11 ++ x.extractLsb' 1 20) ++ 0#1 : BitVec 32) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append]
  by_cases hiz : i = 0
  · subst hiz; simp only [show (0 : Nat) < 1 from by decide, ↓reduceIte]; exact h0.symm
  · have hlt : ¬(i < 1) := by omega
    simp only [hlt, ↓reduceIte]
    by_cases hlo : i - 1 < 20
    · simp only [hlo, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and]
      congr 1; omega
    · simp only [hlo, ↓reduceIte, BitVec.getLsbD_zero]
      have hb := congrArg (fun v : BitVec 11 => v.getLsbD (i - 21)) hXip
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero,
        show i - 21 < 11 by omega, decide_true, Bool.true_and,
        show 21 + (i - 21) = i by omega] at hb
      exact hb.symm

private theorem bv32_add_even (a b : BitVec 32)
    (ha : a.getLsbD 0 = false) (hb : b.getLsbD 0 = false) :
    (a + b).getLsbD 0 = false := by
  have ha0 : a.toNat % 2 = 0 := by
    simp only [BitVec.getLsbD, Nat.testBit_zero] at ha
    rcases Nat.mod_two_eq_zero_or_one a.toNat with h | h
    · exact h
    · rw [h] at ha; cases ha
  have hb0 : b.toNat % 2 = 0 := by
    simp only [BitVec.getLsbD, Nat.testBit_zero] at hb
    rcases Nat.mod_two_eq_zero_or_one b.toNat with h | h
    · exact h
    · rw [h] at hb; cases hb
  simp only [BitVec.getLsbD, Nat.testBit_zero, BitVec.toNat_add]
  have hsum : (a.toNat + b.toNat) % 2 ^ 32 % 2 = 0 := by omega
  rw [hsum]; rfl

private theorem pcSeq_even (pcHi : BitVec 20) (isComp : BitVec 1) :
    (((0#11 ++ pcHi) ++ 0#1 : BitVec 32) +
      (if isComp == 1#1 then 2#32 else 4#32)).getLsbD 0 = false := by
  apply bv32_add_even
  · simp only [BitVec.getLsbD_append]; rfl
  · have h : isComp = 0#1 ∨ isComp = 1#1 := by revert isComp; decide
    rcases h with rfl | rfl <;> decide

private theorem pcSeq_xip (pcHi : BitVec 20) (isComp : BitVec 1)
    (hNoWrap : pcHi.toNat + (if isComp == 1#1 then 1 else 2) < 2 ^ 20) :
    ((((0#11 ++ pcHi) ++ 0#1 : BitVec 32) +
      (if isComp == 1#1 then 2#32 else 4#32)).extractLsb' 21 11) = 0#11 := by
  have hpc := pcHi.isLt
  have hVal : ((((0#11 ++ pcHi) ++ 0#1 : BitVec 32) +
      (if isComp == 1#1 then 2#32 else 4#32))).toNat < 2 ^ 21 := by
    have hc : isComp = 0#1 ∨ isComp = 1#1 := by clear hNoWrap hpc; revert isComp; decide
    rcases hc with rfl | rfl <;> (
      simp only [beq_self_eq_true, show (0#1 == 1#1) = false from rfl, Bool.false_eq_true,
        ↓reduceIte, BitVec.toNat_add, BitVec.toNat_append, BitVec.toNat_ofNat,
        Nat.shiftLeft_eq, Nat.pow_one, Nat.zero_mod, Nat.zero_mul, Nat.zero_or,
          Nat.or_zero] at hNoWrap ⊢
      omega)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

private theorem gprModify_proj_eq (regs : QVec (BitVec 32) 15) (j : Nat)
    (hj : j < 15) (wbVal : BitVec 32) :
    (fun i : Fin 16 =>
      if i.val == 0 then 0#32
      else (regs.modify j (fun _ => wbVal)).getD 0#32 (i.val - 1)) =
    (fun i : Fin 16 =>
      if i.val == j + 1 then wbVal
      else if i.val == 0 then 0#32 else regs.getD 0#32 (i.val - 1)) := by
  funext i; rcases i with ⟨iv, hiv⟩
  by_cases h0 : iv = 0
  · subst h0; simp [beq_false_of_ne (show 0 ≠ j + 1 by omega)]
  · by_cases heq : iv = j + 1
    · subst heq
      simp only [beq_false_of_ne (show j + 1 ≠ 0 by omega), beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
      exact QVec.getD_modify_eq 0#32 regs (fun _ => wbVal) hj
    · simp only [beq_false_of_ne h0, beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
      exact QVec.getD_modify_ne 0#32 regs (fun _ => wbVal) (by omega)

private theorem bv11_cat_lo8 (b : BitVec 3) (lo : BitVec 8) :
    ((b ++ lo : BitVec 11)).extractLsb' 0 8 = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi]

private theorem writeRegBio_mirror_eq
    (regs : QVec (BitVec 32) 15) (pcHi : BitVec 20)
    (bioOut : BitVec 11) (bioDir bioMask : BitVec 8) (qwaitReq : BitVec 1) (qwaitMsk : BitVec 4)
    (nextPc : BitVec 32) (hEven : nextPc.getLsbD 0 = false) (hXip : nextPc.extractLsb' 21 11 = 0#11)
    (rd : BitVec 5) (wbVal : BitVec 32) :
    let wrGpr := rd.toNat < 16 && rd != 0#5
    let rdIdx4 := (rd.extractLsb' 0 4 - 1#4).toNat
    let regsUpd := if wrGpr then regs.modify rdIdx4 (fun _ => wbVal) else regs
    let wb8 := wbVal.extractLsb' 0 8
    let bioOutLo8 := bioOut.extractLsb' 0 8
    let bioOutHi3 := bioOut.extractLsb' 8 3
    let bioOutUpd : BitVec 11 :=
      if rd == 21#5 then
        wbVal.extractLsb' 8 3 ++ ((bioOutLo8 &&& ~~~bioMask) ||| (wb8 &&& bioMask))
      else if rd == 22#5 then
        (bioOutHi3 ||| wbVal.extractLsb' 8 3) ++ (bioOutLo8 ||| (wb8 &&& bioMask))
      else if rd == 23#5 then
        (bioOutHi3 &&& wbVal.extractLsb' 8 3) ++ (bioOutLo8 &&& (wb8 ||| ~~~bioMask))
      else bioOut
    let bioDirUpd  := if rd == 24#5 then wb8 else bioDir
    let bioMaskUpd := if rd == 25#5 then wb8 else bioMask
    let qwReqUpd   := BitVec.ofBool (rd == 20#5)
    let qwMskUpd   := if rd == 20#5 then wbVal.extractLsb' 0 4 else qwaitMsk
    let st : tv0CoreHarvardStateTy.interp :=
      (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
    let s0 : Tv0ArchState := { coreHarvardStateToArch st with qwaitReq := false }
    coreHarvardStateToArch
      (regsUpd, nextPc.extractLsb' 1 20, 0#1, bioOutUpd, bioDirUpd, bioMaskUpd,
        qwReqUpd, qwMskUpd, ()) =
      { Spec.writeRegBio s0 rd wbVal with pc := nextPc } := by
  have hPc := bv32_reconstruct_even nextPc hEven hXip
  have hr : rd = 0#5 ∨ rd = 1#5 ∨ rd = 2#5 ∨ rd = 3#5 ∨ rd = 4#5 ∨ rd = 5#5 ∨ rd = 6#5 ∨
            rd = 7#5 ∨ rd = 8#5 ∨ rd = 9#5 ∨ rd = 10#5 ∨ rd = 11#5 ∨ rd = 12#5 ∨ rd = 13#5 ∨
            rd = 14#5 ∨ rd = 15#5 ∨ rd = 16#5 ∨ rd = 17#5 ∨ rd = 18#5 ∨ rd = 19#5 ∨
            rd = 20#5 ∨ rd = 21#5 ∨ rd = 22#5 ∨ rd = 23#5 ∨ rd = 24#5 ∨ rd = 25#5 ∨
            rd = 26#5 ∨ rd = 27#5 ∨ rd = 28#5 ∨ rd = 29#5 ∨ rd = 30#5 ∨ rd = 31#5 := by
    revert rd; decide
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    dsimp only [coreHarvardStateToArch, Spec.writeRegBio, regBioQWait, regBioGpVal, regBioGpSet,
      regBioGpClr, regBioGpDir, regBioGpMsk]
    simp only [hPc]
    try rfl
    try (congr 1; exact bv11_cat_lo8 _ _)
  all_goals
    congr 1
    exact gprModify_proj_eq regs _ (by decide) wbVal

private theorem noWb_mirror_eq
    (regs : QVec (BitVec 32) 15) (pcHi : BitVec 20)
    (bioOut : BitVec 11) (bioDir bioMask : BitVec 8) (qwaitReq : BitVec 1) (qwaitMsk : BitVec 4)
    (nextPc : BitVec 32) (hEven : nextPc.getLsbD 0 = false) (hXip : nextPc.extractLsb' 21 11 =
      0#11) :
    let st : tv0CoreHarvardStateTy.interp :=
      (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
    coreHarvardStateToArch
      (regs, nextPc.extractLsb' 1 20, 0#1, bioOut, bioDir, bioMask, 0#1, qwaitMsk, ()) =
      { coreHarvardStateToArch st with pc := nextPc, qwaitReq := false } := by
  have hPc := bv32_reconstruct_even nextPc hEven hXip
  dsimp only [coreHarvardStateToArch]
  simp only [hPc]
  rfl

private theorem instr_imm12_eq (instr : BitVec 32) :
    instr.extractLsb' 20 12 = instrFunct7 instr ++ instrRs2 instr := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [instrFunct7, instrRs2, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  by_cases h5 : i < 5
  · simp [h5, hi]
  · simp [h5, hi, show i - 5 < 7 by omega, show 25 + (i - 5) = 20 + i by omega]

private theorem bitvec1_ext5_eq (f7 : BitVec 7) :
    (f7.extractLsb' 5 1) = (if f7.getLsbD 5 then 1#1 else 0#1) := by
  revert f7; decide

private theorem evalAluHarvard_base (b3 : BitVec 1) (f3 : BitVec 3) (a b : BitVec 32) :
    evalAluHarvard ((0#2 ++ b3) ++ f3) a b = (AluOp.ofBv (b3 ++ f3)).eval a b := by
  have h5 : (((0#2 ++ b3) ++ f3 : BitVec 6)).getLsbD 5 = false := by revert b3 f3; decide
  have h4 : (((0#2 ++ b3) ++ f3 : BitVec 6)).getLsbD 4 = false := by revert b3 f3; decide
  have hext : (((0#2 ++ b3) ++ f3 : BitVec 6)).extractLsb' 0 4 = b3 ++ f3 := by
    revert b3 f3; decide
  dsimp only [evalAluHarvard]
  rw [h5, h4, hext]
  rfl

private theorem immI_and31_eq_rs2 (instr : BitVec 32) :
    (immI instr &&& 31#32) = ((instrRs2 instr).zeroExtend 32 &&& 31#32) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [immI, instrRs2, BitVec.getLsbD_and, BitVec.getLsbD_signExtend,
    BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  by_cases h5 : i < 5
  · simp [hi, h5, show i < 12 by omega]
  · have h31 : (31#32 : BitVec 32).getLsbD i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 31 < 2 ^ 5)
        (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [h31]

private theorem isHarvardZbbImm_mirror_eq (f3 : BitVec 3) (f7 : BitVec 7) (rs2 : BitVec 5) :
    let imm12 := f7 ++ rs2
    ((f3 == 1#3 && imm12 == 0x600#12) || (f3 == 1#3 && imm12 == 0x601#12) ||
     (f3 == 1#3 && imm12 == 0x602#12) || (f3 == 1#3 && imm12 == 0x604#12) ||
     (f3 == 1#3 && imm12 == 0x605#12) || (f3 == 1#3 && imm12 == 0x08F#12) ||
     (f3 == 1#3 && f7 == 0x14#7) || (f3 == 1#3 && f7 == 0x24#7) ||
     (f3 == 1#3 && f7 == 0x34#7) || (f3 == 5#3 && f7 == 0x30#7) ||
     (f3 == 5#3 && f7 == 0x24#7) || (f3 == 5#3 && imm12 == 0x287#12) ||
     (f3 == 5#3 && imm12 == 0x698#12) || (f3 == 5#3 && imm12 == 0x687#12) ||
     (f3 == 5#3 && imm12 == 0x08F#12)) =
    isHarvardZbbImm f3 f7 rs2 := by
  dsimp only [isHarvardZbbImm]
  cases (f3 == 1#3) <;> cases (f3 == 5#3) <;> simp [Bool.or_assoc]

private theorem isHarvardZbbReg_mirror_eq (f3 : BitVec 3) (f7 : BitVec 7) (rs2 : BitVec 5) :
    ((f7 == 0x20#7 && f3 == 7#3) || (f7 == 0x20#7 && f3 == 6#3) ||
     (f7 == 0x20#7 && f3 == 4#3) || (f7 == 0x05#7 && f3 == 4#3) ||
     (f7 == 0x05#7 && f3 == 5#3) || (f7 == 0x05#7 && f3 == 6#3) ||
     (f7 == 0x05#7 && f3 == 7#3) || (f7 == 0x30#7 && f3 == 1#3) ||
     (f7 == 0x30#7 && f3 == 5#3) || (f7 == 0x04#7 && f3 == 4#3) ||
     (f7 == 0x04#7 && f3 == 7#3) || (f7 == 0x10#7 && f3 == 2#3) ||
     (f7 == 0x10#7 && f3 == 4#3) || (f7 == 0x10#7 && f3 == 6#3) ||
     (f7 == 0x14#7 && f3 == 1#3) || (f7 == 0x24#7 && f3 == 1#3) ||
     (f7 == 0x24#7 && f3 == 5#3) || (f7 == 0x34#7 && f3 == 1#3) ||
     (f7 == 0x07#7 && f3 == 5#3) || (f7 == 0x07#7 && f3 == 7#3)) =
    isHarvardZbbReg f3 f7 rs2 := by
  dsimp only [isHarvardZbbReg]
  revert f3 f7; decide

private theorem evalAluHarvard_zbbImm_eq (instr : BitVec 32) (v1 : BitVec 32)
    (h : isHarvardZbbImm (instrFunct3 instr) (instrFunct7 instr) (instrRs2 instr) = true) :
    let f3 := instrFunct3 instr
    let f7 := instrFunct7 instr
    let imm12 := f7 ++ instrRs2 instr
    let zbbImmOp6 : BitVec 6 :=
      if f3 == 1#3 && imm12 == 0x600#12 then 21#6
      else if f3 == 1#3 && imm12 == 0x601#12 then 22#6
      else if f3 == 1#3 && imm12 == 0x602#12 then 26#6
      else if f3 == 1#3 && imm12 == 0x604#12 then 23#6
      else if f3 == 1#3 && imm12 == 0x605#12 then 24#6
      else if f3 == 1#3 && imm12 == 0x08F#12 then 40#6
      else if f3 == 1#3 && f7 == 0x14#7 then 35#6
      else if f3 == 1#3 && f7 == 0x24#7 then 36#6
      else if f3 == 1#3 && f7 == 0x34#7 then 37#6
      else if f3 == 5#3 && imm12 == 0x287#12 then 31#6
      else if f3 == 5#3 && imm12 == 0x698#12 then 25#6
      else if f3 == 5#3 && imm12 == 0x687#12 then 39#6
      else if f3 == 5#3 && imm12 == 0x08F#12 then 41#6
      else if f3 == 5#3 && f7 == 0x24#7 then 38#6
      else 20#6
    evalAluHarvard zbbImmOp6 v1 (immI instr) =
      evalHarvardZbbImm f3 f7 (instrRs2 instr) v1 := by
  have hSh := immI_and31_eq_rs2 instr
  dsimp only [evalHarvardZbbImm, isHarvardZbbImm] at h ⊢
  cases hf1 : (instrFunct3 instr == 1#3)
  · simp only [hf1, Bool.false_and, Bool.false_or, Bool.and_eq_true] at h
    have hf5 : (instrFunct3 instr == 5#3) = true := h.1
    simp only [hf5, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    cases (instrFunct7 instr ++ instrRs2 instr == 0x287#12)
    · cases (instrFunct7 instr ++ instrRs2 instr == 0x698#12)
      · cases (instrFunct7 instr ++ instrRs2 instr == 0x687#12)
        · cases (instrFunct7 instr ++ instrRs2 instr == 0x08F#12)
          · cases (instrFunct7 instr == 0x24#7)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact congrArg (fun k => v1.rotateRight k.toNat) hSh
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact congrArg (fun k => (v1 >>> k.toNat) &&& 1#32) hSh
          · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
        · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
      · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
    · simp only [↓reduceIte]; rfl
  · have hf5 : (instrFunct3 instr == 5#3) = false := by rw [beq_iff_eq.mp hf1]; rfl
    simp only [hf1, hf5, Bool.true_and, Bool.false_and, Bool.or_false, ↓reduceIte] at h ⊢
    cases h0 : (instrFunct7 instr ++ instrRs2 instr == 0x600#12)
    · cases h1 : (instrFunct7 instr ++ instrRs2 instr == 0x601#12)
      · cases h2 : (instrFunct7 instr ++ instrRs2 instr == 0x602#12)
        · cases h4 : (instrFunct7 instr ++ instrRs2 instr == 0x604#12)
          · cases h5 : (instrFunct7 instr ++ instrRs2 instr == 0x605#12)
            · cases h8f : (instrFunct7 instr ++ instrRs2 instr == 0x08F#12)
              · cases h14 : (instrFunct7 instr == 0x14#7)
                · cases h24 : (instrFunct7 instr == 0x24#7)
                  · cases h34 : (instrFunct7 instr == 0x34#7)
                    · simp [h0, h1, h2, h4, h5, h8f, h14, h24, h34] at h
                    · simp only [Bool.false_eq_true, ↓reduceIte]
                      exact congrArg (fun k => v1 ^^^ (1#32 <<< k.toNat)) hSh
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    exact congrArg (fun k => v1 &&& ~~~(1#32 <<< k.toNat)) hSh
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  exact congrArg (fun k => v1 ||| (1#32 <<< k.toNat)) hSh
              · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
            · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
          · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
        · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
      · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
    · simp only [↓reduceIte]; rfl

private theorem evalAluHarvard_zbbReg_eq (f3 : BitVec 3) (f7 : BitVec 7) (rs2 : BitVec 5)
    (v1 v2 : BitVec 32) (h : isHarvardZbbReg f3 f7 rs2 = true) :
    let zbbRegOp6 : BitVec 6 :=
      if f7 == 0x20#7 && f3 == 7#3 then 16#6
      else if f7 == 0x20#7 && f3 == 6#3 then 17#6
      else if f7 == 0x20#7 && f3 == 4#3 then 18#6
      else if f7 == 0x05#7 && f3 == 4#3 then 27#6
      else if f7 == 0x05#7 && f3 == 5#3 then 28#6
      else if f7 == 0x05#7 && f3 == 6#3 then 29#6
      else if f7 == 0x05#7 && f3 == 7#3 then 30#6
      else if f7 == 0x30#7 && f3 == 1#3 then 19#6
      else if f7 == 0x30#7 && f3 == 5#3 then 20#6
      else if f7 == 0x10#7 && f3 == 2#3 then 32#6
      else if f7 == 0x10#7 && f3 == 4#3 then 33#6
      else if f7 == 0x10#7 && f3 == 6#3 then 34#6
      else if f7 == 0x14#7 && f3 == 1#3 then 35#6
      else if f7 == 0x24#7 && f3 == 1#3 then 36#6
      else if f7 == 0x24#7 && f3 == 5#3 then 38#6
      else if f7 == 0x34#7 && f3 == 1#3 then 37#6
      else if f7 == 0x07#7 && f3 == 5#3 then 44#6
      else if f7 == 0x07#7 && f3 == 7#3 then 45#6
      else if f7 == 0x04#7 && f3 == 7#3 then 43#6
      else 42#6
    evalAluHarvard zbbRegOp6 v1 v2 = evalHarvardZbbReg f3 f7 v1 v2 := by
  have hCases :
      (f7 = 0x20#7 ∧ (f3 = 4#3 ∨ f3 = 6#3 ∨ f3 = 7#3)) ∨
      (f7 = 0x05#7 ∧ (f3 = 4#3 ∨ f3 = 5#3 ∨ f3 = 6#3 ∨ f3 = 7#3)) ∨
      (f7 = 0x30#7 ∧ (f3 = 1#3 ∨ f3 = 5#3)) ∨
      (f7 = 0x04#7 ∧ (f3 = 4#3 ∨ f3 = 7#3)) ∨
      (f7 = 0x10#7 ∧ (f3 = 2#3 ∨ f3 = 4#3 ∨ f3 = 6#3)) ∨
      (f7 = 0x14#7 ∧ f3 = 1#3) ∨
      (f7 = 0x24#7 ∧ (f3 = 1#3 ∨ f3 = 5#3)) ∨
      (f7 = 0x34#7 ∧ f3 = 1#3) ∨
      (f7 = 0x07#7 ∧ (f3 = 5#3 ∨ f3 = 7#3)) := by
    dsimp only [isHarvardZbbReg] at h
    revert f3 f7 h; decide
  rcases hCases with
    ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ |
    ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> rfl

private theorem opc_disjoint_cases (opc : BitVec 7) :
    (opc = opcLui) ∨ (opc = opcAuipc) ∨ (opc = opcJal) ∨ (opc = opcJalr) ∨
    (opc = opcBranch) ∨ (opc = Spec.opcLoad) ∨ (opc = Spec.opcStore) ∨ (opc = opcOpImm) ∨
    (opc = opcOp) ∨ (opc = Spec.opcMiscM) ∨
    (opc ≠ opcLui ∧ opc ≠ opcAuipc ∧ opc ≠ opcJal ∧ opc ≠ opcJalr ∧ opc ≠ opcBranch ∧
     opc ≠ Spec.opcLoad ∧ opc ≠ Spec.opcStore ∧ opc ≠ opcOpImm ∧ opc ≠ opcOp ∧
     opc ≠ Spec.opcMiscM) := by
  by_cases h1 : opc = opcLui; · exact Or.inl h1
  by_cases h2 : opc = opcAuipc; · exact Or.inr (Or.inl h2)
  by_cases h3 : opc = opcJal; · exact Or.inr (Or.inr (Or.inl h3))
  by_cases h4 : opc = opcJalr; · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  by_cases h5 : opc = opcBranch; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  by_cases h6 : opc = Spec.opcLoad; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))
  by_cases h7 : opc = Spec.opcStore
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))))
  by_cases h8 : opc = opcOpImm
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8)))))))
  by_cases h9 : opc = opcOp
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h9))))))))
  by_cases h10 : opc = Spec.opcMiscM
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl h10)))))))))
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩)))))))))

/-! ## 3. Per-Opcode `coreHarvardExecMirror` Refinement Lemmas (`<= std3`) -/

private theorem refines_lui (regs : QVec (BitVec 32) 15) (pcHi : BitVec 20)
    (bioOut : BitVec 11) (bioDir bioMask : BitVec 8) (qwaitReq : BitVec 1) (qwaitMsk : BitVec 4)
    (instr : BitVec 32) (isComp : BitVec 1) (rdata mdRes : BitVec 32)
    (bioIn : BitVec 24) (cyc : BitVec 32)
    (hNoWrap : pcHi.toNat + (if isComp == 1#1 then 1 else 2) < 2 ^ 20) (h : instrOpcode instr =
      opcLui) :
    let st := (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
    let m := coreHarvardExecMirror st instr isComp rdata mdRes bioIn cyc
    let sp := tv0HarvardStepWithMulDiv (coreHarvardStateToArch st) instr true (isComp == 1#1)
                rdata (bioIn.extractLsb' 0 8) cyc mdRes
    coreHarvardStateToArch m.1 = sp.1 ∧ coreHarvardOutToEffects m.2 = sp.2 ∧
    m.2.nextPcFull = sp.1.pc := by
  dsimp only [coreHarvardExecMirror, tv0HarvardStepWithMulDiv, coreHarvardOutToEffects]
  rw [h]
  simp only [show (opcLui == opcLui) = true from rfl,
    show (opcLui == opcAuipc) = false from rfl, show (opcLui == opcJal) = false from rfl,
    show (opcLui == opcJalr) = false from rfl, show (opcLui == opcBranch) = false from rfl,
    show (opcLui == Spec.opcLoad) = false from rfl, show (opcLui == Spec.opcStore) = false from rfl,
    show (opcLui == opcOpImm) = false from rfl, show (opcLui == opcOp) = false from rfl,
    show (opcLui == Spec.opcMiscM) = false from rfl,
    Bool.true_and, Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  cases Spec.isLegalReg (instrRd instr)
  · exact ⟨rfl, rfl, rfl⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨writeRegBio_mirror_eq regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk _
      (pcSeq_even pcHi isComp) (pcSeq_xip pcHi isComp hNoWrap) (instrRd instr) (immU instr), rfl,
        rfl⟩

private theorem refines_auipc (regs : QVec (BitVec 32) 15) (pcHi : BitVec 20)
    (bioOut : BitVec 11) (bioDir bioMask : BitVec 8) (qwaitReq : BitVec 1) (qwaitMsk : BitVec 4)
    (instr : BitVec 32) (isComp : BitVec 1) (rdata mdRes : BitVec 32)
    (bioIn : BitVec 24) (cyc : BitVec 32)
    (hNoWrap : pcHi.toNat + (if isComp == 1#1 then 1 else 2) < 2 ^ 20) (h : instrOpcode instr =
      opcAuipc) :
    let st := (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
    let m := coreHarvardExecMirror st instr isComp rdata mdRes bioIn cyc
    let sp := tv0HarvardStepWithMulDiv (coreHarvardStateToArch st) instr true (isComp == 1#1)
                rdata (bioIn.extractLsb' 0 8) cyc mdRes
    coreHarvardStateToArch m.1 = sp.1 ∧ coreHarvardOutToEffects m.2 = sp.2 ∧
    m.2.nextPcFull = sp.1.pc := by
  dsimp only [coreHarvardExecMirror, tv0HarvardStepWithMulDiv, coreHarvardOutToEffects]
  rw [h]
  simp only [show (opcAuipc == opcLui) = false from rfl,
    show (opcAuipc == opcAuipc) = true from rfl, show (opcAuipc == opcJal) = false from rfl,
    show (opcAuipc == opcJalr) = false from rfl, show (opcAuipc == opcBranch) = false from rfl,
    show (opcAuipc == Spec.opcLoad) = false from rfl,
    show (opcAuipc == Spec.opcStore) = false from rfl,
    show (opcAuipc == opcOpImm) = false from rfl, show (opcAuipc == opcOp) = false from rfl,
    show (opcAuipc == Spec.opcMiscM) = false from rfl,
    Bool.true_and, Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  cases Spec.isLegalReg (instrRd instr)
  · exact ⟨rfl, rfl, rfl⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨writeRegBio_mirror_eq regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk _
      (pcSeq_even pcHi isComp) (pcSeq_xip pcHi isComp hNoWrap) (instrRd instr) _, rfl, rfl⟩

private theorem refines_jal (regs : QVec (BitVec 32) 15) (pcHi : BitVec 20)
    (bioOut : BitVec 11) (bioDir bioMask : BitVec 8) (qwaitReq : BitVec 1) (qwaitMsk : BitVec 4)
    (instr : BitVec 32) (isComp : BitVec 1) (rdata mdRes : BitVec 32)
    (bioIn : BitVec 24) (cyc : BitVec 32) (h : instrOpcode instr = opcJal)
    (hTgtXip : (((0#11 ++ pcHi) ++ 0#1 : BitVec 32) + immJ instr).extractLsb' 21 11 = 0#11) :
    let st := (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
    let m := coreHarvardExecMirror st instr isComp rdata mdRes bioIn cyc
    let sp := tv0HarvardStepWithMulDiv (coreHarvardStateToArch st) instr true (isComp == 1#1)
                rdata (bioIn.extractLsb' 0 8) cyc mdRes
    coreHarvardStateToArch m.1 = sp.1 ∧ coreHarvardOutToEffects m.2 = sp.2 ∧
    m.2.nextPcFull = sp.1.pc := by
  dsimp only [coreHarvardExecMirror, tv0HarvardStepWithMulDiv, coreHarvardOutToEffects]
  rw [h]
  have hPcEq : (coreHarvardStateToArch
      (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())).pc = (0#11 ++ pcHi) ++
        0#1 := rfl
  simp only [hPcEq, show (opcJal == opcLui) = false from rfl,
    show (opcJal == opcAuipc) = false from rfl, show (opcJal == opcJal) = true from rfl,
    show (opcJal == opcJalr) = false from rfl, show (opcJal == opcBranch) = false from rfl,
    show (opcJal == Spec.opcLoad) = false from rfl, show (opcJal == Spec.opcStore) = false from rfl,
    show (opcJal == opcOpImm) = false from rfl, show (opcJal == opcOp) = false from rfl,
    show (opcJal == Spec.opcMiscM) = false from rfl,
    Bool.true_and, Bool.false_and, Bool.or_true, Bool.false_or, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte]
  cases Spec.isLegalReg (instrRd instr) <;>
    cases hEv : (((0#11 ++ pcHi) ++ 0#1 : BitVec 32) + immJ instr).getLsbD 0
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · simp only [Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    exact ⟨writeRegBio_mirror_eq regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk _
      hEv hTgtXip (instrRd instr) _, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

private theorem refines_jalr (regs : QVec (BitVec 32) 15) (pcHi : BitVec 20)
    (bioOut : BitVec 11) (bioDir bioMask : BitVec 8) (qwaitReq : BitVec 1) (qwaitMsk : BitVec 4)
    (instr : BitVec 32) (isComp : BitVec 1) (rdata mdRes : BitVec 32)
    (bioIn : BitVec 24) (cyc : BitVec 32) (h : instrOpcode instr = opcJalr)
    (hTgtXip : ((Spec.readRegBio (coreHarvardStateToArch (regs, pcHi, 0#1, bioOut, bioDir, bioMask,
      qwaitReq, qwaitMsk, ())) (bioIn.extractLsb' 0 8) cyc (instrRs1 instr) +
      immI instr) &&& 0xFFFFFFFE#32).extractLsb' 21 11 = 0#11)
    (hV1 : readRegBio24 (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
             bioIn cyc (instrRs1 instr) =
           Spec.readRegBio (coreHarvardStateToArch
             (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ()))
             (bioIn.extractLsb' 0 8) cyc (instrRs1 instr)) :
    let st := (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
    let m := coreHarvardExecMirror st instr isComp rdata mdRes bioIn cyc
    let sp := tv0HarvardStepWithMulDiv (coreHarvardStateToArch st) instr true (isComp == 1#1)
                rdata (bioIn.extractLsb' 0 8) cyc mdRes
    coreHarvardStateToArch m.1 = sp.1 ∧ coreHarvardOutToEffects m.2 = sp.2 ∧
    m.2.nextPcFull = sp.1.pc := by
  dsimp only [coreHarvardExecMirror, tv0HarvardStepWithMulDiv, coreHarvardOutToEffects]
  rw [h, hV1]
  have hTgtEv : ((Spec.readRegBio (coreHarvardStateToArch
      (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ()))
      (bioIn.extractLsb' 0 8) cyc (instrRs1 instr) + immI instr) &&& 0xFFFFFFFE#32).getLsbD 0 =
      false := by
    simp
  simp only [show (opcJalr == opcLui) = false from rfl,
    show (opcJalr == opcAuipc) = false from rfl, show (opcJalr == opcJal) = false from rfl,
    show (opcJalr == opcJalr) = true from rfl, show (opcJalr == opcBranch) = false from rfl,
    show (opcJalr == Spec.opcLoad) = false from rfl,
    show (opcJalr == Spec.opcStore) = false from rfl,
    show (opcJalr == opcOpImm) = false from rfl, show (opcJalr == opcOp) = false from rfl,
    show (opcJalr == Spec.opcMiscM) = false from rfl,
    Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  cases (instrFunct3 instr == 0#3) <;>
    cases Spec.isLegalReg (instrRs1 instr) <;>
    cases Spec.isLegalReg (instrRd instr)
  all_goals try exact ⟨rfl, rfl, rfl⟩
  simp only [Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact ⟨writeRegBio_mirror_eq regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk _
    hTgtEv hTgtXip (instrRd instr) _, rfl, rfl⟩

private theorem refines_branch (regs : QVec (BitVec 32) 15) (pcHi : BitVec 20)
    (bioOut : BitVec 11) (bioDir bioMask : BitVec 8) (qwaitReq : BitVec 1) (qwaitMsk : BitVec 4)
    (instr : BitVec 32) (isComp : BitVec 1) (rdata mdRes : BitVec 32)
    (bioIn : BitVec 24) (cyc : BitVec 32) (h : instrOpcode instr = opcBranch)
    (hNoWrap : pcHi.toNat + (if isComp == 1#1 then 1 else 2) < 2 ^ 20)
    (hTgtXip : (((0#11 ++ pcHi) ++ 0#1 : BitVec 32) + immB instr).extractLsb' 21 11 = 0#11)
    (hV1 : readRegBio24 (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
             bioIn cyc (instrRs1 instr) =
           Spec.readRegBio (coreHarvardStateToArch
             (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ()))
             (bioIn.extractLsb' 0 8) cyc (instrRs1 instr))
    (hV2 : readRegBio24 (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
             bioIn cyc (instrRs2 instr) =
           Spec.readRegBio (coreHarvardStateToArch
             (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ()))
             (bioIn.extractLsb' 0 8) cyc (instrRs2 instr)) :
    let st := (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
    let m := coreHarvardExecMirror st instr isComp rdata mdRes bioIn cyc
    let sp := tv0HarvardStepWithMulDiv (coreHarvardStateToArch st) instr true (isComp == 1#1)
                rdata (bioIn.extractLsb' 0 8) cyc mdRes
    coreHarvardStateToArch m.1 = sp.1 ∧ coreHarvardOutToEffects m.2 = sp.2 ∧
    m.2.nextPcFull = sp.1.pc := by
  dsimp only [coreHarvardExecMirror, tv0HarvardStepWithMulDiv, coreHarvardOutToEffects]
  rw [h, hV1, hV2]
  have hPcEq : (coreHarvardStateToArch
      (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())).pc = (0#11 ++ pcHi) ++
        0#1 := rfl
  simp only [hPcEq, show (opcBranch == opcLui) = false from rfl,
    show (opcBranch == opcAuipc) = false from rfl, show (opcBranch == opcJal) = false from rfl,
    show (opcBranch == opcJalr) = false from rfl, show (opcBranch == opcBranch) = true from rfl,
    show (opcBranch == Spec.opcLoad) = false from rfl,
    show (opcBranch == Spec.opcStore) = false from rfl,
    show (opcBranch == opcOpImm) = false from rfl, show (opcBranch == opcOp) = false from rfl,
    show (opcBranch == Spec.opcMiscM) = false from rfl,
    Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false, Bool.or_true,
    Bool.false_eq_true, ↓reduceIte]
  cases isValidBranchF3 (instrFunct3 instr) <;>
    cases Spec.isLegalReg (instrRs1 instr) <;>
    cases Spec.isLegalReg (instrRs2 instr)
  all_goals try exact ⟨rfl, rfl, rfl⟩
  cases (BranchOp.ofBv (instrFunct3 instr)).eval
      (Spec.readRegBio (coreHarvardStateToArch
        (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ()))
        (bioIn.extractLsb' 0 8) cyc (instrRs1 instr))
      (Spec.readRegBio (coreHarvardStateToArch
        (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ()))
        (bioIn.extractLsb' 0 8) cyc (instrRs2 instr)) <;>
    cases h0 : (((0#11 ++ pcHi) ++ 0#1 : BitVec 32) + immB instr).getLsbD 0
  · simp only [Bool.true_and, Bool.false_and, Bool.not_false, Bool.not_true, Bool.true_or,
      Bool.false_eq_true, ↓reduceIte]
    exact ⟨noWb_mirror_eq regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk _
      (pcSeq_even pcHi isComp) (pcSeq_xip pcHi isComp hNoWrap), rfl, rfl⟩
  · simp only [Bool.true_and, Bool.false_and, Bool.not_false, Bool.not_true, Bool.true_or,
      Bool.false_eq_true, ↓reduceIte]
    exact ⟨noWb_mirror_eq regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk _
      (pcSeq_even pcHi isComp) (pcSeq_xip pcHi isComp hNoWrap), rfl, rfl⟩
  · simp only [Bool.true_and, Bool.false_and, Bool.not_false, Bool.not_true, Bool.or_true,
      Bool.false_eq_true, ↓reduceIte]
    exact ⟨noWb_mirror_eq regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk _ h0 hTgtXip, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

private theorem refines_load (regs : QVec (BitVec 32) 15) (pcHi : BitVec 20)
    (bioOut : BitVec 11) (bioDir bioMask : BitVec 8) (qwaitReq : BitVec 1) (qwaitMsk : BitVec 4)
    (instr : BitVec 32) (isComp : BitVec 1) (rdata mdRes : BitVec 32)
    (bioIn : BitVec 24) (cyc : BitVec 32)
    (hNoWrap : pcHi.toNat + (if isComp == 1#1 then 1 else 2) < 2 ^ 20) (h : instrOpcode instr =
      Spec.opcLoad)
    (hV1 : readRegBio24 (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
             bioIn cyc (instrRs1 instr) =
           Spec.readRegBio (coreHarvardStateToArch
             (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ()))
             (bioIn.extractLsb' 0 8) cyc (instrRs1 instr)) :
    let st := (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
    let m := coreHarvardExecMirror st instr isComp rdata mdRes bioIn cyc
    let sp := tv0HarvardStepWithMulDiv (coreHarvardStateToArch st) instr true (isComp == 1#1)
                rdata (bioIn.extractLsb' 0 8) cyc mdRes
    coreHarvardStateToArch m.1 = sp.1 ∧ coreHarvardOutToEffects m.2 = sp.2 ∧
    m.2.nextPcFull = sp.1.pc := by
  dsimp only [coreHarvardExecMirror, tv0HarvardStepWithMulDiv, coreHarvardOutToEffects]
  rw [h, hV1]
  simp only [show (Spec.opcLoad == opcLui) = false from rfl,
    show (Spec.opcLoad == opcAuipc) = false from rfl,
    show (Spec.opcLoad == opcJal) = false from rfl,
    show (Spec.opcLoad == opcJalr) = false from rfl,
    show (Spec.opcLoad == opcBranch) = false from rfl,
    show (Spec.opcLoad == Spec.opcLoad) = true from rfl,
    show (Spec.opcLoad == Spec.opcStore) = false from rfl,
    show (Spec.opcLoad == opcOpImm) = false from rfl, show (Spec.opcLoad == opcOp) = false from rfl,
    show (Spec.opcLoad == Spec.opcMiscM) = false from rfl,
    Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte]
  cases isValidLoadF3 (instrFunct3 instr) <;>
    cases Spec.isLegalReg (instrRs1 instr) <;>
    cases Spec.isLegalReg (instrRd instr) <;>
    cases memAligned (Spec.readRegBio (coreHarvardStateToArch
      (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ()))
      (bioIn.extractLsb' 0 8) cyc (instrRs1 instr) + immI instr) (instrFunct3 instr)
  all_goals try exact ⟨rfl, rfl, rfl⟩
  simp only [Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact ⟨writeRegBio_mirror_eq regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk _
    (pcSeq_even pcHi isComp) (pcSeq_xip pcHi isComp hNoWrap) (instrRd instr) _, rfl, rfl⟩

private theorem refines_store (regs : QVec (BitVec 32) 15) (pcHi : BitVec 20)
    (bioOut : BitVec 11) (bioDir bioMask : BitVec 8) (qwaitReq : BitVec 1) (qwaitMsk : BitVec 4)
    (instr : BitVec 32) (isComp : BitVec 1) (rdata mdRes : BitVec 32)
    (bioIn : BitVec 24) (cyc : BitVec 32)
    (hNoWrap : pcHi.toNat + (if isComp == 1#1 then 1 else 2) < 2 ^ 20) (h : instrOpcode instr =
      Spec.opcStore)
    (hV1 : readRegBio24 (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
             bioIn cyc (instrRs1 instr) =
           Spec.readRegBio (coreHarvardStateToArch
             (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ()))
             (bioIn.extractLsb' 0 8) cyc (instrRs1 instr))
    (hV2 : readRegBio24 (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
             bioIn cyc (instrRs2 instr) =
           Spec.readRegBio (coreHarvardStateToArch
             (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ()))
             (bioIn.extractLsb' 0 8) cyc (instrRs2 instr)) :
    let st := (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
    let m := coreHarvardExecMirror st instr isComp rdata mdRes bioIn cyc
    let sp := tv0HarvardStepWithMulDiv (coreHarvardStateToArch st) instr true (isComp == 1#1)
                rdata (bioIn.extractLsb' 0 8) cyc mdRes
    coreHarvardStateToArch m.1 = sp.1 ∧ coreHarvardOutToEffects m.2 = sp.2 ∧
    m.2.nextPcFull = sp.1.pc := by
  dsimp only [coreHarvardExecMirror, tv0HarvardStepWithMulDiv, coreHarvardOutToEffects]
  rw [h, hV1, hV2]
  simp only [show (Spec.opcStore == opcLui) = false from rfl,
    show (Spec.opcStore == opcAuipc) = false from rfl,
    show (Spec.opcStore == opcJal) = false from rfl,
    show (Spec.opcStore == opcJalr) = false from rfl,
    show (Spec.opcStore == opcBranch) = false from rfl,
    show (Spec.opcStore == Spec.opcLoad) = false from rfl,
    show (Spec.opcStore == Spec.opcStore) = true from rfl,
    show (Spec.opcStore == opcOpImm) = false from rfl,
    show (Spec.opcStore == opcOp) = false from rfl,
    show (Spec.opcStore == Spec.opcMiscM) = false from rfl,
    Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte]
  cases isValidStoreF3 (instrFunct3 instr) <;>
    cases Spec.isLegalReg (instrRs1 instr) <;>
    cases Spec.isLegalReg (instrRs2 instr) <;>
    cases memAligned (Spec.readRegBio (coreHarvardStateToArch
      (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ()))
      (bioIn.extractLsb' 0 8) cyc (instrRs1 instr) + immS instr) (instrFunct3 instr)
  all_goals try exact ⟨rfl, rfl, rfl⟩
  simp only [Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact ⟨noWb_mirror_eq regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk _
    (pcSeq_even pcHi isComp) (pcSeq_xip pcHi isComp hNoWrap), rfl, rfl⟩

private theorem refines_opImm (regs : QVec (BitVec 32) 15) (pcHi : BitVec 20)
    (bioOut : BitVec 11) (bioDir bioMask : BitVec 8) (qwaitReq : BitVec 1) (qwaitMsk : BitVec 4)
    (instr : BitVec 32) (isComp : BitVec 1) (rdata mdRes : BitVec 32)
    (bioIn : BitVec 24) (cyc : BitVec 32)
    (hNoWrap : pcHi.toNat + (if isComp == 1#1 then 1 else 2) < 2 ^ 20) (h : instrOpcode instr =
      opcOpImm)
    (hV1 : readRegBio24 (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
             bioIn cyc (instrRs1 instr) =
           Spec.readRegBio (coreHarvardStateToArch
             (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ()))
             (bioIn.extractLsb' 0 8) cyc (instrRs1 instr)) :
    let st := (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
    let m := coreHarvardExecMirror st instr isComp rdata mdRes bioIn cyc
    let sp := tv0HarvardStepWithMulDiv (coreHarvardStateToArch st) instr true (isComp == 1#1)
                rdata (bioIn.extractLsb' 0 8) cyc mdRes
    coreHarvardStateToArch m.1 = sp.1 ∧ coreHarvardOutToEffects m.2 = sp.2 ∧
    m.2.nextPcFull = sp.1.pc := by
  dsimp only [coreHarvardExecMirror, tv0HarvardStepWithMulDiv, coreHarvardOutToEffects]
  rw [h, hV1, instr_imm12_eq, isHarvardZbbImm_mirror_eq]
  have hCode : (if instrFunct3 instr == 5#3 then (instrFunct7 instr).extractLsb' 5 1 else 0#1) =
      (if instrFunct3 instr == 5#3 && (instrFunct7 instr).getLsbD 5 then 1#1 else 0#1) := by
    cases (instrFunct3 instr == 5#3)
    · simp
    · simp [bitvec1_ext5_eq]
  have hNotShiftEq : (!(instrFunct3 instr == 1#3 || instrFunct3 instr == 5#3)) =
      (instrFunct3 instr != 1#3 && instrFunct3 instr != 5#3) := by
    generalize instrFunct3 instr = f3; revert f3; decide
  simp only [show (opcOpImm == opcLui) = false from rfl,
    show (opcOpImm == opcAuipc) = false from rfl, show (opcOpImm == opcJal) = false from rfl,
    show (opcOpImm == opcJalr) = false from rfl, show (opcOpImm == opcBranch) = false from rfl,
    show (opcOpImm == Spec.opcLoad) = false from rfl,
    show (opcOpImm == Spec.opcStore) = false from rfl,
    show (opcOpImm == opcOpImm) = true from rfl, show (opcOpImm == opcOp) = false from rfl,
    show (opcOpImm == Spec.opcMiscM) = false from rfl,
    Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte]
  rw [← hNotShiftEq]
  cases Spec.isLegalReg (instrRs1 instr) <;>
    cases Spec.isLegalReg (instrRd instr) <;>
    cases hz : isHarvardZbbImm (instrFunct3 instr) (instrFunct7 instr) (instrRs2 instr)
  all_goals try exact ⟨rfl, rfl, rfl⟩
  · simp only [Bool.or_false, Bool.or_assoc]
    cases hsh : (instrFunct3 instr == 1#3 || instrFunct3 instr == 5#3) <;>
      cases hok : ((instrFunct3 instr == 1#3 && instrFunct7 instr == 0#7) ||
                   (instrFunct3 instr == 5#3 &&
                     (instrFunct7 instr == 0#7 || instrFunct7 instr == 32#7)))
    all_goals try exact ⟨rfl, rfl, rfl⟩
    all_goals
      simp only [Bool.true_and, Bool.not_true, Bool.not_false,
        Bool.or_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      rw [evalAluHarvard_base, hCode]
      exact ⟨writeRegBio_mirror_eq regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk _
        (pcSeq_even pcHi isComp) (pcSeq_xip pcHi isComp hNoWrap) (instrRd instr) _, rfl, rfl⟩
  · simp only [Bool.true_and, Bool.not_true, Bool.or_true, Bool.false_eq_true, ↓reduceIte]
    rw [evalAluHarvard_zbbImm_eq instr _ hz]
    exact ⟨writeRegBio_mirror_eq regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk _
      (pcSeq_even pcHi isComp) (pcSeq_xip pcHi isComp hNoWrap) (instrRd instr) _, rfl, rfl⟩

private theorem refines_op (regs : QVec (BitVec 32) 15) (pcHi : BitVec 20)
    (bioOut : BitVec 11) (bioDir bioMask : BitVec 8) (qwaitReq : BitVec 1) (qwaitMsk : BitVec 4)
    (instr : BitVec 32) (isComp : BitVec 1) (rdata mdRes : BitVec 32)
    (bioIn : BitVec 24) (cyc : BitVec 32)
    (hNoWrap : pcHi.toNat + (if isComp == 1#1 then 1 else 2) < 2 ^ 20) (h : instrOpcode instr =
      opcOp)
    (hV1 : readRegBio24 (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
             bioIn cyc (instrRs1 instr) =
           Spec.readRegBio (coreHarvardStateToArch
             (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ()))
             (bioIn.extractLsb' 0 8) cyc (instrRs1 instr))
    (hV2 : readRegBio24 (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
             bioIn cyc (instrRs2 instr) =
           Spec.readRegBio (coreHarvardStateToArch
             (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ()))
             (bioIn.extractLsb' 0 8) cyc (instrRs2 instr)) :
    let st := (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
    let m := coreHarvardExecMirror st instr isComp rdata mdRes bioIn cyc
    let sp := tv0HarvardStepWithMulDiv (coreHarvardStateToArch st) instr true (isComp == 1#1)
                rdata (bioIn.extractLsb' 0 8) cyc mdRes
    coreHarvardStateToArch m.1 = sp.1 ∧ coreHarvardOutToEffects m.2 = sp.2 ∧
    m.2.nextPcFull = sp.1.pc := by
  dsimp only [coreHarvardExecMirror, tv0HarvardStepWithMulDiv, coreHarvardOutToEffects]
  rw [h, hV1, hV2, isHarvardZbbReg_mirror_eq]
  have hMulEq : (instrFunct7 instr == 1#7) = isHarvardMulDiv (instrFunct7 instr) := rfl
  have hClmEq : (instrFunct7 instr == 0x05#7 &&
      (instrFunct3 instr == 1#3 || instrFunct3 instr == 3#3)) =
      isHarvardClmul (instrFunct3 instr) (instrFunct7 instr) := rfl
  rw [hMulEq, hClmEq]
  have hDisjMZ :
      (isHarvardMulDiv (instrFunct7 instr) ||
        isHarvardClmul (instrFunct3 instr) (instrFunct7 instr)) = true →
      isHarvardZbbReg (instrFunct3 instr) (instrFunct7 instr) (instrRs2 instr) = false := by
    generalize instrFunct3 instr = f3; generalize instrFunct7 instr = f7
    dsimp only [isHarvardMulDiv, isHarvardClmul, isHarvardZbbReg]; revert f3 f7; decide
  have hDisjMB :
      (isHarvardMulDiv (instrFunct7 instr) ||
        isHarvardClmul (instrFunct3 instr) (instrFunct7 instr)) = true →
      (instrFunct7 instr == 0#7 ||
        (instrFunct7 instr == 32#7 && (instrFunct3 instr == 0#3 || instrFunct3 instr == 5#3))) =
        false := by
    generalize instrFunct3 instr = f3; generalize instrFunct7 instr = f7
    dsimp only [isHarvardMulDiv, isHarvardClmul]; revert f3 f7; decide
  have hDisjZB : isHarvardZbbReg (instrFunct3 instr) (instrFunct7 instr) (instrRs2 instr) = true →
      (instrFunct7 instr == 0#7 ||
        (instrFunct7 instr == 32#7 && (instrFunct3 instr == 0#3 || instrFunct3 instr == 5#3))) =
        false := by
    generalize instrFunct3 instr = f3; generalize instrFunct7 instr = f7
    dsimp only [isHarvardZbbReg]; revert f3 f7; decide
  simp only [show (opcOp == opcLui) = false from rfl,
    show (opcOp == opcAuipc) = false from rfl, show (opcOp == opcJal) = false from rfl,
    show (opcOp == opcJalr) = false from rfl, show (opcOp == opcBranch) = false from rfl,
    show (opcOp == Spec.opcLoad) = false from rfl, show (opcOp == Spec.opcStore) = false from rfl,
    show (opcOp == opcOpImm) = false from rfl, show (opcOp == opcOp) = true from rfl,
    show (opcOp == Spec.opcMiscM) = false from rfl,
    Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  cases hm :
      (isHarvardMulDiv (instrFunct7 instr) ||
        isHarvardClmul (instrFunct3 instr) (instrFunct7 instr))
  · cases hz : isHarvardZbbReg (instrFunct3 instr) (instrFunct7 instr) (instrRs2 instr)
    · cases hok : (instrFunct7 instr == 0#7 ||
          (instrFunct7 instr == 32#7 &&
            (instrFunct3 instr == 0#3 || instrFunct3 instr == 5#3))) <;>
        cases Spec.isLegalReg (instrRd instr) <;>
        cases Spec.isLegalReg (instrRs1 instr) <;>
        cases Spec.isLegalReg (instrRs2 instr)
      all_goals try exact ⟨rfl, rfl, rfl⟩
      simp only [Bool.true_and, Bool.false_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [evalAluHarvard_base, bitvec1_ext5_eq]
      exact ⟨writeRegBio_mirror_eq regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk _
        (pcSeq_even pcHi isComp) (pcSeq_xip pcHi isComp hNoWrap) (instrRd instr) _, rfl, rfl⟩
    · rw [hDisjZB hz]
      cases Spec.isLegalReg (instrRd instr) <;>
        cases Spec.isLegalReg (instrRs1 instr) <;>
        cases Spec.isLegalReg (instrRs2 instr)
      all_goals try exact ⟨rfl, rfl, rfl⟩
      simp only [Bool.true_and, Bool.false_and, Bool.not_true, Bool.false_or, Bool.or_false,
        Bool.false_eq_true, ↓reduceIte]
      rw [evalAluHarvard_zbbReg_eq _ _ _ _ _ hz]
      exact ⟨writeRegBio_mirror_eq regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk _
        (pcSeq_even pcHi isComp) (pcSeq_xip pcHi isComp hNoWrap) (instrRd instr) _, rfl, rfl⟩
  · rw [hDisjMZ hm, hDisjMB hm]
    cases Spec.isLegalReg (instrRd instr) <;>
      cases Spec.isLegalReg (instrRs1 instr) <;>
      cases Spec.isLegalReg (instrRs2 instr)
    all_goals try exact ⟨rfl, rfl, rfl⟩
    simp only [Bool.true_and, Bool.false_and, Bool.not_true, Bool.false_or, Bool.or_false,
      Bool.false_eq_true, ↓reduceIte]
    have hClmBit : (BitVec.ofBool (isHarvardClmul (instrFunct3 instr) (instrFunct7 instr)) == 1#1) =
        isHarvardClmul (instrFunct3 instr) (instrFunct7 instr) := by
      cases isHarvardClmul (instrFunct3 instr) (instrFunct7 instr) <;> rfl
    refine ⟨writeRegBio_mirror_eq regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk _
      (pcSeq_even pcHi isComp) (pcSeq_xip pcHi isComp hNoWrap) (instrRd instr) mdRes, ?_, rfl⟩
    simp only [hClmBit]; rfl

private theorem refines_fence (regs : QVec (BitVec 32) 15) (pcHi : BitVec 20)
    (bioOut : BitVec 11) (bioDir bioMask : BitVec 8) (qwaitReq : BitVec 1) (qwaitMsk : BitVec 4)
    (instr : BitVec 32) (isComp : BitVec 1) (rdata mdRes : BitVec 32)
    (bioIn : BitVec 24) (cyc : BitVec 32)
    (hNoWrap : pcHi.toNat + (if isComp == 1#1 then 1 else 2) < 2 ^ 20) (h : instrOpcode instr =
      Spec.opcMiscM) :
    let st := (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
    let m := coreHarvardExecMirror st instr isComp rdata mdRes bioIn cyc
    let sp := tv0HarvardStepWithMulDiv (coreHarvardStateToArch st) instr true (isComp == 1#1)
                rdata (bioIn.extractLsb' 0 8) cyc mdRes
    coreHarvardStateToArch m.1 = sp.1 ∧ coreHarvardOutToEffects m.2 = sp.2 ∧
    m.2.nextPcFull = sp.1.pc := by
  dsimp only [coreHarvardExecMirror, tv0HarvardStepWithMulDiv, coreHarvardOutToEffects]
  rw [h]
  simp only [show (Spec.opcMiscM == opcLui) = false from rfl,
    show (Spec.opcMiscM == opcAuipc) = false from rfl,
    show (Spec.opcMiscM == opcJal) = false from rfl,
    show (Spec.opcMiscM == opcJalr) = false from rfl,
    show (Spec.opcMiscM == opcBranch) = false from rfl,
    show (Spec.opcMiscM == Spec.opcLoad) = false from rfl,
    show (Spec.opcMiscM == Spec.opcStore) = false from rfl,
    show (Spec.opcMiscM == opcOpImm) = false from rfl,
    show (Spec.opcMiscM == opcOp) = false from rfl,
    show (Spec.opcMiscM == Spec.opcMiscM) = true from rfl,
    Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  cases hf0 : (instrFunct3 instr == 0#3)
  · cases (instrFunct3 instr == 1#3)
    · exact ⟨rfl, rfl, rfl⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨noWb_mirror_eq regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk _
        (pcSeq_even pcHi isComp) (pcSeq_xip pcHi isComp hNoWrap), rfl, rfl⟩
  · have hf1 : (instrFunct3 instr == 1#3) = false := by rw [beq_iff_eq.mp hf0]; rfl
    simp only [hf1, Bool.or_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨noWb_mirror_eq regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk _
      (pcSeq_even pcHi isComp) (pcSeq_xip pcHi isComp hNoWrap), rfl, rfl⟩

/-- Master functional mirror refinement (`coreHarvardExecMirror_refines_spec`, `<= std3`). -/
theorem coreHarvardExecMirror_refines_spec
    (regs : QVec (BitVec 32) 15) (pcHi : BitVec 20)
    (bioOut : BitVec 11) (bioDir bioMask : BitVec 8) (qwaitReq : BitVec 1) (qwaitMsk : BitVec 4)
    (instr : BitVec 32) (isComp : BitVec 1) (rdata mdRes : BitVec 32)
    (bioIn : BitVec 24) (cyc : BitVec 32)
    (hBio : coreBioCompat (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
              bioIn instr)
    (hNoWrap : pcHi.toNat + (if isComp == 1#1 then 1 else 2) < 2 ^ 20)
    (hCtrlXip :
      (instrOpcode instr = opcJal →
        (((0#11 ++ pcHi) ++ 0#1 : BitVec 32) + immJ instr).extractLsb' 21 11 = 0#11) ∧
      (instrOpcode instr = opcJalr →
        ((Spec.readRegBio (coreHarvardStateToArch
          (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ()))
          (bioIn.extractLsb' 0 8) cyc (instrRs1 instr) + immI instr) &&&
          0xFFFFFFFE#32).extractLsb' 21 11 = 0#11) ∧
      (instrOpcode instr = opcBranch →
        (((0#11 ++ pcHi) ++ 0#1 : BitVec 32) + immB instr).extractLsb' 21 11 = 0#11)) :
    let st : tv0CoreHarvardStateTy.interp :=
      (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
    let m := coreHarvardExecMirror st instr isComp rdata mdRes bioIn cyc
    let sp := tv0HarvardStepWithMulDiv (coreHarvardStateToArch st) instr true (isComp == 1#1)
                rdata (bioIn.extractLsb' 0 8) cyc mdRes
    coreHarvardStateToArch m.1 = sp.1 ∧ coreHarvardOutToEffects m.2 = sp.2 ∧
    m.2.nextPcFull = sp.1.pc := by
  let st : tv0CoreHarvardStateTy.interp :=
    (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
  have h1 : (instrOpcode instr = opcJalr ∨ instrOpcode instr = Spec.opcLoad ∨
      instrOpcode instr = opcOpImm) →
      readRegBio24 st bioIn cyc (instrRs1 instr) =
        Spec.readRegBio (coreHarvardStateToArch st) (bioIn.extractLsb' 0 8) cyc
          (instrRs1 instr) := by
    intro hOpc
    rcases hBio with ⟨hI, hO⟩ | hNo | ⟨_, hr1⟩ | ⟨hr1, _⟩
    · exact readRegBio24_eq_spec_of_zeroHi st bioIn cyc _ hI hO
    · exfalso; rcases hOpc with h | h | h <;>
        (rcases hNo with h' | h' | h' | h' <;> (rw [h] at h'; cases h'))
    · exact readRegBio24_eq_spec_of_gpr st bioIn cyc _ hr1
    · exact readRegBio24_eq_spec_of_gpr st bioIn cyc _ hr1
  have h2 : (instrOpcode instr = opcBranch ∨ instrOpcode instr = Spec.opcStore ∨
      instrOpcode instr = opcOp) →
      readRegBio24 st bioIn cyc (instrRs1 instr) =
        Spec.readRegBio (coreHarvardStateToArch st) (bioIn.extractLsb' 0 8) cyc (instrRs1 instr) ∧
      readRegBio24 st bioIn cyc (instrRs2 instr) =
        Spec.readRegBio (coreHarvardStateToArch st) (bioIn.extractLsb' 0 8) cyc
          (instrRs2 instr) := by
    intro hOpc
    rcases hBio with ⟨hI, hO⟩ | hNo | ⟨h1o, _⟩ | ⟨hr1, hr2⟩
    · exact ⟨readRegBio24_eq_spec_of_zeroHi st bioIn cyc _ hI hO,
             readRegBio24_eq_spec_of_zeroHi st bioIn cyc _ hI hO⟩
    · exfalso; rcases hOpc with h | h | h <;>
        (rcases hNo with h' | h' | h' | h' <;> (rw [h] at h'; cases h'))
    · exfalso; rcases hOpc with h | h | h <;>
        (rcases h1o with h' | h' | h' <;> (rw [h] at h'; cases h'))
    · exact ⟨readRegBio24_eq_spec_of_gpr st bioIn cyc _ hr1,
             readRegBio24_eq_spec_of_gpr st bioIn cyc _ hr2⟩
  rcases opc_disjoint_cases (instrOpcode instr) with
    h | h | h | h | h | h | h | h | h | h | ⟨h1', h2', h3', h4', h5', h6', h7', h8', h9', h10'⟩
  · exact refines_lui regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk instr isComp rdata
      mdRes bioIn cyc hNoWrap h
  · exact refines_auipc regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk instr isComp rdata
      mdRes bioIn cyc hNoWrap h
  · exact refines_jal regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk instr isComp rdata
      mdRes bioIn cyc h (hCtrlXip.1 h)
  · exact refines_jalr regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk instr isComp rdata
      mdRes bioIn cyc h (hCtrlXip.2.1 h) (h1 (Or.inl h))
  · exact refines_branch regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk instr isComp rdata
      mdRes bioIn cyc h hNoWrap (hCtrlXip.2.2 h) (h2 (Or.inl h)).1 (h2 (Or.inl h)).2
  · exact refines_load regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk instr isComp rdata
      mdRes bioIn cyc hNoWrap h (h1 (Or.inr (Or.inl h)))
  · exact refines_store regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk instr isComp rdata
      mdRes bioIn cyc hNoWrap h (h2 (Or.inr (Or.inl h))).1 (h2 (Or.inr (Or.inl h))).2
  · exact refines_opImm regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk instr isComp rdata
      mdRes bioIn cyc hNoWrap h (h1 (Or.inr (Or.inr h)))
  · exact refines_op regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk instr isComp rdata
      mdRes bioIn cyc hNoWrap h (h2 (Or.inr (Or.inr h))).1 (h2 (Or.inr (Or.inr h))).2
  · exact refines_fence regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk instr isComp rdata
      mdRes bioIn cyc hNoWrap h
  · dsimp only [coreHarvardExecMirror, tv0HarvardStepWithMulDiv, coreHarvardOutToEffects]
    simp only [beq_false_of_ne h1', beq_false_of_ne h2', beq_false_of_ne h3',
      beq_false_of_ne h4', beq_false_of_ne h5', beq_false_of_ne h6', beq_false_of_ne h7',
      beq_false_of_ne h8', beq_false_of_ne h9', beq_false_of_ne h10',
      Bool.false_and, Bool.or_false, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, rfl, rfl⟩

#assert_std3 coreHarvardExecMirror_refines_spec

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.CoreHarvardMirror
