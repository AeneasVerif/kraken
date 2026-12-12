/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Spec
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Core
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.MulUnit
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.SpecV3
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.CoreV3
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Exact ISA Refinement & Digital Leakage Contract for `qTv0CoreV3`
(`LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.CoreV3Refinement`)

Proves purely `<= std3` (`0` `sorry`, `0` warnings, `#assert_std3` on every public theorem):
1. **`qTv0CoreV3_refines_spec` (T1 Core v3):**
   Exact cycle-by-cycle ISA refinement of synthesizable Quartz `qTv0CoreV3.interp` against
   `SpecV3.tv0V3StepWithMul` across ALL 10 RV32E opcode families, ALL 11 `Zbb` bitmanip
   instructions (`ANDN`, `ORN`, `XNOR`, `ROL`, `ROR`, `RORI`, `CLZ`, `CTZ`, `SEXT.B`, `SEXT.H`,
   `REV8`), ALL 4 `RV32M` multiplies (`MUL`, `MULH`, `MULHSU`, `MULHU`), all 6 `BIO-Light`
   registers (`x20..x25`), and all fail-closed `HALT` conditions — plus exact `nextPcFull = s'.pc`
   for `SocV3`'s 1-CPI Loop Target Buffer.
2. **`qTv0CoreV3_refines_spec_mul`:**
   Direct refinement to closed `SpecV3.tv0V3Step` when `inp.mulResult` equals the exact `RV32M`
   product `rvMulEval`.
3. **`qTv0CoreV3_invalid_halts` & `qTv0CoreV3_halted_empty`:**
   Invalid instructions enter sticky `HALT` with empty memory/multiply outputs; halted states
   emit zero memory or multiply requests.
4. **`qTv0CoreV3_ct_noninterference` & `tv0V3Step_ct_noninterference` (T6 Core v3):**
   Hardware-level constant-time noninterference proving that across ALL RV32E ALU + `Zbb` +
   `MUL`/`MULH`/`MULHSU`/`MULHU` + `LUI`/`AUIPC`/`FENCE` instructions writing to GPRs, secret
   register contents `x1..x15` and `mulResult` have zero effect on `nextPc`, `halted`, BIO pins,
   memory bus pins, `mulReq`, `mulF3`, or `nextPcFull`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.CoreV3Refinement

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
open LeanQbe.T.Examples.Quartz.Examples.Rv32iAlu
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Spec
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Core
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.MulUnit
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.SpecV3
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.CoreV3

@[expose] public section

-- Re-export `SpecV3.tv0V3Step_ct_noninterference` for downstream users of `CoreV3Refinement`.
export LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.SpecV3
  (tv0V3Step_ct_noninterference tv0V3StepWithMul_ct_noninterference)

/-! ## 1. Pure Functional Mirror of `qTv0CoreV3` -/

/-- Pure Lean functional mirror of `qTv0CoreV3.interp` when `rstN = 1#1`, `en = 1#1`,
`halted = 0#1`, and `instrValid = 1#1`, using `SpecV3`/`CoreV3` primitives. -/
noncomputable def coreV3ExecMirror (st : tv0CoreStateTy.interp) (instr : BitVec 32)
    (isComp : BitVec 1) (rdata mulResult : BitVec 32)
    (bioIn : BitVec 8) (cyc : BitVec 32) :
    tv0CoreStateTy.interp × Tv0CoreV3Out :=
  let (regs, pcHi, _halted, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, _) := st
  let pc : BitVec 32 := pcHi ++ 0#1
  let opc := instrOpcode instr
  let rd  := instrRd instr
  let f3  := instrFunct3 instr
  let rs1 := instrRs1 instr
  let rs2 := instrRs2 instr
  let f7  := instrFunct7 instr
  let v1 := Spec.readRegBio (coreStateToArch st) bioIn cyc rs1
  let v2 := Spec.readRegBio (coreStateToArch st) bioIn cyc rs2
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
  let isZbbRori  := f3 == 5#3 && f7 == 0x30#7
  let isZbbUnF7  := f3 == 1#3 && f7 == 0x30#7
  let isZbbClz   := isZbbUnF7 && rs2 == 0#5
  let isZbbCtz   := isZbbUnF7 && rs2 == 1#5
  let isZbbSextB := isZbbUnF7 && rs2 == 4#5
  let isZbbSextH := isZbbUnF7 && rs2 == 5#5
  let isZbbRev8  := f3 == 5#3 && f7 == 0x34#7 && rs2 == 24#5
  let isZbbImm   := isZbbRori || isZbbClz || isZbbCtz || isZbbSextB || isZbbSextH || isZbbRev8
  let isZbbAndn  := f7 == 0x20#7 && f3 == 7#3
  let isZbbOrn   := f7 == 0x20#7 && f3 == 6#3
  let isZbbXnor  := f7 == 0x20#7 && f3 == 4#3
  let isZbbRol   := f7 == 0x30#7 && f3 == 1#3
  let isZbbRor   := f7 == 0x30#7 && f3 == 5#3
  let isZbbReg   := isZbbAndn || isZbbOrn || isZbbXnor || isZbbRol || isZbbRor
  let isMulOp    := f7 == 1#7 && (f3 == 0#3 || f3 == 1#3 || f3 == 2#3 || f3 == 3#3)
  let aluBit3 : BitVec 1 :=
    if isOp then f7.extractLsb' 5 1
    else if isOpImm && f3 == 5#3 then f7.extractLsb' 5 1
    else 0#1
  let baseAlu5 : BitVec 5 := (0#1 ++ aluBit3) ++ f3
  let zbbImmOp5 : BitVec 5 :=
    if isZbbRori then 20#5
    else if isZbbRev8 then 25#5
    else if isZbbClz then 21#5
    else if isZbbCtz then 22#5
    else if isZbbSextB then 23#5
    else 24#5
  let zbbRegOp5 : BitVec 5 :=
    if isZbbAndn then 16#5
    else if isZbbOrn then 17#5
    else if isZbbXnor then 18#5
    else if isZbbRol then 19#5
    else 20#5
  let aluOp5 : BitVec 5 :=
    if isOpImm && isZbbImm then zbbImmOp5
    else if isOp && isZbbReg then zbbRegOp5
    else baseAlu5
  let aluOpB := if isOpImm then immI instr else v2
  let aluRes := evalAluZbb aluOp5 v1 aluOpB
  let brCond := (BranchOp.ofBv f3).eval v1 v2
  let pcInc : BitVec 32 := if isComp == 1#1 then 2#32 else 4#32
  let pcNextSeq := pc + pcInc
  let pcImm := pc + (if isAuipc then immU instr else if isJal then immJ instr else immB instr)
  let jalrTgt := (v1 + immI instr) &&& 0xFFFFFFFE#32
  let memAddr := v1 + (if isStore then immS instr else immI instr)
  let memOff := memAddr.extractLsb' 0 2
  let memAlOk := Spec.memAligned memAddr f3
  let isImmShift := f3 == 1#3 || f3 == 5#3
  let immShiftOk := (f3 == 1#3 && f7 == 0#7) || (f3 == 5#3 && (f7 == 0#7 || f7 == 32#7))
  let opF7Ok := f7 == 0#7 || (f7 == 32#7 && (f3 == 0#3 || f3 == 5#3))
  let okLui    := isLui && rdOk
  let okAuipc  := isAuipc && rdOk
  let okJal    := isJal && rdOk && !pcImm.getLsbD 0
  let okJalr   := isJalr && f3 == 0#3 && rs1Ok && rdOk && !jalrTgt.getLsbD 0
  let okBranch := isBranch && isValidBranchF3 f3 && rs1Ok && rs2Ok && (!brCond || !pcImm.getLsbD 0)
  let okLoad   := isLoad && isValidLoadF3 f3 && rs1Ok && rdOk && memAlOk
  let okStore  := isStore && isValidStoreF3 f3 && rs1Ok && rs2Ok && memAlOk
  let okOpImm  := isOpImm && rs1Ok && rdOk && (!isImmShift || immShiftOk || isZbbImm)
  let okOp     := isOp && rs1Ok && rs2Ok && rdOk && (opF7Ok || isZbbReg || isMulOp)
  let okMul    := isOp && rs1Ok && rs2Ok && rdOk && isMulOp
  let okFence  := isFence && f3 == 0#3
  let instrOk  := okLui || okAuipc || okJal || okJalr || okBranch ||
                  okLoad || okStore || okOpImm || okOp || okFence
  let ldVal := Spec.extractLoadData rdata memOff f3
  let (stWd, stWs) := Spec.alignStoreData v2 memOff f3
  let doWb := instrOk && (okLui || okAuipc || okJal || okJalr || okLoad || okOpImm || okOp)
  let wbVal :=
    if okLui then immU instr
    else if okAuipc then pcImm
    else if okJal || okJalr then pcNextSeq
    else if okLoad then ldVal
    else if okMul then mulResult
    else aluRes
  let nextPcFull :=
    if okJal then pcImm
    else if okJalr then jalrTgt
    else if okBranch && brCond then pcImm
    else pcNextSeq
  let wrGpr := doWb && rd.toNat < 16 && rd != 0#5
  let rdIdx4 := (rd.extractLsb' 0 4 - 1#4).toNat
  let regsUpd := if wrGpr then regs.modify rdIdx4 (fun _ => wbVal) else regs
  let wb8 := wbVal.extractLsb' 0 8
  let bioOutUpd :=
    if doWb && rd == 21#5 then (bioOut &&& ~~~bioMask) ||| (wb8 &&& bioMask)
    else if doWb && rd == 22#5 then bioOut ||| (wb8 &&& bioMask)
    else if doWb && rd == 23#5 then bioOut &&& (wb8 ||| ~~~bioMask)
    else bioOut
  let bioDirUpd  := if doWb && rd == 24#5 then wb8 else bioDir
  let bioMaskUpd := if doWb && rd == 25#5 then wb8 else bioMask
  let qwReqUpd   := BitVec.ofBool (doWb && rd == 20#5)
  let qwMskUpd   := if doWb && rd == 20#5 then wbVal.extractLsb' 0 4 else qwaitMsk
  let stNext : tv0CoreStateTy.interp :=
    if !instrOk then
      (regs, pcHi, 1#1, bioOut, bioDir, bioMask, 0#1, qwaitMsk, ())
    else
      (regsUpd, nextPcFull.extractLsb' 1 31, 0#1, bioOutUpd, bioDirUpd, bioMaskUpd,
        qwReqUpd, qwMskUpd, ())
  let out : Tv0CoreV3Out :=
    { pc         := pc
    , memIsLoad  := BitVec.ofBool okLoad
    , memIsStore := BitVec.ofBool okStore
    , memAddr    := if okLoad || okStore then memAddr else 0#32
    , memWdata   := if okStore then stWd else 0#32
    , memWstrb   := if okStore then stWs else 0#4
    , memF3      := if okLoad || okStore then f3 else 0#3
    , halted     := 0#1
    , bioOut     := bioOut
    , bioDir     := bioDir
    , qwaitReq   := qwaitReq
    , qwaitMsk   := qwaitMsk
    , mulReq     := BitVec.ofBool okMul
    , mulF3      := if okMul then f3.extractLsb' 0 2 else 0#2
    , mulOpA     := if okMul then v1 else 0#32
    , mulOpB     := if okMul then v2 else 0#32
    , nextPcFull := if instrOk then nextPcFull else pc }
  (stNext, out)

/-! ## 2. BitVec Algebra, `Zbb` Dispatch, & Register-Write Lemmas (`<= std3`) -/

private theorem bv32_reconstruct_even (x : BitVec 32) (h0 : x.getLsbD 0 = false) :
    ((x.extractLsb' 1 31) ++ 0#1 : BitVec 32) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append]
  by_cases hiz : i = 0
  · subst hiz
    simp only [show (0 : Nat) < 1 from by decide, ↓reduceIte]
    exact h0.symm
  · have hlt : ¬ (i < 1) := by omega
    simp only [hlt, ↓reduceIte, BitVec.getLsbD_extractLsb']
    have hlt31 : i - 1 < 31 := by omega
    simp only [hlt31, decide_true, Bool.true_and]
    congr 1; omega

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

private theorem pcInc_even (isComp : BitVec 1) :
    (if isComp == 1#1 then 2#32 else 4#32).getLsbD 0 = false := by
  have h : isComp = 0#1 ∨ isComp = 1#1 := by revert isComp; decide
  rcases h with rfl | rfl <;> decide

private theorem pcSeq_even (pcHi : BitVec 31) (isComp : BitVec 1) :
    ((pcHi ++ 0#1 : BitVec 32) +
      (if isComp == 1#1 then 2#32 else 4#32)).getLsbD 0 = false := by
  apply bv32_add_even
  · simp only [BitVec.getLsbD_append]; rfl
  · exact pcInc_even isComp

private theorem gprModify_proj_eq (regs : QVec (BitVec 32) 15) (j : Nat)
    (hj : j < 15) (wbVal : BitVec 32) :
    (fun i : Fin 16 =>
      if i.val == 0 then 0#32
      else (regs.modify j (fun _ => wbVal)).getD 0#32 (i.val - 1)) =
    (fun i : Fin 16 =>
      if i.val == j + 1 then wbVal
      else if i.val == 0 then 0#32 else regs.getD 0#32 (i.val - 1)) := by
  funext i
  rcases i with ⟨iv, hiv⟩
  by_cases h0 : iv = 0
  · subst h0
    have hnk : (0 == j + 1) = false := beq_false_of_ne (by omega)
    simp [hnk]
  · by_cases heq : iv = j + 1
    · subst heq
      have hne0 : (j + 1 == 0) = false := beq_false_of_ne (by omega)
      simp only [hne0, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
      exact QVec.getD_modify_eq 0#32 regs (fun _ => wbVal) hj
    · have hne0 : (iv == 0) = false := beq_false_of_ne h0
      have hnek : (iv == j + 1) = false := beq_false_of_ne heq
      simp only [hne0, hnek, Bool.false_eq_true, ↓reduceIte]
      exact QVec.getD_modify_ne 0#32 regs (fun _ => wbVal) (by omega)

private theorem writeRegBio_mirror_eq
    (regs : QVec (BitVec 32) 15) (pcHi : BitVec 31)
    (bioOut bioDir bioMask : BitVec 8) (qwaitReq : BitVec 1) (qwaitMsk : BitVec 4)
    (nextPc : BitVec 32) (hEven : nextPc.getLsbD 0 = false)
    (rd : BitVec 5) (wbVal : BitVec 32) :
    let wrGpr := rd.toNat < 16 && rd != 0#5
    let rdIdx4 := (rd.extractLsb' 0 4 - 1#4).toNat
    let regsUpd := if wrGpr then regs.modify rdIdx4 (fun _ => wbVal) else regs
    let wb8 := wbVal.extractLsb' 0 8
    let bioOutUpd :=
      if rd == 21#5 then (bioOut &&& ~~~bioMask) ||| (wb8 &&& bioMask)
      else if rd == 22#5 then bioOut ||| (wb8 &&& bioMask)
      else if rd == 23#5 then bioOut &&& (wb8 ||| ~~~bioMask)
      else bioOut
    let bioDirUpd  := if rd == 24#5 then wb8 else bioDir
    let bioMaskUpd := if rd == 25#5 then wb8 else bioMask
    let qwReqUpd   := BitVec.ofBool (rd == 20#5)
    let qwMskUpd   := if rd == 20#5 then wbVal.extractLsb' 0 4 else qwaitMsk
    let st : tv0CoreStateTy.interp :=
      (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
    let s0 : Tv0ArchState := { coreStateToArch st with qwaitReq := false }
    coreStateToArch
      (regsUpd, nextPc.extractLsb' 1 31, 0#1, bioOutUpd, bioDirUpd, bioMaskUpd,
        qwReqUpd, qwMskUpd, ()) =
      { Spec.writeRegBio s0 rd wbVal with pc := nextPc } := by
  have hPc : ((nextPc.extractLsb' 1 31) ++ 0#1 : BitVec 32) = nextPc :=
    bv32_reconstruct_even nextPc hEven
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
    dsimp only [coreStateToArch, Spec.writeRegBio, regBioQWait, regBioGpVal, regBioGpSet,
      regBioGpClr, regBioGpDir, regBioGpMsk]
    simp only [hPc]
    try rfl
  all_goals
    congr 1
    exact gprModify_proj_eq regs _ (by decide) wbVal

private theorem noWb_mirror_eq
    (regs : QVec (BitVec 32) 15) (pcHi : BitVec 31)
    (bioOut bioDir bioMask : BitVec 8) (qwaitReq : BitVec 1) (qwaitMsk : BitVec 4)
    (nextPc : BitVec 32) (hEven : nextPc.getLsbD 0 = false) :
    let st : tv0CoreStateTy.interp :=
      (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
    coreStateToArch
      (regs, nextPc.extractLsb' 1 31, 0#1, bioOut, bioDir, bioMask, 0#1, qwaitMsk, ()) =
      { coreStateToArch st with pc := nextPc, qwaitReq := false } := by
  have hPc := bv32_reconstruct_even nextPc hEven
  dsimp only [coreStateToArch]
  simp only [hPc]
  rfl

private theorem bitvec1_ext5_eq (f7 : BitVec 7) :
    (f7.extractLsb' 5 1) = (if f7.getLsbD 5 then 1#1 else 0#1) := by
  revert f7; decide

private theorem evalAluZbb_base (b3 : BitVec 1) (f3 : BitVec 3) (a b : BitVec 32) :
    evalAluZbb ((0#1 ++ b3) ++ f3) a b = (AluOp.ofBv (b3 ++ f3)).eval a b := by
  have h4 : (((0#1 ++ b3) ++ f3 : BitVec 5)).getLsbD 4 = false := by revert b3 f3; decide
  have hext : (((0#1 ++ b3) ++ f3 : BitVec 5)).extractLsb' 0 4 = b3 ++ f3 := by
    revert b3 f3; decide
  dsimp only [evalAluZbb]
  rw [h4, hext]
  rfl

private theorem isZbbImm_mirror_eq (f3 : BitVec 3) (f7 : BitVec 7) (rs2 : BitVec 5) :
    ((f3 == 5#3 && f7 == 0x30#7) ||
     ((f3 == 1#3 && f7 == 0x30#7) && rs2 == 0#5) ||
     ((f3 == 1#3 && f7 == 0x30#7) && rs2 == 1#5) ||
     ((f3 == 1#3 && f7 == 0x30#7) && rs2 == 4#5) ||
     ((f3 == 1#3 && f7 == 0x30#7) && rs2 == 5#5) ||
     (f3 == 5#3 && f7 == 0x34#7 && rs2 == 24#5)) =
    isZbbImmOp f3 f7 rs2 := by
  dsimp only [isZbbImmOp]
  cases (f3 == 5#3 && f7 == 0x30#7) <;> cases (f3 == 1#3 && f7 == 0x30#7) <;>
    cases (f3 == 5#3 && f7 == 0x34#7 && rs2 == 24#5) <;>
    cases (rs2 == 0#5) <;> cases (rs2 == 1#5) <;> cases (rs2 == 4#5) <;> cases (rs2 == 5#5) <;> rfl

private theorem isZbbReg_mirror_eq (f3 : BitVec 3) (f7 : BitVec 7) :
    ((f7 == 0x20#7 && f3 == 7#3) ||
     (f7 == 0x20#7 && f3 == 6#3) ||
     (f7 == 0x20#7 && f3 == 4#3) ||
     (f7 == 0x30#7 && f3 == 1#3) ||
     (f7 == 0x30#7 && f3 == 5#3)) =
    isZbbRegOp f3 f7 := by
  dsimp only [isZbbRegOp]
  cases (f7 == 0x20#7) <;> cases (f7 == 0x30#7) <;>
    cases (f3 == 7#3) <;> cases (f3 == 6#3) <;> cases (f3 == 4#3) <;>
    cases (f3 == 1#3) <;> cases (f3 == 5#3) <;> rfl

private theorem evalAluZbb_zbbImm_eq (f3 : BitVec 3) (f7 : BitVec 7) (rs2 : BitVec 5)
    (v1 imm : BitVec 32) (h : isZbbImmOp f3 f7 rs2 = true) :
    let zbbImmOp5 : BitVec 5 :=
      if f3 == 5#3 && f7 == 0x30#7 then 20#5
      else if f3 == 5#3 && f7 == 0x34#7 && rs2 == 24#5 then 25#5
      else if (f3 == 1#3 && f7 == 0x30#7) && rs2 == 0#5 then 21#5
      else if (f3 == 1#3 && f7 == 0x30#7) && rs2 == 1#5 then 22#5
      else if (f3 == 1#3 && f7 == 0x30#7) && rs2 == 4#5 then 23#5
      else 24#5
    evalAluZbb zbbImmOp5 v1 imm = evalZbbImm f3 f7 rs2 v1 imm := by
  dsimp only [evalZbbImm, isZbbImmOp] at h ⊢
  cases hRori : (f3 == 5#3 && f7 == 0x30#7)
  · cases hRev : (f3 == 5#3 && f7 == 0x34#7 && rs2 == 24#5)
    · simp only [hRori, hRev, Bool.false_or, Bool.or_false, Bool.and_eq_true] at h
      have hUn : (f3 == 1#3 && f7 == 0x30#7) = true := by
        simp [h.1.1, h.1.2]
      have hf534 : (f3 == 5#3 && f7 == 0x34#7) = false := by
        have hf3 : f3 = 1#3 := beq_iff_eq.mp h.1.1
        rw [hf3]; rfl
      simp only [hUn, hf534, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      cases (rs2 == 0#5) <;> cases (rs2 == 1#5) <;> cases (rs2 == 4#5) <;>
        (simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [evalAluZbb]; rfl)
    · have hf534 : (f3 == 5#3 && f7 == 0x34#7) = true := by
        simp only [Bool.and_eq_true] at hRev; simp [hRev.1.1, hRev.1.2]
      simp only [hf534, Bool.false_eq_true, ↓reduceIte]
      dsimp only [evalAluZbb]; rfl
  · simp only [↓reduceIte]
    dsimp only [evalAluZbb]; rfl

private theorem evalAluZbb_zbbReg_eq (f3 : BitVec 3) (f7 : BitVec 7) (v1 v2 : BitVec 32)
    (h : isZbbRegOp f3 f7 = true) :
    let zbbRegOp5 : BitVec 5 :=
      if f7 == 0x20#7 && f3 == 7#3 then 16#5
      else if f7 == 0x20#7 && f3 == 6#3 then 17#5
      else if f7 == 0x20#7 && f3 == 4#3 then 18#5
      else if f7 == 0x30#7 && f3 == 1#3 then 19#5
      else 20#5
    evalAluZbb zbbRegOp5 v1 v2 = evalZbbReg f3 f7 v1 v2 := by
  dsimp only [evalZbbReg, isZbbRegOp] at h ⊢
  cases hf20 : (f7 == 0x20#7)
  · simp only [hf20, Bool.false_and, Bool.false_or, Bool.and_eq_true] at h
    have hf30 : (f7 == 0x30#7) = true := h.1
    simp only [hf30, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    cases (f3 == 1#3) <;>
      (simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [evalAluZbb]; rfl)
  · simp only [Bool.true_and, ↓reduceIte]
    cases h7 : (f3 == 7#3) <;> cases h6 : (f3 == 6#3) <;> cases h4 : (f3 == 4#3) <;>
      try (simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [evalAluZbb]; rfl)
    have hf30 : (f7 == 0x30#7) = false := by
      rw [beq_iff_eq.mp hf20]; rfl
    simp [hf20, hf30, h7, h6, h4] at h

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

/-! ## 3. Per-Opcode CoreV3 Refinement Lemmas (`<= std3`) -/

private theorem refines_lui (regs : QVec (BitVec 32) 15) (pcHi : BitVec 31)
    (bioOut bioDir bioMask : BitVec 8) (qwaitReq : BitVec 1) (qwaitMsk : BitVec 4)
    (instr : BitVec 32) (isComp : BitVec 1) (rdata mulRes : BitVec 32)
    (bioIn : BitVec 8) (cyc : BitVec 32) (h : instrOpcode instr = opcLui) :
    let st := (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
    let m := coreV3ExecMirror st instr isComp rdata mulRes bioIn cyc
    let sp := tv0V3StepWithMul (coreStateToArch st) instr true (isComp == 1#1)
                rdata bioIn cyc mulRes
    coreStateToArch m.1 = sp.1 ∧ coreV3OutToMemOp m.2 = sp.2.1 ∧
    coreV3OutToMulReq m.2 = sp.2.2 ∧ m.2.nextPcFull = sp.1.pc := by
  dsimp only [coreV3ExecMirror, tv0V3StepWithMul, coreV3OutToMemOp, coreV3OutToMulReq]
  rw [h]
  simp only [show (opcLui == opcLui) = true from rfl,
    show (opcLui == opcAuipc) = false from rfl, show (opcLui == opcJal) = false from rfl,
    show (opcLui == opcJalr) = false from rfl, show (opcLui == opcBranch) = false from rfl,
    show (opcLui == Spec.opcLoad) = false from rfl, show (opcLui == Spec.opcStore) = false from rfl,
    show (opcLui == opcOpImm) = false from rfl, show (opcLui == opcOp) = false from rfl,
    show (opcLui == Spec.opcMiscM) = false from rfl,
    Bool.true_and, Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  cases hrd : Spec.isLegalReg (instrRd instr)
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨writeRegBio_mirror_eq regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk _
      (pcSeq_even pcHi isComp) (instrRd instr) (immU instr), rfl, rfl, rfl⟩

private theorem refines_auipc (regs : QVec (BitVec 32) 15) (pcHi : BitVec 31)
    (bioOut bioDir bioMask : BitVec 8) (qwaitReq : BitVec 1) (qwaitMsk : BitVec 4)
    (instr : BitVec 32) (isComp : BitVec 1) (rdata mulRes : BitVec 32)
    (bioIn : BitVec 8) (cyc : BitVec 32) (h : instrOpcode instr = opcAuipc) :
    let st := (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
    let m := coreV3ExecMirror st instr isComp rdata mulRes bioIn cyc
    let sp := tv0V3StepWithMul (coreStateToArch st) instr true (isComp == 1#1)
                rdata bioIn cyc mulRes
    coreStateToArch m.1 = sp.1 ∧ coreV3OutToMemOp m.2 = sp.2.1 ∧
    coreV3OutToMulReq m.2 = sp.2.2 ∧ m.2.nextPcFull = sp.1.pc := by
  dsimp only [coreV3ExecMirror, tv0V3StepWithMul, coreV3OutToMemOp, coreV3OutToMulReq]
  rw [h]
  simp only [show (opcAuipc == opcLui) = false from rfl,
    show (opcAuipc == opcAuipc) = true from rfl, show (opcAuipc == opcJal) = false from rfl,
    show (opcAuipc == opcJalr) = false from rfl, show (opcAuipc == opcBranch) = false from rfl,
    show (opcAuipc == Spec.opcLoad) = false from rfl,
    show (opcAuipc == Spec.opcStore) = false from rfl,
    show (opcAuipc == opcOpImm) = false from rfl, show (opcAuipc == opcOp) = false from rfl,
    show (opcAuipc == Spec.opcMiscM) = false from rfl,
    Bool.true_and, Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  cases hrd : Spec.isLegalReg (instrRd instr)
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨writeRegBio_mirror_eq regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk _
      (pcSeq_even pcHi isComp) (instrRd instr) _, rfl, rfl, rfl⟩

private theorem refines_jal (regs : QVec (BitVec 32) 15) (pcHi : BitVec 31)
    (bioOut bioDir bioMask : BitVec 8) (qwaitReq : BitVec 1) (qwaitMsk : BitVec 4)
    (instr : BitVec 32) (isComp : BitVec 1) (rdata mulRes : BitVec 32)
    (bioIn : BitVec 8) (cyc : BitVec 32) (h : instrOpcode instr = opcJal) :
    let st := (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
    let m := coreV3ExecMirror st instr isComp rdata mulRes bioIn cyc
    let sp := tv0V3StepWithMul (coreStateToArch st) instr true (isComp == 1#1)
                rdata bioIn cyc mulRes
    coreStateToArch m.1 = sp.1 ∧ coreV3OutToMemOp m.2 = sp.2.1 ∧
    coreV3OutToMulReq m.2 = sp.2.2 ∧ m.2.nextPcFull = sp.1.pc := by
  dsimp only [coreV3ExecMirror, tv0V3StepWithMul, coreV3OutToMemOp, coreV3OutToMulReq]
  rw [h]
  have hHaltedF : (coreStateToArch
      (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())).halted = false := rfl
  have hPcEq : (coreStateToArch
      (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())).pc = pcHi ++ 0#1 := rfl
  simp only [hHaltedF, hPcEq, show (opcJal == opcLui) = false from rfl,
    show (opcJal == opcAuipc) = false from rfl, show (opcJal == opcJal) = true from rfl,
    show (opcJal == opcJalr) = false from rfl, show (opcJal == opcBranch) = false from rfl,
    show (opcJal == Spec.opcLoad) = false from rfl, show (opcJal == Spec.opcStore) = false from rfl,
    show (opcJal == opcOpImm) = false from rfl, show (opcJal == opcOp) = false from rfl,
    show (opcJal == Spec.opcMiscM) = false from rfl,
    Bool.true_and, Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  cases hrd : Spec.isLegalReg (instrRd instr) <;>
    cases hEv : ((pcHi ++ 0#1 : BitVec 32) + immJ instr).getLsbD 0
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte]
    exact ⟨writeRegBio_mirror_eq regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk _
      hEv (instrRd instr) _, rfl, rfl, trivial⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

private theorem refines_jalr (regs : QVec (BitVec 32) 15) (pcHi : BitVec 31)
    (bioOut bioDir bioMask : BitVec 8) (qwaitReq : BitVec 1) (qwaitMsk : BitVec 4)
    (instr : BitVec 32) (isComp : BitVec 1) (rdata mulRes : BitVec 32)
    (bioIn : BitVec 8) (cyc : BitVec 32) (h : instrOpcode instr = opcJalr) :
    let st := (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
    let m := coreV3ExecMirror st instr isComp rdata mulRes bioIn cyc
    let sp := tv0V3StepWithMul (coreStateToArch st) instr true (isComp == 1#1)
                rdata bioIn cyc mulRes
    coreStateToArch m.1 = sp.1 ∧ coreV3OutToMemOp m.2 = sp.2.1 ∧
    coreV3OutToMulReq m.2 = sp.2.2 ∧ m.2.nextPcFull = sp.1.pc := by
  dsimp only [coreV3ExecMirror, tv0V3StepWithMul, coreV3OutToMemOp, coreV3OutToMulReq]
  rw [h]
  have hTgtEv : ((Spec.readRegBio (coreStateToArch
      (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ()))
      bioIn cyc (instrRs1 instr) + immI instr) &&& 0xFFFFFFFE#32).getLsbD 0 = false := by
    simp
  simp only [hTgtEv, show (opcJalr == opcLui) = false from rfl,
    show (opcJalr == opcAuipc) = false from rfl, show (opcJalr == opcJal) = false from rfl,
    show (opcJalr == opcJalr) = true from rfl, show (opcJalr == opcBranch) = false from rfl,
    show (opcJalr == Spec.opcLoad) = false from rfl,
    show (opcJalr == Spec.opcStore) = false from rfl,
    show (opcJalr == opcOpImm) = false from rfl, show (opcJalr == opcOp) = false from rfl,
    show (opcJalr == Spec.opcMiscM) = false from rfl,
    Bool.true_and, Bool.false_and, Bool.or_false, Bool.false_or, Bool.not_false,
    Bool.and_true, Bool.false_eq_true, ↓reduceIte]
  cases hf3 : (instrFunct3 instr == 0#3) <;>
    cases hr1 : Spec.isLegalReg (instrRs1 instr) <;>
    cases hrd : Spec.isLegalReg (instrRd instr)
  all_goals try (simp [bne, hf3]; exact ⟨rfl, rfl, rfl, rfl⟩)
  have hf3ne : (instrFunct3 instr != 0#3) = false := by simp [bne, hf3]
  simp only [hf3ne, Bool.true_and, Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact ⟨writeRegBio_mirror_eq regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk _
    hTgtEv (instrRd instr) _, rfl, rfl, rfl⟩

private theorem refines_branch (regs : QVec (BitVec 32) 15) (pcHi : BitVec 31)
    (bioOut bioDir bioMask : BitVec 8) (qwaitReq : BitVec 1) (qwaitMsk : BitVec 4)
    (instr : BitVec 32) (isComp : BitVec 1) (rdata mulRes : BitVec 32)
    (bioIn : BitVec 8) (cyc : BitVec 32) (h : instrOpcode instr = opcBranch) :
    let st := (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
    let m := coreV3ExecMirror st instr isComp rdata mulRes bioIn cyc
    let sp := tv0V3StepWithMul (coreStateToArch st) instr true (isComp == 1#1)
                rdata bioIn cyc mulRes
    coreStateToArch m.1 = sp.1 ∧ coreV3OutToMemOp m.2 = sp.2.1 ∧
    coreV3OutToMulReq m.2 = sp.2.2 ∧ m.2.nextPcFull = sp.1.pc := by
  dsimp only [coreV3ExecMirror, tv0V3StepWithMul, coreV3OutToMemOp, coreV3OutToMulReq]
  rw [h]
  have hHaltedF : (coreStateToArch
      (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())).halted = false := rfl
  have hPcEq : (coreStateToArch
      (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())).pc = pcHi ++ 0#1 := rfl
  simp only [hHaltedF, hPcEq, show (opcBranch == opcLui) = false from rfl,
    show (opcBranch == opcAuipc) = false from rfl, show (opcBranch == opcJal) = false from rfl,
    show (opcBranch == opcJalr) = false from rfl, show (opcBranch == opcBranch) = true from rfl,
    show (opcBranch == Spec.opcLoad) = false from rfl,
    show (opcBranch == Spec.opcStore) = false from rfl,
    show (opcBranch == opcOpImm) = false from rfl, show (opcBranch == opcOp) = false from rfl,
    show (opcBranch == Spec.opcMiscM) = false from rfl,
    Bool.true_and, Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  cases hf3 : isValidBranchF3 (instrFunct3 instr) <;>
    cases hr1 : Spec.isLegalReg (instrRs1 instr) <;>
    cases hr2 : Spec.isLegalReg (instrRs2 instr)
  all_goals try exact ⟨rfl, rfl, rfl, rfl⟩
  cases ht : (BranchOp.ofBv (instrFunct3 instr)).eval
      (Spec.readRegBio (coreStateToArch
        (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ()))
        bioIn cyc (instrRs1 instr))
      (Spec.readRegBio (coreStateToArch
        (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ()))
        bioIn cyc (instrRs2 instr)) <;>
    cases h0 : ((pcHi ++ 0#1 : BitVec 32) + immB instr).getLsbD 0
  · simp only [Bool.true_and, Bool.false_and, Bool.not_false, Bool.not_true, Bool.true_or,
      Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    exact ⟨noWb_mirror_eq regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk _
      (pcSeq_even pcHi isComp), rfl, rfl, trivial⟩
  · simp only [Bool.true_and, Bool.false_and, Bool.not_false, Bool.not_true, Bool.true_or,
      Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    exact ⟨noWb_mirror_eq regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk _
      (pcSeq_even pcHi isComp), rfl, rfl, trivial⟩
  · simp only [Bool.true_and, Bool.false_and, Bool.not_false, Bool.not_true, Bool.or_true,
      Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    exact ⟨noWb_mirror_eq regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk _ h0, rfl, rfl, trivial⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

private theorem refines_load (regs : QVec (BitVec 32) 15) (pcHi : BitVec 31)
    (bioOut bioDir bioMask : BitVec 8) (qwaitReq : BitVec 1) (qwaitMsk : BitVec 4)
    (instr : BitVec 32) (isComp : BitVec 1) (rdata mulRes : BitVec 32)
    (bioIn : BitVec 8) (cyc : BitVec 32) (h : instrOpcode instr = Spec.opcLoad) :
    let st := (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
    let m := coreV3ExecMirror st instr isComp rdata mulRes bioIn cyc
    let sp := tv0V3StepWithMul (coreStateToArch st) instr true (isComp == 1#1)
                rdata bioIn cyc mulRes
    coreStateToArch m.1 = sp.1 ∧ coreV3OutToMemOp m.2 = sp.2.1 ∧
    coreV3OutToMulReq m.2 = sp.2.2 ∧ m.2.nextPcFull = sp.1.pc := by
  dsimp only [coreV3ExecMirror, tv0V3StepWithMul, coreV3OutToMemOp, coreV3OutToMulReq]
  rw [h]
  simp only [show (Spec.opcLoad == opcLui) = false from rfl,
    show (Spec.opcLoad == opcAuipc) = false from rfl,
    show (Spec.opcLoad == opcJal) = false from rfl,
    show (Spec.opcLoad == opcJalr) = false from rfl,
    show (Spec.opcLoad == opcBranch) = false from rfl,
    show (Spec.opcLoad == Spec.opcLoad) = true from rfl,
    show (Spec.opcLoad == Spec.opcStore) = false from rfl,
    show (Spec.opcLoad == opcOpImm) = false from rfl, show (Spec.opcLoad == opcOp) = false from rfl,
    show (Spec.opcLoad == Spec.opcMiscM) = false from rfl,
    Bool.true_and, Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  cases hf3 : isValidLoadF3 (instrFunct3 instr) <;>
    cases hr1 : Spec.isLegalReg (instrRs1 instr) <;>
    cases hrd : Spec.isLegalReg (instrRd instr) <;>
    cases hal : memAligned (Spec.readRegBio (coreStateToArch
      (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ()))
      bioIn cyc (instrRs1 instr) + immI instr) (instrFunct3 instr)
  all_goals try exact ⟨rfl, rfl, rfl, rfl⟩
  simp only [Bool.true_and, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  exact ⟨writeRegBio_mirror_eq regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk _
    (pcSeq_even pcHi isComp) (instrRd instr) _, rfl, rfl, rfl⟩

private theorem refines_store (regs : QVec (BitVec 32) 15) (pcHi : BitVec 31)
    (bioOut bioDir bioMask : BitVec 8) (qwaitReq : BitVec 1) (qwaitMsk : BitVec 4)
    (instr : BitVec 32) (isComp : BitVec 1) (rdata mulRes : BitVec 32)
    (bioIn : BitVec 8) (cyc : BitVec 32) (h : instrOpcode instr = Spec.opcStore) :
    let st := (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
    let m := coreV3ExecMirror st instr isComp rdata mulRes bioIn cyc
    let sp := tv0V3StepWithMul (coreStateToArch st) instr true (isComp == 1#1)
                rdata bioIn cyc mulRes
    coreStateToArch m.1 = sp.1 ∧ coreV3OutToMemOp m.2 = sp.2.1 ∧
    coreV3OutToMulReq m.2 = sp.2.2 ∧ m.2.nextPcFull = sp.1.pc := by
  dsimp only [coreV3ExecMirror, tv0V3StepWithMul, coreV3OutToMemOp, coreV3OutToMulReq]
  rw [h]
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
    Bool.true_and, Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  cases hf3 : isValidStoreF3 (instrFunct3 instr) <;>
    cases hr1 : Spec.isLegalReg (instrRs1 instr) <;>
    cases hr2 : Spec.isLegalReg (instrRs2 instr) <;>
    cases hal : memAligned (Spec.readRegBio (coreStateToArch
      (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ()))
      bioIn cyc (instrRs1 instr) + immS instr) (instrFunct3 instr)
  all_goals try exact ⟨rfl, rfl, rfl, rfl⟩
  simp only [Bool.true_and, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  exact ⟨noWb_mirror_eq regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk _
    (pcSeq_even pcHi isComp), rfl, rfl, rfl⟩

private theorem refines_opImm (regs : QVec (BitVec 32) 15) (pcHi : BitVec 31)
    (bioOut bioDir bioMask : BitVec 8) (qwaitReq : BitVec 1) (qwaitMsk : BitVec 4)
    (instr : BitVec 32) (isComp : BitVec 1) (rdata mulRes : BitVec 32)
    (bioIn : BitVec 8) (cyc : BitVec 32) (h : instrOpcode instr = opcOpImm) :
    let st := (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
    let m := coreV3ExecMirror st instr isComp rdata mulRes bioIn cyc
    let sp := tv0V3StepWithMul (coreStateToArch st) instr true (isComp == 1#1)
                rdata bioIn cyc mulRes
    coreStateToArch m.1 = sp.1 ∧ coreV3OutToMemOp m.2 = sp.2.1 ∧
    coreV3OutToMulReq m.2 = sp.2.2 ∧ m.2.nextPcFull = sp.1.pc := by
  dsimp only [coreV3ExecMirror, tv0V3StepWithMul, coreV3OutToMemOp, coreV3OutToMulReq]
  rw [h]
  have hCode : (if instrFunct3 instr == 5#3 then (instrFunct7 instr).extractLsb' 5 1 else 0#1) =
      (if instrFunct3 instr == 5#3 && (instrFunct7 instr).getLsbD 5 then 1#1 else 0#1) := by
    cases (instrFunct3 instr == 5#3)
    · simp
    · simp [bitvec1_ext5_eq]
  rw [isZbbImm_mirror_eq]
  simp only [show (opcOpImm == opcLui) = false from rfl,
    show (opcOpImm == opcAuipc) = false from rfl, show (opcOpImm == opcJal) = false from rfl,
    show (opcOpImm == opcJalr) = false from rfl, show (opcOpImm == opcBranch) = false from rfl,
    show (opcOpImm == Spec.opcLoad) = false from rfl,
    show (opcOpImm == Spec.opcStore) = false from rfl,
    show (opcOpImm == opcOpImm) = true from rfl, show (opcOpImm == opcOp) = false from rfl,
    show (opcOpImm == Spec.opcMiscM) = false from rfl,
    Bool.true_and, Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  cases hr1 : Spec.isLegalReg (instrRs1 instr) <;>
    cases hrd : Spec.isLegalReg (instrRd instr) <;>
    cases hsh : (instrFunct3 instr == 1#3 || instrFunct3 instr == 5#3) <;>
    cases hok : ((instrFunct3 instr == 1#3 && instrFunct7 instr == 0#7) ||
                 (instrFunct3 instr == 5#3 &&
                   (instrFunct7 instr == 0#7 || instrFunct7 instr == 32#7))) <;>
    cases hz : isZbbImmOp (instrFunct3 instr) (instrFunct7 instr) (instrRs2 instr)
  all_goals try exact ⟨rfl, rfl, rfl, rfl⟩
  all_goals
    simp only [Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false,
      Bool.true_or, Bool.or_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    first
    | (rw [evalAluZbb_zbbImm_eq _ _ _ _ _ hz]
       exact ⟨writeRegBio_mirror_eq regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk _
         (pcSeq_even pcHi isComp) (instrRd instr) _, rfl, rfl, rfl⟩)
    | (rw [evalAluZbb_base, hCode]
       exact ⟨writeRegBio_mirror_eq regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk _
         (pcSeq_even pcHi isComp) (instrRd instr) _, rfl, rfl, rfl⟩)

private theorem refines_op (regs : QVec (BitVec 32) 15) (pcHi : BitVec 31)
    (bioOut bioDir bioMask : BitVec 8) (qwaitReq : BitVec 1) (qwaitMsk : BitVec 4)
    (instr : BitVec 32) (isComp : BitVec 1) (rdata mulRes : BitVec 32)
    (bioIn : BitVec 8) (cyc : BitVec 32) (h : instrOpcode instr = opcOp) :
    let st := (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
    let m := coreV3ExecMirror st instr isComp rdata mulRes bioIn cyc
    let sp := tv0V3StepWithMul (coreStateToArch st) instr true (isComp == 1#1)
                rdata bioIn cyc mulRes
    coreStateToArch m.1 = sp.1 ∧ coreV3OutToMemOp m.2 = sp.2.1 ∧
    coreV3OutToMulReq m.2 = sp.2.2 ∧ m.2.nextPcFull = sp.1.pc := by
  dsimp only [coreV3ExecMirror, tv0V3StepWithMul, coreV3OutToMemOp, coreV3OutToMulReq]
  rw [h, isZbbReg_mirror_eq]
  have hMulEq : (instrFunct7 instr == 1#7 &&
      (instrFunct3 instr == 0#3 || instrFunct3 instr == 1#3 ||
       instrFunct3 instr == 2#3 || instrFunct3 instr == 3#3)) =
      isRv32mMulOp (instrFunct3 instr) (instrFunct7 instr) := rfl
  rw [hMulEq]
  simp only [bitvec1_ext5_eq, show (opcOp == opcLui) = false from rfl,
    show (opcOp == opcAuipc) = false from rfl, show (opcOp == opcJal) = false from rfl,
    show (opcOp == opcJalr) = false from rfl, show (opcOp == opcBranch) = false from rfl,
    show (opcOp == Spec.opcLoad) = false from rfl, show (opcOp == Spec.opcStore) = false from rfl,
    show (opcOp == opcOpImm) = false from rfl, show (opcOp == opcOp) = true from rfl,
    show (opcOp == Spec.opcMiscM) = false from rfl,
    Bool.true_and, Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  cases hr1 : Spec.isLegalReg (instrRs1 instr) <;>
    cases hr2 : Spec.isLegalReg (instrRs2 instr) <;>
    cases hrd : Spec.isLegalReg (instrRd instr) <;>
    cases hf7 : (instrFunct7 instr == 0#7 ||
      (instrFunct7 instr == 32#7 && (instrFunct3 instr == 0#3 || instrFunct3 instr == 5#3))) <;>
    cases hz : isZbbRegOp (instrFunct3 instr) (instrFunct7 instr) <;>
    cases hm : isRv32mMulOp (instrFunct3 instr) (instrFunct7 instr)
  all_goals try exact ⟨rfl, rfl, rfl, rfl⟩
  all_goals
    simp only [Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false,
      Bool.true_or, Bool.or_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    first
    | exact ⟨writeRegBio_mirror_eq regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk _
        (pcSeq_even pcHi isComp) (instrRd instr) mulRes, rfl, rfl, rfl⟩
    | (rw [evalAluZbb_zbbReg_eq _ _ _ _ hz]
       exact ⟨writeRegBio_mirror_eq regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk _
         (pcSeq_even pcHi isComp) (instrRd instr) _, rfl, rfl, rfl⟩)
    | (rw [evalAluZbb_base]
       exact ⟨writeRegBio_mirror_eq regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk _
         (pcSeq_even pcHi isComp) (instrRd instr) _, rfl, rfl, rfl⟩)

private theorem refines_fence (regs : QVec (BitVec 32) 15) (pcHi : BitVec 31)
    (bioOut bioDir bioMask : BitVec 8) (qwaitReq : BitVec 1) (qwaitMsk : BitVec 4)
    (instr : BitVec 32) (isComp : BitVec 1) (rdata mulRes : BitVec 32)
    (bioIn : BitVec 8) (cyc : BitVec 32) (h : instrOpcode instr = Spec.opcMiscM) :
    let st := (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
    let m := coreV3ExecMirror st instr isComp rdata mulRes bioIn cyc
    let sp := tv0V3StepWithMul (coreStateToArch st) instr true (isComp == 1#1)
                rdata bioIn cyc mulRes
    coreStateToArch m.1 = sp.1 ∧ coreV3OutToMemOp m.2 = sp.2.1 ∧
    coreV3OutToMulReq m.2 = sp.2.2 ∧ m.2.nextPcFull = sp.1.pc := by
  dsimp only [coreV3ExecMirror, tv0V3StepWithMul, coreV3OutToMemOp, coreV3OutToMulReq]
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
    Bool.true_and, Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  cases hf3 : (instrFunct3 instr == 0#3)
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨noWb_mirror_eq regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk _
      (pcSeq_even pcHi isComp), rfl, rfl, rfl⟩

/-- Master functional mirror refinement (`coreV3ExecMirror_refines_spec`, `<= std3`). -/
theorem coreV3ExecMirror_refines_spec
    (regs : QVec (BitVec 32) 15) (pcHi : BitVec 31)
    (bioOut bioDir bioMask : BitVec 8) (qwaitReq : BitVec 1) (qwaitMsk : BitVec 4)
    (instr : BitVec 32) (isComp : BitVec 1) (rdata mulRes : BitVec 32)
    (bioIn : BitVec 8) (cyc : BitVec 32) :
    let st : tv0CoreStateTy.interp :=
      (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
    let m := coreV3ExecMirror st instr isComp rdata mulRes bioIn cyc
    let sp := tv0V3StepWithMul (coreStateToArch st) instr true (isComp == 1#1)
                rdata bioIn cyc mulRes
    coreStateToArch m.1 = sp.1 ∧ coreV3OutToMemOp m.2 = sp.2.1 ∧
    coreV3OutToMulReq m.2 = sp.2.2 ∧ m.2.nextPcFull = sp.1.pc := by
  rcases opc_disjoint_cases (instrOpcode instr) with
    h | h | h | h | h | h | h | h | h | h | ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  · exact refines_lui regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk instr isComp rdata mulRes
      bioIn cyc h
  · exact refines_auipc regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk instr isComp rdata mulRes
      bioIn cyc h
  · exact refines_jal regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk instr isComp rdata mulRes
      bioIn cyc h
  · exact refines_jalr regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk instr isComp rdata mulRes
      bioIn cyc h
  · exact refines_branch regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk instr isComp rdata mulRes
      bioIn cyc h
  · exact refines_load regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk instr isComp rdata mulRes
      bioIn cyc h
  · exact refines_store regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk instr isComp rdata mulRes
      bioIn cyc h
  · exact refines_opImm regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk instr isComp rdata mulRes
      bioIn cyc h
  · exact refines_op regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk instr isComp rdata mulRes
      bioIn cyc h
  · exact refines_fence regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk instr isComp rdata mulRes
      bioIn cyc h
  · dsimp only [coreV3ExecMirror, tv0V3StepWithMul, coreV3OutToMemOp, coreV3OutToMulReq]
    simp only [beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3,
      beq_false_of_ne h4, beq_false_of_ne h5, beq_false_of_ne h6, beq_false_of_ne h7,
      beq_false_of_ne h8, beq_false_of_ne h9, beq_false_of_ne h10,
      Bool.false_and, Bool.or_false, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## 4. Exact Bridge from Synthesizable `qTv0CoreV3.interp` to `SpecV3` (`<= std3`) -/

private theorem bv1_ofBool_and (a b : Bool) :
    (BitVec.ofBool a &&& BitVec.ofBool b) = BitVec.ofBool (a && b) := by
  cases a <;> cases b <;> rfl

private theorem bv1_ofBool_or (a b : Bool) :
    (BitVec.ofBool a ||| BitVec.ofBool b) = BitVec.ofBool (a || b) := by
  cases a <;> cases b <;> rfl

private theorem bv1_ofBool_isZero (a : Bool) :
    BitVec.ofBool (BitVec.ofBool a == 0#1) = BitVec.ofBool (!a) := by
  cases a <;> rfl

private theorem bv1_ofBool_bne_zero (a : Bool) :
    (BitVec.ofBool a != 0#1) = a := by
  cases a <;> rfl

private theorem bv1_zero_and (x : BitVec 1) : (0#1 &&& x) = 0#1 := by
  revert x; decide

private theorem bv1_one_and (x : BitVec 1) : (1#1 &&& x) = x := by
  revert x; decide

private theorem bv1_one_eq_zero : (1#1 == 0#1) = false := by decide
private theorem bv1_zero_eq_zero : (0#1 == 0#1) = true := by decide

private theorem bv1_true_and (x : BitVec 1) : (BitVec.ofBool true &&& x) = x := by
  revert x; decide

private theorem bv1_false_or_zero :
    ((BitVec.ofBool false ||| 0#1 : BitVec 1) != 0#1) = false := by
  decide

private theorem bv1_eq_ofBool (x : BitVec 1) : x = BitVec.ofBool (x != 0#1) := by
  revert x; decide

private theorem bv32_bit0_isZero (x : BitVec 32) :
    (x.extractLsb' 0 1 == 0#1) = !(x.getLsbD 0) := by
  have h : x.extractLsb' 0 1 = BitVec.ofBool (x.getLsbD 0) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp
  rw [h]; cases x.getLsbD 0 <;> rfl

private theorem bv5_bit4_isZero (r : BitVec 5) :
    (r.extractLsb' 4 1 == 0#1) = decide (r.toNat < 16) := by
  revert r; decide

private theorem bv_cast_eq {n : Nat} {h : n = n} (x : BitVec n) : x.cast h = x := rfl

private theorem bv_append_assoc {a b c : Nat} (x : BitVec a) (y : BitVec b) (z : BitVec c) :
    ((x ++ (y ++ z)).cast (by omega) : BitVec (a + b + c)) = (x ++ y) ++ z := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append]
  by_cases h1 : i < c
  · simp [h1, show i < b + c by omega]
  · by_cases h2 : i < b + c
    · simp [h1, h2, show i - c < b by omega]
    · simp only [h1, h2, show ¬(i - c < b) by omega, ↓reduceIte]
      congr 1; omega

private theorem bv_append_assoc_toNat {a b c : Nat} (x : BitVec a) (y : BitVec b) (z : BitVec c) :
    (x ++ (y ++ z)).toNat = ((x ++ y) ++ z).toNat := by
  have h := congrArg BitVec.toNat (bv_append_assoc x y z)
  simpa [BitVec.toNat_cast] using h

private theorem immB_eq_quartz (instr : BitVec 32) :
    BitVec.signExtend 32
      (instr.extractLsb' 31 1 ++
        (instr.extractLsb' 7 1 ++
          (instr.extractLsb' 25 6 ++
            (instr.extractLsb' 8 4 ++ 0#1)))) =
      immB instr := by
  dsimp only [immB]
  apply congrArg (BitVec.signExtend (w := 13) 32)
  apply BitVec.eq_of_toNat_eq
  rw [bv_append_assoc_toNat, bv_append_assoc_toNat, bv_append_assoc_toNat]

private theorem immJ_eq_quartz (instr : BitVec 32) :
    BitVec.signExtend 32
      (instr.extractLsb' 31 1 ++
        (instr.extractLsb' 12 8 ++
          (instr.extractLsb' 20 1 ++
            (instr.extractLsb' 21 10 ++ 0#1)))) =
      immJ instr := by
  dsimp only [immJ]
  apply congrArg (BitVec.signExtend (w := 21) 32)
  apply BitVec.eq_of_toNat_eq
  rw [bv_append_assoc_toNat, bv_append_assoc_toNat, bv_append_assoc_toNat]

private theorem memAlOk_eq_spec (memAddr : BitVec 32) (f3 : BitVec 3) :
    (if (f3 == 0#3 || f3 == 4#3) = true then 1#1
     else if (f3 == 1#3 || f3 == 5#3) = true then
       BitVec.ofBool ((memAddr.extractLsb' 0 2).extractLsb' 0 1 == 0#1)
     else if (f3 == 2#3) = true then
       BitVec.ofBool (memAddr.extractLsb' 0 2 == 0#2)
     else 0#1) =
    BitVec.ofBool (Spec.memAligned memAddr f3) := by
  dsimp only [Spec.memAligned]
  generalize memAddr.extractLsb' 0 2 = mo
  revert f3 mo; decide

private theorem qIsLegalReg_expr_eq_spec
    (er : QExpr QType.interp QType.interpFn (.bits 5)) :
    (qIsLegalReg er).interp = BitVec.ofBool (Spec.isLegalReg er.interp) :=
  qIsLegalReg_eq_spec er.interp

private theorem qReadRegBio_expr_eq_spec
    (eRegs : QExpr QType.interp QType.interpFn (.array (.bits 32) 15))
    (eBioOut eBioDir eBioMask eBioIn : QExpr QType.interp QType.interpFn (.bits 8))
    (eCyc : QExpr QType.interp QType.interpFn (.bits 32))
    (eR : QExpr QType.interp QType.interpFn (.bits 5))
    (pcHi : BitVec 31) (halted : BitVec 1) (qwaitReq : BitVec 1) (qwaitMsk : BitVec 4) :
    (qReadRegBio eRegs eBioOut eBioDir eBioMask eBioIn eCyc eR).interp =
      Spec.readRegBio
        (coreStateToArch
          (eRegs.interp, pcHi, halted, eBioOut.interp, eBioDir.interp, eBioMask.interp,
           qwaitReq, qwaitMsk, ()))
        eBioIn.interp eCyc.interp eR.interp :=
  qReadRegBio_eq_spec
    (eRegs.interp, pcHi, halted, eBioOut.interp, eBioDir.interp, eBioMask.interp,
     qwaitReq, qwaitMsk, ())
    eBioIn.interp eCyc.interp eR.interp

private theorem qExtractLoadData_expr_eq_spec
    (eRdata : QExpr QType.interp QType.interpFn (.bits 32))
    (eOff : QExpr QType.interp QType.interpFn (.bits 2))
    (eF3 : QExpr QType.interp QType.interpFn (.bits 3)) :
    (qExtractLoadData eRdata eOff eF3).interp =
      Spec.extractLoadData eRdata.interp eOff.interp eF3.interp :=
  qExtractLoadData_eq_spec eRdata.interp eOff.interp eF3.interp

private theorem qAlignStoreData_expr_eq_spec
    (eWval : QExpr QType.interp QType.interpFn (.bits 32))
    (eOff : QExpr QType.interp QType.interpFn (.bits 2))
    (eF3 : QExpr QType.interp QType.interpFn (.bits 3)) :
    (qAlignStoreData eWval eOff eF3).interp =
      Spec.alignStoreData eWval.interp eOff.interp eF3.interp :=
  qAlignStoreData_eq_spec eWval.interp eOff.interp eF3.interp

private theorem rv32iBranchBody_expr_eq_ofBool
    (eF3 : QExpr QType.interp QType.interpFn (.bits 3))
    (eV1 eV2 : QExpr QType.interp QType.interpFn (.bits 32)) :
    (rv32iBranchBody eF3 eV1 eV2).interp =
    BitVec.ofBool ((BranchOp.ofBv eF3.interp).eval eV1.interp eV2.interp) := by
  have h := rv32iBranchFns_equiv_ofBv eF3.interp eV1.interp eV2.interp
  dsimp only [rv32iBranchFns, QFns.interp, mkBranchIn, QPath.get, QType.structGetAt,
    QExpr.interp] at h
  rw [bv1_eq_ofBool ((rv32iBranchBody eF3 eV1 eV2).interp)]
  exact congrArg BitVec.ofBool h

/-- Exact equality between synthesizable Quartz `qTv0CoreV3.interp` and `coreV3ExecMirror` on every
active, unhalted, valid-instruction cycle (`<= std3`). -/
theorem qTv0CoreV3_interp_eq_mirror (st : tv0CoreStateTy.interp) (inp : Tv0CoreV3In)
    (hRst : inp.rstN = 1#1) (hEn : inp.en = 1#1)
    (hHalt : st.2.2.1 = 0#1) (hVal : inp.instrValid = 1#1) :
    let res := qTv0CoreV3.interp (st, inp.toQ)
    (res.1, Tv0CoreV3Out.ofQ res.2) =
      coreV3ExecMirror st inp.instr inp.isComp inp.rdata inp.mulResult inp.bioIn inp.cycleCnt := by
  rcases st with ⟨regs, pcHi, halted, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ⟨⟩⟩
  rcases inp with ⟨rn, en, instr, iv, ic, rdata, mulRes, bioIn, cyc⟩
  dsimp only at hRst hEn hHalt hVal ⊢
  subst hRst; subst hEn; subst hHalt; subst hVal
  dsimp only [qTv0CoreV3, QFns.interp, qTv0CoreV3Body, Tv0CoreV3In.toQ, Tv0CoreV3Out.ofQ,
    tv0CoreStateTy, Tv0CoreV3Out.qtype, QType.default, QType.defaultStruct,
    QExpr.btrue, QExpr.bfalse, QEExpr.interp, QExpr.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QUnop.interp, QBinop.interp]
  simp only [bv1_one_eq_zero, bv1_zero_eq_zero, bv1_true_and, bv1_false_or_zero,
    Bool.false_eq_true, ↓reduceIte, bv_cast_eq,
    qReadRegBio_expr_eq_spec _ _ _ _ _ _ _ pcHi 0#1 qwaitReq qwaitMsk,
    qIsLegalReg_expr_eq_spec, qExtractLoadData_expr_eq_spec, qAlignStoreData_expr_eq_spec,
    qRv32ZbbAluBody_eq_spec, rv32iBranchBody_expr_eq_ofBool,
    QExpr.interp, QPath.get, QType.structGetAt,
    memAlOk_eq_spec,
    bv1_one_and, bv1_ofBool_and, bv1_ofBool_or,
    bv1_ofBool_isZero, bv1_ofBool_bne_zero,
    bv32_bit0_isZero, bv5_bit4_isZero]
  have hic : (ic != 0#1) = (ic == 1#1) := by revert ic; decide
  simp only [hic]
  rw [immB_eq_quartz, immJ_eq_quartz]
  dsimp only [coreV3ExecMirror, instrOpcode, instrRd, instrFunct3, instrRs1, instrRs2, instrFunct7,
    immI, immS, immU, opcLui, opcAuipc, opcJal, opcJalr, opcBranch, Spec.opcLoad, Spec.opcStore,
    opcOpImm, opcOp, Spec.opcMiscM, isValidBranchF3, isValidLoadF3, isValidStoreF3]
  apply Prod.ext
  · dsimp only
    simp only [Bool.or_assoc, Bool.and_assoc]
    rfl
  · dsimp only
    simp only [Bool.or_assoc, Bool.and_assoc]
    rfl

/-- **Master Theorem T1 (Core v3):** Direct end-to-end ISA refinement of synthesizable Quartz
`qTv0CoreV3.interp` against `SpecV3.tv0V3StepWithMul` across ALL RV32E + `Zbb` + `RV32M` +
`BIO-Light` + `HALT`, including exact `nextPcFull = s'.pc` (`<= std3`). -/
theorem qTv0CoreV3_refines_spec (st : tv0CoreStateTy.interp) (inp : Tv0CoreV3In)
    (hRst : inp.rstN = 1#1) (hEn : inp.en = 1#1)
    (hHalt : st.2.2.1 = 0#1) (hVal : inp.instrValid = 1#1) :
    let res := qTv0CoreV3.interp (st, inp.toQ)
    let out := Tv0CoreV3Out.ofQ res.2
    let (s', m', mreq') :=
      tv0V3StepWithMul (coreStateToArch st) inp.instr true (inp.isComp == 1#1)
        inp.rdata inp.bioIn inp.cycleCnt inp.mulResult
    coreStateToArch res.1 = s' ∧
    coreV3OutToMemOp out = m' ∧
    coreV3OutToMulReq out = mreq' ∧
    out.nextPcFull = s'.pc := by
  have hEq := qTv0CoreV3_interp_eq_mirror st inp hRst hEn hHalt hVal
  rcases st with ⟨regs, pcHi, halted, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ⟨⟩⟩
  dsimp only at hHalt hEq ⊢
  subst hHalt
  have hRef := coreV3ExecMirror_refines_spec regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk
    inp.instr inp.isComp inp.rdata inp.mulResult inp.bioIn inp.cycleCnt
  dsimp only at hEq hRef ⊢
  have h1 : (qTv0CoreV3.interp ((regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ()),
      inp.toQ)).1 =
      (coreV3ExecMirror (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
        inp.instr inp.isComp inp.rdata inp.mulResult inp.bioIn inp.cycleCnt).1 :=
    congrArg Prod.fst hEq
  have h2 : Tv0CoreV3Out.ofQ (qTv0CoreV3.interp
      ((regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ()), inp.toQ)).2 =
      (coreV3ExecMirror (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
        inp.instr inp.isComp inp.rdata inp.mulResult inp.bioIn inp.cycleCnt).2 :=
    congrArg Prod.snd hEq
  rw [h1, h2]
  exact hRef

/-- Closed-spec corollary: when `inp.mulResult` equals the exact `RV32M` product `rvMulEval`,
`qTv0CoreV3.interp` directly refines `SpecV3.tv0V3Step` (`<= std3`). -/
theorem qTv0CoreV3_refines_spec_mul (st : tv0CoreStateTy.interp) (inp : Tv0CoreV3In)
    (hRst : inp.rstN = 1#1) (hEn : inp.en = 1#1)
    (hHalt : st.2.2.1 = 0#1) (hVal : inp.instrValid = 1#1)
    (hMul : inp.mulResult = rvMulEval ((instrFunct3 inp.instr).extractLsb' 0 2)
      (Spec.readRegBio (coreStateToArch st) inp.bioIn inp.cycleCnt (instrRs1 inp.instr))
      (Spec.readRegBio (coreStateToArch st) inp.bioIn inp.cycleCnt (instrRs2 inp.instr))) :
    let res := qTv0CoreV3.interp (st, inp.toQ)
    let out := Tv0CoreV3Out.ofQ res.2
    let (s', m', isMul') :=
      tv0V3Step (coreStateToArch st) inp.instr true (inp.isComp == 1#1)
        inp.rdata inp.bioIn inp.cycleCnt
    coreStateToArch res.1 = s' ∧
    coreV3OutToMemOp out = m' ∧
    (out.mulReq == 1#1) = isMul' ∧
    out.nextPcFull = s'.pc := by
  have h := qTv0CoreV3_refines_spec st inp hRst hEn hHalt hVal
  dsimp only [tv0V3Step] at h ⊢
  rw [← hMul]
  exact ⟨h.1, h.2.1, congrArg Tv0MulReq.req h.2.2.1, h.2.2.2⟩

/-- Invalid instructions (`rstN = 1`, `en = 1`, `halted = 0`, `instrValid = 0`) enter sticky
`HALT` with zero memory activity and zero multiply request (`<= std3`). -/
theorem qTv0CoreV3_invalid_halts (st : tv0CoreStateTy.interp) (inp : Tv0CoreV3In)
    (hRst : inp.rstN = 1#1) (hEn : inp.en = 1#1)
    (hHalt : st.2.2.1 = 0#1) (hInv : inp.instrValid = 0#1) :
    let res := qTv0CoreV3.interp (st, inp.toQ)
    let out := Tv0CoreV3Out.ofQ res.2
    res.1 = (st.1, st.2.1, 1#1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1,
              0#1, st.2.2.2.2.2.2.2.1, ()) ∧
    coreV3OutToMemOp out = {} ∧
    coreV3OutToMulReq out = {} := by
  rcases st with ⟨regs, pcHi, halted, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ⟨⟩⟩
  rcases inp with ⟨rn, en, instr, iv, ic, rdata, mulRes, bioIn, cyc⟩
  dsimp only at hRst hEn hHalt hInv ⊢
  subst hRst; subst hEn; subst hHalt; subst hInv
  have h01 : ∀ x : BitVec 1, ((1#1 &&& (1#1 &&& 0#1)) &&& x) = 0#1 := by decide
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [qTv0CoreV3, QFns.interp, qTv0CoreV3Body, Tv0CoreV3In.toQ,
      QEExpr.interp, QExpr.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QUnop.interp, QBinop.interp]
    simp only [bv1_zero_and]
    rfl
  · have hOut : ∀ (a b : BitVec 1) (addr wd : BitVec 32) (ws : BitVec 4) (f3 : BitVec 3),
        let oL := (1#1 &&& (1#1 &&& 0#1)) &&& a
        let oS := (1#1 &&& (1#1 &&& 0#1)) &&& b
        ( { isLoad := oL == 1#1
          , isStore := oS == 1#1
          , addr := if ((oL ||| oS) != 0#1) = true then addr else 0#32
          , wdata := if (oS != 0#1) = true then wd else 0#32
          , wstrb := if (oS != 0#1) = true then ws else 0#4
          , funct3 := if ((oL ||| oS) != 0#1) = true then f3 else 0#3 } : Tv0MemOp) = {} := by
      intro a b addr wd ws f3
      simp only [h01]; rfl
    exact hOut _ _ _ _ _ _
  · have hMOut : ∀ (a : BitVec 1) (f3 : BitVec 2) (oa ob : BitVec 32),
        let oM := (1#1 &&& (1#1 &&& 0#1)) &&& a
        ( { req := oM == 1#1
          , f3 := if (oM != 0#1) = true then f3 else 0#2
          , opA := if (oM != 0#1) = true then oa else 0#32
          , opB := if (oM != 0#1) = true then ob else 0#32 } : Tv0MulReq) = {} := by
      intro a f3 oa ob
      simp only [h01]; rfl
    exact hMOut _ _ _ _

/-- Halted states (`rstN = 1`, `halted = 1`) emit empty memory op `{}` and empty multiply request
`{}` (`<= std3`). -/
theorem qTv0CoreV3_halted_empty (st : tv0CoreStateTy.interp) (inp : Tv0CoreV3In)
    (hRst : inp.rstN = 1#1) (hHalt : st.2.2.1 = 1#1) :
    let out := Tv0CoreV3Out.ofQ (qTv0CoreV3.interp (st, inp.toQ)).2
    coreV3OutToMemOp out = {} ∧ coreV3OutToMulReq out = {} := by
  rcases st with ⟨regs, pcHi, halted, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ⟨⟩⟩
  rcases inp with ⟨rn, en, instr, iv, ic, rdata, mulRes, bioIn, cyc⟩
  dsimp only at hRst hHalt ⊢
  subst hRst; subst hHalt
  have hZ : ∀ x y : BitVec 1, ((1#1 &&& (0#1 &&& x)) &&& y) = 0#1 := by
    intro x y; revert x y; decide
  refine ⟨?_, ?_⟩
  · have hOut : ∀ (iv' a b : BitVec 1) (addr wd : BitVec 32) (ws : BitVec 4) (f3 : BitVec 3),
        let oL := (1#1 &&& (0#1 &&& iv')) &&& a
        let oS := (1#1 &&& (0#1 &&& iv')) &&& b
        ( { isLoad := oL == 1#1
          , isStore := oS == 1#1
          , addr := if ((oL ||| oS) != 0#1) = true then addr else 0#32
          , wdata := if (oS != 0#1) = true then wd else 0#32
          , wstrb := if (oS != 0#1) = true then ws else 0#4
          , funct3 := if ((oL ||| oS) != 0#1) = true then f3 else 0#3 } : Tv0MemOp) = {} := by
      intro iv' a b addr wd ws f3
      simp only [hZ]; rfl
    exact hOut _ _ _ _ _ _ _
  · have hMOut : ∀ (iv' a : BitVec 1) (f3 : BitVec 2) (oa ob : BitVec 32),
        let oM := (1#1 &&& (0#1 &&& iv')) &&& a
        ( { req := oM == 1#1
          , f3 := if (oM != 0#1) = true then f3 else 0#2
          , opA := if (oM != 0#1) = true then oa else 0#32
          , opB := if (oM != 0#1) = true then ob else 0#32 } : Tv0MulReq) = {} := by
      intro iv' a f3 oa ob
      simp only [hZ]; rfl
    exact hMOut _ _ _ _ _

/-- **Hardware-Level T6 Constant-Time Noninterference (`qTv0CoreV3_ct_noninterference`):**
For ALL active RV32E ALU + `Zbb` + `MUL`/`MULH`/`MULHSU`/`MULHU` + `LUI`/`AUIPC`/`FENCE`
instructions writing to GPRs (`x0..x15`), two hardware core states differing arbitrarily in secret
registers `x1..x15` and `mulResult` produce **bit-identical** next PC, halt flag, BIO state,
memory bus pins, `mulReq`, `mulF3`, and `nextPcFull`. -/
theorem qTv0CoreV3_ct_noninterference
    (st1 st2 : tv0CoreStateTy.interp) (inp1 inp2 : Tv0CoreV3In)
    (hRst1 : inp1.rstN = 1#1) (hEn1 : inp1.en = 1#1)
    (hHalt1 : st1.2.2.1 = 0#1) (hVal1 : inp1.instrValid = 1#1)
    (hRst2 : inp2.rstN = 1#1) (hEn2 : inp2.en = 1#1)
    (hHalt2 : st2.2.2.1 = 0#1) (hVal2 : inp2.instrValid = 1#1)
    (hInstr : inp1.instr = inp2.instr) (hComp : inp1.isComp = inp2.isComp)
    (hRdata : inp1.rdata = inp2.rdata) (hBioIn : inp1.bioIn = inp2.bioIn)
    (hCyc : inp1.cycleCnt = inp2.cycleCnt)
    (hPc : (coreStateToArch st1).pc = (coreStateToArch st2).pc)
    (hBioOut : (coreStateToArch st1).bioOut = (coreStateToArch st2).bioOut)
    (hBioDir : (coreStateToArch st1).bioDir = (coreStateToArch st2).bioDir)
    (hBioMask : (coreStateToArch st1).bioMask = (coreStateToArch st2).bioMask)
    (hQwReq : (coreStateToArch st1).qwaitReq = (coreStateToArch st2).qwaitReq)
    (hQwMsk : (coreStateToArch st1).qwaitMsk = (coreStateToArch st2).qwaitMsk)
    (hOpc : instrOpcode inp1.instr = opcLui ∨ instrOpcode inp1.instr = opcAuipc ∨
            instrOpcode inp1.instr = opcOpImm ∨ instrOpcode inp1.instr = opcOp ∨
            instrOpcode inp1.instr = opcMiscM)
    (hRdGpr : isGprIdx (instrRd inp1.instr) = true) :
    let r1 := qTv0CoreV3.interp (st1, inp1.toQ)
    let r2 := qTv0CoreV3.interp (st2, inp2.toQ)
    let o1 := Tv0CoreV3Out.ofQ r1.2
    let o2 := Tv0CoreV3Out.ofQ r2.2
    (coreStateToArch r1.1).pc = (coreStateToArch r2.1).pc ∧
    (coreStateToArch r1.1).halted = (coreStateToArch r2.1).halted ∧
    (coreStateToArch r1.1).bioOut = (coreStateToArch r2.1).bioOut ∧
    (coreStateToArch r1.1).bioDir = (coreStateToArch r2.1).bioDir ∧
    (coreStateToArch r1.1).bioMask = (coreStateToArch r2.1).bioMask ∧
    (coreStateToArch r1.1).qwaitReq = (coreStateToArch r2.1).qwaitReq ∧
    (coreStateToArch r1.1).qwaitMsk = (coreStateToArch r2.1).qwaitMsk ∧
    coreV3OutToMemOp o1 = coreV3OutToMemOp o2 ∧
    (coreV3OutToMulReq o1).req = (coreV3OutToMulReq o2).req ∧
    (coreV3OutToMulReq o1).f3 = (coreV3OutToMulReq o2).f3 ∧
    o1.nextPcFull = o2.nextPcFull := by
  have h1 := qTv0CoreV3_refines_spec st1 inp1 hRst1 hEn1 hHalt1 hVal1
  have h2 := qTv0CoreV3_refines_spec st2 inp2 hRst2 hEn2 hHalt2 hVal2
  have hHaltEq : (coreStateToArch st1).halted = (coreStateToArch st2).halted := by
    rcases st1 with ⟨_, _, hlt1, _, _, _, _, _, ⟨⟩⟩
    rcases st2 with ⟨_, _, hlt2, _, _, _, _, _, ⟨⟩⟩
    dsimp only at hHalt1 hHalt2; subst hHalt1; subst hHalt2; rfl
  have hCt := tv0V3StepWithMul_ct_noninterference (coreStateToArch st1) (coreStateToArch st2)
    inp1.instr true (inp1.isComp == 1#1) inp1.rdata inp1.bioIn inp1.cycleCnt
    inp1.mulResult inp2.mulResult
    hPc hHaltEq hBioOut hBioDir hBioMask hQwReq hQwMsk hOpc hRdGpr
  dsimp only at h1 h2 hCt ⊢
  rw [← hInstr, ← hComp, ← hRdata, ← hBioIn, ← hCyc] at h2
  rw [h1.1, h2.1, h1.2.1, h2.2.1, h1.2.2.1, h2.2.2.1, h1.2.2.2, h2.2.2.2]
  exact ⟨hCt.1, hCt.2.1, hCt.2.2.1, hCt.2.2.2.1, hCt.2.2.2.2.1, hCt.2.2.2.2.2.1,
    hCt.2.2.2.2.2.2.1, hCt.2.2.2.2.2.2.2.1, hCt.2.2.2.2.2.2.2.2.1,
    hCt.2.2.2.2.2.2.2.2.2, hCt.1⟩

#assert_std3 coreV3ExecMirror_refines_spec
#assert_std3 qTv0CoreV3_interp_eq_mirror
#assert_std3 qTv0CoreV3_refines_spec
#assert_std3 qTv0CoreV3_refines_spec_mul
#assert_std3 qTv0CoreV3_invalid_halts
#assert_std3 qTv0CoreV3_halted_empty
#assert_std3 qTv0CoreV3_ct_noninterference

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.CoreV3Refinement
