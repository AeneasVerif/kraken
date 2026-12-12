/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Spec
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Core
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Exact ISA Refinement & Digital Leakage Contract for `qTv0Core`
(`LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.CoreRefinement`)

Proves purely `<= std3` (`0` `sorry`, `0` warnings, `#assert_std3`):
1. **`coreExecMirror_refines_spec` (T1 Core):**
   Exact cycle-by-cycle ISA refinement across all 10 RV32E opcode families (`LUI`, `AUIPC`,
   `JAL`, `JALR`, `BRANCH`, `LOAD`, `STORE`, `OP-IMM`, `OP`, `FENCE`), all `6` single-cycle
   `BIO-Light` registers (`x20..x25`), and all fail-closed `HALT` trap conditions.
2. **`tv0Step_alu_ct_noninterference` (T6 Core, Fable F7):**
   Cycle-accurate digital constant-time noninterference proving that for all register-data-only
   instructions (`LUI`, `AUIPC`, `OP-IMM`, `OP`, `FENCE`) writing to GPRs (`x0..x15`), secret
   register contents `x1..x15` have zero effect on `nextPc`, `halted`, `qwaitReq`, `bioOut`,
   `bioDir`, `bioMask`, `qwaitMsk`, or any memory bus pin.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.CoreRefinement

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
open LeanQbe.T.Examples.Quartz.Examples.Rv32iAlu
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Spec
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Core

@[expose] public section

/-! ## 1. Pure Functional Mirror of `qTv0Core` -/

/-- Pure Lean functional mirror of `qTv0Core.interp` when `rstN = 1#1`, `en = 1#1`,
`halted = 0#1`, and `instrValid = 1#1`, using `Spec` primitives for ALU/branch/reg/mem. -/
noncomputable def coreExecMirror (st : tv0CoreStateTy.interp) (instr : BitVec 32)
    (isComp : BitVec 1) (rdata : BitVec 32) (bioIn : BitVec 8) (cyc : BitVec 32) :
    tv0CoreStateTy.interp × Tv0CoreOut :=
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
  let aluBit3 : BitVec 1 :=
    if isOp then f7.extractLsb' 5 1
    else if isOpImm && f3 == 5#3 then f7.extractLsb' 5 1
    else 0#1
  let aluCode : BitVec 4 := aluBit3 ++ f3
  let aluOpB := if isOpImm then immI instr else v2
  let aluRes := (AluOp.ofBv aluCode).eval v1 aluOpB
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
  let okOpImm  := isOpImm && rs1Ok && rdOk && (!isImmShift || immShiftOk)
  let okOp     := isOp && rs1Ok && rs2Ok && rdOk && opF7Ok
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
  let out : Tv0CoreOut :=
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
    , qwaitMsk   := qwaitMsk }
  (stNext, out)

/-! ## 2. BitVec Algebra & Register-Write Refinement Lemmas (`<= std3`) -/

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

private theorem bitvec1_ext5_eq (f7 : BitVec 7) :
    (f7.extractLsb' 5 1) = (if f7.getLsbD 5 then 1#1 else 0#1) := by
  revert f7; decide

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

/-! ## 3. Per-Opcode Core Refinement Lemmas (`<= std3`) -/

private theorem refines_lui (regs : QVec (BitVec 32) 15) (pcHi : BitVec 31)
    (bioOut bioDir bioMask : BitVec 8) (qwaitReq : BitVec 1) (qwaitMsk : BitVec 4)
    (instr : BitVec 32) (isComp : BitVec 1) (rdata : BitVec 32)
    (bioIn : BitVec 8) (cyc : BitVec 32) (h : instrOpcode instr = opcLui) :
    let st := (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
    let m := coreExecMirror st instr isComp rdata bioIn cyc
    let sp := Spec.tv0Step (coreStateToArch st) instr true (isComp == 1#1) rdata bioIn cyc
    coreStateToArch m.1 = sp.1 ∧ coreOutToMemOp m.2 = sp.2 := by
  dsimp only [coreExecMirror, Spec.tv0Step, coreOutToMemOp]
  rw [h]
  simp only [show (opcLui == opcLui) = true from rfl,
    show (opcLui == opcAuipc) = false from rfl, show (opcLui == opcJal) = false from rfl,
    show (opcLui == opcJalr) = false from rfl, show (opcLui == opcBranch) = false from rfl,
    show (opcLui == Spec.opcLoad) = false from rfl, show (opcLui == Spec.opcStore) = false from rfl,
    show (opcLui == opcOpImm) = false from rfl, show (opcLui == opcOp) = false from rfl,
    show (opcLui == Spec.opcMiscM) = false from rfl,
    Bool.true_and, Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  cases hrd : Spec.isLegalReg (instrRd instr)
  · exact ⟨rfl, rfl⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨writeRegBio_mirror_eq regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk _
      (pcSeq_even pcHi isComp) (instrRd instr) (immU instr), rfl⟩

private theorem refines_auipc (regs : QVec (BitVec 32) 15) (pcHi : BitVec 31)
    (bioOut bioDir bioMask : BitVec 8) (qwaitReq : BitVec 1) (qwaitMsk : BitVec 4)
    (instr : BitVec 32) (isComp : BitVec 1) (rdata : BitVec 32)
    (bioIn : BitVec 8) (cyc : BitVec 32) (h : instrOpcode instr = opcAuipc) :
    let st := (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
    let m := coreExecMirror st instr isComp rdata bioIn cyc
    let sp := Spec.tv0Step (coreStateToArch st) instr true (isComp == 1#1) rdata bioIn cyc
    coreStateToArch m.1 = sp.1 ∧ coreOutToMemOp m.2 = sp.2 := by
  dsimp only [coreExecMirror, Spec.tv0Step, coreOutToMemOp]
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
  · exact ⟨rfl, rfl⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨writeRegBio_mirror_eq regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk _
      (pcSeq_even pcHi isComp) (instrRd instr) _, rfl⟩

private theorem refines_jal (regs : QVec (BitVec 32) 15) (pcHi : BitVec 31)
    (bioOut bioDir bioMask : BitVec 8) (qwaitReq : BitVec 1) (qwaitMsk : BitVec 4)
    (instr : BitVec 32) (isComp : BitVec 1) (rdata : BitVec 32)
    (bioIn : BitVec 8) (cyc : BitVec 32) (h : instrOpcode instr = opcJal) :
    let st := (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
    let m := coreExecMirror st instr isComp rdata bioIn cyc
    let sp := Spec.tv0Step (coreStateToArch st) instr true (isComp == 1#1) rdata bioIn cyc
    coreStateToArch m.1 = sp.1 ∧ coreOutToMemOp m.2 = sp.2 := by
  dsimp only [coreExecMirror, Spec.tv0Step, coreOutToMemOp]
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
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · simp only [Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte]
    exact ⟨writeRegBio_mirror_eq regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk _
      hEv (instrRd instr) _, rfl⟩
  · exact ⟨rfl, rfl⟩

private theorem refines_jalr (regs : QVec (BitVec 32) 15) (pcHi : BitVec 31)
    (bioOut bioDir bioMask : BitVec 8) (qwaitReq : BitVec 1) (qwaitMsk : BitVec 4)
    (instr : BitVec 32) (isComp : BitVec 1) (rdata : BitVec 32)
    (bioIn : BitVec 8) (cyc : BitVec 32) (h : instrOpcode instr = opcJalr) :
    let st := (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
    let m := coreExecMirror st instr isComp rdata bioIn cyc
    let sp := Spec.tv0Step (coreStateToArch st) instr true (isComp == 1#1) rdata bioIn cyc
    coreStateToArch m.1 = sp.1 ∧ coreOutToMemOp m.2 = sp.2 := by
  dsimp only [coreExecMirror, Spec.tv0Step, coreOutToMemOp]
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
  all_goals try (simp [bne, hf3]; exact ⟨rfl, rfl⟩)
  have hf3ne : (instrFunct3 instr != 0#3) = false := by simp [bne, hf3]
  simp only [hf3ne, Bool.true_and, Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact ⟨writeRegBio_mirror_eq regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk _
    hTgtEv (instrRd instr) _, rfl⟩

private theorem refines_branch (regs : QVec (BitVec 32) 15) (pcHi : BitVec 31)
    (bioOut bioDir bioMask : BitVec 8) (qwaitReq : BitVec 1) (qwaitMsk : BitVec 4)
    (instr : BitVec 32) (isComp : BitVec 1) (rdata : BitVec 32)
    (bioIn : BitVec 8) (cyc : BitVec 32) (h : instrOpcode instr = opcBranch) :
    let st := (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
    let m := coreExecMirror st instr isComp rdata bioIn cyc
    let sp := Spec.tv0Step (coreStateToArch st) instr true (isComp == 1#1) rdata bioIn cyc
    coreStateToArch m.1 = sp.1 ∧ coreOutToMemOp m.2 = sp.2 := by
  dsimp only [coreExecMirror, Spec.tv0Step, coreOutToMemOp]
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
  all_goals try exact ⟨rfl, rfl⟩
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
      (pcSeq_even pcHi isComp), rfl⟩
  · simp only [Bool.true_and, Bool.false_and, Bool.not_false, Bool.not_true, Bool.true_or,
      Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    exact ⟨noWb_mirror_eq regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk _
      (pcSeq_even pcHi isComp), rfl⟩
  · simp only [Bool.true_and, Bool.false_and, Bool.not_false, Bool.not_true, Bool.or_true,
      Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    exact ⟨noWb_mirror_eq regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk _ h0, rfl⟩
  · exact ⟨rfl, rfl⟩

private theorem refines_load (regs : QVec (BitVec 32) 15) (pcHi : BitVec 31)
    (bioOut bioDir bioMask : BitVec 8) (qwaitReq : BitVec 1) (qwaitMsk : BitVec 4)
    (instr : BitVec 32) (isComp : BitVec 1) (rdata : BitVec 32)
    (bioIn : BitVec 8) (cyc : BitVec 32) (h : instrOpcode instr = Spec.opcLoad) :
    let st := (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
    let m := coreExecMirror st instr isComp rdata bioIn cyc
    let sp := Spec.tv0Step (coreStateToArch st) instr true (isComp == 1#1) rdata bioIn cyc
    coreStateToArch m.1 = sp.1 ∧ coreOutToMemOp m.2 = sp.2 := by
  dsimp only [coreExecMirror, Spec.tv0Step, coreOutToMemOp]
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
  all_goals try exact ⟨rfl, rfl⟩
  simp only [Bool.true_and, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  exact ⟨writeRegBio_mirror_eq regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk _
    (pcSeq_even pcHi isComp) (instrRd instr) _, rfl⟩

private theorem refines_store (regs : QVec (BitVec 32) 15) (pcHi : BitVec 31)
    (bioOut bioDir bioMask : BitVec 8) (qwaitReq : BitVec 1) (qwaitMsk : BitVec 4)
    (instr : BitVec 32) (isComp : BitVec 1) (rdata : BitVec 32)
    (bioIn : BitVec 8) (cyc : BitVec 32) (h : instrOpcode instr = Spec.opcStore) :
    let st := (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
    let m := coreExecMirror st instr isComp rdata bioIn cyc
    let sp := Spec.tv0Step (coreStateToArch st) instr true (isComp == 1#1) rdata bioIn cyc
    coreStateToArch m.1 = sp.1 ∧ coreOutToMemOp m.2 = sp.2 := by
  dsimp only [coreExecMirror, Spec.tv0Step, coreOutToMemOp]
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
  all_goals try exact ⟨rfl, rfl⟩
  simp only [Bool.true_and, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  exact ⟨noWb_mirror_eq regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk _
    (pcSeq_even pcHi isComp), rfl⟩

private theorem refines_opImm (regs : QVec (BitVec 32) 15) (pcHi : BitVec 31)
    (bioOut bioDir bioMask : BitVec 8) (qwaitReq : BitVec 1) (qwaitMsk : BitVec 4)
    (instr : BitVec 32) (isComp : BitVec 1) (rdata : BitVec 32)
    (bioIn : BitVec 8) (cyc : BitVec 32) (h : instrOpcode instr = opcOpImm) :
    let st := (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
    let m := coreExecMirror st instr isComp rdata bioIn cyc
    let sp := Spec.tv0Step (coreStateToArch st) instr true (isComp == 1#1) rdata bioIn cyc
    coreStateToArch m.1 = sp.1 ∧ coreOutToMemOp m.2 = sp.2 := by
  dsimp only [coreExecMirror, Spec.tv0Step, coreOutToMemOp]
  rw [h]
  have hCode : (if instrFunct3 instr == 5#3 then (instrFunct7 instr).extractLsb' 5 1 else 0#1) =
      (if instrFunct3 instr == 5#3 && (instrFunct7 instr).getLsbD 5 then 1#1 else 0#1) := by
    cases h5 : (instrFunct3 instr == 5#3)
    · simp
    · simp [bitvec1_ext5_eq]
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
                   (instrFunct7 instr == 0#7 || instrFunct7 instr == 32#7)))
  all_goals try exact ⟨rfl, rfl⟩
  all_goals
    simp only [Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false,
      Bool.true_or, Bool.or_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    rw [hCode]
    exact ⟨writeRegBio_mirror_eq regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk _
      (pcSeq_even pcHi isComp) (instrRd instr) _, rfl⟩

private theorem refines_op (regs : QVec (BitVec 32) 15) (pcHi : BitVec 31)
    (bioOut bioDir bioMask : BitVec 8) (qwaitReq : BitVec 1) (qwaitMsk : BitVec 4)
    (instr : BitVec 32) (isComp : BitVec 1) (rdata : BitVec 32)
    (bioIn : BitVec 8) (cyc : BitVec 32) (h : instrOpcode instr = opcOp) :
    let st := (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
    let m := coreExecMirror st instr isComp rdata bioIn cyc
    let sp := Spec.tv0Step (coreStateToArch st) instr true (isComp == 1#1) rdata bioIn cyc
    coreStateToArch m.1 = sp.1 ∧ coreOutToMemOp m.2 = sp.2 := by
  dsimp only [coreExecMirror, Spec.tv0Step, coreOutToMemOp]
  rw [h]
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
      (instrFunct7 instr == 32#7 && (instrFunct3 instr == 0#3 || instrFunct3 instr == 5#3)))
  all_goals try exact ⟨rfl, rfl⟩
  simp only [Bool.true_and, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  exact ⟨writeRegBio_mirror_eq regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk _
    (pcSeq_even pcHi isComp) (instrRd instr) _, rfl⟩

private theorem refines_fence (regs : QVec (BitVec 32) 15) (pcHi : BitVec 31)
    (bioOut bioDir bioMask : BitVec 8) (qwaitReq : BitVec 1) (qwaitMsk : BitVec 4)
    (instr : BitVec 32) (isComp : BitVec 1) (rdata : BitVec 32)
    (bioIn : BitVec 8) (cyc : BitVec 32) (h : instrOpcode instr = Spec.opcMiscM) :
    let st := (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
    let m := coreExecMirror st instr isComp rdata bioIn cyc
    let sp := Spec.tv0Step (coreStateToArch st) instr true (isComp == 1#1) rdata bioIn cyc
    coreStateToArch m.1 = sp.1 ∧ coreOutToMemOp m.2 = sp.2 := by
  dsimp only [coreExecMirror, Spec.tv0Step, coreOutToMemOp]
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
  · exact ⟨rfl, rfl⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨noWb_mirror_eq regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk _
      (pcSeq_even pcHi isComp), rfl⟩

/-- Master functional refinement theorem (`coreExecMirror_refines_spec`, `<= std3`). -/
theorem coreExecMirror_refines_spec
    (regs : QVec (BitVec 32) 15) (pcHi : BitVec 31)
    (bioOut bioDir bioMask : BitVec 8) (qwaitReq : BitVec 1) (qwaitMsk : BitVec 4)
    (instr : BitVec 32) (isComp : BitVec 1) (rdata : BitVec 32)
    (bioIn : BitVec 8) (cyc : BitVec 32) :
    let st : tv0CoreStateTy.interp :=
      (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
    let m := coreExecMirror st instr isComp rdata bioIn cyc
    let sp := Spec.tv0Step (coreStateToArch st) instr true (isComp == 1#1) rdata bioIn cyc
    coreStateToArch m.1 = sp.1 ∧ coreOutToMemOp m.2 = sp.2 := by
  rcases opc_disjoint_cases (instrOpcode instr) with
    h | h | h | h | h | h | h | h | h | h | ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  · exact refines_lui regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk
      instr isComp rdata bioIn cyc h
  · exact refines_auipc regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk
      instr isComp rdata bioIn cyc h
  · exact refines_jal regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk
      instr isComp rdata bioIn cyc h
  · exact refines_jalr regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk
      instr isComp rdata bioIn cyc h
  · exact refines_branch regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk
      instr isComp rdata bioIn cyc h
  · exact refines_load regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk
      instr isComp rdata bioIn cyc h
  · exact refines_store regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk
      instr isComp rdata bioIn cyc h
  · exact refines_opImm regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk
      instr isComp rdata bioIn cyc h
  · exact refines_op regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk
      instr isComp rdata bioIn cyc h
  · exact refines_fence regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk
      instr isComp rdata bioIn cyc h
  · dsimp only [coreExecMirror, Spec.tv0Step, coreOutToMemOp]
    simp only [beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3,
      beq_false_of_ne h4, beq_false_of_ne h5, beq_false_of_ne h6, beq_false_of_ne h7,
      beq_false_of_ne h8, beq_false_of_ne h9, beq_false_of_ne h10,
      Bool.false_and, Bool.or_false, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, rfl⟩

/-! ## 4. Cycle-Accurate Digital Leakage Contract (`T6`, Fable F7, `<= std3`) -/

private theorem writeRegBio_gpr_meta (a b : Tv0ArchState) (rd : BitVec 5)
    (v1 v2 : BitVec 32) (hRd : isGprIdx rd = true)
    (h1 : a.pc = b.pc) (h2 : a.halted = b.halted) (h3 : a.bioOut = b.bioOut)
    (h4 : a.bioDir = b.bioDir) (h5 : a.bioMask = b.bioMask)
    (h6 : a.qwaitReq = b.qwaitReq) (h7 : a.qwaitMsk = b.qwaitMsk) :
    let w1 := Spec.writeRegBio a rd v1
    let w2 := Spec.writeRegBio b rd v2
    w1.pc = w2.pc ∧ w1.halted = w2.halted ∧ w1.bioOut = w2.bioOut ∧
    w1.bioDir = w2.bioDir ∧ w1.bioMask = w2.bioMask ∧ w1.qwaitReq = w2.qwaitReq ∧
    w1.qwaitMsk = w2.qwaitMsk := by
  have hlt : rd.toNat < 16 := by simpa [isGprIdx] using hRd
  unfold Spec.writeRegBio
  by_cases h0 : (rd == 0#5) = true
  · simp [h0, h1, h2, h3, h4, h5, h6, h7]
  · simp [h0, hlt, h1, h2, h3, h4, h5, h6, h7]

/-- **Digital Leakage Contract on `Spec.tv0Step` (`T6`, Fable F7):**
For any non-control-transfer, non-memory, GPR-destination instruction (`LUI`, `AUIPC`, `OP-IMM`,
`OP`, `FENCE`) or `HALT`, two states differing arbitrarily in secret registers `x1..x15` produce
**bit-identical** next PC, halt flag, BIO outputs/directions/qwait, and memory bus observations. -/
theorem tv0Step_alu_ct_noninterference
    (s1 s2 : Tv0ArchState) (instr : BitVec 32) (iv ic : Bool)
    (rdata : BitVec 32) (bioIn : BitVec 8) (cyc : BitVec 32)
    (hPc : s1.pc = s2.pc) (hHalt : s1.halted = s2.halted)
    (hBioOut : s1.bioOut = s2.bioOut) (hBioDir : s1.bioDir = s2.bioDir)
    (hBioMask : s1.bioMask = s2.bioMask) (hQwReq : s1.qwaitReq = s2.qwaitReq)
    (hQwMsk : s1.qwaitMsk = s2.qwaitMsk)
    (hOpc : instrOpcode instr = opcLui ∨ instrOpcode instr = opcAuipc ∨
            instrOpcode instr = opcOpImm ∨ instrOpcode instr = opcOp ∨
            instrOpcode instr = Spec.opcMiscM)
    (hRdGpr : isGprIdx (instrRd instr) = true) :
    let r1 := Spec.tv0Step s1 instr iv ic rdata bioIn cyc
    let r2 := Spec.tv0Step s2 instr iv ic rdata bioIn cyc
    r1.1.pc = r2.1.pc ∧ r1.1.halted = r2.1.halted ∧
    r1.1.bioOut = r2.1.bioOut ∧ r1.1.bioDir = r2.1.bioDir ∧
    r1.1.bioMask = r2.1.bioMask ∧ r1.1.qwaitReq = r2.1.qwaitReq ∧
    r1.1.qwaitMsk = r2.1.qwaitMsk ∧ r1.2 = r2.2 := by
  have hWr (v1 v2 : BitVec 32) :
      let w1 := Spec.writeRegBio { s1 with pc := s2.pc, halted := false, qwaitReq := false }
        (instrRd instr) v1
      let w2 := Spec.writeRegBio { s2 with halted := false, qwaitReq := false }
        (instrRd instr) v2
      w1.halted = w2.halted ∧ w1.bioOut = w2.bioOut ∧ w1.bioDir = w2.bioDir ∧
      w1.bioMask = w2.bioMask ∧ w1.qwaitReq = w2.qwaitReq ∧ w1.qwaitMsk = w2.qwaitMsk := by
    have ⟨_, h2, h3, h4, h5, h6, h7⟩ :=
      writeRegBio_gpr_meta { s1 with pc := s2.pc, halted := false, qwaitReq := false }
        { s2 with halted := false, qwaitReq := false }
        (instrRd instr) v1 v2 hRdGpr rfl rfl hBioOut hBioDir hBioMask rfl hQwMsk
    exact ⟨h2, h3, h4, h5, h6, h7⟩
  cases hh1 : s1.halted
  · have hh2 : s2.halted = false := hHalt ▸ hh1
    cases hiv : iv
    · simp [Spec.tv0Step, hh1, hh2, hPc, hBioOut, hBioDir, hBioMask, hQwMsk]
    · rcases hOpc with ho | ho | ho | ho | ho
      · -- LUI
        dsimp only [Spec.tv0Step]; rw [ho]
        simp only [hh1, hh2, Bool.false_eq_true, Bool.not_true, ↓reduceIte, hPc,
          show (opcLui == opcLui) = true from rfl]
        cases Spec.isLegalReg (instrRd instr)
        · simp [hBioOut, hBioDir, hBioMask, hQwMsk]
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have h := hWr (immU instr) (immU instr)
          exact ⟨trivial, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, trivial⟩
      · -- AUIPC
        dsimp only [Spec.tv0Step]; rw [ho]
        simp only [hh1, hh2, Bool.false_eq_true, Bool.not_true, ↓reduceIte, hPc,
          show (opcAuipc == opcLui) = false from rfl, show (opcAuipc == opcAuipc) = true from rfl]
        cases Spec.isLegalReg (instrRd instr)
        · simp [hBioOut, hBioDir, hBioMask, hQwMsk]
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have h := hWr (s2.pc + immU instr) (s2.pc + immU instr)
          exact ⟨trivial, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, trivial⟩
      · -- OP-IMM
        dsimp only [Spec.tv0Step]; rw [ho]
        simp only [hh1, hh2, Bool.false_eq_true, Bool.not_true, ↓reduceIte, hPc,
          show (opcOpImm == opcLui) = false from rfl, show (opcOpImm == opcAuipc) = false from rfl,
          show (opcOpImm == opcJal) = false from rfl, show (opcOpImm == opcJalr) = false from rfl,
          show (opcOpImm == opcBranch) = false from rfl,
          show (opcOpImm == Spec.opcLoad) = false from rfl,
          show (opcOpImm == Spec.opcStore) = false from rfl,
          show (opcOpImm == opcOpImm) = true from rfl]
        cases (!Spec.isLegalReg (instrRs1 instr) || !Spec.isLegalReg (instrRd instr) ||
          ((instrFunct3 instr == 1#3 || instrFunct3 instr == 5#3) &&
            !((instrFunct3 instr == 1#3 && instrFunct7 instr == 0#7) ||
              (instrFunct3 instr == 5#3 &&
                (instrFunct7 instr == 0#7 || instrFunct7 instr == 32#7)))))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨trivial, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
          · exact (hWr _ _).1
          · exact (hWr _ _).2.1
          · exact (hWr _ _).2.2.1
          · exact (hWr _ _).2.2.2.1
          · exact (hWr _ _).2.2.2.2.1
          · exact (hWr _ _).2.2.2.2.2
        · simp [hBioOut, hBioDir, hBioMask, hQwMsk]
      · -- OP
        dsimp only [Spec.tv0Step]; rw [ho]
        simp only [hh1, hh2, Bool.false_eq_true, Bool.not_true, ↓reduceIte, hPc,
          show (opcOp == opcLui) = false from rfl, show (opcOp == opcAuipc) = false from rfl,
          show (opcOp == opcJal) = false from rfl, show (opcOp == opcJalr) = false from rfl,
          show (opcOp == opcBranch) = false from rfl,
          show (opcOp == Spec.opcLoad) = false from rfl,
          show (opcOp == Spec.opcStore) = false from rfl,
          show (opcOp == opcOpImm) = false from rfl, show (opcOp == opcOp) = true from rfl]
        cases (!Spec.isLegalReg (instrRs1 instr) || !Spec.isLegalReg (instrRs2 instr) ||
          !Spec.isLegalReg (instrRd instr) ||
          !(instrFunct7 instr == 0#7 ||
            (instrFunct7 instr == 32#7 &&
              (instrFunct3 instr == 0#3 || instrFunct3 instr == 5#3))))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨trivial, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
          · exact (hWr _ _).1
          · exact (hWr _ _).2.1
          · exact (hWr _ _).2.2.1
          · exact (hWr _ _).2.2.2.1
          · exact (hWr _ _).2.2.2.2.1
          · exact (hWr _ _).2.2.2.2.2
        · simp [hBioOut, hBioDir, hBioMask, hQwMsk]
      · -- FENCE
        dsimp only [Spec.tv0Step]; rw [ho]
        simp only [hh1, hh2, Bool.false_eq_true, Bool.not_true, ↓reduceIte, hPc,
          show (Spec.opcMiscM == opcLui) = false from rfl,
          show (Spec.opcMiscM == opcAuipc) = false from rfl,
          show (Spec.opcMiscM == opcJal) = false from rfl,
          show (Spec.opcMiscM == opcJalr) = false from rfl,
          show (Spec.opcMiscM == opcBranch) = false from rfl,
          show (Spec.opcMiscM == Spec.opcLoad) = false from rfl,
          show (Spec.opcMiscM == Spec.opcStore) = false from rfl,
          show (Spec.opcMiscM == opcOpImm) = false from rfl,
          show (Spec.opcMiscM == opcOp) = false from rfl,
          show (Spec.opcMiscM == Spec.opcMiscM) = true from rfl]
        cases (instrFunct3 instr == 0#3)
        · simp [hBioOut, hBioDir, hBioMask, hQwMsk]
        · simp [hBioOut, hBioDir, hBioMask, hQwMsk]
  · have hh2 : s2.halted = true := hHalt ▸ hh1
    simp [Spec.tv0Step, hh1, hh2, hPc, hBioOut, hBioDir, hBioMask, hQwReq, hQwMsk]

/-! ## 5. Exact Bridge from Synthesizable `qTv0Core.interp` to `coreExecMirror` & `Spec.tv0Step` -/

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

private theorem bv1_ofBool_eq_one (a : Bool) :
    (BitVec.ofBool a == 1#1) = a := by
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

private theorem rv32iAluBody_expr_eq_spec
    (eCode : QExpr QType.interp QType.interpFn (.bits 4))
    (eA eB : QExpr QType.interp QType.interpFn (.bits 32)) :
    (rv32iAluBody eCode eA eB).interp =
    (AluOp.ofBv eCode.interp).eval eA.interp eB.interp := by
  have h := rv32iAluFns_equiv_ofBv eCode.interp eA.interp eB.interp
  dsimp only [rv32iAluFns, QFns.interp, mkAluIn, QPath.get, QType.structGetAt,
    QExpr.interp] at h
  exact h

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

/-- Exact equality between synthesizable Quartz `qTv0Core.interp` and `coreExecMirror` on every
active, unhalted, valid-instruction cycle (`<= std3`). -/
theorem qTv0Core_interp_eq_mirror (st : tv0CoreStateTy.interp) (inp : Tv0CoreIn)
    (hRst : inp.rstN = 1#1) (hEn : inp.en = 1#1)
    (hHalt : st.2.2.1 = 0#1) (hVal : inp.instrValid = 1#1) :
    let res := qTv0Core.interp (st, inp.toQ)
    (res.1, Tv0CoreOut.ofQ res.2) =
      coreExecMirror st inp.instr inp.isComp inp.rdata inp.bioIn inp.cycleCnt := by
  rcases st with ⟨regs, pcHi, halted, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ⟨⟩⟩
  rcases inp with ⟨rn, en, instr, iv, ic, rdata, bioIn, cyc⟩
  dsimp only at hRst hEn hHalt hVal ⊢
  subst hRst; subst hEn; subst hHalt; subst hVal
  dsimp only [qTv0Core, QFns.interp, qTv0CoreBody, Tv0CoreIn.toQ, Tv0CoreOut.ofQ,
    tv0CoreStateTy, Tv0CoreOut.qtype, QType.default, QType.defaultStruct, QExpr.btrue, QExpr.bfalse,
    QEExpr.interp, QExpr.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QUnop.interp, QBinop.interp]
  simp only [bv1_one_eq_zero, bv1_zero_eq_zero, bv1_true_and, bv1_false_or_zero,
    Bool.false_eq_true, ↓reduceIte, bv_cast_eq,
    qReadRegBio_expr_eq_spec _ _ _ _ _ _ _ pcHi 0#1 qwaitReq qwaitMsk,
    qIsLegalReg_expr_eq_spec, qExtractLoadData_expr_eq_spec, qAlignStoreData_expr_eq_spec,
    rv32iAluBody_expr_eq_spec, rv32iBranchBody_expr_eq_ofBool,
    QExpr.interp, QPath.get, QType.structGetAt,
    memAlOk_eq_spec,
    bv1_one_and, bv1_ofBool_and, bv1_ofBool_or,
    bv1_ofBool_isZero, bv1_ofBool_bne_zero,
    bv32_bit0_isZero, bv5_bit4_isZero]
  have hic : (ic != 0#1) = (ic == 1#1) := by revert ic; decide
  simp only [hic]
  rw [immB_eq_quartz, immJ_eq_quartz]
  dsimp only [coreExecMirror, instrOpcode, instrRd, instrFunct3, instrRs1, instrRs2, instrFunct7,
    immI, immS, immU, opcLui, opcAuipc, opcJal, opcJalr, opcBranch, Spec.opcLoad, Spec.opcStore,
    opcOpImm, opcOp, Spec.opcMiscM, isValidBranchF3, isValidLoadF3, isValidStoreF3]
  apply Prod.ext
  · dsimp only
    simp only [Bool.or_assoc, Bool.and_assoc]
    rfl
  · dsimp only
    simp only [Bool.or_assoc, Bool.and_assoc]
    rfl

/-- **Master Theorem T1 (Core):** Direct end-to-end ISA refinement of the synthesizable Quartz
circuit `qTv0Core.interp` against `Spec.tv0Step` (`<= std3`, zero gap!). -/
theorem qTv0Core_refines_spec (st : tv0CoreStateTy.interp) (inp : Tv0CoreIn)
    (hRst : inp.rstN = 1#1) (hEn : inp.en = 1#1)
    (hHalt : st.2.2.1 = 0#1) (hVal : inp.instrValid = 1#1) :
    let res := qTv0Core.interp (st, inp.toQ)
    let (s', m') := Spec.tv0Step (coreStateToArch st) inp.instr true (inp.isComp == 1#1)
                      inp.rdata inp.bioIn inp.cycleCnt
    coreStateToArch res.1 = s' ∧ coreOutToMemOp (Tv0CoreOut.ofQ res.2) = m' := by
  have hEq := qTv0Core_interp_eq_mirror st inp hRst hEn hHalt hVal
  rcases st with ⟨regs, pcHi, halted, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ⟨⟩⟩
  dsimp only at hHalt hEq ⊢
  subst hHalt
  have hRef := coreExecMirror_refines_spec regs pcHi bioOut bioDir bioMask qwaitReq qwaitMsk
    inp.instr inp.isComp inp.rdata inp.bioIn inp.cycleCnt
  dsimp only at hEq hRef ⊢
  have h1 : (qTv0Core.interp ((regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ()),
      inp.toQ)).1 =
      (coreExecMirror (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
        inp.instr inp.isComp inp.rdata inp.bioIn inp.cycleCnt).1 :=
    congrArg Prod.fst hEq
  have h2 : Tv0CoreOut.ofQ (qTv0Core.interp
      ((regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ()), inp.toQ)).2 =
      (coreExecMirror (regs, pcHi, 0#1, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ())
        inp.instr inp.isComp inp.rdata inp.bioIn inp.cycleCnt).2 :=
    congrArg Prod.snd hEq
  rw [h1, h2]
  exact hRef

/-- Exact helper: `qTv0Core` with `rstN = 1`, `en = 1`, `halted = 0`, `instrValid = 0` halts
with zero memory activity (`<= std3`). -/
theorem qTv0Core_invalid_halts (st : tv0CoreStateTy.interp) (inp : Tv0CoreIn)
    (hRst : inp.rstN = 1#1) (hEn : inp.en = 1#1)
    (hHalt : st.2.2.1 = 0#1) (hInv : inp.instrValid = 0#1) :
    let res := qTv0Core.interp (st, inp.toQ)
    res.1 = (st.1, st.2.1, 1#1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1,
              0#1, st.2.2.2.2.2.2.2.1, ()) ∧
    coreOutToMemOp (Tv0CoreOut.ofQ res.2) = {} := by
  rcases st with ⟨regs, pcHi, halted, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ⟨⟩⟩
  rcases inp with ⟨rn, en, instr, iv, ic, rdata, bioIn, cyc⟩
  dsimp only at hRst hEn hHalt hInv ⊢
  subst hRst; subst hEn; subst hHalt; subst hInv
  have h01 : ∀ x : BitVec 1, ((1#1 &&& (1#1 &&& 0#1)) &&& x) = 0#1 := by decide
  refine ⟨?_, ?_⟩
  · dsimp only [qTv0Core, QFns.interp, qTv0CoreBody, Tv0CoreIn.toQ,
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

/-- Helper: `qTv0Core` with `rstN = 1`, `halted = 1` emits empty memory op `{}` (`<= std3`). -/
theorem qTv0Core_halted_memOp_empty (st : tv0CoreStateTy.interp) (inp : Tv0CoreIn)
    (hRst : inp.rstN = 1#1) (hHalt : st.2.2.1 = 1#1) :
    coreOutToMemOp (Tv0CoreOut.ofQ (qTv0Core.interp (st, inp.toQ)).2) = {} := by
  rcases st with ⟨regs, pcHi, halted, bioOut, bioDir, bioMask, qwaitReq, qwaitMsk, ⟨⟩⟩
  rcases inp with ⟨rn, en, instr, iv, ic, rdata, bioIn, cyc⟩
  dsimp only at hRst hHalt ⊢
  subst hRst; subst hHalt
  have hZ : ∀ x y : BitVec 1, ((1#1 &&& (0#1 &&& x)) &&& y) = 0#1 := by
    intro x y; revert x y; decide
  have hOut : ∀ (iv' a b : BitVec 1) (addr wd : BitVec 32) (ws : BitVec 4) (f3 : BitVec 3),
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

#assert_std3 coreExecMirror_refines_spec
#assert_std3 qTv0Core_interp_eq_mirror
#assert_std3 qTv0Core_refines_spec
#assert_std3 tv0Step_alu_ct_noninterference
#assert_std3 qTv0Core_invalid_halts
#assert_std3 qTv0Core_halted_memOp_empty

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.CoreRefinement
