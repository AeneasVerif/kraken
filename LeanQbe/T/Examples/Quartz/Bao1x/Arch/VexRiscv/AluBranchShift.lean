/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.WfHelpers
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Types
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# VexRiscv Execute & Memory Integer Datapath V2
(`LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.AluBranchShift`)

Clean 3-tier (`QExpr` / `QEExpr` / `QFns`) combinational Quartz V2 staging module for the
`VexRiscvAxi4` Execute & Memory integer datapath, with zero ISA duplicates or dead cones:
- **Single `srcPlugin → SrcOut`:** operand muxes (`src1`, `src2`), adder/subtractor (`addSub`,
  reused by `dcache` address calculation), and `less` (preserving Spec §5 formula verbatim).
- **`intAlu`:** arithmetic / SLT / bitwise Execute ALU consuming `SrcOut`.
- **`branchUnit`:** unified branch/jump condition + target address calculator consuming `SrcOut`
  (preserving Spec §5 `f3 ∈ {2,3}` don't-care arm `else src.less` verbatim).
- **ISA-shaped `shiftStage1` & `shiftStage2`:** direct `<<<` / `>>>` / `.>>>` barrel shifter
  preserving `disable` arm as `s1 >>> sh` per Spec §5, plus `memResultMux`.

Strictly RTL + `.Wf` proofs (`<= std3`), zero warnings.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.AluBranchShift

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv

/-! ## 1. Hardware Struct Schemas (`quartz_struct!`) -/

public section

quartz_struct! SrcPluginIn where
  isRvc        : BitVec 1
  rs1          : BitVec 32
  rs2          : BitVec 32
  pc           : BitVec 32
  instHi       : BitVec 25
  src1Ctrl     : Src1Ctrl
  src2Ctrl     : Src2Ctrl
  forceZero    : BitVec 1
  lessUnsigned : BitVec 1
  useSub       : BitVec 1

quartz_struct! SrcOut where
  src1   : BitVec 32
  src2   : BitVec 32
  addSub : BitVec 32
  less   : BitVec 1

quartz_struct! IntAluIn where
  aluCtrl : AluCtrl
  bwCtrl  : AluBitwiseCtrl
  src     : SrcOut

quartz_struct! BranchUnitIn where
  brCtrl : BranchCtrl
  pred   : BitVec 1
  isRvc  : BitVec 1
  rs1    : BitVec 32
  pcHi   : BitVec 31
  instHi : BitVec 25
  src    : SrcOut

quartz_struct! BranchOut where
  branchDo   : BitVec 1
  targetPcHi : BitVec 31

quartz_struct! ShiftStage1In where
  shCtrl : ShiftCtrl
  src1   : BitVec 32
  shamt  : BitVec 5

quartz_struct! ShiftStage2In where
  shCtrl     : ShiftCtrl
  shiftRight : BitVec 32
  exRfData   : BitVec 32

quartz_struct! MemResultMuxIn where
  memValid   : BitVec 1
  shCtrl     : ShiftCtrl
  isDiv      : BitVec 1
  isCsr      : BitVec 1
  shiftRight : BitVec 32
  exRfData   : BitVec 32
  divResult  : BitVec 32
  csrRead    : BitVec 32

end

@[expose] public section

/-! ## 2. Tier-1 Leaf Combinators (`QExpr`): RV32 Immediates & Operand Selection -/

section LeafCombinators
variable {var : QType → Type} {fn : QType → QType → Type}

@[reducible] def immI (instHi : QExpr var fn (.bits 25)) : QExpr var fn (.bits 32) :=
  (quartz| sext(32, $instHi[24:13]))

@[reducible] def immS (instHi : QExpr var fn (.bits 25)) : QExpr var fn (.bits 32) :=
  (quartz| sext(32, $instHi[24:18] ++ $instHi[4:0]))

@[reducible] def immB (instHi : QExpr var fn (.bits 25)) : QExpr var fn (.bits 32) :=
  (quartz| sext(32, $instHi[24] ++ $instHi[0] ++ $instHi[23:18] ++ $instHi[4:1] ++ 0#1))

@[reducible] def immU (instHi : QExpr var fn (.bits 25)) : QExpr var fn (.bits 32) :=
  (quartz| $instHi[24:5] ++ 0#12)

@[reducible] def immJ (instHi : QExpr var fn (.bits 25)) : QExpr var fn (.bits 32) :=
  (quartz| sext(32, $instHi[24] ++ $instHi[12:5] ++ $instHi[13] ++ $instHi[23:14] ++ 0#1))

end LeafCombinators

/-! ## 3. Tier-2 Combinational Kernels (`QEExpr`) -/

/-- Single `SrcPlugin` kernel producing `SrcOut` (`src1`, `src2`, `addSub`, `less`).
Preserves silicon's `SrcOut.less` formula verbatim per Spec §5. -/
def srcPluginCore {var fn} (inp : QExpr var fn SrcPluginIn.qtype) : QEExpr var fn SrcOut.qtype :=
  (quartz|
    let x := $inp
    let s1 : .bits 32 :=
      match x.src1Ctrl with
      | Src1Ctrl.rs1   => x.rs1
      | Src1Ctrl.imu   => $immU(x.instHi)
      | Src1Ctrl.pcInc => if x.isRvc then 2#32 else 4#32
      | _              => zext(32, x.instHi[12:8])
    let s2 : .bits 32 :=
      match x.src2Ctrl with
      | Src2Ctrl.rs2 => x.rs2
      | Src2Ctrl.imi => $immI(x.instHi)
      | Src2Ctrl.ims => $immS(x.instHi)
      | _            => x.pc
    let s2Eff  := if x.forceZero then 0#32 else s2
    let addSub := if x.useSub then s1 - s2Eff else s1 + s2Eff
    let less   :=
      if s1[31] == s2[31] then addSub[31] else (if x.lessUnsigned then s2[31] else s1[31])
    { src1 := s1, src2 := s2, addSub := addSub, less := less : SrcOut.qtype })

/-- `IntAluPlugin` Execute ALU consuming `SrcOut`. -/
def intAluCore {var fn} (inp : QExpr var fn IntAluIn.qtype) : QEExpr var fn (.bits 32) :=
  (quartz|
    let x := $inp; let s := x.src
    let bw :=
      match x.bwCtrl with
      | AluBitwiseCtrl.orOp  => s.src1 ||| s.src2
      | AluBitwiseCtrl.andOp => s.src1 &&& s.src2
      | _                    => s.src1 ^^^ s.src2
    match x.aluCtrl with
    | AluCtrl.sltSltu => zext(32, s.less)
    | AluCtrl.bitwise => bw
    | _               => s.addSub)

/-- `BranchPlugin` Execute unit consuming `SrcOut`, producing `(branchDo, targetPcHi)`.
Preserves Spec §5 `f3 ∈ {2,3}` don't-care arm (`else s.less`) verbatim. -/
def branchUnitCore {var fn} (inp : QExpr var fn BranchUnitIn.qtype)
  : QEExpr var fn BranchOut.qtype :=
  (quartz|
    let x := $inp; let s := x.src; let f3 := x.instHi[7:5]
    let condB :=
      if f3[2:1] == 0#2 then (s.src1 == s.src2) ^^^ f3[0]
      else if f3[2] then s.less ^^^ f3[0]
      else s.less
    let cond :=
      match x.brCtrl with
      | BranchCtrl.inc => false
      | BranchCtrl.b   => condB
      | _              => true
    let isJalr  := x.brCtrl == BranchCtrl.jalr
    let base    := if isJalr then x.rs1 else x.pcHi ++ 0#1
    let brOff   := if x.brCtrl == BranchCtrl.jal then $immJ(x.instHi) else $immB(x.instHi)
    let linkInc := if x.isRvc then 2#32 else 4#32
    let off     := if isJalr then $immI(x.instHi) else if x.pred then linkInc else brOff
    { branchDo := cond ^^^ x.pred, targetPcHi := (base + off)[31:1] : BranchOut.qtype })

/-- ISA-shaped Stage-1 barrel shifter (`execute_to_memory_SHIFT_RIGHT` cut).
Preserves Spec §5 `disable` arm as `src1 >>> shamt` (NOT `0`). -/
def shiftStage1Core {var fn} (inp : QExpr var fn ShiftStage1In.qtype) : QEExpr var fn (.bits 32) :=
  (quartz|
    let x := $inp; let sh32 := zext(32, x.shamt)
    match x.shCtrl with
    | ShiftCtrl.sll => $qRev32(x.src1 <<< sh32)
    | ShiftCtrl.sra => x.src1 .>>> sh32
    | _             => x.src1 >>> sh32)

/-- Stage-2 shifter post-reversal & `disable` passthrough. -/
def shiftStage2Core {var fn} (inp : QExpr var fn ShiftStage2In.qtype) : QEExpr var fn (.bits 32) :=
  (quartz|
    let x := $inp
    match x.shCtrl with
    | ShiftCtrl.disable => x.exRfData
    | ShiftCtrl.sll     => $qRev32(x.shiftRight)
    | _                 => x.shiftRight)

/-- Memory-stage `REGFILE_WRITE_DATA` mux (`CSR > DIV > ShiftStage2`). -/
def memResultMuxCore {var fn} (inp : QExpr var fn MemResultMuxIn.qtype)
  : QEExpr var fn (.bits 32) :=
  (quartz|
    let x := $inp
    let shIn : ShiftStage2In.qtype :=
      { shCtrl := x.shCtrl, shiftRight := x.shiftRight, exRfData := x.exRfData }
    let shOut := $(shiftStage2Core (quartz| shIn))
    if x.memValid then
      if x.isCsr then x.csrRead
      else if x.isDiv then x.divResult
      else shOut
    else x.exRfData)

/-! ## 4. Tier-3 `QFns` / `QCombModule` Exports & `.Wf` Proofs (`<= std3`) -/

def qSrcPlugin    : QCombModule SrcPluginIn.qtype SrcOut.qtype     :=
  mkCombE "src_plugin"     fun x => srcPluginCore (quartz| x)
def qIntAlu       : QCombModule IntAluIn.qtype (.bits 32)          :=
  mkCombE "int_alu"        fun x => intAluCore (quartz| x)
def qBranchUnit   : QCombModule BranchUnitIn.qtype BranchOut.qtype :=
  mkCombE "branch_unit"    fun x => branchUnitCore (quartz| x)
def qShiftStage1  : QCombModule ShiftStage1In.qtype (.bits 32)     :=
  mkCombE "shift_stage1"   fun x => shiftStage1Core (quartz| x)
def qShiftStage2  : QCombModule ShiftStage2In.qtype (.bits 32)     :=
  mkCombE "shift_stage2"   fun x => shiftStage2Core (quartz| x)
def qMemResultMux : QCombModule MemResultMuxIn.qtype (.bits 32)    :=
  mkCombE "mem_result_mux" fun x => memResultMuxCore (quartz| x)

theorem aluBranchShift_layout_checks :
    SrcOut.qtype.size = 97 ∧ SrcOut.qtype.hasNoPadding = true ∧
    BranchOut.qtype.size = 32 ∧ BranchOut.qtype.hasNoPadding = true := by
  decide

theorem qSrcPlugin_wf    : qSrcPlugin.Wf := by
  dsimp only [QCombModule.Wf, qSrcPlugin, mkCombE,
    srcPluginCore]; quartz_wf
theorem qIntAlu_wf       : qIntAlu.Wf := by
  dsimp only [QCombModule.Wf, qIntAlu, mkCombE,
    intAluCore]; quartz_wf
theorem qBranchUnit_wf   : qBranchUnit.Wf := by
  dsimp only [QCombModule.Wf, qBranchUnit, mkCombE,
    branchUnitCore]; quartz_wf
theorem qShiftStage1_wf  : qShiftStage1.Wf := by
  dsimp only [QCombModule.Wf, qShiftStage1,
    mkCombE, shiftStage1Core, qRev32, qRevSlice]; quartz_wf
theorem qShiftStage2_wf  : qShiftStage2.Wf := by
  dsimp only [QCombModule.Wf, qShiftStage2,
    mkCombE, shiftStage2Core, qRev32, qRevSlice]; quartz_wf
theorem qMemResultMux_wf : qMemResultMux.Wf := by
  dsimp only [QCombModule.Wf, qMemResultMux,
    mkCombE, memResultMuxCore, shiftStage2Core, qRev32, qRevSlice]; quartz_wf

end

end LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.AluBranchShift
