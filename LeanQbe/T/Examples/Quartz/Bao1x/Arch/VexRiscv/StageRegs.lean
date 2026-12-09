/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.WfHelpers
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# VexRiscv Pipeline Stage Registers (`LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.StageRegs`)

Pure architectural Quartz V2 RTL specification for the `508`-flop VexRiscv inter-stage
pipeline registers (`ExStage`, `MemStage`, `WbStage`, and `PtwDbusShare`) per Spec v2 §4:

- **Nested Control Hierarchy (`quartz_struct!`, camelCase):**
  `ExCtrl` (`39`b) ⊃ `MemCtrl` (`14`b, without `isDbusSharing` or `rs1`) ⊃ `WbCtrl` (`9`b,
  without `isDbusSharing`), plus typed instruction slices `MemInstFields` (`14`b) and
  `WbInstFields` (`10`b).
- **Exact `508`-FF State Partition (`hasNoPadding = true`):**
    - `ExStage` (`169` FF): `valid`(1) + `pc`(32) + `inst`(32) + `isRvc`(1) + `ctrl`(39) + `rs1`(32)
    + `rs2`(32).
  - `MemStage` (`221` FF): `valid`(1) + `pc`(32) + `inst`(14) + `ctrl`(14) + `rs1`(32) +
    `branchDo`(1) + `rfData`(32) + `storeData`(32) + `shiftRight`(32) + `branchCalcHi31`(31).
    - `WbStage` (`116` FF): `valid`(1) + `pc`(32) + `inst`(10) + `ctrl`(9) + `rfData`(32) +
    `storeData`(32).
  - `PtwDbusShare` (`2` FF): `mem`(1) + `wb`(1).
- **Wave-4 `stageRegsNext` (`QEExpr`, explicit top-level `rst : .bool`):**
  Bit-exact next-state update matching `Pipeline.lean`'s `stepStagePcInst` + `stepStageCtrl` +
  `stepExecDatapath` + `stepM2WCtrl`.

Strictly RTL + `.Wf` proofs only (functional/invariant proofs live in
`LeanQbe.T.Examples.Quartz.Bao1x.Verify/`).
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.StageRegs

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend (QCombModule)
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch

public section

-- 1. Typed Instruction Slices & Nested Control Records (`quartz_struct!`, camelCase)

quartz_struct! MemInstFieldsRec where
  hi2      : BitVec 2
  xretPriv : BitVec 2
  opLo2    : BitVec 2
  funct3   : BitVec 3
  rd       : BitVec 5

quartz_struct! WbInstFieldsRec where
  xretPriv : BitVec 2
  funct3   : BitVec 3
  rd       : BitVec 5

quartz_struct! WbCtrlRec where
  envCtrl : BitVec 3
  isAes   : BitVec 1
  isMul   : BitVec 1
  memEn   : BitVec 1
  memLrsc : BitVec 1
  memWr   : BitVec 1
  rfWe    : BitVec 1

quartz_struct! MemCtrlRec where
  wb        : WbCtrlRec
  bypMem    : BitVec 1
  isCsr     : BitVec 1
  isDiv     : BitVec 1
  shiftCtrl : BitVec 2

quartz_struct! ExCtrlRec where
  mem           : MemCtrlRec
  aluBwCtrl     : BitVec 2
  aluCtrl       : BitVec 2
  branchCtrl    : BitVec 2
  bypEx         : BitVec 1
  csrRdOp       : BitVec 1
  csrWrOp       : BitVec 1
  doEbreak      : BitVec 1
  isRs1Signed   : BitVec 1
  isRs2Signed   : BitVec 1
  isSfenceVma   : BitVec 1
  isSfenceVma2  : BitVec 1
  memAmo        : BitVec 1
  memForceCons  : BitVec 1
  memMgmt       : BitVec 1
  predBranched  : BitVec 1
  src1Ctrl      : BitVec 2
  src2Ctrl      : BitVec 2
  src2ForceZero : BitVec 1
  srcLessUns    : BitVec 1
  srcUseSubLess : BitVec 1

-- 2. Canonical Pipeline Stage State Records (`508` FF Total)

quartz_struct! ExStageRec where
  valid : BitVec 1
  pc    : BitVec 32
  inst  : BitVec 32
  isRvc : BitVec 1
  ctrl  : ExCtrlRec
  rs1   : BitVec 32
  rs2   : BitVec 32

quartz_struct! MemStageRec where
  valid          : BitVec 1
  pc             : BitVec 32
  inst           : MemInstFieldsRec
  ctrl           : MemCtrlRec
  rs1            : BitVec 32
  branchDo       : BitVec 1
  rfData         : BitVec 32
  storeData      : BitVec 32
  shiftRight     : BitVec 32
  branchCalcHi31 : BitVec 31

quartz_struct! WbStageRec where
  valid     : BitVec 1
  pc        : BitVec 32
  inst      : WbInstFieldsRec
  ctrl      : WbCtrlRec
  rfData    : BitVec 32
  storeData : BitVec 32

quartz_struct! PtwDbusShareRec where
  mem : BitVec 1
  wb  : BitVec 1

quartz_struct! PipeStagesStateRec where
  ex       : ExStageRec
  mem      : MemStageRec
  wb       : WbStageRec
  ptwShare : PtwDbusShareRec

-- 3. Wave-3 / Wave-4 Input Bundles for `stageRegsNext`

quartz_struct! StageArbCtrlRec where
  decValid    : BitVec 1
  decMoving   : BitVec 1
  exStuck     : BitVec 1
  exMoving    : BitVec 1
  exRemoveIt  : BitVec 1
  memStuck    : BitVec 1
  memMoving   : BitVec 1
  memRemoveIt : BitVec 1
  wbStuck     : BitVec 1
  wbRemoveIt  : BitVec 1
  wbExcValid  : BitVec 1

quartz_struct! StageDatapathInRec where
  decodePc         : BitVec 32
  decodeInst       : BitVec 32
  decodeIsRvc      : BitVec 1
  decodeCtrl       : ExCtrlRec
  decodeRs1        : BitVec 32
  decodeRs2        : BitVec 32
  exAluOut         : BitVec 32
  exBranchDo       : BitVec 1
  exBranchCalcHi31 : BitVec 31
  exShiftRight     : BitVec 32
  exStoreData      : BitVec 32
  memRfWriteData   : BitVec 32
  forceDp          : BitVec 1
  ptwAddr          : BitVec 32
  dcExecRefilling  : BitVec 1
  mmuDbusRspClear  : BitVec 1

quartz_struct! StageRegsStepInRec where
  rst : BitVec 1
  arb : StageArbCtrlRec
  dp  : StageDatapathInRec

end

@[expose] public section

abbrev MemInstFields   : QType := MemInstFieldsRec.qtype
abbrev WbInstFields    : QType := WbInstFieldsRec.qtype
abbrev WbCtrl          : QType := WbCtrlRec.qtype
abbrev MemCtrl         : QType := MemCtrlRec.qtype
abbrev ExCtrl          : QType := ExCtrlRec.qtype
abbrev ExStage         : QType := ExStageRec.qtype
abbrev MemStage        : QType := MemStageRec.qtype
abbrev WbStage         : QType := WbStageRec.qtype
abbrev PtwDbusShare    : QType := PtwDbusShareRec.qtype
abbrev PipeStagesState : QType := PipeStagesStateRec.qtype
abbrev StageArbCtrl    : QType := StageArbCtrlRec.qtype
abbrev StageDatapathIn : QType := StageDatapathInRec.qtype
abbrev StageRegsStepIn : QType := StageRegsStepInRec.qtype

-- 4. Instruction Field Extraction Helpers (`QEExpr`)

/-- Extract the `14`-bit `MemInstFields` slice (`inst[31:26] ++ inst[14:7]`) from a `32`-bit
  instruction. -/
def sliceMemInst {var : QType → Type} {fn : QType → QType → Type}
    (inst : QExpr var fn (.bits 32)) : QEExpr var fn MemInstFields :=
  (quartz|
    let w := $inst
    { hi2      := w[31:30]
    , xretPriv := w[29:28]
    , opLo2    := w[27:26]
    , funct3   := w[14:12]
    , rd       := w[11:7] : MemInstFields })

/-- Extract the `10`-bit `WbInstFields` slice (`xretPriv ++ funct3 ++ rd`) from `MemInstFields`. -/
def sliceWbInst {var : QType → Type} {fn : QType → QType → Type}
    (mi : QExpr var fn MemInstFields) : QEExpr var fn WbInstFields :=
  (quartz|
    let m := $mi
    { xretPriv := m.xretPriv
    , funct3   := m.funct3
    , rd       := m.rd : WbInstFields })

-- 5. Wave-4 Pure Next-State Stepper (`QEExpr`, explicit top-level `rst : .bool`)

/-- Pure Wave-4 next-state stepper for `PipeStagesState` (`508` FF) with explicit top-level `rst`.
-/
def stageRegsNext {var : QType → Type} {fn : QType → QType → Type}
    (rst : QExpr var fn .bool) (st : QExpr var fn PipeStagesState)
    (arb : QExpr var fn StageArbCtrl) (dp : QExpr var fn StageDatapathIn) :
    QEExpr var fn PipeStagesState :=
  (quartz|
    let r := $rst
    let s := $st
    let a := $arb
    let d := $dp
    let ex := s.ex
    let mem := s.mem
    let wb := s.wb
    let ps := s.ptwShare

    -- Execute stage (`169` FF)
    let exValidNxt := if r then false
                      else if !a.exStuck then (a.decValid && a.decMoving)
                      else !a.exRemoveIt && ex.valid
    let exCand : ExStage :=
      { valid := exValidNxt
      , pc    := d.decodePc
      , inst  := d.decodeInst
      , isRvc := d.decodeIsRvc
      , ctrl  := d.decodeCtrl
      , rs1   := d.decodeRs1
      , rs2   := d.decodeRs2 }
    let exLat := if !a.exStuck then exCand else ex
    let exNxt : ExStage := { exLat with valid := exValidNxt }

    -- Memory stage (`221` FF)
    let memValidNxt := if r then false
                       else if !a.memStuck then (ex.valid && a.exMoving)
                       else !a.memRemoveIt && mem.valid
    let memInstCand := $sliceMemInst(ex.inst)
    let exMemCtrl   := ex.ctrl.mem
    let exWbCtrl    := exMemCtrl.wb
    let memWbCtrl : WbCtrl := { exWbCtrl with memLrsc := !d.forceDp && exWbCtrl.memLrsc }
    let memCtrlCand : MemCtrl := { exMemCtrl with wb := memWbCtrl }
    let memCand : MemStage :=
      { valid          := memValidNxt
      , pc             := ex.pc
      , inst           := memInstCand
      , ctrl           := memCtrlCand
      , rs1            := ex.rs1
      , branchDo       := d.exBranchDo
      , rfData         := if d.forceDp then d.ptwAddr else d.exAluOut
      , storeData      := d.exStoreData
      , shiftRight     := d.exShiftRight
      , branchCalcHi31 := d.exBranchCalcHi31 }
    let memLat := if !a.memStuck then memCand else mem
    let memNxt : MemStage := { memLat with valid := memValidNxt }

    -- WriteBack stage (`116` FF; `wb.pc` freezes on `wbExcValid`)
    let wbValidNxt := if r then false
                      else if !a.wbStuck then (mem.valid && a.memMoving)
                      else !a.wbRemoveIt && wb.valid
    let wbInstCand := $sliceWbInst(mem.inst)
    let wbCand : WbStage :=
      { valid     := wbValidNxt
      , pc        := mem.pc
      , inst      := wbInstCand
      , ctrl      := mem.ctrl.wb
      , rfData    := d.memRfWriteData
      , storeData := mem.storeData }
    let wbLat := if !a.wbStuck then wbCand else wb
    let wbPcNxt := if !a.wbStuck && !a.wbExcValid then mem.pc else wb.pc
    let wbNxt : WbStage := { wbLat with valid := wbValidNxt, pc := wbPcNxt }

    -- Sv32 PTW DBus-sharing flags (`2` FF)
    let psMemCand := d.forceDp && !d.dcExecRefilling && !a.exStuck
    let psMemLat  := if !a.memStuck then psMemCand else ps.mem
    let psWbLat   := if !a.wbStuck then ps.mem else ps.wb
    let psNxt : PtwDbusShare :=
      { mem := !r && psMemLat
      , wb  := !r && !d.mmuDbusRspClear && psWbLat }

    { ex := exNxt, mem := memNxt, wb := wbNxt, ptwShare := psNxt : PipeStagesState })

-- 6. Standalone Module Wrapper (`QSeqModule`)

/-- Standalone `508`-FF pipeline stage registers stepper (`QSeqModule`). -/
def qStageRegsStep : QSeqModule StageRegsStepIn PipeStagesState PipeStagesState :=
  mkSeq "vex_stage_regs_508" fun {_ _} => (quartz|
    fn vex_stage_regs_508(arg) :=
      let (st, inp) := arg
      let nxt := $stageRegsNext(inp.rst, st, inp.arb, inp.dp)
      (nxt, st))

-- 7. Exact Flop Accounting (`508` FF) & Zero-Axiom `.Wf` Certificates (`<= std3`)

theorem stageRegsState_exact_508 :
    MemInstFields.size = 14 ∧
    WbInstFields.size = 10 ∧
    WbCtrl.size = 9 ∧
    MemCtrl.size = 14 ∧
    ExCtrl.size = 39 ∧
    ExStage.size = 169 ∧
    MemStage.size = 221 ∧
    WbStage.size = 116 ∧
    PtwDbusShare.size = 2 ∧
    PipeStagesState.size = 508 ∧
    PipeStagesState.hasNoPadding = true := by decide

theorem sliceMemInst_rel {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}
    {i1 i2 : _} (hi : QExprRel Γv Γf i1 i2) :
    QEExprRel Γv Γf (sliceMemInst i1) (sliceMemInst i2) := by
  unfold sliceMemInst
  refine .letE _ hi fun _ _ => ?_
  quartz_wf_core

theorem sliceWbInst_rel {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}
    {m1 m2 : _} (hm : QExprRel Γv Γf m1 m2) :
    QEExprRel Γv Γf (sliceWbInst m1) (sliceWbInst m2) := by
  unfold sliceWbInst
  refine .letE _ hm fun _ _ => ?_
  quartz_wf_core

theorem stageRegsNext_rel {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}
    {r1 r2 s1 s2 a1 a2 d1 d2 : _}
    (hr : QExprRel Γv Γf r1 r2) (hs : QExprRel Γv Γf s1 s2)
    (ha : QExprRel Γv Γf a1 a2) (hd : QExprRel Γv Γf d1 d2) :
    QEExprRel Γv Γf (stageRegsNext r1 s1 a1 d1) (stageRegsNext r2 s2 a2 d2) := by
  unfold stageRegsNext sliceMemInst sliceWbInst
  refine .letE _ hr fun _ _ =>
    .letE _ (hs.mono (fun _ h => .tail _ h) (fun _ h => h)) fun _ _ =>
    .letE _ (ha.mono (fun _ h => .tail _ (.tail _ h)) (fun _ h => h)) fun _ _ =>
    .letE _ (hd.mono (fun _ h => .tail _ (.tail _ (.tail _ h))) (fun _ h => h)) fun _ _ => ?_
  quartz_wf_core

theorem qStageRegsStep_wf : qStageRegsStep.Wf := by
  dsimp only [QSeqModule.Wf, qStageRegsStep, mkSeq, stageRegsNext, sliceMemInst, sliceWbInst]
  quartz_wf

end

end LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.StageRegs
