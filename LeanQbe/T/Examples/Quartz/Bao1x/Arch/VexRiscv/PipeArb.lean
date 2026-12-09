/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.WfHelpers
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Types
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.EnumElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# VexRiscv Wave-3 Central Pipeline Arbitration & Commit Primitives
  (`LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.PipeArb`)

Pure RTL + `.Wf` specification of the Wave-3 central arbitration, WriteBack commit, and
priority-ordered PC-redirect kernels (Refactoring Spec v2 §2, §3):
1. `StageArbReq` / `StageControl` (`isStuck`, `isFlushed`, `removeIt`, `isMoving`, `isFiring`)
   and `fourStageArb` (`QCombModule`, plus `qPipeValid` leaf combinator).
2. `WbCommit` (`fire`, `redo`, `busExc`, `stuck`, `isXret`, `rfFire`) and `wbCommitEval`.
3. Generic `qPriorityFlow` and 5-way `jumpArb` (`wbRedo > csrTrap/xret > memBranch > exResched >
decPredict`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.PipeArb

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend (QCombModule)
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv (EnvCtrl)

public section

-- 1. Wave-3 Arbitration, Commit & Jump-Arbiter Records (`quartz_struct!`)

quartz_struct! StageArbReqRec where
  isValid     : BitVec 1
  haltItself  : BitVec 1
  haltByOther : BitVec 1
  flushIt     : BitVec 1
  flushNext   : BitVec 1
  selfRemove  : BitVec 1

quartz_struct! StageControlRec where
  isFlushed       : BitVec 1
  removeIt        : BitVec 1
  isStuckByOthers : BitVec 1
  isStuck         : BitVec 1
  isMoving        : BitVec 1
  isFiring        : BitVec 1

quartz_struct! FourStageArbInRec where
  rst : BitVec 1
  dec : StageArbReqRec
  ex  : StageArbReqRec
  mem : StageArbReqRec
  wb  : StageArbReqRec

quartz_struct! FourStageArbOutRec where
  dec          : StageControlRec
  ex           : StageControlRec
  mem          : StageControlRec
  wb           : StageControlRec
  nextExValid  : BitVec 1
  nextMemValid : BitVec 1
  nextWbValid  : BitVec 1

quartz_struct! WbCommitInRec where
  wbValid       : BitVec 1
  wbMemEn       : BitVec 1
  wbDbusSharing : BitVec 1
  wbRfWe        : BitVec 1
  wbEnvCtrl     : BitVec 3
  dcRedo        : BitVec 1
  dcWbHalt      : BitVec 1
  dcWbAccErr    : BitVec 1
  dcWbMmuExc    : BitVec 1
  dcWbUnalign   : BitVec 1

quartz_struct! WbCommitRec where
  fire   : BitVec 1
  redo   : BitVec 1
  busExc : BitVec 1
  stuck  : BitVec 1
  isXret : BitVec 1
  rfFire : BitVec 1

quartz_struct! JumpSourceRec where
  valid : BitVec 1
  pc    : BitVec 32

quartz_struct! JumpArbInRec where
  wbRedo     : JumpSourceRec
  csrTrap    : JumpSourceRec
  memBranch  : JumpSourceRec
  exResched  : JumpSourceRec
  decPredict : JumpSourceRec

quartz_struct! JumpArbOutRec where
  valid : BitVec 1
  pc    : BitVec 32

end

@[expose] public section

abbrev StageArbReq     : QType := StageArbReqRec.qtype
abbrev StageControl    : QType := StageControlRec.qtype
abbrev FourStageArbIn  : QType := FourStageArbInRec.qtype
abbrev FourStageArbOut : QType := FourStageArbOutRec.qtype
abbrev WbCommitIn      : QType := WbCommitInRec.qtype
abbrev WbCommit        : QType := WbCommitRec.qtype
abbrev JumpSource      : QType := JumpSourceRec.qtype
abbrev JumpArbIn       : QType := JumpArbInRec.qtype
abbrev JumpArbOut      : QType := JumpArbOutRec.qtype

/-! ## 2. Tier-1 `QExpr` Leaf Combinators -/

section LeafCombinators
variable {var : QType → Type} {fn : QType → QType → Type}

/-- Inter-stage `arbitration_isValid` transfer: `!rst && (inFire || (curValid && curStuck &&
  !curFlushed))`. -/
@[reducible] def qPipeValid (rst inFire curValid curStuck curFlushed : QExpr var fn .bool) :
    QExpr var fn .bool :=
  (quartz| !$rst && ($inFire || ($curValid && $curStuck && !$curFlushed)))

/-- Generic priority-ordered flow arbiter (head = highest priority).
Returns `(anyValid, highestPriorityPayload)`. -/
@[reducible] def qPriorityFlow {t : QType} (defaultVal : QExpr var fn t) :
    List (QExpr var fn .bool × QExpr var fn t) → QExpr var fn (.pair .bool t)
  | [] => (quartz| (false, $defaultVal))
  | [(v, p)] => (quartz| ($v, $p))
  | (v, p) :: rest =>
    let tail := qPriorityFlow defaultVal rest
    (quartz| ($v || ($tail).1, if $v then $p else ($tail).2))

end LeafCombinators

/-! ## 3. Tier-2 `QEExpr` Local Kernel Bodies -/

section KernelBodies
variable {var : QType → Type} {fn : QType → QType → Type}

/-- 4-stage backward-stall / backward-flush pipeline arbitrator body. -/
def fourStageArbBody (inp : QExpr var fn FourStageArbIn) : QEExpr var fn FourStageArbOut :=
  (quartz|
    let i := $inp
    let dec := i.dec; let ex := i.ex; let mem := i.mem; let wb := i.wb
    let wbFl  := wb.flushIt
    let memFl := wb.flushNext || wbFl || mem.flushIt
    let exFl  := mem.flushNext || memFl || ex.flushIt
    let decFl := ex.flushNext || exFl || dec.flushIt
    let wbRem  := wb.selfRemove  || wbFl
    let memRem := mem.selfRemove || memFl
    let exRem  := ex.selfRemove  || exFl
    let decRem := dec.selfRemove || decFl
    let wbSbo  := wb.haltByOther
    let wbSt   := wb.haltItself || wbSbo
    let memSbo := mem.haltByOther || wbSt
    let memSt  := mem.haltItself || memSbo
    let exSbo  := ex.haltByOther || memSt || wbSt
    let exSt   := ex.haltItself || exSbo
    let decSbo := dec.haltByOther || exSt || memSt || wbSt
    let decSt  := dec.haltItself || decSbo
    let decMov := !decSt && !decRem; let decFire := dec.isValid && decMov
    let exMov  := !exSt  && !exRem;  let exFire  := ex.isValid  && exMov
    let memMov := !memSt && !memRem; let memFire := mem.isValid && memMov
    let wbMov  := !wbSt  && !wbRem;  let wbFire  := wb.isValid  && wbMov
    let od : StageControl := { isFlushed := decFl, removeIt := decRem, isStuckByOthers := decSbo,
      isStuck := decSt, isMoving := decMov, isFiring := decFire }
    let oe : StageControl := { isFlushed := exFl,  removeIt := exRem,  isStuckByOthers := exSbo,
      isStuck := exSt,  isMoving := exMov,  isFiring := exFire }
    let om : StageControl := { isFlushed := memFl, removeIt := memRem, isStuckByOthers := memSbo,
      isStuck := memSt, isMoving := memMov, isFiring := memFire }
    let ow : StageControl := { isFlushed := wbFl,  removeIt := wbRem,  isStuckByOthers := wbSbo,
      isStuck := wbSt,  isMoving := wbMov,  isFiring := wbFire }
    { dec := od, ex := oe, mem := om, wb := ow
    , nextExValid  := $qPipeValid(i.rst, decFire, ex.isValid,  exSt,  exRem)
    , nextMemValid := $qPipeValid(i.rst, exFire,  mem.isValid, memSt, memRem)
    , nextWbValid  := $qPipeValid(i.rst, memFire, wb.isValid,  wbSt,  wbRem)
    : FourStageArbOut })

/-- Single-source-of-truth WriteBack commit/redo/exception/stall/xret classifier. -/
def wbCommitBody (inp : QExpr var fn WbCommitIn) : QEExpr var fn WbCommit :=
  (quartz|
    let i := $inp
    let memActive := i.wbValid && i.wbMemEn
    let redo      := memActive && i.dcRedo
    let busExc    := memActive && !i.dcRedo && (i.dcWbAccErr || i.dcWbMmuExc || i.dcWbUnalign)
    let stuck     := i.dcWbHalt && (memActive || i.wbDbusSharing)
    let isXret    := i.wbValid && (i.wbEnvCtrl == EnvCtrl.xret)
    let fire      := i.wbValid && !(redo || busExc || stuck)
    let rfFire    := fire && i.wbRfWe
    { fire := fire, redo := redo, busExc := busExc, stuck := stuck, isXret := isXret,
      rfFire := rfFire : WbCommit })

/-- 5-way PC-redirect priority arbiter (`wbRedo > csrTrap/xret > memBranch > exResched >
  decPredict`).
-/
def jumpArbBody (inp : QExpr var fn JumpArbIn) : QEExpr var fn JumpArbOut :=
  (quartz|
    let i := $inp
    let sel := $(qPriorityFlow (quartz| i.decPredict.pc)
      [ ((quartz| i.wbRedo.valid),     (quartz| i.wbRedo.pc))
      , ((quartz| i.csrTrap.valid),    (quartz| i.csrTrap.pc))
      , ((quartz| i.memBranch.valid),  (quartz| i.memBranch.pc))
      , ((quartz| i.exResched.valid),  (quartz| i.exResched.pc))
      , ((quartz| i.decPredict.valid), (quartz| i.decPredict.pc)) ])
    { valid := sel.1, pc := sel.2 : JumpArbOut })

end KernelBodies

/-! ## 4. Tier-3 `QCombModule` Kernels, `.Wf` Proofs & `hasNoPadding` Checks (`<= std3`) -/

/-- Wave-3 4-stage backward-stall / backward-flush pipeline arbitrator (`QFns` / `QCombModule`). -/
def fourStageArb : QCombModule FourStageArbIn FourStageArbOut :=
  mkCombE "four_stage_arb" fun inpVar => fourStageArbBody (.var inpVar)

/-- Wave-3 WriteBack commit/redo/exception/stall/xret classifier (`QFns` / `QCombModule`). -/
def wbCommitEval : QCombModule WbCommitIn WbCommit :=
  mkCombE "wb_commit_eval" fun inpVar => wbCommitBody (.var inpVar)

/-- Wave-3 5-way PC-redirect priority arbiter (`QFns` / `QCombModule`). -/
def jumpArb : QCombModule JumpArbIn JumpArbOut :=
  mkCombE "jump_arb" fun inpVar => jumpArbBody (.var inpVar)

theorem fourStageArb_wf : fourStageArb.Wf := by
  unfold QCombModule.Wf fourStageArb mkCombE fourStageArbBody; quartz_wf

theorem wbCommitEval_wf : wbCommitEval.Wf := by
  unfold QCombModule.Wf wbCommitEval mkCombE wbCommitBody; quartz_wf

theorem jumpArb_wf : jumpArb.Wf := by
  unfold QCombModule.Wf jumpArb mkCombE jumpArbBody; quartz_wf

theorem pipeArb_types_noPadding :
    StageArbReq.wf = true ∧ StageArbReq.hasNoPadding = true ∧ StageArbReq.size = 6 ∧
    StageControl.wf = true ∧ StageControl.hasNoPadding = true ∧ StageControl.size = 6 ∧
    FourStageArbIn.wf = true ∧ FourStageArbIn.hasNoPadding = true ∧ FourStageArbIn.size = 25 ∧
    FourStageArbOut.wf = true ∧ FourStageArbOut.hasNoPadding = true ∧ FourStageArbOut.size = 27 ∧
    WbCommitIn.wf = true ∧ WbCommitIn.hasNoPadding = true ∧ WbCommitIn.size = 12 ∧
    WbCommit.wf = true ∧ WbCommit.hasNoPadding = true ∧ WbCommit.size = 6 ∧
    JumpSource.wf = true ∧ JumpSource.hasNoPadding = true ∧ JumpSource.size = 33 ∧
    JumpArbIn.wf = true ∧ JumpArbIn.hasNoPadding = true ∧ JumpArbIn.size = 165 ∧
    JumpArbOut.wf = true ∧ JumpArbOut.hasNoPadding = true ∧ JumpArbOut.size = 33 := by
  decide

end

end LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.PipeArb
