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
# VexRiscv DBus AXI4 Master Bridge (`LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.DbusAxi`)

Pure architectural Quartz V2 RTL specification for the `188`-flop `DataCache.io_mem ↔ dBusAxi`
AXI4 master bridge (split cleanly out of `LsuDcache.lean` per Spec v2 §2):

- **State (`DbusAxiState`, `188` FF, `hasNoPadding = true`):**
  `m2s` (`74`b skid stage) + `s2m` (`74`b output stage) + `pendingWrites` (`3`b) +
  `inBurst` (`1`b) + `forkAddrEn` (`1`b) + `forkDataEn` (`1`b) + `rsp` (`34`b).
- **Decomposed Stream/Handshake Helpers (`QEExpr`):**
  `haltWhen` (write-before-read ordering fence `pendingWrites != 0`), `stepFork2`,
  `stepM2sPipe`, `stepS2mPipe`, with explicit top-level `rst : .bool` (Decision 13).
- **4-Wave Composition Exports:**
    - Wave-1 Moore outputs: `dbusAxiMooreOut` (`cmdReady`, `rsp`) and `dbusAxiFullOut` (`193`b
    AXI/DBus).
  - Wave-4 next-state: `dbusAxiNext` (explicit `rst : .bool`) and `dbusAxiStep`.

Strictly RTL + `.Wf` proofs only (functional/protocol proofs live in
`LeanQbe.T.Examples.Quartz.Bao1x.Verify/`).
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.DbusAxi

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend (QCombModule)
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch

public section

-- 1. Structured DBus / AXI4 Master Bridge Types (`quartz_struct!`, camelCase)

quartz_struct! AxiWPayloadRec where
  data : BitVec 32
  strb : BitVec 4
  last : BitVec 1

quartz_struct! DbusCmdPayloadRec where
  wr      : BitVec 1
  address : BitVec 32
  data    : BitVec 32
  mask    : BitVec 4
  size    : BitVec 3
  last    : BitVec 1

quartz_struct! DbusCmdStageRec where
  valid   : BitVec 1
  payload : DbusCmdPayloadRec

quartz_struct! DbusRspRec where
  valid : BitVec 1
  error : BitVec 1
  data  : BitVec 32

quartz_struct! DbusAxiInRec where
  cmdValid   : BitVec 1
  cmdPayload : DbusCmdPayloadRec
  awReady    : BitVec 1
  wReady     : BitVec 1
  bValid     : BitVec 1
  arReady    : BitVec 1
  rValid     : BitVec 1
  rResp      : BitVec 2
  rData      : BitVec 32

quartz_struct! DbusAxiStateRec where
  m2s           : DbusCmdStageRec
  s2m           : DbusCmdStageRec
  pendingWrites : BitVec 3
  inBurst       : BitVec 1
  forkAddrEn    : BitVec 1
  forkDataEn    : BitVec 1
  rsp           : DbusRspRec

quartz_struct! DbusAxiAddrOutRec where
  valid : BitVec 1
  id    : BitVec 1
  addr  : BitVec 32
  len   : BitVec 8
  size  : BitVec 3
  burst : BitVec 2
  lock  : BitVec 1
  cache : BitVec 4
  prot  : BitVec 3
  qos   : BitVec 4

quartz_struct! DbusAxiMooreOutRec where
  cmdReady : BitVec 1
  rsp      : DbusRspRec

quartz_struct! DbusAxiOutRec where
  cmdReady    : BitVec 1
  rsp         : DbusRspRec
  axiAw       : DbusAxiAddrOutRec
  axiWValid   : BitVec 1
  axiWPayload : AxiWPayloadRec
  axiBReady   : BitVec 1
  axiAr       : DbusAxiAddrOutRec
  axiRReady   : BitVec 1

quartz_struct! Fork2StepOutRec where
  addrFire       : BitVec 1
  dataFire       : BitVec 1
  forkReady      : BitVec 1
  forkAddrEnNext : BitVec 1
  forkDataEnNext : BitVec 1

end

@[expose] public section

abbrev AxiWPayload     : QType := AxiWPayloadRec.qtype
abbrev DbusCmdPayload  : QType := DbusCmdPayloadRec.qtype
abbrev DbusCmdStage    : QType := DbusCmdStageRec.qtype
abbrev DbusRsp         : QType := DbusRspRec.qtype
abbrev DbusAxiIn       : QType := DbusAxiInRec.qtype
abbrev DbusAxiState    : QType := DbusAxiStateRec.qtype
abbrev DbusAxiAddrOut  : QType := DbusAxiAddrOutRec.qtype
abbrev DbusAxiMooreOut : QType := DbusAxiMooreOutRec.qtype
abbrev DbusAxiOut      : QType := DbusAxiOutRec.qtype
abbrev Fork2StepOut    : QType := Fork2StepOutRec.qtype

/-! ## 2. Decomposed Stream & Handshake Combinators (`QExpr` / `QEExpr`) -/

section Helpers
variable {var : QType → Type} {fn : QType → QType → Type}

/-- Write-before-read ordering fence (`haltWhen`): stalls writes when `pendingWrites == 7`
and stalls reads whenever any prior write is still unacknowledged (`pendingWrites != 0`). -/
@[reducible] def haltWhen (s2mValid isWr : QExpr var fn .bool)
    (pendingWrites : QExpr var fn (.bits 3)) : QExpr var fn .bool :=
  (quartz| $s2mValid && !(if $isWr then ($pendingWrites == 7#3) else ($pendingWrites != 0#3)))

/-- 2-way AXI4 `AW/AR` + `W` fork handshake (`StreamFork2` enable latches). -/
def stepFork2 (rst canIssue forkAddrEn forkDataEn addrReady dataReady : QExpr var fn .bool) :
    QEExpr var fn Fork2StepOut :=
  (quartz|
    let forkReady := (!$forkAddrEn || $addrReady) && (!$forkDataEn || $dataReady)
    let addrFire  := $canIssue && $forkAddrEn && $addrReady
    let dataFire  := $canIssue && $forkDataEn && $dataReady
    { addrFire       := addrFire,
      dataFire       := dataFire,
      forkReady      := forkReady,
      forkAddrEnNext := $rst || forkReady || ($forkAddrEn && !addrFire),
      forkDataEnNext := $rst || forkReady || ($forkDataEn && !dataFire) : Fork2StepOut })

/-- Master-to-slave (`m2s`) 1-slot skid stage update. -/
def stepM2sPipe (rst cmdValid s2mReady : QExpr var fn .bool)
    (cmdPayload : QExpr var fn DbusCmdPayload)
    (m2s : QExpr var fn DbusCmdStage) : QEExpr var fn DbusCmdStage :=
  (quartz|
    let s1Valid := $cmdValid || $m2s.valid
    { valid   := !$rst && s1Valid && !$s2mReady,
      payload := if !$m2s.valid then $cmdPayload else $m2s.payload : DbusCmdStage })

/-- Slave-to-master (`s2m`) output pipeline stage update (CEC-safe `s2m.valid` rewrite). -/
def stepS2mPipe (rst cmdValid beatFire s2mReady : QExpr var fn .bool)
    (cmdPayload : QExpr var fn DbusCmdPayload)
    (m2s s2m : QExpr var fn DbusCmdStage) : QEExpr var fn DbusCmdStage :=
  (quartz|
    let s1Valid := $cmdValid || $m2s.valid
    { valid   := !$rst && (s1Valid || ($s2m.valid && !$beatFire)),
      payload :=
        if $s2mReady then (if $m2s.valid then $m2s.payload else $cmdPayload) else $s2m.payload
          : DbusCmdStage })

/-- Build full `193`-bit AXI4/DBus Moore outputs directly from start-of-cycle `DbusAxiState`. -/
def dbusAxiFullOutBody (st : QExpr var fn DbusAxiState) : QEExpr var fn DbusAxiOut :=
  (quartz|
    let s := $st; let sPay := s.s2m.payload
    let canIssue  := $haltWhen(s.s2m.valid, sPay.wr, s.pendingWrites)
    let addrIssue := canIssue && s.forkAddrEn && !s.inBurst
    let awValid   := addrIssue && sPay.wr
    let arValid   := addrIssue && !sPay.wr
    let wValid    := canIssue && s.forkDataEn && sPay.wr
    let awOut : DbusAxiAddrOut := {
      valid := awValid, id := false, addr := sPay.address,
      len := if sPay.size == 5#3 then 7#8 else 0#8,
      size := 2#3, burst := 1#2, lock := false, cache := 0xF#4, prot := 2#3, qos := 0#4
    }
    let arOut := { awOut with valid := arValid }
    let wPay  : AxiWPayload := { data := sPay.data, strb := sPay.mask, last := sPay.last }
    { cmdReady := !s.m2s.valid, rsp := s.rsp,
      axiAw := awOut, axiWValid := wValid, axiWPayload := wPay,
      axiBReady := true, axiAr := arOut, axiRReady := true : DbusAxiOut })

/-- Pure Wave-4 next-state transition (`188` FF) with explicit top-level `rst : .bool`. -/
def dbusAxiNextBody (rst : QExpr var fn .bool)
    (st : QExpr var fn DbusAxiState) (inp : QExpr var fn DbusAxiIn) :
    QEExpr var fn DbusAxiState :=
  (quartz|
    let s := $st; let i := $inp
    let m2s := s.m2s; let s2m := s.s2m; let sPay := s2m.payload
    let canIssue := $haltWhen(s2m.valid, sPay.wr, s.pendingWrites)
    let addrRdy  := s.inBurst || (if sPay.wr then i.awReady else i.arReady)
    let dataRdy  := !sPay.wr || i.wReady
    let fk       := $stepFork2($rst, canIssue, s.forkAddrEn, s.forkDataEn, addrRdy, dataRdy)
    let beatFire := canIssue && fk.forkReady
    let s2mReady := !s2m.valid || beatFire
    let m2sNext  := $stepM2sPipe($rst, i.cmdValid, s2mReady, i.cmdPayload, m2s)
    let s2mNext  := $stepS2mPipe($rst, i.cmdValid, beatFire, s2mReady, i.cmdPayload, m2s, s2m)
    let wrIssued := beatFire && sPay.wr
    let pendStep := $qStepUpDown(s.pendingWrites, wrIssued, i.bValid)
    let rspNext  : DbusRsp :=
      { valid := !$rst && i.rValid, error := i.rResp != 0#2, data := i.rData }
    { m2s           := m2sNext,
      s2m           := s2mNext,
      pendingWrites := if $rst then 0#3 else pendStep,
      inBurst       :=
        !$rst && (s.inBurst || fk.addrFire) && !(canIssue && s.forkAddrEn && sPay.last),
      forkAddrEn    := fk.forkAddrEnNext,
      forkDataEn    := fk.forkDataEnNext,
      rsp           := rspNext : DbusAxiState })

end Helpers

/-! ## 3. Wave-1 Moore Outputs & Wave-4 Next-State Modules (`QFns`) -/

/-- **Wave-1 Moore Projection (`cmdReady`, `rsp`):** 35-bit zero-input-dependency view for
  `DataCache`. -/
def dbusAxiMooreOut : QCombModule DbusAxiState DbusAxiMooreOut :=
  mkCombE "DbusAxiMooreOut" fun st =>
    (quartz| { cmdReady := !st.m2s.valid, rsp := st.rsp : DbusAxiMooreOut })

/-- **Wave-1 Full AXI4/DBus Moore Projection (`193`b):** zero-input-dependency AXI master outputs.
-/
def dbusAxiFullOut : QCombModule DbusAxiState DbusAxiOut :=
  mkCombE "DbusAxiFullOut" fun st => dbusAxiFullOutBody (quartz| st)

/-- **Wave-4 Next-State Module (`188` FF):** explicit `rst : .bool`, `(rst, (st, inp)) ↦ st'`. -/
def dbusAxiNext : QCombModule (.pair .bool (.pair DbusAxiState DbusAxiIn)) DbusAxiState :=
  mkCombE "DbusAxiNext" fun arg =>
    (quartz|
      let rst := arg.1; let st := arg.2.1; let inp := arg.2.2
      $(dbusAxiNextBody (quartz| rst) (quartz| st) (quartz| inp)))

/-- **Combined Step (`QFns`):** `(rst, (st, inp)) ↦ (st', out)` composing `dbusAxiNext` and
  `dbusAxiFullOut`. -/
def dbusAxiStep
  : QCombModule (.pair .bool (.pair DbusAxiState DbusAxiIn)) (.pair DbusAxiState DbusAxiOut) where
  name := "DbusAxiStep"
  body := fun _ _ =>
    (quartz|
      let fn nextFn (a : .pair .bool (.pair DbusAxiState DbusAxiIn)) : DbusAxiState :=
        $(dbusAxiNextBody (quartz| a.1) (quartz| a.2.1) (quartz| a.2.2))
      let fn outFn (s : DbusAxiState) : DbusAxiOut :=
        $(dbusAxiFullOutBody (quartz| s))
      fn step (arg : .pair .bool (.pair DbusAxiState DbusAxiIn)) : .pair DbusAxiState DbusAxiOut :=
        (nextFn(arg), outFn(arg.2.1)))

/-! ## 4. Zero-Axiom Dimensions & PHOAS `.Wf` Certificates (`<= std3`) -/

theorem dbusAxi_dims :
    DbusAxiState.size = 188 ∧ DbusAxiState.hasNoPadding = true ∧
    DbusAxiIn.size = 113 ∧ DbusAxiMooreOut.size = 35 ∧ DbusAxiOut.size = 193 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem dbusAxiMooreOut_wf : dbusAxiMooreOut.Wf := by
  dsimp only [QCombModule.Wf, dbusAxiMooreOut, mkCombE]; quartz_wf

theorem dbusAxiFullOut_wf : dbusAxiFullOut.Wf := by
  dsimp only [QCombModule.Wf, dbusAxiFullOut, mkCombE, dbusAxiFullOutBody]; quartz_wf

theorem dbusAxiNext_wf : dbusAxiNext.Wf := by
  dsimp only [QCombModule.Wf, dbusAxiNext, mkCombE, dbusAxiNextBody,
    stepFork2, stepM2sPipe, stepS2mPipe]
  quartz_wf

theorem dbusAxiStep_wf : dbusAxiStep.Wf := by
  dsimp only [QCombModule.Wf, dbusAxiStep, dbusAxiNextBody, dbusAxiFullOutBody,
    stepFork2, stepM2sPipe, stepS2mPipe]
  quartz_wf

end

end LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.DbusAxi
