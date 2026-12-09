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
# VexRiscv Debug & IEEE 1149.1 JTAG Subsystem — 3-Clock-Domain V2 Architecture
(`LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Debug`)

Clean Wave-3 / Spec v2 (`412`-FF) 3-clock-domain architectural RTL + `.Wf` proofs only:
1. **`DebugAclkState` (`327` FF, `aclk↑`):**
   - `DebugPluginState` (`171` FF, `breakpoints : QVec HwBreakpointRec 4`),
   - `SystemDebuggerState` (`80` FF),
   - `JtagBridgeAclkState` (`40` FF = `ToggleSyncDstState` `6` + `JtagRspChan` `34`),
     - `DebugInjectState` (`36` FF = `injectFsm : InjectFsm` `3` + `stepInhibit` `1` + `injectInst`
     `32`).
2. **`JtagTckPosState` (`84` FF, `tck↑`):**
   - `JtagTapPosState` (`81` FF = TAP minus `tdoReg`),
   - `ToggleSyncSrcState` (`3` FF = `target` `1` + `data` `2`).
3. **`JtagTckNegState` (`1` FF, `tck↓`):**
   - `tdoReg` (`1` FF).

Provides:
  - Wave-1 Moore projection `debugAclkMooreOut` (`cpuCtrl`, `breakpoints`, `inject`, `busCmd`,
  `debugResetOut`),
- Three **tick-free** domain steppers (`stepDebugAclk`, `stepJtagTckPos`, `stepJtagTckNeg`),
- Thin 3-domain tick wrapper `debugJtagTickWrap`,
- Exact `412`-FF `hasNoPadding` check (`debugState_exact_412`) and `.Wf` proofs (`<= std3`).

All Spec v2 §5 CEC guardrails are preserved verbatim (`instructionShift` shifting during
`isDrShift`,
`tdoUnbuf` defaulting to `bypass`, twin `bypass`/`writeData` flops, `InjectFsm.reserved5..7`
self-loop, and `injectInst` updating on `sysDbgData`).
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Debug

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend (QCombModule)
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch

public section

/-! ## 1. Totalized Hardware Enumerations (`quartz_enum!`) -/

-- IEEE 1149.1 JTAG TAP Controller 16-state FSM encoding (total across all 4-bit encodings).
quartz_enum! (width := 4) TapState where
  | reset     := 0
  | idle      := 1
  | irSelect  := 2
  | irCapture := 3
  | irShift   := 4
  | irExit1   := 5
  | irPause   := 6
  | irExit2   := 7
  | irUpdate  := 8
  | drSelect  := 9
  | drCapture := 10
  | drShift   := 11
  | drExit1   := 12
  | drPause   := 13
  | drExit2   := 14
  | drUpdate  := 15

-- JTAG 4-bit Instruction Register opcodes (instruction register itself holds arbitrary BitVec 4).
quartz_enum! (width := 4) JtagIr where
  | idcode := 1
  | write  := 2
  | read   := 3
  | bypass := 15

-- Totalized 3-bit Debug Instruction Injection FSM (`reserved5..7` preserve silicon self-loop).
quartz_enum! (width := 3) InjectFsm where
  | idle      := 0
  | wait1     := 1
  | wait2     := 2
  | issue     := 3
  | ack       := 4
  | reserved5 := 5
  | reserved6 := 6
  | reserved7 := 7

/-! ## 2. Structured Boundary & 3-Domain State Records (`quartz_struct!`, `camelCase`) -/

quartz_struct! HwBreakpointRec where
  valid : BitVec 1
  pcHi  : BitVec 31

quartz_struct! DebugCoreCtrlRec where
  debugUsed     : BitVec 1
  disableEbreak : BitVec 1
  godmode       : BitVec 1
  haltIt        : BitVec 1
  stepIt        : BitVec 1

quartz_struct! JtagDataPinsInRec where
  tms : BitVec 1
  tdi : BitVec 1

quartz_struct! JtagTicksInRec where
  tickTckPos  : BitVec 1
  tickTckNeg  : BitVec 1
  tickAclkPos : BitVec 1

quartz_struct! JtagCmdPayloadRec where
  last     : BitVec 1
  fragment : BitVec 1

quartz_struct! JtagCmdChanRec where
  valid   : BitVec 1
  payload : JtagCmdPayloadRec

quartz_struct! JtagRspChanRec where
  valid : BitVec 1
  error : BitVec 1
  data  : BitVec 32

quartz_struct! DebugBusCmdRec where
  addrWord : BitVec 6
  data     : BitVec 32
  wr       : BitVec 1
  valid    : BitVec 1

quartz_struct! DbgWriteRec where
  wrFlags00 : BitVec 1
  wrInject04 : BitVec 1
  wrBpBank  : BitVec 1
  bpIdx     : BitVec 2
  data      : BitVec 32
  valid     : BitVec 1
  wr        : BitVec 1
  addrLo    : BitVec 1

quartz_struct! DebugMemRspRec where
  valid : BitVec 1
  data  : BitVec 32

quartz_struct! DebugFetchStatusRec where
  decompBufValid : BitVec 1
  decompThrow2b  : BitVec 1
  ibusM2sPay1    : BitVec 1
  ibusM2sValid   : BitVec 1
  icacheMiss     : BitVec 1
  icacheData1716 : BitVec 2
  icacheError    : BitVec 1
  icacheMmuExc   : BitVec 1
  icacheMmuRefill : BitVec 1

quartz_struct! DebugDcacheWbInRec where
  dcacheWbData   : BitVec 32
  dcacheWbExclOk : BitVec 1

quartz_struct! DebugPipeCtrlInRec where
  execEbreak    : BitVec 1
  execPc        : BitVec 32
  execValid     : BitVec 1
  wbValid       : BitVec 1
  memValid      : BitVec 1
  ibusSt1Valid  : BitVec 1

quartz_struct! DebugWbDatapathInRec where
  wbFunct3    : BitVec 3
  mulResLo51  : BitVec 51
  mulResHi32  : BitVec 32
  mulResSign65 : BitVec 1
  wbAesCalc   : BitVec 32
  wbIsAes     : BitVec 1
  wbIsMul     : BitVec 1
  wbMemEn     : BitVec 1
  wbMemLrsc   : BitVec 1
  wbMemWr     : BitVec 1
  wbRegWdata  : BitVec 32

quartz_struct! DebugCoreTapInRec where
  fetch    : DebugFetchStatusRec
  dcacheWb : DebugDcacheWbInRec
  pipe     : DebugPipeCtrlInRec
  wb       : DebugWbDatapathInRec

-- Domain 1 (`aclk↑`): `DebugPluginState` (171 FF)
quartz_struct! DebugPluginStateRec where
  breakpoints    : QVec HwBreakpointRec 4
  busReadDataReg : BitVec 32
  debugUsed      : BitVec 1
  disableEbreak  : BitVec 1
  godmode        : BitVec 1
  haltIt         : BitVec 1
  haltedByBreak  : BitVec 1
  isPipBusy      : BitVec 1
  resetIt        : BitVec 1
  resetItRegNext : BitVec 1
  stepIt         : BitVec 1
  busCmdFireReg  : BitVec 1
  readDataLoSel  : BitVec 1

-- Domain 1 (`aclk↑`): `SystemDebuggerState` (80 FF)
quartz_struct! SystemDebuggerStateRec where
  dataShifter   : BitVec 67
  headerShifter : BitVec 8
  counter       : BitVec 3
  dataLoaded    : BitVec 1
  headerLoaded  : BitVec 1

-- Domain 1 (`aclk↑`): `ToggleSync` destination side (6 FF)
quartz_struct! ToggleSyncDstStateRec where
  buf0       : BitVec 1
  buf1       : BitVec 1
  hit        : BitVec 1
  m2sValid   : BitVec 1
  m2sPayload : JtagCmdPayloadRec

-- Domain 1 (`aclk↑`): `JtagBridge` aclk-domain state (40 FF = 6 + 34)
quartz_struct! JtagBridgeAclkStateRec where
  flowCcDst : ToggleSyncDstStateRec
  rsp       : JtagRspChanRec

-- Domain 1 (`aclk↑`): `DebugInjectState` (36 FF = 3 + 1 + 32)
quartz_struct! DebugInjectStateRec where
  injectFsm   : InjectFsm
  stepInhibit : BitVec 1
  injectInst  : BitVec 32

-- Domain 1 (`aclk↑`) Aggregate: `DebugAclkState` (327 FF = 171 + 80 + 40 + 36)
quartz_struct! DebugAclkStateRec where
  plugin   : DebugPluginStateRec
  sysDbg   : SystemDebuggerStateRec
  jtagAclk : JtagBridgeAclkStateRec
  inject   : DebugInjectStateRec

-- Domain 2 (`tck↑`): `JtagTapPosState` (81 FF = 82-FF TAP minus 1-FF tdoReg)
quartz_struct! JtagTapPosStateRec where
  fsmState         : TapState
  instruction      : BitVec 4
  instructionShift : BitVec 4
  bypass           : BitVec 1
  idcodeShifter    : BitVec 32
  readShifter      : BitVec 34
  writeData        : BitVec 1
  writeValid       : BitVec 1

-- Domain 2 (`tck↑`): `ToggleSync` source side (3 FF = 1 + 2)
quartz_struct! ToggleSyncSrcStateRec where
  target : BitVec 1
  data   : JtagCmdPayloadRec

-- Domain 2 (`tck↑`) Aggregate: `JtagTckPosState` (84 FF = 81 + 3)
quartz_struct! JtagTckPosStateRec where
  tap       : JtagTapPosStateRec
  flowCcSrc : ToggleSyncSrcStateRec

-- Domain 3 (`tck↓`) Aggregate: `JtagTckNegState` (1 FF)
quartz_struct! JtagTckNegStateRec where
  tdoReg : BitVec 1

-- Full 3-Domain State Aggregate: `DebugState` (412 FF = 327 + 84 + 1)
quartz_struct! DebugStateRec where
  aclk   : DebugAclkStateRec
  tckPos : JtagTckPosStateRec
  tckNeg : JtagTckNegStateRec

-- Wave-1 Moore View of `DebugAclkState`
quartz_struct! DebugAclkMooreOutRec where
  cpuCtrl       : DebugCoreCtrlRec
  breakpoints   : QVec HwBreakpointRec 4
  inject        : DebugInjectStateRec
  busCmd        : DebugBusCmdRec
  debugResetOut : BitVec 1
  rsp           : JtagRspChanRec

-- Tick-Free Domain Inputs & Outputs
quartz_struct! DebugAclkInRec where
  rst         : BitVec 1
  debugReset  : BitVec 1
  flowCcSrc   : ToggleSyncSrcStateRec
  core        : DebugCoreTapInRec
  decIsStuck  : BitVec 1
  decIsFiring : BitVec 1

quartz_struct! DebugAclkOutRec where
  moore         : DebugAclkMooreOutRec
  busCmdReady   : BitVec 1
  busRsp        : DebugMemRspRec

quartz_struct! JtagTckPosInRec where
  jtag : JtagDataPinsInRec
  rsp  : JtagRspChanRec

quartz_struct! JtagTckNegInRec where
  tap : JtagTapPosStateRec

quartz_struct! DebugInRec where
  ticks       : JtagTicksInRec
  jtag        : JtagDataPinsInRec
  rst         : BitVec 1
  debugReset  : BitVec 1
  core        : DebugCoreTapInRec
  decIsStuck  : BitVec 1
  decIsFiring : BitVec 1

quartz_struct! DebugOutRec where
  ioJtagTdo     : BitVec 1
  moore         : DebugAclkMooreOutRec
  busCmdReady   : BitVec 1
  busRsp        : DebugMemRspRec

end

@[expose] public section

/-- Architectural (reachable) states of `InjectFsm` (`idle` .. `ack`). -/
def InjectFsm.isArch : InjectFsm → Prop
  | .reserved5 | .reserved6 | .reserved7 => False
  | _ => True

abbrev HwBreakpoint        : QType := HwBreakpointRec.qtype
abbrev DebugCoreCtrl       : QType := DebugCoreCtrlRec.qtype
abbrev JtagDataPinsIn      : QType := JtagDataPinsInRec.qtype
abbrev JtagTicksIn         : QType := JtagTicksInRec.qtype
abbrev JtagCmdPayload      : QType := JtagCmdPayloadRec.qtype
abbrev JtagCmdChan         : QType := JtagCmdChanRec.qtype
abbrev JtagRspChan         : QType := JtagRspChanRec.qtype
abbrev DebugBusCmd         : QType := DebugBusCmdRec.qtype
abbrev DbgWrite            : QType := DbgWriteRec.qtype
abbrev DebugMemRsp         : QType := DebugMemRspRec.qtype
abbrev DebugFetchStatus    : QType := DebugFetchStatusRec.qtype
abbrev DebugDcacheWbIn     : QType := DebugDcacheWbInRec.qtype
abbrev DebugPipeCtrlIn     : QType := DebugPipeCtrlInRec.qtype
abbrev DebugWbDatapathIn   : QType := DebugWbDatapathInRec.qtype
abbrev DebugCoreTapIn      : QType := DebugCoreTapInRec.qtype
abbrev DebugPluginState    : QType := DebugPluginStateRec.qtype
abbrev SystemDebuggerState : QType := SystemDebuggerStateRec.qtype
abbrev ToggleSyncDstState  : QType := ToggleSyncDstStateRec.qtype
abbrev JtagBridgeAclkState : QType := JtagBridgeAclkStateRec.qtype
abbrev DebugInjectState    : QType := DebugInjectStateRec.qtype
abbrev DebugAclkState      : QType := DebugAclkStateRec.qtype
abbrev JtagTapPosState     : QType := JtagTapPosStateRec.qtype
abbrev ToggleSyncSrcState  : QType := ToggleSyncSrcStateRec.qtype
abbrev JtagTckPosState     : QType := JtagTckPosStateRec.qtype
abbrev JtagTckNegState     : QType := JtagTckNegStateRec.qtype
abbrev DebugState        : QType := DebugStateRec.qtype
abbrev DebugAclkMooreOut   : QType := DebugAclkMooreOutRec.qtype
abbrev DebugAclkIn         : QType := DebugAclkInRec.qtype
abbrev DebugAclkOut        : QType := DebugAclkOutRec.qtype
abbrev JtagTckPosIn        : QType := JtagTckPosInRec.qtype
abbrev JtagTckNegIn        : QType := JtagTckNegInRec.qtype
abbrev DebugIn           : QType := DebugInRec.qtype
abbrev DebugOut          : QType := DebugOutRec.qtype

def jtagIdcodeVal : BitVec 32 := 0x10001FFF#32

/-! ## 3. Tier-1 Leaf Combinators (`QExpr`) -/

section LeafCombinators
variable {var : QType → Type} {fn : QType → QType → Type}

/-- Clock-enable register update (`en` selects `nxt`, else holds `cur`). -/
@[reducible] def qRegEn {t : QType} (en : QExpr var fn .bool)
    (cur nxt : QExpr var fn t) : QExpr var fn t :=
  (quartz| if $en then $nxt else $cur)

/-- Synchronous-reset register update (`rst` selects `rstVal`, else `nxt`). -/
@[reducible] def qRegRst {t : QType} (rst : QExpr var fn .bool)
    (rstVal nxt : QExpr var fn t) : QExpr var fn t :=
  (quartz| if $rst then $rstVal else $nxt)

/-- Clear-dominant synchronous control flag with explicit synchronous reset. -/
@[reducible] def stepCtrlFlag (rst set clr cur : QExpr var fn .bool) : QExpr var fn .bool :=
  (quartz| !$rst && (($cur || $set) && !$clr))

/-- Hardware breakpoint single-entry comparator (`bp.valid && (bp.pcHi == pc[31:1])`). -/
@[reducible] def bpHit (bp : QExpr var fn HwBreakpoint) (pc : QExpr var fn (.bits 32)) :
    QExpr var fn .bool :=
  (quartz| ($bp).valid && (($bp).pcHi == ($pc)[31:1]))

/-- Hardware breakpoint hit across all 4 entries in `QVec HwBreakpointRec 4`. -/
@[reducible] def anyBpHit (bps : QExpr var fn (.array HwBreakpoint 4))
    (pc : QExpr var fn (.bits 32)) : QExpr var fn .bool :=
  qOrs [ bpHit (quartz| ($bps)[0#2]) pc, bpHit (quartz| ($bps)[1#2]) pc
       , bpHit (quartz| ($bps)[2#2]) pc, bpHit (quartz| ($bps)[3#2]) pc ]

end LeafCombinators

/-! ## 4. Tier-2 Local Stage & Domain Bodies (`QEExpr`) -/

/-- Moore packet extractor from `SystemDebuggerState` (`dataShifter` + `headerShifter` +
  `dataLoaded`). -/
def dbgPacketOf {var fn} (sd : QExpr var fn SystemDebuggerState) : QEExpr var fn DebugBusCmd :=
  (quartz|
    let s := $sd
    { addrWord := s.dataShifter[7:2],
      data     := s.dataShifter[63:32],
      wr       := s.dataShifter[64],
      valid    := s.dataLoaded && (s.headerShifter == 0#8) : DebugBusCmd })

/-- Typed decode of `DebugBusCmd` into `DbgWrite` strobes (`0x00` flags, `0x04` inject, `0x10..0x1C`
  BPs). -/
def dbgWriteOf {var fn} (cmd : QExpr var fn DebugBusCmd) : QEExpr var fn DbgWrite :=
  (quartz|
    let c := $cmd
    let isWr := c.valid && c.wr
    { wrFlags00  := isWr && (c.addrWord == 0#6),
      wrInject04 := isWr && (c.addrWord == 1#6),
      wrBpBank   := isWr && (c.addrWord[5:2] == 4#4),
      bpIdx      := c.addrWord[1:0],
      data       := c.data,
      valid      := c.valid,
      wr         := c.wr,
      addrLo     := c.addrWord[0] : DbgWrite })

/-- Single `match`-based IEEE 1149.1 16-state TAP FSM transition (`TapState × tms → TapState`). -/
def tapFsmNext {var fn} (fsm : QExpr var fn (.bits 4)) (tms : QExpr var fn .bool) :
    QEExpr var fn (.bits 4) :=
  (quartz|
    let t := $tms
    match $fsm with
    | TapState.reset     => if t then TapState.reset    else TapState.idle
    | TapState.idle      => if t then TapState.drSelect else TapState.idle
    | TapState.irSelect  => if t then TapState.reset    else TapState.irCapture
    | TapState.irCapture => if t then TapState.irExit1  else TapState.irShift
    | TapState.irShift   => if t then TapState.irExit1  else TapState.irShift
    | TapState.irExit1   => if t then TapState.irUpdate else TapState.irPause
    | TapState.irPause   => if t then TapState.irExit2  else TapState.irPause
    | TapState.irExit2   => if t then TapState.irUpdate else TapState.irShift
    | TapState.irUpdate  => if t then TapState.drSelect else TapState.idle
    | TapState.drSelect  => if t then TapState.irSelect else TapState.drCapture
    | TapState.drCapture => if t then TapState.drExit1  else TapState.drShift
    | TapState.drShift   => if t then TapState.drExit1  else TapState.drShift
    | TapState.drExit1   => if t then TapState.drUpdate else TapState.drPause
    | TapState.drPause   => if t then TapState.drExit2  else TapState.drPause
    | TapState.drExit2   => if t then TapState.drUpdate else TapState.drShift
    | TapState.drUpdate  => if t then TapState.drSelect else TapState.idle
    | _                  => TapState.reset)

/-- Combinational `tdoUnbuf` mux from `JtagTapPosState` (Spec §5: defaults to `bypass`). -/
def tapTdoUnbuf {var fn} (tap : QExpr var fn JtagTapPosState) : QEExpr var fn .bool :=
  (quartz|
    let t := $tap
    let isIrShift := t.fsmState == TapState.irShift
    let isDrShift := t.fsmState == TapState.drShift
    let drTdo :=
      if t.instruction == JtagIr.idcode then t.idcodeShifter[0]
      else if t.instruction == JtagIr.read then t.readShifter[0]
      else if t.instruction == JtagIr.bypass then t.bypass
      else false
    if isIrShift then t.instructionShift[0]
    else if isDrShift then drTdo
    else t.bypass)

/-- Load-data alignment & sign-extension tap for `DebugPlugin.busReadDataReg`. -/
def memAlignedWord {var fn} (dcData : QExpr var fn (.bits 32)) (exclOk isSc : QExpr var fn .bool)
    (addrLow : QExpr var fn (.bits 2)) (funct3 : QExpr var fn (.bits 3))
      : QEExpr var fn (.bits 32) :=
  (quartz|
    let d := $dcData; let a := $addrLow; let f := $funct3; let sc := $isSc
    let selByteRaw := $qMux4(a, d[7:0], d[15:8], d[23:16], d[31:24])
    let selByte0   := if sc then zext(8, !$exclOk) else selByteRaw
    let hiHalfRaw  := if a[1] then d[31:24] else d[15:8]
    let lbFill     := !f[2] && (f[1:0] == 0#2) && !sc && selByteRaw[7]
    let lhFill     := !f[2] && (f[1:0] == 1#2) && !sc && hiHalfRaw[7]
    let selByte1   := if f[1] || f[0] then (if sc then 0#8 else hiHalfRaw) else sext(8, lbFill)
    let selUpper16 := if f[1] && !sc then d[31:16] else sext(16, lbFill || lhFill)
    selUpper16 ++ selByte1 ++ selByte0)

/-- Single hardware-breakpoint entry update inside `QVec HwBreakpointRec 4`. -/
def stepHwBp {var fn} (idx : QExpr var fn (.bits 2)) (rst wrBpBank : QExpr var fn .bool)
    (bpIdx : QExpr var fn (.bits 2)) (wdata : QExpr var fn (.bits 32))
    (arr : QExpr var fn (.array HwBreakpoint 4)) : QEExpr var fn (.array HwBreakpoint 4) :=
  (quartz|
    let cur := ($arr)[$idx]
    let hit := $wrBpBank && ($bpIdx == $idx)
    let bp' : HwBreakpoint := {
      valid := !$rst && (if hit then ($wdata)[0] else cur.valid),
      pcHi  := if hit then ($wdata)[31:1] else cur.pcHi }
    ($arr)[$idx := bp'])

/-- Wave-1 pure Moore projection of `DebugAclkState` (zero combinational loops). -/
def debugAclkMooreBody {var fn} (stIn : QExpr var fn DebugAclkState)
  : QEExpr var fn DebugAclkMooreOut :=
  (quartz|
    let st := $stIn
    let p := st.plugin
    let busCmd := $(dbgPacketOf (quartz| st.sysDbg))
    let cpuCtrl : DebugCoreCtrl := {
      debugUsed     := p.debugUsed,
      disableEbreak := p.disableEbreak,
      godmode       := p.godmode,
      haltIt        := p.haltIt,
      stepIt        := p.stepIt }
    { cpuCtrl       := cpuCtrl,
      breakpoints   := p.breakpoints,
      inject        := st.inject,
      busCmd        := busCmd,
      debugResetOut := p.resetItRegNext,
      rsp           := st.jtagAclk.rsp : DebugAclkMooreOut })

/-- Tick-free `aclk↑` stepper for `DebugPluginState` (`171` FF). -/
def stepDebugPluginBody {var fn}
    (debugReset : QExpr var fn .bool) (injectFsm : QExpr var fn (.bits 3))
    (stepInhibit : QExpr var fn .bool)
    (core : QExpr var fn DebugCoreTapIn) (wr : QExpr var fn DbgWrite)
    (cur : QExpr var fn DebugPluginState) :
    QEExpr var fn (.pair DebugPluginState (.pair .bool DebugMemRsp)) :=
  (quartz|
    let s := $cur; let w := $wr; let rst := $debugReset; let fsm := $injectFsm
    let c := $core; let f := c.fetch; let dc := c.dcacheWb; let p := c.pipe; let wb := c.wb
    let iBusRspClean    :=
      f.ibusM2sValid && !f.icacheMiss && !f.icacheMmuRefill && !f.icacheMmuExc && !f.icacheError
    let rvcSpanWait     :=
      (f.icacheData1716 == 3#2) && !f.decompBufValid && (f.ibusM2sPay1 || f.decompThrow2b)
    let fetchInjectBusy := !fsm[2] && fsm[1]
    let decodeInValid   := !$stepInhibit && (fetchInjectBusy || (iBusRspClean && !rvcSpanWait))
    let isPipBusyNext   :=
      decodeInValid || p.ibusSt1Valid || f.ibusM2sValid || p.execValid || p.memValid || p.wbValid
    let cmdReady        := !w.wrInject04 || (fsm == InjectFsm.ack)
    let execEbreakOn    := p.execValid && p.execEbreak
    let ebreakTrap      := execEbreakOn && !p.memValid && !p.wbValid
    let stepHaltTrig    := decodeInValid && (p.ibusSt1Valid || f.ibusM2sValid) && s.stepIt
    let clrHalt         := w.wrFlags00 && w.data[25]
    let haltHeld        := (s.haltIt || (w.wrFlags00 && w.data[17])) && !clrHalt
    let mulHighSum      := (sext(13, wb.mulResSign65) ++ wb.mulResLo51[50:32]) + wb.mulResHi32
    let memAligned      := $memAlignedWord(dc.dcacheWbData, dc.dcacheWbExclOk,
      wb.wbMemWr && wb.wbMemLrsc, wb.wbRegWdata[1:0], wb.wbFunct3)
    let wbData :=
      if wb.wbIsAes then wb.wbAesCalc
      else if wb.wbIsMul then (if wb.wbFunct3[1:0] == 0#2 then wb.mulResLo51[31:0] else mulHighSum)
      else if wb.wbMemEn then memAligned
      else wb.wbRegWdata
    let busDataNext :=
      if execEbreakOn then p.execPc else if p.wbValid then wbData else s.busReadDataReg
    let bps0 := $stepHwBp(0#2, rst, w.wrBpBank, w.bpIdx, w.data, s.breakpoints)
    let bps1 := $stepHwBp(1#2, rst, w.wrBpBank, w.bpIdx, w.data, bps0)
    let bps2 := $stepHwBp(2#2, rst, w.wrBpBank, w.bpIdx, w.data, bps1)
    let bps3 := $stepHwBp(3#2, rst, w.wrBpBank, w.bpIdx, w.data, bps2)
    let stNext : DebugPluginState := {
      breakpoints    := bps3,
      busReadDataReg := busDataNext,
      debugUsed      := !rst && (s.debugUsed || w.valid),
      disableEbreak  := $stepCtrlFlag(rst, w.wrFlags00 && w.data[18], w.wrFlags00 && w.data[26],
        s.disableEbreak),
      godmode        := !rst && !clrHalt && (s.godmode || (s.haltIt && !s.isPipBusy)),
      haltIt         := !rst && (ebreakTrap || stepHaltTrig || haltHeld),
      haltedByBreak  := !rst && (ebreakTrap || (s.haltedByBreak && !clrHalt)),
      isPipBusy      := isPipBusyNext,
      resetIt        := $stepCtrlFlag(rst, w.wrFlags00 && w.data[16], w.wrFlags00 && w.data[24],
        s.resetIt),
      resetItRegNext := s.resetIt,
      stepIt         := !rst && (if w.wrFlags00 then w.data[4] else s.stepIt),
      busCmdFireReg  := !rst && w.valid && cmdReady,
      readDataLoSel  := w.addrLo }
    let statusLo5 := s.stepIt ++ s.haltedByBreak ++ s.isPipBusy ++ s.haltIt ++ s.resetIt
    let rspData   :=
      s.busReadDataReg[31:5] ++ (if s.readDataLoSel then s.busReadDataReg[4:0] else statusLo5)
    let busRsp : DebugMemRsp := { valid := s.busCmdFireReg, data := rspData }
    (stNext, (cmdReady, busRsp)))

/-- Tick-free `aclk↑` stepper for `SystemDebuggerState` (`80` FF). -/
def stepSystemDebuggerBody {var fn}
    (debugReset : QExpr var fn .bool) (remCmd : QExpr var fn JtagCmdChan)
    (memCmdReady : QExpr var fn .bool) (cur : QExpr var fn SystemDebuggerState) :
    QEExpr var fn SystemDebuggerState :=
  (quartz|
    let s := $cur; let rst := $debugReset; let rc := $remCmd
    let cmdVal := rc.valid; let cmdLast := rc.payload.last; let cmdFrag := rc.payload.fragment
    let hdrZero := s.headerShifter == 0#8
    let hdrClr  := s.headerLoaded && s.dataLoaded && ($memCmdReady || !hdrZero)
    { dataShifter   := $qRegEn(cmdVal && s.headerLoaded, s.dataShifter,
      cmdFrag ++ s.dataShifter[66:1]),
      headerShifter := $qRegEn(cmdVal && !s.headerLoaded, s.headerShifter,
        cmdFrag ++ s.headerShifter[7:1]),
      counter       := $qRegRst(rst, 0#3,
                         if cmdVal && (!s.headerLoaded || cmdLast) then
                           (if cmdLast then 0#3 else s.counter + 1#3)
                         else s.counter),
      dataLoaded    := !rst && !hdrClr && ((cmdVal && cmdLast) || s.dataLoaded),
      headerLoaded  :=
        !rst && !hdrClr && ((cmdVal && ((s.counter == 7#3) || cmdLast)) ||
          s.headerLoaded) : SystemDebuggerState })

/-- Tick-free `aclk↑` stepper for `JtagBridgeAclkState` (`40` FF = `ToggleSyncDst` 6 + `rsp` 34). -/
def stepJtagBridgeAclkBody {var fn}
    (debugReset : QExpr var fn .bool) (src : QExpr var fn ToggleSyncSrcState)
    (busRsp : QExpr var fn DebugMemRsp) (cur : QExpr var fn JtagBridgeAclkState) :
    QEExpr var fn JtagBridgeAclkState :=
  (quartz|
    let st := $cur; let dst := st.flowCcDst; let r := st.rsp; let s := $src; let br := $busRsp
    let pulse  := dst.hit != dst.buf1
    let dstNext : ToggleSyncDstState := {
      buf0       := s.target,
      buf1       := dst.buf0,
      hit        := dst.buf1,
      m2sValid   := pulse && !$debugReset,
      m2sPayload := $qRegEn(pulse, dst.m2sPayload, s.data) }
    let rspNext : JtagRspChan := {
      valid := br.valid || (r.valid && !dst.m2sValid),
      error := $qRegEn(br.valid, r.error, false),
      data  := $qRegEn(br.valid, r.data, br.data) }
    { flowCcDst := dstNext, rsp := rspNext : JtagBridgeAclkState })

/-- Tick-free `aclk↑` stepper for `DebugInjectState` (`36` FF: `injectFsm` 3 + `stepInhibit` 1 +
`injectInst` 32).
Preserves Spec §5 guardrails: `InjectFsm.reserved5..7` self-loop and unconditional `injectInst :=
busCmd.data`. -/
def stepDebugInjectBody {var fn}
    (rst debugReset : QExpr var fn .bool) (wrInject04 : QExpr var fn .bool)
    (sysDbgData : QExpr var fn (.bits 32)) (stepIt decIsStuck decIsFiring : QExpr var fn .bool)
    (cur : QExpr var fn DebugInjectState) : QEExpr var fn DebugInjectState :=
  (quartz|
    let s := $cur
    let nxtFsm := $qRegRst($rst, InjectFsm.idle,
      match s.injectFsm with
      | InjectFsm.idle      => if $wrInject04 then InjectFsm.wait1 else InjectFsm.idle
      | InjectFsm.wait1     => InjectFsm.wait2
      | InjectFsm.wait2     => InjectFsm.issue
      | InjectFsm.issue     => if !$decIsStuck then InjectFsm.ack else InjectFsm.issue
      | InjectFsm.ack       => InjectFsm.idle
      | InjectFsm.reserved5 => InjectFsm.reserved5
      | InjectFsm.reserved6 => InjectFsm.reserved6
      | InjectFsm.reserved7 => InjectFsm.reserved7
      | _                   => s.injectFsm)
    { injectFsm   := nxtFsm,
      stepInhibit := !$debugReset && $stepIt && $decIsFiring,
      injectInst  := $sysDbgData : DebugInjectState })

/-- Tick-free `aclk↑` domain stepper (`327` FF: `DebugAclkState × DebugAclkIn → DebugAclkState ×
  DebugAclkOut`). -/
def stepDebugAclkBody {var fn}
    (arg : var (.pair DebugAclkState DebugAclkIn)) :
    QEExpr var fn (.pair DebugAclkState DebugAclkOut) :=
  (quartz|
    let st := arg.1; let inp := arg.2
    let moore  := $(debugAclkMooreBody (quartz| st))
    let wr     := $(dbgWriteOf (quartz| moore.busCmd))
    let dpRes  := $(stepDebugPluginBody (quartz| inp.debugReset) (quartz| st.inject.injectFsm)
                      (quartz| st.inject.stepInhibit)
                      (quartz| inp.core) (quartz| wr) (quartz| st.plugin))
    let cmdRdy := (dpRes.2).1
    let busRsp := (dpRes.2).2
    let remCmd : JtagCmdChan := { valid := st.jtagAclk.flowCcDst.m2sValid,
      payload := st.jtagAclk.flowCcDst.m2sPayload }
    let sdNext := $(stepSystemDebuggerBody (quartz| inp.debugReset) (quartz| remCmd)
                      (quartz| cmdRdy) (quartz| st.sysDbg))
    let jaNext := $(stepJtagBridgeAclkBody (quartz| inp.debugReset) (quartz| inp.flowCcSrc)
                      (quartz| busRsp) (quartz| st.jtagAclk))
    let injNext := $(stepDebugInjectBody (quartz| inp.rst) (quartz| inp.debugReset)
                      (quartz| wr.wrInject04) (quartz| moore.busCmd.data)
                      (quartz| st.plugin.stepIt) (quartz| inp.decIsStuck)
                      (quartz| inp.decIsFiring) (quartz| st.inject))
    let stNext : DebugAclkState := {
      plugin := dpRes.1, sysDbg := sdNext, jtagAclk := jaNext, inject := injNext }
    let outVal : DebugAclkOut := { moore := moore, busCmdReady := cmdRdy, busRsp := busRsp }
    (stNext, outVal))

/-- Tick-free `tck↑` domain stepper (`84` FF: `JtagTckPosState × JtagTckPosIn → JtagTckPosState`).
Preserves Spec §5 guardrails: `instructionShift` shifting during `isDrShift` and twin
`bypass`/`writeData` flops. -/
def stepJtagTckPosBody {var fn}
    (arg : var (.pair JtagTckPosState JtagTckPosIn)) :
    QEExpr var fn JtagTckPosState :=
  (quartz|
    let st := arg.1; let inp := arg.2
    let t := st.tap; let s := st.flowCcSrc; let r := inp.rsp
    let tms := inp.jtag.tms; let tdi := inp.jtag.tdi
    let isReset     := t.fsmState == TapState.reset
    let isIrCapture := t.fsmState == TapState.irCapture
    let isIrShift   := t.fsmState == TapState.irShift
    let isIrUpdate  := t.fsmState == TapState.irUpdate
    let isDrCapture := t.fsmState == TapState.drCapture
    let isDrShift   := t.fsmState == TapState.drShift
    let irIsIdcode  := t.instruction == JtagIr.idcode
    let irIsWrite   := t.instruction == JtagIr.write
    let irIsRead    := t.instruction == JtagIr.read
    let rdCap       := r.data ++ r.error ++ r.valid
    let fsmNext     := $(tapFsmNext (quartz| t.fsmState) (quartz| tms))
    let tapNext : JtagTapPosState := {
      fsmState         := fsmNext,
      instruction      := $qRegEn(isReset || isIrUpdate, t.instruction,
                            if isReset then JtagIr.idcode else t.instructionShift),
      instructionShift := $qRegEn(isIrCapture || isIrShift || isDrShift, t.instructionShift,
                            if isIrCapture then JtagIr.idcode else tdi ++ t.instructionShift[3:1]),
      bypass           := tdi,
      idcodeShifter    := $qRegEn(isDrCapture || (isDrShift && irIsIdcode), t.idcodeShifter,
                            if isDrCapture then const(jtagIdcodeVal) else tdi ++
                              t.idcodeShifter[31:1]),
      readShifter      := $qRegEn(irIsRead && (isDrCapture || isDrShift), t.readShifter,
                            if isDrCapture then rdCap else tdi ++ t.readShifter[33:1]),
      writeData        := tdi,
      writeValid       := isDrShift && irIsWrite }
    let wrLast := !((t.fsmState == TapState.drShift) && irIsWrite)
    let cmdIn : JtagCmdPayload := { last := wrLast, fragment := t.writeData }
    let srcNext : ToggleSyncSrcState := {
      target := $qRegEn(t.writeValid, s.target, !s.target),
      data   := $qRegEn(t.writeValid, s.data, cmdIn) }
    { tap := tapNext, flowCcSrc := srcNext : JtagTckPosState })

/-- Tick-free `tck↓` domain stepper (`1` FF: latches `tapTdoUnbuf` into `tdoReg`). -/
def stepJtagTckNegBody {var fn}
    (arg : var (.pair JtagTckNegState JtagTckNegIn)) :
    QEExpr var fn JtagTckNegState :=
  (quartz|
    let tdo := $(tapTdoUnbuf (quartz| (arg.2).tap))
    { tdoReg := tdo : JtagTckNegState })

/-! ## 5. Tier-3 `QFns` Kernels, Domain Modules & Thin 3-Domain Wrapper -/

/-- Wave-1 Moore projection kernel (`DebugAclkState → DebugAclkMooreOut`). -/
def debugAclkMooreOut : QCombModule DebugAclkState DebugAclkMooreOut :=
  mkCombE "debugAclkMooreOut" fun stVar => debugAclkMooreBody (.var stVar)

/-- Tick-free `aclk↑` domain kernel (`327` FF). -/
def stepDebugAclk
  : QCombModule (.pair DebugAclkState DebugAclkIn) (.pair DebugAclkState DebugAclkOut) :=
  mkCombE "stepDebugAclk" stepDebugAclkBody

/-- Tick-free `tck↑` domain kernel (`84` FF). -/
def stepJtagTckPos : QCombModule (.pair JtagTckPosState JtagTckPosIn) JtagTckPosState :=
  mkCombE "stepJtagTckPos" stepJtagTckPosBody

/-- Tick-free `tck↓` domain kernel (`1` FF). -/
def stepJtagTckNeg : QCombModule (.pair JtagTckNegState JtagTckNegIn) JtagTckNegState :=
  mkCombE "stepJtagTckNeg" stepJtagTckNegBody

/-- Thin 3-clock-domain tick wrapper (`412` FF = `327 aclk↑ + 84 tck↑ + 1 tck↓`) composing the
three tick-free domain steppers via `qRegEn` per domain. -/
def debugJtagTickWrap : QSeqModule DebugIn DebugState DebugOut :=
  mkSeq "debugJtagTickWrap" <|
    (quartz|
      let fn aclkStep (a : .pair DebugAclkState DebugAclkIn) : .pair DebugAclkState DebugAclkOut :=
        $(stepDebugAclkBody a)
      let fn tckPosStep (p : .pair JtagTckPosState JtagTckPosIn) : JtagTckPosState :=
        $(stepJtagTckPosBody p)
      let fn tckNegStep (n : .pair JtagTckNegState JtagTckNegIn) : JtagTckNegState :=
        $(stepJtagTckNegBody n)
      fn step (arg : .pair DebugState DebugIn) : .pair DebugState DebugOut :=
        let st := arg.1; let inp := arg.2; let tk := inp.ticks
        let aclkIn : DebugAclkIn := {
          rst         := inp.rst,
          debugReset  := inp.debugReset,
          flowCcSrc   := st.tckPos.flowCcSrc,
          core        := inp.core,
          decIsStuck  := inp.decIsStuck,
          decIsFiring := inp.decIsFiring }
        let aclkRes := aclkStep(st.aclk, aclkIn)
        let posIn : JtagTckPosIn := { jtag := inp.jtag, rsp := st.aclk.jtagAclk.rsp }
        let posRes  := tckPosStep(st.tckPos, posIn)
        let negIn : JtagTckNegIn := { tap := st.tckPos.tap }
        let negRes  := tckNegStep(st.tckNeg, negIn)
        let stNext : DebugState := {
          aclk   := $qRegEn(tk.tickAclkPos, st.aclk, aclkRes.1),
          tckPos := $qRegEn(tk.tickTckPos,  st.tckPos, posRes),
          tckNeg := $qRegEn(tk.tickTckNeg,  st.tckNeg, negRes) }
        let outVal : DebugOut := {
          ioJtagTdo   := st.tckNeg.tdoReg,
          moore       := (aclkRes.2).moore,
          busCmdReady := (aclkRes.2).busCmdReady,
          busRsp      := (aclkRes.2).busRsp }
        (stNext, outVal))

/-! ## 6. Exact `412`-FF Partition, `hasNoPadding`, and `.Wf` Proofs (`<= std3`) -/

/-- Exact 3-clock-domain flop partition (`327 + 84 + 1 = 412` FF) and `hasNoPadding = true` across
all state and boundary types. -/
theorem debugState_exact_412 :
    DebugPluginState.size = 171 ∧
    SystemDebuggerState.size = 80 ∧
    JtagBridgeAclkState.size = 40 ∧
    DebugInjectState.size = 36 ∧
    DebugAclkState.size = 327 ∧
    JtagTapPosState.size = 81 ∧
    ToggleSyncSrcState.size = 3 ∧
    JtagTckPosState.size = 84 ∧
    JtagTckNegState.size = 1 ∧
    DebugState.size = 412 ∧
    DebugAclkState.size + JtagTckPosState.size + JtagTckNegState.size = DebugState.size ∧
    DebugAclkState.wf = true ∧ DebugAclkState.hasNoPadding = true ∧
    JtagTckPosState.wf = true ∧ JtagTckPosState.hasNoPadding = true ∧
    JtagTckNegState.wf = true ∧ JtagTckNegState.hasNoPadding = true ∧
    DebugState.wf = true ∧ DebugState.hasNoPadding = true ∧
    DebugAclkMooreOut.wf = true ∧ DebugAclkMooreOut.hasNoPadding = true ∧
    DebugAclkIn.wf = true ∧ DebugAclkIn.hasNoPadding = true ∧
    DebugAclkOut.wf = true ∧ DebugAclkOut.hasNoPadding = true ∧
    JtagTckPosIn.wf = true ∧ JtagTckPosIn.hasNoPadding = true ∧
    JtagTckNegIn.wf = true ∧ JtagTckNegIn.hasNoPadding = true ∧
    DebugIn.wf = true ∧ DebugIn.hasNoPadding = true ∧
    DebugOut.wf = true ∧ DebugOut.hasNoPadding = true := by
  decide

theorem debugAclkMooreOut_wf : debugAclkMooreOut.Wf := by
  unfold QCombModule.Wf debugAclkMooreOut mkCombE debugAclkMooreBody dbgPacketOf
  quartz_wf

theorem stepDebugAclk_wf : stepDebugAclk.Wf := by
  unfold QCombModule.Wf stepDebugAclk mkCombE stepDebugAclkBody debugAclkMooreBody
    dbgPacketOf dbgWriteOf stepDebugPluginBody memAlignedWord stepHwBp stepCtrlFlag
    stepSystemDebuggerBody stepJtagBridgeAclkBody stepDebugInjectBody qRegEn qRegRst qMux4
  quartz_wf

theorem stepJtagTckPos_wf : stepJtagTckPos.Wf := by
  unfold QCombModule.Wf stepJtagTckPos mkCombE stepJtagTckPosBody tapFsmNext qRegEn
  quartz_wf

theorem stepJtagTckNeg_wf : stepJtagTckNeg.Wf := by
  unfold QCombModule.Wf stepJtagTckNeg mkCombE stepJtagTckNegBody tapTdoUnbuf
  quartz_wf

theorem debugJtagTickWrap_wf : debugJtagTickWrap.Wf := by
  refine ⟨fun var1 var2 fn1 fn2 => ?_, fun _ h => nomatch h⟩
  have hAclk := stepDebugAclk_wf var1 var2 fn1 fn2
  dsimp only [QCombModule.Wf, stepDebugAclk, mkCombE] at hAclk
  cases hAclk with
  | retFn _ _ hAclk' =>
    unfold debugJtagTickWrap mkSeq
    refine .letFn _ _ (fun x1 x2 => hAclk' x1 x2) fun _ _ => ?_
    refine .letFn _ _ (fun _ _ => by
      unfold stepJtagTckPosBody tapFsmNext qRegEn; quartz_wf) fun _ _ => ?_
    refine .letFn _ _ (fun _ _ => by
      unfold stepJtagTckNegBody tapTdoUnbuf; quartz_wf) fun _ _ => ?_
    refine .retFn _ _ fun _ _ => ?_
    dsimp only [qRegEn]
    quartz_wf

end

end LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Debug
