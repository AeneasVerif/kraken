/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AddrMap
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Types
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Decode
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Fetch
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.PipeArb
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.StageRegs
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.RegFile
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.AluBranchShift
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.MulDiv
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.AesZkn
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.CsrTrap
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Mmu
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.CacheCommon
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.ICache
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Lsu
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.DataCache
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.DbusAxi
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Debug
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.EnumElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import Lean

/-!
# Unified 4-Wave `VexRiscvAxi4` Architectural Core V2 (`4,625` FF)
  (`LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Core`)

Crown-jewel Track-A composition of all `16` Stage 2/3
`LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.*` units into a
single executable Quartz V2 sequential core (`qVexRiscvCore : QSeqModule VexCoreIn VexCoreState
VexCoreOut`)
implementing Refactoring Spec v2 (Decisions 5, 9, 10, 11, 12, 13, 14):
1. **Exact `4,625`-FF `VexCoreState` Partition (`hasNoPadding = true`):**
     - `cpuAclk : CpuAclkState` (`4,213` FF = `fetch` 68 + `decomp` 52 + `stages` 508 + `regFile`
     1,063 +
     `mulDiv` 352 + `aesZkn` 64 + `csrTrap` 709 + `mmu` 831 + `icache` 114 + `dcache` 264 +
     `dbusAxi` 188)
   - `debugAclk : DebugAclkState` (`327` FF incl. `DebugInject` 36)
   - `jtagTckPos : JtagTckPosState` (`84` FF)
   - `jtagTckNeg : JtagTckNegState` (`1` FF)
2. **Explicit 4-Wave Acyclic `stepCpuAclk` (`4,213` FF, tick-free single-clock ISA verification
target):**
     - **Wave 1 (State-Only / Early Views):** `dbusAxiFullOut`, `debugAclkMooreOut`,
     `csrTrapEarlyMod`, `mmuLookup`
     - **Wave 2 (Stage Combinational):** `qICacheLookup`, `rvcStitcher`, `rv32Decode`,
     `dcacheWbCombMod`,
     `qSrcPlugin`, `qIntAlu`, `qBranchUnit`, `qShiftStage1`, `qMemResultMux`, `lsuStoreAlignMod`,
     `qWbStageComb`, `csrRmwMod`
     - **Wave 3 (Central Arbitration & Commit):** `wbCommitEval`, `resolveOperand`, `fourStageArb`,
     `jumpArb`, `qNextPc`
     - **Wave 4 (Pure Per-Unit Next-State with explicit `rst : .bool`):** all `10` `CpuAclk` units +
     taped-out `CoreOut` + `DbgTap`
3. **Four Tick-Free Steppers + Thin 3-Domain Wrapper (`qVexRiscvCore`):**
   `stepCpuAclk` (`4,213` FF), `stepDebugAclk` (`327` FF), `stepJtagTckPos` (`84` FF),
   `stepJtagTckNeg` (`1` FF)
   gated cleanly at the core boundary by `ticks.{tickAclkPos, tickTckPos, tickTckNeg}` via `qRegEn`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Core

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.CacheCommon

public section

/-! ## 1. Canonical `4,625`-FF `VexCoreState` & True Taped-Out Pin Bundles (`quartz_struct!`) -/

-- `4,213`-FF single-clock `aclk↑` CPU core, cache controller, MMU, CSR, MulDiv & AES state.
quartz_struct! CpuAclkStateRec where
  fetch   : Fetch.FetchStateRec
  decomp  : Fetch.DecompStateRec
  stages  : StageRegs.PipeStagesStateRec
  regFile : RegFile.RegFileStateRec
  mulDiv  : MulDiv.MulDivState
  aesZkn  : AesZkn.AesZknState
  csrTrap : CsrTrap.CsrTrapStateRec
  mmu     : Mmu.MmuState
  icache  : ICache.ICacheStateRec
  dcache  : DataCache.DataCacheStateRec
  dbusAxi : DbusAxi.DbusAxiStateRec

-- Canonical `4,625`-FF functional `VexRiscvAxi4` state (`4,213 + 327 + 84 + 1 = 4,625`).
quartz_struct! VexCoreStateRec where
  cpuAclk    : CpuAclkStateRec
  debugAclk  : Debug.DebugAclkStateRec
  jtagTckPos : Debug.JtagTckPosStateRec
  jtagTckNeg : Debug.JtagTckNegStateRec

-- External IBus AXI4 read-response pins (`67` bits).
quartz_struct! IBusMemRspInRec where
  cmdReady : BitVec 1
  rspValid : BitVec 1
  rspData  : BitVec 64
  rspResp  : BitVec 2

-- External DBus AXI4 slave response pins (`40` bits).
quartz_struct! DBusAxiRspInRec where
  awReady : BitVec 1
  wReady  : BitVec 1
  bValid  : BitVec 1
  arReady : BitVec 1
  rValid  : BitVec 1
  rResp   : BitVec 2
  rData   : BitVec 32

-- External read-data returns from the `16` cut cache SRAM macros (`QVec` `.array`).
quartz_struct! CacheSramRdInRec where
  icacheBanks : QVec (BitVec 64) 4
  icacheTags  : QVec (BitVec 22) 4
  dcache      : DataCache.DCacheSramRdInRec

-- External IBus refill command pins (`36` bits).
quartz_struct! IBusMemCmdOutRec where
  cmdValid : BitVec 1
  cmdAddr  : BitVec 32
  cmdSize  : BitVec 3

-- External `VexCore` input bundle (Decision 14: explicit `rst`, `debugReset`, `extIrq : BitVec
-- 32`).
quartz_struct! VexCoreInRec where
  ticks               : Debug.JtagTicksInRec
  rst                 : BitVec 1
  debugReset          : BitVec 1
  externalResetVector : BitVec 32
  extIrq              : BitVec 32
  jtag                : Debug.JtagDataPinsInRec
  ibusRsp             : IBusMemRspInRec
  dbusAxi             : DBusAxiRspInRec
  sramRd              : CacheSramRdInRec

-- Tick-free `CpuAclk` input bundle (explicit `rst`, `externalResetVector`, `extIrq`, bus/SRAM +
-- Debug Moore).
quartz_struct! CpuAclkInRec where
  rst                 : BitVec 1
  externalResetVector : BitVec 32
  extIrq              : BitVec 32
  ibusRsp             : IBusMemRspInRec
  dbusAxi             : DBusAxiRspInRec
  sramRd              : CacheSramRdInRec
  dbgMoore            : Debug.DebugAclkMooreOutRec
  jtagTdo             : BitVec 1

end

@[expose] public section

abbrev CpuAclkState    : QType := CpuAclkStateRec.qtype
abbrev VexCoreState  : QType := VexCoreStateRec.qtype
abbrev IBusMemRspIn    : QType := IBusMemRspInRec.qtype
abbrev DBusAxiRspIn    : QType := DBusAxiRspInRec.qtype
abbrev CacheSramRdIn : QType := CacheSramRdInRec.qtype
abbrev IBusMemCmdOut   : QType := IBusMemCmdOutRec.qtype
abbrev VexCoreIn     : QType := VexCoreInRec.qtype
abbrev CpuAclkIn       : QType := CpuAclkInRec.qtype

/-- External `16`-macro cache SRAM command bundle (`4` ICache banks + `4` ICache tags + `4` DCache
  data + `4` DCache tags). -/
abbrev CacheSramCmdOut : QType := .struct "CacheSramCmdOut"
  [ ("icacheBanks", ICache.ICacheBanksOut)
  , ("icacheTags",  ICache.ICacheTagsOut)
  , ("dcache",      DataCache.DCacheSramCmds) ]

/-- True taped-out external `VexRiscvAxi4` output pins (Decision 14: `satpAsid`, `privilege`,
`inWfi`, `dbgResetOut`, `jtagTdo`, `ibusCmd`, `dbusAxi`, and all `16` cache SRAM cmds). -/
abbrev VexCoreOut : QType := .struct "VexCoreOut"
  [ ("satpAsid",    .bits 9)
  , ("privilege",   .bits 2)
  , ("inWfi",       .bool)
  , ("dbgResetOut", .bool)
  , ("jtagTdo",     .bool)
  , ("ibusCmd",     IBusMemCmdOut)
  , ("dbusAxi",     DbusAxi.DbusAxiOut)
  , ("sramCmd",     CacheSramCmdOut) ]

/-- Output of the tick-free `stepCpuAclk` (`4,213` FF next-state + `VexCoreOut` + `DebugCoreTapIn` +
  decode handshakes). -/
abbrev CpuAclkStepOut : QType := .struct "CpuAclkStepOut"
  [ ("cpuNext",     CpuAclkState)
  , ("coreOut",     VexCoreOut)
  , ("dbgTap",      Debug.DebugCoreTapIn)
  , ("decIsStuck",  .bool)
  , ("decIsFiring", .bool) ]

/-! ## 2. Tick-Free 4-Wave Acyclic `stepCpuAclk` (`4,213` FF) -/


/-- Map `Decode.DecodedCtrl` + `decDoEbreak` into canonical `StageRegs.ExCtrl`. -/
@[reducible] def mkDecExCtrl {var fn}
    (d : QExpr var fn Decode.DecodedCtrl) (doEbreak : QExpr var fn .bool) :
    QEExpr var fn StageRegs.ExCtrl :=
  (quartz|
    let c := $d
    { mem := { wb := { envCtrl := c.envCtrl, isAes := c.isAes, isMul := c.isMul
                     , memEn := c.memEn, memLrsc := c.memLrsc
                     , memWr := c.memWr, rfWe := c.rfWe : StageRegs.WbCtrl }
             , bypMem := c.bypMem, isCsr := c.isCsr
             , isDiv := c.isDiv, shiftCtrl := c.shiftCtrl : StageRegs.MemCtrl }
    , aluBwCtrl := c.aluBwCtrl, aluCtrl := c.aluCtrl, branchCtrl := c.branchCtrl
    , bypEx := c.bypEx, csrRdOp := c.csrRdOp, csrWrOp := c.csrWrOp
    , doEbreak := $doEbreak, isRs1Signed := c.isRs1Signed, isRs2Signed := c.isRs2Signed
    , isSfenceVma := c.isSfenceVma, isSfenceVma2 := c.isSfenceVma2
    , memAmo := c.memAmo, memForceCons := c.memForceCons, memMgmt := c.memMgmt
    , predBranched := c.predBranched, src1Ctrl := c.src1Ctrl, src2Ctrl := c.src2Ctrl
    , src2ForceZero := c.src2ForceZero, srcLessUns := c.srcLessUns
    , srcUseSubLess := c.srcUseSubLess : StageRegs.ExCtrl })

/-- Pack `DebugCoreTapIn` from Wave-1/2 state views for `stepDebugAclk`. -/
@[reducible] def mkCpuDbgTap {var fn}
    (ft : QExpr var fn Fetch.FetchState) (decSt : QExpr var fn Fetch.DecompState)
    (stages : QExpr var fn StageRegs.PipeStagesState)
    (md : QExpr var fn MulDiv.MulDivState.qtype) (aes : QExpr var fn AesZkn.AesZknState.qtype)
    (icRes : QExpr var fn ICache.ICacheLookupOut) (dcCpu : QExpr var fn DataCache.DCacheCpuOut) :
    QEExpr var fn Debug.DebugCoreTapIn :=
  (quartz|
    let f := $ft; let ds := $decSt; let st := $stages; let m := $md; let a := $aes
    let ic := $icRes; let dc := $dcCpu
    let ex := st.ex; let mem := st.mem; let wb := st.wb
    { fetch := { decompBufValid := ds.bufValid, decompThrow2b := ds.throw2Reg
               , ibusM2sPay1 := f.s2Pc[1], ibusM2sValid := f.s2Valid
               , icacheMiss := ic.decodeCacheMiss, icacheData1716 := ic.decodeData[17:16]
               , icacheError := ic.decodeError, icacheMmuExc := ic.decodeMmuException
               , icacheMmuRefill := ic.decodeMmuRefilling : Debug.DebugFetchStatus }
    , dcacheWb := { dcacheWbData := dc.wbData
                  , dcacheWbExclOk := dc.wbExclusiveOk : Debug.DebugDcacheWbIn }
    , pipe := { execEbreak := ex.ctrl.doEbreak, execPc := ex.pc, execValid := ex.valid
              , wbValid := wb.valid, memValid := mem.valid
              , ibusSt1Valid := f.s1InValid : Debug.DebugPipeCtrlIn }
    , wb := { wbFunct3 := wb.inst.funct3, mulResLo51 := m.mulWb.mulLow[50:0]
            , mulResHi32 := m.mulWb.mulHH, mulResSign65 := m.mulWb.mulLow[51]
            , wbAesCalc := a.m2wCalc, wbIsAes := wb.ctrl.isAes, wbIsMul := wb.ctrl.isMul
            , wbMemEn := wb.ctrl.memEn, wbMemLrsc := wb.ctrl.memLrsc, wbMemWr := wb.ctrl.memWr
            , wbRegWdata := wb.rfData : Debug.DebugWbDatapathIn } : Debug.DebugCoreTapIn })

/-- Pack Wave-4 `DataCache.DCacheNextIn` bundle. -/
@[reducible] def mkDcNextIn {var fn}
    (rst : QExpr var fn .bool) (dc : QExpr var fn DataCache.DataCacheState)
    (dcComb : QExpr var fn DataCache.DCacheWbCombOut)
    (stages : QExpr var fn StageRegs.PipeStagesState)
    (arbOut : QExpr var fn PipeArb.FourStageArbOut)
    (wbCommit : QExpr var fn PipeArb.WbCommit)
    (axiOut : QExpr var fn DbusAxi.DbusAxiOut)
    (dtlbOut : QExpr var fn Mmu.DtlbOut.qtype)
    (sramRd : QExpr var fn DataCache.DCacheSramRdIn)
    (dcExecAddr : QExpr var fn (.bits 32))
    (forceDp ptwDbusShare dcWbValid : QExpr var fn .bool) :
    QEExpr var fn DataCache.DCacheNextIn :=
  (quartz|
    let st := $stages; let ex := st.ex; let mem := st.mem; let wb := st.wb; let ptwSh := st.ptwShare
    let arb := $arbOut; let ax := $axiOut; let dt := $dtlbOut; let fdp := $forceDp
    { rst := $rst, state := $dc, wbComb := ($dcComb).internal
    , exec := { isValid := (ex.valid && ex.ctrl.mem.wb.memEn) || $ptwDbusShare
              , addrLo12 := ($dcExecAddr)[11:0]
              , req := { wr := ex.ctrl.mem.wb.memWr && !fdp
                       , size := if fdp then 2#2 else ex.inst[13:12]
                       , isLrsc := ex.ctrl.mem.wb.memLrsc && !fdp
                       , isAmo := ex.ctrl.memAmo && !fdp
                       , amoSwap := ex.inst[27], amoAlu := ex.inst[31:29] : Lsu.LsuDcReq }
              : DataCache.DCacheExecIn }
    , memStage := { isValid := (mem.valid && mem.ctrl.wb.memEn) || ptwSh.mem
                  , isStuck := arb.mem.isStuck, addrLo12 := mem.rfData[11:0]
                  , mmuRsp := { physicalAddress := dt.paddrHi ++ mem.rfData[11:0]
                              , isIoAccess := dt.isIoAccess, isPaging := dt.isPaging
                              , allowRead := dt.allowRead, allowWrite := dt.allowWrite
                              , exception := dt.exception, refilling := dt.refilling
                              : DataCache.DCacheMmuRsp } : DataCache.DCacheMemIn }
    , wb := { isValid := $dcWbValid, isStuck := arb.wb.isStuck
            , isFiring := ($wbCommit).fire, storeData := wb.storeData : DataCache.DCacheWbCtrlIn }
    , flushMem := { flushValid := ex.valid && ex.ctrl.memMgmt
                  , flushSingleLine := ex.inst[19:15] != 0#5, flushLineId := ex.rs1[11:5]
                  , memCmdReady := ax.cmdReady, memRspValid := ax.rsp.valid
                  , memRspData := ax.rsp.data, memRspError := ax.rsp.error
                  : DataCache.DCacheFlushMemIn }
    , sramRd := $sramRd : DataCache.DCacheNextIn })

/-- Pack Wave-4 `CsrTrap.CsrTrapNextIn` bundle. -/
@[reducible] def mkCsrNextIn {var fn}
    (rst : QExpr var fn .bool) (csr : QExpr var fn CsrTrap.CsrTrapState)
    (csrEarly : QExpr var fn CsrTrap.CsrTrapEarlyOut) (csrRmw : QExpr var fn CsrTrap.CsrRmwOut)
    (ft : QExpr var fn Fetch.FetchState) (stages : QExpr var fn StageRegs.PipeStagesState)
    (arbOut : QExpr var fn PipeArb.FourStageArbOut)
    (stitch : QExpr var fn Fetch.RvcStitchOut) (dec : QExpr var fn Decode.Rv32Decoded)
    (icRes : QExpr var fn ICache.ICacheLookupOut) (dcCpu : QExpr var fn DataCache.DCacheCpuOut)
    (dbgCtrl : QExpr var fn DebugCoreCtrl) (extIrq : QExpr var fn (.bits 32))
    (brJump exDbgBrk : QExpr var fn .bool) :
    QEExpr var fn CsrTrap.CsrTrapNextIn :=
  (quartz|
    let f := $ft; let st := $stages; let ex := st.ex; let wb := st.wb
    let arb := $arbOut; let sw := $stitch; let d := $dec; let ic := $icRes; let dc := $dcCpu
    { rst := $rst, st := $csr, early := $csrEarly, rmw := $csrRmw
    , ctrl := { decStuck := arb.dec.isStuck, decFlushed := arb.dec.isFlushed
              , exeStuck := arb.ex.isStuck, memStuck := arb.mem.isStuck, wbStuck := arb.wb.isStuck
              , memBranchFire := $brJump, exeEbreakFlush := $exDbgBrk : CsrTrap.CsrStageCtrlIn }
    , extIrq := $extIrq
    , dec := { inst := sw.decodeInst, liberatorReady := sw.decodeIsValid
             , instLegal := !sw.decodeIsValid || d.legal
             , iBusValid := f.s2Valid, iBusCacheMiss := ic.decodeCacheMiss
             , iBusMmuRefilling := ic.decodeMmuRefilling, iBusMmuException := ic.decodeMmuException
             , iBusError := ic.decodeError, iBusPcHi := f.s2Pc[31:2] : CsrTrap.CsrDecodeNextIn }
    , exe := { isValid := ex.valid, isCsr := ex.ctrl.mem.isCsr
             , csrReadOp := ex.ctrl.csrRdOp, csrWriteOp := ex.ctrl.csrWrOp
             , envCtrl := ex.ctrl.mem.wb.envCtrl, inst := ex.inst : CsrTrap.CsrExecuteNextIn }
    , wb := { isValid := wb.valid, memWr := wb.ctrl.memWr, pc := wb.pc, badAddr := wb.rfData
            , dcacheMmuException := dc.wbMmuException
            , dcacheUnaligned := dc.wbUnalignedAccess : CsrTrap.CsrWbNextIn }
    , debug := $dbgCtrl : CsrTrap.CsrTrapNextIn })

/-- Pure 4-wave acyclic `aclk↑` CPU core step (`4,213` FF, single-clock ISA verification target). -/
def stepCpuAclk : QCombModule (.pair CpuAclkState CpuAclkIn) CpuAclkStepOut where
  name := "stepCpuAclk"
  body := fun _ _ =>
    bindQFns (DbusAxi.dbusAxiFullOut.body _ _) fun axiFullOutFn =>
    bindQFns (CsrTrap.csrTrapEarlyMod.body _ _) fun csrEarlyFn =>
    bindQFns (Mmu.mmuLookup.body _ _) fun mmuLookupFn =>
    bindQFns (ICache.qICacheLookup.body _ _) fun icLookupFn =>
    bindQFns (Decode.rvcDecomp.body _ _) fun rvcDecompFn =>
    bindQFns (Decode.rv32Decode.body _ _) fun rv32DecFn =>
    bindQFns (DataCache.dcacheWbCombMod.body _ _) fun dcWbCombFn =>
    bindQFns (AluBranchShift.qSrcPlugin.body _ _) fun srcPluginFn =>
    bindQFns (AluBranchShift.qIntAlu.body _ _) fun intAluFn =>
    bindQFns (AluBranchShift.qBranchUnit.body _ _) fun branchUnitFn =>
    bindQFns (AluBranchShift.qShiftStage1.body _ _) fun shift1Fn =>
    bindQFns (AluBranchShift.qMemResultMux.body _ _) fun memResMuxFn =>
    bindQFns (Lsu.lsuStoreAlignMod.body _ _) fun storeAlignFn =>
    bindQFns (RegFile.qWbStageComb.body _ _) fun wbStageCombFn =>
    bindQFns (CsrTrap.csrRmwMod.body _ _) fun csrRmwFn =>
    bindQFns (PipeArb.wbCommitEval.body _ _) fun wbCommitFn =>
    bindQFns (RegFile.resolveOperand.body _ _) fun resolveOpFn =>
    bindQFns (PipeArb.fourStageArb.body _ _) fun fourStageArbFn =>
    bindQFns (PipeArb.jumpArb.body _ _) fun jumpArbFn =>
    bindQFns (Fetch.qNextPc.body _ _) fun nextPcFn =>
    bindQFns (Fetch.qFetchStep.step _ _) fun fetchNextFn =>
    bindQFns (Fetch.qDecompStep.step _ _) fun decompNextFn =>
    bindQFns (StageRegs.qStageRegsStep.step _ _) fun stageRegsNextFn =>
    bindQFns (RegFile.qRegFileNext.step _ _) fun regFileNextFn =>
    bindQFns (MulDiv.qMulDiv.step _ _) fun mulDivNextFn =>
    bindQFns (AesZkn.qAesZkn.step _ _) fun aesZknNextFn =>
    bindQFns (CsrTrap.csrTrapNextMod.body _ _) fun csrNextFn =>
    bindQFns (Mmu.mmuNext.body _ _) fun mmuNextFn =>
    bindQFns (ICache.qICacheNext.body _ _) fun icNextFn =>
    bindQFns (DataCache.dcacheNextMod.body _ _) fun dcNextFn =>
    bindQFns (DbusAxi.dbusAxiNext.body _ _) fun axiNextFn =>
    .retFn "stepCpuAclk" "arg" fun arg =>
      (quartz|
        let (st, inp) := arg
        let rst     := inp.rst
        let ft      := st.fetch; let decSt := st.decomp
        let stages  := st.stages; let ex := stages.ex; let mem := stages.mem; let wb := stages.wb
        let ptwSh   := stages.ptwShare
        let rf      := st.regFile; let md := st.mulDiv; let aes := st.aesZkn
        let csr     := st.csrTrap; let mmu := st.mmu
        let ic      := st.icache; let dc := st.dcache; let axi := st.dbusAxi
        let dbgM    := inp.dbgMoore; let dbgCtrl := dbgM.cpuCtrl; let dbgInj := dbgM.inject
        -- WAVE 1: State-Only / Early Views (DbusAxi, CsrTrap, Mmu)
        let axiOut := axiFullOutFn(axi)
        -- 1A. DataCache Wave-2 comb (state-only + axiOut) runs early so CsrTrap Wave-1 has DCache
        -- WB faults
        let dcWbValid := (wb.valid && wb.ctrl.memEn) || ptwSh.wb
        let dcComb := dcWbCombFn(
          { state := dc, wbValid := dcWbValid, wbStoreData := wb.storeData
          , memCmdReady := axiOut.cmdReady, memRspValid := axiOut.rsp.valid
          , memRspData := axiOut.rsp.data,
            memRspError := axiOut.rsp.error : DataCache.DCacheWbCombIn })
        let dcCpu := dcComb.cpu; let dcMem := dcComb.mem
        -- 1B. CsrTrap Wave-1 (`effPriv`, `mmuCsrView`, `inWfi`, `csrReadWord`, `wbTrap`, `wbJump`)
        let dbgCtrlTypes : DebugCoreCtrl :=
          { debugUsed := dbgCtrl.debugUsed, disableEbreak := dbgCtrl.disableEbreak
          , godmode := dbgCtrl.godmode, haltIt := dbgCtrl.haltIt, stepIt := dbgCtrl.stepIt }
        let csrEarly := csrEarlyFn(
          { st := csr, debug := dbgCtrlTypes
          , exeValid := ex.valid, exeEnvCtrl := ex.ctrl.mem.wb.envCtrl
          , wb := { isValid := wb.valid, memEnable := wb.ctrl.memEn, dcacheRedo := dcCpu.redo
                  , envCtrl := wb.ctrl.envCtrl, inst29_28 := wb.inst.xretPriv
                  , dcacheMmuException := dcCpu.wbMmuException
                  , dcacheAccessError := dcCpu.wbAccessError
                  , dcacheUnaligned := dcCpu.wbUnalignedAccess : CsrTrap.CsrWbEarlyIn }
          : CsrTrap.CsrTrapEarlyIn })
        -- 1C. Sv32 MMU Wave-1 Lookup (`itlb`, `dtlb`, `ptwCmdAddr`, `ptwCmdValid`)
        let mmuView := csrEarly.mmuCsrView
        let mmuRes := mmuLookupFn(
          { st := mmu
          , csr := { satpMode := mmuView.satp.mode, satpPpn20 := mmuView.satp.ppn[19:0]
                   , mxr := mmuView.mxr, sum := mmuView.sum,
                     mprv := mmuView.mprv : Mmu.MmuCsrCtrl.qtype }
          , priv := csr.file.privilege, mpp := csr.file.mstatus.mpp, godmode := dbgCtrl.godmode
          , ibusVaHi := ft.pcReg[31:12], dbusBypass := ptwSh.mem
          , dbusIsWrite := dc.stageA.req.wr, dbusVaHi := mem.rfData[31:12]
          : Mmu.MmuLookupIn.qtype })
        let itlbOut := mmuRes.itlb; let dtlbOut := mmuRes.dtlb
        -- WAVE 2: Stage Combinational Evaluation (ICache, Fetch/Decomp, Decode,
        --         AluBranchShift, LSU StoreAlign, RegFile WB, CsrRmw)
        -- 2A. ICache Wave-2 Lookup
        let icMmu : ICache.ICacheMmuLatch :=
          { tlb := { ppn := itlbOut.paddrHi, isPaging := itlbOut.isPaging
                   , allowExec := itlbOut.allowExecute, exception := itlbOut.exception
                   , refilling := itlbOut.refilling : ICache.ITlbLatch }
          , pageOff := ft.pcReg[11:0] }
        let icRes := icLookupFn(
          { state := ic, flush := false, fetchPc := ft.pcReg, mmu := icMmu
          , banksRd := inp.sramRd.icacheBanks,
            tagsRd := inp.sramRd.icacheTags : ICache.ICacheLookupIn })
        -- 2B. Fetch IBus response class + RVC halfword stitcher + RV32 decode + FENCE.I
        let ibusCls := $(Fetch.ibusRspClass (quartz| ft.s2Valid) (quartz| icRes.decodeMmuRefilling)
                          (quartz| icRes.decodeMmuException) (quartz| icRes.decodeCacheMiss)
                            (quartz| icRes.decodeError))
        let stitch := $(Fetch.rvcStitcher rvcDecompFn (quartz| decSt) (quartz| ft.s2Pc[1])
                          (quartz| ibusCls.decompInValid) (quartz| icRes.decodeData)
                          (quartz| dbgInj.injectFsm) (quartz| dbgInj.injectInst) (quartz|
                            dbgInj.stepInhibit))
        let dec := rv32DecFn(stitch.decodeInst)
        let icFlush := stitch.decodeIsValid && !stitch.decodeInst[14] && stitch.decodeInst[12] &&
                       !stitch.decodeInst[6] && stitch.decodeInst[3]
        let icPrefetchHalt := icRes.prefetchHalt || icFlush
        -- 2C. Execute-stage SrcPlugin, IntAlu, BranchUnit, ShiftStage1, LsuStoreAlign, CsrRmw
        let srcOut := srcPluginFn(
          { isRvc := ex.isRvc, rs1 := ex.rs1, rs2 := ex.rs2, pc := ex.pc, instHi := ex.inst[31:7]
          , src1Ctrl := ex.ctrl.src1Ctrl, src2Ctrl := ex.ctrl.src2Ctrl
          , forceZero := ex.ctrl.src2ForceZero, lessUnsigned := ex.ctrl.srcLessUns
          , useSub := ex.ctrl.srcUseSubLess : AluBranchShift.SrcPluginIn.qtype })
        let exAluOut := intAluFn(
          { aluCtrl := ex.ctrl.aluCtrl, bwCtrl := ex.ctrl.aluBwCtrl, src := srcOut
          : AluBranchShift.IntAluIn.qtype })
        let exBrOut := branchUnitFn(
          { brCtrl := ex.ctrl.branchCtrl, pred := ex.ctrl.predBranched, isRvc := ex.isRvc
          , rs1 := ex.rs1, pcHi := ex.pc[31:1], instHi := ex.inst[31:7], src := srcOut
          : AluBranchShift.BranchUnitIn.qtype })
        let exShift1 := shift1Fn(
          { shCtrl := ex.ctrl.mem.shiftCtrl, src1 := srcOut.src1, shamt := srcOut.src2[4:0]
          : AluBranchShift.ShiftStage1In.qtype })
        let exStoreData := storeAlignFn(
          { size := ex.inst[13:12], rs2 := ex.rs2 : Lsu.LsuStoreAlignIn })
        let csrRmw := csrRmwFn(
          { csrDecOh := csr.micro.csrDecOh, sipSoftSeip := csr.file.irqCsrs.sip[2]
          , csrReadWord := csrEarly.csrReadWord, src1 := srcOut.src1
          , funct3Lo2 := ex.inst[13:12] : CsrTrap.CsrRmwIn })
        -- 2D. Memory-stage result mux & WriteBack-stage result mux
        let memRfComb := memResMuxFn(
          { memValid := mem.valid, shCtrl := mem.ctrl.shiftCtrl
          , isDiv := mem.ctrl.isDiv, isCsr := mem.ctrl.isCsr
          , shiftRight := mem.shiftRight, exRfData := mem.rfData
          , divResult := md.div.divResult, csrRead := csrEarly.pipelinedCsrRead
          : AluBranchShift.MemResultMuxIn.qtype })
        let wbStageOut := wbStageCombFn(
          { wbValid := wb.valid, wbFunct3 := wb.inst.funct3, wbRfData := wb.rfData
          , wbIsAes := wb.ctrl.isAes, wbAesCalc := aes.m2wCalc
          , wbIsMul := wb.ctrl.isMul, wbMulLow := md.mulWb.mulLow, wbMulHh := md.mulWb.mulHH
          , wbMemEn := wb.ctrl.memEn, wbMemLrsc := wb.ctrl.memLrsc, wbMemWr := wb.ctrl.memWr
          , dcWbData := dcCpu.wbData, dcWbExclOk := dcCpu.wbExclusiveOk
          , dcRedo := dcCpu.redo, dcWbAccErr := dcCpu.wbAccessError
          , dcWbMmuExc := dcCpu.wbMmuException, dcWbUnalign := dcCpu.wbUnalignedAccess
          , wbIsDbusSharing := ptwSh.wb, dcWbHalt := dcCpu.wbHaltIt, wbRfWe := wb.ctrl.rfWe
          : RegFile.WbStageIn })
        -- WAVE 3: Central Arbitration, Hazard Resolution, Commit & Jump Arb
        -- 3A. WriteBack commit classifier & operand resolution (Decode hazard + bypass)
        let wbCommit := wbCommitFn(
          { wbValid := wb.valid, wbMemEn := wb.ctrl.memEn, wbDbusSharing := ptwSh.wb
          , wbRfWe := wb.ctrl.rfWe, wbEnvCtrl := wb.ctrl.envCtrl
          , dcRedo := dcCpu.redo, dcWbHalt := dcCpu.wbHaltIt
          , dcWbAccErr := dcCpu.wbAccessError, dcWbMmuExc := dcCpu.wbMmuException
          , dcWbUnalign := dcCpu.wbUnalignedAccess : PipeArb.WbCommitIn })
        let exTap : RegFile.BypassTap :=
          { valid := ex.valid, rfWr := ex.ctrl.mem.wb.rfWe, bypassable := ex.ctrl.bypEx
          , rd := ex.inst[11:7], data := exAluOut }
        let memTap : RegFile.BypassTap :=
          { valid := mem.valid, rfWr := mem.ctrl.wb.rfWe, bypassable := mem.ctrl.bypMem
          , rd := mem.inst.rd, data := memRfComb }
        let wbTap : RegFile.WbTap :=
          { valid := wb.valid, rfWr := wb.ctrl.rfWe, rd := wb.inst.rd, data := wbStageOut.wbFinal }
        let rs1Res := resolveOpFn(
          { state := rf, rsUse := dec.rs1Use, rsAddr := stitch.decodeInst[19:15]
          , ex := exTap, mem := memTap, wb := wbTap : RegFile.ResolveOperandIn })
        let rs2Res := resolveOpFn(
          { state := rf, rsUse := dec.rs2Use, rsAddr := stitch.decodeInst[24:20]
          , ex := exTap, mem := memTap, wb := wbTap : RegFile.ResolveOperandIn })
        -- 3B. Plugin arbitration requests → `fourStageArb`
        let effPriv         := csrEarly.effPriv
        let allowInterrupts := !(dbgCtrl.haltIt || dbgCtrl.stepIt)
        let wt              := csrEarly.wbTrap
        let csrJumpValid    := wt.anyTrap || wt.wbIsXret
        let exDbgBreakFire  := ex.valid && ex.ctrl.doEbreak && !mem.valid && !wb.valid
        let branchJumpValid := mem.valid && mem.branchDo
        let oh              := csr.micro.csrDecOh
        let privTooLow      := effPriv < ex.inst[29:28]
        let csrSelfExc      := ex.valid && (
          (ex.ctrl.mem.isCsr && (privTooLow || !((oh[25:0] != 0#26) ||
            ((oh[36:26] != 0#11) && ex.ctrl.csrRdOp)))) ||
          ((ex.ctrl.mem.wb.envCtrl == EnvCtrl.xret) && privTooLow) ||
          (ex.ctrl.mem.wb.envCtrl == EnvCtrl.ecall) ||
          ((ex.ctrl.mem.wb.envCtrl == EnvCtrl.ebreak) && !(dbgCtrl.debugUsed &&
            !dbgCtrl.disableEbreak)))
        let csrWriteSatp    :=
          oh[8] && ex.valid && ex.ctrl.mem.isCsr && ex.ctrl.csrWrOp && !privTooLow
        let reschedNxt      := (ex.valid && ex.ctrl.isSfenceVma) || csrWriteSatp
        let mmuBusy         := mmu.ptw.state != 0#3
        let predJumpVal     := stitch.decodeIsValid && dec.ctrl.predBranched
        let anyDecExc       := (stitch.decodeIsValid && !dec.legal) || ibusCls.ibusExc
        let decFlushNext    := predJumpVal || anyDecExc
        let wbExcValid      := !wbCommit.redo && (csr.micro.excPipe.excValids[3] || wbCommit.busExc)
        let exSelfStuck     := dcCpu.execHaltIt || (ex.valid && (
          dcCpu.execRefilling || ex.ctrl.doEbreak ||
          (ex.ctrl.memMgmt && !dcCpu.flushReady) ||
          ((ex.ctrl.mem.wb.envCtrl == EnvCtrl.wfi) && !csr.micro.wfiWake) ||
          ((ex.ctrl.mem.isCsr || ex.ctrl.isSfenceVma) && (mem.valid || wb.valid))))
        let decSelfStuck    :=
          (mmuBusy && mmu.ptw.portSortedOh[1] && stitch.decodeIsValid && dec.ctrl.memEn) ||
                               (dbgInj.injectFsm == 2#3) || mmuRes.ptwCmdValid ||
                               (stitch.decodeIsValid && (rs1Res.hazard || rs2Res.hazard)) ||
                               reschedNxt ||
                                 (csr.micro.pendingIrq.valid && allowInterrupts &&
                                   stitch.decodeIsValid) ||
                               wbCommit.isXret ||
                                 (mem.valid && (mem.ctrl.wb.envCtrl == EnvCtrl.xret)) ||
                               (ex.valid && (ex.ctrl.mem.wb.envCtrl == EnvCtrl.xret))
        let arbOut := fourStageArbFn(
          { rst := rst
          , dec := { isValid := stitch.decodeIsValid, haltItself := decSelfStuck,
            haltByOther := false
                   , flushIt := dbgInj.stepInhibit, flushNext := decFlushNext,
                     selfRemove := anyDecExc : PipeArb.StageArbReq }
          , ex  := { isValid := ex.valid, haltItself := exSelfStuck, haltByOther := false
                   , flushIt := exDbgBreakFire, flushNext := reschedNxt || csrSelfExc,
                     selfRemove := csrSelfExc : PipeArb.StageArbReq }
          , mem := { isValid := mem.valid,
            haltItself := mem.valid && mem.ctrl.isDiv && !md.div.divDone, haltByOther := false
                   , flushIt := false, flushNext := branchJumpValid,
                     selfRemove := false : PipeArb.StageArbReq }
          , wb  := { isValid := wb.valid, haltItself := wbCommit.stuck, haltByOther := false
                   , flushIt := false, flushNext := wbCommit.redo || wbCommit.busExc || csrJumpValid
                   , selfRemove := wbCommit.redo || wbCommit.busExc : PipeArb.StageArbReq }
          : PipeArb.FourStageArbIn })
        -- 3C. 5-Way Jump Priority Arbiter (`wbRedo > csrTrap > memBranch > exResched > decPredict`)
        -- & `nextPc`
        let medHitJump := $CsrTrap.medelegHit(csr.file.medeleg, csr.micro.excPipe.excCode)
        let tgtPrivIsS :=
          if csr.micro.excPipe.hadException then (!effPriv[1] &&
            medHitJump) else !csr.micro.pendingIrq.targetPrivM
        let csrJumpPc  := if wt.mretRaw then csr.file.mTrap.epc
                          else if wt.sretRaw then csr.file.sTrap.epc
                          else (if tgtPrivIsS
                            then csr.file.sTrap.tvecBase else csr.file.mTrap.tvecBase) ++ 0#2
        let dInstHi    := stitch.decodeInst[31:7]
        let predImmJ   := sext(32,
          dInstHi[24] ++ dInstHi[12:5] ++ dInstHi[13] ++ dInstHi[23:14] ++ 0#1)
        let predImmB   := sext(32,
          dInstHi[24] ++ dInstHi[0] ++ dInstHi[23:18] ++ dInstHi[4:1] ++ 0#1)
        let predJumpPc :=
          decSt.decodePc + (if dec.ctrl.branchCtrl == BranchCtrl.jal then predImmJ else predImmB)
        let jumpOut := jumpArbFn(
          { wbRedo     := { valid := wbCommit.redo, pc := wb.pc }
          , csrTrap    := { valid := csrJumpValid, pc := csrJumpPc }
          , memBranch  := { valid := branchJumpValid, pc := mem.branchCalcHi31 ++ 0#1 }
          , exResched  := { valid := reschedNxt, pc := decSt.decodePc }
          , decPredict := { valid := predJumpVal, pc := predJumpPc } : PipeArb.JumpArbIn })
        let pcSel := nextPcFn(
          { pcReg := ft.pcReg, inc := ft.inc, s2Pc := ft.s2Pc, throw2Reg := decSt.throw2Reg
          , redoFetch := ibusCls.redoFetch, jumpValid := jumpOut.valid,
            jumpPc := jumpOut.pc : Fetch.NextPcIn })
        -- 3D. Shared Fetch/MMU/Cache control handshakes
        let wbFlushNext := wbCommit.redo || wbCommit.busExc || csrJumpValid
        let anyExcVal   := wbExcValid || (!wbFlushNext && csr.micro.excPipe.excValids[2]) ||
                           (!arbOut.ex.isFlushed && (csr.micro.excPipe.excValids[1] ||
                             csrSelfExc)) ||
                           (!arbOut.dec.isFlushed && (csr.micro.excPipe.excValids[0] || anyDecExc))
        let ibusFlush   :=
          arbOut.dec.removeIt || (decFlushNext && !arbOut.dec.isStuck) || ibusCls.redoFetch
        let fetcherHalt := anyExcVal || csrJumpValid || exDbgBreakFire || dbgCtrl.haltIt ||
                           (dbgCtrl.stepIt && (ft.s1InValid || ft.s2Valid))
        let mmuIbusBusy := mmuBusy && mmu.ptw.portSortedOh[0]
        let s1OutRdy    :=
          !arbOut.dec.isStuck && ((!ft.s2Valid) || decFlushNext ||
            !stitch.nextThrow2) && !ibusCls.s2Halt
        let s1InRdy     := s1OutRdy && !mmuIbusBusy
        let pipeNoExcPending :=
          !(csr.micro.excPipe.excValids[3] || csr.micro.excPipe.excValids[2] ||
            csr.micro.excPipe.excValids[1])
        let forceDp     :=
          mmuRes.ptwCmdValid && !ex.valid && !mem.valid && !wb.valid && pipeNoExcPending
        let ptwDbusShare := !dcCpu.execRefilling && forceDp
        let mmuDbusRspClear := ptwSh.wb && !dcCpu.wbIsWrite && (dcCpu.redo || !dcCpu.wbHaltIt)
        -- WAVE 4: Pure Per-Unit Next-State Updates (explicit top-level `rst`)
        -- 4A. Fetch (`68` FF) & Decomp (`52` FF)
        let fetchRes := fetchNextFn(ft,
          { rst := rst, resetVec := inp.externalResetVector
          , step := { icPrefetchHalt := icPrefetchHalt, throw2Reg := decSt.throw2Reg
                    , decIsStuck := arbOut.dec.isStuck, decFlushNext := decFlushNext
                    , nextThrow2 := stitch.nextThrow2, s2Halt := ibusCls.s2Halt
                    , mmuIbusBusy := mmuIbusBusy, fetcherHalt := fetcherHalt
                    , ibusFlush := ibusFlush, redoFetch := ibusCls.redoFetch
                    , jumpValid := jumpOut.valid, jumpPc := jumpOut.pc : Fetch.FetchStepIn }
          : Fetch.FetchModIn })
        let decompRes := decompNextFn(decSt,
          { rst := rst, resetVec := inp.externalResetVector
          , step := { icData := icRes.decodeData, decIsStuck := arbOut.dec.isStuck
                    , decRemoveIt := arbOut.dec.removeIt, decFlushNext := decFlushNext
                    , decIsFiring := arbOut.dec.isFiring, jumpValid := jumpOut.valid,
                      jumpPc := jumpOut.pc
                    , decompInValid := ibusCls.decompInValid,
                      decompOutValid := stitch.decompOutValid
                    , throw2 := stitch.throw2, bufFill := stitch.bufFill,
                      nextThrow2 := stitch.nextThrow2
                    , injectedDecode := stitch.injectedDecode,
                      decodeIsRvc := stitch.decodeIsRvc : Fetch.DecompStepIn }
          : Fetch.DecompModIn })
        -- 4B. StageRegs (`508` FF: `ExStage` 169 + `MemStage` 221 + `WbStage` 116 + `PtwDbusShare`
        -- 2)
        let decPcHalf := decSt.decodePc[31:1]
        let bps := dbgM.breakpoints
        let bpHit := (bps[0#2].valid && (bps[0#2].pcHi == decPcHalf)) ||
                     (bps[1#2].valid && (bps[1#2].pcHi == decPcHalf)) ||
                     (bps[2#2].valid && (bps[2#2].pcHi == decPcHalf)) ||
                     (bps[3#2].valid && (bps[3#2].pcHi == decPcHalf))
        let decDoEbreak :=
          !dbgCtrl.haltIt && ((dec.ctrl.envCtrl)[2] ||
            bpHit) && dbgCtrl.debugUsed && !dbgCtrl.disableEbreak
        let decExCtrl := $mkDecExCtrl(dec.ctrl, decDoEbreak)
        let stagesRes := stageRegsNextFn(stages,
          { rst := rst
          , arb := { decValid := stitch.decodeIsValid, decMoving := arbOut.dec.isMoving
                   , exStuck := arbOut.ex.isStuck, exMoving := arbOut.ex.isMoving,
                     exRemoveIt := arbOut.ex.removeIt
                   , memStuck := arbOut.mem.isStuck, memMoving := arbOut.mem.isMoving,
                     memRemoveIt := arbOut.mem.removeIt
                   , wbStuck := arbOut.wb.isStuck, wbRemoveIt := arbOut.wb.removeIt,
                     wbExcValid := wbExcValid
                   : StageRegs.StageArbCtrl }
          , dp  := { decodePc := decSt.decodePc, decodeInst := stitch.decodeInst
                   , decodeIsRvc := stitch.decodeIsRvc, decodeCtrl := decExCtrl
                   , decodeRs1 := rs1Res.value, decodeRs2 := rs2Res.value
                   , exAluOut := exAluOut, exBranchDo := exBrOut.branchDo
                   , exBranchCalcHi31 := exBrOut.targetPcHi, exShiftRight := exShift1
                   , exStoreData := exStoreData, memRfWriteData := memRfComb
                   , forceDp := forceDp, ptwAddr := mmuRes.ptwCmdAddr ++ 0#2
                   , dcExecRefilling := dcCpu.execRefilling, mmuDbusRspClear := mmuDbusRspClear
                   : StageRegs.StageDatapathIn }
          : StageRegs.StageRegsStepIn })
        -- 4C. RegFile (`1,063` FF = `bootX0Clr` 1 + `wbBuf` 38 + `regFile` 1,024)
        let rfRes := regFileNextFn(rf,
          { rst := rst, wbRd := wb.inst.rd, wbFinal := wbStageOut.wbFinal,
            wbFire := wbStageOut.wbFire
          : RegFile.RegFileNextIn })
        -- 4D. MulDiv (`352` FF) & AesZkn (`64` FF)
        let mdRes := mulDivNextFn(md,
          { div := { rst := rst, wbStuck := arbOut.wb.isStuck, memValid := mem.valid
                   , memIsDiv := mem.ctrl.isDiv, memInst13 := mem.inst.funct3[1]
                   , exIsDiv := ex.ctrl.mem.isDiv, exInst13 := ex.inst[13]
                   , exRs1Signed := ex.ctrl.isRs1Signed, exRs2Signed := ex.ctrl.isRs2Signed
                   , exRs1 := ex.rs1, exRs2 := ex.rs2 : MulDiv.DivRegsIn.qtype }
          , memStuck := arbOut.mem.isStuck
          , exMulOp := ex.inst[13:12], wbMulOp := wb.inst.funct3[1:0] : MulDiv.MulDivIn.qtype })
        let aesRes := aesZknNextFn(aes,
          { exOp := ex.inst[26] ++ ex.inst[27], exBs := ex.inst[31:30], exRs2 := ex.rs2
          , memOp := mem.inst.opLo2[0] ++ mem.inst.opLo2[1], memBs := mem.inst.hi2,
            memRs1 := mem.rs1
          , wbStuck := arbOut.wb.isStuck : AesZkn.AesZknIn.qtype })
        -- 4E. CsrTrap (`709` FF = `CsrFile` 590 + `CsrMicro` 119)
        let decFlushedForCsr := arbOut.dec.isFlushed
        let csrNextIn := $mkCsrNextIn(rst, csr, csrEarly, csrRmw, ft, stages, arbOut,
          stitch, dec, icRes, dcCpu, dbgCtrlTypes, inp.extIrq, branchJumpValid, exDbgBreakFire)
        let csrNext := csrNextFn(csrNextIn)
        -- 4F. Sv32 MMU (`831` FF = `itlb` 379 + `dtlb` 379 + `ptw` 73)
        let dcWbRaw  := dcCpu.wbData
        let dcByte0  := $qMux4(wb.rfData[1:0], dcWbRaw[7:0], dcWbRaw[15:8], dcWbRaw[23:16],
          dcWbRaw[31:24])
        let dcHalf0  := (if wb.rfData[1] then dcWbRaw[31:24] else dcWbRaw[15:8]) ++ dcByte0
        let dcWordLd := dcWbRaw[31:16] ++ dcHalf0
        let dcRspData := if wb.ctrl.memLrsc && wb.ctrl.memWr
                           then zext(32, !dcCpu.wbExclusiveOk) else dcWordLd
        let ptwPte : Mmu.Sv32PteLite.qtype :=
          { ppn1 := dcRspData[29:20], ppn0 := dcRspData[19:10]
          , u := dcRspData[4], x := dcRspData[3], w := dcRspData[2], r := dcRspData[1],
            v := dcRspData[0] }
        let ptwRspFromDc : Mmu.PtwRsp.qtype :=
          { valid := ptwSh.wb && !dcCpu.wbIsWrite && !(dcCpu.wbHaltIt && !dcCpu.redo)
          , error := dcCpu.wbAccessError || dcCpu.wbUnalignedAccess
          , redo  := dcCpu.redo
          , pte   := ptwPte }
        let mmuFlushAll :=
          (ex.ctrl.isSfenceVma2 && ex.valid && !arbOut.ex.isStuck && !arbOut.ex.removeIt) ||
                           (csrWriteSatp && !arbOut.ex.isStuck)
        let mmuNext := mmuNextFn(rst, (mmu, (mmuRes,
          { flushAll := mmuFlushAll, contextSwitching := csrJumpValid
          , pipeNoExcPending := pipeNoExcPending, execNotStuck := !arbOut.ex.isStuck
          , execValid := ex.valid, memValid := mem.valid, memEnable := mem.ctrl.wb.memEn
          , lastStageValid := wb.valid, dcacheExecRefill := dcCpu.execRefilling
          , ibusValid := ft.s1InValid, ibusVaHi := ft.pcReg[31:12], dbusVaHi := mem.rfData[31:12]
          , dBusRsp := ptwRspFromDc : Mmu.MmuLateIn.qtype })))
        -- 4G. ICache (`114` FF + 4 bank cmds + 4 tag cmds)
        let icFillValid :=
          ft.s2Valid && icRes.decodeCacheMiss && !icRes.decodeMmuRefilling &&
            !icRes.decodeMmuException
        let icNext := icNextFn(
          { rst := rst, state := ic, hit := icRes.hit, mmu := icMmu
          , ctrl := { flush := icFlush, prefetchPc := pcSel[31:1] ++ false
                    , fetchValid := ft.s1InValid
                    , fetchStuck := !s1InRdy, decodeStuck := !s1OutRdy
                    , fillValid := icFillValid, fillAddr := icRes.decodePhysAddr[31:5] ++ 0#5
                    , memCmdReady := inp.ibusRsp.cmdReady, memRspValid := inp.ibusRsp.rspValid
                    , memRspData := inp.ibusRsp.rspData, memRspError := inp.ibusRsp.rspResp != 0#2
                    : ICache.ICacheNextCtrlIn }
          : ICache.ICacheNextModIn })
        -- 4H. DataCache (`264` FF + 4 data cmds + 4 tag cmds)
        let dcExecAddr := if forceDp then mmuRes.ptwCmdAddr ++ 0#2 else srcOut.addSub
        let dcNextIn := $mkDcNextIn(rst, dc, dcComb, stages, arbOut, wbCommit,
          axiOut, dtlbOut, inp.sramRd.dcache, dcExecAddr, forceDp, ptwDbusShare, dcWbValid)
        let dcNext := dcNextFn(dcNextIn)
        -- 4I. DBus AXI4 Master Bridge (`188` FF)
        let axiNext := axiNextFn(rst, (axi,
          { cmdValid := dcMem.cmdValid
          , cmdPayload := { wr := dcMem.cmdWr, address := dcMem.cmdAddr, data := dcMem.cmdData
                          , mask := dcMem.cmdMask, size := dcMem.cmdSize, last := dcMem.cmdLast
                          : DbusAxi.DbusCmdPayload }
          , awReady := inp.dbusAxi.awReady, wReady := inp.dbusAxi.wReady,
            bValid := inp.dbusAxi.bValid
          , arReady := inp.dbusAxi.arReady, rValid := inp.dbusAxi.rValid
          , rResp := inp.dbusAxi.rResp, rData := inp.dbusAxi.rData : DbusAxi.DbusAxiIn }))
        -- 4J. Assemble `CpuAclkState` (`4,213` FF), taped-out `VexCoreOut`, and `DebugCoreTapIn`
        let cpuNext : CpuAclkState :=
          { fetch := fetchRes.1, decomp := decompRes.1, stages := stagesRes.1, regFile := rfRes.1
          , mulDiv := mdRes.1, aesZkn := aesRes.1, csrTrap := csrNext, mmu := mmuNext
          , icache := icNext.1, dcache := dcNext.state, dbusAxi := axiNext }
        let coreOut : VexCoreOut :=
          { satpAsid    := csr.file.satp.asid
          , privilege   := csrEarly.effPriv
          , inWfi       := csrEarly.inWfi
          , dbgResetOut := dbgM.debugResetOut
          , jtagTdo     := inp.jtagTdo
          , ibusCmd     := { cmdValid := icRes.memCmdValid, cmdAddr := icRes.memCmdAddr,
            cmdSize := icRes.memCmdSize }
          , dbusAxi     := axiOut
          , sramCmd     := { icacheBanks := icNext.2.1, icacheTags := icNext.2.2,
            dcache := dcNext.sram } }
        let dbgTap := $mkCpuDbgTap(ft, decSt, stages, md, aes, icRes, dcCpu)
        { cpuNext := cpuNext, coreOut := coreOut, dbgTap := dbgTap
        , decIsStuck := arbOut.dec.isStuck, decIsFiring := arbOut.dec.isFiring : CpuAclkStepOut })

/-! ## 3. Thin 3-Clock-Domain `qVexRiscvCore` Wrapper (`4,625` FF, Decision 12) -/

/-- Canonical unified `4,625`-FF `VexRiscvAxi4` V2 core composing the `4` tick-free domain steppers
(`stepCpuAclk` 4,213 FF, `stepDebugAclk` 327 FF, `stepJtagTckPos` 84 FF, `stepJtagTckNeg` 1 FF)
with per-domain `qRegEn` clock gating. -/
def qVexRiscvCore : QSeqModule VexCoreIn VexCoreState VexCoreOut :=
  mkSeq "VexRiscvCore" <|
    bindQFns (Debug.debugAclkMooreOut.body _ _) fun dbgMooreFn =>
    bindQFns (stepCpuAclk.body _ _) fun cpuStepFn =>
    bindQFns (Debug.stepDebugAclk.body _ _) fun dbgAclkFn =>
    bindQFns (Debug.stepJtagTckPos.body _ _) fun tckPosFn =>
    bindQFns (Debug.stepJtagTckNeg.body _ _) fun tckNegFn =>
    .retFn "step_VexRiscvCore" "arg" fun arg =>
      (quartz|
        let (st, inp) := arg
        let ticks    := inp.ticks
        let dbgMoore := dbgMooreFn(st.debugAclk)
        let cpuIn : CpuAclkIn :=
          { rst := inp.rst, externalResetVector := inp.externalResetVector
          , extIrq := inp.extIrq, ibusRsp := inp.ibusRsp, dbusAxi := inp.dbusAxi
          , sramRd := inp.sramRd, dbgMoore := dbgMoore, jtagTdo := st.jtagTckNeg.tdoReg }
        let cpuOut := cpuStepFn(st.cpuAclk, cpuIn)
        let dbgAclkRes := dbgAclkFn(st.debugAclk,
          { rst := inp.rst, debugReset := inp.debugReset
          , flowCcSrc := st.jtagTckPos.flowCcSrc, core := cpuOut.dbgTap
          , decIsStuck := cpuOut.decIsStuck,
            decIsFiring := cpuOut.decIsFiring : Debug.DebugAclkIn })
        let tckPosNext := tckPosFn(st.jtagTckPos,
          { jtag := inp.jtag, rsp := dbgMoore.rsp : Debug.JtagTckPosIn })
        let tckNegNext := tckNegFn(st.jtagTckNeg,
          { tap := st.jtagTckPos.tap : Debug.JtagTckNegIn })
        let stNext : VexCoreState :=
          { cpuAclk    := $qRegEn(ticks.tickAclkPos, st.cpuAclk,    cpuOut.cpuNext)
          , debugAclk  := $qRegEn(ticks.tickAclkPos, st.debugAclk,  dbgAclkRes.1)
          , jtagTckPos := $qRegEn(ticks.tickTckPos,  st.jtagTckPos, tckPosNext)
          , jtagTckNeg := $qRegEn(ticks.tickTckNeg,  st.jtagTckNeg, tckNegNext) }
        (stNext, cpuOut.coreOut))

/-! ## 4. Exact `4,625`-FF Partition, O(1) `.Wf`, `stepFn_eq` & Per-Domain Quiescence (`<= std3`) -/

/-- Exact `4,625`-FF zero-padding state partition (`4,213 + 327 + 84 + 1 = 4,625`). -/
theorem vexCoreState_exact_4625 :
    Fetch.FetchState.size = 68 ∧
    Fetch.DecompState.size = 52 ∧
    StageRegs.PipeStagesState.size = 508 ∧
    RegFile.RegFileState.size = 1063 ∧
    MulDiv.MulDivState.qtype.size = 352 ∧
    AesZkn.AesZknState.qtype.size = 64 ∧
    CsrTrap.CsrTrapState.size = 709 ∧
    Mmu.MmuState.qtype.size = 831 ∧
    ICache.ICacheState.size = 114 ∧
    DataCache.DataCacheState.size = 264 ∧
    DbusAxi.DbusAxiState.size = 188 ∧
    CpuAclkState.size = 4213 ∧
    Debug.DebugAclkState.size = 327 ∧
    Debug.JtagTckPosState.size = 84 ∧
    Debug.JtagTckNegState.size = 1 ∧
    VexCoreState.size = 4625 ∧
    CpuAclkState.wf = true ∧ CpuAclkState.hasNoPadding = true ∧
    VexCoreState.wf = true ∧ VexCoreState.hasNoPadding = true ∧
    VexCoreIn.wf = true ∧ VexCoreIn.hasNoPadding = true ∧
    VexCoreOut.wf = true ∧ VexCoreOut.hasNoPadding = true := by
  decide

/-- O(1) modular `.Wf` proof of `stepCpuAclk` via `FastWf.QFnsRel.bindClosed`. -/
theorem stepCpuAclk_wf : stepCpuAclk.Wf := by
  intro var1 var2 fn1 fn2
  unfold stepCpuAclk
  dsimp only
  refine QFnsRel.bindClosed DbusAxi.dbusAxiFullOut_wf fun _ _ =>
         QFnsRel.bindClosed CsrTrap.csrTrapEarlyMod_wf fun _ _ =>
         QFnsRel.bindClosed Mmu.mmuLookup_wf fun _ _ =>
         QFnsRel.bindClosed ICache.qICacheLookup_wf fun _ _ =>
         QFnsRel.bindClosed Decode.rvcDecomp_wf fun _ _ =>
         QFnsRel.bindClosed Decode.rv32Decode_wf fun _ _ =>
         QFnsRel.bindClosed DataCache.dcacheWbCombMod_wf fun _ _ =>
         QFnsRel.bindClosed AluBranchShift.qSrcPlugin_wf fun _ _ =>
         QFnsRel.bindClosed AluBranchShift.qIntAlu_wf fun _ _ =>
         QFnsRel.bindClosed AluBranchShift.qBranchUnit_wf fun _ _ =>
         QFnsRel.bindClosed AluBranchShift.qShiftStage1_wf fun _ _ =>
         QFnsRel.bindClosed AluBranchShift.qMemResultMux_wf fun _ _ =>
         QFnsRel.bindClosed Lsu.lsuStoreAlignMod_wf fun _ _ =>
         QFnsRel.bindClosed RegFile.qWbStageComb_wf fun _ _ =>
         QFnsRel.bindClosed CsrTrap.csrRmwMod_wf fun _ _ =>
         QFnsRel.bindClosed PipeArb.wbCommitEval_wf fun _ _ =>
         QFnsRel.bindClosed RegFile.resolveOperand_wf fun _ _ =>
         QFnsRel.bindClosed PipeArb.fourStageArb_wf fun _ _ =>
         QFnsRel.bindClosed PipeArb.jumpArb_wf fun _ _ =>
         QFnsRel.bindClosed Fetch.qNextPc_wf fun _ _ =>
         QFnsRel.bindClosed Fetch.qFetchStep_wf.1 fun _ _ =>
         QFnsRel.bindClosed Fetch.qDecompStep_wf.1 fun _ _ =>
         QFnsRel.bindClosed StageRegs.qStageRegsStep_wf.1 fun _ _ =>
         QFnsRel.bindClosed RegFile.qRegFileNext_wf.1 fun _ _ =>
         QFnsRel.bindClosed MulDiv.qMulDiv_wf.1 fun _ _ =>
         QFnsRel.bindClosed AesZkn.qAesZkn_wf.1 fun _ _ =>
         QFnsRel.bindClosed CsrTrap.csrTrapNextMod_wf fun _ _ =>
         QFnsRel.bindClosed Mmu.mmuNext_wf fun _ _ =>
         QFnsRel.bindClosed ICache.qICacheNext_wf fun _ _ =>
         QFnsRel.bindClosed DataCache.dcacheNextMod_wf fun _ _ =>
         QFnsRel.bindClosed DbusAxi.dbusAxiNext_wf fun _ _ => ?_
  dsimp only [Fetch.ibusRspClass, Fetch.rvcStitcher, CsrTrap.medelegHit, qMux4,
    mkDecExCtrl, mkCpuDbgTap, mkDcNextIn, mkCsrNextIn]
  fast_quartz_wf

/-- O(1) modular `.Wf` proof of `qVexRiscvCore` (`4,625` FF) via `FastWf.QFnsRel.bindClosed`. -/
theorem qVexRiscvCore_wf : qVexRiscvCore.Wf := by
  refine ⟨?_, QSeqModule.wf_bads_nil⟩
  intro var1 var2 fn1 fn2
  unfold qVexRiscvCore mkSeq
  dsimp only
  refine QFnsRel.bindClosed Debug.debugAclkMooreOut_wf fun _ _ =>
         QFnsRel.bindClosed stepCpuAclk_wf fun _ _ =>
         QFnsRel.bindClosed Debug.stepDebugAclk_wf fun _ _ =>
         QFnsRel.bindClosed Debug.stepJtagTckPos_wf fun _ _ =>
         QFnsRel.bindClosed Debug.stepJtagTckNeg_wf fun _ _ => ?_
  dsimp only [qRegEn]
  fast_quartz_wf

/-- Denotational evaluation of a combinational `QCombModule`. -/
abbrev combEval {In Out : QType} (m : QCombModule In Out) : In.interp → Out.interp :=
  (m.body QType.interp QType.interpFn).interp

/-- Compositional `stepFn` equation decomposing `qVexRiscvCore.stepFn` cleanly into the
`4` tick-free domain steppers (`stepCpuAclk`, `stepDebugAclk`, `stepJtagTckPos`, `stepJtagTckNeg`).
-/
theorem qVexRiscvCore_stepFn_eq
    (st : VexCoreState.interp) (inp : VexCoreIn.interp) :
    let (cpuSt, dbgSt, tckPosSt, tckNegSt, ()) := st
    let (ticks, rst, debugReset, resetVec, extIrq, jtag, ibusRsp, dbusAxi, sramRd, ()) := inp
    let (tickTckPos, tickTckNeg, tickAclkPos, ()) := ticks
    let dbgMoore := combEval Debug.debugAclkMooreOut dbgSt
    let cpuOut   := combEval stepCpuAclk (cpuSt, (rst, resetVec, extIrq, ibusRsp, dbusAxi, sramRd,
      dbgMoore, tckNegSt.1, ()))
    let (cpuNext, coreOut, dbgTap, decStuck, decFiring, ()) := cpuOut
    let dbgAclkNext := (combEval Debug.stepDebugAclk (dbgSt, (rst, debugReset, tckPosSt.2.1,
      dbgTap, decStuck, decFiring, ()))).1
    let tckPosNext  := combEval Debug.stepJtagTckPos (tckPosSt, (jtag, dbgMoore.2.2.2.2.2.1, ()))
    let tckNegNext  := combEval Debug.stepJtagTckNeg (tckNegSt, (tckPosSt.1, ()))
    qVexRiscvCore.stepFn st inp =
      (( (if tickAclkPos != 0#1 then cpuNext    else cpuSt)
       , (if tickAclkPos != 0#1 then dbgAclkNext else dbgSt)
       , (if tickTckPos  != 0#1 then tckPosNext  else tckPosSt)
       , (if tickTckNeg  != 0#1 then tckNegNext  else tckNegSt)
       , ()), coreOut) := by
  rcases st with ⟨cpuSt, dbgSt, tckPosSt, tckNegSt, ⟨⟩⟩
  rcases inp with ⟨⟨tickTckPos, tickTckNeg, tickAclkPos, ⟨⟩⟩, rst, debugReset, resetVec, extIrq,
    jtag, ibusRsp, dbusAxi, sramRd, ⟨⟩⟩
  dsimp only [QSeqModule.stepFn, qVexRiscvCore, mkSeq, combEval]
  rw [bindQFns_interp, bindQFns_interp, bindQFns_interp, bindQFns_interp, bindQFns_interp]
  rfl

/-- Per-domain quiescence: when `tickAclkPos = 0`, both `cpuAclk` (`4,213` FF) and `debugAclk`
  (`327`
  FF) hold state. -/
theorem qVexRiscvCore_aclk_quiescent
    (st : VexCoreState.interp) (inp : VexCoreIn.interp)
    (hNoAclk : inp.1.2.2.1 = 0#1) :
    (qVexRiscvCore.stepFn st inp).1.1 = st.1 ∧
    (qVexRiscvCore.stepFn st inp).1.2.1 = st.2.1 := by
  rcases st with ⟨cpuSt, dbgSt, tckPosSt, tckNegSt, ⟨⟩⟩
  rcases inp with ⟨⟨tickTckPos, tickTckNeg, tickAclkPos, ⟨⟩⟩, rst, debugReset, resetVec, extIrq,
    jtag, ibusRsp, dbusAxi, sramRd, ⟨⟩⟩
  dsimp only at hNoAclk
  subst hNoAclk
  have h := qVexRiscvCore_stepFn_eq (cpuSt, dbgSt, tckPosSt, tckNegSt, ())
              ((tickTckPos, tickTckNeg, 0#1, ()), rst, debugReset, resetVec, extIrq, jtag, ibusRsp,
                dbusAxi, sramRd, ())
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
  rw [h]
  exact ⟨rfl, rfl⟩

/-- Per-domain quiescence: when `tickTckPos = 0 ∧ tickTckNeg = 0`, both `jtagTckPos` (`84` FF) and
  `jtagTckNeg` (`1` FF) hold state. -/
theorem qVexRiscvCore_tck_quiescent
    (st : VexCoreState.interp) (inp : VexCoreIn.interp)
    (hNoTckPos : inp.1.1 = 0#1) (hNoTckNeg : inp.1.2.1 = 0#1) :
    (qVexRiscvCore.stepFn st inp).1.2.2.1 = st.2.2.1 ∧
    (qVexRiscvCore.stepFn st inp).1.2.2.2.1 = st.2.2.2.1 := by
  rcases st with ⟨cpuSt, dbgSt, tckPosSt, tckNegSt, ⟨⟩⟩
  rcases inp with ⟨⟨tickTckPos, tickTckNeg, tickAclkPos, ⟨⟩⟩, rst, debugReset, resetVec, extIrq,
    jtag, ibusRsp, dbusAxi, sramRd, ⟨⟩⟩
  dsimp only at hNoTckPos hNoTckNeg
  subst hNoTckPos; subst hNoTckNeg
  have h := qVexRiscvCore_stepFn_eq (cpuSt, dbgSt, tckPosSt, tckNegSt, ())
              ((0#1, 0#1, tickAclkPos, ()), rst, debugReset, resetVec, extIrq, jtag, ibusRsp,
                dbusAxi, sramRd, ())
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
  rw [h]
  exact ⟨rfl, rfl⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Core
