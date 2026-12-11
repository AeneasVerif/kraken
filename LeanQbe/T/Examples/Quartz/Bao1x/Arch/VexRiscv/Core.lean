/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AddrMap
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiTypes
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
# Unified 4-Wave `VexRiscvAxi4` Architectural Core Quartz (`4,625` FF)
  (`LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Core`)

Top-level composition of all `16` `LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.*` units into a
single executable Quartz sequential core (`qVexRiscvCore: QSeqModule VexCoreIn VexCoreState
VexCoreOut`)
implementing:
1. **Exact `4,625`-FF `VexCoreState` Partition (`hasNoPadding = true`):**
     - `cpuAclk: CpuAclkState` (`4,213` FF = `fetch` 68 + `decomp` 52 + `stages` 508 + `regFile`
     1,063 +
     `mulDiv` 352 + `aesZkn` 64 + `csrTrap` 709 + `mmu` 831 + `icache` 114 + `dcache` 264 +
     `dbusAxi` 188)
   - `debugAclk: DebugAclkState` (`327` FF incl. `DebugInject` 36)
   - `jtagTckPos: JtagTckPosState` (`84` FF)
   - `jtagTckNeg: JtagTckNegState` (`1` FF)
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
     - **Wave 4 (Pure Per-Unit Next-State with explicit `rst:.bool`):** all `10` `CpuAclk` units +
     taped-out `CoreOut` + `DbgTap`
3. **Four Tick-Free Steppers + Thin 3-Domain Wrapper (`qVexRiscvCore`):**
   `stepCpuAclk` (`4,213` FF), `stepDebugAclk` (`327` FF), `stepJtagTckPos` (`84` FF),
   `stepJtagTckNeg` (`1` FF)
   gated cleanly at the core boundary by `ticks.{tickAclkPos, tickTckPos, tickTckNeg}` via `qRegEn`.
-/

set_option autoImplicit false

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

-- External IBus AXI4 read-response pins (`68` bits, typed `AxiResp`).
quartz_struct! IBusMemRspInRec where
  cmdReady : BitVec 1
  rspValid : BitVec 1
  rspData  : BitVec 64
  rspResp  : Soc.AxiTypes.AxiResp

-- External DBus AXI4 slave response pins unified on `Soc.AxiTypes` (`AxiBChan`, `AxiRChan`).
quartz_struct! DBusAxiRspInRec where
  awReady : BitVec 1
  wReady  : BitVec 1
  b       : Soc.AxiTypes.AxiBChan
  arReady : BitVec 1
  r       : Soc.AxiTypes.AxiRChan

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

-- External `VexCore` input bundle (explicit `rst`, `debugReset`, `extIrq : BitVec 32`).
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

-- Pure Moore SoC-facing CPU state projection (`satpAsid`, `effPriv`, `inWfi`, `ibusArValid`).
quartz_struct! VexCoreMooreOutRec where
  satpAsid    : BitVec 9
  effPriv     : PrivMode
  inWfi       : BitVec 1
  ibusArValid : BitVec 1

-- External `16`-macro cache SRAM command bundle (`4` ICache banks + `4` ICache tags + `4` DCache
-- data + `4` DCache tags).
quartz_struct! CacheSramCmdOutRec where
  icacheBanks : ICache.ICacheBanksOut
  icacheTags  : ICache.ICacheTagsOut
  dcache      : DataCache.DCacheSramCmdsRec

-- Taped-out external `VexRiscvAxi4` output pins (`satpAsid`, `privilege`,
-- `inWfi`, `dbgResetOut`, `jtagTdo`, `ibusCmd`, `dbusAxi`, and all `16` cache SRAM cmds).
quartz_struct! VexCoreOutRec where
  satpAsid    : BitVec 9
  privilege   : PrivMode
  inWfi       : BitVec 1
  dbgResetOut : BitVec 1
  jtagTdo     : BitVec 1
  ibusCmd     : IBusMemCmdOutRec
  dbusAxi     : DbusAxi.DbusAxiOutRec
  sramCmd     : CacheSramCmdOutRec

-- Output of the tick-free `stepCpuAclk` (`4,213` FF next-state + `VexCoreOut` + `DebugCoreTapIn` +
-- decode handshakes).
quartz_struct! CpuAclkStepOutRec where
  cpuNext     : CpuAclkStateRec
  coreOut     : VexCoreOutRec
  dbgTap      : Debug.DebugCoreTapInRec
  decIsStuck  : BitVec 1
  decIsFiring : BitVec 1

end

@[expose] public section

abbrev CpuAclkState    : QType := CpuAclkStateRec.qtype
abbrev VexCoreState  : QType := VexCoreStateRec.qtype
abbrev IBusMemRspIn    : QType := IBusMemRspInRec.qtype
abbrev DBusAxiRspIn    : QType := DBusAxiRspInRec.qtype
abbrev CacheSramRdIn : QType := CacheSramRdInRec.qtype
abbrev IBusMemCmdOut   : QType := IBusMemCmdOutRec.qtype
abbrev VexCoreIn       : QType := VexCoreInRec.qtype
abbrev CpuAclkIn       : QType := CpuAclkInRec.qtype
abbrev VexCoreMooreOut : QType := VexCoreMooreOutRec.qtype

/-- External `16`-macro cache SRAM command bundle (`4` ICache banks + `4` ICache tags + `4` DCache
  data + `4` DCache tags). -/
abbrev CacheSramCmdOut : QType := CacheSramCmdOutRec.qtype

/-- Taped-out external `VexRiscvAxi4` output pins (`satpAsid`, `privilege`,
`inWfi`, `dbgResetOut`, `jtagTdo`, `ibusCmd`, `dbusAxi`, and all `16` cache SRAM cmds). -/
abbrev VexCoreOut : QType := VexCoreOutRec.qtype

/-- Output of the tick-free `stepCpuAclk` (`4,213` FF next-state + `VexCoreOut` + `DebugCoreTapIn` +
  decode handshakes). -/
abbrev CpuAclkStepOut : QType := CpuAclkStepOutRec.qtype

/-! ## 2. Tick-Free 4-Wave Acyclic `stepCpuAclk` (`4,213` FF) -/


/-- Pure Moore SoC-facing views of `CpuAclkState` + `DebugCoreCtrl.godmode`
(`satpAsid`, `effPriv`, `inWfi`, `ibusArValid`), keeping deep CPU-state field reaches local to
`Core`. -/
@[reducible] def vexCoreMooreOut {var fn}
    (cpuSt : QExpr var fn CpuAclkState) (godmode : QExpr var fn .bool) :
    QEExpr var fn VexCoreMooreOut :=
  (quartz|
    let c := $cpuSt
    { satpAsid    := c.csrTrap.file.satp.asid
    , effPriv     := if $godmode then PrivMode.machine else c.csrTrap.file.privilege
    , inWfi       := c.stages.ex.valid && (c.stages.ex.ctrl.mem.wb.envCtrl == EnvCtrl.wfi)
    , ibusArValid := c.icache.loader.valid && !c.icache.loader.cmdSent : VexCoreMooreOut })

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

/-- Pack lean `DebugCoreTapIn` (`fetch`, `pipe`, precomputed 32-bit `wbFinal`) for
  `stepDebugAclk`. -/
@[reducible] def mkCpuDbgTap {var fn}
    (ft : QExpr var fn Fetch.FetchState) (decSt : QExpr var fn Fetch.DecompState)
    (stages : QExpr var fn StageRegs.PipeStagesState)
    (icRes : QExpr var fn ICache.ICacheLookupOut) (wbFinal : QExpr var fn (.bits 32)) :
    QEExpr var fn Debug.DebugCoreTapIn :=
  (quartz|
    let f := $ft; let ds := $decSt; let st := $stages; let ic := $icRes
    let ex := st.ex; let mem := st.mem; let wb := st.wb
    { fetch := { decompBufValid := ds.bufValid, decompThrow2b := ds.throw2Reg
               , ibusM2sPay1 := f.s2Pc[1], ibusM2sValid := f.s2Valid
               , icacheMiss := ic.decodeCacheMiss, icacheData1716 := ic.decodeData[17:16]
               , icacheError := ic.decodeError, icacheMmuExc := ic.decodeMmuException
               , icacheMmuRefill := ic.decodeMmuRefilling : Debug.DebugFetchStatus }
    , pipe := { execEbreak := ex.ctrl.doEbreak, execPc := ex.pc, execValid := ex.valid
              , wbValid := wb.valid, memValid := mem.valid
              , ibusSt1Valid := f.s1InValid : Debug.DebugPipeCtrlIn }
    , wbFinal := $wbFinal : Debug.DebugCoreTapIn })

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
    let dcExecReq := $Lsu.mkDcExecReq(ex.ctrl.mem.wb.memWr, ex.ctrl.mem.wb.memLrsc,
                       ex.ctrl.memAmo, fdp, ex.inst)
    { rst := $rst, state := $dc, wbComb := ($dcComb).internal
    , exec := { isValid := (ex.valid && ex.ctrl.mem.wb.memEn) || $ptwDbusShare
              , addrLo12 := ($dcExecAddr)[11:0]
              , req := dcExecReq : DataCache.DCacheExecIn }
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

/-- Wave-4 next-state + taped-out pin assembly for `stepCpuAclk`.
Factored as `@[reducible, noinline]` so the PHOAS `QEExpr` AST of `stepCpuAclk` is
100% definitionally unchanged while LCNF compiles Wave 4 with bounded closure depth. -/
@[reducible, noinline] def stepCpuWave4 {var fn}
    (fetchNextFn     : fn (.pair Fetch.FetchState Fetch.FetchModIn)
                         (.pair Fetch.FetchState Fetch.FetchState))
    (decompNextFn    : fn (.pair Fetch.DecompState Fetch.DecompModIn)
                         (.pair Fetch.DecompState Fetch.DecompState))
    (stageRegsNextFn : fn (.pair StageRegs.PipeStagesState StageRegs.StageRegsStepIn)
                         (.pair StageRegs.PipeStagesState StageRegs.PipeStagesState))
    (regFileNextFn   : fn (.pair RegFile.RegFileState RegFile.RegFileNextIn)
                         (.pair RegFile.RegFileState RegFile.WbBypassBuf))
    (mulDivNextFn    : fn (.pair MulDiv.MulDivState.qtype MulDiv.MulDivIn.qtype)
                         (.pair MulDiv.MulDivState.qtype MulDiv.MulDivOut.qtype))
    (aesZknNextFn    : fn (.pair AesZkn.AesZknState.qtype AesZkn.AesZknIn.qtype)
                         (.pair AesZkn.AesZknState.qtype AesZkn.AesZknOut.qtype))
    (csrNextFn       : fn CsrTrap.CsrTrapNextIn CsrTrap.CsrTrapState)
    (mmuNextFn       : fn (.pair .bool
                             (.pair Mmu.MmuState.qtype
                               (.pair Mmu.MmuLookupOut.qtype Mmu.MmuLateIn.qtype)))
                         Mmu.MmuState.qtype)
    (icNextFn        : fn ICache.ICacheNextModIn ICache.ICacheNextOut)
    (dcNextFn        : fn DataCache.DCacheNextIn DataCache.DCacheNextOut)
    (axiNextFn       : fn (.pair .bool (.pair DbusAxi.DbusAxiState DbusAxi.DbusAxiIn))
                         DbusAxi.DbusAxiState)
    (inp : QExpr var fn CpuAclkIn) (rst : QExpr var fn .bool)
    (ft : QExpr var fn Fetch.FetchState) (decSt : QExpr var fn Fetch.DecompState)
    (stages : QExpr var fn StageRegs.PipeStagesState)
    (ex : QExpr var fn StageRegs.ExStage) (mem : QExpr var fn StageRegs.MemStage)
    (wb : QExpr var fn StageRegs.WbStage) (ptwSh : QExpr var fn StageRegs.PtwDbusShare)
    (rf : QExpr var fn RegFile.RegFileState) (md : QExpr var fn MulDiv.MulDivState.qtype)
    (aes : QExpr var fn AesZkn.AesZknState.qtype) (csr : QExpr var fn CsrTrap.CsrTrapState)
    (mmu : QExpr var fn Mmu.MmuState.qtype) (ic : QExpr var fn ICache.ICacheState)
    (dc : QExpr var fn DataCache.DataCacheState) (axi : QExpr var fn DbusAxi.DbusAxiState)
    (dbgM : QExpr var fn Debug.DebugAclkMooreOut) (dbgCtrl : QExpr var fn DebugCoreCtrl)
    (axiOut : QExpr var fn DbusAxi.DbusAxiOut) (dcWbValid : QExpr var fn .bool)
    (dcComb : QExpr var fn DataCache.DCacheWbCombOut)
    (dcCpu : QExpr var fn DataCache.DCacheCpuOut) (dcMem : QExpr var fn DataCache.DCacheMemCmdOut)
    (dbgCtrlTypes : QExpr var fn DebugCoreCtrl)
    (csrEarly : QExpr var fn CsrTrap.CsrTrapEarlyOut)
    (mmuRes : QExpr var fn Mmu.MmuLookupOut.qtype) (dtlbOut : QExpr var fn Mmu.DtlbOut.qtype)
    (icMmu : QExpr var fn ICache.ICacheMmuLatch) (icRes : QExpr var fn ICache.ICacheLookupOut)
    (ibusCls : QExpr var fn Fetch.IbusRspOut) (stitch : QExpr var fn Fetch.RvcStitchOut)
    (dec : QExpr var fn Decode.Rv32Decoded) (icFlush icPrefetchHalt : QExpr var fn .bool)
    (srcOut : QExpr var fn AluBranchShift.SrcOut.qtype)
    (exAluOut : QExpr var fn (.bits 32)) (exBrOut : QExpr var fn AluBranchShift.BranchOut.qtype)
    (exShift1 exStoreData : QExpr var fn (.bits 32))
    (csrRmw : QExpr var fn CsrTrap.CsrRmwOut) (memRfComb : QExpr var fn (.bits 32))
    (wbStageOut : QExpr var fn RegFile.WbStageOut)
    (wbCommit : QExpr var fn PipeArb.WbCommit)
    (rs1Res rs2Res : QExpr var fn RegFile.ResolveOperandOut)
    (csrJumpValid exDbgBreakFire branchJumpValid csrWriteSatp decFlushNext wbExcValid :
      QExpr var fn .bool)
    (arbOut : QExpr var fn PipeArb.FourStageArbOut)
    (jumpOut : QExpr var fn PipeArb.JumpArbOut) (pcSel : QExpr var fn (.bits 32))
    (ibusFlush fetcherHalt mmuIbusBusy s1OutRdy s1InRdy pipeNoExcPending forceDp
      ptwDbusShare mmuDbusRspClear : QExpr var fn .bool) :
    QEExpr var fn CpuAclkStepOut :=
  (quartz|
    -- WAVE 4: Pure Per-Unit Next-State Updates (explicit top-level `rst`)
    -- 4A. Fetch (`68` FF) & Decomp (`52` FF)
    let fetchRes := $fetchNextFn($ft, {
      rst := $rst, resetVec := ($inp).externalResetVector,
      step := { icPrefetchHalt := $icPrefetchHalt, throw2Reg := ($decSt).throw2Reg,
                decIsStuck := ($arbOut).dec.isStuck, decFlushNext := $decFlushNext,
                nextThrow2 := ($stitch).nextThrow2, s2Halt := ($ibusCls).s2Halt,
                mmuIbusBusy := $mmuIbusBusy, fetcherHalt := $fetcherHalt,
                ibusFlush := $ibusFlush, redoFetch := ($ibusCls).redoFetch,
                jumpValid := ($jumpOut).valid, jumpPc := ($jumpOut).pc } })
    let decompRes := $decompNextFn($decSt, {
      rst := $rst, resetVec := ($inp).externalResetVector,
      step := { icData := ($icRes).decodeData, decIsStuck := ($arbOut).dec.isStuck,
                decRemoveIt := ($arbOut).dec.removeIt, decFlushNext := $decFlushNext,
                decIsFiring := ($arbOut).dec.isFiring, jumpValid := ($jumpOut).valid,
                jumpPc := ($jumpOut).pc, decompInValid := ($ibusCls).decompInValid,
                decompOutValid := ($stitch).decompOutValid, throw2 := ($stitch).throw2,
                bufFill := ($stitch).bufFill, nextThrow2 := ($stitch).nextThrow2,
                injectedDecode := ($stitch).injectedDecode,
                decodeIsRvc := ($stitch).decodeIsRvc } })
    -- 4B. StageRegs (`508` FF: `ExStage` 169 + `MemStage` 221 + `WbStage` 116 + `PtwDbusShare`)
    let bpHit := $Debug.anyBpHit(($dbgM).breakpoints, ($decSt).decodePc)
    let decDoEbreak :=
      !($dbgCtrl).haltIt && ((($dec).ctrl.envCtrl == EnvCtrl.ebreak) ||
        bpHit) && ($dbgCtrl).debugUsed && !($dbgCtrl).disableEbreak
    let decExCtrl := $mkDecExCtrl(($dec).ctrl, decDoEbreak)
    let stagesRes := $stageRegsNextFn($stages, {
      rst := $rst,
      arb := { decValid := ($stitch).decodeIsValid, decMoving := ($arbOut).dec.isMoving,
               exStuck := ($arbOut).ex.isStuck, exMoving := ($arbOut).ex.isMoving,
               exRemoveIt := ($arbOut).ex.removeIt, memStuck := ($arbOut).mem.isStuck,
               memMoving := ($arbOut).mem.isMoving, memRemoveIt := ($arbOut).mem.removeIt,
               wbStuck := ($arbOut).wb.isStuck, wbRemoveIt := ($arbOut).wb.removeIt,
               wbExcValid := $wbExcValid },
      dp  := { decodePc := ($decSt).decodePc, decodeInst := ($stitch).decodeInst,
               decodeIsRvc := ($stitch).decodeIsRvc, decodeCtrl := decExCtrl,
               decodeRs1 := ($rs1Res).value, decodeRs2 := ($rs2Res).value,
               exAluOut := $exAluOut, exBranchDo := ($exBrOut).branchDo,
               exBranchCalcHi31 := ($exBrOut).targetPcHi, exShiftRight := $exShift1,
               exStoreData := $exStoreData, memRfWriteData := $memRfComb,
               forceDp := $forceDp, ptwAddr := ($mmuRes).ptwCmdAddr ++ 0#2,
               dcExecRefilling := ($dcCpu).execRefilling, mmuDbusRspClear := $mmuDbusRspClear } })
    -- 4C. RegFile (`1,063` FF = `bootX0Clr` 1 + `wbBuf` 38 + `regFile` 1,024)
    let rfRes := $regFileNextFn($rf, {
      rst := $rst, wbRd := ($wb).inst.rd, wbFinal := ($wbStageOut).wbFinal,
      wbFire := ($wbStageOut).wbFire })
    -- 4D. MulDiv (`352` FF) & AesZkn (`64` FF)
    let mdRes := $mulDivNextFn($md, {
      div := { rst := $rst, wbStuck := ($arbOut).wb.isStuck, memValid := ($mem).valid,
               memIsDiv := ($mem).ctrl.isDiv, memInst13 := ($mem).inst.funct3[1],
               exIsDiv := ($ex).ctrl.mem.isDiv, exInst13 := ($ex).inst[13],
               exRs1Signed := ($ex).ctrl.isRs1Signed, exRs2Signed := ($ex).ctrl.isRs2Signed,
               exRs1 := ($ex).rs1, exRs2 := ($ex).rs2 },
      memStuck := ($arbOut).mem.isStuck,
      exMulOp := ($ex).inst[13:12], wbMulOp := ($wb).inst.funct3[1:0] })
    let aesRes := $aesZknNextFn($aes, {
      exOp := $AesZkn.aesOpOfEx(($ex).inst), exBs := $AesZkn.aesBsOfEx(($ex).inst),
      exRs2 := ($ex).rs2,
      memOp := $AesZkn.aesOpOfMem(($mem).inst.opLo2), memBs := ($mem).inst.hi2,
      memRs1 := ($mem).rs1, wbStuck := ($arbOut).wb.isStuck })
    -- 4E. CsrTrap (`709` FF = `CsrFile` 590 + `CsrMicro` 119)
    let decFlushedForCsr := ($arbOut).dec.isFlushed
    let csrNextIn := $mkCsrNextIn($rst, $csr, $csrEarly, $csrRmw, $ft, $stages, $arbOut,
      $stitch, $dec, $icRes, $dcCpu, $dbgCtrlTypes, ($inp).extIrq,
      $branchJumpValid, $exDbgBreakFire)
    let csrNext := $csrNextFn(csrNextIn)
    -- 4F. Sv32 MMU (`831` FF = `itlb` 379 + `dtlb` 379 + `ptw` 73)
    let dcWordLd  := $Lsu.lsuLoadFormatBody(($dcCpu).wbData, ($wb).rfData[1:0], 2#3)
    let dcRspData := $Lsu.lsuScResult(($wb).ctrl.memWr, ($wb).ctrl.memLrsc,
                       ($dcCpu).wbExclusiveOk, dcWordLd)
    let ptwPte : Mmu.Sv32PteLite :=
      { ppn1 := dcRspData[29:20], ppn0 := dcRspData[19:10]
      , u := dcRspData[4], x := dcRspData[3], w := dcRspData[2], r := dcRspData[1],
        v := dcRspData[0] }
    let ptwRspFromDc : Mmu.PtwRsp :=
      { valid := ($ptwSh).wb && !($dcCpu).wbIsWrite && !(($dcCpu).wbHaltIt && !($dcCpu).redo)
      , error := ($dcCpu).wbAccessError || ($dcCpu).wbUnalignedAccess
      , redo  := ($dcCpu).redo
      , pte   := ptwPte }
    let mmuFlushAll :=
      (($ex).ctrl.isSfenceVma2 && ($ex).valid && !($arbOut).ex.isStuck && !($arbOut).ex.removeIt) ||
                       ($csrWriteSatp && !($arbOut).ex.isStuck)
    let mmuNext := $mmuNextFn($rst, ($mmu, ($mmuRes, {
      flushAll := mmuFlushAll, contextSwitching := $csrJumpValid,
      pipeNoExcPending := $pipeNoExcPending, execNotStuck := !($arbOut).ex.isStuck,
      execValid := ($ex).valid, memValid := ($mem).valid, memEnable := ($mem).ctrl.wb.memEn,
      lastStageValid := ($wb).valid, dcacheExecRefill := ($dcCpu).execRefilling,
      ibusValid := ($ft).s1InValid, ibusVaHi := ($ft).pcReg[31:12],
      dbusVaHi := ($mem).rfData[31:12],
      dBusRsp := ptwRspFromDc })))
    -- 4G. ICache (`114` FF + 4 bank cmds + 4 tag cmds)
    let icFillValid :=
      ($ft).s2Valid && ($icRes).decodeCacheMiss && !($icRes).decodeMmuRefilling &&
        !($icRes).decodeMmuException
    let icNext := $icNextFn({
      rst := $rst, state := $ic, hit := ($icRes).hit, mmu := $icMmu,
      ctrl := { flush := $icFlush, prefetchPc := ($pcSel)[31:1] ++ false,
                fetchValid := ($ft).s1InValid, fetchStuck := !$s1InRdy, decodeStuck := !$s1OutRdy,
                fillValid := icFillValid,
                memCmdReady := ($inp).ibusRsp.cmdReady, memRspValid := ($inp).ibusRsp.rspValid,
                memRspData := ($inp).ibusRsp.rspData,
                memRspError := ($inp).ibusRsp.rspResp != Soc.AxiTypes.AxiResp.okay } })
    -- 4H. DataCache (`264` FF + 4 data cmds + 4 tag cmds)
    let dcExecAddr :=
      $(QExpr.ite forceDp (quartz| ($mmuRes).ptwCmdAddr ++ 0#2) (quartz| ($srcOut).addSub))
    let dcNextIn := $mkDcNextIn($rst, $dc, $dcComb, $stages, $arbOut, $wbCommit,
      $axiOut, $dtlbOut, ($inp).sramRd.dcache, dcExecAddr, $forceDp, $ptwDbusShare, $dcWbValid)
    let dcNext := $dcNextFn(dcNextIn)
    -- 4I. DBus AXI4 Master Bridge (`188` FF)
    let axiNext := $axiNextFn($rst, ($axi, {
      cmdValid := ($dcMem).cmdValid,
      cmdPayload := { wr := ($dcMem).cmdWr, address := ($dcMem).cmdAddr, data := ($dcMem).cmdData,
                      mask := ($dcMem).cmdMask, size := ($dcMem).cmdSize,
                      last := ($dcMem).cmdLast },
      awReady := ($inp).dbusAxi.awReady, wReady := ($inp).dbusAxi.wReady,
      bValid := ($inp).dbusAxi.b.valid, arReady := ($inp).dbusAxi.arReady,
      rValid := ($inp).dbusAxi.r.valid, rResp := ($inp).dbusAxi.r.resp,
      rData := ($inp).dbusAxi.r.data }))
    -- 4J. Assemble `CpuAclkState` (`4,213` FF), taped-out `VexCoreOut`, and `DebugCoreTapIn`
    let cpuNext : CpuAclkState :=
      { fetch := fetchRes.1, decomp := decompRes.1, stages := stagesRes.1, regFile := rfRes.1
      , mulDiv := mdRes.1, aesZkn := aesRes.1, csrTrap := csrNext, mmu := mmuNext
      , icache := icNext.1, dcache := dcNext.state, dbusAxi := axiNext }
    let coreOut : VexCoreOut :=
      { satpAsid    := ($csr).file.satp.asid
      , privilege   := ($csrEarly).effPriv
      , inWfi       := ($csrEarly).inWfi
      , dbgResetOut := ($dbgM).debugResetOut
      , jtagTdo     := ($inp).jtagTdo
      , ibusCmd     := { cmdValid := ($icRes).memCmdValid, cmdAddr := ($icRes).memCmdAddr,
                         cmdSize := ($icRes).memCmdSize }
      , dbusAxi     := $axiOut
      , sramCmd     := { icacheBanks := icNext.2.1, icacheTags := icNext.2.2,
                         dcache := dcNext.sram } }
    let dbgTap := $mkCpuDbgTap($ft, $decSt, $stages, $icRes, ($wbStageOut).wbFinal)
    { cpuNext := cpuNext, coreOut := coreOut, dbgTap := dbgTap,
      decIsStuck := ($arbOut).dec.isStuck, decIsFiring := ($arbOut).dec.isFiring })

/-- Wave-3 central arbitration, hazard resolution, commit, jump-arb, and handshake evaluation for
`stepCpuAclk`, tail-calling `stepCpuWave4`. Factored as `@[reducible, noinline]` so `stepCpuAclk`
is 100% definitionally unchanged while LCNF compiles each wave with bounded closure depth. -/
@[reducible, noinline] def stepCpuWave3 {var fn}
    (wbCommitFn      : fn PipeArb.WbCommitIn PipeArb.WbCommit)
    (resolveOpFn     : fn RegFile.ResolveOperandIn RegFile.ResolveOperandOut)
    (fourStageArbFn  : fn PipeArb.FourStageArbIn PipeArb.FourStageArbOut)
    (jumpArbFn       : fn PipeArb.JumpArbIn PipeArb.JumpArbOut)
    (nextPcFn        : fn Fetch.NextPcIn (.bits 32))
    (fetchNextFn     : fn (.pair Fetch.FetchState Fetch.FetchModIn)
                         (.pair Fetch.FetchState Fetch.FetchState))
    (decompNextFn    : fn (.pair Fetch.DecompState Fetch.DecompModIn)
                         (.pair Fetch.DecompState Fetch.DecompState))
    (stageRegsNextFn : fn (.pair StageRegs.PipeStagesState StageRegs.StageRegsStepIn)
                         (.pair StageRegs.PipeStagesState StageRegs.PipeStagesState))
    (regFileNextFn   : fn (.pair RegFile.RegFileState RegFile.RegFileNextIn)
                         (.pair RegFile.RegFileState RegFile.WbBypassBuf))
    (mulDivNextFn    : fn (.pair MulDiv.MulDivState.qtype MulDiv.MulDivIn.qtype)
                         (.pair MulDiv.MulDivState.qtype MulDiv.MulDivOut.qtype))
    (aesZknNextFn    : fn (.pair AesZkn.AesZknState.qtype AesZkn.AesZknIn.qtype)
                         (.pair AesZkn.AesZknState.qtype AesZkn.AesZknOut.qtype))
    (csrNextFn       : fn CsrTrap.CsrTrapNextIn CsrTrap.CsrTrapState)
    (mmuNextFn       : fn (.pair .bool
                             (.pair Mmu.MmuState.qtype
                               (.pair Mmu.MmuLookupOut.qtype Mmu.MmuLateIn.qtype)))
                         Mmu.MmuState.qtype)
    (icNextFn        : fn ICache.ICacheNextModIn ICache.ICacheNextOut)
    (dcNextFn        : fn DataCache.DCacheNextIn DataCache.DCacheNextOut)
    (axiNextFn       : fn (.pair .bool (.pair DbusAxi.DbusAxiState DbusAxi.DbusAxiIn))
                         DbusAxi.DbusAxiState)
    (inp : QExpr var fn CpuAclkIn) (rst : QExpr var fn .bool)
    (ft : QExpr var fn Fetch.FetchState) (decSt : QExpr var fn Fetch.DecompState)
    (stages : QExpr var fn StageRegs.PipeStagesState)
    (ex : QExpr var fn StageRegs.ExStage) (mem : QExpr var fn StageRegs.MemStage)
    (wb : QExpr var fn StageRegs.WbStage) (ptwSh : QExpr var fn StageRegs.PtwDbusShare)
    (rf : QExpr var fn RegFile.RegFileState) (md : QExpr var fn MulDiv.MulDivState.qtype)
    (aes : QExpr var fn AesZkn.AesZknState.qtype) (csr : QExpr var fn CsrTrap.CsrTrapState)
    (mmu : QExpr var fn Mmu.MmuState.qtype) (ic : QExpr var fn ICache.ICacheState)
    (dc : QExpr var fn DataCache.DataCacheState) (axi : QExpr var fn DbusAxi.DbusAxiState)
    (dbgM : QExpr var fn Debug.DebugAclkMooreOut) (dbgCtrl : QExpr var fn DebugCoreCtrl)
    (dbgInj : QExpr var fn Debug.DebugInjectState)
    (axiOut : QExpr var fn DbusAxi.DbusAxiOut) (dcWbValid : QExpr var fn .bool)
    (dcComb : QExpr var fn DataCache.DCacheWbCombOut)
    (dcCpu : QExpr var fn DataCache.DCacheCpuOut) (dcMem : QExpr var fn DataCache.DCacheMemCmdOut)
    (dbgCtrlTypes : QExpr var fn DebugCoreCtrl)
    (csrEarly : QExpr var fn CsrTrap.CsrTrapEarlyOut)
    (mmuRes : QExpr var fn Mmu.MmuLookupOut.qtype) (dtlbOut : QExpr var fn Mmu.DtlbOut.qtype)
    (icMmu : QExpr var fn ICache.ICacheMmuLatch) (icRes : QExpr var fn ICache.ICacheLookupOut)
    (ibusCls : QExpr var fn Fetch.IbusRspOut) (stitch : QExpr var fn Fetch.RvcStitchOut)
    (dec : QExpr var fn Decode.Rv32Decoded) (icFlush icPrefetchHalt : QExpr var fn .bool)
    (srcOut : QExpr var fn AluBranchShift.SrcOut.qtype)
    (exAluOut : QExpr var fn (.bits 32)) (exBrOut : QExpr var fn AluBranchShift.BranchOut.qtype)
    (exShift1 exStoreData : QExpr var fn (.bits 32))
    (csrRmw : QExpr var fn CsrTrap.CsrRmwOut) (memRfComb : QExpr var fn (.bits 32))
    (wbStageOut : QExpr var fn RegFile.WbStageOut) :
    QEExpr var fn CpuAclkStepOut :=
  (quartz|
    -- WAVE 3: Central Arbitration, Hazard Resolution, Commit & Jump Arb
    -- 3A. WriteBack commit classifier & operand resolution (Decode hazard + bypass)
    let wbCommit := $wbCommitFn({
      wbValid := ($wb).valid, wbMemEn := ($wb).ctrl.memEn, wbDbusSharing := ($ptwSh).wb,
      wbRfWe := ($wb).ctrl.rfWe, wbEnvCtrl := ($wb).ctrl.envCtrl,
      dcRedo := ($dcCpu).redo, dcWbHalt := ($dcCpu).wbHaltIt,
      dcWbAccErr := ($dcCpu).wbAccessError, dcWbMmuExc := ($dcCpu).wbMmuException,
      dcWbUnalign := ($dcCpu).wbUnalignedAccess })
    let exTap : RegFile.BypassTap :=
      { valid := ($ex).valid, rfWr := ($ex).ctrl.mem.wb.rfWe, bypassable := ($ex).ctrl.bypEx
      , rd := ($ex).inst[11:7], data := $exAluOut }
    let memTap : RegFile.BypassTap :=
      { valid := ($mem).valid, rfWr := ($mem).ctrl.wb.rfWe, bypassable := ($mem).ctrl.bypMem
      , rd := ($mem).inst.rd, data := $memRfComb }
    let wbTap : RegFile.WbTap :=
      { valid := ($wb).valid, rfWr := ($wb).ctrl.rfWe, rd := ($wb).inst.rd,
        data := ($wbStageOut).wbFinal }
    let rs1Res := $resolveOpFn({
      state := $rf, rsUse := ($dec).rs1Use, rsAddr := ($stitch).decodeInst[19:15],
      ex := exTap, mem := memTap, wb := wbTap })
    let rs2Res := $resolveOpFn({
      state := $rf, rsUse := ($dec).rs2Use, rsAddr := ($stitch).decodeInst[24:20],
      ex := exTap, mem := memTap, wb := wbTap })
    -- 3B. Plugin arbitration requests → `fourStageArb`
    let effPriv         := ($csrEarly).effPriv
    let allowInterrupts := !(($dbgCtrl).haltIt || ($dbgCtrl).stepIt)
    let wt              := ($csrEarly).wbTrap
    let csrJumpValid    := wt.anyTrap || wt.wbIsXret
    let exDbgBreakFire  := ($ex).valid && ($ex).ctrl.doEbreak && !($mem).valid && !($wb).valid
    let branchJumpValid := ($mem).valid && ($mem).branchDo
    let oh              := ($csr).micro.csrDecOh
    let privTooLow      := effPriv < ($ex).inst[29:28]
    let csrSelfExc      := ($ex).valid && (
      (($ex).ctrl.mem.isCsr && (privTooLow || !($CsrTrap.csrAnyRwHit(oh) ||
        ($CsrTrap.csrAnyRoHit(oh) && ($ex).ctrl.csrRdOp)))) ||
      ((($ex).ctrl.mem.wb.envCtrl == EnvCtrl.xret) && privTooLow) ||
      (($ex).ctrl.mem.wb.envCtrl == EnvCtrl.ecall) ||
      ((($ex).ctrl.mem.wb.envCtrl == EnvCtrl.ebreak) && !(($dbgCtrl).debugUsed &&
        !($dbgCtrl).disableEbreak)))
    let csrWriteSatp    :=
      $CsrTrap.csel(oh, CsrTrap.CsrId.satp) && ($ex).valid && ($ex).ctrl.mem.isCsr &&
        ($ex).ctrl.csrWrOp && !privTooLow
    let reschedNxt      := (($ex).valid && ($ex).ctrl.isSfenceVma) || csrWriteSatp
    let mmuBusy         := ($mmu).ptw.state != 0#3
    let predJumpVal     := ($stitch).decodeIsValid && ($dec).ctrl.predBranched
    let anyDecExc       := (($stitch).decodeIsValid && !($dec).legal) || ($ibusCls).ibusExc
    let decFlushNext    := predJumpVal || anyDecExc
    let wbExcValid      := !wbCommit.redo && (($csr).micro.excPipe.excValids[3] || wbCommit.busExc)
    let exSelfStuck     := ($dcCpu).execHaltIt || (($ex).valid && (
      ($dcCpu).execRefilling || ($ex).ctrl.doEbreak ||
      (($ex).ctrl.memMgmt && !($dcCpu).flushReady) ||
      ((($ex).ctrl.mem.wb.envCtrl == EnvCtrl.wfi) && !($csr).micro.wfiWake) ||
      ((($ex).ctrl.mem.isCsr || ($ex).ctrl.isSfenceVma) && (($mem).valid || ($wb).valid))))
    let decSelfStuck    :=
      (mmuBusy && ($mmu).ptw.portSortedOh[1] && ($stitch).decodeIsValid && ($dec).ctrl.memEn) ||
                           (($dbgInj).injectFsm == 2#3) || ($mmuRes).ptwCmdValid ||
                           (($stitch).decodeIsValid && (rs1Res.hazard || rs2Res.hazard)) ||
                           reschedNxt ||
                             (($csr).micro.pendingIrq.valid && allowInterrupts &&
                               ($stitch).decodeIsValid) ||
                           wbCommit.isXret ||
                             (($mem).valid && (($mem).ctrl.wb.envCtrl == EnvCtrl.xret)) ||
                           (($ex).valid && (($ex).ctrl.mem.wb.envCtrl == EnvCtrl.xret))
    let arbOut := $fourStageArbFn({
      rst := $rst,
      dec := { isValid := ($stitch).decodeIsValid, haltItself := decSelfStuck,
               haltByOther := false, flushIt := ($dbgInj).stepInhibit,
               flushNext := decFlushNext, selfRemove := anyDecExc },
      ex  := { isValid := ($ex).valid, haltItself := exSelfStuck, haltByOther := false,
               flushIt := exDbgBreakFire, flushNext := reschedNxt || csrSelfExc,
               selfRemove := csrSelfExc },
      mem := { isValid := ($mem).valid,
               haltItself := ($mem).valid && ($mem).ctrl.isDiv && !($md).div.divDone,
               haltByOther := false, flushIt := false, flushNext := branchJumpValid,
               selfRemove := false },
      wb  := { isValid := ($wb).valid, haltItself := wbCommit.stuck, haltByOther := false,
               flushIt := false, flushNext := wbCommit.redo || wbCommit.busExc || csrJumpValid,
               selfRemove := wbCommit.redo || wbCommit.busExc } })
    -- 3C. 5-Way Jump Priority Arbiter (`wbRedo > csrTrap > memBranch > exResched > decPredict`)
    -- & `nextPc`
    let medHitJump := $CsrTrap.medelegHit(($csr).file.medeleg, ($csr).micro.excPipe.excCode)
    let tgtPrivIsS :=
      $(QExpr.ite (quartz| ($csr).micro.excPipe.hadException)
        (quartz| !effPriv[1] && medHitJump)
        (quartz| !($csr).micro.pendingIrq.targetPrivM))
    let csrJumpPc  :=
      $(QExpr.ite (quartz| wt.mretRaw) (quartz| ($csr).file.mTrap.epc)
        (QExpr.ite (quartz| wt.sretRaw) (quartz| ($csr).file.sTrap.epc)
          (quartz| (if tgtPrivIsS
            then ($csr).file.sTrap.tvecBase else ($csr).file.mTrap.tvecBase) ++ 0#2)))
    let dInstHi    := ($stitch).decodeInst[31:7]
    let predImmJ   := sext(32,
      dInstHi[24] ++ dInstHi[12:5] ++ dInstHi[13] ++ dInstHi[23:14] ++ 0#1)
    let predImmB   := sext(32,
      dInstHi[24] ++ dInstHi[0] ++ dInstHi[23:18] ++ dInstHi[4:1] ++ 0#1)
    let predJumpPc :=
      ($decSt).decodePc + (if ($dec).ctrl.branchCtrl == BranchCtrl.jal then predImmJ else predImmB)
    let jumpOut := $jumpArbFn({
      wbRedo     := { valid := wbCommit.redo, pc := ($wb).pc },
      csrTrap    := { valid := csrJumpValid, pc := csrJumpPc },
      memBranch  := { valid := branchJumpValid, pc := ($mem).branchCalcHi31 ++ 0#1 },
      exResched  := { valid := reschedNxt, pc := ($decSt).decodePc },
      decPredict := { valid := predJumpVal, pc := predJumpPc } })
    let pcSel := $nextPcFn({
      pcReg := ($ft).pcReg, inc := ($ft).inc, s2Pc := ($ft).s2Pc, throw2Reg := ($decSt).throw2Reg,
      redoFetch := ($ibusCls).redoFetch, jumpValid := jumpOut.valid, jumpPc := jumpOut.pc })
    -- 3D. Shared Fetch/MMU/Cache control handshakes
    let wbFlushNext := wbCommit.redo || wbCommit.busExc || csrJumpValid
    let anyExcVal   := wbExcValid || (!wbFlushNext && ($csr).micro.excPipe.excValids[2]) ||
                       (!arbOut.ex.isFlushed && (($csr).micro.excPipe.excValids[1] ||
                         csrSelfExc)) ||
                       (!arbOut.dec.isFlushed && (($csr).micro.excPipe.excValids[0] || anyDecExc))
    let ibusFlush   :=
      arbOut.dec.removeIt || (decFlushNext && !arbOut.dec.isStuck) || ($ibusCls).redoFetch
    let fetcherHalt := anyExcVal || csrJumpValid || exDbgBreakFire || ($dbgCtrl).haltIt ||
                       (($dbgCtrl).stepIt && (($ft).s1InValid || ($ft).s2Valid))
    let mmuIbusBusy := mmuBusy && ($mmu).ptw.portSortedOh[0]
    let s1OutRdy    :=
      !arbOut.dec.isStuck && ((!($ft).s2Valid) || decFlushNext ||
        !($stitch).nextThrow2) && !($ibusCls).s2Halt
    let s1InRdy     := s1OutRdy && !mmuIbusBusy
    let pipeNoExcPending :=
      !(($csr).micro.excPipe.excValids[3] || ($csr).micro.excPipe.excValids[2] ||
        ($csr).micro.excPipe.excValids[1])
    let forceDp     :=
      ($mmuRes).ptwCmdValid && !($ex).valid && !($mem).valid && !($wb).valid && pipeNoExcPending
    let ptwDbusShare := !($dcCpu).execRefilling && forceDp
    let mmuDbusRspClear :=
      ($ptwSh).wb && !($dcCpu).wbIsWrite && (($dcCpu).redo || !($dcCpu).wbHaltIt)
    -- WAVE 4: Pure Per-Unit Next-State Updates (explicit top-level `rst`)
    $stepCpuWave4(
      $fetchNextFn, $decompNextFn, $stageRegsNextFn, $regFileNextFn, $mulDivNextFn, $aesZknNextFn,
      $csrNextFn, $mmuNextFn, $icNextFn, $dcNextFn, $axiNextFn,
      $inp, $rst, $ft, $decSt, $stages, $ex, $mem, $wb, $ptwSh, $rf, $md, $aes, $csr, $mmu, $ic,
      $dc, $axi, $dbgM, $dbgCtrl, $axiOut, $dcWbValid, $dcComb, $dcCpu, $dcMem, $dbgCtrlTypes,
      $csrEarly, $mmuRes, $dtlbOut, $icMmu, $icRes, $ibusCls, $stitch, $dec, $icFlush,
      $icPrefetchHalt, $srcOut, $exAluOut, $exBrOut, $exShift1, $exStoreData, $csrRmw, $memRfComb,
      $wbStageOut, wbCommit, rs1Res, rs2Res,
      csrJumpValid, exDbgBreakFire, branchJumpValid, csrWriteSatp, decFlushNext, wbExcValid,
      arbOut, jumpOut, pcSel,
      ibusFlush, fetcherHalt, mmuIbusBusy, s1OutRdy, s1InRdy, pipeNoExcPending, forceDp,
      ptwDbusShare, mmuDbusRspClear))

/-- Pure 4-wave acyclic `aclk↑` CPU core step (`4,213` FF, single-clock ISA verification target). -/
def stepCpuAclk : QCombModule (.pair CpuAclkState CpuAclkIn) CpuAclkStepOut where
  name := "stepCpuAclk"
  body := fun _ _ =>
    (quartz|
      use axiFullOutFn   := DbusAxi.dbusAxiFullOut
      use csrEarlyFn     := CsrTrap.csrTrapEarlyMod
      use mmuLookupFn    := Mmu.mmuLookup
      use icLookupFn     := ICache.icacheLookupFn
      use rvcDecompFn    := Decode.rvcDecomp
      use rv32DecFn      := Decode.rv32Decode
      use dcWbCombFn     := DataCache.dcacheWbCombMod
      use srcPluginFn    := AluBranchShift.srcPluginFn
      use intAluFn       := AluBranchShift.intAluFn
      use branchUnitFn   := AluBranchShift.branchUnitFn
      use shift1Fn       := AluBranchShift.shiftStage1Fn
      use memResMuxFn    := AluBranchShift.memResultMuxFn
      use storeAlignFn   := Lsu.lsuStoreAlignMod
      use wbStageCombFn  := RegFile.wbStageCombFn
      use csrRmwFn       := CsrTrap.csrRmwMod
      use wbCommitFn     := PipeArb.wbCommitEval
      use resolveOpFn    := RegFile.resolveOperand
      use fourStageArbFn := PipeArb.fourStageArb
      use jumpArbFn      := PipeArb.jumpArb
      use nextPcFn       := Fetch.nextPcFn
      use fetchNextFn    := Fetch.qFetchStep
      use decompNextFn   := Fetch.qDecompStep
      use stageRegsNextFn := StageRegs.qStageRegsStep
      use regFileNextFn  := RegFile.qRegFileNext
      use mulDivNextFn   := MulDiv.qMulDiv
      use aesZknNextFn   := AesZkn.qAesZkn
      use csrNextFn      := CsrTrap.csrTrapNextMod
      use mmuNextFn      := Mmu.mmuNext
      use icNextFn       := ICache.icacheNextFn
      use dcNextFn       := DataCache.dcacheNextMod
      use axiNextFn      := DbusAxi.dbusAxiNext
      fn stepCpuAclk (arg : .pair CpuAclkState CpuAclkIn) : CpuAclkStepOut :=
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
        let dcComb := dcWbCombFn({
          state := dc, wbValid := dcWbValid, wbStoreData := wb.storeData,
          memCmdReady := axiOut.cmdReady, memRspValid := axiOut.rsp.valid,
          memRspData := axiOut.rsp.data, memRspError := axiOut.rsp.error })
        let dcCpu := dcComb.cpu; let dcMem := dcComb.mem
        -- 1B. CsrTrap Wave-1 (`effPriv`, `mmuCsrView`, `inWfi`, `csrReadWord`, `wbTrap`, `wbJump`)
        let dbgCtrlTypes : DebugCoreCtrl :=
          { debugUsed := dbgCtrl.debugUsed, disableEbreak := dbgCtrl.disableEbreak
          , godmode := dbgCtrl.godmode, haltIt := dbgCtrl.haltIt, stepIt := dbgCtrl.stepIt }
        let csrEarly := csrEarlyFn({
          st := csr, debug := dbgCtrlTypes,
          exeValid := ex.valid, exeEnvCtrl := ex.ctrl.mem.wb.envCtrl,
          wb := { isValid := wb.valid, memEnable := wb.ctrl.memEn, dcacheRedo := dcCpu.redo,
                  envCtrl := wb.ctrl.envCtrl, inst29_28 := wb.inst.xretPriv,
                  dcacheMmuException := dcCpu.wbMmuException,
                  dcacheAccessError := dcCpu.wbAccessError,
                  dcacheUnaligned := dcCpu.wbUnalignedAccess } })
        -- 1C. Sv32 MMU Wave-1 Lookup (`itlb`, `dtlb`, `ptwCmdAddr`, `ptwCmdValid`)
        let mmuView := csrEarly.mmuCsrView
        let mmuRes := mmuLookupFn({
          st := mmu,
          csr := { satpMode := mmuView.satp.mode, satpPpn20 := mmuView.satp.ppn[19:0],
                   mxr := mmuView.mxr, sum := mmuView.sum, mprv := mmuView.mprv },
          priv := csr.file.privilege, mpp := csr.file.mstatus.mpp, godmode := dbgCtrl.godmode,
          ibusVaHi := ft.pcReg[31:12], dbusBypass := ptwSh.mem,
          dbusIsWrite := dc.stageA.req.wr, dbusVaHi := mem.rfData[31:12] })
        let itlbOut := mmuRes.itlb; let dtlbOut := mmuRes.dtlb
        -- WAVE 2: Stage Combinational Evaluation (ICache, Fetch/Decomp, Decode,
        -- AluBranchShift, LSU StoreAlign, RegFile WB, CsrRmw)
        -- 2A. ICache Wave-2 Lookup
        let icMmu : ICache.ICacheMmuLatch :=
          { tlb := { ppn := itlbOut.paddrHi, isPaging := itlbOut.isPaging
                   , allowExec := itlbOut.allowExecute, exception := itlbOut.exception
                   , refilling := itlbOut.refilling }
          , pageOff := ft.pcReg[11:0] }
        let icRes := icLookupFn({
          state := ic, flush := false, fetchPc := ft.pcReg, mmu := icMmu,
          banksRd := inp.sramRd.icacheBanks, tagsRd := inp.sramRd.icacheTags })
        -- 2B. Fetch IBus response class + RVC halfword stitcher + RV32 decode + FENCE.I
        let ibusCls := $Fetch.ibusRspClass(ft.s2Valid, icRes.decodeMmuRefilling,
          icRes.decodeMmuException, icRes.decodeCacheMiss, icRes.decodeError)
        let stitch := $Fetch.rvcStitcher(rvcDecompFn, decSt, ft.s2Pc[1],
          ibusCls.decompInValid, icRes.decodeData, dbgInj.injectFsm, dbgInj.injectInst,
          dbgInj.stepInhibit)
        let dec := rv32DecFn(stitch.decodeInst)
        let icFlush := stitch.decodeIsValid && !stitch.decodeInst[14] && stitch.decodeInst[12] &&
                       !stitch.decodeInst[6] && stitch.decodeInst[3]
        let icPrefetchHalt := icRes.prefetchHalt || icFlush
        -- 2C. Execute-stage SrcPlugin, IntAlu, BranchUnit, ShiftStage1, LsuStoreAlign, CsrRmw
        let srcOut := srcPluginFn({
          isRvc := ex.isRvc, rs1 := ex.rs1, rs2 := ex.rs2, pc := ex.pc, instHi := ex.inst[31:7],
          src1Ctrl := ex.ctrl.src1Ctrl, src2Ctrl := ex.ctrl.src2Ctrl,
          forceZero := ex.ctrl.src2ForceZero, lessUnsigned := ex.ctrl.srcLessUns,
          useSub := ex.ctrl.srcUseSubLess })
        let exAluOut := intAluFn({
          aluCtrl := ex.ctrl.aluCtrl, bwCtrl := ex.ctrl.aluBwCtrl, src := srcOut })
        let exBrOut := branchUnitFn({
          brCtrl := ex.ctrl.branchCtrl, pred := ex.ctrl.predBranched, isRvc := ex.isRvc,
          rs1 := ex.rs1, pcHi := ex.pc[31:1], instHi := ex.inst[31:7], src := srcOut })
        let exShift1 := shift1Fn({
          shCtrl := ex.ctrl.mem.shiftCtrl, src1 := srcOut.src1, shamt := srcOut.src2[4:0] })
        let exStoreData := storeAlignFn({ size := ex.inst[13:12], rs2 := ex.rs2 })
        let csrRmw := csrRmwFn({
          csrDecOh := csr.micro.csrDecOh, sipSoftSeip := csr.file.irqCsrs.sip[2],
          csrReadWord := csrEarly.csrReadWord, src1 := srcOut.src1, funct3Lo2 := ex.inst[13:12] })
        -- 2D. Memory-stage result mux & WriteBack-stage result mux
        let memRfComb := memResMuxFn({
          memValid := mem.valid, shCtrl := mem.ctrl.shiftCtrl,
          isDiv := mem.ctrl.isDiv, isCsr := mem.ctrl.isCsr,
          shiftRight := mem.shiftRight, exRfData := mem.rfData,
          divResult := md.div.divResult, csrRead := csrEarly.pipelinedCsrRead })
        let wbStageOut := wbStageCombFn({
          wbValid := wb.valid, wbFunct3 := wb.inst.funct3, wbRfData := wb.rfData,
          wbIsAes := wb.ctrl.isAes, wbAesCalc := aes.m2wCalc,
          wbIsMul := wb.ctrl.isMul, wbMulLow := md.mulWb.mulLow, wbMulHh := md.mulWb.mulHH,
          wbMemEn := wb.ctrl.memEn, wbMemLrsc := wb.ctrl.memLrsc, wbMemWr := wb.ctrl.memWr,
          dcWbData := dcCpu.wbData, dcWbExclOk := dcCpu.wbExclusiveOk,
          dcRedo := dcCpu.redo, dcWbAccErr := dcCpu.wbAccessError,
          dcWbMmuExc := dcCpu.wbMmuException, dcWbUnalign := dcCpu.wbUnalignedAccess,
          wbIsDbusSharing := ptwSh.wb, dcWbHalt := dcCpu.wbHaltIt, wbRfWe := wb.ctrl.rfWe })
        -- WAVE 3–4: Central Arbitration, Commit, Jump Arb & Per-Unit Next-State Updates
        $stepCpuWave3(
          wbCommitFn, resolveOpFn, fourStageArbFn, jumpArbFn, nextPcFn,
          fetchNextFn, decompNextFn, stageRegsNextFn, regFileNextFn, mulDivNextFn, aesZknNextFn,
          csrNextFn, mmuNextFn, icNextFn, dcNextFn, axiNextFn,
          inp, rst, ft, decSt, stages, ex, mem, wb, ptwSh, rf, md, aes, csr, mmu, ic, dc, axi,
          dbgM, dbgCtrl, dbgInj, axiOut, dcWbValid, dcComb, dcCpu, dcMem, dbgCtrlTypes, csrEarly,
          mmuRes, dtlbOut, icMmu, icRes, ibusCls, stitch, dec, icFlush, icPrefetchHalt,
          srcOut, exAluOut, exBrOut, exShift1, exStoreData, csrRmw, memRfComb, wbStageOut))

/-! ## 3. Thin 3-Clock-Domain `qVexRiscvCore` Wrapper (`4,625` FF) -/

/-- Canonical unified `4,625`-FF `VexRiscvAxi4` core composing the `4` tick-free domain steppers
(`stepCpuAclk` 4,213 FF, `stepDebugAclk` 327 FF, `stepJtagTckPos` 84 FF, `stepJtagTckNeg` 1 FF)
with per-domain `qRegEn` clock gating. -/
def qVexRiscvCore : QSeqModule VexCoreIn VexCoreState VexCoreOut :=
  mkSeq "VexRiscvCore" <|
    (quartz|
      use dbgMooreFn := Debug.debugAclkMooreOut
      use cpuStepFn  := stepCpuAclk
      use dbgAclkFn  := Debug.stepDebugAclk
      use tckPosFn   := Debug.stepJtagTckPos
      use tckNegFn   := Debug.stepJtagTckNeg
      fn step_VexRiscvCore (arg : .pair VexCoreState VexCoreIn) : .pair VexCoreState VexCoreOut :=
        let (st, inp) := arg
        let ticks    := inp.ticks
        let dbgMoore := dbgMooreFn(st.debugAclk)
        let cpuIn : CpuAclkIn :=
          { rst := inp.rst, externalResetVector := inp.externalResetVector
          , extIrq := inp.extIrq, ibusRsp := inp.ibusRsp, dbusAxi := inp.dbusAxi
          , sramRd := inp.sramRd, dbgMoore := dbgMoore, jtagTdo := st.jtagTckNeg.tdoReg }
        let cpuOut := cpuStepFn(st.cpuAclk, cpuIn)
        let dbgAclkRes := dbgAclkFn(st.debugAclk, {
          rst := inp.rst, debugReset := inp.debugReset,
          flowCcSrc := st.jtagTckPos.flowCcSrc, core := cpuOut.dbgTap,
          decIsStuck := cpuOut.decIsStuck, decIsFiring := cpuOut.decIsFiring })
        let tckPosNext := tckPosFn(st.jtagTckPos, { jtag := inp.jtag, rsp := dbgMoore.rsp })
        let tckNegNext := tckNegFn(st.jtagTckNeg, { tap := st.jtagTckPos.tap })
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

/-- O(1) modular `.Wf` proof of `stepCpuAclk` via batched `FastWf.QFnsRel.bindClosed31` +
`fast_quartz_wf`. -/
theorem stepCpuAclk_wf : stepCpuAclk.Wf := by
  intro var1 var2 fn1 fn2
  unfold stepCpuAclk
  dsimp only
  refine FastWf.QFnsRel.bindClosed31
    DbusAxi.dbusAxiFullOut_wf CsrTrap.csrTrapEarlyMod_wf Mmu.mmuLookup_wf ICache.icacheLookupFn_wf
    Decode.rvcDecomp_wf Decode.rv32Decode_wf DataCache.dcacheWbCombMod_wf
    AluBranchShift.srcPluginFn_wf AluBranchShift.intAluFn_wf AluBranchShift.branchUnitFn_wf
    AluBranchShift.shiftStage1Fn_wf AluBranchShift.memResultMuxFn_wf Lsu.lsuStoreAlignMod_wf
    RegFile.wbStageCombFn_wf CsrTrap.csrRmwMod_wf PipeArb.wbCommitEval_wf RegFile.resolveOperand_wf
    PipeArb.fourStageArb_wf PipeArb.jumpArb_wf Fetch.nextPcFn_wf Fetch.qFetchStep_wf.1
    Fetch.qDecompStep_wf.1 StageRegs.qStageRegsStep_wf.1 RegFile.qRegFileNext_wf.1
    MulDiv.qMulDiv_wf.1 AesZkn.qAesZkn_wf.1 CsrTrap.csrTrapNextMod_wf Mmu.mmuNext_wf
    ICache.icacheNextFn_wf DataCache.dcacheNextMod_wf DbusAxi.dbusAxiNext_wf
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
  fast_quartz_wf

/-- O(1) modular `.Wf` proof of `qVexRiscvCore` (`4,625` FF) via `FastWf.QFnsRel.bindClosed5`. -/
theorem qVexRiscvCore_wf : qVexRiscvCore.Wf := by
  refine ⟨?_, QSeqModule.wf_bads_nil⟩
  intro var1 var2 fn1 fn2
  unfold qVexRiscvCore mkSeq
  dsimp only
  refine FastWf.QFnsRel.bindClosed5
    Debug.debugAclkMooreOut_wf stepCpuAclk_wf Debug.stepDebugAclk_wf
    Debug.stepJtagTckPos_wf Debug.stepJtagTckNeg_wf
    fun _ _ _ _ _ _ _ _ _ _ => ?_
  fast_quartz_wf

/-- Denotational evaluation of a combinational `QCombModule`. -/
abbrev combEval {In Out : QType} (m : QCombModule In Out) : In.interp → Out.interp :=
  (m.body QType.interp QType.interpFn).interp

end

end LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Core
