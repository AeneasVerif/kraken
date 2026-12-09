/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.WfHelpers
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.CacheCommon
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Lsu
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# VexRiscv 4-Way 16 KiB Write-Through DataCache
(`LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.DataCache`)

Strictly RTL + `.Wf` architectural implementation of Baochip-1x's `DataCache` (`264` FF exact)
following Refactoring Spec v2 (Decisions 5–13, 17, 18, §2–§5):
- **Exact `264`-FF Zero-Padding `quartz_struct!` State (`DataCacheState`):**
  - `stageA` (`17` FF): `LsuDcReq` (`9`) + `mask` (`4`) + `collisions` (`4`)
  - `stageBMmu` (`38` FF): `DCacheMmuRsp` (`physicalAddress` 32 + 6 Sv32 flags)
  - `stageB` (`154` FF): `ways : QVec (BitVec 32) 4` (`128`) + `req` (`9`) + `tagErrs` (`4`) +
    `collisions` (`4`) + `unaligned` (`1`) + `waysHits` (`4`) + `mask` (`4`)
  - `ctrl` (`55` FF): `amoResultReg` (`32`), `amoResultValid` (`1`), `flusherWaitDone` (`1`),
    `flusherCounter` (`8`), `flusherStart` (`1`), `lrScReserved` (`1`), `memCmdSent` (`1`),
    `loaderValid` (`1`), `loaderCounter` (`3`), `loaderWays` (`4`), `loaderError` (`1`),
    `loaderValidPrev` (`1`).
- **Deep Parameterization (Decision 18):** instantiates `CacheCommon.dcacheCfg` (`onehot4` victim,
  3-bit beat counter, 32-bit byte-masked data, single-line flush, refill-wins tag writes) and calls
  `Lsu.*` (`amoAluFn`, `lsuByteMask`, `lsuIsMisaligned`, `wrCollides`).
- **4-Wave `stepCpuAclk` DAG Split (Decision 11):**
  - **Wave 2 (`dcacheWbCombFn` / `dcacheWbCombMod`):** pure combinational WB lookup, fault
    classification, AMO ALU, `wbHaltIt`, `cpuRedo`, `memCmdValid`, `cpuOut`, `memOut`, `internal`
    (zero dependency on `wbStuck`/`memStuck`/`exValid`/`flush`).
  - **Wave 4 (`dcacheNextFn` / `dcacheNextMod`):** explicit top-level `rst : .bool` + Wave-3
    stage-control signals + Wave-2 `DCacheWbInternal` → `(DataCacheState, DCacheSramCmds)`.
- **CEC Guardrails Preserved Verbatim (§5):** `scFailed` without `wr`, IO-path AMO behavior,
  `cpuCacheWr` without `!rawCol`, OR-of-indices `oneHotSelect4` way selection.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.DataCache

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend (QCombModule)
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.CacheCommon
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Lsu

public section

-- 1. Zero-Padding `DataCache` Architectural Types (`quartz_struct!` + `QVec`)

-- `38`-bit Sv32 DTLB translation response latched in Stage-B (`stageBMmu`).
quartz_struct! DCacheMmuRspRec where
  physicalAddress : BitVec 32
  isIoAccess      : BitVec 1
  isPaging        : BitVec 1
  allowRead       : BitVec 1
  allowWrite      : BitVec 1
  exception       : BitVec 1
  refilling       : BitVec 1

-- `17`-FF Stage-A (`Memory`) DataCache pipeline state.
quartz_struct! DCacheStageARec where
  req        : LsuDcReqRec
  mask       : BitVec 4
  collisions : BitVec 4

-- `154`-FF Stage-B (`WriteBack`) DataCache pipeline state (`ways : QVec (BitVec 32) 4`).
quartz_struct! DCacheStageBRec where
  ways       : QVec (BitVec 32) 4
  req        : LsuDcReqRec
  tagErrs    : BitVec 4
  collisions : BitVec 4
  unaligned  : BitVec 1
  waysHits   : BitVec 4
  mask       : BitVec 4

-- `55`-FF DataCache refill, hardware tag-flusher, LR/SC reservation & AMO control registers.
quartz_struct! DCacheCtrlRec where
  amoResultReg    : BitVec 32
  amoResultValid  : BitVec 1
  flusherWaitDone : BitVec 1
  flusherCounter  : BitVec 8
  flusherStart    : BitVec 1
  lrScReserved    : BitVec 1
  memCmdSent      : BitVec 1
  loaderValid     : BitVec 1
  loaderCounter   : BitVec 3
  loaderWays      : BitVec 4
  loaderError     : BitVec 1
  loaderValidPrev : BitVec 1

-- Canonical `264`-FF (`17 + 38 + 154 + 55`) `DataCache` register state.
quartz_struct! DataCacheStateRec where
  stageA    : DCacheStageARec
  stageBMmu : DCacheMmuRspRec
  stageB    : DCacheStageBRec
  ctrl      : DCacheCtrlRec

-- `45`-bit DataCache → CPU combinational status & read-data bundle (`camelCase`).
quartz_struct! DCacheCpuOutRec where
  execHaltIt        : BitVec 1
  execRefilling     : BitVec 1
  memIsWrite        : BitVec 1
  wbHaltIt          : BitVec 1
  wbIsWrite         : BitVec 1
  wbData            : BitVec 32
  wbMmuException    : BitVec 1
  wbUnalignedAccess : BitVec 1
  wbAccessError     : BitVec 1
  wbKeepMemRspData  : BitVec 1
  wbExclusiveOk     : BitVec 1
  redo              : BitVec 1
  flushReady        : BitVec 1
  writesPending     : BitVec 1

-- `75`-bit DataCache → DBus memory command bundle (`camelCase`).
quartz_struct! DCacheMemCmdOutRec where
  cmdValid    : BitVec 1
  cmdWr       : BitVec 1
  cmdUncached : BitVec 1
  cmdAddr     : BitVec 32
  cmdData     : BitVec 32
  cmdMask     : BitVec 4
  cmdSize     : BitVec 3
  cmdLast     : BitVec 1

-- `39`-bit Wave-2 → Wave-4 internal handoff bundle (eliminates duplicated WB logic).
quartz_struct! DCacheWbInternalRec where
  amoResult         : BitVec 32
  abortFault        : BitVec 1
  stageBLoaderValid : BitVec 1
  amoWait           : BitVec 1
  scFailed          : BitVec 1
  memCmdValid       : BitVec 1
  cpuRedo           : BitVec 1

-- Wave-2 pure combinational input bundle (zero dependency on `wbStuck`/`memStuck`/`exValid`).
quartz_struct! DCacheWbCombInRec where
  state       : DataCacheStateRec
  wbValid     : BitVec 1
  wbStoreData : BitVec 32
  memCmdReady : BitVec 1
  memRspValid : BitVec 1
  memRspData  : BitVec 32
  memRspError : BitVec 1

-- Wave-2 pure combinational output bundle (`cpu`, `mem`, `internal`).
quartz_struct! DCacheWbCombOutRec where
  cpu      : DCacheCpuOutRec
  mem      : DCacheMemCmdOutRec
  internal : DCacheWbInternalRec

-- Wave-4 Execute-stage request inputs.
quartz_struct! DCacheExecInRec where
  isValid  : BitVec 1
  addrLo12 : BitVec 12
  req      : LsuDcReqRec

-- Wave-4 Memory-stage inputs.
quartz_struct! DCacheMemInRec where
  isValid  : BitVec 1
  isStuck  : BitVec 1
  addrLo12 : BitVec 12
  mmuRsp   : DCacheMmuRspRec

-- Wave-4 WriteBack-stage inputs (driven by Wave-3 `StageControl`).
quartz_struct! DCacheWbCtrlInRec where
  isValid   : BitVec 1
  isStuck   : BitVec 1
  isFiring  : BitVec 1
  storeData : BitVec 32

-- Wave-4 Flush & memory-bus response inputs (explicit `rst` kept at top level per Decision 13).
quartz_struct! DCacheFlushMemInRec where
  flushValid      : BitVec 1
  flushSingleLine : BitVec 1
  flushLineId     : BitVec 7
  memCmdReady     : BitVec 1
  memRspValid     : BitVec 1
  memRspData      : BitVec 32
  memRspError     : BitVec 1

-- Wave-4 4-way cache SRAM read-data returns (`QVec` `.array`).
quartz_struct! DCacheSramRdInRec where
  dataWays : QVec (BitVec 32) 4
  tagWays  : QVec (BitVec 22) 4

-- Wave-4 complete input bundle with explicit top-level `rst : .bool` (Decision 13).
quartz_struct! DCacheNextInRec where
  rst      : BitVec 1
  state    : DataCacheStateRec
  wbComb   : DCacheWbInternalRec
  exec     : DCacheExecInRec
  memStage : DCacheMemInRec
  wb       : DCacheWbCtrlInRec
  flushMem : DCacheFlushMemInRec
  sramRd   : DCacheSramRdInRec

end

@[expose] public section

abbrev DCacheMmuRsp     : QType := DCacheMmuRspRec.qtype
abbrev DCacheStageA     : QType := DCacheStageARec.qtype
abbrev DCacheStageB     : QType := DCacheStageBRec.qtype
abbrev DCacheCtrl       : QType := DCacheCtrlRec.qtype
abbrev DataCacheState   : QType := DataCacheStateRec.qtype
abbrev DCacheCpuOut     : QType := DCacheCpuOutRec.qtype
abbrev DCacheMemCmdOut  : QType := DCacheMemCmdOutRec.qtype
abbrev DCacheWbInternal : QType := DCacheWbInternalRec.qtype
abbrev DCacheWbCombIn   : QType := DCacheWbCombInRec.qtype
abbrev DCacheWbCombOut  : QType := DCacheWbCombOutRec.qtype
abbrev DCacheExecIn     : QType := DCacheExecInRec.qtype
abbrev DCacheMemIn      : QType := DCacheMemInRec.qtype
abbrev DCacheWbCtrlIn   : QType := DCacheWbCtrlInRec.qtype
abbrev DCacheFlushMemIn : QType := DCacheFlushMemInRec.qtype
abbrev DCacheSramRdIn   : QType := DCacheSramRdInRec.qtype
abbrev DCacheNextIn     : QType := DCacheNextInRec.qtype

/-- `58`-bit byte-masked `1024×32` data SRAM command (`wr_mask : 4`, `addr : 10`, `data : 32`). -/
abbrev DCacheDataRamCmd : QType := Ram1w1rsCmd 10 32 4

/-- `38`-bit unmasked `128×22` tag SRAM command (`wr_mask : 0`, `addr : 7`, `data : 22`). -/
abbrev DCacheTagRamCmd  : QType := Ram1w1rsCmd 7 22 0

/-- 4-way DataCache SRAM command bundle (`4 × 58` data + `4 × 38` tags = `384` bits). -/
abbrev DCacheSramCmds : QType := .struct "DCacheSramCmds"
  [ ("dataWays", .array DCacheDataRamCmd 4)
  , ("tagWays",  .array DCacheTagRamCmd 4) ]

/-- Wave-4 DataCache output bundle (`(DataCacheState, DCacheSramCmds)`). -/
abbrev DCacheNextOut : QType := .struct "DCacheNextOut"
  [ ("state", DataCacheState)
  , ("sram",  DCacheSramCmds) ]

/-! ## 2. Sv32 Post-Latch DTLB Fault Classifier (Decision 17 Ready) -/

section Helpers
variable {var : QType → Type} {fn : QType → QType → Type}

/-- Post-latch Sv32 DTLB permission check (preserving silicon IO-path AMO read-permission rule). -/
@[reducible] def dcacheBadPerm (mmu : QExpr var fn DCacheMmuRsp)
    (reqWr reqIsAmo : QExpr var fn .bool) : QExpr var fn .bool :=
  (quartz| (!$mmu.allowWrite && $reqWr) || (!$mmu.allowRead && (!$reqWr || $reqIsAmo)))

end Helpers

/-! ## 3. Wave 2 (`dcacheWbCombBody` / `dcacheWbCombFn`) & Wave 4 (`dcacheNextBody` /
  `dcacheNextFn`)
-/

/-- **Wave 2 Pure Combinational WB Lookup & Bus Output (`dcacheWbCombBody`):**
computes `DCacheCpuOut`, `DCacheMemCmdOut`, and `DCacheWbInternal` from start-of-cycle
`DataCacheState` and early Moore inputs (`wbValid`, `wbStoreData`, `memCmdReady`, `memRsp*`).
Zero dependency on Wave-3 `wbStuck`/`memStuck`/`exValid`/`flush`. -/
def dcacheWbCombBody {var : QType → Type} {fn : QType → QType → Type}
    (amoFn : fn AmoAluIn (.bits 32))
    (inp : var DCacheWbCombIn) : QEExpr var fn DCacheWbCombOut :=
  (quartz|
    let st    := inp.state
    let sA    := st.stageA
    let sBMmu := st.stageBMmu
    let sB    := st.stageB
    let ctrl  := st.ctrl
    let sBReq := sB.req
    let sBHits := sB.waysHits
    let sBPhys := sBMmu.physicalAddress
    -- 1. Stage-B 4-way hit data select (silicon OR-of-indices) & RV32A AMO ALU
    let sBHitAny  := sBHits != 0#4
    let sBDataMux := $oneHotSelect4(sBHits, sB.ways)
    let amoIn : AmoAluIn :=
      { storeData := inp.wbStoreData
      , memData   := sBDataMux
      , amoSwap   := sBReq.amoSwap
      , amoAlu    := sBReq.amoAlu }
    let amoResult := amoFn(amoIn)
    let reqData   := if sBReq.isAmo then ctrl.amoResultReg else inp.wbStoreData
    -- 2. Stage-B Sv32 PageFault / AccessError / Misaligned classification
    let badPerm     := $dcacheBadPerm(sBMmu, sBReq.wr, sBReq.isAmo)
    let lsFault     := inp.wbValid && (sBMmu.exception || badPerm)
    let wbAccessErr := if sBMmu.isIoAccess then (!sBReq.wr && inp.memRspValid && inp.memRspError)
                       else (((sBHits &&& sB.tagErrs) != 0#4) || (lsFault && !sBMmu.isPaging))
    let wbMmuExc    := lsFault && sBMmu.isPaging
    let wbUnalign   := inp.wbValid && sB.unaligned
    let abortFault  := sBMmu.refilling || wbAccessErr || wbMmuExc || wbUnalign
    -- 3. Stage-B handshake, LR/SC (`scFailed` without `wr` per §5), AMO 2-phase wait & RAW guard
    let ioBusDone   := if !sBReq.wr then inp.memRspValid else inp.memCmdReady
    let scFailed    := sBReq.isLrsc && !ctrl.lrScReserved
    let hitOrBypWr  := sBHitAny || (sBReq.wr && !sBReq.isAmo)
    let amoWait     := sBReq.isAmo && !ctrl.amoResultValid
    let rawCol      := (!sBReq.wr || sBReq.isAmo) && ((sB.collisions &&& sBHits) != 0#4)
    let sBLdrValid  :=
      inp.wbValid && !sBMmu.isIoAccess && !hitOrBypWr && inp.memCmdReady && !abortFault
    let cachedHalt  := !scFailed && (amoWait || (sBReq.wr && !inp.memCmdReady))
    let wbHaltIt    := !inp.wbValid || (!abortFault &&
                         (if sBMmu.isIoAccess then !(ioBusDone || scFailed)
                          else (!hitOrBypWr || cachedHalt)))
    let cpuRedo     :=
      (inp.wbValid && ((!sBMmu.isIoAccess && hitOrBypWr && rawCol) || sBMmu.refilling)) ||
                       (ctrl.loaderValid && !ctrl.loaderValidPrev)
    let memCmdValid := inp.wbValid && !abortFault &&
                         (if sBMmu.isIoAccess then (!ctrl.memCmdSent && !scFailed)
                          else if hitOrBypWr then (sBReq.wr && !amoWait && !rawCol && !scFailed)
                          else !ctrl.memCmdSent)
    let isRefillCmd := inp.wbValid && !sBMmu.isIoAccess && !hitOrBypWr
    let flDoneBit   := ctrl.flusherCounter[7]
    let flActive    := !flDoneBit
    let flushReady  := ctrl.flusherWaitDone && flDoneBit
    let cpuOut : DCacheCpuOut :=
      { execHaltIt        := flActive
      , execRefilling     := ctrl.loaderValid
      , memIsWrite        := sA.req.wr
      , wbHaltIt          := wbHaltIt
      , wbIsWrite         := sBReq.wr
      , wbData            := if sBMmu.isIoAccess then inp.memRspData else sBDataMux
      , wbMmuException    := wbMmuExc
      , wbUnalignedAccess := wbUnalign
      , wbAccessError     := wbAccessErr
      , wbKeepMemRspData  := false
      , wbExclusiveOk     := ctrl.lrScReserved
      , redo              := cpuRedo
      , flushReady        := flushReady
      , writesPending     := false }
    let memOut : DCacheMemCmdOut :=
      { cmdValid    := memCmdValid
      , cmdWr       := !isRefillCmd && sBReq.wr
      , cmdUncached := sBMmu.isIoAccess
      , cmdAddr     := if isRefillCmd then sBPhys[31:5] ++ 0#5 else sBPhys
      , cmdData     := reqData
      , cmdMask     := sB.mask
      , cmdSize     := if isRefillCmd then 5#3 else 0#1 ++ sBReq.size
      , cmdLast     := true }
    let intOut : DCacheWbInternal :=
      { amoResult         := amoResult
      , abortFault        := abortFault
      , stageBLoaderValid := sBLdrValid
      , amoWait           := amoWait
      , scFailed          := scFailed
      , memCmdValid       := memCmdValid
      , cpuRedo           := cpuRedo }
    { cpu := cpuOut, mem := memOut, internal := intOut : DCacheWbCombOut })

/-- **Wave 4 Pure Synchronous State Update + 4-Way SRAM Commands (`dcacheNextBody`):**
consumes explicit top-level `rst : .bool`, start-of-cycle `DataCacheState`, Wave-2
`DCacheWbInternal`, Wave-3 `StageControl` (`exec`, `memStage`, `wb`), flush/bus inputs, and 4-way
SRAM readback, instantiating `CacheCommon.dcacheCfg` and `Lsu.*`. -/
def dcacheNextBody {var : QType → Type} {fn : QType → QType → Type}
    (arg : var DCacheNextIn) : QEExpr var fn DCacheNextOut :=
  (quartz|
    let rst   := arg.rst
    let st    := arg.state
    let p2    := arg.wbComb
    let ex    := arg.exec
    let ms    := arg.memStage
    let wb    := arg.wb
    let fm    := arg.flushMem
    let rd    := arg.sramRd
    let sA    := st.stageA
    let sBMmu := st.stageBMmu
    let sB    := st.stageB
    let ctrl  := st.ctrl
    let sBReq := sB.req
    let sBHits := sB.waysHits
    let sBPhys := sBMmu.physicalAddress
    -- 1. Refill & hardware tag-flusher control via `CacheCommon.dcacheCfg`
    let sBHitAny    := sBHits != 0#4
    let reqData     := if sBReq.isAmo then ctrl.amoResultReg else wb.storeData
    let flDoneBit   := ctrl.flusherCounter[7]
    let flActive    := !flDoneBit
    let flushReady  := ctrl.flusherWaitDone && flDoneBit
    let refillWr    := ctrl.loaderValid && fm.memRspValid
    let ldrDone     := $(beatLast dcacheCfg (quartz| refillWr) (quartz| ctrl.loaderCounter))
    -- 2. Shared SRAM read ports & 4-way data/tag write-command fanout
    let sramRdEn    := ex.isValid && !ms.isStuck
    let dataRd : RamReadPort 10 := { rd_en := sramRdEn, rd_addr := ex.addrLo12[11:2] }
    let tagRd  : RamReadPort 7  := { rd_en := sramRdEn, rd_addr := ex.addrLo12[11:5] }
    let tagsWrValid := ldrDone || (flActive && !(wb.isValid && p2.abortFault))
    let tagsWrWay   :=
      if ldrDone then $(victimWayMask4 dcacheCfg.victimMode (quartz| ctrl.loaderWays)) else 0xF#4
    let tagsWrAddr :=
      $((tagWriteMux (quartz| ldrDone) (quartz| sBPhys[11:5]) (quartz| ctrl.flusherCounter[6:0])
          (quartz| sBPhys[31:12]) (quartz| ctrl.loaderError ||
            (fm.memRspValid && fm.memRspError))).1)
    let tagsWrData :=
      $((tagWriteMux (quartz| ldrDone) (quartz| sBPhys[11:5]) (quartz| ctrl.flusherCounter[6:0])
          (quartz| sBPhys[31:12]) (quartz| ctrl.loaderError ||
            (fm.memRspValid && fm.memRspError))).2)
    -- CEC guardrail (§5): `cpuCacheWr` intentionally omits `!rawCol`
    let cpuCacheWr  := wb.isValid && !sBMmu.isIoAccess && sBReq.wr && sBHitAny &&
                       !p2.amoWait && !p2.scFailed && !p2.abortFault
    let dataWrValid := refillWr || cpuCacheWr
    let dataWrWay   :=
      if refillWr then $(victimWayMask4 dcacheCfg.victimMode (quartz| ctrl.loaderWays)) else sBHits
    let dataWrAddr  := if refillWr then sBPhys[11:5] ++ ctrl.loaderCounter else sBPhys[11:2]
    let dataWrData  := if refillWr then fm.memRspData else reqData
    let dataWrMask  := if refillWr then 0xF#4 else sB.mask
    let dataCmds    :=
      $(mkWayRamFanout4 (quartz| dataWrValid) (quartz| dataWrWay) (quartz| dataWrMask)
                          (quartz| dataWrAddr) (quartz| dataWrData) (quartz| dataRd))
    let tagCmds     := $(mkWayRamFanout4 (quartz| tagsWrValid) (quartz| tagsWrWay) (quartz| 0#0)
                          (quartz| tagsWrAddr) (quartz| tagsWrData) (quartz| tagRd))
    let sramOut : DCacheSramCmds := { dataWays := dataCmds, tagWays := tagCmds }
    -- 3. Stage-A / Stage-B pipeline latches (via `Lsu.lsuByteMask`, `lsuIsMisaligned`,
    -- `wrCollides`)
    let s0Mask     := $lsuByteMask(ex.addrLo12[1:0], ex.req.size)
    let col0Hit    := $wrCollides(dataWrValid, dataWrAddr, ex.addrLo12[11:2], s0Mask, dataWrMask)
    let colAHit    := $wrCollides(dataWrValid, dataWrAddr, ms.addrLo12[11:2], sA.mask, dataWrMask)
    let sACols     := sA.collisions ||| (if colAHit then dataWrWay else 0#4)
    let memPhysTag := ms.mmuRsp.physicalAddress[31:12]
    let sAWayHits  := $wayHits4(rd.tagWays, memPhysTag)
    let sATagErrs  := $wayTagErrors4(rd.tagWays)
    let sACap : DCacheStageA :=
      { req        := ex.req
      , mask       := s0Mask
      , collisions := if col0Hit then dataWrWay else 0#4 }
    let sBCap : DCacheStageB :=
      { ways       := rd.dataWays
      , req        := sA.req
      , tagErrs    := sATagErrs
      , collisions := sACols
      , unaligned  := $lsuIsMisaligned(ms.addrLo12[1:0], sA.req.size)
      , waysHits   := sAWayHits
      , mask       := sA.mask }
    let wbAdv  := !wb.isStuck
    let mmuAdv := wbAdv && !(p2.stageBLoaderValid || ctrl.loaderValid)
    -- 4. Control FSM next-state via `CacheCommon.dcacheCfg` (`stepFlushCounter`, `beatStep`,
    -- `victimStep`)
    let flSingle := fm.flushValid && fm.flushSingleLine
    let lrScFire := wb.isValid && wb.isFiring && !p2.abortFault
    let ctrlNext : DCacheCtrl :=
      { amoResultReg    := p2.amoResult
      , amoResultValid  := wb.isStuck
      , flusherWaitDone := !rst && (ctrl.flusherStart || (!flushReady && ctrl.flusherWaitDone))
      , flusherCounter  := $(stepFlushCounter dcacheCfg (quartz| rst) (quartz| ctrl.flusherStart)
                              (quartz| flSingle) (quartz| fm.flushLineId) (quartz|
                                ctrl.flusherCounter))
      , flusherStart    := rst || (!ctrl.flusherWaitDone && !ctrl.flusherStart && fm.flushValid &&
                             !ex.isValid && !ms.isValid && !wb.isValid && !p2.cpuRedo)
      , lrScReserved    := !rst &&
                           (if lrScFire then (!sBReq.wr && (sBReq.isLrsc || ctrl.lrScReserved))
                            else ctrl.lrScReserved)
      , memCmdSent      :=
        !(rst || wbAdv) && ((p2.memCmdValid && fm.memCmdReady) || ctrl.memCmdSent)
      , loaderValid     := !(rst || ldrDone) && (p2.stageBLoaderValid || ctrl.loaderValid)
      , loaderCounter   :=
        $(beatStep dcacheCfg (quartz| rst) (quartz| refillWr) (quartz| ctrl.loaderCounter))
      , loaderWays      :=
        $(victimStep dcacheCfg.victimMode (quartz| rst) (quartz| ctrl.loaderValid) (quartz|
          ctrl.loaderWays))
      , loaderError     := !(rst || ldrDone) && ((refillWr && fm.memRspError) || ctrl.loaderError)
      , loaderValidPrev := ctrl.loaderValid }
    let stNext : DataCacheState :=
      { stageA    := if !ms.isStuck then sACap    else sA
      , stageBMmu := if mmuAdv      then ms.mmuRsp else sBMmu
      , stageB    := if wbAdv       then sBCap    else sB
      , ctrl      := ctrlNext }
    { state := stNext, sram := sramOut : DCacheNextOut })

/-! ## 4. Tier-3 `QFns` Kernels, Standalone `QCombModule`s & Zero-Axiom `.Wf` Proofs (`<= std3`) -/

/-- Tier-3 `QFns` for Wave-2 `DataCache` combinational WB lookup (binds `Lsu.amoAluFn`). -/
def dcacheWbCombFn {var fn} : QFns var fn DCacheWbCombIn DCacheWbCombOut :=
  (quartz|
    let fn amoAlu (a : AmoAluIn) : .bits 32 := $amoAluBody(a)
    fn dcacheWbComb (inp : DCacheWbCombIn) : DCacheWbCombOut :=
      $(dcacheWbCombBody amoAlu inp))

/-- Tier-3 `QFns` for Wave-4 `DataCache` synchronous next-state + 4-way SRAM commands. -/
def dcacheNextFn {var fn} : QFns var fn DCacheNextIn DCacheNextOut :=
  (quartz|
    fn dcacheNext (arg : DCacheNextIn) : DCacheNextOut :=
      $(dcacheNextBody arg))

/-- Standalone Wave-2 combinational `QCombModule` for `stepCpuAclk` composition. -/
def dcacheWbCombMod : QCombModule DCacheWbCombIn DCacheWbCombOut where
  name := "dcacheWbComb"
  body := fun _ _ => dcacheWbCombFn

/-- Standalone Wave-4 synchronous-update `QCombModule` for `stepCpuAclk` composition. -/
def dcacheNextMod : QCombModule DCacheNextIn DCacheNextOut where
  name := "dcacheNext"
  body := fun _ _ => dcacheNextFn

/-- Exact `264`-FF zero-padding state partition certificate (`17 + 38 + 154 + 55 = 264`). -/
theorem dataCacheState_exact_264 :
    DCacheStageA.size = 17 ∧
    DCacheMmuRsp.size = 38 ∧
    DCacheStageB.size = 154 ∧
    DCacheCtrl.size = 55 ∧
    DataCacheState.size = 264 ∧
    DataCacheState.wf = true ∧
    DataCacheState.hasNoPadding = true ∧
    DCacheWbCombIn.wf = true ∧ DCacheWbCombIn.hasNoPadding = true ∧
    DCacheWbCombOut.wf = true ∧ DCacheWbCombOut.hasNoPadding = true ∧
    DCacheNextIn.wf = true ∧ DCacheNextIn.hasNoPadding = true ∧
    DCacheNextOut.wf = true ∧ DCacheNextOut.hasNoPadding = true := by
  decide

theorem dcacheWbCombMod_wf : dcacheWbCombMod.Wf := by
  unfold QCombModule.Wf dcacheWbCombMod dcacheWbCombFn dcacheWbCombBody amoAluBody
  dsimp only [oneHotSelect4, oneHotIdx4, qMux4, dcacheBadPerm]
  quartz_wf

set_option maxHeartbeats 600000 in
theorem dcacheNextMod_wf : dcacheNextMod.Wf := by
  unfold QCombModule.Wf dcacheNextMod dcacheNextFn dcacheNextBody
  dsimp only [beatLast, beatStep, victimStep, victimWayMask4, stepFlushCounter, tagWriteMux,
    mkTagWord, wayHits4, wayTagErrors4, tagHit, tagValid, tagError, tagAddr,
    lsuByteMask, lsuIsMisaligned, wrCollides, mkWayRamFanout4, mkRamCmd, dcacheCfg]
  quartz_wf

end

end LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.DataCache
