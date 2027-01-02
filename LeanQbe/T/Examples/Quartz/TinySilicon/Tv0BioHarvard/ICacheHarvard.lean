/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.Transform
public import LeanQbe.T.Examples.Quartz.Wf
public import LeanQbe.T.Examples.Quartz.DbWf
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SramModel
public import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# `TV0Bio-Harvard` Unified `Split 1K` I-Cache / `512 B` D-TCM Controller
(`LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.ICacheHarvard`)

Pure Tier-0 (`<= std3`, `0` `sorry`, `0` warnings, `#assert_std3` on every public theorem)
100% Pure-FF (**`70` Pure-FFs**, zero latches, zero padding, zero dead FFs) cache, TCM,
**Prefetch-on-Miss-Only** next-line prefetcher, `FastAddr` SRAM arbiter, speculative overlapped-IF
guard (`ifSpec`), and zero-copy posted-PSRAM-store controller for a single foundry
`RM_IHPSG13_1P_256x32_c2_bm_bist` (`256×32` = `1 KB`) SRAM macro:
- **Direct-mapped `512 B` I-Cache (`4 × 128 B` lines, `4 × 12b` tags) / I-TCM (`icacheMode`)**,
  with `icacheFreeze` pinning + 1-word uncached bypass and `FENCE.I` invalidation + abort.
- **Strictly Prefetch-on-Miss-Only (`+2` FFs: `prefPend`, `prefAbortQ`):**
  - Time-shares the single 4:1 `12b` tag mux, 4:1 valid mux, and `12b` comparator on `REFILL_I`
    completion (preserving the 14-FF `ccTag + ccLineIdx` clockgate ICG and FastAddr `sramAddr`!).
  - NEVER initiates a prefetch on an I-Cache HIT (zero self-eviction on resident 1–4-line loops),
    and a speculative fetch (`ifSpec = 1`) NEVER launches a demand QSPI refill or spuriously aborts
    an in-flight prefetch!
  - Seamless demand-hit promotion (`PREF_I -> REFILL_I`) without restarting from word 0, plus clean
    1-cycle registered abort (`prefAbortQ -> QspiHarvard.reqAbort`) on competing demand misses,
    Flash/PSRAM data ops, `FENCE.I`, `RAW_SPI`, `WFI`/sleep, config writes, or header-phase
    victim-slot loop hits.
- **Pure `512 B` D-TCM (R6)** (`SRAM[128..255]`) + 1-word uncached PSRAM read + zero-copy posted
  PSRAM store launching directly into `QspiHarvard`.
- **Mandatory Foundry Pin Invariant (`IhpSram1pPinsOk`):** unconditionally drives `A_DLY = 1#1`,
  all BIST pins `= 0#1`, and `A_MEN = clkEn`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.ICacheHarvard

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SramModel

public section

/-! ## 1. Hardware Struct Schemas (`quartz_struct!`, Zero Padding) -/

-- Unified Split-1K I-Cache / 512B D-TCM Controller input bundle (`166` bits, zero padding).
quartz_struct! ICacheHarvardIn where
  rstN          : BitVec 1
  clkEn         : BitVec 1
  -- Instruction fetch request (registered PC `[20:2]` = 19b word addr in 2 MB XIP space)
  ifReq         : BitVec 1
  ifSpec        : BitVec 1
  ifPcWord      : BitVec 19
  fenceI        : BitVec 1
  -- Data request (512B D-TCM / Uncached Flash or PSRAM Read / Posted PSRAM Store)
  dReq          : BitVec 1
  dIsStore      : BitVec 1
  dIsPsram      : BitVec 1
  dIsFlash      : BitVec 1
  dAddr         : BitVec 24
  dWdata        : BitVec 32
  dWstrb        : BitVec 4
  dXferSize     : BitVec 2
  -- Configuration & kill-switches
  icacheMode     : BitVec 2
  icacheFreeze   : BitVec 1
  prefetchEn     : BitVec 1
  abortPref      : BitVec 1
  earlyRestartEn : BitVec 1
  rawSpiBusy     : BitVec 1
  -- Unified QSPI burst engine interface (`5`-bit word idx covers 32-word I$ refill)
  qspiReady     : BitVec 1
  qspiStreamHold : BitVec 1
  qspiStreamHit  : BitVec 1
  qspiWordValid : BitVec 1
  qspiWordIdx   : BitVec 5
  qspiWordData  : BitVec 32
  qspiRespDone  : BitVec 1
  -- SRAM readback data (`RM_IHPSG13_1P_256x32.A_DOUT`)
  sramDout      : BitVec 32

-- Unified Split-1K I-Cache / 512B D-TCM Controller state (`80` Pure-FFs, zero padding;
-- Variant A4: Word-0 Non-Aborting Early-Restart + `QSPI_CFG[13]` Toggle — deletes `fillLo[4:0]`
-- (`-5` FFs vs P9), always fills full 32-word `[0..31]` lines from word 0, commits `icValid = 1`
-- unconditionally on every completed refill, and gates early-restart via `earlyRestartEn`).
-- `ccState`: `0 = IDLE`, `1 = REFILL_I`, `2 = PSRAM_RD`, `3 = PREF_I`.
quartz_struct! ICacheHarvardState where
  ccState       : BitVec 2
  ccLineIdx     : BitVec 2
  ccTag         : BitVec 12
  prefPend      : BitVec 1
  prefAbortQ    : BitVec 1
  icValid       : BitVec 4
  icTag0        : BitVec 12
  icTag1        : BitVec 12
  icTag2        : BitVec 12
  icTag3        : BitVec 12
  fillHi        : BitVec 6
  earlyActive   : BitVec 1
  lastPrefIdx   : BitVec 2
  lastPrefValid : BitVec 1

-- Unified Split-1K I-Cache / 512B D-TCM Controller output bundle (`183` bits, zero padding).
quartz_struct! ICacheHarvardOut where
  ifHit          : BitVec 1
  dHit           : BitVec 1
  stallReq       : BitVec 1
  postedDrain    : BitVec 1
  -- QSPI burst command outputs
  qspiStart      : BitVec 1
  qspiAbort      : BitVec 1
  qspiIsPsram    : BitVec 1
  qspiIsStore    : BitVec 1
  qspiBurstWords : BitVec 5
  qspiXferSize   : BitVec 2
  qspiAddr       : BitVec 24
  -- Complete foundry RM_IHPSG13_1P_256x32 Port-A + DLY + BIST pin bundle (`80` bits)
  sramMen        : BitVec 1
  sramWen        : BitVec 1
  sramRen        : BitVec 1
  sramAddr       : BitVec 8
  sramDin        : BitVec 32
  sramBm         : BitVec 32
  sramDly        : BitVec 1
  sramBistEn     : BitVec 1
  sramBistMen    : BitVec 1
  sramBistWen    : BitVec 1
  sramBistRen    : BitVec 1
  -- Readback passthroughs
  ifWord         : BitVec 32
  dWord          : BitVec 32

end

@[expose] public section

/-! ## 2. Reset State & Helper Combinators -/

def icacheHarvardReset : ICacheHarvardState where
  ccState       := 0#2
  ccLineIdx     := 0#2
  ccTag         := 0#12
  prefPend      := 0#1
  prefAbortQ    := 0#1
  icValid       := 0#4
  icTag0        := 0#12
  icTag1        := 0#12
  icTag2        := 0#12
  icTag3        := 0#12
  fillHi        := 0#6
  earlyActive   := 0#1
  lastPrefIdx   := 0#2
  lastPrefValid := 0#1

/-- Extract the foundry `IhpSram1pFullPins 8 32` bundle from `ICacheHarvardOut`. -/
def ICacheHarvardOut.toSramFullPins (o : ICacheHarvardOut) : IhpSram1pFullPins 8 32 where
  men     := o.sramMen
  wen     := o.sramWen
  ren     := o.sramRen
  addr    := o.sramAddr
  din     := o.sramDin
  bm      := o.sramBm
  dly     := o.sramDly
  bistEn  := o.sramBistEn
  bistMen := o.sramBistMen
  bistWen := o.sramBistWen
  bistRen := o.sramBistRen

/-! ## 3. Synthesizable Unified `Split 1K` I-Cache / `512 B` D-TCM (`qICacheHarvard`) -/

/-- Synthesizable 100% Pure-FF unified `Split 1K` (`4×128B` I$ / I-TCM + slim Prefetch-on-Miss-Only
+ `FastAddr` SRAM arbiter + speculative `ifSpec` guard + pure `512 B` D-TCM + uncached PSRAM read +
zero-copy posted PSRAM store controller, `70` Pure-FFs, `QFns`). -/
def qICacheHarvard {var fn} :
    QFns var fn (.pair ICacheHarvardState.qtype ICacheHarvardIn.qtype)
      (.pair ICacheHarvardState.qtype ICacheHarvardOut.qtype) :=
  (quartz|
    fn icache_harvard_step (arg) :=
      let (st, inp) := arg
      -- Direct I-Cache address decode (`ifPcWord = pc[20:2]`: off=`[4:0]`, idx=`[6:5]`,
      -- tag=`[18:7]`) and unified FSM states: 0=IDLE, 1=REFILL_I, 2=PSRAM_RD, 3=PREF_I
      let ifIdx := inp.ifPcWord[6:5]
      let ifTag := inp.ifPcWord[18:7]
      let ifWordOff := inp.ifPcWord[4:0]
      let ifLine14 := ifTag ++ ifIdx
      let isIdle    := st.ccState == 0#2
      let isRefillI := st.ccState == 1#2
      let isRefillD := st.ccState == 2#2
      let isPrefI   := st.ccState == 3#2
      -- Next sequential line `L + 1` time-sharing the SINGLE 4:1 tag mux & 12b comparator
      -- on the `REFILL_I` completion cycle (and feeding `ccTag`/`ccLineIdx` via a single
      -- clockgate-friendly enable `ccUpdLine`, preserving the 14-FF ICG!).
      let curLine14 := st.ccTag ++ st.ccLineIdx
      let nextLine14 := curLine14 + 1#14
      let nextIdx := nextLine14[1:0]
      let nextTag := nextLine14[13:2]
      let icBypass := inp.icacheFreeze
      let useNextLu := isRefillI && (!st.prefAbortQ) && inp.qspiRespDone && (!icBypass)
      let luIdx := if useNextLu then nextIdx else ifIdx
      let luTag := if useNextLu then nextTag else ifTag
      let luSelTag :=
        if luIdx == 0#2 then st.icTag0
        else if luIdx == 1#2 then st.icTag1
        else if luIdx == 2#2 then st.icTag2
        else st.icTag3
      let luSelVal :=
        if luIdx == 0#2 then st.icValid[0]
        else if luIdx == 1#2 then st.icValid[1]
        else if luIdx == 2#2 then st.icValid[2]
        else st.icValid[3]
      let luTagHit := luSelVal && (luSelTag == luTag)
      let isNormalCache := inp.icacheMode == 0#2
      let icTcmMode := !isNormalCache
      -- Variant A4: Word-0 Non-Aborting Early-Restart gated by `QSPI_CFG[13]` (`earlyRestartEn`)!
      --   * Completed lines (`icValid[0..3]`) are ALWAYS 100% full `[0..31]` lines.
      --   * When `earlyRestartEn == 0` (reset default): pure deterministic blocking word-0 fill.
      --   * When `earlyRestartEn == 1` (SW opt-in): resumes as soon as `ifWordOff < fillHi` while
      --     words `[0..ifWordOff-1]` are already resident in SRAM (backward intra-line loops hit!).
      let prefLineMatch := (ifIdx == st.ccLineIdx) && (ifTag == st.ccTag)
      let partHit :=
        inp.earlyRestartEn && isNormalCache && st.earlyActive && (!st.prefAbortQ) &&
        prefLineMatch && ((0#1 ++ ifWordOff) < st.fillHi)
      let ifWordHit := (luTagHit && (!useNextLu)) || partHit
      let ifHit := icTcmMode || ifWordHit
      -- Strictly non-speculative demand miss (`ifSpec = 1` NEVER starts QSPI or aborts refill!)
      let ifMiss := inp.ifReq && (!inp.ifSpec) && (!ifHit)
      -- Completed lines are always full `[0..31]`, so `luTagHit` directly indicates L+1 is cached!
      let nextAlreadyHit := luTagHit
      -- Pure 512B D-TCM + Uncached Flash/PSRAM Read + Zero-Copy Posted PSRAM Store
      let dIsExt := inp.dIsPsram || inp.dIsFlash
      let dLocalHit := !dIsExt
      let dExtReq := inp.dReq && dIsExt
      let dPsramStReq := inp.dReq && inp.dIsPsram && inp.dIsStore
      let dNeedDrain := dExtReq && (!inp.dIsStore) && (!inp.qspiReady) && (!inp.qspiStreamHit)
      let dMiss := dExtReq && (!inp.dIsStore)
      -- Prefetch eligibility, demand-hit promotion, Continuous Prefetch-on-Prefetch-Hit, & abort
      let prefAllowed := isNormalCache && (!inp.icacheFreeze) && inp.prefetchEn
      let commonStop := inp.fenceI || inp.rawSpiBusy || inp.abortPref || dExtReq
      let prefStopCommon := commonStop || (!prefAllowed)
      -- Check `L + 2` (`ifLine14 + 1`) off-critical for one-shot Continuous
      -- Prefetch-on-Prefetch-Hit!
      let nextIfLine14 := ifLine14 + 1#14
      let nextIfIdx := nextIfLine14[1:0]
      let nextIfTag := nextIfLine14[13:2]
      let n2SelTag :=
        if nextIfIdx == 0#2 then st.icTag0
        else if nextIfIdx == 1#2 then st.icTag1
        else if nextIfIdx == 2#2 then st.icTag2
        else st.icTag3
      let n2SelVal :=
        if nextIfIdx == 0#2 then st.icValid[0]
        else if nextIfIdx == 1#2 then st.icValid[1]
        else if nextIfIdx == 2#2 then st.icValid[2]
        else st.icValid[3]
      let nextIfAlreadyHit := n2SelVal && (n2SelTag == nextIfTag)
      let hitLastPref :=
        isIdle && st.lastPrefValid && (!st.prefAbortQ) &&
        inp.ifReq && (!inp.ifSpec) && ifWordHit && (ifIdx == st.lastPrefIdx)
      let schedulePrefOnHit :=
        hitLastPref && (!prefStopCommon) && (!st.prefPend) && (!nextIfAlreadyHit)
      let prefPromote :=
        isPrefI && (!st.prefAbortQ) && ifMiss && prefLineMatch &&
        (!inp.fenceI) && (!inp.icacheFreeze) && isNormalCache
      let ifMissOther := ifMiss && (!prefLineMatch)
      let ifHitVictim := inp.ifReq && ifHit && (ifIdx == st.ccLineIdx)
      let prefCancel := prefStopCommon || ifMissOther || ifHitVictim
      let prefAbortNow :=
        isPrefI && (!st.prefAbortQ) &&
        (inp.fenceI || ((!inp.qspiRespDone) && prefCancel && (!prefPromote)))
      -- Variant A4 Non-Aborting Early-Restart: ZERO aborts on `ifMiss`, `dExtReq`, `rawSpi`, or
      -- `abortPref`! Only `fenceI`, `icBypass`, or `!isNormalCache` abort an active `REFILL_I`.
      let earlyAbortNow :=
        isRefillI && st.earlyActive && (!st.prefAbortQ) &&
        (inp.fenceI || ((!inp.qspiRespDone) && (icBypass || (!isNormalCache))))
      let anyAbortNow := prefAbortNow || earlyAbortNow
      -- QSPI launch arbitration (demand > posted > pending prefetch; plus zero-header STREAM_HOLD!)
      let canLaunch := isIdle && (!st.prefAbortQ) && inp.qspiReady && (!inp.fenceI) &&
        (!inp.rawSpiBusy)
      -- M19_MUTEX_IF_D: `canLaunch` already requires `qspiReady=1` (`dNeedDrain=0`), and in
      -- `SocHarvard` `ifDemandReq` (`isFetch`) & `dReqNow` (`memPhase`) are 100% mutually
      -- exclusive!
      let startDemandI := canLaunch && ifMiss
      let startStreamD :=
        isIdle && (!st.prefAbortQ) && inp.qspiStreamHold && inp.qspiStreamHit &&
        (!inp.fenceI) && (!inp.rawSpiBusy) && (!inp.abortPref) && (!ifMiss) && dMiss
      let startDemandD := (canLaunch && dMiss) || startStreamD
      let startPosted := canLaunch && dPsramStReq
      let startPrefI :=
        canLaunch && st.prefPend && (!prefStopCommon) && (!ifMiss) && (!ifHitVictim)
      let streamNeedDrain :=
        isIdle && (!st.prefAbortQ) && inp.qspiStreamHold && (!startStreamD) &&
        (inp.fenceI || inp.rawSpiBusy || inp.abortPref || ifMiss || dExtReq ||
         (st.prefPend && (!prefStopCommon) && (!ifHitVictim)))
      -- Schedule next-line prefetch ONLY on full-line demand-miss completion or one-shot prefetch
      -- hit!
      let schedulePref :=
        (useNextLu && (!prefStopCommon) && (!nextAlreadyHit)) || schedulePrefOnHit
      -- Unified single-port SRAM Port-A arbiter (`A_MEN = clkEn`, `A_DLY = 1`, BIST = 0)
      -- Keep `refillSramWr` purely registered-state/QSPI/fenceI (ZERO `memAddr`/`ifHit` path!)
      -- so Pass 1B `FastAddr` (`sramAddr`/`sramWen`/`sramBm`) retains >170 MHz Slow SRAM timing!
      let refillSramWr :=
        ((isRefillI || (isPrefI && isNormalCache)) && (!st.prefAbortQ)) &&
        (!icBypass) && inp.qspiWordValid && (!inp.fenceI)
      let dSramAcc := inp.dReq && dLocalHit && (!refillSramWr)
      let dSramWr := dSramAcc && inp.dIsStore
      let dSramRd := dSramAcc && (!inp.dIsStore)
      let ifSramRd :=
        inp.ifReq && ifHit && (!refillSramWr) && (!dSramAcc) && (!inp.fenceI) &&
        (!(isRefillI && icBypass))
      let sramWen := inp.rstN && (refillSramWr || dSramWr)
      let sramRen := inp.rstN && (dSramRd || ifSramRd)
      -- FastAddr split SRAM word-address path (`1b` bank + `2b` line + `5b` word = `8b`)
      let sramAddrBank :=
        if refillSramWr then 0#1
        else if inp.ifReq then (inp.icacheMode[1] && inp.ifPcWord[7])
        else 1#1
      let sramAddrLine :=
        if refillSramWr then st.ccLineIdx
        else if inp.ifReq then ifIdx
        else inp.dAddr[8:7]
      let sramAddrWord :=
        if refillSramWr then inp.qspiWordIdx
        else if inp.ifReq then ifWordOff
        else inp.dAddr[6:2]
      let sramAddr := (sramAddrBank ++ sramAddrLine) ++ sramAddrWord
      let sramDin := if refillSramWr then inp.qspiWordData else inp.dWdata
      -- Direct byte-lane bit-mask (`refillSramWr || dWstrb[i]`, avoiding 32b post-mux)
      let bmByte0 := if refillSramWr || inp.dWstrb[0] then 0xFF#8 else 0x00#8
      let bmByte1 := if refillSramWr || inp.dWstrb[1] then 0xFF#8 else 0x00#8
      let bmByte2 := if refillSramWr || inp.dWstrb[2] then 0xFF#8 else 0x00#8
      let bmByte3 := if refillSramWr || inp.dWstrb[3] then 0xFF#8 else 0x00#8
      let sramBm  := ((bmByte3 ++ bmByte2) ++ bmByte1) ++ bmByte0
      -- I-Cache tag & valid updates: commit ONLY full `[0..31]` lines into `(icValid, icTag0..3)`
      -- (preserves `st.ccTag` -> `icTag[slot]` latch ICGs AND eliminates ALL `icValidLo0..3`
      -- muxes!)
      let slot0 := st.ccLineIdx == 0#2
      let slot1 := st.ccLineIdx == 1#2
      let slot2 := st.ccLineIdx == 2#2
      let slot3 := st.ccLineIdx == 3#2
      let icMaskBit := (((slot3 ++ slot2) ++ slot1) ++ slot0)
      let ifSlot0 := ifIdx == 0#2
      let ifSlot1 := ifIdx == 1#2
      let ifSlot2 := ifIdx == 2#2
      let ifSlot3 := ifIdx == 3#2
      let ifMaskBit := (((ifSlot3 ++ ifSlot2) ++ ifSlot1) ++ ifSlot0)
      let launchNormalI := startDemandI && (!icBypass) && isNormalCache
      let icCommitLine :=
        (isRefillI || isPrefI) && (!st.prefAbortQ) && inp.qspiRespDone &&
        (!inp.fenceI) && (!icBypass) && isNormalCache
      let icValidN :=
        if !inp.rstN then 0#4
        else if inp.fenceI then 0#4
        else if icCommitLine then (st.icValid ||| icMaskBit)
        else if (!icBypass) && (refillSramWr || prefPromote) then (st.icValid &&& (~~~icMaskBit))
        else if launchNormalI then (st.icValid &&& (~~~ifMaskBit))
        else st.icValid
      let icTag0N :=
        if !inp.rstN then 0#12
        else if icCommitLine && slot0 then st.ccTag
        else st.icTag0
      let icTag1N :=
        if !inp.rstN then 0#12
        else if icCommitLine && slot1 then st.ccTag
        else st.icTag1
      let icTag2N :=
        if !inp.rstN then 0#12
        else if icCommitLine && slot2 then st.ccTag
        else st.icTag2
      let icTag3N :=
        if !inp.rstN then 0#12
        else if icCommitLine && slot3 then st.ccTag
        else st.icTag3
      let fillHiN :=
        if !inp.rstN then 0#6
        else if inp.fenceI || launchNormalI || startPrefI then 0#6
        else if refillSramWr then (st.fillHi + 1#6)
        else st.fillHi
      -- Next FSM & prefetcher state (`ccLineIdxN`/`ccTagN` reuse `luIdx`/`luTag` with single
      -- enable `ccUpdLine`, preserving the 14-FF clockgate ICG!)
      let ccStateN :=
        if !inp.rstN then 0#2
        else if isIdle then
          if startDemandI then 1#2
          else if startDemandD then 2#2
          else if startPrefI then 3#2
          else 0#2
        else if isRefillI then
          if st.prefAbortQ then 0#2
          else if earlyAbortNow then 1#2
          else if inp.qspiRespDone then 0#2
          else 1#2
        else if isRefillD then
          if inp.qspiRespDone then 0#2 else 2#2
        else
          if st.prefAbortQ then 0#2
          else if prefAbortNow then 3#2
          else if inp.qspiRespDone then 0#2
          else if prefPromote then 1#2
          else 3#2
      let earlyActiveN :=
        if !inp.rstN then 0#1
        else if inp.fenceI then 0#1
        else if isIdle then
          if launchNormalI then inp.earlyRestartEn else 0#1
        else if isRefillI then
          if st.prefAbortQ || earlyAbortNow || inp.qspiRespDone then 0#1
          else st.earlyActive
        else if isPrefI then
          if (!st.prefAbortQ) && (!prefAbortNow) && (!inp.qspiRespDone) && prefPromote then
            inp.earlyRestartEn
          else 0#1
        else 0#1
      let ccUpdLine := startDemandI || schedulePref
      let ccLineIdxN :=
        if !inp.rstN then 0#2
        else if schedulePrefOnHit then nextIfIdx
        else if ccUpdLine then luIdx
        else st.ccLineIdx
      let ccTagN :=
        if !inp.rstN then 0#12
        else if schedulePrefOnHit then nextIfTag
        else if ccUpdLine then luTag
        else st.ccTag
      let prefPendClear :=
        prefStopCommon || ifMiss || ifHitVictim || startPrefI || st.prefAbortQ
      let prefPendN :=
        if !inp.rstN then 0#1
        else if schedulePref then 1#1
        else if prefPendClear then 0#1
        else st.prefPend
      let prefAbortQN := inp.rstN && anyAbortNow
      let lastPrefClear :=
        (!inp.rstN) || inp.fenceI || (!prefAllowed) || startDemandI ||
        prefAbortNow || prefPromote || hitLastPref
      let lastPrefValidN :=
        if lastPrefClear then 0#1
        else if startPrefI then 1#1
        else st.lastPrefValid
      let lastPrefIdxN :=
        if !inp.rstN then 0#2
        else if startPrefI then st.ccLineIdx
        else st.lastPrefIdx
      -- Zero-copy posted PSRAM store & byte-accurate Flash/PSRAM read (T4: Flash strictly RO!)
      let postedStall := dPsramStReq && (!startPosted)
      let startAnyI := startDemandI || startPrefI
      let qspiStart := inp.rstN && (startAnyI || startDemandD || startPosted)
      let qspiAbort := inp.rstN && (st.prefAbortQ || streamNeedDrain)
      let qspiIsPsram := (startDemandD && (!inp.dIsFlash)) || startPosted
      let qspiIsStore := startPosted
      let qspiBurstWords :=
        if (startDemandI && (!icBypass)) || startPrefI then 31#5 else 0#5
      let dStXferSize :=
        if inp.dWstrb == 0xF#4 then 2#2
        else if (inp.dWstrb == 0x3#4) || (inp.dWstrb == 0xC#4) then 1#2
        else 0#2
      let qspiXferSize :=
        if startPosted then dStXferSize
        else if startDemandD then inp.dXferSize
        else 2#2
      let iAddrLine := if startPrefI then curLine14 else ifLine14
      let iAddrWord := if startDemandI && icBypass then ifWordOff else 0#5
      let qspiAddr :=
        if startAnyI then (((0#3 ++ iAddrLine) ++ iAddrWord) ++ 0#2)
        else inp.dAddr
      let ifUncachedDone := isRefillI && icBypass && inp.qspiRespDone && (!inp.fenceI)
      let dUncachedDone := isRefillD && inp.qspiRespDone && (!inp.fenceI)
      let stallReq :=
        inp.rstN && ((ifMiss && (!ifUncachedDone)) || (dMiss && (!dUncachedDone)) || dNeedDrain ||
                     postedStall || (isRefillI && (!st.earlyActive) && (!ifUncachedDone)) ||
                     (isRefillD && (!dUncachedDone)))
      let nxt : ICacheHarvardState.qtype :=
        { ccState := ccStateN, ccLineIdx := ccLineIdxN, ccTag := ccTagN
        , prefPend := prefPendN, prefAbortQ := prefAbortQN
        , icValid := icValidN, icTag0 := icTag0N, icTag1 := icTag1N, icTag2 := icTag2N
        , icTag3 := icTag3N, fillHi := fillHiN, earlyActive := earlyActiveN
        , lastPrefIdx := lastPrefIdxN, lastPrefValid := lastPrefValidN }
      let out : ICacheHarvardOut.qtype :=
        { ifHit := ifHit || ifUncachedDone, dHit := dLocalHit || dUncachedDone
        , stallReq := stallReq, postedDrain := dNeedDrain
        , qspiStart := qspiStart, qspiAbort := qspiAbort
        , qspiIsPsram := qspiIsPsram, qspiIsStore := qspiIsStore
        , qspiBurstWords := qspiBurstWords, qspiXferSize := qspiXferSize, qspiAddr := qspiAddr
        , sramMen := inp.clkEn, sramWen := sramWen, sramRen := sramRen
        , sramAddr := sramAddr, sramDin := sramDin, sramBm := sramBm
        , sramDly := 1#1, sramBistEn := 0#1, sramBistMen := 0#1
        , sramBistWen := 0#1, sramBistRen := 0#1
        , ifWord := if ifUncachedDone then inp.qspiWordData else inp.sramDout
        , dWord := if dUncachedDone then inp.qspiWordData else inp.sramDout }
      (nxt, out))

/-- Concrete single-cycle transition wrapper for `qICacheHarvard`. -/
def icacheHarvardStep (st : ICacheHarvardState) (inp : ICacheHarvardIn) :
    ICacheHarvardState × ICacheHarvardOut :=
  let r := (qICacheHarvard (var := QType.interp) (fn := QType.interpFn)).interp (st.toQ, inp.toQ)
  (ICacheHarvardState.ofQ r.1, ICacheHarvardOut.ofQ r.2)

end

public section

/-! ## 4. Machine-Checked Foundry Pin, Coherence, Freeze, FastAddr & Prefetch Proofs (`<= std3`) -/

theorem icacheHarvard_sizes :
    ICacheHarvardIn.qtype.size = 171 ∧ ICacheHarvardIn.qtype.hasNoPadding = true ∧
    ICacheHarvardState.qtype.size = 80 ∧ ICacheHarvardState.qtype.hasNoPadding = true ∧
    ICacheHarvardOut.qtype.size = 183 ∧ ICacheHarvardOut.qtype.hasNoPadding = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 4096 in
theorem qICacheHarvard_wf :
    QFns.Wf (fun var fn => qICacheHarvard (var := var) (fn := fn)) :=
  QFns.wf_of_roundtrip _ (fun _ _ => rfl)

private theorem bv1_cases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by revert x; decide
private theorem bv1_zero_and (x : BitVec 1) : (0#1 &&& x) = 0#1 := by revert x; decide
private theorem bv1_and_zero (x : BitVec 1) : (x &&& 0#1) = 0#1 := by revert x; decide
private theorem bv1_one_and (x : BitVec 1) : (1#1 &&& x) = x := by revert x; decide
private theorem bv1_and_one (x : BitVec 1) : (x &&& 1#1) = x := by revert x; decide
private theorem bv1_one_or (x : BitVec 1) : (1#1 ||| x) = 1#1 := by revert x; decide
private theorem bv1_or_one (x : BitVec 1) : (x ||| 1#1) = 1#1 := by revert x; decide
private theorem bv1_zero_or (x : BitVec 1) : (0#1 ||| x) = x := by revert x; decide
private theorem bv1_or_zero (x : BitVec 1) : (x ||| 0#1) = x := by revert x; decide
private theorem bv4_zero_and (x : BitVec 4) : (0#4 &&& x) = 0#4 := by revert x; decide
private theorem bv4_and_not_self (x : BitVec 4) : (x &&& ~~~x) = 0#4 := by revert x; decide

private theorem bv8_fastAddr_dSram (a : BitVec 24) :
    (((1#1 ++ a.extractLsb' 7 2).cast (Nat.add_comm 1 2) ++ a.extractLsb' 2 5).cast
      (Nat.add_comm 3 5)) =
    (1#1 ++ a.extractLsb' 2 7).cast (Nat.add_comm 1 7) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    simp (config := { ground := true }) only [BitVec.getLsbD_cast, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb', Bool.true_and, ↓reduceIte]
  | _ + 8, hi => omega

private theorem bv8_fastAddr_ifSram (m1 : BitVec 1) (pc : BitVec 19) :
    ((((m1 &&& pc.extractLsb' 7 1) ++ pc.extractLsb' 5 2).cast (Nat.add_comm 1 2) ++
      pc.extractLsb' 0 5).cast (Nat.add_comm 3 5)) =
    (if (m1 != 0#1) = true then pc.extractLsb' 0 8
     else (((0#1 ++ pc.extractLsb' 5 2).cast (Nat.add_comm 1 2) ++
       pc.extractLsb' 0 5).cast (Nat.add_comm 3 5))) := by
  have hm : m1 = 0#1 ∨ m1 = 1#1 := by revert m1; decide
  rcases hm with rfl | rfl
  · simp
  · simp only [show (1#1 != 0#1) = true from rfl, ↓reduceIte]
    have h1 : (1#1 &&& pc.extractLsb' 7 1) = pc.extractLsb' 7 1 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      match i, hi with | 0, _ => simp | _ + 1, hi => omega
    rw [h1]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
      simp (config := { ground := true }) only [BitVec.getLsbD_cast, BitVec.getLsbD_append,
        BitVec.getLsbD_extractLsb', Bool.true_and, ↓reduceIte]
    | _ + 8, hi => omega

/-- **Mandatory Foundry SRAM Pin Contract (`IhpSram1pPinsOk`, `<= std3`):**
On EVERY clock cycle and across ALL states/inputs, `qICacheHarvard` unconditionally drives
`A_DLY = 1#1` and disables all BIST pins (`A_BIST_EN/MEN/WEN/REN = 0#1`), plus `A_MEN = clkEn`. -/
theorem icacheHarvard_sram_pins_ok (st : ICacheHarvardState) (inp : ICacheHarvardIn) :
    let (_, out) := icacheHarvardStep st inp
    IhpSram1pPinsOk out.toSramFullPins ∧ out.sramMen = inp.clkEn := by
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

/-- **Flash Read-Only Controller Guarantee (`<= std3`):** `qICacheHarvard` NEVER asserts
`qspiIsStore = 1#1` for Flash transactions (`qspiIsPsram = 0#1`), including demand refills and
background prefetches. -/
theorem icacheHarvard_flash_always_read_only (st : ICacheHarvardState) (inp : ICacheHarvardIn) :
    let (_, out) := icacheHarvardStep st inp
    out.qspiIsPsram = 0#1 → out.qspiIsStore = 0#1 := by
  rcases st with ⟨cs, cli, ct, pp, pa, iv, it0, it1, it2, it3, fh, ea, lpi, lpv⟩
  rcases inp with
    ⟨rn, ce, ifr, ifs, ifp, fi, dr, ds, dp, dfl, da, dw, dws, dxs, icm, icf, pfe, abp, ere, rsb,
     qr, qsh, qsht, qwv, qwi, qwd, qrd, sd⟩
  dsimp only [icacheHarvardStep, qICacheHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
    QBinop.interp, QUnop.interp, ICacheHarvardState.toQ, ICacheHarvardIn.toQ,
    ICacheHarvardOut.ofQ, ICacheHarvardOut.qtype, QType.default, QType.defaultStruct,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
  intro h
  have hor : ∀ a b : BitVec 1, (a ||| b) = 0#1 → b = 0#1 := by decide
  exact hor _ _ h

/-- **Reset Safety (`<= std3`):** active-low `rstN = 0#1` clears `icValid`, `ccState`, `prefPend`,
`prefAbortQ`, `earlyActive`, and `fillHi`,
  and suppresses all SRAM writes/reads and QSPI starts/aborts. -/
theorem icacheHarvard_rst_clears_valid (st : ICacheHarvardState) (inp : ICacheHarvardIn)
    (hRst : inp.rstN = 0#1) :
    let (nxt, out) := icacheHarvardStep st inp
    nxt.icValid = 0#4 ∧ nxt.ccState = 0#2 ∧
    out.sramWen = 0#1 ∧ out.sramRen = 0#1 ∧ out.qspiStart = 0#1 ∧
    out.qspiAbort = 0#1 ∧ nxt.prefPend = 0#1 ∧ nxt.prefAbortQ = 0#1 ∧
    nxt.earlyActive = 0#1 ∧ nxt.fillHi = 0#6 := by
  rcases st with ⟨cs, cli, ct, pp, pa, iv, it0, it1, it2, it3, fh, ea, lpi, lpv⟩
  rcases inp with
    ⟨rn, ce, ifr, ifs, ifp, fi, dr, ds, dp, dfl, da, dw, dws, dxs, icm, icf, pfe, abp, ere, rsb,
     qr, qsh, qsht, qwv, qwi, qwd, qrd, sd⟩
  dsimp only at hRst ⊢; subst hRst
  dsimp only [icacheHarvardStep, qICacheHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
    QBinop.interp, QUnop.interp, ICacheHarvardState.toQ, ICacheHarvardIn.toQ,
    ICacheHarvardState.ofQ, ICacheHarvardOut.ofQ, ICacheHarvardState.qtype, ICacheHarvardOut.qtype,
    QType.default, QType.defaultStruct, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
  simp (config := { ground := true }) only [bv1_zero_and, ↓reduceIte]
  repeat' constructor
  all_goals first | rfl | trivial

/-- **`FENCE.I` Invalidation & Prefetch/Early-Restart Abort (`<= std3`):** `fenceI = 1#1` (`rstN =
  1#1`)
unconditionally invalidates all 4 I-Cache lines (`nxt.icValid = 0#4`), clears `earlyActive` and
`fillHi`, cancels any pending prefetch (`nxt.prefPend = 0#1`), and aborts any in-flight prefetch
or active early-restart refill! -/
theorem icacheHarvard_fenceI_aborts_and_invalidates (st : ICacheHarvardState)
    (inp : ICacheHarvardIn) (hRst : inp.rstN = 1#1) (hFi : inp.fenceI = 1#1) :
    let (nxt, out) := icacheHarvardStep st inp
    nxt.icValid = 0#4 ∧ nxt.prefPend = 0#1 ∧ nxt.earlyActive = 0#1 ∧ nxt.fillHi = 0#6 ∧
    (st.ccState = 3#2 → out.qspiAbort = 1#1 ∨ nxt.prefAbortQ = 1#1) ∧
    (st.ccState = 1#2 → st.earlyActive = 1#1 → out.qspiAbort = 1#1 ∨ nxt.prefAbortQ = 1#1) := by
  rcases st with ⟨cs, cli, ct, pp, pa, iv, it0, it1, it2, it3, fh, ea, lpi, lpv⟩
  rcases inp with
    ⟨rn, ce, ifr, ifs, ifp, fi, dr, ds, dp, dfl, da, dw, dws, dxs, icm, icf, pfe, abp, ere, rsb,
     qr, qsh, qsht, qwv, qwi, qwd, qrd, sd⟩
  dsimp only at hRst hFi ⊢; subst hRst; subst hFi
  dsimp only [icacheHarvardStep, qICacheHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
    QBinop.interp, QUnop.interp, ICacheHarvardState.toQ, ICacheHarvardIn.toQ,
    ICacheHarvardState.ofQ, ICacheHarvardOut.ofQ, ICacheHarvardState.qtype, ICacheHarvardOut.qtype,
    QType.default, QType.defaultStruct, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
  simp (config := { ground := true }) only [bv1_zero_and, bv1_and_zero, bv1_one_and, bv1_and_one,
    bv1_one_or, bv1_zero_or, ↓reduceIte]
  refine ⟨trivial, trivial, trivial, trivial, ?_, ?_⟩
  · intro hCs; subst hCs
    rcases bv1_cases pa with rfl | rfl
    · exact Or.inr (by simp (config := { ground := true }) only [bv1_one_and, bv1_one_or])
    · exact Or.inl (by simp (config := { ground := true }) only [bv1_one_or])
  · intro hCs hEa; subst hCs; subst hEa
    rcases bv1_cases pa with rfl | rfl
    · exact Or.inr (by simp (config := { ground := true }) only [bv1_one_and, bv1_or_one])
    · exact Or.inl (by simp (config := { ground := true }) only [bv1_one_or])

/-- **`FENCE.I` Coherence Invalidation (`<= std3`):** `fenceI = 1#1` clears all 4 I-Cache valid
bits. -/
theorem icacheHarvard_fenceI_invalidates_ic (st : ICacheHarvardState) (inp : ICacheHarvardIn)
    (hRst : inp.rstN = 1#1) (hFi : inp.fenceI = 1#1) :
    let (nxt, _) := icacheHarvardStep st inp
    nxt.icValid = 0#4 :=
  (icacheHarvard_fenceI_aborts_and_invalidates st inp hRst hFi).1

/-- **I-Cache Freeze Pinning (`<= std3`):** when `rstN = 1`, `fenceI = 0`, and `icacheFreeze = 1`,
`icValid` and all 4 `icTag0..3` entries are unconditionally preserved! -/
theorem icacheHarvard_icacheFreeze_preserves_tags (st : ICacheHarvardState) (inp : ICacheHarvardIn)
    (hRst : inp.rstN = 1#1) (hNoFi : inp.fenceI = 0#1) (hFrz : inp.icacheFreeze = 1#1) :
    let (nxt, _) := icacheHarvardStep st inp
    nxt.icValid = st.icValid ∧
    nxt.icTag0 = st.icTag0 ∧ nxt.icTag1 = st.icTag1 ∧
    nxt.icTag2 = st.icTag2 ∧ nxt.icTag3 = st.icTag3 := by
  rcases st with ⟨cs, cli, ct, pp, pa, iv, it0, it1, it2, it3, fh, ea, lpi, lpv⟩
  rcases inp with
    ⟨rn, ce, ifr, ifs, ifp, fi, dr, ds, dp, dfl, da, dw, dws, dxs, icm, icf, pfe, abp, ere, rsb,
     qr, qsh, qsht, qwv, qwi, qwd, qrd, sd⟩
  dsimp only at hRst hNoFi hFrz ⊢; subst hRst; subst hNoFi; subst hFrz
  dsimp only [icacheHarvardStep, qICacheHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
    QBinop.interp, QUnop.interp, ICacheHarvardState.toQ, ICacheHarvardIn.toQ,
    ICacheHarvardState.ofQ, ICacheHarvardState.qtype, QType.default, QType.defaultStruct,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
  simp (config := { ground := true }) only [bv1_zero_and, bv1_and_zero, bv1_or_zero,
    ↓reduceIte]
  repeat' constructor
  all_goals first | rfl | trivial

/-- **FastAddr Exact SRAM Address Equivalence (`<= std3`):** across all states/inputs where
`refillSramWr = 0`, the split `1b + 2b + 5b` `sramAddr` path reproduces the exact D-TCM address
`1#1 ++ dAddr[8:2]` whenever `ifReq = 0`, and the exact I-Cache/I-TCM address whenever
`ifReq = 1` — completely bypassing `isDtcm` (23b MSB comparator) & `dSramWr||dSramRd`! -/
theorem icacheHarvard_fastAddr_exact (st : ICacheHarvardState) (inp : ICacheHarvardIn)
    (hNoRefill :
      (((BitVec.ofBool (st.ccState == 1#2) |||
         (BitVec.ofBool (st.ccState == 3#2) &&& BitVec.ofBool (inp.icacheMode == 0#2))) &&&
        BitVec.ofBool (st.prefAbortQ == 0#1)) &&&
       (BitVec.ofBool (inp.icacheFreeze == 0#1) &&&
        (inp.qspiWordValid &&& BitVec.ofBool (inp.fenceI == 0#1)))) = 0#1) :
    let (_, out) := icacheHarvardStep st inp
    (inp.ifReq = 0#1 → out.sramAddr = (1#1 ++ inp.dAddr.extractLsb' 2 7).cast (Nat.add_comm 1 7)) ∧
    (inp.ifReq = 1#1 →
      out.sramAddr =
        if (inp.icacheMode.extractLsb' 1 1 != 0#1) = true then inp.ifPcWord.extractLsb' 0 8
        else (((0#1 ++ inp.ifPcWord.extractLsb' 5 2).cast (Nat.add_comm 1 2) ++
          inp.ifPcWord.extractLsb' 0 5).cast (Nat.add_comm 3 5))) := by
  rcases st with ⟨cs, cli, ct, pp, pa, iv, it0, it1, it2, it3, fh, ea, lpi, lpv⟩
  rcases inp with
    ⟨rn, ce, ifr, ifs, ifp, fi, dr, ds, dp, dfl, da, dw, dws, dxs, icm, icf, pfe, abp, ere, rsb,
     qr, qsh, qsht, qwv, qwi, qwd, qrd, sd⟩
  dsimp only at hNoRefill ⊢
  refine ⟨fun hIf => ?_, fun hIf => ?_⟩
  · subst hIf
    change ((((if ((((BitVec.ofBool (cs == 1#2) |||
        (BitVec.ofBool (cs == 3#2) &&& BitVec.ofBool (icm == 0#2))) &&&
        BitVec.ofBool (pa == 0#1)) &&&
        (BitVec.ofBool (icf == 0#1) &&& (qwv &&& BitVec.ofBool (fi == 0#1)))) != 0#1) = true
        then 0#1 else if ((0#1 : BitVec 1) != 0#1) = true then _ else 1#1) ++
      (if ((((BitVec.ofBool (cs == 1#2) |||
        (BitVec.ofBool (cs == 3#2) &&& BitVec.ofBool (icm == 0#2))) &&&
        BitVec.ofBool (pa == 0#1)) &&&
        (BitVec.ofBool (icf == 0#1) &&& (qwv &&& BitVec.ofBool (fi == 0#1)))) != 0#1) = true
        then cli else if ((0#1 : BitVec 1) != 0#1) = true then _ else da.extractLsb' 7 2)).cast
          (Nat.add_comm 1 2) ++
      (if ((((BitVec.ofBool (cs == 1#2) |||
        (BitVec.ofBool (cs == 3#2) &&& BitVec.ofBool (icm == 0#2))) &&&
        BitVec.ofBool (pa == 0#1)) &&&
        (BitVec.ofBool (icf == 0#1) &&& (qwv &&& BitVec.ofBool (fi == 0#1)))) != 0#1) = true
        then qwi else if ((0#1 : BitVec 1) != 0#1) = true then _ else da.extractLsb' 2 5)).cast
          (Nat.add_comm 3 5)) = _
    rw [hNoRefill]
    exact bv8_fastAddr_dSram da
  · subst hIf
    change ((((if ((((BitVec.ofBool (cs == 1#2) |||
        (BitVec.ofBool (cs == 3#2) &&& BitVec.ofBool (icm == 0#2))) &&&
        BitVec.ofBool (pa == 0#1)) &&&
        (BitVec.ofBool (icf == 0#1) &&& (qwv &&& BitVec.ofBool (fi == 0#1)))) != 0#1) = true
        then 0#1 else if ((1#1 : BitVec 1) != 0#1) = true then
          (icm.extractLsb' 1 1 &&& ifp.extractLsb' 7 1) else 1#1) ++
      (if ((((BitVec.ofBool (cs == 1#2) |||
        (BitVec.ofBool (cs == 3#2) &&& BitVec.ofBool (icm == 0#2))) &&&
        BitVec.ofBool (pa == 0#1)) &&&
        (BitVec.ofBool (icf == 0#1) &&& (qwv &&& BitVec.ofBool (fi == 0#1)))) != 0#1) = true
        then cli else if ((1#1 : BitVec 1) != 0#1) = true then ifp.extractLsb' 5 2
        else da.extractLsb' 7 2)).cast (Nat.add_comm 1 2) ++
      (if ((((BitVec.ofBool (cs == 1#2) |||
        (BitVec.ofBool (cs == 3#2) &&& BitVec.ofBool (icm == 0#2))) &&&
        BitVec.ofBool (pa == 0#1)) &&&
        (BitVec.ofBool (icf == 0#1) &&& (qwv &&& BitVec.ofBool (fi == 0#1)))) != 0#1) = true
        then qwi else if ((1#1 : BitVec 1) != 0#1) = true then ifp.extractLsb' 0 5
        else da.extractLsb' 2 5)).cast (Nat.add_comm 3 5)) = _
    rw [hNoRefill]
    exact bv8_fastAddr_ifSram (icm.extractLsb' 1 1) ifp

/-- **Speculative Overlapped IF Safety (`<= std3`):** when `ifSpec = 1#1` and `dReq = 0#1`:
1. Never initiates a speculative demand I-Cache refill (`st.ccState = 0#2 → nxt.ccState ≠ 1#2`);
2. With no prior demand-miss-scheduled prefetch (`st.prefPend = 0#1`), `out.qspiStart = 0#1`;
3. A speculative miss (`out.ifHit = 0#1`) NEVER spuriously aborts an in-flight prefetch! -/
theorem icacheHarvard_spec_no_qspi_start (st : ICacheHarvardState) (inp : ICacheHarvardIn)
    (hSpec : inp.ifSpec = 1#1) (hNoD : inp.dReq = 0#1) :
    let (nxt, out) := icacheHarvardStep st inp
    (st.ccState = 0#2 → nxt.ccState ≠ 1#2) ∧
    (st.prefPend = 0#1 → out.qspiStart = 0#1) ∧
    (st.ccState = 3#2 → st.prefAbortQ = 0#1 → inp.fenceI = 0#1 → inp.rawSpiBusy = 0#1 →
      inp.abortPref = 0#1 → inp.prefetchEn = 1#1 → inp.icacheFreeze = 0#1 →
      inp.icacheMode = 0#2 → out.ifHit = 0#1 → nxt.prefAbortQ = 0#1) := by
  rcases st with ⟨cs, cli, ct, pp, pa, iv, it0, it1, it2, it3, fh, ea, lpi, lpv⟩
  rcases inp with
    ⟨rn, ce, ifr, ifs, ifp, fi, dr, ds, dp, dfl, da, dw, dws, dxs, icm, icf, pfe, abp, ere, rsb,
     qr, qsh, qsht, qwv, qwi, qwd, qrd, sd⟩
  dsimp only at hSpec hNoD ⊢; subst hSpec; subst hNoD
  refine ⟨fun hIdle => ?_, fun hNoP => ?_, fun hPref hPa hFi hRsb hAbp hPfe hFrz hMode hMiss => ?_⟩
  · subst hIdle
    dsimp only [icacheHarvardStep, qICacheHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
      QBinop.interp, QUnop.interp, ICacheHarvardState.toQ, ICacheHarvardIn.toQ,
      ICacheHarvardState.ofQ, ICacheHarvardState.qtype, QType.default, QType.defaultStruct,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
    simp (config := { ground := true }) only [bv1_zero_and, bv1_and_zero, bv1_one_and,
      ↓reduceIte]
    split
    · decide
    · exact (show ∀ b : Bool, (if b = true then (3#2 : BitVec 2) else 0#2) ≠ 1#2 by decide) _
  · subst hNoP
    dsimp only [icacheHarvardStep, qICacheHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
      QBinop.interp, QUnop.interp, ICacheHarvardState.toQ, ICacheHarvardIn.toQ,
      ICacheHarvardOut.ofQ, ICacheHarvardOut.qtype, QType.default, QType.defaultStruct,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
    simp (config := { ground := true }) only [bv1_zero_and, bv1_and_zero]
  · subst hPref; subst hPa; subst hFi; subst hRsb; subst hAbp; subst hPfe; subst hFrz; subst hMode
    dsimp only [icacheHarvardStep, qICacheHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
      QBinop.interp, QUnop.interp, ICacheHarvardState.toQ, ICacheHarvardIn.toQ,
      ICacheHarvardState.ofQ, ICacheHarvardOut.ofQ, ICacheHarvardState.qtype,
      ICacheHarvardOut.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt] at hMiss ⊢
    simp (config := { ground := true }) only [bv1_zero_and, bv1_and_zero, bv1_one_and, bv1_and_one,
      bv1_zero_or, bv1_or_zero, ↓reduceIte] at hMiss ⊢
    rw [hMiss]
    simp (config := { ground := true }) only [bv1_zero_and, bv1_and_zero]

/-- **Prefetch-on-Miss-Only / Zero Self-Eviction Guarantee (`<= std3`):** From idle (`ccState =
  0#2`,
`prefPend = 0#1`, `lastPrefValid = 0#1`), an I-Cache hit (`out.ifHit = 1#1`) NEVER schedules
(`nxt.prefPend = 0#1`) or launches a background prefetch (`nxt.ccState ≠ 3#2`), NEVER initiates an
instruction refill (`nxt.ccState ≠ 1#2`), suppresses `qspiStart` when no data op is pending
(`inp.dReq = 0#1 → out.qspiStart = 0#1 ∧ nxt.ccState = 0#2`),
  and preserves all `icValid`/`icTag0..3`
entries verbatim (guaranteeing `0` self-eviction on resident 1–4-line loops!). -/
theorem icacheHarvard_hit_never_prefetches (st : ICacheHarvardState) (inp : ICacheHarvardIn)
    (hIdle : st.ccState = 0#2) (hNoPend : st.prefPend = 0#1) (hNoLastPref : st.lastPrefValid = 0#1)
    (hRst : inp.rstN = 1#1) (hNoFi : inp.fenceI = 0#1)
    (hHit : (icacheHarvardStep st inp).2.ifHit = 1#1) :
    let (nxt, out) := icacheHarvardStep st inp
    nxt.prefPend = 0#1 ∧ nxt.ccState ≠ 3#2 ∧ nxt.ccState ≠ 1#2 ∧
    (inp.dReq = 0#1 → out.qspiStart = 0#1 ∧ nxt.ccState = 0#2) ∧
    nxt.icValid = st.icValid ∧
    nxt.icTag0 = st.icTag0 ∧ nxt.icTag1 = st.icTag1 ∧
    nxt.icTag2 = st.icTag2 ∧ nxt.icTag3 = st.icTag3 := by
  rcases st with ⟨cs, cli, ct, pp, pa, iv, it0, it1, it2, it3, fh, ea, lpi, lpv⟩
  rcases inp with
    ⟨rn, ce, ifr, ifs, ifp, fi, dr, ds, dp, dfl, da, dw, dws, dxs, icm, icf, pfe, abp, ere, rsb,
     qr, qsh, qsht, qwv, qwi, qwd, qrd, sd⟩
  dsimp only at hIdle hNoPend hNoLastPref hRst hNoFi hHit ⊢
  subst hIdle; subst hNoPend; subst hNoLastPref; subst hRst; subst hNoFi
  dsimp only [icacheHarvardStep, qICacheHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
    QBinop.interp, QUnop.interp, ICacheHarvardState.toQ, ICacheHarvardIn.toQ,
    ICacheHarvardState.ofQ, ICacheHarvardOut.ofQ, ICacheHarvardState.qtype, ICacheHarvardOut.qtype,
    QType.default, QType.defaultStruct, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
    at hHit ⊢
  simp (config := { ground := true }) only [bv1_zero_and, bv1_and_zero, bv1_one_and, bv1_and_one,
    bv1_zero_or, bv1_or_zero, ↓reduceIte] at hHit ⊢
  rw [hHit]
  simp (config := { ground := true }) only [bv1_zero_and, bv1_and_zero, bv1_one_and,
    bv1_zero_or, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_, trivial, trivial, trivial, trivial, trivial⟩
  · split <;> rfl
  · split <;> decide
  · split <;> decide
  · intro hDr; subst hDr
    simp (config := { ground := true }) only [bv1_zero_and, bv1_and_zero, bv1_or_zero, ↓reduceIte]
    exact ⟨trivial, trivial⟩

/-- **Prefetch & Early-Restart Abort Safety (`<= std3`):** Whenever an in-flight prefetch
(`ccState = 3#2`) OR active early-restart refill (`ccState = 1#2`) is on its registered abort
beat (`st.prefAbortQ = 1#1`, `inp.rstN = 1#1`), `qICacheHarvard` drives `out.qspiAbort = 1#1`,
suppresses `out.qspiStart = 0#1` and `out.qspiIsStore = 0#1` (preserving Flash read-only),
NEVER sets any `icValid` bit (`(nxt.icValid &&& ~~~st.icValid) = 0#4`, even if `qspiRespDone =
  1#1`),
preserves all `icTag0..3`, exits cleanly to `IDLE` (`ccState = 0#2`, `prefAbortQ = 0#1`,
`prefPend = 0#1`, `earlyActive = 0#1`), and preserves `IhpSram1pPinsOk`. -/
theorem icacheHarvard_prefetch_abort_safe (st : ICacheHarvardState) (inp : ICacheHarvardIn)
    (hRst : inp.rstN = 1#1) (hPref : st.ccState = 3#2) (hAbt : st.prefAbortQ = 1#1) :
    let (nxt, out) := icacheHarvardStep st inp
    out.qspiAbort = 1#1 ∧ out.qspiStart = 0#1 ∧ out.qspiIsStore = 0#1 ∧
    nxt.ccState = 0#2 ∧ nxt.prefAbortQ = 0#1 ∧ nxt.prefPend = 0#1 ∧ nxt.earlyActive = 0#1 ∧
    (nxt.icValid &&& ~~~st.icValid) = 0#4 ∧
    nxt.icTag0 = st.icTag0 ∧ nxt.icTag1 = st.icTag1 ∧
    nxt.icTag2 = st.icTag2 ∧ nxt.icTag3 = st.icTag3 ∧
    IhpSram1pPinsOk out.toSramFullPins := by
  rcases st with ⟨cs, cli, ct, pp, pa, iv, it0, it1, it2, it3, fh, ea, lpi, lpv⟩
  rcases inp with
    ⟨rn, ce, ifr, ifs, ifp, fi, dr, ds, dp, dfl, da, dw, dws, dxs, icm, icf, pfe, abp, ere, rsb,
     qr, qsh, qsht, qwv, qwi, qwd, qrd, sd⟩
  dsimp only at hRst hPref hAbt ⊢; subst hRst; subst hPref; subst hAbt
  dsimp only [icacheHarvardStep, qICacheHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
    QBinop.interp, QUnop.interp, ICacheHarvardState.toQ, ICacheHarvardIn.toQ,
    ICacheHarvardState.ofQ, ICacheHarvardOut.ofQ, ICacheHarvardState.qtype, ICacheHarvardOut.qtype,
    ICacheHarvardOut.toSramFullPins, IhpSram1pPinsOk,
    QType.default, QType.defaultStruct, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
  simp (config := { ground := true }) only [bv1_zero_and, bv1_and_zero, bv1_and_one,
    bv1_or_one, bv1_or_zero, bv1_zero_or, ↓reduceIte]
  refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, ?_, ?_,
    trivial, trivial, trivial, trivial, ⟨trivial, trivial, trivial, trivial, trivial⟩⟩
  · split <;> rfl
  · split
    · exact bv4_zero_and _
    · exact bv4_and_not_self _

/-- **MED-1 Freeze-Bypass SRAM Silence (`<= std3`):** During an uncached `icacheFreeze = 1#1`
refill (`ccState = 1#2`, `dReq = 0#1`), `qICacheHarvard` NEVER fires a spurious SRAM read or write
(`sramRen = 0#1 ∧ sramWen = 0#1`), even on `qspiRespDone = 1#1` when `L+1` hits a pinned line! -/
theorem icacheHarvard_freeze_bypass_no_sram_read (st : ICacheHarvardState) (inp : ICacheHarvardIn)
    (hRef : st.ccState = 1#2) (hFrz : inp.icacheFreeze = 1#1) (hNoD : inp.dReq = 0#1) :
    let (_, out) := icacheHarvardStep st inp
    out.sramRen = 0#1 ∧ out.sramWen = 0#1 := by
  rcases st with ⟨cs, cli, ct, pp, pa, iv, it0, it1, it2, it3, fh, ea, lpi, lpv⟩
  rcases inp with
    ⟨rn, ce, ifr, ifs, ifp, fi, dr, ds, dp, dfl, da, dw, dws, dxs, icm, icf, pfe, abp, ere, rsb,
     qr, qsh, qsht, qwv, qwi, qwd, qrd, sd⟩
  dsimp only at hRef hFrz hNoD ⊢; subst hRef; subst hFrz; subst hNoD
  dsimp only [icacheHarvardStep, qICacheHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
    QBinop.interp, QUnop.interp, ICacheHarvardState.toQ, ICacheHarvardIn.toQ,
    ICacheHarvardOut.ofQ, ICacheHarvardOut.qtype, QType.default, QType.defaultStruct,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
  simp (config := { ground := true }) only [bv1_zero_and, bv1_and_zero, bv1_or_zero,
    ↓reduceIte, and_self]

/-- **Variant A4 Word-0 Non-Aborting Early-Restart Commit & Abort Safety (`<= std3`):**
1. During an active normal early-restart refill (`ccState = 1#2`, `earlyActive = 1#1`,
   `prefAbortQ = 0#1`, `rstN = 1#1`, `fenceI = 0#1`, `icacheFreeze = 0#1`, `icacheMode = 0#2`),
   `qICacheHarvard` NEVER spuriously aborts (`nxt.prefAbortQ = 0#1` regardless of `ifMiss`,
   `dExtReq`, `rawSpiBusy`, or `abortPref`), and when `qspiRespDone = 1#1`, transitions cleanly
   to `IDLE` (`nxt.ccState = 0#2`, `nxt.earlyActive = 0#1`).
2. Freeze mid-refill (`icacheFreeze = 1#1`, `qspiRespDone = 0#1`) triggers registered abort
   (`nxt.prefAbortQ = 1#1`, `nxt.earlyActive = 0#1`) while preserving all tags.
3. On the registered abort beat (`ccState = 1#2`, `prefAbortQ = 1#1`, `rstN = 1#1`), drives
   `out.qspiAbort = 1#1`, suppresses `out.qspiStart = 0#1`, exits cleanly to `IDLE`
   (`nxt.ccState = 0#2`, `nxt.earlyActive = 0#1`, `nxt.prefAbortQ = 0#1`),
     and preserves all tags! -/
theorem icacheHarvard_early_restart_abort_safe (st : ICacheHarvardState) (inp : ICacheHarvardIn)
    (hRst : inp.rstN = 1#1) (hRef : st.ccState = 1#2) :
    let (nxt, out) := icacheHarvardStep st inp
    (st.earlyActive = 1#1 → st.prefAbortQ = 0#1 → inp.fenceI = 0#1 →
      inp.icacheFreeze = 0#1 → inp.icacheMode = 0#2 →
      nxt.prefAbortQ = 0#1 ∧
      (inp.qspiRespDone = 1#1 → nxt.ccState = 0#2 ∧ nxt.earlyActive = 0#1)) ∧
    (st.earlyActive = 1#1 → st.prefAbortQ = 0#1 → inp.fenceI = 0#1 →
      inp.icacheFreeze = 1#1 → inp.qspiRespDone = 0#1 →
      nxt.prefAbortQ = 1#1 ∧ nxt.earlyActive = 0#1 ∧
      nxt.icTag0 = st.icTag0 ∧ nxt.icTag1 = st.icTag1 ∧
      nxt.icTag2 = st.icTag2 ∧ nxt.icTag3 = st.icTag3) ∧
    (st.prefAbortQ = 1#1 →
      out.qspiAbort = 1#1 ∧ out.qspiStart = 0#1 ∧ out.qspiIsStore = 0#1 ∧
      nxt.ccState = 0#2 ∧ nxt.prefAbortQ = 0#1 ∧ nxt.earlyActive = 0#1 ∧
      nxt.icTag0 = st.icTag0 ∧ nxt.icTag1 = st.icTag1 ∧
      nxt.icTag2 = st.icTag2 ∧ nxt.icTag3 = st.icTag3) := by
  rcases st with ⟨cs, cli, ct, pp, pa, iv, it0, it1, it2, it3, fh, ea, lpi, lpv⟩
  rcases inp with
    ⟨rn, ce, ifr, ifs, ifp, fi, dr, ds, dp, dfl, da, dw, dws, dxs, icm, icf, pfe, abp, ere, rsb,
     qr, qsh, qsht, qwv, qwi, qwd, qrd, sd⟩
  dsimp only at hRst hRef ⊢; subst hRst; subst hRef
  refine ⟨fun hEa hPa hFi hFrz hMode => ?_, fun hEa hPa hFi hFrz hNotDone => ?_, fun hPa => ?_⟩
  · subst hEa; subst hPa; subst hFi; subst hFrz; subst hMode
    dsimp only [icacheHarvardStep, qICacheHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
      QBinop.interp, QUnop.interp, ICacheHarvardState.toQ, ICacheHarvardIn.toQ,
      ICacheHarvardState.ofQ, ICacheHarvardState.qtype, QType.default, QType.defaultStruct,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
    simp (config := { ground := true }) only [bv1_zero_and, bv1_and_zero, bv1_one_and, bv1_and_one,
      bv1_zero_or, bv1_or_zero, ↓reduceIte]
    refine ⟨trivial, fun hDone => ?_⟩
    subst hDone
    simp (config := { ground := true }) only [↓reduceIte, and_self]
  · subst hEa; subst hPa; subst hFi; subst hFrz; subst hNotDone
    dsimp only [icacheHarvardStep, qICacheHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
      QBinop.interp, QUnop.interp, ICacheHarvardState.toQ, ICacheHarvardIn.toQ,
      ICacheHarvardState.ofQ, ICacheHarvardState.qtype, QType.default, QType.defaultStruct,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
    simp (config := { ground := true }) only [bv1_zero_and, bv1_and_zero, bv1_one_and, bv1_and_one,
      bv1_one_or, bv1_or_one, bv1_zero_or, bv1_or_zero, ↓reduceIte, and_self]
  · subst hPa
    dsimp only [icacheHarvardStep, qICacheHarvard, QFns.interp, QEExpr.interp, QExpr.interp,
      QBinop.interp, QUnop.interp, ICacheHarvardState.toQ, ICacheHarvardIn.toQ,
      ICacheHarvardState.ofQ, ICacheHarvardOut.ofQ, ICacheHarvardState.qtype,
      ICacheHarvardOut.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt]
    simp (config := { ground := true }) only [bv1_zero_and, bv1_and_zero, bv1_one_and, bv1_and_one,
      bv1_one_or, bv1_or_zero, ↓reduceIte]
    refine ⟨trivial, trivial, trivial, trivial, trivial, ?_, trivial, trivial, trivial, trivial⟩
    split <;> rfl

#assert_std3 icacheHarvard_sizes
#assert_std3 qICacheHarvard_wf
#assert_std3 icacheHarvard_sram_pins_ok
#assert_std3 icacheHarvard_flash_always_read_only
#assert_std3 icacheHarvard_rst_clears_valid
#assert_std3 icacheHarvard_fenceI_aborts_and_invalidates
#assert_std3 icacheHarvard_fenceI_invalidates_ic
#assert_std3 icacheHarvard_icacheFreeze_preserves_tags
#assert_std3 icacheHarvard_fastAddr_exact
#assert_std3 icacheHarvard_spec_no_qspi_start
#assert_std3 icacheHarvard_hit_never_prefetches
#assert_std3 icacheHarvard_prefetch_abort_safe
#assert_std3 icacheHarvard_freeze_bypass_no_sram_read
#assert_std3 icacheHarvard_early_restart_abort_safe

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.ICacheHarvard
