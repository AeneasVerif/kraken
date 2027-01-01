/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.Transform
public import LeanQbe.T.Examples.Quartz.Wf
public import LeanQbe.T.Examples.Quartz.DbWf
public import LeanQbe.T.Examples.Quartz.Backend.ModularFlatten
public import LeanQbe.T.Examples.Quartz.TinySilicon.Emit.Verilog2001
public import LeanQbe.T.Examples.Quartz.TinySilicon.Emit.Verilog2001Icg
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Spec
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Core
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Periphs
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.RvcDecomp
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Soc
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SpecHarvard
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.FastMulDiv
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.FastMulDivSlim
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.CoreHarvard
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.CoreHarvardAluProofs
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.CoreHarvardRefinement
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.RvcZcbDecomp
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.QspiHarvard
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.PeriphsHarvard
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.WfePatAon
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.ICacheHarvard
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.MixedSigHarvard
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SramModel
public import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# `TV0Bio-Harvard` (`tt_um_tv0bio_harvard`) Complete Verified `4×2` Top-Level SoC
(`LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SocHarvard`)

Pure Tier-0 (`<= std3`, `0` `sorry`, `0` warnings, `#assert_std3` on every public theorem) top-level
synthesizable Tiny Tapeout `4×2` SoC composing **ALL 12** formally verified 100% Pure-FF Quartz
blocks in a **strictly acyclic single-call DAG** (each submodule called **EXACTLY ONCE**, zero
duplicate datapath cones, zero constant-folded FFs, **`1,264` Pure-FFs = `171` Always-On + `1,093`
clock-gated (`86.5%`) behind 1 `sg13g2_lgcp_1`**, zero padding, `0` latches) attached to 1 foundry
`RM_IHPSG13_1P_256x32_c2_bm_bist` (`1 KB` Split I$/D-TCM) SRAM macro, featuring a **2-stage
overlapped `IF/EX` pipeline + slim `18`-FF upper-halfword fetch buffer (`FetchBufState`: `16b`
`hi16` + `valid` + `pend`, reusing `u_sram.A_DOUT` as a free 32-bit next-word latch) + shared
`20b` Static BTFNT IF adder** stacked on **Pass 2A `8`-cycle `M8Slim` folded onto `CoreHarvard`'s
shared `qHcAdder36Cin`**:
1. `qRvcZcbDecomp` (`0` FFs): `RV32EC + Zcb` (all 11 extra compressed ops) `16 → 32` decompressor
2. `qFastMulDiv8SlimPre` (`0` FFs): purely registered `32×4` carry-gated DPCSA + `DIV` operand
   pre-stage emitting `MulAddReqBundle` into `CoreHarvard`'s shared `qHcAdder36Cin`
3. `qTv0CoreHarvardShared` (`544` FFs): single-funnel-shifter `RV32EMC + Zbb(18) + Zba(3) + Zbs(8)
   + Zbkb(5) + Zbkc(2) + Zicond(2) + Zifencei + BIO-Light + MRET + EBREAK + WFI + M-mode CSRs`,
   sharing its 36-bit `qHcAdder36Cin` with `M8Slim` (`0` extra FFs, `-2.3K µm²` vs local adder!)
4. `qFastMulDiv8SlimPost` (`110` FFs): adder-free constant-time `8`-cycle radix-16 `MUL*`/`CLMUL*`
   + `32`-cycle `DIV*`/`REM*` post-stage consuming `CoreHarvard`'s `mulAddSum`
5. `qQspiHarvard` (`92` FFs): multi-word burst `0x03`/`0xEB` (`M=0xFF`, 4 dummy) + R6 4-cycle abort
   + glitch-free registered `sckOutQ`/`cs0/1/2ActQ` + `rawSpiEn`/`rawCsHold` SPI Modes `0–3`
6. `qUartFifo12` (`64` FFs): 12b baud 8N1 UART + `1×8` buffered RX + `rxPrev` edge start + loopback
7. `qIrqSdtrigCtrl` (`47` FFs): Vectored IRQ (`20b` `mepcHi`, `3b` `mie`) + SW `EBREAK` + RO CSRs +
   W1C `wdtFired`/`safeguardTripped` (`0x7C0`) + `T3` `wdtLock` kill-switch
8. `qPinmuxIoCfg` (`29` FFs): unified `IO_CFG` pinmux (`bootPort` `00`/`01`/`10`/`11` + `bootReady`
   + `T2`/`T4`/`ioLock` + `uo_out[7:5]` mixed-signal/`BIO-9..11` + `uio[7:6]` stock BIO + `D1`)
9. `qICacheHarvard` (`70` FFs): unified `Split 1K` (`4×128B` I$ + slim Prefetch-on-Miss-Only +
   `512 B` D-TCM + FastAddr SRAM path + zero-copy Posted PSRAM Store + frozen uncached bypass)
10. `qTimerWdtOnly` (`68` FFs, **Always-On**): pipelined `16b + 16b` 32-bit cycle counter + sticky
    windowed `T3` WDT (`winLo <= winHi` clamp)
11. `qWfePatAon` (`103` FFs, **Always-On**): WFE + 3-FF `rstSync` + shared `24b/20b` recurring
    `deadlinewait` + pin-edge/WDT/fault wake + 2-FF `uiSync2` + inverted 2-FF AON `uioLowSync2`!
12. `qMixedSigHarvard` (`46` FFs): unified `10b ΣΔ-DAC`/prescaled HW PWM (`+0x30`, `uo_out[7]`) +
    Mode-1 pure-digital `1b ΣΔ` Voltage `AdcAssist` (`+0x34`, `uo_out[6]`)!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SocHarvard

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.TinySilicon.Emit.Verilog2001
open LeanQbe.T.Examples.Quartz.TinySilicon.Emit.Verilog2001Icg
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Spec
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Core
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Periphs
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.RvcDecomp
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Soc
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SpecHarvard
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.StructuralDatapath
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.FastMulDiv
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.FastMulDivSlim
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.CoreHarvard
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.CoreHarvardAluProofs
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.RvcZcbDecomp
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.QspiHarvard
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.PeriphsHarvard
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.WfePatAon
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.ICacheHarvard
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.MixedSigHarvard
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SramModel

public section

/-! ## 1. Hardware Input, Output, & Dual-Bank State Schemas (`1,264` Pure-FFs, Zero Padding) -/

-- Top-level input bundle (`50` bits): `18` Tiny Tapeout pads + `32` cut-blackbox SRAM `A_DOUT`.
quartz_struct! Tv0HarvardSocIn where
  ui_in     : BitVec 8
  uio_in    : BitVec 8
  ena       : BitVec 1
  rst_n     : BitVec 1
  sram_dout : BitVec 32

-- Physical + SRAM boundary output bundle (`104` bits, dropping internal `clk_en`):
-- `24` Tiny Tapeout pads + `80` `RM_IHPSG13_1P_256x32` pins.
quartz_struct! Tv0HarvardBoundaryOut where
  uo_out        : BitVec 8
  uio_out       : BitVec 8
  uio_oe        : BitVec 8
  sram_men      : BitVec 1
  sram_wen      : BitVec 1
  sram_ren      : BitVec 1
  sram_addr     : BitVec 8
  sram_din      : BitVec 32
  sram_bm       : BitVec 32
  sram_dly      : BitVec 1
  sram_bist_en  : BitVec 1
  sram_bist_men : BitVec 1
  sram_bist_wen : BitVec 1
  sram_bist_ren : BitVec 1

-- Internal `105`-bit output bundle: bit `[104]` = `clk_en` driving `u_icg_main`,
-- bits `[103:0]` = exact `104`-bit `Tv0HarvardBoundaryOut`.
quartz_struct! Tv0HarvardSocOut where
  clk_en        : BitVec 1
  uo_out        : BitVec 8
  uio_out       : BitVec 8
  uio_oe        : BitVec 8
  sram_men      : BitVec 1
  sram_wen      : BitVec 1
  sram_ren      : BitVec 1
  sram_addr     : BitVec 8
  sram_din      : BitVec 32
  sram_bm       : BitVec 32
  sram_dly      : BitVec 1
  sram_bist_en  : BitVec 1
  sram_bist_men : BitVec 1
  sram_bist_wen : BitVec 1
  sram_bist_ren : BitVec 1

-- Slim upper-halfword fetch holding buffer + overlapped IF-pending flag (`18` Pure-FFs, zero pad).
-- Implicit sequential invariant (zero 19b address register/comparators!):
-- - `valid = 1`: `hi16` holds `Word[curWord][31:16]` (upper halfword at `seqHalf=1`).
-- - `pend = 1`: `u_sram.A_DOUT` (`sram_dout`) holds `Word[curWord + 1]` (held across idle/write
--   cycles by foundry `RM_IHPSG13_1P_256x32` whenever `A_REN = 0`!).
quartz_struct! FetchBufState where
  hi16  : BitVec 16
  valid : BitVec 1
  pend  : BitVec 1

-- Typed input bundle for the 2-stage overlapped IF/EX + fetch-buffer next-state controller.
quartz_struct! SocPipeNextIn where
  warmRstN         : BitVec 1
  activeCpu        : BitVec 1
  fsm              : BitVec 3
  irStrad          : BitVec 1
  irWordHi         : BitVec 30
  irIsComp         : BitVec 1
  irValid          : BitVec 1
  fbufHi16         : BitVec 16
  fbufValid        : BitVec 1
  fbufPend         : BitVec 1
  coldWordSrc      : BitVec 32
  fetchHalf        : BitVec 16
  fetchedInstr     : BitVec 32
  fetchedValid     : BitVec 1
  isHalfComp       : BitVec 1
  qwaitHold        : BitVec 1
  fetchTrap        : BitVec 1
  icUncachedDone   : BitVec 1
  needStraddleCold : BitVec 1
  sramRdHit        : BitVec 1
  sramWPrefFired   : BitVec 1
  coreCommit       : BitVec 1
  isAnyFlush       : BitVec 1
  fastRedirHit     : BitVec 1
  ovNextReady      : BitVec 1
  ovStradReady     : BitVec 1
  ovStradNeedHi    : BitVec 1
  ovLoadHi16       : BitVec 1
  ovHoldPend       : BitVec 1
  ovPrefFired      : BitVec 1
  isMulOp          : BitVec 1
  isWfiOp          : BitVec 1
  wfiReadyPre      : BitVec 1
  isLoadOp         : BitVec 1
  isStoreOp        : BitVec 1
  memIsLoad        : BitVec 1
  memIsStore       : BitVec 1
  isMmio           : BitVec 1
  isUnmapRd        : BitVec 1
  isDtcm           : BitVec 1
  isPsram          : BitVec 1
  mmioSleepReq     : BitVec 1
  mmioOff          : BitVec 4
  rawSpiRdReady    : BitVec 1
  icSramRen        : BitVec 1

-- Typed output bundle for the 2-stage overlapped IF/EX + fetch-buffer next-state controller.
quartz_struct! SocPipeNextOut where
  fsm       : BitVec 3
  irStrad   : BitVec 1
  irWordHi  : BitVec 30
  irIsComp  : BitVec 1
  irValid   : BitVec 1
  fbufHi16  : BitVec 16
  fbufValid : BitVec 1
  fbufPend  : BitVec 1

end

@[expose] public section

/-- Full sequential state `QType` of **`TV0Bio-Harvard`** (`1,249` Pure-FFs, zero padding;
`Opt 9` `C1–C4` + `proto_reg_rstn B2` + `P1-2`):
- High `173` bits `[1248:1076]` = Always-On bank (`wfe` `103` + `timer` `68` + `rstSyncTop` `2`,
  `clk`)
- Low `1,076` bits `[1075:0]` = Clock-Gated bank (`86.1%`, clocked on `gclk` behind
  `u_icg_main`). -/
def tv0HarvardSocStateTy : QType :=
  .struct "Tv0HarvardSocState"
    [ -- Always-On Bank (`173` FFs, bits `[1248:1076]`, clocked on `posedge clk`)
      ("wfe",          WfePatState.qtype)          -- 103 FFs (AON `uiSync` + 8b `uioLowSync1/2`)
    , ("timer",        TimerWdtOnlyState.qtype)    --  68 FFs (pipelined 16b+16b cycleCnt + WDT)
    , ("rstSyncTop",   .bits 2)                    --   2 FFs (`[0]=sync1, [1]=rst_n_sync_q`; B2)
      -- Clock-Gated Bank (`1,076` FFs, bits `[1075:0]`, clocked on `posedge gclk`)
    , ("core",         tv0CoreHarvardStateTy)      -- 533 FFs (`20b` XIP `pcHi` + `BIO-9..11`)
    , ("mul",          MulDiv8State.qtype)         -- 110 FFs (`qFastMulDiv8Slim` shared `HC36_cin`)
    , ("qspi",         QspiHarvardState.qtype)     --  88 FFs (`1b isBurst32` + reg `cs0/1/2ActQ`)
    , ("uart",         UartFifo12State.qtype)      --  62 FFs (1x8 RX + `rxPrev`, nosync C3)
    , ("irq",          IrqSdtrigState.qtype)       --  47 FFs (20b mepcHi, 3b mie, SW EBREAK, W1C)
    , ("pinmux",       PinmuxState.qtype)          --  29 FFs (`bootReady` + `IO_CFG[27:21]`)
    , ("icache",       ICacheHarvardState.qtype)   --  80 FFs (Variant A4 Word-0 ER + 512B D-TCM)
    , ("fbuf",         FetchBufState.qtype)        --  18 FFs (16b hi16 + valid + pend)
    , ("fsm",          .bits 3)                    --   3 FFs
    , ("irStrad",      .bool)                      --   1 FF
    , ("mmioOffQ",     .bits 4)                    --   4 FFs
    , ("irWordHi",     .bits 30)                   --  30 FFs (`[31:2]`; `[1:0]={irValid,irValid}`)
    , ("irIsComp",     .bool)                      --   1 FF
    , ("irValid",      .bool)                      --   1 FF
    , ("uartBaud",     .bits 12)                   --  12 FFs
    , ("uartLoopback", .bool)                      --   1 FF
    , ("qspiCfg",
      .bits 9)                    --   9 FFs (`[5:0],rxLate,rawCsHold,earlyRestartEn`; rst `2#9`)
    , ("cacheCfg",     .bits 4)                    --   4 FFs (`[1:0]=icMode,[2]=icFrz,[3]=prefDis`)
    , ("extiPend",     .bits 8)                    --   8 FFs (Pass 5C sticky EXTI freeze latch)
    , ("mixed",        mixedSigStateTy)            --  46 FFs (24b DAC/PWM + 22b 1b-SD ADC Assist)
    ]

/-- Project `Tv0HarvardBoundaryOut` (`104` physical + SRAM boundary bits) from
`Tv0HarvardSocOut`. -/
def Tv0HarvardSocOut.toBoundary (o : Tv0HarvardSocOut) : Tv0HarvardBoundaryOut where
  uo_out        := o.uo_out
  uio_out       := o.uio_out
  uio_oe        := o.uio_oe
  sram_men      := o.sram_men
  sram_wen      := o.sram_wen
  sram_ren      := o.sram_ren
  sram_addr     := o.sram_addr
  sram_din      := o.sram_din
  sram_bm       := o.sram_bm
  sram_dly      := o.sram_dly
  sram_bist_en  := o.sram_bist_en
  sram_bist_men := o.sram_bist_men
  sram_bist_wen := o.sram_bist_wen
  sram_bist_ren := o.sram_bist_ren

/-- Pack the `104` physical + SRAM boundary pins (dropping internal bit `[104]` `clk_en`). -/
def tv0HarvardBoundaryPack (o : Tv0HarvardSocOut.qtype.interp) :
    BitVec Tv0HarvardBoundaryOut.qtype.size :=
  Tv0HarvardBoundaryOut.qtype.pack (Tv0HarvardSocOut.ofQ o).toBoundary.toQ

/-- Extract `IhpSram1pFullPins 8 32` from `Tv0HarvardBoundaryOut`. -/
def Tv0HarvardBoundaryOut.toSramFullPins (o : Tv0HarvardBoundaryOut) : IhpSram1pFullPins 8 32 where
  men     := o.sram_men
  wen     := o.sram_wen
  ren     := o.sram_ren
  addr    := o.sram_addr
  din     := o.sram_din
  bm      := o.sram_bm
  dly     := o.sram_dly
  bistEn  := o.sram_bist_en
  bistMen := o.sram_bist_men
  bistWen := o.sram_bist_wen
  bistRen := o.sram_bist_ren

/-- Extract the 24 Tiny Tapeout pins from `Tv0HarvardBoundaryOut`. -/
def Tv0HarvardBoundaryOut.toTtPins (o : Tv0HarvardBoundaryOut) : Tv0SocOut where
  uo_out  := o.uo_out
  uio_out := o.uio_out
  uio_oe  := o.uio_oe

/-- Helper projections into `tv0HarvardSocStateTy.interp`. -/
@[reducible] def tv0HRstSyncQ (st : tv0HarvardSocStateTy.interp) : BitVec 1 :=
  st.2.2.1.extractLsb' 1 1

@[reducible] def tv0HCoreHalt (st : tv0HarvardSocStateTy.interp) : BitVec 1 :=
  st.2.2.2.1.2.2.1

@[reducible] def tv0HBootPort (st : tv0HarvardSocStateTy.interp) : BitVec 2 :=
  (PinmuxState.ofQ st.2.2.2.2.2.2.2.2.1).bootPort

@[reducible] def tv0HBootSampled (st : tv0HarvardSocStateTy.interp) : BitVec 1 :=
  (PinmuxState.ofQ st.2.2.2.2.2.2.2.2.1).bootSampled

@[reducible] def tv0HAdcState (st : tv0HarvardSocStateTy.interp) : BitVec 2 :=
  (AdcAssistState.ofQ
    st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1).state

@[reducible] def tv0HFbuf (st : tv0HarvardSocStateTy.interp) : FetchBufState :=
  FetchBufState.ofQ st.2.2.2.2.2.2.2.2.2.2.1

@[reducible] def tv0HFsm (st : tv0HarvardSocStateTy.interp) : BitVec 3 :=
  st.2.2.2.2.2.2.2.2.2.2.2.1

@[reducible] def tv0HWarmRstN (st : tv0HarvardSocStateTy.interp) (_inp : Tv0HarvardSocIn) :
    BitVec 1 :=
  BitVec.ofBool ((TimerWdtOnlyState.ofQ st.2.1).wdtTripped == 0#1)

@[reducible] def tv0HIrWordFull (st : tv0HarvardSocStateTy.interp) : BitVec 32 :=
  let irWordHi := st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let irValid  := st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  (irWordHi ++ (irValid ++ irValid).cast (Nat.add_comm 1 1)).cast (Nat.add_comm 30 2)

@[reducible] def tv0HCoreMa (st : tv0HarvardSocStateTy.interp) : CoreMulAddIn :=
  let mp := MulAddReqBundle.ofQ (qFastMulDiv8SlimPre.interp st.2.2.2.2.1)
  { mulAddReq := mp.mulAddReq, mulAddA := mp.mulAddA
  , mulAddB := mp.mulAddB, mulAddCin := mp.mulAddCin }

/-- Canonical post-reset `WfePatState` (`clkEnQ = 1`, `uiSync1/2/Prev = 0x12`, all else `0`). -/
def wfePatReset : WfePatState where
  rstSync        := 0#3
  sleepQ         := 0#1
  clkEnQ         := 1#1
  wakeTimerEn    := 0#1
  wakeTarget     := 0#24
  deadlinePeriod := 0#20
  deadlineMissed := 0#1
  wakePinMask    := 0#8
  uiSync1        := 0x1A#8
  uiSync2        := 0x1A#8
  uiPrev         := 0x1A#8
  uioLowSync1    := 0#8
  uioLowSync2    := 0#8
  wakeCause      := 0#4

/-- Canonical post-reset `TimerWdtOnlyState` (`wdtWinHi = 0xFF`, all else `0`). -/
def timerWdtOnlyReset : TimerWdtOnlyState where
  cntHi      := 0#16
  cntLo      := 0#16
  loWrapQ    := 0#1
  wdtCnt     := 0#16
  wdtEn      := 0#1
  wdtLock    := 0#1
  wdtWinLo   := 0#8
  wdtWinHi   := 0xFF#8
  wdtTripped := 0#1

/-- Canonical post-reset `UartFifo12State` (`txShift = 0x1FF`, `rxPrev = 1`, all else `0`). -/
def uartFifo12Reset : UartFifo12State where
  txBusy    := 0#1
  txDiv     := 0#12
  txBit     := 0#4
  txShift   := 0x1FF#9
  rxPrev    := 1#1
  rxBusy    := 0#1
  rxDiv     := 0#12
  rxBit     := 0#4
  rxShift   := 0#8
  fifo0     := 0#8
  cnt       := 0#1
  rxOverrun := 0#1

/-- Canonical post-reset `PinmuxState` (`uartRxSel = 3#3`, `faultInSel = 5#3`, all else `0`). -/
def pinmuxReset : PinmuxState where
  bootPort    := 0#2
  bootSampled := 0#1
  bootReady   := 0#1
  uoFunc      := 0#2
  uartRxSel   := 3#3
  faultInSel  := 5#3
  uioBioEn    := 0#8
  bioInSrc    := 0#1
  ioLock      := 0#1
  adcFbEn     := 0#1
  dacPwmEn    := 0#1
  bio9En      := 0#1
  uioIrqEn    := 0#1
  uioWakeEn   := 0#1
  edgeSrcUio  := 0#1
  bioHiEn     := 0#1

/-- Canonical post-reset `mixedSigStateTy.interp` (`adc.pinSel = 2#3`, all else `0`). -/
def mixedSigReset : mixedSigStateTy.interp :=
  ( ({ en := 0#1, mode := 0#2, level := 0#10, acc := 0#10, outQ := 0#1 } : DacPwmState).toQ
  , ({ state := 0#2, divSel := 0#1, winSel := 0#1, pinSel := 2#3
     , done := 0#1, fbOut := 0#1, res := 0#13 } : AdcAssistState).toQ
  , () )

/-- Canonical full `1,249`-FF post-reset state of `qTv0BioHarvardSoc` (exact match to
`AON_HI_RESET_MASK` & `GATED_RESET_MASK`, matching async `RESET_B = rst_n`). -/
def tv0HarvardResetState : tv0HarvardSocStateTy.interp :=
  ( wfePatReset.toQ
  , timerWdtOnlyReset.toQ
  , 0#2
  , coreHarvardStateReset
  , (QType.default MulDiv8State.qtype)
  , qspiHarvardReset.toQ
  , uartFifo12Reset.toQ
  , (QType.default IrqSdtrigState.qtype)
  , pinmuxReset.toQ
  , (QType.default ICacheHarvardState.qtype)
  , (QType.default FetchBufState.qtype)
  , 0#3
  , 0#1
  , 0#4
  , 0#30
  , 0#1
  , 0#1
  , 0x008#12
  , 0#1
  , 2#9
  , 0#4
  , 0#8
  , mixedSigReset
  , () )

/-- Factored active-CPU predicate spliced into `qTv0BioHarvardSocBody` and lifted directly into
`tv0BioHarvard_fbuf_coherence_flush` (zero duplication, `rfl`!). -/
def qSocActiveCpu {var fn}
    (rstN ena rstDone wdtTripped clkEnQ coreHalted : QExpr var fn .bool) : QEExpr var fn .bool :=
  (quartz| (($rstN && $rstDone) && (!$wdtTripped) && $ena) && $clkEnQ && (!$coreHalted))

@[reducible] def tv0HActiveCpu (st : tv0HarvardSocStateTy.interp) (inp : Tv0HarvardSocIn) :
    BitVec 1 :=
  (qSocActiveCpu (var := QType.interp) (fn := QType.interpFn)
    (.var 1#1) (.var inp.ena) (.var ((WfePatState.ofQ st.1).rstSync.extractLsb' 2 1))
    (.var (TimerWdtOnlyState.ofQ st.2.1).wdtTripped) (.var (WfePatState.ofQ st.1).clkEnQ)
    (.var (tv0HCoreHalt st))).interp

/-- Factored `JAL`/`JALR` control-op pre-decode predicate (`rfl`-shared by SoC & proof). -/
def qSocIsCtrlOp {var fn} (irOpc : QExpr var fn (.bits 7)) : QEExpr var fn .bool :=
  (quartz| ($irOpc == 111#7) || ($irOpc == 103#7))

@[reducible] def tv0HIsCtrlOp (st : tv0HarvardSocStateTy.interp) : BitVec 1 :=
  (qSocIsCtrlOp (var := QType.interp) (fn := QType.interpFn)
    (.var ((tv0HIrWordFull st).extractLsb' 0 7))).interp

/-- Factored `coreCommit` predicate (`rfl`-shared by `qTv0BioHarvardSocBody` and
`tv0BioHarvard_fbuf_coherence_flush` for non-vacuous commit binding!). -/
def qSocCoreCommit {var fn}
    (activeCpu isExec isMulWait isMemWait isFastSt isDReadW isMmioRd
     isLoadOp isStoreOp isWfiOp isMulOp execStoreReady wfiReadyPre memWaitStReady
     fastStReadyPre mulDonePre mulBusy dUncachedDonePre rawSpiRdDonePre : QExpr var fn .bool) :
    QEExpr var fn .bool :=
  (quartz|
    $activeCpu &&
    (($isExec && ((!$isLoadOp) && (!$isMulOp) &&
       ((!$isStoreOp) || $execStoreReady) && ((!$isWfiOp) || $wfiReadyPre))) ||
     ($isMulWait && ($mulDonePre || (!$mulBusy))) ||
     ($isMemWait && (($isStoreOp && $memWaitStReady) ||
                     ($isLoadOp && ($dUncachedDonePre || $rawSpiRdDonePre)))) ||
     ($isFastSt && $fastStReadyPre) ||
     $isDReadW || $isMmioRd))

@[reducible] def tv0HCoreCommit (st : tv0HarvardSocStateTy.interp) (inp : Tv0HarvardSocIn) :
    BitVec 1 :=
  let warmRstN := tv0HWarmRstN st inp
  let fsm      := tv0HFsm st
  let qst      := QspiHarvardState.ofQ st.2.2.2.2.2.1
  let ust      := UartFifo12State.ofQ st.2.2.2.2.2.2.1
  let mst      := MulDiv8State.ofQ st.2.2.2.2.1
  let icst     := ICacheHarvardState.ofQ st.2.2.2.2.2.2.2.2.2.1
  let mmioOffQ := st.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let irWord   := tv0HIrWordFull st
  let irOpc    := irWord.extractLsb' 0 7
  let irF3     := irWord.extractLsb' 12 3
  let irF7     := irWord.extractLsb' 25 7
  let qReady   := warmRstN &&& BitVec.ofBool (qst.state == 0#4)
  let qDone    := warmRstN &&& BitVec.ofBool (qst.state == 6#4)
  let qCommit  := warmRstN &&& (BitVec.ofBool (qst.state == 6#4) |||
                                BitVec.ofBool (qst.state == 11#4))
  let qWv      := qCommit &&& (BitVec.ofBool (qst.isWrite == 0#1) &&&
                               BitVec.ofBool (qst.rawActQ == 0#1))
  let qRd      := qDone &&& (BitVec.ofBool (qst.isBurst32 == 0#1) |||
                             BitVec.ofBool (qst.wordIdx == 31#5))
  let stReady  := qReady &&& BitVec.ofBool (icst.ccState == 0#2)
  let adcBusy  := BitVec.ofBool (BitVec.ofBool (tv0HAdcState st == 0#2) == 0#1)
  let exStRdy  := stReady
  let wfiRdy   := stReady &&& (BitVec.ofBool (ust.txBusy == 0#1) &&&
                    (BitVec.ofBool (ust.rxBusy == 0#1) &&& BitVec.ofBool (adcBusy == 0#1)))
  let mwStRdy  := if (BitVec.ofBool (mmioOffQ == 4#4) != 0#1) = true then wfiRdy else stReady
  let rawRdDn  := BitVec.ofBool (mmioOffQ == 10#4) &&& qReady
  let dUncDn   := BitVec.ofBool (icst.ccState == 2#2) &&& qRd
  let mulDn    := mst.busy &&& BitVec.ofBool (mst.cnt == 0#6)
  let isMul    := BitVec.ofBool (irOpc == 51#7) &&&
                    (BitVec.ofBool (irF7 == 1#7) |||
                      (BitVec.ofBool (irF7 == 5#7) &&&
                        (BitVec.ofBool (irF3 == 1#3) ||| BitVec.ofBool (irF3 == 3#3))))
  (qSocCoreCommit (var := QType.interp) (fn := QType.interpFn)
    (.var (tv0HActiveCpu st inp)) (.var (BitVec.ofBool (fsm == 2#3)))
    (.var (BitVec.ofBool (fsm == 3#3))) (.var (BitVec.ofBool (fsm == 4#3)))
    (.var (BitVec.ofBool (fsm == 7#3))) (.var (BitVec.ofBool (fsm == 5#3)))
    (.var (BitVec.ofBool (fsm == 6#3))) (.var (BitVec.ofBool (irOpc == 3#7)))
    (.var (BitVec.ofBool (irOpc == 35#7))) (.var (BitVec.ofBool (irWord == 0x10500073#32)))
    (.var isMul) (.var exStRdy) (.var wfiRdy) (.var mwStRdy)
    (.var (BitVec.ofBool (qWv == 0#1))) (.var mulDn) (.var mst.busy)
    (.var dUncDn) (.var rawRdDn)).interp

/-- Factored `asyncIrqPre` predicate (`rfl`-shared by SoC & non-vacuous flush theorem). -/
def qSocAsyncIrqPre {var fn}
    (warmRstN mstatusMie pend2 pend1 pend0 : QExpr var fn .bool) : QEExpr var fn .bool :=
  (quartz| $warmRstN && $mstatusMie && ($pend2 || $pend1 || $pend0))

@[reducible] def tv0HAsyncIrqPre (st : tv0HarvardSocStateTy.interp) (_inp : Tv0HarvardSocIn) :
    BitVec 1 :=
  let wst      := WfePatState.ofQ st.1
  let ust      := UartFifo12State.ofQ st.2.2.2.2.2.2.1
  let irqst    := IrqSdtrigState.ofQ st.2.2.2.2.2.2.2.1
  let pst      := PinmuxState.ofQ st.2.2.2.2.2.2.2.2.1
  let extiPend := st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let pf       := (qMux8Bit (var := QType.interp) (fn := QType.interpFn)
                    (.var wst.uiSync2) (.var pst.faultInSel)).interp
  let irq2     := pf ||| (pst.uioIrqEn &&& BitVec.ofBool (BitVec.ofBool (extiPend == 0#8) == 0#1))
  let p2       := irq2 &&& irqst.mie.extractLsb' 2 1
  let p1       := ust.cnt &&& irqst.mie.extractLsb' 1 1
  let p0       := wst.wakeCause.extractLsb' 0 1 &&& irqst.mie.extractLsb' 0 1
  (qSocAsyncIrqPre (var := QType.interp) (fn := QType.interpFn)
    (.var 1#1) (.var irqst.mstatusMie) (.var p2) (.var p1) (.var p0)).interp

/-- Exact `sleepBounce` predicate (Reviewer 14: bounces `sw WFE_CFG(sleep=1)` from `isExec` to
`MEM_WAIT` when `!wfiReadyPre`, keeping normal stores 1-cycle even during UART/ADC activity!). -/
@[reducible] def tv0HSleepBounce (st : tv0HarvardSocStateTy.interp) (inp : Tv0HarvardSocIn)
    (memIsLoad memIsStore : BitVec 1) (effAddr stWd : BitVec 32) : BitVec 1 :=
  let warmRstN := tv0HWarmRstN st inp
  let act      := tv0HActiveCpu st inp
  let fsm      := tv0HFsm st
  let qst      := QspiHarvardState.ofQ st.2.2.2.2.2.1
  let ust      := UartFifo12State.ofQ st.2.2.2.2.2.2.1
  let icst     := ICacheHarvardState.ofQ st.2.2.2.2.2.2.2.2.2.1
  let irOpc    := (tv0HIrWordFull st).extractLsb' 0 7
  let qReady   := warmRstN &&& BitVec.ofBool (qst.state == 0#4)
  let stReady  := qReady &&& BitVec.ofBool (icst.ccState == 0#2)
  let adcBusy  := BitVec.ofBool (BitVec.ofBool (tv0HAdcState st == 0#2) == 0#1)
  let wfiRdy   := stReady &&& (BitVec.ofBool (ust.txBusy == 0#1) &&&
                    (BitVec.ofBool (ust.rxBusy == 0#1) &&& BitVec.ofBool (adcBusy == 0#1)))
  let isEx     := BitVec.ofBool (fsm == 2#3)
  let isMw     := BitVec.ofBool (fsm == 4#3)
  let isFs     := BitVec.ofBool (fsm == 7#3)
  let memPh    := act &&& (isEx ||| (isMw ||| isFs))
  let memAct   := memPh &&& (memIsLoad ||| memIsStore)
  let hi0      := BitVec.ofBool (effAddr.extractLsb' 24 8 == 0#8)
  let lo0      := BitVec.ofBool (effAddr.extractLsb' 9 12 == 0#12)
  let isMmio   := memAct &&& (hi0 &&& (effAddr.extractLsb' 23 1 &&&
                    (BitVec.ofBool (effAddr.extractLsb' 22 1 == 0#1) &&&
                      (BitVec.ofBool (effAddr.extractLsb' 21 1 == 0#1) &&&
                        (lo0 &&& BitVec.ofBool (effAddr.extractLsb' 8 1 == 0#1))))))
  let slpReq   := memPh &&& (isMmio &&& (memIsStore &&&
                    (BitVec.ofBool (effAddr.extractLsb' 2 4 == 4#4) &&& stWd.extractLsb' 0 1)))
  act &&& (isEx &&& (BitVec.ofBool (irOpc == 35#7) &&&
    (stReady &&& (slpReq &&& BitVec.ofBool (wfiRdy == 0#1)))))

/-- Exact effective commit (`coreCommit && !sleepBounce`) wired into `pipeIn.coreCommit`. -/
@[reducible] def tv0HCommitEff (st : tv0HarvardSocStateTy.interp) (inp : Tv0HarvardSocIn)
    (memIsLoad memIsStore : BitVec 1) (effAddr stWd : BitVec 32) : BitVec 1 :=
  tv0HCoreCommit st inp &&&
    BitVec.ofBool (tv0HSleepBounce st inp memIsLoad memIsStore effAddr stWd == 0#1)

/-- Exact `qcCfgWr` (`sw QSPI_CACHE_CFG` at `+0x20`) predicate on `(st, inp, ld, st, addr, wd)`. -/
@[reducible] def tv0HQcCfgWr (st : tv0HarvardSocStateTy.interp) (inp : Tv0HarvardSocIn)
    (memIsLoad memIsStore : BitVec 1) (effAddr stWd : BitVec 32) : BitVec 1 :=
  let warmRstN := tv0HWarmRstN st inp
  let act      := tv0HActiveCpu st inp
  let fsm      := tv0HFsm st
  let qst      := QspiHarvardState.ofQ st.2.2.2.2.2.1
  let ust      := UartFifo12State.ofQ st.2.2.2.2.2.2.1
  let icst     := ICacheHarvardState.ofQ st.2.2.2.2.2.2.2.2.2.1
  let mmioOffQ := st.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let qReady   := warmRstN &&& BitVec.ofBool (qst.state == 0#4)
  let qCommit  := warmRstN &&& (BitVec.ofBool (qst.state == 6#4) |||
                                BitVec.ofBool (qst.state == 11#4))
  let qWv      := qCommit &&& (BitVec.ofBool (qst.isWrite == 0#1) &&&
                               BitVec.ofBool (qst.rawActQ == 0#1))
  let stReady  := qReady &&& BitVec.ofBool (icst.ccState == 0#2)
  let adcBusy  := BitVec.ofBool (BitVec.ofBool (tv0HAdcState st == 0#2) == 0#1)
  let wfiRdy   := stReady &&& (BitVec.ofBool (ust.txBusy == 0#1) &&&
                    (BitVec.ofBool (ust.rxBusy == 0#1) &&& BitVec.ofBool (adcBusy == 0#1)))
  let mwStRdy  := if (BitVec.ofBool (mmioOffQ == 4#4) != 0#1) = true then wfiRdy else stReady
  let fstRdy   := BitVec.ofBool (qWv == 0#1)
  let isEx     := BitVec.ofBool (fsm == 2#3)
  let isMw     := BitVec.ofBool (fsm == 4#3)
  let isFs     := BitVec.ofBool (fsm == 7#3)
  let memPh    := act &&& (isEx ||| (isMw ||| isFs))
  let memAct   := memPh &&& (memIsLoad ||| memIsStore)
  let hi0      := BitVec.ofBool (effAddr.extractLsb' 24 8 == 0#8)
  let lo0      := BitVec.ofBool (effAddr.extractLsb' 9 12 == 0#12)
  let isMmio   := memAct &&& (hi0 &&& (effAddr.extractLsb' 23 1 &&&
                    (BitVec.ofBool (effAddr.extractLsb' 22 1 == 0#1) &&&
                      (BitVec.ofBool (effAddr.extractLsb' 21 1 == 0#1) &&&
                        (lo0 &&& BitVec.ofBool (effAddr.extractLsb' 8 1 == 0#1))))))
  let noBnc    := BitVec.ofBool (tv0HSleepBounce st inp memIsLoad memIsStore effAddr stWd == 0#1)
  let stFire   := act &&& (memIsStore &&&
                    (((isEx &&& stReady) &&& noBnc) |||
                      ((isMw &&& mwStRdy) ||| (isFs &&& fstRdy))))
  (stFire &&& isMmio) &&& BitVec.ofBool (effAddr.extractLsb' 2 4 == 8#4)

/-- Registered CSR decode & narrow-21b readback pre-mux (Opt 9 C4: returns
`(csrKnown, csrNarrow21, cIsMcycle, cIsMisa, cIsMimpid)` so `timerCycleCnt` is shared cleanly
with MMIO readback in `qTv0BioHarvardSocBody`!). -/
def qSocCsrPreBody {var fn}
    (csrA : QExpr var fn (.bits 12)) (irq : QExpr var fn IrqSdtrigState.qtype)
    (effDbgEn : QExpr var fn (.bits 1)) (mipPre : QExpr var fn (.bits 4)) :
    QEExpr var fn (.pair (.bits 1) (.pair (.bits 21) (.pair (.bits 1) (.pair (.bits 1) (.bits 1)))))
      :=
  (quartz|
    let a := $csrA; let q := $irq
    let cIsMstatus := a == 0x300#12; let cIsMisa := a == 0x301#12
    let cIsMie := a == 0x304#12; let cIsMtvec := a == 0x305#12
    let cIsMepc := a == 0x341#12; let cIsMcause := a == 0x342#12
    let cIsMip := a == 0x344#12; let cIsTdata1 := a == 0x7A1#12
    let cIsMcycle := (a == 0xB00#12) || (a == 0xC00#12)
    let cIsRoZeroId := (a == 0xF11#12) || (a == 0xF12#12) || (a == 0xF14#12)
    let cIsMimpid := a == 0xF13#12; let cIsBringup := a == 0x7C0#12
    let csrKnown :=
      cIsMstatus || cIsMisa || cIsMie || cIsMtvec || cIsMepc || cIsMcause ||
      cIsMip || cIsTdata1 || cIsMcycle || cIsRoZeroId || cIsMimpid || cIsBringup
    let csrNarrow21 :=
      (if cIsMstatus then ((((0#13 ++ q.mstatusMpie) ++ 0#3) ++ q.mstatusMie) ++ 0#3) else 0#21) |||
      (if cIsMie then (0#18 ++ q.mie) else 0#21) |||
      (if cIsMtvec then ((q.mtvecBase ++ 0#5) ++ q.mtvecVect) else 0#21) |||
      (if cIsMepc then (q.mepcHi ++ 0#1) else 0#21) |||
      (if cIsMcause then (0#18 ++ q.mcause) else 0#21) |||
      (if cIsTdata1 then ((0#16 ++ $effDbgEn) ++ 0#4) else 0#21) |||
      (if cIsBringup then ((0#19 ++ q.safeguardTripped) ++ q.wdtFired) else 0#21) |||
      (if cIsMip then (0#17 ++ $mipPre) else 0#21)
    (csrKnown, (csrNarrow21, (cIsMcycle, (cIsMisa, cIsMimpid)))))

/-- 2-stage overlapped `IF/EX` + `18`-FF upper-halfword fetch buffer next-state controller.
Kept cleanly factored so `qTv0BioHarvardSocBody` stays compact (`<= 450` lines) and fetch-buffer
flush/coherence theorems lift compositionally without unfolding the full SoC. -/
def qSocPipeNextBody {var fn} (arg : QExpr var fn SocPipeNextIn.qtype) :
    QEExpr var fn SocPipeNextOut.qtype :=
  (quartz|
    let p := $arg
    let isFetch   := p.fsm == 0#3
    let isSramW   := p.fsm == 1#3
    let isExec    := p.fsm == 2#3
    let isMulWait := p.fsm == 3#3
    let isMemWait := p.fsm == 4#3
    let isFastSt  := p.fsm == 7#3
    let fetchDirectDone :=
      isFetch && p.activeCpu && (!p.qwaitHold) && (!p.fetchTrap) && p.icUncachedDone
    let fetchWordReady := p.activeCpu && (isSramW || fetchDirectDone)
    let ovLoadReady    := p.coreCommit && (!p.isAnyFlush) && p.ovNextReady
    let ovLoadStrad    := p.coreCommit && (!p.isAnyFlush) && p.ovStradNeedHi
    let fsmN :=
      if !p.warmRstN then 0#3
      else if !p.activeCpu then p.fsm
      else if isFetch then
        if p.qwaitHold || p.fetchTrap then 0#3
        else if p.icUncachedDone then (if p.needStraddleCold then 0#3 else 2#3)
        else if p.sramRdHit then 1#3
        else 0#3
      else if isSramW then
        if p.needStraddleCold then (if p.sramWPrefFired then 1#3 else 0#3) else 2#3
      else if p.coreCommit then
        if p.isAnyFlush then (if p.fastRedirHit then 1#3 else 0#3)
        else if p.ovNextReady then 2#3
        else if p.ovPrefFired then 1#3
        else 0#3
      else if isExec then
        if p.isMulOp then 3#3
        else if p.isWfiOp && (!p.wfiReadyPre) then 2#3
        else if p.isLoadOp then
          if p.isMmio && (p.mmioOff == 10#4) && (!p.rawSpiRdReady) then 4#3
          else if (!p.memIsLoad) || p.isMmio || p.isUnmapRd then 6#3
          else if p.icSramRen then 5#3
          else 4#3
        else if p.isStoreOp then
          if (!p.memIsStore) || p.isDtcm ||
              (!p.isPsram && (!p.mmioSleepReq) &&
                (!p.isMmio || ((p.mmioOff != 10#4) && (p.mmioOff != 8#4)))) then 7#3
          else 4#3
        else 0#3
      else if isMulWait then 3#3
      else if isMemWait then
        if p.isStoreOp then 4#3
        else if p.icSramRen then 5#3
        else 4#3
      else if isFastSt then 7#3
      else 0#3
    let irStradN :=
      if !p.warmRstN then 0#1
      else if !p.activeCpu then p.irStrad
      else if fetchWordReady then p.needStraddleCold
      else if isFetch && p.fetchTrap then 0#1
      else if p.coreCommit then (if p.isAnyFlush then 0#1 else p.ovStradNeedHi)
      else p.irStrad
    let loadComb  := (fetchWordReady && p.irStrad) || (ovLoadReady && p.ovStradReady)
    let loadStrad := (fetchWordReady && (!p.irStrad) && p.needStraddleCold) || ovLoadStrad
    let loadDec   :=
      (fetchWordReady && (!p.irStrad) && (!p.needStraddleCold)) ||
      (ovLoadReady && (!p.ovStradReady))
    let irUpd := (!p.warmRstN) || loadComb || loadStrad || loadDec
    let irCombV :=
      p.coldWordSrc[15:0] ++ (if fetchWordReady then p.irWordHi[13:0] else p.fetchHalf[15:2])
    let irNext30 :=
      if !p.warmRstN then 0#30
      else
        (if loadComb then irCombV else 0#30) |||
        (if (!loadComb) && loadStrad then (0#16 ++ p.fetchHalf[15:2]) else 0#30) |||
        (if (!loadComb) && (!loadStrad) && loadDec then p.fetchedInstr[31:2] else 0#30)
    let irWordHiN := if irUpd then irNext30 else p.irWordHi
    let irIsCompN :=
      if !p.warmRstN then 0#1
      else if loadComb then 0#1
      else if loadDec then p.isHalfComp
      else p.irIsComp
    let irValidN :=
      if !p.warmRstN then 0#1
      else if loadComb then 1#1
      else if loadDec then p.fetchedValid
      else p.irValid
    let captureHi16 :=
      p.activeCpu && (isSramW || (p.coreCommit && (!p.isAnyFlush) && p.ovLoadHi16))
    let fbufHi16N :=
      if !p.warmRstN then 0#16
      else if captureHi16 then p.coldWordSrc[31:16]
      else p.fbufHi16
    let fbufValidN :=
      if !p.warmRstN then 0#1
      else if !p.activeCpu then p.fbufValid
      else if isFetch then 0#1
      else if isSramW then 1#1
      else if p.coreCommit then
        if p.isAnyFlush then 0#1
        else if p.ovLoadHi16 then 1#1
        else 0#1
      else if isExec && p.isWfiOp then 0#1
      else p.fbufValid
    let fbufPendN :=
      if !p.warmRstN then 0#1
      else if !p.activeCpu then 0#1
      else if isFetch then 0#1
      else if isSramW then
        if p.needStraddleCold then 0#1 else p.sramWPrefFired
      else if p.coreCommit then
        if p.isAnyFlush then 0#1
        else if p.ovHoldPend then (p.fbufPend && (!p.icSramRen))
        else if p.ovNextReady then p.ovPrefFired
        else 0#1
      else if isExec && p.isWfiOp then 0#1
      else (p.fbufPend && (!p.icSramRen))
    { fsm := fsmN, irStrad := irStradN, irWordHi := irWordHiN, irIsComp := irIsCompN
    , irValid := irValidN, fbufHi16 := fbufHi16N, fbufValid := fbufValidN
    , fbufPend := fbufPendN : SocPipeNextOut.qtype })

/-- Concrete single-cycle wrapper for `qSocPipeNextBody`. -/
def socPipeNext (inp : SocPipeNextIn) : SocPipeNextOut :=
  SocPipeNextOut.ofQ
    (qSocPipeNextBody (var := QType.interp) (fn := QType.interpFn) (.var inp.toQ)).interp

/-- Pass 5C/5D generalized `x20` `qwait` stall predicate (`0` extra FFs):
- `qwMsk[1:0] ≠ 3#2`: 100% bit-identical legacy modes (`0001`/`0010`/`0100`/`1000`/`1100`).
- `qwMsk[1:0] == 3#2`: pin-wait modes (`0011` `WAIT_UI/UIO_EDGE`, `0111` `WAIT_UIO_LOW`, `1011`
  `WAIT_UI/UIO_RISE`, `1111` `WAIT_UIO_HIGH`), all escaping cleanly on `timerWake = wakeCause[0]`.
-/
def qSocQwaitHold {var fn}
    (qwReq : QExpr var fn .bool) (qwMsk : QExpr var fn (.bits 4))
    (cntLo : QExpr var fn (.bits 8)) (uartTxReady uartRxValid : QExpr var fn .bool)
    (uiSync2 uiPrev wakePinMask uioLowSync2 extiMask : QExpr var fn (.bits 8))
    (timerWake : QExpr var fn .bool) : QEExpr var fn .bool :=
  (quartz|
    let m := $qwMsk; let cl := $cntLo; let tw := $timerWake
    let isPinWait  := m[1:0] == 3#2
    let legacyWait :=
      (m[0] && (cl[3:0] != 0#4)) || (m[1] && (cl != 0#8)) ||
      (m[2] && (!$uartTxReady)) || (m[3] && (!$uartRxValid))
    let pinMode   := m[3:2]
    let uiCond8   := if pinMode[1] then ($uiSync2 &&& (~~~$uiPrev)) else ($uiSync2 ^^^ $uiPrev)
    let uioCond8  := if pinMode[1] then (~~~$uioLowSync2) else $uioLowSync2
    let pinVec8   := if pinMode[0] then (uioCond8 &&& $extiMask) else (uiCond8 &&& $wakePinMask)
    let pinWait   := !((pinVec8 != 0#8) || tw)
    $qwReq && (if isPinWait then pinWait else legacyWait))

/-- Concrete wrapper for `qSocQwaitHold`. -/
def socQwaitHold (qwReq : BitVec 1) (qwMsk : BitVec 4) (cntLo : BitVec 8)
    (uartTxReady uartRxValid : BitVec 1)
    (uiSync2 uiPrev wakePinMask uioLowSync2 extiMask : BitVec 8) (timerWake : BitVec 1) :
    BitVec 1 :=
  (qSocQwaitHold (var := QType.interp) (fn := QType.interpFn) (.var qwReq) (.var qwMsk)
    (.var cntLo) (.var uartTxReady) (.var uartRxValid) (.var uiSync2) (.var uiPrev)
    (.var wakePinMask) (.var uioLowSync2) (.var extiMask) (.var timerWake)).interp

/-- Pass 5C sticky first-assertion `EXTI_PEND[7:0]` freeze latch (`mmioOff == 14#4`, `0x38`):
shares ONE 1-bit update enable `extiUpdEn` across all 8 bits for dedicated 1-level ICG inference,
freezes on first nonzero `extiTrig`, and supports W1C clear (`cur &&& ~~~wdLo8`). -/
def qSocExtiNext {var fn}
    (warmRstN extiWr : QExpr var fn .bool)
    (cur extiTrig wdLo8 : QExpr var fn (.bits 8)) : QEExpr var fn (.bits 8) :=
  (quartz|
    let c := $cur; let t := $extiTrig; let wr := $extiWr
    let rem := c &&& (~~~$wdLo8)
    let extiUpdEn := wr || ((c == 0#8) && (t != 0#8))
    let extiValN  := if wr then (if (rem == 0#8) && (t != 0#8) then t else rem) else t
    if !$warmRstN then 0#8 else if extiUpdEn then extiValN else c)

/-- Concrete wrapper for `qSocExtiNext`. -/
def socExtiNext (warmRstN extiWr : BitVec 1) (cur extiTrig wdLo8 : BitVec 8) : BitVec 8 :=
  (qSocExtiNext (var := QType.interp) (fn := QType.interpFn)
    (.var warmRstN) (.var extiWr) (.var cur) (.var extiTrig) (.var wdLo8)).interp

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SocHarvard
