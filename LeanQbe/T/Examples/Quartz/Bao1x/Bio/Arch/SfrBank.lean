/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ApbSfr
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf

/-!
# Baochip-1x BIO Host-Visible APB SFR Bank (`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBank`)

Quartz architectural specification of the complete host-visible APB register bank of `bio_bdma`
(`github.com/baochip/baochip-1x` @ `86d5293`, `bio_bdma.sv` lines 457-654, CERN-OHL-W-2.0):

- **Main APB slave port (`apbs` / `apbx`, `qBioMainSfrBank`, `1,622` FF):**
  50 SFR instances covering 60 distinct word-aligned addresses (`0x000..0x0FC`), decomposed into
  three composable `QFns` groups:
  1. `mainGrpCoreFifoFn` (`0x000..0x048`, 19 SFRs, `510` FF: `490` `apb_sfr2` + `20` wrapper FFs)
  2. `mainGrpQdivIoIrqFn` (`0x050..0x09C`, 19 SFRs, `504` FF: `504` `apb_sfr2`)
  3. `mainGrpDmaFilterFn` (`0x0A0..0x0FC`, 12 SFRs, `608` FF: `608` `apb_sfr2`)
- **Four per-core alias APB slave ports (`apbs_fifo[0..3]` / `apbx_fifo[0..3]`,
  `qBioAliasSfrBank`, `164` FF each = `656` FF total):**
  Shared dynamic-`page` (`BitVec 2`) `aliasSfrBankStepFn` serving 6 SFRs per page
  (`flevel_alias @ 0x00C`, `txf_alias @ 0x010 + 4*p`, `rxf_alias @ 0x020 + 4*p`,
  `event_set_alias @ 0x038`, `event_clr_alias @ 0x03C`, `event_status_alias @ 0x040`;
  `160` `apb_sfr2` + `4` `_ar` wrapper FFs per page).
- **Combined 5-port bank (`qBioSfrBank`, `2,278` FF exact, `hasNoPadding = true`):**
  Matches fabricated silicon flip-flops 1:1 (`2,242` hierarchical `apb_sfr2` FFs + `36`
  ungrouped `apb_ac2r`/`apb_acr`/`apb_asr` wrapper FFs: `8` `sfr_ctrl_self_clear_bits` + `28`
  `*_ar`). All `2,278` flip-flops are in the single `pclk↑` clock domain with asynchronous
  active-low reset `resetn` (`CDN`, resetting all bits to `0`).

### Notable RTL / Silicon Details Preserved Faithfully
1. **12 main-bus registers omitted from `apbx.prdata` (`bio_bdma.sv` lines 461-500):**
   `sfr_dbg_padout` (`0x084`), `sfr_dbg_padoe` (`0x088`), `sfr_mem_gutter` (`0x0A0`),
   `sfr_peri_gutter` (`0x0A4`), `sfr_filter_base_0..3` (`0x0E0, 0x0E8, 0x0F0, 0x0F8`), and
   `sfr_filter_bounds_0..3` (`0x0E4, 0x0EC, 0x0F4, 0x0FC`) are not OR'd into `apbx.prdata`.
   Reads to these addresses return `0#32` (control registers among them are APB write-only).
2. **`sfr_ctrl` (`0x000`, `apb_ac2r`) reads bits `[3:0]` (`en`) only:** bits `[11:4]` read as `0`
   (`assign prdata32 = prdata[3:0] | 32'h0`), while writes update all 12 bits of `regularBits`
   and pulse `ar` (`ctl_action`), loading `selfClearBits` (`{clkdiv_restart, restart}`) on the
   next cycle unless `self_clear` (`ctl_action_sync_ack`) clears them.
3. **`sfr_config` (`0x008`, `10` FF):** all 10 bits including bit 6 (`disable_filter_peri`,
   unconnected at `peri_filter` in `bio_bdma.sv:1478`) exist as flip-flops and read back.
4. **Status registers (`apb_sr` / `apb_asr`) retain `sfrdatarr` in silicon:** synthesis kept the
   unreferenced `sfrdatarr` flip-flops inside every `apb_sfr2` instance with `SRMASK = 0xffffffff`,
   while removing `sfrdatasr` (`FRMASK = 0`) everywhere.
5. **DMA request arrays (`sfr_dmareq_map` `0x0B0..0x0C4`, `sfr_dmareq_stat` `0x0C8..0x0DC`):**
   `QVec (BitVec 32) 6` index `i ∈ 0..5` corresponds to byte offset `base + 4*i`, matching
   SystemVerilog `logic [0:5][31:0]`.

Strictly RTL definitions, checked register table, state-size lemmas, and `.Wf` proofs (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBank

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ApbSfr

public section

/-! ## 1. Named Register Addresses, Constants, & Checked Register-Map Table -/

@[expose] def addrCtrl          : Nat := 0x000
@[expose] def addrCfginfo       : Nat := 0x004
@[expose] def addrConfig        : Nat := 0x008
@[expose] def addrFlevel        : Nat := 0x00C
@[expose] def addrTxf0          : Nat := 0x010
@[expose] def addrTxf1          : Nat := 0x014
@[expose] def addrTxf2          : Nat := 0x018
@[expose] def addrTxf3          : Nat := 0x01C
@[expose] def addrRxf0          : Nat := 0x020
@[expose] def addrRxf1          : Nat := 0x024
@[expose] def addrRxf2          : Nat := 0x028
@[expose] def addrRxf3          : Nat := 0x02C
@[expose] def addrElevel        : Nat := 0x030
@[expose] def addrEtype         : Nat := 0x034
@[expose] def addrEventSet      : Nat := 0x038
@[expose] def addrEventClr      : Nat := 0x03C
@[expose] def addrEventStatus   : Nat := 0x040
@[expose] def addrExtclock      : Nat := 0x044
@[expose] def addrFifoClr       : Nat := 0x048
@[expose] def addrQdiv0         : Nat := 0x050
@[expose] def addrQdiv1         : Nat := 0x054
@[expose] def addrQdiv2         : Nat := 0x058
@[expose] def addrQdiv3         : Nat := 0x05C
@[expose] def addrSyncBypass    : Nat := 0x060
@[expose] def addrIoOeInv       : Nat := 0x064
@[expose] def addrIoOInv        : Nat := 0x068
@[expose] def addrIoIInv        : Nat := 0x06C
@[expose] def addrIrqmask0      : Nat := 0x070
@[expose] def addrIrqmask1      : Nat := 0x074
@[expose] def addrIrqmask2      : Nat := 0x078
@[expose] def addrIrqmask3      : Nat := 0x07C
@[expose] def addrIrqEdge       : Nat := 0x080
@[expose] def addrDbgPadout     : Nat := 0x084
@[expose] def addrDbgPadoe      : Nat := 0x088
@[expose] def addrDbg0          : Nat := 0x090
@[expose] def addrDbg1          : Nat := 0x094
@[expose] def addrDbg2          : Nat := 0x098
@[expose] def addrDbg3          : Nat := 0x09C
@[expose] def addrMemGutter     : Nat := 0x0A0
@[expose] def addrPeriGutter    : Nat := 0x0A4
@[expose] def addrDmareqMap     : Nat := 0x0B0
@[expose] def addrDmareqStat    : Nat := 0x0C8
@[expose] def addrFilterBase0   : Nat := 0x0E0
@[expose] def addrFilterBounds0 : Nat := 0x0E4
@[expose] def addrFilterBase1   : Nat := 0x0E8
@[expose] def addrFilterBounds1 : Nat := 0x0EC
@[expose] def addrFilterBase2   : Nat := 0x0F0
@[expose] def addrFilterBounds2 : Nat := 0x0F4
@[expose] def addrFilterBase3   : Nat := 0x0F8
@[expose] def addrFilterBounds3 : Nat := 0x0FC

/-- Per-core alias TXF address (`0x010 + 4 * page`). -/
@[expose] def addrAliasTxf (page : Nat) : Nat := addrTxf0 + 4 * page

/-- Per-core alias RXF address (`0x020 + 4 * page`). -/
@[expose] def addrAliasRxf (page : Nat) : Nat := addrRxf0 + 4 * page

/-- Hardwired `sfr_cfginfo` constant `{16'd4096, 8'd4, 8'd8} = 0x10000408`. -/
@[expose] def cfginfoConstVal : Nat := 0x10000408

/-- `sfr_cfginfo` as a 32-bit `BitVec`, equal to `4096#16 ++ 4#8 ++ 8#8`. -/
@[expose] def cfginfoConstBv : BitVec 32 := 0x10000408#32

/-- Access primitive kind of a `bio_bdma` SFR instance. -/
inductive SfrAccessKind where
  | cr   -- `apb_cr`: read/write control register (`DW` FF)
  | sr   -- `apb_sr`: read-only status register (`DW` dead `sfrdatarr` FFs in silicon)
  | acr  -- `apb_acr`: control + 1-cycle write-pulse `ar` (`DW + 1` FF)
  | ac2r -- `apb_ac2r`: sticky `[3:0]` + self-clearing `[11:4]` + `ar` (`21` FF, reads `[3:0]`)
  | asr  -- `apb_asr`: status + 1-cycle read-pulse `ar` (`DW + 1` FF)
  deriving DecidableEq, Repr

/-- Checked register-map descriptor for one `bio_bdma` SFR instance. -/
structure SfrRegDesc where
  name      : String
  addr      : Nat
  dw        : Nat
  sfrcnt    : Nat := 1
  resetVal  : Nat := 0
  kind      : SfrAccessKind
  inPrdata  : Bool := true
  sfr2Bits  : Nat := dw * sfrcnt
  extraBits : Nat := 0
  deriving DecidableEq, Repr

/-- All 12-bit byte addresses matched by a descriptor (`addr + 4*i` for `i < sfrcnt`). -/
@[expose] def SfrRegDesc.wordAddrs (r : SfrRegDesc) : List (BitVec 12) :=
  (List.range r.sfrcnt).map fun i => BitVec.ofNat 12 (r.addr + 4 * i)

/-- Complete 50-instance register table of the main `bio_bdma` APB port (`apbs`/`apbx`). -/
@[expose] def mainSfrTable : List SfrRegDesc :=
  [ { name := "sfr_ctrl",           addr := addrCtrl,          dw := 12, kind := .ac2r,
      extraBits := 9 }
  , { name := "sfr_cfginfo",        addr := addrCfginfo,       dw := 32, kind := .sr }
  , { name := "sfr_config",         addr := addrConfig,        dw := 10, kind := .cr }
  , { name := "sfr_flevel",         addr := addrFlevel,        dw := 16, kind := .sr }
  , { name := "sfr_txf0",           addr := addrTxf0,          dw := 32, kind := .acr,
      extraBits := 1 }
  , { name := "sfr_txf1",           addr := addrTxf1,          dw := 32, kind := .acr,
      extraBits := 1 }
  , { name := "sfr_txf2",           addr := addrTxf2,          dw := 32, kind := .acr,
      extraBits := 1 }
  , { name := "sfr_txf3",           addr := addrTxf3,          dw := 32, kind := .acr,
      extraBits := 1 }
  , { name := "sfr_rxf0",           addr := addrRxf0,          dw := 32, kind := .asr,
      extraBits := 1 }
  , { name := "sfr_rxf1",           addr := addrRxf1,          dw := 32, kind := .asr,
      extraBits := 1 }
  , { name := "sfr_rxf2",           addr := addrRxf2,          dw := 32, kind := .asr,
      extraBits := 1 }
  , { name := "sfr_rxf3",           addr := addrRxf3,          dw := 32, kind := .asr,
      extraBits := 1 }
  , { name := "sfr_elevel",         addr := addrElevel,        dw := 32, kind := .cr }
  , { name := "sfr_etype",          addr := addrEtype,         dw := 24, kind := .cr }
  , { name := "sfr_event_set",      addr := addrEventSet,      dw := 24, kind := .acr,
      extraBits := 1 }
  , { name := "sfr_event_clr",      addr := addrEventClr,      dw := 24, kind := .acr,
      extraBits := 1 }
  , { name := "sfr_event_status",   addr := addrEventStatus,   dw := 32, kind := .sr }
  , { name := "sfr_extclock",       addr := addrExtclock,      dw := 24, kind := .cr }
  , { name := "sfr_fifo_clr",       addr := addrFifoClr,       dw := 4,  kind := .acr,
      extraBits := 1 }
  , { name := "sfr_qdiv0",          addr := addrQdiv0,         dw := 32, kind := .cr }
  , { name := "sfr_qdiv1",          addr := addrQdiv1,         dw := 32, kind := .cr }
  , { name := "sfr_qdiv2",          addr := addrQdiv2,         dw := 32, kind := .cr }
  , { name := "sfr_qdiv3",          addr := addrQdiv3,         dw := 32, kind := .cr }
  , { name := "sfr_sync_bypass",    addr := addrSyncBypass,    dw := 32, kind := .cr }
  , { name := "sfr_io_oe_inv",      addr := addrIoOeInv,       dw := 32, kind := .cr }
  , { name := "sfr_io_o_inv",       addr := addrIoOInv,        dw := 32, kind := .cr }
  , { name := "sfr_io_i_inv",       addr := addrIoIInv,        dw := 32, kind := .cr }
  , { name := "sfr_irqmask_0",      addr := addrIrqmask0,      dw := 32, kind := .cr }
  , { name := "sfr_irqmask_1",      addr := addrIrqmask1,      dw := 32, kind := .cr }
  , { name := "sfr_irqmask_2",      addr := addrIrqmask2,      dw := 32, kind := .cr }
  , { name := "sfr_irqmask_3",      addr := addrIrqmask3,      dw := 32, kind := .cr }
  , { name := "sfr_irq_edge",       addr := addrIrqEdge,       dw := 4,  kind := .cr }
  , { name := "sfr_dbg_padout",     addr := addrDbgPadout,     dw := 32, kind := .sr,
      inPrdata := false }
  , { name := "sfr_dbg_padoe",      addr := addrDbgPadoe,      dw := 32, kind := .sr,
      inPrdata := false }
  , { name := "sfr_dbg0",           addr := addrDbg0,          dw := 13, kind := .sr }
  , { name := "sfr_dbg1",           addr := addrDbg1,          dw := 13, kind := .sr }
  , { name := "sfr_dbg2",           addr := addrDbg2,          dw := 13, kind := .sr }
  , { name := "sfr_dbg3",           addr := addrDbg3,          dw := 13, kind := .sr }
  , { name := "sfr_mem_gutter",     addr := addrMemGutter,     dw := 32, kind := .cr,
      inPrdata := false }
  , { name := "sfr_peri_gutter",    addr := addrPeriGutter,    dw := 32, kind := .cr,
      inPrdata := false }
  , { name := "sfr_dmareq_map",     addr := addrDmareqMap,     dw := 32, sfrcnt := 6,
      kind := .cr }
  , { name := "sfr_dmareq_stat",    addr := addrDmareqStat,    dw := 32, sfrcnt := 6,
      kind := .sr }
  , { name := "sfr_filter_base_0",  addr := addrFilterBase0,   dw := 20, kind := .cr,
      inPrdata := false }
  , { name := "sfr_filter_bounds_0", addr := addrFilterBounds0, dw := 20, kind := .cr,
      inPrdata := false }
  , { name := "sfr_filter_base_1",  addr := addrFilterBase1,   dw := 20, kind := .cr,
      inPrdata := false }
  , { name := "sfr_filter_bounds_1", addr := addrFilterBounds1, dw := 20, kind := .cr,
      inPrdata := false }
  , { name := "sfr_filter_base_2",  addr := addrFilterBase2,   dw := 20, kind := .cr,
      inPrdata := false }
  , { name := "sfr_filter_bounds_2", addr := addrFilterBounds2, dw := 20, kind := .cr,
      inPrdata := false }
  , { name := "sfr_filter_base_3",  addr := addrFilterBase3,   dw := 20, kind := .cr,
      inPrdata := false }
  , { name := "sfr_filter_bounds_3", addr := addrFilterBounds3, dw := 20, kind := .cr,
      inPrdata := false }
  ]

/-- Complete 6-instance register table of per-core alias APB page `page ∈ {0, 1, 2, 3}`
(`apbs_fifo[page]` / `apbx_fifo[page]`). -/
@[expose] def aliasSfrTable (page : Nat) : List SfrRegDesc :=
  [ { name := s!"pages_{page}__sfr_flevel_alias",       addr := addrFlevel,
      dw := 16, kind := .sr }
  , { name := s!"pages_{page}__sfr_txf_alias",          addr := addrAliasTxf page,
      dw := 32, kind := .acr, extraBits := 1 }
  , { name := s!"pages_{page}__sfr_rxf_alias",          addr := addrAliasRxf page,
      dw := 32, kind := .asr, extraBits := 1 }
  , { name := s!"pages_{page}__sfr_event_set_alias",    addr := addrEventSet,
      dw := 24, kind := .acr, extraBits := 1 }
  , { name := s!"pages_{page}__sfr_event_clr_alias",    addr := addrEventClr,
      dw := 24, kind := .acr, extraBits := 1 }
  , { name := s!"pages_{page}__sfr_event_status_alias", addr := addrEventStatus,
      dw := 32, kind := .sr }
  ]

/-- All 60 expanded word addresses of the main APB bank. -/
@[expose] def mainSfrAllAddrs : List (BitVec 12) :=
  mainSfrTable.flatMap SfrRegDesc.wordAddrs

/-- All 48 readable word addresses of the main APB bank (`inPrdata = true`). -/
@[expose] def mainSfrReadableAddrs : List (BitVec 12) :=
  (mainSfrTable.filter (·.inPrdata)).flatMap SfrRegDesc.wordAddrs

/-- All 6 word addresses of alias page `page`. -/
@[expose] def aliasSfrAllAddrs (page : Nat) : List (BitVec 12) :=
  (aliasSfrTable page).flatMap SfrRegDesc.wordAddrs

/-! ## 2. Bank Interface Schemas (`quartz_struct!`: State, Inputs, Outputs) -/

-- Group 1 state (`0x000..0x048`, 19 SFRs, `510` FF = `490` `apb_sfr2` + `20` wrapper FFs).
quartz_struct! MainCoreFifoState where
  ctrl        : ApbAc2rState            -- 21 FF (12 regular + 8 self_clear + 1 ar)
  cfginfo     : BitVec 32               -- 32 FF (apb_sr dead sfrdatarr)
  config      : BitVec 10               -- 10 FF
  flevel      : BitVec 16               -- 16 FF (apb_sr dead sfrdatarr)
  txf         : QVec (ApbAcrState 32) 4 -- 4 × 33 = 132 FF
  rxf         : QVec (ApbAsrState 32) 4 -- 4 × 33 = 132 FF
  elevel      : BitVec 32               -- 32 FF
  etype       : BitVec 24               -- 24 FF
  eventSet    : ApbAcrState 24          -- 25 FF
  eventClr    : ApbAcrState 24          -- 25 FF
  eventStatus : BitVec 32               -- 32 FF (apb_sr dead sfrdatarr)
  extclock    : BitVec 24               -- 24 FF
  fifoClr     : ApbAcrState 4           -- 5 FF

-- Group 2 state (`0x050..0x09C`, 19 SFRs, `504` FF = `504` `apb_sfr2`).
quartz_struct! MainQdivIoIrqState where
  qdiv       : QVec (BitVec 32) 4 -- 4 × 32 = 128 FF
  syncBypass : BitVec 32          -- 32 FF
  ioOeInv    : BitVec 32          -- 32 FF
  ioOInv     : BitVec 32          -- 32 FF
  ioIInv     : BitVec 32          -- 32 FF
  irqmask    : QVec (BitVec 32) 4 -- 4 × 32 = 128 FF
  irqEdge    : BitVec 4           -- 4 FF
  dbgPadout  : BitVec 32          -- 32 FF (apb_sr dead sfrdatarr, prdata unconnected)
  dbgPadoe   : BitVec 32          -- 32 FF (apb_sr dead sfrdatarr, prdata unconnected)
  dbg        : QVec (BitVec 13) 4 -- 4 × 13 = 52 FF (apb_sr dead sfrdatarr)

-- Group 3 state (`0x0A0..0x0FC`, 12 SFRs, `608` FF = `608` `apb_sfr2`).
quartz_struct! MainDmaFilterState where
  memGutter    : BitVec 32          -- 32 FF (prdata unconnected, write-only)
  periGutter   : BitVec 32          -- 32 FF (prdata unconnected, write-only)
  dmareqMap    : QVec (BitVec 32) 6 -- 192 FF (0x0B0..0x0C4)
  dmareqStat   : QVec (BitVec 32) 6 -- 192 FF (0x0C8..0x0DC, apb_sr dead sfrdatarr)
  filterBase   : QVec (BitVec 20) 4 -- 4 × 20 = 80 FF (prdata unconnected, write-only)
  filterBounds : QVec (BitVec 20) 4 -- 4 × 20 = 80 FF (prdata unconnected, write-only)

-- Complete main APB bank state (`1,622` FF exact = `510 + 504 + 608`).
quartz_struct! MainSfrState where
  coreFifo  : MainCoreFifoState
  qdivIoIrq : MainQdivIoIrqState
  dmaFilter : MainDmaFilterState

-- Per-core alias page state (`164` FF exact = `160` `apb_sfr2` + `4` `_ar` wrapper FFs).
quartz_struct! AliasSfrState where
  flevelAlias      : BitVec 16       -- 16 FF (apb_sr dead sfrdatarr)
  txfAlias         : ApbAcrState 32  -- 33 FF
  rxfAlias         : ApbAsrState 32  -- 33 FF
  eventSetAlias    : ApbAcrState 24  -- 25 FF
  eventClrAlias    : ApbAcrState 24  -- 25 FF
  eventStatusAlias : BitVec 32       -- 32 FF (apb_sr dead sfrdatarr)

-- Combined 5-port BIO SFR bank state (`2,278` FF exact = `1,622` main + `4 × 164` alias).
quartz_struct! BioSfrBankState where
  main  : MainSfrState
  pages : QVec AliasSfrState 4

-- Group 1 (`CoreFifo`) input bundle.
quartz_struct! MainCoreFifoIn where
  resetn           : BitVec 1
  apbs             : ApbSlaveIn
  ctlActionSyncAck : BitVec 1
  pclkRegfifoLevel : QVec (BitVec 4) 4
  fdout            : QVec (BitVec 32) 4
  pclkEventStatus  : BitVec 32

-- Group 1 (`CoreFifo`) output bundle.
quartz_struct! MainCoreFifoOut where
  prdata              : BitVec 32
  en                  : BitVec 4
  restart             : BitVec 4
  clkdivRestart       : BitVec 4
  ctlAction           : BitVec 1
  snapOutputToWhich   : BitVec 2
  snapOutputToQuantum : BitVec 1
  snapInputToWhich    : BitVec 2
  snapInputToQuantum  : BitVec 1
  disableFilterPeri   : BitVec 1
  disableFilterMem    : BitVec 1
  clockingMode        : BitVec 2
  fdin                : QVec (BitVec 32) 4
  push                : BitVec 4
  pull                : BitVec 4
  fifoEventLevel      : QVec (BitVec 4) 8
  fifoEventLtMask     : BitVec 8
  fifoEventEqMask     : BitVec 8
  fifoEventGtMask     : BitVec 8
  pclkEventSet        : BitVec 24
  pclkEventSetValid   : BitVec 1
  pclkEventClr        : BitVec 24
  pclkEventClrValid   : BitVec 1
  useExtclk           : BitVec 4
  extclkGpio          : QVec (BitVec 5) 4
  fifoToReset         : BitVec 4
  doFifoClr           : BitVec 1

-- Group 2 (`QdivIoIrq`) input bundle.
quartz_struct! MainQdivIoIrqIn where
  resetn  : BitVec 1
  apbs    : ApbSlaveIn
  gpioOut : BitVec 32
  gpioDir : BitVec 32
  trap    : BitVec 4
  dbgPc   : QVec (BitVec 12) 4

-- Group 2 (`QdivIoIrq`) output bundle.
quartz_struct! MainQdivIoIrqOut where
  prdata     : BitVec 32
  divInt     : QVec (BitVec 16) 4
  divFrac    : QVec (BitVec 8) 4
  unusedDiv  : QVec (BitVec 8) 4
  syncBypass : BitVec 32
  oeInvert   : BitVec 32
  outInvert  : BitVec 32
  inInvert   : BitVec 32
  irqmask    : QVec (BitVec 32) 4
  irqEdge    : BitVec 4

-- Group 3 (`DmaFilter`) input bundle.
quartz_struct! MainDmaFilterIn where
  resetn   : BitVec 1
  apbs     : ApbSlaveIn
  srEvstat : QVec (BitVec 32) 6

-- Group 3 (`DmaFilter`) output bundle.
quartz_struct! MainDmaFilterOut where
  prdata       : BitVec 32
  memGutter    : BitVec 32
  periGutter   : BitVec 32
  crEvmap      : QVec (BitVec 32) 6
  filterBase   : QVec (BitVec 20) 4
  filterBounds : QVec (BitVec 20) 4

-- Complete main APB bank input bundle (named fields matching `bio_bdma.sv`).
quartz_struct! MainSfrIn where
  resetn           : BitVec 1
  apbs             : ApbSlaveIn
  ctlActionSyncAck : BitVec 1
  pclkRegfifoLevel : QVec (BitVec 4) 4
  fdout            : QVec (BitVec 32) 4
  pclkEventStatus  : BitVec 32
  gpioOut          : BitVec 32
  gpioDir          : BitVec 32
  trap             : BitVec 4
  dbgPc            : QVec (BitVec 12) 4
  srEvstat         : QVec (BitVec 32) 6

-- Complete main APB bank output bundle (named fields matching `bio_bdma.sv`).
quartz_struct! MainSfrOut where
  apbx                : ApbSlaveOut
  en                  : BitVec 4
  restart             : BitVec 4
  clkdivRestart       : BitVec 4
  ctlAction           : BitVec 1
  snapOutputToWhich   : BitVec 2
  snapOutputToQuantum : BitVec 1
  snapInputToWhich    : BitVec 2
  snapInputToQuantum  : BitVec 1
  disableFilterPeri   : BitVec 1
  disableFilterMem    : BitVec 1
  clockingMode        : BitVec 2
  fdin                : QVec (BitVec 32) 4
  push                : BitVec 4
  pull                : BitVec 4
  fifoEventLevel      : QVec (BitVec 4) 8
  fifoEventLtMask     : BitVec 8
  fifoEventEqMask     : BitVec 8
  fifoEventGtMask     : BitVec 8
  pclkEventSet        : BitVec 24
  pclkEventSetValid   : BitVec 1
  pclkEventClr        : BitVec 24
  pclkEventClrValid   : BitVec 1
  useExtclk           : BitVec 4
  extclkGpio          : QVec (BitVec 5) 4
  fifoToReset         : BitVec 4
  doFifoClr           : BitVec 1
  divInt              : QVec (BitVec 16) 4
  divFrac             : QVec (BitVec 8) 4
  unusedDiv           : QVec (BitVec 8) 4
  syncBypass          : BitVec 32
  oeInvert            : BitVec 32
  outInvert           : BitVec 32
  inInvert            : BitVec 32
  irqmask             : QVec (BitVec 32) 4
  irqEdge             : BitVec 4
  memGutter           : BitVec 32
  periGutter          : BitVec 32
  crEvmap             : QVec (BitVec 32) 6
  filterBase          : QVec (BitVec 20) 4
  filterBounds        : QVec (BitVec 20) 4

-- Per-core alias page input bundle (`apbs_fifo[p]` + shared status wires).
quartz_struct! AliasSfrIn where
  resetn           : BitVec 1
  apbsFifo         : ApbSlaveIn
  pclkRegfifoLevel : QVec (BitVec 4) 4
  fdout            : BitVec 32
  pclkEventStatus  : BitVec 32

-- Dynamic-page step input bundle for shared `aliasSfrBankStepFn`.
quartz_struct! AliasSfrDynIn where
  page             : BitVec 2
  resetn           : BitVec 1
  apbsFifo         : ApbSlaveIn
  pclkRegfifoLevel : QVec (BitVec 4) 4
  fdout            : BitVec 32
  pclkEventStatus  : BitVec 32

-- Per-core alias page output bundle (`apbx_fifo[p]` + per-page alias wires).
quartz_struct! AliasSfrOut where
  apbxFifo                : ApbSlaveOut
  fdinAlias               : BitVec 32
  pushAlias               : BitVec 1
  pullAlias               : BitVec 1
  pclkEventSetAlias       : BitVec 24
  pclkEventSetValidAlias  : BitVec 1
  pclkEventClrAlias       : BitVec 24
  pclkEventClrValidAlias  : BitVec 1

-- Combined 5-port BIO SFR bank input bundle (deduplicating shared status inputs).
quartz_struct! BioSfrBankIn where
  resetn           : BitVec 1
  apbs             : ApbSlaveIn
  apbsFifo         : QVec ApbSlaveIn 4
  ctlActionSyncAck : BitVec 1
  pclkRegfifoLevel : QVec (BitVec 4) 4
  fdout            : QVec (BitVec 32) 4
  pclkEventStatus  : BitVec 32
  gpioOut          : BitVec 32
  gpioDir          : BitVec 32
  trap             : BitVec 4
  dbgPc            : QVec (BitVec 12) 4
  srEvstat         : QVec (BitVec 32) 6

-- Combined 5-port BIO SFR bank output bundle (`main` + 4 `pages`).
quartz_struct! BioSfrBankOut where
  main  : MainSfrOut
  pages : QVec AliasSfrOut 4

/-! ## 3. Exact State-Size, Zero-Padding, & Table-Accounting Theorems (`<= std3`) -/

/-- Exact flip-flop accounting and zero-padding verification across all BIO SFR bank state
schemas (`1,622` main + `4 × 164 = 656` alias = **`2,278` FF exact**). -/
theorem bioSfrBank_state_size :
    MainCoreFifoState.qtype.size = 510 ∧ MainCoreFifoState.qtype.hasNoPadding = true ∧
    MainQdivIoIrqState.qtype.size = 504 ∧ MainQdivIoIrqState.qtype.hasNoPadding = true ∧
    MainDmaFilterState.qtype.size = 608 ∧ MainDmaFilterState.qtype.hasNoPadding = true ∧
    MainSfrState.qtype.size = 1622 ∧ MainSfrState.qtype.hasNoPadding = true ∧
    AliasSfrState.qtype.size = 164 ∧ AliasSfrState.qtype.hasNoPadding = true ∧
    BioSfrBankState.qtype.size = 2278 ∧ BioSfrBankState.qtype.hasNoPadding = true := by
  decide

/-- Exact register-table accounting: 50 main SFRs (`1,602` `apb_sfr2` + `20` wrapper = `1,622` FF),
6 SFRs per alias page (`160` `apb_sfr2` + `4` wrapper = `164` FF), total `2,242` `apb_sfr2` + `36`
wrapper = `2,278` FF, and all 60 main / 6 per-page word addresses are pairwise distinct. -/
theorem bioSfrTable_checks :
    mainSfrTable.length = 50 ∧
    mainSfrTable.foldl (fun a r => a + r.sfr2Bits) 0 = 1602 ∧
    mainSfrTable.foldl (fun a r => a + r.extraBits) 0 = 20 ∧
    mainSfrAllAddrs.length = 60 ∧
    mainSfrAllAddrs.Nodup ∧
    mainSfrReadableAddrs.length = 48 ∧
    (∀ p : Fin 4,
      (aliasSfrTable p.1).length = 6 ∧
      (aliasSfrTable p.1).foldl (fun a r => a + r.sfr2Bits) 0 = 160 ∧
      (aliasSfrTable p.1).foldl (fun a r => a + r.extraBits) 0 = 4 ∧
      (aliasSfrAllAddrs p.1).Nodup) := by
  decide

/-! ## 4. Modular `QFns` Group Implementations -/

/-- Group 1 (`0x000..0x048`, 19 SFRs, `510` FF) step function (`sfrlock = 0`). -/
@[expose] def mainGrpCoreFifoFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair MainCoreFifoState.qtype MainCoreFifoIn.qtype)
                (.pair MainCoreFifoState.qtype MainCoreFifoOut.qtype) :=
  (quartz|
    fn step_main_core_fifo (arg : .pair MainCoreFifoState.qtype MainCoreFifoIn.qtype) :
        .pair MainCoreFifoState.qtype MainCoreFifoOut.qtype :=
      let (st, inp) := arg
      let crIn : ApbCrIn := { resetn := inp.resetn, apbs := inp.apbs, sfrlock := false }
      let ctrlIn : ApbAc2rIn := {
        resetn := inp.resetn, apbs := inp.apbs, sfrlock := false,
        selfClear := inp.ctlActionSyncAck
      }
      let (ctrl', ctrlOut) := $(stepApbAc2r addrCtrl 0 0xfff (quartz| st.ctrl) (quartz| ctrlIn))
      let cfginfoIn : ApbSrIn 32 := {
        resetn := inp.resetn, apbs := inp.apbs, sfrlock := false, sr := $(cfginfoConstVal)#32
      }
      let cfginfoSt : ApbSfr2WordState 32 := { sfrdatarr := st.cfginfo }
      let (cfginfo', prCfginfo) := $(stepApbSr
        { addr := addrCfginfo, dw := 32, srmask := 0xffffffff }
        (quartz| cfginfoSt) (quartz| cfginfoIn))
      let configSt : ApbSfr2WordState 10 := { sfrdatarr := st.config }
      let (config', configOut) := $(stepApbCr { addr := addrConfig, dw := 10 }
        (quartz| configSt) (quartz| crIn))
      let flevelSr : .bits 16 :=
        inp.pclkRegfifoLevel[3] ++ inp.pclkRegfifoLevel[2] ++
        inp.pclkRegfifoLevel[1] ++ inp.pclkRegfifoLevel[0]
      let flevelIn : ApbSrIn 16 := {
        resetn := inp.resetn, apbs := inp.apbs, sfrlock := false, sr := flevelSr
      }
      let flevelSt : ApbSfr2WordState 16 := { sfrdatarr := st.flevel }
      let (flevel', prFlevel) := $(stepApbSr
        { addr := addrFlevel, dw := 16, srmask := 0xffffffff }
        (quartz| flevelSt) (quartz| flevelIn))
      let (txf0', txf0Out) := $(stepApbAcr { addr := addrTxf0, dw := 32 }
        (quartz| st.txf[0]) (quartz| crIn))
      let (txf1', txf1Out) := $(stepApbAcr { addr := addrTxf1, dw := 32 }
        (quartz| st.txf[1]) (quartz| crIn))
      let (txf2', txf2Out) := $(stepApbAcr { addr := addrTxf2, dw := 32 }
        (quartz| st.txf[2]) (quartz| crIn))
      let (txf3', txf3Out) := $(stepApbAcr { addr := addrTxf3, dw := 32 }
        (quartz| st.txf[3]) (quartz| crIn))
      let rxf0In : ApbSrIn 32 := {
        resetn := inp.resetn, apbs := inp.apbs, sfrlock := false, sr := inp.fdout[0]
      }
      let rxf1In : ApbSrIn 32 := {
        resetn := inp.resetn, apbs := inp.apbs, sfrlock := false, sr := inp.fdout[1]
      }
      let rxf2In : ApbSrIn 32 := {
        resetn := inp.resetn, apbs := inp.apbs, sfrlock := false, sr := inp.fdout[2]
      }
      let rxf3In : ApbSrIn 32 := {
        resetn := inp.resetn, apbs := inp.apbs, sfrlock := false, sr := inp.fdout[3]
      }
      let (rxf0', rxf0Out) := $(stepApbAsr { addr := addrRxf0, dw := 32, srmask := 0xffffffff }
        (quartz| st.rxf[0]) (quartz| rxf0In))
      let (rxf1', rxf1Out) := $(stepApbAsr { addr := addrRxf1, dw := 32, srmask := 0xffffffff }
        (quartz| st.rxf[1]) (quartz| rxf1In))
      let (rxf2', rxf2Out) := $(stepApbAsr { addr := addrRxf2, dw := 32, srmask := 0xffffffff }
        (quartz| st.rxf[2]) (quartz| rxf2In))
      let (rxf3', rxf3Out) := $(stepApbAsr { addr := addrRxf3, dw := 32, srmask := 0xffffffff }
        (quartz| st.rxf[3]) (quartz| rxf3In))
      let elevelSt : ApbSfr2WordState 32 := { sfrdatarr := st.elevel }
      let (elevel', elevelOut) := $(stepApbCr { addr := addrElevel, dw := 32 }
        (quartz| elevelSt) (quartz| crIn))
      let etypeSt : ApbSfr2WordState 24 := { sfrdatarr := st.etype }
      let (etype', etypeOut) := $(stepApbCr { addr := addrEtype, dw := 24 }
        (quartz| etypeSt) (quartz| crIn))
      let (evSet', evSetOut) := $(stepApbAcr { addr := addrEventSet, dw := 24 }
        (quartz| st.eventSet) (quartz| crIn))
      let (evClr', evClrOut) := $(stepApbAcr { addr := addrEventClr, dw := 24 }
        (quartz| st.eventClr) (quartz| crIn))
      let evStatIn : ApbSrIn 32 := {
        resetn := inp.resetn, apbs := inp.apbs, sfrlock := false, sr := inp.pclkEventStatus
      }
      let evStatSt : ApbSfr2WordState 32 := { sfrdatarr := st.eventStatus }
      let (evStat', prEvStat) := $(stepApbSr
        { addr := addrEventStatus, dw := 32, srmask := 0xffffffff }
        (quartz| evStatSt) (quartz| evStatIn))
      let extclkSt : ApbSfr2WordState 24 := { sfrdatarr := st.extclock }
      let (extclk', extclkOut) := $(stepApbCr { addr := addrExtclock, dw := 24 }
        (quartz| extclkSt) (quartz| crIn))
      let (fclr', fclrOut) := $(stepApbAcr { addr := addrFifoClr, dw := 4 }
        (quartz| st.fifoClr) (quartz| crIn))
      let prA := (ctrlOut.prdata32 ||| prCfginfo) ||| (configOut.prdata32 ||| prFlevel)
      let prB := (txf0Out.prdata32 ||| txf1Out.prdata32) ||| (txf2Out.prdata32 ||| txf3Out.prdata32)
      let prC := (rxf0Out.prdata32 ||| rxf1Out.prdata32) ||| (rxf2Out.prdata32 ||| rxf3Out.prdata32)
      let prD := (elevelOut.prdata32 ||| etypeOut.prdata32) |||
                 (evSetOut.prdata32 ||| evClrOut.prdata32)
      let prE := prEvStat ||| (extclkOut.prdata32 ||| fclrOut.prdata32)
      let prGrp := (prA ||| prB) ||| ((prC ||| prD) ||| prE)
      let st' : MainCoreFifoState := {
        ctrl := ctrl', cfginfo := cfginfo'.sfrdatarr, config := config'.sfrdatarr,
        flevel := flevel'.sfrdatarr,
        txf := #[txf0', txf1', txf2', txf3'],
        rxf := #[rxf0', rxf1', rxf2', rxf3'],
        elevel := elevel'.sfrdatarr, etype := etype'.sfrdatarr,
        eventSet := evSet', eventClr := evClr',
        eventStatus := evStat'.sfrdatarr, extclock := extclk'.sfrdatarr,
        fifoClr := fclr'
      }
      let cCr := ctrlOut.cr
      let cfgCr := configOut.cr
      let elCr := elevelOut.cr
      let etCr := etypeOut.cr
      let exCr := extclkOut.cr
      let out : MainCoreFifoOut := {
        prdata := prGrp,
        en := cCr[3:0], restart := cCr[7:4], clkdivRestart := cCr[11:8],
        ctlAction := ctrlOut.ar,
        snapOutputToWhich := cfgCr[1:0], snapOutputToQuantum := cfgCr[2],
        snapInputToWhich := cfgCr[4:3], snapInputToQuantum := cfgCr[5],
        disableFilterPeri := cfgCr[6], disableFilterMem := cfgCr[7],
        clockingMode := cfgCr[9:8],
        fdin := #[txf0Out.cr, txf1Out.cr, txf2Out.cr, txf3Out.cr],
        push := txf3Out.ar ++ txf2Out.ar ++ txf1Out.ar ++ txf0Out.ar,
        pull := rxf3Out.ar ++ rxf2Out.ar ++ rxf1Out.ar ++ rxf0Out.ar,
        fifoEventLevel := #[elCr[3:0], elCr[7:4], elCr[11:8], elCr[15:12],
                            elCr[19:16], elCr[23:20], elCr[27:24], elCr[31:28]],
        fifoEventLtMask := etCr[7:0], fifoEventEqMask := etCr[15:8],
        fifoEventGtMask := etCr[23:16],
        pclkEventSet := evSetOut.cr, pclkEventSetValid := evSetOut.ar,
        pclkEventClr := evClrOut.cr, pclkEventClrValid := evClrOut.ar,
        useExtclk := exCr[3:0],
        extclkGpio := #[exCr[8:4], exCr[13:9], exCr[18:14], exCr[23:19]],
        fifoToReset := fclrOut.cr, doFifoClr := fclrOut.ar
      }
      (st', out))

/-- Group 2 (`0x050..0x09C`, 19 SFRs, `504` FF) step function (`sfrlock = 0`).
Note: `sfr_dbg_padout` (`0x084`) and `sfr_dbg_padoe` (`0x088`) are stepped (matching silicon
`sfrdatarr` flops) but omitted from `prdata` exactly as in `bio_bdma.sv` lines 461-500. -/
@[expose] def mainGrpQdivIoIrqFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair MainQdivIoIrqState.qtype MainQdivIoIrqIn.qtype)
                (.pair MainQdivIoIrqState.qtype MainQdivIoIrqOut.qtype) :=
  (quartz|
    fn step_main_qdiv_io_irq (arg : .pair MainQdivIoIrqState.qtype MainQdivIoIrqIn.qtype) :
        .pair MainQdivIoIrqState.qtype MainQdivIoIrqOut.qtype :=
      let (st, inp) := arg
      let crIn : ApbCrIn := { resetn := inp.resetn, apbs := inp.apbs, sfrlock := false }
      let qd0St : ApbSfr2WordState 32 := { sfrdatarr := st.qdiv[0] }
      let (qd0', qd0Out) := $(stepApbCr { addr := addrQdiv0, dw := 32 }
        (quartz| qd0St) (quartz| crIn))
      let qd1St : ApbSfr2WordState 32 := { sfrdatarr := st.qdiv[1] }
      let (qd1', qd1Out) := $(stepApbCr { addr := addrQdiv1, dw := 32 }
        (quartz| qd1St) (quartz| crIn))
      let qd2St : ApbSfr2WordState 32 := { sfrdatarr := st.qdiv[2] }
      let (qd2', qd2Out) := $(stepApbCr { addr := addrQdiv2, dw := 32 }
        (quartz| qd2St) (quartz| crIn))
      let qd3St : ApbSfr2WordState 32 := { sfrdatarr := st.qdiv[3] }
      let (qd3', qd3Out) := $(stepApbCr { addr := addrQdiv3, dw := 32 }
        (quartz| qd3St) (quartz| crIn))
      let sbSt : ApbSfr2WordState 32 := { sfrdatarr := st.syncBypass }
      let (sb', sbOut) := $(stepApbCr { addr := addrSyncBypass, dw := 32 }
        (quartz| sbSt) (quartz| crIn))
      let oeSt : ApbSfr2WordState 32 := { sfrdatarr := st.ioOeInv }
      let (oe', oeOut) := $(stepApbCr { addr := addrIoOeInv, dw := 32 }
        (quartz| oeSt) (quartz| crIn))
      let ooSt : ApbSfr2WordState 32 := { sfrdatarr := st.ioOInv }
      let (oo', ooOut) := $(stepApbCr { addr := addrIoOInv, dw := 32 }
        (quartz| ooSt) (quartz| crIn))
      let oiSt : ApbSfr2WordState 32 := { sfrdatarr := st.ioIInv }
      let (oi', oiOut) := $(stepApbCr { addr := addrIoIInv, dw := 32 }
        (quartz| oiSt) (quartz| crIn))
      let im0St : ApbSfr2WordState 32 := { sfrdatarr := st.irqmask[0] }
      let (im0', im0Out) := $(stepApbCr { addr := addrIrqmask0, dw := 32 }
        (quartz| im0St) (quartz| crIn))
      let im1St : ApbSfr2WordState 32 := { sfrdatarr := st.irqmask[1] }
      let (im1', im1Out) := $(stepApbCr { addr := addrIrqmask1, dw := 32 }
        (quartz| im1St) (quartz| crIn))
      let im2St : ApbSfr2WordState 32 := { sfrdatarr := st.irqmask[2] }
      let (im2', im2Out) := $(stepApbCr { addr := addrIrqmask2, dw := 32 }
        (quartz| im2St) (quartz| crIn))
      let im3St : ApbSfr2WordState 32 := { sfrdatarr := st.irqmask[3] }
      let (im3', im3Out) := $(stepApbCr { addr := addrIrqmask3, dw := 32 }
        (quartz| im3St) (quartz| crIn))
      let ieSt : ApbSfr2WordState 4 := { sfrdatarr := st.irqEdge }
      let (ie', ieOut) := $(stepApbCr { addr := addrIrqEdge, dw := 4 }
        (quartz| ieSt) (quartz| crIn))
      let padoutIn : ApbSrIn 32 := {
        resetn := inp.resetn, apbs := inp.apbs, sfrlock := false, sr := inp.gpioOut
      }
      let padoeIn : ApbSrIn 32 := {
        resetn := inp.resetn, apbs := inp.apbs, sfrlock := false, sr := inp.gpioDir
      }
      let padoutSt : ApbSfr2WordState 32 := { sfrdatarr := st.dbgPadout }
      let (padout', _prPadout) := $(stepApbSr
        { addr := addrDbgPadout, dw := 32, srmask := 0xffffffff }
        (quartz| padoutSt) (quartz| padoutIn))
      let padoeSt : ApbSfr2WordState 32 := { sfrdatarr := st.dbgPadoe }
      let (padoe', _prPadoe) := $(stepApbSr
        { addr := addrDbgPadoe, dw := 32, srmask := 0xffffffff }
        (quartz| padoeSt) (quartz| padoeIn))
      let dbg0In : ApbSrIn 13 := {
        resetn := inp.resetn, apbs := inp.apbs, sfrlock := false,
        sr := inp.trap[0] ++ inp.dbgPc[0]
      }
      let dbg1In : ApbSrIn 13 := {
        resetn := inp.resetn, apbs := inp.apbs, sfrlock := false,
        sr := inp.trap[1] ++ inp.dbgPc[1]
      }
      let dbg2In : ApbSrIn 13 := {
        resetn := inp.resetn, apbs := inp.apbs, sfrlock := false,
        sr := inp.trap[2] ++ inp.dbgPc[2]
      }
      let dbg3In : ApbSrIn 13 := {
        resetn := inp.resetn, apbs := inp.apbs, sfrlock := false,
        sr := inp.trap[3] ++ inp.dbgPc[3]
      }
      let dbg0St : ApbSfr2WordState 13 := { sfrdatarr := st.dbg[0] }
      let (dbg0', prDbg0) := $(stepApbSr { addr := addrDbg0, dw := 13, srmask := 0xffffffff }
        (quartz| dbg0St) (quartz| dbg0In))
      let dbg1St : ApbSfr2WordState 13 := { sfrdatarr := st.dbg[1] }
      let (dbg1', prDbg1) := $(stepApbSr { addr := addrDbg1, dw := 13, srmask := 0xffffffff }
        (quartz| dbg1St) (quartz| dbg1In))
      let dbg2St : ApbSfr2WordState 13 := { sfrdatarr := st.dbg[2] }
      let (dbg2', prDbg2) := $(stepApbSr { addr := addrDbg2, dw := 13, srmask := 0xffffffff }
        (quartz| dbg2St) (quartz| dbg2In))
      let dbg3St : ApbSfr2WordState 13 := { sfrdatarr := st.dbg[3] }
      let (dbg3', prDbg3) := $(stepApbSr { addr := addrDbg3, dw := 13, srmask := 0xffffffff }
        (quartz| dbg3St) (quartz| dbg3In))
      let prA := (qd0Out.prdata32 ||| qd1Out.prdata32) ||| (qd2Out.prdata32 ||| qd3Out.prdata32)
      let prB := (sbOut.prdata32 ||| oeOut.prdata32) ||| (ooOut.prdata32 ||| oiOut.prdata32)
      let prC := (im0Out.prdata32 ||| im1Out.prdata32) ||| (im2Out.prdata32 ||| im3Out.prdata32)
      let prD := ieOut.prdata32 ||| ((prDbg0 ||| prDbg1) ||| (prDbg2 ||| prDbg3))
      let prGrp := (prA ||| prB) ||| (prC ||| prD)
      let st' : MainQdivIoIrqState := {
        qdiv := #[qd0'.sfrdatarr, qd1'.sfrdatarr, qd2'.sfrdatarr, qd3'.sfrdatarr],
        syncBypass := sb'.sfrdatarr, ioOeInv := oe'.sfrdatarr,
        ioOInv := oo'.sfrdatarr, ioIInv := oi'.sfrdatarr,
        irqmask := #[im0'.sfrdatarr, im1'.sfrdatarr, im2'.sfrdatarr, im3'.sfrdatarr],
        irqEdge := ie'.sfrdatarr,
        dbgPadout := padout'.sfrdatarr, dbgPadoe := padoe'.sfrdatarr,
        dbg := #[dbg0'.sfrdatarr, dbg1'.sfrdatarr, dbg2'.sfrdatarr, dbg3'.sfrdatarr]
      }
      let out : MainQdivIoIrqOut := {
        prdata := prGrp,
        divInt := #[qd0Out.cr[31:16], qd1Out.cr[31:16], qd2Out.cr[31:16], qd3Out.cr[31:16]],
        divFrac := #[qd0Out.cr[15:8], qd1Out.cr[15:8], qd2Out.cr[15:8], qd3Out.cr[15:8]],
        unusedDiv := #[qd0Out.cr[7:0], qd1Out.cr[7:0], qd2Out.cr[7:0], qd3Out.cr[7:0]],
        syncBypass := sbOut.cr, oeInvert := oeOut.cr,
        outInvert := ooOut.cr, inInvert := oiOut.cr,
        irqmask := #[im0Out.cr, im1Out.cr, im2Out.cr, im3Out.cr],
        irqEdge := ieOut.cr
      }
      (st', out))

/-- Group 3 (`0x0A0..0x0FC`, 12 SFRs, `608` FF) step function (`sfrlock = 0`).
Note: only `sfr_dmareq_map` (`0x0B0..0x0C4`) and `sfr_dmareq_stat` (`0x0C8..0x0DC`) contribute
to `prdata`; `sfr_mem_gutter`, `sfr_peri_gutter`, and `sfr_filter_{base,bounds}_0..3` are omitted
from `apbx.prdata` in `bio_bdma.sv` lines 461-500 (write-only from APB). -/
@[expose] def mainGrpDmaFilterFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair MainDmaFilterState.qtype MainDmaFilterIn.qtype)
                (.pair MainDmaFilterState.qtype MainDmaFilterOut.qtype) :=
  (quartz|
    fn step_main_dma_filter (arg : .pair MainDmaFilterState.qtype MainDmaFilterIn.qtype) :
        .pair MainDmaFilterState.qtype MainDmaFilterOut.qtype :=
      let (st, inp) := arg
      let crIn : ApbCrIn := { resetn := inp.resetn, apbs := inp.apbs, sfrlock := false }
      let mgSt : ApbSfr2WordState 32 := { sfrdatarr := st.memGutter }
      let (mg', mgOut) := $(stepApbCr { addr := addrMemGutter, dw := 32 }
        (quartz| mgSt) (quartz| crIn))
      let pgSt : ApbSfr2WordState 32 := { sfrdatarr := st.periGutter }
      let (pg', pgOut) := $(stepApbCr { addr := addrPeriGutter, dw := 32 }
        (quartz| pgSt) (quartz| crIn))
      let dmMapSt : ApbSfr2MultiState 32 6 := { sfrdatarr := st.dmareqMap }
      let (dmMap', dmMapOut) := $(stepApbCrMulti
        { addr := addrDmareqMap, dw := 32, sfrcnt := 6 }
        (quartz| dmMapSt) (quartz| crIn))
      let dmStatIn : ApbSrMultiIn 32 6 := {
        resetn := inp.resetn, apbs := inp.apbs, sfrlock := false, sr := inp.srEvstat
      }
      let dmStatSt : ApbSfr2MultiState 32 6 := { sfrdatarr := st.dmareqStat }
      let (dmStat', prDmStat) := $(stepApbSrMulti
        { addr := addrDmareqStat, dw := 32, sfrcnt := 6, srmask := 0xffffffff }
        (quartz| dmStatSt) (quartz| dmStatIn))
      let fb0St : ApbSfr2WordState 20 := { sfrdatarr := st.filterBase[0] }
      let (fb0', fb0Out) := $(stepApbCr { addr := addrFilterBase0, dw := 20 }
        (quartz| fb0St) (quartz| crIn))
      let fn0St : ApbSfr2WordState 20 := { sfrdatarr := st.filterBounds[0] }
      let (fn0', fn0Out) := $(stepApbCr { addr := addrFilterBounds0, dw := 20 }
        (quartz| fn0St) (quartz| crIn))
      let fb1St : ApbSfr2WordState 20 := { sfrdatarr := st.filterBase[1] }
      let (fb1', fb1Out) := $(stepApbCr { addr := addrFilterBase1, dw := 20 }
        (quartz| fb1St) (quartz| crIn))
      let fn1St : ApbSfr2WordState 20 := { sfrdatarr := st.filterBounds[1] }
      let (fn1', fn1Out) := $(stepApbCr { addr := addrFilterBounds1, dw := 20 }
        (quartz| fn1St) (quartz| crIn))
      let fb2St : ApbSfr2WordState 20 := { sfrdatarr := st.filterBase[2] }
      let (fb2', fb2Out) := $(stepApbCr { addr := addrFilterBase2, dw := 20 }
        (quartz| fb2St) (quartz| crIn))
      let fn2St : ApbSfr2WordState 20 := { sfrdatarr := st.filterBounds[2] }
      let (fn2', fn2Out) := $(stepApbCr { addr := addrFilterBounds2, dw := 20 }
        (quartz| fn2St) (quartz| crIn))
      let fb3St : ApbSfr2WordState 20 := { sfrdatarr := st.filterBase[3] }
      let (fb3', fb3Out) := $(stepApbCr { addr := addrFilterBase3, dw := 20 }
        (quartz| fb3St) (quartz| crIn))
      let fn3St : ApbSfr2WordState 20 := { sfrdatarr := st.filterBounds[3] }
      let (fn3', fn3Out) := $(stepApbCr { addr := addrFilterBounds3, dw := 20 }
        (quartz| fn3St) (quartz| crIn))
      let prGrp := dmMapOut.prdata32 ||| prDmStat
      let st' : MainDmaFilterState := {
        memGutter := mg'.sfrdatarr, periGutter := pg'.sfrdatarr,
        dmareqMap := dmMap'.sfrdatarr, dmareqStat := dmStat'.sfrdatarr,
        filterBase := #[fb0'.sfrdatarr, fb1'.sfrdatarr, fb2'.sfrdatarr, fb3'.sfrdatarr],
        filterBounds := #[fn0'.sfrdatarr, fn1'.sfrdatarr, fn2'.sfrdatarr, fn3'.sfrdatarr]
      }
      let out : MainDmaFilterOut := {
        prdata := prGrp,
        memGutter := mgOut.cr, periGutter := pgOut.cr,
        crEvmap := dmMapOut.cr,
        filterBase := #[fb0Out.cr, fb1Out.cr, fb2Out.cr, fb3Out.cr],
        filterBounds := #[fn0Out.cr, fn1Out.cr, fn2Out.cr, fn3Out.cr]
      }
      (st', out))

/-- Shared dynamic-`page` (`BitVec 2`) step function for all 4 per-core alias APB banks
(`apbs_fifo[page]` / `apbx_fifo[page]`, `164` FF each). -/
@[expose] def aliasSfrBankStepFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair AliasSfrState.qtype AliasSfrDynIn.qtype)
                (.pair AliasSfrState.qtype AliasSfrOut.qtype) :=
  (quartz|
    fn step_alias_sfr_bank (arg : .pair AliasSfrState.qtype AliasSfrDynIn.qtype) :
        .pair AliasSfrState.qtype AliasSfrOut.qtype :=
      let (st, inp) := arg
      let crIn : ApbCrIn := { resetn := inp.resetn, apbs := inp.apbsFifo, sfrlock := false }
      let flevelSr : .bits 16 :=
        inp.pclkRegfifoLevel[3] ++ inp.pclkRegfifoLevel[2] ++
        inp.pclkRegfifoLevel[1] ++ inp.pclkRegfifoLevel[0]
      let flevelIn : ApbSrIn 16 := {
        resetn := inp.resetn, apbs := inp.apbsFifo, sfrlock := false, sr := flevelSr
      }
      let flSt : ApbSfr2WordState 16 := { sfrdatarr := st.flevelAlias }
      let (fl', prFl) := $(stepApbSr { addr := addrFlevel, dw := 16, srmask := 0xffffffff }
        (quartz| flSt) (quartz| flevelIn))
      let pageOff : .bits 12 := 0#8 ++ inp.page ++ 0#2
      let txfAddr : .bits 12 := $(addrTxf0)#12 + pageOff
      let rxfAddr : .bits 12 := $(addrRxf0)#12 + pageOff
      let txfSfrIn : ApbSfr2WordIn 32 := {
        resetn := inp.resetn, apbslave := inp.apbsFifo, sfrlock := false,
        sfrpaddr := txfAddr, sfrsr := 0#32, sfrfr := 0#32
      }
      let txfSfrSt : ApbSfr2WordState 32 := { sfrdatarr := st.txfAlias.sfrdatarr }
      let (txfSfr', txfSfrOut) := $(stepApbSfr2Word 32 0 0xffffffff 0
        (quartz| txfSfrSt) (quartz| txfSfrIn))
      let txfOpIn : ApbSfrop2In := {
        apbslave := inp.apbsFifo, sfrlock := false, sfrpaddr := txfAddr
      }
      let txfOp := $(stepApbSfrop2 (quartz| txfOpIn))
      let txfAr' := if !inp.resetn then false else txfOp.apbwr
      let txf' : ApbAcrState 32 := { sfrdatarr := txfSfr'.sfrdatarr, ar := txfAr' }
      let rxfSfrIn : ApbSfr2WordIn 32 := {
        resetn := inp.resetn, apbslave := inp.apbsFifo, sfrlock := false,
        sfrpaddr := rxfAddr, sfrsr := inp.fdout, sfrfr := 0#32
      }
      let rxfSfrSt : ApbSfr2WordState 32 := { sfrdatarr := st.rxfAlias.sfrdatarr }
      let (rxfSfr', rxfSfrOut) := $(stepApbSfr2Word 32 0 0xffffffff 0xffffffff
        (quartz| rxfSfrSt) (quartz| rxfSfrIn))
      let rxfOpIn : ApbSfrop2In := {
        apbslave := inp.apbsFifo, sfrlock := false, sfrpaddr := rxfAddr
      }
      let rxfOp := $(stepApbSfrop2 (quartz| rxfOpIn))
      let rxfAr' := if !inp.resetn then false else rxfOp.apbrd
      let rxf' : ApbAsrState 32 := { sfrdatarr := rxfSfr'.sfrdatarr, ar := rxfAr' }
      let (evSet', evSetOut) := $(stepApbAcr { addr := addrEventSet, dw := 24 }
        (quartz| st.eventSetAlias) (quartz| crIn))
      let (evClr', evClrOut) := $(stepApbAcr { addr := addrEventClr, dw := 24 }
        (quartz| st.eventClrAlias) (quartz| crIn))
      let evStatIn : ApbSrIn 32 := {
        resetn := inp.resetn, apbs := inp.apbsFifo, sfrlock := false, sr := inp.pclkEventStatus
      }
      let evStatSt : ApbSfr2WordState 32 := { sfrdatarr := st.eventStatusAlias }
      let (evStat', prEvStat) := $(stepApbSr
        { addr := addrEventStatus, dw := 32, srmask := 0xffffffff }
        (quartz| evStatSt) (quartz| evStatIn))
      let prAll := (prFl ||| txfSfrOut.sfrprdata) |||
                   ((rxfSfrOut.sfrprdata ||| evSetOut.prdata32) |||
                    (evClrOut.prdata32 ||| prEvStat))
      let st' : AliasSfrState := {
        flevelAlias := fl'.sfrdatarr, txfAlias := txf', rxfAlias := rxf',
        eventSetAlias := evSet', eventClrAlias := evClr',
        eventStatusAlias := evStat'.sfrdatarr
      }
      let apbxFifoOut := $(qApbSlaveOut (quartz| prAll))
      let out : AliasSfrOut := {
        apbxFifo := apbxFifoOut,
        fdinAlias := txfSfrOut.sfrdata, pushAlias := st.txfAlias.ar,
        pullAlias := st.rxfAlias.ar,
        pclkEventSetAlias := evSetOut.cr, pclkEventSetValidAlias := evSetOut.ar,
        pclkEventClrAlias := evClrOut.cr, pclkEventClrValidAlias := evClrOut.ar
      }
      (st', out))

/-! ## 5. Top-Level `QSeqModule` Bank Compositions (`qBioMainSfrBank`, `qBioAliasSfrBank`,
`qBioSfrBank`) -/

/-- Composed main APB SFR bank step (`1,622` FF) binding the 3 modular register groups. -/
@[expose] def mainSfrBankStepFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair MainSfrState.qtype MainSfrIn.qtype)
                (.pair MainSfrState.qtype MainSfrOut.qtype) :=
  bindQFns (mainGrpCoreFifoFn var fn) fun g1Fn =>
  bindQFns (mainGrpQdivIoIrqFn var fn) fun g2Fn =>
  bindQFns (mainGrpDmaFilterFn var fn) fun g3Fn =>
  (quartz|
    fn step_bio_main_sfr_bank (arg : .pair MainSfrState.qtype MainSfrIn.qtype) :
        .pair MainSfrState.qtype MainSfrOut.qtype :=
      let (st, inp) := arg
      let g1In : MainCoreFifoIn := {
        resetn := inp.resetn, apbs := inp.apbs,
        ctlActionSyncAck := inp.ctlActionSyncAck,
        pclkRegfifoLevel := inp.pclkRegfifoLevel,
        fdout := inp.fdout, pclkEventStatus := inp.pclkEventStatus
      }
      let g2In : MainQdivIoIrqIn := {
        resetn := inp.resetn, apbs := inp.apbs,
        gpioOut := inp.gpioOut, gpioDir := inp.gpioDir,
        trap := inp.trap, dbgPc := inp.dbgPc
      }
      let g3In : MainDmaFilterIn := {
        resetn := inp.resetn, apbs := inp.apbs, srEvstat := inp.srEvstat
      }
      let (g1', g1Out) := g1Fn((st.coreFifo, g1In))
      let (g2', g2Out) := g2Fn((st.qdivIoIrq, g2In))
      let (g3', g3Out) := g3Fn((st.dmaFilter, g3In))
      let prdata := (g1Out.prdata ||| g2Out.prdata) ||| g3Out.prdata
      let st' : MainSfrState := { coreFifo := g1', qdivIoIrq := g2', dmaFilter := g3' }
      let apbxOut := $(qApbSlaveOut (quartz| prdata))
      let out : MainSfrOut := {
        apbx := apbxOut,
        en := g1Out.en, restart := g1Out.restart, clkdivRestart := g1Out.clkdivRestart,
        ctlAction := g1Out.ctlAction,
        snapOutputToWhich := g1Out.snapOutputToWhich,
        snapOutputToQuantum := g1Out.snapOutputToQuantum,
        snapInputToWhich := g1Out.snapInputToWhich,
        snapInputToQuantum := g1Out.snapInputToQuantum,
        disableFilterPeri := g1Out.disableFilterPeri,
        disableFilterMem := g1Out.disableFilterMem,
        clockingMode := g1Out.clockingMode,
        fdin := g1Out.fdin, push := g1Out.push, pull := g1Out.pull,
        fifoEventLevel := g1Out.fifoEventLevel,
        fifoEventLtMask := g1Out.fifoEventLtMask,
        fifoEventEqMask := g1Out.fifoEventEqMask,
        fifoEventGtMask := g1Out.fifoEventGtMask,
        pclkEventSet := g1Out.pclkEventSet,
        pclkEventSetValid := g1Out.pclkEventSetValid,
        pclkEventClr := g1Out.pclkEventClr,
        pclkEventClrValid := g1Out.pclkEventClrValid,
        useExtclk := g1Out.useExtclk, extclkGpio := g1Out.extclkGpio,
        fifoToReset := g1Out.fifoToReset, doFifoClr := g1Out.doFifoClr,
        divInt := g2Out.divInt, divFrac := g2Out.divFrac, unusedDiv := g2Out.unusedDiv,
        syncBypass := g2Out.syncBypass, oeInvert := g2Out.oeInvert,
        outInvert := g2Out.outInvert, inInvert := g2Out.inInvert,
        irqmask := g2Out.irqmask, irqEdge := g2Out.irqEdge,
        memGutter := g3Out.memGutter, periGutter := g3Out.periGutter,
        crEvmap := g3Out.crEvmap,
        filterBase := g3Out.filterBase, filterBounds := g3Out.filterBounds
      }
      (st', out))

/-- Standalone main APB SFR bank (`apbs` / `apbx`, `1,622` FF, `pclk↑`, async active-low
`resetn`). -/
@[expose] def qBioMainSfrBank : QSeqModule MainSfrIn.qtype MainSfrState.qtype MainSfrOut.qtype :=
  mkSeq "bio_main_sfr_bank" (fun {var fn} => mainSfrBankStepFn var fn)

/-- Standalone per-core alias APB SFR bank for `page ∈ {0, 1, 2, 3}` (`apbs_fifo[page]` /
`apbx_fifo[page]`, `164` FF, `pclk↑`, async active-low `resetn`). -/
@[expose] def qBioAliasSfrBank (page : Fin 4) :
    QSeqModule AliasSfrIn.qtype AliasSfrState.qtype AliasSfrOut.qtype :=
  mkSeq s!"bio_alias_sfr_bank_{page.1}" (fun {var fn} =>
    bindQFns (aliasSfrBankStepFn var fn) fun aliasFn =>
    (quartz|
      fn step_bio_alias_page (arg : .pair AliasSfrState.qtype AliasSfrIn.qtype) :
          .pair AliasSfrState.qtype AliasSfrOut.qtype :=
        let (st, inp) := arg
        let dynIn : AliasSfrDynIn := {
          page := $(page.1)#2, resetn := inp.resetn, apbsFifo := inp.apbsFifo,
          pclkRegfifoLevel := inp.pclkRegfifoLevel, fdout := inp.fdout,
          pclkEventStatus := inp.pclkEventStatus
        }
        aliasFn((st, dynIn))))

/-- Composed 5-port BIO SFR bank step (`2,278` FF: `1,622` main + `4 × 164` alias pages). -/
@[expose] def bioSfrBankStepFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair BioSfrBankState.qtype BioSfrBankIn.qtype)
                (.pair BioSfrBankState.qtype BioSfrBankOut.qtype) :=
  bindQFns (mainSfrBankStepFn var fn) fun mainFn =>
  bindQFns (aliasSfrBankStepFn var fn) fun aliasFn =>
  (quartz|
    fn step_bio_sfr_bank (arg : .pair BioSfrBankState.qtype BioSfrBankIn.qtype) :
        .pair BioSfrBankState.qtype BioSfrBankOut.qtype :=
      let (st, inp) := arg
      let mainIn : MainSfrIn := {
        resetn := inp.resetn, apbs := inp.apbs,
        ctlActionSyncAck := inp.ctlActionSyncAck,
        pclkRegfifoLevel := inp.pclkRegfifoLevel,
        fdout := inp.fdout, pclkEventStatus := inp.pclkEventStatus,
        gpioOut := inp.gpioOut, gpioDir := inp.gpioDir,
        trap := inp.trap, dbgPc := inp.dbgPc, srEvstat := inp.srEvstat
      }
      let (main', mainOut) := mainFn((st.main, mainIn))
      let p0In : AliasSfrDynIn := {
        page := 0#2, resetn := inp.resetn, apbsFifo := inp.apbsFifo[0],
        pclkRegfifoLevel := inp.pclkRegfifoLevel, fdout := inp.fdout[0],
        pclkEventStatus := inp.pclkEventStatus
      }
      let p1In : AliasSfrDynIn := {
        page := 1#2, resetn := inp.resetn, apbsFifo := inp.apbsFifo[1],
        pclkRegfifoLevel := inp.pclkRegfifoLevel, fdout := inp.fdout[1],
        pclkEventStatus := inp.pclkEventStatus
      }
      let p2In : AliasSfrDynIn := {
        page := 2#2, resetn := inp.resetn, apbsFifo := inp.apbsFifo[2],
        pclkRegfifoLevel := inp.pclkRegfifoLevel, fdout := inp.fdout[2],
        pclkEventStatus := inp.pclkEventStatus
      }
      let p3In : AliasSfrDynIn := {
        page := 3#2, resetn := inp.resetn, apbsFifo := inp.apbsFifo[3],
        pclkRegfifoLevel := inp.pclkRegfifoLevel, fdout := inp.fdout[3],
        pclkEventStatus := inp.pclkEventStatus
      }
      let (p0', p0Out) := aliasFn((st.pages[0], p0In))
      let (p1', p1Out) := aliasFn((st.pages[1], p1In))
      let (p2', p2Out) := aliasFn((st.pages[2], p2In))
      let (p3', p3Out) := aliasFn((st.pages[3], p3In))
      let st' : BioSfrBankState := { main := main', pages := #[p0', p1', p2', p3'] }
      let out : BioSfrBankOut := { main := mainOut, pages := #[p0Out, p1Out, p2Out, p3Out] }
      (st', out))

/-- Canonical combined 5-port BIO SFR bank (`2,278` FF, `pclk↑`, async active-low `resetn`). -/
@[expose] def qBioSfrBank :
    QSeqModule BioSfrBankIn.qtype BioSfrBankState.qtype BioSfrBankOut.qtype :=
  mkSeq "bio_sfr_bank" (fun {var fn} => bioSfrBankStepFn var fn)

/-- All-zeros asynchronous reset state of `BioSfrBankState` (`resetn = 0`). -/
@[expose] def bioSfrBankResetState : BioSfrBankState.qtype.interp :=
  QType.default BioSfrBankState.qtype

/-! ## 6. Modular Well-Formedness Proofs (`<= std3`) -/

theorem mainGrpCoreFifoFn_wf : QFns.Wf mainGrpCoreFifoFn := by
  intro var1 var2 fn1 fn2
  dsimp only [mainGrpCoreFifoFn, stepApbAc2r, stepApbSr, stepApbCr, stepApbAcr, stepApbAsr,
    stepApbSfr2Word, stepApbSfrop2, qSfrDatRevWord, qApbRd, qApbWr, qPwdataLo, qZext32]
  fast_quartz_wf

theorem mainGrpQdivIoIrqFn_wf : QFns.Wf mainGrpQdivIoIrqFn := by
  intro var1 var2 fn1 fn2
  dsimp only [mainGrpQdivIoIrqFn, stepApbCr, stepApbSr, stepApbSfr2Word, qSfrDatRevWord,
    qApbRd, qApbWr, qPwdataLo, qZext32]
  fast_quartz_wf

theorem mainGrpDmaFilterFn_wf : QFns.Wf mainGrpDmaFilterFn := by
  intro var1 var2 fn1 fn2
  dsimp only [mainGrpDmaFilterFn, stepApbCr, stepApbCrMulti, stepApbSrMulti,
    stepApbSfr2Word, stepApbSfr2Multi, stepApbSfr2MultiGo, qSfrDatRevWord, qSfrDatRev,
    arrayIdxWidth, qApbRd, qApbWr, qPwdataLo, qZext32]
  fast_quartz_wf

theorem aliasSfrBankStepFn_wf : QFns.Wf aliasSfrBankStepFn := by
  intro var1 var2 fn1 fn2
  dsimp only [aliasSfrBankStepFn, stepApbSr, stepApbAcr, stepApbSfr2Word, stepApbSfrop2,
    qSfrDatRevWord, qApbRd, qApbWr, qPwdataLo, qZext32, qApbSlaveOut]
  fast_quartz_wf

theorem qBioMainSfrBank_wf : qBioMainSfrBank.Wf := by
  refine ⟨?_, QSeqModule.wf_bads_nil⟩
  intro var1 var2 fn1 fn2
  dsimp only [qBioMainSfrBank, mkSeq, mainSfrBankStepFn, qApbSlaveOut]
  refine QFnsRel.bindClosed mainGrpCoreFifoFn_wf fun _ _ =>
    QFnsRel.bindClosed mainGrpQdivIoIrqFn_wf fun _ _ =>
    QFnsRel.bindClosed mainGrpDmaFilterFn_wf fun _ _ => ?_
  fast_quartz_wf

theorem qBioAliasSfrBank_wf (page : Fin 4) : (qBioAliasSfrBank page).Wf := by
  refine ⟨?_, QSeqModule.wf_bads_nil⟩
  intro var1 var2 fn1 fn2
  dsimp only [qBioAliasSfrBank, mkSeq]
  refine QFnsRel.bindClosed aliasSfrBankStepFn_wf fun _ _ => ?_
  fast_quartz_wf

theorem qBioSfrBank_wf : qBioSfrBank.Wf := by
  refine ⟨?_, QSeqModule.wf_bads_nil⟩
  intro var1 var2 fn1 fn2
  dsimp only [qBioSfrBank, mkSeq, bioSfrBankStepFn]
  refine QFnsRel.bindClosed qBioMainSfrBank_wf.1 fun _ _ =>
    QFnsRel.bindClosed aliasSfrBankStepFn_wf fun _ _ => ?_
  fast_quartz_wf

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBank
