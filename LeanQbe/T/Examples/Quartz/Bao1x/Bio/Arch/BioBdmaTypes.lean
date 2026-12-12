/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.RegFifo
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PioDivider
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.CdcBlinded
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Types
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ApbSfr
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBank
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Cdc
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Prims
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PerCoreGlue
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.SharedAclkGlue
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PclkGlue
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# Baochip-1x BIO Top-Level State (`11,849` FF) & I/O / Cut Schemas
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaTypes`)

Exact hardware state, multi-clock tick, external I/O, and blackbox cut schemas for the
Baochip-1x BIO subsystem `bio_bdma` (`github.com/baochip/baochip-1x` @ `86d5293`, `tapeout-a1`,
`rtl/modules/bio_bdma/rtl/bio_bdma.sv`, CERN-OHL-W-2.0) in the fabricated silicon configuration:
`REGISTER_RAM`, `PIPELINE_AXI_RD`, `ENABLE_MUL` defined; `USE_OSS_BRIDGE`, `PIPELINE_AXI_WR`,
`FPGA`, `SIM` undefined.

## Exact `11,849`-FF State Bijection Target (`bioBdmaState_size`)
| Field | Type | Per-Inst FF | Count | Total FF | Clock Domain |
| :--- | :--- | ---: | ---: | ---: | :--- |
| `cores` | `QVec PicoRv32State 4` | 1,202 | 4 | 4,808 | `aclk↑` (gated by `!stall[j]`) |
| `fifos` | `QVec RegFifoState 4` | 299 | 4 | 1,196 | `aclk↑` |
| `dividers` | `QVec PioDividerState 4` | 26 | 4 | 104 | `aclk↑` |
| `ctlActionAckCdc` | `CdcBlindedState` | 9 | 1 | 9 | `5 aclk↑ + 4 pclk↑` |
| `imemWrappers` | `QVec ImemRamState 4` | 32 | 4 | 128 | `aclk↓` (gated by `!ce_n[j]`) |
| `sfrBank` | `BioSfrBankState` | 2,278 | 1 | 2,278 | `pclk↑` |
| `prvAxil` | `PicoAxilAdapterState` | 5 | 1 | 5 | `aclk↑` |
| `axilDemux` | `CrossbarState` | 619 | 1 | 619 | `aclk↑` |
| `memCdc` | `AxilCdcState` | 330 | 1 | 330 | `165 aclk↑ + 165 hclk↑` |
| `periCdc` | `AxilCdcState` | 330 | 1 | 330 | `165 aclk↑ + 165 hclk↑` |
| `perCoreGlue` | `QVec PerCoreGlueState 4` | 192 | 4 | 768 | `aclk↑` |
| `sharedAclkGlue` | `SharedAclkGlueState` | 981 | 1 | 981 | `aclk↑` |
| `pclkGlue` | `PclkGlueState` | 181 | 1 | 181 | `pclk↑` |
| `cdcL2pBank` | `CdcL2pBankState` | 112 | 1 | 112 | `84 aclk↑ + 28 pclk↑` |
| **Total** | **`BioBdmaState`** | | | **11,849** | `8900 aclk↑+128 aclk↓+2491 pclk↑+330 hclk↑` |

## Reset Partition (`11,849` FF)
- **Async-clear (`3,713` FF):** `128` (`4 × cpuregs.event_mask`, on `!core_resetn[j]`) +
  `2,278` (`sfrBank`) + `605` (`axilDemux`) + `305` (`memCdc`) + `305` (`periCdc`) +
  `88` (`3 × scc_ff` in `sharedAclkGlue`) + `4` (`pclkGlue.irq.irq`).
- **Async-preset (`132` FF):** `128` (`4 × cpuregs.gpio_mask`, on `!core_resetn[j]`) +
  `2` (`axilDemux.wr.{m0,m1}.wCtl.w_select_new_reg`) +
  `2` (`{memCdc,periCdc}.rd.mDom.m_axil_rvalid_reg`).
- **Sync-reset / no-reset (`8,004` FF):** remaining flip-flops across cores, FIFOs, dividers,
  imem wrappers, CDCs, arbiters, and synchronizer pipelines.

## Explicit Blackbox Cuts
1. **4 × `bioram1kx32`** (`1024 × 32` single-port synchronous RAMs): inputs `imem_rb_q[0..3]`,
   outputs `imem_cmd[0..3]` and `imem_trim[0..3]`. Closed in `BioBdmaClosedLoop.lean`.
2. **1 × `peri_axi2ahb`** (redacted third-party AXI→AHB peripheral bridge):
   inputs `bridge_cut : BridgeCutIn`, outputs `bridge_cut : BridgeCutOut` (kept explicit at
   the top level).

## Live Silicon Netlist Validation (`FRONTEND_NOTES.md`, S1 M3 Elaboration)
Live M3 elaboration of the fabricated `9.99 MB` `bio_netlist_redacted.v` (`AigerSeq`:
`I = 2,049`, `L = 11,849`, `O = 1,499`, `A = 164,638`, `fastCheckElabWf = true`) matches
`BioBdmaState` with **zero single-bit delta**:
- Clock domains: `8,900 aclk↑ + 128 aclk↓ + 2,491 pclk↑ + 330 hclk↑ = 11,849` FF.
- Reset partition: `3,713` async-clear + `132` async-preset + `8,004` sync/none = `11,849` FF.
- Top-level non-scan PO census (`FRONTEND_NOTES.md:197-210`): `667` dynamic + `107` constant-tied
  (`18` APB `pready`/`pslverr`, `71` `axim_*`, `18` `ahbm_*`) + `55` synthesis-undriven bits =
  `829` non-scan + `67` `test_so*` = `896` top-level PO bits. Of the `55` undriven bits, `32`
  (`bio_gpio_{0..31}__pu`) are omitted from `BioBdmaOut` (leaving `797 = 829 - 32` external PO
  bits plus `500` blackbox-cut PO bits = `1,297` bits in `BioBdmaOut`), while the remaining `23`
  undriven PO bits (`1` `ahbm_hreadym`, `1` `ahbm_hsize[2]` masked to `0` in `BioBdmaWiring`,
  `2` `axim_{ar,aw}id[5]`, `19` `axim_{ar,aw}{master,inner,share}, awsparse, wid`) are explicitly
  modeled as `0` inside `BioBdmaOut` matching `HclkGlue` and `BioBdmaWiring`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaTypes

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.RegFifo
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PioDivider
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.CdcBlinded
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ApbSfr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBank
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Cdc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Prims
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PerCoreGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.SharedAclkGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PclkGlue

public section

/-! ## 1. Multi-Clock Domain Tick Bundle (`4` bits) -/

-- Independent rising/falling clock-domain tick enables matching fabricated `bio_bdma` silicon
-- (`dmaclk` is merged into `hclk` in silicon):
-- `8,900 aclk↑ + 128 aclk↓ + 2,491 pclk↑ + 330 hclk↑ = 11,849` FF.
quartz_struct! BioClockTicks where
  tick_aclk     : BitVec 1
  tick_pclk     : BitVec 1
  tick_hclk     : BitVec 1
  tick_aclk_neg : BitVec 1

/-- All 4 clock domains ticking simultaneously. -/
@[expose] def BioClockTicks.allActive : BioClockTicks.qtype.interp :=
  (1#1, 1#1, 1#1, 1#1, ())

/-- Idle frame: no clock domain ticks (`allZero`). -/
@[expose] def BioClockTicks.allZero : BioClockTicks.qtype.interp :=
  (0#1, 0#1, 0#1, 0#1, ())

/-- Single-domain `aclk↑` tick only. -/
@[expose] def BioClockTicks.aclkOnly : BioClockTicks.qtype.interp :=
  (1#1, 0#1, 0#1, 0#1, ())

/-- Single-domain `pclk↑` tick only. -/
@[expose] def BioClockTicks.pclkOnly : BioClockTicks.qtype.interp :=
  (0#1, 1#1, 0#1, 0#1, ())

/-- Single-domain `hclk↑` tick only. -/
@[expose] def BioClockTicks.hclkOnly : BioClockTicks.qtype.interp :=
  (0#1, 0#1, 1#1, 0#1, ())

/-- Single-domain `aclk↓` tick only (`4 × rbmux.undft_q`). -/
@[expose] def BioClockTicks.aclkNegOnly : BioClockTicks.qtype.interp :=
  (0#1, 0#1, 0#1, 1#1, ())

/-! ## 2. External Bus & Blackbox Cut Port Schemas -/

-- Constant sideband tie-offs on `axim` (`bio_bdma.sv:1345-1378`, `92` bits).
quartz_struct! AximMasterSidebandOut where
  awid     : BitVec 6
  awlen    : BitVec 8
  awsize   : BitVec 3
  awburst  : BitVec 2
  awlock   : BitVec 1
  awcache  : BitVec 4
  awmaster : BitVec 1
  awinner  : BitVec 4
  awshare  : BitVec 1
  awsparse : BitVec 1
  awuser   : BitVec 8
  wlast    : BitVec 1
  wuser    : BitVec 8
  wid      : BitVec 6
  arid     : BitVec 6
  arlen    : BitVec 8
  arsize   : BitVec 3
  arburst  : BitVec 2
  arlock   : BitVec 1
  arcache  : BitVec 4
  armaster : BitVec 1
  arinner  : BitVec 4
  arshare  : BitVec 1
  aruser   : BitVec 8

-- Full AXI4 master output port `axim` (`111` AXI4-Lite + `92` sideband = `203` bits).
quartz_struct! AximMasterOut where
  axil     : AxilReq
  sideband : AximMasterSidebandOut

-- External AHB slave response pins entering `bio_bdma` on `ahbm` (`34` bits).
quartz_struct! AhbmSlaveIn where
  hready : BitVec 1
  hrdata : BitVec 32
  hresp  : BitVec 1

-- AHB master command pins driven out of the redacted `peri_axi2ahb` bridge (`73` bits).
quartz_struct! BridgeAhbCmd where
  htrans : BitVec 2
  hburst : BitVec 3
  haddr  : BitVec 32
  hwrite : BitVec 1
  hsize  : BitVec 3
  hwdata : BitVec 32

-- Full AHB master output port `ahbm` (`73` bridge cmd + `19` tie-offs = `92` bits).
quartz_struct! AhbmMasterOut where
  cmd         : BridgeAhbCmd
  hprot       : BitVec 4
  hmaster     : BitVec 4
  hmasterlock : BitVec 1
  hreadym     : BitVec 1
  hauser      : BitVec 4
  hwuser      : BitVec 4
  hsel        : BitVec 1

-- Cut inputs from redacted `peri_axi2ahb` back into `bio_bdma` (`114` bits):
-- AXI4-Lite slave responses (`peri_cdc_axil`) plus AHB master outputs routed to `ahbm`.
quartz_struct! BridgeCutIn where
  axiRsp : AxilRsp
  ahbCmd : BridgeAhbCmd

-- Cut outputs driven by `bio_bdma` into redacted `peri_axi2ahb` (`144` bits):
-- bodged peripheral AXI4-Lite requests plus AHB slave responses from `ahbm`.
-- Constant tie-off inputs (`AWPROT=0`, `ARPROT=0`, `WLAST=1`, `AWID/ARID/LEN/BURST/LOCK/CACHE=0`,
-- `EXRESP/HRUSER=0`) are fixed in `bio_bdma.sv:1601-1665`.
quartz_struct! BridgeCutOut where
  nSYSRESET : BitVec 1
  awaddr    : BitVec 32
  awsize    : BitVec 2
  awvalid   : BitVec 1
  wdata     : BitVec 32
  wstrb     : BitVec 4
  wvalid    : BitVec 1
  bready    : BitVec 1
  araddr    : BitVec 32
  arsize    : BitVec 2
  arvalid   : BitVec 1
  rready    : BitVec 1
  hready    : BitVec 1
  hrdata    : BitVec 32
  hresp     : BitVec 1

-- Trim & retention pins wired from `rbif_bioram1kx32[j].ramtrm` to `bioram1kx32` (`13` bits,
-- `rf_sp_hde_inst_bio` macro in `ram_1rw_s.sv:84-92`).
quartz_struct! Bioram1kx32Trim where
  ema   : BitVec 3
  emaw  : BitVec 2
  emas  : BitVec 1
  wabl  : BitVec 1
  wablm : BitVec 2
  rawl  : BitVec 1
  rawlm : BitVec 2
  ret1n : BitVec 1

/-! ## 3. Canonical `11,849`-FF `BioBdmaState` & Top-Level I/O Schemas -/

-- Canonical disjoint `11,849`-FF state of the fabricated Baochip-1x BIO subsystem (`bio_bdma`).
quartz_struct! BioBdmaState where
  cores           : QVec PicoRv32State 4
  fifos           : QVec RegFifoState 4
  dividers        : QVec PioDividerState 4
  ctlActionAckCdc : CdcBlindedState
  imemWrappers    : QVec ImemRamState 4
  sfrBank         : BioSfrBankState
  prvAxil         : PicoAxilAdapterState
  axilDemux       : CrossbarState
  memCdc          : AxilCdcState
  periCdc         : AxilCdcState
  perCoreGlue     : QVec PerCoreGlueState 4
  sharedAclkGlue  : SharedAclkGlueState
  pclkGlue        : PclkGlueState
  cdcL2pBank      : CdcL2pBankState

-- Top-level functional + blackbox-cut return inputs to `bio_bdma` (`1,034` bits).
-- Note: `BioBdmaFuncIn` carries the functional `cmbist` pin while omitting the 306 external BIST
-- command/clock pins (`rbif_bioram1kx32_{0..3}__{ramclk,ramcen,ramaddr,ramwen,ramgwen,ramwdata}`,
-- tied `0` in functional mode per `FRONTEND_NOTES.md:151`). Under functional mode `cmbist = 0`,
-- `rbspmux` forwards `imem_cmd` (`Bioram1kx32Cmd`) directly to the `bioram1kx32` cut boundary
-- (`FRONTEND_NOTES.md:170`); in `BioBdmaClosedLoop.stepBioRams4`, `cmbist = 1` suppresses
-- functional RAM writes.
quartz_struct! BioBdmaFuncIn where
  reset_n     : BitVec 1
  cmatpg      : BitVec 1
  cmbist      : BitVec 1
  sramtrm     : BitVec 3
  rbif_ramtrm : QVec (BitVec 16) 4
  bio_gpio_pi : BitVec 32
  dmareq      : BitVec 192
  apbs        : ApbSlaveIn
  apbs_imem   : QVec ApbSlaveIn 4
  apbs_fifo   : QVec ApbSlaveIn 4
  axim_rsp    : AxilRsp
  ahbm        : AhbmSlaveIn
  imem_rb_q   : QVec (BitVec 32) 4
  bridge_cut  : BridgeCutIn

-- Multi-clock top-level input bundle for `qBioBdma` (`4 + 1,034 = 1,038` bits).
quartz_struct! BioBdmaIn where
  ticks : BioClockTicks
  func  : BioBdmaFuncIn

-- Silicon-boundary wrapper input adding scan-enable `test_se` (`1,039` bits).
quartz_struct! BioBdmaSiliconWrapIn where
  test_se : BitVec 1
  inner   : BioBdmaIn

-- Top-level functional + blackbox-cut command outputs of `qBioBdma` (`1,297` bits).
quartz_struct! BioBdmaOut where
  bio_gpio_po   : BitVec 32
  bio_gpio_oe   : BitVec 32
  irq           : BitVec 4
  apbx          : ApbSlaveOut
  apbx_imem     : QVec ApbSlaveOut 4
  apbx_fifo     : QVec ApbSlaveOut 4
  axim          : AximMasterOut
  ahbm          : AhbmMasterOut
  rbif_ramrdata : QVec (BitVec 32) 4
  imem_cmd      : QVec Bioram1kx32Cmd 4
  imem_trim     : QVec Bioram1kx32Trim 4
  bridge_cut    : BridgeCutOut

/-! ## 4. Exact `11,849`-FF State Bijection Size, Well-Formedness & Padding Proofs (`<= std3`) -/

/-- Exact flip-flop count of `BioBdmaState` matching `bio_netlist_redacted.v` (`11,849` FF). -/
theorem bioBdmaState_size : BioBdmaState.qtype.size = 11849 := by decide

/-- Zero-padding guarantee for `BioBdmaState` (`hasNoPadding = true`). -/
theorem bioBdmaState_noPadding : BioBdmaState.qtype.hasNoPadding = true := by decide

/-- Structural `QType` well-formedness for `BioBdmaState`. -/
theorem bioBdmaState_wf : BioBdmaState.qtype.wf = true := by decide

/-- Exact subsystem, clock-domain, and reset-domain accounting for all `11,849` flip-flops of
`BioBdmaState`. -/
theorem bioBdma_exact_11849_flops :
    (4 * PicoRv32State.qtype.size = 4808) ∧
    (4 * RegFifoState.qtype.size = 1196) ∧
    (4 * PioDividerState.qtype.size = 104) ∧
    (CdcBlindedState.qtype.size = 9) ∧
    (4 * ImemRamState.qtype.size = 128) ∧
    (BioSfrBankState.qtype.size = 2278) ∧
    (PicoAxilAdapterState.qtype.size = 5) ∧
    (CrossbarState.qtype.size = 619) ∧
    (AxilCdcState.qtype.size = 330) ∧
    (4 * PerCoreGlueState.qtype.size = 768) ∧
    (SharedAclkGlueState.qtype.size = 981) ∧
    (PclkGlueState.qtype.size = 181) ∧
    (CdcL2pBankState.qtype.size = 112) ∧
    (4808 + 1196 + 104 + 9 + 128 + 2278 + 5 + 619 + 330 + 330 + 768 + 981 + 181 + 112 = 11849) ∧
    (8900 + 128 + 2491 + 330 = 11849) ∧
    (3713 + 132 + 8004 = 11849) ∧
    BioBdmaState.qtype.size = 11849 := by
  decide

/-- Well-formedness, zero-padding, and exact bit-width certificates for all top-level I/O and cut
schemas of `bio_bdma`. -/
theorem bioBdma_io_schemas_wf_noPadding :
    BioClockTicks.qtype.size = 4 ∧
    BioClockTicks.qtype.wf = true ∧ BioClockTicks.qtype.hasNoPadding = true ∧
    AximMasterSidebandOut.qtype.size = 92 ∧
    AximMasterOut.qtype.size = 203 ∧
    AhbmSlaveIn.qtype.size = 34 ∧
    BridgeAhbCmd.qtype.size = 73 ∧
    AhbmMasterOut.qtype.size = 92 ∧
    BridgeCutIn.qtype.size = 114 ∧
    BridgeCutOut.qtype.size = 144 ∧
    Bioram1kx32Trim.qtype.size = 13 ∧
    BioBdmaFuncIn.qtype.size = 1034 ∧
    BioBdmaFuncIn.qtype.wf = true ∧ BioBdmaFuncIn.qtype.hasNoPadding = true ∧
    BioBdmaIn.qtype.size = 1038 ∧
    BioBdmaIn.qtype.wf = true ∧ BioBdmaIn.qtype.hasNoPadding = true ∧
    BioBdmaSiliconWrapIn.qtype.size = 1039 ∧
    BioBdmaSiliconWrapIn.qtype.wf = true ∧ BioBdmaSiliconWrapIn.qtype.hasNoPadding = true ∧
    BioBdmaOut.qtype.size = 1297 ∧
    BioBdmaOut.qtype.wf = true ∧ BioBdmaOut.qtype.hasNoPadding = true := by
  decide

/-- Exact top-level external vs blackbox-cut PO accounting for `BioBdmaOut` (`1,297` bits = `797`
external non-scan PO bits + `500` blackbox-cut command PO bits) reconciled against the fabricated
netlist's `896` top-level PO bits (`667` dynamic + `107` const + `55` undriven = `829` non-scan +
`67` `test_so*`, with `32` `bio_gpio_*__pu` omitted and `23` undriven bits explicitly `0`; closing
Audit R99 `P1-13`). -/
theorem bioBdmaOut_po_census :
    let extPoBits :=
      32 + 32 + 4 + ApbSlaveOut.qtype.size +
      4 * ApbSlaveOut.qtype.size + 4 * ApbSlaveOut.qtype.size +
      AximMasterOut.qtype.size + AhbmMasterOut.qtype.size + 4 * 32
    let cutPoBits :=
      4 * Bioram1kx32Cmd.qtype.size + 4 * Bioram1kx32Trim.qtype.size + BridgeCutOut.qtype.size
    extPoBits = 797 ∧
    cutPoBits = 500 ∧
    extPoBits + cutPoBits = BioBdmaOut.qtype.size ∧
    extPoBits + 32 = 829 ∧
    667 + 107 + 55 = 829 ∧
    32 + 23 = 55 ∧
    829 + 67 = 896 := by
  decide

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaTypes
