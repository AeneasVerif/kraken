/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
meta import LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.RegFifo
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PioDivider
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.CdcBlinded
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Types
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ApbSfr
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBank
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Adapter
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Crossbar
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarRd
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarWr
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Cdc
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Filter
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Prims
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PerCoreGlue
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.SharedAclkGlue
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PclkGlue
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.HclkGlue
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaTypes
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaWiring
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# Baochip-1x BIO Top-Level Quartz Composition (`qBioBdmaOf`, `11,849` FF)
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdma`)

Grand modular top-level composition of the fabricated Baochip-1x BIO subsystem (`bio_bdma`,
`github.com/baochip/baochip-1x` @ `86d5293`, `tapeout-a1`, `bio_bdma.sv` lines 115-1984,
CERN-OHL-W-2.0) in the silicon configuration (`REGISTER_RAM`, `PIPELINE_AXI_RD`, `ENABLE_MUL`
defined; `USE_OSS_BRIDGE`, `PIPELINE_AXI_WR`, `FPGA`, `SIM` undefined):

- **Exact `11,849`-FF state bijection (`BioBdmaState`):**
  `4 × 1,202` `PicoRv32` (`4,808`) + `4 × 299` `RegFifo` (`1,196`) + `4 × 26` `PioDivider` (`104`)
  + `9` `CdcBlinded` + `4 × 32` `ImemRam` (`128`) + `2,278` `BioSfrBank` + `5` `PicoAxilAdapter`
  + `619` `Crossbar` + `2 × 330` `AxilCdc` (`660`) + `4 × 192` `PerCoreGlue` (`768`)
  + `981` `SharedAclkGlue` + `181` `PclkGlue` + `112` `CdcL2pBank` = **`11,849` FF**.
- **Strict acyclic 6-phase Read-then-Update DAG** breaking all inter-module boundaries via pure
  Moore state projections (no combinational loops across `PicoRv32 ↔ PerCoreGlue`,
  `prv_axil ↔ axil_demux ↔ {mem_cdc, peri_cdc}`, or `SfrBank ↔ DmaReqEventGlue`).
- **`ModularFlatten` (`W2AG`)-ready `QFns` hierarchy:** child modules are never inlined into
  `bioBdmaStepFnOf`; repeated blocks (`4×` cores, FIFOs, dividers, RAM wrappers, per-core glue;
  `2×` AXI-lite CDCs and filters) compile once and are invoked via `.call`.
- **Independent 4-clock-domain ticks (`BioClockTicks`) & exact `3,845`-FF async-reset overlays.**
- **Real silicon quirks preserved faithfully:**
  - `bio_bdma.sv:1478`: `peri_filter.disable_filter` wired to `disable_filter_mem`
    (`sfr_config[7]`), leaving `disable_filter_peri` (`sfr_config[6]`) disconnected.
  - `bio_bdma.sv:1067`: `irq_agg_q[0]` truncation (inside `PclkGlue`).
  - `bio_bdma.sv:1483-1521`: `ahb_size_bodge` / `axi_aw_bodge` (inside `HclkGlue`).
  - `bio_bdma.sv:1595-1665`: redacted third-party `peri_axi2ahb` bridge cut with `AWPROT`/`ARPROT`
    tied to `0`.

Exports both the parametric composition `qBioBdmaOf adapterMod crossbarMod` (allowing modular
substitution of `/prv_axil` and `/axil_demux` in Wave-2/3 proofs) and the concrete silicon
top-level `qBioBdma := qBioBdmaOf qPicoAxilAdapter qCrossbar` (`qBioBdmaSiliconWrap` with
`test_se`), together with:
- O(1) modular PHOAS well-formedness certificates `qBioBdma_wf` and `qBioBdmaSiliconWrap_wf`,
- zero-gap Moore output consistency `qCrossbar_out_eq_moore` proving `crossbarMooreOutFn` matches
  `(qCrossbar.stepFn st inp).2` identically for every state and input,
- async-reset overlay consistency `crossbarAsyncRstFn_eq_crossbarAsyncRst`, and
- `test_se` pass-through / state-freeze lemmas for `qBioBdmaSiliconWrap`.

Strictly RTL + O(1) modular `.Wf` + structural sanity theorems (`<= std3`, `0` `sorry`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdma

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.RegFifo
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PioDivider
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.CdcBlinded
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ApbSfr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBank
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Adapter
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Crossbar
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Cdc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Filter
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Prims
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PerCoreGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.SharedAclkGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PclkGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.HclkGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.HostSyncGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaTypes
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaWiring

public section

/-! ## 1. Modular Top-Level `bioBdmaStepFnOf` & `qBioBdmaOf` (`11,849` FF) -/

/-- Modular `QFns` step kernel for the complete `11,849`-FF Baochip-1x BIO subsystem,
parameterized over the S6a core-side adapter (`5` FF) and 1×2 crossbar (`619` FF) sequential
modules. Binds all `16` child kernels via `use` (no child body inlining). -/
@[expose] def bioBdmaStepFnOf
    (adapterMod : QSeqModule PicoAxilAdapterIn.qtype PicoAxilAdapterState.qtype
      PicoAxilAdapterOut.qtype)
    (crossbarMod : QSeqModule CrossbarIn.qtype CrossbarState.qtype CrossbarOut.qtype)
    (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair BioBdmaState.qtype BioBdmaIn.qtype)
                (.pair BioBdmaState.qtype BioBdmaOut.qtype) :=
  (quartz|
    use fDmareqStat  := bioDmareqStatFn
    use fSfr         := qBioSfrBank
    use fCdcL2p      := qCdcL2pBank
    use fCdcBlinded  := qCdcBlinded
    use fPclkGlue    := qPclkGlue
    use fPclkAsync   := pclkGlueAsyncRstFn
    use fDivs        := stepDividers4Fn
    use fCores       := stepCoresAndGlue4Fn
    use fShared      := qSharedAclkGlue
    use fSharedAsync := sharedAclkAsyncRstFn
    use fFifos       := stepFifos4Fn
    use fCbMoore     := crossbarMooreOutFn
    use fPrvAxil     := adapterMod
    use fAxilDemux   := crossbarMod
    use fCbAsync     := crossbarAsyncRstFn
    use fHostTail    := stepHostAxilTailFn
    fn step_bio_bdma (arg : .pair BioBdmaState.qtype BioBdmaIn.qtype) :
        .pair BioBdmaState.qtype BioBdmaOut.qtype :=
      let (st, inp) := arg
      let tks := inp.ticks
      let f   := inp.func
      let tkA  := tks.tick_aclk
      let tkP  := tks.tick_pclk
      let tkH  := tks.tick_hclk
      let tkAN := tks.tick_aclk_neg
      let rstN := f.reset_n
      let rst  := !rstN

      -- Phase 1: Pure Moore state projections breaking all inter-module boundaries
      let srEvstat := fDmareqStat((f.dmareq, st.sfrBank.main.dmaFilter.dmareqMap))
      let ctlActionAck :=
        st.ctlActionAckCdc.multiregimpl01 ^^^ st.ctlActionAckCdc.ps_toggle_o_r
      let trap4 :=
        st.cores[3].core.exec.trap ++ st.cores[2].core.exec.trap ++
        st.cores[1].core.exec.trap ++ st.cores[0].core.exec.trap
      let dbgPc4 := #[
        st.cores[0].core.exec.dbg_pc_hi ++ 0#1,
        st.cores[1].core.exec.dbg_pc_hi ++ 0#1,
        st.cores[2].core.exec.dbg_pc_hi ++ 0#1,
        st.cores[3].core.exec.dbg_pc_hi ++ 0#1
      ]
      let fifoRdata4 := #[
        st.fifos[0].storage_dat1, st.fifos[1].storage_dat1,
        st.fifos[2].storage_dat1, st.fifos[3].storage_dat1
      ]
      let fifoLevel4 := #[
        st.fifos[0].level0 + zext(4, st.fifos[0].readable_1),
        st.fifos[1].level0 + zext(4, st.fifos[1].readable_1),
        st.fifos[2].level0 + zext(4, st.fifos[2].readable_1),
        st.fifos[3].level0 + zext(4, st.fifos[3].readable_1)
      ]
      let fifoReadable4 :=
        st.fifos[3].readable_1 ++ st.fifos[2].readable_1 ++
        st.fifos[1].readable_1 ++ st.fifos[0].readable_1
      let fifoWritable4 :=
        (st.fifos[3].level0 != 8#4) ++ (st.fifos[2].level0 != 8#4) ++
        (st.fifos[1].level0 != 8#4) ++ (st.fifos[0].level0 != 8#4)
      let aggEvents :=
        st.sharedAclkGlue.event.aggregated_events_hi ++
        st.sharedAclkGlue.event.event_aggregator.q
      -- Phase 1 Moore projections for `/prv_axil` (`qPicoAxilAdapter_mem_out_eq`) and
      -- `/axil_demux` (`qCrossbar_out_eq_moore`), breaking the DMA cycle boundary cleanly.
      let cbMoore  := fCbMoore(st.axilDemux)
      let dmaReady := st.prvAxil.mem_ready_reg
      let dmaRdata := cbMoore.s.r.data
      let dmaOwner := st.sharedAclkGlue.dmaArb.dma_owner

      -- Phase 2: `pclk` SFR bank (`2,278` FF), `pclk↔aclk` CDC banks (`112 + 9` FF), `PclkGlue`
      let sfrIn : BioSfrBankIn := {
        resetn           := rstN,
        apbs             := f.apbs,
        apbsFifo         := f.apbs_fifo,
        ctlActionSyncAck := ctlActionAck,
        pclkRegfifoLevel := st.pclkGlue.readback.pclk_regfifo_level,
        fdout            := st.pclkGlue.readback.fdout,
        pclkEventStatus  := st.pclkGlue.readback.pclk_event_status,
        gpioOut          := st.sharedAclkGlue.gpio.gpio_out,
        gpioDir          := st.sharedAclkGlue.gpio.gpio_dir,
        trap             := trap4,
        dbgPc            := dbgPc4,
        srEvstat         := srEvstat
      }
      let (sfrRun, sfrOut) := fSfr((st.sfrBank, sfrIn))
      let sfrNext := if !rstN then default(BioSfrBankState)
                     else if tkP then sfrRun else st.sfrBank
      let sm := sfrOut.main
      let sp := sfrOut.pages
      let cdcL2pIn : CdcL2pBankIn := {
        reset                      := rst,
        tick_pclk                  := tkP,
        tick_aclk                  := tkA,
        ctl_action                 := sm.ctlAction,
        push                       := sm.push,
        pull                       := sm.pull,
        pclk_event_set_valid       := sm.pclkEventSetValid,
        pclk_event_clr_valid       := sm.pclkEventClrValid,
        do_fifo_clr                := sm.doFifoClr,
        pclk_event_set_valid_alias := sp[3].pclkEventSetValidAlias ++
                                      sp[2].pclkEventSetValidAlias ++
                                      sp[1].pclkEventSetValidAlias ++
                                      sp[0].pclkEventSetValidAlias,
        pclk_event_clr_valid_alias := sp[3].pclkEventClrValidAlias ++
                                      sp[2].pclkEventClrValidAlias ++
                                      sp[1].pclkEventClrValidAlias ++
                                      sp[0].pclkEventClrValidAlias,
        push_alias                 := sp[3].pushAlias ++ sp[2].pushAlias ++
                                      sp[1].pushAlias ++ sp[0].pushAlias,
        pull_alias                 := sp[3].pullAlias ++ sp[2].pullAlias ++
                                      sp[1].pullAlias ++ sp[0].pullAlias
      }
      let (cdcL2pNext, cdcL2pOut) := fCdcL2p((st.cdcL2pBank, cdcL2pIn))
      let cdcBlindedIn : CdcBlindedIn := {
        reset := rst, tick_a := tkA, tick_b := tkP, in_a := cdcL2pOut.ctl_action_sync
      }
      let (cdcBlindedNext, _) := fCdcBlinded((st.ctlActionAckCdc, cdcBlindedIn))
      let pclkIn : PclkGlueIn := {
        reset_n           := rstN,
        regfifo_level     := fifoLevel4,
        regfifo_rdata     := fifoRdata4,
        aggregated_events := aggEvents,
        irqmask0          := sm.irqmask[0],
        irqmask1          := sm.irqmask[1],
        irqmask2          := sm.irqmask[2],
        irqmask3          := sm.irqmask[3],
        irq_edge          := sm.irqEdge,
        host_mem_rdata    := st.sharedAclkGlue.hostRdata.host_mem_rdata
      }
      let (pclkRun, pclkOut) := fPclkGlue((st.pclkGlue, pclkIn))
      let pclkNext := if tkP then pclkRun
                      else if !rstN then fPclkAsync(st.pclkGlue)
                      else st.pclkGlue

      -- Phase 3: 4 × `pio_divider` (`104` FF, `aclk`)
      let divsOut := fDivs({
        tick_aclk      := tkA,
        reset_n        := rstN,
        cmatpg         := f.cmatpg,
        clkdiv_restart := sm.clkdivRestart,
        div_int        := sm.divInt,
        div_frac       := sm.divFrac,
        states         := st.dividers : Dividers4In
      })

      -- Phase 4: 4 × (`PicoRv32` + `PerCoreGlue` + `ImemRam`) (`5,704` FF)
      let gpSt := st.sharedAclkGlue.gpio
      let gpioInCleaned :=
        (sm.syncBypass &&& gpSt.gpio_in_sync0) ||| (~~~sm.syncBypass &&& gpSt.gpio_in_sync1)
      let gpioInMaybeSnapped :=
        if sm.snapInputToQuantum then gpSt.gpio_in_snapped else gpioInCleaned
      let hsSt := st.sharedAclkGlue.hostSync
      let coresOut := fCores({
        tick_aclk             := tkA,
        tick_aclk_neg         := tkAN,
        reset_n               := rstN,
        cmatpg                := f.cmatpg,
        ctl_action_sync       := cdcL2pOut.ctl_action_sync,
        en                    := sm.en,
        clkdiv_restart        := sm.clkdivRestart,
        a_restart             := hsSt.a_restart,
        use_extclk_aclk       := hsSt.use_extclk_aclk,
        extclk_gpio_aclk      := hsSt.extclk_gpio_aclk,
        gpio_in_sync1         := gpSt.gpio_in_sync1,
        gpio_in_maybe_snapped := gpioInMaybeSnapped,
        aggregated_events     := aggEvents,
        penable               := divsOut.penable,
        regfifo_rdata         := fifoRdata4,
        regfifo_readable      := fifoReadable4,
        regfifo_writable      := fifoWritable4,
        apbs_imem             := f.apbs_imem,
        rbif_ramtrm           := f.rbif_ramtrm,
        imem_rb_q             := f.imem_rb_q,
        dma_ready             := dmaReady,
        dma_owner             := dmaOwner,
        dma_rdata             := dmaRdata,
        cores                 := st.cores,
        perCoreGlue           := st.perCoreGlue,
        imemWrappers          := st.imemWrappers : CoresAndGlue4In
      })

      -- Phase 5: `SharedAclkGlue` (`981` FF) + 4 × `RegFifo` (`1,196` FF)
      let hostSyncIn : HostAclkSyncIn := {
        fdin                 := sm.fdin,
        fdin_alias           := #[sp[0].fdinAlias, sp[1].fdinAlias,
                                  sp[2].fdinAlias, sp[3].fdinAlias],
        fifo_event_level     := sm.fifoEventLevel,
        fifo_event_eq_mask   := sm.fifoEventEqMask,
        fifo_event_lt_mask   := sm.fifoEventLtMask,
        fifo_event_gt_mask   := sm.fifoEventGtMask,
        pclk_event_set       := sm.pclkEventSet,
        pclk_event_clr       := sm.pclkEventClr,
        pclk_event_set_alias := #[sp[0].pclkEventSetAlias, sp[1].pclkEventSetAlias,
                                  sp[2].pclkEventSetAlias, sp[3].pclkEventSetAlias],
        pclk_event_clr_alias := #[sp[0].pclkEventClrAlias, sp[1].pclkEventClrAlias,
                                  sp[2].pclkEventClrAlias, sp[3].pclkEventClrAlias],
        restart              := sm.restart,
        extclk_gpio_0        := sm.extclkGpio[0],
        extclk_gpio_1        := sm.extclkGpio[1],
        extclk_gpio_2        := sm.extclkGpio[2],
        extclk_gpio_3        := sm.extclkGpio[3],
        use_extclk           := sm.useExtclk,
        fifo_to_reset        := sm.fifoToReset
      }
      let sharedIn : SharedAclkGlueIn := {
        reset_n                    := rstN,
        cmatpg                     := f.cmatpg,
        hostSyncIn                 := hostSyncIn,
        dmareq                     := f.dmareq,
        cr_evmap                   := sm.crEvmap,
        push_sync                  := cdcL2pOut.push_sync,
        push_alias_sync            := cdcL2pOut.push_alias_sync,
        pull_sync                  := cdcL2pOut.pull_sync,
        pull_alias_sync            := cdcL2pOut.pull_alias_sync,
        host_event_set_valid       := cdcL2pOut.host_event_set_valid,
        host_event_clr_valid       := cdcL2pOut.host_event_clr_valid,
        do_fifo_clr_aclk           := cdcL2pOut.do_fifo_clr_aclk,
        host_event_set_valid_alias := cdcL2pOut.host_event_set_valid_alias,
        host_event_clr_valid_alias := cdcL2pOut.host_event_clr_valid_alias,
        en_sync                    := coresOut.en_sync,
        penable                    := divsOut.penable,
        mach_regfifo_wr            := coresOut.mach_regfifo_wr,
        mach_regfifo_rd            := coresOut.mach_regfifo_rd,
        mach_regfifo_wdata         := coresOut.mach_regfifo_wdata,
        regfifo_level              := fifoLevel4,
        event_set                  := coresOut.event_set,
        event_set_valid            := coresOut.event_set_valid,
        event_clr                  := coresOut.event_clr,
        event_clr_valid            := coresOut.event_clr_valid,
        bio_gpio_pi                := f.bio_gpio_pi,
        out_invert                 := sm.outInvert,
        oe_invert                  := sm.oeInvert,
        in_invert                  := sm.inInvert,
        sync_bypass                := sm.syncBypass,
        snap_output_to_quantum     := sm.snapOutputToQuantum,
        snap_output_to_which       := sm.snapOutputToWhich,
        snap_input_to_quantum      := sm.snapInputToQuantum,
        snap_input_to_which        := sm.snapInputToWhich,
        gpio_set                   := coresOut.gpio_set,
        gpio_clr                   := coresOut.gpio_clr,
        gpdir_set                  := coresOut.gpdir_set,
        gpdir_clr                  := coresOut.gpdir_clr,
        gpio_set_valid             := coresOut.gpio_set_valid,
        gpio_clr_valid             := coresOut.gpio_clr_valid,
        gpdir_set_valid            := coresOut.gpdir_set_valid,
        gpdir_clr_valid            := coresOut.gpdir_clr_valid,
        mem_valid                  := coresOut.mem_valid,
        mem_ready                  := coresOut.mem_ready,
        ext_addr                   := coresOut.ext_addr,
        mem_instr                  := coresOut.mem_instr,
        mem_addr                   := coresOut.mem_addr,
        mem_wdata                  := coresOut.mem_wdata,
        mem_wstrb                  := coresOut.mem_wstrb,
        dma_ready                  := dmaReady,
        host_mem_rd                := coresOut.host_mem_rd,
        host_mem_rdata_capture     := coresOut.host_mem_rdata_capture
      }
      let (sharedRun, sharedOut) := fShared((st.sharedAclkGlue, sharedIn))
      let sharedNext := if tkA then sharedRun
                        else if !rstN then fSharedAsync(st.sharedAclkGlue)
                        else st.sharedAclkGlue
      let fifosNext := fFifos({
        tick_aclk     := tkA,
        fifo_reset    := sharedOut.fifo_reset,
        regfifo_wdata := sharedOut.regfifo_wdata,
        regfifo_we    := sharedOut.regfifo_we,
        regfifo_re    := sharedOut.regfifo_re,
        states        := st.fifos : Fifos4In
      })

      -- Phase 6: DMA AXI4-Lite fabric (`prv_axil` 5 FF, `axil_demux` 619 FF, `HostAxilTail` 660 FF)
      let prvIn : PicoAxilAdapterIn := {
        resetn          := rstN,
        mem_axi_awready := cbMoore.s.awready,
        mem_axi_wready  := cbMoore.s.wready,
        mem_axi_bvalid  := cbMoore.s.b.valid,
        mem_axi_arready := cbMoore.s.arready,
        mem_axi_rvalid  := cbMoore.s.r.valid,
        mem_axi_rdata   := cbMoore.s.r.data,
        mem             := {
          mem_valid := sharedOut.adapter_mem_valid,
          mem_instr := sharedOut.adapter_mem_instr,
          mem_addr  := sharedOut.adapter_mem_addr,
          mem_wdata := sharedOut.adapter_mem_wdata,
          mem_wstrb := sharedOut.adapter_mem_wstrb
        }
      }
      let (prvRun, prvOut) := fPrvAxil((st.prvAxil, prvIn))
      let prvNext := if tkA then prvRun else st.prvAxil
      let memCdcMoore  := $(axilCdcMooreOut (quartz| st.memCdc))
      let periCdcMoore := $(axilCdcMooreOut (quartz| st.periCdc))
      let cbIn : CrossbarIn := {
        rst := rst,
        s   := prvOut.axi,
        m0  := periCdcMoore.s,
        m1  := memCdcMoore.s
      }
      let (cbRun, cbOut) := fAxilDemux((st.axilDemux, cbIn))
      let cbNext := if tkA then cbRun
                    else if !rstN then fCbAsync(st.axilDemux)
                    else st.axilDemux
      let tailOut := fHostTail({
        tick_aclk          := tkA,
        tick_hclk          := tkH,
        reset_n            := rstN,
        clocking_mode      := sm.clockingMode,
        filter_base        := sm.filterBase,
        filter_bounds      := sm.filterBounds,
        mem_gutter         := sm.memGutter,
        peri_gutter        := sm.periGutter,
        disable_filter_mem := sm.disableFilterMem,
        mem_axil_req       := cbOut.m1,
        peri_axil_req      := cbOut.m0,
        axim_rsp           := f.axim_rsp,
        ahbm_in            := f.ahbm,
        bridge_cut_in      := f.bridge_cut,
        memCdcSt           := st.memCdc,
        periCdcSt          := st.periCdc : HostAxilTailIn
      })

      -- Assemble next `BioBdmaState` (`11,849` FF) and `BioBdmaOut`
      let stNext : BioBdmaState := {
        cores           := coresOut.cores,
        fifos           := fifosNext,
        dividers        := divsOut.states,
        ctlActionAckCdc := cdcBlindedNext,
        imemWrappers    := coresOut.imemWrappers,
        sfrBank         := sfrNext,
        prvAxil         := prvNext,
        axilDemux       := cbNext,
        memCdc          := tailOut.memCdcSt,
        periCdc         := tailOut.periCdcSt,
        perCoreGlue     := coresOut.perCoreGlue,
        sharedAclkGlue  := sharedNext,
        pclkGlue        := pclkNext,
        cdcL2pBank      := cdcL2pNext
      }
      let apbxImemOut : .array ApbSlaveOut.qtype 4 := #[
        { prdata := pclkOut.apbx_imem_prdata, pready := pclkOut.apbx_imem_pready[0],
          pslverr := pclkOut.apbx_imem_pslverr[0] : ApbSlaveOut },
        { prdata := pclkOut.apbx_imem_prdata, pready := pclkOut.apbx_imem_pready[1],
          pslverr := pclkOut.apbx_imem_pslverr[1] : ApbSlaveOut },
        { prdata := pclkOut.apbx_imem_prdata, pready := pclkOut.apbx_imem_pready[2],
          pslverr := pclkOut.apbx_imem_pslverr[2] : ApbSlaveOut },
        { prdata := pclkOut.apbx_imem_prdata, pready := pclkOut.apbx_imem_pready[3],
          pslverr := pclkOut.apbx_imem_pslverr[3] : ApbSlaveOut }
      ]
      let out : BioBdmaOut := {
        bio_gpio_po   := sharedOut.bio_gpio_po,
        bio_gpio_oe   := sharedOut.bio_gpio_oe,
        irq           := pclkOut.irq,
        apbx          := sm.apbx,
        apbx_imem     := apbxImemOut,
        apbx_fifo     := #[sp[0].apbxFifo, sp[1].apbxFifo, sp[2].apbxFifo, sp[3].apbxFifo],
        axim          := tailOut.axim,
        ahbm          := tailOut.ahbm,
        rbif_ramrdata := coresOut.rbif_ramrdata,
        imem_cmd      := coresOut.imem_cmd,
        imem_trim     := coresOut.imem_trim,
        bridge_cut    := tailOut.bridge_cut_out
      }
      (stNext, out))

/-- Multi-clock sequential Quartz module for `bio_bdma` (`11,849` FF exact), parameterized by the
S6a core-side adapter and crossbar modules. Phase 1 uses the Moore projections
`st.prvAxil.mem_ready_reg` and `crossbarMooreOutFn(st.axilDemux)`, proven zero-gap for concrete
`qBioBdma` by `qPicoAxilAdapter_mem_out_eq` and `qCrossbar_out_eq_moore`. -/
@[expose] def qBioBdmaOf
    (adapterMod : QSeqModule PicoAxilAdapterIn.qtype PicoAxilAdapterState.qtype
      PicoAxilAdapterOut.qtype)
    (crossbarMod : QSeqModule CrossbarIn.qtype CrossbarState.qtype CrossbarOut.qtype) :
    QSeqModule BioBdmaIn.qtype BioBdmaState.qtype BioBdmaOut.qtype :=
  mkSeq "bio_bdma" (fun {var fn} => bioBdmaStepFnOf adapterMod crossbarMod var fn)

/-- Silicon-boundary wrapper adding scan-enable `test_se` (`test_se = 1` suppresses functional state
updates; `test_se = 0` reduces directly to `qBioBdmaOf`). -/
@[expose] def qBioBdmaSiliconWrapOf
    (adapterMod : QSeqModule PicoAxilAdapterIn.qtype PicoAxilAdapterState.qtype
      PicoAxilAdapterOut.qtype)
    (crossbarMod : QSeqModule CrossbarIn.qtype CrossbarState.qtype CrossbarOut.qtype) :
    QSeqModule BioBdmaSiliconWrapIn.qtype BioBdmaState.qtype BioBdmaOut.qtype :=
  let bioMod := qBioBdmaOf adapterMod crossbarMod
  mkSeq "bio_bdma_silicon_wrap" fun {_ _} =>
    (quartz|
      use bioFn := bioMod
      fn step_bio_bdma_silicon_wrap
          (arg : .pair BioBdmaState.qtype BioBdmaSiliconWrapIn.qtype) :
          .pair BioBdmaState.qtype BioBdmaOut.qtype :=
        let (st, wInp) := arg
        let (stRun, outRun) := bioFn((st, wInp.inner))
        let stFinal := if wInp.test_se then st else stRun
        (stFinal, outRun))

/-! ## 2. O(1) Modular Well-Formedness Certificates (`<= std3`) -/

private theorem bindClosed16
    {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γf : QFnCtx fn1 fn2}
    {fa1 fb1 fa2 fb2 fa3 fb3 fa4 fb4 fa5 fb5 fa6 fb6 fa7 fb7 fa8 fb8
     fa9 fb9 fa10 fb10 fa11 fb11 fa12 fb12 fa13 fb13 fa14 fb14 fa15 fb15 fa16 fb16 a b : QType}
    {sub1  : ∀ var fn, QFns var fn fa1  fb1}  (h1  : QFns.Wf sub1)
    {sub2  : ∀ var fn, QFns var fn fa2  fb2}  (h2  : QFns.Wf sub2)
    {sub3  : ∀ var fn, QFns var fn fa3  fb3}  (h3  : QFns.Wf sub3)
    {sub4  : ∀ var fn, QFns var fn fa4  fb4}  (h4  : QFns.Wf sub4)
    {sub5  : ∀ var fn, QFns var fn fa5  fb5}  (h5  : QFns.Wf sub5)
    {sub6  : ∀ var fn, QFns var fn fa6  fb6}  (h6  : QFns.Wf sub6)
    {sub7  : ∀ var fn, QFns var fn fa7  fb7}  (h7  : QFns.Wf sub7)
    {sub8  : ∀ var fn, QFns var fn fa8  fb8}  (h8  : QFns.Wf sub8)
    {sub9  : ∀ var fn, QFns var fn fa9  fb9}  (h9  : QFns.Wf sub9)
    {sub10 : ∀ var fn, QFns var fn fa10 fb10} (h10 : QFns.Wf sub10)
    {sub11 : ∀ var fn, QFns var fn fa11 fb11} (h11 : QFns.Wf sub11)
    {sub12 : ∀ var fn, QFns var fn fa12 fb12} (h12 : QFns.Wf sub12)
    {sub13 : ∀ var fn, QFns var fn fa13 fb13} (h13 : QFns.Wf sub13)
    {sub14 : ∀ var fn, QFns var fn fa14 fb14} (h14 : QFns.Wf sub14)
    {sub15 : ∀ var fn, QFns var fn fa15 fb15} (h15 : QFns.Wf sub15)
    {sub16 : ∀ var fn, QFns var fn fa16 fb16} (h16 : QFns.Wf sub16)
    {k1 : fn1 fa1 fb1 → fn1 fa2 fb2 → fn1 fa3 fb3 → fn1 fa4 fb4 →
          fn1 fa5 fb5 → fn1 fa6 fb6 → fn1 fa7 fb7 → fn1 fa8 fb8 →
          fn1 fa9 fb9 → fn1 fa10 fb10 → fn1 fa11 fb11 → fn1 fa12 fb12 →
          fn1 fa13 fb13 → fn1 fa14 fb14 → fn1 fa15 fb15 → fn1 fa16 fb16 →
          QFns var1 fn1 a b}
    {k2 : fn2 fa1 fb1 → fn2 fa2 fb2 → fn2 fa3 fb3 → fn2 fa4 fb4 →
          fn2 fa5 fb5 → fn2 fa6 fb6 → fn2 fa7 fb7 → fn2 fa8 fb8 →
          fn2 fa9 fb9 → fn2 fa10 fb10 → fn2 fa11 fb11 → fn2 fa12 fb12 →
          fn2 fa13 fb13 → fn2 fa14 fb14 → fn2 fa15 fb15 → fn2 fa16 fb16 →
          QFns var2 fn2 a b}
    (hk : ∀ f1₁ f1₂ f2₁ f2₂ f3₁ f3₂ f4₁ f4₂ f5₁ f5₂ f6₁ f6₂ f7₁ f7₂ f8₁ f8₂
            f9₁ f9₂ f10₁ f10₂ f11₁ f11₂ f12₁ f12₂ f13₁ f13₂ f14₁ f14₂ f15₁ f15₂ f16₁ f16₂,
      QFnsRel
        (⟨(fa16, fb16), (f16₁, f16₂)⟩ :: ⟨(fa15, fb15), (f15₁, f15₂)⟩ ::
         ⟨(fa14, fb14), (f14₁, f14₂)⟩ :: ⟨(fa13, fb13), (f13₁, f13₂)⟩ ::
         ⟨(fa12, fb12), (f12₁, f12₂)⟩ :: ⟨(fa11, fb11), (f11₁, f11₂)⟩ ::
         ⟨(fa10, fb10), (f10₁, f10₂)⟩ :: ⟨(fa9, fb9), (f9₁, f9₂)⟩ ::
         ⟨(fa8, fb8), (f8₁, f8₂)⟩ :: ⟨(fa7, fb7), (f7₁, f7₂)⟩ ::
         ⟨(fa6, fb6), (f6₁, f6₂)⟩ :: ⟨(fa5, fb5), (f5₁, f5₂)⟩ ::
         ⟨(fa4, fb4), (f4₁, f4₂)⟩ :: ⟨(fa3, fb3), (f3₁, f3₂)⟩ ::
         ⟨(fa2, fb2), (f2₁, f2₂)⟩ :: ⟨(fa1, fb1), (f1₁, f1₂)⟩ :: Γf)
        (k1 f1₁ f2₁ f3₁ f4₁ f5₁ f6₁ f7₁ f8₁ f9₁ f10₁ f11₁ f12₁ f13₁ f14₁ f15₁ f16₁)
        (k2 f1₂ f2₂ f3₂ f4₂ f5₂ f6₂ f7₂ f8₂ f9₂ f10₂ f11₂ f12₂ f13₂ f14₂ f15₂ f16₂)) :
    QFnsRel Γf
      (bindQFns (sub1 var1 fn1) fun f1 => bindQFns (sub2 var1 fn1) fun f2 =>
       bindQFns (sub3 var1 fn1) fun f3 => bindQFns (sub4 var1 fn1) fun f4 =>
       bindQFns (sub5 var1 fn1) fun f5 => bindQFns (sub6 var1 fn1) fun f6 =>
       bindQFns (sub7 var1 fn1) fun f7 => bindQFns (sub8 var1 fn1) fun f8 =>
       bindQFns (sub9 var1 fn1) fun f9 => bindQFns (sub10 var1 fn1) fun f10 =>
       bindQFns (sub11 var1 fn1) fun f11 => bindQFns (sub12 var1 fn1) fun f12 =>
       bindQFns (sub13 var1 fn1) fun f13 => bindQFns (sub14 var1 fn1) fun f14 =>
       bindQFns (sub15 var1 fn1) fun f15 => bindQFns (sub16 var1 fn1) fun f16 =>
         k1 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16)
      (bindQFns (sub1 var2 fn2) fun f1 => bindQFns (sub2 var2 fn2) fun f2 =>
       bindQFns (sub3 var2 fn2) fun f3 => bindQFns (sub4 var2 fn2) fun f4 =>
       bindQFns (sub5 var2 fn2) fun f5 => bindQFns (sub6 var2 fn2) fun f6 =>
       bindQFns (sub7 var2 fn2) fun f7 => bindQFns (sub8 var2 fn2) fun f8 =>
       bindQFns (sub9 var2 fn2) fun f9 => bindQFns (sub10 var2 fn2) fun f10 =>
       bindQFns (sub11 var2 fn2) fun f11 => bindQFns (sub12 var2 fn2) fun f12 =>
       bindQFns (sub13 var2 fn2) fun f13 => bindQFns (sub14 var2 fn2) fun f14 =>
       bindQFns (sub15 var2 fn2) fun f15 => bindQFns (sub16 var2 fn2) fun f16 =>
         k2 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16) :=
  FastWf.QFnsRel.bindClosed6 h1 h2 h3 h4 h5 h6 fun _ _ _ _ _ _ _ _ _ _ _ _ =>
  FastWf.QFnsRel.bindClosed5 h7 h8 h9 h10 h11 fun _ _ _ _ _ _ _ _ _ _ =>
  FastWf.QFnsRel.bindClosed5 h12 h13 h14 h15 h16 fun _ _ _ _ _ _ _ _ _ _ =>
    hk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- Modular PHOAS well-formedness of `bioBdmaStepFnOf` via batched `bindClosed16` +
`fast_quartz_wf` (`<= std3`, single-copy body AST). -/
theorem bioBdmaStepFnOf_wf
    {adapterMod : QSeqModule PicoAxilAdapterIn.qtype PicoAxilAdapterState.qtype
      PicoAxilAdapterOut.qtype}
    {crossbarMod : QSeqModule CrossbarIn.qtype CrossbarState.qtype CrossbarOut.qtype}
    (hAdWf : adapterMod.Wf) (hCbWf : crossbarMod.Wf) :
    QFns.Wf (bioBdmaStepFnOf adapterMod crossbarMod) := by
  intro var1 var2 fn1 fn2
  dsimp only [bioBdmaStepFnOf, axilCdcMooreOut,
    Axil.CdcWr.axilCdcWrMooreOut, Axil.CdcRd.axilCdcRdMooreOut]
  refine bindClosed16
    bioDmareqStatFn_wf qBioSfrBank_wf.1 qCdcL2pBank_wf.1 qCdcBlinded_wf.1
    qPclkGlue_wf.1 pclkGlueAsyncRstFn_wf
    stepDividers4Fn_wf stepCoresAndGlue4Fn_wf qSharedAclkGlue_wf.1
    sharedAclkAsyncRstFn_wf stepFifos4Fn_wf
    crossbarMooreOutFn_wf hAdWf.1 hCbWf.1 crossbarAsyncRstFn_wf stepHostAxilTailFn_wf
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
  fast_quartz_wf

/-- Sequential module well-formedness of `qBioBdmaOf` (`11,849` FF, `<= std3`). -/
theorem qBioBdmaOf_wf
    {adapterMod : QSeqModule PicoAxilAdapterIn.qtype PicoAxilAdapterState.qtype
      PicoAxilAdapterOut.qtype}
    {crossbarMod : QSeqModule CrossbarIn.qtype CrossbarState.qtype CrossbarOut.qtype}
    (hAdWf : adapterMod.Wf) (hCbWf : crossbarMod.Wf) :
    (qBioBdmaOf adapterMod crossbarMod).Wf :=
  ⟨bioBdmaStepFnOf_wf hAdWf hCbWf, QSeqModule.wf_bads_nil⟩

/-- Sequential module well-formedness of `qBioBdmaSiliconWrapOf` (`11,849` FF, `<= std3`). -/
theorem qBioBdmaSiliconWrapOf_wf
    {adapterMod : QSeqModule PicoAxilAdapterIn.qtype PicoAxilAdapterState.qtype
      PicoAxilAdapterOut.qtype}
    {crossbarMod : QSeqModule CrossbarIn.qtype CrossbarState.qtype CrossbarOut.qtype}
    (hAdWf : adapterMod.Wf) (hCbWf : crossbarMod.Wf) :
    (qBioBdmaSiliconWrapOf adapterMod crossbarMod).Wf := by
  refine ⟨?_, QSeqModule.wf_bads_nil⟩
  intro var1 var2 fn1 fn2
  dsimp only [qBioBdmaSiliconWrapOf, mkSeq]
  refine FastWf.QFnsRel.bindClosed (qBioBdmaOf_wf hAdWf hCbWf).1 fun _ _ => ?_
  fast_quartz_wf

/-! ## 3. Concrete Silicon Top-Level (`qBioBdma`, `qBioBdmaSiliconWrap`) -/

/-- Concrete `11,849`-FF Baochip-1x BIO architectural top-level `QSeqModule`, instantiating
`qBioBdmaOf` with S6a's verified `qPicoAxilAdapter` (`5` FF) and `qCrossbar` (`619` FF). -/
@[expose] def qBioBdma :
    QSeqModule BioBdmaIn.qtype BioBdmaState.qtype BioBdmaOut.qtype :=
  qBioBdmaOf qPicoAxilAdapter qCrossbar

/-- Concrete `11,849`-FF silicon-boundary wrapper adding scan-enable `test_se`. -/
@[expose] def qBioBdmaSiliconWrap :
    QSeqModule BioBdmaSiliconWrapIn.qtype BioBdmaState.qtype BioBdmaOut.qtype :=
  qBioBdmaSiliconWrapOf qPicoAxilAdapter qCrossbar

/-- Modular PHOAS well-formedness of the concrete `11,849`-FF `qBioBdma` module (`<= std3`). -/
theorem qBioBdma_wf : qBioBdma.Wf :=
  qBioBdmaOf_wf qPicoAxilAdapter_wf qCrossbar_wf

/-- Modular PHOAS well-formedness of the concrete `qBioBdmaSiliconWrap` module (`<= std3`). -/
theorem qBioBdmaSiliconWrap_wf : qBioBdmaSiliconWrap.Wf :=
  qBioBdmaSiliconWrapOf_wf qPicoAxilAdapter_wf qCrossbar_wf

/-- Combined PHOAS well-formedness certificate for both `qBioBdma` and `qBioBdmaSiliconWrap`
(`<= std3`, single `audit_axioms` pass covering all 14 subsystems and all 11 `BioBdmaWiring`
kernels). -/
theorem qBioBdma_and_siliconWrap_wf : qBioBdma.Wf ∧ qBioBdmaSiliconWrap.Wf :=
  ⟨qBioBdma_wf, qBioBdmaSiliconWrap_wf⟩

/-! ## 4. Silicon Wrapper & Crossbar Boundary Consistency (`<= std3`) -/

/-- When `test_se = 0#1`, `qBioBdmaSiliconWrapOf` reduces identically to `qBioBdmaOf`. -/
theorem qBioBdmaSiliconWrapOf_test_se_zero
    (adapterMod : QSeqModule PicoAxilAdapterIn.qtype PicoAxilAdapterState.qtype
      PicoAxilAdapterOut.qtype)
    (crossbarMod : QSeqModule CrossbarIn.qtype CrossbarState.qtype CrossbarOut.qtype)
    (st : BioBdmaState.qtype.interp) (inp : BioBdmaIn.qtype.interp) :
    (qBioBdmaSiliconWrapOf adapterMod crossbarMod).stepFn st (0#1, inp, ()) =
      (qBioBdmaOf adapterMod crossbarMod).stepFn st inp := by
  dsimp only [QSeqModule.stepFn, qBioBdmaSiliconWrapOf, mkSeq]
  rw [FastWf.bindQFns_interp]
  dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QBinop.interp, QPath.get, QType.structGetAt]
  rfl

/-- When `test_se = 1#1`, `qBioBdmaSiliconWrapOf` freezes all `11,849` flip-flops while exposing
the identical combinational output bus of `qBioBdmaOf`. -/
theorem qBioBdmaSiliconWrapOf_test_se_one
    (adapterMod : QSeqModule PicoAxilAdapterIn.qtype PicoAxilAdapterState.qtype
      PicoAxilAdapterOut.qtype)
    (crossbarMod : QSeqModule CrossbarIn.qtype CrossbarState.qtype CrossbarOut.qtype)
    (st : BioBdmaState.qtype.interp) (inp : BioBdmaIn.qtype.interp) :
    (qBioBdmaSiliconWrapOf adapterMod crossbarMod).stepFn st (1#1, inp, ()) =
      (st, ((qBioBdmaOf adapterMod crossbarMod).stepFn st inp).2) := by
  dsimp only [QSeqModule.stepFn, qBioBdmaSiliconWrapOf, mkSeq]
  rw [FastWf.bindQFns_interp]
  dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QBinop.interp, QPath.get, QType.structGetAt]
  rfl

/-- Concrete `test_se = 0#1` identity for `qBioBdmaSiliconWrap`. -/
theorem qBioBdmaSiliconWrap_test_se_zero
    (st : BioBdmaState.qtype.interp) (inp : BioBdmaIn.qtype.interp) :
    qBioBdmaSiliconWrap.stepFn st (0#1, inp, ()) = qBioBdma.stepFn st inp :=
  qBioBdmaSiliconWrapOf_test_se_zero qPicoAxilAdapter qCrossbar st inp

/-- Concrete `test_se = 1#1` state-freeze identity for `qBioBdmaSiliconWrap`. -/
theorem qBioBdmaSiliconWrap_test_se_one
    (st : BioBdmaState.qtype.interp) (inp : BioBdmaIn.qtype.interp) :
    qBioBdmaSiliconWrap.stepFn st (1#1, inp, ()) = (st, (qBioBdma.stepFn st inp).2) :=
  qBioBdmaSiliconWrapOf_test_se_one qPicoAxilAdapter qCrossbar st inp

private theorem bv1_moore_wready (sSel sDrop m0Val m0Rdy m0Sel m1Val m1Rdy m1Sel : BitVec 1) :
    BitVec.ofBool
      (((if sSel == 1#1 then
          BitVec.ofBool ((m1Sel == 0#1) && (m1Val == 1#1) && (m1Rdy == 1#1))
        else
          BitVec.ofBool ((m0Sel == 0#1) && (m0Val == 1#1) && (m0Rdy == 1#1))) == 1#1) ||
       (sDrop == 1#1)) =
    ((if sSel != 0#1 then
        m1Val &&& (m1Rdy &&& BitVec.ofBool (m1Sel == 0#1))
      else
        m0Val &&& (m0Rdy &&& BitVec.ofBool (m0Sel == 0#1))) ||| sDrop) := by
  revert sSel sDrop m0Val m0Rdy m0Sel m1Val m1Rdy m1Sel; decide

private theorem bv1_moore_rdy0 (v r s : BitVec 1) :
    BitVec.ofBool ((v == 1#1) && (r == 1#1) && !(s == 1#1)) =
      ((v &&& r) &&& BitVec.ofBool (s == 0#1)) := by
  revert v r s; decide

private theorem bv1_moore_rdy1 (v r s : BitVec 1) :
    BitVec.ofBool ((v == 1#1) && (r == 1#1) && (s == 1#1)) = ((v &&& r) &&& s) := by
  revert v r s; decide

/-- **Zero-Gap Moore Consistency for `/axil_demux` (`qCrossbar_out_eq_moore`, `<= std3`):**
For EVERY crossbar state `st` and EVERY input `inp`, the combinational output of S6a's `qCrossbar`
equals `evalQFns crossbarMooreOutFn st` bit-for-bit. This proves that breaking the
`prv_axil ↔ axil_demux` cycle boundary in `qBioBdma` via `crossbarMooreOutFn` introduces zero
behavioral discrepancy. -/
theorem qCrossbar_out_eq_moore
    (st : CrossbarState.qtype.interp) (inp : CrossbarIn.qtype.interp) :
    (qCrossbar.stepFn st inp).2 = evalQFns crossbarMooreOutFn st := by
  have hSt : (CrossbarState.ofQ st).toQ = st := CrossbarState.toQ_ofQ st
  have hIn : (CrossbarIn.ofQ inp).toQ = inp := CrossbarIn.toQ_ofQ inp
  rw [← hSt, ← hIn]
  generalize CrossbarState.ofQ st = s
  generalize CrossbarIn.ofQ inp = i
  have hDec := (qCrossbar_step_decomposes s i).2
  have hWr :
      CrossbarWrOut.ofQ
        (Axil.CrossbarWr.qCrossbarWr.stepFn s.wr.toQ (crossbarInToWr i).toQ).2 =
      (Axil.CrossbarWr.crossbarWrStepSpec s.wr (crossbarInToWr i)).2 :=
    congrArg Prod.snd (Axil.CrossbarWr.qCrossbarWr_step_eq s.wr (crossbarInToWr i))
  have hRd :
      CrossbarRdOut.ofQ
        (Axil.CrossbarRd.qCrossbarRd.stepFn s.rd.toQ (crossbarInToRd i).toQ).2 =
      (Axil.CrossbarRd.crossbarRdStepSpec s.rd (crossbarInToRd i)).2 :=
    congrArg Prod.snd (Axil.CrossbarRd.qCrossbarRd_step_eq s.rd (crossbarInToRd i))
  rw [hWr, hRd] at hDec
  have hOut : (qCrossbar.stepFn s.toQ i.toQ).2 =
      (combineCrossbarOut (Axil.CrossbarWr.crossbarWrStepSpec s.wr (crossbarInToWr i)).2
        (Axil.CrossbarRd.crossbarRdStepSpec s.rd (crossbarInToRd i)).2).toQ := by
    rw [← hDec, CrossbarOut.toQ_ofQ]
  rw [hOut]
  rcases s with ⟨⟨⟨_, _, _, _, wrSel, _, wrVal, _⟩, ⟨_, wrARdy, _, _, _, _, _⟩,
      ⟨wSel, wDrop, _⟩, ⟨wrBRdy, wrBResp, wrBVal⟩,
      ⟨_, ⟨m0WSel, m0WVal, _⟩, _, ⟨⟨_, m0AwA, m0AwP, m0AwV⟩, ⟨m0WRdy, m0WD, m0WS, m0WV, _, _, _⟩⟩⟩,
      ⟨_, ⟨m1WSel, m1WVal, _⟩, _, ⟨⟨_, m1AwA, m1AwP, m1AwV⟩, ⟨m1WRdy, m1WD, m1WS, m1WV, _, _, _⟩⟩⟩⟩,
    ⟨⟨_, _, _, _, rdSel, _, rdVal, _⟩, ⟨_, rdARdy, _, _, _, _⟩,
      ⟨rdRRdy, rdRD, rdRR, rdRV, _, _, _⟩,
      ⟨_, _, ⟨_, m0ArA, m0ArP, m0ArV⟩⟩,
      ⟨_, _, ⟨_, m1ArA, m1ArP, m1ArV⟩⟩⟩⟩
  dsimp only [combineCrossbarOut, CrossbarOut.toQ, AxilRsp.toQ, AxilReq.toQ,
    AxilAddr.toQ, AxilW.toQ, AxilB.toQ, AxilR.toQ,
    Axil.CrossbarWr.crossbarWrStepSpec, Axil.CrossbarWr.crossbarWrMasterSpec,
    Axil.CrossbarRd.crossbarRdStepSpec, Axil.CrossbarRd.crossbarRdMasterSpec,
    Axil.CrossbarAddr.crossbarAddrWrSpec, Axil.CrossbarAddr.crossbarAddrRdSpec,
    Axil.Register.addrSimpleSliceSpec, Axil.Register.wSkidSliceSpec,
    Axil.Register.bSimpleSliceSpec, Axil.Register.rSkidSliceEco13Spec]
  rw [bv1_moore_wready, bv1_moore_rdy0, bv1_moore_rdy1, bv1_moore_rdy0, bv1_moore_rdy1]
  rfl

/-- **Zero-Gap Boundary Consistency for `/prv_axil` (`qPicoAxilAdapter_mem_out_eq`, `<= std3`):**
For EVERY adapter state `st` and EVERY input `inp`, S6a's `qPicoAxilAdapter` drives
`out.mem.mem_ready = st.mem_ready_reg` (pure Moore) and `out.mem.mem_rdata = inp.mem_axi_rdata`
(pure feedthrough from `/axil_demux` `cbMoore.s.r.data`), proving Phase 1's `dmaReady`/`dmaRdata`
pre-wires introduce zero behavioral discrepancy for concrete `qBioBdma`. -/
theorem qPicoAxilAdapter_mem_out_eq
    (st : PicoAxilAdapterState.qtype.interp) (inp : PicoAxilAdapterIn.qtype.interp) :
    let mOut := (qPicoAxilAdapter.stepFn st inp).2.2.1
    mOut.1 = st.2.2.2.2.1 ∧ mOut.2.1 = inp.2.2.2.2.2.2.1 := by
  have hSt : (PicoAxilAdapterState.ofQ st).toQ = st := PicoAxilAdapterState.toQ_ofQ st
  have hIn : (PicoAxilAdapterIn.ofQ inp).toQ = inp := PicoAxilAdapterIn.toQ_ofQ inp
  rw [← hSt, ← hIn]
  generalize PicoAxilAdapterState.ofQ st = s
  generalize PicoAxilAdapterIn.ofQ inp = i
  have hStep := congrArg Prod.snd (Axil.Adapter.qPicoAxilAdapter_step_eq s i)
  dsimp only at hStep
  have hOut :
      (qPicoAxilAdapter.stepFn s.toQ i.toQ).2 = (Axil.Adapter.adapterStepSpec s i).2.toQ := by
    rw [← hStep, PicoAxilAdapterOut.toQ_ofQ]
  rw [hOut]
  exact ⟨rfl, rfl⟩

/-- **Exact Async-Reset Overlay Consistency for `/axil_demux`
(`crossbarAsyncRstFn_eq_crossbarAsyncRst`, `<= std3`):**
`BioBdmaWiring.crossbarAsyncRstFn` agrees identically on all `619` flip-flops (`605` async-clear +
`2` async-set `w_select_new_reg` + `12` preserved sync-only arbiter flops) with S6a's
`Axil.Crossbar.crossbarAsyncRst`. -/
theorem crossbarAsyncRstFn_eq_crossbarAsyncRst (st : CrossbarState.qtype.interp) :
    evalQFns crossbarAsyncRstFn st =
      (Axil.Crossbar.crossbarAsyncRst
        (var := QType.interp) (fn := QType.interpFn) (.var st)).interp := by
  rcases st with ⟨⟨_, _, _, _, ⟨_, _, arbW0, _, ⟨⟩⟩, ⟨_, _, arbW1, _, ⟨⟩⟩, ⟨⟩⟩,
    ⟨_, _, _, ⟨_, arbR0, _, ⟨⟩⟩, ⟨_, arbR1, _, ⟨⟩⟩, ⟨⟩⟩, ⟨⟩⟩
  rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdma
