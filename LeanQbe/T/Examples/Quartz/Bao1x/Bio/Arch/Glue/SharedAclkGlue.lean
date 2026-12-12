/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
meta import LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Prims
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PclkGlue
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.HostSyncGlue
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.FifoEventGlue
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.GpioGlue
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.DmaArbGlue
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PerCoreGlue
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.HclkGlue
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# Baochip-1x BIO Shared `aclk`-Domain Glue & S8 Flop-Budget Accounting
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.SharedAclkGlue`)

Composes all shared `aclk`-domain top-level glue blocks into a single module `qSharedAclkGlue`
(**`981` FF** = `893` local `bio_bdma` FF + `88` `scc_ff` FF) so the Wave 2 top-level composer
can instantiate:
- `4 × qPerCoreGlue` (`4 × 192 = 768` FF `aclk`)
- `qSharedAclkGlue` (`981` FF `aclk` = `592 HostAclkSync` + `48 DmaReqEventGlue` +
  `32 HostMemRdataMux` + `0 FifoHub` + `82 EventGlue` + `224 GpioGlue` + `3 DmaArbGlue`)
- `qPclkGlue` (`181` FF `pclk` = `176 HostReadbackSync` + `5 IrqGlue`)
- `qHclkGlue` (`0` FF `hclk`, pure combinational)
- `qCdcL2pBank` (`28 × 4 = 112` FF = `28 pclk` + `84 aclk`)

### Exact S8 Flip-Flop Accounting (`s8_exact_2042_flops`)
- `bio_bdma` local `aclk` FF: `768 + 893 = 1,661` FF
- `bio_bdma` local `pclk` FF: `181` FF (excluding `36` ungrouped `apb_ac2r`/`apb_acr`/`apb_asr`
  bits owned by workstream S5)
- `bio_bdma` local `hclk` FF: `0` FF
- S8 primitives: `88` (`3 × scc_ff`) + `112` (`28 × cdc_level_to_pulse`) = `200` FF
- **Grand total S8 FF budget:** `768 + 981 + 181 + 112 = 2,042` FF exact (`hasNoPadding = true`).

Provenance: mirrors `github.com/baochip/baochip-1x` @ `86d5293` (`tapeout-a1`, CERN-OHL-W-2.0).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.SharedAclkGlue

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Prims
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PclkGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.HostSyncGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.FifoEventGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.GpioGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.DmaArbGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PerCoreGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.HclkGlue

public section

/-! ## 1. Shared `aclk` State & I/O Struct Schemas (`981` FF = `893` local + `88` `scc_ff`) -/

-- State of `SharedAclkGlue` (`981` FF = `893` local `aclk` + `88` `scc_ff`).
quartz_struct! SharedAclkGlueState where
  hostSync  : HostAclkSyncState
  dmaReq    : DmaReqEventState
  hostRdata : HostMemRdataState
  event     : EventGlueState
  gpio      : GpioGlueState
  dmaArb    : DmaArbState

-- Input bundle of `SharedAclkGlue` (ports facing SFR bank, CDC bank, cores, FIFOs, pads).
quartz_struct! SharedAclkGlueIn where
  reset_n                    : BitVec 1
  cmatpg                     : BitVec 1
  -- Host SFR inputs (`pclk` domain, captured into `aclk`)
  hostSyncIn                 : HostAclkSyncIn
  -- DMA request inputs & event-map CSRs
  dmareq                     : BitVec 192
  cr_evmap                   : QVec (BitVec 32) 6
  -- `cdc_level_to_pulse` pulses (`aclk` side)
  push_sync                  : BitVec 4
  push_alias_sync            : BitVec 4
  pull_sync                  : BitVec 4
  pull_alias_sync            : BitVec 4
  host_event_set_valid       : BitVec 1
  host_event_clr_valid       : BitVec 1
  do_fifo_clr_aclk           : BitVec 1
  host_event_set_valid_alias : BitVec 4
  host_event_clr_valid_alias : BitVec 4
  -- Per-core signals (`4` cores)
  en_sync                    : BitVec 4
  penable                    : BitVec 4
  mach_regfifo_wr            : QVec (BitVec 4) 4
  mach_regfifo_rd            : QVec (BitVec 4) 4
  mach_regfifo_wdata         : QVec (BitVec 32) 4
  regfifo_level              : QVec (BitVec 4) 4
  event_set                  : QVec (BitVec 24) 4
  event_set_valid            : BitVec 4
  event_clr                  : QVec (BitVec 24) 4
  event_clr_valid            : BitVec 4
  -- GPIO pads, inversions, snap controls, and 4 cores' GPIO ops
  bio_gpio_pi                : BitVec 32
  out_invert                 : BitVec 32
  oe_invert                  : BitVec 32
  in_invert                  : BitVec 32
  sync_bypass                : BitVec 32
  snap_output_to_quantum     : BitVec 1
  snap_output_to_which       : BitVec 2
  snap_input_to_quantum      : BitVec 1
  snap_input_to_which        : BitVec 2
  gpio_set                   : QVec (BitVec 32) 4
  gpio_clr                   : QVec (BitVec 32) 4
  gpdir_set                  : QVec (BitVec 32) 4
  gpdir_clr                  : QVec (BitVec 32) 4
  gpio_set_valid             : BitVec 4
  gpio_clr_valid             : BitVec 4
  gpdir_set_valid            : BitVec 4
  gpdir_clr_valid            : BitVec 4
  -- Core memory & DMA arbiter inputs
  mem_valid                  : BitVec 4
  mem_ready                  : BitVec 4
  ext_addr                   : BitVec 4
  mem_instr                  : BitVec 4
  mem_addr                   : QVec (BitVec 32) 4
  mem_wdata                  : QVec (BitVec 32) 4
  mem_wstrb                  : QVec (BitVec 4) 4
  dma_ready                  : BitVec 1
  -- Per-core host IMEM readback signals
  host_mem_rd                : BitVec 4
  host_mem_rdata_capture     : QVec (BitVec 32) 4

-- Output bundle of `SharedAclkGlue` (drives FIFOs, cores, SFR status, pads, `prv_axil`).
quartz_struct! SharedAclkGlueOut where
  a_restart             : BitVec 4
  extclk_gpio_aclk      : QVec (BitVec 5) 4
  use_extclk_aclk       : BitVec 4
  fifo_reset            : BitVec 4
  sr_evstat             : QVec (BitVec 32) 6
  host_mem_rdata        : BitVec 32
  regfifo_wdata         : QVec (BitVec 32) 4
  regfifo_we            : BitVec 4
  regfifo_re            : BitVec 4
  aggregated_events     : BitVec 32
  bio_gpio_po           : BitVec 32
  bio_gpio_oe           : BitVec 32
  gpio_out              : BitVec 32
  gpio_dir              : BitVec 32
  gpio_in_sync1         : BitVec 32
  gpio_in_maybe_snapped : BitVec 32
  dma_owner             : BitVec 2
  dma_active            : BitVec 1
  adapter_mem_valid     : BitVec 1
  adapter_mem_instr     : BitVec 1
  adapter_mem_addr      : BitVec 32
  adapter_mem_wdata     : BitVec 32
  adapter_mem_wstrb     : BitVec 4

/-! ## 2. Modular `bindQFns` Kernel & `QSeqModule` (`981` FF, `aclk`) -/

/-- Tier-3 `QFns` kernel for `SharedAclkGlue` composing the 6 sequential + 1 comb sub-kernels. -/
@[expose] def sharedAclkGlueStepFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair SharedAclkGlueState.qtype SharedAclkGlueIn.qtype)
      (.pair SharedAclkGlueState.qtype SharedAclkGlueOut.qtype) :=
  (quartz|
    use fHostSync  := qHostAclkSync
    use fDmaReq    := qDmaReqEventGlue
    use fHostRdata := qHostMemRdataMux
    use fFifoHub   := qFifoHub.body
    use fEvent     := qEventGlue
    use fGpio      := qGpioGlue
    use fDmaArb    := qDmaArbGlue
    fn step_shared_aclk_glue (arg : .pair SharedAclkGlueState.qtype SharedAclkGlueIn.qtype) :
        .pair SharedAclkGlueState.qtype SharedAclkGlueOut.qtype :=
      let (st, inp) := arg
      let (hostNext, hs) := fHostSync((st.hostSync, inp.hostSyncIn))
      let dmaReqIn : DmaReqEventIn := { dmareq := inp.dmareq, cr_evmap := inp.cr_evmap }
      let (dmaReqNext, dmaReqOut) := fDmaReq((st.dmaReq, dmaReqIn))
      let rdMuxIn : HostMemRdataIn := {
        host_mem_rd := inp.host_mem_rd,
        host_mem_rdata_capture := inp.host_mem_rdata_capture
      }
      let (hostRdNext, hostRdOut) := fHostRdata((st.hostRdata, rdMuxIn))
      let fifoIn : FifoHubIn := {
        en_sync            := inp.en_sync,
        mach_regfifo_wr    := inp.mach_regfifo_wr,
        mach_regfifo_rd    := inp.mach_regfifo_rd,
        mach_regfifo_wdata := inp.mach_regfifo_wdata,
        push_sync          := inp.push_sync,
        push_alias_sync    := inp.push_alias_sync,
        pull_sync          := inp.pull_sync,
        pull_alias_sync    := inp.pull_alias_sync,
        fdin_sync          := hs.fdin_sync,
        fdin_alias_sync    := hs.fdin_alias_sync
      }
      let rFifo := fFifoHub(fifoIn)
      let evIn : EventGlueIn := {
        reset_n                    := inp.reset_n,
        regfifo_level              := inp.regfifo_level,
        host_fifo_event_level      := hs.host_fifo_event_level,
        host_fifo_event_eq_mask    := hs.host_fifo_event_eq_mask,
        host_fifo_event_lt_mask    := hs.host_fifo_event_lt_mask,
        host_fifo_event_gt_mask    := hs.host_fifo_event_gt_mask,
        host_event_set             := hs.host_event_set,
        host_event_set_valid       := inp.host_event_set_valid,
        host_event_set_alias       := hs.host_event_set_alias,
        host_event_set_valid_alias := inp.host_event_set_valid_alias,
        host_event_clr             := hs.host_event_clr,
        host_event_clr_valid       := inp.host_event_clr_valid,
        host_event_clr_alias       := hs.host_event_clr_alias,
        host_event_clr_valid_alias := inp.host_event_clr_valid_alias,
        dma_event_set              := dmaReqOut.dma_event_set,
        dma_event_set_valid        := dmaReqOut.dma_event_set_valid,
        event_set                  := inp.event_set,
        event_set_valid            := inp.event_set_valid,
        event_clr                  := inp.event_clr,
        event_clr_valid            := inp.event_clr_valid
      }
      let (evNext, evOut) := fEvent((st.event, evIn))
      let gpIn : GpioGlueIn := {
        reset_n                := inp.reset_n,
        bio_gpio_pi            := inp.bio_gpio_pi,
        out_invert             := inp.out_invert,
        oe_invert              := inp.oe_invert,
        in_invert              := inp.in_invert,
        sync_bypass            := inp.sync_bypass,
        snap_output_to_quantum := inp.snap_output_to_quantum,
        snap_output_to_which   := inp.snap_output_to_which,
        snap_input_to_quantum  := inp.snap_input_to_quantum,
        snap_input_to_which    := inp.snap_input_to_which,
        penable                := inp.penable,
        gpio_set               := inp.gpio_set,
        gpio_clr               := inp.gpio_clr,
        gpdir_set              := inp.gpdir_set,
        gpdir_clr              := inp.gpdir_clr,
        gpio_set_valid         := inp.gpio_set_valid,
        gpio_clr_valid         := inp.gpio_clr_valid,
        gpdir_set_valid        := inp.gpdir_set_valid,
        gpdir_clr_valid        := inp.gpdir_clr_valid
      }
      let (gpNext, gpOut) := fGpio((st.gpio, gpIn))
      let arbIn : DmaArbIn := {
        reset_n   := inp.reset_n,
        mem_valid := inp.mem_valid,
        mem_ready := inp.mem_ready,
        ext_addr  := inp.ext_addr,
        mem_instr := inp.mem_instr,
        mem_addr  := inp.mem_addr,
        mem_wdata := inp.mem_wdata,
        mem_wstrb := inp.mem_wstrb,
        dma_ready := inp.dma_ready
      }
      let (arbNext, arbOut) := fDmaArb((st.dmaArb, arbIn))
      let fifoRst := $(qFifoResetVec (quartz| inp.reset_n) (quartz| inp.cmatpg)
        (quartz| inp.do_fifo_clr_aclk) (quartz| hs.fifo_to_reset_aclk) (quartz| hs.a_restart))
      let st' : SharedAclkGlueState := {
        hostSync  := hostNext,
        dmaReq    := dmaReqNext,
        hostRdata := hostRdNext,
        event     := evNext,
        gpio      := gpNext,
        dmaArb    := arbNext
      }
      let out : SharedAclkGlueOut := {
        a_restart             := hs.a_restart,
        extclk_gpio_aclk      := hs.extclk_gpio_aclk,
        use_extclk_aclk       := hs.use_extclk_aclk,
        fifo_reset            := fifoRst,
        sr_evstat             := dmaReqOut.sr_evstat,
        host_mem_rdata        := hostRdOut.host_mem_rdata,
        regfifo_wdata         := rFifo.regfifo_wdata,
        regfifo_we            := rFifo.regfifo_we,
        regfifo_re            := rFifo.regfifo_re,
        aggregated_events     := evOut.aggregated_events,
        bio_gpio_po           := gpOut.bio_gpio_po,
        bio_gpio_oe           := gpOut.bio_gpio_oe,
        gpio_out              := gpOut.gpio_out,
        gpio_dir              := gpOut.gpio_dir,
        gpio_in_sync1         := gpOut.gpio_in_sync1,
        gpio_in_maybe_snapped := gpOut.gpio_in_maybe_snapped,
        dma_owner             := arbOut.dma_owner,
        dma_active            := arbOut.dma_active,
        adapter_mem_valid     := arbOut.adapter_mem_valid,
        adapter_mem_instr     := arbOut.adapter_mem_instr,
        adapter_mem_addr      := arbOut.adapter_mem_addr,
        adapter_mem_wdata     := arbOut.adapter_mem_wdata,
        adapter_mem_wstrb     := arbOut.adapter_mem_wstrb
      }
      (st', out))

/-- `QSeqModule` for `SharedAclkGlue` (`981` FF = `893` local + `88` `scc_ff`, `aclk`). -/
@[expose] def qSharedAclkGlue :
    QSeqModule SharedAclkGlueIn.qtype SharedAclkGlueState.qtype SharedAclkGlueOut.qtype :=
  mkSeq "bio_shared_aclk_glue" (fun {var fn} => sharedAclkGlueStepFn var fn)

/-! ## 3. Exact `2,042`-FF S8 State-Size & Well-Formedness Theorems (`<= std3`) -/

/-- Exact S8 flip-flop budget verification matching `ff_inventory.txt` bit-for-bit:
`4 × 192` (`PerCoreGlue`) + `981` (`SharedAclkGlue`: `893` local + `88` `scc_ff`) +
`181` (`PclkGlue`) + `0` (`HclkGlue`) + `112` (`28 × cdc_level_to_pulse`) = **`2,042` FF**. -/
theorem s8_exact_2042_flops :
    SharedAclkGlueState.qtype.size = 981 ∧ SharedAclkGlueState.qtype.hasNoPadding = true ∧
    4 * PerCoreGlueState.qtype.size = 768 ∧
    PclkGlueState.qtype.size = 181 ∧
    CdcL2pBankState.qtype.size = 112 ∧
    4 * PerCoreGlueState.qtype.size + SharedAclkGlueState.qtype.size +
      PclkGlueState.qtype.size + CdcL2pBankState.qtype.size = 2042 := by
  decide

theorem sharedAclkGlueStepFn_wf : QFns.Wf sharedAclkGlueStepFn := by
  intro var1 var2 fn1 fn2
  dsimp only [sharedAclkGlueStepFn]
  refine FastWf.QFnsRel.bindClosed7
    qHostAclkSync_wf.1 qDmaReqEventGlue_wf.1 qHostMemRdataMux_wf.1
    qFifoHub_wf qEventGlue_wf.1 qGpioGlue_wf.1 qDmaArbGlue_wf.1
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
  fast_quartz_wf

theorem qSharedAclkGlue_wf : qSharedAclkGlue.Wf :=
  ⟨sharedAclkGlueStepFn_wf, QSeqModule.wf_bads_nil⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.SharedAclkGlue
