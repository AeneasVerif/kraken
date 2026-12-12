/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBank
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBankProofs
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBankTheorems
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.DmaArbGlue
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Adapter
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Register
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Crossbar
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Cdc
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Filter

/-!
# Baochip-1x BIO Layer L4: End-to-End BDMA Security & Address-Filter Isolation
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.BdmaIsolation`)

Composes the verified `<= std3` Quartz subsystem models along the complete Baochip-1x BIO BDMA
datapath (`bio_bdma.sv:1076-1480`):
- `qBioMainSfrBank` (`1,622` FF, `pclk`, S5): supplies `sfr_config[7]` (`disable_filter_mem`),
  `sfr_config[6]` (`disable_filter_peri`), `sfr_config[9:8]` (`clocking_mode`),
  `sfr_filter_base_0..3`, `sfr_filter_bounds_0..3`, `sfr_mem_gutter`, `sfr_peri_gutter`.
- `qDmaArbGlue` (`3` FF, `aclk`, S8): 4-core fixed-priority DMA ownership FSM & adapter mux.
- `qPicoAxilAdapter` (`5` FF, `aclk`, S6a): `picorv32_axi_adapter` (`PIPELINE_AXI_MEM_READY = 1`).
- `qCrossbar` (`619` FF, `aclk`, S6a): 1×2 AXI4-Lite crossbar (`m0` = `peri_axil` `0x4000_0000/29`,
  `m1` = `mem_axil` `0x6000_0000/29`, out-of-window → `DECERR`).
- `mem_cdc` & `peri_cdc` (`2 × 330 = 660` FF, `aclk → hclk`, S6b): 2-clock `axil_cdc` crossings.
- `mem_filter` & `peri_filter` (`0` FF comb, S6b): 4-range 4 KiB-page `axil_filter` instances.

## Fabricated Silicon Quirks Explicitly Captured
1. **`bio_bdma.sv:1478` filter-disable wiring bug:** in fabricated silicon, `peri_filter` is wired
   to `disable_filter_mem` (`sfr_config[7]`), leaving `disable_filter_peri` (`sfr_config[6]`)
   completely unconnected. Changing `sfr_config[6]` has **zero effect** on `peri_filter`, while
   setting `sfr_config[7] = 1` disables **both** `mem_filter` and `peri_filter`.
2. **Top-page unmatchability (`0xFFFF_F000..0xFFFF_FFFF`):** because `axil_filter` saturates
   `bounds[k]` at `20'hFFFFF` and checks strict `<`, any BIO read or write targeting page `0xFFFFF`
   while `sfr_config[7] = 0` is unconditionally redirected to `gutter`, regardless of all 4 ranges.
3. **ECO #13 R-slice backpressure condition (`qAxilRegRdS`):** `picorv32_axi_adapter` drives
   `rready = mem_valid && (mem_wstrb == 0#4)`, holding `rready = 1` throughout every active native
   read transaction (discharging ECO #13 while any read response can arrive); `qCrossbar`'s
   all-trace 1:1 request-response credit conservation theorem applies whenever `s.rready = 1`.

All headlines depend solely on `propext`, `Classical.choice`, `Quot.sound` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.BdmaIsolation

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ApbSfr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBank
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBankProofs
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBankTheorems
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.DmaArbGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Adapter
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Register
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Crossbar
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarRd
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarWr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Cdc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CdcRd
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CdcWr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Filter

public section

/-! ## 1. Composed Silicon BDMA Subsystem State, Inputs, Outputs & Multi-Clock Step -/

/-- Combined state of the complete Baochip-1x BIO BDMA path (`2,909` FF across S5/S6a/S6b/S8):
`1,622` (`qBioMainSfrBank`) + `3` (`qDmaArbGlue`) + `5` (`qPicoAxilAdapter`) +
`619` (`qCrossbar`) + `330` (`mem_cdc`) + `330` (`peri_cdc`) + `0` (`mem_filter`/`peri_filter`). -/
structure BdmaSysState where
  sfr     : MainSfrState
  arb     : DmaArbState
  adapter : PicoAxilAdapterState
  xbar    : CrossbarState
  memCdc  : AxilCdcState
  periCdc : AxilCdcState

/-- Multi-clock input bundle for one step of the composed BIO BDMA subsystem. -/
structure BdmaSysIn where
  tick_pclk : BitVec 1
  tick_aclk : BitVec 1
  tick_hclk : BitVec 1
  reset_n   : BitVec 1
  sfrIn     : MainSfrIn
  mem_valid : BitVec 4
  mem_ready : BitVec 4
  ext_addr  : BitVec 4
  mem_instr : BitVec 4
  mem_addr  : QVec (BitVec 32) 4
  mem_wdata : QVec (BitVec 32) 4
  mem_wstrb : QVec (BitVec 4) 4
  axim_rsp  : AxilRsp
  peri_rsp  : AxilRsp

/-- Observable outputs of one step of the composed BIO BDMA subsystem. -/
structure BdmaSysOut where
  sfrOut        : MainSfrOut
  arbOut        : DmaArbOut
  adapterOut    : PicoAxilAdapterOut
  xbarOut       : CrossbarOut
  memCdcOut     : AxilCdcOut
  periCdcOut    : AxilCdcOut
  memFilterOut  : AxilFilterOut
  periFilterOut : AxilFilterOut
  axim          : AxilReq
  peri_axil     : AxilReq

/-- Exact `mem_filter` configuration wired from `MainSfrOut` (`bio_bdma.sv:1339-1342`):
uses `filterBase`, `filterBounds`, `memGutter`, and `disableFilterMem` (`sfr_config[7]`). -/
@[expose] def memFilterCfgOf (sfrOut : MainSfrOut) : AxilFilterCfg :=
  { base           := sfrOut.filterBase
  , length         := sfrOut.filterBounds
  , gutter         := sfrOut.memGutter
  , disable_filter := sfrOut.disableFilterMem }

/-- Exact `peri_filter` configuration wired from `MainSfrOut` (`bio_bdma.sv:1475-1478`):
faithfully mirrors the silicon wiring bug where `disable_filter` is driven by
`sfrOut.disableFilterMem` (`sfr_config[7]`), NOT `sfrOut.disableFilterPeri` (`sfr_config[6]`). -/
@[expose] def periFilterCfgOf (sfrOut : MainSfrOut) : AxilFilterCfg :=
  { base           := sfrOut.filterBase
  , length         := sfrOut.filterBounds
  , gutter         := sfrOut.periGutter
  , disable_filter := sfrOut.disableFilterMem }

/-- Direct filter configuration projection from `MainSfrState` (for `mem_filter`). -/
@[expose] def memFilterCfgOfState (st : MainSfrState) : AxilFilterCfg :=
  { base           := st.dmaFilter.filterBase
  , length         := st.dmaFilter.filterBounds
  , gutter         := st.dmaFilter.memGutter
  , disable_filter := st.coreFifo.config.extractLsb' 7 1 }

/-- Direct filter configuration projection from `MainSfrState` (for `peri_filter`, silicon wiring:
`disable_filter := st.coreFifo.config[7]`). -/
@[expose] def periFilterCfgOfState (st : MainSfrState) : AxilFilterCfg :=
  { base           := st.dmaFilter.filterBase
  , length         := st.dmaFilter.filterBounds
  , gutter         := st.dmaFilter.periGutter
  , disable_filter := st.coreFifo.config.extractLsb' 7 1 }

private theorem qvec4_eta_bdma {α : Type} (d : α) (v : QVec α 4) :
    QVec.cons (v.getD d 0) (QVec.cons (v.getD d 1)
      (QVec.cons (v.getD d 2) (QVec.cons (v.getD d 3) QVec.nil))) = v := by
  cases v with
  | cons a0 t1 => cases t1 with
    | cons a1 t2 => cases t2 with
      | cons a2 t3 => cases t3 with
        | cons a3 t4 => cases t4 with | nil => rfl

/-- `qBioMainSfrBank`'s filter-related Moore outputs match `MainSfrState` identically on every
cycle, regardless of `sfrIn`. -/
theorem mainSfrOut_filter_fields (st : MainSfrState) (inp : MainSfrIn) :
    let out := MainSfrOut.ofQ (qBioMainSfrBank.stepFn st.toQ inp.toQ).2
    memFilterCfgOf out = memFilterCfgOfState st ∧
    periFilterCfgOf out = periFilterCfgOfState st ∧
    out.disableFilterMem = st.coreFifo.config.extractLsb' 7 1 ∧
    out.disableFilterPeri = st.coreFifo.config.extractLsb' 6 1 ∧
    out.clockingMode = st.coreFifo.config.extractLsb' 8 2 := by
  dsimp only
  rw [qBioMainSfrBank_stepFn_eq, MainSfrOut.ofQ_toQ]
  dsimp only [pureMainSfrStep, pureMainCoreFifoStep, pureMainDmaFilterStep,
    memFilterCfgOf, periFilterCfgOf, memFilterCfgOfState, periFilterCfgOfState]
  rw [qvec4_eta_bdma 0#20 st.dmaFilter.filterBase,
      qvec4_eta_bdma 0#20 st.dmaFilter.filterBounds]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Helper: `qPicoAxilAdapter`'s AXI4-Lite request outputs depend only on `(st, inp.mem)` and are
independent of the slave response inputs (`awready`/`wready`/`bvalid`/`arready`/`rvalid`/`rdata`)
and `resetn`. -/
theorem adapterOut_axi_indep_of_rsp (st : PicoAxilAdapterState) (i1 i2 : PicoAxilAdapterIn)
    (hMem : i1.mem = i2.mem) :
    (PicoAxilAdapterOut.ofQ (qPicoAxilAdapter.stepFn st.toQ i1.toQ).2).axi =
    (PicoAxilAdapterOut.ofQ (qPicoAxilAdapter.stepFn st.toQ i2.toQ).2).axi := by
  have h1 := congrArg Prod.snd (qPicoAxilAdapter_step_eq st i1)
  have h2 := congrArg Prod.snd (qPicoAxilAdapter_step_eq st i2)
  dsimp only at h1 h2
  rw [h1, h2]
  simp only [adapterStepSpec, hMem]

/-- Helper: `(stepCdc st inp).2` equals the pure Moore output `cdcOut st`. -/
theorem stepCdc_out_eq_moore (st : AxilCdcState) (inp : AxilCdcIn) :
    (stepCdc st inp).2 = cdcOut st := by
  rw [stepCdc_split, stepCdcWr_spec, stepCdcRd_spec]
  rfl

/-- Exact multi-clock step of the composed Baochip-1x BIO BDMA subsystem (`bio_bdma.sv:1076-1480`).
Every block is stepped through its verified `QSeqModule` / `QCombModule` definition:
`qBioMainSfrBank`, `qDmaArbGlue`, `qPicoAxilAdapter`, `qCrossbar`, `qAxilCdc` (`mem_cdc` &
`peri_cdc`), and `qAxilFilter` (`mem_filter` & `peri_filter`). -/
@[expose] def stepBdmaSys (st : BdmaSysState) (inp : BdmaSysIn) :
    BdmaSysState × BdmaSysOut :=
  let sfrInEff : MainSfrIn := { inp.sfrIn with resetn := inp.reset_n }
  let sfrRes := qBioMainSfrBank.stepFn st.sfr.toQ sfrInEff.toQ
  let sfrOut := MainSfrOut.ofQ sfrRes.2
  let sfrNext :=
    if inp.tick_pclk = 1#1 ∨ inp.reset_n = 0#1 then MainSfrState.ofQ sfrRes.1 else st.sfr
  let arbIn : DmaArbIn :=
    { reset_n   := inp.reset_n
    , mem_valid := inp.mem_valid
    , mem_ready := inp.mem_ready
    , ext_addr  := inp.ext_addr
    , mem_instr := inp.mem_instr
    , mem_addr  := inp.mem_addr
    , mem_wdata := inp.mem_wdata
    , mem_wstrb := inp.mem_wstrb
    , dma_ready := st.adapter.mem_ready_reg }
  let arbRes := qDmaArbGlue.stepFn st.arb.toQ arbIn.toQ
  let arbOut := DmaArbOut.ofQ arbRes.2
  let arbNext := if inp.tick_aclk = 1#1 then DmaArbState.ofQ arbRes.1 else st.arb
  let memReq : PicoMemReq :=
    { mem_valid := arbOut.adapter_mem_valid
    , mem_instr := arbOut.adapter_mem_instr
    , mem_addr  := arbOut.adapter_mem_addr
    , mem_wdata := arbOut.adapter_mem_wdata
    , mem_wstrb := arbOut.adapter_mem_wstrb }
  let adapterProbeIn : PicoAxilAdapterIn :=
    { resetn := inp.reset_n, mem_axi_awready := 0#1, mem_axi_wready := 0#1,
      mem_axi_bvalid := 0#1, mem_axi_arready := 0#1, mem_axi_rvalid := 0#1,
      mem_axi_rdata := 0#32, mem := memReq }
  let adapterAxiReq :=
    (PicoAxilAdapterOut.ofQ (qPicoAxilAdapter.stepFn st.adapter.toQ adapterProbeIn.toQ).2).axi
  let memCdcMoore := cdcOut st.memCdc
  let periCdcMoore := cdcOut st.periCdc
  let rstHi : BitVec 1 := BitVec.ofBool (inp.reset_n == 0#1)
  let xbarIn : CrossbarIn :=
    { rst := rstHi, s := adapterAxiReq, m0 := periCdcMoore.s, m1 := memCdcMoore.s }
  let xbarRes := qCrossbar.stepFn st.xbar.toQ xbarIn.toQ
  let xbarOut := CrossbarOut.ofQ xbarRes.2
  let xbarNext :=
    if inp.tick_aclk = 1#1 ∨ inp.reset_n = 0#1 then CrossbarState.ofQ xbarRes.1 else st.xbar
  let adapterIn : PicoAxilAdapterIn :=
    { resetn          := inp.reset_n
    , mem_axi_awready := xbarOut.s.awready
    , mem_axi_wready  := xbarOut.s.wready
    , mem_axi_bvalid  := xbarOut.s.b.valid
    , mem_axi_arready := xbarOut.s.arready
    , mem_axi_rvalid  := xbarOut.s.r.valid
    , mem_axi_rdata   := xbarOut.s.r.data
    , mem             := memReq }
  let adapterRes := qPicoAxilAdapter.stepFn st.adapter.toQ adapterIn.toQ
  let adapterOut := PicoAxilAdapterOut.ofQ adapterRes.2
  let adapterNext :=
    if inp.tick_aclk = 1#1 then PicoAxilAdapterState.ofQ adapterRes.1 else st.adapter
  let memFilterIn : AxilFilterIn :=
    { s := memCdcMoore.m, m := inp.axim_rsp, cfg := memFilterCfgOf sfrOut }
  let memFilterOut := evalFilter memFilterIn
  let periFilterIn : AxilFilterIn :=
    { s := periCdcMoore.m, m := inp.peri_rsp, cfg := periFilterCfgOf sfrOut }
  let periFilterOut := evalFilter periFilterIn
  let memCdcIn : AxilCdcIn :=
    { ticks   := { tick_s_clk := inp.tick_aclk, tick_m_clk := inp.tick_hclk }
    , clkmode := sfrOut.clockingMode
    , s       := { s_rst := rstHi, s := xbarOut.m1 }
    , m       := { m_rst := rstHi, m := memFilterOut.s } }
  let memCdcRes := stepCdc st.memCdc memCdcIn
  let periCdcIn : AxilCdcIn :=
    { ticks   := { tick_s_clk := inp.tick_aclk, tick_m_clk := inp.tick_hclk }
    , clkmode := sfrOut.clockingMode
    , s       := { s_rst := rstHi, s := xbarOut.m0 }
    , m       := { m_rst := rstHi, m := periFilterOut.s } }
  let periCdcRes := stepCdc st.periCdc periCdcIn
  ({ sfr := sfrNext, arb := arbNext, adapter := adapterNext,
     xbar := xbarNext, memCdc := memCdcRes.1, periCdc := periCdcRes.1 },
   { sfrOut := sfrOut, arbOut := arbOut, adapterOut := adapterOut, xbarOut := xbarOut,
     memCdcOut := memCdcRes.2, periCdcOut := periCdcRes.2,
     memFilterOut := memFilterOut, periFilterOut := periFilterOut,
     axim := memFilterOut.m, peri_axil := periFilterOut.m })

/-- Multi-cycle state evolution of the composed BIO BDMA subsystem. -/
@[expose] def bdmaSysStateAt (s0 : BdmaSysState) (tr : Nat → BdmaSysIn) : Nat → BdmaSysState
  | 0 => s0
  | n + 1 => (stepBdmaSys (bdmaSysStateAt s0 tr n) (tr n)).1

/-- Cycle-`t` outputs of the composed BIO BDMA subsystem. -/
@[expose] def bdmaSysOutAt (s0 : BdmaSysState) (tr : Nat → BdmaSysIn) (t : Nat) : BdmaSysOut :=
  (stepBdmaSys (bdmaSysStateAt s0 tr t) (tr t)).2

/-- Exact BDMA subsystem flop-budget accounting (`2,909` FF across S5 + S6a + S6b + S8) and
well-formedness certificates for every composed Quartz module. -/
theorem bdma_subsystem_wf_and_flops :
    MainSfrState.qtype.size + DmaArbState.qtype.size + PicoAxilAdapterState.qtype.size +
      CrossbarState.qtype.size + AxilCdcState.qtype.size + AxilCdcState.qtype.size +
      AxilFilterState.size + AxilFilterState.size = 2909 ∧
    qBioMainSfrBank.Wf ∧ qDmaArbGlue.Wf ∧ qPicoAxilAdapter.Wf ∧
    qCrossbar.Wf ∧ qAxilCdc.Wf ∧ qAxilFilter.Wf :=
  ⟨by decide, qBioMainSfrBank_wf, qDmaArbGlue_wf, qPicoAxilAdapter_wf,
   qCrossbar_wf, qAxilCdc_wf, qAxilFilter_wf⟩

/-- Direct filter-output projection for `stepBdmaSys`: eliminates `qBioMainSfrBank.stepFn` in favor
of the pure state projections `memFilterCfgOfState` and `periFilterCfgOfState`. -/
theorem stepBdmaSys_filter_outs (st : BdmaSysState) (inp : BdmaSysIn) :
    let out := (stepBdmaSys st inp).2
    out.memFilterOut =
      evalFilter { s := (cdcOut st.memCdc).m, m := inp.axim_rsp,
                   cfg := memFilterCfgOfState st.sfr } ∧
    out.periFilterOut =
      evalFilter { s := (cdcOut st.periCdc).m, m := inp.peri_rsp,
                   cfg := periFilterCfgOfState st.sfr } ∧
    out.axim =
      (evalFilter { s := (cdcOut st.memCdc).m, m := inp.axim_rsp,
                    cfg := memFilterCfgOfState st.sfr }).m ∧
    out.peri_axil =
      (evalFilter { s := (cdcOut st.periCdc).m, m := inp.peri_rsp,
                    cfg := periFilterCfgOfState st.sfr }).m := by
  have hs := mainSfrOut_filter_fields st.sfr { inp.sfrIn with resetn := inp.reset_n }
  dsimp only [stepBdmaSys]
  rw [hs.1, hs.2.1]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## 2. End-to-End BDMA Protected-Region Exclusion & Crossbar Window Isolation (`<= std3`) -/

/-- **End-to-End BDMA Protected-Region Exclusion (`<= std3`):**
Over ANY multi-cycle execution trace `tr : Nat → BdmaSysIn` of the full composed BDMA path
(`DmaArbGlue → PicoAxilAdapter → Crossbar → mem_cdc/peri_cdc → mem_filter/peri_filter` configured
by `qBioMainSfrBank`), with arbitrary core requests across all 4 cores and arbitrary multi-clock
(`pclk`/`aclk`/`hclk`) interleavings:
At EVERY cycle `t` where `sfr_config[7] = 0#1` (`disable_filter_mem = 0`):
1. Every address presented on external `axim` (both `aw.addr` and `ar.addr`) lies either inside one
   of the 4 SFR-programmed ranges `[filterBase[k], min(filterBase[k] + filterBounds[k], 0xFFFFF))`
   or equals `mem_gutter`.
2. Every address presented on external `peri_axil` (`peri_cdc_axil`, feeding `peri_axi2ahb`) lies
   either inside one of the 4 SFR-programmed ranges or equals `peri_gutter`.
3. Consequently, for ANY protected address set `Protected : BitVec 32 → Prop` disjoint from all 4
   SFR-programmed ranges and excluding `mem_gutter` and `peri_gutter`, NO BIO-initiated read or
   write request can EVER present an address in `Protected` on EITHER `axim` OR `peri_axil`! -/
theorem bdma_end_to_end_protected_exclusion
    (s0 : BdmaSysState) (tr : Nat → BdmaSysIn)
    (Protected : BitVec 32 → Prop) (t : Nat)
    (hEn : (bdmaSysStateAt s0 tr t).sfr.coreFifo.config.extractLsb' 7 1 = 0#1)
    (hDisj : ∀ a, InAnyRange a (memFilterCfgOfState (bdmaSysStateAt s0 tr t).sfr) → ¬ Protected a)
    (hMemGutter : ¬ Protected (bdmaSysStateAt s0 tr t).sfr.dmaFilter.memGutter)
    (hPeriGutter : ¬ Protected (bdmaSysStateAt s0 tr t).sfr.dmaFilter.periGutter) :
    let st := bdmaSysStateAt s0 tr t
    let out := bdmaSysOutAt s0 tr t
    (InAnyRange out.axim.aw.addr (memFilterCfgOfState st.sfr) ∨
      out.axim.aw.addr = st.sfr.dmaFilter.memGutter) ∧
    (InAnyRange out.axim.ar.addr (memFilterCfgOfState st.sfr) ∨
      out.axim.ar.addr = st.sfr.dmaFilter.memGutter) ∧
    (InAnyRange out.peri_axil.aw.addr (periFilterCfgOfState st.sfr) ∨
      out.peri_axil.aw.addr = st.sfr.dmaFilter.periGutter) ∧
    (InAnyRange out.peri_axil.ar.addr (periFilterCfgOfState st.sfr) ∨
      out.peri_axil.ar.addr = st.sfr.dmaFilter.periGutter) ∧
    ¬ Protected out.axim.aw.addr ∧
    ¬ Protected out.axim.ar.addr ∧
    ¬ Protected out.peri_axil.aw.addr ∧
    ¬ Protected out.peri_axil.ar.addr := by
  dsimp only [bdmaSysOutAt]
  let st := bdmaSysStateAt s0 tr t
  have hF := stepBdmaSys_filter_outs st (tr t)
  let mIn : AxilFilterIn :=
    { s := (cdcOut st.memCdc).m, m := (tr t).axim_rsp, cfg := memFilterCfgOfState st.sfr }
  let pIn : AxilFilterIn :=
    { s := (cdcOut st.periCdc).m, m := (tr t).peri_rsp, cfg := periFilterCfgOfState st.sfr }
  have hmIso := evalFilter_trace_isolation (fun _ => mIn) 0 hEn
  have hpIso := evalFilter_trace_isolation (fun _ => pIn) 0 hEn
  have hmExcl := evalFilter_trace_excludes_protected (fun _ => mIn) Protected 0 hEn
    hDisj hMemGutter
  have hpExcl := evalFilter_trace_excludes_protected (fun _ => pIn) Protected 0 hEn
    hDisj hPeriGutter
  rw [hF.2.2.1, hF.2.2.2]
  exact ⟨hmIso.1, hmIso.2, hpIso.1, hpIso.2, hmExcl.1, hmExcl.2, hpExcl.1, hpExcl.2⟩

/-- **Crossbar Window Isolation & Out-of-Window `DECERR` on the Composed BDMA Path (`<= std3`):**
Composes `qCrossbar_bdma_isolation_trace` and `qCrossbar_unmapped_decerr_trace` on the `aclk`
crossbar input stream `xbarTr` driven by `stepBdmaSys` (starting from `s0.xbar = crossbarResetState`
with `tick_aclk = 1#1` on every cycle):
1. Whenever the adapter's AXI requests are AXI4-Lite-stable (`axilCrossbarAddrStable`), every valid
   request routed to `peri_cdc` (`m0`) lies strictly in `0x4000_0000/29` (`inPeriWindow`) and every
   valid request routed to `mem_cdc` (`m1`) lies strictly in `0x6000_0000/29` (`inMemWindow`).
2. Whenever every valid core address presented to the crossbar lies outside both windows
   (`inAnyWindow = false`) and `s.rready = 1#1`, NEITHER `peri_cdc` (`m0`) NOR `mem_cdc` (`m1`)
   ever receives a valid AR/AW/W beat, and every response returned to `prv_axil` carries
   `axilRespDecerr` (`2'b11`, with `rdata = 0#32` on reads). -/
theorem bdma_crossbar_window_and_decerr_trace
    (s0 : BdmaSysState) (tr : Nat → BdmaSysIn)
    (hXbar0 : s0.xbar = crossbarResetState)
    (hTickA : ∀ k, (tr k).tick_aclk = 1#1) :
    let xbarInAt (k : Nat) : CrossbarIn :=
      let st := bdmaSysStateAt s0 tr k
      let inp := tr k
      let arbIn : DmaArbIn :=
        { reset_n := inp.reset_n, mem_valid := inp.mem_valid, mem_ready := inp.mem_ready,
          ext_addr := inp.ext_addr, mem_instr := inp.mem_instr, mem_addr := inp.mem_addr,
          mem_wdata := inp.mem_wdata, mem_wstrb := inp.mem_wstrb,
          dma_ready := st.adapter.mem_ready_reg }
      let arbOut := DmaArbOut.ofQ (qDmaArbGlue.stepFn st.arb.toQ arbIn.toQ).2
      let memReq : PicoMemReq :=
        { mem_valid := arbOut.adapter_mem_valid, mem_instr := arbOut.adapter_mem_instr,
          mem_addr := arbOut.adapter_mem_addr, mem_wdata := arbOut.adapter_mem_wdata,
          mem_wstrb := arbOut.adapter_mem_wstrb }
      let probeIn : PicoAxilAdapterIn :=
        { resetn := inp.reset_n, mem_axi_awready := 0#1, mem_axi_wready := 0#1,
          mem_axi_bvalid := 0#1, mem_axi_arready := 0#1, mem_axi_rvalid := 0#1,
          mem_axi_rdata := 0#32, mem := memReq }
      { rst := BitVec.ofBool (inp.reset_n == 0#1)
      , s   := (PicoAxilAdapterOut.ofQ (qPicoAxilAdapter.stepFn st.adapter.toQ probeIn.toQ).2).axi
      , m0  := (cdcOut st.periCdc).s
      , m1  := (cdcOut st.memCdc).s }
    (axilCrossbarAddrStable crossbarResetState xbarInAt → ∀ t,
      let out := (bdmaSysOutAt s0 tr t).xbarOut
      (out.m0.ar.valid = 1#1 → inPeriWindow out.m0.ar.addr = true) ∧
      (out.m1.ar.valid = 1#1 → inMemWindow out.m1.ar.addr = true) ∧
      (out.m0.aw.valid = 1#1 → inPeriWindow out.m0.aw.addr = true) ∧
      (out.m1.aw.valid = 1#1 → inMemWindow out.m1.aw.addr = true)) ∧
    ((∀ k, (xbarInAt k).s.ar.valid = 1#1 → inAnyWindow (xbarInAt k).s.ar.addr = false) →
     (∀ k, (xbarInAt k).s.aw.valid = 1#1 → inAnyWindow (xbarInAt k).s.aw.addr = false) →
     (∀ k, (xbarInAt k).s.rready = 1#1) →
     ∀ t,
      let out := (bdmaSysOutAt s0 tr t).xbarOut
      out.m0.ar.valid = 0#1 ∧ out.m1.ar.valid = 0#1 ∧
      out.m0.aw.valid = 0#1 ∧ out.m0.w.valid = 0#1 ∧
      out.m1.aw.valid = 0#1 ∧ out.m1.w.valid = 0#1 ∧
      (out.s.b.valid = 1#1 → out.s.b.resp = axilRespDecerr) ∧
      (out.s.r.valid = 1#1 → out.s.r.resp = axilRespDecerr ∧ out.s.r.data = 0#32)) := by
  intro xbarInAt
  have hXbarSt : ∀ k, (bdmaSysStateAt s0 tr k).xbar.toQ =
      qCrossbar.stateAt crossbarResetState.toQ (fun i => (xbarInAt i).toQ) k := by
    intro k
    induction k with
    | zero =>
      simp only [bdmaSysStateAt, QSeqModule.stateAt, hXbar0]
    | succ m ih =>
      simp only [bdmaSysStateAt, QSeqModule.stateAt, stepBdmaSys, hTickA m, true_or, ↓reduceIte,
        CrossbarState.toQ_ofQ]
      rw [← ih]
  have hXbarOut : ∀ t, (bdmaSysOutAt s0 tr t).xbarOut =
      CrossbarOut.ofQ (qCrossbar.outAt crossbarResetState.toQ (fun i => (xbarInAt i).toQ) t) := by
    intro t
    simp only [bdmaSysOutAt, stepBdmaSys, QSeqModule.outAt]
    rw [← hXbarSt t]
  refine ⟨?_, ?_⟩
  · intro hStab t
    dsimp only
    rw [hXbarOut t]
    exact qCrossbar_bdma_isolation_trace xbarInAt hStab t
  · intro hUnmRd hUnmWr hRR t
    dsimp only
    rw [hXbarOut t]
    exact qCrossbar_unmapped_decerr_trace xbarInAt hUnmRd hUnmWr hRR t

/-! ## 3. Silicon Wiring Quirk (`bio_bdma.sv:1478`) & Unmatchable Top Page (`<= std3`) -/

/-- **Silicon Wiring Quirk Characterization (`bio_bdma.sv:1478`, `<= std3`):**
1. **Bit 6 (`sfr_config[6]`, `disable_filter_peri`) has ZERO effect on `peri_filter` (and
   `mem_filter`) outputs:** for ANY two BDMA states `st1`, `st2` that agree on all filter registers
   and `sfr_config[7]` (differing arbitrarily on `sfr_config[6]` — e.g. toggling bit 6 via APB
   writes to `sfr_config` @ `0x008`!), BOTH `mem_filter` and `peri_filter` produce **bit-identical**
   outputs.
2. **Bit 7 (`sfr_config[7]`, `disable_filter_mem`) disables BOTH `mem_filter` and `peri_filter`
   simultaneously:** whenever `sfr_config[7] = 1#1` (even when `sfr_config[6] = 0#1`!), BOTH
   `mem_filter` (`axim`) and `peri_filter` (`peri_axil`) bypass all 4 filter ranges and forward
   every read and write address unchanged! -/
theorem bdma_silicon_quirk_sfr_config_bit6_bit7
    (st1 st2 : BdmaSysState) (inp : BdmaSysIn)
    (hSameBase : st1.sfr.dmaFilter.filterBase = st2.sfr.dmaFilter.filterBase)
    (hSameBounds : st1.sfr.dmaFilter.filterBounds = st2.sfr.dmaFilter.filterBounds)
    (hSameMemG : st1.sfr.dmaFilter.memGutter = st2.sfr.dmaFilter.memGutter)
    (hSamePeriG : st1.sfr.dmaFilter.periGutter = st2.sfr.dmaFilter.periGutter)
    (hSameBit7 : st1.sfr.coreFifo.config.extractLsb' 7 1 = st2.sfr.coreFifo.config.extractLsb' 7 1)
    (hSameMemCdc : st1.memCdc = st2.memCdc)
    (hSamePeriCdc : st1.periCdc = st2.periCdc) :
    let o1 := (stepBdmaSys st1 inp).2
    let o2 := (stepBdmaSys st2 inp).2
    (o1.memFilterOut = o2.memFilterOut ∧ o1.periFilterOut = o2.periFilterOut) ∧
    (st1.sfr.coreFifo.config.extractLsb' 7 1 = 1#1 →
      o1.axim = (cdcOut st1.memCdc).m ∧ o1.peri_axil = (cdcOut st1.periCdc).m) := by
  have hF1 := stepBdmaSys_filter_outs st1 inp
  have hF2 := stepBdmaSys_filter_outs st2 inp
  have hmCfgEq : memFilterCfgOfState st1.sfr = memFilterCfgOfState st2.sfr := by
    simp only [memFilterCfgOfState, hSameBase, hSameBounds, hSameMemG, hSameBit7]
  have hpCfgEq : periFilterCfgOfState st1.sfr = periFilterCfgOfState st2.sfr := by
    simp only [periFilterCfgOfState, hSameBase, hSameBounds, hSamePeriG, hSameBit7]
  dsimp only
  rw [hF1.1, hF1.2.1, hF1.2.2.1, hF1.2.2.2, hF2.1, hF2.2.1]
  refine ⟨⟨by rw [hSameMemCdc, hmCfgEq], by rw [hSamePeriCdc, hpCfgEq]⟩, ?_⟩
  intro hDis7
  have hBypass : ∀ (fIn : AxilFilterIn), fIn.cfg.disable_filter = 1#1 →
      (evalFilter fIn).m = fIn.s := by
    intro fIn hD
    rw [evalFilter_spec]
    simp [filterAddr, filterAllowedBool, hD]
  exact ⟨hBypass _ hDis7, hBypass _ hDis7⟩

/-- **Unmatchable Top Page (`0xFFFF_F000..0xFFFF_FFFF`) Across Both BDMA Buses (`<= std3`):**
Whenever `sfr_config[7] = 0#1`, ANY BIO read or write targeting page `0xFFFFF` on `mem_cdc` or
`peri_cdc` is unconditionally redirected to `mem_gutter` / `peri_gutter`, regardless of ALL 4
programmed filter ranges `(filterBase, filterBounds)`. -/
theorem bdma_top_page_always_gutter (st : BdmaSysState) (inp : BdmaSysIn)
    (hEn : st.sfr.coreFifo.config.extractLsb' 7 1 = 0#1) :
    let out := (stepBdmaSys st inp).2
    (pageOf (cdcOut st.memCdc).m.aw.addr = 0xFFFFF#20 →
      out.axim.aw.addr = st.sfr.dmaFilter.memGutter) ∧
    (pageOf (cdcOut st.memCdc).m.ar.addr = 0xFFFFF#20 →
      out.axim.ar.addr = st.sfr.dmaFilter.memGutter) ∧
    (pageOf (cdcOut st.periCdc).m.aw.addr = 0xFFFFF#20 →
      out.peri_axil.aw.addr = st.sfr.dmaFilter.periGutter) ∧
    (pageOf (cdcOut st.periCdc).m.ar.addr = 0xFFFFF#20 →
      out.peri_axil.ar.addr = st.sfr.dmaFilter.periGutter) := by
  have hF := stepBdmaSys_filter_outs st inp
  let mIn : AxilFilterIn :=
    { s := (cdcOut st.memCdc).m, m := inp.axim_rsp, cfg := memFilterCfgOfState st.sfr }
  let pIn : AxilFilterIn :=
    { s := (cdcOut st.periCdc).m, m := inp.peri_rsp, cfg := periFilterCfgOfState st.sfr }
  dsimp only
  rw [hF.2.2.1, hF.2.2.2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hTop
    exact evalFilter_top_page_always_gutter mIn hEn hTop
  · intro hTop
    exact (evalFilter_disallowed_read mIn hEn
      (fun ⟨k, hk⟩ => inRange_top_page_unmatchable _ _ _ hTop hk)).1
  · intro hTop
    exact evalFilter_top_page_always_gutter pIn hEn hTop
  · intro hTop
    exact (evalFilter_disallowed_read pIn hEn
      (fun ⟨k, hk⟩ => inRange_top_page_unmatchable _ _ _ hTop hk)).1

/-! ## 4. Single-Owner DMA Mutual Exclusion & 1:1 Credit Conservation (`<= std3`) -/

private theorem qvec4_decomp {α : Type} (v : QVec α 4) :
    ∃ a0 a1 a2 a3, v = .cons a0 (.cons a1 (.cons a2 (.cons a3 .nil))) := by
  cases v with
  | cons a0 r1 => cases r1 with | cons a1 r2 => cases r2 with
    | cons a2 r3 => cases r3 with | cons a3 r4 => cases r4; exact ⟨a0, a1, a2, a3, rfl⟩

/-- **Single-Owner DMA Mutual Exclusion & Single-Read Adapter Transaction (`<= std3`):**
Composes `qDmaArbGlue` (`dmaArb_at_most_one_owner`, `dmaArb_hold_until_ready`, `dmaArb_adapter_mux`)
with `qPicoAxilAdapter` (`qPicoAxilAdapter_read_single_txn`):
1. In every state, at most one core `j` owns the external DMA path (`ownsDma st j = true`).
2. Starting from an idle adapter (`adapterIdleState`) with core `j` owning DMA (`ownsDma arb0 j`)
   and holding a native read (`mem_valid[j] = 1, mem_wstrb[j] = 0`) across cycles `0 .. tR`:
   - `qDmaArbGlue` holds ownership exclusively for core `j` across all cycles `0 .. tR` (while
     `dma_ready = 0`), multiplexing core `j`'s exact request to `qPicoAxilAdapter`.
   - `qPicoAxilAdapter` emits **exactly one** AXI4-Lite AR handshake (at `tAr`, carrying core `j`'s
     exact `mem_addr`), **zero** AW/W handshakes, holds **`rready = 1#1`** across cycles `0 .. tR`
     (discharging `qAxilRegRdS`'s ECO #13 backpressure hazard during the active read!), and asserts
     `dma_ready = 1#1` at cycle `tR + 1`.
   - On cycle `tR + 1` (with `dma_ready = 1#1`), `qDmaArbGlue` cleanly releases DMA ownership back
     to idle (`dma_active = 0#1, dma_owner = 0#2`). -/
theorem bdma_single_owner_read_txn
    (j : BitVec 2) (arb0 : DmaArbState) (req : PicoMemReq)
    (v0 v1 v2 v3 : BitVec 32)
    (arbInputs : Nat → DmaArbIn) (axiInputs : Nat → PicoAxilAdapterIn)
    (tAr tR : Nat)
    (hOwner0 : ownsDma arb0 j = true)
    (hValid : req.mem_valid = 1#1)
    (hRead : req.mem_wstrb = 0#4)
    (hLe : tAr ≤ tR)
    (hRstArb : ∀ k ≤ tR + 1, (arbInputs k).reset_n = 1#1)
    (hRstAxi : ∀ k ≤ tR, (axiInputs k).resetn = 1#1)
    (hAddrVec : ∀ k ≤ tR,
      (arbInputs k).mem_addr = .cons v0 (.cons v1 (.cons v2 (.cons v3 .nil))))
    (hReqMux : ∀ k ≤ tR, (axiInputs k).mem = req)
    (hReqAddr : req.mem_addr = (if j = 0#2 then v0 else if j = 1#2 then v1
                                else if j = 2#2 then v2 else v3))
    (hArBefore : ∀ k < tAr, (axiInputs k).mem_axi_arready = 0#1)
    (hArAt : (axiInputs tAr).mem_axi_arready = 1#1)
    (hRBefore : ∀ k < tR, (axiInputs k).mem_axi_rvalid = 0#1)
    (hRAt : (axiInputs tR).mem_axi_rvalid = 1#1)
    (hDmaReadyLink : ∀ k ≤ tR + 1,
      (arbInputs k).dma_ready =
        (PicoAxilAdapterOut.ofQ
          (qPicoAxilAdapter.outAt adapterIdleState.toQ
            (fun i => (axiInputs i).toQ) k)).mem.mem_ready) :
    let arbAt (k : Nat) := DmaArbState.ofQ
      (qDmaArbGlue.stateAt arb0.toQ (fun i => (arbInputs i).toQ) k)
    let arbOutAt (k : Nat) := DmaArbOut.ofQ
      (qDmaArbGlue.outAt arb0.toQ (fun i => (arbInputs i).toQ) k)
    let axiOutAt (k : Nat) := PicoAxilAdapterOut.ofQ
      (qPicoAxilAdapter.outAt adapterIdleState.toQ (fun i => (axiInputs i).toQ) k)
    (∀ k ≤ tR, ownsDma (arbAt k) j = true ∧
      (∀ j', ownsDma (arbAt k) j' = true → j' = j) ∧
      (arbOutAt k).adapter_mem_addr = req.mem_addr) ∧
    countBefore (fun k => (axiOutAt k).axi.ar.valid == 1#1 && (axiInputs k).mem_axi_arready == 1#1)
      (tR + 1) = 1 ∧
    countBefore (fun k => (axiOutAt k).axi.aw.valid == 1#1 && (axiInputs k).mem_axi_awready == 1#1)
      (tR + 1) = 0 ∧
    countBefore (fun k => (axiOutAt k).axi.w.valid == 1#1 && (axiInputs k).mem_axi_wready == 1#1)
      (tR + 1) = 0 ∧
    (axiOutAt tAr).axi.ar.addr = req.mem_addr ∧
    (∀ k ≤ tR, (axiOutAt k).axi.rready = 1#1) ∧
    (axiOutAt (tR + 1)).mem.mem_ready = 1#1 ∧
    (arbAt (tR + 2)).dma_active = 0#1 ∧
    (arbAt (tR + 2)).dma_owner = 0#2 := by
  intro arbAt arbOutAt axiOutAt
  have hReadTxn := qPicoAxilAdapter_read_single_txn req axiInputs tAr tR
    hValid hRead hLe hRstAxi hReqMux hArBefore hArAt hRBefore hRAt
  have hReady0 : ∀ k ≤ tR, (axiOutAt k).mem.mem_ready = 0#1 := hReadTxn.2.2.2.2.2.2.2.2.1
  have hReady1 : (axiOutAt (tR + 1)).mem.mem_ready = 1#1 := hReadTxn.2.2.2.2.2.2.2.2.2.2
  have hArbHold : ∀ k ≤ tR + 1, arbAt k = arb0 := by
    intro k hk
    induction k with
    | zero =>
      dsimp only [arbAt, QSeqModule.stateAt]
      exact DmaArbState.ofQ_toQ arb0
    | succ m ih =>
      have hmLe : m ≤ tR := Nat.le_of_lt_succ hk
      have ih' := ih (Nat.le_succ_of_le hmLe)
      have hAct0 : arb0.dma_active = 1#1 := by
        simp only [ownsDma, Bool.and_eq_true, beq_iff_eq] at hOwner0
        exact hOwner0.1
      have hDr0 : (arbInputs m).dma_ready = 0#1 := by
        rw [hDmaReadyLink m (Nat.le_succ_of_le hmLe)]
        exact hReady0 m hmLe
      have hStep := (dmaArb_hold_until_ready arb0 (arbInputs m)
        (hRstArb m (Nat.le_succ_of_le hmLe)) hAct0).1 hDr0
      have hToQ : qDmaArbGlue.stateAt arb0.toQ (fun i => (arbInputs i).toQ) m = arb0.toQ :=
        (DmaArbState.toQ_ofQ _).symm.trans (congrArg DmaArbState.toQ ih')
      change DmaArbState.ofQ (qDmaArbGlue.stepFn _ _).1 = arb0
      rw [hToQ]
      cases hN : DmaArbState.ofQ (qDmaArbGlue.stepFn arb0.toQ (arbInputs m).toQ).1 with
      | mk own act =>
        cases arb0 with | mk own0 act0 =>
        simp only [hN] at hStep
        simp only at hAct0
        rcases hStep with ⟨rfl, rfl⟩
        subst hAct0; rfl
  have hArbRel : (arbAt (tR + 2)).dma_active = 0#1 ∧ (arbAt (tR + 2)).dma_owner = 0#2 := by
    have hAt1 := hArbHold (tR + 1) (Nat.le_refl _)
    have hAct0 : arb0.dma_active = 1#1 := by
      simp only [ownsDma, Bool.and_eq_true, beq_iff_eq] at hOwner0
      exact hOwner0.1
    have hDr1 : (arbInputs (tR + 1)).dma_ready = 1#1 := by
      rw [hDmaReadyLink (tR + 1) (Nat.le_refl _)]
      exact hReady1
    have hStep := (dmaArb_hold_until_ready arb0 (arbInputs (tR + 1))
      (hRstArb (tR + 1) (Nat.le_refl _)) hAct0).2 hDr1
    have hToQ : qDmaArbGlue.stateAt arb0.toQ (fun i => (arbInputs i).toQ) (tR + 1) = arb0.toQ :=
      (DmaArbState.toQ_ofQ _).symm.trans (congrArg DmaArbState.toQ hAt1)
    change (DmaArbState.ofQ (qDmaArbGlue.stepFn _ _).1).dma_active = 0#1 ∧
           (DmaArbState.ofQ (qDmaArbGlue.stepFn _ _).1).dma_owner = 0#2
    rw [hToQ]
    exact hStep
  have hRReadyAll : ∀ k ≤ tR, (axiOutAt k).axi.rready = 1#1 := by
    intro k hk
    have hStep := congrArg Prod.snd (qPicoAxilAdapter_step_eq
      (PicoAxilAdapterState.ofQ (qPicoAxilAdapter.stateAt adapterIdleState.toQ
        (fun i => (axiInputs i).toQ) k)) (axiInputs k))
    dsimp only at hStep
    rw [PicoAxilAdapterState.toQ_ofQ] at hStep
    change (PicoAxilAdapterOut.ofQ (qPicoAxilAdapter.stepFn _ _).2).axi.rready = 1#1
    rw [hStep]
    simp [adapterStepSpec, hReqMux k hk, hValid, hRead]
  refine ⟨?_, hReadTxn.1, hReadTxn.2.1, hReadTxn.2.2.1, hReadTxn.2.2.2.2.1,
          hRReadyAll, hReady1, hArbRel.1, hArbRel.2⟩
  intro k hk
  have hEq0 := hArbHold k (Nat.le_succ_of_le hk)
  refine ⟨by rw [hEq0]; exact hOwner0,
          fun j' hj' => dmaArb_at_most_one_owner _ j' j hj' (by rw [hEq0]; exact hOwner0), ?_⟩
  have hToQ : qDmaArbGlue.stateAt arb0.toQ (fun i => (arbInputs i).toQ) k = arb0.toQ :=
    (DmaArbState.toQ_ofQ _).symm.trans (congrArg DmaArbState.toQ hEq0)
  obtain ⟨w0, w1, w2, w3, hmw⟩ := qvec4_decomp (arbInputs k).mem_wdata
  obtain ⟨s0, s1, s2, s3, hms⟩ := qvec4_decomp (arbInputs k).mem_wstrb
  have hMux := (dmaArb_adapter_mux arb0 (arbInputs k)).2
    v0 v1 v2 v3 w0 w1 w2 w3 s0 s1 s2 s3 (hAddrVec k hk) hmw hms
  change (DmaArbOut.ofQ (qDmaArbGlue.stepFn _ _).2).adapter_mem_addr = req.mem_addr
  rw [hToQ, hReqAddr]
  have hjCases : j = 0#2 ∨ j = 1#2 ∨ j = 2#2 ∨ j = 3#2 :=
    (by decide : ∀ x : BitVec 2, x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2) j
  rcases hjCases with rfl | rfl | rfl | rfl
  · exact (hMux.1 hOwner0).2.2.1
  · exact (hMux.2.1 hOwner0).2.2.1
  · exact (hMux.2.2.1 hOwner0).2.2.1
  · exact (hMux.2.2.2 hOwner0).2.2.1

/-- **Single-Owner DMA Mutual Exclusion & Single-Write Adapter Transaction (`<= std3`):**
Composes `qDmaArbGlue` with `qPicoAxilAdapter_write_single_txn`: while core `j` holds DMA ownership
and issues a native write (`mem_valid = 1, mem_wstrb ≠ 0`), ownership is held exclusively through
cycles `0 .. tB`, `qPicoAxilAdapter` emits **exactly one** AW handshake and **exactly one** W
handshake (zero AR handshakes) with `bready = 1#1`, asserts `dma_ready = 1#1` at cycle `tB + 1`,
and `qDmaArbGlue` releases ownership on cycle `tB + 2`. -/
theorem bdma_single_owner_write_txn
    (j : BitVec 2) (arb0 : DmaArbState) (req : PicoMemReq)
    (arbInputs : Nat → DmaArbIn) (axiInputs : Nat → PicoAxilAdapterIn)
    (tAw tW tB : Nat)
    (hOwner0 : ownsDma arb0 j = true)
    (hValid : req.mem_valid = 1#1)
    (hWrite : req.mem_wstrb ≠ 0#4)
    (hAwLe : tAw ≤ tB) (hWLe : tW ≤ tB)
    (hRstArb : ∀ k ≤ tB + 1, (arbInputs k).reset_n = 1#1)
    (hRstAxi : ∀ k ≤ tB, (axiInputs k).resetn = 1#1)
    (hReqMux : ∀ k ≤ tB, (axiInputs k).mem = req)
    (hAwBefore : ∀ k < tAw, (axiInputs k).mem_axi_awready = 0#1)
    (hAwAt : (axiInputs tAw).mem_axi_awready = 1#1)
    (hWBefore : ∀ k < tW, (axiInputs k).mem_axi_wready = 0#1)
    (hWAt : (axiInputs tW).mem_axi_wready = 1#1)
    (hBBefore : ∀ k < tB, (axiInputs k).mem_axi_bvalid = 0#1)
    (hBAt : (axiInputs tB).mem_axi_bvalid = 1#1)
    (hDmaReadyLink : ∀ k ≤ tB + 1,
      (arbInputs k).dma_ready =
        (PicoAxilAdapterOut.ofQ
          (qPicoAxilAdapter.outAt adapterIdleState.toQ
            (fun i => (axiInputs i).toQ) k)).mem.mem_ready) :
    let arbAt (k : Nat) := DmaArbState.ofQ
      (qDmaArbGlue.stateAt arb0.toQ (fun i => (arbInputs i).toQ) k)
    let axiOutAt (k : Nat) := PicoAxilAdapterOut.ofQ
      (qPicoAxilAdapter.outAt adapterIdleState.toQ (fun i => (axiInputs i).toQ) k)
    (∀ k ≤ tB, ownsDma (arbAt k) j = true ∧
      ∀ j', ownsDma (arbAt k) j' = true → j' = j) ∧
    countBefore (fun k => (axiOutAt k).axi.aw.valid == 1#1 && (axiInputs k).mem_axi_awready == 1#1)
      (tB + 1) = 1 ∧
    countBefore (fun k => (axiOutAt k).axi.w.valid == 1#1 && (axiInputs k).mem_axi_wready == 1#1)
      (tB + 1) = 1 ∧
    countBefore (fun k => (axiOutAt k).axi.ar.valid == 1#1 && (axiInputs k).mem_axi_arready == 1#1)
      (tB + 1) = 0 ∧
    (axiOutAt tAw).axi.aw.addr = req.mem_addr ∧
    (axiOutAt tW).axi.w.data = req.mem_wdata ∧
    (axiOutAt tW).axi.w.strb = req.mem_wstrb ∧
    (axiOutAt (tB + 1)).mem.mem_ready = 1#1 ∧
    (arbAt (tB + 2)).dma_active = 0#1 ∧
    (arbAt (tB + 2)).dma_owner = 0#2 := by
  intro arbAt axiOutAt
  have hWrTxn := qPicoAxilAdapter_write_single_txn req axiInputs tAw tW tB
    hValid hWrite hAwLe hWLe hRstAxi hReqMux hAwBefore hAwAt hWBefore hWAt hBBefore hBAt
  have hReady0 : ∀ k ≤ tB, (axiOutAt k).mem.mem_ready = 0#1 := hWrTxn.2.2.2.2.2.2.2.2.2.2.1
  have hReady1 : (axiOutAt (tB + 1)).mem.mem_ready = 1#1 := hWrTxn.2.2.2.2.2.2.2.2.2.2.2.2
  have hArbHold : ∀ k ≤ tB + 1, arbAt k = arb0 := by
    intro k hk
    induction k with
    | zero =>
      dsimp only [arbAt, QSeqModule.stateAt]
      exact DmaArbState.ofQ_toQ arb0
    | succ m ih =>
      have hmLe : m ≤ tB := Nat.le_of_lt_succ hk
      have ih' := ih (Nat.le_succ_of_le hmLe)
      have hAct0 : arb0.dma_active = 1#1 := by
        simp only [ownsDma, Bool.and_eq_true, beq_iff_eq] at hOwner0
        exact hOwner0.1
      have hDr0 : (arbInputs m).dma_ready = 0#1 := by
        rw [hDmaReadyLink m (Nat.le_succ_of_le hmLe)]
        exact hReady0 m hmLe
      have hStep := (dmaArb_hold_until_ready arb0 (arbInputs m)
        (hRstArb m (Nat.le_succ_of_le hmLe)) hAct0).1 hDr0
      have hToQ : qDmaArbGlue.stateAt arb0.toQ (fun i => (arbInputs i).toQ) m = arb0.toQ :=
        (DmaArbState.toQ_ofQ _).symm.trans (congrArg DmaArbState.toQ ih')
      change DmaArbState.ofQ (qDmaArbGlue.stepFn _ _).1 = arb0
      rw [hToQ]
      cases hN : DmaArbState.ofQ (qDmaArbGlue.stepFn arb0.toQ (arbInputs m).toQ).1 with
      | mk own act =>
        cases arb0 with | mk own0 act0 =>
        simp only [hN] at hStep
        simp only at hAct0
        rcases hStep with ⟨rfl, rfl⟩
        subst hAct0; rfl
  have hArbRel : (arbAt (tB + 2)).dma_active = 0#1 ∧ (arbAt (tB + 2)).dma_owner = 0#2 := by
    have hAt1 := hArbHold (tB + 1) (Nat.le_refl _)
    have hAct0 : arb0.dma_active = 1#1 := by
      simp only [ownsDma, Bool.and_eq_true, beq_iff_eq] at hOwner0
      exact hOwner0.1
    have hDr1 : (arbInputs (tB + 1)).dma_ready = 1#1 := by
      rw [hDmaReadyLink (tB + 1) (Nat.le_refl _)]
      exact hReady1
    have hStep := (dmaArb_hold_until_ready arb0 (arbInputs (tB + 1))
      (hRstArb (tB + 1) (Nat.le_refl _)) hAct0).2 hDr1
    have hToQ : qDmaArbGlue.stateAt arb0.toQ (fun i => (arbInputs i).toQ) (tB + 1) = arb0.toQ :=
      (DmaArbState.toQ_ofQ _).symm.trans (congrArg DmaArbState.toQ hAt1)
    change (DmaArbState.ofQ (qDmaArbGlue.stepFn _ _).1).dma_active = 0#1 ∧
           (DmaArbState.ofQ (qDmaArbGlue.stepFn _ _).1).dma_owner = 0#2
    rw [hToQ]
    exact hStep
  refine ⟨?_, hWrTxn.1, hWrTxn.2.1, hWrTxn.2.2.1, hWrTxn.2.2.2.2.1,
          hWrTxn.2.2.2.2.2.2.2.1, hWrTxn.2.2.2.2.2.2.2.2.1,
          hReady1, hArbRel.1, hArbRel.2⟩
  intro k hk
  have hEq0 := hArbHold k (Nat.le_succ_of_le hk)
  exact ⟨by rw [hEq0]; exact hOwner0,
         fun j' hj' => dmaArb_at_most_one_owner _ j' j hj' (by rw [hEq0]; exact hOwner0)⟩

/-- **1:1 Request-Response Credit Conservation Across `qCrossbar` + Both `qAxilCdc` Crossings
(`<= std3`):**
Composes `qCrossbar_req_rsp_conservation_trace` (under `s.rready = 1#1`, discharging ECO #13) with
`cdc_trace_safety` on BOTH `mem_cdc` and `peri_cdc`:
1. On `qCrossbar`: zero slave-FIFO overflow (`diff ≤ 17 < 32`) and exact 1:1 request-response
   conservation on both read (`AR`/`R`) and write (`AW`/`B`) channels.
2. On `mem_cdc` and `peri_cdc`: exact FIFO prefix conservation across all 5 AXI4-Lite channels
   (`AW`, `W`, `B`, `AR`, `R`) with at most 1 transaction per channel in flight. -/
theorem bdma_crossbar_and_cdc_conservation_trace
    (xbarInputs : Nat → CrossbarIn)
    (hNoRst : ∀ k, (xbarInputs k).rst = 0#1)
    (hStable : axilCrossbarAddrStable crossbarResetState xbarInputs)
    (hRReady : ∀ k, (xbarInputs k).s.rready = 1#1)
    (mode : BitVec 2)
    (memCdc0 periCdc0 : AxilCdcState)
    (memTr periTr : Nat → AxilCdcIn)
    (hMemInit : CdcInv mode memCdc0 (.idle none) (.idle none))
    (hPeriInit : CdcInv mode periCdc0 (.idle none) (.idle none))
    (hMemOk : ∀ k, CdcStepOk mode (cdcStateAt memCdc0 memTr k) (memTr k))
    (hPeriOk : ∀ k, CdcStepOk mode (cdcStateAt periCdc0 periTr k) (periTr k))
    (t : Nat) :
    let xSt (k : Nat) := CrossbarState.ofQ
      (qCrossbar.stateAt crossbarResetState.toQ (fun i => (xbarInputs i).toQ) k)
    let xOut (k : Nat) := CrossbarOut.ofQ
      (qCrossbar.outAt crossbarResetState.toQ (fun i => (xbarInputs i).toQ) k)
    let mWTr := fun k => cdcWrInOf (memTr k)
    let mRTr := fun k => cdcRdInOf (memTr k)
    let pWTr := fun k => cdcWrInOf (periTr k)
    let pRTr := fun k => cdcRdInOf (periTr k)
    let mWPh := wrPhaseAt mode memCdc0.wr mWTr (.idle none) t
    let mRPh := rdPhaseAt mode memCdc0.rd mRTr (.idle none) t
    let pWPh := wrPhaseAt mode periCdc0.wr pWTr (.idle none) t
    let pRPh := rdPhaseAt mode periCdc0.rd pRTr (.idle none) t
    -- Crossbar 1:1 request-response credit conservation & zero slave-FIFO overflow
    ((xSt t).rd.sFifo.fifo_wr_ptr_reg - (xSt t).rd.sFifo.fifo_rd_ptr_reg).toNat ≤ 17 ∧
    ((xSt t).wr.sFifo.fifo_wr_ptr_reg - (xSt t).wr.sFifo.fifo_rd_ptr_reg).toNat ≤ 17 ∧
    countHandshakes (fun k => (xbarInputs k).s.ar.valid == 1#1 && (xOut k).s.arready == 1#1) t +
      preAcceptedRd (xSt t).rd.sAddr =
      sFifoCount (xSt t).rd.sFifo + sRegRdCount (xSt t).rd.sReg +
      countHandshakes (fun k => (xOut k).s.r.valid == 1#1 && (xbarInputs k).s.rready == 1#1) t ∧
    countHandshakes (fun k => (xbarInputs k).s.aw.valid == 1#1 && (xOut k).s.awready == 1#1) t +
      preAcceptedWr (xSt t).wr.sAddr =
      sFifoCount (xSt t).wr.sFifo + sRegWrCount (xSt t).wr.sReg +
      countHandshakes (fun k => (xOut k).s.b.valid == 1#1 && (xbarInputs k).s.bready == 1#1) t ∧
    -- mem_cdc exact 5-channel FIFO prefix conservation
    (CdcInv mode (cdcStateAt memCdc0 memTr t) mWPh mRPh ∧
     CdcWr.eventHist sAwEvent memCdc0.wr mWTr t =
       CdcWr.eventHist mAwEvent memCdc0.wr mWTr t ++ mWPh.pendingAw ∧
     CdcWr.eventHist sWEvent memCdc0.wr mWTr t =
       CdcWr.eventHist mWEvent memCdc0.wr mWTr t ++ mWPh.pendingW ∧
     CdcWr.eventHist mBEvent memCdc0.wr mWTr t =
       CdcWr.eventHist sBEvent memCdc0.wr mWTr t ++ mWPh.pendingB ∧
     CdcRd.eventHist sArEvent memCdc0.rd mRTr t =
       CdcRd.eventHist mArEvent memCdc0.rd mRTr t ++ mRPh.pendingReq ∧
     CdcRd.eventHist mREvent memCdc0.rd mRTr t =
       CdcRd.eventHist sREvent memCdc0.rd mRTr t ++ mRPh.pendingRsp) ∧
    -- peri_cdc exact 5-channel FIFO prefix conservation
    (CdcInv mode (cdcStateAt periCdc0 periTr t) pWPh pRPh ∧
     CdcWr.eventHist sAwEvent periCdc0.wr pWTr t =
       CdcWr.eventHist mAwEvent periCdc0.wr pWTr t ++ pWPh.pendingAw ∧
     CdcWr.eventHist sWEvent periCdc0.wr pWTr t =
       CdcWr.eventHist mWEvent periCdc0.wr pWTr t ++ pWPh.pendingW ∧
     CdcWr.eventHist mBEvent periCdc0.wr pWTr t =
       CdcWr.eventHist sBEvent periCdc0.wr pWTr t ++ pWPh.pendingB ∧
     CdcRd.eventHist sArEvent periCdc0.rd pRTr t =
       CdcRd.eventHist mArEvent periCdc0.rd pRTr t ++ pRPh.pendingReq ∧
     CdcRd.eventHist mREvent periCdc0.rd pRTr t =
       CdcRd.eventHist sREvent periCdc0.rd pRTr t ++ pRPh.pendingRsp) := by
  have hx := qCrossbar_req_rsp_conservation_trace xbarInputs hNoRst hStable hRReady t
  have hm := cdc_trace_safety mode memCdc0 memTr hMemInit hMemOk t
  have hp := cdc_trace_safety mode periCdc0 periTr hPeriInit hPeriOk t
  exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2, hm, hp⟩

/-! ## 5. Concrete Non-Vacuous Witnesses (`<= std3`) -/

/-- Default zeroed `MainSfrState` for concrete BDMA witnesses. -/
@[expose] def defaultMainSfrState : MainSfrState :=
  MainSfrState.ofQ (QType.default MainSfrState.qtype)

/-- Default `MainSfrIn` for concrete BDMA witnesses. -/
@[expose] def defaultMainSfrIn : MainSfrIn :=
  MainSfrIn.ofQ (QType.default MainSfrIn.qtype)

/-- Default ready AXI4-Lite slave response for concrete BDMA witnesses. -/
@[expose] def defaultAxilRsp : AxilRsp :=
  { awready := 1#1, wready := 1#1, b := { resp := 0#2, valid := 0#1 },
    arready := 1#1, r := { data := 0#32, resp := 0#2, valid := 0#1 } }

/-- Construct an `AxilCdcState` presenting master-side addresses `(awAddr, arAddr)`. -/
@[expose] def mkCdcWithMasterAddrs (awAddr arAddr : BitVec 32) : AxilCdcState :=
  let d := AxilCdcState.ofQ (QType.default AxilCdcState.qtype)
  { wr := { d.wr with mDom := { d.wr.mDom with
      m_axil_awaddr_reg := awAddr, m_axil_awvalid_reg := 1#1 } }
  , rd := { d.rd with mDom := { d.rd.mDom with
      m_axil_araddr_reg := arAddr, m_axil_arvalid_reg := 1#1 } } }

/-- Construct a concrete `BdmaSysState` with range 0 = `[0x6000_0000, 0x6001_0000)`,
`mem_gutter = 0x7FFF_FFFC`, `peri_gutter = 0x5FFF_FFFC`, and `sfr_config = cfg10`. -/
@[expose] def mkBdmaWitnessState (cfg10 : BitVec 10)
    (memAw memAr periAw periAr : BitVec 32) : BdmaSysState :=
  let sfr : MainSfrState :=
    { defaultMainSfrState with
      coreFifo := { defaultMainSfrState.coreFifo with config := cfg10 }
    , dmaFilter := { defaultMainSfrState.dmaFilter with
        memGutter := 0x7FFFFFFC#32
      , periGutter := 0x5FFFFFFC#32
      , filterBase := .cons 0x60000#20 (.cons 0#20 (.cons 0#20 (.cons 0#20 .nil)))
      , filterBounds := .cons 0x00010#20 (.cons 0#20 (.cons 0#20 (.cons 0#20 .nil))) } }
  { sfr := sfr
  , arb := { dma_owner := 0#2, dma_active := 0#1 }
  , adapter := adapterIdleState
  , xbar := crossbarResetState
  , memCdc := mkCdcWithMasterAddrs memAw memAr
  , periCdc := mkCdcWithMasterAddrs periAw periAr }

/-- Concrete quiescent `BdmaSysIn` (`reset_n = 1#1`) for single-step filter witnesses. -/
@[expose] def bdmaWitnessIn : BdmaSysIn :=
  { tick_pclk := 0#1, tick_aclk := 0#1, tick_hclk := 0#1, reset_n := 1#1
  , sfrIn := { defaultMainSfrIn with resetn := 1#1 }
  , mem_valid := 0#4, mem_ready := 0#4, ext_addr := 0#4, mem_instr := 0#4
  , mem_addr := QVec.replicate 4 0#32, mem_wdata := QVec.replicate 4 0#32
  , mem_wstrb := QVec.replicate 4 0#4
  , axim_rsp := defaultAxilRsp, peri_rsp := defaultAxilRsp }

/-- **Concrete Non-Vacuity Witness for End-to-End BDMA Filtering, Top-Page Redirect, & Silicon
`sfr_config[6]`/`[7]` Quirk (`<= std3`):**
With range 0 programmed to `[0x6000_0000, 0x6001_0000)` (`base = 0x60000`, `length = 0x00010`),
`mem_gutter = 0x7FFF_FFFC`, and `peri_gutter = 0x5FFF_FFFC`:
1. With `sfr_config = 0x000` (filter enabled):
   - Allowed `mem` write `0x6000_0004` passes through `axim` unchanged (`0x6000_0004`).
   - Disallowed `mem` read `0x6001_0000` is redirected to `mem_gutter` (`0x7FFF_FFFC`).
   - Disallowed `peri` write `0x4001_0000` is redirected to `peri_gutter` (`0x5FFF_FFFC`).
   - Top-page `peri` read `0xFFFF_F000` is redirected to `peri_gutter` (`0x5FFF_FFFC`).
2. Setting `sfr_config[6] = 1` (`0x040`, `disable_filter_peri = 1`, `disable_filter_mem = 0`)
   still redirects `peri` `0x4001_0000` to `0x5FFF_FFFC` (`bio_bdma.sv:1478` quirk!).
3. Setting `sfr_config[7] = 1` (`0x080`, `disable_filter_mem = 1`, `disable_filter_peri = 0`)
   bypasses BOTH filters: `mem` `0x6001_0000` AND `peri` `0x4001_0000` pass through unchanged! -/
theorem bdma_end_to_end_nonvacuous_witness :
    let stEn := mkBdmaWitnessState 0x000#10
      0x60000004#32 0x60010000#32 0x40010000#32 0xFFFFF000#32
    let stBit6 := mkBdmaWitnessState 0x040#10
      0x60000004#32 0x60010000#32 0x40010000#32 0xFFFFF000#32
    let stBit7 := mkBdmaWitnessState 0x080#10
      0x60000004#32 0x60010000#32 0x40010000#32 0xFFFFF000#32
    let oEn   := (stepBdmaSys stEn bdmaWitnessIn).2
    let oBit6 := (stepBdmaSys stBit6 bdmaWitnessIn).2
    let oBit7 := (stepBdmaSys stBit7 bdmaWitnessIn).2
    oEn.axim.aw.addr = 0x60000004#32 ∧
    oEn.axim.ar.addr = 0x7FFFFFFC#32 ∧
    oEn.peri_axil.aw.addr = 0x5FFFFFFC#32 ∧
    oEn.peri_axil.ar.addr = 0x5FFFFFFC#32 ∧
    oBit6.peri_axil.aw.addr = 0x5FFFFFFC#32 ∧
    oBit7.axim.ar.addr = 0x60010000#32 ∧
    oBit7.peri_axil.aw.addr = 0x40010000#32 := by
  let stEn   := mkBdmaWitnessState 0x000#10 0x60000004#32 0x60010000#32 0x40010000#32 0xFFFFF000#32
  let stBit6 := mkBdmaWitnessState 0x040#10 0x60000004#32 0x60010000#32 0x40010000#32 0xFFFFF000#32
  let stBit7 := mkBdmaWitnessState 0x080#10 0x60000004#32 0x60010000#32 0x40010000#32 0xFFFFF000#32
  have hFEn := stepBdmaSys_filter_outs stEn bdmaWitnessIn
  have hFBit6 := stepBdmaSys_filter_outs stBit6 bdmaWitnessIn
  have hFBit7 := stepBdmaSys_filter_outs stBit7 bdmaWitnessIn
  dsimp only
  rw [hFEn.2.2.1, hFEn.2.2.2, hFBit6.2.2.2, hFBit7.2.2.1, hFBit7.2.2.2]
  rw [evalFilter_spec, evalFilter_spec, evalFilter_spec, evalFilter_spec, evalFilter_spec]
  have hmAw : (cdcOut stEn.memCdc).m.aw.addr = 0x60000004#32 := rfl
  have hmAr : (cdcOut stEn.memCdc).m.ar.addr = 0x60010000#32 := rfl
  have hpAw : (cdcOut stEn.periCdc).m.aw.addr = 0x40010000#32 := rfl
  have hpAr : (cdcOut stEn.periCdc).m.ar.addr = 0xFFFFF000#32 := rfl
  have hpAw6 : (cdcOut stBit6.periCdc).m.aw.addr = 0x40010000#32 := rfl
  have hmAr7 : (cdcOut stBit7.memCdc).m.ar.addr = 0x60010000#32 := rfl
  have hpAw7 : (cdcOut stBit7.periCdc).m.aw.addr = 0x40010000#32 := rfl
  dsimp only
  rw [hmAw, hmAr, hpAw, hpAr, hpAw6, hmAr7, hpAw7]
  have hCfgEnM : memFilterCfgOfState stEn.sfr =
      { base := .cons 0x60000#20 (.cons 0#20 (.cons 0#20 (.cons 0#20 .nil))),
        length := .cons 0x00010#20 (.cons 0#20 (.cons 0#20 (.cons 0#20 .nil))),
        gutter := 0x7FFFFFFC#32, disable_filter := 0#1 } := by
    dsimp only [memFilterCfgOfState, stEn, mkBdmaWitnessState]; congr 1
  have hCfgEnP : periFilterCfgOfState stEn.sfr =
      { base := .cons 0x60000#20 (.cons 0#20 (.cons 0#20 (.cons 0#20 .nil))),
        length := .cons 0x00010#20 (.cons 0#20 (.cons 0#20 (.cons 0#20 .nil))),
        gutter := 0x5FFFFFFC#32, disable_filter := 0#1 } := by
    dsimp only [periFilterCfgOfState, stEn, mkBdmaWitnessState]; congr 1
  have hCfg6P : periFilterCfgOfState stBit6.sfr =
      { base := .cons 0x60000#20 (.cons 0#20 (.cons 0#20 (.cons 0#20 .nil))),
        length := .cons 0x00010#20 (.cons 0#20 (.cons 0#20 (.cons 0#20 .nil))),
        gutter := 0x5FFFFFFC#32, disable_filter := 0#1 } := by
    dsimp only [periFilterCfgOfState, stBit6, mkBdmaWitnessState]; congr 1
  have hCfg7M : memFilterCfgOfState stBit7.sfr =
      { base := .cons 0x60000#20 (.cons 0#20 (.cons 0#20 (.cons 0#20 .nil))),
        length := .cons 0x00010#20 (.cons 0#20 (.cons 0#20 (.cons 0#20 .nil))),
        gutter := 0x7FFFFFFC#32, disable_filter := 1#1 } := by
    dsimp only [memFilterCfgOfState, stBit7, mkBdmaWitnessState]; congr 1
  have hCfg7P : periFilterCfgOfState stBit7.sfr =
      { base := .cons 0x60000#20 (.cons 0#20 (.cons 0#20 (.cons 0#20 .nil))),
        length := .cons 0x00010#20 (.cons 0#20 (.cons 0#20 (.cons 0#20 .nil))),
        gutter := 0x5FFFFFFC#32, disable_filter := 1#1 } := by
    dsimp only [periFilterCfgOfState, stBit7, mkBdmaWitnessState]; congr 1
  rw [hCfgEnM, hCfgEnP, hCfg6P, hCfg7M, hCfg7P]
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **Concrete Crossbar Unmapped `DECERR` Witness (`<= std3`):**
An unmapped address `0x2000_0000` (outside both `0x4000_0000/29` and `0x6000_0000/29`) is rejected
with `axilRespDecerr` (`2'b11`) and `rdata = 0#32` without ever asserting valid on `m0` or `m1`. -/
theorem bdma_unmapped_decerr_witness :
    let idleIn : CrossbarRdIn :=
      { rst := 0#1
      , s  := { ar := { addr := 0#32, prot := 0#3, valid := 0#1 }, rready := 1#1 }
      , m0 := { arready := 1#1, r := { data := 0#32, resp := 0#2, valid := 0#1 } }
      , m1 := { arready := 1#1, r := { data := 0#32, resp := 0#2, valid := 0#1 } } }
    let reqIn : CrossbarRdIn :=
      { rst := 0#1
      , s  := { ar := { addr := 0x20000000#32, prot := 0#3, valid := 1#1 }, rready := 1#1 }
      , m0 := { arready := 1#1, r := { data := 0#32, resp := 0#2, valid := 0#1 } }
      , m1 := { arready := 1#1, r := { data := 0#32, resp := 0#2, valid := 0#1 } } }
    let inputs : Nat → CrossbarRdIn := fun k =>
      if k == 0 then idleIn else if k ≤ 2 then reqIn else idleIn
    let outAt (k : Nat) := CrossbarRdOut.ofQ
      (qCrossbarRd.outAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) k)
    (∀ k, (outAt k).m0.ar.valid = 0#1 ∧ (outAt k).m1.ar.valid = 0#1) ∧
    (outAt 5).s.r = { data := 0#32, resp := axilRespDecerr, valid := 1#1 } := by
  have h := qCrossbarRd_unmapped_txn_decerr 0x20000000#32 0#3 (by decide)
  exact ⟨h.2.1, h.2.2⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.BdmaIsolation
