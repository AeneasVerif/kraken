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
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Cdc
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Filter
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Prims
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PerCoreGlue
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.SharedAclkGlue
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PclkGlue
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.HclkGlue
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaTypes
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# Baochip-1x BIO Top-Level Modular Wiring Kernels & Async-Reset Overlays
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaWiring`)

Modular `QFns` helper kernels composed into `qBioBdma` (`BioBdma.lean`). Designed for direct
`Quartz.Backend.ModularFlatten` (`W2AG`) reuse so repeated silicon instances compile once as a
single `ModWordFn` and are called via `.call`:
- `4×` reuse on `qPioDivider` (`stepDividers4Fn`),
- `4×` reuse on `qPicoRv32`, `qPerCoreGlue`, `qImemRam`, `coreAsyncRstFn` (`stepCoresAndGlue4Fn`),
- `4×` reuse on `qRegFifo` (`stepFifos4Fn`),
- `2×` reuse on `qAxilCdc` and `qAxilFilter` (`stepHostAxilTailFn`).

Also provides exact silicon async-reset overlays (applied when a clock domain is idle or gated
while async reset is active) matching `ff_inventory.txt`:
- `coreAsyncRstFn`: clears `cpuregs.event_mask` (`32` FF) and presets `cpuregs.gpio_mask`
  (`32` FF) to `0xffffffff#32`, preserving `525` local + `133` mul + `480` regs FFs.
- `crossbarAsyncRstFn`: clears `605` async-clear FFs, presets `2` `w_select_new_reg` FFs to `1`,
  and preserves `12` sync-only arbiter FFs.
- `sharedAclkAsyncRstFn`: clears `88` `scc_ff` FFs (`event_aggregator`, `gpio_aggregator`,
  `gpdir_aggregator`), preserving `893` local FFs.
- `pclkGlueAsyncRstFn`: clears `4` `irq.irq` FFs, preserving `177` no-reset FFs.

Strictly RTL wiring + O(1) modular `.Wf` proofs (`<= std3`, `0` `sorry`, `0` warnings).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaWiring

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.RegFifo
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PioDivider
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.CdcBlinded
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRegsBio
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ApbSfr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBank
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Cdc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Filter
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Prims
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PerCoreGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.SharedAclkGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PclkGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.HclkGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaTypes

public section

/-! ## 1. Async-Reset Overlay Kernels (`3,845` Async-Reset FFs Exact) -/

/-- Async-reset overlay for one `PicoRv32State` (`1,202` FF) when `core_clk` is idle/gated and
`core_resetn = 0`: sets `cpuregs.gpio_mask := 0xffffffff#32` (`32` async-preset FF) and
`cpuregs.event_mask := 0#32` (`32` async-clear FF), preserving all `1,138` sync/no-reset FFs. -/
@[expose] def coreAsyncRstFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn PicoRv32State.qtype PicoRv32State.qtype :=
  (quartz|
    fn bio_core_async_rst (st : PicoRv32State.qtype) : PicoRv32State.qtype :=
      let regs' : PicoRegsBioState := {
        regs       := st.cpuregs.regs,
        gpio_mask  := 0xffffffff#32,
        event_mask := 0#32
      }
      { st with cpuregs := regs' })

/-- Async-reset overlay for `CrossbarState` (`619` FF) when `tick_aclk = 0` and `reset_n = 0`:
clears `605` async-clear FFs, presets `2` `w_select_new_reg` FFs to `1`, and preserves the `12`
sync-only `arb` (`Arbiter1State`) FFs across `wr.{m0,m1}` and `rd.{m0,m1}`. -/
@[expose] def crossbarAsyncRstFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn CrossbarState.qtype CrossbarState.qtype :=
  (quartz|
    fn bio_crossbar_async_rst (cb : CrossbarState.qtype) : CrossbarState.qtype :=
      let wCtlRst : CrossbarWrMasterWState := {
        w_select_reg       := false,
        w_select_valid_reg := false,
        w_select_new_reg   := true
      }
      let wrM0 : CrossbarWrMasterState := {
        default(CrossbarWrMasterState) with arb := cb.wr.m0.arb, wCtl := wCtlRst
      }
      let wrM1 : CrossbarWrMasterState := {
        default(CrossbarWrMasterState) with arb := cb.wr.m1.arb, wCtl := wCtlRst
      }
      let wr' : CrossbarWrState := {
        default(CrossbarWrState) with m0 := wrM0, m1 := wrM1
      }
      let rdM0 : CrossbarRdMasterState := {
        default(CrossbarRdMasterState) with arb := cb.rd.m0.arb
      }
      let rdM1 : CrossbarRdMasterState := {
        default(CrossbarRdMasterState) with arb := cb.rd.m1.arb
      }
      let rd' : CrossbarRdState := {
        default(CrossbarRdState) with m0 := rdM0, m1 := rdM1
      }
      { wr := wr', rd := rd' })

/-- Async-reset overlay for `SharedAclkGlueState` (`981` FF) when `tick_aclk = 0` and
`reset_n = 0`: clears `event_aggregator` (`24` FF), `gpio_aggregator` (`32` FF), and
`gpdir_aggregator` (`32` FF) to `0`, preserving all `893` local sync/no-reset FFs. -/
@[expose] def sharedAclkAsyncRstFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn SharedAclkGlueState.qtype SharedAclkGlueState.qtype :=
  (quartz|
    fn bio_shared_aclk_async_rst (st : SharedAclkGlueState.qtype) : SharedAclkGlueState.qtype :=
      let ev' := { st.event with event_aggregator := { q := 0#24 : SccFfState 24 } }
      let gp' := {
        st.gpio with
          gpio_aggregator  := { q := 0#32 : SccFfState 32 },
          gpdir_aggregator := { q := 0#32 : SccFfState 32 }
      }
      { st with event := ev', gpio := gp' })

/-- Async-reset overlay for `PclkGlueState` (`181` FF) when `tick_pclk = 0` and `reset_n = 0`:
clears `irq.irq` (`4` FF) to `0#4`, preserving `readback` (`176` FF) and `irq.irq_agg_q` (`1` FF).
-/
@[expose] def pclkGlueAsyncRstFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn PclkGlueState.qtype PclkGlueState.qtype :=
  (quartz|
    fn bio_pclk_glue_async_rst (st : PclkGlueState.qtype) : PclkGlueState.qtype :=
      { st with irq := { st.irq with irq := 0#4 } })

/-! ## 2. Pure Moore & Combinational Wiring Helpers -/

/-- Pure Moore output projection of `axil_crossbar` (`CrossbarState → CrossbarOut`).
Because `axil_demux` registers every boundary channel (`S_B=1`, `S_R=2`, `M_AW=1`, `M_W=2`,
`M_AR=1`, `sAddr.s_axil_aready_reg`), all outputs of `axil_crossbar` depend only on register state,
cleanly breaking the `prv_axil ↔ axil_demux` and `axil_demux ↔ {mem_cdc, peri_cdc}` boundaries. -/
@[expose] def crossbarMooreOutFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn CrossbarState.qtype CrossbarOut.qtype :=
  (quartz|
    fn bio_crossbar_moore_out (cb : CrossbarState.qtype) : CrossbarOut.qtype :=
      let m0WReady := cb.wr.m0.wCtl.w_select_valid_reg && cb.wr.m0.reg.w.s_axil_wready_reg &&
                      !cb.wr.m0.wCtl.w_select_reg
      let m1WReady := cb.wr.m1.wCtl.w_select_valid_reg && cb.wr.m1.reg.w.s_axil_wready_reg &&
                      !cb.wr.m1.wCtl.w_select_reg
      let sWReady := (if cb.wr.sWCtl.w_select_reg then m1WReady else m0WReady) ||
                     cb.wr.sWCtl.w_drop_reg
      let sRsp : AxilRsp := {
        awready := cb.wr.sAddr.s_axil_aready_reg,
        wready  := sWReady,
        b       := { resp := cb.wr.sReg.s_axil_bresp_reg, valid := cb.wr.sReg.s_axil_bvalid_reg },
        arready := cb.rd.sAddr.s_axil_aready_reg,
        r       := { data  := cb.rd.sReg.s_axil_rdata_reg,
                     resp  := cb.rd.sReg.s_axil_rresp_reg,
                     valid := cb.rd.sReg.s_axil_rvalid_reg }
      }
      let bActive := cb.wr.sFifo.fifo_rd_valid_reg && cb.wr.sReg.m_axil_bready_reg
      let rActive := cb.rd.sFifo.fifo_rd_valid_reg && cb.rd.sReg.m_axil_rready_reg
      let m0Req : AxilReq := {
        aw     := { addr  := cb.wr.m0.reg.aw.m_axil_aaddr_reg,
                    prot  := cb.wr.m0.reg.aw.m_axil_aprot_reg,
                    valid := cb.wr.m0.reg.aw.m_axil_avalid_reg },
        w      := { data  := cb.wr.m0.reg.w.m_axil_wdata_reg,
                    strb  := cb.wr.m0.reg.w.m_axil_wstrb_reg,
                    valid := cb.wr.m0.reg.w.m_axil_wvalid_reg },
        bready := bActive && !cb.wr.sFifo.fifo_rd_select_reg,
        ar     := { addr  := cb.rd.m0.reg.m_axil_aaddr_reg,
                    prot  := cb.rd.m0.reg.m_axil_aprot_reg,
                    valid := cb.rd.m0.reg.m_axil_avalid_reg },
        rready := rActive && !cb.rd.sFifo.fifo_rd_select_reg
      }
      let m1Req : AxilReq := {
        aw     := { addr  := cb.wr.m1.reg.aw.m_axil_aaddr_reg,
                    prot  := cb.wr.m1.reg.aw.m_axil_aprot_reg,
                    valid := cb.wr.m1.reg.aw.m_axil_avalid_reg },
        w      := { data  := cb.wr.m1.reg.w.m_axil_wdata_reg,
                    strb  := cb.wr.m1.reg.w.m_axil_wstrb_reg,
                    valid := cb.wr.m1.reg.w.m_axil_wvalid_reg },
        bready := bActive && cb.wr.sFifo.fifo_rd_select_reg,
        ar     := { addr  := cb.rd.m1.reg.m_axil_aaddr_reg,
                    prot  := cb.rd.m1.reg.m_axil_aprot_reg,
                    valid := cb.rd.m1.reg.m_axil_avalid_reg },
        rready := rActive && cb.rd.sFifo.fifo_rd_select_reg
      }
      { s := sRsp, m0 := m0Req, m1 := m1Req })

/-- Combinational `sr_evstat` pre-computation (`bio_bdma.sv:601-606`, matching `DmaReqEventGlue`):
`sr_evstat[e] = dmareq[(5 - e) * 32 +: 32] & cr_evmap[e]`. Allows `qBioSfrBank` to step cleanly
in Phase 2 using Moore `st.sfrBank.main.dmaFilter.dmareqMap` with zero duplicated SFR decode. -/
@[expose] def bioDmareqStatFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair (.bits 192) (.array (.bits 32) 6)) (.array (.bits 32) 6) :=
  (quartz|
    fn bio_dmareq_stat (arg : .pair (.bits 192) (.array (.bits 32) 6)) : .array (.bits 32) 6 :=
      let (dmareq, crEvmap) := arg
      let g0 := dmareq[31:0]    &&& crEvmap[5]
      let g1 := dmareq[63:32]   &&& crEvmap[4]
      let g2 := dmareq[95:64]   &&& crEvmap[3]
      let g3 := dmareq[127:96]  &&& crEvmap[2]
      let g4 := dmareq[159:128] &&& crEvmap[1]
      let g5 := dmareq[191:160] &&& crEvmap[0]
      #[g5, g4, g3, g2, g1, g0])

/-- Extract `Bioram1kx32Trim` pins from `rbif_bioram1kx32[j].ramtrm` (`ram_1rw_s.sv:84-92`). -/
@[expose] def mkBioramTrim {var fn} (trm : QExpr var fn (.bits 16)) :
    QEExpr var fn Bioram1kx32Trim.qtype :=
  (quartz|
    let t := $trm
    { ema   := t[15:13],
      emaw  := t[9:8],
      emas  := t[7],
      wabl  := t[6],
      wablm := t[4:3],
      rawl  := t[2],
      rawlm := t[1:0],
      ret1n := true : Bioram1kx32Trim })

/-! ## 3. 4× Modular Sub-Array Steppers (`Dividers`, `Cores+Glue+Imem`, `Fifos`) -/

-- Input bundle for stepping all 4 `pio_divider` instances (`4 × 26 = 104` FF, `aclk`).
quartz_struct! Dividers4In where
  tick_aclk      : BitVec 1
  reset_n        : BitVec 1
  cmatpg         : BitVec 1
  clkdiv_restart : BitVec 4
  div_int        : QVec (BitVec 16) 4
  div_frac       : QVec (BitVec 8) 4
  states         : QVec PioDividerState 4

-- Output bundle of `stepDividers4Fn`.
quartz_struct! Dividers4Out where
  states  : QVec PioDividerState 4
  penable : BitVec 4

/-- Step all 4 `pio_divider` instances (`4×` modular call to `qPioDivider`, gated on `tick_aclk`).
-/
@[expose] def stepDividers4Fn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn Dividers4In.qtype Dividers4Out.qtype :=
  (quartz|
    use divFn := qPioDivider
    fn step_bio_dividers4 (inp : Dividers4In.qtype) : Dividers4Out.qtype :=
      let tk := inp.tick_aclk
      let rstBase := !inp.reset_n
      let notAtpg := !inp.cmatpg
      let i0 : PioDividerIn := {
        reset := rstBase || (inp.clkdiv_restart[0] && notAtpg),
        div_int := inp.div_int[0], div_frac := inp.div_frac[0]
      }
      let i1 : PioDividerIn := {
        reset := rstBase || (inp.clkdiv_restart[1] && notAtpg),
        div_int := inp.div_int[1], div_frac := inp.div_frac[1]
      }
      let i2 : PioDividerIn := {
        reset := rstBase || (inp.clkdiv_restart[2] && notAtpg),
        div_int := inp.div_int[2], div_frac := inp.div_frac[2]
      }
      let i3 : PioDividerIn := {
        reset := rstBase || (inp.clkdiv_restart[3] && notAtpg),
        div_int := inp.div_int[3], div_frac := inp.div_frac[3]
      }
      let (r0, o0) := divFn((inp.states[0], i0))
      let (r1, o1) := divFn((inp.states[1], i1))
      let (r2, o2) := divFn((inp.states[2], i2))
      let (r3, o3) := divFn((inp.states[3], i3))
      let s0 := if tk then r0 else inp.states[0]
      let s1 := if tk then r1 else inp.states[1]
      let s2 := if tk then r2 else inp.states[2]
      let s3 := if tk then r3 else inp.states[3]
      { states  := #[s0, s1, s2, s3],
        penable := o3.penable ++ o2.penable ++ o1.penable ++ o0.penable })

-- Input bundle for stepping one `(PicoRv32, PerCoreGlue, ImemRam)` slice (`1,202 + 192 + 32 =
-- 1,426` FF per core).
quartz_struct! CoreSliceIn where
  core_id               : BitVec 2
  tick_aclk             : BitVec 1
  tick_aclk_neg         : BitVec 1
  reset_n               : BitVec 1
  cmatpg                : BitVec 1
  ctl_action_sync       : BitVec 1
  en                    : BitVec 1
  clkdiv_restart        : BitVec 1
  a_restart             : BitVec 1
  use_extclk_aclk       : BitVec 1
  extclk_gpio_aclk      : BitVec 5
  gpio_in_sync1         : BitVec 32
  gpio_in_maybe_snapped : BitVec 32
  aggregated_events     : BitVec 32
  penable               : BitVec 1
  regfifo_rdata_0       : BitVec 32
  regfifo_rdata_1       : BitVec 32
  regfifo_rdata_2       : BitVec 32
  regfifo_rdata_3       : BitVec 32
  regfifo_readable      : BitVec 4
  regfifo_writable      : BitVec 4
  apbs_imem             : ApbSlaveIn
  rbif_ramtrm           : BitVec 16
  imem_rb_q             : BitVec 32
  dma_ready             : BitVec 1
  dma_owner             : BitVec 2
  dma_rdata             : BitVec 32
  coreSt                : PicoRv32State
  pcGlueSt              : PerCoreGlueState
  imemSt                : ImemRamState

-- Output bundle of one `(PicoRv32, PerCoreGlue, ImemRam)` slice.
quartz_struct! CoreSliceOut where
  coreSt    : PicoRv32State
  pcGlueSt  : PerCoreGlueState
  imemSt    : ImemRamState
  coreOut   : PicoRv32Out
  pcGlueOut : PerCoreGlueOut
  imemOut   : ImemRamOut
  imemTrim  : Bioram1kx32Trim

/-- Single-core modular slice kernel stepping `qPicoRv32` (`1,202` FF), `qPerCoreGlue` (`192` FF),
and `qImemRam` (`32` FF) in strict acyclic order with per-core ICG clock gating
(`tick_aclk && pcOut.core_clk_en`) and exact async reset on `cpuregs.{gpio_mask, event_mask}`. -/
@[expose] def stepCoreSliceFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn CoreSliceIn.qtype CoreSliceOut.qtype :=
  (quartz|
    use coreFn      := qPicoRv32
    use coreAsyncFn := coreAsyncRstFn
    use pcGlueFn    := qPerCoreGlue
    use imemFn      := qImemRam
    fn step_bio_core_slice (inp : CoreSliceIn.qtype) : CoreSliceOut.qtype :=
      let pcSt := inp.pcGlueSt
      let cSt  := inp.coreSt
      -- Pure Moore memory-return and reset pre-wires (identical to `PerCoreGlue` L191-194, L205)
      let cMemValid := cSt.core.mem.mem_valid
      let memReady := pcSt.mem_valid_d && !pcSt.dead_cycle && cMemValid
      let mergedReady :=
        if pcSt.ext_addr then (inp.dma_ready && (inp.dma_owner == inp.core_id)) else memReady
      -- Silicon `rbspmux` output mux (`FRONTEND_NOTES.md:148, 186`): `cmatpg = 1` selects
      -- `undft_q`, while functional `cmatpg = 0` passes `bioram1kx32.q` (`inp.imem_rb_q`).
      let imemReadQ := if inp.cmatpg then inp.imemSt.undft_q else inp.imem_rb_q
      let mergedRdata := if pcSt.ext_addr then inp.dma_rdata else imemReadQ
      -- Netlist per-core active-low CDN (`FRONTEND_NOTES.md:129`): `(!a_restart && reset_n) ||
      -- cmatpg` (identical to `PerCoreGlue.lean:205` under both functional and ATPG modes).
      let coreRstn := (!inp.a_restart && inp.reset_n) || inp.cmatpg
      -- Step PicoRV32 core
      let cIn : PicoRv32In := {
        resetn            := coreRstn,
        mem_ready         := mergedReady,
        mem_rdata         := mergedRdata,
        regfifo_rdata_0   := inp.regfifo_rdata_0,
        regfifo_rdata_1   := inp.regfifo_rdata_1,
        regfifo_rdata_2   := inp.regfifo_rdata_2,
        regfifo_rdata_3   := inp.regfifo_rdata_3,
        gpio_pins         := inp.gpio_in_maybe_snapped,
        aggregated_events := inp.aggregated_events,
        core_id           := inp.core_id,
        clk_count         := pcSt.core_clk_count
      }
      let (cRun, cOut) := coreFn((cSt, cIn))
      -- Step PerCoreGlue (computes stall, core_clk_en, imem control pins, mem_ready)
      let pcIn : PerCoreGlueIn := {
        core_id            := inp.core_id,
        reset_n            := inp.reset_n,
        cmatpg             := inp.cmatpg,
        ctl_action_sync    := inp.ctl_action_sync,
        en                 := inp.en,
        clkdiv_restart     := inp.clkdiv_restart,
        a_restart          := inp.a_restart,
        use_extclk_aclk    := inp.use_extclk_aclk,
        extclk_gpio_aclk   := inp.extclk_gpio_aclk,
        gpio_in_sync1      := inp.gpio_in_sync1,
        penable            := inp.penable,
        quanta_halt        := cOut.quanta_halt,
        mach_regfifo_rd    := cOut.regfifo_rd,
        mach_regfifo_wr    := cOut.regfifo_wr,
        regfifo_readable   := inp.regfifo_readable,
        regfifo_writable   := inp.regfifo_writable,
        stalling_for_event := cOut.stalling_for_event,
        apbs_imem_psel     := inp.apbs_imem.psel,
        apbs_imem_pwrite   := inp.apbs_imem.pwrite,
        apbs_imem_penable  := inp.apbs_imem.penable,
        apbs_imem_paddr    := inp.apbs_imem.paddr,
        apbs_imem_pwdata   := inp.apbs_imem.pwdata,
        mem_valid          := cOut.mem_valid,
        mem_addr           := cOut.mem_addr,
        mem_wdata          := cOut.mem_wdata,
        mem_wstrb          := cOut.mem_wstrb,
        mem_la_addr        := cOut.mem_la_addr,
        ram_rd_data        := imemReadQ,
        dma_ready          := inp.dma_ready,
        dma_owner          := inp.dma_owner,
        dma_rdata          := inp.dma_rdata
      }
      let (pcRun, pcOut) := pcGlueFn((pcSt, pcIn))
      -- Apply per-core ICG clock gating + async-reset overlay on cpuregs.{gpio_mask, event_mask}
      let coreTick := inp.tick_aclk && pcOut.core_clk_en
      let cNext := if coreTick then cRun
                   else if !coreRstn then coreAsyncFn(cSt)
                   else cSt
      let pcNext := if inp.tick_aclk then pcRun else pcSt
      -- Step ImemRam wrapper (`qImemRam` clocks `undft_q` on `tick_aclk_neg && !ce_n`; when
      -- `cmatpg = 1`, `imem/icg` `TE = cmatpg` forces `undft_q` to clock `obsCone` on every
      -- `tick_aclk_neg = 1` even when `ce_n = 1`, `FRONTEND_NOTES.md:116-120, 148`).
      let imemIn : ImemRamIn := {
        tick_clk_neg := inp.tick_aclk_neg,
        addr         := pcOut.ram_addr,
        d            := pcOut.ram_wr_data,
        wr_n         := pcOut.imem_wr_n,
        ce_n         := pcOut.imem_ce_n,
        wr_mask_n    := pcOut.imem_wr_mask_n,
        rbs_ramtrm   := inp.rbif_ramtrm,
        rb_q         := imemReadQ
      }
      let (imemRun, imemOut) := imemFn((inp.imemSt, imemIn))
      let imemObsCone :=
        zext(32, imemOut.mem.cen) ^^^ zext(32, imemOut.mem.gwen) ^^^ imemOut.mem.wen ^^^
          zext(32, imemOut.mem.a) ^^^ imemOut.mem.d ^^^ zext(32, inp.rbif_ramtrm)
      let imemNext : ImemRamState :=
        if inp.cmatpg && inp.tick_aclk_neg then { undft_q := imemObsCone } else imemRun
      let imemTrim := $(mkBioramTrim (quartz| inp.rbif_ramtrm))
      { coreSt    := cNext,
        pcGlueSt  := pcNext,
        imemSt    := imemNext,
        coreOut   := cOut,
        pcGlueOut := pcOut,
        imemOut   := imemOut,
        imemTrim  := imemTrim })

-- Input bundle for stepping all 4 core slices (`4 × 1,426 = 5,704` FF).
quartz_struct! CoresAndGlue4In where
  tick_aclk             : BitVec 1
  tick_aclk_neg         : BitVec 1
  reset_n               : BitVec 1
  cmatpg                : BitVec 1
  ctl_action_sync       : BitVec 1
  en                    : BitVec 4
  clkdiv_restart        : BitVec 4
  a_restart             : BitVec 4
  use_extclk_aclk       : BitVec 4
  extclk_gpio_aclk      : QVec (BitVec 5) 4
  gpio_in_sync1         : BitVec 32
  gpio_in_maybe_snapped : BitVec 32
  aggregated_events     : BitVec 32
  penable               : BitVec 4
  regfifo_rdata         : QVec (BitVec 32) 4
  regfifo_readable      : BitVec 4
  regfifo_writable      : BitVec 4
  apbs_imem             : QVec ApbSlaveIn 4
  rbif_ramtrm           : QVec (BitVec 16) 4
  imem_rb_q             : QVec (BitVec 32) 4
  dma_ready             : BitVec 1
  dma_owner             : BitVec 2
  dma_rdata             : BitVec 32
  cores                 : QVec PicoRv32State 4
  perCoreGlue           : QVec PerCoreGlueState 4
  imemWrappers          : QVec ImemRamState 4

-- Output bundle of `stepCoresAndGlue4Fn` (aggregated across cores `0..3`).
quartz_struct! CoresAndGlue4Out where
  cores                  : QVec PicoRv32State 4
  perCoreGlue            : QVec PerCoreGlueState 4
  imemWrappers           : QVec ImemRamState 4
  en_sync                : BitVec 4
  mach_regfifo_wr        : QVec (BitVec 4) 4
  mach_regfifo_rd        : QVec (BitVec 4) 4
  mach_regfifo_wdata     : QVec (BitVec 32) 4
  event_set              : QVec (BitVec 24) 4
  event_set_valid        : BitVec 4
  event_clr              : QVec (BitVec 24) 4
  event_clr_valid        : BitVec 4
  gpio_set               : QVec (BitVec 32) 4
  gpio_clr               : QVec (BitVec 32) 4
  gpdir_set              : QVec (BitVec 32) 4
  gpdir_clr              : QVec (BitVec 32) 4
  gpio_set_valid         : BitVec 4
  gpio_clr_valid         : BitVec 4
  gpdir_set_valid        : BitVec 4
  gpdir_clr_valid        : BitVec 4
  mem_valid              : BitVec 4
  mem_ready              : BitVec 4
  ext_addr               : BitVec 4
  mem_instr              : BitVec 4
  mem_addr               : QVec (BitVec 32) 4
  mem_wdata              : QVec (BitVec 32) 4
  mem_wstrb              : QVec (BitVec 4) 4
  host_mem_rd            : BitVec 4
  host_mem_rdata_capture : QVec (BitVec 32) 4
  rbif_ramrdata          : QVec (BitVec 32) 4
  imem_cmd               : QVec Bioram1kx32Cmd 4
  imem_trim              : QVec Bioram1kx32Trim 4

/-- Helper: build `CoreSliceIn` for core index `j ∈ {0, 1, 2, 3}`. -/
@[expose] def mkCoreSliceIn {var fn} (j : Nat)
    (inp : QExpr var fn CoresAndGlue4In.qtype) : QEExpr var fn CoreSliceIn.qtype :=
  let jIdx : QExpr var fn (.bits 2) := .const (BitVec.ofNat 2 j)
  (quartz|
    let inp := $inp
    { core_id               := $jIdx,
      tick_aclk             := inp.tick_aclk,
      tick_aclk_neg         := inp.tick_aclk_neg,
      reset_n               := inp.reset_n,
      cmatpg                := inp.cmatpg,
      ctl_action_sync       := inp.ctl_action_sync,
      en                    := inp.en[$j],
      clkdiv_restart        := inp.clkdiv_restart[$j],
      a_restart             := inp.a_restart[$j],
      use_extclk_aclk       := inp.use_extclk_aclk[$j],
      extclk_gpio_aclk      := inp.extclk_gpio_aclk[$jIdx],
      gpio_in_sync1         := inp.gpio_in_sync1,
      gpio_in_maybe_snapped := inp.gpio_in_maybe_snapped,
      aggregated_events     := inp.aggregated_events,
      penable               := inp.penable[$j],
      regfifo_rdata_0       := inp.regfifo_rdata[0],
      regfifo_rdata_1       := inp.regfifo_rdata[1],
      regfifo_rdata_2       := inp.regfifo_rdata[2],
      regfifo_rdata_3       := inp.regfifo_rdata[3],
      regfifo_readable      := inp.regfifo_readable,
      regfifo_writable      := inp.regfifo_writable,
      apbs_imem             := inp.apbs_imem[$jIdx],
      rbif_ramtrm           := inp.rbif_ramtrm[$jIdx],
      imem_rb_q             := inp.imem_rb_q[$jIdx],
      dma_ready             := inp.dma_ready,
      dma_owner             := inp.dma_owner,
      dma_rdata             := inp.dma_rdata,
      coreSt                := inp.cores[$jIdx],
      pcGlueSt              := inp.perCoreGlue[$jIdx],
      imemSt                := inp.imemWrappers[$jIdx] : CoreSliceIn })

/-- Step all 4 core slices (`4×` modular call to `stepCoreSliceFn`). -/
@[expose] def stepCoresAndGlue4Fn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn CoresAndGlue4In.qtype CoresAndGlue4Out.qtype :=
  (quartz|
    use sliceFn := stepCoreSliceFn
    fn step_bio_cores4 (inp : CoresAndGlue4In.qtype) : CoresAndGlue4Out.qtype :=
      let s0 := sliceFn($(mkCoreSliceIn 0 (quartz| inp)))
      let s1 := sliceFn($(mkCoreSliceIn 1 (quartz| inp)))
      let s2 := sliceFn($(mkCoreSliceIn 2 (quartz| inp)))
      let s3 := sliceFn($(mkCoreSliceIn 3 (quartz| inp)))
      let c0 := s0.coreOut; let c1 := s1.coreOut; let c2 := s2.coreOut; let c3 := s3.coreOut
      let p0 := s0.pcGlueOut; let p1 := s1.pcGlueOut; let p2 := s2.pcGlueOut; let p3 := s3.pcGlueOut
      { cores                  := #[s0.coreSt, s1.coreSt, s2.coreSt, s3.coreSt],
        perCoreGlue            := #[s0.pcGlueSt, s1.pcGlueSt, s2.pcGlueSt, s3.pcGlueSt],
        imemWrappers           := #[s0.imemSt, s1.imemSt, s2.imemSt, s3.imemSt],
        en_sync                := p3.en_sync ++ p2.en_sync ++ p1.en_sync ++ p0.en_sync,
        mach_regfifo_wr        := #[c0.regfifo_wr, c1.regfifo_wr, c2.regfifo_wr, c3.regfifo_wr],
        mach_regfifo_rd        := #[c0.regfifo_rd, c1.regfifo_rd, c2.regfifo_rd, c3.regfifo_rd],
        mach_regfifo_wdata     := #[c0.regfifo_wdata, c1.regfifo_wdata,
                                    c2.regfifo_wdata, c3.regfifo_wdata],
        event_set              := #[c0.event_set, c1.event_set, c2.event_set, c3.event_set],
        event_set_valid        := c3.event_set_valid ++ c2.event_set_valid ++
                                  c1.event_set_valid ++ c0.event_set_valid,
        event_clr              := #[c0.event_clr, c1.event_clr, c2.event_clr, c3.event_clr],
        event_clr_valid        := c3.event_clr_valid ++ c2.event_clr_valid ++
                                  c1.event_clr_valid ++ c0.event_clr_valid,
        gpio_set               := #[c0.gpio_set, c1.gpio_set, c2.gpio_set, c3.gpio_set],
        gpio_clr               := #[c0.gpio_clr, c1.gpio_clr, c2.gpio_clr, c3.gpio_clr],
        gpdir_set              := #[c0.gpdir_set, c1.gpdir_set, c2.gpdir_set, c3.gpdir_set],
        gpdir_clr              := #[c0.gpdir_clr, c1.gpdir_clr, c2.gpdir_clr, c3.gpdir_clr],
        gpio_set_valid         := c3.gpio_set_valid ++ c2.gpio_set_valid ++
                                  c1.gpio_set_valid ++ c0.gpio_set_valid,
        gpio_clr_valid         := c3.gpio_clr_valid ++ c2.gpio_clr_valid ++
                                  c1.gpio_clr_valid ++ c0.gpio_clr_valid,
        gpdir_set_valid        := c3.gpdir_set_valid ++ c2.gpdir_set_valid ++
                                  c1.gpdir_set_valid ++ c0.gpdir_set_valid,
        gpdir_clr_valid        := c3.gpdir_clr_valid ++ c2.gpdir_clr_valid ++
                                  c1.gpdir_clr_valid ++ c0.gpdir_clr_valid,
        mem_valid              := c3.mem_valid ++ c2.mem_valid ++ c1.mem_valid ++ c0.mem_valid,
        mem_ready              := p3.mem_ready ++ p2.mem_ready ++ p1.mem_ready ++ p0.mem_ready,
        ext_addr               := p3.ext_addr ++ p2.ext_addr ++ p1.ext_addr ++ p0.ext_addr,
        mem_instr              := c3.mem_instr ++ c2.mem_instr ++ c1.mem_instr ++ c0.mem_instr,
        mem_addr               := #[c0.mem_addr, c1.mem_addr, c2.mem_addr, c3.mem_addr],
        mem_wdata              := #[c0.mem_wdata, c1.mem_wdata, c2.mem_wdata, c3.mem_wdata],
        mem_wstrb              := #[c0.mem_wstrb, c1.mem_wstrb, c2.mem_wstrb, c3.mem_wstrb],
        host_mem_rd            := p3.host_mem_rd ++ p2.host_mem_rd ++
                                  p1.host_mem_rd ++ p0.host_mem_rd,
        host_mem_rdata_capture := #[p0.host_mem_rdata_capture, p1.host_mem_rdata_capture,
                                    p2.host_mem_rdata_capture, p3.host_mem_rdata_capture],
        rbif_ramrdata          := #[s0.imemOut.q, s1.imemOut.q, s2.imemOut.q, s3.imemOut.q],
        imem_cmd               := #[s0.imemOut.mem, s1.imemOut.mem,
                                    s2.imemOut.mem, s3.imemOut.mem],
        imem_trim              := #[s0.imemTrim, s1.imemTrim, s2.imemTrim, s3.imemTrim] })

-- Input bundle for stepping all 4 `regfifo` instances (`4 × 299 = 1,196` FF, `aclk`).
quartz_struct! Fifos4In where
  tick_aclk     : BitVec 1
  fifo_reset    : BitVec 4
  regfifo_wdata : QVec (BitVec 32) 4
  regfifo_we    : BitVec 4
  regfifo_re    : BitVec 4
  states        : QVec RegFifoState 4

/-- Step all 4 `regfifo` instances (`4×` modular call to `qRegFifo`, gated on `tick_aclk`). -/
@[expose] def stepFifos4Fn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn Fifos4In.qtype (.array RegFifoState.qtype 4) :=
  (quartz|
    use fifoFn := qRegFifo
    fn step_bio_fifos4 (inp : Fifos4In.qtype) : .array RegFifoState.qtype 4 :=
      let tk := inp.tick_aclk
      let i0 : RegFifoIn := {
        reset := inp.fifo_reset[0], wdata := inp.regfifo_wdata[0],
        we := inp.regfifo_we[0], re := inp.regfifo_re[0]
      }
      let i1 : RegFifoIn := {
        reset := inp.fifo_reset[1], wdata := inp.regfifo_wdata[1],
        we := inp.regfifo_we[1], re := inp.regfifo_re[1]
      }
      let i2 : RegFifoIn := {
        reset := inp.fifo_reset[2], wdata := inp.regfifo_wdata[2],
        we := inp.regfifo_we[2], re := inp.regfifo_re[2]
      }
      let i3 : RegFifoIn := {
        reset := inp.fifo_reset[3], wdata := inp.regfifo_wdata[3],
        we := inp.regfifo_we[3], re := inp.regfifo_re[3]
      }
      let (r0, _) := fifoFn((inp.states[0], i0))
      let (r1, _) := fifoFn((inp.states[1], i1))
      let (r2, _) := fifoFn((inp.states[2], i2))
      let (r3, _) := fifoFn((inp.states[3], i3))
      #[if tk then r0 else inp.states[0],
        if tk then r1 else inp.states[1],
        if tk then r2 else inp.states[2],
        if tk then r3 else inp.states[3]])

/-! ## 4. Host-Side AXI4-Lite CDC + Address Filters + `HclkGlue` Tail (`2 × 330 = 660` FF) -/

-- Input bundle for the host-side AXI4-Lite tail (`mem_cdc`, `peri_cdc`, `mem_filter`,
-- `peri_filter`, and `qHclkGlue`).
quartz_struct! HostAxilTailIn where
  tick_aclk          : BitVec 1
  tick_hclk          : BitVec 1
  reset_n            : BitVec 1
  clocking_mode      : BitVec 2
  filter_base        : QVec (BitVec 20) 4
  filter_bounds      : QVec (BitVec 20) 4
  mem_gutter         : BitVec 32
  peri_gutter        : BitVec 32
  disable_filter_mem : BitVec 1
  mem_axil_req       : AxilReq
  peri_axil_req      : AxilReq
  axim_rsp           : AxilRsp
  ahbm_in            : AhbmSlaveIn
  bridge_cut_in      : BridgeCutIn
  memCdcSt           : AxilCdcState
  periCdcSt          : AxilCdcState

-- Output bundle of `stepHostAxilTailFn`.
quartz_struct! HostAxilTailOut where
  memCdcSt       : AxilCdcState
  periCdcSt      : AxilCdcState
  axim           : AximMasterOut
  ahbm           : AhbmMasterOut
  bridge_cut_out : BridgeCutOut

/-- Host-side AXI4-Lite CDC + filter + `HclkGlue` tail (`2×` modular calls to `qAxilCdc` and
`qAxilFilter`). Faithfully preserves the silicon wiring bug at `bio_bdma.sv:1478`: BOTH
`mem_filter` and `peri_filter` receive `disable_filter_mem` (`sfr_config[7]`), leaving
`disable_filter_peri` (`sfr_config[6]`) disconnected. -/
@[expose] def stepHostAxilTailFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn HostAxilTailIn.qtype HostAxilTailOut.qtype :=
  (quartz|
    use cdcFn  := qAxilCdc
    use filtFn := qAxilFilter.body
    use hclkFn := qHclkGlue.body
    fn step_bio_host_axil_tail (inp : HostAxilTailIn.qtype) : HostAxilTailOut.qtype :=
      let rst := !inp.reset_n
      let cdcTks : AxilCdcTicks := {
        tick_s_clk := inp.tick_aclk,
        tick_m_clk := inp.tick_hclk
      }
      -- Pure Moore CDC outputs entering the two combinational `axil_filter` instances
      let memCdcMoore  := $(axilCdcMooreOut (quartz| inp.memCdcSt))
      let periCdcMoore := $(axilCdcMooreOut (quartz| inp.periCdcSt))
      -- `mem_filter` (bio_bdma.sv:1295-1343)
      let memCfg := $(mkMemFilterCfg (quartz| inp.filter_base) (quartz| inp.filter_bounds)
        (quartz| inp.mem_gutter) (quartz| inp.disable_filter_mem))
      let memFilt := filtFn({ s := memCdcMoore.m, m := inp.axim_rsp, cfg := memCfg : AxilFilterIn })
      -- `peri_filter` (bio_bdma.sv:1431-1479): wired to `disable_filter_mem` in silicon!
      let periCfg := $(mkPeriFilterCfg (quartz| inp.filter_base) (quartz| inp.filter_bounds)
        (quartz| inp.peri_gutter) (quartz| inp.disable_filter_mem))
      let periFilt := filtFn({
        s := periCdcMoore.m, m := inp.bridge_cut_in.axiRsp, cfg := periCfg : AxilFilterIn
      })
      -- Step `mem_cdc` and `peri_cdc` (dual-clock & async-reset handled inside `qAxilCdc`)
      let memCdcIn : AxilCdcIn := {
        ticks   := cdcTks,
        clkmode := inp.clocking_mode,
        s       := { s_rst := rst, s := inp.mem_axil_req },
        m       := { m_rst := rst, m := memFilt.s }
      }
      let periCdcIn : AxilCdcIn := {
        ticks   := cdcTks,
        clkmode := inp.clocking_mode,
        s       := { s_rst := rst, s := inp.peri_axil_req },
        m       := { m_rst := rst, m := periFilt.s }
      }
      let (memCdcNext, _)  := cdcFn((inp.memCdcSt, memCdcIn))
      let (periCdcNext, _) := cdcFn((inp.periCdcSt, periCdcIn))
      -- `HclkGlue` (`ahb_size_bodge`, `axi_aw_bodge`, `axim`/`ahbm` sideband tie-offs)
      let hclkOut := hclkFn({
        peri_cdc_axil_aw_addr := periFilt.m.aw.addr,
        peri_cdc_axil_w_strb  := periFilt.m.w.strb,
        ahbm_hready           := inp.ahbm_in.hready : HclkGlueIn
      })
      let aximSb : AximMasterSidebandOut := {
        awid     := hclkOut.axim_awid,
        awlen    := hclkOut.axim_awlen,
        awsize   := hclkOut.axim_awsize,
        awburst  := hclkOut.axim_awburst,
        awlock   := hclkOut.axim_awlock,
        awcache  := hclkOut.axim_awcache,
        awmaster := false,
        awinner  := 0#4,
        awshare  := false,
        awsparse := hclkOut.axim_awsparse,
        awuser   := hclkOut.axim_awuser,
        wlast    := hclkOut.axim_wlast,
        wuser    := hclkOut.axim_wuser,
        wid      := hclkOut.axim_wid,
        arid     := hclkOut.axim_arid,
        arlen    := hclkOut.axim_arlen,
        arsize   := hclkOut.axim_arsize,
        arburst  := hclkOut.axim_arburst,
        arlock   := hclkOut.axim_arlock,
        arcache  := hclkOut.axim_arcache,
        armaster := false,
        arinner  := 0#4,
        arshare  := false,
        aruser   := hclkOut.axim_aruser
      }
      let aximOut : AximMasterOut := { axil := memFilt.m, sideband := aximSb }
      -- Fabricated silicon leaves `peri_axi2ahb.HSIZE[2]` unconnected (`FRONTEND_NOTES.md:194,
      -- 207`), so top-level `ahbm_hsize[2]` is masked to `0` under 0-default netlist lowering.
      let ahbmCmd : BridgeAhbCmd := {
        inp.bridge_cut_in.ahbCmd with
          hsize := inp.bridge_cut_in.ahbCmd.hsize &&& 0b011#3
      }
      let ahbmOut : AhbmMasterOut := {
        cmd         := ahbmCmd,
        hprot       := hclkOut.ahbm_hprot,
        hmaster     := hclkOut.ahbm_hmaster,
        hmasterlock := hclkOut.ahbm_hmasterlock,
        hreadym     := hclkOut.ahbm_hreadym,
        hauser      := hclkOut.ahbm_hauser,
        hwuser      := hclkOut.ahbm_hwuser,
        hsel        := hclkOut.ahbm_hsel
      }
      let bridgeOut : BridgeCutOut := {
        nSYSRESET := inp.reset_n,
        awaddr    := hclkOut.axi_aw_bodge,
        awsize    := hclkOut.bridge_awsize,
        awvalid   := periFilt.m.aw.valid,
        wdata     := periFilt.m.w.data,
        wstrb     := periFilt.m.w.strb,
        wvalid    := periFilt.m.w.valid,
        bready    := periFilt.m.bready,
        araddr    := periFilt.m.ar.addr,
        arsize    := hclkOut.bridge_arsize,
        arvalid   := periFilt.m.ar.valid,
        rready    := periFilt.m.rready,
        hready    := inp.ahbm_in.hready,
        hrdata    := inp.ahbm_in.hrdata,
        hresp     := inp.ahbm_in.hresp
      }
      { memCdcSt       := memCdcNext,
        periCdcSt      := periCdcNext,
        axim           := aximOut,
        ahbm           := ahbmOut,
        bridge_cut_out := bridgeOut })

/-! ## 5. O(1) Modular Well-Formedness Certificates (`<= std3`) -/

theorem coreAsyncRstFn_wf : QFns.Wf coreAsyncRstFn := by
  intro var1 var2 fn1 fn2
  dsimp only [coreAsyncRstFn]
  fast_quartz_wf

theorem crossbarAsyncRstFn_wf : QFns.Wf crossbarAsyncRstFn := by
  intro var1 var2 fn1 fn2
  dsimp only [crossbarAsyncRstFn]
  fast_quartz_wf

theorem sharedAclkAsyncRstFn_wf : QFns.Wf sharedAclkAsyncRstFn := by
  intro var1 var2 fn1 fn2
  dsimp only [sharedAclkAsyncRstFn]
  fast_quartz_wf

theorem pclkGlueAsyncRstFn_wf : QFns.Wf pclkGlueAsyncRstFn := by
  intro var1 var2 fn1 fn2
  dsimp only [pclkGlueAsyncRstFn]
  fast_quartz_wf

theorem crossbarMooreOutFn_wf : QFns.Wf crossbarMooreOutFn := by
  intro var1 var2 fn1 fn2
  dsimp only [crossbarMooreOutFn]
  fast_quartz_wf

theorem bioDmareqStatFn_wf : QFns.Wf bioDmareqStatFn := by
  intro var1 var2 fn1 fn2
  dsimp only [bioDmareqStatFn]
  fast_quartz_wf

theorem stepDividers4Fn_wf : QFns.Wf stepDividers4Fn := by
  intro var1 var2 fn1 fn2
  dsimp only [stepDividers4Fn]
  refine FastWf.QFnsRel.bindClosed qPioDivider_wf.1 fun _ _ => ?_
  fast_quartz_wf

private theorem bindClosed3
    {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γf : QFnCtx fn1 fn2}
    {fa1 fb1 fa2 fb2 fa3 fb3 a b : QType}
    {sub1 : ∀ var fn, QFns var fn fa1 fb1} (h1 : QFns.Wf sub1)
    {sub2 : ∀ var fn, QFns var fn fa2 fb2} (h2 : QFns.Wf sub2)
    {sub3 : ∀ var fn, QFns var fn fa3 fb3} (h3 : QFns.Wf sub3)
    {k1 : fn1 fa1 fb1 → fn1 fa2 fb2 → fn1 fa3 fb3 → QFns var1 fn1 a b}
    {k2 : fn2 fa1 fb1 → fn2 fa2 fb2 → fn2 fa3 fb3 → QFns var2 fn2 a b}
    (hk : ∀ f1₁ f1₂ f2₁ f2₂ f3₁ f3₂,
      QFnsRel
        (⟨(fa3, fb3), (f3₁, f3₂)⟩ :: ⟨(fa2, fb2), (f2₁, f2₂)⟩ ::
         ⟨(fa1, fb1), (f1₁, f1₂)⟩ :: Γf)
        (k1 f1₁ f2₁ f3₁) (k2 f1₂ f2₂ f3₂)) :
    QFnsRel Γf
      (bindQFns (sub1 var1 fn1) fun f1 => bindQFns (sub2 var1 fn1) fun f2 =>
       bindQFns (sub3 var1 fn1) fun f3 => k1 f1 f2 f3)
      (bindQFns (sub1 var2 fn2) fun f1 => bindQFns (sub2 var2 fn2) fun f2 =>
       bindQFns (sub3 var2 fn2) fun f3 => k2 f1 f2 f3) :=
  QFnsRel.bindClosed h1 fun _ _ => QFnsRel.bindClosed h2 fun _ _ =>
  QFnsRel.bindClosed h3 fun _ _ => hk _ _ _ _ _ _

private theorem bindClosed4
    {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γf : QFnCtx fn1 fn2}
    {fa1 fb1 fa2 fb2 fa3 fb3 fa4 fb4 a b : QType}
    {sub1 : ∀ var fn, QFns var fn fa1 fb1} (h1 : QFns.Wf sub1)
    {sub2 : ∀ var fn, QFns var fn fa2 fb2} (h2 : QFns.Wf sub2)
    {sub3 : ∀ var fn, QFns var fn fa3 fb3} (h3 : QFns.Wf sub3)
    {sub4 : ∀ var fn, QFns var fn fa4 fb4} (h4 : QFns.Wf sub4)
    {k1 : fn1 fa1 fb1 → fn1 fa2 fb2 → fn1 fa3 fb3 → fn1 fa4 fb4 → QFns var1 fn1 a b}
    {k2 : fn2 fa1 fb1 → fn2 fa2 fb2 → fn2 fa3 fb3 → fn2 fa4 fb4 → QFns var2 fn2 a b}
    (hk : ∀ f1₁ f1₂ f2₁ f2₂ f3₁ f3₂ f4₁ f4₂,
      QFnsRel
        (⟨(fa4, fb4), (f4₁, f4₂)⟩ :: ⟨(fa3, fb3), (f3₁, f3₂)⟩ ::
         ⟨(fa2, fb2), (f2₁, f2₂)⟩ :: ⟨(fa1, fb1), (f1₁, f1₂)⟩ :: Γf)
        (k1 f1₁ f2₁ f3₁ f4₁) (k2 f1₂ f2₂ f3₂ f4₂)) :
    QFnsRel Γf
      (bindQFns (sub1 var1 fn1) fun f1 => bindQFns (sub2 var1 fn1) fun f2 =>
       bindQFns (sub3 var1 fn1) fun f3 => bindQFns (sub4 var1 fn1) fun f4 => k1 f1 f2 f3 f4)
      (bindQFns (sub1 var2 fn2) fun f1 => bindQFns (sub2 var2 fn2) fun f2 =>
       bindQFns (sub3 var2 fn2) fun f3 => bindQFns (sub4 var2 fn2) fun f4 => k2 f1 f2 f3 f4) :=
  QFnsRel.bindClosed h1 fun _ _ => QFnsRel.bindClosed h2 fun _ _ =>
  QFnsRel.bindClosed h3 fun _ _ => QFnsRel.bindClosed h4 fun _ _ => hk _ _ _ _ _ _ _ _

theorem stepCoreSliceFn_wf : QFns.Wf stepCoreSliceFn := by
  intro var1 var2 fn1 fn2
  dsimp only [stepCoreSliceFn, mkBioramTrim]
  refine bindClosed4 qPicoRv32_wf.1 coreAsyncRstFn_wf qPerCoreGlue_wf.1 qImemRam_wf.1
    fun _ _ _ _ _ _ _ _ => ?_
  fast_quartz_wf

theorem stepCoresAndGlue4Fn_wf : QFns.Wf stepCoresAndGlue4Fn := by
  intro var1 var2 fn1 fn2
  dsimp only [stepCoresAndGlue4Fn, mkCoreSliceIn]
  refine FastWf.QFnsRel.bindClosed stepCoreSliceFn_wf fun _ _ => ?_
  fast_quartz_wf

theorem stepFifos4Fn_wf : QFns.Wf stepFifos4Fn := by
  intro var1 var2 fn1 fn2
  dsimp only [stepFifos4Fn]
  refine FastWf.QFnsRel.bindClosed qRegFifo_wf.1 fun _ _ => ?_
  fast_quartz_wf

theorem stepHostAxilTailFn_wf : QFns.Wf stepHostAxilTailFn := by
  intro var1 var2 fn1 fn2
  dsimp only [stepHostAxilTailFn, axilCdcMooreOut,
    Axil.CdcWr.axilCdcWrMooreOut, Axil.CdcRd.axilCdcRdMooreOut,
    mkMemFilterCfg, mkPeriFilterCfg]
  refine bindClosed3 qAxilCdc_wf.1 qAxilFilter_wf qHclkGlue_wf fun _ _ _ _ _ _ => ?_
  fast_quartz_wf

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaWiring
