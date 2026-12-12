/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ApbSfr
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBank
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Prims
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PerCoreGlue
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.SharedAclkGlue
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PclkGlue
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaTypes
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaWiring
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaSfrProps
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaProps
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

/-!
# Leaf O(N) Enabled-Core IMEM Non-Interference Lemmas
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.TopImemNiLeaf`)

Zero-`qupd`, zero-large-`rcases`, parametric O(N) non-interference lemmas for the four subsystems
touched by the host-APB-to-IMEM datapath inside `qBioBdma`:
1. `qPerCoreGlue` (`perCoreGlue_enabled_spec`, `perCoreGlue_enabled_ni`,
   `perCoreGlue_enSync_keep_one`).
2. `stepCoreSliceFn` & `stepCoresAndGlue4Fn` (`stepCoreSliceFn_enabled_ni`,
   `stepCoreSliceFn_enSync_keep_one`, `stepCoresAndGlue4Fn_enabled_ni`).
3. `qPclkGlue` (`pclkGlue_indep_hostMemRdata`).
4. `qSharedAclkGlue` (`sharedAclkGlue_indep_hostMemRd`).

Strictly Tier-0 (`<= std3`, zero `sorry`, zero `@[simp]` on step functions).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ApbSfr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Prims
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.HostSyncGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.FifoEventGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.GpioGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.DmaArbGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PerCoreGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.SharedAclkGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PclkGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaTypes
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaWiring
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaSfrProps
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaProps

public section

/-! ## 1. Fieldwise Non-Interference Equivalence Relations (Zero `qupd`, Zero Large `rcases`) -/

/-- Agreement of two `PerCoreGlueState` values on all core-side flip-flops (allowing all 13
host-APB-to-IMEM synchronizer registers `psel_sync0..host_mem_wdata` to differ arbitrarily). -/
@[expose] def PerCoreGlueCoreEq (p1 p2 : PerCoreGlueState.qtype.interp) : Prop :=
  qget(p1.quantum) = qget(p2.quantum) ∧
  qget(p1.extclk_selected_q) = qget(p2.extclk_selected_q) ∧
  qget(p1.host_mem_rdata_capture) = qget(p2.host_mem_rdata_capture) ∧
  qget(p1.ext_addr) = qget(p2.ext_addr) ∧
  qget(p1.mem_valid_d) = qget(p2.mem_valid_d) ∧
  qget(p1.dead_cycle) = qget(p2.dead_cycle) ∧
  qget(p1.en_sync) = qget(p2.en_sync) ∧
  qget(p1.core_clk_count) = qget(p2.core_clk_count)

/-- Agreement of two `PerCoreGlueIn` bundles on all 26 non-APB fields. -/
private def PerCoreGlueInCoreEq (i1 i2 : PerCoreGlueIn.qtype.interp) : Prop :=
  qget(i1.reset_n) = qget(i2.reset_n) ∧
  qget(i1.cmatpg) = qget(i2.cmatpg) ∧
  qget(i1.ctl_action_sync) = qget(i2.ctl_action_sync) ∧
  qget(i1.en) = qget(i2.en) ∧
  qget(i1.use_extclk_aclk) = qget(i2.use_extclk_aclk) ∧
  qget(i1.extclk_gpio_aclk) = qget(i2.extclk_gpio_aclk) ∧
  qget(i1.gpio_in_sync1) = qget(i2.gpio_in_sync1) ∧
  qget(i1.penable) = qget(i2.penable) ∧
  qget(i1.quanta_halt) = qget(i2.quanta_halt) ∧
  qget(i1.mach_regfifo_rd) = qget(i2.mach_regfifo_rd) ∧
  qget(i1.mach_regfifo_wr) = qget(i2.mach_regfifo_wr) ∧
  qget(i1.regfifo_readable) = qget(i2.regfifo_readable) ∧
  qget(i1.regfifo_writable) = qget(i2.regfifo_writable) ∧
  qget(i1.stalling_for_event) = qget(i2.stalling_for_event) ∧
  qget(i1.mem_valid) = qget(i2.mem_valid) ∧
  qget(i1.mem_addr) = qget(i2.mem_addr) ∧
  qget(i1.mem_wdata) = qget(i2.mem_wdata) ∧
  qget(i1.mem_wstrb) = qget(i2.mem_wstrb) ∧
  qget(i1.mem_la_addr) = qget(i2.mem_la_addr) ∧
  qget(i1.ram_rd_data) = qget(i2.ram_rd_data)

/-- Agreement of two `CoreSliceIn` bundles on all 28 fields other than `apbs_imem`, `pcGlueSt`. -/
private def CoreSliceInCoreEq (i1 i2 : CoreSliceIn.qtype.interp) : Prop :=
  qget(i1.core_id) = qget(i2.core_id) ∧
  qget(i1.tick_aclk) = qget(i2.tick_aclk) ∧
  qget(i1.tick_aclk_neg) = qget(i2.tick_aclk_neg) ∧
  qget(i1.reset_n) = qget(i2.reset_n) ∧
  qget(i1.cmatpg) = qget(i2.cmatpg) ∧
  qget(i1.ctl_action_sync) = qget(i2.ctl_action_sync) ∧
  qget(i1.en) = qget(i2.en) ∧
  qget(i1.clkdiv_restart) = qget(i2.clkdiv_restart) ∧
  qget(i1.a_restart) = qget(i2.a_restart) ∧
  qget(i1.use_extclk_aclk) = qget(i2.use_extclk_aclk) ∧
  qget(i1.extclk_gpio_aclk) = qget(i2.extclk_gpio_aclk) ∧
  qget(i1.gpio_in_sync1) = qget(i2.gpio_in_sync1) ∧
  qget(i1.gpio_in_maybe_snapped) = qget(i2.gpio_in_maybe_snapped) ∧
  qget(i1.aggregated_events) = qget(i2.aggregated_events) ∧
  qget(i1.penable) = qget(i2.penable) ∧
  qget(i1.regfifo_rdata_0) = qget(i2.regfifo_rdata_0) ∧
  qget(i1.regfifo_rdata_1) = qget(i2.regfifo_rdata_1) ∧
  qget(i1.regfifo_rdata_2) = qget(i2.regfifo_rdata_2) ∧
  qget(i1.regfifo_rdata_3) = qget(i2.regfifo_rdata_3) ∧
  qget(i1.regfifo_readable) = qget(i2.regfifo_readable) ∧
  qget(i1.regfifo_writable) = qget(i2.regfifo_writable) ∧
  qget(i1.rbif_ramtrm) = qget(i2.rbif_ramtrm) ∧
  qget(i1.imem_rb_q) = qget(i2.imem_rb_q) ∧
  qget(i1.dma_ready) = qget(i2.dma_ready) ∧
  qget(i1.dma_owner) = qget(i2.dma_owner) ∧
  qget(i1.dma_rdata) = qget(i2.dma_rdata) ∧
  qget(i1.coreSt) = qget(i2.coreSt) ∧
  qget(i1.imemSt) = qget(i2.imemSt)

/-- Agreement of two `CoresAndGlue4In` bundles on all 24 fields other than `apbs_imem` and
`perCoreGlue`. -/
@[expose] def Cores4InCoreEq (i1 i2 : CoresAndGlue4In.qtype.interp) : Prop :=
  qget(i1.tick_aclk) = qget(i2.tick_aclk) ∧
  qget(i1.tick_aclk_neg) = qget(i2.tick_aclk_neg) ∧
  qget(i1.reset_n) = qget(i2.reset_n) ∧
  qget(i1.cmatpg) = qget(i2.cmatpg) ∧
  qget(i1.ctl_action_sync) = qget(i2.ctl_action_sync) ∧
  qget(i1.en) = qget(i2.en) ∧
  qget(i1.clkdiv_restart) = qget(i2.clkdiv_restart) ∧
  qget(i1.a_restart) = qget(i2.a_restart) ∧
  qget(i1.use_extclk_aclk) = qget(i2.use_extclk_aclk) ∧
  qget(i1.extclk_gpio_aclk) = qget(i2.extclk_gpio_aclk) ∧
  qget(i1.gpio_in_sync1) = qget(i2.gpio_in_sync1) ∧
  qget(i1.gpio_in_maybe_snapped) = qget(i2.gpio_in_maybe_snapped) ∧
  qget(i1.aggregated_events) = qget(i2.aggregated_events) ∧
  qget(i1.penable) = qget(i2.penable) ∧
  qget(i1.regfifo_rdata) = qget(i2.regfifo_rdata) ∧
  qget(i1.regfifo_readable) = qget(i2.regfifo_readable) ∧
  qget(i1.regfifo_writable) = qget(i2.regfifo_writable) ∧
  qget(i1.rbif_ramtrm) = qget(i2.rbif_ramtrm) ∧
  qget(i1.imem_rb_q) = qget(i2.imem_rb_q) ∧
  qget(i1.dma_ready) = qget(i2.dma_ready) ∧
  qget(i1.dma_owner) = qget(i2.dma_owner) ∧
  qget(i1.dma_rdata) = qget(i2.dma_rdata) ∧
  qget(i1.cores) = qget(i2.cores) ∧
  qget(i1.imemWrappers) = qget(i2.imemWrappers)

/-- Agreement of two `SharedAclkGlueState` values everywhere except `hostRdata`. -/
@[expose] def SharedAclkGlueEqExceptHostRdata (s1 s2 : SharedAclkGlueState.qtype.interp) : Prop :=
  qget(s1.hostSync) = qget(s2.hostSync) ∧
  qget(s1.dmaReq) = qget(s2.dmaReq) ∧
  qget(s1.event) = qget(s2.event) ∧
  qget(s1.gpio) = qget(s2.gpio) ∧
  qget(s1.dmaArb) = qget(s2.dmaArb)

/-- Agreement of two `SharedAclkGlueIn` bundles on all 49 core-side inputs (allowing `host_mem_rd`
and `host_mem_rdata_capture` to differ). -/
@[expose] def SharedAclkInCoreEq (i1 i2 : SharedAclkGlueIn.qtype.interp) : Prop :=
  qget(i1.reset_n) = qget(i2.reset_n) ∧
  qget(i1.cmatpg) = qget(i2.cmatpg) ∧
  qget(i1.hostSyncIn) = qget(i2.hostSyncIn) ∧
  qget(i1.dmareq) = qget(i2.dmareq) ∧
  qget(i1.cr_evmap) = qget(i2.cr_evmap) ∧
  qget(i1.push_sync) = qget(i2.push_sync) ∧
  qget(i1.push_alias_sync) = qget(i2.push_alias_sync) ∧
  qget(i1.pull_sync) = qget(i2.pull_sync) ∧
  qget(i1.pull_alias_sync) = qget(i2.pull_alias_sync) ∧
  qget(i1.host_event_set_valid) = qget(i2.host_event_set_valid) ∧
  qget(i1.host_event_clr_valid) = qget(i2.host_event_clr_valid) ∧
  qget(i1.do_fifo_clr_aclk) = qget(i2.do_fifo_clr_aclk) ∧
  qget(i1.host_event_set_valid_alias) = qget(i2.host_event_set_valid_alias) ∧
  qget(i1.host_event_clr_valid_alias) = qget(i2.host_event_clr_valid_alias) ∧
  qget(i1.en_sync) = qget(i2.en_sync) ∧
  qget(i1.penable) = qget(i2.penable) ∧
  qget(i1.mach_regfifo_wr) = qget(i2.mach_regfifo_wr) ∧
  qget(i1.mach_regfifo_rd) = qget(i2.mach_regfifo_rd) ∧
  qget(i1.mach_regfifo_wdata) = qget(i2.mach_regfifo_wdata) ∧
  qget(i1.regfifo_level) = qget(i2.regfifo_level) ∧
  qget(i1.event_set) = qget(i2.event_set) ∧
  qget(i1.event_set_valid) = qget(i2.event_set_valid) ∧
  qget(i1.event_clr) = qget(i2.event_clr) ∧
  qget(i1.event_clr_valid) = qget(i2.event_clr_valid) ∧
  qget(i1.bio_gpio_pi) = qget(i2.bio_gpio_pi) ∧
  qget(i1.out_invert) = qget(i2.out_invert) ∧
  qget(i1.oe_invert) = qget(i2.oe_invert) ∧
  qget(i1.in_invert) = qget(i2.in_invert) ∧
  qget(i1.sync_bypass) = qget(i2.sync_bypass) ∧
  qget(i1.snap_output_to_quantum) = qget(i2.snap_output_to_quantum) ∧
  qget(i1.snap_output_to_which) = qget(i2.snap_output_to_which) ∧
  qget(i1.snap_input_to_quantum) = qget(i2.snap_input_to_quantum) ∧
  qget(i1.snap_input_to_which) = qget(i2.snap_input_to_which) ∧
  qget(i1.gpio_set) = qget(i2.gpio_set) ∧
  qget(i1.gpio_clr) = qget(i2.gpio_clr) ∧
  qget(i1.gpdir_set) = qget(i2.gpdir_set) ∧
  qget(i1.gpdir_clr) = qget(i2.gpdir_clr) ∧
  qget(i1.gpio_set_valid) = qget(i2.gpio_set_valid) ∧
  qget(i1.gpio_clr_valid) = qget(i2.gpio_clr_valid) ∧
  qget(i1.gpdir_set_valid) = qget(i2.gpdir_set_valid) ∧
  qget(i1.gpdir_clr_valid) = qget(i2.gpdir_clr_valid) ∧
  qget(i1.mem_valid) = qget(i2.mem_valid) ∧
  qget(i1.mem_ready) = qget(i2.mem_ready) ∧
  qget(i1.ext_addr) = qget(i2.ext_addr) ∧
  qget(i1.mem_instr) = qget(i2.mem_instr) ∧
  qget(i1.mem_addr) = qget(i2.mem_addr) ∧
  qget(i1.mem_wdata) = qget(i2.mem_wdata) ∧
  qget(i1.mem_wstrb) = qget(i2.mem_wstrb) ∧
  qget(i1.dma_ready) = qget(i2.dma_ready)

/-- Zero-`qupd` fieldwise equality on all 29 outputs of `CoresAndGlue4Out` except `perCoreGlue`
and `host_mem_rd`. -/
@[expose] def Cores4OutEqExceptPcHmr (o1 o2 : CoresAndGlue4Out.qtype.interp) : Prop :=
  qget(o1.cores) = qget(o2.cores) ∧
  qget(o1.imemWrappers) = qget(o2.imemWrappers) ∧
  qget(o1.en_sync) = qget(o2.en_sync) ∧
  qget(o1.mach_regfifo_wr) = qget(o2.mach_regfifo_wr) ∧
  qget(o1.mach_regfifo_rd) = qget(o2.mach_regfifo_rd) ∧
  qget(o1.mach_regfifo_wdata) = qget(o2.mach_regfifo_wdata) ∧
  qget(o1.event_set) = qget(o2.event_set) ∧
  qget(o1.event_set_valid) = qget(o2.event_set_valid) ∧
  qget(o1.event_clr) = qget(o2.event_clr) ∧
  qget(o1.event_clr_valid) = qget(o2.event_clr_valid) ∧
  qget(o1.gpio_set) = qget(o2.gpio_set) ∧
  qget(o1.gpio_clr) = qget(o2.gpio_clr) ∧
  qget(o1.gpdir_set) = qget(o2.gpdir_set) ∧
  qget(o1.gpdir_clr) = qget(o2.gpdir_clr) ∧
  qget(o1.gpio_set_valid) = qget(o2.gpio_set_valid) ∧
  qget(o1.gpio_clr_valid) = qget(o2.gpio_clr_valid) ∧
  qget(o1.gpdir_set_valid) = qget(o2.gpdir_set_valid) ∧
  qget(o1.gpdir_clr_valid) = qget(o2.gpdir_clr_valid) ∧
  qget(o1.mem_valid) = qget(o2.mem_valid) ∧
  qget(o1.mem_ready) = qget(o2.mem_ready) ∧
  qget(o1.ext_addr) = qget(o2.ext_addr) ∧
  qget(o1.mem_instr) = qget(o2.mem_instr) ∧
  qget(o1.mem_addr) = qget(o2.mem_addr) ∧
  qget(o1.mem_wdata) = qget(o2.mem_wdata) ∧
  qget(o1.mem_wstrb) = qget(o2.mem_wstrb) ∧
  qget(o1.host_mem_rdata_capture) = qget(o2.host_mem_rdata_capture) ∧
  qget(o1.rbif_ramrdata) = qget(o2.rbif_ramrdata) ∧
  qget(o1.imem_cmd) = qget(o2.imem_cmd) ∧
  qget(o1.imem_trim) = qget(o2.imem_trim)

/-- Zero-`qupd` equality on all 11 outputs of `SharedAclkGlueOut` read by `bioBdmaStepFnOf`. -/
@[expose] def SharedAclkOutEqCore (o1 o2 : SharedAclkGlueOut.qtype.interp) : Prop :=
  qget(o1.fifo_reset) = qget(o2.fifo_reset) ∧
  qget(o1.regfifo_wdata) = qget(o2.regfifo_wdata) ∧
  qget(o1.regfifo_we) = qget(o2.regfifo_we) ∧
  qget(o1.regfifo_re) = qget(o2.regfifo_re) ∧
  qget(o1.bio_gpio_po) = qget(o2.bio_gpio_po) ∧
  qget(o1.bio_gpio_oe) = qget(o2.bio_gpio_oe) ∧
  qget(o1.adapter_mem_valid) = qget(o2.adapter_mem_valid) ∧
  qget(o1.adapter_mem_instr) = qget(o2.adapter_mem_instr) ∧
  qget(o1.adapter_mem_addr) = qget(o2.adapter_mem_addr) ∧
  qget(o1.adapter_mem_wdata) = qget(o2.adapter_mem_wdata) ∧
  qget(o1.adapter_mem_wstrb) = qget(o2.adapter_mem_wstrb)

abbrev cagPerCoreGlue (r : CoresAndGlue4Out.qtype.interp) := qget(r.perCoreGlue)

/-! ## 2. `qPerCoreGlue` Enabled-Core Spec & Non-Interference (Zero Large `rcases`) -/

private theorem bv1_and0_or (a b : BitVec 1) :
    (a ||| (b &&& BitVec.ofBool ((1#1 : BitVec 1) == 0#1))) = a := by
  revert a b; decide

private def pcEnabledCoreNext (st : PerCoreGlueState.qtype.interp)
    (inp : PerCoreGlueIn.qtype.interp) :
    BitVec 1 × BitVec 1 × BitVec 32 × BitVec 1 × BitVec 1 × BitVec 1 × BitVec 1 × BitVec 30 :=
  let extclkSel :=
    (qget(inp.gpio_in_sync1) >>> qget(inp.extclk_gpio_aclk).zeroExtend 32).extractLsb' 0 1
  let qNext := if qget(inp.use_extclk_aclk) != 0#1 then
      extclkSel &&& BitVec.ofBool (qget(st.extclk_selected_q) == 0#1) else qget(inp.penable)
  let extLa := BitVec.ofBool (BitVec.ofBool (qget(inp.mem_la_addr).extractLsb' 28 4 == 0#4) == 0#1)
  let mRdy := qget(st.mem_valid_d) &&&
      (BitVec.ofBool (qget(st.dead_cycle) == 0#1) &&& qget(inp.mem_valid))
  let mvDNext := (qget(inp.mem_valid) &&& BitVec.ofBool (qget(st.ext_addr) == 0#1)) |||
      (qget(inp.quanta_halt) &&& qget(st.mem_valid_d))
  let dcNext := qget(st.mem_valid_d) &&& mRdy
  let enNext := if BitVec.ofBool (qget(inp.reset_n) == 0#1) != 0#1 then 0#1
      else if qget(inp.ctl_action_sync) != 0#1 then qget(inp.en) else 1#1
  let clkNext := qget(st.core_clk_count) + 1#30
  (qNext, extclkSel, qget(inp.ram_rd_data), extLa, mvDNext, dcNext, enNext, clkNext)

private def pcEnabledCoreOut (st : PerCoreGlueState.qtype.interp)
    (inp : PerCoreGlueIn.qtype.interp) :
    BitVec 1 × BitVec 1 × BitVec 1 × BitVec 1 × BitVec 10 × BitVec 32 × BitVec 1 × BitVec 1 ×
      BitVec 4 × BitVec 32 :=
  let fRdS := BitVec.ofBool (BitVec.ofBool
      ((qget(inp.mach_regfifo_rd) &&& ~~~qget(inp.regfifo_readable)) == 0#4) == 0#1)
  let fWrS := BitVec.ofBool (BitVec.ofBool
      ((qget(inp.mach_regfifo_wr) &&& ~~~qget(inp.regfifo_writable)) == 0#4) == 0#1)
  let stall := (qget(inp.quanta_halt) &&& BitVec.ofBool (qget(st.quantum) == 0#1)) |||
      (fRdS ||| (fWrS ||| (qget(inp.stalling_for_event) ||| 0#1)))
  let clkEn := BitVec.ofBool (stall == 0#1) ||| qget(inp.cmatpg)
  let cWrEn := BitVec.ofBool (BitVec.ofBool (qget(inp.mem_wstrb) == 0#4) == 0#1) &&&
      qget(inp.mem_valid)
  let mRdy := qget(st.mem_valid_d) &&&
      (BitVec.ofBool (qget(st.dead_cycle) == 0#1) &&& qget(inp.mem_valid))
  let imWrN := BitVec.ofBool
      ((cWrEn &&& (BitVec.ofBool (qget(st.ext_addr) == 0#1) ||| 0#1)) == 0#1)
  let imCeN := BitVec.ofBool (qget(inp.mem_valid) == 0#1)
  (clkEn, 1#1, qget(st.ext_addr), mRdy, qget(inp.mem_addr).extractLsb' 2 10, qget(inp.mem_wdata),
    imWrN, imCeN, ~~~qget(inp.mem_wstrb), qget(st.host_mem_rdata_capture))

private abbrev pcCoreNextTuple (n : PerCoreGlueState.qtype.interp) :=
  (qget(n.quantum), qget(n.extclk_selected_q), qget(n.host_mem_rdata_capture),
   qget(n.ext_addr), qget(n.mem_valid_d), qget(n.dead_cycle), qget(n.en_sync),
   qget(n.core_clk_count))

private abbrev pcCoreOutTuple (o : PerCoreGlueOut.qtype.interp) :=
  (qget(o.core_clk_en), qget(o.en_sync), qget(o.ext_addr), qget(o.mem_ready),
   qget(o.ram_addr), qget(o.ram_wr_data), qget(o.imem_wr_n), qget(o.imem_ce_n),
   qget(o.imem_wr_mask_n), qget(o.host_mem_rdata_capture))

private theorem perCoreGlue_enabled_spec (st : PerCoreGlueState.qtype.interp)
    (inp : PerCoreGlueIn.qtype.interp) (hEn : pcEnSync st = 1#1) :
    let r := qPerCoreGlue.stepFn st inp
    pcCoreNextTuple r.1 = pcEnabledCoreNext st inp ∧
    pcCoreOutTuple r.2 = pcEnabledCoreOut st inp := by
  dsimp only [QSeqModule.stepFn, qPerCoreGlue, mkSeq, perCoreGlueStepFn, stepPerCoreGlue,
    qIcgEnable, QFns.interp]
  apply qPeel (fun res : (QType.pair PerCoreGlueState.qtype PerCoreGlueOut.qtype).interp =>
    pcCoreNextTuple res.1 = pcEnabledCoreNext st inp ∧
    pcCoreOutTuple res.2 = pcEnabledCoreOut st inp)
  intro Q hQ
  refine qFst fun st_ hSt => qSnd fun inp_ hInp =>
    qLet fun extSel hExt => qLet fun fRdS hFRdS => qLet fun fWrS hFWrS => qLet fun stall hStall =>
    qLet fun qNext hQNext => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qLet fun imMode hImMode => qLet fun cWrEn hCWrEn =>
    qLet fun ramWrEn hRWe => qLet fun ramWrMask hRWm =>
    qLet fun ramWrData hRWd => qLet fun ramAddr hRAd =>
    qLet fun imWrN hIWrN => qLet fun imWmN hIWmN => qLet fun imCeN hICeN =>
    qLet fun extLa hExtLa => qLet fun mRdy hMRdy => qSL fun _ => qSL fun _ =>
    qLet fun mvDN hMvD => qLet fun dcN hDc => qLet fun enN hEnN => qLet fun clkN hClkN =>
    qSL fun _ => qSL fun _ => qLet fun clkEn hClkEn =>
    qBind fun st' hSt' => qBind fun out hOut => ?_
  apply hQ
  have hSt'1 : st_ = st := hSt; clear hSt; subst st_
  have hInp'1 : inp_ = inp := hInp; clear hInp; subst inp_
  have hEn' : qget(st.en_sync) = 1#1 := hEn
  have hIm1 : imMode = 1#1 := hImMode.trans hEn'
  have hRWe' : ramWrEn = cWrEn := by rw [hRWe, hIm1]; rfl
  have hRWm' : ramWrMask = qget(inp.mem_wstrb) := by rw [hRWm, hIm1]; rfl
  have hRWd' : ramWrData = qget(inp.mem_wdata) := by rw [hRWd, hIm1]; rfl
  have hRAd' : ramAddr = qget(inp.mem_addr).extractLsb' 2 10 := by rw [hRAd, hIm1]; rfl
  have hIWrN' : imWrN = BitVec.ofBool
      ((cWrEn &&& (BitVec.ofBool (qget(st.ext_addr) == 0#1) ||| 0#1)) == 0#1) := by
    rw [hIWrN, hRWe', hIm1]; rfl
  have hIWmN' : imWmN = ~~~qget(inp.mem_wstrb) := by rw [hIWmN, hRWm']; rfl
  have hICeN' : imCeN = BitVec.ofBool (qget(inp.mem_valid) == 0#1) := by
    have h : imCeN = BitVec.ofBool ((qget(inp.mem_valid) |||
        (qget(st.psel_sync1) &&& BitVec.ofBool (imMode == 0#1))) == 0#1) := hICeN
    rw [h, hIm1, bv1_and0_or]
  have hEnN' : enN = (if BitVec.ofBool (qget(inp.reset_n) == 0#1) != 0#1 then 0#1
      else if qget(inp.ctl_action_sync) != 0#1 then qget(inp.en) else 1#1) := by
    have h : enN = (if BitVec.ofBool (qget(inp.reset_n) == 0#1) != 0#1 then 0#1
        else if qget(inp.ctl_action_sync) != 0#1 then qget(inp.en) else qget(st.en_sync)) := hEnN
    rw [h, hEn']
  have hClkN' : clkN = qget(st.core_clk_count) + 1#30 := by
    have h : clkN = (if BitVec.ofBool (qget(st.en_sync) == 0#1) != 0#1 then 0#30
        else qget(st.core_clk_count) + 1#30) := hClkN
    rw [h, hEn']; rfl
  have hStall' : stall = ((qget(inp.quanta_halt) &&& BitVec.ofBool (qget(st.quantum) == 0#1)) |||
      (fRdS ||| (fWrS ||| (qget(inp.stalling_for_event) ||| 0#1)))) := by
    have h : stall = ((qget(inp.quanta_halt) &&& BitVec.ofBool (qget(st.quantum) == 0#1)) |||
        (fRdS ||| (fWrS ||| (qget(inp.stalling_for_event) |||
          BitVec.ofBool (qget(st.en_sync) == 0#1))))) := hStall
    rw [h, hEn']; rfl
  rw [hSt', hOut]
  dsimp only [QEExpr.interp, QExpr.interp, pcEnabledCoreNext, pcEnabledCoreOut]
  generalize PerCoreGlueState.qtype.default = dS
  rcases dS with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
  generalize PerCoreGlueOut.qtype.default = dO
  rcases dO with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
  dsimp only [pcCoreNextTuple, pcCoreOutTuple, QPath.upd, QPath.get, QType.structUpdAt,
    QType.structGetAt]
  dsimp only [QPath.get, QType.structGetAt] at hQNext hExt hExtLa hMvD hDc hMRdy hEnN' hClkN'
  dsimp only [QPath.get, QType.structGetAt] at hClkEn hStall' hFRdS hFWrS hEn' hRAd' hRWd' hIWrN'
  dsimp only [QPath.get, QType.structGetAt] at hCWrEn hICeN' hIWmN'
  rw [hQNext, hExt, hExtLa, hMvD, hDc, hMRdy, hEnN', hClkN', hClkEn, hStall', hFRdS, hFWrS,
      hEn', hRAd', hRWd', hIWrN', hCWrEn, hICeN', hIWmN']
  exact ⟨rfl, rfl⟩

private theorem perCoreGlue_enabled_ni (st1 st2 : PerCoreGlueState.qtype.interp)
    (i1 i2 : PerCoreGlueIn.qtype.interp)
    (hEn : pcEnSync st1 = 1#1)
    (hSt : PerCoreGlueCoreEq st1 st2)
    (hIn : PerCoreGlueInCoreEq i1 i2) :
    let r1 := qPerCoreGlue.stepFn st1 i1
    let r2 := qPerCoreGlue.stepFn st2 i2
    PerCoreGlueCoreEq r1.1 r2.1 ∧
    pcCoreOutTuple r1.2 = pcCoreOutTuple r2.2 := by
  have hEn2 : pcEnSync st2 = 1#1 := hSt.2.2.2.2.2.2.1.symm.trans hEn
  have h1 := perCoreGlue_enabled_spec st1 i1 hEn
  have h2 := perCoreGlue_enabled_spec st2 i2 hEn2
  rcases hSt with ⟨s1, s2, s3, s4, s5, s6, _, s8⟩
  rcases hIn with ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17,
    e18, e19, e20⟩
  have hSameN : pcEnabledCoreNext st1 i1 = pcEnabledCoreNext st2 i2 := by
    dsimp only [pcEnabledCoreNext]
    rw [s2, s4, s5, s6, s8, e1, e3, e4, e5, e6, e7, e8, e9, e15, e19, e20]
  have hSameO : pcEnabledCoreOut st1 i1 = pcEnabledCoreOut st2 i2 := by
    dsimp only [pcEnabledCoreOut]
    rw [s1, s3, s4, s5, s6, e2, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18]
  have hN : pcCoreNextTuple (qPerCoreGlue.stepFn st1 i1).1 =
      pcCoreNextTuple (qPerCoreGlue.stepFn st2 i2).1 := h1.1.trans (hSameN.trans h2.1.symm)
  rcases Prod.mk.inj hN with ⟨n1, n23⟩; rcases Prod.mk.inj n23 with ⟨n2, n34⟩
  rcases Prod.mk.inj n34 with ⟨n3, n45⟩; rcases Prod.mk.inj n45 with ⟨n4, n56⟩
  rcases Prod.mk.inj n56 with ⟨n5, n67⟩; rcases Prod.mk.inj n67 with ⟨n6, n78⟩
  rcases Prod.mk.inj n78 with ⟨n7, n8⟩
  exact ⟨⟨n1, n2, n3, n4, n5, n6, n7, n8⟩, h1.2.trans (hSameO.trans h2.2.symm)⟩

theorem perCoreGlue_enSync_keep_one (st : PerCoreGlueState.qtype.interp)
    (inp : PerCoreGlueIn.qtype.interp)
    (hEn : pcEnSync st = 1#1) (hRN : qget(inp.reset_n) = 1#1) (hEnI : qget(inp.en) = 1#1) :
    pcEnSync (qPerCoreGlue.stepFn st inp).1 = 1#1 := by
  have hS := (perCoreGlue_enabled_spec st inp hEn).1
  have h7 : pcEnSync (qPerCoreGlue.stepFn st inp).1 =
      (if BitVec.ofBool (qget(inp.reset_n) == 0#1) != 0#1 then 0#1
       else if qget(inp.ctl_action_sync) != 0#1 then qget(inp.en) else 1#1) :=
    congrArg (fun t => t.2.2.2.2.2.2.1) hS
  rw [h7, hRN, hEnI]
  cases (qget(inp.ctl_action_sync) != 0#1) <;> rfl

/-! ## 3. `stepCoreSliceFn` & `stepCoresAndGlue4Fn` Parametric O(N) Non-Interference -/

@[expose] def coreSliceOfSteps (tkA tkAN ar rn cm : BitVec 1) (trm : BitVec 16) (rbq : BitVec 32)
    (cSt : PicoRv32State.qtype.interp) (pcSt : PerCoreGlueState.qtype.interp)
    (imSt : ImemRamState.qtype.interp)
    (cTup : (QType.pair PicoRv32State.qtype PicoRv32Out.qtype).interp)
    (pcTup : (QType.pair PerCoreGlueState.qtype PerCoreGlueOut.qtype).interp) :
    CoreSliceOut.qtype.interp :=
  let _pcOut : PerCoreGlueOut.qtype.interp := pcTup.2
  let coreRstn := (BitVec.ofBool (ar == 0#1) &&& rn) ||| cm
  let coreTick := tkA &&& qget(_pcOut.core_clk_en)
  let cNext :=
    if coreTick != 0#1 then cTup.1
    else if BitVec.ofBool (coreRstn == 0#1) != 0#1 then evalQFns coreAsyncRstFn cSt
    else cSt
  let pcNext := if tkA != 0#1 then pcTup.1 else pcSt
  let imemIn : ImemRamIn.qtype.interp :=
    (tkAN, qget(_pcOut.ram_addr), qget(_pcOut.ram_wr_data),
     qget(_pcOut.imem_wr_n), qget(_pcOut.imem_ce_n), qget(_pcOut.imem_wr_mask_n),
     trm, rbq, ())
  let imemTup := qImemRam.stepFn imSt imemIn
  let _imOut : ImemRamOut.qtype.interp := imemTup.2
  let imemObsCone : BitVec 32 :=
    ((((qget(_imOut.mem.cen).setWidth 32 ^^^ qget(_imOut.mem.gwen).setWidth 32) ^^^
        qget(_imOut.mem.wen)) ^^^ qget(_imOut.mem.a).setWidth 32) ^^^ qget(_imOut.mem.d)) ^^^
      trm.setWidth 32
  let imemNext : ImemRamState.qtype.interp :=
    if (cm &&& tkAN) != 0#1 then (imemObsCone, ()) else imemTup.1
  let imemTrim : Bioram1kx32Trim.qtype.interp :=
    (trm.extractLsb' 13 3, trm.extractLsb' 8 2, trm.extractLsb' 7 1, trm.extractLsb' 6 1,
     trm.extractLsb' 3 2, trm.extractLsb' 2 1, trm.extractLsb' 0 2, 1#1, ())
  (cNext, pcNext, imemNext, cTup.2, pcTup.2, imemTup.2, imemTrim, ())

private theorem coreSliceOfSteps_ni (tkA tkAN ar rn cm : BitVec 1) (trm : BitVec 16)
    (rbq : BitVec 32)
    (cSt : PicoRv32State.qtype.interp) (pcS1 pcS2 : PerCoreGlueState.qtype.interp)
    (imSt : ImemRamState.qtype.interp)
    (cTup : (QType.pair PicoRv32State.qtype PicoRv32Out.qtype).interp)
    (p1 p2 : (QType.pair PerCoreGlueState.qtype PerCoreGlueOut.qtype).interp)
    (hPc0 : PerCoreGlueCoreEq pcS1 pcS2)
    (hPc1 : PerCoreGlueCoreEq p1.1 p2.1)
    (hOut : pcCoreOutTuple p1.2 = pcCoreOutTuple p2.2) :
    let o1 := coreSliceOfSteps tkA tkAN ar rn cm trm rbq cSt pcS1 imSt cTup p1
    let o2 := coreSliceOfSteps tkA tkAN ar rn cm trm rbq cSt pcS2 imSt cTup p2
    o1.1 = o2.1 ∧
    PerCoreGlueCoreEq o1.2.1 o2.2.1 ∧
    o1.2.2.1 = o2.2.2.1 ∧
    o1.2.2.2.1 = o2.2.2.2.1 ∧
    qget(o1.pcGlueOut.en_sync) = qget(o2.pcGlueOut.en_sync) ∧
    qget(o1.pcGlueOut.mem_ready) = qget(o2.pcGlueOut.mem_ready) ∧
    qget(o1.pcGlueOut.ext_addr) = qget(o2.pcGlueOut.ext_addr) ∧
    qget(o1.pcGlueOut.host_mem_rdata_capture) = qget(o2.pcGlueOut.host_mem_rdata_capture) ∧
    o1.2.2.2.2.2.1 = o2.2.2.2.2.2.1 ∧
    o1.2.2.2.2.2.2.1 = o2.2.2.2.2.2.2.1 := by
  rcases p1 with ⟨p1s, p1o⟩; rcases p2 with ⟨p2s, p2o⟩
  rcases Prod.mk.inj hOut with ⟨e1, e23⟩; rcases Prod.mk.inj e23 with ⟨e2, e34⟩
  rcases Prod.mk.inj e34 with ⟨e3, e45⟩; rcases Prod.mk.inj e45 with ⟨e4, e56⟩
  rcases Prod.mk.inj e56 with ⟨e5, e67⟩; rcases Prod.mk.inj e67 with ⟨e6, e78⟩
  rcases Prod.mk.inj e78 with ⟨e7, e89⟩; rcases Prod.mk.inj e89 with ⟨e8, e90⟩
  rcases Prod.mk.inj e90 with ⟨e9, e10⟩
  dsimp only [coreSliceOfSteps]
  have hImEq :
      qImemRam.stepFn imSt (tkAN, qget(p1o.ram_addr), qget(p1o.ram_wr_data),
        qget(p1o.imem_wr_n), qget(p1o.imem_ce_n), qget(p1o.imem_wr_mask_n), trm, rbq, ()) =
      qImemRam.stepFn imSt (tkAN, qget(p2o.ram_addr), qget(p2o.ram_wr_data),
        qget(p2o.imem_wr_n), qget(p2o.imem_ce_n), qget(p2o.imem_wr_mask_n), trm, rbq, ()) :=
    congrArg (qImemRam.stepFn imSt) (by rw [e5, e6, e7, e8, e9])
  refine ⟨congrArg (fun b => if (tkA &&& b) != 0#1 then cTup.1
      else if BitVec.ofBool (((BitVec.ofBool (ar == 0#1) &&& rn) ||| cm) == 0#1) != 0#1 then
        evalQFns coreAsyncRstFn cSt else cSt) e1,
    ?_,
    congrArg (fun t : (QType.pair ImemRamState.qtype ImemRamOut.qtype).interp =>
      let _imOut : ImemRamOut.qtype.interp := t.2
      let obs : BitVec 32 :=
        ((((qget(_imOut.mem.cen).setWidth 32 ^^^ qget(_imOut.mem.gwen).setWidth 32) ^^^
            qget(_imOut.mem.wen)) ^^^ qget(_imOut.mem.a).setWidth 32) ^^^ qget(_imOut.mem.d)) ^^^
          trm.setWidth 32
      if (cm &&& tkAN) != 0#1 then (obs, ()) else t.1) hImEq,
    rfl, e2, e4, e3, e10, congrArg Prod.snd hImEq, rfl⟩
  cases (tkA != 0#1)
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hPc0
  · simp only [↓reduceIte]; exact hPc1

/-- Parametric closed-form unfolding of `stepCoreSliceFn` over an arbitrary core step function
`fCore`, preventing the kernel from ever unfolding `qPicoRv32.stepFn`. -/
@[expose] def coreSliceSpecOf
    (fCore : PicoRv32State.qtype.interp → PicoRv32In.qtype.interp →
      (QType.pair PicoRv32State.qtype PicoRv32Out.qtype).interp)
    (inp : CoreSliceIn.qtype.interp) : CoreSliceOut.qtype.interp :=
  let pcSt := qget(inp.pcGlueSt)
  let cSt := qget(inp.coreSt)
  let memReady :=
    qget(pcSt.mem_valid_d) &&& (BitVec.ofBool (qget(pcSt.dead_cycle) == 0#1) &&&
      qget(cSt.core.mem.mem_valid))
  let mergedReady :=
    if qget(pcSt.ext_addr) != 0#1 then
      qget(inp.dma_ready) &&& BitVec.ofBool (qget(inp.dma_owner) == qget(inp.core_id))
    else memReady
  let imemReadQ :=
    if qget(inp.cmatpg) != 0#1 then qget(inp.imemSt.undft_q) else qget(inp.imem_rb_q)
  let mergedRdata := if qget(pcSt.ext_addr) != 0#1 then qget(inp.dma_rdata) else imemReadQ
  let coreRstn :=
    (BitVec.ofBool (qget(inp.a_restart) == 0#1) &&& qget(inp.reset_n)) ||| qget(inp.cmatpg)
  let cIn : PicoRv32In.qtype.interp :=
    (coreRstn, mergedReady, mergedRdata,
     qget(inp.regfifo_rdata_0), qget(inp.regfifo_rdata_1),
     qget(inp.regfifo_rdata_2), qget(inp.regfifo_rdata_3),
     qget(inp.gpio_in_maybe_snapped), qget(inp.aggregated_events),
     qget(inp.core_id), qget(pcSt.core_clk_count), ())
  let cTup := fCore cSt cIn
  let _cOut : PicoRv32Out.qtype.interp := cTup.2
  let pcIn : PerCoreGlueIn.qtype.interp :=
    (qget(inp.core_id), qget(inp.reset_n), qget(inp.cmatpg), qget(inp.ctl_action_sync),
     qget(inp.en), qget(inp.clkdiv_restart), qget(inp.a_restart), qget(inp.use_extclk_aclk),
     qget(inp.extclk_gpio_aclk), qget(inp.gpio_in_sync1), qget(inp.penable),
     qget(_cOut.quanta_halt), qget(_cOut.regfifo_rd), qget(_cOut.regfifo_wr),
     qget(inp.regfifo_readable), qget(inp.regfifo_writable), qget(_cOut.stalling_for_event),
     qget(inp.apbs_imem.psel), qget(inp.apbs_imem.pwrite), qget(inp.apbs_imem.penable),
     qget(inp.apbs_imem.paddr), qget(inp.apbs_imem.pwdata),
     qget(_cOut.mem_valid), qget(_cOut.mem_addr), qget(_cOut.mem_wdata), qget(_cOut.mem_wstrb),
     qget(_cOut.mem_la_addr), imemReadQ,
     qget(inp.dma_ready), qget(inp.dma_owner), qget(inp.dma_rdata), ())
  let pcTup := qPerCoreGlue.stepFn pcSt pcIn
  coreSliceOfSteps qget(inp.tick_aclk) qget(inp.tick_aclk_neg) qget(inp.a_restart)
    qget(inp.reset_n) qget(inp.cmatpg) qget(inp.rbif_ramtrm) imemReadQ
    cSt pcSt qget(inp.imemSt) cTup pcTup

@[expose] def coreSliceSpec (inp : CoreSliceIn.qtype.interp) : CoreSliceOut.qtype.interp :=
  coreSliceSpecOf qPicoRv32.stepFn inp

theorem stepCoreSliceFn_eq_spec (inp : CoreSliceIn.qtype.interp) :
    evalQFns stepCoreSliceFn inp = coreSliceSpec inp := by
  dsimp only [evalQFns, stepCoreSliceFn]
  repeat rw [FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  apply qPeel (fun res : CoreSliceOut.qtype.interp => res = coreSliceSpec inp)
  intro Q hQ
  refine qLet fun pcSt hPcSt => qLet fun cSt hCSt =>
    qLet fun cmv hCmv => qLet fun mr hMr => qLet fun mRdy hMRdy =>
    qLet fun imRdQ hImRdQ => qLet fun mRd hMRd =>
    qLet fun cRst hCRst => qBind fun cIn hCIn => qLet fun cTup hCTup =>
    qFst fun cRun hCRun => qSnd fun cOut hCOut =>
    qBind fun pcIn hPcIn => qLet fun pcTup hPcTup =>
    qFst fun pcRun hPcRun => qSnd fun pcOut hPcOut =>
    qLet fun cTk hCTk => qLet fun cNext hCNext => qLet fun pcNext hPcNext =>
    qBind fun imIn hImIn => qLet fun imTup hImTup =>
    qFst fun imRun hImRun => qSnd fun imOut hImOut =>
    qLet fun imObs hImObs => qBind fun imNext hImNext =>
    qBind fun imTrm hImTrm => ?_
  apply hQ
  dsimp only [coreSliceSpec, coreSliceSpecOf, coreSliceOfSteps]
  have ePcSt : pcSt = qget(inp.pcGlueSt) := hPcSt
  have eCSt : cSt = qget(inp.coreSt) := hCSt
  have eCmv : cmv = qget(cSt.core.mem.mem_valid) := hCmv
  have eMr : mr = (qget(pcSt.mem_valid_d) &&&
      (BitVec.ofBool (qget(pcSt.dead_cycle) == 0#1) &&& cmv)) := hMr
  have eMRdy : mRdy = (if qget(pcSt.ext_addr) != 0#1 then
      qget(inp.dma_ready) &&& BitVec.ofBool (qget(inp.dma_owner) == qget(inp.core_id))
      else mr) := hMRdy
  have eImRdQ : imRdQ = (if qget(inp.cmatpg) != 0#1 then qget(inp.imemSt.undft_q)
      else qget(inp.imem_rb_q)) := hImRdQ
  have eMRd : mRd = (if qget(pcSt.ext_addr) != 0#1 then qget(inp.dma_rdata)
      else imRdQ) := hMRd
  have eCRst : cRst = ((BitVec.ofBool (qget(inp.a_restart) == 0#1) &&& qget(inp.reset_n)) |||
      qget(inp.cmatpg)) := hCRst
  have eCIn : cIn = (cRst, mRdy, mRd,
      qget(inp.regfifo_rdata_0), qget(inp.regfifo_rdata_1),
      qget(inp.regfifo_rdata_2), qget(inp.regfifo_rdata_3),
      qget(inp.gpio_in_maybe_snapped), qget(inp.aggregated_events),
      qget(inp.core_id), qget(pcSt.core_clk_count), ()) := hCIn
  have eCTup : cTup = qPicoRv32.stepFn cSt cIn := hCTup
  have ePcIn : pcIn = (qget(inp.core_id), qget(inp.reset_n), qget(inp.cmatpg),
      qget(inp.ctl_action_sync), qget(inp.en), qget(inp.clkdiv_restart), qget(inp.a_restart),
      qget(inp.use_extclk_aclk), qget(inp.extclk_gpio_aclk), qget(inp.gpio_in_sync1),
      qget(inp.penable), qget(cOut.quanta_halt), qget(cOut.regfifo_rd), qget(cOut.regfifo_wr),
      qget(inp.regfifo_readable), qget(inp.regfifo_writable), qget(cOut.stalling_for_event),
      qget(inp.apbs_imem.psel), qget(inp.apbs_imem.pwrite), qget(inp.apbs_imem.penable),
      qget(inp.apbs_imem.paddr), qget(inp.apbs_imem.pwdata),
      qget(cOut.mem_valid), qget(cOut.mem_addr), qget(cOut.mem_wdata), qget(cOut.mem_wstrb),
      qget(cOut.mem_la_addr), imRdQ,
      qget(inp.dma_ready), qget(inp.dma_owner), qget(inp.dma_rdata), ()) := by
    rw [hPcIn]; generalize PerCoreGlueIn.qtype.default = d
    rcases d with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, ⟨⟩⟩
    rfl
  have ePcTup : pcTup = qPerCoreGlue.stepFn pcSt pcIn := hPcTup
  have eImIn : imIn = (qget(inp.tick_aclk_neg), qget(pcOut.ram_addr), qget(pcOut.ram_wr_data),
      qget(pcOut.imem_wr_n), qget(pcOut.imem_ce_n), qget(pcOut.imem_wr_mask_n),
      qget(inp.rbif_ramtrm), imRdQ, ()) := hImIn
  have eImTup : imTup = qImemRam.stepFn qget(inp.imemSt) imIn := hImTup
  have eImTrm : imTrm = (qget(inp.rbif_ramtrm).extractLsb' 13 3,
      qget(inp.rbif_ramtrm).extractLsb' 8 2, qget(inp.rbif_ramtrm).extractLsb' 7 1,
      qget(inp.rbif_ramtrm).extractLsb' 6 1, qget(inp.rbif_ramtrm).extractLsb' 3 2,
      qget(inp.rbif_ramtrm).extractLsb' 2 1, qget(inp.rbif_ramtrm).extractLsb' 0 2, 1#1, ()) := by
    rw [hImTrm]; rfl
  have eCRun : cRun = cTup.1 := hCRun; have eCOut : cOut = cTup.2 := hCOut
  have ePcRun : pcRun = pcTup.1 := hPcRun; have ePcOut : pcOut = pcTup.2 := hPcOut
  have eImRun : imRun = imTup.1 := hImRun; have eImOut : imOut = imTup.2 := hImOut
  have eImObs : imObs =
      ((((qget(imOut.mem.cen).setWidth 32 ^^^ qget(imOut.mem.gwen).setWidth 32) ^^^
          qget(imOut.mem.wen)) ^^^ qget(imOut.mem.a).setWidth 32) ^^^ qget(imOut.mem.d)) ^^^
        qget(inp.rbif_ramtrm).setWidth 32 := hImObs
  have eImNext : imNext =
      (if (qget(inp.cmatpg) &&& qget(inp.tick_aclk_neg)) != 0#1 then (imObs, ()) else imRun) := by
    rw [hImNext]; dsimp only [QEExpr.interp, QExpr.interp, QBinop.interp]; rfl
  have eCTk : cTk = (qget(inp.tick_aclk) &&& qget(pcOut.core_clk_en)) := hCTk
  have eCNext : cNext = (if cTk != 0#1 then cRun
      else if BitVec.ofBool (cRst == 0#1) != 0#1 then evalQFns coreAsyncRstFn cSt else cSt) :=
    hCNext
  have ePcNext : pcNext = (if qget(inp.tick_aclk) != 0#1 then pcRun else pcSt) := hPcNext
  generalize CoreSliceOut.qtype.default = dOut
  rcases dOut with ⟨_, _, _, _, _, _, _, ⟨⟩⟩
  change (cNext, pcNext, imNext, cOut, pcOut, imOut, imTrm, ()) = _
  rw [eCNext, eCTk, ePcNext, eImNext, eImObs, eImRun, eImOut, eImTup, eImIn, eImTrm,
      ePcRun, ePcOut, ePcTup, ePcIn, eCRun, eCOut, eCTup, eCIn, eCRst, eMRd, eImRdQ,
      eMRdy, eMr, eCmv, ePcSt, eCSt]
  rfl

theorem stepCoreSliceFn_enSync_keep_one (sIn : CoreSliceIn.qtype.interp)
    (hE : pcEnSync qget(sIn.pcGlueSt) = 1#1) (hR : qget(sIn.reset_n) = 1#1)
    (hK : qget(sIn.tick_aclk) = 0#1 ∨ qget(sIn.en) = 1#1) :
    pcEnSync (evalQFns stepCoreSliceFn sIn).2.1 = 1#1 := by
  rw [stepCoreSliceFn_eq_spec]
  dsimp only [coreSliceSpec, coreSliceSpecOf, coreSliceOfSteps]
  rcases hK with h0 | h1
  · rw [h0]; exact hE
  · cases (qget(sIn.tick_aclk) != 0#1)
    · exact hE
    · simp only [↓reduceIte]
      exact perCoreGlue_enSync_keep_one qget(sIn.pcGlueSt) _ hE hR h1

private theorem coreSliceSpecOf_enabled_ni
    (fCore : PicoRv32State.qtype.interp → PicoRv32In.qtype.interp →
      (QType.pair PicoRv32State.qtype PicoRv32Out.qtype).interp)
    (i1 i2 : CoreSliceIn.qtype.interp)
    (hEn : pcEnSync qget(i1.pcGlueSt) = 1#1)
    (hPc : PerCoreGlueCoreEq qget(i1.pcGlueSt) qget(i2.pcGlueSt))
    (hIn : CoreSliceInCoreEq i1 i2) :
    let o1 := coreSliceSpecOf fCore i1
    let o2 := coreSliceSpecOf fCore i2
    o1.1 = o2.1 ∧
    PerCoreGlueCoreEq o1.2.1 o2.2.1 ∧
    o1.2.2.1 = o2.2.2.1 ∧
    o1.2.2.2.1 = o2.2.2.2.1 ∧
    qget(o1.pcGlueOut.en_sync) = qget(o2.pcGlueOut.en_sync) ∧
    qget(o1.pcGlueOut.mem_ready) = qget(o2.pcGlueOut.mem_ready) ∧
    qget(o1.pcGlueOut.ext_addr) = qget(o2.pcGlueOut.ext_addr) ∧
    qget(o1.pcGlueOut.host_mem_rdata_capture) = qget(o2.pcGlueOut.host_mem_rdata_capture) ∧
    o1.2.2.2.2.2.1 = o2.2.2.2.2.2.1 ∧
    o1.2.2.2.2.2.2.1 = o2.2.2.2.2.2.2.1 := by
  dsimp only [coreSliceSpecOf]
  rcases hIn with ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17,
    f18, f19, f20, f21, f22, f23, f24, f25, f26, f27⟩
  let pc1 := qget(i1.pcGlueSt)
  let c1 := qget(i1.coreSt)
  let pc2 := qget(i2.pcGlueSt)
  let c2 := qget(i2.coreSt)
  let cIn1 : PicoRv32In.qtype.interp :=
    ((BitVec.ofBool (qget(i1.a_restart) == 0#1) &&& qget(i1.reset_n)) ||| qget(i1.cmatpg),
     if qget(pc1.ext_addr) != 0#1 then
       qget(i1.dma_ready) &&& BitVec.ofBool (qget(i1.dma_owner) == qget(i1.core_id))
     else qget(pc1.mem_valid_d) &&&
       (BitVec.ofBool (qget(pc1.dead_cycle) == 0#1) &&& qget(c1.core.mem.mem_valid)),
     if qget(pc1.ext_addr) != 0#1 then qget(i1.dma_rdata)
       else if qget(i1.cmatpg) != 0#1 then qget(i1.imemSt.undft_q) else qget(i1.imem_rb_q),
     qget(i1.regfifo_rdata_0), qget(i1.regfifo_rdata_1),
     qget(i1.regfifo_rdata_2), qget(i1.regfifo_rdata_3),
     qget(i1.gpio_in_maybe_snapped), qget(i1.aggregated_events),
     qget(i1.core_id), qget(pc1.core_clk_count), ())
  let cIn2 : PicoRv32In.qtype.interp :=
    ((BitVec.ofBool (qget(i2.a_restart) == 0#1) &&& qget(i2.reset_n)) ||| qget(i2.cmatpg),
     if qget(pc2.ext_addr) != 0#1 then
       qget(i2.dma_ready) &&& BitVec.ofBool (qget(i2.dma_owner) == qget(i2.core_id))
     else qget(pc2.mem_valid_d) &&&
       (BitVec.ofBool (qget(pc2.dead_cycle) == 0#1) &&& qget(c2.core.mem.mem_valid)),
     if qget(pc2.ext_addr) != 0#1 then qget(i2.dma_rdata)
       else if qget(i2.cmatpg) != 0#1 then qget(i2.imemSt.undft_q) else qget(i2.imem_rb_q),
     qget(i2.regfifo_rdata_0), qget(i2.regfifo_rdata_1),
     qget(i2.regfifo_rdata_2), qget(i2.regfifo_rdata_3),
     qget(i2.gpio_in_maybe_snapped), qget(i2.aggregated_events),
     qget(i2.core_id), qget(pc2.core_clk_count), ())
  have f27u : qget(i1.imemSt.undft_q) = qget(i2.imemSt.undft_q) := congrArg Prod.fst f27
  have hCInEq : cIn1 = cIn2 := by
    dsimp only [cIn1, cIn2, pc1, c1, pc2, c2]
    rw [f0, f3, f4, f8, f12, f13, f15, f16, f17, f18, f22, f23, f24, f25, f26, f27u,
        hPc.2.2.2.1, hPc.2.2.2.2.1, hPc.2.2.2.2.2.1, hPc.2.2.2.2.2.2.2]
  have hCInEq' :
      (((BitVec.ofBool (qget(i1.a_restart) == 0#1) &&& qget(i1.reset_n)) ||| qget(i1.cmatpg),
        if qget(pc1.ext_addr) != 0#1 then
          qget(i1.dma_ready) &&& BitVec.ofBool (qget(i1.dma_owner) == qget(i1.core_id))
        else qget(pc1.mem_valid_d) &&&
          (BitVec.ofBool (qget(pc1.dead_cycle) == 0#1) &&& qget(c1.core.mem.mem_valid)),
        if qget(pc1.ext_addr) != 0#1 then qget(i1.dma_rdata)
          else if qget(i1.cmatpg) != 0#1 then qget(i1.imemSt.undft_q) else qget(i1.imem_rb_q),
        qget(i1.regfifo_rdata_0), qget(i1.regfifo_rdata_1),
        qget(i1.regfifo_rdata_2), qget(i1.regfifo_rdata_3),
        qget(i1.gpio_in_maybe_snapped), qget(i1.aggregated_events),
        qget(i1.core_id), qget(pc1.core_clk_count), ()) : PicoRv32In.qtype.interp) = cIn2 := hCInEq
  dsimp only [pc1, c1] at hCInEq'
  rw [hCInEq', f1, f2, f3, f4, f8, f21, f22, f26, f27u, f27]
  let cTup := fCore c2 cIn2
  let _cOut : PicoRv32Out.qtype.interp := cTup.2
  let imRdQ2 :=
    if qget(i2.cmatpg) != 0#1 then qget(i2.imemSt.undft_q) else qget(i2.imem_rb_q)
  let pcIn1 : PerCoreGlueIn.qtype.interp :=
    (qget(i1.core_id), qget(i2.reset_n), qget(i2.cmatpg), qget(i1.ctl_action_sync),
     qget(i1.en), qget(i1.clkdiv_restart), qget(i2.a_restart), qget(i1.use_extclk_aclk),
     qget(i1.extclk_gpio_aclk), qget(i1.gpio_in_sync1), qget(i1.penable),
     qget(_cOut.quanta_halt), qget(_cOut.regfifo_rd), qget(_cOut.regfifo_wr),
     qget(i1.regfifo_readable), qget(i1.regfifo_writable), qget(_cOut.stalling_for_event),
     qget(i1.apbs_imem.psel), qget(i1.apbs_imem.pwrite), qget(i1.apbs_imem.penable),
     qget(i1.apbs_imem.paddr), qget(i1.apbs_imem.pwdata),
     qget(_cOut.mem_valid), qget(_cOut.mem_addr), qget(_cOut.mem_wdata), qget(_cOut.mem_wstrb),
     qget(_cOut.mem_la_addr), imRdQ2,
     qget(i1.dma_ready), qget(i1.dma_owner), qget(i1.dma_rdata), ())
  let pcIn2 : PerCoreGlueIn.qtype.interp :=
    (qget(i2.core_id), qget(i2.reset_n), qget(i2.cmatpg), qget(i2.ctl_action_sync),
     qget(i2.en), qget(i2.clkdiv_restart), qget(i2.a_restart), qget(i2.use_extclk_aclk),
     qget(i2.extclk_gpio_aclk), qget(i2.gpio_in_sync1), qget(i2.penable),
     qget(_cOut.quanta_halt), qget(_cOut.regfifo_rd), qget(_cOut.regfifo_wr),
     qget(i2.regfifo_readable), qget(i2.regfifo_writable), qget(_cOut.stalling_for_event),
     qget(i2.apbs_imem.psel), qget(i2.apbs_imem.pwrite), qget(i2.apbs_imem.penable),
     qget(i2.apbs_imem.paddr), qget(i2.apbs_imem.pwdata),
     qget(_cOut.mem_valid), qget(_cOut.mem_addr), qget(_cOut.mem_wdata), qget(_cOut.mem_wstrb),
     qget(_cOut.mem_la_addr), imRdQ2,
     qget(i2.dma_ready), qget(i2.dma_owner), qget(i2.dma_rdata), ())
  have hPcInEq : PerCoreGlueInCoreEq pcIn1 pcIn2 :=
    ⟨rfl, rfl, f5, f6, f9, f10, f11, f14, rfl, rfl, rfl, f19, f20, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl⟩
  have hPcNI := perCoreGlue_enabled_ni pc1 pc2 pcIn1 pcIn2 hEn hPc hPcInEq
  exact coreSliceOfSteps_ni qget(i2.tick_aclk) qget(i2.tick_aclk_neg) qget(i2.a_restart)
    qget(i2.reset_n) qget(i2.cmatpg) qget(i2.rbif_ramtrm) imRdQ2
    c2 pc1 pc2 qget(i2.imemSt) cTup
    (qPerCoreGlue.stepFn pc1 pcIn1) (qPerCoreGlue.stepFn pc2 pcIn2) hPc hPcNI.1 hPcNI.2

private theorem stepCoreSliceFn_enabled_ni (i1 i2 : CoreSliceIn.qtype.interp)
    (hEn : pcEnSync qget(i1.pcGlueSt) = 1#1)
    (hPc : PerCoreGlueCoreEq qget(i1.pcGlueSt) qget(i2.pcGlueSt))
    (hIn : CoreSliceInCoreEq i1 i2) :
    let o1 := evalQFns stepCoreSliceFn i1
    let o2 := evalQFns stepCoreSliceFn i2
    o1.1 = o2.1 ∧
    PerCoreGlueCoreEq o1.2.1 o2.2.1 ∧
    o1.2.2.1 = o2.2.2.1 ∧
    o1.2.2.2.1 = o2.2.2.2.1 ∧
    qget(o1.pcGlueOut.en_sync) = qget(o2.pcGlueOut.en_sync) ∧
    qget(o1.pcGlueOut.mem_ready) = qget(o2.pcGlueOut.mem_ready) ∧
    qget(o1.pcGlueOut.ext_addr) = qget(o2.pcGlueOut.ext_addr) ∧
    qget(o1.pcGlueOut.host_mem_rdata_capture) = qget(o2.pcGlueOut.host_mem_rdata_capture) ∧
    o1.2.2.2.2.2.1 = o2.2.2.2.2.2.1 ∧
    o1.2.2.2.2.2.2.1 = o2.2.2.2.2.2.2.1 := by
  dsimp only
  rw [stepCoreSliceFn_eq_spec, stepCoreSliceFn_eq_spec]
  exact coreSliceSpecOf_enabled_ni qPicoRv32.stepFn i1 i2 hEn hPc hIn

/-- Pure O(N) closed-form unfolding of `stepCoresAndGlue4Fn` in terms of its 4 slice calls. -/
@[expose] def cores4OfSlices (s0 s1 s2 s3 : CoreSliceOut.qtype.interp) :
    CoresAndGlue4Out.qtype.interp :=
  (QVec.cons qget(s0.coreSt) (QVec.cons qget(s1.coreSt)
     (QVec.cons qget(s2.coreSt) (QVec.cons qget(s3.coreSt) .nil))),
   QVec.cons qget(s0.pcGlueSt) (QVec.cons qget(s1.pcGlueSt)
     (QVec.cons qget(s2.pcGlueSt) (QVec.cons qget(s3.pcGlueSt) .nil))),
   QVec.cons qget(s0.imemSt) (QVec.cons qget(s1.imemSt)
     (QVec.cons qget(s2.imemSt) (QVec.cons qget(s3.imemSt) .nil))),
   qCat qget(s3.pcGlueOut.en_sync) (qCat qget(s2.pcGlueOut.en_sync)
     (qCat qget(s1.pcGlueOut.en_sync) qget(s0.pcGlueOut.en_sync))),
   QVec.cons qget(s0.coreOut.regfifo_wr) (QVec.cons qget(s1.coreOut.regfifo_wr)
     (QVec.cons qget(s2.coreOut.regfifo_wr) (QVec.cons qget(s3.coreOut.regfifo_wr) .nil))),
   QVec.cons qget(s0.coreOut.regfifo_rd) (QVec.cons qget(s1.coreOut.regfifo_rd)
     (QVec.cons qget(s2.coreOut.regfifo_rd) (QVec.cons qget(s3.coreOut.regfifo_rd) .nil))),
   QVec.cons qget(s0.coreOut.regfifo_wdata) (QVec.cons qget(s1.coreOut.regfifo_wdata)
     (QVec.cons qget(s2.coreOut.regfifo_wdata) (QVec.cons qget(s3.coreOut.regfifo_wdata) .nil))),
   QVec.cons qget(s0.coreOut.event_set) (QVec.cons qget(s1.coreOut.event_set)
     (QVec.cons qget(s2.coreOut.event_set) (QVec.cons qget(s3.coreOut.event_set) .nil))),
   qCat qget(s3.coreOut.event_set_valid) (qCat qget(s2.coreOut.event_set_valid)
     (qCat qget(s1.coreOut.event_set_valid) qget(s0.coreOut.event_set_valid))),
   QVec.cons qget(s0.coreOut.event_clr) (QVec.cons qget(s1.coreOut.event_clr)
     (QVec.cons qget(s2.coreOut.event_clr) (QVec.cons qget(s3.coreOut.event_clr) .nil))),
   qCat qget(s3.coreOut.event_clr_valid) (qCat qget(s2.coreOut.event_clr_valid)
     (qCat qget(s1.coreOut.event_clr_valid) qget(s0.coreOut.event_clr_valid))),
   QVec.cons qget(s0.coreOut.gpio_set) (QVec.cons qget(s1.coreOut.gpio_set)
     (QVec.cons qget(s2.coreOut.gpio_set) (QVec.cons qget(s3.coreOut.gpio_set) .nil))),
   QVec.cons qget(s0.coreOut.gpio_clr) (QVec.cons qget(s1.coreOut.gpio_clr)
     (QVec.cons qget(s2.coreOut.gpio_clr) (QVec.cons qget(s3.coreOut.gpio_clr) .nil))),
   QVec.cons qget(s0.coreOut.gpdir_set) (QVec.cons qget(s1.coreOut.gpdir_set)
     (QVec.cons qget(s2.coreOut.gpdir_set) (QVec.cons qget(s3.coreOut.gpdir_set) .nil))),
   QVec.cons qget(s0.coreOut.gpdir_clr) (QVec.cons qget(s1.coreOut.gpdir_clr)
     (QVec.cons qget(s2.coreOut.gpdir_clr) (QVec.cons qget(s3.coreOut.gpdir_clr) .nil))),
   qCat qget(s3.coreOut.gpio_set_valid) (qCat qget(s2.coreOut.gpio_set_valid)
     (qCat qget(s1.coreOut.gpio_set_valid) qget(s0.coreOut.gpio_set_valid))),
   qCat qget(s3.coreOut.gpio_clr_valid) (qCat qget(s2.coreOut.gpio_clr_valid)
     (qCat qget(s1.coreOut.gpio_clr_valid) qget(s0.coreOut.gpio_clr_valid))),
   qCat qget(s3.coreOut.gpdir_set_valid) (qCat qget(s2.coreOut.gpdir_set_valid)
     (qCat qget(s1.coreOut.gpdir_set_valid) qget(s0.coreOut.gpdir_set_valid))),
   qCat qget(s3.coreOut.gpdir_clr_valid) (qCat qget(s2.coreOut.gpdir_clr_valid)
     (qCat qget(s1.coreOut.gpdir_clr_valid) qget(s0.coreOut.gpdir_clr_valid))),
   qCat qget(s3.coreOut.mem_valid) (qCat qget(s2.coreOut.mem_valid)
     (qCat qget(s1.coreOut.mem_valid) qget(s0.coreOut.mem_valid))),
   qCat qget(s3.pcGlueOut.mem_ready) (qCat qget(s2.pcGlueOut.mem_ready)
     (qCat qget(s1.pcGlueOut.mem_ready) qget(s0.pcGlueOut.mem_ready))),
   qCat qget(s3.pcGlueOut.ext_addr) (qCat qget(s2.pcGlueOut.ext_addr)
     (qCat qget(s1.pcGlueOut.ext_addr) qget(s0.pcGlueOut.ext_addr))),
   qCat qget(s3.coreOut.mem_instr) (qCat qget(s2.coreOut.mem_instr)
     (qCat qget(s1.coreOut.mem_instr) qget(s0.coreOut.mem_instr))),
   QVec.cons qget(s0.coreOut.mem_addr) (QVec.cons qget(s1.coreOut.mem_addr)
     (QVec.cons qget(s2.coreOut.mem_addr) (QVec.cons qget(s3.coreOut.mem_addr) .nil))),
   QVec.cons qget(s0.coreOut.mem_wdata) (QVec.cons qget(s1.coreOut.mem_wdata)
     (QVec.cons qget(s2.coreOut.mem_wdata) (QVec.cons qget(s3.coreOut.mem_wdata) .nil))),
   QVec.cons qget(s0.coreOut.mem_wstrb) (QVec.cons qget(s1.coreOut.mem_wstrb)
     (QVec.cons qget(s2.coreOut.mem_wstrb) (QVec.cons qget(s3.coreOut.mem_wstrb) .nil))),
   qCat qget(s3.pcGlueOut.host_mem_rd) (qCat qget(s2.pcGlueOut.host_mem_rd)
     (qCat qget(s1.pcGlueOut.host_mem_rd) qget(s0.pcGlueOut.host_mem_rd))),
   QVec.cons qget(s0.pcGlueOut.host_mem_rdata_capture)
     (QVec.cons qget(s1.pcGlueOut.host_mem_rdata_capture)
       (QVec.cons qget(s2.pcGlueOut.host_mem_rdata_capture)
         (QVec.cons qget(s3.pcGlueOut.host_mem_rdata_capture) .nil))),
   QVec.cons qget(s0.imemOut.q) (QVec.cons qget(s1.imemOut.q)
     (QVec.cons qget(s2.imemOut.q) (QVec.cons qget(s3.imemOut.q) .nil))),
   QVec.cons qget(s0.imemOut.mem) (QVec.cons qget(s1.imemOut.mem)
     (QVec.cons qget(s2.imemOut.mem) (QVec.cons qget(s3.imemOut.mem) .nil))),
   QVec.cons qget(s0.imemTrim) (QVec.cons qget(s1.imemTrim)
     (QVec.cons qget(s2.imemTrim) (QVec.cons qget(s3.imemTrim) .nil))), ())

theorem stepCoresAndGlue4Fn_eq_slices (inp : CoresAndGlue4In.qtype.interp) :
    evalQFns stepCoresAndGlue4Fn inp =
      cores4OfSlices
        (evalQFns stepCoreSliceFn (mkCoreSliceIn 0 (.var inp)).interp)
        (evalQFns stepCoreSliceFn (mkCoreSliceIn 1 (.var inp)).interp)
        (evalQFns stepCoreSliceFn (mkCoreSliceIn 2 (.var inp)).interp)
        (evalQFns stepCoreSliceFn (mkCoreSliceIn 3 (.var inp)).interp) := by
  dsimp only [evalQFns, stepCoresAndGlue4Fn]
  rw [FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  apply qPeel (fun res : CoresAndGlue4Out.qtype.interp =>
    res = cores4OfSlices
      (evalQFns stepCoreSliceFn (mkCoreSliceIn 0 (.var inp)).interp)
      (evalQFns stepCoreSliceFn (mkCoreSliceIn 1 (.var inp)).interp)
      (evalQFns stepCoreSliceFn (mkCoreSliceIn 2 (.var inp)).interp)
      (evalQFns stepCoreSliceFn (mkCoreSliceIn 3 (.var inp)).interp))
  intro Q hQ
  refine qBind fun s0 hS0 => qBind fun s1 hS1 => qBind fun s2 hS2 => qBind fun s3 hS3 =>
    qLet fun c0 hC0 => qLet fun c1 hC1 => qLet fun c2 hC2 => qLet fun c3 hC3 =>
    qLet fun p0 hP0 => qLet fun p1 hP1 => qLet fun p2 hP2 => qLet fun p3 hP3 => ?_
  apply hQ
  have e0 : s0 = evalQFns stepCoreSliceFn (mkCoreSliceIn 0 (.var inp)).interp := hS0
  have e1 : s1 = evalQFns stepCoreSliceFn (mkCoreSliceIn 1 (.var inp)).interp := hS1
  have e2 : s2 = evalQFns stepCoreSliceFn (mkCoreSliceIn 2 (.var inp)).interp := hS2
  have e3 : s3 = evalQFns stepCoreSliceFn (mkCoreSliceIn 3 (.var inp)).interp := hS3
  clear hS0 hS1 hS2 hS3
  subst c0 c1 c2 c3 p0 p1 p2 p3
  rw [← e0, ← e1, ← e2, ← e3]
  generalize CoresAndGlue4Out.qtype.default = d
  rcases d with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
  rfl

theorem mkCoreSliceIn_eq_ni (j : Nat) (inp : CoresAndGlue4In.qtype.interp) :
    (mkCoreSliceIn (var := QType.interp) (fn := QType.interpFn) j (.var inp)).interp =
      (BitVec.ofNat 2 j,
       qget(inp.tick_aclk), qget(inp.tick_aclk_neg), qget(inp.reset_n), qget(inp.cmatpg),
       qget(inp.ctl_action_sync), qget(inp.en).extractLsb' j 1,
       qget(inp.clkdiv_restart).extractLsb' j 1, qget(inp.a_restart).extractLsb' j 1,
       qget(inp.use_extclk_aclk).extractLsb' j 1,
       qget(inp.extclk_gpio_aclk).getD 0#5 (BitVec.ofNat 2 j).toNat,
       qget(inp.gpio_in_sync1), qget(inp.gpio_in_maybe_snapped), qget(inp.aggregated_events),
       qget(inp.penable).extractLsb' j 1,
       qget(inp.regfifo_rdata).getD 0#32 0, qget(inp.regfifo_rdata).getD 0#32 1,
       qget(inp.regfifo_rdata).getD 0#32 2, qget(inp.regfifo_rdata).getD 0#32 3,
       qget(inp.regfifo_readable), qget(inp.regfifo_writable),
       qget(inp.apbs_imem).getD (QType.default ApbSlaveIn.qtype) (BitVec.ofNat 2 j).toNat,
       qget(inp.rbif_ramtrm).getD 0#16 (BitVec.ofNat 2 j).toNat,
       qget(inp.imem_rb_q).getD 0#32 (BitVec.ofNat 2 j).toNat,
       qget(inp.dma_ready), qget(inp.dma_owner), qget(inp.dma_rdata),
       qget(inp.cores).getD (QType.default PicoRv32State.qtype) (BitVec.ofNat 2 j).toNat,
       qget(inp.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) (BitVec.ofNat 2 j).toNat,
       qget(inp.imemWrappers).getD (QType.default ImemRamState.qtype)
         (BitVec.ofNat 2 j).toNat, ()) := by
  dsimp only [mkCoreSliceIn]
  generalize CoreSliceIn.qtype.default = d
  rcases d with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
  rfl

private def SliceNiProp (j : Fin 4) (k : Nat) (hk : k < 4)
    (s1 s2 : CoreSliceOut.qtype.interp) : Prop :=
  (⟨k, hk⟩ ≠ j → s1 = s2) ∧
  s1.1 = s2.1 ∧
  (⟨k, hk⟩ = j → PerCoreGlueCoreEq s1.2.1 s2.2.1) ∧
  s1.2.2.1 = s2.2.2.1 ∧
  s1.2.2.2.1 = s2.2.2.2.1 ∧
  qget(s1.pcGlueOut.en_sync) = qget(s2.pcGlueOut.en_sync) ∧
  qget(s1.pcGlueOut.mem_ready) = qget(s2.pcGlueOut.mem_ready) ∧
  qget(s1.pcGlueOut.ext_addr) = qget(s2.pcGlueOut.ext_addr) ∧
  qget(s1.pcGlueOut.host_mem_rdata_capture) = qget(s2.pcGlueOut.host_mem_rdata_capture) ∧
  s1.2.2.2.2.2.1 = s2.2.2.2.2.2.1 ∧
  s1.2.2.2.2.2.2.1 = s2.2.2.2.2.2.2.1

private theorem qvec4_cons_congr {α : Type} {a0 a1 a2 a3 b0 b1 b2 b3 : α}
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3) :
    QVec.cons a0 (QVec.cons a1 (QVec.cons a2 (QVec.cons a3 .nil))) =
    QVec.cons b0 (QVec.cons b1 (QVec.cons b2 (QVec.cons b3 .nil))) := by
  rw [h0, h1, h2, h3]

private theorem qcat4_congr {a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 1}
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3) :
    qCat a3 (qCat a2 (qCat a1 a0)) = qCat b3 (qCat b2 (qCat b1 b0)) := by
  rw [h0, h1, h2, h3]

private theorem cores4OfSlices_ni (j : Fin 4)
    (s0_1 s1_1 s2_1 s3_1 s0_2 s1_2 s2_2 s3_2 : CoreSliceOut.qtype.interp)
    (h0 : SliceNiProp j 0 (by decide) s0_1 s0_2)
    (h1 : SliceNiProp j 1 (by decide) s1_1 s1_2)
    (h2 : SliceNiProp j 2 (by decide) s2_1 s2_2)
    (h3 : SliceNiProp j 3 (by decide) s3_1 s3_2) :
    let o1 := cores4OfSlices s0_1 s1_1 s2_1 s3_1
    let o2 := cores4OfSlices s0_2 s1_2 s2_2 s3_2
    (∀ k : Fin 4, k ≠ j →
      (cagPerCoreGlue o1).getD (QType.default PerCoreGlueState.qtype) k.val =
        (cagPerCoreGlue o2).getD (QType.default PerCoreGlueState.qtype) k.val) ∧
    PerCoreGlueCoreEq
      ((cagPerCoreGlue o1).getD (QType.default PerCoreGlueState.qtype) j.val)
      ((cagPerCoreGlue o2).getD (QType.default PerCoreGlueState.qtype) j.val) ∧
    Cores4OutEqExceptPcHmr o1 o2 := by
  rcases h0 with ⟨h0Eq, h0C, h0Pc, h0Im, h0Co, h0En, h0Mr, h0Ea, h0Rc, h0Io, h0It⟩
  rcases h1 with ⟨h1Eq, h1C, h1Pc, h1Im, h1Co, h1En, h1Mr, h1Ea, h1Rc, h1Io, h1It⟩
  rcases h2 with ⟨h2Eq, h2C, h2Pc, h2Im, h2Co, h2En, h2Mr, h2Ea, h2Rc, h2Io, h2It⟩
  rcases h3 with ⟨h3Eq, h3C, h3Pc, h3Im, h3Co, h3En, h3Mr, h3Ea, h3Rc, h3Io, h3It⟩
  refine ⟨?_, ?_, ?_⟩
  · intro k hne
    dsimp only [cagPerCoreGlue, cores4OfSlices, QPath.get, QType.structGetAt]
    generalize QType.default PerCoreGlueState.qtype = dPc
    rcases k with ⟨n, hn⟩
    match n, hn with
    | 0, _ => exact congrArg (fun x => x.2.1) (h0Eq hne)
    | 1, _ => exact congrArg (fun x => x.2.1) (h1Eq hne)
    | 2, _ => exact congrArg (fun x => x.2.1) (h2Eq hne)
    | 3, _ => exact congrArg (fun x => x.2.1) (h3Eq hne)
  · dsimp only [cagPerCoreGlue, cores4OfSlices, QPath.get, QType.structGetAt]
    clear h0Eq h1Eq h2Eq h3Eq h0C h1C h2C h3C h0Im h1Im h2Im h3Im h0Co h1Co h2Co h3Co
      h0En h1En h2En h3En h0Mr h1Mr h2Mr h3Mr h0Ea h1Ea h2Ea h3Ea h0Rc h1Rc h2Rc h3Rc
      h0Io h1Io h2Io h3Io h0It h1It h2It h3It
    generalize QType.default PerCoreGlueState.qtype = dPc
    rcases j with ⟨n, hn⟩
    match n, hn with
    | 0, _ => exact h0Pc rfl
    | 1, _ => exact h1Pc rfl
    | 2, _ => exact h2Pc rfl
    | 3, _ => exact h3Pc rfl
  · have hCo : ∀ (x y : CoreSliceOut.qtype.interp), x.2.2.2.1 = y.2.2.2.1 →
        qget(x.coreOut.regfifo_wr) = qget(y.coreOut.regfifo_wr) ∧
        qget(x.coreOut.regfifo_rd) = qget(y.coreOut.regfifo_rd) ∧
        qget(x.coreOut.regfifo_wdata) = qget(y.coreOut.regfifo_wdata) ∧
        qget(x.coreOut.event_set) = qget(y.coreOut.event_set) ∧
        qget(x.coreOut.event_set_valid) = qget(y.coreOut.event_set_valid) ∧
        qget(x.coreOut.event_clr) = qget(y.coreOut.event_clr) ∧
        qget(x.coreOut.event_clr_valid) = qget(y.coreOut.event_clr_valid) ∧
        qget(x.coreOut.gpio_set) = qget(y.coreOut.gpio_set) ∧
        qget(x.coreOut.gpio_clr) = qget(y.coreOut.gpio_clr) ∧
        qget(x.coreOut.gpdir_set) = qget(y.coreOut.gpdir_set) ∧
        qget(x.coreOut.gpdir_clr) = qget(y.coreOut.gpdir_clr) ∧
        qget(x.coreOut.gpio_set_valid) = qget(y.coreOut.gpio_set_valid) ∧
        qget(x.coreOut.gpio_clr_valid) = qget(y.coreOut.gpio_clr_valid) ∧
        qget(x.coreOut.gpdir_set_valid) = qget(y.coreOut.gpdir_set_valid) ∧
        qget(x.coreOut.gpdir_clr_valid) = qget(y.coreOut.gpdir_clr_valid) ∧
        qget(x.coreOut.mem_valid) = qget(y.coreOut.mem_valid) ∧
        qget(x.coreOut.mem_instr) = qget(y.coreOut.mem_instr) ∧
        qget(x.coreOut.mem_addr) = qget(y.coreOut.mem_addr) ∧
        qget(x.coreOut.mem_wdata) = qget(y.coreOut.mem_wdata) ∧
        qget(x.coreOut.mem_wstrb) = qget(y.coreOut.mem_wstrb) := by
      intro x y h
      rcases x with ⟨_, _, _, cx, _, _, _, ⟨⟩⟩; rcases y with ⟨_, _, _, cy, _, _, _, ⟨⟩⟩
      have h' : cx = cy := h; subst h'
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
             rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hIo : ∀ (x y : CoreSliceOut.qtype.interp), x.2.2.2.2.2.1 = y.2.2.2.2.2.1 →
        qget(x.imemOut.q) = qget(y.imemOut.q) ∧ qget(x.imemOut.mem) = qget(y.imemOut.mem) := by
      intro x y h
      rcases x with ⟨_, _, _, _, _, ix, _, ⟨⟩⟩; rcases y with ⟨_, _, _, _, _, iy, _, ⟨⟩⟩
      have h' : ix = iy := h; subst h'; exact ⟨rfl, rfl⟩
    have c0 := hCo _ _ h0Co; have c1 := hCo _ _ h1Co
    have c2 := hCo _ _ h2Co; have c3 := hCo _ _ h3Co
    have m0 := hIo _ _ h0Io; have m1 := hIo _ _ h1Io
    have m2 := hIo _ _ h2Io; have m3 := hIo _ _ h3Io
    exact ⟨qvec4_cons_congr h0C h1C h2C h3C, qvec4_cons_congr h0Im h1Im h2Im h3Im,
      qcat4_congr h0En h1En h2En h3En,
      qvec4_cons_congr c0.1 c1.1 c2.1 c3.1,
      qvec4_cons_congr c0.2.1 c1.2.1 c2.2.1 c3.2.1,
      qvec4_cons_congr c0.2.2.1 c1.2.2.1 c2.2.2.1 c3.2.2.1,
      qvec4_cons_congr c0.2.2.2.1 c1.2.2.2.1 c2.2.2.2.1 c3.2.2.2.1,
      qcat4_congr c0.2.2.2.2.1 c1.2.2.2.2.1 c2.2.2.2.2.1 c3.2.2.2.2.1,
      qvec4_cons_congr c0.2.2.2.2.2.1 c1.2.2.2.2.2.1 c2.2.2.2.2.2.1 c3.2.2.2.2.2.1,
      qcat4_congr c0.2.2.2.2.2.2.1 c1.2.2.2.2.2.2.1 c2.2.2.2.2.2.2.1 c3.2.2.2.2.2.2.1,
      qvec4_cons_congr c0.2.2.2.2.2.2.2.1 c1.2.2.2.2.2.2.2.1
        c2.2.2.2.2.2.2.2.1 c3.2.2.2.2.2.2.2.1,
      qvec4_cons_congr c0.2.2.2.2.2.2.2.2.1 c1.2.2.2.2.2.2.2.2.1
        c2.2.2.2.2.2.2.2.2.1 c3.2.2.2.2.2.2.2.2.1,
      qvec4_cons_congr c0.2.2.2.2.2.2.2.2.2.1 c1.2.2.2.2.2.2.2.2.2.1
        c2.2.2.2.2.2.2.2.2.2.1 c3.2.2.2.2.2.2.2.2.2.1,
      qvec4_cons_congr c0.2.2.2.2.2.2.2.2.2.2.1 c1.2.2.2.2.2.2.2.2.2.2.1
        c2.2.2.2.2.2.2.2.2.2.2.1 c3.2.2.2.2.2.2.2.2.2.2.1,
      qcat4_congr c0.2.2.2.2.2.2.2.2.2.2.2.1 c1.2.2.2.2.2.2.2.2.2.2.2.1
        c2.2.2.2.2.2.2.2.2.2.2.2.1 c3.2.2.2.2.2.2.2.2.2.2.2.1,
      qcat4_congr c0.2.2.2.2.2.2.2.2.2.2.2.2.1 c1.2.2.2.2.2.2.2.2.2.2.2.2.1
        c2.2.2.2.2.2.2.2.2.2.2.2.2.1 c3.2.2.2.2.2.2.2.2.2.2.2.2.1,
      qcat4_congr c0.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        c2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c3.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      qcat4_congr c0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        c2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      qcat4_congr c0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        c2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      qcat4_congr h0Mr h1Mr h2Mr h3Mr, qcat4_congr h0Ea h1Ea h2Ea h3Ea,
      qcat4_congr c0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        c2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      qvec4_cons_congr c0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        c1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        c3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      qvec4_cons_congr c0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        c1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        c3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      qvec4_cons_congr c0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        c1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 c2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        c3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      qvec4_cons_congr h0Rc h1Rc h2Rc h3Rc,
      qvec4_cons_congr m0.1 m1.1 m2.1 m3.1,
      qvec4_cons_congr m0.2 m1.2 m2.2 m3.2,
      qvec4_cons_congr h0It h1It h2It h3It⟩

private theorem cores4OfSlices_enabled_ni
    (fSlice : CoreSliceIn.qtype.interp → CoreSliceOut.qtype.interp)
    (hSliceNI : ∀ (a1 a2 : CoreSliceIn.qtype.interp),
      pcEnSync qget(a1.pcGlueSt) = 1#1 → PerCoreGlueCoreEq qget(a1.pcGlueSt) qget(a2.pcGlueSt) →
      CoreSliceInCoreEq a1 a2 →
      let o1 := fSlice a1; let o2 := fSlice a2
      o1.1 = o2.1 ∧ PerCoreGlueCoreEq o1.2.1 o2.2.1 ∧ o1.2.2.1 = o2.2.2.1 ∧
      o1.2.2.2.1 = o2.2.2.2.1 ∧
      qget(o1.pcGlueOut.en_sync) = qget(o2.pcGlueOut.en_sync) ∧
      qget(o1.pcGlueOut.mem_ready) = qget(o2.pcGlueOut.mem_ready) ∧
      qget(o1.pcGlueOut.ext_addr) = qget(o2.pcGlueOut.ext_addr) ∧
      qget(o1.pcGlueOut.host_mem_rdata_capture) = qget(o2.pcGlueOut.host_mem_rdata_capture) ∧
      o1.2.2.2.2.2.1 = o2.2.2.2.2.2.1 ∧ o1.2.2.2.2.2.2.1 = o2.2.2.2.2.2.2.1)
    (j : Fin 4) (i1 i2 : CoresAndGlue4In.qtype.interp)
    (hEn : pcEnSync (qget(i1.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) j.val) = 1#1)
    (hPcOther : ∀ k : Fin 4, k ≠ j →
      qget(i1.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) k.val =
        qget(i2.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) k.val)
    (hPcJ : PerCoreGlueCoreEq
      (qget(i1.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) j.val)
      (qget(i2.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) j.val))
    (hApbOther : ∀ k : Fin 4, k ≠ j →
      qget(i1.apbs_imem).getD (QType.default ApbSlaveIn.qtype) k.val =
        qget(i2.apbs_imem).getD (QType.default ApbSlaveIn.qtype) k.val)
    (hIn : Cores4InCoreEq i1 i2) :
    let o1 := cores4OfSlices
      (fSlice (mkCoreSliceIn 0 (.var i1)).interp) (fSlice (mkCoreSliceIn 1 (.var i1)).interp)
      (fSlice (mkCoreSliceIn 2 (.var i1)).interp) (fSlice (mkCoreSliceIn 3 (.var i1)).interp)
    let o2 := cores4OfSlices
      (fSlice (mkCoreSliceIn 0 (.var i2)).interp) (fSlice (mkCoreSliceIn 1 (.var i2)).interp)
      (fSlice (mkCoreSliceIn 2 (.var i2)).interp) (fSlice (mkCoreSliceIn 3 (.var i2)).interp)
    (∀ k : Fin 4, k ≠ j →
      (cagPerCoreGlue o1).getD (QType.default PerCoreGlueState.qtype) k.val =
        (cagPerCoreGlue o2).getD (QType.default PerCoreGlueState.qtype) k.val) ∧
    PerCoreGlueCoreEq
      ((cagPerCoreGlue o1).getD (QType.default PerCoreGlueState.qtype) j.val)
      ((cagPerCoreGlue o2).getD (QType.default PerCoreGlueState.qtype) j.val) ∧
    Cores4OutEqExceptPcHmr o1 o2 := by
  rcases hIn with ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16,
    e17, e18, e19, e20, e21, e22, e23⟩
  have mkSlice : ∀ (k : Nat) (hk : k < 4),
      SliceNiProp j k hk
        (fSlice (mkCoreSliceIn k (.var i1)).interp)
        (fSlice (mkCoreSliceIn k (.var i2)).interp) := by
    intro k hk
    have hMod : (BitVec.ofNat 2 k).toNat = k := by simp [Nat.mod_eq_of_lt hk]
    dsimp only [SliceNiProp]
    generalize hA1Def :
      (mkCoreSliceIn (var := QType.interp) (fn := QType.interpFn) k (.var i1)).interp = a1
    generalize hA2Def :
      (mkCoreSliceIn (var := QType.interp) (fn := QType.interpFn) k (.var i2)).interp = a2
    have ha1 : a1 = _ := hA1Def.symm.trans (mkCoreSliceIn_eq_ni k i1)
    have ha2 : a2 = _ := hA2Def.symm.trans (mkCoreSliceIn_eq_ni k i2)
    by_cases hkj : (⟨k, hk⟩ : Fin 4) = j
    · subst hkj
      have hCoreEq : CoreSliceInCoreEq a1 a2 := by
        rw [ha1, ha2]
        exact ⟨rfl, e0, e1, e2, e3, e4,
          congrArg (fun x => x.extractLsb' k 1) e5,
          congrArg (fun x => x.extractLsb' k 1) e6,
          congrArg (fun x => x.extractLsb' k 1) e7,
          congrArg (fun x => x.extractLsb' k 1) e8,
          congrArg (fun x => x.getD 0#5 (BitVec.ofNat 2 k).toNat) e9,
          e10, e11, e12,
          congrArg (fun x => x.extractLsb' k 1) e13,
          congrArg (fun x => x.getD 0#32 0) e14,
          congrArg (fun x => x.getD 0#32 1) e14,
          congrArg (fun x => x.getD 0#32 2) e14,
          congrArg (fun x => x.getD 0#32 3) e14,
          e15, e16,
          congrArg (fun x => x.getD 0#16 (BitVec.ofNat 2 k).toNat) e17,
          congrArg (fun x => x.getD 0#32 (BitVec.ofNat 2 k).toNat) e18,
          e19, e20, e21,
          congrArg
            (fun x => x.getD (QType.default PicoRv32State.qtype) (BitVec.ofNat 2 k).toNat) e22,
          congrArg
            (fun x => x.getD (QType.default ImemRamState.qtype) (BitVec.ofNat 2 k).toNat) e23⟩
      have hNI := hSliceNI a1 a2
        (by rw [ha1, hMod]; exact hEn)
        (by rw [ha1, ha2, hMod]; exact hPcJ)
        hCoreEq
      exact ⟨fun h => absurd rfl h, hNI.1, fun _ => hNI.2.1, hNI.2.2.1, hNI.2.2.2.1,
        hNI.2.2.2.2.1, hNI.2.2.2.2.2.1, hNI.2.2.2.2.2.2.1, hNI.2.2.2.2.2.2.2.1,
        hNI.2.2.2.2.2.2.2.2.1, hNI.2.2.2.2.2.2.2.2.2⟩
    · have haEq : a1 = a2 := by
        rw [ha1, ha2, hMod]
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16,
            e17, e18, e19, e20, e21, e22, e23, hApbOther ⟨k, hk⟩ hkj, hPcOther ⟨k, hk⟩ hkj]
      have hS : fSlice a1 = fSlice a2 := congrArg fSlice haEq
      exact ⟨fun _ => hS, by rw [hS], fun h => absurd h hkj, by rw [hS], by rw [hS],
        by rw [hS], by rw [hS], by rw [hS], by rw [hS], by rw [hS], by rw [hS]⟩
  exact cores4OfSlices_ni j _ _ _ _ _ _ _ _
    (mkSlice 0 (by decide)) (mkSlice 1 (by decide))
    (mkSlice 2 (by decide)) (mkSlice 3 (by decide))

theorem stepCoresAndGlue4Fn_enabled_ni (j : Fin 4)
    (i1 i2 : CoresAndGlue4In.qtype.interp)
    (hEn : pcEnSync (qget(i1.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) j.val) = 1#1)
    (hPcOther : ∀ k : Fin 4, k ≠ j →
      qget(i1.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) k.val =
        qget(i2.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) k.val)
    (hPcJ : PerCoreGlueCoreEq
      (qget(i1.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) j.val)
      (qget(i2.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) j.val))
    (hApbOther : ∀ k : Fin 4, k ≠ j →
      qget(i1.apbs_imem).getD (QType.default ApbSlaveIn.qtype) k.val =
        qget(i2.apbs_imem).getD (QType.default ApbSlaveIn.qtype) k.val)
    (hIn : Cores4InCoreEq i1 i2) :
    let o1 := evalQFns stepCoresAndGlue4Fn i1
    let o2 := evalQFns stepCoresAndGlue4Fn i2
    (∀ k : Fin 4, k ≠ j →
      (cagPerCoreGlue o1).getD (QType.default PerCoreGlueState.qtype) k.val =
        (cagPerCoreGlue o2).getD (QType.default PerCoreGlueState.qtype) k.val) ∧
    PerCoreGlueCoreEq
      ((cagPerCoreGlue o1).getD (QType.default PerCoreGlueState.qtype) j.val)
      ((cagPerCoreGlue o2).getD (QType.default PerCoreGlueState.qtype) j.val) ∧
    Cores4OutEqExceptPcHmr o1 o2 := by
  dsimp only
  rw [stepCoresAndGlue4Fn_eq_slices, stepCoresAndGlue4Fn_eq_slices]
  exact cores4OfSlices_enabled_ni (evalQFns stepCoreSliceFn) stepCoreSliceFn_enabled_ni
    j i1 i2 hEn hPcOther hPcJ hApbOther hIn

/-! ## 4. `qPclkGlue` & `qSharedAclkGlue` O(N) Host-Readback Independence -/

private theorem pclkGlue_stepFn_eq (st : PclkGlueState.qtype.interp)
    (inp : PclkGlueIn.qtype.interp) :
    let rbIn : HostReadbackSyncIn.qtype.interp :=
      (qget(inp.regfifo_level), qget(inp.regfifo_rdata), qget(inp.aggregated_events), ())
    let irqIn : IrqGlueIn.qtype.interp :=
      (qget(inp.reset_n), qget(inp.aggregated_events),
       qget(inp.irqmask0), qget(inp.irqmask1), qget(inp.irqmask2), qget(inp.irqmask3),
       qget(inp.irq_edge), ())
    let rbRes := (stepHostReadbackSync (var := QType.interp) (fn := QType.interpFn)
      (.var qget(st.readback)) (.var rbIn)).interp
    let irqRes := (stepIrqGlue (var := QType.interp) (fn := QType.interpFn)
      (.var qget(st.irq)) (.var irqIn)).interp
    (qPclkGlue.stepFn st inp).1 = (rbRes.1, irqRes.1, ()) ∧
    (qPclkGlue.stepFn st inp).2.2.2.2.1 = irqRes.2.1 := by
  dsimp only [QSeqModule.stepFn, qPclkGlue, mkSeq, pclkGlueStepFn, stepPclkGlue, QFns.interp]
  apply qPeel (fun res : (QType.pair PclkGlueState.qtype PclkGlueOut.qtype).interp =>
    let rbIn : HostReadbackSyncIn.qtype.interp :=
      (qget(inp.regfifo_level), qget(inp.regfifo_rdata), qget(inp.aggregated_events), ())
    let irqIn : IrqGlueIn.qtype.interp :=
      (qget(inp.reset_n), qget(inp.aggregated_events),
       qget(inp.irqmask0), qget(inp.irqmask1), qget(inp.irqmask2), qget(inp.irqmask3),
       qget(inp.irq_edge), ())
    let rbRes := (stepHostReadbackSync (var := QType.interp) (fn := QType.interpFn)
      (.var qget(st.readback)) (.var rbIn)).interp
    let irqRes := (stepIrqGlue (var := QType.interp) (fn := QType.interpFn)
      (.var qget(st.irq)) (.var irqIn)).interp
    res.1 = (rbRes.1, irqRes.1, ()) ∧ res.2.2.2.2.1 = irqRes.2.1)
  intro Q hQ
  refine qFst fun st_ hSt => qSnd fun inp_ hInp =>
    qBind fun rbI hRbI => qBind fun rbR hRbR =>
    qBind fun iqI hIqI => qBind fun iqR hIqR =>
    qBind fun stN hStN => qBind fun out hOut => ?_
  apply hQ
  have eSt : st_ = st := hSt; clear hSt; subst st_
  have eInp : inp_ = inp := hInp; clear hInp; subst inp_
  have eRbI : rbI = (qget(inp.regfifo_level), qget(inp.regfifo_rdata),
      qget(inp.aggregated_events), ()) := by
    rw [hRbI]; dsimp only [QEExpr.interp, QExpr.interp]
    generalize HostReadbackSyncIn.qtype.default = d; rcases d with ⟨_, _, _, ⟨⟩⟩; rfl
  have eIqI : iqI = (qget(inp.reset_n), qget(inp.aggregated_events),
      qget(inp.irqmask0), qget(inp.irqmask1), qget(inp.irqmask2), qget(inp.irqmask3),
      qget(inp.irq_edge), ()) := by
    rw [hIqI]; dsimp only [QEExpr.interp, QExpr.interp]
    generalize IrqGlueIn.qtype.default = d; rcases d with ⟨_, _, _, _, _, _, _, ⟨⟩⟩; rfl
  have eRbR : rbR = (stepHostReadbackSync (var := QType.interp) (fn := QType.interpFn)
      (.var qget(st.readback)) (.var rbI)).interp := hRbR
  have eIqR : iqR = (stepIrqGlue (var := QType.interp) (fn := QType.interpFn)
      (.var qget(st.irq)) (.var iqI)).interp := hIqR
  rw [hStN, hOut]
  dsimp only [QEExpr.interp, QExpr.interp]
  generalize PclkGlueState.qtype.default = dS; rcases dS with ⟨_, _, ⟨⟩⟩
  generalize PclkGlueOut.qtype.default = dO
  rcases dO with ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
  change (rbR.1, iqR.1, ()) = _ ∧ iqR.2.1 = _
  rw [← eRbI, ← eIqI, ← eRbR, ← eIqR]
  exact ⟨rfl, rfl⟩

theorem pclkGlue_indep_hostMemRdata (st : PclkGlueState.qtype.interp)
    (rn : BitVec 1) (fl : (QType.array (.bits 4) 4).interp)
    (fr : (QType.array (.bits 32) 4).interp) (ev m0 m1 m2 m3 : BitVec 32)
    (ed : BitVec 4) (hm1 hm2 : BitVec 32) :
    let j1 : PclkGlueIn.qtype.interp := (rn, fl, fr, ev, m0, m1, m2, m3, ed, hm1, ())
    let j2 : PclkGlueIn.qtype.interp := (rn, fl, fr, ev, m0, m1, m2, m3, ed, hm2, ())
    (qPclkGlue.stepFn st j1).1 = (qPclkGlue.stepFn st j2).1 ∧
    (qPclkGlue.stepFn st j1).2.2.2.2.1 = (qPclkGlue.stepFn st j2).2.2.2.2.1 := by
  have h1 := pclkGlue_stepFn_eq st (rn, fl, fr, ev, m0, m1, m2, m3, ed, hm1, ())
  have h2 := pclkGlue_stepFn_eq st (rn, fl, fr, ev, m0, m1, m2, m3, ed, hm2, ())
  exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩

private def sharedAclkCoreSpec (st : SharedAclkGlueState.qtype.interp)
    (inp : SharedAclkGlueIn.qtype.interp) :=
  let hsTup := qHostAclkSync.stepFn qget(st.hostSync) qget(inp.hostSyncIn)
  let _hs : HostAclkSyncOut.qtype.interp := hsTup.2
  let drIn : DmaReqEventIn.qtype.interp := (qget(inp.dmareq), qget(inp.cr_evmap), ())
  let drTup := qDmaReqEventGlue.stepFn qget(st.dmaReq) drIn
  let _drOut : DmaReqEventOut.qtype.interp := drTup.2
  let fiIn : FifoHubIn.qtype.interp :=
    (qget(inp.en_sync), qget(inp.mach_regfifo_wr), qget(inp.mach_regfifo_rd),
     qget(inp.mach_regfifo_wdata), qget(inp.push_sync), qget(inp.push_alias_sync),
     qget(inp.pull_sync), qget(inp.pull_alias_sync), qget(_hs.fdin_sync),
     qget(_hs.fdin_alias_sync), ())
  let _rFifo : FifoHubOut.qtype.interp := evalQFns qFifoHub.body fiIn
  let evIn : EventGlueIn.qtype.interp :=
    (qget(inp.reset_n), qget(inp.regfifo_level), qget(_hs.host_fifo_event_level),
     qget(_hs.host_fifo_event_eq_mask), qget(_hs.host_fifo_event_lt_mask),
     qget(_hs.host_fifo_event_gt_mask), qget(_hs.host_event_set), qget(inp.host_event_set_valid),
     qget(_hs.host_event_set_alias), qget(inp.host_event_set_valid_alias),
     qget(_hs.host_event_clr), qget(inp.host_event_clr_valid), qget(_hs.host_event_clr_alias),
     qget(inp.host_event_clr_valid_alias), qget(_drOut.dma_event_set),
     qget(_drOut.dma_event_set_valid), qget(inp.event_set), qget(inp.event_set_valid),
     qget(inp.event_clr), qget(inp.event_clr_valid), ())
  let evTup := qEventGlue.stepFn qget(st.event) evIn
  let gpIn : GpioGlueIn.qtype.interp :=
    (qget(inp.reset_n), qget(inp.bio_gpio_pi), qget(inp.out_invert), qget(inp.oe_invert),
     qget(inp.in_invert), qget(inp.sync_bypass), qget(inp.snap_output_to_quantum),
     qget(inp.snap_output_to_which), qget(inp.snap_input_to_quantum),
     qget(inp.snap_input_to_which), qget(inp.penable), qget(inp.gpio_set), qget(inp.gpio_clr),
     qget(inp.gpdir_set), qget(inp.gpdir_clr), qget(inp.gpio_set_valid), qget(inp.gpio_clr_valid),
     qget(inp.gpdir_set_valid), qget(inp.gpdir_clr_valid), ())
  let gpTup := qGpioGlue.stepFn qget(st.gpio) gpIn
  let _gpOut : GpioGlueOut.qtype.interp := gpTup.2
  let arIn : DmaArbIn.qtype.interp :=
    (qget(inp.reset_n), qget(inp.mem_valid), qget(inp.mem_ready), qget(inp.ext_addr),
     qget(inp.mem_instr), qget(inp.mem_addr), qget(inp.mem_wdata), qget(inp.mem_wstrb),
     qget(inp.dma_ready), ())
  let arTup := qDmaArbGlue.stepFn qget(st.dmaArb) arIn
  let _arOut : DmaArbOut.qtype.interp := arTup.2
  let fRst :=
    if BitVec.ofBool (qget(inp.reset_n) == 0#1) != 0#1 then 0xf#4
    else if qget(inp.cmatpg) != 0#1 then 0x0#4
    else ((if qget(inp.do_fifo_clr_aclk) != 0#1 then qget(_hs.fifo_to_reset_aclk) else 0x0#4)
          ||| qget(_hs.a_restart))
  ((hsTup.1, drTup.1, evTup.1, gpTup.1, arTup.1),
   (fRst, qget(_rFifo.regfifo_wdata), qget(_rFifo.regfifo_we), qget(_rFifo.regfifo_re),
    qget(_gpOut.bio_gpio_po), qget(_gpOut.bio_gpio_oe), qget(_arOut.adapter_mem_valid),
    qget(_arOut.adapter_mem_instr), qget(_arOut.adapter_mem_addr), qget(_arOut.adapter_mem_wdata),
    qget(_arOut.adapter_mem_wstrb)))

private abbrev shCoreStTuple (s : SharedAclkGlueState.qtype.interp) :=
  (qget(s.hostSync), qget(s.dmaReq), qget(s.event), qget(s.gpio), qget(s.dmaArb))

private abbrev shCoreOutTuple (o : SharedAclkGlueOut.qtype.interp) :=
  (qget(o.fifo_reset), qget(o.regfifo_wdata), qget(o.regfifo_we), qget(o.regfifo_re),
   qget(o.bio_gpio_po), qget(o.bio_gpio_oe), qget(o.adapter_mem_valid),
   qget(o.adapter_mem_instr), qget(o.adapter_mem_addr), qget(o.adapter_mem_wdata),
   qget(o.adapter_mem_wstrb))

private theorem sharedAclkGlue_core_spec (st : SharedAclkGlueState.qtype.interp)
    (inp : SharedAclkGlueIn.qtype.interp) :
    let r := qSharedAclkGlue.stepFn st inp
    (shCoreStTuple r.1, shCoreOutTuple r.2) = sharedAclkCoreSpec st inp := by
  dsimp only [QSeqModule.stepFn, qSharedAclkGlue, mkSeq, sharedAclkGlueStepFn]
  repeat rw [FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  apply qPeel (fun res : (QType.pair SharedAclkGlueState.qtype SharedAclkGlueOut.qtype).interp =>
    (shCoreStTuple res.1, shCoreOutTuple res.2) = sharedAclkCoreSpec st inp)
  intro Q hQ
  refine qFst fun st_ hSt => qSnd fun inp_ hInp =>
    qLet fun hsT hHsT => qFst fun hsN hHsN => qSnd fun hsO hHsO =>
    qBind fun drI hDrI => qLet fun drT hDrT => qFst fun drN hDrN => qSnd fun drO hDrO =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qBind fun fiI hFiI => qLet fun rFi hRFi =>
    qBind fun evI hEvI => qLet fun evT hEvT => qFst fun evN hEvN => qSnd fun evO hEvO =>
    qBind fun gpI hGpI => qLet fun gpT hGpT => qFst fun gpN hGpN => qSnd fun gpO hGpO =>
    qBind fun arI hArI => qLet fun arT hArT => qFst fun arN hArN => qSnd fun arO hArO =>
    qLet fun fRst hFRst => qBind fun stN hStN => qBind fun out hOut => ?_
  apply hQ
  have eSt : st_ = st := hSt; clear hSt; subst st_
  have eInp : inp_ = inp := hInp; clear hInp; subst inp_
  have eHsT : hsT = qHostAclkSync.stepFn qget(st.hostSync) qget(inp.hostSyncIn) := hHsT
  have eHsN : hsN = hsT.1 := hHsN; have eHsO : hsO = hsT.2 := hHsO
  have eDrI : drI = (qget(inp.dmareq), qget(inp.cr_evmap), ()) := by
    rw [hDrI]; dsimp only [QEExpr.interp, QExpr.interp]
    generalize DmaReqEventIn.qtype.default = d; rcases d with ⟨_, _, ⟨⟩⟩; rfl
  have eDrT : drT = qDmaReqEventGlue.stepFn qget(st.dmaReq) drI := hDrT
  have eDrN : drN = drT.1 := hDrN; have eDrO : drO = drT.2 := hDrO
  have eFiI : fiI = (qget(inp.en_sync), qget(inp.mach_regfifo_wr), qget(inp.mach_regfifo_rd),
      qget(inp.mach_regfifo_wdata), qget(inp.push_sync), qget(inp.push_alias_sync),
      qget(inp.pull_sync), qget(inp.pull_alias_sync), qget(hsO.fdin_sync),
      qget(hsO.fdin_alias_sync), ()) := by
    rw [hFiI]; dsimp only [QEExpr.interp, QExpr.interp]
    generalize FifoHubIn.qtype.default = d
    rcases d with ⟨_, _, _, _, _, _, _, _, _, _, ⟨⟩⟩; rfl
  have eRFi : rFi = evalQFns qFifoHub.body fiI := hRFi
  have eEvI : evI = (qget(inp.reset_n), qget(inp.regfifo_level), qget(hsO.host_fifo_event_level),
      qget(hsO.host_fifo_event_eq_mask), qget(hsO.host_fifo_event_lt_mask),
      qget(hsO.host_fifo_event_gt_mask), qget(hsO.host_event_set), qget(inp.host_event_set_valid),
      qget(hsO.host_event_set_alias), qget(inp.host_event_set_valid_alias),
      qget(hsO.host_event_clr), qget(inp.host_event_clr_valid), qget(hsO.host_event_clr_alias),
      qget(inp.host_event_clr_valid_alias), qget(drO.dma_event_set),
      qget(drO.dma_event_set_valid), qget(inp.event_set), qget(inp.event_set_valid),
      qget(inp.event_clr), qget(inp.event_clr_valid), ()) := by
    rw [hEvI]; dsimp only [QEExpr.interp, QExpr.interp]
    generalize EventGlueIn.qtype.default = d
    rcases d with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩; rfl
  have eEvT : evT = qEventGlue.stepFn qget(st.event) evI := hEvT
  have eEvN : evN = evT.1 := hEvN
  have eGpI : gpI = (qget(inp.reset_n), qget(inp.bio_gpio_pi), qget(inp.out_invert),
      qget(inp.oe_invert), qget(inp.in_invert), qget(inp.sync_bypass),
      qget(inp.snap_output_to_quantum), qget(inp.snap_output_to_which),
      qget(inp.snap_input_to_quantum), qget(inp.snap_input_to_which), qget(inp.penable),
      qget(inp.gpio_set), qget(inp.gpio_clr), qget(inp.gpdir_set), qget(inp.gpdir_clr),
      qget(inp.gpio_set_valid), qget(inp.gpio_clr_valid), qget(inp.gpdir_set_valid),
      qget(inp.gpdir_clr_valid), ()) := by
    rw [hGpI]; dsimp only [QEExpr.interp, QExpr.interp]
    generalize GpioGlueIn.qtype.default = d
    rcases d with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩; rfl
  have eGpT : gpT = qGpioGlue.stepFn qget(st.gpio) gpI := hGpT
  have eGpN : gpN = gpT.1 := hGpN; have eGpO : gpO = gpT.2 := hGpO
  have eArI : arI = (qget(inp.reset_n), qget(inp.mem_valid), qget(inp.mem_ready),
      qget(inp.ext_addr), qget(inp.mem_instr), qget(inp.mem_addr), qget(inp.mem_wdata),
      qget(inp.mem_wstrb), qget(inp.dma_ready), ()) := by
    rw [hArI]; dsimp only [QEExpr.interp, QExpr.interp]
    generalize DmaArbIn.qtype.default = d
    rcases d with ⟨_, _, _, _, _, _, _, _, _, ⟨⟩⟩; rfl
  have eArT : arT = qDmaArbGlue.stepFn qget(st.dmaArb) arI := hArT
  have eArN : arN = arT.1 := hArN; have eArO : arO = arT.2 := hArO
  have eFRst : fRst = (if BitVec.ofBool (qget(inp.reset_n) == 0#1) != 0#1 then 0xf#4
      else if qget(inp.cmatpg) != 0#1 then 0x0#4
      else ((if qget(inp.do_fifo_clr_aclk) != 0#1 then qget(hsO.fifo_to_reset_aclk) else 0x0#4)
            ||| qget(hsO.a_restart))) := hFRst
  rw [hStN, hOut]
  dsimp only [QEExpr.interp, QExpr.interp, sharedAclkCoreSpec]
  generalize SharedAclkGlueState.qtype.default = dS0; rcases dS0 with ⟨_, _, _, _, _, _, ⟨⟩⟩
  generalize SharedAclkGlueOut.qtype.default = dO
  rcases dO with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
  change ((hsN, drN, evN, gpN, arN),
    (fRst, qget(rFi.regfifo_wdata), qget(rFi.regfifo_we), qget(rFi.regfifo_re),
     qget(gpO.bio_gpio_po), qget(gpO.bio_gpio_oe), qget(arO.adapter_mem_valid),
     qget(arO.adapter_mem_instr), qget(arO.adapter_mem_addr), qget(arO.adapter_mem_wdata),
     qget(arO.adapter_mem_wstrb))) = _
  rw [← eHsT, ← eHsN, ← eHsO, ← eDrI, ← eDrT, ← eDrN, ← eDrO, ← eFiI, ← eRFi,
      ← eEvI, ← eEvT, ← eEvN, ← eGpI, ← eGpT, ← eGpN, ← eGpO, ← eArI, ← eArT,
      ← eArN, ← eArO, ← eFRst]

theorem sharedAclkGlue_indep_hostMemRd
    (s1 s2 : SharedAclkGlueState.qtype.interp) (i1 i2 : SharedAclkGlueIn.qtype.interp)
    (hSt : SharedAclkGlueEqExceptHostRdata s1 s2)
    (hIn : SharedAclkInCoreEq i1 i2) :
    let r1 := qSharedAclkGlue.stepFn s1 i1
    let r2 := qSharedAclkGlue.stepFn s2 i2
    SharedAclkGlueEqExceptHostRdata r1.1 r2.1 ∧
    SharedAclkOutEqCore r1.2 r2.2 := by
  have h1 := sharedAclkGlue_core_spec s1 i1
  have h2 := sharedAclkGlue_core_spec s2 i2
  have hSame : sharedAclkCoreSpec s1 i1 = sharedAclkCoreSpec s2 i2 := by
    rcases hSt with ⟨eS0, eS1, eS2, eS3, eS4⟩
    rcases hIn with ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16,
      f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, f33, f34,
      f35, f36, f37, f38, f39, f40, f41, f42, f43, f44, f45, f46, f47, f48⟩
    dsimp only [sharedAclkCoreSpec]
    rw [eS0, eS1, eS2, eS3, eS4, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
        f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30,
        f31, f32, f33, f34, f35, f36, f37, f38, f39, f40, f41, f42, f43, f44, f45, f46, f47, f48]
  have hEq := h1.trans (hSame.trans h2.symm)
  rcases Prod.mk.inj hEq with ⟨hStEq, hOutEq⟩
  rcases Prod.mk.inj hStEq with ⟨s1, s23⟩; rcases Prod.mk.inj s23 with ⟨s2, s34⟩
  rcases Prod.mk.inj s34 with ⟨s3, s45⟩; rcases Prod.mk.inj s45 with ⟨s4, s5⟩
  rcases Prod.mk.inj hOutEq with ⟨o1, o23⟩; rcases Prod.mk.inj o23 with ⟨o2, o34⟩
  rcases Prod.mk.inj o34 with ⟨o3, o45⟩; rcases Prod.mk.inj o45 with ⟨o4, o56⟩
  rcases Prod.mk.inj o56 with ⟨o5, o67⟩; rcases Prod.mk.inj o67 with ⟨o6, o78⟩
  rcases Prod.mk.inj o78 with ⟨o7, o89⟩; rcases Prod.mk.inj o89 with ⟨o8, o90⟩
  rcases Prod.mk.inj o90 with ⟨o9, o101⟩; rcases Prod.mk.inj o101 with ⟨o10, o11⟩
  exact ⟨⟨s1, s2, s3, s4, s5⟩, ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11⟩⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top
