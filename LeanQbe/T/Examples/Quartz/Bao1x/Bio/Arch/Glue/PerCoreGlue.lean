/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Prims
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# Baochip-1x BIO Per-Core Generate-Block Glue
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PerCoreGlue`)

Models the per-core logic inside `generate for (j = 0; j < 4; j++)` (`stalls[j]` and `mach[j]`
in `bio_bdma.sv:687-710, 1703-1869, 1931`, silicon config: `REGISTER_RAM` defined), clocked in
`aclk` — **`192` FF per core** (`4 × 192 = 768` FF across all 4 cores):

1. **Quantum & external-clock edge detect (`bio_bdma.sv:693-708`, `2` FF, NO reset):**
   - `extclk_selected = gpio_in_sync1[extclk_gpio_aclk]` (5-bit index into 32-bit `gpio_in_sync1`)
   - `quantum <= use_extclk_aclk ? (extclk_selected && !extclk_selected_q) : penable`
   - `extclk_selected_q <= extclk_selected`
   - `stall = (quanta_halt && !quantum) || ((mach_regfifo_rd & ~regfifo_readable) != 0) ||
     ((mach_regfifo_wr & ~regfifo_writable) != 0) || stalling_for_event || !en_sync`
   - `core_clk_en = !stall || cmatpg` (feeds `ICG`).

2. **Host APB→IMEM CDC synchronizer & write-strobe generator (`bio_bdma.sv:1709-1736`,
   `156` FF, NO reset):**
   - 2-stage synchronizers: `psel_sync{0,1}` (2), `pwrite_sync{0,1}` (2), `penable_sync{0,1}` (2),
     `host_mem_wdata_sync{0,1}` (64), `host_mem_addr_sync{0,1}` (20, word address `paddr[11:2]`)
   - Write edge detector & data latch: `host_mem_wr` (1), `host_mem_wr_stb` (1),
     `host_mem_wdata` (32)
   - Readback capture: `host_mem_rdata_capture` (32, captures `ram_rd_data`).

3. **IMEM host/core muxing, RAM ready, & DMA address decode (`bio_bdma.sv:1738-1840`,
   `3` FF, NO reset, `REGISTER_RAM` defined):**
   - `imem_wr_mode = en_sync`: when `1`, core drives `imem`; when `0`, host drives `imem`
     (`ram_wr_mask = 4'b1111`, `ram_wr_en = host_mem_wr_stb`, `ram_addr = host_mem_addr`)
   - `ext_addr_la = (mem_la_addr[31:28] != 0#4)`, `ext_addr <= ext_addr_la` (1 FF)
   - `mem_ready = mem_valid_d && !dead_cycle && mem_valid`
   - `mem_valid_d <= (mem_valid && !ext_addr) || (quanta_halt && mem_valid_d)` (1 FF)
   - `dead_cycle <= mem_valid_d && mem_ready` (1 FF)
   - `merged_mem_ready = ext_addr ? (dma_ready && (dma_owner == core_id)) : mem_ready`
   - `merged_mem_rdata = ext_addr ? dma_rdata : ram_rd_data`.

4. **Enable sync, cycle counter, & reset generation (`bio_bdma.sv:1842-1863, 1931`, `31` FF):**
   - `en_sync` (`1` FF, **synchronous active-low `reset_n`** → `0`, else latches `en` on
     `ctl_action_sync`)
   - `core_clk_count` (`30` FF, NO async reset: `0` when `!en_sync`, else `core_clk_count + 1`)
   - `clkdiv_reset = !reset_n || (clkdiv_restart && !cmatpg)`
   - `core_resetn = reset_n && (!a_restart || cmatpg)`.

Provenance: mirrors `github.com/baochip/baochip-1x` @ `86d5293` (`tapeout-a1`, CERN-OHL-W-2.0).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PerCoreGlue

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Prims

public section

/-! ## 1. Hardware Struct Schemas (`192` FF per core, `aclk`) -/

-- State of one `PerCoreGlue` instance (`192` FF exact, `aclk`; `4 × 192 = 768` FF total).
quartz_struct! PerCoreGlueState where
  quantum                : BitVec 1
  extclk_selected_q      : BitVec 1
  psel_sync0             : BitVec 1
  psel_sync1             : BitVec 1
  pwrite_sync0           : BitVec 1
  pwrite_sync1           : BitVec 1
  penable_sync0          : BitVec 1
  penable_sync1          : BitVec 1
  host_mem_wdata_sync0   : BitVec 32
  host_mem_wdata_sync1   : BitVec 32
  host_mem_addr_sync0    : BitVec 10
  host_mem_addr_sync1    : BitVec 10
  host_mem_wr            : BitVec 1
  host_mem_wr_stb        : BitVec 1
  host_mem_wdata         : BitVec 32
  host_mem_rdata_capture : BitVec 32
  ext_addr               : BitVec 1
  mem_valid_d            : BitVec 1
  dead_cycle             : BitVec 1
  en_sync                : BitVec 1
  core_clk_count         : BitVec 30

-- Input bundle of one `PerCoreGlue` instance (matching `bio_bdma.sv` RTL signal names).
quartz_struct! PerCoreGlueIn where
  core_id            : BitVec 2
  reset_n            : BitVec 1
  cmatpg             : BitVec 1
  ctl_action_sync    : BitVec 1
  en                 : BitVec 1
  clkdiv_restart     : BitVec 1
  a_restart          : BitVec 1
  use_extclk_aclk    : BitVec 1
  extclk_gpio_aclk   : BitVec 5
  gpio_in_sync1      : BitVec 32
  penable            : BitVec 1
  quanta_halt        : BitVec 1
  mach_regfifo_rd    : BitVec 4
  mach_regfifo_wr    : BitVec 4
  regfifo_readable   : BitVec 4
  regfifo_writable   : BitVec 4
  stalling_for_event : BitVec 1
  apbs_imem_psel     : BitVec 1
  apbs_imem_pwrite   : BitVec 1
  apbs_imem_penable  : BitVec 1
  apbs_imem_paddr    : BitVec 12
  apbs_imem_pwdata   : BitVec 32
  mem_valid          : BitVec 1
  mem_addr           : BitVec 32
  mem_wdata          : BitVec 32
  mem_wstrb          : BitVec 4
  mem_la_addr        : BitVec 32
  ram_rd_data        : BitVec 32
  dma_ready          : BitVec 1
  dma_owner          : BitVec 2
  dma_rdata          : BitVec 32

-- Output bundle of one `PerCoreGlue` instance (drives `core`, `imem`, `clk_divider`, `icg`).
quartz_struct! PerCoreGlueOut where
  extclk_selected        : BitVec 1
  quantum                : BitVec 1
  stall                  : BitVec 1
  core_clk_en            : BitVec 1
  core_resetn            : BitVec 1
  clkdiv_reset           : BitVec 1
  en_sync                : BitVec 1
  core_clk_count         : BitVec 30
  ext_addr               : BitVec 1
  ext_addr_la            : BitVec 1
  mem_ready              : BitVec 1
  merged_mem_ready       : BitVec 1
  merged_mem_rdata       : BitVec 32
  imem_wr_mode           : BitVec 1
  ram_wr_en              : BitVec 1
  ram_wr_mask            : BitVec 4
  ram_wr_data            : BitVec 32
  ram_addr               : BitVec 10
  imem_wr_n              : BitVec 1
  imem_wr_mask_n         : BitVec 4
  imem_ce_n              : BitVec 1
  host_mem_wr_d          : BitVec 1
  host_mem_rd            : BitVec 1
  host_mem_addr          : BitVec 10
  host_mem_rdata_capture : BitVec 32

/-! ## 2. `aclk` Step Function & `QSeqModule` -/

/-- `aclk` step for one `PerCoreGlue` instance (`192` FF; `en_sync` has sync active-low reset). -/
@[expose] def stepPerCoreGlue {var fn}
    (st : QExpr var fn PerCoreGlueState.qtype) (inp : QExpr var fn PerCoreGlueIn.qtype) :
    QEExpr var fn (.pair PerCoreGlueState.qtype PerCoreGlueOut.qtype) :=
  (quartz|
    let st := $st; let inp := $inp
    -- External-clock selection & stall generation (L689-708)
    let extclkSel := (inp.gpio_in_sync1 >>> zext(32, inp.extclk_gpio_aclk))[0]
    let fifoRdStall := (inp.mach_regfifo_rd &&& ~~~inp.regfifo_readable) != 0#4
    let fifoWrStall := (inp.mach_regfifo_wr &&& ~~~inp.regfifo_writable) != 0#4
    let stall :=
      (inp.quanta_halt && !st.quantum) ||
      fifoRdStall || fifoWrStall || inp.stalling_for_event || !st.en_sync
    let quantumNext :=
      if inp.use_extclk_aclk then (extclkSel && !st.extclk_selected_q) else inp.penable
    -- Host APB->imem combinational decode (L1709-1714)
    let hostMemWrD := st.psel_sync1 && st.pwrite_sync1 && st.penable_sync1
    let hostMemRd  := st.psel_sync1 && !st.pwrite_sync1 && st.penable_sync1
    let hostMemAddr := st.host_mem_addr_sync1
    let hostWrPulse := hostMemWrD && !st.host_mem_wr
    -- IMEM host/core muxing (L1738-1764, REGISTER_RAM defined)
    let imemWrMode := st.en_sync
    let coreRamWrEn := (inp.mem_wstrb != 0#4) && inp.mem_valid
    let ramWrEn   := if imemWrMode then coreRamWrEn      else st.host_mem_wr_stb
    let ramWrMask := if imemWrMode then inp.mem_wstrb    else 0xf#4
    let ramWrData := if imemWrMode then inp.mem_wdata    else st.host_mem_wdata
    let ramAddr   := if imemWrMode then inp.mem_addr[11:2] else hostMemAddr
    -- IMEM macro control pins (L1821-1826, REGISTER_RAM defined)
    let imemWrN     := !(ramWrEn && (!st.ext_addr || !imemWrMode))
    let imemWrMaskN := ~~~ramWrMask
    let imemCeN     := !(inp.mem_valid || (st.psel_sync1 && !imemWrMode))
    -- RAM ready & DMA external-address decode (L1767-1777, 1834-1840)
    let extAddrLa := inp.mem_la_addr[31:28] != 0#4
    let memReady := st.mem_valid_d && !st.dead_cycle && inp.mem_valid
    let mergedMemReady :=
      if st.ext_addr then (inp.dma_ready && (inp.dma_owner == inp.core_id)) else memReady
    let mergedMemRdata := if st.ext_addr then inp.dma_rdata else inp.ram_rd_data
    let memValidDNext := (inp.mem_valid && !st.ext_addr) || (inp.quanta_halt && st.mem_valid_d)
    let deadCycleNext := st.mem_valid_d && memReady
    -- Enable sync (sync active-low reset_n, L1842-1849) & cycle counter (L1850-1856)
    let enSyncNext :=
      if !inp.reset_n then 0#1
      else if inp.ctl_action_sync then inp.en
      else st.en_sync
    let clkCountNext := if !st.en_sync then 0#30 else st.core_clk_count + 1#30
    -- Reset & clock-gate outputs (L1859, L1867, L1931)
    let clkdivReset := !inp.reset_n || (inp.clkdiv_restart && !inp.cmatpg)
    let coreResetn  := inp.reset_n && (!inp.a_restart || inp.cmatpg)
    let coreClkEn   := $(qIcgEnable (quartz| !stall) (quartz| inp.cmatpg))
    let st' : PerCoreGlueState := {
      quantum                := quantumNext,
      extclk_selected_q      := extclkSel,
      psel_sync0             := inp.apbs_imem_psel,
      psel_sync1             := st.psel_sync0,
      pwrite_sync0           := inp.apbs_imem_pwrite,
      pwrite_sync1           := st.pwrite_sync0,
      penable_sync0          := inp.apbs_imem_penable,
      penable_sync1          := st.penable_sync0,
      host_mem_wdata_sync0   := inp.apbs_imem_pwdata,
      host_mem_wdata_sync1   := st.host_mem_wdata_sync0,
      host_mem_addr_sync0    := inp.apbs_imem_paddr[11:2],
      host_mem_addr_sync1    := st.host_mem_addr_sync0,
      host_mem_wr            := hostMemWrD,
      host_mem_wr_stb        := hostWrPulse,
      host_mem_wdata         := if hostWrPulse then st.host_mem_wdata_sync1 else st.host_mem_wdata,
      host_mem_rdata_capture := inp.ram_rd_data,
      ext_addr               := extAddrLa,
      mem_valid_d            := memValidDNext,
      dead_cycle             := deadCycleNext,
      en_sync                := enSyncNext,
      core_clk_count         := clkCountNext
    }
    let out : PerCoreGlueOut := {
      extclk_selected        := extclkSel,
      quantum                := st.quantum,
      stall                  := stall,
      core_clk_en            := coreClkEn,
      core_resetn            := coreResetn,
      clkdiv_reset           := clkdivReset,
      en_sync                := st.en_sync,
      core_clk_count         := st.core_clk_count,
      ext_addr               := st.ext_addr,
      ext_addr_la            := extAddrLa,
      mem_ready              := memReady,
      merged_mem_ready       := mergedMemReady,
      merged_mem_rdata       := mergedMemRdata,
      imem_wr_mode           := imemWrMode,
      ram_wr_en              := ramWrEn,
      ram_wr_mask            := ramWrMask,
      ram_wr_data            := ramWrData,
      ram_addr               := ramAddr,
      imem_wr_n              := imemWrN,
      imem_wr_mask_n         := imemWrMaskN,
      imem_ce_n              := imemCeN,
      host_mem_wr_d          := hostMemWrD,
      host_mem_rd            := hostMemRd,
      host_mem_addr          := hostMemAddr,
      host_mem_rdata_capture := st.host_mem_rdata_capture
    }
    (st', out))

/-- Tier-3 `QFns` kernel for `PerCoreGlue` (`192` FF). -/
@[expose] def perCoreGlueStepFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair PerCoreGlueState.qtype PerCoreGlueIn.qtype)
      (.pair PerCoreGlueState.qtype PerCoreGlueOut.qtype) :=
  (quartz|
    fn step_per_core_glue (arg : .pair PerCoreGlueState.qtype PerCoreGlueIn.qtype) :
        .pair PerCoreGlueState.qtype PerCoreGlueOut.qtype :=
      $(stepPerCoreGlue (quartz| arg.1) (quartz| arg.2)))

/-- `QSeqModule` for one `PerCoreGlue` instance (`192` FF, `aclk`; instantiate ×4 = `768` FF). -/
@[expose] def qPerCoreGlue :
    QSeqModule PerCoreGlueIn.qtype PerCoreGlueState.qtype PerCoreGlueOut.qtype :=
  mkSeq "bio_per_core_glue" (perCoreGlueStepFn _ _)

/-! ## 3. State-Size Lemmas & Well-Formedness (`<= std3`) -/

theorem perCoreGlue_layout_checks :
    PerCoreGlueState.qtype.size = 192 ∧ PerCoreGlueState.qtype.hasNoPadding = true ∧
    4 * PerCoreGlueState.qtype.size = 768 := by
  decide

theorem qPerCoreGlue_wf : qPerCoreGlue.Wf :=
  QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PerCoreGlue
