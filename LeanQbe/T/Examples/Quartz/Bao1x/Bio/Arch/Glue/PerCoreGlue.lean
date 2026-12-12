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
   - `core_resetn = (!a_restart && reset_n) || cmatpg` (netlist `CDN`, `FRONTEND_NOTES.md:129`).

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
    -- Reset & clock-gate outputs (L1859, L1867, L1931; netlist CDN `FRONTEND_NOTES.md:129`)
    let clkdivReset := !inp.reset_n || (inp.clkdiv_restart && !inp.cmatpg)
    let coreResetn  := (!inp.a_restart && inp.reset_n) || inp.cmatpg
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

/-! ## 4. Functional Theorems: Quantum Wait/Resume & Instruction-Memory Exclusion (`<= std3`) -/

/-- 1-bit selection `(x >>> zext(32, idx))[0]` equals `BitVec.ofBool (x.getLsbD idx.toNat)`. -/
private theorem gpio_extclk_select_eq (x : BitVec 32) (idx : BitVec 5) :
    (x >>> (idx.zeroExtend 32).toNat).extractLsb' 0 1 = BitVec.ofBool (x.getLsbD idx.toNat) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  have hlt : idx.toNat < 32 := idx.isLt
  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : idx.toNat < 2 ^ 32)]

/-- Pure stall expression matching `stepPerCoreGlue` (`bio_bdma.sv:695-702`). -/
private def stallExpr (st : PerCoreGlueState) (inp : PerCoreGlueIn) : BitVec 1 :=
  let rdEmpty := BitVec.ofBool ((inp.mach_regfifo_rd &&& ~~~inp.regfifo_readable) == 0#4)
  let wrFull := BitVec.ofBool ((inp.mach_regfifo_wr &&& ~~~inp.regfifo_writable) == 0#4)
  (inp.quanta_halt &&& BitVec.ofBool (st.quantum == 0#1)) |||
  (BitVec.ofBool (rdEmpty == 0#1) |||
   (BitVec.ofBool (wrFull == 0#1) |||
    (inp.stalling_for_event ||| BitVec.ofBool (st.en_sync == 0#1))))

private theorem perCoreGlue_stall_eq (st : PerCoreGlueState) (inp : PerCoreGlueIn) :
    (PerCoreGlueOut.ofQ
      (qPerCoreGlue.stepFn (PerCoreGlueState.toQ st) (PerCoreGlueIn.toQ inp)).2).stall =
    stallExpr st inp := rfl

private theorem perCoreGlue_coreClkEn_eq (st : PerCoreGlueState) (inp : PerCoreGlueIn) :
    (PerCoreGlueOut.ofQ
      (qPerCoreGlue.stepFn (PerCoreGlueState.toQ st) (PerCoreGlueIn.toQ inp)).2).core_clk_en =
    (BitVec.ofBool (stallExpr st inp == 0#1) ||| inp.cmatpg) := rfl

/-- **Quantum sources (`bio_bdma.sv:693, 704-708`):**
Core `j` has exactly two quantum sources selected by `use_extclk_aclk`:
1. `use_extclk_aclk = 0#1`: internal fractional clock divider pulse `penable` (from `pio_divider`).
2. `use_extclk_aclk = 1#1`: rising edge of GPIO pin `extclk_gpio_aclk` sampled from 2-stage
   synchronized `gpio_in_sync1`, i.e. `extclk_selected && !st.extclk_selected_q`. -/
theorem perCoreGlue_quantum_sources (st : PerCoreGlueState) (inp : PerCoreGlueIn) :
    let res := qPerCoreGlue.stepFn (PerCoreGlueState.toQ st) (PerCoreGlueIn.toQ inp)
    let next := PerCoreGlueState.ofQ res.1
    let out := PerCoreGlueOut.ofQ res.2
    out.extclk_selected = BitVec.ofBool (inp.gpio_in_sync1.getLsbD inp.extclk_gpio_aclk.toNat) ∧
    next.extclk_selected_q = out.extclk_selected ∧
    (inp.use_extclk_aclk = 0#1 → next.quantum = inp.penable) ∧
    (inp.use_extclk_aclk = 1#1 →
      next.quantum =
        BitVec.ofBool (inp.gpio_in_sync1.getLsbD inp.extclk_gpio_aclk.toNat &&
          !st.extclk_selected_q.getLsbD 0)) := by
  cases st with
  | mk q eq ps0 ps1 pw0 pw1 pe0 pe1 wd0 wd1 ad0 ad1 hwr hstb hwd hrd ea mvd dc en cnt =>
    cases inp with
    | mk cid rn cm act eni cdr ar uec egc gis pen qh frd fwr frb fwb sev
         ips ipw ipe ipa ipd mv ma mwd mws mla rrd dr do' drd =>
      refine ⟨gpio_extclk_select_eq gis egc, rfl, ?_, ?_⟩
      · intro h0; dsimp only at h0; subst h0; rfl
      · intro h1; dsimp only at h1; subst h1
        let st0 := PerCoreGlueState.mk q eq ps0 ps1 pw0 pw1 pe0 pe1 wd0 wd1 ad0 ad1
          hwr hstb hwd hrd ea mvd dc en cnt
        let inp0 := PerCoreGlueIn.mk cid rn cm act eni cdr ar 1#1 egc gis pen qh
          frd fwr frb fwb sev ips ipw ipe ipa ipd mv ma mwd mws mla rrd dr do' drd
        have hq :
            (PerCoreGlueState.ofQ (qPerCoreGlue.stepFn (PerCoreGlueState.toQ st0)
              (PerCoreGlueIn.toQ inp0)).1).quantum =
            ((gis >>> (egc.zeroExtend 32).toNat).extractLsb' 0 1 &&&
              BitVec.ofBool (eq == 0#1)) := rfl
        dsimp only [st0, inp0] at hq
        rw [hq, gpio_extclk_select_eq gis egc]
        have h : ∀ (b : Bool) (e : BitVec 1),
            (BitVec.ofBool b &&& BitVec.ofBool (e == 0#1)) =
            BitVec.ofBool (b && !e.getLsbD 0) := by decide
        exact h (gis.getLsbD egc.toNat) eq

/-- Predicate that the selected quantum source ticks on an `aclk` cycle:
either internal `pio_divider` (`use_extclk_aclk = 0 ∧ penable = 1`) or rising edge of
the selected synchronized GPIO pin (`use_extclk_aclk = 1 ∧ gpio_in_sync1[pin] = 1 ∧ prev = 0`). -/
@[expose] def quantumSourceTicks (st : PerCoreGlueState) (inp : PerCoreGlueIn) : Prop :=
  (inp.use_extclk_aclk = 0#1 ∧ inp.penable = 1#1) ∨
  (inp.use_extclk_aclk = 1#1 ∧
    inp.gpio_in_sync1.getLsbD inp.extclk_gpio_aclk.toNat = true ∧
    st.extclk_selected_q = 0#1)

/-- **Quantum wait & resume on first tick (`bio_bdma.sv:695-708, 1867`):**
Suppose core `j` is enabled (`st0.en_sync = 1#1`), halted on a quantum wait (`quanta_halt = 1#1`),
with `st0.quantum = 0#1`, no FIFO/event stall, and `cmatpg = 0#1`:
1. On cycle 0, the core is stalled (`out0.stall = 1#1`, `out0.core_clk_en = 0#1`).
2. If the selected quantum source ticks on cycle 0 (`quantumSourceTicks st0 inp0`) and `en_sync`
   stays enabled (`inp0.reset_n = 1#1`, `inp0.ctl_action_sync = 0#1 ∨ inp0.en = 1#1`), then on
   cycle 1 (with no FIFO/event stall and `cmatpg = 0#1`) `st1.quantum = 1#1`, `out1.stall = 0#1`,
   and `out1.core_clk_en = 1#1` — the core resumes immediately on the first tick. -/
theorem perCoreGlue_quantum_resumes_on_first_tick
    (st0 : PerCoreGlueState) (inp0 inp1 : PerCoreGlueIn)
    (hen0 : st0.en_sync = 1#1) (hq0 : st0.quantum = 0#1)
    (hqh0 : inp0.quanta_halt = 1#1) (hcm0 : inp0.cmatpg = 0#1)
    (hrst0 : inp0.reset_n = 1#1) (hkeepEn : inp0.ctl_action_sync = 0#1 ∨ inp0.en = 1#1)
    (htick : quantumSourceTicks st0 inp0)
    (hfrd1 : (inp1.mach_regfifo_rd &&& ~~~inp1.regfifo_readable) = 0#4)
    (hfwr1 : (inp1.mach_regfifo_wr &&& ~~~inp1.regfifo_writable) = 0#4)
    (hev1 : inp1.stalling_for_event = 0#1) (hcm1 : inp1.cmatpg = 0#1) :
    let r0 := qPerCoreGlue.stepFn (PerCoreGlueState.toQ st0) (PerCoreGlueIn.toQ inp0)
    let st1 := PerCoreGlueState.ofQ r0.1
    let out0 := PerCoreGlueOut.ofQ r0.2
    let r1 := qPerCoreGlue.stepFn r0.1 (PerCoreGlueIn.toQ inp1)
    let out1 := PerCoreGlueOut.ofQ r1.2
    out0.stall = 1#1 ∧ out0.core_clk_en = 0#1 ∧
    st1.quantum = 1#1 ∧ out1.stall = 0#1 ∧ out1.core_clk_en = 1#1 := by
  have hst1_q : (PerCoreGlueState.ofQ
      (qPerCoreGlue.stepFn (PerCoreGlueState.toQ st0) (PerCoreGlueIn.toQ inp0)).1).quantum =
      1#1 := by
    have hsrc := perCoreGlue_quantum_sources st0 inp0
    rcases htick with ⟨hu, hp⟩ | ⟨hu, hg, hprev⟩
    · rw [hsrc.2.2.1 hu, hp]
    · rw [hsrc.2.2.2 hu, hg, hprev]; rfl
  have hst1_en : (PerCoreGlueState.ofQ
      (qPerCoreGlue.stepFn (PerCoreGlueState.toQ st0) (PerCoreGlueIn.toQ inp0)).1).en_sync =
      1#1 := by
    have henEq :
        (PerCoreGlueState.ofQ
          (qPerCoreGlue.stepFn (PerCoreGlueState.toQ st0) (PerCoreGlueIn.toQ inp0)).1).en_sync =
        (if (BitVec.ofBool (inp0.reset_n == 0#1) != 0#1) = true then 0#1
         else if (inp0.ctl_action_sync != 0#1) = true then inp0.en
         else st0.en_sync) := rfl
    rw [henEq, hrst0, hen0]
    rcases hkeepEn with hact | heni
    · rw [hact]; rfl
    · rw [heni]; cases (inp0.ctl_action_sync != 0#1) <;> rfl
  have hstall0 :
      (PerCoreGlueOut.ofQ
        (qPerCoreGlue.stepFn (PerCoreGlueState.toQ st0) (PerCoreGlueIn.toQ inp0)).2).stall = 1#1 ∧
      (PerCoreGlueOut.ofQ
        (qPerCoreGlue.stepFn (PerCoreGlueState.toQ st0) (PerCoreGlueIn.toQ inp0)).2).core_clk_en =
        0#1 := by
    rw [perCoreGlue_stall_eq, perCoreGlue_coreClkEn_eq]
    dsimp only [stallExpr]
    rw [hq0, hqh0, hcm0]
    generalize ((inp0.mach_regfifo_rd &&& ~~~inp0.regfifo_readable) == 0#4) = b1
    generalize ((inp0.mach_regfifo_wr &&& ~~~inp0.regfifo_writable) == 0#4) = b2
    generalize inp0.stalling_for_event = sev
    generalize st0.en_sync = en
    revert b1 b2 sev en; decide
  have hr1eq :
      (qPerCoreGlue.stepFn (PerCoreGlueState.toQ st0) (PerCoreGlueIn.toQ inp0)).1 =
      PerCoreGlueState.toQ (PerCoreGlueState.ofQ
        (qPerCoreGlue.stepFn (PerCoreGlueState.toQ st0) (PerCoreGlueIn.toQ inp0)).1) :=
    (PerCoreGlueState.toQ_ofQ _).symm
  have hstall1 :
      (PerCoreGlueOut.ofQ
        (qPerCoreGlue.stepFn
          (qPerCoreGlue.stepFn (PerCoreGlueState.toQ st0) (PerCoreGlueIn.toQ inp0)).1
          (PerCoreGlueIn.toQ inp1)).2).stall = 0#1 ∧
      (PerCoreGlueOut.ofQ
        (qPerCoreGlue.stepFn
          (qPerCoreGlue.stepFn (PerCoreGlueState.toQ st0) (PerCoreGlueIn.toQ inp0)).1
          (PerCoreGlueIn.toQ inp1)).2).core_clk_en = 1#1 := by
    rw [hr1eq, perCoreGlue_stall_eq, perCoreGlue_coreClkEn_eq]
    dsimp only [stallExpr]
    rw [hst1_q, hst1_en, hfrd1, hfwr1, hev1, hcm1]
    generalize inp1.quanta_halt = qh
    revert qh; decide
  exact ⟨hstall0.1, hstall0.2, hst1_q, hstall1.1, hstall1.2⟩

/-- **Quantum wait persists without a source tick:** if the selected quantum source does NOT tick
on cycle 0, then `st1.quantum = 0#1` and while `inp1.quanta_halt = 1#1` the core stays stalled. -/
theorem perCoreGlue_quantum_holds_without_tick
    (st0 : PerCoreGlueState) (inp0 inp1 : PerCoreGlueIn)
    (hnotick : ¬quantumSourceTicks st0 inp0) (hqh1 : inp1.quanta_halt = 1#1) :
    let r0 := qPerCoreGlue.stepFn (PerCoreGlueState.toQ st0) (PerCoreGlueIn.toQ inp0)
    let st1 := PerCoreGlueState.ofQ r0.1
    let out1 := PerCoreGlueOut.ofQ (qPerCoreGlue.stepFn r0.1 (PerCoreGlueIn.toQ inp1)).2
    st1.quantum = 0#1 ∧ out1.stall = 1#1 := by
  have hst1_q : (PerCoreGlueState.ofQ
      (qPerCoreGlue.stepFn (PerCoreGlueState.toQ st0) (PerCoreGlueIn.toQ inp0)).1).quantum =
      0#1 := by
    have hsrc := perCoreGlue_quantum_sources st0 inp0
    have hcases : inp0.use_extclk_aclk = 0#1 ∨ inp0.use_extclk_aclk = 1#1 := by
      have : ∀ b : BitVec 1, b = 0#1 ∨ b = 1#1 := by decide
      exact this _
    rcases hcases with hu | hu
    · rw [hsrc.2.2.1 hu]
      have hp : inp0.penable = 0#1 ∨ inp0.penable = 1#1 := by
        have : ∀ b : BitVec 1, b = 0#1 ∨ b = 1#1 := by decide
        exact this _
      rcases hp with hp0 | hp1
      · exact hp0
      · exfalso; exact hnotick (Or.inl ⟨hu, hp1⟩)
    · rw [hsrc.2.2.2 hu]
      cases hg : inp0.gpio_in_sync1.getLsbD inp0.extclk_gpio_aclk.toNat
      · rfl
      · have heq : st0.extclk_selected_q = 0#1 ∨ st0.extclk_selected_q = 1#1 := by
          have : ∀ b : BitVec 1, b = 0#1 ∨ b = 1#1 := by decide
          exact this _
        rcases heq with h0 | h1
        · exfalso; exact hnotick (Or.inr ⟨hu, hg, h0⟩)
        · rw [h1]; rfl
  refine ⟨hst1_q, ?_⟩
  have hr1eq :
      (qPerCoreGlue.stepFn (PerCoreGlueState.toQ st0) (PerCoreGlueIn.toQ inp0)).1 =
      PerCoreGlueState.toQ (PerCoreGlueState.ofQ
        (qPerCoreGlue.stepFn (PerCoreGlueState.toQ st0) (PerCoreGlueIn.toQ inp0)).1) :=
    (PerCoreGlueState.toQ_ofQ _).symm
  rw [hr1eq, perCoreGlue_stall_eq]
  dsimp only [stallExpr]
  rw [hst1_q, hqh1]
  generalize ((inp1.mach_regfifo_rd &&& ~~~inp1.regfifo_readable) == 0#4) = b1
  generalize ((inp1.mach_regfifo_wr &&& ~~~inp1.regfifo_writable) == 0#4) = b2
  generalize inp1.stalling_for_event = sev
  generalize (PerCoreGlueState.ofQ
    (qPerCoreGlue.stepFn (PerCoreGlueState.toQ st0) (PerCoreGlueIn.toQ inp0)).1).en_sync = en
  revert b1 b2 sev en; decide

/-- **Instruction-memory exclusion — enabled core non-interference (`bio_bdma.sv:1738-1840`):**
While core `j` is enabled (`en_sync = 1#1`), ALL instruction-RAM pins (`ram_wr_en`, `ram_wr_mask`,
`ram_wr_data`, `ram_addr`, `imem_wr_n`, `imem_wr_mask_n`, `imem_ce_n`), core memory return paths
(`mem_ready`, `merged_mem_ready`, `merged_mem_rdata`), and next-cycle core memory state
(`ext_addr`, `mem_valid_d`, `dead_cycle`) are completely unaffected by ANY host APB bus activity
(`apbs_imem_*`) or ANY host synchronizer/latch state (`psel_sync*`, `pwrite_sync*`,
`penable_sync*`, `host_mem_*`). -/
theorem perCoreGlue_enabled_imem_host_noninterference
    (st1 st2 : PerCoreGlueState) (inp1 inp2 : PerCoreGlueIn)
    (hen1 : st1.en_sync = 1#1) (hen2 : st2.en_sync = 1#1)
    (hea : st1.ext_addr = st2.ext_addr)
    (hmvd : st1.mem_valid_d = st2.mem_valid_d)
    (hdc : st1.dead_cycle = st2.dead_cycle)
    (hcid : inp1.core_id = inp2.core_id)
    (hqh : inp1.quanta_halt = inp2.quanta_halt)
    (hmv : inp1.mem_valid = inp2.mem_valid)
    (hma : inp1.mem_addr = inp2.mem_addr)
    (hmwd : inp1.mem_wdata = inp2.mem_wdata)
    (hmws : inp1.mem_wstrb = inp2.mem_wstrb)
    (hmla : inp1.mem_la_addr = inp2.mem_la_addr)
    (hrrd : inp1.ram_rd_data = inp2.ram_rd_data)
    (hdr : inp1.dma_ready = inp2.dma_ready)
    (hdo : inp1.dma_owner = inp2.dma_owner)
    (hdrd : inp1.dma_rdata = inp2.dma_rdata) :
    let r1 := qPerCoreGlue.stepFn (PerCoreGlueState.toQ st1) (PerCoreGlueIn.toQ inp1)
    let r2 := qPerCoreGlue.stepFn (PerCoreGlueState.toQ st2) (PerCoreGlueIn.toQ inp2)
    let n1 := PerCoreGlueState.ofQ r1.1; let o1 := PerCoreGlueOut.ofQ r1.2
    let n2 := PerCoreGlueState.ofQ r2.1; let o2 := PerCoreGlueOut.ofQ r2.2
    o1.imem_wr_mode = 1#1 ∧
    o1.ram_wr_en = o2.ram_wr_en ∧
    o1.ram_wr_mask = o2.ram_wr_mask ∧
    o1.ram_wr_data = o2.ram_wr_data ∧
    o1.ram_addr = o2.ram_addr ∧
    o1.imem_wr_n = o2.imem_wr_n ∧
    o1.imem_wr_mask_n = o2.imem_wr_mask_n ∧
    o1.imem_ce_n = o2.imem_ce_n ∧
    o1.mem_ready = o2.mem_ready ∧
    o1.merged_mem_ready = o2.merged_mem_ready ∧
    o1.merged_mem_rdata = o2.merged_mem_rdata ∧
    n1.ext_addr = n2.ext_addr ∧
    n1.mem_valid_d = n2.mem_valid_d ∧
    n1.dead_cycle = n2.dead_cycle := by
  have himem (st : PerCoreGlueState) (inp : PerCoreGlueIn) (hen : st.en_sync = 1#1) :
      let r := qPerCoreGlue.stepFn (PerCoreGlueState.toQ st) (PerCoreGlueIn.toQ inp)
      let n := PerCoreGlueState.ofQ r.1; let o := PerCoreGlueOut.ofQ r.2
      let wEn := BitVec.ofBool (BitVec.ofBool (inp.mem_wstrb == 0#4) == 0#1) &&& inp.mem_valid
      let mRdy := st.mem_valid_d &&& (BitVec.ofBool (st.dead_cycle == 0#1) &&& inp.mem_valid)
      o.imem_wr_mode = 1#1 ∧
      o.ram_wr_en = wEn ∧
      o.ram_wr_mask = inp.mem_wstrb ∧
      o.ram_wr_data = inp.mem_wdata ∧
      o.ram_addr = inp.mem_addr.extractLsb' 2 10 ∧
      o.imem_wr_n = BitVec.ofBool ((wEn &&& (BitVec.ofBool (st.ext_addr == 0#1) ||| 0#1)) == 0#1) ∧
      o.imem_wr_mask_n = ~~~inp.mem_wstrb ∧
      o.imem_ce_n = BitVec.ofBool ((inp.mem_valid ||| 0#1) == 0#1) ∧
      o.mem_ready = mRdy ∧
      o.merged_mem_ready =
        (if (st.ext_addr != 0#1) = true then
          inp.dma_ready &&& BitVec.ofBool (inp.dma_owner == inp.core_id)
         else mRdy) ∧
      o.merged_mem_rdata =
        (if (st.ext_addr != 0#1) = true then inp.dma_rdata else inp.ram_rd_data) ∧
      n.ext_addr = BitVec.ofBool (BitVec.ofBool (inp.mem_la_addr.extractLsb' 28 4 == 0#4) == 0#1) ∧
      n.mem_valid_d = ((inp.mem_valid &&& BitVec.ofBool (st.ext_addr == 0#1)) |||
        (inp.quanta_halt &&& st.mem_valid_d)) ∧
      n.dead_cycle = (st.mem_valid_d &&& mRdy) := by
    cases st with
    | mk q eq ps0 ps1 pw0 pw1 pe0 pe1 wd0 wd1 ad0 ad1 hwr hstb hwd hrd ea mvd dc en cnt =>
      dsimp only at hen; subst hen
      let st0 := PerCoreGlueState.mk q eq ps0 ps1 pw0 pw1 pe0 pe1 wd0 wd1 ad0 ad1
        hwr hstb hwd hrd ea mvd dc 1#1 cnt
      have hce :
          (PerCoreGlueOut.ofQ (qPerCoreGlue.stepFn (PerCoreGlueState.toQ st0)
            (PerCoreGlueIn.toQ inp)).2).imem_ce_n =
          BitVec.ofBool ((inp.mem_valid ||| (ps1 &&& 0#1)) == 0#1) := rfl
      dsimp only [st0] at hce
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rw [hce, BitVec.and_zero]
  have h1 := himem st1 inp1 hen1
  have h2 := himem st2 inp2 hen2
  rcases h1 with ⟨a1, b1, c1, d1, e1, f1, g1, h1', i1, j1, k1, l1, m1, n1⟩
  rcases h2 with ⟨_, b2, c2, d2, e2, f2, g2, h2', i2, j2, k2, l2, m2, n2⟩
  refine ⟨a1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [b1, b2, hmws, hmv]
  · rw [c1, c2, hmws]
  · rw [d1, d2, hmwd]
  · rw [e1, e2, hma]
  · rw [f1, f2, hmws, hmv, hea]
  · rw [g1, g2, hmws]
  · rw [h1', h2', hmv]
  · rw [i1, i2, hmvd, hdc, hmv]
  · rw [j1, j2, hea, hdr, hdo, hcid, hmvd, hdc, hmv]
  · rw [k1, k2, hea, hdrd, hrrd]
  · rw [l1, l2, hmla]
  · rw [m1, m2, hmv, hea, hqh, hmvd]
  · rw [n1, n2, hmvd, hdc, hmv]

/-- **Instruction-memory exclusion — disabled core halted & host controls IMEM
(`bio_bdma.sv:702, 1738-1855`):**
While core `j` is disabled (`st.en_sync = 0#1`):
1. The core is unconditionally stalled (`out.stall = 1#1`, `out.core_clk_en = 0#1` at `cmatpg = 0`)
   and its cycle counter resets to `0#30`.
2. The host drives all instruction-RAM write/address ports (`ram_wr_en = host_mem_wr_stb`,
   `ram_wr_mask = 0xf#4`, `ram_wr_data = host_mem_wdata`, `ram_addr = host_mem_addr_sync1`,
   `imem_wr_n = !host_mem_wr_stb`).
3. A host APB read (`psel_sync1 = 1, pwrite_sync1 = 0, penable_sync1 = 1`) enables the RAM
   (`imem_ce_n = 0#1`), asserts `host_mem_rd = 1#1`, and captures `ram_rd_data`.
4. A host APB write rising edge (`psel_sync1 = 1, pwrite_sync1 = 1, penable_sync1 = 1,
   host_mem_wr = 0`) latches `host_mem_wdata_sync1` and pulses `host_mem_wr_stb = 1#1`. -/
theorem perCoreGlue_disabled_host_access_and_core_halted
    (st : PerCoreGlueState) (inp : PerCoreGlueIn) (hdis : st.en_sync = 0#1) :
    let res := qPerCoreGlue.stepFn (PerCoreGlueState.toQ st) (PerCoreGlueIn.toQ inp)
    let next := PerCoreGlueState.ofQ res.1
    let out := PerCoreGlueOut.ofQ res.2
    out.stall = 1#1 ∧
    (inp.cmatpg = 0#1 → out.core_clk_en = 0#1) ∧
    next.core_clk_count = 0#30 ∧
    out.imem_wr_mode = 0#1 ∧
    out.ram_wr_en = st.host_mem_wr_stb ∧
    out.ram_wr_mask = 0xf#4 ∧
    out.ram_wr_data = st.host_mem_wdata ∧
    out.ram_addr = st.host_mem_addr_sync1 ∧
    out.imem_wr_n = BitVec.ofBool (st.host_mem_wr_stb == 0#1) ∧
    (st.psel_sync1 = 1#1 → st.pwrite_sync1 = 0#1 → st.penable_sync1 = 1#1 →
      out.host_mem_rd = 1#1 ∧ out.imem_ce_n = 0#1 ∧
      next.host_mem_rdata_capture = inp.ram_rd_data) ∧
    (st.psel_sync1 = 1#1 → st.pwrite_sync1 = 1#1 → st.penable_sync1 = 1#1 →
      st.host_mem_wr = 0#1 →
      next.host_mem_wr_stb = 1#1 ∧ next.host_mem_wdata = st.host_mem_wdata_sync1) := by
  cases st with
  | mk q eq ps0 ps1 pw0 pw1 pe0 pe1 wd0 wd1 ad0 ad1 hwr hstb hwd hrd ea mvd dc en cnt =>
    dsimp only at hdis; subst hdis
    let st0 := PerCoreGlueState.mk q eq ps0 ps1 pw0 pw1 pe0 pe1 wd0 wd1 ad0 ad1
      hwr hstb hwd hrd ea mvd dc 0#1 cnt
    have hst : stallExpr st0 inp = 1#1 := by
      dsimp only [stallExpr, st0]
      have h : ∀ a b c d : BitVec 1, (a ||| (b ||| (c ||| (d ||| 1#1)))) = 1#1 := by decide
      exact h _ _ _ _
    have hwrn :
        (PerCoreGlueOut.ofQ (qPerCoreGlue.stepFn (PerCoreGlueState.toQ st0)
          (PerCoreGlueIn.toQ inp)).2).imem_wr_n =
        BitVec.ofBool ((hstb &&& (BitVec.ofBool (ea == 0#1) ||| 1#1)) == 0#1) := rfl
    dsimp only [st0] at hst hwrn
    refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · rw [perCoreGlue_stall_eq]; exact hst
    · intro hcm; rw [perCoreGlue_coreClkEn_eq, hst, hcm]; decide
    · rw [hwrn]
      have h : ∀ (a b : BitVec 1),
          BitVec.ofBool ((a &&& (BitVec.ofBool (b == 0#1) ||| 1#1)) == 0#1) =
          BitVec.ofBool (a == 0#1) := by decide
      exact h hstb ea
    · intro hps hpw hpe
      dsimp only at hps hpw hpe; subst hps; subst hpw; subst hpe
      let stR := PerCoreGlueState.mk q eq ps0 1#1 pw0 0#1 pe0 1#1 wd0 wd1 ad0 ad1
        hwr hstb hwd hrd ea mvd dc 0#1 cnt
      have hrdOut :
          (PerCoreGlueOut.ofQ (qPerCoreGlue.stepFn (PerCoreGlueState.toQ stR)
            (PerCoreGlueIn.toQ inp)).2).host_mem_rd = (1#1 &&& (1#1 &&& 1#1)) := rfl
      have hceOut :
          (PerCoreGlueOut.ofQ (qPerCoreGlue.stepFn (PerCoreGlueState.toQ stR)
            (PerCoreGlueIn.toQ inp)).2).imem_ce_n =
          BitVec.ofBool ((inp.mem_valid ||| (1#1 &&& 1#1)) == 0#1) := rfl
      dsimp only [stR] at hrdOut hceOut
      refine ⟨?_, ?_, rfl⟩
      · rw [hrdOut]; decide
      · rw [hceOut]
        have h : ∀ (mv : BitVec 1), BitVec.ofBool ((mv ||| (1#1 &&& 1#1)) == 0#1) = 0#1 := by
          decide
        exact h inp.mem_valid
    · intro hps hpw hpe hhwr
      have hstbGen (s : PerCoreGlueState) :
          (PerCoreGlueState.ofQ (qPerCoreGlue.stepFn (PerCoreGlueState.toQ s)
            (PerCoreGlueIn.toQ inp)).1).host_mem_wr_stb =
          ((s.psel_sync1 &&& (s.pwrite_sync1 &&& s.penable_sync1)) &&&
            BitVec.ofBool (s.host_mem_wr == 0#1)) := rfl
      have hwdGen (s : PerCoreGlueState) :
          (PerCoreGlueState.ofQ (qPerCoreGlue.stepFn (PerCoreGlueState.toQ s)
            (PerCoreGlueIn.toQ inp)).1).host_mem_wdata =
          (if ((s.psel_sync1 &&& (s.pwrite_sync1 &&& s.penable_sync1)) &&&
              BitVec.ofBool (s.host_mem_wr == 0#1)) != 0#1
           then s.host_mem_wdata_sync1 else s.host_mem_wdata) := rfl
      dsimp only at hps hpw hpe hhwr; subst hps; subst hpw; subst hpe; subst hhwr
      let stW := PerCoreGlueState.mk q eq ps0 1#1 pw0 1#1 pe0 1#1 wd0 wd1 ad0 ad1
        0#1 hstb hwd hrd ea mvd dc 0#1 cnt
      have h1 : (((1#1 &&& (1#1 &&& 1#1)) &&& BitVec.ofBool (0#1 == 0#1)) != 0#1) = true := by
        decide
      refine ⟨?_, ?_⟩
      · rw [hstbGen stW]; dsimp only [stW]; decide
      · rw [hwdGen stW]; dsimp only [stW]; simp only [h1, ↓reduceIte]

/-- Non-vacuity witness for `perCoreGlue_quantum_resumes_on_first_tick`:
both quantum sources (`pio_divider` `penable = 1` and GPIO pin rising edge) satisfy all
hypotheses and resume a stalled core on the next `aclk` cycle. -/
theorem perCoreGlue_quantum_resumes_nonvacuous :
    ∃ (st0 : PerCoreGlueState) (inp0_div inp0_ext inp1 : PerCoreGlueIn),
      st0.en_sync = 1#1 ∧ st0.quantum = 0#1 ∧
      inp0_div.quanta_halt = 1#1 ∧ inp0_div.cmatpg = 0#1 ∧
      inp0_div.reset_n = 1#1 ∧ inp0_div.ctl_action_sync = 0#1 ∧
      quantumSourceTicks st0 inp0_div ∧
      inp0_ext.quanta_halt = 1#1 ∧ inp0_ext.cmatpg = 0#1 ∧
      inp0_ext.reset_n = 1#1 ∧ inp0_ext.ctl_action_sync = 0#1 ∧
      quantumSourceTicks st0 inp0_ext ∧
      (inp1.mach_regfifo_rd &&& ~~~inp1.regfifo_readable) = 0#4 ∧
      (inp1.mach_regfifo_wr &&& ~~~inp1.regfifo_writable) = 0#4 ∧
      inp1.stalling_for_event = 0#1 ∧ inp1.cmatpg = 0#1 := by
  let st0 : PerCoreGlueState :=
    PerCoreGlueState.mk 0#1 0#1 0#1 0#1 0#1 0#1 0#1 0#1 0#32 0#32 0#10 0#10
      0#1 0#1 0#32 0#32 0#1 0#1 0#1 1#1 0#30
  let inpDiv : PerCoreGlueIn :=
    PerCoreGlueIn.mk 0#2 1#1 0#1 0#1 1#1 0#1 0#1 0#1 0#5 0#32 1#1 1#1
      0#4 0#4 0xf#4 0xf#4 0#1 0#1 0#1 0#1 0#12 0#32 0#1 0#32 0#32 0#4 0#32 0#32 0#1 0#2 0#32
  let inpExt : PerCoreGlueIn :=
    PerCoreGlueIn.mk 0#2 1#1 0#1 0#1 1#1 0#1 0#1 1#1 3#5 (1#32 <<< 3) 0#1 1#1
      0#4 0#4 0xf#4 0xf#4 0#1 0#1 0#1 0#1 0#12 0#32 0#1 0#32 0#32 0#4 0#32 0#32 0#1 0#2 0#32
  refine ⟨st0, inpDiv, inpExt, inpDiv, rfl, rfl, rfl, rfl, rfl, rfl,
    Or.inl ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, Or.inr ⟨rfl, by decide, rfl⟩,
    by decide, by decide, rfl, rfl⟩

/-- **ATPG Reset Override (`qPerCoreGlue_core_resetn_cmatpg_override`, `<= std3`):**
At `(reset_n = 0#1, cmatpg = 1#1)`, `qPerCoreGlue` outputs `core_resetn = 1#1` for arbitrary
`a_restart`, matching silicon netlist `CDN = (~a_restart & reset_n) | cmatpg`
(`FRONTEND_NOTES.md:129`, closing Audit R99 `P1-11`). -/
theorem qPerCoreGlue_core_resetn_cmatpg_override
    (st : PerCoreGlueState) (inp : PerCoreGlueIn)
    (hRst0 : inp.reset_n = 0#1) (hAtpg1 : inp.cmatpg = 1#1) :
    (PerCoreGlueOut.ofQ (qPerCoreGlue.stepFn (PerCoreGlueState.toQ st)
      (PerCoreGlueIn.toQ inp)).2).core_resetn = 1#1 := by
  have hOut :
      (PerCoreGlueOut.ofQ (qPerCoreGlue.stepFn (PerCoreGlueState.toQ st)
        (PerCoreGlueIn.toQ inp)).2).core_resetn =
      ((BitVec.ofBool (inp.a_restart == 0#1) &&& inp.reset_n) ||| inp.cmatpg) := rfl
  rw [hOut, hRst0, hAtpg1]
  have h : ∀ x : BitVec 1, ((BitVec.ofBool (x == 0#1) &&& 0#1) ||| 1#1) = 1#1 := by decide
  exact h inp.a_restart

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PerCoreGlue
