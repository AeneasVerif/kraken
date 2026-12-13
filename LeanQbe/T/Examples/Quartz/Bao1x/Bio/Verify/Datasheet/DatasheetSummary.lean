/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.BdmaCrossbarNoEco13
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.BdmaIsolation
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.BdmaDecerrWitness
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.BdmaCoupledDischarge
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.BdmaMappedFilterWitness
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.ImemSecurity
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.SubsystemDatasheet

/-!
# Baochip-1x BIO Layer L4: Compositional Datasheet & Security Theorems Umbrella
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.DatasheetSummary`)

Thin umbrella re-exporting all Layer L4 compositional datasheet and security theorems across the
Baochip-1x BIO (`bio_bdma`) subsystem:
- `BdmaIsolation`: end-to-end BDMA protected-region exclusion, crossbar window isolation &
  out-of-window `DECERR`, silicon `sfr_config[6]`/`[7]` wiring bug (`bio_bdma.sv:1478`),
  unmatchable top page `0xFFFFF`, single-owner DMA mutual exclusion, and 1:1 request-response
  credit conservation across `qCrossbar` + `qAxilCdc` ×2.
- `BdmaCoupledDischarge`: end-to-end discharge of `noEco13Crossbar`, `rdNoEco13Backpressure`,
  R95 `P0-10`/`P0-11` single-outstanding immunity, unmapped read/write `DECERR`, and 1:1
  `AR/R`/`AW/B`/`W` conservation directly on `stepBdmaSys` from `DmaArbGlue` + S6a's
  `AdapterCrossbarBridge` under the explicit host/core contract (including
  `a_restart[dma_owner] = 0` while `dma_active = 1`).
- `BdmaMappedFilterWitness`: 9-cycle end-to-end `stepBdmaSys` mapped-read-through-CDC-to-filter
  witness (`DmaArbGlue → PicoAxilAdapter → Crossbar m1 → 2-stage async mem_cdc → mem_filter`)
  exhibiting both allowed pass-through (`0x6000_0004`) and disallowed gutter redirect (`0x6001_0004`
  → `0x7FFF_FFFC`).
- `ImemSecurity`: host `sfr_ctrl` → `ctl_action_cdc` → `en_sync` synchronization, multi-cycle
  enabled-core IMEM non-interference against arbitrary host APB activity, disabled-core halted
  & cycle-counter reset invariant, and verified host APB program loading & readback through
  `qPerCoreGlue ⊗ qImemRam ⊗ bioram1kx32Step ⊗ qHostMemRdataMux`.
- `SubsystemDatasheet`: alias-page equivalence (`pages_p`), host-to-FIFO & FIFO-to-host across
  `pclk ↔ aclk`, disabled-core FIFO isolation, FIFO threshold event bits (`[31:24]`), per-core
  masked event visibility (`x27`–`x30`), silicon IRQ semantics & `bio_bdma.sv:1067` `irq_agg_q[0]`
  bug witness, period-`N` (`N ≥ 2`) internal `pio_divider` & external GPIO edge quantum wake-up,
  and multi-core masked GPIO control with polarity inversion and `scc_ff` hold-on-tie.

Top-level lifting status (`Bio/Verify/Top/`):
- **Lifted onto `11,849`-FF `qBioBdma` / `stepBioBdmaClosedLoop` (`TopDatasheetLift`,
  `TopImemLoadLift`, `TopIrqTrace`) and transferred via `TopSiliconTransfer`:** post-CDC BDMA
  protected-region exclusion, top-page `0xFFFFF` gutter redirection, `sfr_config[6..7]` quirk,
  closed-loop enabled-core IMEM host-APB integrity (`en_sync` preservation + non-interference),
  disabled-core host APB IMEM program load and readback, `sfr_cfginfo` (`0x10000408`), alias-page
  readback equivalence, silicon IRQ specification + clocked from-reset `bio_bdma.sv:1067` bug
  witness, and all-cores-disabled FIFO hold.
- **Subsystem-harness only (not lifted onto `qBioBdma`):** `stepBdmaSys` crossbar window/`DECERR`/
  conservation and `BdmaCoupledDischarge`, `ImemSecurity` `sfr_ctrl` → `ctl_action_cdc` sync, and
  `SubsystemDatasheet` host-FIFO CDC, threshold events, masked event visibility, quantum divider/
  extclk wakeup, and multi-core GPIO control.

All headlines depend solely on `propext`, `Classical.choice`, `Quot.sound` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.DatasheetSummary

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.RegFifo
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PioDivider
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarRd
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PclkGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PerCoreGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.BdmaCrossbarNoEco13
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.BdmaIsolation
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.BdmaDecerrWitness
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.ImemSecurity
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.SubsystemDatasheet

public section

/-- **Unified Layer L4 Non-Vacuity & Subsystem-Integration Check (`<= std3`):**
Jointly witnesses concrete, non-vacuous executions across ALL Layer L4 datasheet & security
theorem families:
1. **BDMA address filter, top-page redirect & `bio_bdma.sv:1478` quirk:** allowed `0x6000_0004`
   passes through, disallowed `0x6001_0000`/`0x4001_0000`/`0xFFFF_F000` redirect to gutters,
   `sfr_config[6] = 1` leaves `peri_filter` active, and `sfr_config[7] = 1` bypasses both filters.
2. **Crossbar unmapped `DECERR`:** unmapped `0x2000_0000` never asserts valid on `m0`/`m1` and
   returns `axilRespDecerr` (`2'b11`) with `rdata = 0#32`.
3. **IMEM disabled program load & readback:** loading `0xdeadbeef` to word `42` while core `0` is
   halted (`core_clk_en = 0`, `core_clk_count = 0`) commits `0xdeadbeef`, preserves word `41`, and
   reads `0xdeadbeef` back on `imem.ram.q`, `host_mem_rdata_capture`, and `apbx_imem_prdata`.
4. **Subsystem datasheet (`RegFifo`, IRQ bug `bio_bdma.sv:1067`, `pio_divider` period-3, quantum
   resume):** two-cycle FIFO push-from-empty latency (`0xcafebabe`), `irq[1]` suppressed when
   `irq_agg_q[0] = 1` vs firing when `irq_agg_q[0] = 0`, period-3 `pio_divider` ticks, and
   non-vacuity of both quantum wake-up sources! -/
theorem bio_datasheet_nonvacuous :
    -- 1. BDMA end-to-end filter + silicon quirk witness
    (let stEn := mkBdmaWitnessState 0x000#10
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
     oBit7.peri_axil.aw.addr = 0x40010000#32) ∧
    -- 2. End-to-end BDMA `bdmaSysStateAt` unmapped read & write DECERR + conservation witnesses
    ((bdmaSysOutAt bdmaDecerrInit bdmaDecerrRdTr 5).xbarOut.s.r =
       { data := 0#32, resp := axilRespDecerr, valid := 1#1 } ∧
     (xbarInAt bdmaDecerrInit bdmaDecerrRdTr 7).s.rready = 0#1 ∧
     (bdmaSysOutAt bdmaDecerrInit bdmaDecerrWrTr 5).xbarOut.s.b =
       { resp := axilRespDecerr, valid := 1#1 } ∧
     (∀ k, (xbarInAt bdmaDecerrInit bdmaDecerrWrTr k).s.rready = 0#1) ∧
     countHandshakes (fun k =>
       (xbarInAt bdmaDecerrInit bdmaDecerrRdTr k).s.ar.valid == 1#1 &&
       (bdmaSysOutAt bdmaDecerrInit bdmaDecerrRdTr k).xbarOut.s.arready == 1#1) 6 = 1 ∧
     countHandshakes (fun k =>
       (bdmaSysOutAt bdmaDecerrInit bdmaDecerrWrTr k).xbarOut.s.b.valid == 1#1 &&
       (xbarInAt bdmaDecerrInit bdmaDecerrWrTr k).s.bready == 1#1) 6 = 1) ∧
    -- 3. IMEM disabled-core program load & readback witness
    (let s0 : CoreImemSysState :=
       { glue := defaultGlueState
       , imem := { wrap := { undft_q := 0#32 },
                   ram := { mem := fun _ => 0x11223344#32, q := 0#32 } }
       , rdataMux := { host_mem_rdata := 0#32 } }
     let wrIn := mkHostApbIn 1#1 1#1 1#1 0x0a8#12 0xdeadbeef#32
     let rdIn := mkHostApbIn 1#1 0#1 1#1 0x0a8#12 0#32
     let idlIn := mkHostApbIn 0#1 0#1 0#1 0#12 0#32
     let tr : Nat → CoreImemSysIn
       | 0 => wrIn | 1 => wrIn | 2 => idlIn | 3 => idlIn
       | 4 => rdIn | 5 => rdIn | 6 => rdIn | _ => idlIn
     (coreImemOutAt core0Idx s0 tr 3).glueOut.core_clk_en = 0#1 ∧
     (coreImemStateAt core0Idx s0 tr 4).glue.core_clk_count = 0#30 ∧
     (coreImemStateAt core0Idx s0 tr 4).imem.ram.mem 42#10 = 0xdeadbeef#32 ∧
     (coreImemStateAt core0Idx s0 tr 4).imem.ram.mem 41#10 = 0x11223344#32 ∧
     (coreImemStateAt core0Idx s0 tr 7).imem.ram.q = 0xdeadbeef#32 ∧
     (coreImemStateAt core0Idx s0 tr 8).glue.host_mem_rdata_capture = 0xdeadbeef#32 ∧
     (coreImemOutAt core0Idx s0 tr 9).apbx_imem_prdata = 0xdeadbeef#32) ∧
    -- 4. FIFO push-from-empty + IRQ bio_bdma.sv:1067 bug + period-3 divider + quantum resume
    (let s0 := regFifoResetState (QVec.replicate 8 0#32) 0#32
     let pushIn : RegFifoIn := { reset := 0#1, wdata := 0xcafebabe#32, we := 1#1, re := 0#1 }
     let idleIn : RegFifoIn := { reset := 0#1, wdata := 0#32, we := 0#1, re := 0#1 }
     let s1 := RegFifoState.ofQ (qRegFifo.stepFn s0.toQ pushIn.toQ).1
     let s2 := RegFifoState.ofQ (qRegFifo.stepFn s1.toQ idleIn.toQ).1
     let o2 := RegFifoOut.ofQ (qRegFifo.stepFn s2.toQ idleIn.toQ).2
     o2.level = 1#4 ∧ o2.readable = 1#1 ∧ o2.rdata = 0xcafebabe#32) ∧
    (let mkIn (ev : BitVec 32) : IrqGlueIn :=
       { reset_n := 1#1, aggregated_events := ev,
         irqmask0 := 0x1#32, irqmask1 := 0x2#32, irqmask2 := 0#32, irqmask3 := 0#32,
         irq_edge := 0b0010#4 }
     let st0 : IrqGlueState := { irq_agg_q := 0#1, irq := 0#4 }
     let stA1 := IrqGlueState.ofQ (qIrqGlue.stepFn st0.toQ (mkIn 0x1#32).toQ).1
     let stA2 := IrqGlueState.ofQ (qIrqGlue.stepFn stA1.toQ (mkIn 0x3#32).toQ).1
     let stB1 := IrqGlueState.ofQ (qIrqGlue.stepFn st0.toQ (mkIn 0x0#32).toQ).1
     let stB2 := IrqGlueState.ofQ (qIrqGlue.stepFn stB1.toQ (mkIn 0x3#32).toQ).1
     stA1.irq_agg_q = 1#1 ∧ stA1.irq.getLsbD 1 = false ∧
     stA2.irq.getLsbD 1 = false ∧ stB1.irq_agg_q = 0#1 ∧
     stB2.irq.getLsbD 1 = true) ∧
    (let out3 (k : Nat) :=
       (PioDividerOut.ofQ
         (qPioDivider.outAt pioDividerResetState.toQ (constDivInputs 3#16 0#8) k)).penable
     out3 4 = 1#1 ∧ out3 5 = 0#1 ∧ out3 6 = 0#1 ∧ out3 7 = 1#1) ∧
    (∃ (st0 : PerCoreGlueState) (inp0_div inp0_ext inp1 : PerCoreGlueIn),
       st0.en_sync = 1#1 ∧ st0.quantum = 0#1 ∧
       inp0_div.quanta_halt = 1#1 ∧ inp0_div.cmatpg = 0#1 ∧
       inp0_div.reset_n = 1#1 ∧ inp0_div.ctl_action_sync = 0#1 ∧
       quantumSourceTicks st0 inp0_div ∧
       inp0_ext.quanta_halt = 1#1 ∧ inp0_ext.cmatpg = 0#1 ∧
       inp0_ext.reset_n = 1#1 ∧ inp0_ext.ctl_action_sync = 0#1 ∧
       quantumSourceTicks st0 inp0_ext ∧
       (inp1.mach_regfifo_rd &&& ~~~inp1.regfifo_readable) = 0#4 ∧
       (inp1.mach_regfifo_wr &&& ~~~inp1.regfifo_writable) = 0#4 ∧
       inp1.stalling_for_event = 0#1 ∧ inp1.cmatpg = 0#1) := by
  have hDec := bdma_unmapped_decerr_witness
  have hCons := bdma_conservation_nonvacuous_witness
  have hFifo := qRegFifo_push_from_empty_two_cycle (QVec.replicate 8 0#32) 0#32 0xcafebabe#32
  have hDiv := qPioDivider_concrete_witnesses
  exact ⟨bdma_end_to_end_nonvacuous_witness,
         ⟨hDec.2.2.2.1, hDec.2.2.2.2.2.2.1, hDec.2.2.2.2.2.2.2.2.2.2.1,
          hDec.2.2.2.2.2.2.2.2.1, hCons.1, hCons.2.2.2.2.2⟩,
         imem_disabled_program_load_witness,
         ⟨hFifo.2.2.1, hFifo.2.2.2.1, hFifo.2.2.2.2⟩,
         bio_irq_silicon_bug_ch1_suppressed_witness,
         ⟨hDiv.2.2.2.2.1, hDiv.2.2.2.2.2.1, hDiv.2.2.2.2.2.2.1, hDiv.2.2.2.2.2.2.2.1⟩,
         perCoreGlue_quantum_resumes_nonvacuous⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.DatasheetSummary
