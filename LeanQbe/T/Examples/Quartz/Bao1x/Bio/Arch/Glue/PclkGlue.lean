/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# Baochip-1x BIO `pclk`-Domain Top-Level Glue
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PclkGlue`)

Models all top-level `pclk`-domain flip-flops directly inside `bio_bdma` (`181` FF exact):

1. **`HostReadbackSync`** (`bio_bdma.sv:431-435`, `pclk`, NO reset, `176` FF):
   - `pclk_regfifo_level` (`4 × 4 = 16` FF): captures `regfifo_level[0..3]`
   - `fdout` (`4 × 32 = 128` FF): captures `regfifo_rdata[0..3]`
   - `pclk_event_status` (`32` FF): captures `aggregated_events`.

2. **`IrqGlue`** (`bio_bdma.sv:1050-1074`, `pclk`, `5` FF):
   - `irq_agg[i] = (irqmask[i] & aggregated_events) != 0` (combinational, `i = 0..3`)
   - `irq_agg_q` (`1` FF, NO reset): captures `irq_agg[0]` ONLY.
     **Confirmed silicon/RTL quirk:** `bio_bdma.sv:1067` writes `irq[i] <= irq_agg[i] & ~irq_agg_q;`
     (missing `[i]` index), truncating `~irq_agg_q` to bit 0 (`~irq_agg_q[0]`) for all 4 channels.
     Synthesis pruned `irq_agg_q[3:1]` (3 bits), leaving `1` FF (`irq_agg_q_reg_0_`) in the netlist.
   - `irq` (`4` FF, asynchronous active-low `reset_n` → `0`):
     `irq[i] <= if irq_edge[i] then irq_agg[i] && !irq_agg_q else irq_agg[i]`.

Note: The `36` ungrouped `apb_ac2r`/`apb_acr`/`apb_asr` flip-flops (`sfr_ctrl_self_clear_bits` 8b
+ `28 × *_ar`) belong to workstream S5 (`Bio/Arch/ApbSfr.lean` / `SfrBank`) and are NOT duplicated
here. Total `pclk` local flops owned by S8: `176 + 5 = 181` FF.

Provenance: mirrors `github.com/baochip/baochip-1x` @ `86d5293` (`tapeout-a1`, CERN-OHL-W-2.0).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PclkGlue

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch

public section

/-! ## 1. `HostReadbackSync` (`bio_bdma.sv:431-435`, `pclk`, no reset, `176` FF) -/

-- State of `HostReadbackSync` (`176` FF, `pclk`, no reset).
quartz_struct! HostReadbackSyncState where
  pclk_regfifo_level : QVec (BitVec 4) 4
  fdout              : QVec (BitVec 32) 4
  pclk_event_status  : BitVec 32

-- Input bundle of `HostReadbackSync` (driven from `aclk` FIFOs and `EventGlue`).
quartz_struct! HostReadbackSyncIn where
  regfifo_level     : QVec (BitVec 4) 4
  regfifo_rdata     : QVec (BitVec 32) 4
  aggregated_events : BitVec 32

-- Output bundle of `HostReadbackSync` (feeds `sfr_flevel`, `sfr_rxf*`, `sfr_event_status`).
quartz_struct! HostReadbackSyncOut where
  pclk_regfifo_level : QVec (BitVec 4) 4
  fdout              : QVec (BitVec 32) 4
  pclk_event_status  : BitVec 32

/-- `pclk` step for `HostReadbackSync` (`176` FF, no reset). -/
@[expose] def stepHostReadbackSync {var fn}
    (st : QExpr var fn HostReadbackSyncState.qtype)
    (inp : QExpr var fn HostReadbackSyncIn.qtype) :
    QEExpr var fn (.pair HostReadbackSyncState.qtype HostReadbackSyncOut.qtype) :=
  (quartz|
    let st := $st; let inp := $inp
    let st' : HostReadbackSyncState := {
      pclk_regfifo_level := inp.regfifo_level,
      fdout              := inp.regfifo_rdata,
      pclk_event_status  := inp.aggregated_events
    }
    let out : HostReadbackSyncOut := {
      pclk_regfifo_level := st.pclk_regfifo_level,
      fdout              := st.fdout,
      pclk_event_status  := st.pclk_event_status
    }
    (st', out))

/-- Tier-3 `QFns` kernel for `HostReadbackSync` (`176` FF). -/
@[expose] def hostReadbackSyncStepFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair HostReadbackSyncState.qtype HostReadbackSyncIn.qtype)
      (.pair HostReadbackSyncState.qtype HostReadbackSyncOut.qtype) :=
  (quartz|
    fn step_host_readback_sync (arg : .pair HostReadbackSyncState.qtype HostReadbackSyncIn.qtype) :
        .pair HostReadbackSyncState.qtype HostReadbackSyncOut.qtype :=
      $(stepHostReadbackSync (quartz| arg.1) (quartz| arg.2)))

/-- `QSeqModule` for `HostReadbackSync` (`176` FF, `pclk`, no reset). -/
@[expose] def qHostReadbackSync :
    QSeqModule HostReadbackSyncIn.qtype HostReadbackSyncState.qtype HostReadbackSyncOut.qtype :=
  mkSeq "bio_host_readback_sync" (hostReadbackSyncStepFn _ _)

/-! ## 2. `IrqGlue` (`bio_bdma.sv:1050-1074`, `pclk`, `5` FF = `4` async-low + `1` no-reset) -/

-- State of `IrqGlue` (`5` FF exact: `irq_agg_q` 1b no-reset + `irq` 4b async active-low reset).
quartz_struct! IrqGlueState where
  irq_agg_q : BitVec 1
  irq       : BitVec 4

-- Input bundle of `IrqGlue` (from SFR `irqmask0..3`, `irq_edge`, and `aggregated_events`).
quartz_struct! IrqGlueIn where
  reset_n           : BitVec 1
  aggregated_events : BitVec 32
  irqmask0          : BitVec 32
  irqmask1          : BitVec 32
  irqmask2          : BitVec 32
  irqmask3          : BitVec 32
  irq_edge          : BitVec 4

-- Output bundle of `IrqGlue` (`irq[3:0]` top-level output + combinational `irq_agg[3:0]`).
quartz_struct! IrqGlueOut where
  irq     : BitVec 4
  irq_agg : BitVec 4

/-- `pclk` step for `IrqGlue` (`5` FF: matches silicon `irq_agg_q[0]` truncation on L1067). -/
@[expose] def stepIrqGlue {var fn}
    (st : QExpr var fn IrqGlueState.qtype) (inp : QExpr var fn IrqGlueIn.qtype) :
    QEExpr var fn (.pair IrqGlueState.qtype IrqGlueOut.qtype) :=
  (quartz|
    let st := $st; let inp := $inp
    let a0 := (inp.irqmask0 &&& inp.aggregated_events) != 0#32
    let a1 := (inp.irqmask1 &&& inp.aggregated_events) != 0#32
    let a2 := (inp.irqmask2 &&& inp.aggregated_events) != 0#32
    let a3 := (inp.irqmask3 &&& inp.aggregated_events) != 0#32
    let agg := a3 ++ a2 ++ a1 ++ a0
    let prev0 := st.irq_agg_q
    let i0 := if inp.irq_edge[0] then a0 && !prev0 else a0
    let i1 := if inp.irq_edge[1] then a1 && !prev0 else a1
    let i2 := if inp.irq_edge[2] then a2 && !prev0 else a2
    let i3 := if inp.irq_edge[3] then a3 && !prev0 else a3
    let irqNext := if !inp.reset_n then 0#4 else i3 ++ i2 ++ i1 ++ i0
    let st' : IrqGlueState := { irq_agg_q := a0, irq := irqNext }
    let out : IrqGlueOut := { irq := st.irq, irq_agg := agg }
    (st', out))

/-- Tier-3 `QFns` kernel for `IrqGlue` (`5` FF). -/
@[expose] def irqGlueStepFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair IrqGlueState.qtype IrqGlueIn.qtype)
      (.pair IrqGlueState.qtype IrqGlueOut.qtype) :=
  (quartz|
    fn step_irq_glue (arg : .pair IrqGlueState.qtype IrqGlueIn.qtype) :
        .pair IrqGlueState.qtype IrqGlueOut.qtype :=
      $(stepIrqGlue (quartz| arg.1) (quartz| arg.2)))

/-- `QSeqModule` for `IrqGlue` (`5` FF, `pclk`). -/
@[expose] def qIrqGlue : QSeqModule IrqGlueIn.qtype IrqGlueState.qtype IrqGlueOut.qtype :=
  mkSeq "bio_irq_glue" (irqGlueStepFn _ _)

/-! ## 3. Composed `PclkGlue` (`181` FF = `176 HostReadbackSync` + `5 IrqGlue`) -/

-- Combined state of all S8-owned `pclk`-domain glue (`181` FF exact).
quartz_struct! PclkGlueState where
  readback : HostReadbackSyncState
  irq      : IrqGlueState

-- Combined input bundle for `PclkGlue` (includes `host_mem_rdata` for `apbx_imem` pass-through).
quartz_struct! PclkGlueIn where
  reset_n           : BitVec 1
  regfifo_level     : QVec (BitVec 4) 4
  regfifo_rdata     : QVec (BitVec 32) 4
  aggregated_events : BitVec 32
  irqmask0          : BitVec 32
  irqmask1          : BitVec 32
  irqmask2          : BitVec 32
  irqmask3          : BitVec 32
  irq_edge          : BitVec 4
  host_mem_rdata    : BitVec 32

-- Combined output bundle for `PclkGlue` (including `apbx`/`apbx_fifo`/`apbx_imem` tie-offs).
quartz_struct! PclkGlueOut where
  pclk_regfifo_level : QVec (BitVec 4) 4
  fdout              : QVec (BitVec 32) 4
  pclk_event_status  : BitVec 32
  irq                : BitVec 4
  irq_agg            : BitVec 4
  apbx_pready        : BitVec 1
  apbx_pslverr       : BitVec 1
  apbx_fifo_pready   : BitVec 4
  apbx_fifo_pslverr  : BitVec 4
  apbx_imem_pready   : BitVec 4
  apbx_imem_pslverr  : BitVec 4
  apbx_imem_prdata   : BitVec 32

/-- `pclk` step for composed `PclkGlue` (`181` FF). -/
@[expose] def stepPclkGlue {var fn}
    (st : QExpr var fn PclkGlueState.qtype) (inp : QExpr var fn PclkGlueIn.qtype) :
    QEExpr var fn (.pair PclkGlueState.qtype PclkGlueOut.qtype) :=
  (quartz|
    let st := $st; let inp := $inp
    let rbIn : HostReadbackSyncIn := {
      regfifo_level     := inp.regfifo_level,
      regfifo_rdata     := inp.regfifo_rdata,
      aggregated_events := inp.aggregated_events
    }
    let rbRes := $(stepHostReadbackSync (quartz| st.readback) (quartz| rbIn))
    let irqIn : IrqGlueIn := {
      reset_n           := inp.reset_n,
      aggregated_events := inp.aggregated_events,
      irqmask0          := inp.irqmask0,
      irqmask1          := inp.irqmask1,
      irqmask2          := inp.irqmask2,
      irqmask3          := inp.irqmask3,
      irq_edge          := inp.irq_edge
    }
    let irqRes := $(stepIrqGlue (quartz| st.irq) (quartz| irqIn))
    let st' : PclkGlueState := { readback := rbRes.1, irq := irqRes.1 }
    let out : PclkGlueOut := {
      pclk_regfifo_level := (rbRes.2).pclk_regfifo_level,
      fdout              := (rbRes.2).fdout,
      pclk_event_status  := (rbRes.2).pclk_event_status,
      irq                := (irqRes.2).irq,
      irq_agg            := (irqRes.2).irq_agg,
      apbx_pready        := 1#1,
      apbx_pslverr       := 0#1,
      apbx_fifo_pready   := 0xf#4,
      apbx_fifo_pslverr  := 0x0#4,
      apbx_imem_pready   := 0xf#4,
      apbx_imem_pslverr  := 0x0#4,
      apbx_imem_prdata   := inp.host_mem_rdata
    }
    (st', out))

/-- Tier-3 `QFns` kernel for `PclkGlue` (`181` FF). -/
@[expose] def pclkGlueStepFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair PclkGlueState.qtype PclkGlueIn.qtype)
      (.pair PclkGlueState.qtype PclkGlueOut.qtype) :=
  (quartz|
    fn step_pclk_glue (arg : .pair PclkGlueState.qtype PclkGlueIn.qtype) :
        .pair PclkGlueState.qtype PclkGlueOut.qtype :=
      $(stepPclkGlue (quartz| arg.1) (quartz| arg.2)))

/-- `QSeqModule` for `PclkGlue` (`181` FF, `pclk`). -/
@[expose] def qPclkGlue : QSeqModule PclkGlueIn.qtype PclkGlueState.qtype PclkGlueOut.qtype :=
  mkSeq "bio_pclk_glue" (pclkGlueStepFn _ _)

/-! ## 4. State-Size Lemmas & Well-Formedness (`<= std3`) -/

theorem pclkGlue_layout_checks :
    HostReadbackSyncState.qtype.size = 176 ∧ HostReadbackSyncState.qtype.hasNoPadding = true ∧
    IrqGlueState.qtype.size = 5 ∧ IrqGlueState.qtype.hasNoPadding = true ∧
    PclkGlueState.qtype.size = 181 ∧ PclkGlueState.qtype.hasNoPadding = true := by
  decide

theorem qHostReadbackSync_wf : qHostReadbackSync.Wf :=
  QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)

theorem qIrqGlue_wf : qIrqGlue.Wf :=
  QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)

theorem qPclkGlue_wf : qPclkGlue.Wf :=
  QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PclkGlue
