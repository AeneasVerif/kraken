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
# Baochip-1x BIO FIFO Hub & Event Aggregation Glue
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.FifoEventGlue`)

Models the FIFO arbitration hub (`bio_bdma.sv:712-778`, pure combinational, `0` FF) and the
event aggregation & FIFO-level comparator logic (`bio_bdma.sv:780-863`, `aclk`, **`82` FF** =
`58` local FF + `24` `scc_ff` FF):

1. **`FifoHub`** (`bio_bdma.sv:712-778`, pure combinational, `0` FF):
   For each FIFO `k ∈ 0..3`, uses 5-level `priority_demux` (`host > core 0 > core 1 > core 2 >
   core 3`; core strobes gated by `en_sync[j]`) to produce `regfifo_wdata[k]`, `regfifo_we[k]`,
   and `regfifo_re[k]`.

2. **`EventGlue`** (`bio_bdma.sv:780-863`, `aclk`, **`82` FF**):
   - Local registers (`58` FF, NO reset):
     - `aggregated_events_hi` (`8` FF = `aggregated_events[31:24]`): 8 FIFO-level comparators
       (2 per FIFO: `eq`/`lt`/`gt` masked by `host_fifo_event_{eq,lt,gt}_mask`)
     - `host_event_set_valid_p` (`1` FF), `host_event_set_p` (`24` FF): retimed OR of host
       main/alias event-set sources and `dma_event_set`
     - `host_event_clr_valid_p` (`1` FF), `host_event_clr_p` (`24` FF): retimed OR of host
       main/alias event-clear sources
   - Primitive instance (`24` FF, asynchronous active-low `reset_n` → `0`):
     - `event_aggregator : SccFfState 24` (`aggregated_events[23:0]`), fed by 5-level 24-bit
       `priority_demux` (`host_p > core 0 > core 1 > core 2 > core 3`) for `set` and `clr`.
   - Output `aggregated_events[31:0] = aggregated_events_hi ++ event_aggregator.q`.

Provenance: mirrors `github.com/baochip/baochip-1x` @ `86d5293` (`tapeout-a1`, CERN-OHL-W-2.0).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.FifoEventGlue

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Prims

public section

/-! ## 1. `FifoHub` (`bio_bdma.sv:712-778`, pure combinational, `0` FF) -/

-- Input bundle of `FifoHub` (4 cores + host main/alias push/pull + `en_sync`).
quartz_struct! FifoHubIn where
  en_sync            : BitVec 4
  mach_regfifo_wr    : QVec (BitVec 4) 4
  mach_regfifo_rd    : QVec (BitVec 4) 4
  mach_regfifo_wdata : QVec (BitVec 32) 4
  push_sync          : BitVec 4
  push_alias_sync    : BitVec 4
  pull_sync          : BitVec 4
  pull_alias_sync    : BitVec 4
  fdin_sync          : QVec (BitVec 32) 4
  fdin_alias_sync    : QVec (BitVec 32) 4

-- Output bundle of `FifoHub` (drives the 4 `regfifo` instances).
quartz_struct! FifoHubOut where
  regfifo_wdata : QVec (BitVec 32) 4
  regfifo_we    : BitVec 4
  regfifo_re    : BitVec 4

/-- Helper: compute `(wdata, we, re)` for FIFO `k` via 3 × `priority_demux` (`LEVELS = 5`). -/
@[expose] def qFifoHubChannel {var fn} (k : Nat)
    (inp : QExpr var fn FifoHubIn.qtype) :
    QEExpr var fn (.pair (.bits 32) (.pair .bool .bool)) :=
  let kIdx : QExpr var fn (.bits 2) := .const (BitVec.ofNat 2 k)
  (quartz|
    let inp := $inp
    let hPush := inp.push_sync[$k] || inp.push_alias_sync[$k]
    let hPull := inp.pull_sync[$k] || inp.pull_alias_sync[$k]
    let hData :=
      (if inp.push_sync[$k] then inp.fdin_sync[$kIdx] else 0#32) |||
      (if inp.push_alias_sync[$k] then inp.fdin_alias_sync[$kIdx] else 0#32)
    let w0 := inp.mach_regfifo_wr[0][$k]
    let w1 := inp.mach_regfifo_wr[1][$k]
    let w2 := inp.mach_regfifo_wr[2][$k]
    let w3 := inp.mach_regfifo_wr[3][$k]
    let wrStb :=
      (w3 && inp.en_sync[3]) ++ (w2 && inp.en_sync[2]) ++
      (w1 && inp.en_sync[1]) ++ (w0 && inp.en_sync[0]) ++ hPush
    let wdata := $(qPriorityDemux5 (quartz| wrStb)
      (quartz| hData)
      (quartz| inp.mach_regfifo_wdata[0]) (quartz| inp.mach_regfifo_wdata[1])
      (quartz| inp.mach_regfifo_wdata[2]) (quartz| inp.mach_regfifo_wdata[3]))
    let we := $(qPriorityDemux5 (quartz| wrStb)
      (quartz| hPush) (quartz| w0) (quartz| w1) (quartz| w2) (quartz| w3))
    let r0 := inp.mach_regfifo_rd[0][$k]
    let r1 := inp.mach_regfifo_rd[1][$k]
    let r2 := inp.mach_regfifo_rd[2][$k]
    let r3 := inp.mach_regfifo_rd[3][$k]
    let rdStb :=
      (r3 && inp.en_sync[3]) ++ (r2 && inp.en_sync[2]) ++
      (r1 && inp.en_sync[1]) ++ (r0 && inp.en_sync[0]) ++ hPull
    let re := $(qPriorityDemux5 (quartz| rdStb)
      (quartz| hPull) (quartz| r0) (quartz| r1) (quartz| r2) (quartz| r3))
    (wdata, (we, re)))

/-- Combinational step for `FifoHub` (`0` FF, all 4 FIFOs). -/
@[expose] def evalFifoHub {var fn} (inp : QExpr var fn FifoHubIn.qtype) :
    QEExpr var fn FifoHubOut.qtype :=
  (quartz|
    let inp := $inp
    let c0 := $(qFifoHubChannel 0 (quartz| inp))
    let c1 := $(qFifoHubChannel 1 (quartz| inp))
    let c2 := $(qFifoHubChannel 2 (quartz| inp))
    let c3 := $(qFifoHubChannel 3 (quartz| inp))
    {
      regfifo_wdata := #[c0.1, c1.1, c2.1, c3.1],
      regfifo_we    := (c3.2).1 ++ (c2.2).1 ++ (c1.2).1 ++ (c0.2).1,
      regfifo_re    := (c3.2).2 ++ (c2.2).2 ++ (c1.2).2 ++ (c0.2).2
      : FifoHubOut
    })

/-- `QCombModule` for `FifoHub` (`0` FF). -/
@[expose] def qFifoHub : QCombModule FifoHubIn.qtype FifoHubOut.qtype :=
  mkCombE "bio_fifo_hub" fun inp => evalFifoHub (QExpr.var inp)

/-! ## 2. `EventGlue` (`bio_bdma.sv:780-863`, `aclk`, `82` FF = `58` local + `24` `scc_ff`) -/

-- State of `EventGlue` (`82` FF = `58` local no-reset + `24` `event_aggregator` async-low).
quartz_struct! EventGlueState where
  aggregated_events_hi   : BitVec 8
  host_event_set_valid_p : BitVec 1
  host_event_set_p       : BitVec 24
  host_event_clr_valid_p : BitVec 1
  host_event_clr_p       : BitVec 24
  event_aggregator       : SccFfState 24

-- Input bundle of `EventGlue` (FIFO levels, host masks/events, DMA events, 4 cores).
quartz_struct! EventGlueIn where
  reset_n                    : BitVec 1
  regfifo_level              : QVec (BitVec 4) 4
  host_fifo_event_level      : QVec (BitVec 4) 8
  host_fifo_event_eq_mask    : BitVec 8
  host_fifo_event_lt_mask    : BitVec 8
  host_fifo_event_gt_mask    : BitVec 8
  host_event_set             : BitVec 24
  host_event_set_valid       : BitVec 1
  host_event_set_alias       : QVec (BitVec 24) 4
  host_event_set_valid_alias : BitVec 4
  host_event_clr             : BitVec 24
  host_event_clr_valid       : BitVec 1
  host_event_clr_alias       : QVec (BitVec 24) 4
  host_event_clr_valid_alias : BitVec 4
  dma_event_set              : BitVec 24
  dma_event_set_valid        : BitVec 1
  event_set                  : QVec (BitVec 24) 4
  event_set_valid            : BitVec 4
  event_clr                  : QVec (BitVec 24) 4
  event_clr_valid            : BitVec 4

-- Output bundle of `EventGlue` (`aggregated_events[31:0]`).
quartz_struct! EventGlueOut where
  aggregated_events : BitVec 32

/-- Helper: one FIFO-level comparator bit `m` (`m = 0..7`, comparing FIFO `m / 2`). -/
@[expose] def qFifoLevelEventBit {var fn} (m : Nat)
    (inp : QExpr var fn EventGlueIn.qtype) : QExpr var fn .bool :=
  let fifoIdx : QExpr var fn (.bits 2) := .const (BitVec.ofNat 2 (m / 2))
  let lvlIdx : QExpr var fn (.bits 3) := .const (BitVec.ofNat 3 m)
  (quartz|
    (($inp).host_fifo_event_eq_mask[$m] &&
      (($inp).regfifo_level[$fifoIdx] == ($inp).host_fifo_event_level[$lvlIdx])) ||
    (($inp).host_fifo_event_lt_mask[$m] &&
      (($inp).regfifo_level[$fifoIdx] < ($inp).host_fifo_event_level[$lvlIdx])) ||
    (($inp).host_fifo_event_gt_mask[$m] &&
      (($inp).regfifo_level[$fifoIdx] > ($inp).host_fifo_event_level[$lvlIdx])))

/-- `aclk` step for `EventGlue` (`82` FF = `58` local + `24` `event_aggregator`). -/
@[expose] def stepEventGlue {var fn}
    (st : QExpr var fn EventGlueState.qtype) (inp : QExpr var fn EventGlueIn.qtype) :
    QEExpr var fn (.pair EventGlueState.qtype EventGlueOut.qtype) :=
  (quartz|
    let st := $st; let inp := $inp
    -- 8 FIFO-level event bits (aggregated_events[31:24])
    let evHiNext :=
      $(qFifoLevelEventBit 7 (quartz| inp)) ++ $(qFifoLevelEventBit 6 (quartz| inp)) ++
      $(qFifoLevelEventBit 5 (quartz| inp)) ++ $(qFifoLevelEventBit 4 (quartz| inp)) ++
      $(qFifoLevelEventBit 3 (quartz| inp)) ++ $(qFifoLevelEventBit 2 (quartz| inp)) ++
      $(qFifoLevelEventBit 1 (quartz| inp)) ++ $(qFifoLevelEventBit 0 (quartz| inp))
    -- Retime host + alias + DMA event set/clear into aclk pipe stage (L810-833)
    let hSetValNext :=
      inp.host_event_set_valid ||
      inp.host_event_set_valid_alias[0] || inp.host_event_set_valid_alias[1] ||
      inp.host_event_set_valid_alias[2] || inp.host_event_set_valid_alias[3] ||
      inp.dma_event_set_valid
    let hSetNext :=
      (if inp.host_event_set_valid then inp.host_event_set else 0#24) |||
      (if inp.host_event_set_valid_alias[0] then inp.host_event_set_alias[0] else 0#24) |||
      (if inp.host_event_set_valid_alias[1] then inp.host_event_set_alias[1] else 0#24) |||
      (if inp.host_event_set_valid_alias[2] then inp.host_event_set_alias[2] else 0#24) |||
      (if inp.host_event_set_valid_alias[3] then inp.host_event_set_alias[3] else 0#24) |||
      (if inp.dma_event_set_valid then inp.dma_event_set else 0#24)
    let hClrValNext :=
      inp.host_event_clr_valid ||
      inp.host_event_clr_valid_alias[0] || inp.host_event_clr_valid_alias[1] ||
      inp.host_event_clr_valid_alias[2] || inp.host_event_clr_valid_alias[3]
    let hClrNext :=
      (if inp.host_event_clr_valid then inp.host_event_clr else 0#24) |||
      (if inp.host_event_clr_valid_alias[0] then inp.host_event_clr_alias[0] else 0#24) |||
      (if inp.host_event_clr_valid_alias[1] then inp.host_event_clr_alias[1] else 0#24) |||
      (if inp.host_event_clr_valid_alias[2] then inp.host_event_clr_alias[2] else 0#24) |||
      (if inp.host_event_clr_valid_alias[3] then inp.host_event_clr_alias[3] else 0#24)
    -- 5-way priority demux: host_p (stb[0]) > core 0..3 (stb[1..4])
    let setStb := inp.event_set_valid ++ st.host_event_set_valid_p
    let eventSetAgg := $(qPriorityDemux5 (quartz| setStb)
      (quartz| st.host_event_set_p)
      (quartz| inp.event_set[0]) (quartz| inp.event_set[1])
      (quartz| inp.event_set[2]) (quartz| inp.event_set[3]))
    let clrStb := inp.event_clr_valid ++ st.host_event_clr_valid_p
    let eventClrAgg := $(qPriorityDemux5 (quartz| clrStb)
      (quartz| st.host_event_clr_p)
      (quartz| inp.event_clr[0]) (quartz| inp.event_clr[1])
      (quartz| inp.event_clr[2]) (quartz| inp.event_clr[3]))
    let sccIn : SccFfIn 24 := {
      reset_n := inp.reset_n,
      set     := eventSetAgg,
      clr     := eventClrAgg,
      clobber := 0#24,
      value   := 0#24
    }
    let sccRes := $(stepSccFf (quartz| st.event_aggregator) (quartz| sccIn))
    let st' : EventGlueState := {
      aggregated_events_hi   := evHiNext,
      host_event_set_valid_p := hSetValNext,
      host_event_set_p       := hSetNext,
      host_event_clr_valid_p := hClrValNext,
      host_event_clr_p       := hClrNext,
      event_aggregator       := sccRes.1
    }
    let out : EventGlueOut := {
      aggregated_events := st.aggregated_events_hi ++ (sccRes.2).q
    }
    (st', out))

/-- Tier-3 `QFns` kernel for `EventGlue` (`82` FF). -/
@[expose] def eventGlueStepFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair EventGlueState.qtype EventGlueIn.qtype)
      (.pair EventGlueState.qtype EventGlueOut.qtype) :=
  (quartz|
    fn step_event_glue (arg : .pair EventGlueState.qtype EventGlueIn.qtype) :
        .pair EventGlueState.qtype EventGlueOut.qtype :=
      $(stepEventGlue (quartz| arg.1) (quartz| arg.2)))

/-- `QSeqModule` for `EventGlue` (`82` FF = `58` local + `24` `event_aggregator`, `aclk`). -/
@[expose] def qEventGlue : QSeqModule EventGlueIn.qtype EventGlueState.qtype EventGlueOut.qtype :=
  mkSeq "bio_event_glue" (eventGlueStepFn _ _)

/-! ## 3. Per-Core Masked Event View Helper (`picorv32_regs_bio` interface) -/

/-- Pure helper for a core's masked event view (`event_mask & aggregated_events`). -/
@[expose] def coreMaskedEvents (event_mask aggregated_events : BitVec 32) : BitVec 32 :=
  event_mask &&& aggregated_events

/-! ## 4. State-Size Lemmas & Well-Formedness (`<= std3`) -/

theorem fifoEventGlue_layout_checks :
    EventGlueState.qtype.size = 82 ∧ EventGlueState.qtype.hasNoPadding = true ∧
    (SccFfState.qtype 24).size = 24 ∧
    EventGlueState.qtype.size - (SccFfState.qtype 24).size = 58 := by
  decide

theorem qFifoHub_wf : qFifoHub.Wf :=
  QFns.wf_of_roundtrip _ (fun _ _ => rfl)

theorem qEventGlue_wf : qEventGlue.Wf :=
  QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.FifoEventGlue
