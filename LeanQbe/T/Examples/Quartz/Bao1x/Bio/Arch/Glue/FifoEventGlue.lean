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

/-! ## 5. Functional Theorems: FIFO Hub Priority, Event Aggregation, & Masked View (`<= std3`) -/

/-- **Disabled-core FIFO isolation:** when the host issues no push/pull and all cores are
disabled (`en_sync = 0#4`), `FifoHub` asserts zero write enables and zero read enables. -/
theorem fifoHub_disabled_no_ops (inp : FifoHubIn)
    (hen : inp.en_sync = 0#4)
    (hpsh : inp.push_sync = 0#4) (hpsha : inp.push_alias_sync = 0#4)
    (hpul : inp.pull_sync = 0#4) (hpula : inp.pull_alias_sync = 0#4) :
    let out := FifoHubOut.ofQ (evalQFns qFifoHub.body (FifoHubIn.toQ inp))
    out.regfifo_we = 0#4 ∧ out.regfifo_re = 0#4 := by
  have hch (k : Nat) (hk : k < 4) :
      let ch := (qFifoHubChannel k (QExpr.var (FifoHubIn.toQ inp))).interp
      ch.2.1 = 0#1 ∧ ch.2.2 = 0#1 := by
    cases inp with
    | mk en wr rd wd ps psa pl pla fd fda =>
      dsimp only at hen hpsh hpsha hpul hpula
      subst hen; subst hpsh; subst hpsha; subst hpul; subst hpula
      have haux (x0 x1 x2 x3 : BitVec 1) :
          let s : BitVec 5 :=
            ((x3 &&& (0#4).extractLsb' 3 1) ++
             ((x2 &&& (0#4).extractLsb' 2 1) ++
              ((x1 &&& (0#4).extractLsb' 1 1) ++
               ((x0 &&& (0#4).extractLsb' 0 1) ++
                ((0#4).extractLsb' k 1 ||| (0#4).extractLsb' k 1)).cast
                  (Nat.add_comm 1 1)).cast
                  (Nat.add_comm 1 2)).cast
                  (Nat.add_comm 1 3)).cast (Nat.add_comm 1 4)
          (if (s.extractLsb' 0 1 != 0#1) = true then
            (0#4).extractLsb' k 1 ||| (0#4).extractLsb' k 1
           else if (s.extractLsb' 1 1 != 0#1) = true then x0
           else if (s.extractLsb' 2 1 != 0#1) = true then x1
           else if (s.extractLsb' 3 1 != 0#1) = true then x2
           else if (s.extractLsb' 4 1 != 0#1) = true then x3
           else 0#1) = 0#1 := by
        have hk0 : (0#4).extractLsb' k 1 = 0#1 := by rw [extractLsb1_eq_ofBool]; simp
        rw [hk0]; revert x0 x1 x2 x3; decide
      exact ⟨haux _ _ _ _, haux _ _ _ _⟩
  have h0 := hch 0 (by decide)
  have h1 := hch 1 (by decide)
  have h2 := hch 2 (by decide)
  have h3 := hch 3 (by decide)
  have hwe :
      (FifoHubOut.ofQ (evalQFns qFifoHub.body (FifoHubIn.toQ inp))).regfifo_we =
      ((qFifoHubChannel 3 (QExpr.var (FifoHubIn.toQ inp))).interp.2.1 ++
       ((qFifoHubChannel 2 (QExpr.var (FifoHubIn.toQ inp))).interp.2.1 ++
        ((qFifoHubChannel 1 (QExpr.var (FifoHubIn.toQ inp))).interp.2.1 ++
         (qFifoHubChannel 0 (QExpr.var (FifoHubIn.toQ inp))).interp.2.1).cast
          (Nat.add_comm 1 1)).cast (Nat.add_comm 1 2)).cast (Nat.add_comm 1 3) := rfl
  have hre :
      (FifoHubOut.ofQ (evalQFns qFifoHub.body (FifoHubIn.toQ inp))).regfifo_re =
      ((qFifoHubChannel 3 (QExpr.var (FifoHubIn.toQ inp))).interp.2.2 ++
       ((qFifoHubChannel 2 (QExpr.var (FifoHubIn.toQ inp))).interp.2.2 ++
        ((qFifoHubChannel 1 (QExpr.var (FifoHubIn.toQ inp))).interp.2.2 ++
         (qFifoHubChannel 0 (QExpr.var (FifoHubIn.toQ inp))).interp.2.2).cast
          (Nat.add_comm 1 1)).cast (Nat.add_comm 1 2)).cast (Nat.add_comm 1 3) := rfl
  dsimp only
  rw [hwe, hre, h0.1, h1.1, h2.1, h3.1, h0.2, h1.2, h2.2, h3.2]
  exact ⟨by decide, by decide⟩

/-- **FIFO hub 5-way priority order (`bio_bdma.sv:714-777`):**
for any FIFO channel `k < 4`, `qFifoHubChannel k` (instantiated ×4 in `qFifoHub`) arbitrates
`regfifo_wdata[k]` in strict priority order `host (push_sync[k] | push_alias_sync[k]) >
core 0 (gated by en_sync[0]) > core 1 > core 2 > core 3 > 0#32`, and drives `regfifo_we[k]` /
`regfifo_re[k]` iff at least one enabled requester is active on channel `k`. -/
theorem fifoHub_channel_priority_order (inp : FifoHubIn) (k : Nat) (_hk : k < 4)
    (wr0 wr1 wr2 wr3 rd0 rd1 rd2 rd3 : BitVec 4)
    (wd0 wd1 wd2 wd3 : BitVec 32)
    (hwr : inp.mach_regfifo_wr = .cons wr0 (.cons wr1 (.cons wr2 (.cons wr3 .nil))))
    (hrd : inp.mach_regfifo_rd = .cons rd0 (.cons rd1 (.cons rd2 (.cons rd3 .nil))))
    (hwd : inp.mach_regfifo_wdata = .cons wd0 (.cons wd1 (.cons wd2 (.cons wd3 .nil)))) :
    let ch := (qFifoHubChannel k (QExpr.var (FifoHubIn.toQ inp))).interp
    let hPush := inp.push_sync.getLsbD k || inp.push_alias_sync.getLsbD k
    let hPull := inp.pull_sync.getLsbD k || inp.pull_alias_sync.getLsbD k
    let hData :=
      (if inp.push_sync.getLsbD k then inp.fdin_sync.getD 0#32 k else 0#32) |||
      (if inp.push_alias_sync.getLsbD k then inp.fdin_alias_sync.getD 0#32 k else 0#32)
    let w0 := wr0.getLsbD k && inp.en_sync.getLsbD 0
    let w1 := wr1.getLsbD k && inp.en_sync.getLsbD 1
    let w2 := wr2.getLsbD k && inp.en_sync.getLsbD 2
    let w3 := wr3.getLsbD k && inp.en_sync.getLsbD 3
    let r0 := rd0.getLsbD k && inp.en_sync.getLsbD 0
    let r1 := rd1.getLsbD k && inp.en_sync.getLsbD 1
    let r2 := rd2.getLsbD k && inp.en_sync.getLsbD 2
    let r3 := rd3.getLsbD k && inp.en_sync.getLsbD 3
    ch.1 = (if hPush then hData else if w0 then wd0 else if w1 then wd1
            else if w2 then wd2 else if w3 then wd3 else 0#32) ∧
    ch.2.1 = BitVec.ofBool (hPush || w0 || w1 || w2 || w3) ∧
    ch.2.2 = BitVec.ofBool (hPull || r0 || r1 || r2 || r3) := by
  cases inp with
  | mk en wr rd wd ps psa pl pla fd fda =>
    dsimp only at hwr hrd hwd; subst hwr; subst hrd; subst hwd
    have hst (a0 a1 a2 a3 a4 : BitVec 1) :
        let s : BitVec 5 :=
          (a4 ++ (a3 ++ (a2 ++ (a1 ++ a0).cast (Nat.add_comm 1 1)).cast
            (Nat.add_comm 1 2)).cast (Nat.add_comm 1 3)).cast (Nat.add_comm 1 4)
        (s.extractLsb' 0 1 != 0#1) = a0.getLsbD 0 ∧
        (s.extractLsb' 1 1 != 0#1) = a1.getLsbD 0 ∧
        (s.extractLsb' 2 1 != 0#1) = a2.getLsbD 0 ∧
        (s.extractLsb' 3 1 != 0#1) = a3.getLsbD 0 ∧
        (s.extractLsb' 4 1 != 0#1) = a4.getLsbD 0 := by
      revert a0 a1 a2 a3 a4; decide
    have hor1 (x y : BitVec 1) : (x ||| y).getLsbD 0 = (x.getLsbD 0 || y.getLsbD 0) := by
      revert x y; decide
    have hand1 (x y : BitVec 1) : (x &&& y).getLsbD 0 = (x.getLsbD 0 && y.getLsbD 0) := by
      revert x y; decide
    have hwe1 (p0 e0 e1 e2 e3 x0 x1 x2 x3 : BitVec 1) :
        let s : BitVec 5 :=
          ((x3 &&& e3) ++ ((x2 &&& e2) ++ ((x1 &&& e1) ++ ((x0 &&& e0) ++ p0).cast
            (Nat.add_comm 1 1)).cast (Nat.add_comm 1 2)).cast
            (Nat.add_comm 1 3)).cast (Nat.add_comm 1 4)
        (if (s.extractLsb' 0 1 != 0#1) = true then p0
         else if (s.extractLsb' 1 1 != 0#1) = true then x0
         else if (s.extractLsb' 2 1 != 0#1) = true then x1
         else if (s.extractLsb' 3 1 != 0#1) = true then x2
         else if (s.extractLsb' 4 1 != 0#1) = true then x3
         else 0#1) =
        BitVec.ofBool (p0.getLsbD 0 || (x0.getLsbD 0 && e0.getLsbD 0) ||
          (x1.getLsbD 0 && e1.getLsbD 0) || (x2.getLsbD 0 && e2.getLsbD 0) ||
          (x3.getLsbD 0 && e3.getLsbD 0)) := by
      revert p0 e0 e1 e2 e3 x0 x1 x2 x3; decide
    have hmod : (BitVec.ofNat 2 k).toNat = k := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt _hk]
    let inp0 := FifoHubIn.mk en
      (.cons wr0 (.cons wr1 (.cons wr2 (.cons wr3 .nil))))
      (.cons rd0 (.cons rd1 (.cons rd2 (.cons rd3 .nil))))
      (.cons wd0 (.cons wd1 (.cons wd2 (.cons wd3 .nil))))
      ps psa pl pla fd fda
    let hPshB := ps.extractLsb' k 1 ||| psa.extractLsb' k 1
    let hPulB := pl.extractLsb' k 1 ||| pla.extractLsb' k 1
    let wStb : BitVec 5 :=
      ((wr3.extractLsb' k 1 &&& en.extractLsb' 3 1) ++
       ((wr2.extractLsb' k 1 &&& en.extractLsb' 2 1) ++
        ((wr1.extractLsb' k 1 &&& en.extractLsb' 1 1) ++
         ((wr0.extractLsb' k 1 &&& en.extractLsb' 0 1) ++ hPshB).cast
           (Nat.add_comm 1 1)).cast (Nat.add_comm 1 2)).cast
           (Nat.add_comm 1 3)).cast (Nat.add_comm 1 4)
    let rStb : BitVec 5 :=
      ((rd3.extractLsb' k 1 &&& en.extractLsb' 3 1) ++
       ((rd2.extractLsb' k 1 &&& en.extractLsb' 2 1) ++
        ((rd1.extractLsb' k 1 &&& en.extractLsb' 1 1) ++
         ((rd0.extractLsb' k 1 &&& en.extractLsb' 0 1) ++ hPulB).cast
           (Nat.add_comm 1 1)).cast (Nat.add_comm 1 2)).cast
           (Nat.add_comm 1 3)).cast (Nat.add_comm 1 4)
    let hDatB :=
      (if (ps.extractLsb' k 1 != 0#1) = true then fd.getD 0#32 (BitVec.ofNat 2 k).toNat else 0#32)
      |||
      (if (psa.extractLsb' k 1 != 0#1) = true then fda.getD 0#32 (BitVec.ofNat 2 k).toNat else 0#32)
    have hc1 : (qFifoHubChannel k (QExpr.var (FifoHubIn.toQ inp0))).interp.1 =
        (if (wStb.extractLsb' 0 1 != 0#1) = true then hDatB
         else if (wStb.extractLsb' 1 1 != 0#1) = true then wd0
         else if (wStb.extractLsb' 2 1 != 0#1) = true then wd1
         else if (wStb.extractLsb' 3 1 != 0#1) = true then wd2
         else if (wStb.extractLsb' 4 1 != 0#1) = true then wd3
         else 0#32) := rfl
    have hc21 : (qFifoHubChannel k (QExpr.var (FifoHubIn.toQ inp0))).interp.2.1 =
        (if (wStb.extractLsb' 0 1 != 0#1) = true then hPshB
         else if (wStb.extractLsb' 1 1 != 0#1) = true then wr0.extractLsb' k 1
         else if (wStb.extractLsb' 2 1 != 0#1) = true then wr1.extractLsb' k 1
         else if (wStb.extractLsb' 3 1 != 0#1) = true then wr2.extractLsb' k 1
         else if (wStb.extractLsb' 4 1 != 0#1) = true then wr3.extractLsb' k 1
         else 0#1) := rfl
    have hc22 : (qFifoHubChannel k (QExpr.var (FifoHubIn.toQ inp0))).interp.2.2 =
        (if (rStb.extractLsb' 0 1 != 0#1) = true then hPulB
         else if (rStb.extractLsb' 1 1 != 0#1) = true then rd0.extractLsb' k 1
         else if (rStb.extractLsb' 2 1 != 0#1) = true then rd1.extractLsb' k 1
         else if (rStb.extractLsb' 3 1 != 0#1) = true then rd2.extractLsb' k 1
         else if (rStb.extractLsb' 4 1 != 0#1) = true then rd3.extractLsb' k 1
         else 0#1) := rfl
    dsimp only [inp0] at hc1 hc21 hc22
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · rw [hc1]
      have hs := hst hPshB
        (wr0.extractLsb' k 1 &&& en.extractLsb' 0 1)
        (wr1.extractLsb' k 1 &&& en.extractLsb' 1 1)
        (wr2.extractLsb' k 1 &&& en.extractLsb' 2 1)
        (wr3.extractLsb' k 1 &&& en.extractLsb' 3 1)
      dsimp only [wStb, hDatB]
      rw [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2,
          hor1, hand1, hand1, hand1, hand1,
          extractLsb1_ne_zero ps k, extractLsb1_ne_zero psa k, hmod]
      simp only [extractLsb1_eq_ofBool, BitVec.getLsbD_ofBool, decide_true, Bool.true_and]
    · rw [hc21]
      dsimp only [wStb]
      rw [hwe1 hPshB (en.extractLsb' 0 1) (en.extractLsb' 1 1) (en.extractLsb' 2 1)
            (en.extractLsb' 3 1) (wr0.extractLsb' k 1) (wr1.extractLsb' k 1)
            (wr2.extractLsb' k 1) (wr3.extractLsb' k 1), hor1]
      simp only [extractLsb1_eq_ofBool, BitVec.getLsbD_ofBool, decide_true, Bool.true_and]
    · rw [hc22]
      dsimp only [rStb]
      rw [hwe1 hPulB (en.extractLsb' 0 1) (en.extractLsb' 1 1) (en.extractLsb' 2 1)
            (en.extractLsb' 3 1) (rd0.extractLsb' k 1) (rd1.extractLsb' k 1)
            (rd2.extractLsb' k 1) (rd3.extractLsb' k 1), hor1]
      simp only [extractLsb1_eq_ofBool, BitVec.getLsbD_ofBool, decide_true, Bool.true_and]

/-- Asynchronous active-low reset clears `event_aggregator` (events `0..23`) to `0#24`. -/
theorem eventGlue_reset_lo (st : EventGlueState) (inp : EventGlueIn)
    (hrst : inp.reset_n = 0#1) :
    (EventGlueState.ofQ
      (qEventGlue.stepFn (EventGlueState.toQ st) (EventGlueIn.toQ inp)).1).event_aggregator.q =
      0#24 := by
  cases inp with
  | mk reset_n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    dsimp only at hrst; subst hrst; rfl

/-- **Host + alias + DMA event retiming (`bio_bdma.sv:810-833`):**
the `aclk` pipeline registers OR main host, all 4 page aliases, and (for set) `dma_event_set`. -/
theorem eventGlue_host_retime (st : EventGlueState) (inp : EventGlueIn)
    (sa0 sa1 sa2 sa3 ca0 ca1 ca2 ca3 : BitVec 24)
    (hsa : inp.host_event_set_alias = .cons sa0 (.cons sa1 (.cons sa2 (.cons sa3 .nil))))
    (hca : inp.host_event_clr_alias = .cons ca0 (.cons ca1 (.cons ca2 (.cons ca3 .nil)))) :
    let next := EventGlueState.ofQ
      (qEventGlue.stepFn (EventGlueState.toQ st) (EventGlueIn.toQ inp)).1
    next.host_event_set_valid_p =
      BitVec.ofBool (inp.host_event_set_valid.getLsbD 0 ||
        inp.host_event_set_valid_alias.getLsbD 0 || inp.host_event_set_valid_alias.getLsbD 1 ||
        inp.host_event_set_valid_alias.getLsbD 2 || inp.host_event_set_valid_alias.getLsbD 3 ||
        inp.dma_event_set_valid.getLsbD 0) ∧
    next.host_event_set_p =
      ((if inp.host_event_set_valid.getLsbD 0 then inp.host_event_set else 0#24) |||
       (if inp.host_event_set_valid_alias.getLsbD 0 then sa0 else 0#24) |||
       (if inp.host_event_set_valid_alias.getLsbD 1 then sa1 else 0#24) |||
       (if inp.host_event_set_valid_alias.getLsbD 2 then sa2 else 0#24) |||
       (if inp.host_event_set_valid_alias.getLsbD 3 then sa3 else 0#24) |||
       (if inp.dma_event_set_valid.getLsbD 0 then inp.dma_event_set else 0#24)) ∧
    next.host_event_clr_valid_p =
      BitVec.ofBool (inp.host_event_clr_valid.getLsbD 0 ||
        inp.host_event_clr_valid_alias.getLsbD 0 || inp.host_event_clr_valid_alias.getLsbD 1 ||
        inp.host_event_clr_valid_alias.getLsbD 2 || inp.host_event_clr_valid_alias.getLsbD 3) ∧
    next.host_event_clr_p =
      ((if inp.host_event_clr_valid.getLsbD 0 then inp.host_event_clr else 0#24) |||
       (if inp.host_event_clr_valid_alias.getLsbD 0 then ca0 else 0#24) |||
       (if inp.host_event_clr_valid_alias.getLsbD 1 then ca1 else 0#24) |||
       (if inp.host_event_clr_valid_alias.getLsbD 2 then ca2 else 0#24) |||
       (if inp.host_event_clr_valid_alias.getLsbD 3 then ca3 else 0#24)) := by
  cases inp with
  | mk rn rl fl eqm ltm gtm hs hsv hsa' hsva hc hcv hca' hcva ds dsv es esv ec ecv =>
    dsimp only at hsa hca; subst hsa; subst hca
    have hsvEq :
        (EventGlueState.ofQ (qEventGlue.stepFn (EventGlueState.toQ st) (EventGlueIn.toQ
          { reset_n := rn, regfifo_level := rl, host_fifo_event_level := fl,
            host_fifo_event_eq_mask := eqm, host_fifo_event_lt_mask := ltm,
            host_fifo_event_gt_mask := gtm, host_event_set := hs, host_event_set_valid := hsv,
            host_event_set_alias := .cons sa0 (.cons sa1 (.cons sa2 (.cons sa3 .nil))),
            host_event_set_valid_alias := hsva, host_event_clr := hc, host_event_clr_valid := hcv,
            host_event_clr_alias := .cons ca0 (.cons ca1 (.cons ca2 (.cons ca3 .nil))),
            host_event_clr_valid_alias := hcva, dma_event_set := ds, dma_event_set_valid := dsv,
            event_set := es, event_set_valid := esv, event_clr := ec,
            event_clr_valid := ecv })).1).host_event_set_valid_p =
        (hsv ||| (hsva.extractLsb' 0 1 ||| (hsva.extractLsb' 1 1 |||
          (hsva.extractLsb' 2 1 ||| (hsva.extractLsb' 3 1 ||| dsv))))) := rfl
    have hspEq :
        (EventGlueState.ofQ (qEventGlue.stepFn (EventGlueState.toQ st) (EventGlueIn.toQ
          { reset_n := rn, regfifo_level := rl, host_fifo_event_level := fl,
            host_fifo_event_eq_mask := eqm, host_fifo_event_lt_mask := ltm,
            host_fifo_event_gt_mask := gtm, host_event_set := hs, host_event_set_valid := hsv,
            host_event_set_alias := .cons sa0 (.cons sa1 (.cons sa2 (.cons sa3 .nil))),
            host_event_set_valid_alias := hsva, host_event_clr := hc, host_event_clr_valid := hcv,
            host_event_clr_alias := .cons ca0 (.cons ca1 (.cons ca2 (.cons ca3 .nil))),
            host_event_clr_valid_alias := hcva, dma_event_set := ds, dma_event_set_valid := dsv,
            event_set := es, event_set_valid := esv, event_clr := ec,
            event_clr_valid := ecv })).1).host_event_set_p =
        (((((if (hsv != 0#1) = true then hs else 0#24) |||
            (if (hsva.extractLsb' 0 1 != 0#1) = true then sa0 else 0#24)) |||
            (if (hsva.extractLsb' 1 1 != 0#1) = true then sa1 else 0#24)) |||
            (if (hsva.extractLsb' 2 1 != 0#1) = true then sa2 else 0#24)) |||
            (if (hsva.extractLsb' 3 1 != 0#1) = true then sa3 else 0#24)) |||
            (if (dsv != 0#1) = true then ds else 0#24) := rfl
    have hcvEq :
        (EventGlueState.ofQ (qEventGlue.stepFn (EventGlueState.toQ st) (EventGlueIn.toQ
          { reset_n := rn, regfifo_level := rl, host_fifo_event_level := fl,
            host_fifo_event_eq_mask := eqm, host_fifo_event_lt_mask := ltm,
            host_fifo_event_gt_mask := gtm, host_event_set := hs, host_event_set_valid := hsv,
            host_event_set_alias := .cons sa0 (.cons sa1 (.cons sa2 (.cons sa3 .nil))),
            host_event_set_valid_alias := hsva, host_event_clr := hc, host_event_clr_valid := hcv,
            host_event_clr_alias := .cons ca0 (.cons ca1 (.cons ca2 (.cons ca3 .nil))),
            host_event_clr_valid_alias := hcva, dma_event_set := ds, dma_event_set_valid := dsv,
            event_set := es, event_set_valid := esv, event_clr := ec,
            event_clr_valid := ecv })).1).host_event_clr_valid_p =
        (hcv ||| (hcva.extractLsb' 0 1 ||| (hcva.extractLsb' 1 1 |||
          (hcva.extractLsb' 2 1 ||| hcva.extractLsb' 3 1)))) := rfl
    have hcpEq :
        (EventGlueState.ofQ (qEventGlue.stepFn (EventGlueState.toQ st) (EventGlueIn.toQ
          { reset_n := rn, regfifo_level := rl, host_fifo_event_level := fl,
            host_fifo_event_eq_mask := eqm, host_fifo_event_lt_mask := ltm,
            host_fifo_event_gt_mask := gtm, host_event_set := hs, host_event_set_valid := hsv,
            host_event_set_alias := .cons sa0 (.cons sa1 (.cons sa2 (.cons sa3 .nil))),
            host_event_set_valid_alias := hsva, host_event_clr := hc, host_event_clr_valid := hcv,
            host_event_clr_alias := .cons ca0 (.cons ca1 (.cons ca2 (.cons ca3 .nil))),
            host_event_clr_valid_alias := hcva, dma_event_set := ds, dma_event_set_valid := dsv,
            event_set := es, event_set_valid := esv, event_clr := ec,
            event_clr_valid := ecv })).1).host_event_clr_p =
        ((((if (hcv != 0#1) = true then hc else 0#24) |||
           (if (hcva.extractLsb' 0 1 != 0#1) = true then ca0 else 0#24)) |||
           (if (hcva.extractLsb' 1 1 != 0#1) = true then ca1 else 0#24)) |||
           (if (hcva.extractLsb' 2 1 != 0#1) = true then ca2 else 0#24)) |||
           (if (hcva.extractLsb' 3 1 != 0#1) = true then ca3 else 0#24) := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hsvEq]
      have h : ∀ (a : BitVec 1) (b : BitVec 4) (c : BitVec 1),
          (a ||| (b.extractLsb' 0 1 ||| (b.extractLsb' 1 1 |||
            (b.extractLsb' 2 1 ||| (b.extractLsb' 3 1 ||| c))))) =
          BitVec.ofBool (a.getLsbD 0 || b.getLsbD 0 || b.getLsbD 1 ||
            b.getLsbD 2 || b.getLsbD 3 || c.getLsbD 0) := by decide
      exact h hsv hsva dsv
    · rw [hspEq, bv1_ne_zero_eq_getLsbD0 hsv, bv1_ne_zero_eq_getLsbD0 dsv,
          extractLsb1_ne_zero hsva 0, extractLsb1_ne_zero hsva 1,
          extractLsb1_ne_zero hsva 2, extractLsb1_ne_zero hsva 3]
    · rw [hcvEq]
      have h : ∀ (a : BitVec 1) (b : BitVec 4),
          (a ||| (b.extractLsb' 0 1 ||| (b.extractLsb' 1 1 |||
            (b.extractLsb' 2 1 ||| b.extractLsb' 3 1)))) =
          BitVec.ofBool (a.getLsbD 0 || b.getLsbD 0 || b.getLsbD 1 ||
            b.getLsbD 2 || b.getLsbD 3) := by decide
      exact h hcv hcva
    · rw [hcpEq, bv1_ne_zero_eq_getLsbD0 hcv,
          extractLsb1_ne_zero hcva 0, extractLsb1_ne_zero hcva 1,
          extractLsb1_ne_zero hcva 2, extractLsb1_ne_zero hcva 3]

/-- **FIFO-level events (`aggregated_events[31:24]`, `bio_bdma.sv:787-805`):**
each upper event bit `m ∈ 0..7` latches `(eq_mask[m] && lvl == thresh) || (lt_mask[m] &&
lvl < thresh) || (gt_mask[m] && lvl > thresh)` for FIFO `m / 2`. -/
theorem eventGlue_fifo_level_bits (st : EventGlueState) (inp : EventGlueIn)
    (l0 l1 l2 l3 t0 t1 t2 t3 t4 t5 t6 t7 : BitVec 4)
    (hl : inp.regfifo_level = .cons l0 (.cons l1 (.cons l2 (.cons l3 .nil))))
    (ht : inp.host_fifo_event_level =
      .cons t0 (.cons t1 (.cons t2 (.cons t3 (.cons t4 (.cons t5 (.cons t6 (.cons t7 .nil)))))))) :
    let next := EventGlueState.ofQ
      (qEventGlue.stepFn (EventGlueState.toQ st) (EventGlueIn.toQ inp)).1
    let cmp (m : Nat) (lvl thr : BitVec 4) : Bool :=
      (inp.host_fifo_event_eq_mask.getLsbD m && (lvl == thr)) ||
      (inp.host_fifo_event_lt_mask.getLsbD m && lvl.ult thr) ||
      (inp.host_fifo_event_gt_mask.getLsbD m && thr.ult lvl)
    next.aggregated_events_hi.getLsbD 0 = cmp 0 l0 t0 ∧
    next.aggregated_events_hi.getLsbD 1 = cmp 1 l0 t1 ∧
    next.aggregated_events_hi.getLsbD 2 = cmp 2 l1 t2 ∧
    next.aggregated_events_hi.getLsbD 3 = cmp 3 l1 t3 ∧
    next.aggregated_events_hi.getLsbD 4 = cmp 4 l2 t4 ∧
    next.aggregated_events_hi.getLsbD 5 = cmp 5 l2 t5 ∧
    next.aggregated_events_hi.getLsbD 6 = cmp 6 l3 t6 ∧
    next.aggregated_events_hi.getLsbD 7 = cmp 7 l3 t7 := by
  cases inp with
  | mk rn rl fl eqm ltm gtm hs hsv hsa hsva hc hcv hca hcva ds dsv es esv ec ecv =>
    dsimp only at hl ht; subst hl; subst ht
    let fb (m : Nat) (lvl thr : BitVec 4) : BitVec 1 :=
      (eqm.extractLsb' m 1 &&& BitVec.ofBool (lvl == thr)) |||
      ((ltm.extractLsb' m 1 &&& BitVec.ofBool (lvl.ult thr)) |||
       (gtm.extractLsb' m 1 &&& BitVec.ofBool (thr.ult lvl)))
    let inp0 := EventGlueIn.mk rn
      (.cons l0 (.cons l1 (.cons l2 (.cons l3 .nil))))
      (.cons t0 (.cons t1 (.cons t2 (.cons t3 (.cons t4 (.cons t5 (.cons t6 (.cons t7 .nil))))))))
      eqm ltm gtm hs hsv hsa hsva hc hcv hca hcva ds dsv es esv ec ecv
    have hhiEq :
        (EventGlueState.ofQ (qEventGlue.stepFn (EventGlueState.toQ st)
          (EventGlueIn.toQ inp0)).1).aggregated_events_hi =
        (fb 7 l3 t7 ++ (fb 6 l3 t6 ++ (fb 5 l2 t5 ++ (fb 4 l2 t4 ++
          (fb 3 l1 t3 ++ (fb 2 l1 t2 ++ (fb 1 l0 t1 ++ fb 0 l0 t0).cast
            (Nat.add_comm 1 1)).cast (Nat.add_comm 1 2)).cast
            (Nat.add_comm 1 3)).cast (Nat.add_comm 1 4)).cast
            (Nat.add_comm 1 5)).cast (Nat.add_comm 1 6)).cast
            (Nat.add_comm 1 7) := rfl
    have hfb (m : Nat) (lvl thr : BitVec 4) :
        fb m lvl thr = BitVec.ofBool
          ((eqm.getLsbD m && (lvl == thr)) ||
           (ltm.getLsbD m && lvl.ult thr) ||
           (gtm.getLsbD m && thr.ult lvl)) := by
      dsimp only [fb]
      rw [extractLsb1_eq_ofBool eqm m, extractLsb1_eq_ofBool ltm m, extractLsb1_eq_ofBool gtm m]
      generalize eqm.getLsbD m = a
      generalize ltm.getLsbD m = b
      generalize gtm.getLsbD m = c
      generalize (lvl == thr) = d
      generalize lvl.ult thr = e
      generalize thr.ult lvl = f
      revert a b c d e f; decide
    have hpack (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
        let v :=
          (BitVec.ofBool b7 ++ (BitVec.ofBool b6 ++ (BitVec.ofBool b5 ++ (BitVec.ofBool b4 ++
            (BitVec.ofBool b3 ++ (BitVec.ofBool b2 ++ (BitVec.ofBool b1 ++ BitVec.ofBool b0).cast
              (Nat.add_comm 1 1)).cast (Nat.add_comm 1 2)).cast
              (Nat.add_comm 1 3)).cast (Nat.add_comm 1 4)).cast
              (Nat.add_comm 1 5)).cast (Nat.add_comm 1 6)).cast
              (Nat.add_comm 1 7)
        v.getLsbD 0 = b0 ∧ v.getLsbD 1 = b1 ∧ v.getLsbD 2 = b2 ∧ v.getLsbD 3 = b3 ∧
        v.getLsbD 4 = b4 ∧ v.getLsbD 5 = b5 ∧ v.getLsbD 6 = b6 ∧ v.getLsbD 7 = b7 := by
      revert b0 b1 b2 b3 b4 b5 b6 b7; decide
    dsimp only [inp0] at hhiEq
    dsimp only
    rw [hhiEq, hfb 7, hfb 6, hfb 5, hfb 4, hfb 3, hfb 2, hfb 1, hfb 0]
    exact hpack _ _ _ _ _ _ _ _

/-- Pure 5-way priority selector (`host_p > core 0 > core 1 > core 2 > core 3`). -/
@[expose] def eventDemux5Spec (hostV : BitVec 1) (coreV : BitVec 4)
    (hostD c0 c1 c2 c3 : BitVec 24) : BitVec 24 :=
  if hostV.getLsbD 0 then hostD
  else if coreV.getLsbD 0 then c0
  else if coreV.getLsbD 1 then c1
  else if coreV.getLsbD 2 then c2
  else if coreV.getLsbD 3 then c3
  else 0#24

/-- **Core-set & host-set event aggregation with priority (`bio_bdma.sv:834-863`):**
on `reset_n = 1`, `event_aggregator` updates by `scc_ff` using 5-way priority (`host_p > core 0 >
core 1 > core 2 > core 3`) for both set and clear vectors; simultaneous set+clear holds. -/
theorem eventGlue_priority_and_scc_step (st : EventGlueState) (inp : EventGlueIn)
    (hrst : inp.reset_n = 1#1)
    (es0 es1 es2 es3 ec0 ec1 ec2 ec3 : BitVec 24)
    (hes : inp.event_set = .cons es0 (.cons es1 (.cons es2 (.cons es3 .nil))))
    (hec : inp.event_clr = .cons ec0 (.cons ec1 (.cons ec2 (.cons ec3 .nil)))) :
    let next := EventGlueState.ofQ
      (qEventGlue.stepFn (EventGlueState.toQ st) (EventGlueIn.toQ inp)).1
    let setAgg := eventDemux5Spec st.host_event_set_valid_p inp.event_set_valid
      st.host_event_set_p es0 es1 es2 es3
    let clrAgg := eventDemux5Spec st.host_event_clr_valid_p inp.event_clr_valid
      st.host_event_clr_p ec0 ec1 ec2 ec3
    next.event_aggregator.q =
      (setAgg &&& ~~~clrAgg) ||| (st.event_aggregator.q &&& ~~~(setAgg ^^^ clrAgg)) := by
  cases st with
  | mk evhi hsvp hsp hcvp hcp agg =>
    cases agg with
    | mk aq =>
      cases inp with
      | mk rn rl fl eqm ltm gtm hs hsv hsa hsva hc hcv hca hcva ds dsv es esv ec ecv =>
        dsimp only at hrst hes hec; subst hrst; subst hes; subst hec
        let sStb : BitVec 5 := (esv ++ hsvp).cast (Nat.add_comm 4 1)
        let cStb : BitVec 5 := (ecv ++ hcvp).cast (Nat.add_comm 4 1)
        let sAgg :=
          if (sStb.extractLsb' 0 1 != 0#1) = true then hsp
          else if (sStb.extractLsb' 1 1 != 0#1) = true then es0
          else if (sStb.extractLsb' 2 1 != 0#1) = true then es1
          else if (sStb.extractLsb' 3 1 != 0#1) = true then es2
          else if (sStb.extractLsb' 4 1 != 0#1) = true then es3
          else 0#24
        let cAgg :=
          if (cStb.extractLsb' 0 1 != 0#1) = true then hcp
          else if (cStb.extractLsb' 1 1 != 0#1) = true then ec0
          else if (cStb.extractLsb' 2 1 != 0#1) = true then ec1
          else if (cStb.extractLsb' 3 1 != 0#1) = true then ec2
          else if (cStb.extractLsb' 4 1 != 0#1) = true then ec3
          else 0#24
        let st0 := EventGlueState.mk evhi hsvp hsp hcvp hcp (SccFfState.mk aq)
        let inp0 := EventGlueIn.mk 1#1 rl fl eqm ltm gtm hs hsv hsa hsva hc hcv hca hcva ds dsv
          (.cons es0 (.cons es1 (.cons es2 (.cons es3 .nil)))) esv
          (.cons ec0 (.cons ec1 (.cons ec2 (.cons ec3 .nil)))) ecv
        have hqEq :
            (EventGlueState.ofQ (qEventGlue.stepFn (EventGlueState.toQ st0)
              (EventGlueIn.toQ inp0)).1).event_aggregator.q =
            ((0#24 &&& 0#24) ||| (~~~0#24 &&&
              ((sAgg &&& ~~~cAgg) ||| (aq &&& ~~~(sAgg ^^^ cAgg))))) := rfl
        have hdemux (h : BitVec 1) (c : BitVec 4) (hd d0 d1 d2 d3 : BitVec 24) :
            let stb : BitVec 5 := (c ++ h).cast (Nat.add_comm 4 1)
            (if (stb.extractLsb' 0 1 != 0#1) = true then hd
             else if (stb.extractLsb' 1 1 != 0#1) = true then d0
             else if (stb.extractLsb' 2 1 != 0#1) = true then d1
             else if (stb.extractLsb' 3 1 != 0#1) = true then d2
             else if (stb.extractLsb' 4 1 != 0#1) = true then d3
             else 0#24) = eventDemux5Spec h c hd d0 d1 d2 d3 := by
          have b0 : (((c ++ h).cast (Nat.add_comm 4 1)).extractLsb' 0 1 != 0#1) = h.getLsbD 0 := by
            revert h c; decide
          have b1 : (((c ++ h).cast (Nat.add_comm 4 1)).extractLsb' 1 1 != 0#1) = c.getLsbD 0 := by
            revert h c; decide
          have b2 : (((c ++ h).cast (Nat.add_comm 4 1)).extractLsb' 2 1 != 0#1) = c.getLsbD 1 := by
            revert h c; decide
          have b3 : (((c ++ h).cast (Nat.add_comm 4 1)).extractLsb' 3 1 != 0#1) = c.getLsbD 2 := by
            revert h c; decide
          have b4 : (((c ++ h).cast (Nat.add_comm 4 1)).extractLsb' 4 1 != 0#1) = c.getLsbD 3 := by
            revert h c; decide
          dsimp only [eventDemux5Spec]
          rw [b0, b1, b2, b3, b4]
        dsimp only [st0, inp0] at hqEq
        dsimp only
        rw [hqEq]
        dsimp only [sAgg, cAgg, sStb, cStb]
        rw [hdemux hsvp esv hsp es0 es1 es2 es3, hdemux hcvp ecv hcp ec0 ec1 ec2 ec3]
        rw [show (0#24 &&& 0#24) = 0#24 by decide,
            show (~~~0#24) = BitVec.allOnes 24 by decide,
            BitVec.zero_or, BitVec.allOnes_and]

/-- **Per-core masked event view (`picorv32_regs_bio` `event_mask & aggregated_events`):**
1. Lower 24 bits come from `st.event_aggregator.q` and upper 8 bits from `st.aggregated_events_hi`.
2. A core's masked event vector is nonzero iff some masked bit is active in `aggregated_events`. -/
theorem coreMaskedEvents_view (st : EventGlueState) (inp : EventGlueIn) (event_mask : BitVec 32) :
    let out := EventGlueOut.ofQ
      (qEventGlue.stepFn (EventGlueState.toQ st) (EventGlueIn.toQ inp)).2
    (∀ b : Nat, b < 32 →
      (coreMaskedEvents event_mask out.aggregated_events).getLsbD b =
        (event_mask.getLsbD b &&
          if b < 24 then st.event_aggregator.q.getLsbD b
          else st.aggregated_events_hi.getLsbD (b - 24))) ∧
    (coreMaskedEvents event_mask out.aggregated_events ≠ 0#32 ↔
      ∃ b : Nat, b < 32 ∧
        event_mask.getLsbD b = true ∧ out.aggregated_events.getLsbD b = true) := by
  have hout :
      (EventGlueOut.ofQ
        (qEventGlue.stepFn (EventGlueState.toQ st) (EventGlueIn.toQ inp)).2).aggregated_events =
      (st.aggregated_events_hi ++ st.event_aggregator.q).cast (Nat.add_comm 8 24) := rfl
  constructor
  · intro b hb
    rw [coreMaskedEvents, hout, BitVec.getLsbD_and, BitVec.getLsbD_cast, BitVec.getLsbD_append]
  · constructor
    · intro hne
      exact Classical.byContradiction fun hall => by
        apply hne
        apply BitVec.eq_of_getLsbD_eq
        intro b hb
        rw [coreMaskedEvents, BitVec.getLsbD_and, BitVec.getLsbD_zero]
        cases hm : event_mask.getLsbD b
        · rfl
        · cases ha : (EventGlueOut.ofQ
              (qEventGlue.stepFn (EventGlueState.toQ st)
                (EventGlueIn.toQ inp)).2).aggregated_events.getLsbD b
          · rfl
          · exfalso; exact hall ⟨b, hb, hm, ha⟩
    · rintro ⟨b, hb, hm, ha⟩ heq
      have h0 := congrArg (·.getLsbD b) heq
      rw [coreMaskedEvents, BitVec.getLsbD_and, BitVec.getLsbD_zero, hm, ha] at h0
      cases h0

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.FifoEventGlue
