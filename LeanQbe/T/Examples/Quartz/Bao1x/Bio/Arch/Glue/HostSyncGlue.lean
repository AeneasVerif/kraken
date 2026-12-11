/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# Baochip-1x BIO Host→`aclk` Sync, DMA-Request Event, & Shared IMEM Readback Glue
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.HostSyncGlue`)

Models three `aclk`-domain register blocks (all NO reset) from `bio_bdma.sv`, totaling **`672` FF**:

1. **`HostAclkSync`** (`bio_bdma.sv:436-456`, `aclk`, NO reset, **`592` FF**):
   Synchronizer registers capturing host `pclk` SFR bank outputs into `aclk`:
   `fdin_sync` (128), `fdin_alias_sync` (128), `host_fifo_event_level` (32),
   `host_fifo_event_{eq,lt,gt}_mask` (8+8+8), `host_event_{set,clr}` (24+24),
   `host_event_{set,clr}_alias` (96+96), `a_restart_q0` (4), `a_restart_q1` (4),
   `a_restart` (4), `extclk_gpio_aclk` (20), `use_extclk_aclk` (4), `fifo_to_reset_aclk` (4).

2. **`DmaReqEventGlue`** (`bio_bdma.sv:591-617`, `aclk`, NO reset, **`48` FF**):
   - Combinational masking & word-reversed status (`bio_bdma.sv:601-606`):
     `gated_dmareq[e*32 +: 32] = dmareq[e*32 +: 32] & cr_evmap[5 - e]`
     `sr_evstat[e] = gated_dmareq[(5 - e)*32 +: 32]`
   - Combinational 8:1 OR-reduction (`bio_bdma.sv:607-609`):
     `muxed_events[2][c] = |gated_dmareq[c*8 +: 8]` for `c = 0..23`
   - 2-stage `aclk` synchronizer (`bio_bdma.sv:611-614`, `48` FF):
     `muxed_events_1 <= muxed_events[2]`, `muxed_events_0 <= muxed_events_1`
   - Combinational outputs (`bio_bdma.sv:615-617`):
     `dma_event_set = muxed_events_0`, `dma_event_set_valid = (muxed_events_0 != 0#24)`.

3. **`HostMemRdataMux`** (`bio_bdma.sv:1691-1701`, `aclk`, NO reset, **`32` FF**):
   Priority capture of `host_mem_rdata_capture[0..3]` gated by `host_mem_rd[0..3]`
   (core 0 highest priority; holds previous value if all `host_mem_rd[j] == 0`).

4. **`qFifoResetGen`** (`bio_bdma.sv:1968-1971`, pure combinational, `0` FF):
   `fifo_reset[k] = !reset_n || (((fifo_to_reset_aclk[k] && do_fifo_clr_aclk) ||
   a_restart[k]) && !cmatpg)`.

Provenance: mirrors `github.com/baochip/baochip-1x` @ `86d5293` (`tapeout-a1`, CERN-OHL-W-2.0).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.HostSyncGlue

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch

public section

/-! ## 1. `HostAclkSync` (`bio_bdma.sv:436-456`, `aclk`, no reset, `592` FF) -/

-- State of `HostAclkSync` (`592` FF exact, `aclk`, no reset).
quartz_struct! HostAclkSyncState where
  fdin_sync               : QVec (BitVec 32) 4
  fdin_alias_sync         : QVec (BitVec 32) 4
  host_fifo_event_level   : QVec (BitVec 4) 8
  host_fifo_event_eq_mask : BitVec 8
  host_fifo_event_lt_mask : BitVec 8
  host_fifo_event_gt_mask : BitVec 8
  host_event_set          : BitVec 24
  host_event_clr          : BitVec 24
  host_event_set_alias    : QVec (BitVec 24) 4
  host_event_clr_alias    : QVec (BitVec 24) 4
  a_restart_q0            : BitVec 4
  a_restart_q1            : BitVec 4
  a_restart               : BitVec 4
  extclk_gpio_aclk        : QVec (BitVec 5) 4
  use_extclk_aclk         : BitVec 4
  fifo_to_reset_aclk      : BitVec 4

-- Input bundle of `HostAclkSync` (driven from `pclk` SFR bank).
quartz_struct! HostAclkSyncIn where
  fdin                 : QVec (BitVec 32) 4
  fdin_alias           : QVec (BitVec 32) 4
  fifo_event_level     : QVec (BitVec 4) 8
  fifo_event_eq_mask   : BitVec 8
  fifo_event_lt_mask   : BitVec 8
  fifo_event_gt_mask   : BitVec 8
  pclk_event_set       : BitVec 24
  pclk_event_clr       : BitVec 24
  pclk_event_set_alias : QVec (BitVec 24) 4
  pclk_event_clr_alias : QVec (BitVec 24) 4
  restart              : BitVec 4
  extclk_gpio_0        : BitVec 5
  extclk_gpio_1        : BitVec 5
  extclk_gpio_2        : BitVec 5
  extclk_gpio_3        : BitVec 5
  use_extclk           : BitVec 4
  fifo_to_reset        : BitVec 4

-- Output bundle of `HostAclkSync` (registered Moore outputs into `aclk` blocks).
quartz_struct! HostAclkSyncOut where
  fdin_sync               : QVec (BitVec 32) 4
  fdin_alias_sync         : QVec (BitVec 32) 4
  host_fifo_event_level   : QVec (BitVec 4) 8
  host_fifo_event_eq_mask : BitVec 8
  host_fifo_event_lt_mask : BitVec 8
  host_fifo_event_gt_mask : BitVec 8
  host_event_set          : BitVec 24
  host_event_clr          : BitVec 24
  host_event_set_alias    : QVec (BitVec 24) 4
  host_event_clr_alias    : QVec (BitVec 24) 4
  a_restart               : BitVec 4
  extclk_gpio_aclk        : QVec (BitVec 5) 4
  use_extclk_aclk         : BitVec 4
  fifo_to_reset_aclk      : BitVec 4

/-- `aclk` step for `HostAclkSync` (`592` FF, no reset). -/
@[expose] def stepHostAclkSync {var fn}
    (st : QExpr var fn HostAclkSyncState.qtype)
    (inp : QExpr var fn HostAclkSyncIn.qtype) :
    QEExpr var fn (.pair HostAclkSyncState.qtype HostAclkSyncOut.qtype) :=
  (quartz|
    let st := $st; let inp := $inp
    let extclkNext :=
      #[inp.extclk_gpio_0, inp.extclk_gpio_1, inp.extclk_gpio_2, inp.extclk_gpio_3]
    let st' : HostAclkSyncState := {
      fdin_sync               := inp.fdin,
      fdin_alias_sync         := inp.fdin_alias,
      host_fifo_event_level   := inp.fifo_event_level,
      host_fifo_event_eq_mask := inp.fifo_event_eq_mask,
      host_fifo_event_lt_mask := inp.fifo_event_lt_mask,
      host_fifo_event_gt_mask := inp.fifo_event_gt_mask,
      host_event_set          := inp.pclk_event_set,
      host_event_clr          := inp.pclk_event_clr,
      host_event_set_alias    := inp.pclk_event_set_alias,
      host_event_clr_alias    := inp.pclk_event_clr_alias,
      a_restart_q0            := inp.restart,
      a_restart_q1            := st.a_restart_q0,
      a_restart               := st.a_restart_q1,
      extclk_gpio_aclk        := extclkNext,
      use_extclk_aclk         := inp.use_extclk,
      fifo_to_reset_aclk      := inp.fifo_to_reset
    }
    let out : HostAclkSyncOut := {
      fdin_sync               := st.fdin_sync,
      fdin_alias_sync         := st.fdin_alias_sync,
      host_fifo_event_level   := st.host_fifo_event_level,
      host_fifo_event_eq_mask := st.host_fifo_event_eq_mask,
      host_fifo_event_lt_mask := st.host_fifo_event_lt_mask,
      host_fifo_event_gt_mask := st.host_fifo_event_gt_mask,
      host_event_set          := st.host_event_set,
      host_event_clr          := st.host_event_clr,
      host_event_set_alias    := st.host_event_set_alias,
      host_event_clr_alias    := st.host_event_clr_alias,
      a_restart               := st.a_restart,
      extclk_gpio_aclk        := st.extclk_gpio_aclk,
      use_extclk_aclk         := st.use_extclk_aclk,
      fifo_to_reset_aclk      := st.fifo_to_reset_aclk
    }
    (st', out))

/-- Tier-3 `QFns` kernel for `HostAclkSync` (`592` FF). -/
@[expose] def hostAclkSyncStepFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair HostAclkSyncState.qtype HostAclkSyncIn.qtype)
      (.pair HostAclkSyncState.qtype HostAclkSyncOut.qtype) :=
  (quartz|
    fn step_host_aclk_sync (arg : .pair HostAclkSyncState.qtype HostAclkSyncIn.qtype) :
        .pair HostAclkSyncState.qtype HostAclkSyncOut.qtype :=
      $(stepHostAclkSync (quartz| arg.1) (quartz| arg.2)))

/-- `QSeqModule` for `HostAclkSync` (`592` FF, `aclk`, no reset). -/
@[expose] def qHostAclkSync :
    QSeqModule HostAclkSyncIn.qtype HostAclkSyncState.qtype HostAclkSyncOut.qtype :=
  mkSeq "bio_host_aclk_sync" (hostAclkSyncStepFn _ _)

/-! ## 2. `DmaReqEventGlue` (`bio_bdma.sv:591-617`, `aclk`, no reset, `48` FF) -/

-- State of `DmaReqEventGlue` (`48` FF = `muxed_events[1]` 24b + `muxed_events[0]` 24b).
quartz_struct! DmaReqEventState where
  muxed_events_1 : BitVec 24
  muxed_events_0 : BitVec 24

-- Input bundle of `DmaReqEventGlue` (`192`-bit `dmareq` + `6 × 32`-bit `cr_evmap`).
quartz_struct! DmaReqEventIn where
  dmareq   : BitVec 192
  cr_evmap : QVec (BitVec 32) 6

-- Output bundle of `DmaReqEventGlue` (`sr_evstat`, `dma_event_set`, `dma_event_set_valid`).
quartz_struct! DmaReqEventOut where
  sr_evstat           : QVec (BitVec 32) 6
  dma_event_set       : BitVec 24
  dma_event_set_valid : BitVec 1

/-- 4-way byte OR-reduction of a 32-bit word into 4 event bits (`bio_bdma.sv:607-609`). -/
@[expose] def qReduceWord4 {var fn} (w : QExpr var fn (.bits 32)) : QExpr var fn (.bits 4) :=
  (quartz|
    (($w)[31:24] != 0#8) ++ (($w)[23:16] != 0#8) ++
    (($w)[15:8]  != 0#8) ++ (($w)[7:0]   != 0#8))

/-- `aclk` step for `DmaReqEventGlue` (`48` FF, no reset). -/
@[expose] def stepDmaReqEvent {var fn}
    (st : QExpr var fn DmaReqEventState.qtype)
    (inp : QExpr var fn DmaReqEventIn.qtype) :
    QEExpr var fn (.pair DmaReqEventState.qtype DmaReqEventOut.qtype) :=
  (quartz|
    let st := $st; let inp := $inp
    -- gated_dmareq[e*32 +: 32] = dmareq[e*32 +: 32] & cr_evmap[5 - e]
    let g0 := inp.dmareq[31:0]    &&& inp.cr_evmap[5]
    let g1 := inp.dmareq[63:32]   &&& inp.cr_evmap[4]
    let g2 := inp.dmareq[95:64]   &&& inp.cr_evmap[3]
    let g3 := inp.dmareq[127:96]  &&& inp.cr_evmap[2]
    let g4 := inp.dmareq[159:128] &&& inp.cr_evmap[1]
    let g5 := inp.dmareq[191:160] &&& inp.cr_evmap[0]
    -- sr_evstat[e] = gated_dmareq[(5 - e)*32 +: 32]
    let stat := #[g5, g4, g3, g2, g1, g0]
    -- muxed_events[2][c] = |gated_dmareq[8*c +: 8]
    let m2 :=
      $(qReduceWord4 (quartz| g5)) ++ $(qReduceWord4 (quartz| g4)) ++
      $(qReduceWord4 (quartz| g3)) ++ $(qReduceWord4 (quartz| g2)) ++
      $(qReduceWord4 (quartz| g1)) ++ $(qReduceWord4 (quartz| g0))
    let st' : DmaReqEventState := {
      muxed_events_1 := m2,
      muxed_events_0 := st.muxed_events_1
    }
    let out : DmaReqEventOut := {
      sr_evstat           := stat,
      dma_event_set       := st.muxed_events_0,
      dma_event_set_valid := st.muxed_events_0 != 0#24
    }
    (st', out))

/-- Tier-3 `QFns` kernel for `DmaReqEventGlue` (`48` FF). -/
@[expose] def dmaReqEventStepFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair DmaReqEventState.qtype DmaReqEventIn.qtype)
      (.pair DmaReqEventState.qtype DmaReqEventOut.qtype) :=
  (quartz|
    fn step_dmareq_event (arg : .pair DmaReqEventState.qtype DmaReqEventIn.qtype) :
        .pair DmaReqEventState.qtype DmaReqEventOut.qtype :=
      $(stepDmaReqEvent (quartz| arg.1) (quartz| arg.2)))

/-- `QSeqModule` for `DmaReqEventGlue` (`48` FF, `aclk`, no reset). -/
@[expose] def qDmaReqEventGlue :
    QSeqModule DmaReqEventIn.qtype DmaReqEventState.qtype DmaReqEventOut.qtype :=
  mkSeq "bio_dmareq_event_glue" (dmaReqEventStepFn _ _)

/-! ## 3. `HostMemRdataMux` (`bio_bdma.sv:1691-1701`, `aclk`, no reset, `32` FF) -/

-- State of `HostMemRdataMux` (`32` FF, `aclk`, no reset).
quartz_struct! HostMemRdataState where
  host_mem_rdata : BitVec 32

-- Input bundle of `HostMemRdataMux` (per-core `host_mem_rd` & `host_mem_rdata_capture`).
quartz_struct! HostMemRdataIn where
  host_mem_rd            : BitVec 4
  host_mem_rdata_capture : QVec (BitVec 32) 4

-- Output bundle of `HostMemRdataMux` (`host_mem_rdata` returned on `apbx_imem[j].prdata`).
quartz_struct! HostMemRdataOut where
  host_mem_rdata : BitVec 32

/-- `aclk` step for `HostMemRdataMux` (`32` FF, no reset; core 0 highest priority). -/
@[expose] def stepHostMemRdataMux {var fn}
    (st : QExpr var fn HostMemRdataState.qtype)
    (inp : QExpr var fn HostMemRdataIn.qtype) :
    QEExpr var fn (.pair HostMemRdataState.qtype HostMemRdataOut.qtype) :=
  (quartz|
    let st := $st; let inp := $inp
    let nxt :=
      if inp.host_mem_rd[0] then inp.host_mem_rdata_capture[0]
      else if inp.host_mem_rd[1] then inp.host_mem_rdata_capture[1]
      else if inp.host_mem_rd[2] then inp.host_mem_rdata_capture[2]
      else if inp.host_mem_rd[3] then inp.host_mem_rdata_capture[3]
      else st.host_mem_rdata
    let st' : HostMemRdataState := { host_mem_rdata := nxt }
    let out : HostMemRdataOut := { host_mem_rdata := st.host_mem_rdata }
    (st', out))

/-- Tier-3 `QFns` kernel for `HostMemRdataMux` (`32` FF). -/
@[expose] def hostMemRdataStepFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair HostMemRdataState.qtype HostMemRdataIn.qtype)
      (.pair HostMemRdataState.qtype HostMemRdataOut.qtype) :=
  (quartz|
    fn step_host_mem_rdata_mux (arg : .pair HostMemRdataState.qtype HostMemRdataIn.qtype) :
        .pair HostMemRdataState.qtype HostMemRdataOut.qtype :=
      $(stepHostMemRdataMux (quartz| arg.1) (quartz| arg.2)))

/-- `QSeqModule` for `HostMemRdataMux` (`32` FF, `aclk`, no reset). -/
@[expose] def qHostMemRdataMux :
    QSeqModule HostMemRdataIn.qtype HostMemRdataState.qtype HostMemRdataOut.qtype :=
  mkSeq "bio_host_mem_rdata_mux" (hostMemRdataStepFn _ _)

/-! ## 4. FIFO Reset Combinational Helper (`bio_bdma.sv:1968-1971`, `0` FF) -/

/-- Per-FIFO active-high reset vector (`bio_bdma.sv:1968-1971`). -/
@[expose] def qFifoResetVec {var fn}
    (reset_n cmatpg do_fifo_clr_aclk : QExpr var fn .bool)
    (fifo_to_reset_aclk a_restart : QExpr var fn (.bits 4)) :
    QExpr var fn (.bits 4) :=
  (quartz|
    if !$reset_n then 0xf#4
    else if $cmatpg then 0x0#4
    else ((if $do_fifo_clr_aclk then $fifo_to_reset_aclk else 0x0#4) ||| $a_restart))

/-! ## 5. State-Size Lemmas & Well-Formedness (`<= std3`) -/

theorem hostSyncGlue_layout_checks :
    HostAclkSyncState.qtype.size = 592 ∧ HostAclkSyncState.qtype.hasNoPadding = true ∧
    DmaReqEventState.qtype.size = 48 ∧ DmaReqEventState.qtype.hasNoPadding = true ∧
    HostMemRdataState.qtype.size = 32 ∧ HostMemRdataState.qtype.hasNoPadding = true ∧
    HostAclkSyncState.qtype.size + DmaReqEventState.qtype.size +
      HostMemRdataState.qtype.size = 672 := by
  decide

theorem qHostAclkSync_wf : qHostAclkSync.Wf :=
  QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)

theorem qDmaReqEventGlue_wf : qDmaReqEventGlue.Wf :=
  QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)

theorem qHostMemRdataMux_wf : qHostMemRdataMux.Wf :=
  QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)

/-! ## 6. Functional Theorems (`<= std3`) -/

/-- `a_restart` is a 3-cycle `aclk` delay of host `restart` (`bio_bdma.sv:447-449`). -/
theorem hostAclkSync_restart_3cycle_delay
    (st0 : HostAclkSyncState) (inp0 inp1 inp2 : HostAclkSyncIn) :
    let r0 := qHostAclkSync.stepFn (HostAclkSyncState.toQ st0) (HostAclkSyncIn.toQ inp0)
    let r1 := qHostAclkSync.stepFn r0.1 (HostAclkSyncIn.toQ inp1)
    let r2 := qHostAclkSync.stepFn r1.1 (HostAclkSyncIn.toQ inp2)
    (HostAclkSyncState.ofQ r2.1).a_restart = inp0.restart := by
  rfl

/-- Word-reversed `sr_evstat` gating (`bio_bdma.sv:603-604`):
`sr_evstat[e] = dmareq[(5 - e)*32 +: 32] &&& cr_evmap[e]` for all `e ∈ 0..5`. -/
theorem dmaReqEvent_sr_evstat_word_reversal
    (st : DmaReqEventState) (dmareq : BitVec 192)
    (m0 m1 m2 m3 m4 m5 : BitVec 32) :
    let evmap : QVec (BitVec 32) 6 :=
      .cons m0 (.cons m1 (.cons m2 (.cons m3 (.cons m4 (.cons m5 .nil)))))
    let out := DmaReqEventOut.ofQ
      (qDmaReqEventGlue.stepFn (DmaReqEventState.toQ st)
        (DmaReqEventIn.toQ { dmareq := dmareq, cr_evmap := evmap })).2
    out.sr_evstat =
      .cons (dmareq.extractLsb' 160 32 &&& m0)
      (.cons (dmareq.extractLsb' 128 32 &&& m1)
      (.cons (dmareq.extractLsb' 96 32 &&& m2)
      (.cons (dmareq.extractLsb' 64 32 &&& m3)
      (.cons (dmareq.extractLsb' 32 32 &&& m4)
      (.cons (dmareq.extractLsb' 0 32 &&& m5) .nil))))) := by
  rfl

/-- `HostMemRdataMux` captures `host_mem_rdata_capture[0..3]` with fixed priority `0 > 1 > 2 > 3`
and holds `st.host_mem_rdata` when `host_mem_rd = 0#4` (`bio_bdma.sv:1691-1701`). -/
theorem hostMemRdataMux_priority (st : HostMemRdataState) (rd : BitVec 4)
    (c0 c1 c2 c3 : BitVec 32) :
    let inp : HostMemRdataIn := {
      host_mem_rd := rd,
      host_mem_rdata_capture := .cons c0 (.cons c1 (.cons c2 (.cons c3 .nil)))
    }
    let next := HostMemRdataState.ofQ
      (qHostMemRdataMux.stepFn (HostMemRdataState.toQ st) (HostMemRdataIn.toQ inp)).1
    next.host_mem_rdata =
      if rd.getLsbD 0 then c0
      else if rd.getLsbD 1 then c1
      else if rd.getLsbD 2 then c2
      else if rd.getLsbD 3 then c3
      else st.host_mem_rdata := by
  have hbit (k : Nat) : (rd.extractLsb' k 1 != 0#1) = rd.getLsbD k := by
    have h : rd.extractLsb' k 1 = BitVec.ofBool (rd.getLsbD k) := by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      have hj0 : j = 0 := by omega
      subst hj0; simp
    rw [h]; cases rd.getLsbD k <;> rfl
  let inp0 := HostMemRdataIn.mk rd (.cons c0 (.cons c1 (.cons c2 (.cons c3 .nil))))
  have hnext :
      (HostMemRdataState.ofQ
        (qHostMemRdataMux.stepFn (HostMemRdataState.toQ st)
          (HostMemRdataIn.toQ inp0)).1).host_mem_rdata =
      (if (rd.extractLsb' 0 1 != 0#1) = true then c0
       else if (rd.extractLsb' 1 1 != 0#1) = true then c1
       else if (rd.extractLsb' 2 1 != 0#1) = true then c2
       else if (rd.extractLsb' 3 1 != 0#1) = true then c3
       else st.host_mem_rdata) := rfl
  dsimp only [inp0] at hnext
  dsimp only
  rw [hnext, hbit 0, hbit 1, hbit 2, hbit 3]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.HostSyncGlue
