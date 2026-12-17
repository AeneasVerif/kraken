/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# Baochip-1x BIO Top-Level Primitives (`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Prims`)

Quartz architectural models for the small primitives defined in `bio_bdma.sv` and `lib/` and
instantiated directly in `bio_bdma` (silicon configuration: `REGISTER_RAM`, `PIPELINE_AXI_RD`,
`ENABLE_MUL` defined; `USE_OSS_BRIDGE`, `PIPELINE_AXI_WR`, `FPGA`, `SIM` undefined):

1. **`scc_ff`** (`bio_bdma.sv:2001-2032`, `RESET = 0`, single-clock `aclk`, asynchronous
   active-low `reset_n`):
   Set-clear-clobber flip-flop bank. Per bit `i`:
   - `!reset_n` → `0`
   - `clobber[i]` → `value[i]`
   - `set[i] && !clr[i]` → `1`
   - `!set[i] && clr[i]` → `0`
   - otherwise (`set[i] == clr[i]`, including simultaneous set+clear) → hold `q[i]`.
   Netlist instances (`88` FF total, `aclk`, async active-low `reset_n`):
   `gpio_aggregator` (`32` FF), `gpdir_aggregator` (`32` FF), `event_aggregator` (`24` FF).

2. **`priority_demux`** (`bio_bdma.sv:1985-1999`, pure combinational, `0` FF):
   Lowest-index-wins priority multiplexer (`stb[0]` highest priority → `data_in[0]`, ...,
   `stb[LEVELS-1]` lowest priority → `data_in[LEVELS-1]`, default `0`).
   Netlist instances (`142` total, `0` FF):
   `128 × (DATAW=1, LEVELS=4)`, `8 × (DATAW=1, LEVELS=5)`,
   `2 × (DATAW=24, LEVELS=5)`, `4 × (DATAW=32, LEVELS=5)`.

3. **`cdc_level_to_pulse`** (`lib/cdc_level_to_pulse.sv:1-24`, dual-clock `clk_a`/`clk_faster`,
   NO reset; `reset` port is unused in RTL and tied low in netlist):
   - `slow` (`clk_a` = `pclk`, `1` FF): `in_a_d <= in_a`
   - `fast` (`clk_faster` = `aclk`, `3` FF): `pulse[2] <= ~in_a_d & in_a`,
     `pulse[1] <= pulse[2]`, `pulse[0] <= pulse[1]`
   - combinational output: `out_b = ~pulse[0] & pulse[1]`.
   Netlist instances (`28 × 4 = 112` FF = `28 pclk` + `84 aclk`): `CdcL2pBankState`.

4. **`ICG`** (`lib/icg.v:17-64`, `bio_bdma.sv:1867`, `0` FF):
   Clock-gate enable semantics: core `j` ticks on an `aclk` edge iff `!stall[j] || cmatpg`
   (in functional mode `cmatpg = 0`: iff `!stall[j]`).

Provenance: mirrors `github.com/baochip/baochip-1x` @ `86d5293` (`tapeout-a1`, CERN-OHL-W-2.0).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Prims

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch

public section

/-! ## 1. `scc_ff` — Set-Clear-Clobber Flip-Flop Bank (`bio_bdma.sv:2001-2032`) -/

-- State of `scc_ff` (`w` FF, async active-low `reset_n`, `RESET = 0`).
structure SccFfState (w : Nat) where
  q : BitVec w

@[expose] def SccFfState.qtype (w : Nat) : QType := .struct "SccFfState" [("q", .bits w)]
@[expose, inline] def SccFfState.toQ (w : Nat) (s : SccFfState w) :
    (SccFfState.qtype w).interp := (s.q, ())
@[expose, inline] def SccFfState.ofQ (w : Nat) (q : (SccFfState.qtype w).interp) :
    SccFfState w := ⟨q.1⟩
theorem SccFfState.ofQ_toQ (w : Nat) (s : SccFfState w) :
    SccFfState.ofQ w (SccFfState.toQ w s) = s := rfl
theorem SccFfState.toQ_ofQ (w : Nat) (q : (SccFfState.qtype w).interp) :
    SccFfState.toQ w (SccFfState.ofQ w q) = q := rfl
theorem SccFfState.qtype_wf (w : Nat) : (SccFfState.qtype w).wf = true := rfl

-- Input ports of `scc_ff` (`bio_bdma.sv:2005-2010`).
quartz_struct! SccFfIn (w : Nat) where
  reset_n : BitVec 1
  set     : BitVec w
  clr     : BitVec w
  clobber : BitVec w
  value   : BitVec w

-- Output ports of `scc_ff` (`bio_bdma.sv:2011`).
quartz_struct! SccFfOut (w : Nat) where
  q : BitVec w

/-- Combinational next-state expression for `scc_ff` (`RESET = 0`, async active-low `reset_n`). -/
@[expose] def sccFfNext {w : Nat} {var fn}
    (st : QExpr var fn (SccFfState.qtype w))
    (inp : QExpr var fn (SccFfIn.qtype w)) :
    QEExpr var fn (SccFfState.qtype w) :=
  (quartz|
    let st := $st; let inp := $inp
    let q := st.q
    let s := inp.set
    let c := inp.clr
    let k := inp.clobber
    let v := inp.value
    let q_sc := (s &&& ~~~c) ||| (q &&& ~~~(s ^^^ c))
    let q_body := (k &&& v) ||| (~~~k &&& q_sc)
    let q_next := if !inp.reset_n then 0#w else q_body
    { q := q_next : SccFfState w })

/-- Single-clock step for `scc_ff` (`w` FF, async active-low `reset_n`, Moore output `st.q`). -/
@[expose] def stepSccFf {w : Nat} {var fn}
    (st : QExpr var fn (SccFfState.qtype w))
    (inp : QExpr var fn (SccFfIn.qtype w)) :
    QEExpr var fn (.pair (SccFfState.qtype w) (SccFfOut.qtype w)) :=
  (quartz|
    let st := $st; let inp := $inp
    let nxt := $(sccFfNext (quartz| st) (quartz| inp))
    let out : SccFfOut w := { q := st.q }
    (nxt, out))

/-- Tier-3 `QFns` kernel for `scc_ff` of width `w`. -/
@[expose] def sccFfStepFn (w : Nat) (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair (SccFfState.qtype w) (SccFfIn.qtype w))
      (.pair (SccFfState.qtype w) (SccFfOut.qtype w)) :=
  (quartz|
    fn step_scc_ff (arg : .pair (SccFfState.qtype w) (SccFfIn.qtype w)) :
        .pair (SccFfState.qtype w) (SccFfOut.qtype w) :=
      $(stepSccFf (quartz| arg.1) (quartz| arg.2)))

/-- `QSeqModule` for `scc_ff` of width `w` (`w` FF, `aclk`, async active-low `reset_n`). -/
@[expose] def qSccFf (w : Nat) :
    QSeqModule (SccFfIn.qtype w) (SccFfState.qtype w) (SccFfOut.qtype w) :=
  mkSeq s!"scc_ff_{w}" (sccFfStepFn w _ _)

/-- 32-bit `scc_ff` (`gpio_aggregator` and `gpdir_aggregator`, `32` FF each). -/
abbrev qSccFf32 := qSccFf 32

/-- 24-bit `scc_ff` (`event_aggregator`, `24` FF). -/
abbrev qSccFf24 := qSccFf 24

/-! ## 2. `priority_demux` — Lowest-Index-Wins Priority Mux (`bio_bdma.sv:1985-1999`) -/

-- Input bundle for 4-level `priority_demux` (`LEVELS = 4`).
quartz_struct! PriorityDemux4In (w : Nat) where
  stb     : BitVec 4
  data_in : QVec (BitVec w) 4

-- Input bundle for 5-level `priority_demux` (`LEVELS = 5`).
quartz_struct! PriorityDemux5In (w : Nat) where
  stb     : BitVec 5
  data_in : QVec (BitVec w) 5

-- Output bundle for `priority_demux`.
quartz_struct! PriorityDemuxOut (w : Nat) where
  data_out : BitVec w

/-- 4-level priority demux combinator: `stb[0]` highest priority → `d0`, ..., `stb[3]` → `d3`. -/
@[expose] def qPriorityDemux4 {w : Nat} {var fn}
    (stb : QExpr var fn (.bits 4))
    (d0 d1 d2 d3 : QExpr var fn (.bits w)) : QExpr var fn (.bits w) :=
  (quartz|
    if $stb[0] then $d0
    else if $stb[1] then $d1
    else if $stb[2] then $d2
    else if $stb[3] then $d3
    else 0#w)

/-- 5-level priority demux combinator: `stb[0]` highest priority → `d0`, ..., `stb[4]` → `d4`. -/
@[expose] def qPriorityDemux5 {w : Nat} {var fn}
    (stb : QExpr var fn (.bits 5))
    (d0 d1 d2 d3 d4 : QExpr var fn (.bits w)) : QExpr var fn (.bits w) :=
  (quartz|
    if $stb[0] then $d0
    else if $stb[1] then $d1
    else if $stb[2] then $d2
    else if $stb[3] then $d3
    else if $stb[4] then $d4
    else 0#w)

/-- Combinational `QCombModule` for 4-level `priority_demux` of width `w`. -/
@[expose] def qPriorityDemux4Mod (w : Nat) :
    QCombModule (PriorityDemux4In.qtype w) (PriorityDemuxOut.qtype w) :=
  mkCombE s!"priority_demux_{w}_4" fun inp =>
    (quartz|
      let inp := $(QExpr.var inp)
      let out := $(qPriorityDemux4 (quartz| inp.stb)
        (quartz| inp.data_in[0]) (quartz| inp.data_in[1])
        (quartz| inp.data_in[2]) (quartz| inp.data_in[3]))
      { data_out := out : PriorityDemuxOut w })

/-- Combinational `QCombModule` for 5-level `priority_demux` of width `w`. -/
@[expose] def qPriorityDemux5Mod (w : Nat) :
    QCombModule (PriorityDemux5In.qtype w) (PriorityDemuxOut.qtype w) :=
  mkCombE s!"priority_demux_{w}_5" fun inp =>
    (quartz|
      let inp := $(QExpr.var inp)
      let out := $(qPriorityDemux5 (quartz| inp.stb)
        (quartz| inp.data_in[0]) (quartz| inp.data_in[1])
        (quartz| inp.data_in[2]) (quartz| inp.data_in[3])
        (quartz| inp.data_in[4]))
      { data_out := out : PriorityDemuxOut w })

/-- `priority_demux #(DATAW=1, LEVELS=4)` (128 GPIO instances in `bio_bdma`). -/
abbrev qPriorityDemux1x4 := qPriorityDemux4Mod 1

/-- `priority_demux #(DATAW=1, LEVELS=5)` (8 FIFO we/re instances in `bio_bdma`). -/
abbrev qPriorityDemux1x5 := qPriorityDemux5Mod 1

/-- `priority_demux #(DATAW=24, LEVELS=5)` (2 event set/clr instances in `bio_bdma`). -/
abbrev qPriorityDemux24x5 := qPriorityDemux5Mod 24

/-- `priority_demux #(DATAW=32, LEVELS=5)` (4 FIFO wdata instances in `bio_bdma`). -/
abbrev qPriorityDemux32x5 := qPriorityDemux5Mod 32

/-! ## 3. `cdc_level_to_pulse` (`lib/cdc_level_to_pulse.sv`, `4` FF = `1 pclk` + `3 aclk`) -/

-- Slow-clock (`clk_a` / `pclk`) state of `cdc_level_to_pulse` (`1` FF, no reset).
quartz_struct! CdcL2pSlowState where
  in_a_d : BitVec 1

-- Fast-clock (`clk_faster` / `aclk`) state of `cdc_level_to_pulse` (`3` FF, no reset).
quartz_struct! CdcL2pFastState where
  pulse : BitVec 3

-- Combined dual-clock state of one `cdc_level_to_pulse` instance (`4` FF, no reset).
quartz_struct! CdcL2pState where
  slow : CdcL2pSlowState
  fast : CdcL2pFastState

-- Dual-clock input bundle for `cdc_level_to_pulse` (`reset` port kept for RTL parity, unused).
quartz_struct! CdcL2pIn where
  reset       : BitVec 1
  tick_a      : BitVec 1
  tick_faster : BitVec 1
  in_a        : BitVec 1

-- Output bundle for `cdc_level_to_pulse` (`out_b = ~pulse[0] & pulse[1]`).
quartz_struct! CdcL2pOut where
  out_b : BitVec 1

/-- Single-clock `clk_a` (`pclk`) step for `cdc_level_to_pulse` (`1` FF, no reset). -/
@[expose] def stepCdcL2pSlow {var fn}
    (in_a : QExpr var fn .bool) : QEExpr var fn CdcL2pSlowState.qtype :=
  (quartz| { in_a_d := $in_a : CdcL2pSlowState })

/-- Single-clock `clk_faster` (`aclk`) step for `cdc_level_to_pulse` (`3` FF, no reset). -/
@[expose] def stepCdcL2pFast {var fn}
    (st : QExpr var fn CdcL2pFastState.qtype)
    (in_a_d in_a : QExpr var fn .bool) : QEExpr var fn CdcL2pFastState.qtype :=
  (quartz|
    let st := $st; let in_a_d := $in_a_d; let in_a := $in_a
    let p2 := !in_a_d && in_a
    let p1 := st.pulse[2]
    let p0 := st.pulse[1]
    { pulse := p2 ++ p1 ++ p0 : CdcL2pFastState })

/-- Combinational output `out_b = ~pulse[0] & pulse[1]` of `cdc_level_to_pulse`. -/
@[expose] def cdcL2pOut {var fn} (st : QExpr var fn CdcL2pFastState.qtype) :
    QExpr var fn .bool :=
  (quartz| !($st).pulse[0] && ($st).pulse[1])

/-- Dual-clock step for one `cdc_level_to_pulse` instance (`4` FF, `tick_a`/`tick_faster`). -/
@[expose] def stepCdcL2p {var fn}
    (st : QExpr var fn CdcL2pState.qtype) (inp : QExpr var fn CdcL2pIn.qtype) :
    QEExpr var fn (.pair CdcL2pState.qtype CdcL2pOut.qtype) :=
  (quartz|
    let st := $st; let inp := $inp
    let slowNxt := $(stepCdcL2pSlow (quartz| inp.in_a))
    let fastNxt := $(stepCdcL2pFast (quartz| st.fast) (quartz| st.slow.in_a_d) (quartz| inp.in_a))
    let slow' := if inp.tick_a then slowNxt else st.slow
    let fast' := if inp.tick_faster then fastNxt else st.fast
    let st' : CdcL2pState := { slow := slow', fast := fast' }
    let out : CdcL2pOut := { out_b := $(cdcL2pOut (quartz| st.fast)) }
    (st', out))

/-- Tier-3 `QFns` kernel for `cdc_level_to_pulse` (`4` FF). -/
@[expose] def cdcL2pStepFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair CdcL2pState.qtype CdcL2pIn.qtype)
      (.pair CdcL2pState.qtype CdcL2pOut.qtype) :=
  (quartz|
    fn step_cdc_level_to_pulse (arg : .pair CdcL2pState.qtype CdcL2pIn.qtype) :
        .pair CdcL2pState.qtype CdcL2pOut.qtype :=
      $(stepCdcL2p (quartz| arg.1) (quartz| arg.2)))

/-- `QSeqModule` for `cdc_level_to_pulse` (`4` FF = `1 pclk` + `3 aclk`, no reset). -/
@[expose] def qCdcLevelToPulse :
    QSeqModule CdcL2pIn.qtype CdcL2pState.qtype CdcL2pOut.qtype :=
  mkSeq "cdc_level_to_pulse" (cdcL2pStepFn _ _)

/-! ### Bank of all 28 `cdc_level_to_pulse` instances (`112` FF = `28 pclk` + `84 aclk`) -/

-- State of all 28 `cdc_level_to_pulse` instances in `bio_bdma` (`112` FF exact).
quartz_struct! CdcL2pBankState where
  ctl_action_cdc        : CdcL2pState
  push_cdc              : QVec CdcL2pState 4
  pull_cdc              : QVec CdcL2pState 4
  event_set_cdc         : CdcL2pState
  event_clr_cdc         : CdcL2pState
  fifo_clr_cdc          : CdcL2pState
  event_set_alias_cdc   : QVec CdcL2pState 4
  event_clr_alias_cdc   : QVec CdcL2pState 4
  push_alias_cdc        : QVec CdcL2pState 4
  pull_alias_cdc        : QVec CdcL2pState 4

-- Inputs to the 28-instance `cdc_level_to_pulse` bank (matching `bio_bdma.sv` RTL signals).
quartz_struct! CdcL2pBankIn where
  reset                      : BitVec 1
  tick_pclk                  : BitVec 1
  tick_aclk                  : BitVec 1
  ctl_action                 : BitVec 1
  push                       : BitVec 4
  pull                       : BitVec 4
  pclk_event_set_valid       : BitVec 1
  pclk_event_clr_valid       : BitVec 1
  do_fifo_clr                : BitVec 1
  pclk_event_set_valid_alias : BitVec 4
  pclk_event_clr_valid_alias : BitVec 4
  push_alias                 : BitVec 4
  pull_alias                 : BitVec 4

-- Outputs from the 28-instance `cdc_level_to_pulse` bank (matching `bio_bdma.sv` RTL signals).
quartz_struct! CdcL2pBankOut where
  ctl_action_sync            : BitVec 1
  push_sync                  : BitVec 4
  pull_sync                  : BitVec 4
  host_event_set_valid       : BitVec 1
  host_event_clr_valid       : BitVec 1
  do_fifo_clr_aclk           : BitVec 1
  host_event_set_valid_alias : BitVec 4
  host_event_clr_valid_alias : BitVec 4
  push_alias_sync            : BitVec 4
  pull_alias_sync            : BitVec 4

/-- Helper: step a 4-lane vector of `cdc_level_to_pulse` instances in parallel. -/
@[expose] def stepCdcL2pVec4 {var fn}
    (reset tickP tickA : QExpr var fn .bool)
    (sts : QExpr var fn (.array CdcL2pState.qtype 4))
    (ins : QExpr var fn (.bits 4)) :
    QEExpr var fn (.pair (.array CdcL2pState.qtype 4) (.bits 4)) :=
  (quartz|
    let reset := $reset; let tickP := $tickP; let tickA := $tickA
    let sts := $sts; let ins := $ins
    let i0 : CdcL2pIn := { reset := reset, tick_a := tickP, tick_faster := tickA, in_a := ins[0] }
    let i1 : CdcL2pIn := { reset := reset, tick_a := tickP, tick_faster := tickA, in_a := ins[1] }
    let i2 : CdcL2pIn := { reset := reset, tick_a := tickP, tick_faster := tickA, in_a := ins[2] }
    let i3 : CdcL2pIn := { reset := reset, tick_a := tickP, tick_faster := tickA, in_a := ins[3] }
    let r0 := $(stepCdcL2p (quartz| sts[0]) (quartz| i0))
    let r1 := $(stepCdcL2p (quartz| sts[1]) (quartz| i1))
    let r2 := $(stepCdcL2p (quartz| sts[2]) (quartz| i2))
    let r3 := $(stepCdcL2p (quartz| sts[3]) (quartz| i3))
    let nextVec := #[r0.1, r1.1, r2.1, r3.1]
    let outBits := (r3.2).out_b ++ (r2.2).out_b ++ (r1.2).out_b ++ (r0.2).out_b
    (nextVec, outBits))

/-- Dual-clock step for the 28-instance `cdc_level_to_pulse` bank (`112` FF). -/
@[expose] def stepCdcL2pBank {var fn}
    (st : QExpr var fn CdcL2pBankState.qtype) (inp : QExpr var fn CdcL2pBankIn.qtype) :
    QEExpr var fn (.pair CdcL2pBankState.qtype CdcL2pBankOut.qtype) :=
  (quartz|
    let st := $st; let inp := $inp
    let rst := inp.reset; let tp := inp.tick_pclk; let ta := inp.tick_aclk
    let inCtl : CdcL2pIn :=
      { reset := rst, tick_a := tp, tick_faster := ta, in_a := inp.ctl_action }
    let inEvS : CdcL2pIn :=
      { reset := rst, tick_a := tp, tick_faster := ta, in_a := inp.pclk_event_set_valid }
    let inEvC : CdcL2pIn :=
      { reset := rst, tick_a := tp, tick_faster := ta, in_a := inp.pclk_event_clr_valid }
    let inFcl : CdcL2pIn :=
      { reset := rst, tick_a := tp, tick_faster := ta, in_a := inp.do_fifo_clr }
    let rCtl := $(stepCdcL2p (quartz| st.ctl_action_cdc) (quartz| inCtl))
    let rPsh := $(stepCdcL2pVec4 (quartz| rst) (quartz| tp) (quartz| ta)
      (quartz| st.push_cdc) (quartz| inp.push))
    let rPul := $(stepCdcL2pVec4 (quartz| rst) (quartz| tp) (quartz| ta)
      (quartz| st.pull_cdc) (quartz| inp.pull))
    let rEvS := $(stepCdcL2p (quartz| st.event_set_cdc) (quartz| inEvS))
    let rEvC := $(stepCdcL2p (quartz| st.event_clr_cdc) (quartz| inEvC))
    let rFcl := $(stepCdcL2p (quartz| st.fifo_clr_cdc) (quartz| inFcl))
    let rESA := $(stepCdcL2pVec4 (quartz| rst) (quartz| tp) (quartz| ta)
      (quartz| st.event_set_alias_cdc) (quartz| inp.pclk_event_set_valid_alias))
    let rECA := $(stepCdcL2pVec4 (quartz| rst) (quartz| tp) (quartz| ta)
      (quartz| st.event_clr_alias_cdc) (quartz| inp.pclk_event_clr_valid_alias))
    let rPsA := $(stepCdcL2pVec4 (quartz| rst) (quartz| tp) (quartz| ta)
      (quartz| st.push_alias_cdc) (quartz| inp.push_alias))
    let rPlA := $(stepCdcL2pVec4 (quartz| rst) (quartz| tp) (quartz| ta)
      (quartz| st.pull_alias_cdc) (quartz| inp.pull_alias))
    let st' : CdcL2pBankState := {
      ctl_action_cdc      := rCtl.1,
      push_cdc            := rPsh.1,
      pull_cdc            := rPul.1,
      event_set_cdc       := rEvS.1,
      event_clr_cdc       := rEvC.1,
      fifo_clr_cdc        := rFcl.1,
      event_set_alias_cdc := rESA.1,
      event_clr_alias_cdc := rECA.1,
      push_alias_cdc      := rPsA.1,
      pull_alias_cdc      := rPlA.1
    }
    let out : CdcL2pBankOut := {
      ctl_action_sync            := (rCtl.2).out_b,
      push_sync                  := rPsh.2,
      pull_sync                  := rPul.2,
      host_event_set_valid       := (rEvS.2).out_b,
      host_event_clr_valid       := (rEvC.2).out_b,
      do_fifo_clr_aclk           := (rFcl.2).out_b,
      host_event_set_valid_alias := rESA.2,
      host_event_clr_valid_alias := rECA.2,
      push_alias_sync            := rPsA.2,
      pull_alias_sync            := rPlA.2
    }
    (st', out))

/-- Tier-3 `QFns` kernel for the 28-instance `cdc_level_to_pulse` bank (`112` FF). -/
@[expose] def cdcL2pBankStepFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair CdcL2pBankState.qtype CdcL2pBankIn.qtype)
      (.pair CdcL2pBankState.qtype CdcL2pBankOut.qtype) :=
  (quartz|
    fn step_cdc_l2p_bank (arg : .pair CdcL2pBankState.qtype CdcL2pBankIn.qtype) :
        .pair CdcL2pBankState.qtype CdcL2pBankOut.qtype :=
      $(stepCdcL2pBank (quartz| arg.1) (quartz| arg.2)))

/-- `QSeqModule` for all 28 `cdc_level_to_pulse` instances (`112` FF = `28 pclk` + `84 aclk`). -/
@[expose] def qCdcL2pBank :
    QSeqModule CdcL2pBankIn.qtype CdcL2pBankState.qtype CdcL2pBankOut.qtype :=
  mkSeq "cdc_l2p_bank_28" (cdcL2pBankStepFn _ _)

/-! ## 4. `ICG` — Clock-Gate Enable Semantics (`lib/icg.v`, `bio_bdma.sv:1867`, `0` FF) -/

/-- `ICG` effective enable (`EN || SE`). -/
@[expose] def qIcgEnable {var fn} (en se : QExpr var fn .bool) : QExpr var fn .bool :=
  (quartz| $en || $se)

/-- `ICG` gated clock tick (`CK_tick && (EN || SE)`). -/
@[expose] def qIcgTick {var fn} (ckTick en se : QExpr var fn .bool) : QExpr var fn .bool :=
  (quartz| $ckTick && ($en || $se))

/-- Per-core gated clock tick (`bio_bdma.sv:1867`: `EN = ~stall[j]`, `SE = cmatpg`). -/
@[expose] def qCoreClkTick {var fn} (aclkTick stall cmatpg : QExpr var fn .bool) :
    QExpr var fn .bool :=
  (quartz| $aclkTick && (!$stall || $cmatpg))

/-- Functional-mode (`cmatpg = 0`) per-core clock tick: ticks on an `aclk` edge iff `!stall`. -/
@[expose] def icgCoreTickFunc (aclkTick stall : BitVec 1) : BitVec 1 :=
  aclkTick &&& ~~~stall

/-! ## 5. State-Size Lemmas & Well-Formedness (`<= std3`) -/

theorem sccFfState_size (w : Nat) : (SccFfState.qtype w).size = w := by
  simp [SccFfState.qtype, QType.size, QType.sizeStruct]

theorem sccFfState_hasNoPadding (w : Nat) : (SccFfState.qtype w).hasNoPadding = true := by
  simp [SccFfState.qtype, QType.hasNoPadding, QType.hasNoPaddingStruct]

theorem prims_layout_checks :
    (SccFfState.qtype 32).size = 32 ∧ (SccFfState.qtype 32).hasNoPadding = true ∧
    (SccFfState.qtype 24).size = 24 ∧ (SccFfState.qtype 24).hasNoPadding = true ∧
    CdcL2pSlowState.qtype.size = 1 ∧ CdcL2pSlowState.qtype.hasNoPadding = true ∧
    CdcL2pFastState.qtype.size = 3 ∧ CdcL2pFastState.qtype.hasNoPadding = true ∧
    CdcL2pState.qtype.size = 4 ∧ CdcL2pState.qtype.hasNoPadding = true ∧
    CdcL2pBankState.qtype.size = 112 ∧ CdcL2pBankState.qtype.hasNoPadding = true ∧
    2 * (SccFfState.qtype 32).size + (SccFfState.qtype 24).size +
      CdcL2pBankState.qtype.size = 200 := by
  decide

theorem qSccFf32_wf : qSccFf32.Wf := QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)
theorem qSccFf24_wf : qSccFf24.Wf := QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)
theorem qPriorityDemux1x4_wf : qPriorityDemux1x4.Wf := QFns.wf_of_roundtrip _ (fun _ _ => rfl)
theorem qPriorityDemux1x5_wf : qPriorityDemux1x5.Wf := QFns.wf_of_roundtrip _ (fun _ _ => rfl)
theorem qPriorityDemux24x5_wf : qPriorityDemux24x5.Wf := QFns.wf_of_roundtrip _ (fun _ _ => rfl)
theorem qPriorityDemux32x5_wf : qPriorityDemux32x5.Wf := QFns.wf_of_roundtrip _ (fun _ _ => rfl)
theorem qCdcLevelToPulse_wf : qCdcLevelToPulse.Wf :=
  QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)
theorem qCdcL2pBank_wf : qCdcL2pBank.Wf := QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)

/-! ## 6. Shared `BitVec` Evaluation Helpers & Functional Theorems (`<= std3`) -/

/-- Extracting 1 bit at index `k` equals `BitVec.ofBool (x.getLsbD k)`. -/
theorem extractLsb1_eq_ofBool {n : Nat} (x : BitVec n) (k : Nat) :
    x.extractLsb' k 1 = BitVec.ofBool (x.getLsbD k) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; rcases Nat.lt_one_iff.mp hj with rfl; simp

/-- Extracting 1 bit at index `k` and testing `!= 0#1` equals `getLsbD k`. -/
theorem extractLsb1_ne_zero {n : Nat} (x : BitVec n) (k : Nat) :
    (x.extractLsb' k 1 != 0#1) = x.getLsbD k := by
  rw [extractLsb1_eq_ofBool]; cases x.getLsbD k <;> rfl

theorem bv1_ofBool_ne_zero (b : Bool) : (BitVec.ofBool b != 0#1) = b := by
  cases b <;> rfl

theorem bv1_and_ne_zero (a b : BitVec 1) :
    ((a &&& b) != 0#1) = ((a != 0#1) && (b != 0#1)) := by
  revert a b; decide

theorem bv1_or_ne_zero (a b : BitVec 1) :
    ((a ||| b) != 0#1) = ((a != 0#1) || (b != 0#1)) := by
  revert a b; decide

theorem bv1_not_ne_zero (a : BitVec 1) :
    ((BitVec.ofBool (a == 0#1)) != 0#1) = !(a != 0#1) := by
  revert a; decide

theorem bv1_ne_zero_eq_getLsbD0 (a : BitVec 1) : (a != 0#1) = a.getLsbD 0 := by
  revert a; decide

/-- Denotational step equation for `qSccFf w` over arbitrary state and inputs. -/
theorem qSccFf_step_eq (w : Nat) (st : SccFfState w) (inp : SccFfIn w) :
    let res := (qSccFf w).stepFn (SccFfState.toQ w st) (SccFfIn.toQ w inp)
    let q_sc := (inp.set &&& ~~~inp.clr) ||| (st.q &&& ~~~(inp.set ^^^ inp.clr))
    let q_body := (inp.clobber &&& inp.value) ||| (~~~inp.clobber &&& q_sc)
    let q_next := if inp.reset_n == 0#1 then 0#w else q_body
    SccFfState.ofQ w res.1 = { q := q_next } ∧
    SccFfOut.ofQ w res.2 = { q := st.q } := by
  have hnot : (BitVec.ofBool (inp.reset_n == 0#1) != 0#1) = (inp.reset_n == 0#1) := by
    cases h : (inp.reset_n == 0#1) <;> rfl
  constructor
  · change SccFfState.mk
      (if (BitVec.ofBool (inp.reset_n == 0#1) != 0#1) = true then 0#w
       else (inp.clobber &&& inp.value) |||
         (~~~inp.clobber &&& ((inp.set &&& ~~~inp.clr) ||| (st.q &&& ~~~(inp.set ^^^ inp.clr)))))
      = _
    rw [hnot]
  · rfl

/-- Asynchronous active-low reset of `scc_ff`: `reset_n = 0` drives next `q` to `0#w`. -/
theorem qSccFf_reset (w : Nat) (st : SccFfState w) (inp : SccFfIn w)
    (hrst : inp.reset_n = 0#1) :
    (SccFfState.ofQ w ((qSccFf w).stepFn (SccFfState.toQ w st) (SccFfIn.toQ w inp)).1).q =
      0#w := by
  rw [(qSccFf_step_eq w st inp).1]; simp [hrst]

/-- Per-bit functional specification of `scc_ff` (`reset_n = 1`):
`clobber[i]` loads `value[i]`; else `set[i] ∧ ¬clr[i]` sets `1`;
else `¬set[i] ∧ clr[i]` clears `0`; else (including simultaneous `set[i] = clr[i] = 1`) holds. -/
theorem qSccFf_step_bit (w : Nat) (st : SccFfState w) (inp : SccFfIn w)
    (hrst : inp.reset_n = 1#1) (i : Nat) (hi : i < w) :
    (SccFfState.ofQ w ((qSccFf w).stepFn (SccFfState.toQ w st) (SccFfIn.toQ w inp)).1).q.getLsbD i =
      if inp.clobber.getLsbD i then inp.value.getLsbD i
      else if inp.set.getLsbD i && !inp.clr.getLsbD i then true
      else if !inp.set.getLsbD i && inp.clr.getLsbD i then false
      else st.q.getLsbD i := by
  rw [(qSccFf_step_eq w st inp).1]
  simp only [hrst, beq_iff_eq, BitVec.reduceEq, ↓reduceIte]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor, hi,
    decide_true, Bool.true_and]
  cases inp.clobber.getLsbD i <;> cases inp.value.getLsbD i <;>
    cases inp.set.getLsbD i <;> cases inp.clr.getLsbD i <;> cases st.q.getLsbD i <;> rfl

/-- Vector-level `scc_ff` step when `reset_n = 1` and `clobber = 0` (all 3 `bio_bdma` instances). -/
theorem qSccFf_step_no_clobber (w : Nat) (st : SccFfState w) (inp : SccFfIn w)
    (hrst : inp.reset_n = 1#1) (hclob : inp.clobber = 0#w) :
    (SccFfState.ofQ w ((qSccFf w).stepFn (SccFfState.toQ w st) (SccFfIn.toQ w inp)).1).q =
      (inp.set &&& ~~~inp.clr) ||| (st.q &&& ~~~(inp.set ^^^ inp.clr)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [qSccFf_step_bit w st inp hrst i hi]
  simp only [hclob, BitVec.getLsbD_zero, Bool.false_eq_true, ↓reduceIte,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor, hi,
    decide_true, Bool.true_and]
  cases inp.set.getLsbD i <;> cases inp.clr.getLsbD i <;> cases st.q.getLsbD i <;> rfl

/-- Simultaneous `set[i] = true` and `clr[i] = true` (with `clobber[i] = false`) holds `q[i]`. -/
theorem qSccFf_simultaneous_set_clr_holds (w : Nat) (st : SccFfState w) (inp : SccFfIn w)
    (hrst : inp.reset_n = 1#1) (i : Nat) (hi : i < w)
    (hclob : inp.clobber.getLsbD i = false)
    (hset : inp.set.getLsbD i = true) (hclr : inp.clr.getLsbD i = true) :
    (SccFfState.ofQ w ((qSccFf w).stepFn (SccFfState.toQ w st) (SccFfIn.toQ w inp)).1).q.getLsbD i =
      st.q.getLsbD i := by
  rw [qSccFf_step_bit w st inp hrst i hi, hclob, hset, hclr]; rfl

/-- Exact priority semantics of `qPriorityDemux4Mod w` (`stb[0]` highest → `stb[3]` lowest). -/
theorem qPriorityDemux4_eval (w : Nat) (stb : BitVec 4) (d0 d1 d2 d3 : BitVec w) :
    let inp : PriorityDemux4In w :=
      { stb := stb, data_in := .cons d0 (.cons d1 (.cons d2 (.cons d3 .nil))) }
    (PriorityDemuxOut.ofQ w
      (evalQFns (qPriorityDemux4Mod w).body (PriorityDemux4In.toQ w inp))).data_out =
      if stb.getLsbD 0 then d0
      else if stb.getLsbD 1 then d1
      else if stb.getLsbD 2 then d2
      else if stb.getLsbD 3 then d3
      else 0#w := by
  change (if (stb.extractLsb' 0 1 != 0#1) = true then d0
          else if (stb.extractLsb' 1 1 != 0#1) = true then d1
          else if (stb.extractLsb' 2 1 != 0#1) = true then d2
          else if (stb.extractLsb' 3 1 != 0#1) = true then d3
          else 0#w) = _
  rw [extractLsb1_ne_zero stb 0, extractLsb1_ne_zero stb 1,
      extractLsb1_ne_zero stb 2, extractLsb1_ne_zero stb 3]

/-- Exact priority semantics of `qPriorityDemux5Mod w` (`stb[0]` highest → `stb[4]` lowest). -/
theorem qPriorityDemux5_eval (w : Nat) (stb : BitVec 5) (d0 d1 d2 d3 d4 : BitVec w) :
    let inp : PriorityDemux5In w :=
      { stb := stb, data_in := .cons d0 (.cons d1 (.cons d2 (.cons d3 (.cons d4 .nil)))) }
    (PriorityDemuxOut.ofQ w
      (evalQFns (qPriorityDemux5Mod w).body (PriorityDemux5In.toQ w inp))).data_out =
      if stb.getLsbD 0 then d0
      else if stb.getLsbD 1 then d1
      else if stb.getLsbD 2 then d2
      else if stb.getLsbD 3 then d3
      else if stb.getLsbD 4 then d4
      else 0#w := by
  change (if (stb.extractLsb' 0 1 != 0#1) = true then d0
          else if (stb.extractLsb' 1 1 != 0#1) = true then d1
          else if (stb.extractLsb' 2 1 != 0#1) = true then d2
          else if (stb.extractLsb' 3 1 != 0#1) = true then d3
          else if (stb.extractLsb' 4 1 != 0#1) = true then d4
          else 0#w) = _
  rw [extractLsb1_ne_zero stb 0, extractLsb1_ne_zero stb 1,
      extractLsb1_ne_zero stb 2, extractLsb1_ne_zero stb 3,
      extractLsb1_ne_zero stb 4]

/-- Self-strobed 1-bit 4-way `priority_demux` (as instantiated 128× in `bio_bdma` GPIO logic)
collapses identically to the 4-way OR of `(valid[i] && req[i])`. -/
theorem priorityDemux1x4_selfStrobe_eq_or (v0 v1 v2 v3 r0 r1 r2 r3 : Bool) :
    let stb : BitVec 4 :=
      BitVec.ofBool (v3 && r3) ++ BitVec.ofBool (v2 && r2) ++
      BitVec.ofBool (v1 && r1) ++ BitVec.ofBool (v0 && r0)
    let inp : PriorityDemux4In 1 := {
      stb := stb,
      data_in := .cons (BitVec.ofBool r0) (.cons (BitVec.ofBool r1)
        (.cons (BitVec.ofBool r2) (.cons (BitVec.ofBool r3) .nil)))
    }
    (PriorityDemuxOut.ofQ 1
      (evalQFns qPriorityDemux1x4.body (PriorityDemux4In.toQ 1 inp))).data_out =
      BitVec.ofBool ((v0 && r0) || (v1 && r1) || (v2 && r2) || (v3 && r3)) := by
  cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;>
    cases r0 <;> cases r1 <;> cases r2 <;> cases r3 <;> rfl

/-- `cdc_level_to_pulse` single-cycle pulse on `aclk` after a rising edge of `in_a`
(settled low `in_a_d = 0, pulse = 0` → `in_a = 1` for 3 fast ticks while `tick_a = 0`):
outputs `out_b = 0` on cycles 0 and 1, `out_b = 1` on cycle 2, and `out_b = 0` on cycle 3. -/
theorem qCdcLevelToPulse_rising_edge_pulse (rst0 rst1 rst2 rst3 : BitVec 1) :
    let s0 : CdcL2pState := { slow := { in_a_d := 0#1 }, fast := { pulse := 0#3 } }
    let i0 : CdcL2pIn := { reset := rst0, tick_a := 0#1, tick_faster := 1#1, in_a := 1#1 }
    let i1 : CdcL2pIn := { reset := rst1, tick_a := 0#1, tick_faster := 1#1, in_a := 1#1 }
    let i2 : CdcL2pIn := { reset := rst2, tick_a := 0#1, tick_faster := 1#1, in_a := 1#1 }
    let i3 : CdcL2pIn := { reset := rst3, tick_a := 0#1, tick_faster := 1#1, in_a := 1#1 }
    let r0 := qCdcLevelToPulse.stepFn (CdcL2pState.toQ s0) (CdcL2pIn.toQ i0)
    let r1 := qCdcLevelToPulse.stepFn r0.1 (CdcL2pIn.toQ i1)
    let r2 := qCdcLevelToPulse.stepFn r1.1 (CdcL2pIn.toQ i2)
    let r3 := qCdcLevelToPulse.stepFn r2.1 (CdcL2pIn.toQ i3)
    (CdcL2pOut.ofQ r0.2).out_b = 0#1 ∧
    (CdcL2pOut.ofQ r1.2).out_b = 0#1 ∧
    (CdcL2pOut.ofQ r2.2).out_b = 1#1 ∧
    (CdcL2pOut.ofQ r3.2).out_b = 0#1 := by
  revert rst0 rst1 rst2 rst3; decide

/-- `ICG` functional-mode (`cmatpg = 0`) core tick equivalence: core `j` ticks on an `aclk` edge
iff `aclkTick = 1` and `stall = 0`. -/
theorem icgCoreTickFunc_iff (aclkTick stall : BitVec 1) :
    icgCoreTickFunc aclkTick stall = 1#1 ↔ aclkTick = 1#1 ∧ stall = 0#1 := by
  revert aclkTick stall; decide

/-- Direct denotational bridge on Quartz combinator `qCoreClkTick`: in functional mode
(`cmatpg = 0#1`), `qCoreClkTick` evaluates identically to `icgCoreTickFunc` and asserts `1#1`
iff `aclkTick = 1#1 ∧ stall = 0#1`. -/
theorem qCoreClkTick_eval_func_iff (aclkTick stall : BitVec 1) :
    (qCoreClkTick (var := QType.interp) (fn := QType.interpFn)
      (.const aclkTick) (.const stall) (.const 0#1)).interp = icgCoreTickFunc aclkTick stall ∧
    ((qCoreClkTick (var := QType.interp) (fn := QType.interpFn)
      (.const aclkTick) (.const stall) (.const 0#1)).interp = 1#1 ↔
      aclkTick = 1#1 ∧ stall = 0#1) := by
  revert aclkTick stall; decide

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Prims
