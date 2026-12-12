/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.Transform
public import LeanQbe.T.Examples.Quartz.Wf
public import LeanQbe.T.Examples.Quartz.DbWf
public import LeanQbe.T.Examples.Cec.Netlist.ClockTraceProofs
public import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# `TV0Bio` Timer + Pin-Wakable Ultra-Low-Power WFE Clock-Gating Controller
(`LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Wfe`)

Pure Tier-0 (`<= std3`, `0` `sorry`, `0` warnings) always-on Wait-For-Event (WFE) wake controller
and glitch-free Integrated Clock Gating (ICG) enable generator (`71` FFs, zero padding, zero
constant-folded FFs) designed to drive real foundry positive-edge ICG cells (`sg13g2_lgcp_1` /
`sg13g2_slgcp_1` on IHP SG13G2 and `gf180mcu_fd_sc_mcu7t5v0__icgtp_2` on GF180MCU):
- **Glitch-free registered ICG enable (`clkEnQ`) + reset override (`out.clkEn`):**
  During active operation (`rstN = 1#1`), `out.clkEn = st.clkEnQ` comes directly from a flip-flop
  output for clean setup/hold to the ICG internal active-low latch. During synchronous reset
  (`rstN = 0#1`), `out.clkEn = (!inp.rstN) || st.clkEnQ = 1#1` unconditionally forces `gclk`
  active (even from X-initialized power-on registers in 4-state simulation) so synchronous reset
  reaches every flip-flop in the gated bank on the very first clock edge.
- **Zero-lost-wakeup priority:** Wake sources (`timer`, synchronized `uiIn[7:0]` pin edges —
  automatically covering `ui_in[4]` UART RX start-bit, watchdog trip `wdtTripped`, and hardware
  `faultIn`) unconditionally beat `sleepReq` on the same cycle.
- **Sticky fail-closed HALT & tile-deselect gating:** Both `ena = 0#1` and `coreHalted = 1#1`
  unconditionally gate the main clock (`nxt.clkEnQ = 0#1`), preserving **T3** fail-closed HALT
  while slashing idle/halted dynamic clock power.
- **Zero-Gap ICG soundness (`wfe_icg_stutter_equiv`, `wfe_icg_clockNet_sound`):**
  Connects directly to `Cec.Netlist.evalIcgOutput .posedge`, `evalClockEdge .posedge`, and
  `ClockNetActive` (`ClockTraceProofs`), proving that gating the main bank via a `.posedge` ICG
  cell matches single-clock Quartz stutter `if clkEn then nextGated else curGated` bit-for-bit.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Wfe

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Cec.Netlist

public section

/-! ## 1. Hardware Struct Schemas (`quartz_struct!`, Zero Padding) -/

-- WFE wake controller input bundle (`90` bits, zero padding).
quartz_struct! WfeIn where
  rstN          : BitVec 1
  ena           : BitVec 1
  coreHalted    : BitVec 1
  faultIn       : BitVec 1
  wdtTripped    : BitVec 1
  cycleCnt      : BitVec 32
  uiIn          : BitVec 8
  cfgWe         : BitVec 1
  sleepReq      : BitVec 1
  wakeTimerEnIn : BitVec 1
  wakePinMaskIn : BitVec 8
  wakeTargetIn  : BitVec 32
  wakeTargetWe  : BitVec 1
  clearCause    : BitVec 1

-- WFE wake controller always-on flip-flop state (`71` FFs, zero padding, zero constant FFs).
-- `wakeCause`: `[0]=timer`, `[1]=pin`, `[2]=wdt`, `[3]=fault`.
quartz_struct! WfeState where
  sleepQ      : BitVec 1
  clkEnQ      : BitVec 1
  wakeTimerEn : BitVec 1
  wakeTarget  : BitVec 32
  wakePinMask : BitVec 8
  uiSync1     : BitVec 8
  uiSync2     : BitVec 8
  uiPrev      : BitVec 8
  wakeCause   : BitVec 4

-- WFE wake controller output bundle (`7` bits, zero padding).
quartz_struct! WfeOut where
  clkEn     : BitVec 1
  sleeping  : BitVec 1
  wakeEvent : BitVec 1
  wakeCause : BitVec 4

end

@[expose] public section

/-! ## 2. Synthesizable Always-On WFE Wake Controller (`qWfeCtrl`) -/

/-- Synthesizable always-on timer + pin-edge + WDT + fault WFE controller generating a glitch-free
registered ICG enable (`clkEnQ`) with active-low reset override (`out.clkEn`) (`QFns`). -/
def qWfeCtrl {var fn} :
    QFns var fn (.pair WfeState.qtype WfeIn.qtype) (.pair WfeState.qtype WfeOut.qtype) :=
  (quartz|
    fn wfe_step (arg) :=
      let (st, inp) := arg
      let run := inp.rstN && inp.ena
      let activeRun := run && (!inp.coreHalted)
      -- 1. Wake predicates (timer match, 2-FF synchronized pin edge, WDT trip, hardware fault)
      let timerWake := st.wakeTimerEn && (inp.cycleCnt == st.wakeTarget)
      let pinEdge := st.uiSync2 ^^^ st.uiPrev
      let pinWake := (pinEdge &&& st.wakePinMask) != 0#8
      let wdtWake := inp.wdtTripped
      let faultWake := inp.faultIn
      let anyWake := timerWake || pinWake || wdtWake || faultWake
      let wakeCauseBits : QType.bits 4 :=
        (((faultWake ++ wdtWake) ++ pinWake) ++ timerWake)
      -- 2. Outputs: reset immediately forces clkEn = 1#1 (put (!inp.rstN) first for 4-state X-safe
      --    resolution in gate/RTL sim); active mode drives registered st.clkEnQ directly.
      let clkEnOut := (!inp.rstN) || st.clkEnQ
      let sleepingOut := inp.rstN && st.sleepQ
      let wakeEventOut := activeRun && anyWake
      -- 3. Next-state sleep & glitch-free ICG enable registers
      let sleepQN :=
        if !inp.rstN then 0#1
        else if anyWake then 0#1
        else if activeRun && inp.sleepReq then 1#1
        else st.sleepQ
      let clkEnQN :=
        if !inp.rstN then 1#1
        else if !inp.ena then 0#1
        else if inp.coreHalted then 0#1
        else !sleepQN
      -- 4. Configuration & sticky wake-cause registers (all 71 FFs toggle 0 <-> 1 after reset)
      let wakeTimerEnN :=
        if !inp.rstN then 0#1
        else if activeRun && inp.cfgWe then inp.wakeTimerEnIn
        else st.wakeTimerEn
      let wakePinMaskN :=
        if !inp.rstN then 0#8
        else if activeRun && inp.cfgWe then inp.wakePinMaskIn
        else st.wakePinMask
      let wakeTargetN :=
        if !inp.rstN then 0#32
        else if activeRun && inp.wakeTargetWe then inp.wakeTargetIn
        else st.wakeTarget
      -- 5. 2-FF metastability synchronizer + edge-history register on ui_in[7:0]
      let uiSync1N := if !inp.rstN then 0#8 else inp.uiIn
      let uiSync2N := if !inp.rstN then 0#8 else st.uiSync1
      let uiPrevN  := if !inp.rstN then 0#8 else st.uiSync2
      -- 6. Wake cause latch (new wake bits take priority over simultaneous clearCause)
      let baseCause := if inp.clearCause then 0#4 else st.wakeCause
      let wakeCauseN :=
        if !inp.rstN then 0#4
        else if activeRun && anyWake then (baseCause ||| wakeCauseBits)
        else baseCause
      let nxt : WfeState.qtype :=
        { sleepQ      := sleepQN
        , clkEnQ      := clkEnQN
        , wakeTimerEn := wakeTimerEnN
        , wakeTarget  := wakeTargetN
        , wakePinMask := wakePinMaskN
        , uiSync1     := uiSync1N
        , uiSync2     := uiSync2N
        , uiPrev      := uiPrevN
        , wakeCause   := wakeCauseN }
      let out : WfeOut.qtype :=
        { clkEn     := clkEnOut
        , sleeping  := sleepingOut
        , wakeEvent := wakeEventOut
        , wakeCause := st.wakeCause }
      (nxt, out))

/-- Standalone sequential wrapper for `qWfeCtrl`. -/
def qWfeCtrlMod : QSeqModule WfeIn.qtype WfeState.qtype WfeOut.qtype where
  name := "tv0bio_wfe"
  initState := .undef WfeState.qtype
  step := fun {_var _fn} => qWfeCtrl

/-! ## 3. Layout, Well-Formedness, & Bit-Level Helper Lemmas (`<= std3`) -/

/-- Exact bit-width & zero-padding layout audit for `WfeIn`, `WfeState`, and `WfeOut`. -/
theorem wfe_layout :
    WfeIn.qtype.size = 90 ∧
    WfeIn.qtype.hasNoPadding = true ∧
    WfeState.qtype.size = 71 ∧
    WfeState.qtype.hasNoPadding = true ∧
    WfeOut.qtype.size = 7 ∧
    WfeOut.qtype.hasNoPadding = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem qWfeCtrl_wf : QFns.Wf (fun var fn => qWfeCtrl (var := var) (fn := fn)) :=
  QFns.wf_of_roundtrip _ (fun _ _ => rfl)

theorem qWfeCtrlMod_wf : qWfeCtrlMod.Wf :=
  QSeqModule.wf_of_roundtrip qWfeCtrlMod rfl (fun _ _ => rfl)

private theorem bv1_one_or (x : BitVec 1) : (1#1 ||| x) = 1#1 := by
  revert x; decide

private theorem bv1_or_one (x : BitVec 1) : (x ||| 1#1) = 1#1 := by
  revert x; decide

private theorem bv1_zero_and_any (x : BitVec 1) : (0#1 &&& x) = 0#1 := by
  revert x; decide

private theorem bv1_zero_or_zero : (0#1 ||| 0#1) = 0#1 := by decide

private theorem bv8_eq_zero_false {x : BitVec 8} (h : x ≠ 0#8) :
    (x == 0#8) = false := beq_false_of_ne h

private theorem bv32_eq_self (a : BitVec 32) : (a == a) = true := by simp

private theorem bv1_timer_wake_false (en : BitVec 1) (cc tgt : BitVec 32)
    (h : en = 0#1 ∨ cc ≠ tgt) :
    (en &&& BitVec.ofBool (cc == tgt)) = 0#1 := by
  rcases h with rfl | hne
  · exact bv1_zero_and_any _
  · have hb : (cc == tgt) = false := beq_false_of_ne hne
    rw [hb]
    revert en; decide

private theorem bv1_any_timer (pw wd fi : BitVec 1) :
    (1#1 ||| (pw ||| (wd ||| fi))) = 1#1 := by revert pw wd fi; decide

private theorem bv1_any_pin (tw wd fi : BitVec 1) :
    (tw ||| (1#1 ||| (wd ||| fi))) = 1#1 := by revert tw wd fi; decide

private theorem bv1_any_wdt (tw pw fi : BitVec 1) :
    (tw ||| (pw ||| (1#1 ||| fi))) = 1#1 := by revert tw pw fi; decide

private theorem bv1_any_fault (tw pw wd : BitVec 1) :
    (tw ||| (pw ||| (wd ||| 1#1))) = 1#1 := by revert tw pw wd; decide

private theorem bv4_bit0_timer (fi wd pw : BitVec 1) :
    (((fi ++ wd) ++ pw) ++ 1#1 : BitVec 4).extractLsb' 0 1 = 1#1 := by
  revert fi wd pw; decide

private theorem bv4_bit1_pin (fi wd tw : BitVec 1) :
    (((fi ++ wd) ++ 1#1) ++ tw : BitVec 4).extractLsb' 1 1 = 1#1 := by
  revert fi wd tw; decide

private theorem bv4_bit2_wdt (fi pw tw : BitVec 1) :
    (((fi ++ 1#1) ++ pw) ++ tw : BitVec 4).extractLsb' 2 1 = 1#1 := by
  revert fi pw tw; decide

private theorem bv4_bit3_fault (wd pw tw : BitVec 1) :
    (((1#1 ++ wd) ++ pw) ++ tw : BitVec 4).extractLsb' 3 1 = 1#1 := by
  revert wd pw tw; decide

private theorem bv1_active_run_one :
    ((1#1 &&& 1#1) &&& BitVec.ofBool ((0#1 : BitVec 1) == 0#1)) = 1#1 := by decide

private theorem bv1_wfe_wake_core (actRun tw pw wd fi sr sq : BitVec 1)
    (hAct : actRun = 1#1) (hAny : (tw ||| (pw ||| (wd ||| fi))) = 1#1) :
    (actRun &&& (tw ||| (pw ||| (wd ||| fi)))) = 1#1 ∧
    (if (BitVec.ofBool ((1#1 : BitVec 1) == 0#1) != 0#1) = true then 0#1
     else if ((tw ||| (pw ||| (wd ||| fi))) != 0#1) = true then 0#1
     else if ((actRun &&& sr) != 0#1) = true then 1#1 else sq) = 0#1 := by
  revert actRun tw pw wd fi sr sq hAct hAny; decide

private theorem bv1_clkEn_halt (en x : BitVec 1) :
    (if (BitVec.ofBool ((1#1 : BitVec 1) == 0#1) != 0#1) = true then 1#1
     else if (BitVec.ofBool (en == 0#1) != 0#1) = true then 0#1
     else if ((1#1 : BitVec 1) != 0#1) = true then 0#1
     else x) = 0#1 := by
  revert en x; decide

private theorem bv4_wfe_wake_cause_bit (idx : Nat) (actRun tw pw wd fi clr : BitVec 1)
    (wc : BitVec 4) (hAct : actRun = 1#1) (hAny : (tw ||| (pw ||| (wd ||| fi))) = 1#1)
    (hBit : (((fi ++ wd) ++ pw) ++ tw : BitVec 4).extractLsb' idx 1 = 1#1)
    (hIdx : idx < 4) :
    ((if (BitVec.ofBool ((1#1 : BitVec 1) == 0#1) != 0#1) = true then 0#4
      else if ((actRun &&& (tw ||| (pw ||| (wd ||| fi)))) != 0#1) = true then
        ((if (clr != 0#1) = true then 0#4 else wc) ||| (((fi ++ wd) ++ pw) ++ tw))
      else if (clr != 0#1) = true then 0#4 else wc).extractLsb' idx 1) = 1#1 := by
  have hCases : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by omega
  rcases hCases with rfl | rfl | rfl | rfl <;>
    (revert actRun tw pw wd fi clr wc hAct hAny hBit; decide)

private theorem bv1_wfe_sleep_core (actRun tw pw sq : BitVec 1)
    (hAct : actRun = 1#1) (hTw : tw = 0#1) (hPw : pw = 0#1) :
    (actRun &&& (tw ||| (pw ||| (0#1 ||| 0#1)))) = 0#1 ∧
    (if (BitVec.ofBool ((1#1 : BitVec 1) == 0#1) != 0#1) = true then 0#1
     else if ((tw ||| (pw ||| (0#1 ||| 0#1))) != 0#1) = true then 0#1
     else if ((actRun &&& 1#1) != 0#1) = true then 1#1 else sq) = 1#1 := by
  revert actRun tw pw sq hAct hTw hPw; decide

/-! ## 4. Machine-Checked WFE Reset, Gating, & Wake Soundness Theorems (`<= std3`) -/

/-- Active-low reset unconditionally forces `out.clkEn = 1#1` (so synchronous reset reaches every
gated FF), clears `sleepQ`, and resets `clkEnQ` to `1#1`. -/
theorem wfe_rst_forces_clkEn (st : WfeState) (inp : WfeIn) (hRst : inp.rstN = 0#1) :
    let res := (qWfeCtrl (var := QType.interp) (fn := QType.interpFn)).interp (st.toQ, inp.toQ)
    let nxt := WfeState.ofQ res.1
    let out := WfeOut.ofQ res.2
    out.clkEn = 1#1 ∧ nxt.sleepQ = 0#1 ∧ nxt.clkEnQ = 1#1 := by
  rcases st with ⟨sq, ce, wte, wt, wpm, s1, s2, up, wc⟩
  rcases inp with ⟨rn, en, ch, fi, wd, cc, ui, cw, sr, wti, wmi, wti32, wtw, clr⟩
  dsimp only at hRst ⊢
  subst hRst
  exact ⟨bv1_one_or ce, rfl, rfl⟩

/-- Tile deselection (`ena = 0#1`, outside reset) unconditionally gates the main clock on the next
cycle (`nxt.clkEnQ = 0#1`). -/
theorem wfe_dis_gates_clk (st : WfeState) (inp : WfeIn)
    (hRst : inp.rstN = 1#1) (hDis : inp.ena = 0#1) :
    let res := (qWfeCtrl (var := QType.interp) (fn := QType.interpFn)).interp (st.toQ, inp.toQ)
    let nxt := WfeState.ofQ res.1
    nxt.clkEnQ = 0#1 := by
  rcases st with ⟨sq, ce, wte, wt, wpm, s1, s2, up, wc⟩
  rcases inp with ⟨rn, en, ch, fi, wd, cc, ui, cw, sr, wti, wmi, wti32, wtw, clr⟩
  dsimp only at hRst hDis ⊢
  subst hRst; subst hDis
  rfl

/-- Sticky fail-closed HALT (`coreHalted = 1#1`, outside reset) unconditionally gates the main
clock (`nxt.clkEnQ = 0#1`), even if wake events occur. -/
theorem wfe_halt_gates_clk (st : WfeState) (inp : WfeIn)
    (hRst : inp.rstN = 1#1) (hHalt : inp.coreHalted = 1#1) :
    let res := (qWfeCtrl (var := QType.interp) (fn := QType.interpFn)).interp (st.toQ, inp.toQ)
    let nxt := WfeState.ofQ res.1
    nxt.clkEnQ = 0#1 := by
  rcases st with ⟨sq, ce, wte, wt, wpm, s1, s2, up, wc⟩
  rcases inp with ⟨rn, en, ch, fi, wd, cc, ui, cw, sr, wti, wmi, wti32, wtw, clr⟩
  dsimp only at hRst hHalt ⊢
  subst hRst; subst hHalt
  exact bv1_clkEn_halt en _

/-- Timer-compare match wakes the SoC, clears `sleepQ`, sets `clkEnQ = 1#1`, and records
`wakeCause[0] = 1#1` (even if `sleepReq = 1#1` or `clearCause = 1#1` on the same cycle). -/
theorem wfe_timer_wakes (st : WfeState) (inp : WfeIn)
    (hRst : inp.rstN = 1#1) (hEna : inp.ena = 1#1) (hNotHalt : inp.coreHalted = 0#1)
    (hTmrEn : st.wakeTimerEn = 1#1) (hMatch : inp.cycleCnt = st.wakeTarget) :
    let res := (qWfeCtrl (var := QType.interp) (fn := QType.interpFn)).interp (st.toQ, inp.toQ)
    let nxt := WfeState.ofQ res.1
    let out := WfeOut.ofQ res.2
    out.wakeEvent = 1#1 ∧ nxt.sleepQ = 0#1 ∧ nxt.clkEnQ = 1#1 ∧
    nxt.wakeCause.extractLsb' 0 1 = 1#1 := by
  rcases st with ⟨sq, ce, wte, wt, wpm, s1, s2, up, wc⟩
  rcases inp with ⟨rn, en, ch, fi, wd, cc, ui, cw, sr, wti, wmi, wti32, wtw, clr⟩
  dsimp only at hRst hEna hNotHalt hTmrEn hMatch ⊢
  subst hRst; subst hEna; subst hNotHalt; subst hTmrEn; subst hMatch
  let actRun : BitVec 1 := (1#1 &&& 1#1) &&& BitVec.ofBool ((0#1 : BitVec 1) == 0#1)
  let tw : BitVec 1 := 1#1 &&& BitVec.ofBool (cc == cc)
  let pw : BitVec 1 := BitVec.ofBool (BitVec.ofBool (((s2 ^^^ up) &&& wpm) == 0#8) == 0#1)
  have hTw : tw = 1#1 := by
    change 1#1 &&& BitVec.ofBool (cc == cc) = 1#1
    rw [bv32_eq_self]; decide
  have hAny : (tw ||| (pw ||| (wd ||| fi))) = 1#1 := by
    rw [hTw]; exact bv1_any_timer pw wd fi
  have hBit : (((fi ++ wd) ++ pw) ++ tw : BitVec 4).extractLsb' 0 1 = 1#1 := by
    rw [hTw]; exact bv4_bit0_timer fi wd pw
  have ⟨h1, h2⟩ := bv1_wfe_wake_core actRun tw pw wd fi sr sq bv1_active_run_one hAny
  have h4 := bv4_wfe_wake_cause_bit 0 actRun tw pw wd fi clr wc bv1_active_run_one hAny
    hBit (by decide)
  refine ⟨h1, h2, ?_, h4⟩
  exact (congrArg (fun x => BitVec.ofBool (x == 0#1)) h2).trans
    (show BitVec.ofBool ((0#1 : BitVec 1) == 0#1) = 1#1 by decide)

/-- Synchronized pin edge on any unmasked `ui_in[7:0]` bit (including `ui_in[4]` UART RX start
bit) wakes the SoC, clears `sleepQ`, sets `clkEnQ = 1#1`, and records `wakeCause[1] = 1#1`. -/
theorem wfe_pin_wakes (st : WfeState) (inp : WfeIn)
    (hRst : inp.rstN = 1#1) (hEna : inp.ena = 1#1) (hNotHalt : inp.coreHalted = 0#1)
    (hPin : ((st.uiSync2 ^^^ st.uiPrev) &&& st.wakePinMask) ≠ 0#8) :
    let res := (qWfeCtrl (var := QType.interp) (fn := QType.interpFn)).interp (st.toQ, inp.toQ)
    let nxt := WfeState.ofQ res.1
    let out := WfeOut.ofQ res.2
    out.wakeEvent = 1#1 ∧ nxt.sleepQ = 0#1 ∧ nxt.clkEnQ = 1#1 ∧
    nxt.wakeCause.extractLsb' 1 1 = 1#1 := by
  rcases st with ⟨sq, ce, wte, wt, wpm, s1, s2, up, wc⟩
  rcases inp with ⟨rn, en, ch, fi, wd, cc, ui, cw, sr, wti, wmi, wti32, wtw, clr⟩
  dsimp only at hRst hEna hNotHalt hPin ⊢
  subst hRst; subst hEna; subst hNotHalt
  let actRun : BitVec 1 := (1#1 &&& 1#1) &&& BitVec.ofBool ((0#1 : BitVec 1) == 0#1)
  let tw : BitVec 1 := wte &&& BitVec.ofBool (cc == wt)
  let pw : BitVec 1 := BitVec.ofBool (BitVec.ofBool (((s2 ^^^ up) &&& wpm) == 0#8) == 0#1)
  have hPw : pw = 1#1 := by
    change BitVec.ofBool (BitVec.ofBool (((s2 ^^^ up) &&& wpm) == 0#8) == 0#1) = 1#1
    rw [bv8_eq_zero_false hPin]; decide
  have hAny : (tw ||| (pw ||| (wd ||| fi))) = 1#1 := by
    rw [hPw]; exact bv1_any_pin tw wd fi
  have hBit : (((fi ++ wd) ++ pw) ++ tw : BitVec 4).extractLsb' 1 1 = 1#1 := by
    rw [hPw]; exact bv4_bit1_pin fi wd tw
  have ⟨h1, h2⟩ := bv1_wfe_wake_core actRun tw pw wd fi sr sq bv1_active_run_one hAny
  have h4 := bv4_wfe_wake_cause_bit 1 actRun tw pw wd fi clr wc bv1_active_run_one hAny
    hBit (by decide)
  refine ⟨h1, h2, ?_, h4⟩
  exact (congrArg (fun x => BitVec.ofBool (x == 0#1)) h2).trans
    (show BitVec.ofBool ((0#1 : BitVec 1) == 0#1) = 1#1 by decide)

/-- Hardware fault assertion (`faultIn = 1#1`) immediately wakes the SoC, clears `sleepQ`, sets
`clkEnQ = 1#1`, and records `wakeCause[3] = 1#1`. -/
theorem wfe_fault_wakes (st : WfeState) (inp : WfeIn)
    (hRst : inp.rstN = 1#1) (hEna : inp.ena = 1#1) (hNotHalt : inp.coreHalted = 0#1)
    (hFlt : inp.faultIn = 1#1) :
    let res := (qWfeCtrl (var := QType.interp) (fn := QType.interpFn)).interp (st.toQ, inp.toQ)
    let nxt := WfeState.ofQ res.1
    let out := WfeOut.ofQ res.2
    out.wakeEvent = 1#1 ∧ nxt.sleepQ = 0#1 ∧ nxt.clkEnQ = 1#1 ∧
    nxt.wakeCause.extractLsb' 3 1 = 1#1 := by
  rcases st with ⟨sq, ce, wte, wt, wpm, s1, s2, up, wc⟩
  rcases inp with ⟨rn, en, ch, fi, wd, cc, ui, cw, sr, wti, wmi, wti32, wtw, clr⟩
  dsimp only at hRst hEna hNotHalt hFlt ⊢
  subst hRst; subst hEna; subst hNotHalt; subst hFlt
  let actRun : BitVec 1 := (1#1 &&& 1#1) &&& BitVec.ofBool ((0#1 : BitVec 1) == 0#1)
  let tw : BitVec 1 := wte &&& BitVec.ofBool (cc == wt)
  let pw : BitVec 1 := BitVec.ofBool (BitVec.ofBool (((s2 ^^^ up) &&& wpm) == 0#8) == 0#1)
  have hAny : (tw ||| (pw ||| (wd ||| 1#1))) = 1#1 := bv1_any_fault tw pw wd
  have hBit : (((1#1 ++ wd) ++ pw) ++ tw : BitVec 4).extractLsb' 3 1 = 1#1 :=
    bv4_bit3_fault wd pw tw
  have ⟨h1, h2⟩ := bv1_wfe_wake_core actRun tw pw wd 1#1 sr sq bv1_active_run_one hAny
  have h4 := bv4_wfe_wake_cause_bit 3 actRun tw pw wd 1#1 clr wc bv1_active_run_one hAny
    hBit (by decide)
  refine ⟨h1, h2, ?_, h4⟩
  exact (congrArg (fun x => BitVec.ofBool (x == 0#1)) h2).trans
    (show BitVec.ofBool ((0#1 : BitVec 1) == 0#1) = 1#1 by decide)

/-- Watchdog trip (`wdtTripped = 1#1`) wakes the SoC, clears `sleepQ`, sets `clkEnQ = 1#1`, and
records `wakeCause[2] = 1#1`. -/
theorem wfe_wdt_wakes (st : WfeState) (inp : WfeIn)
    (hRst : inp.rstN = 1#1) (hEna : inp.ena = 1#1) (hNotHalt : inp.coreHalted = 0#1)
    (hWdt : inp.wdtTripped = 1#1) :
    let res := (qWfeCtrl (var := QType.interp) (fn := QType.interpFn)).interp (st.toQ, inp.toQ)
    let nxt := WfeState.ofQ res.1
    let out := WfeOut.ofQ res.2
    out.wakeEvent = 1#1 ∧ nxt.sleepQ = 0#1 ∧ nxt.clkEnQ = 1#1 ∧
    nxt.wakeCause.extractLsb' 2 1 = 1#1 := by
  rcases st with ⟨sq, ce, wte, wt, wpm, s1, s2, up, wc⟩
  rcases inp with ⟨rn, en, ch, fi, wd, cc, ui, cw, sr, wti, wmi, wti32, wtw, clr⟩
  dsimp only at hRst hEna hNotHalt hWdt ⊢
  subst hRst; subst hEna; subst hNotHalt; subst hWdt
  let actRun : BitVec 1 := (1#1 &&& 1#1) &&& BitVec.ofBool ((0#1 : BitVec 1) == 0#1)
  let tw : BitVec 1 := wte &&& BitVec.ofBool (cc == wt)
  let pw : BitVec 1 := BitVec.ofBool (BitVec.ofBool (((s2 ^^^ up) &&& wpm) == 0#8) == 0#1)
  have hAny : (tw ||| (pw ||| (1#1 ||| fi))) = 1#1 := bv1_any_wdt tw pw fi
  have hBit : (((fi ++ 1#1) ++ pw) ++ tw : BitVec 4).extractLsb' 2 1 = 1#1 :=
    bv4_bit2_wdt fi pw tw
  have ⟨h1, h2⟩ := bv1_wfe_wake_core actRun tw pw 1#1 fi sr sq bv1_active_run_one hAny
  have h4 := bv4_wfe_wake_cause_bit 2 actRun tw pw 1#1 fi clr wc bv1_active_run_one hAny
    hBit (by decide)
  refine ⟨h1, h2, ?_, h4⟩
  exact (congrArg (fun x => BitVec.ofBool (x == 0#1)) h2).trans
    (show BitVec.ofBool ((0#1 : BitVec 1) == 0#1) = 1#1 by decide)

/-- When `sleepReq = 1#1` and no wake source is active, the controller enters WFE sleep
(`nxt.sleepQ = 1#1`) and gates the main ICG clock (`nxt.clkEnQ = 0#1`). -/
theorem wfe_sleep_req_gates_clk (st : WfeState) (inp : WfeIn)
    (hRst : inp.rstN = 1#1) (hEna : inp.ena = 1#1) (hNotHalt : inp.coreHalted = 0#1)
    (hSleep : inp.sleepReq = 1#1)
    (hNoTmr : st.wakeTimerEn = 0#1 ∨ inp.cycleCnt ≠ st.wakeTarget)
    (hNoPin : ((st.uiSync2 ^^^ st.uiPrev) &&& st.wakePinMask) = 0#8)
    (hNoWdt : inp.wdtTripped = 0#1) (hNoFlt : inp.faultIn = 0#1) :
    let res := (qWfeCtrl (var := QType.interp) (fn := QType.interpFn)).interp (st.toQ, inp.toQ)
    let nxt := WfeState.ofQ res.1
    let out := WfeOut.ofQ res.2
    out.wakeEvent = 0#1 ∧ nxt.sleepQ = 1#1 ∧ nxt.clkEnQ = 0#1 := by
  rcases st with ⟨sq, ce, wte, wt, wpm, s1, s2, up, wc⟩
  rcases inp with ⟨rn, en, ch, fi, wd, cc, ui, cw, sr, wti, wmi, wti32, wtw, clr⟩
  dsimp only at hRst hEna hNotHalt hSleep hNoTmr hNoPin hNoWdt hNoFlt ⊢
  subst hRst; subst hEna; subst hNotHalt; subst hSleep; subst hNoWdt; subst hNoFlt
  let actRun : BitVec 1 := (1#1 &&& 1#1) &&& BitVec.ofBool ((0#1 : BitVec 1) == 0#1)
  let tw : BitVec 1 := wte &&& BitVec.ofBool (cc == wt)
  let pw : BitVec 1 := BitVec.ofBool (BitVec.ofBool (((s2 ^^^ up) &&& wpm) == 0#8) == 0#1)
  have hTw : tw = 0#1 := bv1_timer_wake_false wte cc wt hNoTmr
  have hPw : pw = 0#1 := by
    change BitVec.ofBool (BitVec.ofBool (((s2 ^^^ up) &&& wpm) == 0#8) == 0#1) = 0#1
    rw [hNoPin]; decide
  have ⟨h1, h2⟩ := bv1_wfe_sleep_core actRun tw pw sq bv1_active_run_one hTw hPw
  refine ⟨h1, h2, ?_⟩
  exact (congrArg (fun x => BitVec.ofBool (x == 0#1)) h2).trans
    (show BitVec.ofBool ((1#1 : BitVec 1) == 0#1) = 0#1 by decide)

/-! ## 5. Zero Constant-Folded FFs Witness (`wfe_no_const_ffs`) -/

/-- Canonical reset state of `WfeState`: `clkEnQ = 1#1`, all other `70` FFs = `0`. -/
def wfeResetState : WfeState where
  sleepQ      := 0#1
  clkEnQ      := 1#1
  wakeTimerEn := 0#1
  wakeTarget  := 0#32
  wakePinMask := 0#8
  uiSync1     := 0#8
  uiSync2     := 0#8
  uiPrev      := 0#8
  wakeCause   := 0#4

/-- All-inverted complement of `wfeResetState` (`clkEnQ = 0#1`, all other `70` FFs = all-`1`). -/
def wfeAllOnesExceptClkEn : WfeState where
  sleepQ      := 1#1
  clkEnQ      := 0#1
  wakeTimerEn := 1#1
  wakeTarget  := 0xFFFFFFFF#32
  wakePinMask := 0xFF#8
  uiSync1     := 0xFF#8
  uiSync2     := 0xFF#8
  uiPrev      := 0xFF#8
  wakeCause   := 0xF#4

/-- Single concrete transition helper for `qWfeCtrl`. -/
def wfeStep (st : WfeState) (inp : WfeIn) : WfeState × WfeOut :=
  let res := (qWfeCtrl (var := QType.interp) (fn := QType.interpFn)).interp (st.toQ, inp.toQ)
  (WfeState.ofQ res.1, WfeOut.ofQ res.2)

/-- **Zero constant-folded FFs:** Every single one of the `71` flip-flops in `WfeState` toggles
between `0` and `1` along concrete valid transitions starting from `wfeResetState`, so Yosys
`opt_dff` cannot constant-fold a single bit (preserving exact `1`-to-`1` FF bijection for
`SiliconMiterBridge`). -/
theorem wfe_no_const_ffs :
    let inpRst : WfeIn :=
      { rstN := 0#1, ena := 1#1, coreHalted := 0#1, faultIn := 0#1, wdtTripped := 0#1
      , cycleCnt := 0#32, uiIn := 0#8, cfgWe := 0#1, sleepReq := 0#1, wakeTimerEnIn := 0#1
      , wakePinMaskIn := 0#8, wakeTargetIn := 0#32, wakeTargetWe := 0#1, clearCause := 0#1 }
    let inpCfg : WfeIn :=
      { rstN := 1#1, ena := 1#1, coreHalted := 0#1, faultIn := 0#1, wdtTripped := 0#1
      , cycleCnt := 1#32, uiIn := 0xFF#8, cfgWe := 1#1, sleepReq := 1#1, wakeTimerEnIn := 1#1
      , wakePinMaskIn := 0xFF#8, wakeTargetIn := 0xFFFFFFFF#32, wakeTargetWe := 1#1
      , clearCause := 0#1 }
    let inpSync2 : WfeIn :=
      { inpCfg with cfgWe := 0#1, wakeTargetWe := 0#1, sleepReq := 0#1 }
    let inpWakeAll : WfeIn :=
      { rstN := 1#1, ena := 1#1, coreHalted := 0#1, faultIn := 1#1, wdtTripped := 1#1
      , cycleCnt := 0xFFFFFFFF#32, uiIn := 0xFF#8, cfgWe := 0#1, sleepReq := 0#1
      , wakeTimerEnIn := 0#1, wakePinMaskIn := 0#8, wakeTargetIn := 0#32, wakeTargetWe := 0#1
      , clearCause := 0#1 }
    let s0 := (wfeStep wfeAllOnesExceptClkEn inpRst).1
    let s1 := (wfeStep s0 inpCfg).1
    let s2 := (wfeStep s1 inpSync2).1
    let s3 := (wfeStep s2 inpWakeAll).1
    s0.sleepQ = 0#1 ∧ s0.clkEnQ = 1#1 ∧ s0.wakeTimerEn = 0#1 ∧ s0.wakeTarget = 0#32 ∧
    s0.wakePinMask = 0#8 ∧ s0.uiSync1 = 0#8 ∧ s0.uiSync2 = 0#8 ∧ s0.uiPrev = 0#8 ∧
    s0.wakeCause = 0#4 ∧
    s1.sleepQ = 1#1 ∧ s1.clkEnQ = 0#1 ∧ s1.wakeTimerEn = 1#1 ∧
    s1.wakeTarget = 0xFFFFFFFF#32 ∧ s1.wakePinMask = 0xFF#8 ∧ s1.uiSync1 = 0xFF#8 ∧
    s2.uiSync2 = 0xFF#8 ∧ s3.uiPrev = 0xFF#8 ∧ s3.wakeCause = 0xF#4 := by
  decide

/-! ## 6. Direct Zero-Gap ICG Soundness Bridge (`ClockTraceProofs`) -/

/-- **ICG-to-Quartz Stutter Equivalence (`wfe_icg_stutter_equiv`):**
For any state `st : WfeState`, input `inp : WfeIn`, two-frame root clock waveform
`(prevClk, currClk)`, and gated register bank transition `(curGated, nextGated)`:
driving a `.posedge` ICG cell (`sg13g2_lgcp_1`, `sg13g2_slgcp_1`, or
`gf180mcu_fd_sc_mcu7t5v0__icgtp_2`) with `clkEn = (out.clkEn == 1#1)` via `evalIcgOutput .posedge`
yields a rising edge on `gclk` iff `clk` has a rising edge AND `clkEn = true`; consequently, on
every rising edge of root `clk`, the physical gated-clock DFF update equals the single-clock
Quartz stutter `if clkEn then nextGated else curGated` identically! -/
theorem wfe_icg_stutter_equiv {α : Type}
    (st : WfeState) (inp : WfeIn) (prevClk currClk : Bool) (curGated nextGated : α) :
    let res := (qWfeCtrl (var := QType.interp) (fn := QType.interpFn)).interp (st.toQ, inp.toQ)
    let out := WfeOut.ofQ res.2
    let clkEn : Bool := out.clkEn == 1#1
    let gclkPrev := evalIcgOutput .posedge prevClk clkEn
    let gclkCurr := evalIcgOutput .posedge currClk clkEn
    evalClockEdge .posedge gclkPrev gclkCurr =
      (evalClockEdge .posedge prevClk currClk && clkEn) ∧
    (evalClockEdge .posedge prevClk currClk = true →
      (if evalClockEdge .posedge gclkPrev gclkCurr then nextGated else curGated) =
        (if clkEn then nextGated else curGated)) := by
  dsimp only
  have hEdge :
      evalClockEdge .posedge
        (evalIcgOutput .posedge prevClk ((WfeOut.ofQ ((qWfeCtrl (var := QType.interp)
          (fn := QType.interpFn)).interp (st.toQ, inp.toQ)).2).clkEn == 1#1))
        (evalIcgOutput .posedge currClk ((WfeOut.ofQ ((qWfeCtrl (var := QType.interp)
          (fn := QType.interpFn)).interp (st.toQ, inp.toQ)).2).clkEn == 1#1)) =
      (evalClockEdge .posedge prevClk currClk &&
        ((WfeOut.ofQ ((qWfeCtrl (var := QType.interp)
          (fn := QType.interpFn)).interp (st.toQ, inp.toQ)).2).clkEn == 1#1)) :=
    evalClockEdge_icgOutput .posedge .posedge prevClk currClk _
  refine ⟨hEdge, fun hRise => ?_⟩
  rw [hEdge, hRise, Bool.true_and]

/-- **Gate-Level `ClockNetActive` Soundness for a PDK `.posedge` ICG Cell:**
For any structural netlist driver map `drvMap` where `gclkNb` is driven by a `.posedge` ICG cell
with active-high enable `enSrc` (tied to `clkEn`) and scan-enable either absent (`sg13g2_lgcp_1`)
or tied low (`1'b0`, `sg13g2_slgcp_1` / `gf180mcu_fd_sc_mcu7t5v0__icgtp_2`), whenever
`(envPrev, envCurr)` respects the clock tree (`EnvRespectsClockTree`), the un-folded gate-level
`ClockNetActive` activation on `gclkNb` equals `evalClockEdge .posedge` on `clkNb` conjoined
with `clkEn`! -/
theorem wfe_icg_clockNet_sound
    (drvMap : Std.HashMap NetBit TraceDriver)
    (envPrev envCurr : NetBit → Bool)
    (hTree : EnvRespectsClockTree drvMap envPrev envCurr)
    (clkNb gclkNb : NetBit) (instName : String) (enSrc : Signal)
    (teSrc? : Option Signal) (hTeOff : teSrc? = none ∨ teSrc? = some (.const false))
    (hClkRoot : drvMap.get? clkNb = none)
    (hIcg : drvMap.get? gclkNb =
      some (.icg instName (.net clkNb) enSrc .high teSrc? .posedge)) :
    let clkEn := evalSignal envCurr enSrc
    evalClockEdge .posedge (envPrev gclkNb) (envCurr gclkNb) =
      (evalClockEdge .posedge (envPrev clkNb) (envCurr clkNb) && clkEn) := by
  have hGate : evalIcgGate envCurr enSrc .high teSrc? = evalSignal envCurr enSrc := by
    rcases hTeOff with rfl | rfl <;>
      simp [evalIcgGate_eq, ActivePol.isActive, evalSignal]
  have hClkAct :
      ClockNetActive drvMap
        (fun s p => evalClockEdge p (evalSignal envPrev s) (evalSignal envCurr s))
        envCurr (.net clkNb) .posedge
        (evalClockEdge .posedge (envPrev clkNb) (envCurr clkNb)) :=
    ClockNetActive.root clkNb .posedge hClkRoot
  have hGclkAct :
      ClockNetActive drvMap
        (fun s p => evalClockEdge p (evalSignal envPrev s) (evalSignal envCurr s))
        envCurr (.net gclkNb) .posedge
        (evalClockEdge .posedge (envPrev clkNb) (envCurr clkNb) &&
          evalIcgGate envCurr enSrc .high teSrc?) :=
    ClockNetActive.icg gclkNb instName (.net clkNb) enSrc .high teSrc? .posedge .posedge
      _ hIcg hClkAct
  have hEq := ClockNetActive.eq_evalClockEdge hTree hGclkAct
  simp only [evalSignal, hGate] at hEq
  exact hEq.symm

/-- Corollary: during active-low reset (`rstN = 0#1`), every rising edge of `clk` produces a
rising edge on `gclk`, unconditionally delivering synchronous reset to the gated bank. -/
theorem wfe_rst_clocks_gated_bank {α : Type}
    (st : WfeState) (inp : WfeIn) (hRst : inp.rstN = 0#1) (curGated nextGated : α) :
    let res := (qWfeCtrl (var := QType.interp) (fn := QType.interpFn)).interp (st.toQ, inp.toQ)
    let out := WfeOut.ofQ res.2
    let clkEn : Bool := out.clkEn == 1#1
    let gclkPrev := evalIcgOutput .posedge false clkEn
    let gclkCurr := evalIcgOutput .posedge true clkEn
    evalClockEdge .posedge gclkPrev gclkCurr = true ∧
    (if evalClockEdge .posedge gclkPrev gclkCurr then nextGated else curGated) = nextGated := by
  dsimp only
  have hClkEn : (WfeOut.ofQ ((qWfeCtrl (var := QType.interp)
      (fn := QType.interpFn)).interp (st.toQ, inp.toQ)).2).clkEn = 1#1 :=
    (wfe_rst_forces_clkEn st inp hRst).1
  rw [hClkEn]
  simp [evalClockEdge_icgOutput, evalClockEdge_posedge]

/-- Corollary: whenever `clkEnQ = 0#1` and `rstN = 1#1`, `gclk` has zero rising edges across ALL
`(prevClk, currClk)` transitions, holding the entire gated bank at `curGated` with 0% clock
toggling. -/
theorem wfe_gated_stutters_when_clkEn_zero {α : Type}
    (st : WfeState) (inp : WfeIn) (hRst : inp.rstN = 1#1) (hGate : st.clkEnQ = 0#1)
    (prevClk currClk : Bool) (curGated nextGated : α) :
    let res := (qWfeCtrl (var := QType.interp) (fn := QType.interpFn)).interp (st.toQ, inp.toQ)
    let out := WfeOut.ofQ res.2
    let clkEn : Bool := out.clkEn == 1#1
    let gclkPrev := evalIcgOutput .posedge prevClk clkEn
    let gclkCurr := evalIcgOutput .posedge currClk clkEn
    out.clkEn = 0#1 ∧
    evalClockEdge .posedge gclkPrev gclkCurr = false ∧
    (if evalClockEdge .posedge gclkPrev gclkCurr then nextGated else curGated) = curGated := by
  rcases st with ⟨sq, ce, wte, wt, wpm, s1, s2, up, wc⟩
  rcases inp with ⟨rn, en, ch, fi, wd, cc, ui, cw, sr, wti, wmi, wti32, wtw, clr⟩
  dsimp only at hRst hGate ⊢
  subst hRst; subst hGate
  have hOut :
      (WfeOut.ofQ ((qWfeCtrl (var := QType.interp) (fn := QType.interpFn)).interp
        (({ sleepQ := sq, clkEnQ := 0#1, wakeTimerEn := wte, wakeTarget := wt
          , wakePinMask := wpm, uiSync1 := s1, uiSync2 := s2, uiPrev := up
          , wakeCause := wc } : WfeState).toQ,
         ({ rstN := 1#1, ena := en, coreHalted := ch, faultIn := fi, wdtTripped := wd
          , cycleCnt := cc, uiIn := ui, cfgWe := cw, sleepReq := sr, wakeTimerEnIn := wti
          , wakePinMaskIn := wmi, wakeTargetIn := wti32, wakeTargetWe := wtw
          , clearCause := clr } : WfeIn).toQ)).2).clkEn = 0#1 :=
    bv1_zero_or_zero
  refine ⟨hOut, ?_, ?_⟩
  · rw [hOut]
    simp [evalClockEdge_icgOutput]
  · rw [hOut]
    simp [evalClockEdge_icgOutput]

#assert_std3 wfe_layout
#assert_std3 qWfeCtrl_wf
#assert_std3 qWfeCtrlMod_wf
#assert_std3 wfe_rst_forces_clkEn
#assert_std3 wfe_dis_gates_clk
#assert_std3 wfe_halt_gates_clk
#assert_std3 wfe_timer_wakes
#assert_std3 wfe_pin_wakes
#assert_std3 wfe_fault_wakes
#assert_std3 wfe_wdt_wakes
#assert_std3 wfe_sleep_req_gates_clk
#assert_std3 wfe_no_const_ffs
#assert_std3 wfe_icg_stutter_equiv
#assert_std3 wfe_icg_clockNet_sound
#assert_std3 wfe_rst_clocks_gated_bank
#assert_std3 wfe_gated_stutters_when_clkEn_zero

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Wfe
