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
# `TV0Bio-Harvard` Always-On WFE + Recurring `deadlinewait` Wake Controller
(`LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.WfePatAon`)

Pure Tier-0 (`<= std3`, `0` `sorry`, `0` warnings, `#assert_std3` on every public theorem)
Always-On Wait-For-Event (`WFE`) + unified recurring `24b/20b` `deadlinewait` + centralized
2-FF `ui_in[7:0]` + inverted `uio_in[7:0]` synchronizers & wake controller (**`103` Pure-FFs**,
zero padding, zero latches, zero dead FFs):
1. **Glitch-free registered ICG enable (`clkEnQ`) + reset-sync & WDT override (`out.clkEn`):**
   `out.clkEn = rstDone && (st.clkEnQ || inp.wdtTripped)` drives `u_icg_main` (`0` during cold
   `rst_n = 0` and the 3-cycle `rstSync` release window; gated FFs reset asynchronously via
   `negedge rst_n`, while `wdtTripped = 1` forces `1` so WDT warm reset clocks the gated bank).
2. **Unified recurring `deadlinewait`:** Single shared 24-bit adder computes both auto-rearm
   `wakeTarget + zext(24, deadlinePeriod)` on deadline hit and wrap-safe `deadlineMissed` on
   late arrival, with `0` drift.
3. **Zero-lost-wakeup priority:** Timer/deadline, pin edge (`(uiSync2 ^^^ uiPrev) &&& wakePinMask`),
   WDT trip, and hardware fault unconditionally beat `sleepReq` on the same cycle.
4. **Sticky fail-closed HALT & tile-deselect gating:** Both `ena = 0` and `coreHalted = 1`
   unconditionally gate `clkEnQ <= 0` on the next cycle.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.WfePatAon

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Cec.Netlist

public section

/-! ## 1. Hardware Struct Schemas (`quartz_struct!`, Zero Padding) -/

-- Always-On WFE + recurring deadlinewait + 2-FF AON 8b `uioLow` input bundle (`114` bits;
-- Pass 5D `D1`: `edgeSrcUio` reuses `uiPrev[7:0]` for `uio_in` edge wake w/ `+0` AON FFs!).
quartz_struct! WfePatIn where
  rstN            : BitVec 1
  ena             : BitVec 1
  coreHalted      : BitVec 1
  faultIn         : BitVec 1
  wdtTripped      : BitVec 1
  cycleCnt        : BitVec 24
  uiIn            : BitVec 8
  uioIn           : BitVec 8
  uioWakeMask     : BitVec 8
  uioWakeEn       : BitVec 1
  edgeSrcUio      : BitVec 1
  cfgWe           : BitVec 1
  sleepReq        : BitVec 1
  wakeTimerEnIn   : BitVec 1
  wakePinMaskIn   : BitVec 8
  wakeTargetIn    : BitVec 24
  wakeTargetWe    : BitVec 1
  deadlinePerIn   : BitVec 20
  deadlineWaitReq : BitVec 1
  clearCause      : BitVec 1
  clrFaultCause   : BitVec 1

-- Always-On WFE + recurring deadlinewait + 3-FF reset sync + 2-FF AON `uioLow[7:0]` (`103` FFs).
-- `uioLowSync1/2` store `~uio_in` so async `RESET_B=0` clears to `0x00` (all pins HIGH/idle)!
-- `wakeCause`: `[0]=timer/deadline`, `[1]=pinEdge/uioLow`, `[2]=wdt`, `[3]=fault`.
quartz_struct! WfePatState where
  rstSync        : BitVec 3
  sleepQ         : BitVec 1
  clkEnQ         : BitVec 1
  wakeTimerEn    : BitVec 1
  wakeTarget     : BitVec 24
  deadlinePeriod : BitVec 20
  deadlineMissed : BitVec 1
  wakePinMask    : BitVec 8
  uiSync1        : BitVec 8
  uiSync2        : BitVec 8
  uiPrev         : BitVec 8
  uioLowSync1    : BitVec 8
  uioLowSync2    : BitVec 8
  wakeCause      : BitVec 4

-- Always-On WFE + recurring deadlinewait output bundle (`18` bits, zero padding).
quartz_struct! WfePatOut where
  clkEn          : BitVec 1
  rstDone        : BitVec 1
  sleeping       : BitVec 1
  wakeEvent      : BitVec 1
  wakeCause      : BitVec 4
  uiSync2        : BitVec 8
  deadlineHit    : BitVec 1
  deadlineMissed : BitVec 1

end

@[expose] public section

/-! ## 2. Synthesizable Always-On WFE + Recurring `deadlinewait` Controller (`qWfePatAon`) -/

/-- Synthesizable always-on WFE + 3-FF async-assert/sync-deassert reset synchronizer + recurring
`24b/20b` `deadlinewait` + pin-edge/WDT/fault/8b-`uioLow` wake controller (`103` FFs, `QFns`). -/
def qWfePatAon {var fn} :
    QFns var fn (.pair WfePatState.qtype WfePatIn.qtype)
      (.pair WfePatState.qtype WfePatOut.qtype) :=
  (quartz|
    fn wfe_pat_aon_step (arg) :=
      let (st, inp) := arg
      -- 0. 3-FF async-assert, sync-deassert reset synchronizer
      --    (`rstSync`: 000 -> 001 -> 011 -> 111)
      let rstDone   := st.rstSync[2]
      let syncRstN  := inp.rstN && rstDone
      let run       := syncRstN && inp.ena
      let activeRun := run && (!inp.coreHalted)
      -- 1. Unified recurring deadlinewait & standard wake sources
      let deadlineHit := st.wakeTimerEn && (inp.cycleCnt == st.wakeTarget)
      let timerWake := deadlineHit
      let edgeCur := if inp.edgeSrcUio then (~~~st.uioLowSync2) else st.uiSync2
      let pinEdge := edgeCur ^^^ st.uiPrev
      let uioWake := inp.uioWakeEn && ((st.uioLowSync2 &&& inp.uioWakeMask) != 0#8)
      let pinWake := ((pinEdge &&& st.wakePinMask) != 0#8) || uioWake
      let wdtWake := inp.wdtTripped
      let faultWake := inp.faultIn
      let anyWake := timerWake || pinWake || wdtWake || faultWake
      let warmClr := (!syncRstN) || inp.wdtTripped
      let pendingCause := (st.wakeCause != 0#4) && (!inp.clearCause)
      let blockSleep := anyWake || pendingCause
      let wakeCauseBits : QType.bits 4 :=
        (((faultWake ++ wdtWake) ++ pinWake) ++ timerWake)
      -- 2. Glitch-free registered ICG enable: strictly 0 until 3-FF `rstSync` settles,
      --    and forced 1 on `wdtTripped` so WDT warm reset always clocks & unhalts gated FFs!
      let clkEnOut := rstDone && (st.clkEnQ || inp.wdtTripped)
      let sleepingOut := syncRstN && st.sleepQ
      let wakeEventOut := activeRun && anyWake
      let deadlineHitOut := activeRun && deadlineHit
      -- 3. Next-state reset sync, sleep & ICG enable registers (zero-lost-wakeup priority)
      let rstSyncN := if !inp.rstN then 0#3 else (st.rstSync[1:0] ++ 1#1)
      let sleepQN :=
        if !syncRstN then 0#1
        else if blockSleep then 0#1
        else if activeRun && inp.sleepReq then 1#1
        else st.sleepQ
      let clkEnQN :=
        if !syncRstN then 1#1
        else if inp.wdtTripped then 1#1
        else if !inp.ena then 0#1
        else if inp.coreHalted then 0#1
        else !sleepQN
      -- 4. Recurring deadlinewait auto-rearm & wrap-safe miss detection sharing ONE 24-bit adder
      --    with carry-in via LSB doubling (`((a ++ c) + (b ++ c))[24:1] = a + b + zext(24, c)`).
      let dlAddA := if deadlineHit then st.wakeTarget else inp.cycleCnt
      let dlAddB := if deadlineHit then zext(24, st.deadlinePeriod) else (~~~st.wakeTarget)
      let dlCin  := !deadlineHit
      let dlSum25 := (dlAddA ++ dlCin) + (dlAddB ++ dlCin)
      let dlSum  := dlSum25[24:1]
      let doRearm := activeRun && deadlineHit && (st.deadlinePeriod != 0#20)
      let wakeTargetN :=
        if !syncRstN then 0#24
        else if doRearm then dlSum
        else if activeRun && inp.wakeTargetWe then inp.wakeTargetIn
        else st.wakeTarget
      let wakeTimerEnN :=
        if warmClr then 0#1
        else if activeRun && inp.cfgWe then inp.wakeTimerEnIn
        else st.wakeTimerEn
      let deadlinePeriodN :=
        if !syncRstN then 0#20
        else if activeRun && inp.cfgWe then inp.deadlinePerIn
        else st.deadlinePeriod
      let wakePinMaskN :=
        if warmClr then 0#8
        else if activeRun && inp.cfgWe then inp.wakePinMaskIn
        else st.wakePinMask
      let overrunHit := deadlineHit && (!st.sleepQ) && (!inp.sleepReq)
      let lateArr :=
        inp.deadlineWaitReq && st.wakeTimerEn && (inp.cycleCnt != st.wakeTarget) &&
        (dlSum[23] == 0#1)
      let deadlineMissedN :=
        if warmClr then 0#1
        else if activeRun && (overrunHit || lateArr) then 1#1
        else if activeRun && inp.clearCause then 0#1
        else st.deadlineMissed
      -- 5. 2-FF metastability synchronizer + edge-history register on ui_in[7:0]
      --    Runs immediately on raw `rstN` so `uiSync2` is already settled before `rstDone` rises!
      --    Resets UART RX bits `[4,3,1]` HIGH (`0x1A`) to prevent spurious reset-release start
      -- bits.
      let uiSync1N := if !inp.rstN then 0x1A#8 else inp.uiIn
      let uiSync2N := if !inp.rstN then 0x1A#8 else st.uiSync1
      let uiPrevN  := if !inp.rstN then 0x1A#8 else edgeCur
      -- 5b. 2-FF AON inverted synchronizer on `uio_in[7:0]` (`0x00` async reset = all HIGH/idle!)
      let uioLowSync1N := if !inp.rstN then 0#8 else (~~~inp.uioIn)
      let uioLowSync2N := if !inp.rstN then 0#8 else st.uioLowSync1
      -- 6. Sticky wake-cause latch (new wake beats clearCause; cleared cleanly on WDT warm reset;
      --    `clrFaultCause` clears bit `[3]` on CSR `0x7C0` W1C without losing `[2:0]`!)
      let baseCause :=
        if inp.clearCause then 0#4
        else if inp.clrFaultCause then (st.wakeCause &&& 7#4)
        else st.wakeCause
      let wakeCauseN :=
        if warmClr then 0#4
        else if activeRun && anyWake then (baseCause ||| wakeCauseBits)
        else baseCause
      let nxt : WfePatState.qtype :=
        { rstSync := rstSyncN, sleepQ := sleepQN, clkEnQ := clkEnQN, wakeTimerEn := wakeTimerEnN
        , wakeTarget := wakeTargetN, deadlinePeriod := deadlinePeriodN
        , deadlineMissed := deadlineMissedN, wakePinMask := wakePinMaskN
        , uiSync1 := uiSync1N, uiSync2 := uiSync2N, uiPrev := uiPrevN
        , uioLowSync1 := uioLowSync1N, uioLowSync2 := uioLowSync2N
        , wakeCause := wakeCauseN }
      let out : WfePatOut.qtype :=
        { clkEn := clkEnOut, rstDone := rstDone, sleeping := sleepingOut
        , wakeEvent := wakeEventOut, wakeCause := st.wakeCause, uiSync2 := st.uiSync2
        , deadlineHit := deadlineHitOut, deadlineMissed := st.deadlineMissed }
      (nxt, out))

/-- Concrete single-cycle transition wrapper for `qWfePatAon`. -/
def wfePatAonStep (st : WfePatState) (inp : WfePatIn) :
    WfePatState × WfePatOut :=
  let r := (qWfePatAon (var := QType.interp) (fn := QType.interpFn)).interp (st.toQ, inp.toQ)
  (WfePatState.ofQ r.1, WfePatOut.ofQ r.2)

end

public section

/-! ## 3. Layout, Well-Formedness, & Machine-Checked Safety Proofs (`<= std3`) -/

theorem wfePatAon_sizes :
    WfePatIn.qtype.size = 114 ∧ WfePatIn.qtype.hasNoPadding = true ∧
    WfePatState.qtype.size = 103 ∧ WfePatState.qtype.hasNoPadding = true ∧
    WfePatOut.qtype.size = 18 ∧ WfePatOut.qtype.hasNoPadding = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem qWfePatAon_wf :
    QFns.Wf (fun var fn => qWfePatAon (var := var) (fn := fn)) :=
  QFns.wf_of_roundtrip _ (fun _ _ => rfl)

private theorem bv1_zero_and (x : BitVec 1) : (0#1 &&& x) = 0#1 := by revert x; decide

private theorem bv1_clkEn_halt (en x : BitVec 1) :
    (if (BitVec.ofBool (((1#1 : BitVec 1) &&& 1#1) == 0#1) != 0#1) = true then 1#1
     else if ((0#1 : BitVec 1) != 0#1) = true then 1#1
     else if (BitVec.ofBool (en == 0#1) != 0#1) = true then 0#1
     else if ((1#1 : BitVec 1) != 0#1) = true then 0#1
     else x) = 0#1 := by revert en x; decide

private theorem bv1_active_run_one :
    (((1#1 &&& 1#1) &&& 1#1) &&& BitVec.ofBool ((0#1 : BitVec 1) == 0#1)) = 1#1 := by decide

private theorem bv1_any4_timer (pw wd fi : BitVec 1) :
    (1#1 ||| (pw ||| (wd ||| fi))) = 1#1 := by revert pw wd fi; decide

private theorem bv1_wake_core (actRun anyW pend sr sq : BitVec 1)
    (hAct : actRun = 1#1) (hAny : anyW = 1#1) :
    (actRun &&& anyW) = 1#1 ∧
    (if (BitVec.ofBool (((1#1 : BitVec 1) &&& 1#1) == 0#1) != 0#1) = true then 0#1
     else if ((anyW ||| pend) != 0#1) = true then 0#1
     else if ((actRun &&& sr) != 0#1) = true then 1#1 else sq) = 0#1 := by
  revert actRun anyW pend sr sq hAct hAny; decide

private theorem bv4_cause_bit0_timer (actRun anyW pw fi : BitVec 1) (base : BitVec 4)
    (hAct : actRun = 1#1) (hAny : anyW = 1#1) :
    let bits : BitVec 4 :=
      ((((fi ++ 0#1).cast (Nat.add_comm 1 1)) ++ pw).cast (Nat.add_comm 2 1) ++ 1#1).cast
        (Nat.add_comm 3 1)
    ((if ((BitVec.ofBool (((1#1 : BitVec 1) &&& 1#1) == 0#1) ||| 0#1) != 0#1) = true then 0#4
      else if ((actRun &&& anyW) != 0#1) = true then (base ||| bits)
      else base).extractLsb' 0 1) = 1#1 := by
  revert actRun anyW pw fi base hAct hAny; decide

private theorem bv1_do_rearm_one (actRun hit perNz : BitVec 1)
    (hAct : actRun = 1#1) (hHit : hit = 1#1) (hNz : perNz = 1#1) :
    (actRun &&& (hit &&& perNz)) = 1#1 := by
  revert actRun hit perNz hAct hHit hNz; decide

private theorem bv1_not_zero_one : BitVec.ofBool ((0#1 : BitVec 1) == 0#1) = 1#1 := by decide
private theorem bv1_one_and_one : (1#1 &&& 1#1 : BitVec 1) = 1#1 := by decide

/-- **P0-2 Reset-Release Synchronizer Invariant:** while `st.rstSync[2] = 0#1` (during reset and
for 3 full clock cycles after async `rst_n` deassertion), `out.clkEn = 0#1` unconditionally —
preventing any gated FF from seeing a clock edge during asynchronous reset release! -/
theorem wfePatAon_rstSync_gates_clk (st : WfePatState) (inp : WfePatIn)
    (hSync : st.rstSync.extractLsb' 2 1 = 0#1) :
    let (_, out) := wfePatAonStep st inp
    out.clkEn = 0#1 ∧ out.rstDone = 0#1 := by
  rcases st with ⟨rs, sq, ce, wte, wt, dp, dm, wpm, s1, s2, up, us1, us2, wc⟩
  rcases inp with
    ⟨rn, en, ch, fi, wd, cc, ui, uio, uwm, uwe, esu, cw, sr, wti, wmi, wti24, wtw, dpi, dwr,
     clr, cfc⟩
  dsimp only at hSync ⊢
  change (rs.extractLsb' 2 1 &&& (ce ||| wd)) = 0#1 ∧ rs.extractLsb' 2 1 = 0#1
  rw [hSync]
  exact ⟨bv1_zero_and _, rfl⟩

/-- Active-low reset unconditionally clears `rstSync`, clears `sleepQ`, and resets
`clkEnQ = 1#1`. -/
theorem wfePatAon_rst_clears_state (st : WfePatState) (inp : WfePatIn) (hRst : inp.rstN = 0#1) :
    let (nxt, _) := wfePatAonStep st inp
    nxt.rstSync = 0#3 ∧ nxt.sleepQ = 0#1 ∧ nxt.clkEnQ = 1#1 := by
  rcases st with ⟨rs, sq, ce, wte, wt, dp, dm, wpm, s1, s2, up, us1, us2, wc⟩
  rcases inp with
    ⟨rn, en, ch, fi, wd, cc, ui, uio, uwm, uwe, esu, cw, sr, wti, wmi, wti24, wtw, dpi, dwr,
     clr, cfc⟩
  dsimp only at hRst ⊢; subst hRst
  have h0 : (0#1 &&& rs.extractLsb' 2 1) = 0#1 := bv1_zero_and _
  refine ⟨rfl, ?_, ?_⟩
  · change (if (BitVec.ofBool ((0#1 &&& rs.extractLsb' 2 1) == 0#1) != 0#1) = true then 0#1
            else _) = 0#1
    rw [h0]; rfl
  · change (if (BitVec.ofBool ((0#1 &&& rs.extractLsb' 2 1) == 0#1) != 0#1) = true then 1#1
            else _) = 1#1
    rw [h0]; rfl

/-- Tile deselection (`ena = 0#1`, post-reset, no WDT trip) unconditionally gates the main clock on
the next cycle (`nxt.clkEnQ = 0#1`). -/
theorem wfePatAon_dis_gates_clk (st : WfePatState) (inp : WfePatIn)
    (hRst : inp.rstN = 1#1) (hSync : st.rstSync.extractLsb' 2 1 = 1#1)
    (hWdt : inp.wdtTripped = 0#1) (hDis : inp.ena = 0#1) :
    let (nxt, _) := wfePatAonStep st inp
    nxt.clkEnQ = 0#1 := by
  rcases st with ⟨rs, sq, ce, wte, wt, dp, dm, wpm, s1, s2, up, us1, us2, wc⟩
  rcases inp with
    ⟨rn, en, ch, fi, wd, cc, ui, uio, uwm, uwe, esu, cw, sr, wti, wmi, wti24, wtw, dpi, dwr,
     clr, cfc⟩
  dsimp only at hRst hSync hWdt hDis ⊢; subst hRst; subst hWdt; subst hDis
  change (if (BitVec.ofBool ((1#1 &&& rs.extractLsb' 2 1) == 0#1) != 0#1) = true then 1#1
          else if ((0#1 : BitVec 1) != 0#1) = true then 1#1
          else if (BitVec.ofBool ((0#1 : BitVec 1) == 0#1) != 0#1) = true then 0#1
          else _) = 0#1
  rw [hSync]; rfl

/-- Sticky fail-closed HALT (`coreHalted = 1#1`, post-reset, no WDT trip) unconditionally gates
the main clock (`nxt.clkEnQ = 0#1`). -/
theorem wfePatAon_halt_gates_clk (st : WfePatState) (inp : WfePatIn)
    (hRst : inp.rstN = 1#1) (hSync : st.rstSync.extractLsb' 2 1 = 1#1)
    (hWdt : inp.wdtTripped = 0#1) (hHalt : inp.coreHalted = 1#1) :
    let (nxt, _) := wfePatAonStep st inp
    nxt.clkEnQ = 0#1 := by
  rcases st with ⟨rs, sq, ce, wte, wt, dp, dm, wpm, s1, s2, up, us1, us2, wc⟩
  rcases inp with
    ⟨rn, en, ch, fi, wd, cc, ui, uio, uwm, uwe, esu, cw, sr, wti, wmi, wti24, wtw, dpi, dwr,
     clr, cfc⟩
  dsimp only at hRst hSync hWdt hHalt ⊢; subst hRst; subst hWdt; subst hHalt
  change (if (BitVec.ofBool ((1#1 &&& rs.extractLsb' 2 1) == 0#1) != 0#1) = true then 1#1
          else if ((0#1 : BitVec 1) != 0#1) = true then 1#1
          else if (BitVec.ofBool (en == 0#1) != 0#1) = true then 0#1
          else if ((1#1 : BitVec 1) != 0#1) = true then 0#1
          else _) = 0#1
  rw [hSync]; exact bv1_clkEn_halt en _

/-- **WDT Warm-Reset Recovery Guarantee (Review 5 `HIGH-4`):** when `wdtTripped = 1#1` post-reset,
`WfePatAon` forces `out.clkEn = 1#1` and `nxt.clkEnQ = 1#1` even if halted/asleep AND clears
`wakeTimerEn`, `wakePinMask`, and `wakeCause` so post-WDT `WFI` is never permanently blocked! -/
theorem wfePatAon_wdt_forces_clkEn (st : WfePatState) (inp : WfePatIn)
    (hRst : inp.rstN = 1#1) (hSync : st.rstSync.extractLsb' 2 1 = 1#1)
    (hWdt : inp.wdtTripped = 1#1) :
    let (nxt, out) := wfePatAonStep st inp
    out.clkEn = 1#1 ∧ nxt.clkEnQ = 1#1 ∧
    nxt.wakeTimerEn = 0#1 ∧ nxt.wakePinMask = 0#8 ∧ nxt.wakeCause = 0#4 := by
  rcases st with ⟨rs, sq, ce, wte, wt, dp, dm, wpm, s1, s2, up, us1, us2, wc⟩
  rcases inp with
    ⟨rn, en, ch, fi, wd, cc, ui, uio, uwm, uwe, esu, cw, sr, wti, wmi, wti24, wtw, dpi, dwr,
     clr, cfc⟩
  dsimp only at hRst hSync hWdt ⊢; subst hRst; subst hWdt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change (rs.extractLsb' 2 1 &&& (ce ||| 1#1)) = 1#1
    rw [hSync]; revert ce; decide
  · change (if (BitVec.ofBool ((1#1 &&& rs.extractLsb' 2 1) == 0#1) != 0#1) = true then 1#1
            else if ((1#1 : BitVec 1) != 0#1) = true then 1#1 else _) = 1#1
    rw [hSync]; rfl
  · change (if ((BitVec.ofBool ((1#1 &&& rs.extractLsb' 2 1) == 0#1) ||| 1#1) != 0#1) = true
            then 0#1 else _) = 0#1
    rw [hSync]; rfl
  · change (if ((BitVec.ofBool ((1#1 &&& rs.extractLsb' 2 1) == 0#1) ||| 1#1) != 0#1) = true
            then 0#8 else _) = 0#8
    rw [hSync]; rfl
  · change (if ((BitVec.ofBool ((1#1 &&& rs.extractLsb' 2 1) == 0#1) ||| 1#1) != 0#1) = true
            then 0#4 else _) = 0#4
    rw [hSync]; rfl

private theorem bv24_add_cin0 (a b : BitVec 24) :
    (((a ++ 0#1).cast (Nat.add_comm 24 1) +
      (b ++ 0#1).cast (Nat.add_comm 24 1) : BitVec 25).extractLsb' 1 24) = a + b := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt; have hb := b.isLt
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_add, BitVec.toNat_cast, BitVec.toNat_append,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.pow_one]
  have h0 : 0 % 2 = 0 := rfl
  have h1 : ∀ n : Nat, (n * 2 ||| 0) = n * 2 := fun n => Nat.or_zero _
  rw [h0, h1, h1]
  omega

/-- Unified recurring `deadlinewait`: when `wakeTimerEn = 1`, `cycleCnt = wakeTarget`, and
`deadlinePeriod ≠ 0` (post-reset), the controller asserts `deadlineHit` and `wakeEvent`, clears
`sleepQ`, sets `clkEnQ = 1`, latches `wakeCause[0] = 1`, AND atomically rearms
`nxt.wakeTarget = st.wakeTarget + st.deadlinePeriod.setWidth 24`. -/
theorem wfePatAon_timer_wakes_and_rearms (st : WfePatState) (inp : WfePatIn)
    (hRst : inp.rstN = 1#1) (hSync : st.rstSync.extractLsb' 2 1 = 1#1)
    (hEna : inp.ena = 1#1) (hNotHalt : inp.coreHalted = 0#1) (hNoWdt : inp.wdtTripped = 0#1)
    (hTmrEn : st.wakeTimerEn = 1#1) (hMatch : inp.cycleCnt = st.wakeTarget)
    (hPerNz : st.deadlinePeriod ≠ 0#20) :
    let (nxt, out) := wfePatAonStep st inp
    out.deadlineHit = 1#1 ∧ out.wakeEvent = 1#1 ∧ nxt.sleepQ = 0#1 ∧ nxt.clkEnQ = 1#1 ∧
    nxt.wakeCause.extractLsb' 0 1 = 1#1 ∧
    nxt.wakeTarget = st.wakeTarget + st.deadlinePeriod.setWidth 24 := by
  rcases st with ⟨rs, sq, ce, wte, wt, dp, dm, wpm, s1, s2, up, us1, us2, wc⟩
  rcases inp with
    ⟨rn, en, ch, fi, wd, cc, ui, uio, uwm, uwe, esu, cw, sr, wti, wmi, wti24, wtw, dpi, dwr,
     clr, cfc⟩
  dsimp only at hRst hSync hEna hNotHalt hNoWdt hTmrEn hMatch hPerNz ⊢
  subst hRst; subst hEna; subst hNotHalt; subst hNoWdt; subst hTmrEn; subst hMatch
  have hTw : (1#1 &&& BitVec.ofBool (cc == cc)) = 1#1 := by simp
  have hPer1 : BitVec.ofBool (BitVec.ofBool (dp == 0#20) == 0#1) = 1#1 := by
    rw [beq_false_of_ne hPerNz]; decide
  let edgeCur : BitVec 8 := if (esu != 0#1) = true then ~~~us2 else s2
  let pw : BitVec 1 :=
    BitVec.ofBool (BitVec.ofBool (((edgeCur ^^^ up) &&& wpm) == 0#8) == 0#1) |||
    (uwe &&& BitVec.ofBool (BitVec.ofBool ((us2 &&& uwm) == 0#8) == 0#1))
  let pend : BitVec 1 := BitVec.ofBool (BitVec.ofBool (wc == 0#4) == 0#1) &&&
    BitVec.ofBool (clr == 0#1)
  have hAny : ((1#1 &&& BitVec.ofBool (cc == cc)) ||| (pw ||| (0#1 ||| fi))) = 1#1 := by
    rw [hTw]; exact bv1_any4_timer pw 0#1 fi
  have hRearm := bv1_do_rearm_one _ _ _ bv1_active_run_one hTw hPer1
  have ⟨hWe, hSq⟩ := bv1_wake_core _ _ pend sr sq bv1_active_run_one hAny
  let base : BitVec 4 :=
    if (clr != 0#1) = true then 0#4 else if (cfc != 0#1) = true then (wc &&& 7#4) else wc
  have hCause :
      ((if ((BitVec.ofBool (((1#1 : BitVec 1) &&& 1#1) == 0#1) ||| 0#1) != 0#1) = true then 0#4
        else if (((((1#1 &&& 1#1) &&& 1#1) &&& BitVec.ofBool ((0#1 : BitVec 1) == 0#1)) &&&
          ((1#1 &&& BitVec.ofBool (cc == cc)) ||| (pw ||| (0#1 ||| fi)))) != 0#1) = true then
          (base |||
            ((((fi ++ 0#1).cast (Nat.add_comm 1 1)) ++ pw).cast (Nat.add_comm 2 1) ++
              (1#1 &&& BitVec.ofBool (cc == cc))).cast (Nat.add_comm 3 1))
        else base).extractLsb' 0 1) = 1#1 := by
    rw [hTw]
    exact bv4_cause_bit0_timer _ _ pw fi base bv1_active_run_one
      (bv1_any4_timer pw 0#1 fi)
  dsimp only [wfePatAonStep, qWfePatAon, QFns.interp, QEExpr.interp, QExpr.interp,
    QBinop.interp, QUnop.interp, WfePatState.toQ, WfePatIn.toQ, WfePatState.ofQ, WfePatOut.ofQ,
    WfePatState.qtype, WfePatOut.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt]
  simp only [hSync]
  refine ⟨?_, hWe, hSq, ?_, hCause, ?_⟩
  · change ((((1#1 &&& 1#1) &&& 1#1) &&& BitVec.ofBool ((0#1 : BitVec 1) == 0#1)) &&&
      (1#1 &&& BitVec.ofBool (cc == cc))) = 1#1
    rw [bv1_active_run_one, hTw]; exact bv1_one_and_one
  · exact congrArg (fun x : BitVec 1 =>
      if (BitVec.ofBool (((1#1 : BitVec 1) &&& 1#1) == 0#1) != 0#1) = true then 1#1
      else if ((0#1 : BitVec 1) != 0#1) = true then 1#1
      else if (BitVec.ofBool ((1#1 : BitVec 1) == 0#1) != 0#1) = true then 0#1
      else if ((0#1 : BitVec 1) != 0#1) = true then 0#1
      else BitVec.ofBool (x == 0#1)) hSq
  · rw [hRearm, hTw]
    simp (config := { ground := true }) only [↓reduceIte]
    exact bv24_add_cin0 cc (dp.setWidth 24)

/-- **ICG-to-Quartz Stutter Equivalence (`wfePatAon_icg_stutter_equiv`):**
Driving a `.posedge` foundry ICG cell with `clkEn = (out.clkEn == 1#1)` via `evalIcgOutput`
produces a rising edge on `gclk` iff `clk` has a rising edge AND `clkEn = true`. -/
theorem wfePatAon_icg_stutter_equiv {α : Type}
    (st : WfePatState) (inp : WfePatIn) (prevClk currClk : Bool) (curGated nextGated : α) :
    let (_, out) := wfePatAonStep st inp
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
        (evalIcgOutput .posedge prevClk ((wfePatAonStep st inp).2.clkEn == 1#1))
        (evalIcgOutput .posedge currClk ((wfePatAonStep st inp).2.clkEn == 1#1)) =
      (evalClockEdge .posedge prevClk currClk &&
        ((wfePatAonStep st inp).2.clkEn == 1#1)) :=
    evalClockEdge_icgOutput .posedge .posedge prevClk currClk _
  refine ⟨hEdge, fun hRise => ?_⟩
  rw [hEdge, hRise, Bool.true_and]

/-- **Pass-5C + Review 5 `HIGH-2` 2-FF AON `uioLow[7:0]` Deep WFE Wake Theorem (`<= std3`):**
When `uioWakeEn = 1#1` and the 2-FF AON synchronizer has captured any masked active-low `uio` bit
`(st.uioLowSync2 &&& inp.uioWakeMask) ≠ 0#8` (post-reset, enabled, unhalted, no WDT trip),
`qWfePatAon` unconditionally wakes WFE (`sleepQ = 0#1`, `clkEnQ = 1#1`, `wakeEvent = 1#1`) and
latches `wakeCause[1] = 1#1`! -/
theorem wfePatAon_uioLow_wakes_sleep (st : WfePatState) (inp : WfePatIn)
    (hRst : inp.rstN = 1#1) (hSync : st.rstSync.extractLsb' 2 1 = 1#1)
    (hEna : inp.ena = 1#1) (hNotHalt : inp.coreHalted = 0#1) (hNoWdt : inp.wdtTripped = 0#1)
    (hWakeEn : inp.uioWakeEn = 1#1) (hUioLow : (st.uioLowSync2 &&& inp.uioWakeMask) ≠ 0#8) :
    let (nxt, out) := wfePatAonStep st inp
    out.wakeEvent = 1#1 ∧ nxt.sleepQ = 0#1 ∧ nxt.clkEnQ = 1#1 ∧
    nxt.wakeCause.extractLsb' 1 1 = 1#1 := by
  rcases st with ⟨rs, sq, ce, wte, wt, dp, dm, wpm, s1, s2, up, us1, us2, wc⟩
  rcases inp with
    ⟨rn, en, ch, fi, wd, cc, ui, uio, uwm, uwe, esu, cw, sr, wti, wmi, wti24, wtw, dpi, dwr,
     clr, cfc⟩
  dsimp only at hRst hSync hEna hNotHalt hNoWdt hWakeEn hUioLow ⊢
  subst hRst; subst hEna; subst hNotHalt; subst hNoWdt; subst hWakeEn
  have hUioNz : BitVec.ofBool (BitVec.ofBool ((us2 &&& uwm) == 0#8) == 0#1) = 1#1 := by
    rw [beq_false_of_ne hUioLow]; decide
  have hPw : ∀ e : BitVec 1, (e ||| (1#1 &&& 1#1)) = 1#1 := by decide
  have hAny : ∀ t fi : BitVec 1, (t ||| (1#1 ||| (0#1 ||| fi))) = 1#1 := by decide
  have hCause1 : ∀ (t fi : BitVec 1) (base : BitVec 4),
      let bits : BitVec 4 :=
        ((((fi ++ 0#1).cast (Nat.add_comm 1 1)) ++ 1#1).cast (Nat.add_comm 2 1) ++ t).cast
          (Nat.add_comm 3 1)
      ((if ((BitVec.ofBool (((1#1 : BitVec 1) &&& 1#1) == 0#1) ||| 0#1) != 0#1) = true then 0#4
        else if ((1#1 &&& 1#1 : BitVec 1) != 0#1) = true then (base ||| bits)
        else base).extractLsb' 1 1) = 1#1 := by decide
  dsimp only [wfePatAonStep, qWfePatAon, QFns.interp, QEExpr.interp, QExpr.interp,
    QBinop.interp, QUnop.interp, WfePatState.toQ, WfePatIn.toQ, WfePatState.ofQ, WfePatOut.ofQ,
    WfePatState.qtype, WfePatOut.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt]
  simp only [hSync, hUioNz, hPw, hAny, bv1_active_run_one]
  have hW := bv1_wake_core 1#1 1#1
    (BitVec.ofBool (BitVec.ofBool (wc == 0#4) == 0#1) &&& BitVec.ofBool (clr == 0#1))
    sr sq rfl rfl
  refine ⟨hW.1, hW.2, ?_, hCause1 _ fi _⟩
  rw [hW.2]; rfl

#assert_std3 wfePatAon_sizes
#assert_std3 qWfePatAon_wf
#assert_std3 wfePatAon_rstSync_gates_clk
#assert_std3 wfePatAon_rst_clears_state
#assert_std3 wfePatAon_dis_gates_clk
#assert_std3 wfePatAon_halt_gates_clk
#assert_std3 wfePatAon_wdt_forces_clkEn
#assert_std3 wfePatAon_timer_wakes_and_rearms
#assert_std3 wfePatAon_icg_stutter_equiv
#assert_std3 wfePatAon_uioLow_wakes_sleep

/-- **Pass 5D `D1` `edgeSrcUio` Zero-FF `uiPrev[7:0]` Reuse & Compatibility (`<= std3`):**
1. When `edgeSrcUio = 0#1` (reset default, post-reset), `nxt.uiPrev = st.uiSync2` and any masked
   `ui_in` edge `((st.uiSync2 ^^^ st.uiPrev) &&& st.wakePinMask) ≠ 0#8` wakes WFE.
2. When `edgeSrcUio = 1#1` (post-reset), `nxt.uiPrev = ~~~st.uioLowSync2` (2-FF AON `uio_in`) and
   any masked `uio_in` edge `(((~~~st.uioLowSync2) ^^^ st.uiPrev) &&& st.wakePinMask) ≠ 0#8`
   unconditionally wakes WFE (`wakeEvent = 1`, `sleepQ = 0`, `clkEnQ = 1`, `wakeCause[1] = 1`)
   with `+0` AON FFs! -/
theorem wfePatAon_edgeSrcUio_wake_and_compat (st : WfePatState) (inp : WfePatIn)
    (hRst : inp.rstN = 1#1) (hSync : st.rstSync.extractLsb' 2 1 = 1#1)
    (hEna : inp.ena = 1#1) (hNotHalt : inp.coreHalted = 0#1) (hNoWdt : inp.wdtTripped = 0#1) :
    let (nxt, out) := wfePatAonStep st inp
    (inp.edgeSrcUio = 0#1 →
      nxt.uiPrev = st.uiSync2 ∧
      (((st.uiSync2 ^^^ st.uiPrev) &&& st.wakePinMask) ≠ 0#8 →
        out.wakeEvent = 1#1 ∧ nxt.sleepQ = 0#1 ∧ nxt.clkEnQ = 1#1 ∧
        nxt.wakeCause.extractLsb' 1 1 = 1#1)) ∧
    (inp.edgeSrcUio = 1#1 →
      nxt.uiPrev = ~~~st.uioLowSync2 ∧
      ((((~~~st.uioLowSync2) ^^^ st.uiPrev) &&& st.wakePinMask) ≠ 0#8 →
        out.wakeEvent = 1#1 ∧ nxt.sleepQ = 0#1 ∧ nxt.clkEnQ = 1#1 ∧
        nxt.wakeCause.extractLsb' 1 1 = 1#1)) := by
  rcases st with ⟨rs, sq, ce, wte, wt, dp, dm, wpm, s1, s2, up, us1, us2, wc⟩
  rcases inp with
    ⟨rn, en, ch, fi, wd, cc, ui, uio, uwm, uwe, esu, cw, sr, wti, wmi, wti24, wtw, dpi, dwr,
     clr, cfc⟩
  dsimp only at hRst hSync hEna hNotHalt hNoWdt ⊢
  subst hRst; subst hEna; subst hNotHalt; subst hNoWdt
  have h1or : ∀ x : BitVec 1, (1#1 ||| x) = 1#1 := by decide
  have hor1 : ∀ x : BitVec 1, (x ||| 1#1) = 1#1 := by decide
  have hCause1 : ∀ (t fi : BitVec 1) (base : BitVec 4),
      let bits : BitVec 4 :=
        ((((fi ++ 0#1).cast (Nat.add_comm 1 1)) ++ 1#1).cast (Nat.add_comm 2 1) ++ t).cast
          (Nat.add_comm 3 1)
      ((base ||| bits).extractLsb' 1 1) = 1#1 := by decide
  refine ⟨fun h0 => ⟨?_, fun hEdge => ?_⟩, fun h1 => ⟨?_, fun hEdge => ?_⟩⟩
  · subst h0; rfl
  · subst h0
    have hNz : BitVec.ofBool (BitVec.ofBool (((s2 ^^^ up) &&& wpm) == 0#8) == 0#1) = 1#1 := by
      rw [beq_false_of_ne hEdge]; decide
    dsimp only [wfePatAonStep, qWfePatAon, QFns.interp, QEExpr.interp, QExpr.interp,
      QBinop.interp, QUnop.interp, WfePatState.toQ, WfePatIn.toQ, WfePatState.ofQ, WfePatOut.ofQ,
      WfePatState.qtype, WfePatOut.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt]
    simp (config := { ground := true }) only [hSync, ↓reduceIte, hNz, h1or, hor1]
    exact ⟨trivial, trivial, trivial, hCause1 _ fi _⟩
  · subst h1; rfl
  · subst h1
    have hNz :
        BitVec.ofBool (BitVec.ofBool (((~~~us2 ^^^ up) &&& wpm) == 0#8) == 0#1) = 1#1 := by
      rw [beq_false_of_ne hEdge]; decide
    dsimp only [wfePatAonStep, qWfePatAon, QFns.interp, QEExpr.interp, QExpr.interp,
      QBinop.interp, QUnop.interp, WfePatState.toQ, WfePatIn.toQ, WfePatState.ofQ, WfePatOut.ofQ,
      WfePatState.qtype, WfePatOut.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt]
    simp (config := { ground := true }) only [hSync, ↓reduceIte, hNz, h1or, hor1]
    exact ⟨trivial, trivial, trivial, hCause1 _ fi _⟩

#assert_std3 wfePatAon_edgeSrcUio_wake_and_compat

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.WfePatAon
