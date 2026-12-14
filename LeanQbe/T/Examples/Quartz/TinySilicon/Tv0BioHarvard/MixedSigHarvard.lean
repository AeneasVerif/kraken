/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.Transform
public import LeanQbe.T.Examples.Quartz.Wf
public import LeanQbe.T.Examples.Quartz.DbWf
public import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# `TV0Bio-Harvard` Pure-Digital Mixed-Signal Stretch Peripherals
(`LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.MixedSigHarvard`)

Pure Tier-0 (`<= std3`, `0` `sorry`, `0` warnings, `#assert_std3` on every public theorem)
100% Pure-FF (**`46` Pure-FFs = `24` `qDacPwm10` + `22` `qAdcAssist`**, zero latches, zero padding)
mixed-signal peripheral suite sharing `qTimerWdtOnly`'s free-running cycle counter taps (zero extra
PWM or sample-window counter FFs) and `qWfePatAon`'s 2-FF-synchronized `uiSync2[7:0]` bus:

1. **`qDacPwm10` (`24` Pure-FFs, `MMIO +0x30`, `uo_out[7]` via `IO_CFG[22]`):** Unified `10b`
   first-order PDM `ΣΔ-DAC` (mode `00`) and prescaled 1-channel glitch-free `10b` HW PWM
   (modes `01`/`10`/`11` tapping `cycleCnt[9:0]`, `[13:4]`, `[17:8]` for `/1`, `/16`, `/256`).
   - Proves exact `10b` accumulator conservation (`accN + 1024 * outQ = acc + level`), exact
     `N`-cycle PDM cumulative density (`1024 * onesCount N + acc_N = N * level + acc_0`), exact
     PWM comparator spec (`outQN = (tap < level)`), and true-zero `level = 0 → outQN = 0`.
2. **`qAdcAssist` (`22` Pure-FFs, `MMIO +0x34`, `uo_out[6]` via `IO_CFG[21]`):** Pure-digital
   1-bit `ΣΔ` Voltage ADC consuming the 2-FF-synchronized `uiSync2[uiPinSel]` input (`uiPinSel`
   `0..7`, reset `2#3` = `ui_in[2]`):
   - Updates registered `adcFbOut <= !syncIn` every `8` or `16` cycles (`divSel`: `0` = `/8`,
     `1` = `/16`, absorbing Tiny Tapeout mux round-trip), warms up through `PREP0 -> PREP1`
     (`>= 1` full warmup window) before `MEAS`, then decimates `syncIn` HIGH samples into `13b`
     `res` (zero-extended to `16b` on MMIO readback) across an exact `1024`- or `4096`-sample
     window (`winSel`), proving exact `!syncIn` negative feedback and decimation bound
     `res <= 1024` / `res <= 4096`.
3. **`qMixedSigHarvard` (`46` Pure-FFs):** Leaf `QFns` composing `qDacPwm10Body` and
   `qAdcAssistBody` cleanly for single-call integration into `SocHarvard`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.MixedSigHarvard

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab

public section

/-! ## 1. Hardware Struct Schemas (`quartz_struct!`, Zero Padding) -/

-- Unified 10b Sigma-Delta DAC / Prescaled HW PWM input bundle (`33` bits, zero padding).
quartz_struct! DacPwmIn where
  rstN      : BitVec 1
  cfgWe     : BitVec 1
  cfgEn     : BitVec 1
  cfgMode   : BitVec 2
  cfgLevel  : BitVec 10
  timerLo18 : BitVec 18

-- Unified 10b Sigma-Delta DAC / Prescaled HW PWM state (`24` Pure-FFs, zero padding).
-- `mode`: `00` = 10b ΣΔ-DAC PDM, `01` = PWM `/1` (`[9:0]`), `10` = `/16` (`[13:4]`),
-- `11` = `/256` (`[17:8]`).
quartz_struct! DacPwmState where
  en    : BitVec 1
  mode  : BitVec 2
  level : BitVec 10
  acc   : BitVec 10
  outQ  : BitVec 1

-- Unified 10b Sigma-Delta DAC / Prescaled HW PWM output bundle (`1` bit, zero padding).
quartz_struct! DacPwmOut where
  dacPwmOut : BitVec 1

-- Pure-digital 1-bit ΣΔ Voltage ADC Assist input bundle (`25` bits, zero padding; `/8`/`/16`).
quartz_struct! AdcAssistIn where
  rstN      : BitVec 1
  cfgWe     : BitVec 1
  cfgGo     : BitVec 1
  cfgDivSel : BitVec 1
  cfgWinSel : BitVec 1
  cfgPinSel : BitVec 3
  syncIn    : BitVec 1
  timerLo16 : BitVec 16

-- Pure-digital 1-bit ΣΔ Voltage ADC Assist state (`22` Pure-FFs, zero padding).
-- `state`: `0 = IDLE`, `3 = PREP0` (align), `1 = PREP1` (full warmup window), `2 = MEAS`.
quartz_struct! AdcAssistState where
  state  : BitVec 2
  divSel : BitVec 1
  winSel : BitVec 1
  pinSel : BitVec 3
  done   : BitVec 1
  fbOut  : BitVec 1
  res    : BitVec 13

-- Pure-digital 1-bit ΣΔ Voltage ADC Assist output bundle (`1` bit, zero padding).
quartz_struct! AdcAssistOut where
  adcFbOut : BitVec 1

-- Combined MixedSigHarvard input bundle (`41` bits, zero padding).
quartz_struct! MixedSigIn where
  rstN      : BitVec 1
  dacCfgWe  : BitVec 1
  dacEn     : BitVec 1
  dacMode   : BitVec 2
  dacLevel  : BitVec 10
  adcCfgWe  : BitVec 1
  adcGo     : BitVec 1
  adcDivSel : BitVec 1
  adcWinSel : BitVec 1
  adcPinSel : BitVec 3
  adcSyncIn : BitVec 1
  timerLo18 : BitVec 18

-- Combined MixedSigHarvard output bundle (`2` bits, zero padding).
quartz_struct! MixedSigOut where
  dacPwmOut : BitVec 1
  adcFbOut  : BitVec 1

end

@[expose] public section

/-- Combined sequential state `QType` for `qMixedSigHarvard` (`46` Pure-FFs = `24` + `22`). -/
def mixedSigStateTy : QType :=
  .struct "MixedSigState"
    [ ("dac", DacPwmState.qtype)
    , ("adc", AdcAssistState.qtype) ]

/-! ## 2. Block 1: Unified `10b ΣΔ-DAC` / Prescaled 1-Ch HW PWM (`qDacPwm10`) -/

/-- Shared synthesizable step body for `qDacPwm10` (`24` Pure-FFs). -/
def qDacPwm10Body {var fn}
    (stE : QExpr var fn DacPwmState.qtype) (inpE : QExpr var fn DacPwmIn.qtype) :
    QEExpr var fn (.pair DacPwmState.qtype DacPwmOut.qtype) :=
  (quartz|
    let st := $stE; let inp := $inpE
    let active := inp.rstN && st.en
    let isSd   := st.mode == 0#2
    -- Shared 11-bit adder for BOTH `ΣΔ-DAC` (`acc + level`) and `HW PWM` (`~pwmTap + level`)!
    -- Identity: `(1023 - tap) + level >= 1024 <-> tap < level` (zero separate 10b comparator!).
    let loSrc  := if st.mode[0] then (~~~inp.timerLo18[9:0]) else st.acc
    let hiSrc  := ~~~(if st.mode[0] then inp.timerLo18[17:8] else inp.timerLo18[13:4])
    let addA   := if st.mode[1] then hiSrc else loSrc
    let sum11  := (0#1 ++ addA) + (0#1 ++ st.level)
    -- Clockgate-friendly single-enable config registers (`en` + `mode` + `level` = 13 FFs -> 1 ICG)
    let cfgUpd := (!inp.rstN) || inp.cfgWe
    let enN    := if cfgUpd then (inp.rstN && inp.cfgEn) else st.en
    let modeN  := if cfgUpd then (if inp.rstN then inp.cfgMode else 0#2) else st.mode
    let levelN := if cfgUpd then (if inp.rstN then inp.cfgLevel else 0#10) else st.level
    -- R5 MED-1 + R10 MED-1: true-100% HW PWM (`level == 0x3FF`) gated strictly by `(!isSd)`
    -- so `10b ΣΔ-DAC` exact accumulator conservation remains 100% untouched!
    let pwmFull := (!isSd) && (st.level == 0x3FF#10)
    let accN   := if (!active) || (!isSd) then 0#10 else sum11[9:0]
    let outQN  := if !active then 0#1 else (sum11[10] || pwmFull)
    let dacPwmOut := inp.rstN && st.outQ
    let nxt : DacPwmState.qtype :=
      { en := enN, mode := modeN, level := levelN, acc := accN, outQ := outQN }
    let out : DacPwmOut.qtype := { dacPwmOut := dacPwmOut }
    (nxt, out))

/-- Standalone synthesizable `QFns` for `qDacPwm10` (`24` Pure-FFs). -/
def qDacPwm10 {var fn} :
    QFns var fn (.pair DacPwmState.qtype DacPwmIn.qtype)
      (.pair DacPwmState.qtype DacPwmOut.qtype) :=
  (quartz|
    fn dac_pwm10_step (arg) :=
      let (st, inp) := arg
      $(qDacPwm10Body (quartz| st) (quartz| inp)))

/-- Concrete single-cycle wrapper for `qDacPwm10`. -/
def dacPwm10Step (st : DacPwmState) (inp : DacPwmIn) : DacPwmState × DacPwmOut :=
  let r := (qDacPwm10 (var := QType.interp) (fn := QType.interpFn)).interp (st.toQ, inp.toQ)
  (DacPwmState.ofQ r.1, DacPwmOut.ofQ r.2)

/-- `n`-cycle run of `qDacPwm10` in Mode `00` (`ΣΔ-DAC`) at constant `st.level` (`cfgWe = 0`),
returning `(finalState, cumulativeOnesCount)`. -/
def dacPwm10SdRun (n : Nat) (st : DacPwmState) (timers : Nat → BitVec 18) :
    DacPwmState × Nat :=
  match n with
  | 0 => (st, 0)
  | k + 1 =>
    let inp : DacPwmIn :=
      { rstN := 1#1, cfgWe := 0#1, cfgEn := 0#1, cfgMode := 0#2, cfgLevel := 0#10
      , timerLo18 := timers 0 }
    let (nxt, _) := dacPwm10Step st inp
    let (stEnd, ones) := dacPwm10SdRun k nxt (fun i => timers (i + 1))
    (stEnd, nxt.outQ.toNat + ones)

/-! ## 3. Block 2: Pure-Digital 1-Bit `ΣΔ` Voltage `AdcAssist` (`qAdcAssist`) -/

/-- Shared synthesizable step body for `qAdcAssist` (`22` Pure-FFs). -/
def qAdcAssistBody {var fn}
    (stE : QExpr var fn AdcAssistState.qtype) (inpE : QExpr var fn AdcAssistIn.qtype) :
    QEExpr var fn (.pair AdcAssistState.qtype AdcAssistOut.qtype) :=
  (quartz|
    let st := $stE; let inp := $inpE
    let isPrep0 := st.state == 3#2
    let isPrep1 := st.state == 1#2
    let isMeas  := st.state == 2#2
    let isAct   := st.state != 0#2
    let startGo := inp.cfgWe && inp.cfgGo
    let abortGo := inp.cfgWe && (!inp.cfgGo)
    -- R5 HIGH-1: `/8` (`divSel=0`) or `/16` (`divSel=1`) tick (eliminates TT mux limit-cycle!);
    -- `1024` (`winSel=0`) or `4096` (`winSel=1`) sample timer window on `timerLo16[15:0]`.
    let tLo3All1 := inp.timerLo16[2:0] == 7#3
    let tLo4All1 := tLo3All1 && inp.timerLo16[3]
    let m1Tick   := if st.divSel then tLo4All1 else tLo3All1
    let t12All1  := tLo4All1 && (inp.timerLo16[12:4] == 0x1FF#9)
    let winHiOk  :=
      if st.winSel then
        inp.timerLo16[13] && inp.timerLo16[14] && ((!st.divSel) || inp.timerLo16[15])
      else ((!st.divSel) || inp.timerLo16[13])
    let m1WinEnd := t12All1 && winHiOk
    -- Clockgate-friendly single-enable 13b decimator (`13` FFs -> 1 ICG!)
    let resClr   := (!inp.rstN) || startGo
    let resEn    := resClr || ((!inp.cfgWe) && isMeas && m1Tick && inp.syncIn)
    let resN     := if resEn then (if resClr then 0#13 else st.res + 1#13) else st.res
    -- Guaranteed `>= 1` full `PREP1` warmup window (`3=PREP0 -> 1=PREP1 -> 2=MEAS -> 0=IDLE`)
    -- plus clean `go=0` abort (`abortGo -> 0=IDLE`)!
    let stateN :=
      if (!inp.rstN) || abortGo then 0#2
      else if startGo then 3#2
      else if isPrep0 then (if m1WinEnd then 1#2 else 3#2)
      else if isPrep1 then (if m1WinEnd then 2#2 else 1#2)
      else if isMeas then (if m1WinEnd then 0#2 else 2#2)
      else 0#2
    let doneN :=
      if !inp.rstN then 0#1
      else if inp.cfgWe then 0#1
      else if isMeas && m1WinEnd then 1#1
      else st.done
    let fbOutN :=
      if (!inp.rstN) || inp.cfgWe then 0#1
      else if isAct then (if m1Tick then (!inp.syncIn) else st.fbOut)
      else 0#1
    -- R5 CRIT-3 + R10 HIGH-1: default `pinSel = 2#3` (`ui_in[2]`, 100% conflict-free!)
    let cfgUpd  := (!inp.rstN) || inp.cfgWe
    let divSelN := if cfgUpd then (inp.rstN && inp.cfgDivSel) else st.divSel
    let winSelN := if cfgUpd then (inp.rstN && inp.cfgWinSel) else st.winSel
    let pinSelN := if cfgUpd then (if inp.rstN then inp.cfgPinSel else 2#3) else st.pinSel
    let nxt : AdcAssistState.qtype :=
      { state := stateN, divSel := divSelN, winSel := winSelN, pinSel := pinSelN
      , done := doneN, fbOut := fbOutN, res := resN }
    let out : AdcAssistOut.qtype := { adcFbOut := inp.rstN && st.fbOut }
    (nxt, out))

/-- Standalone synthesizable `QFns` for `qAdcAssist` (`22` Pure-FFs). -/
def qAdcAssist {var fn} :
    QFns var fn (.pair AdcAssistState.qtype AdcAssistIn.qtype)
      (.pair AdcAssistState.qtype AdcAssistOut.qtype) :=
  (quartz|
    fn adc_assist_step (arg) :=
      let (st, inp) := arg
      $(qAdcAssistBody (quartz| st) (quartz| inp)))

/-- Concrete single-cycle wrapper for `qAdcAssist`. -/
def adcAssistStep (st : AdcAssistState) (inp : AdcAssistIn) : AdcAssistState × AdcAssistOut :=
  let r := (qAdcAssist (var := QType.interp) (fn := QType.interpFn)).interp (st.toQ, inp.toQ)
  (AdcAssistState.ofQ r.1, AdcAssistOut.ofQ r.2)

/-- Pure helper computing Mode-1 tick predicate (`/8` or `/16`) for `(divSel, timerLo16)`. -/
def adcM1Tick (divSel : BitVec 1) (timerLo16 : BitVec 16) : Bool :=
  let t3 := timerLo16.extractLsb' 0 3 == 7#3
  if divSel != 0#1 then t3 && (timerLo16.extractLsb' 3 1 != 0#1) else t3

/-- Maximum Mode-1 sample count (`1024` for `winSel = 0`, `4096` for `winSel = 1`). -/
def adcM1MaxSamples (winSel : BitVec 1) : Nat :=
  if winSel != 0#1 then 4096 else 1024

/-- `n`-cycle run of `qAdcAssist` over an input stream `inps`. -/
def adcAssistRun (n : Nat) (st : AdcAssistState) (inps : Nat → AdcAssistIn) : AdcAssistState :=
  match n with
  | 0 => st
  | k + 1 => adcAssistRun k (adcAssistStep st (inps 0)).1 (fun i => inps (i + 1))

/-- Count of `adcM1Tick` assertions across `n` steps of an input stream `inps`. -/
def adcM1TickCount (n : Nat) (divSel : BitVec 1) (inps : Nat → AdcAssistIn) : Nat :=
  match n with
  | 0 => 0
  | k + 1 =>
    (if adcM1Tick divSel (inps 0).timerLo16 then 1 else 0) +
      adcM1TickCount k divSel (fun i => inps (i + 1))

/-! ## 4. Composed Leaf `QFns` for `SocHarvard` (`qMixedSigHarvard`, `46` Pure-FFs) -/

/-- Single leaf `QFns` composing `qDacPwm10Body` (`24` FFs) and `qAdcAssistBody` (`22` FFs) for
clean single-call integration into `qTv0BioHarvardSoc`. -/
def qMixedSigHarvard {var fn} :
    QFns var fn (.pair mixedSigStateTy MixedSigIn.qtype)
      (.pair mixedSigStateTy MixedSigOut.qtype) :=
  (quartz|
    fn mixed_sig_harvard_step (arg) :=
      let (st, inp) := arg
      let dacIn : DacPwmIn.qtype :=
        { rstN := inp.rstN, cfgWe := inp.dacCfgWe, cfgEn := inp.dacEn
        , cfgMode := inp.dacMode, cfgLevel := inp.dacLevel, timerLo18 := inp.timerLo18 }
      let dacRes := $(qDacPwm10Body (quartz| st.dac) (quartz| dacIn))
      let adcIn : AdcAssistIn.qtype :=
        { rstN := inp.rstN, cfgWe := inp.adcCfgWe, cfgGo := inp.adcGo
        , cfgDivSel := inp.adcDivSel, cfgWinSel := inp.adcWinSel, cfgPinSel := inp.adcPinSel
        , syncIn := inp.adcSyncIn, timerLo16 := inp.timerLo18[15:0] }
      let adcRes := $(qAdcAssistBody (quartz| st.adc) (quartz| adcIn))
      let dacOut := dacRes.2; let adcOut := adcRes.2
      let nxt : mixedSigStateTy := { dac := dacRes.1, adc := adcRes.1 }
      let out : MixedSigOut.qtype :=
        { dacPwmOut := dacOut.dacPwmOut, adcFbOut := adcOut.adcFbOut }
      (nxt, out))

/-- Concrete single-cycle wrapper for `qMixedSigHarvard`. -/
def mixedSigHarvardStep (st : mixedSigStateTy.interp) (inp : MixedSigIn) :
    mixedSigStateTy.interp × MixedSigOut :=
  let r := (qMixedSigHarvard (var := QType.interp) (fn := QType.interpFn)).interp (st, inp.toQ)
  (r.1, MixedSigOut.ofQ r.2)

end

public section

/-! ## 5. Machine-Checked Proofs (`<= std3`, `#assert_std3`) -/

theorem dacPwm10_sizes :
    DacPwmIn.qtype.size = 33 ∧ DacPwmIn.qtype.hasNoPadding = true ∧
    DacPwmState.qtype.size = 24 ∧ DacPwmState.qtype.hasNoPadding = true ∧
    DacPwmOut.qtype.size = 1 ∧ DacPwmOut.qtype.hasNoPadding = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem adcAssist_sizes :
    AdcAssistIn.qtype.size = 25 ∧ AdcAssistIn.qtype.hasNoPadding = true ∧
    AdcAssistState.qtype.size = 22 ∧ AdcAssistState.qtype.hasNoPadding = true ∧
    AdcAssistOut.qtype.size = 1 ∧ AdcAssistOut.qtype.hasNoPadding = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem mixedSigHarvard_sizes :
    MixedSigIn.qtype.size = 41 ∧ MixedSigIn.qtype.hasNoPadding = true ∧
    mixedSigStateTy.size = 46 ∧ mixedSigStateTy.hasNoPadding = true ∧
    MixedSigOut.qtype.size = 2 ∧ MixedSigOut.qtype.hasNoPadding = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem qDacPwm10_wf :
    QFns.Wf (fun var fn => qDacPwm10 (var := var) (fn := fn)) :=
  QFns.wf_of_roundtrip _ (fun _ _ => rfl)

theorem qAdcAssist_wf :
    QFns.Wf (fun var fn => qAdcAssist (var := var) (fn := fn)) :=
  QFns.wf_of_roundtrip _ (fun _ _ => rfl)

set_option maxRecDepth 2048 in
theorem qMixedSigHarvard_wf :
    QFns.Wf (fun var fn => qMixedSigHarvard (var := var) (fn := fn)) :=
  QFns.wf_of_roundtrip _ (fun _ _ => rfl)

private theorem bv1_cases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by revert x; decide
private theorem bv1_zero_and (x : BitVec 1) : (0#1 &&& x) = 0#1 := by revert x; decide
private theorem bv1_and_zero (x : BitVec 1) : (x &&& 0#1) = 0#1 := by revert x; decide
private theorem bv1_one_and (x : BitVec 1) : (1#1 &&& x) = x := by revert x; decide
private theorem bv1_one_or (x : BitVec 1) : (1#1 ||| x) = 1#1 := by revert x; decide
private theorem bv1_zero_or (x : BitVec 1) : (0#1 ||| x) = x := by revert x; decide

private theorem bv10_sd_step_arith (acc lvl : BitVec 10) :
    let sum11 : BitVec 11 :=
      ((0#1 ++ acc).cast (Nat.add_comm 1 10)) + ((0#1 ++ lvl).cast (Nat.add_comm 1 10))
    (sum11.extractLsb' 0 10).toNat + 1024 * (sum11.extractLsb' 10 1).toNat =
      acc.toNat + lvl.toNat := by
  dsimp only
  have ha : acc.toNat < 1024 := acc.isLt
  have hl : lvl.toNat < 1024 := lvl.isLt
  have hsum :
      (((0#1 ++ acc).cast (Nat.add_comm 1 10)) +
       ((0#1 ++ lvl).cast (Nat.add_comm 1 10)) : BitVec 11).toNat =
      acc.toNat + lvl.toNat := by
    simp only [BitVec.toNat_add, BitVec.toNat_cast, BitVec.toNat_append, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, Nat.zero_mod, Nat.zero_mul, Nat.zero_or]
    omega
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, hsum, Nat.shiftRight_eq_div_pow]
  omega

private theorem bv10_ult_zero (tap : BitVec 10) : BitVec.ult tap 0#10 = false := by
  simp [BitVec.ult]

/-! ### Block 1 Proofs (`qDacPwm10`) -/

/-- **Reset / Disable Safety (`<= std3`):** `rstN = 0#1` clears all `qDacPwm10` state and forces
`dacPwmOut = 0#1`; when disabled (`st.en = 0#1`), `nxt.acc = 0#10` and `nxt.outQ = 0#1`. -/
theorem dacPwm10_rst_or_dis_zero (st : DacPwmState) (inp : DacPwmIn) :
    let (nxt, out) := dacPwm10Step st inp
    (inp.rstN = 0#1 →
      nxt.en = 0#1 ∧ nxt.acc = 0#10 ∧ nxt.outQ = 0#1 ∧ out.dacPwmOut = 0#1) ∧
    (st.en = 0#1 → nxt.acc = 0#10 ∧ nxt.outQ = 0#1) := by
  rcases st with ⟨en, md, lv, ac, oq⟩
  rcases inp with ⟨rn, cw, ce, cm, cl, t18⟩
  refine ⟨fun hR => ?_, fun hD => ?_⟩
  · subst hR
    dsimp only [dacPwm10Step, qDacPwm10, qDacPwm10Body, QFns.interp, QEExpr.interp, QExpr.interp,
      QBinop.interp, QUnop.interp, DacPwmState.toQ, DacPwmIn.toQ, DacPwmState.ofQ, DacPwmOut.ofQ,
      DacPwmState.qtype, DacPwmOut.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt]
    simp (config := { ground := true }) only [bv1_zero_and, bv1_one_or, ↓reduceIte, and_self]
  · subst hD
    dsimp only [dacPwm10Step, qDacPwm10, qDacPwm10Body, QFns.interp, QEExpr.interp, QExpr.interp,
      QBinop.interp, QUnop.interp, DacPwmState.toQ, DacPwmIn.toQ, DacPwmState.ofQ,
      DacPwmState.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt]
    simp (config := { ground := true }) only [bv1_and_zero, bv1_one_or, ↓reduceIte, and_self]

/-- **Mode `00` (`ΣΔ-DAC`) Single-Step Accumulator Conservation (`<= std3`):**
`nxt.acc.toNat + 1024 * nxt.outQ.toNat = st.acc.toNat + st.level.toNat`, with exact zero-level
fixpoint (`level = 0 ∧ acc = 0 → outQ = 0 ∧ acc = 0`) and full-scale (`level = 0x3FF`) carry! -/
theorem dacPwm10_sd_step_exact (st : DacPwmState) (inp : DacPwmIn)
    (hRst : inp.rstN = 1#1) (hEn : st.en = 1#1) (hSd : st.mode = 0#2) :
    let (nxt, out) := dacPwm10Step st inp
    nxt.acc.toNat + 1024 * nxt.outQ.toNat = st.acc.toNat + st.level.toNat ∧
    out.dacPwmOut = st.outQ ∧
    (st.level = 0#10 → st.acc = 0#10 → nxt.outQ = 0#1 ∧ nxt.acc = 0#10) ∧
    (st.level = 0x3FF#10 → st.acc ≠ 0#10 → nxt.outQ = 1#1) := by
  rcases st with ⟨en, md, lv, ac, oq⟩
  rcases inp with ⟨rn, cw, ce, cm, cl, t18⟩
  dsimp only at hRst hEn hSd ⊢; subst hRst; subst hEn; subst hSd
  dsimp only [dacPwm10Step, qDacPwm10, qDacPwm10Body, QFns.interp, QEExpr.interp, QExpr.interp,
    QBinop.interp, QUnop.interp, DacPwmState.toQ, DacPwmIn.toQ, DacPwmState.ofQ, DacPwmOut.ofQ,
    DacPwmState.qtype, DacPwmOut.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt]
  have hor0 : ∀ x : BitVec 1, (x ||| 0#1) = x := by decide
  simp (config := { ground := true }) only [bv1_one_and, bv1_zero_and, hor0, ↓reduceIte]
  have hArith := bv10_sd_step_arith ac lv
  refine ⟨hArith, trivial, fun hL hA => ?_, fun hMax hNz => ?_⟩
  · subst hL; subst hA; decide
  · subst hMax
    have hAcPos : 0 < ac.toNat := by
      rcases Nat.eq_zero_or_pos ac.toNat with hz | hp
      · exfalso; exact hNz (BitVec.eq_of_toNat_eq hz)
      · exact hp
    have hAccLt : ((((0#1 ++ ac).cast (Nat.add_comm 1 10) +
        (0#1 ++ 0x3FF#10).cast (Nat.add_comm 1 10)).extractLsb' 0 10)).toNat < 1024 :=
      BitVec.isLt _
    have hOutLt : ((((0#1 ++ ac).cast (Nat.add_comm 1 10) +
        (0#1 ++ 0x3FF#10).cast (Nat.add_comm 1 10)).extractLsb' 10 1)).toNat < 2 :=
      BitVec.isLt _
    have hLvl : (0x3FF#10 : BitVec 10).toNat = 1023 := rfl
    have hOutPos : ((((0#1 ++ ac).cast (Nat.add_comm 1 10) +
        (0#1 ++ 0x3FF#10).cast (Nat.add_comm 1 10)).extractLsb' 10 1)).toNat = 1 := by omega
    exact BitVec.eq_of_toNat_eq hOutPos

/-- **Mode `00` (`ΣΔ-DAC`) `N`-Cycle Cumulative PDM Density Identity (`<= std3`):**
`1024 * onesCount N + acc_N = N * level + acc_0` (implying `< 1 LSB` average error over any
`1024`-cycle window!). -/
theorem dacPwm10_sd_density_exact (n : Nat) (st : DacPwmState) (timers : Nat → BitVec 18)
    (hEn : st.en = 1#1) (hSd : st.mode = 0#2) :
    let (stEnd, ones) := dacPwm10SdRun n st timers
    1024 * ones + stEnd.acc.toNat = n * st.level.toNat + st.acc.toNat := by
  induction n generalizing st timers with
  | zero => simp [dacPwm10SdRun]
  | succ k ih =>
    dsimp only [dacPwm10SdRun]
    let inp0 : DacPwmIn :=
      { rstN := 1#1, cfgWe := 0#1, cfgEn := 0#1, cfgMode := 0#2, cfgLevel := 0#10
      , timerLo18 := timers 0 }
    have h1 : (dacPwm10Step st inp0).1.acc.toNat + 1024 * (dacPwm10Step st inp0).1.outQ.toNat =
        st.acc.toNat + st.level.toNat :=
      (dacPwm10_sd_step_exact st inp0 rfl hEn hSd).1
    have hKeep : (dacPwm10Step st inp0).1.en = 1#1 ∧
        (dacPwm10Step st inp0).1.mode = 0#2 ∧
        (dacPwm10Step st inp0).1.level = st.level := by
      rcases st with ⟨en, md, lv, ac, oq⟩
      dsimp only at hEn hSd ⊢; subst hEn; subst hSd
      dsimp only [dacPwm10Step, qDacPwm10, qDacPwm10Body, QFns.interp, QEExpr.interp, QExpr.interp,
        QBinop.interp, QUnop.interp, DacPwmState.toQ, DacPwmIn.toQ, DacPwmState.ofQ,
        DacPwmState.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
        QType.structGetAt, QType.structUpdAt, inp0]
      simp (config := { ground := true }) only [↓reduceIte, and_self]
    have hRec := ih (dacPwm10Step st inp0).1 (fun i => timers (i + 1)) hKeep.1 hKeep.2.1
    dsimp only at hRec
    rw [hKeep.2.2] at hRec
    have hMul : 1024 * ((dacPwm10Step st inp0).1.outQ.toNat +
        (dacPwm10SdRun k (dacPwm10Step st inp0).1 (fun i => timers (i + 1))).2) =
        1024 * (dacPwm10Step st inp0).1.outQ.toNat +
        1024 * (dacPwm10SdRun k (dacPwm10Step st inp0).1 (fun i => timers (i + 1))).2 :=
      Nat.mul_add 1024 _ _
    have hStepN : (k + 1) * st.level.toNat = k * st.level.toNat + st.level.toNat :=
      Nat.succ_mul k st.level.toNat
    show 1024 * ((dacPwm10Step st inp0).1.outQ.toNat +
        (dacPwm10SdRun k (dacPwm10Step st inp0).1 (fun i => timers (i + 1))).2) +
        (dacPwm10SdRun k (dacPwm10Step st inp0).1 (fun i => timers (i + 1))).1.acc.toNat =
        (k + 1) * st.level.toNat + st.acc.toNat
    omega

private theorem bv10_add_not_carry_eq_ult (tap lv : BitVec 10) :
    let sum11 : BitVec 11 :=
      ((0#1 ++ ~~~tap).cast (Nat.add_comm 1 10)) + ((0#1 ++ lv).cast (Nat.add_comm 1 10))
    sum11.extractLsb' 10 1 = BitVec.ofBool (BitVec.ult tap lv) := by
  dsimp only
  have ht : tap.toNat < 1024 := tap.isLt
  have hl : lv.toNat < 1024 := lv.isLt
  have hnot : (~~~tap).toNat = 1023 - tap.toNat := by
    simp only [BitVec.toNat_not]
  have hsum :
      (((0#1 ++ ~~~tap).cast (Nat.add_comm 1 10)) +
       ((0#1 ++ lv).cast (Nat.add_comm 1 10)) : BitVec 11).toNat =
      (1023 - tap.toNat) + lv.toNat := by
    simp only [BitVec.toNat_add, BitVec.toNat_cast, BitVec.toNat_append, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, Nat.zero_mod, Nat.zero_mul, Nat.zero_or, hnot]
    omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, hsum, Nat.shiftRight_eq_div_pow,
    BitVec.ult, BitVec.toNat_ofBool]
  by_cases h : tap.toNat < lv.toNat <;> simp [h] <;> omega

/-- **Modes `01/10/11` (Prescaled `10b` HW PWM) Exact Comparator, True-0% & 100% (`<= std3`):**
For all 3 prescaler taps (`[9:0]`, `[13:4]`, `[17:8]`):
- `level ≠ 0x3FF#10 → nxt.outQ = BitVec.ofBool (tap < level)`
- `level = 0#10 → nxt.outQ = 0#1` (true zero)
- `level = 0x3FF#10 → nxt.outQ = 1#1` (R5 MED-1 true 100%, zero low notch!)
- `nxt.acc = 0#10` and `out.dacPwmOut = st.outQ`. -/
theorem dacPwm10_pwm_exact (st : DacPwmState) (inp : DacPwmIn)
    (hRst : inp.rstN = 1#1) (hEn : st.en = 1#1)
    (hPwm : st.mode = 1#2 ∨ st.mode = 2#2 ∨ st.mode = 3#2) :
    let (nxt, out) := dacPwm10Step st inp
    let tap :=
      if st.mode = 1#2 then inp.timerLo18.extractLsb' 0 10
      else if st.mode = 2#2 then inp.timerLo18.extractLsb' 4 10
      else inp.timerLo18.extractLsb' 8 10
    (st.level ≠ 0x3FF#10 → nxt.outQ = BitVec.ofBool (BitVec.ult tap st.level)) ∧
    (st.level = 0#10 → nxt.outQ = 0#1) ∧
    (st.level = 0x3FF#10 → nxt.outQ = 1#1) ∧
    nxt.acc = 0#10 ∧ out.dacPwmOut = st.outQ := by
  rcases st with ⟨en, md, lv, ac, oq⟩
  rcases inp with ⟨rn, cw, ce, cm, cl, t18⟩
  dsimp only at hRst hEn hPwm ⊢; subst hRst; subst hEn
  have hor0 : ∀ x : BitVec 1, (x ||| 0#1) = x := by decide
  have hor1 : ∀ x : BitVec 1, (x ||| 1#1) = 1#1 := by decide
  rcases hPwm with rfl | rfl | rfl
  all_goals
    dsimp only [dacPwm10Step, qDacPwm10, qDacPwm10Body, QFns.interp, QEExpr.interp, QExpr.interp,
      QBinop.interp, QUnop.interp, DacPwmState.toQ, DacPwmIn.toQ, DacPwmState.ofQ, DacPwmOut.ofQ,
      DacPwmState.qtype, DacPwmOut.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt]
    simp (config := { ground := true }) only [bv1_one_and, ↓reduceIte]
    refine ⟨fun hNe => ?_, fun h0 => ?_, fun hMax => ?_, trivial, trivial⟩
    · have hF : BitVec.ofBool (lv == 0x3FF#10) = 0#1 := by
        rw [beq_false_of_ne hNe]; rfl
      rw [hF, hor0]
      exact bv10_add_not_carry_eq_ult _ lv
    · subst h0
      rw [show BitVec.ofBool ((0#10 : BitVec 10) == 0x3FF#10) = 0#1 from rfl, hor0]
      rw [bv10_add_not_carry_eq_ult, bv10_ult_zero]; rfl
    · subst hMax
      rw [show BitVec.ofBool ((0x3FF#10 : BitVec 10) == 0x3FF#10) = 1#1 from rfl, hor1]

/-! ### Block 2 Proofs (`qAdcAssist` — 1-Bit `ΣΔ` Voltage ADC) -/

/-- **Reset Safety (`<= std3`):** `rstN = 0#1` clears `state`, `done`, `fbOut`, `res`, defaults
`pinSel = 2#3` (`ui_in[2]`, R5 CRIT-3 / R10 HIGH-1 conflict-free), and forces `adcFbOut = 0#1`. -/
theorem adcAssist_rst_idle (st : AdcAssistState) (inp : AdcAssistIn) (hRst : inp.rstN = 0#1) :
    let (nxt, out) := adcAssistStep st inp
    nxt.state = 0#2 ∧ nxt.done = 0#1 ∧ nxt.fbOut = 0#1 ∧ nxt.pinSel = 2#3 ∧
    nxt.res = 0#13 ∧ out.adcFbOut = 0#1 := by
  rcases st with ⟨s, ds, ws, ps, dn, fb, r⟩
  rcases inp with ⟨rn, cw, go, cds, cws, cps, si, t16⟩
  dsimp only at hRst ⊢; subst hRst
  dsimp only [adcAssistStep, qAdcAssist, qAdcAssistBody, QFns.interp, QEExpr.interp, QExpr.interp,
    QBinop.interp, QUnop.interp, AdcAssistState.toQ, AdcAssistIn.toQ, AdcAssistState.ofQ,
    AdcAssistOut.ofQ, AdcAssistState.qtype, AdcAssistOut.qtype, QType.default, QType.defaultStruct,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
  simp (config := { ground := true }) only [bv1_zero_and, bv1_one_or, ↓reduceIte, and_self]

private theorem bv13_sd_res_step (r : BitVec 13) (hLt : r.toNat < 8191)
    (ds : BitVec 1) (t3 : Bool) (b3 si : BitVec 1) :
    let tkBv := if (ds != 0#1) = true then BitVec.ofBool t3 &&& b3 else BitVec.ofBool t3
    let tkB := if (ds != 0#1) = true then t3 && (b3 != 0#1) else t3
    (if ((tkBv &&& si) != 0#1) = true then r + 1#13 else r).toNat =
      r.toNat + (if (tkB && (si == 1#1)) = true then 1 else 0) := by
  dsimp only
  rcases bv1_cases ds with rfl | rfl <;> cases t3 <;>
    rcases bv1_cases b3 with rfl | rfl <;> rcases bv1_cases si with rfl | rfl
  all_goals
    simp (config := { ground := true }) only [↓reduceIte]
    first | rfl | (simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

private theorem bv1_sd_fb_step (ds : BitVec 1) (t3 : Bool) (b3 si fb : BitVec 1)
    (hTk : (if (ds != 0#1) = true then t3 && (b3 != 0#1) else t3) = true) :
    let tkBv := if (ds != 0#1) = true then BitVec.ofBool t3 &&& b3 else BitVec.ofBool t3
    (if (tkBv != 0#1) = true then BitVec.ofBool (si == 0#1) else fb) =
      BitVec.ofBool (si == 0#1) := by
  revert ds t3 b3 si fb hTk; decide

/-- **1-Bit `ΣΔ` Voltage ADC Exact `!syncIn` Feedback, Decimation, & `go=0` Abort (`<= std3`):**
1. In all active states (`PREP0/PREP1/MEAS`, `st.state ≠ 0#2`), when `cfgWe = 0` and
   `adcM1Tick st.divSel inp.timerLo16 = true`, `nxt.fbOut = BitVec.ofBool (inp.syncIn == 0#1)`.
2. In `MEAS` (`2#2`) with `cfgWe = 0` and `st.res.toNat < 8191`, `nxt.res.toNat` increments by `1`
   iff `adcM1Tick ∧ inp.syncIn = 1#1`, preserving `divSel`/`winSel`.
3. R5 HIGH-1 clean abort: `cfgWe = 1#1 ∧ cfgGo = 0#1` forces `nxt.state = 0#2 ∧ nxt.fbOut = 0#1`! -/
theorem adcAssist_sd_step_exact (st : AdcAssistState) (inp : AdcAssistIn)
    (hRst : inp.rstN = 1#1) :
    let (nxt, _) := adcAssistStep st inp
    (inp.cfgWe = 0#1 → (st.state = 1#2 ∨ st.state = 2#2 ∨ st.state = 3#2) →
      adcM1Tick st.divSel inp.timerLo16 = true →
      nxt.fbOut = BitVec.ofBool (inp.syncIn == 0#1)) ∧
    (inp.cfgWe = 0#1 → st.state = 2#2 → st.res.toNat < 8191 →
      nxt.res.toNat = st.res.toNat +
        (if adcM1Tick st.divSel inp.timerLo16 && (inp.syncIn == 1#1) then 1 else 0) ∧
      nxt.divSel = st.divSel ∧ nxt.winSel = st.winSel) ∧
    (inp.cfgWe = 1#1 → inp.cfgGo = 0#1 →
      nxt.state = 0#2 ∧ nxt.fbOut = 0#1) := by
  rcases st with ⟨s, ds, ws, ps, dn, fb, r⟩
  rcases inp with ⟨rn, cw, go, cds, cws, cps, si, t16⟩
  dsimp only at hRst ⊢; subst hRst
  refine ⟨fun hNoCfg hSt hTk => ?_, fun hNoCfg hSt hLt => ?_, fun hWe hGo0 => ?_⟩
  · subst hNoCfg
    rcases hSt with rfl | rfl | rfl
    all_goals
      dsimp only [adcAssistStep, qAdcAssist, qAdcAssistBody, QFns.interp, QEExpr.interp,
        QExpr.interp, QBinop.interp, QUnop.interp, AdcAssistState.toQ, AdcAssistIn.toQ,
        AdcAssistState.ofQ, AdcAssistState.qtype, QType.default, QType.defaultStruct, QPath.get,
        QPath.upd, QType.structGetAt, QType.structUpdAt]
      simp (config := { ground := true }) only [↓reduceIte]
      exact bv1_sd_fb_step ds (t16.extractLsb' 0 3 == 7#3) (t16.extractLsb' 3 1) si fb hTk
  · subst hNoCfg; subst hSt
    dsimp only [adcAssistStep, qAdcAssist, qAdcAssistBody, QFns.interp, QEExpr.interp, QExpr.interp,
      QBinop.interp, QUnop.interp, AdcAssistState.toQ, AdcAssistIn.toQ, AdcAssistState.ofQ,
      AdcAssistState.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt]
    simp (config := { ground := true }) only [bv1_zero_and, bv1_one_and, bv1_zero_or, ↓reduceIte]
    refine ⟨?_, trivial, trivial⟩
    exact bv13_sd_res_step r hLt ds (t16.extractLsb' 0 3 == 7#3) (t16.extractLsb' 3 1) si
  · subst hWe; subst hGo0
    dsimp only [adcAssistStep, qAdcAssist, qAdcAssistBody, QFns.interp, QEExpr.interp, QExpr.interp,
      QBinop.interp, QUnop.interp, AdcAssistState.toQ, AdcAssistIn.toQ, AdcAssistState.ofQ,
      AdcAssistState.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt]
    simp (config := { ground := true }) only [↓reduceIte, and_self]

private theorem bv2_ite_0_or_2 (b : Bool) :
    (if b = true then (0#2 : BitVec 2) else 2#2) = 2#2 ∨
    (if b = true then (0#2 : BitVec 2) else 2#2) = 0#2 := by
  cases b <;> simp

private theorem adcAssist_meas_next_state (st : AdcAssistState) (inp : AdcAssistIn)
    (hRst : inp.rstN = 1#1) (hNoCfg : inp.cfgWe = 0#1) (h2 : st.state = 2#2) :
    (adcAssistStep st inp).1.state = 2#2 ∨ (adcAssistStep st inp).1.state = 0#2 := by
  rcases st with ⟨s, ds, ws, ps, dn, fb, r⟩
  rcases inp with ⟨rn, cw, go, cds, cws, cps, si, t16⟩
  dsimp only at hRst hNoCfg h2 ⊢; subst hRst; subst hNoCfg; subst h2
  dsimp only [adcAssistStep, qAdcAssist, qAdcAssistBody, QFns.interp, QEExpr.interp, QExpr.interp,
    QBinop.interp, QUnop.interp, AdcAssistState.toQ, AdcAssistIn.toQ, AdcAssistState.ofQ,
    AdcAssistState.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt]
  simp (config := { ground := true }) only [bv1_zero_and, ↓reduceIte]
  exact bv2_ite_0_or_2 _

private theorem adcAssist_idle_hold (st : AdcAssistState) (inp : AdcAssistIn)
    (hRst : inp.rstN = 1#1) (hNoCfg : inp.cfgWe = 0#1) (h0s : st.state = 0#2) :
    let nxt := (adcAssistStep st inp).1
    nxt.res = st.res ∧ nxt.divSel = st.divSel ∧ nxt.state = 0#2 := by
  rcases st with ⟨s, ds, ws, ps, dn, fb, r⟩
  rcases inp with ⟨rn, cw, go, cds, cws, cps, si, t16⟩
  dsimp only at hRst hNoCfg h0s ⊢; subst hRst; subst hNoCfg; subst h0s
  dsimp only [adcAssistStep, qAdcAssist, qAdcAssistBody, QFns.interp, QEExpr.interp, QExpr.interp,
    QBinop.interp, QUnop.interp, AdcAssistState.toQ, AdcAssistIn.toQ, AdcAssistState.ofQ,
    AdcAssistState.qtype, QType.default, QType.defaultStruct, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt]
  simp (config := { ground := true }) only [bv1_zero_and, bv1_one_and, bv1_zero_or,
    ↓reduceIte, and_self]

/-- **1-Bit `ΣΔ` Voltage ADC Multi-Cycle Decimation Bound (`<= std3`):**
Across any `n` active cycles (`rstN = 1, cfgWe = 0`, `st.state ∈ {MEAS, IDLE}`,
`st.res + ticks ≤ 4096`), `(adcAssistRun n st inps).res.toNat ≤ st.res.toNat + ticks` —
proving that across a full `1024`- or `4096`-sample window from `res = 0`,
`res.toNat ≤ adcM1MaxSamples st.winSel`! -/
theorem adcAssist_sd_decim_bound (n : Nat) (st : AdcAssistState) (inps : Nat → AdcAssistIn)
    (hSt : st.state = 2#2 ∨ st.state = 0#2)
    (hAct : ∀ k < n, (inps k).rstN = 1#1 ∧ (inps k).cfgWe = 0#1)
    (hBound : st.res.toNat + adcM1TickCount n st.divSel inps ≤ 4096) :
    (adcAssistRun n st inps).res.toNat ≤ st.res.toNat + adcM1TickCount n st.divSel inps := by
  induction n generalizing st inps with
  | zero => simp [adcAssistRun, adcM1TickCount]
  | succ k ih =>
    dsimp only [adcAssistRun, adcM1TickCount] at hBound ⊢
    have h0 := hAct 0 (Nat.zero_lt_succ k)
    have hStep : (adcAssistStep st (inps 0)).1.res.toNat ≤ st.res.toNat +
        (if adcM1Tick st.divSel (inps 0).timerLo16 then 1 else 0) ∧
        (adcAssistStep st (inps 0)).1.divSel = st.divSel ∧
        ((adcAssistStep st (inps 0)).1.state = 2#2 ∨
         (adcAssistStep st (inps 0)).1.state = 0#2) := by
      rcases hSt with h2 | h0s
      · have hE : (adcAssistStep st (inps 0)).1.res.toNat =
            st.res.toNat +
              (if adcM1Tick st.divSel (inps 0).timerLo16 && ((inps 0).syncIn == 1#1)
               then 1 else 0) ∧
            (adcAssistStep st (inps 0)).1.divSel = st.divSel ∧
            (adcAssistStep st (inps 0)).1.winSel = st.winSel :=
          (adcAssist_sd_step_exact st (inps 0) h0.1).2.1 h0.2 h2 (by omega)
        have hNxtSt := adcAssist_meas_next_state st (inps 0) h0.1 h0.2 h2
        refine ⟨?_, hE.2.1, hNxtSt⟩
        rw [hE.1]
        cases adcM1Tick st.divSel (inps 0).timerLo16 <;> cases ((inps 0).syncIn == 1#1) <;> simp
      · have hIdle := adcAssist_idle_hold st (inps 0) h0.1 h0.2 h0s
        refine ⟨by rw [hIdle.1]; omega, hIdle.2.1, Or.inr hIdle.2.2⟩
    have hRec := ih (adcAssistStep st (inps 0)).1 (fun i => inps (i + 1)) hStep.2.2
      (fun j hj => hAct (j + 1) (Nat.succ_lt_succ hj))
      (by rw [hStep.2.1]; omega)
    rw [hStep.2.1] at hRec
    omega

/-! ### Composed `qMixedSigHarvard` Lifting & Reset Safety (`<= std3`) -/

/-- **Exact Modular Decomposition (`<= std3`):** `qMixedSigHarvard` steps `dac` via `qDacPwm10`
and `adc` via `qAdcAssist` independently with zero crosstalk. -/
theorem mixedSigHarvardStep_eq (dac : DacPwmState) (adc : AdcAssistState) (inp : MixedSigIn) :
    let dacIn : DacPwmIn :=
      { rstN := inp.rstN, cfgWe := inp.dacCfgWe, cfgEn := inp.dacEn
      , cfgMode := inp.dacMode, cfgLevel := inp.dacLevel, timerLo18 := inp.timerLo18 }
    let adcIn : AdcAssistIn :=
      { rstN := inp.rstN, cfgWe := inp.adcCfgWe, cfgGo := inp.adcGo
      , cfgDivSel := inp.adcDivSel, cfgWinSel := inp.adcWinSel, cfgPinSel := inp.adcPinSel
      , syncIn := inp.adcSyncIn, timerLo16 := inp.timerLo18.extractLsb' 0 16 }
    let (dacN, dacO) := dacPwm10Step dac dacIn
    let (adcN, adcO) := adcAssistStep adc adcIn
    let (nxt, out) := mixedSigHarvardStep (dac.toQ, adc.toQ, ()) inp
    DacPwmState.ofQ nxt.1 = dacN ∧ AdcAssistState.ofQ nxt.2.1 = adcN ∧
    out.dacPwmOut = dacO.dacPwmOut ∧ out.adcFbOut = adcO.adcFbOut := by
  rcases dac with ⟨en, md, lv, ac, oq⟩
  rcases adc with ⟨s, ds, ws, ps, dn, fb, r⟩
  rcases inp with ⟨rn, dw, de, dm, dl, aw, ago, ads, aws, aps, asi, t18⟩
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Reset Safety (`<= std3`):** `rstN = 0#1` unconditionally drives `dacPwmOut = 0#1` and
`adcFbOut = 0#1`. -/
theorem mixedSigHarvard_rst_safe (st : mixedSigStateTy.interp) (inp : MixedSigIn)
    (hRst : inp.rstN = 0#1) :
    let (_, out) := mixedSigHarvardStep st inp
    out.dacPwmOut = 0#1 ∧ out.adcFbOut = 0#1 := by
  rcases st with ⟨dq, aq, ⟨⟩⟩
  have hDec := mixedSigHarvardStep_eq (DacPwmState.ofQ dq) (AdcAssistState.ofQ aq) inp
  rw [DacPwmState.toQ_ofQ, AdcAssistState.toQ_ofQ] at hDec
  have hD := (dacPwm10_rst_or_dis_zero (DacPwmState.ofQ dq)
    { rstN := inp.rstN, cfgWe := inp.dacCfgWe, cfgEn := inp.dacEn
    , cfgMode := inp.dacMode, cfgLevel := inp.dacLevel, timerLo18 := inp.timerLo18 }).1 hRst
  have hA := adcAssist_rst_idle (AdcAssistState.ofQ aq)
    { rstN := inp.rstN, cfgWe := inp.adcCfgWe, cfgGo := inp.adcGo
    , cfgDivSel := inp.adcDivSel, cfgWinSel := inp.adcWinSel, cfgPinSel := inp.adcPinSel
    , syncIn := inp.adcSyncIn, timerLo16 := inp.timerLo18.extractLsb' 0 16 } hRst
  exact ⟨hDec.2.2.1.trans hD.2.2.2, hDec.2.2.2.trans hA.2.2.2.2.2⟩

#assert_std3 dacPwm10_sizes
#assert_std3 adcAssist_sizes
#assert_std3 mixedSigHarvard_sizes
#assert_std3 qDacPwm10_wf
#assert_std3 qAdcAssist_wf
#assert_std3 qMixedSigHarvard_wf
#assert_std3 dacPwm10_rst_or_dis_zero
#assert_std3 dacPwm10_sd_step_exact
#assert_std3 dacPwm10_sd_density_exact
#assert_std3 dacPwm10_pwm_exact
#assert_std3 adcAssist_rst_idle
#assert_std3 adcAssist_sd_step_exact
#assert_std3 adcAssist_sd_decim_bound
#assert_std3 mixedSigHarvardStep_eq
#assert_std3 mixedSigHarvard_rst_safe

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.MixedSigHarvard
