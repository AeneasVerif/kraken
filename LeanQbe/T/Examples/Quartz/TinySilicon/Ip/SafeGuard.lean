/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.Transform
public import LeanQbe.T.Examples.Quartz.Wf
public import LeanQbe.T.Examples.Quartz.DbWf
public import LeanQbe.T.Examples.Quartz.Backend.ModularFlatten
public import LeanQbe.T.Examples.Quartz.TinySilicon.Emit.Verilog2001
public import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# Verified Hardware Safety Supervisor: Dead-Time Complementary PWM & Windowed Watchdog
(`LeanQbe.T.Examples.Quartz.TinySilicon.Ip.SafeGuard`)

Reusable Tier-0 (`<= std3`, `0` `sorry`, `0` warnings) Quartz hardware IP block serving BOTH as:
1. A standalone ultra-tiny safety supervisor (`19` FFs, `~150–250` open-PDK cells), AND
2. The hardware-enforced safety interlock peripheral dropped directly into our TinySilicon MCU.

Machine-checked guarantees (`<= std3`, `#assert_std3`):
- **`safeGuard_never_shootThrough`:** Unconditionally across ALL states (including arbitrary
  power-on `.undef` flip-flop values) and ALL inputs, `¬ (out.pwmHi = 1#1 ∧ out.pwmLo = 1#1)`.
- **`safeGuard_fault_clamps_immediately`:** Hardware `faultIn = 1` zeroes both PWM outputs in 0
  extra cycles.
- **`safeGuard_wdt_trip_clamps_immediately` & `safeGuard_wdt_trip_latches`:** Once the windowed
  watchdog trips (pet too early or timeout), both PWM drives clamp low and `wdtTripped` stays
  latched until active-low reset (`rstN = 0`).
- **`safeGuard_next_mutex` & `safeGuard_reset_clears`:** Registered drive state `(pwmHiQ, pwmLoQ)`
  is strictly mutually exclusive on every transition, and `rstN = 0` zeroes all `19` FFs.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Ip.SafeGuard

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.TinySilicon.Emit.Verilog2001

public section

quartz_struct! SafeGuardIn where
  rstN      : BitVec 1
  faultIn   : BitVec 1
  pwmEn     : BitVec 1
  pwmPeriod : BitVec 8
  pwmDuty   : BitVec 8
  pwmDead   : BitVec 3
  wdtEn     : BitVec 1
  wdtPet    : BitVec 1
  wdtWinLo  : BitVec 3
  wdtWinHi  : BitVec 3

quartz_struct! SafeGuardState where
  pwmCnt     : BitVec 8
  pwmHiQ     : BitVec 1
  pwmLoQ     : BitVec 1
  wdtCnt     : BitVec 8
  wdtTripped : BitVec 1

quartz_struct! SafeGuardOut where
  pwmHi       : BitVec 1
  pwmLo       : BitVec 1
  wdtRstReq   : BitVec 1
  safeClamped : BitVec 1

end

@[expose] public section

/-! ## 1. Synthesizable Quartz RTL (`qSafeGuard`) -/

/-- `SafeGuard` combinational step function (`QFns`). -/
def qSafeGuardStep {var fn} :
    QFns var fn (.pair SafeGuardState.qtype SafeGuardIn.qtype)
      (.pair SafeGuardState.qtype SafeGuardOut.qtype) :=
  (quartz|
    fn step (arg) :=
      let (st, inp) := arg
      let faultActive := inp.faultIn || st.wdtTripped
      -- Output stage: hardware-enforced mutual exclusion + immediate fault clamp
      let outHi := st.pwmHiQ && (!faultActive)
      let outLo := st.pwmLoQ && (!st.pwmHiQ) && (!faultActive)
      -- Watchdog window thresholds: lo = (wdtWinLo << 3), hi = (wdtWinHi << 3) | 7
      let winLo8 := 0#2 ++ inp.wdtWinLo ++ 0#3
      let winHi8 := 0#2 ++ inp.wdtWinHi ++ 7#3
      let earlyPet := inp.wdtPet && (st.wdtCnt < winLo8)
      let timedOut := (!inp.wdtPet) && (winHi8 <= st.wdtCnt)
      let wdtTripN :=
        if !inp.rstN then false
        else if st.wdtTripped then true
        else if inp.wdtEn then (earlyPet || timedOut)
        else false
      let wdtCntN :=
        if !inp.rstN then 0#8
        else if (!inp.wdtEn) || inp.wdtPet || wdtTripN then 0#8
        else st.wdtCnt + 1#8
      -- PWM counter with dead-time bands at [0, dt), [duty, duty+dt), [period-dt, period)
      let dead8 := zext(8, inp.pwmDead)
      let effPeriod := if inp.pwmPeriod < 2#8 then 2#8 else inp.pwmPeriod
      let wrapNow := (effPeriod - 1#8) <= st.pwmCnt
      let pwmCntN :=
        if (!inp.rstN) || (!inp.pwmEn) || faultActive then 0#8
        else if wrapNow then 0#8
        else st.pwmCnt + 1#8
      let wantHi :=
        inp.rstN && inp.pwmEn && (!faultActive) && (!wdtTripN) &&
        (dead8 <= st.pwmCnt) && (st.pwmCnt < inp.pwmDuty)
      let loStart := inp.pwmDuty + dead8
      let noOvLo := inp.pwmDuty <= loStart
      let hiEnd := effPeriod - dead8
      let noUfHi := dead8 <= effPeriod
      let wantLo :=
        (!wantHi) && inp.rstN && inp.pwmEn && (!faultActive) && (!wdtTripN) &&
        noOvLo && noUfHi && (loStart <= st.pwmCnt) && (st.pwmCnt < hiEnd)
      let nxt : SafeGuardState.qtype :=
        { pwmCnt := pwmCntN, pwmHiQ := wantHi, pwmLoQ := wantLo
        , wdtCnt := wdtCntN, wdtTripped := wdtTripN }
      let out : SafeGuardOut.qtype :=
        { pwmHi := outHi, pwmLo := outLo, wdtRstReq := st.wdtTripped
        , safeClamped := faultActive }
      (nxt, out))

/-- `SafeGuard` sequential Quartz module (`30`-bit input, `19`-FF state, `4`-bit output).
Synchronous active-low reset `rstN = 0` zeroes all `19` flip-flops; hardware `faultIn = 1` or
latched `wdtTripped = 1` immediately clamps both complementary PWM outputs low. -/
def qSafeGuard : QSeqModule SafeGuardIn.qtype SafeGuardState.qtype SafeGuardOut.qtype where
  name := "tiny_safeguard"
  initState := .undef SafeGuardState.qtype
  step := fun {_var _fn} => qSafeGuardStep

/-! ## 2. PHOAS Well-Formedness & Safety Proofs (`<= std3`) -/

theorem qSafeGuard_wf : qSafeGuard.Wf :=
  QSeqModule.wf_of_roundtrip qSafeGuard rfl (fun _ _ => rfl)

theorem safeGuardState_noPadding : SafeGuardState.qtype.hasNoPadding = true := rfl

theorem safeGuard_sizes :
    SafeGuardIn.qtype.size = 30 ∧
    SafeGuardState.qtype.size = 19 ∧
    SafeGuardOut.qtype.size = 4 :=
  ⟨rfl, rfl, rfl⟩

private theorem bv1_and_right_isZero_ne (a b c : BitVec 1) :
    ¬ (a &&& c = 1#1 ∧ b &&& (BitVec.ofBool (a == 0#1) &&& c) = 1#1) := by
  revert a b c; decide

private theorem bv1_and_isZero_ne (a b : BitVec 1) :
    ¬ (a = 1#1 ∧ b &&& BitVec.ofBool (a == 0#1) = 1#1) := by
  revert a b; decide

private theorem bv1_fault_clamp (pH pL wt : BitVec 1) :
    (pH &&& BitVec.ofBool ((1#1 ||| wt) == 0#1)) = 0#1 ∧
    (pL &&& (BitVec.ofBool (pH == 0#1) &&& BitVec.ofBool ((1#1 ||| wt) == 0#1))) = 0#1 ∧
    (1#1 ||| wt) = 1#1 := by
  revert pH pL wt; decide

private theorem bv1_trip_clamp (pH pL flt : BitVec 1) :
    (pH &&& BitVec.ofBool ((flt ||| 1#1) == 0#1)) = 0#1 ∧
    (pL &&& (BitVec.ofBool (pH == 0#1) &&& BitVec.ofBool ((flt ||| 1#1) == 0#1))) = 0#1 ∧
    (flt ||| 1#1) = 1#1 := by
  revert pH pL flt; decide

/-- Unconditional anti-shoot-through theorem (`∀ st inp`, including arbitrary power-on `.undef`). -/
theorem safeGuard_never_shootThrough (st : SafeGuardState) (inp : SafeGuardIn) :
    let res := qSafeGuard.stepFn st.toQ inp.toQ
    let out := SafeGuardOut.ofQ res.2
    ¬ (out.pwmHi = 1#1 ∧ out.pwmLo = 1#1) := by
  change ¬ (st.pwmHiQ &&& BitVec.ofBool ((inp.faultIn ||| st.wdtTripped) == 0#1) = 1#1 ∧
    st.pwmLoQ &&& (BitVec.ofBool (st.pwmHiQ == 0#1) &&&
      BitVec.ofBool ((inp.faultIn ||| st.wdtTripped) == 0#1)) = 1#1)
  exact bv1_and_right_isZero_ne _ _ _

theorem safeGuard_fault_clamps_immediately (st : SafeGuardState) (inp : SafeGuardIn)
    (hFlt : inp.faultIn = 1#1) :
    let res := qSafeGuard.stepFn st.toQ inp.toQ
    let out := SafeGuardOut.ofQ res.2
    out.pwmHi = 0#1 ∧ out.pwmLo = 0#1 ∧ out.safeClamped = 1#1 := by
  change (st.pwmHiQ &&& BitVec.ofBool ((inp.faultIn ||| st.wdtTripped) == 0#1)) = 0#1 ∧
    (st.pwmLoQ &&& (BitVec.ofBool (st.pwmHiQ == 0#1) &&&
      BitVec.ofBool ((inp.faultIn ||| st.wdtTripped) == 0#1))) = 0#1 ∧
    (inp.faultIn ||| st.wdtTripped) = 1#1
  rw [hFlt]
  exact bv1_fault_clamp _ _ _

theorem safeGuard_wdt_trip_clamps_immediately (st : SafeGuardState) (inp : SafeGuardIn)
    (hTrip : st.wdtTripped = 1#1) :
    let res := qSafeGuard.stepFn st.toQ inp.toQ
    let out := SafeGuardOut.ofQ res.2
    out.pwmHi = 0#1 ∧ out.pwmLo = 0#1 ∧ out.wdtRstReq = 1#1 ∧ out.safeClamped = 1#1 := by
  change (st.pwmHiQ &&& BitVec.ofBool ((inp.faultIn ||| st.wdtTripped) == 0#1)) = 0#1 ∧
    (st.pwmLoQ &&& (BitVec.ofBool (st.pwmHiQ == 0#1) &&&
      BitVec.ofBool ((inp.faultIn ||| st.wdtTripped) == 0#1))) = 0#1 ∧
    st.wdtTripped = 1#1 ∧
    (inp.faultIn ||| st.wdtTripped) = 1#1
  rw [hTrip]
  have ⟨h1, h2, h3⟩ := bv1_trip_clamp st.pwmHiQ st.pwmLoQ inp.faultIn
  exact ⟨h1, h2, rfl, h3⟩

theorem safeGuard_wdt_trip_latches (st : SafeGuardState) (inp : SafeGuardIn)
    (hRst : inp.rstN = 1#1) (hTrip : st.wdtTripped = 1#1) :
    let res := qSafeGuard.stepFn st.toQ inp.toQ
    let nxt := SafeGuardState.ofQ res.1
    nxt.wdtTripped = 1#1 := by
  rcases st with ⟨pc, ph, pl, wc, wt⟩
  rcases inp with ⟨rn, flt, pe, per, dut, dead, we, wp, wlo, whi⟩
  dsimp only at hRst hTrip ⊢
  subst hRst; subst hTrip
  rfl

private theorem bv1_isZero_and_ne (a b : BitVec 1) :
    ¬ (a = 1#1 ∧ BitVec.ofBool (a == 0#1) &&& b = 1#1) := by
  revert a b; decide

theorem safeGuard_next_mutex (st : SafeGuardState) (inp : SafeGuardIn) :
    let res := qSafeGuard.stepFn st.toQ inp.toQ
    let nxt := SafeGuardState.ofQ res.1
    ¬ (nxt.pwmHiQ = 1#1 ∧ nxt.pwmLoQ = 1#1) := by
  rcases st with ⟨pc, ph, pl, wc, wt⟩
  rcases inp with ⟨rn, flt, pe, per, dut, dead, we, wp, wlo, whi⟩
  exact bv1_isZero_and_ne _ _

private theorem bv1_reset_ite_zero (x y : BitVec 1) (c : Bool) (v : BitVec 8) :
    (if ((BitVec.ofBool ((0#1 : BitVec 1) == 0#1) ||| (x ||| y)) != 0#1) = true then 0#8
     else if c = true then 0#8 else v) = 0#8 := by
  have h1 : (BitVec.ofBool ((0#1 : BitVec 1) == 0#1) ||| (x ||| y)) = 1#1 := by
    revert x y; decide
  rw [h1]; rfl

theorem safeGuard_reset_clears (st : SafeGuardState) (inp : SafeGuardIn)
    (hRst : inp.rstN = 0#1) :
    let res := qSafeGuard.stepFn st.toQ inp.toQ
    let nxt := SafeGuardState.ofQ res.1
    nxt.pwmCnt = 0#8 ∧ nxt.pwmHiQ = 0#1 ∧ nxt.pwmLoQ = 0#1 ∧
    nxt.wdtCnt = 0#8 ∧ nxt.wdtTripped = 0#1 := by
  rcases st with ⟨pc, ph, pl, wc, wt⟩
  rcases inp with ⟨rn, flt, pe, per, dut, dead, we, wp, wlo, whi⟩
  dsimp only at hRst ⊢
  subst hRst
  have hAnd0 : ∀ x : BitVec 1, (0#1 &&& x) = 0#1 := by decide
  have hAnd0r : ∀ x y : BitVec 1, (x &&& (0#1 &&& y)) = 0#1 := by decide
  refine ⟨bv1_reset_ite_zero _ _ _ _, hAnd0 _, hAnd0r _ _, rfl, rfl⟩

/-! ## 3. Modular `W2AG` v1 Word-Level Package & Synthesizable Verilog-2001 Emission -/

def safeGuardModFn : ModWordFn := flattenModQSeq [] qSafeGuard

def safeGuardModPkg : ModWordPkg := { fns := #[safeGuardModFn] }

theorem safeGuardModPkg_calleesOk :
    CalleesOk safeGuardModPkg 0 [] (qSafeGuard.step QType.interp QType.interpFn) := by
  simp [CalleesOk]

/-- Synthesizable Verilog-2001 source for `tiny_safeguard` (`30`-bit named inputs, `19` FFs,
`4`-bit named outputs). -/
def safeGuardVerilog2001 : String :=
  emitModWordPkgSeqVerilog "tiny_safeguard" safeGuardModPkg
    SafeGuardIn.qtype.size SafeGuardState.qtype.size SafeGuardOut.qtype.size
    (structPortSlices SafeGuardIn.qtype "in_bus")
    (structPortSlices SafeGuardOut.qtype "out_bus")

#assert_std3 qSafeGuard_wf
#assert_std3 safeGuardState_noPadding
#assert_std3 safeGuard_sizes
#assert_std3 safeGuard_never_shootThrough
#assert_std3 safeGuard_fault_clamps_immediately
#assert_std3 safeGuard_wdt_trip_clamps_immediately
#assert_std3 safeGuard_wdt_trip_latches
#assert_std3 safeGuard_next_mutex
#assert_std3 safeGuard_reset_clears
#assert_std3 safeGuardModPkg_calleesOk

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Ip.SafeGuard
