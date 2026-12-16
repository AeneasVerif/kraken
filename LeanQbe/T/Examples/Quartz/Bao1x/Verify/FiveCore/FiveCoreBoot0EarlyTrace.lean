/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0EarlySeg1
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0EarlySeg2
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0EarlySeg3
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0EarlySeg4
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Concrete `v0.10.0` `bao1x-boot0.img` Early-Init Trace (`0x6000_0000 → 0x6000_44b4`)
(`FiveCoreBoot0EarlyTrace`)

Strictly Tier-0 (`<= std3`, `[propext, Classical.choice, Quot.sound]`, zero
`sorry`/`native_decide`/`bv_decide`/`axiom`/`unsafe`):
1. `fiveCore_earlyInit_trace`: composes parallel segments `EarlySeg1..4` across all `1,666,159`
   instructions of `v0.10.0` `bao1x-boot0.img` from POR reset `fiveCoreRealBootEntryState x`
   (`pc = 0x6000_0000`) to `stEarlyEnd` (`pc = 0x6000_44b4`), matching `earlyEndFSnap`.
2. `fiveCore_earlyInitGlueRun`: constructively inhabits `Boot0.EarlyInitGlueRun` and proves
   `boot0EarlyInitEndState ... hGlue = w.stEarlyEnd` under any causally extended `envFinal`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

/-- Bundled witness of all 13 real-boot `early_init` checkpoints (`0x6000_0000 → 0x6000_44b4`). -/
public structure EarlyInitTraceWitness (env : MmioEnv 32) (x : BitVec 32) where
  stCu       : MmioState 32
  stB1       : MmioState 32
  stClk      : MmioState 32
  stB2       : MmioState 32
  stIrq1     : MmioState 32
  stB3       : MmioState 32
  stIrq2     : MmioState 32
  stB4       : MmioState 32
  stTim      : MmioState 32
  stB5       : MmioState 32
  stHash     : MmioState 32
  stB6       : MmioState 32
  stEarlyEnd : MmioState 32
  -- Exact step chains with single-visit avoidance
  h0ToCu     : Boot0StepsAvoids env (fun p => earlyAvoidAll p = true) 1574236
                 (fiveCoreRealBootEntryState x) stCu
  hCuToB1    : Boot0Steps env 14144 stCu stB1
  hCuToB1Av  : ∀ j, 0 < j → j < 14144 → ∀ sj, Boot0Steps env j stCu sj →
                 earlyAvoidAll (pc32 sj) = true
  hB1ToClk   : Boot0StepsAvoids env (fun p => earlyAvoidAll p = true) 40182 stB1 stClk
  hClkToB2   : Boot0Steps env 12468 stClk stB2
  hClkToB2Av : ∀ j, 0 < j → j < 12468 → ∀ sj, Boot0Steps env j stClk sj →
                 earlyAvoidAll (pc32 sj) = true
  hB2ToIrq1  : Boot0StepsAvoids env (fun p => earlyAvoidAll p = true) 348 stB2 stIrq1
  hIrq1ToB3  : Boot0StepsAvoids env (fun p => earlyAvoidAll p = true) 481 stIrq1 stB3
  hB3ToIrq2  : Boot0StepsAvoids env (fun p => earlyAvoidAll p = true) 19 stB3 stIrq2
  hIrq2ToB4  : Boot0StepsAvoids env (fun p => earlyAvoidAll p = true) 258 stIrq2 stB4
  hB4ToTim   : Boot0StepsAvoids env (fun p => earlyAvoidAll p = true) 8 stB4 stTim
  hTimToB5   : Boot0StepsAvoids env (fun p => earlyAvoidAll p = true) 3 stTim stB5
  hB5ToHash  : Boot0StepsAvoids env (fun p => earlyAvoidAll p = true) 19915 stB5 stHash
  hHashToB6  : Boot0Steps env 4082 stHash stB6
  hHashToB6Av : ∀ j, 0 < j → j < 4082 → ∀ sj, Boot0Steps env j stHash sj →
                  earlyAvoidAll (pc32 sj) = true
  hB6ToEnd   : Boot0StepsAvoids env (fun p => earlyAvoidAll p = true) 15 stB6 stEarlyEnd
  -- Checkpoint PCs, registers, layouts, & IRQ CSR preservation
  hPcCu      : stCu.mach.pc = pc64 0x6000_2c18#32
  hPcB1      : stB1.mach.pc = pc64 0x6000_2f18#32
  hS10B1     : stB1.mach.data.regs.get .s10 = 0x0f1f#32
  hInvB1     : FiveCoreRealMemInv x stB1.mach.data.dmem
  hPcClk     : stClk.mach.pc = pc64 0x6000_3344#32
  hPcB2      : stB2.mach.pc = pc64 0x6000_3674#32
  hInvB2     : FiveCoreRealMemInv x stB2.mach.data.dmem
  hPcB3      : stB3.mach.pc = pc64 0x6000_37fe#32
  hInvB3     : FiveCoreRealMemInv x stB3.mach.data.dmem
  hIrqB3     : IrqCsrsEq stIrq1.mach.data.csrs stB3.mach.data.csrs
  hPcB4      : stB4.mach.pc = pc64 0x6000_3994#32
  hS6B4      : stB4.mach.data.regs.get .s6 = HW_TIMER0_BASE
  hA5B4      : stB4.mach.data.regs.get .a5 = HW_TIMER0_BASE
  hA0B4      : stB4.mach.data.regs.get .a0 = 1#32
  hA2B4      : stB4.mach.data.regs.get .a2 = 0x0005_5000#32
  hInvB4     : FiveCoreRealMemInv x stB4.mach.data.dmem
  hIrqB4     : IrqCsrsEq stIrq2.mach.data.csrs stB4.mach.data.csrs
  hPcB5      : stB5.mach.pc = pc64 0x6000_3b16#32
  hSpB5      : stB5.mach.data.regs.get .sp = 0x611f_f9cc#32
  hInvB5     : FiveCoreRealMemInv x stB5.mach.data.dmem
  hIrqB5     : IrqCsrsEq stTim.mach.data.csrs stB5.mach.data.csrs
  hPcHash    : stHash.mach.pc = pc64 0x6000_3eb4#32
  hPcB6      : stB6.mach.pc = pc64 0x6000_4404#32
  hInvB6     : FiveCoreRealMemInv x stB6.mach.data.dmem
  hIrqB6     : IrqCsrsEq stHash.mach.data.csrs stB6.mach.data.csrs
  -- Final end-state invariants & snapshot match
  hInvEnd    : FiveCoreRealMemInv x stEarlyEnd.mach.data.dmem
  hNsEnd     : NonSramEq (fiveCoreRealBootEntryState x).mach.data.dmem stEarlyEnd.mach.data.dmem
  hNoBioEnd  : Boot0NoBioMmio (fiveCoreRealBootEntryState x) stEarlyEnd
  hMtvecEnd  : stEarlyEnd.mach.data.csrs.mtvec = 0x6000_22ce#32
  hSnapEnd   : FStateMatches 0 earlyEndFSnap stEarlyEnd

/-- **Full Concrete Early-Init Trace (`0x6000_0000 → 0x6000_44b4`, `1,666,159` steps):** -/
public theorem fiveCore_earlyInit_trace (x : BitVec 32) :
    Nonempty (EarlyInitTraceWitness earlyEnv x) := by
  obtain ⟨stCu, stB1, stClk, stMidB2, h0Cu, hCuB1, hCuB1Av, hB1Clk, hClkMid, hClkMidAv,
    hPcCu, hPcB1, hS10B1, hInvB1, hPcClk, hInvMid, hNs1, hNb1, hMMid⟩ := early_seg1_trace x
  obtain ⟨stB2, stIrq1, stB3, stIrq2, stB4, stTim, stB5, hMidB2, hB2I1, hI1B3, hB3I2, hI2B4,
    hB4Tim, hTimB5, hPcB2, hInvB2, hPcB3, hInvB3, hIrqB3, hPcB4, hS6B4, hA5B4, hA0B4, hA2B4,
    hInvB4, hIrqB4, hPcB5, hSpB5, hInvB5, hIrqB5, hMtB5, hNs2, hNb2, hMB5⟩ :=
    early_seg2_trace x hInvMid hMMid
  obtain ⟨stMidH2, hB5MidH2, hInvMidH2, hNs3, hNb3, hMtMidH2, hMMidH2⟩ :=
    early_seg3_trace x hInvB5 hMB5
  obtain ⟨stHash, stB6, stEnd, hMidH2Hash, hHashB6, hHashB6Av, hB6End, hPcHash, hPcB6, hInvB6,
    hIrqB6, hInvEnd, hNs4, hNb4, hMtEnd, hMEnd⟩ := early_seg4_trace x hInvMidH2 hMMidH2
  have hClkB2 : Boot0Steps earlyEnv 12468 stClk stB2 :=
    boot0Steps_trans hClkMid hMidB2.1
  have hClkB2Av : ∀ j, 0 < j → j < 12468 → ∀ sj, Boot0Steps earlyEnv j stClk sj →
      earlyAvoidAll (pc32 sj) = true := by
    intro j hj1 hjLt sj hSj
    by_cases h1 : j < 6234
    · exact hClkMidAv j hj1 h1 sj hSj
    · exact hMidB2.2 (j - 6234) (by omega) sj (boot0Steps_suffix_of_le hClkMid hSj (by omega))
  have hB5Hash : Boot0StepsAvoids earlyEnv (fun p => earlyAvoidAll p = true) 19915 stB5 stHash :=
    early_cast_av (m := 19915) (by decide) (early_trans_av hB5MidH2 hMidH2Hash)
  have h0ToMid : Boot0Steps earlyEnv (1574236 + (14144 + (40182 + 6234)))
      (fiveCoreRealBootEntryState x) stMidB2 :=
    boot0Steps_trans h0Cu.1 (boot0Steps_trans hCuB1 (boot0Steps_trans hB1Clk.1 hClkMid))
  have hMidToB5 :
      Boot0Steps earlyEnv (6234 + (348 + (481 + (19 + (258 + (8 + 3)))))) stMidB2 stB5 :=
    boot0Steps_trans hMidB2.1 (boot0Steps_trans hB2I1.1 (boot0Steps_trans hI1B3.1
      (boot0Steps_trans hB3I2.1 (boot0Steps_trans hI2B4.1 (boot0Steps_trans hB4Tim.1 hTimB5.1)))))
  have hMidH2ToEnd : Boot0Steps earlyEnv (6639 + (4082 + 15)) stMidH2 stEnd :=
    boot0Steps_trans hMidH2Hash.1 (boot0Steps_trans hHashB6 hB6End.1)
  have hB5ToEnd : Boot0Steps earlyEnv (13276 + (6639 + (4082 + 15))) stB5 stEnd :=
    boot0Steps_trans hB5MidH2.1 hMidH2ToEnd
  exact ⟨
    { stCu := stCu, stB1 := stB1, stClk := stClk, stB2 := stB2, stIrq1 := stIrq1,
      stB3 := stB3, stIrq2 := stIrq2, stB4 := stB4, stTim := stTim, stB5 := stB5,
      stHash := stHash, stB6 := stB6, stEarlyEnd := stEnd,
      h0ToCu := h0Cu, hCuToB1 := hCuB1, hCuToB1Av := hCuB1Av, hB1ToClk := hB1Clk,
      hClkToB2 := hClkB2, hClkToB2Av := hClkB2Av, hB2ToIrq1 := hB2I1, hIrq1ToB3 := hI1B3,
      hB3ToIrq2 := hB3I2, hIrq2ToB4 := hI2B4, hB4ToTim := hB4Tim, hTimToB5 := hTimB5,
      hB5ToHash := hB5Hash, hHashToB6 := hHashB6, hHashToB6Av := hHashB6Av, hB6ToEnd := hB6End,
      hPcCu := hPcCu, hPcB1 := hPcB1, hS10B1 := hS10B1, hInvB1 := hInvB1, hPcClk := hPcClk,
      hPcB2 := hPcB2, hInvB2 := hInvB2, hPcB3 := hPcB3, hInvB3 := hInvB3, hIrqB3 := hIrqB3,
      hPcB4 := hPcB4, hS6B4 := hS6B4, hA5B4 := hA5B4, hA0B4 := hA0B4, hA2B4 := hA2B4,
      hInvB4 := hInvB4, hIrqB4 := hIrqB4, hPcB5 := hPcB5, hSpB5 := hSpB5, hInvB5 := hInvB5,
      hIrqB5 := hIrqB5, hPcHash := hPcHash, hPcB6 := hPcB6, hInvB6 := hInvB6, hIrqB6 := hIrqB6,
      hInvEnd := hInvEnd,
      hNsEnd := nonSramEq_trans hNs1 (nonSramEq_trans hNs2 (nonSramEq_trans hNs3 hNs4)),
      hNoBioEnd := boot0NoBioMmio_trans_steps h0ToMid (boot0Steps_trans hMidToB5 hB5ToEnd) hNb1
        (boot0NoBioMmio_trans_steps hMidToB5 hB5ToEnd hNb2
          (boot0NoBioMmio_trans_steps hB5MidH2.1 hMidH2ToEnd hNb3 hNb4)),
      hMtvecEnd := hMtEnd.trans (hMtMidH2.trans hMtB5),
      hSnapEnd := hMEnd }⟩

/-! ## Constructive `EarlyInitGlueRun` Inhabitation & `boot0EarlyInitEndState` Equality -/

private theorem early_lift_steps {env : MmioEnv 32} {n : Nat} {s0 s1 : MmioState 32}
    (hS : Boot0Steps earlyEnv n s0 s1) (hTick : s1.tick ≤ 1666159)
    (hAg : ∀ t < 1666159, ∀ addr w, env.mmioRead t addr w = earlyEnv.mmioRead t addr w)
    (hMip : env.extMip = earlyEnv.extMip) : Boot0Steps env n s0 s1 := by
  have hTk := boot0Steps_tick_eq hS
  exact boot0Steps_env_agree_lt hS
    (fun t _ ht => funext fun addr => funext fun w => hAg t (by omega) addr w)
    (fun t _ _ => congrFun hMip t)

private theorem early_lift_av {env : MmioEnv 32} {P : BitVec 32 → Prop} {n : Nat}
    {s0 s1 : MmioState 32}
    (hAv : Boot0StepsAvoids earlyEnv P n s0 s1) (hTick : s1.tick ≤ 1666159)
    (hAg : ∀ t < 1666159, ∀ addr w, env.mmioRead t addr w = earlyEnv.mmioRead t addr w)
    (hMip : env.extMip = earlyEnv.extMip) : Boot0StepsAvoids env P n s0 s1 := by
  have hTk := boot0Steps_tick_eq hAv.1
  refine ⟨early_lift_steps hAv.1 hTick hAg hMip, fun j hj sj hSj => hAv.2 j hj sj ?_⟩
  exact boot0Steps_env_agree_lt hSj
    (fun t _ ht => funext fun addr => funext fun w => (hAg t (by omega) addr w).symm)
    (fun t _ _ => (congrFun hMip t).symm)

private theorem early_steps_cast {env : MmioEnv 32} {n m : Nat} {s0 s1 : MmioState 32}
    (hEq : n = m) (h : Boot0Steps env n s0 s1) : Boot0Steps env m s0 s1 := hEq ▸ h

private theorem early_sub_eq {j a b : Nat} (h : j = a + b) : j - a = b := by omega
private theorem early_sub_sub_eq {j a b c : Nat} (h : j - a = b + c) : j - a - b = c := by omega

private theorem early_avoidAll_ne (p : BitVec 32) (h : earlyAvoidAll p = true) :
    p ≠ 0x6000_2c18#32 ∧ p ≠ 0x6000_3344#32 ∧ p ≠ 0x6000_3eb4#32 ∧ p ≠ 0x6000_44b4#32 := by
  unfold earlyAvoidAll at h
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- **Constructive `EarlyInitGlueRun` Inhabitation & Exact End-State Equality (`<= std3`):**
Takes the 6 `Boot0EarlyInitProof.earlyInitAfter*_spec` + `boot0EarlyInitEndState_spec` facts
(which collapse to zero extra args once those 6 `_spec` theorems are public on `main`). -/
public theorem fiveCore_earlyInitGlueRun_of_specs {envFinal : MmioEnv 32} {x : BitVec 32}
    (w : EarlyInitTraceWitness earlyEnv x)
    (hNd : EnvNonDigestEq envFinal fiveCoreBaseEnv)
    (hAg : ∀ t < 1666159, ∀ addr w, envFinal.mmioRead t addr w = earlyEnv.mmioRead t addr w)
    {nPost : Nat} {sHalt : MmioState 32}
    (hPost : Boot0Steps envFinal nPost w.stEarlyEnd sHalt)
    (hPostAv : ∀ j, 0 < j → j ≤ nPost → ∀ sj, Boot0Steps envFinal j w.stEarlyEnd sj →
      earlyAvoidAll (pc32 sj) = true)
    (hHalt : sHalt.mach.pc = pc64 BOOT1_START)
    (hSpecCu :
      let st0 := fiveCoreRealBootEntryState x
      let hInv0 := (fiveCoreRealBootDmem_inv x).1
      let stCu :=
        earlyInitAfterCoreUser envFinal st0 (fiveCoreEnv_duartReady hNd) rfl hInv0.1 hInv0.2.1
      (∃ n, Boot0Steps envFinal n st0 stCu) ∧ stCu.mach.pc = pc64 0x6000_2c18#32)
    (hSpecClk :
      let stClk := earlyInitAfterClock envFinal w.stB1 w.hPcB1 w.hS10B1 w.hInvB1.1 w.hInvB1.2.1
        (fiveCoreEnv_timer0Pending hNd) (fiveCoreEnv_pllLock hNd)
      (∃ n, Boot0Steps envFinal n w.stB1 stClk) ∧ stClk.mach.pc = pc64 0x6000_3344#32)
    (hSpecI1 : Boot0Steps envFinal 348 w.stB2
      (earlyInitAfterIrq1 envFinal w.stB2 w.hPcB2 w.hInvB2.1))
    (hSpecI2 : Boot0Steps envFinal 19 w.stB3
      (earlyInitAfterIrq2 envFinal w.stB3 w.hPcB3 w.hInvB3.1))
    (hSpecTim : Boot0Steps envFinal 8 w.stB4
      (earlyInitAfterTimer0 envFinal w.stB4 w.hPcB4 w.hS6B4 w.hA5B4 w.hA0B4 w.hA2B4 w.hInvB4.1))
    (hSpecHash :
      have hSpAlB5 : (w.stB5.mach.data.regs.get .sp).toNat % 4 = 0 := by rw [w.hSpB5]; decide
      have hSpanB5 : InSramSpan (w.stB5.mach.data.regs.get .sp) 32 := by
        rw [w.hSpB5]; exact ⟨by decide, by decide⟩
      let stHash := earlyInitAfterHash envFinal w.stB5 (fiveCoreEnv_combohashDone hNd) w.hPcB5
        hSpAlB5 hSpanB5 w.hInvB5.1 w.hInvB5.2.1
      (∃ n, Boot0Steps envFinal n w.stB5 stHash) ∧ stHash.mach.pc = pc64 0x6000_3eb4#32)
    (hSpecEnd : ∀ hGlue,
      let st0 := fiveCoreRealBootEntryState x
      let hInv0 := (fiveCoreRealBootDmem_inv x).1
      let stEnd := boot0EarlyInitEndState envFinal st0
        (fiveCoreEnv_duartReady hNd) (fiveCoreEnv_timer0Pending hNd)
        (fiveCoreEnv_pllLock hNd) (fiveCoreEnv_combohashDone hNd) rfl hInv0.1 hInv0.2.1 hGlue
      (∃ n, Boot0Steps envFinal n st0 stEnd) ∧ stEnd.mach.pc = pc64 0x6000_44b4#32) :
    let st0 := fiveCoreRealBootEntryState x
    let hInv0 := (fiveCoreRealBootDmem_inv x).1
    ∃ hGlue : EarlyInitGlueRun envFinal st0
        (fiveCoreEnv_duartReady hNd) (fiveCoreEnv_timer0Pending hNd)
        (fiveCoreEnv_pllLock hNd) (fiveCoreEnv_combohashDone hNd)
        rfl hInv0.1 hInv0.2.1,
      boot0EarlyInitEndState envFinal st0
        (fiveCoreEnv_duartReady hNd) (fiveCoreEnv_timer0Pending hNd)
        (fiveCoreEnv_pllLock hNd) (fiveCoreEnv_combohashDone hNd)
        rfl hInv0.1 hInv0.2.1 hGlue = w.stEarlyEnd ∧
      Boot0Steps envFinal 1666159 st0 w.stEarlyEnd := by
  intro st0 hInv0
  have hMip : envFinal.extMip = earlyEnv.extMip := hNd.1
  have hPcEnd : w.stEarlyEnd.mach.pc = pc64 0x6000_44b4#32 := w.hSnapEnd.2.1
  have hT_Cu   : w.stCu.tick = 1574236 := by
    simpa [st0, fiveCoreRealBootEntryState] using boot0Steps_tick_eq w.h0ToCu.1
  have hT_B1   : w.stB1.tick = 1588380 := by have := boot0Steps_tick_eq w.hCuToB1; omega
  have hT_Clk  : w.stClk.tick = 1628562 := by have := boot0Steps_tick_eq w.hB1ToClk.1; omega
  have hT_B2   : w.stB2.tick = 1641030 := by have := boot0Steps_tick_eq w.hClkToB2; omega
  have hT_I1   : w.stIrq1.tick = 1641378 := by have := boot0Steps_tick_eq w.hB2ToIrq1.1; omega
  have hT_B3   : w.stB3.tick = 1641859 := by have := boot0Steps_tick_eq w.hIrq1ToB3.1; omega
  have hT_I2   : w.stIrq2.tick = 1641878 := by have := boot0Steps_tick_eq w.hB3ToIrq2.1; omega
  have hT_B4   : w.stB4.tick = 1642136 := by have := boot0Steps_tick_eq w.hIrq2ToB4.1; omega
  have hT_Tim  : w.stTim.tick = 1642144 := by have := boot0Steps_tick_eq w.hB4ToTim.1; omega
  have hT_B5   : w.stB5.tick = 1642147 := by have := boot0Steps_tick_eq w.hTimToB5.1; omega
  have hT_Hash : w.stHash.tick = 1662062 := by have := boot0Steps_tick_eq w.hB5ToHash.1; omega
  have hT_B6   : w.stB6.tick = 1666144 := by have := boot0Steps_tick_eq w.hHashToB6; omega
  have hT_End  : w.stEarlyEnd.tick = 1666159 := by have := boot0Steps_tick_eq w.hB6ToEnd.1; omega
  have l0Cu   := early_lift_av w.h0ToCu (by omega) hAg hMip
  have lCuB1  := early_lift_steps w.hCuToB1 (by omega) hAg hMip
  have lB1Clk := early_lift_av w.hB1ToClk (by omega) hAg hMip
  have lClkB2 := early_lift_steps w.hClkToB2 (by omega) hAg hMip
  have lB2I1  := early_lift_av w.hB2ToIrq1 (by omega) hAg hMip
  have lI1B3  := early_lift_av w.hIrq1ToB3 (by omega) hAg hMip
  have lB3I2  := early_lift_av w.hB3ToIrq2 (by omega) hAg hMip
  have lI2B4  := early_lift_av w.hIrq2ToB4 (by omega) hAg hMip
  have lB4Tim := early_lift_av w.hB4ToTim (by omega) hAg hMip
  have lTimB5 := early_lift_av w.hTimToB5 (by omega) hAg hMip
  have lB5H   := early_lift_av w.hB5ToHash (by omega) hAg hMip
  have lHB6   := early_lift_steps w.hHashToB6 (by omega) hAg hMip
  have lB6End := early_lift_av w.hB6ToEnd (by omega) hAg hMip
  have hAv1 : ∀ {n1 n2 : Nat} {a b c : MmioState 32},
      Boot0Steps envFinal n1 a b →
      (∀ j, 0 < j → j ≤ n1 → ∀ sj, Boot0Steps envFinal j a sj → earlyAvoidAll (pc32 sj) = true) →
      Boot0Steps envFinal n2 b c →
      (∀ j, 0 < j → j ≤ n2 → ∀ sj, Boot0Steps envFinal j b sj → earlyAvoidAll (pc32 sj) = true) →
      ∀ j, 0 < j → j ≤ n1 + n2 → ∀ sj, Boot0Steps envFinal j a sj →
        earlyAvoidAll (pc32 sj) = true := by
    intro n1 n2 a b c h1 hAvA h2 hAvB j hj1 hjLe sj hSj
    by_cases hLe1 : j ≤ n1
    · exact hAvA j hj1 hLe1 sj hSj
    · exact hAvB (j - n1) (by omega) (by omega) sj (boot0Steps_suffix_of_le h1 hSj (by omega))
  have hAvStep : ∀ {n : Nat} {a b : MmioState 32},
      Boot0StepsAvoids envFinal (fun p => earlyAvoidAll p = true) n a b →
      earlyAvoidAll (pc32 b) = true →
      ∀ j, 0 < j → j ≤ n → ∀ sj, Boot0Steps envFinal j a sj → earlyAvoidAll (pc32 sj) = true := by
    intro n a b hA hB j hj1 hjLe sj hSj
    by_cases hEq : j = n
    · subst hEq; rw [MmioByteSteps.deterministic hSj hA.1]; exact hB
    · exact hA.2 j (by omega) sj hSj
  have hAvLifted : ∀ {n : Nat} {a b : MmioState 32},
      Boot0Steps earlyEnv n a b → b.tick ≤ 1666159 →
      (∀ j, 0 < j → j < n → ∀ sj, Boot0Steps earlyEnv j a sj → earlyAvoidAll (pc32 sj) = true) →
      earlyAvoidAll (pc32 b) = true →
      ∀ j, 0 < j → j ≤ n → ∀ sj, Boot0Steps envFinal j a sj → earlyAvoidAll (pc32 sj) = true := by
    intro n a b hS hTk hAvE hB j hj1 hjLe sj hSj
    have hTkA := boot0Steps_tick_eq hS
    by_cases hEq : j = n
    · subst hEq; rw [MmioByteSteps.deterministic hSj (early_lift_steps hS hTk hAg hMip)]; exact hB
    · exact hAvE j hj1 (by omega) sj (boot0Steps_env_agree_lt hSj
        (fun t _ ht => funext fun addr => funext fun w => (hAg t (by omega) addr w).symm)
        (fun t _ _ => (congrFun hMip t).symm))
  have hPcB1Av : earlyAvoidAll (pc32 w.stB1) = true := by
    unfold pc32; rw [w.hPcB1, cw_pc64_to32]; decide
  have hPcB2Av : earlyAvoidAll (pc32 w.stB2) = true := by
    unfold pc32; rw [w.hPcB2, cw_pc64_to32]; decide
  have hPcI1Av : earlyAvoidAll (pc32 w.stIrq1) = true := lI1B3.2 0 (by decide) w.stIrq1 (.refl _)
  have hPcB3Av : earlyAvoidAll (pc32 w.stB3) = true := by
    unfold pc32; rw [w.hPcB3, cw_pc64_to32]; decide
  have hPcI2Av : earlyAvoidAll (pc32 w.stIrq2) = true := lI2B4.2 0 (by decide) w.stIrq2 (.refl _)
  have hPcB4Av : earlyAvoidAll (pc32 w.stB4) = true := by
    unfold pc32; rw [w.hPcB4, cw_pc64_to32]; decide
  have hPcTimAv : earlyAvoidAll (pc32 w.stTim) = true := lTimB5.2 0 (by decide) w.stTim (.refl _)
  have hPcB5Av : earlyAvoidAll (pc32 w.stB5) = true := by
    unfold pc32; rw [w.hPcB5, cw_pc64_to32]; decide
  have hPcB6Av : earlyAvoidAll (pc32 w.stB6) = true := by
    unfold pc32; rw [w.hPcB6, cw_pc64_to32]; decide
  have hHashToEnd := boot0Steps_trans lHB6 lB6End.1
  have hHashToHalt := boot0Steps_trans hHashToEnd hPost
  have hHashPostAv : ∀ j, 0 < j → j ≤ 4082 + 15 + nPost → ∀ sj,
      Boot0Steps envFinal j w.stHash sj → pc32 sj ≠ 0x6000_3eb4#32 := by
    intro j hj1 hjLe sj hSj
    by_cases h1 : j ≤ 4082
    · exact (early_avoidAll_ne _
        (hAvLifted w.hHashToB6 (by omega) w.hHashToB6Av hPcB6Av j hj1 h1 sj hSj)).2.2.1
    · by_cases h2 : j ≤ 4082 + 15
      · have hR := boot0Steps_suffix_of_le lHB6 hSj (by omega)
        by_cases hEq : j = 4082 + 15
        · have hSE := MmioByteSteps.deterministic
            (show Boot0Steps envFinal 15 w.stB6 sj by simpa [hEq] using hR) lB6End.1
          rw [hSE]; unfold pc32; rw [hPcEnd, cw_pc64_to32]; decide
        · exact (early_avoidAll_ne _ (lB6End.2 (j - 4082) (by omega) sj hR)).2.2.1
      · exact (early_avoidAll_ne _ (hPostAv (j - (4082 + 15)) (by omega) (by omega) sj
          (boot0Steps_suffix_of_le hHashToEnd hSj (by omega)))).2.2.1
  have hClkToHash := boot0Steps_trans lClkB2 (boot0Steps_trans lB2I1.1 (boot0Steps_trans lI1B3.1
    (boot0Steps_trans lB3I2.1 (boot0Steps_trans lI2B4.1 (boot0Steps_trans lB4Tim.1
      (boot0Steps_trans lTimB5.1 lB5H.1))))))
  have hClkToHalt := boot0Steps_trans hClkToHash hHashToHalt
  have hClkToB5 := boot0Steps_trans lClkB2 (boot0Steps_trans lB2I1.1 (boot0Steps_trans lI1B3.1
    (boot0Steps_trans lB3I2.1 (boot0Steps_trans lI2B4.1 (boot0Steps_trans lB4Tim.1 lTimB5.1)))))
  have hClkToB5Av : ∀ j, 0 < j → j ≤ 12468 + (348 + (481 + (19 + (258 + (8 + 3))))) → ∀ sj,
      Boot0Steps envFinal j w.stClk sj → earlyAvoidAll (pc32 sj) = true :=
    hAv1 lClkB2 (hAvLifted w.hClkToB2 (by omega) w.hClkToB2Av hPcB2Av)
      (boot0Steps_trans lB2I1.1 (boot0Steps_trans lI1B3.1 (boot0Steps_trans lB3I2.1
        (boot0Steps_trans lI2B4.1 (boot0Steps_trans lB4Tim.1 lTimB5.1)))))
      (hAv1 lB2I1.1 (hAvStep lB2I1 hPcI1Av)
        (boot0Steps_trans lI1B3.1 (boot0Steps_trans lB3I2.1
          (boot0Steps_trans lI2B4.1 (boot0Steps_trans lB4Tim.1 lTimB5.1))))
        (hAv1 lI1B3.1 (hAvStep lI1B3 hPcB3Av)
          (boot0Steps_trans lB3I2.1 (boot0Steps_trans lI2B4.1 (boot0Steps_trans lB4Tim.1 lTimB5.1)))
          (hAv1 lB3I2.1 (hAvStep lB3I2 hPcI2Av)
            (boot0Steps_trans lI2B4.1 (boot0Steps_trans lB4Tim.1 lTimB5.1))
            (hAv1 lI2B4.1 (hAvStep lI2B4 hPcB4Av)
              (boot0Steps_trans lB4Tim.1 lTimB5.1)
              (hAv1 lB4Tim.1 (hAvStep lB4Tim hPcTimAv) lTimB5.1 (hAvStep lTimB5 hPcB5Av))))))
  have hClkPostAv : ∀ j, 0 < j →
      j ≤ (12468 + (348 + (481 + (19 + (258 + (8 + (3 + 19915))))))) + (4082 + 15 + nPost) →
      ∀ sj, Boot0Steps envFinal j w.stClk sj → pc32 sj ≠ 0x6000_3344#32 := by
    intro j hj1 hjLe sj hSj
    by_cases h1 : j ≤ 12468 + (348 + (481 + (19 + (258 + (8 + 3)))))
    · exact (early_avoidAll_ne _ (hClkToB5Av j hj1 h1 sj hSj)).2.1
    · by_cases h2 : j ≤ 12468 + (348 + (481 + (19 + (258 + (8 + (3 + 19915))))))
      · have hR := boot0Steps_suffix_of_le hClkToB5 hSj (by omega)
        by_cases hEq : j = (12468 + (348 + (481 + (19 + (258 + (8 + 3)))))) + 19915
        · have hSH := MmioByteSteps.deterministic
            (early_steps_cast (early_sub_eq hEq) hR) lB5H.1
          rw [hSH]; unfold pc32; rw [w.hPcHash, cw_pc64_to32]; decide
        · exact (early_avoidAll_ne _ (lB5H.2 _ (by omega) sj hR)).2.1
      · have hR := boot0Steps_suffix_of_le hClkToHash hSj (by omega)
        by_cases h3 : j - (12468 + (348 + (481 + (19 + (258 + (8 + (3 + 19915))))))) ≤ 4082
        · exact (early_avoidAll_ne _
            (hAvLifted w.hHashToB6 (by omega) w.hHashToB6Av hPcB6Av _ (by omega) h3 sj hR)).2.1
        · by_cases h4 :
              j - (12468 + (348 + (481 + (19 + (258 + (8 + (3 + 19915))))))) ≤ 4082 + 15
          · have hR2 := boot0Steps_suffix_of_le lHB6 hR (by omega)
            by_cases hEq :
                j - (12468 + (348 + (481 + (19 + (258 + (8 + (3 + 19915))))))) = 4082 + 15
            · have hSE := MmioByteSteps.deterministic
                (early_steps_cast (early_sub_sub_eq hEq) hR2) lB6End.1
              rw [hSE]; unfold pc32; rw [hPcEnd, cw_pc64_to32]; decide
            · exact (early_avoidAll_ne _ (lB6End.2 _ (by omega) sj hR2)).2.1
          · exact (early_avoidAll_ne _ (hPostAv _ (by omega) (by omega) sj
              (boot0Steps_suffix_of_le hHashToEnd hR (by omega)))).2.1
  have hCuToClk := boot0Steps_trans lCuB1 lB1Clk.1
  have hCuToHalt := boot0Steps_trans hCuToClk hClkToHalt
  have hCuPostAv : ∀ j, 0 < j →
      j ≤ (14144 + 40182) +
        ((12468 + (348 + (481 + (19 + (258 + (8 + (3 + 19915))))))) + (4082 + 15 + nPost)) →
      ∀ sj, Boot0Steps envFinal j w.stCu sj → pc32 sj ≠ 0x6000_2c18#32 := by
    intro j hj1 hjLe sj hSj
    by_cases h1 : j ≤ 14144
    · exact (early_avoidAll_ne _
        (hAvLifted w.hCuToB1 (by omega) w.hCuToB1Av hPcB1Av j hj1 h1 sj hSj)).1
    · by_cases h2 : j ≤ 14144 + 40182
      · have hR := boot0Steps_suffix_of_le lCuB1 hSj (by omega)
        by_cases hEq : j = 14144 + 40182
        · have hSC := MmioByteSteps.deterministic
            (early_steps_cast (early_sub_eq hEq) hR) lB1Clk.1
          rw [hSC]; unfold pc32; rw [w.hPcClk, cw_pc64_to32]; decide
        · exact (early_avoidAll_ne _ (lB1Clk.2 _ (by omega) sj hR)).1
      · have hR := boot0Steps_suffix_of_le hCuToClk hSj (by omega)
        by_cases h3 : j - (14144 + 40182) ≤ 12468 + (348 + (481 + (19 + (258 + (8 + 3)))))
        · exact (early_avoidAll_ne _ (hClkToB5Av _ (by omega) h3 sj hR)).1
        · by_cases h4 :
              j - (14144 + 40182) ≤ 12468 + (348 + (481 + (19 + (258 + (8 + (3 + 19915))))))
          · have hR2 := boot0Steps_suffix_of_le hClkToB5 hR (by omega)
            by_cases hEq :
                j - (14144 + 40182) = (12468 + (348 + (481 + (19 + (258 + (8 + 3)))))) + 19915
            · have hSH := MmioByteSteps.deterministic
                (early_steps_cast (early_sub_sub_eq hEq) hR2) lB5H.1
              rw [hSH]; unfold pc32; rw [w.hPcHash, cw_pc64_to32]; decide
            · exact (early_avoidAll_ne _ (lB5H.2 _ (by omega) sj hR2)).1
          · have hR2 := boot0Steps_suffix_of_le hClkToHash hR (by omega)
            by_cases h5 :
                j - (14144 + 40182) -
                  (12468 + (348 + (481 + (19 + (258 + (8 + (3 + 19915))))))) ≤ 4082
            · exact (early_avoidAll_ne _
                (hAvLifted w.hHashToB6 (by omega) w.hHashToB6Av hPcB6Av _ (by omega) h5 sj hR2)).1
            · by_cases h6 :
                  j - (14144 + 40182) -
                    (12468 + (348 + (481 + (19 + (258 + (8 + (3 + 19915))))))) ≤ 4082 + 15
              · have hR3 := boot0Steps_suffix_of_le lHB6 hR2 (by omega)
                by_cases hEq :
                    j - (14144 + 40182) -
                      (12468 + (348 + (481 + (19 + (258 + (8 + (3 + 19915))))))) = 4082 + 15
                · have hSE := MmioByteSteps.deterministic
                    (early_steps_cast (early_sub_sub_eq hEq) hR3) lB6End.1
                  rw [hSE]; unfold pc32; rw [hPcEnd, cw_pc64_to32]; decide
                · exact (early_avoidAll_ne _ (lB6End.2 _ (by omega) sj hR3)).1
              · exact (early_avoidAll_ne _ (hPostAv _ (by omega) (by omega) sj
                  (boot0Steps_suffix_of_le hHashToEnd hR2 (by omega)))).1
  have hEqCu :
      earlyInitAfterCoreUser envFinal st0 (fiveCoreEnv_duartReady hNd) rfl hInv0.1 hInv0.2.1 =
        w.stCu := by
    rcases hSpecCu with ⟨⟨nCu, hSCu⟩, hPCu⟩
    exact (boot0Steps_unique_visit_of_avoid
      (boot0StepsAvoids_mono l0Cu fun p hp => (early_avoidAll_ne p hp).1)
      w.hPcCu hCuToHalt hCuPostAv hHalt nCu _ hSCu hPCu).2
  have hEqClk : earlyInitAfterClock envFinal w.stB1 w.hPcB1 w.hS10B1 w.hInvB1.1 w.hInvB1.2.1
      (fiveCoreEnv_timer0Pending hNd) (fiveCoreEnv_pllLock hNd) = w.stClk := by
    rcases hSpecClk with ⟨⟨nClk, hSClk⟩, hPClk⟩
    exact (boot0Steps_unique_visit_of_avoid
      (boot0StepsAvoids_mono lB1Clk fun p hp => (early_avoidAll_ne p hp).2.1)
      w.hPcClk hClkToHalt hClkPostAv hHalt nClk _ hSClk hPClk).2
  have hEqI1 : earlyInitAfterIrq1 envFinal w.stB2 w.hPcB2 w.hInvB2.1 = w.stIrq1 :=
    MmioByteSteps.deterministic hSpecI1 lB2I1.1
  have hEqI2 : earlyInitAfterIrq2 envFinal w.stB3 w.hPcB3 w.hInvB3.1 = w.stIrq2 :=
    MmioByteSteps.deterministic hSpecI2 lB3I2.1
  have hEqTim : earlyInitAfterTimer0 envFinal w.stB4 w.hPcB4 w.hS6B4 w.hA5B4 w.hA0B4 w.hA2B4
      w.hInvB4.1 = w.stTim :=
    MmioByteSteps.deterministic hSpecTim lB4Tim.1
  have hSpAlB5 : (w.stB5.mach.data.regs.get .sp).toNat % 4 = 0 := by rw [w.hSpB5]; decide
  have hSpanB5 : InSramSpan (w.stB5.mach.data.regs.get .sp) 32 := by
    rw [w.hSpB5]; exact ⟨by decide, by decide⟩
  have hEqHash : earlyInitAfterHash envFinal w.stB5 (fiveCoreEnv_combohashDone hNd) w.hPcB5
      hSpAlB5 hSpanB5 w.hInvB5.1 w.hInvB5.2.1 = w.stHash := by
    rcases hSpecHash with ⟨⟨nH, hSH⟩, hPH⟩
    exact (boot0Steps_unique_visit_of_avoid
      (boot0StepsAvoids_mono lB5H fun p hp => (early_avoidAll_ne p hp).2.2.1)
      w.hPcHash hHashToHalt hHashPostAv hHalt nH _ hSH hPH).2
  let hGlue : EarlyInitGlueRun envFinal st0
      (fiveCoreEnv_duartReady hNd) (fiveCoreEnv_timer0Pending hNd)
      (fiveCoreEnv_pllLock hNd) (fiveCoreEnv_combohashDone hNd) rfl hInv0.1 hInv0.2.1 :=
    { nB1 := 14144, stB1 := w.stB1, hStepsB1 := hEqCu.symm ▸ lCuB1, hPcB1 := w.hPcB1,
      hS10B1 := w.hS10B1, hLayoutB1 := w.hInvB1.1, hSramB1 := w.hInvB1.2.1,
      nB2 := 12468, stB2 := w.stB2, hStepsB2 := hEqClk.symm ▸ lClkB2, hPcB2 := w.hPcB2,
      hLayoutB2 := w.hInvB2.1, hSramB2 := w.hInvB2.2.1,
      nB3 := 481, stB3 := w.stB3, hStepsB3 := hEqI1.symm ▸ lI1B3.1, hPcB3 := w.hPcB3,
      hLayoutB3 := w.hInvB3.1, hSramB3 := w.hInvB3.2.1, hIrqB3 := hEqI1.symm ▸ w.hIrqB3,
      nB4 := 258, stB4 := w.stB4, hStepsB4 := hEqI2.symm ▸ lI2B4.1, hPcB4 := w.hPcB4,
      hS6B4 := w.hS6B4, hA5B4 := w.hA5B4, hA0B4 := w.hA0B4, hA2B4 := w.hA2B4,
      hLayoutB4 := w.hInvB4.1, hSramB4 := w.hInvB4.2.1, hIrqB4 := hEqI2.symm ▸ w.hIrqB4,
      nB5 := 3, stB5 := w.stB5, hStepsB5 := hEqTim.symm ▸ lTimB5.1, hPcB5 := w.hPcB5,
      hSpAlB5 := hSpAlB5, hSpanB5 := hSpanB5, hLayoutB5 := w.hInvB5.1, hSramB5 := w.hInvB5.2.1,
      hIrqB5 := hEqTim.symm ▸ w.hIrqB5,
      nB6 := 4082, stB6 := w.stB6, hStepsB6 := hEqHash.symm ▸ lHB6, hPcB6 := w.hPcB6,
      hLayoutB6 := w.hInvB6.1, hSramB6 := w.hInvB6.2.1, hIrqB6 := hEqHash.symm ▸ w.hIrqB6 }
  have h0ToEnd : Boot0Steps envFinal 1666159 st0 w.stEarlyEnd :=
    boot0Steps_trans l0Cu.1 (boot0Steps_trans hCuToClk (boot0Steps_trans hClkToHash hHashToEnd))
  have h0ToEndAv :
      Boot0StepsAvoids envFinal (fun p => p ≠ 0x6000_44b4#32) 1666159 st0 w.stEarlyEnd := by
    refine ⟨h0ToEnd, fun j hj sj hSj => ?_⟩
    by_cases h0 : j < 1574236
    · exact (early_avoidAll_ne _ (l0Cu.2 j h0 sj hSj)).2.2.2
    · by_cases hEq0 : j = 1574236
      · subst hEq0; rw [MmioByteSteps.deterministic hSj l0Cu.1]
        unfold pc32; rw [w.hPcCu, cw_pc64_to32]; decide
      · have hR := boot0Steps_suffix_of_le l0Cu.1 hSj (by omega)
        by_cases h1 : j - 1574236 ≤ 14144
        · exact (early_avoidAll_ne _
            (hAvLifted w.hCuToB1 (by omega) w.hCuToB1Av hPcB1Av _ (by omega) h1 sj hR)).2.2.2
        · by_cases h2 : j - 1574236 ≤ 14144 + 40182
          · have hR2 := boot0Steps_suffix_of_le lCuB1 hR (by omega)
            by_cases hEq : j - 1574236 = 14144 + 40182
            · have hSC := MmioByteSteps.deterministic
                (early_steps_cast (early_sub_sub_eq hEq) hR2) lB1Clk.1
              rw [hSC]; unfold pc32; rw [w.hPcClk, cw_pc64_to32]; decide
            · exact (early_avoidAll_ne _ (lB1Clk.2 _ (by omega) sj hR2)).2.2.2
          · have hR2 := boot0Steps_suffix_of_le hCuToClk hR (by omega)
            by_cases h3 :
                j - 1574236 - (14144 + 40182) ≤
                  12468 + (348 + (481 + (19 + (258 + (8 + 3)))))
            · exact (early_avoidAll_ne _ (hClkToB5Av _ (by omega) h3 sj hR2)).2.2.2
            · by_cases h4 :
                  j - 1574236 - (14144 + 40182) ≤
                    12468 + (348 + (481 + (19 + (258 + (8 + (3 + 19915))))))
              · have hR3 := boot0Steps_suffix_of_le hClkToB5 hR2 (by omega)
                by_cases hEq :
                    j - 1574236 - (14144 + 40182) =
                      (12468 + (348 + (481 + (19 + (258 + (8 + 3)))))) + 19915
                · have hSH := MmioByteSteps.deterministic
                    (early_steps_cast (early_sub_sub_eq hEq) hR3) lB5H.1
                  rw [hSH]; unfold pc32; rw [w.hPcHash, cw_pc64_to32]; decide
                · exact (early_avoidAll_ne _ (lB5H.2 _ (by omega) sj hR3)).2.2.2
              · have hR3 := boot0Steps_suffix_of_le hClkToHash hR2 (by omega)
                by_cases h5 :
                    j - 1574236 - (14144 + 40182) -
                      (12468 + (348 + (481 + (19 + (258 + (8 + (3 + 19915))))))) ≤ 4082
                · exact (early_avoidAll_ne _
                    (hAvLifted w.hHashToB6 (by omega) w.hHashToB6Av hPcB6Av
                      _ (by omega) h5 sj hR3)).2.2.2
                · exact (early_avoidAll_ne _
                    (lB6End.2 _ (by omega) sj
                      (boot0Steps_suffix_of_le lHB6 hR3 (by omega)))).2.2.2
  have hEqEnd : boot0EarlyInitEndState envFinal st0
      (fiveCoreEnv_duartReady hNd) (fiveCoreEnv_timer0Pending hNd)
      (fiveCoreEnv_pllLock hNd) (fiveCoreEnv_combohashDone hNd) rfl hInv0.1 hInv0.2.1 hGlue =
      w.stEarlyEnd := by
    rcases hSpecEnd hGlue with ⟨⟨nE, hSE⟩, hPE⟩
    exact (boot0Steps_unique_visit_of_avoid h0ToEndAv hPcEnd hPost
      (fun j hj1 hjLe sj hSj => (early_avoidAll_ne _ (hPostAv j hj1 hjLe sj hSj)).2.2.2)
      hHalt nE _ hSE hPE).2
  exact ⟨hGlue, hEqEnd, h0ToEnd⟩

/-- **Zero-Arg Constructive `EarlyInitGlueRun` Inhabitation & End-State Equality (`<= std3`):**
Discharges all 6 `Boot0EarlyInitProof.earlyInitAfter*_spec` + `boot0EarlyInitEndState_spec`
obligations directly from the public upstream specs! -/
public theorem fiveCore_earlyInitGlueRun {envFinal : MmioEnv 32} {x : BitVec 32}
    (w : EarlyInitTraceWitness earlyEnv x)
    (hNd : EnvNonDigestEq envFinal fiveCoreBaseEnv)
    (hAg : ∀ t < 1666159, ∀ addr w, envFinal.mmioRead t addr w = earlyEnv.mmioRead t addr w)
    {nPost : Nat} {sHalt : MmioState 32}
    (hPost : Boot0Steps envFinal nPost w.stEarlyEnd sHalt)
    (hPostAv : ∀ j, 0 < j → j ≤ nPost → ∀ sj, Boot0Steps envFinal j w.stEarlyEnd sj →
      earlyAvoidAll (pc32 sj) = true)
    (hHalt : sHalt.mach.pc = pc64 BOOT1_START) :
    let st0 := fiveCoreRealBootEntryState x
    let hInv0 := (fiveCoreRealBootDmem_inv x).1
    ∃ hGlue : EarlyInitGlueRun envFinal st0
        (fiveCoreEnv_duartReady hNd) (fiveCoreEnv_timer0Pending hNd)
        (fiveCoreEnv_pllLock hNd) (fiveCoreEnv_combohashDone hNd)
        rfl hInv0.1 hInv0.2.1,
      boot0EarlyInitEndState envFinal st0
        (fiveCoreEnv_duartReady hNd) (fiveCoreEnv_timer0Pending hNd)
        (fiveCoreEnv_pllLock hNd) (fiveCoreEnv_combohashDone hNd)
        rfl hInv0.1 hInv0.2.1 hGlue = w.stEarlyEnd ∧
      Boot0Steps envFinal 1666159 st0 w.stEarlyEnd := by
  let st0 := fiveCoreRealBootEntryState x
  let hInv0 := (fiveCoreRealBootDmem_inv x).1
  have hCu :=
    earlyInitAfterCoreUser_spec envFinal st0 (fiveCoreEnv_duartReady hNd) rfl hInv0.1 hInv0.2.1
  have hClk := earlyInitAfterClock_spec envFinal w.stB1 w.hPcB1 w.hS10B1 w.hInvB1.1 w.hInvB1.2.1
    (fiveCoreEnv_timer0Pending hNd) (fiveCoreEnv_pllLock hNd)
  have hI1 := earlyInitAfterIrq1_spec envFinal w.stB2 w.hPcB2 w.hInvB2.1
  have hI2 := earlyInitAfterIrq2_spec envFinal w.stB3 w.hPcB3 w.hInvB3.1
  have hTim :=
    earlyInitAfterTimer0_spec envFinal w.stB4 w.hPcB4 w.hS6B4 w.hA5B4 w.hA0B4 w.hA2B4 w.hInvB4.1
  have hSpAlB5 : (w.stB5.mach.data.regs.get .sp).toNat % 4 = 0 := by rw [w.hSpB5]; decide
  have hSpanB5 : InSramSpan (w.stB5.mach.data.regs.get .sp) 32 := by
    rw [w.hSpB5]; exact ⟨by decide, by decide⟩
  have hHash := earlyInitAfterHash_spec envFinal w.stB5 (fiveCoreEnv_combohashDone hNd) w.hPcB5
    hSpAlB5 hSpanB5 w.hInvB5.1 w.hInvB5.2.1
  exact fiveCore_earlyInitGlueRun_of_specs w hNd hAg hPost hPostAv hHalt
    ⟨hCu.1, hCu.2.1⟩ ⟨hClk.1, hClk.2.1⟩ hI1.1 hI2.1 hTim.1 ⟨hHash.1, hHash.2.1⟩
    (fun hGlue =>
      let hEnd := boot0EarlyInitEndState_spec envFinal st0
        (fiveCoreEnv_duartReady hNd) (fiveCoreEnv_timer0Pending hNd)
        (fiveCoreEnv_pllLock hNd) (fiveCoreEnv_combohashDone hNd) rfl hInv0.1 hInv0.2.1 hGlue
      ⟨hEnd.1, hEnd.2.1⟩)

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_earlyInit_trace'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiveCore_earlyInit_trace

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_earlyInitGlueRun'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiveCore_earlyInitGlueRun

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
