/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0Sc1PrePartA
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Phase 2 Part 1: Post-`early_init` to `DECOMP_sc1` (`0x6000_44b4 → 0x6001_1232`)
(`FiveCoreBoot0Sc1Pre`)

Re-exports `FiveCoreBoot0Sc1PrePartA` snapshots/caches and proves `fiveCore_sc1_pre_trace`
(`38,395` steps, `<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

private def p0FirstRun (x : BitVec 32) : Option FState := do
  let s1 ← fRun preFirstC x (p2FMmio none) 2 1 earlyEndFSnap
  if !fSnapCheckTree 0x600044b8 1666160 p0After1Regs p0After1Lo p0After1Hi s1 then none
  some s1

private theorem p0FirstRun_isSome (x : BitVec 32) : (p0FirstRun x).isSome = true := rfl

private theorem p0First_sound (x : BitVec 32) {st0 : MmioState 32}
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches 0 earlyEndFSnap st0) :
    ∃ st1, Boot0StepsAvoids earlyEnv (fun p => p2AvoidExcept 0x6000_44b4#32 p = true) 1 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches 0 p0After1Snap st1 := by
  have hEnv := p2FMmio_none_agrees earlyEnv 0 earlyEnv_nonDigestEq
  have hRun := p0FirstRun_isSome x
  unfold p0FirstRun at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases hC0 : fRun preFirstC x (p2FMmio none) 2 1 earlyEndFSnap with
  | none => rw [hC0] at hRun; cases hRun
  | some s1 =>
    rw [hC0] at hRun; dsimp only at hRun
    obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
      fRun_sound earlyEnv 2 1 preFirstC_valid hEnv hInv hM0 hC0
    by_cases hC : fSnapCheckTree 0x600044b8 1666160 p0After1Regs p0After1Lo p0After1Hi s1 = true
    · exact ⟨st1, hB1, hInv1, hNs1, hNb1,
        fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
    · have hF : fSnapCheckTree 0x600044b8 1666160 p0After1Regs p0After1Lo p0After1Hi s1 = false :=
        by
        cases hc : fSnapCheckTree 0x600044b8 1666160 p0After1Regs p0After1Lo p0After1Hi s1; rfl
        exact absurd hc hC
      simp [hF] at hRun

private def p0G0C0 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x600021d2, 16), (0x600021fa, 16), (0x6000222c, 5), (0x60002248, 13)])
        (.leaf [(0x600044b8, 3), (0x60004506, 9), (0x60004540, 3), (0x60004566, 11)]))
      (.node
        (.leaf [(0x600045ae, 16), (0x600045e8, 2), (0x60004632, 9), (0x6000466c, 6)])
        (.leaf [(0x600046c2, 9), (0x600046fc, 5), (0x6000484a, 1), (0x6000486c, 9)])))
    (.node
      (.node
        (.leaf [(0x600075d6, 11), (0x6000788c, 11), (0x60009efe, 16), (0x60009f1e, 16)])
        (.leaf [(0x60009f3e, 16), (0x6000c3cc, 16), (0x6000c3f2, 5), (0x6000c4ce, 16)]))
      (.node
        (.leaf [(0x6000c502, 12), (0x6000c52c, 16), (0x6000c556, 9), (0x6000c800, 16)])
        (.leaf [(0x6000c822, 4), (0x6000ca24, 16), (0x6000ca44, 3),
          (0x60013cbc, 6)])))) (.leaf none)
private theorem p0G0C0_valid : FCacheValid p2AvoidAll p0G0C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def p0G0Run (x : BitVec 32) : Option FState := do
  let s0 ← fRun p0G0C0 x (p2FMmio none) 13 2444 p0After1Snap
  if !fSnapCheckTree 0x600075f2 1668604 p0G0Regs p0G0Lo p0G0Hi s0 then none
  some s0

private theorem p0G0Run_isSome (x : BitVec 32) : (p0G0Run x).isSome = true := rfl

private theorem p0G0_sound (x : BitVec 32) {st0 : MmioState 32}
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches 0 p0After1Snap st0) :
    ∃ st1, Boot0StepsAvoids earlyEnv (fun p => p2AvoidAll p = true) 2444 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches 0 p0G0Snap st1 := by
  have hEnv := p2FMmio_none_agrees earlyEnv 0 earlyEnv_nonDigestEq
  have hRun := p0G0Run_isSome x
  unfold p0G0Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases hC0 : fRun p0G0C0 x (p2FMmio none) 13 2444 p0After1Snap with
  | none => rw [hC0] at hRun; cases hRun
  | some s0 =>
    rw [hC0] at hRun; dsimp only at hRun
    obtain ⟨st0, hB0, hInv0, hNs0, hNb0, _, hM0⟩ :=
      fRun_sound earlyEnv 13 2444 p0G0C0_valid hEnv hInv hM0 hC0
    by_cases hC : fSnapCheckTree 0x600075f2 1668604 p0G0Regs p0G0Lo p0G0Hi s0 = true
    · exact ⟨st0, hB0, hInv0, hNs0, hNb0,
        fSnapCheckTree_sound (by decide) (by decide) (by decide) hM0 hC⟩
    · have hF : fSnapCheckTree 0x600075f2 1668604 p0G0Regs p0G0Lo p0G0Hi s0 = false := by
        cases hc : fSnapCheckTree 0x600075f2 1668604 p0G0Regs p0G0Lo p0G0Hi s0; rfl
        exact absurd hc hC
      simp [hF] at hRun

private def p0G1C0 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x6000488e, 3), (0x6000491a, 1), (0x6000493c, 7)])
        (.leaf [(0x600075f0, 16), (0x60007614, 3), (0x60007624, 16), (0x60007690, 16)]))
      (.node
        (.leaf [(0x600076c8, 7), (0x600076fa, 14), (0x6000772c, 16)])
        (.leaf [(0x6000775c, 3), (0x600077e6, 3), (0x600077fa, 10), (0x60009efe, 16)])))
    (.node
      (.node
        (.leaf [(0x60009f1e, 16), (0x60009f3e, 16), (0x60009f72, 16)])
        (.leaf [(0x60009fa2, 14), (0x60009ff8, 9), (0x6000a032, 16), (0x6000a05e, 16)]))
      (.node
        (.leaf [(0x6000a088, 15), (0x6000a106, 9), (0x6000a140, 7)])
        (.leaf [(0x6000a166, 4), (0x6000a242, 1), (0x6000a264, 15),
          (0x60013dd4, 10)])))) (.leaf none)
private theorem p0G1C0_valid : FCacheValid p2AvoidAll p0G1C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def p0G1Run (x : BitVec 32) : Option FState := do
  let s0 ← fRun p0G1C0 x (p2FMmio none) 13 3200 p0G0Snap
  if !fSnapCheckTree 0x60013dde 1671804 p0G1Regs p0G1Lo p0G1Hi s0 then none
  some s0

private theorem p0G1Run_isSome (x : BitVec 32) : (p0G1Run x).isSome = true := rfl

private theorem p0G1_sound (x : BitVec 32) {st0 : MmioState 32}
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches 0 p0G0Snap st0) :
    ∃ st1, Boot0StepsAvoids earlyEnv (fun p => p2AvoidAll p = true) 3200 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches 0 p0G1Snap st1 := by
  have hEnv := p2FMmio_none_agrees earlyEnv 0 earlyEnv_nonDigestEq
  have hRun := p0G1Run_isSome x
  unfold p0G1Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases hC0 : fRun p0G1C0 x (p2FMmio none) 13 3200 p0G0Snap with
  | none => rw [hC0] at hRun; cases hRun
  | some s0 =>
    rw [hC0] at hRun; dsimp only at hRun
    obtain ⟨st0, hB0, hInv0, hNs0, hNb0, _, hM0⟩ :=
      fRun_sound earlyEnv 13 3200 p0G1C0_valid hEnv hInv hM0 hC0
    by_cases hC : fSnapCheckTree 0x60013dde 1671804 p0G1Regs p0G1Lo p0G1Hi s0 = true
    · exact ⟨st0, hB0, hInv0, hNs0, hNb0,
        fSnapCheckTree_sound (by decide) (by decide) (by decide) hM0 hC⟩
    · have hF : fSnapCheckTree 0x60013dde 1671804 p0G1Regs p0G1Lo p0G1Hi s0 = false := by
        cases hc : fSnapCheckTree 0x60013dde 1671804 p0G1Regs p0G1Lo p0G1Hi s0; rfl
        exact absurd hc hC
      simp [hF] at hRun

private def p0G2C0 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x60004956, 1), (0x600049da, 3), (0x60004a00, 16)])
        (.leaf [(0x60004a3c, 1), (0x60004a5e, 8), (0x60004a98, 9), (0x60004af6, 9)]))
      (.node
        (.leaf [(0x60004b32, 3), (0x60004b58, 6), (0x600075f0, 16), (0x60007614, 3)])
        (.leaf [(0x60007624, 16), (0x60007690, 16), (0x600076c8, 7), (0x600076fa, 14)])))
    (.node
      (.node
        (.leaf [(0x6000772c, 16), (0x6000775c, 3), (0x600077e6, 3), (0x600077fa, 10)])
        (.leaf [(0x60009f64, 16), (0x60009f92, 8), (0x60009ff8, 9), (0x6000a032, 16)]))
      (.node
        (.leaf [(0x6000a05e, 16), (0x6000a088, 15), (0x6000a106, 9), (0x6000a140, 7)])
        (.leaf [(0x6000a166, 4), (0x6000a242, 1), (0x6000a264, 15),
          (0x60013dd4, 10)])))) (.leaf none)
private theorem p0G2C0_valid : FCacheValid p2AvoidAll p0G2C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def p0G2Run (x : BitVec 32) : Option FState := do
  let s0 ← fRun p0G2C0 x (p2FMmio none) 13 3200 p0G1Snap
  if !fSnapCheckTree 0x60013de6 1675004 p0G2Regs p0G2Lo p0G2Hi s0 then none
  some s0

private theorem p0G2Run_isSome (x : BitVec 32) : (p0G2Run x).isSome = true := rfl

private theorem p0G2_sound (x : BitVec 32) {st0 : MmioState 32}
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches 0 p0G1Snap st0) :
    ∃ st1, Boot0StepsAvoids earlyEnv (fun p => p2AvoidAll p = true) 3200 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches 0 p0G2Snap st1 := by
  have hEnv := p2FMmio_none_agrees earlyEnv 0 earlyEnv_nonDigestEq
  have hRun := p0G2Run_isSome x
  unfold p0G2Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases hC0 : fRun p0G2C0 x (p2FMmio none) 13 3200 p0G1Snap with
  | none => rw [hC0] at hRun; cases hRun
  | some s0 =>
    rw [hC0] at hRun; dsimp only at hRun
    obtain ⟨st0, hB0, hInv0, hNs0, hNb0, _, hM0⟩ :=
      fRun_sound earlyEnv 13 3200 p0G2C0_valid hEnv hInv hM0 hC0
    by_cases hC : fSnapCheckTree 0x60013de6 1675004 p0G2Regs p0G2Lo p0G2Hi s0 = true
    · exact ⟨st0, hB0, hInv0, hNs0, hNb0,
        fSnapCheckTree_sound (by decide) (by decide) (by decide) hM0 hC⟩
    · have hF : fSnapCheckTree 0x60013de6 1675004 p0G2Regs p0G2Lo p0G2Hi s0 = false := by
        cases hc : fSnapCheckTree 0x60013de6 1675004 p0G2Regs p0G2Lo p0G2Hi s0; rfl
        exact absurd hc hC
      simp [hF] at hRun

private def p0G3C0 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x60004b6a, 4), (0x60004b8c, 2), (0x60004bb0, 4)])
        (.leaf [(0x60004c06, 9), (0x60004c40, 11), (0x60004cc8, 2), (0x60004cec, 15)]))
      (.node
        (.leaf [(0x60004d40, 4), (0x60004d92, 9), (0x60004dcc, 2), (0x60006b28, 2)])
        (.leaf [(0x600076fa, 16), (0x6000771e, 2), (0x60007760, 16), (0x60007794, 16)])))
    (.node
      (.node
        (.leaf [(0x600077c2, 16), (0x600077fa, 10), (0x6000788c, 16), (0x600078b2, 14)])
        (.leaf [(0x600078f6, 3), (0x6000bee4, 16), (0x6000bf10, 2), (0x6000bf34, 4)]))
      (.node
        (.leaf [(0x6000bf8e, 9), (0x6000bfc8, 15), (0x6000c00c, 7), (0x6000c042, 6)])
        (.leaf [(0x6000c0a6, 14), (0x6000c11a, 1), (0x6000c13c, 8),
          (0x60013dd6, 9)])))) (.leaf none)
private theorem p0G3C0_valid : FCacheValid p2AvoidAll p0G3C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def p0G3Run (x : BitVec 32) : Option FState := do
  let s0 ← fRun p0G3C0 x (p2FMmio none) 13 3200 p0G2Snap
  if !fSnapCheckTree 0x60004daa 1678204 p0G3Regs p0G3Lo p0G3Hi s0 then none
  some s0

private theorem p0G3Run_isSome (x : BitVec 32) : (p0G3Run x).isSome = true := rfl

private theorem p0G3_sound (x : BitVec 32) {st0 : MmioState 32}
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches 0 p0G2Snap st0) :
    ∃ st1, Boot0StepsAvoids earlyEnv (fun p => p2AvoidAll p = true) 3200 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches 0 p0G3Snap st1 := by
  have hEnv := p2FMmio_none_agrees earlyEnv 0 earlyEnv_nonDigestEq
  have hRun := p0G3Run_isSome x
  unfold p0G3Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases hC0 : fRun p0G3C0 x (p2FMmio none) 13 3200 p0G2Snap with
  | none => rw [hC0] at hRun; cases hRun
  | some s0 =>
    rw [hC0] at hRun; dsimp only at hRun
    obtain ⟨st0, hB0, hInv0, hNs0, hNb0, _, hM0⟩ :=
      fRun_sound earlyEnv 13 3200 p0G3C0_valid hEnv hInv hM0 hC0
    by_cases hC : fSnapCheckTree 0x60004daa 1678204 p0G3Regs p0G3Lo p0G3Hi s0 = true
    · exact ⟨st0, hB0, hInv0, hNs0, hNb0,
        fSnapCheckTree_sound (by decide) (by decide) (by decide) hM0 hC⟩
    · have hF : fSnapCheckTree 0x60004daa 1678204 p0G3Regs p0G3Lo p0G3Hi s0 = false := by
        cases hc : fSnapCheckTree 0x60004daa 1678204 p0G3Regs p0G3Lo p0G3Hi s0; rfl
        exact absurd hc hC
      simp [hF] at hRun

private def p0G4C0 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.leaf [(0x60004d10, 5), (0x60004d40, 14), (0x60004d92, 9), (0x60004dcc, 12), (0x60004e36, 4)])
    (.leaf [(0x60004e60, 8), (0x60004e9c, 4), (0x60004eee, 9), (0x60004f28, 10), (0x60004f8e, 2),
      (0x60013dd4, 10)])) (.leaf none)
private theorem p0G4C0_valid : FCacheValid p2AvoidAll p0G4C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def p0G4Run (x : BitVec 32) : Option FState := do
  let s0 ← fRun p0G4C0 x (p2FMmio none) 13 3200 p0G3Snap
  if !fSnapCheckTree 0x60004f28 1681404 p0G4Regs p0G4Lo p0G4Hi s0 then none
  some s0

private theorem p0G4Run_isSome (x : BitVec 32) : (p0G4Run x).isSome = true := rfl

private theorem p0G4_sound (x : BitVec 32) {st0 : MmioState 32}
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches 0 p0G3Snap st0) :
    ∃ st1, Boot0StepsAvoids earlyEnv (fun p => p2AvoidAll p = true) 3200 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches 0 p0G4Snap st1 := by
  have hEnv := p2FMmio_none_agrees earlyEnv 0 earlyEnv_nonDigestEq
  have hRun := p0G4Run_isSome x
  unfold p0G4Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases hC0 : fRun p0G4C0 x (p2FMmio none) 13 3200 p0G3Snap with
  | none => rw [hC0] at hRun; cases hRun
  | some s0 =>
    rw [hC0] at hRun; dsimp only at hRun
    obtain ⟨st0, hB0, hInv0, hNs0, hNb0, _, hM0⟩ :=
      fRun_sound earlyEnv 13 3200 p0G4C0_valid hEnv hInv hM0 hC0
    by_cases hC : fSnapCheckTree 0x60004f28 1681404 p0G4Regs p0G4Lo p0G4Hi s0 = true
    · exact ⟨st0, hB0, hInv0, hNs0, hNb0,
        fSnapCheckTree_sound (by decide) (by decide) (by decide) hM0 hC⟩
    · have hF : fSnapCheckTree 0x60004f28 1681404 p0G4Regs p0G4Lo p0G4Hi s0 = false := by
        cases hc : fSnapCheckTree 0x60004f28 1681404 p0G4Regs p0G4Lo p0G4Hi s0; rfl
        exact absurd hc hC
      simp [hF] at hRun

private def p0G5C0 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.leaf [(0x60004e7a, 1), (0x60004e9c, 4), (0x60004eee, 9), (0x60004f28, 10)])
      (.leaf [(0x60004f8e, 3), (0x60004fb6, 4), (0x6000500c, 9), (0x60005046, 5)]))
    (.node
      (.leaf [(0x600050d8, 16), (0x60005114, 16), (0x6000514e, 6), (0x60013df4, 2)])
      (.leaf [(0x60013e68, 8), (0x60013e98, 16), (0x60013ece, 7), (0x60013eee, 3)]))) (.leaf none)
private theorem p0G5C0_valid : FCacheValid p2AvoidAll p0G5C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def p0G5Run (x : BitVec 32) : Option FState := do
  let s0 ← fRun p0G5C0 x (p2FMmio none) 12 1305 p0G4Snap
  if !fSnapCheckTree 0x60013ee4 1682709 p0G5Regs p0G5Lo p0G5Hi s0 then none
  some s0

private theorem p0G5Run_isSome (x : BitVec 32) : (p0G5Run x).isSome = true := rfl

private theorem p0G5_sound (x : BitVec 32) {st0 : MmioState 32}
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches 0 p0G4Snap st0) :
    ∃ st1, Boot0StepsAvoids earlyEnv (fun p => p2AvoidAll p = true) 1305 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches 0 p0G5Snap st1 := by
  have hEnv := p2FMmio_none_agrees earlyEnv 0 earlyEnv_nonDigestEq
  have hRun := p0G5Run_isSome x
  unfold p0G5Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases hC0 : fRun p0G5C0 x (p2FMmio none) 12 1305 p0G4Snap with
  | none => rw [hC0] at hRun; cases hRun
  | some s0 =>
    rw [hC0] at hRun; dsimp only at hRun
    obtain ⟨st0, hB0, hInv0, hNs0, hNb0, _, hM0⟩ :=
      fRun_sound earlyEnv 12 1305 p0G5C0_valid hEnv hInv hM0 hC0
    by_cases hC : fSnapCheckTree 0x60013ee4 1682709 p0G5Regs p0G5Lo p0G5Hi s0 = true
    · exact ⟨st0, hB0, hInv0, hNs0, hNb0,
        fSnapCheckTree_sound (by decide) (by decide) (by decide) hM0 hC⟩
    · have hF : fSnapCheckTree 0x60013ee4 1682709 p0G5Regs p0G5Lo p0G5Hi s0 = false := by
        cases hc : fSnapCheckTree 0x60013ee4 1682709 p0G5Regs p0G5Lo p0G5Hi s0; rfl
        exact absurd hc hC
      simp [hF] at hRun

private def p1G0C0 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x60000618, 2), (0x60005170, 11), (0x600051b6, 9), (0x600051f0, 3)])
        (.leaf [(0x60005216, 15), (0x6000528e, 8), (0x60006b28, 2), (0x600075f0, 16)]))
      (.node
        (.leaf [(0x60007614, 3), (0x60007624, 16), (0x60007690, 16), (0x600076c8, 7)])
        (.leaf [(0x600076fa, 16), (0x6000771e, 2), (0x6000772c, 16), (0x6000775c, 16),
              (0x60007790, 16)])))
    (.node
      (.node
        (.leaf [(0x600077c0, 16), (0x600077ee, 1), (0x600077fa, 10), (0x6000788c, 16)])
        (.leaf [(0x600078b2, 14), (0x600078f6, 3), (0x6000bee4, 16), (0x6000bf10, 2),
              (0x6000bf34, 4)]))
      (.node
        (.leaf [(0x6000bf8e, 9), (0x6000bfc8, 15), (0x6000c00c, 7), (0x6000c042, 6)])
        (.leaf [(0x6000c0a6, 14), (0x6000c11a, 1), (0x6000c13c, 8), (0x60013dd4, 4),
          (0x60013dee, 2)])))) (.leaf none)
private theorem p1G0C0_valid : FCacheValid p2AvoidAll p1G0C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def p1G0C1 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.leaf [(0x6000061c, 7), (0x6000066c, 11), (0x600052a8, 3), (0x600052c0, 16), (0x600052f8, 16)])
    (.leaf [(0x60005334, 13), (0x60013df4, 2), (0x60013e68, 8), (0x60013e98, 16), (0x60013ece, 7),
      (0x60013eee, 3)])) (.leaf none)
private theorem p1G0C1_valid : FCacheValid p2AvoidAll p1G0C1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def p1G0Run (x : BitVec 32) : Option FState := do
  let s0 ← fRun p1G0C0 x (p2FMmio none) 13 2986 site1EndSnap
  let s1 ← fRun p1G0C1 x (p2FMmio none) 9 163 s0
  if !fSnapCheckTree 0x60013ee4 1685929 p1G0Regs p1G0Lo p1G0Hi s1 then none
  some s1

private theorem p1G0Run_isSome (x : BitVec 32) : (p1G0Run x).isSome = true := rfl

private theorem p1G0_sound (x : BitVec 32) {st0 : MmioState 32}
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches 0 site1EndSnap st0) :
    ∃ st1, Boot0StepsAvoids earlyEnv (fun p => p2AvoidAll p = true) 3149 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches 0 p1G0Snap st1 := by
  have hEnv := p2FMmio_none_agrees earlyEnv 0 earlyEnv_nonDigestEq
  have hRun := p1G0Run_isSome x
  unfold p1G0Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases hC0 : fRun p1G0C0 x (p2FMmio none) 13 2986 site1EndSnap with
  | none => rw [hC0] at hRun; cases hRun
  | some s0 =>
    rw [hC0] at hRun; dsimp only at hRun
    obtain ⟨st0, hB0, hInv0, hNs0, hNb0, _, hM0⟩ :=
      fRun_sound earlyEnv 13 2986 p1G0C0_valid hEnv hInv hM0 hC0
    cases hC1 : fRun p1G0C1 x (p2FMmio none) 9 163 s0 with
    | none => rw [hC1] at hRun; cases hRun
    | some s1 =>
      rw [hC1] at hRun; dsimp only at hRun
      obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
        fRun_sound earlyEnv 9 163 p1G0C1_valid hEnv hInv0 hM0 hC1
      by_cases hC : fSnapCheckTree 0x60013ee4 1685929 p1G0Regs p1G0Lo p1G0Hi s1 = true
      · exact ⟨st1, boot0StepsAvoids_trans hB0 hB1, hInv1, nonSramEq_trans hNs0 hNs1,
          boot0NoBioMmio_trans_steps hB0.1 hB1.1 hNb0 hNb1,
          fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
      · have hF : fSnapCheckTree 0x60013ee4 1685929 p1G0Regs p1G0Lo p1G0Hi s1 = false := by
          cases hc : fSnapCheckTree 0x60013ee4 1685929 p1G0Regs p1G0Lo p1G0Hi s1; rfl
          exact absurd hc hC
        simp [hF] at hRun

private def p2G0C0 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x6000536e, 1), (0x600053b4, 9), (0x600053ee, 3), (0x60005414, 9)])
        (.leaf [(0x600076fa, 14), (0x6000772c, 16), (0x6000775c, 3), (0x600077e6, 3)]))
      (.node
        (.leaf [(0x600077fa, 10), (0x60007960, 16), (0x60007980, 13), (0x600079a8, 13)])
        (.leaf [(0x60007a08, 16), (0x60007a38, 4), (0x60007b28, 16), (0x60007b48, 16),
              (0x60007b76, 16)])))
    (.node
      (.node
        (.leaf [(0x60007b9e, 13), (0x60007bfa, 10), (0x60007c2c, 16), (0x60007c5a, 12)])
        (.leaf [(0x60007cdc, 4), (0x60007d06, 5), (0x60007d32, 5), (0x60007d5e, 16)]))
      (.node
        (.leaf [(0x60007d8e, 5), (0x60013dd4, 4), (0x60013dee, 10), (0x60013e20, 14)])
        (.leaf [(0x60013e5a, 1), (0x60013e68, 8), (0x60013e98, 16), (0x60013ece, 2),
          (0x60013eee, 3)])))) (.leaf none)
private theorem p2G0C0_valid : FCacheValid p2AvoidAll p2G0C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def p2G0C1 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x60007482, 9), (0x60007bac, 7), (0x60007bfa, 10), (0x60007c2c, 12)])
        (.leaf [(0x60007c7a, 16), (0x60007ca4, 7), (0x60007cdc, 4), (0x60007d06, 5)]))
      (.node
        (.leaf [(0x60007d32, 2), (0x6000c3cc, 16), (0x6000c3f2, 5), (0x6000c4ce, 16)])
        (.leaf [(0x6000c502, 12), (0x6000c52c, 16), (0x6000c556, 16), (0x6000c576, 16)])))
    (.node
      (.node
        (.leaf [(0x6000c598, 7), (0x6000c5da, 16), (0x6000c602, 13), (0x6000c62e, 3)])
        (.leaf [(0x6000c7a0, 13), (0x6000c7d2, 1), (0x6000c7ee, 9), (0x6000da40, 12)]))
      (.node
        (.leaf [(0x6000db28, 16), (0x6000db54, 12), (0x60013df4, 8), (0x60013e20, 14)])
        (.leaf [(0x60013e5a, 1), (0x60013e68, 8), (0x60013e98, 16), (0x60013ece, 2),
          (0x60013eee, 3)])))) (.leaf none)
private theorem p2G0C1_valid : FCacheValid p2AvoidAll p2G0C1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def p2G0Run (x : BitVec 32) : Option FState := do
  let s0 ← fRun p2G0C0 x (p2FMmio none) 12 1099 site2EndSnap
  let s1 ← fRun p2G0C1 x (p2FMmio none) 11 524 s0
  if !fSnapCheckTree 0x60007d36 1687623 p2G0Regs p2G0Lo p2G0Hi s1 then none
  some s1

private theorem p2G0Run_isSome (x : BitVec 32) : (p2G0Run x).isSome = true := rfl

private theorem p2G0_sound (x : BitVec 32) {st0 : MmioState 32}
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches 0 site2EndSnap st0) :
    ∃ st1, Boot0StepsAvoids earlyEnv (fun p => p2AvoidAll p = true) 1623 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches 0 p2G0Snap st1 := by
  have hEnv := p2FMmio_none_agrees earlyEnv 0 earlyEnv_nonDigestEq
  have hRun := p2G0Run_isSome x
  unfold p2G0Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases hC0 : fRun p2G0C0 x (p2FMmio none) 12 1099 site2EndSnap with
  | none => rw [hC0] at hRun; cases hRun
  | some s0 =>
    rw [hC0] at hRun; dsimp only at hRun
    obtain ⟨st0, hB0, hInv0, hNs0, hNb0, _, hM0⟩ :=
      fRun_sound earlyEnv 12 1099 p2G0C0_valid hEnv hInv hM0 hC0
    cases hC1 : fRun p2G0C1 x (p2FMmio none) 11 524 s0 with
    | none => rw [hC1] at hRun; cases hRun
    | some s1 =>
      rw [hC1] at hRun; dsimp only at hRun
      obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
        fRun_sound earlyEnv 11 524 p2G0C1_valid hEnv hInv0 hM0 hC1
      by_cases hC : fSnapCheckTree 0x60007d36 1687623 p2G0Regs p2G0Lo p2G0Hi s1 = true
      · exact ⟨st1, boot0StepsAvoids_trans hB0 hB1, hInv1, nonSramEq_trans hNs0 hNs1,
          boot0NoBioMmio_trans_steps hB0.1 hB1.1 hNb0 hNb1,
          fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
      · have hF : fSnapCheckTree 0x60007d36 1687623 p2G0Regs p2G0Lo p2G0Hi s1 = false := by
          cases hc : fSnapCheckTree 0x60007d36 1687623 p2G0Regs p2G0Lo p2G0Hi s1; rfl
          exact absurd hc hC
        simp [hF] at hRun

private def p2G1C0 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x60005434, 5), (0x60007482, 9), (0x60007a44, 8)])
        (.leaf [(0x60007afc, 12), (0x60007c50, 16), (0x60007c7a, 16), (0x60007ca4, 16)]))
      (.node
        (.leaf [(0x60007cca, 9), (0x60007d0e, 2), (0x60007d32, 5), (0x60007d5e, 16)])
        (.leaf [(0x60007d8e, 5), (0x6000c3cc, 16), (0x6000c3f2, 5), (0x6000c4ce, 16)])))
    (.node
      (.node
        (.leaf [(0x6000c502, 12), (0x6000c52c, 16), (0x6000c556, 16), (0x6000c576, 16)])
        (.leaf [(0x6000c598, 7), (0x6000c5da, 16), (0x6000c602, 13), (0x6000c62e, 3)]))
      (.node
        (.leaf [(0x6000c7a0, 13), (0x6000c7d2, 1), (0x6000c7ee, 9), (0x6000da40, 12)])
        (.leaf [(0x6000db28, 16), (0x6000db54, 12), (0x60013dd4, 4),
          (0x60013dee, 2)])))) (.leaf none)
private theorem p2G1C0_valid : FCacheValid p2AvoidAll p2G1C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def p2G1C1 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x60000ad2, 7), (0x60000b08, 7), (0x600021d2, 16), (0x600021fa, 16)])
        (.leaf [(0x6000222c, 5), (0x60002248, 13), (0x60005320, 16), (0x60005356, 7)]))
      (.node
        (.leaf [(0x600053b4, 9), (0x600053ee, 3), (0x60005414, 9), (0x60005446, 16)])
        (.leaf [(0x60005480, 4), (0x600075d6, 10), (0x600076fa, 14), (0x6000772c, 16)])))
    (.node
      (.node
        (.leaf [(0x6000775c, 3), (0x600077e6, 3), (0x600077fa, 10), (0x60007960, 16)])
        (.leaf [(0x60007980, 13), (0x600079a8, 13), (0x60007a08, 5), (0x6000c3cc, 16)]))
      (.node
        (.leaf [(0x6000c3f2, 5), (0x6000c4ce, 16), (0x6000c502, 12), (0x6000c52c, 16)])
        (.leaf [(0x6000c556, 9), (0x60013df4, 2), (0x60013e68, 4),
          (0x60013ed4, 12)])))) (.leaf none)
private theorem p2G1C1_valid : FCacheValid p2AvoidAll p2G1C1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def p2G1Run (x : BitVec 32) : Option FState := do
  let s0 ← fRun p2G1C0 x (p2FMmio none) 10 506 p2G0Snap
  let s1 ← fRun p2G1C1 x (p2FMmio none) 13 2558 s0
  if !fSnapCheckTree 0x60007a1a 1690687 p2G1Regs p2G1Lo p2G1Hi s1 then none
  some s1

private theorem p2G1Run_isSome (x : BitVec 32) : (p2G1Run x).isSome = true := rfl

private theorem p2G1_sound (x : BitVec 32) {st0 : MmioState 32}
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches 0 p2G0Snap st0) :
    ∃ st1, Boot0StepsAvoids earlyEnv (fun p => p2AvoidAll p = true) 3064 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches 0 p2G1Snap st1 := by
  have hEnv := p2FMmio_none_agrees earlyEnv 0 earlyEnv_nonDigestEq
  have hRun := p2G1Run_isSome x
  unfold p2G1Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases hC0 : fRun p2G1C0 x (p2FMmio none) 10 506 p2G0Snap with
  | none => rw [hC0] at hRun; cases hRun
  | some s0 =>
    rw [hC0] at hRun; dsimp only at hRun
    obtain ⟨st0, hB0, hInv0, hNs0, hNb0, _, hM0⟩ :=
      fRun_sound earlyEnv 10 506 p2G1C0_valid hEnv hInv hM0 hC0
    cases hC1 : fRun p2G1C1 x (p2FMmio none) 13 2558 s0 with
    | none => rw [hC1] at hRun; cases hRun
    | some s1 =>
      rw [hC1] at hRun; dsimp only at hRun
      obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
        fRun_sound earlyEnv 13 2558 p2G1C1_valid hEnv hInv0 hM0 hC1
      by_cases hC : fSnapCheckTree 0x60007a1a 1690687 p2G1Regs p2G1Lo p2G1Hi s1 = true
      · exact ⟨st1, boot0StepsAvoids_trans hB0 hB1, hInv1, nonSramEq_trans hNs0 hNs1,
          boot0NoBioMmio_trans_steps hB0.1 hB1.1 hNb0 hNb1,
          fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
      · have hF : fSnapCheckTree 0x60007a1a 1690687 p2G1Regs p2G1Lo p2G1Hi s1 = false := by
          cases hc : fSnapCheckTree 0x60007a1a 1690687 p2G1Regs p2G1Lo p2G1Hi s1; rfl
          exact absurd hc hC
        simp [hF] at hRun

private def p2G2C0 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x60007482, 9), (0x60007a1a, 15), (0x60007b28, 16), (0x60007b48, 16)])
        (.leaf [(0x60007b76, 16), (0x60007b9e, 13), (0x60007bfa, 10), (0x60007c2c, 16)]))
      (.node
        (.leaf [(0x60007c5a, 16), (0x60007c86, 14), (0x60007cdc, 4), (0x60007d06, 5)])
        (.leaf [(0x60007d32, 5), (0x60007d5e, 16), (0x60007d8e, 5), (0x6000c3cc, 16)])))
    (.node
      (.node
        (.leaf [(0x6000c3f2, 5), (0x6000c4ce, 16), (0x6000c502, 6), (0x6000c568, 9)])
        (.leaf [(0x6000da40, 12), (0x6000db28, 16), (0x6000db54, 3), (0x6000db68, 4)]))
      (.node
        (.leaf [(0x60013dd4, 4), (0x60013dee, 10), (0x60013e20, 14), (0x60013e5a, 1)])
        (.leaf [(0x60013e68, 8), (0x60013e98, 16), (0x60013ece, 2),
          (0x60013eee, 3)])))) (.leaf none)
private theorem p2G2C0_valid : FCacheValid p2AvoidAll p2G2C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def p2G2C1 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x60007498, 2), (0x60007bac, 7), (0x60007bfa, 10), (0x60007c2c, 16)])
        (.leaf [(0x60007c5a, 16), (0x60007c86, 6), (0x60007cac, 5), (0x60007cdc, 4)]))
      (.node
        (.leaf [(0x60007d06, 5), (0x60007d32, 5), (0x60007d5e, 16), (0x60007d8e, 5)])
        (.leaf [(0x6000c4ee, 16), (0x6000c51a, 2), (0x6000c52c, 16), (0x6000c556, 16),
              (0x6000c576, 16)])))
    (.node
      (.node
        (.leaf [(0x6000c598, 7), (0x6000c5da, 16), (0x6000c602, 13), (0x6000c62e, 3)])
        (.leaf [(0x6000c7a0, 13), (0x6000c7d2, 1), (0x6000c7ee, 9), (0x6000da40, 12),
              (0x6000db28, 16)]))
      (.node
        (.leaf [(0x6000db54, 12), (0x60013dd4, 4), (0x60013dee, 10), (0x60013e20, 14)])
        (.leaf [(0x60013e5a, 1), (0x60013e68, 8), (0x60013e98, 16), (0x60013ece, 2),
          (0x60013eee, 3)])))) (.leaf none)
private theorem p2G2C1_valid : FCacheValid p2AvoidAll p2G2C1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def p2G2Run (x : BitVec 32) : Option FState := do
  let s0 ← fRun p2G2C0 x (p2FMmio none) 10 418 p2G1Snap
  let s1 ← fRun p2G2C1 x (p2FMmio none) 10 508 s0
  if !fSnapCheckTree 0x60007c96 1691613 p2G2Regs p2G2Lo p2G2Hi s1 then none
  some s1

private theorem p2G2Run_isSome (x : BitVec 32) : (p2G2Run x).isSome = true := rfl

private theorem p2G2_sound (x : BitVec 32) {st0 : MmioState 32}
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches 0 p2G1Snap st0) :
    ∃ st1, Boot0StepsAvoids earlyEnv (fun p => p2AvoidAll p = true) 926 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches 0 p2G2Snap st1 := by
  have hEnv := p2FMmio_none_agrees earlyEnv 0 earlyEnv_nonDigestEq
  have hRun := p2G2Run_isSome x
  unfold p2G2Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases hC0 : fRun p2G2C0 x (p2FMmio none) 10 418 p2G1Snap with
  | none => rw [hC0] at hRun; cases hRun
  | some s0 =>
    rw [hC0] at hRun; dsimp only at hRun
    obtain ⟨st0, hB0, hInv0, hNs0, hNb0, _, hM0⟩ :=
      fRun_sound earlyEnv 10 418 p2G2C0_valid hEnv hInv hM0 hC0
    cases hC1 : fRun p2G2C1 x (p2FMmio none) 10 508 s0 with
    | none => rw [hC1] at hRun; cases hRun
    | some s1 =>
      rw [hC1] at hRun; dsimp only at hRun
      obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
        fRun_sound earlyEnv 10 508 p2G2C1_valid hEnv hInv0 hM0 hC1
      by_cases hC : fSnapCheckTree 0x60007c96 1691613 p2G2Regs p2G2Lo p2G2Hi s1 = true
      · exact ⟨st1, boot0StepsAvoids_trans hB0 hB1, hInv1, nonSramEq_trans hNs0 hNs1,
          boot0NoBioMmio_trans_steps hB0.1 hB1.1 hNb0 hNb1,
          fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
      · have hF : fSnapCheckTree 0x60007c96 1691613 p2G2Regs p2G2Lo p2G2Hi s1 = false := by
          cases hc : fSnapCheckTree 0x60007c96 1691613 p2G2Regs p2G2Lo p2G2Hi s1; rfl
          exact absurd hc hC
        simp [hF] at hRun

private def p2G3C0 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x600021d2, 16), (0x600021fa, 16), (0x6000222c, 1)])
        (.leaf [(0x60005434, 16), (0x60005470, 6), (0x60007482, 9), (0x600075d6, 10)]))
      (.node
        (.leaf [(0x60007a44, 8), (0x60007afc, 12), (0x60007c96, 16)])
        (.leaf [(0x60007cbe, 15), (0x6000c3cc, 16), (0x6000c3f2, 5), (0x6000c4ce, 16)])))
    (.node
      (.node
        (.leaf [(0x6000c502, 12), (0x6000c52c, 16), (0x6000c556, 16)])
        (.leaf [(0x6000c576, 16), (0x6000c598, 7), (0x6000c5da, 16), (0x6000c602, 13)]))
      (.node
        (.leaf [(0x6000c62e, 3), (0x6000c7a0, 13), (0x6000c7d2, 1)])
        (.leaf [(0x6000c7ee, 9), (0x6000da40, 12), (0x6000db28, 16),
          (0x6000db54, 12)])))) (.leaf none)
private theorem p2G3C0_valid : FCacheValid p2AvoidAll p2G3C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def p2G3C1 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x60000ad2, 7), (0x60000b08, 7), (0x600021d2, 16), (0x600021fa, 16)])
        (.leaf [(0x6000222c, 5), (0x60002248, 13), (0x60005320, 16), (0x60005356, 7)]))
      (.node
        (.leaf [(0x600053b4, 9), (0x600053ee, 3), (0x60005414, 9), (0x60005484, 3)])
        (.leaf [(0x600075d6, 10), (0x600076fa, 14), (0x6000772c, 16), (0x6000775c, 3)])))
    (.node
      (.node
        (.leaf [(0x600077e6, 3), (0x600077fa, 10), (0x60007960, 16), (0x60007980, 13)])
        (.leaf [(0x600079a8, 13), (0x60007a08, 16), (0x60007a38, 4), (0x60007b28, 16)]))
      (.node
        (.leaf [(0x60007b48, 16), (0x60007b76, 9), (0x6000c504, 11), (0x6000c52c, 16)])
        (.leaf [(0x6000c556, 9), (0x60013df4, 2), (0x60013e68, 4),
          (0x60013ed4, 12)])))) (.leaf none)
private theorem p2G3C1_valid : FCacheValid p2AvoidAll p2G3C1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def p2G3Run (x : BitVec 32) : Option FState := do
  let s0 ← fRun p2G3C0 x (p2FMmio none) 10 506 p2G2Snap
  let s1 ← fRun p2G3C1 x (p2FMmio none) 13 2803 s0
  if !fSnapCheckTree 0x60007b8c 1694922 p2G3Regs p2G3Lo p2G3Hi s1 then none
  some s1

private theorem p2G3Run_isSome (x : BitVec 32) : (p2G3Run x).isSome = true := rfl

private theorem p2G3_sound (x : BitVec 32) {st0 : MmioState 32}
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches 0 p2G2Snap st0) :
    ∃ st1, Boot0StepsAvoids earlyEnv (fun p => p2AvoidAll p = true) 3309 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches 0 p2G3Snap st1 := by
  have hEnv := p2FMmio_none_agrees earlyEnv 0 earlyEnv_nonDigestEq
  have hRun := p2G3Run_isSome x
  unfold p2G3Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases hC0 : fRun p2G3C0 x (p2FMmio none) 10 506 p2G2Snap with
  | none => rw [hC0] at hRun; cases hRun
  | some s0 =>
    rw [hC0] at hRun; dsimp only at hRun
    obtain ⟨st0, hB0, hInv0, hNs0, hNb0, _, hM0⟩ :=
      fRun_sound earlyEnv 10 506 p2G3C0_valid hEnv hInv hM0 hC0
    cases hC1 : fRun p2G3C1 x (p2FMmio none) 13 2803 s0 with
    | none => rw [hC1] at hRun; cases hRun
    | some s1 =>
      rw [hC1] at hRun; dsimp only at hRun
      obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
        fRun_sound earlyEnv 13 2803 p2G3C1_valid hEnv hInv0 hM0 hC1
      by_cases hC : fSnapCheckTree 0x60007b8c 1694922 p2G3Regs p2G3Lo p2G3Hi s1 = true
      · exact ⟨st1, boot0StepsAvoids_trans hB0 hB1, hInv1, nonSramEq_trans hNs0 hNs1,
          boot0NoBioMmio_trans_steps hB0.1 hB1.1 hNb0 hNb1,
          fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
      · have hF : fSnapCheckTree 0x60007b8c 1694922 p2G3Regs p2G3Lo p2G3Hi s1 = false := by
          cases hc : fSnapCheckTree 0x60007b8c 1694922 p2G3Regs p2G3Lo p2G3Hi s1; rfl
          exact absurd hc hC
        simp [hF] at hRun

private def p2G4C0 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x60007482, 9), (0x60007b8c, 16), (0x60007bb4, 4), (0x60007bfa, 10)])
        (.leaf [(0x60007c2c, 16), (0x60007c5a, 16), (0x60007c86, 14), (0x60007cdc, 4)]))
      (.node
        (.leaf [(0x60007d06, 5), (0x60007d32, 5), (0x60007d5e, 16), (0x60007d8e, 5)])
        (.leaf [(0x6000c3cc, 16), (0x6000c3f2, 5), (0x6000c4ce, 16), (0x6000c502, 6),
              (0x6000c568, 16)])))
    (.node
      (.node
        (.leaf [(0x6000c588, 14), (0x6000c5da, 9), (0x6000c62e, 3), (0x6000c7a0, 13)])
        (.leaf [(0x6000c7d2, 1), (0x6000c7ee, 9), (0x6000da40, 12), (0x6000db28, 16),
              (0x6000db54, 3)]))
      (.node
        (.leaf [(0x6000db68, 4), (0x60013dd4, 4), (0x60013dee, 10), (0x60013e20, 14)])
        (.leaf [(0x60013e5a, 1), (0x60013e68, 8), (0x60013e98, 16), (0x60013ece, 2),
          (0x60013eee, 3)])))) (.leaf none)
private theorem p2G4C0_valid : FCacheValid p2AvoidAll p2G4C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def p2G4C1 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x60007498, 2), (0x60007bac, 7), (0x60007bfa, 10), (0x60007c2c, 16)])
        (.leaf [(0x60007c5a, 16), (0x60007c86, 6), (0x60007cac, 5), (0x60007cdc, 4)]))
      (.node
        (.leaf [(0x60007d06, 5), (0x60007d32, 5), (0x60007d5e, 16), (0x60007d8e, 5)])
        (.leaf [(0x6000c4ee, 16), (0x6000c51a, 2), (0x6000c52c, 16), (0x6000c556, 16),
              (0x6000c576, 16)])))
    (.node
      (.node
        (.leaf [(0x6000c598, 7), (0x6000c5da, 16), (0x6000c602, 13), (0x6000c62e, 3)])
        (.leaf [(0x6000c7a0, 13), (0x6000c7d2, 1), (0x6000c7ee, 9), (0x6000da40, 12),
              (0x6000db28, 16)]))
      (.node
        (.leaf [(0x6000db54, 12), (0x60013dd4, 4), (0x60013dee, 10), (0x60013e20, 14)])
        (.leaf [(0x60013e5a, 1), (0x60013e68, 8), (0x60013e98, 16), (0x60013ece, 2),
          (0x60013eee, 3)])))) (.leaf none)
private theorem p2G4C1_valid : FCacheValid p2AvoidAll p2G4C1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def p2G4Run (x : BitVec 32) : Option FState := do
  let s0 ← fRun p2G4C0 x (p2FMmio none) 10 418 p2G3Snap
  let s1 ← fRun p2G4C1 x (p2FMmio none) 10 453 s0
  if !fSnapCheckTree 0x60007c96 1695793 p2G4Regs p2G4Lo p2G4Hi s1 then none
  some s1

private theorem p2G4Run_isSome (x : BitVec 32) : (p2G4Run x).isSome = true := rfl

private theorem p2G4_sound (x : BitVec 32) {st0 : MmioState 32}
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches 0 p2G3Snap st0) :
    ∃ st1, Boot0StepsAvoids earlyEnv (fun p => p2AvoidAll p = true) 871 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches 0 p2G4Snap st1 := by
  have hEnv := p2FMmio_none_agrees earlyEnv 0 earlyEnv_nonDigestEq
  have hRun := p2G4Run_isSome x
  unfold p2G4Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases hC0 : fRun p2G4C0 x (p2FMmio none) 10 418 p2G3Snap with
  | none => rw [hC0] at hRun; cases hRun
  | some s0 =>
    rw [hC0] at hRun; dsimp only at hRun
    obtain ⟨st0, hB0, hInv0, hNs0, hNb0, _, hM0⟩ :=
      fRun_sound earlyEnv 10 418 p2G4C0_valid hEnv hInv hM0 hC0
    cases hC1 : fRun p2G4C1 x (p2FMmio none) 10 453 s0 with
    | none => rw [hC1] at hRun; cases hRun
    | some s1 =>
      rw [hC1] at hRun; dsimp only at hRun
      obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
        fRun_sound earlyEnv 10 453 p2G4C1_valid hEnv hInv0 hM0 hC1
      by_cases hC : fSnapCheckTree 0x60007c96 1695793 p2G4Regs p2G4Lo p2G4Hi s1 = true
      · exact ⟨st1, boot0StepsAvoids_trans hB0 hB1, hInv1, nonSramEq_trans hNs0 hNs1,
          boot0NoBioMmio_trans_steps hB0.1 hB1.1 hNb0 hNb1,
          fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
      · have hF : fSnapCheckTree 0x60007c96 1695793 p2G4Regs p2G4Lo p2G4Hi s1 = false := by
          cases hc : fSnapCheckTree 0x60007c96 1695793 p2G4Regs p2G4Lo p2G4Hi s1; rfl
          exact absurd hc hC
        simp [hF] at hRun

private def p2G5C0 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x600021d2, 16), (0x600021fa, 16), (0x6000222c, 1)])
        (.leaf [(0x60005434, 16), (0x60005470, 6), (0x60007482, 9), (0x600075d6, 10)]))
      (.node
        (.leaf [(0x60007a44, 8), (0x60007afc, 12), (0x60007c96, 16)])
        (.leaf [(0x60007cbe, 15), (0x6000c3cc, 16), (0x6000c3f2, 5), (0x6000c4ce, 16)])))
    (.node
      (.node
        (.leaf [(0x6000c502, 12), (0x6000c52c, 16), (0x6000c556, 16)])
        (.leaf [(0x6000c576, 16), (0x6000c598, 7), (0x6000c5da, 16), (0x6000c602, 13)]))
      (.node
        (.leaf [(0x6000c62e, 3), (0x6000c7a0, 13), (0x6000c7d2, 1)])
        (.leaf [(0x6000c7ee, 9), (0x6000da40, 12), (0x6000db28, 16),
          (0x6000db54, 12)])))) (.leaf none)
private theorem p2G5C0_valid : FCacheValid p2AvoidAll p2G5C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def p2G5C1 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x60000ad2, 7), (0x60000b08, 7), (0x600021d2, 16), (0x600021fa, 16)])
        (.leaf [(0x6000222c, 5), (0x60002248, 13), (0x60005320, 16), (0x60005356, 7)]))
      (.node
        (.leaf [(0x600053b4, 9), (0x600053ee, 3), (0x60005414, 9), (0x60005484, 3)])
        (.leaf [(0x600075d6, 10), (0x600076fa, 14), (0x6000772c, 16), (0x6000775c, 3)])))
    (.node
      (.node
        (.leaf [(0x600077e6, 3), (0x600077fa, 10), (0x60007960, 16), (0x60007980, 13)])
        (.leaf [(0x600079a8, 13), (0x60007a08, 16), (0x60007a38, 4), (0x60007b28, 16)]))
      (.node
        (.leaf [(0x60007b48, 16), (0x60007b76, 9), (0x6000c504, 11), (0x6000c52c, 16)])
        (.leaf [(0x6000c556, 9), (0x60013df4, 2), (0x60013e68, 4),
          (0x60013ed4, 12)])))) (.leaf none)
private theorem p2G5C1_valid : FCacheValid p2AvoidAll p2G5C1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def p2G5Run (x : BitVec 32) : Option FState := do
  let s0 ← fRun p2G5C0 x (p2FMmio none) 10 506 p2G4Snap
  let s1 ← fRun p2G5C1 x (p2FMmio none) 13 2530 s0
  if !fSnapCheckTree 0x60007b8c 1698829 p2G5Regs p2G5Lo p2G5Hi s1 then none
  some s1

private theorem p2G5Run_isSome (x : BitVec 32) : (p2G5Run x).isSome = true := rfl

private theorem p2G5_sound (x : BitVec 32) {st0 : MmioState 32}
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches 0 p2G4Snap st0) :
    ∃ st1, Boot0StepsAvoids earlyEnv (fun p => p2AvoidAll p = true) 3036 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches 0 p2G5Snap st1 := by
  have hEnv := p2FMmio_none_agrees earlyEnv 0 earlyEnv_nonDigestEq
  have hRun := p2G5Run_isSome x
  unfold p2G5Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases hC0 : fRun p2G5C0 x (p2FMmio none) 10 506 p2G4Snap with
  | none => rw [hC0] at hRun; cases hRun
  | some s0 =>
    rw [hC0] at hRun; dsimp only at hRun
    obtain ⟨st0, hB0, hInv0, hNs0, hNb0, _, hM0⟩ :=
      fRun_sound earlyEnv 10 506 p2G5C0_valid hEnv hInv hM0 hC0
    cases hC1 : fRun p2G5C1 x (p2FMmio none) 13 2530 s0 with
    | none => rw [hC1] at hRun; cases hRun
    | some s1 =>
      rw [hC1] at hRun; dsimp only at hRun
      obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
        fRun_sound earlyEnv 13 2530 p2G5C1_valid hEnv hInv0 hM0 hC1
      by_cases hC : fSnapCheckTree 0x60007b8c 1698829 p2G5Regs p2G5Lo p2G5Hi s1 = true
      · exact ⟨st1, boot0StepsAvoids_trans hB0 hB1, hInv1, nonSramEq_trans hNs0 hNs1,
          boot0NoBioMmio_trans_steps hB0.1 hB1.1 hNb0 hNb1,
          fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
      · have hF : fSnapCheckTree 0x60007b8c 1698829 p2G5Regs p2G5Lo p2G5Hi s1 = false := by
          cases hc : fSnapCheckTree 0x60007b8c 1698829 p2G5Regs p2G5Lo p2G5Hi s1; rfl
          exact absurd hc hC
        simp [hF] at hRun

private def p2G6C0 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x60007482, 9), (0x60007b8c, 16), (0x60007bb4, 4), (0x60007bfa, 10)])
        (.leaf [(0x60007c2c, 16), (0x60007c5a, 16), (0x60007c86, 14), (0x60007cdc, 4)]))
      (.node
        (.leaf [(0x60007d06, 5), (0x60007d32, 5), (0x60007d5e, 16), (0x60007d8e, 5)])
        (.leaf [(0x6000c3cc, 16), (0x6000c3f2, 5), (0x6000c4ce, 16), (0x6000c502, 6),
              (0x6000c568, 16)])))
    (.node
      (.node
        (.leaf [(0x6000c588, 14), (0x6000c5da, 9), (0x6000c62e, 3), (0x6000c7a0, 13)])
        (.leaf [(0x6000c7d2, 1), (0x6000c7ee, 9), (0x6000da40, 12), (0x6000db28, 16),
              (0x6000db54, 3)]))
      (.node
        (.leaf [(0x6000db68, 4), (0x60013dd4, 4), (0x60013dee, 10), (0x60013e20, 14)])
        (.leaf [(0x60013e5a, 1), (0x60013e68, 8), (0x60013e98, 16), (0x60013ece, 2),
          (0x60013eee, 3)])))) (.leaf none)
private theorem p2G6C0_valid : FCacheValid p2AvoidAll p2G6C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def p2G6C1 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x60007498, 2), (0x60007bac, 7), (0x60007bfa, 10), (0x60007c2c, 16)])
        (.leaf [(0x60007c5a, 16), (0x60007c86, 6), (0x60007cac, 5), (0x60007cdc, 4)]))
      (.node
        (.leaf [(0x60007d06, 5), (0x60007d32, 5), (0x60007d5e, 16), (0x60007d8e, 5)])
        (.leaf [(0x6000c4ee, 16), (0x6000c51a, 2), (0x6000c52c, 16), (0x6000c556, 16),
              (0x6000c576, 16)])))
    (.node
      (.node
        (.leaf [(0x6000c598, 7), (0x6000c5da, 16), (0x6000c602, 13), (0x6000c62e, 3)])
        (.leaf [(0x6000c7a0, 13), (0x6000c7d2, 1), (0x6000c7ee, 9), (0x6000da40, 12),
              (0x6000db28, 16)]))
      (.node
        (.leaf [(0x6000db54, 12), (0x60013dd4, 4), (0x60013dee, 10), (0x60013e20, 14)])
        (.leaf [(0x60013e5a, 1), (0x60013e68, 8), (0x60013e98, 16), (0x60013ece, 2),
          (0x60013eee, 3)])))) (.leaf none)
private theorem p2G6C1_valid : FCacheValid p2AvoidAll p2G6C1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def p2G6Run (x : BitVec 32) : Option FState := do
  let s0 ← fRun p2G6C0 x (p2FMmio none) 10 418 p2G5Snap
  let s1 ← fRun p2G6C1 x (p2FMmio none) 10 453 s0
  if !fSnapCheckTree 0x60007c96 1699700 p2G6Regs p2G6Lo p2G6Hi s1 then none
  some s1

private theorem p2G6Run_isSome (x : BitVec 32) : (p2G6Run x).isSome = true := rfl

private theorem p2G6_sound (x : BitVec 32) {st0 : MmioState 32}
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches 0 p2G5Snap st0) :
    ∃ st1, Boot0StepsAvoids earlyEnv (fun p => p2AvoidAll p = true) 871 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches 0 p2G6Snap st1 := by
  have hEnv := p2FMmio_none_agrees earlyEnv 0 earlyEnv_nonDigestEq
  have hRun := p2G6Run_isSome x
  unfold p2G6Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases hC0 : fRun p2G6C0 x (p2FMmio none) 10 418 p2G5Snap with
  | none => rw [hC0] at hRun; cases hRun
  | some s0 =>
    rw [hC0] at hRun; dsimp only at hRun
    obtain ⟨st0, hB0, hInv0, hNs0, hNb0, _, hM0⟩ :=
      fRun_sound earlyEnv 10 418 p2G6C0_valid hEnv hInv hM0 hC0
    cases hC1 : fRun p2G6C1 x (p2FMmio none) 10 453 s0 with
    | none => rw [hC1] at hRun; cases hRun
    | some s1 =>
      rw [hC1] at hRun; dsimp only at hRun
      obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
        fRun_sound earlyEnv 10 453 p2G6C1_valid hEnv hInv0 hM0 hC1
      by_cases hC : fSnapCheckTree 0x60007c96 1699700 p2G6Regs p2G6Lo p2G6Hi s1 = true
      · exact ⟨st1, boot0StepsAvoids_trans hB0 hB1, hInv1, nonSramEq_trans hNs0 hNs1,
          boot0NoBioMmio_trans_steps hB0.1 hB1.1 hNb0 hNb1,
          fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
      · have hF : fSnapCheckTree 0x60007c96 1699700 p2G6Regs p2G6Lo p2G6Hi s1 = false := by
          cases hc : fSnapCheckTree 0x60007c96 1699700 p2G6Regs p2G6Lo p2G6Hi s1; rfl
          exact absurd hc hC
        simp [hF] at hRun

private def p2G7C0 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x600021d2, 16), (0x600021fa, 16), (0x6000222c, 1)])
        (.leaf [(0x60005434, 16), (0x60005470, 6), (0x60007482, 9), (0x600075d6, 10)]))
      (.node
        (.leaf [(0x60007a44, 8), (0x60007afc, 12), (0x60007c96, 16)])
        (.leaf [(0x60007cbe, 15), (0x6000c3cc, 16), (0x6000c3f2, 5), (0x6000c4ce, 16)])))
    (.node
      (.node
        (.leaf [(0x6000c502, 12), (0x6000c52c, 16), (0x6000c556, 16)])
        (.leaf [(0x6000c576, 16), (0x6000c598, 7), (0x6000c5da, 16), (0x6000c602, 13)]))
      (.node
        (.leaf [(0x6000c62e, 3), (0x6000c7a0, 13), (0x6000c7d2, 1)])
        (.leaf [(0x6000c7ee, 9), (0x6000da40, 12), (0x6000db28, 16),
          (0x6000db54, 12)])))) (.leaf none)
private theorem p2G7C0_valid : FCacheValid p2AvoidAll p2G7C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def p2G7C1 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x60000ad2, 7), (0x60000b08, 7), (0x600021d2, 16)])
        (.leaf [(0x600021fa, 16), (0x6000222c, 5), (0x60002248, 13), (0x60005484, 10)]))
      (.node
        (.leaf [(0x600054b6, 9), (0x600054de, 7), (0x60005502, 2), (0x60005516, 5)])
        (.leaf [(0x600075d6, 16), (0x600075fc, 13), (0x60007624, 16), (0x60007690, 16)])))
    (.node
      (.node
        (.leaf [(0x600076c8, 7), (0x600076fa, 14), (0x6000772c, 16), (0x6000775c, 3)])
        (.leaf [(0x600077e6, 3), (0x600077fa, 10), (0x6000788c, 11), (0x6000941c, 10)]))
      (.node
        (.leaf [(0x6000944c, 12), (0x6000947c, 16), (0x600094a8, 2), (0x600094b8, 16)])
        (.leaf [(0x600094e6, 9), (0x6000c504, 11), (0x6000c52c, 16),
          (0x6000c556, 9)])))) (.leaf none)
private theorem p2G7C1_valid : FCacheValid p2AvoidAll p2G7C1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def p2G7Run (x : BitVec 32) : Option FState := do
  let s0 ← fRun p2G7C0 x (p2FMmio none) 10 506 p2G6Snap
  let s1 ← fRun p2G7C1 x (p2FMmio none) 12 2026 s0
  if !fSnapCheckTree 0x60005526 1702232 p2G7Regs p2G7Lo p2G7Hi s1 then none
  some s1

private theorem p2G7Run_isSome (x : BitVec 32) : (p2G7Run x).isSome = true := rfl

private theorem p2G7_sound (x : BitVec 32) {st0 : MmioState 32}
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches 0 p2G6Snap st0) :
    ∃ st1, Boot0StepsAvoids earlyEnv (fun p => p2AvoidAll p = true) 2532 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches 0 p2G7Snap st1 := by
  have hEnv := p2FMmio_none_agrees earlyEnv 0 earlyEnv_nonDigestEq
  have hRun := p2G7Run_isSome x
  unfold p2G7Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases hC0 : fRun p2G7C0 x (p2FMmio none) 10 506 p2G6Snap with
  | none => rw [hC0] at hRun; cases hRun
  | some s0 =>
    rw [hC0] at hRun; dsimp only at hRun
    obtain ⟨st0, hB0, hInv0, hNs0, hNb0, _, hM0⟩ :=
      fRun_sound earlyEnv 10 506 p2G7C0_valid hEnv hInv hM0 hC0
    cases hC1 : fRun p2G7C1 x (p2FMmio none) 12 2026 s0 with
    | none => rw [hC1] at hRun; cases hRun
    | some s1 =>
      rw [hC1] at hRun; dsimp only at hRun
      obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
        fRun_sound earlyEnv 12 2026 p2G7C1_valid hEnv hInv0 hM0 hC1
      by_cases hC : fSnapCheckTree 0x60005526 1702232 p2G7Regs p2G7Lo p2G7Hi s1 = true
      · exact ⟨st1, boot0StepsAvoids_trans hB0 hB1, hInv1, nonSramEq_trans hNs0 hNs1,
          boot0NoBioMmio_trans_steps hB0.1 hB1.1 hNb0 hNb1,
          fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
      · have hF : fSnapCheckTree 0x60005526 1702232 p2G7Regs p2G7Lo p2G7Hi s1 = false := by
          cases hc : fSnapCheckTree 0x60005526 1702232 p2G7Regs p2G7Lo p2G7Hi s1; rfl
          exact absurd hc hC
        simp [hF] at hRun

private def p2G8C0 : FCache :=
  fCachePopTree p2AvoidAll (.node
    (.node
      (.node
        (.leaf [(0x6000551c, 7), (0x6000553e, 7), (0x60005562, 7), (0x6000a44c, 16),
              (0x6000a48a, 5)])
        (.leaf [(0x6000a4bc, 5), (0x6000a518, 9), (0x6000a552, 8), (0x6000a588, 14),
              (0x6000a5d4, 4)]))
      (.node
        (.leaf [(0x6000a654, 9), (0x6000a68e, 13), (0x6000a6d0, 5), (0x6000a6fe, 8),
              (0x6000a834, 7)])
        (.leaf [(0x6000a868, 15), (0x6000a93a, 10), (0x6000a976, 16), (0x6000a9a8, 10),
              (0x6000aa0e, 9)])))
    (.node
      (.node
        (.leaf [(0x6000aa48, 3), (0x6000aa6e, 16), (0x6000aa9e, 2), (0x6000aab4, 14),
              (0x6000aaec, 7)])
        (.leaf [(0x6000ab0e, 2), (0x6000ab22, 11), (0x6000ab4c, 7), (0x6000ab6e, 3),
              (0x6000ab96, 4)]))
      (.node
        (.leaf [(0x6000abec, 9), (0x6000ac26, 5), (0x6000ac52, 4), (0x6000aca8, 9),
              (0x6000ace2, 3)])
        (.leaf [(0x6000ad4e, 8), (0x60013df4, 2), (0x60013e68, 8), (0x60013e98, 16),
          (0x60013ece, 2), (0x60013eee, 3)])))) (.leaf none)
private theorem p2G8C0_valid : FCacheValid p2AvoidAll p2G8C0 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def p2G8C1 : FCache :=
  fCachePopTree p2AvoidAll (.leaf [(0x6000ad6c, 1)]) (.leaf none)
private theorem p2G8C1_valid : FCacheValid p2AvoidAll p2G8C1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def p2G8Run (x : BitVec 32) : Option FState := do
  let s0 ← fRun p2G8C0 x (p2FMmio none) 13 2321 p2G7Snap
  let s1 ← fRun p2G8C1 x (p2FMmio none) 2 1 s0
  if !fSnapCheckTree 0x60011232 1704554 p2G8Regs p2G8Lo p2G8Hi s1 then none
  some s1

private theorem p2G8Run_isSome (x : BitVec 32) : (p2G8Run x).isSome = true := rfl

private theorem p2G8_sound (x : BitVec 32) {st0 : MmioState 32}
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches 0 p2G7Snap st0) :
    ∃ st1, Boot0StepsAvoids earlyEnv (fun p => p2AvoidAll p = true) 2322 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches 0 p2G8Snap st1 := by
  have hEnv := p2FMmio_none_agrees earlyEnv 0 earlyEnv_nonDigestEq
  have hRun := p2G8Run_isSome x
  unfold p2G8Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases hC0 : fRun p2G8C0 x (p2FMmio none) 13 2321 p2G7Snap with
  | none => rw [hC0] at hRun; cases hRun
  | some s0 =>
    rw [hC0] at hRun; dsimp only at hRun
    obtain ⟨st0, hB0, hInv0, hNs0, hNb0, _, hM0⟩ :=
      fRun_sound earlyEnv 13 2321 p2G8C0_valid hEnv hInv hM0 hC0
    cases hC1 : fRun p2G8C1 x (p2FMmio none) 2 1 s0 with
    | none => rw [hC1] at hRun; cases hRun
    | some s1 =>
      rw [hC1] at hRun; dsimp only at hRun
      obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
        fRun_sound earlyEnv 2 1 p2G8C1_valid hEnv hInv0 hM0 hC1
      by_cases hC : fSnapCheckTree 0x60011232 1704554 p2G8Regs p2G8Lo p2G8Hi s1 = true
      · exact ⟨st1, boot0StepsAvoids_trans hB0 hB1, hInv1, nonSramEq_trans hNs0 hNs1,
          boot0NoBioMmio_trans_steps hB0.1 hB1.1 hNb0 hNb1,
          fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 hC⟩
      · have hF : fSnapCheckTree 0x60011232 1704554 p2G8Regs p2G8Lo p2G8Hi s1 = false := by
          cases hc : fSnapCheckTree 0x60011232 1704554 p2G8Regs p2G8Lo p2G8Hi s1; rfl
          exact absurd hc hC
        simp [hF] at hRun

private def preStepSbLoop (x : BitVec 32) (pLo pHi baseAddr : Nat) :
    List Nat → FState → Option FState
  | [], s => some s
  | [b], s =>
    if s.pc == 0x6001_3ee4 && s.regs.get 13 == baseAddr && s.regs.get 14 == b then
      some { s with
        pc := 0x6001_3ee8, dt := s.dt + 1,
        sramHi := s.sramHi.set 6 ((baseAddr - 0x611f_c000) / 4) FUnk }
    else none
  | b :: rest, s =>
    if s.pc == 0x6001_3ee4 && s.regs.get 13 == baseAddr && s.regs.get 14 == b then
      let s1 : FState :=
        { s with
          pc := 0x6001_3ee8, dt := s.dt + 1,
          sramHi := s.sramHi.set 6 ((baseAddr - 0x611f_c000) / 4) FUnk }
      match fRunProt preCache5 x (p2FMmio none) pLo pHi false 4 5 s1 [] with
      | none => none
      | some (s2, _) => preStepSbLoop x pLo pHi (baseAddr + 1) rest s2
    else none

private theorem preStepSbLoop_sound (x : BitVec 32) (pLo pHi : Nat) :
    ∀ (bs : List Nat) (addr : Nat) {s s' : FState} {st : MmioState 32},
      bs ≠ [] → pLo ≤ addr → addr + bs.length ≤ pHi →
      0x611f_c000 ≤ pLo → pHi ≤ 0x6120_0000 →
      (∀ b ∈ bs, b < 256) →
      FiveCoreRealMemInv x st.mach.data.dmem → FStateMatches 0 s st →
      preStepSbLoop x pLo pHi addr bs s = some s' →
      ∃ st', Boot0StepsAvoids earlyEnv (fun p => p2AvoidAll p = true) (6 * bs.length - 5) st st' ∧
        FiveCoreRealMemInv x st'.mach.data.dmem ∧
        NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
        Boot0NoBioMmio st st' ∧
        FStateMatches 0 s' st' ∧
        (∀ j < bs.length, st'.mach.data.dmem.get? (BitVec.ofNat 32 (addr + j)) =
          some (UInt8.ofNat (bs.getD j 0))) ∧
        (∀ a : BitVec 32, a.toNat < addr ∨ addr + bs.length ≤ a.toNat →
          pLo ≤ a.toNat → a.toNat < pHi →
          st'.mach.data.dmem.get? a = st.mach.data.dmem.get? a)
  | [], _, _, _, _, hNe, _, _, _, _, _, _, _, _ => absurd rfl hNe
  | [b], addr, s, s', st, _, hLo, hHi, hS0, hS1, hB256, hInv, hM, hRun => by
    unfold preStepSbLoop at hRun
    split at hRun
    · rename_i hC; simp only [Bool.and_eq_true, beq_iff_eq] at hC
      injection hRun with hEq; subst hEq
      have hDec : boot0FetchDecode 0x6001_3ee4#32 = some (4, ⟨.SB .a4 ⟨.a3, .int64 0⟩⟩) :=
        boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
      have hA3 : s.regs.get Reg.a3.toFin.val = addr := hC.1.2
      have hA4 : s.regs.get Reg.a4.toFin.val = b := hC.2
      have hB : b < 256 := hB256 b (List.mem_cons_self ..)
      have hI0 : ((0 : Int64).toBitVec.setWidth 32).toNat = 0 := rfl
      have hAddrM : (addr + 0) % FUnk = addr := by change (addr + 0) % 2 ^ 32 = addr; omega
      obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hGet1, hNe1, hM1⟩ :=
        f_step_sb_sram_byte earlyEnv (avoidP := fun p => p2AvoidAll p = true)
          0x6001_3ee4#32 .a4 .a3 0 hDec (by decide) hInv hM hC.1.1
          (by rw [hA3]; change addr < 2 ^ 32; omega)
          (by rw [hA4]; change b < 2 ^ 32; omega)
          (by rw [hA3, hI0, hAddrM]; simp only [List.length_cons] at hHi; omega)
      have hM1' : FStateMatches 0
          { s with
            pc := 0x6001_3ee8, dt := s.dt + 1,
            sramHi := s.sramHi.set 6 ((addr - 0x611f_c000) / 4) FUnk } st1 := by
        have hLoF : ¬(addr < 0x6101_0000) := by omega
        have hHiT : 0x611f_c000 ≤ addr := by omega
        have hPc8 : ((0x6001_3ee4#32 : BitVec 32).toNat + 4) % FUnk = 0x6001_3ee8 := by decide
        simpa only [hA3, hI0, hAddrM, hLoF, hHiT, ↓reduceIte, hPc8] using hM1
      refine ⟨st1, hB1, hInv1, hNs1, hNb1, hM1', fun j hj => ?_, fun a hOut _ _ => ?_⟩
      · have hj0 : j = 0 := by simp at hj; omega
        subst hj0; rw [Nat.add_zero]
        rw [hA3, hA4, hI0, hAddrM, Nat.mod_eq_of_lt hB] at hGet1; exact hGet1
      · apply hNe1; intro hEqA; have hN := congrArg BitVec.toNat hEqA
        rw [hA3, hI0, hAddrM, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : addr < 2 ^ 32)] at hN
        simp at hOut; omega
    · cases hRun
  | b :: c :: rest, addr, s, s', st, _, hLo, hHi, hS0, hS1, hB256, hInv, hM, hRun => by
    unfold preStepSbLoop at hRun; dsimp only at hRun
    split at hRun
    · rename_i hC; simp only [Bool.and_eq_true, beq_iff_eq] at hC
      have hDec : boot0FetchDecode 0x6001_3ee4#32 = some (4, ⟨.SB .a4 ⟨.a3, .int64 0⟩⟩) :=
        boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
      have hA3 : s.regs.get Reg.a3.toFin.val = addr := hC.1.2
      have hA4 : s.regs.get Reg.a4.toFin.val = b := hC.2
      have hB : b < 256 := hB256 b (List.mem_cons_self ..)
      have hI0 : ((0 : Int64).toBitVec.setWidth 32).toNat = 0 := rfl
      have hAddrM : (addr + 0) % FUnk = addr := by change (addr + 0) % 2 ^ 32 = addr; omega
      obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hGet1, hNe1, hM1⟩ :=
        f_step_sb_sram_byte earlyEnv (avoidP := fun p => p2AvoidAll p = true)
          0x6001_3ee4#32 .a4 .a3 0 hDec (by decide) hInv hM hC.1.1
          (by rw [hA3]; change addr < 2 ^ 32; omega)
          (by rw [hA4]; change b < 2 ^ 32; omega)
          (by rw [hA3, hI0, hAddrM]; simp only [List.length_cons] at hHi; omega)
      have hM1' : FStateMatches 0
          { s with
            pc := 0x6001_3ee8, dt := s.dt + 1,
            sramHi := s.sramHi.set 6 ((addr - 0x611f_c000) / 4) FUnk } st1 := by
        have hLoF : ¬(addr < 0x6101_0000) := by omega
        have hHiT : 0x611f_c000 ≤ addr := by omega
        have hPc8 : ((0x6001_3ee4#32 : BitVec 32).toNat + 4) % FUnk = 0x6001_3ee8 := by decide
        simpa only [hA3, hI0, hAddrM, hLoF, hHiT, ↓reduceIte, hPc8] using hM1
      cases h5 : fRunProt preCache5 x (p2FMmio none) pLo pHi false 4 5
          { s with
            pc := 0x6001_3ee8, dt := s.dt + 1,
            sramHi := s.sramHi.set 6 ((addr - 0x611f_c000) / 4) FUnk } [] with
      | none => rw [h5] at hRun; cases hRun
      | some p2 =>
        rcases p2 with ⟨s2, _⟩; rw [h5] at hRun
        have hEnv := p2FMmio_none_agrees earlyEnv 0 earlyEnv_nonDigestEq
        obtain ⟨st2, _, _, hB2, hInv2, hNs2, hNb2, _, hM2, hPr2, _, _, _⟩ :=
          fRunProt_sound earlyEnv 4 5 preCache5_valid hEnv hInv1 hM1' h5
        obtain ⟨st3, hB3, hInv3, hNs3, hNb3, hM3, hGet3, hPr3⟩ :=
          preStepSbLoop_sound x pLo pHi (c :: rest) (addr + 1) (by simp) (by omega)
            (by simp at hHi ⊢; omega) hS0 hS1
            (fun q hq => hB256 q (List.mem_cons_of_mem _ hq)) hInv2 hM2 hRun
        have hBTot := boot0StepsAvoids_trans (boot0StepsAvoids_trans hB1 hB2) hB3
        rw [show 1 + 5 + (6 * (c :: rest).length - 5) =
          6 * (b :: c :: rest).length - 5 by simp; omega] at hBTot
        refine ⟨st3, hBTot, hInv3, nonSramEq_trans hNs1 (nonSramEq_trans hNs2 hNs3),
          boot0NoBioMmio_trans_steps hB1.1 (boot0Steps_trans hB2.1 hB3.1) hNb1
            (boot0NoBioMmio_trans_steps hB2.1 hB3.1 hNb2 hNb3), hM3, fun j hj =>
              ?_, fun a hOut h1 h2 => ?_⟩
        · cases j with
          | zero =>
            rw [Nat.add_zero]
            have hToA : (BitVec.ofNat 32 addr).toNat = addr := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : addr < 2 ^ 32)]
            rw [hPr3 _ (Or.inl (by rw [hToA]; omega)) (by rw [hToA]; omega) (by rw [hToA]; omega),
                hPr2 _ (by rw [hToA]; omega) (by rw [hToA]; omega)]
            rw [hA3, hA4, hI0, hAddrM, Nat.mod_eq_of_lt hB] at hGet1; exact hGet1
          | succ j' =>
            rw [show addr + (j' + 1) = addr + 1 + j' by omega]
            exact hGet3 j' (by simp at hj ⊢; omega)
        · rw [hPr3 a (by simp at hOut ⊢; omega) h1 h2, hPr2 a h1 h2]
          apply hNe1; intro hEqA
          have hN := congrArg BitVec.toNat hEqA
          rw [hA3, hI0, hAddrM, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : addr < 2 ^ 32)] at hN
          simp at hOut; omega
    · cases hRun

private def site1Run (x : BitVec 32) : Option FState := do
  let s1 ← preStepSbLoop x 0x611f_fbe4 0x611f_fbf0 0x611f_fbe5 [2, 0, 0, 9, 1, 0, 0, 0, 0, 0,
    0] p0G5Snap
  let (s2, _) ← fRunProt preCache9 x (p2FMmio none) 0x611f_fbe4 0x611f_fbf0 false 5 9 s1 []
  if !(s2.pc == 0x6000_516c && s2.regs.get 2 == 0x611f_f9cc && s2.regs.get 8 == 0) then none
  let s3 : FState :=
    { s2 with
      pc := 0x6000_5170, dt := s2.dt + 1,
      sramHi := ((s2.sramHi.set 6 3833 0x0000_0200).set 6 3834 0x0000_0109).set 6 3835 0 }
  if !fSnapCheckTree 0x60005170 1682780 site1EndRegs site1EndLo site1EndHi s3 then none
  some s3

private theorem site1Run_isSome (x : BitVec 32) : (site1Run x).isSome = true := rfl

private theorem site1_sound (x : BitVec 32) {st0 : MmioState 32}
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches 0 p0G5Snap st0) :
    ∃ st1, Boot0StepsAvoids earlyEnv (fun p => p2AvoidAll p = true) 71 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches 0 site1EndSnap st1 := by
  have hEnv := p2FMmio_none_agrees earlyEnv 0 earlyEnv_nonDigestEq
  have hRun := site1Run_isSome x
  unfold site1Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases hL7 : preStepSbLoop x 0x611f_fbe4 0x611f_fbf0 0x611f_fbe5 [2, 0, 0, 9, 1, 0, 0, 0, 0, 0,
    0] p0G5Snap with
  | none => rw [hL7] at hRun; cases hRun
  | some s1 =>
    rw [hL7] at hRun; dsimp only at hRun
    obtain ⟨st1, hB1, hInv1, hNs1, hNb1, hM1, hGet1, _⟩ :=
      preStepSbLoop_sound x 0x611f_fbe4 0x611f_fbf0 [2, 0, 0, 9, 1, 0, 0, 0, 0, 0, 0] 0x611f_fbe5
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) hInv hM0 hL7
    cases h9 : fRunProt preCache9 x (p2FMmio none) 0x611f_fbe4 0x611f_fbf0 false 5 9 s1 [] with
    | none => rw [h9] at hRun; cases hRun
    | some p2 =>
      rcases p2 with ⟨s2, _⟩; rw [h9] at hRun; dsimp only at hRun
      obtain ⟨st2, _, _, hB2, hInv2, hNs2, hNb2, _, hM2, hPr2, _, _, _⟩ :=
        fRunProt_sound earlyEnv 5 9 preCache9_valid hEnv hInv1 hM1 h9
      split at hRun
      · cases hRun
      · rename_i hCond
        have hOk : (s2.pc == 0x6000_516c && s2.regs.get 2 == 0x611f_f9cc &&
          s2.regs.get 8 == 0) = true := by
          cases hc : (s2.pc == 0x6000_516c && s2.regs.get 2 == 0x611f_f9cc && s2.regs.get 8 == 0)
          · exfalso; exact hCond (by simp [hc])
          · rfl
        simp only [Bool.and_eq_true, beq_iff_eq] at hOk
        have hDec : boot0FetchDecode 0x6000_516c#32 = some (4, ⟨.SB .s0 ⟨.sp, .int64 536⟩⟩) :=
          boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
        have hSp : s2.regs.get Reg.sp.toFin.val = 0x611f_f9cc := hOk.1.2
        have hS0 : s2.regs.get Reg.s0.toFin.val = 0 := hOk.2
        have hI536 : ((536 : Int64).toBitVec.setWidth 32).toNat = 536 := rfl
        obtain ⟨st3, hB3, hInv3, hNs3, hNb3, _, hGet3, hNe3, hM3⟩ :=
          f_step_sb_sram_byte earlyEnv (avoidP := fun p => p2AvoidAll p = true)
            0x6000_516c#32 .s0 .sp 536 hDec (by decide) hInv2 hM2 hOk.1.1
            (by rw [hSp]; decide) (by rw [hS0]; decide) (by rw [hSp, hI536]; decide)
        have hAddr0 : (0x611f_f9cc + 536) % FUnk = 0x611f_fbe4 := by decide
        have hM3a : FStateMatches 0
            { s2 with
              pc := 0x6000_5170, dt := s2.dt + 1,
              sramHi := s2.sramHi.set 6 3833 FUnk } st3 := by
          simpa only [hSp, hI536, hAddr0, show ¬(0x611f_fbe4 < 0x6101_0000) by decide,
            show 0x611f_c000 ≤ 0x611f_fbe4 by decide, ↓reduceIte,
            show ((0x6000_516c#32 : BitVec 32).toNat + 4) % FUnk = 0x6000_5170 by decide,
            show (0x611f_fbe4 - 0x611f_c000) / 4 = 3833 by decide] using hM3
        have hByte : ∀ j < 11, st3.mach.data.dmem.get? (BitVec.ofNat 32 (0x611f_fbe5 + j)) =
            some (UInt8.ofNat ([2, 0, 0, 9, 1, 0, 0, 0, 0, 0, 0].getD j 0)) := fun j hj => by
          rw [hNe3 _ (by intro hEq; have hN := congrArg BitVec.toNat hEq
                         rw [hSp, hI536,
                           hAddr0] at hN
                         simp [Nat.mod_eq_of_lt (by omega : 0x611f_fbe5 + j < 2 ^ 32)] at hN;
                           omega),
              hPr2 _ (by
                rw [BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : 0x611f_fbe5 + j < 2 ^ 32)]; omega)
                     (by
                       rw [BitVec.toNat_ofNat,
                       Nat.mod_eq_of_lt (by omega : 0x611f_fbe5 + j < 2 ^ 32)]; omega)]
          exact hGet1 j (by simp; omega)
        have hB0 : st3.mach.data.dmem.get? (RX_SRAM_HI_BASE + BitVec.ofNat 32 (4 * 3833)) =
          some 0 := by
          rw [hSp, hS0, hI536, hAddr0] at hGet3; exact hGet3
        have hM3b := f_sramHi_word_of_4bytes (wIdx := 3833) (b0 := 0) (b1 := 2) (b2 := 0) (b3 := 0)
          hM3a (by decide) hB0 (hByte 0 (by decide)) (hByte 1 (by decide)) (hByte 2 (by decide))
        have hM3c := f_sramHi_word_of_4bytes (wIdx := 3834) (b0 := 9) (b1 := 1) (b2 := 0) (b3 := 0)
          hM3b (by decide) (hByte 3 (by decide)) (hByte 4 (by decide)) (hByte 5 (by decide))
            (hByte 6 (by decide))
        have hM3e := f_sramHi_word_of_4bytes (wIdx := 3835) (b0 := 0) (b1 := 0) (b2 := 0) (b3 := 0)
          hM3c (by decide) (hByte 7 (by decide)) (hByte 8 (by decide)) (hByte 9 (by decide))
            (hByte 10 (by decide))
        have hM3d : FStateMatches 0
            { s2 with
              pc := 0x6000_5170, dt := s2.dt + 1,
              sramHi :=
                ((s2.sramHi.set 6 3833 0x0000_0200).set 6 3834 0x0000_0109).set 6 3835 0 } st3 := by
          have hM3e' : FStateMatches 0
              { s2 with
                pc := 0x6000_5170, dt := s2.dt + 1,
                sramHi :=
                  (((s2.sramHi.set 6 3833 FUnk).set 6 3833 0x0000_0200).set 6 3834 0x0000_0109).set
                  6 3835 0 } st3 := hM3e
          refine ⟨hM3e'.1, hM3e'.2.1, hM3e'.2.2.1, hM3e'.2.2.2.1, hM3e'.2.2.2.2.1,
            fun i hi hlt => ?_⟩
          have hG
            : ((((s2.sramHi.set 6 3833 FUnk).set 6 3833 0x0000_0200).set 6 3834 0x0000_0109).set 6
            3835 0).get 6 i =
              (((s2.sramHi.set 6 3833 0x0000_0200).set 6 3834 0x0000_0109).set 6 3835 0).get 6 i :=
                by
            by_cases h35 : 3835 = i
            · subst h35; rw [Tree4.get_set_same, Tree4.get_set_same]
            · rw [Tree4.get_set_ne 6 _ 3835 i _ (by decide) hi h35,
                Tree4.get_set_ne 6 _ 3835 i _ (by decide) hi h35]
              by_cases h34 : 3834 = i
              · subst h34; rw [Tree4.get_set_same, Tree4.get_set_same]
              · rw [Tree4.get_set_ne 6 _ 3834 i _ (by decide) hi h34,
                  Tree4.get_set_ne 6 _ 3834 i _ (by decide) hi h34]
                by_cases h33' : 3833 = i
                · subst h33'; rw [Tree4.get_set_same, Tree4.get_set_same]
                · rw [Tree4.get_set_ne 6 _ 3833 i _ (by decide) hi h33',
                      Tree4.get_set_ne 6 _ 3833 i _ (by decide) hi h33',
                      Tree4.get_set_ne 6 _ 3833 i _ (by decide) hi h33']
          have h1 := hM3e'.2.2.2.2.2 i hi (by change _ < FUnk; rwa [hG])
          change Mem.loadInt st3.mach.data.dmem _ 4 = some (_ : Int); rwa [← hG]
        by_cases hC : fSnapCheckTree 0x60005170 1682780 site1EndRegs site1EndLo site1EndHi
            { s2 with
              pc := 0x6000_5170, dt := s2.dt + 1,
              sramHi :=
                ((s2.sramHi.set 6 3833 0x0000_0200).set 6 3834 0x0000_0109).set 6 3835 0 } = true
        · exact ⟨st3, boot0StepsAvoids_trans (boot0StepsAvoids_trans hB1 hB2) hB3, hInv3,
            nonSramEq_trans hNs1 (nonSramEq_trans hNs2 hNs3),
            boot0NoBioMmio_trans_steps hB1.1 (boot0Steps_trans hB2.1 hB3.1) hNb1
              (boot0NoBioMmio_trans_steps hB2.1 hB3.1 hNb2 hNb3),
            fSnapCheckTree_sound (by decide) (by decide) (by decide) hM3d hC⟩
        · have hF : fSnapCheckTree 0x60005170 1682780 site1EndRegs site1EndLo site1EndHi
              { s2 with
                pc := 0x6000_5170, dt := s2.dt + 1,
                sramHi :=
                  ((s2.sramHi.set 6 3833 0x0000_0200).set 6 3834 0x0000_0109).set 6 3835 0 } =
                  false := by
            cases hc : fSnapCheckTree 0x60005170 1682780 site1EndRegs site1EndLo site1EndHi
              { s2 with
                pc := 0x6000_5170, dt := s2.dt + 1,
                sramHi :=
                  ((s2.sramHi.set 6 3833 0x0000_0200).set 6 3834 0x0000_0109).set 6 3835 0 } with
            | false => rfl
            | true => exact absurd hc hC
          simp [hF] at hRun

private def site2Run (x : BitVec 32) : Option FState := do
  let s1 ← preStepSbLoop x 0x611f_fef4 0x611f_ff00 0x611f_fef5 [2, 0, 0, 9, 1, 0, 0, 0, 0, 0,
    0] p1G0Snap
  let (s2, _) ← fRunProt preCache9 x (p2FMmio none) 0x611f_fef4 0x611f_ff00 false 5 9 s1 []
  if !(s2.pc == 0x6000_536a && s2.regs.get 2 == 0x611f_f9cc && s2.regs.get 27 == 0) then none
  let s3 : FState :=
    { s2 with
      pc := 0x6000_536e, dt := s2.dt + 1,
      sramHi := ((s2.sramHi.set 6 4029 0x0000_0200).set 6 4030 0x0000_0109).set 6 4031 0 }
  if !fSnapCheckTree 0x6000536e 1686000 site2EndRegs site2EndLo site2EndHi s3 then none
  some s3

private theorem site2Run_isSome (x : BitVec 32) : (site2Run x).isSome = true := rfl

private theorem site2_sound (x : BitVec 32) {st0 : MmioState 32}
    (hInv : FiveCoreRealMemInv x st0.mach.data.dmem)
    (hM0 : FStateMatches 0 p1G0Snap st0) :
    ∃ st1, Boot0StepsAvoids earlyEnv (fun p => p2AvoidAll p = true) 71 st0 st1 ∧
      FiveCoreRealMemInv x st1.mach.data.dmem ∧
      NonSramEq st0.mach.data.dmem st1.mach.data.dmem ∧
      Boot0NoBioMmio st0 st1 ∧
      FStateMatches 0 site2EndSnap st1 := by
  have hEnv := p2FMmio_none_agrees earlyEnv 0 earlyEnv_nonDigestEq
  have hRun := site2Run_isSome x
  unfold site2Run at hRun; dsimp only [Bind.bind, Option.bind] at hRun
  cases hL7 : preStepSbLoop x 0x611f_fef4 0x611f_ff00 0x611f_fef5 [2, 0, 0, 9, 1, 0, 0, 0, 0, 0,
    0] p1G0Snap with
  | none => rw [hL7] at hRun; cases hRun
  | some s1 =>
    rw [hL7] at hRun; dsimp only at hRun
    obtain ⟨st1, hB1, hInv1, hNs1, hNb1, hM1, hGet1, _⟩ :=
      preStepSbLoop_sound x 0x611f_fef4 0x611f_ff00 [2, 0, 0, 9, 1, 0, 0, 0, 0, 0, 0] 0x611f_fef5
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) hInv hM0 hL7
    cases h9 : fRunProt preCache9 x (p2FMmio none) 0x611f_fef4 0x611f_ff00 false 5 9 s1 [] with
    | none => rw [h9] at hRun; cases hRun
    | some p2 =>
      rcases p2 with ⟨s2, _⟩; rw [h9] at hRun; dsimp only at hRun
      obtain ⟨st2, _, _, hB2, hInv2, hNs2, hNb2, _, hM2, hPr2, _, _, _⟩ :=
        fRunProt_sound earlyEnv 5 9 preCache9_valid hEnv hInv1 hM1 h9
      split at hRun
      · cases hRun
      · rename_i hCond
        have hOk : (s2.pc == 0x6000_536a && s2.regs.get 2 == 0x611f_f9cc &&
          s2.regs.get 27 == 0) = true := by
          cases hc : (s2.pc == 0x6000_536a && s2.regs.get 2 == 0x611f_f9cc && s2.regs.get 27 == 0)
          · exfalso; exact hCond (by simp [hc])
          · rfl
        simp only [Bool.and_eq_true, beq_iff_eq] at hOk
        have hDec : boot0FetchDecode 0x6000_536a#32 = some (4, ⟨.SB .s11 ⟨.sp, .int64 1320⟩⟩) :=
          boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
        have hSp : s2.regs.get Reg.sp.toFin.val = 0x611f_f9cc := hOk.1.2
        have hS11 : s2.regs.get Reg.s11.toFin.val = 0 := hOk.2
        have hI1320 : ((1320 : Int64).toBitVec.setWidth 32).toNat = 1320 := rfl
        obtain ⟨st3, hB3, hInv3, hNs3, hNb3, _, hGet3, hNe3, hM3⟩ :=
          f_step_sb_sram_byte earlyEnv (avoidP := fun p => p2AvoidAll p = true)
            0x6000_536a#32 .s11 .sp 1320 hDec (by decide) hInv2 hM2 hOk.1.1
            (by rw [hSp]; decide) (by rw [hS11]; decide) (by rw [hSp, hI1320]; decide)
        have hAddr0 : (0x611f_f9cc + 1320) % FUnk = 0x611f_fef4 := by decide
        have hM3a : FStateMatches 0
            { s2 with
              pc := 0x6000_536e, dt := s2.dt + 1,
              sramHi := s2.sramHi.set 6 4029 FUnk } st3 := by
          simpa only [hSp, hI1320, hAddr0, show ¬(0x611f_fef4 < 0x6101_0000) by decide,
            show 0x611f_c000 ≤ 0x611f_fef4 by decide, ↓reduceIte,
            show ((0x6000_536a#32 : BitVec 32).toNat + 4) % FUnk = 0x6000_536e by decide,
            show (0x611f_fef4 - 0x611f_c000) / 4 = 4029 by decide] using hM3
        have hByte : ∀ j < 11, st3.mach.data.dmem.get? (BitVec.ofNat 32 (0x611f_fef5 + j)) =
            some (UInt8.ofNat ([2, 0, 0, 9, 1, 0, 0, 0, 0, 0, 0].getD j 0)) := fun j hj => by
          rw [hNe3 _ (by intro hEq; have hN := congrArg BitVec.toNat hEq
                         rw [hSp, hI1320,
                           hAddr0] at hN
                         simp [Nat.mod_eq_of_lt (by omega : 0x611f_fef5 + j < 2 ^ 32)] at hN;
                           omega),
              hPr2 _ (by
                rw [BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : 0x611f_fef5 + j < 2 ^ 32)]; omega)
                     (by
                       rw [BitVec.toNat_ofNat,
                       Nat.mod_eq_of_lt (by omega : 0x611f_fef5 + j < 2 ^ 32)]; omega)]
          exact hGet1 j (by simp; omega)
        have hB0 : st3.mach.data.dmem.get? (RX_SRAM_HI_BASE + BitVec.ofNat 32 (4 * 4029)) =
          some 0 := by
          rw [hSp, hS11, hI1320, hAddr0] at hGet3; exact hGet3
        have hM3b := f_sramHi_word_of_4bytes (wIdx := 4029) (b0 := 0) (b1 := 2) (b2 := 0) (b3 := 0)
          hM3a (by decide) hB0 (hByte 0 (by decide)) (hByte 1 (by decide)) (hByte 2 (by decide))
        have hM3c := f_sramHi_word_of_4bytes (wIdx := 4030) (b0 := 9) (b1 := 1) (b2 := 0) (b3 := 0)
          hM3b (by decide) (hByte 3 (by decide)) (hByte 4 (by decide)) (hByte 5 (by decide))
            (hByte 6 (by decide))
        have hM3e := f_sramHi_word_of_4bytes (wIdx := 4031) (b0 := 0) (b1 := 0) (b2 := 0) (b3 := 0)
          hM3c (by decide) (hByte 7 (by decide)) (hByte 8 (by decide)) (hByte 9 (by decide))
            (hByte 10 (by decide))
        have hM3d : FStateMatches 0
            { s2 with
              pc := 0x6000_536e, dt := s2.dt + 1,
              sramHi :=
                ((s2.sramHi.set 6 4029 0x0000_0200).set 6 4030 0x0000_0109).set 6 4031 0 } st3 := by
          have hM3e' : FStateMatches 0
              { s2 with
                pc := 0x6000_536e, dt := s2.dt + 1,
                sramHi :=
                  (((s2.sramHi.set 6 4029 FUnk).set 6 4029 0x0000_0200).set 6 4030 0x0000_0109).set
                  6 4031 0 } st3 := hM3e
          refine ⟨hM3e'.1, hM3e'.2.1, hM3e'.2.2.1, hM3e'.2.2.2.1, hM3e'.2.2.2.2.1,
            fun i hi hlt => ?_⟩
          have hG
            : ((((s2.sramHi.set 6 4029 FUnk).set 6 4029 0x0000_0200).set 6 4030 0x0000_0109).set 6
            4031 0).get 6 i =
              (((s2.sramHi.set 6 4029 0x0000_0200).set 6 4030 0x0000_0109).set 6 4031 0).get 6 i :=
                by
            by_cases h31 : 4031 = i
            · subst h31; rw [Tree4.get_set_same, Tree4.get_set_same]
            · rw [Tree4.get_set_ne 6 _ 4031 i _ (by decide) hi h31,
                Tree4.get_set_ne 6 _ 4031 i _ (by decide) hi h31]
              by_cases h30 : 4030 = i
              · subst h30; rw [Tree4.get_set_same, Tree4.get_set_same]
              · rw [Tree4.get_set_ne 6 _ 4030 i _ (by decide) hi h30,
                  Tree4.get_set_ne 6 _ 4030 i _ (by decide) hi h30]
                by_cases h29 : 4029 = i
                · subst h29; rw [Tree4.get_set_same, Tree4.get_set_same]
                · rw [Tree4.get_set_ne 6 _ 4029 i _ (by decide) hi h29,
                      Tree4.get_set_ne 6 _ 4029 i _ (by decide) hi h29,
                      Tree4.get_set_ne 6 _ 4029 i _ (by decide) hi h29]
          have h1 := hM3e'.2.2.2.2.2 i hi (by change _ < FUnk; rwa [hG])
          change Mem.loadInt st3.mach.data.dmem _ 4 = some (_ : Int); rwa [← hG]
        by_cases hC : fSnapCheckTree 0x6000536e 1686000 site2EndRegs site2EndLo site2EndHi
            { s2 with
              pc := 0x6000_536e, dt := s2.dt + 1,
              sramHi :=
                ((s2.sramHi.set 6 4029 0x0000_0200).set 6 4030 0x0000_0109).set 6 4031 0 } = true
        · exact ⟨st3, boot0StepsAvoids_trans (boot0StepsAvoids_trans hB1 hB2) hB3, hInv3,
            nonSramEq_trans hNs1 (nonSramEq_trans hNs2 hNs3),
            boot0NoBioMmio_trans_steps hB1.1 (boot0Steps_trans hB2.1 hB3.1) hNb1
              (boot0NoBioMmio_trans_steps hB2.1 hB3.1 hNb2 hNb3),
            fSnapCheckTree_sound (by decide) (by decide) (by decide) hM3d hC⟩
        · have hF : fSnapCheckTree 0x6000536e 1686000 site2EndRegs site2EndLo site2EndHi
              { s2 with
                pc := 0x6000_536e, dt := s2.dt + 1,
                sramHi :=
                  ((s2.sramHi.set 6 4029 0x0000_0200).set 6 4030 0x0000_0109).set 6 4031 0 } =
                  false := by
            cases hc : fSnapCheckTree 0x6000536e 1686000 site2EndRegs site2EndLo site2EndHi
              { s2 with
                pc := 0x6000_536e, dt := s2.dt + 1,
                sramHi :=
                  ((s2.sramHi.set 6 4029 0x0000_0200).set 6 4030 0x0000_0109).set 6 4031 0 } with
            | false => rfl
            | true => exact absurd hc hC
          simp [hF] at hRun

public section

/-- **Phase 2 Part 1 (`0x6000_44b4 → 0x6001_1232`, `38,395` steps, `<= std3`):** -/
theorem fiveCore_sc1_pre_trace (x : BitVec 32) {stEarlyEnd : MmioState 32}
    (hInv : FiveCoreRealMemInv x stEarlyEnd.mach.data.dmem)
    (hM : FStateMatches 0 earlyEndFSnap stEarlyEnd) :
    ∃ stDecomp : MmioState 32,
      Boot0StepsAvoids earlyEnv (fun p => p2AvoidExcept 0x6000_44b4#32 p =
        true) 38395 stEarlyEnd stDecomp ∧
      (∀ j, 0 < j → j < 38395 → ∀ sj,
        Boot0Steps earlyEnv j stEarlyEnd sj → p2AvoidAll (pc32 sj) = true) ∧
      FiveCoreRealMemInv x stDecomp.mach.data.dmem ∧
      NonSramEq stEarlyEnd.mach.data.dmem stDecomp.mach.data.dmem ∧
      Boot0NoBioMmio stEarlyEnd stDecomp ∧
      FStateMatches 0 sc1PreEndFSnap stDecomp := by
  obtain ⟨stInit, hBInit, hInvInit, hNsInit, hNbInit, hMInit⟩ := p0First_sound x hInv hM
  obtain ⟨st0, hB0, hInv0, hNs0, hNb0, hM0⟩ := p0G0_sound x hInvInit hMInit
  obtain ⟨st1, hB1, hInv1, hNs1, hNb1, hM1⟩ := p0G1_sound x hInv0 hM0
  have hBA1 := boot0StepsAvoids_trans hB0 hB1
  have hNsA1 := nonSramEq_trans hNs0 hNs1
  have hNbA1 := boot0NoBioMmio_trans_steps hB0.1 hB1.1 hNb0 hNb1
  obtain ⟨st2, hB2, hInv2, hNs2, hNb2, hM2⟩ := p0G2_sound x hInv1 hM1
  have hBA2 := boot0StepsAvoids_trans hBA1 hB2
  have hNsA2 := nonSramEq_trans hNsA1 hNs2
  have hNbA2 := boot0NoBioMmio_trans_steps hBA1.1 hB2.1 hNbA1 hNb2
  obtain ⟨st3, hB3, hInv3, hNs3, hNb3, hM3⟩ := p0G3_sound x hInv2 hM2
  have hBA3 := boot0StepsAvoids_trans hBA2 hB3
  have hNsA3 := nonSramEq_trans hNsA2 hNs3
  have hNbA3 := boot0NoBioMmio_trans_steps hBA2.1 hB3.1 hNbA2 hNb3
  obtain ⟨st4, hB4, hInv4, hNs4, hNb4, hM4⟩ := p0G4_sound x hInv3 hM3
  have hBA4 := boot0StepsAvoids_trans hBA3 hB4
  have hNsA4 := nonSramEq_trans hNsA3 hNs4
  have hNbA4 := boot0NoBioMmio_trans_steps hBA3.1 hB4.1 hNbA3 hNb4
  obtain ⟨st5, hB5, hInv5, hNs5, hNb5, hM5⟩ := p0G5_sound x hInv4 hM4
  have hBA5 := boot0StepsAvoids_trans hBA4 hB5
  have hNsA5 := nonSramEq_trans hNsA4 hNs5
  have hNbA5 := boot0NoBioMmio_trans_steps hBA4.1 hB5.1 hNbA4 hNb5
  obtain ⟨st6, hB6, hInv6, hNs6, hNb6, hM6⟩ := site1_sound x hInv5 hM5
  have hBA6 := boot0StepsAvoids_trans hBA5 hB6
  have hNsA6 := nonSramEq_trans hNsA5 hNs6
  have hNbA6 := boot0NoBioMmio_trans_steps hBA5.1 hB6.1 hNbA5 hNb6
  obtain ⟨st7, hB7, hInv7, hNs7, hNb7, hM7⟩ := p1G0_sound x hInv6 hM6
  have hBA7 := boot0StepsAvoids_trans hBA6 hB7
  have hNsA7 := nonSramEq_trans hNsA6 hNs7
  have hNbA7 := boot0NoBioMmio_trans_steps hBA6.1 hB7.1 hNbA6 hNb7
  obtain ⟨st8, hB8, hInv8, hNs8, hNb8, hM8⟩ := site2_sound x hInv7 hM7
  have hBA8 := boot0StepsAvoids_trans hBA7 hB8
  have hNsA8 := nonSramEq_trans hNsA7 hNs8
  have hNbA8 := boot0NoBioMmio_trans_steps hBA7.1 hB8.1 hNbA7 hNb8
  obtain ⟨st9, hB9, hInv9, hNs9, hNb9, hM9⟩ := p2G0_sound x hInv8 hM8
  have hBA9 := boot0StepsAvoids_trans hBA8 hB9
  have hNsA9 := nonSramEq_trans hNsA8 hNs9
  have hNbA9 := boot0NoBioMmio_trans_steps hBA8.1 hB9.1 hNbA8 hNb9
  obtain ⟨st10, hB10, hInv10, hNs10, hNb10, hM10⟩ := p2G1_sound x hInv9 hM9
  have hBA10 := boot0StepsAvoids_trans hBA9 hB10
  have hNsA10 := nonSramEq_trans hNsA9 hNs10
  have hNbA10 := boot0NoBioMmio_trans_steps hBA9.1 hB10.1 hNbA9 hNb10
  obtain ⟨st11, hB11, hInv11, hNs11, hNb11, hM11⟩ := p2G2_sound x hInv10 hM10
  have hBA11 := boot0StepsAvoids_trans hBA10 hB11
  have hNsA11 := nonSramEq_trans hNsA10 hNs11
  have hNbA11 := boot0NoBioMmio_trans_steps hBA10.1 hB11.1 hNbA10 hNb11
  obtain ⟨st12, hB12, hInv12, hNs12, hNb12, hM12⟩ := p2G3_sound x hInv11 hM11
  have hBA12 := boot0StepsAvoids_trans hBA11 hB12
  have hNsA12 := nonSramEq_trans hNsA11 hNs12
  have hNbA12 := boot0NoBioMmio_trans_steps hBA11.1 hB12.1 hNbA11 hNb12
  obtain ⟨st13, hB13, hInv13, hNs13, hNb13, hM13⟩ := p2G4_sound x hInv12 hM12
  have hBA13 := boot0StepsAvoids_trans hBA12 hB13
  have hNsA13 := nonSramEq_trans hNsA12 hNs13
  have hNbA13 := boot0NoBioMmio_trans_steps hBA12.1 hB13.1 hNbA12 hNb13
  obtain ⟨st14, hB14, hInv14, hNs14, hNb14, hM14⟩ := p2G5_sound x hInv13 hM13
  have hBA14 := boot0StepsAvoids_trans hBA13 hB14
  have hNsA14 := nonSramEq_trans hNsA13 hNs14
  have hNbA14 := boot0NoBioMmio_trans_steps hBA13.1 hB14.1 hNbA13 hNb14
  obtain ⟨st15, hB15, hInv15, hNs15, hNb15, hM15⟩ := p2G6_sound x hInv14 hM14
  have hBA15 := boot0StepsAvoids_trans hBA14 hB15
  have hNsA15 := nonSramEq_trans hNsA14 hNs15
  have hNbA15 := boot0NoBioMmio_trans_steps hBA14.1 hB15.1 hNbA14 hNb15
  obtain ⟨st16, hB16, hInv16, hNs16, hNb16, hM16⟩ := p2G7_sound x hInv15 hM15
  have hBA16 := boot0StepsAvoids_trans hBA15 hB16
  have hNsA16 := nonSramEq_trans hNsA15 hNs16
  have hNbA16 := boot0NoBioMmio_trans_steps hBA15.1 hB16.1 hNbA15 hNb16
  obtain ⟨st17, hB17, hInv17, hNs17, hNb17, hM17⟩ := p2G8_sound x hInv16 hM16
  have hBA17 := boot0StepsAvoids_trans hBA16 hB17
  have hNsA17 := nonSramEq_trans hNsA16 hNs17
  have hNbA17 := boot0NoBioMmio_trans_steps hBA16.1 hB17.1 hNbA16 hNb17
  have hRestEx : Boot0StepsAvoids earlyEnv (fun p => p2AvoidExcept 0x6000_44b4#32 p =
    true) 38394 stInit st17 :=
    ⟨hBA17.1, fun j hj sj hSj => by
      have h1 := hBA17.2 j hj sj hSj
      unfold p2AvoidExcept; simp [h1]⟩
  have hPosAv : ∀ j, 0 < j → j < 38395 → ∀ sj, Boot0Steps earlyEnv j stEarlyEnd sj →
      p2AvoidAll (pc32 sj) = true := fun j hj1 hjLt sj hSj =>
    hBA17.2 (j - 1) (by omega) sj (boot0Steps_suffix_of_le hBInit.1 hSj (by omega))
  exact ⟨st17, boot0StepsAvoids_trans hBInit hRestEx, hPosAv, hInv17,
    nonSramEq_trans hNsInit hNsA17,
    boot0NoBioMmio_trans_steps hBInit.1 hRestEx.1 hNbInit hNbA17, hM17⟩

end -- public section

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_sc1_pre_trace'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiveCore_sc1_pre_trace

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
