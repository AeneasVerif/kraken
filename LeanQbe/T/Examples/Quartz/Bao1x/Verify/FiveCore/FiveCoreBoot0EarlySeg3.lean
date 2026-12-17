/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0EarlySnaps
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0Mtvec
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Bv1Kit

/-!
# Early-Init Segment 3 (`stB5 → stMidH1 → stMidH2`, `13,276` steps)

Strictly Tier-0 (`<= std3`, zero `sorry`/`native_decide`/`bv_decide`/`axiom`/`unsafe`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Bv1Kit (es_false)

private def earlyNoMt3 (p : BitVec 32) : Bool :=
  earlyAvoidAll p && (p != 0x6000_0450#32) && (p != 0x6000_3684#32)

private def seg3CacheC1 : FCache :=
  fCachePopTree earlyNoMt3 (.node
  (.node
    (.leaf [(0x60003b16, 2), (0x60003b3a, 1)])
    (.leaf [(0x60003b5c, 16), (0x60003b9c, 16), (0x60003bd2, 16)]))
  (.node
    (.leaf [(0x60003bfa, 16), (0x60003c22, 16), (0x60003c4c, 16)])
    (.leaf [(0x60003c76, 7), (0x60003e34, 16), (0x60003e5e, 6)]))) (.leaf none)
private def seg3CacheC2 : FCache :=
  fCachePopTree earlyNoMt3 (.node
  (.node
    (.leaf [(0x60003bc2, 1), (0x60003bf2, 1), (0x60003c24, 1)])
    (.leaf [(0x60003c54, 16), (0x60003c7e, 16), (0x60003ca8, 16)]))
  (.node
    (.leaf [(0x60003cd0, 16), (0x60003cfa, 16), (0x60003d22, 16)])
    (.leaf [(0x60003d48, 16), (0x60003d72, 2), (0x60003e34, 16), (0x60003e5e, 6)]))) (.leaf none)

private theorem seg3CacheC1_valid : FCacheValid earlyNoMt3 seg3CacheC1 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private theorem seg3CacheC2_valid : FCacheValid earlyNoMt3 seg3CacheC2 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def seg3RunC1 (x : BitVec 32) : Option FState := do
  let s1 ← fRun seg3CacheC1 x earlyFMmio 14 6638 earlyB5Snap
  if !fSnapCheckTree 0x60003e60 1648785 earlyMidH1Regs earlyMidH1Lo earlyMidH1Hi s1 then none
  some s1

private theorem seg3RunC1_isSome (x : BitVec 32) : (seg3RunC1 x).isSome = true := rfl

private def seg3RunC2 (x : BitVec 32) : Option FState := do
  let s2 ← fRun seg3CacheC2 x earlyFMmio 14 6638 earlyMidH1Snap
  if !fSnapCheckTree 0x60003d44 1655423 earlyMidH2Regs earlyMidH2Lo earlyMidH2Hi s2 then none
  some s2

private theorem seg3RunC2_isSome (x : BitVec 32) : (seg3RunC2 x).isSome = true := rfl

public theorem early_seg3_trace (x : BitVec 32) {stB5 : MmioState 32}
    (hInvB5 : FiveCoreRealMemInv x stB5.mach.data.dmem)
    (hMB5 : FStateMatches 0 earlyB5Snap stB5) :
    ∃ stMidH2 : MmioState 32,
      Boot0StepsAvoids earlyEnv (fun p => earlyAvoidAll p = true) 13276 stB5 stMidH2 ∧
      FiveCoreRealMemInv x stMidH2.mach.data.dmem ∧
      NonSramEq stB5.mach.data.dmem stMidH2.mach.data.dmem ∧
      Boot0NoBioMmio stB5 stMidH2 ∧
      stMidH2.mach.data.csrs.mtvec = stB5.mach.data.csrs.mtvec ∧
      FStateMatches 0 earlyMidH2Snap stMidH2 := by
  have h1S := seg3RunC1_isSome x
  unfold seg3RunC1 at h1S; dsimp only [Bind.bind, Option.bind] at h1S
  cases h1 : fRun seg3CacheC1 x earlyFMmio 14 6638 earlyB5Snap with
  | none => rw [h1] at h1S; cases h1S
  | some s1 =>
    rw [h1] at h1S; dsimp only at h1S
    by_cases c1 :
        fSnapCheckTree 0x60003e60 1648785 earlyMidH1Regs earlyMidH1Lo earlyMidH1Hi s1 = true
    · obtain ⟨st1, hB1, hInv1, hNs1, hNb1, _, hM1⟩ :=
        fRun_sound earlyEnv 14 6638 seg3CacheC1_valid earlyEnv_agrees hInvB5 hMB5 h1
      have hSnap1 := fSnapCheckTree_sound (by decide) (by decide) (by decide) hM1 c1
      have h2S := seg3RunC2_isSome x
      unfold seg3RunC2 at h2S; dsimp only [Bind.bind, Option.bind] at h2S
      cases h2 : fRun seg3CacheC2 x earlyFMmio 14 6638 earlyMidH1Snap with
      | none => rw [h2] at h2S; cases h2S
      | some s2 =>
        rw [h2] at h2S; dsimp only at h2S
        by_cases c2 :
            fSnapCheckTree 0x60003d44 1655423 earlyMidH2Regs earlyMidH2Lo earlyMidH2Hi s2 = true
        · obtain ⟨st2, hB2, hInv2, hNs2, hNb2, _, hM2⟩ :=
            fRun_sound earlyEnv 14 6638 seg3CacheC2_valid earlyEnv_agrees hInv1 hSnap1 h2
          have hB12 : Boot0StepsAvoids earlyEnv (fun p => earlyNoMt3 p = true) 13276 stB5 st2 :=
            boot0StepsAvoids_trans hB1 hB2
          have hMt := (boot0StepsAvoids_preserves_mtvec (fun p hp => by
            unfold earlyNoMt3 at hp
            simp only [Bool.and_eq_true, bne_iff_ne] at hp; exact ⟨hp.1.2, hp.2⟩)
            (by unfold pc32; rw [hMB5.2.1, pc32_pc64]) hB12).2
          have hB12Av :
              Boot0StepsAvoids earlyEnv (fun p => earlyAvoidAll p = true) 13276 stB5 st2 :=
            ⟨hB12.1, fun j hj sj hSj => by
              have hp := hB12.2 j hj sj hSj; unfold earlyNoMt3 at hp
              simp only [Bool.and_eq_true] at hp; exact hp.1.1⟩
          exact ⟨st2, hB12Av,
            hInv2, nonSramEq_trans hNs1 hNs2, boot0NoBioMmio_trans_steps hB1.1 hB2.1 hNb1 hNb2, hMt,
            fSnapCheckTree_sound (by decide) (by decide) (by decide) hM2 c2⟩
        · rw [es_false c2] at h2S; simp at h2S
    · rw [es_false c1] at h1S; simp at h1S

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.early_seg3_trace'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms early_seg3_trace

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
