/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0EarlySnaps
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0Mtvec
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Bv1Kit

/-!
# Early-Init Segment 4 (`stMidH2 → stHash → stB6 → stEarlyEnd`, `10,736` steps)

Strictly Tier-0 (`<= std3`, zero `sorry`/`native_decide`/`bv_decide`/`axiom`/`unsafe`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Bv1Kit (es_false)

private def earlyNoMt4 (p : BitVec 32) : Bool :=
  earlyAvoidAll p && (p != 0x6000_0450#32) && (p != 0x6000_3684#32)

private def earlyNoMt4Hash (p : BitVec 32) : Bool :=
  (p == 0x6000_3eb4#32) || earlyNoMt4 p

private def seg4CacheC3 : FCache :=
  fCachePopTree earlyNoMt4 (.node
  (.node
    (.leaf [(0x60003bc2, 1), (0x60003bf2, 1), (0x60003c24, 1), (0x60003c54, 1)])
    (.leaf [(0x60003c84, 1), (0x60003cb4, 1), (0x60003ce4, 1), (0x60003d14, 1)]))
  (.node
    (.leaf [(0x60003d44, 16), (0x60003d70, 16), (0x60003d98, 16), (0x60003dc4, 16)])
    (.node
      (.leaf [(0x60003df0, 16), (0x60003e16, 16)])
      (.leaf [(0x60003e38, 16), (0x60003e60, 7), (0x60003e92, 13)])))) (.leaf none)
private def seg4CacheHash1 : FCache :=
  fCachePopRange earlyNoMt4Hash 0x6000_3eb4 1 (.leaf none)
private def seg4CacheC4 : FCache :=
  fCachePopTree earlyNoMt4 (.node
  (.node
    (.node
      (.node
        (.leaf [(0x600021d2, 16), (0x600021fa, 16)])
        (.leaf [(0x6000222c, 5), (0x60002248, 13), (0x60003eb4, 16)]))
      (.node
        (.leaf [(0x60003eea, 16), (0x60003f26, 16)])
        (.leaf [(0x60003f5a, 16), (0x60003f90, 16), (0x60003fc6, 16)])))
    (.node
      (.node
        (.leaf [(0x60003ff6, 13), (0x600040c0, 16)])
        (.leaf [(0x600040e6, 16), (0x60004122, 16), (0x6000415e, 16)]))
      (.node
        (.leaf [(0x6000418e, 16), (0x600041bc, 16), (0x600041f2, 13)])
        (.leaf [(0x60004326, 9), (0x60004360, 11), (0x600043c6, 9)]))))
  (.node
    (.node
      (.node
        (.leaf [(0x60004400, 8), (0x6000443a, 1)])
        (.leaf [(0x6000445c, 3), (0x60004486, 5), (0x600075d6, 10)]))
      (.node
        (.leaf [(0x6000c3cc, 16), (0x6000c3f2, 5), (0x6000c4ce, 2)])
        (.leaf [(0x6000c524, 16), (0x6000c550, 12), (0x60013d22, 16)])))
    (.node
      (.node
        (.leaf [(0x60013d44, 16), (0x60013d74, 16)])
        (.leaf [(0x60013da6, 14), (0x60013dd4, 10), (0x60013df4, 16)]))
      (.node
        (.leaf [(0x60013e28, 16), (0x60013e5a, 1), (0x60013e68, 8)])
        (.leaf [(0x60013e98, 16), (0x60013ece, 2), (0x60013ede, 9)]))))) (.leaf none)

private theorem seg4CacheC3_valid : FCacheValid earlyNoMt4 seg4CacheC3 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private theorem seg4CacheHash1_valid : FCacheValid earlyNoMt4Hash seg4CacheHash1 :=
  fCachePopRange_valid _ _ _ _ (fCacheEmpty_valid _)

private theorem seg4CacheC4_valid : FCacheValid earlyNoMt4 seg4CacheC4 :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def seg4RunC3 (x : BitVec 32) : Option FState := do
  let sH ← fRun seg4CacheC3 x earlyFMmio 14 6639 earlyMidH2Snap
  if !fSnapCheckTree 0x6000_3eb4 1662062 earlyHashRegs earlyHashLo earlyHashHi sH then none
  some sH

private theorem seg4RunC3_isSome (x : BitVec 32) : (seg4RunC3 x).isSome = true := rfl

private def seg4RunC4 (x : BitVec 32) : Option FState := do
  let sH1 ← fRun seg4CacheHash1 x earlyFMmio 2 1 earlyHashSnap
  let sB6 ← fRun seg4CacheC4 x earlyFMmio 14 4081 sH1
  if !(sB6.pc == 0x6000_4404) then none
  let sEnd ← fRun seg4CacheC4 x earlyFMmio 6 15 sB6
  if !fSnapCheckTree 0x6000_44b4 1666159 earlyEndFRegs earlyEndFLo earlyEndFHi sEnd then none
  some sEnd

private theorem seg4RunC4_isSome (x : BitVec 32) : (seg4RunC4 x).isSome = true := rfl

public theorem early_seg4_trace (x : BitVec 32) {stMidH2 : MmioState 32}
    (hInvMid : FiveCoreRealMemInv x stMidH2.mach.data.dmem)
    (hMMid : FStateMatches 0 earlyMidH2Snap stMidH2) :
    ∃ (stHash stB6 stEarlyEnd : MmioState 32),
      Boot0StepsAvoids earlyEnv (fun p => earlyAvoidAll p = true) 6639 stMidH2 stHash ∧
      Boot0Steps earlyEnv 4082 stHash stB6 ∧
      (∀ j, 0 < j → j < 4082 → ∀ sj, Boot0Steps earlyEnv j stHash sj →
        earlyAvoidAll (pc32 sj) = true) ∧
      Boot0StepsAvoids earlyEnv (fun p => earlyAvoidAll p = true) 15 stB6 stEarlyEnd ∧
      stHash.mach.pc = pc64 0x6000_3eb4#32 ∧
      stB6.mach.pc = pc64 0x6000_4404#32 ∧ FiveCoreRealMemInv x stB6.mach.data.dmem ∧
      IrqCsrsEq stHash.mach.data.csrs stB6.mach.data.csrs ∧
      FiveCoreRealMemInv x stEarlyEnd.mach.data.dmem ∧
      NonSramEq stMidH2.mach.data.dmem stEarlyEnd.mach.data.dmem ∧
      Boot0NoBioMmio stMidH2 stEarlyEnd ∧
      stEarlyEnd.mach.data.csrs.mtvec = stMidH2.mach.data.csrs.mtvec ∧
      FStateMatches 0 earlyEndFSnap stEarlyEnd := by
  have h1S := seg4RunC3_isSome x
  unfold seg4RunC3 at h1S; dsimp only [Bind.bind, Option.bind] at h1S
  cases hC3 : fRun seg4CacheC3 x earlyFMmio 14 6639 earlyMidH2Snap with
  | none => rw [hC3] at h1S; cases h1S
  | some sH =>
    rw [hC3] at h1S; dsimp only at h1S
    by_cases cH : fSnapCheckTree 0x6000_3eb4 1662062 earlyHashRegs earlyHashLo earlyHashHi sH = true
    · obtain ⟨stHash, hBC3, hInvH, hNsC3, hNbC3, _, hMH⟩ :=
        fRun_sound earlyEnv 14 6639 seg4CacheC3_valid earlyEnv_agrees hInvMid hMMid hC3
      have hSnapH := fSnapCheckTree_sound (by decide) (by decide) (by decide) hMH cH
      have h2S := seg4RunC4_isSome x
      unfold seg4RunC4 at h2S; dsimp only [Bind.bind, Option.bind] at h2S
      cases hH1 : fRun seg4CacheHash1 x earlyFMmio 2 1 earlyHashSnap with
      | none => rw [hH1] at h2S; cases h2S
      | some sH1 =>
        rw [hH1] at h2S; dsimp only at h2S
        cases hB6 : fRun seg4CacheC4 x earlyFMmio 14 4081 sH1 with
        | none => rw [hB6] at h2S; cases h2S
        | some sB6 =>
          rw [hB6] at h2S; dsimp only at h2S
          by_cases cB6 : (sB6.pc == 0x6000_4404) = true
          · simp only [cB6, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2S
            have hB6Pc : sB6.pc = 0x6000_4404 := beq_iff_eq.mp cB6
            cases hEnd : fRun seg4CacheC4 x earlyFMmio 6 15 sB6 with
            | none => rw [hEnd] at h2S; cases h2S
            | some sEnd =>
              rw [hEnd] at h2S; dsimp only at h2S
              by_cases cEnd :
                  fSnapCheckTree 0x6000_44b4 1666159 earlyEndFRegs earlyEndFLo earlyEndFHi sEnd =
                    true
              · obtain ⟨stH1, hBH1, hInvH1, hNsH1, hNbH1, hIrqH1, hMH1⟩ :=
                  fRun_sound earlyEnv 2 1 seg4CacheHash1_valid earlyEnv_agrees hInvH hSnapH hH1
                obtain ⟨stB6, hBB6, hInvB6, hNsB6, hNbB6, hIrqB6, hMB6⟩ :=
                  fRun_sound earlyEnv 14 4081 seg4CacheC4_valid earlyEnv_agrees hInvH1 hMH1 hB6
                obtain ⟨stEnd, hBEnd, hInvEnd, hNsEnd, hNbEnd, _, hMEnd⟩ :=
                  fRun_sound earlyEnv 6 15 seg4CacheC4_valid earlyEnv_agrees hInvB6 hMB6 hEnd
                have hToAv : ∀ {n : Nat} {a b : MmioState 32},
                    Boot0StepsAvoids earlyEnv (fun p => earlyNoMt4 p = true) n a b →
                    Boot0StepsAvoids earlyEnv (fun p => earlyAvoidAll p = true) n a b :=
                  fun h => ⟨h.1, fun j hj sj hSj => by
                    have hp := h.2 j hj sj hSj; unfold earlyNoMt4 at hp
                    simp only [Bool.and_eq_true] at hp; exact hp.1.1⟩
                have hMt1 := (boot0StepsAvoids_preserves_mtvec (fun p hp => by
                  unfold earlyNoMt4 at hp
                  simp only [Bool.and_eq_true, bne_iff_ne] at hp; exact ⟨hp.1.2, hp.2⟩)
                  (by unfold pc32; rw [hMMid.2.1, pc32_pc64]) hBC3).2
                have hMt2 := (boot0StepsAvoids_preserves_mtvec (fun p hp => by
                  unfold earlyNoMt4Hash earlyNoMt4 at hp
                  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hp
                  rcases hp with hE | hp
                  · rw [hE]; decide
                  · exact ⟨hp.1.2, hp.2⟩)
                  (by unfold pc32; rw [hSnapH.2.1, pc32_pc64]) hBH1).2
                have hMt3 := (boot0StepsAvoids_preserves_mtvec (fun p hp => by
                  unfold earlyNoMt4 at hp
                  simp only [Bool.and_eq_true, bne_iff_ne] at hp; exact ⟨hp.1.2, hp.2⟩)
                  (by unfold pc32; rw [hMH1.2.1, pc32_pc64])
                  (boot0StepsAvoids_trans hBB6 hBEnd)).2
                obtain ⟨hHashB6, hHashB6Av⟩ := early_step1_plus_av hBH1.1 (hToAv hBB6)
                exact ⟨stHash, stB6, stEnd, hToAv hBC3, hHashB6, hHashB6Av, hToAv hBEnd,
                  hSnapH.2.1, hB6Pc ▸ hMB6.2.1, hInvB6, hIrqH1.trans hIrqB6, hInvEnd,
                  nonSramEq_trans hNsC3 (nonSramEq_trans hNsH1 (nonSramEq_trans hNsB6 hNsEnd)),
                  boot0NoBioMmio_trans_steps hBC3.1 (boot0Steps_trans hHashB6 hBEnd.1) hNbC3
                    (boot0NoBioMmio_trans_steps hBH1.1 (boot0Steps_trans hBB6.1 hBEnd.1) hNbH1
                      (boot0NoBioMmio_trans_steps hBB6.1 hBEnd.1 hNbB6 hNbEnd)),
                  hMt3.trans (hMt2.trans hMt1),
                  fSnapCheckTree_sound (by decide) (by decide) (by decide) hMEnd cEnd⟩
              · rw [es_false cEnd] at h2S; simp at h2S
          · rw [es_false cB6] at h2S; simp at h2S
    · rw [es_false cH] at h1S; simp at h1S

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.early_seg4_trace'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms early_seg4_trace

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
