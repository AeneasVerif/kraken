/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio.ThreePlusOneGhash
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# BaoWeb Live `3+1` Global 4-Core Universal CT & Constructive Non-Vacuity Witness
(`P256.Ecdh3Bio.ThreePlusOneCtWitness`)

Completes the `P256/Ecdh3Bio ⊗ Ghash` `3+1` proof layer over `ThreePlusOneGhash`:
1. **`ecdh3_ghash_universal_ct`:** global 4-core CT secret-independence (`corePcTrace` across all
   4 cores + `coreStatusTrace` + `ImemRam.qImemRam_obs_irrelevant`) across arbitrary secret ECDH
   inputs `inp₁, inp₂` AND secret GHASH keys `H₁, H₂`, accumulators `Y₀₁, Y₀₂`, and equal-length
   DMA payloads `blocks₁, blocks₂` under ANY 4-core `IsCryptoEnvBioEvent` interleaving.
2. **`ecdh3bio_ghash_3plus1_init_witness`:** constructive non-vacuity witness with all 4 real
   linked firmware binaries (`p256_ecdh_3core_c{0,1,2}` + `ghash_shoup22_dma_c3`), NIST P-256
   generator `(Gx, Gy)`, `Ifram0Window0Ok`, `FilterProtectsWord`, and `qPicoRv32` reset +
   `CoreBoundaryRel 3` states.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio

open Kraken
open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.AesBitsliced
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash

@[expose] public section

/-! ## 1. Global 4-Core Universal-Schedule CT (`ecdh3_ghash_universal_ct`) -/

private theorem coreStatusTrace_length (s : BioSystem) (evs : List BioEvent) :
    (coreStatusTrace s evs).length = evs.length := by
  induction evs generalizing s with
  | nil => rfl
  | cons _ _ ih => simp [coreStatusTrace, ih]

private theorem coreStatusTrace_core3_getElem (s : BioSystem) (clks : List (BitVec 30))
    (hen : s.coreEnabled.get 3 = true) (k : Nat) (hk : k < clks.length) :
    (coreStatusTrace s (clks.map fun clk => BioEvent.coreStep 3 clk))[k]'(by
      rw [coreStatusTrace_length, List.length_map]
      exact hk) =
      some (stepCore 3
        (bioCoreSteps 3 (s.cores.get 3) s.shared (nonQuantumEnvs (clks.take k))).1
        (bioCoreSteps 3 (s.cores.get 3) s.shared (nonQuantumEnvs (clks.take k))).2
        { quantum := false, clkCount := clks[k]'hk }).2.2 := by
  induction clks generalizing s k with
  | nil => simp at hk
  | cons clk rest ih =>
    cases k with
    | zero =>
      simp only [List.map_cons, coreStatusTrace, List.getElem_cons_zero, List.take_zero,
        nonQuantumEnvs, List.map_nil, bioCoreSteps, stepSystem, hen, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]
    | succ k' =>
      simp only [List.map_cons, coreStatusTrace, List.getElem_cons_succ, List.take_succ_cons,
        nonQuantumEnvs, bioCoreSteps]
      let s1 := (stepSystem s (.coreStep 3 clk)).1
      have hs1en : s1.coreEnabled.get 3 = true := by simp [s1, stepSystem, hen]
      have hk' : k' < rest.length := by
        simp only [List.length_cons] at hk
        omega
      have hrec := ih s1 hs1en k' hk'
      have hs1c : s1.cores.get 3 =
          (stepCore 3 (s.cores.get 3) s.shared { clkCount := clk }).1 := by
        simp [s1, stepSystem, hen, Vec4.get_set_same]
      have hs1sh : s1.shared = (stepCore 3 (s.cores.get 3) s.shared { clkCount := clk }).2.1 := by
        simp [s1, stepSystem, hen]
      dsimp only [s1] at hrec hs1c hs1sh
      simpa only [hs1c, hs1sh, nonQuantumEnvs] using hrec

private theorem feedP256Ecdh3Inputs_ghash_spec {s₀ : BioSystem} {inp : P256Ecdh3Input}
    {jobs lastAck dmaBase : BitVec 32} {h : GhashBlock} {blocks : List GhashBlock}
    {isOneShot reloadH resetY : Bool}
    (hPoll : GhashCore3PollReady (s₀.cores.get 3) s₀.shared jobs lastAck)
    (hNew : ghashMbCmd s₀.shared ≠ lastAck)
    (hOp : ghashMbBody s₀.shared ⟨0, by decide⟩ = if isOneShot then 3#32 else 2#32)
    (hPtr : ghashMbBody s₀.shared ⟨2, by decide⟩ = dmaBase)
    (hNum : ghashMbBody s₀.shared ⟨3, by decide⟩ = BitVec.ofNat 32 blocks.length)
    (hF0 : (ghashMbBody s₀.shared ⟨4, by decide⟩).getLsbD 0 = resetY)
    (hF1 : (ghashMbBody s₀.shared ⟨4, by decide⟩).getLsbD 1 = reloadH)
    (hBuf : GhashDmaBufOk s₀.shared.filter dmaBase blocks.length)
    (hDma : GhashExtHasBlocks s₀.shared dmaBase blocks)
    (hK : if reloadH then ghashMbHKey s₀.shared = h else GhashCore3KeyInstalled s₀.shared h) :
    let s := feedP256Ecdh3Inputs inp s₀
    GhashCore3PollReady (s.cores.get 3) s.shared jobs lastAck ∧
    ghashMbCmd s.shared ≠ lastAck ∧
    ghashMbBody s.shared ⟨0, by decide⟩ = (if isOneShot then 3#32 else 2#32) ∧
    ghashMbBody s.shared ⟨2, by decide⟩ = dmaBase ∧
    ghashMbBody s.shared ⟨3, by decide⟩ = BitVec.ofNat 32 blocks.length ∧
    (ghashMbBody s.shared ⟨4, by decide⟩).getLsbD 0 = resetY ∧
    (ghashMbBody s.shared ⟨4, by decide⟩).getLsbD 1 = reloadH ∧
    GhashDmaBufOk s.shared.filter dmaBase blocks.length ∧
    GhashExtHasBlocks s.shared dmaBase blocks ∧
    (if reloadH then ghashMbHKey s.shared = h else GhashCore3KeyInstalled s.shared h) := by
  have hEq3 := (feedP256Ecdh3Inputs_preserves_3plus1 inp s₀).1
  have hExt : (feedP256Ecdh3Inputs inp s₀).shared.extMem = s₀.shared.extMem :=
    hEq3.2.2.2.2.1.symm
  have hFlt : (feedP256Ecdh3Inputs inp s₀).shared.filter = s₀.shared.filter :=
    hEq3.2.2.2.2.2.symm
  refine ⟨ecdh3_ghashPollReady_of_stateEq3 hEq3 hPoll,
    by
      unfold ghashMbCmd
      rwa [hExt],
    by
      unfold ghashMbBody
      rwa [hExt],
    by
      unfold ghashMbBody
      rwa [hExt],
    by
      unfold ghashMbBody
      rwa [hExt],
    by
      unfold ghashMbBody
      rwa [hExt],
    by
      unfold ghashMbBody
      rwa [hExt],
    hFlt.symm ▸ hBuf,
    by
      unfold GhashExtHasBlocks
      rwa [hExt],
    ?_⟩
  cases reloadH with
  | true =>
    unfold ghashMbHKey ghashMbBody at hK ⊢
    rwa [hExt]
  | false => exact ecdh3_ghashKeyInstalled_of_stateEq3 hEq3 hK

/-- **Global 4-Core Universal-Schedule CT (`ecdh3_ghash_universal_ct`):**
Across arbitrary secret ECDH inputs `inp₁, inp₂ : P256Ecdh3Input` (different secret scalars
`k₁, k₂` and curve points `P₁, P₂`, plus arbitrary different secret registers/SRAM) AND arbitrary
secret GHASH keys `h₁, h₂`, accumulators `Y₀₁, Y₀₂`, and equal-length DMA payloads `blocks₁,
blocks₂`, under ANY 4-core `IsCryptoEnvBioEvent` interleaving `evs` (`(ecdh3GhashCore3Clks evs)`
length `≤ steps`):
1. ALL 4 cores emit bit-for-bit identical `corePcTrace`,
2. Global 4-core `coreStatusTrace` is bit-for-bit identical, AND
3. Private IMEM/SRAM satisfies `ImemRam.qImemRam_obs_irrelevant`. -/
theorem ecdh3_ghash_universal_ct
    {sA₀ sB₀ : BioSystem} {inp₁ inp₂ : P256Ecdh3Input}
    {jobs₁ jobs₂ lastAck₁ lastAck₂ dmaBase₁ dmaBase₂ : BitVec 32}
    {h₁ h₂ : GhashBlock} {blocks₁ blocks₂ : List GhashBlock}
    {isOneShot reloadH resetY : Bool} (evs : List BioEvent)
    (hRelImp : reloadH = true → isOneShot = true)
    (hSameLen : blocks₁.length = blocks₂.length)
    (hI012A : Ecdh3FinalizeInv012 sA₀) (hI012B : Ecdh3FinalizeInv012 sB₀)
    (hTr0Eq : (sA₀.cores.get 0).trapped = (sB₀.cores.get 0).trapped)
    (hen3A : sA₀.coreEnabled.get 3 = true) (hen3B : sB₀.coreEnabled.get 3 = true)
    (hdisjA : FifoEventsDisjointFrom3 sA₀.shared.fifoEvents)
    (hdisjB : FifoEventsDisjointFrom3 sB₀.shared.fifoEvents)
    (hPollA : GhashCore3PollReady (sA₀.cores.get 3) sA₀.shared jobs₁ lastAck₁)
    (hPollB : GhashCore3PollReady (sB₀.cores.get 3) sB₀.shared jobs₂ lastAck₂)
    (hNewA : ghashMbCmd sA₀.shared ≠ lastAck₁) (hNewB : ghashMbCmd sB₀.shared ≠ lastAck₂)
    (hOpA : ghashMbBody sA₀.shared ⟨0, by decide⟩ = if isOneShot then 3#32 else 2#32)
    (hOpB : ghashMbBody sB₀.shared ⟨0, by decide⟩ = if isOneShot then 3#32 else 2#32)
    (hPtrA : ghashMbBody sA₀.shared ⟨2, by decide⟩ = dmaBase₁)
    (hPtrB : ghashMbBody sB₀.shared ⟨2, by decide⟩ = dmaBase₂)
    (hNumA : ghashMbBody sA₀.shared ⟨3, by decide⟩ = BitVec.ofNat 32 blocks₁.length)
    (hNumB : ghashMbBody sB₀.shared ⟨3, by decide⟩ = BitVec.ofNat 32 blocks₂.length)
    (hF0A : (ghashMbBody sA₀.shared ⟨4, by decide⟩).getLsbD 0 = resetY)
    (hF0B : (ghashMbBody sB₀.shared ⟨4, by decide⟩).getLsbD 0 = resetY)
    (hF1A : (ghashMbBody sA₀.shared ⟨4, by decide⟩).getLsbD 1 = reloadH)
    (hF1B : (ghashMbBody sB₀.shared ⟨4, by decide⟩).getLsbD 1 = reloadH)
    (hBufA : GhashDmaBufOk sA₀.shared.filter dmaBase₁ blocks₁.length)
    (hBufB : GhashDmaBufOk sB₀.shared.filter dmaBase₂ blocks₂.length)
    (hDmaA : GhashExtHasBlocks sA₀.shared dmaBase₁ blocks₁)
    (hDmaB : GhashExtHasBlocks sB₀.shared dmaBase₂ blocks₂)
    (hKA : if reloadH then ghashMbHKey sA₀.shared = h₁ else GhashCore3KeyInstalled sA₀.shared h₁)
    (hKB : if reloadH then ghashMbHKey sB₀.shared = h₂ else GhashCore3KeyInstalled sB₀.shared h₂)
    (hEv : ∀ ev ∈ evs, IsCryptoEnvBioEvent ev)
    (hBound : (ecdh3GhashCore3Clks evs).length ≤
      if isOneShot then ghashOneShotSteps blocks₁.length reloadH resetY
      else ghashUpdateSteps blocks₁.length resetY) :
    let sA := feedP256Ecdh3Inputs inp₁ sA₀
    let sB := feedP256Ecdh3Inputs inp₂ sB₀
    (∀ c : CoreId, corePcTrace c sA evs = corePcTrace c sB evs) ∧
    coreStatusTrace sA evs = coreStatusTrace sB evs ∧
    (∀ st₁ st₂ : ImemRamState, ∀ inp : ImemRamIn,
      (qImemRam.stepFn st₁.toQ inp.toQ).2 = (qImemRam.stepFn st₂.toQ inp.toQ).2) := by
  intro sA sB
  obtain ⟨_, hcA, heA, _, hfeA, hFA⟩ := feedP256Ecdh3Inputs_preserves_3plus1 inp₁ sA₀
  obtain ⟨_, hcB, heB, _, hfeB, hFB⟩ := feedP256Ecdh3Inputs_preserves_3plus1 inp₂ sB₀
  have hIA : Ecdh3FinalizeInv012 sA := hFA hI012A
  have hIB : Ecdh3FinalizeInv012 sB := hFB hI012B
  obtain ⟨hPollAF, hNewAF, hOpAF, hPtrAF, hNumAF, hF0AF, hF1AF, hBufAF, hDmaAF, hKAF⟩ :=
    feedP256Ecdh3Inputs_ghash_spec (inp := inp₁)
      hPollA hNewA hOpA hPtrA hNumA hF0A hF1A hBufA hDmaA hKA
  obtain ⟨hPollBF, hNewBF, hOpBF, hPtrBF, hNumBF, hF0BF, hF1BF, hBufBF, hDmaBF, hKBF⟩ :=
    feedP256Ecdh3Inputs_ghash_spec (inp := inp₂)
      hPollB hNewB hOpB hPtrB hNumB hF0B hF1B hBufB hDmaB hKB
  obtain ⟨hPcsLen, hExA⟩ := ecdh3_ghash_exec3_of_spec hRelImp hPollAF hNewAF hOpAF hPtrAF hNumAF
    hF0AF hF1AF hBufAF hDmaAF hKAF
  obtain ⟨_, hExB⟩ := ecdh3_ghash_exec3_of_spec hRelImp hPollBF hNewBF hOpBF hPtrBF hNumBF
    hF0BF hF1BF hBufBF hDmaBF hKBF
  let pcs := if isOneShot then oneShotPcs blocks₁.length reloadH resetY
             else updatePcs blocks₁.length resetY
  have hBndPcs : (ecdh3GhashCore3Clks evs).length ≤ pcs.length := by
    dsimp only [pcs]
    omega
  let clksFull :=
    ecdh3GhashCore3Clks evs ++ List.replicate (pcs.length - (ecdh3GhashCore3Clks evs).length) 0#30
  have hFullLen : clksFull.length = pcs.length := by
    simp only [clksFull, List.length_append, List.length_replicate]
    omega
  obtain ⟨cEndA, shEndA, hExecA, hNpEndA, hPcEndA⟩ := hExA clksFull hFullLen
  obtain ⟨cEndB, shEndB, hExecB, hNpEndB, hPcEndB⟩ := hExB clksFull (by
    rw [hFullLen]
    dsimp only [pcs]
    rw [hSameLen])
  have hExecB' : BioCoreExec3 (sB.cores.get 3) sB.shared clksFull cEndB shEndB pcs := by
    dsimp only [pcs]
    rw [hSameLen]
    exact hExecB
  have hOtherPcAB : ∀ c : CoreId, c ≠ 3 → (sA.cores.get c).pc = (sB.cores.get c).pc := by
    intro c hc
    rcases c with ⟨n, hn⟩
    match n, hn with
    | 0, _ => exact hIA.2.2.2.2.2.1.trans hIB.2.2.2.2.2.1.symm
    | 1, _ => exact hIA.2.2.2.2.2.2.2.2.1.trans hIB.2.2.2.2.2.2.2.2.1.symm
    | 2, _ => exact hIA.2.2.2.2.2.2.2.2.2.2.2.trans hIB.2.2.2.2.2.2.2.2.2.2.2.symm
    | 3, _ => exact absurd rfl hc
  have hGhashCt := ghash_c3_ct_and_private_sram sA sB jobs₁ jobs₂ lastAck₁ lastAck₂ dmaBase₁
    dmaBase₂ h₁ h₂ blocks₁ blocks₂ isOneShot reloadH resetY clksFull hRelImp hSameLen hOtherPcAB
    (heA.symm ▸ hen3A) (heB.symm ▸ hen3B) (hFullLen.trans hPcsLen) hPollAF hPollBF hNewAF hNewBF
    hOpAF hOpBF hPtrAF hPtrBF hNumAF hNumBF hF0AF hF0BF hF1AF hF1BF hBufAF hBufBF hDmaAF hDmaBF
    hKAF hKBF
  have hConfPcs := ecdh3GhashJobPcs_allowed3 blocks₁.length isOneShot reloadH resetY
  let stepA : Nat → BioCoreState × BioSharedState := fun k =>
    bioCoreSteps 3 (sA.cores.get 3) sA.shared (nonQuantumEnvs (clksFull.take k))
  let stepB : Nat → BioCoreState × BioSharedState := fun k =>
    bioCoreSteps 3 (sB.cores.get 3) sB.shared (nonQuantumEnvs (clksFull.take k))
  have hValidAt : ∀ (k : Nat) (a b a3 b3 : BioSystem), k ≤ pcs.length →
      StateEq3 a a3 → StateEq3 b b3 →
      a3.cores.get 3 = (stepA k).1 → a3.shared = (stepA k).2 →
      b3.cores.get 3 = (stepB k).1 → b3.shared = (stepB k).2 →
      (a.cores.get 3).pc = (b.cores.get 3).pc ∧
      GhashImemOk a.shared.imems ∧ (a.cores.get 3).pendingWb = none ∧
      ecdh3CheckGhashPcAllowed3 (a.cores.get 3).pc.toNat = true ∧
      GhashImemOk b.shared.imems ∧ (b.cores.get 3).pendingWb = none ∧
      ecdh3CheckGhashPcAllowed3 (b.cores.get 3).pc.toNat = true := by
    intro k a b a3 b3 hle h3A h3B hcA3 hshA3 hcB3 hshB3
    by_cases hLt : k < clksFull.length
    · have hSA := hExecA.prefix_safe k hLt
      have hSB := hExecB'.prefix_safe k hLt
      have hPA := hExecA.pcs_at k hLt
      have hPB := hExecB'.pcs_at k hLt
      refine ⟨by rw [h3A.1, h3B.1, hcA3, hcB3, hPA, hPB], ?_, ?_, ?_, ?_, ?_, ?_⟩
      · unfold GhashImemOk
        rw [h3A.2.2.1, hshA3]
        exact hSA.2.2.2.2.2.1
      · rw [h3A.1, hcA3]
        exact hSA.2.1
      · rw [h3A.1, hcA3, hPA]
        exact hConfPcs _ (List.getElem_mem _)
      · unfold GhashImemOk
        rw [h3B.2.2.1, hshB3]
        exact hSB.2.2.2.2.2.1
      · rw [h3B.1, hcB3]
        exact hSB.2.1
      · rw [h3B.1, hcB3, hPB]
        exact hConfPcs _ (List.getElem_mem _)
    · have hkEq : k = clksFull.length := by omega
      dsimp only [stepA, stepB] at hcA3 hshA3 hcB3 hshB3
      rw [hkEq, List.take_length, hExecA.run_eq] at hcA3 hshA3
      rw [hkEq, List.take_length, hExecB'.run_eq] at hcB3 hshB3
      refine ⟨by rw [h3A.1, h3B.1, hcA3, hcB3, hPcEndA, hPcEndB], ?_, ?_, ?_, ?_, ?_, ?_⟩
      · unfold GhashImemOk
        rw [h3A.2.2.1, hshA3]
        exact hExecA.imem3_ok
      · rw [h3A.1, hcA3]
        exact hNpEndA
      · rw [h3A.1, hcA3, hPcEndA]
        exact ecdh3PollPc_allowed3
      · unfold GhashImemOk
        rw [h3B.2.2.1, hshB3]
        exact hExecB'.imem3_ok
      · rw [h3B.1, hcB3]
        exact hNpEndB
      · rw [h3B.1, hcB3, hPcEndB]
        exact ecdh3PollPc_allowed3
  suffices hWalk : ∀ (suf : List BioEvent) (k : Nat) (a b a3 b3 : BioSystem),
      (∀ ev ∈ suf, IsCryptoEnvBioEvent ev) →
      ecdh3GhashCore3Clks suf = (clksFull.drop k).take (ecdh3GhashCore3Clks suf).length →
      k + (ecdh3GhashCore3Clks suf).length ≤ pcs.length →
      StateEq3 a a3 → StateEq3 b b3 →
      Ecdh3FinalizeInv012 a → Ecdh3FinalizeInv012 b →
      (a.cores.get 0).trapped = (b.cores.get 0).trapped →
      a.coreEnabled.get 3 = true → b.coreEnabled.get 3 = true →
      FifoEventsDisjointFrom3 a.shared.fifoEvents →
      FifoEventsDisjointFrom3 b.shared.fifoEvents →
      a3.coreEnabled.get 3 = true → b3.coreEnabled.get 3 = true →
      a3.cores.get 3 = (stepA k).1 → a3.shared = (stepA k).2 →
      b3.cores.get 3 = (stepB k).1 → b3.shared = (stepB k).2 →
      (∀ c : CoreId, corePcTrace c a suf = corePcTrace c b suf) ∧
      coreStatusTrace a suf = coreStatusTrace b suf by
    have hTr0AB : (sA.cores.get 0).trapped = (sB.cores.get 0).trapped := by
      rw [hcA, hcB]
      exact hTr0Eq
    have hMain := hWalk evs 0 sA sB sA sB hEv (by simp [clksFull]) (by omega)
      (.refl sA) (.refl sB) hIA hIB hTr0AB
      (heA.symm ▸ hen3A) (heB.symm ▸ hen3B) (hfeA.symm ▸ hdisjA) (hfeB.symm ▸ hdisjB)
      (heA.symm ▸ hen3A) (heB.symm ▸ hen3B) rfl rfl rfl rfl
    exact ⟨hMain.1, hMain.2, qImemRam_obs_irrelevant⟩
  intro suf
  induction suf with
  | nil =>
    intro k a b a3 b3 _ _ hle h3A h3B hIa hIb _ _ _ _ _ _ _ hcA3 hshA3 hcB3 hshB3
    have hV := hValidAt k a b a3 b3 (by simpa [ecdh3GhashCore3Clks] using hle)
      h3A h3B hcA3 hshA3 hcB3 hshB3
    refine ⟨fun c => ?_, rfl⟩
    simp only [corePcTrace]
    congr 1
    rcases c with ⟨n, hn⟩
    match n, hn with
    | 0, _ => exact hIa.2.2.2.2.2.1.trans hIb.2.2.2.2.2.1.symm
    | 1, _ => exact hIa.2.2.2.2.2.2.2.2.1.trans hIb.2.2.2.2.2.2.2.2.1.symm
    | 2, _ => exact hIa.2.2.2.2.2.2.2.2.2.2.2.trans hIb.2.2.2.2.2.2.2.2.2.2.2.symm
    | 3, _ => exact hV.1
  | cons ev rest ih =>
    intro k a b a3 b3 hEvS hClks hle h3A h3B hIa hIb htr0 hEnA hEnB hDA hDB hEnA3 hEnB3
      hcA3 hshA3 hcB3 hshB3
    have hE := hEvS ev (List.mem_cons_self ..)
    have hR := fun e hm => hEvS e (List.mem_cons_of_mem _ hm)
    have hV := hValidAt k a b a3 b3 (by omega) h3A h3B hcA3 hshA3 hcB3 hshB3
    have hHeadPc : ∀ c : CoreId, (a.cores.get c).pc = (b.cores.get c).pc := fun c => by
      rcases c with ⟨n, hn⟩
      match n, hn with
      | 0, _ => exact hIa.2.2.2.2.2.1.trans hIb.2.2.2.2.2.1.symm
      | 1, _ => exact hIa.2.2.2.2.2.2.2.2.1.trans hIb.2.2.2.2.2.2.2.2.1.symm
      | 2, _ => exact hIa.2.2.2.2.2.2.2.2.2.2.2.trans hIb.2.2.2.2.2.2.2.2.2.2.2.symm
      | 3, _ => exact hV.1
    have hNeutral : ∀ (hVA : BioCryptoViewEq a (stepSystem a ev).1)
        (hVB : BioCryptoViewEq b (stepSystem b ev).1)
        (hStN : (stepSystem a ev).2 = (stepSystem b ev).2)
        (hC : ecdh3GhashCore3Clks (ev :: rest) = ecdh3GhashCore3Clks rest),
        (∀ c : CoreId, corePcTrace c a (ev :: rest) = corePcTrace c b (ev :: rest)) ∧
        coreStatusTrace a (ev :: rest) = coreStatusTrace b (ev :: rest) := by
      intro hVA hVB hStN hC
      rw [hC] at hClks hle
      have hFr0A := stateEq012_of_viewEq hVA
      have hFr0B := stateEq012_of_viewEq hVB
      have hFr3A := stateEq3_of_viewEq hVA
      have hFr3B := stateEq3_of_viewEq hVB
      obtain ⟨hPcR, hStR⟩ := ih k _ _ a3 b3 hR hClks hle
        (hFr3A.symm.trans h3A) (hFr3B.symm.trans h3B)
        (ecdh3FinalizeInv012_eq012 hFr0A hIa) (ecdh3FinalizeInv012_eq012 hFr0B hIb)
        (by rw [← hFr0A.1 0 (by decide), ← hFr0B.1 0 (by decide), htr0])
        (hFr3A.2.1.symm.trans hEnA) (hFr3B.2.1.symm.trans hEnB)
        (hFr0A.2.2.2.2.2 ▸ hDA) (hFr0B.2.2.2.2.2 ▸ hDB)
        hEnA3 hEnB3 hcA3 hshA3 hcB3 hshB3
      exact ⟨fun c => by simp [corePcTrace, hHeadPc c, hPcR c],
        by simp [coreStatusTrace, hStN, hStR]⟩
    cases ev with
    | coreStep cid clk =>
      by_cases hc3 : cid = 3
      · subst hc3
        obtain ⟨h3A', hStA, hFr0A, hEnA', _, _, _, _⟩ :=
          ecdh3Ghash_stepSystem_core3_frame_congr clk h3A hV.2.1 hV.2.2.1 hV.2.2.2.1
        obtain ⟨h3B', hStB, hFr0B, hEnB', _, _, _, _⟩ :=
          ecdh3Ghash_stepSystem_core3_frame_congr clk h3B hV.2.2.2.2.1 hV.2.2.2.2.2.1
            hV.2.2.2.2.2.2
        have hLt : k < clksFull.length := by
          simp only [ecdh3GhashCore3Clks, List.length_cons] at hle
          omega
        have hClkEq : clksFull[k]'hLt = clk := by
          simp only [ecdh3GhashCore3Clks, List.length_cons] at hClks
          rw [List.drop_eq_getElem_cons hLt, List.take_succ_cons] at hClks
          exact (List.cons.inj hClks).1.symm
        have hClksR : ecdh3GhashCore3Clks rest =
            (clksFull.drop (k + 1)).take (ecdh3GhashCore3Clks rest).length := by
          simp only [ecdh3GhashCore3Clks, List.length_cons] at hClks
          rw [List.drop_eq_getElem_cons hLt, List.take_succ_cons] at hClks
          exact (List.cons.inj hClks).2
        have hTakeSucc : clksFull.take (k + 1) = clksFull.take k ++ [clk] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hLt, Option.toList_some, hClkEq]
        have mkStep3 : ∀ (sBase s3 : BioSystem), s3.coreEnabled.get 3 = true →
            s3.cores.get 3 = (bioCoreSteps 3 (sBase.cores.get 3) sBase.shared
              (nonQuantumEnvs (clksFull.take k))).1 →
            s3.shared = (bioCoreSteps 3 (sBase.cores.get 3) sBase.shared
              (nonQuantumEnvs (clksFull.take k))).2 →
            let s3' := (stepSystem s3 (.coreStep 3 clk)).1
            s3'.coreEnabled.get 3 = true ∧
            s3'.cores.get 3 = (bioCoreSteps 3 (sBase.cores.get 3) sBase.shared
              (nonQuantumEnvs (clksFull.take (k + 1)))).1 ∧
            s3'.shared = (bioCoreSteps 3 (sBase.cores.get 3) sBase.shared
              (nonQuantumEnvs (clksFull.take (k + 1)))).2 := fun sBase s3 hen hc hsh => by
          refine ⟨by simp [stepSystem, hen], ?_⟩
          rw [hTakeSucc, show nonQuantumEnvs (clksFull.take k ++ [clk]) =
            nonQuantumEnvs (clksFull.take k) ++ [{ quantum := false, clkCount := clk }] by
              simp [nonQuantumEnvs], bioCoreSteps_append]
          rcases hPrev : bioCoreSteps 3 (sBase.cores.get 3) sBase.shared
              (nonQuantumEnvs (clksFull.take k)) with ⟨cK, shK⟩
          rw [hPrev] at hc hsh
          simp only [stepSystem, hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Vec4.get_set_same, bioCoreSteps, hc, hsh]
          exact ⟨trivial, trivial⟩
        obtain ⟨hEnA3', hcA3', hshA3'⟩ := mkStep3 sA a3 hEnA3 hcA3 hshA3
        obtain ⟨hEnB3', hcB3', hshB3'⟩ := mkStep3 sB b3 hEnB3 hcB3 hshB3
        have hStEq3 : (stepSystem a (.coreStep 3 clk)).2 = (stepSystem b (.coreStep 3 clk)).2 := by
          have hKLtA : k < (coreStatusTrace sA (clksFull.map fun c => BioEvent.coreStep 3 c)).length
              := by
            rw [coreStatusTrace_length, List.length_map]
            exact hLt
          have hKLtB : k < (coreStatusTrace sB (clksFull.map fun c => BioEvent.coreStep 3 c)).length
              := by
            rw [coreStatusTrace_length, List.length_map]
            exact hLt
          have hA3St : (stepSystem a3 (.coreStep 3 clk)).2 =
              (coreStatusTrace sA (clksFull.map fun c => BioEvent.coreStep 3 c))[k]'hKLtA := by
            rw [coreStatusTrace_core3_getElem sA clksFull (heA.symm ▸ hen3A) k hLt, hClkEq]
            simp [stepSystem, hEnA3, hcA3, hshA3, stepA]
          have hB3St : (stepSystem b3 (.coreStep 3 clk)).2 =
              (coreStatusTrace sB (clksFull.map fun c => BioEvent.coreStep 3 c))[k]'hKLtB := by
            rw [coreStatusTrace_core3_getElem sB clksFull (heB.symm ▸ hen3B) k hLt, hClkEq]
            simp [stepSystem, hEnB3, hcB3, hshB3, stepB]
          have hEqK := congrArg (fun l => l[k]?) hGhashCt.2.2
          rw [List.getElem?_eq_getElem hKLtA, List.getElem?_eq_getElem hKLtB] at hEqK
          rw [hStA, hStB, hA3St, hB3St]
          exact Option.some.inj hEqK
        have htr0' : ((stepSystem a (.coreStep 3 clk)).1.cores.get 0).trapped =
            ((stepSystem b (.coreStep 3 clk)).1.cores.get 0).trapped := by
          rw [← hFr0A.1 0 (by decide), ← hFr0B.1 0 (by decide), htr0]
        have hleR : k + 1 + (ecdh3GhashCore3Clks rest).length ≤ pcs.length := by
          simp only [ecdh3GhashCore3Clks, List.length_cons] at hle
          omega
        obtain ⟨hPcR, hStR⟩ := ih (k + 1) _ _ _ _ hR hClksR hleR h3A' h3B'
          (ecdh3FinalizeInv012_eq012 hFr0A hIa) (ecdh3FinalizeInv012_eq012 hFr0B hIb)
          htr0' (hEnA'.trans hEnA) (hEnB'.trans hEnB)
          (hFr0A.2.2.2.2.2 ▸ hDA) (hFr0B.2.2.2.2.2 ▸ hDB)
          hEnA3' hEnB3' hcA3' hshA3' hcB3' hshB3'
        exact ⟨fun c => by simp [corePcTrace, hHeadPc c, hPcR c],
          by simp [coreStatusTrace, hStEq3, hStR]⟩
      · have hClkRest :
            ecdh3GhashCore3Clks (.coreStep cid clk :: rest) = ecdh3GhashCore3Clks rest := by
          rcases cid with ⟨n, hn⟩
          match n, hn with
          | 0, _ | 1, _ | 2, _ => rfl
          | 3, _ => exact absurd rfl hc3
        rw [hClkRest] at hClks hle
        have hSA := ecdh3Finalize_step_core012 hc3 clk hIa
        have hSB := ecdh3Finalize_step_core012 hc3 clk hIb
        have htr0' : ((stepSystem a (.coreStep cid clk)).1.cores.get 0).trapped =
            ((stepSystem b (.coreStep cid clk)).1.cores.get 0).trapped := by
          by_cases hc0 : cid = 0
          · subst hc0
            rw [(Prod.mk.inj hSA.2.2.2.2.2.2.2.1).1, (Prod.mk.inj hSB.2.2.2.2.2.2.2.1).1]
          · rw [hSA.2.2.2.2.2.2.2.2 0 (Ne.symm hc0), hSB.2.2.2.2.2.2.2.2 0 (Ne.symm hc0), htr0]
        have h012ev : isEvent012 true (.coreStep cid clk) = true := by simp [isEvent012, hc3]
        obtain ⟨_, hFr3A, hEnA', hDA', _, _, _⟩ :=
          stepSystem_event012_frame_congr h012ev (.refl a) hEnA hDA fun _ _ h => by
            cases h
            exact hSA.1
        obtain ⟨_, hFr3B, hEnB', hDB', _, _, _⟩ :=
          stepSystem_event012_frame_congr h012ev (.refl b) hEnB hDB fun _ _ h => by
            cases h
            exact hSB.1
        obtain ⟨hPcR, hStR⟩ := ih k _ _ a3 b3 hR hClks hle
          (hFr3A.symm.trans h3A) (hFr3B.symm.trans h3B)
          hSA.2.2.1 hSB.2.2.1 htr0' hEnA' hEnB' hDA' hDB' hEnA3 hEnB3 hcA3 hshA3 hcB3 hshB3
        have hStEq : (stepSystem a (.coreStep cid clk)).2 =
            (stepSystem b (.coreStep cid clk)).2 := by
          rw [hSA.2.2.2.2.2.2.1, hSB.2.2.2.2.2.2.1, htr0]
        exact ⟨fun c => by simp [corePcTrace, hHeadPc c, hPcR c],
          by simp [coreStatusTrace, hStEq, hStR]⟩
    | pinChange p =>
      exact hNeutral (stepSystem_pinChange_viewEq a p) (stepSystem_pinChange_viewEq b p) rfl rfl
    | quantumTick m clks =>
      have hNoQA : ∀ c : CoreId, a.coreEnabled.get c = true →
          NoQuantumAccess c (a.cores.get c) a.shared := fun c _ => by
        by_cases hc3 : c = 3
        · subst hc3
          exact (ecdh3Ghash_stepSystem_core3_frame_congr
            0#30 h3A hV.2.1 hV.2.2.1 hV.2.2.2.1).2.2.2.2.2.2.2
        · exact (ecdh3Finalize_step_core012 hc3 0#30 hIa).2.1
      have hNoQB : ∀ c : CoreId, b.coreEnabled.get c = true →
          NoQuantumAccess c (b.cores.get c) b.shared := fun c _ => by
        by_cases hc3 : c = 3
        · subst hc3
          exact (ecdh3Ghash_stepSystem_core3_frame_congr
            0#30 h3B hV.2.2.2.2.1 hV.2.2.2.2.2.1 hV.2.2.2.2.2.2).2.2.2.2.2.2.2
        · exact (ecdh3Finalize_step_core012 hc3 0#30 hIb).2.1
      exact hNeutral (stepSystem_quantumTick_viewEq a m clks hNoQA)
        (stepSystem_quantumTick_viewEq b m clks hNoQB) rfl rfl
    | host _ | dmaReqSet _ => exact False.elim hE

/-! ## 2. Constructive Non-Vacuous `3+1` Initial-State Witness -/

/-- **Constructive Non-Vacuous `3+1` Initial-State Witness:**
Explicitly constructs concrete `BioSystem`s (pure 3-core `CryptoBioReadyState 7#4`, live `3+1`
reset state, and `Ecdh3FinalizeInv012` × post-boot `GhashCore3PollReady` live `3+1` state),
valid NIST P-256 ECDH input `inp` (with generator `(Gx, Gy)`), `q0`, `q3Boot`, `core0`, `rstInp`,
and a BDMA-protected word `widx`, discharging EVERY precondition simultaneously across all 4 real
linked firmware binaries (`p256_ecdh_3core_c{0,1,2}` + `ghash_shoup22_dma_c3`). -/
theorem ecdh3bio_ghash_3plus1_init_witness :
    ∃ (bio3Core bio3Plus1Reset bio3Plus1Live : BioSystem)
      (inp : P256Ecdh3Input)
      (q0 q3Boot : PicoRv32State) (core0 : BioCoreState) (rstInp : PicoRv32In)
      (widx : BitVec 30),
      P256Ecdh3ValidInput inp ∧
      CryptoBioReadyState 7#4 P256Ecdh3ImemsLoaded bio3Core ∧
      bio3Core.coreEnabled.get 3 = false ∧
      P256Ecdh3ImemsLoaded bio3Plus1Reset.shared.imems ∧
      GhashImemOk bio3Plus1Reset.shared.imems ∧
      Ifram0Window0Ok bio3Plus1Reset.shared.filter ∧
      bio3Plus1Reset.coreEnabled = ⟨true, true, true, true⟩ ∧
      FifoEventsDisjointFrom3 bio3Plus1Reset.shared.fifoEvents ∧
      FilterProtectsWord bio3Plus1Reset.shared.filter widx ∧
      (bio3Plus1Reset.cores.get 3).trapped = false ∧
      (bio3Plus1Reset.cores.get 3).pendingWb = none ∧
      (bio3Plus1Reset.cores.get 3).pc = 0#32 ∧
      CoreBoundaryRel 3 q3Boot (bio3Plus1Reset.cores.get 3) bio3Plus1Reset.shared ∧
      Ecdh3FinalizeInv012 bio3Plus1Live ∧
      bio3Plus1Live.coreEnabled.get 3 = true ∧
      FifoEventsDisjointFrom3 bio3Plus1Live.shared.fifoEvents ∧
      FilterProtectsWord bio3Plus1Live.shared.filter widx ∧
      GhashCore3PollReady (bio3Plus1Live.cores.get 3) bio3Plus1Live.shared 0#32 0#32 ∧
      ghashMbCmd bio3Plus1Live.shared = 1#32 ∧
      ghashMbBody bio3Plus1Live.shared ⟨0, by decide⟩ = 3#32 ∧
      ghashMbBody bio3Plus1Live.shared ⟨2, by decide⟩ = 0x50000080#32 ∧
      ghashMbBody bio3Plus1Live.shared ⟨3, by decide⟩ = 2#32 ∧
      (ghashMbBody bio3Plus1Live.shared ⟨4, by decide⟩).getLsbD 0 = true ∧
      (ghashMbBody bio3Plus1Live.shared ⟨4, by decide⟩).getLsbD 1 = true ∧
      ghashMbHKey bio3Plus1Live.shared = words4ToGhashBlock katTc2H ∧
      GhashDmaBufOk bio3Plus1Live.shared.filter 0x50000080#32
        (katTc2Blocks.map words4ToGhashBlock).length ∧
      GhashExtHasBlocks bio3Plus1Live.shared 0x50000080#32
        (katTc2Blocks.map words4ToGhashBlock) ∧
      absBioRegs q0.cpuregs.regs = core0.regs ∧
      FetchNoQuantaRd q0.core.dec ∧
      rstInp.resetn = 0#1 := by
  obtain ⟨c3Boot0, shG0, h3nt, h3np, h3pc, h3Im, h3Flt, hMbCmd, _, hOp, hPtr, hNum, hF0, hF1,
    hHKey, hBuf, hDma⟩ := ghash_c3_init_exists
  have hBoot := ghash_c3_boot_exec [0#30, 0#30, 0#30, 0#30, 0#30] rfl h3nt h3np h3pc h3Im h3Flt
  rcases hBootRun :
      bioCoreSteps 3 c3Boot0 shG0
        ([0#30, 0#30, 0#30, 0#30, 0#30].map fun clk =>
          ({ quantum := false, clkCount := clk } : BioCoreEnv)) with
    ⟨c3Poll, shGPoll⟩
  rw [hBootRun] at hBoot
  dsimp only at hBoot
  let inp : P256Ecdh3Input :=
    (p256Ecdh3NatToWords32 8 1, p256Ecdh3NatToWords32 8 Gx, p256Ecdh3NatToWords32 8 Gy)
  have hInpValid : P256Ecdh3ValidInput inp := by
    have hkVal := leWordsVal_p256Ecdh3NatToWords32 8 1 (by decide)
    have hGxVal := leWordsVal_p256Ecdh3NatToWords32 8 Gx (by decide)
    have hGyVal := leWordsVal_p256Ecdh3NatToWords32 8 Gy (by decide)
    exact ⟨p256Ecdh3NatToWords32_length 8 1, p256Ecdh3NatToWords32_length 8 Gx,
      p256Ecdh3NatToWords32_length 8 Gy, hkVal ▸ Nat.le_refl 1,
      hkVal ▸ (by decide : 1 < n256), hGxVal ▸ hGyVal ▸ G_aff_primeOrder⟩
  obtain ⟨im0, hIm0⟩ : ∃ im, ImemMatchesImage im p256_ecdh_3core_c0 :=
    ⟨({} : Imem).loadWords 0#10 (imemWordsOfImage p256_ecdh_3core_c0),
      ecdh3_imemMatchesImage_loadWords _ p256_ecdh_3core_c0 ecdhC0_imem_fit⟩
  obtain ⟨im1, hIm1⟩ : ∃ im, ImemMatchesImage im p256_ecdh_3core_c1 :=
    ⟨({} : Imem).loadWords 0#10 (imemWordsOfImage p256_ecdh_3core_c1),
      ecdh3_imemMatchesImage_loadWords _ p256_ecdh_3core_c1 ecdhC1_imem_fit⟩
  obtain ⟨im2, hIm2⟩ : ∃ im, ImemMatchesImage im p256_ecdh_3core_c2 :=
    ⟨({} : Imem).loadWords 0#10 (imemWordsOfImage p256_ecdh_3core_c2),
      ecdh3_imemMatchesImage_loadWords _ p256_ecdh_3core_c2 ecdhC2_imem_fit⟩
  let q0 : PicoRv32State := witnessQ0
  let core0 : BioCoreState := { regs := absBioRegs q0.cpuregs.regs }
  let cRst : BioCoreState := BioCoreState.reset core0
  let bio3Core : BioSystem :=
    { coreEnabled := ⟨true, true, true, false⟩
      cores := Vec4.replicate cRst
      shared := { imems := ⟨im0, im1, im2, {}⟩, fifos := Vec4.replicate {}, eventBits := 0#24 } }
  let shReset : BioSharedState :=
    { shG0 with
      imems := ⟨im0, im1, im2, shG0.imems.get 3⟩
      fifos := Vec4.replicate {}
      eventBits := 0#24
      fifoEvents := {} }
  let bio3Plus1Reset : BioSystem :=
    { coreEnabled := ⟨true, true, true, true⟩
      cores := ⟨cRst, cRst, cRst, cRst⟩
      shared := shReset }
  have hNqr3 : NoQuantaRdAt 3 shReset 0#32 :=
    ghash_noQuantaRdAt h3Im (by decide) (by decide)
  obtain ⟨q3Boot, _, hRel3Boot⟩ :=
    qPicoRv32_reset_establishes_rel 3 q0 core0 shReset {} witnessRstInp
      rfl ⟨by decide, by decide⟩ rfl hNqr3
  let bio3Plus1Live : BioSystem :=
    { coreEnabled := ⟨true, true, true, true⟩
      cores :=
        ⟨{ cRst with pc := 0x0d5a#32 },
         { cRst with pc := 0x0d7c#32 },
         { cRst with pc := 0x0cae#32 },
         c3Poll⟩
      shared :=
        { shGPoll with
          imems := ⟨im0, im1, im2, shGPoll.imems.get 3⟩
          fifos := Vec4.replicate {}
          eventBits := 0#24
          fifoEvents := {} } }
  let widx : BitVec 30 :=
    if shG0.filter.memGutter.extractLsb' 2 30 == 0x18000400#30 then 0x18000401#30 else 0x18000400#30
  have hwPage : widx.extractLsb' 10 20 = 0x60001#20 := by
    dsimp only [widx]
    split <;> decide
  have hwNePeri : widx ≠ (0x5000004C#32).extractLsb' 2 30 := by
    dsimp only [widx]
    split <;> decide
  have hwNeMem : widx ≠ shG0.filter.memGutter.extractLsb' 2 30 := by
    dsimp only [widx]
    split
    · rename_i h
      rw [beq_iff_eq.mp h]
      decide
    · rename_i h
      exact fun heq => h (beq_iff_eq.mpr heq.symm)
  have hProt0 : FilterProtectsWord shG0.filter widx := by
    have hZero : ∀ (r : FilterRange) (p : BitVec 20), r.length = 0#20 →
        filterRangeMatches r p = false := fun r p hl => by
      unfold filterRangeMatches
      rw [hl]
      have h1 : BitVec.zeroExtend 21 r.base + BitVec.zeroExtend 21 (0#20) =
          BitVec.zeroExtend 21 r.base := by wnf_omega
      have h2 : (1048575#21 : BitVec 21).ult (BitVec.zeroExtend 21 r.base) = false := by wnf_omega
      have h3 : BitVec.truncate 20 (BitVec.zeroExtend 21 r.base) = r.base := by wnf_omega
      dsimp only
      simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
      cases p.ult r.base <;> simp
    rcases h3Flt with ⟨hd, hb0, _, h31, hl1, hl2, hl3, hpg⟩
    refine ⟨hd, ?_, hZero _ _ hl1, hZero _ _ hl2, hZero _ _ hl3, hpg.symm ▸ hwNePeri, hwNeMem⟩
    unfold filterRangeMatches
    rw [hb0, hwPage]
    have hlo : (0x60001#20 : BitVec 20).ult 0x50000#20 = false := by decide
    have hclamp : (1048575#21 : BitVec 21).ult
        (BitVec.zeroExtend 21 0x50000#20 + BitVec.zeroExtend 21 shG0.filter.r0.length) = false := by
      wnf_omega
    have hhi : (0x60001#20 : BitVec 20).ult
        (BitVec.truncate 20 (BitVec.zeroExtend 21 0x50000#20 +
          BitVec.zeroExtend 21 shG0.filter.r0.length)) = false := by
      wnf_omega
    dsimp only
    simp only [hlo, hclamp, Bool.false_eq_true, ↓reduceIte, hhi]
    rfl
  have hFltEq : shGPoll.filter = shG0.filter := hBoot.2.1.2.2.2.2.1
  have hExtWord : ∀ a : BitVec 32, 0x50000000 ≤ a.toNat → a.toNat % 4 = 0 →
      shGPoll.extMem.readWord (a.extractLsb' 2 30) = shG0.extMem.readWord (a.extractLsb' 2 30) := by
    intro a ha hmod
    refine hBoot.2.2 (a.extractLsb' 2 30) ?_
    wnf_omega
  have hPollLive : GhashCore3PollReady c3Poll bio3Plus1Live.shared 0#32 0#32 := by
    rcases hBoot.1 with ⟨h1, h2, h3p, h4, h5, h6, h7, h8⟩
    have hIm3L : bio3Plus1Live.shared.imems.get 3 = shGPoll.imems.get 3 := rfl
    have hFltL : bio3Plus1Live.shared.filter = shGPoll.filter := rfl
    unfold GhashCore3PollReady GhashImemOk ghashSramWord
    rw [hIm3L, hFltL]
    exact ⟨h1, h2, h3p, h4, h5, h6, h7, h8⟩
  refine ⟨bio3Core, bio3Plus1Reset, bio3Plus1Live, inp, q0, q3Boot, core0, witnessRstInp, widx,
    hInpValid, ?_, rfl, ⟨hIm0, hIm1, hIm2⟩, h3Im, h3Flt, rfl, fifoEventsDisjointFrom3_default,
    hProt0, rfl, rfl, rfl, hRel3Boot,
    ⟨rfl, rfl, rfl, ⟨hIm0, hIm1, hIm2⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    rfl, fifoEventsDisjointFrom3_default, hFltEq.symm ▸ hProt0, hPollLive,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, hFltEq.symm ▸ hBuf, ?_, rfl, ⟨by decide, by decide⟩, rfl⟩
  · refine ⟨fun c => by
        rcases c with ⟨n, hn⟩
        match n, hn with
        | 0, _ | 1, _ | 2, _ | 3, _ =>
          dsimp only [bio3Core, Vec4.get]
          decide,
      fun c _ => by
        rcases c with ⟨n, hn⟩
        match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => exact ⟨rfl, rfl, rfl, rfl, rfl⟩,
      fun c _ => by
        rcases c with ⟨n, hn⟩
        match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl,
      fun f => by
        rcases f with ⟨n, hn⟩
        match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl,
      rfl, rfl, ⟨hIm0, hIm1, hIm2⟩⟩
  · unfold ghashMbCmd
    rw [hExtWord 0x50000004#32 (by decide) (by decide)]
    exact hMbCmd
  · unfold ghashMbBody
    rw [hExtWord _ (by decide) (by decide)]
    exact hOp
  · unfold ghashMbBody
    rw [hExtWord _ (by decide) (by decide)]
    exact hPtr
  · unfold ghashMbBody
    rw [hExtWord _ (by decide) (by decide)]
    exact hNum
  · unfold ghashMbBody
    rw [hExtWord _ (by decide) (by decide)]
    exact hF0
  · unfold ghashMbBody
    rw [hExtWord _ (by decide) (by decide)]
    exact hF1
  · unfold ghashMbHKey ghashMbBody
    rw [hExtWord _ (by decide) (by decide), hExtWord _ (by decide) (by decide),
      hExtWord _ (by decide) (by decide), hExtWord _ (by decide) (by decide)]
    exact hHKey
  · intro i hi
    have hL : (ghashBlocksToWords (katTc2Blocks.map words4ToGhashBlock)).length = 8 := by
      decide +kernel
    rw [hExtWord (0x50000080#32 + BitVec.ofNat 32 (4 * i)) (by wnf_omega) (by wnf_omega)]
    exact hDma i hi

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio
