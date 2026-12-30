/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Spec2k1p
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.SpongeMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.ThreePlusOneGhash
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash.EndToEnd
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.ThreeCoreCompose

/-!
# End-to-End BaoWeb Live UF2 ML-KEM-768 `2K+1P` + `3+1` Co-Existence with Core `3` GHASH
(`Pqc.BaoWeb2k1p.EndToEnd`)

Top-level **ZERO-Kraken-TCB** verification headlines for BaoWeb's live-deployed Wave-14 4-core
production BIO partition:
- **Cores `0, 1, 2` (`BaoWeb2k1p`)**: `baoweb_2k1p_768_c0` (`K0`, `FIFO0/x16`, `2,988 + 976 B`),
  `baoweb_2k1p_768_c1` (`K1`, `FIFO1/x17`, `2,848 + 976 B`), and `baoweb_2k1p_768_c2` (`P`,
  `FIFO2/x18`, `2,240 + 1,568 B`), implementing full FIPS 203 ML-KEM-768 KeyGen / Encaps / Decaps
  with zero host Keccak and zero `x19`/`FIFO3`/`x28`/`x29` contention,
- **Core `3` (`Ghash`)**: persistent `IFRAM0`-DMA Shoup-22 GHASH (`ghash_shoup22_dma_c3`,
  `708 + 3,376 = 4,084 / 4,096 B`), implementing NIST SP 800-38D GHASH across Cores `0..2`
  overlay reloads (`hostReload012Evs`).

### Exported Headlines (All Zero-Kraken-TCB, Strictly `≤ [propext, Classical.choice, Quot.sound]`)
1. **`baoweb_2k1p_static_cert`**: 4-binary static certification (`BLEP-001 = 0`, KyberSlash
   `0 DIV/REM`, strict `0 x19` incl. `shamt == 19`, `0 x28/x29`, 4 KiB SRAM budgets, SHA-256
   pins, NIST SP 800-38D KATs TC2/TC3/TC4).
2. **`baoweb_2k1p_keygen_end_to_end`**: Full 3-core FIPS 203 ML-KEM-768 KeyGen (`Alg. 16`)
   matching `BoringSsl.Ref.MlKem768.mlkem768KeyGenInternal` byte-for-byte with
   `BaoWeb2k1pHaltedScrubbed` and `Core3Untouched`.
3. **`baoweb_2k1p_encaps_end_to_end`**: Full 3-core FIPS 203 ML-KEM-768 Encaps (`Alg. 17`,
   live fused `H`-then-`G` opcode 4 on Core 0) matching `mlkem768EncapsInternal` byte-for-byte
   with `BaoWeb2k1pHaltedScrubbed` and `Core3Untouched`.
4. **`baoweb_2k1p_decaps_end_to_end`**: Full 3-core FIPS 203 ML-KEM-768 Decaps (`Alg. 18`,
   live constant-time `cmpMode` FO re-encryption + `POP_FLAG` implicit-rejection selector)
   matching `mlkem768DecapsInternal` byte-for-byte with `BaoWeb2k1pHaltedScrubbed` and
   `Core3Untouched`.
5. **`baoweb_2k1p_3plus1_interleaved_projection_and_ct`**: Arbitrary step-by-step interleaved
   `3+1` trace projection (`StateEq012`, `StateEq3`, `bioObsTrace`, `baoExtObsTrace`,
   `corePcTrace`), universal-schedule 4-core CT + `ImemRam.qImemRam_obs_irrelevant`, and BDMA
   `FilterProtectsWord` isolation (`threePlusOne_filter_isolation`).
6. **`baoweb_2k1p_3plus1_multiphase_ghash_end_to_end`**: Unconditional multi-phase Core `0..2`
   ML-KEM-768 (KeyGen / Encaps / Decaps separated by `baoweb2k1pReloadEvs`) ⊗ multi-job
   persistent Core `3` Shoup-22 GHASH (`boot` + arbitrary `GhashJobSpec` sequence matching NIST
   SP 800-38D `ghashBlocksAcc`) + `.pinChange` interleaving + BDMA `FilterProtectsWord` isolation.
7. **`baoweb_2k1p_3plus1_contention_free_and_fair_liveness`**: Global 4-core / 4-FIFO
   `PriorityDemuxRaceFree` + `FifoSingleWriterReaderFree`, joint `AllCoresFair → BioLeadsTo`
   scheduler-fair liveness (via `coreFair_leadsTo_of_kahn_progress`), and `Concurrency.Safely`.
8. **`baoweb_2k1p_4core_qPicoRv32_refines`**: Direct fabricated `1,202`-FF Quartz `qPicoRv32`
   (`runPicoCoreStream` + `CoreBoundaryRel`) RTL refinement across ALL 4 cores (`c0`, `c1`, `c2`
   and Core `3` GHASH `boot`/`setKey`/`ghash`).
9. **`baoweb_2k1p_3plus1_nonvacuity_witness`**: Concrete constructive 4-binary witness loading
   all 4 live UF2 SHA-256-pinned images, `baoweb2k1pDefaultEvCfg`, IFRAM0 Window-0 `FilterConfig`,
   protected external memory word, NIST TC2 mailbox/DMA buffer, and step-interleaved `3+1`
   execution via `baoweb_ghash_3plus1_trace_projection`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Crypto.AesBitsliced
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

/-! ## 1. Headline 1: Complete 4-Binary Static & KAT Certificate -/

/-- **Headline 1 (`baoweb_2k1p_static_cert`, ZERO Kraken TCB):**
Kernel-checked static certification for ALL 4 live-deployed BaoWeb Wave-14 `3+1` UF2 binaries
(`baoweb_2k1p_768_c{0,1,2}` + `ghash_shoup22_dma_c3`): `BLEP-001 = 0`, KyberSlash `0 DIV/REM`,
strict `0 x19` (incl. `shamt == 19`), `0 x28/x29`, exact 4 KiB SRAM fits, exact SHA-256 locks,
and NIST SP 800-38D GHASH KATs TC2/TC3/TC4. -/
theorem baoweb_2k1p_static_cert :
    (∀ img ∈ allBaoWeb2k1p768Images, BaoWeb2k1pStaticOk img) ∧
    baoweb_2k1p_768_c0.textBytes = 2776 ∧ baoweb_2k1p_768_c0.rodataBytes = 212 ∧
    baoweb_2k1p_768_c0.imageBytes = 2988 ∧ baoweb_2k1p_768_c0.peakStackBytes = 976 ∧
    baoweb_2k1p_768_c1.textBytes = 2636 ∧ baoweb_2k1p_768_c1.rodataBytes = 212 ∧
    baoweb_2k1p_768_c1.imageBytes = 2848 ∧ baoweb_2k1p_768_c1.peakStackBytes = 976 ∧
    baoweb_2k1p_768_c2.textBytes = 1880 ∧ baoweb_2k1p_768_c2.rodataBytes = 360 ∧
    baoweb_2k1p_768_c2.imageBytes = 2240 ∧ baoweb_2k1p_768_c2.peakStackBytes = 1568 ∧
    ghash_shoup22_dma_c3.imageBytes = 708 ∧
    ghash_shoup22_dma_c3.peakStackBytes = 3376 ∧
    ghash_shoup22_dma_c3.imageBytes + ghash_shoup22_dma_c3.peakStackBytes ≤ 4096 ∧
    ghash_shoup22_dma_c3.binSha256 =
      "81d4870caedc06e01d8e3555e3871d417a405f09b24e1f0f41436ce7071b78c8" ∧
    ghashBioWordsAcc katTc2H BioWords4.zero katTc2Blocks =
      (0xb6b0f885#32, 0xc3457ae5#32, 0xd69223dc#32, 0xf38cbb1a#32) ∧
    ghashBioWordsAcc katTc34H BioWords4.zero katTc3Blocks =
      (0xac1d4eac#32, 0x614f8895#32, 0x1b820d02#32, 0x7f1b32b8#32) ∧
    ghashBioWordsAcc katTc34H BioWords4.zero katTc4Blocks =
      (0x60a9ae5f#32, 0xd9463b72#32, 0x0e6ecc7f#32, 0x698e57f7#32) := by
  have hS := baoweb_2k1p_768_sizes_and_sram
  have hG := ghash_c3_static_cert
  exact ⟨allBaoWeb2k1p768Images_static_ok,
    hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1, hS.2.2.2.2.2.2.1,
    hS.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.1,
    hS.2.2.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2,
    hG.1, hG.2.1, hG.2.2.1, hG.2.2.2.1, hG.2.2.2.2.2.1, hG.2.2.2.2.2.2.1, hG.2.2.2.2.2.2.2⟩

/-! ## 2. Headlines 2–4: Full 3-Core FIPS 203 ML-KEM-768 KeyGen, Encaps, & Decaps -/

/-- **Headline 2 (`baoweb_2k1p_keygen_end_to_end`, ZERO Kraken TCB):**
Full 3-core `BioSystemSteps` execution of FIPS 203 ML-KEM-768 KeyGen (`Alg. 16`) on
`baoweb_2k1p_768_c{0,1,2}` matching `BoringSsl.Ref.MlKem768.mlkem768KeyGenInternal d z`
byte-for-byte, with strictly `isEvent012` events, `BaoWeb2k1pHaltedScrubbed`, and
`Core3Untouched`. -/
theorem baoweb_2k1p_keygen_end_to_end {sys₀ : BioSystem} {d z ek dk : List UInt8}
    (hReady : BaoWeb2k1pReady sys₀) (hd : d.length = 32)
    (hkg : mlkem768KeyGenInternal d z = some (ek, dk)) :
    ∃ (evs : List BioEvent) (sys₁ : BioSystem) (out0 out2 : List (BitVec 32)),
      BioSystemSteps evs sys₀ sys₁ ∧
      (∀ ev ∈ evs, isEvent012 (sys₀.coreEnabled.get 3) ev = true) ∧
      BaoWeb2k1pHaltedScrubbed sys₁ ∧
      Core3Untouched sys₀ sys₁ ∧
      out2.length = 576 ∧
      wordsLEBytes (out2.drop 288) ++ wordsLEBytes (out0.take 8) = ek ∧
      wordsLEBytes (out2.take 288) ++ ek ++
        wordsLEBytes (out0.drop (out0.length - 8)) ++ z = dk :=
  baoweb_2k1p_keygen_3core_exec hReady hd hkg

/-- **Headline 3 (`baoweb_2k1p_encaps_end_to_end`, ZERO Kraken TCB):**
Full 3-core `BioSystemSteps` execution of FIPS 203 ML-KEM-768 Encaps (`Alg. 17`, using Core 0's
live fused `H`-then-`G` opcode 4) on `baoweb_2k1p_768_c{0,1,2}` matching
`BoringSsl.Ref.MlKem768.mlkem768EncapsInternal ek m` byte-for-byte, with strictly `isEvent012`
events, `BaoWeb2k1pHaltedScrubbed`, and `Core3Untouched`. -/
theorem baoweb_2k1p_encaps_end_to_end {sys₀ : BioSystem} {ek m ct ss : List UInt8}
    (hReady : BaoWeb2k1pReady sys₀) (hm : m.length = 32)
    (henc : mlkem768EncapsInternal ek m = some (ct, ss)) :
    ∃ (evs : List BioEvent) (sys₁ : BioSystem) (out0 out2 : List (BitVec 32)),
      BioSystemSteps evs sys₀ sys₁ ∧
      (∀ ev ∈ evs, isEvent012 (sys₀.coreEnabled.get 3) ev = true) ∧
      BaoWeb2k1pHaltedScrubbed sys₁ ∧
      Core3Untouched sys₀ sys₁ ∧
      wordsLEBytes out2 = ct ∧
      wordsLEBytes (out0.take 8) = ss :=
  baoweb_2k1p_encaps_3core_exec hReady hm henc

/-- **Headline 4 (`baoweb_2k1p_decaps_end_to_end`, ZERO Kraken TCB):**
Full 3-core `BioSystemSteps` execution of FIPS 203 ML-KEM-768 Decaps (`Alg. 18`, including
Core 2's constant-time `cmpMode = true` FO re-encryption and `POP_FLAG` implicit-rejection
selector) on `baoweb_2k1p_768_c{0,1,2}` matching
`BoringSsl.Ref.MlKem768.mlkem768DecapsInternal dk ct` byte-for-byte, with strictly `isEvent012`
events, `BaoWeb2k1pHaltedScrubbed`, and `Core3Untouched`. -/
theorem baoweb_2k1p_decaps_end_to_end {sys₀ : BioSystem} {dk ct ss : List UInt8}
    (hReady : BaoWeb2k1pReady sys₀)
    (hdk : dk.length = mlkem768DkBytes) (hct : ct.length = mlkem768CtBytes)
    (hdec : mlkem768DecapsInternal dk ct = some ss) :
    ∃ (evs : List BioEvent) (sys₁ : BioSystem) (out0 out2 : List (BitVec 32)),
      BioSystemSteps evs sys₀ sys₁ ∧
      (∀ ev ∈ evs, isEvent012 (sys₀.coreEnabled.get 3) ev = true) ∧
      BaoWeb2k1pHaltedScrubbed sys₁ ∧
      Core3Untouched sys₀ sys₁ ∧
      (if out2.length = 9 then
        (if out2.getD 8 1#32 == 0#32 then wordsLEBytes (out0.take 8)
         else wordsLEBytes ((out0.drop 16).take 8)) = ss
       else wordsLEBytes ((out0.drop 16).take 8) = ss) :=
  baoweb_2k1p_decaps_3core_exec hReady hdk hct hdec

/-! ## 3. Headlines 5–7: `3+1` Interleaving, Multi-Phase ⊗ GHASH, CT, Contention & Liveness -/

/-- **Headline 5 (`baoweb_2k1p_3plus1_interleaved_projection_and_ct`, ZERO Kraken TCB):**
Under ANY interleaved `3+1` schedule `evs` (`IsEvent3Plus1 true`) with runtime-certified
`Trace012Confined` × `Trace3Confined`, yields:
1. Exact `StateEq012` & `StateEq3` trace projection,
2. Universal-schedule 4-core `(pc, memAddr?, status)` (`bioObsTrace`, `baoExtObsTrace`) and
   `corePcTrace` constant-time noninterference paired with `ImemRam.qImemRam_obs_irrelevant`,
3. BDMA `FilterProtectsWord` external-memory isolation (`threePlusOne_filter_isolation`). -/
theorem baoweb_2k1p_3plus1_interleaved_projection_and_ct
    (sA sB : BioSystem) (evs : List BioEvent) (widx : BitVec 30)
    (henA : sA.coreEnabled.get 3 = true) (henB : sB.coreEnabled.get 3 = true)
    (hdA : FifoEventsDisjointFrom3 sA.shared.fifoEvents)
    (hdB : FifoEventsDisjointFrom3 sB.shared.fifoEvents)
    (hevs : ∀ ev ∈ evs, IsEvent3Plus1 true ev)
    (hA0 : Trace012Confined true sA (project012 true evs))
    (hA3 : Trace3Confined sA (project3 evs))
    (hB0 : Trace012Confined true sB (project012 true evs))
    (hB3 : Trace3Confined sB (project3 evs))
    (hObs012 : ∀ c : CoreId, c ≠ 3 →
      bioObsTrace c sA (project012 true evs) = bioObsTrace c sB (project012 true evs))
    (hObs3 : bioObsTrace 3 sA (project3 evs) = bioObsTrace 3 sB (project3 evs))
    (hPc012 : ∀ c : CoreId, c ≠ 3 →
      corePcTrace c sA (project012 true evs) = corePcTrace c sB (project012 true evs))
    (hPc3 : corePcTrace 3 sA (project3 evs) = corePcTrace 3 sB (project3 evs))
    (hProt : FilterProtectsWord sA.shared.filter widx)
    (hNoExt : ∀ ev ∈ evs, EventPreservesProtectedExtWord widx ev) :
    StateEq012 (runTrace sA evs) (runTrace sA (project012 true evs)) ∧
    StateEq3 (runTrace sA evs) (runTrace sA (project3 evs)) ∧
    (∀ st₁ st₂ : ImemRamState, ∀ inp : ImemRamIn,
      (qImemRam.stepFn st₁.toQ inp.toQ).2 = (qImemRam.stepFn st₂.toQ inp.toQ).2) ∧
    (∀ c : CoreId, bioObsTrace c sA evs = bioObsTrace c sB evs) ∧
    (∀ c : CoreId, baoExtObsTrace c sA evs = baoExtObsTrace c sB evs) ∧
    (∀ c : CoreId, corePcTrace c sA evs = corePcTrace c sB evs) ∧
    (runTrace sA evs).shared.extMem.readWord widx = sA.shared.extMem.readWord widx ∧
    (runTrace sA evs).shared.filter = sA.shared.filter := by
  have hP := baoweb_ghash_3plus1_trace_projection sA evs henA hdA hevs hA0 hA3
  have hCT := baoweb_ghash_3plus1_universal_ct sA sB evs henA henB hdA hdB hevs
    hA0 hA3 hB0 hB3 hObs012 hObs3 hPc012 hPc3
  have hFlt := threePlusOne_filter_isolation sA evs widx hProt hNoExt
  exact ⟨hP.1, hP.2.1, hCT.1, hCT.2.1, hCT.2.2.1, hCT.2.2.2, hFlt.1, hFlt.2⟩

/-- **Headline 6 (`baoweb_2k1p_3plus1_multiphase_ghash_end_to_end`, ZERO Kraken TCB):**
Unconditional multi-phase `BaoWeb2k1p` (full FIPS 203 ML-KEM-768 KeyGen / Encaps / Decaps phases
separated by `baoweb2k1pReloadEvs`) ⊗ multi-job persistent Core `3` Shoup-22 GHASH (`boot` +
arbitrary `GhashJobSpec` sequence matching NIST SP 800-38D `ghashBlocksAcc`) + `.pinChange`
interleaving + BDMA `FilterProtectsWord` external-memory protection across the ENTIRE 4-core
trace! -/
theorem baoweb_2k1p_3plus1_multiphase_ghash_end_to_end {sys₀ : BioSystem}
    (bootClks : List (BitVec 30)) (hBootLen : bootClks.length = ghashBootSteps)
    (hen3 : sys₀.coreEnabled.get 3 = true)
    (hEvCfg : BaoWeb2k1pEvCfg sys₀.shared.fifoEvents)
    (h3nt : (sys₀.cores.get 3).trapped = false) (h3np : (sys₀.cores.get 3).pendingWb = none)
    (h3pc : (sys₀.cores.get 3).pc = 0#32)
    (h3im : GhashImemOk sys₀.shared.imems) (h3flt : Ifram0Window0Ok sys₀.shared.filter)
    (widx : BitVec 30) (hProt : FilterProtectsWord sys₀.shared.filter widx)
    (actions : List BaoWebGhashAction)
    (hActValid : ∀ a ∈ actions, match a with
      | .mlKemPhase op => op.Valid
      | .ghashJob writes job clks =>
          clks.length = ghashJobStepCount job ∧
          (∀ p ∈ writes, p.1 ≠ widx) ∧
          (∀ (s : BioSystem) (lA : BitVec 32) (h? : Option GhashBlock),
            GhashJobPre (runTrace s (ghashHostPrepEvs writes)).shared lA h? job)
      | .pinChange _ => True) :
    ∃ (evs : List BioEvent) (sys₁ : BioSystem)
      (jobsDone lastAck : BitVec 32) (curH? : Option GhashBlock),
      BioSystemSteps evs sys₀ sys₁ ∧
      (∀ ev ∈ evs, IsEvent3Plus1 true ev) ∧
      (∀ ev ∈ evs, EventPreservesProtectedExtWord widx ev) ∧
      GhashCore3PollReady (sys₁.cores.get 3) sys₁.shared jobsDone lastAck ∧
      (∀ h, curH? = some h → GhashCore3KeyInstalled sys₁.shared h) ∧
      sys₁.shared.extMem.readWord widx = sys₀.shared.extMem.readWord widx ∧
      sys₁.shared.filter = sys₀.shared.filter ∧
      BaoWeb2k1pEvCfg sys₁.shared.fifoEvents :=
  baoweb_2k1p_3plus1_ghash_session_compose bootClks hBootLen hen3 hEvCfg h3nt h3np h3pc h3im
    h3flt widx hProt actions hActValid

/-- **Headline 7 (`baoweb_2k1p_3plus1_contention_free_and_fair_liveness`, ZERO Kraken TCB):**
Packages:
1. Global 4-core / 4-FIFO hardware contention freedom (`PriorityDemuxRaceFree` +
   `FifoSingleWriterReaderFree`, `ERRATA.md` E9/E10),
2. Joint `AllCoresFair sched → BioLeadsTo` scheduler-fair termination for Cluster `012` ×
   Cluster `3` (directly via landed `StaticThreePlusOne.coreFair_leadsTo_of_kahn_progress`),
3. Coinductive `Concurrency.Safely` preservation under `CertifiedStep3Plus1`. -/
theorem baoweb_2k1p_3plus1_contention_free_and_fair_liveness
    (P Inv012 Inv3 InvSafe PostSafe : BioSystem → Prop)
    (hConf012 : ∀ s, P s → ∀ c : CoreId, c ≠ 3 → Core012ConfinedAt c (s.cores.get c) s.shared)
    (hConf3 : ∀ s, P s → Core3ConfinedAt (s.cores.get 3) s.shared)
    (hDemux012 : ∀ s, P s →
      (∀ c₁ c₂, c₁ ≠ 3 → c₂ ≠ 3 → CoreWritesEvSet c₁ s → CoreWritesEvSet c₂ s → c₁ = c₂) ∧
      (∀ c₁ c₂, c₁ ≠ 3 → c₂ ≠ 3 → CoreWritesEvClr c₁ s → CoreWritesEvClr c₂ s → c₁ = c₂))
    (hFifo012 : ∀ s, P s → ∀ f : FifoId, f ≠ 3 →
      (∀ c₁ c₂, c₁ ≠ 3 → c₂ ≠ 3 → CoreWritesFifo c₁ f s → CoreWritesFifo c₂ f s → c₁ = c₂) ∧
      (∀ c₁ c₂, c₁ ≠ 3 → c₂ ≠ 3 → CoreReadsFifo c₁ f s → CoreReadsFifo c₂ f s → c₁ = c₂))
    (live012 : ClusterLivenessSpec012 true Inv012) (live3 : ClusterLivenessSpec3 Inv3)
    (sys0 : BioSystem) (sched : Nat → BioEvent)
    (hSched : ∀ i, IsEvent3Plus1 true (sched i))
    (hLiveInv : ∀ i,
      let s := schedTrace sys0 sched i
      Inv012 s ∧ Inv3 s ∧ s.coreEnabled.get 3 = true ∧
      FifoEventsDisjointFrom3 s.shared.fifoEvents ∧
      (∀ c : CoreId, c ≠ 3 →
        Core012ConfinedAt c (s.cores.get c) s.shared ∧
        (s.coreEnabled.get c = true → NoQuantumAccess c (s.cores.get c) s.shared)) ∧
      Core3ConfinedAt (s.cores.get 3) s.shared ∧
      (s.coreEnabled.get 3 = true → NoQuantumAccess 3 (s.cores.get 3) s.shared))
    (hFair : AllCoresFair sched)
    (hStepSafe : ∀ s ev, InvSafe s → IsCertifiedBaoWebGhashEvent ev → InvSafe (stepSystem s ev).1)
    (hPostSafe : ∀ s, InvSafe s → PostSafe s) (hSafe0 : InvSafe sys0) :
    PriorityDemuxRaceFree P CoreWritesEvSet CoreWritesEvClr ∧
    FifoSingleWriterReaderFree P ∧
    BioLeadsTo (fun _ => True)
      (fun i => live012.Done (schedTrace sys0 sched i) ∧ live3.Done (schedTrace sys0 sched i)) ∧
    Safely (fun s R => ∀ s', CertifiedStep3Plus1 s s' → R s') PostSafe sys0 := by
  obtain ⟨hDemux, hFifo⟩ :=
    baoweb_ghash_3plus1_hw_contention_free P hConf012 hConf3 hDemux012 hFifo012
  obtain ⟨_, _, hJoint⟩ :=
    baoweb_ghash_3plus1_coreFair_liveness Inv012 Inv3 live012 live3 sys0 sched hSched hLiveInv hFair
  obtain ⟨hSafely, _⟩ := baoweb_ghash_3plus1_safely InvSafe PostSafe hStepSafe hPostSafe sys0 hSafe0
  exact ⟨hDemux, hFifo, hJoint, hSafely⟩

/-! ## 4. Headline 8: Direct 4-Core Fabricated `qPicoRv32` Gate-Level RTL Lifts -/

/-- **Headline 8 (`baoweb_2k1p_4core_qPicoRv32_refines`, ZERO Kraken TCB):**
Direct fabricated `1,202`-FF Quartz `qPicoRv32` (`runPicoCoreStream cid` + `CoreBoundaryRel cid`)
RTL refinement theorem covering ALL 4 cores `cid ∈ {0, 1, 2, 3}` under arbitrary `BusLive readys`
wait states (instantiated for Core `3` GHASH `boot`/`setKey`/`ghash` by
`Ghash.ghash_c3_qPicoRv32_{boot,setKey,ghash}`). -/
theorem baoweb_2k1p_4core_qPicoRv32_refines (cid : CoreId) (q : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 n : Nat)
    (hlive : BusLive readys) (hrel : CoreBoundaryRel cid q core shared)
    (Inv : BioCoreState → BioSharedState → Prop) (hInv0 : Inv core shared)
    (hInvPre : ∀ c sh t, Inv c sh → StepPrecondStream cid c sh (envs t))
    (hInvNext : ∀ c sh tRd tWb, Inv c sh →
      let stepEnv : BioCoreEnv :=
        { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (c', sh', _) := stepCore cid c sh stepEnv
      Inv c' sh') :
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ n ∧ stepEnvs.length = n ∧
      StreamSampleAligned envs t0 K stepEnvs ∧
      let (core', shared') := bioCoreSteps cid core shared stepEnvs
      runPicoCoreStream cid q shared envs readys t0 K = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' :=
  qPicoRv32_refines_bioCoreSteps_stream cid q core shared envs readys t0 n hlive hrel
    Inv hInv0 hInvPre hInvNext

/-! ## 5. Headline 9: Concrete 4-Binary Non-Vacuity & Step-Interleaving Witness -/

/-- **Headline 9 (`baoweb_2k1p_3plus1_nonvacuity_witness`, ZERO Kraken TCB):**
Concrete constructive witness simultaneously exhibiting:
1. An explicit 4-core `BioSystem` loading ALL 4 SHA-256-pinned UF2 binaries
   (`baoweb_2k1p_768_c{0,1,2}` + `ghash_shoup22_dma_c3`), `baoweb2k1pDefaultEvCfg`, IFRAM0
   Window-0 `FilterConfig` + `FilterProtectsWord`, and NIST SP 800-38D TC2 mailbox/DMA buffer,
2. A concrete step-by-step interleaved `3+1` trace `evs` (interleaving `baoweb2k1pReloadEvs`
   with Core `3` `ghash_shoup22_dma_c3` `_start` boot) satisfying `IsCertifiedBaoWebGhashEvent`,
   `Trace012Confined`, `Trace3Confined`, exact `bioObsTrace` projection on all 4 cores, and BDMA
   `FilterProtectsWord` external-memory preservation! -/
theorem baoweb_2k1p_3plus1_nonvacuity_witness :
    (∃ sys₀ : BioSystem,
      BaoWeb2k1pReady sys₀ ∧
      sys₀.coreEnabled.get 3 = true ∧
      (sys₀.cores.get 3).trapped = false ∧
      (sys₀.cores.get 3).pendingWb = none ∧
      (sys₀.cores.get 3).pc = 0#32 ∧
      GhashImemOk sys₀.shared.imems ∧
      Ifram0Window0Ok sys₀.shared.filter ∧
      FilterProtectsWord sys₀.shared.filter baowebProtectedExtWidx ∧
      FifoEventsDisjointFrom3 sys₀.shared.fifoEvents ∧
      ghashMbCmd sys₀.shared = 1#32 ∧ ghashMbAck sys₀.shared = 0#32 ∧
      ghashMbBody sys₀.shared ⟨0, by decide⟩ = 3#32 ∧
      ghashMbBody sys₀.shared ⟨2, by decide⟩ = 0x50000080#32 ∧
      ghashMbBody sys₀.shared ⟨3, by decide⟩ = 2#32 ∧
      (ghashMbBody sys₀.shared ⟨4, by decide⟩).getLsbD 0 = true ∧
      (ghashMbBody sys₀.shared ⟨4, by decide⟩).getLsbD 1 = true ∧
      ghashMbHKey sys₀.shared = words4ToGhashBlock katTc2H ∧
      GhashDmaBufOk sys₀.shared.filter 0x50000080#32 (katTc2Blocks.map words4ToGhashBlock).length ∧
      GhashExtHasBlocks sys₀.shared 0x50000080#32 (katTc2Blocks.map words4ToGhashBlock)) ∧
    (∃ (sys₀ : BioSystem) (evs : List BioEvent),
      BaoWeb2k1pReady sys₀ ∧
      (∀ ev ∈ evs, IsCertifiedBaoWebGhashEvent ev) ∧
      Trace012Confined true sys₀ (project012 true evs) ∧
      Trace3Confined sys₀ (project3 evs) ∧
      let sf := runTrace sys₀ evs
      BaoWeb2k1pReady sf ∧
      GhashCore3PollReady (sf.cores.get 3) sf.shared 0#32 0#32 ∧
      (∀ c : CoreId, c ≠ 3 → bioObsTrace c sys₀ evs = bioObsTrace c sys₀ (project012 true evs)) ∧
      bioObsTrace 3 sys₀ evs = bioObsTrace 3 sys₀ (project3 evs) ∧
      sf.shared.extMem.readWord baowebProtectedExtWidx =
        sys₀.shared.extMem.readWord baowebProtectedExtWidx) :=
  ⟨baoweb_2k1p_3plus1_init_exists, baoweb_2k1p_3plus1_step_interleave_witness⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
