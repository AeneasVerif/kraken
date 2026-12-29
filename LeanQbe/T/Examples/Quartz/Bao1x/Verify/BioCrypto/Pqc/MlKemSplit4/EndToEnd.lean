/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKemSplit4.ProtocolSpec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.MultiCoreKahn
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective.BioCryptoContract
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.CoreFairLiveness
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS.ObsTrace
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesBioMachine
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.Safely
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.LiveRank
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKemSplit4.KahnCompose
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKemSplit4.RtlTraceLift

/-!
# End-to-End 4-Bio ML-KEM (`k4_split4` & `k4_row4`, All 24 Binaries) Verification
(`BioCrypto.Pqc.MlKemSplit4.EndToEnd`)

Top-level **ZERO-Kraken-TCB** verification headlines covering ALL **24** SHA-256-pinned
Baochip-1x 4-Bio ML-KEM binaries in `ImageDataMlKem.allMlKemK44BioXpImages`
(`12 k4_row4_{512,768,1024}_c{0..3}` + `12 k4_split4_{512,768,1024}_c{0..3}`):

1. **`mlkem_split4_all24_certified`**:
   24/24 coverage of `allMlKemK44BioXpImages`, `checkPqcCryptoImage = true` (BLEP-001,
   KyberSlash 0 `DIV/REM`, 4 KiB SRAM fit, SHA-256 pin), stack-vs-code disjointness,
   `ro_jt` & `.rodata` Plantard/`ro_dtbl` layout certificates, depth-8-safe SPSC ring
   well-formedness (`split4Ring_wf`), decidable barrier `kahn_progress`
   (`barrier_kahn_progress_decidable`), single-writer event-bit ownership
   (`barrierBitSetter_bijective`), and FIPS 203 Plantard `basemul_plantard_equiv_fips203`.
2. **`mlkem_split4_kahn_end_to_end`**:
   Unified 4-core theorem across EVERY `(fam, lvl)` (all 24 binaries) combining:
   - `Safely cryptoEnvStepTrans (MlKem4BioAllDone fam lvl) (feedMlKem4BioSession bio0₁)`,
   - Universal `BioSystemSteps` preservation of all 4 SHA-256-pinned IMEMs, `NoQuantumAccess`,
     and every secret SRAM word `[sp₀ + 48 .. 4096)` across ALL `IsCryptoEnvBioEvent`s,
   - `CoreFair` scheduler-fair termination (`ActiveCoresFair evs 15#4 → LeadsTo`),
   - Constructive 5-wave 215-step `BioSystemSteps` execution reaching `MlKem4BioAllDone`,
   - Full `(pc, memAccess, status)` multi-core constant-time (`bioSysObsTrace cid`) across
     arbitrary secret SRAM payloads & clocks, AND
   - Private-SRAM observability irrelevance (`ImemRam.qImemRam_obs_irrelevant`).
3. **`mlkem_split4_qPicoRv32_full_run_lift`**:
   Direct full-run `1,202`-FF fabricated Quartz `qPicoRv32` RTL lift from active-low hardware
   reset (`rstInp.resetn = 0#1`) onto `runPicoCoreStream` across ALL 24 binaries `(fam, lvl, cid)`
   under arbitrary `BusLive readys` wait states and arbitrary non-quantum `envs`.
4. **`mlkem_split4_init_exists`**:
   Concrete constructive non-vacuity witness instantiating `CryptoBioReadyState 15#4
   (MlKem4BioImemsLoaded fam lvl) (mlkem4BioInitSys fam lvl)` AND a concrete hardware-reset
   `PicoRv32State`/`PicoRv32In` witness for EVERY `(fam, lvl)` (all 24 binaries).

Zero `Kraken.RISCV.*`, `Kraken.Effects`, or `BioKrakenRel*` types appear anywhere in any
exported signature (`CoreLift`, `KahnCompose`, and `RtlTraceLift` are imported strictly privately).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKemSplit4

open Kraken
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

/-! ## 1. Headline 1: Complete 24-Binary Static, Protocol & FIPS 203 Math Certificate -/

/-- **Headline 1 (`mlkem_split4_all24_certified`, Zero-Kraken-TCB):**
Master static, protocol, and cryptographic math certificate covering ALL 24 SHA-256-pinned
4-Bio ML-KEM binaries (`k4_row4_{512,768,1024}_c{0..3}` and `k4_split4_{512,768,1024}_c{0..3}`). -/
theorem mlkem_split4_all24_certified :
    allMlKemK44BioXpImages.length = 24 ∧
    (allMlKem4BioTopologies.flatMap fun tl =>
      ([0, 1, 2, 3] : List CoreId).map (mlkem4BioImg tl.1 tl.2)) =
      allMlKemK44BioXpImages ∧
    (∀ fam lvl cid,
      checkPqcCryptoImage (mlkem4BioImg fam lvl cid) = true ∧
      (mlkem4BioImg fam lvl cid).peakStackBytes = mlkem4BioStackBytes fam lvl ∧
      (mlkem4BioImg fam lvl cid).imageBytes + (mlkem4BioImg fam lvl cid).peakStackBytes ≤ 4096) ∧
    checkSplit4RingWf = true ∧
    checkBarrierKahnProgress = true ∧
    (∀ b₁ b₂ : Fin 4, barrierBitSetter b₁ = barrierBitSetter b₂ → b₁ = b₂) ∧
    (∀ a z : Nat, a ≤ 1290167 →
      plantardU mlkemQ a (makePlantardZu mlkemQ mlkemQInv32 z) = (a * z) % mlkemQ ∧
      plantardU mlkemQ a (makePlantardZu mlkemQ mlkemQInv32 z) < mlkemQ) :=
  ⟨mlkem4BioImg_covers_all_24.1,
   mlkem4BioImg_covers_all_24.2,
   fun fam lvl cid =>
     let hl := mlkem4Bio_layout_and_tables_cert fam lvl cid
     ⟨mlkem4BioImg_cert fam lvl cid, hl.1, hl.2.1⟩,
   split4Ring_wf,
   barrier_kahn_progress_decidable,
   barrierBitSetter_bijective,
   mlkem_plantardU_exact⟩

/-! ## 2. Headline 2: 4-Core Kahn Safety, `CoreFair` Liveness & Full `(pc, memAccess, status)` CT -/

/-- **Headline 2 (`mlkem_split4_kahn_end_to_end`, Zero-Kraken-TCB, All 24 Binaries):**
Unified 4-core end-to-end Kahn theorem for EVERY `(fam, lvl)` (`row4`/`split4` ×
`512`/`768`/`1024`, all **24 binaries**) and ANY two ready 4-core states `bio0₁, bio0₂`
(with arbitrary distinct secret SRAM payloads `[sp₀ + 48 .. 4096)` and arbitrary clocks):
1. **`Safely`**: partial correctness `Safely cryptoEnvStepTrans (MlKem4BioAllDone fam lvl)`.
2. **Universal Safety & Secret-SRAM Framing**: EVERY finite `BioSystemSteps` trace of
   `IsCryptoEnvBioEvent`s preserves all 4 IMEMs, `NoQuantumAccess`, and every secret SRAM word
   `[sp₀ + 48 .. 4096)` bit-for-bit on all 4 cores.
3. **`CoreFair` Liveness**: under ANY infinite `IsCryptoEnvBioEvent` interleaving satisfying
   `ActiveCoresFair evs 15#4`, the system terminates in `MlKem4BioAllDone fam lvl` (`LeadsTo`).
4. **Constructive Execution & Full `(pc, memAccess, status)` Multi-Core CT**:
   `mlkem4BioCanonicalEvs fam clk` executes cleanly via `BioSystemSteps` to `MlKem4BioAllDone`
   with **IDENTICAL** `(pc, memAccess, status)` `bioSysObsTrace cid` on all 4 cores, paired with
   `ImemRam.qImemRam_obs_irrelevant`. -/
theorem mlkem_split4_kahn_end_to_end (fam : MlKem4BioFamily) (lvl : MlKemSecLevel)
    {bio0₁ bio0₂ : BioSystem} (clk₁ clk₂ : BitVec 30)
    (hR₁ : CryptoBioReadyState 15#4 (MlKem4BioImemsLoaded fam lvl) bio0₁)
    (hR₂ : CryptoBioReadyState 15#4 (MlKem4BioImemsLoaded fam lvl) bio0₂) :
    let evs₁ := mlkem4BioCanonicalEvs fam clk₁
    let evs₂ := mlkem4BioCanonicalEvs fam clk₂
    let bioDone₁ := runTrace (feedMlKem4BioSession bio0₁) evs₁
    let bioDone₂ := runTrace (feedMlKem4BioSession bio0₂) evs₂
    Safely cryptoEnvStepTrans (MlKem4BioAllDone fam lvl) (feedMlKem4BioSession bio0₁) ∧
    (∀ (evs : List BioEvent) (bio1 : BioSystem),
      BioSystemSteps evs (feedMlKem4BioSession bio0₁) bio1 →
      (∀ ev ∈ evs, IsCryptoEnvBioEvent ev) →
      MlKem4BioImemsLoaded fam lvl bio1.shared.imems ∧
      (∀ cid : CoreId, NoQuantumAccess cid (bio1.cores.get cid) bio1.shared) ∧
      (∀ (cid : CoreId) (w : Nat),
        (4096 - mlkem4BioStackBytes fam lvl) / 4 + 12 ≤ w → w < 1024 →
        (bio1.shared.imems.get cid).readWord (BitVec.ofNat 10 w) =
          (bio0₁.shared.imems.get cid).readWord (BitVec.ofNat 10 w))) ∧
    (∀ (tr : Nat → BioSystem) (evs : Nat → BioEvent),
      tr 0 = feedMlKem4BioSession bio0₁ →
      (∀ i, IsCryptoEnvBioEvent (evs i)) →
      (∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1) →
      ActiveCoresFair evs 15#4 →
      LeadsTo (fun _ => True) (fun i => MlKem4BioAllDone fam lvl (tr i))) ∧
    (∀ ev ∈ evs₁, IsCryptoEnvBioEvent ev) ∧
    BioSystemSteps evs₁ (feedMlKem4BioSession bio0₁) bioDone₁ ∧
    BioSystemSteps evs₂ (feedMlKem4BioSession bio0₂) bioDone₂ ∧
    MlKem4BioAllDone fam lvl bioDone₁ ∧
    MlKem4BioAllDone fam lvl bioDone₂ ∧
    (∀ cid : CoreId,
      bioSysObsTrace cid (feedMlKem4BioSession bio0₁) evs₁ =
        bioSysObsTrace cid (feedMlKem4BioSession bio0₂) evs₂) ∧
    (∀ st₁ st₂ : ImemRamState, ∀ inp : ImemRamIn,
      (qImemRam.stepFn st₁.toQ inp.toQ).2 = (qImemRam.stepFn st₂.toQ inp.toQ).2) := by
  have hct := mlkem4Bio_canonical_exec_and_full_ct fam lvl clk₁ clk₂ hR₁ hR₂
  exact ⟨mlkem4Bio_safely fam lvl hR₁,
    fun _ _ hst hevs => mlkem4Bio_steps_preserve_imem_and_secrets fam lvl hR₁ hst hevs,
    fun tr evs h0 hEv hStep hFair =>
      mlkem4Bio_fair_terminates_coreFair fam lvl hR₁ tr evs h0 hEv hStep hFair,
    hct.1, hct.2.1, hct.2.2.1, hct.2.2.2.1, hct.2.2.2.2.1, hct.2.2.2.2.2.1, hct.2.2.2.2.2.2⟩

/-! ## 3. Headline 3: Direct Full-Run `1,202`-FF `qPicoRv32` RTL Lift (All 24 Binaries) -/

/-- **Headline 3 (`mlkem_split4_qPicoRv32_full_run_lift`, Zero-Kraken-TCB, All 24 Binaries):**
Direct full-run lift from active-low hardware reset (`rstInp.resetn = 0#1`) on fabricated
`1,202`-FF Quartz `qPicoRv32.stepFn` (`runPicoCoreStream`) across ALL **24** binaries
`(fam, lvl, cid)` under arbitrary `BusLive readys` wait states and arbitrary non-quantum `envs`. -/
theorem mlkem_split4_qPicoRv32_full_run_lift (fam : MlKem4BioFamily) (lvl : MlKemSecLevel)
    (cid : CoreId) (q0 : PicoRv32State) (core0 : BioCoreState) (shared : BioSharedState)
    (rstInp : PicoRv32In) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    (hlive : BusLive readys)
    (hregs0 : absBioRegs q0.cpuregs.regs = core0.regs)
    (hnqr0 : FetchNoQuantaRd q0.core.dec)
    (hrst : rstInp.resetn = 0#1)
    (hnqrPc0 : NoQuantaRdAt cid shared 0#32)
    (hNoQEnv : ∀ t, (envs t).quantum = false)
    (him : ImemMatchesBioImg (mlkem4BioImg fam lvl cid) (shared.imems.get cid))
    (hfifo : (shared.fifos.get cid).entries = mlkem4BioSessionCmds)
    (hev : shared.eventBits = 0x0f#24)
    (hPre : ∀ c sh t,
      (∃ es : List BioCoreEnv, bioCoreSteps cid (BioCoreState.reset core0) shared es = (c, sh)) →
      StepPrecondStream cid c sh (envs t)) :
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
    let n := mlkem4BioSessionLen fam cid
    let spW := (4096 - mlkem4BioStackBytes fam lvl) / 4
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ n ∧ stepEnvs.length = n ∧ StreamSampleAligned envs (t0 + 1) K stepEnvs ∧
      let (core', shared') := bioCoreSteps cid (BioCoreState.reset core0) shared stepEnvs
      runPicoCoreStream cid qRst shared envs readys t0 (1 + K) = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' ∧
      ImemMatchesBioImg (mlkem4BioImg fam lvl cid) (shared'.imems.get cid) ∧
      core'.trapped = true ∧
      core'.regs.X3 = 3329#32 ∧
      (shared'.imems.get cid).readWord (BitVec.ofNat 10 spW) = 4#32 ∧
      (shared'.imems.get cid).readWord (BitVec.ofNat 10 (spW + 3)) = 0x6ba8f301#32 ∧
      (shared'.fifos.get cid).entries = [] :=
  mlkem4Bio_qPicoRv32_full_run_from_reset fam lvl cid q0 core0 shared rstInp envs readys t0
    hlive hregs0 hnqr0 hrst hnqrPc0 hNoQEnv him hfifo hev hPre

/-! ## 4. Headline 4: Concrete Constructive Non-Vacuity Witness (`mlkem_split4_init_exists`) -/

/-- **Headline 4 (`mlkem_split4_init_exists`, Zero-Kraken-TCB, Concrete Non-Vacuity Witness):**
Constructs an explicit initial 4-core `BioSystem` (`mlkem4BioInitSys fam lvl`), concrete
`qPicoRv32` hardware state `q0`, reset input `rstInp`, and `BioCoreState` `core0` satisfying ALL
initial preconditions of `mlkem_split4_kahn_end_to_end` and `mlkem_split4_qPicoRv32_full_run_lift`
for EVERY `(fam, lvl)` (all **24 binaries**)! -/
theorem mlkem_split4_init_exists (fam : MlKem4BioFamily) (lvl : MlKemSecLevel) :
    ∃ (bio0 : BioSystem) (q0 : PicoRv32State) (core0 : BioCoreState) (rstInp : PicoRv32In),
      CryptoBioReadyState 15#4 (MlKem4BioImemsLoaded fam lvl) bio0 ∧
      absBioRegs q0.cpuregs.regs = core0.regs ∧
      FetchNoQuantaRd q0.core.dec ∧
      rstInp.resetn = 0#1 ∧
      ∀ cid : CoreId, NoQuantaRdAt cid bio0.shared 0#32 := by
  let bio0 := mlkem4BioInitSys fam lvl
  let core0 : BioCoreState := { regs := absBioRegs witnessQ0.cpuregs.regs }
  refine ⟨bio0, witnessQ0, core0, witnessRstInp, ?_, rfl, ⟨by decide, by decide⟩, rfl,
    fun cid => ?_⟩
  · refine ⟨fun cid => by rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> rfl,
      fun cid _ => by
        rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;>
          exact ⟨rfl, rfl, rfl, rfl, rfl⟩,
      fun cid h => absurd h (by rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide),
      fun fid => by rcases coreId_four_cases fid with rfl | rfl | rfl | rfl <;> rfl,
      rfl, rfl, loadMlKem4BioImems_loaded fam lvl⟩
  · have him := loadMlKem4BioImems_loaded fam lvl cid
    have h0w : (bio0.shared.imems.get cid).readWord 0#10 = 0x00001137#32 := by
      have hfit : 0 < (mlkem4BioImg fam lvl cid).imageBytes / 4 := by
        cases fam <;> cases lvl <;>
          rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide
      have hwVal : bioImgWordAt (mlkem4BioImg fam lvl cid) 0 = 0x00001137#32 := by
        cases fam <;> cases lvl <;>
          rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide
      exact (him 0 hfit).trans hwVal
    have hw0 : bioReadWord32 cid bio0.shared 0#32 = 0x00001137#32 := by
      unfold bioReadWord32 routeAddr
      have h0 : ((0#32 &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by decide
      dsimp only
      rw [h0]
      exact h0w
    have hw2 : bioReadWord32 cid bio0.shared (0#32 + 2#32) = 0x00001137#32 := by
      rw [← hw0]
      unfold bioReadWord32 routeAddr
      rfl
    unfold NoQuantaRdAt picoLatchedWord
    dsimp only
    rw [show (0#32 : BitVec 32).getLsbD 1 = false by decide, Bool.false_and]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold bioFetchWord32 bioReadHalf
    rw [hw0, hw2, picoDecodeAll_eq_direct]
    exact ⟨by decide, by decide⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKemSplit4
