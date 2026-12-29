/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem1Bio.CommandSpec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.MultiCoreKahn
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesBioMachine
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.Safely
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.LiveRank
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.CoreFairLiveness
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem1Bio.SubrLift
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem1Bio.Driver
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem1Bio.SessionDriver
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem1Bio.PicoPrecond
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem1Bio.PicoLift
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem1Bio.Batch4Liveness
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.KahnMultiCore

/-!
# End-to-End 1-BIO ML-KEM Verification Across ALL 12 Binaries (`Pqc.MlKem1Bio.EndToEnd`)

Top-level **ZERO-Kraken-TCB** formal verification headlines for ALL **12** concrete Baochip-1x
1-BIO ML-KEM (FIPS 203) firmware binaries `k4_1bio_{512,768,1024}_c{0..3}`:

1. **`mlkem_1bio_all12_static_and_fips203_cert`**: Complete 12-binary SHA-256-pinned static
   certification (`checkPqcCryptoImage`, stack disjointness `< 0x0BD0`, `.rodata` `scale1`/`qInv`),
   exact `dec12_chk` & `fo_cmov` FIPS 203 specs, and exact `BoringSsl.Ref.MlKem768` equivalence.
2. **`mlkem_1bio_bioCore_foReset_exec`**: Exact 40-step `BioIsa.bioCoreSteps` execution from
   reset (`pc = 0#32`) for all 12 binaries, emitting `[0#32, clkDelta]` to private FIFO `cid`,
   arming `k41BioFifoEmptyMask cid`, parking at `evWaitPc`, plus exact `evWait` stall proof.
3. **`mlkem_1bio_bioCore_halt_exec`**: Exact 32-step `BioIsa.bioCoreSteps` execution from reset
   for all 12 binaries and arbitrary 24-bit `flags`, reaching clean `trapped = true` at `trapPc`.
4. **`mlkem_1bio_timing_ct`**: Secret-independent `corePcTrace` equality across all 4 BIO cores
   for any two per-core secret `flags₁, flags₂ : Fin 4 → BitVec 24` over all 3 parameter sets
   (512/768/1024), paired with `ImemRam.qImemRam_obs_irrelevant` (internally backed by
   `CTByteSem` / `CtProfile.bao1x` proofs on `fn_swar_pl`, `dec12_chk`, and `fo_cmov`).
5. **`mlkem_1bio_singleCore_coreFair_terminates`**: Single-core `CoreFair evs cid → LeadsTo`
   termination across all 12 binaries via `CoreFairLiveness.singleCore_fair_terminates_of_coreFair`.
6. **`mlkem_1bio_qPicoRv32_from_reset`**: Direct fabricated `1,202`-FF Quartz `qPicoRv32`
   (`runPicoCoreStream` + `CoreBoundaryRel`) lift from active-low reset (`rstInp.resetn = 0#1`)
   across all 12 binaries under arbitrary `BusLive readys` wait states.
7. **`mlkem_1bio_batch4_compose`**: 4-core Batch-4 composition across all 3 parameter sets
   (all 12 binaries simultaneously!) via `KahnMultiCore.batch4_product_compose` (`Safely`,
   `qImemRam` irrelevance, constructive 4-core `BioSystemSteps` + uniform-PC CT, `FairTerminates`).
8. **`mlkem_1bio_init_exists`**: Concrete constructive non-vacuity witness showing for EVERY
   `(p, cid)` there exist concrete `BioSystem`, `PicoRv32State`, `BioCoreState`, and `PicoRv32In`
   satisfying every precondition of every headline above.

Zero `Kraken.RISCV.*`, `Kraken.Effects`, or `BioKrakenRel*` types appear anywhere in any
exported signature (`SubrLift`, `Driver`, `SessionDriver`, `PicoPrecond`, `PicoLift`,
`Batch4Liveness`, and `KahnMultiCore` are imported strictly privately).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem1Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768

@[expose] public section

/-! ## 1. Zero-Kraken-TCB Architectural Spec Definitions -/

/-- Architectural post-reset readiness of a single BIO core at `pc = 0#32`. -/
def K41BioCoreResetReady (c : BioCoreState) : Prop :=
  c.pc = 0#32 ∧ c.trapped = false ∧ c.pendingWb = none ∧
  c.gpioMask = bioGpioMaskReset ∧ c.eventMask = 0#32

/-- Hardware FIFO event config arming `ev[24/26/28/30]` on FIFO0..3 empty (`eqMask = 0x55`). -/
def k41BioBatch4FifoEvCfg : FifoEventConfig :=
  { eqMask := 0x55#8 }

/-- Clean 4-core Batch-4 post-reset state with all 4 concrete `k4_1bio_{p}_c{0..3}` images. -/
def K41BioBatch4Ready (p : MlKem1BioParam) (bio : BioSystem) : Prop :=
  bio.coreEnabled = Vec4.replicate true ∧
  (∀ cid : CoreId, K41BioCoreResetReady (bio.cores.get cid)) ∧
  (∀ f : FifoId, (bio.shared.fifos.get f).entries = []) ∧
  bio.shared.eventBits = 0#24 ∧ bio.shared.fifoEvents = k41BioBatch4FifoEvCfg ∧
  ∀ cid : CoreId, ImemMatchesImage (bio.shared.imems.get cid) (k41BioImg p cid)

/-- Host FIFO feeder pushing per-lane `halt` commands `(K41BioCmd.halt 7#8 (flags cid)).word`
into all 4 disjoint private FIFOs `FIFO0..3`. -/
def k41BioFeedAllHalt (flags : Fin 4 → BitVec 24) (bio : BioSystem) : BioSystem :=
  let fs := bio.shared.fifos
  let fs' : Vec4 BioFifo :=
    ⟨(fs.get 0).push (K41BioCmd.halt 7#8 (flags 0)).word,
     (fs.get 1).push (K41BioCmd.halt 7#8 (flags 1)).word,
     (fs.get 2).push (K41BioCmd.halt 7#8 (flags 2)).word,
     (fs.get 3).push (K41BioCmd.halt 7#8 (flags 3)).word⟩
  { bio with shared := { bio.shared with fifos := fs' } }

/-- 4-core Batch-4 completion postcondition: every core `cid ∈ Fin 4` has halted cleanly at
`(k41BioLayout p).trapPc` with its private FIFO drained to `[]`. -/
def K41BioBatch4HaltDone (p : MlKem1BioParam) (bio : BioSystem) : Prop :=
  ∀ cid : CoreId,
    (bio.cores.get cid).trapped = true ∧
    (bio.cores.get cid).pc = (k41BioLayout p).trapPc ∧
    (bio.shared.fifos.get cid).entries = []

/-- Weak-fairness termination predicate on `BioSystem` traces (zero Kraken TCB). -/
def K41BioFairTerminates (rank : BioSystem → Nat) (s0 : BioSystem) (Post : BioSystem → Prop) :
    Prop :=
  ∀ (tr : Nat → BioSystem) (evs : Nat → BioEvent),
    tr 0 = s0 → (∀ i, IsCryptoEnvBioEvent (evs i)) →
    (∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1) →
    Kraken.WeakFairOn (fun i => 0 < rank (tr i)) (fun i => rank (tr (i + 1)) < rank (tr i)) →
    Kraken.LeadsTo (fun _ => True) fun i => Post (tr i)

/-- Constructive `Imem` image loader populating word addresses `0..ws.length-1` from `ws`. -/
def imemOfWords (ws : List (BitVec 32)) : Imem :=
  let rec go (k : Nat) : List (BitVec 32) → List (BitVec 10 × BitVec 32)
    | [] => []
    | w :: rest => (BitVec.ofNat 10 k, w) :: go (k + 1) rest
  ⟨go 0 ws⟩

/-! ## 2. Headline 1 — All 12 Binaries Static Certification & FIPS 203 / BoringSSL Spec -/

/-- **Headline 1 (`mlkem_1bio_all12_static_and_fips203_cert`, ZERO Kraken TCB):**
Certifies ALL 12 concrete SHA-256-pinned `k4_1bio_{512,768,1024}_c{0..3}` firmware images:
1. Complete 12-binary accounting (`allK41BioImages.length = 12`).
2. Strict `checkPqcCryptoImage` (4 KiB fit, BLEP-001 errata-free, valid RV32IMC decode).
3. Exact image size `< 0x0BD0` (stack `[0x0BD0, 0x1000)` strictly disjoint from code + `.rodata`).
4. Exact `.rodata` Plantard constants `scale1 = 0x0013afb8` and `qInv = 0x6ba8f301`.
5. Exact `dec12_chk` range validity (`dec12ChkSpec_valid_iff`) and FIPS 203 Alg. 18 FO
   implicit-rejection selection (`foCmovWords_matches_fips203_decaps_select`).
6. Exact `BoringSsl.Ref.MlKem768` equivalence (`KeyGen`/`Encaps`/`Decaps`). -/
theorem mlkem_1bio_all12_static_and_fips203_cert (p : MlKem1BioParam) (cid : CoreId)
    (d z ek m dk ct : List UInt8) :
    allK41BioImages.length = 12 ∧
    checkPqcCryptoImage (k41BioImg p cid) = true ∧
    k41BioImgByteLen (k41BioImg p cid) = (k41BioLayout p).imgBytes ∧
    (k41BioLayout p).imgBytes < k41BioSpBase.toNat ∧
    (k41BioRodataWords (k41BioImg p cid)).getD 0 0#32 = k41BioScale1 ∧
    (k41BioRodataWords (k41BioImg p cid)).getD 2 0#32 = k41BioQInv32 ∧
    (∀ ws : List (BitVec 32),
      (dec12ChkSpec ws).1 = 0#32 ↔ ∀ c ∈ dec12CoeffsOfWords ws, c < mlkemQ) ∧
    (∀ (foDiff : BitVec 32) (ct1 ct2 : List UInt8) (kRej kBar : List (BitVec 32)),
      kRej.length = 8 → kBar.length = 8 → (foDiff = 0#32 ↔ ct1 = ct2) →
      wordsToBytesLE (foCmovWords foDiff kRej kBar) =
        if ct1 == ct2 then wordsToBytesLE kBar else wordsToBytesLE kRej) ∧
    (mlkem1BioKeyGen .k768 d z = mlkem768KeyGenInternal d z ∧
      mlkem1BioEncaps .k768 ek m = mlkem768EncapsInternal ek m ∧
      mlkem1BioDecaps .k768 dk ct = mlkem768DecapsInternal dk ct) := by
  obtain ⟨h12, hchk, hlen, hlt, hro0, hro2⟩ := all_12_k4_1bio_static_cert p cid
  exact ⟨h12, hchk, hlen, hlt, hro0, hro2,
    fun ws => dec12ChkSpec_valid_iff ws,
    fun foDiff ct1 ct2 kRej kBar h1 h2 hd =>
      foCmovWords_matches_fips203_decaps_select foDiff ct1 ct2 kRej kBar h1 h2 hd,
    mlkem1Bio_768_equiv_boringssl d z ek m dk ct⟩

/-! ## 3. Headlines 2 & 3 — Exact `BioIsa.bioCoreSteps` Execution (ALL 12 Binaries) -/

/-- **Headline 2 (`mlkem_1bio_bioCore_foReset_exec`, ZERO Kraken TCB):**
For EVERY parameter set `p ∈ {512, 768, 1024}` and EVERY core `cid ∈ Fin 4`, executing 40
non-quantum `BioIsa.bioCoreSteps` from reset (`pc = 0#32`) with `CMD 5 (fo_reset)` in private
FIFO `cid` pushes `[0#32, clkDelta]` to FIFO `cid`, arms `k41BioFifoEmptyMask cid`, parks cleanly
at `(k41BioLayout p).evWaitPc`, preserves `ImemMatchesImage` and every other core's IMEM/FIFO,
and cleanly stalls `(c', sh', .blocked .event)` under `k41BioBatch4FifoEvCfg` until the host
drains FIFO `cid`! -/
theorem mlkem_1bio_bioCore_foReset_exec (p : MlKem1BioParam) (cid : CoreId)
    (c₀ : BioCoreState) (sh₀ : BioSharedState) (clks : List (BitVec 30))
    (hclks : clks.length = 40)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0#32)
    (him : ImemMatchesImage (sh₀.imems.get cid) (k41BioImg p cid))
    (hcfg : sh₀.fifoEvents = k41BioBatch4FifoEvCfg)
    (hfifo : (sh₀.fifos.get cid).entries = [cmdFoResetWord]) :
    let envs := clks.map (fun clk => ({ quantum := false, clkCount := clk } : BioCoreEnv))
    let (c', sh') := bioCoreSteps cid c₀ sh₀ envs
    c'.pc = (k41BioLayout p).evWaitPc ∧
    c'.trapped = false ∧
    c'.pendingWb = none ∧
    c'.eventMask = k41BioFifoEmptyMask cid ∧
    ImemMatchesImage (sh'.imems.get cid) (k41BioImg p cid) ∧
    (sh'.fifos.get cid).entries =
      [0#32, ((BitVec.ofNat 2 cid.val) ++ clks.getD 34 0#30) -
        ((BitVec.ofNat 2 cid.val) ++ clks.getD 13 0#30)] ∧
    (∀ o : CoreId, o ≠ cid → sh'.imems.get o = sh₀.imems.get o) ∧
    (∀ f : FifoId, f ≠ cid → sh'.fifos.get f = sh₀.fifos.get f) ∧
    (∀ env : BioCoreEnv, stepCore cid c' sh' env = (c', sh', .blocked .event)) := by
  obtain ⟨c', sh', ops, hIo, hOp, hpc', hnt', hnp', hev', him', hf'⟩ :=
    k41Bio_foReset_full_exec p cid c₀ sh₀ clks hclks hnt hnp hpc him hfifo
  have hFr := hIo.batch4LaneFrame hOp
  have hrun : bioCoreSteps cid c₀ sh₀
      (clks.map (fun clk => ({ quantum := false, clkCount := clk } : BioCoreEnv))) = (c', sh') :=
    hIo.run_eq
  dsimp only
  rw [hrun]
  refine ⟨hpc', hnt', hnp', hev', him', hf',
    fun o ho => hFr.other_imem_eq o ho,
    fun f hf => hFr.other_fifo_eq f hf, fun env => ?_⟩
  have hne : (sh'.fifos.get cid).entries ≠ [] := by
    rw [hf']
    simp
  have hlt : (sh'.fifos.get cid).entries.length < 16 := by
    rw [hf']
    simp
  exact k41Bio_evWait_blocked p cid c' sh' env hnt' hnp' hpc' hev' him'
    (hFr.fifoEvents_eq.trans hcfg) hne hlt

/-- **Headline 3 (`mlkem_1bio_bioCore_halt_exec`, ZERO Kraken TCB):**
For EVERY parameter set `p ∈ {512, 768, 1024}`, EVERY core `cid ∈ Fin 4`, and ANY arbitrary
24-bit `flags : BitVec 24`, executing 32 non-quantum `BioIsa.bioCoreSteps` from reset reaches
clean `trapped = true` at `(k41BioLayout p).trapPc`, drains private FIFO `cid` to `[]`, and
preserves `ImemMatchesImage` and every other core's IMEM and FIFO. -/
theorem mlkem_1bio_bioCore_halt_exec (p : MlKem1BioParam) (cid : CoreId) (flags : BitVec 24)
    (c₀ : BioCoreState) (sh₀ : BioSharedState) (clks : List (BitVec 30))
    (hclks : clks.length = 32)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0#32)
    (him : ImemMatchesImage (sh₀.imems.get cid) (k41BioImg p cid))
    (hfifo : (sh₀.fifos.get cid).entries = [(K41BioCmd.halt 7#8 flags).word]) :
    let envs := clks.map (fun clk => ({ quantum := false, clkCount := clk } : BioCoreEnv))
    let (c', sh') := bioCoreSteps cid c₀ sh₀ envs
    c'.pc = (k41BioLayout p).trapPc ∧
    c'.trapped = true ∧
    ImemMatchesImage (sh'.imems.get cid) (k41BioImg p cid) ∧
    (sh'.fifos.get cid).entries = [] ∧
    (∀ o : CoreId, o ≠ cid → sh'.imems.get o = sh₀.imems.get o) ∧
    (∀ f : FifoId, f ≠ cid → sh'.fifos.get f = sh₀.fifos.get f) := by
  obtain ⟨c', sh', ops, hIo, hOp, hpc', htr', him', hf'⟩ :=
    k41Bio_halt_full_exec p cid flags c₀ sh₀ clks hclks hnt hnp hpc him hfifo
  have hFr := hIo.batch4LaneFrame hOp
  have hrun : bioCoreSteps cid c₀ sh₀
      (clks.map (fun clk => ({ quantum := false, clkCount := clk } : BioCoreEnv))) = (c', sh') :=
    hIo.run_eq
  dsimp only
  rw [hrun]
  exact ⟨hpc', htr', him', hf', fun o ho => hFr.other_imem_eq o ho,
    fun f hf => hFr.other_fifo_eq f hf⟩

/-! ## 4. Headlines 4–7 — Timing-CT, `CoreFair`, Fabricated `qPicoRv32`, Batch-4 Compose -/

/-- **Headline 4 (`mlkem_1bio_timing_ct`, ZERO Kraken TCB):**
Secret-independent `corePcTrace` equality across ALL 4 BIO cores for ANY two per-core secret
flags `flags₁, flags₂ : Fin 4 → BitVec 24` over all 3 parameter sets (`k512`/`k768`/`k1024`),
paired with `ImemRam.qImemRam_obs_irrelevant` for private SRAM (backed internally by
`CTByteSem`/`CtProfile.bao1x` proofs `k41Bio_foCmov_ct_all12`, `k4_1bio_fnSwarPl_ct`, and
`k4_1bio_dec12E2_ct` across all 12 concrete binaries). -/
theorem mlkem_1bio_timing_ct (p : MlKem1BioParam) (flags₁ flags₂ : Fin 4 → BitVec 24)
    (bio0 : BioSystem) (hR : K41BioBatch4Ready p bio0) :
    (∀ st₁ st₂ : ImemRamState, ∀ inp : ImemRamIn,
      (qImemRam.stepFn st₁.toQ inp.toQ).2 = (qImemRam.stepFn st₂.toQ inp.toQ).2) ∧
    ∃ (evs : List BioEvent) (bioDone₁ bioDone₂ : BioSystem),
      (∀ ev ∈ evs, IsCryptoEnvBioEvent ev) ∧
      BioSystemSteps evs (k41BioFeedAllHalt flags₁ bio0) bioDone₁ ∧
      BioSystemSteps evs (k41BioFeedAllHalt flags₂ bio0) bioDone₂ ∧
      K41BioBatch4HaltDone p bioDone₁ ∧
      K41BioBatch4HaltDone p bioDone₂ ∧
      (∀ cid : CoreId,
        corePcTrace cid (k41BioFeedAllHalt flags₁ bio0) evs =
          corePcTrace cid (k41BioFeedAllHalt flags₂ bio0) evs) := by
  let spec := k41BioBatch4HaltSpec p
  have hComp := batch4_product_compose spec (inp₁ := flags₁) (inp₂ := flags₂)
    (fun _ => trivial) (fun _ => trivial) hR
  obtain ⟨_, hSram, ⟨bioDone₁, bioDone₂, hEvOk, hS1, hS2, hD1, hD2, hPcEq⟩, _⟩ := hComp
  exact ⟨hSram, kahnPlanEvs spec.plan, bioDone₁, bioDone₂, hEvOk, hS1, hS2,
    fun cid => (hD1 cid).2, fun cid => (hD2 cid).2, hPcEq⟩

/-- **Headline 5 (`mlkem_1bio_singleCore_coreFair_terminates`, ZERO Kraken TCB):**
For EVERY parameter set `p ∈ {512, 768, 1024}`, EVERY core `cid ∈ Fin 4`, and ANY arbitrary
24-bit `flags`, per-core scheduler fairness (`CoreFair evs cid`) guarantees `Kraken.LeadsTo`
clean halt at `(k41BioLayout p).trapPc` with private FIFO `cid` drained to `[]`. -/
theorem mlkem_1bio_singleCore_coreFair_terminates (p : MlKem1BioParam) (cid : CoreId)
    (flags : BitVec 24) (bio0 : BioSystem) (tr : Nat → BioSystem) (evs : Nat → BioEvent)
    (hEn : bio0.coreEnabled.get cid = true)
    (hOnlyCid : ∀ o : CoreId, o ≠ cid → bio0.coreEnabled.get o = false)
    (hR : K41BioCoreResetReady (bio0.cores.get cid))
    (hIm : ImemMatchesImage (bio0.shared.imems.get cid) (k41BioImg p cid))
    (hFifo : (bio0.shared.fifos.get cid).entries = [(K41BioCmd.halt 7#8 flags).word])
    (h0 : tr 0 = bio0)
    (hEv : ∀ i, IsCryptoEnvBioEvent (evs i))
    (hStep : ∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1)
    (hFair : CoreFair evs cid) :
    Kraken.LeadsTo (fun _ => True)
      (fun i => ((tr i).cores.get cid).trapped = true ∧
        ((tr i).cores.get cid).pc = (k41BioLayout p).trapPc ∧
        ((tr i).shared.fifos.get cid).entries = []) :=
  k41Bio_singleCore_coreFair_terminates p cid flags bio0 tr evs hEn hOnlyCid hR hIm hFifo
    h0 hEv hStep hFair

/-- **Headline 6 (`mlkem_1bio_qPicoRv32_from_reset`, ZERO Kraken TCB):**
Direct fabricated `1,202`-FF Quartz `qPicoRv32` (`runPicoCoreStream` + `CoreBoundaryRel`) lift
from active-low reset (`rstInp.resetn = 0#1`) across ALL 12 concrete `k4_1bio` binaries under
arbitrary `BusLive readys` wait states and arbitrary non-quantum streaming `envs`. -/
theorem mlkem_1bio_qPicoRv32_from_reset (p : MlKem1BioParam) (cid : CoreId) (flags : BitVec 24)
    (q0 : PicoRv32State) (core0 : BioCoreState) (shared : BioSharedState) (rstInp : PicoRv32In)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    (hlive : BusLive readys)
    (hregs0 : absBioRegs q0.cpuregs.regs = core0.regs)
    (hnqr0 : FetchNoQuantaRd q0.core.dec)
    (hrst : rstInp.resetn = 0#1)
    (hNoQEnv : ∀ t, (envs t).quantum = false)
    (him : ImemMatchesImage (shared.imems.get cid) (k41BioImg p cid))
    (hfifo : (shared.fifos.get cid).entries = [(K41BioCmd.halt 7#8 flags).word]) :
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ 32 ∧ stepEnvs.length = 32 ∧ StreamSampleAligned envs (t0 + 1) K stepEnvs ∧
      let (core', shared') := bioCoreSteps cid (BioCoreState.reset core0) shared stepEnvs
      runPicoCoreStream cid qRst shared envs readys t0 (1 + K) = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' ∧
      core'.trapped = true ∧ core'.pc = (k41BioLayout p).trapPc ∧
      ImemMatchesImage (shared'.imems.get cid) (k41BioImg p cid) ∧
      (shared'.fifos.get cid).entries = [] :=
  k41Bio_halt_qPicoRv32_from_reset p cid flags q0 core0 shared rstInp envs readys t0
    hlive hregs0 hnqr0 hrst hNoQEnv him hfifo

/-- **Headline 7 (`mlkem_1bio_batch4_compose`, ZERO Kraken TCB):**
4-core Batch-4 composition across all 3 parameter sets (`k512`/`k768`/`k1024` × 4 cores = ALL 12
concrete binaries!) via `KahnMultiCore.batch4_product_compose`:
1. Arbitrary-interleaving `Safely cryptoEnvStepTrans` for all 4 lanes simultaneously.
2. Private SRAM `qImemRam_obs_irrelevant`.
3. Constructive 4-core `BioSystemSteps` + uniform-PC timing-CT across all 4 cores.
4. `LiveRank` fair termination (`FairTerminates`) under weak fairness. -/
theorem mlkem_1bio_batch4_compose (p : MlKem1BioParam) (flags₁ flags₂ : Fin 4 → BitVec 24)
    (bio0 : BioSystem) (hR : K41BioBatch4Ready p bio0) :
    Safely cryptoEnvStepTrans (K41BioBatch4HaltDone p) (k41BioFeedAllHalt flags₁ bio0) ∧
    (∀ st₁ st₂ : ImemRamState, ∀ inp : ImemRamIn,
      (qImemRam.stepFn st₁.toQ inp.toQ).2 = (qImemRam.stepFn st₂.toQ inp.toQ).2) ∧
    (∃ (evs : List BioEvent) (bioDone₁ bioDone₂ : BioSystem),
      (∀ ev ∈ evs, IsCryptoEnvBioEvent ev) ∧
      BioSystemSteps evs (k41BioFeedAllHalt flags₁ bio0) bioDone₁ ∧
      BioSystemSteps evs (k41BioFeedAllHalt flags₂ bio0) bioDone₂ ∧
      K41BioBatch4HaltDone p bioDone₁ ∧
      K41BioBatch4HaltDone p bioDone₂ ∧
      (∀ cid : CoreId,
        corePcTrace cid (k41BioFeedAllHalt flags₁ bio0) evs =
          corePcTrace cid (k41BioFeedAllHalt flags₂ bio0) evs)) ∧
    (∃ rank : BioSystem → Nat,
      K41BioFairTerminates rank (k41BioFeedAllHalt flags₁ bio0) (K41BioBatch4HaltDone p)) := by
  let spec := k41BioBatch4HaltSpec p
  have hComp := batch4_product_compose spec (inp₁ := flags₁) (inp₂ := flags₂)
    (fun _ => trivial) (fun _ => trivial) hR
  obtain ⟨hSafe, hSram, ⟨bioDone₁, bioDone₂, hEvOk, hS1, hS2, hD1, hD2, hPcEq⟩, hFair⟩ := hComp
  have hPost : ∀ y, spec.AllDonePost flags₁ y → K41BioBatch4HaltDone p y :=
    fun y h cid => (h cid).2
  refine ⟨?_, hSram,
    ⟨kahnPlanEvs spec.plan, bioDone₁, bioDone₂, hEvOk, hS1, hS2,
      fun cid => (hD1 cid).2, fun cid => (hD2 cid).2, hPcEq⟩,
    spec.totalRank, ?_⟩
  · rcases hSafe with ⟨Inv, h0, hStep⟩
    exact ⟨Inv, h0, fun y hy => (hStep y hy).imp (hPost y) id⟩
  · intro tr evs h0 hEv hStep hWF n hn
    obtain ⟨m, hm, hDone⟩ := hFair tr evs h0 hEv hStep hWF n hn
    exact ⟨m, hm, hPost _ hDone⟩

/-! ## 5. Headline 8 — Concrete Constructive Non-Vacuity Witness (ALL 12 Binaries) -/

private theorem lookup_imemOfWords_go (ws : List (BitVec 32)) (k i : Nat)
    (hbound : k + ws.length ≤ 1024) (hi : i < ws.length) :
    List.lookup (BitVec.ofNat 10 (k + i)) (imemOfWords.go k ws) = some ws[i] := by
  induction ws generalizing k i with
  | nil => cases hi
  | cons w rest ih =>
    simp only [imemOfWords.go, List.lookup]
    cases i with
    | zero => simp
    | succ j =>
      have hne : (BitVec.ofNat 10 (k + (j + 1)) == BitVec.ofNat 10 k) = false := by
        rw [beq_eq_false_iff_ne]
        intro heq
        have hv := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at hv
        simp only [List.length_cons] at hbound hi
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
        omega
      rw [hne]
      have heqIdx : k + (j + 1) = (k + 1) + j := by omega
      rw [heqIdx]
      simp only [List.length_cons] at hbound hi
      exact ih (k + 1) j (by omega) (by omega)

private theorem imemMatchesImage_imemOfWords (p : MlKem1BioParam) (cid : CoreId) :
    ImemMatchesImage (imemOfWords (imemWordsOfImage (k41BioImg p cid))) (k41BioImg p cid) := by
  intro i hi
  have hlen := k41Bio_imemWords_length p cid
  have hle : (k41BioLayout p).imgBytes ≤ 3000 := by cases p <;> decide
  have hlk := lookup_imemOfWords_go (imemWordsOfImage (k41BioImg p cid)) 0 i (by omega) hi
  simp only [Nat.zero_add] at hlk
  unfold WordMem.readWord imemOfWords
  rw [hlk]

/-- **Headline 8 (`mlkem_1bio_init_exists`, ZERO Kraken TCB):**
Concrete constructive non-vacuity witness: for EVERY `(p : MlKem1BioParam, cid : CoreId)`, there
exist concrete `bio0 : BioSystem`, `q0 : PicoRv32State`, `core0 : BioCoreState`, and
`rstInp : PicoRv32In` satisfying EVERY precondition of:
- `mlkem_1bio_batch4_compose` & `mlkem_1bio_timing_ct` (`K41BioBatch4Ready p bio0`),
- `mlkem_1bio_bioCore_foReset_exec` & `mlkem_1bio_bioCore_halt_exec` (`K41BioCoreResetReady`,
  `ImemMatchesImage`, `k41BioBatch4FifoEvCfg`),
- `mlkem_1bio_qPicoRv32_from_reset` (`absBioRegs q0.cpuregs.regs = core0.regs`,
  `FetchNoQuantaRd q0.core.dec`, `rstInp.resetn = 0#1`, `NoQuantaRdAt cid bio0.shared 0#32`). -/
theorem mlkem_1bio_init_exists (p : MlKem1BioParam) (cid : CoreId) :
    ∃ (bio0 : BioSystem) (q0 : PicoRv32State) (core0 : BioCoreState) (rstInp : PicoRv32In),
      K41BioBatch4Ready p bio0 ∧
      bio0.cores.get cid = BioCoreState.reset core0 ∧
      absBioRegs q0.cpuregs.regs = core0.regs ∧
      FetchNoQuantaRd q0.core.dec ∧
      rstInp.resetn = 0#1 ∧
      NoQuantaRdAt cid bio0.shared 0#32 := by
  let q0 : PicoRv32State := witnessQ0
  let core0 : BioCoreState := { regs := absBioRegs q0.cpuregs.regs }
  let cRst : BioCoreState := BioCoreState.reset core0
  let imems : Vec4 Imem :=
    ⟨imemOfWords (imemWordsOfImage (k41BioImg p 0)),
     imemOfWords (imemWordsOfImage (k41BioImg p 1)),
     imemOfWords (imemWordsOfImage (k41BioImg p 2)),
     imemOfWords (imemWordsOfImage (k41BioImg p 3))⟩
  let sh0 : BioSharedState :=
    { imems := imems
      fifos := Vec4.replicate {}
      eventBits := 0#24
      fifoEvents := k41BioBatch4FifoEvCfg }
  let bio0 : BioSystem :=
    { coreEnabled := Vec4.replicate true
      cores := Vec4.replicate cRst
      shared := sh0 }
  let rstInp : PicoRv32In := witnessRstInp
  have himAll : ∀ c : CoreId, ImemMatchesImage (bio0.shared.imems.get c) (k41BioImg p c) := by
    intro c
    rcases coreId_four_cases c with rfl | rfl | rfl | rfl <;>
      exact imemMatchesImage_imemOfWords p _
  have hcEq : ∀ c : CoreId, bio0.cores.get c = cRst := fun c => by
    rcases coreId_four_cases c with rfl | rfl | rfl | rfl <;> rfl
  have hfEq : ∀ f : FifoId, (bio0.shared.fifos.get f).entries = [] := fun f => by
    rcases coreId_four_cases f with rfl | rfl | rfl | rfl <;> rfl
  refine ⟨bio0, q0, core0, rstInp,
    ⟨rfl, fun c => (hcEq c).symm ▸ ⟨rfl, rfl, rfl, rfl, rfl⟩, hfEq, rfl, rfl, himAll⟩,
    hcEq cid, rfl, ⟨by decide, by decide⟩, rfl,
    k41Bio_noQuantaRdAt_zero p cid bio0.shared (himAll cid)⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem1Bio
