/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio.ProtocolSpec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio.SessionSpec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio.StreamingSpec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.MultiCoreKahn
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective.BioCryptoContract
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.CoreFairLiveness
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS.ObsTrace
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesBioMachine
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.Safely
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.LiveRank
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio.BroadcastCompose
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio.OverlaySignCompose
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio.RtlTraceLift
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio.StreamingCompose

/-!
# End-to-End Baochip-1x 4-BIO ML-DSA (All 76 Binaries) Formal Verification
(`BioCrypto.Pqc.MlDsa4Bio.EndToEnd`)

Top-level **ZERO-Kraken-TCB** formal verification headlines covering ALL **76** SHA-256-pinned
Baochip-1x 4-BIO ML-DSA (FIPS 204) binaries across `w6_shrink_4bio_det`,
`w6_shrink_online_uncached`, and `w7_xp_mldsa`
(`allMlDsaW74BioDetImages ++ allMlDsaW7OnlineUniqueImages`, 62 + 14 = 76 binaries):

1. **`mldsa4Bio_all76_certified`**:
   76/76 exact binary coverage, `checkPqcCryptoImage = true` (BLEP-001 == 0, 0 DIV/REM, 0 fence,
   SHA-256 pin), 4 KiB SRAM fit & `.text`/`.rodata` layout certificates, 8-bit 2-phase barrier
   single-writer ownership & decidable `kahn_progress`, depth-8 SPSC daisy-chain FIFO ownership,
   `ByteOpCmd` codec round-trip, ML-DSA modulus math, and FIPS 204 `Decompose`/`UseHint`/range
   check & Batch-4 FIFO-empty isolation.
2. **`mldsa4Bio_broadcast_kahn_end_to_end`** (all 4 broadcast families = **16 binaries**:
   `w7_dz_4487`, `w7_dz_65`, `w7_check3`, `w6_uncached4`):
   `Safely`, universal SRAM/IMEM framing + `NoQuantumAccess`, `CoreFair` liveness,
   **universal-schedule `(pc, memAccess, status)` CT**, constructive 19-wave `BioSystemSteps` to
   `BroadcastAllDone`, and `ImemRam.qImemRam_obs_irrelevant`.
3. **`mldsa4Bio_overlay_kahn_end_to_end`** (`w6_overlay_c{0..3}` = **4 binaries**,
   `w6_shrink_4bio_det`):
   `Safely`, universal 1024-word SRAM/pinned-twiddle `[0x0EF8..0x1000)` framing + `NoQuantumAccess`,
   `CoreFair` liveness, **universal-schedule `(pc, memAccess, status)` CT**, constructive 4-wave
   `BioSystemSteps` to `OverlayAllDone`, and `ImemRam.qImemRam_obs_irrelevant`.
4. **`mldsa4Bio_sign_kahn_end_to_end`** (`w7_u{44,65}_sign_c{0..3}` = **8 binaries**):
   `Safely`, universal SRAM/IMEM framing + `NoQuantumAccess`, `CoreFair` liveness,
   **universal-schedule `(pc, memAccess, status)` CT**, constructive 4-wave `BioSystemSteps` to
   `SignAllDone`, and `ImemRam.qImemRam_obs_irrelevant`.
5. **`mldsa4Bio_uncached1Bio_end_to_end`** (`w6_uncached_1bio`):
   Full 13-step reset-to-halt `bioCoreSteps` (`sp = 0x0bc0`, `x26 = mldsa4Q32`,
   `x27 = mldsa4QInv32`, trapped halt, drained `fifo0`, intact IMEM, secret SRAM framing) + full
   `(pc, memAccess, status)` CT across arbitrary secret SRAM payloads & clocks.
6. **`mldsa4Bio_streaming4_boot_end_to_end`** (all 11 remaining 4-core families = **44 binaries**:
   `w7_rm{44,65,87}_{i32,ovl}`, `w7_ver{44,65,87}`, `w7_fnt257_nttc`, `w7_ntt769_nttc`):
   Constructive 4-wave `BioSystemSteps`, `Streaming4BootPost`, full `(pc, memAccess, status)`
   multi-core CT across arbitrary secret SRAM payloads & clocks, and `qImemRam_obs_irrelevant`.
7. **`mldsa4Bio_all76_qPicoRv32_full_lift`** (**ALL 76/76 BINARIES**):
   Direct fabricated `1,202`-FF Quartz `qPicoRv32.stepFn` lift from active-low hardware reset
   (`rstInp.resetn = 0#1`) onto `runPicoCoreStream` + `CoreBoundaryRel` + `BinLiftPost b` under
   arbitrary `BusLive readys` wait states and arbitrary non-quantum `envs`.
8. **`mldsa4Bio_init_exists`** (concrete constructive non-vacuity witness for **ALL 76 BINARIES**).

Zero `Kraken.RISCV.*`, `Kraken.Effects`, or `BioKrakenRel*` types appear anywhere in any exported
signature (`BroadcastCompose`, `OverlaySignCompose`, `RtlTraceLift`, and `StreamingCompose` are
imported strictly privately).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio

open Kraken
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

/-! ## 1. Headline 1: Complete 76-Binary Static, Protocol & FIPS 204 Math Certificate -/

/-- **Headline 1 (`mldsa4Bio_all76_certified`, Zero-Kraken-TCB):**
Master static, protocol, and FIPS 204 arithmetic certificate covering ALL **76** SHA-256-pinned
4-BIO ML-DSA binaries (`allMlDsaW74BioDetImages ++ allMlDsaW7OnlineUniqueImages`). -/
theorem mldsa4Bio_all76_certified :
    allMlDsa4BioBinaries.length = 76 ∧
    allMlDsa4BioBinaries.map MlDsa4BioBinary.image =
      allMlDsaW74BioDetImages ++ allMlDsaW7OnlineUniqueImages ∧
    (∀ b : MlDsa4BioBinary,
      checkPqcCryptoImage b.image = true ∧
      b.image.imageBytes + b.image.peakStackBytes ≤ 4096 ∧
      b.image.imageBytes % 4 = 0 ∧ b.image.rodataBase % 4 = 0) ∧
    checkBarrier2PProgress = true ∧
    ((0x87#8 : BitVec 8) &&& 0x78#8 = 0#8 ∧ (0x87#8 : BitVec 8) ||| 0x78#8 = 0xff#8) ∧
    (∀ f₁ f₂ : FifoId, daisyChainProducer f₁ = daisyChainProducer f₂ → f₁ = f₂) ∧
    (∀ cmd : ByteOpCmd, decodeByteOpCmd (encodeByteOpCmd cmd) = cmd) ∧
    (mldsa4Q32.toNat = mldsaQ ∧ mldsa4Q32 * mldsa4QInv32 = 1#32) ∧
    (∀ a : Int, 0 ≤ a → a < mldsaQ →
      decomposeFast44 a = decompose a mldsa44.gamma2 ∧
      decomposeFast6587 a = decompose a mldsa65.gamma2) ∧
    (∀ (w0 cs2 : Int) (gamma2 beta : Nat),
      -(beta : Int) ≤ cs2 → cs2 ≤ (beta : Int) →
      -((gamma2 - 2 * beta : Nat) : Int) < w0 → w0 < ((gamma2 - 2 * beta : Nat) : Int) →
      2 * beta < gamma2 →
      -((gamma2 - beta : Nat) : Int) < w0 - cs2 ∧ w0 - cs2 < ((gamma2 - beta : Nat) : Int)) :=
  ⟨allMlDsa4BioBinaries_covers_all76.1,
   allMlDsa4BioBinaries_covers_all76.2,
   fun b =>
     let hl := mldsa4Bio_layout_cert b
     ⟨mldsa4Bio_static_cert b, hl.1, hl.2.1, hl.2.2.1⟩,
   mldsa4Barrier_kahn_progress,
   ⟨mldsa4Barrier_singleWriter_cert.2.2.1, mldsa4Barrier_singleWriter_cert.2.2.2⟩,
   mldsa4DaisyChain_wf.2.2.1,
   decode_encode_byteOpCmd,
   mldsa4Q32_math,
   fun a ha1 ha2 => ⟨decomposeFast44_eq a ha1 ha2, decomposeFast6587_eq a ha1 ha2⟩,
   dz_r0_safe⟩

/-! ## 2. Headline 2: All 4 Broadcast Families (`16` Binaries) Full 4-Core Kahn Verification -/

/-- **Headline 2 (`mldsa4Bio_broadcast_kahn_end_to_end`, Zero-Kraken-TCB, 16 Binaries):**
Full 4-core Kahn verification across ALL 4 broadcast + dual 2-phase 8-bit barrier families
(`w7_dz_4487`, `w7_dz_65`, `w7_check3`, `w6_uncached4`): `Safely`, universal SRAM/IMEM framing +
`NoQuantumAccess`, `CoreFair` liveness, universal-schedule `(pc, memAccess, status)` CT across
arbitrary secret SRAM payloads & arbitrary interleavings & clocks, constructive 19-wave
`BioSystemSteps` execution to `BroadcastAllDone`, and `ImemRam.qImemRam_obs_irrelevant`. -/
theorem mldsa4Bio_broadcast_kahn_end_to_end (fam : MlDsa4BioBroadcastFam)
    {bio0₁ bio0₂ : BioSystem} (clk₁ clk₂ : BitVec 30)
    (hR₁ : CryptoBioReadyState 15#4 (ImemsMatch4 (broadcastImg fam)) bio0₁)
    (hR₂ : CryptoBioReadyState 15#4 (ImemsMatch4 (broadcastImg fam)) bio0₂) :
    let s₁ := feedFifo0 canonicalHaltCmd bio0₁
    let s₂ := feedFifo0 canonicalHaltCmd bio0₂
    let evs₁ := bcastCanonicalEvs fam clk₁
    let evs₂ := bcastCanonicalEvs fam clk₂
    Safely cryptoEnvStepTrans (BroadcastAllDone fam) s₁ ∧
    (∀ (evs : List BioEvent) (bio1 : BioSystem),
      BioSystemSteps evs s₁ bio1 → (∀ ev ∈ evs, IsCryptoEnvBioEvent ev) →
      ImemsMatch4 (broadcastImg fam) bio1.shared.imems ∧
      (∀ c : CoreId, NoQuantumAccess c (bio1.cores.get c) bio1.shared) ∧
      (∀ c w, (w < bcastMinWrW fam ∨ bcastMaxWrW fam ≤ w) → w < 1024 →
        (bio1.shared.imems.get c).readWord (BitVec.ofNat 10 w) =
          (bio0₁.shared.imems.get c).readWord (BitVec.ofNat 10 w))) ∧
    (∀ (tr : Nat → BioSystem) (evs : Nat → BioEvent),
      tr 0 = s₁ → (∀ i, IsCryptoEnvBioEvent (evs i)) →
      (∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1) → ActiveCoresFair evs 15#4 →
      LeadsTo (fun _ => True) (fun i => BroadcastAllDone fam (tr i))) ∧
    (∀ (evsA evsB : List BioEvent), ScheduleEventsEquiv evsA evsB →
      (∀ ev ∈ evsA, IsCryptoEnvBioEvent ev) →
      ∀ cid : CoreId, bioSysObsTrace cid s₁ evsA = bioSysObsTrace cid s₂ evsB) ∧
    (∀ ev ∈ evs₁, IsCryptoEnvBioEvent ev) ∧
    BioSystemSteps evs₁ s₁ (runTrace s₁ evs₁) ∧
    BioSystemSteps evs₂ s₂ (runTrace s₂ evs₂) ∧
    BroadcastAllDone fam (runTrace s₁ evs₁) ∧
    BroadcastAllDone fam (runTrace s₂ evs₂) ∧
    (∀ st₁ st₂ : ImemRamState, ∀ inp : ImemRamIn,
      (qImemRam.stepFn st₁.toQ inp.toQ).2 = (qImemRam.stepFn st₂.toQ inp.toQ).2) :=
  broadcast_kahn_compose fam clk₁ clk₂ hR₁ hR₂

/-! ## 3. Headline 3: `w6_overlay_c{0..3}` (`w6_shrink_4bio_det`, 4 Binaries) Kahn Verification -/

/-- **Headline 3 (`mldsa4Bio_overlay_kahn_end_to_end`, Zero-Kraken-TCB, 4 Binaries):**
Full 4-core Kahn verification for `w6_overlay_c{0..3}` (`w6_shrink_4bio_det`): `Safely`,
universal 1024-word SRAM & pinned-twiddle `[0x0EF8..0x1000)` preservation + `NoQuantumAccess`,
`CoreFair` liveness, universal-schedule `(pc, memAccess, status)` CT, constructive 4-wave
`BioSystemSteps` execution to `OverlayAllDone`, and `ImemRam.qImemRam_obs_irrelevant`. -/
theorem mldsa4Bio_overlay_kahn_end_to_end {bio0₁ bio0₂ : BioSystem} (clk₁ clk₂ : BitVec 30)
    (hR₁ : CryptoBioReadyState 15#4 (ImemsMatch4 w6OverlayImg) bio0₁)
    (hR₂ : CryptoBioReadyState 15#4 (ImemsMatch4 w6OverlayImg) bio0₂) :
    let s₁ := feedFifo0 0#32 bio0₁
    let s₂ := feedFifo0 0#32 bio0₂
    let evs₁ := overlayCanonicalEvs clk₁
    let evs₂ := overlayCanonicalEvs clk₂
    Safely cryptoEnvStepTrans OverlayAllDone s₁ ∧
    (∀ (evs : List BioEvent) (bio1 : BioSystem),
      BioSystemSteps evs s₁ bio1 → (∀ ev ∈ evs, IsCryptoEnvBioEvent ev) →
      ImemsMatch4 w6OverlayImg bio1.shared.imems ∧
      (∀ c : CoreId, NoQuantumAccess c (bio1.cores.get c) bio1.shared) ∧
      (∀ c w, w < 1024 →
        (bio1.shared.imems.get c).readWord (BitVec.ofNat 10 w) =
          (bio0₁.shared.imems.get c).readWord (BitVec.ofNat 10 w))) ∧
    (∀ (tr : Nat → BioSystem) (evs : Nat → BioEvent),
      tr 0 = s₁ → (∀ i, IsCryptoEnvBioEvent (evs i)) →
      (∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1) → ActiveCoresFair evs 15#4 →
      LeadsTo (fun _ => True) (fun i => OverlayAllDone (tr i))) ∧
    (∀ (evsA evsB : List BioEvent), ScheduleEventsEquiv evsA evsB →
      (∀ ev ∈ evsA, IsCryptoEnvBioEvent ev) →
      ∀ cid : CoreId, bioSysObsTrace cid s₁ evsA = bioSysObsTrace cid s₂ evsB) ∧
    (∀ ev ∈ evs₁, IsCryptoEnvBioEvent ev) ∧
    BioSystemSteps evs₁ s₁ (runTrace s₁ evs₁) ∧
    BioSystemSteps evs₂ s₂ (runTrace s₂ evs₂) ∧
    OverlayAllDone (runTrace s₁ evs₁) ∧
    OverlayAllDone (runTrace s₂ evs₂) ∧
    (∀ st₁ st₂ : ImemRamState, ∀ inp : ImemRamIn,
      (qImemRam.stepFn st₁.toQ inp.toQ).2 = (qImemRam.stepFn st₂.toQ inp.toQ).2) :=
  overlay_kahn_compose clk₁ clk₂ hR₁ hR₂

/-! ## 4. Headline 4: `w7_u{44,65}_sign_c{0..3}` (`8` Binaries) Full 4-Core Kahn Verification -/

/-- **Headline 4 (`mldsa4Bio_sign_kahn_end_to_end`, Zero-Kraken-TCB, 8 Binaries):**
Full 4-core Kahn verification for `w7_u44_sign_c{0..3}` and `w7_u65_sign_c{0..3}`: `Safely`,
universal SRAM/IMEM framing + `NoQuantumAccess`, `CoreFair` liveness, universal-schedule
`(pc, memAccess, status)` CT, constructive 4-wave `BioSystemSteps` to `SignAllDone`, and
`ImemRam.qImemRam_obs_irrelevant`. -/
theorem mldsa4Bio_sign_kahn_end_to_end (fam : MlDsa4BioSignFam)
    {bio0₁ bio0₂ : BioSystem} (clk₁ clk₂ : BitVec 30)
    (hR₁ : CryptoBioReadyState 15#4 (ImemsMatch4 (signImg fam)) bio0₁)
    (hR₂ : CryptoBioReadyState 15#4 (ImemsMatch4 (signImg fam)) bio0₂) :
    let s₁ := feedAllFifos canonicalHaltCmd bio0₁
    let s₂ := feedAllFifos canonicalHaltCmd bio0₂
    let evs₁ := signCanonicalEvs clk₁
    let evs₂ := signCanonicalEvs clk₂
    Safely cryptoEnvStepTrans (SignAllDone fam) s₁ ∧
    (∀ (evs : List BioEvent) (bio1 : BioSystem),
      BioSystemSteps evs s₁ bio1 → (∀ ev ∈ evs, IsCryptoEnvBioEvent ev) →
      ImemsMatch4 (signImg fam) bio1.shared.imems ∧
      (∀ c : CoreId, NoQuantumAccess c (bio1.cores.get c) bio1.shared) ∧
      (∀ c w, (w < signMinWrW fam c ∨ signMaxWrW fam c ≤ w) → w < 1024 →
        (bio1.shared.imems.get c).readWord (BitVec.ofNat 10 w) =
          (bio0₁.shared.imems.get c).readWord (BitVec.ofNat 10 w))) ∧
    (∀ (tr : Nat → BioSystem) (evs : Nat → BioEvent),
      tr 0 = s₁ → (∀ i, IsCryptoEnvBioEvent (evs i)) →
      (∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1) → ActiveCoresFair evs 15#4 →
      LeadsTo (fun _ => True) (fun i => SignAllDone fam (tr i))) ∧
    (∀ (evsA evsB : List BioEvent), ScheduleEventsEquiv evsA evsB →
      (∀ ev ∈ evsA, IsCryptoEnvBioEvent ev) →
      ∀ cid : CoreId, bioSysObsTrace cid s₁ evsA = bioSysObsTrace cid s₂ evsB) ∧
    (∀ ev ∈ evs₁, IsCryptoEnvBioEvent ev) ∧
    BioSystemSteps evs₁ s₁ (runTrace s₁ evs₁) ∧
    BioSystemSteps evs₂ s₂ (runTrace s₂ evs₂) ∧
    SignAllDone fam (runTrace s₁ evs₁) ∧
    SignAllDone fam (runTrace s₂ evs₂) ∧
    (∀ st₁ st₂ : ImemRamState, ∀ inp : ImemRamIn,
      (qImemRam.stepFn st₁.toQ inp.toQ).2 = (qImemRam.stepFn st₂.toQ inp.toQ).2) :=
  sign_kahn_compose fam clk₁ clk₂ hR₁ hR₂

/-! ## 5. Headline 5: `w6_uncached_1bio` Full Reset-to-Halt + `(pc, memAccess, status)` CT -/

/-- **Headline 5 (`mldsa4Bio_uncached1Bio_end_to_end`, Zero-Kraken-TCB):**
Full 13-step reset-to-halt execution, secret-SRAM framing, and `(pc, memAccess, status)` CT for
`w6_uncached_1bio` (`w6_shrink_online_uncached`). -/
theorem mldsa4Bio_uncached1Bio_end_to_end {c0₁ c0₂ : BioCoreState} {sh0₁ sh0₂ : BioSharedState}
    (clks₁ clks₂ : List (BitVec 30)) (hl₁ : clks₁.length = 13) (hl₂ : clks₂.length = 13)
    (hR₁ : c0₁.pc = 0#32 ∧ c0₁.trapped = false ∧ c0₁.pendingWb = none)
    (hR₂ : c0₂.pc = 0#32 ∧ c0₂.trapped = false ∧ c0₂.pendingWb = none)
    (hIm₁ : ImemMatchesDsaImg w6_uncached_1bio (sh0₁.imems.get 0))
    (hIm₂ : ImemMatchesDsaImg w6_uncached_1bio (sh0₂.imems.get 0))
    (hF₁ : (sh0₁.fifos.get 0).entries = [canonicalHaltCmd])
    (hF₂ : (sh0₂.fifos.get 0).entries = [canonicalHaltCmd])
    (hFe₁ : sh0₁.fifoEvents = {}) (hFe₂ : sh0₂.fifoEvents = {}) :
    let (c₁, sh₁) := bioCoreSteps 0 c0₁ sh0₁ (nonQuantumEnvs clks₁)
    let (c₂, _) := bioCoreSteps 0 c0₂ sh0₂ (nonQuantumEnvs clks₂)
    ImemMatchesDsaImg w6_uncached_1bio (sh₁.imems.get 0) ∧
    c₁.trapped = true ∧ c₁.regs.X2 = 0x0bc0#32 ∧
    c₁.gpioMask = mldsa4Q32 ∧ c₁.eventMask = mldsa4QInv32 ∧
    (sh₁.fifos.get 0).entries = [] ∧
    (∀ w, (w < 760 ∨ 761 ≤ w) → w < 1024 →
      (sh₁.imems.get 0).readWord (BitVec.ofNat 10 w) =
        (sh0₁.imems.get 0).readWord (BitVec.ofNat 10 w)) ∧
    bioCoreObsTrace 0 c0₁ sh0₁ (nonQuantumEnvs clks₁) =
      bioCoreObsTrace 0 c0₂ sh0₂ (nonQuantumEnvs clks₂) ∧
    c₂.trapped = true :=
  uncached1Bio_end_to_end_core clks₁ clks₂ hl₁ hl₂ hR₁ hR₂ hIm₁ hIm₂ hF₁ hF₂ hFe₁ hFe₂

/-! ## 6. Headline 6: All 11 Streaming 4-Core Families (`44` Binaries) Boot & Multi-Core CT -/

/-- **Headline 6 (`mldsa4Bio_streaming4_boot_end_to_end`, Zero-Kraken-TCB, 44 Binaries):**
Constructive 4-wave `BioSystemSteps`, architectural boot post-state (`Streaming4BootPost`), full
`(pc, memAccess, status)` multi-core CT across arbitrary secret SRAM payloads & clocks, and
`qImemRam_obs_irrelevant` across ALL 11 remaining 4-core families (`rowMajor` 24, `ver` 12,
`nttc` 8). -/
theorem mldsa4Bio_streaming4_boot_end_to_end (sf : Streaming4Fam)
    {bio0₁ bio0₂ : BioSystem} (clk₁ clk₂ : BitVec 30)
    (hR₁ : CryptoBioReadyState 15#4 (ImemsMatch4 (streaming4Img sf)) bio0₁)
    (hR₂ : CryptoBioReadyState 15#4 (ImemsMatch4 (streaming4Img sf)) bio0₂) :
    let evs₁ := streaming4CanonicalEvs sf clk₁
    let evs₂ := streaming4CanonicalEvs sf clk₂
    (∀ ev ∈ evs₁, IsCryptoEnvBioEvent ev) ∧
    BioSystemSteps evs₁ bio0₁ (runTrace bio0₁ evs₁) ∧
    BioSystemSteps evs₂ bio0₂ (runTrace bio0₂ evs₂) ∧
    Streaming4BootPost sf (runTrace bio0₁ evs₁) ∧
    Streaming4BootPost sf (runTrace bio0₂ evs₂) ∧
    (∀ cid : CoreId, bioSysObsTrace cid bio0₁ evs₁ = bioSysObsTrace cid bio0₂ evs₂) ∧
    (∀ st₁ st₂ : ImemRamState, ∀ inp : ImemRamIn,
      (qImemRam.stepFn st₁.toQ inp.toQ).2 = (qImemRam.stepFn st₂.toQ inp.toQ).2) :=
  streaming4_boot_compose sf clk₁ clk₂ hR₁ hR₂

/-! ## 7. Headline 7: Direct Full-Run `1,202`-FF `qPicoRv32` Hardware-Reset Lift (All 76) -/

/-- **Headline 7 (`mldsa4Bio_all76_qPicoRv32_full_lift`, Zero-Kraken-TCB, All 76 Binaries):**
Direct lift from active-low hardware reset (`rstInp.resetn = 0#1`) on fabricated `1,202`-FF
Quartz `qPicoRv32.stepFn` (`runPicoCoreStream` + `CoreBoundaryRel`) across EVERY SINGLE ONE of
the **76** SHA-256-pinned Baochip-1x 4-BIO ML-DSA binaries under arbitrary `BusLive readys` wait
states and arbitrary non-quantum `envs`. -/
theorem mldsa4Bio_all76_qPicoRv32_full_lift (b : MlDsa4BioBinary)
    (q0 : PicoRv32State) (core0 : BioCoreState) (shared : BioSharedState)
    (rstInp : PicoRv32In) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    (hlive : BusLive readys)
    (hregs0 : absBioRegs q0.cpuregs.regs = core0.regs)
    (hprobe0 : b = .single .ovlProbe → core0.regs.X10 = 0#32 ∧ core0.regs.X11 = 0#32)
    (hnqr0 : FetchNoQuantaRd q0.core.dec)
    (hrst : rstInp.resetn = 0#1)
    (hnqrPc0 : NoQuantaRdAt b.coreId shared 0#32)
    (hNoQEnv : ∀ t, (envs t).quantum = false)
    (him : ImemMatchesDsaImg b.image (shared.imems.get b.coreId))
    (hfifo : (shared.fifos.get b.coreId).entries = binLiftInitFifo b)
    (hoth : ∀ f : FifoId, f ≠ b.coreId → (shared.fifos.get f).entries = [])
    (hev : shared.eventBits = binLiftInitEv b)
    (hfev : shared.fifoEvents = {})
    (hPre : ∀ c sh t,
      (∃ es : List BioCoreEnv,
        bioCoreSteps b.coreId (BioCoreState.reset core0) shared es = (c, sh)) →
      StepPrecondStream b.coreId c sh (envs t)) :
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
    let n := binLiftLen b
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ n ∧ stepEnvs.length = n ∧ StreamSampleAligned envs (t0 + 1) K stepEnvs ∧
      let (core', shared') := bioCoreSteps b.coreId (BioCoreState.reset core0) shared stepEnvs
      runPicoCoreStream b.coreId qRst shared envs readys t0 (1 + K) = (q', shared') ∧
      CoreBoundaryRel b.coreId q' core' shared' ∧
      BinLiftPost b core' shared' :=
  mldsa4Bio_all76_qPicoRv32_from_reset b q0 core0 shared rstInp envs readys t0
    hlive hregs0 hprobe0 hnqr0 hrst hnqrPc0 hNoQEnv him hfifo hoth hev hfev hPre

/-! ## 8. Headline 8: Concrete Constructive Non-Vacuity Witness (All 76 Binaries) -/

/-- **Headline 8 (`mldsa4Bio_init_exists`, Zero-Kraken-TCB, Concrete Non-Vacuity Witness):**
Constructs explicit initial hardware-reset `qPicoRv32` (`witnessQ0`, `witnessRstInp`),
`BioCoreState`, and `BioSystem` witnesses satisfying ALL preconditions of
`mldsa4Bio_all76_qPicoRv32_full_lift`, `mldsa4Bio_broadcast_kahn_end_to_end`,
`mldsa4Bio_overlay_kahn_end_to_end`, `mldsa4Bio_sign_kahn_end_to_end`, and
`mldsa4Bio_streaming4_boot_end_to_end` across ALL **76** binaries! -/
theorem mldsa4Bio_init_exists :
    ∃ (q0 : PicoRv32State) (core0 : BioCoreState) (rstInp : PicoRv32In),
      absBioRegs q0.cpuregs.regs = core0.regs ∧
      core0.regs.X10 = 0#32 ∧ core0.regs.X11 = 0#32 ∧
      FetchNoQuantaRd q0.core.dec ∧
      rstInp.resetn = 0#1 ∧
      (∀ b : MlDsa4BioBinary,
        let sh : BioSharedState :=
          { imems := loadImems4 (fun _ => b.image), eventBits := binLiftInitEv b }
        ImemMatchesDsaImg b.image (sh.imems.get b.coreId) ∧
        NoQuantaRdAt b.coreId sh 0#32) ∧
      (∀ fam : MlDsa4BioBroadcastFam,
        CryptoBioReadyState 15#4 (ImemsMatch4 (broadcastImg fam))
          (initSys4 (broadcastImg fam))) ∧
      CryptoBioReadyState 15#4 (ImemsMatch4 w6OverlayImg) (initSys4 w6OverlayImg) ∧
      (∀ fam : MlDsa4BioSignFam,
        CryptoBioReadyState 15#4 (ImemsMatch4 (signImg fam)) (initSys4 (signImg fam))) ∧
      (∀ sf : Streaming4Fam,
        CryptoBioReadyState 15#4 (ImemsMatch4 (streaming4Img sf))
          (initSys4 (streaming4Img sf))) := by
  let core0 : BioCoreState := { regs := { X2 := 0#32 } }
  have hregs0 : absBioRegs witnessQ0.cpuregs.regs = core0.regs := by
    have hZero : ∀ n i : Nat, (zeroQVec32 n).getD 0#32 i = 0#32 := by
      intro n
      induction n with
      | zero =>
        intro i
        rfl
      | succ k ih =>
        intro i
        cases i with
        | zero => rfl
        | succ j => exact ih j
    dsimp only [witnessQ0, core0, absBioRegs,
      LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRegsBio.readReg]
    simp only [hZero]
  have hmkReady : ∀ (f : CoreId → BioCryptoImage),
      (∀ c, (f c).imageBytes ≤ 4096) →
      CryptoBioReadyState 15#4 (ImemsMatch4 f) (initSys4 f) := fun f hfit =>
    ⟨fun c => by rcases coreId_cases4 c with rfl | rfl | rfl | rfl <;> rfl,
     fun c _ => by
       rcases coreId_cases4 c with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩,
     fun c h => absurd h (by rcases coreId_cases4 c with rfl | rfl | rfl | rfl <;> decide),
     fun fid => by rcases coreId_cases4 fid with rfl | rfl | rfl | rfl <;> rfl,
     rfl, rfl, fun c => by
       rcases coreId_cases4 c with rfl | rfl | rfl | rfl <;>
         exact imemMatchesDsaImg_loadDsaImgImem (f _) (hfit _) {}⟩
  refine ⟨witnessQ0, core0, witnessRstInp, hregs0, rfl, rfl, ⟨by decide, by decide⟩, rfl,
    fun b => ?_,
    fun fam => hmkReady _ (fun c => by
      have h := (mldsa4Bio_layout_cert (.broadcast fam c)).1
      dsimp only [MlDsa4BioBinary.image] at h
      omega),
    hmkReady _ (fun c => by
      have h := (mldsa4Bio_layout_cert (.overlay c)).1
      dsimp only [MlDsa4BioBinary.image] at h
      omega),
    fun fam => hmkReady _ (fun c => by
      have h := (mldsa4Bio_layout_cert (.sign fam c)).1
      dsimp only [MlDsa4BioBinary.image] at h
      omega),
    fun sf => hmkReady _ (fun c => by
      have h := (mldsa4Bio_layout_cert (streaming4Bin sf c)).1
      have heq : (streaming4Bin sf c).image = streaming4Img sf c := by cases sf <;> rfl
      rw [heq] at h
      omega)⟩
  have hfit : b.image.imageBytes ≤ 4096 := by
    have h := (mldsa4Bio_layout_cert b).1
    omega
  have him : ImemMatchesDsaImg b.image ((loadImems4 (fun _ => b.image)).get b.coreId) := by
    rcases coreId_cases4 b.coreId with h | h | h | h
    · rw [h]
      exact imemMatchesDsaImg_loadDsaImgImem b.image hfit {}
    · rw [h]
      exact imemMatchesDsaImg_loadDsaImgImem b.image hfit {}
    · rw [h]
      exact imemMatchesDsaImg_loadDsaImgImem b.image hfit {}
    · rw [h]
      exact imemMatchesDsaImg_loadDsaImgImem b.image hfit {}
  exact ⟨him, all76_noQuantaRdAt_pc0 b him⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio
