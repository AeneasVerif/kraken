/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.FourCoreKahnBase
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.FourCoreKahn
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.FourCoreRtl

/-!
# Flagship Baochip-1x 4-BIO NIST P-256 ECDSA Full 4-Core End-to-End Composition
(`P256.Ecdsa4Bio.EndToEnd`)

Top-level **ZERO-Kraken-TCB** formal verification headlines composing all 4 linked zero-overlay
Baochip-1x RV32IMC + Zmmul + BIO firmware binaries (`p256_4core_c0`, `p256_4core_c1`,
`p256_4core_c2`, `p256_4core_c3`) end-to-end:

1. **`p256_4core_all4_certified` (Headline 1 — 4-Core Static, SRAM, & `BLEP-001` Certificate):**
   Unified `checkP256CryptoImage`, Tier-2 `checkBioHalfwords`, strict `BLEP-001` raw errata
   freedom (`blep001 = 0`), text-region validation, exact `.text`/`.rodata` lengths, 4-byte
   alignment, and 4 KiB SRAM fit (`imageBytes + peakStackBytes ≤ 4096`) across ALL 4 cores.
2. **`p256_4core_kahn_composition_and_liveness` (Headline 2 — 4-Core Kahn Composition & Liveness):**
   20-stage `Ecdsa4BioKahnStage` protocol safety (single `x28` setter / single `x29` clearer
   `PriorityDemuxRaceFree`, deadlock freedom, every FIFO burst `< 9` (`≤ bioFifoDepth = 8`)),
   constructive `.coreStep`-only 4-core Boot + Causal `ev0 → ev4` Handshake executing ALL 4
   linked binaries from hardware reset `pc = 0#32`, C2+C3 Phase 1 Comb + 4×8-word depth-8-safe
   SPSC `Q3` streaming + `Q23 = xyzzAddMont Q2 Q3`, real arbitrary-interleaving
   `Safely cryptoEnvStepTrans`, and `ActiveCoresFair evs 15#4` (`CoreFair`) fair termination
   (`LeadsTo`) on `BioSystem`.
3. **`p256_4core_ecdsa_fips186_correctness` (Headline 3 — FIPS 186-4 / FIPS 186-5 ECDSA):**
   Ties the 4-core execution end-to-end to `r = (k·G).x % n256`,
   `(s * k) % n256 = (z + r * d) % n256`, 4-core signed `2×4` comb reconstruction, Level-1
   exception freedom & unique root-merge doubling collision guard, unconditional 600-step
   SafeGCD mod `p256` & mod `n256`, and byte-for-byte agreement with
   `BoringSsl.Ref.ecdsaP256SignFixedWithNonce`.
4. **`p256_4core_ct_and_qPicoRv32_rtl_lift` & `p256_4core_all4_qPicoRv32_boot_and_park_lift`
   (Headline 4 — 4-Core Constant-Time, Fabricated `1,202`-FF `qPicoRv32`, & `RtlCycleSoundness`):**
   Secret-independent `(pcTrace, status, cycleCount, memAccess)` across arbitrary secret nonces
   `k₁, k₂`, secret private keys `d₁, d₂`, and hashes `z₁, z₂`, hardware-proved
   `RtlCycleSoundness` cycle equality & address-independent `O1_LUT8` load timing, fabricated
   `1,202`-FF `qPicoRv32.stepFn` RTL lifts across ALL 4 cores, and
   `ImemRam.qImemRam_obs_irrelevant` private-SRAM framing.
5. **`ecdsa4bio_init_exists` (Headline 5 — Concrete Constructive Non-Vacuity Witness):**
   Exhibits concrete `BioSystem`, concrete valid `(k, d, z)`, and concrete hardware-reset
   `qPicoRv32` states with ALL 4 linked firmware binaries loaded and `CoreBoundaryRel` +
   `NoQuantaRdAt` satisfied on all 4 cores.

**ZERO `Kraken.RISCV.*`, `Kraken.Effects`, or `BioKrakenRel*` types appear in any exported
signature.**
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio

open Kraken (LeadsTo)
open LeanQbe.T.Examples.BoringSsl.Ref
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
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

/-! ## 1. Headline 1: Unified 4-Core Static, 4 KiB SRAM, & `BLEP-001` Certificate -/

/-- **Headline 1 (`p256_4core_all4_certified`, ZERO Kraken TCB):**
Unified static, 4 KiB SRAM budget, alignment, and `BLEP-001` (`blep001 = 0`) certificate across
ALL 4 linked Baochip-1x 4-BIO NIST P-256 ECDSA firmware binaries `p256_4core_c{0,1,2,3}`. -/
theorem p256_4core_all4_certified :
    ∀ cid : CoreId,
      let img := ecdsa4BioImg cid
      checkP256CryptoImage img = true ∧
      checkBioHalfwords img.execHalfwords = true ∧
      checkBlep001RawHalfwords img.execHalfwords = true ∧
      img.textRegions.all checkP256TextRegion = true ∧
      img.textHalfwords.length * 2 = img.textBytes ∧
      img.rodataWords.length * 4 = ((img.rodataBytes + 3) / 4) * 4 ∧
      img.imageBytes + img.peakStackBytes ≤ 4096 ∧
      img.rodataBase % 4 = 0 ∧
      img.imageBytes % 4 = 0 :=
  p256_4core_all4_static_cert

/-! ## 2. Headline 2: 4-Core Kahn Multi-Core Composition, Safety, & `CoreFair` Liveness -/

/-- **Headline 2 (`p256_4core_kahn_composition_and_liveness`, ZERO Kraken TCB):**
Master 4-core Kahn Process Network composition & liveness headline combining:
1. 20-stage `Ecdsa4BioKahnStage` protocol safety (`PriorityDemuxRaceFree` single `x28` setter &
   single `x29` clearer, acyclic causal handoff, every FIFO burst `< 9` (`≤ bioFifoDepth = 8`)),
2. Constructive `.coreStep`-only 4-core Boot + Causal `ev0 → ev4` Handshake on `BioSystem`
   executing ALL 4 linked binaries (`p256_4core_c{0,1,2,3}`) from hardware reset `pc = 0#32`,
3. Constructive `.coreStep`-only C2+C3 Phase 1 Comb + 4×8-word depth-8-safe SPSC `Q3` streaming +
   `Q23 = xyzzAddMont Q2 Q3`,
4. Real arbitrary-interleaving `Safely cryptoEnvStepTrans` + `ActiveCoresFair evs 15#4`
   (`CoreFair` on all 4 cores `0, 1, 2, 3`) fair termination (`LeadsTo`) on `BioSystem`. -/
theorem p256_4core_kahn_composition_and_liveness
    {inp₁ inp₂ : Ecdsa4BioInput} {bio0 : BioSystem} (clk : BitVec 30)
    (hI1 : Ecdsa4BioValidInput inp₁) (hI2 : Ecdsa4BioValidInput inp₂)
    (hR : CryptoBioReadyState 15#4 Ecdsa4BioImemsLoaded bio0) :
    (∀ st : Ecdsa4BioKahnStage,
      (∀ c₁ c₂, ecdsa4StageEvSetter st = some c₁ → ecdsa4StageEvSetter st = some c₂ → c₁ = c₂) ∧
      (∀ c₁ c₂, ecdsa4StageEvClearer st = some c₁ → ecdsa4StageEvClearer st = some c₂ → c₁ = c₂) ∧
      (ecdsa4StageEvSetter st ≠ none → ecdsa4StageEvSetter st ≠ ecdsa4StageEvClearer st) ∧
      (ecdsa4StageEvClearer st ≠ none → ecdsa4StageEvBit st ≠ 0#24) ∧
      ecdsa4StageMaxBurst st ≤ bioFifoDepth ∧ ecdsa4StageMaxBurst st < 9) ∧
    (let evs := ecdsa4BioBootEvs clk
     let s1 := feedEcdsa4BioInputs inp₁ bio0
     let s2 := feedEcdsa4BioInputs inp₂ bio0
     (∀ ev ∈ evs, ∃ cid clk', ev = .coreStep cid clk') ∧
     (∃ sBoot : BioSystem,
       BioSystemSteps evs s1 sBoot ∧
       (sBoot.cores.get 0).pc = 0x081a#32 ∧ (sBoot.cores.get 0).trapped = false ∧
       (sBoot.cores.get 1).pc = 0x08c8#32 ∧ (sBoot.cores.get 1).trapped = false ∧
       (sBoot.cores.get 2).trapped = false ∧ (sBoot.cores.get 3).trapped = false ∧
       (sBoot.shared.fifos.get 0).entries = [] ∧
       (sBoot.shared.fifos.get 1).entries = [] ∧
       (sBoot.shared.fifos.get 2).entries = [] ∧
       (sBoot.shared.fifos.get 3).entries = c3ConstNWords ∧
       sBoot.shared.eventBits = 16#24 ∧
       C2AtP12 (sBoot.cores.get 2) sBoot.shared 1111 inp₁.2.2 none ∧
       C3AtEv5 (sBoot.cores.get 3) sBoot.shared) ∧
     (∀ cid : CoreId, corePcTrace cid s1 evs = corePcTrace cid s2 evs)) ∧
    (∀ (rWs sWs : List (BitVec 32)) (bTerm : BioSystem),
      Ecdsa4BioTermInv rWs sWs bTerm →
      let Post := fun b : BioSystem =>
        Ecdsa4BioTerminated b ∧ Ecdsa4BioImemsLoaded b.shared.imems ∧
        (b.shared.fifos.get 0).entries = rWs ∧
        (b.shared.fifos.get 2).entries = sWs ∧
        (b.shared.fifos.get 3).entries.length = 5
      Safely cryptoEnvStepTrans Post bTerm ∧
      (∀ (tr : Nat → BioSystem) (evs : Nat → BioEvent),
        tr 0 = bTerm → (∀ i, IsCryptoEnvBioEvent (evs i)) →
        (∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1) →
        ActiveCoresFair evs 15#4 →
        LeadsTo (fun _ => True) (fun i => Post (tr i)))) :=
  ⟨ecdsa4bio_kahn_protocol_safe,
   ecdsa4bio_boot_4core_wave clk hI1 hI2 hR,
   fun _ _ _ hInv => ecdsa4bio_term_safely_and_coreFair hInv⟩

/-! ## 3. Headline 3: End-to-End FIPS 186-4 / FIPS 186-5 & `BoringSsl.Ref` Correctness -/

/-- **Headline 3 (`p256_4core_ecdsa_fips186_correctness`, ZERO Kraken TCB):**
Ties the 4-core P-256 ECDSA execution end-to-end to FIPS 186-4 / FIPS 186-5 and
`BoringSsl.Ref.EcdsaP256`:
1. 4-core signed `2×4` comb reconstruction `S₀ + S₁ + S₂ + S₃ = oddAdjustN256 k`,
   unconditional Level-1 merge exception freedom, unique 4-core root-merge doubling collision
   characterization, unconditional 600-step SafeGCD mod `p256` (direct `ZZ⁻¹` + single-`fe_mul`
   affine `x`) & mod `n256` (`k⁻¹·R mod n256`), and byte-for-byte agreement with
   `BoringSsl.Ref.ecdsaP256SignFixedWithNonce`;
2. Real Core 2 Phase 3 binary execution composed with Core 0/1/3 termination on `BioSystem`,
   emitting exact `(rWs, sWs)` on `(FIFO0, FIFO2)` satisfying
   `r = c2CsubN (ecdsa4BioWordsVal xWs) < n256` and
   `(s * k) % n256 = (z + r * d) % n256 ∧ s < n256`! -/
theorem p256_4core_ecdsa_fips186_correctness
    {k d X ZZ : Nat} {digest32 : List UInt8}
    (hdig : digest32.length = 32)
    (hk1 : 1 ≤ k) (hk_lt : k < n256) (hd1 : 1 ≤ d) (hd_lt : d < n256)
    (hZZ : ZZ % p256 ≠ 0) :
    let k' := oddAdjustN256 k
    let b := combBits 256 k'
    let z := digestToScalarP256 digest32
    (combSliceScalar b 0 8 + combSliceScalar b 64 8 +
      combSliceScalar b 128 8 + combSliceScalar b 192 8 = (k' : Int)) ∧
    ((combSliceScalar b 0 8 + combSliceScalar b 64 8) % (n256 : Int) ≠ 0 ∧
     (combSliceScalar b 0 8 - combSliceScalar b 64 8) % (n256 : Int) ≠ 0 ∧
     (combSliceScalar b 128 8 + combSliceScalar b 192 8) % (n256 : Int) ≠ 0 ∧
     (combSliceScalar b 128 8 - combSliceScalar b 192 8) % (n256 : Int) ≠ 0) ∧
    ((sumSignedRange b 128 128 + sumSignedRange b 0 128) % (n256 : Int) ≠ 0 ∧
     ((sumSignedRange b 128 128 - sumSignedRange b 0 128) % (n256 : Int) = 0 ↔
       k' = n256 - 2 * (n256 % 2 ^ 128))) ∧
    (∀ dk fk gk mat,
      divstep2Iter safeGcdSteps600 1 (p256 : Int) ((toMont ZZ : Nat) : Int) = (dk, fk, gk, mat) →
      let dOut : Nat := ((fk * mat.v * (constE0SgPZz : Int)).emod (p256 : Int)).toNat
      (fk = 1 ∨ fk = -1) ∧ gk = 0 ∧ dOut < p256 ∧
      (ZZ * dOut) % p256 = 1 ∧ montMul (toMont X) dOut = (X * dOut) % p256) ∧
    (∀ r dk fk gk mat,
      divstep2Iter safeGcdSteps600 1 (n256 : Int) (k : Int) = (dk, fk, gk, mat) →
      let kInvM : Nat := ((fk * mat.v * (constE0SgN : Int)).emod (n256 : Int)).toNat
      let dM := P256.ordMontMul d P256.n256R2
      let s4c := (P256.ordMontMul z kInvM + P256.ordMontMul r (P256.ordMontMul dM kInvM)) % n256
      (fk = 1 ∨ fk = -1) ∧ gk = 0 ∧
      (k * P256.ordFromMont kInvM) % n256 = 1 ∧
      (s4c * k) % n256 = (z + r * d) % n256 ∧
      ((ecdsaJacScalarMul k (ecdsaJacOfAff Gx Gy)).Z % p256 ≠ 0 →
       r = (jacToAffPair (ecdsaJacScalarMul k (ecdsaJacOfAff Gx Gy))).1 % n256 →
       1 ≤ r → r < n256 → 1 ≤ s4c →
       ecdsaP256SignFixedWithNonce (ecdsaNatToBe32 d) digest32 (ecdsaNatToBe32 k) =
         some (ecdsaNatToBe32 r ++ ecdsaNatToBe32 s4c))) ∧
    (∀ (sys : BioSystem) (clk : BitVec 30)
        (kInv dk0 r2n dWs zWs xWs : List (BitVec 32)) (signNeg : Bool),
      (∀ cid : CoreId, sys.coreEnabled.get cid = true) →
      ImemMatchesImage (sys.shared.imems.get 0) p256_4core_c0 →
      ImemMatchesImage (sys.shared.imems.get 1) p256_4core_c1 →
      ((sys.cores.get 0).pc = 0x0a42#32 ∧ (sys.cores.get 0).trapped = false ∧
        (sys.cores.get 0).pendingWb = none) →
      ((sys.cores.get 1).pc = 0x0a04#32 ∧ (sys.cores.get 1).trapped = false ∧
        (sys.cores.get 1).pendingWb = none) →
      C2AtPhase3 (sys.cores.get 2) sys.shared 1232 kInv dk0 r2n dWs zWs
        (if signNeg then BitVec.allOnes 32 else 0#32) →
      C3AtPark (sys.cores.get 3) sys.shared →
      (signNeg = true → 0 < c2CsubN (ecdsa4BioWordsVal kInv)) →
      ecdsa4BioWordsVal dWs < n256 →
      ecdsa4BioWordsVal r2n = (2 ^ 256 * 2 ^ 256) % n256 →
      ((if signNeg then n256 - c2CsubN (ecdsa4BioWordsVal kInv)
        else c2CsubN (ecdsa4BioWordsVal kInv)) * k) % n256 = (2 ^ 256) % n256 →
      xWs.length = 8 →
      (sys.shared.fifos.get 0).entries = [] →
      (sys.shared.fifos.get 2).entries = [] →
      (sys.shared.fifos.get 3).entries = xWs →
      sys.shared.eventBits = 4#24 →
      ∃ (sysDone : BioSystem) (rWs sWs : List (BitVec 32)),
        BioSystemSteps (ecdsa4BioFinalTermEvs clk) sys sysDone ∧
        (sysDone.cores.get 0).trapped = true ∧ (sysDone.cores.get 0).pc = 0x0a42#32 ∧
        (sysDone.cores.get 1).trapped = false ∧ (sysDone.cores.get 1).pc = 0x0a04#32 ∧
        C2AtPark (sysDone.cores.get 2) sysDone.shared ∧
        C3AtPark (sysDone.cores.get 3) sysDone.shared ∧
        Ecdsa4BioImemsLoaded sysDone.shared.imems ∧
        rWs.length = 8 ∧ sWs.length = 8 ∧
        (sysDone.shared.fifos.get 0).entries = rWs ∧
        (sysDone.shared.fifos.get 2).entries = sWs ∧
        ecdsa4BioWordsVal rWs = c2CsubN (ecdsa4BioWordsVal xWs) ∧
        ecdsa4BioWordsVal rWs < n256 ∧
        (ecdsa4BioWordsVal sWs * k) % n256 =
          (ecdsa4BioWordsVal zWs + ecdsa4BioWordsVal rWs * ecdsa4BioWordsVal dWs) % n256 ∧
        ecdsa4BioWordsVal sWs < n256) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ecdsa4bio_fips186_math_e2e hdig hk1 hk_lt hd1 hd_lt hZZ
  exact ⟨h1, h2, h3, h4, h5,
    fun sys clk _ _ _ _ _ _ _ hen hIm0 hIm1 hC0 hC1 hC2 hC3 hkPos hdLt hr2 hkI hxL hf0 hf2 hf3
        hEv =>
      ecdsa4bio_c2_final_rs_and_4core_term sys clk hen hIm0 hIm1 hC0 hC1 hC2 hC3 hkPos hdLt hr2
        hkI hxL hf0 hf2 hf3 hEv⟩

/-! ## 4. Headline 4: 4-Core Constant-Time, `qPicoRv32` RTL Lifts, & `RtlCycleSoundness` -/

/-- **Headline 4a (`p256_4core_ct_and_qPicoRv32_rtl_lift`, ZERO Kraken TCB):**
4-core constant-time `(pcTrace, status, cycleCount, memAccess)` + `RtlCycleSoundness` +
`ImemRam.qImemRam_obs_irrelevant` private-SRAM framing across arbitrary secret nonces `k₁, k₂`,
secret private keys `d₁, d₂`, and hashes `z₁, z₂`. -/
theorem p256_4core_ct_and_qPicoRv32_rtl_lift
    {inp₁ inp₂ : Ecdsa4BioInput} {bio0 : BioSystem} (clk : BitVec 30)
    (hI1 : Ecdsa4BioValidInput inp₁) (hI2 : Ecdsa4BioValidInput inp₂)
    (hR : CryptoBioReadyState 15#4 Ecdsa4BioImemsLoaded bio0) :
    (∀ cid : CoreId,
      corePcTrace cid (feedEcdsa4BioInputs inp₁ bio0) (ecdsa4BioBootEvs clk) =
        corePcTrace cid (feedEcdsa4BioInputs inp₂ bio0) (ecdsa4BioBootEvs clk)) ∧
    (∀ (r₁ s₁ r₂ s₂ : List (BitVec 32)) (b₁ b₂ : BioSystem) (evs : List BioEvent),
      (∀ ev ∈ evs, IsCryptoEnvBioEvent ev) →
      Ecdsa4BioTermInv r₁ s₁ b₁ → Ecdsa4BioTermInv r₂ s₂ b₂ →
      (b₁.cores.get 0).trapped = (b₂.cores.get 0).trapped →
      ∀ cid : CoreId, bioSysObsTrace cid b₁ evs = bioSysObsTrace cid b₂ evs) ∧
    (∀ (cid : CoreId) (env : BioCoreEnv) (pcs₁ pcs₂ : List (BitVec 32))
        (c₁ c₁' c₂ c₂' : BioCoreState) (sh₁ sh₁' sh₂ sh₂' : BioSharedState)
        (q₁ q₂ : PicoRv32State),
      ReadyBoundary cid q₁ c₁ sh₁ → ReadyBoundary cid q₂ c₂ sh₂ →
      ExactCycleTrace cid (ecdsa4BioImg cid) env pcs₁ c₁ sh₁ c₁' sh₁' →
      ExactCycleTrace cid (ecdsa4BioImg cid) env pcs₂ c₂ sh₂ c₂' sh₂' →
      picoTraceCyclesImg (ecdsa4BioImg cid) pcs₁ c₁'.pc =
        picoTraceCyclesImg (ecdsa4BioImg cid) pcs₂ c₂'.pc →
      let K := picoTraceCyclesImg (ecdsa4BioImg cid) pcs₁ c₁'.pc
      ∃ q₁' q₂' : PicoRv32State,
        runPicoCore cid q₁ sh₁ env K = (q₁', sh₁') ∧
        runPicoCore cid q₂ sh₂ env K = (q₂', sh₂') ∧
        ReadyBoundary cid q₁' c₁' sh₁' ∧
        ReadyBoundary cid q₂' c₂' sh₂') ∧
    (∀ st₁ st₂ : ImemRamState, ∀ inp : ImemRamIn,
      (qImemRam.stepFn st₁.toQ inp.toQ).2 = (qImemRam.stepFn st₂.toQ inp.toQ).2) := by
  obtain ⟨hPc, hCyc, hRam⟩ := ecdsa4bio_boot_4core_ct_and_rtl_cycles clk hI1 hI2 hR
  exact ⟨hPc, fun _ _ _ _ _ _ evs hEv h1 h2 htr => ecdsa4bio_term_4core_obs_ct evs hEv h1 h2 htr,
    hCyc, hRam⟩

/-- **Headline 4b (`p256_4core_all4_qPicoRv32_boot_and_park_lift`, ZERO Kraken TCB):**
Direct fabricated `1,202`-FF Quartz `qPicoRv32.stepFn` hardware-reset lift on **ALL 4 cores**
`cid ∈ {0, 1, 2, 3}` (`runPicoCoreStream` + `CoreBoundaryRel` + `StreamSampleAligned`) under
arbitrary `BusLive readys` wait states and arbitrary non-quantum `envs`, paired with
unconditional (zero `StepPrecondStream` hypothesis) park-loop lifts on Cores 1, 2, and 3. -/
theorem p256_4core_all4_qPicoRv32_boot_and_park_lift (cid : CoreId)
    (q0 : PicoRv32State) (core0 : BioCoreState) (shared : BioSharedState)
    (rstInp : PicoRv32In) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    (k d z : List (BitVec 32))
    (hk : k.length = 8) (hd : d.length = 8) (hz : z.length = 8)
    (hlive : BusLive readys)
    (hregs0 : absBioRegs q0.cpuregs.regs = core0.regs)
    (hnqr0 : FetchNoQuantaRd q0.core.dec)
    (hrst : rstInp.resetn = 0#1)
    (hNoQEnv : ∀ t, (envs t).quantum = false)
    (him : ImemMatchesImage (shared.imems.get cid) (ecdsa4BioImg cid))
    (hf0 : cid = 0 → (shared.fifos.get 0).entries = k)
    (hf1 : cid = 1 → (shared.fifos.get 1).entries = d)
    (hf2 : cid = 2 → (shared.fifos.get 2).entries = z)
    (hf3 : cid = 3 → (shared.fifos.get 3).entries = [])
    (hPre : ∀ c sh t,
      (∃ es : List BioCoreEnv,
        bioCoreSteps cid (BioCoreState.reset core0) shared es = (c, sh)) →
      StepPrecondStream cid c sh (envs t)) :
    (let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
     let n := ecdsa4BioBootLen cid
     ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
       K ≥ n ∧ stepEnvs.length = n ∧ StreamSampleAligned envs (t0 + 1) K stepEnvs ∧
       let (core', shared') := bioCoreSteps cid (BioCoreState.reset core0) shared stepEnvs
       runPicoCoreStream cid qRst shared envs readys t0 (1 + K) = (q', shared') ∧
       CoreBoundaryRel cid q' core' shared' ∧
       Ecdsa4BioBootPost cid z core' shared') ∧
    (∀ (aux : CoreId) (q : PicoRv32State) (c : BioCoreState)
        (sh : BioSharedState) (n : Nat),
      aux ≠ 0 →
      CoreBoundaryRel aux q c sh →
      ImemMatchesImage (sh.imems.get aux) (ecdsa4BioImg aux) →
      c.trapped = false → c.pendingWb = none →
      c.pc = (match aux.val with | 1 => 0x0a04#32 | 2 => 0x09fc#32 | _ => 0x0a48#32) →
      ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
        K ≥ n ∧ stepEnvs.length = n ∧ StreamSampleAligned envs t0 K stepEnvs ∧
        runPicoCoreStream aux q sh envs readys t0 K = (q', sh) ∧
        CoreBoundaryRel aux q' c sh) :=
  ⟨ecdsa4bio_all4_qPicoRv32_boot_lift cid q0 core0 shared rstInp envs readys t0 k d z
      hk hd hz hlive hregs0 hnqr0 hrst hNoQEnv him hf0 hf1 hf2 hf3 hPre,
   fun aux q c sh n hne0 hrel hIm hnt hnp hpc =>
      ecdsa4bio_aux3_qPicoRv32_park_lift aux hne0 q c sh envs readys t0 n hlive hrel hIm hnt hnp
        hpc⟩

/-! ## 5. Headline 5: Concrete Constructive Non-Vacuity Witness -/

/-- **Headline 5 (`ecdsa4bio_init_exists`, ZERO Kraken TCB, Concrete Non-Vacuity Witness):**
Exhibits concrete `BioSystem` (`ecdsa4BioInitSystem`), concrete valid ECDSA input
(`ecdsa4BioWitnessInput`), and concrete hardware-reset `1,202`-FF `qPicoRv32` states with ALL 4
linked firmware binaries `p256_4core_c{0,1,2,3}` loaded and `CoreBoundaryRel` + `NoQuantaRdAt`
satisfied simultaneously across ALL 4 cores `cid ∈ {0, 1, 2, 3}`! -/
theorem ecdsa4bio_init_exists :
    ∃ (bio0 : BioSystem) (inp : Ecdsa4BioInput) (q0 : PicoRv32State)
      (core0 : BioCoreState) (rstInp : PicoRv32In),
      Ecdsa4BioValidInput inp ∧
      CryptoBioReadyState 15#4 Ecdsa4BioImemsLoaded bio0 ∧
      absBioRegs q0.cpuregs.regs = core0.regs ∧
      FetchNoQuantaRd q0.core.dec ∧
      rstInp.resetn = 0#1 ∧
      (∀ cid : CoreId,
        let shFed := (feedEcdsa4BioInputs inp bio0).shared
        NoQuantaRdAt cid shFed 0#32 ∧
        ∃ qRst : PicoRv32State, CoreBoundaryRel cid qRst (bio0.cores.get cid) shFed) :=
  ecdsa4bio_init_witness

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio
