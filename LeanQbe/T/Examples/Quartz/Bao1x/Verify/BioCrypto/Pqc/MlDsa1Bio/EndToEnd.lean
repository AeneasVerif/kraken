/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa1Bio.MultiCoreCompose

/-!
# Baochip-1x 1-BIO ML-DSA End-to-End Formal Verification (`BioCrypto.Pqc.MlDsa1Bio.EndToEnd`)

Top-level zero-Kraken-TCB formal verification theorems covering ALL **12** Baochip-1x single-BIO /
Batch-4 / BIO-only ML-DSA (FIPS 204) binaries:
- `w6_dz_1bio_c{0..3}` (4 binaries, `c : Fin 4`, private FIFO `x16+c`, `initSp = 0x0360`)
- `resident_1bio_v6_c{0..3}` (4 binaries, `c : Fin 4`, private FIFO `x16+c`, `initSp = 0x0bc8`,
  pins `x26 = mldsaQ32`, `x27 = mldsaQInv32`)
- `mldsa_w7_bio_only`: `w7_k0` (Core 0, FIFO `x16`), `w7_k1` (Core 1, FIFO `x17`), `w6_p0`
  (Core 2, FIFO `x18`, sets `ev2`, awaits `ev28` FIFO2-empty), `w6_p1` (Core 3, awaits/clears `ev2`,
  drains FIFO `x18`)

All exported top-level theorems are stated strictly over pure `BioIsa` (`bioCoreSteps`,
`BioSystemSteps`, `mldsaCoreObsTrace`, `CoreFair`), fabricated `1,202`-FF Quartz `qPicoRv32`
(`runPicoCoreStream`, `CoreBoundaryRel`), and pure ML-DSA arithmetic — with **ZERO Kraken TCB
types** in any exported theorem signature and constructive non-vacuity witnesses for all 12
binaries.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa1Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlDsa

@[expose] public section

/-! ## 1. Static Binary Certificates, Templates, & All 4 FIFO Command Codecs -/

/-- **All-12 Static & Protocol Certificate (`mldsa1Bio_all12_static_and_protocol_cert`):**
Bundles static BIO image certificates for all 12 ML-DSA 1-BIO binaries, full binary template
parameterization for `resident_1bio_v6_c{0..3}`, exact round-trip soundness of all 4 FIFO command
codecs, and ML-DSA field/event mask constants. -/
theorem mldsa1Bio_all12_static_and_protocol_cert :
    (∀ b : MlDsa1BioBinary,
      checkPqcCryptoImage b.image = true ∧ b.image.imageBytes ≤ b.initSp.toNat) ∧
    (∀ c : Fin 4,
      (resident1BioV6Img c).rodataWords = resident_1bio_v6_c0.rodataWords ∧
      (resident1BioV6Img c).rodataBase = resident_1bio_v6_c0.rodataBase) ∧
    (∀ cmd : Dz1BioCmd,
      (∀ op b n, cmd = .evalDz op b n → op ≠ 0#8 ∧ op ≠ 1#8 ∧ op ≠ 255#8) →
      decodeDz1BioCmd (encodeDz1BioCmd cmd) = cmd) ∧
    (∀ cmd : Resident1BioCmd,
      (∀ op a, cmd = .noop op a →
        op ≠ 0#8 ∧ op ≠ 2#8 ∧ op ≠ 3#8 ∧ op ≠ 4#8 ∧ op ≠ 5#8 ∧ op ≠ 6#8 ∧ op ≠ 7#8 ∧ op ≠ 255#8) →
      decodeResident1BioCmd (encodeResident1BioCmd cmd) = cmd) ∧
    (∀ cmd : BioOnlyKeccakCmd,
      (∀ op i o f, cmd = .sponge op i o f → op ≠ 5#3 ∧ op ≠ 7#3) →
      decodeBioOnlyKeccakCmd (encodeBioOnlyKeccakCmd cmd) = cmd) ∧
    (∀ cmd : BioOnlyPolyCmd,
      (∀ op a, cmd = .halt op a → 9 ≤ op.toNat) →
      decodeBioOnlyPolyCmd (encodeBioOnlyPolyCmd cmd) = cmd) ∧
    mldsaQ32.toNat = Math.mldsaQ ∧
    mldsaQ32 * mldsaQInv32 = 1#32 ∧
    eventBitMask32 bioOnlySyncEvBit = 4#32 ∧
    batch4FifoEmptyMask32 2 = 0x10000000#32 :=
  ⟨all_mldsa_1bio_static_cert,
   fun c => ⟨(resident_1bio_v6_matches_template c).2.2.1,
             by rcases fin4_cases_mldsa c with rfl | rfl | rfl | rfl <;> rfl⟩,
   decode_encode_dz1BioCmd,
   decode_encode_resident1BioCmd,
   decode_encode_bioOnlyKeccakCmd,
   decode_encode_bioOnlyPolyCmd,
   mldsaQ32_eq_math,
   mldsaQInv32_mul_q,
   bioOnlySyncEvMask_eq,
   bioOnlyFifo2EmptyMask_eq⟩

/-! ## 2. Private Boot-Sp & Text-Bound Helpers for All 12 Binaries -/

private theorem w6Dz_txtLe (c : Fin 4) :
    4 * (bioImageTextWords (w6Dz1BioImg c)).length ≤ 0x0360 := by
  have h1 := bioImageTextWords_length_le (w6Dz1BioImg c)
  have h2 : regionsHwCount (w6Dz1BioImg c).textRegions ≤ 430 := by
    rcases fin4_cases_mldsa c with rfl | rfl | rfl | rfl <;> decide
  omega

private theorem resident_txtLe (c : Fin 4) :
    4 * (bioImageTextWords (resident1BioV6Img c)).length ≤ 0x0bc8 := by
  have h1 := bioImageTextWords_length_le (resident1BioV6Img c)
  have h2 : regionsHwCount (resident1BioV6Img c).textRegions ≤ 1500 := by
    rcases fin4_cases_mldsa c with rfl | rfl | rfl | rfl <;> decide
  omega

private theorem w7K0_txtLe : 4 * (bioImageTextWords w7_k0).length ≤ 0x0b30 := by
  have h1 := bioImageTextWords_length_le w7_k0
  have h2 : regionsHwCount w7_k0.textRegions ≤ 1430 := by decide
  omega

private theorem w7K1_txtLe : 4 * (bioImageTextWords w7_k1).length ≤ 0x0b30 := by
  have h1 := bioImageTextWords_length_le w7_k1
  have h2 : regionsHwCount w7_k1.textRegions ≤ 1430 := by decide
  omega

private theorem w6P0_txtLe : 4 * (bioImageTextWords w6_p0).length ≤ 0x0bd0 := by
  have h1 := bioImageTextWords_length_le w6_p0
  have h2 : regionsHwCount w6_p0.textRegions ≤ 1510 := by decide
  omega

private theorem w6P1_txtLe : 4 * (bioImageTextWords w6_p1).length ≤ 0x0bd0 := by
  have h1 := bioImageTextWords_length_le w6_p1
  have h2 : regionsHwCount w6_p1.textRegions ≤ 1510 := by decide
  omega

private theorem resident_boot2_sp (c : Fin 4) {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {clks : List (BitVec 30)} (hcl : 2 ≤ clks.length) (hReady : CoreResetReady c₀)
    (hIm : BioImemLoaded (resident1BioV6Img c) (sh₀.imems.get c)) :
    (bioCoreSteps c c₀ sh₀ (nonQuantumEnvs (clks.take 2))).1.regs.X2 = 0x0bc8#32 := by
  have hw0 : (bioImageTextWords (resident1BioV6Img c))[0]? = some 0x00001137#32 := by
    rcases fin4_cases_mldsa c with rfl | rfl | rfl | rfl <;> decide +kernel
  have hw1 : (bioImageTextWords (resident1BioV6Img c))[1]? = some 0xbc810113#32 := by
    rcases fin4_cases_mldsa c with rfl | rfl | rfl | rfl <;> decide +kernel
  exact stepCore_boot2_sets_sp (w1 := 0xbc810113#32) hcl hReady hIm hw0 hw1
    ⟨Int64.ofInt (-1080), .x8, by decide, rfl, by decide⟩

private theorem w7K0_boot2_sp {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {clks : List (BitVec 30)} (hcl : 2 ≤ clks.length) (hReady : CoreResetReady c₀)
    (hIm : BioImemLoaded w7_k0 (sh₀.imems.get 0)) :
    (bioCoreSteps 0 c₀ sh₀ (nonQuantumEnvs (clks.take 2))).1.regs.X2 = 0x0b30#32 :=
  stepCore_boot2_sets_sp (w1 := 0xb3010113#32) hcl hReady hIm (by decide +kernel)
    (by decide +kernel) ⟨Int64.ofInt (-1232), .x16, by decide, rfl, by decide⟩

private theorem w7K1_boot2_sp {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {clks : List (BitVec 30)} (hcl : 2 ≤ clks.length) (hReady : CoreResetReady c₀)
    (hIm : BioImemLoaded w7_k1 (sh₀.imems.get 1)) :
    (bioCoreSteps 1 c₀ sh₀ (nonQuantumEnvs (clks.take 2))).1.regs.X2 = 0x0b30#32 :=
  stepCore_boot2_sets_sp (w1 := 0xb3010113#32) hcl hReady hIm (by decide +kernel)
    (by decide +kernel) ⟨Int64.ofInt (-1232), .x16, by decide, rfl, by decide⟩

private theorem w6P0_boot2_sp {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {clks : List (BitVec 30)} (hcl : 2 ≤ clks.length) (hReady : CoreResetReady c₀)
    (hIm : BioImemLoaded w6_p0 (sh₀.imems.get 2)) :
    (bioCoreSteps 2 c₀ sh₀ (nonQuantumEnvs (clks.take 2))).1.regs.X2 = 0x0bd0#32 :=
  stepCore_boot2_sets_sp (w1 := 0xbd010113#32) hcl hReady hIm (by decide +kernel)
    (by decide +kernel) ⟨Int64.ofInt (-1072), .x16, by decide, rfl, by decide⟩

private theorem w6P1_boot2_sp {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {clks : List (BitVec 30)} (hcl : 2 ≤ clks.length) (hReady : CoreResetReady c₀)
    (hIm : BioImemLoaded w6_p1 (sh₀.imems.get 3)) :
    (bioCoreSteps 3 c₀ sh₀ (nonQuantumEnvs (clks.take 2))).1.regs.X2 = 0x0bd0#32 :=
  stepCore_boot2_sets_sp (w1 := 0xbd010113#32) hcl hReady hIm (by decide +kernel)
    (by decide +kernel) ⟨Int64.ofInt (-1072), .x16, by decide, rfl, by decide⟩

/-! ## 3. Family 1 — `w6_dz_1bio_c{0..3}` End-to-End (`bioCoreSteps` + CT + `CoreFair` +
`qPicoRv32`) -/

/-- **End-to-End Verification of All 4 `w6_dz_1bio_c{0..3}` Binaries (`w6_dz_1bio_end_to_end`):**
For ANY core `c : Fin 4`, ANY halt payload `arg : BitVec 24`, and ANY `9`-step clock trace `clks`:
1. Exact 9-step `bioCoreSteps` execution to trapped halt at `0x002c` with `sp = 0x0360` and FIFO
   popped.
2. Full `(pc, memAccess, status)` side-channel CT: `mldsaCoreObsTrace = w6DzBootHaltObs`,
   completely independent of `arg` and `clks`.
3. `CoreFair` liveness under arbitrary `IsCryptoEnvBioEvent` interleaving.
4. Fabricated `1,202`-FF Quartz `qPicoRv32` (`runPicoCoreStream` + `CoreBoundaryRel`) lift under
   arbitrary `BusLive readys` wait states. -/
theorem w6_dz_1bio_end_to_end (c : Fin 4) (arg : BitVec 24)
    (c₀ : BioCoreState) (sh₀ : BioSharedState) (rest : List (BitVec 32))
    (hReady : CoreResetReady c₀)
    (hIm : BioImemLoaded (w6Dz1BioImg c) (sh₀.imems.get c))
    (hFifo : (sh₀.fifos.get c).entries = encodeDz1BioCmd (.halt arg) :: rest) :
    (∀ clks : List (BitVec 30), clks.length = 9 →
      let (c₁, sh₁) := bioCoreSteps c c₀ sh₀ (nonQuantumEnvs clks)
      c₁.trapped = true ∧ c₁.pc = 0x002c#32 ∧ c₁.regs.X2 = 0x0360#32 ∧
      (sh₁.fifos.get c).entries = rest ∧ BioImemLoaded (w6Dz1BioImg c) (sh₁.imems.get c) ∧
      mldsaCoreObsTrace c c₀ sh₀ (nonQuantumEnvs clks) = w6DzBootHaltObs) ∧
    (∀ (sys₀ : BioSystem) (tr : Nat → BioSystem) (evs : Nat → BioEvent),
      sys₀.cores.get c = c₀ → sys₀.shared = sh₀ →
      sys₀.coreEnabled.get c = true →
      (∀ c' : CoreId, c' ≠ c → sys₀.coreEnabled.get c' = false) →
      tr 0 = sys₀ → (∀ i, IsCryptoEnvBioEvent (evs i)) →
      (∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1) → CoreFair evs c →
      ∀ m, ∃ j ≥ m,
        ((tr j).cores.get c).trapped = true ∧ ((tr j).cores.get c).pc = 0x002c#32 ∧
        ((tr j).shared.fifos.get c).entries = rest) ∧
    (∀ (q₀ : PicoRv32State) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t₀ : Nat),
      BusLive readys → CoreBoundaryRel c q₀ c₀ sh₀ →
      (∀ t, (envs t).quantum = false) →
      ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
        K ≥ 9 ∧ stepEnvs.length = 9 ∧ StreamSampleAligned envs t₀ K stepEnvs ∧
        let (c', sh') := bioCoreSteps c c₀ sh₀ stepEnvs
        runPicoCoreStream c q₀ sh₀ envs readys t₀ K = (q', sh') ∧
        CoreBoundaryRel c q' c' sh' ∧ c'.trapped = true ∧ c'.pc = 0x002c#32 ∧
        (sh'.fifos.get c).entries = rest) := by
  have hCerts := w6Dz_obs_pico_certs c
  have hCore : ∀ clks : List (BitVec 30), clks.length = 9 →
      ∃ c₁ sh₁,
        CoreIoExec c c₀ sh₀ clks c₁ sh₁ [.fifoPop c (encodeDz1BioCmd (.halt arg)), .halt]
          w6DzBootHaltPcs ∧
        c₁.trapped = true ∧ c₁.pc = 0x002c#32 ∧ c₁.regs.X2 = 0x0360#32 ∧
        (sh₁.fifos.get c).entries = rest ∧ BioImemLoaded (w6Dz1BioImg c) (sh₁.imems.get c) ∧
        mldsaCoreObsTrace c c₀ sh₀ (nonQuantumEnvs clks) = w6DzBootHaltObs ∧
        (∀ k, k < 9 → ∀ env : BioCoreEnv,
          let (ck, shk) := bioCoreSteps c c₀ sh₀ (nonQuantumEnvs (clks.take k))
          StepPrecondStream c ck shk env) := by
    intro clks hcl
    obtain ⟨c₁, sh₁, hIo, ht, hpc, hsp, hf, him⟩ :=
      w6_dz_1bio_boot_halt_coreIoExec c arg c₀ sh₀ rest clks hcl hReady hIm hFifo
    have hOP := coreIoExec_obs_and_pico_of_cert hIo hIm hReady.2.2.1 hCerts.1 hCerts.2.1
      hCerts.2.2 (w6Dz_txtLe c) (by decide) (fun h => by omega) ht
    exact ⟨c₁, sh₁, hIo, ht, hpc, hsp, hf, him, hOP.1, fun k hk => hOP.2 k (by omega)⟩
  refine ⟨fun clks hcl => ?_, fun sys₀ tr evs hc0 hsh0 hEn hDis h0 hEv hSt hFair => ?_,
    fun q₀ envs readys t₀ hLive hRel hNoQ => ?_⟩
  · obtain ⟨c₁, sh₁, hIo, ht, hpc, hsp, hf, him, hobs, _⟩ := hCore clks hcl
    rw [hIo.run_eq]
    exact ⟨ht, hpc, hsp, hf, him, hobs⟩
  · exact coreIoExec_singleCore_fair_terminates (cid := c) (n := 9)
      (Post := fun c' sh' => c'.pc = 0x002c#32 ∧ (sh'.fifos.get c).entries = rest)
      hEn hDis (fun _ _ _ h => h)
      (fun clks hcl => by
        rw [hc0, hsh0]
        obtain ⟨c₁, sh₁, hIo, ht, hpc, _, hf, _, _, _⟩ := hCore clks hcl
        exact ⟨c₁, sh₁, _, _, hIo, ht, hpc, hf⟩)
      h0 hEv hSt hFair
  · exact coreIoExec_to_qPicoRv32_of_trapped (cid := c) (n := 9)
      (Post := fun c' sh' => c'.pc = 0x002c#32 ∧ (sh'.fifos.get c).entries = rest)
      q₀ c₀ sh₀ envs readys t₀ hLive hRel hNoQ
      (fun clks hcl => by
        obtain ⟨c₁, sh₁, hIo, ht, hpc, _, hf, _, _, _⟩ := hCore clks hcl
        exact ⟨c₁, sh₁, _, _, hIo, ht, hpc, hf⟩)
      (fun clks k t hcl hk => by
        obtain ⟨_, _, _, _, _, _, _, _, _, hPre⟩ := hCore clks hcl
        exact hPre k hk (envs t))

/-! ## 4. Family 2 — `resident_1bio_v6_c{0..3}` End-to-End -/

/-- **End-to-End Verification of All 4 `resident_1bio_v6_c{0..3}` Binaries
(`resident_1bio_v6_end_to_end`):**
For ANY core `c : Fin 4`, ANY halt payload `arg : BitVec 24`, and ANY `14`-step clock trace:
1. Exact 14-step `bioCoreSteps` execution pinning `sp = 0x0bc8`, `x26 = mldsaQ32`,
   `x27 = mldsaQInv32`, writing `arg.zeroExtend 32` to `0x0bcc`, preserving `BioFullImemLoaded`,
   and trapping at `0x0228`.
2. Exact full `(pc, memAccess, status)` CT: `mldsaCoreObsTrace = residentBootHaltObs`.
3. `CoreFair` liveness under arbitrary `IsCryptoEnvBioEvent` interleaving.
4. Fabricated `1,202`-FF Quartz `qPicoRv32` (`runPicoCoreStream` + `CoreBoundaryRel`) lift. -/
theorem resident_1bio_v6_end_to_end (c : Fin 4) (arg : BitVec 24)
    (c₀ : BioCoreState) (sh₀ : BioSharedState) (rest : List (BitVec 32))
    (hReady : CoreResetReady c₀)
    (hIm : BioFullImemLoaded (resident1BioV6Img c) (sh₀.imems.get c))
    (hFifo : (sh₀.fifos.get c).entries = encodeResident1BioCmd (.halt arg) :: rest) :
    (∀ clks : List (BitVec 30), clks.length = 14 →
      let (c₁, sh₁) := bioCoreSteps c c₀ sh₀ (nonQuantumEnvs clks)
      c₁.trapped = true ∧ c₁.pc = 0x0228#32 ∧ c₁.regs.X2 = 0x0bc8#32 ∧
      c₁.gpioMask = mldsaQ32 ∧ c₁.eventMask = mldsaQInv32 ∧
      (sh₁.imems.get c).readWord (BitVec.ofNat 10 0x2f3) = arg.zeroExtend 32 ∧
      (sh₁.fifos.get c).entries = rest ∧
      BioFullImemLoaded (resident1BioV6Img c) (sh₁.imems.get c) ∧
      mldsaCoreObsTrace c c₀ sh₀ (nonQuantumEnvs clks) = residentBootHaltObs) ∧
    (∀ (sys₀ : BioSystem) (tr : Nat → BioSystem) (evs : Nat → BioEvent),
      sys₀.cores.get c = c₀ → sys₀.shared = sh₀ →
      sys₀.coreEnabled.get c = true →
      (∀ c' : CoreId, c' ≠ c → sys₀.coreEnabled.get c' = false) →
      tr 0 = sys₀ → (∀ i, IsCryptoEnvBioEvent (evs i)) →
      (∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1) → CoreFair evs c →
      ∀ m, ∃ j ≥ m,
        ((tr j).cores.get c).trapped = true ∧ ((tr j).cores.get c).pc = 0x0228#32 ∧
        ((tr j).shared.imems.get c).readWord (BitVec.ofNat 10 0x2f3) = arg.zeroExtend 32 ∧
        ((tr j).shared.fifos.get c).entries = rest) ∧
    (∀ (q₀ : PicoRv32State) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t₀ : Nat),
      BusLive readys → CoreBoundaryRel c q₀ c₀ sh₀ →
      (∀ t, (envs t).quantum = false) →
      ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
        K ≥ 14 ∧ stepEnvs.length = 14 ∧ StreamSampleAligned envs t₀ K stepEnvs ∧
        let (c', sh') := bioCoreSteps c c₀ sh₀ stepEnvs
        runPicoCoreStream c q₀ sh₀ envs readys t₀ K = (q', sh') ∧
        CoreBoundaryRel c q' c' sh' ∧ c'.trapped = true ∧ c'.pc = 0x0228#32 ∧
        (sh'.imems.get c).readWord (BitVec.ofNat 10 0x2f3) = arg.zeroExtend 32 ∧
        (sh'.fifos.get c).entries = rest) := by
  have hCerts := resident_obs_pico_certs c
  have hCore : ∀ clks : List (BitVec 30), clks.length = 14 →
      ∃ c₁ sh₁,
        CoreIoExec c c₀ sh₀ clks c₁ sh₁ [.fifoPop c (encodeResident1BioCmd (.halt arg)), .halt]
          residentBootHaltPcs ∧
        c₁.trapped = true ∧ c₁.pc = 0x0228#32 ∧ c₁.regs.X2 = 0x0bc8#32 ∧
        c₁.gpioMask = mldsaQ32 ∧ c₁.eventMask = mldsaQInv32 ∧
        (sh₁.imems.get c).readWord (BitVec.ofNat 10 0x2f3) = arg.zeroExtend 32 ∧
        (sh₁.fifos.get c).entries = rest ∧
        BioFullImemLoaded (resident1BioV6Img c) (sh₁.imems.get c) ∧
        mldsaCoreObsTrace c c₀ sh₀ (nonQuantumEnvs clks) = residentBootHaltObs ∧
        (∀ k, k < 14 → ∀ env : BioCoreEnv,
          let (ck, shk) := bioCoreSteps c c₀ sh₀ (nonQuantumEnvs (clks.take k))
          StepPrecondStream c ck shk env) := by
    intro clks hcl
    obtain ⟨c₁, sh₁, hIo, ht, hpc, hsp, h26, h27, hst, hf, him⟩ :=
      resident_1bio_v6_boot_halt_coreIoExec c arg c₀ sh₀ rest clks hcl hReady hIm hFifo
    have hOP := coreIoExec_obs_and_pico_of_cert hIo hIm.1 hReady.2.2.1 hCerts.1 hCerts.2.1
      hCerts.2.2 (resident_txtLe c) (by decide)
      (fun _ => resident_boot2_sp c (by omega) hReady hIm.1) ht
    exact ⟨c₁, sh₁, hIo, ht, hpc, hsp, h26, h27, hst, hf, him, hOP.1,
      fun k hk => hOP.2 k (by omega)⟩
  refine ⟨fun clks hcl => ?_, fun sys₀ tr evs hc0 hsh0 hEn hDis h0 hEv hSt hFair => ?_,
    fun q₀ envs readys t₀ hLive hRel hNoQ => ?_⟩
  · obtain ⟨c₁, sh₁, hIo, ht, hpc, hsp, h26, h27, hst, hf, him, hobs, _⟩ := hCore clks hcl
    rw [hIo.run_eq]
    exact ⟨ht, hpc, hsp, h26, h27, hst, hf, him, hobs⟩
  · exact coreIoExec_singleCore_fair_terminates (cid := c) (n := 14)
      (Post := fun c' sh' => c'.pc = 0x0228#32 ∧
        (sh'.imems.get c).readWord (BitVec.ofNat 10 0x2f3) = arg.zeroExtend 32 ∧
        (sh'.fifos.get c).entries = rest)
      hEn hDis (fun _ _ _ h => h)
      (fun clks hcl => by
        rw [hc0, hsh0]
        obtain ⟨c₁, sh₁, hIo, ht, hpc, _, _, _, hst, hf, _, _, _⟩ := hCore clks hcl
        exact ⟨c₁, sh₁, _, _, hIo, ht, hpc, hst, hf⟩)
      h0 hEv hSt hFair
  · exact coreIoExec_to_qPicoRv32_of_trapped (cid := c) (n := 14)
      (Post := fun c' sh' => c'.pc = 0x0228#32 ∧
        (sh'.imems.get c).readWord (BitVec.ofNat 10 0x2f3) = arg.zeroExtend 32 ∧
        (sh'.fifos.get c).entries = rest)
      q₀ c₀ sh₀ envs readys t₀ hLive hRel hNoQ
      (fun clks hcl => by
        obtain ⟨c₁, sh₁, hIo, ht, hpc, _, _, _, hst, hf, _, _, _⟩ := hCore clks hcl
        exact ⟨c₁, sh₁, _, _, hIo, ht, hpc, hst, hf⟩)
      (fun clks k t hcl hk => by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hPre⟩ := hCore clks hcl
        exact hPre k hk (envs t))

/-! ## 5. Family 3 — Mode B (`w7_k0`, `w7_k1`, `w6_p0` Phase 1/2, `w6_p1`) End-to-End -/

/-- **End-to-End Verification of `w7_k0` (Core 0, FIFO `x16`) & `w7_k1` (Core 1, FIFO `x17`):**
8-step `bioCoreSteps`, exact full `(pc, memAccess, status)` CT, `CoreFair` liveness, and
fabricated `qPicoRv32` refinement. -/
theorem bio_only_keccak_end_to_end (isK1 : Bool)
    (c₀ : BioCoreState) (sh₀ : BioSharedState) (rest : List (BitVec 32))
    (hReady : CoreResetReady c₀)
    (hIm : BioFullImemLoaded (if isK1 then w7_k1 else w7_k0)
      (sh₀.imems.get (if isK1 then 1 else 0)))
    (hFifo : (sh₀.fifos.get (if isK1 then 1 else 0)).entries =
      encodeBioOnlyKeccakCmd .halt :: rest) :
    let cid : CoreId := if isK1 then 1 else 0
    let img := if isK1 then w7_k1 else w7_k0
    let haltPc : BitVec 32 := if isK1 then 0x02c4#32 else 0x0358#32
    let expObs := if isK1 then w7K1BootHaltObs else w7K0BootHaltObs
    (∀ clks : List (BitVec 30), clks.length = 8 →
      let (c₁, sh₁) := bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs clks)
      c₁.trapped = true ∧ c₁.pc = haltPc ∧ c₁.regs.X2 = 0x0b30#32 ∧
      (sh₁.imems.get cid).readWord (BitVec.ofNat 10 0x2d3) = 0#32 ∧
      (sh₁.fifos.get cid).entries = rest ∧ BioFullImemLoaded img (sh₁.imems.get cid) ∧
      mldsaCoreObsTrace cid c₀ sh₀ (nonQuantumEnvs clks) = expObs) ∧
    (∀ (sys₀ : BioSystem) (tr : Nat → BioSystem) (evs : Nat → BioEvent),
      sys₀.cores.get cid = c₀ → sys₀.shared = sh₀ →
      sys₀.coreEnabled.get cid = true →
      (∀ c' : CoreId, c' ≠ cid → sys₀.coreEnabled.get c' = false) →
      tr 0 = sys₀ → (∀ i, IsCryptoEnvBioEvent (evs i)) →
      (∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1) → CoreFair evs cid →
      ∀ m, ∃ j ≥ m,
        ((tr j).cores.get cid).trapped = true ∧ ((tr j).cores.get cid).pc = haltPc ∧
        ((tr j).shared.imems.get cid).readWord (BitVec.ofNat 10 0x2d3) = 0#32 ∧
        ((tr j).shared.fifos.get cid).entries = rest) ∧
    (∀ (q₀ : PicoRv32State) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t₀ : Nat),
      BusLive readys → CoreBoundaryRel cid q₀ c₀ sh₀ →
      (∀ t, (envs t).quantum = false) →
      ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
        K ≥ 8 ∧ stepEnvs.length = 8 ∧ StreamSampleAligned envs t₀ K stepEnvs ∧
        let (c', sh') := bioCoreSteps cid c₀ sh₀ stepEnvs
        runPicoCoreStream cid q₀ sh₀ envs readys t₀ K = (q', sh') ∧
        CoreBoundaryRel cid q' c' sh' ∧ c'.trapped = true ∧ c'.pc = haltPc ∧
        (sh'.imems.get cid).readWord (BitVec.ofNat 10 0x2d3) = 0#32 ∧
        (sh'.fifos.get cid).entries = rest) := by
  cases isK1
  · simp only [Bool.false_eq_true, ↓reduceIte] at hIm hFifo ⊢
    have hC := w7K0_obs_pico_certs
    have hCore : ∀ clks : List (BitVec 30), clks.length = 8 →
        ∃ c₁ sh₁,
          CoreIoExec 0 c₀ sh₀ clks c₁ sh₁ [.fifoPop 0 (encodeBioOnlyKeccakCmd .halt), .halt]
            w7K0BootHaltPcs ∧
          c₁.trapped = true ∧ c₁.pc = 0x0358#32 ∧ c₁.regs.X2 = 0x0b30#32 ∧
          (sh₁.imems.get 0).readWord (BitVec.ofNat 10 0x2d3) = 0#32 ∧
          (sh₁.fifos.get 0).entries = rest ∧ BioFullImemLoaded w7_k0 (sh₁.imems.get 0) ∧
          mldsaCoreObsTrace 0 c₀ sh₀ (nonQuantumEnvs clks) = w7K0BootHaltObs ∧
          (∀ k, k < 8 → ∀ env : BioCoreEnv,
            let (ck, shk) := bioCoreSteps 0 c₀ sh₀ (nonQuantumEnvs (clks.take k))
            StepPrecondStream 0 ck shk env) := by
      intro clks hcl
      obtain ⟨c₁, sh₁, hIo, ht, hpc, hsp, hst, hf, him⟩ :=
        w7_k0_boot_halt_coreIoExec c₀ sh₀ rest clks hcl hReady hIm hFifo
      have hOP := coreIoExec_obs_and_pico_of_cert hIo hIm.1 hReady.2.2.1 hC.1 hC.2.1 hC.2.2
        w7K0_txtLe (by decide) (fun _ => w7K0_boot2_sp (by omega) hReady hIm.1) ht
      exact ⟨c₁, sh₁, hIo, ht, hpc, hsp, hst, hf, him, hOP.1, fun k hk => hOP.2 k (by omega)⟩
    refine ⟨fun clks hcl => ?_, fun sys₀ tr evs hc0 hsh0 hEn hDis h0 hEv hSt hFair => ?_,
      fun q₀ envs readys t₀ hLive hRel hNoQ => ?_⟩
    · obtain ⟨c₁, sh₁, hIo, ht, hpc, hsp, hst, hf, him, hobs, _⟩ := hCore clks hcl
      rw [hIo.run_eq]
      exact ⟨ht, hpc, hsp, hst, hf, him, hobs⟩
    · exact coreIoExec_singleCore_fair_terminates (cid := 0) (n := 8)
        (Post := fun c' sh' => c'.pc = 0x0358#32 ∧
          (sh'.imems.get 0).readWord (BitVec.ofNat 10 0x2d3) = 0#32 ∧
          (sh'.fifos.get 0).entries = rest)
        hEn hDis (fun _ _ _ h => h)
        (fun clks hcl => by
          rw [hc0, hsh0]
          obtain ⟨c₁, sh₁, hIo, ht, hpc, _, hst, hf, _, _, _⟩ := hCore clks hcl
          exact ⟨c₁, sh₁, _, _, hIo, ht, hpc, hst, hf⟩)
        h0 hEv hSt hFair
    · exact coreIoExec_to_qPicoRv32_of_trapped (cid := 0) (n := 8)
        (Post := fun c' sh' => c'.pc = 0x0358#32 ∧
          (sh'.imems.get 0).readWord (BitVec.ofNat 10 0x2d3) = 0#32 ∧
          (sh'.fifos.get 0).entries = rest)
        q₀ c₀ sh₀ envs readys t₀ hLive hRel hNoQ
        (fun clks hcl => by
          obtain ⟨c₁, sh₁, hIo, ht, hpc, _, hst, hf, _, _, _⟩ := hCore clks hcl
          exact ⟨c₁, sh₁, _, _, hIo, ht, hpc, hst, hf⟩)
        (fun clks k t hcl hk => by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, hPre⟩ := hCore clks hcl
          exact hPre k hk (envs t))
  · simp only [↓reduceIte] at hIm hFifo ⊢
    have hC := w7K1_obs_pico_certs
    have hCore : ∀ clks : List (BitVec 30), clks.length = 8 →
        ∃ c₁ sh₁,
          CoreIoExec 1 c₀ sh₀ clks c₁ sh₁ [.fifoPop 1 (encodeBioOnlyKeccakCmd .halt), .halt]
            w7K1BootHaltPcs ∧
          c₁.trapped = true ∧ c₁.pc = 0x02c4#32 ∧ c₁.regs.X2 = 0x0b30#32 ∧
          (sh₁.imems.get 1).readWord (BitVec.ofNat 10 0x2d3) = 0#32 ∧
          (sh₁.fifos.get 1).entries = rest ∧ BioFullImemLoaded w7_k1 (sh₁.imems.get 1) ∧
          mldsaCoreObsTrace 1 c₀ sh₀ (nonQuantumEnvs clks) = w7K1BootHaltObs ∧
          (∀ k, k < 8 → ∀ env : BioCoreEnv,
            let (ck, shk) := bioCoreSteps 1 c₀ sh₀ (nonQuantumEnvs (clks.take k))
            StepPrecondStream 1 ck shk env) := by
      intro clks hcl
      obtain ⟨c₁, sh₁, hIo, ht, hpc, hsp, hst, hf, him⟩ :=
        w7_k1_boot_halt_coreIoExec c₀ sh₀ rest clks hcl hReady hIm hFifo
      have hOP := coreIoExec_obs_and_pico_of_cert hIo hIm.1 hReady.2.2.1 hC.1 hC.2.1 hC.2.2
        w7K1_txtLe (by decide) (fun _ => w7K1_boot2_sp (by omega) hReady hIm.1) ht
      exact ⟨c₁, sh₁, hIo, ht, hpc, hsp, hst, hf, him, hOP.1, fun k hk => hOP.2 k (by omega)⟩
    refine ⟨fun clks hcl => ?_, fun sys₀ tr evs hc0 hsh0 hEn hDis h0 hEv hSt hFair => ?_,
      fun q₀ envs readys t₀ hLive hRel hNoQ => ?_⟩
    · obtain ⟨c₁, sh₁, hIo, ht, hpc, hsp, hst, hf, him, hobs, _⟩ := hCore clks hcl
      rw [hIo.run_eq]
      exact ⟨ht, hpc, hsp, hst, hf, him, hobs⟩
    · exact coreIoExec_singleCore_fair_terminates (cid := 1) (n := 8)
        (Post := fun c' sh' => c'.pc = 0x02c4#32 ∧
          (sh'.imems.get 1).readWord (BitVec.ofNat 10 0x2d3) = 0#32 ∧
          (sh'.fifos.get 1).entries = rest)
        hEn hDis (fun _ _ _ h => h)
        (fun clks hcl => by
          rw [hc0, hsh0]
          obtain ⟨c₁, sh₁, hIo, ht, hpc, _, hst, hf, _, _, _⟩ := hCore clks hcl
          exact ⟨c₁, sh₁, _, _, hIo, ht, hpc, hst, hf⟩)
        h0 hEv hSt hFair
    · exact coreIoExec_to_qPicoRv32_of_trapped (cid := 1) (n := 8)
        (Post := fun c' sh' => c'.pc = 0x02c4#32 ∧
          (sh'.imems.get 1).readWord (BitVec.ofNat 10 0x2d3) = 0#32 ∧
          (sh'.fifos.get 1).entries = rest)
        q₀ c₀ sh₀ envs readys t₀ hLive hRel hNoQ
        (fun clks hcl => by
          obtain ⟨c₁, sh₁, hIo, ht, hpc, _, hst, hf, _, _, _⟩ := hCore clks hcl
          exact ⟨c₁, sh₁, _, _, hIo, ht, hpc, hst, hf⟩)
        (fun clks k t hcl hk => by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, hPre⟩ := hCore clks hcl
          exact hPre k hk (envs t))

/-- **End-to-End Verification of `w6_p0` (Core 2, FIFO `x18` + `ev2` + `ev28`) Phase 1 & Phase 2:**
1. Phase 1 (`17` steps): pops `cmd`, echoes `cmd` on FIFO 2, sets `ev2`, arms `ev28 = 0x10000000`
   at `0x00aa`, emits exact full `(pc, memAccess, status)` CT trace `w6P0Phase1Obs`, and refines
   fabricated `qPicoRv32` when `fifoEvents = batch4FifoEmptyCfg` (stalling cleanly on `ev28`).
2. Phase 2 (`28` steps): from `0x00aa` once `ev28` fires, restores `x27 = mldsaQInv32`, writes
   `arg` to `0x0bd4`, traps at `0x00c4`, emits exact full CT trace `w6P0Phase2Obs`, satisfies
   `CoreFair` liveness, and refines fabricated `qPicoRv32`. -/
theorem bio_only_poly_p0_end_to_end (op : BitVec 4) (arg : BitVec 28) (hOp : 9 ≤ op.toNat) :
    (∀ (c₀ : BioCoreState) (sh₀ : BioSharedState) (rest : List (BitVec 32)),
      CoreResetReady c₀ → BioFullImemLoaded w6_p0 (sh₀.imems.get 2) →
      (sh₀.fifos.get 2).entries = encodeBioOnlyPolyCmd (.halt op arg) :: rest → rest.length < 8 →
      ∀ clks : List (BitVec 30), clks.length = 17 →
        let (c₁, sh₁) := bioCoreSteps 2 c₀ sh₀ (nonQuantumEnvs clks)
        c₁.trapped = false ∧ c₁.pendingWb = none ∧ c₁.pc = 0x00aa#32 ∧
        c₁.regs.X2 = 0x0bd0#32 ∧ c₁.gpioMask = mldsaQ32 ∧ c₁.eventMask = 0x10000000#32 ∧
        (sh₁.fifos.get 2).entries = rest ++ [encodeBioOnlyPolyCmd (.halt op arg)] ∧
        sh₁.eventBits = sh₀.eventBits ||| 4#24 ∧
        mldsaCoreObsTrace 2 c₀ sh₀ (nonQuantumEnvs clks) = w6P0Phase1Obs) ∧
    (∀ (c₀ : BioCoreState) (sh₀ : BioSharedState),
      c₀.trapped = false → c₀.pendingWb = none → c₀.pc = 0x00aa#32 →
      c₀.regs.X2 = 0x0bd0#32 → c₀.regs.X1 = 0x0028#32 →
      c₀.regs.X8 = encodeBioOnlyPolyCmd (.halt op arg) →
      c₀.gpioMask = mldsaQ32 → c₀.eventMask = 0x10000000#32 →
      (0x10000000#32 &&& sh₀.aggregatedEvents) ≠ 0#32 →
      BioFullImemLoaded w6_p0 (sh₀.imems.get 2) →
      (∀ clks : List (BitVec 30), clks.length = 28 →
        let (c₁, sh₁) := bioCoreSteps 2 c₀ sh₀ (nonQuantumEnvs clks)
        c₁.trapped = true ∧ c₁.pc = 0x00c4#32 ∧ c₁.regs.X2 = 0x0bd0#32 ∧
        c₁.gpioMask = mldsaQ32 ∧ c₁.eventMask = mldsaQInv32 ∧
        (sh₁.imems.get 2).readWord (BitVec.ofNat 10 0x2f5) = arg.zeroExtend 32 ∧
        BioFullImemLoaded w6_p0 (sh₁.imems.get 2) ∧
        mldsaCoreObsTrace 2 c₀ sh₀ (nonQuantumEnvs clks) = w6P0Phase2Obs) ∧
      (∀ (sys₀ : BioSystem) (tr : Nat → BioSystem) (evs : Nat → BioEvent),
        sys₀.cores.get 2 = c₀ → sys₀.shared = sh₀ →
        sys₀.coreEnabled.get 2 = true →
        (∀ c' : CoreId, c' ≠ 2 → sys₀.coreEnabled.get c' = false) →
        tr 0 = sys₀ → (∀ i, IsCryptoEnvBioEvent (evs i)) →
        (∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1) → CoreFair evs 2 →
        ∀ m, ∃ j ≥ m,
          ((tr j).cores.get 2).trapped = true ∧ ((tr j).cores.get 2).pc = 0x00c4#32 ∧
          ((tr j).shared.imems.get 2).readWord (BitVec.ofNat 10 0x2f5) = arg.zeroExtend 32) ∧
      (∀ (q₀ : PicoRv32State) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t₀ : Nat),
        BusLive readys → CoreBoundaryRel 2 q₀ c₀ sh₀ →
        (∀ t, (envs t).quantum = false) →
        ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
          K ≥ 28 ∧ stepEnvs.length = 28 ∧ StreamSampleAligned envs t₀ K stepEnvs ∧
          let (c', sh') := bioCoreSteps 2 c₀ sh₀ stepEnvs
          runPicoCoreStream 2 q₀ sh₀ envs readys t₀ K = (q', sh') ∧
          CoreBoundaryRel 2 q' c' sh' ∧ c'.trapped = true ∧ c'.pc = 0x00c4#32 ∧
          (sh'.imems.get 2).readWord (BitVec.ofNat 10 0x2f5) = arg.zeroExtend 32)) := by
  have hC1 := w6P0_phase1_obs_pico_certs
  have hC2 := w6P0_phase2_obs_pico_certs
  refine ⟨fun c₀ sh₀ rest hReady hIm hFifo hLen clks hcl => ?_,
    fun c₀ sh₀ hnt hnp hpc hsp hra hs0 h26 h27 hEvR hIm => ?_⟩
  · obtain ⟨c₁, sh₁, hIo, hnt1, hnp1, hpc1, hsp1, _, _, h26_1, h27_1, hf1, hev1, _, _⟩ :=
      w6_p0_boot_phase1_coreIoExec op arg c₀ sh₀ rest clks hcl hReady hIm hFifo hLen
    have hOP := coreIoExec_obs_and_pico_of_cert hIo hIm.1 hReady.2.2.1 hC1.1 hC1.2.1 hC1.2.2.1
      w6P0_txtLe (by decide) (fun _ => w6P0_boot2_sp (by omega) hReady hIm.1)
      (fun hne => by
        rw [hpc1, show w6P0Phase1Pcs.getLast hne = 0x00a8#32 by rfl]
        decide)
    rw [hIo.run_eq]
    exact ⟨hnt1, hnp1, hpc1, hsp1, h26_1, h27_1, hf1, hev1, hOP.1⟩
  · have hCore2 : ∀ clks : List (BitVec 30), clks.length = 28 →
        ∃ c₁ sh₁ clkId,
          CoreIoExec 2 c₀ sh₀ clks c₁ sh₁
            [.evWait 0x10000000#32 sh₀.aggregatedEvents, .clkRead clkId, .halt] w6P0Phase2Pcs ∧
          c₁.trapped = true ∧ c₁.pc = 0x00c4#32 ∧ c₁.regs.X2 = 0x0bd0#32 ∧
          c₁.gpioMask = mldsaQ32 ∧ c₁.eventMask = mldsaQInv32 ∧
          (sh₁.imems.get 2).readWord (BitVec.ofNat 10 0x2f5) = arg.zeroExtend 32 ∧
          BioFullImemLoaded w6_p0 (sh₁.imems.get 2) ∧
          mldsaCoreObsTrace 2 c₀ sh₀ (nonQuantumEnvs clks) = w6P0Phase2Obs ∧
          (∀ k, k < 28 → ∀ env : BioCoreEnv,
            let (ck, shk) := bioCoreSteps 2 c₀ sh₀ (nonQuantumEnvs (clks.take k))
            StepPrecondStream 2 ck shk env) := by
      intro clks hcl
      obtain ⟨c₁, sh₁, clkId, hIo, ht, hpc1, hsp1, h26_1, h27_1, hst1, him1⟩ :=
        w6_p0_resume_halt_coreIoExec op arg hOp c₀ sh₀ clks hcl hnt hnp hpc hsp hra hs0 h26 h27
          hEvR hIm
      have hOP := coreIoExec_obs_and_pico_of_cert hIo hIm.1 hnp hC2.1 hC2.2 (by rfl)
        w6P0_txtLe (by decide) (fun _ => hsp) ht
      exact ⟨c₁, sh₁, clkId, hIo, ht, hpc1, hsp1, h26_1, h27_1, hst1, him1, hOP.1,
        fun k hk => hOP.2 k (by omega)⟩
    refine ⟨fun clks hcl => ?_, fun sys₀ tr evs hc0 hsh0 hEn hDis h0 hEv hSt hFair => ?_,
      fun q₀ envs readys t₀ hLive hRel hNoQ => ?_⟩
    · obtain ⟨c₁, sh₁, _, hIo, ht, hpc1, hsp1, h26_1, h27_1, hst1, him1, hobs, _⟩ :=
        hCore2 clks hcl
      rw [hIo.run_eq]
      exact ⟨ht, hpc1, hsp1, h26_1, h27_1, hst1, him1, hobs⟩
    · exact coreIoExec_singleCore_fair_terminates (cid := 2) (n := 28)
        (Post := fun c' sh' => c'.pc = 0x00c4#32 ∧
          (sh'.imems.get 2).readWord (BitVec.ofNat 10 0x2f5) = arg.zeroExtend 32)
        hEn hDis (fun _ _ _ h => h)
        (fun clks hcl => by
          rw [hc0, hsh0]
          obtain ⟨c₁, sh₁, _, hIo, ht, hpc1, _, _, _, hst1, _, _, _⟩ := hCore2 clks hcl
          exact ⟨c₁, sh₁, _, _, hIo, ht, hpc1, hst1⟩)
        h0 hEv hSt hFair
    · exact coreIoExec_to_qPicoRv32_of_trapped (cid := 2) (n := 28)
        (Post := fun c' sh' => c'.pc = 0x00c4#32 ∧
          (sh'.imems.get 2).readWord (BitVec.ofNat 10 0x2f5) = arg.zeroExtend 32)
        q₀ c₀ sh₀ envs readys t₀ hLive hRel hNoQ
        (fun clks hcl => by
          obtain ⟨c₁, sh₁, _, hIo, ht, hpc1, _, _, _, hst1, _, _, _⟩ := hCore2 clks hcl
          exact ⟨c₁, sh₁, _, _, hIo, ht, hpc1, hst1⟩)
        (fun clks k t hcl hk => by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hPre⟩ := hCore2 clks hcl
          exact hPre k hk (envs t))

/-- **End-to-End Verification of `w6_p1` (Core 3, `ev2` + FIFO `x18` Drain):**
38-step `bioCoreSteps`, exact full `(pc, memAccess, status)` CT (`w6P1BootHaltObs`), `CoreFair`
liveness, and fabricated `qPicoRv32` refinement. -/
theorem bio_only_poly_p1_end_to_end (op : BitVec 4) (arg : BitVec 28) (hOp : 9 ≤ op.toNat)
    (c₀ : BioCoreState) (sh₀ : BioSharedState) (rest : List (BitVec 32))
    (hReady : CoreResetReady c₀)
    (hIm : BioFullImemLoaded w6_p1 (sh₀.imems.get 3))
    (hEv2 : (4#32 &&& sh₀.aggregatedEvents) ≠ 0#32)
    (hFifo : (sh₀.fifos.get 2).entries = encodeBioOnlyPolyCmd (.halt op arg) :: rest) :
    (∀ clks : List (BitVec 30), clks.length = 38 →
      let (c₁, sh₁) := bioCoreSteps 3 c₀ sh₀ (nonQuantumEnvs clks)
      c₁.trapped = true ∧ c₁.pc = 0x0090#32 ∧ c₁.regs.X2 = 0x0bd0#32 ∧
      c₁.gpioMask = mldsaQ32 ∧ c₁.eventMask = mldsaQInv32 ∧
      (sh₁.imems.get 3).readWord (BitVec.ofNat 10 0x2f5) = arg.zeroExtend 32 ∧
      (sh₁.fifos.get 2).entries = rest ∧ BioFullImemLoaded w6_p1 (sh₁.imems.get 3) ∧
      mldsaCoreObsTrace 3 c₀ sh₀ (nonQuantumEnvs clks) = w6P1BootHaltObs) ∧
    (∀ (sys₀ : BioSystem) (tr : Nat → BioSystem) (evs : Nat → BioEvent),
      sys₀.cores.get 3 = c₀ → sys₀.shared = sh₀ →
      sys₀.coreEnabled.get 3 = true →
      (∀ c' : CoreId, c' ≠ 3 → sys₀.coreEnabled.get c' = false) →
      tr 0 = sys₀ → (∀ i, IsCryptoEnvBioEvent (evs i)) →
      (∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1) → CoreFair evs 3 →
      ∀ m, ∃ j ≥ m,
        ((tr j).cores.get 3).trapped = true ∧ ((tr j).cores.get 3).pc = 0x0090#32 ∧
        ((tr j).shared.imems.get 3).readWord (BitVec.ofNat 10 0x2f5) = arg.zeroExtend 32 ∧
        ((tr j).shared.fifos.get 2).entries = rest) ∧
    (∀ (q₀ : PicoRv32State) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t₀ : Nat),
      BusLive readys → CoreBoundaryRel 3 q₀ c₀ sh₀ →
      (∀ t, (envs t).quantum = false) →
      ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
        K ≥ 38 ∧ stepEnvs.length = 38 ∧ StreamSampleAligned envs t₀ K stepEnvs ∧
        let (c', sh') := bioCoreSteps 3 c₀ sh₀ stepEnvs
        runPicoCoreStream 3 q₀ sh₀ envs readys t₀ K = (q', sh') ∧
        CoreBoundaryRel 3 q' c' sh' ∧ c'.trapped = true ∧ c'.pc = 0x0090#32 ∧
        (sh'.imems.get 3).readWord (BitVec.ofNat 10 0x2f5) = arg.zeroExtend 32 ∧
        (sh'.fifos.get 2).entries = rest) := by
  have hC := w6P1_obs_pico_certs
  have hCore : ∀ clks : List (BitVec 30), clks.length = 38 →
      ∃ c₁ sh₁,
        CoreIoExec 3 c₀ sh₀ clks c₁ sh₁
          [.evWait 4#32 sh₀.aggregatedEvents, .evClr 4#24,
           .fifoPop 2 (encodeBioOnlyPolyCmd (.halt op arg)), .halt] w6P1BootHaltPcs ∧
        c₁.trapped = true ∧ c₁.pc = 0x0090#32 ∧ c₁.regs.X2 = 0x0bd0#32 ∧
        c₁.gpioMask = mldsaQ32 ∧ c₁.eventMask = mldsaQInv32 ∧
        (sh₁.imems.get 3).readWord (BitVec.ofNat 10 0x2f5) = arg.zeroExtend 32 ∧
        (sh₁.fifos.get 2).entries = rest ∧ BioFullImemLoaded w6_p1 (sh₁.imems.get 3) ∧
        mldsaCoreObsTrace 3 c₀ sh₀ (nonQuantumEnvs clks) = w6P1BootHaltObs ∧
        (∀ k, k < 38 → ∀ env : BioCoreEnv,
          let (ck, shk) := bioCoreSteps 3 c₀ sh₀ (nonQuantumEnvs (clks.take k))
          StepPrecondStream 3 ck shk env) := by
    intro clks hcl
    obtain ⟨c₁, sh₁, hIo, ht, hpc, hsp, h26, h27, hst, hf, _, _, him⟩ :=
      w6_p1_boot_halt_coreIoExec op arg hOp c₀ sh₀ rest clks hcl hReady hIm hEv2 hFifo
    have hOP := coreIoExec_obs_and_pico_of_cert hIo hIm.1 hReady.2.2.1 hC.1 hC.2.1 hC.2.2
      w6P1_txtLe (by decide) (fun _ => w6P1_boot2_sp (by omega) hReady hIm.1) ht
    exact ⟨c₁, sh₁, hIo, ht, hpc, hsp, h26, h27, hst, hf, him, hOP.1,
      fun k hk => hOP.2 k (by omega)⟩
  refine ⟨fun clks hcl => ?_, fun sys₀ tr evs hc0 hsh0 hEn hDis h0 hEv hSt hFair => ?_,
    fun q₀ envs readys t₀ hLive hRel hNoQ => ?_⟩
  · obtain ⟨c₁, sh₁, hIo, ht, hpc, hsp, h26, h27, hst, hf, him, hobs, _⟩ := hCore clks hcl
    rw [hIo.run_eq]
    exact ⟨ht, hpc, hsp, h26, h27, hst, hf, him, hobs⟩
  · exact coreIoExec_singleCore_fair_terminates (cid := 3) (n := 38)
      (Post := fun c' sh' => c'.pc = 0x0090#32 ∧
        (sh'.imems.get 3).readWord (BitVec.ofNat 10 0x2f5) = arg.zeroExtend 32 ∧
        (sh'.fifos.get 2).entries = rest)
      hEn hDis (fun _ _ _ h => h)
      (fun clks hcl => by
        rw [hc0, hsh0]
        obtain ⟨c₁, sh₁, hIo, ht, hpc, _, _, _, hst, hf, _, _, _⟩ := hCore clks hcl
        exact ⟨c₁, sh₁, _, _, hIo, ht, hpc, hst, hf⟩)
      h0 hEv hSt hFair
  · exact coreIoExec_to_qPicoRv32_of_trapped (cid := 3) (n := 38)
      (Post := fun c' sh' => c'.pc = 0x0090#32 ∧
        (sh'.imems.get 3).readWord (BitVec.ofNat 10 0x2f5) = arg.zeroExtend 32 ∧
        (sh'.fifos.get 2).entries = rest)
      q₀ c₀ sh₀ envs readys t₀ hLive hRel hNoQ
      (fun clks hcl => by
        obtain ⟨c₁, sh₁, hIo, ht, hpc, _, _, _, hst, hf, _, _, _⟩ := hCore clks hcl
        exact ⟨c₁, sh₁, _, _, hIo, ht, hpc, hst, hf⟩)
      (fun clks k t hcl hk => by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hPre⟩ := hCore clks hcl
        exact hPre k hk (envs t))

/-! ## 6. Constructive Non-Vacuity Witnesses (All 12 Binaries + `qPicoRv32` + Batch-4 + Mode B) -/

private theorem checkMlDsaNoQuanta_pc0_all12 (b : MlDsa1BioBinary) :
    checkMlDsaNoQuantaAt b.image 0#32 = true := by
  cases b with
  | dz c => rcases fin4_cases_mldsa c with rfl | rfl | rfl | rfl <;> decide +kernel
  | resident c => rcases fin4_cases_mldsa c with rfl | rfl | rfl | rfl <;> decide +kernel
  | bioOnly r => cases r <;> decide +kernel

/-- **Constructive Non-Vacuity Witnesses for All 12 Binaries
(`mldsa1Bio_all12_non_vacuity_witnesses`):**
Explicitly constructs:
1. For EVERY `b : MlDsa1BioBinary` (all 12 binaries): `(c₀, sh₀, q₀)` with `CoreResetReady c₀`,
   `BioFullImemLoaded b.image (sh₀.imems.get b.coreId)`, AND fabricated `qPicoRv32`
   `CoreBoundaryRel b.coreId q₀ c₀ sh₀` (established from `qPicoRv32` active-low reset).
2. A concrete 4-core Batch-4 ready `BioSystem` for `w6_dz_1bio` (all 4 cores enabled & loaded,
   all 4 FIFOs populated with halt commands).
3. A concrete 4-core Batch-4 ready `BioSystem` for `resident_1bio_v6`.
4. A concrete 4-core Mode B ready `BioSystem` (`w7_k0`, `w7_k1`, `w6_p0`, `w6_p1` all loaded,
   FIFOs `0, 1, 2` populated, `eventBits = 0#24`, `fifoEvents = batch4FifoEmptyCfg`). -/
theorem mldsa1Bio_all12_non_vacuity_witnesses :
    (∀ b : MlDsa1BioBinary,
      ∃ (c₀ : BioCoreState) (sh₀ : BioSharedState) (q₀ : PicoRv32State),
        CoreResetReady c₀ ∧ BioFullImemLoaded b.image (sh₀.imems.get b.coreId) ∧
        CoreBoundaryRel b.coreId q₀ c₀ sh₀) ∧
    (∃ sys₀ : BioSystem,
      (∀ c : CoreId, sys₀.coreEnabled.get c = true ∧ CoreResetReady (sys₀.cores.get c) ∧
        BioImemLoaded (w6Dz1BioImg c) (sys₀.shared.imems.get c) ∧
        (sys₀.shared.fifos.get c).entries = [encodeDz1BioCmd (.halt 0#24)])) ∧
    (∃ sys₀ : BioSystem,
      (∀ c : CoreId, sys₀.coreEnabled.get c = true ∧ CoreResetReady (sys₀.cores.get c) ∧
        BioFullImemLoaded (resident1BioV6Img c) (sys₀.shared.imems.get c) ∧
        (sys₀.shared.fifos.get c).entries = [encodeResident1BioCmd (.halt 0#24)])) ∧
    (∃ sys₀ : BioSystem,
      (∀ c : CoreId, sys₀.coreEnabled.get c = true ∧ CoreResetReady (sys₀.cores.get c)) ∧
      BioFullImemLoaded w7_k0 (sys₀.shared.imems.get 0) ∧
      BioFullImemLoaded w7_k1 (sys₀.shared.imems.get 1) ∧
      BioFullImemLoaded w6_p0 (sys₀.shared.imems.get 2) ∧
      BioFullImemLoaded w6_p1 (sys₀.shared.imems.get 3) ∧
      (sys₀.shared.fifos.get 0).entries = [encodeBioOnlyKeccakCmd .halt] ∧
      (sys₀.shared.fifos.get 1).entries = [encodeBioOnlyKeccakCmd .halt] ∧
      (sys₀.shared.fifos.get 2).entries = [encodeBioOnlyPolyCmd (.halt 9#4 0#28)] ∧
      sys₀.shared.eventBits = 0#24 ∧ sys₀.shared.fifoEvents = batch4FifoEmptyCfg) := by
  let preCore : BioCoreState := { regs := { ({} : BioRegs) with X2 := 0#32 } }
  let cReset : BioCoreState := BioCoreState.reset preCore
  have hResetReady : CoreResetReady cReset := ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨fun b => ?_, ?_, ?_, ?_⟩
  · let sh₀ : BioSharedState :=
      { ({} : BioSharedState) with
        imems := ({} : BioSharedState).imems.set b.coreId (mkMlDsa1BioImem b) }
    have hIm : BioFullImemLoaded b.image (sh₀.imems.get b.coreId) := by
      simpa [sh₀, Vec4.get_set_same] using mkMlDsa1BioImem_loaded b
    have hRegs : absBioRegs witnessQ0.cpuregs.regs = preCore.regs := by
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
      dsimp only [witnessQ0, preCore, absBioRegs,
        LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRegsBio.readReg]
      simp only [hZero]
    have hNqrDec : FetchNoQuantaRd witnessQ0.core.dec := ⟨by decide, by decide⟩
    have hNqr0 : NoQuantaRdAt b.coreId sh₀ 0#32 :=
      noQuantaRdAt_of_check hIm.1 (checkMlDsaNoQuanta_pc0_all12 b)
    obtain ⟨q₀, _, hRel⟩ :=
      qPicoRv32_reset_establishes_rel b.coreId witnessQ0 preCore sh₀ {} witnessRstInp hRegs
        hNqrDec rfl hNqr0
    exact ⟨cReset, sh₀, q₀, hResetReady, hIm, hRel⟩
  · let ims : Vec4 Imem :=
      ⟨mkMlDsa1BioImem (.dz 0), mkMlDsa1BioImem (.dz 1),
       mkMlDsa1BioImem (.dz 2), mkMlDsa1BioImem (.dz 3)⟩
    let ffs : Vec4 BioFifo :=
      ⟨{ entries := [encodeDz1BioCmd (.halt 0#24)] },
       { entries := [encodeDz1BioCmd (.halt 0#24)] },
       { entries := [encodeDz1BioCmd (.halt 0#24)] },
       { entries := [encodeDz1BioCmd (.halt 0#24)] }⟩
    refine ⟨{ cores := ⟨cReset, cReset, cReset, cReset⟩
            , coreEnabled := ⟨true, true, true, true⟩
            , shared := { ({} : BioSharedState) with imems := ims, fifos := ffs } }, fun c => ?_⟩
    rcases fin4_cases_mldsa c with rfl | rfl | rfl | rfl
    · exact ⟨rfl, hResetReady, (mkMlDsa1BioImem_loaded (.dz 0)).1, rfl⟩
    · exact ⟨rfl, hResetReady, (mkMlDsa1BioImem_loaded (.dz 1)).1, rfl⟩
    · exact ⟨rfl, hResetReady, (mkMlDsa1BioImem_loaded (.dz 2)).1, rfl⟩
    · exact ⟨rfl, hResetReady, (mkMlDsa1BioImem_loaded (.dz 3)).1, rfl⟩
  · let ims : Vec4 Imem :=
      ⟨mkMlDsa1BioImem (.resident 0), mkMlDsa1BioImem (.resident 1),
       mkMlDsa1BioImem (.resident 2), mkMlDsa1BioImem (.resident 3)⟩
    let ffs : Vec4 BioFifo :=
      ⟨{ entries := [encodeResident1BioCmd (.halt 0#24)] },
       { entries := [encodeResident1BioCmd (.halt 0#24)] },
       { entries := [encodeResident1BioCmd (.halt 0#24)] },
       { entries := [encodeResident1BioCmd (.halt 0#24)] }⟩
    refine ⟨{ cores := ⟨cReset, cReset, cReset, cReset⟩
            , coreEnabled := ⟨true, true, true, true⟩
            , shared := { ({} : BioSharedState) with imems := ims, fifos := ffs } }, fun c => ?_⟩
    rcases fin4_cases_mldsa c with rfl | rfl | rfl | rfl
    · exact ⟨rfl, hResetReady, mkMlDsa1BioImem_loaded (.resident 0), rfl⟩
    · exact ⟨rfl, hResetReady, mkMlDsa1BioImem_loaded (.resident 1), rfl⟩
    · exact ⟨rfl, hResetReady, mkMlDsa1BioImem_loaded (.resident 2), rfl⟩
    · exact ⟨rfl, hResetReady, mkMlDsa1BioImem_loaded (.resident 3), rfl⟩
  · let ims : Vec4 Imem :=
      ⟨mkMlDsa1BioImem (.bioOnly .k0), mkMlDsa1BioImem (.bioOnly .k1),
       mkMlDsa1BioImem (.bioOnly .p0), mkMlDsa1BioImem (.bioOnly .p1)⟩
    let ffs : Vec4 BioFifo :=
      ⟨{ entries := [encodeBioOnlyKeccakCmd .halt] },
       { entries := [encodeBioOnlyKeccakCmd .halt] },
       { entries := [encodeBioOnlyPolyCmd (.halt 9#4 0#28)] },
       { entries := [] }⟩
    refine ⟨{ cores := ⟨cReset, cReset, cReset, cReset⟩
            , coreEnabled := ⟨true, true, true, true⟩
            , shared := { ({} : BioSharedState) with
                imems := ims, fifos := ffs, eventBits := 0#24,
                fifoEvents := batch4FifoEmptyCfg } },
      fun c => by rcases fin4_cases_mldsa c with rfl | rfl | rfl | rfl <;> exact ⟨rfl, hResetReady⟩,
      mkMlDsa1BioImem_loaded (.bioOnly .k0),
      mkMlDsa1BioImem_loaded (.bioOnly .k1),
      mkMlDsa1BioImem_loaded (.bioOnly .p0),
      mkMlDsa1BioImem_loaded (.bioOnly .p1),
      rfl, rfl, rfl, rfl, rfl⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa1Bio
