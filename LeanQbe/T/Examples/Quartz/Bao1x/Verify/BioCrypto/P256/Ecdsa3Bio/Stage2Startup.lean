/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio.Core0Driver
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio.Core1Driver
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio.Core2Driver
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio.KahnProto
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS.EndToEnd
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr.MathBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.CoreFairLiveness
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.StaticThreePlusOneCore
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems

/-!
# Stage 2 Startup Wave, Static Certs, Event Handshakes & ECDSA Crypto Bridge
(`P256.Ecdsa3Bio.Stage2Startup`)

1. Unified 3-core static `BLEP-001` / 4 KiB SRAM / `.rodata` / `C0ImemLoaded ↔ ImemMatchesImage`
   certificates (`ecdsa3_stage2_static_cert`).
2. 51-step `.coreStep`-only 3-core reset startup wave (`ecdsa3_3core_startup_wave_exec`,
   40 C0 + 5 C1 + 6 C2 cycles) + 4-core `corePcTrace` CT + real binary Kahn event handshakes
   (`ecdsa3_kahn_event_handshakes`).
3. End-to-end P-256 ECDSA cryptographic correctness tying 3-core comb `k·G`, `r = (k·G).x mod n`,
   SafeGCD `ZZ⁻¹ mod p` & `k⁻¹ mod n`, `BoringSsl.Ref.ecdsaP256SignFixedWithNonce`, and
   `P256.OnlineS.EndToEnd.onlineSExpectedOut` (`ecdsa3_crypto_math_e2e`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio

open Kraken
open Kraken.RISCV
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

/-! ## 1. `C0ImemLoaded ↔ ImemMatchesImage` & Unified 3-Core Static Certificate -/

private theorem bioHalfwordsToWords_eq_packHalfwords :
    ∀ (hs : List (BitVec 16)), hs.length % 2 = 0 →
      bioHalfwordsToWords hs = packHalfwordsToWords32 hs
  | [], _ => rfl
  | [_], h => by simp at h
  | lo :: hi :: rest, h => by
    simp only [bioHalfwordsToWords, packHalfwordsToWords32]
    exact congrArg ((hi ++ lo) :: ·)
      (bioHalfwordsToWords_eq_packHalfwords rest (by
        simp at h
        omega))

theorem c0ImageWords_eq_imemWords :
    c0ImageWords = imemWordsOfImage p256_3core_c0 := by
  unfold c0ImageWords c0TextWords c0RodataWords imemWordsOfImage
  rw [bioHalfwordsToWords_eq_packHalfwords c0TextHws (by rw [c0TextHws_length])]
  rfl

theorem c0ImemLoaded_iff_imemMatches (im : Imem) :
    C0ImemLoaded im ↔ ImemMatchesImage im p256_3core_c0 := by
  unfold C0ImemLoaded ImemMatchesImage
  rw [c0ImageWords_eq_imemWords]

theorem ecdsa3_all3_imem_fit :
    (imemWordsOfImage p256_3core_c0).length ≤ 1024 ∧
    (imemWordsOfImage p256_3core_c1).length ≤ 1024 ∧
    (imemWordsOfImage p256_3core_c2).length ≤ 1024 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← c0ImageWords_eq_imemWords, c0ImageWords_length]
    decide
  · change c1ImemWords.length ≤ 1024
    rw [c1ImemWords_length]
    decide
  · change c2ImemWords.length ≤ 1024
    rw [c2ImemWords_length]
    decide

/-- Unified 3-core static `BLEP-001`, 4 KiB SRAM, `.rodata`, and daisy-chain protocol cert. -/
theorem ecdsa3_stage2_static_cert :
    (checkBioHalfwords p256_3core_c0.execHalfwords = true ∧
      checkBlep001RawHalfwords p256_3core_c0.execHalfwords = true ∧
      p256_3core_c0.imageBytes + p256_3core_c0.peakStackBytes ≤ 4096 ∧
      p256_3core_c0.imageBytes = 0x0ec8 ∧ 0x0ec8 ≤ 0x0edc) ∧
    (checkBioHalfwords p256_3core_c1.execHalfwords = true ∧
      checkBlep001RawHalfwords p256_3core_c1.execHalfwords = true ∧
      p256_3core_c1.imageBytes + p256_3core_c1.peakStackBytes ≤ 4096 ∧
      ecdsa3WordsVal c1ConstKN4Words = kN % 2 ^ 128) ∧
    (checkBioHalfwords p256_3core_c2.execHalfwords = true ∧
      checkBlep001RawHalfwords p256_3core_c2.execHalfwords = true ∧
      p256_3core_c2.imageBytes + p256_3core_c2.peakStackBytes ≤ 4096 ∧
      ecdsa3WordsVal c2ConstE0SgPZzWords = constE0SgPZz ∧
      ecdsa3WordsVal c2ConstE0SgNWords = constE0SgN ∧
      ecdsa3WordsVal c2ConstR2NWords = n256R2 ∧
      ecdsa3WordsVal c2ConstNWords = n256) ∧
    (∀ s ∈ c0KahnStages, s.maxBurst ≤ 8 ∧ s.maxBurst < bioFifoDepth) ∧
    (∀ st : P256KahnStage,
      (stageEvSetter st ≠ none → stageEvSetter st ≠ stageEvClearer st) ∧
      (stageEvClearer st ≠ none → stageEventBit st ≠ 0#24) ∧
      stageMaxFifoBurst st ≤ bioFifoDepth) :=
  ⟨⟨c0_blep001_sram_imem_cert.1, c0_blep001_sram_imem_cert.2.1,
    c0_blep001_sram_imem_cert.2.2.2.1, c0_blep001_sram_imem_cert.2.2.2.2.2.2.1,
    c0_blep001_sram_imem_cert.2.2.2.2.2.2.2.2.1⟩,
   ⟨c1_blep001_cert.1, c1_blep001_cert.2.1, c1_blep001_cert.2.2.2.1, c1_rodata_const_KN4_exact.2⟩,
   ⟨c2_blep001_cert.1, c2_blep001_cert.2.1, c2_blep001_cert.2.2.2.1,
    c2_rodata_constants_exact.1, c2_rodata_constants_exact.2.1,
    c2_rodata_constants_exact.2.2.1, c2_rodata_constants_exact.2.2.2⟩,
   c0_kahn_stage_trace_cert.2.1,
   fun st => ⟨(p256_3core_daisy_chain_schedule_safe st).2.2.1,
     (p256_3core_daisy_chain_schedule_safe st).2.2.2.1,
     (p256_3core_daisy_chain_schedule_safe st).2.2.2.2⟩⟩

/-! ## 2. 51-Step 3-Core Startup Wave (`40 C0 + 5 C1 + 6 C2`) & Real Event Handshakes -/

/-- Exact 51-event `.coreStep`-only startup wave: 40 steps on C0, 5 on C1, 6 on C2. -/
def ecdsa3StartupWaveEvs (c0Clks c1Clks c2Clks : List (BitVec 30)) : List BioEvent :=
  (c0Clks.map fun clk => .coreStep 0 clk) ++ c12StartupWaveEvs c1Clks c2Clks

private theorem hostPushFifoWords_ext_filter (bio : BioSystem) (fid : FifoId)
    (ws : List (BitVec 32)) :
    (hostPushFifoWords bio fid ws).shared.extMem = bio.shared.extMem ∧
    (hostPushFifoWords bio fid ws).shared.filter = bio.shared.filter ∧
    (hostPushFifoWords bio fid ws).shared.eventBits = bio.shared.eventBits ∧
    (hostPushFifoWords bio fid ws).shared.fifoEvents = bio.shared.fifoEvents := by
  induction ws generalizing bio with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons w rest ih =>
    simpa [hostPushFifoWords, hostPushFifo, stepSystem, applyHostAction] using
      ih (hostPushFifo bio fid w)

private theorem feedP256Ecdsa3Inputs_props {inp : P256Ecdsa3Input} {bio0 : BioSystem}
    (hI : P256Ecdsa3ValidInput inp)
    (hR : CryptoBioReadyState 7#4 P256Ecdsa3ImemsLoaded bio0) :
    let s := feedP256Ecdsa3Inputs inp bio0
    (s.shared.fifos.get 0).entries = inp.1 ∧
    (s.shared.fifos.get 1).entries = inp.2.1 ∧
    (s.shared.fifos.get 2).entries = inp.2.2 ∧
    s.shared.fifos.get 3 = bio0.shared.fifos.get 3 ∧
    s.cores = bio0.cores ∧ s.coreEnabled = bio0.coreEnabled ∧
    s.shared.imems = bio0.shared.imems ∧
    s.shared.extMem = bio0.shared.extMem ∧ s.shared.filter = bio0.shared.filter := by
  have hE := hR.2.2.2.1
  have h0 := hostPushFifoWords_entries bio0 0 inp.1 (by
    rw [hE 0, hI.1]
    decide)
  let b1 := hostPushFifoWords bio0 0 inp.1
  have h1 := hostPushFifoWords_entries b1 1 inp.2.1 (by
    rw [h0.2.1 1 (by decide), hE 1, hI.2.1]
    decide)
  let b2 := hostPushFifoWords b1 1 inp.2.1
  have h2 := hostPushFifoWords_entries b2 2 inp.2.2 (by
    rw [h1.2.1 2 (by decide), h0.2.1 2 (by decide), hE 2, hI.2.2.1]
    decide)
  have hf0 := hostPushFifoWords_ext_filter bio0 0 inp.1
  have hf1 := hostPushFifoWords_ext_filter b1 1 inp.2.1
  have hf2 := hostPushFifoWords_ext_filter b2 2 inp.2.2
  have hF3 : ∀ (b : BioSystem) (fid : FifoId) (ws : List (BitVec 32)), fid ≠ 3 →
      (hostPushFifoWords b fid ws).shared.fifos.get 3 = b.shared.fifos.get 3 := by
    intro b fid ws hne
    induction ws generalizing b with
    | nil => rfl
    | cons w rest ih =>
      exact (ih _).trans (by simp [hostPushFifo, applyHostAction, Vec4.get_set_of_ne _ hne])
  refine ⟨?_, ?_, ?_, ?_,
    h2.2.2.1.trans (h1.2.2.1.trans h0.2.2.1),
    h2.2.2.2.1.trans (h1.2.2.2.1.trans h0.2.2.2.1),
    h2.2.2.2.2.trans (h1.2.2.2.2.trans h0.2.2.2.2),
    hf2.1.trans (hf1.1.trans hf0.1), hf2.2.1.trans (hf1.2.1.trans hf0.2.1)⟩
  · change ((hostPushFifoWords b2 2 inp.2.2).shared.fifos.get 0).entries = inp.1
    rw [h2.2.1 0 (by decide), h1.2.1 0 (by decide), h0.1, hE 0]
    rfl
  · change ((hostPushFifoWords b2 2 inp.2.2).shared.fifos.get 1).entries = inp.2.1
    rw [h2.2.1 1 (by decide), h1.1, h0.2.1 1 (by decide), hE 1]
    rfl
  · change ((hostPushFifoWords b2 2 inp.2.2).shared.fifos.get 2).entries = inp.2.2
    rw [h2.1, h1.2.1 2 (by decide), h0.2.1 2 (by decide), hE 2]
    rfl
  · exact (hF3 b2 2 inp.2.2 (by decide)).trans
      ((hF3 b1 1 inp.2.1 (by decide)).trans (hF3 bio0 0 inp.1 (by decide)))

/-- **Full 3-Core Reset Startup Wave (`51` `.coreStep`-only events: 40 C0 + 5 C1 + 6 C2):**
Composes `c0_startup_k_input_exec` + `c1_startup_to_wait_ev4` + `c2_startup_to_constN_push` on
`feedP256Ecdsa3Inputs inp bio0`, preserving `P256Ecdsa3ImemsLoaded` and `StateEq3` (Core 3
untouched!) with bit-for-bit identical 4-core `corePcTrace` across any secret inputs. -/
theorem ecdsa3_3core_startup_wave_exec
    {bio0 : BioSystem} {inp₁ inp₂ : P256Ecdsa3Input}
    (c0Clks c1Clks c2Clks : List (BitVec 30))
    (h0len : c0Clks.length = 40) (h1len : c1Clks.length = 5) (h2len : c2Clks.length = 6)
    (hI1 : P256Ecdsa3ValidInput inp₁) (hI2 : P256Ecdsa3ValidInput inp₂)
    (hR : CryptoBioReadyState 7#4 P256Ecdsa3ImemsLoaded bio0) :
    let evs := ecdsa3StartupWaveEvs c0Clks c1Clks c2Clks
    let s1 := feedP256Ecdsa3Inputs inp₁ bio0
    let s2 := feedP256Ecdsa3Inputs inp₂ bio0
    evs.length = 51 ∧
    (∀ ev ∈ evs, ∃ cid clk, ev = .coreStep cid clk) ∧
    (∃ s1', BioSystemSteps evs s1 s1' ∧
      P256Ecdsa3ImemsLoaded s1'.shared.imems ∧
      StateEq3 bio0 s1' ∧
      (s1'.cores.get 0).pc = 0x0800#32 ∧ (s1'.cores.get 0).trapped = false ∧
      (s1'.cores.get 1).pc = 0x089c#32 ∧ (s1'.cores.get 1).trapped = false ∧
      (s1'.cores.get 2).pc = 0x0866#32 ∧ (s1'.cores.get 2).trapped = false ∧
      c0ReadWordsImem (s1'.shared.imems.get 0) 0x0ee8#32 8 = inp₁.1) ∧
    (∀ cid : CoreId, corePcTrace cid s1 evs = corePcTrace cid s2 evs) := by
  rcases c1Clks with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | _⟩⟩⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at h1len <;> try omega
  rcases c2Clks with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at h2len <;> try omega
  have ⟨hEn, hAct, _, _, _, _, hIm0⟩ := hR
  have hA0 := hAct 0 (by decide)
  have hA1 := hAct 1 (by decide)
  have hA2 := hAct 2 (by decide)
  have mkAll : ∀ (inp : P256Ecdsa3Input), P256Ecdsa3ValidInput inp →
      let s := feedP256Ecdsa3Inputs inp bio0
      ∃ (s1 s2 s3 : BioSystem) (c0' c1' c2' : BioCoreState) (sh0' : BioSharedState)
        (ops0 : List BioIoOp),
        CoreIoExec 0 (s.cores.get 0) s.shared c0Clks c0' sh0' ops0 c0StartupKInputPcs ∧
        s1 = { s with cores := s.cores.set 0 c0', shared := sh0' } ∧
        CoreIoExec 1 (s1.cores.get 1) s1.shared [a0, a1, a2, a3, a4] c1' s1.shared []
          [0x0000#32, 0x0004#32, 0x0976#32, 0x0978#32, 0x097a#32] ∧
        s2 = { s1 with cores := s1.cores.set 1 c1' } ∧
        CoreIoExec 2 (s2.cores.get 2) s2.shared [b0, b1, b2, b3, b4, b5] c2' s2.shared []
          [0x0000#32, 0x0004#32, 0x085c#32, 0x085e#32, 0x0860#32, 0x0864#32] ∧
        s3 = { s2 with cores := s2.cores.set 2 c2' } ∧
        P256Ecdsa3ImemsLoaded s3.shared.imems ∧ StateEq3 bio0 s3 ∧
        (s3.cores.get 0).pc = 0x0800#32 ∧ (s3.cores.get 0).trapped = false ∧
        (s3.cores.get 1).pc = 0x089c#32 ∧ (s3.cores.get 1).trapped = false ∧
        (s3.cores.get 2).pc = 0x0866#32 ∧ (s3.cores.get 2).trapped = false ∧
        c0ReadWordsImem (s3.shared.imems.get 0) 0x0ee8#32 8 = inp.1 ∧
        s.coreEnabled.get 0 = true ∧ s1.coreEnabled.get 1 = true ∧ s2.coreEnabled.get 2 = true ∧
        c0'.pc = 0x0800#32 ∧ c1'.pc = 0x089c#32 ∧ c2'.pc = 0x0866#32 := by
    intro inp hI
    have hF := feedP256Ecdsa3Inputs_props hI hR
    let s := feedP256Ecdsa3Inputs inp bio0
    have hSim : s.shared.imems = bio0.shared.imems := hF.2.2.2.2.2.2.1
    have hSc : s.cores = bio0.cores := hF.2.2.2.2.1
    have hSe : s.coreEnabled = bio0.coreEnabled := hF.2.2.2.2.2.1
    have hSf3 : s.shared.fifos.get 3 = bio0.shared.fifos.get 3 := hF.2.2.2.1
    have hload0 : C0ImemLoaded (s.shared.imems.get 0) :=
      (c0ImemLoaded_iff_imemMatches _).mpr (hSim ▸ hIm0.1)
    have hF0 : (s.shared.fifos.get 0).entries = inp.1 ++ [] := by simp [s, hF.1]
    obtain ⟨hIo0, hLoad0', hRd0⟩ := c0_startup_k_input_exec inp.1 c0Clks hI.1 h0len hload0
      (hSc ▸ hA0.2.1) (hSc ▸ hA0.2.2.1) (hSc ▸ hA0.1) hF0
    let hne : inp.1 ≠ [] := fun h => by
      have h0 := hI.1
      rw [h] at h0
      cases h0
    let clkId := (BitVec.ofNat 2 0) ++ c0Clks[39]'(by omega)
    let sc0 := s.cores.get 0
    let sr0 := sc0.regs
    let c0' : BioCoreState :=
      { sc0 with
        pc := 0x0800#32
        regs :=
          { sr0 with
            X1 := 0x07fe#32, X2 := 0x0ee8#32, X10 := 0x0f08#32, X12 := 0#32, X13 := clkId } }
    let sh0' : BioSharedState :=
      { s.shared with
        fifos := s.shared.fifos.set 0 { entries := [], lastRead := inp.1.getLast hne }
        imems := s.shared.imems.set 0 (c0WriteWordsImem (s.shared.imems.get 0) 0x0ee8#32 inp.1) }
    let s1 : BioSystem := { s with cores := s.cores.set 0 c0', shared := sh0' }
    have hload1 : C1ImemLoaded s1.shared.imems := by
      change ImemMatchesImage (sh0'.imems.get 1) p256_3core_c1
      rw [show sh0'.imems.get 1 = s.shared.imems.get 1 from
        Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 1) _, hSim]
      exact hIm0.2.1
    have hIo1 := c1_startup_to_wait_ev4 (c := s1.cores.get 1) (sh := s1.shared)
      a0 a1 a2 a3 a4 hload1
      (by simp [s1, Vec4.get_set_of_ne, hSc, hA1.2.1])
      (by simp [s1, Vec4.get_set_of_ne, hSc, hA1.2.2.1])
      (by simp [s1, Vec4.get_set_of_ne, hSc, hA1.1])
    let sc1 := s1.cores.get 1
    let r1 := ((((sc1.regs.set .x2 0x1000#32).set .x2 0x0ed0#32).set .x10 16#32).set .x1 0x097c#32)
    let c1' : BioCoreState := { sc1 with pc := 0x089c#32, regs := r1 }
    let s2 : BioSystem := { s1 with cores := s1.cores.set 1 c1' }
    have hload2 : C2ImemLoaded s2.shared.imems := by
      change ImemMatchesImage (sh0'.imems.get 2) p256_3core_c2
      rw [show sh0'.imems.get 2 = s.shared.imems.get 2 from
        Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 2) _, hSim]
      exact hIm0.2.2
    have hIo2 := c2_startup_to_constN_push (c := s2.cores.get 2) (sh := s2.shared)
      b0 b1 b2 b3 b4 b5 hload2
      (by simp [s2, s1, Vec4.get_set_of_ne, hSc, hA2.2.1])
      (by simp [s2, s1, Vec4.get_set_of_ne, hSc, hA2.2.2.1])
      (by simp [s2, s1, Vec4.get_set_of_ne, hSc, hA2.1])
    let sc2 := s2.cores.get 2
    let r2 := (((((sc2.regs.set .x2 0x1000#32).set .x2 0x0ea0#32).set
        .x10 0x1000#32).set .x10 0x0a48#32).set .x12 8#32)
    let c2' : BioCoreState := { sc2 with pc := 0x0866#32, regs := r2 }
    let s3 : BioSystem := { s2 with cores := s2.cores.set 2 c2' }
    refine ⟨s1, s2, s3, c0', c1', c2', sh0', _, hIo0, rfl, hIo1, rfl, hIo2, rfl,
      ⟨(c0ImemLoaded_iff_imemMatches _).mp hLoad0', hload1, hload2⟩,
      ⟨by simp [s3, s2, s1, Vec4.get_set_of_ne, hSc],
       by simp [s3, s2, s1, hSe],
       by simp [s3, s2, s1, sh0', Vec4.get_set_of_ne, hSim],
       by simp [s3, s2, s1, sh0', Vec4.get_set_of_ne, hSf3],
       hF.2.2.2.2.2.2.2.1.symm, hF.2.2.2.2.2.2.2.2.symm⟩,
      by simp [s3, s2, s1, c0', Vec4.get_set_of_ne, Vec4.get_set_same],
      by simp [s3, s2, s1, c0', sc0, Vec4.get_set_of_ne, Vec4.get_set_same, hSc, hA0.2.1],
      by simp [s3, s2, c1', Vec4.get_set_of_ne, Vec4.get_set_same],
      by simp [s3, s2, s1, c1', sc1, Vec4.get_set_of_ne, Vec4.get_set_same, hSc, hA1.2.1],
      by simp [s3, c2', Vec4.get_set_same],
      by simp [s3, s2, s1, c2', sc2, Vec4.get_set_of_ne, Vec4.get_set_same, hSc, hA2.2.1],
      hRd0,
      by
        rw [hSe, hEn 0]
        decide,
      by
        change s.coreEnabled.get 1 = true
        rw [hSe, hEn 1]
        decide,
      by
        change s.coreEnabled.get 2 = true
        rw [hSe, hEn 2]
        decide,
      rfl, rfl, rfl⟩
  obtain ⟨s1a, s2a, s3a, c0a, c1a, c2a, sh0a, _, hIo0a, hs1a, hIo1a, hs2a, hIo2a, hs3a,
    hIm3a, hSt3a, hpc0, hnt0, hpc1, hnt1, hpc2, hnt2, hRd, he0a, he1a, he2a,
    hc0pa, hc1pa, hc2pa⟩ := mkAll inp₁ hI1
  obtain ⟨s1b, s2b, s3b, c0b, c1b, c2b, sh0b, _, hIo0b, hs1b, hIo1b, hs2b, hIo2b, hs3b,
    _, _, _, _, _, _, _, _, _, he0b, he1b, he2b, hc0pb, hc1pb, hc2pb⟩ := mkAll inp₂ hI2
  let hw0a := coreIoExec_to_waveStep he0a hIo0a
  let hw1a := coreIoExec_to_waveStep he1a hIo1a
  let hw2a := coreIoExec_to_waveStep he2a hIo2a
  let hw0b := coreIoExec_to_waveStep he0b hIo0b
  let hw1b := coreIoExec_to_waveStep he1b hIo1b
  let hw2b := coreIoExec_to_waveStep he2b hIo2b
  have hSteps : BioSystemSteps
      (ecdsa3StartupWaveEvs c0Clks [a0, a1, a2, a3, a4] [b0, b1, b2, b3, b4, b5])
      (feedP256Ecdsa3Inputs inp₁ bio0) s3a := by
    have h01 := bioSystemSteps_append hw0a.steps (by
      rw [← hs1a]
      exact hw1a.steps)
    have h012 := bioSystemSteps_append h01 (by
      rw [← hs2a]
      exact hw2a.steps)
    simpa [ecdsa3StartupWaveEvs, c12StartupWaveEvs, hw0a, hw1a, hw2a,
      coreIoExec_to_waveStep, List.append_assoc, hs3a] using h012
  have hPcsInit : AllCorePcsEq (feedP256Ecdsa3Inputs inp₁ bio0) (feedP256Ecdsa3Inputs inp₂ bio0) :=
    fun cid => by
      rw [(feedP256Ecdsa3Inputs_props hI1 hR).2.2.2.2.1,
        (feedP256Ecdsa3Inputs_props hI2 hR).2.2.2.2.1]
  have hCt0 := coreIoExec_wave_pc_ct hPcsInit he0a he0b hIo0a hIo0b (hc0pa.trans hc0pb.symm)
  have hCt1 := coreIoExec_wave_pc_ct (by
    rw [hs1a, hs1b]
    exact hCt0.2) he1a he1b hIo1a hIo1b (hc1pa.trans hc1pb.symm)
  have hCt2 := coreIoExec_wave_pc_ct (by
    rw [hs2a, hs2b]
    exact hCt1.2) he2a he2b hIo2a hIo2b (hc2pa.trans hc2pb.symm)
  have hCt12 : ∀ cid, corePcTrace cid s1a (hw1a.evs ++ hw2a.evs) =
      corePcTrace cid s1b (hw1b.evs ++ hw2b.evs) := fun cid =>
    corePcTrace_append_eq hw1a.steps hw1b.steps (hCt1.1 cid) (by
      rw [← hs2a, ← hs2b]
      exact hCt2.1 cid)
  have hEvLen : (ecdsa3StartupWaveEvs c0Clks [a0, a1, a2, a3, a4] [b0, b1, b2, b3, b4, b5]).length =
      51 := by simp [ecdsa3StartupWaveEvs, c12StartupWaveEvs, h0len]
  have hEvCore : ∀ ev ∈ ecdsa3StartupWaveEvs c0Clks [a0, a1, a2, a3, a4] [b0, b1, b2, b3, b4, b5],
      ∃ cid clk, ev = .coreStep cid clk := by
    intro ev he
    simp only [ecdsa3StartupWaveEvs, c12StartupWaveEvs, List.mem_append, List.mem_map] at he
    rcases he with ⟨clk, _, rfl⟩ | ⟨clk, _, rfl⟩ | ⟨clk, _, rfl⟩
    · exact ⟨0, clk, rfl⟩
    · exact ⟨1, clk, rfl⟩
    · exact ⟨2, clk, rfl⟩
  refine ⟨hEvLen, hEvCore, ⟨s3a, hSteps, hIm3a, hSt3a, hpc0, hnt0, hpc1, hnt1, hpc2, hnt2, hRd⟩,
    fun cid => ?_⟩
  have hComb := corePcTrace_append_eq hw0a.steps hw0b.steps (hCt0.1 cid) (by
    rw [← hs1a, ← hs1b]
    exact hCt12 cid)
  simpa [ecdsa3StartupWaveEvs, c12StartupWaveEvs, hw0a, hw1a, hw2a, hw0b, hw1b, hw2b,
    coreIoExec_to_waveStep, List.append_assoc] using hComb

/-- **Real Binary 3-Core Kahn Event Handshakes (`C2→C0 ev0`, `C0→C1 ev4`, `C0→C2 ev2`):**
Executes real linked-binary event-signal + event-wait pairs across Cores `0, 1, 2` on `BioSystem`,
preserving `P256Ecdsa3ImemsLoaded` and `StateEq3`. -/
theorem ecdsa3_kahn_event_handshakes
    (sys : BioSystem) (hIm : P256Ecdsa3ImemsLoaded sys.shared.imems)
    (hen0 : sys.coreEnabled.get 0 = true) (hen1 : sys.coreEnabled.get 1 = true)
    (hen2 : sys.coreEnabled.get 2 = true) :
    ((sys.cores.get 2).trapped = false → (sys.cores.get 2).pendingWb = none →
     (sys.cores.get 2).pc = 0x0882#32 →
     (sys.cores.get 0).trapped = false → (sys.cores.get 0).pendingWb = none →
     (sys.cores.get 0).pc = 0x07c4#32 → (sys.cores.get 0).regs.get .x13 = 1#32 →
     ∀ c2a c2b c0a c0b c0c c0d : BitVec 30,
       ∃ s', BioSystemSteps
         [.coreStep 2 c2a, .coreStep 2 c2b, .coreStep 0 c0a, .coreStep 0 c0b,
          .coreStep 0 c0c, .coreStep 0 c0d] sys s' ∧
         (s'.cores.get 2).pc = 0x0886#32 ∧
         (s'.cores.get 0).pc = (sys.cores.get 0).regs.get .x1 &&& ~~~1#32 ∧
         P256Ecdsa3ImemsLoaded s'.shared.imems ∧ StateEq3 sys s') ∧
    ((sys.cores.get 0).trapped = false → (sys.cores.get 0).pendingWb = none →
     (sys.cores.get 0).pc = 0x0890#32 →
     (sys.cores.get 1).trapped = false → (sys.cores.get 1).pendingWb = none →
     (sys.cores.get 1).pc = 0x089c#32 → (sys.cores.get 1).regs.get .x10 = 16#32 →
     ∀ c0a c0b c1a c1b c1c c1d : BitVec 30,
       ∃ s', BioSystemSteps
         [.coreStep 0 c0a, .coreStep 0 c0b, .coreStep 1 c1a, .coreStep 1 c1b,
          .coreStep 1 c1c, .coreStep 1 c1d] sys s' ∧
         (s'.cores.get 0).pc = 0x0894#32 ∧
         (s'.cores.get 1).pc = (sys.cores.get 1).regs.get .x1 &&& ~~~1#32 ∧
         P256Ecdsa3ImemsLoaded s'.shared.imems ∧ StateEq3 sys s') ∧
    ((sys.cores.get 0).trapped = false → (sys.cores.get 0).pendingWb = none →
     (sys.cores.get 0).pc = 0x0a0c#32 →
     (sys.cores.get 2).trapped = false → (sys.cores.get 2).pendingWb = none →
     (sys.cores.get 2).pc = 0x0958#32 →
     ∀ c0a c0b c2a c2b c2c c2d : BitVec 30,
       ∃ s', BioSystemSteps
         [.coreStep 0 c0a, .coreStep 0 c0b, .coreStep 2 c2a, .coreStep 2 c2b,
          .coreStep 2 c2c, .coreStep 2 c2d] sys s' ∧
         (s'.cores.get 0).pc = 0x0a10#32 ∧
         (s'.cores.get 2).pc = 0x0960#32 ∧
         P256Ecdsa3ImemsLoaded s'.shared.imems ∧ StateEq3 sys s') := by
  have hload0 : C0ImemLoaded (sys.shared.imems.get 0) :=
    (c0ImemLoaded_iff_imemMatches _).mpr hIm.1
  refine ⟨fun hnt2 hnp2 hpc2 hnt0 hnp0 hpc0 hx13 c2a c2b c0a c0b c0c c0d => ?_,
    fun hnt0 hnp0 hpc0 hnt1 hnp1 hpc1 hx10 c0a c0b c1a c1b c1c c1d => ?_,
    fun hnt0 hnp0 hpc0 hnt2 hnp2 hpc2 c0a c0b c2a c2b c2c c2d => ?_⟩
  · have hS2 := c2_signal_ev0_exec c2a c2b hIm.2.2 hnt2 hnp2 hpc2
    let hw2 := coreIoExec_to_waveStep hen2 hS2
    let sh1 : BioSharedState := { sys.shared with eventBits := sys.shared.eventBits ||| 1#24 }
    let sc2 := sys.cores.get 2
    let s1 : BioSystem :=
      { sys with
        cores := sys.cores.set 2 { sc2 with pc := 0x0886#32, regs := sc2.regs.set .x13 1#32 }
        shared := sh1 }
    have hready0 : (1#32 &&& sh1.aggregatedEvents) ≠ 0#32 := by
      simpa [sh1, eventBitMask24, eventBitMask32, applyBioIoOp] using
        evSet_enables_evWait sys.shared ⟨0, by decide⟩
    have hS0 := c0_wait_ev_exec (c := s1.cores.get 0) (sh := sh1) c0a c0b c0c c0d hload0
      (by simp [s1, Vec4.get_set_of_ne, hnt0]) (by simp [s1, Vec4.get_set_of_ne, hnp0])
      (by simp [s1, Vec4.get_set_of_ne, hpc0])
      (Or.inr (by simpa [s1, Vec4.get_set_of_ne, hx13] using hready0))
    let hw0 := coreIoExec_to_waveStep (sys := s1) (by exact hen0) hS0
    refine ⟨_, bioSystemSteps_append hw2.steps hw0.steps,
      by simp [s1, Vec4.get_set_of_ne, Vec4.get_set_same],
      by simp [s1, Vec4.get_set_of_ne, Vec4.get_set_same],
      hIm, ⟨by simp [s1, Vec4.get_set_of_ne], rfl, rfl, rfl, rfl, rfl⟩⟩
  · have hS0 := (c0_signal_ev_exec c0a c0b hload0 hnt0 hnp0).1 hpc0
    let hw0 := coreIoExec_to_waveStep hen0 hS0
    let sh1 : BioSharedState := { sys.shared with eventBits := sys.shared.eventBits ||| 16#24 }
    let sc0 := sys.cores.get 0
    let s1 : BioSystem :=
      { sys with
        cores := sys.cores.set 0 { sc0 with pc := 0x0894#32, regs := sc0.regs.set .x13 16#32 }
        shared := sh1 }
    have hready1 : (16#32 &&& sh1.aggregatedEvents) ≠ 0#32 := by
      simpa [sh1, eventBitMask24, eventBitMask32, applyBioIoOp] using
        evSet_enables_evWait sys.shared ⟨4, by decide⟩
    have hS1 := c1_wait_ev_exec (c := s1.cores.get 1) (sh := sh1) c1a c1b c1c c1d hIm.2.1
      (by simp [s1, Vec4.get_set_of_ne, hnt1]) (by simp [s1, Vec4.get_set_of_ne, hnp1])
      (by simp [s1, Vec4.get_set_of_ne, hpc1])
      (Or.inr (by simpa [s1, Vec4.get_set_of_ne, hx10] using hready1))
    let hw1 := coreIoExec_to_waveStep (sys := s1) (by exact hen1) hS1
    refine ⟨_, bioSystemSteps_append hw0.steps hw1.steps,
      by simp [s1, Vec4.get_set_of_ne, Vec4.get_set_same],
      by simp [s1, Vec4.get_set_of_ne, Vec4.get_set_same],
      hIm, ⟨by simp [s1, Vec4.get_set_of_ne], rfl, rfl, rfl, rfl, rfl⟩⟩
  · have hS0 := (c0_signal_ev_exec c0a c0b hload0 hnt0 hnp0).2.2.2.2 hpc0
    let hw0 := coreIoExec_to_waveStep hen0 hS0
    let sh1 : BioSharedState := { sys.shared with eventBits := sys.shared.eventBits ||| 4#24 }
    let sc0 := sys.cores.get 0
    let s1 : BioSystem :=
      { sys with
        cores := sys.cores.set 0 { sc0 with pc := 0x0a10#32, regs := sc0.regs.set .x13 4#32 }
        shared := sh1 }
    have hready2 : (4#32 &&& sh1.aggregatedEvents) ≠ 0#32 := by
      simpa [sh1, eventBitMask24, eventBitMask32, applyBioIoOp] using
        evSet_enables_evWait sys.shared ⟨2, by decide⟩
    have hS2 := c2_wait_ev2_exec (c := s1.cores.get 2) (sh := sh1) c2a c2b c2c c2d hIm.2.2
      (by simp [s1, Vec4.get_set_of_ne, hnt2]) (by simp [s1, Vec4.get_set_of_ne, hnp2])
      (by simp [s1, Vec4.get_set_of_ne, hpc2]) hready2
    let hw2 := coreIoExec_to_waveStep (sys := s1) (by exact hen2) hS2
    refine ⟨_, bioSystemSteps_append hw0.steps hw2.steps,
      by simp [s1, Vec4.get_set_of_ne, Vec4.get_set_same],
      by simp [s1, Vec4.get_set_same],
      hIm, ⟨by simp [s1, Vec4.get_set_of_ne], rfl, rfl, rfl, rfl, rfl⟩⟩

/-! ## 3. End-to-End P-256 ECDSA Cryptographic Correctness (`k·G`, FIPS 186-4, & `OnlineS`) -/

/-- **End-to-End 3-Core P-256 ECDSA Cryptographic Correctness + `OnlineS` & FIPS 186-4 Bridge:**
Connects 3-core comb `k·G`, SafeGCD `ZZ⁻¹ mod p256` + affine `x_R`, SafeGCD `k⁻¹ mod n256`
(using Core 2's verified `.rodata` constants), `BoringSsl.Ref.ecdsaP256SignFixedWithNonce`
(FIPS 186-4 §4.1.3), and `P256.OnlineS.EndToEnd.onlineSExpectedOut` (`p256_1core_online_s`). -/
theorem ecdsa3_crypto_math_e2e
    {k d X ZZ : Nat} {digest32 : List UInt8}
    (hdig : digest32.length = 32)
    (hk1 : 1 ≤ k) (hk_lt : k < n256)
    (hd1 : 1 ≤ d) (hd_lt : d < n256)
    (hZZ : ZZ % p256 ≠ 0) :
    let k' := oddAdjustN256 k
    let b := combBits 256 k'
    let z := digestToScalarP256 digest32
    (k' % 2 = 1 ∧ 1 ≤ k' ∧ k' < n256 ∧
      combSliceScalar b 0 11 + combSliceScalar b 88 11 + combSliceScalar b 176 10 = (k' : Int)) ∧
    (∀ dk fk gk mat,
      divstep2Iter safeGcdSteps600 1 (p256 : Int) ((toMont ZZ : Nat) : Int) = (dk, fk, gk, mat) →
      let dOut : Nat := ((fk * mat.v * (constE0SgPZz : Int)).emod (p256 : Int)).toNat
      (fk = 1 ∨ fk = -1) ∧ gk = 0 ∧ dOut < p256 ∧
      (ZZ * dOut) % p256 = 1 ∧ montMul (toMont X) dOut = (X * dOut) % p256) ∧
    (∀ r dk fk gk mat,
      divstep2Iter safeGcdSteps600 1 (ecdsa3WordsVal c2ConstNWords : Int) (k : Int) =
        (dk, fk, gk, mat) →
      let kInvM : Nat :=
        ((fk * mat.v * (ecdsa3WordsVal c2ConstE0SgNWords : Int)).emod
          (ecdsa3WordsVal c2ConstNWords : Int)).toNat
      let kInv : Nat := ordFromMont kInvM
      let dM := ordMontMul d (ecdsa3WordsVal c2ConstR2NWords)
      let s3c := ordMontMul ((z + ordMontMul r dM) % ecdsa3WordsVal c2ConstNWords) kInvM
      (fk = 1 ∨ fk = -1) ∧ gk = 0 ∧ kInv < n256 ∧ (k * kInv) % n256 = 1 ∧
      s3c = ((z + r * d) * kInv) % n256 ∧
      (r < n256 → z < 2 ^ 256 →
        onlineSExpectedOut (natToWords32 8 r, natToWords32 8 d, natToWords32 8 z,
          natToWords32 8 kInv) = natToWords32 8 s3c) ∧
      ((ecdsaJacScalarMul k (ecdsaJacOfAff Gx Gy)).Z % p256 ≠ 0 →
       r = (jacToAffPair (ecdsaJacScalarMul k (ecdsaJacOfAff Gx Gy))).1 % n256 →
       1 ≤ r → r < n256 → 1 ≤ s3c → s3c < n256 →
       ecdsaP256SignFixedWithNonce (ecdsaNatToBe32 d) digest32 (ecdsaNatToBe32 k) =
         some (ecdsaNatToBe32 r ++ ecdsaNatToBe32 s3c))) := by
  have hodd := oddAdjustN256_spec hk1 hk_lt
  have h3 := p256_3core_ecdsa_math_e2e (X := X) (z := digestToScalarP256 digest32) (d := d)
    hk1 hk_lt hZZ
  have hc2 := c2_rodata_constants_exact
  refine ⟨⟨hodd.1, hodd.2.1, hodd.2.2.1, h3.1⟩, h3.2.1, fun r dk fk gk mat hiter => ?_⟩
  rw [hc2.2.2.2] at hiter
  dsimp only
  rw [hc2.2.1, hc2.2.2.1, hc2.2.2.2]
  obtain ⟨hfk, hgk, hinv, hs3c⟩ := h3.2.2 r dk fk gk mat hiter
  have hkInvLt : ordFromMont ((fk * mat.v * (constE0SgN : Int)).emod (n256 : Int)).toNat < n256 :=
    Nat.mod_lt _ n256_pos
  refine ⟨hfk, hgk, hkInvLt, hinv, hs3c, fun hrLt hzLt => ?_,
    fun hrZ hrEq hr1 hrn hs1 hsn => ?_⟩
  · unfold onlineSExpectedOut
    rw [onlineSWordsVal_natToWords32 8 r (Nat.lt_trans hrLt n256_lt_pow256),
      onlineSWordsVal_natToWords32 8 d (Nat.lt_trans hd_lt n256_lt_pow256),
      onlineSWordsVal_natToWords32 8 _ hzLt,
      onlineSWordsVal_natToWords32 8 _ (Nat.lt_trans hkInvLt n256_lt_pow256),
      hs3c, Nat.mul_comm]
  · exact bio_ecdsa_sign_eq_bssl_ref hdig hd1 hd_lt hk1 hk_lt hrZ hrEq hr1 hrn hkInvLt hinv
      (by rw [hs3c, Nat.mul_comm]) hs1 hsn

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio
