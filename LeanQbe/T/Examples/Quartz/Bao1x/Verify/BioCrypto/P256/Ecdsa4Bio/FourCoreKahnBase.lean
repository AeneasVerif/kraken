/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective.BioCryptoContract
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.MultiCoreKahn
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.CoreFairLiveness
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.ImageDataP256
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.StaticCertsMulti
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.P256Math
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr.MathBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core2Driver
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core3Driver
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core0Driver
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core1Driver
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core1BootWave

/-!
# 4-Core NIST P-256 ECDSA Static Certs, Kahn Protocol, Boot Wave, & FIPS 186-5 Math
(`P256.Ecdsa4Bio.FourCoreKahnBase`)

**ZERO-Kraken-TCB** base layer for the flagship 4-core Baochip-1x NIST P-256 ECDSA Sign
composition (`p256_4core_c{0,1,2,3}`):
1. Pure architectural definitions (`ecdsa4BioImg`, `Ecdsa4BioImemsLoaded`, `Ecdsa4BioValidInput`,
   `feedEcdsa4BioInputs`, `Ecdsa4BioTerminated`).
2. Unified 4-core static, 4 KiB SRAM, & `BLEP-001` certificate (`p256_4core_all4_static_cert`).
3. 20-stage totally-ordered Kahn protocol safety (`ecdsa4bio_kahn_protocol_safe`).
4. Constructive `.coreStep`-only 4-core Boot + Causal `ev0 → ev4` Handshake executing ALL 4 linked
   binaries from hardware reset `pc = 0#32` with 4-core `corePcTrace` CT
   (`ecdsa4bio_boot_4core_wave`).
5. End-to-end 4-core FIPS 186-4 / FIPS 186-5 & `BoringSsl.Ref` mathematical correctness
   (`ecdsa4bio_fips186_math_e2e`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio

open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C0
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C1
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

/-! ## 1. Zero-Kraken-TCB 4-Core Architecture & Input/Output Specification -/

/-- The 4 finalized zero-overlay Baochip-1x 4-BIO NIST P-256 ECDSA Sign firmware images. -/
def ecdsa4BioImg : CoreId → BioCryptoImage
  | ⟨0, _⟩ => p256_4core_c0
  | ⟨1, _⟩ => p256_4core_c1
  | ⟨2, _⟩ => p256_4core_c2
  | ⟨3, _⟩ => p256_4core_c3

/-- All 4 BIO core IMEMs hold the exact linked `p256_4core_c{0,1,2,3}` firmware binaries. -/
def Ecdsa4BioImemsLoaded (imems : Vec4 Imem) : Prop :=
  ∀ cid : CoreId, ImemMatchesImage (imems.get cid) (ecdsa4BioImg cid)

/-- Little-endian radix-`2^32` natural number decoded from a list of 32-bit words. -/
def ecdsa4BioWordsVal : List (BitVec 32) → Nat
  | [] => 0
  | w :: ws => w.toNat + 2 ^ 32 * ecdsa4BioWordsVal ws

/-- Little-endian `n`-word 32-bit encoding of natural number `x`. -/
def ecdsa4BioNatToWords32 : Nat → Nat → List (BitVec 32)
  | 0, _ => []
  | n + 1, x => BitVec.ofNat 32 x :: ecdsa4BioNatToWords32 n (x / 2 ^ 32)

/-- Input triple `(kW, dW, zW)` for 4-core NIST P-256 ECDSA Sign (8 LE 32-bit words each):
secret nonce `k`, secret private key `d`, and 256-bit message digest `z`. -/
abbrev Ecdsa4BioInput := List (BitVec 32) × List (BitVec 32) × List (BitVec 32)

/-- Valid 4-core ECDSA Sign input: 8 words each, `1 ≤ k < n256`, `1 ≤ d < n256`, arbitrary `z`. -/
def Ecdsa4BioValidInput (inp : Ecdsa4BioInput) : Prop :=
  inp.1.length = 8 ∧ inp.2.1.length = 8 ∧ inp.2.2.length = 8 ∧
  1 ≤ ecdsa4BioWordsVal inp.1 ∧ ecdsa4BioWordsVal inp.1 < n256 ∧
  1 ≤ ecdsa4BioWordsVal inp.2.1 ∧ ecdsa4BioWordsVal inp.2.1 < n256

/-- Host FIFO input feeder for `p256_4core`: `k → FIFO0`, `d → FIFO1`, `z → FIFO2` (`FIFO3 = []`).
-/
def feedEcdsa4BioInputs (inp : Ecdsa4BioInput) (bio : BioSystem) : BioSystem :=
  hostPushFifoWords
    (hostPushFifoWords
      (hostPushFifoWords bio ⟨0, by decide⟩ inp.1)
      ⟨1, by decide⟩ inp.2.1)
    ⟨2, by decide⟩ inp.2.2

/-- Clean 4-core terminated state: Core 0 intentionally halted at `0x0a42` (`trapped = true`),
and auxiliary Cores 1, 2, 3 cleanly parked (`trapped = false`) at `0x0a04`, `0x09fc`, `0x0a48`. -/
def Ecdsa4BioTerminated (bio : BioSystem) : Prop :=
  (bio.cores.get 0).trapped = true ∧ (bio.cores.get 0).pc = 0x0a42#32 ∧
  (bio.cores.get 1).trapped = false ∧ (bio.cores.get 1).pc = 0x0a04#32 ∧
  (bio.cores.get 2).trapped = false ∧ (bio.cores.get 2).pc = 0x09fc#32 ∧
  (bio.cores.get 3).trapped = false ∧ (bio.cores.get 3).pc = 0x0a48#32

theorem ecdsa4Bio_coreId_cases (cid : CoreId) :
    cid = 0 ∨ cid = 1 ∨ cid = 2 ∨ cid = 3 := by
  rcases cid with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact .inl rfl
  | 1, _ => exact .inr (.inl rfl)
  | 2, _ => exact .inr (.inr (.inl rfl))
  | 3, _ => exact .inr (.inr (.inr rfl))

theorem ecdsa4BioWordsVal_eq_c2 (ws : List (BitVec 32)) :
    ecdsa4BioWordsVal ws = c2WordsVal ws := by
  induction ws with
  | nil => rfl
  | cons w rest ih => simp [ecdsa4BioWordsVal, c2WordsVal, ih]

theorem ecdsa4BioWordsVal_eq_c3 (ws : List (BitVec 32)) :
    ecdsa4BioWordsVal ws = c3WordsVal ws := by
  induction ws with
  | nil => rfl
  | cons w rest ih => simp [ecdsa4BioWordsVal, c3WordsVal, ih]

theorem ecdsa4BioNatToWords32_length (n x : Nat) : (ecdsa4BioNatToWords32 n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih => simp [ecdsa4BioNatToWords32, ih]

theorem ecdsa4BioWordsVal_natToWords32 (n x : Nat) (hx : x < 2 ^ (32 * n)) :
    ecdsa4BioWordsVal (ecdsa4BioNatToWords32 n x) = x := by
  induction n generalizing x with
  | zero =>
    simp [ecdsa4BioNatToWords32, ecdsa4BioWordsVal]
    omega
  | succ k ih =>
    simp only [ecdsa4BioNatToWords32, ecdsa4BioWordsVal, BitVec.toNat_ofNat]
    have hpow : 2 ^ (32 * (k + 1)) = 2 ^ 32 * 2 ^ (32 * k) := by
      rw [show 32 * (k + 1) = 32 + 32 * k by omega, Nat.pow_add]
    rw [ih (x / 2 ^ 32) (by omega)]
    omega

theorem ecdsa4Bio_evBit_ready {sh : BioSharedState} {m : BitVec 32} {e : BitVec 24}
    (hev : sh.eventBits = e) (hne : (m &&& (0#8 ++ e)) ≠ 0#32) :
    (m &&& sh.aggregatedEvents) ≠ 0#32 := by
  intro h0
  apply hne
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  have hg := congrArg (fun v : BitVec 32 => v.getLsbD i) h0
  unfold BioSharedState.aggregatedEvents at hg
  rw [hev] at hg
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_append, BitVec.getLsbD_zero] at hg ⊢
  by_cases h24 : i < 24
  · simpa [h24] using hg
  · simp [h24]

theorem ecdsa4Bio_coreIoExec_head_pc {cid : CoreId} {c c' : BioCoreState}
    {sh sh' : BioSharedState} {clk : BitVec 30} {clks : List (BitVec 30)}
    {ops : List BioIoOp} {pc0 : BitVec 32} {rest : List (BitVec 32)}
    (h : CoreIoExec cid c sh (clk :: clks) c' sh' ops (pc0 :: rest)) :
    c.pc = pc0 ∧ c.trapped = false :=
  ⟨h.pcs_at 0 (by simp), (h.prefix_safe 0 (by simp)).1⟩

/-! ## 2. Unified 4-Core Static, 4 KiB SRAM, & `BLEP-001` Certificate -/

/-- **Unified 4-Core Static, 4 KiB SRAM, & `BLEP-001` Certificate (`p256_4core_all4_static_cert`,
ZERO Kraken TCB):**
All 4 linked `p256_4core_c{0,1,2,3}` firmware images pass `checkP256CryptoImage`, Tier-2
`checkBioHalfwords`, strict `BLEP-001` raw errata validation (`blep001_total = 0`), text-region
checks, exact `.text`/`.rodata` lengths, 4 KiB SRAM fit (`imageBytes + peakStackBytes ≤ 4096`),
and 4-byte `.rodata`/image alignment. -/
theorem p256_4core_all4_static_cert (cid : CoreId) :
    let img := ecdsa4BioImg cid
    checkP256CryptoImage img = true ∧
    checkBioHalfwords img.execHalfwords = true ∧
    checkBlep001RawHalfwords img.execHalfwords = true ∧
    img.textRegions.all checkP256TextRegion = true ∧
    img.textHalfwords.length * 2 = img.textBytes ∧
    img.rodataWords.length * 4 = ((img.rodataBytes + 3) / 4) * 4 ∧
    img.imageBytes + img.peakStackBytes ≤ 4096 ∧
    img.rodataBase % 4 = 0 ∧
    img.imageBytes % 4 = 0 := by
  have hcert : checkP256CryptoImage (ecdsa4BioImg cid) = true := by
    rcases ecdsa4Bio_coreId_cases cid with rfl | rfl | rfl | rfl
    · exact p256_4core_c0_cert
    · exact p256_4core_c1_cert
    · exact p256_4core_c2_cert
    · exact p256_4core_c3_cert
  exact ⟨hcert, checkP256CryptoImage_sound (ecdsa4BioImg cid) hcert⟩

/-! ## 3. 20-Stage Totally-Ordered 4-Core Kahn Protocol Safety (`PriorityDemuxRaceFree`) -/

/-- All 20 totally-ordered synchronization stages of the 4-core NIST P-256 ECDSA Sign protocol. -/
inductive Ecdsa4BioKahnStage where
  | s00_boot_c3_constN
  | s01_boot_c2_ev0_ev4
  | s02_boot_c0_dist_c1
  | s03_boot_c1_ev5_c3
  | s04_boot_c0_dist_c23
  | s05_p1_parallel_comb
  | s06_p1_c0_ev1_to_c1
  | s07_p2_l1_c1_ev5_q1
  | s08_p2_l1_c2_ev2_q3
  | s09_p2_l1_add_and_sgN
  | s10_p2_e8_z1_z2
  | s11_p2_e8_u1_u2
  | s12_p2_e8_s1_pp
  | s13_p2_e8_rr_zz
  | s14_p2_e8_dbl_guard
  | s15_p3_c1_to_c2_n
  | s16_p3_c0_zz_ev3_c3
  | s17_p3_c1_e0_ev4_c0
  | s18_p3_safegcd_p_x_ev2
  | s19_p3_c2_rs_ev4_halt
  deriving DecidableEq, Repr

/-- Exact active event bitmask (`1, 2, 4, 8, 16, 32`) at each Kahn stage (`0` in private P1/data).
-/
def ecdsa4StageEvBit : Ecdsa4BioKahnStage → BitVec 24
  | .s00_boot_c3_constN => 1#24
  | .s01_boot_c2_ev0_ev4 => 16#24
  | .s02_boot_c0_dist_c1 => 2#24
  | .s03_boot_c1_ev5_c3 => 32#24
  | .s04_boot_c0_dist_c23 => 0#24
  | .s05_p1_parallel_comb => 0#24
  | .s06_p1_c0_ev1_to_c1 => 2#24
  | .s07_p2_l1_c1_ev5_q1 => 32#24
  | .s08_p2_l1_c2_ev2_q3 => 4#24
  | .s09_p2_l1_add_and_sgN => 0#24
  | .s10_p2_e8_z1_z2 => 2#24
  | .s11_p2_e8_u1_u2 => 2#24
  | .s12_p2_e8_s1_pp => 2#24
  | .s13_p2_e8_rr_zz => 0#24
  | .s14_p2_e8_dbl_guard => 32#24
  | .s15_p3_c1_to_c2_n => 0#24
  | .s16_p3_c0_zz_ev3_c3 => 8#24
  | .s17_p3_c1_e0_ev4_c0 => 16#24
  | .s18_p3_safegcd_p_x_ev2 => 4#24
  | .s19_p3_c2_rs_ev4_halt => 16#24

/-- Unique `x28` (`evSet`) writer core per stage (`none` when no event is signaled). -/
def ecdsa4StageEvSetter : Ecdsa4BioKahnStage → Option CoreId
  | .s00_boot_c3_constN => some 1
  | .s01_boot_c2_ev0_ev4 => some 2
  | .s02_boot_c0_dist_c1 => some 0
  | .s03_boot_c1_ev5_c3 => some 1
  | .s04_boot_c0_dist_c23 => none
  | .s05_p1_parallel_comb => none
  | .s06_p1_c0_ev1_to_c1 => some 0
  | .s07_p2_l1_c1_ev5_q1 => some 1
  | .s08_p2_l1_c2_ev2_q3 => some 2
  | .s09_p2_l1_add_and_sgN => none
  | .s10_p2_e8_z1_z2 => some 0
  | .s11_p2_e8_u1_u2 => some 0
  | .s12_p2_e8_s1_pp => some 0
  | .s13_p2_e8_rr_zz => none
  | .s14_p2_e8_dbl_guard => some 2
  | .s15_p3_c1_to_c2_n => none
  | .s16_p3_c0_zz_ev3_c3 => some 0
  | .s17_p3_c1_e0_ev4_c0 => some 1
  | .s18_p3_safegcd_p_x_ev2 => some 0
  | .s19_p3_c2_rs_ev4_halt => some 2

/-- Unique `x29` (`evClr`) / `x30` waiter core consuming the event signaled at each stage. -/
def ecdsa4StageEvClearer : Ecdsa4BioKahnStage → Option CoreId
  | .s00_boot_c3_constN => some 2
  | .s01_boot_c2_ev0_ev4 => some 0
  | .s02_boot_c0_dist_c1 => some 1
  | .s03_boot_c1_ev5_c3 => some 3
  | .s04_boot_c0_dist_c23 => none
  | .s05_p1_parallel_comb => none
  | .s06_p1_c0_ev1_to_c1 => some 1
  | .s07_p2_l1_c1_ev5_q1 => some 2
  | .s08_p2_l1_c2_ev2_q3 => some 3
  | .s09_p2_l1_add_and_sgN => none
  | .s10_p2_e8_z1_z2 => some 2
  | .s11_p2_e8_u1_u2 => some 2
  | .s12_p2_e8_s1_pp => some 2
  | .s13_p2_e8_rr_zz => none
  | .s14_p2_e8_dbl_guard => some 1
  | .s15_p3_c1_to_c2_n => none
  | .s16_p3_c0_zz_ev3_c3 => some 3
  | .s17_p3_c1_e0_ev4_c0 => some 0
  | .s18_p3_safegcd_p_x_ev2 => some 2
  | .s19_p3_c2_rs_ev4_halt => some 0

/-- Maximum single-burst FIFO words in flight at each Kahn stage (strictly `< 9`). -/
def ecdsa4StageMaxBurst : Ecdsa4BioKahnStage → Nat
  | .s00_boot_c3_constN => 8
  | .s01_boot_c2_ev0_ev4 => 8
  | .s02_boot_c0_dist_c1 => 8
  | .s03_boot_c1_ev5_c3 => 2
  | .s04_boot_c0_dist_c23 => 8
  | .s05_p1_parallel_comb => 8
  | .s06_p1_c0_ev1_to_c1 => 0
  | .s07_p2_l1_c1_ev5_q1 => 8
  | .s08_p2_l1_c2_ev2_q3 => 8
  | .s09_p2_l1_add_and_sgN => 5
  | .s10_p2_e8_z1_z2 => 8
  | .s11_p2_e8_u1_u2 => 8
  | .s12_p2_e8_s1_pp => 8
  | .s13_p2_e8_rr_zz => 8
  | .s14_p2_e8_dbl_guard => 8
  | .s15_p3_c1_to_c2_n => 8
  | .s16_p3_c0_zz_ev3_c3 => 8
  | .s17_p3_c1_e0_ev4_c0 => 8
  | .s18_p3_safegcd_p_x_ev2 => 8
  | .s19_p3_c2_rs_ev4_halt => 8

/-- **20-Stage 4-Core Kahn Protocol Safety Certificate (`ecdsa4bio_kahn_protocol_safe`,
ZERO Kraken TCB):**
Across EVERY stage of the 4-core NIST P-256 ECDSA Sign protocol:
1. Single `x28` setter & single `x29` clearer (zero `priority_demux` write collisions),
2. Distinct setter and clearer on every signaling stage (acyclic causal handoff),
3. Non-zero event bitmask (`≠ 0#24`) on every waiting stage,
4. Every FIFO burst is strictly `< 9` (`≤ bioFifoDepth = 8`). -/
theorem ecdsa4bio_kahn_protocol_safe (st : Ecdsa4BioKahnStage) :
    (∀ c₁ c₂, ecdsa4StageEvSetter st = some c₁ → ecdsa4StageEvSetter st = some c₂ → c₁ = c₂) ∧
    (∀ c₁ c₂, ecdsa4StageEvClearer st = some c₁ → ecdsa4StageEvClearer st = some c₂ → c₁ = c₂) ∧
    (ecdsa4StageEvSetter st ≠ none → ecdsa4StageEvSetter st ≠ ecdsa4StageEvClearer st) ∧
    (ecdsa4StageEvClearer st ≠ none → ecdsa4StageEvBit st ≠ 0#24) ∧
    ecdsa4StageMaxBurst st ≤ bioFifoDepth ∧
    ecdsa4StageMaxBurst st < 9 := by
  refine ⟨fun _ _ h1 h2 => Option.some.inj (h1.symm.trans h2),
    fun _ _ h1 h2 => Option.some.inj (h1.symm.trans h2), ?_, ?_, ?_, ?_⟩
  · cases st <;> decide
  · cases st <;> decide
  · cases st <;> decide
  · cases st <;> decide

/-! ## 4. Real 4-Core Boot + Causal `ev0 → ev4` Handshake on `BioSystem` (ALL 4 Binaries!) -/

/-- Exact `.coreStep`-only event list of the 4-core boot + causal `ev0 → ev4` handshake
(`C3 Wave 0` → `C0 Boot (41)` → `C1 Boot (41)` → `C2 Wave 0` → `C2 Wave 1`). -/
noncomputable def ecdsa4BioBootEvs (clk : BitVec 30) : List BioEvent :=
  ((List.replicate c3Wave0Trace.length clk).map fun c => .coreStep 3 c) ++
  ((List.replicate 41 clk).map fun c => .coreStep 0 c) ++
  ((List.replicate 41 clk).map fun c => .coreStep 1 c) ++
  ((List.replicate c2Wave0Trace.length clk).map fun c => .coreStep 2 c) ++
  ((List.replicate c2Wave1Trace.length clk).map fun c => .coreStep 2 c)

end

private theorem hostPushFifoWords_eq_frame (bio : BioSystem) (fid : FifoId)
    (ws : List (BitVec 32)) :
    (hostPushFifoWords bio fid ws).coreEnabled = bio.coreEnabled ∧
    (hostPushFifoWords bio fid ws).shared.imems = bio.shared.imems ∧
    (hostPushFifoWords bio fid ws).cores = bio.cores ∧
    (hostPushFifoWords bio fid ws).shared.eventBits = bio.shared.eventBits ∧
    (hostPushFifoWords bio fid ws).shared.fifoEvents = bio.shared.fifoEvents := by
  induction ws generalizing bio with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | cons w rest ih =>
    simpa [hostPushFifoWords, hostPushFifo, stepSystem, applyHostAction] using
      ih (hostPushFifo bio fid w)

private theorem feedEcdsa4BioInputs_spec {inp : Ecdsa4BioInput} {bio0 : BioSystem}
    (hI : Ecdsa4BioValidInput inp)
    (hR : CryptoBioReadyState 15#4 Ecdsa4BioImemsLoaded bio0) :
    let s := feedEcdsa4BioInputs inp bio0
    (s.shared.fifos.get 0).entries = inp.1 ∧
    (s.shared.fifos.get 1).entries = inp.2.1 ∧
    (s.shared.fifos.get 2).entries = inp.2.2 ∧
    (s.shared.fifos.get 3).entries = [] ∧
    s.cores = bio0.cores ∧ s.coreEnabled = bio0.coreEnabled ∧
    s.shared.imems = bio0.shared.imems ∧
    s.shared.eventBits = 0#24 ∧ s.shared.fifoEvents = {} := by
  have hE := hR.2.2.2.1
  have h0 := hostPushFifoWords_entries bio0 0 inp.1 (by rw [hE 0, hI.1]; decide)
  let b1 := hostPushFifoWords bio0 0 inp.1
  have h1 := hostPushFifoWords_entries b1 1 inp.2.1
    (by rw [h0.2.1 1 (by decide), hE 1, hI.2.1]; decide)
  let b2 := hostPushFifoWords b1 1 inp.2.1
  have h2 := hostPushFifoWords_entries b2 2 inp.2.2
    (by rw [h1.2.1 2 (by decide), h0.2.1 2 (by decide), hE 2, hI.2.2.1]; decide)
  have hf0 := hostPushFifoWords_eq_frame bio0 0 inp.1
  have hf1 := hostPushFifoWords_eq_frame b1 1 inp.2.1
  have hf2 := hostPushFifoWords_eq_frame b2 2 inp.2.2
  refine ⟨?_, ?_, ?_, ?_,
    hf2.2.2.1.trans (hf1.2.2.1.trans hf0.2.2.1),
    hf2.1.trans (hf1.1.trans hf0.1),
    hf2.2.1.trans (hf1.2.1.trans hf0.2.1),
    (hf2.2.2.2.1.trans (hf1.2.2.2.1.trans hf0.2.2.2.1)).trans hR.2.2.2.2.1,
    (hf2.2.2.2.2.trans (hf1.2.2.2.2.trans hf0.2.2.2.2)).trans hR.2.2.2.2.2.1⟩
  · change ((hostPushFifoWords b2 2 inp.2.2).shared.fifos.get 0).entries = inp.1
    rw [h2.2.1 0 (by decide), h1.2.1 0 (by decide), h0.1, hE 0]
    rfl
  · change ((hostPushFifoWords b2 2 inp.2.2).shared.fifos.get 1).entries = inp.2.1
    rw [h2.2.1 1 (by decide), h1.1, h0.2.1 1 (by decide), hE 1]
    rfl
  · change ((hostPushFifoWords b2 2 inp.2.2).shared.fifos.get 2).entries = inp.2.2
    rw [h2.1, h1.2.1 2 (by decide), h0.2.1 2 (by decide), hE 2]
    rfl
  · change ((hostPushFifoWords b2 2 inp.2.2).shared.fifos.get 3).entries = []
    rw [h2.2.1 3 (by decide), h1.2.1 3 (by decide), h0.2.1 3 (by decide), hE 3]

private theorem replicate_add_local {α : Type} (n m : Nat) (x : α) :
    List.replicate (n + m) x = List.replicate n x ++ List.replicate m x := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih, List.cons_append]

private theorem coreIoExec_head_pc_of_sh_ne {cid : CoreId} {c c' : BioCoreState}
    {sh sh' : BioSharedState} {ops : List BioIoOp} {pcs : List (BitVec 32)}
    (hE : ∀ clks : List (BitVec 30), clks.length = pcs.length →
      CoreIoExec cid c sh clks c' sh' ops pcs)
    (hneSh : sh' ≠ sh) :
    ∃ (hne : pcs ≠ []), c.pc = pcs.head hne ∧ c.trapped = false := by
  have hne : pcs ≠ [] := by
    intro hnil
    have hr := (hE [] (by rw [hnil]; rfl)).run_eq
    simp only [nonQuantumEnvs, List.map_nil, Bio.Verify.CoreRefines.bioCoreSteps,
      Prod.mk.injEq] at hr
    exact hneSh hr.2.symm
  have h1 := hE (List.replicate pcs.length 0#30) (List.length_replicate ..)
  cases htr : pcs with
  | nil => exact absurd htr hne
  | cons pc0 rest =>
    rw [htr] at h1
    have hp := ecdsa4Bio_coreIoExec_head_pc (by simpa [List.replicate_succ] using h1)
    exact ⟨by simp, hp.1, hp.2⟩

private theorem c3AtEv5_pc_nt {c : BioCoreState} {sh : BioSharedState} (h : C3AtEv5 c sh) :
    ∃ (hne : c3Wave1Trace ≠ []), c.pc = c3Wave1Trace.head hne ∧ c.trapped = false := by
  obtain ⟨_, sh1, hE, _, _, hEv1, _⟩ :=
    c3_wave1_waitEv5 (c3AtEv5_frame h rfl : C3AtEv5 c { sh with eventBits := 32#24 })
      (ecdsa4Bio_evBit_ready (e := 32#24) rfl (by decide))
  exact coreIoExec_head_pc_of_sh_ne hE fun hEq => by
    have h1 := congrArg BioSharedState.eventBits hEq
    rw [hEv1] at h1
    dsimp only at h1
    exact absurd h1 (by decide)

private theorem c2AtP12_1105_pc_nt {c : BioCoreState} {sh : BioSharedState}
    {z : List (BitVec 32)} (h : C2AtP12 c sh 1105 z none) :
    ∃ (hne : c2Wave1Trace ≠ []), c.pc = c2Wave1Trace.head hne ∧ c.trapped = false := by
  obtain ⟨_, sh1, hE, _, _, hEv1, _⟩ :=
    c2_wave1_waitEv0SetEv4
      (c2AtP12_frame h rfl : C2AtP12 c { sh with eventBits := 1#24 } 1105 z none)
      (ecdsa4Bio_evBit_ready (e := 1#24) rfl (by decide))
  exact coreIoExec_head_pc_of_sh_ne hE fun hEq => by
    have h1 := congrArg BioSharedState.eventBits hEq
    rw [hEv1] at h1
    dsimp only at h1
    exact absurd h1 (by decide)

private theorem c2AtP12_1111_pc_nt {c : BioCoreState} {sh : BioSharedState}
    {z : List (BitVec 32)} (h : C2AtP12 c sh 1111 z none) :
    ∃ (hne : c2Wave2Trace ≠ []), c.pc = c2Wave2Trace.head hne ∧ c.trapped = false := by
  let sh' : BioSharedState := { sh with fifos := sh.fifos.set 2 { entries := [0#32, 0#32] } }
  obtain ⟨_, sh1, _, hE, _, hF2', _, _, _⟩ :=
    c2_wave2_popW01Comb (w0 := 0#32) (w1 := 0#32)
      (c2AtP12_frame h rfl : C2AtP12 c sh' 1111 z none)
      (by simp [sh', Vec4.get_set_same])
  exact coreIoExec_head_pc_of_sh_ne hE fun hEq => by
    have h1 := congrArg (fun s : BioSharedState => (s.fifos.get 2).entries) hEq
    rw [hF2'] at h1
    simp [sh', Vec4.get_set_same] at h1

private theorem ecdsa4bio_boot_planExec {inp : Ecdsa4BioInput} {bio0 : BioSystem}
    (clk : BitVec 30) (hI : Ecdsa4BioValidInput inp)
    (hR : CryptoBioReadyState 15#4 Ecdsa4BioImemsLoaded bio0) :
    ∃ (sBoot : BioSystem) (h3 : c3Wave1Trace ≠ []) (h2a : c2Wave1Trace ≠ [])
      (h2b : c2Wave2Trace ≠ []),
      KahnPlanExec
        [ ⟨3, List.replicate c3Wave0Trace.length clk, c3Wave0Trace, c3Wave1Trace.head h3⟩
        , ⟨0, List.replicate 41 clk, c0BootPopKPcs, 0x081a#32⟩
        , ⟨1, List.replicate 41 clk, c1BootPopDEv0Pcs, 0x08c8#32⟩
        , ⟨2, List.replicate c2Wave0Trace.length clk, c2Wave0Trace, c2Wave1Trace.head h2a⟩
        , ⟨2, List.replicate c2Wave1Trace.length clk, c2Wave1Trace, c2Wave2Trace.head h2b⟩ ]
        (feedEcdsa4BioInputs inp bio0) sBoot ∧
      (sBoot.cores.get 0).pc = 0x081a#32 ∧ (sBoot.cores.get 0).trapped = false ∧
      (sBoot.cores.get 1).pc = 0x08c8#32 ∧ (sBoot.cores.get 1).trapped = false ∧
      (sBoot.cores.get 2).trapped = false ∧
      (sBoot.cores.get 3).trapped = false ∧
      (sBoot.shared.fifos.get 0).entries = [] ∧
      (sBoot.shared.fifos.get 1).entries = [] ∧
      (sBoot.shared.fifos.get 2).entries = [] ∧
      (sBoot.shared.fifos.get 3).entries = c3ConstNWords ∧
      sBoot.shared.eventBits = 16#24 ∧
      C2AtP12 (sBoot.cores.get 2) sBoot.shared 1111 inp.2.2 none ∧
      C3AtEv5 (sBoot.cores.get 3) sBoot.shared := by
  have hF := feedEcdsa4BioInputs_spec hI hR
  let s0 := feedEcdsa4BioInputs inp bio0
  have hEn : ∀ c : CoreId, s0.coreEnabled.get c = true := fun c => by
    rw [hF.2.2.2.2.2.1, hR.1 c]
    rcases ecdsa4Bio_coreId_cases c with rfl | rfl | rfl | rfl <;> decide
  have hAct : ∀ c : CoreId, (s0.cores.get c).pc = 0#32 ∧ (s0.cores.get c).trapped = false ∧
      (s0.cores.get c).pendingWb = none := fun c => by
    have h := hR.2.1 c (by rcases ecdsa4Bio_coreId_cases c with rfl | rfl | rfl | rfl <;> decide)
    rw [hF.2.2.2.2.1]
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  have hIm0 : ∀ c : CoreId, ImemMatchesImage (s0.shared.imems.get c) (ecdsa4BioImg c) := fun c => by
    rw [hF.2.2.2.2.2.2.1]
    exact hR.2.2.2.2.2.2 c
  obtain ⟨c3', sh1, hE3, hC3At, hF3_1, hF3o_1, hEv1, _⟩ :=
    c3_wave0_bootPushN (hAct 3).2.1 (hAct 3).2.2 (hAct 3).1 (hIm0 3) hF.2.2.2.1
  have hE3x := hE3 (List.replicate c3Wave0Trace.length clk) (List.length_replicate ..)
  obtain ⟨h3ne, hC3pc, hC3nt⟩ := c3AtEv5_pc_nt hC3At
  let s1 : BioSystem := { s0 with cores := s0.cores.set 3 c3', shared := sh1 }
  have hIm0_1 : ImemMatchesImage (sh1.imems.get 0) (ecdsa4Img 0) := by
    rw [hE3x.other_imem_eq 0 (by decide)]
    exact hIm0 0
  have hF0_1 : (sh1.fifos.get 0).entries = inp.1 ++ [] := by
    rw [hF3o_1 0 (by decide), hF.1, List.append_nil]
  obtain ⟨c0', sh2, hE0, hC0pc, hC0nt, _, _, hF0_2, hEv2, hIm0o_2, _, _⟩ :=
    core0_boot_popK_wave_exact (s0.cores.get 0) sh1 inp.1 [] clk hIm0_1
      (hAct 0).2.1 (hAct 0).2.2 (hAct 0).1 hI.1 hF0_1
  have h41 : List.replicate 41 clk = List.replicate 39 clk ++ [clk, clk] :=
    replicate_add_local 39 2 clk
  have hE0x : CoreIoExec 0 (s1.cores.get 0) s1.shared (List.replicate 41 clk)
      c0' sh2 (inp.1.map (.fifoPop 0) ++ [.clkRead ((0#2) ++ clk)]) c0BootPopKPcs := by
    rw [h41]
    simpa [s1, Vec4.get_set_of_ne] using
      hE0 (List.replicate 39 clk) clk (by rw [List.length_replicate]; decide)
  let s2 : BioSystem := { s1 with cores := s1.cores.set 0 c0', shared := sh2 }
  have hIm1_2 : ImemMatchesImage (sh2.imems.get 1) (ecdsa4Img 1) := by
    rw [hIm0o_2 1 (by decide), hE3x.other_imem_eq 1 (by decide)]
    exact hIm0 1
  have hF1_2 : (sh2.fifos.get 1).entries = inp.2.1 ++ [] := by
    rw [hF0_2, Vec4.get_set_of_ne _ (by decide), hF3o_1 1 (by decide), hF.2.1, List.append_nil]
  obtain ⟨c1', sh3, hE1, hC1pc, hC1nt, _, _, hF1_3, hEv3, hIm1o_3, _, _⟩ :=
    core1_boot_popD_setEv0_exact (s0.cores.get 1) sh2 inp.2.1 [] hIm1_2
      (hAct 1).2.1 (hAct 1).2.2 (hAct 1).1 hI.2.1 hF1_2
  have hE1x : CoreIoExec 1 (s2.cores.get 1) s2.shared (List.replicate 41 clk) c1' sh3
      (inp.2.1.map (.fifoPop 1) ++ [.evSet ((1#32).extractLsb' 0 24)]) c1BootPopDEv0Pcs := by
    simpa [s2, s1, Vec4.get_set_of_ne] using
      hE1 (List.replicate 41 clk) (by rw [List.length_replicate, c1BootPopDEv0Pcs_length])
  let s3 : BioSystem := { s2 with cores := s2.cores.set 1 c1', shared := sh3 }
  have hIm2_3 : ImemMatchesImage (sh3.imems.get 2) p256_4core_c2 := by
    rw [hIm1o_3 2 (by decide), hIm0o_2 2 (by decide), hE3x.other_imem_eq 2 (by decide)]
    exact hIm0 2
  have hF2_3 : (sh3.fifos.get 2).entries = inp.2.2 ++ [] := by
    rw [hF1_3, Vec4.get_set_of_ne _ (by decide), hF0_2, Vec4.get_set_of_ne _ (by decide),
      hF3o_1 2 (by decide), hF.2.2.1, List.append_nil]
  obtain ⟨c2a, sh4, hE2a, hC2a, hF2_4, hF2o_4, hEv4, _⟩ :=
    c2_wave0_bootPopZ (hAct 2).2.1 (hAct 2).2.2 (hAct 2).1 hIm2_3 hI.2.2.1 hF2_3
  have hE2ax : CoreIoExec 2 (s3.cores.get 2) s3.shared (List.replicate c2Wave0Trace.length clk)
      c2a sh4 (inp.2.2.map (.fifoPop 2)) c2Wave0Trace := by
    simpa [s3, s2, s1, Vec4.get_set_of_ne] using
      hE2a (List.replicate c2Wave0Trace.length clk) (List.length_replicate ..)
  obtain ⟨h2ane, hC2apc, _⟩ := c2AtP12_1105_pc_nt hC2a
  let s4 : BioSystem := { s3 with cores := s3.cores.set 2 c2a, shared := sh4 }
  have hEv4Val : sh4.eventBits = 1#24 := by
    rw [hEv4, hEv3, hEv2, hEv1, hF.2.2.2.2.2.2.2.1]
    decide
  obtain ⟨c2b, sh5, hE2b, hC2b, hF5, hEv5, _⟩ :=
    c2_wave1_waitEv0SetEv4 hC2a (ecdsa4Bio_evBit_ready hEv4Val (by decide))
  have hE2bx : CoreIoExec 2 (s4.cores.get 2) s4.shared (List.replicate c2Wave1Trace.length clk)
      c2b sh5 [.evWait 1#32 sh4.aggregatedEvents, .evClr ((1#32).extractLsb' 0 24),
        .evSet ((16#32).extractLsb' 0 24)] c2Wave1Trace := by
    simpa [s4, Vec4.get_set_same] using
      hE2b (List.replicate c2Wave1Trace.length clk) (List.length_replicate ..)
  obtain ⟨h2bne, hC2bpc, hC2bnt⟩ := c2AtP12_1111_pc_nt hC2b
  let s5 : BioSystem := { s4 with cores := s4.cores.set 2 c2b, shared := sh5 }
  have hIm3Eq : sh5.imems.get 3 = sh1.imems.get 3 := by
    rw [hE2bx.other_imem_eq 3 (by decide), hE2ax.other_imem_eq 3 (by decide),
      hIm1o_3 3 (by decide), hIm0o_2 3 (by decide)]
  refine ⟨s5, h3ne, h2ane, h2bne, .cons (hEn 3) hE3x hC3pc (.cons (hEn 0) hE0x hC0pc
      (.cons (hEn 1) hE1x hC1pc (.cons (hEn 2) hE2ax hC2apc
        (.cons (hEn 2) hE2bx hC2bpc (.nil s5))))),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [s5, s4, s3, s2, Vec4.get_set_of_ne, Vec4.get_set_same, hC0pc]
  · simp [s5, s4, s3, s2, Vec4.get_set_of_ne, Vec4.get_set_same, hC0nt]
  · simp [s5, s4, s3, Vec4.get_set_of_ne, Vec4.get_set_same, hC1pc]
  · simp [s5, s4, s3, Vec4.get_set_of_ne, Vec4.get_set_same, hC1nt]
  · simp [s5, Vec4.get_set_same, hC2bnt]
  · simp [s5, s4, s3, s2, s1, Vec4.get_set_of_ne, Vec4.get_set_same, hC3nt]
  · dsimp only [s5]
    rw [hF5, hF2o_4 0 (by decide), hF1_3, Vec4.get_set_of_ne _ (by decide),
      hF0_2, Vec4.get_set_same]
  · dsimp only [s5]
    rw [hF5, hF2o_4 1 (by decide), hF1_3, Vec4.get_set_same]
  · dsimp only [s5]
    rw [hF5, hF2_4]
  · dsimp only [s5]
    rw [hF5, hF2o_4 3 (by decide), hF1_3, Vec4.get_set_of_ne _ (by decide),
      hF0_2, Vec4.get_set_of_ne _ (by decide), hF3_1]
  · dsimp only [s5]
    rw [hEv5, hEv4Val]
    decide
  · simpa [s5, Vec4.get_set_same] using hC2b
  · simpa [s5, s4, s3, s2, s1, Vec4.get_set_of_ne, Vec4.get_set_same] using
      c3AtEv5_frame hC3At hIm3Eq

@[expose] public section

/-- **4-Core Boot + Causal `ev0 → ev4` Handshake & 4-Core `corePcTrace` CT
(`ecdsa4bio_boot_4core_wave`, ZERO Kraken TCB):**
Starting from ANY clean 4-core ready state
(`CryptoBioReadyState 15#4 Ecdsa4BioImemsLoaded bio0`, `eventBits = 0#24`) fed with ANY two valid
secret triples `(k₁, d₁, z₁)` and `(k₂, d₂, z₂)`:
1. Executing `ecdsa4BioBootEvs clk` (`.coreStep`-only, ZERO `.host _` events) runs ALL 4 linked
   firmware binaries `p256_4core_c{0,1,2,3}` from hardware reset `pc = 0#32` through the causal
   `C1 --(ev0)--> C2 --(ev4)--> C0` handshake, draining `k, d, z` from `FIFO0..2`, publishing
   `c3ConstNWords` on `FIFO3`, and setting `eventBits = 16#24` (`ev4` ready for Core 0);
2. The architectural `corePcTrace` on **ALL 4 cores** `cid ∈ {0, 1, 2, 3}` is **bit-for-bit
   identical** across arbitrary secret nonces `k₁, k₂`, secret keys `d₁, d₂`, and hashes
   `z₁, z₂`. -/
theorem ecdsa4bio_boot_4core_wave {inp₁ inp₂ : Ecdsa4BioInput} {bio0 : BioSystem}
    (clk : BitVec 30) (hI1 : Ecdsa4BioValidInput inp₁) (hI2 : Ecdsa4BioValidInput inp₂)
    (hR : CryptoBioReadyState 15#4 Ecdsa4BioImemsLoaded bio0) :
    let evs := ecdsa4BioBootEvs clk
    let s1 := feedEcdsa4BioInputs inp₁ bio0
    let s2 := feedEcdsa4BioInputs inp₂ bio0
    (∀ ev ∈ evs, ∃ cid clk', ev = .coreStep cid clk') ∧
    (∃ sBoot1 : BioSystem,
      BioSystemSteps evs s1 sBoot1 ∧
      (sBoot1.cores.get 0).pc = 0x081a#32 ∧ (sBoot1.cores.get 0).trapped = false ∧
      (sBoot1.cores.get 1).pc = 0x08c8#32 ∧ (sBoot1.cores.get 1).trapped = false ∧
      (sBoot1.cores.get 2).trapped = false ∧
      (sBoot1.cores.get 3).trapped = false ∧
      (sBoot1.shared.fifos.get 0).entries = [] ∧
      (sBoot1.shared.fifos.get 1).entries = [] ∧
      (sBoot1.shared.fifos.get 2).entries = [] ∧
      (sBoot1.shared.fifos.get 3).entries = c3ConstNWords ∧
      sBoot1.shared.eventBits = 16#24 ∧
      C2AtP12 (sBoot1.cores.get 2) sBoot1.shared 1111 inp₁.2.2 none ∧
      C3AtEv5 (sBoot1.cores.get 3) sBoot1.shared) ∧
    (∀ cid : CoreId, corePcTrace cid s1 evs = corePcTrace cid s2 evs) := by
  obtain ⟨sBoot1, h3, h2a, h2b, hP1, hRest⟩ := ecdsa4bio_boot_planExec clk hI1 hR
  obtain ⟨sBoot2, _, _, _, hP2, _⟩ := ecdsa4bio_boot_planExec clk hI2 hR
  have hF1 := feedEcdsa4BioInputs_spec hI1 hR
  have hF2 := feedEcdsa4BioInputs_spec hI2 hR
  have hPcs : AllCorePcsEq (feedEcdsa4BioInputs inp₁ bio0) (feedEcdsa4BioInputs inp₂ bio0) :=
    fun cid => by rw [hF1.2.2.2.2.1, hF2.2.2.2.2.1]
  have hEvEq : kahnPlanEvs
      [ ⟨3, List.replicate c3Wave0Trace.length clk, c3Wave0Trace, c3Wave1Trace.head h3⟩
      , ⟨0, List.replicate 41 clk, c0BootPopKPcs, 0x081a#32⟩
      , ⟨1, List.replicate 41 clk, c1BootPopDEv0Pcs, 0x08c8#32⟩
      , ⟨2, List.replicate c2Wave0Trace.length clk, c2Wave0Trace, c2Wave1Trace.head h2a⟩
      , ⟨2, List.replicate c2Wave1Trace.length clk, c2Wave1Trace, c2Wave2Trace.head h2b⟩ ] =
      ecdsa4BioBootEvs clk := by
    simp only [ecdsa4BioBootEvs, kahnPlanEvs_cons, kahnPlanEvs_nil, KahnSegDesc.evs,
      List.append_nil, List.append_assoc]
  exact ⟨hEvEq ▸ kahnPlanEvs_only_coreStep _,
    ⟨sBoot1, hEvEq ▸ hP1.toBioSystemSteps, hRest⟩,
    fun cid => by rw [← hEvEq]; exact hP1.pcTrace_eq hP2 hPcs cid⟩

/-! ## 5. End-to-End 4-Core FIPS 186-4 / FIPS 186-5 & `BoringSsl.Ref` Mathematical Theorem -/

/-- **End-to-End 4-Core FIPS 186-4 / FIPS 186-5 & `BoringSsl.Ref` Mathematical Theorem
(`ecdsa4bio_fips186_math_e2e`, ZERO Kraken TCB):**
Unifies ALL algebraic layers of 4-core NIST P-256 ECDSA Sign:
1. 4-core signed `2×4` comb reconstruction `S₀ + S₁ + S₂ + S₃ = oddAdjustN256 k`,
2. Unconditional Level-1 merge exception freedom (`Q0+Q1`, `Q2+Q3`),
3. Unique 4-core root-merge doubling collision characterization (`k' = n256 - 2*(n256 % 2^128)`)
   and completeness of the constant-time `feFreeze ZZ = 0` doubling guard (`xyzzDblXzz`),
4. Unconditional 600-step SafeGCD mod `p256` direct `ZZ⁻¹` & single-`fe_mul` affine `x_R`,
5. Unconditional 600-step SafeGCD mod `n256` `k⁻¹·R mod n256` & canonical 4-core `s4c`,
6. Byte-for-byte agreement with `BoringSsl.Ref.ecdsaP256SignFixedWithNonce`! -/
theorem ecdsa4bio_fips186_math_e2e {k d X ZZ : Nat} {digest32 : List UInt8}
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
         some (ecdsaNatToBe32 r ++ ecdsaNatToBe32 s4c))) := by
  have ⟨hodd, hk'1, hk'_lt, _⟩ := oddAdjustN256_spec hk1 hk_lt
  have hL1 := combL1_merges_exception_free (combBits 256 (oddAdjustN256 k))
  have hRoot := rootMerge_collision_iff (s := 128) (Or.inl rfl) hodd hk'1 hk'_lt
  refine ⟨comb4Core_reconstruct hk1 hk_lt, ⟨hL1.1.1, hL1.1.2, hL1.2.1.1, hL1.2.1.2⟩,
    hRoot, safegcd_600_direct_zz_inv X ZZ hZZ, fun r dk fk gk mat hiter => ?_⟩
  obtain ⟨hfk, hgk, hkinv, hs4c, _⟩ :=
    safegcd_600_ecdsa_s_multicore k (digestToScalarP256 digest32) r d (by omega) hk_lt
      dk fk gk mat hiter
  have hsk : (((P256.ordMontMul (digestToScalarP256 digest32)
      ((fk * mat.v * (constE0SgN : Int)).emod (n256 : Int)).toNat +
      P256.ordMontMul r (P256.ordMontMul (P256.ordMontMul d P256.n256R2)
        ((fk * mat.v * (constE0SgN : Int)).emod (n256 : Int)).toNat)) % n256) * k) % n256 =
      (digestToScalarP256 digest32 + r * d) % n256 := by
    rw [hs4c, Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_comm (P256.ordFromMont _) k,
      Nat.mul_mod, hkinv, Nat.mul_one, Nat.mod_mod]
  refine ⟨hfk, hgk, hkinv, hsk, fun hrZ hrEq hr1 hrn hs1 => ?_⟩
  have hInvLt : P256.ordFromMont ((fk * mat.v * (constE0SgN : Int)).emod (n256 : Int)).toNat <
      n256 := Nat.mod_lt _ n256_pos
  have hsEq' : (P256.ordMontMul (digestToScalarP256 digest32)
        ((fk * mat.v * (constE0SgN : Int)).emod (n256 : Int)).toNat +
      P256.ordMontMul r (P256.ordMontMul (P256.ordMontMul d P256.n256R2)
        ((fk * mat.v * (constE0SgN : Int)).emod (n256 : Int)).toNat)) % n256 =
      (P256.ordFromMont ((fk * mat.v * (constE0SgN : Int)).emod (n256 : Int)).toNat *
        (digestToScalarP256 digest32 + r * d)) % n256 := by
    rw [hs4c, Nat.mul_comm]
  exact bio_ecdsa_sign_eq_bssl_ref hdig hd1 hd_lt hk1 hk_lt hrZ hrEq hr1 hrn
    hInvLt hkinv hsEq' hs1 (Nat.mod_lt _ n256_pos)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio
