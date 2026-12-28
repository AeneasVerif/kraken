/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio.KahnProto
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS.EndToEnd
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr.MathBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash.EndToEnd
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesBioMachine
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.CoreFairLiveness
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.RtlCycleSoundness
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio.Stage2Compose
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio.Stage2Rtl
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio.ThreePlusOneGhash
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.StaticThreePlusOne

/-!
# End-to-End BaoWeb P-256 3-BIO ECDSA + Live `3+1` GHASH Verification (`P256.Ecdsa3Bio.EndToEnd`)

Top-level **ZERO-Kraken-TCB** formal verification headlines for BaoWeb's 3-BIO NIST P-256 ECDSA
cluster (`p256_3core_c{0,1,2}`) composed end-to-end and live `3+1` alongside BaoWeb's persistent
Core `3` Shoup-22 `IFRAM0`-DMA GHASH binary (`ghash_shoup22_dma_c3`):

1. **`ecdsa3bio_static_sram_blep001_cert`**: unified 3-core static image certificate
   (`BLEP-001 == 0`, 4 KiB SRAM fit on all 3 cores, exact `.rodata` constants, IMEM `≤ 1024`
   words, FIFO burst `< 9`, and daisy-chain channel isolation from Core `3` / `FIFO 3`).
2. **`ecdsa3bio_kahn_compose_and_liveness`**: 51-step `.coreStep`-only 3-core reset startup wave
   (`40 C0 + 5 C1 + 6 C2`), real linked-binary Kahn event handshakes (`C2→C0 ev0`, `C0→C1 ev4`,
   `C0→C2 ev2`), and pure 3-core `ActiveCoresFair evs 7#4` fair termination + `Safely`.
3. **`ecdsa3bio_p256_ecdsa_crypto_correct`**: end-to-end P-256 ECDSA cryptographic correctness
   tying 3-core comb `k·G`, SafeGCD `ZZ⁻¹ mod p256` & `k⁻¹ mod n256`, FIPS 186-4 §4.1.3
   `BoringSsl.Ref.ecdsaP256SignFixedWithNonce`, and `P256.OnlineS.EndToEnd.onlineSExpectedOut`.
4. **`ecdsa3bio_ct_and_qPicoRv32_rtl`**: private SRAM `qImemRam_obs_irrelevant`, universal-schedule
   4-core `corePcTrace` CT (internally backed by full `(pc, memAddr?, status)` `bioObsTrace` CT),
   fabricated `1,202`-FF Quartz `qPicoRv32` from-reset lifts across all 3 binaries under arbitrary
   `BusLive readys` wait states, and `RtlCycleSoundness.picoTraceCyclesImg` hardware cycle counts.
5. **`ecdsa3bio_ghash_3plus1_hostReload_and_commute`**,
   **`ecdsa3bio_ghash_3plus1_interleaved_and_multijob`**, and
   **`ecdsa3bio_ghash_3plus1_init_exists`**: live BaoWeb `3+1` co-existence
   (`P256/Ecdsa3Bio ⊗ Ghash`) — host reload preservation of Core `3` GHASH, exact single-step
   commutation, arbitrary-interleaving trace projection + BDMA filter isolation, persistent
   multi-job Core `3` composition, joint `AllCoresFair` liveness, and constructive non-vacuity
   witness.

Zero `Kraken.RISCV.*`, `Kraken.Effects`, `Kraken.SeparationMem`, or `BioKrakenRel*` types appear
anywhere in any exported signature or transitive public import.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio

open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.Crypto.AesBitsliced
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

/-! ## 1. Pure Zero-Kraken-TCB Architectural Spec Predicates -/

/-- Pure zero-Kraken-TCB Core `3` partition preservation (`Core 3`, `coreEnabled[3]`, `IMEM[3]`,
`FIFO 3`, `extMem`, and BDMA `filter` are 100% untouched between `s₁` and `s₂`). -/
def Ecdsa3Core3Untouched (s₁ s₂ : BioSystem) : Prop :=
  s₁.cores.get 3 = s₂.cores.get 3 ∧
  s₁.coreEnabled.get 3 = s₂.coreEnabled.get 3 ∧
  s₁.shared.imems.get 3 = s₂.shared.imems.get 3 ∧
  s₁.shared.fifos.get 3 = s₂.shared.fifos.get 3 ∧
  s₁.shared.extMem = s₂.shared.extMem ∧
  s₁.shared.filter = s₂.shared.filter

/-- Pure zero-Kraken-TCB Cluster `012` partition equality. -/
def Ecdsa3StateEq012 (s₁ s₂ : BioSystem) : Prop :=
  (∀ c : CoreId, c ≠ 3 → s₁.cores.get c = s₂.cores.get c) ∧
  (∀ c : CoreId, c ≠ 3 → s₁.coreEnabled.get c = s₂.coreEnabled.get c) ∧
  (∀ c : CoreId, c ≠ 3 → s₁.shared.imems.get c = s₂.shared.imems.get c) ∧
  (∀ f : FifoId, f ≠ 3 → s₁.shared.fifos.get f = s₂.shared.fifos.get f) ∧
  s₁.shared.eventBits = s₂.shared.eventBits ∧
  s₁.shared.fifoEvents = s₂.shared.fifoEvents

/-- Pure zero-Kraken-TCB hardware FIFO-event disjointness from FIFO `3` (slots `6, 7` disabled). -/
def Ecdsa3FifoDisjointFrom3 (cfg : FifoEventConfig) : Prop :=
  cfg.eqMask.getLsbD 6 = false ∧ cfg.eqMask.getLsbD 7 = false ∧
  cfg.ltMask.getLsbD 6 = false ∧ cfg.ltMask.getLsbD 7 = false ∧
  cfg.gtMask.getLsbD 6 = false ∧ cfg.gtMask.getLsbD 7 = false

/-- Pure zero-Kraken-TCB BDMA filter protection predicate for external-memory word `widx`. -/
def Ecdsa3ProtectedExtWord (cfg : FilterConfig) (widx : BitVec 30) : Prop :=
  cfg.disableFilterMem = false ∧
  let page := widx.extractLsb' 10 20
  filterRangeMatches cfg.r0 page = false ∧
  filterRangeMatches cfg.r1 page = false ∧
  filterRangeMatches cfg.r2 page = false ∧
  filterRangeMatches cfg.r3 page = false ∧
  widx ≠ cfg.periGutter.extractLsb' 2 30 ∧
  widx ≠ cfg.memGutter.extractLsb' 2 30

/-- Pure zero-Kraken-TCB discrete leads-to temporal modality (`P ↝ Q`). -/
def Ecdsa3LeadsTo (P Q : Nat → Prop) : Prop :=
  ∀ i, P i → ∃ j, i ≤ j ∧ Q j

/-- Pure zero-Kraken-TCB 4-core fair scheduling (`KrakenKit.CoreFair sched c` for every `c`). -/
def Ecdsa3AllCoresFair (sched : Nat → BioEvent) : Prop :=
  ∀ c : CoreId, KrakenKit.CoreFair sched c

/-- Pure zero-Kraken-TCB trace execution of a finite `BioEvent` list on `BioSystem`. -/
def ecdsa3RunTrace : BioSystem → List BioEvent → BioSystem
  | sys, [] => sys
  | sys, ev :: rest => ecdsa3RunTrace (stepSystem sys ev).1 rest

/-- Pure zero-Kraken-TCB infinite trace generated by schedule `sched` from `s0`. -/
def ecdsa3SchedTrace (s0 : BioSystem) (sched : Nat → BioEvent) : Nat → BioSystem
  | 0 => s0
  | i + 1 => (stepSystem (ecdsa3SchedTrace s0 sched i) (sched i)).1

/-- Pure zero-Kraken-TCB 5-event host reload sequence loading `p256_3core_c{0,1,2}` onto
Cores `0..2` while keeping Core `3` enable bit `en3` untouched. -/
def ecdsa3Reload012Evs (en3 : Bool) : List BioEvent :=
  [ .host (.setCoreCtrl (if en3 then 0b1000#4 else 0b0000#4) 0b0111#4),
    .host (.loadImem 0 0#10 (imemWordsOfImage p256_3core_c0)),
    .host (.loadImem 1 0#10 (imemWordsOfImage p256_3core_c1)),
    .host (.loadImem 2 0#10 (imemWordsOfImage p256_3core_c2)),
    .host (.setCoreCtrl (if en3 then 0b1111#4 else 0b0111#4) 0b0000#4) ]

/-- Pure zero-Kraken-TCB 51-event `.coreStep`-only startup wave (`40 C0 + 5 C1 + 6 C2`). -/
def ecdsa3StartupEvs (c0Clks c1Clks c2Clks : List (BitVec 30)) : List BioEvent :=
  (c0Clks.map fun clk => .coreStep 0 clk) ++ c12StartupWaveEvs c1Clks c2Clks

/-- Pure zero-Kraken-TCB Cluster `012` finalize/shutdown invariant on `p256_3core_c{0,1,2}`. -/
def Ecdsa3FinalizeState012 (s : BioSystem) : Prop :=
  s.coreEnabled.get 0 = true ∧ s.coreEnabled.get 1 = true ∧ s.coreEnabled.get 2 = true ∧
  P256Ecdsa3ImemsLoaded s.shared.imems ∧
  (s.cores.get 0).pendingWb = none ∧ (s.cores.get 0).pc = 0x0a3c#32 ∧
  (s.cores.get 1).pendingWb = none ∧ (s.cores.get 1).trapped = false ∧
    (s.cores.get 1).pc = 0x0a60#32 ∧
  (s.cores.get 2).pendingWb = none ∧ (s.cores.get 2).trapped = false ∧
  ((s.cores.get 2).pc = 0x099c#32 ∨
   ((s.cores.get 2).pc = 0x099e#32 ∧ (s.cores.get 2).regs.get .x13 = 16#32) ∨
   ((s.cores.get 2).pc = 0x09a0#32 ∧ (s.shared.eventBits &&& 16#24) = 16#24))

/-- Pure zero-Kraken-TCB finalized 3-core completion state (`C0` trapped at `0x0a3c`, `C1/C2`
parked, and host completion event `ev4 = 16#24` asserted). -/
def Ecdsa3FinalizedState (s : BioSystem) : Prop :=
  P256Ecdsa3ImemsLoaded s.shared.imems ∧
  (s.cores.get 0).trapped = true ∧ (s.cores.get 0).pc = 0x0a3c#32 ∧
  P256C12Parked s ∧
  (s.shared.eventBits &&& 16#24) = 16#24

/-- Pure zero-Kraken-TCB extractor of Core `3` clock inputs from a finite `BioEvent` trace. -/
def ecdsa3Core3Clks : List BioEvent → List (BitVec 30)
  | [] => []
  | .coreStep 3 clk :: rest => clk :: ecdsa3Core3Clks rest
  | _ :: rest => ecdsa3Core3Clks rest

/-- Pure zero-Kraken-TCB Cluster `012` projection of an interleaved `IsCryptoEnvBioEvent` trace. -/
def ecdsa3Proj012 (evs : List BioEvent) : List BioEvent :=
  evs.filter fun ev => match ev with | .coreStep cid _ => cid != 3 | _ => false

/-- Pure zero-Kraken-TCB Cluster `3` projection of an interleaved `IsCryptoEnvBioEvent` trace. -/
def ecdsa3Proj3 (evs : List BioEvent) : List BioEvent :=
  evs.filter fun ev => match ev with | .coreStep cid _ => cid == 3 | _ => false

/-- Pure zero-Kraken-TCB persistent Core `3` GHASH job record for multi-job `3+1` composition. -/
structure Ecdsa3GhashJob where
  prepEvs : List BioEvent
  spec    : GhashJobSpec
  clks    : List (BitVec 30)

/-- Pure zero-Kraken-TCB abstract Core `3` persistent GHASH model across sequential jobs. -/
structure Ecdsa3GhashModel where
  jobsDone : BitVec 32
  lastAck  : BitVec 32
  curH?    : Option GhashBlock
  curTagY  : GhashBlock

private theorem ecdsa3RunTrace_eq_runTrace (s : BioSystem) (evs : List BioEvent) :
    ecdsa3RunTrace s evs = runTrace s evs := by
  induction evs generalizing s with
  | nil => rfl
  | cons ev rest ih => exact ih _

private theorem ecdsa3SchedTrace_eq_schedTrace (s0 : BioSystem) (sched : Nat → BioEvent) (i : Nat) :
    ecdsa3SchedTrace s0 sched i = schedTrace s0 sched i := by
  induction i with
  | zero => rfl
  | succ k ih => simp [ecdsa3SchedTrace, schedTrace, ih]

private theorem ecdsa3Core3Clks_eq (evs : List BioEvent) :
    ecdsa3Core3Clks evs = ecdsa3GhashCore3Clks evs := by
  induction evs with
  | nil => rfl
  | cons ev rest ih =>
    cases ev with
    | coreStep cid clk =>
      rcases cid with ⟨n, hn⟩
      match n, hn with
      | 0, _ | 1, _ | 2, _ => exact ih
      | 3, _ => simp [ecdsa3Core3Clks, ecdsa3GhashCore3Clks, ih]
    | _ => exact ih

private theorem ecdsa3Proj012_eq (evs : List BioEvent) (h : ∀ ev ∈ evs, IsCryptoEnvBioEvent ev) :
    ecdsa3Proj012 evs = project012 true evs := by
  induction evs with
  | nil => rfl
  | cons ev rest ih =>
    have hE := h ev (List.mem_cons_self ..)
    have hR := ih (fun e hm => h e (List.mem_cons_of_mem _ hm))
    unfold ecdsa3Proj012 project012 at hR ⊢
    cases ev with
    | coreStep cid clk =>
      simp only [List.filter_cons, isEvent012, hR]
      rfl
    | pinChange _ | quantumTick _ _ =>
      simp only [List.filter_cons, isEvent012, hR]
      rfl
    | host _ | dmaReqSet _ => exact False.elim hE

private theorem ecdsa3Proj3_eq (evs : List BioEvent) (h : ∀ ev ∈ evs, IsCryptoEnvBioEvent ev) :
    ecdsa3Proj3 evs = project3 evs := by
  induction evs with
  | nil => rfl
  | cons ev rest ih =>
    have hE := h ev (List.mem_cons_self ..)
    have hR := ih (fun e hm => h e (List.mem_cons_of_mem _ hm))
    unfold ecdsa3Proj3 project3 at hR ⊢
    cases ev with
    | coreStep cid clk =>
      simp only [List.filter_cons, isEvent3, hR]
      rfl
    | pinChange _ | quantumTick _ _ =>
      simp only [List.filter_cons, isEvent3, hR]
      rfl
    | host _ | dmaReqSet _ => exact False.elim hE

/-! ## 2. Headline 1 — Unified 3-Core Static, SRAM, `BLEP-001` & FIFO/Channel Cert -/

/-- **Headline 1 (`ecdsa3bio_static_sram_blep001_cert`, ZERO Kraken TCB):**
Unified static certification across ALL THREE linked 3-BIO P-256 ECDSA binaries
(`p256_3core_c0`, `p256_3core_c1`, `p256_3core_c2`):
- `BLEP-001 == 0` (`checkBioHalfwords` and strict raw `checkBlep001RawHalfwords`) on all 3 cores,
- Strict 4 KiB private SRAM fit (`imageBytes + peakStackBytes ≤ 4096`, `imemWords ≤ 1024`) on all
  3 cores,
- Exact verified `.rodata` constants on Core 1 (`KN4`) and Core 2 (`constE0SgPZz`, `constE0SgN`,
  `n256R2`, `n256`),
- Daisy-chain Kahn protocol safety: every FIFO burst `< 9` (`≤ bioFifoDepth`), disjoint event
  setters/clearers, and zero Core `3` / `FIFO 3` contention! -/
theorem ecdsa3bio_static_sram_blep001_cert :
    (imemWordsOfImage p256_3core_c0).length ≤ 1024 ∧
    (imemWordsOfImage p256_3core_c1).length ≤ 1024 ∧
    (imemWordsOfImage p256_3core_c2).length ≤ 1024 ∧
    (checkBioHalfwords p256_3core_c0.execHalfwords = true ∧
      checkBlep001RawHalfwords p256_3core_c0.execHalfwords = true ∧
      p256_3core_c0.imageBytes + p256_3core_c0.peakStackBytes ≤ 4096 ∧
      p256_3core_c0.imageBytes = 0x0ec8) ∧
    (checkBioHalfwords p256_3core_c1.execHalfwords = true ∧
      checkBlep001RawHalfwords p256_3core_c1.execHalfwords = true ∧
      p256_3core_c1.imageBytes + p256_3core_c1.peakStackBytes ≤ 4096) ∧
    (checkBioHalfwords p256_3core_c2.execHalfwords = true ∧
      checkBlep001RawHalfwords p256_3core_c2.execHalfwords = true ∧
      p256_3core_c2.imageBytes + p256_3core_c2.peakStackBytes ≤ 4096) ∧
    (∀ st : P256KahnStage,
      (stageEvSetter st ≠ none → stageEvSetter st ≠ stageEvClearer st) ∧
      (stageEvClearer st ≠ none → stageEventBit st ≠ 0#24) ∧
      stageMaxFifoBurst st ≤ bioFifoDepth ∧
      stageEvSetter st ≠ some 3 ∧ stageEvClearer st ≠ some 3) := by
  have ⟨hf0, hf1, hf2⟩ := ecdsa3_all3_imem_fit
  have ⟨hc0, hc1, hc2, _, hst⟩ := ecdsa3_stage2_static_cert
  refine ⟨hf0, hf1, hf2, ⟨hc0.1, hc0.2.1, hc0.2.2.1, hc0.2.2.2.1⟩,
    ⟨hc1.1, hc1.2.1, hc1.2.2.1⟩, ⟨hc2.1, hc2.2.1, hc2.2.2.1⟩, fun st => ?_⟩
  exact ⟨(hst st).1, (hst st).2.1, (hst st).2.2,
    by cases st <;> decide, by cases st <;> decide⟩

/-! ## 3. Headline 2 — 3-Core Multi-Core Kahn Composition & Pure `ActiveCoresFair` Liveness -/

/-- **Headline 2 (`ecdsa3bio_kahn_compose_and_liveness`, ZERO Kraken TCB):**
Composes `Core0Driver` + `Core1Driver` + `Core2Driver` + `KahnProto` on `BioSystem`:
1. **51-Step `.coreStep`-Only Startup Wave (`40 C0 + 5 C1 + 6 C2`):** drains the 8-word secret
   nonce `k` from `FIFO 0` into Core `0` SRAM (`0x0ee8`), advances Cores `0, 1, 2` to their
   handshake entry PCs (`0x0800`, `0x089c`, `0x0866`), preserves `P256Ecdsa3ImemsLoaded` and
   `Ecdsa3Core3Untouched`, with bit-for-bit identical 4-core `corePcTrace` across arbitrary secrets.
2. **Real Linked-Binary Kahn Event Handshakes (`C2→C0 ev0`, `C0→C1 ev4`, `C0→C2 ev2`):** executes
   signal + wait pairs across Cores `0, 1, 2`, preserving `P256Ecdsa3ImemsLoaded` and
   `Ecdsa3Core3Untouched`.
3. **Pure 3-Core `ActiveCoresFair evs 7#4` Liveness & `Safely`:** under ANY infinite
   `IsCryptoEnvBioEvent` schedule with Core `3` disabled and Cores `0..2` scheduled fairly,
   `Ecdsa3FinalizeState012` guarantees `Ecdsa3LeadsTo` `Ecdsa3FinalizedState` and
   `Safely cryptoEnvStepTrans Ecdsa3FinalizedState s0`! -/
theorem ecdsa3bio_kahn_compose_and_liveness :
    (∀ {bio0 : BioSystem} {inp₁ inp₂ : P256Ecdsa3Input}
        (c0Clks c1Clks c2Clks : List (BitVec 30)),
      c0Clks.length = 40 → c1Clks.length = 5 → c2Clks.length = 6 →
      P256Ecdsa3ValidInput inp₁ → P256Ecdsa3ValidInput inp₂ →
      CryptoBioReadyState 7#4 P256Ecdsa3ImemsLoaded bio0 →
      let evs := ecdsa3StartupEvs c0Clks c1Clks c2Clks
      let s1 := feedP256Ecdsa3Inputs inp₁ bio0
      let s2 := feedP256Ecdsa3Inputs inp₂ bio0
      evs.length = 51 ∧
      (∀ ev ∈ evs, ∃ cid clk, ev = .coreStep cid clk) ∧
      (∃ s1', BioSystemSteps evs s1 s1' ∧
        P256Ecdsa3ImemsLoaded s1'.shared.imems ∧
        Ecdsa3Core3Untouched bio0 s1' ∧
        (s1'.cores.get 0).pc = 0x0800#32 ∧ (s1'.cores.get 0).trapped = false ∧
        (s1'.cores.get 1).pc = 0x089c#32 ∧ (s1'.cores.get 1).trapped = false ∧
        (s1'.cores.get 2).pc = 0x0866#32 ∧ (s1'.cores.get 2).trapped = false) ∧
      (∀ cid : CoreId, corePcTrace cid s1 evs = corePcTrace cid s2 evs)) ∧
    (∀ (sys : BioSystem),
      P256Ecdsa3ImemsLoaded sys.shared.imems →
      sys.coreEnabled.get 0 = true → sys.coreEnabled.get 1 = true → sys.coreEnabled.get 2 = true →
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
           P256Ecdsa3ImemsLoaded s'.shared.imems ∧ Ecdsa3Core3Untouched sys s') ∧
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
           P256Ecdsa3ImemsLoaded s'.shared.imems ∧ Ecdsa3Core3Untouched sys s') ∧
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
           P256Ecdsa3ImemsLoaded s'.shared.imems ∧ Ecdsa3Core3Untouched sys s')) ∧
    (∀ (s0 : BioSystem) (tr : Nat → BioSystem) (evs : Nat → BioEvent),
      Ecdsa3FinalizeState012 s0 → s0.coreEnabled.get 3 = false →
      tr 0 = s0 → (∀ i, IsCryptoEnvBioEvent (evs i)) →
      (∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1) →
      ActiveCoresFair evs 7#4 →
      Ecdsa3LeadsTo (fun _ => True) (fun i => Ecdsa3FinalizedState (tr i)) ∧
      Safely cryptoEnvStepTrans Ecdsa3FinalizedState s0) := by
  refine ⟨fun c0Clks c1Clks c2Clks h0 h1 h2 hI1 hI2 hR => ?_,
    fun sys hIm he0 he1 he2 => ecdsa3_kahn_event_handshakes sys hIm he0 he1 he2,
    fun s0 tr evs hI0 hD3 h0 hEv hSt hFair =>
      ecdsa3Finalize_coreFair_terminates s0 tr evs hI0 hD3 h0 hEv hSt hFair⟩
  obtain ⟨hl, hc, ⟨s1', hs, him, hst3, hp0, ht0, hp1, ht1, hp2, ht2, _⟩, hct⟩ :=
    ecdsa3_3core_startup_wave_exec c0Clks c1Clks c2Clks h0 h1 h2 hI1 hI2 hR
  exact ⟨hl, hc, ⟨s1', hs, him, hst3, hp0, ht0, hp1, ht1, hp2, ht2⟩, hct⟩

/-! ## 4. Headline 3 — End-to-End P-256 ECDSA Correctness (`k·G`, FIPS 186-4, `OnlineS`) -/

/-- **Headline 3 (`ecdsa3bio_p256_ecdsa_crypto_correct`, ZERO Kraken TCB):**
Ties the 3-core execution directly to:
1. 3-core comb decomposition of odd-adjusted scalar `k'` for `k·G`,
2. SafeGCD `ZZ⁻¹ mod p256` and Montgomery affine conversion `X·ZZ⁻¹ mod p256`,
3. SafeGCD `k⁻¹ mod n256` and signature scalar `s = (z + r·d)·k⁻¹ mod n256` matching
   `P256.OnlineS.EndToEnd.onlineSExpectedOut`, AND
4. Exact equality with FIPS 186-4 §4.1.3 `BoringSsl.Ref.ecdsaP256SignFixedWithNonce`
   (`r = (k·G).x mod n`, `(r, s)`)! -/
theorem ecdsa3bio_p256_ecdsa_crypto_correct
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
      divstep2Iter safeGcdSteps600 1 (n256 : Int) (k : Int) = (dk, fk, gk, mat) →
      let kInvM : Nat := ((fk * mat.v * (constE0SgN : Int)).emod (n256 : Int)).toNat
      let kInv : Nat := ordFromMont kInvM
      let dM := ordMontMul d n256R2
      let s3c := ordMontMul ((z + ordMontMul r dM) % n256) kInvM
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
  have h := ecdsa3_crypto_math_e2e (X := X) (ZZ := ZZ) hdig hk1 hk_lt hd1 hd_lt hZZ
  have hc2 := c2_rodata_constants_exact
  refine ⟨h.1, h.2.1, fun r dk fk gk mat hiter => ?_⟩
  have h2 := h.2.2 r dk fk gk mat (hc2.2.2.2.symm ▸ hiter)
  simpa only [hc2.2.1, hc2.2.2.1, hc2.2.2.2] using h2

/-! ## 5. Headline 4 — Constant-Time, Fabricated `qPicoRv32` RTL Lift & `RtlCycleSoundness` -/

/-- **Headline 4 (`ecdsa3bio_ct_and_qPicoRv32_rtl`, ZERO Kraken TCB):**
1. **Private SRAM Timing Framing:** `ImemRam.qImemRam_obs_irrelevant`.
2. **Universal-Schedule 4-Core `corePcTrace` CT:** for ANY two states `sA, sB` in
   `Ecdsa3FinalizeState012` with matching control state (arbitrary different secret registers and
   SRAM!) and ANY arbitrary Cluster-`012` `.coreStep` interleaving `evs`, `corePcTrace c sA evs =
   corePcTrace c sB evs` across ALL 4 cores (backed internally by full `(pc, memAddr?, status)`
   `bioObsTrace` equality in `ecdsa3Finalize_universal_obs_ct`).
3. **Fabricated `1,202`-FF `qPicoRv32` From-Reset Lift (`p256_3core_c{0,1,2}`):** direct
   `runPicoCoreStream` + `CoreBoundaryRel` hardware refinement from active-low reset under
   arbitrary `BusLive readys` wait states across ALL THREE linked binaries, paired with
   `RtlCycleSoundness.picoTraceCyclesImg` hardware cycle counts! -/
theorem ecdsa3bio_ct_and_qPicoRv32_rtl :
    (∀ st₁ st₂ : ImemRamState, ∀ inp : ImemRamIn,
      (qImemRam.stepFn st₁.toQ inp.toQ).2 = (qImemRam.stepFn st₂.toQ inp.toQ).2) ∧
    (∀ (sA sB : BioSystem) (evs : List BioEvent),
      Ecdsa3FinalizeState012 sA → Ecdsa3FinalizeState012 sB →
      (∀ c : CoreId, c ≠ 3 →
        (sA.cores.get c).trapped = (sB.cores.get c).trapped ∧
        (sA.cores.get c).pc = (sB.cores.get c).pc) →
      (sA.cores.get 3).pc = (sB.cores.get 3).pc →
      (∀ ev ∈ evs, ∃ cid : CoreId, cid ≠ 3 ∧ ∃ clk : BitVec 30, ev = .coreStep cid clk) →
      ∀ c : CoreId, corePcTrace c sA evs = corePcTrace c sB evs) ∧
    (∀ (q0 : PicoRv32State) (core0 : BioCoreState) (shared : BioSharedState)
        (rstInp : PicoRv32In) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat),
      BusLive readys → absBioRegs q0.cpuregs.regs = core0.regs → FetchNoQuantaRd q0.core.dec →
      rstInp.resetn = 0#1 → (∀ t, (envs t).quantum = false) →
      ImemMatchesImage (shared.imems.get 0) p256_3core_c0 →
      let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
      ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
        K ≥ 5 ∧ stepEnvs.length = 5 ∧ StreamSampleAligned envs (t0 + 1) K stepEnvs ∧
        let (core', shared') := bioCoreSteps 0 (BioCoreState.reset core0) shared stepEnvs
        runPicoCoreStream 0 qRst shared envs readys t0 (1 + K) = (q', shared') ∧
        CoreBoundaryRel 0 q' core' shared' ∧
        core'.pc = 0x07a8#32 ∧ core'.trapped = false ∧ shared' = shared) ∧
    (∀ (q0 : PicoRv32State) (core0 : BioCoreState) (shared : BioSharedState)
        (rstInp : PicoRv32In) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat),
      BusLive readys → absBioRegs q0.cpuregs.regs = core0.regs → FetchNoQuantaRd q0.core.dec →
      rstInp.resetn = 0#1 → (∀ t, (envs t).quantum = false) →
      ImemMatchesImage (shared.imems.get 1) p256_3core_c1 →
      let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
      ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
        K ≥ 5 ∧ stepEnvs.length = 5 ∧ StreamSampleAligned envs (t0 + 1) K stepEnvs ∧
        let (core', shared') := bioCoreSteps 1 (BioCoreState.reset core0) shared stepEnvs
        runPicoCoreStream 1 qRst shared envs readys t0 (1 + K) = (q', shared') ∧
        CoreBoundaryRel 1 q' core' shared' ∧
        core'.pc = 0x089c#32 ∧ core'.trapped = false ∧ shared' = shared) ∧
    (∀ (q0 : PicoRv32State) (core0 : BioCoreState) (shared : BioSharedState)
        (rstInp : PicoRv32In) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat),
      BusLive readys → absBioRegs q0.cpuregs.regs = core0.regs → FetchNoQuantaRd q0.core.dec →
      rstInp.resetn = 0#1 → (∀ t, (envs t).quantum = false) →
      ImemMatchesImage (shared.imems.get 2) p256_3core_c2 →
      let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
      ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
        K ≥ 6 ∧ stepEnvs.length = 6 ∧ StreamSampleAligned envs (t0 + 1) K stepEnvs ∧
        let (core', shared') := bioCoreSteps 2 (BioCoreState.reset core0) shared stepEnvs
        runPicoCoreStream 2 qRst shared envs readys t0 (1 + K) = (q', shared') ∧
        CoreBoundaryRel 2 q' core' shared' ∧
        core'.pc = 0x0866#32 ∧ core'.trapped = false ∧ shared' = shared) ∧
    (0 < picoTraceCyclesImg p256_3core_c0
      [0x0000#32, 0x0004#32, 0x07f6#32, 0x07fa#32, 0x07fc#32] 0x07a8#32 ∧
     0 < picoTraceCyclesImg p256_3core_c1
      [0x0000#32, 0x0004#32, 0x0976#32, 0x0978#32, 0x097a#32] 0x089c#32 ∧
     0 < picoTraceCyclesImg p256_3core_c2
      [0x0000#32, 0x0004#32, 0x085c#32, 0x085e#32, 0x0860#32, 0x0864#32] 0x0866#32) :=
  ⟨fun st₁ st₂ inp => qImemRam_obs_irrelevant st₁ st₂ inp,
   fun sA sB evs hA hB hCtrl hPc3 hevs =>
     (ecdsa3Finalize_universal_obs_ct sA sB evs hA hB hCtrl hPc3 hevs).2,
   c0_startup5_qPicoRv32_from_reset,
   c1_startup5_qPicoRv32_from_reset,
   c2_startup6_qPicoRv32_from_reset,
   ecdsa3_rtl_startup_cycles⟩

/-! ## 6. Headline 5 — BaoWeb `3+1` Live Co-Existence (`P256/Ecdsa3Bio ⊗ Ghash`) & Witness -/

/-- **Headline 5a (`ecdsa3bio_ghash_3plus1_hostReload_and_commute`, ZERO Kraken TCB):**
1. **Host Overlay Reload Preservation:** reloading Cores `0..2` with `p256_3core_c{0,1,2}` via
   `ecdsa3Reload012Evs true` leaves Core `3` bit-for-bit untouched (`Ecdsa3Core3Untouched`),
   preserving `GhashImemOk`, `GhashCore3PollReady`, `GhashCore3KeyInstalled`, `ghashMbTagY`, and
   `ghashMbAck`, while loading all 3 ECDSA images and resetting Cores `0..2` & FIFOs `0..2`.
2. **Exact Single-Step `3+1` Commutation:** any Cluster `012` ECDSA step (`cid ≠ 3`) commutes to
   a propositionally identical `BioSystem` with Core `3` GHASH at `pc = 0x10#32` (poll entry)! -/
theorem ecdsa3bio_ghash_3plus1_hostReload_and_commute :
    (∀ (sys : BioSystem), sys.coreEnabled.get 3 = true →
      let sf := ecdsa3RunTrace sys (ecdsa3Reload012Evs true)
      Ecdsa3Core3Untouched sys sf ∧
      P256Ecdsa3ImemsLoaded sf.shared.imems ∧
      (∀ c : CoreId, c ≠ 3 → sf.coreEnabled.get c = true ∧
        sf.cores.get c = (sys.cores.get c).reset ∧
        sf.shared.fifos.get c = (sys.shared.fifos.get c).clear) ∧
      (GhashImemOk sys.shared.imems → GhashImemOk sf.shared.imems) ∧
      (∀ jobs lastAck, GhashCore3PollReady (sys.cores.get 3) sys.shared jobs lastAck →
        GhashCore3PollReady (sf.cores.get 3) sf.shared jobs lastAck) ∧
      (∀ h, GhashCore3KeyInstalled sys.shared h → GhashCore3KeyInstalled sf.shared h) ∧
      ghashMbTagY sf.shared = ghashMbTagY sys.shared ∧
      ghashMbAck sf.shared = ghashMbAck sys.shared) ∧
    (∀ (s : BioSystem) (cid : CoreId) (clk0 clk3 : BitVec 30),
      cid ≠ 3 → Ecdsa3FinalizeState012 s → s.coreEnabled.get 3 = true →
      Ecdsa3FifoDisjointFrom3 s.shared.fifoEvents →
      GhashImemOk s.shared.imems → (s.cores.get 3).pendingWb = none →
      (s.cores.get 3).pc = 0x10#32 →
      (stepSystem (stepSystem s (.coreStep cid clk0)).1 (.coreStep 3 clk3)).1 =
        (stepSystem (stepSystem s (.coreStep 3 clk3)).1 (.coreStep cid clk0)).1) := by
  refine ⟨fun sys hen3 => ?_, fun s cid clk0 clk3 hc3 hI hen3 hdisj hIm3 hnp3 hpc3 => ?_⟩
  · have h := ecdsa3_hostReload012_preserves_ghash_core3 sys hen3
    have hEv : ecdsa3Reload012Evs true = ecdsa3HostReload012Evs true := rfl
    dsimp only
    rw [ecdsa3RunTrace_eq_runTrace, hEv]
    exact h
  · exact ecdsa3_ghash_step_commute s hc3 clk0 clk3 hI hen3 hdisj hIm3 hnp3
      (hpc3.symm ▸ pollPc_allowed3)

/-- **Headline 5b (`ecdsa3bio_ghash_3plus1_interleaved_and_multijob`, ZERO Kraken TCB):**
1. **Arbitrary-Interleaving `3+1` Projection + BDMA Filter Isolation:** interleaving Cluster `012`
   ECDSA (`Ecdsa3FinalizeState012`) with Core `3` Shoup-22 GHASH (`GhashUpdate` / `GhashOneShot`)
   matches independent projections (`Ecdsa3StateEq012`, `Ecdsa3Core3Untouched`), computes exact
   NIST SP 800-38D `ghashBlocksAcc`, maintains `GhashCore3PollReady` & `GhashCore3KeyInstalled`,
   and preserves every BDMA `Ecdsa3ProtectedExtWord`.
2. **Persistent Core `3` Multi-Job Composition:** reloading `p256_3core_c{0,1,2}` onto Cores `0..2`
   followed by `M` sequential Core `3` GHASH jobs (`setKey` / `update` / `oneShot`) preserves
   `GhashCore3PollReady`, `GhashCore3KeyInstalled`, and exact NIST SP 800-38D `ghashJobNextModel`.
3. **Joint `AllCoresFair` `3+1` Liveness:** under ANY infinite `IsCryptoEnvBioEvent` schedule
   satisfying `Ecdsa3AllCoresFair sched`, Core `3` reaches exact NIST SP 800-38D GHASH completion
   AND Cluster `012` satisfies `Ecdsa3LeadsTo` finalization progress! -/
theorem ecdsa3bio_ghash_3plus1_interleaved_and_multijob :
    (∀ {s0 : BioSystem} {jobs lastAck dmaBase : BitVec 32} {h : GhashBlock}
        {blocks : List GhashBlock} {isOneShot reloadH resetY : Bool}
        (evs : List BioEvent) (widx : BitVec 30),
      (reloadH = true → isOneShot = true) →
      Ecdsa3FinalizeState012 s0 → s0.coreEnabled.get 3 = true →
      Ecdsa3FifoDisjointFrom3 s0.shared.fifoEvents →
      GhashCore3PollReady (s0.cores.get 3) s0.shared jobs lastAck →
      ghashMbCmd s0.shared ≠ lastAck →
      ghashMbBody s0.shared ⟨0, by decide⟩ = (if isOneShot then 3#32 else 2#32) →
      ghashMbBody s0.shared ⟨2, by decide⟩ = dmaBase →
      ghashMbBody s0.shared ⟨3, by decide⟩ = BitVec.ofNat 32 blocks.length →
      (ghashMbBody s0.shared ⟨4, by decide⟩).getLsbD 0 = resetY →
      (ghashMbBody s0.shared ⟨4, by decide⟩).getLsbD 1 = reloadH →
      GhashDmaBufOk s0.shared.filter dmaBase blocks.length →
      GhashExtHasBlocks s0.shared dmaBase blocks →
      (if reloadH then ghashMbHKey s0.shared = h else GhashCore3KeyInstalled s0.shared h) →
      Ecdsa3ProtectedExtWord s0.shared.filter widx →
      (∀ ev ∈ evs, IsCryptoEnvBioEvent ev) →
      (ecdsa3Core3Clks evs).length =
        (if isOneShot then ghashOneShotSteps blocks.length reloadH resetY
         else ghashUpdateSteps blocks.length resetY) →
      let sf := ecdsa3RunTrace s0 evs
      let y0 := if resetY then GhashBlock.zero else ghashMbTagY s0.shared
      Ecdsa3StateEq012 sf (ecdsa3RunTrace s0 (ecdsa3Proj012 evs)) ∧
      Ecdsa3Core3Untouched sf (ecdsa3RunTrace s0 (ecdsa3Proj3 evs)) ∧
      Ecdsa3FinalizeState012 sf ∧
      GhashCore3PollReady (sf.cores.get 3) sf.shared (jobs + 1#32) (ghashMbCmd s0.shared) ∧
      GhashCore3KeyInstalled sf.shared h ∧
      ghashMbTagY sf.shared = ghashBlocksAcc h y0 blocks ∧
      ghashMbAck sf.shared = ghashMbCmd s0.shared ∧
      sf.shared.extMem.readWord widx = s0.shared.extMem.readWord widx ∧
      sf.shared.filter = s0.shared.filter) ∧
    (∀ (s0 : BioSystem) (m0 : Ecdsa3GhashModel) (jobs : List Ecdsa3GhashJob),
      s0.coreEnabled.get 3 = true →
      GhashCore3PollReady (s0.cores.get 3) s0.shared m0.jobsDone m0.lastAck →
      (∀ h, m0.curH? = some h → GhashCore3KeyInstalled s0.shared h) →
      ghashMbTagY s0.shared = m0.curTagY →
      (∀ j ∈ jobs,
        (∀ ev ∈ j.prepEvs, ∃ a d, ev = .host (.writeExtWord a d)) ∧
        j.clks.length = ghashJobStepCount j.spec ∧
        (∀ (s : BioSystem) (lA : BitVec 32) (h? : Option GhashBlock),
          ghashMbTagY (ecdsa3RunTrace s j.prepEvs).shared = ghashMbTagY s.shared ∧
          GhashJobPre (ecdsa3RunTrace s j.prepEvs).shared lA h? j.spec)) →
      let jobEvs : Ecdsa3GhashJob → List BioEvent := fun j =>
        j.prepEvs ++ (j.clks.map fun clk => BioEvent.coreStep 3 clk)
      let stepM : Ecdsa3GhashModel → Ecdsa3GhashJob → Ecdsa3GhashModel := fun m j =>
        let (nh, nt) := ghashJobNextModel m.curH? m.curTagY j.spec
        { jobsDone := m.jobsDone + 1#32, lastAck := ghashJobCmdSeq j.spec, curH? := nh,
          curTagY := nt }
      let mFin := jobs.foldl stepM m0
      let sReload := ecdsa3RunTrace s0 (ecdsa3Reload012Evs true)
      let sFin := ecdsa3RunTrace sReload (jobs.flatMap jobEvs)
      P256Ecdsa3ImemsLoaded sReload.shared.imems ∧
      GhashCore3PollReady (sFin.cores.get 3) sFin.shared mFin.jobsDone mFin.lastAck ∧
      (∀ h, mFin.curH? = some h → GhashCore3KeyInstalled sFin.shared h) ∧
      ghashMbTagY sFin.shared = mFin.curTagY) ∧
    (∀ {s0 : BioSystem} {jobs lastAck dmaBase : BitVec 32} {h : GhashBlock}
        {blocks : List GhashBlock} {isOneShot reloadH resetY : Bool}
        (sched : Nat → BioEvent),
      (reloadH = true → isOneShot = true) →
      Ecdsa3FinalizeState012 s0 → s0.coreEnabled.get 3 = true →
      Ecdsa3FifoDisjointFrom3 s0.shared.fifoEvents →
      GhashCore3PollReady (s0.cores.get 3) s0.shared jobs lastAck →
      ghashMbCmd s0.shared ≠ lastAck →
      ghashMbBody s0.shared ⟨0, by decide⟩ = (if isOneShot then 3#32 else 2#32) →
      ghashMbBody s0.shared ⟨2, by decide⟩ = dmaBase →
      ghashMbBody s0.shared ⟨3, by decide⟩ = BitVec.ofNat 32 blocks.length →
      (ghashMbBody s0.shared ⟨4, by decide⟩).getLsbD 0 = resetY →
      (ghashMbBody s0.shared ⟨4, by decide⟩).getLsbD 1 = reloadH →
      GhashDmaBufOk s0.shared.filter dmaBase blocks.length →
      GhashExtHasBlocks s0.shared dmaBase blocks →
      (if reloadH then ghashMbHKey s0.shared = h else GhashCore3KeyInstalled s0.shared h) →
      (∀ i, IsCryptoEnvBioEvent (sched i)) →
      Ecdsa3AllCoresFair sched →
      let tr := ecdsa3SchedTrace s0 sched
      let steps := if isOneShot then ghashOneShotSteps blocks.length reloadH resetY
                   else ghashUpdateSteps blocks.length resetY
      let y0 := if resetY then GhashBlock.zero else ghashMbTagY s0.shared
      (∃ j : Nat,
        countCore3Steps sched j = steps ∧
        GhashCore3PollReady ((tr j).cores.get 3) (tr j).shared
          (jobs + 1#32) (ghashMbCmd s0.shared) ∧
        GhashCore3KeyInstalled (tr j).shared h ∧
        ghashMbTagY (tr j).shared = ghashBlocksAcc h y0 blocks ∧
        ghashMbAck (tr j).shared = ghashMbCmd s0.shared ∧
        Ecdsa3FinalizeState012 (tr j)) ∧
      Ecdsa3LeadsTo (fun _ => True) (fun i =>
        Ecdsa3FinalizedState (tr i) ∨ steps < countCore3Steps sched i)) := by
  refine ⟨fun evs widx hRel hI hen3 hdisj hPoll hNew hOp hPtr hNum hF0 hF1 hBuf hDma hKey
      hProt hEv hSteps3 => ?_,
    fun s0 m0 jobs hen3 hPoll0 hKey0 hTag0 hJobsOk => ?_,
    fun sched hRel hI hen3 hdisj hPoll hNew hOp hPtr hNum hF0 hF1 hBuf hDma hKey hSched hFair => ?_⟩
  · have hP := ecdsa3_ghash_interleaved_projection evs widx hRel hI hen3 hdisj hPoll hNew hOp
      hPtr hNum hF0 hF1 hBuf hDma hKey hProt hEv (by rwa [← ecdsa3Core3Clks_eq])
    dsimp only
    rw [ecdsa3RunTrace_eq_runTrace, ecdsa3RunTrace_eq_runTrace, ecdsa3RunTrace_eq_runTrace,
      ecdsa3Proj012_eq evs hEv, ecdsa3Proj3_eq evs hEv]
    exact hP
  · let toJ : Ecdsa3GhashJob → Ghash3Plus1Job := fun j => ⟨j.prepEvs, j.spec, j.clks⟩
    let toM : Ecdsa3GhashModel → Ghash3Plus1Model := fun m =>
      ⟨m.jobsDone, m.lastAck, m.curH?, m.curTagY⟩
    have hOk : ∀ j ∈ jobs.map toJ,
        (∀ ev ∈ j.prepEvs, ∃ a d, ev = .host (.writeExtWord a d)) ∧
        j.clks.length = ghashJobStepCount j.spec ∧
        (∀ (s : BioSystem) (lA : BitVec 32) (h? : Option GhashBlock),
          ghashMbTagY (runTrace s j.prepEvs).shared = ghashMbTagY s.shared ∧
          GhashJobPre (runTrace s j.prepEvs).shared lA h? j.spec) := by
      intro j hj
      obtain ⟨j0, hj0, rfl⟩ := List.mem_map.mp hj
      obtain ⟨h1, h2, h3⟩ := hJobsOk j0 hj0
      exact ⟨h1, h2, fun s lA h? => by simpa [ecdsa3RunTrace_eq_runTrace] using h3 s lA h?⟩
    have hM := ecdsa3_ghash_persistent_multijob_3plus1 s0 (toM m0) (jobs.map toJ) hen3 hPoll0
      hKey0 hTag0 hOk
    dsimp only at hM ⊢
    have hFold : ∀ (l : List Ecdsa3GhashJob) (m : Ecdsa3GhashModel),
        (l.map toJ).foldl
          (fun (acc : Ghash3Plus1Model) (j : Ghash3Plus1Job) =>
            let (nh, nt) := ghashJobNextModel acc.curH? acc.curTagY j.spec
            { jobsDone := acc.jobsDone + 1#32, lastAck := ghashJobCmdSeq j.spec,
              curH? := nh, curTagY := nt })
          (toM m) =
        toM (l.foldl
          (fun (acc : Ecdsa3GhashModel) (j : Ecdsa3GhashJob) =>
            let (nh, nt) := ghashJobNextModel acc.curH? acc.curTagY j.spec
            { jobsDone := acc.jobsDone + 1#32, lastAck := ghashJobCmdSeq j.spec,
              curH? := nh, curTagY := nt }) m) := by
      intro l
      induction l with
      | nil =>
        intro m
        rfl
      | cons x xs ih =>
        intro m
        rw [List.map_cons, List.foldl_cons, List.foldl_cons]
        have hstep :
            (match ghashJobNextModel (toM m).curH? (toM m).curTagY (toJ x).spec with
             | (nh, nt) => Ghash3Plus1Model.mk ((toM m).jobsDone + 1#32)
                 (ghashJobCmdSeq (toJ x).spec) nh nt) =
            toM (match ghashJobNextModel m.curH? m.curTagY x.spec with
             | (nh, nt) => Ecdsa3GhashModel.mk (m.jobsDone + 1#32)
                 (ghashJobCmdSeq x.spec) nh nt) := by
          cases ghashJobNextModel m.curH? m.curTagY x.spec
          rfl
        rw [hstep]
        exact ih _
    have hFlat : (jobs.map toJ).flatMap
        (fun j => j.prepEvs ++ (j.clks.map fun clk => BioEvent.coreStep 3 clk)) =
        jobs.flatMap (fun j => j.prepEvs ++ (j.clks.map fun clk => BioEvent.coreStep 3 clk)) := by
      rw [List.flatMap_map]
    rw [hFold jobs m0, hFlat] at hM
    have hRelEv : ecdsa3Reload012Evs true = ecdsa3HostReload012Evs true := rfl
    rw [ecdsa3RunTrace_eq_runTrace, ecdsa3RunTrace_eq_runTrace, hRelEv]
    exact ⟨hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1⟩
  · have hL := ecdsa3_ghash_allCoresFair_liveness sched hRel hI hen3 hdisj hPoll hNew hOp hPtr
      hNum hF0 hF1 hBuf hDma hKey hSched hFair
    refine ⟨?_, fun i hi => ?_⟩
    · obtain ⟨j, hj1, hj2, hj3, hj4, hj5, hj6⟩ := hL.1
      refine ⟨j, hj1, ?_, ?_, ?_, ?_, ?_⟩ <;>
        · rw [ecdsa3SchedTrace_eq_schedTrace]
          assumption
    · obtain ⟨j, hij, hj⟩ := hL.2 i hi
      refine ⟨j, hij, ?_⟩
      dsimp only
      rw [ecdsa3SchedTrace_eq_schedTrace]
      exact hj

/-- **Headline 5c (`ecdsa3bio_ghash_3plus1_init_exists`, ZERO Kraken TCB):**
Constructive non-vacuous initial-state witness discharging EVERY precondition of Headlines 1–5b
simultaneously: pure 3-core `CryptoBioReadyState 7#4`, live `3+1` reset (`P256Ecdsa3ImemsLoaded`
× `GhashImemOk` × `Ifram0Window0Ok`), live `3+1` active (`Ecdsa3FinalizeState012` ×
post-boot `GhashCore3PollReady` × NIST SP 800-38D TC2 mailbox & DMA buffer × BDMA
`Ecdsa3ProtectedExtWord`), and `qPicoRv32` reset state! -/
theorem ecdsa3bio_ghash_3plus1_init_exists :
    ∃ (bio3Core bio3Plus1Reset bio3Plus1Live : BioSystem)
      (q0 : PicoRv32State) (core0 : BioCoreState) (rstInp : PicoRv32In)
      (widx : BitVec 30),
      CryptoBioReadyState 7#4 P256Ecdsa3ImemsLoaded bio3Core ∧
      bio3Core.coreEnabled.get 3 = false ∧
      P256Ecdsa3ImemsLoaded bio3Plus1Reset.shared.imems ∧
      GhashImemOk bio3Plus1Reset.shared.imems ∧
      Ifram0Window0Ok bio3Plus1Reset.shared.filter ∧
      bio3Plus1Reset.coreEnabled = ⟨true, true, true, true⟩ ∧
      Ecdsa3FifoDisjointFrom3 bio3Plus1Reset.shared.fifoEvents ∧
      Ecdsa3ProtectedExtWord bio3Plus1Reset.shared.filter widx ∧
      Ecdsa3FinalizeState012 bio3Plus1Live ∧
      bio3Plus1Live.coreEnabled.get 3 = true ∧
      Ecdsa3FifoDisjointFrom3 bio3Plus1Live.shared.fifoEvents ∧
      Ecdsa3ProtectedExtWord bio3Plus1Live.shared.filter widx ∧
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
      rstInp.resetn = 0#1 :=
  ecdsa3bio_ghash_3plus1_init_witness

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio
