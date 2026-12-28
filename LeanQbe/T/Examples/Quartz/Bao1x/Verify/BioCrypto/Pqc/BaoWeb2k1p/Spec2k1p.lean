/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.System
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesBioMachine
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.CoreFairLiveness
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.StaticThreePlusOne
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.ImageData2k1p
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.StaticCerts2k1p
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.LiveRank
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.Safely

/-!
# Zero-Kraken-TCB Specification Types for BaoWeb `2K+1P` ML-KEM-768 (`Pqc.BaoWeb2k1p.Spec2k1p`)

Pure architectural predicates over `BioIsa.BioSystem`, `BioRegs`, `BoringSsl.Ref.MlKem768`,
`StaticThreePlusOne`, `CoreFairLiveness`, `ImemRam`, and `CoreRefinesBioMachine` with **ZERO
Kraken TCB types** (`Kraken.RISCV.*`, `Kraken.Effects`, `LeakTrace`, `CoreIoExec`, etc.):
- `BaoWeb2k1pImemsLoaded`, `BaoWeb2k1pEvCfg`, `BaoWeb2k1pReady`
- `CoreGprsScrubbed`, `KeccakSeedBufScrubbed`, `BaoWeb2k1pHaltedScrubbed`
- `Core3Untouched` (strict `StateEq3` + `FIFO3` + `eventBits` + `fifoEvents` + `gpio` isolation)
- `baoExtObs`, `baoExtObsTrace` (external BDMA + PC + status observation paired with private
  4 KiB SRAM `ImemRam.qImemRam_obs_irrelevant`)
- `BaoWeb2k1pMode` (`keyGen`, `encaps`, `decaps`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

/-! ## 1. 3-Core Ready, Imem, Event-Config, Scrub, & Core 3 Isolation Predicates -/

/-- Cores `0, 1, 2` private IMEMs hold the exact SHA-256-pinned linked images
`baoweb_2k1p_768_c0`, `baoweb_2k1p_768_c1`, and `baoweb_2k1p_768_c2`. -/
def BaoWeb2k1pImemsLoaded (imems : Vec4 Imem) : Prop :=
  ImemMatchesImage (imems.get 0) baoweb_2k1p_768_c0 ∧
  ImemMatchesImage (imems.get 1) baoweb_2k1p_768_c1 ∧
  ImemMatchesImage (imems.get 2) baoweb_2k1p_768_c2

/-- Hardware FIFO-empty event configuration for all 3 BaoWeb `2K+1P` cores (`ev[24]` on FIFO 0,
`ev[26]` on FIFO 1, `ev[28]` on FIFO 2) with strict `FifoEventsDisjointFrom3` (FIFO 3 slots 6 & 7
disabled for live Core 3 GHASH). -/
def BaoWeb2k1pEvCfg (cfg : FifoEventConfig) : Prop :=
  cfg.eqMask.getLsbD 0 = true ∧ cfg.level0 = 0#4 ∧
  cfg.eqMask.getLsbD 2 = true ∧ cfg.level2 = 0#4 ∧
  cfg.eqMask.getLsbD 4 = true ∧ cfg.level4 = 0#4 ∧
  FifoEventsDisjointFrom3 cfg

/-- Canonical hardware FIFO-empty event configuration satisfying `BaoWeb2k1pEvCfg`. -/
def baoweb2k1pDefaultEvCfg : FifoEventConfig :=
  { eqMask := 0b00010101#8 }

theorem baoweb2k1pDefaultEvCfg_ok : BaoWeb2k1pEvCfg baoweb2k1pDefaultEvCfg := by
  refine ⟨by decide, rfl, by decide, rfl, by decide, rfl, ?_⟩
  exact (fifoEventsDisjointFrom3Bool_iff _).mp (by decide)

/-- All 3 BaoWeb `2K+1P` cores (`0, 1, 2`) are enabled at `_start` (`pc = 0#32`), loaded with
their certified SHA-256-pinned binaries, with empty FIFOs `0..2` and `BaoWeb2k1pEvCfg`. -/
def BaoWeb2k1pReady (sys : BioSystem) : Prop :=
  (∀ c : CoreId, c ≠ 3 →
    sys.coreEnabled.get c = true ∧
    (sys.cores.get c).trapped = false ∧
    (sys.cores.get c).pendingWb = none ∧
    (sys.cores.get c).pc = 0#32) ∧
  BaoWeb2k1pImemsLoaded sys.shared.imems ∧
  BaoWeb2k1pEvCfg sys.shared.fifoEvents ∧
  (∀ f : FifoId, f ≠ 3 → (sys.shared.fifos.get f).entries = [])

/-- Pure zero-Kraken-TCB secret GPR scrub predicate (`X5..X15 = 0`, `gpioMask = 0`, matching
`t0..t2, s0, s1, a0..a5, x26` scrubbed by `.L_cmd_halt`). -/
def CoreGprsScrubbed (c : BioCoreState) : Prop :=
  c.regs.X5 = 0#32 ∧ c.regs.X6 = 0#32 ∧ c.regs.X7 = 0#32 ∧
  c.regs.X8 = 0#32 ∧ c.regs.X9 = 0#32 ∧ c.regs.X10 = 0#32 ∧
  c.regs.X11 = 0#32 ∧ c.regs.X12 = 0#32 ∧ c.regs.X13 = 0#32 ∧
  c.regs.X14 = 0#32 ∧ c.regs.X15 = 0#32 ∧ c.gpioMask = 0#32

/-- Pure zero-Kraken-TCB `K_SEED_BUF` (`stk[235..242]`, private SRAM words `1015..1022` at
`0x0c30 + 4*235 = 0x0fdc`) zero-scrub predicate for Core 0 & Core 1. -/
def KeccakSeedBufScrubbed (cid : CoreId) (sh : BioSharedState) : Prop :=
  ∀ j < 8, (sh.imems.get cid).readWord (BitVec.ofNat 10 (1015 + j)) = 0#32

/-- Complete 3-core halted & secret-scrubbed postcondition (`c0` trapped at `0x03ec` with GPRs +
`K_SEED_BUF` zeroed; `c1` trapped at `0x0360` with GPRs + `K_SEED_BUF` zeroed; `c2` trapped at
`0x0c8` with GPRs zeroed). -/
def BaoWeb2k1pHaltedScrubbed (sys : BioSystem) : Prop :=
  (sys.cores.get 0).trapped = true ∧ (sys.cores.get 0).pc = 0x03ec#32 ∧
  CoreGprsScrubbed (sys.cores.get 0) ∧ KeccakSeedBufScrubbed 0 sys.shared ∧
  (sys.cores.get 1).trapped = true ∧ (sys.cores.get 1).pc = 0x0360#32 ∧
  CoreGprsScrubbed (sys.cores.get 1) ∧ KeccakSeedBufScrubbed 1 sys.shared ∧
  (sys.cores.get 2).trapped = true ∧ (sys.cores.get 2).pc = 0x0c8#32 ∧
  CoreGprsScrubbed (sys.cores.get 2)

/-- Strict Core 3 & `FIFO3` isolation frame: Core 3 architectural state, Core 3 enable bit,
Core 3 IMEM, `FIFO3`, external BDMA `extMem`, BDMA `filter`, `eventBits`, `fifoEvents`, and
`gpio` are all bit-for-bit identical between `sys₀` and `sys₁`. -/
def Core3Untouched (sys₀ sys₁ : BioSystem) : Prop :=
  StateEq3 sys₀ sys₁ ∧
  sys₁.shared.eventBits = sys₀.shared.eventBits ∧
  sys₁.shared.fifoEvents = sys₀.shared.fifoEvents ∧
  sys₁.shared.gpio = sys₀.shared.gpio

theorem Core3Untouched.refl (s : BioSystem) : Core3Untouched s s :=
  ⟨.refl s, rfl, rfl, rfl⟩

theorem Core3Untouched.trans {s₁ s₂ s₃ : BioSystem}
    (h₁ : Core3Untouched s₁ s₂) (h₂ : Core3Untouched s₂ s₃) : Core3Untouched s₁ s₃ :=
  ⟨h₁.1.trans h₂.1, h₂.2.1.trans h₁.2.1, h₂.2.2.1.trans h₁.2.2.1, h₂.2.2.2.trans h₁.2.2.2⟩

theorem baoWeb2k1pReady_of_eq012 {s₁ s₂ : BioSystem} (h012 : StateEq012 s₁ s₂)
    (hR : BaoWeb2k1pReady s₁) : BaoWeb2k1pReady s₂ := by
  refine ⟨fun c hc => ?_, ?_, ?_, fun f hf => ?_⟩
  · rw [← h012.1 c hc, ← h012.2.1 c hc]
    exact hR.1 c hc
  · rcases hR.2.1 with ⟨h0, h1, h2⟩
    exact ⟨h012.2.2.1 0 (by decide) ▸ h0, h012.2.2.1 1 (by decide) ▸ h1,
      h012.2.2.1 2 (by decide) ▸ h2⟩
  · exact h012.2.2.2.2.2 ▸ hR.2.2.1
  · rw [← h012.2.2.2.1 f hf]
    exact hR.2.2.2 f hf

theorem baoWeb2k1pHaltedScrubbed_of_eq012 {s₁ s₂ : BioSystem} (h012 : StateEq012 s₁ s₂)
    (hH : BaoWeb2k1pHaltedScrubbed s₁) : BaoWeb2k1pHaltedScrubbed s₂ := by
  rcases hH with ⟨h0t, h0p, h0g, h0s, h1t, h1p, h1g, h1s, h2t, h2p, h2g⟩
  have h0c := h012.1 0 (by decide)
  have h1c := h012.1 1 (by decide)
  have h2c := h012.1 2 (by decide)
  have h0i := h012.2.2.1 0 (by decide)
  have h1i := h012.2.2.1 1 (by decide)
  refine ⟨h0c ▸ h0t, h0c ▸ h0p, h0c ▸ h0g, fun j hj => h0i ▸ h0s j hj,
    h1c ▸ h1t, h1c ▸ h1p, h1c ▸ h1g, fun j hj => h1i ▸ h1s j hj,
    h2c ▸ h2t, h2c ▸ h2p, h2c ▸ h2g⟩

/-! ## 2. Physical Hardware Observation Masking (`baoExtObs` + `qImemRam_obs_irrelevant`) -/

/-- Project a `BioObsEvent` to Baochip-1x's externally observable microarchitectural leakage
`(pc, extMemAddr?, status)`: private 4 KiB local SRAM accesses (`isLocalRamAddr a = true`,
hardware-proved observation-irrelevant by `ImemRam.qImemRam_obs_irrelevant`) are masked to `none`,
while EVERY external BDMA bus address (`isLocalRamAddr a = false`), `pc`, and `status` is kept! -/
def baoExtObsOfEvent (e : BioObsEvent) : BioObsEvent :=
  { e with
    memAddr? := match e.memAddr? with
      | some a => if isLocalRamAddr a then none else some a
      | none => none }

/-- Per-core externally observable `(pc, extMemAddr?, status)` trace along an arbitrary
`BioEvent` schedule `evs`. -/
noncomputable def baoExtObsTrace (cid : CoreId) (sys : BioSystem) (evs : List BioEvent) :
    List BioObsEvent :=
  (bioObsTrace cid sys evs).map baoExtObsOfEvent

theorem baoExtObsTrace_eq_of_bioObsTrace_eq {cid : CoreId} {s₁ s₂ : BioSystem}
    {evs₁ evs₂ : List BioEvent}
    (h : bioObsTrace cid s₁ evs₁ = bioObsTrace cid s₂ evs₂) :
    baoExtObsTrace cid s₁ evs₁ = baoExtObsTrace cid s₂ evs₂ := by
  unfold baoExtObsTrace
  rw [h]

/-! ## 3. ML-KEM-768 High-Level Operation Mode Tag -/

/-- High-level ML-KEM-768 cryptographic operation executed on BaoWeb `2K+1P` Cores `0..2`. -/
inductive BaoWeb2k1pOp where
  | keyGen (d z : List UInt8)
  | encaps (ek m : List UInt8)
  | decaps (dk ct : List UInt8)
  deriving Repr, DecidableEq

/-- Pure FIPS 203 (`BoringSsl.Ref.MlKem768`) validity predicate for a `BaoWeb2k1pOp`. -/
def BaoWeb2k1pOp.Valid : BaoWeb2k1pOp → Prop
  | .keyGen d z => d.length = 32 ∧ (mlkem768KeyGenInternal d z).isSome = true
  | .encaps ek m => m.length = 32 ∧ (mlkem768EncapsInternal ek m).isSome = true
  | .decaps dk ct =>
      dk.length = mlkem768DkBytes ∧ ct.length = mlkem768CtBytes ∧
      (mlkem768DecapsInternal dk ct).isSome = true

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
