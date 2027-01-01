/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.SeqCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Generic N-Core Kahn Process Network Composer (`KrakenKit.KahnMultiCore`)

Zero-Kraken-TCB multi-core Kahn Process Network composition layer for 1-, 3-, and 4-core
Baochip-1x BIO crypto topologies, lowering `SeqCore.CoreIoExec` proofs directly into
`MultiCoreKahn.mkMultiCoreBioContract`, `Safely`, `LiveRank`, timing-only CT (with
`ImemRam.qImemRam_obs_irrelevant` for `O(1)` private-SRAM indexing), and fabricated `1,202`-FF
`qPicoRv32` per-core refinement:

1. **`CoreIoExec` → `MultiCoreWaveStep` & `corePcTrace` Erasure:** lifts per-core `CoreIoExec`
   spans to `.coreStep`-only `MultiCoreWaveStep`s, proving exact `corePcTrace` equality across
   secret inputs (erasing `CTByteSem` / `CtProfile.bao1x` at the boundary).
2. **N-Core Topologies (`1`, `3`, `4` Cores) & SPSC FIFO Rings (Depth `≤ 8`):** permanent
   unidirectional SPSC rings (`p256_ecdh_3core`: 1 startup `mv x28`, 0 `mv x29`) and multi-phase
   SPSC FIFO batch push/pop laws.
3. **Totally-Ordered Daisy-Chain Events (`ev0..ev5`, `priority_demux`-Race-Free):** `x27` mask
   reload, pre-set blocking stutter safety, staggered `mv x28` wakeups, and `mv x29` bit clear
   restoring disjoint event masks.
4. **Composable `KahnWavePlan` & `KahnMultiCoreSpec` → `mkMultiCoreBioContract` + `qPicoRv32`:**
   one-shot lowering to zero-Kraken-TCB `BioCryptoOpContract`, `Safely`, `LiveRank`, timing-only
   CT + `qImemRam_obs_irrelevant`, and per-core `1,202`-FF `qPicoRv32` lift.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

open Kraken
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

/-! ## 1. `CoreIoExec` → `MultiCoreWaveStep` & `corePcTrace` Erasure (Zero Kraken) -/

/-- All 4 BIO cores have identical architectural PCs in `s₁` and `s₂`. -/
def AllCorePcsEq (s₁ s₂ : BioSystem) : Prop :=
  ∀ cid : CoreId, (s₁.cores.get cid).pc = (s₂.cores.get cid).pc

theorem AllCorePcsEq.refl (s : BioSystem) : AllCorePcsEq s s := fun _ => rfl

theorem AllCorePcsEq.trans {s₁ s₂ s₃ : BioSystem}
    (h₁ : AllCorePcsEq s₁ s₂) (h₂ : AllCorePcsEq s₂ s₃) : AllCorePcsEq s₁ s₃ :=
  fun cid => (h₁ cid).trans (h₂ cid)

/-- Lift any per-core `CoreIoExec` on enabled core `cid` directly to a `.coreStep`-only
`MultiCoreWaveStep` on `BioSystem`. -/
noncomputable def coreIoExec_to_waveStep {cid : CoreId} {sys : BioSystem}
    {clks : List (BitVec 30)} {c₁ : BioCoreState} {sh₁ : BioSharedState}
    {ops : List BioIoOp} {pcs : List (BitVec 32)}
    (hen : sys.coreEnabled.get cid = true)
    (h : CoreIoExec cid (sys.cores.get cid) sys.shared clks c₁ sh₁ ops pcs) :
    MultiCoreWaveStep sys { sys with cores := sys.cores.set cid c₁, shared := sh₁ } :=
  ⟨clks.map fun clk => .coreStep cid clk,
   fun _ hm =>
     let ⟨clk, _, hEq⟩ := List.mem_map.mp hm
     ⟨cid, clk, hEq.symm⟩,
   by
     have hl := bioSystemSteps_coreRun_lift sys cid clks hen
     rwa [h.run_eq] at hl⟩

/-- Exact self-core PC trace of a `CoreIoExec` wave: `pcs ++ [c₁.pc]`.
Erases `CTByteSem` / `CtProfile.bao1x` leakage projections directly into `BioSystem.corePcTrace`. -/
theorem coreIoExec_corePcTrace_self {cid : CoreId} {sys : BioSystem}
    {clks : List (BitVec 30)} {c₁ : BioCoreState} {sh₁ : BioSharedState}
    {ops : List BioIoOp} {pcs : List (BitVec 32)}
    (hen : sys.coreEnabled.get cid = true)
    (h : CoreIoExec cid (sys.cores.get cid) sys.shared clks c₁ sh₁ ops pcs) :
    corePcTrace cid sys (clks.map fun clk => .coreStep cid clk) = pcs ++ [c₁.pc] := by
  let f : Fin (clks.length + 1) → BitVec 32 := fun i =>
    if hi : i.val < clks.length then pcs[i.val]'(h.pcs_len.symm ▸ hi) else c₁.pc
  rw [corePcTrace_coreRun_self sys cid clks hen f fun k hk => by
    dsimp only [f]
    by_cases hlt : k < clks.length
    · rw [dite_eq_left hlt]
      exact h.pcs_at k hlt
    · rw [dite_eq_right hlt, show k = clks.length by omega, List.take_length, h.run_eq]]
  apply List.ext_getElem (by simp [h.pcs_len])
  intro i hi₁ _
  simp only [List.getElem_ofFn, f]
  by_cases hlt : i < clks.length
  · rw [dite_eq_left hlt, List.getElem_append_left (h.pcs_len.symm ▸ hlt)]
  · rw [dite_eq_right hlt, List.getElem_append_right (by have := h.pcs_len; omega)]
    simp [show i = clks.length by simp at hi₁; omega, h.pcs_len]

/-- Exact other-core PC trace of a `CoreIoExec` wave (`other ≠ cid`): constant replicate. -/
theorem coreIoExec_corePcTrace_other {cid other : CoreId} (hne : other ≠ cid)
    {sys : BioSystem} {clks : List (BitVec 30)}
    (hen : sys.coreEnabled.get cid = true) :
    corePcTrace other sys (clks.map fun clk => .coreStep cid clk) =
      List.replicate (clks.length + 1) (sys.cores.get other).pc :=
  corePcTrace_coreRun_other sys cid other hne clks hen

/-- Two systems with equal initial PCs executing `CoreIoExec` on core `cid` with identical
step count, identical `pcs`, and identical post-PC `c₁.pc = c₂.pc` have identical `corePcTrace`
on ALL 4 cores and preserve `AllCorePcsEq`. -/
theorem coreIoExec_wave_pc_ct {cid : CoreId} {s₁ s₂ : BioSystem}
    {clks : List (BitVec 30)} {c₁ c₂ : BioCoreState} {sh₁ sh₂ : BioSharedState}
    {ops₁ ops₂ : List BioIoOp} {pcs : List (BitVec 32)}
    (hpcs : AllCorePcsEq s₁ s₂)
    (hen₁ : s₁.coreEnabled.get cid = true) (hen₂ : s₂.coreEnabled.get cid = true)
    (h₁ : CoreIoExec cid (s₁.cores.get cid) s₁.shared clks c₁ sh₁ ops₁ pcs)
    (h₂ : CoreIoExec cid (s₂.cores.get cid) s₂.shared clks c₂ sh₂ ops₂ pcs)
    (hPostPc : c₁.pc = c₂.pc) :
    (∀ other : CoreId,
      corePcTrace other s₁ (clks.map fun clk => .coreStep cid clk) =
        corePcTrace other s₂ (clks.map fun clk => .coreStep cid clk)) ∧
    AllCorePcsEq
      { s₁ with cores := s₁.cores.set cid c₁, shared := sh₁ }
      { s₂ with cores := s₂.cores.set cid c₂, shared := sh₂ } := by
  refine ⟨fun other => ?_, fun other => ?_⟩
  · by_cases ho : other = cid
    · subst ho
      rw [coreIoExec_corePcTrace_self hen₁ h₁, coreIoExec_corePcTrace_self hen₂ h₂, hPostPc]
    · rw [coreIoExec_corePcTrace_other ho hen₁, coreIoExec_corePcTrace_other ho hen₂, hpcs other]
  · by_cases ho : other = cid
    · subst ho
      simpa [Vec4.get_set_same] using hPostPc
    · simp only [Vec4.get_set_of_ne _ (Ne.symm ho)]
      exact hpcs other

/-- Compositional `corePcTrace` equality across concatenated `MultiCoreWaveStep`s. -/
theorem wave_pc_ct_trans {s₁ s₁' s₁'' s₂ s₂' s₂'' : BioSystem}
    (w₁ : MultiCoreWaveStep s₁ s₁') (w₁' : MultiCoreWaveStep s₁' s₁'')
    (w₂ : MultiCoreWaveStep s₂ s₂') (w₂' : MultiCoreWaveStep s₂' s₂'')
    (h1 : ∀ cid, corePcTrace cid s₁ w₁.evs = corePcTrace cid s₂ w₂.evs)
    (h2 : ∀ cid, corePcTrace cid s₁' w₁'.evs = corePcTrace cid s₂' w₂'.evs) :
    ∀ cid, corePcTrace cid s₁ (w₁.trans w₁').evs = corePcTrace cid s₂ (w₂.trans w₂').evs :=
  fun cid => corePcTrace_append_eq w₁.steps w₂.steps (h1 cid) (h2 cid)

/-! ## 2. N-Core Topologies (`1`, `3`, `4` Cores) & Inactive-Core Inertness -/

/-- Canonical active-core bitmasks for 1-core (`C0`), 3-core (`C0..C2`), and 4-core (`C0..C3`). -/
def bioMask1 : BitVec 4 := 1#4
def bioMask3 : BitVec 4 := 7#4
def bioMask4 : BitVec 4 := 15#4

/-- Any inactive core (`coreEnabled.get cid = false`) is permanently inert under arbitrary
`.coreStep cid clk` traces. -/
theorem inactiveCore_inert_trace (sys : BioSystem) (cid : CoreId) (clks : List (BitVec 30))
    (hdis : sys.coreEnabled.get cid = false) :
    BioSystemSteps (clks.map fun clk => .coreStep cid clk) sys sys := by
  induction clks with
  | nil => exact .nil sys
  | cons clk _ ih =>
    exact .cons (stepSystem_coreStep_disabled_eq sys cid clk hdis) ih

/-- Single-step zero-IO `CoreIoExec` steps on distinct cores commute to identical `BioSystem`s. -/
theorem kahn_local_coreIoExec_commute (sys : BioSystem) {c₁ c₂ : CoreId} (hne : c₁ ≠ c₂)
    {clk₁ clk₂ : BitVec 30} {cs₁ cs₂ : BioCoreState} {sh₁ sh₂ : BioSharedState}
    {pcs₁ pcs₂ : List (BitVec 32)}
    (h₁ : CoreIoExec c₁ (sys.cores.get c₁) sys.shared [clk₁] cs₁ sh₁ [] pcs₁)
    (h₂ : CoreIoExec c₂ (sys.cores.get c₂) sys.shared [clk₂] cs₂ sh₂ [] pcs₂) :
    (stepSystem (stepSystem sys (.coreStep c₁ clk₁)).1 (.coreStep c₂ clk₂)).1 =
      (stepSystem (stepSystem sys (.coreStep c₂ clk₂)).1 (.coreStep c₁ clk₁)).1 := by
  have hstepEq : ∀ {cid : CoreId} {clk : BitVec 30} {cs : BioCoreState} {sh : BioSharedState}
      {pcs : List (BitVec 32)},
      CoreIoExec cid (sys.cores.get cid) sys.shared [clk] cs sh [] pcs →
      (stepCore cid (sys.cores.get cid) sys.shared { quantum := false, clkCount := clk }).2.1 =
        sh := fun h => by
    have hr := h.run_eq
    simp only [nonQuantumEnvs, List.map_cons, List.map_nil, bioCoreSteps] at hr
    rcases hst : stepCore _ (sys.cores.get _) sys.shared { quantum := false, clkCount := _ } with
      ⟨_, sh', _⟩
    rw [hst] at hr
    exact (Prod.mk.inj hr).2
  exact kahn_local_steps_commute sys hne clk₁ clk₂
    (hstepEq h₁ ▸ h₁.localStepFrame) (hstepEq h₂ ▸ h₂.localStepFrame)

/-! ## 3. SPSC FIFO Channel Discipline (Depth `≤ 8`) & Permanent Unidirectional Ring -/

/-- A single-producer single-consumer (SPSC) hardware FIFO channel bounded by `bioFifoDepth = 8`. -/
structure SpscChannel where
  fid : FifoId
  producer : CoreId
  consumer : CoreId
  maxInFlight : Nat
  hbound : maxInFlight ≤ bioFifoDepth
  deriving DecidableEq

/-- A permanent unidirectional SPSC FIFO ring with startup-only `mv x28` broadcast and `0` `mv x29`
clears (models `p256_ecdh_3core`: `F0: C2→C0`, `F1: C0→C1`, `F2: C1→C2`, `F3: C1→C0`). -/
structure PermanentSpscRing where
  mask : BitVec 4
  channels : List SpscChannel
  startupSetter : CoreId
  startupBit : Fin 24
  zeroEventClears : Bool := true

/-- Static well-formedness check for a `PermanentSpscRing`: every channel's endpoints are active
under `mask`, `startupSetter` is active, and each `FifoId` has at most one channel. -/
def checkPermanentSpscRing (r : PermanentSpscRing) : Bool :=
  r.zeroEventClears &&
  r.mask.getLsbD r.startupSetter.val &&
  r.channels.all (fun ch =>
    r.mask.getLsbD ch.producer.val && r.mask.getLsbD ch.consumer.val &&
    ch.producer != ch.consumer && ch.maxInFlight ≤ bioFifoDepth) &&
  (r.channels.map SpscChannel.fid).Nodup

/-- Exact `p256_ecdh_3core` post-`ev0` permanent unidirectional SPSC FIFO ring (`F0..F3`,
1 startup `mv x28` from `C0` on `ev0`, 0 `mv x29`). -/
def p256Ecdh3CoreRing : PermanentSpscRing :=
  { mask := bioMask3
    channels :=
      [ ⟨⟨0, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, 8, by decide⟩
      , ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, 8, by decide⟩
      , ⟨⟨2, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, 8, by decide⟩
      , ⟨⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, 8, by decide⟩ ]
    startupSetter := ⟨0, by decide⟩
    startupBit := ⟨0, by decide⟩
    zeroEventClears := true }

theorem p256Ecdh3CoreRing_wf : checkPermanentSpscRing p256Ecdh3CoreRing = true := by decide

/-- Exact shared-state effect of a batch of `fifoPush` ops on FIFO `fid` within depth `≤ 8`. -/
theorem applyBioIoOps_fifoPush_batch (sh : BioSharedState) (fid : FifoId) (ws : List (BitVec 32))
    (hcap : (sh.fifos.get fid).entries.length + ws.length ≤ bioFifoDepth) :
    let sh' := applyBioIoOps sh (ws.map (.fifoPush fid))
    (sh'.fifos.get fid).entries = (sh.fifos.get fid).entries ++ ws ∧
    (∀ f' : FifoId, f' ≠ fid → sh'.fifos.get f' = sh.fifos.get f') ∧
    sh'.eventBits = sh.eventBits ∧ sh'.imems = sh.imems ∧ sh'.gpio = sh.gpio := by
  induction ws generalizing sh with
  | nil => exact ⟨by simp [applyBioIoOps], fun _ _ => rfl, rfl, rfl, rfl⟩
  | cons w rest ih =>
    have hwr : (sh.fifos.get fid).writable = true := by
      simp only [BioFifo.writable, decide_eq_true_eq]
      simp only [List.length_cons] at hcap
      omega
    let sh1 := applyBioIoOp sh (.fifoPush fid w)
    have hF1 : (sh1.fifos.get fid).entries = (sh.fifos.get fid).entries ++ [w] := by
      simp [sh1, applyBioIoOp, Vec4.get_set_same, BioFifo.push, hwr]
    obtain ⟨hE, hO, hEv, hIm, hGp⟩ := ih sh1 (by simp [hF1] at hcap ⊢; omega)
    exact ⟨by simpa [applyBioIoOps, sh1, hF1, List.append_assoc] using hE,
      fun f' hf => (hO f' hf).trans (Vec4.get_set_of_ne _ hf.symm _), hEv, hIm, hGp⟩

/-- Exact shared-state effect of a batch of `fifoPop` ops draining prefix `ws` from FIFO `fid`. -/
theorem applyBioIoOps_fifoPop_batch (sh : BioSharedState) (fid : FifoId)
    (ws rem : List (BitVec 32)) (hent : (sh.fifos.get fid).entries = ws ++ rem) :
    let sh' := applyBioIoOps sh (ws.map (.fifoPop fid))
    (sh'.fifos.get fid).entries = rem ∧
    (∀ f' : FifoId, f' ≠ fid → sh'.fifos.get f' = sh.fifos.get f') ∧
    sh'.eventBits = sh.eventBits ∧ sh'.imems = sh.imems ∧ sh'.gpio = sh.gpio := by
  induction ws generalizing sh with
  | nil => exact ⟨by simpa [applyBioIoOps] using hent, fun _ _ => rfl, rfl, rfl, rfl⟩
  | cons w rest ih =>
    let sh1 := applyBioIoOp sh (.fifoPop fid w)
    have hF1 : (sh1.fifos.get fid).entries = rest ++ rem := by
      simp only [sh1, applyBioIoOp, Vec4.get_set_same]
      cases hf : sh.fifos.get fid
      simp_all [BioFifo.pop]
    obtain ⟨hE, hO, hEv, hIm, hGp⟩ := ih sh1 hF1
    exact ⟨hE, fun f' hf => (hO f' hf).trans (Vec4.get_set_of_ne _ hf.symm _), hEv, hIm, hGp⟩

/-! ## 4. Totally-Ordered Daisy-Chain Events (`ev0..ev5`, `priority_demux`-Race-Free) -/

/-- 24-bit hardware event bitmask (`1 << bit`) for `mv x28` / `mv x29`. -/
def eventBitMask24 (bit : Fin 24) : BitVec 24 := 1#24 <<< bit.val

/-- 32-bit hardware event wait mask (`1 << bit`) for `mv x27` / `mv rd, x30`. -/
def eventBitMask32 (bit : Fin 24) : BitVec 32 := 1#32 <<< bit.val

/-- One causal edge in a totally-ordered BIO event daisy-chain (`ev0..ev5` or 3-bank ring):
`setter` sets bit `bit` (`mv x28`), `waiter` reloads `x27`, waits on `x30`, and optionally clears
`bit` (`mv x29`). -/
structure DaisyEventEdge where
  bit : Fin 24
  setter : CoreId
  waiter : CoreId
  clearAfterWait : Bool := true
  deriving DecidableEq

/-- `priority_demux` single-writer discipline (`bio_bdma.sv`): in any state satisfying `P`,
at most one core is enabled to issue `mv x28` (`canSet`) and at most one core is enabled to
issue `mv x29` (`canClr`), ruling out simultaneous `priority_demux` drops. -/
def PriorityDemuxRaceFree (P : BioSystem → Prop)
    (canSet canClr : CoreId → BioSystem → Prop) : Prop :=
  ∀ sys, P sys →
    (∀ c₁ c₂, canSet c₁ sys → canSet c₂ sys → c₁ = c₂) ∧
    (∀ c₁ c₂, canClr c₁ sys → canClr c₂ sys → c₁ = c₂)

theorem eventBitMask24_ne_zero (bit : Fin 24) : eventBitMask24 bit ≠ 0#24 := by
  intro h
  have hbit := congrArg (fun x => x.getLsbD bit.val) h
  have hlt : bit.val < 24 := bit.isLt
  simp [eventBitMask24, hlt, Nat.lt_irrefl] at hbit

theorem eventBitMask32_ne_zero (bit : Fin 24) : eventBitMask32 bit ≠ 0#32 := by
  intro h
  have hbit := congrArg (fun x => x.getLsbD bit.val) h
  have hlt : bit.val < 24 := bit.isLt
  simp [eventBitMask32, Nat.lt_irrefl] at hbit
  omega

theorem eventBitMask24_zeroExtend_eq (bit : Fin 24) :
    (eventBitMask24 bit).zeroExtend 32 = eventBitMask32 bit := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hlt : bit.val < 24 := bit.isLt
  simp only [eventBitMask24, eventBitMask32, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases h24 : i < 24
  · simp [h24]
  · simp only [h24, decide_false, Bool.false_and]
    by_cases hlti : i < bit.val
    · simp [hlti]
    · have hne : i - bit.val ≠ 0 := by omega
      simp [hlti, BitVec.getLsbD_one, hne]

/-- Stutter safety of event wait blocking on `BioSystem` (zero Kraken types in signature). -/
theorem bioSystem_blocked_event_stutters {sys : BioSystem} {waiter : CoreId} (clk : BitVec 30)
    (hblk : (stepCore waiter (sys.cores.get waiter) sys.shared
      { quantum := false, clkCount := clk }).2.2 = .blocked .event) :
    (stepSystem sys (.coreStep waiter clk)).1 = sys :=
  stepSystem_coreStep_blocked_eq sys waiter clk hblk

/-- Before `setter` runs `mv x28`, a `waiter` core at `mv rd, x30` with `eventMask ≠ 0` and
`(eventMask &&& aggregatedEvents) = 0` deterministically blocks (`.blocked .event`) with zero
state change on `BioSystem`. -/
theorem bioSystem_evWait_blocked_before_set {sys : BioSystem} {waiter : CoreId}
    {d : DecodedBioInstr} {rd : Kraken.RISCV.Reg} (clk : BitVec 30)
    (hen : sys.coreEnabled.get waiter = true)
    (hnt : (sys.cores.get waiter).trapped = false)
    (hnp : (sys.cores.get waiter).pendingWb = none)
    (hdec : bioDecode
      (bioFetchHalf waiter sys.shared ((sys.cores.get waiter).pc &&& ~~~1#32))
      (bioFetchWord32 waiter sys.shared ((sys.cores.get waiter).pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADDI rd .x30 (.int64 0))
    (hm : (sys.cores.get waiter).eventMask ≠ 0#32)
    (he : ((sys.cores.get waiter).eventMask &&& sys.shared.aggregatedEvents) = 0#32) :
    stepSystem sys (.coreStep waiter clk) = (sys, some (.blocked .event)) := by
  have hblk := stepCore_evWait_blocked { quantum := false, clkCount := clk }
    hnt hnp hdec hwf hop hm he
  simp [stepSystem, hen, hblk, vec4_set_get_same]

/-- Setting event bit `bit` (`evSet (eventBitMask24 bit)`) guarantees that
`(eventBitMask32 bit &&& sh'.aggregatedEvents) ≠ 0#32`, unblocking any waiter on `bit`. -/
theorem evSet_enables_evWait (sh : BioSharedState) (bit : Fin 24) :
    (eventBitMask32 bit &&& (applyBioIoOp sh (.evSet (eventBitMask24 bit))).aggregatedEvents) ≠
      0#32 := by
  intro h
  have hget := congrArg (fun x => x.getLsbD bit.val) h
  have hlt : bit.val < 24 := bit.isLt
  have hlt32 : bit.val < 32 := by omega
  simp only [applyBioIoOp, BioSharedState.aggregatedEvents, eventBitMask32, eventBitMask24,
    BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_append, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_zero, hlt, hlt32, decide_true, Nat.lt_irrefl, decide_false, Bool.not_false,
    Nat.sub_self, BitVec.getLsbD_one, Bool.true_and, Bool.and_true, ↓reduceIte] at hget
  simp at hget

/-- Setting then clearing bit `bit` restores `eventBits` identically whenever `bit` was clear. -/
theorem evSet_then_evClr_restores (sh : BioSharedState) (bit : Fin 24)
    (hclear : (sh.eventBits &&& eventBitMask24 bit) = 0#24) :
    (applyBioIoOps sh [.evSet (eventBitMask24 bit), .evClr (eventBitMask24 bit)]).eventBits =
      sh.eventBits := by
  simp only [applyBioIoOps, List.foldl_cons, List.foldl_nil, applyBioIoOp]
  generalize sh.eventBits = e at hclear ⊢
  generalize eventBitMask24 bit = m at hclear ⊢
  wnf_bv

/-- **Composable Daisy-Chain Event Handshake Wave (`bioSystem_daisy_handshake_wave`):**
Composes a setter `CoreIoExec` (`evSet`) followed by a waiter `CoreIoExec` (`setEvMask` + `evWait`
+ optional `evClr`) into a single `.coreStep`-only `MultiCoreWaveStep` with exact `corePcTrace`. -/
noncomputable def bioSystem_daisy_handshake_wave {sys : BioSystem} {setter waiter : CoreId}
    {clksS clksW : List (BitVec 30)} {cS₁ cW₁ : BioCoreState} {sh₁ sh₂ : BioSharedState}
    {opsS opsW : List BioIoOp} {pcsS pcsW : List (BitVec 32)}
    (hne : waiter ≠ setter)
    (henS : sys.coreEnabled.get setter = true)
    (henW : sys.coreEnabled.get waiter = true)
    (hS : CoreIoExec setter (sys.cores.get setter) sys.shared clksS cS₁ sh₁ opsS pcsS)
    (hW : CoreIoExec waiter (sys.cores.get waiter) sh₁ clksW cW₁ sh₂ opsW pcsW) :
    MultiCoreWaveStep sys
      { sys with cores := (sys.cores.set setter cS₁).set waiter cW₁, shared := sh₂ } :=
  let wS := coreIoExec_to_waveStep henS hS
  let sys1 : BioSystem := { sys with cores := sys.cores.set setter cS₁, shared := sh₁ }
  have hW' : CoreIoExec waiter (sys1.cores.get waiter) sys1.shared clksW cW₁ sh₂ opsW pcsW := by
    simpa [sys1, Vec4.get_set_of_ne _ hne.symm] using hW
  wS.trans (coreIoExec_to_waveStep (sys := sys1) henW hW')

/-! ## 5. Composable `KahnWavePlan` & `KahnMultiCoreSpec` → `mkMultiCoreBioContract` -/

/-- One scheduled segment of a multi-core Kahn wave plan: core `cid`, fixed clock samples `clks`,
and secret-independent pre-step PC list `pcs` + post-step PC `postPc`. -/
structure KahnSegDesc where
  cid : CoreId
  clks : List (BitVec 30)
  pcs : List (BitVec 32)
  postPc : BitVec 32

/-- Event list emitted by a `KahnSegDesc`. -/
noncomputable def KahnSegDesc.evs (seg : KahnSegDesc) : List BioEvent :=
  seg.clks.map fun clk => .coreStep seg.cid clk

/-- Event list emitted by a full multi-core wave schedule `segs`. -/
noncomputable def kahnPlanEvs (segs : List KahnSegDesc) : List BioEvent :=
  (segs.map KahnSegDesc.evs).flatten

theorem kahnPlanEvs_nil : kahnPlanEvs [] = [] := rfl

theorem kahnPlanEvs_cons (s : KahnSegDesc) (rest : List KahnSegDesc) :
    kahnPlanEvs (s :: rest) = s.evs ++ kahnPlanEvs rest := rfl

theorem kahnPlanEvs_only_coreStep (segs : List KahnSegDesc) :
    ∀ ev ∈ kahnPlanEvs segs, ∃ cid clk, ev = .coreStep cid clk := by
  induction segs with
  | nil =>
    intro _ h
    cases h
  | cons seg rest ih =>
    intro ev h
    rw [kahnPlanEvs_cons, List.mem_append] at h
    rcases h with h1 | h2
    · obtain ⟨clk, _, rfl⟩ := List.mem_map.mp h1
      exact ⟨seg.cid, clk, rfl⟩
    · exact ih ev h2

/-- Inductive execution witness that `sys` executes every segment in `segs` via `CoreIoExec`
on an enabled core, matching each segment's fixed `pcs` and `postPc`, ending at `sysFinal`. -/
inductive KahnPlanExec : List KahnSegDesc → BioSystem → BioSystem → Prop
  | nil (sys : BioSystem) : KahnPlanExec [] sys sys
  | cons {seg : KahnSegDesc} {rest : List KahnSegDesc} {sys sysFinal : BioSystem}
      {c₁ : BioCoreState} {sh₁ : BioSharedState} {ops : List BioIoOp}
      (hen : sys.coreEnabled.get seg.cid = true)
      (hExec : CoreIoExec seg.cid (sys.cores.get seg.cid) sys.shared seg.clks c₁ sh₁ ops seg.pcs)
      (hPostPc : c₁.pc = seg.postPc)
      (hRest : KahnPlanExec rest { sys with cores := sys.cores.set seg.cid c₁, shared := sh₁ }
        sysFinal) :
      KahnPlanExec (seg :: rest) sys sysFinal

/-- Lower any `KahnPlanExec` to `BioSystemSteps` along `kahnPlanEvs segs`. -/
theorem KahnPlanExec.toBioSystemSteps {segs : List KahnSegDesc} {s₀ s₁ : BioSystem}
    (h : KahnPlanExec segs s₀ s₁) :
    BioSystemSteps (kahnPlanEvs segs) s₀ s₁ := by
  induction h with
  | nil sys => exact .nil sys
  | cons hen hExec _ _ ih =>
    rw [kahnPlanEvs_cons]
    exact bioSystemSteps_append (coreIoExec_to_waveStep hen hExec).steps ih

theorem KahnPlanExec.runTrace_eq {segs : List KahnSegDesc} {s₀ s₁ : BioSystem}
    (h : KahnPlanExec segs s₀ s₁) :
    runTrace s₀ (kahnPlanEvs segs) = s₁ :=
  (bioSystemSteps_eq_runTrace h.toBioSystemSteps).symm

/-- **Automatic Multi-Core Uniform-PC CT Theorem (`KahnPlanExec.pcTrace_eq`):**
Whenever two systems `s₁, s₂` start with equal PCs on all 4 cores (`AllCorePcsEq s₁ s₂`) and both
satisfy `KahnPlanExec segs`, their `corePcTrace`s along `kahnPlanEvs segs` are **propositionally
identical on all 4 cores**! -/
theorem KahnPlanExec.pcTrace_eq {segs : List KahnSegDesc} {s₁ s₁' s₂ s₂' : BioSystem}
    (h1 : KahnPlanExec segs s₁ s₁') (h2 : KahnPlanExec segs s₂ s₂')
    (hpcs : AllCorePcsEq s₁ s₂) :
    ∀ cid : CoreId,
      corePcTrace cid s₁ (kahnPlanEvs segs) = corePcTrace cid s₂ (kahnPlanEvs segs) := by
  induction h1 generalizing s₂ s₂' with
  | nil sys =>
    cases h2
    intro cid
    simp [kahnPlanEvs_nil, corePcTrace, hpcs cid]
  | cons hen1 hExec1 hPost1 hRest1 ih =>
    cases h2 with
    | cons hen2 hExec2 hPost2 hRest2 =>
      have ⟨hSegCt, hpcsNext⟩ := coreIoExec_wave_pc_ct hpcs hen1 hen2 hExec1 hExec2
        (hPost1.trans hPost2.symm)
      have hRestCt := ih hRest2 hpcsNext
      intro cid
      rw [kahnPlanEvs_cons]
      exact corePcTrace_append_eq
        (coreIoExec_to_waveStep hen1 hExec1).steps
        (coreIoExec_to_waveStep hen2 hExec2).steps
        (hSegCt cid) (hRestCt cid)

/-- **Generic N-Core Kahn Composer Specification (`KahnMultiCoreSpec`):**
Bundles a fixed secret-independent `KahnSegDesc` wave schedule (erasing all per-core Kraken
`ByteSem`/`CTByteSem` proofs into `KahnPlanExec`) with view-invariant Kahn safety, lowering
directly into `MultiCoreKahn.mkMultiCoreBioContract`, `Safely`, `LiveRank`, and `qImemRam` CT. -/
structure KahnMultiCoreSpec (Inp : Type) (mask : BitVec 4) (imemPred : Vec4 Imem → Prop)
    (validInp : Inp → Prop) (feedInputs : Inp → BioSystem → BioSystem)
    (expectedOut : Inp → List (BitVec 32)) where
  KInv : Inp → BioSystem → Prop
  KDone : BioSystem → Prop
  inv_viewEq : ∀ inp s₁ s₂, BioCryptoViewEq s₁ s₂ → KInv inp s₁ → KInv inp s₂
  done_viewEq : ∀ s₁ s₂, BioCryptoViewEq s₁ s₂ → KDone s₁ → KDone s₂
  no_quantum : ∀ inp bio, KInv inp bio → ∀ cid : CoreId, bio.coreEnabled.get cid = true →
    NoQuantumAccess cid (bio.cores.get cid) bio.shared
  feed_pcs_eq : ∀ inp₁ inp₂ bio0, validInp inp₁ → validInp inp₂ →
    CryptoBioReadyState mask imemPred bio0 →
    AllCorePcsEq (feedInputs inp₁ bio0) (feedInputs inp₂ bio0)
  init_ok : ∀ inp bio0, validInp inp → CryptoBioReadyState mask imemPred bio0 →
    KInv inp (feedInputs inp bio0)
  coreStep_preserves : ∀ inp bio cid clk, KInv inp bio → bio.coreEnabled.get cid = true →
    KInv inp (stepSystem bio (.coreStep cid clk)).1
  imem_preserved : ∀ inp bio, KInv inp bio → imemPred bio.shared.imems
  no_pre_done_traps : ∀ inp bio, KInv inp bio → ¬ KDone bio →
    ∀ cid : CoreId, (bio.cores.get cid).trapped = false
  done_coreStep_mono : ∀ inp bio cid clk, KInv inp bio → KDone bio →
    bio.coreEnabled.get cid = true → KDone (stepSystem bio (.coreStep cid clk)).1
  done_exact_output : ∀ inp bio, KInv inp bio → KDone bio →
    (bio.shared.fifos.get ⟨2, by decide⟩).entries = expectedOut inp ∧
    (expectedOut inp).length = 8 ∧ (bio.shared.fifos.get ⟨3, by decide⟩).entries.length = 1
  plan : List KahnSegDesc
  plan_exec : ∀ inp bio0, validInp inp → CryptoBioReadyState mask imemPred bio0 →
    ∃ bioDone, KahnPlanExec plan (feedInputs inp bio0) bioDone ∧ KDone bioDone

section KahnComposer

variable {Inp : Type} {mask : BitVec 4} {imemPred : Vec4 Imem → Prop} {validInp : Inp → Prop}
  {feedInputs : Inp → BioSystem → BioSystem} {expectedOut : Inp → List (BitVec 32)}

/-- Lower any `KahnMultiCoreSpec` directly to `MultiCoreKahn.MultiCoreExecSpec`. -/
noncomputable def KahnMultiCoreSpec.toMultiCoreExecSpec
    (spec : KahnMultiCoreSpec Inp mask imemPred validInp feedInputs expectedOut) :
    MultiCoreExecSpec Inp mask imemPred validInp feedInputs expectedOut :=
  { KInv := spec.KInv
    KDone := spec.KDone
    inv_viewEq := spec.inv_viewEq
    done_viewEq := spec.done_viewEq
    no_quantum := spec.no_quantum
    init_ok := spec.init_ok
    coreStep_preserves := spec.coreStep_preserves
    imem_preserved := spec.imem_preserved
    no_pre_done_traps := spec.no_pre_done_traps
    done_coreStep_mono := spec.done_coreStep_mono
    done_exact_output := spec.done_exact_output
    waveEvs := kahnPlanEvs spec.plan
    wave_only_coreStep := kahnPlanEvs_only_coreStep spec.plan
    wave_reaches_done := fun inp bio0 hI hR => by
      obtain ⟨bioDone, hExec, hDone⟩ := spec.plan_exec inp bio0 hI hR
      rwa [hExec.runTrace_eq]
    wave_pc_ct := fun inp₁ inp₂ bio0 hI1 hI2 hR => by
      obtain ⟨_, hExec1, _⟩ := spec.plan_exec inp₁ bio0 hI1 hR
      obtain ⟨_, hExec2, _⟩ := spec.plan_exec inp₂ bio0 hI2 hR
      exact hExec1.pcTrace_eq hExec2 (spec.feed_pcs_eq inp₁ inp₂ bio0 hI1 hI2 hR) }

/-- Construct a complete zero-Kraken-TCB `BioCryptoOpContract` via
`MultiCoreKahn.mkMultiCoreBioContract`. -/
noncomputable def KahnMultiCoreSpec.toBioContract
    (spec : KahnMultiCoreSpec Inp mask imemPred validInp feedInputs expectedOut) :
    BioCryptoOpContract Inp mask imemPred validInp feedInputs expectedOut :=
  mkMultiCoreBioContract spec.toMultiCoreExecSpec

/-- `Safely` theorem for any `KahnMultiCoreSpec`. -/
theorem KahnMultiCoreSpec.safely
    (spec : KahnMultiCoreSpec Inp mask imemPred validInp feedInputs expectedOut)
    {inp : Inp} {bio0 : BioSystem} (hI : validInp inp)
    (hR : CryptoBioReadyState mask imemPred bio0) :
    Safely cryptoEnvStepTrans
      (fun bio => spec.KDone bio ∧
        (bio.shared.fifos.get ⟨2, by decide⟩).entries = expectedOut inp ∧
        (bio.shared.fifos.get ⟨3, by decide⟩).entries.length = 1)
      (feedInputs inp bio0) :=
  multiCore_safely spec.toMultiCoreExecSpec hI hR

/-- `LiveRank` fair termination theorem for any `KahnMultiCoreSpec`. -/
theorem KahnMultiCoreSpec.fair_terminates
    (spec : KahnMultiCoreSpec Inp mask imemPred validInp feedInputs expectedOut)
    {inp : Inp} {bio0 : BioSystem} (hI : validInp inp)
    (hR : CryptoBioReadyState mask imemPred bio0) (rank : BioSystem → Nat)
    (hRankView : ∀ s₁ s₂, BioCryptoViewEq s₁ s₂ → rank s₁ = rank s₂)
    (hRankCore : ∀ bio cid clk, spec.KInv inp bio → bio.coreEnabled.get cid = true →
      rank (stepSystem bio (.coreStep cid clk)).1 ≤ rank bio)
    (hRankZero : ∀ bio, spec.KInv inp bio → rank bio = 0 → spec.KDone bio)
    (tr : Nat → BioSystem) (evs : Nat → BioEvent) (h0 : tr 0 = feedInputs inp bio0)
    (hEv : ∀ i, IsCryptoEnvBioEvent (evs i))
    (hStep : ∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1)
    (hFair : WeakFairOn (fun i => 0 < rank (tr i))
      (fun i => rank (tr (i + 1)) < rank (tr i))) :
    LeadsTo (fun _ => True)
      (fun i => spec.KDone (tr i) ∧
        ((tr i).shared.fifos.get ⟨2, by decide⟩).entries = expectedOut inp ∧
        ((tr i).shared.fifos.get ⟨3, by decide⟩).entries.length = 1) :=
  multiCore_fair_terminates spec.toMultiCoreExecSpec hI hR rank hRankView hRankCore hRankZero
    tr evs h0 hEv hStep hFair

/-- **Timing-Only CT + Private-SRAM `O(1)` Lookup Timing Irrelevance:**
Combines `BioCryptoOpContract.timing_ct` (identical step counts and `corePcTrace`s on all 4 cores)
with `ImemRam.qImemRam_obs_irrelevant` (zero address-dependent timing on each core's single-cycle
`RAM_SP_1024_32`, supporting P-256 `O1_LUT8` private-SRAM comb indexing). -/
theorem KahnMultiCoreSpec.timing_ct_with_private_sram
    (spec : KahnMultiCoreSpec Inp mask imemPred validInp feedInputs expectedOut)
    {inp₁ inp₂ : Inp} {bio0 : BioSystem}
    (hI1 : validInp inp₁) (hI2 : validInp inp₂)
    (hR : CryptoBioReadyState mask imemPred bio0) :
    (∀ st₁ st₂ : ImemRamState, ∀ inp : ImemRamIn,
      (qImemRam.stepFn st₁.toQ inp.toQ).2 = (qImemRam.stepFn st₂.toQ inp.toQ).2) ∧
    ∃ (evs : List BioEvent) (bioDone₁ bioDone₂ : BioSystem),
      (∀ ev ∈ evs, IsCryptoEnvBioEvent ev) ∧
      BioSystemSteps evs (feedInputs inp₁ bio0) bioDone₁ ∧
      BioSystemSteps evs (feedInputs inp₂ bio0) bioDone₂ ∧
      spec.KDone bioDone₁ ∧ spec.KDone bioDone₂ ∧
      (∀ cid : CoreId,
        corePcTrace cid (feedInputs inp₁ bio0) evs =
          corePcTrace cid (feedInputs inp₂ bio0) evs) := by
  obtain ⟨bioDone₁, hExec1, hDone1⟩ := spec.plan_exec inp₁ bio0 hI1 hR
  obtain ⟨bioDone₂, hExec2, hDone2⟩ := spec.plan_exec inp₂ bio0 hI2 hR
  refine ⟨qImemRam_obs_irrelevant, kahnPlanEvs spec.plan, bioDone₁, bioDone₂, ?_,
    hExec1.toBioSystemSteps, hExec2.toBioSystemSteps, hDone1, hDone2,
    hExec1.pcTrace_eq hExec2 (spec.feed_pcs_eq inp₁ inp₂ bio0 hI1 hI2 hR)⟩
  intro ev hm
  obtain ⟨_, _, rfl⟩ := kahnPlanEvs_only_coreStep spec.plan ev hm
  trivial

private theorem coreId_cases (c : CoreId) : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by
  rcases c with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact .inl rfl
  | 1, _ => exact .inr (.inl rfl)
  | 2, _ => exact .inr (.inr (.inl rfl))
  | 3, _ => exact .inr (.inr (.inr rfl))

private theorem bioSteps_preserves_inv (Inv : BioSystem → Prop) {s0 s1 : BioSystem}
    {es : List BioEvent}
    (hStep : ∀ b ev, Inv b → IsCryptoEnvBioEvent ev → Inv (stepSystem b ev).1)
    (hs : BioSystemSteps es s0 s1) (hes : ∀ ev ∈ es, IsCryptoEnvBioEvent ev) (h0 : Inv s0) :
    Inv s1 := by
  induction hs with
  | nil _ => exact h0
  | cons hst _ ih =>
    exact ih (fun e he => hes e (List.mem_cons_of_mem _ he))
      (hst ▸ hStep _ _ h0 (hes _ (List.mem_cons_self ..)))

private theorem safely_of_inv_done {Inv Done Post : BioSystem → Prop} {s0 : BioSystem}
    (h0 : Inv s0) (hStep : ∀ b ev, Inv b → IsCryptoEnvBioEvent ev → Inv (stepSystem b ev).1)
    (hDone : ∀ b, Inv b → Done b → Post b) : Safely cryptoEnvStepTrans Post s0 :=
  ⟨Inv, h0, fun y hy => (Classical.em (Done y)).elim (fun hd => .inl (hDone y hy hd))
    (fun _ => .inr ⟨Inv, fun _ => hStep y _ hy, fun _ => id⟩)⟩

/-- Standard weakly-fair termination (`LiveRank`) property along any infinite non-host BIO trace. -/
def FairTerminates (rank : BioSystem → Nat) (s0 : BioSystem) (Post : BioSystem → Prop) : Prop :=
  ∀ (tr : Nat → BioSystem) (evs : Nat → BioEvent),
    tr 0 = s0 → (∀ i, IsCryptoEnvBioEvent (evs i)) →
    (∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1) →
    WeakFairOn (fun i => 0 < rank (tr i)) (fun i => rank (tr (i + 1)) < rank (tr i)) →
    LeadsTo (fun _ => True) fun i => Post (tr i)

private theorem fair_of_inv_rank {Inv Post : BioSystem → Prop} {rank : BioSystem → Nat}
    {s0 : BioSystem} (h0 : Inv s0)
    (hStep : ∀ b ev, Inv b → IsCryptoEnvBioEvent ev →
      Inv (stepSystem b ev).1 ∧ rank (stepSystem b ev).1 ≤ rank b)
    (hZero : ∀ b, Inv b → rank b = 0 → Post b) : FairTerminates rank s0 Post :=
  fun tr evs ht0 hEv hTr hFair => by
    have hInv : ∀ i, Inv (tr i) := fun i => by
      induction i with
      | zero => exact ht0 ▸ h0
      | succ i ih => exact hTr i ▸ (hStep (tr i) (evs i) ih (hEv i)).1
    exact (leadsTo_rank_zero_of_wf1 (fun i => rank (tr i))
      (fun i => hTr i ▸ (hStep (tr i) (evs i) (hInv i) (hEv i)).2) hFair).mono
      (fun _ => id) fun i hz => hZero (tr i) (hInv i) hz

end KahnComposer

/-! ## 6. Generalized-Output Multi-Core Kahn Bundle (e.g. P-256 ECDSA `FLEVEL = [8, 0, 8, 5]`) -/

/-- **Generalized-Output Multi-Core Kahn Bundle (`KahnGeneralSpec`):**
Supports arbitrary output postconditions `Post : Inp → BioSystem → Prop` (such as P-256 ECDSA
`FLEVEL = [8, 0, 8, 5]` with `r` in `FIFO0`, `s` in `FIFO2`, and 5 timings in `FIFO3`) in
addition to the standard `FIFO2:8w + FIFO3:1w` contract of `MultiCoreKahn`. -/
structure KahnGeneralSpec (Inp : Type) (mask : BitVec 4) (imemPred : Vec4 Imem → Prop)
    (validInp : Inp → Prop) (feedInputs : Inp → BioSystem → BioSystem)
    (Post : Inp → BioSystem → Prop) where
  KInv : Inp → BioSystem → Prop
  KDone : BioSystem → Prop
  inv_viewEq : ∀ inp s₁ s₂, BioCryptoViewEq s₁ s₂ → KInv inp s₁ → KInv inp s₂
  done_viewEq : ∀ s₁ s₂, BioCryptoViewEq s₁ s₂ → KDone s₁ → KDone s₂
  no_quantum : ∀ inp bio, KInv inp bio → ∀ cid : CoreId, bio.coreEnabled.get cid = true →
    NoQuantumAccess cid (bio.cores.get cid) bio.shared
  feed_pcs_eq : ∀ inp₁ inp₂ bio0, validInp inp₁ → validInp inp₂ →
    CryptoBioReadyState mask imemPred bio0 →
    AllCorePcsEq (feedInputs inp₁ bio0) (feedInputs inp₂ bio0)
  init_ok : ∀ inp bio0, validInp inp → CryptoBioReadyState mask imemPred bio0 →
    KInv inp (feedInputs inp bio0)
  coreStep_preserves : ∀ inp bio cid clk, KInv inp bio → bio.coreEnabled.get cid = true →
    KInv inp (stepSystem bio (.coreStep cid clk)).1
  done_post : ∀ inp bio, KInv inp bio → KDone bio → Post inp bio
  plan : List KahnSegDesc
  plan_exec : ∀ inp bio0, validInp inp → CryptoBioReadyState mask imemPred bio0 →
    ∃ bioDone, KahnPlanExec plan (feedInputs inp bio0) bioDone ∧ KDone bioDone

theorem KahnGeneralSpec.safely_and_ct {Inp mask imemPred validInp feedInputs Post}
    (spec : KahnGeneralSpec Inp mask imemPred validInp feedInputs Post)
    {inp₁ inp₂ : Inp} {bio0 : BioSystem}
    (hI1 : validInp inp₁) (hI2 : validInp inp₂)
    (hR : CryptoBioReadyState mask imemPred bio0) :
    Safely cryptoEnvStepTrans (fun bio => spec.KDone bio ∧ Post inp₁ bio)
      (feedInputs inp₁ bio0) ∧
    (∀ st₁ st₂ : ImemRamState, ∀ inp : ImemRamIn,
      (qImemRam.stepFn st₁.toQ inp.toQ).2 = (qImemRam.stepFn st₂.toQ inp.toQ).2) ∧
    ∃ (evs : List BioEvent) (bioDone₁ bioDone₂ : BioSystem),
      (∀ ev ∈ evs, IsCryptoEnvBioEvent ev) ∧
      BioSystemSteps evs (feedInputs inp₁ bio0) bioDone₁ ∧
      BioSystemSteps evs (feedInputs inp₂ bio0) bioDone₂ ∧
      spec.KDone bioDone₁ ∧ Post inp₁ bioDone₁ ∧
      spec.KDone bioDone₂ ∧ Post inp₂ bioDone₂ ∧
      (∀ cid : CoreId,
        corePcTrace cid (feedInputs inp₁ bio0) evs =
          corePcTrace cid (feedInputs inp₂ bio0) evs) := by
  have hStepPres : ∀ inp bio ev, spec.KInv inp bio → IsCryptoEnvBioEvent ev →
      spec.KInv inp (stepSystem bio ev).1 := fun inp bio ev hInv hEv =>
    cryptoEnv_step_dispatch hEv (spec.no_quantum inp bio hInv)
      (fun _ hv => spec.inv_viewEq inp bio _ hv hInv)
      (fun cid clk hen => spec.coreStep_preserves inp bio cid clk hInv hen)
  obtain ⟨bioDone₁, hExec1, hDone1⟩ := spec.plan_exec inp₁ bio0 hI1 hR
  obtain ⟨bioDone₂, hExec2, hDone2⟩ := spec.plan_exec inp₂ bio0 hI2 hR
  have hEvsOk : ∀ ev ∈ kahnPlanEvs spec.plan, IsCryptoEnvBioEvent ev := fun ev hm => by
    obtain ⟨_, _, rfl⟩ := kahnPlanEvs_only_coreStep spec.plan ev hm
    trivial
  have hInv1 := bioSteps_preserves_inv (spec.KInv inp₁) (hStepPres inp₁) hExec1.toBioSystemSteps
    hEvsOk (spec.init_ok inp₁ bio0 hI1 hR)
  have hInv2 := bioSteps_preserves_inv (spec.KInv inp₂) (hStepPres inp₂) hExec2.toBioSystemSteps
    hEvsOk (spec.init_ok inp₂ bio0 hI2 hR)
  exact ⟨safely_of_inv_done (spec.init_ok inp₁ bio0 hI1 hR) (hStepPres inp₁)
      (fun y hy hd => ⟨hd, spec.done_post inp₁ y hy hd⟩),
    qImemRam_obs_irrelevant, kahnPlanEvs spec.plan, bioDone₁, bioDone₂, hEvsOk,
    hExec1.toBioSystemSteps, hExec2.toBioSystemSteps, hDone1, spec.done_post inp₁ _ hInv1 hDone1,
    hDone2, spec.done_post inp₂ _ hInv2 hDone2,
    hExec1.pcTrace_eq hExec2 (spec.feed_pcs_eq inp₁ inp₂ bio0 hI1 hI2 hR)⟩

/-! ## 7. Per-Core Fabricated `1,202`-FF `qPicoRv32` Lift (Zero Kraken in Statement) -/

/-- **Per-Core `CoreIoExec` → Fabricated `1,202`-FF `qPicoRv32` Lift (`coreIoExec_to_qPicoRv32`):**
Lifts any clock-polymorphic `n`-step `CoreIoExec` proof on BIO core `cid` directly onto the
fabricated `1,202`-FF Quartz `qPicoRv32` model under arbitrary `BusLive readys` wait states and
arbitrary non-quantum per-cycle `envs : Nat → BioCoreEnv` — with **ZERO Kraken types** in the
theorem statement. -/
theorem coreIoExec_to_qPicoRv32 (cid : CoreId) (q : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 n : Nat)
    (hlive : BusLive readys) (hrel : CoreBoundaryRel cid q core shared)
    (hNoQEnv : ∀ t, (envs t).quantum = false)
    (Inv Post : BioCoreState → BioSharedState → Prop) (hInv0 : Inv core shared)
    (hInvPre : ∀ c sh t, Inv c sh → StepPrecondStream cid c sh (envs t))
    (hInvNext : ∀ c sh tRd tWb, Inv c sh →
      let e : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (c', sh', _) := stepCore cid c sh e
      Inv c' sh')
    (hExec : ∀ clks : List (BitVec 30), clks.length = n →
      ∃ c' sh' ops pcs, CoreIoExec cid core shared clks c' sh' ops pcs ∧ Post c' sh') :
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ n ∧ stepEnvs.length = n ∧ StreamSampleAligned envs t0 K stepEnvs ∧
      let (core', shared') := bioCoreSteps cid core shared stepEnvs
      runPicoCoreStream cid q shared envs readys t0 K = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' ∧ Post core' shared' := by
  obtain ⟨K, stepEnvs, q', hK, hLen, hAlign, hRun, hRel'⟩ :=
    qPicoRv32_refines_bioCoreSteps_stream cid q core shared envs readys t0 n
      hlive hrel Inv hInv0 hInvPre hInvNext
  have hAllNoQ : ∀ e ∈ stepEnvs, e.quantum = false := by
    have hWalk : ∀ (es : List BioCoreEnv) (t k : Nat),
        StreamSampleAligned envs t k es → ∀ e ∈ es, e.quantum = false := by
      intro es
      induction es with
      | nil => exact fun _ _ _ _ hm => nomatch hm
      | cons e0 rest ih =>
        rintro t k ⟨k1, _, tWb, _, _, _, _, _, rfl, hrest⟩ e hm
        exact (List.mem_cons.mp hm).elim (· ▸ hNoQEnv tWb) (ih (t + k1) (k - k1) hrest e)
    exact hWalk stepEnvs t0 K hAlign
  have hEq : nonQuantumEnvs (stepEnvs.map BioCoreEnv.clkCount) = stepEnvs := by
    clear hLen hAlign hRun hRel'
    induction stepEnvs with
    | nil => rfl
    | cons e rest ih =>
      have h0 := hAllNoQ e (List.mem_cons_self ..)
      have hr := ih fun x hx => hAllNoQ x (List.mem_cons_of_mem _ hx)
      cases e
      simp_all [nonQuantumEnvs]
  obtain ⟨c', sh', _, _, hIo, hPost⟩ := hExec (stepEnvs.map BioCoreEnv.clkCount) (by simp [hLen])
  exact ⟨K, stepEnvs, q', hK, hLen, hAlign, hRun, hRel', by rw [← hEq, hIo.run_eq]; exact hPost⟩

/-- **From-Reset Per-Core `CoreIoExec` → Fabricated `1,202`-FF `qPicoRv32` Lift:**
Starts directly from active-low reset (`rstInp.resetn = 0#1`) on fabricated `qPicoRv32.stepFn`,
establishes `CoreBoundaryRel` on `BioCoreState.reset core0`, and lifts any clock-polymorphic
`CoreIoExec` postcondition onto `runPicoCoreStream` (`1 + K` cycles). -/
theorem coreIoExec_from_reset_to_qPicoRv32 (cid : CoreId) (q0 : PicoRv32State)
    (core0 : BioCoreState) (shared : BioSharedState) (rstInp : PicoRv32In)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 n : Nat)
    (hlive : BusLive readys)
    (hregs0 : absBioRegs q0.cpuregs.regs = core0.regs)
    (hnqr0 : FetchNoQuantaRd q0.core.dec)
    (hrst : rstInp.resetn = 0#1)
    (hnqrPc0 : NoQuantaRdAt cid shared 0#32)
    (hNoQEnv : ∀ t, (envs t).quantum = false)
    (Inv : BioCoreState → BioSharedState → Prop)
    (Post : BioCoreState → BioSharedState → Prop)
    (hInv0 : Inv (BioCoreState.reset core0) shared)
    (hInvPre : ∀ c sh t, Inv c sh → StepPrecondStream cid c sh (envs t))
    (hInvNext : ∀ c sh tRd tWb, Inv c sh →
      let e : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (c', sh', _) := stepCore cid c sh e
      Inv c' sh')
    (hExec : ∀ clks : List (BitVec 30), clks.length = n →
      ∃ c' sh' ops pcs,
        CoreIoExec cid (BioCoreState.reset core0) shared clks c' sh' ops pcs ∧ Post c' sh') :
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ n ∧
      stepEnvs.length = n ∧
      StreamSampleAligned envs (t0 + 1) K stepEnvs ∧
      let (core', shared') := bioCoreSteps cid (BioCoreState.reset core0) shared stepEnvs
      runPicoCoreStream cid qRst shared envs readys t0 (1 + K) = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' ∧
      Post core' shared' := by
  intro qRst
  obtain ⟨qPost, hStep1, hRel1⟩ :=
    qPicoRv32_reset_establishes_rel_any_mr cid q0 core0 shared (envs t0) (readys t0) rstInp
      hregs0 hnqr0 hrst hnqrPc0
  obtain ⟨K, stepEnvs, q', hK, hLen, hAlign, hRun, hRel', hPost⟩ :=
    coreIoExec_to_qPicoRv32 cid qPost (BioCoreState.reset core0) shared envs readys
      (t0 + 1) n hlive hRel1 hNoQEnv Inv Post hInv0 hInvPre hInvNext hExec
  have hRunAll : runPicoCoreStream cid qRst shared envs readys t0 (1 + K) =
      runPicoCoreStream cid qPost shared envs readys (t0 + 1) K := by
    rw [runPicoCoreStream_add]
    change runPicoCoreStream cid (stepPicoCore cid qRst shared (envs t0) (readys t0)).1
      (stepPicoCore cid qRst shared (envs t0) (readys t0)).2 envs readys (t0 + 1) K = _
    rw [hStep1]
  exact ⟨K, stepEnvs, q', hK, hLen, hAlign, hRunAll.trans hRun, hRel', hPost⟩

/-! ## 8. Combinator 1 — `batch4_product_compose` (4-Core Independent Batch-4 Parallelism) -/

/-- 32-bit HW FIFO-empty event mask (`ev[24/26/28/30]`) for Batch-4 core `cid ∈ Fin 4`. -/
def batch4FifoEmptyMask32 (cid : CoreId) : BitVec 32 := 1#32 <<< (24 + 2 * cid.val)

/-- Standard `SFR_ETYPE` / `SFR_ELEVEL` configuration making `ev[24/26/28/30]` fire iff
FIFO `0/1/2/3` is empty (`level == 0`, `eqMask = 0x55#8`). -/
def batch4FifoEmptyCfg : FifoEventConfig := { eqMask := 0x55#8 }

/-- Under `batch4FifoEmptyCfg`, core `cid`'s private HW event bit `ev[24 + 2*cid]` fires iff
FIFO `cid` is empty (zero `x28`/`x29` software event writes needed). -/
theorem batch4_fifoEmpty_bit_iff (sh : BioSharedState) (cid : CoreId)
    (hcfg : sh.fifoEvents = batch4FifoEmptyCfg) (hcap : (sh.fifos.get cid).entries.length < 16) :
    (batch4FifoEmptyMask32 cid &&& sh.aggregatedEvents) ≠ 0#32 ↔
      (sh.fifos.get cid).entries = [] := by
  have hbit : ∀ (x : BitVec 32) (k : Nat), k < 32 →
      (((1#32 <<< k) &&& x) ≠ 0#32 ↔ x.getLsbD k = true) := fun x k hk =>
    ⟨fun hne => Classical.byContradiction fun hf => hne <| BitVec.eq_of_getLsbD_eq fun i _ => by
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one,
          BitVec.getLsbD_zero]
        by_cases hik : i = k
        · subst hik
          simp [Bool.eq_false_iff.mpr hf]
        · by_cases hlt : i < k
          · simp [hlt]
          · simp [hlt, show i - k ≠ 0 by omega],
     fun ht heq => by
        have hg := congrArg (fun v => v.getLsbD k) heq
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one,
          BitVec.getLsbD_zero, hk, decide_true, Nat.lt_irrefl, decide_false, Bool.not_false,
          Nat.sub_self, ht, Bool.and_self, show (0 : Nat) < 32 by decide] at hg
        cases hg⟩
  rw [batch4FifoEmptyMask32, hbit _ (24 + 2 * cid.val) (by omega),
    BioSharedState.aggregatedEvents, hcfg]
  have hlv : ((sh.fifos.get cid).level == 0#4) = true ↔ (sh.fifos.get cid).entries = [] := by
    simp only [BioFifo.level, beq_iff_eq]
    exact ⟨fun h => List.eq_nil_of_length_eq_zero <| by
      simpa [Nat.mod_eq_of_lt hcap] using congrArg BitVec.toNat h, fun h => by simp [h]⟩
  let p8 (b0 b1 b2 b3 : Bool) : BitVec 8 :=
    0#1 ++ ((if b3 then 1#1 else 0#1) ++ (0#1 ++ ((if b2 then 1#1 else 0#1) ++
    (0#1 ++ ((if b1 then 1#1 else 0#1) ++ (0#1 ++ (if b0 then 1#1 else 0#1)))))))
  have hB : ∀ b0 b1 b2 b3 : Bool, (p8 b0 b1 b2 b3).getLsbD 0 = b0 ∧
      (p8 b0 b1 b2 b3).getLsbD 2 = b1 ∧ (p8 b0 b1 b2 b3).getLsbD 4 = b2 ∧
      (p8 b0 b1 b2 b3).getLsbD 6 = b3 := fun b0 b1 b2 b3 => by
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
  have hEvEq : evalFifoEventBits sh.fifos batch4FifoEmptyCfg =
      p8 ((sh.fifos.get 0).level == 0#4) ((sh.fifos.get 1).level == 0#4)
        ((sh.fifos.get 2).level == 0#4) ((sh.fifos.get 3).level == 0#4) := by
    simp [evalFifoEventBits, batch4FifoEmptyCfg, FifoEventConfig.levelAt, p8]
  rw [hEvEq, BitVec.getLsbD_append]
  rcases coreId_cases cid with rfl | rfl | rfl | rfl
  · rw [ite_eq_right (by decide), show 24 + 2 * (0 : CoreId).val - 24 = 0 by decide, (hB _ _ _ _).1]
    exact hlv
  · rw [ite_eq_right (by decide),
      show 24 + 2 * (1 : CoreId).val - 24 = 2 by decide, (hB _ _ _ _).2.1]
    exact hlv
  · rw [ite_eq_right (by decide),
      show 24 + 2 * (2 : CoreId).val - 24 = 4 by decide, (hB _ _ _ _).2.2.1]
    exact hlv
  · rw [ite_eq_right (by decide),
      show 24 + 2 * (3 : CoreId).val - 24 = 6 by decide, (hB _ _ _ _).2.2.2]
    exact hlv

/-- Single BIO IO op touching strictly core `cid`'s private Batch-4 lane: private FIFO `cid`,
private HW FIFO events `ev[24+2*cid..25+2*cid]`, zero `x28`/`x29` writes. -/
def Batch4LaneOp (cid : CoreId) : BioIoOp → Prop
  | .fifoPush fid _ | .fifoPop fid _ => fid = cid
  | .evSet _ | .evClr _ => False
  | .evWait mask _ => (mask &&& ~~~(3#32 <<< (24 + 2 * cid.val))) = 0#32
  | .clkRead _ | .halt => True

/-- Shared-state framing for Batch-4 lane `cid`: leaves every other core's FIFO, IMEM, and all
shared event/BDMA/GPIO registers untouched. -/
structure Batch4LaneFrame (cid : CoreId) (sh sh' : BioSharedState) : Prop where
  other_fifo_eq : ∀ f : FifoId, f ≠ cid → sh'.fifos.get f = sh.fifos.get f
  eventBits_eq : sh'.eventBits = sh.eventBits
  fifoEvents_eq : sh'.fifoEvents = sh.fifoEvents
  extMem_eq : sh'.extMem = sh.extMem
  filter_eq : sh'.filter = sh.filter
  irqCfg_eq : sh'.irqCfg = sh.irqCfg
  gpio_eq : sh'.gpio = sh.gpio
  other_imem_eq : ∀ other : CoreId, other ≠ cid → sh'.imems.get other = sh.imems.get other

theorem Batch4LaneFrame.refl (cid : CoreId) (sh : BioSharedState) : Batch4LaneFrame cid sh sh :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem Batch4LaneFrame.trans {cid : CoreId} {s0 s1 s2 : BioSharedState}
    (h1 : Batch4LaneFrame cid s0 s1) (h2 : Batch4LaneFrame cid s1 s2) :
    Batch4LaneFrame cid s0 s2 :=
  ⟨fun f hf => (h2.other_fifo_eq f hf).trans (h1.other_fifo_eq f hf),
   h2.eventBits_eq.trans h1.eventBits_eq, h2.fifoEvents_eq.trans h1.fifoEvents_eq,
   h2.extMem_eq.trans h1.extMem_eq, h2.filter_eq.trans h1.filter_eq,
   h2.irqCfg_eq.trans h1.irqCfg_eq, h2.gpio_eq.trans h1.gpio_eq,
   fun o ho => (h2.other_imem_eq o ho).trans (h1.other_imem_eq o ho)⟩

/-- Any `CoreIoExec` emitting only `Batch4LaneOp cid` ops satisfies `Batch4LaneFrame cid`. -/
theorem CoreIoExec.batch4LaneFrame {cid : CoreId} {c₀ c₁ : BioCoreState}
    {sh₀ sh₁ : BioSharedState} {clks : List (BitVec 30)}
    {ops : List BioIoOp} {pcs : List (BitVec 32)}
    (h : CoreIoExec cid c₀ sh₀ clks c₁ sh₁ ops pcs) (hlane : ∀ op ∈ ops, Batch4LaneOp cid op) :
    Batch4LaneFrame cid sh₀ sh₁ := by
  have hOps : ∀ (os : List BioIoOp) (sh : BioSharedState),
      (∀ op ∈ os, Batch4LaneOp cid op) → Batch4LaneFrame cid sh (applyBioIoOps sh os) := by
    intro os
    induction os with
    | nil => exact fun sh _ => .refl cid sh
    | cons op rest ih =>
      intro sh hl
      have h1 : Batch4LaneFrame cid sh (applyBioIoOp sh op) := by
        have hop := hl op (List.mem_cons_self ..)
        cases op with
        | fifoPush fid _ | fifoPop fid _ =>
          subst hop
          exact ⟨fun f hf => Vec4.get_set_of_ne _ hf.symm _, rfl, rfl, rfl, rfl, rfl, rfl,
            fun _ _ => rfl⟩
        | evSet _ | evClr _ => exact hop.elim
        | evWait _ _ | clkRead _ | halt => exact .refl cid sh
      exact h1.trans (ih _ fun o ho => hl o (List.mem_cons_of_mem _ ho))
  have ho := hOps ops sh₀ hlane
  have hc := h.comm_eq
  exact ⟨fun f hf => hc.1 ▸ ho.other_fifo_eq f hf, hc.2.1.trans ho.eventBits_eq,
    hc.2.2.1.trans ho.fifoEvents_eq, hc.2.2.2.1.trans ho.extMem_eq,
    hc.2.2.2.2.1.trans ho.filter_eq, hc.2.2.2.2.2.trans ho.irqCfg_eq, h.gpio_eq, h.other_imem_eq⟩

/-- Architectural post-reset readiness of a single BIO core at `pc = 0`. -/
def CoreResetReady (c : BioCoreState) : Prop :=
  c.pc = 0#32 ∧ c.trapped = false ∧ c.pendingWb = none ∧
  c.gpioMask = bioGpioMaskReset ∧ c.eventMask = 0#32

/-- Clean 4-core Batch-4 ready state with configurable HW FIFO event triggers `fifoEvCfg`. -/
def Batch4ReadyState (fifoEvCfg : FifoEventConfig) (imemPred : CoreId → Imem → Prop)
    (bio : BioSystem) : Prop :=
  bio.coreEnabled = Vec4.replicate true ∧
  (∀ cid : CoreId, CoreResetReady (bio.cores.get cid)) ∧
  (∀ f : FifoId, (bio.shared.fifos.get f).entries = []) ∧
  bio.shared.eventBits = 0#24 ∧ bio.shared.fifoEvents = fifoEvCfg ∧
  ∀ cid : CoreId, imemPred cid (bio.shared.imems.get cid)

/-- **4-Core Independent Batch-4 Product Specification (`Batch4ProductSpec`, Zero Kraken TCB):**
Packages 4 Topology-1 per-core proofs (`cid ∈ Fin 4`) touching disjoint private FIFOs
`x16..x19` and disjoint HW FIFO events `ev[24/26/28/30]` (zero `x28`/`x29` writes). -/
structure Batch4ProductSpec (InpLane : Type) (imemPred : CoreId → Imem → Prop)
    (validLane : CoreId → InpLane → Prop)
    (feedLane : CoreId → InpLane → BioFifo → BioFifo)
    (LanePost : CoreId → InpLane → BioCoreState → BioFifo → Prop) where
  fifoEvCfg : FifoEventConfig
  LaneInv : CoreId → InpLane → BioCoreState → Imem → BioFifo → Prop
  LaneDone : CoreId → BioCoreState → BioFifo → Prop
  LaneRank : CoreId → BioCoreState → Imem → BioFifo → Nat
  init_lane : ∀ cid inp bio0, validLane cid inp → Batch4ReadyState fifoEvCfg imemPred bio0 →
    LaneInv cid inp (bio0.cores.get cid) (bio0.shared.imems.get cid)
      (feedLane cid inp (bio0.shared.fifos.get cid))
  step_lane : ∀ cid inp c sh clk,
    LaneInv cid inp c (sh.imems.get cid) (sh.fifos.get cid) →
    sh.eventBits = 0#24 → sh.fifoEvents = fifoEvCfg →
    let r := stepCore cid c sh { quantum := false, clkCount := clk }
    NoQuantumAccess cid c sh ∧ Batch4LaneFrame cid sh r.2.1 ∧
    LaneInv cid inp r.1 (r.2.1.imems.get cid) (r.2.1.fifos.get cid) ∧
    (LaneDone cid c (sh.fifos.get cid) → LaneDone cid r.1 (r.2.1.fifos.get cid)) ∧
    LaneRank cid r.1 (r.2.1.imems.get cid) (r.2.1.fifos.get cid) ≤
      LaneRank cid c (sh.imems.get cid) (sh.fifos.get cid)
  rank_zero_done : ∀ cid inp c im f, LaneInv cid inp c im f → LaneRank cid c im f = 0 →
    LaneDone cid c f
  done_post : ∀ cid inp c im f, LaneInv cid inp c im f → LaneDone cid c f → LanePost cid inp c f
  laneClks : CoreId → List (BitVec 30)
  lanePcs : CoreId → List (BitVec 32)
  lanePostPc : CoreId → BitVec 32
  lane_exec : ∀ cid inp c₀ sh₀, validLane cid inp → CoreResetReady c₀ →
    imemPred cid (sh₀.imems.get cid) → sh₀.eventBits = 0#24 → sh₀.fifoEvents = fifoEvCfg →
    (∃ f₀ : BioFifo, f₀.entries = [] ∧ sh₀.fifos.get cid = feedLane cid inp f₀) →
    ∃ c₁ sh₁ ops, CoreIoExec cid c₀ sh₀ (laneClks cid) c₁ sh₁ ops (lanePcs cid) ∧
      (∀ op ∈ ops, Batch4LaneOp cid op) ∧ c₁.pc = lanePostPc cid ∧
      LaneDone cid c₁ (sh₁.fifos.get cid)

section Batch4Compose

variable {InpLane : Type} {imemPred : CoreId → Imem → Prop}
  {validLane : CoreId → InpLane → Prop}
  {feedLane : CoreId → InpLane → BioFifo → BioFifo}
  {LanePost : CoreId → InpLane → BioCoreState → BioFifo → Prop}

/-- Feed all 4 disjoint private FIFOs `0..3` simultaneously from a 4-tuple of lane inputs. -/
noncomputable def Batch4ProductSpec.feedAll
    (_spec : Batch4ProductSpec InpLane imemPred validLane feedLane LanePost)
    (inp : Fin 4 → InpLane) (bio : BioSystem) : BioSystem :=
  let fs := bio.shared.fifos
  let fs' : Vec4 BioFifo :=
    ⟨feedLane 0 (inp 0) (fs.get 0), feedLane 1 (inp 1) (fs.get 1),
     feedLane 2 (inp 2) (fs.get 2), feedLane 3 (inp 3) (fs.get 3)⟩
  { bio with shared := { bio.shared with fifos := fs' } }

/-- Product system invariant for 4 independent Batch-4 lanes. -/
def Batch4ProductSpec.SysInv
    (spec : Batch4ProductSpec InpLane imemPred validLane feedLane LanePost)
    (inp : Fin 4 → InpLane) (sys : BioSystem) : Prop :=
  sys.coreEnabled = Vec4.replicate true ∧
  sys.shared.eventBits = 0#24 ∧ sys.shared.fifoEvents = spec.fifoEvCfg ∧
  ∀ cid : CoreId,
    spec.LaneInv cid (inp cid) (sys.cores.get cid) (sys.shared.imems.get cid)
      (sys.shared.fifos.get cid)

/-- Sum of the 4 per-lane termination ranks (for `LiveRank` fair termination). -/
noncomputable def Batch4ProductSpec.totalRank
    (spec : Batch4ProductSpec InpLane imemPred validLane feedLane LanePost)
    (sys : BioSystem) : Nat :=
  spec.LaneRank 0 (sys.cores.get 0) (sys.shared.imems.get 0) (sys.shared.fifos.get 0) +
  spec.LaneRank 1 (sys.cores.get 1) (sys.shared.imems.get 1) (sys.shared.fifos.get 1) +
  spec.LaneRank 2 (sys.cores.get 2) (sys.shared.imems.get 2) (sys.shared.fifos.get 2) +
  spec.LaneRank 3 (sys.cores.get 3) (sys.shared.imems.get 3) (sys.shared.fifos.get 3)

/-- Composed 4-core Batch-4 wave schedule executing lanes `0, 1, 2, 3`. -/
noncomputable def Batch4ProductSpec.plan
    (spec : Batch4ProductSpec InpLane imemPred validLane feedLane LanePost) : List KahnSegDesc :=
  [ { cid := 0, clks := spec.laneClks 0, pcs := spec.lanePcs 0, postPc := spec.lanePostPc 0 }
  , { cid := 1, clks := spec.laneClks 1, pcs := spec.lanePcs 1, postPc := spec.lanePostPc 1 }
  , { cid := 2, clks := spec.laneClks 2, pcs := spec.lanePcs 2, postPc := spec.lanePostPc 2 }
  , { cid := 3, clks := spec.laneClks 3, pcs := spec.lanePcs 3, postPc := spec.lanePostPc 3 } ]

private theorem batch4_step_preserves
    (spec : Batch4ProductSpec InpLane imemPred validLane feedLane LanePost)
    {inp : Fin 4 → InpLane} {sys : BioSystem} {ev : BioEvent}
    (hInv : spec.SysInv inp sys) (hEv : IsCryptoEnvBioEvent ev) :
    spec.SysInv inp (stepSystem sys ev).1 ∧
    spec.totalRank (stepSystem sys ev).1 ≤ spec.totalRank sys := by
  have hViewPres : ∀ s', BioCryptoViewEq sys s' →
      spec.SysInv inp s' ∧ spec.totalRank s' ≤ spec.totalRank sys := fun s' hv => by
    refine ⟨⟨hv.2.1 ▸ hInv.1, hv.2.2.2.2.1 ▸ hInv.2.1, hv.2.2.2.2.2.1 ▸ hInv.2.2.1,
      fun cid => hv.1 ▸ hv.2.2.1 ▸ hv.2.2.2.1 ▸ hInv.2.2.2 cid⟩, ?_⟩
    simp only [Batch4ProductSpec.totalRank, hv.1, hv.2.2.1, hv.2.2.2.1]
    exact Nat.le_refl _
  refine cryptoEnv_step_dispatch hEv
    (fun cid _ => (spec.step_lane cid (inp cid) (sys.cores.get cid) sys.shared 0#30
      (hInv.2.2.2 cid) hInv.2.1 hInv.2.2.1).1)
    hViewPres fun cid clk hen => ?_
  have hL := spec.step_lane cid (inp cid) (sys.cores.get cid) sys.shared clk
    (hInv.2.2.2 cid) hInv.2.1 hInv.2.2.1
  simp only [stepSystem, hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rcases hst : stepCore cid (sys.cores.get cid) sys.shared { clkCount := clk } with ⟨c', sh', _⟩
  rw [hst] at hL
  dsimp only at hL
  rcases hL with ⟨_, hFr, hSelfInv, _, hSelfRank⟩
  have hOther : ∀ o : CoreId, o ≠ cid →
      ({ sys with cores := sys.cores.set cid c', shared := sh' }.cores.get o) = sys.cores.get o ∧
      (sh'.imems.get o = sys.shared.imems.get o) ∧ (sh'.fifos.get o = sys.shared.fifos.get o) :=
    fun o ho => ⟨Vec4.get_set_of_ne _ ho.symm _, hFr.other_imem_eq o ho, hFr.other_fifo_eq o ho⟩
  refine ⟨⟨hInv.1, hFr.eventBits_eq.trans hInv.2.1,
    hFr.fifoEvents_eq.trans hInv.2.2.1, fun o => ?_⟩, ?_⟩
  · by_cases ho : o = cid
    · subst ho
      simpa [Vec4.get_set_same] using hSelfInv
    · obtain ⟨hc, him, hf⟩ := hOther o ho
      rw [hc, him, hf]
      exact hInv.2.2.2 o
  · have hLaneLe : ∀ o : CoreId,
        spec.LaneRank o ({ sys with cores := sys.cores.set cid c', shared := sh' }.cores.get o)
          (sh'.imems.get o) (sh'.fifos.get o) ≤
        spec.LaneRank o (sys.cores.get o) (sys.shared.imems.get o) (sys.shared.fifos.get o) :=
      fun o => by
        by_cases ho : o = cid
        · subst ho
          simpa [Vec4.get_set_same] using hSelfRank
        · obtain ⟨hc, him, hf⟩ := hOther o ho
          rw [hc, him, hf]
          exact Nat.le_refl _
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hLaneLe 0) (hLaneLe 1)) (hLaneLe 2))
      (hLaneLe 3)

private theorem batch4_plan_exec
    (spec : Batch4ProductSpec InpLane imemPred validLane feedLane LanePost)
    {inp : Fin 4 → InpLane} {bio0 : BioSystem}
    (hV : ∀ cid : CoreId, validLane cid (inp cid))
    (hR : Batch4ReadyState spec.fifoEvCfg imemPred bio0) :
    ∃ bioDone,
      KahnPlanExec spec.plan (spec.feedAll inp bio0) bioDone ∧
      ∀ cid : CoreId, spec.LaneDone cid (bioDone.cores.get cid) (bioDone.shared.fifos.get cid) := by
  let s0 := spec.feedAll inp bio0
  have hEn : ∀ cid : CoreId, s0.coreEnabled.get cid = true := fun cid => by
    change bio0.coreEnabled.get cid = true
    rw [hR.1]
    rcases coreId_cases cid with rfl | rfl | rfl | rfl <;> rfl
  have hFeedF : ∀ cid : CoreId,
      s0.shared.fifos.get cid = feedLane cid (inp cid) (bio0.shared.fifos.get cid) := fun cid => by
    rcases coreId_cases cid with rfl | rfl | rfl | rfl <;> rfl
  let ReadyFrom (k : Nat) (sys : BioSystem) : Prop :=
    sys.coreEnabled = s0.coreEnabled ∧ sys.shared.eventBits = 0#24 ∧
    sys.shared.fifoEvents = spec.fifoEvCfg ∧
    (∀ j : CoreId, j.val < k → spec.LaneDone j (sys.cores.get j) (sys.shared.fifos.get j)) ∧
    ∀ j : CoreId, k ≤ j.val →
      sys.cores.get j = bio0.cores.get j ∧ sys.shared.imems.get j = bio0.shared.imems.get j ∧
      sys.shared.fifos.get j = s0.shared.fifos.get j
  have hStep : ∀ (cid : CoreId) (sys : BioSystem), ReadyFrom cid.val sys →
      ∃ c' sh' ops,
        CoreIoExec cid (sys.cores.get cid) sys.shared (spec.laneClks cid) c' sh' ops
          (spec.lanePcs cid) ∧ c'.pc = spec.lanePostPc cid ∧
        ReadyFrom (cid.val + 1) { sys with cores := sys.cores.set cid c', shared := sh' } := by
    intro cid sys ⟨hEnS, hEvS, hFevS, hPre, hRem⟩
    have ⟨hc, him, hf⟩ := hRem cid (Nat.le_refl _)
    obtain ⟨c', sh', ops, hIo, hOp, hPc, hD⟩ :=
      spec.lane_exec cid (inp cid) (sys.cores.get cid) sys.shared (hV cid)
        (hc ▸ hR.2.1 cid) (him ▸ hR.2.2.2.2.2 cid) hEvS hFevS
        ⟨bio0.shared.fifos.get cid, hR.2.2.1 cid, hf.trans (hFeedF cid)⟩
    have hFr := hIo.batch4LaneFrame hOp
    refine ⟨c', sh', ops, hIo, hPc, hEnS, hFr.eventBits_eq.trans hEvS,
      hFr.fifoEvents_eq.trans hFevS, fun j hj => ?_, fun j hj => ?_⟩
    · by_cases hEq : j = cid
      · subst hEq
        simpa [Vec4.get_set_same] using hD
      · rw [Vec4.get_set_of_ne _ (Ne.symm hEq), hFr.other_fifo_eq j hEq]
        exact hPre j (by have : j.val ≠ cid.val := fun h => hEq (Fin.ext h); omega)
    · have hne : j ≠ cid := fun h => by subst h; omega
      rw [Vec4.get_set_of_ne _ hne.symm, hFr.other_imem_eq j hne, hFr.other_fifo_eq j hne]
      exact hRem j (by omega)
  have hR0 : ReadyFrom 0 s0 :=
    ⟨rfl, hR.2.2.2.1, hR.2.2.2.2.1, fun _ h => absurd h (Nat.not_lt_zero _),
     fun _ _ => ⟨rfl, rfl, rfl⟩⟩
  obtain ⟨c0', sh1, _, hIo0, hPc0, hR1⟩ := hStep 0 s0 hR0
  obtain ⟨c1', sh2, _, hIo1, hPc1, hR2⟩ := hStep 1 _ hR1
  obtain ⟨c2', sh3, _, hIo2, hPc2, hR3⟩ := hStep 2 _ hR2
  obtain ⟨c3', sh4, _, hIo3, hPc3, hR4⟩ := hStep 3 _ hR3
  exact ⟨_, .cons (hEn 0) hIo0 hPc0 (.cons (hEn 1) hIo1 hPc1
    (.cons (hEn 2) hIo2 hPc2 (.cons (hEn 3) hIo3 hPc3 (.nil _)))), fun j => hR4.2.2.2.1 j j.isLt⟩

/-- Combined 4-lane completion + functional postcondition for `Batch4ProductSpec`. -/
def Batch4ProductSpec.AllDonePost
    (spec : Batch4ProductSpec InpLane imemPred validLane feedLane LanePost)
    (inp : Fin 4 → InpLane) (bio : BioSystem) : Prop :=
  ∀ cid : CoreId,
    spec.LaneDone cid (bio.cores.get cid) (bio.shared.fifos.get cid) ∧
    LanePost cid (inp cid) (bio.cores.get cid) (bio.shared.fifos.get cid)

/-- **Combinator 1 — `batch4_product_compose` (Zero Kraken TCB):**
Lifts 4 independent Topology-1 `CoreIoExec` proofs (`cid ∈ Fin 4`, disjoint FIFOs `x16..x19`,
disjoint HW FIFO-empty events `ev[24/26/28/30]`, zero `x28`/`x29` writes) into:
1. Arbitrary-interleaving `Safely cryptoEnvStepTrans` for all 4 lanes simultaneously,
2. Constructive 4-core `BioSystemSteps` execution + uniform-PC timing-CT + `qImemRam` irrelevance,
3. `LiveRank` fair termination (`FairTerminates`) under weak fairness on the product rank sum. -/
theorem batch4_product_compose
    (spec : Batch4ProductSpec InpLane imemPred validLane feedLane LanePost)
    {inp₁ inp₂ : Fin 4 → InpLane} {bio0 : BioSystem}
    (hV₁ : ∀ cid, validLane cid (inp₁ cid)) (hV₂ : ∀ cid, validLane cid (inp₂ cid))
    (hR : Batch4ReadyState spec.fifoEvCfg imemPred bio0) :
    Safely cryptoEnvStepTrans (spec.AllDonePost inp₁) (spec.feedAll inp₁ bio0) ∧
    (∀ st₁ st₂ : ImemRamState, ∀ inp : ImemRamIn,
      (qImemRam.stepFn st₁.toQ inp.toQ).2 = (qImemRam.stepFn st₂.toQ inp.toQ).2) ∧
    (∃ bioDone₁ bioDone₂,
      (∀ ev ∈ kahnPlanEvs spec.plan, IsCryptoEnvBioEvent ev) ∧
      BioSystemSteps (kahnPlanEvs spec.plan) (spec.feedAll inp₁ bio0) bioDone₁ ∧
      BioSystemSteps (kahnPlanEvs spec.plan) (spec.feedAll inp₂ bio0) bioDone₂ ∧
      spec.AllDonePost inp₁ bioDone₁ ∧ spec.AllDonePost inp₂ bioDone₂ ∧
      (∀ cid : CoreId,
        corePcTrace cid (spec.feedAll inp₁ bio0) (kahnPlanEvs spec.plan) =
          corePcTrace cid (spec.feedAll inp₂ bio0) (kahnPlanEvs spec.plan))) ∧
    FairTerminates spec.totalRank (spec.feedAll inp₁ bio0) (spec.AllDonePost inp₁) := by
  have hInit : ∀ inp, (∀ cid, validLane cid (inp cid)) →
      spec.SysInv inp (spec.feedAll inp bio0) := fun inp hV =>
    ⟨hR.1, hR.2.2.2.1, hR.2.2.2.2.1, fun cid => by
      have hF : (spec.feedAll inp bio0).shared.fifos.get cid =
          feedLane cid (inp cid) (bio0.shared.fifos.get cid) := by
        rcases coreId_cases cid with rfl | rfl | rfl | rfl <;> rfl
      rw [hF]
      exact spec.init_lane cid (inp cid) bio0 (hV cid) hR⟩
  have hEvOk : ∀ ev ∈ kahnPlanEvs spec.plan, IsCryptoEnvBioEvent ev := fun ev hm => by
    obtain ⟨_, _, rfl⟩ := kahnPlanEvs_only_coreStep spec.plan ev hm
    trivial
  obtain ⟨bioDone₁, hPlan₁, hDone₁⟩ := batch4_plan_exec spec hV₁ hR
  obtain ⟨bioDone₂, hPlan₂, hDone₂⟩ := batch4_plan_exec spec hV₂ hR
  have hInv1 := bioSteps_preserves_inv (spec.SysInv inp₁)
    (fun _ _ h hE => (batch4_step_preserves spec h hE).1)
    hPlan₁.toBioSystemSteps hEvOk (hInit inp₁ hV₁)
  have hInv2 := bioSteps_preserves_inv (spec.SysInv inp₂)
    (fun _ _ h hE => (batch4_step_preserves spec h hE).1)
    hPlan₂.toBioSystemSteps hEvOk (hInit inp₂ hV₂)
  exact ⟨safely_of_inv_done (Done := fun y => ∀ cid,
      spec.LaneDone cid (y.cores.get cid) (y.shared.fifos.get cid))
      (hInit inp₁ hV₁) (fun _ _ h hE => (batch4_step_preserves spec h hE).1)
      (fun _ hy hd cid => ⟨hd cid, spec.done_post cid (inp₁ cid) _ _ _ (hy.2.2.2 cid) (hd cid)⟩),
    qImemRam_obs_irrelevant,
    ⟨bioDone₁, bioDone₂, hEvOk, hPlan₁.toBioSystemSteps, hPlan₂.toBioSystemSteps,
     fun cid => ⟨hDone₁ cid, spec.done_post cid (inp₁ cid) _ _ _ (hInv1.2.2.2 cid) (hDone₁ cid)⟩,
     fun cid => ⟨hDone₂ cid, spec.done_post cid (inp₂ cid) _ _ _ (hInv2.2.2.2 cid) (hDone₂ cid)⟩,
     hPlan₁.pcTrace_eq hPlan₂ (fun _ => rfl)⟩,
    fair_of_inv_rank (hInit inp₁ hV₁) (fun _ _ h hE => batch4_step_preserves spec h hE)
      fun bio hy hz cid => by
        have hzLane : spec.LaneRank cid (bio.cores.get cid) (bio.shared.imems.get cid)
            (bio.shared.fifos.get cid) = 0 := by
          unfold Batch4ProductSpec.totalRank at hz
          rcases coreId_cases cid with rfl | rfl | rfl | rfl <;> omega
        have hd := spec.rank_zero_done cid (inp₁ cid) _ _ _ (hy.2.2.2 cid) hzLane
        exact ⟨hd, spec.done_post cid (inp₁ cid) _ _ _ (hy.2.2.2 cid) hd⟩⟩

end Batch4Compose

/-! ## 9. Combinator 2 — `eventSafe_schedule_compose` & Generalized `TimingCtMode` -/

/-- Generalized timing-only CT equivalence mode for multi-core BIO schedules (zero Kraken TCB):
- `pcUniform`: identical schedule length and identical per-core `corePcTrace` on all 4 cores.
- `rtlCycleBalanced cycleCost`: identical schedule length and identical total RTL cycle count
  (for cycle-balanced conditional branch diamonds such as P-256 root-merge guards). -/
inductive TimingCtMode where
  | pcUniform
  | rtlCycleBalanced (cycleCost : BioSystem → BioEvent → Nat)

/-- Total RTL cycle cost along an event trace `evs` starting from `sys`. -/
noncomputable def traceCycleCost (cycleCost : BioSystem → BioEvent → Nat) :
    BioSystem → List BioEvent → Nat
  | _, [] => 0
  | sys, ev :: rest => cycleCost sys ev + traceCycleCost cycleCost (stepSystem sys ev).1 rest

theorem traceCycleCost_append (cost : BioSystem → BioEvent → Nat)
    {s0 s1 : BioSystem} {e1 e2 : List BioEvent} (h1 : BioSystemSteps e1 s0 s1) :
    traceCycleCost cost s0 (e1 ++ e2) =
      traceCycleCost cost s0 e1 + traceCycleCost cost s1 e2 := by
  induction h1 with
  | nil _ => simp [traceCycleCost]
  | cons hs _ ih =>
    simp only [List.cons_append, traceCycleCost, hs, ih, Nat.add_assoc]

/-- Timing-only CT equivalence relation between two BIO executions under `mode`. -/
def TimingCtRel : TimingCtMode → BioSystem → List BioEvent → BioSystem → List BioEvent → Prop
  | .pcUniform, s₁, evs₁, s₂, evs₂ =>
    evs₁.length = evs₂.length ∧
    ∀ cid : CoreId, corePcTrace cid s₁ evs₁ = corePcTrace cid s₂ evs₂
  | .rtlCycleBalanced cost, s₁, evs₁, s₂, evs₂ =>
    evs₁.length = evs₂.length ∧
    traceCycleCost cost s₁ evs₁ = traceCycleCost cost s₂ evs₂

theorem TimingCtRel.append {mode : TimingCtMode} {s1 s1' s2 s2' : BioSystem}
    {e1 e1' e2 e2' : List BioEvent}
    (hs1 : BioSystemSteps e1 s1 s1') (hs2 : BioSystemSteps e1' s2 s2')
    (h1 : TimingCtRel mode s1 e1 s2 e1') (h2 : TimingCtRel mode s1' e2 s2' e2') :
    TimingCtRel mode s1 (e1 ++ e2) s2 (e1' ++ e2') := by
  cases mode with
  | pcUniform =>
    exact ⟨by simp [h1.1, h2.1], fun cid => corePcTrace_append_eq hs1 hs2 (h1.2 cid) (h2.2 cid)⟩
  | rtlCycleBalanced cost =>
    refine ⟨by simp [h1.1, h2.1], ?_⟩
    rw [traceCycleCost_append cost hs1, traceCycleCost_append cost hs2, h1.2, h2.2]

/-- Core `cid` is enabled and its next architectural instruction writes `x28` (`evSet`). -/
def CoreWritesEvSet (cid : CoreId) (sys : BioSystem) : Prop :=
  sys.coreEnabled.get cid = true ∧ (sys.cores.get cid).trapped = false ∧
  match (sys.cores.get cid).pendingWb with
  | some wb => wb.rd = .x28
  | none =>
    let pc32 := (sys.cores.get cid).pc &&& ~~~1#32
    match bioDecode (bioFetchHalf cid sys.shared pc32) (bioFetchWord32 cid sys.shared pc32) with
    | some d => d.rd = some .x28
    | none => False

/-- Core `cid` is enabled and its next architectural instruction writes `x29` (`evClr`). -/
def CoreWritesEvClr (cid : CoreId) (sys : BioSystem) : Prop :=
  sys.coreEnabled.get cid = true ∧ (sys.cores.get cid).trapped = false ∧
  match (sys.cores.get cid).pendingWb with
  | some wb => wb.rd = .x29
  | none =>
    let pc32 := (sys.cores.get cid).pc &&& ~~~1#32
    match bioDecode (bioFetchHalf cid sys.shared pc32) (bioFetchWord32 cid sys.shared pc32) with
    | some d => d.rd = some .x29
    | none => False

/-- Core `cid` is enabled and its next architectural instruction reads `x30` (`evWait`). -/
def CoreWaitsEvent (cid : CoreId) (sys : BioSystem) : Prop :=
  sys.coreEnabled.get cid = true ∧ (sys.cores.get cid).trapped = false ∧
  (sys.cores.get cid).pendingWb = none ∧
  let pc32 := (sys.cores.get cid).pc &&& ~~~1#32
  match bioDecode (bioFetchHalf cid sys.shared pc32) (bioFetchWord32 cid sys.shared pc32) with
  | some d => bioEventRd d = true
  | none => False

/-- Explicit `x27`-before-`x30` discipline: whenever any core is at an `x30` event wait in a
state satisfying `P`, its event mask `x27` is non-zero (ruling out E7 silent fallthrough). -/
def X27BeforeX30Safe (P : BioSystem → Prop) : Prop :=
  ∀ sys, P sys → ∀ cid : CoreId, CoreWaitsEvent cid sys →
    (sys.cores.get cid).eventMask ≠ 0#32

/-- Optional bounded cycle-separation guard-band parameters (`minGuardCycles = 0` enforces
atomic-step separation; `minGuardCycles > 0` certifies explicit RTL guard-band separation
between distinct-core `x28`/`x29` writers, e.g., `p256_{3,4}core`, `w7_rm*`, `ed25519_{3,4}bio`). -/
structure GuardBandSpec where
  minGuardCycles : Nat := 0
  stepCycles : BioSystem → BioEvent → Nat := fun _ _ => 1

/-- Updated last-writer tracker for `CoreWritesEvSet` / `CoreWritesEvClr` along a `BioEvent`. -/
noncomputable def nextGuardWriter (pred : CoreId → BioSystem → Prop)
    (prev : Option (CoreId × Nat)) (now : Nat) (sys : BioSystem) (ev : BioEvent) :
    Option (CoreId × Nat) :=
  match ev with
  | .coreStep cid _ =>
    if (Classical.propDecidable (pred cid sys)).decide then some (cid, now) else prev
  | _ => prev

/-- Inductive guard-band separation certificate along a concrete `BioEvent` trace. -/
inductive TraceGuardBandOk (gb : GuardBandSpec) :
    Option (CoreId × Nat) → Option (CoreId × Nat) → Nat → BioSystem → List BioEvent → Prop
  | nil (ls lc : Option (CoreId × Nat)) (now : Nat) (sys : BioSystem) :
      TraceGuardBandOk gb ls lc now sys []
  | cons {ls lc : Option (CoreId × Nat)} {now : Nat} {sys : BioSystem}
      {ev : BioEvent} {rest : List BioEvent}
      (hSet : ∀ cid clk cPrev tPrev, ev = .coreStep cid clk → CoreWritesEvSet cid sys →
        ls = some (cPrev, tPrev) → cPrev ≠ cid → tPrev + gb.minGuardCycles ≤ now)
      (hClr : ∀ cid clk cPrev tPrev, ev = .coreStep cid clk → CoreWritesEvClr cid sys →
        lc = some (cPrev, tPrev) → cPrev ≠ cid → tPrev + gb.minGuardCycles ≤ now)
      (hRest : TraceGuardBandOk gb (nextGuardWriter CoreWritesEvSet ls now sys ev)
        (nextGuardWriter CoreWritesEvClr lc now sys ev)
        (now + gb.stepCycles sys ev) (stepSystem sys ev).1 rest) :
      TraceGuardBandOk gb ls lc now sys (ev :: rest)

/-- Trivial guard-band certificate whenever `gb.minGuardCycles = 0` (any trace passes). -/
theorem traceGuardBandOk_of_zero {gb : GuardBandSpec} (h0 : gb.minGuardCycles = 0)
    (ls lc : Option (CoreId × Nat)) (now : Nat) (sys : BioSystem) (evs : List BioEvent)
    (hls : ∀ c t, ls = some (c, t) → t ≤ now) (hlc : ∀ c t, lc = some (c, t) → t ≤ now) :
    TraceGuardBandOk gb ls lc now sys evs := by
  have hStep : ∀ (pred : CoreId → BioSystem → Prop) (prev : Option (CoreId × Nat))
      (ev : BioEvent) (s : BioSystem) (t0 : Nat), (∀ c t, prev = some (c, t) → t ≤ t0) →
      ∀ c t, nextGuardWriter pred prev t0 s ev = some (c, t) → t ≤ t0 + gb.stepCycles s ev := by
    intro pred prev ev s t0 hp c t hEq
    cases ev with
    | coreStep cid _ =>
      dsimp only [nextGuardWriter] at hEq
      split at hEq
      · cases hEq
        omega
      · exact Nat.le_trans (hp c t hEq) (Nat.le_add_right ..)
    | _ => exact Nat.le_trans (hp c t hEq) (Nat.le_add_right ..)
  induction evs generalizing ls lc now sys with
  | nil => exact .nil ls lc now sys
  | cons ev rest ih =>
    exact .cons (fun _ _ cP tP _ _ hEq _ => h0 ▸ Nat.add_zero tP ▸ hls cP tP hEq)
      (fun _ _ cP tP _ _ hEq _ => h0 ▸ Nat.add_zero tP ▸ hlc cP tP hEq)
      (ih _ _ _ _ (hStep _ ls ev sys now hls) (hStep _ lc ev sys now hlc))

/-- **Event-Safe Multi-Core Schedule Specification (`EventSafeScheduleSpec`, Zero Kraken TCB):**
Combines `priority_demux` single-writer separation (`CoreWritesEvSet`/`CoreWritesEvClr`),
explicit `x27`-before-`x30` safety, optional cycle guard-band invariants, and generalized
`TimingCtMode` (`pcUniform` or `rtlCycleBalanced`). -/
structure EventSafeScheduleSpec (Inp : Type) (mask : BitVec 4) (imemPred : Vec4 Imem → Prop)
    (validInp : Inp → Prop) (feedInputs : Inp → BioSystem → BioSystem)
    (Post : Inp → BioSystem → Prop) where
  KInv : Inp → BioSystem → Prop
  KDone : BioSystem → Prop
  inv_viewEq : ∀ inp s₁ s₂, BioCryptoViewEq s₁ s₂ → KInv inp s₁ → KInv inp s₂
  no_quantum : ∀ inp bio, KInv inp bio → ∀ cid : CoreId, bio.coreEnabled.get cid = true →
    NoQuantumAccess cid (bio.cores.get cid) bio.shared
  init_ok : ∀ inp bio0, validInp inp → CryptoBioReadyState mask imemPred bio0 →
    KInv inp (feedInputs inp bio0)
  coreStep_preserves : ∀ inp bio cid clk, KInv inp bio → bio.coreEnabled.get cid = true →
    KInv inp (stepSystem bio (.coreStep cid clk)).1
  done_post : ∀ inp bio, KInv inp bio → KDone bio → Post inp bio
  priority_demux_free : ∀ inp, PriorityDemuxRaceFree (KInv inp) CoreWritesEvSet CoreWritesEvClr
  x27_before_x30 : ∀ inp, X27BeforeX30Safe (KInv inp)
  gb : GuardBandSpec := {}
  ctMode : TimingCtMode := .pcUniform
  schedEvs : Inp → List BioEvent
  sched_cryptoEnv : ∀ inp, validInp inp → ∀ ev ∈ schedEvs inp, IsCryptoEnvBioEvent ev
  sched_exec : ∀ inp bio0, validInp inp → CryptoBioReadyState mask imemPred bio0 →
    ∃ bioDone,
      BioSystemSteps (schedEvs inp) (feedInputs inp bio0) bioDone ∧
      KDone bioDone ∧
      TraceGuardBandOk gb none none 0 (feedInputs inp bio0) (schedEvs inp)
  sched_ct : ∀ inp₁ inp₂ bio0, validInp inp₁ → validInp inp₂ →
    CryptoBioReadyState mask imemPred bio0 →
    TimingCtRel ctMode (feedInputs inp₁ bio0) (schedEvs inp₁)
      (feedInputs inp₂ bio0) (schedEvs inp₂)

/-- **Combinator 2 — `eventSafe_schedule_compose` (Zero Kraken TCB):**
Erases any `EventSafeScheduleSpec` into:
1. Arbitrary-interleaving `Safely cryptoEnvStepTrans` whose reachable states simultaneously obey
   `PriorityDemuxRaceFree` (single-writer `x28`/`x29`) and `X27BeforeX30Safe`,
2. Constructive `BioSystemSteps` + `TraceGuardBandOk` runs reaching `KDone ∧ Post`,
3. Generalized `TimingCtRel spec.ctMode` (`pcUniform` or `rtlCycleBalanced`) +
   `ImemRam.qImemRam_obs_irrelevant`. -/
theorem eventSafe_schedule_compose {Inp mask imemPred validInp feedInputs Post}
    (spec : EventSafeScheduleSpec Inp mask imemPred validInp feedInputs Post)
    {inp₁ inp₂ : Inp} {bio0 : BioSystem}
    (hI1 : validInp inp₁) (hI2 : validInp inp₂)
    (hR : CryptoBioReadyState mask imemPred bio0) :
    Safely cryptoEnvStepTrans (fun bio => spec.KDone bio ∧ Post inp₁ bio)
      (feedInputs inp₁ bio0) ∧
    (∀ evs bio', (∀ ev ∈ evs, IsCryptoEnvBioEvent ev) →
      BioSystemSteps evs (feedInputs inp₁ bio0) bio' →
      (∀ c₁ c₂, CoreWritesEvSet c₁ bio' → CoreWritesEvSet c₂ bio' → c₁ = c₂) ∧
      (∀ c₁ c₂, CoreWritesEvClr c₁ bio' → CoreWritesEvClr c₂ bio' → c₁ = c₂) ∧
      (∀ cid, CoreWaitsEvent cid bio' → (bio'.cores.get cid).eventMask ≠ 0#32)) ∧
    (∀ st₁ st₂ : ImemRamState, ∀ inp : ImemRamIn,
      (qImemRam.stepFn st₁.toQ inp.toQ).2 = (qImemRam.stepFn st₂.toQ inp.toQ).2) ∧
    ∃ bioDone₁ bioDone₂,
      BioSystemSteps (spec.schedEvs inp₁) (feedInputs inp₁ bio0) bioDone₁ ∧
      BioSystemSteps (spec.schedEvs inp₂) (feedInputs inp₂ bio0) bioDone₂ ∧
      spec.KDone bioDone₁ ∧ Post inp₁ bioDone₁ ∧
      spec.KDone bioDone₂ ∧ Post inp₂ bioDone₂ ∧
      TraceGuardBandOk spec.gb none none 0 (feedInputs inp₁ bio0) (spec.schedEvs inp₁) ∧
      TraceGuardBandOk spec.gb none none 0 (feedInputs inp₂ bio0) (spec.schedEvs inp₂) ∧
      TimingCtRel spec.ctMode (feedInputs inp₁ bio0) (spec.schedEvs inp₁)
        (feedInputs inp₂ bio0) (spec.schedEvs inp₂) := by
  have hStepPres : ∀ inp bio ev, spec.KInv inp bio → IsCryptoEnvBioEvent ev →
      spec.KInv inp (stepSystem bio ev).1 := fun inp bio ev hInv hEv =>
    cryptoEnv_step_dispatch hEv (spec.no_quantum inp bio hInv)
      (fun _ hv => spec.inv_viewEq inp bio _ hv hInv)
      (fun cid clk hen => spec.coreStep_preserves inp bio cid clk hInv hen)
  obtain ⟨bioDone₁, hSteps1, hDone1, hGb1⟩ := spec.sched_exec inp₁ bio0 hI1 hR
  obtain ⟨bioDone₂, hSteps2, hDone2, hGb2⟩ := spec.sched_exec inp₂ bio0 hI2 hR
  have hInv1 := bioSteps_preserves_inv (spec.KInv inp₁) (hStepPres inp₁) hSteps1
    (spec.sched_cryptoEnv inp₁ hI1) (spec.init_ok inp₁ bio0 hI1 hR)
  have hInv2 := bioSteps_preserves_inv (spec.KInv inp₂) (hStepPres inp₂) hSteps2
    (spec.sched_cryptoEnv inp₂ hI2) (spec.init_ok inp₂ bio0 hI2 hR)
  refine ⟨safely_of_inv_done (spec.init_ok inp₁ bio0 hI1 hR) (hStepPres inp₁)
      (fun y hy hd => ⟨hd, spec.done_post inp₁ y hy hd⟩),
    fun evs bio' hEvs hSteps => by
      have hInv' := bioSteps_preserves_inv (spec.KInv inp₁) (hStepPres inp₁) hSteps hEvs
        (spec.init_ok inp₁ bio0 hI1 hR)
      have hPd := spec.priority_demux_free inp₁ bio' hInv'
      exact ⟨hPd.1, hPd.2, spec.x27_before_x30 inp₁ bio' hInv'⟩,
    qImemRam_obs_irrelevant, bioDone₁, bioDone₂, hSteps1, hSteps2,
    hDone1, spec.done_post inp₁ _ hInv1 hDone1, hDone2, spec.done_post inp₂ _ hInv2 hDone2,
    hGb1, hGb2, spec.sched_ct inp₁ inp₂ bio0 hI1 hI2 hR⟩

/-! ## 10. Combinator 3 — `phase_overlay_compose` (Sequential Phase / Self-DMA / `micro_stub`) -/

/-- Loading `words` at `baseWord` into a `WordMem` preserves every word address outside
`{baseWord + k | k < words.length}` (disjoint live SRAM / `micro_stub` preservation). -/
theorem wordMem_readWord_loadWords_disjoint {n : Nat} (m : WordMem n) (baseWord addr : BitVec n)
    (words : List (BitVec 32))
    (hdisj : ∀ k : Nat, k < words.length → addr ≠ baseWord + BitVec.ofNat n k) :
    (m.loadWords baseWord words).readWord addr = m.readWord addr := by
  have hGo : ∀ (ws : List (BitVec 32)) (idx : Nat) (acc : WordMem n),
      (∀ k : Nat, k < ws.length → addr ≠ baseWord + BitVec.ofNat n (idx + k)) →
      (WordMem.loadWords.go baseWord idx acc ws).readWord addr = acc.readWord addr := by
    intro ws
    induction ws with
    | nil => exact fun _ _ _ => rfl
    | cons w rest ih =>
      intro idx acc hd
      have hne : baseWord + BitVec.ofNat n idx ≠ addr :=
        (hd 0 (by simp)).symm
      rw [WordMem.loadWords.go,
        ih (idx + 1) _ fun k hk => by
          simpa [Nat.add_assoc, Nat.add_comm 1 k] using hd (k + 1) (Nat.succ_lt_succ hk),
        WordMem.readWord_writeWord_ne acc hne w]
  exact hGo words 0 m fun k hk => by simpa using hdisj k hk

/-- Reading word `baseWord + k` after `m.loadWords baseWord words` returns `words[k]` whenever
`words.length ≤ 2 ^ n` (no address wraparound). -/
theorem wordMem_readWord_loadWords_in {n : Nat} (m : WordMem n) (baseWord : BitVec n)
    (words : List (BitVec 32)) (hfit : words.length ≤ 2 ^ n) {k : Nat} (hk : k < words.length) :
    (m.loadWords baseWord words).readWord (baseWord + BitVec.ofNat n k) = words[k] := by
  have hShift : ∀ (ws : List (BitVec 32)) (b : BitVec n) (idx : Nat) (acc : WordMem n),
      WordMem.loadWords.go b idx acc ws = acc.loadWords (b + BitVec.ofNat n idx) ws := by
    intro ws
    induction ws with
    | nil => exact fun _ _ _ => rfl
    | cons _ _ ih =>
      intro b idx acc
      unfold WordMem.loadWords
      rw [WordMem.loadWords.go, WordMem.loadWords.go, BitVec.add_zero, ih b (idx + 1),
        ih (b + BitVec.ofNat n idx) 1, BitVec.add_assoc, ← BitVec.ofNat_add]
  induction words generalizing m baseWord k with
  | nil => cases hk
  | cons w rest ih =>
    unfold WordMem.loadWords
    rw [WordMem.loadWords.go, BitVec.add_zero, hShift]
    cases k with
    | zero =>
      rw [BitVec.add_zero, wordMem_readWord_loadWords_disjoint _ _ _ rest,
        WordMem.readWord_writeWord_same]
      · rfl
      · intro j hj hEq
        have hSub := congrArg (fun x => (x - baseWord).toNat) hEq
        rw [BitVec.sub_self, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm baseWord,
          BitVec.add_sub_cancel] at hSub
        simp only [BitVec.toNat_ofNat, Nat.zero_mod, List.length_cons] at hSub hfit
        rw [Nat.mod_eq_of_lt (by omega : 1 + j < 2 ^ n)] at hSub
        omega
    | succ k' =>
      rw [show baseWord + BitVec.ofNat n (k' + 1) =
          (baseWord + BitVec.ofNat n 1) + BitVec.ofNat n k'
        by rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 k']]
      exact ih _ (baseWord + BitVec.ofNat n 1) (Nat.le_of_succ_le hfit) (Nat.lt_of_succ_lt_succ hk)

/-- Canonical host-overlay event sequence: disable all cores, load `phase2Words` into core
`cid`'s IMEM at `baseWord`, and re-enable/restart cores according to `(mask2, rst2)`. -/
def hostLoadOverlayEvs (cid : CoreId) (baseWord : BitVec 10) (phase2Words : List (BitVec 32))
    (mask2 rst2 : BitVec 4) : List BioEvent :=
  [.host (.setCoreCtrl 0#4 0#4), .host (.loadImem cid baseWord phase2Words),
   .host (.setCoreCtrl mask2 rst2)]

/-- Executing `hostLoadOverlayEvs` loads `phase2Words` into core `cid`'s IMEM while preserving
every live SRAM / `micro_stub` word outside `[baseWord, baseWord + phase2Words.length)` and
preserving all other cores' IMEMs. -/
theorem hostLoadOverlay_disjoint_preserves_live (sys : BioSystem) (cid : CoreId)
    (baseWord : BitVec 10) (phase2Words : List (BitVec 32)) (mask2 rst2 : BitVec 4)
    (hfit : phase2Words.length ≤ 1024) :
    let sys' := runTrace sys (hostLoadOverlayEvs cid baseWord phase2Words mask2 rst2)
    BioSystemSteps (hostLoadOverlayEvs cid baseWord phase2Words mask2 rst2) sys sys' ∧
    (∀ k (hk : k < phase2Words.length),
      (sys'.shared.imems.get cid).readWord (baseWord + BitVec.ofNat 10 k) = phase2Words[k]) ∧
    (∀ addr : BitVec 10,
      (∀ k, k < phase2Words.length → addr ≠ baseWord + BitVec.ofNat 10 k) →
      (sys'.shared.imems.get cid).readWord addr = (sys.shared.imems.get cid).readWord addr) ∧
    (∀ other : CoreId, other ≠ cid → sys'.shared.imems.get other = sys.shared.imems.get other) ∧
    (∀ c : CoreId, sys'.coreEnabled.get c = mask2.getLsbD c.val) := by
  dsimp only
  have hImEq :
      (runTrace sys (hostLoadOverlayEvs cid baseWord phase2Words mask2 rst2)).shared.imems =
      sys.shared.imems.set cid ((sys.shared.imems.get cid).loadWords baseWord phase2Words) := by
    rcases coreId_cases cid with rfl | rfl | rfl | rfl <;>
      simp [runTrace, hostLoadOverlayEvs, stepSystem, applyHostAction, Vec4.get]
  refine ⟨bioSystemSteps_of_runTrace _ _, fun k hk => ?_, fun addr hdisj => ?_,
    fun other hne => ?_, fun c => ?_⟩
  · rw [hImEq, Vec4.get_set_same]
    exact wordMem_readWord_loadWords_in _ baseWord phase2Words hfit hk
  · rw [hImEq, Vec4.get_set_same]
    exact wordMem_readWord_loadWords_disjoint _ baseWord addr phase2Words hdisj
  · rw [hImEq, Vec4.get_set_of_ne _ hne.symm]
  · rcases coreId_cases c with rfl | rfl | rfl | rfl <;> rfl

/-- Quiescent boundary state between sequential overlay phases: all FIFOs empty, all sticky
events cleared (`0#24`), every active core parked, and `LiveData` (preserved `micro_stub` /
live SRAM data) holds. -/
def PhaseQuiescent (mask : BitVec 4) (LiveData : BioSystem → Prop) (bio : BioSystem) : Prop :=
  (∀ f : FifoId, (bio.shared.fifos.get f).entries = []) ∧
  bio.shared.eventBits = 0#24 ∧
  (∀ cid : CoreId, mask.getLsbD cid.val = true → IsParkedCore cid bio) ∧
  LiveData bio

/-- **Sequential Phase / Self-DMA / `micro_stub` Overlay Specification (`PhaseOverlaySpec`,
Zero Kraken TCB):**
Connects Phase 1 (ending quiescent with empty FIFOs, cleared events, and preserved `LiveData`),
an overlay transition (host `loadImem` or self-DMA `micro_stub`, preserving `LiveData`), and
Phase 2 (`Safely`, constructive `BioSystemSteps`, and `LiveRank`). -/
structure PhaseOverlaySpec (mask1 : BitVec 4) (LiveData : BioSystem → Prop)
    (bio0 : BioSystem) (FinalPost : BioSystem → Prop) where
  Inv1 : BioSystem → Prop
  Done1 : BioSystem → Prop
  rank1 : BioSystem → Nat
  init1 : Inv1 bio0
  step1 : ∀ bio ev, Inv1 bio → IsCryptoEnvBioEvent ev →
    Inv1 (stepSystem bio ev).1 ∧ rank1 (stepSystem bio ev).1 ≤ rank1 bio
  rank1_zero : ∀ bio, Inv1 bio → rank1 bio = 0 → Done1 bio
  done1_quiescent : ∀ bio, Inv1 bio → Done1 bio → PhaseQuiescent mask1 LiveData bio
  evs1 : List BioEvent
  evs1_crypto : ∀ ev ∈ evs1, IsCryptoEnvBioEvent ev
  exec1 : ∃ bio1, BioSystemSteps evs1 bio0 bio1 ∧ Done1 bio1
  overlayEvs : List BioEvent
  overlay_step : ∀ bio1, Done1 bio1 → PhaseQuiescent mask1 LiveData bio1 →
    ∃ bio2, BioSystemSteps overlayEvs bio1 bio2 ∧ LiveData bio2 ∧
      ∃ (Inv2 : BioSystem → Prop) (Done2 : BioSystem → Prop) (rank2 : BioSystem → Nat),
        Inv2 bio2 ∧
        (∀ bio ev, Inv2 bio → IsCryptoEnvBioEvent ev →
          Inv2 (stepSystem bio ev).1 ∧ rank2 (stepSystem bio ev).1 ≤ rank2 bio) ∧
        (∀ bio, Inv2 bio → rank2 bio = 0 → Done2 bio) ∧
        (∀ bio, Inv2 bio → Done2 bio → FinalPost bio) ∧
        (∃ evs2 bioFinal, (∀ ev ∈ evs2, IsCryptoEnvBioEvent ev) ∧
          BioSystemSteps evs2 bio2 bioFinal ∧ Done2 bioFinal)

/-- **Combinator 3 — `phase_overlay_compose` (Zero Kraken TCB):**
Composes Phase 1 → quiescent boundary → host/self-DMA overlay preserving live SRAM & stub →
Phase 2 into end-to-end `BioSystemSteps` functional correctness, nested `Safely`, and two-phase
`LiveRank` fair termination (`FairTerminates`). -/
theorem phase_overlay_compose {mask1 LiveData bio0 FinalPost}
    (spec : PhaseOverlaySpec mask1 LiveData bio0 FinalPost) :
    (∃ bio1 bio2 evs2 bioFinal,
      BioSystemSteps (spec.evs1 ++ spec.overlayEvs ++ evs2) bio0 bioFinal ∧
      spec.Done1 bio1 ∧ PhaseQuiescent mask1 LiveData bio1 ∧
      LiveData bio2 ∧ FinalPost bioFinal) ∧
    Safely cryptoEnvStepTrans
      (fun b1 => spec.Done1 b1 ∧ PhaseQuiescent mask1 LiveData b1 ∧
        ∃ b2, BioSystemSteps spec.overlayEvs b1 b2 ∧ LiveData b2 ∧
          Safely cryptoEnvStepTrans FinalPost b2)
      bio0 ∧
    FairTerminates spec.rank1 bio0 (fun b1 =>
      spec.Done1 b1 ∧ PhaseQuiescent mask1 LiveData b1 ∧
      ∃ b2, BioSystemSteps spec.overlayEvs b1 b2 ∧ LiveData b2 ∧
        ∃ rank2 : BioSystem → Nat, FairTerminates rank2 b2 FinalPost) := by
  have hPost1 : ∀ b1, spec.Inv1 b1 → spec.Done1 b1 →
      spec.Done1 b1 ∧ PhaseQuiescent mask1 LiveData b1 ∧
      ∃ b2, BioSystemSteps spec.overlayEvs b1 b2 ∧ LiveData b2 ∧
        Safely cryptoEnvStepTrans FinalPost b2 ∧
        (∃ evs2 bioFinal, BioSystemSteps evs2 b2 bioFinal ∧ FinalPost bioFinal) ∧
        ∃ rank2 : BioSystem → Nat, FairTerminates rank2 b2 FinalPost := by
    intro b1 hI1 hD1
    have hQ1 := spec.done1_quiescent b1 hI1 hD1
    obtain ⟨b2, hOv, hLive2, Inv2, Done2, rank2, hI2, hSt2, hRz2, hDp2, evs2, bioF, hC2, hS2,
      hD2⟩ := spec.overlay_step b1 hD1 hQ1
    have hInvF := bioSteps_preserves_inv Inv2 (fun b ev h hE => (hSt2 b ev h hE).1) hS2 hC2 hI2
    exact ⟨hD1, hQ1, b2, hOv, hLive2,
      safely_of_inv_done hI2 (fun b ev h hE => (hSt2 b ev h hE).1) hDp2,
      ⟨evs2, bioF, hS2, hDp2 bioF hInvF hD2⟩, rank2,
      fair_of_inv_rank hI2 hSt2 fun b h hz => hDp2 b h (hRz2 b h hz)⟩
  obtain ⟨bio1, hS1, hD1⟩ := spec.exec1
  have hInv1 := bioSteps_preserves_inv spec.Inv1 (fun b ev h hE => (spec.step1 b ev h hE).1)
    hS1 spec.evs1_crypto spec.init1
  obtain ⟨_, hQ1, bio2, hOv, hLive2, _, ⟨evs2, bioF, hS2, hPF⟩, _⟩ := hPost1 bio1 hInv1 hD1
  exact ⟨⟨bio1, bio2, evs2, bioF,
      bioSystemSteps_append (bioSystemSteps_append hS1 hOv) hS2, hD1, hQ1, hLive2, hPF⟩,
    safely_of_inv_done spec.init1 (fun b ev h hE => (spec.step1 b ev h hE).1)
      fun y hy hd =>
        let ⟨h1, h2, b2, h3, h4, h5, _, _⟩ := hPost1 y hy hd
        ⟨h1, h2, b2, h3, h4, h5⟩,
    fair_of_inv_rank spec.init1 spec.step1 fun b h hz =>
      let ⟨h1, h2, b2, h3, h4, _, _, r2, hL2⟩ := hPost1 b h (spec.rank1_zero b h hz)
      ⟨h1, h2, b2, h3, h4, r2, hL2⟩⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
