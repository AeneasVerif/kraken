/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Spec2k1p
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.SpongeMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash.EndToEnd
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.ThreeCoreCompose
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash.Driver
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems

/-!
# BaoWeb `3+1` Co-Existence Composition: `BaoWeb2k1p (Cores 0..2) ⊗ Ghash (Core 3)`
(`Pqc.BaoWeb2k1p.ThreePlusOneGhash`)

Non-vacuous **ZERO-Kraken-TCB** `3+1` co-existence verification of BaoWeb's live-deployed
4-core BIO partition — **ML-KEM-768 `2K+1P` (`baoweb_2k1p_768_c{0,1,2}`)** on Cores `0..2`
co-executing with **persistent Core `3` Shoup-22 `IFRAM0`-DMA GHASH (`ghash_shoup22_dma_c3`)** —
built directly on landed `KrakenKit.StaticThreePlusOneCore` & `KrakenKit.StaticThreePlusOne`:

1. **Runtime-Certified `3+1` Event Predicate & Step-Level Interleaving Composition**:
   - `IsCertifiedBaoWebGhashEvent`, `Trace012Confined`, `Trace3Confined`.
   - `baoweb_ghash_3plus1_trace_projection`: exact `StateEq012`, `StateEq3`, `bioObsTrace`,
     `baoExtObsTrace`, and `corePcTrace` projection for ANY interleaved `3+1` trace `evs`.
   - `baoweb_ghash_3plus1_universal_ct`: universal-schedule 4-core `(pc, memAddr?, status)` and
     `corePcTrace` constant-time noninterference paired with `ImemRam.qImemRam_obs_irrelevant`.
   - `baoweb_ghash_3plus1_hw_contention_free`: global 4-core / 4-FIFO `PriorityDemuxRaceFree`
     (`x28`/`x29`) and `FifoSingleWriterReaderFree`.
   - `baoweb_ghash_3plus1_coreFair_liveness` & `baoweb_ghash_3plus1_safely`: joint
     `AllCoresFair → BioLeadsTo` termination (via `coreFair_leadsTo_of_kahn_progress`) and
     coinductive `Concurrency.Safely` preservation.
2. **Unconditional Core `3` `Ghash` `Trace3Confined` Certification**:
   - `ghash_c3_boot_bioSystemSteps_confined`: kernel-certified `Core3ConfinedAt` +
     `NoQuantumAccess 3` for real `ghash_shoup22_dma_c3` boot execution.
   - `ghash_c3_setKey_bioSystemSteps` & `ghash_c3_ghash_bioSystemSteps`: full Core `3` GHASH
     `BioSystemSteps` lifts preserving `StateEq012`, `BaoWeb2k1pReady`, and
     `BaoWeb2k1pHaltedScrubbed`.
3. **Unconditional Multi-Phase `BaoWeb2k1p` (KeyGen / Encaps / Decaps + `hostReload012Evs`)
   ⊗ Multi-Job Persistent Core `3` `Ghash` (NIST SP 800-38D)**:
   - `baoweb2k1pReloadEvs`, `baoweb2k1pReloadEvs_preserves_core3_and_readies_012`.
   - `baoweb_2k1p_3plus1_ghash_session_compose`: single unified 4-core `BioSystemSteps`
     interleaving arbitrary ML-KEM-768 KeyGen/Encaps/Decaps phases (each preceded by
     `hostReload012Evs true` and ending in `BaoWeb2k1pHaltedScrubbed`), persistent Core `3`
     GHASH jobs (`setKey`/`update`/`oneShot` matching NIST SP 800-38D `ghashBlocksAcc`), and
     neutral `.pinChange` events, with BDMA `FilterProtectsWord` isolation.
4. **Core `2` `qPicoRv32` RTL Lift & Concrete 4-Binary Non-Vacuity Witnesses**:
   - `baoweb_2k1p_768_c2_qPicoRv32_refines`, `baoweb_2k1p_3plus1_init_exists`, and
     `baoweb_2k1p_3plus1_step_interleave_witness`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Crypto.AesBitsliced
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

/-! ## 1. Runtime-Certified `3+1` Event Predicate & Step-Level Interleaving Composition -/

/-- Certified `3+1` event predicate for `BaoWeb2k1p (Cores 0..2) ⊗ Ghash (Core 3)`:
permits all 4 core steps, FIFOs `0..2` / `3`, `BaoWeb2k1p` overlay reloads (`hostReload012Evs`),
`FifoEventsDisjointFrom3` event config, Core `3` `IFRAM0` mailbox/DMA `writeExtWord`,
`Ifram0Window0Ok` filter config, and neutral `.pinChange`/`.quantumTick` events, while forbidding
arbitrary untrusted `writeImem`/`loadImem` overwrites. -/
def IsCertifiedBaoWebGhashEvent : BioEvent → Prop
  | .coreStep _ _ => True
  | .host (.setCoreCtrl en rst) => en.getLsbD 3 = true ∧ rst.getLsbD 3 = false
  | .host (.loadImem cid base ws) =>
      cid ≠ 3 ∧ base = 0#10 ∧
      ws = imemWordsOfImage
        (if cid = 0 then baoweb_2k1p_768_c0
         else if cid = 1 then baoweb_2k1p_768_c1
         else baoweb_2k1p_768_c2)
  | .host (.pushFifo _ _) | .host (.popFifo _) => True
  | .host (.clearFifos mask) => mask.getLsbD 3 = false ∨ mask = 0b1000#4
  | .host (.setEvents _) | .host (.clearEvents _) => True
  | .host (.configFifoEvents cfg) => FifoEventsDisjointFrom3 cfg
  | .host (.writeExtWord _ _) => True
  | .host (.configFilter cfg) => Ifram0Window0Ok cfg
  | .pinChange _ | .quantumTick _ _ => True
  | _ => False

theorem isCertifiedBaoWebGhashEvent_is3Plus1 {ev : BioEvent}
    (h : IsCertifiedBaoWebGhashEvent ev) : IsEvent3Plus1 true ev := by
  cases ev with
  | coreStep cid _ =>
    by_cases hc : cid = 3
    · exact Or.inr (Or.inl (by simp [isEvent3, hc]))
    · exact Or.inl (by simp [isEvent012, hc])
  | host act =>
    cases act with
    | setCoreCtrl en rst =>
      exact Or.inl (by
        simp only [isEvent012, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true']
        exact h)
    | loadImem cid _ _ =>
      exact Or.inl (by simp [isEvent012, h.1])
    | pushFifo fid _ | popFifo fid =>
      by_cases hf : fid = 3
      · exact Or.inr (Or.inl (by simp [isEvent3, hf]))
      · exact Or.inl (by simp [isEvent012, hf])
    | clearFifos mask =>
      rcases h with h0 | h3
      · exact Or.inl (by
          simp only [isEvent012, Bool.not_eq_true']
          exact h0)
      · exact Or.inr (Or.inl (by simp [isEvent3, h3]))
    | setEvents _ | clearEvents _ => exact Or.inl rfl
    | configFifoEvents cfg =>
      exact Or.inl ((fifoEventsDisjointFrom3Bool_iff cfg).mpr h)
    | writeExtWord _ _ | configFilter _ => exact Or.inr (Or.inl rfl)
    | writeImem _ _ _ | configGpio _ _ _ _ _ _ _ | configIrq _ => exact h.elim
  | pinChange _ | quantumTick _ _ => exact Or.inr (Or.inr rfl)
  | dmaReqSet _ => exact h.elim

/-- Runtime-certified Cluster `012` confinement along a projected Cluster `012` event trace:
every event satisfies `isEvent012 en3`, and at every intermediate state every Core `0..2`
satisfies `Core012ConfinedAt` and (when enabled) `NoQuantumAccess`. -/
def Trace012Confined (en3 : Bool) (s0 : BioSystem) : List BioEvent → Prop
  | [] =>
      ∀ c : CoreId, c ≠ 3 →
        Core012ConfinedAt c (s0.cores.get c) s0.shared ∧
        (s0.coreEnabled.get c = true → NoQuantumAccess c (s0.cores.get c) s0.shared)
  | ev :: rest =>
      isEvent012 en3 ev = true ∧
      (∀ c : CoreId, c ≠ 3 →
        Core012ConfinedAt c (s0.cores.get c) s0.shared ∧
        (s0.coreEnabled.get c = true → NoQuantumAccess c (s0.cores.get c) s0.shared)) ∧
      Trace012Confined en3 (stepSystem s0 ev).1 rest

/-- Core `3` single-step confinement for `Ghash`: either landed
`StaticThreePlusOneCore.Core3ConfinedAt`, or `ghash_shoup22_dma_c3`'s `pc = 0x8` I-type
instruction `ADDI x2, x2, -1328` (`0xad010113`, whose `ren2 = false` so the immediate's phantom
`rs2 = 16` bitfield is never read by hardware). -/
def Core3GhashConfinedAt (c : BioCoreState) (sh : BioSharedState) : Prop :=
  Core3ConfinedAt c sh ∨
  (c.trapped = false ∧ c.pendingWb = none ∧ c.pc = 0x8#32 ∧
    (sh.imems.get 3).readWord 2#10 = 0xad010113#32)

/-- Runtime-certified Cluster `3` confinement along a projected Cluster `3` event trace:
every event satisfies `isEvent3`, and at every intermediate state Core `3` satisfies
`Core3GhashConfinedAt` and (when enabled) `NoQuantumAccess 3`. -/
def Trace3Confined (s0 : BioSystem) : List BioEvent → Prop
  | [] =>
      Core3GhashConfinedAt (s0.cores.get 3) s0.shared ∧
      (s0.coreEnabled.get 3 = true → NoQuantumAccess 3 (s0.cores.get 3) s0.shared)
  | ev :: rest =>
      isEvent3 ev = true ∧
      Core3GhashConfinedAt (s0.cores.get 3) s0.shared ∧
      (s0.coreEnabled.get 3 = true → NoQuantumAccess 3 (s0.cores.get 3) s0.shared) ∧
      Trace3Confined (stepSystem s0 ev).1 rest

private theorem trace012Confined_head {en3 : Bool} {s0 : BioSystem} {evs : List BioEvent}
    (h : Trace012Confined en3 s0 evs) :
    ∀ c : CoreId, c ≠ 3 →
      Core012ConfinedAt c (s0.cores.get c) s0.shared ∧
      (s0.coreEnabled.get c = true → NoQuantumAccess c (s0.cores.get c) s0.shared) := by
  cases evs with
  | nil => exact h
  | cons _ _ => exact h.2.1

private theorem trace3Confined_head {s0 : BioSystem} {evs : List BioEvent}
    (h : Trace3Confined s0 evs) :
    Core3GhashConfinedAt (s0.cores.get 3) s0.shared ∧
    (s0.coreEnabled.get 3 = true → NoQuantumAccess 3 (s0.cores.get 3) s0.shared) := by
  cases evs with
  | nil => exact h
  | cons _ _ => exact ⟨h.2.1, h.2.2.1⟩

private theorem core3GhashConfinedAt_of_eq3 {s₁ s₂ : BioSystem} (h3 : StateEq3 s₁ s₂)
    (hconf : Core3GhashConfinedAt (s₁.cores.get 3) s₁.shared) :
    Core3GhashConfinedAt (s₂.cores.get 3) s₂.shared := by
  rcases hconf with hc | ⟨ht, hnp, hpc, hw⟩
  · exact Or.inl (core3ConfinedAt_of_eq3 h3 hc)
  · exact Or.inr ⟨h3.1 ▸ ht, h3.1 ▸ hnp, h3.1 ▸ hpc, h3.2.2.1 ▸ hw⟩

private theorem stepCoreCleanOp_addi_x2 (c : BioCoreState) (sh : BioSharedState)
    (clk : BitVec 30) (imm : Int64) (hpc : c.pc = 0x8#32) :
    stepCoreCleanOp 3 c sh { quantum := false, clkCount := clk } (.ADDI .x2 .x2 (.int64 imm)) 4 =
      ({ c with pc := 0xc#32, regs := c.regs.set .x2 (c.regs.get .x2 + imm.toBitVec.setWidth 32) },
       sh, .stepped) := by
  unfold stepCoreCleanOp
  have hpc8 : c.pc &&& ~~~1#32 = 0x8#32 := by rw [hpc]; decide
  have hcrb : checkArchReadBlock c sh (.ADDI .x2 .x2 (.int64 imm)) = none := by
    simp [checkArchReadBlock, archFifoRdMask, archEventRd, opSrcRegs, fifoMaskOfReg,
      firstEmptyFifo, show (Kraken.RISCV.Reg.x2 == .x30) = false by decide]
  have harch : archEvalRegs 3 c sh { quantum := false, clkCount := clk }
      (.ADDI .x2 .x2 (.int64 imm)) = c.regs.toRegFile := by
    simp [archEvalRegs, opSrcRegs, show ¬ (16 ≤ Kraken.RISCV.Reg.x2.toNat) by decide]
  have hpop : popMaskedFifos sh (archFifoRdMask (.ADDI .x2 .x2 (.int64 imm))) = sh := by
    simp [popMaskedFifos, archFifoRdMask, opSrcRegs, fifoMaskOfReg]
  have hrd : opArchRd (.ADDI .x2 .x2 (.int64 imm)) = some .x2 := rfl
  have hdp : execBioDatapathOp 3 sh c.regs.toRegFile 0x8#32 (.ADDI .x2 .x2 (.int64 imm)) 4
      (some .x2) = some (0xc#32, some (c.regs.get .x2 + imm.toBitVec.setWidth 32), sh) := by
    unfold execBioDatapathOp
    have hpcNext :
        (Int64.toBitVec (Int64.ofBitVec
          (((0x8#32 + BitVec.ofNat 32 4) &&& ~~~1#32).zeroExtend 64))).setWidth 32 &&& ~~~1#32 =
        0xc#32 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [BitVec.zeroExtend, hi]
    dsimp only [Kraken.RISCV.Operation.interp, Kraken.RISCV.MachineData.setReg,
      Kraken.RISCV.ConstExpr.interp!, evalBioEffects]
    change some ((Int64.toBitVec (Int64.ofBitVec
        (((0x8#32 + BitVec.ofNat 32 4) &&& ~~~1#32).zeroExtend 64))).setWidth 32 &&& ~~~1#32,
      some ((c.regs.toRegFile.set .x2
        (c.regs.toRegFile.get .x2 + imm.toBitVec.setWidth 32)).get .x2), sh) = _
    rw [hpcNext, Kraken.RISCV.RegFile.get_set_same _ (by decide),
      BioRegs.toRegFile_get_lt16 _ (by decide)]
  have hcwb : checkWriteBlock sh { quantum := false, clkCount := clk } .x2 = none := rfl
  rw [hpc8, hcrb, harch, hpop, hrd]
  dsimp only
  rw [hdp]
  dsimp only
  rw [hcwb]
  dsimp only [applyDeviceWrite]

private theorem stepCore_3_addi_x2_m1328 {s : BioSystem} (clk : BitVec 30)
    (ht : (s.cores.get 3).trapped = false) (hnp : (s.cores.get 3).pendingWb = none)
    (hpc : (s.cores.get 3).pc = 0x8#32)
    (hw : (s.shared.imems.get 3).readWord 2#10 = 0xad010113#32) :
    let imm : Int64 := Kraken.RISCV.rvImmI 0xad010113#32
    let c' : BioCoreState :=
      { s.cores.get 3 with
        pc := 0xc#32
        regs := (s.cores.get 3).regs.set .x2
          ((s.cores.get 3).regs.get .x2 + imm.toBitVec.setWidth 32) }
    stepCore 3 (s.cores.get 3) s.shared { quantum := false, clkCount := clk } =
      (c', s.shared, .stepped) ∧
    bioStepMemAddr? 3 (s.cores.get 3) s.shared { quantum := false, clkCount := clk } = none := by
  let imm : Int64 := Kraken.RISCV.rvImmI 0xad010113#32
  have hf1 : bioFetchHalf 3 s.shared (0x8#32 &&& ~~~1#32) = 0x0113#16 := by
    simp [bioFetchHalf, bioReadHalf, bioReadWord32, routeAddr, hw]
  have hf2 : bioFetchWord32 3 s.shared (0x8#32 &&& ~~~1#32) = 0xad010113#32 := by
    simp [bioFetchWord32, bioReadHalf, bioReadWord32, routeAddr, hw]
  have hdec : bioDecode 0x0113#16 0xad010113#32 =
      some ⟨⟨.ADDI .x2 .x2 (.int64 imm)⟩, 4, .x2, .x16, true, false, some .x2⟩ := rfl
  refine ⟨?_, ?_⟩
  · rw [stepCore_eq_clean_of_wellFormed 3 (s.cores.get 3) s.shared _ ht hnp
      (by rw [hpc, hf1, hf2]; exact hdec) (by decide)]
    exact stepCoreCleanOp_addi_x2 (s.cores.get 3) s.shared clk imm hpc
  · unfold bioStepMemAddr?
    simp only [ht, hnp, hpc, hf1, hf2, hdec, Bool.false_eq_true, ↓reduceIte]
    cases checkReadBlock (s.cores.get 3) s.shared { quantum := false, clkCount := clk }
      ⟨⟨.ADDI .x2 .x2 (.int64 imm)⟩, 4, .x2, .x16, true, false, some .x2⟩ <;> rfl

private theorem stepCore_3_ghash_confined {s₁ s₂ : BioSystem} (clk : BitVec 30)
    (h3 : StateEq3 s₁ s₂) (hconf : Core3GhashConfinedAt (s₁.cores.get 3) s₁.shared) :
    let r₁ := stepSystem s₁ (.coreStep 3 clk)
    let r₂ := stepSystem s₂ (.coreStep 3 clk)
    r₁.2 = r₂.2 ∧
    bioCoreObs 3 s₁ clk = bioCoreObs 3 s₂ clk ∧
    StateEq3 r₁.1 r₂.1 ∧
    StateEq012 s₁ r₁.1 ∧
    r₁.1.quantumEpoch = s₁.quantumEpoch ∧
    r₁.1.shared.gpio = s₁.shared.gpio ∧
    r₁.1.shared.irqCfg = s₁.shared.irqCfg := by
  rcases hconf with hc | ⟨ht, hnp, hpc, hw⟩
  · exact stepCore_3_confined clk h3 hc
  · have h1 := stepCore_3_addi_x2_m1328 (s := s₁) clk ht hnp hpc hw
    have h2 := stepCore_3_addi_x2_m1328 (s := s₂) clk
      (by rw [← h3.1]; exact ht) (by rw [← h3.1]; exact hnp)
      (by rw [← h3.1]; exact hpc) (by rw [← h3.2.2.1]; exact hw)
    cases hen : s₁.coreEnabled.get 3 with
    | false =>
      have hen2 : s₂.coreEnabled.get 3 = false := h3.2.1.symm.trans hen
      refine ⟨by simp [stepSystem, hen, hen2],
        by simp [bioCoreObs, hen, hen2, h3.1],
        by simpa [stepSystem, hen, hen2] using h3,
        by simp [stepSystem, hen]; exact .refl s₁,
        by simp [stepSystem, hen], by simp [stepSystem, hen], by simp [stepSystem, hen]⟩
    | true =>
      have hen2 : s₂.coreEnabled.get 3 = true := h3.2.1.symm.trans hen
      simp only [stepSystem, bioCoreObs, hen, hen2, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        h1.1, h1.2, h2.1, h2.2]
      refine ⟨trivial, by rw [h3.1],
        ⟨by simp [Vec4.get_set_same, h3.1], h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.1,
         h3.2.2.2.2.2⟩,
        ⟨fun c hc => (Vec4.get_set_of_ne _ hc.symm _).symm, fun _ _ => rfl, fun _ _ => rfl,
         fun _ _ => rfl, rfl, rfl⟩, trivial, trivial, trivial⟩

private theorem stepSystem_event3_ghash_frame_congr {s₁ s₂ : BioSystem} {ev : BioEvent}
    (hev : isEvent3 ev = true) (h3 : StateEq3 s₁ s₂)
    (hconf : ∀ clk, ev = .coreStep 3 clk → Core3GhashConfinedAt (s₁.cores.get 3) s₁.shared) :
    let r₁ := stepSystem s₁ ev
    let r₂ := stepSystem s₂ ev
    StateEq3 r₁.1 r₂.1 ∧
    StateEq012 s₁ r₁.1 ∧
    r₁.1.coreEnabled.get 3 = s₁.coreEnabled.get 3 ∧
    r₁.1.quantumEpoch = s₁.quantumEpoch ∧
    r₁.1.shared.gpio = s₁.shared.gpio ∧
    r₁.1.shared.irqCfg = s₁.shared.irqCfg := by
  cases ev with
  | coreStep cid clk =>
    have hc3 : cid = 3 := by simpa [isEvent3] using hev
    subst hc3
    obtain ⟨_, _, hEq, hFr, hqe, hgp, hiq⟩ := stepCore_3_ghash_confined clk h3 (hconf clk rfl)
    have hen3' : (stepSystem s₁ (.coreStep 3 clk)).1.coreEnabled.get 3 = s₁.coreEnabled.get 3 := by
      cases he : s₁.coreEnabled.get 3 <;> simp [stepSystem, he]
    exact ⟨hEq, hFr, hen3', hqe, hgp, hiq⟩
  | _ =>
    exact stepSystem_event3_frame_congr hev h3 fun _ h => by cases h

private theorem noQuantumAccess_of_eq012 {cid : CoreId} (hc3 : cid ≠ 3) {s₁ s₂ : BioSystem}
    (h012 : StateEq012 s₁ s₂) (hdisj : FifoEventsDisjointFrom3 s₁.shared.fifoEvents)
    (hconf : Core012ConfinedAt cid (s₁.cores.get cid) s₁.shared)
    (hen : s₁.coreEnabled.get cid = true)
    (hnoq : NoQuantumAccess cid (s₁.cores.get cid) s₁.shared) :
    NoQuantumAccess cid (s₂.cores.get cid) s₂.shared := by
  have hst := (stepCore_012_confined hc3 0#30 h012 hdisj hconf).1
  have hen2 : s₂.coreEnabled.get cid = true := (h012.2.1 cid hc3).symm.trans hen
  simp only [stepSystem, hen, hen2, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Option.some.injEq] at hst
  unfold NoQuantumAccess isWaitingQuantum at hnoq ⊢
  rw [← hst]
  exact hnoq

private theorem noQuantumAccess_of_eq3 {s₁ s₂ : BioSystem}
    (h3 : StateEq3 s₁ s₂) (hconf : Core3GhashConfinedAt (s₁.cores.get 3) s₁.shared)
    (hen : s₁.coreEnabled.get 3 = true)
    (hnoq : NoQuantumAccess 3 (s₁.cores.get 3) s₁.shared) :
    NoQuantumAccess 3 (s₂.cores.get 3) s₂.shared := by
  have hst := (stepCore_3_ghash_confined 0#30 h3 hconf).1
  have hen2 : s₂.coreEnabled.get 3 = true := h3.2.1.symm.trans hen
  simp only [stepSystem, hen, hen2, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Option.some.injEq] at hst
  unfold NoQuantumAccess isWaitingQuantum at hnoq ⊢
  rw [← hst]
  exact hnoq

/-- **Runtime-Certified `3+1` Interleaved Trace Projection
(`baoweb_ghash_3plus1_trace_projection`):**
Built directly on landed `StaticThreePlusOneCore` (`stepSystem_event012_frame_congr`,
`stepSystem_event3_frame_congr`) with ZERO vacuity: for ANY interleaved `3+1` trace `evs`
whose Cluster `012` projection satisfies `Trace012Confined` and whose Cluster `3` projection
satisfies `Trace3Confined`:
1. `StateEq012 (runTrace sys0 evs) (runTrace sys0 (project012 en3 evs))`,
2. `StateEq3 (runTrace sys0 evs) (runTrace sys0 (project3 evs))`,
3. Exact per-core `(pc, memAddr?, status)` `bioObsTrace` & `baoExtObsTrace` projection on ALL 4
   cores,
4. Exact per-core `corePcTrace` projection on ALL 4 cores (when `sA = sB` or generalized),
5. Preservation of `coreEnabled.get 3 = en3` and `FifoEventsDisjointFrom3`! -/
theorem baoweb_ghash_3plus1_trace_projection {en3 : Bool} (sys0 : BioSystem)
    (evs : List BioEvent) (hen3 : sys0.coreEnabled.get 3 = en3)
    (hdisj : FifoEventsDisjointFrom3 sys0.shared.fifoEvents)
    (hevs : ∀ ev ∈ evs, IsEvent3Plus1 en3 ev)
    (hc012 : Trace012Confined en3 sys0 (project012 en3 evs))
    (hc3 : Trace3Confined sys0 (project3 evs)) :
    let sf := runTrace sys0 evs
    StateEq012 sf (runTrace sys0 (project012 en3 evs)) ∧
    StateEq3 sf (runTrace sys0 (project3 evs)) ∧
    (∀ c : CoreId, c ≠ 3 → bioObsTrace c sys0 evs = bioObsTrace c sys0 (project012 en3 evs)) ∧
    bioObsTrace 3 sys0 evs = bioObsTrace 3 sys0 (project3 evs) ∧
    (∀ c : CoreId, c ≠ 3 →
      baoExtObsTrace c sys0 evs = baoExtObsTrace c sys0 (project012 en3 evs)) ∧
    baoExtObsTrace 3 sys0 evs = baoExtObsTrace 3 sys0 (project3 evs) ∧
    sf.coreEnabled.get 3 = en3 ∧
    FifoEventsDisjointFrom3 sf.shared.fifoEvents := by
  suffices hGen : ∀ (es : List BioEvent) (s s012 s3 : BioSystem),
      (∀ ev ∈ es, IsEvent3Plus1 en3 ev) →
      StateEq012 s s012 → StateEq3 s s3 →
      s.coreEnabled.get 3 = en3 → FifoEventsDisjointFrom3 s.shared.fifoEvents →
      Trace012Confined en3 s012 (project012 en3 es) →
      Trace3Confined s3 (project3 es) →
      StateEq012 (runTrace s es) (runTrace s012 (project012 en3 es)) ∧
      StateEq3 (runTrace s es) (runTrace s3 (project3 es)) ∧
      (∀ c : CoreId, c ≠ 3 → bioObsTrace c s es = bioObsTrace c s012 (project012 en3 es)) ∧
      bioObsTrace 3 s es = bioObsTrace 3 s3 (project3 es) ∧
      (runTrace s es).coreEnabled.get 3 = en3 ∧
      FifoEventsDisjointFrom3 (runTrace s es).shared.fifoEvents by
    obtain ⟨h0, h3, ho0, ho3, he, hd⟩ :=
      hGen evs sys0 sys0 sys0 hevs (.refl _) (.refl _) hen3 hdisj hc012 hc3
    exact ⟨h0, h3, ho0, ho3,
      fun c hc => baoExtObsTrace_eq_of_bioObsTrace_eq (ho0 c hc),
      baoExtObsTrace_eq_of_bioObsTrace_eq ho3, he, hd⟩
  intro es
  induction es with
  | nil =>
    intro s s012 s3 _ h0 h3 he hd _ _
    exact ⟨h0, h3, fun _ _ => rfl, rfl, he, hd⟩
  | cons ev rest ih =>
    intro s s012 s3 hes h0 h3 he hd htc0 htc3
    have hEv := hes ev (List.mem_cons_self ..)
    have hRest := fun e h => hes e (List.mem_cons_of_mem _ h)
    rcases hEv with h1 | h2 | hN
    · have hNot3 : isEvent3 ev = false :=
        Bool.eq_false_iff.mpr fun h => isEvent012_isEvent3_disjoint en3 ev ⟨h1, h⟩
      simp only [project012, List.filter_cons, h1, ↓reduceIte] at htc0 ⊢
      simp only [project3, List.filter_cons, hNot3, Bool.false_eq_true, ↓reduceIte] at htc3 ⊢
      have hConfS : ∀ cid clk, ev = .coreStep cid clk →
          Core012ConfinedAt cid (s.cores.get cid) s.shared := fun cid clk hEq => by
        have hc : cid ≠ 3 := by
          subst hEq
          simpa [isEvent012] using h1
        exact core012ConfinedAt_of_eq012 hc h0.symm (h0.2.2.2.2.2 ▸ hd) (htc0.2.1 cid hc).1
      obtain ⟨hEq0', hFr3, he', hd', _, _, _⟩ :=
        stepSystem_event012_frame_congr h1 h0 he hd hConfS
      obtain ⟨ih0, ih3, iho0, iho3, ihe, ihd⟩ :=
        ih (stepSystem s ev).1 (stepSystem s012 ev).1 s3 hRest hEq0'
          (hFr3.symm.trans h3) he' hd' htc0.2.2 htc3
      refine ⟨ih0, ih3, fun c hc => ?_, ?_, ihe, ihd⟩
      · cases ev with
        | coreStep cid clk =>
          have hcid3 : cid ≠ 3 := by simpa [isEvent012] using h1
          have hEq := iho0 c hc
          dsimp only [project012] at hEq
          simp only [bioObsTrace]
          by_cases hcc : cid = c
          · subst hcc
            have hObs := (stepCore_012_confined hcid3 clk h0 hd (hConfS cid clk rfl)).2.1
            simp only [beq_self_eq_true, ↓reduceIte, hObs, hEq]
          · have hbf : (cid == c) = false := beq_eq_false_iff_ne.mpr hcc
            simp only [hbf, Bool.false_eq_true, ↓reduceIte, hEq]
        | host _ | quantumTick _ _ | pinChange _ | dmaReqSet _ =>
          exact iho0 c hc
      · cases ev with
        | coreStep cid clk =>
          have hcid3 : cid ≠ 3 := by simpa [isEvent012] using h1
          have hbf : (cid == 3) = false := beq_eq_false_iff_ne.mpr hcid3
          dsimp only [project3] at iho3
          simpa [bioObsTrace, hbf] using iho3
        | host _ | quantumTick _ _ | pinChange _ | dmaReqSet _ =>
          exact iho3
    · have hNot0 : isEvent012 en3 ev = false :=
        Bool.eq_false_iff.mpr fun h => isEvent012_isEvent3_disjoint en3 ev ⟨h, h2⟩
      simp only [project012, List.filter_cons, hNot0, Bool.false_eq_true, ↓reduceIte] at htc0 ⊢
      simp only [project3, List.filter_cons, h2, ↓reduceIte] at htc3 ⊢
      have hConf3 : Core3GhashConfinedAt (s.cores.get 3) s.shared :=
        core3GhashConfinedAt_of_eq3 h3.symm htc3.2.1
      obtain ⟨hEq3', hFr0, he', _, _, _⟩ :=
        stepSystem_event3_ghash_frame_congr h2 h3 fun _ _ => hConf3
      obtain ⟨ih0, ih3, iho0, iho3, ihe, ihd⟩ :=
        ih (stepSystem s ev).1 s012 (stepSystem s3 ev).1 hRest (hFr0.symm.trans h0)
          hEq3' (he'.trans he) (hFr0.2.2.2.2.2 ▸ hd) htc0 htc3.2.2.2
      refine ⟨ih0, ih3, fun c hc => ?_, ?_, ihe, ihd⟩
      · cases ev with
        | coreStep cid clk =>
          have hcid3 : cid = 3 := by simpa [isEvent3] using h2
          subst hcid3
          have hbf : ((3 : CoreId) == c) = false := beq_eq_false_iff_ne.mpr hc.symm
          have hEq := iho0 c hc
          dsimp only [project012] at hEq
          simpa [bioObsTrace, hbf] using hEq
        | host _ | quantumTick _ _ | pinChange _ | dmaReqSet _ =>
          exact iho0 c hc
      · cases ev with
        | coreStep cid clk =>
          have hcid3 : cid = 3 := by simpa [isEvent3] using h2
          subst hcid3
          have hObs := (stepCore_3_ghash_confined clk h3 hConf3).2.1
          dsimp only [project3] at iho3
          simp only [bioObsTrace, beq_self_eq_true, ↓reduceIte, hObs, iho3]
        | host _ | quantumTick _ _ | pinChange _ | dmaReqSet _ =>
          exact iho3
    · have hNot0 : isEvent012 en3 ev = false := by
        cases ev <;> simp_all [isEventNeutral, isEvent012]
      have hNot3 : isEvent3 ev = false := by
        cases ev <;> simp_all [isEventNeutral, isEvent3]
      simp only [project012, List.filter_cons, hNot0, Bool.false_eq_true, ↓reduceIte] at htc0 ⊢
      simp only [project3, List.filter_cons, hNot3, Bool.false_eq_true, ↓reduceIte] at htc3 ⊢
      have hView : BioCryptoViewEq s (stepSystem s ev).1 := by
        cases ev with
        | pinChange p => exact stepSystem_pinChange_viewEq s p
        | quantumTick m clks =>
          exact stepSystem_quantumTick_viewEq s m clks fun cid hen => by
            by_cases hc3 : cid = 3
            · subst hc3
              have h3h := trace3Confined_head htc3
              exact noQuantumAccess_of_eq3 h3.symm h3h.1 (h3.2.1 ▸ hen) (h3h.2 (h3.2.1 ▸ hen))
            · have h0h := trace012Confined_head htc0 cid hc3
              exact noQuantumAccess_of_eq012 hc3 h0.symm (h0.2.2.2.2.2 ▸ hd) h0h.1
                (h0.2.1 cid hc3 ▸ hen) (h0h.2 (h0.2.1 cid hc3 ▸ hen))
        | _ => simp [isEventNeutral] at hN
      have hFr0 := stateEq012_of_viewEq hView
      have hFr3 := stateEq3_of_viewEq hView
      obtain ⟨ih0, ih3, iho0, iho3, ihe, ihd⟩ :=
        ih (stepSystem s ev).1 s012 s3 hRest (hFr0.symm.trans h0) (hFr3.symm.trans h3)
          (hFr3.2.1.symm.trans he) (hFr0.2.2.2.2.2 ▸ hd) htc0 htc3
      cases ev with
      | pinChange _ | quantumTick _ _ =>
        exact ⟨ih0, ih3, iho0, iho3, ihe, ihd⟩
      | _ => simp [isEventNeutral] at hN

/-- Exact 4-core `corePcTrace` noninterference under arbitrary interleaved `3+1` traces for
runtime-certified `Trace012Confined` × `Trace3Confined` pairs. -/
theorem baoweb_ghash_3plus1_corePcTrace_eq {en3 : Bool} (sA sB : BioSystem)
    (evs : List BioEvent)
    (henA : sA.coreEnabled.get 3 = en3) (henB : sB.coreEnabled.get 3 = en3)
    (hdA : FifoEventsDisjointFrom3 sA.shared.fifoEvents)
    (hdB : FifoEventsDisjointFrom3 sB.shared.fifoEvents)
    (hevs : ∀ ev ∈ evs, IsEvent3Plus1 en3 ev)
    (hA0 : Trace012Confined en3 sA (project012 en3 evs))
    (hA3 : Trace3Confined sA (project3 evs))
    (hB0 : Trace012Confined en3 sB (project012 en3 evs))
    (hB3 : Trace3Confined sB (project3 evs))
    (hPc012 : ∀ c : CoreId, c ≠ 3 →
      corePcTrace c sA (project012 en3 evs) = corePcTrace c sB (project012 en3 evs))
    (hPc3 : corePcTrace 3 sA (project3 evs) = corePcTrace 3 sB (project3 evs)) :
    ∀ c : CoreId, corePcTrace c sA evs = corePcTrace c sB evs := by
  suffices hGen : ∀ (es : List BioEvent) (a b a0 b0 a3 b3 : BioSystem),
      (∀ ev ∈ es, IsEvent3Plus1 en3 ev) →
      StateEq012 a a0 → StateEq012 b b0 → StateEq3 a a3 → StateEq3 b b3 →
      a.coreEnabled.get 3 = en3 → b.coreEnabled.get 3 = en3 →
      FifoEventsDisjointFrom3 a.shared.fifoEvents → FifoEventsDisjointFrom3 b.shared.fifoEvents →
      Trace012Confined en3 a0 (project012 en3 es) → Trace3Confined a3 (project3 es) →
      Trace012Confined en3 b0 (project012 en3 es) → Trace3Confined b3 (project3 es) →
      (∀ c : CoreId, c ≠ 3 →
        corePcTrace c a0 (project012 en3 es) = corePcTrace c b0 (project012 en3 es)) →
      corePcTrace 3 a3 (project3 es) = corePcTrace 3 b3 (project3 es) →
      ∀ c : CoreId, corePcTrace c a es = corePcTrace c b es from
    hGen evs sA sB sA sB sA sB hevs (.refl _) (.refl _) (.refl _) (.refl _)
      henA henB hdA hdB hA0 hA3 hB0 hB3 hPc012 hPc3
  intro es
  induction es with
  | nil =>
    intro a b a0 b0 a3 b3 _ ha0 hb0 ha3 hb3 _ _ _ _ _ _ _ _ hp0 hp3 c
    by_cases hc : c = 3
    · subst hc
      have hpc : (a3.cores.get 3).pc = (b3.cores.get 3).pc := by
        simpa [corePcTrace, project3] using hp3
      simp [corePcTrace, ha3.1, hb3.1, hpc]
    · have hpc : (a0.cores.get c).pc = (b0.cores.get c).pc := by
        simpa [corePcTrace, project012] using hp0 c hc
      simp [corePcTrace, ha0.1 c hc, hb0.1 c hc, hpc]
  | cons ev rest ih =>
    intro a b a0 b0 a3 b3 hes ha0 hb0 ha3 hb3 hea heb hda hdb hta0 hta3 htb0 htb3 hp0 hp3 c
    have hEv := hes ev (List.mem_cons_self ..)
    have hRest := fun e h => hes e (List.mem_cons_of_mem _ h)
    have hHeadPc : (a.cores.get c).pc = (b.cores.get c).pc := by
      have hHead : ∀ o s es, (corePcTrace o s es).head? = some (s.cores.get o).pc := fun o s es =>
        by cases es <;> rfl
      by_cases hc : c = 3
      · subst hc
        have hp : (a3.cores.get 3).pc = (b3.cores.get 3).pc := by
          have := congrArg List.head? hp3
          rw [hHead, hHead] at this
          exact Option.some.inj this
        rw [ha3.1, hb3.1, hp]
      · have hp : (a0.cores.get c).pc = (b0.cores.get c).pc := by
          have := congrArg List.head? (hp0 c hc)
          rw [hHead, hHead] at this
          exact Option.some.inj this
        rw [ha0.1 c hc, hb0.1 c hc, hp]
    simp only [corePcTrace, hHeadPc, List.cons.injEq, true_and]
    rcases hEv with h1 | h2 | hN
    · have hNot3 : isEvent3 ev = false :=
        Bool.eq_false_iff.mpr fun h => isEvent012_isEvent3_disjoint en3 ev ⟨h1, h⟩
      simp only [project012, List.filter_cons, h1, ↓reduceIte] at hta0 htb0
      simp only [project3, List.filter_cons, hNot3, Bool.false_eq_true, ↓reduceIte] at hta3 htb3
      obtain ⟨ha0', haFr3, hea', hda', _, _, _⟩ :=
        stepSystem_event012_frame_congr h1 ha0 hea hda fun cid clk hEq => by
          have hc3 : cid ≠ 3 := by
            subst hEq
            simpa [isEvent012] using h1
          exact core012ConfinedAt_of_eq012 hc3 ha0.symm (ha0.2.2.2.2.2 ▸ hda) (hta0.2.1 cid hc3).1
      obtain ⟨hb0', hbFr3, heb', hdb', _, _, _⟩ :=
        stepSystem_event012_frame_congr h1 hb0 heb hdb fun cid clk hEq => by
          have hc3 : cid ≠ 3 := by
            subst hEq
            simpa [isEvent012] using h1
          exact core012ConfinedAt_of_eq012 hc3 hb0.symm (hb0.2.2.2.2.2 ▸ hdb) (htb0.2.1 cid hc3).1
      exact ih (stepSystem a ev).1 (stepSystem b ev).1 (stepSystem a0 ev).1 (stepSystem b0 ev).1
        a3 b3 hRest ha0' hb0' (haFr3.symm.trans ha3) (hbFr3.symm.trans hb3)
        hea' heb' hda' hdb' hta0.2.2 hta3 htb0.2.2 htb3
        (fun o ho => by
          have h := hp0 o ho
          simp only [project012, List.filter_cons, h1, ↓reduceIte, corePcTrace,
            List.cons.injEq] at h
          exact h.2)
        (by simpa [project3, List.filter_cons, hNot3] using hp3) c
    · have hNot0 : isEvent012 en3 ev = false :=
        Bool.eq_false_iff.mpr fun h => isEvent012_isEvent3_disjoint en3 ev ⟨h, h2⟩
      simp only [project012, List.filter_cons, hNot0, Bool.false_eq_true, ↓reduceIte] at hta0 htb0
      simp only [project3, List.filter_cons, h2, ↓reduceIte] at hta3 htb3
      obtain ⟨ha3', haFr0, hea', _, _, _⟩ :=
        stepSystem_event3_ghash_frame_congr h2 ha3 fun _ _ =>
          core3GhashConfinedAt_of_eq3 ha3.symm hta3.2.1
      obtain ⟨hb3', hbFr0, heb', _, _, _⟩ :=
        stepSystem_event3_ghash_frame_congr h2 hb3 fun _ _ =>
          core3GhashConfinedAt_of_eq3 hb3.symm htb3.2.1
      exact ih (stepSystem a ev).1 (stepSystem b ev).1 a0 b0 (stepSystem a3 ev).1
        (stepSystem b3 ev).1 hRest (haFr0.symm.trans ha0) (hbFr0.symm.trans hb0) ha3' hb3'
        (hea'.trans hea) (heb'.trans heb) (haFr0.2.2.2.2.2 ▸ hda) (hbFr0.2.2.2.2.2 ▸ hdb)
        hta0 hta3.2.2.2 htb0 htb3.2.2.2
        (fun o ho => by simpa [project012, List.filter_cons, hNot0] using hp0 o ho)
        (by
          have h := hp3
          simp only [project3, List.filter_cons, h2, ↓reduceIte, corePcTrace, List.cons.injEq] at h
          exact h.2) c
    · have hNot0 : isEvent012 en3 ev = false := by
        cases ev <;> simp_all [isEventNeutral, isEvent012]
      have hNot3 : isEvent3 ev = false := by
        cases ev <;> simp_all [isEventNeutral, isEvent3]
      simp only [project012, List.filter_cons, hNot0, Bool.false_eq_true, ↓reduceIte] at hta0 htb0
      simp only [project3, List.filter_cons, hNot3, Bool.false_eq_true, ↓reduceIte] at hta3 htb3
      have hView : ∀ (x x0 x3 : BioSystem),
          StateEq012 x x0 → StateEq3 x x3 → FifoEventsDisjointFrom3 x.shared.fifoEvents →
          Trace012Confined en3 x0 (project012 en3 rest) → Trace3Confined x3 (project3 rest) →
          BioCryptoViewEq x (stepSystem x ev).1 := fun x x0 x3 hx0 hx3 hdx htx0 htx3 => by
        cases ev with
        | pinChange p => exact stepSystem_pinChange_viewEq x p
        | quantumTick m clks =>
          exact stepSystem_quantumTick_viewEq x m clks fun cid hen => by
            by_cases hc3 : cid = 3
            · subst hc3
              have h3h := trace3Confined_head htx3
              exact noQuantumAccess_of_eq3 hx3.symm h3h.1 (hx3.2.1 ▸ hen) (h3h.2 (hx3.2.1 ▸ hen))
            · have h0h := trace012Confined_head htx0 cid hc3
              exact noQuantumAccess_of_eq012 hc3 hx0.symm (hx0.2.2.2.2.2 ▸ hdx) h0h.1
                (hx0.2.1 cid hc3 ▸ hen) (h0h.2 (hx0.2.1 cid hc3 ▸ hen))
        | _ => simp [isEventNeutral] at hN
      have haV := hView a a0 a3 ha0 ha3 hda hta0 hta3
      have hbV := hView b b0 b3 hb0 hb3 hdb htb0 htb3
      have haFr0 := stateEq012_of_viewEq haV
      have haFr3 := stateEq3_of_viewEq haV
      have hbFr0 := stateEq012_of_viewEq hbV
      have hbFr3 := stateEq3_of_viewEq hbV
      exact ih (stepSystem a ev).1 (stepSystem b ev).1 a0 b0 a3 b3 hRest
        (haFr0.symm.trans ha0) (hbFr0.symm.trans hb0) (haFr3.symm.trans ha3) (hbFr3.symm.trans hb3)
        (haFr3.2.1.symm.trans hea) (hbFr3.2.1.symm.trans heb)
        (haFr0.2.2.2.2.2 ▸ hda) (hbFr0.2.2.2.2.2 ▸ hdb) hta0 hta3 htb0 htb3
        (fun o ho => by simpa [project012, List.filter_cons, hNot0] using hp0 o ho)
        (by simpa [project3, List.filter_cons, hNot3] using hp3) c

/-- **Universal-Schedule 4-Core `(pc, memAddr?, status)` + `corePcTrace` CT Composition
(`baoweb_ghash_3plus1_universal_ct`):**
Composes isolated Cluster `012` CT and isolated Cluster `3` CT into universal-schedule 4-core
`bioObsTrace`, `baoExtObsTrace`, and `corePcTrace` noninterference under ANY interleaved `3+1`
schedule `evs`, paired with `ImemRam.qImemRam_obs_irrelevant` for private 4 KiB SRAM. -/
theorem baoweb_ghash_3plus1_universal_ct {en3 : Bool} (sA sB : BioSystem)
    (evs : List BioEvent)
    (henA : sA.coreEnabled.get 3 = en3) (henB : sB.coreEnabled.get 3 = en3)
    (hdA : FifoEventsDisjointFrom3 sA.shared.fifoEvents)
    (hdB : FifoEventsDisjointFrom3 sB.shared.fifoEvents)
    (hevs : ∀ ev ∈ evs, IsEvent3Plus1 en3 ev)
    (hA0 : Trace012Confined en3 sA (project012 en3 evs))
    (hA3 : Trace3Confined sA (project3 evs))
    (hB0 : Trace012Confined en3 sB (project012 en3 evs))
    (hB3 : Trace3Confined sB (project3 evs))
    (hObs012 : ∀ c : CoreId, c ≠ 3 →
      bioObsTrace c sA (project012 en3 evs) = bioObsTrace c sB (project012 en3 evs))
    (hObs3 : bioObsTrace 3 sA (project3 evs) = bioObsTrace 3 sB (project3 evs))
    (hPc012 : ∀ c : CoreId, c ≠ 3 →
      corePcTrace c sA (project012 en3 evs) = corePcTrace c sB (project012 en3 evs))
    (hPc3 : corePcTrace 3 sA (project3 evs) = corePcTrace 3 sB (project3 evs)) :
    (∀ st₁ st₂ : ImemRamState, ∀ inp : ImemRamIn,
      (qImemRam.stepFn st₁.toQ inp.toQ).2 = (qImemRam.stepFn st₂.toQ inp.toQ).2) ∧
    (∀ c : CoreId, bioObsTrace c sA evs = bioObsTrace c sB evs) ∧
    (∀ c : CoreId, baoExtObsTrace c sA evs = baoExtObsTrace c sB evs) ∧
    (∀ c : CoreId, corePcTrace c sA evs = corePcTrace c sB evs) := by
  have hPA := baoweb_ghash_3plus1_trace_projection sA evs henA hdA hevs hA0 hA3
  have hPB := baoweb_ghash_3plus1_trace_projection sB evs henB hdB hevs hB0 hB3
  have hObs : ∀ c : CoreId, bioObsTrace c sA evs = bioObsTrace c sB evs := fun c => by
    by_cases hc : c = 3
    · subst hc
      rw [hPA.2.2.2.1, hPB.2.2.2.1, hObs3]
    · rw [hPA.2.2.1 c hc, hPB.2.2.1 c hc, hObs012 c hc]
  exact ⟨fun st₁ st₂ inp => qImemRam_obs_irrelevant st₁ st₂ inp,
    hObs, fun c => baoExtObsTrace_eq_of_bioObsTrace_eq (hObs c),
    baoweb_ghash_3plus1_corePcTrace_eq sA sB evs henA henB hdA hdB hevs hA0 hA3 hB0 hB3
      hPc012 hPc3⟩

/-- **Global `3+1` Hardware Contention Freedom (`baoweb_ghash_3plus1_hw_contention_free`):**
Any state predicate `P` enforcing `Core012ConfinedAt` on Cores `0..2`, `Core3ConfinedAt` on
Core `3`, Cluster-`012` `x28`/`x29` exclusion, and Cluster-`012` FIFO `0..2` single-writer/reader
exclusion is globally `PriorityDemuxRaceFree` AND `FifoSingleWriterReaderFree` across ALL 4 cores
and ALL 4 FIFOs (`ERRATA.md` E9/E10). -/
theorem baoweb_ghash_3plus1_hw_contention_free (P : BioSystem → Prop)
    (hConf012 : ∀ s, P s → ∀ c : CoreId, c ≠ 3 → Core012ConfinedAt c (s.cores.get c) s.shared)
    (hConf3 : ∀ s, P s → Core3ConfinedAt (s.cores.get 3) s.shared)
    (hDemux012 : ∀ s, P s →
      (∀ c₁ c₂, c₁ ≠ 3 → c₂ ≠ 3 → CoreWritesEvSet c₁ s → CoreWritesEvSet c₂ s → c₁ = c₂) ∧
      (∀ c₁ c₂, c₁ ≠ 3 → c₂ ≠ 3 → CoreWritesEvClr c₁ s → CoreWritesEvClr c₂ s → c₁ = c₂))
    (hFifo012 : ∀ s, P s → ∀ f : FifoId, f ≠ 3 →
      (∀ c₁ c₂, c₁ ≠ 3 → c₂ ≠ 3 → CoreWritesFifo c₁ f s → CoreWritesFifo c₂ f s → c₁ = c₂) ∧
      (∀ c₁ c₂, c₁ ≠ 3 → c₂ ≠ 3 → CoreReadsFifo c₁ f s → CoreReadsFifo c₂ f s → c₁ = c₂)) :
    PriorityDemuxRaceFree P CoreWritesEvSet CoreWritesEvClr ∧
    FifoSingleWriterReaderFree P := by
  have h3NoEvSet : ∀ {s}, Core3ConfinedAt (s.cores.get 3) s.shared → ¬ CoreWritesEvSet 3 s := by
    intro s hc ⟨_, ht, hw⟩
    unfold Core3ConfinedAt at hc
    simp only [ht, Bool.false_eq_true, ↓reduceIte] at hc
    cases hpw : (s.cores.get 3).pendingWb with
    | some wb =>
      simp only [hpw] at hc hw
      exact hc.2.2.2.2.2.2.2.2.1 hw
    | none =>
      simp only [hpw] at hc hw
      cases hdec : bioDecode (bioFetchHalf 3 s.shared ((s.cores.get 3).pc &&& ~~~1#32))
          (bioFetchWord32 3 s.shared ((s.cores.get 3).pc &&& ~~~1#32)) with
      | none => simp only [hdec] at hw
      | some d =>
        simp only [hdec] at hc hw
        exact (hc.2.2.2 .x28 hw).2.2.2.2.2.2.2.2.1 rfl
  have h3NoEvClr : ∀ {s}, Core3ConfinedAt (s.cores.get 3) s.shared → ¬ CoreWritesEvClr 3 s := by
    intro s hc ⟨_, ht, hw⟩
    unfold Core3ConfinedAt at hc
    simp only [ht, Bool.false_eq_true, ↓reduceIte] at hc
    cases hpw : (s.cores.get 3).pendingWb with
    | some wb =>
      simp only [hpw] at hc hw
      exact hc.2.2.2.2.2.2.2.2.2 hw
    | none =>
      simp only [hpw] at hc hw
      cases hdec : bioDecode (bioFetchHalf 3 s.shared ((s.cores.get 3).pc &&& ~~~1#32))
          (bioFetchWord32 3 s.shared ((s.cores.get 3).pc &&& ~~~1#32)) with
      | none => simp only [hdec] at hw
      | some d =>
        simp only [hdec] at hc hw
        exact (hc.2.2.2 .x29 hw).2.2.2.2.2.2.2.2.2 rfl
  have h012NoWF3 : ∀ {c s}, Core012ConfinedAt c (s.cores.get c) s.shared →
      ¬ CoreWritesFifo c 3 s := by
    intro c s hc ⟨_, ht, hw⟩
    unfold Core012ConfinedAt at hc
    simp only [ht, Bool.false_eq_true, ↓reduceIte] at hc
    have hBad : ∀ rd : Kraken.RISCV.Reg, rd ≠ .x19 → regToFifo? rd ≠ some 3 := fun rd h19 heq => by
      cases rd with
      | x19 => exact h19 rfl
      | _ => simp [regToFifo?] at heq
    cases hpw : (s.cores.get c).pendingWb with
    | some wb =>
      simp only [hpw] at hc hw
      exact hBad wb.rd hc.1 hw
    | none =>
      simp only [hpw] at hc hw
      cases hdec : bioDecode (bioFetchHalf c s.shared ((s.cores.get c).pc &&& ~~~1#32))
          (bioFetchWord32 c s.shared ((s.cores.get c).pc &&& ~~~1#32)) with
      | none => simp only [hdec] at hw
      | some d =>
        simp only [hdec] at hc hw
        cases hrd : d.rd with
        | none => simp only [hrd] at hw
        | some rd =>
          simp only [hrd] at hw
          exact hBad rd (hc.2.2.2.2.2.2.2.1 rd hrd).1 hw
  have h012NoRF3 : ∀ {c s}, Core012ConfinedAt c (s.cores.get c) s.shared →
      ¬ CoreReadsFifo c 3 s := by
    intro c s hc ⟨_, ht, hpw, hr⟩
    unfold Core012ConfinedAt at hc
    simp only [ht, Bool.false_eq_true, ↓reduceIte, hpw] at hc
    cases hdec : bioDecode (bioFetchHalf c s.shared ((s.cores.get c).pc &&& ~~~1#32))
        (bioFetchWord32 c s.shared ((s.cores.get c).pc &&& ~~~1#32)) with
    | none => simp only [hdec] at hr
    | some d =>
      simp only [hdec] at hc hr
      change (bioFifoRdMask d).getLsbD 3 = true at hr
      rw [hc.2.2.1] at hr
      exact Bool.false_ne_true hr
  have h3NoWF012 : ∀ {f : FifoId} {s}, f ≠ 3 → Core3ConfinedAt (s.cores.get 3) s.shared →
      ¬ CoreWritesFifo 3 f s := by
    intro f s hf hc ⟨_, ht, hw⟩
    unfold Core3ConfinedAt at hc
    simp only [ht, Bool.false_eq_true, ↓reduceIte] at hc
    have hBad : ∀ rd : Kraken.RISCV.Reg,
        rd ≠ .x16 → rd ≠ .x17 → rd ≠ .x18 → regToFifo? rd ≠ some f := fun rd h16 h17 h18 heq => by
      cases rd with
      | x16 => exact h16 rfl
      | x17 => exact h17 rfl
      | x18 => exact h18 rfl
      | x19 =>
        have : (3 : FifoId) = f := by simpa [regToFifo?] using heq
        exact hf this.symm
      | _ => simp [regToFifo?] at heq
    cases hpw : (s.cores.get 3).pendingWb with
    | some wb =>
      simp only [hpw] at hc hw
      exact hBad wb.rd hc.1 hc.2.1 hc.2.2.1 hw
    | none =>
      simp only [hpw] at hc hw
      cases hdec : bioDecode (bioFetchHalf 3 s.shared ((s.cores.get 3).pc &&& ~~~1#32))
          (bioFetchWord32 3 s.shared ((s.cores.get 3).pc &&& ~~~1#32)) with
      | none => simp only [hdec] at hw
      | some d =>
        simp only [hdec] at hc hw
        cases hrd : d.rd with
        | none => simp only [hrd] at hw
        | some rd =>
          simp only [hrd] at hw
          have hok := hc.2.2.2 rd hrd
          exact hBad rd hok.1 hok.2.1 hok.2.2.1 hw
  have h3NoRF012 : ∀ {f : FifoId} {s}, f ≠ 3 → Core3ConfinedAt (s.cores.get 3) s.shared →
      ¬ CoreReadsFifo 3 f s := by
    intro f s hf hc ⟨_, ht, hpw, hr⟩
    unfold Core3ConfinedAt at hc
    simp only [ht, Bool.false_eq_true, ↓reduceIte, hpw] at hc
    cases hdec : bioDecode (bioFetchHalf 3 s.shared ((s.cores.get 3).pc &&& ~~~1#32))
        (bioFetchWord32 3 s.shared ((s.cores.get 3).pc &&& ~~~1#32)) with
    | none => simp only [hdec] at hr
    | some d =>
      simp only [hdec] at hc hr
      have hlt : f.val < 3 := by
        have h1 := f.isLt
        have h2 : f.val ≠ 3 := Fin.val_ne_of_ne hf
        omega
      have hg := congrArg (fun x => x.getLsbD f.val) hc.1
      have h7 : (0b0111#4 : BitVec 4).getLsbD f.val = true := by
        match f.val, hlt with | 0, _ | 1, _ | 2, _ => rfl
      have h0 : (bioFifoRdMask d).getLsbD f.val = false := by
        have h7e : (7#4 : BitVec 4)[f.val] = true := by
          simpa [BitVec.getLsbD_eq_getElem, f.isLt] using h7
        have hge : (bioFifoRdMask d)[f.val] = false := by
          simpa [BitVec.getLsbD_eq_getElem, f.isLt, h7e] using hg
        simpa [BitVec.getLsbD_eq_getElem, f.isLt] using hge
      change (bioFifoRdMask d).getLsbD f.val = true at hr
      rw [h0] at hr
      exact Bool.false_ne_true hr
  refine ⟨fun s hp => ⟨fun c₁ c₂ hw1 hw2 => ?_, fun c₁ c₂ hw1 hw2 => ?_⟩,
    fun s hp fid => ⟨fun c₁ c₂ hw1 hw2 => ?_, fun c₁ c₂ hr1 hr2 => ?_⟩⟩
  · by_cases h1 : c₁ = 3
    · subst h1; exact absurd hw1 (h3NoEvSet (hConf3 s hp))
    · by_cases h2 : c₂ = 3
      · subst h2; exact absurd hw2 (h3NoEvSet (hConf3 s hp))
      · exact (hDemux012 s hp).1 c₁ c₂ h1 h2 hw1 hw2
  · by_cases h1 : c₁ = 3
    · subst h1; exact absurd hw1 (h3NoEvClr (hConf3 s hp))
    · by_cases h2 : c₂ = 3
      · subst h2; exact absurd hw2 (h3NoEvClr (hConf3 s hp))
      · exact (hDemux012 s hp).2 c₁ c₂ h1 h2 hw1 hw2
  · by_cases hf3 : fid = 3
    · subst hf3
      by_cases h1 : c₁ = 3
      · by_cases h2 : c₂ = 3
        · exact h1.trans h2.symm
        · exact absurd hw2 (h012NoWF3 (hConf012 s hp c₂ h2))
      · exact absurd hw1 (h012NoWF3 (hConf012 s hp c₁ h1))
    · by_cases h1 : c₁ = 3
      · subst h1; exact absurd hw1 (h3NoWF012 hf3 (hConf3 s hp))
      · by_cases h2 : c₂ = 3
        · subst h2; exact absurd hw2 (h3NoWF012 hf3 (hConf3 s hp))
        · exact (hFifo012 s hp fid hf3).1 c₁ c₂ h1 h2 hw1 hw2
  · by_cases hf3 : fid = 3
    · subst hf3
      by_cases h1 : c₁ = 3
      · by_cases h2 : c₂ = 3
        · exact h1.trans h2.symm
        · exact absurd hr2 (h012NoRF3 (hConf012 s hp c₂ h2))
      · exact absurd hr1 (h012NoRF3 (hConf012 s hp c₁ h1))
    · by_cases h1 : c₁ = 3
      · subst h1; exact absurd hr1 (h3NoRF012 hf3 (hConf3 s hp))
      · by_cases h2 : c₂ = 3
        · subst h2; exact absurd hr2 (h3NoRF012 hf3 (hConf3 s hp))
        · exact (hFifo012 s hp fid hf3).2 c₁ c₂ h1 h2 hr1 hr2

/-- **Joint `3+1` `CoreFair` Scheduler-Fair Liveness (`baoweb_ghash_3plus1_coreFair_liveness`):**
Under ANY infinite certified `3+1` schedule `sched` satisfying `AllCoresFair sched` (pure
per-core scheduler fairness, ZERO deadlock-freedom assumption), built directly on landed
`StaticThreePlusOne.coreFair_leadsTo_of_kahn_progress`, BOTH Cluster `012` (`BaoWeb2k1p`) AND
Cluster `3` (`Ghash`) reach a joint completion state `Done012 (tr i) ∧ Done3 (tr i)`! -/
theorem baoweb_ghash_3plus1_coreFair_liveness {en3 : Bool}
    (Inv012 Inv3 : BioSystem → Prop)
    (live012 : ClusterLivenessSpec012 en3 Inv012)
    (live3 : ClusterLivenessSpec3 Inv3)
    (sys0 : BioSystem) (sched : Nat → BioEvent)
    (hSched : ∀ i, IsEvent3Plus1 en3 (sched i))
    (hInv : ∀ i,
      let s := schedTrace sys0 sched i
      Inv012 s ∧ Inv3 s ∧
      s.coreEnabled.get 3 = en3 ∧
      FifoEventsDisjointFrom3 s.shared.fifoEvents ∧
      (∀ c : CoreId, c ≠ 3 →
        Core012ConfinedAt c (s.cores.get c) s.shared ∧
        (s.coreEnabled.get c = true → NoQuantumAccess c (s.cores.get c) s.shared)) ∧
      Core3ConfinedAt (s.cores.get 3) s.shared ∧
      (s.coreEnabled.get 3 = true → NoQuantumAccess 3 (s.cores.get 3) s.shared))
    (hFair : AllCoresFair sched) :
    let tr := schedTrace sys0 sched
    BioLeadsTo (fun _ => True) (fun i => live012.Done (tr i)) ∧
    BioLeadsTo (fun _ => True) (fun i => live3.Done (tr i)) ∧
    BioLeadsTo (fun _ => True) (fun i => live012.Done (tr i) ∧ live3.Done (tr i)) := by
  let tr := schedTrace sys0 sched
  have hFrame : ∀ i,
      (isEvent012 en3 (sched i) = true → StateEq3 (tr i) (tr (i + 1))) ∧
      (isEvent3 (sched i) = true → StateEq012 (tr i) (tr (i + 1))) ∧
      (isEventNeutral (sched i) = true →
        StateEq012 (tr i) (tr (i + 1)) ∧ StateEq3 (tr i) (tr (i + 1))) := fun i => by
    obtain ⟨_, _, he, hd, hc0, hc3, hq3⟩ := hInv i
    refine ⟨fun h1 => ?_, fun h2 => ?_, fun hN => ?_⟩
    · exact (stepSystem_event012_frame_congr h1 (.refl _) he hd fun cid clk hEq => by
        rw [hEq] at h1
        have hne : cid ≠ 3 := by simpa [isEvent012] using h1
        exact (hc0 cid hne).1).2.1
    · exact (stepSystem_event3_frame_congr h2 (.refl _) fun _ _ => hc3).2.1
    · have hView : BioCryptoViewEq (tr i) (tr (i + 1)) := by
        show BioCryptoViewEq (tr i) (stepSystem (tr i) (sched i)).1
        cases hEq : sched i with
        | pinChange p => exact stepSystem_pinChange_viewEq (tr i) p
        | quantumTick m clks =>
          exact stepSystem_quantumTick_viewEq (tr i) m clks fun cid hen => by
            by_cases h3 : cid = 3
            · subst h3; exact hq3 hen
            · exact (hc0 cid h3).2 hen
        | _ => rw [hEq] at hN; simp [isEventNeutral] at hN
      exact ⟨stateEq012_of_viewEq hView, stateEq3_of_viewEq hView⟩
  have hNoninc0 : ∀ i, live012.rank (tr (i + 1)) ≤ live012.rank (tr i) := fun i => by
    rcases hSched i with h1 | h2 | hN
    · exact live012.rank_noninc (tr i) (sched i) (hInv i).1 h1
    · rw [← live012.rank_eq012 _ _ ((hFrame i).2.1 h2)]
      exact Nat.le_refl _
    · rw [← live012.rank_eq012 _ _ ((hFrame i).2.2 hN).1]
      exact Nat.le_refl _
  have hNoninc3 : ∀ i, live3.rank (tr (i + 1)) ≤ live3.rank (tr i) := fun i => by
    rcases hSched i with h1 | h2 | hN
    · rw [← live3.rank_eq3 _ _ ((hFrame i).1 h1)]
      exact Nat.le_refl _
    · exact live3.rank_noninc (tr i) (sched i) (hInv i).2.1 h2
    · rw [← live3.rank_eq3 _ _ ((hFrame i).2.2 hN).2]
      exact Nat.le_refl _
  have hL0 : BioLeadsTo (fun _ => True) (fun i => live012.rank (tr i) = 0) :=
    coreFair_leadsTo_of_kahn_progress sched (fun i => live012.rank (tr i))
      (fun c i => c ≠ 3 ∧ live012.ReadyCore c (tr i)) hFair hNoninc0
      (fun i hp => live012.exists_ready (tr i) (hInv i).1 hp)
      (fun c i ⟨hc, hR⟩ heq => ⟨hc, by
        rcases hSched i with h1 | h2 | hN
        · exact live012.ready_persist c (tr i) (sched i) (hInv i).1 hR h1 heq
        · exact live012.ready_eq012 c _ _ ((hFrame i).2.1 h2) hR
        · exact live012.ready_eq012 c _ _ ((hFrame i).2.2 hN).1 hR⟩)
      (fun c i clk ⟨_, hR⟩ hsk => by
        show live012.rank (stepSystem (tr i) (sched i)).1 < live012.rank (tr i)
        rw [hsk]
        exact live012.ready_dec c (tr i) clk (hInv i).1 hR)
  have hL3 : BioLeadsTo (fun _ => True) (fun i => live3.rank (tr i) = 0) :=
    coreFair_leadsTo_of_kahn_progress sched (fun i => live3.rank (tr i))
      (fun c i => c = 3 ∧ 0 < live3.rank (tr i)) hFair hNoninc3
      (fun i hp => ⟨3, rfl, hp⟩)
      (fun c i ⟨hc, hp⟩ heq => ⟨hc, heq ▸ hp⟩)
      (fun c i clk ⟨hc, hp⟩ hsk => by
        subst hc
        show live3.rank (stepSystem (tr i) (sched i)).1 < live3.rank (tr i)
        rw [hsk]
        exact live3.step_dec (tr i) clk (hInv i).2.1 hp)
  have hZeroStay0 : ∀ i j, i ≤ j → live012.rank (tr i) = 0 → live012.rank (tr j) = 0 := by
    intro i j hij hz
    induction hij with
    | refl => exact hz
    | step _ ih => exact Nat.eq_zero_of_le_zero (ih ▸ hNoninc0 _)
  refine ⟨hL0.mono (fun _ h => h) (fun i hz => live012.done_of_zero _ (hInv i).1 hz),
    hL3.mono (fun _ h => h) (fun i hz => live3.done_of_zero _ (hInv i).2.1 hz), fun i _ => ?_⟩
  obtain ⟨j, hij, hj0⟩ := hL0 i trivial
  obtain ⟨k, hjk, hk3⟩ := hL3 j trivial
  exact ⟨k, Nat.le_trans hij hjk,
    live012.done_of_zero _ (hInv k).1 (hZeroStay0 j k hjk hj0),
    live3.done_of_zero _ (hInv k).2.1 hk3⟩

/-- Single-step certified `3+1` transition relation on `BioSystem` (for `Concurrency.Safely`). -/
def CertifiedStep3Plus1 (s s' : BioSystem) : Prop :=
  ∃ ev, IsCertifiedBaoWebGhashEvent ev ∧ s' = (stepSystem s ev).1

/-- Coinductive `Concurrency.Safely` lift for any `CertifiedStep3Plus1`-closed invariant `Inv`. -/
theorem baoweb_ghash_3plus1_safely (Inv Post : BioSystem → Prop)
    (hStep : ∀ s ev, Inv s → IsCertifiedBaoWebGhashEvent ev → Inv (stepSystem s ev).1)
    (hPost : ∀ s, Inv s → Post s) (sys0 : BioSystem) (h0 : Inv sys0) :
    Safely (fun s R => ∀ s', CertifiedStep3Plus1 s s' → R s') Post sys0 ∧
    (∀ evs, (∀ ev ∈ evs, IsCertifiedBaoWebGhashEvent ev) → Post (runTrace sys0 evs)) := by
  refine ⟨⟨Inv, h0, fun s hs => Or.inl (hPost s hs)⟩, fun evs hevs => ?_⟩
  have hRun : ∀ es s, Inv s → (∀ ev ∈ es, IsCertifiedBaoWebGhashEvent ev) →
      Inv (runTrace s es) := by
    intro es
    induction es with
    | nil => intro s hs _; exact hs
    | cons ev rest ih =>
      intro s hs hce
      exact ih (stepSystem s ev).1 (hStep s ev hs (hce ev (List.mem_cons_self ..)))
        (fun e he => hce e (List.mem_cons_of_mem _ he))
  exact hPost _ (hRun evs sys0 h0 hevs)

/-! ## 2. Unconditional Core `3` `Ghash` `Trace3Confined` & `BioSystemSteps` Lifts -/

private theorem vec4_set_get_self {α : Type} (v : Vec4 α) (i : Fin 4) :
    v.set i (v.get i) = v := by
  rcases v with ⟨a, b, c, d⟩
  rcases i with ⟨n, hn⟩
  match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem vec4_set_set_same {α : Type} (v : Vec4 α) (i : Fin 4) (a b : α) :
    (v.set i a).set i b = v.set i b := by
  rcases v with ⟨x0, x1, x2, x3⟩
  rcases i with ⟨n, hn⟩
  match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem bioSystemSteps_core3_run (s : BioSystem) (clks : List (BitVec 30))
    (hen : s.coreEnabled.get 3 = true) :
    let (c₁, sh₁) := bioCoreSteps 3 (s.cores.get 3) s.shared (nonQuantumEnvs clks)
    let evs := clks.map fun clk => BioEvent.coreStep 3 clk
    BioSystemSteps evs s { s with cores := s.cores.set 3 c₁, shared := sh₁ } ∧
    runTrace s evs = { s with cores := s.cores.set 3 c₁, shared := sh₁ } ∧
    (∀ ev ∈ evs, isEvent3 ev = true ∧ IsCertifiedBaoWebGhashEvent ev) := by
  refine ⟨?_, ?_, fun ev hev => ?_⟩
  · induction clks generalizing s with
    | nil =>
      change BioSystemSteps [] s { s with cores := s.cores.set 3 (s.cores.get 3) }
      rw [vec4_set_get_self]
      exact BioSystemSteps.nil _
    | cons clk rest ih =>
      simp only [List.map_cons, nonQuantumEnvs, bioCoreSteps]
      let r := stepCore 3 (s.cores.get 3) s.shared { quantum := false, clkCount := clk }
      let s1 : BioSystem := { s with cores := s.cores.set 3 r.1, shared := r.2.1 }
      have hStep : (stepSystem s (.coreStep 3 clk)).1 = s1 := by
        simp [stepSystem, hen, s1, r]
      have hRest := ih s1 (by simpa [s1] using hen)
      simp only [s1, Vec4.get_set_same, vec4_set_set_same] at hRest
      exact BioSystemSteps.cons hStep hRest
  · induction clks generalizing s with
    | nil =>
      change s = { s with cores := s.cores.set 3 (s.cores.get 3) }
      rw [vec4_set_get_self]
    | cons clk rest ih =>
      let r := stepCore 3 (s.cores.get 3) s.shared { quantum := false, clkCount := clk }
      let s1 : BioSystem := { s with cores := s.cores.set 3 r.1, shared := r.2.1 }
      have hStep : (stepSystem s (.coreStep 3 clk)).1 = s1 := by
        simp [stepSystem, hen, s1, r]
      have hRest := ih s1 (by simpa [s1] using hen)
      simp only [s1, Vec4.get_set_same, vec4_set_set_same] at hRest
      change (List.foldl (fun s ev => (stepSystem s ev).1) s
        (.coreStep 3 clk :: rest.map fun clk => BioEvent.coreStep 3 clk)) = _
      rw [List.foldl_cons, hStep]
      exact hRest
  · rcases List.mem_map.mp hev with ⟨clk, _, rfl⟩
    exact ⟨rfl, trivial⟩

private def checkDecConfined3 (h : BitVec 16) (w : BitVec 32) : Bool :=
  match bioDecode h w with
  | none => true
  | some d =>
    (bioFifoRdMask d &&& 0b0111#4) == 0#4 &&
    (d.raddr1 != .x16 && d.raddr1 != .x17 && d.raddr1 != .x18 &&
     d.raddr1 != .x21 && d.raddr1 != .x30) &&
    (d.raddr2 != .x16 && d.raddr2 != .x17 && d.raddr2 != .x18 &&
     d.raddr2 != .x21 && d.raddr2 != .x30) &&
    (match d.rd with
     | none => true
     | some rd =>
       rd != .x16 && rd != .x17 && rd != .x18 &&
       rd != .x21 && rd != .x22 && rd != .x23 && rd != .x24 && rd != .x25 &&
       rd != .x28 && rd != .x29)

private theorem reg_ne_of_bne {a b : Kraken.RISCV.Reg} (h : (a != b) = true) : a ≠ b := by
  intro heq
  subst heq
  cases a <;> exact absurd h (by decide)

private theorem ghash_imem_len : (imemWordsOfImage ghash_shoup22_dma_c3).length = 177 :=
  ghashImemWords_length

private theorem ghash_boot_dec_ok :
    let ws := imemWordsOfImage ghash_shoup22_dma_c3
    let w0 := ws.getD 0 0#32
    let w1 := ws.getD 1 0#32
    let w2 := ws.getD 2 0#32
    let w3 := ws.getD 3 0#32
    let w4 := ws.getD 4 0#32
    checkDecConfined3 (w0.extractLsb' 0 16) w0 = true ∧
    checkDecConfined3 (w1.extractLsb' 0 16) w1 = true ∧
    w2 = 0xad010113#32 ∧
    checkDecConfined3 (w3.extractLsb' 0 16) w3 = true ∧
    checkDecConfined3 (w3.extractLsb' 16 16) (w4.extractLsb' 0 16 ++ w3.extractLsb' 16 16) = true ∧
    checkDecConfined3 (w4.extractLsb' 0 16) w4 = true ∧
    w4 = 0x500006b7#32 := by
  have hTake : ∃ rest, ghash_shoup22_dma_c3.textHalfwords =
      0x1137#16 :: 0x0000#16 :: 0x0113#16 :: 0x8001#16 :: 0x0113#16 :: 0xad01#16 ::
      0xd402#16 :: 0xd602#16 :: 0x06b7#16 :: 0x5000#16 :: rest :=
    ⟨ghash_shoup22_dma_c3.textHalfwords.drop 10, by
      have h10 : ghash_shoup22_dma_c3.textHalfwords.take 10 =
          [0x1137#16, 0x0000#16, 0x0113#16, 0x8001#16, 0x0113#16, 0xad01#16,
           0xd402#16, 0xd602#16, 0x06b7#16, 0x5000#16] := by decide
      simpa [h10] using (List.take_append_drop 10 ghash_shoup22_dma_c3.textHalfwords).symm⟩
  rcases hTake with ⟨rest, hTh⟩
  simp only [imemWordsOfImage, hTh, packHalfwordsToWords32, List.cons_append,
    List.getD_cons_zero, List.getD_cons_succ]
  decide

private theorem core3ConfinedAt_of_checkDec {c : BioCoreState} {sh : BioSharedState}
    (hnp : c.pendingWb = none)
    (hchk : checkDecConfined3 (bioFetchHalf 3 sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 3 sh (c.pc &&& ~~~1#32)) = true) :
    Core3ConfinedAt c sh := by
  unfold Core3ConfinedAt
  cases ht : c.trapped with
  | true => trivial
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, hnp]
    unfold checkDecConfined3 at hchk
    cases hdec : bioDecode (bioFetchHalf 3 sh (c.pc &&& ~~~1#32))
        (bioFetchWord32 3 sh (c.pc &&& ~~~1#32)) with
    | none => trivial
    | some d =>
      rw [hdec] at hchk
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      obtain ⟨⟨⟨hm, hr1⟩, hr2⟩, hrd⟩ := hchk
      refine ⟨hm,
        ⟨reg_ne_of_bne hr1.1.1.1.1, reg_ne_of_bne hr1.1.1.1.2, reg_ne_of_bne hr1.1.1.2,
         reg_ne_of_bne hr1.1.2, reg_ne_of_bne hr1.2⟩,
        ⟨reg_ne_of_bne hr2.1.1.1.1, reg_ne_of_bne hr2.1.1.1.2, reg_ne_of_bne hr2.1.1.2,
         reg_ne_of_bne hr2.1.2, reg_ne_of_bne hr2.2⟩,
        fun rd hEq => ?_⟩
      rw [hEq] at hrd
      simp only [Bool.and_eq_true] at hrd
      exact ⟨reg_ne_of_bne hrd.1.1.1.1.1.1.1.1.1, reg_ne_of_bne hrd.1.1.1.1.1.1.1.1.2,
        reg_ne_of_bne hrd.1.1.1.1.1.1.1.2, reg_ne_of_bne hrd.1.1.1.1.1.1.2,
        reg_ne_of_bne hrd.1.1.1.1.1.2, reg_ne_of_bne hrd.1.1.1.1.2,
        reg_ne_of_bne hrd.1.1.1.2, reg_ne_of_bne hrd.1.1.2,
        reg_ne_of_bne hrd.1.2, reg_ne_of_bne hrd.2⟩

private theorem bv32_split16 (w : BitVec 32) :
    w.extractLsb' 16 16 ++ w.extractLsb' 0 16 = w := by
  ext i hi
  simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
  by_cases h16 : i < 16
  · simp [h16, BitVec.getLsbD_eq_getElem, hi]
  · simp only [h16, ↓reduceDIte]
    have heq : 16 + (i - 16) = i := by omega
    simp [heq, BitVec.getLsbD_eq_getElem, hi]

private theorem ghash_boot_core3ConfinedAt {c : BioCoreState} {sh : BioSharedState}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (him : GhashImemOk sh.imems)
    (hpc : c.pc = 0x0#32 ∨ c.pc = 0x4#32 ∨ c.pc = 0x8#32 ∨
           c.pc = 0xc#32 ∨ c.pc = 0xe#32 ∨ c.pc = 0x10#32) :
    Core3GhashConfinedAt c sh := by
  have hw (k : Nat) (hk : k < 5) :
      (sh.imems.get 3).readWord (BitVec.ofNat 10 k) =
        (imemWordsOfImage ghash_shoup22_dma_c3).getD k 0#32 := by
    have hlen : k < (imemWordsOfImage ghash_shoup22_dma_c3).length := by
      rw [ghash_imem_len]; omega
    simpa [List.getD, hlen] using him k hlen
  have hok := ghash_boot_dec_ok
  rcases hpc with h | h | h | h | h | h
  · left
    apply core3ConfinedAt_of_checkDec hnp
    rw [h]
    have h0 : (0x0#32 &&& ~~~1#32 : BitVec 32) = 0x0#32 := by decide
    have hw0 := hw 0 (by decide)
    simpa [bioFetchHalf, bioFetchWord32, bioReadHalf, bioReadWord32, routeAddr, h0, hw0,
      bv32_split16] using hok.1
  · left
    apply core3ConfinedAt_of_checkDec hnp
    rw [h]
    have h4 : (0x4#32 &&& ~~~1#32 : BitVec 32) = 0x4#32 := by decide
    have hw1 := hw 1 (by decide)
    simpa [bioFetchHalf, bioFetchWord32, bioReadHalf, bioReadWord32, routeAddr, h4, hw1,
      bv32_split16] using hok.2.1
  · exact Or.inr ⟨hnt, hnp, h, (hw 2 (by decide)).trans hok.2.2.1⟩
  · left
    apply core3ConfinedAt_of_checkDec hnp
    rw [h]
    have hc : (0xc#32 &&& ~~~1#32 : BitVec 32) = 0xc#32 := by decide
    have hw3 := hw 3 (by decide)
    simpa [bioFetchHalf, bioFetchWord32, bioReadHalf, bioReadWord32, routeAddr, hc, hw3,
      bv32_split16] using hok.2.2.2.1
  · left
    apply core3ConfinedAt_of_checkDec hnp
    rw [h]
    have he : (0xe#32 &&& ~~~1#32 : BitVec 32) = 0xe#32 := by decide
    have hw3 := hw 3 (by decide)
    have hw4 := hw 4 (by decide)
    simpa [bioFetchHalf, bioFetchWord32, bioReadHalf, bioReadWord32, routeAddr, he, hw3, hw4] using
      hok.2.2.2.2.1
  · left
    apply core3ConfinedAt_of_checkDec hnp
    rw [h]
    have h10 : (0x10#32 &&& ~~~1#32 : BitVec 32) = 0x10#32 := by decide
    have hw4 := hw 4 (by decide)
    simpa [bioFetchHalf, bioFetchWord32, bioReadHalf, bioReadWord32, routeAddr, h10, hw4,
      bv32_split16] using hok.2.2.2.2.2.1

/-- Core `3` `StateEq012` preservation from `Core3IsolationFrame`. -/
private theorem stateEq012_of_core3IsolationFrame {sys : BioSystem} {c₁ : BioCoreState}
    {sh₁ : BioSharedState} (hIso : Core3IsolationFrame sys.shared sh₁) :
    StateEq012 sys { sys with cores := sys.cores.set 3 c₁, shared := sh₁ } :=
  ⟨fun c hc => (Vec4.get_set_of_ne _ hc.symm _).symm,
   fun _ _ => rfl,
   fun c hc => (hIso.2.2.2.2.2.2.1 c hc).symm,
   fun f _ => by rw [hIso.1],
   hIso.2.1.symm, hIso.2.2.1.symm⟩

/-- **Real Core `3` `ghash_shoup22_dma_c3` Boot `BioSystemSteps` + `Trace3Confined` Certificate:**
Executes `_start` (`pc = 0#32`) → `mailbox_poll` (`pc = 0x10#32`) in `5` steps with BOTH
`Trace3Confined` AND exact `StateEq012` isolation! -/
theorem ghash_c3_boot_bioSystemSteps_confined {sys₀ : BioSystem} (clks : List (BitVec 30))
    (hlen : clks.length = ghashBootSteps)
    (hen3 : sys₀.coreEnabled.get 3 = true)
    (hnt : (sys₀.cores.get 3).trapped = false) (hnp : (sys₀.cores.get 3).pendingWb = none)
    (hpc : (sys₀.cores.get 3).pc = 0#32)
    (him : GhashImemOk sys₀.shared.imems) (hcfg : Ifram0Window0Ok sys₀.shared.filter) :
    let evs := clks.map fun clk => BioEvent.coreStep 3 clk
    let sys₁ := runTrace sys₀ evs
    BioSystemSteps evs sys₀ sys₁ ∧
    (∀ ev ∈ evs, isEvent3 ev = true ∧ IsCertifiedBaoWebGhashEvent ev) ∧
    Trace3Confined sys₀ evs ∧
    GhashCore3PollReady (sys₁.cores.get 3) sys₁.shared 0#32 0#32 ∧
    StateEq012 sys₀ sys₁ ∧
    (∀ w : BitVec 30, 0x1000 ≤ (w ++ 0#2).toNat →
      sys₁.shared.extMem.readWord w = sys₀.shared.extMem.readWord w) := by
  obtain ⟨c₁, sh₁, hEx, hPoll, hExt⟩ :=
    ghash_core3_boot_exec clks (hlen.trans bootPcs_length.symm) hnt hnp hpc him hcfg
  obtain ⟨hSteps, hRun, hEvs⟩ := bioSystemSteps_core3_run sys₀ clks hen3
  have hExRun := hEx.run_eq
  rw [hExRun] at hSteps hRun
  have hIso : Core3IsolationFrame sys₀.shared sh₁ :=
    ⟨hEx.fifos_eq, hEx.eventBits_eq, hEx.fifoEvents_eq, hEx.gpio_eq, hEx.filter_eq,
     hEx.irqCfg_eq, hEx.other_imem_eq, hEx.gutter_eq⟩
  have hBootNoQ : NoQuantumAccess 3 c₁ sh₁ := by
    have hP10 := hPoll.2.2.1
    have hw4 : (sh₁.imems.get 3).readWord 4#10 = 0x500006b7#32 := by
      have hi : 4 < (imemWordsOfImage ghash_shoup22_dma_c3).length := by
        rw [ghash_imem_len]; omega
      have h1 : (sh₁.imems.get 3).readWord 4#10 =
          (imemWordsOfImage ghash_shoup22_dma_c3).getD 4 0#32 := by
        simpa [List.getD, hi] using hPoll.2.2.2.2.1 4 hi
      exact h1.trans ghash_boot_dec_ok.2.2.2.2.2.2
    have hDec10 : bioDecode (bioFetchHalf 3 sh₁ (c₁.pc &&& ~~~1#32))
        (bioFetchWord32 3 sh₁ (c₁.pc &&& ~~~1#32)) =
        bioDecode 0x06b7#16 0x500006b7#32 := by
      rw [hP10]
      simp [bioFetchHalf, bioFetchWord32, bioReadHalf, bioReadWord32, routeAddr, hw4]
    have hDec10' : bioDecode 0x06b7#16 0x500006b7#32 =
        some ⟨⟨.LUI .x13 (.int64 327680)⟩, 4, .x0, .x0, true, false, some .x13⟩ := rfl
    unfold NoQuantumAccess isWaitingQuantum stepCore
    simp only [hPoll.1, hPoll.2.1, Bool.false_eq_true, ↓reduceIte, hDec10, hDec10']
    rfl
  have hTrConf : Trace3Confined sys₀ (clks.map fun clk => BioEvent.coreStep 3 clk) := by
    have hSub : ∀ (k : Nat) (hk : k ≤ clks.length),
        let (ck, shk) := bioCoreSteps 3 (sys₀.cores.get 3) sys₀.shared
          (nonQuantumEnvs (clks.take k))
        Trace3Confined { sys₀ with cores := sys₀.cores.set 3 ck, shared := shk }
          ((clks.drop k).map fun clk => BioEvent.coreStep 3 clk) := by
      intro k hk
      induction hrem : clks.length - k generalizing k with
      | zero =>
        have hEq : k = clks.length := by omega
        subst hEq
        simp only [List.drop_length, List.map_nil, List.take_length, hExRun, Trace3Confined,
          Vec4.get_set_same]
        exact ⟨ghash_boot_core3ConfinedAt hPoll.1 hPoll.2.1 hPoll.2.2.2.2.1
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hPoll.2.2.1))))), fun _ => hBootNoQ⟩
      | succ d ih =>
        have hlt : k < clks.length := by omega
        have hDrop : clks.drop k = clks[k] :: clks.drop (k + 1) := List.drop_eq_getElem_cons hlt
        rw [hDrop, List.map_cons]
        have hSafe := hEx.prefix_safe k hlt
        have hPcAt := hEx.pcs_at k hlt
        rcases hBk : bioCoreSteps 3 (sys₀.cores.get 3) sys₀.shared
            (nonQuantumEnvs (clks.take k)) with ⟨ck, shk⟩
        rw [hBk] at hSafe hPcAt
        have hInBoot : ck.pc = 0x0#32 ∨ ck.pc = 0x4#32 ∨ ck.pc = 0x8#32 ∨
            ck.pc = 0xc#32 ∨ ck.pc = 0xe#32 ∨ ck.pc = 0x10#32 := by
          rw [hPcAt]
          have h5 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by
            have := hlen
            simp only [ghashBootSteps] at this
            omega
          rcases h5 with rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        have hConfK : Core3GhashConfinedAt ck shk :=
          ghash_boot_core3ConfinedAt hSafe.1 hSafe.2.1 hSafe.2.2.2.2.2.1 hInBoot
        refine ⟨rfl, by simpa only [Vec4.get_set_same] using hConfK,
          fun _ => by simpa only [Vec4.get_set_same] using hSafe.2.2.1, ?_⟩
        have hNext : (stepSystem { sys₀ with cores := sys₀.cores.set 3 ck, shared := shk }
            (.coreStep 3 clks[k])).1 =
            let p := bioCoreSteps 3 (sys₀.cores.get 3) sys₀.shared
              (nonQuantumEnvs (clks.take (k + 1)))
            { sys₀ with cores := sys₀.cores.set 3 p.1, shared := p.2 } := by
          have hTk : clks.take (k + 1) = clks.take k ++ [clks[k]] :=
            List.take_succ_eq_append_getElem hlt
          rw [hTk]
          simp only [nonQuantumEnvs, List.map_append, List.map_cons, List.map_nil,
            bioCoreSteps_append]
          dsimp only [nonQuantumEnvs] at hBk
          rw [hBk]
          simp only [stepSystem, hen3, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Vec4.get_set_same, vec4_set_set_same, bioCoreSteps]
        rw [hNext]
        exact ih (k + 1) (by omega) (by omega)
    have h0 := hSub 0 (Nat.zero_le _)
    simpa only [List.take_zero, List.drop_zero, nonQuantumEnvs, List.map_nil, bioCoreSteps,
      vec4_set_get_self] using h0
  refine ⟨hRun ▸ hSteps, hEvs, hTrConf, ?_, ?_, ?_⟩
  · rw [hRun, Vec4.get_set_same]
    exact hPoll
  · rw [hRun]
    exact stateEq012_of_core3IsolationFrame hIso
  · rw [hRun]
    exact hExt

/-- Lift `ghash_c3_setKey_exec` to `BioSystemSteps` preserving `StateEq012`. -/
theorem ghash_c3_setKey_bioSystemSteps {sys₀ : BioSystem}
    {jobs lastAck : BitVec 32} {h : GhashBlock}
    (clks : List (BitVec 30)) (hlen : clks.length = ghashSetKeySteps)
    (hen3 : sys₀.coreEnabled.get 3 = true)
    (hPoll : GhashCore3PollReady (sys₀.cores.get 3) sys₀.shared jobs lastAck)
    (hNew : ghashMbCmd sys₀.shared ≠ lastAck)
    (hOp : ghashMbBody sys₀.shared ⟨0, by decide⟩ = 1#32)
    (hKey : ghashMbHKey sys₀.shared = h) :
    let evs := clks.map fun clk => BioEvent.coreStep 3 clk
    let sys₁ := runTrace sys₀ evs
    BioSystemSteps evs sys₀ sys₁ ∧
    (∀ ev ∈ evs, isEvent3 ev = true ∧ IsCertifiedBaoWebGhashEvent ev) ∧
    GhashCore3PollReady (sys₁.cores.get 3) sys₁.shared (jobs + 1#32) (ghashMbCmd sys₀.shared) ∧
    GhashCore3KeyInstalled sys₁.shared h ∧
    ghashMbTagY sys₁.shared = GhashBlock.zero ∧
    ghashMbAck sys₁.shared = ghashMbCmd sys₀.shared ∧
    StateEq012 sys₀ sys₁ := by
  have hRes := ghash_c3_setKey_exec clks hlen hPoll hNew hOp hKey
  obtain ⟨hSteps, hRun, hEvs⟩ := bioSystemSteps_core3_run sys₀ clks hen3
  dsimp only [nonQuantumEnvs] at hSteps hRun
  rcases hB : bioCoreSteps 3 (sys₀.cores.get 3) sys₀.shared
      (clks.map fun clk => { quantum := false, clkCount := clk }) with ⟨c₁, sh₁⟩
  rw [hB] at hRes hSteps hRun
  refine ⟨hRun ▸ hSteps, hEvs, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hRun, Vec4.get_set_same]; exact hRes.1
  · rw [hRun]; exact hRes.2.1
  · rw [hRun]; exact hRes.2.2.1
  · rw [hRun]; exact hRes.2.2.2.2.2.1
  · rw [hRun]; exact stateEq012_of_core3IsolationFrame hRes.2.2.2.2.2.2.2

/-- Lift `ghash_c3_ghash_exec` (`GhashUpdate` & `GhashOneShot`) to `BioSystemSteps` preserving
`StateEq012`. -/
theorem ghash_c3_ghash_bioSystemSteps {sys₀ : BioSystem}
    {jobs lastAck dmaBase : BitVec 32} {h : GhashBlock} {blocks : List GhashBlock}
    {isOneShot reloadH resetY : Bool}
    (hRelImp : reloadH = true → isOneShot = true)
    (clks : List (BitVec 30))
    (hlen : clks.length =
      if isOneShot then ghashOneShotSteps blocks.length reloadH resetY
      else ghashUpdateSteps blocks.length resetY)
    (hen3 : sys₀.coreEnabled.get 3 = true)
    (hPoll : GhashCore3PollReady (sys₀.cores.get 3) sys₀.shared jobs lastAck)
    (hNew : ghashMbCmd sys₀.shared ≠ lastAck)
    (hOp : ghashMbBody sys₀.shared ⟨0, by decide⟩ = if isOneShot then 3#32 else 2#32)
    (hPtr : ghashMbBody sys₀.shared ⟨2, by decide⟩ = dmaBase)
    (hNum : ghashMbBody sys₀.shared ⟨3, by decide⟩ = BitVec.ofNat 32 blocks.length)
    (hFlg0 : (ghashMbBody sys₀.shared ⟨4, by decide⟩).getLsbD 0 = resetY)
    (hFlg1 : (ghashMbBody sys₀.shared ⟨4, by decide⟩).getLsbD 1 = reloadH)
    (hBuf : GhashDmaBufOk sys₀.shared.filter dmaBase blocks.length)
    (hDmaMem : GhashExtHasBlocks sys₀.shared dmaBase blocks)
    (hKeyCond : if reloadH then ghashMbHKey sys₀.shared = h
      else GhashCore3KeyInstalled sys₀.shared h) :
    let y0 := if resetY then GhashBlock.zero else ghashMbTagY sys₀.shared
    let evs := clks.map fun clk => BioEvent.coreStep 3 clk
    let sys₁ := runTrace sys₀ evs
    BioSystemSteps evs sys₀ sys₁ ∧
    (∀ ev ∈ evs, isEvent3 ev = true ∧ IsCertifiedBaoWebGhashEvent ev) ∧
    GhashCore3PollReady (sys₁.cores.get 3) sys₁.shared (jobs + 1#32) (ghashMbCmd sys₀.shared) ∧
    GhashCore3KeyInstalled sys₁.shared h ∧
    ghashMbTagY sys₁.shared = ghashBlocksAcc h y0 blocks ∧
    ghashMbAck sys₁.shared = ghashMbCmd sys₀.shared ∧
    StateEq012 sys₀ sys₁ := by
  have hRes := ghash_c3_ghash_exec hRelImp clks hlen hPoll hNew hOp hPtr hNum hFlg0 hFlg1
    hBuf hDmaMem hKeyCond
  obtain ⟨hSteps, hRun, hEvs⟩ := bioSystemSteps_core3_run sys₀ clks hen3
  dsimp only [nonQuantumEnvs] at hSteps hRun
  rcases hB : bioCoreSteps 3 (sys₀.cores.get 3) sys₀.shared
      (clks.map fun clk => { quantum := false, clkCount := clk }) with ⟨c₁, sh₁⟩
  rw [hB] at hRes hSteps hRun
  refine ⟨hRun ▸ hSteps, hEvs, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hRun, Vec4.get_set_same]; exact hRes.1
  · rw [hRun]; exact hRes.2.1
  · rw [hRun]; exact hRes.2.2.1
  · rw [hRun]; exact hRes.2.2.2.2.2.1
  · rw [hRun]; exact stateEq012_of_core3IsolationFrame hRes.2.2.2.2.2.2.2.2

/-! ## 3. Multi-Phase `BaoWeb2k1p` (Overlay Reload + ML-KEM-768) ⊗ Persistent Core `3` `Ghash` -/

/-- Canonical Cluster `012` overlay reload event sequence loading the three SHA-256-pinned
BaoWeb `2K+1P` binaries `baoweb_2k1p_768_c{0,1,2}` while preserving Core `3` (`en3 = true`). -/
def baoweb2k1pReloadEvs : List BioEvent :=
  hostReload012Evs true
    (imemWordsOfImage baoweb_2k1p_768_c0)
    (imemWordsOfImage baoweb_2k1p_768_c1)
    (imemWordsOfImage baoweb_2k1p_768_c2)

theorem baoweb2k1pReloadEvs_certified :
    ∀ ev ∈ baoweb2k1pReloadEvs, isEvent012 true ev = true ∧ IsCertifiedBaoWebGhashEvent ev := by
  intro ev hev
  simp only [baoweb2k1pReloadEvs, hostReload012Evs, List.mem_cons, List.not_mem_nil,
    or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, rfl, rfl⟩
  · exact ⟨by decide, by decide, rfl, rfl⟩
  · exact ⟨by decide, by decide, rfl, rfl⟩
  · exact ⟨by decide, by decide, by decide⟩

private theorem readWord_loadWords_go_ne (base : BitVec 10) (idx : Nat) (acc : Imem)
    (xs : List (BitVec 32)) (target : BitVec 10)
    (hne : ∀ k, k < xs.length → base + BitVec.ofNat 10 (idx + k) ≠ target) :
    (WordMem.loadWords.go base idx acc xs).readWord target = acc.readWord target := by
  induction xs generalizing idx acc with
  | nil => rfl
  | cons w rest ih =>
    simp only [WordMem.loadWords.go]
    have hrest : ∀ k, k < rest.length → base + BitVec.ofNat 10 (idx + 1 + k) ≠ target := by
      intro k hk
      have h1 : idx + 1 + k = idx + (k + 1) := by omega
      rw [h1]
      exact hne (k + 1) (by simp; omega)
    rw [ih (idx + 1) _ hrest]
    exact WordMem.readWord_writeWord_ne acc (hne 0 (by simp)) w

private theorem readWord_loadWords_lt (im : Imem) (ws : List (BitVec 32))
    (hlen : ws.length ≤ 1024) (i : Nat) (hi : i < ws.length) :
    (im.loadWords 0#10 ws).readWord (BitVec.ofNat 10 i) = ws[i] := by
  suffices hGen : ∀ (idx : Nat) (acc : Imem) (xs : List (BitVec 32)),
      idx + xs.length ≤ 1024 → ∀ (j : Nat) (hj : j < xs.length),
        (WordMem.loadWords.go 0#10 idx acc xs).readWord (BitVec.ofNat 10 (idx + j)) =
          xs[j]'hj by
    simpa [WordMem.loadWords] using hGen 0 im ws (by omega) i hi
  intro idx acc xs
  induction xs generalizing idx acc with
  | nil => intro _ _ hj; cases hj
  | cons w rest ih =>
    intro hfit j hj
    cases j with
    | zero =>
      simp only [WordMem.loadWords.go, Nat.add_zero, List.getElem_cons_zero]
      rw [readWord_loadWords_go_ne 0#10 (idx + 1) _ rest (BitVec.ofNat 10 idx) fun k hk => by
        intro heq
        have hv := congrArg BitVec.toNat heq
        simp only [BitVec.zero_add, BitVec.toNat_ofNat] at hv
        simp only [List.length_cons] at hfit
        omega]
      rw [BitVec.zero_add, WordMem.readWord_writeWord_same]
    | succ j' =>
      simp only [WordMem.loadWords.go, List.getElem_cons_succ]
      have hidx : idx + (j' + 1) = (idx + 1) + j' := by omega
      rw [hidx]
      exact ih (idx + 1) _ (by simp at hfit; omega) j' (by simp at hj; omega)

private theorem c0_imemWords_len : (imemWordsOfImage baoweb_2k1p_768_c0).length = 747 := by
  rw [← c0ImageWords_eq_imemWords]
  exact kcImageWords_len false
private theorem c1_imemWords_len : (imemWordsOfImage baoweb_2k1p_768_c1).length = 712 := by
  rw [← c1ImageWords_eq_imemWords]
  exact kcImageWords_len true
private theorem c2_imemWords_len : (imemWordsOfImage baoweb_2k1p_768_c2).length = 560 :=
  core2ImemWords_length

private theorem c0_imemWords_le : (imemWordsOfImage baoweb_2k1p_768_c0).length ≤ 1024 := by
  rw [c0_imemWords_len]; decide
private theorem c1_imemWords_le : (imemWordsOfImage baoweb_2k1p_768_c1).length ≤ 1024 := by
  rw [c1_imemWords_len]; decide
private theorem c2_imemWords_le : (imemWordsOfImage baoweb_2k1p_768_c2).length ≤ 1024 := by
  rw [c2_imemWords_len]; decide

private theorem runTrace_to_bioSystemSteps (sys : BioSystem) (evs : List BioEvent) :
    BioSystemSteps evs sys (runTrace sys evs) := by
  induction evs generalizing sys with
  | nil => exact BioSystemSteps.nil _
  | cons ev rest ih => exact BioSystemSteps.cons rfl (ih (stepSystem sys ev).1)

/-- **Overlay Reload Theorem (`baoweb2k1pReloadEvs_preserves_core3_and_readies_012`):**
Running `baoweb2k1pReloadEvs` from ANY `sys` with `sys.coreEnabled.get 3 = true` and
`BaoWeb2k1pEvCfg sys.shared.fifoEvents`:
1. Preserves Cluster `3` (`StateEq3 sys sf`) bit-for-bit (Core 3, IMEM 3, FIFO 3, `extMem`,
   `filter` untouched!),
2. Brings Cores `0..2` cleanly into `BaoWeb2k1pReady sf`! -/
theorem baoweb2k1pReloadEvs_preserves_core3_and_readies_012 {sys : BioSystem}
    (hen3 : sys.coreEnabled.get 3 = true) (hEvCfg : BaoWeb2k1pEvCfg sys.shared.fifoEvents) :
    let sf := runTrace sys baoweb2k1pReloadEvs
    BioSystemSteps baoweb2k1pReloadEvs sys sf ∧
    StateEq3 sys sf ∧
    BaoWeb2k1pReady sf := by
  have hRel := hostReload012Evs_preserves_core3_and_loads_012 sys
    (imemWordsOfImage baoweb_2k1p_768_c0) (imemWordsOfImage baoweb_2k1p_768_c1)
    (imemWordsOfImage baoweb_2k1p_768_c2) hen3
  refine ⟨runTrace_to_bioSystemSteps sys baoweb2k1pReloadEvs, hRel.1, ?_⟩
  dsimp only [baoweb2k1pReloadEvs]
  refine ⟨fun c hc => ?_, ⟨?_, ?_, ?_⟩, hRel.2.2.2.2.2.2 ▸ hEvCfg, fun f hf => ?_⟩
  · obtain ⟨hen, hrst, _⟩ := hRel.2.1 c hc
    rw [hen, hrst]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · intro i hi
    rw [hRel.2.2.1]
    exact readWord_loadWords_lt _ _ c0_imemWords_le i hi
  · intro i hi
    rw [hRel.2.2.2.1]
    exact readWord_loadWords_lt _ _ c1_imemWords_le i hi
  · intro i hi
    rw [hRel.2.2.2.2.1]
    exact readWord_loadWords_lt _ _ c2_imemWords_le i hi
  · rw [(hRel.2.1 f hf).2.2]
    rfl

private theorem ghashCore3PollReady_of_eq3 {s₁ s₂ : BioSystem} {jobs lastAck : BitVec 32}
    (h3 : StateEq3 s₁ s₂) (hP : GhashCore3PollReady (s₁.cores.get 3) s₁.shared jobs lastAck) :
    GhashCore3PollReady (s₂.cores.get 3) s₂.shared jobs lastAck := by
  rcases hP with ⟨h1, h2, h3p, h4, h5, h6, h7, h8⟩
  refine ⟨h3.1 ▸ h1, h3.1 ▸ h2, h3.1 ▸ h3p, h3.1 ▸ h4, ?_, h3.2.2.2.2.2 ▸ h6, ?_, ?_⟩
  · unfold GhashImemOk at h5 ⊢; rwa [← h3.2.2.1]
  · unfold ghashSramWord at h7 ⊢; rwa [← h3.2.2.1]
  · unfold ghashSramWord at h8 ⊢; rwa [← h3.2.2.1]

private theorem ghashCore3KeyInstalled_of_eq3 {s₁ s₂ : BioSystem} {h : GhashBlock}
    (h3 : StateEq3 s₁ s₂) (hK : GhashCore3KeyInstalled s₁.shared h) :
    GhashCore3KeyInstalled s₂.shared h := by
  unfold GhashCore3KeyInstalled ghashSramWord at hK ⊢
  simpa only [← h3.2.2.1] using hK

private theorem ghashMbTagY_of_eq3 {s₁ s₂ : BioSystem} (h3 : StateEq3 s₁ s₂) :
    ghashMbTagY s₂.shared = ghashMbTagY s₁.shared := by
  unfold ghashMbTagY ghashMbBody
  rw [h3.2.2.2.2.1]

/-- Pure FIPS 203 result predicate for a single `BaoWeb2k1pOp` execution on Cores `0..2`. -/
def BaoWeb2k1pOpMatchesRef (out0 out2 : List (BitVec 32)) : BaoWeb2k1pOp → Prop
  | .keyGen d z =>
      ∃ ek dk, mlkem768KeyGenInternal d z = some (ek, dk) ∧
        out2.length = 576 ∧
        wordsLEBytes (out2.drop 288) ++ wordsLEBytes (out0.take 8) = ek ∧
        wordsLEBytes (out2.take 288) ++ ek ++
          wordsLEBytes (out0.drop (out0.length - 8)) ++ z = dk
  | .encaps ek m =>
      ∃ ct ss, mlkem768EncapsInternal ek m = some (ct, ss) ∧
        wordsLEBytes out2 = ct ∧ wordsLEBytes (out0.take 8) = ss
  | .decaps dk ct =>
      ∃ ss, mlkem768DecapsInternal dk ct = some ss ∧
        (if out2.length = 9 then
          (if out2.getD 8 1#32 == 0#32 then wordsLEBytes (out0.take 8)
           else wordsLEBytes ((out0.drop 16).take 8)) = ss
         else wordsLEBytes ((out0.drop 16).take 8) = ss)

private theorem isEvent012_core_or_fifo_certified {ev : BioEvent}
    (h : isEvent012 true ev = true)
    (hnoIm : ∀ cid a d, ev ≠ .host (.writeImem cid a d))
    (hnoLd : ∀ cid b ws, ev ≠ .host (.loadImem cid b ws)) :
    IsCertifiedBaoWebGhashEvent ev := by
  cases ev with
  | coreStep _ _ => trivial
  | host act =>
    cases act with
    | setCoreCtrl en rst =>
      simp only [isEvent012, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
      exact h
    | writeImem cid a d => exact absurd rfl (hnoIm cid a d)
    | loadImem cid b ws => exact absurd rfl (hnoLd cid b ws)
    | pushFifo _ _ | popFifo _ | setEvents _ | clearEvents _ => trivial
    | clearFifos mask =>
      simp only [isEvent012, Bool.not_eq_true'] at h
      exact Or.inl h
    | configFifoEvents cfg => exact (fifoEventsDisjointFrom3Bool_iff cfg).mp h
    | _ => simp [isEvent012] at h
  | _ => simp [isEvent012] at h

/-- Unified 3-core `BaoWeb2k1pOp` (KeyGen / Encaps / Decaps) execution theorem emitting strictly
certified `isEvent012 true` events, ending in `BaoWeb2k1pHaltedScrubbed`, and preserving
`Core3Untouched`. -/
theorem baoweb_2k1p_op_3core_exec {sys₀ : BioSystem} (op : BaoWeb2k1pOp)
    (hReady : BaoWeb2k1pReady sys₀) (hVal : op.Valid) (hen3 : sys₀.coreEnabled.get 3 = true) :
    ∃ (evs : List BioEvent) (sys₁ : BioSystem) (out0 out2 : List (BitVec 32)),
      BioSystemSteps evs sys₀ sys₁ ∧
      (∀ ev ∈ evs, isEvent012 true ev = true ∧ EventPreservesProtectedExtWord 0#30 ev) ∧
      (∀ ev ∈ evs, ∀ widx, EventPreservesProtectedExtWord widx ev) ∧
      BaoWeb2k1pHaltedScrubbed sys₁ ∧
      Core3Untouched sys₀ sys₁ ∧
      BaoWeb2k1pOpMatchesRef out0 out2 op := by
  have hProtOf012 : ∀ ev, isEvent012 true ev = true →
      ∀ widx, EventPreservesProtectedExtWord widx ev := fun ev he widx => by
    cases ev with
    | host act =>
      cases act with
      | writeExtWord _ _ | configFilter _ => simp [isEvent012] at he
      | _ => trivial
    | _ => trivial
  cases op with
  | keyGen d z =>
    rcases hVal with ⟨hd, hSome⟩
    cases hkg : mlkem768KeyGenInternal d z with
    | none => simp [hkg] at hSome
    | some p =>
      rcases p with ⟨ek, dk⟩
      obtain ⟨evs, sys₁, out0, out2, hSt, h012, hHalt, hUnt, hLen, hEk, hDk⟩ :=
        baoweb_2k1p_keygen_3core_exec hReady hd hkg
      rw [hen3] at h012
      exact ⟨evs, sys₁, out0, out2, hSt, fun e he => ⟨h012 e he, hProtOf012 e (h012 e he) 0#30⟩,
        fun e he => hProtOf012 e (h012 e he), hHalt, hUnt, ⟨ek, dk, hkg, hLen, hEk, hDk⟩⟩
  | encaps ek m =>
    rcases hVal with ⟨hm, hSome⟩
    cases henc : mlkem768EncapsInternal ek m with
    | none => simp [henc] at hSome
    | some p =>
      rcases p with ⟨ct, ss⟩
      obtain ⟨evs, sys₁, out0, out2, hSt, h012, hHalt, hUnt, hCt, hSs⟩ :=
        baoweb_2k1p_encaps_3core_exec hReady hm henc
      rw [hen3] at h012
      exact ⟨evs, sys₁, out0, out2, hSt, fun e he => ⟨h012 e he, hProtOf012 e (h012 e he) 0#30⟩,
        fun e he => hProtOf012 e (h012 e he), hHalt, hUnt, ⟨ct, ss, henc, hCt, hSs⟩⟩
  | decaps dk ct =>
    rcases hVal with ⟨hdk, hct, hSome⟩
    cases hdec : mlkem768DecapsInternal dk ct with
    | none => simp [hdec] at hSome
    | some ss =>
      obtain ⟨evs, sys₁, out0, out2, hSt, h012, hHalt, hUnt, hSs⟩ :=
        baoweb_2k1p_decaps_3core_exec hReady hdk hct hdec
      rw [hen3] at h012
      exact ⟨evs, sys₁, out0, out2, hSt, fun e he => ⟨h012 e he, hProtOf012 e (h012 e he) 0#30⟩,
        fun e he => hProtOf012 e (h012 e he), hHalt, hUnt, ⟨ss, hdec, hSs⟩⟩

/-- Interleaved multi-phase `3+1` schedule action combining:
- `mlKemPhase op`: `baoweb2k1pReloadEvs` overlay reload + full 3-core ML-KEM-768 `op`
  (KeyGen, Encaps, or Decaps) + secret-scrubbing halt on Cores `0..2`,
- `ghashJob job clks`: persistent Core `3` Shoup-22 GHASH job (`setKey`, `update`, or `oneShot`)
  preceded by host mailbox/DMA `.writeExtWord` setup `prepWrites`,
- `pinChange rawPins`: neutral external GPIO pin-change event. -/
inductive BaoWebGhashAction where
  | mlKemPhase (op : BaoWeb2k1pOp)
  | ghashJob (prepWrites : List (BitVec 30 × BitVec 32)) (job : GhashJobSpec)
      (clks : List (BitVec 30))
  | pinChange (rawPins : BitVec 32)

/-- Host `.writeExtWord` setup sequence for a Core `3` GHASH job. -/
def ghashHostPrepEvs (writes : List (BitVec 30 × BitVec 32)) : List BioEvent :=
  writes.map fun p => BioEvent.host (HostAction.writeExtWord p.1 p.2)

private theorem ghashHostPrepEvs_frame (sys : BioSystem)
    (writes : List (BitVec 30 × BitVec 32)) :
    let evs := ghashHostPrepEvs writes
    let sf := runTrace sys evs
    BioSystemSteps evs sys sf ∧
    (∀ ev ∈ evs, isEvent3 ev = true ∧ IsCertifiedBaoWebGhashEvent ev) ∧
    StateEq012 sys sf ∧
    sf.cores.get 3 = sys.cores.get 3 ∧
    sf.coreEnabled.get 3 = sys.coreEnabled.get 3 ∧
    sf.shared.imems.get 3 = sys.shared.imems.get 3 ∧
    sf.shared.filter = sys.shared.filter := by
  have hAux : ∀ ws (s : BioSystem),
      let sf := runTrace s (ghashHostPrepEvs ws)
      StateEq012 s sf ∧ sf.cores.get 3 = s.cores.get 3 ∧
      sf.coreEnabled.get 3 = s.coreEnabled.get 3 ∧
      sf.shared.imems.get 3 = s.shared.imems.get 3 ∧ sf.shared.filter = s.shared.filter := by
    intro ws
    induction ws with
    | nil => intro s; exact ⟨.refl s, rfl, rfl, rfl, rfl⟩
    | cons p rest ih =>
      intro s
      have h1 := ih (stepSystem s (.host (.writeExtWord p.1 p.2))).1
      exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩
  obtain ⟨h0, h1, h2, h3, h4⟩ := hAux writes sys
  refine ⟨runTrace_to_bioSystemSteps sys _, fun ev hev => ?_, h0, h1, h2, h3, h4⟩
  rcases List.mem_map.mp hev with ⟨p, _, rfl⟩
  exact ⟨rfl, trivial⟩

/-- Execute a single `GhashJobSpec` from `GhashCore3PollReady` on `BioSystem`. -/
private theorem ghash_c3_job_bioSystemSteps {sys₀ : BioSystem}
    {jobsDone lastAck : BitVec 32} {curH? : Option GhashBlock}
    {job : GhashJobSpec} {clks : List (BitVec 30)}
    (hlen : clks.length = ghashJobStepCount job)
    (hen3 : sys₀.coreEnabled.get 3 = true)
    (hPoll : GhashCore3PollReady (sys₀.cores.get 3) sys₀.shared jobsDone lastAck)
    (hKey : ∀ h, curH? = some h → GhashCore3KeyInstalled sys₀.shared h)
    (hPre : GhashJobPre sys₀.shared lastAck curH? job) :
    let evs := clks.map fun clk => BioEvent.coreStep 3 clk
    let sys₁ := runTrace sys₀ evs
    let (hNext?, tagNext) := ghashJobNextModel curH? (ghashMbTagY sys₀.shared) job
    BioSystemSteps evs sys₀ sys₁ ∧
    (∀ ev ∈ evs, isEvent3 ev = true ∧ IsCertifiedBaoWebGhashEvent ev) ∧
    GhashCore3PollReady (sys₁.cores.get 3) sys₁.shared (jobsDone + 1#32) (ghashJobCmdSeq job) ∧
    (∀ h, hNext? = some h → GhashCore3KeyInstalled sys₁.shared h) ∧
    ghashMbTagY sys₁.shared = tagNext ∧
    StateEq012 sys₀ sys₁ := by
  cases job with
  | setKey cmdSeq h =>
    rcases hPre with ⟨hNe, hCmd, hOp, hHk⟩
    obtain ⟨hSt, hEv, hP1, hK1, hT1, _, hEq0⟩ :=
      ghash_c3_setKey_bioSystemSteps clks hlen hen3 hPoll (hCmd ▸ hNe) hOp hHk
    refine ⟨hSt, hEv, hCmd ▸ hP1, fun h' hh => by cases hh; exact hK1, hT1, hEq0⟩
  | update cmdSeq dmaBase blocks resetY =>
    rcases hPre with ⟨hNe, hCmd, hOp, hPtr, hNum, hF0, hF1, hBuf, hDma, hSome⟩
    cases hCur : curH? with
    | none => simp [hCur] at hSome
    | some h =>
      obtain ⟨hSt, hEv, hP1, hK1, hT1, _, hEq0⟩ :=
        ghash_c3_ghash_bioSystemSteps (isOneShot := false) (reloadH := false) (resetY := resetY)
          (fun hc => nomatch hc) clks hlen hen3 hPoll (hCmd ▸ hNe) hOp hPtr hNum hF0 hF1
          hBuf hDma (hKey h hCur)
      refine ⟨hSt, hEv, hCmd ▸ hP1, fun h' hh => by cases hh; exact hK1, hT1, hEq0⟩
  | oneShot cmdSeq dmaBase h blocks reloadH resetY =>
    rcases hPre with ⟨hNe, hCmd, hOp, hPtr, hNum, hF0, hF1, hBuf, hDma, hKc⟩
    have hKCond : if reloadH then ghashMbHKey sys₀.shared = h
        else GhashCore3KeyInstalled sys₀.shared h := by
      cases reloadH with
      | true => exact hKc
      | false => exact hKey h hKc
    obtain ⟨hSt, hEv, hP1, hK1, hT1, _, hEq0⟩ :=
      ghash_c3_ghash_bioSystemSteps (isOneShot := true) (reloadH := reloadH) (resetY := resetY)
        (fun _ => rfl) clks hlen hen3 hPoll (hCmd ▸ hNe) hOp hPtr hNum hF0 hF1
        hBuf hDma hKCond
    refine ⟨hSt, hEv, hCmd ▸ hP1, fun h' hh => by cases hh; exact hK1, hT1, hEq0⟩

/-- **Master Unconditional Multi-Phase `BaoWeb2k1p` ⊗ Multi-Job Persistent Core `3` `Ghash`
Composition (`baoweb_2k1p_3plus1_ghash_session_compose`):**
Starting from ANY 4-core `sys₀` with `BaoWeb2k1pEvCfg sys₀.shared.fifoEvents`,
`sys₀.coreEnabled.get 3 = true`, Core `3` at `_start` (`pc = 0#32`) with `GhashImemOk` and
`Ifram0Window0Ok`:
1. Boots Core `3` GHASH (`5` steps, `_start` → `mailbox_poll`),
2. Executes ANY finite interleaved sequence `actions : List BaoWebGhashAction` of:
   - full FIPS 203 ML-KEM-768 **KeyGen**, **Encaps**, or **Decaps** phases on Cores `0..2`
     (each reloaded via `baoweb2k1pReloadEvs` and ending in `BaoWeb2k1pHaltedScrubbed` with
     exact `BoringSsl.Ref.MlKem768` output!),
   - persistent Core `3` Shoup-22 **GHASH** jobs (`setKey` / `update` / `oneShot`) computing exact
     NIST SP 800-38D `ghashBlocksAcc` while keeping Cores `0..2` bit-for-bit untouched,
   - arbitrary external `.pinChange` neutral events,
3. Preserves `FilterProtectsWord sys₀.shared.filter widx` on EVERY non-window external memory word
   across the ENTIRE 4-core trace (`threePlusOne_filter_isolation`)! -/
theorem baoweb_2k1p_3plus1_ghash_session_compose {sys₀ : BioSystem}
    (bootClks : List (BitVec 30)) (hBootLen : bootClks.length = ghashBootSteps)
    (hen3 : sys₀.coreEnabled.get 3 = true)
    (hEvCfg : BaoWeb2k1pEvCfg sys₀.shared.fifoEvents)
    (h3nt : (sys₀.cores.get 3).trapped = false) (h3np : (sys₀.cores.get 3).pendingWb = none)
    (h3pc : (sys₀.cores.get 3).pc = 0#32)
    (h3im : GhashImemOk sys₀.shared.imems) (h3flt : Ifram0Window0Ok sys₀.shared.filter)
    (widx : BitVec 30) (hProt : FilterProtectsWord sys₀.shared.filter widx)
    (actions : List BaoWebGhashAction)
    (hActValid : ∀ a ∈ actions, match a with
      | .mlKemPhase op => op.Valid
      | .ghashJob writes job clks =>
          clks.length = ghashJobStepCount job ∧
          (∀ p ∈ writes, p.1 ≠ widx) ∧
          (∀ (s : BioSystem) (lA : BitVec 32) (h? : Option GhashBlock),
            GhashJobPre (runTrace s (ghashHostPrepEvs writes)).shared lA h? job)
      | .pinChange _ => True) :
    ∃ (evs : List BioEvent) (sys₁ : BioSystem)
      (jobsDone lastAck : BitVec 32) (curH? : Option GhashBlock),
      BioSystemSteps evs sys₀ sys₁ ∧
      (∀ ev ∈ evs, IsEvent3Plus1 true ev) ∧
      (∀ ev ∈ evs, EventPreservesProtectedExtWord widx ev) ∧
      GhashCore3PollReady (sys₁.cores.get 3) sys₁.shared jobsDone lastAck ∧
      (∀ h, curH? = some h → GhashCore3KeyInstalled sys₁.shared h) ∧
      sys₁.shared.extMem.readWord widx = sys₀.shared.extMem.readWord widx ∧
      sys₁.shared.filter = sys₀.shared.filter ∧
      BaoWeb2k1pEvCfg sys₁.shared.fifoEvents := by
  obtain ⟨hBSt, hBEv, _, hBPoll, hBEq0, _⟩ :=
    ghash_c3_boot_bioSystemSteps_confined bootClks hBootLen hen3 h3nt h3np h3pc h3im h3flt
  let evsB := bootClks.map fun clk => BioEvent.coreStep 3 clk
  let sysB := runTrace sys₀ evsB
  have hBProt : ∀ ev ∈ evsB, EventPreservesProtectedExtWord widx ev := fun ev hev => by
    rcases List.mem_map.mp hev with ⟨_, _, rfl⟩
    trivial
  have hBEn3 : sysB.coreEnabled.get 3 = true := by
    have hR := (bioSystemSteps_core3_run sys₀ bootClks hen3).2.1
    dsimp only [sysB, evsB]
    rw [hR]
    exact hen3
  have hBEvCfg : BaoWeb2k1pEvCfg sysB.shared.fifoEvents := hBEq0.2.2.2.2.2 ▸ hEvCfg
  have hLoop : ∀ (acts : List BaoWebGhashAction) (s : BioSystem) (jd lA : BitVec 32)
      (h? : Option GhashBlock),
      s.coreEnabled.get 3 = true →
      BaoWeb2k1pEvCfg s.shared.fifoEvents →
      GhashCore3PollReady (s.cores.get 3) s.shared jd lA →
      (∀ h, h? = some h → GhashCore3KeyInstalled s.shared h) →
      (∀ a ∈ acts, match a with
        | .mlKemPhase op => op.Valid
        | .ghashJob writes job clks =>
            clks.length = ghashJobStepCount job ∧
            (∀ p ∈ writes, p.1 ≠ widx) ∧
            (∀ (s' : BioSystem) (lA' : BitVec 32) (h?' : Option GhashBlock),
              GhashJobPre (runTrace s' (ghashHostPrepEvs writes)).shared lA' h?' job)
        | .pinChange _ => True) →
      ∃ (es : List BioEvent) (s' : BioSystem) (jd' lA' : BitVec 32) (h?' : Option GhashBlock),
        BioSystemSteps es s s' ∧
        (∀ ev ∈ es, IsEvent3Plus1 true ev) ∧
        (∀ ev ∈ es, EventPreservesProtectedExtWord widx ev) ∧
        GhashCore3PollReady (s'.cores.get 3) s'.shared jd' lA' ∧
        (∀ h, h?' = some h → GhashCore3KeyInstalled s'.shared h) ∧
        BaoWeb2k1pEvCfg s'.shared.fifoEvents := by
    intro acts
    induction acts with
    | nil =>
      intro s jd lA h? _ hEc hP hK _
      exact ⟨[], s, jd, lA, h?, BioSystemSteps.nil _, (fun _ h => nomatch h),
        (fun _ h => nomatch h), hP, hK, hEc⟩
    | cons a rest ih =>
      intro s jd lA h? hEn hEc hP hK hAV
      have hA := hAV a (List.mem_cons_self ..)
      have hR := fun x hx => hAV x (List.mem_cons_of_mem _ hx)
      cases a with
      | mlKemPhase op =>
        obtain ⟨hRelSt, hRel3, hReady⟩ :=
          baoweb2k1pReloadEvs_preserves_core3_and_readies_012 hEn hEc
        let sRel := runTrace s baoweb2k1pReloadEvs
        obtain ⟨evsOp, sOp, _, _, hOpSt, hOp012, hOpProt, _, hOpUnt, _⟩ :=
          baoweb_2k1p_op_3core_exec op hReady hA (hRel3.2.1.symm.trans hEn)
        have h3Tot : StateEq3 s sOp := hRel3.trans hOpUnt.1
        have hEcOp : BaoWeb2k1pEvCfg sOp.shared.fifoEvents := by
          rw [hOpUnt.2.2.1]
          exact hReady.2.2.1
        obtain ⟨esR, sFin, jd', lA', h?', hRSt, hR31, hRProt, hRP, hRK, hREc⟩ :=
          ih sOp jd lA h? (h3Tot.2.1.symm.trans hEn) hEcOp
            (ghashCore3PollReady_of_eq3 h3Tot hP)
            (fun h hh => ghashCore3KeyInstalled_of_eq3 h3Tot (hK h hh)) hR
        refine ⟨(baoweb2k1pReloadEvs ++ evsOp) ++ esR, sFin, jd', lA', h?',
          bioSystemSteps_append (bioSystemSteps_append hRelSt hOpSt) hRSt,
          fun ev hev => ?_, fun ev hev => ?_, hRP, hRK, hREc⟩
        · rcases List.mem_append.mp hev with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · exact Or.inl (baoweb2k1pReloadEvs_certified ev h1).1
            · exact Or.inl (hOp012 ev h2).1
          · exact hR31 ev h3
        · rcases List.mem_append.mp hev with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · have h0 := (baoweb2k1pReloadEvs_certified ev h1).1
              cases ev with
              | host act =>
                cases act with
                | writeExtWord _ _ | configFilter _ => simp [isEvent012] at h0
                | _ => trivial
              | _ => trivial
            · exact hOpProt ev h2 widx
          · exact hRProt ev h3
      | ghashJob writes job clks =>
        rcases hA with ⟨hCL, hWNe, hPrep⟩
        obtain ⟨hPrSt, hPrEv, hPr0, hPrC3, hPrEn3, hPrIm3, hPrFlt⟩ :=
          ghashHostPrepEvs_frame s writes
        let sPr := runTrace s (ghashHostPrepEvs writes)
        have hPollPr : GhashCore3PollReady (sPr.cores.get 3) sPr.shared jd lA := by
          rcases hP with ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩
          refine ⟨hPrC3.symm ▸ p1, hPrC3.symm ▸ p2, hPrC3.symm ▸ p3, hPrC3.symm ▸ p4,
            ?_, hPrFlt.symm ▸ p6, ?_, ?_⟩
          · unfold GhashImemOk at p5 ⊢; rwa [hPrIm3]
          · unfold ghashSramWord at p7 ⊢; rwa [hPrIm3]
          · unfold ghashSramWord at p8 ⊢; rwa [hPrIm3]
        have hKeyPr : ∀ h, h? = some h → GhashCore3KeyInstalled sPr.shared h := fun h hh => by
          have hk := hK h hh
          unfold GhashCore3KeyInstalled ghashSramWord at hk ⊢
          rw [hPrIm3]
          exact hk
        obtain ⟨hJSt, hJEv, hJP, hJK, _, hJ0⟩ :=
          ghash_c3_job_bioSystemSteps hCL (hPrEn3.trans hEn) hPollPr hKeyPr (hPrep s lA h?)
        let evsJ := clks.map fun clk => BioEvent.coreStep 3 clk
        let sJ := runTrace sPr evsJ
        have hEnJ : sJ.coreEnabled.get 3 = true := by
          have hRj := (bioSystemSteps_core3_run sPr clks (hPrEn3.trans hEn)).2.1
          dsimp only [sJ, evsJ]
          rw [hRj]
          exact hPrEn3.trans hEn
        have hEcJ : BaoWeb2k1pEvCfg sJ.shared.fifoEvents :=
          (hPr0.trans hJ0).2.2.2.2.2 ▸ hEc
        obtain ⟨esR, sFin, jd', lA', h?', hRSt, hR31, hRProt, hRP, hRK, hREc⟩ :=
          ih sJ (jd + 1#32) (ghashJobCmdSeq job)
            (ghashJobNextModel h? (ghashMbTagY sPr.shared) job).1
            hEnJ hEcJ hJP hJK hR
        refine ⟨(ghashHostPrepEvs writes ++ evsJ) ++ esR, sFin, jd', lA', h?',
          bioSystemSteps_append (bioSystemSteps_append hPrSt hJSt) hRSt,
          fun ev hev => ?_, fun ev hev => ?_, hRP, hRK, hREc⟩
        · rcases List.mem_append.mp hev with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · exact Or.inr (Or.inl (hPrEv ev h1).1)
            · exact Or.inr (Or.inl (hJEv ev h2).1)
          · exact hR31 ev h3
        · rcases List.mem_append.mp hev with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · rcases List.mem_map.mp h1 with ⟨p, hp, rfl⟩
              exact hWNe p hp
            · rcases List.mem_map.mp h2 with ⟨_, _, rfl⟩
              trivial
          · exact hRProt ev h3
      | pinChange rawPins =>
        let s1 := (stepSystem s (.pinChange rawPins)).1
        have hV : BioCryptoViewEq s s1 := stepSystem_pinChange_viewEq s rawPins
        have hEq3 := stateEq3_of_viewEq hV
        have hEq0 := stateEq012_of_viewEq hV
        obtain ⟨esR, sFin, jd', lA', h?', hRSt, hR31, hRProt, hRP, hRK, hREc⟩ :=
          ih s1 jd lA h? (hEq3.2.1.symm.trans hEn) (hEq0.2.2.2.2.2 ▸ hEc)
            (ghashCore3PollReady_of_eq3 hEq3 hP)
            (fun h hh => ghashCore3KeyInstalled_of_eq3 hEq3 (hK h hh)) hR
        refine ⟨.pinChange rawPins :: esR, sFin, jd', lA', h?',
          BioSystemSteps.cons rfl hRSt, fun ev hev => ?_, fun ev hev => ?_, hRP, hRK, hREc⟩
        · rcases List.mem_cons.mp hev with rfl | h2
          · exact Or.inr (Or.inr rfl)
          · exact hR31 ev h2
        · rcases List.mem_cons.mp hev with rfl | h2
          · trivial
          · exact hRProt ev h2
  obtain ⟨esR, sys₁, jd', lA', h?', hRSt, hR31, hRProt, hRP, hRK, hREc⟩ :=
    hLoop actions sysB 0#32 0#32 none hBEn3 hBEvCfg hBPoll (fun _ h => nomatch h) hActValid
  have hAllSt : BioSystemSteps (evsB ++ esR) sys₀ sys₁ := bioSystemSteps_append hBSt hRSt
  have hAll31 : ∀ ev ∈ evsB ++ esR, IsEvent3Plus1 true ev := fun ev hev =>
    (List.mem_append.mp hev).elim (fun h1 => Or.inr (Or.inl (hBEv ev h1).1)) (hR31 ev)
  have hAllProt : ∀ ev ∈ evsB ++ esR, EventPreservesProtectedExtWord widx ev := fun ev hev =>
    (List.mem_append.mp hev).elim (hBProt ev) (hRProt ev)
  have hSysEq : sys₁ = runTrace sys₀ (evsB ++ esR) := by
    have hDet : ∀ es s s', BioSystemSteps es s s' → s' = runTrace s es := by
      intro es s s' h
      induction h with
      | nil _ => rfl
      | cons hstep _ ih =>
        simp only [runTrace, List.foldl_cons]
        rw [hstep]
        exact ih
    exact hDet _ _ _ hAllSt
  obtain ⟨hExtEq, hFltEq⟩ := threePlusOne_filter_isolation sys₀ (evsB ++ esR) widx hProt hAllProt
  exact ⟨evsB ++ esR, sys₁, jd', lA', h?', hAllSt, hAll31, hAllProt, hRP, hRK,
    hSysEq ▸ hExtEq, hSysEq ▸ hFltEq, hREc⟩

/-! ## 4. Core `2` `qPicoRv32` RTL Lift & Concrete 4-Binary Non-Vacuity Witnesses -/

/-- **`qPicoRv32` Synthesized RTL Hardware Refinement for Core `2` (`baoweb_2k1p_768_c2`):**
Lifts any `n`-step `BioIsa` execution of Core `2` satisfying an inductive `StepPrecondStream 2`
invariant directly to the `1,202`-FF Quartz `qPicoRv32` gate-level RTL stream
(`runPicoCoreStream 2` + `CoreBoundaryRel 2`). -/
theorem baoweb_2k1p_768_c2_qPicoRv32_refines (q : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 n : Nat)
    (hlive : BusLive readys) (hrel : CoreBoundaryRel 2 q core shared)
    (Inv : BioCoreState → BioSharedState → Prop) (hInv0 : Inv core shared)
    (hInvPre : ∀ c sh t, Inv c sh → StepPrecondStream 2 c sh (envs t))
    (hInvNext : ∀ c sh tRd tWb, Inv c sh →
      let stepEnv : BioCoreEnv :=
        { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (c', sh', _) := stepCore 2 c sh stepEnv
      Inv c' sh') :
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ n ∧ stepEnvs.length = n ∧
      StreamSampleAligned envs t0 K stepEnvs ∧
      let (core', shared') := bioCoreSteps 2 core shared stepEnvs
      runPicoCoreStream 2 q shared envs readys t0 K = (q', shared') ∧
      CoreBoundaryRel 2 q' core' shared' :=
  qPicoRv32_refines_bioCoreSteps_stream 2 q core shared envs readys t0 n hlive hrel
    Inv hInv0 hInvPre hInvNext

/-- Protected external memory word index (`0x6000_0000 >> 2`), outside IFRAM0 Window 0
`[0x5000_0000, 0x5001_F000)` and gutters (`0x5000_004C`, `0x0000_0000`). -/
def baowebProtectedExtWidx : BitVec 30 := 0x18000000#30

/-- **Concrete 4-Binary Non-Vacuity Witness (`baoweb_2k1p_3plus1_init_exists`):**
Constructs an explicit 4-core `BioSystem` loading ALL **4** live-deployed SHA-256-pinned UF2
binaries (`baoweb_2k1p_768_c0`, `baoweb_2k1p_768_c1`, `baoweb_2k1p_768_c2`, and
`ghash_shoup22_dma_c3`), `baoweb2k1pDefaultEvCfg` (`BaoWeb2k1pEvCfg`), least-privilege IFRAM0
Window-0 `FilterConfig` (`Ifram0Window0Ok` + `FilterProtectsWord`), and NIST SP 800-38D TC2
mailbox + DMA buffer! -/
theorem baoweb_2k1p_3plus1_init_exists :
    ∃ sys₀ : BioSystem,
      BaoWeb2k1pReady sys₀ ∧
      sys₀.coreEnabled.get 3 = true ∧
      (sys₀.cores.get 3).trapped = false ∧
      (sys₀.cores.get 3).pendingWb = none ∧
      (sys₀.cores.get 3).pc = 0#32 ∧
      GhashImemOk sys₀.shared.imems ∧
      Ifram0Window0Ok sys₀.shared.filter ∧
      FilterProtectsWord sys₀.shared.filter baowebProtectedExtWidx ∧
      FifoEventsDisjointFrom3 sys₀.shared.fifoEvents ∧
      ghashMbCmd sys₀.shared = 1#32 ∧ ghashMbAck sys₀.shared = 0#32 ∧
      ghashMbBody sys₀.shared ⟨0, by decide⟩ = 3#32 ∧
      ghashMbBody sys₀.shared ⟨2, by decide⟩ = 0x50000080#32 ∧
      ghashMbBody sys₀.shared ⟨3, by decide⟩ = 2#32 ∧
      (ghashMbBody sys₀.shared ⟨4, by decide⟩).getLsbD 0 = true ∧
      (ghashMbBody sys₀.shared ⟨4, by decide⟩).getLsbD 1 = true ∧
      ghashMbHKey sys₀.shared = words4ToGhashBlock katTc2H ∧
      GhashDmaBufOk sys₀.shared.filter 0x50000080#32 (katTc2Blocks.map words4ToGhashBlock).length ∧
      GhashExtHasBlocks sys₀.shared 0x50000080#32 (katTc2Blocks.map words4ToGhashBlock) := by
  obtain ⟨c3, sh3, hnt3, hnp3, hpc3, him3, hflt3, hcmd, hack, hop, hptr, hnum, hf0, hf1, hkey,
    hbuf, hdma⟩ := ghash_c3_init_exists
  obtain ⟨im0, him0⟩ : ∃ m : Imem, ImemMatchesImage m baoweb_2k1p_768_c0 :=
    ⟨({} : Imem).loadWords 0#10 (imemWordsOfImage baoweb_2k1p_768_c0),
     fun i hi => readWord_loadWords_lt {} _ c0_imemWords_le i hi⟩
  obtain ⟨im1, him1⟩ : ∃ m : Imem, ImemMatchesImage m baoweb_2k1p_768_c1 :=
    ⟨({} : Imem).loadWords 0#10 (imemWordsOfImage baoweb_2k1p_768_c1),
     fun i hi => readWord_loadWords_lt {} _ c1_imemWords_le i hi⟩
  obtain ⟨im2, him2⟩ : ∃ m : Imem, ImemMatchesImage m baoweb_2k1p_768_c2 :=
    ⟨({} : Imem).loadWords 0#10 (imemWordsOfImage baoweb_2k1p_768_c2),
     fun i hi => readWord_loadWords_lt {} _ c2_imemWords_le i hi⟩
  let cR : BioCoreState := { pc := 0#32, trapped := false, pendingWb := none }
  let flt0 : FilterConfig := { sh3.filter with memGutter := 0#32 }
  let sys₀ : BioSystem :=
    { cores := ⟨cR, cR, cR, c3⟩
      coreEnabled := ⟨true, true, true, true⟩
      shared :=
        { sh3 with
          fifos := ⟨{}, {}, {}, sh3.fifos.get 3⟩
          fifoEvents := baoweb2k1pDefaultEvCfg
          imems := ⟨im0, im1, im2, sh3.imems.get 3⟩
          filter := flt0 } }
  have hReady : BaoWeb2k1pReady sys₀ := by
    refine ⟨fun c hc => ?_, ⟨him0, him1, him2⟩, baoweb2k1pDefaultEvCfg_ok, fun f hf => ?_⟩
    · rcases c with ⟨n, hn⟩
      match n, hn with
      | 0, _ | 1, _ | 2, _ => exact ⟨rfl, rfl, rfl, rfl⟩
      | 3, _ => exact absurd rfl hc
    · rcases f with ⟨n, hn⟩
      match n, hn with
      | 0, _ | 1, _ | 2, _ => rfl
      | 3, _ => exact absurd rfl hf
  have hFiltZero : ∀ (r : FilterRange) (page : BitVec 20), r.length = 0#20 →
      filterRangeMatches r page = false := fun r page h0 => by
    unfold filterRangeMatches
    rw [h0]
    have hlt21 : (BitVec.ofNat 21 0xFFFFF).ult (r.base.zeroExtend 21 + (0#20).zeroExtend 21) =
        false := by
      rw [BitVec.ult_eq_decide]
      simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      have hrb := r.base.isLt
      exact decide_eq_false (by omega)
    have hsum : (r.base.zeroExtend 21 + (0#20).zeroExtend 21).truncate 20 = r.base := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
      have hrb := r.base.isLt
      omega
    dsimp only
    rw [hlt21]
    simp only [Bool.false_eq_true, ↓reduceIte, hsum]
    rw [BitVec.ult_eq_decide]
    by_cases hlt : page.toNat < r.base.toNat <;> simp [hlt]
  have hProt : FilterProtectsWord sys₀.shared.filter baowebProtectedExtWidx := by
    rcases hflt3 with ⟨hdis, hbase, _, hlen, hr1, hr2, hr3, hpg⟩
    refine ⟨hdis, ?_, hFiltZero _ _ hr1, hFiltZero _ _ hr2, hFiltZero _ _ hr3, ?_, ?_⟩
    · unfold filterRangeMatches
      have hp : (baowebProtectedExtWidx.extractLsb' 10 20).toNat = 0x60000 := by decide
      have hlt21 : (BitVec.ofNat 21 0xFFFFF).ult
          (sh3.filter.r0.base.zeroExtend 21 + sh3.filter.r0.length.zeroExtend 21) = false := by
        rw [BitVec.ult_eq_decide, hbase]
        simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        exact decide_eq_false (by omega)
      dsimp only [sys₀, flt0]
      rw [hlt21]
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_false_iff]
      right
      rw [BitVec.ult_eq_decide, hbase]
      simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, hp]
      exact decide_eq_false (by omega)
    · change baowebProtectedExtWidx ≠ sh3.filter.periGutter.extractLsb' 2 30
      rw [hpg]; decide
    · change baowebProtectedExtWidx ≠ (0#32).extractLsb' 2 30
      decide
  exact ⟨sys₀, hReady, rfl, hnt3, hnp3, hpc3, him3, hflt3, hProt,
    baoweb2k1pDefaultEvCfg_ok.2.2.2.2.2.2,
    hcmd, hack, hop, hptr, hnum, hf0, hf1, hkey, hbuf, hdma⟩

private theorem imemWordsOfImage_getD0_eq (img : BioCryptoImage)
    (h : img.textHalfwords.take 2 = [0x1137#16, 0x0000#16]) :
    (imemWordsOfImage img).getD 0 0#32 = 0x00001137#32 := by
  obtain ⟨rest, hsp⟩ : ∃ rest, img.textHalfwords = 0x1137#16 :: 0x0000#16 :: rest :=
    ⟨img.textHalfwords.drop 2, by
      simpa [h] using (List.take_append_drop 2 img.textHalfwords).symm⟩
  rw [imemWordsOfImage, hsp, packHalfwordsToWords32, List.cons_append, List.getD_cons_zero]
  rfl

private theorem baoweb_word0_lui_sp :
    (imemWordsOfImage baoweb_2k1p_768_c0).getD 0 0#32 = 0x00001137#32 ∧
    (imemWordsOfImage baoweb_2k1p_768_c1).getD 0 0#32 = 0x00001137#32 ∧
    (imemWordsOfImage baoweb_2k1p_768_c2).getD 0 0#32 = 0x00001137#32 :=
  ⟨imemWordsOfImage_getD0_eq _ (by decide),
   imemWordsOfImage_getD0_eq _ (by decide),
   imemWordsOfImage_getD0_eq _ (by decide)⟩

private theorem confined012_of_pc0_lui_sp {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0#32)
    (hw : (sh.imems.get cid).readWord 0#10 = 0x00001137#32) :
    Core012ConfinedAt cid c sh ∧ NoQuantumAccess cid c sh := by
  have hpc0 : c.pc &&& ~~~1#32 = 0#32 := by rw [hpc]; rfl
  have hf1 : bioFetchHalf cid sh 0#32 = 0x1137#16 := by
    simp [bioFetchHalf, bioReadHalf, bioReadWord32, routeAddr, hw]
  have hf2 : bioFetchWord32 cid sh 0#32 = 0x00001137#32 := by
    simp [bioFetchWord32, bioReadHalf, bioReadWord32, routeAddr, hw]
  have hdec : bioDecode 0x1137#16 0x00001137#32 =
      some ⟨⟨.LUI .x2 (.int64 1)⟩, 4, .x0, .x0, true, false, some .x2⟩ := rfl
  refine ⟨?_, ?_⟩
  · unfold Core012ConfinedAt
    simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hpc0, hf1, hf2, hdec]
    refine ⟨rfl, rfl, rfl, by decide, by decide, by decide, by decide,
      fun rd hEq => by cases hEq; decide, fun clk a ha => ?_⟩
    unfold bioStepMemAddr? at ha
    simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hpc0, hf1, hf2, hdec] at ha
    cases ha
  · unfold NoQuantumAccess isWaitingQuantum stepCore
    simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hpc0, hf1, hf2, hdec]
    rfl

private theorem baoweb_imems_pc0_confined012 {sys : BioSystem}
    (hIm : BaoWeb2k1pImemsLoaded sys.shared.imems)
    (hPc : ∀ c : CoreId, c ≠ 3 →
      (sys.cores.get c).trapped = false ∧ (sys.cores.get c).pendingWb = none ∧
      (sys.cores.get c).pc = 0#32) :
    ∀ c : CoreId, c ≠ 3 →
      Core012ConfinedAt c (sys.cores.get c) sys.shared ∧
      (sys.coreEnabled.get c = true → NoQuantumAccess c (sys.cores.get c) sys.shared) := by
  intro c hc
  have hP := hPc c hc
  rcases hIm with ⟨h0, h1, h2⟩
  rcases c with ⟨n, hn⟩
  match n, hn with
  | 0, _ =>
    have hw : (sys.shared.imems.get 0).readWord 0#10 = 0x00001137#32 := by
      have hi : 0 < (imemWordsOfImage baoweb_2k1p_768_c0).length := by rw [c0_imemWords_len]; decide
      have h := h0 0 hi
      rw [show (imemWordsOfImage baoweb_2k1p_768_c0)[0]'hi =
          (imemWordsOfImage baoweb_2k1p_768_c0).getD 0 0#32 by simp [List.getD, hi]] at h
      exact h.trans baoweb_word0_lui_sp.1
    have h := confined012_of_pc0_lui_sp hP.1 hP.2.1 hP.2.2 hw
    exact ⟨h.1, fun _ => h.2⟩
  | 1, _ =>
    have hw : (sys.shared.imems.get 1).readWord 0#10 = 0x00001137#32 := by
      have hi : 0 < (imemWordsOfImage baoweb_2k1p_768_c1).length := by rw [c1_imemWords_len]; decide
      have h := h1 0 hi
      rw [show (imemWordsOfImage baoweb_2k1p_768_c1)[0]'hi =
          (imemWordsOfImage baoweb_2k1p_768_c1).getD 0 0#32 by simp [List.getD, hi]] at h
      exact h.trans baoweb_word0_lui_sp.2.1
    have h := confined012_of_pc0_lui_sp hP.1 hP.2.1 hP.2.2 hw
    exact ⟨h.1, fun _ => h.2⟩
  | 2, _ =>
    have hw : (sys.shared.imems.get 2).readWord 0#10 = 0x00001137#32 := by
      have hi : 0 < (imemWordsOfImage baoweb_2k1p_768_c2).length := by rw [c2_imemWords_len]; decide
      have h := h2 0 hi
      rw [show (imemWordsOfImage baoweb_2k1p_768_c2)[0]'hi =
          (imemWordsOfImage baoweb_2k1p_768_c2).getD 0 0#32 by simp [List.getD, hi]] at h
      exact h.trans baoweb_word0_lui_sp.2.2
    have h := confined012_of_pc0_lui_sp hP.1 hP.2.1 hP.2.2 hw
    exact ⟨h.1, fun _ => h.2⟩
  | 3, _ => exact absurd rfl hc

private theorem trace012Confined_cons {en3 : Bool} {s0 s1 : BioSystem} {ev : BioEvent}
    {rest : List BioEvent} (hStep : (stepSystem s0 ev).1 = s1)
    (hev : isEvent012 en3 ev = true)
    (hConf : ∀ c : CoreId, c ≠ 3 →
      Core012ConfinedAt c (s0.cores.get c) s0.shared ∧
      (s0.coreEnabled.get c = true → NoQuantumAccess c (s0.cores.get c) s0.shared))
    (hRest : Trace012Confined en3 s1 rest) :
    Trace012Confined en3 s0 (ev :: rest) :=
  ⟨hev, hConf, hStep.symm ▸ hRest⟩

/-- **Concrete Non-Vacuous Step-Level `3+1` Interleaving Witness
(`baoweb_2k1p_3plus1_step_interleave_witness`):**
On the REAL 4-binary system (`baoweb_2k1p_768_c{0,1,2}` ⊗ `ghash_shoup22_dma_c3`), interleaves
`baoweb2k1pReloadEvs` step-by-step with the REAL 5-step Core `3` `ghash_shoup22_dma_c3` `_start`
boot and invokes `baoweb_ghash_3plus1_trace_projection` + `threePlusOne_filter_isolation`
non-vacuously! -/
theorem baoweb_2k1p_3plus1_step_interleave_witness :
    ∃ (sys₀ : BioSystem) (evs : List BioEvent),
      BaoWeb2k1pReady sys₀ ∧
      (∀ ev ∈ evs, IsCertifiedBaoWebGhashEvent ev) ∧
      Trace012Confined true sys₀ (project012 true evs) ∧
      Trace3Confined sys₀ (project3 evs) ∧
      let sf := runTrace sys₀ evs
      BaoWeb2k1pReady sf ∧
      GhashCore3PollReady (sf.cores.get 3) sf.shared 0#32 0#32 ∧
      (∀ c : CoreId, c ≠ 3 → bioObsTrace c sys₀ evs = bioObsTrace c sys₀ (project012 true evs)) ∧
      bioObsTrace 3 sys₀ evs = bioObsTrace 3 sys₀ (project3 evs) ∧
      sf.shared.extMem.readWord baowebProtectedExtWidx =
        sys₀.shared.extMem.readWord baowebProtectedExtWidx := by
  obtain ⟨sys₀, hReady, hen3, hnt3, hnp3, hpc3, him3, hflt3, hProt, hDisj, _⟩ :=
    baoweb_2k1p_3plus1_init_exists
  let rEvs := baoweb2k1pReloadEvs
  let bClks : List (BitVec 30) := [0#30, 1#30, 2#30, 3#30, 4#30]
  let bEvs := bClks.map fun clk => BioEvent.coreStep 3 clk
  let evs : List BioEvent :=
    [ .host (.setCoreCtrl 0b1000#4 0b0111#4), .coreStep 3 0#30,
      .host (.loadImem 0 0#10 (imemWordsOfImage baoweb_2k1p_768_c0)), .coreStep 3 1#30,
      .host (.loadImem 1 0#10 (imemWordsOfImage baoweb_2k1p_768_c1)), .coreStep 3 2#30,
      .host (.loadImem 2 0#10 (imemWordsOfImage baoweb_2k1p_768_c2)), .coreStep 3 3#30,
      .host (.setCoreCtrl 0b1111#4 0b0000#4), .coreStep 3 4#30 ]
  have hProj0 : project012 true evs = rEvs := rfl
  have hProj3 : project3 evs = bEvs := rfl
  have hCert : ∀ ev ∈ evs, IsCertifiedBaoWebGhashEvent ev := by
    intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide⟩
    · trivial
    · exact ⟨by decide, rfl, rfl⟩
    · trivial
    · exact ⟨by decide, rfl, rfl⟩
    · trivial
    · exact ⟨by decide, rfl, rfl⟩
    · trivial
    · exact ⟨by decide, by decide⟩
    · trivial
  have hEv31 : ∀ ev ∈ evs, IsEvent3Plus1 true ev :=
    fun ev hev => isCertifiedBaoWebGhashEvent_is3Plus1 (hCert ev hev)
  have hBoot := ghash_c3_boot_bioSystemSteps_confined bClks rfl hen3 hnt3 hnp3 hpc3 him3 hflt3
  have hTc3 : Trace3Confined sys₀ (project3 evs) := hProj3 ▸ hBoot.2.2.1
  have hRel := baoweb2k1pReloadEvs_preserves_core3_and_readies_012 hen3 hReady.2.2.1
  have hTc0 : Trace012Confined true sys₀ (project012 true evs) := by
    rw [hProj0]
    dsimp only [rEvs, baoweb2k1pReloadEvs, hostReload012Evs]
    have hLoadImem : ∀ (s : BioSystem) (cid : CoreId) (img : BioCryptoImage)
        (hle : (imemWordsOfImage img).length ≤ 1024),
        s.coreEnabled.get cid = false →
        let s' := (stepSystem s (.host (.loadImem cid 0#10 (imemWordsOfImage img)))).1
        s'.cores = s.cores ∧ s'.coreEnabled = s.coreEnabled ∧
        ImemMatchesImage (s'.shared.imems.get cid) img ∧
        (∀ o : CoreId, o ≠ cid → s'.shared.imems.get o = s.shared.imems.get o) := by
      intro s cid img hle hdis
      refine ⟨by simp [stepSystem, applyHostAction, hdis],
        by simp [stepSystem, applyHostAction, hdis], ?_, fun o ho => ?_⟩
      · intro i hi
        simp only [stepSystem, applyHostAction, hdis, Bool.false_eq_true, ↓reduceIte,
          Vec4.get_set_same]
        exact readWord_loadWords_lt _ _ hle i hi
      · simp [stepSystem, applyHostAction, hdis, Vec4.get_set_of_ne _ ho.symm]
    obtain ⟨s1, hs1⟩ : ∃ x, (stepSystem sys₀ (.host (.setCoreCtrl 0b1000#4 0b0111#4))).1 = x :=
      ⟨_, rfl⟩
    obtain ⟨s2, hs2⟩ : ∃ x,
        (stepSystem s1 (.host (.loadImem 0 0#10 (imemWordsOfImage baoweb_2k1p_768_c0)))).1 = x :=
      ⟨_, rfl⟩
    obtain ⟨s3, hs3⟩ : ∃ x,
        (stepSystem s2 (.host (.loadImem 1 0#10 (imemWordsOfImage baoweb_2k1p_768_c1)))).1 = x :=
      ⟨_, rfl⟩
    obtain ⟨s4, hs4⟩ : ∃ x,
        (stepSystem s3 (.host (.loadImem 2 0#10 (imemWordsOfImage baoweb_2k1p_768_c2)))).1 = x :=
      ⟨_, rfl⟩
    obtain ⟨s5, hs5⟩ : ∃ x, (stepSystem s4 (.host (.setCoreCtrl 0b1111#4 0b0000#4))).1 = x :=
      ⟨_, rfl⟩
    have hPc1 : ∀ c : CoreId, c ≠ 3 →
        s1.coreEnabled.get c = false ∧ (s1.cores.get c).trapped = false ∧
        (s1.cores.get c).pendingWb = none ∧ (s1.cores.get c).pc = 0#32 := fun c hc => by
      rw [← hs1]
      rcases c with ⟨n, hn⟩
      match n, hn with
      | 0, _ | 1, _ | 2, _ => exact ⟨rfl, rfl, rfl, rfl⟩
      | 3, _ => exact absurd rfl hc
    have hIm1 : BaoWeb2k1pImemsLoaded s1.shared.imems := by rw [← hs1]; exact hReady.2.1
    have hL0 := hLoadImem s1 0 baoweb_2k1p_768_c0 c0_imemWords_le (hPc1 0 (by decide)).1
    rw [hs2] at hL0
    have hIm2 : BaoWeb2k1pImemsLoaded s2.shared.imems :=
      ⟨hL0.2.2.1, hL0.2.2.2 1 (by decide) ▸ hIm1.2.1, hL0.2.2.2 2 (by decide) ▸ hIm1.2.2⟩
    have hPc2 : ∀ c : CoreId, c ≠ 3 →
        (s2.cores.get c).trapped = false ∧ (s2.cores.get c).pendingWb = none ∧
        (s2.cores.get c).pc = 0#32 := fun c hc => by rw [hL0.1]; exact (hPc1 c hc).2
    have hL1 := hLoadImem s2 1 baoweb_2k1p_768_c1 c1_imemWords_le
      (by rw [hL0.2.1]; exact (hPc1 1 (by decide)).1)
    rw [hs3] at hL1
    have hIm3 : BaoWeb2k1pImemsLoaded s3.shared.imems :=
      ⟨hL1.2.2.2 0 (by decide) ▸ hIm2.1, hL1.2.2.1, hL1.2.2.2 2 (by decide) ▸ hIm2.2.2⟩
    have hPc3 : ∀ c : CoreId, c ≠ 3 →
        (s3.cores.get c).trapped = false ∧ (s3.cores.get c).pendingWb = none ∧
        (s3.cores.get c).pc = 0#32 := fun c hc => by rw [hL1.1]; exact hPc2 c hc
    have hL2 := hLoadImem s3 2 baoweb_2k1p_768_c2 c2_imemWords_le
      (by rw [hL1.2.1, hL0.2.1]; exact (hPc1 2 (by decide)).1)
    rw [hs4] at hL2
    have hIm4 : BaoWeb2k1pImemsLoaded s4.shared.imems :=
      ⟨hL2.2.2.2 0 (by decide) ▸ hIm3.1, hL2.2.2.2 1 (by decide) ▸ hIm3.2.1, hL2.2.2.1⟩
    have hPc4 : ∀ c : CoreId, c ≠ 3 →
        (s4.cores.get c).trapped = false ∧ (s4.cores.get c).pendingWb = none ∧
        (s4.cores.get c).pc = 0#32 := fun c hc => by rw [hL2.1]; exact hPc3 c hc
    have hIm5 : BaoWeb2k1pImemsLoaded s5.shared.imems := by rw [← hs5]; exact hIm4
    have hPc5 : ∀ c : CoreId, c ≠ 3 →
        (s5.cores.get c).trapped = false ∧ (s5.cores.get c).pendingWb = none ∧
        (s5.cores.get c).pc = 0#32 := fun c hc => by
      rw [← hs5]
      rcases c with ⟨n, hn⟩
      match n, hn with
      | 0, _ => exact hPc4 0 (by decide)
      | 1, _ => exact hPc4 1 (by decide)
      | 2, _ => exact hPc4 2 (by decide)
      | 3, _ => exact absurd rfl hc
    exact
      trace012Confined_cons hs1 (by decide)
        (baoweb_imems_pc0_confined012 hReady.2.1 (fun c hc => (hReady.1 c hc).2)) <|
      trace012Confined_cons hs2 (by decide)
        (baoweb_imems_pc0_confined012 hIm1 (fun c hc => (hPc1 c hc).2)) <|
      trace012Confined_cons hs3 (by decide) (baoweb_imems_pc0_confined012 hIm2 hPc2) <|
      trace012Confined_cons hs4 (by decide) (baoweb_imems_pc0_confined012 hIm3 hPc3) <|
      trace012Confined_cons hs5 (by decide) (baoweb_imems_pc0_confined012 hIm4 hPc4)
        (baoweb_imems_pc0_confined012 hIm5 hPc5)
  have hPr := baoweb_ghash_3plus1_trace_projection sys₀ evs hen3 hDisj hEv31 hTc0 hTc3
  have hNoExt : ∀ ev ∈ evs, EventPreservesProtectedExtWord baowebProtectedExtWidx ev := by
    intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  have hFltIso := threePlusOne_filter_isolation sys₀ evs baowebProtectedExtWidx hProt hNoExt
  exact ⟨sys₀, evs, hReady, hCert, hTc0, hTc3,
    baoWeb2k1pReady_of_eq012 hPr.1.symm (hProj0 ▸ hRel.2.2),
    ghashCore3PollReady_of_eq3 hPr.2.1.symm (hProj3 ▸ hBoot.2.2.2.1),
    hPr.2.2.1, hPr.2.2.2.1, hFltIso.1⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
