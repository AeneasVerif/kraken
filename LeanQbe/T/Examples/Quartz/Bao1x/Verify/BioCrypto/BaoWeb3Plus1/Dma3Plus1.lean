/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1.Dma3Plus1Core

/-!
# Reusable BaoWeb `3+1` DMA-Mailbox Composer (`BaoWeb3Plus1.Dma3Plus1`)

High-level composition theorems built atop `Dma3Plus1Core` and `KrakenKit.StaticThreePlusOne`
(zero Kraken TCB types in any exported signature):
1. `dma3Plus1_hw_contention_free` (`PriorityDemuxRaceFree` + `FifoSingleWriterReaderFree` across
   all 4 cores and all 4 FIFOs).
2. `dma3Plus1_bioBdmaObsTrace_eq`, `dma3Plus1_corePcTrace_eq`, `dma3Plus1_universal_ct_compose`
   (universal-schedule 4-core `(pc, bdmaBusAddr?, status)` and `corePcTrace` noninterference).
3. `DmaClusterLivenessSpec012`, `DmaClusterLivenessSpec3`, `dma3Plus1_coreFair_liveness_compose`
   (joint `AllCoresFair` fair termination via `KrakenKit.coreFair_leadsTo_of_kahn_progress`),
   `StepDma3Plus1`, `dma3Plus1_safely_compose`.
4. `dmaHostReload012Evs_preserves_3` and `DmaPersistentCore3Spec` /
   `dmaPersistentCore3_multiJob_sound`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

/-! ## 1. Hardware Contention-Freedom (`PriorityDemuxRaceFree` + `FifoSingleWriterReaderFree`) -/

private theorem dmaCore3_not_writesEvSet {sys : BioSystem}
    (hc3 : DmaCore3ConfinedAt (sys.cores.get 3) sys.shared) : ¬ CoreWritesEvSet 3 sys := by
  intro ⟨_, ht, hw⟩
  unfold DmaCore3ConfinedAt at hc3
  simp only [ht, Bool.false_eq_true, ↓reduceIte] at hc3
  cases hpw : (sys.cores.get 3).pendingWb with
  | some wb =>
    simp only [hpw] at hc3 hw
    exact hc3.2.2.2.2.2.2.2.2.2.1 hw
  | none =>
    simp only [hpw] at hc3 hw
    cases hdec : bioDecode (bioFetchHalf 3 sys.shared ((sys.cores.get 3).pc &&& ~~~1#32))
        (bioFetchWord32 3 sys.shared ((sys.cores.get 3).pc &&& ~~~1#32)) with
    | none => simp only [hdec] at hw
    | some d =>
      simp only [hdec] at hc3 hw
      exact (hc3.2.2.1 .x28 hw).2.2.2.2.2.2.2.2.2.1 rfl

private theorem dmaCore3_not_writesEvClr {sys : BioSystem}
    (hc3 : DmaCore3ConfinedAt (sys.cores.get 3) sys.shared) : ¬ CoreWritesEvClr 3 sys := by
  intro ⟨_, ht, hw⟩
  unfold DmaCore3ConfinedAt at hc3
  simp only [ht, Bool.false_eq_true, ↓reduceIte] at hc3
  cases hpw : (sys.cores.get 3).pendingWb with
  | some wb =>
    simp only [hpw] at hc3 hw
    exact hc3.2.2.2.2.2.2.2.2.2.2 hw
  | none =>
    simp only [hpw] at hc3 hw
    cases hdec : bioDecode (bioFetchHalf 3 sys.shared ((sys.cores.get 3).pc &&& ~~~1#32))
        (bioFetchWord32 3 sys.shared ((sys.cores.get 3).pc &&& ~~~1#32)) with
    | none => simp only [hdec] at hw
    | some d =>
      simp only [hdec] at hc3 hw
      exact (hc3.2.2.1 .x29 hw).2.2.2.2.2.2.2.2.2.2 rfl

private theorem dmaCore3_not_writesFifo {fid : FifoId} {sys : BioSystem}
    (hc3 : DmaCore3ConfinedAt (sys.cores.get 3) sys.shared) : ¬ CoreWritesFifo 3 fid sys := by
  intro ⟨_, ht, hw⟩
  unfold DmaCore3ConfinedAt at hc3
  simp only [ht, Bool.false_eq_true, ↓reduceIte] at hc3
  have hBad : ∀ rd : Kraken.RISCV.Reg,
      rd ≠ .x16 → rd ≠ .x17 → rd ≠ .x18 → rd ≠ .x19 → regToFifo? rd ≠ some fid := by
    intro rd h16 h17 h18 h19 heq
    cases rd with
    | x16 => exact h16 rfl
    | x17 => exact h17 rfl
    | x18 => exact h18 rfl
    | x19 => exact h19 rfl
    | _ => simp [regToFifo?] at heq
  cases hpw : (sys.cores.get 3).pendingWb with
  | some wb =>
    simp only [hpw] at hc3 hw
    exact hBad wb.rd hc3.1 hc3.2.1 hc3.2.2.1 hc3.2.2.2.1 hw
  | none =>
    simp only [hpw] at hc3 hw
    cases hdec : bioDecode (bioFetchHalf 3 sys.shared ((sys.cores.get 3).pc &&& ~~~1#32))
        (bioFetchWord32 3 sys.shared ((sys.cores.get 3).pc &&& ~~~1#32)) with
    | none => simp only [hdec] at hw
    | some d =>
      simp only [hdec] at hc3 hw
      cases hrd : d.rd with
      | none => simp only [hrd] at hw
      | some rd =>
        simp only [hrd] at hw
        have hk := hc3.2.2.1 rd hrd
        exact hBad rd hk.1 hk.2.1 hk.2.2.1 hk.2.2.2.1 hw

private theorem dmaCore3_not_readsFifo {fid : FifoId} {sys : BioSystem}
    (hc3 : DmaCore3ConfinedAt (sys.cores.get 3) sys.shared) : ¬ CoreReadsFifo 3 fid sys := by
  intro ⟨_, ht, hpw, hr⟩
  unfold DmaCore3ConfinedAt at hc3
  simp only [ht, Bool.false_eq_true, ↓reduceIte, hpw] at hc3
  cases hdec : bioDecode (bioFetchHalf 3 sys.shared ((sys.cores.get 3).pc &&& ~~~1#32))
      (bioFetchWord32 3 sys.shared ((sys.cores.get 3).pc &&& ~~~1#32)) with
  | none => simp only [hdec] at hr
  | some d =>
    simp only [hdec] at hc3 hr
    change (bioFifoRdMask d).getLsbD fid.val = true at hr
    rw [hc3.1] at hr
    simp at hr

/-- **Global BaoWeb `3+1` DMA-Mailbox Hardware Contention-Freedom
(`dma3Plus1_hw_contention_free`):**
Lifts Cluster `012`'s `PriorityDemuxRaceFree` (`x28`/`x29`) and 4-FIFO (`0..3`) single-writer /
single-reader discipline to ALL 4 cores and ALL 4 FIFOs because Core `3` touches ZERO FIFOs and
ZERO events (`DmaCore3ConfinedAt`). -/
theorem dma3Plus1_hw_contention_free {en3 : Bool} (spec : DmaThreePlusOneSpec en3)
    (hDemux012 : ∀ s, spec.Inv012 s →
      (∀ c₁ c₂, c₁ ≠ 3 → c₂ ≠ 3 → CoreWritesEvSet c₁ s → CoreWritesEvSet c₂ s → c₁ = c₂) ∧
      (∀ c₁ c₂, c₁ ≠ 3 → c₂ ≠ 3 → CoreWritesEvClr c₁ s → CoreWritesEvClr c₂ s → c₁ = c₂))
    (hFifo012 : ∀ s, spec.Inv012 s → ∀ f : FifoId,
      (∀ c₁ c₂, c₁ ≠ 3 → c₂ ≠ 3 → CoreWritesFifo c₁ f s → CoreWritesFifo c₂ f s → c₁ = c₂) ∧
      (∀ c₁ c₂, c₁ ≠ 3 → c₂ ≠ 3 → CoreReadsFifo c₁ f s → CoreReadsFifo c₂ f s → c₁ = c₂)) :
    PriorityDemuxRaceFree (fun s => spec.Inv012 s ∧ spec.Inv3 s)
      CoreWritesEvSet CoreWritesEvClr ∧
    FifoSingleWriterReaderFree (fun s => spec.Inv012 s ∧ spec.Inv3 s) := by
  refine ⟨fun s ⟨h0, h3⟩ => ⟨fun c₁ c₂ hw1 hw2 => ?_, fun c₁ c₂ hw1 hw2 => ?_⟩,
    fun s ⟨h0, h3⟩ fid => ⟨fun c₁ c₂ hw1 hw2 => ?_, fun c₁ c₂ hr1 hr2 => ?_⟩⟩
  · by_cases h1 : c₁ = 3
    · subst h1
      exact absurd hw1 (dmaCore3_not_writesEvSet (spec.inv3_confined s h3).1)
    · by_cases h2 : c₂ = 3
      · subst h2
        exact absurd hw2 (dmaCore3_not_writesEvSet (spec.inv3_confined s h3).1)
      · exact (hDemux012 s h0).1 c₁ c₂ h1 h2 hw1 hw2
  · by_cases h1 : c₁ = 3
    · subst h1
      exact absurd hw1 (dmaCore3_not_writesEvClr (spec.inv3_confined s h3).1)
    · by_cases h2 : c₂ = 3
      · subst h2
        exact absurd hw2 (dmaCore3_not_writesEvClr (spec.inv3_confined s h3).1)
      · exact (hDemux012 s h0).2 c₁ c₂ h1 h2 hw1 hw2
  · by_cases h1 : c₁ = 3
    · subst h1
      exact absurd hw1 (dmaCore3_not_writesFifo (spec.inv3_confined s h3).1)
    · by_cases h2 : c₂ = 3
      · subst h2
        exact absurd hw2 (dmaCore3_not_writesFifo (spec.inv3_confined s h3).1)
      · exact (hFifo012 s h0 fid).1 c₁ c₂ h1 h2 hw1 hw2
  · by_cases h1 : c₁ = 3
    · subst h1
      exact absurd hr1 (dmaCore3_not_readsFifo (spec.inv3_confined s h3).1)
    · by_cases h2 : c₂ = 3
      · subst h2
        exact absurd hr2 (dmaCore3_not_readsFifo (spec.inv3_confined s h3).1)
      · exact (hFifo012 s h0 fid).2 c₁ c₂ h1 h2 hr1 hr2

/-! ## 2. Universal-Schedule `(pc, bdmaBusAddr?, status)` CT Composition -/

/-- Exact per-core `(pc, bdmaBusAddr?, status)` observation trace projection under arbitrary
`3+1` DMA-mailbox interleaving. -/
theorem dma3Plus1_bioBdmaObsTrace_eq {en3 : Bool} (spec : DmaThreePlusOneSpec en3)
    (sys0 : BioSystem) (evs : List BioEvent)
    (hI0 : spec.Inv012 sys0) (hI3 : spec.Inv3 sys0)
    (hen3 : sys0.coreEnabled.get 3 = en3)
    (hevs : ∀ ev ∈ evs, spec.IsSpecEvent ev) :
    (∀ c : CoreId, c ≠ 3 → bioBdmaObsTrace c sys0 evs =
      bioBdmaObsTrace c sys0 (projectDma012 en3 evs)) ∧
    bioBdmaObsTrace 3 sys0 evs = bioBdmaObsTrace 3 sys0 (projectDma3 evs) := by
  suffices hGen : ∀ (es : List BioEvent) (s s012 s3 : BioSystem),
      (∀ ev ∈ es, spec.IsSpecEvent ev) →
      DmaStateEq012 s s012 → DmaStateEq3 s s3 →
      spec.Inv012 s → spec.Inv3 s → s.coreEnabled.get 3 = en3 →
      (∀ c : CoreId, c ≠ 3 → bioBdmaObsTrace c s es =
        bioBdmaObsTrace c s012 (projectDma012 en3 es)) ∧
      bioBdmaObsTrace 3 s es = bioBdmaObsTrace 3 s3 (projectDma3 es) from
    hGen evs sys0 sys0 sys0 hevs (.refl sys0) (.refl sys0) hI0 hI3 hen3
  intro es
  induction es with
  | nil =>
    intro _ _ _ _ _ _ _ _ _
    exact ⟨fun _ _ => rfl, rfl⟩
  | cons ev rest ih =>
    intro s s012 s3 hes h012 h3 hi0 hi3 he
    have hEv := hes ev (List.mem_cons_self ..)
    have hRest := fun e h => hes e (List.mem_cons_of_mem _ h)
    rcases hEv with h1ok | h2ok | hN
    · have h1 := spec.ev012_sub ev h1ok
      have hNot3 : isDmaEvent3 ev = false :=
        Bool.eq_false_iff.mpr fun h => isDmaEvent012_isDmaEvent3_disjoint en3 ev ⟨h1, h⟩
      obtain ⟨hEq012', hFr3, he', _, _, _⟩ :=
        stepSystem_dmaEvent012_frame_congr h1 h012 he fun cid clk hEq => by
          have hc3 : cid ≠ 3 := by
            subst hEq
            simpa [isDmaEvent012] using h1
          exact (spec.inv012_confined s hi0 cid hc3).1
      obtain ⟨ih0, ih3⟩ := ih (stepSystem s ev).1 (stepSystem s012 ev).1 s3 hRest hEq012'
        (hFr3.symm.trans h3) (spec.inv012_step s ev hi0 h1ok he) (spec.inv3_eq s _ hFr3 hi3) he'
      refine ⟨fun c hc => ?_, ?_⟩
      · cases ev with
        | coreStep cid clk =>
          have hcid3 : cid ≠ 3 := by simpa [isDmaEvent012] using h1
          simp only [bioBdmaObsTrace, projectDma012, List.filter_cons, h1, ↓reduceIte]
          by_cases hcc : cid = c
          · subst hcc
            have hObs := ((spec.inv012_confined s hi0 cid hcid3).1 s012 clk h012).2.1
            simp only [beq_self_eq_true, ↓reduceIte, hObs, ih0 cid hcid3]
            rfl
          · have hbf : (cid == c) = false := beq_eq_false_iff_ne.mpr hcc
            simp only [hbf, Bool.false_eq_true, ↓reduceIte, ih0 c hc]
            rfl
        | _ => simpa [bioBdmaObsTrace, projectDma012, List.filter_cons, h1] using ih0 c hc
      · cases ev with
        | coreStep cid clk =>
          have hcid3 : cid ≠ 3 := by simpa [isDmaEvent012] using h1
          have hbf : (cid == 3) = false := beq_eq_false_iff_ne.mpr hcid3
          simpa [bioBdmaObsTrace, projectDma3, List.filter_cons, hNot3, hbf] using ih3
        | _ => simpa [bioBdmaObsTrace, projectDma3, List.filter_cons, hNot3] using ih3
    · have h2 := spec.ev3_sub ev h2ok
      have hNot012 : isDmaEvent012 en3 ev = false :=
        Bool.eq_false_iff.mpr fun h => isDmaEvent012_isDmaEvent3_disjoint en3 ev ⟨h, h2⟩
      obtain ⟨hEq3', hFr012, he', _, _, _⟩ :=
        stepSystem_dmaEvent3_frame_congr h2 h3 fun _ _ => (spec.inv3_confined s hi3).1
      obtain ⟨ih0, ih3⟩ := ih (stepSystem s ev).1 s012 (stepSystem s3 ev).1 hRest
        (hFr012.symm.trans h012) hEq3' (spec.inv012_eq s _ hFr012 hi0)
        (spec.inv3_step s ev hi3 h2ok) (he'.trans he)
      refine ⟨fun c hc => ?_, ?_⟩
      · cases ev with
        | coreStep cid clk =>
          have hcid3 : cid = 3 := by simpa [isDmaEvent3] using h2
          subst hcid3
          have hbf : ((3 : CoreId) == c) = false := beq_eq_false_iff_ne.mpr hc.symm
          simpa [bioBdmaObsTrace, projectDma012, List.filter_cons, hNot012, hbf] using ih0 c hc
        | _ => simpa [bioBdmaObsTrace, projectDma012, List.filter_cons, hNot012] using ih0 c hc
      · cases ev with
        | coreStep cid clk =>
          have hcid3 : cid = 3 := by simpa [isDmaEvent3] using h2
          subst hcid3
          have hObs := (stepCore_dma3_confined clk h3 (spec.inv3_confined s hi3).1).2.1
          simp only [bioBdmaObsTrace, projectDma3, List.filter_cons, h2, ↓reduceIte,
            beq_self_eq_true, hObs, ih3]
        | _ => simpa [bioBdmaObsTrace, projectDma3, List.filter_cons, h2] using ih3
    · have hNot012 : isDmaEvent012 en3 ev = false := by
        cases ev <;> simp_all [isEventNeutral, isDmaEvent012]
      have hNot3 : isDmaEvent3 ev = false := by
        cases ev <;> simp_all [isEventNeutral, isDmaEvent3]
      obtain ⟨hFr012, hFr3⟩ := stepSystem_dmaNeutral_frame spec hN hi0 hi3
      obtain ⟨ih0, ih3⟩ := ih (stepSystem s ev).1 s012 s3 hRest (hFr012.symm.trans h012)
        (hFr3.symm.trans h3) (spec.inv012_eq s _ hFr012 hi0) (spec.inv3_eq s _ hFr3 hi3)
        (hFr3.2.1.symm.trans he)
      cases ev with
      | pinChange _ | quantumTick _ _ =>
        refine ⟨fun c hc => ?_, ?_⟩
        · simpa [bioBdmaObsTrace, projectDma012, List.filter_cons, hNot012] using ih0 c hc
        · simpa [bioBdmaObsTrace, projectDma3, List.filter_cons, hNot3] using ih3
      | _ => simp [isEventNeutral] at hN

/-- Exact per-core `corePcTrace` composition across all 4 cores under arbitrary `3+1` DMA
interleaving. -/
theorem dma3Plus1_corePcTrace_eq {en3 : Bool} (spec : DmaThreePlusOneSpec en3)
    (sA sB : BioSystem) (evs : List BioEvent)
    (hIA0 : spec.Inv012 sA) (hIA3 : spec.Inv3 sA)
    (hIB0 : spec.Inv012 sB) (hIB3 : spec.Inv3 sB)
    (henA : sA.coreEnabled.get 3 = en3) (henB : sB.coreEnabled.get 3 = en3)
    (hevs : ∀ ev ∈ evs, spec.IsSpecEvent ev)
    (hPc012 : ∀ c : CoreId, c ≠ 3 →
      corePcTrace c sA (projectDma012 en3 evs) = corePcTrace c sB (projectDma012 en3 evs))
    (hPc3 : corePcTrace 3 sA (projectDma3 evs) = corePcTrace 3 sB (projectDma3 evs)) :
    ∀ c : CoreId, corePcTrace c sA evs = corePcTrace c sB evs := by
  suffices hGen : ∀ (es : List BioEvent) (a b a0 b0 a3 b3 : BioSystem),
      (∀ ev ∈ es, spec.IsSpecEvent ev) →
      DmaStateEq012 a a0 → DmaStateEq012 b b0 → DmaStateEq3 a a3 → DmaStateEq3 b b3 →
      spec.Inv012 a → spec.Inv3 a → spec.Inv012 b → spec.Inv3 b →
      a.coreEnabled.get 3 = en3 → b.coreEnabled.get 3 = en3 →
      (∀ c : CoreId, c ≠ 3 →
        corePcTrace c a0 (projectDma012 en3 es) = corePcTrace c b0 (projectDma012 en3 es)) →
      corePcTrace 3 a3 (projectDma3 es) = corePcTrace 3 b3 (projectDma3 es) →
      ∀ c : CoreId, corePcTrace c a es = corePcTrace c b es from
    hGen evs sA sB sA sB sA sB hevs (.refl _) (.refl _) (.refl _) (.refl _)
      hIA0 hIA3 hIB0 hIB3 henA henB hPc012 hPc3
  intro es
  induction es with
  | nil =>
    intro a b a0 b0 a3 b3 _ ha0 hb0 ha3 hb3 _ _ _ _ _ _ hp0 hp3 c
    by_cases hc : c = 3
    · subst hc
      have hpc : (a3.cores.get 3).pc = (b3.cores.get 3).pc := by
        simpa [corePcTrace, projectDma3] using hp3
      simp [corePcTrace, ha3.1, hb3.1, hpc]
    · have hpc : (a0.cores.get c).pc = (b0.cores.get c).pc := by
        simpa [corePcTrace, projectDma012] using hp0 c hc
      simp [corePcTrace, ha0.1 c hc, hb0.1 c hc, hpc]
  | cons ev rest ih =>
    intro a b a0 b0 a3 b3 hes ha0 hb0 ha3 hb3 hia0 hia3 hib0 hib3 hea heb hp0 hp3 c
    have hEv := hes ev (List.mem_cons_self ..)
    have hRest := fun e h => hes e (List.mem_cons_of_mem _ h)
    have hHeadPc : (a.cores.get c).pc = (b.cores.get c).pc := by
      have hHead : ∀ o s es, (corePcTrace o s es).head? = some (s.cores.get o).pc := fun _ _ es =>
        by cases es <;> rfl
      by_cases hc : c = 3
      · subst hc
        have hp : (a3.cores.get 3).pc = (b3.cores.get 3).pc :=
          Option.some.inj (by simpa [hHead] using congrArg List.head? hp3)
        rw [ha3.1, hb3.1, hp]
      · have hp : (a0.cores.get c).pc = (b0.cores.get c).pc :=
          Option.some.inj (by simpa [hHead] using congrArg List.head? (hp0 c hc))
        rw [ha0.1 c hc, hb0.1 c hc, hp]
    simp only [corePcTrace, hHeadPc, List.cons.injEq, true_and]
    rcases hEv with h1ok | h2ok | hN
    · have h1 := spec.ev012_sub ev h1ok
      have hNot3 : isDmaEvent3 ev = false :=
        Bool.eq_false_iff.mpr fun h => isDmaEvent012_isDmaEvent3_disjoint en3 ev ⟨h1, h⟩
      obtain ⟨ha0', haFr3, hea', _, _, _⟩ :=
        stepSystem_dmaEvent012_frame_congr h1 ha0 hea fun cid clk hEq => by
          have hc3 : cid ≠ 3 := by
            subst hEq
            simpa [isDmaEvent012] using h1
          exact (spec.inv012_confined a hia0 cid hc3).1
      obtain ⟨hb0', hbFr3, heb', _, _, _⟩ :=
        stepSystem_dmaEvent012_frame_congr h1 hb0 heb fun cid clk hEq => by
          have hc3 : cid ≠ 3 := by
            subst hEq
            simpa [isDmaEvent012] using h1
          exact (spec.inv012_confined b hib0 cid hc3).1
      exact ih (stepSystem a ev).1 (stepSystem b ev).1 (stepSystem a0 ev).1 (stepSystem b0 ev).1
        a3 b3 hRest ha0' hb0' (haFr3.symm.trans ha3) (hbFr3.symm.trans hb3)
        (spec.inv012_step a ev hia0 h1ok hea) (spec.inv3_eq a _ haFr3 hia3)
        (spec.inv012_step b ev hib0 h1ok heb) (spec.inv3_eq b _ hbFr3 hib3) hea' heb'
        (fun o ho => by
          have h := hp0 o ho
          simp only [projectDma012, List.filter_cons, h1, ↓reduceIte, corePcTrace,
            List.cons.injEq] at h
          exact h.2)
        (by simpa [projectDma3, List.filter_cons, hNot3] using hp3) c
    · have h2 := spec.ev3_sub ev h2ok
      have hNot012 : isDmaEvent012 en3 ev = false :=
        Bool.eq_false_iff.mpr fun h => isDmaEvent012_isDmaEvent3_disjoint en3 ev ⟨h, h2⟩
      obtain ⟨ha3', haFr0, hea', _, _, _⟩ :=
        stepSystem_dmaEvent3_frame_congr h2 ha3 fun _ _ => (spec.inv3_confined a hia3).1
      obtain ⟨hb3', hbFr0, heb', _, _, _⟩ :=
        stepSystem_dmaEvent3_frame_congr h2 hb3 fun _ _ => (spec.inv3_confined b hib3).1
      exact ih (stepSystem a ev).1 (stepSystem b ev).1 a0 b0 (stepSystem a3 ev).1
        (stepSystem b3 ev).1 hRest (haFr0.symm.trans ha0) (hbFr0.symm.trans hb0) ha3' hb3'
        (spec.inv012_eq a _ haFr0 hia0) (spec.inv3_step a ev hia3 h2ok)
        (spec.inv012_eq b _ hbFr0 hib0) (spec.inv3_step b ev hib3 h2ok)
        (hea'.trans hea) (heb'.trans heb)
        (fun o ho => by simpa [projectDma012, List.filter_cons, hNot012] using hp0 o ho)
        (by
          have h := hp3
          simp only [projectDma3, List.filter_cons, h2, ↓reduceIte, corePcTrace,
            List.cons.injEq] at h
          exact h.2) c
    · have hNot012 : isDmaEvent012 en3 ev = false := by
        cases ev <;> simp_all [isEventNeutral, isDmaEvent012]
      have hNot3 : isDmaEvent3 ev = false := by
        cases ev <;> simp_all [isEventNeutral, isDmaEvent3]
      obtain ⟨haFr0, haFr3⟩ := stepSystem_dmaNeutral_frame spec hN hia0 hia3
      obtain ⟨hbFr0, hbFr3⟩ := stepSystem_dmaNeutral_frame spec hN hib0 hib3
      exact ih (stepSystem a ev).1 (stepSystem b ev).1 a0 b0 a3 b3 hRest
        (haFr0.symm.trans ha0) (hbFr0.symm.trans hb0) (haFr3.symm.trans ha3) (hbFr3.symm.trans hb3)
        (spec.inv012_eq a _ haFr0 hia0) (spec.inv3_eq a _ haFr3 hia3)
        (spec.inv012_eq b _ hbFr0 hib0) (spec.inv3_eq b _ hbFr3 hib3)
        (haFr3.2.1.symm.trans hea) (hbFr3.2.1.symm.trans heb)
        (fun o ho => by simpa [projectDma012, List.filter_cons, hNot012] using hp0 o ho)
        (by simpa [projectDma3, List.filter_cons, hNot3] using hp3) c

/-- **Universal-Schedule 4-Core `(pc, bdmaBusAddr?, status)` CT Composition
(`dma3Plus1_universal_ct_compose`):**
Composes isolated Cluster `012` CT and isolated Cluster `3` CT into universal-schedule 4-core
`(pc, bdmaBusAddr?, status)` AND `corePcTrace` noninterference under ANY `spec.IsSpecEvent`
schedule `evs`! -/
theorem dma3Plus1_universal_ct_compose {en3 : Bool} (spec : DmaThreePlusOneSpec en3)
    (sA sB : BioSystem) (evs : List BioEvent)
    (hIA0 : spec.Inv012 sA) (hIA3 : spec.Inv3 sA)
    (hIB0 : spec.Inv012 sB) (hIB3 : spec.Inv3 sB)
    (henA : sA.coreEnabled.get 3 = en3) (henB : sB.coreEnabled.get 3 = en3)
    (hevs : ∀ ev ∈ evs, spec.IsSpecEvent ev)
    (hObs012 : ∀ c : CoreId, c ≠ 3 →
      bioBdmaObsTrace c sA (projectDma012 en3 evs) = bioBdmaObsTrace c sB (projectDma012 en3 evs))
    (hObs3 : bioBdmaObsTrace 3 sA (projectDma3 evs) = bioBdmaObsTrace 3 sB (projectDma3 evs))
    (hPc012 : ∀ c : CoreId, c ≠ 3 →
      corePcTrace c sA (projectDma012 en3 evs) = corePcTrace c sB (projectDma012 en3 evs))
    (hPc3 : corePcTrace 3 sA (projectDma3 evs) = corePcTrace 3 sB (projectDma3 evs)) :
    (∀ c : CoreId, bioBdmaObsTrace c sA evs = bioBdmaObsTrace c sB evs) ∧
    (∀ c : CoreId, corePcTrace c sA evs = corePcTrace c sB evs) := by
  obtain ⟨hA0, hA3⟩ := dma3Plus1_bioBdmaObsTrace_eq spec sA evs hIA0 hIA3 henA hevs
  obtain ⟨hB0, hB3⟩ := dma3Plus1_bioBdmaObsTrace_eq spec sB evs hIB0 hIB3 henB hevs
  refine ⟨fun c => ?_, dma3Plus1_corePcTrace_eq spec sA sB evs hIA0 hIA3 hIB0 hIB3
    henA henB hevs hPc012 hPc3⟩
  by_cases hc : c = 3
  · subst hc
    rw [hA3, hB3, hObs3]
  · rw [hA0 c hc, hB0 c hc, hObs012 c hc]

/-! ## 3. Joint `AllCoresFair` Liveness, `Safely`, Host Reload & Persistent Core `3` Multi-Job -/

/-- Cluster `012` liveness specification (`DmaStateEq012`-invariant Kahn progress). -/
structure DmaClusterLivenessSpec012 (Ev012Ok : BioEvent → Prop) (Inv012 : BioSystem → Prop) where
  Done          : BioSystem → Prop
  rank          : BioSystem → Nat
  ReadyCore     : CoreId → BioSystem → Prop
  rank_eq012    : ∀ s₁ s₂, DmaStateEq012 s₁ s₂ → rank s₁ = rank s₂
  done_eq012    : ∀ s₁ s₂, DmaStateEq012 s₁ s₂ → Done s₁ → Done s₂
  ready_eq012   : ∀ c s₁ s₂, DmaStateEq012 s₁ s₂ → ReadyCore c s₁ → ReadyCore c s₂
  done_of_zero  : ∀ s, Inv012 s → rank s = 0 → Done s
  rank_noninc   : ∀ s ev, Inv012 s → Ev012Ok ev → rank (stepSystem s ev).1 ≤ rank s
  exists_ready  : ∀ s, Inv012 s → 0 < rank s → ∃ c : CoreId, c ≠ 3 ∧ ReadyCore c s
  ready_persist : ∀ c s ev, Inv012 s → ReadyCore c s → Ev012Ok ev →
    rank (stepSystem s ev).1 = rank s → ReadyCore c (stepSystem s ev).1
  ready_dec     : ∀ c s clk, Inv012 s → ReadyCore c s →
    rank (stepSystem s (.coreStep c clk)).1 < rank s

/-- Cluster `3` liveness specification (`DmaStateEq3`-invariant step-countdown progress). -/
structure DmaClusterLivenessSpec3 (Ev3Ok : BioEvent → Prop) (Inv3 : BioSystem → Prop) where
  Done         : BioSystem → Prop
  rank         : BioSystem → Nat
  rank_eq3     : ∀ s₁ s₂, DmaStateEq3 s₁ s₂ → rank s₁ = rank s₂
  done_eq3     : ∀ s₁ s₂, DmaStateEq3 s₁ s₂ → Done s₁ → Done s₂
  done_of_zero : ∀ s, Inv3 s → rank s = 0 → Done s
  rank_noninc  : ∀ s ev, Inv3 s → Ev3Ok ev → rank (stepSystem s ev).1 ≤ rank s
  step_dec     : ∀ s clk, Inv3 s → 0 < rank s → rank (stepSystem s (.coreStep 3 clk)).1 < rank s

private theorem dmaSchedTrace_inv {en3 : Bool} (spec : DmaThreePlusOneSpec en3)
    (sys0 : BioSystem) (sched : Nat → BioEvent)
    (hI0 : spec.Inv012 sys0) (hI3 : spec.Inv3 sys0) (hen3 : sys0.coreEnabled.get 3 = en3)
    (hSched : ∀ i, spec.IsSpecEvent (sched i)) :
    ∀ i, spec.Inv012 (schedTrace sys0 sched i) ∧ spec.Inv3 (schedTrace sys0 sched i) ∧
      (schedTrace sys0 sched i).coreEnabled.get 3 = en3 := by
  intro i
  induction i with
  | zero => exact ⟨hI0, hI3, hen3⟩
  | succ k ih =>
    rcases ih with ⟨hi0, hi3, he⟩
    rcases hSched k with h1ok | h2ok | hN
    · have h1 := spec.ev012_sub _ h1ok
      obtain ⟨_, hFr3, he', _, _, _⟩ :=
        stepSystem_dmaEvent012_frame_congr h1 (.refl _) he fun cid clk hEq => by
          rw [hEq] at h1
          have hc3 : cid ≠ 3 := by simpa [isDmaEvent012] using h1
          exact (spec.inv012_confined _ hi0 cid hc3).1
      exact ⟨spec.inv012_step _ _ hi0 h1ok he, spec.inv3_eq _ _ hFr3 hi3, he'⟩
    · have h2 := spec.ev3_sub _ h2ok
      obtain ⟨_, hFr0, he', _, _, _⟩ :=
        stepSystem_dmaEvent3_frame_congr h2 (.refl _) fun _ _ => (spec.inv3_confined _ hi3).1
      exact ⟨spec.inv012_eq _ _ hFr0 hi0, spec.inv3_step _ _ hi3 h2ok, he'.trans he⟩
    · obtain ⟨hFr0, hFr3⟩ := stepSystem_dmaNeutral_frame spec hN hi0 hi3
      exact ⟨spec.inv012_eq _ _ hFr0 hi0, spec.inv3_eq _ _ hFr3 hi3, hFr3.2.1.symm.trans he⟩

/-- **Joint `3+1` DMA-Mailbox `AllCoresFair` Fair Termination
(`dma3Plus1_coreFair_liveness_compose`):**
Under ANY infinite `spec.IsSpecEvent` schedule satisfying `AllCoresFair sched` (pure per-core
scheduler fairness, ZERO deadlock-freedom assumption), BOTH Cluster `012` AND Cluster `3`
terminate and reach a joint state where `live012.Done ∧ live3.Done` holds simultaneously! -/
theorem dma3Plus1_coreFair_liveness_compose {en3 : Bool} (spec : DmaThreePlusOneSpec en3)
    (live012 : DmaClusterLivenessSpec012 spec.Ev012Ok spec.Inv012)
    (live3 : DmaClusterLivenessSpec3 spec.Ev3Ok spec.Inv3)
    (sys0 : BioSystem) (sched : Nat → BioEvent)
    (hI0 : spec.Inv012 sys0) (hI3 : spec.Inv3 sys0) (hen3 : sys0.coreEnabled.get 3 = en3)
    (hSched : ∀ i, spec.IsSpecEvent (sched i)) (hFair : AllCoresFair sched) :
    let tr := schedTrace sys0 sched
    BioLeadsTo (fun _ => True) (fun i => live012.Done (tr i)) ∧
    BioLeadsTo (fun _ => True) (fun i => live3.Done (tr i)) ∧
    BioLeadsTo (fun _ => True) (fun i => live012.Done (tr i) ∧ live3.Done (tr i)) := by
  let tr := schedTrace sys0 sched
  have hInv := dmaSchedTrace_inv spec sys0 sched hI0 hI3 hen3 hSched
  have hFrame : ∀ i,
      (spec.Ev012Ok (sched i) → DmaStateEq3 (tr i) (tr (i + 1))) ∧
      (spec.Ev3Ok (sched i) → DmaStateEq012 (tr i) (tr (i + 1))) ∧
      (isEventNeutral (sched i) = true →
        DmaStateEq012 (tr i) (tr (i + 1)) ∧ DmaStateEq3 (tr i) (tr (i + 1))) := fun i => by
    obtain ⟨hi0, hi3, he⟩ := hInv i
    refine ⟨fun h1ok => ?_, fun h2ok => ?_, fun hN => ?_⟩
    · have h1 := spec.ev012_sub _ h1ok
      exact (stepSystem_dmaEvent012_frame_congr h1 (.refl _) he fun cid clk hEq => by
        rw [hEq] at h1
        have hc3 : cid ≠ 3 := by simpa [isDmaEvent012] using h1
        exact (spec.inv012_confined _ hi0 cid hc3).1).2.1
    · exact (stepSystem_dmaEvent3_frame_congr (spec.ev3_sub _ h2ok) (.refl _) fun _ _ =>
        (spec.inv3_confined _ hi3).1).2.1
    · exact stepSystem_dmaNeutral_frame spec hN hi0 hi3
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

/-- Single-step `3+1` DMA-mailbox transition relation on `BioSystem` (for `Concurrency.Safely`). -/
def StepDma3Plus1 {en3 : Bool} (spec : DmaThreePlusOneSpec en3) (s s' : BioSystem) : Prop :=
  ∃ ev, spec.IsSpecEvent ev ∧ s' = (stepSystem s ev).1

/-- Coinductive `Concurrency.Safely` composition for `DmaThreePlusOneSpec`. -/
theorem dma3Plus1_safely_compose {en3 : Bool} (spec : DmaThreePlusOneSpec en3)
    (Post : BioSystem → Prop)
    (hPost : ∀ s, spec.Inv012 s → spec.Inv3 s → s.coreEnabled.get 3 = en3 → Post s)
    (sys0 : BioSystem) (hI0 : spec.Inv012 sys0) (hI3 : spec.Inv3 sys0)
    (hen3 : sys0.coreEnabled.get 3 = en3) :
    Safely (fun s R => ∀ s', StepDma3Plus1 spec s s' → R s') Post sys0 ∧
    (∀ evs, (∀ ev ∈ evs, spec.IsSpecEvent ev) → Post (runTrace sys0 evs)) := by
  refine ⟨⟨fun s => spec.Inv012 s ∧ spec.Inv3 s ∧ s.coreEnabled.get 3 = en3,
    ⟨hI0, hI3, hen3⟩,
    fun s ⟨hi0, hi3, he⟩ => Or.inl (hPost s hi0 hi3 he)⟩,
    fun evs hevs => ?_⟩
  obtain ⟨_, _, hi0', hi3', he'⟩ := dma3Plus1_trace_projection spec sys0 evs hI0 hI3 hen3 hevs
  exact hPost _ hi0' hi3' he'

/-- Host overlay reload sequence for Cluster `012` in DMA-mailbox mode: halts & resets Cores
`0..2`, clears all 4 FIFOs `0..3` + sticky events, loads IMEMs `0..2`, and re-enables Cores `0..2`
while preserving Core `3` enable bit `en3` and leaving Core `3` / IMEM `3` / `extMem` / `filter`
bit-for-bit untouched! -/
def dmaHostReload012Evs (en3 : Bool) (im0 im1 im2 : List (BitVec 32)) : List BioEvent :=
  [ .host (.setCoreCtrl (if en3 then 0b1000#4 else 0b0000#4) 0b0111#4),
    .host (.clearFifos 0b1111#4),
    .host (.clearEvents 0xFFFFFF#24),
    .host (.loadImem 0 0#10 im0),
    .host (.loadImem 1 0#10 im1),
    .host (.loadImem 2 0#10 im2),
    .host (.setCoreCtrl (if en3 then 0b1111#4 else 0b0111#4) 0b0000#4) ]

theorem dmaHostReload012Evs_all_event012 (en3 : Bool) (im0 im1 im2 : List (BitVec 32)) :
    ∀ ev ∈ dmaHostReload012Evs en3 im0 im1 im2, isDmaEvent012 en3 ev = true := by
  intro ev hev
  simp only [dmaHostReload012Evs, List.mem_cons, List.not_mem_nil, or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases en3 <;> decide
  · rfl
  · rfl
  · simp [isDmaEvent012]
  · simp [isDmaEvent012]
  · simp [isDmaEvent012]
  · cases en3 <;> decide

private theorem and_not_allOnes24 (x : BitVec 24) : x &&& ~~~0xFFFFFF#24 = 0#24 := by
  have h : ~~~(0xFFFFFF#24 : BitVec 24) = 0#24 := by decide
  rw [h, BitVec.and_zero]

/-- **Host Overlay Reload Preservation (`dmaHostReload012Evs_preserves_3`):**
Reloading Cluster `012` (including clearing ALL 4 FIFOs `0..3` and events) preserves Cluster `3`
(`DmaStateEq3`: Core 3, enable bit 3, IMEM 3, `extMem`, `filter`) bit-for-bit! -/
theorem dmaHostReload012Evs_preserves_3 {en3 : Bool} (sys : BioSystem)
    (im0 im1 im2 : List (BitVec 32)) (hen3 : sys.coreEnabled.get 3 = en3) :
    let sf := runTrace sys (dmaHostReload012Evs en3 im0 im1 im2)
    DmaStateEq3 sys sf ∧
    (∀ c : CoreId, c ≠ 3 → sf.coreEnabled.get c = true ∧
      sf.cores.get c = (sys.cores.get c).reset) ∧
    (∀ f : FifoId, (sf.shared.fifos.get f).entries = []) ∧
    sf.shared.eventBits = 0#24 ∧
    sf.shared.imems.get 0 = (sys.shared.imems.get 0).loadWords 0#10 im0 ∧
    sf.shared.imems.get 1 = (sys.shared.imems.get 1).loadWords 0#10 im1 ∧
    sf.shared.imems.get 2 = (sys.shared.imems.get 2).loadWords 0#10 im2 := by
  cases en3 <;>
  · refine ⟨⟨rfl, hen3, rfl, rfl, rfl⟩, fun c hc => ?_, fun f => ?_,
      and_not_allOnes24 sys.shared.eventBits, rfl, rfl, rfl⟩
    · rcases c with ⟨n, hn⟩
      match n, hn with
      | 0, _ | 1, _ | 2, _ => exact ⟨rfl, rfl⟩
      | 3, _ => exact absurd rfl hc
    · rcases f with ⟨n, hn⟩
      match n, hn with
      | 0, _ | 1, _ | 2, _ | 3, _ => rfl

/-- Reusable persistent Core `3` DMA-mailbox multi-job loop specification. -/
structure DmaPersistentCore3Spec (Model3 Job3 : Type) where
  Ready3    : Model3 → BioSystem → Prop
  stepModel : Model3 → Job3 → Model3
  jobEvs    : Job3 → List BioEvent
  ready_eq3 : ∀ m s₁ s₂, DmaStateEq3 s₁ s₂ → Ready3 m s₁ → Ready3 m s₂
  job_all3  : ∀ j ev, ev ∈ jobEvs j → isDmaEvent3 ev = true
  job_sound : ∀ m j s, Ready3 m s → Ready3 (stepModel m j) (runTrace s (jobEvs j))

theorem dmaPersistentCore3_multiJob_sound {Model3 Job3 : Type}
    (spec3 : DmaPersistentCore3Spec Model3 Job3) (m0 : Model3) (jobs : List Job3)
    (s0 : BioSystem) (h0 : spec3.Ready3 m0 s0) :
    spec3.Ready3 (jobs.foldl spec3.stepModel m0) (runTrace s0 (jobs.flatMap spec3.jobEvs)) ∧
    (∀ ev ∈ jobs.flatMap spec3.jobEvs, isDmaEvent3 ev = true) := by
  induction jobs generalizing m0 s0 with
  | nil => exact ⟨h0, fun _ h => by simp at h⟩
  | cons j rest ih =>
    simp only [List.flatMap_cons, List.foldl_cons, runTrace_append]
    obtain ⟨hPost, hAll⟩ := ih (spec3.stepModel m0 j) (runTrace s0 (spec3.jobEvs j))
      (spec3.job_sound m0 j s0 h0)
    refine ⟨hPost, fun ev hev => ?_⟩
    rcases List.mem_append.mp hev with h1 | h2
    · exact spec3.job_all3 j ev h1
    · exact hAll ev h2

private noncomputable def dmaLeastNatAux (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    letI := Classical.propDecidable
    if P (dmaLeastNatAux P n) then dmaLeastNatAux P n else n + 1

private theorem dmaLeastNatAux_le (P : Nat → Prop) : ∀ n, dmaLeastNatAux P n ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    unfold dmaLeastNatAux
    have := dmaLeastNatAux_le P n
    split <;> omega

private theorem dmaLeastNatAux_spec (P : Nat → Prop) :
    ∀ n m, m ≤ n → P m → P (dmaLeastNatAux P n) ∧ dmaLeastNatAux P n ≤ m
  | 0, m, hm, hPm => by
    have rflm : m = 0 := by omega
    subst rflm
    exact ⟨hPm, Nat.le_refl 0⟩
  | n + 1, m, hm, hPm => by
    unfold dmaLeastNatAux
    by_cases hlt : m ≤ n
    · have ⟨hs, hle⟩ := dmaLeastNatAux_spec P n m hlt hPm
      split
      · exact ⟨hs, hle⟩
      · exact absurd hs ‹_›
    · have rflm : m = n + 1 := by omega
      subst rflm
      split
      · rename_i hsat
        exact ⟨hsat, Nat.le_trans (dmaLeastNatAux_le P n) (by omega)⟩
      · exact ⟨hPm, Nat.le_refl _⟩

end

public section

/-- Least natural number satisfying `P` (or `0` if none exists), used for fair-liveness ranks. -/
noncomputable def dmaLeastNat (P : Nat → Prop) : Nat :=
  letI := Classical.propDecidable
  if h : ∃ n, P n then dmaLeastNatAux P (Classical.choose h) else 0

theorem dmaLeastNat_spec {P : Nat → Prop} (h : ∃ n, P n) : P (dmaLeastNat P) := by
  unfold dmaLeastNat
  simp only [h, ↓reduceDIte]
  exact (dmaLeastNatAux_spec P _ _ (Nat.le_refl _) (Classical.choose_spec h)).1

theorem dmaLeastNat_min {P : Nat → Prop} {m : Nat} (hm : P m) : dmaLeastNat P ≤ m := by
  have h : ∃ n, P n := ⟨m, hm⟩
  unfold dmaLeastNat
  simp only [h, ↓reduceDIte]
  by_cases hle : m ≤ Classical.choose h
  · exact (dmaLeastNatAux_spec P _ m hle hm).2
  · exact Nat.le_trans (dmaLeastNatAux_le P _) (by omega)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1
