/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.ParamThreePlusOneCore

/-!
# Parametric Inhabited `3+1` Composition Framework (`KrakenKit.ParamThreePlusOne`)

Fixes both structural limitations of `StaticThreePlusOneCore.ThreePlusOneSpec` without altering
any legacy definitions or callers (re-exporting Sections 1–3 from `ParamThreePlusOneCore`):
1. Parameterizes FIFO-3 ownership via `PartitionCfg3Plus1` (`en3 : Bool`, `fifo3ToCluster3 : Bool`),
   supporting BOTH real BaoWeb BDMA-mailbox mode (`fifo3ToCluster3 = false`, where Cluster `012`
   owns all 4 FIFOs and Core `3` uses BDMA `extMem` + `filter` with zero FIFOs) and FIFO-3-to-Core-3
   mode (`fifo3ToCluster3 = true`).
2. Replaces universal quantification over all `isEvent012`/`isEvent3` events (which included
   arbitrary untrusted `.host (.writeImem ...)` / `.host (.loadImem ...)` overwrites) with explicit
   permitted-event predicates `Ev012Ok` / `Ev3Ok`, making `ParamThreePlusOneSpec cfg` constructively
   inhabited for real BIO firmware.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

private theorem paramSpec_step012 {cfg : PartitionCfg3Plus1} (spec : ParamThreePlusOneSpec cfg)
    {s s0 : BioSystem} {ev : BioEvent} (h012 : StateEq012Cfg cfg s s0)
    (hi0 : spec.Inv012 s) (hi3 : spec.Inv3 s) (he : s.coreEnabled.get 3 = cfg.en3)
    (hfe : FifoEventsOkCfg cfg s.shared.fifoEvents) (h1ok : spec.Ev012Ok ev) :
    isEvent012Cfg cfg ev = true ∧ isEvent3Cfg cfg ev = false ∧
    StateEq012Cfg cfg (stepSystem s ev).1 (stepSystem s0 ev).1 ∧
    StateEq3Cfg cfg s (stepSystem s ev).1 ∧ spec.Inv012 (stepSystem s ev).1 ∧
    spec.Inv3 (stepSystem s ev).1 ∧ (stepSystem s ev).1.coreEnabled.get 3 = cfg.en3 ∧
    FifoEventsOkCfg cfg (stepSystem s ev).1.shared.fifoEvents := by
  have h1 := spec.ev012_sub ev h1ok
  obtain ⟨hEq012', hFr3, he', hfe', _, _, _⟩ :=
    stepSystem_event012Cfg_frame_congr h1 h012 he hfe fun cid clk hEq => by
      subst hEq
      exact (spec.inv012_confined s hi0 cid (by simpa [isEvent012Cfg] using h1)).1
  exact ⟨h1, Bool.eq_false_iff.mpr fun h => isEvent012Cfg_isEvent3Cfg_disjoint cfg ev ⟨h1, h⟩,
    hEq012', hFr3, spec.inv012_step s ev hi0 h1ok he hfe, spec.inv3_eq s _ hFr3 hi3, he', hfe'⟩

private theorem paramSpec_step3 {cfg : PartitionCfg3Plus1} (spec : ParamThreePlusOneSpec cfg)
    {s s3 : BioSystem} {ev : BioEvent} (h3 : StateEq3Cfg cfg s s3)
    (hi0 : spec.Inv012 s) (hi3 : spec.Inv3 s) (he : s.coreEnabled.get 3 = cfg.en3)
    (hfe : FifoEventsOkCfg cfg s.shared.fifoEvents) (h2ok : spec.Ev3Ok ev) :
    isEvent012Cfg cfg ev = false ∧ isEvent3Cfg cfg ev = true ∧
    StateEq3Cfg cfg (stepSystem s ev).1 (stepSystem s3 ev).1 ∧
    StateEq012Cfg cfg s (stepSystem s ev).1 ∧ spec.Inv012 (stepSystem s ev).1 ∧
    spec.Inv3 (stepSystem s ev).1 ∧ (stepSystem s ev).1.coreEnabled.get 3 = cfg.en3 ∧
    FifoEventsOkCfg cfg (stepSystem s ev).1.shared.fifoEvents := by
  have h2 := spec.ev3_sub ev h2ok
  obtain ⟨hEq3', hFr012, he', _, _, _⟩ :=
    stepSystem_event3Cfg_frame_congr h2 h3 fun _ _ => (spec.inv3_confined s hi3).1
  exact ⟨Bool.eq_false_iff.mpr fun h => isEvent012Cfg_isEvent3Cfg_disjoint cfg ev ⟨h, h2⟩,
    h2, hEq3', hFr012, spec.inv012_eq s _ hFr012 hi0, spec.inv3_step s ev hi3 h2ok,
    he'.trans he, hFr012.2.2.2.2.2 ▸ hfe⟩

private theorem paramSpec_stepN {cfg : PartitionCfg3Plus1} (spec : ParamThreePlusOneSpec cfg)
    {s : BioSystem} {ev : BioEvent} (hi0 : spec.Inv012 s) (hi3 : spec.Inv3 s)
    (he : s.coreEnabled.get 3 = cfg.en3) (hfe : FifoEventsOkCfg cfg s.shared.fifoEvents)
    (hN : isEventNeutral ev = true) :
    isEvent012Cfg cfg ev = false ∧ isEvent3Cfg cfg ev = false ∧
    StateEq012Cfg cfg s (stepSystem s ev).1 ∧ StateEq3Cfg cfg s (stepSystem s ev).1 ∧
    spec.Inv012 (stepSystem s ev).1 ∧ spec.Inv3 (stepSystem s ev).1 ∧
    (stepSystem s ev).1.coreEnabled.get 3 = cfg.en3 ∧
    FifoEventsOkCfg cfg (stepSystem s ev).1.shared.fifoEvents := by
  have hView : BioCryptoViewEq s (stepSystem s ev).1 := by
    cases ev with
    | pinChange p => exact stepSystem_pinChange_viewEq s p
    | quantumTick m clks =>
      exact stepSystem_quantumTick_viewEq s m clks fun cid hen => by
        by_cases hc3 : cid = 3
        · subst hc3
          exact (spec.inv3_confined s hi3).2 hen
        · exact (spec.inv012_confined s hi0 cid hc3).2 hen
    | _ => simp [isEventNeutral] at hN
  have hFr0 := stateEq012Cfg_of_viewEq cfg hView
  have hFr3 := stateEq3Cfg_of_viewEq cfg hView
  exact ⟨by cases ev <;> simp_all [isEventNeutral, isEvent012Cfg],
    by cases ev <;> simp_all [isEventNeutral, isEvent3Cfg],
    hFr0, hFr3, spec.inv012_eq s _ hFr0 hi0, spec.inv3_eq s _ hFr3 hi3,
    hFr3.2.1.symm.trans he, hFr0.2.2.2.2.2 ▸ hfe⟩

/-! ## 4. Trace Projection, `hostReload012Cfg`, Multi-Job, CT, Contention, Liveness & `Safely` -/

/-- **Exact Parametric `3+1` Trace Projection (`param3Plus1_trace_projection`).** -/
theorem param3Plus1_trace_projection {cfg : PartitionCfg3Plus1}
    (spec : ParamThreePlusOneSpec cfg) (sys0 : BioSystem) (evs : List BioEvent)
    (hI0 : spec.Inv012 sys0) (hI3 : spec.Inv3 sys0)
    (hen3 : sys0.coreEnabled.get 3 = cfg.en3) (hfe : FifoEventsOkCfg cfg sys0.shared.fifoEvents)
    (hevs : ∀ ev ∈ evs, spec.IsSpecEvent ev) :
    let sf := runTrace sys0 evs
    StateEq012Cfg cfg sf (runTrace sys0 (project012Cfg cfg evs)) ∧
    StateEq3Cfg cfg sf (runTrace sys0 (project3Cfg cfg evs)) ∧
    spec.Inv012 sf ∧ spec.Inv3 sf ∧
    sf.coreEnabled.get 3 = cfg.en3 ∧ FifoEventsOkCfg cfg sf.shared.fifoEvents := by
  suffices hGen : ∀ (es : List BioEvent) (s s012 s3 : BioSystem),
      (∀ ev ∈ es, spec.IsSpecEvent ev) →
      StateEq012Cfg cfg s s012 → StateEq3Cfg cfg s s3 →
      spec.Inv012 s → spec.Inv3 s →
      s.coreEnabled.get 3 = cfg.en3 → FifoEventsOkCfg cfg s.shared.fifoEvents →
      StateEq012Cfg cfg (runTrace s es) (runTrace s012 (project012Cfg cfg es)) ∧
      StateEq3Cfg cfg (runTrace s es) (runTrace s3 (project3Cfg cfg es)) ∧
      spec.Inv012 (runTrace s es) ∧ spec.Inv3 (runTrace s es) ∧
      (runTrace s es).coreEnabled.get 3 = cfg.en3 ∧
      FifoEventsOkCfg cfg (runTrace s es).shared.fifoEvents from
    hGen evs sys0 sys0 sys0 hevs (.refl cfg sys0) (.refl cfg sys0) hI0 hI3 hen3 hfe
  intro es
  induction es with
  | nil => exact fun _ _ _ _ h0 h3 hi0 hi3 he hd => ⟨h0, h3, hi0, hi3, he, hd⟩
  | cons ev rest ih =>
    intro s s012 s3 hes h0 h3 hi0 hi3 he hd
    have hRest := fun e h => hes e (List.mem_cons_of_mem _ h)
    rcases hes ev (List.mem_cons_self ..) with h1ok | h2ok | hN
    · obtain ⟨h1, hNot3, h0', hFr3, hi0', hi3', he', hd'⟩ :=
        paramSpec_step012 spec h0 hi0 hi3 he hd h1ok
      simpa [runTrace, project012Cfg, project3Cfg, h1, hNot3] using
        ih _ _ s3 hRest h0' (hFr3.symm.trans h3) hi0' hi3' he' hd'
    · obtain ⟨hNot0, h2, h3', hFr0, hi0', hi3', he', hd'⟩ :=
        paramSpec_step3 spec h3 hi0 hi3 he hd h2ok
      simpa [runTrace, project012Cfg, project3Cfg, h2, hNot0] using
        ih _ s012 _ hRest (hFr0.symm.trans h0) h3' hi0' hi3' he' hd'
    · obtain ⟨hNot0, hNot3, hFr0, hFr3, hi0', hi3', he', hd'⟩ :=
        paramSpec_stepN spec hi0 hi3 he hd hN
      simpa [runTrace, project012Cfg, project3Cfg, hNot0, hNot3] using
        ih _ s012 s3 hRest (hFr0.symm.trans h0) (hFr3.symm.trans h3) hi0' hi3' he' hd'

/-- Parametric host overlay reload sequence for Cluster `012`. -/
def hostReload012CfgEvs (cfg : PartitionCfg3Plus1) (im0 im1 im2 : List (BitVec 32)) :
    List BioEvent :=
  [ .host (.setCoreCtrl (if cfg.en3 then 0b1000#4 else 0b0000#4) 0b0111#4),
    .host (.clearFifos (if cfg.fifo3ToCluster3 then 0b0111#4 else 0b1111#4)),
    .host (.clearEvents 0xFFFFFF#24),
    .host (.loadImem 0 0#10 im0),
    .host (.loadImem 1 0#10 im1),
    .host (.loadImem 2 0#10 im2),
    .host (.setCoreCtrl (if cfg.en3 then 0b1111#4 else 0b0111#4) 0b0000#4) ]

theorem hostReload012CfgEvs_all_event012Cfg (cfg : PartitionCfg3Plus1)
    (im0 im1 im2 : List (BitVec 32)) :
    ∀ ev ∈ hostReload012CfgEvs cfg im0 im1 im2, isEvent012Cfg cfg ev = true := by
  intro ev hev
  simp only [hostReload012CfgEvs, List.mem_cons, List.not_mem_nil, or_false] at hev
  rcases cfg with ⟨en3, f3⟩
  rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases en3 <;> cases f3 <;> first | decide | simp [isEvent012Cfg]

private theorem and_not_all24 (x : BitVec 24) : x &&& ~~~0xFFFFFF#24 = 0#24 := by
  rw [show ~~~(0xFFFFFF#24 : BitVec 24) = 0#24 by decide, BitVec.and_zero]

/-- **Parametric Host Overlay Reload Preservation (`hostReload012CfgEvs_preserves_3`).** -/
theorem hostReload012CfgEvs_preserves_3 (cfg : PartitionCfg3Plus1) (sys : BioSystem)
    (im0 im1 im2 : List (BitVec 32)) (hen3 : sys.coreEnabled.get 3 = cfg.en3) :
    let sf := runTrace sys (hostReload012CfgEvs cfg im0 im1 im2)
    StateEq3Cfg cfg sys sf ∧
    (∀ c : CoreId, c ≠ 3 → sf.coreEnabled.get c = true ∧
      sf.cores.get c = (sys.cores.get c).reset) ∧
    (∀ f : FifoId, (cfg.fifo3ToCluster3 = true → f ≠ 3) →
      (sf.shared.fifos.get f).entries = []) ∧
    sf.shared.eventBits = 0#24 ∧ sf.shared.fifoEvents = sys.shared.fifoEvents ∧
    sf.shared.imems.get 0 = (sys.shared.imems.get 0).loadWords 0#10 im0 ∧
    sf.shared.imems.get 1 = (sys.shared.imems.get 1).loadWords 0#10 im1 ∧
    sf.shared.imems.get 2 = (sys.shared.imems.get 2).loadWords 0#10 im2 := by
  rcases cfg with ⟨en3, f3⟩
  cases en3 <;> cases f3 <;>
  · refine ⟨⟨rfl, hen3, rfl, fun hT => ?_, rfl, rfl⟩, fun c hc => ?_, fun f hf => ?_,
      and_not_all24 sys.shared.eventBits, rfl, rfl, rfl, rfl⟩
    · first | rfl | cases hT
    · rcases c with ⟨_ | _ | _ | _ | _, _⟩ <;>
        first | exact ⟨rfl, rfl⟩ | exact absurd rfl hc | omega
    · rcases f with ⟨_ | _ | _ | _ | _, _⟩ <;>
        first | rfl | exact absurd rfl (hf rfl) | omega

/-- Parametric persistent Core `3` multi-job loop specification. -/
structure ParamPersistentCore3Spec (cfg : PartitionCfg3Plus1) (Model3 Job3 : Type) where
  Ready3    : Model3 → BioSystem → Prop
  stepModel : Model3 → Job3 → Model3
  jobEvs    : Job3 → List BioEvent
  ready_eq3 : ∀ m s₁ s₂, StateEq3Cfg cfg s₁ s₂ → Ready3 m s₁ → Ready3 m s₂
  job_all3  : ∀ j ev, ev ∈ jobEvs j → isEvent3Cfg cfg ev = true
  job_sound : ∀ m j s, Ready3 m s → Ready3 (stepModel m j) (runTrace s (jobEvs j))

theorem paramPersistentCore3_multiJob_sound {cfg : PartitionCfg3Plus1} {Model3 Job3 : Type}
    (spec3 : ParamPersistentCore3Spec cfg Model3 Job3) (m0 : Model3) (jobs : List Job3)
    (s0 : BioSystem) (h0 : spec3.Ready3 m0 s0) :
    spec3.Ready3 (jobs.foldl spec3.stepModel m0) (runTrace s0 (jobs.flatMap spec3.jobEvs)) ∧
    (∀ ev ∈ jobs.flatMap spec3.jobEvs, isEvent3Cfg cfg ev = true) := by
  induction jobs generalizing m0 s0 with
  | nil => exact ⟨h0, fun _ h => by simp at h⟩
  | cons j rest ih =>
    simp only [List.flatMap_cons, List.foldl_cons, runTrace_append]
    obtain ⟨hPost, hAll⟩ := ih _ _ (spec3.job_sound m0 j s0 h0)
    exact ⟨hPost, fun ev hev => (List.mem_append.mp hev).elim (spec3.job_all3 j ev) (hAll ev)⟩

/-- **Exact Per-Core Bus Observation Trace Projection (`param3Plus1_bioBusObsTrace_eq`).** -/
theorem param3Plus1_bioBusObsTrace_eq {cfg : PartitionCfg3Plus1}
    (spec : ParamThreePlusOneSpec cfg) (sys0 : BioSystem) (evs : List BioEvent)
    (hI0 : spec.Inv012 sys0) (hI3 : spec.Inv3 sys0)
    (hen3 : sys0.coreEnabled.get 3 = cfg.en3) (hfe : FifoEventsOkCfg cfg sys0.shared.fifoEvents)
    (hevs : ∀ ev ∈ evs, spec.IsSpecEvent ev) :
    (∀ c : CoreId, c ≠ 3 → bioBusObsTrace c sys0 evs =
      bioBusObsTrace c sys0 (project012Cfg cfg evs)) ∧
    bioBusObsTrace 3 sys0 evs = bioBusObsTrace 3 sys0 (project3Cfg cfg evs) := by
  suffices hGen : ∀ (es : List BioEvent) (s s012 s3 : BioSystem),
      (∀ ev ∈ es, spec.IsSpecEvent ev) →
      StateEq012Cfg cfg s s012 → StateEq3Cfg cfg s s3 →
      spec.Inv012 s → spec.Inv3 s →
      s.coreEnabled.get 3 = cfg.en3 → FifoEventsOkCfg cfg s.shared.fifoEvents →
      (∀ c : CoreId, c ≠ 3 → bioBusObsTrace c s es =
        bioBusObsTrace c s012 (project012Cfg cfg es)) ∧
      bioBusObsTrace 3 s es = bioBusObsTrace 3 s3 (project3Cfg cfg es) from
    hGen evs sys0 sys0 sys0 hevs (.refl cfg sys0) (.refl cfg sys0) hI0 hI3 hen3 hfe
  intro es
  induction es with
  | nil => exact fun _ _ _ _ _ _ _ _ _ _ => ⟨fun _ _ => rfl, rfl⟩
  | cons ev rest ih =>
    intro s s012 s3 hes h0 h3 hi0 hi3 he hd
    have hRest := fun e h => hes e (List.mem_cons_of_mem _ h)
    rcases hes ev (List.mem_cons_self ..) with h1ok | h2ok | hN
    · obtain ⟨h1, hNot3, h0', hFr3, hi0', hi3', he', hd'⟩ :=
        paramSpec_step012 spec h0 hi0 hi3 he hd h1ok
      obtain ⟨ih0, ih3⟩ := ih _ _ s3 hRest h0' (hFr3.symm.trans h3) hi0' hi3' he' hd'
      refine ⟨fun c hc => ?_, ?_⟩
      · cases ev with
        | coreStep cid clk =>
          have hcid3 : cid ≠ 3 := by simpa [isEvent012Cfg] using h1
          simp only [bioBusObsTrace, project012Cfg, List.filter_cons, h1, ↓reduceIte]
          by_cases hcc : cid = c
          · subst hcc
            have hObs := ((spec.inv012_confined s hi0 cid hcid3).1 s012 clk h0 hd).2.1
            simp only [beq_self_eq_true, ↓reduceIte, hObs, ih0 cid hcid3]
            rfl
          · simp only [beq_eq_false_iff_ne.mpr hcc, Bool.false_eq_true, ↓reduceIte, ih0 c hc]
            rfl
        | _ => simpa [bioBusObsTrace, project012Cfg, List.filter_cons, h1] using ih0 c hc
      · cases ev with
        | coreStep cid clk =>
          have hbf : (cid == 3) = false :=
            beq_eq_false_iff_ne.mpr (by simpa [isEvent012Cfg] using h1)
          simpa [bioBusObsTrace, project3Cfg, List.filter_cons, hNot3, hbf] using ih3
        | _ => simpa [bioBusObsTrace, project3Cfg, List.filter_cons, hNot3] using ih3
    · obtain ⟨hNot0, h2, h3', hFr0, hi0', hi3', he', hd'⟩ :=
        paramSpec_step3 spec h3 hi0 hi3 he hd h2ok
      obtain ⟨ih0, ih3⟩ := ih _ s012 _ hRest (hFr0.symm.trans h0) h3' hi0' hi3' he' hd'
      refine ⟨fun c hc => ?_, ?_⟩
      · cases ev with
        | coreStep cid clk =>
          have hcid3 : cid = 3 := by simpa [isEvent3Cfg] using h2
          subst hcid3
          have hbf : ((3 : CoreId) == c) = false := beq_eq_false_iff_ne.mpr hc.symm
          simpa [bioBusObsTrace, project012Cfg, List.filter_cons, hNot0, hbf] using ih0 c hc
        | _ => simpa [bioBusObsTrace, project012Cfg, List.filter_cons, hNot0] using ih0 c hc
      · cases ev with
        | coreStep cid clk =>
          have hcid3 : cid = 3 := by simpa [isEvent3Cfg] using h2
          subst hcid3
          have hObs := ((spec.inv3_confined s hi3).1 s3 clk h3).2.1
          simp only [bioBusObsTrace, project3Cfg, List.filter_cons, h2, ↓reduceIte,
            beq_self_eq_true, hObs, ih3]
        | _ => simpa [bioBusObsTrace, project3Cfg, List.filter_cons, h2] using ih3
    · obtain ⟨hNot0, hNot3, hFr0, hFr3, hi0', hi3', he', hd'⟩ :=
        paramSpec_stepN spec hi0 hi3 he hd hN
      obtain ⟨ih0, ih3⟩ :=
        ih _ s012 s3 hRest (hFr0.symm.trans h0) (hFr3.symm.trans h3) hi0' hi3' he' hd'
      cases ev with
      | pinChange _ | quantumTick _ _ =>
        exact ⟨fun c hc =>
          by simpa [bioBusObsTrace, project012Cfg, List.filter_cons, hNot0] using ih0 c hc,
          by simpa [bioBusObsTrace, project3Cfg, List.filter_cons, hNot3] using ih3⟩
      | _ => simp [isEventNeutral] at hN

/-- **Exact Per-Core `corePcTrace` Composition (`param3Plus1_corePcTrace_eq`).** -/
theorem param3Plus1_corePcTrace_eq {cfg : PartitionCfg3Plus1}
    (spec : ParamThreePlusOneSpec cfg) (sA sB : BioSystem) (evs : List BioEvent)
    (hIA0 : spec.Inv012 sA) (hIA3 : spec.Inv3 sA)
    (hIB0 : spec.Inv012 sB) (hIB3 : spec.Inv3 sB)
    (henA : sA.coreEnabled.get 3 = cfg.en3) (henB : sB.coreEnabled.get 3 = cfg.en3)
    (hfeA : FifoEventsOkCfg cfg sA.shared.fifoEvents)
    (hfeB : FifoEventsOkCfg cfg sB.shared.fifoEvents)
    (hevs : ∀ ev ∈ evs, spec.IsSpecEvent ev)
    (hPc012 : ∀ c : CoreId, c ≠ 3 →
      corePcTrace c sA (project012Cfg cfg evs) = corePcTrace c sB (project012Cfg cfg evs))
    (hPc3 : corePcTrace 3 sA (project3Cfg cfg evs) = corePcTrace 3 sB (project3Cfg cfg evs)) :
    ∀ c : CoreId, corePcTrace c sA evs = corePcTrace c sB evs := by
  suffices hGen : ∀ (es : List BioEvent) (a b a0 b0 a3 b3 : BioSystem),
      (∀ ev ∈ es, spec.IsSpecEvent ev) →
      StateEq012Cfg cfg a a0 → StateEq012Cfg cfg b b0 →
      StateEq3Cfg cfg a a3 → StateEq3Cfg cfg b b3 →
      spec.Inv012 a → spec.Inv3 a → spec.Inv012 b → spec.Inv3 b →
      a.coreEnabled.get 3 = cfg.en3 → b.coreEnabled.get 3 = cfg.en3 →
      FifoEventsOkCfg cfg a.shared.fifoEvents → FifoEventsOkCfg cfg b.shared.fifoEvents →
      (∀ c : CoreId, c ≠ 3 →
        corePcTrace c a0 (project012Cfg cfg es) = corePcTrace c b0 (project012Cfg cfg es)) →
      corePcTrace 3 a3 (project3Cfg cfg es) = corePcTrace 3 b3 (project3Cfg cfg es) →
      ∀ c : CoreId, corePcTrace c a es = corePcTrace c b es from
    hGen evs sA sB sA sB sA sB hevs (.refl cfg _) (.refl cfg _) (.refl cfg _) (.refl cfg _)
      hIA0 hIA3 hIB0 hIB3 henA henB hfeA hfeB hPc012 hPc3
  intro es
  induction es with
  | nil =>
    intro a b a0 b0 a3 b3 _ ha0 hb0 ha3 hb3 _ _ _ _ _ _ _ _ hp0 hp3 c
    by_cases hc : c = 3
    · subst hc
      simp [corePcTrace, ha3.1, hb3.1, by simpa [corePcTrace, project3Cfg] using hp3]
    · simp [corePcTrace, ha0.1 c hc, hb0.1 c hc,
        by simpa [corePcTrace, project012Cfg] using hp0 c hc]
  | cons ev rest ih =>
    intro a b a0 b0 a3 b3 hes ha0 hb0 ha3 hb3 hia0 hia3 hib0 hib3 hea heb hda hdb hp0 hp3 c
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
    rcases hes ev (List.mem_cons_self ..) with h1ok | h2ok | hN
    · obtain ⟨h1, hNot3, ha0', haFr3, hia0', hia3', hea', hda'⟩ :=
        paramSpec_step012 spec ha0 hia0 hia3 hea hda h1ok
      obtain ⟨_, _, hb0', hbFr3, hib0', hib3', heb', hdb'⟩ :=
        paramSpec_step012 spec hb0 hib0 hib3 heb hdb h1ok
      exact ih _ _ _ _ a3 b3 hRest ha0' hb0' (haFr3.symm.trans ha3) (hbFr3.symm.trans hb3)
        hia0' hia3' hib0' hib3' hea' heb' hda' hdb'
        (fun o ho => by
          have h := hp0 o ho
          simp only [project012Cfg, List.filter_cons, h1, ↓reduceIte, corePcTrace,
            List.cons.injEq] at h
          exact h.2)
        (by simpa [project3Cfg, List.filter_cons, hNot3] using hp3) c
    · obtain ⟨hNot0, h2, ha3', haFr0, hia0', hia3', hea', hda'⟩ :=
        paramSpec_step3 spec ha3 hia0 hia3 hea hda h2ok
      obtain ⟨_, _, hb3', hbFr0, hib0', hib3', heb', hdb'⟩ :=
        paramSpec_step3 spec hb3 hib0 hib3 heb hdb h2ok
      exact ih _ _ a0 b0 _ _ hRest (haFr0.symm.trans ha0) (hbFr0.symm.trans hb0) ha3' hb3'
        hia0' hia3' hib0' hib3' hea' heb' hda' hdb'
        (fun o ho => by simpa [project012Cfg, List.filter_cons, hNot0] using hp0 o ho)
        (by
          have h := hp3
          simp only [project3Cfg, List.filter_cons, h2, ↓reduceIte, corePcTrace,
            List.cons.injEq] at h
          exact h.2) c
    · obtain ⟨hNot0, hNot3, haFr0, haFr3, hia0', hia3', hea', hda'⟩ :=
        paramSpec_stepN spec hia0 hia3 hea hda hN
      obtain ⟨_, _, hbFr0, hbFr3, hib0', hib3', heb', hdb'⟩ :=
        paramSpec_stepN spec hib0 hib3 heb hdb hN
      exact ih _ _ a0 b0 a3 b3 hRest (haFr0.symm.trans ha0) (hbFr0.symm.trans hb0)
        (haFr3.symm.trans ha3) (hbFr3.symm.trans hb3) hia0' hia3' hib0' hib3' hea' heb' hda' hdb'
        (fun o ho => by simpa [project012Cfg, List.filter_cons, hNot0] using hp0 o ho)
        (by simpa [project3Cfg, List.filter_cons, hNot3] using hp3) c

/-- **4-Core Universal-Interleaving CT Composition (`param3Plus1_universal_ct_compose`).** -/
theorem param3Plus1_universal_ct_compose {cfg : PartitionCfg3Plus1}
    (spec : ParamThreePlusOneSpec cfg) (sA sB : BioSystem) (evs : List BioEvent)
    (hIA0 : spec.Inv012 sA) (hIA3 : spec.Inv3 sA)
    (hIB0 : spec.Inv012 sB) (hIB3 : spec.Inv3 sB)
    (henA : sA.coreEnabled.get 3 = cfg.en3) (henB : sB.coreEnabled.get 3 = cfg.en3)
    (hfeA : FifoEventsOkCfg cfg sA.shared.fifoEvents)
    (hfeB : FifoEventsOkCfg cfg sB.shared.fifoEvents)
    (hevs : ∀ ev ∈ evs, spec.IsSpecEvent ev)
    (hObs012 : ∀ c : CoreId, c ≠ 3 →
      bioBusObsTrace c sA (project012Cfg cfg evs) = bioBusObsTrace c sB (project012Cfg cfg evs))
    (hObs3 : bioBusObsTrace 3 sA (project3Cfg cfg evs) = bioBusObsTrace 3 sB (project3Cfg cfg evs))
    (hPc012 : ∀ c : CoreId, c ≠ 3 →
      corePcTrace c sA (project012Cfg cfg evs) = corePcTrace c sB (project012Cfg cfg evs))
    (hPc3 : corePcTrace 3 sA (project3Cfg cfg evs) = corePcTrace 3 sB (project3Cfg cfg evs)) :
    (∀ c : CoreId, bioBusObsTrace c sA evs = bioBusObsTrace c sB evs) ∧
    (∀ c : CoreId, corePcTrace c sA evs = corePcTrace c sB evs) := by
  obtain ⟨hA0, hA3⟩ := param3Plus1_bioBusObsTrace_eq spec sA evs hIA0 hIA3 henA hfeA hevs
  obtain ⟨hB0, hB3⟩ := param3Plus1_bioBusObsTrace_eq spec sB evs hIB0 hIB3 henB hfeB hevs
  refine ⟨fun c => ?_, param3Plus1_corePcTrace_eq spec sA sB evs hIA0 hIA3 hIB0 hIB3
    henA henB hfeA hfeB hevs hPc012 hPc3⟩
  by_cases hc : c = 3
  · subst hc
    rw [hA3, hB3, hObs3]
  · rw [hA0 c hc, hB0 c hc, hObs012 c hc]

/-- **Global 4-Core Hardware Contention-Freedom (`param3Plus1_hw_contention_free`).** -/
theorem param3Plus1_hw_contention_free {cfg : PartitionCfg3Plus1}
    (spec : ParamThreePlusOneSpec cfg)
    (hNoEv3 : ∀ s, spec.Inv3 s → ¬ CoreWritesEvSet 3 s ∧ ¬ CoreWritesEvClr 3 s)
    (hNoFifo3 : ∀ s, spec.Inv3 s → ∀ f : FifoId, (cfg.fifo3ToCluster3 = true → f ≠ 3) →
      ¬ CoreWritesFifo 3 f s ∧ ¬ CoreReadsFifo 3 f s)
    (hNoFifo012_3 : cfg.fifo3ToCluster3 = true → ∀ s, spec.Inv012 s → ∀ c : CoreId, c ≠ 3 →
      ¬ CoreWritesFifo c 3 s ∧ ¬ CoreReadsFifo c 3 s)
    (hDemux012 : ∀ s, spec.Inv012 s →
      (∀ c₁ c₂, c₁ ≠ 3 → c₂ ≠ 3 → CoreWritesEvSet c₁ s → CoreWritesEvSet c₂ s → c₁ = c₂) ∧
      (∀ c₁ c₂, c₁ ≠ 3 → c₂ ≠ 3 → CoreWritesEvClr c₁ s → CoreWritesEvClr c₂ s → c₁ = c₂))
    (hFifo012 : ∀ s, spec.Inv012 s → ∀ f : FifoId, (cfg.fifo3ToCluster3 = true → f ≠ 3) →
      (∀ c₁ c₂, c₁ ≠ 3 → c₂ ≠ 3 → CoreWritesFifo c₁ f s → CoreWritesFifo c₂ f s → c₁ = c₂) ∧
      (∀ c₁ c₂, c₁ ≠ 3 → c₂ ≠ 3 → CoreReadsFifo c₁ f s → CoreReadsFifo c₂ f s → c₁ = c₂)) :
    PriorityDemuxRaceFree (fun s => spec.Inv012 s ∧ spec.Inv3 s)
      CoreWritesEvSet CoreWritesEvClr ∧
    FifoSingleWriterReaderFree (fun s => spec.Inv012 s ∧ spec.Inv3 s) := by
  have hNo3 : ∀ {P : CoreId → Prop}, ¬ P 3 →
      (∀ c₁ c₂, c₁ ≠ 3 → c₂ ≠ 3 → P c₁ → P c₂ → c₁ = c₂) →
      ∀ c₁ c₂, P c₁ → P c₂ → c₁ = c₂ := fun h3 h012 c₁ c₂ h1 h2 => by
    by_cases e1 : c₁ = 3
    · exact absurd (e1 ▸ h1) h3
    by_cases e2 : c₂ = 3
    · exact absurd (e2 ▸ h2) h3
    exact h012 c₁ c₂ e1 e2 h1 h2
  have hOnly3 : ∀ {P : CoreId → Prop}, (∀ c, c ≠ 3 → ¬ P c) →
      ∀ c₁ c₂, P c₁ → P c₂ → c₁ = c₂ := fun hN c₁ c₂ h1 h2 => by
    by_cases e1 : c₁ = 3
    · by_cases e2 : c₂ = 3
      · exact e1.trans e2.symm
      · exact absurd h2 (hN c₂ e2)
    · exact absurd h1 (hN c₁ e1)
  refine ⟨fun s ⟨h0, h3⟩ =>
      ⟨hNo3 (hNoEv3 s h3).1 (hDemux012 s h0).1, hNo3 (hNoEv3 s h3).2 (hDemux012 s h0).2⟩,
    fun s ⟨h0, h3⟩ fid => ?_⟩
  by_cases hCase : cfg.fifo3ToCluster3 = true ∧ fid = 3
  · rcases hCase with ⟨hT, rfl⟩
    exact ⟨hOnly3 fun c hc => (hNoFifo012_3 hT s h0 c hc).1,
      hOnly3 fun c hc => (hNoFifo012_3 hT s h0 c hc).2⟩
  · have hf : cfg.fifo3ToCluster3 = true → fid ≠ 3 := fun hT h3eq => hCase ⟨hT, h3eq⟩
    exact ⟨hNo3 (hNoFifo3 s h3 fid hf).1 (hFifo012 s h0 fid hf).1,
      hNo3 (hNoFifo3 s h3 fid hf).2 (hFifo012 s h0 fid hf).2⟩

/-- **BDMA Filter Isolation (`param3Plus1_filter_isolation`).** -/
theorem param3Plus1_filter_isolation {cfg : PartitionCfg3Plus1}
    (spec : ParamThreePlusOneSpec cfg) (sys0 : BioSystem) (evs : List BioEvent)
    (widx : BitVec 30) (hprot : FilterProtectsWord sys0.shared.filter widx)
    (hevs : ∀ ev ∈ evs, spec.IsSpecEvent ev ∧ EventPreservesProtectedExtWord widx ev) :
    (runTrace sys0 evs).shared.extMem.readWord widx = sys0.shared.extMem.readWord widx ∧
    (runTrace sys0 evs).shared.filter = sys0.shared.filter :=
  threePlusOne_filter_isolation sys0 evs widx hprot fun ev hm => (hevs ev hm).2

/-- Cluster `012` liveness specification under `cfg`. -/
structure ParamClusterLiveness012 (cfg : PartitionCfg3Plus1)
    (Ev012Ok : BioEvent → Prop) (Inv012 : BioSystem → Prop) where
  Done          : BioSystem → Prop
  rank          : BioSystem → Nat
  ReadyCore     : CoreId → BioSystem → Prop
  rank_eq012    : ∀ s₁ s₂, StateEq012Cfg cfg s₁ s₂ → rank s₁ = rank s₂
  done_eq012    : ∀ s₁ s₂, StateEq012Cfg cfg s₁ s₂ → Done s₁ → Done s₂
  ready_eq012   : ∀ c s₁ s₂, StateEq012Cfg cfg s₁ s₂ → ReadyCore c s₁ → ReadyCore c s₂
  done_of_zero  : ∀ s, Inv012 s → rank s = 0 → Done s
  rank_noninc   : ∀ s ev, Inv012 s → Ev012Ok ev → rank (stepSystem s ev).1 ≤ rank s
  exists_ready  : ∀ s, Inv012 s → 0 < rank s → ∃ c : CoreId, c ≠ 3 ∧ ReadyCore c s
  ready_persist : ∀ c s ev, Inv012 s → ReadyCore c s → Ev012Ok ev →
    rank (stepSystem s ev).1 = rank s → ReadyCore c (stepSystem s ev).1
  ready_dec     : ∀ c s clk, Inv012 s → ReadyCore c s →
    rank (stepSystem s (.coreStep c clk)).1 < rank s

/-- Cluster `3` liveness specification under `cfg`. -/
structure ParamClusterLiveness3 (cfg : PartitionCfg3Plus1)
    (Ev3Ok : BioEvent → Prop) (Inv3 : BioSystem → Prop) where
  Done         : BioSystem → Prop
  rank         : BioSystem → Nat
  rank_eq3     : ∀ s₁ s₂, StateEq3Cfg cfg s₁ s₂ → rank s₁ = rank s₂
  done_eq3     : ∀ s₁ s₂, StateEq3Cfg cfg s₁ s₂ → Done s₁ → Done s₂
  done_of_zero : ∀ s, Inv3 s → rank s = 0 → Done s
  rank_noninc  : ∀ s ev, Inv3 s → Ev3Ok ev → rank (stepSystem s ev).1 ≤ rank s
  step_dec     : ∀ s clk, Inv3 s → 0 < rank s → rank (stepSystem s (.coreStep 3 clk)).1 < rank s

private theorem paramSchedTrace_inv {cfg : PartitionCfg3Plus1} (spec : ParamThreePlusOneSpec cfg)
    (sys0 : BioSystem) (sched : Nat → BioEvent)
    (hI0 : spec.Inv012 sys0) (hI3 : spec.Inv3 sys0)
    (hen3 : sys0.coreEnabled.get 3 = cfg.en3) (hfe : FifoEventsOkCfg cfg sys0.shared.fifoEvents)
    (hSched : ∀ i, spec.IsSpecEvent (sched i)) :
    ∀ i, spec.Inv012 (schedTrace sys0 sched i) ∧ spec.Inv3 (schedTrace sys0 sched i) ∧
      (schedTrace sys0 sched i).coreEnabled.get 3 = cfg.en3 ∧
      FifoEventsOkCfg cfg (schedTrace sys0 sched i).shared.fifoEvents := by
  intro i
  induction i with
  | zero => exact ⟨hI0, hI3, hen3, hfe⟩
  | succ k ih =>
    rcases ih with ⟨hi0, hi3, he, hd⟩
    rcases hSched k with h1ok | h2ok | hN
    · obtain ⟨_, _, _, _, hi0', hi3', he', hd'⟩ :=
        paramSpec_step012 spec (.refl cfg _) hi0 hi3 he hd h1ok
      exact ⟨hi0', hi3', he', hd'⟩
    · obtain ⟨_, _, _, _, hi0', hi3', he', hd'⟩ :=
        paramSpec_step3 spec (.refl cfg _) hi0 hi3 he hd h2ok
      exact ⟨hi0', hi3', he', hd'⟩
    · obtain ⟨_, _, _, _, hi0', hi3', he', hd'⟩ := paramSpec_stepN spec hi0 hi3 he hd hN
      exact ⟨hi0', hi3', he', hd'⟩

/-- **Joint 4-Core `AllCoresFair` Liveness (`param3Plus1_coreFair_liveness_compose`).** -/
theorem param3Plus1_coreFair_liveness_compose {cfg : PartitionCfg3Plus1}
    (spec : ParamThreePlusOneSpec cfg)
    (live012 : ParamClusterLiveness012 cfg spec.Ev012Ok spec.Inv012)
    (live3 : ParamClusterLiveness3 cfg spec.Ev3Ok spec.Inv3)
    (sys0 : BioSystem) (sched : Nat → BioEvent)
    (hI0 : spec.Inv012 sys0) (hI3 : spec.Inv3 sys0)
    (hen3 : sys0.coreEnabled.get 3 = cfg.en3) (hfe : FifoEventsOkCfg cfg sys0.shared.fifoEvents)
    (hSched : ∀ i, spec.IsSpecEvent (sched i)) (hFair : AllCoresFair sched) :
    let tr := schedTrace sys0 sched
    BioLeadsTo (fun _ => True) (fun i => live012.Done (tr i)) ∧
    BioLeadsTo (fun _ => True) (fun i => live3.Done (tr i)) ∧
    BioLeadsTo (fun _ => True) (fun i => live012.Done (tr i) ∧ live3.Done (tr i)) := by
  let tr := schedTrace sys0 sched
  have hInv := paramSchedTrace_inv spec sys0 sched hI0 hI3 hen3 hfe hSched
  have hFrame : ∀ i,
      (spec.Ev012Ok (sched i) → StateEq3Cfg cfg (tr i) (tr (i + 1))) ∧
      (spec.Ev3Ok (sched i) → StateEq012Cfg cfg (tr i) (tr (i + 1))) ∧
      (isEventNeutral (sched i) = true →
        StateEq012Cfg cfg (tr i) (tr (i + 1)) ∧ StateEq3Cfg cfg (tr i) (tr (i + 1))) := fun i => by
    obtain ⟨hi0, hi3, he, hd⟩ := hInv i
    exact ⟨fun h1ok => (paramSpec_step012 spec (.refl cfg _) hi0 hi3 he hd h1ok).2.2.2.1,
      fun h2ok => (paramSpec_step3 spec (.refl cfg _) hi0 hi3 he hd h2ok).2.2.2.1,
      fun hN =>
        let r := paramSpec_stepN spec hi0 hi3 he hd hN
        ⟨r.2.2.1, r.2.2.2.1⟩⟩
  have hNoninc0 : ∀ i, live012.rank (tr (i + 1)) ≤ live012.rank (tr i) := fun i => by
    rcases hSched i with h1 | h2 | hN
    · exact live012.rank_noninc _ _ (hInv i).1 h1
    · rw [← live012.rank_eq012 _ _ ((hFrame i).2.1 h2)]
      exact Nat.le_refl _
    · rw [← live012.rank_eq012 _ _ ((hFrame i).2.2 hN).1]
      exact Nat.le_refl _
  have hNoninc3 : ∀ i, live3.rank (tr (i + 1)) ≤ live3.rank (tr i) := fun i => by
    rcases hSched i with h1 | h2 | hN
    · rw [← live3.rank_eq3 _ _ ((hFrame i).1 h1)]
      exact Nat.le_refl _
    · exact live3.rank_noninc _ _ (hInv i).2.1 h2
    · rw [← live3.rank_eq3 _ _ ((hFrame i).2.2 hN).2]
      exact Nat.le_refl _
  have hL0 : BioLeadsTo (fun _ => True) (fun i => live012.rank (tr i) = 0) :=
    coreFair_leadsTo_of_kahn_progress sched (fun i => live012.rank (tr i))
      (fun c i => c ≠ 3 ∧ live012.ReadyCore c (tr i)) hFair hNoninc0
      (fun i hp => live012.exists_ready _ (hInv i).1 hp)
      (fun c i ⟨hc, hR⟩ heq => ⟨hc, by
        rcases hSched i with h1 | h2 | hN
        · exact live012.ready_persist c _ _ (hInv i).1 hR h1 heq
        · exact live012.ready_eq012 c _ _ ((hFrame i).2.1 h2) hR
        · exact live012.ready_eq012 c _ _ ((hFrame i).2.2 hN).1 hR⟩)
      (fun c i clk ⟨_, hR⟩ hsk => by
        show live012.rank (stepSystem (tr i) (sched i)).1 < live012.rank (tr i)
        rw [hsk]
        exact live012.ready_dec c _ clk (hInv i).1 hR)
  have hL3 : BioLeadsTo (fun _ => True) (fun i => live3.rank (tr i) = 0) :=
    coreFair_leadsTo_of_kahn_progress sched (fun i => live3.rank (tr i))
      (fun c i => c = 3 ∧ 0 < live3.rank (tr i)) hFair hNoninc3
      (fun i hp => ⟨3, rfl, hp⟩) (fun _ _ ⟨hc, hp⟩ heq => ⟨hc, heq ▸ hp⟩)
      (fun c i clk ⟨hc, hp⟩ hsk => by
        subst hc
        show live3.rank (stepSystem (tr i) (sched i)).1 < live3.rank (tr i)
        rw [hsk]
        exact live3.step_dec _ clk (hInv i).2.1 hp)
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

/-- Single-step transition relation of `ParamThreePlusOneSpec cfg`. -/
def StepParam3Plus1 {cfg : PartitionCfg3Plus1} (spec : ParamThreePlusOneSpec cfg)
    (s s' : BioSystem) : Prop :=
  ∃ ev, spec.IsSpecEvent ev ∧ s' = (stepSystem s ev).1

/-- **`Safely` + Trace-Level Invariant Composition (`param3Plus1_safely_compose`).** -/
theorem param3Plus1_safely_compose {cfg : PartitionCfg3Plus1} (spec : ParamThreePlusOneSpec cfg)
    (Post : BioSystem → Prop)
    (hPost : ∀ s, spec.Inv012 s → spec.Inv3 s → s.coreEnabled.get 3 = cfg.en3 →
      FifoEventsOkCfg cfg s.shared.fifoEvents → Post s)
    (sys0 : BioSystem) (hI0 : spec.Inv012 sys0) (hI3 : spec.Inv3 sys0)
    (hen3 : sys0.coreEnabled.get 3 = cfg.en3) (hfe : FifoEventsOkCfg cfg sys0.shared.fifoEvents) :
    Safely (fun s R => ∀ s', StepParam3Plus1 spec s s' → R s') Post sys0 ∧
    (∀ evs, (∀ ev ∈ evs, spec.IsSpecEvent ev) → Post (runTrace sys0 evs)) :=
  ⟨⟨fun s => spec.Inv012 s ∧ spec.Inv3 s ∧ s.coreEnabled.get 3 = cfg.en3 ∧
      FifoEventsOkCfg cfg s.shared.fifoEvents,
    ⟨hI0, hI3, hen3, hfe⟩, fun s ⟨hi0, hi3, he, hd⟩ => Or.inl (hPost s hi0 hi3 he hd)⟩,
   fun evs hevs =>
    let ⟨_, _, hi0', hi3', he', hd'⟩ :=
      param3Plus1_trace_projection spec sys0 evs hI0 hI3 hen3 hfe hevs
    hPost _ hi0' hi3' he' hd'⟩

/-! ## 5. Constructive `Cluster012Bundle` + `Cluster3Bundle` Composition -/

/-- Self-contained Cluster `012` verification bundle parameterized by `cfg : PartitionCfg3Plus1`. -/
structure Cluster012Bundle (cfg : PartitionCfg3Plus1) where
  Inst           : Type
  SamePub        : Inst → Inst → Prop
  Ready          : Inst → BioSystem → Prop
  Inv            : Inst → BioSystem → Prop
  Done           : Inst → BioSystem → Prop
  EvOk           : BioEvent → Prop
  ev_sub         : ∀ ev, EvOk ev → isEvent012Cfg cfg ev = true
  ready_to_inv   : ∀ a s, Ready a s → Inv a s
  inv_eq         : ∀ a s₁ s₂, StateEq012Cfg cfg s₁ s₂ → Inv a s₁ → Inv a s₂
  inv_confined   : ∀ a s, Inv a s → ∀ cid : CoreId, cid ≠ 3 →
    Core012StepConfinedCfg cfg cid s ∧
    (s.coreEnabled.get cid = true → NoQuantumAccess cid (s.cores.get cid) s.shared)
  inv_step       : ∀ a s ev, Inv a s → EvOk ev →
    s.coreEnabled.get 3 = cfg.en3 → FifoEventsOkCfg cfg s.shared.fifoEvents →
    Inv a (stepSystem s ev).1
  inv_no_fifo3   : cfg.fifo3ToCluster3 = true → ∀ a s, Inv a s → ∀ c : CoreId, c ≠ 3 →
    ¬ CoreWritesFifo c 3 s ∧ ¬ CoreReadsFifo c 3 s
  inv_demux_free : ∀ a s, Inv a s →
    (∀ c₁ c₂, c₁ ≠ 3 → c₂ ≠ 3 → CoreWritesEvSet c₁ s → CoreWritesEvSet c₂ s → c₁ = c₂) ∧
    (∀ c₁ c₂, c₁ ≠ 3 → c₂ ≠ 3 → CoreWritesEvClr c₁ s → CoreWritesEvClr c₂ s → c₁ = c₂)
  inv_fifo_free  : ∀ a s, Inv a s → ∀ f : FifoId, (cfg.fifo3ToCluster3 = true → f ≠ 3) →
    (∀ c₁ c₂, c₁ ≠ 3 → c₂ ≠ 3 → CoreWritesFifo c₁ f s → CoreWritesFifo c₂ f s → c₁ = c₂) ∧
    (∀ c₁ c₂, c₁ ≠ 3 → c₂ ≠ 3 → CoreReadsFifo c₁ f s → CoreReadsFifo c₂ f s → c₁ = c₂)
  liveness       : ∀ a, ParamClusterLiveness012 cfg EvOk (Inv a)
  liveness_done  : ∀ a, (liveness a).Done = Done a
  ct             : ∀ a₁ a₂ s₁ s₂ evs, SamePub a₁ a₂ → Ready a₁ s₁ → Ready a₂ s₂ →
    (∀ ev ∈ evs, EvOk ev) →
    (∀ c : CoreId, c ≠ 3 → bioBusObsTrace c s₁ evs = bioBusObsTrace c s₂ evs) ∧
    (∀ c : CoreId, c ≠ 3 → corePcTrace c s₁ evs = corePcTrace c s₂ evs)

/-- Self-contained Cluster `3` verification bundle parameterized by `cfg : PartitionCfg3Plus1`. -/
structure Cluster3Bundle (cfg : PartitionCfg3Plus1) where
  Inst          : Type
  SamePub       : Inst → Inst → Prop
  Ready         : Inst → BioSystem → Prop
  Inv           : Inst → BioSystem → Prop
  Done          : Inst → BioSystem → Prop
  EvOk          : BioEvent → Prop
  ev_sub        : ∀ ev, EvOk ev → isEvent3Cfg cfg ev = true
  ready_en3     : ∀ b s, Ready b s → s.coreEnabled.get 3 = cfg.en3
  ready_to_inv  : ∀ b s, Ready b s → Inv b s
  inv_eq        : ∀ b s₁ s₂, StateEq3Cfg cfg s₁ s₂ → Inv b s₁ → Inv b s₂
  inv_confined  : ∀ b s, Inv b s →
    Core3StepConfinedCfg cfg s ∧
    (s.coreEnabled.get 3 = true → NoQuantumAccess 3 (s.cores.get 3) s.shared)
  inv_step      : ∀ b s ev, Inv b s → EvOk ev → Inv b (stepSystem s ev).1
  inv_no_ev     : ∀ b s, Inv b s → ¬ CoreWritesEvSet 3 s ∧ ¬ CoreWritesEvClr 3 s
  inv_no_fifo   : ∀ b s, Inv b s → ∀ f : FifoId, (cfg.fifo3ToCluster3 = true → f ≠ 3) →
    ¬ CoreWritesFifo 3 f s ∧ ¬ CoreReadsFifo 3 f s
  liveness      : ∀ b, ParamClusterLiveness3 cfg EvOk (Inv b)
  liveness_done : ∀ b, (liveness b).Done = Done b
  ct            : ∀ b₁ b₂ s₁ s₂ evs, SamePub b₁ b₂ → s₁.shared.filter = s₂.shared.filter →
    Ready b₁ s₁ → Ready b₂ s₂ → (∀ ev ∈ evs, EvOk ev) →
    bioBusObsTrace 3 s₁ evs = bioBusObsTrace 3 s₂ evs ∧
    corePcTrace 3 s₁ evs = corePcTrace 3 s₂ evs

/-- Constructive `ParamThreePlusOneSpec cfg` obtained by composing ANY `Cluster012Bundle cfg`
with ANY `Cluster3Bundle cfg`. -/
noncomputable def composeSpec {cfg : PartitionCfg3Plus1}
    (b012 : Cluster012Bundle cfg) (b3 : Cluster3Bundle cfg)
    (a : b012.Inst) (b : b3.Inst) : ParamThreePlusOneSpec cfg where
  Inv012 := b012.Inv a
  Inv3 := b3.Inv b
  Ev012Ok := b012.EvOk
  Ev3Ok := b3.EvOk
  ev012_sub := b012.ev_sub
  ev3_sub := b3.ev_sub
  inv012_eq := b012.inv_eq a
  inv3_eq := b3.inv_eq b
  inv012_confined := b012.inv_confined a
  inv3_confined := b3.inv_confined b
  inv012_step := b012.inv_step a
  inv3_step := b3.inv_step b

/-- Joint permitted-event predicate of two composed cluster bundles. -/
def IsComposedEvent {cfg : PartitionCfg3Plus1}
    (b012 : Cluster012Bundle cfg) (b3 : Cluster3Bundle cfg) (ev : BioEvent) : Prop :=
  b012.EvOk ev ∨ b3.EvOk ev ∨ isEventNeutral ev = true

private theorem project012Cfg_mem_ev012 {cfg : PartitionCfg3Plus1}
    {b012 : Cluster012Bundle cfg} {b3 : Cluster3Bundle cfg} {evs : List BioEvent}
    (hevs : ∀ ev ∈ evs, IsComposedEvent b012 b3 ev) :
    ∀ ev ∈ project012Cfg cfg evs, b012.EvOk ev := by
  intro ev hev
  obtain ⟨hm, hf⟩ := List.mem_filter.mp hev
  rcases hevs ev hm with h0 | h3 | hN
  · exact h0
  · exact absurd ⟨hf, b3.ev_sub ev h3⟩ (isEvent012Cfg_isEvent3Cfg_disjoint cfg ev)
  · cases ev <;> simp_all [isEventNeutral, isEvent012Cfg]

private theorem project3Cfg_mem_ev3 {cfg : PartitionCfg3Plus1}
    {b012 : Cluster012Bundle cfg} {b3 : Cluster3Bundle cfg} {evs : List BioEvent}
    (hevs : ∀ ev ∈ evs, IsComposedEvent b012 b3 ev) :
    ∀ ev ∈ project3Cfg cfg evs, b3.EvOk ev := by
  intro ev hev
  obtain ⟨hm, hf⟩ := List.mem_filter.mp hev
  rcases hevs ev hm with h0 | h3 | hN
  · exact absurd ⟨b012.ev_sub ev h0, hf⟩ (isEvent012Cfg_isEvent3Cfg_disjoint cfg ev)
  · exact h3
  · cases ev <;> simp_all [isEventNeutral, isEvent3Cfg]

/-- **One-Shot Constructive `Cluster012Bundle ⊗ Cluster3Bundle` Composition Theorem.** -/
theorem compose_clusters_3plus1 {cfg : PartitionCfg3Plus1}
    (b012 : Cluster012Bundle cfg) (b3 : Cluster3Bundle cfg) :
    (∀ (a : b012.Inst) (b : b3.Inst) (s₀ : BioSystem) (evs : List BioEvent),
      b012.Ready a s₀ → b3.Ready b s₀ → FifoEventsOkCfg cfg s₀.shared.fifoEvents →
      (∀ ev ∈ evs, IsComposedEvent b012 b3 ev) →
      let sf := runTrace s₀ evs
      StateEq012Cfg cfg sf (runTrace s₀ (project012Cfg cfg evs)) ∧
      StateEq3Cfg cfg sf (runTrace s₀ (project3Cfg cfg evs)) ∧
      b012.Inv a sf ∧ b3.Inv b sf ∧
      sf.coreEnabled.get 3 = cfg.en3 ∧ FifoEventsOkCfg cfg sf.shared.fifoEvents) ∧
    (∀ (a : b012.Inst) (b : b3.Inst) (s₀ : BioSystem),
      b012.Ready a s₀ → b3.Ready b s₀ → FifoEventsOkCfg cfg s₀.shared.fifoEvents →
      Safely (fun s R => ∀ s', StepParam3Plus1 (composeSpec b012 b3 a b) s s' → R s')
        (fun s => b012.Inv a s ∧ b3.Inv b s) s₀) ∧
    (∀ (a : b012.Inst) (b : b3.Inst),
      PriorityDemuxRaceFree (fun s => b012.Inv a s ∧ b3.Inv b s)
        CoreWritesEvSet CoreWritesEvClr ∧
      FifoSingleWriterReaderFree (fun s => b012.Inv a s ∧ b3.Inv b s)) ∧
    (∀ (s₀ : BioSystem) (evs : List BioEvent) (widx : BitVec 30),
      FilterProtectsWord s₀.shared.filter widx →
      (∀ ev ∈ evs, EventPreservesProtectedExtWord widx ev) →
      (runTrace s₀ evs).shared.extMem.readWord widx = s₀.shared.extMem.readWord widx ∧
      (runTrace s₀ evs).shared.filter = s₀.shared.filter) ∧
    (∀ (a₁ a₂ : b012.Inst) (b₁ b₂ : b3.Inst) (s₁ s₂ : BioSystem) (evs : List BioEvent),
      b012.SamePub a₁ a₂ → b3.SamePub b₁ b₂ → s₁.shared.filter = s₂.shared.filter →
      b012.Ready a₁ s₁ → b012.Ready a₂ s₂ → b3.Ready b₁ s₁ → b3.Ready b₂ s₂ →
      FifoEventsOkCfg cfg s₁.shared.fifoEvents → FifoEventsOkCfg cfg s₂.shared.fifoEvents →
      (∀ ev ∈ evs, IsComposedEvent b012 b3 ev) →
      (∀ c : CoreId, bioBusObsTrace c s₁ evs = bioBusObsTrace c s₂ evs) ∧
      (∀ c : CoreId, corePcTrace c s₁ evs = corePcTrace c s₂ evs)) ∧
    (∀ (a : b012.Inst) (b : b3.Inst) (s₀ : BioSystem) (sched : Nat → BioEvent),
      b012.Ready a s₀ → b3.Ready b s₀ → FifoEventsOkCfg cfg s₀.shared.fifoEvents →
      (∀ i, IsComposedEvent b012 b3 (sched i)) → AllCoresFair sched →
      let tr := schedTrace s₀ sched
      BioLeadsTo (fun _ => True) (fun i => b012.Done a (tr i)) ∧
      BioLeadsTo (fun _ => True) (fun i => b3.Done b (tr i)) ∧
      BioLeadsTo (fun _ => True) (fun i => b012.Done a (tr i) ∧ b3.Done b (tr i))) ∧
    (∀ (b : b3.Inst) (s : BioSystem) (im0 im1 im2 : List (BitVec 32)),
      b3.Inv b s → s.coreEnabled.get 3 = cfg.en3 →
      let sf := runTrace s (hostReload012CfgEvs cfg im0 im1 im2)
      StateEq3Cfg cfg s sf ∧ b3.Inv b sf) := by
  refine ⟨fun a b s₀ evs hR0 hR3 hfe hevs =>
      param3Plus1_trace_projection (composeSpec b012 b3 a b) s₀ evs
        (b012.ready_to_inv a s₀ hR0) (b3.ready_to_inv b s₀ hR3) (b3.ready_en3 b s₀ hR3) hfe hevs,
    fun a b s₀ hR0 hR3 hfe =>
      (param3Plus1_safely_compose (composeSpec b012 b3 a b)
        (fun s => b012.Inv a s ∧ b3.Inv b s) (fun _ h0 h3 _ _ => ⟨h0, h3⟩)
        s₀ (b012.ready_to_inv a s₀ hR0) (b3.ready_to_inv b s₀ hR3)
        (b3.ready_en3 b s₀ hR3) hfe).1,
    fun a b => param3Plus1_hw_contention_free (composeSpec b012 b3 a b)
      (b3.inv_no_ev b) (b3.inv_no_fifo b) (fun hT => b012.inv_no_fifo3 hT a)
      (b012.inv_demux_free a) (b012.inv_fifo_free a),
    fun s₀ evs widx hprot hevs => threePlusOne_filter_isolation s₀ evs widx hprot hevs,
    fun a₁ a₂ b₁ b₂ s₁ s₂ evs hS0 hS3 hFlt hR0₁ hR0₂ hR3₁ hR3₂ hfe₁ hfe₂ hevs => ?_,
    fun a b s₀ sched hR0 hR3 hfe hSched hFair => ?_,
    fun b s im0 im1 im2 hI3 hen3 =>
      let hRel := (hostReload012CfgEvs_preserves_3 cfg s im0 im1 im2 hen3).1
      ⟨hRel, b3.inv_eq b s _ hRel hI3⟩⟩
  · let spA := composeSpec b012 b3 a₁ b₁
    let spB := composeSpec b012 b3 a₂ b₂
    let spU : ParamThreePlusOneSpec cfg :=
      { Inv012 := fun s => spA.Inv012 s ∨ spB.Inv012 s
        Inv3 := fun s => spA.Inv3 s ∨ spB.Inv3 s
        Ev012Ok := b012.EvOk, Ev3Ok := b3.EvOk
        ev012_sub := b012.ev_sub, ev3_sub := b3.ev_sub
        inv012_eq := fun s₁ s₂ h012 h =>
          h.elim (fun hA => .inl (spA.inv012_eq s₁ s₂ h012 hA))
            (fun hB => .inr (spB.inv012_eq s₁ s₂ h012 hB))
        inv3_eq := fun s₁ s₂ h3 h =>
          h.elim (fun hA => .inl (spA.inv3_eq s₁ s₂ h3 hA))
            (fun hB => .inr (spB.inv3_eq s₁ s₂ h3 hB))
        inv012_confined := fun s h cid hc3 =>
          h.elim (fun hA => spA.inv012_confined s hA cid hc3)
            (fun hB => spB.inv012_confined s hB cid hc3)
        inv3_confined := fun s h => h.elim (spA.inv3_confined s) (spB.inv3_confined s)
        inv012_step := fun s ev h hev he hd =>
          h.elim (fun hA => .inl (spA.inv012_step s ev hA hev he hd))
            (fun hB => .inr (spB.inv012_step s ev hB hev he hd))
        inv3_step := fun s ev h hev =>
          h.elim (fun hA => .inl (spA.inv3_step s ev hA hev))
            (fun hB => .inr (spB.inv3_step s ev hB hev)) }
    have hCt0 := b012.ct a₁ a₂ s₁ s₂ (project012Cfg cfg evs) hS0 hR0₁ hR0₂
      (project012Cfg_mem_ev012 hevs)
    have hCt3 := b3.ct b₁ b₂ s₁ s₂ (project3Cfg cfg evs) hS3 hFlt hR3₁ hR3₂
      (project3Cfg_mem_ev3 hevs)
    exact param3Plus1_universal_ct_compose spU s₁ s₂ evs
      (.inl (b012.ready_to_inv a₁ s₁ hR0₁)) (.inl (b3.ready_to_inv b₁ s₁ hR3₁))
      (.inr (b012.ready_to_inv a₂ s₂ hR0₂)) (.inr (b3.ready_to_inv b₂ s₂ hR3₂))
      (b3.ready_en3 b₁ s₁ hR3₁) (b3.ready_en3 b₂ s₂ hR3₂) hfe₁ hfe₂ hevs
      hCt0.1 hCt3.1 hCt0.2 hCt3.2
  · have hL := param3Plus1_coreFair_liveness_compose (composeSpec b012 b3 a b)
      (b012.liveness a) (b3.liveness b) s₀ sched
      (b012.ready_to_inv a s₀ hR0) (b3.ready_to_inv b s₀ hR3)
      (b3.ready_en3 b s₀ hR3) hfe hSched hFair
    rwa [b012.liveness_done a, b3.liveness_done b] at hL

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
