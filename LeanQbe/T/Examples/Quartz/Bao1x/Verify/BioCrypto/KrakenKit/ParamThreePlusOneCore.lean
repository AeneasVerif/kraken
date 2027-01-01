/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.StaticThreePlusOne

/-!
# Parametric Inhabited `3+1` Partition Core (`KrakenKit.ParamThreePlusOneCore`)

Core definitions, external-bus observation, behavioral step confinement, frame/congruence,
step commutation, and `ParamThreePlusOneSpec` for the parametric `3+1` composition framework
(re-exported publicly by `KrakenKit.ParamThreePlusOne`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

/-! ## 1. Parametric `3+1` Partition Configuration, State Equivalence & Event Projection -/

/-- Parametric `3+1` hardware partition configuration:
- `en3`: fixed Core `3` enable bit preserved across Cluster `012` host control actions.
- `fifo3ToCluster3`: when `true`, FIFO `3` belongs to Cluster `3`; when `false`, all 4 FIFOs
  belong to Cluster `012` and Core `3` uses BDMA `extMem`/`filter` only. -/
structure PartitionCfg3Plus1 where
  en3             : Bool
  fifo3ToCluster3 : Bool
  deriving Repr, BEq, DecidableEq

/-- Canonical BaoWeb `3+1` config: Core `3` enabled, BDMA-only (`fifo3ToCluster3 = false`). -/
def PartitionCfg3Plus1.baoWebDma : PartitionCfg3Plus1 :=
  { en3 := true, fifo3ToCluster3 := false }

/-- Extra FIFO-event disjointness predicate required only when FIFO `3` belongs to Cluster `3`. -/
def FifoEventsOkCfg (cfg : PartitionCfg3Plus1) (fe : FifoEventConfig) : Prop :=
  if cfg.fifo3ToCluster3 then FifoEventsDisjointFrom3 fe else True

theorem fifoEventsOkCfg_default (cfg : PartitionCfg3Plus1) :
    FifoEventsOkCfg cfg ({} : FifoEventConfig) := by
  unfold FifoEventsOkCfg
  cases cfg.fifo3ToCluster3
  · trivial
  · exact fifoEventsDisjointFrom3_default

/-- Parametric Cluster `012` state equality (`StateEq012Cfg`). -/
def StateEq012Cfg (cfg : PartitionCfg3Plus1) (s₁ s₂ : BioSystem) : Prop :=
  (∀ c : CoreId, c ≠ 3 → s₁.cores.get c = s₂.cores.get c) ∧
  (∀ c : CoreId, c ≠ 3 → s₁.coreEnabled.get c = s₂.coreEnabled.get c) ∧
  (∀ c : CoreId, c ≠ 3 → s₁.shared.imems.get c = s₂.shared.imems.get c) ∧
  (∀ f : FifoId, (cfg.fifo3ToCluster3 = true → f ≠ 3) →
    s₁.shared.fifos.get f = s₂.shared.fifos.get f) ∧
  s₁.shared.eventBits = s₂.shared.eventBits ∧
  s₁.shared.fifoEvents = s₂.shared.fifoEvents

/-- Parametric Cluster `3` state equality (`StateEq3Cfg`). -/
def StateEq3Cfg (cfg : PartitionCfg3Plus1) (s₁ s₂ : BioSystem) : Prop :=
  s₁.cores.get 3 = s₂.cores.get 3 ∧
  s₁.coreEnabled.get 3 = s₂.coreEnabled.get 3 ∧
  s₁.shared.imems.get 3 = s₂.shared.imems.get 3 ∧
  (cfg.fifo3ToCluster3 = true → s₁.shared.fifos.get 3 = s₂.shared.fifos.get 3) ∧
  s₁.shared.extMem = s₂.shared.extMem ∧
  s₁.shared.filter = s₂.shared.filter

theorem StateEq012Cfg.refl (cfg : PartitionCfg3Plus1) (s : BioSystem) : StateEq012Cfg cfg s s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩

theorem StateEq012Cfg.symm {cfg : PartitionCfg3Plus1} {s₁ s₂ : BioSystem}
    (h : StateEq012Cfg cfg s₁ s₂) : StateEq012Cfg cfg s₂ s₁ :=
  ⟨fun c hc => (h.1 c hc).symm, fun c hc => (h.2.1 c hc).symm,
   fun c hc => (h.2.2.1 c hc).symm, fun f hf => (h.2.2.2.1 f hf).symm,
   h.2.2.2.2.1.symm, h.2.2.2.2.2.symm⟩

theorem StateEq012Cfg.trans {cfg : PartitionCfg3Plus1} {s₁ s₂ s₃ : BioSystem}
    (h₁ : StateEq012Cfg cfg s₁ s₂) (h₂ : StateEq012Cfg cfg s₂ s₃) : StateEq012Cfg cfg s₁ s₃ :=
  ⟨fun c hc => (h₁.1 c hc).trans (h₂.1 c hc), fun c hc => (h₁.2.1 c hc).trans (h₂.2.1 c hc),
   fun c hc => (h₁.2.2.1 c hc).trans (h₂.2.2.1 c hc),
   fun f hf => (h₁.2.2.2.1 f hf).trans (h₂.2.2.2.1 f hf),
   h₁.2.2.2.2.1.trans h₂.2.2.2.2.1, h₁.2.2.2.2.2.trans h₂.2.2.2.2.2⟩

theorem StateEq3Cfg.refl (cfg : PartitionCfg3Plus1) (s : BioSystem) : StateEq3Cfg cfg s s :=
  ⟨rfl, rfl, rfl, fun _ => rfl, rfl, rfl⟩

theorem StateEq3Cfg.symm {cfg : PartitionCfg3Plus1} {s₁ s₂ : BioSystem}
    (h : StateEq3Cfg cfg s₁ s₂) : StateEq3Cfg cfg s₂ s₁ :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, fun hf => (h.2.2.2.1 hf).symm,
   h.2.2.2.2.1.symm, h.2.2.2.2.2.symm⟩

theorem StateEq3Cfg.trans {cfg : PartitionCfg3Plus1} {s₁ s₂ s₃ : BioSystem}
    (h₁ : StateEq3Cfg cfg s₁ s₂) (h₂ : StateEq3Cfg cfg s₂ s₃) : StateEq3Cfg cfg s₁ s₃ :=
  ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.1.trans h₂.2.2.1,
   fun hf => (h₁.2.2.2.1 hf).trans (h₂.2.2.2.1 hf),
   h₁.2.2.2.2.1.trans h₂.2.2.2.2.1, h₁.2.2.2.2.2.trans h₂.2.2.2.2.2⟩

theorem stateEq012Cfg_of_viewEq (cfg : PartitionCfg3Plus1) {s₁ s₂ : BioSystem}
    (h : BioCryptoViewEq s₁ s₂) : StateEq012Cfg cfg s₁ s₂ :=
  ⟨fun _ _ => by rw [h.1], fun _ _ => by rw [h.2.1], fun _ _ => by rw [h.2.2.1],
   fun _ _ => by rw [h.2.2.2.1], h.2.2.2.2.1, h.2.2.2.2.2.1⟩

theorem stateEq3Cfg_of_viewEq (cfg : PartitionCfg3Plus1) {s₁ s₂ : BioSystem}
    (h : BioCryptoViewEq s₁ s₂) : StateEq3Cfg cfg s₁ s₂ :=
  ⟨by rw [h.1], by rw [h.2.1], by rw [h.2.2.1], fun _ => by rw [h.2.2.2.1],
   h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

theorem stateEq012Cfg_to_stateEq012 {cfg : PartitionCfg3Plus1} {s₁ s₂ : BioSystem}
    (h : StateEq012Cfg cfg s₁ s₂) : StateEq012 s₁ s₂ :=
  ⟨h.1, h.2.1, h.2.2.1, fun f hf => h.2.2.2.1 f (fun _ => hf), h.2.2.2.2.1, h.2.2.2.2.2⟩

theorem stateEq012_to_stateEq012Cfg {cfg : PartitionCfg3Plus1} (hf : cfg.fifo3ToCluster3 = true)
    {s₁ s₂ : BioSystem} (h : StateEq012 s₁ s₂) : StateEq012Cfg cfg s₁ s₂ :=
  ⟨h.1, h.2.1, h.2.2.1, fun f hne => h.2.2.2.1 f (hne hf), h.2.2.2.2.1, h.2.2.2.2.2⟩

theorem stateEq3Cfg_iff_stateEq3 {cfg : PartitionCfg3Plus1} (hf : cfg.fifo3ToCluster3 = true)
    {s₁ s₂ : BioSystem} : StateEq3Cfg cfg s₁ s₂ ↔ StateEq3 s₁ s₂ :=
  ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1 hf, h.2.2.2.2.1, h.2.2.2.2.2⟩,
   fun h => ⟨h.1, h.2.1, h.2.2.1, fun _ => h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩

private theorem vec4_ext_cfg {α : Type} {u v : Vec4 α}
    (h012 : ∀ i : Fin 4, i ≠ 3 → u.get i = v.get i) (h3 : u.get 3 = v.get 3) : u = v := by
  cases u
  cases v
  exact congr (congr (congr (congrArg Vec4.mk (h012 0 (by decide))) (h012 1 (by decide)))
    (h012 2 (by decide))) h3

theorem stateEq012Cfg_fifos_eq {cfg : PartitionCfg3Plus1} (hf : cfg.fifo3ToCluster3 = false)
    {s₁ s₂ : BioSystem} (h : StateEq012Cfg cfg s₁ s₂) : s₁.shared.fifos = s₂.shared.fifos :=
  vec4_ext_cfg (fun i _ => h.2.2.2.1 i fun hT => absurd (hf.symm.trans hT) (by decide))
    (h.2.2.2.1 3 fun hT => absurd (hf.symm.trans hT) (by decide))

theorem bioSystem_eq_of_eq012Cfg_eq3Cfg {cfg : PartitionCfg3Plus1} {s₁ s₂ : BioSystem}
    (h012 : StateEq012Cfg cfg s₁ s₂) (h3 : StateEq3Cfg cfg s₁ s₂)
    (hqe : s₁.quantumEpoch = s₂.quantumEpoch) (hgpio : s₁.shared.gpio = s₂.shared.gpio)
    (hirq : s₁.shared.irqCfg = s₂.shared.irqCfg) : s₁ = s₂ := by
  rcases s₁ with ⟨c1, ce1, qe1, ⟨f1, g1, eb1, fe1, im1, em1, fl1, iq1⟩⟩
  rcases s₂ with ⟨c2, ce2, qe2, ⟨f2, g2, eb2, fe2, im2, em2, fl2, iq2⟩⟩
  have hf : f1 = f2 := by
    cases hmode : cfg.fifo3ToCluster3 with
    | true => exact vec4_ext_cfg (fun i hi => h012.2.2.2.1 i fun _ => hi) (h3.2.2.2.1 hmode)
    | false => exact stateEq012Cfg_fifos_eq hmode h012
  have hsh : BioSharedState.mk f1 g1 eb1 fe1 im1 em1 fl1 iq1 =
      BioSharedState.mk f2 g2 eb2 fe2 im2 em2 fl2 iq2 :=
    congr (congr (congr (congr (congr (congr (congr (congrArg BioSharedState.mk hf) hgpio)
      h012.2.2.2.2.1) h012.2.2.2.2.2) (vec4_ext_cfg h012.2.2.1 h3.2.2.1))
      h3.2.2.2.2.1) h3.2.2.2.2.2) hirq
  exact congr (congr (congr (congrArg BioSystem.mk (vec4_ext_cfg h012.1 h3.1))
    (vec4_ext_cfg h012.2.1 h3.2.1)) hqe) hsh

/-- Events strictly belonging to Cluster `012` under `cfg`. -/
def isEvent012Cfg (cfg : PartitionCfg3Plus1) : BioEvent → Bool
  | .coreStep cid _ | .host (.writeImem cid _ _) | .host (.loadImem cid _ _) => cid != 3
  | .host (.setCoreCtrl en restart) => (en.getLsbD 3 == cfg.en3) && !restart.getLsbD 3
  | .host (.pushFifo fid _) | .host (.popFifo fid) => if cfg.fifo3ToCluster3 then fid != 3 else true
  | .host (.clearFifos mask) => if cfg.fifo3ToCluster3 then !mask.getLsbD 3 else true
  | .host (.setEvents _) | .host (.clearEvents _) => true
  | .host (.configFifoEvents cfgFe) =>
    if cfg.fifo3ToCluster3 then fifoEventsDisjointFrom3Bool cfgFe else true
  | _ => false

/-- Events strictly belonging to Cluster `3` under `cfg`. -/
def isEvent3Cfg (cfg : PartitionCfg3Plus1) : BioEvent → Bool
  | .coreStep cid _ | .host (.writeImem cid _ _) | .host (.loadImem cid _ _) => cid == 3
  | .host (.pushFifo fid _) | .host (.popFifo fid) =>
    if cfg.fifo3ToCluster3 then fid == 3 else false
  | .host (.clearFifos mask) => if cfg.fifo3ToCluster3 then mask == 0b1000#4 else false
  | .host (.writeExtWord _ _) | .host (.configFilter _) => true
  | _ => false

/-- Trusted Cluster `012` events: excludes untrusted `.host (.writeImem ...)` / `.loadImem`. -/
def isTrustedEvent012Cfg (cfg : PartitionCfg3Plus1) : BioEvent → Bool
  | .host (.writeImem _ _ _) | .host (.loadImem _ _ _) => false
  | ev => isEvent012Cfg cfg ev

/-- Trusted Cluster `3` events: excludes untrusted `.host (.writeImem ...)` / `.loadImem`. -/
def isTrustedEvent3Cfg (cfg : PartitionCfg3Plus1) : BioEvent → Bool
  | .host (.writeImem _ _ _) | .host (.loadImem _ _ _) => false
  | ev => isEvent3Cfg cfg ev

theorem isTrustedEvent012Cfg_sub (cfg : PartitionCfg3Plus1) (ev : BioEvent)
    (h : isTrustedEvent012Cfg cfg ev = true) : isEvent012Cfg cfg ev = true := by
  cases ev with
  | host act => cases act <;> first | exact h | cases h
  | _ => exact h

theorem isTrustedEvent3Cfg_sub (cfg : PartitionCfg3Plus1) (ev : BioEvent)
    (h : isTrustedEvent3Cfg cfg ev = true) : isEvent3Cfg cfg ev = true := by
  cases ev with
  | host act => cases act <;> first | exact h | cases h
  | _ => exact h

/-- Any valid `3+1` system event under `cfg`. -/
def IsEvent3Plus1Cfg (cfg : PartitionCfg3Plus1) (ev : BioEvent) : Prop :=
  isEvent012Cfg cfg ev = true ∨ isEvent3Cfg cfg ev = true ∨ isEventNeutral ev = true

theorem isEvent012Cfg_isEvent3Cfg_disjoint (cfg : PartitionCfg3Plus1) (ev : BioEvent) :
    ¬ (isEvent012Cfg cfg ev = true ∧ isEvent3Cfg cfg ev = true) := by
  rintro ⟨h1, h2⟩
  cases ev with
  | coreStep cid _ =>
    change (cid != 3) = true at h1
    change (cid == 3) = true at h2
    rw [bne_iff_ne] at h1
    rw [beq_iff_eq] at h2
    exact h1 h2
  | host act =>
    cases act with
    | writeImem cid _ _ | loadImem cid _ _ =>
      change (cid != 3) = true at h1
      change (cid == 3) = true at h2
      rw [bne_iff_ne] at h1
      rw [beq_iff_eq] at h2
      exact h1 h2
    | pushFifo fid _ | popFifo fid =>
      cases hmode : cfg.fifo3ToCluster3 with
      | false =>
        change (if cfg.fifo3ToCluster3 then fid == 3 else false) = true at h2
        rw [hmode] at h2
        cases h2
      | true =>
        change (if cfg.fifo3ToCluster3 then fid != 3 else true) = true at h1
        change (if cfg.fifo3ToCluster3 then fid == 3 else false) = true at h2
        simp only [hmode, ↓reduceIte, bne_iff_ne] at h1
        simp only [hmode, ↓reduceIte, beq_iff_eq] at h2
        exact h1 h2
    | clearFifos mask =>
      cases hmode : cfg.fifo3ToCluster3 with
      | false =>
        change (if cfg.fifo3ToCluster3 then mask == 0b1000#4 else false) = true at h2
        rw [hmode] at h2
        cases h2
      | true =>
        change (if cfg.fifo3ToCluster3 then !mask.getLsbD 3 else true) = true at h1
        change (if cfg.fifo3ToCluster3 then mask == 0b1000#4 else false) = true at h2
        simp only [hmode, ↓reduceIte] at h1 h2
        rw [beq_iff_eq] at h2
        subst h2
        exact absurd h1 (by decide)
    | _ => first | exact Bool.noConfusion h1 | exact Bool.noConfusion h2
  | _ => cases h1

/-- Project an interleaved `3+1` trace onto Cluster `012` under `cfg`. -/
noncomputable def project012Cfg (cfg : PartitionCfg3Plus1) (evs : List BioEvent) :
    List BioEvent :=
  evs.filter (isEvent012Cfg cfg)

/-- Project an interleaved `3+1` trace onto Cluster `3` under `cfg`. -/
noncomputable def project3Cfg (cfg : PartitionCfg3Plus1) (evs : List BioEvent) :
    List BioEvent :=
  evs.filter (isEvent3Cfg cfg)

/-! ## 2. External Bus Observation (`bioBusObs`, `bioBusObsTrace`) & Step Confinement -/

/-- External BDMA bus address projection (`none` for private 4 KiB SRAM and unmapped addresses;
`some busAddr` for BDMA peripheral/memory bus transactions). -/
def busAddrOfFilter? (cfg : FilterConfig) (addr : BitVec 32) : Option (BitVec 32) :=
  match routeAddr cfg addr with
  | .bdmaPeri busAddr _ | .bdmaMem busAddr _ => some busAddr
  | .localRam _ | .bdmaUnmapped => none

theorem busAddrOfFilter_localRam (cfg : FilterConfig) (addr : BitVec 32)
    (h : isLocalRamAddr addr = true) : busAddrOfFilter? cfg addr = none := by
  simp [busAddrOfFilter?, routeAddr_of_isLocalRamAddr cfg addr h]

/-- Zero-Kraken-TCB external-bus CT observation `(pc, busAddr?, stepStatus)` for core `cid`. -/
noncomputable def bioBusObs (cid : CoreId) (sys : BioSystem) (clk : BitVec 30) : BioObsEvent :=
  let obs := bioCoreObs cid sys clk
  { obs with memAddr? := obs.memAddr?.bind (busAddrOfFilter? sys.shared.filter) }

/-- Per-core external-bus observation trace along an arbitrary `BioEvent` trace. -/
noncomputable def bioBusObsTrace (cid : CoreId) : BioSystem → List BioEvent → List BioObsEvent
  | _, [] => []
  | sys, ev :: rest =>
    let restTr := bioBusObsTrace cid (stepSystem sys ev).1 rest
    match ev with
    | .coreStep c clk => if c == cid then bioBusObs cid sys clk :: restTr else restTr
    | _ => restTr

/-- Behavioral Cluster `012` single-step confinement under `cfg` (zero Kraken types). -/
def Core012StepConfinedCfg (cfg : PartitionCfg3Plus1) (cid : CoreId) (s : BioSystem) : Prop :=
  ∀ (s' : BioSystem) (clk : BitVec 30), StateEq012Cfg cfg s s' →
    FifoEventsOkCfg cfg s.shared.fifoEvents →
    let r₁ := stepSystem s (.coreStep cid clk)
    let r₂ := stepSystem s' (.coreStep cid clk)
    r₁.2 = r₂.2 ∧ bioBusObs cid s clk = bioBusObs cid s' clk ∧
    (bioBusObs cid s clk).memAddr? = none ∧ StateEq012Cfg cfg r₁.1 r₂.1 ∧
    StateEq3Cfg cfg s' r₂.1 ∧ r₂.1.quantumEpoch = s'.quantumEpoch ∧
    r₂.1.shared.gpio = s'.shared.gpio ∧ r₂.1.shared.irqCfg = s'.shared.irqCfg

/-- Behavioral Cluster `3` single-step confinement under `cfg` (zero Kraken types). -/
def Core3StepConfinedCfg (cfg : PartitionCfg3Plus1) (s : BioSystem) : Prop :=
  ∀ (s' : BioSystem) (clk : BitVec 30), StateEq3Cfg cfg s s' →
    let r₁ := stepSystem s (.coreStep 3 clk)
    let r₂ := stepSystem s' (.coreStep 3 clk)
    r₁.2 = r₂.2 ∧ bioBusObs 3 s clk = bioBusObs 3 s' clk ∧
    StateEq3Cfg cfg r₁.1 r₂.1 ∧ StateEq012Cfg cfg s' r₂.1 ∧
    r₂.1.quantumEpoch = s'.quantumEpoch ∧ r₂.1.shared.gpio = s'.shared.gpio ∧
    r₂.1.shared.irqCfg = s'.shared.irqCfg

theorem core012StepConfinedCfg_of_eq012 {cfg : PartitionCfg3Plus1} {cid : CoreId}
    {s₁ s₂ : BioSystem} (h012 : StateEq012Cfg cfg s₁ s₂)
    (hconf : Core012StepConfinedCfg cfg cid s₁) : Core012StepConfinedCfg cfg cid s₂ :=
  fun s₃ clk h23 hfe2 =>
    let hfe1 := h012.2.2.2.2.2 ▸ hfe2
    let h12 := hconf s₂ clk h012 hfe1
    let h13 := hconf s₃ clk (h012.trans h23) hfe1
    ⟨h12.1.symm.trans h13.1, h12.2.1.symm.trans h13.2.1, h12.2.1.symm ▸ h12.2.2.1,
     h12.2.2.2.1.symm.trans h13.2.2.2.1, h13.2.2.2.2.1, h13.2.2.2.2.2.1,
     h13.2.2.2.2.2.2.1, h13.2.2.2.2.2.2.2⟩

theorem core3StepConfinedCfg_of_eq3 {cfg : PartitionCfg3Plus1} {s₁ s₂ : BioSystem}
    (h3 : StateEq3Cfg cfg s₁ s₂) (hconf : Core3StepConfinedCfg cfg s₁) :
    Core3StepConfinedCfg cfg s₂ := fun s₃ clk h23 =>
  let h12 := hconf s₂ clk h3
  let h13 := hconf s₃ clk (h3.trans h23)
  ⟨h12.1.symm.trans h13.1, h12.2.1.symm.trans h13.2.1, h12.2.2.1.symm.trans h13.2.2.1,
   h13.2.2.2.1, h13.2.2.2.2.1, h13.2.2.2.2.2.1, h13.2.2.2.2.2.2⟩

private theorem bioBusObs_eq_of_parts {cid : CoreId} {s s' : BioSystem} {clk : BitVec 30}
    (hpc : (bioCoreObs cid s clk).pc = (bioCoreObs cid s' clk).pc)
    (hst : (bioCoreObs cid s clk).status = (bioCoreObs cid s' clk).status)
    (h1 : (bioBusObs cid s clk).memAddr? = none)
    (h2 : (bioBusObs cid s' clk).memAddr? = none) :
    bioBusObs cid s clk = bioBusObs cid s' clk := by
  cases hb1 : bioBusObs cid s clk
  cases hb2 : bioBusObs cid s' clk
  rw [hb1] at h1
  rw [hb2] at h2
  have hp1 : (bioBusObs cid s clk).pc = (bioCoreObs cid s clk).pc := rfl
  have hp2 : (bioBusObs cid s' clk).pc = (bioCoreObs cid s' clk).pc := rfl
  have hs1 : (bioBusObs cid s clk).status = (bioCoreObs cid s clk).status := rfl
  have hs2 : (bioBusObs cid s' clk).status = (bioCoreObs cid s' clk).status := rfl
  rw [hb1] at hp1 hs1
  rw [hb2] at hp2 hs2
  simp only [BioObsEvent.mk.injEq]
  exact ⟨hp1.trans (hpc.trans hp2.symm), h1.trans h2.symm, hs1.trans (hst.trans hs2.symm)⟩

private theorem bioBusObs_localRam_none {cid : CoreId} {s : BioSystem} {clk : BitVec 30}
    (hconf : Core012ConfinedAt cid (s.cores.get cid) s.shared) :
    (bioBusObs cid s clk).memAddr? = none := by
  dsimp only [bioBusObs, bioCoreObs]
  cases hen : s.coreEnabled.get cid with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hma : bioStepMemAddr? cid (s.cores.get cid) s.shared { quantum := false, clkCount := clk }
    · rfl
    · rename_i a
      have hloc : isLocalRamAddr a = true := by
        have hma0 := hma
        dsimp only [Core012ConfinedAt] at hconf
        unfold bioStepMemAddr? at hma
        cases ht : (s.cores.get cid).trapped with
        | true =>
          rw [ht] at hma
          cases hma
        | false =>
          rw [ht] at hconf hma
          simp only [Bool.false_eq_true, ↓reduceIte] at hconf hma
          cases hpw : (s.cores.get cid).pendingWb with
          | some _ =>
            rw [hpw] at hma
            cases hma
          | none =>
            rw [hpw] at hconf hma
            dsimp only at hconf hma
            cases hdec : bioDecode (bioFetchHalf cid s.shared ((s.cores.get cid).pc &&& ~~~1#32))
                (bioFetchWord32 cid s.shared ((s.cores.get cid).pc &&& ~~~1#32)) with
            | none =>
              rw [hdec] at hma
              cases hma
            | some d =>
              rw [hdec] at hconf
              exact hconf.2.2.2.2.2.2.2.2 clk a hma0
      dsimp only [Option.bind]
      exact busAddrOfFilter_localRam s.shared.filter a hloc

/-- Bridge from syntactic `Core012ConfinedAt` to behavioral `Core012StepConfinedCfg` when
`cfg.fifo3ToCluster3 = true`. -/
theorem core012StepConfinedCfg_of_core012ConfinedAt_true {cfg : PartitionCfg3Plus1}
    (hf : cfg.fifo3ToCluster3 = true) {cid : CoreId} (hc3 : cid ≠ 3) {s : BioSystem}
    (hconf : Core012ConfinedAt cid (s.cores.get cid) s.shared) :
    Core012StepConfinedCfg cfg cid s := by
  intro s' clk h012 hfe
  have hdisj : FifoEventsDisjointFrom3 s.shared.fifoEvents := by
    simpa [FifoEventsOkCfg, hf] using hfe
  have h012' := stateEq012Cfg_to_stateEq012 h012
  have h1 := stepCore_012_confined hc3 clk h012' hdisj hconf
  have hconf' := core012ConfinedAt_of_eq012 hc3 h012' hdisj hconf
  have h2 := stepCore_012_confined hc3 clk (.refl s') (h012'.2.2.2.2.2 ▸ hdisj) hconf'
  have hN1 := bioBusObs_localRam_none (clk := clk) hconf
  exact ⟨h1.1,
    bioBusObs_eq_of_parts (congrArg BioObsEvent.pc h1.2.1) (congrArg BioObsEvent.status h1.2.1)
      hN1 (bioBusObs_localRam_none hconf'),
    hN1, stateEq012_to_stateEq012Cfg hf h1.2.2.1,
    (stateEq3Cfg_iff_stateEq3 hf).mpr h2.2.2.2.1,
    h2.2.2.2.2.1, h2.2.2.2.2.2.1, h2.2.2.2.2.2.2⟩

private theorem bioReadWord32_with_fe (cid : CoreId) (sh : BioSharedState) (fe : FifoEventConfig)
    (a : BitVec 32) :
    bioReadWord32 cid { sh with fifoEvents := fe } a = bioReadWord32 cid sh a := by
  unfold bioReadWord32
  cases routeAddr sh.filter a <;> rfl

private theorem bioWriteMasked_with_fe (cid : CoreId) (sh : BioSharedState) (fe : FifoEventConfig)
    (a w : BitVec 32) (s : BitVec 4) :
    bioWriteMasked cid { sh with fifoEvents := fe } a w s =
      { bioWriteMasked cid sh a w s with fifoEvents := fe } := by
  unfold bioWriteMasked
  cases routeAddr sh.filter a <;> rfl

private theorem readBioReg_with_fe (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (fe : FifoEventConfig) (env : BioCoreEnv) (r : Kraken.RISCV.Reg) (h30 : r ≠ .x30) :
    readBioReg cid c { sh with fifoEvents := fe } env r = readBioReg cid c sh env r := by
  cases r with
  | x30 => exact absurd rfl h30
  | _ => rfl

private theorem bioFetchHalf_with_fe (cid : CoreId) (sh : BioSharedState) (fe : FifoEventConfig)
    (a : BitVec 32) :
    bioFetchHalf cid { sh with fifoEvents := fe } a = bioFetchHalf cid sh a := by
  dsimp only [bioFetchHalf, bioReadHalf]
  rw [bioReadWord32_with_fe]

private theorem bioFetchWord32_with_fe (cid : CoreId) (sh : BioSharedState) (fe : FifoEventConfig)
    (a : BitVec 32) :
    bioFetchWord32 cid { sh with fifoEvents := fe } a = bioFetchWord32 cid sh a := by
  dsimp only [bioFetchWord32, bioReadHalf]
  rw [bioReadWord32_with_fe cid sh fe (a + 2#32), bioReadWord32_with_fe cid sh fe a]

private theorem evalBioEffects_with_fe (cid : CoreId) (sh : BioSharedState) (fe : FifoEventConfig)
    (eff : Kraken.RISCV.Effects 32) :
    evalBioEffects cid { sh with fifoEvents := fe } eff =
      (evalBioEffects cid sh eff).map fun p => (p.1, { p.2 with fifoEvents := fe }) := by
  induction eff generalizing sh with
  | done _ => rfl
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
    exact ih () sh
  | nonmem_load _ a _ _ ih =>
    dsimp only [evalBioEffects, bioReadByte, bioReadHalf]
    rw [bioReadWord32_with_fe]
    exact ih _ _ sh
  | nonmem_store dmem a bs ret ih =>
    dsimp only [evalBioEffects, bioWriteByte, bioWriteHalf, bioWriteWord32]
    cases (bs.length == 1) <;> cases (bs.length == 2) <;>
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [bioWriteMasked_with_fe, ih]
  | _ => rfl

private theorem execMisalignedFallback_with_fe (cid : CoreId) (sh : BioSharedState)
    (fe : FifoEventConfig) (er : Kraken.RISCV.RegFile 32) (p : Std.Rco Int64)
    (nextPc32 : BitVec 32) (op : Kraken.RISCV.Operation) :
    execMisalignedFallback cid { sh with fifoEvents := fe } er p nextPc32 op =
      (execMisalignedFallback cid sh er p nextPc32 op).map fun q =>
        (q.1, q.2.1, { q.2.2 with fifoEvents := fe }) := by
  cases op with
  | LH _ _ | LHU _ _ | LW _ _ =>
    dsimp only [execMisalignedFallback, bioReadHalf, Option.map]
    rw [bioReadWord32_with_fe]
  | SH _ _ =>
    dsimp only [execMisalignedFallback, bioWriteHalf, Option.map]
    rw [bioWriteMasked_with_fe]
  | SW _ _ =>
    dsimp only [execMisalignedFallback, bioWriteWord32, Option.map]
    rw [bioWriteMasked_with_fe]
  | _ => rfl

private theorem execBioDatapath_with_fe (cid : CoreId) (sh : BioSharedState) (fe : FifoEventConfig)
    (er : Kraken.RISCV.RegFile 32) (pc32 : BitVec 32) (d : DecodedBioInstr) :
    execBioDatapath cid { sh with fifoEvents := fe } er pc32 d =
      (execBioDatapath cid sh er pc32 d).map fun p =>
        (p.1, p.2.1, { p.2.2 with fifoEvents := fe }) := by
  dsimp only [execBioDatapath, execBioDatapathOp]
  rw [evalBioEffects_with_fe]
  cases evalBioEffects cid sh _ with
  | some _ => rfl
  | none => exact execMisalignedFallback_with_fe ..

private theorem stepCore_with_fe (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (fe : FifoEventConfig) (env : BioCoreEnv)
    (hNoEv : c.trapped = false → c.pendingWb = none →
      ∀ d, bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
        (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d →
        bioEventRd d = false ∧ d.raddr1 ≠ .x30 ∧ d.raddr2 ≠ .x30) :
    stepCore cid c { sh with fifoEvents := fe } env =
      let r := stepCore cid c sh env
      (r.1, { r.2.1 with fifoEvents := fe }, r.2.2) := by
  have hDw : ∀ c0 sh0 rd w, applyDeviceWrite c0 { sh0 with fifoEvents := fe } rd w =
      let p := applyDeviceWrite c0 sh0 rd w
      (p.1, { p.2 with fifoEvents := fe }) := fun _ _ rd _ => by cases rd <;> rfl
  have hCw : ∀ sh0 rd, checkWriteBlock { sh0 with fifoEvents := fe } env rd =
      checkWriteBlock sh0 env rd := fun _ rd => by cases rd <;> rfl
  unfold stepCore
  cases ht : c.trapped with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hpw : c.pendingWb with
    | some wb =>
      dsimp only
      rw [hCw]
      cases checkWriteBlock sh env wb.rd with
      | none =>
        dsimp only
        rw [hDw]
      | some _ => rfl
    | none =>
      dsimp only
      rw [bioFetchHalf_with_fe, bioFetchWord32_with_fe]
      cases hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
          (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) with
      | none => rfl
      | some d =>
        dsimp only
        obtain ⟨hEvF, hr1, hr2⟩ := hNoEv ht hpw d hdec
        rw [show checkReadBlock c { sh with fifoEvents := fe } env d = checkReadBlock c sh env d by
          dsimp only [checkReadBlock, firstEmptyFifo]
          rw [hEvF]
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]]
        cases checkReadBlock c sh env d with
        | some _ => rfl
        | none =>
          dsimp only
          have hEr : buildKrakenEvalRegs cid c { sh with fifoEvents := fe } env d =
              buildKrakenEvalRegs cid c sh env d := by
            dsimp only [buildKrakenEvalRegs]
            rw [readBioReg_with_fe cid c sh fe env _ hr1, readBioReg_with_fe cid c sh fe env _ hr2]
          have hPop : popMaskedFifos { sh with fifoEvents := fe } (bioFifoRdMask d) =
              { popMaskedFifos sh (bioFifoRdMask d) with fifoEvents := fe } := by
            cases sh with
            | mk f _ _ _ _ _ _ _ =>
              cases f
              rfl
          rw [hEr, hPop, execBioDatapath_with_fe]
          cases execBioDatapath cid (popMaskedFifos sh (bioFifoRdMask d))
              (buildKrakenEvalRegs cid c sh env d) (c.pc &&& ~~~1#32) d with
          | none => rfl
          | some p =>
            rcases p with ⟨npc, wb?, shM⟩
            dsimp only [Option.map]
            cases d.rd with
            | none => rfl
            | some rd =>
              cases wb? with
              | none => rfl
              | some _ =>
                dsimp only
                rw [hCw]
                cases checkWriteBlock shM env rd with
                | none =>
                  dsimp only
                  rw [hDw]
                | some _ => cases hasSideEffectOrVolatileRead d <;> rfl

private theorem bioStepMemAddr_with_fe (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (fe : FifoEventConfig) (k : BitVec 30)
    (hNoEv : c.trapped = false → c.pendingWb = none →
      ∀ d, bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
        (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d →
        bioEventRd d = false ∧ d.raddr1 ≠ .x30 ∧ d.raddr2 ≠ .x30) :
    bioStepMemAddr? cid c { sh with fifoEvents := fe } { clkCount := k } =
      bioStepMemAddr? cid c sh { clkCount := k } := by
  cases ht : c.trapped with
  | true =>
    unfold bioStepMemAddr?
    simp only [ht, ↓reduceIte]
  | false =>
    unfold bioStepMemAddr?
    rw [ht]
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hpw : c.pendingWb with
    | some _ => rfl
    | none =>
      dsimp only
      rw [bioFetchHalf_with_fe, bioFetchWord32_with_fe]
      cases hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
          (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) with
      | none => rfl
      | some d =>
        dsimp only
        obtain ⟨hEvF, hr1, hr2⟩ := hNoEv ht hpw d hdec
        rw [show checkReadBlock c { sh with fifoEvents := fe } { clkCount := k } d =
            checkReadBlock c sh { clkCount := k } d by
              dsimp only [checkReadBlock, firstEmptyFifo]
              rw [hEvF]
              simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte],
          show buildKrakenEvalRegs cid c { sh with fifoEvents := fe } { clkCount := k } d =
            buildKrakenEvalRegs cid c sh { clkCount := k } d by
              dsimp only [buildKrakenEvalRegs]
              rw [readBioReg_with_fe cid c sh fe _ _ hr1,
                readBioReg_with_fe cid c sh fe _ _ hr2]]

private theorem core012ConfinedAt_with_fe {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    (fe : FifoEventConfig) (hconf : Core012ConfinedAt cid c sh)
    (hNoEv : c.trapped = false → c.pendingWb = none →
      ∀ d, bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
        (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d →
        bioEventRd d = false ∧ d.raddr1 ≠ .x30 ∧ d.raddr2 ≠ .x30) :
    Core012ConfinedAt cid c { sh with fifoEvents := fe } := by
  dsimp only [Core012ConfinedAt] at hconf ⊢
  cases ht : c.trapped with
  | true => trivial
  | false =>
    rw [ht] at hconf
    simp only [Bool.false_eq_true, ↓reduceIte] at hconf ⊢
    cases hpw : c.pendingWb with
    | some _ =>
      rw [hpw] at hconf
      exact hconf
    | none =>
      rw [hpw] at hconf
      dsimp only at hconf ⊢
      rw [bioFetchHalf_with_fe, bioFetchWord32_with_fe]
      rcases hconf with ⟨h1, h2, h3⟩
      refine ⟨h1, h2, ?_⟩
      cases hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
          (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) with
      | none => trivial
      | some d =>
        rw [hdec] at h3
        exact ⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.1, h3.2.2.2.2.2.1,
          fun k a ha => h3.2.2.2.2.2.2 k a (bioStepMemAddr_with_fe cid c sh fe k hNoEv ▸ ha)⟩

/-- Bridge from syntactic `Core012ConfinedAt` (with no `x30`/event read) to behavioral
`Core012StepConfinedCfg cfg cid s` for **BOTH** `cfg.fifo3ToCluster3 = false` and `true`. -/
theorem core012StepConfinedCfg_of_core012ConfinedAt_noEvRd {cfg : PartitionCfg3Plus1}
    {cid : CoreId} (hc3 : cid ≠ 3) {s : BioSystem}
    (hconf : Core012ConfinedAt cid (s.cores.get cid) s.shared)
    (hNoEv : (s.cores.get cid).trapped = false → (s.cores.get cid).pendingWb = none →
      ∀ d, bioDecode (bioFetchHalf cid s.shared ((s.cores.get cid).pc &&& ~~~1#32))
        (bioFetchWord32 cid s.shared ((s.cores.get cid).pc &&& ~~~1#32)) = some d →
        bioEventRd d = false ∧ d.raddr1 ≠ .x30 ∧ d.raddr2 ≠ .x30) :
    Core012StepConfinedCfg cfg cid s := by
  cases hf : cfg.fifo3ToCluster3 with
  | true => exact core012StepConfinedCfg_of_core012ConfinedAt_true hf hc3 hconf
  | false =>
    intro s' clk h012 _
    let s0 : BioSystem := { s with shared := { s.shared with fifoEvents := {} } }
    let s0' : BioSystem := { s' with shared := { s'.shared with fifoEvents := {} } }
    have hF : cfg.fifo3ToCluster3 = true → False := fun h => absurd (hf.symm.trans h) (by decide)
    have h012_0 : StateEq012 s0 s0' :=
      ⟨h012.1, h012.2.1, h012.2.2.1, fun f _ => h012.2.2.2.1 f fun h => (hF h).elim,
       h012.2.2.2.2.1, rfl⟩
    have hfe0 := fifoEventsDisjointFrom3_default
    have hconf0 := core012ConfinedAt_with_fe {} hconf hNoEv
    have hconf0' := core012ConfinedAt_of_eq012 hc3 h012_0 hfe0 hconf0
    have hNoEv' : (s'.cores.get cid).trapped = false → (s'.cores.get cid).pendingWb = none →
        ∀ d, bioDecode (bioFetchHalf cid s'.shared ((s'.cores.get cid).pc &&& ~~~1#32))
          (bioFetchWord32 cid s'.shared ((s'.cores.get cid).pc &&& ~~~1#32)) = some d →
          bioEventRd d = false ∧ d.raddr1 ≠ .x30 ∧ d.raddr2 ≠ .x30 := by
      rw [← h012.1 cid hc3]
      intro ht hpw d hdec
      unfold Core012ConfinedAt at hconf
      simp only [ht, Bool.false_eq_true, ↓reduceIte, hpw] at hconf
      have hf1 : bioFetchHalf cid s'.shared ((s.cores.get cid).pc &&& ~~~1#32) =
          bioFetchHalf cid s.shared ((s.cores.get cid).pc &&& ~~~1#32) := by
        simp only [bioFetchHalf, bioReadHalf, bioReadWord32,
          routeAddr_of_isLocalRamAddr _ _ hconf.1, h012.2.2.1 cid hc3]
      have hf2 : bioFetchWord32 cid s'.shared ((s.cores.get cid).pc &&& ~~~1#32) =
          bioFetchWord32 cid s.shared ((s.cores.get cid).pc &&& ~~~1#32) := by
        simp only [bioFetchWord32, bioReadHalf, bioReadWord32,
          routeAddr_of_isLocalRamAddr _ _ hconf.1,
          routeAddr_of_isLocalRamAddr _ _ hconf.2.1, h012.2.2.1 cid hc3]
      rw [hf1, hf2] at hdec
      exact hNoEv ht hpw d hdec
    have hSt1 := stepCore_012_confined hc3 clk h012_0 hfe0 hconf0
    have hSt2 := stepCore_012_confined hc3 clk (.refl s0') hfe0 hconf0'
    have hBridge : ∀ (u : BioSystem) (hNo : (u.cores.get cid).trapped = false →
        (u.cores.get cid).pendingWb = none →
        ∀ d, bioDecode (bioFetchHalf cid u.shared ((u.cores.get cid).pc &&& ~~~1#32))
          (bioFetchWord32 cid u.shared ((u.cores.get cid).pc &&& ~~~1#32)) = some d →
          bioEventRd d = false ∧ d.raddr1 ≠ .x30 ∧ d.raddr2 ≠ .x30),
        let u0 : BioSystem := { u with shared := { u.shared with fifoEvents := {} } }
        (stepSystem u (.coreStep cid clk)).2 = (stepSystem u0 (.coreStep cid clk)).2 ∧
        (stepSystem u (.coreStep cid clk)).1 =
          { (stepSystem u0 (.coreStep cid clk)).1 with
            shared := { (stepSystem u0 (.coreStep cid clk)).1.shared with
              fifoEvents := u.shared.fifoEvents } } := fun u hNo => by
      cases hen : u.coreEnabled.get cid with
      | false => simp [stepSystem, hen]
      | true =>
        have hSc := stepCore_with_fe cid (u.cores.get cid) u.shared {}
          { quantum := false, clkCount := clk } hNo
        have hFePres := (stepCore_preserves_fifoEvents_filter cid (u.cores.get cid) u.shared
          { quantum := false, clkCount := clk }).1
        dsimp only [stepSystem]
        simp only [hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hSc]
        refine ⟨trivial, ?_⟩
        cases hres : stepCore cid (u.cores.get cid) u.shared
            { quantum := false, clkCount := clk } with
        | mk c1 p =>
          rcases p with ⟨sh1, st1⟩
          rw [hres] at hFePres
          cases sh1
          simp_all
    obtain ⟨hB1s, hB1⟩ := hBridge s hNoEv
    obtain ⟨hB2s, hB2⟩ := hBridge s' hNoEv'
    have hN1 := bioBusObs_localRam_none (clk := clk) hconf
    have hN2 : (bioBusObs cid s' clk).memAddr? = none := by
      have hNoEv0' : (s0'.cores.get cid).trapped = false → (s0'.cores.get cid).pendingWb = none →
          ∀ d, bioDecode (bioFetchHalf cid s0'.shared ((s0'.cores.get cid).pc &&& ~~~1#32))
            (bioFetchWord32 cid s0'.shared ((s0'.cores.get cid).pc &&& ~~~1#32)) = some d →
            bioEventRd d = false ∧ d.raddr1 ≠ .x30 ∧ d.raddr2 ≠ .x30 := fun ht hpw d hdec =>
        hNoEv' ht hpw d (by
          simpa [s0', bioFetchHalf, bioFetchWord32, bioReadHalf, bioReadWord32_with_fe] using hdec)
      have hEqSh : { s0'.shared with fifoEvents := s'.shared.fifoEvents } = s'.shared := rfl
      exact bioBusObs_localRam_none
        (hEqSh ▸ core012ConfinedAt_with_fe s'.shared.fifoEvents hconf0' hNoEv0')
    have hObsEq : bioBusObs cid s clk = bioBusObs cid s' clk :=
      bioBusObs_eq_of_parts
        (by cases hen : s.coreEnabled.get cid <;>
              simp [bioCoreObs, hen, (h012.2.1 cid hc3).symm.trans hen, h012.1 cid hc3])
        (Option.some.inj (by
          have h1s : (stepSystem s (.coreStep cid clk)).2 = some (bioCoreObs cid s clk).status := by
            cases hen : s.coreEnabled.get cid <;> simp [stepSystem, bioCoreObs, hen]
          have h2s : (stepSystem s' (.coreStep cid clk)).2 =
              some (bioCoreObs cid s' clk).status := by
            cases hen : s'.coreEnabled.get cid <;> simp [stepSystem, bioCoreObs, hen]
          exact h1s.symm.trans (hB1s.trans (hSt1.1.trans (hB2s.symm.trans h2s))))) hN1 hN2
    refine ⟨hB1s.trans (hSt1.1.trans hB2s.symm), hObsEq, hN1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hB1, hB2]
      refine ⟨hSt1.2.2.1.1, hSt1.2.2.1.2.1, hSt1.2.2.1.2.2.1, fun f _ => ?_,
        hSt1.2.2.1.2.2.2.2.1, h012.2.2.2.2.2⟩
      by_cases hf3 : f = 3
      · subst hf3
        exact hSt1.2.2.2.1.2.2.2.1.symm.trans
          ((h012.2.2.2.1 3 fun h => (hF h).elim).trans hSt2.2.2.2.1.2.2.2.1)
      · exact hSt1.2.2.1.2.2.2.1 f hf3
    · rw [hB2]
      exact ⟨hSt2.2.2.2.1.1, hSt2.2.2.2.1.2.1, hSt2.2.2.2.1.2.2.1, fun h => (hF h).elim,
        hSt2.2.2.2.1.2.2.2.2.1, hSt2.2.2.2.1.2.2.2.2.2⟩
    · rw [hB2]
      exact hSt2.2.2.2.2.1
    · rw [hB2]
      exact hSt2.2.2.2.2.2.1
    · rw [hB2]
      exact hSt2.2.2.2.2.2.2

/-- Bridge from syntactic `Core3ConfinedAt` to behavioral `Core3StepConfinedCfg` when
`cfg.fifo3ToCluster3 = true`. -/
theorem core3StepConfinedCfg_of_core3ConfinedAt_true {cfg : PartitionCfg3Plus1}
    (hf : cfg.fifo3ToCluster3 = true) {s : BioSystem}
    (hconf : Core3ConfinedAt (s.cores.get 3) s.shared) :
    Core3StepConfinedCfg cfg s := by
  intro s' clk h3
  have h3' := (stateEq3Cfg_iff_stateEq3 hf).mp h3
  have h1 := stepCore_3_confined clk h3' hconf
  have h2 := stepCore_3_confined clk (.refl s') (core3ConfinedAt_of_eq3 h3' hconf)
  exact ⟨h1.1, by simp [bioBusObs, h1.2.1, h3'.2.2.2.2.2],
    (stateEq3Cfg_iff_stateEq3 hf).mpr h1.2.2.1, stateEq012_to_stateEq012Cfg hf h2.2.2.2.1,
    h2.2.2.2.2.1, h2.2.2.2.2.2.1, h2.2.2.2.2.2.2⟩

/-! ## 3. Parametric Frame/Congruence, Exact Step Commutation & `ParamThreePlusOneSpec` -/

theorem stepSystem_event012Cfg_frame_congr {cfg : PartitionCfg3Plus1} {s₁ s₂ : BioSystem}
    {ev : BioEvent} (hev : isEvent012Cfg cfg ev = true) (h012 : StateEq012Cfg cfg s₁ s₂)
    (hen3 : s₁.coreEnabled.get 3 = cfg.en3) (hfe : FifoEventsOkCfg cfg s₁.shared.fifoEvents)
    (hconf : ∀ cid clk, ev = .coreStep cid clk → Core012StepConfinedCfg cfg cid s₁) :
    let r₁ := stepSystem s₁ ev
    let r₂ := stepSystem s₂ ev
    StateEq012Cfg cfg r₁.1 r₂.1 ∧ StateEq3Cfg cfg s₁ r₁.1 ∧
    r₁.1.coreEnabled.get 3 = cfg.en3 ∧ FifoEventsOkCfg cfg r₁.1.shared.fifoEvents ∧
    r₁.1.quantumEpoch = s₁.quantumEpoch ∧ r₁.1.shared.gpio = s₁.shared.gpio ∧
    r₁.1.shared.irqCfg = s₁.shared.irqCfg := by
  cases ev with
  | coreStep cid clk =>
    have h1 := hconf cid clk rfl s₁ clk (.refl cfg s₁) hfe
    have h2 := hconf cid clk rfl s₂ clk h012 hfe
    have hfe' : FifoEventsOkCfg cfg (stepSystem s₁ (.coreStep cid clk)).1.shared.fifoEvents := by
      dsimp only [stepSystem]
      cases hen : s₁.coreEnabled.get cid with
      | false => exact hfe
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [(stepCore_preserves_fifoEvents_filter cid (s₁.cores.get cid) s₁.shared
          { quantum := false, clkCount := clk }).1]
        exact hfe
    exact ⟨h2.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.1.2.1.symm.trans hen3, hfe',
      h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2⟩
  | host act =>
    cases act with
    | setCoreCtrl en restart =>
      change ((en.getLsbD 3 == cfg.en3) && !restart.getLsbD 3) = true at hev
      rw [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hev
      rcases hev with ⟨he3, hr3⟩
      dsimp only [stepSystem, applyHostAction]
      refine ⟨⟨fun c hc => ?_, fun _ _ => rfl, h012.2.2.1, fun f hf => ?_,
          h012.2.2.2.2.1, h012.2.2.2.2.2⟩,
        ⟨by simp only [Vec4.get, hr3, Bool.false_eq_true, ↓reduceIte],
         hen3.trans he3.symm, rfl,
         fun _ => by simp only [Vec4.get, hr3, Bool.false_eq_true, ↓reduceIte],
         rfl, rfl⟩,
        he3, hfe, rfl, rfl, rfl⟩
      · rcases c with ⟨_ | _ | _ | _ | _, _⟩
        · simp only [Vec4.get, show s₁.cores.e0 = s₂.cores.e0 from h012.1 0 (by decide)]
        · simp only [Vec4.get, show s₁.cores.e1 = s₂.cores.e1 from h012.1 1 (by decide)]
        · simp only [Vec4.get, show s₁.cores.e2 = s₂.cores.e2 from h012.1 2 (by decide)]
        · exact absurd rfl hc
        · omega
      · rcases f with ⟨_ | _ | _ | _ | _, _⟩
        · simp only [Vec4.get,
            show s₁.shared.fifos.e0 = s₂.shared.fifos.e0 from h012.2.2.2.1 0 fun _ => by decide]
        · simp only [Vec4.get,
            show s₁.shared.fifos.e1 = s₂.shared.fifos.e1 from h012.2.2.2.1 1 fun _ => by decide]
        · simp only [Vec4.get,
            show s₁.shared.fifos.e2 = s₂.shared.fifos.e2 from h012.2.2.2.1 2 fun _ => by decide]
        · simp only [Vec4.get,
            show s₁.shared.fifos.e3 = s₂.shared.fifos.e3 from h012.2.2.2.1 3 hf]
        · omega
    | writeImem cid _ _ | loadImem cid _ _ =>
      change (cid != 3) = true at hev
      rw [bne_iff_ne] at hev
      dsimp only [stepSystem, applyHostAction]
      cases hen : s₁.coreEnabled.get cid with
      | true =>
        rw [(h012.2.1 cid hev).symm.trans hen]
        simp only [↓reduceIte, and_true]
        exact ⟨h012, .refl cfg s₁, hen3, hfe⟩
      | false =>
        rw [(h012.2.1 cid hev).symm.trans hen]
        simp only [Bool.false_eq_true, ↓reduceIte, and_true]
        refine ⟨⟨h012.1, h012.2.1, fun o ho => ?_, h012.2.2.2.1, h012.2.2.2.2.1,
            h012.2.2.2.2.2⟩,
          ⟨rfl, rfl, (Vec4.get_set_of_ne _ hev _).symm, fun _ => rfl, rfl, rfl⟩, hen3, hfe⟩
        by_cases hoc : o = cid
        · subst hoc
          rw [Vec4.get_set_same, Vec4.get_set_same, h012.2.2.1 o hev]
        · rw [Vec4.get_set_of_ne _ (Ne.symm hoc), Vec4.get_set_of_ne _ (Ne.symm hoc),
            h012.2.2.1 o ho]
    | pushFifo fid _ | popFifo fid =>
      have hfok : cfg.fifo3ToCluster3 = true → fid ≠ 3 := fun hT => by
        change (if cfg.fifo3ToCluster3 then fid != 3 else true) = true at hev
        simp only [hT, ↓reduceIte, bne_iff_ne] at hev
        exact hev
      dsimp only [stepSystem, applyHostAction]
      refine ⟨⟨h012.1, h012.2.1, h012.2.2.1, fun f hf => ?_, h012.2.2.2.2.1, h012.2.2.2.2.2⟩,
        ⟨rfl, rfl, rfl, fun hT => (Vec4.get_set_of_ne _ (hfok hT) _).symm, rfl, rfl⟩,
        hen3, hfe, rfl, rfl, rfl⟩
      by_cases hff : f = fid
      · subst hff
        rw [Vec4.get_set_same, Vec4.get_set_same, h012.2.2.2.1 f hf]
      · rw [Vec4.get_set_of_ne _ (Ne.symm hff), Vec4.get_set_of_ne _ (Ne.symm hff),
          h012.2.2.2.1 f hf]
    | clearFifos mask =>
      have hm3 : cfg.fifo3ToCluster3 = true → mask.getLsbD 3 = false := fun hT => by
        change (if cfg.fifo3ToCluster3 then !mask.getLsbD 3 else true) = true at hev
        simp only [hT, ↓reduceIte, Bool.not_eq_true'] at hev
        exact hev
      dsimp only [stepSystem, applyHostAction]
      refine ⟨⟨h012.1, h012.2.1, h012.2.2.1, fun f hf => ?_, h012.2.2.2.2.1, h012.2.2.2.2.2⟩,
        ⟨rfl, rfl, rfl, fun hT => by simp only [Vec4.get, hm3 hT, Bool.false_eq_true, ↓reduceIte],
         rfl, rfl⟩,
        hen3, hfe, rfl, rfl, rfl⟩
      rcases f with ⟨_ | _ | _ | _ | _, _⟩
      · simp only [Vec4.get,
          show s₁.shared.fifos.e0 = s₂.shared.fifos.e0 from h012.2.2.2.1 0 fun _ => by decide]
      · simp only [Vec4.get,
          show s₁.shared.fifos.e1 = s₂.shared.fifos.e1 from h012.2.2.2.1 1 fun _ => by decide]
      · simp only [Vec4.get,
          show s₁.shared.fifos.e2 = s₂.shared.fifos.e2 from h012.2.2.2.1 2 fun _ => by decide]
      · simp only [Vec4.get,
          show s₁.shared.fifos.e3 = s₂.shared.fifos.e3 from h012.2.2.2.1 3 hf]
      · omega
    | setEvents _ | clearEvents _ =>
      dsimp only [stepSystem, applyHostAction]
      exact ⟨⟨h012.1, h012.2.1, h012.2.2.1, h012.2.2.2.1,
        by rw [h012.2.2.2.2.1], h012.2.2.2.2.2⟩,
        .refl cfg s₁, hen3, hfe, rfl, rfl, rfl⟩
    | configFifoEvents cfgFe =>
      have hfe' : FifoEventsOkCfg cfg cfgFe := by
        unfold FifoEventsOkCfg
        cases hmode : cfg.fifo3ToCluster3 with
        | false => trivial
        | true =>
          change (if cfg.fifo3ToCluster3 then fifoEventsDisjointFrom3Bool cfgFe else true) = true
            at hev
          simp only [hmode, ↓reduceIte] at hev
          exact (fifoEventsDisjointFrom3Bool_iff cfgFe).mp hev
      exact ⟨⟨h012.1, h012.2.1, h012.2.2.1, h012.2.2.2.1, h012.2.2.2.2.1, rfl⟩,
        .refl cfg s₁, hen3, hfe', rfl, rfl, rfl⟩
    | _ => cases hev
  | _ => cases hev

theorem stepSystem_event3Cfg_frame_congr {cfg : PartitionCfg3Plus1} {s₁ s₂ : BioSystem}
    {ev : BioEvent} (hev : isEvent3Cfg cfg ev = true) (h3 : StateEq3Cfg cfg s₁ s₂)
    (hconf : ∀ clk, ev = .coreStep 3 clk → Core3StepConfinedCfg cfg s₁) :
    let r₁ := stepSystem s₁ ev
    let r₂ := stepSystem s₂ ev
    StateEq3Cfg cfg r₁.1 r₂.1 ∧ StateEq012Cfg cfg s₁ r₁.1 ∧
    r₁.1.coreEnabled.get 3 = s₁.coreEnabled.get 3 ∧ r₁.1.quantumEpoch = s₁.quantumEpoch ∧
    r₁.1.shared.gpio = s₁.shared.gpio ∧ r₁.1.shared.irqCfg = s₁.shared.irqCfg := by
  cases ev with
  | coreStep cid clk =>
    change (cid == 3) = true at hev
    rw [beq_iff_eq] at hev
    subst hev
    have h1 := hconf clk rfl s₁ clk (.refl cfg s₁)
    have h2 := hconf clk rfl s₂ clk h3
    exact ⟨h2.2.2.1, h1.2.2.2.1,
      by
        dsimp only [stepSystem]
        cases hen : s₁.coreEnabled.get 3 <;>
          simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hen],
      h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2⟩
  | host act =>
    cases act with
    | pushFifo fid _ | popFifo fid =>
      change (if cfg.fifo3ToCluster3 then fid == 3 else false) = true at hev
      cases hT : cfg.fifo3ToCluster3 with
      | false =>
        rw [hT] at hev
        cases hev
      | true =>
        simp only [hT, ↓reduceIte, beq_iff_eq] at hev
        subst hev
        dsimp only [stepSystem, applyHostAction]
        exact ⟨⟨h3.1, h3.2.1, h3.2.2.1,
          fun h => by rw [Vec4.get_set_same, Vec4.get_set_same, h3.2.2.2.1 h],
          h3.2.2.2.2.1, h3.2.2.2.2.2⟩,
          ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
           fun f hf => (Vec4.get_set_of_ne _ (hf hT).symm _).symm, rfl, rfl⟩,
          rfl, rfl, rfl, rfl⟩
    | clearFifos mask =>
      change (if cfg.fifo3ToCluster3 then mask == 0b1000#4 else false) = true at hev
      cases hT : cfg.fifo3ToCluster3 with
      | false =>
        rw [hT] at hev
        cases hev
      | true =>
        simp only [hT, ↓reduceIte, beq_iff_eq] at hev
        subst hev
        dsimp only [stepSystem, applyHostAction]
        refine ⟨⟨h3.1, h3.2.1, h3.2.2.1, fun h => by
            have hf3 := h3.2.2.2.1 h
            simp only [Vec4.get] at hf3 ⊢
            rw [hf3],
          h3.2.2.2.2.1, h3.2.2.2.2.2⟩,
          ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun f hf => ?_, rfl, rfl⟩,
          rfl, rfl, rfl, rfl⟩
        rcases f with ⟨_ | _ | _ | _ | _, _⟩ <;> first | rfl | exact absurd rfl (hf hT) | omega
    | writeExtWord _ _ =>
      dsimp only [stepSystem, applyHostAction]
      exact ⟨⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1,
        by rw [h3.2.2.2.2.1], h3.2.2.2.2.2⟩,
        .refl cfg s₁, rfl, rfl, rfl, rfl⟩
    | configFilter _ =>
      exact ⟨⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.1, rfl⟩,
        .refl cfg s₁, rfl, rfl, rfl, rfl⟩
    | writeImem cid _ _ | loadImem cid _ _ =>
      change (cid == 3) = true at hev
      rw [beq_iff_eq] at hev
      subst hev
      dsimp only [stepSystem, applyHostAction]
      cases hen : s₁.coreEnabled.get 3 with
      | true =>
        rw [h3.2.1.symm.trans hen]
        simp only [↓reduceIte, and_true]
        exact ⟨h3, .refl cfg s₁, hen⟩
      | false =>
        rw [h3.2.1.symm.trans hen]
        simp only [Bool.false_eq_true, ↓reduceIte, and_true]
        exact ⟨⟨h3.1, h3.2.1, by rw [Vec4.get_set_same, Vec4.get_set_same, h3.2.2.1],
          h3.2.2.2.1, h3.2.2.2.2.1, h3.2.2.2.2.2⟩,
          ⟨fun _ _ => rfl, fun _ _ => rfl, fun o ho => (Vec4.get_set_of_ne _ ho.symm _).symm,
           fun _ _ => rfl, rfl, rfl⟩, hen⟩
    | _ => cases hev
  | _ => cases hev

/-- Exact single-step `3+1` commutation under `cfg`. -/
theorem param3Plus1_step_commute {cfg : PartitionCfg3Plus1} (s : BioSystem) (ev012 ev3 : BioEvent)
    (h1 : isEvent012Cfg cfg ev012 = true) (h3 : isEvent3Cfg cfg ev3 = true)
    (hen3 : s.coreEnabled.get 3 = cfg.en3) (hfe : FifoEventsOkCfg cfg s.shared.fifoEvents)
    (hc012 : ∀ cid clk, ev012 = .coreStep cid clk → Core012StepConfinedCfg cfg cid s)
    (hc3 : ∀ clk, ev3 = .coreStep 3 clk → Core3StepConfinedCfg cfg s) :
    (stepSystem (stepSystem s ev012).1 ev3).1 = (stepSystem (stepSystem s ev3).1 ev012).1 := by
  obtain ⟨_, hA_fr3, _, _, hA_qe, hA_gp, hA_iq⟩ :=
    stepSystem_event012Cfg_frame_congr h1 (.refl cfg s) hen3 hfe hc012
  obtain ⟨_, hB_fr012, hB_en3, hB_qe, hB_gp, hB_iq⟩ :=
    stepSystem_event3Cfg_frame_congr h3 (.refl cfg s) hc3
  obtain ⟨hAB_eq3, hAB_fr012, _, hAB_qe, hAB_gp, hAB_iq⟩ :=
    stepSystem_event3Cfg_frame_congr h3 hA_fr3.symm
      fun clk heq => core3StepConfinedCfg_of_eq3 hA_fr3 (hc3 clk heq)
  obtain ⟨hBA_eq012, hBA_fr3, _, _, hBA_qe, hBA_gp, hBA_iq⟩ :=
    stepSystem_event012Cfg_frame_congr h1 hB_fr012.symm (hB_en3.trans hen3)
      (hB_fr012.2.2.2.2.2 ▸ hfe)
      fun cid clk heq => core012StepConfinedCfg_of_eq012 hB_fr012 (hc012 cid clk heq)
  exact bioSystem_eq_of_eq012Cfg_eq3Cfg (hAB_fr012.symm.trans hBA_eq012.symm)
    (hAB_eq3.trans hBA_fr3) (hAB_qe.trans (hA_qe.trans (hBA_qe.trans hB_qe).symm))
    (hAB_gp.trans (hA_gp.trans (hBA_gp.trans hB_gp).symm))
    (hAB_iq.trans (hA_iq.trans (hBA_iq.trans hB_iq).symm))

/-- **Inhabited Parametric `3+1` Partition Spec (`ParamThreePlusOneSpec cfg`).** -/
structure ParamThreePlusOneSpec (cfg : PartitionCfg3Plus1) where
  Inv012          : BioSystem → Prop
  Inv3            : BioSystem → Prop
  Ev012Ok         : BioEvent → Prop
  Ev3Ok           : BioEvent → Prop
  ev012_sub       : ∀ ev, Ev012Ok ev → isEvent012Cfg cfg ev = true
  ev3_sub         : ∀ ev, Ev3Ok ev → isEvent3Cfg cfg ev = true
  inv012_eq       : ∀ s₁ s₂, StateEq012Cfg cfg s₁ s₂ → Inv012 s₁ → Inv012 s₂
  inv3_eq         : ∀ s₁ s₂, StateEq3Cfg cfg s₁ s₂ → Inv3 s₁ → Inv3 s₂
  inv012_confined : ∀ s, Inv012 s → ∀ cid : CoreId, cid ≠ 3 →
    Core012StepConfinedCfg cfg cid s ∧
    (s.coreEnabled.get cid = true → NoQuantumAccess cid (s.cores.get cid) s.shared)
  inv3_confined   : ∀ s, Inv3 s →
    Core3StepConfinedCfg cfg s ∧
    (s.coreEnabled.get 3 = true → NoQuantumAccess 3 (s.cores.get 3) s.shared)
  inv012_step     : ∀ s ev, Inv012 s → Ev012Ok ev →
    s.coreEnabled.get 3 = cfg.en3 → FifoEventsOkCfg cfg s.shared.fifoEvents →
    Inv012 (stepSystem s ev).1
  inv3_step       : ∀ s ev, Inv3 s → Ev3Ok ev → Inv3 (stepSystem s ev).1

/-- Permitted interleaved event under `spec : ParamThreePlusOneSpec cfg`. -/
def ParamThreePlusOneSpec.IsSpecEvent {cfg : PartitionCfg3Plus1}
    (spec : ParamThreePlusOneSpec cfg) (ev : BioEvent) : Prop :=
  spec.Ev012Ok ev ∨ spec.Ev3Ok ev ∨ isEventNeutral ev = true

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
