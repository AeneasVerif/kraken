/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.StaticThreePlusOne

/-!
# Parametric Inhabited `3+1` Composition Framework (`KrakenKit.ParamThreePlusOne`)

Fixes both structural limitations of `StaticThreePlusOneCore.ThreePlusOneSpec` without altering
any legacy definitions or callers:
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
  have hc := vec4_ext_cfg h012.1 h3.1
  have hce := vec4_ext_cfg h012.2.1 h3.2.1
  have him := vec4_ext_cfg h012.2.2.1 h3.2.2.1
  have hf : f1 = f2 := by
    cases hmode : cfg.fifo3ToCluster3 with
    | true => exact vec4_ext_cfg (fun i hi => h012.2.2.2.1 i fun _ => hi) (h3.2.2.2.1 hmode)
    | false => exact stateEq012Cfg_fifos_eq hmode h012
  rcases h012 with ⟨_, _, _, _, rfl, rfl⟩
  rcases h3 with ⟨_, _, _, _, rfl, rfl⟩
  subst hc hce him hf hqe hgpio hirq
  rfl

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
  | host act => cases act <;> simp_all [isTrustedEvent012Cfg]
  | _ => exact h

theorem isTrustedEvent3Cfg_sub (cfg : PartitionCfg3Plus1) (ev : BioEvent)
    (h : isTrustedEvent3Cfg cfg ev = true) : isEvent3Cfg cfg ev = true := by
  cases ev with
  | host act => cases act <;> simp_all [isTrustedEvent3Cfg]
  | _ => exact h

/-- Any valid `3+1` system event under `cfg`. -/
def IsEvent3Plus1Cfg (cfg : PartitionCfg3Plus1) (ev : BioEvent) : Prop :=
  isEvent012Cfg cfg ev = true ∨ isEvent3Cfg cfg ev = true ∨ isEventNeutral ev = true

theorem isEvent012Cfg_isEvent3Cfg_disjoint (cfg : PartitionCfg3Plus1) (ev : BioEvent) :
    ¬ (isEvent012Cfg cfg ev = true ∧ isEvent3Cfg cfg ev = true) := by
  cases hmode : cfg.fifo3ToCluster3 <;>
  · cases ev with
    | coreStep cid _ => simp [isEvent012Cfg, isEvent3Cfg]
    | host act =>
      cases act with
      | clearFifos mask =>
        intro ⟨h1, h2⟩
        simp only [isEvent012Cfg, isEvent3Cfg, hmode] at h1 h2
        first
        | cases h2
        | ( simp only [↓reduceIte, beq_iff_eq] at h1 h2
            subst h2
            simp at h1 )
      | _ => simp [isEvent012Cfg, isEvent3Cfg, hmode]
    | _ => simp [isEvent012Cfg, isEvent3Cfg]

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
  unfold bioBusObs bioCoreObs
  cases hen : s.coreEnabled.get cid with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hma : bioStepMemAddr? cid (s.cores.get cid) s.shared { quantum := false, clkCount := clk }
    · rfl
    · rename_i a
      have hloc : isLocalRamAddr a = true := by
        unfold Core012ConfinedAt at hconf
        unfold bioStepMemAddr? at hma
        cases ht : (s.cores.get cid).trapped with
        | true => simp [ht] at hma
        | false =>
          simp only [ht, Bool.false_eq_true, ↓reduceIte] at hconf hma
          cases hpw : (s.cores.get cid).pendingWb with
          | some _ => simp [hpw] at hma
          | none =>
            simp only [hpw] at hconf hma
            cases hdec : bioDecode (bioFetchHalf cid s.shared ((s.cores.get cid).pc &&& ~~~1#32))
                (bioFetchWord32 cid s.shared ((s.cores.get cid).pc &&& ~~~1#32)) with
            | none =>
              simp only [hdec] at hma
              cases hma
            | some d =>
              simp only [hdec] at hconf hma
              exact hconf.2.2.2.2.2.2.2.2 clk a (by
                unfold bioStepMemAddr?
                simp only [ht, Bool.false_eq_true, ↓reduceIte, hpw, hdec]
                exact hma)
      simp [busAddrOfFilter_localRam s.shared.filter a hloc]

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

private theorem evalBioEffects_with_fe (cid : CoreId) (sh : BioSharedState) (fe : FifoEventConfig)
    (eff : Kraken.RISCV.Effects 32) :
    evalBioEffects cid { sh with fifoEvents := fe } eff =
      (evalBioEffects cid sh eff).map fun p => (p.1, { p.2 with fifoEvents := fe }) := by
  induction eff generalizing sh with
  | done _ => rfl
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
    exact ih () sh
  | nonmem_load _ a _ _ ih =>
    simp only [evalBioEffects, bioReadByte, bioReadHalf, bioReadWord32_with_fe]
    exact ih _ _ sh
  | @nonmem_store dmem a bits v ret ih =>
    simp only [evalBioEffects, bioWriteByte, bioWriteHalf, bioWriteWord32]
    cases (bits == 8) <;> cases (bits == 16) <;> simp [bioWriteMasked_with_fe, ih]
  | _ => rfl

private theorem execBioDatapath_with_fe (cid : CoreId) (sh : BioSharedState) (fe : FifoEventConfig)
    (er : Kraken.RISCV.RegFile 32) (pc32 : BitVec 32) (d : DecodedBioInstr) :
    execBioDatapath cid { sh with fifoEvents := fe } er pc32 d =
      (execBioDatapath cid sh er pc32 d).map fun p =>
        (p.1, p.2.1, { p.2.2 with fifoEvents := fe }) := by
  unfold execBioDatapath execBioDatapathOp
  dsimp only
  rw [evalBioEffects_with_fe]
  cases evalBioEffects cid sh _ with
  | some _ => rfl
  | none =>
    unfold execMisalignedFallback
    cases d.instr.op with
    | LH _ _ | LHU _ _ | LW _ _ => simp [bioReadHalf, bioReadWord32_with_fe]
    | SH _ _ => simp [bioWriteHalf, bioWriteMasked_with_fe]
    | SW _ _ => simp [bioWriteWord32, bioWriteMasked_with_fe]
    | _ => rfl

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
      simp only [hCw]
      cases checkWriteBlock sh env wb.rd <;> simp [hDw]
    | none =>
      have hf1 : bioFetchHalf cid { sh with fifoEvents := fe } (c.pc &&& ~~~1#32) =
          bioFetchHalf cid sh (c.pc &&& ~~~1#32) := by
        simp [bioFetchHalf, bioReadHalf, bioReadWord32_with_fe]
      have hf2 : bioFetchWord32 cid { sh with fifoEvents := fe } (c.pc &&& ~~~1#32) =
          bioFetchWord32 cid sh (c.pc &&& ~~~1#32) := by
        simp [bioFetchWord32, bioReadHalf, bioReadWord32_with_fe]
      rw [hf1, hf2]
      cases hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
          (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) with
      | none => rfl
      | some d =>
        dsimp only
        obtain ⟨hEvF, hr1, hr2⟩ := hNoEv ht hpw d hdec
        rw [show checkReadBlock c { sh with fifoEvents := fe } env d = checkReadBlock c sh env d by
          simp [checkReadBlock, firstEmptyFifo, hEvF]]
        cases checkReadBlock c sh env d with
        | some _ => rfl
        | none =>
          dsimp only
          have hEr : buildKrakenEvalRegs cid c { sh with fifoEvents := fe } env d =
              buildKrakenEvalRegs cid c sh env d := by
            simp [buildKrakenEvalRegs, readBioReg_with_fe cid c sh fe env _ hr1,
              readBioReg_with_fe cid c sh fe env _ hr2]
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
            simp only [Option.map_some]
            cases d.rd with
            | none => rfl
            | some rd =>
              cases wb? with
              | none => rfl
              | some _ =>
                simp only [hCw]
                cases checkWriteBlock shM env rd with
                | none => simp [hDw]
                | some _ => cases hasSideEffectOrVolatileRead d <;> simp

private theorem bioStepMemAddr_with_fe (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (fe : FifoEventConfig) (k : BitVec 30)
    (hNoEv : c.trapped = false → c.pendingWb = none →
      ∀ d, bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
        (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d →
        bioEventRd d = false ∧ d.raddr1 ≠ .x30 ∧ d.raddr2 ≠ .x30) :
    bioStepMemAddr? cid c { sh with fifoEvents := fe } { clkCount := k } =
      bioStepMemAddr? cid c sh { clkCount := k } := by
  cases ht : c.trapped with
  | true => simp [bioStepMemAddr?, ht]
  | false =>
    unfold bioStepMemAddr?
    simp only [ht, Bool.false_eq_true, ↓reduceIte]
    cases hpw : c.pendingWb with
    | some _ => rfl
    | none =>
      dsimp only
      have hf1 : bioFetchHalf cid { sh with fifoEvents := fe } (c.pc &&& ~~~1#32) =
          bioFetchHalf cid sh (c.pc &&& ~~~1#32) := by
        simp [bioFetchHalf, bioReadHalf, bioReadWord32_with_fe]
      have hf2 : bioFetchWord32 cid { sh with fifoEvents := fe } (c.pc &&& ~~~1#32) =
          bioFetchWord32 cid sh (c.pc &&& ~~~1#32) := by
        simp [bioFetchWord32, bioReadHalf, bioReadWord32_with_fe]
      rw [hf1, hf2]
      cases hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
          (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) with
      | none => rfl
      | some d =>
        dsimp only
        obtain ⟨hEvF, hr1, hr2⟩ := hNoEv ht hpw d hdec
        rw [show checkReadBlock c { sh with fifoEvents := fe } { clkCount := k } d =
            checkReadBlock c sh { clkCount := k } d by simp [checkReadBlock, firstEmptyFifo, hEvF],
          show buildKrakenEvalRegs cid c { sh with fifoEvents := fe } { clkCount := k } d =
            buildKrakenEvalRegs cid c sh { clkCount := k } d by
              simp [buildKrakenEvalRegs, readBioReg_with_fe cid c sh fe _ _ hr1,
                readBioReg_with_fe cid c sh fe _ _ hr2]]

private theorem core012ConfinedAt_with_fe {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    (fe : FifoEventConfig) (hconf : Core012ConfinedAt cid c sh)
    (hNoEv : c.trapped = false → c.pendingWb = none →
      ∀ d, bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
        (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d →
        bioEventRd d = false ∧ d.raddr1 ≠ .x30 ∧ d.raddr2 ≠ .x30) :
    Core012ConfinedAt cid c { sh with fifoEvents := fe } := by
  unfold Core012ConfinedAt at hconf ⊢
  cases ht : c.trapped with
  | true => trivial
  | false =>
    simp only [ht, Bool.false_eq_true, ↓reduceIte] at hconf ⊢
    cases hpw : c.pendingWb with
    | some _ => simpa [hpw] using hconf
    | none =>
      simp only [hpw] at hconf ⊢
      have hf1 : bioFetchHalf cid { sh with fifoEvents := fe } (c.pc &&& ~~~1#32) =
          bioFetchHalf cid sh (c.pc &&& ~~~1#32) := by
        simp [bioFetchHalf, bioReadHalf, bioReadWord32_with_fe]
      have hf2 : bioFetchWord32 cid { sh with fifoEvents := fe } (c.pc &&& ~~~1#32) =
          bioFetchWord32 cid sh (c.pc &&& ~~~1#32) := by
        simp [bioFetchWord32, bioReadHalf, bioReadWord32_with_fe]
      rw [hf1, hf2]
      rcases hconf with ⟨h1, h2, h3⟩
      refine ⟨h1, h2, ?_⟩
      cases hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
          (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) with
      | none => trivial
      | some d =>
        simp only [hdec] at h3 ⊢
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
      cases hen : s₁.coreEnabled.get cid with
      | false => simpa [stepSystem, hen] using hfe
      | true =>
        have hp := (stepCore_preserves_fifoEvents_filter cid (s₁.cores.get cid) s₁.shared
          { quantum := false, clkCount := clk }).1
        simpa [stepSystem, hen, hp] using hfe
    exact ⟨h2.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.1.2.1.symm.trans hen3, hfe',
      h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2⟩
  | host act =>
    cases act with
    | setCoreCtrl en restart =>
      simp only [isEvent012Cfg, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hev
      rcases hev with ⟨he3, hr3⟩
      refine ⟨⟨fun c hc => ?_, fun _ _ => rfl, h012.2.2.1, fun f hf => ?_,
          h012.2.2.2.2.1, h012.2.2.2.2.2⟩,
        ⟨by simp only [stepSystem, applyHostAction, Vec4.get, hr3, Bool.false_eq_true, ↓reduceIte],
         hen3.trans he3.symm, rfl,
         fun _ => by
           simp only [stepSystem, applyHostAction, Vec4.get, hr3, Bool.false_eq_true, ↓reduceIte],
         rfl, rfl⟩,
        by simp only [stepSystem, applyHostAction, Vec4.get, he3], hfe, rfl, rfl, rfl⟩
      · rcases c with ⟨_ | _ | _ | _ | _, _⟩
        · simp only [stepSystem, applyHostAction, Vec4.get,
            show s₁.cores.e0 = s₂.cores.e0 from h012.1 0 (by decide)]
        · simp only [stepSystem, applyHostAction, Vec4.get,
            show s₁.cores.e1 = s₂.cores.e1 from h012.1 1 (by decide)]
        · simp only [stepSystem, applyHostAction, Vec4.get,
            show s₁.cores.e2 = s₂.cores.e2 from h012.1 2 (by decide)]
        · exact absurd rfl hc
        · omega
      · rcases f with ⟨_ | _ | _ | _ | _, _⟩
        · simp only [stepSystem, applyHostAction, Vec4.get,
            show s₁.shared.fifos.e0 = s₂.shared.fifos.e0 from h012.2.2.2.1 0 fun _ => by decide]
        · simp only [stepSystem, applyHostAction, Vec4.get,
            show s₁.shared.fifos.e1 = s₂.shared.fifos.e1 from h012.2.2.2.1 1 fun _ => by decide]
        · simp only [stepSystem, applyHostAction, Vec4.get,
            show s₁.shared.fifos.e2 = s₂.shared.fifos.e2 from h012.2.2.2.1 2 fun _ => by decide]
        · simp only [stepSystem, applyHostAction, Vec4.get,
            show s₁.shared.fifos.e3 = s₂.shared.fifos.e3 from h012.2.2.2.1 3 hf]
        · omega
    | writeImem cid _ _ | loadImem cid _ _ =>
      have hc3 : cid ≠ 3 := by simpa [isEvent012Cfg] using hev
      cases hen : s₁.coreEnabled.get cid with
      | true =>
        simp [stepSystem, applyHostAction, hen, (h012.2.1 cid hc3).symm.trans hen, h012,
          StateEq3Cfg.refl, hen3, hfe]
      | false =>
        simp only [stepSystem, applyHostAction, hen, (h012.2.1 cid hc3).symm.trans hen,
          Bool.false_eq_true, ↓reduceIte]
        refine ⟨⟨h012.1, h012.2.1, fun o ho => ?_, h012.2.2.2.1, h012.2.2.2.2.1,
            h012.2.2.2.2.2⟩,
          ⟨rfl, rfl, (Vec4.get_set_of_ne _ hc3 _).symm, fun _ => rfl, rfl, rfl⟩,
          hen3, hfe, trivial, trivial, trivial⟩
        by_cases hoc : o = cid
        · subst hoc
          simp [Vec4.get_set_same, h012.2.2.1 o hc3]
        · simp [Vec4.get_set_of_ne _ (Ne.symm hoc), h012.2.2.1 o ho]
    | pushFifo fid _ | popFifo fid =>
      have hfok : cfg.fifo3ToCluster3 = true → fid ≠ 3 := fun hT => by
        simpa [isEvent012Cfg, hT] using hev
      refine ⟨⟨h012.1, h012.2.1, h012.2.2.1, fun f hf => ?_, h012.2.2.2.2.1, h012.2.2.2.2.2⟩,
        ⟨rfl, rfl, rfl, fun hT => (Vec4.get_set_of_ne _ (hfok hT) _).symm, rfl, rfl⟩,
        hen3, hfe, rfl, rfl, rfl⟩
      by_cases hff : f = fid
      · subst hff
        simp [stepSystem, applyHostAction, Vec4.get_set_same, h012.2.2.2.1 f hf]
      · simp [stepSystem, applyHostAction, Vec4.get_set_of_ne _ (Ne.symm hff), h012.2.2.2.1 f hf]
    | clearFifos mask =>
      have hm3 : cfg.fifo3ToCluster3 = true → mask.getLsbD 3 = false := fun hT => by
        simpa [isEvent012Cfg, hT] using hev
      refine ⟨⟨h012.1, h012.2.1, h012.2.2.1, fun f hf => ?_, h012.2.2.2.2.1, h012.2.2.2.2.2⟩,
        ⟨rfl, rfl, rfl, fun hT => by
          simp only [stepSystem, applyHostAction, Vec4.get, hm3 hT, Bool.false_eq_true, ↓reduceIte],
         rfl, rfl⟩, hen3, hfe, rfl, rfl, rfl⟩
      rcases f with ⟨_ | _ | _ | _ | _, _⟩
      · simp only [stepSystem, applyHostAction, Vec4.get,
          show s₁.shared.fifos.e0 = s₂.shared.fifos.e0 from h012.2.2.2.1 0 fun _ => by decide]
      · simp only [stepSystem, applyHostAction, Vec4.get,
          show s₁.shared.fifos.e1 = s₂.shared.fifos.e1 from h012.2.2.2.1 1 fun _ => by decide]
      · simp only [stepSystem, applyHostAction, Vec4.get,
          show s₁.shared.fifos.e2 = s₂.shared.fifos.e2 from h012.2.2.2.1 2 fun _ => by decide]
      · simp only [stepSystem, applyHostAction, Vec4.get,
          show s₁.shared.fifos.e3 = s₂.shared.fifos.e3 from h012.2.2.2.1 3 hf]
      · omega
    | setEvents _ | clearEvents _ =>
      exact ⟨⟨h012.1, h012.2.1, h012.2.2.1, h012.2.2.2.1,
        by simp [stepSystem, applyHostAction, h012.2.2.2.2.1], h012.2.2.2.2.2⟩,
        .refl cfg s₁, hen3, hfe, rfl, rfl, rfl⟩
    | configFifoEvents cfgFe =>
      have hfe' : FifoEventsOkCfg cfg cfgFe := by
        unfold FifoEventsOkCfg
        cases hmode : cfg.fifo3ToCluster3 with
        | false => trivial
        | true =>
          exact (fifoEventsDisjointFrom3Bool_iff cfgFe).mp
            (by simpa [isEvent012Cfg, hmode] using hev)
      exact ⟨⟨h012.1, h012.2.1, h012.2.2.1, h012.2.2.2.1, h012.2.2.2.2.1, rfl⟩,
        .refl cfg s₁, hen3, hfe', rfl, rfl, rfl⟩
    | _ => simp [isEvent012Cfg] at hev
  | _ => simp [isEvent012Cfg] at hev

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
    have hc3 : cid = 3 := by simpa [isEvent3Cfg] using hev
    subst hc3
    have h1 := hconf clk rfl s₁ clk (.refl cfg s₁)
    have h2 := hconf clk rfl s₂ clk h3
    exact ⟨h2.2.2.1, h1.2.2.2.1, by cases hen : s₁.coreEnabled.get 3 <;> simp [stepSystem, hen],
      h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2⟩
  | host act =>
    cases act with
    | pushFifo fid _ | popFifo fid =>
      have hT : cfg.fifo3ToCluster3 = true := by
        cases hmode : cfg.fifo3ToCluster3 <;> simp_all [isEvent3Cfg]
      have hf3 : fid = 3 := by simpa [isEvent3Cfg, hT] using hev
      subst hf3
      exact ⟨⟨h3.1, h3.2.1, h3.2.2.1,
        fun h => by simp [stepSystem, applyHostAction, Vec4.get_set_same, h3.2.2.2.1 h],
        h3.2.2.2.2.1, h3.2.2.2.2.2⟩,
        ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
         fun f hf => (Vec4.get_set_of_ne _ (hf hT).symm _).symm, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
    | clearFifos mask =>
      have hT : cfg.fifo3ToCluster3 = true := by
        cases hmode : cfg.fifo3ToCluster3 <;> simp_all [isEvent3Cfg]
      have hm : mask = 0b1000#4 := by simpa [isEvent3Cfg, hT] using hev
      subst hm
      refine ⟨⟨h3.1, h3.2.1, h3.2.2.1, fun h => by
          have hf3 := h3.2.2.2.1 h
          simp only [stepSystem, applyHostAction, Vec4.get] at hf3 ⊢
          rw [hf3],
        h3.2.2.2.2.1, h3.2.2.2.2.2⟩,
        ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun f hf => ?_, rfl, rfl⟩,
        rfl, rfl, rfl, rfl⟩
      rcases f with ⟨_ | _ | _ | _ | _, _⟩ <;> first | rfl | exact absurd rfl (hf hT) | omega
    | writeExtWord _ _ =>
      exact ⟨⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1,
        by simp [stepSystem, applyHostAction, h3.2.2.2.2.1], h3.2.2.2.2.2⟩,
        .refl cfg s₁, rfl, rfl, rfl, rfl⟩
    | configFilter _ =>
      exact ⟨⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.1, rfl⟩,
        .refl cfg s₁, rfl, rfl, rfl, rfl⟩
    | writeImem cid _ _ | loadImem cid _ _ =>
      have hc3 : cid = 3 := by simpa [isEvent3Cfg] using hev
      subst hc3
      cases hen : s₁.coreEnabled.get 3 with
      | true =>
        simp [stepSystem, applyHostAction, hen, h3.2.1.symm.trans hen, h3, StateEq012Cfg.refl]
      | false =>
        simp only [stepSystem, applyHostAction, hen, h3.2.1.symm.trans hen, Bool.false_eq_true,
          ↓reduceIte]
        exact ⟨⟨h3.1, h3.2.1, by simp [Vec4.get_set_same, h3.2.2.1], h3.2.2.2.1,
          h3.2.2.2.2.1, h3.2.2.2.2.2⟩,
          ⟨fun _ _ => rfl, fun _ _ => rfl, fun o ho => (Vec4.get_set_of_ne _ ho.symm _).symm,
           fun _ _ => rfl, rfl, rfl⟩, trivial, trivial, trivial, trivial⟩
    | _ => simp [isEvent3Cfg] at hev
  | _ => simp [isEvent3Cfg] at hev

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
