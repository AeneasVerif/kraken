/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.KahnMultiCore

/-!
# BaoWeb `3+1` Static Partition & Non-Interference Composer (`KrakenKit.StaticThreePlusOne`)

Zero-Kraken-TCB architectural composition layer for BaoWeb's live production `3+1` BIO firmware
partition (7 UF2 binaries: persistent Core 3 BDMA Shoup-22 GHASH over FIFO 3 + `IFRAM0`,
interleaved with dynamically reloaded 3-core workloads on Cores `0..2` over FIFOs `0..2`, e.g.,
`p256_3core_c{0,1,2}.bin` and `baoweb_2k1p_768_c{0,1,2}.bin`):

1. **Disjoint `3+1` Partition, Exact Step Commutation & Trace Projection:**
   - `CorePartition3Plus1`, `FifoPartition3Plus1`, `FifoEventsDisjointFrom3`, `StateEq012`,
     `StateEq3`.
   - `threePlusOne_step_commute`: exact `BioSystem` equality when commuting any confined Cluster
     `012` event (including Core `0..2` steps and host `setCoreCtrl` / `loadImem` / FIFO `0..2`
     actions preserving bit 3) against any confined Cluster `3` event (Core 3 steps, FIFO 3,
     `writeExtWord`, `configFilter`).
   - `threePlusOne_trace_projection`: projecting ANY interleaved `BioEvent` trace `evs` onto
     `(project012 en3 evs, project3 evs)` yields the exact same Core `0..2` + FIFOs `0..2` +
     events state as `project012` alone AND the exact same Core `3` + FIFO `3` + BDMA `extMem` +
     `filter` state as `project3` alone.
2. **BDMA `FilterConfig` Isolation & Hardware Contention-Freedom (`ERRATA.md` E9/E10):**
   - `stepCore_filter_protects_extMem` & `threePlusOne_filter_isolation`: when
     `disableFilterMem = false`, no core step can overwrite any external memory word outside the
     whitelisted `FilterRange`s and gutters.
   - `threePlusOne_hw_contention_free`: lifts `PriorityDemuxRaceFree` (`x28`/`x29`) and FIFO
     single-writer / single-reader exclusion across all 4 cores and all 4 FIFOs.
3. **Multi-Job Persistent Core 3 Loop Re-Entrancy + Core `0..2` Overlay Reload Composition:**
   - `hostReload012Evs_preserves_core3_and_loads_012`: host overlay reload of Cores `0..2`
     (with bit 3 preserved in `setCoreCtrl`) leaves Core 3 state, IMEM, FIFO 3, `extMem`, and
     `filter` bit-for-bit untouched.
   - `persistentCore3_multiJob_sound`, `multiPhase012_overlay_sound`, and
     `threePlusOne_multiPhase_multiJob_compose`: composes `M` sequential Core 3 jobs with `K`
     sequential Core `0..2` overlay phases under arbitrary `3+1` interleaving.
4. **Universal-Schedule `(pc, memAddr?, stepStatus)` CT & `CoreFair` Liveness Composition:**
   - `threePlusOne_universal_ct_compose`: universal-schedule `bioObsTrace` + `corePcTrace`
     noninterference across all 4 cores (Audit P1-3).
   - `coreFair_leadsTo_of_kahn_progress`, `threePlusOne_coreFair_liveness_compose`, and
     `threePlusOne_safely_compose`: genuine per-core `CoreFair` scheduler-fair termination
     composition without assuming deadlock-freedom (Audit P0-2).
5. **Non-Vacuity Witness (Audit P1-8):**
   - Concrete 2-phase Core `0..2` overlay × 2-job persistent Core 3 BDMA/FIFO3 loop witness
     certifying joint satisfiability of all preconditions.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

open Kraken
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

/-! ## 1. `3+1` State Partition, Event Classification, Confinement, and Observation Trace -/

/-- Canonical `3+1` core partition: Cores `{0, 1, 2}` belong to the dynamic overlay cluster,
Core `3` belongs to the persistent BDMA service cluster. -/
def CorePartition3Plus1 (cid : CoreId) : Bool := cid.val < 3

/-- Canonical `3+1` FIFO partition: FIFOs `{0, 1, 2}` belong to Cores `{0, 1, 2}`,
FIFO `3` belongs to Core `3`. -/
def FifoPartition3Plus1 (fid : FifoId) : Bool := fid.val < 3

/-- Hardware FIFO-level event slots `6` and `7` (monitoring FIFO `3`) are disabled, so
`BioSharedState.aggregatedEvents` is completely independent of FIFO `3`. -/
def FifoEventsDisjointFrom3 (cfg : FifoEventConfig) : Prop :=
  cfg.eqMask.getLsbD 6 = false ∧ cfg.eqMask.getLsbD 7 = false ∧
  cfg.ltMask.getLsbD 6 = false ∧ cfg.ltMask.getLsbD 7 = false ∧
  cfg.gtMask.getLsbD 6 = false ∧ cfg.gtMask.getLsbD 7 = false

/-- Computable check for `FifoEventsDisjointFrom3`. -/
def fifoEventsDisjointFrom3Bool (cfg : FifoEventConfig) : Bool :=
  !cfg.eqMask.getLsbD 6 && !cfg.eqMask.getLsbD 7 &&
  !cfg.ltMask.getLsbD 6 && !cfg.ltMask.getLsbD 7 &&
  !cfg.gtMask.getLsbD 6 && !cfg.gtMask.getLsbD 7

theorem fifoEventsDisjointFrom3Bool_iff (cfg : FifoEventConfig) :
    fifoEventsDisjointFrom3Bool cfg = true ↔ FifoEventsDisjointFrom3 cfg := by
  simp [fifoEventsDisjointFrom3Bool, FifoEventsDisjointFrom3, and_assoc]

theorem fifoEventsDisjointFrom3_default : FifoEventsDisjointFrom3 ({} : FifoEventConfig) :=
  (fifoEventsDisjointFrom3Bool_iff _).mp rfl

/-- Exact state equality on Cluster `012`: Cores `0..2`, enable bits `0..2`, IMEMs `0..2`,
FIFOs `0..2`, sticky `eventBits`, and `fifoEvents`. -/
def StateEq012 (s₁ s₂ : BioSystem) : Prop :=
  (∀ c : CoreId, c ≠ 3 → s₁.cores.get c = s₂.cores.get c) ∧
  (∀ c : CoreId, c ≠ 3 → s₁.coreEnabled.get c = s₂.coreEnabled.get c) ∧
  (∀ c : CoreId, c ≠ 3 → s₁.shared.imems.get c = s₂.shared.imems.get c) ∧
  (∀ f : FifoId, f ≠ 3 → s₁.shared.fifos.get f = s₂.shared.fifos.get f) ∧
  s₁.shared.eventBits = s₂.shared.eventBits ∧
  s₁.shared.fifoEvents = s₂.shared.fifoEvents

/-- Exact state equality on Cluster `3`: Core `3`, enable bit `3`, IMEM `3`, FIFO `3`,
external BDMA memory `extMem`, and BDMA address filter `filter`. -/
def StateEq3 (s₁ s₂ : BioSystem) : Prop :=
  s₁.cores.get 3 = s₂.cores.get 3 ∧
  s₁.coreEnabled.get 3 = s₂.coreEnabled.get 3 ∧
  s₁.shared.imems.get 3 = s₂.shared.imems.get 3 ∧
  s₁.shared.fifos.get 3 = s₂.shared.fifos.get 3 ∧
  s₁.shared.extMem = s₂.shared.extMem ∧
  s₁.shared.filter = s₂.shared.filter

theorem StateEq012.refl (s : BioSystem) : StateEq012 s s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩

theorem StateEq012.symm {s₁ s₂ : BioSystem} (h : StateEq012 s₁ s₂) : StateEq012 s₂ s₁ :=
  ⟨fun c hc => (h.1 c hc).symm, fun c hc => (h.2.1 c hc).symm,
   fun c hc => (h.2.2.1 c hc).symm, fun f hf => (h.2.2.2.1 f hf).symm,
   h.2.2.2.2.1.symm, h.2.2.2.2.2.symm⟩

theorem StateEq012.trans {s₁ s₂ s₃ : BioSystem}
    (h₁ : StateEq012 s₁ s₂) (h₂ : StateEq012 s₂ s₃) : StateEq012 s₁ s₃ :=
  ⟨fun c hc => (h₁.1 c hc).trans (h₂.1 c hc),
   fun c hc => (h₁.2.1 c hc).trans (h₂.2.1 c hc),
   fun c hc => (h₁.2.2.1 c hc).trans (h₂.2.2.1 c hc),
   fun f hf => (h₁.2.2.2.1 f hf).trans (h₂.2.2.2.1 f hf),
   h₁.2.2.2.2.1.trans h₂.2.2.2.2.1, h₁.2.2.2.2.2.trans h₂.2.2.2.2.2⟩

theorem StateEq3.refl (s : BioSystem) : StateEq3 s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem StateEq3.symm {s₁ s₂ : BioSystem} (h : StateEq3 s₁ s₂) : StateEq3 s₂ s₁ :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2.symm⟩

theorem StateEq3.trans {s₁ s₂ s₃ : BioSystem}
    (h₁ : StateEq3 s₁ s₂) (h₂ : StateEq3 s₂ s₃) : StateEq3 s₁ s₃ :=
  ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.1.trans h₂.2.2.1,
   h₁.2.2.2.1.trans h₂.2.2.2.1, h₁.2.2.2.2.1.trans h₂.2.2.2.2.1,
   h₁.2.2.2.2.2.trans h₂.2.2.2.2.2⟩

theorem stateEq012_of_viewEq {s₁ s₂ : BioSystem} (h : BioCryptoViewEq s₁ s₂) :
    StateEq012 s₁ s₂ :=
  ⟨fun _ _ => by rw [h.1], fun _ _ => by rw [h.2.1], fun _ _ => by rw [h.2.2.1],
   fun _ _ => by rw [h.2.2.2.1], h.2.2.2.2.1, h.2.2.2.2.2.1⟩

theorem stateEq3_of_viewEq {s₁ s₂ : BioSystem} (h : BioCryptoViewEq s₁ s₂) :
    StateEq3 s₁ s₂ :=
  ⟨by rw [h.1], by rw [h.2.1], by rw [h.2.2.1], by rw [h.2.2.2.1],
   h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

private theorem vec4_eq_of_012_3 {α : Type} {u v : Vec4 α}
    (h012 : ∀ i : Fin 4, i ≠ 3 → u.get i = v.get i) (h3 : u.get 3 = v.get 3) : u = v := by
  cases u
  cases v
  exact congr (congr (congr (congrArg Vec4.mk (h012 0 (by decide))) (h012 1 (by decide)))
    (h012 2 (by decide))) h3

/-- Full `BioSystem` extensionality from `StateEq012`, `StateEq3`, and unchanged auxiliary
fields (`quantumEpoch`, `gpio`, `irqCfg`). -/
theorem bioSystem_eq_of_eq012_eq3 {s₁ s₂ : BioSystem}
    (h012 : StateEq012 s₁ s₂) (h3 : StateEq3 s₁ s₂)
    (hqe : s₁.quantumEpoch = s₂.quantumEpoch)
    (hgpio : s₁.shared.gpio = s₂.shared.gpio)
    (hirq : s₁.shared.irqCfg = s₂.shared.irqCfg) : s₁ = s₂ := by
  rcases s₁ with ⟨c1, ce1, qe1, ⟨f1, g1, eb1, fe1, im1, em1, fl1, iq1⟩⟩
  rcases s₂ with ⟨c2, ce2, qe2, ⟨f2, g2, eb2, fe2, im2, em2, fl2, iq2⟩⟩
  have hc := vec4_eq_of_012_3 h012.1 h3.1
  have hce := vec4_eq_of_012_3 h012.2.1 h3.2.1
  have him := vec4_eq_of_012_3 h012.2.2.1 h3.2.2.1
  have hf := vec4_eq_of_012_3 h012.2.2.2.1 h3.2.2.2.1
  subst hc hce him hf hqe hgpio hirq
  have h1 := h012.2.2.2.2.1
  have h2 := h012.2.2.2.2.2
  have h4 := h3.2.2.2.2.1
  have h5 := h3.2.2.2.2.2
  subst h1 h2 h4 h5
  rfl

/-- Events strictly belonging to Cluster `012` (Cores `0..2`, FIFOs `0..2`, events, IMEMs `0..2`,
and `setCoreCtrl` leaving Core `3` enable = `en3` and `restart[3] = 0`). -/
def isEvent012 (en3 : Bool) : BioEvent → Bool
  | .coreStep cid _ => cid != 3
  | .host (.setCoreCtrl en restart) => (en.getLsbD 3 == en3) && !restart.getLsbD 3
  | .host (.writeImem cid _ _) => cid != 3
  | .host (.loadImem cid _ _) => cid != 3
  | .host (.pushFifo fid _) => fid != 3
  | .host (.popFifo fid) => fid != 3
  | .host (.clearFifos mask) => !mask.getLsbD 3
  | .host (.setEvents _) => true
  | .host (.clearEvents _) => true
  | .host (.configFifoEvents cfg) => fifoEventsDisjointFrom3Bool cfg
  | _ => false

/-- Events strictly belonging to Cluster `3` (Core `3`, FIFO `3`, `writeExtWord`, `configFilter`,
and Core `3` IMEM writes). Disjoint from `isEvent012 en3`. -/
def isEvent3 : BioEvent → Bool
  | .coreStep cid _ => cid == 3
  | .host (.pushFifo fid _) => fid == 3
  | .host (.popFifo fid) => fid == 3
  | .host (.clearFifos mask) => mask == 0b1000#4
  | .host (.writeExtWord _ _) => true
  | .host (.configFilter _) => true
  | .host (.writeImem cid _ _) => cid == 3
  | .host (.loadImem cid _ _) => cid == 3
  | _ => false

/-- Neutral environment events (`.pinChange`, `.quantumTick`) that preserve both `StateEq012`
and `StateEq3` under `NoQuantumAccess`. -/
def isEventNeutral : BioEvent → Bool
  | .pinChange _ => true
  | .quantumTick _ _ => true
  | _ => false

/-- Any valid `3+1` system event belongs to Cluster `012`, Cluster `3`, or is neutral. -/
def IsEvent3Plus1 (en3 : Bool) (ev : BioEvent) : Prop :=
  isEvent012 en3 ev = true ∨ isEvent3 ev = true ∨ isEventNeutral ev = true

theorem isEvent012_isEvent3_disjoint (en3 : Bool) (ev : BioEvent) :
    ¬ (isEvent012 en3 ev = true ∧ isEvent3 ev = true) := by
  cases ev with
  | coreStep cid _ => simp [isEvent012, isEvent3]
  | host act =>
    cases act with
    | clearFifos mask =>
      intro ⟨h1, h2⟩
      simp only [isEvent3, beq_iff_eq] at h2
      subst h2
      simp [isEvent012] at h1
    | _ => simp [isEvent012, isEvent3]
  | _ => simp [isEvent012, isEvent3]

/-- Project an interleaved `3+1` event trace onto Cluster `012`. -/
noncomputable def project012 (en3 : Bool) (evs : List BioEvent) : List BioEvent :=
  evs.filter (isEvent012 en3)

/-- Project an interleaved `3+1` event trace onto Cluster `3`. -/
noncomputable def project3 (evs : List BioEvent) : List BioEvent :=
  evs.filter isEvent3

/-- Local 4 KiB private SRAM address predicate (`addr[31:28] = 0`). -/
def isLocalRamAddr (addr : BitVec 32) : Bool :=
  (addr &&& ~~~3#32).extractLsb' 28 4 == 0#4

theorem routeAddr_of_isLocalRamAddr (cfg : FilterConfig) (addr : BitVec 32)
    (h : isLocalRamAddr addr = true) :
    routeAddr cfg addr = .localRam ((addr &&& ~~~3#32).extractLsb' 2 10) := by
  unfold routeAddr
  dsimp only
  rw [show ((addr &&& ~~~3#32).extractLsb' 28 4 == 0#4) = true from h]
  rfl

/-- Pure zero-Kraken-TCB memory address observed during a single `stepCore` invocation (`none`
for trapped, pending-writeback, read-blocked, or non-memory instructions). -/
noncomputable def bioStepMemAddr? (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) : Option (BitVec 32) :=
  if c.trapped then none
  else match c.pendingWb with
  | some _ => none
  | none =>
    let pc32 := c.pc &&& ~~~1#32
    match bioDecode (bioFetchHalf cid sh pc32) (bioFetchWord32 cid sh pc32) with
    | none => none
    | some d =>
      match checkReadBlock c sh env d with
      | some _ => none
      | none =>
        letI : Kraken.Labels := ⟨fun _ => none⟩
        let evalRegs := buildKrakenEvalRegs cid c sh env d
        let nextPc32 : BitVec 32 := (pc32 + BitVec.ofNat 32 d.size) &&& ~~~1#32
        let p : Std.Rco Int64 :=
          ⟨Int64.ofBitVec (pc32.zeroExtend 64), Int64.ofBitVec (nextPc32.zeroExtend 64)⟩
        match d.instr.op with
        | .LB _ src | .LH _ src | .LW _ src | .LBU _ src | .LHU _ src => some (src.eval evalRegs p)
        | .SB _ dst | .SH _ dst | .SW _ dst => some (dst.eval evalRegs p)
        | _ => none

/-- Pure zero-Kraken-TCB single-step constant-time observation record (`Audit P1-3`):
captures `(pc, memAddr?, stepStatus)` — architectural PC, effective load/store address (if any),
and step/block/trap status. -/
structure BioObsEvent where
  pc       : BitVec 32
  memAddr? : Option (BitVec 32)
  status   : StepStatus
  deriving Repr, BEq, DecidableEq

/-- Single-step CT observation emitted when core `cid` executes `.coreStep cid clk` on `sys`. -/
noncomputable def bioCoreObs (cid : CoreId) (sys : BioSystem) (clk : BitVec 30) : BioObsEvent :=
  if !sys.coreEnabled.get cid then
    { pc := (sys.cores.get cid).pc, memAddr? := none, status := .blocked .disabled }
  else
    let env : BioCoreEnv := { quantum := false, clkCount := clk }
    { pc := (sys.cores.get cid).pc
      memAddr? := bioStepMemAddr? cid (sys.cores.get cid) sys.shared env
      status := (stepCore cid (sys.cores.get cid) sys.shared env).2.2 }

/-- Per-core `(pc, memAddr?, stepStatus)` observation trace along an arbitrary `BioEvent` trace
(records one `BioObsEvent` for every `.coreStep cid clk` event). -/
noncomputable def bioObsTrace (cid : CoreId) : BioSystem → List BioEvent → List BioObsEvent
  | _, [] => []
  | sys, ev :: rest =>
    let restTr := bioObsTrace cid (stepSystem sys ev).1 rest
    match ev with
    | .coreStep c clk => if c == cid then bioCoreObs cid sys clk :: restTr else restTr
    | _ => restTr

/-- **Cluster `012` Single-Step Confinement (`Core012ConfinedAt`):**
Core `cid` (`cid ≠ 3`) stays strictly within Cluster `012`: private 4 KiB SRAM fetch and
load/store addresses (`isLocalRamAddr`), zero FIFO `3` (`x19`) reads/writes, and zero shared
GPIO (`x21..x25`) reads/writes. -/
def Core012ConfinedAt (cid : CoreId) (c : BioCoreState) (sh : BioSharedState) : Prop :=
  if c.trapped then True
  else match c.pendingWb with
  | some wb =>
    wb.rd ≠ .x19 ∧ wb.rd ≠ .x21 ∧ wb.rd ≠ .x22 ∧ wb.rd ≠ .x23 ∧ wb.rd ≠ .x24 ∧ wb.rd ≠ .x25
  | none =>
    let pc32 := c.pc &&& ~~~1#32
    isLocalRamAddr pc32 = true ∧ isLocalRamAddr (pc32 + 2#32) = true ∧
    match bioDecode (bioFetchHalf cid sh pc32) (bioFetchWord32 cid sh pc32) with
    | none => True
    | some d =>
      (bioFifoRdMask d).getLsbD 3 = false ∧
      d.raddr1 ≠ .x19 ∧ d.raddr2 ≠ .x19 ∧ d.raddr1 ≠ .x21 ∧ d.raddr2 ≠ .x21 ∧
      (∀ rd, d.rd = some rd →
        rd ≠ .x19 ∧ rd ≠ .x21 ∧ rd ≠ .x22 ∧ rd ≠ .x23 ∧ rd ≠ .x24 ∧ rd ≠ .x25) ∧
      (∀ (clk : BitVec 30) (a : BitVec 32),
        bioStepMemAddr? cid c sh { quantum := false, clkCount := clk } = some a →
          isLocalRamAddr a = true)

/-- **Cluster `3` Single-Step Confinement (`Core3ConfinedAt`):**
Core `3` stays strictly within Cluster `3` (its private IMEM/DMEM, BDMA `extMem` + `filter`,
and FIFO `3` `x19`): zero FIFO `0..2` (`x16..x18`) reads/writes, zero shared GPIO (`x21..x25`)
reads/writes, and zero event (`x28..x30`) reads/writes. -/
def Core3ConfinedAt (c : BioCoreState) (sh : BioSharedState) : Prop :=
  if c.trapped then True
  else match c.pendingWb with
  | some wb =>
    wb.rd ≠ .x16 ∧ wb.rd ≠ .x17 ∧ wb.rd ≠ .x18 ∧
    wb.rd ≠ .x21 ∧ wb.rd ≠ .x22 ∧ wb.rd ≠ .x23 ∧ wb.rd ≠ .x24 ∧ wb.rd ≠ .x25 ∧
    wb.rd ≠ .x28 ∧ wb.rd ≠ .x29
  | none =>
    let pc32 := c.pc &&& ~~~1#32
    match bioDecode (bioFetchHalf 3 sh pc32) (bioFetchWord32 3 sh pc32) with
    | none => True
    | some d =>
      (bioFifoRdMask d &&& 0b0111#4) = 0#4 ∧
      (d.raddr1 ≠ .x16 ∧ d.raddr1 ≠ .x17 ∧ d.raddr1 ≠ .x18 ∧ d.raddr1 ≠ .x21 ∧ d.raddr1 ≠ .x30) ∧
      (d.raddr2 ≠ .x16 ∧ d.raddr2 ≠ .x17 ∧ d.raddr2 ≠ .x18 ∧ d.raddr2 ≠ .x21 ∧ d.raddr2 ≠ .x30) ∧
      (∀ rd, d.rd = some rd →
        rd ≠ .x16 ∧ rd ≠ .x17 ∧ rd ≠ .x18 ∧
        rd ≠ .x21 ∧ rd ≠ .x22 ∧ rd ≠ .x23 ∧ rd ≠ .x24 ∧ rd ≠ .x25 ∧
        rd ≠ .x28 ∧ rd ≠ .x29)

/-- Core `cid` is enabled and its next instruction pops FIFO `fid` (`ERRATA.md` E9.5). -/
def CoreReadsFifo (cid : CoreId) (fid : FifoId) (sys : BioSystem) : Prop :=
  sys.coreEnabled.get cid = true ∧ (sys.cores.get cid).trapped = false ∧
  (sys.cores.get cid).pendingWb = none ∧
  let pc32 := (sys.cores.get cid).pc &&& ~~~1#32
  match bioDecode (bioFetchHalf cid sys.shared pc32) (bioFetchWord32 cid sys.shared pc32) with
  | some d => (bioFifoRdMask d).getLsbD fid.val = true
  | none => False

/-- Core `cid` is enabled and its next instruction writes FIFO `fid` (`ERRATA.md` E9.1). -/
def CoreWritesFifo (cid : CoreId) (fid : FifoId) (sys : BioSystem) : Prop :=
  sys.coreEnabled.get cid = true ∧ (sys.cores.get cid).trapped = false ∧
  match (sys.cores.get cid).pendingWb with
  | some wb => regToFifo? wb.rd = some fid
  | none =>
    let pc32 := (sys.cores.get cid).pc &&& ~~~1#32
    match bioDecode (bioFetchHalf cid sys.shared pc32) (bioFetchWord32 cid sys.shared pc32) with
    | some d => match d.rd with | some rd => regToFifo? rd = some fid | none => False
    | none => False

/-- Global FIFO single-writer & single-reader contention freedom across all 4 cores and 4 FIFOs
(`ERRATA.md` E9.1 / E9.5, Audit P2-5). -/
def FifoSingleWriterReaderFree (P : BioSystem → Prop) : Prop :=
  ∀ sys, P sys → ∀ fid : FifoId,
    (∀ c₁ c₂, CoreWritesFifo c₁ fid sys → CoreWritesFifo c₂ fid sys → c₁ = c₂) ∧
    (∀ c₁ c₂, CoreReadsFifo c₁ fid sys → CoreReadsFifo c₂ fid sys → c₁ = c₂)

/-! ## 2. Single-Step Confinement, Exact Step Commutation, and Trace Projection -/

theorem evalFifoEventBits_eq_of_eq012 {f₁ f₂ : Vec4 BioFifo} {cfg : FifoEventConfig}
    (hf : ∀ f : FifoId, f ≠ 3 → f₁.get f = f₂.get f)
    (hdisj : FifoEventsDisjointFrom3 cfg) :
    evalFifoEventBits f₁ cfg = evalFifoEventBits f₂ cfg := by
  have hbit : ∀ s : Fin 8,
      let fid : FifoId := ⟨s.val / 2, by omega⟩
      let fire (fs : Vec4 BioFifo) :=
        (cfg.eqMask.getLsbD s.val && ((fs.get fid).level == cfg.levelAt s)) ||
        (cfg.ltMask.getLsbD s.val && ((fs.get fid).level.ult (cfg.levelAt s))) ||
        (cfg.gtMask.getLsbD s.val && ((cfg.levelAt s).ult (fs.get fid).level))
      (if fire f₁ then 1#1 else 0#1) = (if fire f₂ then 1#1 else 0#1) := by
    intro s
    rcases s with ⟨n, hn⟩
    match n, hn with
    | 0, _ | 1, _ => simp [hf 0 (by decide)]
    | 2, _ | 3, _ => simp [hf 1 (by decide)]
    | 4, _ | 5, _ => simp [hf 2 (by decide)]
    | 6, _ =>
      dsimp only
      rw [hdisj.1, hdisj.2.2.1, hdisj.2.2.2.2.1]
      rfl
    | 7, _ =>
      dsimp only
      rw [hdisj.2.1, hdisj.2.2.2.1, hdisj.2.2.2.2.2]
      rfl
  unfold evalFifoEventBits
  dsimp only
  rw [hbit ⟨7, by decide⟩, hbit ⟨6, by decide⟩, hbit ⟨5, by decide⟩, hbit ⟨4, by decide⟩,
    hbit ⟨3, by decide⟩, hbit ⟨2, by decide⟩, hbit ⟨1, by decide⟩, hbit ⟨0, by decide⟩]

theorem aggregatedEvents_eq_of_eq012 {s₁ s₂ : BioSystem}
    (h012 : StateEq012 s₁ s₂) (hdisj : FifoEventsDisjointFrom3 s₁.shared.fifoEvents) :
    s₁.shared.aggregatedEvents = s₂.shared.aggregatedEvents := by
  simp only [BioSharedState.aggregatedEvents, h012.2.2.2.2.1, h012.2.2.2.2.2]
  rw [evalFifoEventBits_eq_of_eq012 h012.2.2.2.1 (h012.2.2.2.2.2 ▸ hdisj)]

private theorem bioReadWord32_localRam {cid : CoreId} {sh : BioSharedState} {addr : BitVec 32}
    (h : isLocalRamAddr addr = true) :
    bioReadWord32 cid sh addr =
      (sh.imems.get cid).readWord ((addr &&& ~~~3#32).extractLsb' 2 10) := by
  simp [bioReadWord32, routeAddr_of_isLocalRamAddr sh.filter addr h]

private theorem bioWriteMasked_localRam {cid : CoreId} {sh : BioSharedState} {addr w : BitVec 32}
    {strb : BitVec 4} (h : isLocalRamAddr addr = true) :
    bioWriteMasked cid sh addr w strb =
      { sh with
        imems := sh.imems.set cid
          ((sh.imems.get cid).writeMasked ((addr &&& ~~~3#32).extractLsb' 2 10) w strb) } := by
  simp [bioWriteMasked, routeAddr_of_isLocalRamAddr sh.filter addr h]

private theorem bioReadWord32_congr_3 {sh₁ sh₂ : BioSharedState}
    (him : sh₁.imems.get 3 = sh₂.imems.get 3) (hext : sh₁.extMem = sh₂.extMem)
    (hflt : sh₁.filter = sh₂.filter) (a : BitVec 32) :
    bioReadWord32 3 sh₁ a = bioReadWord32 3 sh₂ a := by
  unfold bioReadWord32
  rw [hflt]
  cases routeAddr sh₂.filter a <;> simp [him, hext]

private theorem bioWriteMasked_3_frame_congr {sh₁ sh₂ : BioSharedState}
    (him : sh₁.imems.get 3 = sh₂.imems.get 3) (hext : sh₁.extMem = sh₂.extMem)
    (hflt : sh₁.filter = sh₂.filter) (addr w : BitVec 32) (strb : BitVec 4) :
    let sh₁' := bioWriteMasked 3 sh₁ addr w strb
    let sh₂' := bioWriteMasked 3 sh₂ addr w strb
    sh₁'.imems.get 3 = sh₂'.imems.get 3 ∧ sh₁'.extMem = sh₂'.extMem ∧
    sh₁'.filter = sh₂'.filter ∧
    (∀ c : CoreId, c ≠ 3 → sh₁'.imems.get c = sh₁.imems.get c) ∧
    sh₁'.fifos = sh₁.fifos ∧ sh₁'.gpio = sh₁.gpio ∧
    sh₁'.eventBits = sh₁.eventBits ∧ sh₁'.fifoEvents = sh₁.fifoEvents ∧
    sh₁'.filter = sh₁.filter ∧ sh₁'.irqCfg = sh₁.irqCfg := by
  have hr : routeAddr sh₁.filter addr = routeAddr sh₂.filter addr := by rw [hflt]
  unfold bioWriteMasked
  rw [hr]
  cases routeAddr sh₂.filter addr with
  | localRam widx =>
    exact ⟨by simp [Vec4.get_set_same, him], hext, hflt,
      fun c hc => Vec4.get_set_of_ne _ hc.symm _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | bdmaPeri _ _ | bdmaMem _ _ =>
    exact ⟨him, by simp [hext], hflt, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | bdmaUnmapped =>
    exact ⟨him, hext, hflt, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem evalBioEffects_3_frame_congr {sh₁ sh₂ : BioSharedState}
    (him : sh₁.imems.get 3 = sh₂.imems.get 3) (hext : sh₁.extMem = sh₂.extMem)
    (hflt : sh₁.filter = sh₂.filter) (eff : Kraken.RISCV.Effects 32) :
    match evalBioEffects 3 sh₁ eff, evalBioEffects 3 sh₂ eff with
    | none, none => True
    | some (st₁, sh₁'), some (st₂, sh₂') =>
      st₁ = st₂ ∧ sh₁'.imems.get 3 = sh₂'.imems.get 3 ∧
      sh₁'.extMem = sh₂'.extMem ∧ sh₁'.filter = sh₂'.filter ∧
      (∀ c : CoreId, c ≠ 3 → sh₁'.imems.get c = sh₁.imems.get c) ∧
      sh₁'.fifos = sh₁.fifos ∧ sh₁'.gpio = sh₁.gpio ∧
      sh₁'.eventBits = sh₁.eventBits ∧ sh₁'.fifoEvents = sh₁.fifoEvents ∧
      sh₁'.filter = sh₁.filter ∧ sh₁'.irqCfg = sh₁.irqCfg
    | _, _ => False := by
  induction eff generalizing sh₁ sh₂ with
  | done st =>
    exact ⟨rfl, him, hext, hflt, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
    exact ih () him hext hflt
  | nonmem_load _ addr bits _ ih =>
    simp only [evalBioEffects, bioReadByte, bioReadHalf,
      bioReadWord32_congr_3 him hext hflt addr]
    exact ih _ _ him hext hflt
  | nonmem_store dmem addr bs ret ih =>
    simp only [evalBioEffects, bioWriteByte, bioWriteHalf, bioWriteWord32]
    have hStep : ∀ (w : BitVec 32) (strb : BitVec 4),
        let sh₁' := bioWriteMasked 3 sh₁ addr w strb
        let sh₂' := bioWriteMasked 3 sh₂ addr w strb
        match evalBioEffects 3 sh₁' (ret dmem), evalBioEffects 3 sh₂' (ret dmem) with
        | none, none => True
        | some (st₁, sh₁''), some (st₂, sh₂'') =>
          st₁ = st₂ ∧ sh₁''.imems.get 3 = sh₂''.imems.get 3 ∧
          sh₁''.extMem = sh₂''.extMem ∧ sh₁''.filter = sh₂''.filter ∧
          (∀ c : CoreId, c ≠ 3 → sh₁''.imems.get c = sh₁.imems.get c) ∧
          sh₁''.fifos = sh₁.fifos ∧ sh₁''.gpio = sh₁.gpio ∧
          sh₁''.eventBits = sh₁.eventBits ∧ sh₁''.fifoEvents = sh₁.fifoEvents ∧
          sh₁''.filter = sh₁.filter ∧ sh₁''.irqCfg = sh₁.irqCfg
        | _, _ => False := fun w strb => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
        bioWriteMasked_3_frame_congr him hext hflt addr w strb
      have hRec := ih dmem h1 h2 h3
      cases he1 : evalBioEffects 3 (bioWriteMasked 3 sh₁ addr w strb) (ret dmem) with
      | none =>
        cases he2 : evalBioEffects 3 (bioWriteMasked 3 sh₂ addr w strb) (ret dmem) with
        | none => simp only [he1, he2]
        | some _ => simp only [he1, he2] at hRec
      | some p1 =>
        cases he2 : evalBioEffects 3 (bioWriteMasked 3 sh₂ addr w strb) (ret dmem) with
        | none => simp only [he1, he2] at hRec
        | some p2 =>
          simp only [he1, he2] at hRec ⊢
          rcases hRec with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩
          exact ⟨r1, r2, r3, r4, fun c hc => (r5 c hc).trans (h4 c hc), r6.trans h5, r7.trans h6,
            r8.trans h7, r9.trans h8, r10.trans h9, r11.trans h10⟩
    by_cases h1 : (bs.length == 1) = true
    · simp only [h1, ↓reduceIte]
      exact hStep _ _
    · by_cases h2 : (bs.length == 2) = true
      · simp only [h1, h2, ↓reduceIte]
        exact hStep _ _
      · simp only [h1, h2]
        exact hStep _ _
  | gp_unaligned _ _ | unimplemented _ | divide_error | unaligned_sp _
  | nonmem_rmw _ _ _ _ _ _ | undefined _ =>
    trivial

private theorem execBioDatapath_3_frame_congr {sh₁ sh₂ : BioSharedState}
    (him : sh₁.imems.get 3 = sh₂.imems.get 3) (hext : sh₁.extMem = sh₂.extMem)
    (hflt : sh₁.filter = sh₂.filter) (er : Kraken.RISCV.RegFile 32)
    (pc32 : BitVec 32) (d : DecodedBioInstr) :
    match execBioDatapath 3 sh₁ er pc32 d, execBioDatapath 3 sh₂ er pc32 d with
    | none, none => True
    | some (npc₁, wb₁, sh₁'), some (npc₂, wb₂, sh₂') =>
      npc₁ = npc₂ ∧ wb₁ = wb₂ ∧ sh₁'.imems.get 3 = sh₂'.imems.get 3 ∧
      sh₁'.extMem = sh₂'.extMem ∧ sh₁'.filter = sh₂'.filter ∧
      (∀ c : CoreId, c ≠ 3 → sh₁'.imems.get c = sh₁.imems.get c) ∧
      sh₁'.fifos = sh₁.fifos ∧ sh₁'.gpio = sh₁.gpio ∧
      sh₁'.eventBits = sh₁.eventBits ∧ sh₁'.fifoEvents = sh₁.fifoEvents ∧
      sh₁'.filter = sh₁.filter ∧ sh₁'.irqCfg = sh₁.irqCfg
    | _, _ => False := by
  unfold execBioDatapath execBioDatapathOp
  dsimp only
  letI : Kraken.Labels := ⟨fun _ => none⟩
  generalize heff : Kraken.RISCV.Operation.interp Kraken.RISCV.Config.rv32imc
    d.instr.op _ _ _ _ = eff
  have hE' := evalBioEffects_3_frame_congr him hext hflt eff
  cases he1 : evalBioEffects 3 sh₁ eff with
  | none =>
    cases he2 : evalBioEffects 3 sh₂ eff with
    | some _ => simp only [he1, he2] at hE'
    | none =>
      unfold execMisalignedFallback
      dsimp only
      cases d.instr.op with
      | LH _ src | LHU _ src | LW _ src =>
        simp [bioReadHalf, bioReadWord32_congr_3 him hext hflt, him, hext, hflt]
      | SH rs2 dst =>
        exact ⟨rfl, rfl, bioWriteMasked_3_frame_congr him hext hflt _ _ _⟩
      | SW rs2 dst =>
        exact ⟨rfl, rfl, bioWriteMasked_3_frame_congr him hext hflt _ _ _⟩
      | _ => trivial
  | some p1 =>
    cases he2 : evalBioEffects 3 sh₂ eff with
    | none => simp only [he1, he2] at hE'
    | some p2 =>
      simp only [he1, he2] at hE'
      rcases hE' with ⟨h1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩
      exact ⟨by rw [h1], by rw [h1], r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩

private def EffectsLocalRam : Kraken.RISCV.Effects 32 → Prop
  | .done _ => True
  | .require_read_access _ ok | .require_write_access _ ok | .require_exec_access _ ok =>
    EffectsLocalRam (ok ())
  | .nonmem_load dmem addr _ ret =>
    isLocalRamAddr addr = true ∧ ∀ bs : List UInt8, EffectsLocalRam (ret bs dmem)
  | .nonmem_store dmem addr _ ret =>
    isLocalRamAddr addr = true ∧ EffectsLocalRam (ret dmem)
  | _ => True

private theorem evalBioEffects_localRam_frame_congr {cid : CoreId} {sh₁ sh₂ : BioSharedState}
    (him : sh₁.imems.get cid = sh₂.imems.get cid) (eff : Kraken.RISCV.Effects 32)
    (hloc : EffectsLocalRam eff) :
    match evalBioEffects cid sh₁ eff, evalBioEffects cid sh₂ eff with
    | none, none => True
    | some (st₁, sh₁'), some (st₂, sh₂') =>
      st₁ = st₂ ∧ sh₁'.imems.get cid = sh₂'.imems.get cid ∧
      (∀ c : CoreId, c ≠ cid → sh₁'.imems.get c = sh₁.imems.get c) ∧
      (∀ c : CoreId, c ≠ cid → sh₂'.imems.get c = sh₂.imems.get c) ∧
      sh₁'.fifos = sh₁.fifos ∧ sh₁'.gpio = sh₁.gpio ∧
      sh₁'.eventBits = sh₁.eventBits ∧ sh₁'.fifoEvents = sh₁.fifoEvents ∧
      sh₁'.extMem = sh₁.extMem ∧ sh₁'.filter = sh₁.filter ∧ sh₁'.irqCfg = sh₁.irqCfg ∧
      sh₂'.fifos = sh₂.fifos ∧ sh₂'.gpio = sh₂.gpio ∧
      sh₂'.eventBits = sh₂.eventBits ∧ sh₂'.fifoEvents = sh₂.fifoEvents ∧
      sh₂'.extMem = sh₂.extMem ∧ sh₂'.filter = sh₂.filter ∧ sh₂'.irqCfg = sh₂.irqCfg
    | _, _ => False := by
  induction eff generalizing sh₁ sh₂ with
  | done st =>
    exact ⟨rfl, him, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
    exact ih () him hloc
  | nonmem_load _ addr bits _ ih =>
    simp only [evalBioEffects, bioReadByte, bioReadHalf, bioReadWord32_localRam hloc.1]
    rw [him]
    exact ih _ _ him (hloc.2 _)
  | nonmem_store dmem addr bs ret ih =>
    simp only [evalBioEffects, bioWriteByte, bioWriteHalf, bioWriteWord32]
    have hStep : ∀ (w : BitVec 32) (strb : BitVec 4),
        let sh₁' := bioWriteMasked cid sh₁ addr w strb
        let sh₂' := bioWriteMasked cid sh₂ addr w strb
        match evalBioEffects cid sh₁' (ret dmem), evalBioEffects cid sh₂' (ret dmem) with
        | none, none => True
        | some (st₁, sh₁''), some (st₂, sh₂'') =>
          st₁ = st₂ ∧ sh₁''.imems.get cid = sh₂''.imems.get cid ∧
          (∀ c : CoreId, c ≠ cid → sh₁''.imems.get c = sh₁.imems.get c) ∧
          (∀ c : CoreId, c ≠ cid → sh₂''.imems.get c = sh₂.imems.get c) ∧
          sh₁''.fifos = sh₁.fifos ∧ sh₁''.gpio = sh₁.gpio ∧
          sh₁''.eventBits = sh₁.eventBits ∧ sh₁''.fifoEvents = sh₁.fifoEvents ∧
          sh₁''.extMem = sh₁.extMem ∧ sh₁''.filter = sh₁.filter ∧ sh₁''.irqCfg = sh₁.irqCfg ∧
          sh₂''.fifos = sh₂.fifos ∧ sh₂''.gpio = sh₂.gpio ∧
          sh₂''.eventBits = sh₂.eventBits ∧ sh₂''.fifoEvents = sh₂.fifoEvents ∧
          sh₂''.extMem = sh₂.extMem ∧ sh₂''.filter = sh₂.filter ∧ sh₂''.irqCfg = sh₂.irqCfg
        | _, _ => False := fun w strb => by
      dsimp only
      have him' : (bioWriteMasked cid sh₁ addr w strb).imems.get cid =
          (bioWriteMasked cid sh₂ addr w strb).imems.get cid := by
        simp [bioWriteMasked_localRam hloc.1, Vec4.get_set_same, him]
      have hRec := ih dmem him' hloc.2
      cases he1 : evalBioEffects cid (bioWriteMasked cid sh₁ addr w strb) (ret dmem) with
      | none =>
        cases he2 : evalBioEffects cid (bioWriteMasked cid sh₂ addr w strb) (ret dmem) with
        | none => trivial
        | some _ => simp only [he1, he2] at hRec
      | some p1 =>
        cases he2 : evalBioEffects cid (bioWriteMasked cid sh₂ addr w strb) (ret dmem) with
        | none => simp only [he1, he2] at hRec
        | some p2 =>
          simp only [he1, he2] at hRec
          rcases hRec with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11,
            r12, r13, r14, r15, r16, r17, r18⟩
          simp only [bioWriteMasked_localRam hloc.1] at r3 r4 r5 r6 r7 r8 r9 r10 r11
          simp only [bioWriteMasked_localRam hloc.1] at r12 r13 r14 r15 r16 r17 r18
          exact ⟨r1, r2,
            fun c hc => (r3 c hc).trans (Vec4.get_set_of_ne _ hc.symm _),
            fun c hc => (r4 c hc).trans (Vec4.get_set_of_ne _ hc.symm _),
            r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18⟩
    by_cases h1 : (bs.length == 1) = true
    · simp only [h1, ↓reduceIte]
      exact hStep _ _
    · by_cases h2 : (bs.length == 2) = true
      · simp only [h1, h2, ↓reduceIte]
        exact hStep _ _
      · simp only [h1, h2]
        exact hStep _ _
  | gp_unaligned _ _ | unimplemented _ | divide_error | unaligned_sp _
  | nonmem_rmw _ _ _ _ _ _ | undefined _ =>
    trivial

private theorem effectsLocalRam_require
    (acc : Std.Rco (Kraken.AddressBound 32) → (Unit → Kraken.RISCV.Effects 32) →
      Kraken.RISCV.Effects 32)
    (hacc : ∀ r k, EffectsLocalRam (acc r k) = EffectsLocalRam (k ()))
    (a b : BitVec 32) (k : Unit → Kraken.RISCV.Effects 32) (hk : EffectsLocalRam (k ())) :
    EffectsLocalRam (Kraken.require_access acc a b k) := by
  unfold Kraken.require_access
  dsimp only
  split <;> simp [hacc, hk]

private theorem effectsLocalRam_load {s : Kraken.RISCV.MachineData 32} {a : BitVec 32}
    {mw : Kraken.RISCV.MemWidth}
    {ret : mw.type → Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32}
    (ha : isLocalRamAddr a = true)
    (hret : ∀ v d, EffectsLocalRam (ret v d)) :
    EffectsLocalRam (s.load a mw ret) := by
  unfold Kraken.RISCV.MachineData.load
  cases Kraken.RISCV.isAligned mw a with
  | false => trivial
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine effectsLocalRam_require .require_read_access (fun _ _ => rfl) _ _ _ ?_
    cases _root_.Mem.loadInt s.dmem a mw.bytes with
    | none => exact ⟨ha, fun v => hret _ _⟩
    | some _ => exact hret _ _

private theorem effectsLocalRam_store {s : Kraken.RISCV.MachineData 32} {a : BitVec 32}
    {mw : Kraken.RISCV.MemWidth} {v : mw.type}
    {ret : Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32}
    (ha : isLocalRamAddr a = true)
    (hret : ∀ d, EffectsLocalRam (ret d)) :
    EffectsLocalRam (s.store a v ret) := by
  unfold Kraken.RISCV.MachineData.store
  cases Kraken.RISCV.isAligned mw a with
  | false => trivial
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine effectsLocalRam_require .require_write_access (fun _ _ => rfl) _ _ _ ?_
    cases _root_.Mem.loadInt s.dmem a mw.bytes with
    | none => exact ⟨ha, hret _⟩
    | some _ => exact hret _

private theorem bioDecode_isSupported {lo16 : BitVec 16} {full32 : BitVec 32} {d : DecodedBioInstr}
    (h : bioDecode lo16 full32 = some d) : isBioSupportedOp d.instr.op = true := by
  unfold bioDecode at h
  split at h
  · cases hd : Kraken.RISCV.decode32 .RV32 full32 <;> simp [hd] at h
    rcases h with ⟨hsup, rfl⟩
    exact hsup
  · cases hd : Kraken.RISCV.decode16 .RV32 lo16 <;> simp [hd] at h
    rcases h with ⟨hsup, rfl⟩
    exact hsup

private theorem execBioDatapath_012_frame_congr {cid : CoreId} {sh₁ sh₂ : BioSharedState}
    (him : sh₁.imems.get cid = sh₂.imems.get cid)
    (er : Kraken.RISCV.RegFile 32) (pc32 : BitVec 32) (d : DecodedBioInstr)
    (hsup : isBioSupportedOp d.instr.op = true)
    (hloc : letI : Kraken.Labels := ⟨fun _ => none⟩
      let nextPc32 : BitVec 32 := (pc32 + BitVec.ofNat 32 d.size) &&& ~~~1#32
      let p : Std.Rco Int64 :=
        ⟨Int64.ofBitVec (pc32.zeroExtend 64), Int64.ofBitVec (nextPc32.zeroExtend 64)⟩
      ∀ a, (match d.instr.op with
        | .LB _ src | .LH _ src | .LW _ src | .LBU _ src | .LHU _ src => some (src.eval er p)
        | .SB _ dst | .SH _ dst | .SW _ dst => some (dst.eval er p)
        | _ => none) = some a → isLocalRamAddr a = true) :
    match execBioDatapath cid sh₁ er pc32 d, execBioDatapath cid sh₂ er pc32 d with
    | none, none => True
    | some (npc₁, wb₁, sh₁'), some (npc₂, wb₂, sh₂') =>
      npc₁ = npc₂ ∧ wb₁ = wb₂ ∧ sh₁'.imems.get cid = sh₂'.imems.get cid ∧
      (∀ c : CoreId, c ≠ cid → sh₁'.imems.get c = sh₁.imems.get c) ∧
      (∀ c : CoreId, c ≠ cid → sh₂'.imems.get c = sh₂.imems.get c) ∧
      sh₁'.fifos = sh₁.fifos ∧ sh₁'.gpio = sh₁.gpio ∧
      sh₁'.eventBits = sh₁.eventBits ∧ sh₁'.fifoEvents = sh₁.fifoEvents ∧
      sh₁'.extMem = sh₁.extMem ∧ sh₁'.filter = sh₁.filter ∧ sh₁'.irqCfg = sh₁.irqCfg ∧
      sh₂'.fifos = sh₂.fifos ∧ sh₂'.gpio = sh₂.gpio ∧
      sh₂'.eventBits = sh₂.eventBits ∧ sh₂'.fifoEvents = sh₂.fifoEvents ∧
      sh₂'.extMem = sh₂.extMem ∧ sh₂'.filter = sh₂.filter ∧ sh₂'.irqCfg = sh₂.irqCfg
    | _, _ => False := by
  unfold execBioDatapath execBioDatapathOp
  dsimp only
  letI : Kraken.Labels := ⟨fun _ => none⟩
  generalize heff : Kraken.RISCV.Operation.interp Kraken.RISCV.Config.rv32imc
    d.instr.op _ _ _ _ = eff
  have hEffLoc : EffectsLocalRam eff := by
    rw [← heff]
    cases hop : d.instr.op with
    | LUI _ _ | AUIPC _ _ | JAL _ _ | JALR _ _ _
    | ADDI _ _ _ | SLTI _ _ _ | SLTIU _ _ _ | XORI _ _ _ | ORI _ _ _ | ANDI _ _ _
    | ADD _ _ _ | SUB _ _ _ | SLL _ _ _ | SLT _ _ _ | SLTU _ _ _
    | XOR _ _ _ | SRL _ _ _ | SRA _ _ _ | OR _ _ _ | AND _ _ _
    | MUL _ _ _ | MULH _ _ _ | MULHSU _ _ _ | MULHU _ _ _ | FENCE _ _ =>
      dsimp only [Kraken.RISCV.Operation.interp, Kraken.RISCV.MachineData.setReg, EffectsLocalRam]
    | BEQ _ _ _ | BNE _ _ _ | BLT _ _ _ | BGE _ _ _ | BLTU _ _ _ | BGEU _ _ _ =>
      dsimp only [Kraken.RISCV.Operation.interp]
      split <;> simp [EffectsLocalRam]
    | SLLI _ _ _ | SRLI _ _ _ | SRAI _ _ _ =>
      dsimp only [Kraken.RISCV.Operation.interp]
      split <;> simp [Kraken.RISCV.MachineData.setReg, EffectsLocalRam]
    | LB _ _ | LBU _ _ | LH _ _ | LHU _ _ | LW _ _ =>
      dsimp only [Kraken.RISCV.Operation.interp]
      exact effectsLocalRam_load (hloc _ (by simp only [hop])) fun _ _ => trivial
    | SB _ _ | SH _ _ | SW _ _ =>
      dsimp only [Kraken.RISCV.Operation.interp]
      exact effectsLocalRam_store (hloc _ (by simp only [hop])) fun _ => trivial
    | _ => simp [isBioSupportedOp, hop] at hsup
  have hE := evalBioEffects_localRam_frame_congr him eff hEffLoc
  cases he1 : evalBioEffects cid sh₁ eff with
  | none =>
    cases he2 : evalBioEffects cid sh₂ eff with
    | some _ => simp only [he1, he2] at hE
    | none =>
      unfold execMisalignedFallback
      dsimp only
      cases hop : d.instr.op with
      | LH _ src | LHU _ src | LW _ src =>
        have ha := hloc _ (by
          simp only [hop]
          rfl)
        simp only [bioReadHalf, bioReadWord32_localRam ha, him]
        simp
      | SH rs2 dst =>
        have ha := hloc _ (by
          simp only [hop]
          rfl)
        simp only [bioWriteHalf, bioWriteMasked_localRam ha]
        exact ⟨trivial, trivial, by simp [Vec4.get_set_same, him],
          fun c hc => Vec4.get_set_of_ne _ hc.symm _, fun c hc => Vec4.get_set_of_ne _ hc.symm _,
          trivial, trivial, trivial, trivial, trivial, trivial, trivial,
          trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
      | SW rs2 dst =>
        have ha := hloc _ (by
          simp only [hop]
          rfl)
        simp only [bioWriteWord32, bioWriteMasked_localRam ha]
        exact ⟨trivial, trivial, by simp [Vec4.get_set_same, him],
          fun c hc => Vec4.get_set_of_ne _ hc.symm _, fun c hc => Vec4.get_set_of_ne _ hc.symm _,
          trivial, trivial, trivial, trivial, trivial, trivial, trivial,
          trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
      | _ => trivial
  | some p1 =>
    cases he2 : evalBioEffects cid sh₂ eff with
    | none => simp only [he1, he2] at hE
    | some p2 =>
      simp only [he1, he2] at hE
      rcases hE with ⟨h1, hrest⟩
      exact ⟨by rw [h1], by rw [h1], hrest⟩

private theorem popMaskedFifos_get (sh : BioSharedState) (m : BitVec 4) (f : FifoId) :
    (popMaskedFifos sh m).fifos.get f =
      if m.getLsbD f.val then (sh.fifos.get f).pop.2 else sh.fifos.get f := by
  rcases sh with ⟨⟨f0, f1, f2, f3⟩, _, _, _, _, _, _, _⟩
  rcases f with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    unfold popMaskedFifos
    dsimp only
    split <;> split <;> split <;> split <;> rfl

private theorem popMaskedFifos_012 {sh₁ sh₂ : BioSharedState} {m : BitVec 4}
    (hf : ∀ f : FifoId, f ≠ 3 → sh₁.fifos.get f = sh₂.fifos.get f)
    (hm3 : m.getLsbD 3 = false) :
    (∀ f : FifoId, f ≠ 3 →
      (popMaskedFifos sh₁ m).fifos.get f = (popMaskedFifos sh₂ m).fifos.get f) ∧
    (popMaskedFifos sh₁ m).fifos.get 3 = sh₁.fifos.get 3 ∧
    (popMaskedFifos sh₂ m).fifos.get 3 = sh₂.fifos.get 3 :=
  ⟨fun f hf3 => by simp [popMaskedFifos_get, hf f hf3],
   by
     rw [popMaskedFifos_get, show (3 : FifoId).val = 3 from rfl, hm3]
     rfl,
   by
     rw [popMaskedFifos_get, show (3 : FifoId).val = 3 from rfl, hm3]
     rfl⟩

private theorem popMaskedFifos_3 {sh₁ sh₂ : BioSharedState} {m : BitVec 4}
    (hf3 : sh₁.fifos.get 3 = sh₂.fifos.get 3) (hm012 : (m &&& 0b0111#4) = 0#4) :
    (popMaskedFifos sh₁ m).fifos.get 3 = (popMaskedFifos sh₂ m).fifos.get 3 ∧
    (∀ f : FifoId, f ≠ 3 → (popMaskedFifos sh₁ m).fifos.get f = sh₁.fifos.get f) ∧
    (∀ f : FifoId, f ≠ 3 → (popMaskedFifos sh₂ m).fifos.get f = sh₂.fifos.get f) := by
  have hmb : ∀ k : Nat, k < 3 → m.getLsbD k = false := fun k hk => by
    have hg := congrArg (fun x => x.getLsbD k) hm012
    have h7 : (0b0111#4 : BitVec 4).getLsbD k = true := by
      match k, hk with | 0, _ | 1, _ | 2, _ => rfl
    simpa [h7] using hg
  have hlt : ∀ f : FifoId, f ≠ 3 → f.val < 3 := fun f hf => by
    have h1 := f.isLt
    have h2 : f.val ≠ 3 := Fin.val_ne_of_ne hf
    omega
  refine ⟨by rw [popMaskedFifos_get, popMaskedFifos_get, hf3],
    fun f hf => by
      rw [popMaskedFifos_get, hmb f.val (hlt f hf)]
      rfl,
    fun f hf => by
      rw [popMaskedFifos_get, hmb f.val (hlt f hf)]
      rfl⟩

private theorem firstEmptyFifo_eq_012 {sh₁ sh₂ : BioSharedState} {m : BitVec 4}
    (hf : ∀ f : FifoId, f ≠ 3 → sh₁.fifos.get f = sh₂.fifos.get f) (hm3 : m.getLsbD 3 = false) :
    firstEmptyFifo sh₁ m = firstEmptyFifo sh₂ m := by
  have hm3' : m[3] = false := by simpa [BitVec.getLsbD_eq_getElem] using hm3
  simp [firstEmptyFifo, hf 0 (by decide), hf 1 (by decide), hf 2 (by decide), hm3']

private theorem firstEmptyFifo_eq_3 {sh₁ sh₂ : BioSharedState} {m : BitVec 4}
    (hf3 : sh₁.fifos.get 3 = sh₂.fifos.get 3) (hm012 : (m &&& 0b0111#4) = 0#4) :
    firstEmptyFifo sh₁ m = firstEmptyFifo sh₂ m := by
  have hmb : ∀ k (hk : k < 4), k < 3 → m[k] = false := fun k hk h3 => by
    have hg := congrArg (fun x => x.getLsbD k) hm012
    have h7 : (0b0111#4 : BitVec 4).getLsbD k = true := by
      match k, h3 with | 0, _ | 1, _ | 2, _ => rfl
    have hgb : m.getLsbD k = false := by simpa [h7] using hg
    simpa [BitVec.getLsbD_eq_getElem, hk] using hgb
  simp [firstEmptyFifo, hf3, hmb 0 (by decide) (by decide),
    hmb 1 (by decide) (by decide), hmb 2 (by decide) (by decide)]

/-- **Core `0..2` Confinement Theorem (`stepCore_012_confined`):**
For any `cid ≠ 3`, whenever `StateEq012 s₁ s₂`, `FifoEventsDisjointFrom3 s₁.shared.fifoEvents`,
and `Core012ConfinedAt cid (s₁.cores.get cid) s₁.shared`, executing `.coreStep cid clk`:
1. Produces identical core post-state, `StepStatus`, and `bioCoreObs` on `s₁` and `s₂`,
2. Preserves `StateEq012` between the two post-states,
3. Leaves Cluster `3` (`StateEq3`), `quantumEpoch`, `gpio`, and `irqCfg` untouched on `s₁`! -/
theorem stepCore_012_confined {cid : CoreId} (hc3 : cid ≠ 3) {s₁ s₂ : BioSystem}
    (clk : BitVec 30) (h012 : StateEq012 s₁ s₂)
    (hdisj : FifoEventsDisjointFrom3 s₁.shared.fifoEvents)
    (hconf : Core012ConfinedAt cid (s₁.cores.get cid) s₁.shared) :
    let r₁ := stepSystem s₁ (.coreStep cid clk)
    let r₂ := stepSystem s₂ (.coreStep cid clk)
    r₁.2 = r₂.2 ∧
    bioCoreObs cid s₁ clk = bioCoreObs cid s₂ clk ∧
    StateEq012 r₁.1 r₂.1 ∧
    StateEq3 s₁ r₁.1 ∧
    r₁.1.quantumEpoch = s₁.quantumEpoch ∧
    r₁.1.shared.gpio = s₁.shared.gpio ∧
    r₁.1.shared.irqCfg = s₁.shared.irqCfg := by
  have henEq : s₁.coreEnabled.get cid = s₂.coreEnabled.get cid := h012.2.1 cid hc3
  have hcEq : s₁.cores.get cid = s₂.cores.get cid := h012.1 cid hc3
  have himEq : s₁.shared.imems.get cid = s₂.shared.imems.get cid := h012.2.2.1 cid hc3
  have hAggEq : s₁.shared.aggregatedEvents = s₂.shared.aggregatedEvents :=
    aggregatedEvents_eq_of_eq012 h012 hdisj
  cases hen : s₁.coreEnabled.get cid with
  | false =>
    have hen2 : s₂.coreEnabled.get cid = false := henEq.symm.trans hen
    simp [stepSystem, bioCoreObs, hen, hen2, hcEq, h012, StateEq3.refl]
  | true =>
    have hen2 : s₂.coreEnabled.get cid = true := henEq.symm.trans hen
    simp only [stepSystem, bioCoreObs, hen, hen2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    let env : BioCoreEnv := { quantum := false, clkCount := clk }
    let c := s₁.cores.get cid
    have hCore :
        let res₁ := stepCore cid c s₁.shared env
        let res₂ := stepCore cid c s₂.shared env
        res₁.1 = res₂.1 ∧ res₁.2.2 = res₂.2.2 ∧
        bioStepMemAddr? cid c s₁.shared env = bioStepMemAddr? cid c s₂.shared env ∧
        (∀ f : FifoId, f ≠ 3 → res₁.2.1.fifos.get f = res₂.2.1.fifos.get f) ∧
        res₁.2.1.fifos.get 3 = s₁.shared.fifos.get 3 ∧
        (∀ o : CoreId, o ≠ 3 → res₁.2.1.imems.get o = res₂.2.1.imems.get o) ∧
        res₁.2.1.imems.get 3 = s₁.shared.imems.get 3 ∧
        res₁.2.1.eventBits = res₂.2.1.eventBits ∧
        res₁.2.1.fifoEvents = res₂.2.1.fifoEvents ∧
        res₁.2.1.extMem = s₁.shared.extMem ∧ res₁.2.1.filter = s₁.shared.filter ∧
        res₁.2.1.gpio = s₁.shared.gpio ∧ res₁.2.1.irqCfg = s₁.shared.irqCfg := by
      have hDw : ∀ (c0 : BioCoreState) (shA shB : BioSharedState) (rd : Kraken.RISCV.Reg)
          (w : BitVec 32), rd ≠ .x19 →
          (rd ≠ .x21 ∧ rd ≠ .x22 ∧ rd ≠ .x23 ∧ rd ≠ .x24 ∧ rd ≠ .x25) →
          (∀ f : FifoId, f ≠ 3 → shA.fifos.get f = shB.fifos.get f) →
          shA.fifos.get 3 = s₁.shared.fifos.get 3 →
          (∀ o : CoreId, o ≠ 3 → shA.imems.get o = shB.imems.get o) →
          shA.imems.get 3 = s₁.shared.imems.get 3 →
          shA.eventBits = shB.eventBits → shA.fifoEvents = shB.fifoEvents →
          shA.extMem = s₁.shared.extMem → shA.filter = s₁.shared.filter →
          shA.gpio = s₁.shared.gpio → shA.irqCfg = s₁.shared.irqCfg →
          let (cA, shA') := applyDeviceWrite c0 shA rd w
          let (cB, shB') := applyDeviceWrite c0 shB rd w
          cA = cB ∧
          (∀ f : FifoId, f ≠ 3 → shA'.fifos.get f = shB'.fifos.get f) ∧
          shA'.fifos.get 3 = s₁.shared.fifos.get 3 ∧
          (∀ o : CoreId, o ≠ 3 → shA'.imems.get o = shB'.imems.get o) ∧
          shA'.imems.get 3 = s₁.shared.imems.get 3 ∧
          shA'.eventBits = shB'.eventBits ∧ shA'.fifoEvents = shB'.fifoEvents ∧
          shA'.extMem = s₁.shared.extMem ∧ shA'.filter = s₁.shared.filter ∧
          shA'.gpio = s₁.shared.gpio ∧ shA'.irqCfg = s₁.shared.irqCfg :=
        fun c0 shA shB rd w h19 hng hf hf3 him him3 heb hfe hext hflt hgp hirq => by
          have hPush : ∀ (k : FifoId) (hk3 : k ≠ 3),
              (∀ f : FifoId, f ≠ 3 →
                (shA.fifos.set k ((shA.fifos.get k).push w)).get f =
                (shB.fifos.set k ((shB.fifos.get k).push w)).get f) ∧
              (shA.fifos.set k ((shA.fifos.get k).push w)).get 3 = s₁.shared.fifos.get 3 :=
            fun k hk3 => ⟨fun f hf3' => by
              by_cases hfk : f = k
              · subst hfk
                simp [Vec4.get_set_same, hf f hf3']
              · simp [Vec4.get_set_of_ne _ (Ne.symm hfk), hf f hf3'],
              by
                rw [Vec4.get_set_of_ne _ hk3]
                exact hf3⟩
          cases rd with
          | x16 =>
            obtain ⟨hfp, hfp3⟩ := hPush 0 (by decide)
            exact ⟨rfl, hfp, hfp3, him, him3, heb, hfe, hext, hflt, hgp, hirq⟩
          | x17 =>
            obtain ⟨hfp, hfp3⟩ := hPush 1 (by decide)
            exact ⟨rfl, hfp, hfp3, him, him3, heb, hfe, hext, hflt, hgp, hirq⟩
          | x18 =>
            obtain ⟨hfp, hfp3⟩ := hPush 2 (by decide)
            exact ⟨rfl, hfp, hfp3, him, him3, heb, hfe, hext, hflt, hgp, hirq⟩
          | x19 => exact absurd rfl h19
          | x21 | x22 | x23 | x24 | x25 => simp at hng
          | x28 | x29 =>
            exact ⟨rfl, hf, hf3, him, him3, by simp [heb], hfe, hext, hflt,
              hgp, hirq⟩
          | _ => exact ⟨rfl, hf, hf3, him, him3, heb, hfe, hext, hflt, hgp, hirq⟩
      have hCw : ∀ (shA shB : BioSharedState) (rd : Kraken.RISCV.Reg),
          rd ≠ .x19 → (∀ f : FifoId, f ≠ 3 → shA.fifos.get f = shB.fifos.get f) →
          checkWriteBlock shA env rd = checkWriteBlock shB env rd := fun shA shB rd h19 hf => by
        cases rd with
        | x16 => simp [checkWriteBlock, hf 0 (by decide)]
        | x17 => simp [checkWriteBlock, hf 1 (by decide)]
        | x18 => simp [checkWriteBlock, hf 2 (by decide)]
        | x19 => exact absurd rfl h19
        | _ => rfl
      unfold stepCore bioStepMemAddr?
      change Core012ConfinedAt cid c s₁.shared at hconf
      unfold Core012ConfinedAt at hconf
      cases ht : c.trapped with
      | true =>
        exact ⟨rfl, rfl, rfl, h012.2.2.2.1, rfl, h012.2.2.1, rfl,
          h012.2.2.2.2.1, h012.2.2.2.2.2, rfl, rfl, rfl, rfl⟩
      | false =>
        simp only [ht, Bool.false_eq_true, ↓reduceIte] at hconf ⊢
        cases hpw : c.pendingWb with
        | some wb =>
          simp only [hpw] at hconf ⊢
          rw [hCw s₁.shared s₂.shared wb.rd hconf.1 h012.2.2.2.1]
          cases checkWriteBlock s₂.shared env wb.rd with
          | some _ =>
            exact ⟨rfl, rfl, trivial, h012.2.2.2.1, rfl, h012.2.2.1, rfl,
              h012.2.2.2.2.1, h012.2.2.2.2.2, rfl, rfl, rfl, rfl⟩
          | none =>
            obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩ :=
              hDw c s₁.shared s₂.shared wb.rd wb.wdata hconf.1 hconf.2
                h012.2.2.2.1 rfl h012.2.2.1 rfl h012.2.2.2.2.1 h012.2.2.2.2.2 rfl rfl rfl rfl
            exact ⟨congrArg (fun x : BioCoreState =>
              ({ x with pc := wb.nextPc, pendingWb := none } : BioCoreState)) r1,
              rfl, trivial, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩
        | none =>
          simp only [hpw] at hconf ⊢
          rcases hconf with ⟨hl1, hl2, hconfD⟩
          have hFetch1 : bioFetchHalf cid s₁.shared (c.pc &&& ~~~1#32) =
              bioFetchHalf cid s₂.shared (c.pc &&& ~~~1#32) := by
            simp only [bioFetchHalf, bioReadHalf, bioReadWord32_localRam hl1, himEq]
          have hFetch2 : bioFetchWord32 cid s₁.shared (c.pc &&& ~~~1#32) =
              bioFetchWord32 cid s₂.shared (c.pc &&& ~~~1#32) := by
            simp only [bioFetchWord32, bioReadHalf, bioReadWord32_localRam hl1,
              bioReadWord32_localRam hl2, himEq]
          rw [← hFetch1, ← hFetch2]
          cases hdec : bioDecode (bioFetchHalf cid s₁.shared (c.pc &&& ~~~1#32))
              (bioFetchWord32 cid s₁.shared (c.pc &&& ~~~1#32)) with
          | none =>
            exact ⟨rfl, rfl, rfl, h012.2.2.2.1, rfl, h012.2.2.1, rfl,
              h012.2.2.2.2.1, h012.2.2.2.2.2, rfl, rfl, rfl, rfl⟩
          | some d =>
            dsimp only
            simp only [hdec] at hconfD
            rcases hconfD with ⟨hm3, hr1_19, hr2_19, hr1_21, hr2_21, hrdOk, hloc⟩
            have hRb : checkReadBlock c s₁.shared env d = checkReadBlock c s₂.shared env d := by
              unfold checkReadBlock
              rw [firstEmptyFifo_eq_012 h012.2.2.2.1 hm3, hAggEq]
            rw [hRb]
            cases hrb2 : checkReadBlock c s₂.shared env d with
            | some _ =>
              exact ⟨rfl, rfl, rfl, h012.2.2.2.1, rfl, h012.2.2.1, rfl,
                h012.2.2.2.2.1, h012.2.2.2.2.2, rfl, rfl, rfl, rfl⟩
            | none =>
              dsimp only
              have hRdReg : ∀ r : Kraken.RISCV.Reg, r ≠ .x19 → r ≠ .x21 →
                  readBioReg cid c s₁.shared env r = readBioReg cid c s₂.shared env r :=
                fun r h19 h21 => by
                  cases r with
                  | x16 => simp [readBioReg, h012.2.2.2.1 0 (by decide)]
                  | x17 => simp [readBioReg, h012.2.2.2.1 1 (by decide)]
                  | x18 => simp [readBioReg, h012.2.2.2.1 2 (by decide)]
                  | x19 => exact absurd rfl h19
                  | x21 => exact absurd rfl h21
                  | x30 => exact hAggEq
                  | _ => rfl
              have hEvalEq : buildKrakenEvalRegs cid c s₁.shared env d =
                  buildKrakenEvalRegs cid c s₂.shared env d := by
                simp [buildKrakenEvalRegs, hRdReg d.raddr1 hr1_19 hr1_21,
                  hRdReg d.raddr2 hr2_19 hr2_21]
              rw [hEvalEq]
              obtain ⟨hPop012, hPop3_1, _⟩ := popMaskedFifos_012 h012.2.2.2.1 hm3
              have hDp := execBioDatapath_012_frame_congr (cid := cid)
                (sh₁ := popMaskedFifos s₁.shared (bioFifoRdMask d))
                (sh₂ := popMaskedFifos s₂.shared (bioFifoRdMask d))
                himEq (buildKrakenEvalRegs cid c s₂.shared env d) (c.pc &&& ~~~1#32) d
                (bioDecode_isSupported hdec)
                (fun a ha => by
                  apply hloc clk a
                  change bioStepMemAddr? cid c s₁.shared env = some a
                  simp only [bioStepMemAddr?, ht, Bool.false_eq_true, ↓reduceIte, hpw, hdec,
                    hRb, hrb2, hEvalEq]
                  exact ha)
              cases hdp1 : execBioDatapath cid (popMaskedFifos s₁.shared (bioFifoRdMask d))
                  (buildKrakenEvalRegs cid c s₂.shared env d) (c.pc &&& ~~~1#32) d with
              | none =>
                cases hdp2 : execBioDatapath cid (popMaskedFifos s₂.shared (bioFifoRdMask d))
                    (buildKrakenEvalRegs cid c s₂.shared env d) (c.pc &&& ~~~1#32) d with
                | none =>
                  exact ⟨rfl, rfl, rfl, h012.2.2.2.1, rfl, h012.2.2.1, rfl,
                    h012.2.2.2.2.1, h012.2.2.2.2.2, rfl, rfl, rfl, rfl⟩
                | some _ =>
                  simp only [hdp1, hdp2] at hDp
              | some res1 =>
                cases hdp2 : execBioDatapath cid (popMaskedFifos s₂.shared (bioFifoRdMask d))
                    (buildKrakenEvalRegs cid c s₂.shared env d) (c.pc &&& ~~~1#32) d with
                | none =>
                  simp only [hdp1, hdp2] at hDp
                | some res2 =>
                  dsimp only
                  simp only [hdp1, hdp2] at hDp
                  rcases res1 with ⟨npc1, wb1, shM1⟩
                  rcases res2 with ⟨npc2, wb2, shM2⟩
                  rcases hDp with ⟨rfl, rfl, hImS, hImO1, hImO2, hF1, hG1, hE1, hFE1, hEx1, hFl1,
                    hIq1, hF2, hG2, hE2, hFE2, hEx2, hFl2, hIq2⟩
                  have hF012M : ∀ f : FifoId, f ≠ 3 → shM1.fifos.get f = shM2.fifos.get f :=
                    fun f hf => by
                      rw [hF1, hF2]
                      exact hPop012 f hf
                  have hF3M : shM1.fifos.get 3 = s₁.shared.fifos.get 3 := by
                    rw [hF1]
                    exact hPop3_1
                  have hIm012M : ∀ o : CoreId, o ≠ 3 → shM1.imems.get o = shM2.imems.get o :=
                    fun o ho => by
                      by_cases hoc : o = cid
                      · subst hoc
                        exact hImS
                      · rw [hImO1 o hoc, hImO2 o hoc]
                        exact h012.2.2.1 o ho
                  have hIm3M : shM1.imems.get 3 = s₁.shared.imems.get 3 := hImO1 3 hc3.symm
                  have hEbM : shM1.eventBits = shM2.eventBits := by
                    rw [hE1, hE2]
                    exact h012.2.2.2.2.1
                  have hFeM : shM1.fifoEvents = shM2.fifoEvents := by
                    rw [hFE1, hFE2]
                    exact h012.2.2.2.2.2
                  cases hrd : d.rd with
                  | none =>
                    exact ⟨rfl, rfl, rfl, hF012M, hF3M, hIm012M, hIm3M, hEbM, hFeM,
                      hEx1, hFl1, hG1, hIq1⟩
                  | some rd =>
                    cases wb1 with
                    | none =>
                      exact ⟨rfl, rfl, rfl, hF012M, hF3M, hIm012M, hIm3M, hEbM, hFeM,
                        hEx1, hFl1, hG1, hIq1⟩
                    | some wdata =>
                      dsimp only
                      obtain ⟨h19, hng⟩ := hrdOk rd hrd
                      rw [hCw shM1 shM2 rd h19 hF012M]
                      cases checkWriteBlock shM2 env rd with
                      | none =>
                        obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩ :=
                          hDw c shM1 shM2 rd wdata h19 hng hF012M hF3M hIm012M hIm3M hEbM hFeM
                            hEx1 hFl1 hG1 hIq1
                        exact ⟨congrArg (fun x : BioCoreState =>
                          ({ x with pc := npc1 } : BioCoreState)) r1,
                          rfl, rfl, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩
                      | some _ =>
                        cases hasSideEffectOrVolatileRead d with
                        | false =>
                          exact ⟨rfl, rfl, rfl, h012.2.2.2.1, rfl, h012.2.2.1, rfl,
                            h012.2.2.2.2.1, h012.2.2.2.2.2, rfl, rfl, rfl, rfl⟩
                        | true =>
                          exact ⟨rfl, rfl, rfl, hF012M, hF3M, hIm012M, hIm3M, hEbM, hFeM,
                            hEx1, hFl1, hG1, hIq1⟩
    rw [← hcEq]
    rcases hst1 : stepCore cid c s₁.shared env with ⟨c1', sh1', st1⟩
    rcases hst2 : stepCore cid c s₂.shared env with ⟨c2', sh2', st2⟩
    simp only [hst1, hst2] at hCore
    rcases hCore with ⟨rfl, rfl, hMem, hF012, hF3, hIm012, hIm3, hEb, hFe, hEx, hFl, hGp, hIq⟩
    refine ⟨rfl, congrArg (BioObsEvent.mk c.pc · st1) hMem,
      ⟨fun o ho => ?_, h012.2.1, hIm012, hF012, hEb, hFe⟩,
      ⟨(Vec4.get_set_of_ne _ hc3 _).symm, rfl, hIm3.symm, hF3.symm, hEx.symm, hFl.symm⟩,
      trivial, hGp, hIq⟩
    by_cases hoc : o = cid
    · subst hoc
      simp [Vec4.get_set_same]
    · simp [Vec4.get_set_of_ne _ (Ne.symm hoc), h012.1 o ho]

/-- **Core `3` Confinement Theorem (`stepCore_3_confined`):**
Whenever `StateEq3 s₁ s₂` and `Core3ConfinedAt (s₁.cores.get 3) s₁.shared`, executing
`.coreStep 3 clk`:
1. Produces identical core post-state, `StepStatus`, and `bioCoreObs` on `s₁` and `s₂`,
2. Preserves `StateEq3` between the two post-states,
3. Leaves Cluster `012` (`StateEq012`), `quantumEpoch`, `gpio`, and `irqCfg` untouched on `s₁`! -/
theorem stepCore_3_confined {s₁ s₂ : BioSystem} (clk : BitVec 30) (h3 : StateEq3 s₁ s₂)
    (hconf : Core3ConfinedAt (s₁.cores.get 3) s₁.shared) :
    let r₁ := stepSystem s₁ (.coreStep 3 clk)
    let r₂ := stepSystem s₂ (.coreStep 3 clk)
    r₁.2 = r₂.2 ∧
    bioCoreObs 3 s₁ clk = bioCoreObs 3 s₂ clk ∧
    StateEq3 r₁.1 r₂.1 ∧
    StateEq012 s₁ r₁.1 ∧
    r₁.1.quantumEpoch = s₁.quantumEpoch ∧
    r₁.1.shared.gpio = s₁.shared.gpio ∧
    r₁.1.shared.irqCfg = s₁.shared.irqCfg := by
  have henEq : s₁.coreEnabled.get 3 = s₂.coreEnabled.get 3 := h3.2.1
  have hcEq : s₁.cores.get 3 = s₂.cores.get 3 := h3.1
  have himEq : s₁.shared.imems.get 3 = s₂.shared.imems.get 3 := h3.2.2.1
  have hf3Eq : s₁.shared.fifos.get 3 = s₂.shared.fifos.get 3 := h3.2.2.2.1
  have hextEq : s₁.shared.extMem = s₂.shared.extMem := h3.2.2.2.2.1
  have hfltEq : s₁.shared.filter = s₂.shared.filter := h3.2.2.2.2.2
  cases hen : s₁.coreEnabled.get 3 with
  | false =>
    have hen2 : s₂.coreEnabled.get 3 = false := henEq.symm.trans hen
    simp [stepSystem, bioCoreObs, hen, hen2, hcEq, h3, StateEq012.refl]
  | true =>
    have hen2 : s₂.coreEnabled.get 3 = true := henEq.symm.trans hen
    simp only [stepSystem, bioCoreObs, hen, hen2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    let env : BioCoreEnv := { quantum := false, clkCount := clk }
    let c := s₁.cores.get 3
    have hCore :
        let res₁ := stepCore 3 c s₁.shared env
        let res₂ := stepCore 3 c s₂.shared env
        res₁.1 = res₂.1 ∧ res₁.2.2 = res₂.2.2 ∧
        bioStepMemAddr? 3 c s₁.shared env = bioStepMemAddr? 3 c s₂.shared env ∧
        res₁.2.1.fifos.get 3 = res₂.2.1.fifos.get 3 ∧
        (∀ f : FifoId, f ≠ 3 → res₁.2.1.fifos.get f = s₁.shared.fifos.get f) ∧
        res₁.2.1.imems.get 3 = res₂.2.1.imems.get 3 ∧
        (∀ o : CoreId, o ≠ 3 → res₁.2.1.imems.get o = s₁.shared.imems.get o) ∧
        res₁.2.1.extMem = res₂.2.1.extMem ∧ res₁.2.1.filter = res₂.2.1.filter ∧
        res₁.2.1.eventBits = s₁.shared.eventBits ∧ res₁.2.1.fifoEvents = s₁.shared.fifoEvents ∧
        res₁.2.1.gpio = s₁.shared.gpio ∧ res₁.2.1.irqCfg = s₁.shared.irqCfg := by
      have hDw : ∀ (c0 : BioCoreState) (shA shB : BioSharedState) (rd : Kraken.RISCV.Reg)
          (w : BitVec 32),
          (rd ≠ .x16 ∧ rd ≠ .x17 ∧ rd ≠ .x18 ∧
           rd ≠ .x21 ∧ rd ≠ .x22 ∧ rd ≠ .x23 ∧ rd ≠ .x24 ∧ rd ≠ .x25 ∧
           rd ≠ .x28 ∧ rd ≠ .x29) →
          shA.fifos.get 3 = shB.fifos.get 3 →
          (∀ f : FifoId, f ≠ 3 → shA.fifos.get f = s₁.shared.fifos.get f) →
          shA.imems.get 3 = shB.imems.get 3 →
          (∀ o : CoreId, o ≠ 3 → shA.imems.get o = s₁.shared.imems.get o) →
          shA.extMem = shB.extMem → shA.filter = shB.filter →
          shA.eventBits = s₁.shared.eventBits → shA.fifoEvents = s₁.shared.fifoEvents →
          shA.gpio = s₁.shared.gpio → shA.irqCfg = s₁.shared.irqCfg →
          let (cA, shA') := applyDeviceWrite c0 shA rd w
          let (cB, shB') := applyDeviceWrite c0 shB rd w
          cA = cB ∧ shA'.fifos.get 3 = shB'.fifos.get 3 ∧
          (∀ f : FifoId, f ≠ 3 → shA'.fifos.get f = s₁.shared.fifos.get f) ∧
          shA'.imems.get 3 = shB'.imems.get 3 ∧
          (∀ o : CoreId, o ≠ 3 → shA'.imems.get o = s₁.shared.imems.get o) ∧
          shA'.extMem = shB'.extMem ∧ shA'.filter = shB'.filter ∧
          shA'.eventBits = s₁.shared.eventBits ∧ shA'.fifoEvents = s₁.shared.fifoEvents ∧
          shA'.gpio = s₁.shared.gpio ∧ shA'.irqCfg = s₁.shared.irqCfg :=
        fun c0 shA shB rd w hok hf3 hf012 him3 him012 hext hflt heb hfe hgp hirq => by
          cases rd with
          | x16 | x17 | x18 | x21 | x22 | x23 | x24 | x25 | x28 | x29 => simp at hok
          | x19 =>
            exact ⟨rfl, by simp [Vec4.get_set_same, hf3],
              fun f hf => by
                change (shA.fifos.set 3 _).get f = _
                rw [Vec4.get_set_of_ne _ hf.symm]
                exact hf012 f hf,
              him3, him012, hext, hflt, heb, hfe, hgp, hirq⟩
          | _ => exact ⟨rfl, hf3, hf012, him3, him012, hext, hflt, heb, hfe, hgp, hirq⟩
      have hCw : ∀ (shA shB : BioSharedState) (rd : Kraken.RISCV.Reg),
          (rd ≠ .x16 ∧ rd ≠ .x17 ∧ rd ≠ .x18 ∧
           rd ≠ .x21 ∧ rd ≠ .x22 ∧ rd ≠ .x23 ∧ rd ≠ .x24 ∧ rd ≠ .x25 ∧
           rd ≠ .x28 ∧ rd ≠ .x29) →
          shA.fifos.get 3 = shB.fifos.get 3 →
          checkWriteBlock shA env rd = checkWriteBlock shB env rd := fun shA shB rd hok hf3 => by
        cases rd with
        | x16 | x17 | x18 => simp at hok
        | x19 => simp [checkWriteBlock, hf3]
        | _ => rfl
      unfold stepCore bioStepMemAddr?
      change Core3ConfinedAt c s₁.shared at hconf
      unfold Core3ConfinedAt at hconf
      cases ht : c.trapped with
      | true =>
        exact ⟨rfl, rfl, rfl, hf3Eq, fun _ _ => rfl, himEq, fun _ _ => rfl,
          hextEq, hfltEq, rfl, rfl, rfl, rfl⟩
      | false =>
        simp only [ht, Bool.false_eq_true, ↓reduceIte] at hconf ⊢
        cases hpw : c.pendingWb with
        | some wb =>
          simp only [hpw] at hconf ⊢
          rw [hCw s₁.shared s₂.shared wb.rd hconf hf3Eq]
          cases checkWriteBlock s₂.shared env wb.rd with
          | some _ =>
            exact ⟨rfl, rfl, trivial, hf3Eq, fun _ _ => rfl, himEq, fun _ _ => rfl,
              hextEq, hfltEq, rfl, rfl, rfl, rfl⟩
          | none =>
            obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩ :=
              hDw c s₁.shared s₂.shared wb.rd wb.wdata hconf hf3Eq (fun _ _ => rfl)
                himEq (fun _ _ => rfl) hextEq hfltEq rfl rfl rfl rfl
            exact ⟨congrArg (fun x : BioCoreState =>
              ({ x with pc := wb.nextPc, pendingWb := none } : BioCoreState)) r1,
              rfl, trivial, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩
        | none =>
          simp only [hpw] at hconf ⊢
          have hFetch1 : bioFetchHalf 3 s₁.shared (c.pc &&& ~~~1#32) =
              bioFetchHalf 3 s₂.shared (c.pc &&& ~~~1#32) := by
            simp [bioFetchHalf, bioReadHalf, bioReadWord32_congr_3 himEq hextEq hfltEq]
          have hFetch2 : bioFetchWord32 3 s₁.shared (c.pc &&& ~~~1#32) =
              bioFetchWord32 3 s₂.shared (c.pc &&& ~~~1#32) := by
            simp [bioFetchWord32, bioReadHalf, bioReadWord32_congr_3 himEq hextEq hfltEq]
          rw [← hFetch1, ← hFetch2]
          cases hdec : bioDecode (bioFetchHalf 3 s₁.shared (c.pc &&& ~~~1#32))
              (bioFetchWord32 3 s₁.shared (c.pc &&& ~~~1#32)) with
          | none =>
            exact ⟨rfl, rfl, rfl, hf3Eq, fun _ _ => rfl, himEq, fun _ _ => rfl,
              hextEq, hfltEq, rfl, rfl, rfl, rfl⟩
          | some d =>
            dsimp only
            simp only [hdec] at hconf
            rcases hconf with ⟨hm012, hr1, hr2, hrdOk⟩
            have hne30 : ∀ r : Kraken.RISCV.Reg, r ≠ .x30 → (r == .x30) = false := fun r h => by
              cases r <;> first | exact absurd rfl h | rfl
            have hNoEvRd : bioEventRd d = false := by
              simp [bioEventRd, hne30 _ hr1.2.2.2.2, hne30 _ hr2.2.2.2.2]
            have hRb : checkReadBlock c s₁.shared env d = checkReadBlock c s₂.shared env d := by
              unfold checkReadBlock
              rw [firstEmptyFifo_eq_3 hf3Eq hm012, hNoEvRd]
              simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            rw [hRb]
            cases checkReadBlock c s₂.shared env d with
            | some _ =>
              exact ⟨rfl, rfl, rfl, hf3Eq, fun _ _ => rfl, himEq, fun _ _ => rfl,
                hextEq, hfltEq, rfl, rfl, rfl, rfl⟩
            | none =>
              dsimp only
              have hRdReg : ∀ r : Kraken.RISCV.Reg,
                  (r ≠ .x16 ∧ r ≠ .x17 ∧ r ≠ .x18 ∧ r ≠ .x21 ∧ r ≠ .x30) →
                  readBioReg 3 c s₁.shared env r = readBioReg 3 c s₂.shared env r :=
                fun r hok => by
                  cases r with
                  | x16 | x17 | x18 | x21 | x30 => simp at hok
                  | x19 => simp [readBioReg, hf3Eq]
                  | _ => rfl
              have hEvalEq : buildKrakenEvalRegs 3 c s₁.shared env d =
                  buildKrakenEvalRegs 3 c s₂.shared env d := by
                simp [buildKrakenEvalRegs, hRdReg d.raddr1 hr1, hRdReg d.raddr2 hr2]
              rw [hEvalEq]
              obtain ⟨hPop3, hPop012_1, _⟩ := popMaskedFifos_3 hf3Eq hm012
              have hDp := execBioDatapath_3_frame_congr
                (sh₁ := popMaskedFifos s₁.shared (bioFifoRdMask d))
                (sh₂ := popMaskedFifos s₂.shared (bioFifoRdMask d))
                himEq hextEq hfltEq (buildKrakenEvalRegs 3 c s₂.shared env d) (c.pc &&& ~~~1#32) d
              cases hdp1 : execBioDatapath 3 (popMaskedFifos s₁.shared (bioFifoRdMask d))
                  (buildKrakenEvalRegs 3 c s₂.shared env d) (c.pc &&& ~~~1#32) d with
              | none =>
                cases hdp2 : execBioDatapath 3 (popMaskedFifos s₂.shared (bioFifoRdMask d))
                    (buildKrakenEvalRegs 3 c s₂.shared env d) (c.pc &&& ~~~1#32) d with
                | none =>
                  exact ⟨rfl, rfl, rfl, hf3Eq, fun _ _ => rfl, himEq, fun _ _ => rfl,
                    hextEq, hfltEq, rfl, rfl, rfl, rfl⟩
                | some _ =>
                  simp only [hdp1, hdp2] at hDp
              | some res1 =>
                cases hdp2 : execBioDatapath 3 (popMaskedFifos s₂.shared (bioFifoRdMask d))
                    (buildKrakenEvalRegs 3 c s₂.shared env d) (c.pc &&& ~~~1#32) d with
                | none =>
                  simp only [hdp1, hdp2] at hDp
                | some res2 =>
                  dsimp only
                  simp only [hdp1, hdp2] at hDp
                  rcases res1 with ⟨npc1, wb1, shM1⟩
                  rcases res2 with ⟨npc2, wb2, shM2⟩
                  rcases hDp with ⟨rfl, rfl, hIm3M, hExM, hFlM, hImO1, hF1, hG1, hE1, hFE1, _, hIq1⟩
                  have hF3M : shM1.fifos.get 3 = shM2.fifos.get 3 := by
                    have hF2 := execBioDatapath_3_frame_congr
                      (sh₁ := popMaskedFifos s₂.shared (bioFifoRdMask d))
                      (sh₂ := popMaskedFifos s₁.shared (bioFifoRdMask d))
                      himEq.symm hextEq.symm hfltEq.symm
                      (buildKrakenEvalRegs 3 c s₂.shared env d) (c.pc &&& ~~~1#32) d
                    simp only [hdp2, hdp1] at hF2
                    rw [hF1, hF2.2.2.2.2.2.2.1]
                    exact hPop3
                  have hF012M : ∀ f : FifoId, f ≠ 3 → shM1.fifos.get f = s₁.shared.fifos.get f :=
                    fun f hf => by
                      rw [hF1]
                      exact hPop012_1 f hf
                  cases hrd : d.rd with
                  | none =>
                    exact ⟨rfl, rfl, rfl, hF3M, hF012M, hIm3M, hImO1, hExM, hFlM, hE1, hFE1,
                      hG1, hIq1⟩
                  | some rd =>
                    cases wb1 with
                    | none =>
                      exact ⟨rfl, rfl, rfl, hF3M, hF012M, hIm3M, hImO1, hExM, hFlM, hE1, hFE1,
                        hG1, hIq1⟩
                    | some wdata =>
                      dsimp only
                      have hok := hrdOk rd hrd
                      rw [hCw shM1 shM2 rd hok hF3M]
                      cases checkWriteBlock shM2 env rd with
                      | none =>
                        obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩ :=
                          hDw c shM1 shM2 rd wdata hok hF3M hF012M hIm3M hImO1 hExM hFlM hE1 hFE1
                            hG1 hIq1
                        exact ⟨congrArg (fun x : BioCoreState =>
                          ({ x with pc := npc1 } : BioCoreState)) r1,
                          rfl, rfl, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩
                      | some _ =>
                        cases hasSideEffectOrVolatileRead d with
                        | false =>
                          exact ⟨rfl, rfl, rfl, hf3Eq, fun _ _ => rfl, himEq, fun _ _ => rfl,
                            hextEq, hfltEq, rfl, rfl, rfl, rfl⟩
                        | true =>
                          exact ⟨rfl, rfl, rfl, hF3M, hF012M, hIm3M, hImO1, hExM, hFlM, hE1, hFE1,
                            hG1, hIq1⟩
    rw [← hcEq]
    rcases hst1 : stepCore 3 c s₁.shared env with ⟨c1', sh1', st1⟩
    rcases hst2 : stepCore 3 c s₂.shared env with ⟨c2', sh2', st2⟩
    simp only [hst1, hst2] at hCore
    rcases hCore with ⟨rfl, rfl, hMem, hF3, hF012, hIm3, hIm012, hEx, hFl, hEb, hFe, hGp, hIq⟩
    exact ⟨rfl, congrArg (BioObsEvent.mk c.pc · st1) hMem,
      ⟨by simp [Vec4.get_set_same], henEq, hIm3, hF3, hEx, hFl⟩,
      ⟨fun o ho => (Vec4.get_set_of_ne _ ho.symm _).symm, fun _ _ => rfl,
        fun o ho => (hIm012 o ho).symm, fun f hf => (hF012 f hf).symm,
        hEb.symm, hFe.symm⟩, trivial, hGp, hIq⟩

/-- `stepCore` never modifies `fifoEvents` or `filter` on any core. -/
theorem stepCore_preserves_fifoEvents_filter (cid : CoreId) (c : BioCoreState)
    (sh : BioSharedState) (env : BioCoreEnv) :
    let sh' := (stepCore cid c sh env).2.1
    sh'.fifoEvents = sh.fifoEvents ∧ sh'.filter = sh.filter := by
  have hWr : ∀ sh0 a w s, (bioWriteMasked cid sh0 a w s).fifoEvents = sh0.fifoEvents ∧
      (bioWriteMasked cid sh0 a w s).filter = sh0.filter := fun sh0 a w s => by
    unfold bioWriteMasked
    cases routeAddr sh0.filter a <;> exact ⟨rfl, rfl⟩
  have hEff : ∀ eff sh0, match evalBioEffects cid sh0 eff with
      | none => True
      | some (_, sh') => sh'.fifoEvents = sh0.fifoEvents ∧ sh'.filter = sh0.filter := fun eff => by
    induction eff with
    | done _ =>
      intro _
      exact ⟨rfl, rfl⟩
    | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
      exact fun sh0 => ih () sh0
    | nonmem_load _ _ _ _ ih => exact fun sh0 => ih _ _ sh0
    | nonmem_store dmem a bs ret ih =>
      intro sh0
      simp only [evalBioEffects, bioWriteByte, bioWriteHalf, bioWriteWord32]
      have hS : ∀ w s, match evalBioEffects cid (bioWriteMasked cid sh0 a w s) (ret dmem) with
          | none => True
          | some (_, sh') => sh'.fifoEvents = sh0.fifoEvents ∧ sh'.filter = sh0.filter :=
        fun w s => by
          have h1 := hWr sh0 a w s
          have h2 := ih dmem (bioWriteMasked cid sh0 a w s)
          cases h3 : evalBioEffects cid (bioWriteMasked cid sh0 a w s) (ret dmem) with
          | none => trivial
          | some p =>
            rw [h3] at h2
            exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
      by_cases h1 : (bs.length == 1) = true
      · simp only [h1, ↓reduceIte]
        exact hS _ _
      · by_cases h2 : (bs.length == 2) = true
        · simp only [h1, h2, ↓reduceIte]
          exact hS _ _
        · simp only [h1, h2]
          exact hS _ _
    | _ =>
      intro _
      trivial
  have hDw : ∀ c0 sh0 rd w,
      (applyDeviceWrite c0 sh0 rd w).2.fifoEvents = sh0.fifoEvents ∧
      (applyDeviceWrite c0 sh0 rd w).2.filter = sh0.filter := fun _ _ rd _ => by
    cases rd <;> exact ⟨rfl, rfl⟩
  unfold stepCore
  cases ht : c.trapped with
  | true => exact ⟨rfl, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hpw : c.pendingWb with
    | some wb =>
      dsimp only
      cases checkWriteBlock sh env wb.rd with
      | none => exact hDw _ _ _ _
      | some _ => exact ⟨rfl, rfl⟩
    | none =>
      dsimp only
      cases bioDecode _ _ with
      | none => exact ⟨rfl, rfl⟩
      | some d =>
        dsimp only
        cases checkReadBlock c sh env d with
        | some _ => exact ⟨rfl, rfl⟩
        | none =>
          dsimp only
          have hDp : match execBioDatapath cid (popMaskedFifos sh (bioFifoRdMask d))
              (buildKrakenEvalRegs cid c sh env d) (c.pc &&& ~~~1#32) d with
              | none => True
              | some (_, _, sh') => sh'.fifoEvents = sh.fifoEvents ∧ sh'.filter = sh.filter := by
            unfold execBioDatapath execBioDatapathOp
            dsimp only
            letI : Kraken.Labels := ⟨fun _ => none⟩
            generalize Kraken.RISCV.Operation.interp Kraken.RISCV.Config.rv32imc d.instr.op
              _ _ _ _ = eff
            have hE := hEff eff (popMaskedFifos sh (bioFifoRdMask d))
            cases h1 : evalBioEffects cid (popMaskedFifos sh (bioFifoRdMask d)) eff with
            | some p =>
              rw [h1] at hE
              exact hE
            | none =>
              unfold execMisalignedFallback
              cases d.instr.op with
              | LH _ _ | LHU _ _ | LW _ _ => exact ⟨rfl, rfl⟩
              | SH _ _ | SW _ _ => exact hWr _ _ _ _
              | _ => trivial
          cases hdp : execBioDatapath cid (popMaskedFifos sh (bioFifoRdMask d))
              (buildKrakenEvalRegs cid c sh env d) (c.pc &&& ~~~1#32) d with
          | none => exact ⟨rfl, rfl⟩
          | some res =>
            dsimp only
            rw [hdp] at hDp
            rcases res with ⟨_, wb?, shM⟩
            cases hrd : d.rd with
            | none => exact hDp
            | some rd =>
              cases wb? with
              | none => exact hDp
              | some wdata =>
                dsimp only
                cases checkWriteBlock shM env rd with
                | none =>
                  have hw := hDw c shM rd wdata
                  exact ⟨hw.1.trans hDp.1, hw.2.trans hDp.2⟩
                | some _ =>
                  cases hasSideEffectOrVolatileRead d with
                  | false => exact ⟨rfl, rfl⟩
                  | true => exact hDp

/-- Frame + congruence for ANY Cluster `012` event (`isEvent012 en3 ev = true`). -/
theorem stepSystem_event012_frame_congr {en3 : Bool} {s₁ s₂ : BioSystem} {ev : BioEvent}
    (hev : isEvent012 en3 ev = true) (h012 : StateEq012 s₁ s₂)
    (hen3 : s₁.coreEnabled.get 3 = en3)
    (hdisj : FifoEventsDisjointFrom3 s₁.shared.fifoEvents)
    (hconf : ∀ cid clk, ev = .coreStep cid clk →
      Core012ConfinedAt cid (s₁.cores.get cid) s₁.shared) :
    let r₁ := stepSystem s₁ ev
    let r₂ := stepSystem s₂ ev
    StateEq012 r₁.1 r₂.1 ∧
    StateEq3 s₁ r₁.1 ∧
    r₁.1.coreEnabled.get 3 = en3 ∧
    FifoEventsDisjointFrom3 r₁.1.shared.fifoEvents ∧
    r₁.1.quantumEpoch = s₁.quantumEpoch ∧
    r₁.1.shared.gpio = s₁.shared.gpio ∧
    r₁.1.shared.irqCfg = s₁.shared.irqCfg := by
  cases ev with
  | coreStep cid clk =>
    have hc3 : cid ≠ 3 := by simpa [isEvent012] using hev
    obtain ⟨_, _, hEq, hFr, hqe, hgp, hiq⟩ :=
      stepCore_012_confined hc3 clk h012 hdisj (hconf cid clk rfl)
    have hdisj' :
        FifoEventsDisjointFrom3 (stepSystem s₁ (.coreStep cid clk)).1.shared.fifoEvents := by
      cases hen : s₁.coreEnabled.get cid with
      | false => simpa [stepSystem, hen] using hdisj
      | true =>
        simp only [stepSystem, hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [(stepCore_preserves_fifoEvents_filter cid (s₁.cores.get cid) s₁.shared
          { quantum := false, clkCount := clk }).1]
        exact hdisj
    exact ⟨hEq, hFr, hFr.2.1.symm.trans hen3, hdisj', hqe, hgp, hiq⟩
  | host act =>
    cases act with
    | setCoreCtrl en rst =>
      simp only [isEvent012, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hev
      rcases hev with ⟨hen3', hrst3⟩
      refine ⟨⟨fun c hc => ?_, fun c hc => ?_, h012.2.2.1, fun f hf => ?_,
        h012.2.2.2.2.1, h012.2.2.2.2.2⟩,
        ⟨by
          simp only [stepSystem, applyHostAction, Vec4.get, hrst3, Bool.false_eq_true, ↓reduceIte],
         by
           change s₁.coreEnabled.get 3 = en.getLsbD 3
           exact hen3.trans hen3'.symm,
         rfl,
         by
          simp only [stepSystem, applyHostAction, Vec4.get, hrst3, Bool.false_eq_true, ↓reduceIte],
         rfl, rfl⟩,
        by simp only [stepSystem, applyHostAction, Vec4.get, hen3'], hdisj, rfl, rfl, rfl⟩
      · rcases c with ⟨n, hn⟩
        match n, hn with
        | 0, _ =>
          have h : s₁.cores.e0 = s₂.cores.e0 := h012.1 0 (by decide)
          simp only [stepSystem, applyHostAction, Vec4.get, h]
        | 1, _ =>
          have h : s₁.cores.e1 = s₂.cores.e1 := h012.1 1 (by decide)
          simp only [stepSystem, applyHostAction, Vec4.get, h]
        | 2, _ =>
          have h : s₁.cores.e2 = s₂.cores.e2 := h012.1 2 (by decide)
          simp only [stepSystem, applyHostAction, Vec4.get, h]
        | 3, _ => exact absurd rfl hc
      · rcases c with ⟨n, hn⟩
        match n, hn with
        | 0, _ | 1, _ | 2, _ => rfl
        | 3, _ => exact absurd rfl hc
      · rcases f with ⟨n, hn⟩
        match n, hn with
        | 0, _ =>
          have h : s₁.shared.fifos.e0 = s₂.shared.fifos.e0 := h012.2.2.2.1 0 (by decide)
          simp only [stepSystem, applyHostAction, Vec4.get, h]
        | 1, _ =>
          have h : s₁.shared.fifos.e1 = s₂.shared.fifos.e1 := h012.2.2.2.1 1 (by decide)
          simp only [stepSystem, applyHostAction, Vec4.get, h]
        | 2, _ =>
          have h : s₁.shared.fifos.e2 = s₂.shared.fifos.e2 := h012.2.2.2.1 2 (by decide)
          simp only [stepSystem, applyHostAction, Vec4.get, h]
        | 3, _ => exact absurd rfl hf
    | writeImem cid _ _ | loadImem cid _ _ =>
      have hc3 : cid ≠ 3 := by simpa [isEvent012] using hev
      have henEq := h012.2.1 cid hc3
      cases he : s₁.coreEnabled.get cid with
      | true =>
        dsimp only [stepSystem, applyHostAction]
        rw [he, henEq.symm.trans he]
        exact ⟨h012, .refl s₁, hen3, hdisj, rfl, rfl, rfl⟩
      | false =>
        dsimp only [stepSystem, applyHostAction]
        rw [he, henEq.symm.trans he]
        refine ⟨⟨h012.1, h012.2.1, fun o ho => ?_, h012.2.2.2.1, h012.2.2.2.2.1,
          h012.2.2.2.2.2⟩,
          ⟨rfl, rfl, (Vec4.get_set_of_ne _ hc3 _).symm, rfl, rfl, rfl⟩,
          hen3, hdisj, rfl, rfl, rfl⟩
        by_cases hoc : o = cid
        · subst hoc
          simp [Vec4.get_set_same, h012.2.2.1 o ho]
        · simp [Vec4.get_set_of_ne _ (Ne.symm hoc), h012.2.2.1 o ho]
    | pushFifo fid _ | popFifo fid =>
      have hf3 : fid ≠ 3 := by simpa [isEvent012] using hev
      refine ⟨⟨h012.1, h012.2.1, h012.2.2.1, fun f hf => ?_, h012.2.2.2.2.1,
        h012.2.2.2.2.2⟩,
        ⟨rfl, rfl, rfl, (Vec4.get_set_of_ne _ hf3 _).symm, rfl, rfl⟩,
        hen3, hdisj, rfl, rfl, rfl⟩
      by_cases hfe : f = fid
      · subst hfe
        simp [stepSystem, applyHostAction, Vec4.get_set_same, h012.2.2.2.1 f hf]
      · simp [stepSystem, applyHostAction, Vec4.get_set_of_ne _ (Ne.symm hfe), h012.2.2.2.1 f hf]
    | clearFifos mask =>
      have hm3 : mask.getLsbD 3 = false := by simpa [isEvent012] using hev
      refine ⟨⟨h012.1, h012.2.1, h012.2.2.1, fun f hf => ?_, h012.2.2.2.2.1,
        h012.2.2.2.2.2⟩,
        ⟨rfl, rfl, rfl,
         by simp only [stepSystem, applyHostAction, Vec4.get, hm3, Bool.false_eq_true, ↓reduceIte],
         rfl, rfl⟩,
        hen3, hdisj, rfl, rfl, rfl⟩
      rcases f with ⟨n, hn⟩
      match n, hn with
      | 0, _ =>
        have h : s₁.shared.fifos.e0 = s₂.shared.fifos.e0 := h012.2.2.2.1 0 (by decide)
        simp only [stepSystem, applyHostAction, Vec4.get, h]
      | 1, _ =>
        have h : s₁.shared.fifos.e1 = s₂.shared.fifos.e1 := h012.2.2.2.1 1 (by decide)
        simp only [stepSystem, applyHostAction, Vec4.get, h]
      | 2, _ =>
        have h : s₁.shared.fifos.e2 = s₂.shared.fifos.e2 := h012.2.2.2.1 2 (by decide)
        simp only [stepSystem, applyHostAction, Vec4.get, h]
      | 3, _ => exact absurd rfl hf
    | setEvents _ | clearEvents _ =>
      exact ⟨⟨h012.1, h012.2.1, h012.2.2.1, h012.2.2.2.1,
        by simp [stepSystem, applyHostAction, h012.2.2.2.2.1], h012.2.2.2.2.2⟩,
        .refl s₁, hen3, hdisj, rfl, rfl, rfl⟩
    | configFifoEvents cfg =>
      have hd' := (fifoEventsDisjointFrom3Bool_iff cfg).mp hev
      exact ⟨⟨h012.1, h012.2.1, h012.2.2.1, h012.2.2.2.1, h012.2.2.2.2.1, rfl⟩,
        .refl s₁, hen3, hd', rfl, rfl, rfl⟩
    | configFilter _ | configGpio _ _ _ _ _ _ _ | configIrq _ | writeExtWord _ _ =>
      simp [isEvent012] at hev
  | quantumTick _ _ | pinChange _ | dmaReqSet _ => simp [isEvent012] at hev

/-- Frame + congruence for ANY Cluster `3` event (`isEvent3 ev = true`). -/
theorem stepSystem_event3_frame_congr {s₁ s₂ : BioSystem} {ev : BioEvent}
    (hev : isEvent3 ev = true) (h3 : StateEq3 s₁ s₂)
    (hconf : ∀ clk, ev = .coreStep 3 clk → Core3ConfinedAt (s₁.cores.get 3) s₁.shared) :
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
    obtain ⟨_, _, hEq, hFr, hqe, hgp, hiq⟩ := stepCore_3_confined clk h3 (hconf clk rfl)
    have hen3' : (stepSystem s₁ (.coreStep 3 clk)).1.coreEnabled.get 3 = s₁.coreEnabled.get 3 := by
      cases he : s₁.coreEnabled.get 3 <;> simp [stepSystem, he]
    exact ⟨hEq, hFr, hen3', hqe, hgp, hiq⟩
  | host act =>
    cases act with
    | pushFifo fid _ | popFifo fid =>
      have hf3 : fid = 3 := by simpa [isEvent3] using hev
      subst hf3
      exact ⟨⟨h3.1, h3.2.1, h3.2.2.1,
        by simp [stepSystem, applyHostAction, Vec4.get_set_same, h3.2.2.2.1],
        h3.2.2.2.2.1, h3.2.2.2.2.2⟩,
        ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
         fun f hf => (Vec4.get_set_of_ne _ hf.symm _).symm, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
    | clearFifos mask =>
      have hm : mask = 0b1000#4 := by simpa [isEvent3] using hev
      subst hm
      refine ⟨⟨h3.1, h3.2.1, h3.2.2.1,
        by
          have hf3 := h3.2.2.2.1
          simp only [stepSystem, applyHostAction, Vec4.get] at hf3 ⊢
          rw [hf3],
        h3.2.2.2.2.1, h3.2.2.2.2.2⟩,
        ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun f hf => ?_, rfl, rfl⟩,
        rfl, rfl, rfl, rfl⟩
      rcases f with ⟨n, hn⟩
      match n, hn with
      | 0, _ | 1, _ | 2, _ => rfl
      | 3, _ => exact absurd rfl hf
    | writeExtWord a d =>
      exact ⟨⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1,
        by simp [stepSystem, applyHostAction, h3.2.2.2.2.1], h3.2.2.2.2.2⟩,
        .refl s₁, rfl, rfl, rfl, rfl⟩
    | configFilter cfg =>
      exact ⟨⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.1, rfl⟩,
        .refl s₁, rfl, rfl, rfl, rfl⟩
    | writeImem cid _ _ | loadImem cid _ _ =>
      have hc3 : cid = 3 := by simpa [isEvent3] using hev
      subst hc3
      cases he : s₁.coreEnabled.get 3 with
      | true =>
        dsimp only [stepSystem, applyHostAction]
        rw [he, h3.2.1.symm.trans he]
        exact ⟨h3, .refl s₁, he, rfl, rfl, rfl⟩
      | false =>
        dsimp only [stepSystem, applyHostAction]
        rw [he, h3.2.1.symm.trans he]
        exact ⟨⟨h3.1, h3.2.1, by simp [Vec4.get_set_same, h3.2.2.1], h3.2.2.2.1,
          h3.2.2.2.2.1, h3.2.2.2.2.2⟩,
          ⟨fun _ _ => rfl, fun _ _ => rfl, fun c hc => (Vec4.get_set_of_ne _ hc.symm _).symm,
           fun _ _ => rfl, rfl, rfl⟩, he, rfl, rfl, rfl⟩
    | setCoreCtrl _ _ | setEvents _ | clearEvents _ | configFifoEvents _
    | configGpio _ _ _ _ _ _ _ | configIrq _ => simp [isEvent3] at hev
  | quantumTick _ _ | pinChange _ | dmaReqSet _ => simp [isEvent3] at hev

/-- Confinement on Core `0..2` is invariant under `StateEq012` (given `FifoEventsDisjointFrom3`). -/
theorem core012ConfinedAt_of_eq012 {cid : CoreId} (hc3 : cid ≠ 3) {s₁ s₂ : BioSystem}
    (h012 : StateEq012 s₁ s₂) (hdisj : FifoEventsDisjointFrom3 s₁.shared.fifoEvents)
    (hconf : Core012ConfinedAt cid (s₁.cores.get cid) s₁.shared) :
    Core012ConfinedAt cid (s₂.cores.get cid) s₂.shared := by
  have hcEq := h012.1 cid hc3
  have himEq := h012.2.2.1 cid hc3
  have hAggEq := aggregatedEvents_eq_of_eq012 h012 hdisj
  rw [← hcEq]
  unfold Core012ConfinedAt at hconf ⊢
  cases ht : (s₁.cores.get cid).trapped with
  | true => trivial
  | false =>
    simp only [ht, Bool.false_eq_true, ↓reduceIte] at hconf ⊢
    cases hpw : (s₁.cores.get cid).pendingWb with
    | some wb => simpa [hpw] using hconf
    | none =>
      simp only [hpw] at hconf ⊢
      rcases hconf with ⟨hl1, hl2, hcd⟩
      have hf1 : bioFetchHalf cid s₂.shared ((s₁.cores.get cid).pc &&& ~~~1#32) =
          bioFetchHalf cid s₁.shared ((s₁.cores.get cid).pc &&& ~~~1#32) := by
        simp only [bioFetchHalf, bioReadHalf, bioReadWord32_localRam hl1, himEq]
      have hf2 : bioFetchWord32 cid s₂.shared ((s₁.cores.get cid).pc &&& ~~~1#32) =
          bioFetchWord32 cid s₁.shared ((s₁.cores.get cid).pc &&& ~~~1#32) := by
        simp only [bioFetchWord32, bioReadHalf, bioReadWord32_localRam hl1,
          bioReadWord32_localRam hl2, himEq]
      refine ⟨hl1, hl2, ?_⟩
      rw [hf1, hf2]
      cases hdec : bioDecode _ _ with
      | none => trivial
      | some d =>
        simp only [hdec] at hcd
        rcases hcd with ⟨hm3, h19_1, h19_2, h21_1, h21_2, hrd, hloc⟩
        refine ⟨hm3, h19_1, h19_2, h21_1, h21_2, hrd, fun clk a ha => ?_⟩
        have hRd : ∀ r : Kraken.RISCV.Reg, r ≠ .x19 → r ≠ .x21 →
            readBioReg cid (s₁.cores.get cid) s₂.shared { clkCount := clk } r =
            readBioReg cid (s₁.cores.get cid) s₁.shared { clkCount := clk } r :=
          fun r h19 h21 => by
            cases r with
            | x16 => simp [readBioReg, h012.2.2.2.1 0 (by decide)]
            | x17 => simp [readBioReg, h012.2.2.2.1 1 (by decide)]
            | x18 => simp [readBioReg, h012.2.2.2.1 2 (by decide)]
            | x19 => exact absurd rfl h19
            | x21 => exact absurd rfl h21
            | x30 => exact hAggEq.symm
            | _ => rfl
        have hRb : checkReadBlock (s₁.cores.get cid) s₂.shared { clkCount := clk } d =
            checkReadBlock (s₁.cores.get cid) s₁.shared { clkCount := clk } d := by
          simp [checkReadBlock, (firstEmptyFifo_eq_012 h012.2.2.2.1 hm3).symm, hAggEq.symm]
        have hEv : buildKrakenEvalRegs cid (s₁.cores.get cid) s₂.shared { clkCount := clk } d =
            buildKrakenEvalRegs cid (s₁.cores.get cid) s₁.shared { clkCount := clk } d := by
          simp [buildKrakenEvalRegs, hRd d.raddr1 h19_1 h21_1, hRd d.raddr2 h19_2 h21_2]
        apply hloc clk a
        simp only [bioStepMemAddr?, ht, Bool.false_eq_true, ↓reduceIte, hpw, hf1, hf2, hdec,
          hRb, hEv] at ha ⊢
        exact ha

/-- Confinement on Core `3` is invariant under `StateEq3`. -/
theorem core3ConfinedAt_of_eq3 {s₁ s₂ : BioSystem} (h3 : StateEq3 s₁ s₂)
    (hconf : Core3ConfinedAt (s₁.cores.get 3) s₁.shared) :
    Core3ConfinedAt (s₂.cores.get 3) s₂.shared := by
  rw [← h3.1]
  unfold Core3ConfinedAt at hconf ⊢
  cases ht : (s₁.cores.get 3).trapped with
  | true => trivial
  | false =>
    simp only [ht, Bool.false_eq_true, ↓reduceIte] at hconf ⊢
    cases hpw : (s₁.cores.get 3).pendingWb with
    | some wb => simpa [hpw] using hconf
    | none =>
      simp only [hpw] at hconf ⊢
      have hf1 : bioFetchHalf 3 s₂.shared ((s₁.cores.get 3).pc &&& ~~~1#32) =
          bioFetchHalf 3 s₁.shared ((s₁.cores.get 3).pc &&& ~~~1#32) := by
        simp [bioFetchHalf, bioReadHalf,
          bioReadWord32_congr_3 h3.2.2.1 h3.2.2.2.2.1 h3.2.2.2.2.2]
      have hf2 : bioFetchWord32 3 s₂.shared ((s₁.cores.get 3).pc &&& ~~~1#32) =
          bioFetchWord32 3 s₁.shared ((s₁.cores.get 3).pc &&& ~~~1#32) := by
        simp [bioFetchWord32, bioReadHalf,
          bioReadWord32_congr_3 h3.2.2.1 h3.2.2.2.2.1 h3.2.2.2.2.2]
      rw [hf1, hf2]
      exact hconf

/-- **Exact Single-Step `3+1` Commutation (`threePlusOne_step_commute`):**
Any confined Cluster `012` event (`isEvent012 en3 ev012`) and any confined Cluster `3` event
(`isEvent3 ev3`) commute to **propositionally identical `BioSystem`s**! -/
theorem threePlusOne_step_commute {en3 : Bool} (sys : BioSystem) {ev012 ev3 : BioEvent}
    (h012 : isEvent012 en3 ev012 = true) (h3 : isEvent3 ev3 = true)
    (hen3 : sys.coreEnabled.get 3 = en3)
    (hdisj : FifoEventsDisjointFrom3 sys.shared.fifoEvents)
    (hc012 : ∀ cid clk, ev012 = .coreStep cid clk →
      Core012ConfinedAt cid (sys.cores.get cid) sys.shared)
    (hc3 : ∀ clk, ev3 = .coreStep 3 clk → Core3ConfinedAt (sys.cores.get 3) sys.shared) :
    (stepSystem (stepSystem sys ev012).1 ev3).1 =
      (stepSystem (stepSystem sys ev3).1 ev012).1 := by
  let sA := (stepSystem sys ev012).1
  let sB := (stepSystem sys ev3).1
  obtain ⟨_, hA_eq3, hA_en3, hA_disj, hA_qe, hA_gp, hA_iq⟩ :=
    stepSystem_event012_frame_congr h012 (.refl sys) hen3 hdisj hc012
  obtain ⟨_, hB_eq012, hB_en3, hB_qe, hB_gp, hB_iq⟩ :=
    stepSystem_event3_frame_congr h3 (.refl sys) hc3
  have hc3_A : ∀ clk, ev3 = .coreStep 3 clk → Core3ConfinedAt (sA.cores.get 3) sA.shared :=
    fun clk he => core3ConfinedAt_of_eq3 hA_eq3 (hc3 clk he)
  have hc012_B : ∀ cid clk, ev012 = .coreStep cid clk →
      Core012ConfinedAt cid (sB.cores.get cid) sB.shared := fun cid clk he => by
    have hne : cid ≠ 3 := by
      subst he
      simpa [isEvent012] using h012
    exact core012ConfinedAt_of_eq012 hne hB_eq012 hdisj (hc012 cid clk he)
  obtain ⟨hAB_eq3, hAB_eq012, _, hAB_qe, hAB_gp, hAB_iq⟩ :=
    stepSystem_event3_frame_congr h3 hA_eq3.symm hc3_A
  obtain ⟨hBA_eq012, hBA_eq3, _, _, hBA_qe, hBA_gp, hBA_iq⟩ :=
    stepSystem_event012_frame_congr h012 hB_eq012.symm (hB_en3.trans hen3)
      (hB_eq012.2.2.2.2.2 ▸ hdisj) hc012_B
  exact bioSystem_eq_of_eq012_eq3
    (hAB_eq012.symm.trans hBA_eq012.symm)
    (hAB_eq3.trans hBA_eq3)
    (hAB_qe.trans (hA_qe.trans (hBA_qe.trans hB_qe).symm))
    (hAB_gp.trans (hA_gp.trans (hBA_gp.trans hB_gp).symm))
    (hAB_iq.trans (hA_iq.trans (hBA_iq.trans hB_iq).symm))

/-- **Composed `3+1` Partition Invariant Bundle (`ThreePlusOneSpec`):**
Packages independent `StateEq012`-invariant Cluster `012` safety (`Inv012`) and
`StateEq3`-invariant Cluster `3` safety (`Inv3`), guaranteeing zero cross-cluster interference
across arbitrary interleaved `BioEvent` traces. -/
structure ThreePlusOneSpec (en3 : Bool) where
  Inv012 : BioSystem → Prop
  Inv3   : BioSystem → Prop
  inv012_eq : ∀ s₁ s₂, StateEq012 s₁ s₂ → Inv012 s₁ → Inv012 s₂
  inv3_eq : ∀ s₁ s₂, StateEq3 s₁ s₂ → Inv3 s₁ → Inv3 s₂
  inv012_confined : ∀ s, Inv012 s → ∀ cid : CoreId, cid ≠ 3 →
    Core012ConfinedAt cid (s.cores.get cid) s.shared ∧
    (s.coreEnabled.get cid = true → NoQuantumAccess cid (s.cores.get cid) s.shared)
  inv3_confined : ∀ s, Inv3 s →
    Core3ConfinedAt (s.cores.get 3) s.shared ∧
    (s.coreEnabled.get 3 = true → NoQuantumAccess 3 (s.cores.get 3) s.shared)
  inv012_step : ∀ s ev, Inv012 s → isEvent012 en3 ev = true →
    s.coreEnabled.get 3 = en3 → FifoEventsDisjointFrom3 s.shared.fifoEvents →
    Inv012 (stepSystem s ev).1
  inv3_step : ∀ s ev, Inv3 s → isEvent3 ev = true → Inv3 (stepSystem s ev).1

/-- **Exact `3+1` Trace Projection Theorem (`threePlusOne_trace_projection`):**
For ANY initial `sys0` satisfying `Inv012 sys0 ∧ Inv3 sys0`, `coreEnabled.get 3 = en3`, and
`FifoEventsDisjointFrom3`, and ANY interleaved `3+1` trace `evs : List BioEvent`:
1. `StateEq012 (runTrace sys0 evs) (runTrace sys0 (project012 en3 evs))`,
2. `StateEq3 (runTrace sys0 evs) (runTrace sys0 (project3 evs))`,
3. `Inv012 (runTrace sys0 evs) ∧ Inv3 (runTrace sys0 evs)`,
4. `coreEnabled.get 3 = en3 ∧ FifoEventsDisjointFrom3 (runTrace sys0 evs).shared.fifoEvents`! -/
theorem threePlusOne_trace_projection {en3 : Bool} (spec : ThreePlusOneSpec en3)
    (sys0 : BioSystem) (evs : List BioEvent)
    (hI012 : spec.Inv012 sys0) (hI3 : spec.Inv3 sys0)
    (hen3 : sys0.coreEnabled.get 3 = en3)
    (hdisj : FifoEventsDisjointFrom3 sys0.shared.fifoEvents)
    (hevs : ∀ ev ∈ evs, IsEvent3Plus1 en3 ev) :
    let sf := runTrace sys0 evs
    StateEq012 sf (runTrace sys0 (project012 en3 evs)) ∧
    StateEq3 sf (runTrace sys0 (project3 evs)) ∧
    spec.Inv012 sf ∧ spec.Inv3 sf ∧
    sf.coreEnabled.get 3 = en3 ∧
    FifoEventsDisjointFrom3 sf.shared.fifoEvents := by
  suffices hGen : ∀ (es : List BioEvent) (s s012 s3 : BioSystem),
      (∀ ev ∈ es, IsEvent3Plus1 en3 ev) →
      StateEq012 s s012 → StateEq3 s s3 →
      spec.Inv012 s → spec.Inv3 s →
      s.coreEnabled.get 3 = en3 → FifoEventsDisjointFrom3 s.shared.fifoEvents →
      StateEq012 (runTrace s es) (runTrace s012 (project012 en3 es)) ∧
      StateEq3 (runTrace s es) (runTrace s3 (project3 es)) ∧
      spec.Inv012 (runTrace s es) ∧ spec.Inv3 (runTrace s es) ∧
      (runTrace s es).coreEnabled.get 3 = en3 ∧
      FifoEventsDisjointFrom3 (runTrace s es).shared.fifoEvents from
    hGen evs sys0 sys0 sys0 hevs (.refl sys0) (.refl sys0) hI012 hI3 hen3 hdisj
  intro es
  induction es with
  | nil =>
    intro s s012 s3 _ h012 h3 hi012 hi3 he hd
    exact ⟨h012, h3, hi012, hi3, he, hd⟩
  | cons ev rest ih =>
    intro s s012 s3 hes h012 h3 hi012 hi3 he hd
    have hEv := hes ev (List.mem_cons_self ..)
    have hRest := fun e h => hes e (List.mem_cons_of_mem _ h)
    rcases hEv with h1 | h2 | hN
    · have hNot3 : isEvent3 ev = false :=
        Bool.eq_false_iff.mpr fun h => isEvent012_isEvent3_disjoint en3 ev ⟨h1, h⟩
      obtain ⟨hEq012', hFr3, he', hd', _, _, _⟩ :=
        stepSystem_event012_frame_congr h1 h012 he hd fun cid clk hEq => by
          have hc3 : cid ≠ 3 := by
            subst hEq
            simpa [isEvent012] using h1
          exact (spec.inv012_confined s hi012 cid hc3).1
      simpa [runTrace, project012, project3, h1, hNot3] using
        ih (stepSystem s ev).1 (stepSystem s012 ev).1 s3 hRest hEq012' (hFr3.symm.trans h3)
          (spec.inv012_step s ev hi012 h1 he hd) (spec.inv3_eq s _ hFr3 hi3) he' hd'
    · have hNot012 : isEvent012 en3 ev = false :=
        Bool.eq_false_iff.mpr fun h => isEvent012_isEvent3_disjoint en3 ev ⟨h, h2⟩
      obtain ⟨hEq3', hFr012, he', _, _, _⟩ :=
        stepSystem_event3_frame_congr h2 h3 fun _ _ => (spec.inv3_confined s hi3).1
      simpa [runTrace, project012, project3, h2, hNot012] using
        ih (stepSystem s ev).1 s012 (stepSystem s3 ev).1 hRest (hFr012.symm.trans h012) hEq3'
          (spec.inv012_eq s _ hFr012 hi012) (spec.inv3_step s ev hi3 h2)
          (he'.trans he) (hFr012.2.2.2.2.2 ▸ hd)
    · have hNot012 : isEvent012 en3 ev = false := by
        cases ev <;> simp_all [isEventNeutral, isEvent012]
      have hNot3 : isEvent3 ev = false := by
        cases ev <;> simp_all [isEventNeutral, isEvent3]
      have hView : BioCryptoViewEq s (stepSystem s ev).1 := by
        cases ev with
        | pinChange p => exact stepSystem_pinChange_viewEq s p
        | quantumTick m clks =>
          exact stepSystem_quantumTick_viewEq s m clks fun cid hen => by
            by_cases hc3 : cid = 3
            · subst hc3
              exact (spec.inv3_confined s hi3).2 hen
            · exact (spec.inv012_confined s hi012 cid hc3).2 hen
        | _ => simp [isEventNeutral] at hN
      have hFr012 := stateEq012_of_viewEq hView
      have hFr3 := stateEq3_of_viewEq hView
      simpa [runTrace, project012, project3, hNot012, hNot3] using
        ih (stepSystem s ev).1 s012 s3 hRest (hFr012.symm.trans h012) (hFr3.symm.trans h3)
          (spec.inv012_eq s _ hFr012 hi012) (spec.inv3_eq s _ hFr3 hi3)
          (hFr3.2.1.symm.trans he) (hFr012.2.2.2.2.2 ▸ hd)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
