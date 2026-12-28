/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.StaticThreePlusOne
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean

/-!
# Reusable BaoWeb `3+1` DMA-Mailbox Partition Core (`BaoWeb3Plus1.Dma3Plus1Core`)

Zero-Kraken-TCB architectural core extending `KrakenKit.StaticThreePlusOne` to BaoWeb's live
production **`3+1` DMA-mailbox partition**:
- **Cluster `012` (dynamic 3-core overlay on Cores `0..2`)**: owns Cores `0..2`, enable bits
  `0..2`, private 4 KiB IMEM/SRAMs `0..2`, ALL 4 hardware FIFOs `0..3`, `eventBits`, and
  `fifoEvents` (`X25519_3Bio`, future `P256/Ecdsa3Bio`, future `BaoWeb2k1p`).
- **Cluster `3` (persistent Core `3` DMA daemon)**: owns Core `3`, enable bit `3`, private
  4 KiB IMEM/SRAM `3`, external BDMA memory `extMem` (IFRAM0 Window 0), and BDMA `filter`
  (`ghash_shoup22_dma_c3`). Executes zero `x16..x30` instructions.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

/-! ## 1. Hardware Configuration, Disjoint `3+1` State & Event Partitions -/

/-- Hardware resource isolation configuration for BaoWeb's `3+1` DMA-mailbox partition:
Cores `0..2` run a 3-core overlay in disjoint 4 KiB private SRAMs using FIFOs `0..3` and events,
while Core `3` runs a persistent IFRAM0-DMA daemon under an active `FilterConfig`
(`disableFilterMem = false`). -/
structure Bio3Plus1Config where
  en3        : Bool
  filter     : FilterConfig
  c0CodeMax  : Nat
  c1CodeMax  : Nat
  c2CodeMax  : Nat
  c3CodeMax  : Nat
  hDisFilter : filter.disableFilterMem = false
  hC0Fit     : c0CodeMax ≤ 4096
  hC1Fit     : c1CodeMax ≤ 4096
  hC2Fit     : c2CodeMax ≤ 4096
  hC3Fit     : c3CodeMax ≤ 4096

/-- Exact state equality on Cluster `012`: Cores `0..2`, enable bits `0..2`, IMEMs `0..2`,
ALL 4 FIFOs `0..3`, `eventBits`, and `fifoEvents`. -/
def DmaStateEq012 (s₁ s₂ : BioSystem) : Prop :=
  (∀ c : CoreId, c ≠ 3 → s₁.cores.get c = s₂.cores.get c) ∧
  (∀ c : CoreId, c ≠ 3 → s₁.coreEnabled.get c = s₂.coreEnabled.get c) ∧
  (∀ c : CoreId, c ≠ 3 → s₁.shared.imems.get c = s₂.shared.imems.get c) ∧
  s₁.shared.fifos = s₂.shared.fifos ∧
  s₁.shared.eventBits = s₂.shared.eventBits ∧
  s₁.shared.fifoEvents = s₂.shared.fifoEvents

/-- Exact state equality on Cluster `3`: Core `3`, enable bit `3`, IMEM `3`, external BDMA
memory `extMem`, and BDMA address filter `filter`. -/
def DmaStateEq3 (s₁ s₂ : BioSystem) : Prop :=
  s₁.cores.get 3 = s₂.cores.get 3 ∧
  s₁.coreEnabled.get 3 = s₂.coreEnabled.get 3 ∧
  s₁.shared.imems.get 3 = s₂.shared.imems.get 3 ∧
  s₁.shared.extMem = s₂.shared.extMem ∧
  s₁.shared.filter = s₂.shared.filter

theorem DmaStateEq012.refl (s : BioSystem) : DmaStateEq012 s s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl⟩

theorem DmaStateEq012.symm {s₁ s₂ : BioSystem} (h : DmaStateEq012 s₁ s₂) : DmaStateEq012 s₂ s₁ :=
  ⟨fun c hc => (h.1 c hc).symm, fun c hc => (h.2.1 c hc).symm, fun c hc => (h.2.2.1 c hc).symm,
   h.2.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2.symm⟩

theorem DmaStateEq012.trans {s₁ s₂ s₃ : BioSystem}
    (h₁ : DmaStateEq012 s₁ s₂) (h₂ : DmaStateEq012 s₂ s₃) : DmaStateEq012 s₁ s₃ :=
  ⟨fun c hc => (h₁.1 c hc).trans (h₂.1 c hc), fun c hc => (h₁.2.1 c hc).trans (h₂.2.1 c hc),
   fun c hc => (h₁.2.2.1 c hc).trans (h₂.2.2.1 c hc), h₁.2.2.2.1.trans h₂.2.2.2.1,
   h₁.2.2.2.2.1.trans h₂.2.2.2.2.1, h₁.2.2.2.2.2.trans h₂.2.2.2.2.2⟩

theorem DmaStateEq3.refl (s : BioSystem) : DmaStateEq3 s s := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem DmaStateEq3.symm {s₁ s₂ : BioSystem} (h : DmaStateEq3 s₁ s₂) : DmaStateEq3 s₂ s₁ :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.symm⟩

theorem DmaStateEq3.trans {s₁ s₂ s₃ : BioSystem}
    (h₁ : DmaStateEq3 s₁ s₂) (h₂ : DmaStateEq3 s₂ s₃) : DmaStateEq3 s₁ s₃ :=
  ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.1.trans h₂.2.2.1, h₁.2.2.2.1.trans h₂.2.2.2.1,
   h₁.2.2.2.2.trans h₂.2.2.2.2⟩

theorem dmaStateEq012_of_viewEq {s₁ s₂ : BioSystem} (h : BioCryptoViewEq s₁ s₂) :
    DmaStateEq012 s₁ s₂ :=
  ⟨fun _ _ => by rw [h.1], fun _ _ => by rw [h.2.1], fun _ _ => by rw [h.2.2.1],
   h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

theorem dmaStateEq3_of_viewEq {s₁ s₂ : BioSystem} (h : BioCryptoViewEq s₁ s₂) :
    DmaStateEq3 s₁ s₂ :=
  ⟨by rw [h.1], by rw [h.2.1], by rw [h.2.2.1], h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

/-- Project a 4-core `BioSystem` to an isolated 3-core Cluster `012` view (Core `3` disabled
and reset, Core `3` IMEM / `extMem` / `filter` / `irqCfg` zeroed), preserving `DmaStateEq012`. -/
noncomputable def isolate012 (s : BioSystem) : BioSystem :=
  let sh' : BioSharedState :=
    { fifos := s.shared.fifos
      gpio := s.shared.gpio
      eventBits := s.shared.eventBits
      fifoEvents := s.shared.fifoEvents
      imems := s.shared.imems.set 3 {}
      extMem := {}
      filter := {}
      irqCfg := {} }
  { s with
    cores := s.cores.set 3 {}
    coreEnabled := s.coreEnabled.set 3 false
    shared := sh' }

theorem dmaStateEq012_isolate012 (s : BioSystem) : DmaStateEq012 s (isolate012 s) :=
  ⟨fun _ hc => (Vec4.get_set_of_ne _ hc.symm _).symm,
   fun _ hc => (Vec4.get_set_of_ne _ hc.symm _).symm,
   fun _ hc => (Vec4.get_set_of_ne _ hc.symm _).symm, rfl, rfl, rfl⟩

private theorem vec4_ext_012_3 {α : Type} {u v : Vec4 α}
    (h012 : ∀ i : Fin 4, i ≠ 3 → u.get i = v.get i) (h3 : u.get 3 = v.get 3) : u = v := by
  cases u
  cases v
  exact congr (congr (congr (congrArg Vec4.mk (h012 0 (by decide))) (h012 1 (by decide)))
    (h012 2 (by decide))) h3

/-- Full `BioSystem` extensionality from `DmaStateEq012`, `DmaStateEq3`, and unchanged
`quantumEpoch`, `gpio`, `irqCfg`. -/
theorem bioSystem_eq_of_dmaEq012_eq3 {s₁ s₂ : BioSystem}
    (h012 : DmaStateEq012 s₁ s₂) (h3 : DmaStateEq3 s₁ s₂)
    (hqe : s₁.quantumEpoch = s₂.quantumEpoch)
    (hgpio : s₁.shared.gpio = s₂.shared.gpio)
    (hirq : s₁.shared.irqCfg = s₂.shared.irqCfg) : s₁ = s₂ := by
  rcases s₁ with ⟨c1, ce1, qe1, ⟨f1, g1, eb1, fe1, im1, em1, fl1, iq1⟩⟩
  rcases s₂ with ⟨c2, ce2, qe2, ⟨f2, g2, eb2, fe2, im2, em2, fl2, iq2⟩⟩
  rcases h012 with ⟨h01, h02, h03, rfl, rfl, rfl⟩
  rcases h3 with ⟨h31, h32, h33, rfl, rfl⟩
  have hc := vec4_ext_012_3 h01 h31
  have hce := vec4_ext_012_3 h02 h32
  have him := vec4_ext_012_3 h03 h33
  subst hc hce him hqe hgpio hirq
  rfl

theorem isolate012_eq_of_dmaStateEq012 {s₁ s₂ : BioSystem} (h012 : DmaStateEq012 s₁ s₂) :
    BioCryptoViewEq (isolate012 s₁) (isolate012 s₂) := by
  refine ⟨vec4_ext_012_3
      (fun c hc => by simp [isolate012, Vec4.get_set_of_ne _ hc.symm, h012.1 c hc])
      (by simp [isolate012, Vec4.get_set_same]),
    vec4_ext_012_3 (fun c hc => by simp [isolate012, Vec4.get_set_of_ne _ hc.symm, h012.2.1 c hc])
      (by simp [isolate012, Vec4.get_set_same]),
    vec4_ext_012_3 (fun c hc => by simp [isolate012, Vec4.get_set_of_ne _ hc.symm, h012.2.2.1 c hc])
      (by simp [isolate012, Vec4.get_set_same]),
    h012.2.2.2.1, h012.2.2.2.2.1, h012.2.2.2.2.2, rfl, rfl, rfl⟩

/-- Events strictly belonging to Cluster `012` (Cores `0..2`, ALL 4 FIFOs `0..3`, events, IMEMs
`0..2`, and `setCoreCtrl` preserving Core `3` enable = `en3` and `restart[3] = 0`). -/
def isDmaEvent012 (en3 : Bool) : BioEvent → Bool
  | .coreStep cid _ | .host (.writeImem cid _ _) | .host (.loadImem cid _ _) => cid != 3
  | .host (.setCoreCtrl en restart) => (en.getLsbD 3 == en3) && !restart.getLsbD 3
  | .host (.pushFifo _ _) | .host (.popFifo _) | .host (.clearFifos _)
  | .host (.setEvents _) | .host (.clearEvents _) | .host (.configFifoEvents _) => true
  | _ => false

/-- Events strictly belonging to Cluster `3` (Core `3`, `writeExtWord`, `configFilter`,
and Core `3` IMEM writes). Strictly disjoint from `isDmaEvent012 en3`. -/
def isDmaEvent3 : BioEvent → Bool
  | .coreStep cid _ | .host (.writeImem cid _ _) | .host (.loadImem cid _ _) => cid == 3
  | .host (.writeExtWord _ _) | .host (.configFilter _) => true
  | _ => false

/-- Any valid BaoWeb `3+1` DMA-mailbox event belongs to Cluster `012`, Cluster `3`, or is
neutral (`.pinChange`, `.quantumTick`). -/
def IsDmaEvent3Plus1 (en3 : Bool) (ev : BioEvent) : Prop :=
  isDmaEvent012 en3 ev = true ∨ isDmaEvent3 ev = true ∨ isEventNeutral ev = true

theorem isDmaEvent012_isDmaEvent3_disjoint (en3 : Bool) (ev : BioEvent) :
    ¬ (isDmaEvent012 en3 ev = true ∧ isDmaEvent3 ev = true) := by
  cases ev with
  | coreStep cid _ => simp [isDmaEvent012, isDmaEvent3]
  | host act => cases act <;> simp [isDmaEvent012, isDmaEvent3]
  | _ => simp [isDmaEvent012, isDmaEvent3]

/-- Project an interleaved `3+1` trace onto Cluster `012`. -/
noncomputable def projectDma012 (en3 : Bool) (evs : List BioEvent) : List BioEvent :=
  evs.filter (isDmaEvent012 en3)

/-- Project an interleaved `3+1` trace onto Cluster `3`. -/
noncomputable def projectDma3 (evs : List BioEvent) : List BioEvent :=
  evs.filter isDmaEvent3

/-! ## 2. External BDMA Bus Constant-Time Observation (`bioBdmaObs`, `bioBdmaObsTrace`) -/

/-- External BDMA bus word address routed by `cfg` (`some busAddr` for `.bdmaPeri` / `.bdmaMem`;
`none` for private uncached 4 KiB SRAM `.localRam` covered by `ImemRam.qImemRam_obs_irrelevant`
and for `.bdmaUnmapped`). -/
def bdmaBusAddr? (cfg : FilterConfig) (addr : BitVec 32) : Option (BitVec 32) :=
  match routeAddr cfg addr with
  | .bdmaPeri busAddr _ | .bdmaMem busAddr _ => some busAddr
  | .localRam _ | .bdmaUnmapped => none

/-- Single-step external-bus constant-time observation `(pc, bdmaBusAddr?, stepStatus)` emitted
when core `cid` executes `.coreStep cid clk` on `sys`. -/
noncomputable def bioBdmaObs (cid : CoreId) (sys : BioSystem) (clk : BitVec 30) : BioObsEvent :=
  let obs := bioCoreObs cid sys clk
  { obs with memAddr? := obs.memAddr?.bind (bdmaBusAddr? sys.shared.filter) }

/-- Per-core `(pc, bdmaBusAddr?, stepStatus)` observation trace along an arbitrary `BioEvent`
trace (records one `BioObsEvent` for every `.coreStep cid clk` event). -/
noncomputable def bioBdmaObsTrace (cid : CoreId) : BioSystem → List BioEvent → List BioObsEvent
  | _, [] => []
  | sys, ev :: rest =>
    let restTr := bioBdmaObsTrace cid (stepSystem sys ev).1 rest
    match ev with
    | .coreStep c clk => if c == cid then bioBdmaObs cid sys clk :: restTr else restTr
    | _ => restTr

/-! ## 3. Cluster `012` & Cluster `3` Confinement, Exact Commutation, and Trace Projection -/

/-- Semantic Cluster `012` single-step confinement for core `cid ≠ 3` at `BioSystem` `s`:
for every `DmaStateEq012`-equivalent `s'`, executing `.coreStep cid clk` produces identical
`StepStatus`, identical `bioBdmaObs` (with `memAddr? = none`), `DmaStateEq012`-equivalent
post-states, and leaves Cluster `3` (`DmaStateEq3`) and auxiliary fields untouched on `s'`. -/
def Dma012StepConfined (cid : CoreId) (s : BioSystem) : Prop :=
  ∀ (s' : BioSystem) (clk : BitVec 30), DmaStateEq012 s s' →
    let r₁ := stepSystem s (.coreStep cid clk)
    let r₂ := stepSystem s' (.coreStep cid clk)
    r₁.2 = r₂.2 ∧
    bioBdmaObs cid s clk = bioBdmaObs cid s' clk ∧
    (bioBdmaObs cid s clk).memAddr? = none ∧
    DmaStateEq012 r₁.1 r₂.1 ∧
    DmaStateEq3 s' r₂.1 ∧
    r₂.1.quantumEpoch = s'.quantumEpoch ∧
    r₂.1.shared.gpio = s'.shared.gpio ∧
    r₂.1.shared.irqCfg = s'.shared.irqCfg

theorem dma012StepConfined_of_eq012 {cid : CoreId} {s₁ s₂ : BioSystem}
    (h012 : DmaStateEq012 s₁ s₂) (hconf : Dma012StepConfined cid s₁) :
    Dma012StepConfined cid s₂ := by
  intro s₃ clk h23
  have h12 := hconf s₂ clk h012
  have h13 := hconf s₃ clk (h012.trans h23)
  exact ⟨h12.1.symm.trans h13.1, h12.2.1.symm.trans h13.2.1,
    h12.2.1.symm ▸ h12.2.2.1, h12.2.2.2.1.symm.trans h13.2.2.2.1,
    h13.2.2.2.2.1, h13.2.2.2.2.2.1, h13.2.2.2.2.2.2.1, h13.2.2.2.2.2.2.2⟩

/-- Syntactic Cluster `3` zero-`x16..x30` confinement (`DmaCore3ConfinedAt`): Core `3` touches
ZERO FIFOs (`x16..x19`, including FIFO `3`!), ZERO shared GPIO (`x21..x25`), and ZERO events
(`x28..x30`). Allows both pure RV32E instructions (`isPureRv32eBioInstr`, even when unused
immediate bits overlap `raddr2`) and explicit `x16..x30`-free instructions (such as `c.mv rd, x31`).
-/
def DmaCore3ConfinedAt (c : BioCoreState) (sh : BioSharedState) : Prop :=
  if c.trapped then True
  else match c.pendingWb with
  | some wb =>
    wb.rd ≠ .x16 ∧ wb.rd ≠ .x17 ∧ wb.rd ≠ .x18 ∧ wb.rd ≠ .x19 ∧
    wb.rd ≠ .x21 ∧ wb.rd ≠ .x22 ∧ wb.rd ≠ .x23 ∧ wb.rd ≠ .x24 ∧ wb.rd ≠ .x25 ∧
    wb.rd ≠ .x28 ∧ wb.rd ≠ .x29
  | none =>
    let pc32 := c.pc &&& ~~~1#32
    match bioDecode (bioFetchHalf 3 sh pc32) (bioFetchWord32 3 sh pc32) with
    | none => True
    | some d =>
      bioFifoRdMask d = 0#4 ∧
      bioEventRd d = false ∧
      (∀ rd, d.rd = some rd →
        rd ≠ .x16 ∧ rd ≠ .x17 ∧ rd ≠ .x18 ∧ rd ≠ .x19 ∧
        rd ≠ .x21 ∧ rd ≠ .x22 ∧ rd ≠ .x23 ∧ rd ≠ .x24 ∧ rd ≠ .x25 ∧
        rd ≠ .x28 ∧ rd ≠ .x29) ∧
      (isPureRv32eBioInstr d = true ∨
        ((d.raddr1 ≠ .x16 ∧ d.raddr1 ≠ .x17 ∧ d.raddr1 ≠ .x18 ∧ d.raddr1 ≠ .x19 ∧
          d.raddr1 ≠ .x21 ∧ d.raddr1 ≠ .x30) ∧
         (d.raddr2 ≠ .x16 ∧ d.raddr2 ≠ .x17 ∧ d.raddr2 ≠ .x18 ∧ d.raddr2 ≠ .x19 ∧
          d.raddr2 ≠ .x21 ∧ d.raddr2 ≠ .x30)))

private theorem sh3Eq_readWord {sh₁ sh₂ : BioSharedState}
    (h3 : sh₁.imems.get 3 = sh₂.imems.get 3 ∧ sh₁.extMem = sh₂.extMem ∧ sh₁.filter = sh₂.filter)
    (a : BitVec 32) : bioReadWord32 3 sh₁ a = bioReadWord32 3 sh₂ a := by
  unfold bioReadWord32
  rw [h3.2.2]
  cases routeAddr sh₂.filter a <;> simp [h3.1, h3.2.1]

private theorem sh3Eq_writeMasked {sh₁ sh₂ : BioSharedState}
    (h3 : sh₁.imems.get 3 = sh₂.imems.get 3 ∧ sh₁.extMem = sh₂.extMem ∧ sh₁.filter = sh₂.filter)
    (a w : BitVec 32) (s : BitVec 4) :
    let a₁ := bioWriteMasked 3 sh₁ a w s
    let a₂ := bioWriteMasked 3 sh₂ a w s
    (a₁.imems.get 3 = a₂.imems.get 3 ∧ a₁.extMem = a₂.extMem ∧ a₁.filter = a₂.filter) ∧
    (∀ o : CoreId, o ≠ 3 → a₁.imems.get o = sh₁.imems.get o) ∧
    a₁.fifos = sh₁.fifos ∧ a₁.eventBits = sh₁.eventBits ∧ a₁.fifoEvents = sh₁.fifoEvents ∧
    a₁.gpio = sh₁.gpio ∧ a₁.irqCfg = sh₁.irqCfg := by
  unfold bioWriteMasked
  rw [h3.2.2]
  cases routeAddr sh₂.filter a with
  | localRam idx =>
    exact ⟨⟨by simp [Vec4.get_set_same, h3.1], h3.2.1, rfl⟩,
      fun o ho => Vec4.get_set_of_ne _ (Ne.symm ho) _, rfl, rfl, rfl, rfl, rfl⟩
  | bdmaPeri _ _ | bdmaMem _ _ =>
    exact ⟨⟨h3.1, by simp [h3.2.1], rfl⟩, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩
  | bdmaUnmapped =>
    exact ⟨⟨h3.1, h3.2.1, h3.2.2⟩, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem evalBioEffects_eq3 (eff : Kraken.RISCV.Effects 32)
    (sh₁ sh₂ : BioSharedState)
    (h3 : sh₁.imems.get 3 = sh₂.imems.get 3 ∧ sh₁.extMem = sh₂.extMem ∧ sh₁.filter = sh₂.filter) :
    match evalBioEffects 3 sh₁ eff, evalBioEffects 3 sh₂ eff with
    | none, none => True
    | some (ms₁, a₁), some (ms₂, a₂) =>
      ms₁ = ms₂ ∧
      (a₁.imems.get 3 = a₂.imems.get 3 ∧ a₁.extMem = a₂.extMem ∧ a₁.filter = a₂.filter) ∧
      (∀ o : CoreId, o ≠ 3 → a₁.imems.get o = sh₁.imems.get o) ∧
      a₁.fifos = sh₁.fifos ∧ a₁.eventBits = sh₁.eventBits ∧ a₁.fifoEvents = sh₁.fifoEvents ∧
      a₁.gpio = sh₁.gpio ∧ a₁.irqCfg = sh₁.irqCfg
    | _, _ => False := by
  induction eff generalizing sh₁ sh₂ with
  | done _ => exact ⟨rfl, h3, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
    exact ih () sh₁ sh₂ h3
  | nonmem_load _ a _ _ ih =>
    simp only [evalBioEffects, bioReadByte, bioReadHalf, sh3Eq_readWord h3 a]
    exact ih _ _ sh₁ sh₂ h3
  | @nonmem_store dmem a bits v ret ih =>
    have hStep : ∀ w s,
        match evalBioEffects 3 (bioWriteMasked 3 sh₁ a w s) (ret dmem),
              evalBioEffects 3 (bioWriteMasked 3 sh₂ a w s) (ret dmem) with
        | none, none => True
        | some (ms₁, a₁), some (ms₂, a₂) =>
          ms₁ = ms₂ ∧
          (a₁.imems.get 3 = a₂.imems.get 3 ∧ a₁.extMem = a₂.extMem ∧ a₁.filter = a₂.filter) ∧
          (∀ o : CoreId, o ≠ 3 → a₁.imems.get o = sh₁.imems.get o) ∧
          a₁.fifos = sh₁.fifos ∧ a₁.eventBits = sh₁.eventBits ∧ a₁.fifoEvents = sh₁.fifoEvents ∧
          a₁.gpio = sh₁.gpio ∧ a₁.irqCfg = sh₁.irqCfg
        | _, _ => False := fun w s => by
      have hw := sh3Eq_writeMasked h3 a w s
      have hRec := ih dmem _ _ hw.1
      cases h1 : evalBioEffects 3 (bioWriteMasked 3 sh₁ a w s) (ret dmem) <;>
      cases h2 : evalBioEffects 3 (bioWriteMasked 3 sh₂ a w s) (ret dmem) <;>
        simp only [h1, h2] at hRec
      · trivial
      · exact ⟨hRec.1, hRec.2.1, fun o ho => (hRec.2.2.1 o ho).trans (hw.2.1 o ho),
          hRec.2.2.2.1.trans hw.2.2.1, hRec.2.2.2.2.1.trans hw.2.2.2.1,
          hRec.2.2.2.2.2.1.trans hw.2.2.2.2.1, hRec.2.2.2.2.2.2.1.trans hw.2.2.2.2.2.1,
          hRec.2.2.2.2.2.2.2.trans hw.2.2.2.2.2.2⟩
    simp only [evalBioEffects, bioWriteByte, bioWriteHalf, bioWriteWord32]
    cases (bits == 8) <;> cases (bits == 16) <;> exact hStep _ _
  | _ => trivial

private theorem execBioDatapathOp_eq3 (sh₁ sh₂ : BioSharedState)
    (er : Kraken.RISCV.RegFile 32) (pc32 : BitVec 32) (op : Kraken.RISCV.Operation)
    (sz : Nat) (rd? : Option Kraken.RISCV.Reg)
    (h3 : sh₁.imems.get 3 = sh₂.imems.get 3 ∧ sh₁.extMem = sh₂.extMem ∧ sh₁.filter = sh₂.filter) :
    match execBioDatapathOp 3 sh₁ er pc32 op sz rd?,
          execBioDatapathOp 3 sh₂ er pc32 op sz rd? with
    | none, none => True
    | some (n1, w1, a₁), some (n2, w2, a₂) =>
      n1 = n2 ∧ w1 = w2 ∧
      (a₁.imems.get 3 = a₂.imems.get 3 ∧ a₁.extMem = a₂.extMem ∧ a₁.filter = a₂.filter) ∧
      (∀ o : CoreId, o ≠ 3 → a₁.imems.get o = sh₁.imems.get o) ∧
      a₁.fifos = sh₁.fifos ∧ a₁.eventBits = sh₁.eventBits ∧ a₁.fifoEvents = sh₁.fifoEvents ∧
      a₁.gpio = sh₁.gpio ∧ a₁.irqCfg = sh₁.irqCfg
    | _, _ => False := by
  unfold execBioDatapathOp
  dsimp only
  letI : Kraken.Labels := ⟨fun _ => none⟩
  let nextPc32 : BitVec 32 := (pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32
  let p : Std.Rco Int64 :=
    ⟨Int64.ofBitVec (pc32.zeroExtend 64), Int64.ofBitVec (nextPc32.zeroExtend 64)⟩
  generalize Kraken.RISCV.Operation.interp Kraken.RISCV.Config.rv32imc op p _ _ _ = eff
  have hE := evalBioEffects_eq3 eff sh₁ sh₂ h3
  cases h1 : evalBioEffects 3 sh₁ eff <;> cases h2 : evalBioEffects 3 sh₂ eff <;>
    simp only [h1, h2] at hE
  · unfold execMisalignedFallback
    cases op with
    | LH _ src | LHU _ src | LW _ src =>
      exact ⟨rfl, by simp [bioReadHalf, sh3Eq_readWord h3], h3, fun _ _ => rfl, rfl, rfl, rfl,
        rfl, rfl⟩
    | SH _ dst | SW _ dst =>
      have hw := sh3Eq_writeMasked h3 (dst.eval er p)
      exact ⟨rfl, rfl, (hw _ _).1, (hw _ _).2.1, (hw _ _).2.2.1, (hw _ _).2.2.2.1,
        (hw _ _).2.2.2.2.1, (hw _ _).2.2.2.2.2.1, (hw _ _).2.2.2.2.2.2⟩
    | _ => trivial
  · exact ⟨by rw [hE.1], by rw [hE.1], hE.2.1, hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2.1,
      hE.2.2.2.2.2.1, hE.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2⟩

private theorem dmaCore3ConfinedAt_of_eq3 {s₁ s₂ : BioSystem} (h3 : DmaStateEq3 s₁ s₂)
    (hconf : DmaCore3ConfinedAt (s₁.cores.get 3) s₁.shared) :
    DmaCore3ConfinedAt (s₂.cores.get 3) s₂.shared := by
  rw [← h3.1]
  unfold DmaCore3ConfinedAt at hconf ⊢
  cases ht : (s₁.cores.get 3).trapped with
  | true => trivial
  | false =>
    simp only [ht, Bool.false_eq_true, ↓reduceIte] at hconf ⊢
    cases hpw : (s₁.cores.get 3).pendingWb with
    | some _ => simpa [hpw] using hconf
    | none =>
      simp only [hpw] at hconf ⊢
      have hR := sh3Eq_readWord ⟨h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2⟩
      simp only [bioFetchHalf, bioFetchWord32, bioReadHalf, hR] at hconf ⊢
      exact hconf

private theorem firstEmptyFifo_zero (sh : BioSharedState) : firstEmptyFifo sh 0#4 = none := by
  unfold firstEmptyFifo
  simp

private theorem opMemAddr_eval_eq_of_pure (op : Kraken.RISCV.Operation)
    (er₁ er₂ : Kraken.RISCV.RegFile 32) (p : Std.Rco Int64) :
    letI : Kraken.Labels := ⟨fun _ => none⟩
    (∀ r : Kraken.RISCV.Reg, r.toNat < 16 → er₁.get r = er₂.get r) →
    opUsesOnlyRv32eRegs op = true →
    (match op with
     | .LB _ m | .LH _ m | .LW _ m | .LBU _ m | .LHU _ m
     | .SB _ m | .SH _ m | .SW _ m => some (m.eval er₁ p)
     | _ => none) =
    (match op with
     | .LB _ m | .LH _ m | .LW _ m | .LBU _ m | .LHU _ m
     | .SB _ m | .SH _ m | .SW _ m => some (m.eval er₂ p)
     | _ => none) := by
  intro hLt16 hopP
  cases op <;> try rfl
  all_goals
    rename_i _ me
    have hlt : me.base.toNat < 16 := by
      unfold opUsesOnlyRv32eRegs at hopP
      simp only [opSrcRegs, Bool.and_eq_true, decide_eq_true_eq] at hopP
      first | exact hopP.1.2 | exact hopP.2
    cases me
    simp [Kraken.RISCV.MemExpr.eval, hLt16 _ hlt]

private theorem applyDeviceWrite_eq3 (c0 : BioCoreState) (a₁ a₂ : BioSharedState)
    (rd : Kraken.RISCV.Reg) (w : BitVec 32)
    (hok : rd ≠ .x16 ∧ rd ≠ .x17 ∧ rd ≠ .x18 ∧ rd ≠ .x19 ∧
      rd ≠ .x21 ∧ rd ≠ .x22 ∧ rd ≠ .x23 ∧ rd ≠ .x24 ∧ rd ≠ .x25 ∧
      rd ≠ .x28 ∧ rd ≠ .x29) :
    (applyDeviceWrite c0 a₁ rd w).1 = (applyDeviceWrite c0 a₂ rd w).1 ∧
    (applyDeviceWrite c0 a₁ rd w).2 = a₁ ∧ (applyDeviceWrite c0 a₂ rd w).2 = a₂ := by
  cases rd <;> dsimp only [applyDeviceWrite] <;>
    first | exact ⟨rfl, rfl, rfl⟩ | exact absurd rfl hok.1 | exact absurd rfl hok.2.1 |
      exact absurd rfl hok.2.2.1 | exact absurd rfl hok.2.2.2.1 |
      exact absurd rfl hok.2.2.2.2.1 | exact absurd rfl hok.2.2.2.2.2.1 |
      exact absurd rfl hok.2.2.2.2.2.2.1 | exact absurd rfl hok.2.2.2.2.2.2.2.1 |
      exact absurd rfl hok.2.2.2.2.2.2.2.2.1 | exact absurd rfl hok.2.2.2.2.2.2.2.2.2.1 |
      exact absurd rfl hok.2.2.2.2.2.2.2.2.2.2

private theorem popMaskedFifos_zero (sh : BioSharedState) : popMaskedFifos sh 0#4 = sh := by
  cases sh with
  | mk f _ _ _ _ _ _ _ =>
    cases f
    rfl

private theorem stepCoreCleanOp_eq_dp_of_pure (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (op : Kraken.RISCV.Operation) (sz : Nat)
    (hopP : opUsesOnlyRv32eRegs op = true) :
    stepCoreCleanOp 3 c sh env op sz =
      match execBioDatapathOp 3 sh c.regs.toRegFile (c.pc &&& ~~~1#32) op sz (opArchRd op) with
      | none => ({ c with trapped := true }, sh, .trapped)
      | some (nextPc, wdata?, sh') =>
        match opArchRd op, wdata? with
        | some rd, some wdata =>
          let (c', sh'') := applyDeviceWrite c sh' rd wdata
          ({ c' with pc := nextPc }, sh'', .stepped)
        | _, _ => ({ c with pc := nextPc }, sh', .stepped) := by
  have hZ1 : ∀ r : Kraken.RISCV.Reg, r.toNat < 16 → fifoMaskOfReg r = 0#4 :=
    fun r hr => by cases r <;> first | rfl | exact absurd hr (by decide)
  have hZ2 : ∀ r : Kraken.RISCV.Reg, r.toNat < 16 → (r == .x30) = false :=
    fun r hr => by cases r <;> first | rfl | exact absurd hr (by decide)
  have hopP' := hopP
  unfold opUsesOnlyRv32eRegs at hopP'
  simp only [Bool.and_eq_true] at hopP'
  have hArchF : archFifoRdMask op = 0#4 := by
    unfold archFifoRdMask
    cases hs1 : (opSrcRegs op).1 <;> cases hs2 : (opSrcRegs op).2 <;>
      simp only [hs1, hs2, decide_eq_true_eq] at hopP' ⊢ <;>
      simp [hZ1, hopP']
  have hArchE : archEventRd op = false := by
    unfold archEventRd
    cases hs1 : (opSrcRegs op).1 <;> cases hs2 : (opSrcRegs op).2 <;>
      simp only [hs1, hs2, decide_eq_true_eq] at hopP' ⊢ <;>
      simp [hZ2, hopP']
  have hEr : archEvalRegs 3 c sh env op = c.regs.toRegFile := by
    unfold archEvalRegs
    cases hs1 : (opSrcRegs op).1 <;> cases hs2 : (opSrcRegs op).2 <;>
      simp only [hs1, hs2, decide_eq_true_eq] at hopP' ⊢
    · simp [Nat.not_le.mpr hopP'.2]
    · simp [Nat.not_le.mpr hopP'.1.2]
    · simp [Nat.not_le.mpr hopP'.1.2, Nat.not_le.mpr hopP'.2]
  unfold stepCoreCleanOp
  rw [show checkArchReadBlock c sh op = none by
        simp [checkArchReadBlock, hArchF, firstEmptyFifo_zero, hArchE],
      hArchF, popMaskedFifos_zero, hEr]
  dsimp only
  cases execBioDatapathOp 3 sh c.regs.toRegFile (c.pc &&& ~~~1#32) op sz (opArchRd op) with
  | none => rfl
  | some p =>
    rcases p with ⟨nextPc, wdata?, sh'⟩
    cases hrd : opArchRd op with
    | none => rfl
    | some rd =>
      cases wdata? with
      | none => rfl
      | some wdata =>
        have hrdLt : rd.toNat < 16 := by
          rw [hrd] at hopP'
          simpa using hopP'.1.1
        have hCwb : checkWriteBlock sh' env rd = none := by
          cases rd <;> first | rfl | exact absurd hrdLt (by decide)
        simp [hCwb]

/-- **Core `3` DMA-Mailbox Confinement Theorem (`stepCore_dma3_confined`):**
Whenever `DmaStateEq3 s₁ s₂` and `DmaCore3ConfinedAt (s₁.cores.get 3) s₁.shared`, executing
`.coreStep 3 clk` produces identical `StepStatus` and `bioBdmaObs`, preserves `DmaStateEq3`,
and leaves ALL of Cluster `012` (`DmaStateEq012`, including ALL 4 FIFOs `0..3`!),
`quantumEpoch`, `gpio`, and `irqCfg` untouched on `s₁`! -/
theorem stepCore_dma3_confined {s₁ s₂ : BioSystem} (clk : BitVec 30) (h3 : DmaStateEq3 s₁ s₂)
    (hconf : DmaCore3ConfinedAt (s₁.cores.get 3) s₁.shared) :
    let r₁ := stepSystem s₁ (.coreStep 3 clk)
    let r₂ := stepSystem s₂ (.coreStep 3 clk)
    r₁.2 = r₂.2 ∧
    bioBdmaObs 3 s₁ clk = bioBdmaObs 3 s₂ clk ∧
    DmaStateEq3 r₁.1 r₂.1 ∧
    DmaStateEq012 s₁ r₁.1 ∧
    r₁.1.quantumEpoch = s₁.quantumEpoch ∧
    r₁.1.shared.gpio = s₁.shared.gpio ∧
    r₁.1.shared.irqCfg = s₁.shared.irqCfg := by
  have hEnEq : s₁.coreEnabled.get 3 = s₂.coreEnabled.get 3 := h3.2.1
  cases hen1 : s₁.coreEnabled.get 3 with
  | false =>
    have hen2 : s₂.coreEnabled.get 3 = false := hEnEq.symm.trans hen1
    simp [stepSystem, bioBdmaObs, bioCoreObs, hen1, hen2, h3.1, h3, DmaStateEq012.refl]
  | true =>
    have hen2 : s₂.coreEnabled.get 3 = true := hEnEq.symm.trans hen1
    let env : BioCoreEnv := { quantum := false, clkCount := clk }
    let c := s₁.cores.get 3
    have hcEq : s₂.cores.get 3 = c := h3.1.symm
    have hSh3 : s₁.shared.imems.get 3 = s₂.shared.imems.get 3 ∧
        s₁.shared.extMem = s₂.shared.extMem ∧ s₁.shared.filter = s₂.shared.filter :=
      ⟨h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2⟩
    have hCwSafe : ∀ (a₁ a₂ : BioSharedState) (rd : Kraken.RISCV.Reg),
        rd ≠ .x16 → rd ≠ .x17 → rd ≠ .x18 → rd ≠ .x19 →
        checkWriteBlock a₁ env rd = checkWriteBlock a₂ env rd := fun _ _ rd h16 h17 h18 h19 => by
      cases rd <;> first | rfl | exact absurd rfl h16 | exact absurd rfl h17 |
        exact absurd rfl h18 | exact absurd rfl h19
    suffices hCore :
        let p₁ := stepCore 3 c s₁.shared env
        let p₂ := stepCore 3 c s₂.shared env
        p₁.1 = p₂.1 ∧ p₁.2.2 = p₂.2.2 ∧
        bioStepMemAddr? 3 c s₁.shared env = bioStepMemAddr? 3 c s₂.shared env ∧
        (p₁.2.1.imems.get 3 = p₂.2.1.imems.get 3 ∧ p₁.2.1.extMem = p₂.2.1.extMem ∧
         p₁.2.1.filter = p₂.2.1.filter) ∧
        (∀ o : CoreId, o ≠ 3 → p₁.2.1.imems.get o = s₁.shared.imems.get o) ∧
        p₁.2.1.fifos = s₁.shared.fifos ∧ p₁.2.1.eventBits = s₁.shared.eventBits ∧
        p₁.2.1.fifoEvents = s₁.shared.fifoEvents ∧ p₁.2.1.gpio = s₁.shared.gpio ∧
        p₁.2.1.irqCfg = s₁.shared.irqCfg by
      dsimp only
      simp only [stepSystem, bioBdmaObs, bioCoreObs, hen1, hen2, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, hcEq]
      refine ⟨congrArg some hCore.2.1, ?_, ?_, ?_, trivial, hCore.2.2.2.2.2.2.2.2.1,
        hCore.2.2.2.2.2.2.2.2.2⟩
      · rw [hCore.2.2.1, hCore.2.1, h3.2.2.2.2]
      · exact ⟨by simpa [Vec4.get_set_same] using hCore.1, h3.2.1, hCore.2.2.2.1.1,
          hCore.2.2.2.1.2.1, hCore.2.2.2.1.2.2⟩
      · exact ⟨fun o ho => (Vec4.get_set_of_ne _ (Ne.symm ho) _).symm, fun _ _ => rfl,
          fun o ho => (hCore.2.2.2.2.1 o ho).symm, hCore.2.2.2.2.2.1.symm,
          hCore.2.2.2.2.2.2.1.symm, hCore.2.2.2.2.2.2.2.1.symm⟩
    change DmaCore3ConfinedAt c s₁.shared at hconf
    unfold DmaCore3ConfinedAt at hconf
    cases ht : c.trapped with
    | true =>
      dsimp only
      simp [stepCore, bioStepMemAddr?, ht, hSh3]
    | false =>
      simp only [ht, Bool.false_eq_true, ↓reduceIte] at hconf
      cases hpw : c.pendingWb with
      | some wb =>
        simp only [hpw] at hconf
        have hCw := hCwSafe s₁.shared s₂.shared wb.rd hconf.1 hconf.2.1 hconf.2.2.1 hconf.2.2.2.1
        have hDw := applyDeviceWrite_eq3 c s₁.shared s₂.shared wb.rd wb.wdata hconf
        dsimp only
        simp only [stepCore, bioStepMemAddr?, ht, Bool.false_eq_true, ↓reduceIte, hpw, hCw]
        cases checkWriteBlock s₂.shared env wb.rd with
        | some _ => simp [hSh3]
        | none =>
          rw [hDw.1, hDw.2.1, hDw.2.2]
          simp [hSh3]
      | none =>
        simp only [hpw] at hconf
        have hF1 : bioFetchHalf 3 s₁.shared (c.pc &&& ~~~1#32) =
            bioFetchHalf 3 s₂.shared (c.pc &&& ~~~1#32) := by
          simp [bioFetchHalf, bioReadHalf, sh3Eq_readWord hSh3]
        have hF2 : bioFetchWord32 3 s₁.shared (c.pc &&& ~~~1#32) =
            bioFetchWord32 3 s₂.shared (c.pc &&& ~~~1#32) := by
          simp [bioFetchWord32, bioReadHalf, sh3Eq_readWord hSh3]
        cases hdec : bioDecode (bioFetchHalf 3 s₁.shared (c.pc &&& ~~~1#32))
            (bioFetchWord32 3 s₁.shared (c.pc &&& ~~~1#32)) with
        | none =>
          have hdec2 : bioDecode (bioFetchHalf 3 s₂.shared (c.pc &&& ~~~1#32))
              (bioFetchWord32 3 s₂.shared (c.pc &&& ~~~1#32)) = none := by rwa [← hF1, ← hF2]
          dsimp only [stepCore, bioStepMemAddr?]
          rw [ht, hpw, hdec, hdec2]
          simp [hSh3]
        | some d =>
          have hdec2 : bioDecode (bioFetchHalf 3 s₂.shared (c.pc &&& ~~~1#32))
              (bioFetchWord32 3 s₂.shared (c.pc &&& ~~~1#32)) = some d := by rwa [← hF1, ← hF2]
          simp only [hdec] at hconf
          rcases hconf with ⟨hm, hNoEvRd, hrdOk, hPureOrRaddr⟩
          have hRbEq : checkReadBlock c s₁.shared env d = checkReadBlock c s₂.shared env d := by
            simp [checkReadBlock, hm, firstEmptyFifo_zero, hNoEvRd]
          rcases hPureOrRaddr with hPure | ⟨hr1, hr2⟩
          · -- Pure RV32E+C+Zmmul case: reduce via `stepCore_eq_clean_of_wellFormed`!
            have hwf : bioWellFormedInstr d = true := isPureRv32eBioInstr_implies_wellFormed hPure
            have hopP : opUsesOnlyRv32eRegs d.instr.op = true := ((Bool.and_eq_true _ _).mp hPure).2
            rw [stepCore_eq_clean_of_wellFormed 3 c s₁.shared env ht hpw hdec hwf,
                stepCore_eq_clean_of_wellFormed 3 c s₂.shared env ht hpw hdec2 hwf,
                stepCoreCleanOp_eq_dp_of_pure c s₁.shared env d.instr.op d.size hopP,
                stepCoreCleanOp_eq_dp_of_pure c s₂.shared env d.instr.op d.size hopP]
            have hMemEq :
                bioStepMemAddr? 3 c s₁.shared env = bioStepMemAddr? 3 c s₂.shared env := by
              unfold bioStepMemAddr?
              simp only [ht, Bool.false_eq_true, ↓reduceIte, hpw, hdec, hdec2, hRbEq]
              cases checkReadBlock c s₂.shared env d with
              | some _ => rfl
              | none =>
                dsimp only
                refine opMemAddr_eval_eq_of_pure d.instr.op _ _ _ (fun r hr => ?_) hopP
                have hBase : ∀ sh, (buildKrakenEvalRegs 3 c sh env d).get r = c.regs.get r :=
                  fun sh => by
                    unfold buildKrakenEvalRegs
                    dsimp only
                    have hne : ∀ x : Kraken.RISCV.Reg, x.toNat ≥ 16 → x ≠ r := fun x hx h => by
                      subst h
                      omega
                    split <;>
                      try rw [Kraken.RISCV.RegFile.get_set_of_ne _ (hne _ ‹_›)]
                    all_goals
                      split <;>
                        try rw [Kraken.RISCV.RegFile.get_set_of_ne _ (hne _ ‹_›)]
                    all_goals exact BioRegs.toRegFile_get_lt16 _ hr
                rw [hBase, hBase]
            have hDp := execBioDatapathOp_eq3 s₁.shared s₂.shared c.regs.toRegFile
              (c.pc &&& ~~~1#32) d.instr.op d.size (opArchRd d.instr.op) hSh3
            cases hdp1 : execBioDatapathOp 3 s₁.shared c.regs.toRegFile (c.pc &&& ~~~1#32)
                d.instr.op d.size (opArchRd d.instr.op) <;>
            cases hdp2 : execBioDatapathOp 3 s₂.shared c.regs.toRegFile (c.pc &&& ~~~1#32)
                d.instr.op d.size (opArchRd d.instr.op) <;>
              simp only [hdp1, hdp2] at hDp
            · exact ⟨rfl, rfl, hMemEq, hSh3, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩
            · rename_i p1 p2
              rcases p1 with ⟨n1, w1, a₁⟩
              rcases p2 with ⟨n2, w2, a₂⟩
              rcases hDp with ⟨rfl, rfl, h3', ho', hf', he', hfe', hg', hi'⟩
              cases hrd : opArchRd d.instr.op with
              | none => exact ⟨rfl, rfl, hMemEq, h3', ho', hf', he', hfe', hg', hi'⟩
              | some rd =>
                have hrdLt : rd.toNat < 16 := by
                  unfold opUsesOnlyRv32eRegs at hopP
                  rw [hrd] at hopP
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hopP
                  exact hopP.1.1
                have hSafe : rd ≠ .x16 ∧ rd ≠ .x17 ∧ rd ≠ .x18 ∧ rd ≠ .x19 ∧
                    rd ≠ .x21 ∧ rd ≠ .x22 ∧ rd ≠ .x23 ∧ rd ≠ .x24 ∧ rd ≠ .x25 ∧
                    rd ≠ .x28 ∧ rd ≠ .x29 := by
                  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                    exact fun h => by
                      subst h
                      exact absurd hrdLt (by decide)
                cases w1 with
                | none => exact ⟨rfl, rfl, hMemEq, h3', ho', hf', he', hfe', hg', hi'⟩
                | some wdata =>
                  have hDw := applyDeviceWrite_eq3 c a₁ a₂ rd wdata hSafe
                  dsimp only
                  rw [hDw.1, hDw.2.1, hDw.2.2]
                  exact ⟨rfl, rfl, hMemEq, h3', ho', hf', he', hfe', hg', hi'⟩
          · -- Explicit `raddr1/raddr2 ∉ {x16..19, x21, x30}` case (includes `c.mv rd, x31`)
            have hErEq : buildKrakenEvalRegs 3 c s₁.shared env d =
                buildKrakenEvalRegs 3 c s₂.shared env d := by
              have hRd : ∀ r : Kraken.RISCV.Reg,
                  (r ≠ .x16 ∧ r ≠ .x17 ∧ r ≠ .x18 ∧ r ≠ .x19 ∧ r ≠ .x21 ∧ r ≠ .x30) →
                  readBioReg 3 c s₁.shared env r = readBioReg 3 c s₂.shared env r :=
                fun r h => by
                  cases r <;> dsimp only [readBioReg] <;>
                    first | exact absurd rfl h.1 | exact absurd rfl h.2.1 |
                      exact absurd rfl h.2.2.1 | exact absurd rfl h.2.2.2.1 |
                      exact absurd rfl h.2.2.2.2.1 | exact absurd rfl h.2.2.2.2.2 | rfl
              unfold buildKrakenEvalRegs
              simp only [hRd d.raddr1 hr1, hRd d.raddr2 hr2]
            dsimp only
            simp only [stepCore, bioStepMemAddr?, ht, Bool.false_eq_true, ↓reduceIte, hpw, hdec,
              hdec2, hRbEq]
            cases checkReadBlock c s₂.shared env d with
            | some _ => simp [hSh3]
            | none =>
              rw [hErEq, hm, popMaskedFifos_zero, popMaskedFifos_zero]
              have hDp := execBioDatapathOp_eq3 s₁.shared s₂.shared
                (buildKrakenEvalRegs 3 c s₂.shared env d) (c.pc &&& ~~~1#32) d.instr.op d.size
                d.rd hSh3
              change match execBioDatapath 3 s₁.shared _ _ d, execBioDatapath 3 s₂.shared _ _ d with
                | none, none => True
                | some (n1, w1, a₁), some (n2, w2, a₂) => _
                | _, _ => False at hDp
              cases hdp1 : execBioDatapath 3 s₁.shared (buildKrakenEvalRegs 3 c s₂.shared env d)
                  (c.pc &&& ~~~1#32) d <;>
              cases hdp2 : execBioDatapath 3 s₂.shared (buildKrakenEvalRegs 3 c s₂.shared env d)
                  (c.pc &&& ~~~1#32) d <;>
                simp only [hdp1, hdp2] at hDp
              · simp [hSh3]
              · rename_i p1 p2
                rcases p1 with ⟨n1, w1, a₁⟩
                rcases p2 with ⟨n2, w2, a₂⟩
                rcases hDp with ⟨rfl, rfl, h3', ho', hf', he', hfe', hg', hi'⟩
                cases hrd : d.rd with
                | none => exact ⟨rfl, rfl, rfl, h3', ho', hf', he', hfe', hg', hi'⟩
                | some rd =>
                  have hSafe := hrdOk rd hrd
                  cases w1 with
                  | none => exact ⟨rfl, rfl, rfl, h3', ho', hf', he', hfe', hg', hi'⟩
                  | some wdata =>
                    have hCw := hCwSafe a₁ a₂ rd hSafe.1 hSafe.2.1 hSafe.2.2.1 hSafe.2.2.2.1
                    have hDw := applyDeviceWrite_eq3 c a₁ a₂ rd wdata hSafe
                    dsimp only
                    rw [hCw]
                    cases checkWriteBlock a₂ env rd with
                    | none =>
                      rw [hDw.1, hDw.2.1, hDw.2.2]
                      exact ⟨rfl, rfl, rfl, h3', ho', hf', he', hfe', hg', hi'⟩
                    | some _ =>
                      cases hasSideEffectOrVolatileRead d with
                      | false => simp [hSh3]
                      | true => exact ⟨rfl, rfl, rfl, h3', ho', hf', he', hfe', hg', hi'⟩

theorem stepSystem_dmaEvent012_frame_congr {en3 : Bool} {s₁ s₂ : BioSystem} {ev : BioEvent}
    (hev : isDmaEvent012 en3 ev = true) (h012 : DmaStateEq012 s₁ s₂)
    (hen3 : s₁.coreEnabled.get 3 = en3)
    (hconf : ∀ cid clk, ev = .coreStep cid clk → Dma012StepConfined cid s₁) :
    let r₁ := stepSystem s₁ ev
    let r₂ := stepSystem s₂ ev
    DmaStateEq012 r₁.1 r₂.1 ∧ DmaStateEq3 s₁ r₁.1 ∧
    r₁.1.coreEnabled.get 3 = en3 ∧
    r₁.1.quantumEpoch = s₁.quantumEpoch ∧
    r₁.1.shared.gpio = s₁.shared.gpio ∧
    r₁.1.shared.irqCfg = s₁.shared.irqCfg := by
  cases ev with
  | coreStep cid clk =>
    have h1 := hconf cid clk rfl s₁ clk (.refl s₁)
    have h2 := hconf cid clk rfl s₂ clk h012
    exact ⟨h2.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.1.2.1.symm.trans hen3,
      h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2⟩
  | host act =>
    cases act with
    | setCoreCtrl en restart =>
      simp only [isDmaEvent012, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hev
      rcases hev with ⟨he3, hr3⟩
      refine ⟨⟨fun c hc => ?_, fun c _ => rfl, h012.2.2.1, ?_, h012.2.2.2.2.1, h012.2.2.2.2.2⟩,
        ⟨by simp only [stepSystem, applyHostAction, Vec4.get, hr3, Bool.false_eq_true, ↓reduceIte],
         by
           change s₁.coreEnabled.get 3 = en.getLsbD 3
           exact hen3.trans he3.symm,
         rfl, rfl, rfl⟩,
        by simp only [stepSystem, applyHostAction, Vec4.get, he3], rfl, rfl, rfl⟩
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
      · simp only [stepSystem, applyHostAction, h012.2.2.2.1]
    | writeImem cid _ _ | loadImem cid _ _ =>
      have hc3 : cid ≠ 3 := by simpa [isDmaEvent012] using hev
      have heEq : s₁.coreEnabled.get cid = s₂.coreEnabled.get cid := h012.2.1 cid hc3
      cases hen : s₁.coreEnabled.get cid with
      | true =>
        have hen2 : s₂.coreEnabled.get cid = true := heEq.symm.trans hen
        simp [stepSystem, applyHostAction, hen, hen2, h012, DmaStateEq3.refl, hen3]
      | false =>
        have hen2 : s₂.coreEnabled.get cid = false := heEq.symm.trans hen
        simp only [stepSystem, applyHostAction, hen, hen2, Bool.false_eq_true, ↓reduceIte]
        refine ⟨⟨h012.1, h012.2.1, fun o ho => ?_, h012.2.2.2.1, h012.2.2.2.2.1, h012.2.2.2.2.2⟩,
          ⟨rfl, rfl, (Vec4.get_set_of_ne _ hc3 _).symm, rfl, rfl⟩,
          hen3, trivial, trivial, trivial⟩
        by_cases hoc : o = cid
        · subst hoc
          simp [Vec4.get_set_same, h012.2.2.1 o hc3]
        · simp [Vec4.get_set_of_ne _ (Ne.symm hoc), h012.2.2.1 o ho]
    | pushFifo _ _ | popFifo _ | clearFifos _ | setEvents _ | clearEvents _ | configFifoEvents _ =>
      exact ⟨⟨h012.1, h012.2.1, h012.2.2.1, by simp [stepSystem, applyHostAction, h012.2.2.2.1],
        by simp [stepSystem, applyHostAction, h012.2.2.2.2.1],
        by simp [stepSystem, applyHostAction, h012.2.2.2.2.2]⟩,
        DmaStateEq3.refl s₁, hen3, rfl, rfl, rfl⟩
    | _ => simp [isDmaEvent012] at hev
  | _ => simp [isDmaEvent012] at hev

theorem stepSystem_dmaEvent3_frame_congr {s₁ s₂ : BioSystem} {ev : BioEvent}
    (hev : isDmaEvent3 ev = true) (h3 : DmaStateEq3 s₁ s₂)
    (hconf : ∀ clk, ev = .coreStep 3 clk → DmaCore3ConfinedAt (s₁.cores.get 3) s₁.shared) :
    let r₁ := stepSystem s₁ ev
    let r₂ := stepSystem s₂ ev
    DmaStateEq3 r₁.1 r₂.1 ∧ DmaStateEq012 s₁ r₁.1 ∧
    r₁.1.coreEnabled.get 3 = s₁.coreEnabled.get 3 ∧
    r₁.1.quantumEpoch = s₁.quantumEpoch ∧
    r₁.1.shared.gpio = s₁.shared.gpio ∧
    r₁.1.shared.irqCfg = s₁.shared.irqCfg := by
  cases ev with
  | coreStep cid clk =>
    have hc3 : cid = 3 := by simpa [isDmaEvent3] using hev
    subst hc3
    obtain ⟨_, _, hEq3', hFr012, hQe, hGp, hIq⟩ :=
      stepCore_dma3_confined clk h3 (hconf clk rfl)
    exact ⟨hEq3', hFr012, by cases hen : s₁.coreEnabled.get 3 <;> simp [stepSystem, hen],
      hQe, hGp, hIq⟩
  | host act =>
    cases act with
    | writeExtWord a w =>
      exact ⟨⟨h3.1, h3.2.1, h3.2.2.1, by simp [stepSystem, applyHostAction, h3.2.2.2.1],
        h3.2.2.2.2⟩, DmaStateEq012.refl s₁, rfl, rfl, rfl, rfl⟩
    | configFilter cfg =>
      exact ⟨⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, rfl⟩, DmaStateEq012.refl s₁, rfl, rfl, rfl, rfl⟩
    | writeImem cid _ _ | loadImem cid _ _ =>
      have hc3 : cid = 3 := by simpa [isDmaEvent3] using hev
      subst hc3
      cases hen : s₁.coreEnabled.get 3 with
      | true =>
        have hen2 : s₂.coreEnabled.get 3 = true := h3.2.1.symm.trans hen
        simp [stepSystem, applyHostAction, hen, hen2, h3, DmaStateEq012.refl]
      | false =>
        have hen2 : s₂.coreEnabled.get 3 = false := h3.2.1.symm.trans hen
        simp only [stepSystem, applyHostAction, hen, hen2, Bool.false_eq_true, ↓reduceIte]
        exact ⟨⟨h3.1, h3.2.1, by simp [Vec4.get_set_same, h3.2.2.1], h3.2.2.2.1, h3.2.2.2.2⟩,
          ⟨fun _ _ => rfl, fun _ _ => rfl,
           fun o ho => (Vec4.get_set_of_ne _ ho.symm _).symm, rfl, rfl, rfl⟩,
          trivial, trivial, trivial, trivial⟩
    | _ => simp [isDmaEvent3] at hev
  | _ => simp [isDmaEvent3] at hev

/-- **Exact Single-Step `3+1` Commutation (`dma3Plus1_step_commute`):**
Any confined Cluster `012` event `ev012` commutes with any confined Cluster `3` event `ev3`
producing bit-for-bit identical `BioSystem` post-states! -/
theorem dma3Plus1_step_commute {en3 : Bool} (s : BioSystem) (ev012 ev3 : BioEvent)
    (h1 : isDmaEvent012 en3 ev012 = true) (h3 : isDmaEvent3 ev3 = true)
    (hen3 : s.coreEnabled.get 3 = en3)
    (hc012 : ∀ cid clk, ev012 = .coreStep cid clk → Dma012StepConfined cid s)
    (hc3 : ∀ clk, ev3 = .coreStep 3 clk → DmaCore3ConfinedAt (s.cores.get 3) s.shared) :
    (stepSystem (stepSystem s ev012).1 ev3).1 = (stepSystem (stepSystem s ev3).1 ev012).1 := by
  let sA := (stepSystem s ev012).1
  let sB := (stepSystem s ev3).1
  obtain ⟨_, hA_fr3, _, hA_qe, hA_gp, hA_iq⟩ :=
    stepSystem_dmaEvent012_frame_congr h1 (.refl s) hen3 hc012
  obtain ⟨_, hB_fr012, hB_en3, hB_qe, hB_gp, hB_iq⟩ :=
    stepSystem_dmaEvent3_frame_congr h3 (.refl s) hc3
  have hc3A : ∀ clk, ev3 = .coreStep 3 clk → DmaCore3ConfinedAt (sA.cores.get 3) sA.shared :=
    fun clk heq => dmaCore3ConfinedAt_of_eq3 hA_fr3 (hc3 clk heq)
  obtain ⟨hAB_eq3, hAB_fr012, _, hAB_qe, hAB_gp, hAB_iq⟩ :=
    stepSystem_dmaEvent3_frame_congr h3 hA_fr3.symm hc3A
  obtain ⟨hBA_eq012, hBA_fr3, _, hBA_qe, hBA_gp, hBA_iq⟩ :=
    stepSystem_dmaEvent012_frame_congr h1 hB_fr012.symm (hB_en3.trans hen3)
      (fun cid clk heq => dma012StepConfined_of_eq012 hB_fr012 (hc012 cid clk heq))
  exact bioSystem_eq_of_dmaEq012_eq3 (hAB_fr012.symm.trans hBA_eq012.symm)
    (hAB_eq3.trans hBA_fr3)
    (hAB_qe.trans (hA_qe.trans (hBA_qe.trans hB_qe).symm))
    (hAB_gp.trans (hA_gp.trans (hBA_gp.trans hB_gp).symm))
    (hAB_iq.trans (hA_iq.trans (hBA_iq.trans hB_iq).symm))

/-- Reusable BaoWeb `3+1` DMA-mailbox architectural composition specification:
packages Cluster `012` (`Inv012`, `Dma012StepConfined`, `NoQuantumAccess`) and Cluster `3`
(`Inv3`, `DmaCore3ConfinedAt`, `NoQuantumAccess`) so ANY 3-core overlay (`X25519_3Bio`,
`P256/Ecdsa3Bio`, `BaoWeb2k1p`) composes cleanly with persistent Core `3` (`Ghash`). -/
structure DmaThreePlusOneSpec (en3 : Bool) where
  Inv012          : BioSystem → Prop
  Inv3            : BioSystem → Prop
  Ev012Ok         : BioEvent → Prop
  Ev3Ok           : BioEvent → Prop
  ev012_sub       : ∀ ev, Ev012Ok ev → isDmaEvent012 en3 ev = true
  ev3_sub         : ∀ ev, Ev3Ok ev → isDmaEvent3 ev = true
  inv012_eq       : ∀ s₁ s₂, DmaStateEq012 s₁ s₂ → Inv012 s₁ → Inv012 s₂
  inv3_eq         : ∀ s₁ s₂, DmaStateEq3 s₁ s₂ → Inv3 s₁ → Inv3 s₂
  inv012_confined : ∀ s, Inv012 s → ∀ cid : CoreId, cid ≠ 3 →
    Dma012StepConfined cid s ∧
    (s.coreEnabled.get cid = true → NoQuantumAccess cid (s.cores.get cid) s.shared)
  inv3_confined   : ∀ s, Inv3 s →
    DmaCore3ConfinedAt (s.cores.get 3) s.shared ∧
    (s.coreEnabled.get 3 = true → NoQuantumAccess 3 (s.cores.get 3) s.shared)
  inv012_step     : ∀ s ev, Inv012 s → Ev012Ok ev →
    s.coreEnabled.get 3 = en3 → Inv012 (stepSystem s ev).1
  inv3_step       : ∀ s ev, Inv3 s → Ev3Ok ev → Inv3 (stepSystem s ev).1

/-- Valid interleaved event for a `DmaThreePlusOneSpec`: permitted Cluster `012` event,
permitted Cluster `3` event, or neutral (`.pinChange`, `.quantumTick`). -/
def DmaThreePlusOneSpec.IsSpecEvent {en3 : Bool} (spec : DmaThreePlusOneSpec en3)
    (ev : BioEvent) : Prop :=
  spec.Ev012Ok ev ∨ spec.Ev3Ok ev ∨ isEventNeutral ev = true

theorem DmaThreePlusOneSpec.isSpecEvent_to_dma3Plus1 {en3 : Bool}
    (spec : DmaThreePlusOneSpec en3) {ev : BioEvent} (h : spec.IsSpecEvent ev) :
    IsDmaEvent3Plus1 en3 ev :=
  h.elim (fun h1 => Or.inl (spec.ev012_sub ev h1))
    (fun h23 => h23.elim (fun h2 => Or.inr (Or.inl (spec.ev3_sub ev h2)))
      (fun hN => Or.inr (Or.inr hN)))

theorem stepSystem_dmaNeutral_frame {en3 : Bool} (spec : DmaThreePlusOneSpec en3)
    {s : BioSystem} {ev : BioEvent} (hN : isEventNeutral ev = true)
    (hi0 : spec.Inv012 s) (hi3 : spec.Inv3 s) :
    DmaStateEq012 s (stepSystem s ev).1 ∧ DmaStateEq3 s (stepSystem s ev).1 := by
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
  exact ⟨dmaStateEq012_of_viewEq hView, dmaStateEq3_of_viewEq hView⟩

/-- **Trace-Level `3+1` DMA-Mailbox Projection Theorem (`dma3Plus1_trace_projection`):**
Under ANY interleaved `IsDmaEvent3Plus1 en3` trace `evs`:
1. The final state agrees on Cluster `012` with running `projectDma012 en3 evs` alone,
2. The final state agrees on Cluster `3` with running `projectDma3 evs` alone,
3. Both invariants `Inv012` and `Inv3` and `coreEnabled[3] = en3` are preserved. -/
theorem dma3Plus1_trace_projection {en3 : Bool} (spec : DmaThreePlusOneSpec en3)
    (sys0 : BioSystem) (evs : List BioEvent)
    (hI0 : spec.Inv012 sys0) (hI3 : spec.Inv3 sys0)
    (hen3 : sys0.coreEnabled.get 3 = en3)
    (hevs : ∀ ev ∈ evs, spec.IsSpecEvent ev) :
    let sf := runTrace sys0 evs
    DmaStateEq012 sf (runTrace sys0 (projectDma012 en3 evs)) ∧
    DmaStateEq3 sf (runTrace sys0 (projectDma3 evs)) ∧
    spec.Inv012 sf ∧ spec.Inv3 sf ∧ sf.coreEnabled.get 3 = en3 := by
  suffices hGen : ∀ (es : List BioEvent) (s s012 s3 : BioSystem),
      (∀ ev ∈ es, spec.IsSpecEvent ev) →
      DmaStateEq012 s s012 → DmaStateEq3 s s3 →
      spec.Inv012 s → spec.Inv3 s → s.coreEnabled.get 3 = en3 →
      DmaStateEq012 (runTrace s es) (runTrace s012 (projectDma012 en3 es)) ∧
      DmaStateEq3 (runTrace s es) (runTrace s3 (projectDma3 es)) ∧
      spec.Inv012 (runTrace s es) ∧ spec.Inv3 (runTrace s es) ∧
      (runTrace s es).coreEnabled.get 3 = en3 from
    hGen evs sys0 sys0 sys0 hevs (.refl sys0) (.refl sys0) hI0 hI3 hen3
  intro es
  induction es with
  | nil =>
    intro _ _ _ _ h012 h3 hi0 hi3 he
    exact ⟨h012, h3, hi0, hi3, he⟩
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
      simpa only [runTrace, List.foldl_cons, projectDma012, projectDma3, List.filter_cons, h1,
        hNot3, ↓reduceIte, Bool.false_eq_true] using
        ih (stepSystem s ev).1 (stepSystem s012 ev).1 s3 hRest hEq012'
          (hFr3.symm.trans h3) (spec.inv012_step s ev hi0 h1ok he) (spec.inv3_eq s _ hFr3 hi3) he'
    · have h2 := spec.ev3_sub ev h2ok
      have hNot012 : isDmaEvent012 en3 ev = false :=
        Bool.eq_false_iff.mpr fun h => isDmaEvent012_isDmaEvent3_disjoint en3 ev ⟨h, h2⟩
      obtain ⟨hEq3', hFr012, he', _, _, _⟩ :=
        stepSystem_dmaEvent3_frame_congr h2 h3 fun _ _ => (spec.inv3_confined s hi3).1
      simpa only [runTrace, List.foldl_cons, projectDma012, projectDma3, List.filter_cons,
        hNot012, h2, ↓reduceIte, Bool.false_eq_true] using
        ih (stepSystem s ev).1 s012 (stepSystem s3 ev).1 hRest (hFr012.symm.trans h012)
          hEq3' (spec.inv012_eq s _ hFr012 hi0) (spec.inv3_step s ev hi3 h2ok) (he'.trans he)
    · have hNot012 : isDmaEvent012 en3 ev = false := by
        cases ev <;> simp_all [isEventNeutral, isDmaEvent012]
      have hNot3 : isDmaEvent3 ev = false := by
        cases ev <;> simp_all [isEventNeutral, isDmaEvent3]
      obtain ⟨hFr012, hFr3⟩ := stepSystem_dmaNeutral_frame spec hN hi0 hi3
      simpa only [runTrace, List.foldl_cons, projectDma012, projectDma3, List.filter_cons,
        hNot012, hNot3, Bool.false_eq_true, ↓reduceIte] using
        ih (stepSystem s ev).1 s012 s3 hRest (hFr012.symm.trans h012) (hFr3.symm.trans h3)
          (spec.inv012_eq s _ hFr012 hi0) (spec.inv3_eq s _ hFr3 hi3) (hFr3.2.1.symm.trans he)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1
