/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.CoreSpec
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems

/-!
# Zero-Kraken-TCB 4-Core Kahn Composition & Universal-Schedule Obs-CT (`Ecdh4Bio.Kahn4Engine`)

Generic 4-core Kahn Process Network composition engine over pure `BioIsa.stepSystem`
(ZERO `Kraken.RISCV.*` imports):
1. `Kahn4ObsSpec`, `Kahn4At`, `Kahn4Inv`, and `SysSyncEq`.
2. `Kahn4ObsSpec.toContract`: full `VexPerspective.BioCryptoOpContract` (arbitrary non-host
   interleaving safety, IMEM preservation, zero pre-done traps, constructive reachability,
   exact `FIFO2`/`FIFO3` output, timing-only CT).
3. `Kahn4ObsSpec.universal_obs_ct` & `Kahn4ObsSpec.universal_pc_ct`: **universal-schedule
   `(pc, memAccess, status)`** `BioObsStep` constant-time across ALL 4 cores for ALL non-host
   `IsCryptoEnvBioEvent` interleavings `evs : List BioEvent`.
4. `Kahn4ObsSpec.timing_ct_and_sram`: pairs `corePcTrace` CT with honest `qImemRam`
   observability-mux framing (`ImemRam.qImemRam_obs_irrelevant`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS

@[expose] public section

/-! ## 1. Schedule Progress, Readiness & `Kahn4ObsSpec` -/

/-- Exact retired step count per core after executing `sched`. -/
def schedProgress4 : List CoreId → Vec4 Nat → Vec4 Nat
  | [], p => p
  | cid :: rest, p => schedProgress4 rest (p.set cid (p.get cid + 1))

/-- Single-step channel readiness predicate on `BioSharedState`. -/
def bioOpReady (op : BioIoOp) (sh : BioSharedState) : Prop :=
  match op with
  | .fifoPush fid _ | .fifoPushAny fid => (sh.fifos.get fid).writable = true
  | .fifoPop fid _ => (sh.fifos.get fid).readable = true
  | .evWait mask => (mask &&& sh.aggregatedEvents) ≠ 0#32
  | _ => True

/-- Every step in `sched` retires cleanly (unblocked) from progress `p`. -/
def SchedUnblocked4 (tr : CoreId → List CoreStepSpec)
    (CommInv : Vec4 Nat → BioSharedState → Prop) :
    List CoreId → Vec4 Nat → Prop
  | [], _ => True
  | cid :: rest, p =>
    ∃ hk : p.get cid < (tr cid).length,
      (∀ sh, CommInv p sh → bioOpReady ((tr cid)[p.get cid]'hk).2.2 sh) ∧
      SchedUnblocked4 tr CommInv rest (p.set cid (p.get cid + 1))

/-- **4-Core Observable & Kahn Channel Specification (`Kahn4ObsSpec`):**
Unifies per-core `(pc, memAccess, ioOp)` traces, arbitrary-interleaving channel/event safety,
universal deadlock-freedom (`comm_progress`), and constructive reachability (`waveSched`). -/
structure Kahn4ObsSpec (Inp : Type) (imemPred : Vec4 Imem → Prop) (validInp : Inp → Prop)
    (feedInputs : Inp → BioSystem → BioSystem) (expectedOut : Inp → List (BitVec 32)) where
  coreImemOk : CoreId → Imem → Prop
  imemPred_iff : ∀ imems : Vec4 Imem,
    (∀ cid : CoreId, coreImemOk cid (imems.get cid)) ↔ imemPred imems
  feed_frame : ∀ inp bio0, validInp inp → CryptoBioReadyState 15#4 imemPred bio0 →
    (feedInputs inp bio0).cores = bio0.cores ∧
    (feedInputs inp bio0).coreEnabled = bio0.coreEnabled ∧
    (feedInputs inp bio0).shared.imems = bio0.shared.imems
  feed_sync_eq : ∀ inp₁ inp₂ bio0₁ bio0₂,
    validInp inp₁ → validInp inp₂ →
    CryptoBioReadyState 15#4 imemPred bio0₁ →
    CryptoBioReadyState 15#4 imemPred bio0₂ →
    (∀ fid : FifoId,
      ((feedInputs inp₁ bio0₁).shared.fifos.get fid).entries.length =
      ((feedInputs inp₂ bio0₂).shared.fifos.get fid).entries.length) ∧
    (feedInputs inp₁ bio0₁).shared.eventBits = (feedInputs inp₂ bio0₂).shared.eventBits ∧
    (feedInputs inp₁ bio0₁).shared.fifoEvents = (feedInputs inp₂ bio0₂).shared.fifoEvents
  pubObs : CoreId → List (BitVec 32 × Option (Bool × BitVec 32 × Nat) × BioCommKind)
  tr : Inp → CoreId → List CoreStepSpec
  tr_pubObs : ∀ inp cid, validInp inp → (tr inp cid).map CoreStepSpec.pubObs = pubObs cid
  coreAt : Inp → CoreId → Nat → BioCoreState → Imem → Prop
  coreAt_init : ∀ inp bio0 cid, validInp inp → CryptoBioReadyState 15#4 imemPred bio0 →
    coreAt inp cid 0 ((feedInputs inp bio0).cores.get cid)
      ((feedInputs inp bio0).shared.imems.get cid)
  coreAt_imem : ∀ inp cid k c im, validInp inp → k ≤ (tr inp cid).length →
    coreAt inp cid k c im → coreImemOk cid im
  coreAt_step : ∀ inp cid (k : Nat) (hk : k < (tr inp cid).length) c im sh,
    validInp inp → coreAt inp cid k c im → sh.imems.get cid = im →
    c.pc = ((tr inp cid)[k]'hk).1 ∧ c.trapped = false ∧
    bioCoreMemAccess cid c sh = ((tr inp cid)[k]'hk).2.1 ∧
    NoQuantumAccess cid c sh ∧ NoGpioAccess cid c sh ∧
    IoStepMatches cid ((tr inp cid)[k]'hk).2.2 c sh (coreAt inp cid (k + 1))
  coreAt_end : ∀ inp cid c im, validInp inp →
    coreAt inp cid (tr inp cid).length c im →
    CoreEndState cid c im
  commInv : Inp → Vec4 Nat → BioSharedState → Prop
  comm_eq : ∀ inp p sh₁ sh₂, SharedCommStateEq sh₁ sh₂ → commInv inp p sh₁ → commInv inp p sh₂
  comm_init : ∀ inp bio0, validInp inp → CryptoBioReadyState 15#4 imemPred bio0 →
    commInv inp ⟨0, 0, 0, 0⟩ (feedInputs inp bio0).shared
  comm_step : ∀ inp p sh cid (hk : p.get cid < (tr inp cid).length),
    validInp inp → commInv inp p sh →
    let p' := p.set cid (p.get cid + 1)
    match ((tr inp cid)[p.get cid]'hk).2.2 with
    | .pure | .readClk => commInv inp p' sh
    | .fifoPush fid val =>
      (sh.fifos.get fid).writable = true →
      commInv inp p' { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push val) }
    | .fifoPushAny fid =>
      (sh.fifos.get fid).writable = true →
      ∀ val, commInv inp p' { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push val) }
    | .fifoPop fid val =>
      (sh.fifos.get fid).readable = true →
      (∃ rest, (sh.fifos.get fid).entries = val :: rest) ∧
      commInv inp p' { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
    | .evSet mask => commInv inp p' { sh with eventBits := sh.eventBits ||| mask }
    | .evClr mask => commInv inp p' { sh with eventBits := sh.eventBits &&& ~~~mask }
    | .evWait mask => (mask &&& sh.aggregatedEvents) ≠ 0#32 → commInv inp p' sh
    | .halt => cid = 0 ∧ p.get 0 + 1 = (tr inp 0).length ∧ commInv inp p' sh
  comm_progress : ∀ inp p sh, validInp inp →
    (∀ cid : CoreId, p.get cid ≤ (tr inp cid).length) →
    p.get 0 < (tr inp 0).length → commInv inp p sh →
    ∃ cid : CoreId, ∃ hk : p.get cid < (tr inp cid).length,
      bioOpReady ((tr inp cid)[p.get cid]'hk).2.2 sh
  comm_done_out : ∀ inp p sh, validInp inp →
    (∀ cid : CoreId, p.get cid ≤ (tr inp cid).length) →
    p.get 0 = (tr inp 0).length → commInv inp p sh →
    (sh.fifos.get 2).entries = expectedOut inp ∧
    (expectedOut inp).length = 8 ∧
    (sh.fifos.get 3).entries.length = 1
  waveSched : List CoreId
  wave_unblocked : ∀ inp, validInp inp →
    SchedUnblocked4 (tr inp) (commInv inp) waveSched ⟨0, 0, 0, 0⟩
  wave_reaches_c0_end : (schedProgress4 waveSched ⟨0, 0, 0, 0⟩).get 0 = (pubObs 0).length

/-- Exact progress-indexed 4-core invariant over `BioSystem`. -/
def Kahn4At {Inp : Type} {imemPred : Vec4 Imem → Prop} {validInp : Inp → Prop}
    {feedInputs : Inp → BioSystem → BioSystem} {expectedOut : Inp → List (BitVec 32)}
    (spec : Kahn4ObsSpec Inp imemPred validInp feedInputs expectedOut)
    (inp : Inp) (p : Vec4 Nat) (bio : BioSystem) : Prop :=
  validInp inp ∧
  bio.coreEnabled = ⟨true, true, true, true⟩ ∧
  (∀ cid : CoreId, p.get cid ≤ (spec.tr inp cid).length) ∧
  (∀ cid : CoreId, spec.coreAt inp cid (p.get cid)
    (bio.cores.get cid) (bio.shared.imems.get cid)) ∧
  spec.commInv inp p bio.shared

/-- Existential invariant `Kahn4Inv spec inp s := ∃ p, Kahn4At spec inp p s`. -/
def Kahn4Inv {Inp : Type} {imemPred : Vec4 Imem → Prop} {validInp : Inp → Prop}
    {feedInputs : Inp → BioSystem → BioSystem} {expectedOut : Inp → List (BitVec 32)}
    (spec : Kahn4ObsSpec Inp imemPred validInp feedInputs expectedOut)
    (inp : Inp) (s : BioSystem) : Prop :=
  ∃ p, Kahn4At spec inp p s

/-- Synchronization-channel equivalence between two 4-core `BioSystem` states. -/
def SysSyncEq (s₁ s₂ : BioSystem) : Prop :=
  s₁.coreEnabled = s₂.coreEnabled ∧
  (∀ fid : FifoId,
    (s₁.shared.fifos.get fid).entries.length = (s₂.shared.fifos.get fid).entries.length) ∧
  s₁.shared.eventBits = s₂.shared.eventBits ∧
  s₁.shared.fifoEvents = s₂.shared.fifoEvents

/-! ## 2. Core-Step, Progress & Channel-Sync Lemmas -/

variable {Inp : Type} {imemPred : Vec4 Imem → Prop} {validInp : Inp → Prop}
  {feedInputs : Inp → BioSystem → BioSystem} {expectedOut : Inp → List (BitVec 32)}

theorem tr_length_eq (spec : Kahn4ObsSpec Inp imemPred validInp feedInputs expectedOut)
    {inp : Inp} (hV : validInp inp) (cid : CoreId) :
    (spec.tr inp cid).length = (spec.pubObs cid).length := by
  have h := congrArg List.length (spec.tr_pubObs inp cid hV)
  simpa using h

theorem vec4_set_get_eq {α : Type} (v : Vec4 α) (cid : CoreId) (x : α) :
    (v.set cid x).get cid = x := by
  rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> cases v <;> rfl

theorem vec4_set_get_ne {α : Type} (v : Vec4 α) {c₁ c₂ : CoreId} (hne : c₂ ≠ c₁) (x : α) :
    (v.set c₁ x).get c₂ = v.get c₂ := by
  rcases fin4_cases c₁ with rfl | rfl | rfl | rfl <;>
  rcases fin4_cases c₂ with rfl | rfl | rfl | rfl <;>
  first | exact absurd rfl hne | cases v <;> rfl

theorem vec4_set_self_eq {α : Type} (v : Vec4 α) (cid : CoreId) :
    v.set cid (v.get cid) = v := by
  rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> cases v <;> rfl

theorem kahn4At_init (spec : Kahn4ObsSpec Inp imemPred validInp feedInputs expectedOut)
    {inp : Inp} {bio0 : BioSystem} (hV : validInp inp)
    (hR : CryptoBioReadyState 15#4 imemPred bio0) :
    Kahn4At spec inp ⟨0, 0, 0, 0⟩ (feedInputs inp bio0) := by
  obtain ⟨_, hEn, _⟩ := spec.feed_frame inp bio0 hV hR
  have hEn4 : bio0.coreEnabled = ⟨true, true, true, true⟩ := by
    have h0 := hR.1 0
    have h1 := hR.1 1
    have h2 := hR.1 2
    have h3 := hR.1 3
    cases hce : bio0.coreEnabled with
    | mk b0 b1 b2 b3 =>
      rw [hce] at h0 h1 h2 h3
      dsimp only [Vec4.get] at h0 h1 h2 h3
      have hb0 : b0 = true := h0.trans (by decide)
      have hb1 : b1 = true := h1.trans (by decide)
      have hb2 : b2 = true := h2.trans (by decide)
      have hb3 : b3 = true := h3.trans (by decide)
      subst hb0 hb1 hb2 hb3
      rfl
  refine ⟨hV, hEn.trans hEn4, fun cid => ?_, fun cid => ?_, spec.comm_init inp bio0 hV hR⟩
  · rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> exact Nat.zero_le _
  · rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> exact spec.coreAt_init inp bio0 _ hV hR

theorem kahn4At_imem (spec : Kahn4ObsSpec Inp imemPred validInp feedInputs expectedOut)
    {inp : Inp} {p : Vec4 Nat} {bio : BioSystem} (h : Kahn4At spec inp p bio) :
    imemPred bio.shared.imems :=
  (spec.imemPred_iff bio.shared.imems).mp fun cid =>
    spec.coreAt_imem inp cid (p.get cid) (bio.cores.get cid) (bio.shared.imems.get cid)
      h.1 (h.2.2.1 cid) (h.2.2.2.1 cid)

theorem kahn4At_c0_trapped_iff
    (spec : Kahn4ObsSpec Inp imemPred validInp feedInputs expectedOut)
    {inp : Inp} {p : Vec4 Nat} {bio : BioSystem} (h : Kahn4At spec inp p bio) :
    (bio.cores.get 0).trapped = true ↔ p.get 0 = (spec.tr inp 0).length := by
  have hle := h.2.2.1 0
  by_cases heq : p.get 0 = (spec.tr inp 0).length
  · have hend := spec.coreAt_end inp 0 (bio.cores.get 0) (bio.shared.imems.get 0) h.1
      (heq ▸ h.2.2.2.1 0)
    simp only [CoreEndState, ↓reduceIte] at hend
    exact ⟨fun _ => heq, fun _ => hend.2⟩
  · have hlt : p.get 0 < (spec.tr inp 0).length := by omega
    have hst := spec.coreAt_step inp 0 (p.get 0) hlt (bio.cores.get 0)
      (bio.shared.imems.get 0) bio.shared h.1 (h.2.2.2.1 0) rfl
    exact ⟨fun ht => absurd (hst.2.1.symm.trans ht) (by decide), fun h0 => absurd h0 heq⟩

theorem kahn4At_other_not_trapped
    (spec : Kahn4ObsSpec Inp imemPred validInp feedInputs expectedOut)
    {inp : Inp} {p : Vec4 Nat} {bio : BioSystem} (h : Kahn4At spec inp p bio)
    {cid : CoreId} (hne : cid ≠ 0) :
    (bio.cores.get cid).trapped = false := by
  have hle := h.2.2.1 cid
  by_cases heq : p.get cid = (spec.tr inp cid).length
  · have hend := spec.coreAt_end inp cid (bio.cores.get cid) (bio.shared.imems.get cid) h.1
      (heq ▸ h.2.2.2.1 cid)
    simp only [CoreEndState, hne, ↓reduceIte] at hend
    exact hend.2.1
  · have hlt : p.get cid < (spec.tr inp cid).length := by omega
    exact (spec.coreAt_step inp cid (p.get cid) hlt (bio.cores.get cid)
      (bio.shared.imems.get cid) bio.shared h.1 (h.2.2.2.1 cid) rfl).2.1

theorem stepSystem_coreEnabled_get_true (bio : BioSystem) (cid : CoreId) (clk : BitVec 30)
    (hen : bio.coreEnabled = ⟨true, true, true, true⟩) :
    let (c', sh', st) := stepCore cid (bio.cores.get cid) bio.shared
      { clkCount := clk, quantum := false }
    stepSystem bio (.coreStep cid clk) =
      ({ bio with cores := bio.cores.set cid c', shared := sh' }, some st) := by
  have he : bio.coreEnabled.get cid = true := by
    rw [hen]
    rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> rfl
  simp only [stepSystem, he]
  rfl

theorem kahn4_step_coreStep
    (spec : Kahn4ObsSpec Inp imemPred validInp feedInputs expectedOut)
    {inp : Inp} {p : Vec4 Nat} {bio : BioSystem} (h : Kahn4At spec inp p bio)
    (cid : CoreId) (clk : BitVec 30) :
    let (bio', st) := stepSystem bio (.coreStep cid clk)
    if hk : p.get cid < (spec.tr inp cid).length then
      let op := ((spec.tr inp cid)[p.get cid]'hk).2.2
      (bioOpReady op bio.shared →
        Kahn4At spec inp (p.set cid (p.get cid + 1)) bio' ∧
        st = some (match op with | .halt => .trapped | _ => .stepped)) ∧
      (¬ bioOpReady op bio.shared →
        bio' = bio ∧
        st = some (match op with
          | .fifoPush fid _ | .fifoPushAny fid => .blocked (.fifoFull fid)
          | .fifoPop fid _ => .blocked (.fifoEmpty fid)
          | .evWait _ => .blocked .event
          | _ => .stepped))
    else
      bio' = bio ∧ st = some (if cid = 0 then .blocked .trapped else .stepped) := by
  have hsc := stepSystem_coreEnabled_get_true bio cid clk h.2.1
  dsimp only at hsc ⊢
  rw [hsc]
  split
  · next hk =>
    have hst := spec.coreAt_step inp cid (p.get cid) hk (bio.cores.get cid)
      (bio.shared.imems.get cid) bio.shared h.1 (h.2.2.2.1 cid) rfl
    rcases hst with ⟨_, _, _, _, _, hio⟩
    have hcm := spec.comm_step inp p bio.shared cid hk h.1 h.2.2.2.2
    let p' := p.set cid (p.get cid + 1)
    have hpLe : ∀ d : CoreId, p'.get d ≤ (spec.tr inp d).length := fun d => by
      by_cases hd : d = cid
      · subst hd; rw [vec4_set_get_eq]; omega
      · rw [vec4_set_get_ne p hd]; exact h.2.2.1 d
    have hmkAt : ∀ {c' : BioCoreState} {sh' : BioSharedState},
        spec.coreAt inp cid (p.get cid + 1) c' (sh'.imems.get cid) →
        (∀ d ≠ cid, sh'.imems.get d = bio.shared.imems.get d) →
        spec.commInv inp p' sh' →
        Kahn4At spec inp p' { bio with cores := bio.cores.set cid c', shared := sh' } :=
      fun {c' sh'} hM himEq hcm' => ⟨h.1, h.2.1, hpLe, fun d => by
        by_cases hd : d = cid
        · subst hd; rw [vec4_set_get_eq, vec4_set_get_eq]; exact hM
        · rw [vec4_set_get_ne _ hd, vec4_set_get_ne _ hd, himEq d hd]; exact h.2.2.2.1 d, hcm'⟩
    have hblkEq : { bio with cores := bio.cores.set cid (bio.cores.get cid) } = bio := by
      cases bio; simp [vec4_set_self_eq]
    cases hop : ((spec.tr inp cid)[p.get cid]'hk).2.2 with
    | pure =>
      rw [hop] at hio hcm
      refine ⟨fun _ => ?_, fun hn => absurd trivial hn⟩
      rcases hio { clkCount := clk, quantum := false } with ⟨c', im', hstep, _, hM⟩
      rw [hstep]
      exact ⟨hmkAt (by rwa [vec4_set_get_eq]) (fun _ hd => vec4_set_get_ne _ hd _)
        (spec.comm_eq inp p' bio.shared _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hcm), rfl⟩
    | readClk =>
      rw [hop] at hio hcm
      refine ⟨fun _ => ?_, fun hn => absurd trivial hn⟩
      rcases hio { clkCount := clk, quantum := false } with ⟨c', hstep, hM⟩
      rw [hstep]; exact ⟨hmkAt hM (fun _ _ => rfl) hcm, rfl⟩
    | fifoPush fid val =>
      rw [hop] at hio hcm
      refine ⟨fun hr => ?_, fun hn => ?_⟩
      · rcases hio.2 hr { clkCount := clk, quantum := false } with ⟨c', hstep, hM⟩
        rw [hstep]; exact ⟨hmkAt hM (fun _ _ => rfl) (hcm hr), rfl⟩
      · have hwf : (bio.shared.fifos.get fid).writable = false := by
          cases hw : (bio.shared.fifos.get fid).writable
          · rfl
          · exact absurd hw hn
        rw [hio.1 hwf { clkCount := clk, quantum := false }]; exact ⟨hblkEq, rfl⟩
    | fifoPushAny fid =>
      rw [hop] at hio hcm
      refine ⟨fun hr => ?_, fun hn => ?_⟩
      · rcases hio.2 hr { clkCount := clk, quantum := false } with ⟨c', val, hstep, hM⟩
        rw [hstep]; exact ⟨hmkAt hM (fun _ _ => rfl) (hcm hr val), rfl⟩
      · have hwf : (bio.shared.fifos.get fid).writable = false := by
          cases hw : (bio.shared.fifos.get fid).writable
          · rfl
          · exact absurd hw hn
        rw [hio.1 hwf { clkCount := clk, quantum := false }]; exact ⟨hblkEq, rfl⟩
    | fifoPop fid val =>
      rw [hop] at hio hcm
      refine ⟨fun hr => ?_, fun hn => ?_⟩
      · rcases hcm hr with ⟨⟨rest, hent⟩, hcm'⟩
        rcases hio.2 rest hent { clkCount := clk, quantum := false } with ⟨c', hstep, hM⟩
        rw [hstep]; exact ⟨hmkAt hM (fun _ _ => rfl) hcm', rfl⟩
      · have hrf : (bio.shared.fifos.get fid).readable = false := by
          cases hr : (bio.shared.fifos.get fid).readable
          · rfl
          · exact absurd hr hn
        rw [hio.1 hrf { clkCount := clk, quantum := false }]; exact ⟨hblkEq, rfl⟩
    | evSet mask =>
      rw [hop] at hio hcm
      refine ⟨fun _ => ?_, fun hn => absurd trivial hn⟩
      rcases hio { clkCount := clk, quantum := false } with ⟨c', hstep, hM⟩
      rw [hstep]; exact ⟨hmkAt hM (fun _ _ => rfl) hcm, rfl⟩
    | evClr mask =>
      rw [hop] at hio hcm
      refine ⟨fun _ => ?_, fun hn => absurd trivial hn⟩
      rcases hio { clkCount := clk, quantum := false } with ⟨c', hstep, hM⟩
      rw [hstep]; exact ⟨hmkAt hM (fun _ _ => rfl) hcm, rfl⟩
    | evWait mask =>
      rw [hop] at hio hcm
      refine ⟨fun hr => ?_, fun hn => ?_⟩
      · rcases hio.2 hr { clkCount := clk, quantum := false } with ⟨c', hstep, hM⟩
        rw [hstep]; exact ⟨hmkAt hM (fun _ _ => rfl) (hcm hr), rfl⟩
      · have h0 : (mask &&& bio.shared.aggregatedEvents) = 0#32 :=
          Classical.byContradiction fun hne => hn hne
        rw [hio.1 h0 { clkCount := clk, quantum := false }]; exact ⟨hblkEq, rfl⟩
    | halt =>
      rw [hop] at hio hcm
      refine ⟨fun _ => ?_, fun hn => absurd trivial hn⟩
      rcases hio { clkCount := clk, quantum := false } with ⟨hstep, hM⟩
      rw [hstep]; exact ⟨hmkAt hM (fun _ _ => rfl) hcm.2.2, rfl⟩
  · next hge =>
    have heq : p.get cid = (spec.tr inp cid).length := by
      have := h.2.2.1 cid
      omega
    have hend := spec.coreAt_end inp cid (bio.cores.get cid) (bio.shared.imems.get cid) h.1
      (heq ▸ h.2.2.2.1 cid)
    by_cases hc0 : cid = 0
    · subst hc0
      simp only [CoreEndState, ↓reduceIte] at hend ⊢
      have htr : stepCore 0 (bio.cores.get 0) bio.shared
          { clkCount := clk, quantum := false } =
          (bio.cores.get 0, bio.shared, .blocked .trapped) := by
        simp [stepCore, hend.2]
      rw [htr]
      exact ⟨by simp [vec4_set_self_eq], rfl⟩
    · simp only [CoreEndState, hc0, ↓reduceIte] at hend ⊢
      rw [(hend.2.2 bio.shared rfl).2.2.2 { clkCount := clk, quantum := false }]
      exact ⟨by simp [vec4_set_self_eq], rfl⟩

theorem kahn4At_noQuantum
    (spec : Kahn4ObsSpec Inp imemPred validInp feedInputs expectedOut)
    {inp : Inp} {p : Vec4 Nat} {bio : BioSystem} (h : Kahn4At spec inp p bio) (cid : CoreId) :
    NoQuantumAccess cid (bio.cores.get cid) bio.shared := by
  by_cases hk : p.get cid < (spec.tr inp cid).length
  · exact (spec.coreAt_step inp cid (p.get cid) hk (bio.cores.get cid)
      (bio.shared.imems.get cid) bio.shared h.1 (h.2.2.2.1 cid) rfl).2.2.2.1
  · have heq : p.get cid = (spec.tr inp cid).length := by
      have := h.2.2.1 cid
      omega
    have hend := spec.coreAt_end inp cid (bio.cores.get cid) (bio.shared.imems.get cid) h.1
      (heq ▸ h.2.2.2.1 cid)
    by_cases hc0 : cid = 0
    · subst hc0
      simp only [CoreEndState, ↓reduceIte] at hend
      simp [NoQuantumAccess, isWaitingQuantum, stepCore, hend.2]
    · simp only [CoreEndState, hc0, ↓reduceIte] at hend
      exact (hend.2.2 bio.shared rfl).2.1

theorem kahn4At_noGpio
    (spec : Kahn4ObsSpec Inp imemPred validInp feedInputs expectedOut)
    {inp : Inp} {p : Vec4 Nat} {bio : BioSystem} (h : Kahn4At spec inp p bio) (cid : CoreId) :
    NoGpioAccess cid (bio.cores.get cid) bio.shared := by
  by_cases hk : p.get cid < (spec.tr inp cid).length
  · exact (spec.coreAt_step inp cid (p.get cid) hk (bio.cores.get cid)
      (bio.shared.imems.get cid) bio.shared h.1 (h.2.2.2.1 cid) rfl).2.2.2.2.1
  · have heq : p.get cid = (spec.tr inp cid).length := by
      have := h.2.2.1 cid
      omega
    have hend := spec.coreAt_end inp cid (bio.cores.get cid) (bio.shared.imems.get cid) h.1
      (heq ▸ h.2.2.2.1 cid)
    by_cases hc0 : cid = 0
    · subst hc0
      simp only [CoreEndState, ↓reduceIte] at hend
      simp [NoGpioAccess, hend.2]
    · simp only [CoreEndState, hc0, ↓reduceIte] at hend
      exact (hend.2.2 bio.shared rfl).2.2.1

theorem kahn4At_of_viewEq
    (spec : Kahn4ObsSpec Inp imemPred validInp feedInputs expectedOut)
    {inp : Inp} {p : Vec4 Nat} {s₁ s₂ : BioSystem}
    (hv : BioCryptoViewEq s₁ s₂) (h : Kahn4At spec inp p s₁) :
    Kahn4At spec inp p s₂ := by
  have hsh := hv.shared_eq_with_gpio
  refine ⟨h.1, hv.2.1.symm.trans h.2.1, h.2.2.1, fun cid => ?_, ?_⟩
  · rw [← hv.1, hsh]
    exact h.2.2.2.1 cid
  · exact spec.comm_eq inp p s₁.shared s₂.shared
      (by rw [hsh]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) h.2.2.2.2

theorem kahn4_step_env
    (spec : Kahn4ObsSpec Inp imemPred validInp feedInputs expectedOut)
    {inp : Inp} {p : Vec4 Nat} {bio : BioSystem} (h : Kahn4At spec inp p bio)
    {ev : BioEvent} (hev : IsCryptoEnvBioEvent ev) :
    ∃ p', (∀ d : CoreId, p.get d ≤ p'.get d) ∧ Kahn4At spec inp p' (stepSystem bio ev).1 := by
  cases ev with
  | host _ => cases hev
  | dmaReqSet _ => cases hev
  | quantumTick mask clks =>
    have hv := stepSystem_quantumTick_viewEq bio mask clks
      (fun cid _ => kahn4At_noQuantum spec h cid)
    exact ⟨p, fun _ => Nat.le_refl _, kahn4At_of_viewEq spec hv h⟩
  | pinChange rawPins =>
    exact ⟨p, fun _ => Nat.le_refl _,
      kahn4At_of_viewEq spec (stepSystem_pinChange_viewEq bio rawPins) h⟩
  | coreStep cid clk =>
    have hcs := kahn4_step_coreStep spec h cid clk
    dsimp only at hcs
    split at hcs
    · next hk =>
      by_cases hr : bioOpReady ((spec.tr inp cid)[p.get cid]'hk).2.2 bio.shared
      · refine ⟨p.set cid (p.get cid + 1), fun d => ?_, (hcs.1 hr).1⟩
        by_cases hd : d = cid
        · subst hd
          rw [vec4_set_get_eq]
          omega
        · rw [vec4_set_get_ne p hd]
          exact Nat.le_refl _
      · rw [(hcs.2 hr).1]
        exact ⟨p, fun _ => Nat.le_refl _, h⟩
    · rw [hcs.1]
      exact ⟨p, fun _ => Nat.le_refl _, h⟩

end

/-! ## 3. Private Sync, Wave & Observation Trace Helpers -/

section SyncHelpers

variable {Inp : Type} {imemPred : Vec4 Imem → Prop} {validInp : Inp → Prop}
  {feedInputs : Inp → BioSystem → BioSystem} {expectedOut : Inp → List (BitVec 32)}

private theorem kahn4At_core_obs
    (spec : Kahn4ObsSpec Inp imemPred validInp feedInputs expectedOut)
    {inp : Inp} {p : Vec4 Nat} {bio : BioSystem} (h : Kahn4At spec inp p bio) (cid : CoreId) :
    if hk : p.get cid < (spec.tr inp cid).length then
      (bio.cores.get cid).pc = ((spec.tr inp cid)[p.get cid]'hk).1 ∧
      bioCoreMemAccess cid (bio.cores.get cid) bio.shared = ((spec.tr inp cid)[p.get cid]'hk).2.1
    else
      (bio.cores.get cid).pc = coreEndPc cid ∧
      bioCoreMemAccess cid (bio.cores.get cid) bio.shared = none := by
  split
  · next hk =>
    have hst := spec.coreAt_step inp cid (p.get cid) hk (bio.cores.get cid)
      (bio.shared.imems.get cid) bio.shared h.1 (h.2.2.2.1 cid) rfl
    exact ⟨hst.1, hst.2.2.1⟩
  · next hge =>
    have heq : p.get cid = (spec.tr inp cid).length := by
      have := h.2.2.1 cid
      omega
    have hend := spec.coreAt_end inp cid (bio.cores.get cid) (bio.shared.imems.get cid) h.1
      (heq ▸ h.2.2.2.1 cid)
    refine ⟨hend.1, ?_⟩
    by_cases hc0 : cid = 0
    · subst hc0
      simp only [CoreEndState, ↓reduceIte] at hend
      simp [bioCoreMemAccess, hend.2]
    · simp only [CoreEndState, hc0, ↓reduceIte] at hend
      exact (hend.2.2 bio.shared rfl).1

private theorem sysSyncEq_push {s₁ s₂ : BioSystem} (hs : SysSyncEq s₁ s₂) (fid : FifoId)
    (v₁ v₂ : BitVec 32) :
    let sh₁ := s₁.shared
    let sh₂ := s₂.shared
    SysSyncEq
      { s₁ with shared := { sh₁ with fifos := sh₁.fifos.set fid ((sh₁.fifos.get fid).push v₁) } }
      { s₂ with
        shared :=
        { sh₂ with fifos := sh₂.fifos.set fid ((sh₂.fifos.get fid).push v₂) } } := by
  refine ⟨hs.1, fun f => ?_, hs.2.2.1, hs.2.2.2⟩
  by_cases hf : f = fid
  · subst hf
    simp only [vec4_set_get_eq, BioFifo.push]
    have hl := hs.2.1 f
    split <;> split <;> simp_all [BioFifo.writable] <;> omega
  · simp only [vec4_set_get_ne _ hf]
    exact hs.2.1 f

private theorem sysSyncEq_pop {s₁ s₂ : BioSystem} (hs : SysSyncEq s₁ s₂) (fid : FifoId) :
    let sh₁ := s₁.shared
    let sh₂ := s₂.shared
    SysSyncEq
      { s₁ with shared := { sh₁ with fifos := sh₁.fifos.set fid (sh₁.fifos.get fid).pop.2 } }
      { s₂ with shared := { sh₂ with fifos := sh₂.fifos.set fid (sh₂.fifos.get fid).pop.2 } } := by
  refine ⟨hs.1, fun f => ?_, hs.2.2.1, hs.2.2.2⟩
  by_cases hf : f = fid
  · subst hf
    simp only [vec4_set_get_eq, BioFifo.pop]
    have hl := hs.2.1 f
    cases h1 : (s₁.shared.fifos.get f).entries with
    | nil =>
      cases h2 : (s₂.shared.fifos.get f).entries with
      | nil =>
        dsimp only
        rw [h1, h2]
      | cons _ _ =>
        rw [h1, h2] at hl
        simp at hl
    | cons _ t1 =>
      cases h2 : (s₂.shared.fifos.get f).entries with
      | nil =>
        rw [h1, h2] at hl
        simp at hl
      | cons _ t2 =>
        rw [h1, h2] at hl
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
        exact hl
  · simp only [vec4_set_get_ne _ hf]
    exact hs.2.1 f

private def bioCommReady (ck : BioCommKind) (sh : BioSharedState) : Prop :=
  match ck with
  | .fifoPush fid => (sh.fifos.get fid).writable = true
  | .fifoPop fid => (sh.fifos.get fid).readable = true
  | .evWait mask => (mask &&& sh.aggregatedEvents) ≠ 0#32
  | _ => True

private theorem bioOpReady_eq_commReady (op : BioIoOp) (sh : BioSharedState) :
    bioOpReady op sh = bioCommReady op.commKind sh := by
  cases op <;> rfl

private theorem bioOpReady_iff_of_syncEq {s₁ s₂ : BioSystem} (hs : SysSyncEq s₁ s₂)
    {op₁ op₂ : BioIoOp} (hk : op₁.commKind = op₂.commKind) :
    bioOpReady op₁ s₁.shared ↔ bioOpReady op₂ s₂.shared := by
  rw [bioOpReady_eq_commReady, bioOpReady_eq_commReady, hk]
  cases op₂.commKind with
  | pure | readClk | evSet _ | evClr _ | halt => exact Iff.rfl
  | fifoPush fid =>
    simp only [bioCommReady, BioFifo.writable, hs.2.1 fid]
  | fifoPop fid =>
    have hne : (s₁.shared.fifos.get fid).entries.isEmpty =
        (s₂.shared.fifos.get fid).entries.isEmpty := by
      have hl := hs.2.1 fid
      cases h1 : (s₁.shared.fifos.get fid).entries <;>
      cases h2 : (s₂.shared.fifos.get fid).entries <;> simp_all
    simp only [bioCommReady, BioFifo.readable, hne]
  | evWait mask =>
    have hlv : ∀ f : FifoId, (s₁.shared.fifos.get f).level = (s₂.shared.fifos.get f).level :=
      fun f => congrArg (BitVec.ofNat 4) (hs.2.1 f)
    have hagg : s₁.shared.aggregatedEvents = s₂.shared.aggregatedEvents := by
      unfold BioSharedState.aggregatedEvents evalFifoEventBits
      dsimp only
      simp only [hs.2.2.1, hs.2.2.2, hlv]
    simp only [bioCommReady]
    rw [hagg]

private theorem sysSyncEq_of_viewEq {s₁ s₂ s₁' s₂' : BioSystem}
    (hs : SysSyncEq s₁ s₂) (hv₁ : BioCryptoViewEq s₁ s₁') (hv₂ : BioCryptoViewEq s₂ s₂') :
    SysSyncEq s₁' s₂' := by
  have h1 := hv₁.shared_eq_with_gpio
  have h2 := hv₂.shared_eq_with_gpio
  refine ⟨hv₁.2.1.symm.trans (hs.1.trans hv₂.2.1), fun f => ?_, ?_, ?_⟩
  · rw [h1, h2]
    exact hs.2.1 f
  · rw [h1, h2]
    exact hs.2.2.1
  · rw [h1, h2]
    exact hs.2.2.2

private theorem commKind_ready_status (op₁ op₂ : BioIoOp) :
    op₁.commKind = op₂.commKind →
    (match op₁ with | .halt => StepStatus.trapped | _ => .stepped) =
    (match op₂ with | .halt => StepStatus.trapped | _ => .stepped) := by
  have h : ∀ op : BioIoOp, (match op with | .halt => StepStatus.trapped | _ => .stepped) =
      (match op.commKind with | .halt => StepStatus.trapped | _ => .stepped) := by
    intro op; cases op <;> rfl
  intro hck; rw [h op₁, h op₂, hck]

private theorem commKind_blocked_status (op₁ op₂ : BioIoOp) :
    op₁.commKind = op₂.commKind →
    (match op₁ with
      | .fifoPush fid _ | .fifoPushAny fid => StepStatus.blocked (.fifoFull fid)
      | .fifoPop fid _ => .blocked (.fifoEmpty fid)
      | .evWait _ => .blocked .event
      | _ => .stepped) =
    (match op₂ with
      | .fifoPush fid _ | .fifoPushAny fid => StepStatus.blocked (.fifoFull fid)
      | .fifoPop fid _ => .blocked (.fifoEmpty fid)
      | .evWait _ => .blocked .event
      | _ => .stepped) := by
  have h : ∀ op : BioIoOp,
      (match op with
        | .fifoPush fid _ | .fifoPushAny fid => StepStatus.blocked (.fifoFull fid)
        | .fifoPop fid _ => .blocked (.fifoEmpty fid)
        | .evWait _ => .blocked .event
        | _ => .stepped) =
      (match op.commKind with
        | .fifoPush fid => StepStatus.blocked (.fifoFull fid)
        | .fifoPop fid => .blocked (.fifoEmpty fid)
        | .evWait _ => .blocked .event
        | _ => .stepped) := by
    intro op; cases op <;> rfl
  intro hck; rw [h op₁, h op₂, hck]

private inductive SyncEffect where
  | same
  | push (fid : FifoId) (val : BitVec 32)
  | pop (fid : FifoId)
  | evSet (mask : BitVec 24)
  | evClr (mask : BitVec 24)

private def SyncEffect.matches (s : BioSystem) (cid : CoreId) (clk : BitVec 30) :
    SyncEffect → Prop
  | .same =>
      let sh' := (stepCore cid (s.cores.get cid) s.shared { clkCount := clk, quantum := false }).2.1
      sh'.fifos = s.shared.fifos ∧ sh'.eventBits = s.shared.eventBits ∧
      sh'.fifoEvents = s.shared.fifoEvents
  | .push fid val =>
      (stepCore cid (s.cores.get cid) s.shared { clkCount := clk, quantum := false }).2.1 =
      { s.shared with fifos := s.shared.fifos.set fid ((s.shared.fifos.get fid).push val) }
  | .pop fid =>
      (stepCore cid (s.cores.get cid) s.shared { clkCount := clk, quantum := false }).2.1 =
      { s.shared with fifos := s.shared.fifos.set fid (s.shared.fifos.get fid).pop.2 }
  | .evSet mask =>
      (stepCore cid (s.cores.get cid) s.shared { clkCount := clk, quantum := false }).2.1 =
      { s.shared with eventBits := s.shared.eventBits ||| mask }
  | .evClr mask =>
      (stepCore cid (s.cores.get cid) s.shared { clkCount := clk, quantum := false }).2.1 =
      { s.shared with eventBits := s.shared.eventBits &&& ~~~mask }

private theorem kahn4_core_syncEffect
    (spec : Kahn4ObsSpec Inp imemPred validInp feedInputs expectedOut)
    {inp : Inp} {p : Vec4 Nat} {s : BioSystem} (h : Kahn4At spec inp p s)
    (cid : CoreId) (clk : BitVec 30) (hk : p.get cid < (spec.tr inp cid).length)
    (hr : bioOpReady ((spec.tr inp cid)[p.get cid]'hk).2.2 s.shared) :
    match ((spec.tr inp cid)[p.get cid]'hk).2.2.commKind with
    | .pure | .readClk | .evWait _ | .halt => SyncEffect.same.matches s cid clk
    | .fifoPush fid => ∃ v, (SyncEffect.push fid v).matches s cid clk
    | .fifoPop fid => (SyncEffect.pop fid).matches s cid clk
    | .evSet m => (SyncEffect.evSet m).matches s cid clk
    | .evClr m => (SyncEffect.evClr m).matches s cid clk := by
  have hio := (spec.coreAt_step inp cid (p.get cid) hk (s.cores.get cid)
    (s.shared.imems.get cid) s.shared h.1 (h.2.2.2.1 cid) rfl).2.2.2.2.2
  have hcm := spec.comm_step inp p s.shared cid hk h.1 h.2.2.2.2
  cases hop : ((spec.tr inp cid)[p.get cid]'hk).2.2 <;>
    simp only [hop, BioIoOp.commKind] at hio hcm hr ⊢
  · rcases hio { clkCount := clk, quantum := false } with ⟨_, _, hs, _, _⟩
    simp [SyncEffect.matches, hs]
  · rcases hio { clkCount := clk, quantum := false } with ⟨_, hs, _⟩
    simp [SyncEffect.matches, hs]
  · rcases hio.2 hr { clkCount := clk, quantum := false } with ⟨_, hs, _⟩
    exact ⟨_, by dsimp only [SyncEffect.matches]; rw [hs]⟩
  · rcases hio.2 hr { clkCount := clk, quantum := false } with ⟨_, v, hs, _⟩
    exact ⟨v, by dsimp only [SyncEffect.matches]; rw [hs]⟩
  · rcases hcm hr with ⟨⟨r, he⟩, _⟩
    rcases hio.2 r he { clkCount := clk, quantum := false } with ⟨_, hs, _⟩
    simp [SyncEffect.matches, hs]
  · rcases hio { clkCount := clk, quantum := false } with ⟨_, hs, _⟩
    simp [SyncEffect.matches, hs]
  · rcases hio { clkCount := clk, quantum := false } with ⟨_, hs, _⟩
    simp [SyncEffect.matches, hs]
  · rcases hio.2 hr { clkCount := clk, quantum := false } with ⟨_, hs, _⟩
    simp [SyncEffect.matches, hs]
  · rcases hio { clkCount := clk, quantum := false } with ⟨hs, _⟩
    simp [SyncEffect.matches, hs]

private theorem kahn4_step_sync
    (spec : Kahn4ObsSpec Inp imemPred validInp feedInputs expectedOut)
    {inp₁ inp₂ : Inp} {p : Vec4 Nat} {s₁ s₂ : BioSystem}
    (h₁ : Kahn4At spec inp₁ p s₁) (h₂ : Kahn4At spec inp₂ p s₂) (hs : SysSyncEq s₁ s₂)
    {ev : BioEvent} (hev : IsCryptoEnvBioEvent ev) :
    ∃ p',
      Kahn4At spec inp₁ p' (stepSystem s₁ ev).1 ∧
      Kahn4At spec inp₂ p' (stepSystem s₂ ev).1 ∧
      SysSyncEq (stepSystem s₁ ev).1 (stepSystem s₂ ev).1 ∧
      (stepSystem s₁ ev).2 = (stepSystem s₂ ev).2 := by
  cases ev with
  | host _ => cases hev
  | dmaReqSet _ => cases hev
  | quantumTick mask clks =>
    have hv₁ := stepSystem_quantumTick_viewEq s₁ mask clks (fun c _ => kahn4At_noQuantum spec h₁ c)
    have hv₂ := stepSystem_quantumTick_viewEq s₂ mask clks (fun c _ => kahn4At_noQuantum spec h₂ c)
    exact ⟨p, kahn4At_of_viewEq spec hv₁ h₁, kahn4At_of_viewEq spec hv₂ h₂,
      sysSyncEq_of_viewEq hs hv₁ hv₂, rfl⟩
  | pinChange rawPins =>
    have hv₁ := stepSystem_pinChange_viewEq s₁ rawPins
    have hv₂ := stepSystem_pinChange_viewEq s₂ rawPins
    exact ⟨p, kahn4At_of_viewEq spec hv₁ h₁, kahn4At_of_viewEq spec hv₂ h₂,
      sysSyncEq_of_viewEq hs hv₁ hv₂, rfl⟩
  | coreStep cid clk =>
    have hL₁ := tr_length_eq spec h₁.1 cid
    have hL₂ := tr_length_eq spec h₂.1 cid
    have hc₁ := kahn4_step_coreStep spec h₁ cid clk
    have hc₂ := kahn4_step_coreStep spec h₂ cid clk
    dsimp only at hc₁ hc₂
    by_cases hlt : p.get cid < (spec.pubObs cid).length
    · have hk₁ : p.get cid < (spec.tr inp₁ cid).length := hL₁.symm ▸ hlt
      have hk₂ : p.get cid < (spec.tr inp₂ cid).length := hL₂.symm ▸ hlt
      rw [dite_eq_left hk₁] at hc₁
      rw [dite_eq_left hk₂] at hc₂
      have hpub₁ : (((spec.tr inp₁ cid)[p.get cid]'hk₁).pubObs) =
          (spec.pubObs cid)[p.get cid]'hlt := by
        have hm := congrArg (fun l => l[p.get cid]?) (spec.tr_pubObs inp₁ cid h₁.1)
        rw [List.getElem?_map, List.getElem?_eq_getElem hk₁, List.getElem?_eq_getElem hlt] at hm
        exact Option.some.inj hm
      have hpub₂ : (((spec.tr inp₂ cid)[p.get cid]'hk₂).pubObs) =
          (spec.pubObs cid)[p.get cid]'hlt := by
        have hm := congrArg (fun l => l[p.get cid]?) (spec.tr_pubObs inp₂ cid h₂.1)
        rw [List.getElem?_map, List.getElem?_eq_getElem hk₂, List.getElem?_eq_getElem hlt] at hm
        exact Option.some.inj hm
      have hck : ((spec.tr inp₁ cid)[p.get cid]'hk₁).2.2.commKind =
          ((spec.tr inp₂ cid)[p.get cid]'hk₂).2.2.commKind :=
        congrArg (fun x => x.2.2) (hpub₁.trans hpub₂.symm)
      have hrIff := bioOpReady_iff_of_syncEq hs hck
      by_cases hr₁ : bioOpReady ((spec.tr inp₁ cid)[p.get cid]'hk₁).2.2 s₁.shared
      · have hr₂ := hrIff.mp hr₁
        obtain ⟨hA₁, hst₁⟩ := hc₁.1 hr₁
        obtain ⟨hA₂, hst₂⟩ := hc₂.1 hr₂
        have hstEq : (stepSystem s₁ (.coreStep cid clk)).2 =
            (stepSystem s₂ (.coreStep cid clk)).2 := by
          rw [hst₁, hst₂]; exact congrArg some (commKind_ready_status _ _ hck)
        have hSync' : SysSyncEq (stepSystem s₁ (.coreStep cid clk)).1
            (stepSystem s₂ (.coreStep cid clk)).1 := by
          have hsc₁ := stepSystem_coreEnabled_get_true s₁ cid clk h₁.2.1
          have hsc₂ := stepSystem_coreEnabled_get_true s₂ cid clk h₂.2.1
          dsimp only at hsc₁ hsc₂
          rw [hsc₁, hsc₂]
          have he₁ := kahn4_core_syncEffect spec h₁ cid clk hk₁ hr₁
          have he₂ := kahn4_core_syncEffect spec h₂ cid clk hk₂ hr₂
          rw [← hck] at he₂
          have hSame : SyncEffect.same.matches s₁ cid clk → SyncEffect.same.matches s₂ cid clk →
              SysSyncEq
                { s₁ with
                  cores := s₁.cores.set cid (stepCore cid (s₁.cores.get cid) s₁.shared
                    { clkCount := clk, quantum := false }).1,
                  shared := (stepCore cid (s₁.cores.get cid) s₁.shared
                    { clkCount := clk, quantum := false }).2.1 }
                { s₂ with
                  cores := s₂.cores.set cid (stepCore cid (s₂.cores.get cid) s₂.shared
                    { clkCount := clk, quantum := false }).1,
                  shared := (stepCore cid (s₂.cores.get cid) s₂.shared
                    { clkCount := clk, quantum := false }).2.1 } :=
            fun ⟨hf1, hev1, hfe1⟩ ⟨hf2, hev2, hfe2⟩ =>
              ⟨hs.1, fun f => by dsimp only; rw [hf1, hf2]; exact hs.2.1 f,
                by dsimp only; rw [hev1, hev2]; exact hs.2.2.1,
                by dsimp only; rw [hfe1, hfe2]; exact hs.2.2.2⟩
          cases hck1 : ((spec.tr inp₁ cid)[p.get cid]'hk₁).2.2.commKind with
          | pure => rw [hck1] at he₁ he₂; exact hSame he₁ he₂
          | readClk => rw [hck1] at he₁ he₂; exact hSame he₁ he₂
          | fifoPush fid =>
            rw [hck1] at he₁ he₂
            rcases he₁ with ⟨v1, h1'⟩; rcases he₂ with ⟨v2, h2'⟩
            dsimp only [SyncEffect.matches] at h1' h2'
            have hs' := sysSyncEq_push hs fid v1 v2
            exact ⟨hs'.1, fun f => by dsimp only; rw [h1', h2']; exact hs'.2.1 f,
              by dsimp only; rw [h1', h2']; exact hs'.2.2.1,
              by dsimp only; rw [h1', h2']; exact hs'.2.2.2⟩
          | fifoPop fid =>
            rw [hck1] at he₁ he₂
            dsimp only [SyncEffect.matches] at he₁ he₂
            have hs' := sysSyncEq_pop hs fid
            exact ⟨hs'.1, fun f => by dsimp only; rw [he₁, he₂]; exact hs'.2.1 f,
              by dsimp only; rw [he₁, he₂]; exact hs'.2.2.1,
              by dsimp only; rw [he₁, he₂]; exact hs'.2.2.2⟩
          | evSet m =>
            rw [hck1] at he₁ he₂
            dsimp only [SyncEffect.matches] at he₁ he₂
            exact ⟨hs.1, fun f => by dsimp only; rw [he₁, he₂]; exact hs.2.1 f,
              by dsimp only; rw [he₁, he₂]; exact congrArg (· ||| m) hs.2.2.1,
              by dsimp only; rw [he₁, he₂]; exact hs.2.2.2⟩
          | evClr m =>
            rw [hck1] at he₁ he₂
            dsimp only [SyncEffect.matches] at he₁ he₂
            exact ⟨hs.1, fun f => by dsimp only; rw [he₁, he₂]; exact hs.2.1 f,
              by dsimp only; rw [he₁, he₂]; exact congrArg (· &&& ~~~m) hs.2.2.1,
              by dsimp only; rw [he₁, he₂]; exact hs.2.2.2⟩
          | evWait _ => rw [hck1] at he₁ he₂; exact hSame he₁ he₂
          | halt => rw [hck1] at he₁ he₂; exact hSame he₁ he₂
        exact ⟨p.set cid (p.get cid + 1), hA₁, hA₂, hSync', hstEq⟩
      · have hr₂ : ¬ bioOpReady ((spec.tr inp₂ cid)[p.get cid]'hk₂).2.2 s₂.shared :=
          fun h => hr₁ (hrIff.mpr h)
        obtain ⟨heq₁, hst₁⟩ := hc₁.2 hr₁
        obtain ⟨heq₂, hst₂⟩ := hc₂.2 hr₂
        rw [heq₁, heq₂]
        exact ⟨p, h₁, h₂, hs, by
          rw [hst₁, hst₂]
          exact congrArg some (commKind_blocked_status _ _ hck)⟩
    · have hge₁ : ¬ p.get cid < (spec.tr inp₁ cid).length := hL₁.symm ▸ hlt
      have hge₂ : ¬ p.get cid < (spec.tr inp₂ cid).length := hL₂.symm ▸ hlt
      rw [dite_eq_right hge₁] at hc₁
      rw [dite_eq_right hge₂] at hc₂
      rw [hc₁.1, hc₂.1]
      exact ⟨p, h₁, h₂, hs, hc₁.2.trans hc₂.2.symm⟩

private theorem kahn4_obs_eq_of_at
    (spec : Kahn4ObsSpec Inp imemPred validInp feedInputs expectedOut)
    {inp₁ inp₂ : Inp} {p : Vec4 Nat} {s₁ s₂ : BioSystem}
    (h₁ : Kahn4At spec inp₁ p s₁) (h₂ : Kahn4At spec inp₂ p s₂) (cid : CoreId) :
    (s₁.cores.get cid).pc = (s₂.cores.get cid).pc ∧
    bioCoreMemAccess cid (s₁.cores.get cid) s₁.shared =
      bioCoreMemAccess cid (s₂.cores.get cid) s₂.shared := by
  have hL₁ := tr_length_eq spec h₁.1 cid
  have hL₂ := tr_length_eq spec h₂.1 cid
  have ho₁ := kahn4At_core_obs spec h₁ cid
  have ho₂ := kahn4At_core_obs spec h₂ cid
  by_cases hlt : p.get cid < (spec.pubObs cid).length
  · have hk₁ : p.get cid < (spec.tr inp₁ cid).length := hL₁.symm ▸ hlt
    have hk₂ : p.get cid < (spec.tr inp₂ cid).length := hL₂.symm ▸ hlt
    rw [dite_eq_left hk₁] at ho₁
    rw [dite_eq_left hk₂] at ho₂
    have hp₁ : (((spec.tr inp₁ cid)[p.get cid]'hk₁).pubObs) =
        (spec.pubObs cid)[p.get cid]'hlt := by
      have hm := congrArg (fun l => l[p.get cid]?) (spec.tr_pubObs inp₁ cid h₁.1)
      rw [List.getElem?_map, List.getElem?_eq_getElem hk₁, List.getElem?_eq_getElem hlt] at hm
      exact Option.some.inj hm
    have hp₂ : (((spec.tr inp₂ cid)[p.get cid]'hk₂).pubObs) =
        (spec.pubObs cid)[p.get cid]'hlt := by
      have hm := congrArg (fun l => l[p.get cid]?) (spec.tr_pubObs inp₂ cid h₂.1)
      rw [List.getElem?_map, List.getElem?_eq_getElem hk₂, List.getElem?_eq_getElem hlt] at hm
      exact Option.some.inj hm
    have heq := hp₁.trans hp₂.symm
    exact ⟨ho₁.1.trans ((congrArg Prod.fst heq).trans ho₂.1.symm),
      ho₁.2.trans ((congrArg (fun x => x.2.1) heq).trans ho₂.2.symm)⟩
  · have hge₁ : ¬ p.get cid < (spec.tr inp₁ cid).length := hL₁.symm ▸ hlt
    have hge₂ : ¬ p.get cid < (spec.tr inp₂ cid).length := hL₂.symm ▸ hlt
    rw [dite_eq_right hge₁] at ho₁
    rw [dite_eq_right hge₂] at ho₂
    exact ⟨ho₁.1.trans ho₂.1.symm, ho₁.2.trans ho₂.2.symm⟩

private theorem kahn4_sysObsTrace_eq_aux
    (spec : Kahn4ObsSpec Inp imemPred validInp feedInputs expectedOut)
    {inp₁ inp₂ : Inp} (evs : List BioEvent)
    (hev : ∀ ev ∈ evs, IsCryptoEnvBioEvent ev) :
    ∀ {p : Vec4 Nat} {s₁ s₂ : BioSystem},
      Kahn4At spec inp₁ p s₁ → Kahn4At spec inp₂ p s₂ → SysSyncEq s₁ s₂ →
      ∀ cid : CoreId, bioSysObsTrace cid s₁ evs = bioSysObsTrace cid s₂ evs := by
  induction evs with
  | nil => intro _ _ _ _ _ _ _; rfl
  | cons ev rest ih =>
    intro p s₁ s₂ h₁ h₂ hs cid
    have hev0 : IsCryptoEnvBioEvent ev := hev ev (List.mem_cons_self ..)
    have hrest : ∀ e ∈ rest, IsCryptoEnvBioEvent e :=
      fun e hm => hev e (List.mem_cons_of_mem _ hm)
    obtain ⟨p', h₁', h₂', hs', hst⟩ := kahn4_step_sync spec h₁ h₂ hs hev0
    have hobs := kahn4_obs_eq_of_at spec h₁ h₂ cid
    simp only [bioSysObsTrace]
    congr 1
    · cases ev <;> simp only [hobs.1, hobs.2, hst]
    · exact ih hrest h₁' h₂' hs' cid

private theorem kahn4_corePcTrace_eq_aux
    (spec : Kahn4ObsSpec Inp imemPred validInp feedInputs expectedOut)
    {inp₁ inp₂ : Inp} (evs : List BioEvent)
    (hev : ∀ ev ∈ evs, IsCryptoEnvBioEvent ev) :
    ∀ {p : Vec4 Nat} {s₁ s₂ : BioSystem},
      Kahn4At spec inp₁ p s₁ → Kahn4At spec inp₂ p s₂ → SysSyncEq s₁ s₂ →
      ∀ cid : CoreId, corePcTrace cid s₁ evs = corePcTrace cid s₂ evs := by
  induction evs with
  | nil =>
    intro p s₁ s₂ h₁ h₂ _ cid
    simp [corePcTrace, (kahn4_obs_eq_of_at spec h₁ h₂ cid).1]
  | cons ev rest ih =>
    intro p s₁ s₂ h₁ h₂ hs cid
    have hev0 : IsCryptoEnvBioEvent ev := hev ev (List.mem_cons_self ..)
    have hrest : ∀ e ∈ rest, IsCryptoEnvBioEvent e :=
      fun e hm => hev e (List.mem_cons_of_mem _ hm)
    obtain ⟨p', h₁', h₂', hs', _⟩ := kahn4_step_sync spec h₁ h₂ hs hev0
    simp only [corePcTrace]
    rw [(kahn4_obs_eq_of_at spec h₁ h₂ cid).1, ih hrest h₁' h₂' hs' cid]

private theorem kahn4_wave_exec
    (spec : Kahn4ObsSpec Inp imemPred validInp feedInputs expectedOut)
    {inp : Inp} (sched : List CoreId) :
    ∀ {p : Vec4 Nat} {bio : BioSystem},
      Kahn4At spec inp p bio →
      SchedUnblocked4 (spec.tr inp) (spec.commInv inp) sched p →
      BioSystemSteps (sched.map fun cid => .coreStep cid 0#30) bio
        (runTrace bio (sched.map fun cid => .coreStep cid 0#30)) ∧
      Kahn4At spec inp (schedProgress4 sched p)
        (runTrace bio (sched.map fun cid => .coreStep cid 0#30)) := by
  induction sched with
  | nil =>
    intro _ _ h _
    exact ⟨.nil _, h⟩
  | cons cid rest ih =>
    intro p bio h hunb
    rcases hunb with ⟨hk, hr, hrest⟩
    have hcs := kahn4_step_coreStep spec h cid 0#30
    dsimp only at hcs
    rw [dite_eq_left hk] at hcs
    have hnext := (hcs.1 (hr bio.shared h.2.2.2.2)).1
    rcases ih hnext hrest with ⟨hsteps, hat⟩
    simp only [List.map_cons, runTrace, List.foldl_cons, schedProgress4]
    exact ⟨.cons rfl hsteps, hat⟩

end SyncHelpers

/-! ## 4. Exported Zero-Kraken-TCB Theorems -/

@[expose] public section

variable {Inp : Type} {imemPred : Vec4 Imem → Prop} {validInp : Inp → Prop}
  {feedInputs : Inp → BioSystem → BioSystem} {expectedOut : Inp → List (BitVec 32)}

theorem Kahn4ObsSpec.universal_obs_ct
    (spec : Kahn4ObsSpec Inp imemPred validInp feedInputs expectedOut)
    {inp₁ inp₂ : Inp} {bio0₁ bio0₂ : BioSystem}
    (hV₁ : validInp inp₁) (hV₂ : validInp inp₂)
    (hR₁ : CryptoBioReadyState 15#4 imemPred bio0₁)
    (hR₂ : CryptoBioReadyState 15#4 imemPred bio0₂)
    (evs : List BioEvent) (hev : ∀ ev ∈ evs, IsCryptoEnvBioEvent ev) :
    ∀ cid : CoreId,
      bioSysObsTrace cid (feedInputs inp₁ bio0₁) evs =
      bioSysObsTrace cid (feedInputs inp₂ bio0₂) evs := by
  have h₁ := kahn4At_init spec hV₁ hR₁
  have h₂ := kahn4At_init spec hV₂ hR₂
  have hfs := spec.feed_sync_eq inp₁ inp₂ bio0₁ bio0₂ hV₁ hV₂ hR₁ hR₂
  have hSync : SysSyncEq (feedInputs inp₁ bio0₁) (feedInputs inp₂ bio0₂) :=
    ⟨h₁.2.1.trans h₂.2.1.symm, hfs.1, hfs.2.1, hfs.2.2⟩
  exact kahn4_sysObsTrace_eq_aux spec evs hev h₁ h₂ hSync

theorem Kahn4ObsSpec.universal_pc_ct
    (spec : Kahn4ObsSpec Inp imemPred validInp feedInputs expectedOut)
    {inp₁ inp₂ : Inp} {bio0₁ bio0₂ : BioSystem}
    (hV₁ : validInp inp₁) (hV₂ : validInp inp₂)
    (hR₁ : CryptoBioReadyState 15#4 imemPred bio0₁)
    (hR₂ : CryptoBioReadyState 15#4 imemPred bio0₂)
    (evs : List BioEvent) (hev : ∀ ev ∈ evs, IsCryptoEnvBioEvent ev) :
    ∀ cid : CoreId,
      corePcTrace cid (feedInputs inp₁ bio0₁) evs =
      corePcTrace cid (feedInputs inp₂ bio0₂) evs := by
  have h₁ := kahn4At_init spec hV₁ hR₁
  have h₂ := kahn4At_init spec hV₂ hR₂
  have hfs := spec.feed_sync_eq inp₁ inp₂ bio0₁ bio0₂ hV₁ hV₂ hR₁ hR₂
  have hSync : SysSyncEq (feedInputs inp₁ bio0₁) (feedInputs inp₂ bio0₂) :=
    ⟨h₁.2.1.trans h₂.2.1.symm, hfs.1, hfs.2.1, hfs.2.2⟩
  exact kahn4_corePcTrace_eq_aux spec evs hev h₁ h₂ hSync

noncomputable def Kahn4ObsSpec.toContract
    (spec : Kahn4ObsSpec Inp imemPred validInp feedInputs expectedOut) :
    BioCryptoOpContract Inp 15#4 imemPred validInp feedInputs expectedOut where
  Inv := Kahn4Inv spec
  Done := Ecdh4CoreDone
  init_ok := fun _ _ hV hR => ⟨⟨0, 0, 0, 0⟩, kahn4At_init spec hV hR⟩
  step_preserves := fun _ _ _ ⟨_, hp⟩ hev =>
    let ⟨p', _, hp'⟩ := kahn4_step_env spec hp hev
    ⟨p', hp'⟩
  imem_preserved := fun _ _ ⟨_, hp⟩ => kahn4At_imem spec hp
  no_pre_done_traps := fun _ bio ⟨_, hp⟩ hnd cid => by
    by_cases hc0 : cid = 0
    · subst hc0
      cases ht : (bio.cores.get 0).trapped
      · rfl
      · exact absurd ht hnd
    · exact kahn4At_other_not_trapped spec hp hc0
  done_mono := fun inp _ ev ⟨p, hp⟩ hd hev => by
    obtain ⟨p', hle, hp'⟩ := kahn4_step_env spec hp hev
    have hp0 := (kahn4At_c0_trapped_iff spec hp).mp hd
    have hp0' : p'.get 0 = (spec.tr inp 0).length := by
      have := hle 0
      have := hp'.2.2.1 0
      omega
    exact (kahn4At_c0_trapped_iff spec hp').mpr hp0'
  done_exact_output := fun inp bio ⟨p, hp⟩ hd =>
    spec.comm_done_out inp p bio.shared hp.1 hp.2.2.1
      ((kahn4At_c0_trapped_iff spec hp).mp hd) hp.2.2.2.2
  reaches_done := fun inp bio0 hV hR => by
    let evs := spec.waveSched.map fun cid => BioEvent.coreStep cid 0#30
    rcases kahn4_wave_exec spec spec.waveSched (kahn4At_init spec hV hR)
      (spec.wave_unblocked inp hV) with ⟨hsteps, hEnd⟩
    have hc0 : (schedProgress4 spec.waveSched ⟨0, 0, 0, 0⟩).get 0 = (spec.tr inp 0).length :=
      spec.wave_reaches_c0_end.trans (tr_length_eq spec hV 0).symm
    have hd := (kahn4At_c0_trapped_iff spec hEnd).mpr hc0
    have hout := spec.comm_done_out inp _ _ hV hEnd.2.2.1 hc0 hEnd.2.2.2.2
    exact ⟨evs, _, fun ev hm => by rcases List.mem_map.mp hm with ⟨_, _, rfl⟩; trivial,
      hsteps, hd, hout.1, hout.2.2⟩
  timing_ct := fun inp₁ inp₂ bio0 hV₁ hV₂ hR => by
    let evs := spec.waveSched.map fun cid => BioEvent.coreStep cid 0#30
    have hev : ∀ ev ∈ evs, IsCryptoEnvBioEvent ev := fun ev hm => by
      rcases List.mem_map.mp hm with ⟨_, _, rfl⟩
      trivial
    rcases kahn4_wave_exec spec spec.waveSched (kahn4At_init spec hV₁ hR)
      (spec.wave_unblocked inp₁ hV₁) with ⟨hsteps₁, hEnd₁⟩
    rcases kahn4_wave_exec spec spec.waveSched (kahn4At_init spec hV₂ hR)
      (spec.wave_unblocked inp₂ hV₂) with ⟨hsteps₂, hEnd₂⟩
    have hc0₁ : (schedProgress4 spec.waveSched ⟨0, 0, 0, 0⟩).get 0 = (spec.tr inp₁ 0).length :=
      spec.wave_reaches_c0_end.trans (tr_length_eq spec hV₁ 0).symm
    have hc0₂ : (schedProgress4 spec.waveSched ⟨0, 0, 0, 0⟩).get 0 = (spec.tr inp₂ 0).length :=
      spec.wave_reaches_c0_end.trans (tr_length_eq spec hV₂ 0).symm
    exact ⟨evs, evs, _, _, hev, hev, hsteps₁, hsteps₂,
      (kahn4At_c0_trapped_iff spec hEnd₁).mpr hc0₁,
      (kahn4At_c0_trapped_iff spec hEnd₂).mpr hc0₂,
      rfl, spec.universal_pc_ct hV₁ hV₂ hR hR evs hev⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
