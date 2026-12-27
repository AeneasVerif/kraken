/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.Common
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.LiveRank

/-!
# Generic 4-Core Kahn Process Network Composition Engine (`Ed25519_4Bio.KahnExec`)

Composes 4 independent single-core `CoreIoExec` traces (`cid ∈ {0, 1, 2, 3}`) together with a
shared channel/event invariant `CommInv` and a secret-independent `.coreStep`-only wave schedule
`waveSched : List CoreId` into a complete zero-Kraken-TCB `MultiCoreExecSpec` (`mask = 15#4`),
`BioCryptoOpContract`, `Safely`, and `LiveRank` fair termination.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio

open Kraken
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

/-! ## 1. Pure Schedule-Progress Helpers & `Kahn4CoreSpec` -/

/-- Exact retired step count per core after executing `sched : List CoreId`. -/
def schedProgress : List CoreId → Vec4 Nat → Vec4 Nat
  | [], p => p
  | cid :: rest, p => schedProgress rest (p.set cid (p.get cid + 1))

/-- Predicate asserting that every step `cid` in `sched` retires cleanly (unblocked). -/
def SchedUnblocked (tr : CoreId → List (BitVec 32 × BioIoOp))
    (CommInv : Vec4 Nat → BioSharedState → Prop) :
    List CoreId → Vec4 Nat → Prop
  | [], _ => True
  | cid :: rest, p =>
    ∃ hk : p.get cid < (tr cid).length,
      (∀ sh, CommInv p sh →
        match ((tr cid)[p.get cid]'hk).2 with
        | .fifoPush fid _ | .fifoPushAny fid => (sh.fifos.get fid).writable = true
        | .fifoPop fid _ => (sh.fifos.get fid).readable = true
        | .evWait mask => (mask &&& sh.aggregatedEvents) ≠ 0#32
        | _ => True) ∧
      SchedUnblocked tr CommInv rest (p.set cid (p.get cid + 1))

/-- Completion predicate for a 4-core BIO crypto program (`mask = 15#4`): Core 0 has halted. -/
def Core4Done (bio : BioSystem) : Prop := (bio.cores.get 0).trapped = true

/-- **4-Core Kahn Channel & Execution Specification (`Kahn4CoreSpec`):**
Decouples per-core instruction-level `CoreIoExec` proofs from multi-core channel/event
serialization (`CommInv`) and the secret-independent `.coreStep`-only schedule `waveSched`. -/
structure Kahn4CoreSpec (Inp : Type) (imemPred : Vec4 Imem → Prop) (validInp : Inp → Prop)
    (feedInputs : Inp → BioSystem → BioSystem) (expectedOut : Inp → List (BitVec 32)) where
  coreImemOk : CoreId → Imem → Prop
  imemPred_iff : ∀ imems : Vec4 Imem, (∀ cid : CoreId, coreImemOk cid (imems.get cid)) ↔
    imemPred imems
  feed_frame : ∀ inp bio0, validInp inp → CryptoBioReadyState 15#4 imemPred bio0 →
    (feedInputs inp bio0).cores = bio0.cores ∧
    (feedInputs inp bio0).coreEnabled = bio0.coreEnabled ∧
    (feedInputs inp bio0).shared.imems = bio0.shared.imems
  pcs : CoreId → List (BitVec 32)
  endPc : CoreId → BitVec 32
  tr : Inp → CoreId → List (BitVec 32 × BioIoOp)
  tr_pcs : ∀ inp cid, validInp inp → (tr inp cid).map Prod.fst = pcs cid
  coreAt : Inp → CoreId → Nat → BioCoreState → Imem → Prop
  coreAt_init : ∀ inp bio0 cid, validInp inp → CryptoBioReadyState 15#4 imemPred bio0 →
    coreAt inp cid 0 ((feedInputs inp bio0).cores.get cid)
      ((feedInputs inp bio0).shared.imems.get cid)
  coreAt_imem : ∀ inp cid k c im, validInp inp → k ≤ (tr inp cid).length →
    coreAt inp cid k c im → coreImemOk cid im
  coreAt_step : ∀ inp cid (k : Nat) (hk : k < (tr inp cid).length) c im sh,
    validInp inp → coreAt inp cid k c im → sh.imems.get cid = im →
    c.pc = ((tr inp cid)[k]'hk).1 ∧ c.trapped = false ∧
    NoQuantumAccess cid c sh ∧ NoGpioAccess cid c sh ∧
    IoStepMatches cid ((tr inp cid)[k]'hk).2 c sh (coreAt inp cid (k + 1))
  coreAt_end : ∀ inp cid c im, validInp inp →
    coreAt inp cid (tr inp cid).length c im →
    CoreEndState cid c im ∧ c.pc = endPc cid
  commInv : Inp → Vec4 Nat → BioSharedState → Prop
  comm_eq : ∀ inp p sh₁ sh₂, SharedCommStateEq sh₁ sh₂ → commInv inp p sh₁ → commInv inp p sh₂
  comm_init : ∀ inp bio0, validInp inp → CryptoBioReadyState 15#4 imemPred bio0 →
    commInv inp ⟨0, 0, 0, 0⟩ (feedInputs inp bio0).shared
  comm_step : ∀ inp p sh cid (hk : p.get cid < (tr inp cid).length),
    validInp inp → commInv inp p sh →
    let p' := p.set cid (p.get cid + 1)
    match ((tr inp cid)[p.get cid]'hk).2 with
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
  comm_done_out : ∀ inp p sh, validInp inp →
    (∀ cid : CoreId, p.get cid ≤ (tr inp cid).length) →
    p.get 0 = (tr inp 0).length → commInv inp p sh →
    (sh.fifos.get ⟨2, by decide⟩).entries = expectedOut inp ∧
    (expectedOut inp).length = 8 ∧
    (sh.fifos.get ⟨3, by decide⟩).entries.length = 1
  waveSched : List CoreId
  wave_unblocked : ∀ inp, validInp inp →
    SchedUnblocked (tr inp) (commInv inp) waveSched ⟨0, 0, 0, 0⟩
  wave_reaches_c0_end : (schedProgress waveSched ⟨0, 0, 0, 0⟩).get 0 = (pcs 0).length

/-- Core states match progress vector `p` under `spec`. -/
def Kahn4At {Inp : Type} {imemPred : Vec4 Imem → Prop} {validInp : Inp → Prop}
    {feedInputs : Inp → BioSystem → BioSystem} {expectedOut : Inp → List (BitVec 32)}
    (spec : Kahn4CoreSpec Inp imemPred validInp feedInputs expectedOut)
    (inp : Inp) (p : Vec4 Nat) (bio : BioSystem) : Prop :=
  validInp inp ∧
  bio.coreEnabled = ⟨true, true, true, true⟩ ∧
  (∀ cid : CoreId, p.get cid ≤ (spec.tr inp cid).length) ∧
  spec.commInv inp p bio.shared ∧
  ∀ cid : CoreId, spec.coreAt inp cid (p.get cid) (bio.cores.get cid) (bio.shared.imems.get cid)

/-- Existential arbitrary-interleaving invariant for `Kahn4CoreSpec`. -/
def Kahn4Inv {Inp : Type} {imemPred : Vec4 Imem → Prop} {validInp : Inp → Prop}
    {feedInputs : Inp → BioSystem → BioSystem} {expectedOut : Inp → List (BitVec 32)}
    (spec : Kahn4CoreSpec Inp imemPred validInp feedInputs expectedOut)
    (inp : Inp) (bio : BioSystem) : Prop :=
  ∃ p : Vec4 Nat, Kahn4At spec inp p bio

/-- Total remaining steps across all 4 cores at progress `p`. -/
def kahn4Rem {Inp : Type} {imemPred : Vec4 Imem → Prop} {validInp : Inp → Prop}
    {feedInputs : Inp → BioSystem → BioSystem} {expectedOut : Inp → List (BitVec 32)}
    (spec : Kahn4CoreSpec Inp imemPred validInp feedInputs expectedOut) (p : Vec4 Nat) : Nat :=
  ((spec.pcs 0).length - p.get 0) + ((spec.pcs 1).length - p.get 1) +
  ((spec.pcs 2).length - p.get 2) + ((spec.pcs 3).length - p.get 3)

end

private theorem vec4_zero_get (c : CoreId) : (⟨0, 0, 0, 0⟩ : Vec4 Nat).get c = 0 := by
  rcases c with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem vec4_true_get (c : CoreId) : (⟨true, true, true, true⟩ : Vec4 Bool).get c = true :=
    by
  rcases c with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem mask15_enabled (bio : BioSystem)
    (h : ∀ c : CoreId, bio.coreEnabled.get c = (15#4).getLsbD c.val) :
    bio.coreEnabled = ⟨true, true, true, true⟩ := by
  rcases bio with ⟨_, ⟨e0, e1, e2, e3⟩, _, _⟩
  have h0 : e0 = true := h 0
  have h1 : e1 = true := h 1
  have h2 : e2 = true := h 2
  have h3 : e3 = true := h 3
  subst h0 h1 h2 h3
  rfl

section Kahn4Core

variable {Inp : Type} {imemPred : Vec4 Imem → Prop} {validInp : Inp → Prop}
  {feedInputs : Inp → BioSystem → BioSystem} {expectedOut : Inp → List (BitVec 32)}
  (spec : Kahn4CoreSpec Inp imemPred validInp feedInputs expectedOut)

private theorem kahn4At_tr_len {inp : Inp} {cid : CoreId} (hI : validInp inp) :
    (spec.tr inp cid).length = (spec.pcs cid).length := by
  rw [← spec.tr_pcs inp cid hI, List.length_map]

private theorem kahn4At_pc {inp : Inp} {p : Vec4 Nat} {bio : BioSystem}
    (h : Kahn4At spec inp p bio) (cid : CoreId) :
    (bio.cores.get cid).pc =
      if hk : p.get cid < (spec.pcs cid).length then
        (spec.pcs cid)[p.get cid]'hk
      else spec.endPc cid := by
  have hlen := kahn4At_tr_len spec (cid := cid) h.1
  have hle := h.2.2.1 cid
  by_cases hk : p.get cid < (spec.pcs cid).length
  · have hk' : p.get cid < (spec.tr inp cid).length := by omega
    have hst := spec.coreAt_step inp cid (p.get cid) hk' (bio.cores.get cid)
      (bio.shared.imems.get cid) bio.shared h.1 (h.2.2.2.2 cid) rfl
    have hpcEq : ((spec.tr inp cid)[p.get cid]'hk').1 = (spec.pcs cid)[p.get cid]'hk := by
      have hm := spec.tr_pcs inp cid h.1
      have h1 : ((spec.tr inp cid).map Prod.fst)[p.get cid]'(by simp; exact hk') =
          ((spec.tr inp cid)[p.get cid]'hk').1 := List.getElem_map ..
      simpa only [hm] using h1.symm
    simp only [hk, ↓reduceDIte, hst.1, hpcEq]
  · have heq : p.get cid = (spec.tr inp cid).length := by omega
    have hend := spec.coreAt_end inp cid (bio.cores.get cid) (bio.shared.imems.get cid) h.1
      (heq ▸ h.2.2.2.2 cid)
    simp only [hk, ↓reduceDIte, hend.2]

private theorem kahn4At_viewEq {inp : Inp} {p : Vec4 Nat} {s₁ s₂ : BioSystem}
    (hv : BioCryptoViewEq s₁ s₂) (h : Kahn4At spec inp p s₁) : Kahn4At spec inp p s₂ := by
  have hsc : SharedCommStateEq s₁.shared s₂.shared := by
    grind [BioCryptoViewEq, SharedCommStateEq]
  exact ⟨h.1, hv.2.1 ▸ h.2.1, h.2.2.1, spec.comm_eq inp p _ _ hsc h.2.2.2.1,
    fun cid => hv.1 ▸ hv.2.2.1 ▸ h.2.2.2.2 cid⟩

private theorem kahn4At_noQuantum {inp : Inp} {p : Vec4 Nat} {bio : BioSystem}
    (h : Kahn4At spec inp p bio) (cid : CoreId) :
    NoQuantumAccess cid (bio.cores.get cid) bio.shared := by
  have hle := h.2.2.1 cid
  by_cases hlt : p.get cid < (spec.tr inp cid).length
  · exact (spec.coreAt_step inp cid (p.get cid) hlt _ _ bio.shared h.1 (h.2.2.2.2 cid) rfl).2.2.1
  · have heq : p.get cid = (spec.tr inp cid).length := by omega
    have hend := (spec.coreAt_end inp cid _ _ h.1 (heq ▸ h.2.2.2.2 cid)).1
    unfold CoreEndState at hend
    by_cases h0 : cid = 0
    · simp only [h0, ↓reduceIte] at hend
      exact h0 ▸ noQuantumAccess_of_trapped _ _ _ hend
    · simp only [h0, ↓reduceIte] at hend
      exact (hend.2 bio.shared rfl).1

private theorem kahn4At_unblocked_step {inp : Inp} {p : Vec4 Nat} {bio : BioSystem}
    (h : Kahn4At spec inp p bio) (cid : CoreId) (clk : BitVec 30)
    (hk : p.get cid < (spec.tr inp cid).length)
    (hunb : match ((spec.tr inp cid)[p.get cid]'hk).2 with
      | .fifoPush fid _ | .fifoPushAny fid => (bio.shared.fifos.get fid).writable = true
      | .fifoPop fid _ => (bio.shared.fifos.get fid).readable = true
      | .evWait mask => (mask &&& bio.shared.aggregatedEvents) ≠ 0#32
      | _ => True) :
    Kahn4At spec inp (p.set cid (p.get cid + 1)) (stepSystem bio (.coreStep cid clk)).1 := by
  have hen : bio.coreEnabled.get cid = true := by
    rw [h.2.1]
    exact vec4_true_get cid
  have hstep := spec.coreAt_step inp cid (p.get cid) hk (bio.cores.get cid)
    (bio.shared.imems.get cid) bio.shared h.1 (h.2.2.2.2 cid) rfl
  have hcm := spec.comm_step inp p bio.shared cid hk h.1 h.2.2.2.1
  have hle' : ∀ c : CoreId, (p.set cid (p.get cid + 1)).get c ≤ (spec.tr inp c).length := by
    intro c
    by_cases hc : c = cid
    · subst hc
      rw [Vec4.get_set_same]
      omega
    · rw [Vec4.get_set_of_ne _ (Ne.symm hc)]
      exact h.2.2.1 c
  have hsys : (stepSystem bio (.coreStep cid clk)).1 =
      let r := stepCore cid (bio.cores.get cid) bio.shared { clkCount := clk }
      { bio with cores := bio.cores.set cid r.1, shared := r.2.1 } := by
    simp [stepSystem, hen]
  have hother : ∀ (c' : BioCoreState) (sh' : BioSharedState),
      (∀ o : CoreId, o ≠ cid → sh'.imems.get o = bio.shared.imems.get o) →
      spec.coreAt inp cid (p.get cid + 1) c' (sh'.imems.get cid) →
      ∀ o : CoreId, spec.coreAt inp o ((p.set cid (p.get cid + 1)).get o)
        ((bio.cores.set cid c').get o) (sh'.imems.get o) := by
    intro c' sh' ho hself o
    by_cases eqo : o = cid
    · subst eqo
      simpa [Vec4.get_set_same] using hself
    · rw [Vec4.get_set_of_ne _ (Ne.symm eqo), Vec4.get_set_of_ne _ (Ne.symm eqo), ho o eqo]
      exact h.2.2.2.2 o
  rw [hsys]
  generalize hop : ((spec.tr inp cid)[p.get cid]'hk).2 = op at hstep hcm hunb
  rcases hstep with ⟨_, _, _, _, hio⟩
  cases op with
  | pure =>
    obtain ⟨c', im', hst, hm'⟩ := hio { clkCount := clk }
    rw [hst]
    dsimp only
    refine ⟨h.1, h.2.1, hle',
      spec.comm_eq inp _ bio.shared _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hcm,
      hother c' _ (fun o hne => Vec4.get_set_of_ne _ (Ne.symm hne) im')
        (by simpa [Vec4.get_set_same] using hm')⟩
  | readClk =>
    obtain ⟨c', hst, hm'⟩ := hio { clkCount := clk }
    rw [hst]
    exact ⟨h.1, h.2.1, hle', hcm, hother c' _ (fun _ _ => rfl) hm'⟩
  | fifoPush fid val =>
    obtain ⟨c', hst, hm'⟩ := hio.2 hunb { clkCount := clk }
    rw [hst]
    exact ⟨h.1, h.2.1, hle', hcm hunb, hother c' _ (fun _ _ => rfl) hm'⟩
  | fifoPushAny fid =>
    obtain ⟨c', val, hst, hm'⟩ := hio.2 hunb { clkCount := clk }
    rw [hst]
    exact ⟨h.1, h.2.1, hle', hcm hunb val, hother c' _ (fun _ _ => rfl) hm'⟩
  | fifoPop fid val =>
    obtain ⟨⟨rest, hent⟩, hcm'⟩ := hcm hunb
    obtain ⟨c', hst, hm'⟩ := hio.2 rest hent { clkCount := clk }
    rw [hst]
    exact ⟨h.1, h.2.1, hle', hcm', hother c' _ (fun _ _ => rfl) hm'⟩
  | evSet mask =>
    obtain ⟨c', hst, hm'⟩ := hio { clkCount := clk }
    rw [hst]
    exact ⟨h.1, h.2.1, hle', hcm, hother c' _ (fun _ _ => rfl) hm'⟩
  | evClr mask =>
    obtain ⟨c', hst, hm'⟩ := hio { clkCount := clk }
    rw [hst]
    exact ⟨h.1, h.2.1, hle', hcm, hother c' _ (fun _ _ => rfl) hm'⟩
  | evWait mask =>
    obtain ⟨c', hst, hm'⟩ := hio.2 hunb { clkCount := clk }
    rw [hst]
    exact ⟨h.1, h.2.1, hle', hcm hunb, hother c' _ (fun _ _ => rfl) hm'⟩
  | halt =>
    obtain ⟨hst, hm'⟩ := hio { clkCount := clk }
    rw [hst]
    exact ⟨h.1, h.2.1, hle', hcm.2.2, hother _ _ (fun _ _ => rfl) hm'⟩

private theorem kahn4At_coreStep {inp : Inp} {p : Vec4 Nat} {bio : BioSystem}
    (h : Kahn4At spec inp p bio) (cid : CoreId) (clk : BitVec 30) :
    Kahn4At spec inp p (stepSystem bio (.coreStep cid clk)).1 ∨
    (p.get cid < (spec.tr inp cid).length ∧
      Kahn4At spec inp (p.set cid (p.get cid + 1)) (stepSystem bio (.coreStep cid clk)).1) := by
  have hen : bio.coreEnabled.get cid = true := by
    rw [h.2.1]
    exact vec4_true_get cid
  have hle := h.2.2.1 cid
  by_cases hk : p.get cid < (spec.tr inp cid).length
  · have hstep := spec.coreAt_step inp cid (p.get cid) hk (bio.cores.get cid)
      (bio.shared.imems.get cid) bio.shared h.1 (h.2.2.2.2 cid) rfl
    rcases hstep with ⟨_, _, _, _, hio⟩
    cases hop : ((spec.tr inp cid)[p.get cid]'hk).2 with
    | fifoPush fid val =>
      rw [hop] at hio
      cases hw : (bio.shared.fifos.get fid).writable with
      | false =>
        left
        have hblk := hio.1 hw { clkCount := clk }
        rwa [stepSystem_coreStep_blocked_eq bio cid clk (by rw [hblk])]
      | true => exact .inr ⟨hk, kahn4At_unblocked_step spec h cid clk hk (by rw [hop]; exact hw)⟩
    | fifoPushAny fid =>
      rw [hop] at hio
      cases hw : (bio.shared.fifos.get fid).writable with
      | false =>
        left
        have hblk := hio.1 hw { clkCount := clk }
        rwa [stepSystem_coreStep_blocked_eq bio cid clk (by rw [hblk])]
      | true => exact .inr ⟨hk, kahn4At_unblocked_step spec h cid clk hk (by rw [hop]; exact hw)⟩
    | fifoPop fid val =>
      rw [hop] at hio
      cases hr : (bio.shared.fifos.get fid).readable with
      | false =>
        left
        have hblk := hio.1 hr { clkCount := clk }
        rwa [stepSystem_coreStep_blocked_eq bio cid clk (by rw [hblk])]
      | true => exact .inr ⟨hk, kahn4At_unblocked_step spec h cid clk hk (by rw [hop]; exact hr)⟩
    | evWait mask =>
      rw [hop] at hio
      by_cases hz : (mask &&& bio.shared.aggregatedEvents) = 0#32
      · left
        have hblk := hio.1 hz { clkCount := clk }
        rwa [stepSystem_coreStep_blocked_eq bio cid clk (by rw [hblk])]
      · exact .inr ⟨hk, kahn4At_unblocked_step spec h cid clk hk (by rw [hop]; exact hz)⟩
    | pure | readClk | evSet _ | evClr _ | halt =>
      exact .inr ⟨hk, kahn4At_unblocked_step spec h cid clk hk (by rw [hop]; trivial)⟩
  · left
    have heq : p.get cid = (spec.tr inp cid).length := by omega
    have hend := (spec.coreAt_end inp cid _ _ h.1 (heq ▸ h.2.2.2.2 cid)).1
    unfold CoreEndState at hend
    by_cases h0 : cid = 0
    · simp only [h0, ↓reduceIte] at hend
      rwa [h0, stepSystem_coreStep_trapped_eq bio 0 clk (h0 ▸ hend)]
    · simp only [h0, ↓reduceIte] at hend
      have hnoop := (hend.2 bio.shared rfl).2.2 { clkCount := clk }
      have heqSys : (stepSystem bio (.coreStep cid clk)).1 = bio := by
        simp [stepSystem, hen, hnoop, vec4_set_get_same]
      rwa [heqSys]

private def schedPcTrace (cid : CoreId) : List CoreId → Vec4 Nat → List (BitVec 32)
  | [], p =>
    [if hk : p.get cid <
      (spec.pcs cid).length then (spec.pcs cid)[p.get cid]'hk else spec.endPc cid]
  | c :: rest, p =>
    (if hk : p.get cid < (spec.pcs cid).length then (spec.pcs cid)[p.get cid]'hk
     else spec.endPc cid) ::
      schedPcTrace cid rest (p.set c (p.get c + 1))

private theorem runTrace_sched_ok {inp : Inp} (sched : List CoreId) (p : Vec4 Nat)
    (bio : BioSystem) (h : Kahn4At spec inp p bio)
    (hunb : SchedUnblocked (spec.tr inp) (spec.commInv inp) sched p) :
    Kahn4At spec inp (schedProgress sched p)
      (runTrace bio (sched.map fun c => .coreStep c 0#30)) ∧
    ∀ cid : CoreId,
      corePcTrace cid bio (sched.map fun c => .coreStep c 0#30) =
        schedPcTrace spec cid sched p := by
  induction sched generalizing p bio with
  | nil =>
    exact ⟨h, fun cid => by simp [corePcTrace, schedPcTrace, kahn4At_pc spec h cid]⟩
  | cons c rest ih =>
    rcases hunb with ⟨hk, hguard, hrest⟩
    have hnext := kahn4At_unblocked_step spec h c 0#30 hk (hguard bio.shared h.2.2.2.1)
    obtain ⟨hEnd, hTr⟩ := ih (p.set c (p.get c + 1)) (stepSystem bio (.coreStep c 0#30)).1
      hnext hrest
    exact ⟨hEnd, fun cid => by
      simp only [List.map_cons, corePcTrace, schedPcTrace, kahn4At_pc spec h cid, hTr cid]⟩

private theorem kahn4At_init {inp : Inp} {bio0 : BioSystem} (hI : validInp inp)
    (hR : CryptoBioReadyState 15#4 imemPred bio0) :
    Kahn4At spec inp ⟨0, 0, 0, 0⟩ (feedInputs inp bio0) :=
  let hf := spec.feed_frame inp bio0 hI hR
  ⟨hI, mask15_enabled _ (fun c => hf.2.1.symm ▸ hR.1 c),
   fun c => by rw [vec4_zero_get]; exact Nat.zero_le _,
   spec.comm_init inp bio0 hI hR,
   fun cid => by rw [vec4_zero_get]; exact spec.coreAt_init inp bio0 cid hI hR⟩

end Kahn4Core

public section

/-- Lower any `Kahn4CoreSpec` into a zero-Kraken-TCB `MultiCoreExecSpec` (`mask = 15#4`). -/
def Kahn4CoreSpec.toMultiCoreSpec {Inp : Type} {imemPred : Vec4 Imem → Prop} {validInp : Inp → Prop}
    {feedInputs : Inp → BioSystem → BioSystem} {expectedOut : Inp → List (BitVec 32)}
    (spec : Kahn4CoreSpec Inp imemPred validInp feedInputs expectedOut) :
    MultiCoreExecSpec Inp 15#4 imemPred validInp feedInputs expectedOut where
  KInv := Kahn4Inv spec
  KDone := Core4Done
  inv_viewEq := fun _ _ _ hv ⟨p, hp⟩ => ⟨p, kahn4At_viewEq spec hv hp⟩
  done_viewEq := fun _ _ hv hd => by simpa [Core4Done, ← hv.1] using hd
  no_quantum := fun _ _ ⟨_, hp⟩ cid _ => kahn4At_noQuantum spec hp cid
  init_ok := fun _ _ hI hR => ⟨⟨0, 0, 0, 0⟩, kahn4At_init spec hI hR⟩
  coreStep_preserves := fun _ _ cid clk ⟨p, hp⟩ _ =>
    (kahn4At_coreStep spec hp cid clk).elim (fun h => ⟨p, h⟩) (fun h => ⟨_, h.2⟩)
  imem_preserved := fun _ _ ⟨_, hp⟩ =>
    (spec.imemPred_iff _).mp fun cid =>
      spec.coreAt_imem _ cid _ _ _ hp.1 (hp.2.2.1 cid) (hp.2.2.2.2 cid)
  no_pre_done_traps := fun inp _ ⟨p, hp⟩ hNotDone cid => by
    by_cases h0 : cid = 0
    · exact h0 ▸ Bool.eq_false_iff.mpr hNotDone
    · by_cases hlt : p.get cid < (spec.tr inp cid).length
      · exact (spec.coreAt_step inp cid _ hlt _ _ _ hp.1 (hp.2.2.2.2 cid) rfl).2.1
      · have heq : p.get cid = (spec.tr inp cid).length := by
          have := hp.2.2.1 cid
          omega
        have hend := (spec.coreAt_end inp cid _ _ hp.1 (heq ▸ hp.2.2.2.2 cid)).1
        simp only [CoreEndState, h0, ↓reduceIte] at hend
        exact hend.1
  done_coreStep_mono := fun _ bio cid clk _ hd hen => by
    by_cases h0 : cid = 0
    · subst h0
      simpa [Core4Done, stepSystem_coreStep_trapped_eq bio 0 clk hd] using hd
    · simp only [Core4Done, stepSystem, hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [Vec4.get_set_of_ne _ h0]
      exact hd
  done_exact_output := fun inp _ ⟨p, hp⟩ hd => by
    have hp0 : p.get 0 = (spec.tr inp 0).length := by
      have hle := hp.2.2.1 0
      by_cases hlt : p.get 0 < (spec.tr inp 0).length
      · have hnt := (spec.coreAt_step inp 0 _ hlt _ _ _ hp.1 (hp.2.2.2.2 0) rfl).2.1
        simp [Core4Done, hnt] at hd
      · omega
    exact spec.comm_done_out inp p _ hp.1 hp.2.2.1 hp0 hp.2.2.2.1
  waveEvs := spec.waveSched.map fun cid => .coreStep cid 0#30
  wave_only_coreStep := fun _ h =>
    let ⟨cid, _, hEq⟩ := List.mem_map.mp h
    ⟨cid, 0#30, hEq.symm⟩
  wave_reaches_done := fun inp bio0 hI hR => by
    have hEnd := (runTrace_sched_ok spec spec.waveSched ⟨0, 0, 0, 0⟩ _ (kahn4At_init spec hI hR)
      (spec.wave_unblocked inp hI)).1
    have hp0 : (schedProgress spec.waveSched ⟨0, 0, 0, 0⟩).get 0 = (spec.tr inp 0).length := by
      rw [spec.wave_reaches_c0_end, ← kahn4At_tr_len spec (cid := 0) hI]
    have hend := (spec.coreAt_end inp 0 _ _ hEnd.1 (hp0 ▸ hEnd.2.2.2.2 0)).1
    simpa [Core4Done, CoreEndState] using hend
  wave_pc_ct := fun inp₁ inp₂ bio0 hI1 hI2 hR cid => by
    have h1 := (runTrace_sched_ok spec spec.waveSched ⟨0, 0, 0, 0⟩ _ (kahn4At_init spec hI1 hR)
      (spec.wave_unblocked inp₁ hI1)).2 cid
    have h2 := (runTrace_sched_ok spec spec.waveSched ⟨0, 0, 0, 0⟩ _ (kahn4At_init spec hI2 hR)
      (spec.wave_unblocked inp₂ hI2)).2 cid
    exact h1.trans h2.symm

/-- Construct a complete zero-Kraken-TCB `BioCryptoOpContract` (`mask = 15#4`) from any
`Kahn4CoreSpec`. -/
def mkKahn4CoreBioContract {Inp : Type} {imemPred : Vec4 Imem → Prop} {validInp : Inp → Prop}
    {feedInputs : Inp → BioSystem → BioSystem} {expectedOut : Inp → List (BitVec 32)}
    (spec : Kahn4CoreSpec Inp imemPred validInp feedInputs expectedOut) :
    BioCryptoOpContract Inp 15#4 imemPred validInp feedInputs expectedOut :=
  mkMultiCoreBioContract spec.toMultiCoreSpec

/-- `Safely` safety theorem for any `Kahn4CoreSpec`. -/
theorem kahn4Core_safely {Inp : Type} {imemPred : Vec4 Imem → Prop} {validInp : Inp → Prop}
    {feedInputs : Inp → BioSystem → BioSystem} {expectedOut : Inp → List (BitVec 32)}
    (spec : Kahn4CoreSpec Inp imemPred validInp feedInputs expectedOut)
    {inp : Inp} {bio0 : BioSystem} (hI : validInp inp)
    (hR : CryptoBioReadyState 15#4 imemPred bio0) :
    Safely cryptoEnvStepTrans
      (fun bio => Core4Done bio ∧
        (bio.shared.fifos.get ⟨2, by decide⟩).entries = expectedOut inp ∧
        (bio.shared.fifos.get ⟨3, by decide⟩).entries.length = 1)
      (feedInputs inp bio0) :=
  multiCore_safely spec.toMultiCoreSpec hI hR

/-- `LiveRank` fair termination for any `Kahn4CoreSpec` (weak fairness on productive steps). -/
theorem kahn4Core_fair_terminates {Inp : Type} {imemPred : Vec4 Imem → Prop} {validInp : Inp → Prop}
    {feedInputs : Inp → BioSystem → BioSystem} {expectedOut : Inp → List (BitVec 32)}
    (spec : Kahn4CoreSpec Inp imemPred validInp feedInputs expectedOut)
    {inp : Inp} {bio0 : BioSystem} (hI : validInp inp)
    (hR : CryptoBioReadyState 15#4 imemPred bio0)
    (rank : BioSystem → Nat)
    (hRankView : ∀ s₁ s₂, BioCryptoViewEq s₁ s₂ → rank s₁ = rank s₂)
    (hRankCore : ∀ bio cid clk, Kahn4Inv spec inp bio → bio.coreEnabled.get cid = true →
      rank (stepSystem bio (.coreStep cid clk)).1 ≤ rank bio)
    (hRankZero : ∀ bio, Kahn4Inv spec inp bio → rank bio = 0 → Core4Done bio)
    (tr : Nat → BioSystem) (evs : Nat → BioEvent)
    (h0 : tr 0 = feedInputs inp bio0) (hEv : ∀ i, IsCryptoEnvBioEvent (evs i))
    (hStep : ∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1)
    (hFair : WeakFairOn (fun i => 0 < rank (tr i))
      (fun i => rank (tr (i + 1)) < rank (tr i))) :
    LeadsTo (fun _ => True)
      (fun i => Core4Done (tr i) ∧
        ((tr i).shared.fifos.get ⟨2, by decide⟩).entries = expectedOut inp ∧
        ((tr i).shared.fifos.get ⟨3, by decide⟩).entries.length = 1) :=
  multiCore_fair_terminates spec.toMultiCoreSpec hI hR rank hRankView hRankCore hRankZero
    tr evs h0 hEv hStep hFair

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio
