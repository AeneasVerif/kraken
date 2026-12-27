/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.KahnExec

/-!
# Generalized 4-Core Kahn Engine, Communication Projection & Epoch Composition
  (`Ed25519_4Bio.KahnEngine`)

Zero-Kraken-TCB multi-core Kahn infrastructure extending `KahnExec` for exact RTL-cycle-balanced
4-core BIO firmware (where per-core PC lengths inside cycle-balanced `addsub_ct` / `c2_madd`
branches may vary by 1–2 instructions while communication traces and PicoRV32 RTL cycle counts
remain 100% secret-independent):
1. `Ed4KahnSpec`: generalized 4-core Kahn spec yielding arbitrary-interleaving `Ed4KahnInv`,
   constructive `.coreStep`-only reachability (`ed4Kahn_reaches_done`), `Safely`
   (`ed4Kahn_safely`), and `LiveRank` fair termination (`ed4Kahn_fair_terminates`) with an
   automatic view-invariant minimum-remaining-steps rank (`ed4KahnRank`).
2. `commProj` / `commCount` / `liftCommSched`: projects full ~80k-step instruction traces onto
   their pure communication-op streams (`BioIoOp.isComm`), automatically lifting any
   communication-level invariant and schedule back to full instruction-level `BioSystemSteps`.
3. `KahnEpoch` & `KahnEpoch.seq`: compositional barrier-delimited epoch combinator so each
   phase (`Phase 1`, `madd_lo + pt_dbl`, `madd_hi`, `madd_lo_final`, `Phase 4 + 5`) is verified
   in isolation and composed sequentially under full arbitrary interleaving.
4. `FifoWindow` & `evBit_and_aggregatedEvents`: reusable SPSC FIFO-window and 24-bit hardware
   event lemmas.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio

open Kraken
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

/-! ## 1. Generalized 4-Core Kahn Spec (`Ed4KahnSpec`) -/

/-- **Generalized 4-Core Kahn Execution Specification (`Ed4KahnSpec`):**
Same zero-Kraken-TCB safety/liveness core as `Kahn4CoreSpec`, allowing `waveSched` and trace
lengths to vary by branch-balanced `c.nop`s while keeping exact arbitrary-interleaving safety,
constructive `.coreStep`-only reachability, `Safely`, and `LiveRank` fair termination. -/
structure Ed4KahnSpec (Inp : Type) (imemPred : Vec4 Imem → Prop) (validInp : Inp → Prop)
    (feedInputs : Inp → BioSystem → BioSystem) (expectedOut : Inp → List (BitVec 32)) where
  coreImemOk : CoreId → Imem → Prop
  imemPred_iff : ∀ imems : Vec4 Imem, (∀ cid : CoreId, coreImemOk cid (imems.get cid)) ↔
    imemPred imems
  feed_frame : ∀ inp bio0, validInp inp → CryptoBioReadyState 15#4 imemPred bio0 →
    (feedInputs inp bio0).cores = bio0.cores ∧
    (feedInputs inp bio0).coreEnabled = bio0.coreEnabled ∧
    (feedInputs inp bio0).shared.imems = bio0.shared.imems
  endPc : CoreId → BitVec 32
  tr : Inp → CoreId → List (BitVec 32 × BioIoOp)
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
  waveSched : Inp → List CoreId
  wave_unblocked : ∀ inp, validInp inp →
    SchedUnblocked (tr inp) (commInv inp) (waveSched inp) ⟨0, 0, 0, 0⟩
  wave_reaches_c0_end : ∀ inp, validInp inp →
    (schedProgress (waveSched inp) ⟨0, 0, 0, 0⟩).get 0 = (tr inp 0).length

/-- Core states match progress vector `p` under `spec : Ed4KahnSpec`. -/
def Ed4KahnAt {Inp : Type} {imemPred : Vec4 Imem → Prop} {validInp : Inp → Prop}
    {feedInputs : Inp → BioSystem → BioSystem} {expectedOut : Inp → List (BitVec 32)}
    (spec : Ed4KahnSpec Inp imemPred validInp feedInputs expectedOut)
    (inp : Inp) (p : Vec4 Nat) (bio : BioSystem) : Prop :=
  validInp inp ∧
  bio.coreEnabled = ⟨true, true, true, true⟩ ∧
  (∀ cid : CoreId, p.get cid ≤ (spec.tr inp cid).length) ∧
  spec.commInv inp p bio.shared ∧
  ∀ cid : CoreId, spec.coreAt inp cid (p.get cid) (bio.cores.get cid) (bio.shared.imems.get cid)

/-- Existential arbitrary-interleaving invariant for `Ed4KahnSpec`. -/
def Ed4KahnInv {Inp : Type} {imemPred : Vec4 Imem → Prop} {validInp : Inp → Prop}
    {feedInputs : Inp → BioSystem → BioSystem} {expectedOut : Inp → List (BitVec 32)}
    (spec : Ed4KahnSpec Inp imemPred validInp feedInputs expectedOut)
    (inp : Inp) (bio : BioSystem) : Prop :=
  ∃ p : Vec4 Nat, Ed4KahnAt spec inp p bio

/-- Total remaining steps across all 4 cores at progress `p`. -/
noncomputable def ed4KahnRem {Inp : Type} {imemPred : Vec4 Imem → Prop} {validInp : Inp → Prop}
    {feedInputs : Inp → BioSystem → BioSystem} {expectedOut : Inp → List (BitVec 32)}
    (spec : Ed4KahnSpec Inp imemPred validInp feedInputs expectedOut)
    (inp : Inp) (p : Vec4 Nat) : Nat :=
  ((spec.tr inp 0).length - p.get 0) + ((spec.tr inp 1).length - p.get 1) +
  ((spec.tr inp 2).length - p.get 2) + ((spec.tr inp 3).length - p.get 3)

/-- Bounded minimum natural number `≤ bound` satisfying `P` (falls back to `bound`). -/
noncomputable def findMin (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let m := findMin P n
    @ite Nat (P m) (Classical.propDecidable _) m (n + 1)

private theorem findMin_le_self (P : Nat → Prop) : ∀ m, findMin P m ≤ m
  | 0 => Nat.le_refl 0
  | j + 1 => by
    unfold findMin
    dsimp only
    split
    · exact Nat.le_trans (findMin_le_self P j) (Nat.le_succ j)
    · exact Nat.le_refl _

private theorem findMin_spec (P : Nat → Prop) :
    ∀ n, (∃ k, k ≤ n ∧ P k) → P (findMin P n)
  | 0, ⟨k, hk, hp⟩ => by
    have : k = 0 := by omega
    subst this
    exact hp
  | n + 1, ⟨k, hk, hp⟩ => by
    unfold findMin
    dsimp only
    by_cases hm : P (findMin P n)
    · simp only [hm, ↓reduceIte]
    · simp only [hm, ↓reduceIte]
      by_cases hle : k ≤ n
      · exact absurd (findMin_spec P n ⟨k, hle, hp⟩) hm
      · have : k = n + 1 := by omega
        subst this
        exact hp

private theorem findMin_le (P : Nat → Prop) :
    ∀ n k, k ≤ n → P k → findMin P n ≤ k
  | 0, k, _, _ => Nat.zero_le k
  | n + 1, k, hk, hp => by
    unfold findMin
    dsimp only
    by_cases hm : P (findMin P n)
    · simp only [hm, ↓reduceIte]
      by_cases hle : k ≤ n
      · exact findMin_le P n k hle hp
      · have hbn := findMin_le_self P n
        omega
    · simp only [hm, ↓reduceIte]
      by_cases hle : k ≤ n
      · exact absurd (findMin_spec P n ⟨k, hle, hp⟩) hm
      · omega

private theorem findMin_congr {P Q : Nat → Prop} :
    ∀ n, (∀ k, k ≤ n → (P k ↔ Q k)) → findMin P n = findMin Q n
  | 0, _ => rfl
  | n + 1, hiff => by
    unfold findMin
    dsimp only
    have ih := findMin_congr n (fun k hk => hiff k (by omega))
    have hbn := findMin_le_self P n
    rw [ih]
    by_cases hm : Q (findMin Q n)
    · have hp : P (findMin Q n) := (hiff _ (by omega)).mpr hm
      simp only [hp, hm, ↓reduceIte]
    · have hp : ¬ P (findMin Q n) := fun h => hm ((hiff _ (by omega)).mp h)
      simp only [hp, hm, ↓reduceIte]

/-- Minimum remaining step count across all valid progress vectors matching `bio`. -/
noncomputable def ed4KahnRank {Inp : Type} {imemPred : Vec4 Imem → Prop} {validInp : Inp → Prop}
    {feedInputs : Inp → BioSystem → BioSystem} {expectedOut : Inp → List (BitVec 32)}
    (spec : Ed4KahnSpec Inp imemPred validInp feedInputs expectedOut)
    (inp : Inp) (bio : BioSystem) : Nat :=
  let maxRem := (spec.tr inp 0).length + (spec.tr inp 1).length +
    (spec.tr inp 2).length + (spec.tr inp 3).length
  findMin (fun n => ∃ p : Vec4 Nat, Ed4KahnAt spec inp p bio ∧ ed4KahnRem spec inp p = n) maxRem

end

private theorem vec4_zero_get' (c : CoreId) : (⟨0, 0, 0, 0⟩ : Vec4 Nat).get c = 0 := by
  rcases c with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem vec4_true_get' (c : CoreId) : (⟨true, true, true, true⟩ : Vec4 Bool).get c = true :=
    by
  rcases c with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem mask15_enabled' (bio : BioSystem)
    (h : ∀ c : CoreId, bio.coreEnabled.get c = (15#4).getLsbD c.val) :
    bio.coreEnabled = ⟨true, true, true, true⟩ := by
  rcases bio with ⟨_, ⟨e0, e1, e2, e3⟩, _, _⟩
  have h0 : e0 = true := h 0
  have h1 : e1 = true := h 1
  have h2 : e2 = true := h 2
  have h3 : e3 = true := h 3
  subst h0 h1 h2 h3
  rfl

section Ed4KahnSection

variable {Inp : Type} {imemPred : Vec4 Imem → Prop} {validInp : Inp → Prop}
  {feedInputs : Inp → BioSystem → BioSystem} {expectedOut : Inp → List (BitVec 32)}
  (spec : Ed4KahnSpec Inp imemPred validInp feedInputs expectedOut)

private theorem ed4KahnAt_viewEq {inp : Inp} {p : Vec4 Nat} {s₁ s₂ : BioSystem}
    (hv : BioCryptoViewEq s₁ s₂) (h : Ed4KahnAt spec inp p s₁) : Ed4KahnAt spec inp p s₂ := by
  have hsc : SharedCommStateEq s₁.shared s₂.shared := by
    grind [BioCryptoViewEq, SharedCommStateEq]
  exact ⟨h.1, hv.2.1 ▸ h.2.1, h.2.2.1, spec.comm_eq inp p _ _ hsc h.2.2.2.1,
    fun cid => hv.1 ▸ hv.2.2.1 ▸ h.2.2.2.2 cid⟩

private theorem ed4KahnAt_noQuantum {inp : Inp} {p : Vec4 Nat} {bio : BioSystem}
    (h : Ed4KahnAt spec inp p bio) (cid : CoreId) :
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

private theorem ed4KahnAt_unblocked_step {inp : Inp} {p : Vec4 Nat} {bio : BioSystem}
    (h : Ed4KahnAt spec inp p bio) (cid : CoreId) (clk : BitVec 30)
    (hk : p.get cid < (spec.tr inp cid).length)
    (hunb : match ((spec.tr inp cid)[p.get cid]'hk).2 with
      | .fifoPush fid _ | .fifoPushAny fid => (bio.shared.fifos.get fid).writable = true
      | .fifoPop fid _ => (bio.shared.fifos.get fid).readable = true
      | .evWait mask => (mask &&& bio.shared.aggregatedEvents) ≠ 0#32
      | _ => True) :
    Ed4KahnAt spec inp (p.set cid (p.get cid + 1)) (stepSystem bio (.coreStep cid clk)).1 := by
  have hen : bio.coreEnabled.get cid = true := by
    rw [h.2.1]
    exact vec4_true_get' cid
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

private theorem ed4KahnAt_coreStep {inp : Inp} {p : Vec4 Nat} {bio : BioSystem}
    (h : Ed4KahnAt spec inp p bio) (cid : CoreId) (clk : BitVec 30) :
    Ed4KahnAt spec inp p (stepSystem bio (.coreStep cid clk)).1 ∨
    (p.get cid < (spec.tr inp cid).length ∧
      Ed4KahnAt spec inp (p.set cid (p.get cid + 1)) (stepSystem bio (.coreStep cid clk)).1) := by
  have hen : bio.coreEnabled.get cid = true := by
    rw [h.2.1]
    exact vec4_true_get' cid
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
      | true => exact .inr ⟨hk, ed4KahnAt_unblocked_step spec h cid clk hk (by rw [hop]; exact hw)⟩
    | fifoPushAny fid =>
      rw [hop] at hio
      cases hw : (bio.shared.fifos.get fid).writable with
      | false =>
        left
        have hblk := hio.1 hw { clkCount := clk }
        rwa [stepSystem_coreStep_blocked_eq bio cid clk (by rw [hblk])]
      | true => exact .inr ⟨hk, ed4KahnAt_unblocked_step spec h cid clk hk (by rw [hop]; exact hw)⟩
    | fifoPop fid val =>
      rw [hop] at hio
      cases hr : (bio.shared.fifos.get fid).readable with
      | false =>
        left
        have hblk := hio.1 hr { clkCount := clk }
        rwa [stepSystem_coreStep_blocked_eq bio cid clk (by rw [hblk])]
      | true => exact .inr ⟨hk, ed4KahnAt_unblocked_step spec h cid clk hk (by rw [hop]; exact hr)⟩
    | evWait mask =>
      rw [hop] at hio
      by_cases hz : (mask &&& bio.shared.aggregatedEvents) = 0#32
      · left
        have hblk := hio.1 hz { clkCount := clk }
        rwa [stepSystem_coreStep_blocked_eq bio cid clk (by rw [hblk])]
      · exact .inr ⟨hk, ed4KahnAt_unblocked_step spec h cid clk hk (by rw [hop]; exact hz)⟩
    | pure | readClk | evSet _ | evClr _ | halt =>
      exact .inr ⟨hk, ed4KahnAt_unblocked_step spec h cid clk hk (by rw [hop]; trivial)⟩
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

private theorem ed4KahnAt_init {inp : Inp} {bio0 : BioSystem} (hI : validInp inp)
    (hR : CryptoBioReadyState 15#4 imemPred bio0) :
    Ed4KahnAt spec inp ⟨0, 0, 0, 0⟩ (feedInputs inp bio0) :=
  let hf := spec.feed_frame inp bio0 hI hR
  ⟨hI, mask15_enabled' _ (fun c => hf.2.1.symm ▸ hR.1 c),
   fun c => by rw [vec4_zero_get']; exact Nat.zero_le _,
   spec.comm_init inp bio0 hI hR,
   fun cid => by rw [vec4_zero_get']; exact spec.coreAt_init inp bio0 cid hI hR⟩

private theorem ed4Kahn_runTrace_sched {inp : Inp} (sched : List CoreId) (p : Vec4 Nat)
    (bio : BioSystem) (h : Ed4KahnAt spec inp p bio)
    (hunb : SchedUnblocked (spec.tr inp) (spec.commInv inp) sched p) :
    Ed4KahnAt spec inp (schedProgress sched p)
      (runTrace bio (sched.map fun c => .coreStep c 0#30)) := by
  induction sched generalizing p bio with
  | nil => exact h
  | cons c rest ih =>
    rcases hunb with ⟨hk, hguard, hrest⟩
    have hnext := ed4KahnAt_unblocked_step spec h c 0#30 hk (hguard bio.shared h.2.2.2.1)
    exact ih (p.set c (p.get c + 1)) (stepSystem bio (.coreStep c 0#30)).1 hnext hrest

private theorem ed4KahnRem_set_succ {inp : Inp} {p : Vec4 Nat} {cid : CoreId}
    (hle : ∀ c : CoreId, p.get c ≤ (spec.tr inp c).length)
    (hlt : p.get cid < (spec.tr inp cid).length) :
    ed4KahnRem spec inp (p.set cid (p.get cid + 1)) < ed4KahnRem spec inp p := by
  unfold ed4KahnRem
  rcases p with ⟨p0, p1, p2, p3⟩
  have h0 : p0 ≤ (spec.tr inp 0).length := hle 0
  have h1 : p1 ≤ (spec.tr inp 1).length := hle 1
  have h2 : p2 ≤ (spec.tr inp 2).length := hle 2
  have h3 : p3 ≤ (spec.tr inp 3).length := hle 3
  rcases cid with ⟨n, hn⟩
  match n, hn with
  | 0, _ =>
    change p0 < (spec.tr inp 0).length at hlt
    change ((spec.tr inp 0).length - (p0 + 1)) + ((spec.tr inp 1).length - p1) +
      ((spec.tr inp 2).length - p2) + ((spec.tr inp 3).length - p3) <
      ((spec.tr inp 0).length - p0) + ((spec.tr inp 1).length - p1) +
      ((spec.tr inp 2).length - p2) + ((spec.tr inp 3).length - p3)
    omega
  | 1, _ =>
    change p1 < (spec.tr inp 1).length at hlt
    change ((spec.tr inp 0).length - p0) + ((spec.tr inp 1).length - (p1 + 1)) +
      ((spec.tr inp 2).length - p2) + ((spec.tr inp 3).length - p3) <
      ((spec.tr inp 0).length - p0) + ((spec.tr inp 1).length - p1) +
      ((spec.tr inp 2).length - p2) + ((spec.tr inp 3).length - p3)
    omega
  | 2, _ =>
    change p2 < (spec.tr inp 2).length at hlt
    change ((spec.tr inp 0).length - p0) + ((spec.tr inp 1).length - p1) +
      ((spec.tr inp 2).length - (p2 + 1)) + ((spec.tr inp 3).length - p3) <
      ((spec.tr inp 0).length - p0) + ((spec.tr inp 1).length - p1) +
      ((spec.tr inp 2).length - p2) + ((spec.tr inp 3).length - p3)
    omega
  | 3, _ =>
    change p3 < (spec.tr inp 3).length at hlt
    change ((spec.tr inp 0).length - p0) + ((spec.tr inp 1).length - p1) +
      ((spec.tr inp 2).length - p2) + ((spec.tr inp 3).length - (p3 + 1)) <
      ((spec.tr inp 0).length - p0) + ((spec.tr inp 1).length - p1) +
      ((spec.tr inp 2).length - p2) + ((spec.tr inp 3).length - p3)
    omega

public section

theorem ed4Kahn_init_ok (inp : Inp) (bio0 : BioSystem)
    (hI : validInp inp) (hR : CryptoBioReadyState 15#4 imemPred bio0) :
    Ed4KahnInv spec inp (feedInputs inp bio0) :=
  ⟨⟨0, 0, 0, 0⟩, ed4KahnAt_init spec hI hR⟩

theorem ed4Kahn_step_preserves (inp : Inp) (bio : BioSystem) (ev : BioEvent)
    (hInv : Ed4KahnInv spec inp bio) (hEv : IsCryptoEnvBioEvent ev) :
    Ed4KahnInv spec inp (stepSystem bio ev).1 := by
  rcases hInv with ⟨p, hp⟩
  exact cryptoEnv_step_dispatch hEv (fun cid _ => ed4KahnAt_noQuantum spec hp cid)
    (fun _ hv => ⟨p, ed4KahnAt_viewEq spec hv hp⟩)
    (fun cid clk _ =>
      (ed4KahnAt_coreStep spec hp cid clk).elim (fun h => ⟨p, h⟩) (fun h => ⟨_, h.2⟩))

theorem ed4Kahn_imem_preserved (inp : Inp) (bio : BioSystem)
    (hInv : Ed4KahnInv spec inp bio) : imemPred bio.shared.imems := by
  rcases hInv with ⟨_, hp⟩
  exact (spec.imemPred_iff _).mp fun cid =>
    spec.coreAt_imem _ cid _ _ _ hp.1 (hp.2.2.1 cid) (hp.2.2.2.2 cid)

theorem ed4Kahn_aux_cores_untrapped (inp : Inp) (bio : BioSystem)
    (hInv : Ed4KahnInv spec inp bio) (cid : CoreId) (hne : cid ≠ 0) :
    (bio.cores.get cid).trapped = false := by
  rcases hInv with ⟨p, hp⟩
  by_cases hlt : p.get cid < (spec.tr inp cid).length
  · exact (spec.coreAt_step inp cid _ hlt _ _ _ hp.1 (hp.2.2.2.2 cid) rfl).2.1
  · have heq : p.get cid = (spec.tr inp cid).length := by
      have := hp.2.2.1 cid
      omega
    have hend := (spec.coreAt_end inp cid _ _ hp.1 (heq ▸ hp.2.2.2.2 cid)).1
    simp only [CoreEndState, hne, ↓reduceIte] at hend
    exact hend.1

theorem ed4Kahn_no_pre_done_traps (inp : Inp) (bio : BioSystem)
    (hInv : Ed4KahnInv spec inp bio) (hNotDone : ¬ Core4Done bio) (cid : CoreId) :
    (bio.cores.get cid).trapped = false := by
  by_cases h0 : cid = 0
  · exact h0 ▸ Bool.eq_false_iff.mpr hNotDone
  · exact ed4Kahn_aux_cores_untrapped spec inp bio hInv cid h0

theorem ed4Kahn_done_mono (inp : Inp) (bio : BioSystem) (ev : BioEvent)
    (hInv : Ed4KahnInv spec inp bio) (hDone : Core4Done bio) (hEv : IsCryptoEnvBioEvent ev) :
    Core4Done (stepSystem bio ev).1 := by
  rcases hInv with ⟨_, hp⟩
  refine cryptoEnv_step_dispatch hEv (fun cid _ => ed4KahnAt_noQuantum spec hp cid)
    (fun _ hv => by simpa [Core4Done, ← hv.1] using hDone)
    (fun cid clk hen => ?_)
  by_cases h0 : cid = 0
  · subst h0
    simpa [Core4Done, stepSystem_coreStep_trapped_eq bio 0 clk hDone] using hDone
  · simp only [Core4Done, stepSystem, hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [Vec4.get_set_of_ne _ h0]
    exact hDone

theorem ed4Kahn_done_exact_output (inp : Inp) (bio : BioSystem)
    (hInv : Ed4KahnInv spec inp bio) (hDone : Core4Done bio) :
    (bio.shared.fifos.get ⟨2, by decide⟩).entries = expectedOut inp ∧
    (expectedOut inp).length = 8 ∧
    (bio.shared.fifos.get ⟨3, by decide⟩).entries.length = 1 := by
  rcases hInv with ⟨p, hp⟩
  have hp0 : p.get 0 = (spec.tr inp 0).length := by
    have hle := hp.2.2.1 0
    by_cases hlt : p.get 0 < (spec.tr inp 0).length
    · have hnt := (spec.coreAt_step inp 0 _ hlt _ _ _ hp.1 (hp.2.2.2.2 0) rfl).2.1
      simp [Core4Done, hnt] at hDone
    · omega
  exact spec.comm_done_out inp p _ hp.1 hp.2.2.1 hp0 hp.2.2.2.1

theorem ed4Kahn_reaches_done (inp : Inp) (bio0 : BioSystem)
    (hI : validInp inp) (hR : CryptoBioReadyState 15#4 imemPred bio0) :
    let evs := (spec.waveSched inp).map fun cid => BioEvent.coreStep cid 0#30
    let bioDone := runTrace (feedInputs inp bio0) evs
    (∀ ev ∈ evs, IsCryptoEnvBioEvent ev) ∧
    BioSystemSteps evs (feedInputs inp bio0) bioDone ∧
    Core4Done bioDone ∧
    (bioDone.shared.fifos.get ⟨2, by decide⟩).entries = expectedOut inp ∧
    (bioDone.shared.fifos.get ⟨3, by decide⟩).entries.length = 1 := by
  have hEnd := ed4Kahn_runTrace_sched spec (spec.waveSched inp) ⟨0, 0, 0, 0⟩ _
    (ed4KahnAt_init spec hI hR) (spec.wave_unblocked inp hI)
  have hp0 := spec.wave_reaches_c0_end inp hI
  have hDone : Core4Done (runTrace (feedInputs inp bio0)
      ((spec.waveSched inp).map fun cid => .coreStep cid 0#30)) := by
    have hend := (spec.coreAt_end inp 0 _ _ hEnd.1 (hp0 ▸ hEnd.2.2.2.2 0)).1
    simpa [Core4Done, CoreEndState] using hend
  have hOut := ed4Kahn_done_exact_output spec inp _ ⟨_, hEnd⟩ hDone
  refine ⟨fun ev h => ?_, bioSystemSteps_of_runTrace _ _, hDone, hOut.1, hOut.2.2⟩
  rcases List.mem_map.mp h with ⟨_, _, rfl⟩
  trivial

include spec in
/-- Arbitrary-interleaving `Safely` theorem for any `Ed4KahnSpec`. -/
theorem ed4Kahn_safely {inp : Inp} {bio0 : BioSystem}
    (hI : validInp inp) (hR : CryptoBioReadyState 15#4 imemPred bio0) :
    Safely cryptoEnvStepTrans
      (fun bio => Core4Done bio ∧
        (bio.shared.fifos.get ⟨2, by decide⟩).entries = expectedOut inp ∧
        (bio.shared.fifos.get ⟨3, by decide⟩).entries.length = 1)
      (feedInputs inp bio0) :=
  ⟨Ed4KahnInv spec inp, ed4Kahn_init_ok spec inp bio0 hI hR, fun y hy =>
    (Classical.em (Core4Done y)).elim
      (fun hd =>
        let ⟨h2, _, h3⟩ := ed4Kahn_done_exact_output spec inp y hy hd
        .inl ⟨hd, h2, h3⟩)
      (fun _ => .inr ⟨Ed4KahnInv spec inp,
        fun _ hEv => ed4Kahn_step_preserves spec inp y _ hy hEv, fun _ => id⟩)⟩

/-- `LiveRank` fair termination for any `Ed4KahnSpec` using `ed4KahnRank`. -/
theorem ed4Kahn_fair_terminates {inp : Inp} {bio0 : BioSystem}
    (hI : validInp inp) (hR : CryptoBioReadyState 15#4 imemPred bio0)
    (tr : Nat → BioSystem) (evs : Nat → BioEvent)
    (h0 : tr 0 = feedInputs inp bio0)
    (hEv : ∀ i, IsCryptoEnvBioEvent (evs i))
    (hStep : ∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1)
    (hFair : WeakFairOn (fun i => 0 < ed4KahnRank spec inp (tr i))
      (fun i => ed4KahnRank spec inp (tr (i + 1)) < ed4KahnRank spec inp (tr i))) :
    LeadsTo (fun _ => True)
      (fun i => Core4Done (tr i) ∧
        ((tr i).shared.fifos.get ⟨2, by decide⟩).entries = expectedOut inp ∧
        ((tr i).shared.fifos.get ⟨3, by decide⟩).entries.length = 1) := by
  let maxRem := (spec.tr inp 0).length + (spec.tr inp 1).length +
    (spec.tr inp 2).length + (spec.tr inp 3).length
  have hRemLe : ∀ p, ed4KahnRem spec inp p ≤ maxRem := fun _ => by
    unfold ed4KahnRem
    omega
  have hInv : ∀ i, Ed4KahnInv spec inp (tr i) := fun i => by
    induction i with
    | zero => exact h0 ▸ ed4Kahn_init_ok spec inp bio0 hI hR
    | succ i ih => exact hStep i ▸ ed4Kahn_step_preserves spec inp (tr i) (evs i) ih (hEv i)
  have hRankView : ∀ s₁ s₂, BioCryptoViewEq s₁ s₂ →
      ed4KahnRank spec inp s₁ = ed4KahnRank spec inp s₂ := fun s₁ s₂ hv =>
    findMin_congr maxRem fun n _ =>
      ⟨fun ⟨p, hp, hr⟩ => ⟨p, ed4KahnAt_viewEq spec hv hp, hr⟩,
       fun ⟨p, hp, hr⟩ => ⟨p, ed4KahnAt_viewEq spec hv.symm hp, hr⟩⟩
  have hRankCore : ∀ bio cid clk, Ed4KahnInv spec inp bio →
      ed4KahnRank spec inp (stepSystem bio (.coreStep cid clk)).1 ≤ ed4KahnRank spec inp bio := by
    intro bio cid clk ⟨p0, hp0⟩
    obtain ⟨p, hp, hrem⟩ :=
      findMin_spec (fun n => ∃ p, Ed4KahnAt spec inp p bio ∧ ed4KahnRem spec inp p = n) maxRem
        ⟨ed4KahnRem spec inp p0, hRemLe p0, p0, hp0, rfl⟩
    change ed4KahnRem spec inp p = ed4KahnRank spec inp bio at hrem
    have hnext := ed4KahnAt_coreStep spec hp cid clk
    rcases hnext with hsame | ⟨hlt, hinc⟩
    · exact findMin_le _ maxRem (ed4KahnRank spec inp bio)
        (hrem ▸ hRemLe p) ⟨p, hsame, hrem⟩
    · exact Nat.le_trans
        (findMin_le _ maxRem (ed4KahnRem spec inp _) (hRemLe _) ⟨_, hinc, rfl⟩)
        (hrem ▸ Nat.le_of_lt (ed4KahnRem_set_succ spec hp.2.2.1 hlt))
  have hMono : ∀ i, ed4KahnRank spec inp (tr (i + 1)) ≤ ed4KahnRank spec inp (tr i) := fun i =>
    hStep i ▸ cryptoEnv_step_dispatch
      (P := fun s => ed4KahnRank spec inp s ≤ ed4KahnRank spec inp (tr i))
      (hEv i)
      (fun cid _ =>
        let ⟨_, hp⟩ := hInv i
        ed4KahnAt_noQuantum spec hp cid)
      (fun _ hv => Nat.le_of_eq (hRankView _ _ hv).symm)
      (fun cid clk _ => hRankCore (tr i) cid clk (hInv i))
  refine (leadsTo_rank_zero_of_wf1 (fun i => ed4KahnRank spec inp (tr i)) hMono hFair).mono
    (fun _ => id) fun i hz => ?_
  rcases hInv i with ⟨p0, hp0⟩
  obtain ⟨p, hp, hrem⟩ :=
    findMin_spec (fun n => ∃ p, Ed4KahnAt spec inp p (tr i) ∧ ed4KahnRem spec inp p = n) maxRem
      ⟨ed4KahnRem spec inp p0, hRemLe p0, p0, hp0, rfl⟩
  change ed4KahnRem spec inp p = ed4KahnRank spec inp (tr i) at hrem
  rw [hz] at hrem
  have hp0Eq : p.get 0 = (spec.tr inp 0).length := by
    have hle := hp.2.2.1 0
    unfold ed4KahnRem at hrem
    omega
  have hDone : Core4Done (tr i) := by
    have hend := (spec.coreAt_end inp 0 _ _ hp.1 (hp0Eq ▸ hp.2.2.2.2 0)).1
    simpa [Core4Done, CoreEndState] using hend
  have hOut := ed4Kahn_done_exact_output spec inp (tr i) ⟨p, hp⟩ hDone
  exact ⟨hDone, hOut.1, hOut.2.2⟩

/-- Predicate asserting that communication op `op` is currently enabled (unblocked) in `sh`. -/
@[expose] def CommOpEnabled (op : BioIoOp) (sh : BioSharedState) : Prop :=
  match op with
  | .fifoPush fid _ | .fifoPushAny fid => (sh.fifos.get fid).writable = true
  | .fifoPop fid _ => (sh.fifos.get fid).readable = true
  | .evWait mask => (mask &&& sh.aggregatedEvents) ≠ 0#32
  | _ => True

/-- Per-core scheduler fairness: every BIO core `cid : CoreId` is scheduled infinitely often. -/
@[expose] def CoreFair (evs : Nat → BioEvent) : Prop :=
  ∀ cid : CoreId, ∀ i : Nat, ∃ j, i ≤ j ∧ ∃ clk, evs j = .coreStep cid clk

/-- **Real Per-Core Fairness Liveness (`ed4Kahn_fair_terminates_of_coreFair`):**
Given a progress witness (`hProg`) picking an unblocked core `cid` at every unfinished progress
vector `p`, standard per-core scheduler fairness (`CoreFair`) guarantees termination to `Core4Done`
with exact output `expectedOut inp`, `FIFO3.length = 1`, and clean auxiliary cores
(`∀ c ≠ 0, trapped = false`) — with ZERO rank-decrease fairness assumption! -/
theorem ed4Kahn_fair_terminates_of_coreFair {inp : Inp} {bio0 : BioSystem}
    (hI : validInp inp) (hR : CryptoBioReadyState 15#4 imemPred bio0)
    (hProg : ∀ p, (∀ c, p.get c ≤ (spec.tr inp c).length) →
      (∃ c, p.get c < (spec.tr inp c).length) →
      ∃ (cid : CoreId) (hk : p.get cid < (spec.tr inp cid).length),
        ∀ sh, spec.commInv inp p sh → CommOpEnabled ((spec.tr inp cid)[p.get cid]'hk).2 sh)
    (tr : Nat → BioSystem) (evs : Nat → BioEvent)
    (h0 : tr 0 = feedInputs inp bio0)
    (hEv : ∀ i, IsCryptoEnvBioEvent (evs i))
    (hStep : ∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1)
    (hCoreFair : CoreFair evs) :
    LeadsTo (fun _ => True)
      (fun i => Core4Done (tr i) ∧
        (∀ cid : CoreId, cid ≠ 0 → ((tr i).cores.get cid).trapped = false) ∧
        ((tr i).shared.fifos.get ⟨2, by decide⟩).entries = expectedOut inp ∧
        ((tr i).shared.fifos.get ⟨3, by decide⟩).entries.length = 1) := by
  let maxRem := (spec.tr inp 0).length + (spec.tr inp 1).length +
    (spec.tr inp 2).length + (spec.tr inp 3).length
  have hRemLe : ∀ p, ed4KahnRem spec inp p ≤ maxRem := fun _ => by
    unfold ed4KahnRem; omega
  have hInv : ∀ i, Ed4KahnInv spec inp (tr i) := fun i => by
    induction i with
    | zero => exact h0 ▸ ed4Kahn_init_ok spec inp bio0 hI hR
    | succ i ih => exact hStep i ▸ ed4Kahn_step_preserves spec inp (tr i) (evs i) ih (hEv i)
  have hRankView : ∀ s₁ s₂, BioCryptoViewEq s₁ s₂ →
      ed4KahnRank spec inp s₁ = ed4KahnRank spec inp s₂ := fun s₁ s₂ hv =>
    findMin_congr maxRem fun n _ =>
      ⟨fun ⟨p, hp, hr⟩ => ⟨p, ed4KahnAt_viewEq spec hv hp, hr⟩,
       fun ⟨p, hp, hr⟩ => ⟨p, ed4KahnAt_viewEq spec hv.symm hp, hr⟩⟩
  have hRankCore : ∀ bio cid clk, Ed4KahnInv spec inp bio →
      ed4KahnRank spec inp (stepSystem bio (.coreStep cid clk)).1 ≤ ed4KahnRank spec inp bio := by
    intro bio cid clk ⟨p0, hp0⟩
    obtain ⟨p, hp, hrem⟩ :=
      findMin_spec (fun n => ∃ p, Ed4KahnAt spec inp p bio ∧ ed4KahnRem spec inp p = n) maxRem
        ⟨ed4KahnRem spec inp p0, hRemLe p0, p0, hp0, rfl⟩
    change ed4KahnRem spec inp p = ed4KahnRank spec inp bio at hrem
    rcases ed4KahnAt_coreStep spec hp cid clk with hsame | ⟨hlt, hinc⟩
    · exact findMin_le _ maxRem (ed4KahnRank spec inp bio) (hrem ▸ hRemLe p) ⟨p, hsame, hrem⟩
    · exact Nat.le_trans
        (findMin_le _ maxRem (ed4KahnRem spec inp _) (hRemLe _) ⟨_, hinc, rfl⟩)
        (hrem ▸ Nat.le_of_lt (ed4KahnRem_set_succ spec hp.2.2.1 hlt))
  have hMono : ∀ i, ed4KahnRank spec inp (tr (i + 1)) ≤ ed4KahnRank spec inp (tr i) := fun i =>
    hStep i ▸ cryptoEnv_step_dispatch
      (P := fun s => ed4KahnRank spec inp s ≤ ed4KahnRank spec inp (tr i))
      (hEv i)
      (fun cid _ => let ⟨_, hp⟩ := hInv i; ed4KahnAt_noQuantum spec hp cid)
      (fun _ hv => Nat.le_of_eq (hRankView _ _ hv).symm)
      (fun cid clk _ => hRankCore (tr i) cid clk (hInv i))
  have hWf : WeakFairOn (fun i => 0 < ed4KahnRank spec inp (tr i))
      (fun i => ed4KahnRank spec inp (tr (i + 1)) < ed4KahnRank spec inp (tr i)) := by
    intro ⟨n, hpos⟩ m
    exact Classical.byContradiction fun hno => by
      have hge : ∀ j, m ≤ j → ed4KahnRank spec inp (tr j) ≤ ed4KahnRank spec inp (tr (j + 1)) := by
        intro j hmj
        have hnotlt : ¬ ed4KahnRank spec inp (tr (j + 1)) < ed4KahnRank spec inp (tr j) :=
          fun hlt => hno ⟨j, hmj, hlt⟩
        omega
      let i0 := max n m
      have hConst : ∀ k, ed4KahnRank spec inp (tr (i0 + k)) = ed4KahnRank spec inp (tr i0) := by
        intro k
        induction k with
        | zero => rfl
        | succ k' ih =>
          have h1 := hMono (i0 + k')
          have h2 := hge (i0 + k') (by omega)
          rw [← Nat.add_assoc]
          omega
      rcases hInv i0 with ⟨p0, hp0⟩
      obtain ⟨p, hp, hrem⟩ :=
        findMin_spec (fun n => ∃ p, Ed4KahnAt spec inp p (tr i0) ∧ ed4KahnRem spec inp p = n) maxRem
          ⟨ed4KahnRem spec inp p0, hRemLe p0, p0, hp0, rfl⟩
      change ed4KahnRem spec inp p = ed4KahnRank spec inp (tr i0) at hrem
      have hPos0 : 0 < ed4KahnRem spec inp p := by
        have := hpos i0 (by omega)
        omega
      have hex : ∃ c, p.get c < (spec.tr inp c).length := by
        by_cases h0 : p.get 0 < (spec.tr inp 0).length
        · exact ⟨0, h0⟩
        · by_cases h1 : p.get 1 < (spec.tr inp 1).length
          · exact ⟨1, h1⟩
          · by_cases h2 : p.get 2 < (spec.tr inp 2).length
            · exact ⟨2, h2⟩
            · by_cases h3 : p.get 3 < (spec.tr inp 3).length
              · exact ⟨3, h3⟩
              · exfalso
                have := hp.2.2.1 0; have := hp.2.2.1 1; have := hp.2.2.1 2; have := hp.2.2.1 3
                unfold ed4KahnRem at hPos0; omega
      obtain ⟨cid, hk, hEn⟩ := hProg p hp.2.2.1 hex
      have hStay : ∀ k, Ed4KahnAt spec inp p (tr (i0 + k)) := by
        intro k
        induction k with
        | zero => exact hp
        | succ k' ih =>
          have hst := hStep (i0 + k')
          have hConstNext : ed4KahnRank spec inp
              (stepSystem (tr (i0 + k')) (evs (i0 + k'))).1 =
              ed4KahnRank spec inp (tr i0) := by
            rw [← hst, show (i0 + k') + 1 = i0 + (k' + 1) by omega]
            exact hConst (k' + 1)
          rw [show i0 + (k' + 1) = (i0 + k') + 1 by omega, hst]
          refine cryptoEnv_step_dispatch
            (P := fun s => ed4KahnRank spec inp s = ed4KahnRank spec inp (tr i0) →
              Ed4KahnAt spec inp p s)
            (hEv (i0 + k'))
            (fun c _ => ed4KahnAt_noQuantum spec ih c)
            (fun _ hv _ => ed4KahnAt_viewEq spec hv ih)
            (fun c clk _ hrEq => ?_) hConstNext
          rcases ed4KahnAt_coreStep spec ih c clk with hsame | ⟨hlt, hinc⟩
          · exact hsame
          · exfalso
            have hltR := ed4KahnRem_set_succ spec ih.2.2.1 hlt
            have hleR := findMin_le
              (fun n => ∃ p, Ed4KahnAt spec inp p (stepSystem (tr (i0 + k')) (.coreStep c clk)).1 ∧
                ed4KahnRem spec inp p = n)
              maxRem (ed4KahnRem spec inp (p.set c (p.get c + 1))) (hRemLe _) ⟨_, hinc, rfl⟩
            change ed4KahnRank spec inp (stepSystem (tr (i0 + k')) (.coreStep c clk)).1 ≤ _ at hleR
            omega
      obtain ⟨j, hj, clk, hevJ⟩ := hCoreFair cid i0
      have hAtJ : Ed4KahnAt spec inp p (tr j) := by
        have := hStay (j - i0)
        rwa [Nat.add_sub_of_le hj] at this
      have hEnJ := hEn (tr j).shared hAtJ.2.2.2.1
      have hNext := ed4KahnAt_unblocked_step spec hAtJ cid clk hk hEnJ
      have hltR := ed4KahnRem_set_succ spec hAtJ.2.2.1 hk
      have hleR := findMin_le
        (fun n => ∃ p, Ed4KahnAt spec inp p (tr (j + 1)) ∧ ed4KahnRem spec inp p = n)
        maxRem (ed4KahnRem spec inp (p.set cid (p.get cid + 1))) (hRemLe _)
        ⟨_, by rw [hStep j, hevJ]; exact hNext, rfl⟩
      change ed4KahnRank spec inp (tr (j + 1)) ≤ _ at hleR
      have hc1 := hConst (j + 1 - i0)
      rw [Nat.add_sub_of_le (by omega)] at hc1
      omega
  exact (ed4Kahn_fair_terminates spec hI hR tr evs h0 hEv hStep hWf).mono
    (fun _ => id) fun i ⟨hd, h2, h3⟩ =>
      ⟨hd, fun c hc => ed4Kahn_aux_cores_untrapped spec inp (tr i) (hInv i) c hc, h2, h3⟩

end

end Ed4KahnSection

/-! ## 2. Communication Projection (`commProj`, `commCount`, `liftCommSched`) -/

@[expose] public section

/-- Whether a `BioIoOp` interacts with shared FIFOs, event bits, or halts core 0. -/
def BioIoOp.isComm : BioIoOp → Bool
  | .pure | .readClk => false
  | _ => true

/-- Projection of a full PC+IO trace onto its communication/sync operations only. -/
noncomputable def commProj (tr : List (BitVec 32 × BioIoOp)) : List BioIoOp :=
  (tr.map Prod.snd).filter BioIoOp.isComm

/-- Number of communication operations retired in the first `k` steps of `tr`. -/
noncomputable def commCount (tr : List (BitVec 32 × BioIoOp)) (k : Nat) : Nat :=
  (commProj (tr.take k)).length

/-- Vector of retired communication counts across all 4 cores at progress `p`. -/
noncomputable def vec4CommCount (tr : CoreId → List (BitVec 32 × BioIoOp)) (p : Vec4 Nat) :
    Vec4 Nat :=
  ⟨commCount (tr 0) (p.get 0), commCount (tr 1) (p.get 1),
   commCount (tr 2) (p.get 2), commCount (tr 3) (p.get 3)⟩

theorem commProj_append (t1 t2 : List (BitVec 32 × BioIoOp)) :
    commProj (t1 ++ t2) = commProj t1 ++ commProj t2 := by
  simp only [commProj, List.map_append, List.filter_append]

theorem commCount_zero (tr : List (BitVec 32 × BioIoOp)) : commCount tr 0 = 0 := by
  simp [commCount, commProj]

theorem commCount_full (tr : List (BitVec 32 × BioIoOp)) :
    commCount tr tr.length = (commProj tr).length := by
  simp [commCount]

theorem commCount_le_len (tr : List (BitVec 32 × BioIoOp)) (k : Nat) :
    commCount tr k ≤ (commProj tr).length := by
  have hsp : tr.take k ++ tr.drop k = tr := List.take_append_drop k tr
  have hl : (commProj (tr.take k ++ tr.drop k)).length =
      (commProj (tr.take k)).length + (commProj (tr.drop k)).length := by
    rw [commProj_append, List.length_append]
  rw [hsp] at hl
  unfold commCount
  omega

theorem commCount_succ_nonComm {tr : List (BitVec 32 × BioIoOp)} {k : Nat}
    (hk : k < tr.length) (h : (tr[k]'hk).2.isComm = false) :
    commCount tr (k + 1) = commCount tr k := by
  unfold commCount
  rw [List.take_succ_eq_append_getElem hk, commProj_append]
  simp [commProj, h]

theorem commCount_succ_comm {tr : List (BitVec 32 × BioIoOp)} {k : Nat}
    (hk : k < tr.length) (h : (tr[k]'hk).2.isComm = true) :
    ∃ hq : commCount tr k < (commProj tr).length,
      (commProj tr)[commCount tr k]'hq = (tr[k]'hk).2 ∧
      commCount tr (k + 1) = commCount tr k + 1 := by
  have hsp : tr.take k ++ [tr[k]'hk] ++ tr.drop (k + 1) = tr := by
    rw [← List.take_succ_eq_append_getElem hk, List.take_append_drop]
  have hproj : commProj tr =
      commProj (tr.take k) ++ [(tr[k]'hk).2] ++ commProj (tr.drop (k + 1)) := by
    have h1 : commProj (tr.take k ++ [tr[k]'hk] ++ tr.drop (k + 1)) =
        commProj (tr.take k) ++ [(tr[k]'hk).2] ++ commProj (tr.drop (k + 1)) := by
      rw [commProj_append, commProj_append]
      simp [commProj, h]
    rwa [hsp] at h1
  have hq : commCount tr k < (commProj tr).length := by
    rw [hproj]
    simp only [commCount, List.length_append, List.length_cons, List.length_nil]
    omega
  refine ⟨hq, ?_, ?_⟩
  · have hproj2 : commProj tr =
        commProj (tr.take k) ++ ((tr[k]'hk).2 :: commProj (tr.drop (k + 1))) := by
      simpa [List.append_assoc] using hproj
    have hget : ∀ (l1 l2 : List BioIoOp) (hlt : commCount tr k < l1.length) (heq : l1 = l2),
        l1[commCount tr k]'hlt = l2[commCount tr k]'(by rwa [← heq]) := by
      intro l1 l2 hlt heq
      subst heq
      rfl
    rw [hget _ _ hq hproj2]
    simp only [commCount, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem_cons_zero]
  · unfold commCount
    rw [List.take_succ_eq_append_getElem hk, commProj_append]
    simp [commProj, h]

theorem vec4CommCount_get (tr : CoreId → List (BitVec 32 × BioIoOp)) (p : Vec4 Nat) (c : CoreId) :
    (vec4CommCount tr p).get c = commCount (tr c) (p.get c) := by
  rcases c with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem vec4CommCount_set_eq (tr : CoreId → List (BitVec 32 × BioIoOp)) (p : Vec4 Nat)
    (cid : CoreId) (v : Nat) :
    vec4CommCount tr (p.set cid v) = (vec4CommCount tr p).set cid (commCount (tr cid) v) := by
  rcases p with ⟨p0, p1, p2, p3⟩
  rcases cid with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

/-- Step-soundness obligation for a single communication op `op` at progress `q`. -/
def CommOpStepOk (op : BioIoOp) (cid : CoreId) (q : Vec4 Nat) (len0 : Nat)
    (sh : BioSharedState) (Next : BioSharedState → Prop) : Prop :=
  match op with
  | .pure | .readClk => Next sh
  | .fifoPush fid val =>
    (sh.fifos.get fid).writable = true →
    Next { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push val) }
  | .fifoPushAny fid =>
    (sh.fifos.get fid).writable = true →
    ∀ val, Next { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push val) }
  | .fifoPop fid val =>
    (sh.fifos.get fid).readable = true →
    (∃ rest, (sh.fifos.get fid).entries = val :: rest) ∧
    Next { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
  | .evSet mask => Next { sh with eventBits := sh.eventBits ||| mask }
  | .evClr mask => Next { sh with eventBits := sh.eventBits &&& ~~~mask }
  | .evWait mask => (mask &&& sh.aggregatedEvents) ≠ 0#32 → Next sh
  | .halt => cid = 0 ∧ q.get 0 + 1 = len0 ∧ Next sh

/-- Predicate asserting that communication op `op` is currently blocked in `sh`. -/
def CommOpBlocked (op : BioIoOp) (sh : BioSharedState) : Prop :=
  match op with
  | .fifoPush fid _ | .fifoPushAny fid => (sh.fifos.get fid).writable = false
  | .fifoPop fid _ => (sh.fifos.get fid).readable = false
  | .evWait mask => (mask &&& sh.aggregatedEvents) = 0#32
  | _ => False

/-- Predicate asserting that every communication step in `sched` retires cleanly. -/
def CommSchedUnblocked (ops : CoreId → List BioIoOp)
    (Inv : Vec4 Nat → BioSharedState → Prop) :
    List CoreId → Vec4 Nat → Prop
  | [], _ => True
  | cid :: rest, q =>
    ∃ hk : q.get cid < (ops cid).length,
      (∀ sh, Inv q sh →
        match (ops cid)[q.get cid]'hk with
        | .fifoPush fid _ | .fifoPushAny fid => (sh.fifos.get fid).writable = true
        | .fifoPop fid _ => (sh.fifos.get fid).readable = true
        | .evWait mask => (mask &&& sh.aggregatedEvents) ≠ 0#32
        | _ => True) ∧
      CommSchedUnblocked ops Inv rest (q.set cid (q.get cid + 1))

/-- Number of consecutive leading non-communication steps in `tr` starting at index `k`. -/
noncomputable def purePrefixLen (tr : List (BitVec 32 × BioIoOp)) (k : Nat) : Nat :=
  go (tr.drop k)
where
  go : List (BitVec 32 × BioIoOp) → Nat
    | [] => 0
    | e :: rest => if e.2.isComm then 0 else go rest + 1

/-- Lift a communication-op schedule `cs` onto full instruction traces `tr`. -/
noncomputable def liftCommSchedAux (tr : CoreId → List (BitVec 32 × BioIoOp)) :
    List CoreId → Vec4 Nat → List CoreId
  | [], p =>
    List.replicate ((tr 0).length - p.get 0) 0 ++
    List.replicate ((tr 1).length - p.get 1) 1 ++
    List.replicate ((tr 2).length - p.get 2) 2 ++
    List.replicate ((tr 3).length - p.get 3) 3
  | cid :: rest, p =>
    let nPure := purePrefixLen (tr cid) (p.get cid)
    List.replicate (nPure + 1) cid ++
      liftCommSchedAux tr rest (p.set cid (p.get cid + nPure + 1))

/-- Lift a complete communication schedule `cs` from `⟨0,0,0,0⟩` to full instruction traces `tr`. -/
noncomputable def liftCommSched (tr : CoreId → List (BitVec 32 × BioIoOp)) (cs : List CoreId) :
    List CoreId :=
  liftCommSchedAux tr cs ⟨0, 0, 0, 0⟩

end

private theorem schedProgress_append (s1 s2 : List CoreId) (p : Vec4 Nat) :
    schedProgress (s1 ++ s2) p = schedProgress s2 (schedProgress s1 p) := by
  induction s1 generalizing p with
  | nil => rfl
  | cons c rest ih => exact ih _

private theorem schedProgress_replicate (n : Nat) (cid : CoreId) (p : Vec4 Nat) :
    schedProgress (List.replicate n cid) p = p.set cid (p.get cid + n) := by
  induction n generalizing p with
  | zero => simp [schedProgress, vec4_set_get_same]
  | succ k ih =>
    simp only [List.replicate_succ, schedProgress, ih, Vec4.get_set_same, vec4_set_set_same]
    congr 1
    omega

private theorem schedUnblocked_append {tr : CoreId → List (BitVec 32 × BioIoOp)}
    {CommInv : Vec4 Nat → BioSharedState → Prop} {s1 s2 : List CoreId} {p : Vec4 Nat}
    (h1 : SchedUnblocked tr CommInv s1 p)
    (h2 : SchedUnblocked tr CommInv s2 (schedProgress s1 p)) :
    SchedUnblocked tr CommInv (s1 ++ s2) p := by
  induction s1 generalizing p with
  | nil => exact h2
  | cons c rest ih =>
    rcases h1 with ⟨hk, hg, hr⟩
    exact ⟨hk, hg, ih hr h2⟩

private theorem purePrefixLen_go_spec (xs : List (BitVec 32 × BioIoOp)) :
    purePrefixLen.go xs ≤ xs.length ∧
    (∀ i, i < purePrefixLen.go xs →
      ∃ hi : i < xs.length, (xs[i]'hi).2.isComm = false) ∧
    (∀ hlt : purePrefixLen.go xs < xs.length, (xs[purePrefixLen.go xs]'hlt).2.isComm = true) := by
  induction xs with
  | nil =>
    exact ⟨Nat.le_refl 0, fun _ hi => absurd hi (Nat.not_lt_zero _),
      fun h => absurd h (Nat.not_lt_zero _)⟩
  | cons e rest ih =>
    unfold purePrefixLen.go
    by_cases hc : e.2.isComm = true
    · simp only [hc, ↓reduceIte]
      exact ⟨Nat.zero_le _, fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ => hc⟩
    · have hcf : e.2.isComm = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      rcases ih with ⟨hle, hall, hlast⟩
      refine ⟨by simp; omega, fun i hi => ?_, fun hlt => ?_⟩
      · cases i with
        | zero => exact ⟨by simp, hcf⟩
        | succ j =>
          obtain ⟨hj, hfl⟩ := hall j (by omega)
          exact ⟨by simp; omega, hfl⟩
      · exact hlast (by simp at hlt; omega)

private theorem purePrefixLen_spec (tr : List (BitVec 32 × BioIoOp)) {k : Nat} (hk : k ≤
    tr.length) :
    let n := purePrefixLen tr k
    k + n ≤ tr.length ∧
    (∀ j, j < n → ∃ hj : k + j < tr.length, (tr[k + j]'hj).2.isComm = false) ∧
    commCount tr (k + n) = commCount tr k ∧
    (∀ hlt : k + n < tr.length, (tr[k + n]'hlt).2.isComm = true) ∧
    (commCount tr k < (commProj tr).length → k + n < tr.length) := by
  obtain ⟨hle, hall, hlast⟩ := purePrefixLen_go_spec (tr.drop k)
  have hle' : k + purePrefixLen tr k ≤ tr.length := by
    have hd : (tr.drop k).length = tr.length - k := List.length_drop
    change k + purePrefixLen.go (tr.drop k) ≤ tr.length
    omega
  have hall' : ∀ j, j < purePrefixLen tr k →
      ∃ hj : k + j < tr.length, (tr[k + j]'hj).2.isComm = false := by
    intro j hj
    obtain ⟨hjd, hfl⟩ := hall j hj
    exact ⟨by omega, by simpa [List.getElem_drop] using hfl⟩
  have hcc : ∀ m, m ≤ purePrefixLen tr k → commCount tr (k + m) = commCount tr k := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ j ih =>
      intro hleJ
      obtain ⟨hjk, hnc⟩ := hall' j (by omega)
      have hst := commCount_succ_nonComm (tr := tr) (k := k + j) hjk hnc
      rw [← Nat.add_assoc, hst, ih (by omega)]
  have hlast' : ∀ hlt : k + purePrefixLen tr k < tr.length,
      (tr[k + purePrefixLen tr k]'hlt).2.isComm = true := by
    intro hlt
    have hltD : purePrefixLen.go (tr.drop k) < (tr.drop k).length := by
      simp only [List.length_drop]
      change purePrefixLen tr k < tr.length - k
      omega
    have h := hlast hltD
    simpa [purePrefixLen, List.getElem_drop] using h
  refine ⟨hle', hall', hcc _ (Nat.le_refl _), hlast', fun hlt => ?_⟩
  exact Classical.byContradiction fun hge => by
    have heq : k + purePrefixLen tr k = tr.length := by omega
    have hc := hcc _ (Nat.le_refl _)
    rw [heq, commCount_full] at hc
    omega

private theorem schedUnblocked_pure_run {tr : CoreId → List (BitVec 32 × BioIoOp)}
    {CommInv : Vec4 Nat → BioSharedState → Prop} (cid : CoreId) (p : Vec4 Nat) (n : Nat)
    (hle : p.get cid + n ≤ (tr cid).length)
    (hpure : ∀ j, j < n →
      ∃ hj : p.get cid + j < (tr cid).length, ((tr cid)[p.get cid + j]'hj).2.isComm = false) :
    SchedUnblocked tr (fun p' sh => CommInv (vec4CommCount tr p') sh)
      (List.replicate n cid) p := by
  induction n generalizing p with
  | zero => trivial
  | succ m ih =>
    obtain ⟨_, h0⟩ := hpure 0 (Nat.zero_lt_succ m)
    have hlt0 : p.get cid < (tr cid).length := by omega
    refine ⟨hlt0, ?_, ?_⟩
    · intro sh _
      have h0' : ((tr cid)[p.get cid]'hlt0).2.isComm = false := by simpa using h0
      cases hop : ((tr cid)[p.get cid]'hlt0).2 <;> simp [BioIoOp.isComm, hop] at h0' ⊢
    · exact ih (p.set cid (p.get cid + 1))
        (by rw [Vec4.get_set_same]; omega)
        (fun j hj => by
          obtain ⟨hjm, hfl⟩ := hpure (j + 1) (by omega)
          refine ⟨by rw [Vec4.get_set_same]; omega, ?_⟩
          simpa [Vec4.get_set_same, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hfl)

public section

/-- Lift a complete unblocked communication schedule `cs` to an unblocked full-trace schedule
retiring EVERY instruction of ALL 4 cores. -/
theorem liftCommSched_unblocked_complete
    (tr : CoreId → List (BitVec 32 × BioIoOp))
    (CommInv : Vec4 Nat → BioSharedState → Prop)
    (cs : List CoreId)
    (hunb : CommSchedUnblocked (fun c => commProj (tr c)) CommInv cs ⟨0, 0, 0, 0⟩)
    (hcomp : schedProgress cs ⟨0, 0, 0, 0⟩ =
      ⟨(commProj (tr 0)).length, (commProj (tr 1)).length,
       (commProj (tr 2)).length, (commProj (tr 3)).length⟩) :
    SchedUnblocked tr (fun p sh => CommInv (vec4CommCount tr p) sh)
      (liftCommSched tr cs) ⟨0, 0, 0, 0⟩ ∧
    schedProgress (liftCommSched tr cs) ⟨0, 0, 0, 0⟩ =
      ⟨(tr 0).length, (tr 1).length, (tr 2).length, (tr 3).length⟩ := by
  suffices hgo : ∀ (s : List CoreId) (p : Vec4 Nat),
      (∀ c : CoreId, p.get c ≤ (tr c).length) →
      CommSchedUnblocked (fun c => commProj (tr c)) CommInv s (vec4CommCount tr p) →
      schedProgress s (vec4CommCount tr p) =
        ⟨(commProj (tr 0)).length, (commProj (tr 1)).length,
         (commProj (tr 2)).length, (commProj (tr 3)).length⟩ →
      SchedUnblocked tr (fun p' sh => CommInv (vec4CommCount tr p') sh)
        (liftCommSchedAux tr s p) p ∧
      schedProgress (liftCommSchedAux tr s p) p =
        ⟨(tr 0).length, (tr 1).length, (tr 2).length, (tr 3).length⟩ by
    have h0 : vec4CommCount tr ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := rfl
    exact hgo cs ⟨0, 0, 0, 0⟩ (fun c => by rw [vec4_zero_get']; exact Nat.zero_le _)
      (h0.symm ▸ hunb) (h0.symm ▸ hcomp)
  intro s
  induction s with
  | nil =>
    intro p hle _ hfull
    have hRemPure : ∀ c : CoreId, ∀ j, j < (tr c).length - p.get c →
        ∃ hj : p.get c + j < (tr c).length, ((tr c)[p.get c + j]'hj).2.isComm = false := by
      intro c j hj
      have hltJ : p.get c + j < (tr c).length := by have := hle c; omega
      refine ⟨hltJ, Classical.byContradiction fun hne => ?_⟩
      have hcomm : ((tr c)[p.get c + j]'hltJ).2.isComm = true := by
        cases h : ((tr c)[p.get c + j]'hltJ).2.isComm <;> simp_all
      have hcFull : commCount (tr c) (p.get c) = (commProj (tr c)).length := by
        have h1 := congrArg (fun v => v.get c) hfull
        rw [schedProgress, vec4CommCount_get] at h1
        rcases c with ⟨n, hn⟩
        match n, hn with
        | 0, _ | 1, _ | 2, _ | 3, _ => exact h1
      have hmono : ∀ a b, a ≤ b → commCount (tr c) a ≤ commCount (tr c) b := by
        intro a b hab
        have hsp : (tr c).take a ++ ((tr c).take b).drop a = (tr c).take b := by
          have h1 := List.take_append_drop a ((tr c).take b)
          rwa [List.take_take, Nat.min_eq_left hab] at h1
        unfold commCount
        rw [← hsp, commProj_append, List.length_append]
        omega
      have h1 := hmono (p.get c) (p.get c + j) (Nat.le_add_right _ _)
      have ⟨hlt, _, _⟩ := commCount_succ_comm (tr := tr c) (k := p.get c + j) hltJ hcomm
      omega
    have h0 := schedUnblocked_pure_run (tr := tr) (CommInv := CommInv) 0 p
      ((tr 0).length - p.get 0) (by have := hle 0; omega) (hRemPure 0)
    let p1 := schedProgress (List.replicate ((tr 0).length - p.get 0) 0) p
    have hp1 : p1 = p.set 0 (tr 0).length := by
      dsimp only [p1]; rw [schedProgress_replicate, Nat.add_sub_of_le (hle 0)]
    have h1 := schedUnblocked_pure_run (tr := tr) (CommInv := CommInv) 1 p1
      ((tr 1).length - p.get 1)
      (by rw [hp1, Vec4.get_set_of_ne _ (by decide)]; have := hle 1; omega)
      (fun j hj => by
        rw [hp1, Vec4.get_set_of_ne _ (by decide)]
        exact hRemPure 1 j hj)
    let p2 := schedProgress (List.replicate ((tr 1).length - p.get 1) 1) p1
    have hp2 : p2 = p1.set 1 (tr 1).length := by
      dsimp only [p2]; rw [schedProgress_replicate, hp1, Vec4.get_set_of_ne _ (by decide),
        Nat.add_sub_of_le (hle 1), ← hp1]
    have h2 := schedUnblocked_pure_run (tr := tr) (CommInv := CommInv) 2 p2
      ((tr 2).length - p.get 2)
      (by rw [hp2, Vec4.get_set_of_ne _ (by decide), hp1, Vec4.get_set_of_ne _ (by decide)]
          have := hle 2; omega)
      (fun j hj => by
        rw [hp2, Vec4.get_set_of_ne _ (by decide), hp1, Vec4.get_set_of_ne _ (by decide)]
        exact hRemPure 2 j hj)
    let p3 := schedProgress (List.replicate ((tr 2).length - p.get 2) 2) p2
    have hp3 : p3 = p2.set 2 (tr 2).length := by
      dsimp only [p3]
      rw [schedProgress_replicate, hp2, Vec4.get_set_of_ne _ (by decide),
        hp1, Vec4.get_set_of_ne _ (by decide), Nat.add_sub_of_le (hle 2), ← hp1, ← hp2]
    have h3 := schedUnblocked_pure_run (tr := tr) (CommInv := CommInv) 3 p3
      ((tr 3).length - p.get 3)
      (by rw [hp3, Vec4.get_set_of_ne _ (by decide), hp2, Vec4.get_set_of_ne _ (by decide),
            hp1, Vec4.get_set_of_ne _ (by decide)]
          have := hle 3; omega)
      (fun j hj => by
        rw [hp3, Vec4.get_set_of_ne _ (by decide), hp2, Vec4.get_set_of_ne _ (by decide),
          hp1, Vec4.get_set_of_ne _ (by decide)]
        exact hRemPure 3 j hj)
    refine ⟨?_, ?_⟩
    · unfold liftCommSchedAux
      refine schedUnblocked_append (schedUnblocked_append (schedUnblocked_append h0 h1) ?_) ?_
      · rw [schedProgress_append]
        exact h2
      · rw [schedProgress_append, schedProgress_append]
        exact h3
    · unfold liftCommSchedAux
      rw [schedProgress_append, schedProgress_append, schedProgress_append]
      change schedProgress (List.replicate ((tr 3).length - p.get 3) 3) p3 = _
      rw [schedProgress_replicate, hp3, hp2, hp1]
      rcases p with ⟨p0, p1', p2', p3'⟩
      have h3le : p3' ≤ (tr 3).length := hle 3
      change (⟨(tr 0).length, (tr 1).length, (tr 2).length,
        p3' + ((tr 3).length - p3')⟩ : Vec4 Nat) = _
      congr 1
      omega
  | cons cid rest ih =>
    intro p hle hunb hfull
    rcases hunb with ⟨hqLt, hguard, hrest⟩
    have hqLt' : commCount (tr cid) (p.get cid) < (commProj (tr cid)).length := by
      rwa [vec4CommCount_get] at hqLt
    obtain ⟨hnLe, hnPure, hnCc, hnComm, hnLt⟩ := purePrefixLen_spec (tr cid) (hle cid)
    let nPure := purePrefixLen (tr cid) (p.get cid)
    have hltK : p.get cid + nPure < (tr cid).length := hnLt hqLt'
    have hCommK : ((tr cid)[p.get cid + nPure]'hltK).2.isComm = true := hnComm hltK
    obtain ⟨hq2, hOpEq, hCcSucc⟩ := commCount_succ_comm hltK hCommK
    have hPureUnb := schedUnblocked_pure_run (CommInv := CommInv) cid p nPure hnLe hnPure
    let pMid := p.set cid (p.get cid + nPure)
    have hpMid : schedProgress (List.replicate nPure cid) p = pMid :=
      schedProgress_replicate nPure cid p
    have hCcMid : vec4CommCount tr pMid = vec4CommCount tr p := by
      rw [vec4CommCount_set_eq, hnCc, ← vec4CommCount_get, vec4_set_get_same]
    have hStepUnb : SchedUnblocked tr (fun p' sh => CommInv (vec4CommCount tr p') sh)
        [cid] pMid := by
      refine ⟨by rw [Vec4.get_set_same]; exact hltK, ?_, trivial⟩
      intro sh hInv
      rw [hCcMid] at hInv
      have hg := hguard sh hInv
      have hEqOp : ((tr cid)[pMid.get cid]'(by rw [Vec4.get_set_same]; exact hltK)).2 =
          (commProj (tr cid))[(vec4CommCount tr p).get cid]'hqLt := by
        have h1 : pMid.get cid = p.get cid + nPure := Vec4.get_set_same ..
        have h2 : commCount (tr cid) (p.get cid + nPure) = (vec4CommCount tr p).get cid := by
          rw [hnCc, vec4CommCount_get]
        simp only [h1, ← hOpEq, h2]
      rw [hEqOp]
      exact hg
    let pNext := p.set cid (p.get cid + nPure + 1)
    have hpNext : schedProgress (List.replicate (nPure + 1) cid) p = pNext :=
      schedProgress_replicate (nPure + 1) cid p
    have hCcNext : vec4CommCount tr pNext =
        (vec4CommCount tr p).set cid ((vec4CommCount tr p).get cid + 1) := by
      rw [vec4CommCount_set_eq, hCcSucc, hnCc, vec4CommCount_get]
    have hleNext : ∀ c : CoreId, pNext.get c ≤ (tr c).length := by
      intro c
      by_cases hc : c = cid
      · subst hc; rw [Vec4.get_set_same]; omega
      · rw [Vec4.get_set_of_ne _ (Ne.symm hc)]; exact hle c
    have ⟨hRestUnb, hRestProg⟩ := ih pNext hleNext (hCcNext ▸ hrest) (by
      rw [hCcNext]
      simpa [schedProgress] using hfull)
    have hRepSplit : List.replicate (nPure + 1) cid = List.replicate nPure cid ++ [cid] :=
      List.replicate_succ'
    have hHeadUnb : SchedUnblocked tr (fun p' sh => CommInv (vec4CommCount tr p') sh)
        (List.replicate (nPure + 1) cid) p := by
      rw [hRepSplit]
      exact schedUnblocked_append hPureUnb (hpMid.symm ▸ hStepUnb)
    refine ⟨?_, ?_⟩
    · unfold liftCommSchedAux
      exact schedUnblocked_append hHeadUnb (hpNext.symm ▸ hRestUnb)
    · unfold liftCommSchedAux
      rw [schedProgress_append, hpNext]
      exact hRestProg

end

/-! ## 3. Barrier-Delimited Composable Epochs (`KahnEpoch` & `KahnEpoch.seq`) -/

@[expose] public section

/-- **Barrier-Delimited 4-Core Kahn Epoch (`KahnEpoch`):**
Verifies one phase of 4-core communication traces `(ops 0..3)` from `pre` to `post` under full
arbitrary interleaving, with a strict barrier `barrier_blocks` preventing any early-finishing
core from entering the next epoch before all 4 cores finish this one. -/
structure KahnEpoch where
  ops : CoreId → List BioIoOp
  pre : BioSharedState → Prop
  post : BioSharedState → Prop
  inv : Vec4 Nat → BioSharedState → Prop
  inv_eq : ∀ q sh₁ sh₂, SharedCommStateEq sh₁ sh₂ → inv q sh₁ → inv q sh₂
  inv_init : ∀ sh, pre sh → inv ⟨0, 0, 0, 0⟩ sh
  inv_step : ∀ q sh cid (hk : q.get cid < (ops cid).length),
    (∀ c, q.get c ≤ (ops c).length) → inv q sh →
    CommOpStepOk ((ops cid)[q.get cid]'hk) cid q (ops 0).length sh
      (inv (q.set cid (q.get cid + 1)))
  inv_done : ∀ sh,
    inv ⟨(ops 0).length, (ops 1).length, (ops 2).length, (ops 3).length⟩ sh → post sh
  nextBlocked : CoreId → BioIoOp → Prop
  barrier_blocks : ∀ q sh cid op,
    (∀ c, q.get c ≤ (ops c).length) → q.get cid = (ops cid).length →
    (∃ c, q.get c < (ops c).length) →
    inv q sh → nextBlocked cid op → CommOpBlocked op sh
  sched : List CoreId
  sched_unblocked : CommSchedUnblocked ops inv sched ⟨0, 0, 0, 0⟩
  sched_complete : schedProgress sched ⟨0, 0, 0, 0⟩ =
    ⟨(ops 0).length, (ops 1).length, (ops 2).length, (ops 3).length⟩
  progress : ∀ q, (∀ c, q.get c ≤ (ops c).length) → (∃ c, q.get c < (ops c).length) →
    ∃ (cid : CoreId) (hk : q.get cid < (ops cid).length),
      ∀ sh, inv q sh → CommOpEnabled ((ops cid)[q.get cid]'hk) sh

/-- Subtract fixed epoch lengths `e1.ops` from `q`. -/
noncomputable def vec4SubLens (q : Vec4 Nat) (ops : CoreId → List BioIoOp) : Vec4 Nat :=
  ⟨q.get 0 - (ops 0).length, q.get 1 - (ops 1).length,
   q.get 2 - (ops 2).length, q.get 3 - (ops 3).length⟩

/-- Total end progress vector of an epoch. -/
noncomputable def epochEndVec (ops : CoreId → List BioIoOp) : Vec4 Nat :=
  ⟨(ops 0).length, (ops 1).length, (ops 2).length, (ops 3).length⟩

/-- Pointwise `≤` on `Vec4 Nat`. -/
def Vec4Le (a b : Vec4 Nat) : Prop := ∀ c : CoreId, a.get c ≤ b.get c

end

private theorem vec4SubLens_get (q : Vec4 Nat) (ops : CoreId → List BioIoOp) (c : CoreId) :
    (vec4SubLens q ops).get c = q.get c - (ops c).length := by
  rcases c with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem epochEndVec_get (ops : CoreId → List BioIoOp) (c : CoreId) :
    (epochEndVec ops).get c = (ops c).length := by
  rcases c with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem vec4SubLens_end (ops : CoreId → List BioIoOp) :
    vec4SubLens (epochEndVec ops) ops = ⟨0, 0, 0, 0⟩ := by
  change (⟨(ops 0).length - (ops 0).length, (ops 1).length - (ops 1).length,
    (ops 2).length - (ops 2).length, (ops 3).length - (ops 3).length⟩ : Vec4 Nat) = ⟨0, 0, 0, 0⟩
  simp only [Nat.sub_self]

private theorem vec4SubLens_set (q : Vec4 Nat) (ops : CoreId → List BioIoOp) (cid : CoreId)
    (hge : (ops cid).length ≤ q.get cid) :
    vec4SubLens (q.set cid (q.get cid + 1)) ops =
      (vec4SubLens q ops).set cid ((vec4SubLens q ops).get cid + 1) := by
  rcases q with ⟨q0, q1, q2, q3⟩
  rcases cid with ⟨n, hn⟩
  match n, hn with
  | 0, _ =>
    change (ops 0).length ≤ q0 at hge
    change (⟨q0 + 1 - (ops 0).length, q1 - (ops 1).length,
      q2 - (ops 2).length, q3 - (ops 3).length⟩ : Vec4 Nat) =
      ⟨q0 - (ops 0).length + 1, q1 - (ops 1).length,
      q2 - (ops 2).length, q3 - (ops 3).length⟩
    congr 1; omega
  | 1, _ =>
    change (ops 1).length ≤ q1 at hge
    change (⟨q0 - (ops 0).length, q1 + 1 - (ops 1).length,
      q2 - (ops 2).length, q3 - (ops 3).length⟩ : Vec4 Nat) =
      ⟨q0 - (ops 0).length, q1 - (ops 1).length + 1,
      q2 - (ops 2).length, q3 - (ops 3).length⟩
    congr 1; omega
  | 2, _ =>
    change (ops 2).length ≤ q2 at hge
    change (⟨q0 - (ops 0).length, q1 - (ops 1).length,
      q2 + 1 - (ops 2).length, q3 - (ops 3).length⟩ : Vec4 Nat) =
      ⟨q0 - (ops 0).length, q1 - (ops 1).length,
      q2 - (ops 2).length + 1, q3 - (ops 3).length⟩
    congr 1; omega
  | 3, _ =>
    change (ops 3).length ≤ q3 at hge
    change (⟨q0 - (ops 0).length, q1 - (ops 1).length,
      q2 - (ops 2).length, q3 + 1 - (ops 3).length⟩ : Vec4 Nat) =
      ⟨q0 - (ops 0).length, q1 - (ops 1).length,
      q2 - (ops 2).length, q3 - (ops 3).length + 1⟩
    congr 1; omega

private theorem commOpStepOk_of_blocked {op : BioIoOp} {cid : CoreId} {q : Vec4 Nat}
    {len0 : Nat} {sh : BioSharedState} {Next : BioSharedState → Prop}
    (hb : CommOpBlocked op sh) : CommOpStepOk op cid q len0 sh Next := by
  cases op with
  | fifoPush fid val =>
    intro hw
    simp [CommOpBlocked] at hb
    rw [hb] at hw
    cases hw
  | fifoPushAny fid =>
    intro hw
    simp [CommOpBlocked] at hb
    rw [hb] at hw
    cases hw
  | fifoPop fid val =>
    intro hr
    simp [CommOpBlocked] at hb
    rw [hb] at hr
    cases hr
  | evWait mask =>
    intro hnz
    exact absurd hb hnz
  | pure | readClk | evSet _ | evClr _ | halt =>
    exact hb.elim

private theorem commOpStepOk_mono {op : BioIoOp} {cid : CoreId} {q q' : Vec4 Nat}
    {len0 len0' : Nat} {sh : BioSharedState} {P Q : BioSharedState → Prop}
    (h : CommOpStepOk op cid q len0 sh P)
    (himp : ∀ sh', P sh' → Q sh')
    (hhalt : op = .halt → q.get 0 = q'.get 0 ∧ len0 = len0') :
    CommOpStepOk op cid q' len0' sh Q := by
  cases op with
  | pure | readClk | evSet _ | evClr _ => exact himp _ h
  | fifoPush _ _ | evWait _ => exact fun hg => himp _ (h hg)
  | fifoPushAny _ => exact fun hg val => himp _ (h hg val)
  | fifoPop _ _ => exact fun hg => ⟨(h hg).1, himp _ (h hg).2⟩
  | halt =>
    have ⟨hq, hl⟩ := hhalt rfl
    exact ⟨h.1, hq ▸ hl ▸ h.2.1, himp _ h.2.2⟩

private theorem commSchedUnblocked_shift (e1 e2 : KahnEpoch)
    (seqInv : Vec4 Nat → BioSharedState → Prop)
    (hLift2 : ∀ q sh, Vec4Le (epochEndVec e1.ops) q → seqInv q sh →
      e2.inv (vec4SubLens q e1.ops) sh)
    (s : List CoreId) (q : Vec4 Nat) (hge : Vec4Le (epochEndVec e1.ops) q)
    (hu : CommSchedUnblocked e2.ops e2.inv s (vec4SubLens q e1.ops)) :
    CommSchedUnblocked (fun c => e1.ops c ++ e2.ops c) seqInv s q := by
  induction s generalizing q with
  | nil => trivial
  | cons cid rest ih =>
    rcases hu with ⟨hk, hg, hr⟩
    have hcidGe := hge cid
    rw [epochEndVec_get] at hcidGe
    rw [vec4SubLens_get] at hk
    have hk' : q.get cid < (e1.ops cid ++ e2.ops cid).length := by
      rw [List.length_append]
      omega
    refine ⟨hk', ?_, ?_⟩
    · intro sh hinv
      have h2 := hg sh (hLift2 q sh hge hinv)
      have hEq : (e1.ops cid ++ e2.ops cid)[q.get cid]'hk' =
          (e2.ops cid)[(vec4SubLens q e1.ops).get cid]'(by rw [vec4SubLens_get]; exact hk) := by
        rw [List.getElem_append_right hcidGe]
        simp [vec4SubLens_get]
      rw [hEq]
      exact h2
    · have hge' : Vec4Le (epochEndVec e1.ops) (q.set cid (q.get cid + 1)) := by
        intro c
        by_cases hc : c = cid
        · subst hc; rw [Vec4.get_set_same, epochEndVec_get]; omega
        · rw [Vec4.get_set_of_ne _ (Ne.symm hc)]; exact hge c
      exact ih (q.set cid (q.get cid + 1)) hge' (by
        rw [vec4SubLens_set q e1.ops cid hcidGe]; exact hr)

private theorem schedProgress_shift (s : List CoreId) (q : Vec4 Nat) (ops : CoreId → List BioIoOp)
    (hge : Vec4Le (epochEndVec ops) q) :
    vec4SubLens (schedProgress s q) ops = schedProgress s (vec4SubLens q ops) ∧
    Vec4Le (epochEndVec ops) (schedProgress s q) := by
  induction s generalizing q with
  | nil => exact ⟨rfl, hge⟩
  | cons cid rest ih =>
    have hcidGe : (ops cid).length ≤ q.get cid := by simpa [epochEndVec_get] using hge cid
    have hge' : Vec4Le (epochEndVec ops) (q.set cid (q.get cid + 1)) := by
      intro c
      by_cases hc : c = cid
      · subst hc; rw [Vec4.get_set_same, epochEndVec_get]; omega
      · rw [Vec4.get_set_of_ne _ (Ne.symm hc)]; exact hge c
    have ⟨h1, h2⟩ := ih (q.set cid (q.get cid + 1)) hge'
    rw [vec4SubLens_set q ops cid hcidGe] at h1
    exact ⟨h1, h2⟩

public section

/-- **Sequential Epoch Composition (`KahnEpoch.seq`):**
Composes two barrier-delimited epochs `e1` and `e2` under full arbitrary interleaving whenever
`e1.post → e2.pre`, `e1` contains no `.halt`, and `e1.nextBlocked` covers the first op of `e2`. -/
noncomputable def KahnEpoch.seq (e1 e2 : KahnEpoch)
    (hLink : ∀ sh, e1.post sh → e2.pre sh)
    (hNoHalt1 : ∀ cid op, op ∈ e1.ops cid → op ≠ .halt)
    (hNonEmpty2 : ∀ cid, 0 < (e2.ops cid).length)
    (hGate : ∀ cid, e1.nextBlocked cid ((e2.ops cid)[0]'(hNonEmpty2 cid))) :
    KahnEpoch :=
  let seqOps : CoreId → List BioIoOp := fun c => e1.ops c ++ e2.ops c
  let seqInv : Vec4 Nat → BioSharedState → Prop := fun q sh =>
    (Vec4Le q (epochEndVec e1.ops) ∧ (∃ c, q.get c < (e1.ops c).length) ∧ e1.inv q sh) ∨
    (Vec4Le (epochEndVec e1.ops) q ∧ e2.inv (vec4SubLens q e1.ops) sh)
  { ops := seqOps
    pre := e1.pre
    post := e2.post
    inv := seqInv
    inv_eq := fun q sh₁ sh₂ hsc hi => hi.elim
      (fun ⟨h1, h2, h3⟩ => .inl ⟨h1, h2, e1.inv_eq q sh₁ sh₂ hsc h3⟩)
      (fun ⟨h1, h2⟩ => .inr ⟨h1, e2.inv_eq _ sh₁ sh₂ hsc h2⟩)
    inv_init := fun sh hpre => by
      by_cases hex : ∃ c : CoreId, 0 < (e1.ops c).length
      · exact .inl ⟨fun c => by rw [vec4_zero_get']; exact Nat.zero_le _,
          by rcases hex with ⟨c, hc⟩; exact ⟨c, by rw [vec4_zero_get']; exact hc⟩,
          e1.inv_init sh hpre⟩
      · have hzero : epochEndVec e1.ops = ⟨0, 0, 0, 0⟩ := by
          have hz : ∀ c : CoreId, (e1.ops c).length = 0 := fun c =>
            Nat.eq_zero_of_not_pos fun hp => hex ⟨c, hp⟩
          simp [epochEndVec, hz 0, hz 1, hz 2, hz 3]
        have hdone := e1.inv_done sh (show e1.inv (epochEndVec e1.ops) sh by
          rw [hzero]
          exact e1.inv_init sh hpre)
        exact .inr ⟨fun c => by rw [hzero]; exact Nat.le_refl _,
          by rw [← hzero, vec4SubLens_end]; exact e2.inv_init sh (hLink sh hdone)⟩
    inv_step := fun q sh cid hk hle hinv => by
      rcases hinv with ⟨hle1, hex, hi1⟩ | ⟨hge1, hi2⟩
      · have hcidLe := hle1 cid
        rw [epochEndVec_get] at hcidLe
        by_cases hlt1 : q.get cid < (e1.ops cid).length
        · have hEqOp : (seqOps cid)[q.get cid]'hk = (e1.ops cid)[q.get cid]'hlt1 :=
            List.getElem_append_left hlt1
          rw [hEqOp]
          have hst := e1.inv_step q sh cid hlt1
            (fun c => by simpa [epochEndVec_get] using hle1 c) hi1
          have hle1' : Vec4Le (q.set cid (q.get cid + 1)) (epochEndVec e1.ops) := by
            intro c
            by_cases hc : c = cid
            · subst hc; rw [Vec4.get_set_same, epochEndVec_get]; omega
            · rw [Vec4.get_set_of_ne _ (Ne.symm hc)]; exact hle1 c
          refine commOpStepOk_mono hst (fun sh' hi1' => ?_) (fun hh =>
            absurd hh (hNoHalt1 cid _ (List.getElem_mem hlt1)))
          by_cases hex' : ∃ c, (q.set cid (q.get cid + 1)).get c < (e1.ops c).length
          · exact .inl ⟨hle1', hex', hi1'⟩
          · have heqEnd : q.set cid (q.get cid + 1) = epochEndVec e1.ops := by
              have hEqC : ∀ c : CoreId, (q.set cid (q.get cid + 1)).get c = (e1.ops c).length := by
                intro c
                have hleC : (q.set cid (q.get cid + 1)).get c ≤ (e1.ops c).length := by
                  simpa [epochEndVec_get] using hle1' c
                have hgeC : ¬ (q.set cid (q.get cid + 1)).get c < (e1.ops c).length :=
                  fun hlt => hex' ⟨c, hlt⟩
                omega
              rcases hq' : q.set cid (q.get cid + 1) with ⟨a0, a1, a2, a3⟩
              have h0 : a0 = (e1.ops 0).length := by have := hEqC 0; rwa [hq'] at this
              have h1 : a1 = (e1.ops 1).length := by have := hEqC 1; rwa [hq'] at this
              have h2 : a2 = (e1.ops 2).length := by have := hEqC 2; rwa [hq'] at this
              have h3 : a3 = (e1.ops 3).length := by have := hEqC 3; rwa [hq'] at this
              simp only [epochEndVec, h0, h1, h2, h3]
            rw [heqEnd] at hi1' ⊢
            exact .inr ⟨fun _ => Nat.le_refl _,
              by rw [vec4SubLens_end]; exact e2.inv_init sh' (hLink sh' (e1.inv_done sh' hi1'))⟩
        · have heq1 : q.get cid = (e1.ops cid).length := by omega
          have hpos2 : 0 < (e2.ops cid).length := by
            simp only [seqOps, List.length_append] at hk
            omega
          have hEqOp : (seqOps cid)[q.get cid]'hk = (e2.ops cid)[0]'hpos2 := by
            rw [List.getElem_append_right (by omega)]
            simp [heq1]
          rw [hEqOp]
          exact commOpStepOk_of_blocked
            (e1.barrier_blocks q sh cid _ (fun c => by simpa [epochEndVec_get] using hle1 c)
              heq1 hex hi1 (hGate cid))
      · have hcidGe : (e1.ops cid).length ≤ q.get cid := by
          simpa [epochEndVec_get] using hge1 cid
        have hk2 : (vec4SubLens q e1.ops).get cid < (e2.ops cid).length := by
          rw [vec4SubLens_get]
          simp only [seqOps, List.length_append] at hk
          omega
        have hEqOp : (seqOps cid)[q.get cid]'hk =
            (e2.ops cid)[(vec4SubLens q e1.ops).get cid]'hk2 := by
          rw [List.getElem_append_right hcidGe]
          simp [vec4SubLens_get]
        rw [hEqOp]
        have hle2 : ∀ c, (vec4SubLens q e1.ops).get c ≤ (e2.ops c).length := by
          intro c
          have hc := hle c
          simp only [seqOps, List.length_append] at hc
          rw [vec4SubLens_get]
          omega
        have hst := e2.inv_step (vec4SubLens q e1.ops) sh cid hk2 hle2 hi2
        have hge1' : Vec4Le (epochEndVec e1.ops) (q.set cid (q.get cid + 1)) := by
          intro c
          by_cases hc : c = cid
          · subst hc; rw [Vec4.get_set_same, epochEndVec_get]; omega
          · rw [Vec4.get_set_of_ne _ (Ne.symm hc)]; exact hge1 c
        have hNext : ∀ sh',
            e2.inv ((vec4SubLens q e1.ops).set cid ((vec4SubLens q e1.ops).get cid + 1)) sh' →
            seqInv (q.set cid (q.get cid + 1)) sh' := fun sh' hi2' =>
          Or.inr ⟨hge1', by rw [vec4SubLens_set q e1.ops cid hcidGe]; exact hi2'⟩
        generalize hop : (e2.ops cid)[(vec4SubLens q e1.ops).get cid]'hk2 = op at hst ⊢
        cases op with
        | halt =>
          dsimp only [CommOpStepOk] at hst ⊢
          have h0ge : (e1.ops 0).length ≤ q.get 0 := by simpa [epochEndVec_get] using hge1 0
          have h0eq : (vec4SubLens q e1.ops).get 0 + 1 = (e2.ops 0).length := hst.2.1
          rw [vec4SubLens_get] at h0eq
          refine ⟨hst.1, ?_, hNext _ hst.2.2⟩
          simp only [seqOps, List.length_append]
          omega
        | pure | readClk | fifoPush _ _ | fifoPushAny _ | fifoPop _ _
        | evSet _ | evClr _ | evWait _ =>
          exact commOpStepOk_mono hst hNext (fun h => by cases h)
    inv_done := fun sh hinv => by
      have hsubEnd : vec4SubLens (epochEndVec seqOps) e1.ops = epochEndVec e2.ops := by
        change (⟨(e1.ops 0 ++ e2.ops 0).length - (e1.ops 0).length,
          (e1.ops 1 ++ e2.ops 1).length - (e1.ops 1).length,
          (e1.ops 2 ++ e2.ops 2).length - (e1.ops 2).length,
          (e1.ops 3 ++ e2.ops 3).length - (e1.ops 3).length⟩ : Vec4 Nat) = epochEndVec e2.ops
        simp only [epochEndVec, List.length_append]
        congr 1 <;> omega
      rcases hinv with ⟨hle1, hex, hi1⟩ | ⟨_, hi2⟩
      · rcases hex with ⟨c, hlt⟩
        change (epochEndVec seqOps).get c < (e1.ops c).length at hlt
        rw [epochEndVec_get] at hlt
        simp only [seqOps, List.length_append] at hlt
        omega
      · exact e2.inv_done sh (show e2.inv (epochEndVec e2.ops) sh by
          rw [← hsubEnd]
          exact hi2)
    nextBlocked := e2.nextBlocked
    barrier_blocks := fun q sh cid op hle heq hex hinv hnb => by
      rcases hinv with ⟨hle1, _, _⟩ | ⟨hge1, hi2⟩
      · have hcLe := hle1 cid
        have hpos2 := hNonEmpty2 cid
        simp only [epochEndVec_get, seqOps, List.length_append] at heq hcLe
        omega
      · have hle2 : ∀ c, (vec4SubLens q e1.ops).get c ≤ (e2.ops c).length := fun c => by
          have := hle c
          simp only [seqOps, List.length_append] at this
          rw [vec4SubLens_get]
          omega
        have heq2 : (vec4SubLens q e1.ops).get cid = (e2.ops cid).length := by
          rw [vec4SubLens_get]
          simp only [seqOps, List.length_append] at heq
          omega
        have hex2 : ∃ c, (vec4SubLens q e1.ops).get c < (e2.ops c).length := by
          rcases hex with ⟨c, hlt⟩
          have hcGe : (e1.ops c).length ≤ q.get c := by simpa [epochEndVec_get] using hge1 c
          simp only [seqOps, List.length_append] at hlt
          exact ⟨c, by rw [vec4SubLens_get]; omega⟩
        exact e2.barrier_blocks (vec4SubLens q e1.ops) sh cid op hle2 heq2 hex2 hi2 hnb
    sched := e1.sched ++ e2.sched
    sched_unblocked := by
      have h1 : ∀ (s : List CoreId) (q : Vec4 Nat),
          Vec4Le q (epochEndVec e1.ops) →
          CommSchedUnblocked e1.ops e1.inv s q →
          CommSchedUnblocked seqOps seqInv s q := by
        intro s
        induction s with
        | nil => intro _ _ _; trivial
        | cons c rest ih =>
          intro q hle1 ⟨hk1, hg1, hr1⟩
          have hk' : q.get c < (seqOps c).length := by
            simp only [seqOps, List.length_append]
            omega
          refine ⟨hk', ?_, ?_⟩
          · intro sh hinv
            have hEqOp : (seqOps c)[q.get c]'hk' = (e1.ops c)[q.get c]'hk1 :=
              List.getElem_append_left hk1
            rw [hEqOp]
            rcases hinv with ⟨_, _, hi1⟩ | ⟨hge1, _⟩
            · exact hg1 sh hi1
            · have := hge1 c
              rw [epochEndVec_get] at this
              omega
          · exact ih (q.set c (q.get c + 1))
              (fun o => by
                by_cases ho : o = c
                · subst ho; rw [Vec4.get_set_same, epochEndVec_get]; omega
                · rw [Vec4.get_set_of_ne _ (Ne.symm ho)]; exact hle1 o)
              hr1
      have hu1 := h1 e1.sched ⟨0, 0, 0, 0⟩
        (fun c => by rw [vec4_zero_get']; exact Nat.zero_le _) e1.sched_unblocked
      have hu2 : CommSchedUnblocked seqOps seqInv e2.sched (schedProgress e1.sched ⟨0, 0, 0, 0⟩) :=
        by
        rw [e1.sched_complete]
        refine commSchedUnblocked_shift e1 e2 seqInv (fun q sh hge hinv => ?_) e2.sched
          (epochEndVec e1.ops) (fun _ => Nat.le_refl _) (by
            rw [vec4SubLens_end]; exact e2.sched_unblocked)
        rcases hinv with ⟨_, ⟨c, hlt⟩, _⟩ | ⟨_, hi2⟩
        · have := hge c
          rw [epochEndVec_get] at this
          omega
        · exact hi2
      have hApp : ∀ (s1 s2 : List CoreId) (q : Vec4 Nat),
          CommSchedUnblocked seqOps seqInv s1 q →
          CommSchedUnblocked seqOps seqInv s2 (schedProgress s1 q) →
          CommSchedUnblocked seqOps seqInv (s1 ++ s2) q := by
        intro s1 s2
        induction s1 with
        | nil => intro _ _ h2; exact h2
        | cons c rest ih =>
          intro q ⟨hk, hg, hr⟩ h2
          exact ⟨hk, hg, ih _ hr h2⟩
      exact hApp e1.sched e2.sched ⟨0, 0, 0, 0⟩ hu1 hu2
    sched_complete := by
      rw [schedProgress_append, e1.sched_complete]
      have ⟨hsub, hge⟩ :=
        schedProgress_shift e2.sched (epochEndVec e1.ops) e1.ops (fun _ => Nat.le_refl _)
      rw [vec4SubLens_end, e2.sched_complete] at hsub
      rcases hres : schedProgress e2.sched (epochEndVec e1.ops) with ⟨a0, a1, a2, a3⟩
      change schedProgress e2.sched (epochEndVec e1.ops) = _
      rw [hres] at hsub hge ⊢
      have h0 : a0 - (e1.ops 0).length = (e2.ops 0).length := congrArg (fun v => v.get 0) hsub
      have h1 : a1 - (e1.ops 1).length = (e2.ops 1).length := congrArg (fun v => v.get 1) hsub
      have h2 : a2 - (e1.ops 2).length = (e2.ops 2).length := congrArg (fun v => v.get 2) hsub
      have h3 : a3 - (e1.ops 3).length = (e2.ops 3).length := congrArg (fun v => v.get 3) hsub
      have g0 : (e1.ops 0).length ≤ a0 := hge 0
      have g1 : (e1.ops 1).length ≤ a1 := hge 1
      have g2 : (e1.ops 2).length ≤ a2 := hge 2
      have g3 : (e1.ops 3).length ≤ a3 := hge 3
      simp only [seqOps, List.length_append]
      congr 1 <;> omega
    progress := fun q hle hex => by
      by_cases hex1 : ∃ c, q.get c < (e1.ops c).length
      · by_cases hle1 : ∀ c, q.get c ≤ (e1.ops c).length
        · obtain ⟨cid, hk1, hen1⟩ := e1.progress q hle1 hex1
          have hk' : q.get cid < (seqOps cid).length := by
            simp only [seqOps, List.length_append]; omega
          refine ⟨cid, hk', fun sh hinv => ?_⟩
          rw [show (seqOps cid)[q.get cid]'hk' = (e1.ops cid)[q.get cid]'hk1 from
            List.getElem_append_left hk1]
          rcases hinv with ⟨_, _, hi1⟩ | ⟨hge1, _⟩
          · exact hen1 sh hi1
          · exfalso
            rcases hex1 with ⟨c, hlt⟩
            have := hge1 c
            rw [epochEndVec_get] at this
            omega
        · -- Unreachable progress vector (`∃ c1 < len1` and `∃ c2 > len1`): `seqInv q sh` is False!
          rcases hex with ⟨cid, hk⟩
          refine ⟨cid, hk, fun sh hinv => ?_⟩
          exfalso
          rcases hinv with ⟨hle1', _, _⟩ | ⟨hge1, _⟩
          · exact hle1 fun c => by simpa [epochEndVec_get] using hle1' c
          · rcases hex1 with ⟨c, hlt⟩
            have := hge1 c
            rw [epochEndVec_get] at this
            omega
      · have hge1 : ∀ c, (e1.ops c).length ≤ q.get c := fun c =>
          Nat.le_of_not_lt fun hlt => hex1 ⟨c, hlt⟩
        have hle2 : ∀ c, (vec4SubLens q e1.ops).get c ≤ (e2.ops c).length := fun c => by
          have := hle c
          simp only [seqOps, List.length_append] at this
          rw [vec4SubLens_get]
          omega
        have hex2 : ∃ c, (vec4SubLens q e1.ops).get c < (e2.ops c).length := by
          rcases hex with ⟨c, hlt⟩
          have := hge1 c
          simp only [seqOps, List.length_append] at hlt
          exact ⟨c, by rw [vec4SubLens_get]; omega⟩
        obtain ⟨cid, hk2, hen2⟩ := e2.progress (vec4SubLens q e1.ops) hle2 hex2
        have hk' : q.get cid < (seqOps cid).length := by
          rw [vec4SubLens_get] at hk2
          simp only [seqOps, List.length_append]
          omega
        refine ⟨cid, hk', fun sh hinv => ?_⟩
        have hEqOp : (seqOps cid)[q.get cid]'hk' =
            (e2.ops cid)[(vec4SubLens q e1.ops).get cid]'hk2 := by
          rw [List.getElem_append_right (hge1 cid)]
          simp [vec4SubLens_get]
        rw [hEqOp]
        rcases hinv with ⟨_, ⟨c, hlt⟩, _⟩ | ⟨_, hi2⟩
        · exfalso; exact hex1 ⟨c, hlt⟩
        · exact hen2 sh hi2 }

theorem KahnEpoch.seq_ops (e1 e2 : KahnEpoch)
    (hL : ∀ sh, e1.post sh → e2.pre sh)
    (hNH : ∀ cid op, op ∈ e1.ops cid → op ≠ .halt)
    (hNE : ∀ cid, 0 < (e2.ops cid).length)
    (hG : ∀ cid, e1.nextBlocked cid ((e2.ops cid)[0]'(hNE cid))) (c : CoreId) :
    (e1.seq e2 hL hNH hNE hG).ops c = e1.ops c ++ e2.ops c := by
  unfold KahnEpoch.seq
  rfl

theorem KahnEpoch.seq_pre (e1 e2 : KahnEpoch)
    (hL : ∀ sh, e1.post sh → e2.pre sh)
    (hNH : ∀ cid op, op ∈ e1.ops cid → op ≠ .halt)
    (hNE : ∀ cid, 0 < (e2.ops cid).length)
    (hG : ∀ cid, e1.nextBlocked cid ((e2.ops cid)[0]'(hNE cid))) :
    (e1.seq e2 hL hNH hNE hG).pre = e1.pre := by
  unfold KahnEpoch.seq
  rfl

theorem KahnEpoch.seq_post (e1 e2 : KahnEpoch)
    (hL : ∀ sh, e1.post sh → e2.pre sh)
    (hNH : ∀ cid op, op ∈ e1.ops cid → op ≠ .halt)
    (hNE : ∀ cid, 0 < (e2.ops cid).length)
    (hG : ∀ cid, e1.nextBlocked cid ((e2.ops cid)[0]'(hNE cid))) :
    (e1.seq e2 hL hNH hNE hG).post = e2.post := by
  unfold KahnEpoch.seq
  rfl

theorem KahnEpoch.seq_nextBlocked (e1 e2 : KahnEpoch)
    (hL : ∀ sh, e1.post sh → e2.pre sh)
    (hNH : ∀ cid op, op ∈ e1.ops cid → op ≠ .halt)
    (hNE : ∀ cid, 0 < (e2.ops cid).length)
    (hG : ∀ cid, e1.nextBlocked cid ((e2.ops cid)[0]'(hNE cid))) :
    (e1.seq e2 hL hNH hNE hG).nextBlocked = e2.nextBlocked := by
  unfold KahnEpoch.seq
  rfl

theorem KahnEpoch.seq_inv_right_of_gt0 (e1 e2 : KahnEpoch)
    (hL : ∀ sh, e1.post sh → e2.pre sh)
    (hNH : ∀ cid op, op ∈ e1.ops cid → op ≠ .halt)
    (hNE : ∀ cid, 0 < (e2.ops cid).length)
    (hG : ∀ cid, e1.nextBlocked cid ((e2.ops cid)[0]'(hNE cid)))
    {q : Vec4 Nat} {sh : BioSharedState}
    (hgt : (e1.ops 0).length < q.get 0)
    (hinv : (e1.seq e2 hL hNH hNE hG).inv q sh) :
    Vec4Le (epochEndVec e1.ops) q ∧ e2.inv (vec4SubLens q e1.ops) sh := by
  unfold KahnEpoch.seq at hinv
  rcases hinv with ⟨hle1, _, _⟩ | hr
  · exfalso
    have h0 := hle1 0
    rw [epochEndVec_get] at h0
    omega
  · exact hr

/-- Lift a `KahnEpoch`'s communication-level progress witness to full instruction traces `tr`. -/
theorem commEpoch_progress_lift (tr : CoreId → List (BitVec 32 × BioIoOp)) (e : KahnEpoch)
    (hOps : ∀ c, commProj (tr c) = e.ops c) :
    ∀ p, (∀ c, p.get c ≤ (tr c).length) → (∃ c, p.get c < (tr c).length) →
      ∃ (cid : CoreId) (hk : p.get cid < (tr cid).length),
        ∀ sh, e.inv (vec4CommCount tr p) sh → CommOpEnabled ((tr cid)[p.get cid]'hk).2 sh := by
  intro p hle hex
  by_cases hPure : ∃ (c : CoreId) (hk : p.get c < (tr c).length), ((tr c)[p.get c]'hk).2.isComm =
    false
  · obtain ⟨cid, hk, hnc⟩ := hPure
    refine ⟨cid, hk, fun _ _ => ?_⟩
    cases hop : ((tr cid)[p.get cid]'hk).2 <;> simp [BioIoOp.isComm, CommOpEnabled, hop] at hnc ⊢
  · have hAllComm : ∀ (c : CoreId) (hk : p.get c < (tr c).length), ((tr c)[p.get c]'hk).2.isComm =
      true := by
      intro c hk
      cases h : ((tr c)[p.get c]'hk).2.isComm
      · exact absurd ⟨c, hk, h⟩ hPure
      · rfl
    let q := vec4CommCount tr p
    have hleQ : ∀ c, q.get c ≤ (e.ops c).length := fun c => by
      rw [← hOps c, vec4CommCount_get]
      exact commCount_le_len (tr c) (p.get c)
    have hexQ : ∃ c, q.get c < (e.ops c).length := by
      rcases hex with ⟨c, hk⟩
      obtain ⟨hq, _, _⟩ := commCount_succ_comm hk (hAllComm c hk)
      exact ⟨c, by rw [← hOps c, vec4CommCount_get]; exact hq⟩
    obtain ⟨cid, hq, hen⟩ := e.progress q hleQ hexQ
    have hk : p.get cid < (tr cid).length := Classical.byContradiction fun hge => by
      have heq : p.get cid = (tr cid).length := by have := hle cid; omega
      rw [← hOps cid, vec4CommCount_get, heq, commCount_full] at hq
      omega
    obtain ⟨hq', hOpEq, _⟩ := commCount_succ_comm hk (hAllComm cid hk)
    refine ⟨cid, hk, fun sh hinv => ?_⟩
    have h1 := hen sh hinv
    have h2 : (e.ops cid)[q.get cid]'hq = (commProj (tr cid))[commCount (tr cid) (p.get cid)]'hq' :=
      by
      have heqL : e.ops cid = commProj (tr cid) := (hOps cid).symm
      have heqI : q.get cid = commCount (tr cid) (p.get cid) := vec4CommCount_get tr p cid
      clear hen h1 hOpEq
      revert hq
      rw [heqL, heqI]
      intro _
      rfl
    rw [hOpEq] at h2
    rwa [h2] at h1

end

/-! ## 4. Reusable SPSC `FifoWindow` & Hardware Event Lemmas -/

@[expose] public section

/-- SPSC FIFO window invariant: `f.entries` equals the exact slice `(xs.take wr).drop rd`. -/
def FifoWindow (xs : List (BitVec 32)) (rd wr : Nat) (f : BioFifo) : Prop :=
  rd ≤ wr ∧ wr ≤ xs.length ∧ f.entries = (xs.take wr).drop rd

theorem fifoWindow_init (xs : List (BitVec 32)) {f : BioFifo} (he : f.entries = []) :
    FifoWindow xs 0 0 f :=
  ⟨Nat.le_refl 0, Nat.zero_le _, by simp [he]⟩

theorem fifoWindow_full_init (xs : List (BitVec 32)) {f : BioFifo} (he : f.entries = xs) :
    FifoWindow xs 0 xs.length f :=
  ⟨Nat.zero_le _, Nat.le_refl _, by simp [he]⟩

theorem fifoWindow_push {xs : List (BitVec 32)} {rd wr : Nat} {f : BioFifo}
    (h : FifoWindow xs rd wr f) (hlt : wr < xs.length) (hw : f.writable = true) :
    FifoWindow xs rd (wr + 1) (f.push (xs[wr]'hlt)) := by
  rcases h with ⟨hrw, hwl, hent⟩
  refine ⟨by omega, by omega, ?_⟩
  simp only [BioFifo.push, hw, ↓reduceIte, hent]
  rw [List.take_succ_eq_append_getElem hlt, List.drop_append_of_le_length (by simp; omega)]

theorem fifoWindow_pop {xs : List (BitVec 32)} {rd wr : Nat} {f : BioFifo}
    (h : FifoWindow xs rd wr f) (hr : f.readable = true) :
    ∃ (hrd : rd < wr) (rest : List (BitVec 32)),
      f.entries = (xs[rd]'(by rcases h with ⟨_, hwl, _⟩; omega)) :: rest ∧
      FifoWindow xs (rd + 1) wr f.pop.2 := by
  rcases h with ⟨hrw, hwl, hent⟩
  have hne : f.entries ≠ [] := by
    simp [BioFifo.readable] at hr
    exact hr
  have hrd : rd < wr := Classical.byContradiction fun hge => by
    have : (xs.take wr).drop rd = [] := List.drop_eq_nil_of_le (by simp; omega)
    exact hne (hent.trans this)
  have hdrop : (xs.take wr).drop rd = (xs[rd]'(by omega)) :: (xs.take wr).drop (rd + 1) := by
    have h1 : rd < (xs.take wr).length := by simp; omega
    rw [List.drop_eq_getElem_cons h1, List.getElem_take]
  refine ⟨hrd, (xs.take wr).drop (rd + 1), hent.trans hdrop, ?_⟩
  refine ⟨by omega, hwl, ?_⟩
  simp [BioFifo.pop, hent, hdrop]

theorem fifoWindow_empty {xs : List (BitVec 32)} {rd wr : Nat} {f : BioFifo}
    (h : FifoWindow xs rd wr f) (heq : rd = wr) :
    f.entries = [] ∧ f.readable = false := by
  rcases h with ⟨_, hwl, hent⟩
  have he : f.entries = [] := by
    rw [hent, heq]
    exact List.drop_eq_nil_of_le (by simp; omega)
  exact ⟨he, by simp [BioFifo.readable, he]⟩

theorem fifoWindow_writable_of_lt {xs : List (BitVec 32)} {rd wr : Nat} {f : BioFifo}
    (h : FifoWindow xs rd wr f) (hlt : wr - rd < bioFifoDepth) :
    f.writable = true := by
  rcases h with ⟨_, hwl, hent⟩
  simp only [BioFifo.writable, hent, List.length_drop, List.length_take, decide_eq_true_eq]
  omega

theorem fifoWindow_readable_of_lt {xs : List (BitVec 32)} {rd wr : Nat} {f : BioFifo}
    (h : FifoWindow xs rd wr f) (hlt : rd < wr) :
    f.readable = true := by
  rcases h with ⟨_, hwl, hent⟩
  simp only [BioFifo.readable, hent, Bool.not_eq_true', List.isEmpty_eq_false_iff]
  intro he
  have hlen := congrArg List.length he
  simp only [List.length_drop, List.length_take, List.length_nil] at hlen
  omega

/-- Hardware event bit `b < 24` in `sh.eventBits` controls `((1#32 <<< b) &&& sh.aggregatedEvents) ≠
0`. -/
theorem evBit_and_aggregatedEvents_ne_zero (sh : BioSharedState) {b : Nat} (hb : b < 24) :
    ((1#32 <<< b) &&& sh.aggregatedEvents) ≠ 0#32 ↔ sh.eventBits.getLsbD b = true := by
  constructor
  · intro hne
    exact Classical.byContradiction fun hfalse => by
      have hbf : sh.eventBits.getLsbD b = false := Bool.eq_false_iff.mpr hfalse
      apply hne
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BioSharedState.aggregatedEvents,
        BitVec.getLsbD_append, BitVec.getLsbD_zero]
      by_cases hEq : i = b
      · subst hEq
        simp only [hb, ↓reduceIte, hbf, Bool.and_false]
      · by_cases hlt : i < b
        · simp [hlt]
        · have h1 : (1#32 : BitVec 32).getLsbD (i - b) = false := by
            cases hsub : i - b with
            | zero => omega
            | succ k =>
              have : (1#32 : BitVec 32).toNat = 1 := rfl
              simp [BitVec.getLsbD, this, Nat.testBit, Nat.shiftRight_eq_div_pow,
                Nat.div_eq_of_lt (Nat.one_lt_pow (Nat.succ_ne_zero k) (by omega : 1 < 2))]
          simp [hlt, h1]
  · intro hbt
    intro hz
    have hbit := congrArg (fun v : BitVec 32 => v.getLsbD b) hz
    have hb32 : b < 32 := by omega
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BioSharedState.aggregatedEvents,
      BitVec.getLsbD_append, BitVec.getLsbD_zero, hb, hb32, decide_true, Nat.lt_irrefl,
      decide_false, Bool.not_false, Nat.sub_self,
      show (1#32 : BitVec 32).getLsbD 0 = true from rfl,
      Bool.true_and, ↓reduceIte, hbt] at hbit
    cases hbit

/-- Setting bit `b < 24` in `eventBits` via `||| (1#24 <<< b)`. -/
theorem evBits_or_getLsbD (ev m : BitVec 24) (i : Nat) :
    (ev ||| m).getLsbD i = (ev.getLsbD i || m.getLsbD i) :=
  BitVec.getLsbD_or

/-- Clearing bit `b < 24` in `eventBits` via `&&& ~~~m`. -/
theorem evBits_and_not_getLsbD (ev m : BitVec 24) {i : Nat} (hi : i < 24) :
    (ev &&& ~~~m).getLsbD i = (ev.getLsbD i && !m.getLsbD i) := by
  simp [hi]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio
