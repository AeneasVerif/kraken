/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.Common
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.LiveRank

/-!
# Generic 3-Core Kahn Process Network Composition Engine (`Ed25519_3Bio.KahnExec`)

Composes 3 independent single-core `CoreIoExec` traces (`c ∈ {0, 1, 2}`, core 3 disabled)
together with a shared channel/event invariant `commInv` and a secret-independent `.coreStep`-only
wave schedule `waveSched : List (Fin 3)` into a complete zero-Kraken-TCB `MultiCoreExecSpec`
(`mask = 7#4`), `BioCryptoOpContract`, `Safely`, and `LiveRank` fair termination.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

open Kraken
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

/-! ## 1. Pure Schedule-Progress Helpers & `Kahn3CoreSpec` -/

/-- Exact retired step count per active core (`Fin 3`) after executing `sched`. -/
def schedProgress : List (Fin 3) → (Nat × Nat × Nat) → Nat × Nat × Nat
  | [], p => p
  | c :: rest, (p0, p1, p2) =>
    match c.val with
    | 0 => schedProgress rest (p0 + 1, p1, p2)
    | 1 => schedProgress rest (p0, p1 + 1, p2)
    | _ => schedProgress rest (p0, p1, p2 + 1)

/-- Read active core `c`'s progress from a 3-tuple `(p0, p1, p2)`. -/
def progGet (p : Nat × Nat × Nat) (c : Fin 3) : Nat :=
  match c.val with
  | 0 => p.1
  | 1 => p.2.1
  | _ => p.2.2

/-- Increment active core `c`'s progress in a 3-tuple `(p0, p1, p2)`. -/
def progInc (p : Nat × Nat × Nat) (c : Fin 3) : Nat × Nat × Nat :=
  match c.val with
  | 0 => (p.1 + 1, p.2.1, p.2.2)
  | 1 => (p.1, p.2.1 + 1, p.2.2)
  | _ => (p.1, p.2.1, p.2.2 + 1)

/-- Predicate asserting that every step `c` in `sched` retires cleanly (unblocked). -/
def SchedUnblocked (tr : Fin 3 → List (BitVec 32 × BioIoOp))
    (CommInv : Nat × Nat × Nat → BioSharedState → Prop) :
    List (Fin 3) → Nat × Nat × Nat → Prop
  | [], _ => True
  | c :: rest, p =>
    ∃ hk : progGet p c < (tr c).length,
      (∀ sh, CommInv p sh →
        match ((tr c)[progGet p c]'hk).2 with
        | .fifoPush fid _ | .fifoPushAny fid => (sh.fifos.get fid).writable = true
        | .fifoPop fid _ => (sh.fifos.get fid).readable = true
        | .evWait mask => (mask &&& sh.aggregatedEvents) ≠ 0#32
        | _ => True) ∧
      SchedUnblocked tr CommInv rest (progInc p c)

/-- Completion predicate for a 3-core BIO crypto program (`mask = 7#4`): Core 0 has halted. -/
def Core3Done (bio : BioSystem) : Prop := (bio.cores.get 0).trapped = true

/-- **3-Core Kahn Channel & Execution Specification (`Kahn3CoreSpec`):**
Decouples per-core instruction-level `CoreIoExec` proofs from multi-core channel/event
serialization (`commInv`) and the secret-independent `.coreStep`-only schedule `waveSched`. -/
structure Kahn3CoreSpec (Inp : Type) (imemPred : Vec4 Imem → Prop) (validInp : Inp → Prop)
    (feedInputs : Inp → BioSystem → BioSystem) (expectedOut : Inp → List (BitVec 32)) where
  coreImemOk : Fin 3 → Imem → Prop
  imemPred_of_ok : ∀ imems : Vec4 Imem,
    (∀ c : Fin 3, coreImemOk c (imems.get (activeCoreId c))) → imemPred imems
  feed_frame : ∀ inp bio0, validInp inp → CryptoBioReadyState 7#4 imemPred bio0 →
    (feedInputs inp bio0).cores = bio0.cores ∧
    (feedInputs inp bio0).coreEnabled = bio0.coreEnabled ∧
    (feedInputs inp bio0).shared.imems = bio0.shared.imems
  pcs : Fin 3 → List (BitVec 32)
  endPc : Fin 3 → BitVec 32
  tr : Inp → Fin 3 → List (BitVec 32 × BioIoOp)
  tr_pcs : ∀ inp c, validInp inp → (tr inp c).map Prod.fst = pcs c
  coreAt : Inp → Fin 3 → Nat → BioCoreState → Imem → Prop
  coreAt_init : ∀ inp bio0 c, validInp inp → CryptoBioReadyState 7#4 imemPred bio0 →
    coreAt inp c 0 ((feedInputs inp bio0).cores.get (activeCoreId c))
      ((feedInputs inp bio0).shared.imems.get (activeCoreId c))
  coreAt_imem : ∀ inp c k st im, validInp inp → k ≤ (tr inp c).length →
    coreAt inp c k st im → coreImemOk c im
  coreAt_step : ∀ inp c (k : Nat) (hk : k < (tr inp c).length) st im sh,
    validInp inp → coreAt inp c k st im → sh.imems.get (activeCoreId c) = im →
    st.pc = ((tr inp c)[k]'hk).1 ∧ st.trapped = false ∧
    NoQuantumAccess (activeCoreId c) st sh ∧ NoGpioAccess (activeCoreId c) st sh ∧
    IoStepMatches (activeCoreId c) ((tr inp c)[k]'hk).2 st sh (coreAt inp c (k + 1))
  coreAt_end : ∀ inp c st im, validInp inp →
    coreAt inp c (tr inp c).length st im →
    CoreEndState c st im ∧ st.pc = endPc c
  commInv : Inp → Nat × Nat × Nat → BioSharedState → Prop
  comm_eq : ∀ inp p sh₁ sh₂, SharedCommStateEq sh₁ sh₂ → commInv inp p sh₁ → commInv inp p sh₂
  comm_init : ∀ inp bio0, validInp inp → CryptoBioReadyState 7#4 imemPred bio0 →
    commInv inp (0, 0, 0) (feedInputs inp bio0).shared
  comm_step : ∀ inp p sh c (hk : progGet p c < (tr inp c).length),
    validInp inp → commInv inp p sh →
    let p' := progInc p c
    match ((tr inp c)[progGet p c]'hk).2 with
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
    | .halt => c = 0 ∧ p.1 + 1 = (tr inp 0).length ∧ commInv inp p' sh
  comm_done_out : ∀ inp p sh, validInp inp →
    (∀ c : Fin 3, progGet p c ≤ (tr inp c).length) →
    p.1 = (tr inp 0).length → commInv inp p sh →
    (sh.fifos.get ⟨2, by decide⟩).entries = expectedOut inp ∧
    (expectedOut inp).length = 8 ∧
    (sh.fifos.get ⟨3, by decide⟩).entries.length = 1
  waveSched : List (Fin 3)
  wave_unblocked : ∀ inp, validInp inp →
    SchedUnblocked (tr inp) (commInv inp) waveSched (0, 0, 0)
  wave_reaches_c0_end : (schedProgress waveSched (0, 0, 0)).1 = (pcs 0).length

/-- Core states match progress triple `p = (p0, p1, p2)` under `spec` (with core 3 disabled). -/
def Kahn3At {Inp : Type} {imemPred : Vec4 Imem → Prop} {validInp : Inp → Prop}
    {feedInputs : Inp → BioSystem → BioSystem} {expectedOut : Inp → List (BitVec 32)}
    (spec : Kahn3CoreSpec Inp imemPred validInp feedInputs expectedOut)
    (inp : Inp) (p : Nat × Nat × Nat) (bio : BioSystem) : Prop :=
  validInp inp ∧
  bio.coreEnabled = ⟨true, true, true, false⟩ ∧
  (bio.cores.get 3).trapped = false ∧
  (∀ c : Fin 3, progGet p c ≤ (spec.tr inp c).length) ∧
  spec.commInv inp p bio.shared ∧
  ∀ c : Fin 3,
    spec.coreAt inp c (progGet p c) (bio.cores.get (activeCoreId c))
      (bio.shared.imems.get (activeCoreId c))

/-- Existential arbitrary-interleaving invariant for `Kahn3CoreSpec`. -/
def Kahn3Inv {Inp : Type} {imemPred : Vec4 Imem → Prop} {validInp : Inp → Prop}
    {feedInputs : Inp → BioSystem → BioSystem} {expectedOut : Inp → List (BitVec 32)}
    (spec : Kahn3CoreSpec Inp imemPred validInp feedInputs expectedOut)
    (inp : Inp) (bio : BioSystem) : Prop :=
  ∃ p : Nat × Nat × Nat, Kahn3At spec inp p bio

/-- Total remaining steps across all 3 active cores at progress `p`. -/
def kahn3Rem {Inp : Type} {imemPred : Vec4 Imem → Prop} {validInp : Inp → Prop}
    {feedInputs : Inp → BioSystem → BioSystem} {expectedOut : Inp → List (BitVec 32)}
    (spec : Kahn3CoreSpec Inp imemPred validInp feedInputs expectedOut)
    (p : Nat × Nat × Nat) : Nat :=
  ((spec.pcs 0).length - p.1) + ((spec.pcs 1).length - p.2.1) + ((spec.pcs 2).length - p.2.2)

end

private theorem progGet_zero (c : Fin 3) : progGet (0, 0, 0) c = 0 := by
  rcases c with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ => rfl

private theorem progGet_inc_same (p : Nat × Nat × Nat) (c : Fin 3) :
    progGet (progInc p c) c = progGet p c + 1 := by
  rcases c with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ => rfl

private theorem progGet_inc_ne (p : Nat × Nat × Nat) {c d : Fin 3} (hne : c ≠ d) :
    progGet (progInc p c) d = progGet p d := by
  rcases c with ⟨n, hn⟩
  rcases d with ⟨m, hm⟩
  match n, hn, m, hm with
  | 0, _, 1, _ | 0, _, 2, _ | 1, _, 0, _ | 1, _, 2, _ | 2, _, 0, _ | 2, _, 1, _ => rfl
  | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ => exact absurd rfl hne

private theorem activeCoreId_inj {c d : Fin 3} (h : activeCoreId c = activeCoreId d) : c = d :=
  Fin.ext (congrArg (Fin.val (n := 4)) h)

private theorem activeCoreId_ne_3 (c : Fin 3) : activeCoreId c ≠ (3 : CoreId) := by
  intro h
  have := congrArg Fin.val h
  simp [activeCoreId] at this
  omega

private theorem mask7_enabled (bio : BioSystem)
    (h : ∀ c : CoreId, bio.coreEnabled.get c = (7#4).getLsbD c.val) :
    bio.coreEnabled = ⟨true, true, true, false⟩ := by
  rcases bio with ⟨_, ⟨e0, e1, e2, e3⟩, _, _⟩
  have h0 : e0 = true := h 0
  have h1 : e1 = true := h 1
  have h2 : e2 = true := h 2
  have h3 : e3 = false := h 3
  subst h0 h1 h2 h3
  rfl

private theorem enabled_activeCore (c : Fin 3) :
    (⟨true, true, true, false⟩ : Vec4 Bool).get (activeCoreId c) = true := by
  rcases c with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ => rfl

private theorem enabled_to_fin3 {bio : BioSystem}
    (hen7 : bio.coreEnabled = ⟨true, true, true, false⟩) {cid : CoreId}
    (hen : bio.coreEnabled.get cid = true) :
    ∃ c : Fin 3, activeCoreId c = cid := by
  rcases cid with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact ⟨0, rfl⟩
  | 1, _ => exact ⟨1, rfl⟩
  | 2, _ => exact ⟨2, rfl⟩
  | 3, _ =>
    rw [hen7] at hen
    cases hen

section Kahn3Core

variable {Inp : Type} {imemPred : Vec4 Imem → Prop} {validInp : Inp → Prop}
  {feedInputs : Inp → BioSystem → BioSystem} {expectedOut : Inp → List (BitVec 32)}
  (spec : Kahn3CoreSpec Inp imemPred validInp feedInputs expectedOut)

private theorem kahn3At_tr_len {inp : Inp} {c : Fin 3} (hI : validInp inp) :
    (spec.tr inp c).length = (spec.pcs c).length := by
  rw [← spec.tr_pcs inp c hI, List.length_map]

private theorem kahn3At_pc_active {inp : Inp} {p : Nat × Nat × Nat} {bio : BioSystem}
    (h : Kahn3At spec inp p bio) (c : Fin 3) :
    (bio.cores.get (activeCoreId c)).pc =
      if hk : progGet p c < (spec.pcs c).length then
        (spec.pcs c)[progGet p c]'hk
      else spec.endPc c := by
  have hlen := kahn3At_tr_len spec (c := c) h.1
  have hle := h.2.2.2.1 c
  by_cases hk : progGet p c < (spec.pcs c).length
  · have hk' : progGet p c < (spec.tr inp c).length := by omega
    have hst := spec.coreAt_step inp c (progGet p c) hk'
      (bio.cores.get (activeCoreId c)) (bio.shared.imems.get (activeCoreId c))
      bio.shared h.1 (h.2.2.2.2.2 c) rfl
    have hpcEq : ((spec.tr inp c)[progGet p c]'hk').1 = (spec.pcs c)[progGet p c]'hk := by
      have hm := spec.tr_pcs inp c h.1
      have h1 : ((spec.tr inp c).map Prod.fst)[progGet p c]'(by simp; exact hk') =
          ((spec.tr inp c)[progGet p c]'hk').1 := List.getElem_map ..
      simpa only [hm] using h1.symm
    simp only [hk, ↓reduceDIte, hst.1, hpcEq]
  · have heq : progGet p c = (spec.tr inp c).length := by omega
    have hend := spec.coreAt_end inp c (bio.cores.get (activeCoreId c))
      (bio.shared.imems.get (activeCoreId c)) h.1 (heq ▸ h.2.2.2.2.2 c)
    simp only [hk, ↓reduceDIte, hend.2]

private theorem kahn3At_viewEq {inp : Inp} {p : Nat × Nat × Nat} {s₁ s₂ : BioSystem}
    (hv : BioCryptoViewEq s₁ s₂) (h : Kahn3At spec inp p s₁) : Kahn3At spec inp p s₂ := by
  have hsc : SharedCommStateEq s₁.shared s₂.shared := by
    grind [BioCryptoViewEq, SharedCommStateEq]
  exact ⟨h.1, hv.2.1 ▸ h.2.1, hv.1 ▸ h.2.2.1, h.2.2.2.1,
    spec.comm_eq inp p _ _ hsc h.2.2.2.2.1,
    fun c => hv.1 ▸ hv.2.2.1 ▸ h.2.2.2.2.2 c⟩

private theorem kahn3At_noQuantum {inp : Inp} {p : Nat × Nat × Nat} {bio : BioSystem}
    (h : Kahn3At spec inp p bio) (c : Fin 3) :
    NoQuantumAccess (activeCoreId c) (bio.cores.get (activeCoreId c)) bio.shared := by
  have hle := h.2.2.2.1 c
  by_cases hlt : progGet p c < (spec.tr inp c).length
  · exact (spec.coreAt_step inp c (progGet p c) hlt _ _ bio.shared h.1
      (h.2.2.2.2.2 c) rfl).2.2.1
  · have heq : progGet p c = (spec.tr inp c).length := by omega
    have hend := (spec.coreAt_end inp c _ _ h.1 (heq ▸ h.2.2.2.2.2 c)).1
    unfold CoreEndState at hend
    by_cases h0 : c.val = 0
    · simp only [h0, ↓reduceIte] at hend
      exact noQuantumAccess_of_trapped _ _ _ hend
    · simp only [h0, ↓reduceIte] at hend
      exact (hend.2 bio.shared rfl).1

private theorem kahn3At_unblocked_step {inp : Inp} {p : Nat × Nat × Nat} {bio : BioSystem}
    (h : Kahn3At spec inp p bio) (c : Fin 3) (clk : BitVec 30)
    (hk : progGet p c < (spec.tr inp c).length)
    (hunb : match ((spec.tr inp c)[progGet p c]'hk).2 with
      | .fifoPush fid _ | .fifoPushAny fid => (bio.shared.fifos.get fid).writable = true
      | .fifoPop fid _ => (bio.shared.fifos.get fid).readable = true
      | .evWait mask => (mask &&& bio.shared.aggregatedEvents) ≠ 0#32
      | _ => True) :
    Kahn3At spec inp (progInc p c)
      (stepSystem bio (.coreStep (activeCoreId c) clk)).1 ∧
    ((stepSystem bio (.coreStep (activeCoreId c) clk)).1.cores.get 3).pc =
      (bio.cores.get 3).pc := by
  have hen : bio.coreEnabled.get (activeCoreId c) = true := by
    rw [h.2.1]
    exact enabled_activeCore c
  have hstep := spec.coreAt_step inp c (progGet p c) hk
    (bio.cores.get (activeCoreId c)) (bio.shared.imems.get (activeCoreId c))
    bio.shared h.1 (h.2.2.2.2.2 c) rfl
  have hcm := spec.comm_step inp p bio.shared c hk h.1 h.2.2.2.2.1
  have hle' : ∀ d : Fin 3, progGet (progInc p c) d ≤ (spec.tr inp d).length := by
    intro d
    by_cases hd : d = c
    · subst hd
      rw [progGet_inc_same]
      omega
    · rw [progGet_inc_ne _ (Ne.symm hd)]
      exact h.2.2.2.1 d
  have hsys : (stepSystem bio (.coreStep (activeCoreId c) clk)).1 =
      let r := stepCore (activeCoreId c) (bio.cores.get (activeCoreId c)) bio.shared
        { clkCount := clk }
      { bio with cores := bio.cores.set (activeCoreId c) r.1, shared := r.2.1 } := by
    simp [stepSystem, hen]
  have hc3t : ∀ st', ((bio.cores.set (activeCoreId c) st').get 3).trapped = false := fun st' => by
    rw [Vec4.get_set_of_ne _ (activeCoreId_ne_3 c)]
    exact h.2.2.1
  have hc3pc : ∀ st', ((bio.cores.set (activeCoreId c) st').get 3).pc = (bio.cores.get 3).pc :=
    fun st' => by rw [Vec4.get_set_of_ne _ (activeCoreId_ne_3 c)]
  have hother : ∀ (st' : BioCoreState) (sh' : BioSharedState),
      (∀ d : Fin 3, d ≠ c →
        sh'.imems.get (activeCoreId d) = bio.shared.imems.get (activeCoreId d)) →
      spec.coreAt inp c (progGet p c + 1) st' (sh'.imems.get (activeCoreId c)) →
      ∀ d : Fin 3, spec.coreAt inp d (progGet (progInc p c) d)
        ((bio.cores.set (activeCoreId c) st').get (activeCoreId d))
        (sh'.imems.get (activeCoreId d)) := by
    intro st' sh' ho hself d
    by_cases eqd : d = c
    · subst eqd
      rw [progGet_inc_same, Vec4.get_set_same]
      exact hself
    · have hne : activeCoreId c ≠ activeCoreId d := fun heq => eqd (activeCoreId_inj heq).symm
      rw [progGet_inc_ne _ (Ne.symm eqd), Vec4.get_set_of_ne _ hne, ho d eqd]
      exact h.2.2.2.2.2 d
  rw [hsys]
  generalize hop : ((spec.tr inp c)[progGet p c]'hk).2 = op at hstep hcm hunb
  rcases hstep with ⟨_, _, _, _, hio⟩
  cases op with
  | pure =>
    obtain ⟨st', im', hst, _, hm'⟩ := hio { clkCount := clk }
    rw [hst]
    dsimp only
    exact ⟨⟨h.1, h.2.1, hc3t st', hle',
      spec.comm_eq inp _ bio.shared _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hcm,
      hother st' _ (fun d hne => Vec4.get_set_of_ne _
        (fun heq => hne (activeCoreId_inj heq).symm) im')
        (by simpa [Vec4.get_set_same] using hm')⟩, hc3pc st'⟩
  | readClk =>
    obtain ⟨st', hst, hm'⟩ := hio { clkCount := clk }
    rw [hst]
    exact ⟨⟨h.1, h.2.1, hc3t st', hle', hcm, hother st' _ (fun _ _ => rfl) hm'⟩, hc3pc st'⟩
  | fifoPush fid val =>
    obtain ⟨st', hst, hm'⟩ := hio.2 hunb { clkCount := clk }
    rw [hst]
    exact ⟨⟨h.1, h.2.1, hc3t st', hle', hcm hunb, hother st' _ (fun _ _ => rfl) hm'⟩, hc3pc st'⟩
  | fifoPushAny fid =>
    obtain ⟨st', val, hst, hm'⟩ := hio.2 hunb { clkCount := clk }
    rw [hst]
    exact ⟨⟨h.1, h.2.1, hc3t st', hle', hcm hunb val, hother st' _ (fun _ _ => rfl) hm'⟩, hc3pc st'⟩
  | fifoPop fid val =>
    obtain ⟨⟨rest, hent⟩, hcm'⟩ := hcm hunb
    obtain ⟨st', hst, hm'⟩ := hio.2 rest hent { clkCount := clk }
    rw [hst]
    exact ⟨⟨h.1, h.2.1, hc3t st', hle', hcm', hother st' _ (fun _ _ => rfl) hm'⟩, hc3pc st'⟩
  | evSet mask =>
    obtain ⟨st', hst, hm'⟩ := hio { clkCount := clk }
    rw [hst]
    exact ⟨⟨h.1, h.2.1, hc3t st', hle', hcm, hother st' _ (fun _ _ => rfl) hm'⟩, hc3pc st'⟩
  | evClr mask =>
    obtain ⟨st', hst, hm'⟩ := hio { clkCount := clk }
    rw [hst]
    exact ⟨⟨h.1, h.2.1, hc3t st', hle', hcm, hother st' _ (fun _ _ => rfl) hm'⟩, hc3pc st'⟩
  | evWait mask =>
    obtain ⟨st', hst, hm'⟩ := hio.2 hunb { clkCount := clk }
    rw [hst]
    exact ⟨⟨h.1, h.2.1, hc3t st', hle', hcm hunb, hother st' _ (fun _ _ => rfl) hm'⟩, hc3pc st'⟩
  | halt =>
    obtain ⟨hst, hm'⟩ := hio { clkCount := clk }
    rw [hst]
    exact ⟨⟨h.1, h.2.1, hc3t _, hle', hcm.2.2, hother _ _ (fun _ _ => rfl) hm'⟩, hc3pc _⟩

private theorem kahn3At_coreStep {inp : Inp} {p : Nat × Nat × Nat} {bio : BioSystem}
    (h : Kahn3At spec inp p bio) (c : Fin 3) (clk : BitVec 30) :
    Kahn3At spec inp p (stepSystem bio (.coreStep (activeCoreId c) clk)).1 ∨
    (progGet p c < (spec.tr inp c).length ∧
      Kahn3At spec inp (progInc p c) (stepSystem bio (.coreStep (activeCoreId c) clk)).1) := by
  have hen : bio.coreEnabled.get (activeCoreId c) = true := by
    rw [h.2.1]
    exact enabled_activeCore c
  have hle := h.2.2.2.1 c
  by_cases hk : progGet p c < (spec.tr inp c).length
  · have hstep := spec.coreAt_step inp c (progGet p c) hk
      (bio.cores.get (activeCoreId c)) (bio.shared.imems.get (activeCoreId c))
      bio.shared h.1 (h.2.2.2.2.2 c) rfl
    rcases hstep with ⟨_, _, _, _, hio⟩
    cases hop : ((spec.tr inp c)[progGet p c]'hk).2 with
    | fifoPush fid val =>
      rw [hop] at hio
      cases hw : (bio.shared.fifos.get fid).writable with
      | false =>
        left
        have hblk := hio.1 hw { clkCount := clk }
        rwa [stepSystem_coreStep_blocked_eq bio (activeCoreId c) clk (by rw [hblk])]
      | true => exact .inr ⟨hk, (kahn3At_unblocked_step spec h c clk hk (by rw [hop]; exact hw)).1⟩
    | fifoPushAny fid =>
      rw [hop] at hio
      cases hw : (bio.shared.fifos.get fid).writable with
      | false =>
        left
        have hblk := hio.1 hw { clkCount := clk }
        rwa [stepSystem_coreStep_blocked_eq bio (activeCoreId c) clk (by rw [hblk])]
      | true => exact .inr ⟨hk, (kahn3At_unblocked_step spec h c clk hk (by rw [hop]; exact hw)).1⟩
    | fifoPop fid val =>
      rw [hop] at hio
      cases hr : (bio.shared.fifos.get fid).readable with
      | false =>
        left
        have hblk := hio.1 hr { clkCount := clk }
        rwa [stepSystem_coreStep_blocked_eq bio (activeCoreId c) clk (by rw [hblk])]
      | true => exact .inr ⟨hk, (kahn3At_unblocked_step spec h c clk hk (by rw [hop]; exact hr)).1⟩
    | evWait mask =>
      rw [hop] at hio
      by_cases hz : (mask &&& bio.shared.aggregatedEvents) = 0#32
      · left
        have hblk := hio.1 hz { clkCount := clk }
        rwa [stepSystem_coreStep_blocked_eq bio (activeCoreId c) clk (by rw [hblk])]
      · exact .inr ⟨hk, (kahn3At_unblocked_step spec h c clk hk (by rw [hop]; exact hz)).1⟩
    | pure | readClk | evSet _ | evClr _ | halt =>
      exact .inr ⟨hk, (kahn3At_unblocked_step spec h c clk hk (by rw [hop]; trivial)).1⟩
  · left
    have heq : progGet p c = (spec.tr inp c).length := by omega
    have hend := (spec.coreAt_end inp c _ _ h.1 (heq ▸ h.2.2.2.2.2 c)).1
    unfold CoreEndState at hend
    by_cases h0 : c.val = 0
    · simp only [h0, ↓reduceIte] at hend
      rwa [stepSystem_coreStep_trapped_eq bio (activeCoreId c) clk hend]
    · simp only [h0, ↓reduceIte] at hend
      have hnoop := (hend.2 bio.shared rfl).2.2 { clkCount := clk }
      have heqSys : (stepSystem bio (.coreStep (activeCoreId c) clk)).1 = bio := by
        simp [stepSystem, hen, hnoop, vec4_set_get_same]
      rwa [heqSys]

private def schedPcAt (c3pc : BitVec 32) (cid : CoreId) (p : Nat × Nat × Nat) : BitVec 32 :=
  if h3 : cid.val < 3 then
    let c : Fin 3 := ⟨cid.val, h3⟩
    if hk : progGet p c < (spec.pcs c).length then (spec.pcs c)[progGet p c]'hk
    else spec.endPc c
  else c3pc

private def schedPcTrace (c3pc : BitVec 32) (cid : CoreId) :
    List (Fin 3) → Nat × Nat × Nat → List (BitVec 32)
  | [], p => [schedPcAt spec c3pc cid p]
  | c :: rest, p => schedPcAt spec c3pc cid p :: schedPcTrace c3pc cid rest (progInc p c)

private theorem kahn3At_pc {inp : Inp} {p : Nat × Nat × Nat} {bio : BioSystem}
    (h : Kahn3At spec inp p bio) (c3pc : BitVec 32) (hc3 : (bio.cores.get 3).pc = c3pc)
    (cid : CoreId) :
    (bio.cores.get cid).pc = schedPcAt spec c3pc cid p := by
  unfold schedPcAt
  by_cases h3 : cid.val < 3
  · rw [dite_eq_left h3]
    exact kahn3At_pc_active spec h ⟨cid.val, h3⟩
  · have hcid3 : cid = 3 := Fin.ext (by omega)
    rw [dite_eq_right h3, hcid3]
    exact hc3

private theorem runTrace_sched_ok {inp : Inp} (sched : List (Fin 3)) (p : Nat × Nat × Nat)
    (bio : BioSystem) (c3pc : BitVec 32) (hc3 : (bio.cores.get 3).pc = c3pc)
    (h : Kahn3At spec inp p bio)
    (hunb : SchedUnblocked (spec.tr inp) (spec.commInv inp) sched p) :
    Kahn3At spec inp (schedProgress sched p)
      (runTrace bio (sched.map fun c => .coreStep (activeCoreId c) 0#30)) ∧
    ∀ cid : CoreId,
      corePcTrace cid bio (sched.map fun c => .coreStep (activeCoreId c) 0#30) =
        schedPcTrace spec c3pc cid sched p := by
  induction sched generalizing p bio with
  | nil =>
    exact ⟨h, fun cid => by simp [corePcTrace, schedPcTrace, kahn3At_pc spec h c3pc hc3 cid]⟩
  | cons c rest ih =>
    rcases hunb with ⟨hk, hguard, hrest⟩
    obtain ⟨hnext, hc3'⟩ := kahn3At_unblocked_step spec h c 0#30 hk (hguard bio.shared h.2.2.2.2.1)
    have hsp : schedProgress (c :: rest) p = schedProgress rest (progInc p c) := by
      rcases c with ⟨n, hn⟩
      match n, hn with
      | 0, _ | 1, _ | 2, _ => rfl
    rw [hsp]
    obtain ⟨hEnd, hTr⟩ := ih (progInc p c)
      (stepSystem bio (.coreStep (activeCoreId c) 0#30)).1 (hc3'.trans hc3) hnext hrest
    exact ⟨hEnd, fun cid => by
      simp only [List.map_cons, corePcTrace, schedPcTrace, kahn3At_pc spec h c3pc hc3 cid, hTr cid]⟩

private theorem kahn3At_init {inp : Inp} {bio0 : BioSystem} (hI : validInp inp)
    (hR : CryptoBioReadyState 7#4 imemPred bio0) :
    Kahn3At spec inp (0, 0, 0) (feedInputs inp bio0) :=
  let hf := spec.feed_frame inp bio0 hI hR
  ⟨hI, mask7_enabled _ (fun c => hf.2.1.symm ▸ hR.1 c),
   by rw [hf.1]; exact hR.2.2.1 3 rfl,
   fun c => by rw [progGet_zero]; exact Nat.zero_le _,
   spec.comm_init inp bio0 hI hR,
   fun c => by rw [progGet_zero]; exact spec.coreAt_init inp bio0 c hI hR⟩

end Kahn3Core

public section

/-- Lower any `Kahn3CoreSpec` into a zero-Kraken-TCB `MultiCoreExecSpec` (`mask = 7#4`). -/
def Kahn3CoreSpec.toMultiCoreSpec {Inp : Type} {imemPred : Vec4 Imem → Prop} {validInp : Inp → Prop}
    {feedInputs : Inp → BioSystem → BioSystem} {expectedOut : Inp → List (BitVec 32)}
    (spec : Kahn3CoreSpec Inp imemPred validInp feedInputs expectedOut) :
    MultiCoreExecSpec Inp 7#4 imemPred validInp feedInputs expectedOut where
  KInv := Kahn3Inv spec
  KDone := Core3Done
  inv_viewEq := fun _ _ _ hv ⟨p, hp⟩ => ⟨p, kahn3At_viewEq spec hv hp⟩
  done_viewEq := fun _ _ hv hd => by simpa [Core3Done, ← hv.1] using hd
  no_quantum := fun _ _ ⟨_, hp⟩ cid hen =>
    let ⟨c, hc⟩ := enabled_to_fin3 hp.2.1 hen
    hc ▸ kahn3At_noQuantum spec hp c
  init_ok := fun _ _ hI hR => ⟨(0, 0, 0), kahn3At_init spec hI hR⟩
  coreStep_preserves := fun _ _ cid clk ⟨p, hp⟩ hen =>
    let ⟨c, hc⟩ := enabled_to_fin3 hp.2.1 hen
    (hc ▸ kahn3At_coreStep spec hp c clk).elim (fun h => ⟨p, h⟩) (fun h => ⟨_, h.2⟩)
  imem_preserved := fun _ _ ⟨_, hp⟩ =>
    spec.imemPred_of_ok _ fun c =>
      spec.coreAt_imem _ c _ _ _ hp.1 (hp.2.2.2.1 c) (hp.2.2.2.2.2 c)
  no_pre_done_traps := fun inp _ ⟨p, hp⟩ hNotDone cid => by
    by_cases h3 : cid.val < 3
    · let c : Fin 3 := ⟨cid.val, h3⟩
      have hcid : activeCoreId c = cid := Fin.ext rfl
      rw [← hcid]
      by_cases h0 : c.val = 0
      · have hc0 : activeCoreId c = 0 := Fin.ext h0
        rw [hc0]
        exact Bool.eq_false_iff.mpr hNotDone
      · by_cases hlt : progGet p c < (spec.tr inp c).length
        · exact (spec.coreAt_step inp c _ hlt _ _ _ hp.1 (hp.2.2.2.2.2 c) rfl).2.1
        · have heq : progGet p c = (spec.tr inp c).length := by
            have := hp.2.2.2.1 c
            omega
          have hend := (spec.coreAt_end inp c _ _ hp.1 (heq ▸ hp.2.2.2.2.2 c)).1
          simp only [CoreEndState, h0, ↓reduceIte] at hend
          exact hend.1
    · have hcid3 : cid = 3 := Fin.ext (by omega)
      rw [hcid3]
      exact hp.2.2.1
  done_coreStep_mono := fun _ bio cid clk _ hd hen => by
    by_cases h0 : cid = 0
    · subst h0
      simpa [Core3Done, stepSystem_coreStep_trapped_eq bio 0 clk hd] using hd
    · simp only [Core3Done, stepSystem, hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [Vec4.get_set_of_ne _ h0]
      exact hd
  done_exact_output := fun inp _ ⟨p, hp⟩ hd => by
    have hp0 : p.1 = (spec.tr inp 0).length := by
      have hle := hp.2.2.2.1 0
      by_cases hlt : p.1 < (spec.tr inp 0).length
      · have hnt := (spec.coreAt_step inp 0 _ hlt _ _ _ hp.1 (hp.2.2.2.2.2 0) rfl).2.1
        change ((_ : BioSystem).cores.get 0).trapped = false at hnt
        exact absurd hnt (by simp [Core3Done] at hd; rw [hd]; decide)
      · change p.1 ≤ (spec.tr inp 0).length at hle
        omega
    exact spec.comm_done_out inp p _ hp.1 hp.2.2.2.1 hp0 hp.2.2.2.2.1
  waveEvs := spec.waveSched.map fun c => .coreStep (activeCoreId c) 0#30
  wave_only_coreStep := fun _ h =>
    let ⟨c, _, hEq⟩ := List.mem_map.mp h
    ⟨activeCoreId c, 0#30, hEq.symm⟩
  wave_reaches_done := fun inp bio0 hI hR => by
    have hf := spec.feed_frame inp bio0 hI hR
    have hEnd := (runTrace_sched_ok spec spec.waveSched (0, 0, 0) _
      ((bio0.cores.get 3).pc) (by rw [hf.1]) (kahn3At_init spec hI hR)
      (spec.wave_unblocked inp hI)).1
    have hp0 : progGet (schedProgress spec.waveSched (0, 0, 0)) 0 = (spec.tr inp 0).length := by
      change (schedProgress spec.waveSched (0, 0, 0)).1 = (spec.tr inp 0).length
      rw [spec.wave_reaches_c0_end, ← kahn3At_tr_len spec (c := 0) hI]
    have hend := (spec.coreAt_end inp 0 _ _ hEnd.1 (hp0 ▸ hEnd.2.2.2.2.2 0)).1
    exact hend
  wave_pc_ct := fun inp₁ inp₂ bio0 hI1 hI2 hR cid => by
    have hf1 := spec.feed_frame inp₁ bio0 hI1 hR
    have hf2 := spec.feed_frame inp₂ bio0 hI2 hR
    have h1 := (runTrace_sched_ok spec spec.waveSched (0, 0, 0) _
      ((bio0.cores.get 3).pc) (by rw [hf1.1]) (kahn3At_init spec hI1 hR)
      (spec.wave_unblocked inp₁ hI1)).2 cid
    have h2 := (runTrace_sched_ok spec spec.waveSched (0, 0, 0) _
      ((bio0.cores.get 3).pc) (by rw [hf2.1]) (kahn3At_init spec hI2 hR)
      (spec.wave_unblocked inp₂ hI2)).2 cid
    exact h1.trans h2.symm

/-- Construct a complete zero-Kraken-TCB `BioCryptoOpContract` (`mask = 7#4`) from any
`Kahn3CoreSpec`. -/
def mkKahn3CoreBioContract {Inp : Type} {imemPred : Vec4 Imem → Prop} {validInp : Inp → Prop}
    {feedInputs : Inp → BioSystem → BioSystem} {expectedOut : Inp → List (BitVec 32)}
    (spec : Kahn3CoreSpec Inp imemPred validInp feedInputs expectedOut) :
    BioCryptoOpContract Inp 7#4 imemPred validInp feedInputs expectedOut :=
  mkMultiCoreBioContract spec.toMultiCoreSpec

/-- `Safely` safety theorem for any `Kahn3CoreSpec`. -/
theorem kahn3Core_safely {Inp : Type} {imemPred : Vec4 Imem → Prop} {validInp : Inp → Prop}
    {feedInputs : Inp → BioSystem → BioSystem} {expectedOut : Inp → List (BitVec 32)}
    (spec : Kahn3CoreSpec Inp imemPred validInp feedInputs expectedOut)
    {inp : Inp} {bio0 : BioSystem} (hI : validInp inp)
    (hR : CryptoBioReadyState 7#4 imemPred bio0) :
    Safely cryptoEnvStepTrans
      (fun bio => Core3Done bio ∧
        (bio.shared.fifos.get ⟨2, by decide⟩).entries = expectedOut inp ∧
        (bio.shared.fifos.get ⟨3, by decide⟩).entries.length = 1)
      (feedInputs inp bio0) :=
  multiCore_safely spec.toMultiCoreSpec hI hR

/-- `LiveRank` fair termination for any `Kahn3CoreSpec` (weak fairness on productive steps). -/
theorem kahn3Core_fair_terminates {Inp : Type} {imemPred : Vec4 Imem → Prop} {validInp : Inp → Prop}
    {feedInputs : Inp → BioSystem → BioSystem} {expectedOut : Inp → List (BitVec 32)}
    (spec : Kahn3CoreSpec Inp imemPred validInp feedInputs expectedOut)
    {inp : Inp} {bio0 : BioSystem} (hI : validInp inp)
    (hR : CryptoBioReadyState 7#4 imemPred bio0)
    (rank : BioSystem → Nat)
    (hRankView : ∀ s₁ s₂, BioCryptoViewEq s₁ s₂ → rank s₁ = rank s₂)
    (hRankCore : ∀ bio cid clk, Kahn3Inv spec inp bio → bio.coreEnabled.get cid = true →
      rank (stepSystem bio (.coreStep cid clk)).1 ≤ rank bio)
    (hRankZero : ∀ bio, Kahn3Inv spec inp bio → rank bio = 0 → Core3Done bio)
    (tr : Nat → BioSystem) (evs : Nat → BioEvent)
    (h0 : tr 0 = feedInputs inp bio0) (hEv : ∀ i, IsCryptoEnvBioEvent (evs i))
    (hStep : ∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1)
    (hFair : WeakFairOn (fun i => 0 < rank (tr i))
      (fun i => rank (tr (i + 1)) < rank (tr i))) :
    LeadsTo (fun _ => True)
      (fun i => Core3Done (tr i) ∧
        ((tr i).shared.fifos.get ⟨2, by decide⟩).entries = expectedOut inp ∧
        ((tr i).shared.fifos.get ⟨3, by decide⟩).entries.length = 1) :=
  multiCore_fair_terminates spec.toMultiCoreSpec hI hR rank hRankView hRankCore hRankZero
    tr evs h0 hEv hStep hFair

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio
