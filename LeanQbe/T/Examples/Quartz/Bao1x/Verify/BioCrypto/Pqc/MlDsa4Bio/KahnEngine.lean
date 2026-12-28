/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio.KahnBase

/-!
# Generic 4-Core Kahn `Safely`, `CoreFair` Liveness, Universal-Schedule CT & Waves
(`BioCrypto.Pqc.MlDsa4Bio.KahnEngine`)

Master 4-core Kahn verification theorems built directly on `KahnBase`:
1. `kahn4SysAt_cryptoEnvStep`: exact step transition + `NoQuantumAccess` + SRAM framing +
   deterministic `kahn4ExpectedStepObs` for every `IsCryptoEnvBioEvent`.
2. `kahn4_steps_preserve`: universal IMEM + secret-SRAM `[maxWrW .. 1024)` + `NoQuantumAccess`
   preservation across all finite `BioSystemSteps` traces.
3. `kahn4_safely`: `Safely cryptoEnvStepTrans (Kahn4AllDone R)`.
4. `kahn4_fair_terminates`: `ActiveCoresFair evs 15#4 → LeadsTo (fun _ => True) (Kahn4AllDone R)`.
5. `kahn4_universal_schedule_ct`: **universal-schedule `(pc, memAccess, status)` CT** across
   arbitrary secret SRAM payloads, arbitrary interleavings, and arbitrary clocks!
6. `kahn4_run_wave`: constructive `BioSystemSteps` wave execution.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio

open Kraken
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

open scoped Classical

@[expose] public section

/-! ## 1. General `IsCryptoEnvBioEvent` Preservation & Step-Vector Uniqueness -/

/-- Exact next step-vector after any `BioEvent`. -/
noncomputable def kahn4NextVec (R : Kahn4Run) (p : Vec4 Nat) (ev : BioEvent) : Vec4 Nat :=
  match ev with
  | .coreStep cid _ => if R.coreCanAdvance cid p then p.set cid (p.get cid + 1) else p
  | _ => p

/-- Unified single-step theorem for ANY `IsCryptoEnvBioEvent`:
advances `p → kahn4NextVec R p ev`, preserves `Kahn4SysAt`, preserves all SRAM outside
`[minWrW c .. maxWrW c)`, proves `NoQuantumAccess` on all 4 cores, and emits exact
`kahn4ExpectedStepObs R p o ev`. -/
theorem kahn4SysAt_cryptoEnvStep {R : Kahn4Run} (hv : Kahn4RunValid R) {p : Vec4 Nat}
    {bio : BioSystem} (h : Kahn4SysAt R p bio) {ev : BioEvent} (hev : IsCryptoEnvBioEvent ev) :
    let (bio', st) := stepSystem bio ev
    Kahn4SysAt R (kahn4NextVec R p ev) bio' ∧
    (∀ c w, (w < R.minWrW c ∨ R.maxWrW c ≤ w) → w < 1024 →
      (bio'.shared.imems.get c).readWord (BitVec.ofNat 10 w) =
        (bio.shared.imems.get c).readWord (BitVec.ofNat 10 w)) ∧
    (∀ c : CoreId, NoQuantumAccess c (bio.cores.get c) bio.shared) ∧
    (∀ o : CoreId,
      ({ pc := (bio.cores.get o).pc
         memAccess := bioCoreMemAccess o (bio.cores.get o) bio.shared
         status := match ev with | .coreStep cid _ => if cid = o then st else none | _ => none } :
          BioObsStep) =
        kahn4ExpectedStepObs R p o ev) := by
  have hnqAll : ∀ c : CoreId, NoQuantumAccess c (bio.cores.get c) bio.shared := fun c =>
    (kahn4SysAt_coreStep hv h c 0#30).2.2.1
  have hViewPres : ∀ {bio'}, BioCryptoViewEq bio' bio → Kahn4SysAt R p bio' := fun hve =>
    ⟨h.1, fun c => hve.2.1.symm ▸ h.2.1 c, h.2.2.1,
     fun c => by
       rw [hve.1, hve.2.2.1]
       exact h.2.2.2.1 c,
     fun fid => hve.2.2.2.1.symm ▸ h.2.2.2.2.1 fid,
     hve.2.2.2.2.1.symm ▸ h.2.2.2.2.2.1,
     hve.2.2.2.2.2.1.symm ▸ h.2.2.2.2.2.2⟩
  cases ev with
  | coreStep cid clk =>
    have hcs := kahn4SysAt_coreStep hv h cid clk
    dsimp only at hcs ⊢
    by_cases hcan : R.coreCanAdvance cid p
    · have hnv : kahn4NextVec R p (.coreStep cid clk) = p.set cid (p.get cid + 1) := by
        unfold kahn4NextVec
        simp [hcan]
      rw [hnv]
      obtain ⟨hs', hsram, _⟩ := hcs.1 hcan
      exact ⟨hs', hsram, hnqAll, hcs.2.2.2⟩
    · have hnv : kahn4NextVec R p (.coreStep cid clk) = p := by
        unfold kahn4NextVec
        simp [hcan]
      rw [hnv]
      obtain ⟨heq, _⟩ := hcs.2.1 hcan
      refine ⟨heq.symm ▸ h, fun _ _ _ _ => by rw [heq], hnqAll, hcs.2.2.2⟩
  | quantumTick mask clkCounts =>
    have hve := (stepSystem_quantumTick_viewEq bio mask clkCounts (fun c _ => hnqAll c)).symm
    dsimp only [kahn4NextVec]
    refine ⟨hViewPres hve, fun c _ _ _ => by rw [hve.2.2.1], hnqAll, fun o => ?_⟩
    unfold kahn4ExpectedStepObs
    dsimp only
    rw [(h.2.2.2.1 o).2.2.1, memAccess_eq_at hv h o]
  | pinChange rawPins =>
    have hve := (stepSystem_pinChange_viewEq bio rawPins).symm
    dsimp only [kahn4NextVec]
    refine ⟨hViewPres hve, fun c _ _ _ => by rw [hve.2.2.1], hnqAll, fun o => ?_⟩
    unfold kahn4ExpectedStepObs
    dsimp only
    rw [(h.2.2.2.1 o).2.2.1, memAccess_eq_at hv h o]
  | dmaReqSet _ => cases hev
  | host _ => cases hev

/-- Step-vector uniqueness from `hv.keyUnique`: two step-vectors matching the same `BioSystem`
must be identical! -/
theorem kahn4SysAt_unique_vec {R : Kahn4Run} (hv : Kahn4RunValid R) {p₁ p₂ : Vec4 Nat}
    {bio : BioSystem} (h₁ : Kahn4SysAt R p₁ bio) (h₂ : Kahn4SysAt R p₂ bio) : p₁ = p₂ := by
  have hcore : ∀ c : CoreId, p₁.get c = p₂.get c := fun c => by
    refine Classical.byContradiction fun hne => ?_
    have hku := hv.keyUnique c
    unfold Kahn4Run.checkKeyUnique at hku
    have h1 := List.all_eq_true.mp hku (p₁.get c)
      (List.mem_range.mpr (Nat.lt_succ_of_le (h₁.2.2.1 c)))
    have h2 := List.all_eq_true.mp h1 (p₂.get c)
      (List.mem_range.mpr (Nat.lt_succ_of_le (h₂.2.2.1 c)))
    simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at h2
    have hm1 := h₁.2.2.2.1 c
    have hm2 := h₂.2.2.2.1 c
    have hpc : (R.stateAt c (p₁.get c)).pc = (R.stateAt c (p₂.get c)).pc := by
      have hbv := hm1.2.2.1.symm.trans hm2.2.2.1
      have hn := congrArg BitVec.toNat hbv
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm1.2.2.2.1,
        Nat.mod_eq_of_lt hm2.2.2.2.1] at hn
      exact hn
    have htr : (R.stateAt c (p₁.get c)).trapped = (R.stateAt c (p₂.get c)).trapped :=
      hm1.2.2.2.2.1.symm.trans hm2.2.2.2.2.1
    have hx1 : (match (R.stateAt c (p₁.get c)).x1, (R.stateAt c (p₂.get c)).x1 with
        | some x, some y => x == y | _, _ => true) = true := by
      cases ha : (R.stateAt c (p₁.get c)).x1 with
      | none => rfl
      | some x =>
        cases hb : (R.stateAt c (p₂.get c)).x1 with
        | none => rfl
        | some y =>
          have hEq : x = y := (hm1.2.2.2.2.2.2.1 .x1 (by decide) x ha).symm.trans
            (hm2.2.2.2.2.2.2.1 .x1 (by decide) y hb)
          simp [hEq]
    have hx10 : (match (R.stateAt c (p₁.get c)).x10, (R.stateAt c (p₂.get c)).x10 with
        | some x, some y => x == y | _, _ => true) = true := by
      cases ha : (R.stateAt c (p₁.get c)).x10 with
      | none => rfl
      | some x =>
        cases hb : (R.stateAt c (p₂.get c)).x10 with
        | none => rfl
        | some y =>
          have hEq : x = y := (hm1.2.2.2.2.2.2.1 .x10 (by decide) x ha).symm.trans
            (hm2.2.2.2.2.2.2.1 .x10 (by decide) y hb)
          simp [hEq]
    have hcompat : symKeyCompat (R.stateAt c (p₁.get c)) (R.stateAt c (p₂.get c)) = true := by
      unfold symKeyCompat
      simp only [hpc, htr, beq_self_eq_true, Bool.true_and]
      exact Bool.and_eq_true_iff.mpr ⟨hx1, hx10⟩
    rw [hcompat] at h2
    cases h2
  rcases p₁ with ⟨a0, a1, a2, a3⟩
  rcases p₂ with ⟨b0, b1, b2, b3⟩
  have e0 := hcore 0
  have e1 := hcore 1
  have e2 := hcore 2
  have e3 := hcore 3
  dsimp only [Vec4.get] at e0 e1 e2 e3
  subst e0
  subst e1
  subst e2
  subst e3
  rfl

/-- Noncomputable rank function for `CoreFair` liveness (never exposed in `EndToEnd` signatures). -/
noncomputable def kahn4Rank (R : Kahn4Run) (bio : BioSystem) : Nat :=
  if h : Kahn4SysInv R bio then R.vecRem (Classical.choose h) else 0

theorem kahn4Rank_eq {R : Kahn4Run} (hv : Kahn4RunValid R) {p : Vec4 Nat} {bio : BioSystem}
    (h : Kahn4SysAt R p bio) : kahn4Rank R bio = R.vecRem p := by
  have hex : Kahn4SysInv R bio := ⟨p, h⟩
  unfold kahn4Rank
  rw [dite_eq_left hex]
  rw [kahn4SysAt_unique_vec hv (Classical.choose_spec hex) h]

private theorem kahn4SysAt_rem_zero_done {R : Kahn4Run} {p : Vec4 Nat} {bio : BioSystem}
    (hp : Kahn4SysAt R p bio) (hz : R.vecRem p = 0) : Kahn4AllDone R bio := by
  have hEq : p = ⟨R.lens 0, R.lens 1, R.lens 2, R.lens 3⟩ := by
    rcases p with ⟨p0, p1, p2, p3⟩
    have h0 := hp.2.2.1 0
    have h1 := hp.2.2.1 1
    have h2 := hp.2.2.1 2
    have h3 := hp.2.2.1 3
    unfold Kahn4Run.vecRem at hz
    simp [Vec4.get] at h0 h1 h2 h3 hz
    have e0 : p0 = R.lens 0 := by omega
    have e1 : p1 = R.lens 1 := by omega
    have e2 : p2 = R.lens 2 := by omega
    have e3 : p3 = R.lens 3 := by omega
    subst e0
    subst e1
    subst e2
    subst e3
    rfl
  rw [hEq] at hp
  exact hp

/-! ## 2. Master 4-Core Theorems (`Safely`, `CoreFair`, Universal-Schedule CT, Waves) -/

/-- **Master Universal Safety & Secret-SRAM Framing Theorem (`kahn4_steps_preserve`):**
Every finite `BioSystemSteps` trace of `IsCryptoEnvBioEvent`s preserves `Kahn4SysInv`,
`NoQuantumAccess` on all 4 cores, and every SRAM word outside `[minWrW c .. maxWrW c)`. -/
theorem kahn4_steps_preserve {R : Kahn4Run} (hv : Kahn4RunValid R) {p₀ : Vec4 Nat}
    {bio₀ bio₁ : BioSystem} {evs : List BioEvent}
    (h₀ : Kahn4SysAt R p₀ bio₀) (hsteps : BioSystemSteps evs bio₀ bio₁)
    (hevs : ∀ ev ∈ evs, IsCryptoEnvBioEvent ev) :
    Kahn4SysInv R bio₁ ∧
    (∀ c : CoreId, NoQuantumAccess c (bio₁.cores.get c) bio₁.shared) ∧
    (∀ c w, (w < R.minWrW c ∨ R.maxWrW c ≤ w) → w < 1024 →
      (bio₁.shared.imems.get c).readWord (BitVec.ofNat 10 w) =
        (bio₀.shared.imems.get c).readWord (BitVec.ofNat 10 w)) := by
  induction hsteps generalizing p₀ with
  | nil s =>
    exact ⟨⟨p₀, h₀⟩, fun c => (kahn4SysAt_coreStep hv h₀ c 0#30).2.2.1, fun _ _ _ _ => rfl⟩
  | @cons ev rest s₀ s₁ s₂ hst _ ih =>
    have h1 := kahn4SysAt_cryptoEnvStep hv h₀ (hevs ev (List.mem_cons_self ..))
    dsimp only at h1
    rw [hst] at h1
    obtain ⟨hinv, hnq, hsram⟩ := ih h1.1 (fun e he => hevs e (List.mem_cons_of_mem _ he))
    exact ⟨hinv, hnq, fun c w hout hw => (hsram c w hout hw).trans (h1.2.1 c w hout hw)⟩

/-- **Master `Safely` Theorem (`kahn4_safely`):**
Partial correctness `Safely cryptoEnvStepTrans (Kahn4AllDone R)` from ANY `Kahn4SysAt R ⟨0,0,0,0⟩`.
-/
theorem kahn4_safely {R : Kahn4Run} (hv : Kahn4RunValid R) {bio₀ : BioSystem}
    (h₀ : Kahn4SysAt R ⟨0, 0, 0, 0⟩ bio₀) :
    Safely cryptoEnvStepTrans (Kahn4AllDone R) bio₀ :=
  ⟨Kahn4SysInv R, ⟨⟨0, 0, 0, 0⟩, h₀⟩, fun _ ⟨p, hp⟩ =>
    if hz : R.vecRem p = 0 then .inl (kahn4SysAt_rem_zero_done hp hz)
    else .inr ⟨Kahn4SysInv R, fun _ hEv =>
      ⟨kahn4NextVec R p _, (kahn4SysAt_cryptoEnvStep hv hp hEv).1⟩, fun _ => id⟩⟩

/-- **Master 4-Core `CoreFair` Liveness Theorem (`kahn4_fair_terminates`):**
Under ANY infinite `IsCryptoEnvBioEvent` interleaving satisfying `ActiveCoresFair evs 15#4`,
the 4-core system terminates in `Kahn4AllDone R` (`LeadsTo`). -/
theorem kahn4_fair_terminates {R : Kahn4Run} (hv : Kahn4RunValid R) {bio₀ : BioSystem}
    (h₀ : Kahn4SysAt R ⟨0, 0, 0, 0⟩ bio₀)
    (tr : Nat → BioSystem) (evs : Nat → BioEvent)
    (htr0 : tr 0 = bio₀) (hEv : ∀ i, IsCryptoEnvBioEvent (evs i))
    (hStep : ∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1)
    (hFair : ActiveCoresFair evs 15#4) :
    LeadsTo (fun _ => True) (fun i => Kahn4AllDone R (tr i)) := by
  have hremDrop : ∀ (p : Vec4 Nat) (c : CoreId), p.get c < R.lens c →
      R.vecRem (p.set c (p.get c + 1)) + 1 = R.vecRem p := by
    intro p c hlt
    rcases p with ⟨p0, p1, p2, p3⟩
    unfold Kahn4Run.vecRem
    rcases coreId_cases4 c with rfl | rfl | rfl | rfl
    · simp [Vec4.get, Vec4.set] at hlt ⊢
      omega
    · simp [Vec4.get, Vec4.set] at hlt ⊢
      omega
    · simp [Vec4.get, Vec4.set] at hlt ⊢
      omega
    · simp [Vec4.get, Vec4.set] at hlt ⊢
      omega
  refine fair_terminates_of_coreFair_done (Inv := Kahn4SysInv R) (rank := kahn4Rank R)
    (EvOk := IsCryptoEnvBioEvent) (activeMask := 15#4)
    (htr0.symm ▸ ⟨⟨0, 0, 0, 0⟩, h₀⟩) hEv hStep
    (fun s ev ⟨p, hp⟩ hev => ⟨kahn4NextVec R p ev, (kahn4SysAt_cryptoEnvStep hv hp hev).1⟩)
    (fun s ev ⟨p, hp⟩ hev => by
      have h1 : Kahn4SysAt R (kahn4NextVec R p ev) (stepSystem s ev).1 :=
        (kahn4SysAt_cryptoEnvStep hv hp hev).1
      rw [kahn4Rank_eq hv h1, kahn4Rank_eq hv hp]
      cases ev with
      | coreStep cid clk =>
        by_cases hcan : R.coreCanAdvance cid p
        · have hnv : kahn4NextVec R p (.coreStep cid clk) = p.set cid (p.get cid + 1) := by
            unfold kahn4NextVec
            simp [hcan]
          rw [hnv]
          have hd := hremDrop p cid hcan.1
          omega
        · have hnv : kahn4NextVec R p (.coreStep cid clk) = p := by
            unfold kahn4NextVec
            simp [hcan]
          rw [hnv]
          exact Nat.le_refl _
      | _ => exact Nat.le_refl _)
    (fun s ⟨p, hp⟩ hpos => by
      rw [kahn4Rank_eq hv hp] at hpos
      obtain ⟨c, hcan⟩ := hv.progress p hp.1 hpos
      refine ⟨c, by rcases coreId_cases4 c with rfl | rfl | rfl | rfl <;> decide, fun clk => ?_⟩
      have h1 : Kahn4SysAt R (p.set c (p.get c + 1)) (stepSystem s (.coreStep c clk)).1 :=
        ((kahn4SysAt_coreStep hv hp c clk).1 hcan).1
      rw [kahn4Rank_eq hv h1, kahn4Rank_eq hv hp]
      have hd := hremDrop p c hcan.1
      omega)
    (fun s ev c ⟨p, hp⟩ hev hen heqRank clk => by
      have h1 : Kahn4SysAt R (kahn4NextVec R p ev) (stepSystem s ev).1 :=
        (kahn4SysAt_cryptoEnvStep hv hp hev).1
      have hsameP : kahn4NextVec R p ev = p := by
        cases ev with
        | coreStep cid clk' =>
          by_cases hcan : R.coreCanAdvance cid p
          · have hnv : kahn4NextVec R p (.coreStep cid clk') = p.set cid (p.get cid + 1) := by
              unfold kahn4NextVec
              simp [hcan]
            rw [hnv] at h1
            rw [kahn4Rank_eq hv h1, kahn4Rank_eq hv hp] at heqRank
            have hd := hremDrop p cid hcan.1
            omega
          · unfold kahn4NextVec
            simp [hcan]
        | _ => rfl
      have hs1 : Kahn4SysAt R p (stepSystem s ev).1 := by
        rwa [hsameP] at h1
      have hcanC : R.coreCanAdvance c p := by
        refine Classical.byContradiction fun hnc => ?_
        have hst : (stepSystem s (.coreStep c 0#30)).1 = s :=
          ((kahn4SysAt_coreStep hv hp c 0#30).2.1 hnc).1
        have hlt := hen 0#30
        rw [hst] at hlt
        omega
      have hstepC : Kahn4SysAt R (p.set c (p.get c + 1))
          (stepSystem (stepSystem s ev).1 (.coreStep c clk)).1 :=
        ((kahn4SysAt_coreStep hv hs1 c clk).1 hcanC).1
      rw [kahn4Rank_eq hv hstepC, kahn4Rank_eq hv hs1]
      have hd := hremDrop p c hcanC.1
      omega)
    hFair
    (fun s ⟨p, hp⟩ hzero => by
      rw [kahn4Rank_eq hv hp] at hzero
      exact kahn4SysAt_rem_zero_done hp hzero)

/-- **Master Universal-Schedule `(pc, memAccess, status)` Constant-Time Theorem
(`kahn4_universal_schedule_ct`):**
For ANY two initial 4-core states `bio₁, bio₂` satisfying `Kahn4SysAt R p` (with arbitrary
distinct secret SRAM words `[maxWrW c .. 1024)`) and ANY two schedules `evs₁, evs₂` with
`ScheduleEventsEquiv evs₁ evs₂` (arbitrary interleavings, arbitrary independent hardware clocks!)
and `∀ ev ∈ evs₁, IsCryptoEnvBioEvent ev`:
`∀ cid : CoreId, bioSysObsTrace cid bio₁ evs₁ = bioSysObsTrace cid bio₂ evs₂`! -/
theorem kahn4_universal_schedule_ct {R : Kahn4Run} (hv : Kahn4RunValid R)
    {p : Vec4 Nat} {bio₁ bio₂ : BioSystem} {evs₁ evs₂ : List BioEvent}
    (h₁ : Kahn4SysAt R p bio₁) (h₂ : Kahn4SysAt R p bio₂)
    (heq : ScheduleEventsEquiv evs₁ evs₂)
    (hEv₁ : ∀ ev ∈ evs₁, IsCryptoEnvBioEvent ev) :
    ∀ cid : CoreId, bioSysObsTrace cid bio₁ evs₁ = bioSysObsTrace cid bio₂ evs₂ := by
  induction evs₁ generalizing evs₂ p bio₁ bio₂ with
  | nil =>
    cases evs₂ with
    | nil =>
      intro _
      rfl
    | cons _ _ => exact False.elim heq
  | cons e₁ r₁ ih =>
    cases evs₂ with
    | nil => exact False.elim heq
    | cons e₂ r₂ =>
      obtain ⟨hE, hR⟩ := heq
      have hEv1 : IsCryptoEnvBioEvent e₁ := hEv₁ e₁ (List.mem_cons_self ..)
      have hEv2 : IsCryptoEnvBioEvent e₂ := by
        cases e₁ <;> cases e₂ <;> first | exact False.elim hE | exact hEv1 | trivial
      have hs1 := kahn4SysAt_cryptoEnvStep hv h₁ hEv1
      have hs2 := kahn4SysAt_cryptoEnvStep hv h₂ hEv2
      dsimp only at hs1 hs2
      have hnvEq : kahn4NextVec R p e₁ = kahn4NextVec R p e₂ := by
        cases e₁ with
        | coreStep c₁ _ =>
          cases e₂ with
          | coreStep c₂ _ =>
            dsimp only [BioEventSchedEquiv] at hE
            subst hE
            rfl
          | _ => exact False.elim hE
        | _ => cases e₂ <;> first | exact False.elim hE | rfl
      have hobsEq : ∀ o : CoreId, kahn4ExpectedStepObs R p o e₁ = kahn4ExpectedStepObs R p o e₂ :=
        fun o => by
          cases e₁ with
          | coreStep c₁ _ =>
            cases e₂ with
            | coreStep c₂ _ =>
              dsimp only [BioEventSchedEquiv] at hE
              subst hE
              rfl
            | _ => exact False.elim hE
          | _ => cases e₂ <;> first | exact False.elim hE | rfl
      have h2' : Kahn4SysAt R (kahn4NextVec R p e₁) (stepSystem bio₂ e₂).1 := by
        rw [hnvEq]
        exact hs2.1
      have hrec := ih hs1.1 h2' hR (fun e he => hEv₁ e (List.mem_cons_of_mem _ he))
      intro cid
      unfold bioSysObsTrace
      dsimp only
      have ho1 := hs1.2.2.2 cid
      have ho2 := hs2.2.2.2 cid
      rw [hrec cid]
      congr 1
      cases e₁ <;> cases e₂ <;> first
        | exact False.elim hE
        | exact (ho1.trans (hobsEq cid)).trans ho2.symm

/-- Constructive multi-core wave execution helper: runs `m` steps of core `cid` when every step
is enabled, producing `BioSystemSteps` directly! -/
theorem kahn4_run_wave {R : Kahn4Run} (hv : Kahn4RunValid R) (cid : CoreId) (clk : BitVec 30) :
    ∀ (m : Nat) {p : Vec4 Nat} {bio : BioSystem},
      Kahn4SysAt R p bio →
      (∀ j, j < m → R.coreCanAdvance cid (p.set cid (p.get cid + j))) →
      BioSystemSteps (List.replicate m (BioEvent.coreStep cid clk)) bio
        (runTrace bio (List.replicate m (BioEvent.coreStep cid clk))) ∧
      Kahn4SysAt R (p.set cid (p.get cid + m))
        (runTrace bio (List.replicate m (BioEvent.coreStep cid clk))) := by
  intro m
  induction m with
  | zero =>
    intro p bio h _
    have hset : p.set cid (p.get cid + 0) = p := by
      rcases p with ⟨a, b, c, d⟩
      rcases coreId_cases4 cid with rfl | rfl | rfl | rfl <;> rfl
    rw [hset]
    exact ⟨BioSystemSteps.nil bio, h⟩
  | succ k ih =>
    intro p bio h hcanAll
    have hcan0 : R.coreCanAdvance cid p := by
      have h0 := hcanAll 0 (Nat.zero_lt_succ k)
      have hset : p.set cid (p.get cid + 0) = p := by
        rcases p with ⟨a, b, c, d⟩
        rcases coreId_cases4 cid with rfl | rfl | rfl | rfl <;> rfl
      rwa [hset] at h0
    have hs1 := (kahn4SysAt_coreStep hv h cid clk).1 hcan0
    dsimp only at hs1
    have hcanRest : ∀ j, j < k →
        R.coreCanAdvance cid ((p.set cid (p.get cid + 1)).set cid
          ((p.set cid (p.get cid + 1)).get cid + j)) := by
      intro j hj
      have hset2 : (p.set cid (p.get cid + 1)).set cid ((p.set cid (p.get cid + 1)).get cid + j) =
          p.set cid (p.get cid + (j + 1)) := by
        rw [Vec4.get_set_same, show p.get cid + 1 + j = p.get cid + (j + 1) by omega]
        rcases p with ⟨a, b, c, d⟩
        rcases coreId_cases4 cid with rfl | rfl | rfl | rfl <;> rfl
      rw [hset2]
      exact hcanAll (j + 1) (by omega)
    obtain ⟨hsteps, hfin⟩ := ih hs1.1 hcanRest
    have hsetEnd : (p.set cid (p.get cid + 1)).set cid ((p.set cid (p.get cid + 1)).get cid + k) =
        p.set cid (p.get cid + (k + 1)) := by
      rw [Vec4.get_set_same, show p.get cid + 1 + k = p.get cid + (k + 1) by omega]
      rcases p with ⟨a, b, c, d⟩
      rcases coreId_cases4 cid with rfl | rfl | rfl | rfl <;> rfl
    rw [hsetEnd] at hfin
    exact ⟨BioSystemSteps.cons rfl hsteps, hfin⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio
