/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio.KahnBase

/-!
# Generic 4-Core Kahn `Safely`, `CoreFair` Liveness, Universal-Schedule CT & Waves
(`BioCrypto.Pqc.MlDsa4Bio.KahnEngine`)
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

/-- Unified single-step theorem for ANY `IsCryptoEnvBioEvent`. -/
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
     hve.2.2.2.2.1.symm ▸ h.2.2.2.2.2.1, hve.2.2.2.2.2.1.symm ▸ h.2.2.2.2.2.2⟩
  cases ev with
  | coreStep cid clk =>
    have hcs := kahn4SysAt_coreStep hv h cid clk
    dsimp only at hcs ⊢
    by_cases hcan : R.coreCanAdvance cid p
    · rw [show kahn4NextVec R p (.coreStep cid clk) = p.set cid (p.get cid + 1) by
        simp [kahn4NextVec, hcan]]
      obtain ⟨hs', hsram, _⟩ := hcs.1 hcan
      exact ⟨hs', hsram, hnqAll, hcs.2.2.2⟩
    · rw [show kahn4NextVec R p (.coreStep cid clk) = p by simp [kahn4NextVec, hcan]]
      obtain ⟨heq, _⟩ := hcs.2.1 hcan
      exact ⟨heq.symm ▸ h, fun _ _ _ _ => by rw [heq], hnqAll, hcs.2.2.2⟩
  | quantumTick mask clkCounts =>
    have hve := (stepSystem_quantumTick_viewEq bio mask clkCounts (fun c _ => hnqAll c)).symm
    dsimp only [kahn4NextVec]
    refine ⟨hViewPres hve, fun _ _ _ _ => by rw [hve.2.2.1], hnqAll, fun o => by
      unfold kahn4ExpectedStepObs
      dsimp only
      rw [(h.2.2.2.1 o).2.2.1, memAccess_eq_at hv h o]⟩
  | pinChange rawPins =>
    have hve := (stepSystem_pinChange_viewEq bio rawPins).symm
    exact ⟨hViewPres hve, fun _ _ _ _ => rfl, hnqAll, fun o => by
      unfold kahn4ExpectedStepObs
      dsimp only
      rw [(h.2.2.2.1 o).2.2.1, memAccess_eq_at hv h o]⟩
  | dmaReqSet _ | host _ => cases hev

/-- Step-vector uniqueness from `hv.keyUnique`: two step-vectors matching the same `BioSystem`
must be identical! -/
theorem kahn4SysAt_unique_vec {R : Kahn4Run} (hv : Kahn4RunValid R) {p₁ p₂ : Vec4 Nat}
    {bio : BioSystem} (h₁ : Kahn4SysAt R p₁ bio) (h₂ : Kahn4SysAt R p₂ bio) : p₁ = p₂ := by
  have hcore : ∀ c : CoreId, p₁.get c = p₂.get c := fun c =>
    Classical.byContradiction fun hne => by
      have h2 := List.all_eq_true.mp (List.all_eq_true.mp (hv.keyUnique c) (p₁.get c)
        (List.mem_range.mpr (Nat.lt_succ_of_le (h₁.2.2.1 c)))) (p₂.get c)
        (List.mem_range.mpr (Nat.lt_succ_of_le (h₂.2.2.1 c)))
      simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at h2
      have hm1 := h₁.2.2.2.1 c
      have hm2 := h₂.2.2.2.1 c
      have hpc : (R.stateAt c (p₁.get c)).pc = (R.stateAt c (p₂.get c)).pc := by
        have hn := congrArg BitVec.toNat (hm1.2.2.1.symm.trans hm2.2.2.1)
        simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm1.2.2.2.1,
          Nat.mod_eq_of_lt hm2.2.2.2.1] using hn
      have hreg : ∀ (r : RISCV.Reg), r.toNat < 16 →
          (match (R.stateAt c (p₁.get c)).getReg r, (R.stateAt c (p₂.get c)).getReg r with
            | some x, some y => x == y | _, _ => true) = true := fun r hr => by
        cases ha : (R.stateAt c (p₁.get c)).getReg r with
        | none => rfl
        | some x => cases hb : (R.stateAt c (p₂.get c)).getReg r with
          | none => rfl
          | some y =>
            simp [(hm1.2.2.2.2.2.2.1 r hr x ha).symm.trans (hm2.2.2.2.2.2.2.1 r hr y hb)]
      have hcompat : symKeyCompat (R.stateAt c (p₁.get c)) (R.stateAt c (p₂.get c)) = true := by
        unfold symKeyCompat
        simp only [hpc, hm1.2.2.2.2.1.symm.trans hm2.2.2.2.2.1, beq_self_eq_true, Bool.true_and]
        exact Bool.and_eq_true_iff.mpr ⟨hreg .x1 (by decide), hreg .x10 (by decide)⟩
      rw [hcompat] at h2
      cases h2
  rcases p₁ with ⟨_, _, _, _⟩
  rcases p₂ with ⟨_, _, _, _⟩
  exact congr (congr (congr (congrArg Vec4.mk (hcore 0)) (hcore 1)) (hcore 2)) (hcore 3)

/-- Noncomputable rank function for `CoreFair` liveness (never exposed in `EndToEnd` signatures). -/
noncomputable def kahn4Rank (R : Kahn4Run) (bio : BioSystem) : Nat :=
  if h : Kahn4SysInv R bio then R.vecRem (Classical.choose h) else 0

theorem kahn4Rank_eq {R : Kahn4Run} (hv : Kahn4RunValid R) {p : Vec4 Nat} {bio : BioSystem}
    (h : Kahn4SysAt R p bio) : kahn4Rank R bio = R.vecRem p := by
  have hex : Kahn4SysInv R bio := ⟨p, h⟩
  unfold kahn4Rank
  rw [dite_eq_left hex, kahn4SysAt_unique_vec hv (Classical.choose_spec hex) h]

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
    exact congr (congr (congr (congrArg Vec4.mk (by omega)) (by omega)) (by omega)) (by omega)
  rwa [hEq] at hp

/-! ## 2. Master 4-Core Theorems (`Safely`, `CoreFair`, Universal-Schedule CT, Waves) -/

/-- **Master Universal Safety & Secret-SRAM Framing Theorem (`kahn4_steps_preserve`).** -/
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

/-- **Master `Safely` Theorem (`kahn4_safely`).** -/
theorem kahn4_safely {R : Kahn4Run} (hv : Kahn4RunValid R) {bio₀ : BioSystem}
    (h₀ : Kahn4SysAt R ⟨0, 0, 0, 0⟩ bio₀) :
    Safely cryptoEnvStepTrans (Kahn4AllDone R) bio₀ :=
  ⟨Kahn4SysInv R, ⟨⟨0, 0, 0, 0⟩, h₀⟩, fun _ ⟨p, hp⟩ =>
    if hz : R.vecRem p = 0 then .inl (kahn4SysAt_rem_zero_done hp hz)
    else .inr ⟨Kahn4SysInv R, fun _ hEv =>
      ⟨kahn4NextVec R p _, (kahn4SysAt_cryptoEnvStep hv hp hEv).1⟩, fun _ => id⟩⟩

/-- **Master 4-Core `CoreFair` Liveness Theorem (`kahn4_fair_terminates`).** -/
theorem kahn4_fair_terminates {R : Kahn4Run} (hv : Kahn4RunValid R) {bio₀ : BioSystem}
    (h₀ : Kahn4SysAt R ⟨0, 0, 0, 0⟩ bio₀)
    (tr : Nat → BioSystem) (evs : Nat → BioEvent)
    (htr0 : tr 0 = bio₀) (hEv : ∀ i, IsCryptoEnvBioEvent (evs i))
    (hStep : ∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1)
    (hFair : ActiveCoresFair evs 15#4) :
    LeadsTo (fun _ => True) (fun i => Kahn4AllDone R (tr i)) := by
  have hremDrop : ∀ (p : Vec4 Nat) (c : CoreId), p.get c < R.lens c →
      R.vecRem (p.set c (p.get c + 1)) + 1 = R.vecRem p := fun p c hlt => by
    rcases p with ⟨p0, p1, p2, p3⟩
    unfold Kahn4Run.vecRem
    rcases coreId_cases4 c with rfl | rfl | rfl | rfl <;>
      (simp [Vec4.get, Vec4.set] at hlt ⊢
       omega)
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
        · simp only [kahn4NextVec, hcan, ↓reduceIte]
          have := hremDrop p cid hcan.1
          omega
        · simp only [kahn4NextVec, hcan, ↓reduceIte]
          exact Nat.le_refl _
      | _ => exact Nat.le_refl _)
    (fun s ⟨p, hp⟩ hpos => by
      rw [kahn4Rank_eq hv hp] at hpos
      obtain ⟨c, hcan⟩ := hv.progress p hp.1 hpos
      refine ⟨c, by rcases coreId_cases4 c with rfl | rfl | rfl | rfl <;> decide, fun clk => ?_⟩
      have h1 : Kahn4SysAt R (p.set c (p.get c + 1)) (stepSystem s (.coreStep c clk)).1 :=
        ((kahn4SysAt_coreStep hv hp c clk).1 hcan).1
      rw [kahn4Rank_eq hv h1, kahn4Rank_eq hv hp]
      have := hremDrop p c hcan.1
      omega)
    (fun s ev c ⟨p, hp⟩ hev hen heqRank clk => by
      have h1 : Kahn4SysAt R (kahn4NextVec R p ev) (stepSystem s ev).1 :=
        (kahn4SysAt_cryptoEnvStep hv hp hev).1
      have hsameP : kahn4NextVec R p ev = p := by
        cases ev with
        | coreStep cid clk' =>
          by_cases hcan : R.coreCanAdvance cid p
          · simp only [kahn4NextVec, hcan, ↓reduceIte] at h1
            rw [kahn4Rank_eq hv h1, kahn4Rank_eq hv hp] at heqRank
            have := hremDrop p cid hcan.1
            omega
          · simp only [kahn4NextVec, hcan, ↓reduceIte]
        | _ => rfl
      have hs1 : Kahn4SysAt R p (stepSystem s ev).1 := hsameP ▸ h1
      have hcanC : R.coreCanAdvance c p := Classical.byContradiction fun hnc => by
        have hst : (stepSystem s (.coreStep c 0#30)).1 = s :=
          ((kahn4SysAt_coreStep hv hp c 0#30).2.1 hnc).1
        have hlt := hen 0#30
        rw [hst] at hlt
        omega
      have hstepC : Kahn4SysAt R (p.set c (p.get c + 1))
          (stepSystem (stepSystem s ev).1 (.coreStep c clk)).1 :=
        ((kahn4SysAt_coreStep hv hs1 c clk).1 hcanC).1
      rw [kahn4Rank_eq hv hstepC, kahn4Rank_eq hv hs1]
      have := hremDrop p c hcanC.1
      omega)
    hFair
    (fun s ⟨p, hp⟩ hzero =>
      by
        rw [kahn4Rank_eq hv hp] at hzero
        exact kahn4SysAt_rem_zero_done hp hzero)

/-- **Master Universal-Schedule `(pc, memAccess, status)` Constant-Time Theorem.** -/
theorem kahn4_universal_schedule_ct {R : Kahn4Run} (hv : Kahn4RunValid R)
    {p : Vec4 Nat} {bio₁ bio₂ : BioSystem} {evs₁ evs₂ : List BioEvent}
    (h₁ : Kahn4SysAt R p bio₁) (h₂ : Kahn4SysAt R p bio₂)
    (heq : ScheduleEventsEquiv evs₁ evs₂)
    (hEv₁ : ∀ ev ∈ evs₁, IsCryptoEnvBioEvent ev) :
    ∀ cid : CoreId, bioSysObsTrace cid bio₁ evs₁ = bioSysObsTrace cid bio₂ evs₂ := by
  induction evs₁ generalizing evs₂ p bio₁ bio₂ with
  | nil => cases evs₂ with | nil => exact fun _ => rfl | cons _ _ => exact False.elim heq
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
      have hEqs : kahn4NextVec R p e₁ = kahn4NextVec R p e₂ ∧
          ∀ o : CoreId, kahn4ExpectedStepObs R p o e₁ = kahn4ExpectedStepObs R p o e₂ := by
        cases e₁ <;> cases e₂ <;> first
          | exact False.elim hE
          | (dsimp only [BioEventSchedEquiv] at hE
             subst hE
             exact ⟨rfl, fun _ => rfl⟩)
          | exact ⟨rfl, fun _ => rfl⟩
      have hrec := ih hs1.1 (hEqs.1 ▸ hs2.1) hR (fun e he => hEv₁ e (List.mem_cons_of_mem _ he))
      intro cid
      unfold bioSysObsTrace
      dsimp only
      rw [hrec cid]
      congr 1
      cases e₁ <;> cases e₂ <;> first
        | exact False.elim hE
        | exact ((hs1.2.2.2 cid).trans (hEqs.2 cid)).trans (hs2.2.2.2 cid).symm

/-- Constructive multi-core wave execution helper. -/
theorem kahn4_run_wave {R : Kahn4Run} (hv : Kahn4RunValid R) (cid : CoreId) (clk : BitVec 30) :
    ∀ (m : Nat) {p : Vec4 Nat} {bio : BioSystem},
      Kahn4SysAt R p bio →
      (∀ j, j < m → R.coreCanAdvance cid (p.set cid (p.get cid + j))) →
      BioSystemSteps (List.replicate m (BioEvent.coreStep cid clk)) bio
        (runTrace bio (List.replicate m (BioEvent.coreStep cid clk))) ∧
      Kahn4SysAt R (p.set cid (p.get cid + m))
        (runTrace bio (List.replicate m (BioEvent.coreStep cid clk))) := by
  have hset0 : ∀ (p : Vec4 Nat), p.set cid (p.get cid + 0) = p := fun p => by
    rcases p with ⟨_, _, _, _⟩
    rcases coreId_cases4 cid with rfl | rfl | rfl | rfl <;> rfl
  have hset2 : ∀ (p : Vec4 Nat) (k : Nat),
      (p.set cid (p.get cid + 1)).set cid ((p.set cid (p.get cid + 1)).get cid + k) =
        p.set cid (p.get cid + (k + 1)) := fun p k => by
    rw [Vec4.get_set_same, show p.get cid + 1 + k = p.get cid + (k + 1) by omega]
    rcases p with ⟨_, _, _, _⟩
    rcases coreId_cases4 cid with rfl | rfl | rfl | rfl <;> rfl
  intro m
  induction m with
  | zero =>
    intro p bio h _
    rw [hset0]
    exact ⟨BioSystemSteps.nil bio, h⟩
  | succ k ih =>
    intro p bio h hcanAll
    have hs1 := (kahn4SysAt_coreStep hv h cid clk).1 (hset0 p ▸ hcanAll 0 (Nat.zero_lt_succ k))
    dsimp only at hs1
    obtain ⟨hsteps, hfin⟩ := ih hs1.1 (fun j hj => by
        rw [hset2]
        exact hcanAll (j + 1) (by omega))
    rw [hset2] at hfin
    exact ⟨BioSystemSteps.cons rfl hsteps, hfin⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio
