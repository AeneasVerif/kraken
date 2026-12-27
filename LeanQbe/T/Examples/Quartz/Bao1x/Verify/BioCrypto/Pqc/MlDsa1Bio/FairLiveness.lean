/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa1Bio.BioOnlyPolyP1Lift

/-!
# `CoreIoExec` → `BioSystemSteps` & Single-Core `CoreFair` Liveness

Lifts sequential `CoreIoExec` executions to `BioSystemSteps` and proves single-core `CoreFair`
termination under arbitrary `IsCryptoEnvBioEvent` interleaving via countdown-rank induction.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa1Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective

@[expose] public section

/-! ## 2. `CoreIoExec` → `BioSystemSteps` & Single-Core `CoreFair` Liveness -/

/-- Lift any `CoreIoExec` on an enabled core `cid` directly to `BioSystemSteps`. -/
theorem coreIoExec_to_bioSystemSteps {cid : CoreId} {c₀ c₁ : BioCoreState}
    {sh₀ sh₁ : BioSharedState} {clks : List (BitVec 30)} {ops : List BioIoOp}
    {pcs : List (BitVec 32)} {sys₀ : BioSystem}
    (hExec : CoreIoExec cid c₀ sh₀ clks c₁ sh₁ ops pcs)
    (hEn : sys₀.coreEnabled.get cid = true)
    (hCore : sys₀.cores.get cid = c₀)
    (hSh : sys₀.shared = sh₀) :
    BioSystemSteps (clks.map fun clk => BioEvent.coreStep cid clk) sys₀
      { sys₀ with cores := sys₀.cores.set cid c₁, shared := sh₁ } := by
  have hrun := hExec.run_eq
  clear hExec
  induction clks generalizing sys₀ c₀ sh₀ with
  | nil =>
    simp only [nonQuantumEnvs, List.map_nil, bioCoreSteps, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, rfl⟩
    have hEq : { sys₀ with cores := sys₀.cores.set cid (sys₀.cores.get cid), shared :=
      sys₀.shared } =
        sys₀ := by
      cases sys₀ with
      | mk cs en qe sh =>
        dsimp only
        congr 1
        cases cs; rcases fin4_cases_mldsa cid with rfl | rfl | rfl | rfl <;> rfl
    rw [← hCore, ← hSh, hEq]
    exact BioSystemSteps.nil _
  | cons clk rest ih =>
    simp only [nonQuantumEnvs, List.map_cons, bioCoreSteps] at hrun
    rcases hst : stepCore cid c₀ sh₀ { quantum := false, clkCount := clk } with ⟨c', sh', st⟩
    rw [hst] at hrun
    have hstep1 : (stepSystem sys₀ (.coreStep cid clk)).1 =
        { sys₀ with cores := sys₀.cores.set cid c', shared := sh' } := by
      unfold stepSystem
      simp only [hEn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hCore, hSh, hst]
    have hrest := ih (sys₀ := { sys₀ with cores := sys₀.cores.set cid c', shared := sh' })
      hEn (Vec4.get_set_same sys₀.cores cid c') rfl hrun
    have hset2 : (sys₀.cores.set cid c').set cid c₁ = sys₀.cores.set cid c₁ := by
      cases sys₀.cores; rcases fin4_cases_mldsa cid with rfl | rfl | rfl | rfl <;> rfl
    rw [hset2] at hrest
    exact BioSystemSteps.cons hstep1 hrest

/-- Exact count of `.coreStep cid _` events scheduled strictly before time `i`. -/
def coreStepsTaken (cid : CoreId) (evs : Nat → BioEvent) : Nat → Nat
  | 0 => 0
  | i + 1 =>
    coreStepsTaken cid evs i +
      match evs i with
      | .coreStep c' _ => if c' = cid then 1 else 0
      | _ => 0

/-- Chronological list of clock samples observed by core `cid` strictly before time `i`. -/
def coreClksPrefix (cid : CoreId) (evs : Nat → BioEvent) : Nat → List (BitVec 30)
  | 0 => []
  | i + 1 =>
    coreClksPrefix cid evs i ++
      match evs i with
      | .coreStep c' clk => if c' = cid then [clk] else []
      | _ => []

theorem coreClksPrefix_length (cid : CoreId) (evs : Nat → BioEvent) (i : Nat) :
    (coreClksPrefix cid evs i).length = coreStepsTaken cid evs i := by
  induction i with
  | zero => rfl
  | succ k ih =>
    simp only [coreClksPrefix, coreStepsTaken, List.length_append, ih]
    cases evs k with
    | coreStep c' clk => by_cases h : c' = cid <;> simp [h]
    | _ => simp

theorem coreStepsTaken_mono (cid : CoreId) (evs : Nat → BioEvent) {i j : Nat} (hij : i ≤ j) :
    coreStepsTaken cid evs i ≤ coreStepsTaken cid evs j := by
  induction hij with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    dsimp only [coreStepsTaken]
    omega

theorem stepCore_trapped_idempotent_obs (cid : CoreId) (c : BioCoreState)
    (sh : BioSharedState) (e : BioCoreEnv) (ht : c.trapped = true) :
    stepCore cid c sh e = (c, sh, .blocked .trapped) := by
  unfold stepCore
  simp [ht]

/-- **Generic Single-Core `CoreFair` Liveness Theorem (Zero Kraken TCB in Signature):**
For ANY single enabled core `cid` whose `n`-step `CoreIoExec` ends in `c₁.trapped = true ∧ Post`,
per-core scheduler fairness `CoreFair evs cid` implies that under ARBITRARY `IsCryptoEnvBioEvent`
interleaving, the trace reaches `trapped = true ∧ Post`. -/
theorem coreIoExec_singleCore_fair_terminates {cid : CoreId} {n : Nat}
    {Post : BioCoreState → BioSharedState → Prop}
    {sys₀ : BioSystem} {tr : Nat → BioSystem} {evs : Nat → BioEvent}
    (hEn : sys₀.coreEnabled.get cid = true)
    (hDis : ∀ c' : CoreId, c' ≠ cid → sys₀.coreEnabled.get c' = false)
    (hPostGpio : ∀ c sh g, Post c sh → Post c { sh with gpio := g })
    (hExec : ∀ clks : List (BitVec 30), clks.length = n →
      ∃ c₁ sh₁ ops pcs,
        CoreIoExec cid (sys₀.cores.get cid) sys₀.shared clks c₁ sh₁ ops pcs ∧
        c₁.trapped = true ∧ Post c₁ sh₁)
    (h0 : tr 0 = sys₀)
    (hEv : ∀ i, IsCryptoEnvBioEvent (evs i))
    (hStep : ∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1)
    (hFair : CoreFair evs cid) :
    ∀ m, ∃ j ≥ m,
      ((tr j).cores.get cid).trapped = true ∧ Post ((tr j).cores.get cid) (tr j).shared := by
  have hRunGen : ∀ (ks : List (BitVec 30)) (s : BioSystem), s.coreEnabled.get cid = true →
      let r := runTrace s (ks.map fun clk => BioEvent.coreStep cid clk)
      let p := bioCoreSteps cid (s.cores.get cid) s.shared (nonQuantumEnvs ks)
      r.cores.get cid = p.1 ∧ r.shared = p.2 ∧ r.coreEnabled = s.coreEnabled := by
    intro ks
    induction ks with
    | nil =>
      intro s _
      exact ⟨rfl, rfl, rfl⟩
    | cons clk rest ih =>
      intro s hs
      let r := stepCore cid (s.cores.get cid) s.shared { quantum := false, clkCount := clk }
      have hstep : (stepSystem s (.coreStep cid clk)).1 =
          { s with cores := s.cores.set cid r.1, shared := r.2.1 } := by
        unfold stepSystem
        simp [hs, r]
      have hrt : runTrace s (List.map (fun clk => BioEvent.coreStep cid clk) (clk :: rest)) =
          runTrace { s with cores := s.cores.set cid r.1, shared := r.2.1 }
            (List.map (fun clk => BioEvent.coreStep cid clk) rest) := by
        simp only [List.map_cons, runTrace, List.foldl_cons, hstep]
      have hbc : bioCoreSteps cid (s.cores.get cid) s.shared (nonQuantumEnvs (clk :: rest)) =
          bioCoreSteps cid r.1 r.2.1 (nonQuantumEnvs rest) := rfl
      have hr := ih { s with cores := s.cores.set cid r.1, shared := r.2.1 } hs
      rw [hrt, hbc]
      simpa [Vec4.get_set_same] using hr
  have hBioSteps : ∀ clks : List (BitVec 30),
      let r := runTrace sys₀ (clks.map fun clk => BioEvent.coreStep cid clk)
      let p := bioCoreSteps cid (sys₀.cores.get cid) sys₀.shared (nonQuantumEnvs clks)
      r.cores.get cid = p.1 ∧ r.shared = p.2 ∧ r.coreEnabled = sys₀.coreEnabled ∧
      (clks.length < n → NoQuantumAccess cid p.1 p.2 ∧ BioCoreGpioIrrel cid p.1 p.2) ∧
      (n ≤ clks.length → p.1.trapped = true ∧ Post p.1 p.2) := by
    intro clks
    have hTrappedTail : ∀ (pre suf : List (BitVec 30)) (c : BioCoreState) (sh : BioSharedState),
        bioCoreSteps cid (sys₀.cores.get cid) sys₀.shared (nonQuantumEnvs pre) = (c, sh) →
        c.trapped = true →
        bioCoreSteps cid (sys₀.cores.get cid) sys₀.shared (nonQuantumEnvs (pre ++ suf)) =
          (c, sh) := by
      intro pre suf c sh hpre ht
      rw [show nonQuantumEnvs (pre ++ suf) = nonQuantumEnvs pre ++ nonQuantumEnvs suf by
        simp [nonQuantumEnvs], bioCoreSteps_append, hpre]
      induction suf with
      | nil => rfl
      | cons clk rest ih =>
        simp only [nonQuantumEnvs, List.map_cons, bioCoreSteps,
          stepCore_trapped_idempotent_obs cid c sh _ ht]
        exact ih
    have hR := hRunGen clks sys₀ hEn
    refine ⟨hR.1, hR.2.1, hR.2.2, fun hlt => ?_, fun hge => ?_⟩
    · let full := clks ++ List.replicate (n - clks.length) 0#30
      obtain ⟨_, _, _, _, hIo, _, _⟩ := hExec full (by simp [full]; omega)
      have htk : full.take clks.length = clks := by simp [full]
      have hps := hIo.prefix_safe clks.length (by simp [full]; omega)
      rw [htk] at hps
      exact hps.2
    · have hsplit : clks = clks.take n ++ clks.drop n := (List.take_append_drop n clks).symm
      obtain ⟨c₁, sh₁, _, _, hIo, ht₁, hp₁⟩ := hExec (clks.take n) (by simp [hge])
      have hEq := hTrappedTail (clks.take n) (clks.drop n) c₁ sh₁ hIo.run_eq ht₁
      rw [← hsplit] at hEq
      rw [hEq]
      exact ⟨ht₁, hp₁⟩
  have hView : ∀ i, BioCryptoViewEq (tr i)
      (runTrace sys₀ ((coreClksPrefix cid evs i).map fun clk => BioEvent.coreStep cid clk)) := by
    intro i
    induction i with
    | zero =>
      rw [h0]
      exact BioCryptoViewEq.refl _
    | succ k ih =>
      rw [hStep k]
      dsimp only [coreClksPrefix]
      have hP := hBioSteps (coreClksPrefix cid evs k)
      cases hEk : evs k with
      | coreStep c' clk =>
        dsimp only
        by_cases hc : c' = cid
        · rw [hc]
          simp only [↓reduceIte, List.map_append, List.map_singleton, runTrace,
            List.foldl_append, List.foldl_cons, List.foldl_nil]
          refine stepSystem_coreStep_viewEq_of_gpioIrrel cid clk ih fun _ => ?_
          rw [ih.1, ih.symm.shared_eq_with_gpio]
          by_cases hlt : (coreClksPrefix cid evs k).length < n
          · intro e g
            have hir := (hP.2.2.2.1 hlt).2
            rw [hP.1, hP.2.1]
            have h1 := hir e g
            have h2 := hir e (tr k).shared.gpio
            dsimp only at h1 h2 ⊢
            rw [h1, h2]
          · intro e g
            have ht := (hP.2.2.2.2 (by omega)).1
            rw [hP.1]
            rw [stepCore_trapped_idempotent_obs cid _ _ e ht,
              stepCore_trapped_idempotent_obs cid _ _ e ht]
        · simp only [hc, ↓reduceIte, List.append_nil]
          have hdis' : (tr k).coreEnabled.get c' = false := by
            rw [ih.2.1, hP.2.2.1]
            exact hDis c' hc
          simpa [stepSystem, hdis'] using ih
      | quantumTick mask clkCounts =>
        simp only [List.append_nil]
        refine (stepSystem_quantumTick_viewEq (tr k) mask clkCounts fun c' hen => ?_).symm.trans ih
        have hc' : c' = cid := by
          by_cases h : c' = cid
          · exact h
          · have hdis' : (tr k).coreEnabled.get c' = false := by
              rw [ih.2.1, hP.2.2.1]
              exact hDis c' h
            rw [hdis'] at hen
            cases hen
        rw [hc', ih.1, ih.symm.shared_eq_with_gpio, noQuantumAccess_withGpio, hP.1, hP.2.1]
        by_cases hlt : (coreClksPrefix cid evs k).length < n
        · exact (hP.2.2.2.1 hlt).1
        · exact noQuantumAccess_of_trapped cid _ _ (hP.2.2.2.2 (by omega)).1
      | pinChange rawPins =>
        simp only [List.append_nil]
        exact (stepSystem_pinChange_viewEq (tr k) rawPins).symm.trans ih
      | dmaReqSet mask =>
        have hf := hEv k
        rw [hEk] at hf
        exact False.elim hf
      | host act =>
        have hf := hEv k
        rw [hEk] at hf
        exact False.elim hf
  intro m
  have hReach : ∀ d i, n - coreStepsTaken cid evs i ≤ d →
      ∃ j ≥ i, n ≤ coreStepsTaken cid evs j := by
    intro d
    induction d with
    | zero =>
      intro i hle
      exact ⟨i, Nat.le_refl i, by omega⟩
    | succ d' ih =>
      intro i hle
      by_cases hdone : n ≤ coreStepsTaken cid evs i
      · exact ⟨i, Nat.le_refl i, hdone⟩
      · obtain ⟨j, hij, clk, hEvJ⟩ := hFair i
        have hMono := coreStepsTaken_mono cid evs hij
        have hStepJ : coreStepsTaken cid evs (j + 1) = coreStepsTaken cid evs j + 1 := by
          simp [coreStepsTaken, hEvJ]
        obtain ⟨k, hjk, hk⟩ := ih (j + 1) (by omega)
        exact ⟨k, by omega, hk⟩
  obtain ⟨j, hmj, hge⟩ := hReach n m (by omega)
  have hP := hBioSteps (coreClksPrefix cid evs j)
  have hlen : n ≤ (coreClksPrefix cid evs j).length := by rw [coreClksPrefix_length]; exact hge
  obtain ⟨ht, hp⟩ := hP.2.2.2.2 hlen
  have hv := hView j
  refine ⟨j, hmj, by rw [hv.1, hP.1]; exact ht, ?_⟩
  rw [hv.1, hP.1, hv.symm.shared_eq_with_gpio, hP.2.1]
  exact hPostGpio _ _ _ hp

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa1Bio
