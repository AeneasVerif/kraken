/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Kahn4Engine
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.CoreFairLiveness
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.Safely
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.LiveRank

/-!
# Zero-Kraken-TCB 4-Core `Safely` & `CoreFair` Fair Termination (`Ecdh4Bio.Kahn4Liveness`)

Pure `BioIsa`-level safety and liveness layer over `Kahn4Engine` (ZERO `Kraken.RISCV.*` imports):
1. Pure bounded minimum-rank finder `kahn4MinRank` (zero Mathlib `Nat.find`).
2. `Kahn4ObsSpec.safely`: arbitrary-interleaving `Safely` theorem over `BioSystem`.
3. `Kahn4ObsSpec.fair_terminates_of_coreFair`: derives `LeadsTo` termination directly from
   per-core scheduler fairness `ActiveCoresFair evs 15#4` via `KrakenKit.CoreFairLiveness`
   without any rank-fairness hypothesis.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open Kraken
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

/-! ## 1. Pure Bounded Minimum-Rank Finder -/

/-- Remaining-steps measure at progress vector `p` (`0` iff Core 0 reached halt). -/
def kahn4Rem {Inp : Type} {imemPred : Vec4 Imem → Prop} {validInp : Inp → Prop}
    {feedInputs : Inp → BioSystem → BioSystem} {expectedOut : Inp → List (BitVec 32)}
    (spec : Kahn4ObsSpec Inp imemPred validInp feedInputs expectedOut) (p : Vec4 Nat) : Nat :=
  if p.get 0 = (spec.pubObs 0).length then 0
  else
    ((spec.pubObs 0).length - p.get 0) +
    ((spec.pubObs 1).length - p.get 1) +
    ((spec.pubObs 2).length - p.get 2) +
    ((spec.pubObs 3).length - p.get 3)

/-- Total upper bound on `kahn4Rem spec p`. -/
def kahn4MaxRem {Inp : Type} {imemPred : Vec4 Imem → Prop} {validInp : Inp → Prop}
    {feedInputs : Inp → BioSystem → BioSystem} {expectedOut : Inp → List (BitVec 32)}
    (spec : Kahn4ObsSpec Inp imemPred validInp feedInputs expectedOut) : Nat :=
  (spec.pubObs 0).length + (spec.pubObs 1).length +
  (spec.pubObs 2).length + (spec.pubObs 3).length

/-- Smallest `r ≤ n` satisfying `P r` (or `n + 1` if none). Pure Lean 4, zero Mathlib. -/
noncomputable def findMinLe (P : Nat → Prop) : Nat → Nat
  | 0 => open Classical in if P 0 then 0 else 1
  | n + 1 =>
    open Classical in
    let prev := findMinLe P n
    if prev ≤ n then prev else if P (n + 1) then n + 1 else n + 2

/-- Well-defined minimum remaining-steps rank across all valid progress vectors `p`. -/
noncomputable def kahn4MinRank {Inp : Type} {imemPred : Vec4 Imem → Prop} {validInp : Inp → Prop}
    {feedInputs : Inp → BioSystem → BioSystem} {expectedOut : Inp → List (BitVec 32)}
    (spec : Kahn4ObsSpec Inp imemPred validInp feedInputs expectedOut)
    (inp : Inp) (s : BioSystem) : Nat :=
  findMinLe (fun r => ∃ p, Kahn4At spec inp p s ∧ kahn4Rem spec p = r) (kahn4MaxRem spec)

end

/-! ## 2. Private Rank & Persistence Lemmas -/

section LivenessHelpers

private theorem findMinLe_spec (P : Nat → Prop) :
    ∀ n : Nat,
      (findMinLe P n ≤ n → P (findMinLe P n)) ∧
      (∀ r ≤ n, P r → findMinLe P n ≤ r) := by
  intro n
  induction n with
  | zero =>
    unfold findMinLe
    by_cases h0 : P 0
    · simp only [h0, ↓reduceIte]
      exact ⟨fun _ => trivial, fun r _ _ => Nat.zero_le r⟩
    · simp only [h0, ↓reduceIte]
      exact ⟨fun h => by omega, fun r hr hpr => by
        have hr0 : r = 0 := by omega
        subst hr0
        exact absurd hpr h0⟩
  | succ k ih =>
    unfold findMinLe
    dsimp only
    by_cases hle : findMinLe P k ≤ k
    · simp only [hle, ↓reduceIte]
      refine ⟨fun _ => ih.1 hle, fun r hr hpr => ?_⟩
      by_cases hrk : r ≤ k
      · exact ih.2 r hrk hpr
      · omega
    · simp only [hle, ↓reduceIte]
      by_cases hs : P (k + 1)
      · simp only [hs, ↓reduceIte]
        refine ⟨fun _ => trivial, fun r hr hpr => ?_⟩
        by_cases hrk : r ≤ k
        · have := ih.2 r hrk hpr
          omega
        · omega
      · simp only [hs, ↓reduceIte]
        refine ⟨fun h => by omega, fun r hr hpr => ?_⟩
        by_cases hrk : r ≤ k
        · have := ih.2 r hrk hpr
          omega
        · have hr1 : r = k + 1 := by omega
          subst hr1
          exact absurd hpr hs

variable {Inp : Type} {imemPred : Vec4 Imem → Prop} {validInp : Inp → Prop}
  {feedInputs : Inp → BioSystem → BioSystem} {expectedOut : Inp → List (BitVec 32)}

private theorem kahn4Rem_le_max (spec : Kahn4ObsSpec Inp imemPred validInp feedInputs expectedOut)
    (p : Vec4 Nat) :
    kahn4Rem spec p ≤ kahn4MaxRem spec := by
  unfold kahn4Rem kahn4MaxRem
  split <;> omega

private theorem kahn4MinRank_spec
    (spec : Kahn4ObsSpec Inp imemPred validInp feedInputs expectedOut)
    {inp : Inp} {s : BioSystem} (h : Kahn4Inv spec inp s) :
    (∃ p, Kahn4At spec inp p s ∧ kahn4Rem spec p = kahn4MinRank spec inp s) ∧
    (∀ p, Kahn4At spec inp p s → kahn4MinRank spec inp s ≤ kahn4Rem spec p) := by
  rcases h with ⟨p0, hp0⟩
  let P : Nat → Prop := fun r => ∃ p, Kahn4At spec inp p s ∧ kahn4Rem spec p = r
  have hf := findMinLe_spec P (kahn4MaxRem spec)
  have hle : kahn4MinRank spec inp s ≤ kahn4Rem spec p0 :=
    hf.2 (kahn4Rem spec p0) (kahn4Rem_le_max spec p0) ⟨p0, hp0, rfl⟩
  have hleMax : kahn4MinRank spec inp s ≤ kahn4MaxRem spec :=
    Nat.le_trans hle (kahn4Rem_le_max spec p0)
  exact ⟨hf.1 hleMax, fun p hp => hf.2 (kahn4Rem spec p) (kahn4Rem_le_max spec p) ⟨p, hp, rfl⟩⟩

private theorem kahn4_rem_mono {spec : Kahn4ObsSpec Inp imemPred validInp feedInputs expectedOut}
    {inp : Inp} {p p' : Vec4 Nat} (hV : validInp inp)
    (hle : ∀ d : CoreId, p.get d ≤ p'.get d)
    (hb : ∀ d : CoreId, p'.get d ≤ (spec.tr inp d).length) :
    kahn4Rem spec p' ≤ kahn4Rem spec p := by
  have hL : ∀ d, (spec.tr inp d).length = (spec.pubObs d).length := tr_length_eq spec hV
  have hb' : ∀ d, p'.get d ≤ (spec.pubObs d).length := fun d => hL d ▸ hb d
  unfold kahn4Rem
  by_cases h0 : p.get 0 = (spec.pubObs 0).length
  · have h0' : p'.get 0 = (spec.pubObs 0).length := by
      have := hle 0
      have := hb' 0
      omega
    simp [h0, h0']
  · simp only [h0, ↓reduceIte]
    split
    · exact Nat.zero_le _
    · have := hle 0
      have := hle 1
      have := hle 2
      have := hle 3
      have := hb' 0
      have := hb' 1
      have := hb' 2
      have := hb' 3
      omega

private theorem kahn4_rem_inc_lt {spec : Kahn4ObsSpec Inp imemPred validInp feedInputs expectedOut}
    {inp : Inp} {p : Vec4 Nat} {cid : CoreId} (hV : validInp inp)
    (hb : ∀ d : CoreId, p.get d ≤ (spec.tr inp d).length)
    (h0 : p.get 0 < (spec.tr inp 0).length)
    (hk : p.get cid < (spec.tr inp cid).length) :
    kahn4Rem spec (p.set cid (p.get cid + 1)) < kahn4Rem spec p := by
  have hL : ∀ d, (spec.tr inp d).length = (spec.pubObs d).length := tr_length_eq spec hV
  have hb' : ∀ d, p.get d ≤ (spec.pubObs d).length := fun d => hL d ▸ hb d
  have h0' : p.get 0 < (spec.pubObs 0).length := hL 0 ▸ h0
  have hk' : p.get cid < (spec.pubObs cid).length := hL cid ▸ hk
  unfold kahn4Rem
  have hne0 : p.get 0 ≠ (spec.pubObs 0).length := by omega
  simp only [hne0, ↓reduceIte]
  split
  · have := hb' 0
    omega
  · rcases p with ⟨p0, p1, p2, p3⟩
    have h0b : p0 ≤ (spec.pubObs 0).length := hb' 0
    have h1b : p1 ≤ (spec.pubObs 1).length := hb' 1
    have h2b : p2 ≤ (spec.pubObs 2).length := hb' 2
    have h3b : p3 ≤ (spec.pubObs 3).length := hb' 3
    rcases fin4_cases cid with rfl | rfl | rfl | rfl
    · change ((spec.pubObs 0).length - (p0 + 1)) + ((spec.pubObs 1).length - p1) +
        ((spec.pubObs 2).length - p2) + ((spec.pubObs 3).length - p3) <
        ((spec.pubObs 0).length - p0) + ((spec.pubObs 1).length - p1) +
        ((spec.pubObs 2).length - p2) + ((spec.pubObs 3).length - p3)
      have hlt : p0 < (spec.pubObs 0).length := hk'
      omega
    · change ((spec.pubObs 0).length - p0) + ((spec.pubObs 1).length - (p1 + 1)) +
        ((spec.pubObs 2).length - p2) + ((spec.pubObs 3).length - p3) <
        ((spec.pubObs 0).length - p0) + ((spec.pubObs 1).length - p1) +
        ((spec.pubObs 2).length - p2) + ((spec.pubObs 3).length - p3)
      have hlt : p1 < (spec.pubObs 1).length := hk'
      omega
    · change ((spec.pubObs 0).length - p0) + ((spec.pubObs 1).length - p1) +
        ((spec.pubObs 2).length - (p2 + 1)) + ((spec.pubObs 3).length - p3) <
        ((spec.pubObs 0).length - p0) + ((spec.pubObs 1).length - p1) +
        ((spec.pubObs 2).length - p2) + ((spec.pubObs 3).length - p3)
      have hlt : p2 < (spec.pubObs 2).length := hk'
      omega
    · change ((spec.pubObs 0).length - p0) + ((spec.pubObs 1).length - p1) +
        ((spec.pubObs 2).length - p2) + ((spec.pubObs 3).length - (p3 + 1)) <
        ((spec.pubObs 0).length - p0) + ((spec.pubObs 1).length - p1) +
        ((spec.pubObs 2).length - p2) + ((spec.pubObs 3).length - p3)
      have hlt : p3 < (spec.pubObs 3).length := hk'
      omega

private theorem kahn4MinRank_eq_of_at_iff
    (spec : Kahn4ObsSpec Inp imemPred validInp feedInputs expectedOut)
    {inp : Inp} {s₁ s₂ : BioSystem} (h₁ : Kahn4Inv spec inp s₁)
    (hIff : ∀ q, Kahn4At spec inp q s₁ ↔ Kahn4At spec inp q s₂) :
    kahn4MinRank spec inp s₁ = kahn4MinRank spec inp s₂ := by
  rcases h₁ with ⟨q0, hq0⟩
  have h₂ : Kahn4Inv spec inp s₂ := ⟨q0, (hIff q0).mp hq0⟩
  obtain ⟨⟨p1, hp1, hr1⟩, hm1⟩ := kahn4MinRank_spec spec ⟨q0, hq0⟩
  obtain ⟨⟨p2, hp2, hr2⟩, hm2⟩ := kahn4MinRank_spec spec h₂
  have hle1 := hm2 p1 ((hIff p1).mp hp1)
  have hle2 := hm1 p2 ((hIff p2).mpr hp2)
  omega

end LivenessHelpers

/-! ## 3. Exported `Safely` & `CoreFair` Fair Termination Theorems -/

@[expose] public section

variable {Inp : Type} {imemPred : Vec4 Imem → Prop} {validInp : Inp → Prop}
  {feedInputs : Inp → BioSystem → BioSystem} {expectedOut : Inp → List (BitVec 32)}

/-- Arbitrary-interleaving `Safely` theorem over `BioSystem` (all non-host `IsCryptoEnvBioEvent`
transitions preserve IMEMs and exact `FIFO2`/`FIFO3` postcondition upon `Ecdh4CoreDone`). -/
theorem Kahn4ObsSpec.safely
    (spec : Kahn4ObsSpec Inp imemPred validInp feedInputs expectedOut)
    {inp : Inp} {bio0 : BioSystem} (hV : validInp inp)
    (hR : CryptoBioReadyState 15#4 imemPred bio0) :
    Safely (fun s R => ∀ ev, IsCryptoEnvBioEvent ev → R (stepSystem s ev).1)
      (fun s =>
        imemPred s.shared.imems ∧
        (Ecdh4CoreDone s →
          (s.shared.fifos.get 2).entries = expectedOut inp ∧
          (expectedOut inp).length = 8 ∧
          (s.shared.fifos.get 3).entries.length = 1))
      (feedInputs inp bio0) := by
  refine ⟨Kahn4Inv spec inp, ⟨⟨0, 0, 0, 0⟩, kahn4At_init spec hV hR⟩, fun y ⟨p, hp⟩ => ?_⟩
  by_cases hd : Ecdh4CoreDone y
  · left
    refine ⟨kahn4At_imem spec hp, fun _ => ?_⟩
    exact spec.comm_done_out inp p y.shared hV hp.2.2.1
      ((kahn4At_c0_trapped_iff spec hp).mp hd) hp.2.2.2.2
  · right
    refine ⟨Kahn4Inv spec inp, fun ev hev => ?_, fun _ h => h⟩
    obtain ⟨p', _, hp'⟩ := kahn4_step_env spec hp hev
    exact ⟨p', hp'⟩

/-- Per-core scheduler-fair termination (`ActiveCoresFair evs 15#4` → `LeadsTo` `Ecdh4CoreDone`
with exact `FIFO2` output and `FIFO3` cycle count) via `KrakenKit.CoreFairLiveness`. -/
theorem Kahn4ObsSpec.fair_terminates_of_coreFair
    (spec : Kahn4ObsSpec Inp imemPred validInp feedInputs expectedOut)
    {inp : Inp} {bio0 : BioSystem} (hV : validInp inp)
    (hR : CryptoBioReadyState 15#4 imemPred bio0)
    {tr : Nat → BioSystem} {evs : Nat → BioEvent}
    (hInit : tr 0 = feedInputs inp bio0)
    (hEv : ∀ i, IsCryptoEnvBioEvent (evs i))
    (hStep : ∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1)
    (hFair : ActiveCoresFair evs 15#4) :
    LeadsTo (fun _ => True) (fun i =>
      Ecdh4CoreDone (tr i) ∧
      ((tr i).shared.fifos.get 2).entries = expectedOut inp ∧
      (expectedOut inp).length = 8 ∧
      ((tr i).shared.fifos.get 3).entries.length = 1) := by
  have hInv0 : Kahn4Inv spec inp (tr 0) := by
    rw [hInit]
    exact ⟨⟨0, 0, 0, 0⟩, kahn4At_init spec hV hR⟩
  have hInvPres : ∀ s ev, Kahn4Inv spec inp s → IsCryptoEnvBioEvent ev →
      Kahn4Inv spec inp (stepSystem s ev).1 := by
    intro s ev ⟨_, hp⟩ hev
    obtain ⟨p', _, hp'⟩ := kahn4_step_env spec hp hev
    exact ⟨p', hp'⟩
  have hMono : ∀ s ev, Kahn4Inv spec inp s → IsCryptoEnvBioEvent ev →
      kahn4MinRank spec inp (stepSystem s ev).1 ≤ kahn4MinRank spec inp s := by
    intro s ev hs hev
    obtain ⟨⟨p, hp, hpr⟩, _⟩ := kahn4MinRank_spec spec hs
    obtain ⟨p', hle, hp'⟩ := kahn4_step_env spec hp hev
    have hmin' := (kahn4MinRank_spec spec ⟨p', hp'⟩).2 p' hp'
    have hrm := kahn4_rem_mono hV hle hp'.2.2.1
    omega
  have hProgress : ∀ s, Kahn4Inv spec inp s → 0 < kahn4MinRank spec inp s →
      ∃ cid : CoreId, (15#4 : BitVec 4).getLsbD cid.val = true ∧
        ∀ clk, kahn4MinRank spec inp (stepSystem s (.coreStep cid clk)).1 <
          kahn4MinRank spec inp s := by
    intro s hs hpos
    obtain ⟨⟨p, hp, hpr⟩, _⟩ := kahn4MinRank_spec spec hs
    have hp0 : p.get 0 < (spec.tr inp 0).length := by
      have hL0 := tr_length_eq spec hV 0
      have hle0 := hp.2.2.1 0
      exact Classical.byContradiction fun hge => by
        have heq : p.get 0 = (spec.pubObs 0).length := by omega
        have h0 : kahn4Rem spec p = 0 := by simp [kahn4Rem, heq]
        omega
    obtain ⟨cid, hk, hready⟩ := spec.comm_progress inp p s.shared hV hp.2.2.1 hp0 hp.2.2.2.2
    refine ⟨cid, by rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide, fun clk => ?_⟩
    have hcs := kahn4_step_coreStep spec hp cid clk
    dsimp only at hcs
    rw [dite_eq_left hk] at hcs
    have hp' := (hcs.1 hready).1
    have hmin' := (kahn4MinRank_spec spec ⟨_, hp'⟩).2 _ hp'
    have hlt := kahn4_rem_inc_lt hV hp.2.2.1 hp0 hk
    omega
  have hPersist : ∀ s ev cid, Kahn4Inv spec inp s → IsCryptoEnvBioEvent ev →
      (∀ clk, kahn4MinRank spec inp (stepSystem s (.coreStep cid clk)).1 <
        kahn4MinRank spec inp s) →
      kahn4MinRank spec inp (stepSystem s ev).1 = kahn4MinRank spec inp s →
      ∀ clk, kahn4MinRank spec inp (stepSystem (stepSystem s ev).1 (.coreStep cid clk)).1 <
        kahn4MinRank spec inp (stepSystem s ev).1 := by
    intro s ev cid hs hev hen heq clk
    cases ev with
    | host _ => cases hev
    | dmaReqSet _ => cases hev
    | quantumTick mask clks =>
      obtain ⟨⟨p, hp, _⟩, _⟩ := kahn4MinRank_spec spec hs
      have hv := stepSystem_quantumTick_viewEq s mask clks (fun c _ => kahn4At_noQuantum spec hp c)
      have hscA := stepSystem_coreEnabled_get_true s cid clk hp.2.1
      have hscB := stepSystem_coreEnabled_get_true (stepSystem s (.quantumTick mask clks)).1
        cid clk (hv.2.1.symm.trans hp.2.1)
      dsimp only at hscA hscB
      have hInvNext := hInvPres s (.coreStep cid clk) hs trivial
      have hGpio := stepCore_gpio_irrel cid (s.cores.get cid) s.shared
        { clkCount := clk, quantum := false }
        (stepSystem s (.quantumTick mask clks)).1.shared.gpio
        (kahn4At_noGpio spec hp cid)
      dsimp only at hGpio
      have hEqRank := kahn4MinRank_eq_of_at_iff spec hInvNext
        (s₂ := (stepSystem (stepSystem s (.quantumTick mask clks)).1 (.coreStep cid clk)).1)
        (fun q => by
          have hv2 : BioCryptoViewEq (stepSystem s (.coreStep cid clk)).1
              (stepSystem (stepSystem s (.quantumTick mask clks)).1 (.coreStep cid clk)).1 := by
            rw [hscA, hscB, ← hv.1, hv.shared_eq_with_gpio, hGpio]
            exact ⟨rfl, hv.2.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          exact ⟨kahn4At_of_viewEq spec hv2, kahn4At_of_viewEq spec (BioCryptoViewEq.symm hv2)⟩)
      rw [heq, ← hEqRank]
      exact hen clk
    | pinChange rawPins =>
      obtain ⟨⟨p, hp, _⟩, _⟩ := kahn4MinRank_spec spec hs
      have hv := stepSystem_pinChange_viewEq s rawPins
      have hscA := stepSystem_coreEnabled_get_true s cid clk hp.2.1
      have hscB := stepSystem_coreEnabled_get_true (stepSystem s (.pinChange rawPins)).1
        cid clk (hv.2.1.symm.trans hp.2.1)
      dsimp only at hscA hscB
      have hInvNext := hInvPres s (.coreStep cid clk) hs trivial
      have hGpio := stepCore_gpio_irrel cid (s.cores.get cid) s.shared
        { clkCount := clk, quantum := false }
        (stepSystem s (.pinChange rawPins)).1.shared.gpio
        (kahn4At_noGpio spec hp cid)
      dsimp only at hGpio
      have hEqRank := kahn4MinRank_eq_of_at_iff spec hInvNext
        (s₂ := (stepSystem (stepSystem s (.pinChange rawPins)).1 (.coreStep cid clk)).1)
        (fun q => by
          have hv2 : BioCryptoViewEq (stepSystem s (.coreStep cid clk)).1
              (stepSystem (stepSystem s (.pinChange rawPins)).1 (.coreStep cid clk)).1 := by
            rw [hscA, hscB, ← hv.1, hv.shared_eq_with_gpio, hGpio]
            exact ⟨rfl, hv.2.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          exact ⟨kahn4At_of_viewEq spec hv2, kahn4At_of_viewEq spec (BioCryptoViewEq.symm hv2)⟩)
      rw [heq, ← hEqRank]
      exact hen clk
    | coreStep c' clk' =>
      obtain ⟨⟨p, hp, hpr⟩, _⟩ := kahn4MinRank_spec spec hs
      have hp0 : p.get 0 < (spec.tr inp 0).length := by
        have hL0 := tr_length_eq spec hV 0
        have hle0 := hp.2.2.1 0
        have hpos : 0 < kahn4MinRank spec inp s := by
          have := hen clk
          omega
        exact Classical.byContradiction fun hge => by
          have heq0 : p.get 0 = (spec.pubObs 0).length := by omega
          have h0 : kahn4Rem spec p = 0 := by simp [kahn4Rem, heq0]
          omega
      have hcs' := kahn4_step_coreStep spec hp c' clk'
      dsimp only at hcs'
      split at hcs'
      · next hk' =>
        by_cases hr' : bioOpReady ((spec.tr inp c')[p.get c']'hk').2.2 s.shared
        · have hp' := (hcs'.1 hr').1
          have hmin' := (kahn4MinRank_spec spec ⟨_, hp'⟩).2 _ hp'
          have hlt := kahn4_rem_inc_lt hV hp.2.2.1 hp0 hk'
          omega
        · rw [(hcs'.2 hr').1]
          exact hen clk
      · rw [hcs'.1]
        exact hen clk
  exact fair_terminates_of_coreFair_done
    (Done := fun s => Ecdh4CoreDone s ∧ (s.shared.fifos.get 2).entries = expectedOut inp ∧
      (expectedOut inp).length = 8 ∧ (s.shared.fifos.get 3).entries.length = 1)
    hInv0 hEv hStep hInvPres hMono hProgress hPersist hFair (fun s hs h0 => by
      obtain ⟨⟨p, hp, hpr⟩, _⟩ := kahn4MinRank_spec spec hs
      have hp0 : p.get 0 = (spec.tr inp 0).length := by
        have hL0 := tr_length_eq spec hV 0
        have hle0 := hp.2.2.1 0
        unfold kahn4Rem at hpr
        exact Classical.byContradiction fun hne => by
          have hne' : p.get 0 ≠ (spec.pubObs 0).length := by omega
          simp only [hne', ↓reduceIte] at hpr
          omega
      have hd := (kahn4At_c0_trapped_iff spec hp).mpr hp0
      have hout := spec.comm_done_out inp p s.shared hV hp.2.2.1 hp0 hp.2.2.2.2
      exact ⟨hd, hout.1, hout.2.1, hout.2.2⟩)

/-- Timing-only constant-time paired with honest `qImemRam` observability-mux framing
(`ImemRam.qImemRam_obs_irrelevant`). -/
theorem Kahn4ObsSpec.timing_ct_and_sram
    (spec : Kahn4ObsSpec Inp imemPred validInp feedInputs expectedOut)
    {inp₁ inp₂ : Inp} {bio0 : BioSystem}
    (hV₁ : validInp inp₁) (hV₂ : validInp inp₂)
    (hR : CryptoBioReadyState 15#4 imemPred bio0) :
    ∃ (evs₁ evs₂ : List BioEvent) (bioDone₁ bioDone₂ : BioSystem),
      (∀ ev ∈ evs₁, IsCryptoEnvBioEvent ev) ∧
      (∀ ev ∈ evs₂, IsCryptoEnvBioEvent ev) ∧
      BioSystemSteps evs₁ (feedInputs inp₁ bio0) bioDone₁ ∧
      BioSystemSteps evs₂ (feedInputs inp₂ bio0) bioDone₂ ∧
      Ecdh4CoreDone bioDone₁ ∧ Ecdh4CoreDone bioDone₂ ∧
      evs₁.length = evs₂.length ∧
      (∀ cid : CoreId,
        corePcTrace cid (feedInputs inp₁ bio0) evs₁ =
        corePcTrace cid (feedInputs inp₂ bio0) evs₂) ∧
      (∀ (st₁ st₂ : ImemRamState) (ramIn : ImemRamIn),
        (qImemRam.stepFn st₁.toQ ramIn.toQ).2 = (qImemRam.stepFn st₂.toQ ramIn.toQ).2) := by
  obtain ⟨e1, e2, d1, d2, h1, h2, hs1, hs2, hd1, hd2, hlen, hpc⟩ :=
    spec.toContract.timing_ct inp₁ inp₂ bio0 hV₁ hV₂ hR
  exact ⟨e1, e2, d1, d2, h1, h2, hs1, hs2, hd1, hd2, hlen, hpc, qImemRam_obs_irrelevant⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
