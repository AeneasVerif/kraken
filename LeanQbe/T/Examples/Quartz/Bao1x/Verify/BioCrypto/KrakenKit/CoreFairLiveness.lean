/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.System
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.LiveRank

/-!
# Per-Core Scheduler Fairness & Deadlock-Free Liveness (`KrakenKit.CoreFairLiveness`)

Zero-Kraken-TCB scheduler-fairness foundation closing P0-2 for both multi-core Kahn protocols
(`X25519_3Bio`, `X25519_4Bio`, `Ed25519_3Bio`, `Ed25519_4Bio`) and single-core BIO kernels
(`P256/OnlineS`, `X25519_1Bio`, `Ed25519_1Bio`, `ScalarS`):

- `CoreFair evs cid`: core `cid` is scheduled infinitely often on trace `evs`.
- `ActiveCoresFair evs activeMask`: every core enabled in `activeMask` satisfies `CoreFair`.
- `weakFairOn_of_enabled_coreFair` & `fair_terminates_of_enabled_coreFair`: derives
  `Kraken.WeakFairOn` and `Kraken.LeadsTo (fun _ => True) (fun i => rank (tr i) = 0)` from
  per-core scheduler fairness + universal deadlock-freedom (`hProgress`) + persistence of
  enabledness across non-decreasing steps (`hPersist`) + strict rank drop on firing (`hFire`).
- `fair_terminates_of_coreFair` & `fair_terminates_of_coreFair_done`: direct specializations
  with `Enabled s cid := ∀ clk, rank (stepSystem s (.coreStep cid clk)).1 < rank s`.
- `singleCore_fair_terminates_of_coreFair` & `singleCore_fair_terminates_of_coreFair_done`:
  single-core specialization requiring zero persistence hypothesis.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

open Kraken
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

@[expose] public section

/-! ## 1. Per-Core Scheduler Fairness Predicates -/

/-- Per-core scheduler fairness: core `cid` executes a `.coreStep cid _` infinitely often. -/
def CoreFair (evs : Nat → BioEvent) (cid : CoreId) : Prop :=
  ∀ n, ∃ j ≥ n, ∃ clk, evs j = .coreStep cid clk

/-- Multi-core scheduler fairness: every core enabled in `activeMask` satisfies `CoreFair`. -/
def ActiveCoresFair (evs : Nat → BioEvent) (activeMask : BitVec 4) : Prop :=
  ∀ cid : CoreId, activeMask.getLsbD cid.val = true → CoreFair evs cid

/-! ## 2. Trace Invariant & Monotone-Rank Helpers -/

private theorem trace_inv_all {Inv : BioSystem → Prop} {EvOk : BioEvent → Prop}
    {tr : Nat → BioSystem} {evs : Nat → BioEvent}
    (hInv0 : Inv (tr 0))
    (hEv : ∀ i, EvOk (evs i))
    (hStep : ∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1)
    (hInvPres : ∀ s ev, Inv s → EvOk ev → Inv (stepSystem s ev).1) :
    ∀ i, Inv (tr i) := by
  intro i
  induction i with
  | zero => exact hInv0
  | succ k ih =>
    rw [hStep k]
    exact hInvPres (tr k) (evs k) ih (hEv k)

private theorem enabled_until_drop {Inv : BioSystem → Prop} {Enabled : BioSystem → CoreId → Prop}
    {rank : BioSystem → Nat} {EvOk : BioEvent → Prop}
    {tr : Nat → BioSystem} {evs : Nat → BioEvent} {cid : CoreId}
    (hInvAll : ∀ i, Inv (tr i))
    (hEv : ∀ i, EvOk (evs i))
    (hStep : ∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1)
    (hMono : ∀ s ev, Inv s → EvOk ev → rank (stepSystem s ev).1 ≤ rank s)
    (hPersist : ∀ s ev c, Inv s → EvOk ev → Enabled s c →
      rank (stepSystem s ev).1 = rank s → Enabled (stepSystem s ev).1 c)
    {k : Nat} (hEn : Enabled (tr k) cid) :
    ∀ d, (∃ t, k ≤ t ∧ t < k + d ∧ rank (tr (t + 1)) < rank (tr t)) ∨
      Enabled (tr (k + d)) cid := by
  intro d
  induction d with
  | zero => exact Or.inr hEn
  | succ m ih =>
    rcases ih with ⟨t, hkt, htm, hlt⟩ | hEnM
    · exact Or.inl ⟨t, hkt, by omega, hlt⟩
    · have hle : rank (tr (k + m + 1)) ≤ rank (tr (k + m)) := by
        rw [hStep (k + m)]
        exact hMono (tr (k + m)) (evs (k + m)) (hInvAll (k + m)) (hEv (k + m))
      by_cases hlt : rank (tr (k + m + 1)) < rank (tr (k + m))
      · exact Or.inl ⟨k + m, by omega, by omega, hlt⟩
      · have heq : rank (stepSystem (tr (k + m)) (evs (k + m))).1 = rank (tr (k + m)) := by
          rw [← hStep (k + m)]
          omega
        refine Or.inr ?_
        have hidx : k + (m + 1) = (k + m) + 1 := by omega
        rw [hidx, hStep (k + m)]
        exact hPersist (tr (k + m)) (evs (k + m)) cid (hInvAll (k + m)) (hEv (k + m)) hEnM heq

/-! ## 3. General Multi-Core Scheduler-Fair Termination Theorems -/

/-- Derive `Kraken.WeakFairOn` on rank-decreasing steps from per-core scheduler fairness
(`ActiveCoresFair`), universal deadlock-freedom (`hProgress`), enabledness persistence across
non-decreasing steps (`hPersist`), and strict rank decrease when firing (`hFire`). -/
theorem weakFairOn_of_enabled_coreFair
    {Inv : BioSystem → Prop} {Enabled : BioSystem → CoreId → Prop}
    {rank : BioSystem → Nat} {EvOk : BioEvent → Prop} {activeMask : BitVec 4}
    {tr : Nat → BioSystem} {evs : Nat → BioEvent}
    (hInv0 : Inv (tr 0))
    (hEv : ∀ i, EvOk (evs i))
    (hStep : ∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1)
    (hInvPres : ∀ s ev, Inv s → EvOk ev → Inv (stepSystem s ev).1)
    (hMono : ∀ s ev, Inv s → EvOk ev → rank (stepSystem s ev).1 ≤ rank s)
    (hProgress : ∀ s, Inv s → 0 < rank s →
      ∃ cid : CoreId, activeMask.getLsbD cid.val = true ∧ Enabled s cid)
    (hPersist : ∀ s ev cid, Inv s → EvOk ev → Enabled s cid →
      rank (stepSystem s ev).1 = rank s → Enabled (stepSystem s ev).1 cid)
    (hFire : ∀ s cid clk, Inv s → Enabled s cid →
      rank (stepSystem s (.coreStep cid clk)).1 < rank s)
    (hFair : ActiveCoresFair evs activeMask) :
    WeakFairOn (fun i => 0 < rank (tr i)) (fun i => rank (tr (i + 1)) < rank (tr i)) := by
  have hInvAll := trace_inv_all hInv0 hEv hStep hInvPres
  intro ⟨n, hPos⟩ m
  let k := max n m
  have hkn : n ≤ k := Nat.le_max_left n m
  have hkm : m ≤ k := Nat.le_max_right n m
  obtain ⟨cid, hAct, hEn⟩ := hProgress (tr k) (hInvAll k) (hPos k hkn)
  obtain ⟨j, hkj, clk, hEvJ⟩ := hFair cid hAct k
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
  rcases enabled_until_drop hInvAll hEv hStep hMono hPersist hEn d with
    ⟨t, hkt, _, hlt⟩ | hEnJ
  · exact ⟨t, Nat.le_trans hkm hkt, hlt⟩
  · refine ⟨k + d, Nat.le_trans hkm (Nat.le_add_right k d), ?_⟩
    dsimp only
    rw [hStep (k + d), hEvJ]
    exact hFire (tr (k + d)) cid clk (hInvAll (k + d)) hEnJ

/-- **General Multi-Core Scheduler-Fair Termination (with Explicit `Enabled`):**
Proves `Kraken.LeadsTo (fun _ => True) (fun i => rank (tr i) = 0)` from per-core scheduler
fairness (`ActiveCoresFair`), invariant preservation, non-increasing `rank`, universal
deadlock-freedom (`hProgress`), enabledness persistence (`hPersist`), and firing progress
(`hFire`). -/
theorem fair_terminates_of_enabled_coreFair
    {Inv : BioSystem → Prop} {Enabled : BioSystem → CoreId → Prop}
    {rank : BioSystem → Nat} {EvOk : BioEvent → Prop} {activeMask : BitVec 4}
    {tr : Nat → BioSystem} {evs : Nat → BioEvent}
    (hInv0 : Inv (tr 0))
    (hEv : ∀ i, EvOk (evs i))
    (hStep : ∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1)
    (hInvPres : ∀ s ev, Inv s → EvOk ev → Inv (stepSystem s ev).1)
    (hMono : ∀ s ev, Inv s → EvOk ev → rank (stepSystem s ev).1 ≤ rank s)
    (hProgress : ∀ s, Inv s → 0 < rank s →
      ∃ cid : CoreId, activeMask.getLsbD cid.val = true ∧ Enabled s cid)
    (hPersist : ∀ s ev cid, Inv s → EvOk ev → Enabled s cid →
      rank (stepSystem s ev).1 = rank s → Enabled (stepSystem s ev).1 cid)
    (hFire : ∀ s cid clk, Inv s → Enabled s cid →
      rank (stepSystem s (.coreStep cid clk)).1 < rank s)
    (hFair : ActiveCoresFair evs activeMask) :
    LeadsTo (fun _ => True) (fun i => rank (tr i) = 0) := by
  have hInvAll := trace_inv_all hInv0 hEv hStep hInvPres
  have hMonoTr : ∀ i, rank (tr (i + 1)) ≤ rank (tr i) := fun i => by
    rw [hStep i]
    exact hMono (tr i) (evs i) (hInvAll i) (hEv i)
  exact leadsTo_rank_zero_of_wf1 (fun i => rank (tr i)) hMonoTr
    (weakFairOn_of_enabled_coreFair hInv0 hEv hStep hInvPres hMono hProgress hPersist hFire hFair)

/-- Postcondition corollary of `fair_terminates_of_enabled_coreFair`: reaches `Post (tr i)`
whenever `Inv s ∧ rank s = 0 → Post s`. -/
theorem fair_terminates_of_enabled_coreFair_post
    {Inv Post : BioSystem → Prop} {Enabled : BioSystem → CoreId → Prop}
    {rank : BioSystem → Nat} {EvOk : BioEvent → Prop} {activeMask : BitVec 4}
    {tr : Nat → BioSystem} {evs : Nat → BioEvent}
    (hInv0 : Inv (tr 0))
    (hEv : ∀ i, EvOk (evs i))
    (hStep : ∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1)
    (hInvPres : ∀ s ev, Inv s → EvOk ev → Inv (stepSystem s ev).1)
    (hMono : ∀ s ev, Inv s → EvOk ev → rank (stepSystem s ev).1 ≤ rank s)
    (hProgress : ∀ s, Inv s → 0 < rank s →
      ∃ cid : CoreId, activeMask.getLsbD cid.val = true ∧ Enabled s cid)
    (hPersist : ∀ s ev cid, Inv s → EvOk ev → Enabled s cid →
      rank (stepSystem s ev).1 = rank s → Enabled (stepSystem s ev).1 cid)
    (hFire : ∀ s cid clk, Inv s → Enabled s cid →
      rank (stepSystem s (.coreStep cid clk)).1 < rank s)
    (hFair : ActiveCoresFair evs activeMask)
    (hPost : ∀ s, Inv s → rank s = 0 → Post s) :
    LeadsTo (fun _ => True) (fun i => Post (tr i)) := by
  have hInvAll := trace_inv_all hInv0 hEv hStep hInvPres
  exact (fair_terminates_of_enabled_coreFair hInv0 hEv hStep hInvPres hMono hProgress hPersist
    hFire hFair).mono (fun _ h => h) (fun i hz => hPost (tr i) (hInvAll i) hz)

/-- **Streamlined Multi-Core Scheduler-Fair Termination (`fair_terminates_of_coreFair`):**
Directly takes `hProgress` stating that every positive-rank invariant state has an active core
whose `.coreStep` strictly decreases `rank` (plus persistence of that enabledness across
rank-preserving steps). -/
theorem fair_terminates_of_coreFair
    {Inv : BioSystem → Prop} {rank : BioSystem → Nat} {EvOk : BioEvent → Prop}
    {activeMask : BitVec 4} {tr : Nat → BioSystem} {evs : Nat → BioEvent}
    (hInv0 : Inv (tr 0))
    (hEv : ∀ i, EvOk (evs i))
    (hStep : ∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1)
    (hInvPres : ∀ s ev, Inv s → EvOk ev → Inv (stepSystem s ev).1)
    (hMono : ∀ s ev, Inv s → EvOk ev → rank (stepSystem s ev).1 ≤ rank s)
    (hProgress : ∀ s, Inv s → 0 < rank s →
      ∃ cid : CoreId, activeMask.getLsbD cid.val = true ∧
        ∀ clk, rank (stepSystem s (.coreStep cid clk)).1 < rank s)
    (hPersist : ∀ s ev cid, Inv s → EvOk ev →
      (∀ clk, rank (stepSystem s (.coreStep cid clk)).1 < rank s) →
      rank (stepSystem s ev).1 = rank s →
      ∀ clk, rank (stepSystem (stepSystem s ev).1 (.coreStep cid clk)).1 <
        rank (stepSystem s ev).1)
    (hFair : ∀ cid : CoreId, activeMask.getLsbD cid.val = true → CoreFair evs cid) :
    LeadsTo (fun _ => True) (fun i => rank (tr i) = 0) :=
  fair_terminates_of_enabled_coreFair
    (Enabled := fun s cid => ∀ clk, rank (stepSystem s (.coreStep cid clk)).1 < rank s)
    hInv0 hEv hStep hInvPres hMono hProgress hPersist (fun _ _ clk _ h => h clk) hFair

/-- Postcondition corollary of `fair_terminates_of_coreFair`. -/
theorem fair_terminates_of_coreFair_done
    {Inv Done : BioSystem → Prop} {rank : BioSystem → Nat} {EvOk : BioEvent → Prop}
    {activeMask : BitVec 4} {tr : Nat → BioSystem} {evs : Nat → BioEvent}
    (hInv0 : Inv (tr 0))
    (hEv : ∀ i, EvOk (evs i))
    (hStep : ∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1)
    (hInvPres : ∀ s ev, Inv s → EvOk ev → Inv (stepSystem s ev).1)
    (hMono : ∀ s ev, Inv s → EvOk ev → rank (stepSystem s ev).1 ≤ rank s)
    (hProgress : ∀ s, Inv s → 0 < rank s →
      ∃ cid : CoreId, activeMask.getLsbD cid.val = true ∧
        ∀ clk, rank (stepSystem s (.coreStep cid clk)).1 < rank s)
    (hPersist : ∀ s ev cid, Inv s → EvOk ev →
      (∀ clk, rank (stepSystem s (.coreStep cid clk)).1 < rank s) →
      rank (stepSystem s ev).1 = rank s →
      ∀ clk, rank (stepSystem (stepSystem s ev).1 (.coreStep cid clk)).1 <
        rank (stepSystem s ev).1)
    (hFair : ∀ cid : CoreId, activeMask.getLsbD cid.val = true → CoreFair evs cid)
    (hDone : ∀ s, Inv s → rank s = 0 → Done s) :
    LeadsTo (fun _ => True) (fun i => Done (tr i)) :=
  fair_terminates_of_enabled_coreFair_post
    (Enabled := fun s cid => ∀ clk, rank (stepSystem s (.coreStep cid clk)).1 < rank s)
    hInv0 hEv hStep hInvPres hMono hProgress hPersist (fun _ _ clk _ h => h clk) hFair hDone

/-! ## 4. Single-Core Specialization (Zero Persistence Hypothesis Needed) -/

/-- Derive `Kraken.WeakFairOn` for a single active core `cid` directly from `CoreFair evs cid`,
requiring zero persistence hypothesis. -/
theorem singleCore_weakFairOn_of_coreFair
    {Inv : BioSystem → Prop} {rank : BioSystem → Nat} {EvOk : BioEvent → Prop}
    {cid : CoreId} {tr : Nat → BioSystem} {evs : Nat → BioEvent}
    (hInv0 : Inv (tr 0))
    (hEv : ∀ i, EvOk (evs i))
    (hStep : ∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1)
    (hInvPres : ∀ s ev, Inv s → EvOk ev → Inv (stepSystem s ev).1)
    (hProgress : ∀ s clk, Inv s → 0 < rank s →
      rank (stepSystem s (.coreStep cid clk)).1 < rank s)
    (hFair : CoreFair evs cid) :
    WeakFairOn (fun i => 0 < rank (tr i)) (fun i => rank (tr (i + 1)) < rank (tr i)) := by
  have hInvAll := trace_inv_all hInv0 hEv hStep hInvPres
  intro ⟨n, hPos⟩ m
  obtain ⟨j, hj, clk, hEvJ⟩ := hFair (max n m)
  refine ⟨j, Nat.le_trans (Nat.le_max_right n m) hj, ?_⟩
  dsimp only
  rw [hStep j, hEvJ]
  exact hProgress (tr j) clk (hInvAll j) (hPos j (Nat.le_trans (Nat.le_max_left n m) hj))

/-- **Single-Core Scheduler-Fair Termination (`singleCore_fair_terminates_of_coreFair`):**
Specializes `fair_terminates_of_coreFair` to a single active core `cid` (`P256/OnlineS`,
`X25519_1Bio`, `Ed25519_1Bio`, `ScalarS`) with zero persistence hypothesis. -/
theorem singleCore_fair_terminates_of_coreFair
    {Inv : BioSystem → Prop} {rank : BioSystem → Nat} {EvOk : BioEvent → Prop}
    {cid : CoreId} {tr : Nat → BioSystem} {evs : Nat → BioEvent}
    (hInv0 : Inv (tr 0))
    (hEv : ∀ i, EvOk (evs i))
    (hStep : ∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1)
    (hInvPres : ∀ s ev, Inv s → EvOk ev → Inv (stepSystem s ev).1)
    (hMono : ∀ s ev, Inv s → EvOk ev → rank (stepSystem s ev).1 ≤ rank s)
    (hProgress : ∀ s clk, Inv s → 0 < rank s →
      rank (stepSystem s (.coreStep cid clk)).1 < rank s)
    (hFair : CoreFair evs cid) :
    LeadsTo (fun _ => True) (fun i => rank (tr i) = 0) := by
  have hInvAll := trace_inv_all hInv0 hEv hStep hInvPres
  have hMonoTr : ∀ i, rank (tr (i + 1)) ≤ rank (tr i) := fun i => by
    rw [hStep i]
    exact hMono (tr i) (evs i) (hInvAll i) (hEv i)
  exact leadsTo_rank_zero_of_wf1 (fun i => rank (tr i)) hMonoTr
    (singleCore_weakFairOn_of_coreFair hInv0 hEv hStep hInvPres hProgress hFair)

/-- Postcondition corollary of `singleCore_fair_terminates_of_coreFair`. -/
theorem singleCore_fair_terminates_of_coreFair_done
    {Inv Done : BioSystem → Prop} {rank : BioSystem → Nat} {EvOk : BioEvent → Prop}
    {cid : CoreId} {tr : Nat → BioSystem} {evs : Nat → BioEvent}
    (hInv0 : Inv (tr 0))
    (hEv : ∀ i, EvOk (evs i))
    (hStep : ∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1)
    (hInvPres : ∀ s ev, Inv s → EvOk ev → Inv (stepSystem s ev).1)
    (hMono : ∀ s ev, Inv s → EvOk ev → rank (stepSystem s ev).1 ≤ rank s)
    (hProgress : ∀ s clk, Inv s → 0 < rank s →
      rank (stepSystem s (.coreStep cid clk)).1 < rank s)
    (hFair : CoreFair evs cid)
    (hDone : ∀ s, Inv s → rank s = 0 → Done s) :
    LeadsTo (fun _ => True) (fun i => Done (tr i)) := by
  have hInvAll := trace_inv_all hInv0 hEv hStep hInvPres
  exact (singleCore_fair_terminates_of_coreFair hInv0 hEv hStep hInvPres hMono hProgress
    hFair).mono (fun _ h => h) (fun i hz => hDone (tr i) (hInvAll i) hz)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
