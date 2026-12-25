module

@[expose] public section

namespace Kraken

/-- `P` leads to `Q` on a discrete trace: whenever `P i` holds, `Q j` holds at some `j ≥ i`. -/
def LeadsTo (P Q : Nat → Prop) : Prop :=
  ∀ i, P i → ∃ j, i ≤ j ∧ Q j

theorem LeadsTo.refl (P : Nat → Prop) : LeadsTo P P :=
  fun i h => ⟨i, Nat.le_refl _, h⟩

theorem LeadsTo.mono {P P' Q Q' : Nat → Prop} (h : LeadsTo P Q)
    (hP : ∀ i, P' i → P i) (hQ : ∀ i, Q i → Q' i) : LeadsTo P' Q' :=
  fun i hi => let ⟨j, hj, hq⟩ := h i (hP i hi); ⟨j, hj, hQ j hq⟩

theorem LeadsTo.trans {P Q R : Nat → Prop} (h₁ : LeadsTo P Q) (h₂ : LeadsTo Q R) : LeadsTo P R :=
  fun i hi =>
    let ⟨j, hj, hq⟩ := h₁ i hi
    let ⟨k, hk, hr⟩ := h₂ j hq
    ⟨k, Nat.le_trans hj hk, hr⟩

theorem LeadsTo.or {P P' Q : Nat → Prop} (h : LeadsTo P Q) (h' : LeadsTo P' Q) :
    LeadsTo (fun i => P i ∨ P' i) Q :=
  fun i hi => hi.elim (h i) (h' i)

theorem LeadsTo.of_next {P Q : Nat → Prop} (h : ∀ i, P i → Q i ∨ Q (i + 1)) : LeadsTo P Q :=
  fun i hi => (h i hi).elim (⟨i, Nat.le_refl _, ·⟩) (⟨i + 1, Nat.le_succ _, ·⟩)

theorem leadsTo_rank {P Q : Nat → Prop} (μ : Nat → Nat)
    (h : ∀ n, LeadsTo (fun i => P i ∧ μ i = n) (fun i => Q i ∨ (P i ∧ μ i < n))) : LeadsTo P Q := by
  suffices ∀ n, LeadsTo (fun i => P i ∧ μ i = n) Q from fun i hi => this (μ i) i ⟨hi, rfl⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i hi
    obtain ⟨j, hij, hj | ⟨hp, hlt⟩⟩ := h n i hi
    · exact ⟨j, hij, hj⟩
    · obtain ⟨k, hjk, hk⟩ := ih _ hlt j ⟨hp, rfl⟩
      exact ⟨k, Nat.le_trans hij hjk, hk⟩

/-- Weak fairness: an action continuously enabled from some index onward is scheduled
infinitely often. -/
def WeakFairOn (Enabled Scheduled : Nat → Prop) : Prop :=
  (∃ n, ∀ j, n ≤ j → Enabled j) → ∀ m, ∃ j, m ≤ j ∧ Scheduled j

/-- Lamport's WF1 rule for `WeakFairOn`. -/
theorem leadsTo_wf1 {Enabled Scheduled P Q : Nat → Prop}
    (hfair : WeakFairOn Enabled Scheduled)
    (hstay : ∀ i, P i → Q (i + 1) ∨ P (i + 1))
    (hen   : ∀ i, P i → Enabled i)
    (hgo   : ∀ i, P i → Scheduled i → Q (i + 1)) : LeadsTo P Q := by
  intro i hi
  apply Classical.byContradiction
  intro hno
  have hno' : ∀ j, i ≤ j → ¬ Q j := fun j hj hq => hno ⟨j, hj, hq⟩
  have hP : ∀ j, i ≤ j → P j := fun j hj => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    clear hj
    induction k with
    | zero => exact hi
    | succ k ih => exact (hstay _ ih).resolve_left (hno' _ (by omega))
  obtain ⟨j, hij, hs⟩ := hfair ⟨i, fun j hj => hen j (hP j hj)⟩ i
  exact hno' (j + 1) (by omega) (hgo j (hP j hij) hs)

/-- If `rank` never increases and `WeakFairOn` ensures every positive-rank state eventually
decreases `rank`, the trace reaches `rank = 0`. -/
theorem leadsTo_rank_zero_of_wf1 (rank : Nat → Nat)
    (hmono : ∀ i, rank (i + 1) ≤ rank i)
    (hfair : WeakFairOn (fun i => 0 < rank i) (fun i => rank (i + 1) < rank i)) :
    LeadsTo (fun _ => True) (fun i => rank i = 0) :=
  leadsTo_rank rank fun n => by
    cases n with
    | zero => exact .of_next fun _ h => .inl (.inl h.2)
    | succ k =>
      refine (leadsTo_wf1 hfair (P := fun i => rank i = k + 1)
        (Q := fun i => rank i = 0 ∨ rank i < k + 1)
        (fun i hr => by have := hmono i; omega)
        (fun _ hr => by omega)
        (fun _ hr hd => .inr (hr ▸ hd))).mono
        (fun _ h => h.2) (fun _ h => h.imp id (⟨trivial, ·⟩))

end Kraken

end
