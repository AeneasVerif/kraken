module

public import Trusted.MirSemantics
meta import LeanQbe.T.Native.Std3Guard

/-!
# Deterministic Step-Count Extraction (`AnnealQbe.TermExtract`)

Both Anneal Profile v1 (`evalStep`) and Profile v2 (`evalStepV2Choice`) are deterministic
small-step machines (`ValidChoice _ _ c := c = 0`). Therefore `WellFormed ∧ ¬ Diverges`
classically (`<= std3`) implies a finite step count `N : Nat` reaching `.done out` with
`Behavior`. This eliminates all per-function loop invariants and termination measures in the
once-and-for-all verified compiler proofs.
-/

set_option autoImplicit false

namespace AnnealQbe

open Trusted.MirAst Trusted.MirSemantics

/-! ## Profile v1 deterministic trace extraction -/

/-- Execute `n` deterministic `c = 0` steps of Profile v1 `evalStep` from state `s`. -/
@[expose] public noncomputable def runDetSteps (p : Program) :
    State → Nat → StepResult State TerminalOut
  | s, 0 => evalStep p 0 s
  | s, n + 1 =>
    match evalStep p 0 s with
    | .step s' => runDetSteps p s' n
    | res => res

/-- Prefix reachability along `runDetSteps`: if stepping `n` times from `s` is not halted early,
every intermediate state is `Reaches`-reachable from `s`. -/
public theorem runDetSteps_eq_step_reaches {p : Program} :
    ∀ {n : Nat} {s s' : State},
      runDetSteps p s n = .step s' → Reaches p s s'
  | 0, s, s', h =>
    Reaches.tail (Reaches.refl s) ⟨0, rfl, h⟩
  | n + 1, s, s', h => by
    unfold runDetSteps at h
    cases hstep : evalStep p 0 s with
    | step s1 =>
      rw [hstep] at h
      have h1 : Reaches p s s1 := Reaches.tail (Reaches.refl s) ⟨0, rfl, hstep⟩
      have h2 : Reaches p s1 s' := runDetSteps_eq_step_reaches h
      clear h hstep
      induction h2 with
      | refl => exact h1
      | tail _ hst ih => exact Reaches.tail ih hst
    | done _ => rw [hstep] at h; cases h
    | fault _ => rw [hstep] at h; cases h

/-- If `runDetSteps p s n = res` (for `.done` or `.fault`), some state `s'` reachable from `s`
steps directly to `res`. -/
public theorem runDetSteps_reaches_final {p : Program} :
    ∀ {n : Nat} {s : State} {res : StepResult State TerminalOut},
      (res ≠ .step s → True) →
      runDetSteps p s n = res →
      ∃ s' : State, Reaches p s s' ∧ Step p s' res
  | 0, s, res, _, h => ⟨s, Reaches.refl s, ⟨0, rfl, h⟩⟩
  | n + 1, s, res, _, h => by
    unfold runDetSteps at h
    cases hstep : evalStep p 0 s with
    | step s1 =>
      rw [hstep] at h
      obtain ⟨s', hreach, hfin⟩ := runDetSteps_reaches_final (fun _ => trivial) h
      have h1 : Reaches p s s1 := Reaches.tail (Reaches.refl s) ⟨0, rfl, hstep⟩
      refine ⟨s', ?_, hfin⟩
      clear h hstep hfin
      induction hreach with
      | refl => exact h1
      | tail _ hst ih => exact Reaches.tail ih hst
    | done out =>
      rw [hstep] at h
      cases h
      exact ⟨s, Reaches.refl s, ⟨0, rfl, hstep⟩⟩
    | fault k =>
      rw [hstep] at h
      cases h
      exact ⟨s, Reaches.refl s, ⟨0, rfl, hstep⟩⟩

/-- Every reachable state from `s₀` under a `WellFormed` run never faults at `c = 0`. -/
private theorem evalStep_not_fault_of_wf {p : Program} {q : Query} {s₀ s : State}
    (hinit : initState p q = .ok s₀) (hwf : WellFormed p q) (hreach : Reaches p s₀ s) :
    ∀ k, evalStep p 0 s ≠ .fault k := by
  intro k hf
  apply hwf.2 k
  unfold ReachesResult
  rw [hinit]
  exact ⟨s, hreach, ⟨0, rfl, hf⟩⟩

/-- From `s₀`, if no finite step count reaches `.done` and `(p, q)` is `WellFormed`, then
`runDetSteps p s₀ n` produces `.step` for every `n : Nat`. -/
private theorem runDetSteps_always_step {p : Program} {q : Query} {s₀ : State}
    (hinit : initState p q = .ok s₀) (hwf : WellFormed p q)
    (hndone : ∀ n out, runDetSteps p s₀ n ≠ .done out) :
    ∀ n : Nat, ∃ s : State, runDetSteps p s₀ n = .step s := by
  intro n
  cases hres : runDetSteps p s₀ n with
  | step s => exact ⟨s, rfl⟩
  | done out => exact absurd hres (hndone n out)
  | fault k =>
    obtain ⟨s', hreach, ⟨c, hc, hst⟩⟩ := runDetSteps_reaches_final (fun _ => trivial) hres
    cases hc
    exact absurd hst (evalStep_not_fault_of_wf hinit hwf hreach k)

/-- Step-advance identity for `runDetSteps`: if `runDetSteps p s n = .step s'`, then
`runDetSteps p s (n + 1) = evalStep p 0 s'`. -/
public theorem runDetSteps_succ_of_step {p : Program} :
    ∀ {n : Nat} {s s' : State},
      runDetSteps p s n = .step s' →
      runDetSteps p s (n + 1) = evalStep p 0 s'
  | 0, s, s', h => by
    change (match evalStep p 0 s with | .step s1 => evalStep p 0 s1 | res => res) = _
    change evalStep p 0 s = .step s' at h
    rw [h]
  | n + 1, s, s', h => by
    unfold runDetSteps at h ⊢
    cases hstep : evalStep p 0 s with
    | step s1 =>
      rw [hstep] at h
      exact runDetSteps_succ_of_step h
    | done _ => rw [hstep] at h; cases h
    | fault _ => rw [hstep] at h; cases h

/-- Deterministic termination extraction (Profile v1): `WellFormed ∧ ¬ Diverges` yields a
finite step count `N` and terminal outcome `out` witnessed by `runDetSteps` and `Behavior`. -/
public theorem terminates_of_wellFormed_not_diverges (p : Program) (q : Query)
    (hwf : WellFormed p q) (hndiv : ¬ Diverges p q) :
    ∃ (s₀ : State) (N : Nat) (out : TerminalOut),
      initState p q = .ok s₀ ∧ runDetSteps p s₀ N = .done out ∧ Behavior p q out := by
  obtain ⟨s₀, hinit, _⟩ := hwf.1
  apply Classical.byContradiction
  intro hno
  have hndone : ∀ n out, runDetSteps p s₀ n ≠ .done out := by
    intro n out hd
    apply hno
    obtain ⟨s', hreach, hst⟩ := runDetSteps_reaches_final (fun _ => trivial) hd
    refine ⟨s₀, n, out, hinit, hd, ?_⟩
    unfold Behavior ReachesResult
    rw [hinit]
    exact ⟨s', hreach, hst⟩
  have hstepAll := runDetSteps_always_step hinit hwf hndone
  let trace : Nat → State := fun n =>
    match n with
    | 0 => s₀
    | k + 1 => Classical.choose (hstepAll k)
  apply hndiv
  refine ⟨s₀, hinit, trace, rfl, fun n => ?_⟩
  cases n with
  | zero =>
    have h0 : evalStep p 0 s₀ = .step (Classical.choose (hstepAll 0)) :=
      Classical.choose_spec (hstepAll 0)
    exact ⟨0, rfl, h0⟩
  | succ k =>
    have hk : runDetSteps p s₀ k = .step (Classical.choose (hstepAll k)) :=
      Classical.choose_spec (hstepAll k)
    have hk1 : runDetSteps p s₀ (k + 1) = .step (Classical.choose (hstepAll (k + 1))) :=
      Classical.choose_spec (hstepAll (k + 1))
    have hadv := runDetSteps_succ_of_step hk
    rw [hk1] at hadv
    exact ⟨0, rfl, hadv.symm⟩

#assert_std3 terminates_of_wellFormed_not_diverges

/-! ## Profile v2 deterministic trace extraction -/

/-- Execute `n` deterministic `c = 0` steps of Profile v2 `evalStepV2` from state `s`. -/
@[expose] public noncomputable def runDetStepsV2 (p : Program) :
    State → Nat → StepResult State TerminalOut
  | s, 0 => evalStepV2 p s
  | s, n + 1 =>
    match evalStepV2 p s with
    | .step s' => runDetStepsV2 p s' n
    | res => res

/-- If `runDetStepsV2 p s n = res`, some state `s'` reachable from `s` via `ReachesV2` steps
directly to `res`. -/
public theorem runDetStepsV2_reaches_final {p : Program} :
    ∀ {n : Nat} {s : State} {res : StepResult State TerminalOut},
      runDetStepsV2 p s n = res →
      ∃ s' : State, ReachesV2 p s s' ∧ StepV2 p s' res
  | 0, s, res, h => ⟨s, ReachesV2.refl s, ⟨0, rfl, h⟩⟩
  | n + 1, s, res, h => by
    unfold runDetStepsV2 at h
    cases hstep : evalStepV2 p s with
    | step s1 =>
      rw [hstep] at h
      obtain ⟨s', hreach, hfin⟩ := runDetStepsV2_reaches_final h
      have h1 : ReachesV2 p s s1 := ReachesV2.tail (ReachesV2.refl s) ⟨0, rfl, hstep⟩
      refine ⟨s', ?_, hfin⟩
      clear h hstep hfin
      induction hreach with
      | refl => exact h1
      | tail _ hst ih => exact ReachesV2.tail ih hst
    | done out =>
      rw [hstep] at h
      cases h
      exact ⟨s, ReachesV2.refl s, ⟨0, rfl, hstep⟩⟩
    | fault k =>
      rw [hstep] at h
      cases h
      exact ⟨s, ReachesV2.refl s, ⟨0, rfl, hstep⟩⟩

/-- Step-advance identity for `runDetStepsV2`. -/
public theorem runDetStepsV2_succ_of_step {p : Program} :
    ∀ {n : Nat} {s s' : State},
      runDetStepsV2 p s n = .step s' →
      runDetStepsV2 p s (n + 1) = evalStepV2 p s'
  | 0, s, s', h => by
    change (match evalStepV2 p s with | .step s1 => evalStepV2 p s1 | res => res) = _
    change evalStepV2 p s = .step s' at h
    rw [h]
  | n + 1, s, s', h => by
    unfold runDetStepsV2 at h ⊢
    cases hstep : evalStepV2 p s with
    | step s1 =>
      rw [hstep] at h
      exact runDetStepsV2_succ_of_step h
    | done _ => rw [hstep] at h; cases h
    | fault _ => rw [hstep] at h; cases h

private theorem evalStepV2_not_fault_of_wf {p : Program} {q : Query} {s₀ s : State}
    (hinit : initStateV2 p q = .ok s₀) (hwf : WellFormedV2 p q) (hreach : ReachesV2 p s₀ s) :
    ∀ k, evalStepV2 p s ≠ .fault k := by
  intro k hf
  apply hwf.2 k
  unfold ReachesResultV2
  rw [hinit]
  exact ⟨s, hreach, ⟨0, rfl, hf⟩⟩

private theorem runDetStepsV2_always_step {p : Program} {q : Query} {s₀ : State}
    (hinit : initStateV2 p q = .ok s₀) (hwf : WellFormedV2 p q)
    (hndone : ∀ n out, runDetStepsV2 p s₀ n ≠ .done out) :
    ∀ n : Nat, ∃ s : State, runDetStepsV2 p s₀ n = .step s := by
  intro n
  cases hres : runDetStepsV2 p s₀ n with
  | step s => exact ⟨s, rfl⟩
  | done out => exact absurd hres (hndone n out)
  | fault k =>
    obtain ⟨s', hreach, ⟨c, hc, hst⟩⟩ := runDetStepsV2_reaches_final hres
    cases hc
    exact absurd hst (evalStepV2_not_fault_of_wf hinit hwf hreach k)

/-- Deterministic termination extraction (Profile v2): `WellFormedV2 ∧ ¬ DivergesV2` yields a
finite step count `N` and terminal outcome `out` witnessed by `runDetStepsV2` and `BehaviorV2`. -/
public theorem terminatesV2_of_wellFormed_not_diverges (p : Program) (q : Query)
    (hwf : WellFormedV2 p q) (hndiv : ¬ DivergesV2 p q) :
    ∃ (s₀ : State) (N : Nat) (out : TerminalOut),
      initStateV2 p q = .ok s₀ ∧ runDetStepsV2 p s₀ N = .done out ∧ BehaviorV2 p q out := by
  obtain ⟨s₀, hinit, _⟩ := hwf.1
  apply Classical.byContradiction
  intro hno
  have hndone : ∀ n out, runDetStepsV2 p s₀ n ≠ .done out := by
    intro n out hd
    apply hno
    obtain ⟨s', hreach, hst⟩ := runDetStepsV2_reaches_final hd
    refine ⟨s₀, n, out, hinit, hd, ?_⟩
    unfold BehaviorV2 ReachesResultV2
    rw [hinit]
    exact ⟨s', hreach, hst⟩
  have hstepAll := runDetStepsV2_always_step hinit hwf hndone
  let trace : Nat → State := fun n =>
    match n with
    | 0 => s₀
    | k + 1 => Classical.choose (hstepAll k)
  apply hndiv
  refine ⟨s₀, hinit, trace, rfl, fun n => ?_⟩
  cases n with
  | zero =>
    have h0 : evalStepV2 p s₀ = .step (Classical.choose (hstepAll 0)) :=
      Classical.choose_spec (hstepAll 0)
    exact ⟨0, rfl, h0⟩
  | succ k =>
    have hk : runDetStepsV2 p s₀ k = .step (Classical.choose (hstepAll k)) :=
      Classical.choose_spec (hstepAll k)
    have hk1 : runDetStepsV2 p s₀ (k + 1) = .step (Classical.choose (hstepAll (k + 1))) :=
      Classical.choose_spec (hstepAll (k + 1))
    have hadv := runDetStepsV2_succ_of_step hk
    rw [hk1] at hadv
    exact ⟨0, rfl, hadv.symm⟩

#assert_std3 terminatesV2_of_wellFormed_not_diverges

end AnnealQbe
