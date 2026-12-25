module

public import KrakenASL.Proofs.Wp

/-! # The step's handler for a retired instruction, and where it does not matter

`step` (`bugfinders/KrakenASL/Step.lean`) catches an end of the instruction with reason `Retired`
(`EndOfInstructionException`) and completes the instruction normally. `stepNoEoi` is the step
without that handler. When no behaviour of the class's function throws that exception
(`Outcome.NoRetired`), the two have exactly the same outcome (`arm_run_noEoi`). Every family's
proof goes through this lemma (or `arm_bad_of`, for a fault that is another exception), except
`NOP`'s, the one class in scope that ends this way. So for every other class the theorems hold of
the step without the handler too: a reviewer need not take the handler's scope on trust. -/

@[expose] public section

namespace KrakenASL

open Spec Asl

/-- `step` without the handler for an end of the instruction with reason `Retired`. -/
def stepNoEoi (e : Enc) : M Unit := do
  unless e.cls.encodings.any (·.matches e.word) do
    Asl.fail "the word is not an encoding of its class"
  modifyThe St fun s => { s with krakenBranched := false }
  e.cls.run ⟨32, e.word⟩
  unless (← getThe St).krakenBranched do
    modifyThe St fun s => { s with «_PC» := Asl.Bits.add s.«_PC» (Asl.Bits.lit 64 4) }

namespace Asl

theorem tryCatchExn_run {σ ε α} (x : M σ ε α) (h : ε → M σ ε α) (s : σ) :
    (tryCatchExn x h).run s = (x.run s).handle (fun p => (h p.1).run p.2) := rfl

namespace Outcome

theorem handle_of_noRetired {σ α} (o : Outcome (Exn × σ) α) (h : Exn × σ → Outcome (Exn × σ) α)
    (hh : ∀ x, x.1.retired = false → h x = .exc x) (ho : o.NoRetired) : o.handle h = o := by
  induction o with
  | ok a => rfl
  | exc x => exact hh x ho
  | fail m => rfl
  | chooseBits w k ih => simp only [handle]; congr; funext v; exact ih v (ho v)
  | chooseInt k ih => simp only [handle]; congr; funext v; exact ih v (ho v)

theorem Bad_handle {σ α} (o : Outcome (Exn × σ) α) (h : Exn × σ → Outcome (Exn × σ) α)
    (hh : ∀ x, x.1.retired = false → h x = .exc x) (hb : o.Bad) : (o.handle h).Bad := by
  induction o with
  | ok a => exact hb.elim
  | exc x => simp only [handle, hh x hb]; exact hb
  | fail m => trivial
  | chooseBits w k ih => obtain ⟨v, hv⟩ := hb; exact ⟨v, ih v hv⟩
  | chooseInt k ih => obtain ⟨v, hv⟩ := hb; exact ⟨v, ih v hv⟩

theorem NoRetired_bind_left {σ α β} (o : Outcome (Exn × σ) α) (f : α → Outcome (Exn × σ) β)
    (h : (o.bind f).NoRetired) : o.NoRetired := by
  induction o with
  | ok a => trivial
  | exc x => exact h
  | fail m => trivial
  | chooseBits w k ih => exact fun v => ih v (h v)
  | chooseInt k ih => exact fun v => ih v (h v)

theorem NoRetired_of_All {σ α} (o : Outcome (Exn × σ) α) (P : α → Prop) (Q : Exn × σ → Prop)
    (h : o.All P Q) (hQ : ∀ x, Q x → x.1.retired = false) : o.NoRetired := by
  induction o with
  | ok a => trivial
  | exc x => exact hQ x h
  | fail m => trivial
  | chooseBits w k ih => exact fun v => ih v (h v)
  | chooseInt k ih => exact fun v => ih v (h v)

end Outcome

end Asl

/-- The step's handler rethrows every exception but an end of the instruction with reason
`Retired`. -/
theorem completeRetired_run (x : Exn × St) (h : x.1.retired = false) :
    (completeRetired x.1).run x.2 = .exc x := by
  obtain ⟨e, s⟩ := x
  cases e with
  | EndOfInstructionException r =>
    obtain ⟨_ | _⟩ := r
    · exact absurd h (by simp [Exn.retired])
    · rfl
  | KrakenException k => rfl
  | UnimplementedException u => rfl

/-- The handler changes nothing when no behaviour ends the instruction with reason `Retired`. -/
theorem tryCatch_noRetired (x : M Unit) (s : St) (h : (x.run s).NoRetired) :
    (Spec.tryCatchExn x completeRetired).run s = x.run s :=
  Outcome.handle_of_noRetired _ _ (fun p hp => completeRetired_run p hp) h

/-- The handler keeps a fault that is not an end of the instruction with reason `Retired`. -/
theorem tryCatch_bad (x : M Unit) (s : St) (h : (x.run s).Bad) :
    ((Spec.tryCatchExn x completeRetired).run s).Bad :=
  Outcome.Bad_handle _ _ (fun p hp => completeRetired_run p hp) h

/-- **Conservativity.** If no behaviour of the class's function, run as `step` runs it, throws an
end of the instruction with reason `Retired`, then `step` has exactly the outcome of `stepNoEoi`,
the step without the handler. -/
theorem arm_run_noEoi (e : Enc) (σ : St)
    (h : ((e.cls.run ⟨32, e.word⟩).run { σ with krakenBranched := false }).NoRetired) :
    Arm.run e σ = (stepNoEoi e).run σ := by
  cases hm : e.cls.encodings.any (·.matches e.word)
  · simp [Arm.run, step, stepNoEoi, hm]
  · simp only [Arm.run, step, stepNoEoi, hm, bind_run, ite_run, getThe_run, pure_run,
      Outcome.ok_bind', modifyThe_run]
    rw [tryCatch_noRetired _ _ h]
    rfl

/-- The same, from a normal outcome of `stepNoEoi`. -/
theorem arm_run_of_noEoi (e : Enc) (σ : St) (r : Unit × St) (h : (stepNoEoi e).run σ = .ok r) :
    Arm.run e σ = .ok r := by
  cases hm : e.cls.encodings.any (·.matches e.word)
  · simp [stepNoEoi, hm] at h
  · rw [arm_run_noEoi e σ ?_, h]
    have h' : ((stepNoEoi e).run σ).NoRetired := by rw [h]; trivial
    simp only [stepNoEoi, hm, bind_run, ite_run, getThe_run, pure_run, Outcome.ok_bind',
      modifyThe_run] at h'
    exact Outcome.NoRetired_bind_left _ _ h'

/-- A fault of the class's function that is not an end of the instruction with reason `Retired`
(`Outcome.Bad`) is a fault of the step. -/
theorem arm_bad_of (e : Enc) (σ : St) (hm : e.cls.encodings.any (·.matches e.word) = true)
    (h : ((e.cls.run ⟨32, e.word⟩).run { σ with krakenBranched := false }).Bad) :
    (Arm.run e σ).Bad := by
  simp only [Arm.run, step, hm, bind_run, ite_run, getThe_run, pure_run, Outcome.ok_bind',
    modifyThe_run]
  exact Outcome.Bad_bind_left _ _ (tryCatch_bad _ _ h)

end KrakenASL
