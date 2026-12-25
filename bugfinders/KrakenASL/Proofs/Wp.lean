module

public import KrakenASL.Proofs.Asl

/-! # Reasoning about every behaviour of the spec

`Outcome.All P Q` says every behaviour returns normally satisfying `P` or throws satisfying `Q`,
whatever values `ARBITRARY` takes. Loads and stores reach `ARBITRARY` (the memory-partitioning label
of an access) and can fault, so their proofs work with `All` rather than with a closed form: these
lemmas push `All` through `bind`, weaken it, and combine two of them. `Outcome.Ex P` says some
behaviour returns normally satisfying `P`; every outcome all of whose behaviours return normally has
one (`Ex_of_All`), which is how completeness picks a behaviour of the spec. -/

@[expose] public section

namespace KrakenASL.Asl

/-- An end of the instruction with reason `Retired`, which `step` takes as the instruction
completing normally (`bugfinders/KrakenASL/Step.lean`). -/
def _root_.KrakenASL.Spec.Exn.retired : Spec.Exn → Bool
  | .EndOfInstructionException ⟨.EndOfInstructionReason_Retired⟩ => true
  | _ => false

namespace Outcome

/-- Some behaviour returns normally with a value satisfying `P`. -/
def Ex {ε α} (P : α → Prop) : Outcome ε α → Prop
  | .ok a => P a
  | .exc _ => False
  | .fail _ => False
  | .chooseBits _ k => ∃ x, (k x).Ex P
  | .chooseInt k => ∃ x, (k x).Ex P

theorem All_bind {ε α β} (o : Outcome ε α) (f : α → Outcome ε β) (P : β → Prop) (Q : ε → Prop) :
    (o.bind f).All P Q ↔ o.All (fun a => (f a).All P Q) Q := by
  induction o with
  | ok a => exact Iff.rfl
  | exc e => exact Iff.rfl
  | fail m => exact Iff.rfl
  | chooseBits w k ih => exact forall_congr' ih
  | chooseInt k ih => exact forall_congr' ih

@[simp] theorem All_bind' {ε α β} (o : Outcome ε α) (f : α → Outcome ε β) (P : β → Prop)
    (Q : ε → Prop) : (o >>= f).All P Q ↔ o.All (fun a => (f a).All P Q) Q :=
  All_bind o f P Q

@[simp] theorem All_map {ε α β} (o : Outcome ε α) (f : α → β) (P : β → Prop) (Q : ε → Prop) :
    (f <$> o).All P Q ↔ o.All (fun a => P (f a)) Q :=
  All_bind o _ P Q

@[simp] theorem All_chooseBits {ε α} (w : Nat) (k : BitVec w → Outcome ε α) (P : α → Prop)
    (Q : ε → Prop) : (Outcome.chooseBits w k).All P Q ↔ ∀ x, (k x).All P Q := Iff.rfl

@[simp] theorem All_chooseInt {ε α} (k : Int → Outcome ε α) (P : α → Prop) (Q : ε → Prop) :
    (Outcome.chooseInt k).All P Q ↔ ∀ x, (k x).All P Q := Iff.rfl

@[simp] theorem All_exc {ε α} (e : ε) (P : α → Prop) (Q : ε → Prop) :
    (Outcome.exc e).All P Q ↔ Q e := Iff.rfl

@[simp] theorem All_fail {ε α} (m : String) (P : α → Prop) (Q : ε → Prop) :
    (Outcome.fail m).All P Q ↔ False := Iff.rfl

theorem All_mono {ε α} {P P' : α → Prop} {Q Q' : ε → Prop} (o : Outcome ε α)
    (hP : ∀ a, P a → P' a) (hQ : ∀ e, Q e → Q' e) : o.All P Q → o.All P' Q' := by
  induction o with
  | ok a => exact hP a
  | exc e => exact hQ e
  | fail m => exact id
  | chooseBits w k ih => exact fun h x => ih x (h x)
  | chooseInt k ih => exact fun h x => ih x (h x)

theorem All_and {ε α} {P P' : α → Prop} {Q Q' : ε → Prop} (o : Outcome ε α) :
    o.All P Q → o.All P' Q' → o.All (fun a => P a ∧ P' a) (fun e => Q e ∧ Q' e) := by
  induction o with
  | ok a => exact And.intro
  | exc e => exact And.intro
  | fail m => exact fun h _ => h
  | chooseBits w k ih => exact fun h h' x => ih x (h x) (h' x)
  | chooseInt k ih => exact fun h h' x => ih x (h x) (h' x)

/-- Behaviours that all return normally include one. -/
theorem Ex_of_All {ε α} {P : α → Prop} (o : Outcome ε α) : o.All P (fun _ => False) → o.Ex P := by
  induction o with
  | ok a => exact id
  | exc e => exact False.elim
  | fail m => exact False.elim
  | chooseBits w k ih => exact fun h => ⟨0, ih 0 (h 0)⟩
  | chooseInt k ih => exact fun h => ⟨0, ih 0 (h 0)⟩

theorem exists_of_All_Ex {ε α} {P R : α → Prop} {Q : ε → Prop} (o : Outcome ε α) :
    o.All P Q → o.Ex R → ∃ a, P a ∧ R a := by
  induction o with
  | ok a => exact fun h h' => ⟨a, h, h'⟩
  | exc e => exact fun _ h' => h'.elim
  | fail m => exact fun _ h' => h'.elim
  | chooseBits w k ih => exact fun h ⟨x, hx⟩ => ih x (h x) hx
  | chooseInt k ih => exact fun h ⟨x, hx⟩ => ih x (h x) hx

/-- If every behaviour returns normally satisfying `R`, and every behaviour satisfies `P` or throws
an exception satisfying `Q`, then some value satisfies both `R` and `P`. -/
theorem exists_of_All_All {ε α} {P R : α → Prop} {Q : ε → Prop} (o : Outcome ε α)
    (hR : o.All R (fun _ => False)) (hP : o.All P Q) : ∃ a, P a ∧ R a :=
  exists_of_All_Ex o hP (Ex_of_All o hR)

/-- No behaviour returns normally: each throws an ASL exception or is a model failure. -/
def NoOk {ε α} : Outcome ε α → Prop
  | .ok _ => False
  | .exc _ => True
  | .fail _ => True
  | .chooseBits _ k => ∀ x, (k x).NoOk
  | .chooseInt k => ∀ x, (k x).NoOk

/-- An outcome none of whose behaviours returns normally satisfies no `All _ (fun _ => False)`. -/
theorem not_All_of_noOk {ε α} {P : α → Prop} (o : Outcome ε α) (h : o.NoOk)
    (h' : o.All P (fun _ => False)) : False := by
  induction o with
  | ok a => exact h
  | exc e => exact h'
  | fail m => exact h'
  | chooseBits w k ih => exact ih 0 (h 0) (h' 0)
  | chooseInt k ih => exact ih 0 (h 0) (h' 0)

theorem NoOk_bind {ε α β} (o : Outcome ε α) (f : α → Outcome ε β) (h : ∀ a, (f a).NoOk) :
    (o.bind f).NoOk := by
  induction o with
  | ok a => exact h a
  | exc e => trivial
  | fail m => trivial
  | chooseBits w k ih => exact fun x => ih x
  | chooseInt k ih => exact fun x => ih x

theorem NoOk_bind_left {ε α β} (o : Outcome ε α) (f : α → Outcome ε β) (h : o.NoOk) :
    (o.bind f).NoOk := by
  induction o with
  | ok a => exact h.elim
  | exc e => trivial
  | fail m => trivial
  | chooseBits w k ih => exact fun x => ih x (h x)
  | chooseInt k ih => exact fun x => ih x (h x)

/-- Every behaviour that returns normally satisfies `P` (exceptions and failures: anything). -/
def OkAll {ε α} (P : α → Prop) : Outcome ε α → Prop
  | .ok a => P a
  | .exc _ => True
  | .fail _ => True
  | .chooseBits _ k => ∀ x, (k x).OkAll P
  | .chooseInt k => ∀ x, (k x).OkAll P

theorem OkAll_bind {ε α β} (o : Outcome ε α) (f : α → Outcome ε β) (P : β → Prop) :
    (o.bind f).OkAll P ↔ o.OkAll (fun a => (f a).OkAll P) := by
  induction o with
  | ok a => exact Iff.rfl
  | exc e => exact Iff.rfl
  | fail m => exact Iff.rfl
  | chooseBits w k ih => exact forall_congr' ih
  | chooseInt k ih => exact forall_congr' ih

theorem OkAll_mono {ε α} {P P' : α → Prop} (o : Outcome ε α) (h : ∀ a, P a → P' a) :
    o.OkAll P → o.OkAll P' := by
  induction o with
  | ok a => exact h a
  | exc e => exact id
  | fail m => exact id
  | chooseBits w k ih => exact fun hk x => ih x (hk x)
  | chooseInt k ih => exact fun hk x => ih x (hk x)

/-- No behaviour throws an end of the instruction with reason `Retired` (`Spec.Exn.retired`). -/
def NoRetired {σ α} : Outcome (Spec.Exn × σ) α → Prop
  | .ok _ => True
  | .exc x => x.1.retired = false
  | .fail _ => True
  | .chooseBits _ k => ∀ x, (k x).NoRetired
  | .chooseInt k => ∀ x, (k x).NoRetired

/-- Some behaviour throws an ASL exception other than an end of the instruction with reason
`Retired` (which `step` takes as normal completion), or is a model failure. -/
def Bad {σ α} : Outcome (Spec.Exn × σ) α → Prop
  | .ok _ => False
  | .exc x => x.1.retired = false
  | .fail _ => True
  | .chooseBits _ k => ∃ x, (k x).Bad
  | .chooseInt k => ∃ x, (k x).Bad

/-- An outcome with a faulting (or failing) behaviour satisfies no `All _ (fun _ => False)`. -/
theorem not_All_of_Bad {σ α} {P : α → Prop} (o : Outcome (Spec.Exn × σ) α) (h : o.Bad)
    (h' : o.All P (fun _ => False)) : False := by
  induction o with
  | ok a => exact h
  | exc e => exact h'
  | fail m => exact h'
  | chooseBits w k ih => obtain ⟨x, hx⟩ := h; exact ih x hx (h' x)
  | chooseInt k ih => obtain ⟨x, hx⟩ := h; exact ih x hx (h' x)

/-- An outcome none of whose behaviours returns normally, and none of which throws an end of the
instruction with reason `Retired`, has a faulting (or failing) behaviour. -/
theorem Bad_of_NoOk {σ α} (o : Outcome (Spec.Exn × σ) α) (h : o.NoOk) (hr : o.NoRetired) :
    o.Bad := by
  induction o with
  | ok a => exact h
  | exc e => exact hr
  | fail m => trivial
  | chooseBits w k ih => exact ⟨0, ih 0 (h 0) (hr 0)⟩
  | chooseInt k ih => exact ⟨0, ih 0 (h 0) (hr 0)⟩

theorem Bad_bind_left {σ α β} (o : Outcome (Spec.Exn × σ) α) (f : α → Outcome (Spec.Exn × σ) β)
    (h : o.Bad) : (o.bind f).Bad := by
  induction o with
  | ok a => exact h.elim
  | exc e => exact h
  | fail m => trivial
  | chooseBits w k ih => obtain ⟨x, hx⟩ := h; exact ⟨x, ih x hx⟩
  | chooseInt k ih => obtain ⟨x, hx⟩ := h; exact ⟨x, ih x hx⟩

theorem Bad_bind_right {σ α β} (o : Outcome (Spec.Exn × σ) α) (f : α → Outcome (Spec.Exn × σ) β)
    (h : o.Ex (fun a => (f a).Bad)) :
    (o.bind f).Bad := by
  induction o with
  | ok a => exact h
  | exc e => exact h.elim
  | fail m => exact h.elim
  | chooseBits w k ih => obtain ⟨x, hx⟩ := h; exact ⟨x, ih x hx⟩
  | chooseInt k ih => obtain ⟨x, hx⟩ := h; exact ⟨x, ih x hx⟩

end Outcome

theorem All_run_bind {σ ε α β} (x : M σ ε α) (f : α → M σ ε β) (s : σ) (P : β × σ → Prop)
    (Q : ε × σ → Prop) :
    ((x >>= f).run s).All P Q ↔ (x.run s).All (fun p => ((f p.1).run p.2).All P Q) Q := by
  rw [bind_run]; exact Outcome.All_bind _ _ _ _

@[simp] theorem arbInteger_run {σ ε} (s : σ) :
    (MonadAsl.arbInteger : M σ ε Int).run s = .chooseInt (fun x => .ok (x, s)) := rfl

/-! ## Code that never returns

A fault ends in an ASL exception (`AArch64_TakeException` throws), possibly after a model failure on
the way. `Diverges x`: no behaviour of `x` returns normally, from any state. -/

structure Diverges {σ ε α} (x : M σ ε α) : Prop where
  run : ∀ s, (x.run s).NoOk

theorem diverges_throw {σ ε α} (e : ε) : Diverges (throwExn e : M σ ε α) := ⟨fun _ => trivial⟩

theorem diverges_fail {σ ε α} (m : String) : Diverges (Asl.fail m : M σ ε α) := ⟨fun _ => trivial⟩

theorem diverges_lift_fail {σ ε α} (m : String) : Diverges (StateT.lift (Asl.fail m) : M σ ε α) :=
  ⟨fun _ => trivial⟩

theorem diverges_bind_right {σ ε α β} (x : M σ ε α) (f : α → M σ ε β) (h : ∀ a, Diverges (f a)) :
    Diverges (x >>= f) := ⟨fun s => by
  rw [bind_run]; exact Outcome.NoOk_bind _ _ (fun p => (h p.1).run p.2)⟩

theorem diverges_bind_left {σ ε α β} (x : M σ ε α) (f : α → M σ ε β) (h : Diverges x) :
    Diverges (x >>= f) := ⟨fun s => by
  rw [bind_run]; exact Outcome.NoOk_bind_left _ _ (h.run s)⟩

/-- No behaviour of `x`, from any state, throws an end of the instruction with reason `Retired`. -/
structure NR {σ α} (x : M σ Spec.Exn α) : Prop where
  run : ∀ s, (x.run s).NoRetired

theorem Diverges.bad {σ α} {x : M σ Spec.Exn α} (h : Diverges x) (hr : NR x) (s : σ) :
    (x.run s).Bad :=
  Outcome.Bad_of_NoOk _ (h.run s) (hr.run s)

theorem diverges_ite {σ ε α} (c : Prop) [Decidable c] (x y : M σ ε α) (hx : Diverges x)
    (hy : Diverges y) : Diverges (if c then x else y) := by
  split
  · exact hx
  · exact hy

/-- Every normal result of `x` satisfies `P`, from any state. -/
def Returns {σ ε α} (P : α → Prop) (x : M σ ε α) : Prop := ∀ s, (x.run s).OkAll (fun p => P p.1)

theorem Outcome.NoOk_bind_okAll {ε α β} {P : α → Prop} (o : Outcome ε α) (f : α → Outcome ε β)
    (ho : o.OkAll P) (h : ∀ a, P a → (f a).NoOk) : (o.bind f).NoOk := by
  induction o with
  | ok a => exact h a ho
  | exc e => trivial
  | fail m => trivial
  | chooseBits w k ih => exact fun y => ih y (ho y)
  | chooseInt k ih => exact fun y => ih y (ho y)

theorem diverges_bind_returns {σ ε α β} {P : α → Prop} (x : M σ ε α) (f : α → M σ ε β)
    (hx : Returns P x) (h : ∀ a, P a → Diverges (f a)) : Diverges (x >>= f) := ⟨fun s => by
  rw [bind_run]
  exact Outcome.NoOk_bind_okAll _ _ (hx s) (fun p hp => (h p.1 hp).run p.2)⟩

/-- Prove `Diverges` of a definition after unfolding it, from `Diverges` of what it ends in (as
hypotheses in the context): every path must end in one. -/
macro "diverge" : tactic => `(tactic| repeat (first
  | with_reducible apply diverges_throw
  | with_reducible apply diverges_fail
  | with_reducible apply diverges_lift_fail
  | with_reducible apply diverges_ite
  | (with_reducible apply diverges_bind_right; intro _)
  | with_reducible apply_assumption
  | split
  | dsimp only))

/-! ## Code that only reads the state

`Pres x`: every behaviour of `x` that returns normally leaves the state as it was. The spec's
configuration queries (`EL2Enabled`, `SecurityStateAtEL`, ...) are of this kind; `pres` proves it of
a definition built from others that are. -/

/-- `x` reads the state but does not change it: every behaviour that returns normally returns the
state it started from. -/
structure Pres {σ ε α} (x : M σ ε α) : Prop where
  run : ∀ s, (x.run s).OkAll (fun p => p.2 = s)

theorem Pres.bind {σ ε α β} {x : M σ ε α} {f : α → M σ ε β} (hx : Pres x) (hf : ∀ a, Pres (f a)) :
    Pres (x >>= f) := by
  refine ⟨fun s => ?_⟩
  rw [bind_run, Outcome.OkAll_bind]
  exact Outcome.OkAll_mono _ (fun p hp => by rw [← hp]; exact (hf p.1).run p.2) (hx.run s)

theorem Pres.pure {σ ε α} (a : α) : Pres (Pure.pure a : M σ ε α) := ⟨fun _ => rfl⟩
theorem Pres.ite {σ ε α} {c : Prop} [Decidable c] {x y : M σ ε α} (hx : Pres x) (hy : Pres y) :
    Pres (if c then x else y) := by split <;> assumption
theorem Pres.fail {σ ε α} (m : String) : Pres (Asl.fail m : M σ ε α) := ⟨fun _ => trivial⟩
theorem Pres.get {σ ε} : Pres (getThe σ : M σ ε σ) := ⟨fun _ => rfl⟩
theorem Pres.get' {σ ε} : Pres (MonadStateOf.get : M σ ε σ) := ⟨fun _ => rfl⟩
theorem Pres.assert {σ ε} (c : Bool) (m : String) : Pres (Asl.assert c m : M σ ε Unit) := by
  unfold Asl.assert; exact Pres.ite (Pres.pure _) (Pres.fail _)
theorem Pres.unreachable {σ ε α} (m : String) : Pres (Asl.unreachable m : M σ ε α) := Pres.fail m
theorem Pres.slice {σ ε} (x : Bits) (lo n : Int) : Pres (Bits.slice x lo n : M σ ε Bits) := by
  unfold Bits.slice; exact Pres.ite (Pres.pure _) (Pres.fail _)
theorem Pres.lift_fail {σ ε α} (m : String) : Pres (StateT.lift (Asl.fail m) : M σ ε α) :=
  ⟨fun _ => trivial⟩
theorem Pres.arbBitVec {σ ε} (w : Nat) : Pres (MonadAsl.arbBitVec w : M σ ε (BitVec w)) :=
  ⟨fun _ _ => rfl⟩
theorem Pres.arbInteger {σ ε} : Pres (MonadAsl.arbInteger : M σ ε Int) := ⟨fun _ _ => rfl⟩
theorem Pres.arbBool {σ ε} : Pres (Asl.arbBool : M σ ε Bool) :=
  Pres.bind (Pres.arbBitVec 1) (fun _ => Pres.pure _)
theorem Pres.arbBits {σ ε} (n : Int) : Pres (Asl.arbBits n : M σ ε Bits) := by
  unfold Asl.arbBits; exact Pres.ite (Pres.bind (Pres.arbBitVec _) (fun _ => Pres.pure _)) (Pres.fail _)
theorem Pres.arbInt {σ ε} (ok : Int → Bool) (d : Int) : Pres (Asl.arbInt ok d : M σ ε Int) :=
  Pres.bind Pres.arbInteger (fun _ => Pres.pure _)
theorem Pres.arbEnum {σ ε α} [Inhabited α] (ls : List α) : Pres (Asl.arbEnum ls : M σ ε α) :=
  Pres.bind Pres.arbInteger (fun _ => Pres.pure _)

/-- Prove `Pres` of a definition after unfolding it, from `Pres` of the definitions it calls (as
hypotheses in the context). -/
macro "pres" : tactic => `(tactic| repeat (first
  | with_reducible apply Pres.bind
  | with_reducible apply Pres.ite
  | with_reducible apply Pres.pure
  | with_reducible apply Pres.get
  | with_reducible apply Pres.get'
  | with_reducible apply Pres.assert
  | with_reducible apply Pres.unreachable
  | with_reducible apply Pres.fail
  | with_reducible apply Pres.slice
  | with_reducible apply Pres.lift_fail
  | with_reducible apply Pres.arbBitVec
  | with_reducible apply Pres.arbInteger
  | with_reducible apply Pres.arbBool
  | with_reducible apply Pres.arbBits
  | with_reducible apply Pres.arbInt
  | with_reducible apply Pres.arbEnum
  | with_reducible apply_assumption
  | (intro _)
  | split))

/-- A computation that only reads the state and returns normally does so in the state it started
from. -/
theorem Pres.eq_of_ok {σ ε α} {x : M σ ε α} (h : Pres x) {s s' : σ} {a : α}
    (hx : x.run s = .ok (a, s')) : s' = s := by
  have := h.run s; rw [hx] at this; exact this

end KrakenASL.Asl
