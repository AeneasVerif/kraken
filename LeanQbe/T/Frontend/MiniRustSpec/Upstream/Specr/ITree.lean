/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

set_option autoImplicit false

namespace Specr

@[expose] public section

/-- A small effect signature in `Type 1` whose requests and responses live strictly in `Type 0`. -/
structure EffectSig where
  Req : Type
  Resp : Req → Type

/-- Response family for the disjoint sum of two `EffectSig`s (`Data types à la carte`). -/
@[reducible]
def EffectSig.sumResp (E₁ E₂ : EffectSig) : E₁.Req ⊕ E₂.Req → Type
  | .inl q₁ => E₁.Resp q₁
  | .inr q₂ => E₂.Resp q₂

/-- Composable disjoint sum of two `Type 0` effect signatures (`E₁ ⊕ₑ E₂`). -/
@[reducible]
def EffectSig.sum (E₁ E₂ : EffectSig) : EffectSig :=
  ⟨E₁.Req ⊕ E₂.Req, EffectSig.sumResp E₁ E₂⟩

infixr:65 " ⊕ₑ " => EffectSig.sum

/-- Finite inductive Interaction Tree indexed by an `EffectSig`.
Because `EffectSig.Req` and `EffectSig.Resp` live in `Type 0`, `ITree E` has type `Type → Type`
(universe `Type 0 → Type 0`), allowing functions and closures to be returned in `do`-blocks. -/
inductive ITree (E : EffectSig) (R : Type) : Type where
  | ret (r : R)
  | vis (q : E.Req) (k : E.Resp q → ITree E R)

end

namespace ITree

@[expose] public section

def pure {E : EffectSig} {α : Type} (a : α) : ITree E α :=
  .ret a

def bind {E : EffectSig} {α β : Type} (t : ITree E α) (f : α → ITree E β) : ITree E β :=
  match t with
  | .ret a => f a
  | .vis q k => .vis q (fun r => (k r).bind f)

instance {E : EffectSig} : Monad (ITree E) where
  pure := ITree.pure
  bind := ITree.bind

instance {E : EffectSig} {α : Type} [Inhabited α] : Inhabited (ITree E α) where
  default := .ret default

end

public section

theorem bind_pure {E : EffectSig} {α : Type} (t : ITree E α) :
    ITree.bind t .ret = t := by
  induction t with
  | ret _ => rfl
  | vis q k ih =>
    simp [ITree.bind]
    funext r
    exact ih r

theorem bind_assoc {E : EffectSig} {α β γ : Type}
    (t : ITree E α) (f : α → ITree E β) (g : β → ITree E γ) :
    ITree.bind (ITree.bind t f) g = ITree.bind t (fun a => ITree.bind (f a) g) := by
  induction t with
  | ret _ => rfl
  | vis q k ih =>
    simp [ITree.bind]
    funext r
    exact ih r

end

@[expose] public section

instance {E : EffectSig} : LawfulMonad (ITree E) :=
  LawfulMonad.mk' (ITree E)
    (id_map := fun x => by change ITree.bind x .ret = x; exact ITree.bind_pure x)
    (pure_bind := fun _ _ => rfl)
    (bind_assoc := fun x f g => ITree.bind_assoc x f g)

/-- Emit a single uninterpreted request `q` in `ITree E`. -/
@[inline] def trigger {E : EffectSig} (q : E.Req) : ITree E (E.Resp q) :=
  .vis q .ret

/-- Inject an `ITree E₁` into the left summand of `ITree (E₁ ⊕ₑ E₂)`. -/
def inl {E₁ E₂ : EffectSig} {α : Type} : ITree E₁ α → ITree (E₁ ⊕ₑ E₂) α
  | .ret a => .ret a
  | .vis q k => .vis (.inl q) (fun r => inl (k r))

/-- Inject an `ITree E₂` into the right summand of `ITree (E₁ ⊕ₑ E₂)`. -/
def inr {E₁ E₂ : EffectSig} {α : Type} : ITree E₂ α → ITree (E₁ ⊕ₑ E₂) α
  | .ret a => .ret a
  | .vis q k => .vis (.inr q) (fun r => inr (k r))

end

public section

@[simp] theorem inl_ret {E₁ E₂ : EffectSig} {α : Type} (a : α) :
    (ITree.ret a : ITree E₁ α).inl (E₂ := E₂) = .ret a := rfl

theorem inl_bind {E₁ E₂ : EffectSig} {α β : Type}
    (t : ITree E₁ α) (f : α → ITree E₁ β) :
    (t >>= f).inl (E₂ := E₂) = t.inl >>= (fun a => (f a).inl) := by
  change (ITree.bind t f).inl = ITree.bind t.inl (fun a => (f a).inl)
  induction t with
  | ret _ => rfl
  | vis q k ih =>
    dsimp [ITree.inl, ITree.bind]
    exact congrArg (ITree.vis (E := E₁ ⊕ₑ E₂) (.inl q)) (funext ih)

end

end ITree

@[expose] public section

/-- Lightweight stream handle replacing `libspecr::DynWrite` trait objects. -/
inductive DynWrite where
  | Stdout
  | Stderr
  deriving Repr, BEq, DecidableEq, Ord, Inhabited

/-- Distribution specification for uniformly sampling integers (`libspecr::IntDistribution`). -/
structure IntDistribution where
  start : Int
  «end» : Int
  divisor : Int
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Finite catalog of nondeterministic choice domains keeping `MiniRustSig` in `Type 0`. -/
inductive ChoiceType (Prov : Type) : Type where
  | int
  | optProv

@[reducible]
def ChoiceType.Carrier {Prov : Type} : ChoiceType Prov → Type
  | .int => Int
  | .optProv => Option Prov

@[reducible]
def ChoiceType.Distr {Prov : Type} : ChoiceType Prov → Type
  | .int => IntDistribution
  | .optProv => Unit

/-- Request type for pure-except-panic computations (`panic!`, `assert!`, `unwrap`, `a[b]`). -/
inductive PanicReq : Type where
  | panic (msg : String)
  deriving Repr, BEq, DecidableEq

def PanicResp : PanicReq → Type
  | .panic _ => Empty

def PanicSig : EffectSig := ⟨PanicReq, PanicResp⟩

/-- Request type for full MiniRust computations parameterized by provenance type `Prov`. -/
inductive MiniRustReq (Prov : Type) : Type where
  | panic (msg : String)
  | write (stream : DynWrite) (text : String)
  | pick (dom : ChoiceType Prov) (distr : Option dom.Distr) (pred : dom.Carrier → Bool)
  | predict (dom : ChoiceType Prov) (pred : dom.Carrier → Bool)

@[reducible]
def MiniRustResp (Prov : Type) : MiniRustReq Prov → Type
  | .panic _ => Empty
  | .write _ _ => Unit
  | .pick dom _ pred => { x : dom.Carrier // pred x = true }
  | .predict dom pred => { x : dom.Carrier // pred x = true }

def MiniRustSig (Prov : Type) : EffectSig :=
  ⟨MiniRustReq Prov, MiniRustResp Prov⟩

/-- Full MiniRust interaction tree parameterized by provenance type `Prov`. -/
abbrev SpecTree (Prov : Type) := ITree (MiniRustSig Prov)

/-- Typeclass witnessing that an effect signature supports `panic` events. -/
class HasPanic (E : EffectSig) where
  mkPanic : String → E.Req
  elimPanicResp : ∀ {msg}, E.Resp (mkPanic msg) → Empty

instance (priority := low) {E : EffectSig} [HasPanic E] {α : Type} : Inhabited (ITree E α) where
  default := .vis (HasPanic.mkPanic "inhabited") (fun r => Empty.elim (HasPanic.elimPanicResp r))

instance : HasPanic PanicSig where
  mkPanic := PanicReq.panic
  elimPanicResp r := r

instance {Prov : Type} : HasPanic (MiniRustSig Prov) where
  mkPanic := MiniRustReq.panic
  elimPanicResp r := r

instance {E₁ E₂ : EffectSig} [HasPanic E₁] : HasPanic (E₁ ⊕ₑ E₂) where
  mkPanic msg := .inl (HasPanic.mkPanic msg)
  elimPanicResp r := HasPanic.elimPanicResp r

/-- Lift any `PanicSig` computation into any effect signature with `[HasPanic E]`. -/
def ITree.liftPanic {E : EffectSig} [HasPanic E] {α : Type} : ITree PanicSig α → ITree E α
  | .ret a => .ret a
  | .vis (.panic msg) _ =>
    .vis (HasPanic.mkPanic msg) (fun r => Empty.elim (HasPanic.elimPanicResp r))

end

public section

theorem ITree.inl_liftPanic {E₁ E₂ : EffectSig} [HasPanic E₁] {α : Type}
    (t : ITree PanicSig α) :
    (ITree.liftPanic (E := E₁) t).inl (E₂ := E₂) = ITree.liftPanic (E := E₁ ⊕ₑ E₂) t := by
  cases t with
  | ret _ => rfl
  | vis q _ =>
    cases q with
    | panic msg =>
      dsimp [ITree.liftPanic, ITree.inl, HasPanic.mkPanic]
      exact congrArg (ITree.vis (E := E₁ ⊕ₑ E₂) (.inl (HasPanic.mkPanic msg)))
        (funext fun r => Empty.elim (HasPanic.elimPanicResp r))

end

@[expose] public section

instance {E : EffectSig} [HasPanic E] : MonadLift (ITree PanicSig) (ITree E) where
  monadLift := ITree.liftPanic

instance {Prov ε : Type} :
    MonadLift (ExceptT ε (ITree PanicSig)) (ExceptT ε (ITree (MiniRustSig Prov))) where
  monadLift m := ExceptT.mk (ITree.liftPanic m.run)

instance {E₁ E₂ : EffectSig} [HasPanic E₁] {ε : Type} :
    MonadLift (ExceptT ε (ITree PanicSig)) (ExceptT ε (ITree (E₁ ⊕ₑ E₂))) where
  monadLift m := ExceptT.mk (ITree.liftPanic m.run)

instance {Prov : Type} :
    MonadLift (OptionT (ITree PanicSig)) (OptionT (ITree (MiniRustSig Prov))) where
  monadLift m := OptionT.mk (ITree.liftPanic m.run)

/-- Emit a spec panic in `PanicSig` (auto-lifts into any `HasPanic` stack). -/
def specPanic {α : Type} (msg : String) : ITree PanicSig α :=
  .vis (.panic msg) Empty.elim

/-- Emit a spec panic directly in `ITree E α`. -/
def specPanicE {E : EffectSig} [HasPanic E] {α : Type} (msg : String) : ITree E α :=
  .vis (HasPanic.mkPanic msg) (fun r => Empty.elim (HasPanic.elimPanicResp r))

/-- Unwrap an `Option` in `PanicSig`, panicking on `none`. -/
def _root_.Option.unwrapM {α : Type} (o : Option α)
    (msg : String := "called `Option.unwrap` on `None`") : ITree PanicSig α :=
  match o with
  | some a => pure a
  | none => specPanic msg

/-- Runtime spec assertion (`assert!`). -/
def assertM (cond : Bool) (msg : String := "assertion failed") : ITree PanicSig Unit :=
  if cond then pure () else specPanic msg

/-- Emit a demonic `pick` event over `Int` using an `IntDistribution` and boolean predicate. -/
def pickInt {Prov : Type} (distr : IntDistribution) (pred : Int → Bool) : SpecTree Prov Int :=
  .vis (.pick .int (some distr) pred) (fun x => .ret x.val)

/-- Emit an angelic `predict` event over `Option Prov`. -/
def predictOptProv {Prov : Type} (pred : Option Prov → Bool) : SpecTree Prov (Option Prov) :=
  .vis (.predict .optProv pred) (fun x => .ret x.val)

/-- Emit a stream output event (`write!`). -/
def DynWrite.writeStr {Prov : Type} (stream : DynWrite) (text : String) : SpecTree Prov Unit :=
  .vis (.write stream text) (fun _ => .ret ())

/-- Execute a `PanicSig` tree without external effects (useful for `#eval` and `#guard`). -/
def runPanic {α : Type} : ITree PanicSig α → Except String α
  | .ret a => .ok a
  | .vis (.panic msg) _ => .error msg

instance {ε α : Type} [BEq ε] [BEq α] : BEq (Except ε α) where
  beq
    | .ok a, .ok b => a == b
    | .error e1, .error e2 => e1 == e2
    | _, _ => false

/-- Ceiling division on non-negative `Int` for `IntDistribution.sample`. -/
def divCeilNonneg (a d : Nat) : Nat :=
  (a + d - 1) / d

/-- Sample a value from an `IntDistribution` using Lean's pure `StdGen` PRNG. -/
def IntDistribution.sample (g : StdGen) (d : IntDistribution) : Except String (Int × StdGen) := do
  if d.start < 0 then
    throw "IntDistribution.sample: start must be non-negative"
  if d.divisor ≤ 0 then
    throw "IntDistribution.sample: divisor must be positive"
  if d.«end» ≤ 0 then
    throw "IntDistribution.sample: empty distribution (end <= 0)"
  let divNat := d.divisor.toNat
  let lo := divCeilNonneg d.start.toNat divNat
  let hi := divCeilNonneg d.«end».toNat divNat
  if !(lo < hi) then
    throw "IntDistribution.sample: empty distribution (start_ceil >= end_ceil)"
  let (q, g') := randNat g lo (hi - 1)
  return (Int.ofNat (q * divNat), g')

/-- Coinductive safety predicate directly over `SpecTree` single steps.
Panics are excluded (no constructor); `write` preserves safety; demonic `pick` requires
safety for all valid choices; angelic `predict` requires safety for at least one valid choice. -/
coinductive SafeSteps {Prov S ERes : Type}
    (step : S → SpecTree Prov (Except ERes S))
    (TermOk : ERes → Prop) :
    SpecTree Prov (Except ERes S) → Prop where
  | term (e : ERes) : TermOk e → SafeSteps step TermOk (.ret (.error e))
  | next (s' : S) : SafeSteps step TermOk (step s') → SafeSteps step TermOk (.ret (.ok s'))
  | write (st : DynWrite) (text : String) (k : Unit → SpecTree Prov (Except ERes S)) :
      SafeSteps step TermOk (k ()) → SafeSteps step TermOk (.vis (.write st text) k)
  | pick (dom : ChoiceType Prov) (distr : Option dom.Distr) (pred : dom.Carrier → Bool)
      (k : { x : dom.Carrier // pred x = true } → SpecTree Prov (Except ERes S)) :
      (∀ x, SafeSteps step TermOk (k x)) →
      SafeSteps step TermOk (.vis (.pick dom distr pred) k)
  | predict (dom : ChoiceType Prov) (pred : dom.Carrier → Bool)
      (k : { x : dom.Carrier // pred x = true } → SpecTree Prov (Except ERes S)) :
      (∃ x, SafeSteps step TermOk (k x)) →
      SafeSteps step TermOk (.vis (.predict dom pred) k)

/-- I/O-tracking coinductive safety predicate over `SpecTree`: tracks accumulated `.Stdout` and
`.Stderr` strings across `.write` events and checks `TermOk e out err` upon termination. -/
coinductive SafeStepsIO {Prov S ERes : Type}
    (step : S → SpecTree Prov (Except ERes S))
    (TermOk : ERes → String → String → Prop) :
    String → String → SpecTree Prov (Except ERes S) → Prop where
  | term (e : ERes) (out err : String) :
      TermOk e out err → SafeStepsIO step TermOk out err (.ret (.error e))
  | next (s' : S) (out err : String) :
      SafeStepsIO step TermOk out err (step s') → SafeStepsIO step TermOk out err (.ret (.ok s'))
  | write (st : DynWrite) (text out err : String)
      (k : Unit → SpecTree Prov (Except ERes S)) :
      SafeStepsIO step TermOk
        (match st with | .Stdout => out ++ text | .Stderr => out)
        (match st with | .Stdout => err | .Stderr => err ++ text)
        (k ()) →
      SafeStepsIO step TermOk out err (.vis (.write st text) k)
  | pick (dom : ChoiceType Prov) (distr : Option dom.Distr) (pred : dom.Carrier → Bool)
      (out err : String)
      (k : { x : dom.Carrier // pred x = true } → SpecTree Prov (Except ERes S)) :
      (∀ x, SafeStepsIO step TermOk out err (k x)) →
      SafeStepsIO step TermOk out err (.vis (.pick dom distr pred) k)
  | predict (dom : ChoiceType Prov) (pred : dom.Carrier → Bool)
      (out err : String)
      (k : { x : dom.Carrier // pred x = true } → SpecTree Prov (Except ERes S)) :
      (∃ x, SafeStepsIO step TermOk out err (k x)) →
      SafeStepsIO step TermOk out err (.vis (.predict dom pred) k)

end

public section

theorem SafeStepsIO.congr_step {Prov S ERes : Type}
    {step₁ step₂ : S → SpecTree Prov (Except ERes S)}
    {TermOk : ERes → String → String → Prop}
    (h : ∀ s, step₁ s = step₂ s) (out err : String) (t : SpecTree Prov (Except ERes S)) :
    SafeStepsIO step₁ TermOk out err t ↔ SafeStepsIO step₂ TermOk out err t := by
  have heq : step₁ = step₂ := funext h
  rw [heq]

theorem SafeStepsIO.toSafeSteps {Prov S ERes : Type}
    {step : S → SpecTree Prov (Except ERes S)} {TermOk : ERes → Prop}
    {out err : String} {t : SpecTree Prov (Except ERes S)}
    (h : SafeStepsIO step (fun e _ _ => TermOk e) out err t) :
    SafeSteps step TermOk t := by
  refine SafeSteps.coinduct step TermOk
    (fun u => ∃ out' err', SafeStepsIO step (fun e _ _ => TermOk e) out' err' u)
    (?_) t ⟨out, err, h⟩
  rintro u ⟨out', err', hu⟩
  cases hu with
  | term e _ _ hok => exact Or.inl ⟨e, hok, rfl⟩
  | next s' _ _ hs' => exact Or.inr (Or.inl ⟨s', ⟨out', err', hs'⟩, rfl⟩)
  | write st text _ _ k hk => exact Or.inr (Or.inr (Or.inl ⟨st, text, k, ⟨_, _, hk⟩, rfl⟩))
  | pick dom distr pred _ _ k hk =>
    exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨dom, distr, pred, k, fun x => ⟨out', err', hk x⟩, rfl⟩)))
  | predict dom pred _ _ k hk =>
    rcases hk with ⟨x, hx⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨dom, pred, k, ⟨x, out', err', hx⟩, rfl⟩)))

end

@[expose] public section

/-- Whole-program coinductive safety starting from machine state `s0`. -/
def SafeRun {Prov S ERes : Type}
    (step : S → SpecTree Prov (Except ERes S))
    (TermOk : ERes → Prop) (s0 : S) : Prop :=
  SafeSteps step TermOk (step s0)

end

public section

theorem SafeSteps.congr_step {Prov S ERes : Type}
    {step₁ step₂ : S → SpecTree Prov (Except ERes S)} {TermOk : ERes → Prop}
    (h : ∀ s, step₁ s = step₂ s) (t : SpecTree Prov (Except ERes S)) :
    SafeSteps step₁ TermOk t ↔ SafeSteps step₂ TermOk t := by
  have heq : step₁ = step₂ := funext h
  rw [heq]

theorem SafeRun.congr_step {Prov S ERes : Type}
    {step₁ step₂ : S → SpecTree Prov (Except ERes S)} {TermOk : ERes → Prop}
    (h : ∀ s, step₁ s = step₂ s) (s0 : S) :
    SafeRun step₁ TermOk s0 ↔ SafeRun step₂ TermOk s0 := by
  unfold SafeRun
  rw [SafeSteps.congr_step h, h s0]

private example :
    (let t : ITree PanicSig Nat := do
       let a ← _root_.Option.unwrapM (some 40)
       assertM (a > 10)
       return a + 2
     runPanic t == .ok 42) = true := by decide

private example :
    (let t : ITree PanicSig Nat := _root_.Option.unwrapM none "missing"
     runPanic t == .error "missing") = true := by decide

end

end Specr
