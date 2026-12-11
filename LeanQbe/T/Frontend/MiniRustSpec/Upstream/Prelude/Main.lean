/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.Upstream.Specr.Collections

set_option autoImplicit false

namespace MiniRust

open Specr

@[expose] public section

/-- Offset within an allocation or type (`spec/prelude/main.md`). -/
abbrev Offset := Size

/-- Reason why execution halted (`TerminationInfo`). -/
inductive TerminationInfo where
  | Ub (msg : String)
  | MachineStop
  | Abort
  | IllFormed (msg : String)
  | Deadlock
  | MemoryLeak
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Monadic stack for pure-except-panic computations. -/
abbrev PanicM := ITree PanicSig

/-- Monadic stack for fallible (`Option`) computations in effect `E`. -/
abbrev OptionM (E : EffectSig) := OptionT (ITree E)

/-- Monadic stack for deterministic Spec `Result<T>` computations in effect `E`. -/
abbrev ResultM (E : EffectSig) := ExceptT TerminationInfo (ITree E)

/-- Monadic stack for deterministic Spec `Result<T>` that only panics (`PanicSig`). -/
abbrev ResultPanicM := ResultM PanicSig

/-- Monadic stack for full non-deterministic `NdResult<T>` parameterized by provenance `Prov`. -/
abbrev NdResultM (Prov : Type) := ExceptT TerminationInfo (SpecTree Prov)

instance {E : EffectSig} {α : Type} : Inhabited (OptionM E α) where
  default := OptionT.mk (.ret none)

instance {E : EffectSig} {α : Type} : Inhabited (ResultM E α) where
  default := ExceptT.mk (.ret (.error default))

/-- Total diagnostic tag for `TerminationInfo` (avoiding `partial` `Std.Format.be` via `reprStr`
so all operational transitions satisfy `--strict-std3`). -/
def TerminationInfo.summary : TerminationInfo → String
  | .Ub msg => "Ub(" ++ msg ++ ")"
  | .MachineStop => "MachineStop"
  | .Abort => "Abort"
  | .IllFormed msg => "IllFormed(" ++ msg ++ ")"
  | .Deadlock => "Deadlock"
  | .MemoryLeak => "MemoryLeak"

/-- Unwrap a `ResultM` computation into `ITree E`, panicking if it terminated with
`TerminationInfo`. -/
def ResultM.unwrapM {E : EffectSig} [HasPanic E] {α : Type} (r : ResultM E α) : ITree E α := do
  match ← r.run with
  | .ok a => pure a
  | .error err => specPanicE ("Result::unwrap failed: " ++ err.summary)

/-- Test whether a `ResultM` computation returned `.ok`, discarding any `TerminationInfo`. -/
def ResultM.isOk {E : EffectSig} {α : Type} (r : ResultM E α) : ITree E Bool := do
  match ← r.run with
  | .ok _ => pure true
  | .error _ => pure false

/-- Unwrap a `ResultPanicM` computation into `PanicM`. -/
@[inline] def ResultPanicM.unwrapM {α : Type} (r : ResultPanicM α) : PanicM α :=
  ResultM.unwrapM r

/-- Test whether a `ResultPanicM` computation succeeded (`Result::is_ok`). -/
@[inline] def ResultPanicM.isOk {α : Type} (r : ResultPanicM α) : PanicM Bool :=
  ResultM.isOk r

@[inline] def throwUb {m : Type → Type} [MonadExceptOf TerminationInfo m] {α : Type}
    (msg : String) : m α :=
  throw (.Ub msg)

@[inline] def throwAbort {m : Type → Type} [MonadExceptOf TerminationInfo m] {α : Type} : m α :=
  throw .Abort

@[inline] def throwMachineStop {m : Type → Type} [MonadExceptOf TerminationInfo m] {α : Type} :
    m α :=
  throw .MachineStop

@[inline] def throwMemoryLeak {m : Type → Type} [MonadExceptOf TerminationInfo m] {α : Type} :
    m α :=
  throw .MemoryLeak

@[inline] def throwIllFormed {m : Type → Type} [MonadExceptOf TerminationInfo m] {α : Type}
    (msg : String) : m α :=
  throw (.IllFormed msg)

@[inline] def throwDeadlock {m : Type → Type} [MonadExceptOf TerminationInfo m] {α : Type} :
    m α :=
  throw .Deadlock

def ensureElseUb {m : Type → Type} [Monad m] [MonadExceptOf TerminationInfo m]
    (b : Bool) (msg : String) : m Unit :=
  if !b then throwUb msg else pure ()

def ensureWf {m : Type → Type} [Monad m] [MonadExceptOf TerminationInfo m]
    (b : Bool) (msg : String) : m Unit :=
  if !b then throwIllFormed msg else pure ()

end

end MiniRust
