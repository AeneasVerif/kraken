/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Curated `libspecr` Foundation for AeneasBelt-Convergent MiniRust (`MiniRustSpec.Specr`)

Minimal,
  zero-dependency Lean 4 curation of `minirust-lean/tcb/Specr/{ITree,Primitives,Collections}`:
- `EffectSig`, `ITree`, `PanicSig`, `MiniRustSig`, `SpecTree`, `IntDistribution`, `ChoiceType`,
  `HasPanic`, `specPanic`, `assertM`, `pickInt`, `predictOptProv`, and coinductive `SafeSteps`.
- `Signedness`, `Mutability`, `Endianness`, `Name`, `SpecInt`, `Size`, `Align`,
  `Endianness.encode`/`decode`.
- `SpecList`, `SpecMap` (canonical sorted association list).

Adaptations from upstream `minirust-lean/tcb/Specr/`:
1. Wrapped in Lean 4 module system (`module` / `@[expose] public section`) under
   `LeanQbe.T.Frontend.MiniRustSpec.Specr`.
2. Omitted `Json` codecs and PRNG `IntDistribution.sample` (not needed for compiler soundness).
3. All operational definitions, types, and `SafeSteps` constructors are preserved verbatim.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.MiniRustSpec.Specr

@[expose] public section

/-! ## 1. Universe-Safe Interaction Trees (`ITree`, `PanicSig`, `MiniRustSig`) -/

/-- A small effect signature whose requests and responses live strictly in `Type 0`. -/
structure EffectSig where
  Req : Type
  Resp : Req → Type

/-- Finite inductive Interaction Tree indexed by an `EffectSig`. -/
inductive ITree (E : EffectSig) (R : Type) : Type where
  | ret (r : R)
  | vis (q : E.Req) (k : E.Resp q → ITree E R)

namespace ITree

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

end ITree

/-- Lightweight stream handle replacing `libspecr::DynWrite`. -/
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

/-- Request type for pure-except-panic computations (`panic!`, `assert!`, `unwrap`). -/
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

instance : HasPanic PanicSig where
  mkPanic := PanicReq.panic
  elimPanicResp r := r

instance {Prov : Type} : HasPanic (MiniRustSig Prov) where
  mkPanic := MiniRustReq.panic
  elimPanicResp r := r

/-- Lift any `PanicSig` computation into any effect signature with `[HasPanic E]`. -/
def ITree.liftPanic {E : EffectSig} [HasPanic E] {α : Type} : ITree PanicSig α → ITree E α
  | .ret a => .ret a
  | .vis (.panic msg) _ =>
    .vis (HasPanic.mkPanic msg) (fun r => Empty.elim (HasPanic.elimPanicResp r))

instance {E : EffectSig} [HasPanic E] : MonadLift (ITree PanicSig) (ITree E) where
  monadLift := ITree.liftPanic

instance {Prov ε : Type} :
    MonadLift (ExceptT ε (ITree PanicSig)) (ExceptT ε (ITree (MiniRustSig Prov))) where
  monadLift m := ExceptT.mk (ITree.liftPanic m.run)

instance {Prov : Type} :
    MonadLift (OptionT (ITree PanicSig)) (OptionT (ITree (MiniRustSig Prov))) where
  monadLift m := OptionT.mk (ITree.liftPanic m.run)

/-- Emit a spec panic in `PanicSig`. -/
def specPanic {α : Type} (msg : String) : ITree PanicSig α :=
  .vis (.panic msg) Empty.elim

/-- Emit a spec panic directly in `ITree E α`. -/
def specPanicE {E : EffectSig} [HasPanic E] {α : Type} (msg : String) : ITree E α :=
  .vis (HasPanic.mkPanic msg) (fun r => Empty.elim (HasPanic.elimPanicResp r))

/-- Unwrap an `Option` in `PanicSig`, panicking on `none`. -/
def unwrapOptM {α : Type} (o : Option α)
    (msg : String := "called `Option.unwrap` on `None`") : ITree PanicSig α :=
  match o with
  | some a => pure a
  | none => specPanic msg

/-- Runtime spec assertion (`assert!`). -/
def assertM (cond : Bool) (msg : String := "assertion failed") : ITree PanicSig Unit :=
  if cond then pure () else specPanic msg

/-- Emit a demonic `pick` event over `Int`. -/
def pickInt {Prov : Type} (distr : IntDistribution) (pred : Int → Bool) : SpecTree Prov Int :=
  .vis (.pick .int (some distr) pred) (fun x => .ret x.val)

/-- Emit an angelic `predict` event over `Option Prov`. -/
def predictOptProv {Prov : Type} (pred : Option Prov → Bool) : SpecTree Prov (Option Prov) :=
  .vis (.predict .optProv pred) (fun x => .ret x.val)

/-- Execute a `PanicSig` tree without external effects (useful for `#guard`). -/
def runPanic {α : Type} : ITree PanicSig α → Except String α
  | .ret a => .ok a
  | .vis (.panic msg) _ => .error msg

/-- Weakest-precondition interpretation of a single `SpecTree Prov` step:
- `.ret r` ↦ `Q r`
- `.vis (.panic _) _` ↦ `False`
- `.vis (.write _ _) k` ↦ `wp Q (k ())`
- `.vis (.pick _ _ _) k` ↦ `∀ x, wp Q (k x)` (demonic)
- `.vis (.predict _ _) k` ↦ `∃ x, wp Q (k x)` (angelic). -/
def SpecTree.wp {Prov R : Type} (Q : R → Prop) : SpecTree Prov R → Prop
  | .ret r => Q r
  | .vis (.panic _) _ => False
  | .vis (.write _ _) k => SpecTree.wp Q (k ())
  | .vis (.pick _ _ _) k => ∀ x, SpecTree.wp Q (k x)
  | .vis (.predict _ _) k => ∃ x, SpecTree.wp Q (k x)

/-- Coinductive safety predicate directly over `SpecTree` single steps (verbatim from
`minirust-lean/tcb/Specr/ITree.lean`). -/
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

/-- Whole-program coinductive safety starting from machine state `s0`. -/
def SafeRun {Prov S ERes : Type}
    (step : S → SpecTree Prov (Except ERes S))
    (TermOk : ERes → Prop) (s0 : S) : Prop :=
  SafeSteps step TermOk (step s0)

/-! ## 2. Primitives (`Signedness`, `Mutability`, `Endianness`, `Name`, `Size`, `Align`) -/

inductive Signedness where
  | Signed
  | Unsigned
  deriving Repr, BEq, DecidableEq, Ord, Hashable, Inhabited

inductive Mutability where
  | Mutable
  | Immutable
  deriving Repr, BEq, DecidableEq, Ord, Hashable, Inhabited

inductive Endianness where
  | LittleEndian
  | BigEndian
  deriving Repr, BEq, DecidableEq, Ord, Hashable, Inhabited

/-- Wrapper type for names of any kind (`libspecr::Name`). -/
structure Name where
  raw : UInt32
  deriving Repr, BEq, DecidableEq, Ord, Hashable, Inhabited

namespace SpecInt

@[inline] def tdiv (a b : Int) : Int := Int.tdiv a b
@[inline] def tmod (a b : Int) : Int := Int.tmod a b

def isPowerOfTwo (a : Int) : Bool :=
  if a ≤ 0 then false
  else
    let n := a.toNat
    n > 0 && (n &&& (n - 1)) == 0

def natBitLen (n : Nat) : Nat :=
  if n == 0 then 0 else n.log2 + 1

@[inline] def bitNot (a : Int) : Int := -a - 1

def bitAnd (a b : Int) : Int :=
  let w := max (natBitLen a.natAbs) (natBitLen b.natAbs) + 2
  let m : Int := Int.ofNat (2 ^ w)
  let lo := Nat.land (Int.emod a m).toNat (Int.emod b m).toNat
  if a < 0 && b < 0 then Int.ofNat lo - m else Int.ofNat lo

def bitOr (a b : Int) : Int :=
  let w := max (natBitLen a.natAbs) (natBitLen b.natAbs) + 2
  let m : Int := Int.ofNat (2 ^ w)
  let lo := Nat.lor (Int.emod a m).toNat (Int.emod b m).toNat
  if a < 0 || b < 0 then Int.ofNat lo - m else Int.ofNat lo

def bitXor (a b : Int) : Int :=
  let w := max (natBitLen a.natAbs) (natBitLen b.natAbs) + 2
  let m : Int := Int.ofNat (2 ^ w)
  let lo := Nat.xor (Int.emod a m).toNat (Int.emod b m).toNat
  if (a < 0) != (b < 0) then Int.ofNat lo - m else Int.ofNat lo

@[inline] def shlNat (a : Int) (b : Nat) : Int := a * (2 ^ b : Int)
@[inline] def shrNat (a : Int) (b : Nat) : Int := Int.fdiv a (2 ^ b : Int)

end SpecInt

/-- Non-negative number of bytes (`libspecr::Size`, without proof fields). -/
structure Size where
  raw : Nat
  deriving Repr, BEq, DecidableEq, Ord, Hashable, Inhabited

/-- Alignment in bytes as a power of two `2^log2` (`libspecr::Align`). -/
structure Align where
  log2 : Nat
  deriving Repr, BEq, DecidableEq, Ord, Hashable, Inhabited

instance : LT Size := ⟨fun a b => a.raw < b.raw⟩
instance : LE Size := ⟨fun a b => a.raw ≤ b.raw⟩
instance (a b : Size) : Decidable (a < b) := inferInstanceAs (Decidable (a.raw < b.raw))
instance (a b : Size) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.raw ≤ b.raw))
instance : Min Size := ⟨fun a b => if a ≤ b then a else b⟩
instance : Max Size := ⟨fun a b => if a ≤ b then b else a⟩

instance : LT Align := ⟨fun a b => a.log2 < b.log2⟩
instance : LE Align := ⟨fun a b => a.log2 ≤ b.log2⟩
instance (a b : Align) : Decidable (a < b) := inferInstanceAs (Decidable (a.log2 < b.log2))
instance (a b : Align) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.log2 ≤ b.log2))
instance : Min Align := ⟨fun a b => if a ≤ b then a else b⟩
instance : Max Align := ⟨fun a b => if a ≤ b then b else a⟩

namespace Align

def ONE : Align := ⟨0⟩
@[inline] def bytesNat (a : Align) : Nat := 2 ^ a.log2
@[inline] def bytes (a : Align) : Int := Int.ofNat a.bytesNat

def fromBytes (bytes : Int) : Option Align :=
  if SpecInt.isPowerOfTwo bytes then some ⟨bytes.toNat.log2⟩ else none

def fromBytesConst (bytes : Nat) : Option Align :=
  if bytes > 0 && (bytes &&& (bytes - 1)) == 0 then some ⟨bytes.log2⟩ else none

@[inline] def isAligned (self : Align) (addr : Int) : Bool :=
  Int.emod addr self.bytes == 0

end Align

namespace Size

def ZERO : Size := ⟨0⟩

def fromBytes (bytes : Int) : Option Size :=
  if bytes < 0 then none else some ⟨bytes.toNat⟩

@[inline] def fromBytesConst (bytes : Nat) : Size := ⟨bytes⟩
@[inline] def bytesNat (s : Size) : Nat := s.raw
@[inline] def bytes (s : Size) : Int := Int.ofNat s.raw
@[inline] def bits (s : Size) : Int := Int.ofNat (s.raw * 8)
@[inline] def isZero (s : Size) : Bool := s.raw == 0

def alignTo (s : Size) (a : Align) : Size :=
  let ab := a.bytesNat
  ⟨((s.raw + ab - 1) / ab) * ab⟩

def mulM (s : Size) (rhs : Int) : ITree PanicSig Size :=
  unwrapOptM (Size.fromBytes (s.bytes * rhs)) "Size.mul: negative size"

@[inline] def mulNat (s : Size) (rhs : Nat) : Size := ⟨s.raw * rhs⟩

instance : HAdd Size Size Size where
  hAdd a b := ⟨a.raw + b.raw⟩

end Size

namespace SpecInt

/-- Pure `bring_in_bounds` matching `libspecr::Int::bring_in_bounds`. -/
def bringInBounds (x : Int) (signed : Signedness) (size : Size) : Int :=
  if size.isZero then 0
  else
    let m : Int := Int.ofNat (2 ^ (size.raw * 8))
    let rem := Int.emod x m
    match signed with
    | .Unsigned => rem
    | .Signed =>
      let half : Int := Int.ofNat (2 ^ (size.raw * 8 - 1))
      if rem >= half then rem - m else rem

/-- Pure `in_bounds` usable inside `pick` predicates and `Target.validSize`. -/
def inBounds (x : Int) (signed : Signedness) (size : Size) : Bool :=
  !size.isZero && x == bringInBounds x signed size

end SpecInt

namespace Endianness

/-- Decode two's-complement or unsigned bytes according to endianness. -/
def decode (self : Endianness) (signed : Signedness) (bytes : List UInt8) :
    ITree PanicSig Int := do
  let ordered := match self with
    | .LittleEndian => bytes.reverse
    | .BigEndian => bytes
  let first ← unwrapOptM ordered.head? "Endianness.decode: empty byte list"
  let init : Int := match signed with
    | .Signed =>
      let n := first.toNat
      if n >= 128 then Int.ofNat n - 256 else Int.ofNat n
    | .Unsigned => Int.ofNat first.toNat
  return ordered.tail.foldl (fun acc b => acc * 256 + Int.ofNat b.toNat) init

/-- Encode an integer to bytes according to endianness. -/
def encode (self : Endianness) (signed : Signedness) (size : Size) (x : Int) :
    Option (List UInt8) :=
  if !SpecInt.inBounds x signed size then
    none
  else
    let m : Int := Int.ofNat (2 ^ (size.raw * 8))
    let x' := if x < 0 then x + m else x
    let nBytes := size.raw
    let beBytes := (List.range nBytes).reverse.map fun j =>
      let byteNat := (Int.emod (SpecInt.shrNat x' (j * 8)) 256).toNat
      UInt8.ofNat byteNat
    some (match self with
      | .LittleEndian => beBytes.reverse
      | .BigEndian => beBytes)

end Endianness

/-! ## 3. Proof-Free Canonical Collections (`SpecList`, `SpecMap`) -/

abbrev SpecList (T : Type) := List T

namespace SpecList

@[inline] def empty {T : Type} : SpecList T := []
@[inline] def len {T : Type} (l : SpecList T) : Int := Int.ofNat l.length

def get? {T : Type} (l : SpecList T) (i : Int) : Option T :=
  if i < 0 then none else l[i.toNat]?

def indexAtM {T : Type} (l : SpecList T) (i : Int) : ITree PanicSig T := do
  assertM (i ≥ 0) "List::index_at: negative index"
  unwrapOptM l[i.toNat]? "List::index_at: index out of bounds"

def setM {T : Type} (l : SpecList T) (i : Int) (v : T) : ITree PanicSig (SpecList T) := do
  let _ ← l.indexAtM i
  return l.set i.toNat v

def push {T : Type} (l : SpecList T) (t : T) : SpecList T := l ++ [t]

def subsliceWithLengthM {T : Type} (l : SpecList T) (start len : Int) :
    ITree PanicSig (SpecList T) := do
  assertM (start ≥ 0 && len ≥ 0) "List::subslice_with_length: negative start or length"
  let s := start.toNat
  let n := len.toNat
  assertM (s + n ≤ l.length) "List::subslice_with_length: slice out of bounds"
  return (l.drop s).take n

def writeSubsliceAtIndexM {T : Type} (l : SpecList T) (start : Int) (src : SpecList T) :
    ITree PanicSig (SpecList T) := do
  assertM (start ≥ 0) "List::write_subslice_at_index: negative start"
  let s := start.toNat
  let e := s + src.length
  assertM (e ≤ l.length) "List::write_subslice_at_index: out of range"
  return l.take s ++ src ++ l.drop e

def mapWithIdx {T O : Type} (l : SpecList T) (f : Int → T → O) : SpecList O :=
  l.mapIdx (fun idx x => f (Int.ofNat idx) x)

def foldWithIdx {T A : Type} (l : SpecList T) (init : A) (f : A → Int → T → A) : A :=
  let (_, res) := l.foldl (fun (idx, acc) x => (idx + 1, f acc idx x)) (0, init)
  res

end SpecList

instance {α β : Type} [Ord α] [Ord β] : Ord (α × β) := lexOrd
instance : Ord Unit where compare _ _ := .eq

/-- Canonical key-sorted association map without proof fields. -/
structure SpecMap (K V : Type) where
  entries : List (K × V)
  deriving Repr, BEq

instance {K V : Type} : Inhabited (SpecMap K V) := ⟨⟨[]⟩⟩

namespace SpecMap

def empty {K V : Type} : SpecMap K V := ⟨[]⟩

def get {K V : Type} [Ord K] (m : SpecMap K V) (k : K) : Option V :=
  match m.entries.find? (fun (ek, _) => compare ek k == .eq) with
  | some (_, v) => some v
  | none => none

def indexAtM {K V : Type} [Ord K] (m : SpecMap K V) (k : K) : ITree PanicSig V :=
  unwrapOptM (m.get k) "Map::index_at: missing key"

def containsKey {K V : Type} [Ord K] (m : SpecMap K V) (k : K) : Bool :=
  (m.get k).isSome

def insertSorted {K V : Type} [Ord K] (k : K) (v : V) :
    List (K × V) → Option V × List (K × V)
  | [] => (none, [(k, v)])
  | (ek, ev) :: rest =>
    match compare k ek with
    | .lt => (none, (k, v) :: (ek, ev) :: rest)
    | .eq => (some ev, (k, v) :: rest)
    | .gt =>
      let (prev, rest') := insertSorted k v rest
      (prev, (ek, ev) :: rest')

def insert {K V : Type} [Ord K] (m : SpecMap K V) (k : K) (v : V) :
    Option V × SpecMap K V :=
  let (prev, entries') := insertSorted k v m.entries
  (prev, ⟨entries'⟩)

def insertOnly {K V : Type} [Ord K] (m : SpecMap K V) (k : K) (v : V) : SpecMap K V :=
  (m.insert k v).2

def removeSorted {K V : Type} [Ord K] (k : K) :
    List (K × V) → Option V × List (K × V)
  | [] => (none, [])
  | (ek, ev) :: rest =>
    match compare k ek with
    | .lt => (none, (ek, ev) :: rest)
    | .eq => (some ev, rest)
    | .gt =>
      let (prev, rest') := removeSorted k rest
      (prev, (ek, ev) :: rest')

def remove {K V : Type} [Ord K] (m : SpecMap K V) (k : K) : Option V × SpecMap K V :=
  let (prev, entries') := removeSorted k m.entries
  (prev, ⟨entries'⟩)

def ofList {K V : Type} [Ord K] (l : List (K × V)) : SpecMap K V :=
  l.foldl (fun acc (k, v) => acc.insertOnly k v) empty

end SpecMap

end

/-! ## 4. Foundational `SpecTree` Lemmas -/

public section

theorem SpecTree.wp_mono {Prov R : Type} {Q Q' : R → Prop}
    (hQ : ∀ r, Q r → Q' r) :
    ∀ {t : SpecTree Prov R}, SpecTree.wp Q t → SpecTree.wp Q' t
  | .ret _, h => hQ _ h
  | .vis (.panic _) _, h => False.elim h
  | .vis (.write _ _) k, h => SpecTree.wp_mono hQ (t := k ()) h
  | .vis (.pick _ _ _) k, h => fun x => SpecTree.wp_mono hQ (t := k x) (h x)
  | .vis (.predict _ _) k, ⟨x, hx⟩ => ⟨x, SpecTree.wp_mono hQ (t := k x) hx⟩

theorem SpecTree.wp_bind {Prov A B : Type} {Q : B → Prop} {f : A → SpecTree Prov B} :
    ∀ {t : SpecTree Prov A},
      SpecTree.wp (fun a => SpecTree.wp Q (f a)) t → SpecTree.wp Q (ITree.bind t f)
  | .ret _, h => h
  | .vis (.panic _) _, h => False.elim h
  | .vis (.write _ _) k, h => SpecTree.wp_bind (t := k ()) h
  | .vis (.pick _ _ _) k, h => fun x => SpecTree.wp_bind (t := k x) (h x)
  | .vis (.predict _ _) k, ⟨x, hx⟩ => ⟨x, SpecTree.wp_bind (t := k x) hx⟩

end

end LeanQbe.T.Frontend.MiniRustSpec.Specr
