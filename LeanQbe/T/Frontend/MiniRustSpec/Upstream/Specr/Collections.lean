/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.Upstream.Specr.Primitives

set_option autoImplicit false

namespace Specr

@[expose] public section

/-- `SpecList` is an `abbrev` for Lean's `List` so the kernel accepts it inside nested
inductives. -/
abbrev SpecList (T : Type) := List T

namespace SpecList

@[inline] def empty {T : Type} : SpecList T := []

@[inline] def len {T : Type} (l : SpecList T) : Int := Int.ofNat l.length

@[inline] def first {T : Type} (l : SpecList T) : Option T := l.head?

@[inline] def last {T : Type} (l : SpecList T) : Option T := l.getLast?

/-- Pure index lookup returning `none` if `i < 0` or `i ≥ l.length` (usable in `pick`
predicates). -/
def get? {T : Type} (l : SpecList T) (i : Int) : Option T :=
  if i < 0 then none else l[i.toNat]?

/-- Monadic `List::get`, panicking if `i < 0`. -/
def getM {T : Type} (l : SpecList T) (i : Int) : ITree PanicSig (Option T) := do
  assertM (i ≥ 0) "List::get: negative index"
  return l[i.toNat]?

/-- Monadic `List::index_at` (`a[b]`), panicking if out of bounds. -/
def indexAtM {T : Type} (l : SpecList T) (i : Int) : ITree PanicSig T := do
  assertM (i ≥ 0) "List::index_at: negative index"
  l[i.toNat]?.unwrapM "List::index_at: index out of bounds"

/-- Monadic `List::mutate_at` returning `(output, updatedList)`. -/
def mutateAtM {m : Type → Type} [Monad m] [MonadLiftT (ITree PanicSig) m] {T O : Type}
    (l : SpecList T) (i : Int) (f : T → m (O × T)) : m (O × SpecList T) := do
  let cur ← liftM (l.indexAtM i)
  let (out, nextVal) ← f cur
  return (out, l.set i.toNat nextVal)

/-- Monadic `List::set`, panicking if out of bounds. -/
def setM {T : Type} (l : SpecList T) (i : Int) (v : T) : ITree PanicSig (SpecList T) := do
  let (_, l') ← l.mutateAtM i (fun _ => pure ((), v))
  return l'

def push {T : Type} (l : SpecList T) (t : T) : SpecList T := l ++ [t]

def pop {T : Type} (l : SpecList T) : Option T × SpecList T :=
  match l.getLast? with
  | none => (none, l)
  | some lastVal => (some lastVal, l.dropLast)

def pushFront {T : Type} (l : SpecList T) (t : T) : SpecList T := t :: l

def popFront {T : Type} (l : SpecList T) : Option T × SpecList T :=
  match l with
  | [] => (none, [])
  | h :: t => (some h, t)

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

def insertByKey {T K : Type} [Ord K] (f : T → K) (x : T) : List T → List T
  | [] => [x]
  | y :: ys => if compare (f x) (f y) == .gt then y :: insertByKey f x ys else x :: y :: ys

def sortByKey {T K : Type} [Ord K] (l : SpecList T) (f : T → K) : SpecList T :=
  l.foldr (insertByKey f) []

def mapWithIdx {T O : Type} (l : SpecList T) (f : Int → T → O) : SpecList O :=
  l.mapIdx (fun idx x => f (Int.ofNat idx) x)

def foldWithIdx {T A : Type} (l : SpecList T) (init : A) (f : A → Int → T → A) : A :=
  let (_, res) := l.foldl (fun (idx, acc) x => (idx + 1, f acc idx x)) (0, init)
  res

def fromElemM {T : Type} (elem : T) (n : Int) : ITree PanicSig (SpecList T) := do
  assertM (n ≥ 0) "List::from_elem: negative count"
  return List.replicate n.toNat elem

/-- Map a monadic function over list elements while threading mutable state left-to-right. -/
def mapStateM {m : Type → Type} [Monad m] {S A B : Type}
    (l : SpecList A) (s : S) (f : A → S → m (B × S)) : m (SpecList B × S) :=
  match l with
  | [] => pure ([], s)
  | a :: rest => do
    let (b, s1) ← f a s
    let (bs, s2) ← mapStateM rest s1 f
    pure (b :: bs, s2)

end SpecList

instance {α β : Type} [Ord α] [Ord β] : Ord (α × β) := lexOrd
instance : Ord Unit where compare _ _ := .eq

/-- Canonical key-sorted association map without proof fields, compatible with nested inductives. -/
structure SpecMap (K V : Type) where
  entries : List (K × V)
  deriving Repr, BEq

instance {K V : Type} : Inhabited (SpecMap K V) := ⟨⟨[]⟩⟩

instance {K V : Type} [Ord K] [Ord V] : Ord (SpecMap K V) where
  compare a b := compare a.entries b.entries

namespace SpecMap

def empty {K V : Type} : SpecMap K V := ⟨[]⟩

def get {K V : Type} [Ord K] (m : SpecMap K V) (k : K) : Option V :=
  match m.entries.find? (fun (ek, _) => compare ek k == .eq) with
  | some (_, v) => some v
  | none => none

def indexAtM {K V : Type} [Ord K] (m : SpecMap K V) (k : K) : ITree PanicSig V :=
  (m.get k).unwrapM "Map::index_at: missing key"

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

def insert {K V : Type} [Ord K] (m : SpecMap K V) (k : K) (v : V) : Option V × SpecMap K V :=
  let (prev, entries') := insertSorted k v m.entries
  (prev, ⟨entries'⟩)

def insertOnly {K V : Type} [Ord K] (m : SpecMap K V) (k : K) (v : V) : SpecMap K V :=
  (m.insert k v).2

def tryInsert {K V : Type} [Ord K] (m : SpecMap K V) (k : K) (v : V) :
    Except Unit (SpecMap K V) :=
  if m.containsKey k then .error () else .ok (m.insertOnly k v)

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

@[inline] def keys {K V : Type} (m : SpecMap K V) : List K := m.entries.map Prod.fst
@[inline] def values {K V : Type} (m : SpecMap K V) : List V := m.entries.map Prod.snd
@[inline] def len {K V : Type} (m : SpecMap K V) : Int := Int.ofNat m.entries.length
@[inline] def isEmpty {K V : Type} (m : SpecMap K V) : Bool := m.entries.isEmpty

/-- Construct a canonical sorted `SpecMap`, returning `none` if duplicate keys are present. -/
def fromListChecked? {K V : Type} [Ord K] (pairs : List (K × V)) : Option (SpecMap K V) :=
  let sorted := (pairs.toArray.qsort (fun a b => compare a.1 b.1 == .lt)).toList
  let rec hasDup : List (K × V) → Bool
    | [] | [_] => false
    | (k1, _) :: (k2, v2) :: rest =>
      if compare k1 k2 == .eq then true else hasDup ((k2, v2) :: rest)
  if hasDup sorted then none else some ⟨sorted⟩

end SpecMap

end

public section

theorem list_find?_sizeOf_lt {α : Type} [SizeOf α]
    (p : α → Bool) : ∀ (xs : List α) {x : α}, xs.find? p = some x → sizeOf x < sizeOf xs
  | [], _, h => by simp at h
  | y :: ys, x, h => by
    simp only [List.find?] at h
    split at h
    · cases h; simp_wf; omega
    · have ih := list_find?_sizeOf_lt p ys h
      simp_wf; omega

theorem SpecMap.entries_sizeOf_lt {K V : Type} [SizeOf K] [SizeOf V]
    (m : SpecMap K V) : sizeOf m.entries < sizeOf m := by
  cases m
  simp [SpecMap.mk.sizeOf_spec]

theorem SpecMap.get_sizeOf_lt {K V : Type} [Ord K] [SizeOf K] [SizeOf V]
    (m : SpecMap K V) (k : K) {v : V} (h : m.get k = some v) : sizeOf v < sizeOf m := by
  cases m with
  | mk entries =>
    unfold SpecMap.get at h
    split at h
    · rename_i ek ev hfind
      cases h
      have hlt := list_find?_sizeOf_lt (fun (ek', _) => compare ek' k == .eq) entries hfind
      simp only [Prod.mk.sizeOf_spec, SpecMap.mk.sizeOf_spec] at *
      omega
    · cases h

end

@[expose] public section

/-- Canonical element-sorted deduplicated set without proof fields. -/
structure SpecSet (K : Type) where
  elements : List K
  deriving Repr, BEq

instance {K : Type} : Inhabited (SpecSet K) := ⟨⟨[]⟩⟩

instance {K : Type} [Ord K] : Ord (SpecSet K) where
  compare a b := compare a.elements b.elements

namespace SpecSet

def empty {K : Type} : SpecSet K := ⟨[]⟩

def contains {K : Type} [Ord K] (s : SpecSet K) (x : K) : Bool :=
  s.elements.any (fun e => compare e x == .eq)

def insertSorted {K : Type} [Ord K] (x : K) : List K → List K
  | [] => [x]
  | e :: rest =>
    match compare x e with
    | .lt => x :: e :: rest
    | .eq => e :: rest
    | .gt => e :: insertSorted x rest

def insert {K : Type} [Ord K] (s : SpecSet K) (x : K) : SpecSet K :=
  ⟨insertSorted x s.elements⟩

def tryInsert {K : Type} [Ord K] (s : SpecSet K) (x : K) : Except Unit (SpecSet K) :=
  if s.contains x then .error () else .ok (s.insert x)

def remove {K : Type} [Ord K] (s : SpecSet K) (x : K) : SpecSet K :=
  ⟨s.elements.filter (fun e => compare e x != .eq)⟩

@[inline] def len {K : Type} (s : SpecSet K) : Int := Int.ofNat s.elements.length
@[inline] def isEmpty {K : Type} (s : SpecSet K) : Bool := s.elements.isEmpty

def ofList {K : Type} [Ord K] (xs : List K) : SpecSet K :=
  xs.foldl SpecSet.insert SpecSet.empty

end SpecSet

end

public section

-- Kernel `rfl` smoke tests replacing upstream VM `#guard` directives.
private example :
    (let m := (SpecMap.empty : SpecMap Int String).insertOnly 2 "b" |>.insertOnly 1 "a"
     m.keys == [1, 2] && m.get 1 == some "a" && m.containsKey 2) = true := rfl

private example :
    (((SpecMap.empty : SpecMap Int String).insertOnly 1 "a").tryInsert 1 "b").isOk = false := rfl

end

end Specr
