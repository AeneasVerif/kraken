/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Tactic.Form

/-!
# Datatype side condition of reified goals (`Sundance/Tactic/Datatype.lean`)

A datatype of a reified goal (`DtSpec`, in `Goal.dts`) is a slot `j` of the sort table whose
constructors and selectors are function symbols of the goal. `Goal.DtOk g c` says that their
values in `c` behave like the constructors and selectors of an algebraic datatype: `DtLaws`,
for a rank function `rank j` on every slot that decreases from a constructor application to each
of its arguments.

`DtLaws` is stated over plain Lean types (`CtorV`: argument types with rank functions, a curried
constructor, one selector per argument), so that an inductive type `α` can provide it once
(`SmtDatatype α`), with `sizeOf` as rank. The views `ctorView` of the goal's constructors are
built so that, when `c` stores the constructors and selectors of `α` at slot `j`, they reduce to
the same `CtorV`s; the proof of `DtOk` is then the instance's `laws`, checked by the kernel by
evaluation.

The rank must decrease on every argument, not only on datatype-sorted ones: an instance cannot
know which of its field types are datatypes at a use site (`Option α` with `α := Tree` or
`α := Int`; this is decided by instance synthesis there), so `laws` uses `sizeOf` on every field.
Custom `SizeOf` instances are therefore unsupported (the `DtOk` proof fails to check).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Tactic

/-! ## Tuples, curried functions and selectors over a list of types -/

/-- A tuple of values of the types `ts`. -/
@[expose] public def HTup : List Type → Type
  | [] => PUnit
  | t :: ts => t × HTup ts

/-- Curried functions from the types `ts` to `α`. -/
@[expose] public def Curry : List Type → Type → Type
  | [], α => α
  | t :: ts, α => t → Curry ts α

/-- Apply a curried function to a tuple. -/
@[expose] public def Curry.app {α : Type} : (ts : List Type) → Curry ts α → HTup ts → α
  | [], f, _ => f
  | _ :: ts, f, (x, xs) => Curry.app ts (f x) xs

/-- One function `α → t` per type `t` of `ts`. -/
@[expose] public def Sels (α : Type) : List Type → Type
  | [] => PUnit
  | t :: ts => (α → t) × Sels α ts

/-- Apply all selectors to `x`. -/
@[expose] public def Sels.app {α : Type} : (ts : List Type) → Sels α ts → α → HTup ts
  | [], _, _ => PUnit.unit
  | _ :: ts, (s, ss), x => (s x, Sels.app ts ss x)

/-- Every component of `xs` has rank (by `fs`) less than `n`. -/
@[expose] public def RanksLt :
    (fs : List (Σ τ : Type, τ → Nat)) → HTup (fs.map Sigma.fst) → Nat → Prop
  | [], _, _ => True
  | ⟨_, r⟩ :: fs, (x, xs), n => r x < n ∧ RanksLt fs xs n

/-! ## Datatype laws -/

/-- A constructor of `α`: argument types with rank functions, the constructor, its selectors. -/
public structure CtorV (α : Type) : Type 1 where
  fields : List (Σ τ : Type, τ → Nat)
  con : Curry (fields.map Sigma.fst) α
  sels : Sels α (fields.map Sigma.fst)

/-- Constructor `c` applied to the tuple `xs`. -/
@[expose] public def CtorV.app {α : Type} (c : CtorV α) (xs : HTup (c.fields.map Sigma.fst)) : α :=
  Curry.app _ c.con xs

/-- The constructors `cs` of `α` are exhaustive and pairwise disjoint, their selectors invert
them, and `size` decreases from a constructor application to each argument (by its rank
function). -/
public structure DtLaws (α : Type) (size : α → Nat) (cs : List (CtorV α)) : Prop where
  exhaustive : ∀ x : α, ∃ c ∈ cs, ∃ xs, c.app xs = x
  disjoint : cs.Pairwise fun c c' => ∀ xs ys, c.app xs ≠ c'.app ys
  selector : ∀ c ∈ cs, ∀ xs, Sels.app _ c.sels (c.app xs) = xs
  rank : ∀ c ∈ cs, ∀ xs, RanksLt c.fields xs (size (c.app xs))

/-! ## Views of the goal's datatypes -/

/-- Rank of a value of sort `s`: `rank j` on slot sorts, `sizeOf` on `Int` and `BitVec w`. -/
@[expose] public noncomputable def Srt.rankOf {U : Nat → Type} (rank : (j : Nat) → U j → Nat) :
    (s : Srt) → s.carrier U → Nat
  | .bool => fun _ => 0
  | .int => fun x => sizeOf x
  | .usort j => rank j
  | .bv _ => fun x => sizeOf x
  | .dt j => rank j

/-- Argument types and rank functions of the sorts `ss`. -/
@[expose] public noncomputable def fieldsOf {U : Nat → Type} (rank : (j : Nat) → U j → Nat)
    (ss : List Srt) : List (Σ τ : Type, τ → Nat) :=
  ss.map fun s => ⟨s.carrier U, s.rankOf rank⟩

/-- A goal function as a curried function over `fieldsOf`. -/
@[expose] public def toCurry {U : Nat → Type} (rank : (j : Nat) → U j → Nat) :
    (ss : List Srt) → (r : Srt) → FnSig.funCarrier U ss r →
      Curry ((fieldsOf rank ss).map Sigma.fst) (r.carrier U)
  | [], _, v => v
  | _ :: ss, r, f => fun x => toCurry rank ss r (f x)

/-- The selector functions `sels` of a constructor of datatype `.dt j` with argument sorts
`ss` (default functions for missing selectors). -/
@[expose] public def selsView (c : Ctx) (rank : (j : Nat) → c.sorts.U j → Nat) (j : Nat) :
    (ss : List Srt) → List Nat → Sels (c.sorts.U j) ((fieldsOf rank ss).map Sigma.fst)
  | [], _ => PUnit.unit
  | s :: ss, f :: fs => (c.funVal f ⟨[.dt j], s⟩, selsView c rank j ss fs)
  | s :: ss, [] => (fun _ => s.dflt c.sorts, selsView c rank j ss [])

/-- The constructor `ct` of datatype `.dt j` in `c`. -/
@[expose] public noncomputable def ctorView (c : Ctx) (rank : (j : Nat) → c.sorts.U j → Nat)
    (j : Nat) (ct : CtorSpec) : CtorV (c.sorts.U j) where
  fields := fieldsOf rank ct.args
  con := toCurry rank ct.args (.dt j) (c.funVal ct.fn ⟨ct.args, .dt j⟩)
  sels := selsView c rank j ct.args ct.sels

/-- Datatype `d` satisfies the laws in `c`, with rank `rank`. -/
@[expose] public def DtSpec.Ok (c : Ctx) (rank : (j : Nat) → c.sorts.U j → Nat)
    (d : DtSpec) : Prop :=
  DtLaws (c.sorts.U d.slot) (rank d.slot) (d.ctors.map (ctorView c rank d.slot))

/-- All datatypes `ds` satisfy the laws, as a right-nested conjunction. -/
@[expose] public def DtsOk (c : Ctx) (rank : (j : Nat) → c.sorts.U j → Nat) : List DtSpec → Prop
  | [] => True
  | d :: ds => d.Ok c rank ∧ DtsOk c rank ds

/-- The datatypes of `g` satisfy the laws in `c`, for some rank. -/
@[expose] public def Goal.DtOk (g : Goal) (c : Ctx) : Prop :=
  ∃ rank : (j : Nat) → c.sorts.U j → Nat, DtsOk c rank g.dts

/-! ## Rank tables and instances -/

/-- One rank function per entry of a sort table. -/
@[expose] public def UTab.Ranks : UTab → Type
  | [] => PUnit
  | ⟨α, _⟩ :: tab => (α → Nat) × UTab.Ranks tab

/-- The rank function of slot `j` (`0` past the end). -/
@[expose] public def UTab.rank : (tab : UTab) → tab.Ranks → (j : Nat) → tab.U j → Nat
  | [], _, _ => fun _ => 0
  | ⟨_, _⟩ :: _, (r, _), 0 => r
  | _ :: tab, (_, rs), j + 1 => UTab.rank tab rs j

/-- An inductive type `α` as an algebraic datatype: its constructors and selectors satisfy
`DtLaws` with rank `sizeOf`. -/
public class SmtDatatype (α : Type) [SizeOf α] where
  ctors : List (CtorV α)
  laws : DtLaws α sizeOf ctors

/-! ## Proof helpers for instances -/

/-- `P` holds for every constructor of `cs` (a right-nested conjunction). -/
@[expose] public def CsAll {α : Type} (P : CtorV α → Prop) : List (CtorV α) → Prop
  | [] => True
  | c :: cs => P c ∧ CsAll P cs

/-- Constructor `i` of `cs` (from `k`) builds values of tag `k + i`. -/
@[expose] public def TagsOk {α : Type} (tag : α → Nat) : List (CtorV α) → Nat → Prop
  | [], _ => True
  | c :: cs, k => (∀ xs, tag (c.app xs) = k) ∧ TagsOk tag cs (k + 1)

public theorem CsAll.mem {α : Type} {P : CtorV α → Prop} :
    ∀ {cs : List (CtorV α)}, CsAll P cs → ∀ c ∈ cs, P c
  | _ :: _, ⟨h, _⟩, _, .head _ => h
  | _ :: _, ⟨_, hs⟩, c, .tail _ hc => CsAll.mem hs c hc

private theorem TagsOk.mem {α : Type} {tag : α → Nat} :
    ∀ {cs : List (CtorV α)} {k : Nat}, TagsOk tag cs k →
      ∀ c ∈ cs, ∃ k', k ≤ k' ∧ ∀ xs, tag (c.app xs) = k'
  | _ :: _, _, ⟨h, _⟩, _, .head _ => ⟨_, Nat.le_refl _, h⟩
  | _ :: _, _, ⟨_, hs⟩, c, .tail _ hc =>
    let ⟨k', hk, h⟩ := TagsOk.mem hs c hc
    ⟨k', Nat.le_of_succ_le hk, h⟩

/-- Constructors with distinct tags are disjoint. -/
public theorem TagsOk.disjoint {α : Type} {tag : α → Nat} :
    ∀ {cs : List (CtorV α)} {k : Nat}, TagsOk tag cs k →
      cs.Pairwise fun c c' => ∀ xs ys, c.app xs ≠ c'.app ys
  | [], _, _ => .nil
  | _ :: _, _, ⟨h, hs⟩ =>
    .cons (fun c' hc' xs ys heq =>
      let ⟨_, hk, h'⟩ := TagsOk.mem hs c' hc'
      Nat.ne_of_lt hk ((h xs).symm.trans ((congrArg tag heq).trans (h' ys))))
      (TagsOk.disjoint hs)

end LeanQbe.T.Examples.Sundance.Tactic
