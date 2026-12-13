/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Xor.Cnf1

/-!
# Pure BreakID Symmetry-Breaking Definitions (`Vibesat.Sym.Theory`)

Pure mathematical definitions for `VSB1` static symmetry breaking:
1. Negation-respecting literal maps `evalPerm` and assignment `pullback`.
2. Subsuming-image clause preservation `PermPreservesClauses` (enabling `O(|touched|)` C0
   automorphism verification without clause-bijection obligations).
3. Shared-order lexicographic rank `lexRank` and streaming multi-generator equisatisfiability
   invariant `Vsb1StreamInv`.
4. Compact BreakID 3-clause Tseitin lex-leader + zero-aux binary row/orbit swap clause emitter
   `sbpGenClauses`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Sym

open Std.Internal.Sat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Vibesat.Xor

@[expose] public section

/-- Extend a positive-literal variable map `permVar : Nat → Nat` (`v ↦ π(2 * v)`) to all
0-based Kissat literals by `π(2 * v + s) = permVar v ^^^ s` (`s ∈ {0, 1}`). -/
def evalPerm (permVar : Nat → Nat) (l : Nat) : Nat :=
  (permVar (l / 2)) ^^^ (l % 2)

/-- Pull back a Boolean assignment `α : Nat → Bool` along `permVar`:
`(pullback permVar α) v = litEval α (permVar v)`. -/
def pullback (permVar : Nat → Nat) (α : Nat → Bool) : Nat → Bool :=
  fun v => litEval α (permVar v)

/-- Every clause `c ∈ cls` has a witness clause `w ∈ cls` subsuming its image `c.map π`
(`w ⊆ c.map (evalPerm permVar)`). For untouched clauses where `π|_c = id`, `w = c` trivially
witnesses `c ⊆ c`. -/
def PermPreservesClauses (permVar : Nat → Nat) (cls : List (List Nat)) : Prop :=
  ∀ c ∈ cls, ∃ w ∈ cls, ∀ q ∈ w, q ∈ c.map (evalPerm permVar)

/-- Natural-number lexicographic rank of valuation `α` along variable order `ord`
(`false < true`, MSB at head of `ord`). -/
def lexRank : List Nat → (Nat → Bool) → Nat
  | [], _ => 0
  | v :: vs, α => (if α v then 2 ^ vs.length else 0) + lexRank vs α

/-- Valuation `α` is a model of `F0` achieving the minimum `lexRank ord` among all models of
`F0`. -/
def IsMinLexModel (ord : List Nat) (F0 : List (List Nat)) (α : Nat → Bool) : Prop :=
  ClausesSat α F0 ∧ ∀ β : Nat → Bool, ClausesSat β F0 → lexRank ord α ≤ lexRank ord β

/-- Inductive relation certifying that `pairs = [(u_0, img_0), ..., (u_{L-1}, img_{L-1})]` is an
active-support subsequence of a prefix of `ord`: every skipped variable in `ord` before `u_t` is
fixed by `permVar` (`permVar v = 2 * v`), while each `u_t` maps to `img_t = permVar u_t`. -/
inductive OrdPrefixPairs (permVar : Nat → Nat) :
    List Nat → List (Nat × Nat) → Prop where
  | done (ordRest : List Nat) : OrdPrefixPairs permVar ordRest []
  | skip {v : Nat} {ordRest : List Nat} {pairs : List (Nat × Nat)} :
      permVar v = 2 * v →
      OrdPrefixPairs permVar ordRest pairs →
      OrdPrefixPairs permVar (v :: ordRest) pairs
  | take {u : Nat} {ordRest : List Nat} {pairs : List (Nat × Nat)} :
      OrdPrefixPairs permVar ordRest pairs →
      OrdPrefixPairs permVar (u :: ordRest) ((u, permVar u) :: pairs)

/-- Tail emitter for BreakID's compact 3-clause Tseitin lex-leader encoding over remaining
`(u_t, l_t)` pairs (`t ≥ 1`), allocating one fresh auxiliary variable `auxVar + (t - 1)` per step
and emitting only binary/ternary clauses. -/
def sbpTailClauses (auxVar : Nat) (prevU prevL : Nat) (prevY? : Option Nat) :
    List (Nat × Nat) → List (List Nat)
  | [] => []
  | (u, l) :: more =>
    let posY := 2 * auxVar
    let negY := 2 * auxVar + 1
    let c1 := match prevY? with
      | none => [prevL, posY]
      | some py => [2 * py + 1, prevL, posY]
    let c2 := match prevY? with
      | none => [2 * prevU + 1, posY]
      | some py => [2 * py + 1, 2 * prevU + 1, posY]
    let c3 := [negY, 2 * u + 1, l]
    [c1, c2, c3] ++ sbpTailClauses (auxVar + 1) u l (some auxVar) more

/-- Full BreakID symmetry-breaking clauses for one generator's active-support prefix `pairs`
starting fresh Tseitin variables at `auxBase`:
- `pairs = []`: `[]` (`0` aux vars).
- `pairs = [(u_0, l_0)]`: `[[2 * u_0 + 1, l_0]]` (`0` aux vars, pure binary clause!).
- `pairs = (u_0, l_0) :: rest`: `[[2 * u_0 + 1, l_0]] ++ sbpTailClauses auxBase u_0 l_0 none rest`
  (`rest.length` fresh aux vars, `1 + 3 * rest.length` binary/ternary clauses). -/
def sbpGenClauses (auxBase : Nat) : List (Nat × Nat) → List (List Nat)
  | [] => []
  | (u0, l0) :: rest =>
    [2 * u0 + 1, l0] :: sbpTailClauses auxBase u0 l0 none rest

/-- Number of fresh Tseitin auxiliary variables allocated by `sbpGenClauses auxBase pairs`. -/
def sbpAuxCount : List (Nat × Nat) → Nat
  | [] => 0
  | _ :: rest => rest.length

/-- Streaming multi-generator equisatisfiability invariant across `VSB1` verification & emission:
1. `mv0 ≤ curMv` and all literals in `Facc` have variable `< curMv` (`VarsBounded curMv Facc`).
2. Every model of `Facc` is a model of `F0` (`F0 ⊆ Facc` direction).
3. Every `ord`-lex-minimal model `α0` of `F0` extends (preserving `< mv0`) to a model of `Facc`. -/
structure Vsb1StreamInv (mv0 : Nat) (ord : List Nat) (F0 : List (List Nat))
    (curMv : Nat) (Facc : List (List Nat)) : Prop where
  mv_le : mv0 ≤ curMv
  vars_bounded : VarsBounded curMv Facc
  sat_to_base : ∀ α : Nat → Bool, ClausesSat α Facc → ClausesSat α F0
  min_extends : ∀ α0 : Nat → Bool, IsMinLexModel ord F0 α0 →
    ∃ αExt : Nat → Bool, (∀ v < mv0, αExt v = α0 v) ∧ ClausesSat αExt Facc

end

end LeanQbe.T.Examples.Vibesat.Sym
