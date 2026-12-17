/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Internal.Sat.CNF.Entails
public import LeanQbe.T.Examples.Kissat.Ref.Base

/-!
# Pure Lean Inprocessing & Equivalence Definitions (`Sweep`)

Pure Lean (`Std.Sat.CNF Nat`, zero proofs) definitions supporting Stage 4 inprocessing and
verification:

1. **`VarsBounded` & `ExtUnsatSound`**: variable bounds and UNSAT-preservation invariants.
2. **Gate Congruence (`LitEquiv`, `EquivGateDef`, `AndGateDef`, `IteGateDef`, `XorGateDef`)**.
3. **Binary Implication Graph (`BinEdge`, `BinReach`)**.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Ref

open Std.Internal.Sat

/-! ## 1. Variable bounds, `ExtUnsatSound`, and DIMACS initialization -/

/-- Every literal occurring in any clause of `F` has variable index `< mv`. -/
@[expose] def VarsBounded (mv : Nat) (F : List (List Nat)) : Prop :=
  ∀ c ∈ F, ∀ l ∈ c, litVar l < mv

/-- Executable Boolean checker for `VarsBounded`. -/
@[expose] def varsBoundedBool (mv : Nat) (F : List (List Nat)) : Bool :=
  F.all fun c => c.all fun l => decide (litVar l < mv)

/-- 0-based `CNF Nat` variable bound: every variable occurring in `cnf` is `< mv`. -/
@[expose] def DimacsVarsBounded0 (mv : Nat) (cnf : CNF Nat) : Prop :=
  ∀ cl ∈ cnf, ∀ lit ∈ cl.literals, lit.1 < mv

/-- 1-based DIMACS `CNF Nat` variable bound (`1 ≤ v ≤ mv`). -/
@[expose] def DimacsVarsBounded (mv : Nat) (cnf : CNF Nat) : Prop :=
  ∀ cl ∈ cnf, ∀ lit ∈ cl.literals, 1 ≤ lit.1 ∧ lit.1 ≤ mv

/-- Shift a 1-based DIMACS clause (`v ≥ 1`) down to 0-based Kissat variables (`v ↦ v - 1`). -/
abbrev shiftDimacsClause := shiftDownClause

/-- Shift a 1-based DIMACS `CNF Nat` down to 0-based Kissat variables. -/
abbrev shiftDimacsCnf := shiftDownCnf

/-- Pure UNSAT soundness & variable-bound invariant for Stage 4 inprocessing:
all literals in `F_cur` have variable `< mv_cur`, and unsatisfiability of `F_cur`
implies unsatisfiability of the original parsed formula `F0`. -/
@[expose] def ExtUnsatSound (F0 : CNF Nat) (mv_cur : Nat) (F_cur : List (List Nat)) : Prop :=
  VarsBounded mv_cur F_cur ∧ ((cnfOfClauses F_cur).Unsat → F0.Unsat)

/-! ## 2. Gate Congruence Closure (`Equiv` / `AND` / `ITE` / `XOR`) -/

/-- Literal equivalence entailed by `f`: `f ⊨ [¬a, b]` and `f ⊨ [a, ¬b]`. -/
@[expose] def LitEquiv (f : CNF Nat) (a b : Nat) : Prop :=
  f.EntailsClause (cnfClause [litNeg a, b]) ∧ f.EntailsClause (cnfClause [a, litNeg b])

/-- Equivalence gate definition `g ↔ x` entailed by `f`. -/
@[expose] def EquivGateDef (f : CNF Nat) (g x : Nat) : Prop :=
  LitEquiv f g x

/-- Multi-input AND gate definition `g ↔ (x₁ ∧ ... ∧ xₖ)` entailed by `f`. -/
@[expose] def AndGateDef (f : CNF Nat) (g : Nat) (xs : List Nat) : Prop :=
  f.EntailsClause (cnfClause (g :: xs.map litNeg)) ∧
  ∀ x ∈ xs, f.EntailsClause (cnfClause [litNeg g, x])

/-- ITE gate definition `g ↔ (if c then t else e)` entailed by `f`. -/
@[expose] def IteGateDef (f : CNF Nat) (g c t e : Nat) : Prop :=
  f.EntailsClause (cnfClause [g, litNeg c, litNeg t]) ∧
  f.EntailsClause (cnfClause [g, c, litNeg e]) ∧
  f.EntailsClause (cnfClause [litNeg g, litNeg c, t]) ∧
  f.EntailsClause (cnfClause [litNeg g, c, e])

/-- Binary XOR gate definition `g ↔ (a ⊕ b)` entailed by `f`. -/
@[expose] def XorGateDef (f : CNF Nat) (g a b : Nat) : Prop :=
  f.EntailsClause (cnfClause [g, litNeg a, b]) ∧
  f.EntailsClause (cnfClause [g, a, litNeg b]) ∧
  f.EntailsClause (cnfClause [litNeg g, a, b]) ∧
  f.EntailsClause (cnfClause [litNeg g, litNeg a, litNeg b])

/-! ## 3. Binary Implication Graph (`BinEdge` / `BinReach`) -/

/-- Binary implication edge `a → b` entailed by `f` (equivalently `f ⊨ [¬a, b]`). -/
@[expose] def BinEdge (f : CNF Nat) (a b : Nat) : Prop :=
  f.EntailsClause (cnfClause [litNeg a, b])

/-- Reflexive-transitive reachability `a →* b` in the binary implication graph of `f`. -/
inductive BinReach (f : CNF Nat) : Nat → Nat → Prop where
  | refl (a : Nat) : BinReach f a a
  | step {a b c : Nat} : BinEdge f a b → BinReach f b c → BinReach f a c

end LeanQbe.T.Examples.Kissat.Ref
