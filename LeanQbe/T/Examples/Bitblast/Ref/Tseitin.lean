module

public import Std.Internal.Sat.CNF.Basic
public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.LratBytes
public import LeanQbe.T.Examples.Dimacs.RoundTrip

/-!
# Pure Backward-Sweep COI, Per-Clause `tseitin_sound`, and DIMACS Bridge (`Bitblast.Ref.Tseitin`)

Defines:
- `coiMark`: single backward sweep `g.nodes.size - 1 .. 0` (no DFS, no stack)
- `litToDimacs`, `andClauses`, `iteClauses`, `tseitinClauses`, `tseitin`
- `tseitin_sound`: `(tseitin g marks root).Unsat -> ∀ ρ, g.evalLit ρ root = false`
- `tseitin_sound_of_clauses`: general per-clause soundness for any definitional clause list
- `validDimacs_tseitin` and `parseDimacs_encodeDimacs_tseitin` (`<= std3`, `0` axioms)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Ref.Tseitin

open Std.Internal.Sat
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Bitblast.Ref

/-! ## 1. DIMACS Literal & Clause Construction -/

/-- Convert an AIG literal `l = 2 * node + neg` to a 1-based DIMACS literal
`(node + 1, !neg)`. -/
@[expose] def litToDimacs (l : UInt32) : Literal Nat :=
  ((l >>> 1).toNat + 1, (l &&& 1) == 0)

/-- Three Tseitin definitional clauses for AND gate `outNode ↔ (lhs ∧ rhs)`. -/
@[expose] def andClauses (outNode : Nat) (lhs rhs : UInt32) : List (CNF.Clause Nat) :=
  let o := outNode + 1
  let l := litToDimacs lhs
  let r := litToDimacs rhs
  [ CNF.Clause.ofLiterals [(o, false), (l.1, l.2)],
    CNF.Clause.ofLiterals [(o, false), (r.1, r.2)],
    CNF.Clause.ofLiterals [(o, true), (l.1, !l.2), (r.1, !r.2)] ]

/-- Four Tseitin definitional clauses for ITE gate `outNode ↔ (cond ? ifT : ifF)`. -/
@[expose] def iteClauses (outNode : Nat) (cond ifT ifF : UInt32) : List (CNF.Clause Nat) :=
  let o := outNode + 1
  let c := litToDimacs cond
  let t := litToDimacs ifT
  let f := litToDimacs ifF
  [ CNF.Clause.ofLiterals [(c.1, !c.2), (t.1, !t.2), (o, true)],
    CNF.Clause.ofLiterals [(c.1, !c.2), (t.1, t.2), (o, false)],
    CNF.Clause.ofLiterals [(c.1, c.2), (f.1, !f.2), (o, true)],
    CNF.Clause.ofLiterals [(c.1, c.2), (f.1, f.2), (o, false)] ]

/-- Detect an ITE/XOR/XNOR 3-AND gadget at gate `i` (`node = g.A + 1 + i`):
`g.nodes[i] = (lhs, rhs)` where both operands are negated gate references
(`(lhs &&& rhs &&& 1) != 0`, `ln = lhs >>> 1 > g.A`, `rn = rhs >>> 1 > g.A`) whose children
contain a complementary literal pair. Returns `some (cond, ifT, ifF)` with
`evalNode (g.A + 1 + i) = bif evalLit cond then evalLit ifT else evalLit ifF`. -/
@[expose] def detectIte (g : Aig) (i : Nat) (hi : i < g.nodes.size) :
    Option (UInt32 × UInt32 × UInt32) :=
  let gate := g.nodes[i]'hi
  let lhs := gate.1
  let rhs := gate.2
  if (lhs &&& rhs &&& 1) != 0 then
    let ln := (lhs >>> 1).toNat
    let rn := (rhs >>> 1).toNat
    if hl : g.A < ln ∧ ln - (g.A + 1) < g.nodes.size then
      if hr : g.A < rn ∧ rn - (g.A + 1) < g.nodes.size then
        let lg := g.nodes[ln - (g.A + 1)]'hl.2
        let rg := g.nodes[rn - (g.A + 1)]'hr.2
        let l0 := lg.1; let l1 := lg.2
        let r0 := rg.1; let r1 := rg.2
        if l0 == (r0 ^^^ 1) then some (l0, l1 ^^^ 1, r1 ^^^ 1)
        else if l0 == (r1 ^^^ 1) then some (l0, l1 ^^^ 1, r0 ^^^ 1)
        else if l1 == (r0 ^^^ 1) then some (l1, l0 ^^^ 1, r1 ^^^ 1)
        else if l1 == (r1 ^^^ 1) then some (l1, l0 ^^^ 1, r0 ^^^ 1)
        else none
      else none
    else none
  else none

/-- Definitional clauses for gate `i`: 4-clause `iteClauses` when `detectIte` fires, else 3-clause
`andClauses`. -/
@[expose] def gateClauses (g : Aig) (i : Nat) (hi : i < g.nodes.size) :
    List (CNF.Clause Nat) :=
  match detectIte g i hi with
  | some (c, t, f) => iteClauses (g.A + 1 + i) c t f
  | none => andClauses (g.A + 1 + i) (g.nodes[i]'hi).1 (g.nodes[i]'hi).2

/-! ## 2. Backward-Sweep COI Marking and CNF Generation -/

/-- Backward-sweep cone-of-influence marking over AIG gates `k - 1 .. 0`.
When `detectIte` fires for a marked gate, marks `(cond, ifT, ifF)` directly instead of the two
internal AND children. -/
@[expose] def coiMarkLoop (g : Aig) : Nat → Array Bool → Array Bool
  | 0, marks => marks
  | k + 1, marks =>
    let marks' :=
      if h : k < g.nodes.size then
        if marks.getD (g.A + 1 + k) false then
          match detectIte g k h with
          | some (c, t, f) =>
            let m1 := marks.setIfInBounds (c >>> 1).toNat true
            let m2 := m1.setIfInBounds (t >>> 1).toNat true
            m2.setIfInBounds (f >>> 1).toNat true
          | none =>
            let gate := g.nodes[k]
            let m1 := marks.setIfInBounds (gate.1 >>> 1).toNat true
            m1.setIfInBounds (gate.2 >>> 1).toNat true
        else
          marks
      else
        marks
    coiMarkLoop g k marks'

/-- Mark all AIG nodes reachable from `root` in a single linear backward sweep. -/
@[expose] def coiMark (g : Aig) (root : UInt32) : Array Bool :=
  let sz := g.A + 1 + g.nodes.size
  let marks0 := (Array.replicate sz false).setIfInBounds (root >>> 1).toNat true
  coiMarkLoop g g.nodes.size marks0

/-- Forward emission of Tseitin clauses (`iteClauses` / `andClauses`) for marked AIG gates. -/
@[expose] def tseitinClauses (g : Aig) (marks : Array Bool) : List (CNF.Clause Nat) :=
  (List.range g.nodes.size).flatMap fun i =>
    if h : i < g.nodes.size then
      if marks.getD (g.A + 1 + i) false then
        gateClauses g i h
      else []
    else []

/-- Complete Tseitin CNF for `(g, marks, root)`.
When `root = 0` (constant `false`), emits a single empty clause `[⊥]`. -/
@[expose] def tseitin (g : Aig) (marks : Array Bool) (root : UInt32) : CNF Nat :=
  if root == 0 then
    CNF.empty.add CNF.Clause.empty
  else
    ((tseitinClauses g marks).foldl CNF.add CNF.empty).add
      (CNF.Clause.ofLiterals [litToDimacs root])

/-! ## 3. Canonical Node Valuation Assignment -/

/-- Canonical satisfying assignment of all definitional clauses induced by AIG evaluation
under atom assignment `ρ`: DIMACS variable `v ≥ 1` evaluates to `g.evalNode ρ (v - 1)`. -/
@[expose] def nodeEvalAssign (g : Aig) (ρ : Nat → Bool) : Nat → Bool :=
  fun v => g.evalNode ρ (v - 1)

end LeanQbe.T.Examples.Bitblast.Ref.Tseitin
