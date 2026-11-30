/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig

/-!
# Pure AIG Miter Semantics & Deterministic AIG Constructors (`Cec.Ref.Miter`)

Pure data structures and functional definitions for combinational equivalence checking (`CEC2`):
- `CecMiter` / `AigMiter`, `CecMiter.Wf`, `MiterEquiv`, `MiterCounterexample`, `MiterNonEquiv`,
  `MiterUnsat`.
- Deterministic AIG strash constructors (`checkStrashHint`, `aigMkAnd`, `aigXor`, `aigOr`,
  `findStrashGate`, `aigMkAndStrash`, `aigXorStrash`, `aigOrStrash`) and `substLit`.

Strictly pure (`0` theorems/lemmas, `P-Ref = 0`, `0` C0/WP/Proof imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Ref

open LeanQbe.T.Examples.Bitblast.Ref

@[expose] public section

/-! ## 1. Miter Problem & Equivalence Semantics -/

/-- Dual-output AIG miter problem: `orig` is a topologically well-formed AIG and `outs` is a
non-empty list of output literal pairs `(lhs_j, rhs_j)` to check for equivalence. -/
structure CecMiter where
  orig : Aig
  outs : List (UInt32 × UInt32)

/-- Alias for `CecMiter`. -/
abbrev AigMiter := CecMiter

/-- Well-formedness of a `CecMiter`: `orig` is topologically well-formed, `outs` is non-empty,
and all output literals refer to nodes strictly within `orig`. -/
def CecMiter.Wf (m : CecMiter) : Prop :=
  m.orig.Wf ∧ ¬ m.outs.isEmpty ∧
    ∀ p ∈ m.outs,
      (p.1 >>> 1).toNat < m.orig.A + 1 + m.orig.nodes.size ∧
      (p.2 >>> 1).toNat < m.orig.A + 1 + m.orig.nodes.size

/-- Combinational equivalence of a miter: under every primary-input assignment `ρ`, every output
pair `(lhs_j, rhs_j)` evaluates identically. -/
def MiterEquiv (m : CecMiter) : Prop :=
  ∀ ρ : Nat → Bool, ∀ p ∈ m.outs, m.orig.evalLit ρ p.1 = m.orig.evalLit ρ p.2

/-- Witness predicate that primary-input assignment `ρ` distinguishes at least one output pair. -/
def MiterCounterexample (m : CecMiter) (ρ : Nat → Bool) : Prop :=
  ∃ p ∈ m.outs, m.orig.evalLit ρ p.1 ≠ m.orig.evalLit ρ p.2

/-- Combinational non-equivalence: existence of a distinguishing primary-input assignment `ρ`. -/
def MiterNonEquiv (m : CecMiter) : Prop :=
  ∃ ρ : Nat → Bool, MiterCounterexample m ρ

/-- Unsatisfiability of a single-output miter root literal `root` in `g`. -/
def MiterUnsat (g : Aig) (root : UInt32) : Prop :=
  ∀ ρ : Nat → Bool, g.evalLit ρ root = false

/-! ## 2. Pure AIG Algebra, Strash Constructors, & Substitution Lookup -/

/-- Check whether `hint` is an existing AND gate in `g` with canonical operands `(l, r)`. -/
def checkStrashHint (g : Aig) (l r : UInt32) (hint : Nat) : Bool :=
  if h : g.A < hint ∧ hint - (g.A + 1) < g.nodes.size then
    let gate := g.nodes[hint - (g.A + 1)]'h.2
    gate.1 == l && gate.2 == r
  else
    false

/-- Pure constant-folding / strash AND constructor matching `cec_mk_and` in C0. -/
def aigMkAnd (g : Aig) (lhs rhs : UInt32) (hint : Option Nat := none) : Aig × UInt32 :=
  if lhs == 0 || rhs == 0 then (g, 0)
  else if lhs == 1 then (g, rhs)
  else if rhs == 1 then (g, lhs)
  else if lhs == rhs then (g, lhs)
  else if lhs == (rhs ^^^ 1) then (g, 0)
  else
    let (l, r) := if lhs > rhs then (rhs, lhs) else (lhs, rhs)
    match hint with
    | some idx =>
      if checkStrashHint g l r idx then (g, UInt32.ofNat (2 * idx))
      else g.pushNode l r
    | none => g.pushNode l r

/-- Pure AIG XOR built from `aigMkAnd` (without strash hints). -/
def aigXor (g : Aig) (a b : UInt32) : Aig × UInt32 :=
  let (g1, nab) := aigMkAnd g a b
  let (g2, naNb) := aigMkAnd g1 (a ^^^ 1) (b ^^^ 1)
  aigMkAnd g2 (nab ^^^ 1) (naNb ^^^ 1)

/-- Pure AIG OR built from `aigMkAnd` (without strash hints). -/
def aigOr (g : Aig) (a b : UInt32) : Aig × UInt32 :=
  let (g1, nand) := aigMkAnd g (a ^^^ 1) (b ^^^ 1)
  (g1, nand ^^^ 1)

/-- Linear scan helper finding an existing canonical gate `(l, r)` in `g`. -/
def findStrashGateAux (g : Aig) (l r : UInt32) (i : Nat) : Option Nat :=
  if h : i < g.nodes.size then
    let gate := g.nodes[i]'h
    if gate.1 == l && gate.2 == r then some (g.A + 1 + i)
    else findStrashGateAux g l r (i + 1)
  else
    none
termination_by g.nodes.size - i

/-- Find an existing gate `(l, r)` in `g` to match C0 hash-table strash lookup deterministically. -/
def findStrashGate (g : Aig) (l r : UInt32) : Option Nat :=
  findStrashGateAux g l r 0

/-- Deterministic strash AND constructor using `findStrashGate` as hint. -/
def aigMkAndStrash (g : Aig) (lhs rhs : UInt32) : Aig × UInt32 :=
  let (l, r) := if lhs > rhs then (rhs, lhs) else (lhs, rhs)
  aigMkAnd g lhs rhs (findStrashGate g l r)

/-- Deterministic strash XOR built from `aigMkAndStrash`. -/
def aigXorStrash (g : Aig) (a b : UInt32) : Aig × UInt32 :=
  let (g1, nab) := aigMkAndStrash g a b
  let (g2, naNb) := aigMkAndStrash g1 (a ^^^ 1) (b ^^^ 1)
  aigMkAndStrash g2 (nab ^^^ 1) (naNb ^^^ 1)

/-- Deterministic strash OR built from `aigMkAndStrash`. -/
def aigOrStrash (g : Aig) (a b : UInt32) : Aig × UInt32 :=
  let (g1, nand) := aigMkAndStrash g (a ^^^ 1) (b ^^^ 1)
  (g1, nand ^^^ 1)

/-- Map an original literal `l` through working-AIG substitution table `subst : Array UInt32`. -/
def substLit (subst : Array UInt32) (l : UInt32) : UInt32 :=
  (subst.getD (l >>> 1).toNat 0) ^^^ (l &&& 1)

end

end LeanQbe.T.Examples.Cec.Ref
