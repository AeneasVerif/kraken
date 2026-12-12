/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.CircuitLib.AigStrash

/-!
# Pure AIG Miter Semantics & Deterministic AIG Constructors (`Cec.Ref.Miter`)

Pure data structures and functional definitions for combinational equivalence checking (`CEC2`):
- `CecMiter`, `CecMiter.Wf`, `MiterEquiv`, `MiterCounterexample`, `MiterNonEquiv`.
- Re-exports canonical deterministic AIG strash constructors (`checkStrashHint`, `aigMkAnd`,
  `aigXor`, `aigOr`, `findStrashGate`, `aigMkAndStrash`, `aigXorStrash`, `aigOrStrash`,
  `substLit`) from `CircuitLib.AigStrash`.

Strictly pure (`0` theorems/lemmas, `P-Ref = 0`, `0` C0/WP/Proof imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Ref

open LeanQbe.T.Examples.Bitblast.Ref

export LeanQbe.T.Examples.CircuitLib.AigStrash
  (checkStrashHint aigMkAnd aigXor aigOr findStrashGate
   aigMkAndStrash aigXorStrash aigOrStrash substLit)

@[expose] public section

/-- Dual-output AIG miter problem: `orig` is a topologically well-formed AIG and `outs` is a
non-empty list of output literal pairs `(lhs_j, rhs_j)` to check for equivalence. -/
structure CecMiter where
  orig : Aig
  outs : List (UInt32 × UInt32)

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

end

end LeanQbe.T.Examples.Cec.Ref
