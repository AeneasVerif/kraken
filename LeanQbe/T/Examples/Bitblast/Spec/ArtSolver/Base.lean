/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Contract
public import LeanQbe.T.Examples.Bitblast.Spec.Driver.Base

/-!
# Shared Base Predicates for `Spec.ArtSolver.*` (`Spec.ArtSolver.Base`)

Provides pure `BVP1` miter-root decoding helpers and `MiterRootOk` (`0` `: Spec` definitions,
`0` `Proof.*` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Spec.ArtSolver

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec

public section

/-- Equality child node index of the `BV_OP_BNOT` root in `BVP1` bytecode `bs`. -/
@[expose] def miterEqNode (bs : List UInt8) : Nat :=
  u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * u32At bs 5 + 2)

/-- Left-hand bitvector child node index of `miterEqNode bs`. -/
@[expose] def miterLhsNode (bs : List UInt8) : Nat :=
  u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * miterEqNode bs + 2)

/-- Right-hand bitvector child node index of `miterEqNode bs`. -/
@[expose] def miterRhsNode (bs : List UInt8) : Nat :=
  u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * miterEqNode bs + 3)

/-- Bitvector width `ew` of `miterLhsNode bs` in `BVP1` bytecode `bs`. -/
@[expose] def miterWidth (bs : List UInt8) : Nat :=
  u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * miterLhsNode bs + 1)

/-- Pure structural predicate matching `bv_check_miter_root` on `BVP1` bytes `bs`:
the root node is `BV_OP_BNOT(eqNode)`, `eqNode` is `BV_OP_EQ(lhs, rhs)`, and `1 ≤ ew ≤ 128`. -/
@[expose] def MiterRootOk (bs : List UInt8) : Prop :=
  let nw := nodesOff (u32At bs 2) (u32At bs 4)
  let root := u32At bs 5
  u32At bs (nw + 5 * root) = opBNot ∧
  u32At bs (nw + 5 * miterEqNode bs) = opEq ∧
  1 ≤ miterWidth bs ∧
  miterWidth bs ≤ 128

end

end LeanQbe.T.Examples.Bitblast.Spec.ArtSolver
