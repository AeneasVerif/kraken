/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean.Elab.Tactic
public meta import Lean.Elab.Tactic.Grind.Basic
public meta import LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKitTactics

/-!
# Kissat Algebraic `BitVec` Tactic Syntax (`Proofs.Lib.KissatBvKitSyntax`)

Thin syntax and `@[tactic]` / `@[grind_tactic]` entrypoints for `bv_alg` (`kbv_omega`), delegating
to `KissatBvKitTactics` via `public meta import` so non-`meta` proof modules do not serialize
compiled tactic IR into `.olean` files.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKit

public meta section

/-- Scalar-pruning algebraic `BitVec` + `Nat` solver for Kissat WP proofs (`<= std3`),
replacing unpruned `bv_omega` context-wide `simp` passes. -/
syntax (name := tacBvAlg) "bv_alg" : tactic

/-- Scalar-pruning algebraic `BitVec` + `Nat` solver in `sym =>` mode. -/
syntax (name := grindBvAlg) "bv_alg" : grind

macro "kbv_omega" : tactic => `(tactic| bv_alg)
macro "kbv_omega" : grind => `(grind| bv_alg)

simproc_decl natAndMaskSimproc (HAnd.hAnd _ _) := natAndMaskSimprocImpl

end

meta section

open Lean Elab Tactic

@[tactic tacBvAlg] public def evalBvAlg : Tactic := fun _ =>
  evalKbvOmegaImpl ``natAndMaskSimproc

@[grind_tactic grindBvAlg] public def evalGrindBvAlg :
    Lean.Elab.Tactic.Grind.GrindTactic := fun _ =>
  evalGrindKbvOmegaImpl ``natAndMaskSimproc

end

end LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKit
