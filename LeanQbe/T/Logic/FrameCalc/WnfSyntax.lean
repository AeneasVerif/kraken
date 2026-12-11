/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean.Elab.Tactic
public meta import Lean.Elab.Tactic.Grind.Basic
public meta import LeanQbe.T.Logic.FrameCalc.WnfTacticsCore

/-!
# `wnf` / `wnf_norm` / `wnf_omega` Syntax & Entrypoints (`FrameCalc.WnfSyntax`)

Tactic syntax declarations and thin `@[tactic]` / `@[grind_tactic]` entrypoints delegating to
`LeanQbe.T.Logic.FrameCalc.WnfTacticsCore` (imported via `public meta import`).
-/

set_option autoImplicit false

public section

namespace FC.Wnf

/-- Normalize machine-word arithmetic and comparisons into canonical `Nat`/`Int` word normal form.
Pass `(strict := true)` to fail with a detailed interval diagnostic if any wrap remains. -/
syntax (name := tacWnf) "wnf"
  (ppSpace "(" &"strict" " := " (&"true" <|> &"false") ")")?
  (ppSpace Lean.Parser.Tactic.location)? : tactic

/-- Internal `wnf` normalization for `wnf_omega`: converts all `BitVec` `Eq`/`Ne` to `Nat`. -/
syntax (name := tacWnfNorm) "wnf_norm" (ppSpace Lean.Parser.Tactic.location)? : tactic
/-- Normalize word arithmetic (default: pure hypotheses + `⊢`) and close with `omega`. -/
syntax (name := tacWnfOmega) "wnf_omega" (ppSpace Lean.Parser.Tactic.location)? : tactic
/-- `wnf` in `sym =>` mode: shares the ambient `Sym` hash-consing table and `Grind.Goal` E-graph. -/
syntax (name := grindWnf) "wnf"
  (ppSpace "(" &"strict" " := " (&"true" <|> &"false") ")")?
  (ppSpace Lean.Parser.Tactic.location)? : grind
/-- `wnf_norm` in `sym =>` mode: normalizes machine-word arithmetic and all `BitVec` `Eq`/`Ne`. -/
syntax (name := grindWnfNorm) "wnf_norm" (ppSpace Lean.Parser.Tactic.location)? : grind
/-- `wnf_omega` in `sym =>` mode: normalizes word arithmetic and closes with `omega` or `grind`. -/
syntax (name := grindWnfOmega) "wnf_omega" (ppSpace Lean.Parser.Tactic.location)? : grind

end FC.Wnf

end

meta section

namespace FC.Wnf

open Lean Elab Tactic
open Lean.Elab.Tactic.Grind (GrindTactic)

@[tactic tacWnf] public def evalTacWnf : Tactic := evalTacWnfImpl
@[tactic tacWnfNorm] public def evalTacWnfNorm : Tactic := evalTacWnfNormImpl
@[tactic tacWnfOmega] public def evalTacWnfOmega : Tactic := evalTacWnfOmegaImpl
@[grind_tactic grindWnf] public def evalGrindWnf : GrindTactic := evalGrindWnfImpl
@[grind_tactic grindWnfNorm] public def evalGrindWnfNorm : GrindTactic := evalGrindWnfNormImpl
@[grind_tactic grindWnfOmega] public def evalGrindWnfOmega : GrindTactic := evalGrindWnfOmegaImpl

end FC.Wnf

end
