/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public meta import LeanQbe.T.Frontend.C0.Elab
public meta import Lean.Elab.Tactic
import LeanQbe.T.FlatLemmas

/-!
# ARiSCA C0 Elaboration & Kernel `Wf` Helpers (`Arisca/Src/HeaderElab.lean`)

Provides scoped `arisca_c0!`, `arisca_kernel_rfl`, `arisca_wf_of_reify`, and `arisca_wf_reify`
without leaking `public meta import`s from `Arisca.Src.Header`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Arisca.Src

open LeanQbe.T
open LeanQbe.T.Frontend.C0

public section

meta section
open Lean Elab Command Tactic Meta

/-- Elaborate an acyclic C0 translation unit into `@[expose] public` `<fn>_body`, `<fn>`, and
`<pfx>_fns` declarations (`forceExpose := true`, `emitModule := false`). -/
def elabAriscaC0 (pfx : Name) (src : String) : CommandElabM Unit :=
  elabC0Module (some pfx) src (forceExpose := true) (emitModule := false)

scoped elab "arisca_c0! " pfx:ident src:str : command =>
  elabAriscaC0 pfx.getId src.getString

/-- Close `lhs = rhs` with `Eq.refl lhs`, checked solely by the Lean kernel. -/
scoped elab "arisca_kernel_rfl" : tactic => do
  let goal ← getMainGoal
  let tgt ← instantiateMVars (← goal.getType)
  let some (α, lhs, rhs) := tgt.eq?
    | throwError "arisca_kernel_rfl: goal is not an equality{indentExpr tgt}"
  if lhs.hasExprMVar || rhs.hasExprMVar then
    throwError "arisca_kernel_rfl: goal still contains metavariables{indentExpr tgt}"
  let u ← getLevel α
  goal.assign (mkApp2 (mkConst ``Eq.refl [u]) α lhs)
  replaceMainGoal []

end

/-- A closed function equal to the denotation of its own `toTFlat` reification is well-formed. -/
theorem arisca_wf_of_reify {as rs : List Ty} {f : Func as rs}
    (h : f = fun V L xs => denote V L (toTFlat (f K KL (Tup.levels as 0)) as.length 0)
      (pushTup xs []) []) : Func.Wf f :=
  Func.wf_of_denote _ h

/-- Prove `Func.Wf f` for a closed concrete function by reification + kernel `rfl`. -/
scoped macro "arisca_wf_reify" : tactic =>
  `(tactic| (refine arisca_wf_of_reify ?_; arisca_kernel_rfl))

end

end LeanQbe.T.Examples.Arisca.Src
