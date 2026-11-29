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
# Bitblast C0 Elaboration & Kernel `Wf` Helpers (`Bitblast/Src/HeaderElab.lean`)

Provides scoped `bitblast_c0!`, `bitblast_kernel_rfl`, `bitblast_wf_of_reify`, and
`bitblast_wf_reify` without leaking `public meta import`s from `Bitblast.Src.Header`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Src

open LeanQbe.T
open LeanQbe.T.Frontend.C0

public section

meta section
open Lean Elab Command Tactic Meta

/-- Elaborate an acyclic C0 translation unit into `@[expose] public` `<fn>_body`, `<fn>`, and
`<pfx>_fns` declarations (`forceExpose := true`, `emitModule := false`). -/
def elabBitblastC0 (pfx : Name) (src : String) : CommandElabM Unit :=
  elabC0Module (some pfx) src (forceExpose := true) (emitModule := false)

scoped elab "bitblast_c0! " pfx:ident src:str : command =>
  elabBitblastC0 pfx.getId src.getString

/-- Close `lhs = rhs` with `Eq.refl lhs`, checked solely by the Lean kernel (skipping
elaborator `isDefEq` on large PHOAS terms). -/
scoped elab "bitblast_kernel_rfl" : tactic => do
  let goal ← getMainGoal
  let tgt ← instantiateMVars (← goal.getType)
  let some (α, lhs, rhs) := tgt.eq?
    | throwError "bitblast_kernel_rfl: goal is not an equality{indentExpr tgt}"
  if lhs.hasExprMVar || rhs.hasExprMVar then
    throwError "bitblast_kernel_rfl: goal still contains metavariables{indentExpr tgt}"
  let u ← getLevel α
  goal.assign (mkApp2 (mkConst ``Eq.refl [u]) α lhs)
  replaceMainGoal []

end

/-- A closed function equal to the denotation of its own `toTFlat` reification is well-formed. -/
theorem bitblast_wf_of_reify {as rs : List Ty} {f : Func as rs}
    (h : f = fun V L xs => denote V L (toTFlat (f K KL (Tup.levels as 0)) as.length 0)
      (pushTup xs []) []) : Func.Wf f :=
  Func.wf_of_denote _ h

/-- Prove `Func.Wf f` for a closed concrete function by reification + kernel `rfl`. -/
scoped macro "bitblast_wf_reify" : tactic =>
  `(tactic| (refine bitblast_wf_of_reify ?_; bitblast_kernel_rfl))

end

end LeanQbe.T.Examples.Bitblast.Src
