/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean.Elab.Tactic

/-!
# Scoped Tactic Helpers for `Proofs.Internal` (`Proofs.Internal.Tactics`)

Provides `rw_pk_sets`, extracted from `Proofs.Internal.Basic` so `Proofs.Internal.Basic` remains
pure of `public meta import Lean.Elab.Tactic` under Cut C4.
-/

set_option autoImplicit false

public meta section

namespace LeanQbe.T.Examples.Kissat.Proofs.Internal

/-- Rewrite every `pk = xs.set ...` hypothesis (newest first) into the goal. -/
scoped elab "rw_pk_sets" : tactic => Lean.Elab.Tactic.withMainContext do
  let mut g ← Lean.Elab.Tactic.getMainGoal
  let lctx ← g.withContext Lean.getLCtx
  for decl? in lctx.decls.toList.reverse do
    if let some ldecl := decl? then
      if !ldecl.isImplementationDetail && ldecl.type.isAppOfArity ``Eq 3 then
        if (ldecl.type.getArg! 2).isAppOf ``List.set then
          let target ← g.getType
          try
            let rr ← g.rewrite target ldecl.toExpr
            g ← g.replaceTargetEq rr.eNew rr.eqProof
          catch _ => pure ()
  Lean.Elab.Tactic.replaceMainGoal [g]

end LeanQbe.T.Examples.Kissat.Proofs.Internal
