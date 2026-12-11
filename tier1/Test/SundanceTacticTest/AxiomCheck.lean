/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean

/-!
# Shared `#assert_sundance_axioms` command (`SundanceTacticTest/AxiomCheck.lean`)

Checks that a theorem proved by `by sundance` depends only on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`) plus exactly one `LeanQbe.Attest.runExec` checker
observation axiom (`_interp_obs*` or `_native_obs*`).
-/

set_option autoImplicit false

namespace SundanceTacticTest

open Lean Elab Command

/-- Fail unless the axioms of `n` are standard plus exactly one `runExec` observation axiom
(`_interp_obs*` or `_native_obs*`; only the given kind if `interp` / `native` is given). -/
elab "#assert_sundance_axioms " n:ident kind:(ppSpace ident)? : command => liftTermElabM do
  let n ← realizeGlobalConstNoOverloadWithInfo n
  let axs ← collectAxioms n
  let std := [``propext, ``Classical.choice, ``Quot.sound]
  let obs := axs.filter fun a => !std.contains a
  let kinds := match kind.map (·.getId.toString) with
    | some k => [s!"_{k}_obs"]
    | none => ["_interp_obs", "_native_obs"]
  let isObs (a : Name) : Bool := match privateToUserName a with
    | .str _ s => kinds.any fun k => s.startsWith k
    | _ => false
  unless obs.all isObs do
    throwError "unexpected axioms {obs}"
  unless obs.size == 1 do throwError "expected one observation axiom, got {obs}"

end SundanceTacticTest
