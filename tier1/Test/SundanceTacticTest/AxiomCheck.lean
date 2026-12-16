/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean

/-!
# Shared `#assert_sundance_axioms` command (`SundanceTacticTest/AxiomCheck.lean`)

Checks that a theorem proved by `by sundance` depends only on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`) with `0` observation axioms (`<= std3`).
-/

set_option autoImplicit false

namespace SundanceTacticTest

open Lean Elab Command

/-- Fail unless the axioms of `n` are strictly within Lean's standard three (`<= std3`,
`0` observation axioms). The optional trailing kind tag is accepted for compatibility. -/
elab "#assert_sundance_axioms " n:ident _kind:(ppSpace ident)? : command => liftTermElabM do
  let n ← realizeGlobalConstNoOverloadWithInfo n
  let axs ← collectAxioms n
  let std := [``propext, ``Classical.choice, ``Quot.sound]
  let obs := axs.filter fun a => !std.contains a
  unless obs.isEmpty do
    throwError "expected <= std3 (0 observation axioms), got {obs}"

end SundanceTacticTest
