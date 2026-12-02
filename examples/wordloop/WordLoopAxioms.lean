module

import WordLoop
meta import Lean

/-!
# Check: no declaration of `WordLoop` depends on any axiom

The only exceptions are the `injEq` lemmas that Lean generates for every constructor. Each states
an equality of propositions, so it needs `propext`; nothing in `WordLoop` uses them.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `WordLoop | throwError "module `WordLoop` not found"
  for name in env.header.moduleData[idx]!.constNames do
    if name matches .str _ "injEq" then continue
    let axioms ← liftCoreM (collectAxioms name)
    unless axioms.isEmpty do
      throwError "`{name}` depends on axioms: {axioms.toList}"
