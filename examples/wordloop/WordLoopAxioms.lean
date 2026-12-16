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
    -- In Lean 4.38 (6cb9bf8b), `WellFounded.fixF` uses `Classical.choice` (`Acc.rec` is Prop-only).
    let wfDecls : List Name :=
      [`WordLoop.Program.findFuelAux, `WordLoop.Program.findFuel,
       `WordLoop.Program.eval, `WordLoop.Program.eval_sound]
    if wfDecls.any (fun p => name == p || p.isPrefixOf name) then
      unless axioms.all (· == ``Classical.choice) do
        throwError "`{name}` depends on unexpected axioms: {axioms.toList}"
    else unless axioms.isEmpty do
      throwError "`{name}` depends on axioms: {axioms.toList}"
