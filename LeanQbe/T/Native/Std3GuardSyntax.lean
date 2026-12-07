module

public import LeanQbe.T.Native.Std3GuardElab
public meta import Lean
public meta import LeanQbe.T.Native.Std3GuardElab

/-!
# User-Facing Syntax Sugar for `Std3Guard` (`LeanQbe.T.Native.Std3GuardSyntax`)

Non-TCB tactic and command syntax/elaboration wrappers (`assert_std3`, `#assert_std3`) split out of
the TCB-capped `Std3GuardElab.lean` core (`<= 480` code lines) and re-exported by
`LeanQbe.T.Native.Std3Guard`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Native.Std3Guard

/-- Tactic verifying that `<term>` is a closed, kernel-valid, `std3`-only term. -/
syntax (name := assertStd3Tactic) "assert_std3 " term : tactic

/-- Command verifying that a declaration name or closed term is valid in a `std3`-only env. -/
syntax (name := hashAssertStd3Cmd) "#assert_std3 " term : command

/-- Top-level declaration-checking command verifying `<ident>` is valid in a `std3`-only env. -/
syntax (name := assertStd3Cmd) "assert_std3 " ident : command

end LeanQbe.T.Native.Std3Guard

end

public meta section

namespace LeanQbe.T.Native.Std3Guard

open Lean Elab Meta Tactic Command

@[tactic assertStd3Tactic]
def elabAssertStd3Tactic : Tactic := fun stx => do
  let termStx := stx[1]
  withMainContext do
    let e ← Term.withoutErrToSorry <| Term.elabTerm termStx none
    Term.synthesizeSyntheticMVarsNoPostponing
    ensureStd3Closed e

@[command_elab assertStd3Cmd]
def elabAssertStd3Cmd : CommandElab := fun stx => do
  let idStx := stx[1]
  let declName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo idStx
  liftCoreM <| checkDeclStd3 declName

@[command_elab hashAssertStd3Cmd]
def elabHashAssertStd3Cmd : CommandElab := fun stx => do
  let termStx := stx[1]
  if termStx.isIdent then
    let resolved? ←
      try
        let nm ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo termStx
        pure (some nm)
      catch _ =>
        pure none
    if let some declName := resolved? then
      liftCoreM <| checkDeclStd3 declName
      return
  liftTermElabM do
    let e ← Term.withoutErrToSorry <| Term.elabTerm termStx none
    Term.synthesizeSyntheticMVarsNoPostponing
    ensureStd3Closed e

end LeanQbe.T.Native.Std3Guard

end
