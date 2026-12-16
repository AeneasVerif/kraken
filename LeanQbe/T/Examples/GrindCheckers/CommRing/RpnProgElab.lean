/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Common.Elab
public import LeanQbe.T.Examples.GrindCheckers.CommRing.RpnProgCommon
public meta import LeanQbe.T.Examples.GrindCheckers.Common.Elab
public meta import LeanQbe.T.Examples.GrindCheckers.CommRing.RpnProgCommon

/-!
# `GrindCheckers.CommRing.RpnProgElab`: Elaborators for `mkCommRingRpnProg` Profiles

Elaborates `crpBv64CoreSrc` and `crpIntCoreSrc` (built by `mkCommRingRpnProg` in `RpnProgCommon`)
into exposed `<pfx>_src`, `<fn>_body`, `<fn>`, `<pfx>_fns`, `<pfx>_module`, and `<fn>_wf`
declarations without `unsafe` or reflection.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open LeanQbe.T.Examples.GrindCheckers

public section

/-- Elaborate Profile A (`crpBv64Core`) from `mkCommRingRpnProg bv64RpnProgCfg`. -/
syntax (name := elabCrpBv64CoreCmd) "elab_crp_bv64_core!" : command

/-- Elaborate Profile B (`crpIntCore`) from `mkCommRingRpnProg intRpnProgCfg`. -/
syntax (name := elabCrpIntCoreCmd) "elab_crp_int_core!" : command

meta section
open Lean Elab Command

/-- Emit `@[expose] public def <pfx>_src : String := <src>` and elaborate `src` via `elabGrindC0`.
-/
def emitCommRingRpnC0 (pfx : Name) (src : String) : CommandElabM Unit := do
  let srcId := Lean.mkIdent (pfx.appendAfter "_src")
  elabCommand (← `(@[expose] public def $srcId : String := $(Lean.Syntax.mkStrLit src)))
  elabGrindC0 pfx src

@[command_elab elabCrpBv64CoreCmd] def elabCrpBv64Core : CommandElab := fun _ =>
  emitCommRingRpnC0 `crpBv64Core crpBv64CoreSrc

@[command_elab elabCrpIntCoreCmd] def elabCrpIntCore : CommandElab := fun _ =>
  emitCommRingRpnC0 `crpIntCore crpIntCoreSrc

end

end

end LeanQbe.T.Examples.GrindCheckers.CommRing
