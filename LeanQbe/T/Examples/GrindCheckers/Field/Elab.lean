/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0
public meta import LeanQbe.T.Frontend.C0

/-!
# `GrindCheckers.Field.Elab`: `field_c0!` C0 Elaboration Command

Elaborates pure C0 translation units with `forceExpose := true` and `emitWf := true` so downstream
proof and `QbeUnit` / `FastInterp` / `Native` modules can reference `<fn>_body`, `<fn>`, and
`<fn>_wf`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.Field.Elab

open LeanQbe.T LeanQbe.T.Frontend.C0

public section

meta section
open Lean Elab Command

/-- Elaborate a C0 translation unit into exposed `<pfx>_src`, `<fn>_body`, `<fn>`, `<pfx>_fns`, and
`<pfx>_module` declarations, with `<fn>_wf` well-formedness theorems. -/
def elabFieldC0 (pfx : Name) (src : String) : CommandElabM Unit :=
  elabC0Module (some pfx) src (forceExpose := true) (emitWf := true)

elab "field_c0! " pfx:ident src:str : command => do
  let srcId := Lean.mkIdent (pfx.getId.appendAfter "_src")
  elabCommand (← `(@[expose] public def $srcId : String := $src))
  elabFieldC0 pfx.getId src.getString

end

end

end LeanQbe.T.Examples.GrindCheckers.Field.Elab
