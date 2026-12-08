/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0
public meta import LeanQbe.T.Frontend.C0

/-!
# `GrindCheckers.Common.Elab`: Shared `grind_c0!` Translation-Unit Elaborator

Elaborates a pure C0 translation unit `<pfx>` into exposed `<pfx>_src : String`, `<fn>_body`,
`<fn>`, `<pfx>_fns`, `<pfx>_module`, and `<fn>_wf` declarations (`forceExpose := true`,
`emitWf := true`), replacing per-checker `Elab.lean` files and `local elab *_c0!` macros.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers

open LeanQbe.T LeanQbe.T.Frontend.C0

public section

meta section
open Lean Elab Command

/-- Elaborate a C0 translation unit with exposed function bodies and `_wf` theorems. -/
def elabGrindC0 (pfx : Name) (src : String) : CommandElabM Unit :=
  elabC0Module (some pfx) src (forceExpose := true) (emitWf := true)

/-- Elaborate `<pfx>_src : String` together with exposed C0 IR and `_wf` theorems. -/
elab "grind_c0! " pfx:ident src:str : command => do
  let srcId := Lean.mkIdent (pfx.getId.appendAfter "_src")
  elabCommand (← `(@[expose] public def $srcId : String := $src))
  elabGrindC0 pfx.getId src.getString

end

end

end LeanQbe.T.Examples.GrindCheckers
