/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0
public meta import LeanQbe.T.Frontend.C0

/-!
# `Vibesat.Sym.Elab`: C0 Translation-Unit Elaborator for `VSB1`

Elaborates an acyclic C0 translation unit with `forceExpose := true` and `emitWf := true`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Sym

open LeanQbe.T LeanQbe.T.Frontend.C0

meta section
open Lean Elab Command

/-- Elaborate a C0 translation unit into exposed `<fn>_body`, `<fn>`, `<pfx>_fns`,
`<pfx>_module`, and `<fn>_wf` declarations. -/
private def elabVsbC0 (pfx : Name) (src : String) : CommandElabM Unit :=
  elabC0Module (some pfx) src (forceExpose := true) (emitWf := true)

public section
elab "vsb_c0! " pfx:ident src:str : command =>
  elabVsbC0 pfx.getId src.getString
end

end

end LeanQbe.T.Examples.Vibesat.Sym
