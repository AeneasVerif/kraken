/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0
public meta import LeanQbe.T.Frontend.C0

/-!
# `GrindCheckers.AC.Elab`: C0 translation-unit elaborator with exposed function bodies

Elaborates an acyclic C0 translation unit with `forceExpose := true` and `emitWf := true` so
downstream WP, `QbeUnit`, `FastInterp`, and `Realization` modules can inspect `<fn>_body` and
reuse `<fn>_wf`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.AC

open LeanQbe.T LeanQbe.T.Frontend.C0

public section

meta section
open Lean Elab Command

/-- Elaborate a C0 translation unit into exposed `<fn>_body`, `<fn>`, `<pfx>_fns`,
`<pfx>_module`, and `<fn>_wf` declarations. -/
def elabAcC0 (pfx : Name) (src : String) : CommandElabM Unit :=
  elabC0Module (some pfx) src (forceExpose := true) (emitWf := true)

elab "ac_c0! " pfx:ident src:str : command =>
  elabAcC0 pfx.getId src.getString

end

end

end LeanQbe.T.Examples.GrindCheckers.AC
