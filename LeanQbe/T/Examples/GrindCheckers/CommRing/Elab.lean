/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0
public meta import LeanQbe.T.Frontend.C0

/-!
# `GrindCheckers.CommRing.Elab`: `crp_c0!` Elaborator

Elaborates a C0 translation unit into exposed `<fn>_body`, `<fn>`, `<pfx>_fns`, `<pfx>_module`,
and `<fn>_wf` declarations (matching `PolyNorm.Elab`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open LeanQbe.T LeanQbe.T.Frontend.C0

public section

meta section
open Lean Elab Command

/-- Elaborate a C0 translation unit with exposed bodies and automatic `_wf` theorems. -/
def elabCrpC0 (pfx : Name) (src : String) : CommandElabM Unit :=
  elabC0Module (some pfx) src (forceExpose := true) (emitWf := true)

elab "crp_c0! " pfx:ident src:str : command =>
  elabCrpC0 pfx.getId src.getString

end

end

end LeanQbe.T.Examples.GrindCheckers.CommRing
