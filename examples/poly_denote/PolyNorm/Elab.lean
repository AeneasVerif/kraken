module

public import LeanQbe.T.Frontend.C0
public meta import LeanQbe.T.Frontend.C0

/-!
# `PolyNorm.Elab`: `poly_c0!`, a C0 translation unit with exported bodies

`c0_decl!` keeps the bodies of the functions it elaborates private to their module. The proofs,
the `QbeUnit` and the attestation hook of this package live in other modules and read those
bodies, so `poly_c0!` elaborates the same translation unit with `forceExpose := true`, and also
emits `<fn>_wf : Func.Wf <fn>_body`.
-/

set_option autoImplicit false

namespace PolyNorm

open LeanQbe.T LeanQbe.T.Frontend.C0

public section

meta section
open Lean Elab Command

/-- Elaborate a C0 translation unit into exposed `<fn>_body`, `<fn>`, `<pfx>_fns` and
`<pfx>_module` declarations, with `<fn>_wf` well-formedness theorems. -/
def elabPolyC0 (pfx : Name) (src : String) : CommandElabM Unit :=
  elabC0Module (some pfx) src (forceExpose := true) (emitWf := true)

elab "poly_c0! " pfx:ident src:str : command =>
  elabPolyC0 pfx.getId src.getString

end

end

end PolyNorm
