module

public import LeanQbe.T.Frontend.C0
public meta import LeanQbe.T.Frontend.C0

/-!
# `RegexC0.Elab`: elaborate a C0 source file with exported bodies

`rx_c0_file! pfx "path"` reads a C0 translation unit from `path` (relative to the package root)
and elaborates it like `c0_decl!`, but with `forceExpose := true`, so that the proofs in other
modules can read the function bodies, and with `<fn>_wf : Func.Wf <fn>_body` theorems.

The paths are read relative to the package root (the working directory of `lake build`). Lake
tracks both files: `lakefile.lean` declares them as `input_file`s, and every module of `RegexC0`
`needs` them.
-/

set_option autoImplicit false

namespace RegexC0

open LeanQbe.T LeanQbe.T.Frontend.C0

public section

meta section
open Lean Elab Command

/-- `rx_c0_header_file! "name.h" "path"`: register the C0 header `name.h` from a file, like
`c0_header! "name.h" "<contents>"`. -/
elab "rx_c0_header_file! " name:str path:str : command => do
  let src ← IO.FS.readFile path.getString
  elabCommand (← `(c0_header! $name:str $(Syntax.mkStrLit src):str))

elab "rx_c0_file! " pfx:ident path:str : command => do
  let src ← IO.FS.readFile path.getString
  elabC0Module (some pfx.getId) src (forceExpose := true) (emitWf := true)

end

end

end RegexC0
