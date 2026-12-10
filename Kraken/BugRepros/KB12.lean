module

/-
Reproducer for **KB-12** (kraken_bugs_ledger.md):
`Kraken.X64.Parser.parse` (and `att2intel` / `krakenrunner_*` / `include_*`) elaborates raw `.S`
strings with full `TermElabM` + `evalExpr`, permitting `❰by_elab ...❱` antiquotations (arbitrary
OS command execution / file read) and typed antiquotation bypasses (`$foo:x64_imm`).
This test uses a completely harmless `by_elab pure (toExpr (0 : Int64))` payload to demonstrate
arbitrary `TermElabM` execution inside `parse` without side effects.
-/

import Kraken.X64.Parser
meta import Kraken.X64.Parser

open Kraken.X64.Parser

-- Expected: `parse` on raw assembly text must reject ALL antiquotations (`❰...❱` and `$sym:cat`).
#eval show IO Unit from do
  let payloads := [
    "movq ❰by_elab pure (Lean.toExpr (0 : Int64))❱, %rax",
    "movq $foo:x64_imm, %rax"
  ]
  for src in payloads do
    match ← (Kraken.X64.Parser.parse src).toBaseIO with
    | .ok p =>
      throw <| IO.userError s!"KB-12: raw `.S` parser accepted/executed Lean antiquotation `{src}` -> {repr p}"
    | .error _ => pure ()
