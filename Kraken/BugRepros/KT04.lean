module

/-
Reproducer for **KT-04** (kraken_bugs_ledger.md):
Pretty-printing / delaborating a 520-directive `Program` blows the default recursion depth
(`maximum recursion depth has been reached`) due to non-tail-recursive list spine delaboration.
-/

import Kraken.X64.Parser
meta import Kraken.X64.Parser

open Kraken.X64.Parser

private def bigProg : Program :=
  List.replicate 520 (.instr (.regular .W64 .W64 (.nop 1)))

-- Expected: pretty-printing a 520-instruction program succeeds within default `maxRecDepth`.
#eval show Lean.Meta.MetaM Unit from do
  let e := Lean.toExpr bigProg
  let fmt ← Lean.PrettyPrinter.ppExpr e
  if fmt.pretty.isEmpty then
    throwError "KT-04: empty pretty-printer output"
