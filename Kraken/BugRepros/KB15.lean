module

/-
Reproducer for **KB-15** (kraken_bugs_ledger.md):
`Kraken/X64/Parser/Elab.lean` (`getAntiquotSym`) silently strips extra `$` prefixes and Lean
guillemets `«»`, renaming distinct GAS symbols (`$$foo`, `$«foo»`) into `ConstExpr.label "foo"`.
-/

import Kraken.X64.Parser
meta import Kraken.X64.Parser

open Kraken.X64.Parser

-- Expected: `movq $$foo, %rax` and `movq $«foo», %rax` must NOT silently parse as `ConstExpr.label "foo"`.
#eval show IO Unit from do
  for src in ["movq $$foo, %rax\n", "movq $«foo», %rax\n"] do
    match ← (Kraken.X64.Parser.parse src).toBaseIO with
    | .ok [.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.imm (.label "foo"))))] =>
      throw <| IO.userError s!"KB-15: `{src}` was silently renamed to `ConstExpr.label \"foo\"`"
    | .ok _ => pure ()
    | .error _ => pure ()
