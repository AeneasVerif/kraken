module

/-
Reproducer for **KB-08** (kraken_bugs_ledger.md):
`Kraken/AArch64/Parser/Syntax.lean` defines relocation `":" aarch64_ident ":"` without `lineEq`,
so a label named after a branch mnemonic followed on the next line by `lo12:` (e.g. `b:\nlo12:\nnop`)
is silently misparsed across newlines as `b :lo12:nop`!
-/

import Kraken.AArch64.Parser
meta import Kraken.AArch64.Parser

open Kraken.AArch64.Parser

-- Expected: `b:` and `lo12:` are two labels followed by `nop` (3 directives total).
#eval show IO Unit from do
  let src := "b:\nlo12:\nnop\n"
  match ← (Kraken.AArch64.Parser.parse src).toBaseIO with
  | .ok prog =>
    let expected : Program := [.label "b", .label "lo12", .instr ⟨.W64, .NOP⟩]
    if prog != expected then
      throw <| IO.userError s!"KB-08: labels across newline misparsed as relocation: got {repr prog}"
  | .error e =>
    throw <| IO.userError s!"KB-08: parse failed on valid labels `b:\\nlo12:\\nnop`: {e}"
