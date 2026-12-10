module

/-
Reproducer for **KB-16** (kraken_bugs_ledger.md):
In GNU `as 2.47`, an unterminated `"` in a `#` preprocessor linemarker (`# 1 "foo.c\nmovq $1, %rax`)
swallows the following line (assembling 0 bytes with `rc=0`), whereas Kraken's `replaceLineComments`
converts `#` to `--` and silently executes `movq $1, %rax`!
-/

import Kraken.X64.Parser
meta import Kraken.X64.Parser

open Kraken.X64.Parser

-- Expected: unterminated `"` in `#` linemarker must fail closed (return `.error`), not silently parse the next line.
#eval show IO Unit from do
  let src := "# 1 \"foo.c\nmovq $1, %rax\n"
  match ← (Kraken.X64.Parser.parse src).toBaseIO with
  | .ok p =>
    throw <| IO.userError s!"KB-16: unterminated quote in `#` linemarker silently accepted: {repr p}"
  | .error _ => pure ()
