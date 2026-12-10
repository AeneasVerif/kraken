module

/-
Reproducer for **KT-08** (kraken_bugs_ledger.md):
1. `Kraken/Parser.lean` (`replaceLineComments`) blindly replaces `#` with `--` even inside
   `❰ ... ❱` antiquotations, corrupting embedded Lean expressions.
2. `Kraken/X64/Examples/IncrementDMA.lean:71` (`Effects.All`) still contains an unproved `sorry`.
-/

import Kraken.Parser
import all Kraken.X64.Examples.IncrementDMA
meta import Kraken.Parser
meta import all Kraken.X64.Examples.IncrementDMA

open Kraken.Parser

-- Expected: `#` inside `❰ ... ❱` antiquotation must NOT be rewritten into a Lean `--` comment.
#guard
  let out := replaceLineComments "#" "movq ❰a # b❱, %rax"
  (out.splitOn "❰a -- b❱").length == 1

-- Expected: `IncrementDMA.lean` (`Effects.All`) must not depend on `sorryAx`.
#eval show Lean.Meta.MetaM Unit from do
  let axs ← Lean.collectAxioms ``Effects.All
  if axs.contains ``sorryAx then
    throwError "KT-08: `Effects.All` in `Kraken/X64/Examples/IncrementDMA.lean` still uses `sorryAx`"
