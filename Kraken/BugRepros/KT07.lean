module

/-
Reproducer for **KT-07** (kraken_bugs_ledger.md):
1. `Kraken/AArch64/Print.lean` (`immConst`) prints symbolic immediates with a leading `#`
   (`add x0, x1, #sym`), breaking `Kraken.AArch64.Print`'s own round-trip invariant
   `parse (print p) = .ok p` (and failing Clang across 28 forms).
2. (Related: `Kraken/X64/PrintIntel.lean:246` also defines a duplicate `ToString (Operation w)`
   instance instead of `ToString (AvxOperation w)`.)
-/

import Kraken.AArch64.Parser
import Kraken.AArch64.Print
meta import Kraken.AArch64.Parser
meta import Kraken.AArch64.Print

open Kraken.AArch64 Kraken.AArch64.Parser

-- Expected: `print` output for `add x0, x1, sym` round-trips cleanly through `parse`.
#eval show IO Unit from do
  let p : Program := ⸨prog| add x0, x1, sym ⸩
  let printed := Kraken.AArch64.print p
  match ← (Kraken.AArch64.Parser.parse printed).toBaseIO with
  | .ok p' =>
    if p' != p then
      throw <| IO.userError s!"KT-07: round-trip AST mismatch for `{printed}`"
  | .error e =>
    throw <| IO.userError s!"KT-07: printed AArch64 `{printed}` failed to re-parse: {e}"
