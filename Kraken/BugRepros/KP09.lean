module

/-
Reproducer for **KP-09** (kraken_bugs_ledger.md):
`Kraken/AArch64/Print.lean` prints `.int64` offsets for `ADR` and `ADRP` with a leading `#`
(`adr x0, #0`, `adrp x0, #4096`), which GNU `as` rejects (`syntax error` / unexpected `#`).
-/

import Kraken.AArch64.Print
meta import Kraken.AArch64.Print

open Kraken.AArch64

-- Expected: numeric `ADR`/`ADRP` targets are printed without `#`.
#guard
  Print.instr ⟨.W64, .ADR (.low (.reg .X0) .W64) (.int64 0)⟩ == "adr x0, 0" &&
  Print.instr ⟨.W64, .ADRP (.low (.reg .X0) .W64) (.int64 4096)⟩ == "adrp x0, 4096"
