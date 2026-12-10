module

/-
Reproducer for **KB-24** (kraken_bugs_ledger.md):
`Kraken/AArch64/Parser/Elab.lean` accepts multiple ARMv8-illegal encodings rejected by both
GNU `as` and Clang:
- out-of-range 32-bit logical immediates (`and w0, w1, #0x100000001`)
- bare 32-bit register memory index (`ldr w0, [x1, w2]`)
- `Wn` with `lsl` (`ldr x0, [x1, w2, lsl #3]`)
- `uxtx` memory modifier (`ldr x0, [x1, x2, uxtx]`)
- bare `lsl` without shift amount (`ldr x0, [x1, x2, lsl]`)
-/

import Kraken.AArch64.Parser
meta import Kraken.AArch64.Parser

open Kraken.AArch64.Parser

-- Expected: all 5 ARMv8-illegal forms must be rejected by `parse`.
#eval show IO Unit from do
  let illegal := [
    "and w0, w1, #0x100000001",
    "ldr w0, [x1, w2]",
    "ldr x0, [x1, w2, lsl #3]",
    "ldr x0, [x1, x2, uxtx]",
    "ldr x0, [x1, x2, lsl]"
  ]
  for src in illegal do
    match ← (Kraken.AArch64.Parser.parse src).toBaseIO with
    | .ok p => throw <| IO.userError s!"KB-24: illegal AArch64 form accepted: `{src}` -> {repr p}"
    | .error _ => pure ()
