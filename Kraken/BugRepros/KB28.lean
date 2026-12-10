module

/-
Reproducer for **KB-28** (kraken_bugs_ledger.md):
`Kraken/AArch64/Parser/Elab.lean` accepts `:lo12:` / `:pg_hi21:` relocation specifiers in invalid
operand slots (`b`, `cbz`, `sub`, `adrp :lo12:`, `ldur`, `movz`). Live Clang 23 silently accepts
`b :lo12:sym` / `cbz x0, :lo12:sym` and drops `:lo12:` emitting a full PC-relative branch, causing
silent jump-target divergence from Kraken's `addr &&& 0xfff`!
-/

import Kraken.AArch64.Parser
meta import Kraken.AArch64.Parser

open Kraken.AArch64.Parser

-- Expected: invalid relocation specifiers in branch/arith/ldur/movz/adrp slots must be rejected.
#eval show IO Unit from do
  let illegal := [
    "b :lo12:sym",
    "cbz x0, :lo12:sym",
    "sub x0, x1, :lo12:sym",
    "adrp x0, :lo12:sym",
    "ldur x0, [x1, :lo12:sym]",
    "movz x0, :lo12:sym"
  ]
  for src in illegal do
    match ← (Kraken.AArch64.Parser.parse src).toBaseIO with
    | .ok p => throw <| IO.userError s!"KB-28: illegal AArch64 relocation accepted: `{src}` -> {repr p}"
    | .error _ => pure ()
