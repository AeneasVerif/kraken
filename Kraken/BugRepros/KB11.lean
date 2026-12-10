module

/-
Reproducer for **KB-11** (kraken_bugs_ledger.md):
`Kraken/AArch64/Parser/Syntax.lean` omits AAPCS64 aliases (`fp`, `ip0`, `ip1`) and uppercase
register names (`X0`..`XZR`, `SP`, `FP`, `IP0`, `IP1`), rejecting valid assembly or silently
shadowing register names as labels (e.g. KleidiAI `cmp x11, XZR`).
-/

import Kraken.AArch64.Parser
meta import Kraken.AArch64.Parser

open Kraken.AArch64.Parser

-- Expected: `fp`/`FP`/`SP`/`ip0`/`IP1`/`X0`/`XZR` parse identically to `x29`/`sp`/`x16`/`x17`/`x0`/`xzr`.
#eval show IO Unit from do
  let upper ← Kraken.AArch64.Parser.parse "stp fp, lr, [sp, #-16]!\nmov FP, SP\nadd ip0, IP1, X0\ncmp x11, XZR\n"
  let canon ← Kraken.AArch64.Parser.parse "stp x29, x30, [sp, #-16]!\nmov x29, sp\nadd x16, x17, x0\ncmp x11, xzr\n"
  if upper != canon then
    throw <| IO.userError s!"KB-11: alias/uppercase AArch64 registers diverged:\n  got:      {repr upper}\n  expected: {repr canon}"
