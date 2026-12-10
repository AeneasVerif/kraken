module

/-
Reproducer for **KB-13(b)** (kraken_bugs_ledger.md):
`Kraken/AArch64/Parser/Elab.lean` (`checkLiteralPoolImmediate .W32`) rejects valid unsigned
32-bit literal pool immediates in `0x80000000..0xffffffff` (such as `ldr w0, =0x80000000`).
-/

import Kraken.AArch64.Parser
meta import Kraken.AArch64.Parser

open Kraken.AArch64.Parser

-- Expected: `ldr w0, =0x80000000` and `ldr w0, =0xffffffff` are legal 32-bit literal pool loads.
#guard
  let p : Program := ⸨prog|
    ldr w0, =0x80000000
    ldr w1, =0xffffffff
  ⸩
  p.length == 2
