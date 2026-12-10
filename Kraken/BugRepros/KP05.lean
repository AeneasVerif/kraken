module

/-
Reproducer for **KP-05** (kraken_bugs_ledger.md):
`Kraken/X64/PrintIntel.lean` prints `.nop n` as `.nops n` (`nop` -> `.nops 1`). In GNU `as`,
`.nops` introduces a frag-split that turns `b - a(%rip)` into `R_X86_64_PC32 *ABS*+(n-4)`,
causing a runtime `SIGSEGV`.
-/

import Kraken.X64.PrintIntel
meta import Kraken.X64.PrintIntel

-- Expected: `.nop 1` / `.nop 4` must not emit GAS frag-splitting `.nops` directives.
#guard
  let s1 := toString (Instr.regular .W64 .W64 (.nop 1))
  let s4 := toString (Instr.regular .W64 .W64 (.nop 4))
  !(s1.startsWith ".nops") && !(s4.startsWith ".nops")
