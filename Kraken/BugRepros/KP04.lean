module

/-
Reproducer for **KP-04** (kraken_bugs_ledger.md):
`Kraken/X64/Parser/Elab.lean` (`elabBinOp`) erases `movabs` into `Operation.mov`, causing both
`PrintATT` and `PrintIntel` to downgrade `movabsq $sym, %rax` (`R_X86_64_64`, 10 bytes) into
`movq $sym, %rax` (`R_X86_64_32S`, 7 bytes), breaking links above 2 GiB.
-/

import Kraken.X64.Parser
import Kraken.X64.PrintATT
meta import Kraken.X64.Parser
meta import Kraken.X64.PrintATT

open Kraken.X64.Parser

-- Expected: `movabsq $sym, %rax` is distinct from `movq $sym, %rax` and retains `movabs` when printed.
#guard
  let pMovabs : Program := ⸨prog| movabsq $sym, %rax ⸩
  let pMov    : Program := ⸨prog| movq $sym, %rax ⸩
  pMovabs != pMov && ((Kraken.X64.toATT pMovabs).splitOn "movabs").length > 1
