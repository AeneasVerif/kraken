module

/-
Reproducer for **KP-08** (kraken_bugs_ledger.md, Issue #290):
`Kraken/X64/PrintIntel.lean`, `Kraken/X64/PrintATT.lean`, and `Kraken/AArch64/Print.lean` all
print `ConstExpr.after_current_instruction` as `"."`, which in GAS evaluates to the START of the
current instruction (`before_current_instruction`), silently shifting the address by the
instruction length.
-/

import Kraken.X64.PrintATT
import Kraken.X64.PrintIntel
meta import Kraken.X64.PrintATT
meta import Kraken.X64.PrintIntel

open Kraken.X64

-- Expected: `after_current_instruction` must not print as bare `"."` (the start of the instruction).
#guard
  ConstExpr.toStr .after_current_instruction != "." &&
  ATT.const .after_current_instruction != "."
