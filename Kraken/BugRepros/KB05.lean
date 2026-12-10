module

/-
Reproducer for **KB-05** (kraken_bugs_ledger.md):
`Kraken/Parser.lean` (`asmIdentToken`) lexes bare `.` as an identifier, so bare `.` in assembly
constant expressions elaborates to `ConstExpr.label "."` instead of
`ConstExpr.before_current_instruction`.
-/

import Kraken.X64.Parser
meta import Kraken.X64.Parser

open Kraken.X64.Parser

-- Expected: bare `.` represents the current location counter (`before_current_instruction`), not a label named `"."`.
#guard
  let c : ConstExpr := ⸨const| . ⸩
  c == ConstExpr.before_current_instruction
