module

/-
Reproducer for **KP-06** (kraken_bugs_ledger.md, Issue #291):
`Kraken/X64/PrintATT.lean` (`ATT.const`) omits parentheses on nested `ConstExpr.sub`:
`.sub (.int64 10) (.sub (.int64 4) (.int64 1))` (value `7`) prints `"10-4-1"` (value `5`), and
`.sub (.label "L2") (.sub (.label "L1") (.label "L0"))` prints `"L2-L1-L0"`.
-/

import Kraken.X64.PrintATT
meta import Kraken.X64.PrintATT

open Kraken.X64

-- Expected: right-nested subtraction is parenthesized to preserve arithmetic value.
#guard
  let sNum := ATT.const (.sub (.int64 10) (.sub (.int64 4) (.int64 1)))
  let sLbl := ATT.const (.sub (.label "L2") (.sub (.label "L1") (.label "L0")))
  sNum != "10-4-1" && sLbl == "L2-(L1-L0)"
