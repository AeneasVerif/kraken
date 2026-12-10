module

/-
Reproducer for **KB-PR-17** (kraken_bugs_ledger.md, live on `main` @ `bab9cac8d2`):
`Kraken/X64/LabelSet.lean:74` (and `Kraken/AArch64/LabelSet.lean:66`) includes labels inside
`.word` data directives in `Directive.usedLabels`, over-collecting data-word references as
program control-flow label dependencies.
-/

import Kraken.X64.LabelSet
meta import Kraken.X64.LabelSet

-- Expected: a data `.word` directive does not execute control flow and should not add label dependencies.
#guard
  let d : Directive := .word 4 (.label "foo")
  Directive.usedLabels d == []
