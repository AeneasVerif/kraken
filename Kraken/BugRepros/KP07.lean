module

/-
Reproducer for **KP-07** (kraken_bugs_ledger.md, PR #341):
`Kraken/X64/PrintATT.lean` (`ATT.target`) omits the mandatory `*` prefix on indirect `.reg` and
`.mem` branch/call targets, emitting `call %rax` / `jmp (%rsp)` (rejected by Clang) and
`call tgt` (silently assembling direct `e8` instead of indirect `ff 14 25`!).
-/

import Kraken.X64.PrintATT
meta import Kraken.X64.PrintATT

open Kraken.X64

-- Expected: indirect register and memory targets carry the AT&T `*` prefix.
#guard
  ATT.target .W64 (.reg (.low .rax .W64)) == "*%rax" &&
  ATT.target .W64 (.mem ⟨some (.reg .rsp), none, .int64 0⟩) == "*(%rsp)" &&
  ATT.target .W64 (.mem ⟨none, none, .label "tgt"⟩) == "*tgt"
