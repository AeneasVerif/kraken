module

/-
Reproducer for **KB-02** (kraken_bugs_ledger.md):
`Kraken/X64/Parser/Elab.lean` (`elabMem`) subtracts `after_current_instruction` whenever
`!disp.isAppOfArity ``ConstExpr.int64 1`, erroneously cancelling `%rip` on both:
- `leaq b - a(%rip), %rax` (label difference is an absolute offset, not RIP-relative target)
- `leaq ❰myOff❱(%rip), %rax` (antiquoted `ConstExpr.int64` constant)
-/

import Kraken.X64.Parser
meta import Kraken.X64.Parser

open Kraken.X64.Parser

-- Expected: `b - a(%rip)` keeps displacement `.sub (.label "b") (.label "a")` without subtracting `.after_current_instruction`.
#guard
  let p : Program := ⸨prog| leaq b - a(%rip), %rax ⸩
  p == [.instr (.regular .W64 .W64
    (.lea (.low .rax .W64) ⟨some .rip, none, .sub (.label "b") (.label "a")⟩))]

private def myOff : ConstExpr := .int64 4

-- Expected: antiquoted constant `❰myOff❱(%rip)` keeps displacement `myOff` without subtracting `.after_current_instruction`.
#guard
  let p : Program := ⸨prog| leaq ❰myOff❱(%rip), %rax ⸩
  p == [.instr (.regular .W64 .W64
    (.lea (.low .rax .W64) ⟨some .rip, none, myOff⟩))]
