module

/-
Reproducer for **KB-01b** (kraken_bugs_ledger.md):
1. `Kraken/X64/Parser/Elab.lean` (`elabImmOperand`) called `n.getNat` instead of `getAsmNat`
   on `rorx $sym ± octal`, parsing `010` as `+10` instead of GAS octal `+8` (and `033` as `33`
   instead of `27`).
2. `Kraken/Parser.lean` (`getAsmNat`) falls back to Lean `TSyntax.getNat`, accepting Lean-only
   underscores (`0_10`), `0o10`, and invalid octal digits (`08`). This is not considered an issue
   per `GUIDELINES.md` ("Do not model assembly validation"): assemblers (`as`, GNU `as`) reject
   all of these forms and agree with `getAsmNat` on every valid numeric literal.
-/

import Kraken.X64.Parser
meta import Kraken.X64.Parser

open Kraken.X64 Kraken.X64.Parser

-- Expected: `010` is octal 8 and `033` is octal 27 (matching GNU as).
#guard
  let p : Program := ⸨prog| rorxq $foo + 010, %rax, %rbx ⸩
  p == [.instr (.regular .W64 .W64
    (.rorx (.low .rbx .W64) (.reg (.low .rax .W64)) (.add (.label "foo") (.int64 8))))]

#guard
  let p : Program := ⸨prog| rorxq $foo - 033, %rax, %rcx ⸩
  p == [.instr (.regular .W64 .W64
    (.rorx (.low .rcx .W64) (.reg (.low .rax .W64)) (.sub (.label "foo") (.int64 27))))]
