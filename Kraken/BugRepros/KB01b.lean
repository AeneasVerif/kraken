module

/-
Reproducer for **KB-01b** (kraken_bugs_ledger.md):
1. `Kraken/X64/Parser/Elab.lean` (`elabImmOperand`) still calls `n.getNat` instead of `getAsmNat`
   on `rorx $sym ± octal`, parsing `010` as `+10` instead of GAS octal `+8` (and `033` as `33`
   instead of `27`).
2. `Kraken/Parser.lean` (`getAsmNat`) falls back to Lean `TSyntax.getNat`, accepting Lean-only
   underscores (`0_10` silently truncated to `0`), `0o10`, and invalid octal digits (`08`).
-/

import Kraken.X64.Parser
meta import Kraken.X64.Parser

open Kraken.X64.Parser

-- Expected: `010` is octal 8 and `033` is octal 27 (matching GNU as).
#guard
  let p : Program := ⸨prog| rorxq $foo + 010, %rax, %rbx ⸩
  p == [.instr (.regular .W64 .W64
    (.rorx (.low .rbx .W64) (.reg (.low .rax .W64)) (.add (.label "foo") (.int64 8))))]

#guard
  let p : Program := ⸨prog| rorxq $foo - 033, %rax, %rcx ⸩
  p == [.instr (.regular .W64 .W64
    (.rorx (.low .rcx .W64) (.reg (.low .rax .W64)) (.sub (.label "foo") (.int64 27))))]

-- Expected: Lean-only underscore literals, `0o10`, and invalid octal `08` are rejected.
#eval show IO Unit from do
  for src in ["movq $0_10, %rax", "movq $08, %rax", "movq $0o10, %rax"] do
    match ← (Kraken.X64.Parser.parse src).toBaseIO with
    | .ok p => throw <| IO.userError s!"KB-01b: invalid GAS numeric literal accepted: `{src}` -> {repr p}"
    | .error _ => pure ()
