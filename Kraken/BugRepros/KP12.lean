module

/-
Reproducer for **KP-12** (kraken_bugs_ledger.md, Issue #319):
`Kraken/X64/PrintIntel.lean` prints arithmetic symbolic immediates as `OFFSET (ext_sym + 4)` and
`OFFSET (b - a)`. LLVM/Clang strictly rejects outer parentheses after `OFFSET`.
-/

import Kraken.X64.PrintIntel
meta import Kraken.X64.PrintIntel

-- Expected: `PrintIntel` must not emit `OFFSET (...)` with outer parentheses rejected by Clang.
#guard
  let s1 := toString (Instr.regular .W64 .W64
    (.mov (.reg (.low .rax .W64)) (.imm (.add (.label "ext_sym") (.int64 4)))))
  let s2 := toString (Instr.regular .W64 .W64
    (.mov (.reg (.low .rax .W64)) (.imm (.sub (.label "b") (.label "a")))))
  (s1.splitOn "OFFSET (").length == 1 && (s2.splitOn "OFFSET (").length == 1
