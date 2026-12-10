module

/-
Reproducer for **KP-03** (kraken_bugs_ledger.md):
`Kraken/X64/PrintIntel.lean` drops operand width on `.push (.imm _)`: 16-bit `pushw $0x1234`
(`RSP -= 2`) prints identically to 64-bit `pushq $0x1234` (`push 4660`, `RSP -= 8`)!
-/

import Kraken.X64.PrintIntel
meta import Kraken.X64.PrintIntel

-- Expected: 16-bit `pushw $0x1234` must not print identically to 64-bit `pushq $0x1234`.
#guard
  let s16 := toString (Instr.regular .W64 .W16 (.push (.imm (.int64 0x1234))))
  let s64 := toString (Instr.regular .W64 .W64 (.push (.imm (.int64 0x1234))))
  s16 != s64
