module

/-
Reproducer for **KP-02** (kraken_bugs_ledger.md):
`Kraken/X64/PrintIntel.lean` emits unquoted symbol names in `.intel_syntax noprefix`, where 337
case-insensitive register and keyword tokens (`r12`, `rax`, `byte`, `qword`, `offset`, ...) capture
the symbol name and silently misassemble (e.g., `popq r12` -> `pop QWORD PTR [r12]`, dropping the
symbol relocation completely).
-/

import Kraken.X64.PrintIntel
meta import Kraken.X64.PrintIntel

-- Expected: symbols colliding with Intel registers/keywords (`r12`, `byte`) must be quoted.
#guard
  let s1 := toString (Instr.regular .W64 .W64 (.pop (.mem ⟨none, none, .label "r12"⟩)))
  let s2 := toString (Instr.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.imm (.label "byte"))))
  let s3 := toString (Instr.regular .W64 .W64 (.jcc .z "byte"))
  (s1.splitOn "\"r12\"").length > 1 && (s2.splitOn "\"byte\"").length > 1 && (s3.splitOn "\"byte\"").length > 1
