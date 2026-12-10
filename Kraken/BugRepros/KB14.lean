module

/-
Reproducer for **KB-14** (kraken_bugs_ledger.md):
Kraken feeds raw GAS into Lean's tokenizer, where `--` starts a Lean line comment. Valid
zero-warning GAS `expr--expr` (subtraction of a negative operand, e.g. `pushq $1--2` = `pushq $3`,
`jmp a--4` = `jmp a+4`) is silently truncated to `pushq $1` / `jmp a`!
-/

import Kraken.X64.Parser
meta import Kraken.X64.Parser

open Kraken.X64.Parser

-- Expected: `pushq $1--2` must either parse as `$3` or fail closed — NEVER silently parse as `$1`.
#eval show IO Unit from do
  match ← (Kraken.X64.Parser.parse "pushq $1--2\n").toBaseIO with
  | .ok [.instr (.regular .W64 .W64 (.push (.imm (.int64 1))))] =>
    throw <| IO.userError "KB-14: GAS `pushq $1--2` was silently truncated to `pushq $1` by Lean `--` comment leak"
  | .ok _ => pure ()
  | .error _ => pure ()
