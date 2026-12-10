module

/-
Reproducer for **KB-07** (kraken_bugs_ledger.md):
On x86-64 GAS, `/` at the start of a statement begins a single-line comment. Because Kraken feeds
raw GAS into Lean's tokenizer, a statement-start `/- ...` comment is swallowed as a Lean block
comment `/- ... -/`, silently deleting subsequent live instructions until a later `-/`!
-/

import Kraken.X64.Parser
meta import Kraken.X64.Parser

open Kraken.X64.Parser

-- Expected: `/- comment` only comments out line 1; both `movq $99, %rax` and `movq $1, %rbx` survive.
#eval show IO Unit from do
  let src := "/- GAS line comment\nmovq $99, %rax\n# -/\nmovq $1, %rbx\n"
  match ← (Kraken.X64.Parser.parse src).toBaseIO with
  | .ok prog =>
    if prog.length != 2 then
      throw <| IO.userError s!"KB-07: live instruction deleted by Lean block-comment leak: expected 2 instrs, got {prog.length}: {repr prog}"
  | .error e =>
    throw <| IO.userError s!"KB-07: parse failed on valid GAS '/' comment: {e}"
