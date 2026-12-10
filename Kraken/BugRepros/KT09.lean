module

/-
Reproducer for **KT-09** (kraken_bugs_ledger.md, Issues #270/#332, PR #341):
1. Standard AT&T indirect jumps/calls `jmp *%rax` and `call *%rax` are rejected by the X64 parser.
2. Tab-indented compiler assembly (`\taddq\t%rax, %rbx\n`) is rejected by `parse`.
3. Windows `CRLF` line endings (`movq $1, %rax\r\n`) are rejected by `parse`.
-/

import Kraken.X64.Parser
meta import Kraken.X64.Parser

open Kraken.X64.Parser

-- Expected: standard AT&T `jmp *%rax`, tab-indented assembly, and CRLF input all parse cleanly.
#eval show IO Unit from do
  let validInputs := [
    ("indirect_star_jmp", "jmp *%rax\n"),
    ("indirect_star_call", "call *%rax\n"),
    ("tab_indented", "\taddq\t%rax, %rbx\n"),
    ("crlf_lines", "movq $1, %rax\r\n")
  ]
  for (tag, src) in validInputs do
    match ← (Kraken.X64.Parser.parse src).toBaseIO with
    | .ok _ => pure ()
    | .error e =>
      throw <| IO.userError s!"KT-09 ({tag}): valid AT&T assembly rejected: {e}"
