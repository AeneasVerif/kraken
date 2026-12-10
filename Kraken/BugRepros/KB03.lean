module

/-
Reproducer for **KB-03** (kraken_bugs_ledger.md):
`Kraken.Parser.stripDirectives` (`Kraken/Parser.lean`) drops every `.`-prefixed line lacking `:`,
which silently drops semantic directives (`.quad`, `.align`, `.if 0`, `.byte`, `.section .rodata`)
while retaining metadata directives containing `:` such as `.ident "GCC: (GNU) 14.2.0"`.
-/

import Kraken.Parser
meta import Kraken.Parser

open Kraken.Parser

-- Expected: `.quad` data directive must not be silently dropped.
#guard
  let out := stripDirectives ".quad 0x1234\nmovq $1, %rax\n"
  (out.splitOn ".quad").length > 1

-- Expected: `.if 0` conditional block must not be stripped leaving dead instructions live.
#guard
  let out := stripDirectives ".if 0\nmovq $99, %rax\n.endif\nmovq $1, %rax\n"
  !(out == "movq $99, %rax\nmovq $1, %rax\n")

-- Expected: inert `.ident "GCC: ..."` metadata directive should be stripped despite containing `:`.
#guard
  let out := stripDirectives ".ident \"GCC: (GNU) 14.2.0\"\nmovq $1, %rax\n"
  (out.splitOn ".ident").length == 1
