module

/-
Reproducer for **KP-13** (kraken_bugs_ledger.md):
`Kraken/AArch64/Print.lean` prints `ADRP d (.pg_hi21 (.label "sym"))` as `adrp x8, :pg_hi21:sym`,
which LLVM/Clang 18 & 23 reject (`expect relocation specifier`). Bare `adrp x8, sym` assembles to
identical `.text` and `R_AARCH64_ADR_PREL_PG_HI21` under both GNU `as` and Clang.
-/

import Kraken.AArch64.Print
meta import Kraken.AArch64.Print

open Kraken.AArch64

-- Expected: `ADRP` prints `adrp x8, sym` without the Clang-rejected `:pg_hi21:` prefix.
#guard
  Print.instr ⟨.W64, .ADRP (.low (.reg .X8) .W64) (.pg_hi21 (.label "sym"))⟩ == "adrp x8, sym"
