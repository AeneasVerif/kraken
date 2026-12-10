module

/-
Reproducer for **KP-16** (kraken_bugs_ledger.md):
`Kraken/X64/PrintATT.lean` and `Kraken/X64/PrintIntel.lean` print `addr32` (`aw = .W32`)
`%rip`-relative memory operands as `%rip` / `rip` instead of `%eip` / `eip`, silently dropping
the `0x67` address-size override prefix on round-trip.
-/

import Kraken.X64.PrintATT
import Kraken.X64.PrintIntel
meta import Kraken.X64.PrintATT
meta import Kraken.X64.PrintIntel

open Kraken.X64

-- Expected: 32-bit address-size RIP-relative operand prints `%eip` (AT&T) and `eip` (Intel).
#guard
  ATT.addr .W32 ⟨some .rip, none, .label "sym"⟩ == "sym(%eip)" &&
  ((AddrExpr.toStr ⟨some .rip, none, .label "sym"⟩ .W32).splitOn "eip").length > 1
