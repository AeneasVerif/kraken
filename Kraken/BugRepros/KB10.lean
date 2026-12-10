module

/-
Reproducer for **KB-10** (kraken_bugs_ledger.md):
`Kraken/AArch64/Parser/Elab.lean` (`regIndex?` and `gpr?`) match syntactic `RegOrZr.low` /
`RegOrSp.low` without reducing via `whnf`, allowing antiquoted register aliases to bypass
ARMv8 `CONSTRAINED UNPREDICTABLE` checks (`checkWriteback` and `checkLdpRegisters`).
-/

import Kraken.AArch64.Parser
meta import Kraken.AArch64.Parser

open Kraken.AArch64.Parser

private def r0 : RegOrZr .W64 := ⸨reg| x0 ⸩

-- Expected: writeback base register `x0` is also the transfer register `❰r0❱` -> must error.
/-- error: unpredictable: writeback base register is also a transfer register -/
#guard_msgs (substring := true) in
#check ⸨prog| ldr ❰r0❱, [x0, #8]! ⸩

-- Expected: `ldp` loading two identical transfer registers `❰r0❱, x0` -> must error.
/-- error: unpredictable -/
#guard_msgs (substring := true) in
#check ⸨prog| ldp ❰r0❱, x0, [x1] ⸩
