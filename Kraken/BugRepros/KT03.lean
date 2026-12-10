module

/-
Reproducer for **KT-03** (kraken_bugs_ledger.md):
`Kraken/AArch64/Parser/Elab.lean` (`elabMem`) computes `2 ^ amount` BEFORE validating that
`amount` is in the legal ARMv8 shift range (`0..3`), causing an immediate `INTERNAL PANIC` /
OOM DoS on large shift amounts (e.g. `#4294967296`).
-/

import Kraken.AArch64.Parser
meta import Kraken.AArch64.Parser

open Kraken.AArch64.Parser

-- Expected: out-of-range shift amount produces a normal elaboration error, NOT `INTERNAL PANIC`.
/-- error: shift -/
#guard_msgs (substring := true) in
#check ⸨mem| [x0, x1, lsl #4294967296] ⸩
