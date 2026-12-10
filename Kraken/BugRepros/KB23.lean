module

/-
Reproducer for **KB-23** (kraken_bugs_ledger.md):
`Kraken/AArch64/Parser/Elab.lean` accepts ARMv8-illegal `al` and `nv` condition codes on
`cset`, `csetm`, `cinc`, `cinv`, and `cneg` (rejected by GNU `as`, Clang, and ARM DDI 0487 C6.2.72)
and inverts `.AL -> .NV`, silently compiling `cset x0, al` to `CSINC x0, xzr, xzr, .NV` (`x0 := 0`).
-/

import Kraken.AArch64.Parser
meta import Kraken.AArch64.Parser

open Kraken.AArch64.Parser

-- Expected: `al` and `nv` conditions are illegal on `cset`/`csetm`/`cinc`/`cinv`/`cneg` and must error.
/-- error: -/
#guard_msgs (substring := true) in
#check ⸨prog| cset x0, al ⸩

/-- error: -/
#guard_msgs (substring := true) in
#check ⸨prog| cset x0, nv ⸩

/-- error: -/
#guard_msgs (substring := true) in
#check ⸨prog| cinc x0, x1, al ⸩

/-- error: -/
#guard_msgs (substring := true) in
#check ⸨prog| cneg x0, x1, nv ⸩
