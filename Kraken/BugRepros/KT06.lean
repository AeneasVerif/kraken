module

/-
Reproducer for **KT-06** (kraken_bugs_ledger.md, Issues #146/#147):
`Kraken/SeparationTactics.lean` (`ecancel`) fails to discharge trivial goals involving
`Owned 0 a` (which equals `emp`) and eta-expanded `fun m => emp m`.
-/

import Kraken.SeparationTactics
import Kraken.Stack

open Kraken.Stack Std.ExtHashMap

-- Expected: `ecancel` cancels `Owned 0 a` (= `emp`) and commutes `A ⋆ B` to `B ⋆ A`.
example (A B : Mem 64 → Prop) (a : BitVec 64) (m : Mem 64)
    (h : (Owned 0 a ⋆ (A ⋆ B)) m) : (B ⋆ A) m := by
  ecancel
