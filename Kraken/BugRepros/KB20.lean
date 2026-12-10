module

/-
Reproducer for **KB-20** (kraken_bugs_ledger.md):
`Kraken.Stack.Owned n a` (`Kraken/Stack.lean`) omits `n ≤ 2 ^ 64`, making `Owned (2 ^ 64 + 1) a`
satisfiable even though indices `0` and `2 ^ 64` silently alias modulo `2 ^ 64` in `List.At`.
-/

import Kraken.Stack

open Kraken.Stack

-- Expected: no memory can own more than `2 ^ 64` bytes (the entire 64-bit address space).
example (m : Mem 64) (h : Owned (2 ^ 64 + 1) 0 m) : False := by
  simp [Owned] at h
  omega
