module

/-
Reproducer for **KB-04** (kraken_bugs_ledger.md):
`.align N` elaborates to `.instr (.regular .W64 .W64 (.nopalign N none))`, which is bound by
`Kraken.Layout.instrSize_pos : ∀ i, 0 < instrSize i` (`Kraken/Layout.lean`).
At an already 16-byte-aligned address (`0x1000`), GNU `as` emits 0 bytes for `.align 16`, so
constructing a valid 0-byte `Layout` for `.align 16` should succeed; instead `instrSize_pos`
makes it impossible (`0 < 0`).
-/

import Kraken.Layout
import Kraken.X64.Parser

open Kraken (Layout)
open Kraken.X64.Parser

private def alignProg : Program := ⸨prog|
a:
  .align 16
b:
  nop
⸩

-- Expected: an aligned layout where `.align 16` at index 1 has size 0 is valid.
@[instance_reducible] private def alignedLayout : Layout alignProg where
  start := 0x1000
  instrSize i := if i = 1 then 0 else 1  -- `.align 16` at 16-byte-aligned PC 0x1000 emits 0 bytes
  instrSize_pos := by
    intro i
    by_cases h : i = 1 <;> simp [h]
