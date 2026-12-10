module

/-
Reproducer for **KB-21** (kraken_bugs_ledger.md):
`Kraken/AArch64/Semantics.lean` evaluates `STP` as two sequential stores after mutating pre-index
writeback, so an `STP` straddling mapped `dmem` and an unmapped/MMIO second half mutates the first
half of `dmem` (`77 -> 11`) before discovering the second half is unmapped!
-/

import Kraken.AArch64.Semantics
meta import Kraken.AArch64.Semantics

open Kraken (Labels)

-- Expected: straddling `STP` must not leave the first 8 bytes at `0x1000` mutated (`77 -> 11`)
-- when the second 8 bytes (`0x1008`) fault / fall through to `nonmem_store`.
#guard
  letI : Labels := ⟨fun _ => none⟩
  let dmem0 := Mem.storeInt {} 0x1000 8 77
  let s0 : MachineData := { dmem := dmem0, regs := { X1 := 11, X2 := 22, SP := 0x1010 } }
  let eff := Operation.interp (w := .W64)
    (.STP (.low (.reg .X1) .W64) (.low (.reg .X2) .W64)
      { base := .low .SP .W64, off := .imm { imm := .int64 (-16), index := some .Pre } })
    ⟨0, 4⟩ s0 (fun s' => .done ⟨s', 4⟩) (fun pc s' => .done ⟨s', pc⟩)
  match eff with
  | .require_write_access _ ok1 =>
    match ok1 () with
    | .require_write_access _ ok2 =>
      match ok2 () with
      | .unimplemented _ => true
      | .nonmem_store dm _ _ _ => Mem.loadInt dm 0x1000 8 == some 77
      | _ => false
    | _ => false
  | _ => false
