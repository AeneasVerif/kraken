module

/-
Reproducer for **KB-22** (kraken_bugs_ledger.md):
`Kraken/AArch64/Semantics.lean` omits the ARMv8 4-byte PC alignment check (`PC % 4 == 0`) on
`BR`, `BLR`, and `RET`, allowing `RET` to jump to unaligned address `0x1002` (where
`Directives.interp []` then stutters forever instead of raising a PC Alignment Fault).
-/

import Kraken.AArch64.Semantics
meta import Kraken.AArch64.Semantics

open Kraken (Labels)

-- Expected: `RET` to unaligned address `0x1002` must fault (not return `.done` at `0x1002`).
#guard
  letI : Labels := ⟨fun _ => none⟩
  let s0 : MachineData := { regs := { X30 := 0x1002 } }
  let eff := Operation.interp (w := .W64) (.RET .X30) ⟨0, 4⟩ s0
    (fun s' => .done ⟨s', 4⟩) (fun pc s' => .done ⟨s', pc⟩)
  match eff with
  | .done _ => false
  | _ => true
