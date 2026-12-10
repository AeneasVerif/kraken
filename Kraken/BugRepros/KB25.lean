module

/-
Reproducer for **KB-25** (kraken_bugs_ledger.md):
`Kraken/X64/Semantics.lean` (`MachineData.load` / `MachineData.store`, and identically in
`Kraken/AArch64/Semantics.lean`) dispatches solely on `Mem.loadInt = none`, routing a partially
mapped (`dmem`/MMIO straddling) access wholly to `.nonmem_load` / `.nonmem_store` — shadowing
the mapped `dmem` bytes and leaving `dmem` stale!
-/

import Kraken.X64.Semantics
meta import Kraken.X64.Semantics

open Kraken (Labels)

-- Expected: an 8-byte load/store straddling 4 mapped `dmem` bytes (`0x1000..0x1004`) and 4 unmapped
-- bytes (`0x1004..0x1008`) must NOT dispatch wholly to `.nonmem_load` / `.nonmem_store`.
#guard
  letI : Labels := ⟨fun _ => none⟩
  let dmem0 := Mem.storeInt {} 0x1000 4 0x12345678
  let s0 : MachineData := { dmem := dmem0 }
  let eLoad := s0.load 0x1000#64 .W64 (fun _ s' => .done ⟨s', 0⟩)
  let eStore := s0.store 0x1000#64 (w := .W64) 0xabcdef01#64 (fun s' => .done ⟨s', 0⟩)
  let notNonmem : Effects → Bool
    | .require_read_access _ ok => match ok () with | .nonmem_load .. => false | _ => true
    | .require_write_access _ ok => match ok () with | .nonmem_store .. => false | _ => true
    | _ => true
  notNonmem eLoad && notNonmem eStore
