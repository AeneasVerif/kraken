module

/-
Reproducer for **KB-17** (kraken_bugs_ledger.md):
`Kraken/X64/Semantics.lean` models `bsr dst, 0` as deterministically preserving all 64 bits of
`dst`, violating Intel SDM Vol. 2A and AMD64 APM Vol. 3 (which specify that `DEST` is UNDEFINED
when `SRC == 0`; live QEMU and Unicorn zero bits `[63:32]` on `bsrl(0)`).
-/

import Kraken.X64.Semantics
meta import Kraken.X64.Semantics

open Kraken (Labels)

-- Expected: `bsr dst, 0` leaves `dst` (`rax`) nondeterministic across different seeds.
#guard
  letI : Labels := ⟨fun _ => none⟩
  letI : AddressSize := ⟨.W64⟩
  let s0 : MachineData := { regs := { rax := 0x1122334455667788, rbx := 0 } }
  let eff := Operation.interp (w := .W64) (.bsr (.low .rax .W64) (.reg (.low .rbx .W64)))
    ⟨0, 4⟩ s0 (fun s' => .done ⟨s', 4⟩) (fun pc s' => .done ⟨s', pc⟩)
  (eff.run 0).toOption.map (·.data.regs.rax) != (eff.run 7).toOption.map (·.data.regs.rax)
