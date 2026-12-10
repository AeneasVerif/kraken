module

/-
Reproducer for **KB-18** (kraken_bugs_ledger.md):
`Kraken/X64/Semantics.lean` models `xchgl %eax, %eax` as zeroing bits `[63:32]` of `%rax` via
32-bit `setReg`, diverging from the single-byte `0x90` (`XCHG EAX, EAX` / `NOP`) encoding which
preserves `RAX[63:32]` per Intel SDM Vol. 2B.
-/

import Kraken.X64.Semantics
meta import Kraken.X64.Semantics

open Kraken (Labels)

-- Expected: `xchgl %eax, %eax` must not deterministically zero upper bits `RAX[63:32]` (`0x11223344`).
#guard
  letI : Labels := ⟨fun _ => none⟩
  letI : AddressSize := ⟨.W64⟩
  let s0 : MachineData := { regs := { rax := 0x1122334455667788 } }
  let eff := Operation.interp (w := .W32) (.xchg (.reg (.low .rax .W32)) (.low .rax .W32))
    ⟨0, 1⟩ s0 (fun s' => .done ⟨s', 1⟩) (fun pc s' => .done ⟨s', pc⟩)
  match eff.run 0 with
  | .ok st => st.data.regs.rax == 0x1122334455667788
  | .error _ => false
