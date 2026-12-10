module

/-
Reproducer for **KB-09** (kraken_bugs_ledger.md, Issue #303):
`Kraken/X64/Semantics.lean` models `.nopalign _ _` as pure `next s`, ignoring explicit non-NOP
fill bytes (e.g., `.align 16, 0xcc` emits `int3` traps; `.align 16, 0x00` emits `add %al, (%rax)`
crashing with SIGSEGV; `.align 16, 0x50` emits `push %rax`).
-/

import Kraken.X64.Semantics
meta import Kraken.X64.Semantics

open Kraken (Labels)

-- Expected: `.nopalign 16 (some 0xcc)` must NOT execute as a pure no-op returning `.done`.
#guard
  letI : Labels := ⟨fun _ => none⟩
  letI : AddressSize := ⟨.W64⟩
  let eff := Operation.interp (w := .W64) (.nopalign 16 (some 0xcc)) ⟨0, 16⟩ {}
    (fun s' => .done ⟨s', 16⟩) (fun pc s' => .done ⟨s', pc⟩)
  match eff with
  | .done _ => false
  | _ => true
