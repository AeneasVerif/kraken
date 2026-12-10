module

/-
Reproducer for **KB-27** (kraken_bugs_ledger.md):
`Kraken/X64/Semantics.lean` emits `.undefined` (and mutates `rsp`/`status`) BEFORE `s.set` /
`s.store` in shift/rotate/`btc`/`push`/`add`/etc., violating x86 pre-fault atomicity: a faulting
memory write becomes nondeterministic or observes mutated registers/flags before the write check.
-/

import Kraken.X64.Semantics
meta import Kraken.X64.Semantics

open Kraken (Labels)

-- Expected: `shlq $1, (%rdi)` must check write access BEFORE emitting `.undefined` status flags.
#guard
  letI : Labels := ⟨fun _ => none⟩
  letI : AddressSize := ⟨.W64⟩
  let s0 : MachineData := { regs := { rdi := 0x2000 }, dmem := Mem.storeInt {} 0x2000 8 1 }
  let eff := Operation.interp (w := .W64)
    (.shl (.mem ⟨some (.reg .rdi), none, .int64 0⟩) (.imm8 (.int64 1)))
    ⟨0, 4⟩ s0 (fun s' => .done ⟨s', 4⟩) (fun a s' => .done ⟨s', a⟩)
  match eff with
  | .require_read_access _ ok =>
    match ok () with
    | .require_write_access _ _ => true
    | _ => false
  | _ => false
