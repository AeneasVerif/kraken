module

/-
Reproducer for **KB-19** (kraken_bugs_ledger.md, merged PR #255):
1. `Operation.interp` on `.jrcxz` with `AddressSize := ⟨.W8⟩` checks `%cl == 0` while both
   printers print `jrcxz` (64-bit `RCX`) — must return `.unimplemented` for non-32/64 address width.
2. `X64/Parser` accepts `jcxz` (unencodable in 64-bit mode; rejected by both GNU `as` and Clang)
   and rejects valid `addr32 jrcxz .L1` (`67 e3`).
-/

import Kraken.X64.Parser
import Kraken.X64.Semantics
meta import Kraken.X64.Parser
meta import Kraken.X64.Semantics

open Kraken (Labels)
open Kraken.X64.Parser

-- Expected: `.jrcxz` at invalid address width `.W8` must return `.unimplemented` (not check `%cl`).
#guard
  letI : Labels := ⟨fun _ => some 0x100⟩
  letI : AddressSize := ⟨.W8⟩
  let s0 : MachineData := { regs := { rcx := 0x100 } }
  let eff := Operation.interp (w := .W64) (.jrcxz "lbl")
    ⟨0, 2⟩ s0 (fun s' => .done ⟨s', 2⟩) (fun pc s' => .done ⟨s', pc⟩)
  match eff with
  | .unimplemented _ => true
  | _ => false

-- Expected: `jcxz` is rejected in 64-bit mode, and `addr32 jrcxz` is accepted.
#eval show IO Unit from do
  match ← (Kraken.X64.Parser.parse "jcxz .L1\n").toBaseIO with
  | .ok p => throw <| IO.userError s!"KB-19: unencodable 64-bit `jcxz` was accepted: {repr p}"
  | .error _ => pure ()
  match ← (Kraken.X64.Parser.parse "addr32 jrcxz .L1\n").toBaseIO with
  | .ok _ => pure ()
  | .error e => throw <| IO.userError s!"KB-19: valid `addr32 jrcxz .L1` was rejected: {e}"
