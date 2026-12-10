module

/-
Reproducer for **KB-26** (kraken_bugs_ledger.md):
`Kraken/Effects.lean` (`require_exec_access : Std.Rco Int64 → ...`) and `Instr.interp` compute
`⟨pc, pc + sz⟩` in signed `Int64`. When an instruction crosses `INT64_MAX -> INT64_MIN`
(`pc = 0x7ffffffffffffffc`, `size = 8`), `upper` wraps to `-9223372036854775804 < lower`,
producing an inverted empty `Std.Rco Int64` span!
-/

import Kraken.X64.Semantics
meta import Kraken.X64.Semantics

open Kraken (Labels)

-- Expected: `require_exec_access` span at `0x7ffffffffffffffc` (size 8) must NOT have `upper < lower`.
#guard
  letI : Labels := ⟨fun _ => none⟩
  let pc : Int64 := 0x7ffffffffffffffc
  let eff := Instr.interp (.regular .W64 .W64 (.nop 8)) {} ⟨pc, pc + 8⟩
    (fun s' => .done ⟨s', pc + 8⟩) (fun a s' => .done ⟨s', a⟩)
  match eff with
  | .require_exec_access sp _ => sp.lower ≤ sp.upper
  | _ => false
