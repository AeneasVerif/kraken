module

/-
Reproducer for **KB-06** (kraken_bugs_ledger.md):
`Directives.interp [] := ret pc s` (`Kraken/X64/Semantics.lean` and `Kraken/AArch64/Semantics.lean`)
makes `Executable.step` at an unmapped PC succeed with `.done ⟨s, pc⟩` (stuttering forever in
`Executable.eval` instead of faulting with an error).
-/

import Kraken.X64.Parser
import Kraken.X64.Semantics
meta import Kraken.X64.Parser
meta import Kraken.X64.Semantics

open Kraken.X64.Parser

private def tinyExe : Executable :=
  Program.fakeLayout ⸨prog| nop ⸩

-- Expected: stepping at an unmapped PC (`0x9999`) must fault (not return `.done` at the same PC).
#guard
  let eff := Executable.step tinyExe { data := {}, pc := 0x9999 } .done
  match eff.run 0 with
  | .error _ => true
  | .ok _ => false
