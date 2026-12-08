/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Search.Base
public import LeanQbe.T.Examples.Kissat.Spec.UnsatPkg
public import LeanQbe.T.Examples.Vibesat.Spec.Lib.Wasm

/-!
# Shared Search Invariants & Dual Postconditions (`Vibesat.Spec.Search.Base`)

Defines `vibesatUnitUnsatForced` and dual SAT+UNSAT `vibesatSolveBytesWasmPost` over
`Kissat.Spec.*` (`0` `: Spec` defs, `0` `Proof.*` imports, `0` `Src.*` imports).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Vibesat.Spec.Search

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec

/-- Deterministic level-0 unit-contradiction non-vacuity trigger for `vibesat_solve_bytes_wasm`
(carves `3,456 B` M6 header + fixed arrays + clauses without the extra `8 B` carve-out slack). -/
@[expose] def vibesatUnitUnsatForced (cnfBytes : List UInt8)
    (cnf_ptr work_ptr fuel : BitVec 64) (wlen : Nat) : Prop :=
  ∃ mv nc i0,
    cnf_ptr ≠ 0#64 ∧ work_ptr ≠ 0#64 ∧ 0 < fuel.toNat ∧
    ((8 - work_ptr.toNat % 8) % 8 + fullM6ExtBytes +
      fullFixedBytes mv + nc * 40 + 136 ≤ wlen ∧ nc ≤ 122) ∧
    i0 ≤ cnfBytes.length ∧
    parseHeader cnfBytes = some (mv, nc, cnfBytes.drop i0) ∧
    UnitUnsatTrace mv (List.replicate (2 * mv) 0#8) (cnfBytes.drop i0) nc

/-- Dual SAT+UNSAT postcondition for `vibesat_solve_bytes_wasm`:
- return code domain `{0#64, 10#64, 20#64}`,
- UNSAT soundness (`r = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat`),
- unconditional SAT soundness via `kissat_check_model`
  (`r = 10#64 → ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α`),
- deterministic unit-contradiction non-vacuity (`vibesatUnitUnsatForced → r = 20#64`). -/
@[expose] def vibesatSolveBytesWasmPost (cnfBytes : List UInt8)
    (cnf_ptr work_ptr fuel : BitVec 64) (wlen : Nat) (r : BitVec 64) : Prop :=
  (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) ∧
  (r = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
  (r = 10#64 → ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α) ∧
  (vibesatUnitUnsatForced cnfBytes cnf_ptr work_ptr fuel wlen → r = 20#64)

end LeanQbe.T.Examples.Vibesat.Spec.Search
