/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.Search.Base

/-!
# Specification of `vibesat_solve_bytes_wasm` (`Vibesat.Spec.Search.vibesat_solve_bytes_wasm`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Vibesat.Spec.Search

open LeanQbe.T
open LeanQbe.T.Wasm
open LeanQbe.T.Examples.Kissat.Spec.Solver

/-- Dual SAT+UNSAT + deterministic `UnitUnsatTrace` NV specification of
`vibesat_solve_bytes_wasm(cnf_ptr, cnf_len, work_ptr, work_len, fuel, vm_ctx)` over read-only
DIMACS input `bytes`, mutable caller workspace `region`, and optional `WasmMemInv`. -/
@[expose] def vibesatSolveBytesWasmSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (cnf_ptr, cnf_len, work_ptr, work_len, fuel, vmCtx, ()) m Q _ =>
    ∃ (cnfBytes : List UInt8) (wlen : Nat) (memBase memLen memCap : BitVec 64)
      (R : Mem 64 → Prop),
      SolveBytesPre cnf_ptr cnf_len work_ptr work_len cnfBytes wlen ∧
      WasmMemInv (vmCtx != 0#64) vmCtx memBase memLen memCap
        (fun hm => (solveBytesMem cnf_ptr work_ptr cnfBytes wlen ⋆ R) hm) m ∧
      ∀ r memLen' m',
        memLen.toNat ≤ memLen'.toNat →
        vibesatSolveBytesWasmPost cnfBytes cnf_ptr work_ptr fuel wlen r →
        WasmMemInv (vmCtx != 0#64) vmCtx memBase memLen' memCap
          (fun hm => (solveBytesMem cnf_ptr work_ptr cnfBytes wlen ⋆ R) hm) m' →
        Q (r, ()) m'

theorem vibesatSolveBytesWasmSpec_xfree : Spec.XFree vibesatSolveBytesWasmSpec := by
  unfold vibesatSolveBytesWasmSpec
  xfree

end LeanQbe.T.Examples.Vibesat.Spec.Search
