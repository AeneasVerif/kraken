/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Search.Base
public import LeanQbe.T.Examples.Kissat.Spec.Search.kissat_simplify
public import LeanQbe.T.Examples.Kissat.Spec.Search.kissat_search
public import LeanQbe.T.Examples.Vibesat.Spec.Lib.Wasm
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Cohesive Specification Module for `Vibesat.Src.Search` (`Vibesat.Spec.Search`)

Pure domain definitions (`vibesatUnitUnsatForced`, `vibesatSolveBytesWasmPost`), FrameCalc
contracts (`vibesatPreprocessSpec`, `vibesatSolveBytesWasmSpec`), and canonical `5`-row dual
SAT+UNSAT `specs` table matching `Vibesat.Src.Search.fns` 1-to-1 (`0` theorems, `0` `Src.*`,
`0` `Proofs.*`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Vibesat.Spec.Search

open Std.Internal.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Wasm
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Spec.Solver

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

/-- FrameCalc-native specification of `vibesat_preprocess_m6(h, vm_ctx)`:
mirrors `Kissat.Spec.Search.preprocessSpec` with optional `WasmMemInv (vmCtx != 0#64)`
framing around `SearchPrepMem` (`39` arrays + `M6HdrExt`) and monotone `memLen ≤ memLen'`. -/
@[expose] def vibesatPreprocessSpec : Spec [i64, i64] [i64] :=
  fun (hp, vmCtx, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals)
      (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ SearchHdrBounds h ∧ ArrLensOk h preprocessArrs vs ∧
      SearchSparseInv F0 h vs ∧ h.cur_level = 0#64 ∧
      WasmMemInv (vmCtx != 0#64) vmCtx memBase memLen memCap
        (fun hm => (SearchPrepMem hp h ext vs ⋆ R) hm) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
        (memLen' : BitVec 64) (m' : Mem 64),
        M6Geom hp ext' → CompactCfgCompat h h' →
        SearchHdrBounds h' → ArrLensOk h' preprocessArrs vs' →
        memLen.toNat ≤ memLen'.toNat →
        (r = 0#64 ∨ r = 1#64 ∨ r = 10#64 ∨ r = 20#64) →
        h'.fuel.toNat ≤ h.fuel.toNat →
        (r = 20#64 → F0.Unsat) →
        (r = 1#64 → SearchSparseInv F0 h' vs' ∧ h'.cur_level = 0#64) →
        (r = 10#64 → h'.extend_len.toNat ≤ h'.extend_cap.toNat) →
        WasmMemInv (vmCtx != 0#64) vmCtx memBase memLen' memCap
          (fun hm => (SearchPrepMem hp h' ext' vs' ⋆ R) hm) m' →
        Q (r, ()) m'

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

/-- Canonical `5`-row dual SAT+UNSAT `SpecEntry` table matching `Vibesat.Src.Search.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"vibesat_preprocess_m6", [i64, i64], [i64], vibesatPreprocessSpec, true⟩
  , ⟨"vibesat_simplify_m6", [i64, .bool, .bool], [i64],
      Kissat.Spec.Search.simplifySpec, true⟩
  , ⟨"vibesat_search_m6", [i64], [i64], Kissat.Spec.Search.searchSpec, true⟩
  , ⟨"vibesat_solve_bytes_wasm", [i64, i64, i64, i64, i64, i64], [i64],
      vibesatSolveBytesWasmSpec, true⟩
  , ⟨"vibesat_solve_bytes", [i64, i64, i64, i64, i64], [i64],
      Solver.solveBytesDualSpec, true⟩ ]

end LeanQbe.T.Examples.Vibesat.Spec.Search
