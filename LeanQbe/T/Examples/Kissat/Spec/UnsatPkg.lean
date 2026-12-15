/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Solver

/-!
# Kissat UNSAT/Dual Milestone Witness Packages (`Spec.UnsatPkg`)

Re-exports `Spec.Solver` and defines milestone packages (`CommonUnsatSolveReq`, `KissatUnsatPkg`,
`CommonDualSolveReq`, `KissatDualPkg`) and non-vacuity constants (`fullNv*`, `nvM6*`, `m6Nv*`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open Kraken.Bedrock2.Test

/-- Concrete UNSAT DIMACS input (`p cnf 1 2\n1 0\n-1 0\n`, 19 bytes). -/
@[expose] def fullNvUnsatBytes : List UInt8 :=
  [112, 32, 99, 110, 102, 32, 49, 32, 50, 10, 49, 32, 48, 10, 45, 49, 32, 48, 10]

/-- Parsed `Std.Sat.CNF Nat` for `fullNvUnsatBytes`. -/
@[expose] def fullNvUnsatCnf : CNF Nat :=
  (CNF.empty.add (CNF.Clause.ofLiterals [(1, true)])).add (CNF.Clause.ofLiterals [(1, false)])

abbrev fullNvCnfPtr : BitVec 64 := 0x1000#64
abbrev fullNvWorkPtr (cnfBytes : List UInt8) : BitVec 64 :=
  fullNvCnfPtr + BitVec.ofNat 64 cnfBytes.length

@[expose] def nvM6CnfPtr : BitVec 64 := 0x1000#64

@[expose] def nvM6WorkLen : Nat := 8192

/-- Concrete UNSAT DIMACS `"p cnf 1 2\n1 0\n-1 0\n"` (`(x1) ∧ (~x1)`, `19` bytes). -/
@[expose] def nvM6UnsatBytes : List UInt8 := fullNvUnsatBytes

@[expose] def nvM6UnsatCnf : CNF Nat := fullNvUnsatCnf

@[expose] def nvM6UnsatWorkPtr : BitVec 64 :=
  nvM6CnfPtr + BitVec.ofNat 64 nvM6UnsatBytes.length

@[expose] def nvM6UnsatInitMem : Mem 64 :=
  (nvM6UnsatBytes ++ List.replicate nvM6WorkLen 0).At nvM6CnfPtr

@[expose] def m6NvWorkLen : Nat := 6144

@[expose] def m6NvPayload (cnfBytes : List UInt8) : List UInt8 :=
  cnfBytes ++ List.replicate m6NvWorkLen 0

/-- Canonical UNSAT + deterministic `UnitUnsatTrace` demand for `kissat_solve_bytes`. -/
@[expose] def CommonUnsatSolveReq
    (cnfBytes : List UInt8) (cnf_ptr work_ptr fuel : BitVec 64) (wlen : Nat)
    (R : Mem 64 → Prop) (Q : Post [i64]) : Prop :=
  ∀ r m',
    (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) →
    (r = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) →
    (∀ mv nc i0,
      cnf_ptr ≠ 0#64 → work_ptr ≠ 0#64 → 0 < fuel.toNat →
      fullUnitUnsatWorkOk mv nc wlen →
      i0 ≤ cnfBytes.length →
      parseHeader cnfBytes = some (mv, nc, cnfBytes.drop i0) →
      UnitUnsatTrace mv (List.replicate (2 * mv) 0#8) (cnfBytes.drop i0) nc →
      r = 20#64) →
    (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m' →
    Q (r, ()) m'

/-- Milestone-level arch-free UNSAT solver witness package (provided once per M8+ milestone). -/
structure KissatUnsatPkg where
  mod : Module
  inlPolicy : InlinePolicy
  entryFn : Sym := "kissat_solve_bytes"
  entryFn_fn : Fn
  entryFn_sig : entryFn_fn.name = entryFn ∧ entryFn_fn.as = [i64, i64, i64, i64, i64] ∧
    entryFn_fn.rs = [i64]
  entry_mem : entryFn_fn ∈ mod.fns
  env : Env
  moduleOk : ModuleOk env mod
  noExit : ∀ f ∈ mod.fns, ∀ args m Q X X',
    env f.name f.as f.rs args m Q X → env f.name f.as f.rs args m Q X'
  solve_intro : ∀ {cnf_ptr work_ptr fuel : BitVec 64} {cnfBytes : List UInt8}
    {wlen : Nat} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost},
    cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 →
    work_ptr.toNat + wlen < 2 ^ 64 →
    (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m →
    CommonUnsatSolveReq cnfBytes cnf_ptr work_ptr fuel wlen R Q →
    env entryFn [i64, i64, i64, i64, i64] [i64]
      (cnf_ptr, BitVec.ofNat 64 cnfBytes.length, work_ptr, BitVec.ofNat 64 wlen, fuel, ())
      m Q X

/-- Canonical dual SAT+UNSAT + deterministic `UnitUnsatTrace` demand for `kissat_solve_bytes`
and `vibesat_solve_bytes`. -/
@[expose] def CommonDualSolveReq
    (cnfBytes : List UInt8) (cnf_ptr work_ptr fuel : BitVec 64) (wlen : Nat)
    (R : Mem 64 → Prop) (Q : Post [i64]) : Prop :=
  ∀ r m',
    (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) →
    (r = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) →
    (r = 10#64 → ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α) →
    (∀ mv nc i0,
      cnf_ptr ≠ 0#64 → work_ptr ≠ 0#64 → 0 < fuel.toNat →
      fullUnitUnsatWorkOk mv nc wlen →
      i0 ≤ cnfBytes.length →
      parseHeader cnfBytes = some (mv, nc, cnfBytes.drop i0) →
      UnitUnsatTrace mv (List.replicate (2 * mv) 0#8) (cnfBytes.drop i0) nc →
      r = 20#64) →
    (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m' →
    Q (r, ()) m'

/-- Arch-free dual SAT+UNSAT solver package extending `KissatUnsatPkg` (shared by Kissat and
Vibesat; `.toKissatUnsatPkg` projects back to `KissatUnsatPkg` in `O(1)`). -/
structure KissatDualPkg extends KissatUnsatPkg where
  solve_dual_intro : ∀ {cnf_ptr work_ptr fuel : BitVec 64} {cnfBytes : List UInt8}
    {wlen : Nat} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost},
    cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 →
    work_ptr.toNat + wlen < 2 ^ 64 →
    (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m →
    CommonDualSolveReq cnfBytes cnf_ptr work_ptr fuel wlen R Q →
    env entryFn [i64, i64, i64, i64, i64] [i64]
      (cnf_ptr, BitVec.ofNat 64 cnfBytes.length, work_ptr, BitVec.ofNat 64 wlen, fuel, ())
      m Q X

end LeanQbe.T.Examples.Kissat.Spec
