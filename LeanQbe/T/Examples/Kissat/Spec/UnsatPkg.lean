/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Inline
public import LeanQbe.T.Examples.Kissat.Ref.Base
public import LeanQbe.T.Examples.Kissat.Ref.Dimacs
public import LeanQbe.T.Examples.Kissat.Spec.Lib.Contracts
public import LeanQbe.T.Logic.Bytes
public import Std.Internal.Sat.CNF.Basic
public import Kraken.Mem
public import Kraken.Separation

/-!
# FullMem-Free Top-Level Kissat UNSAT Contract & `KissatUnsatPkg` (`Spec.UnsatPkg`)

Pure, architecture-free and `FullMem`-free top-level UNSAT-only solver specification (`0` theorems,
`0` `Proof.*` imports, `0` `Src.*` imports, `0` `FullMem`/`FullCfg`/`FullState` dependencies):
1. Pure M6 workspace sizing constants (`fullM6ExtBytes`, `fullFixedBytes`) and `UnitUnsatTrace`.
2. Canonical solver contract (`Spec.Solver.*`: `SolveBytesPre`, `solveBytesMem`,
   `UnitUnsatForced`, `SolveBytesPost`, `solveBytesSpec`).
3. Milestone package and non-vacuity constants (`Spec.CommonUnsatSolveReq`,
   `Spec.KissatUnsatPkg`, `nvM6*`, `m6Nv*`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref

/-- Extended `M6HdrExt` byte size (`288 * 8 = 2,304` bytes). -/
@[expose] def fullM6ExtBytes : Nat := 2304

/-- Rounded 8-byte-aligned byte size for `values[2 * mv]`. -/
@[expose] def valsBytes (mv : Nat) : Nat := ((2 * mv + 7) / 8) * 8

/-- Rounded 8-byte-aligned byte size for `mark[mv]`. -/
@[expose] def markBytes (mv : Nat) : Nat := ((mv + 7) / 8) * 8

/-- Minimum trail/frame depth allocation (`min(max_v + 1, 1000)`). -/
@[expose] def fullMinDepthOf (max_v : Nat) : Nat :=
  if max_v + 1 < 1000 then max_v + 1 else 1000

/-- Rounded 8-byte-aligned size for `u32[max_v + 1]` tables (`frame_trail`, `frame_dec`,
and all `u32[max_v]` tables) matching `kissat_init_ptrs`. -/
@[expose] def u32FullBytes (max_v : Nat) : Nat := ((4 * (max_v + 1) + 7) / 8) * 8

/-- Fixed byte footprint required by `kissat_init_state` (`sizeof(FullHdr) = 1152`,
`glue_used = 256`, `last_learned = 64`, plus variable tables up to `max_v`). -/
@[expose] def fullFixedBytes (max_v : Nat) : Nat :=
  1472 + 3 * valsBytes max_v + 5 * markBytes max_v + 16 * u32FullBytes max_v +
    80 * max_v + 8 * fullMinDepthOf max_v

/-- Upper bound on dynamic-table bytes (`delayed + extend + min(scratch, 8M)`) checked before
rejecting a zero-scratch workspace (`rem ≥ 8192`) in `kissat_init_state_impl`. -/
@[expose] def fullInitMaxDynBytes (rem : Nat) : Nat :=
  (if 524288 ≤ rem then 49152 else 96) + min (rem / 8) 16777216 + min (rem / 4) 33554432

/-- Workspace size `avail` is rejected by `kissat_init_state_impl` for `(mv, nc)`:
either too small for fixed tables + minimal arena/watch slack, or `rem ≥ 8192` with
insufficient headroom for `delayed + extend + min(scratch, 8M)` without dropping scratch. -/
@[expose] def fullInitAvailInsufficient (avail mv nc : Nat) : Prop :=
  avail < fullFixedBytes mv + nc * 40 + 136 ∨
  ∃ max_v, mv ≤ max_v ∧ fullFixedBytes max_v + nc * 40 + 136 ≤ avail ∧
    let rem := avail - fullFixedBytes max_v
    8192 ≤ rem ∧ rem < fullInitMaxDynBytes rem + nc * 40 + 136

/-- Sufficient caller workspace bound for deterministic unit-contradiction non-vacuity
(`3,456 B` M6 header + fixed arrays + clauses + 8-byte alignment slack, with `nc ≤ 122` so
`rem ≥ 8192` always leaves `≥ 5,024 B ≥ nc * 40 + 136` dynamic-table headroom). -/
@[expose] def fullUnitUnsatWorkOk (mv nc wlen : Nat) : Prop :=
  fullM6ExtBytes + fullFixedBytes mv + nc * 40 + 136 + 8 ≤ wlen ∧ nc ≤ 122

/-- Deterministic unit-only UNSAT trace (unit prefix ending in a unit conflict, valid tail). -/
inductive UnitUnsatTrace (mv : Nat) : List (BitVec 8) → List UInt8 → Nat → Prop where
  | conflict {vals bs l rest k} :
      l < 2 * mv →
      parseClause mv bs = some (CNF.Clause.ofLiterals [kissatLitToDimacsLiteral l], rest) →
      vals[l]?.getD 0#8 = 0xFF#8 →
      (∃ cnf, parseClauses mv k CNF.empty rest = some cnf) →
      UnitUnsatTrace mv vals bs (k + 1)
  | step {vals bs l rest k} :
      l < 2 * mv →
      parseClause mv bs = some (CNF.Clause.ofLiterals [kissatLitToDimacsLiteral l], rest) →
      vals[l]?.getD 0#8 = 0#8 →
      UnitUnsatTrace mv ((vals.set l 1#8).set (l ^^^ 1) 0xFF#8) rest k →
      UnitUnsatTrace mv vals bs (k + 1)

end LeanQbe.T.Examples.Kissat.Spec

namespace LeanQbe.T.Examples.Kissat.Spec.Solver

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Lib
open Kraken.Bedrock2.Test

/-- Byte-buffer & workspace-region bounds precondition shared by `kissat_solve_bytes` and
`kissat_solve_bytes_seeded`. -/
@[expose] def SolveBytesPre (cnf_ptr cnf_len work_ptr work_len : BitVec 64)
    (cnfBytes : List UInt8) (wlen : Nat) : Prop :=
  cnf_len = BitVec.ofNat 64 cnfBytes.length ∧
  work_len = BitVec.ofNat 64 wlen ∧
  cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 ∧
  work_ptr.toNat + wlen < 2 ^ 64

/-- Spatial footprint of `kissat_solve_bytes`: read-only input `bytes` plus mutable caller
workspace `region`, preserved and restored on return. -/
@[expose] def solveBytesMem (cnf_ptr work_ptr : BitVec 64)
    (cnfBytes : List UInt8) (wlen : Nat) : Mem 64 → Prop :=
  bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen

/-- Deterministic level-0 unit-contradiction non-vacuity trigger: whenever input/workspace
are non-null with nonzero fuel and sufficient workspace (`3,456 B` M6 header + fixed arrays +
clauses + slack) and the input admits a `UnitUnsatTrace`, the solver MUST return `20#64`. -/
@[expose] def UnitUnsatForced (cnfBytes : List UInt8)
    (cnf_ptr work_ptr fuel : BitVec 64) (wlen : Nat) : Prop :=
  ∃ mv nc i0,
    cnf_ptr ≠ 0#64 ∧ work_ptr ≠ 0#64 ∧ 0 < fuel.toNat ∧
    fullUnitUnsatWorkOk mv nc wlen ∧
    i0 ≤ cnfBytes.length ∧
    parseHeader cnfBytes = some (mv, nc, cnfBytes.drop i0) ∧
    UnitUnsatTrace mv (List.replicate (2 * mv) 0#8) (cnfBytes.drop i0) nc

/-- Canonical UNSAT-only postcondition for `kissat_solve_bytes` and `kissat_solve_bytes_seeded`:
- return code domain `{0, 10, 20}`,
- UNSAT soundness (`r = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat`),
- deterministic non-vacuity (`UnitUnsatForced → r = 20#64`),
- UNSAT-only soundness (no SAT model extraction). -/
@[expose] def SolveBytesPost (cnfBytes : List UInt8)
    (cnf_ptr work_ptr fuel : BitVec 64) (wlen : Nat) (r : BitVec 64) : Prop :=
  (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) ∧
  (r = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
  (UnitUnsatForced cnfBytes cnf_ptr work_ptr fuel wlen → r = 20#64)

/-- ONE canonical UNSAT-only + deterministic `UnitUnsatTrace` NV + workspace-restore contract
for `kissat_solve_bytes(cnf_ptr, cnf_len, work_ptr, work_len, fuel)`. -/
@[expose] def solveBytesSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  FnContract.toSpec (W := List UInt8 × Nat) (W' := Unit) {
    pre := fun (cnf_ptr, cnf_len, work_ptr, work_len, _fuel, ()) (cnfBytes, wlen) =>
      SolveBytesPre cnf_ptr cnf_len work_ptr work_len cnfBytes wlen
    mem := fun (cnf_ptr, _, work_ptr, _, _, ()) (cnfBytes, wlen) =>
      solveBytesMem cnf_ptr work_ptr cnfBytes wlen
    post := fun (cnf_ptr, _, work_ptr, _, fuel, ()) (cnfBytes, wlen) (r, ()) () =>
      SolveBytesPost cnfBytes cnf_ptr work_ptr fuel wlen r
    postMem := fun (cnf_ptr, _, work_ptr, _, _, ()) (cnfBytes, wlen) _ () =>
      solveBytesMem cnf_ptr work_ptr cnfBytes wlen
  }

/-- Dual SAT+UNSAT postcondition for `kissat_solve_bytes`: adds SAT soundness
(`r = 10#64 → ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α`) via the verified
`kissat_check_model` pass (`I-1`). -/
@[expose] def SolveBytesPostDual (cnfBytes : List UInt8)
    (cnf_ptr work_ptr fuel : BitVec 64) (wlen : Nat) (r : BitVec 64) : Prop :=
  SolveBytesPost cnfBytes cnf_ptr work_ptr fuel wlen r ∧
  (r = 10#64 → ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α)

/-- Dual SAT+UNSAT postcondition for `kissat_solve_bytes_seeded`: certifies `r = 10#64` SAT
soundness whenever the model-check bit is enabled (`seed >>> 63#64 = 0#64`). -/
@[expose] def SolveBytesSeededPostDual (cnfBytes : List UInt8)
    (cnf_ptr work_ptr fuel seed : BitVec 64) (wlen : Nat) (r : BitVec 64) : Prop :=
  SolveBytesPost cnfBytes cnf_ptr work_ptr fuel wlen r ∧
  (seed >>> 63#64 = 0#64 → r = 10#64 → ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α)

/-- Dual SAT+UNSAT specification for `kissat_solve_bytes` (`I-1`, strictly strengthening
`solveBytesSpec`). -/
@[expose] def solveBytesDualSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  FnContract.toSpec (W := List UInt8 × Nat) (W' := Unit) {
    pre := fun (cnf_ptr, cnf_len, work_ptr, work_len, _fuel, ()) (cnfBytes, wlen) =>
      SolveBytesPre cnf_ptr cnf_len work_ptr work_len cnfBytes wlen
    mem := fun (cnf_ptr, _, work_ptr, _, _, ()) (cnfBytes, wlen) =>
      solveBytesMem cnf_ptr work_ptr cnfBytes wlen
    post := fun (cnf_ptr, _, work_ptr, _, fuel, ()) (cnfBytes, wlen) (r, ()) () =>
      SolveBytesPostDual cnfBytes cnf_ptr work_ptr fuel wlen r
    postMem := fun (cnf_ptr, _, work_ptr, _, _, ()) (cnfBytes, wlen) _ () =>
      solveBytesMem cnf_ptr work_ptr cnfBytes wlen
  }

/-- Seeded dual SAT+UNSAT + deterministic `UnitUnsatTrace` NV specification of
`kissat_solve_bytes_seeded` (`I-1`, certifying `r = 10#64` when `seed >>> 63#64 = 0#64`). -/
@[expose] def solveBytesSeededDualSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  FnContract.toSpec (W := List UInt8 × Nat) (W' := Unit) {
    pre := fun (cnf_ptr, cnf_len, work_ptr, work_len, _fuel, _seed, ()) (cnfBytes, wlen) =>
      SolveBytesPre cnf_ptr cnf_len work_ptr work_len cnfBytes wlen
    mem := fun (cnf_ptr, _, work_ptr, _, _, _, ()) (cnfBytes, wlen) =>
      solveBytesMem cnf_ptr work_ptr cnfBytes wlen
    post := fun (cnf_ptr, _, work_ptr, _, fuel, seed, ()) (cnfBytes, wlen) (r, ()) () =>
      SolveBytesSeededPostDual cnfBytes cnf_ptr work_ptr fuel seed wlen r
    postMem := fun (cnf_ptr, _, work_ptr, _, _, _, ()) (cnfBytes, wlen) _ () =>
      solveBytesMem cnf_ptr work_ptr cnfBytes wlen
  }

end LeanQbe.T.Examples.Kissat.Spec.Solver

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
