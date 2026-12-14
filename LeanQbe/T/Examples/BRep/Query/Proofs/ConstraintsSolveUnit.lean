/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Query.Src.ConstraintsSolve
public import LeanQbe.T.Examples.BRep.Query.Spec.ConstraintsSolve
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Examples.BRep.Query.Proofs.ConstraintsSolveWp
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Whole-Module `ModuleOk` & `QbeUnit` for `ConstraintsSolve` (`49` Functions)
  (`BRep/Query/Proofs/ConstraintsSolveUnit.lean`)

Packages `Std.BigNum.Src.BigRat.bigNumMod` (`40` arbitrary-precision `BigInt`/`BigRat`/`QDelta`
functions under `fmpqMatBigNumOomSpecs`) together with all `9` verified exact 2D geometric
constraint-solver and Sturm `#validRange` root-isolation functions into:
* `bqConstraintsSolveMod_checkAcyclicTrie`: decidable call-graph acyclicity certificate
* `bqConstraintsSolveMod_ok`: closed `49`-function `ModuleOk bqConstraintsSolveEnv`
  `bqConstraintsSolveMod` (`0` externs, `0` exits, acyclic, `<= std3`, `0 sorry`)
* `bqConstraintsSolveUnit : QbeUnit`: ready for Strategy-A dual-arch (`Amd64` + `Arm64`)
  `Realization byteSem` (`NativeConstraintsSolve`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Query.Proofs

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Examples.BRep.Query.Src.ConstraintsSolve
open LeanQbe.T.Examples.BRep.Query.Spec

public theorem bqConstraintsSolveMod_checkAcyclicTrie :
    bqConstraintsSolveMod.checkAcyclicTrie = true := by
  decide

/-- Unconditional closed **49-function** `ModuleOk` for `BigInt`/`BigRat`/`QDelta` + exact 2D
constraint solver & Sturm root isolation (`0` externs, `0` exits, `<= std3`, `0 sorry`). -/
public theorem bqConstraintsSolveMod_ok :
    ModuleOk bqConstraintsSolveEnv bqConstraintsSolveMod :=
  ModuleOk.ofCanonicalTrie bqConstraintsSolveMod_checkAcyclicTrie bqConstraintsSolve_allFns_wf
    (names_eq_of_sigs_eq bqConstraintsSolveSpecs_sigs)
    fun Γ hSat => bqConstraintsSolveSegCert Γ (Env.Sat.nil Γ) hSat

/-- Closed **49-function** verified `QbeUnit` ready for Strategy-A dual-arch `Amd64` + `Arm64`
`Realization byteSem` (`NativeConstraintsSolve`). -/
@[expose] public def bqConstraintsSolveUnit : QbeUnit :=
  ⟨bqConstraintsSolveMod, bqConstraintsSolveEnv, bqConstraintsSolveMod_ok⟩

#assert_std3 bqConstraintsSolveMod_checkAcyclicTrie
#assert_std3 bqConstraintsSolveMod_ok
#assert_std3 bqConstraintsSolveUnit

end LeanQbe.T.Examples.BRep.Query.Proofs
