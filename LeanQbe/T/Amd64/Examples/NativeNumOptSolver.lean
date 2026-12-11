/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.Examples.NativeNumOptSolverImg
public import LeanQbe.T.Examples.NumOpt.Proc
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Host-Free x86-64 `byteSem` Realization of `bwenVerifiedSolverUnit` (`55` fns)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`, `0` `sorry`:
- `bwenVerifiedSolverReal : Realization byteSem bwenVerifiedSolverUnit` (`@[native_realization]`,
  auto-discovered by `LeanQbe.Attest.runExec` under `Tier1.Host.X64`).
- `bwenVerifiedSolverX64_spec`: closed host-free x86-64 `CodeImage.Spec` under `byteSem`
  carrying BOTH certified Fenchel duality AND code-level Tier-1 convergence (`ρMin > 0` geometric
  and `ρ = 0` reciprocal `O(1/K)`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeNumOptSolver

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples.NativeNumOpt
open LeanQbe.T.Examples.NumOpt

public theorem bwenVerifiedSolverImg_ok :
    ImageOk bwenVerifiedSolverImg ["bwen_vsolv_solve_and_check_bytes", "bwen_check_bytes"] :=
  ImageOk.of_checkValidNat bwenVerifiedSolverImg.valid

/-- Closed host-free x86-64 `byteSem` realization of `bwenVerifiedSolverUnit` (`55` fns,
`abiClean`, `<= std3`, `@[expose]` for `runExec` discovery). -/
@[expose, native_realization] public noncomputable def bwenVerifiedSolverReal :
    Realization byteSem bwenVerifiedSolverUnit :=
  realizeLinked_inlinePlan bwenVerifiedSolverUnit numOptInlPlan bwenVerifiedSolverCert (by decide)
    bwenVerifiedSolverImg ["bwen_vsolv_solve_and_check_bytes", "bwen_check_bytes"]
    bwenVerifiedSolverImg_ok
    bwenVerifiedSolverImg.hostOf bwenVerifiedSolverImg.loaded
    bwenVerifiedSolver_abiClean bwenVerifiedSolver_noBareRelLabel

/-- Closed host-free x86-64 `CodeImage.Spec` (`byteSem`) for `bwen_vsolv_solve_and_check_bytes`,
lifting BOTH duality soundness AND code-level convergence to the x86-64 machine-code image! -/
public theorem bwenVerifiedSolverX64_spec (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) :
    bwenVerifiedSolverImg.Spec byteSem (bwenVerifiedSolverDom workLen outLen)
      "bwen_vsolv_solve_and_check_bytes"
      (bwenVerifiedSolverAbi workLen outLen) (bwenVerifiedSolverPost outLen) :=
  bwenVerifiedSolverReal.lift List.mem_cons_self
    (bwenVerifiedSolver_callSpec workLen outLen hout)

#assert_std3 bwenVerifiedSolverReal
#assert_std3 bwenVerifiedSolverX64_spec

end LeanQbe.T.Amd64.Examples.NativeNumOptSolver
