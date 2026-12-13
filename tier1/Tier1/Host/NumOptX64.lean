/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Tier1.Host
public import LeanQbe.T.Examples.NumOpt.Amd64.Checker
public import LeanQbe.T.Examples.NumOpt.Amd64.Solver
public import LeanQbe.T.Examples.NumOpt.Amd64.CscChecker
public import LeanQbe.T.Examples.NumOpt.Amd64.L0Solver
public import LeanQbe.T.Examples.NumOpt.Amd64.L0CardSolver
public meta import Tier1.Host
public meta import LeanQbe.T.Examples.NumOpt.Amd64.Checker
public meta import LeanQbe.T.Examples.NumOpt.Amd64.Solver
public meta import LeanQbe.T.Examples.NumOpt.Amd64.CscChecker
public meta import LeanQbe.T.Examples.NumOpt.Amd64.L0Solver
public meta import LeanQbe.T.Examples.NumOpt.Amd64.L0CardSolver

/-! Unified static x86-64 `@[native_realization]` shim for all 5 verified NumOpt units
(`bwenCheckerUnit`, `bwenVerifiedSolverUnit`, `bwenCscCheckerUnit`, `bwenL0VerifiedSolverUnit`,
and `bwenL0CardSolverUnit`), enabling automatic W^X JIT discovery in `LeanQbe.Attest.runExec`
without importing `Tier1.Host.X64`. -/

set_option autoImplicit false
