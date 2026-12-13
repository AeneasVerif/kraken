/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proc.Convex
public import LeanQbe.T.Examples.NumOpt.Proc.Csc
public import LeanQbe.T.Examples.NumOpt.Proc.DualGap
public import LeanQbe.T.Examples.NumOpt.Proc.Tier2
public import LeanQbe.T.Examples.NumOpt.Proc.Coercive
public import LeanQbe.T.Examples.NumOpt.Proc.L0
public import LeanQbe.T.Examples.NumOpt.Proc.L0Card

/-!
# `NumOpt.Proc`: Top-Level Re-Export of All Arch-Free Verified `NumOpt` Procedures

Re-exports the 7 modular verified procedure units under `LeanQbe.T.Examples.NumOpt.Proc.*`:
- `Proc.Convex`: dense `BWN1` checker (`bwenCheckerUnit`) and safeguarded solver
  (`bwenVerifiedSolverUnit`), duality & convergence theorems.
- `Proc.Csc`: sparse `BWN2` CSC checker (`bwenCscCheckerUnit`) and duality soundness.
- `Proc.DualGap`: dual-gap finite-cycle termination (`bwenDualGap_callSpec`).
- `Proc.Tier2`: Tier-2 Elitist / Group-SGL block convergence (`bwenVerifiedSolverTier2_callSpec`).
- `Proc.Coercive`: unconstrained / coercive sublevel convergence corollaries.
- `Proc.L0`: direct verified exact `ℓ₀` BnB solver (`bwenL0VerifiedSolverUnit`).
- `Proc.L0Card`: exact `ℓ₀`-cardinality, path, and Best-`M` Rashomon solver
  (`bwenL0CardSolverUnit`).
-/

set_option autoImplicit false
