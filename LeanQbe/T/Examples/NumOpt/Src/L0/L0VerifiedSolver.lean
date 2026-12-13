/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
import LeanQbe.T.Examples.NumOpt.Src.HeaderElab
meta import LeanQbe.T.Examples.NumOpt.Src.HeaderElab

/-!
# `NumOpt.Src.L0VerifiedSolver`: Elaborated C0 IR for Direct Verified `ℓ₀` BnB Solver

Elaborates the dual-compiled C0++/C++17 direct verified in-place `ℓ₀` Branch-and-Bound solver
(`bwen_l0_verified_solver.h` v3, 16 functions on top of `bwen_checker.h` and `iv64.h`, 55 functions
total, including `bwen_l0_parse_prob_arena` and `bwen_l0_verified_solve_arena`) directly from disk
into kernel `LeanQbe.T.Fn` definitions, `fns_wf`, and the exit-free module
`bwenL0VerifiedSolverMod` (`<= std3`, zero `*Lemmas*` imports).
Header digest: `iv64.h@4a867aa4ae84`, `bwen_checker.h@f8fd47e4c7d2`,
`bwen_l0_verified_solver.h@d6a6b01bb9ef`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Src.L0VerifiedSolver

open LeanQbe.T LeanQbe.T.Examples.NumOpt.Src

numopt_c0_header_file! "iv64.h" "LeanQbe/T/Examples/NumOpt/Interval/iv64.h"
numopt_c0_header_file! "bwen_checker.h" "LeanQbe/T/Examples/NumOpt/Src/c0/bwen_checker.h"
numopt_c0_file! bwenL0VerifiedSolver "LeanQbe/T/Examples/NumOpt/Src/c0/bwen_l0_verified_solver.h"

@[expose] public def bwenL0VerifiedSolverMod : Module := { fns }

end LeanQbe.T.Examples.NumOpt.Src.L0VerifiedSolver
