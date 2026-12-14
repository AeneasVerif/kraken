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
# `NumOpt.Src.L0CardSolver`: Elaborated C0 IR for Unified Verified `ℓ₀`-Card / Path / Top-`M` Solver

Elaborates the dual-compiled C0++/C++17 unified verified in-place `ℓ₀` cardinality-constrained,
globally-optimal cardinality-capped path (`‖β‖₀ ≤ q`), and single-pass Rashomon Top-`M`
Branch-and-Bound solver (`bwen_l0_card_solver.h`, `16` functions on top of `bwen_checker.h` and
`iv64.h`, `55` functions total, including `bwen_l0_card_parse_prob_arena`,
`bwen_l0_card_solve_arena`, and `bwen_l0_card_path_arena`) directly from disk into kernel
`LeanQbe.T.Fn` definitions, `fns_wf`, and the exit-free module `bwenL0CardSolverMod` (`<= std3`,
zero `*Lemmas*` imports).
Header digests:
- `iv64.h@4a867aa4ae84`
- `bwen_checker.h@f8fd47e4c7d2`
- `bwen_l0_card_solver.h@b7df59e8f6f4`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Src.L0CardSolver

open LeanQbe.T LeanQbe.T.Examples.NumOpt.Src

numopt_c0_header_file! "iv64.h" "LeanQbe/T/Examples/NumOpt/Interval/iv64.h"
numopt_c0_header_file! "bwen_checker.h" "LeanQbe/T/Examples/NumOpt/Src/c0/bwen_checker.h"
numopt_c0_file! bwenL0CardSolver "LeanQbe/T/Examples/NumOpt/Src/c0/bwen_l0_card_solver.h"

@[expose] public def bwenL0CardSolverMod : Module := { fns }

end LeanQbe.T.Examples.NumOpt.Src.L0CardSolver
