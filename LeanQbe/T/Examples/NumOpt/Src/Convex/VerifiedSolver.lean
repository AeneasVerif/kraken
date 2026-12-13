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
# `NumOpt.Src.VerifiedSolver`: Elaborated C0 IR for Safeguarded Monotone `bwen_verified_solver.h`

Elaborates the dual-compiled C0++/C++17 verified safeguarded monotone solver
(`bwen_verified_solver.h`, 16 solver functions on top of `bwen_checker.h` and `iv64.h`,
55 functions total, zero `extra_pool` / `ws_list`) directly from disk into kernel
`LeanQbe.T.Fn` definitions, `fns_wf`, and the exit-free module `bwenVerifiedSolverMod`
(`<= std3`, zero `*Lemmas*` imports).
Header digests: `iv64.h@4a867aa4ae84`, `bwen_checker.h@df4a9f624af7`,
`bwen_verified_solver.h@f6be3f6f928d`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Src.VerifiedSolver

open LeanQbe.T LeanQbe.T.Examples.NumOpt.Src

numopt_c0_header_file! "iv64.h" "LeanQbe/T/Examples/NumOpt/Interval/iv64.h"
numopt_c0_header_file! "bwen_checker.h" "LeanQbe/T/Examples/NumOpt/Src/c0/bwen_checker.h"
numopt_c0_file! bwenVerifiedSolver "LeanQbe/T/Examples/NumOpt/Src/c0/bwen_verified_solver.h"

@[expose] public def bwenVerifiedSolverMod : Module := { fns }

end LeanQbe.T.Examples.NumOpt.Src.VerifiedSolver
