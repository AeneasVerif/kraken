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
# `NumOpt.Src.Solver`: Untrusted Stage-1 C0 IR for Safeguarded Celer-Accelerated `bwen_solver.h`

Elaborates the dual-compiled C0++/C++17 untrusted Stage-1 proposal solver (`bwen_solver.h` v2 with
Celer working sets, dual extrapolation, compact WS-Anderson, lazy active Gram, guarded
`c0_f64_fma`, and safeguarded monotone CCD cycle `bwen_monotone_ccd_cycle`, including
`bwen_checker.h` and `iv64.h`) directly from disk into compact runtime-decoded `TFlat` IR for the
opaque exit-free module `bwenSolverMod` (`<= std3`, zero `*Lemmas*` imports, no `fns_wf` proofs).
Header digest: `iv64.h@4a867aa4ae84`, `bwen_checker.h@df4a9f624af7`,
`bwen_solver_accel.h@4f0f68798e92`, `bwen_solver.h@88015fe13467`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Src.Solver

open LeanQbe.T LeanQbe.T.Examples.NumOpt.Src

numopt_c0_untrusted_header_file! "iv64.h" "LeanQbe/T/Examples/NumOpt/Interval/iv64.h"
numopt_c0_untrusted_header_file! "bwen_checker.h" "LeanQbe/T/Examples/NumOpt/Src/c0/bwen_checker.h"
numopt_c0_untrusted_header_file! "bwen_solver_accel.h"
  "LeanQbe/T/Examples/NumOpt/Src/Stage1Untrusted/c0/bwen_solver_accel.h"
numopt_c0_untrusted_file! "LeanQbe/T/Examples/NumOpt/Src/Stage1Untrusted/c0/bwen_solver.h"

public def bwenSolverMod : Module := { fns }

end LeanQbe.T.Examples.NumOpt.Src.Solver
