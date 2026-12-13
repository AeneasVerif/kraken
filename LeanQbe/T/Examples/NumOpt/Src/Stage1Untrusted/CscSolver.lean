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
# `NumOpt.Src.CscSolver`: Elaborated C0 IR for Sparse CSC (`BWN2`) `bwen_csc.h`

Elaborates the dual-compiled C0++/C++17 sparse CSC (`BWN2`) solver (`bwen_csc.h` with
Cauchy-Schwarz/Rump interval certification, Celer working sets, and dual extrapolation,
including `bwen_checker.h` and `iv64.h`) directly from disk into kernel `LeanQbe.T.Fn`
definitions, `fns_wf`, and the exit-free module `bwenCscSolverMod` (`<= std3`).
Header digest: `iv64.h@4a867aa4ae84`, `bwen_checker.h@f8fd47e4c7d2`,
`bwen_csc.h@455926081009`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Src.CscSolver

open LeanQbe.T LeanQbe.T.Examples.NumOpt.Src

numopt_c0_header_file! "iv64.h" "LeanQbe/T/Examples/NumOpt/Interval/iv64.h"
numopt_c0_header_file! "bwen_checker.h" "LeanQbe/T/Examples/NumOpt/Src/c0/bwen_checker.h"
numopt_c0_file! bwenCscSolver "LeanQbe/T/Examples/NumOpt/Src/Stage1Untrusted/c0/bwen_csc.h"

@[expose] public def bwenCscSolverMod : Module := { fns }

end LeanQbe.T.Examples.NumOpt.Src.CscSolver
