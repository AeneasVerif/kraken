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
# `NumOpt.Src.L0Checker`: Elaborated C0 IR for `bwen_l0_checker.h`

Elaborates the dual-compiled C0/C++17 a posteriori `L0B1` Branch-and-Bound proof-tree checker
(`bwen_l0_checker.h`, including `bwen_checker.h` and `iv64.h`) directly from disk into kernel
`LeanQbe.T.Fn` definitions, `fns_wf`, and the exit-free module `bwenL0CheckerMod` (`<= std3`,
zero `*Lemmas*` imports).

Note: `Spec/L0BnbDuality.lean` proves the mathematical soundness of the `L0B1` proof-tree rules,
whereas `bwenL0CheckerMod` itself has only C0 IR elaboration and `fns_wf` (no Lean WP / `ModuleOk`
code proofs). For the directly `ModuleOk`-verified x86-64 solver, see `bwen_l0_verified_solver.h`,
`NumOpt.L0Proc`, and `NativeNumOptL0Solver`.
Header digest: `iv64.h@4a867aa4ae84`, `bwen_checker.h@db815b33e565`,
`bwen_l0_checker.h@22b7c7121f26`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Src.L0Checker

open LeanQbe.T LeanQbe.T.Examples.NumOpt.Src

numopt_c0_header_file! "iv64.h" "LeanQbe/T/Examples/NumOpt/Cpp/iv64.h"
numopt_c0_header_file! "bwen_checker.h" "LeanQbe/T/Examples/NumOpt/Cpp/bwen_checker.h"
numopt_c0_file! bwenL0Checker "LeanQbe/T/Examples/NumOpt/Cpp/bwen_l0_checker.h"

@[expose] public def bwenL0CheckerMod : Module := { fns }

end LeanQbe.T.Examples.NumOpt.Src.L0Checker
