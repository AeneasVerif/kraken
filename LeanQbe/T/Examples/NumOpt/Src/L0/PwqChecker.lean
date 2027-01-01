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
# `NumOpt.Src.L0.PwqChecker`: Elaborated C0 IR for Generalized Piecewise-Quadratic `PWC1` Checker

Elaborates the dual-compiled C0++/C++17 verified Stage-2 generalized piecewise-quadratic
(asymmetric expectile, rail-clipped Tobit, and Huber-capped) `ℓ₀`-cardinality proof-tree checker
(`bwen_pwq_l0_checker.h`, `18` functions on top of `iv64.h`, `36` functions total, supporting
`EXACT_K`, `COMP_DISTINCT`, `MIN_EFFECT`, Top-`M` Rashomon pools, safe screening, and strict-root
nonnegative `PWQ_OBBT`) directly from disk into kernel `LeanQbe.T.Fn` definitions, `fns_wf`, and
the exit-free module `bwenPwqL0CheckerMod` (`<= std3`, zero `*Lemmas*` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Src.L0.PwqChecker

open LeanQbe.T LeanQbe.T.Examples.NumOpt.Src

numopt_c0_header_file! "iv64.h" "LeanQbe/T/Examples/NumOpt/Interval/iv64.h"
numopt_c0_file! bwenPwqL0Checker "LeanQbe/T/Examples/NumOpt/Src/c0/bwen_pwq_l0_checker.h"

@[expose] public def bwenPwqL0CheckerMod : Module := { fns }

end LeanQbe.T.Examples.NumOpt.Src.L0.PwqChecker
