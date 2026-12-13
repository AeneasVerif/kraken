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
# `NumOpt.Src.CscChecker`: Elaborated C0 IR for `iv64.h` + `bwen_csc_checker.h`

Elaborates the dual-compiled C0++/C++17 `BWN2` sparse CSC a posteriori Fenchel-duality checker
(`bwen_csc_checker.h`, including `iv64.h`) directly from disk into kernel `LeanQbe.T.Fn`
definitions, `fns_wf`, and the exit-free module `bwenCscCheckerMod` (`<= std3`, zero `*Lemmas*`
imports). Header digests: `iv64.h@4a867aa4ae84`, `bwen_csc_checker.h@a8cb7bd60760`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Src.CscChecker

open LeanQbe.T LeanQbe.T.Examples.NumOpt.Src

numopt_c0_header_file! "iv64.h" "LeanQbe/T/Examples/NumOpt/Interval/iv64.h"
numopt_c0_file! bwenCscChecker "LeanQbe/T/Examples/NumOpt/Src/c0/bwen_csc_checker.h"

@[expose] public def bwenCscCheckerMod : Module := { fns }

end LeanQbe.T.Examples.NumOpt.Src.CscChecker
