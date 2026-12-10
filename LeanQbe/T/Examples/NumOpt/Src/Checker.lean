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
# `NumOpt.Src.Checker`: Elaborated C0 IR for `iv64.h` + `bwen_checker.h`

Elaborates the dual-compiled C0++/C++17 a posteriori Fenchel-duality and Gap-Safe screening
checker (`bwen_checker.h`, including `iv64.h`) directly from disk into kernel `LeanQbe.T.Fn`
definitions, `fns_wf`, and the exit-free module `bwenCheckerMod` (`<= std3`, zero `*Lemmas*`
imports). Header digests: `iv64.h@bcd4465e4acb`, `bwen_checker.h@6a7a8348339e`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Src.Checker

open LeanQbe.T LeanQbe.T.Examples.NumOpt.Src

numopt_c0_header_file! "iv64.h" "LeanQbe/T/Examples/NumOpt/Cpp/iv64.h"
numopt_c0_file! bwenChecker "LeanQbe/T/Examples/NumOpt/Cpp/bwen_checker.h"

@[expose] public def bwenCheckerMod : Module := ⟨fns, [], []⟩

end LeanQbe.T.Examples.NumOpt.Src.Checker
