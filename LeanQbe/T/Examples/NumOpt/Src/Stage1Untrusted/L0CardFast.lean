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
# `NumOpt.Src.L0CardFast`: Elaborated C0 IR for Fast Exact L0 Card, Path & Top-M

Elaborates the dual-compiled C0++/C++17 unified exact cardinality-constrained (`Ext 1`),
cardinality-path (`Ext 2`), and Best-M Rashomon pool (`Ext 3` + `comp_distinct` cluster-max
dual) Branch-and-Bound solver (`bwen_l0_card_fast.h` + `bwen_l0_card_fast_accel.h`, including
`bwen_checker.h` and `iv64.h`) directly from disk into kernel `LeanQbe.T.Fn` definitions,
`fns_wf`, and the exit-free module `bwenL0CardFastMod` (`<= std3`, zero `*Lemmas*` imports).
Header digest: `iv64.h@4a867aa4ae84`, `bwen_checker.h@f8fd47e4c7d2`,
`bwen_l0_card_fast_accel.h@c1d3155d2b1c`, `bwen_l0_card_fast.h@83c5dd6239f1`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Src.L0CardFast

open LeanQbe.T LeanQbe.T.Examples.NumOpt.Src

numopt_c0_header_file! "iv64.h" "LeanQbe/T/Examples/NumOpt/Interval/iv64.h"
numopt_c0_header_file! "bwen_checker.h" "LeanQbe/T/Examples/NumOpt/Src/c0/bwen_checker.h"
numopt_c0_header_file! "bwen_l0_card_fast_accel.h"
  "LeanQbe/T/Examples/NumOpt/Src/Stage1Untrusted/c0/bwen_l0_card_fast_accel.h"
numopt_c0_file! bwenL0CardFast
  "LeanQbe/T/Examples/NumOpt/Src/Stage1Untrusted/c0/bwen_l0_card_fast.h"

@[expose] public def bwenL0CardFastMod : Module := { fns }

end LeanQbe.T.Examples.NumOpt.Src.L0CardFast
