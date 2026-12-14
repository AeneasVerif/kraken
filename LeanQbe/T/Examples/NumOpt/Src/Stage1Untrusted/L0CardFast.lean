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
cardinality-path (`Ext 2`), and Best-M Rashomon pool (`Ext 3` + SOS1 whole-cluster branching +
cached 4-col `X^T theta` screening + `p > 2048` residual-space WS CD + `L0C1` proof-tree emitter)
Branch-and-Bound solver (`bwen_l0_card_fast*.h`, including `bwen_checker.h` and `iv64.h`) directly
from disk into kernel `LeanQbe.T.Fn` definitions, `fns_wf`, and the exit-free module
`bwenL0CardFastMod` (`<= std3`, zero `*Lemmas*` imports).
Header digests: `iv64.h@4a867aa4ae84`, `bwen_checker.h@df4a9f624af7`,
`bwen_l0_card_fast_accel.h@79113ba3d1d7`, `bwen_l0_card_fast_core.h@4037db992cb7`,
`bwen_l0_card_fast_screen.h@92df583bf1b6`, `bwen_l0_card_fast_heur.h@e772f34dc0d1`,
`bwen_l0_card_fast_kelley.h@984d51928cf1`, `bwen_l0_card_fast_emit.h@fa21f4c3ce5f`,
`bwen_l0_card_fast.h@603fbcb0f434`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Src.L0CardFast

open LeanQbe.T LeanQbe.T.Examples.NumOpt.Src

numopt_c0_header_file! "iv64.h" "LeanQbe/T/Examples/NumOpt/Interval/iv64.h"
numopt_c0_header_file! "bwen_checker.h" "LeanQbe/T/Examples/NumOpt/Src/c0/bwen_checker.h"
numopt_c0_header_file! "bwen_l0_card_fast_accel.h"
  "LeanQbe/T/Examples/NumOpt/Src/Stage1Untrusted/c0/bwen_l0_card_fast_accel.h"
numopt_c0_header_file! "bwen_l0_card_fast_core.h"
  "LeanQbe/T/Examples/NumOpt/Src/Stage1Untrusted/c0/bwen_l0_card_fast_core.h"
numopt_c0_header_file! "bwen_l0_card_fast_screen.h"
  "LeanQbe/T/Examples/NumOpt/Src/Stage1Untrusted/c0/bwen_l0_card_fast_screen.h"
numopt_c0_header_file! "bwen_l0_card_fast_heur.h"
  "LeanQbe/T/Examples/NumOpt/Src/Stage1Untrusted/c0/bwen_l0_card_fast_heur.h"
numopt_c0_header_file! "bwen_l0_card_fast_kelley.h"
  "LeanQbe/T/Examples/NumOpt/Src/Stage1Untrusted/c0/bwen_l0_card_fast_kelley.h"
numopt_c0_header_file! "bwen_l0_card_fast_emit.h"
  "LeanQbe/T/Examples/NumOpt/Src/Stage1Untrusted/c0/bwen_l0_card_fast_emit.h"
numopt_c0_file! bwenL0CardFast
  "LeanQbe/T/Examples/NumOpt/Src/Stage1Untrusted/c0/bwen_l0_card_fast.h"

@[expose] public def bwenL0CardFastMod : Module := { fns }

end LeanQbe.T.Examples.NumOpt.Src.L0CardFast
