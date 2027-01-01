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
# `NumOpt.Src.L0CardFast`: Untrusted Stage-1 C0 IR for Fast Exact L0 Card, Path & Top-M

Elaborates the dual-compiled C0++/C++17 untrusted Stage-1 cardinality-constrained (`Ext 1`),
cardinality-path (`Ext 2`), and Best-M Rashomon pool (`Ext 3` + SOS1 whole-cluster branching +
cached 4-col `X^T theta` screening + `p > 2048` residual-space WS CD + `L0C1` proof-tree emitter)
Branch-and-Bound solver (`bwen_l0_card_fast*.h`, including `bwen_checker.h` and `iv64.h`) directly
from disk into compact runtime-decoded `TFlat` IR for the opaque exit-free module
`bwenL0CardFastMod` (`<= std3`, zero `*Lemmas*` imports, no `fns_wf` proofs).
Header digests: `iv64.h@4a867aa4ae84`, `bwen_checker.h@df4a9f624af7`,
`bwen_l0_card_fast_accel.h@1d5304219350`, `bwen_l0_card_fast_core.h@4037db992cb7`,
`bwen_l0_card_fast_screen.h@dc2f999caba8`, `bwen_l0_card_fast_heur.h@454040b470dd`,
`bwen_l0_card_fast_kelley.h@984d51928cf1`, `bwen_l0_card_fast_obbt_rins.h@e3b98d6bc71b`,
`bwen_l0_card_fast_kkt_obbt.h@94bc9956e6f1`, `bwen_l0_card_fast_depth_psd.h@2e2c08853100`,
`bwen_l0_card_fast_emit.h@57d2b564528a`, `bwen_l0_card_fast.h@fe18f7ccdc10`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Src.L0CardFast

open LeanQbe.T LeanQbe.T.Examples.NumOpt.Src

numopt_c0_untrusted_header_file! "iv64.h" "LeanQbe/T/Examples/NumOpt/Interval/iv64.h"
numopt_c0_untrusted_header_file! "bwen_checker.h" "LeanQbe/T/Examples/NumOpt/Src/c0/bwen_checker.h"
numopt_c0_untrusted_header_file! "bwen_l0_card_fast_accel.h"
  "LeanQbe/T/Examples/NumOpt/Src/Stage1Untrusted/c0/bwen_l0_card_fast_accel.h"
numopt_c0_untrusted_header_file! "bwen_l0_card_fast_core.h"
  "LeanQbe/T/Examples/NumOpt/Src/Stage1Untrusted/c0/bwen_l0_card_fast_core.h"
numopt_c0_untrusted_header_file! "bwen_l0_card_fast_screen.h"
  "LeanQbe/T/Examples/NumOpt/Src/Stage1Untrusted/c0/bwen_l0_card_fast_screen.h"
numopt_c0_untrusted_header_file! "bwen_l0_card_fast_heur.h"
  "LeanQbe/T/Examples/NumOpt/Src/Stage1Untrusted/c0/bwen_l0_card_fast_heur.h"
numopt_c0_untrusted_header_file! "bwen_l0_card_fast_kelley.h"
  "LeanQbe/T/Examples/NumOpt/Src/Stage1Untrusted/c0/bwen_l0_card_fast_kelley.h"
numopt_c0_untrusted_header_file! "bwen_l0_card_fast_obbt_rins.h"
  "LeanQbe/T/Examples/NumOpt/Src/Stage1Untrusted/c0/bwen_l0_card_fast_obbt_rins.h"
numopt_c0_untrusted_header_file! "bwen_l0_card_fast_kkt_obbt.h"
  "LeanQbe/T/Examples/NumOpt/Src/Stage1Untrusted/c0/bwen_l0_card_fast_kkt_obbt.h"
numopt_c0_untrusted_header_file! "bwen_l0_card_fast_depth_psd.h"
  "LeanQbe/T/Examples/NumOpt/Src/Stage1Untrusted/c0/bwen_l0_card_fast_depth_psd.h"
numopt_c0_untrusted_header_file! "bwen_l0_card_fast_emit.h"
  "LeanQbe/T/Examples/NumOpt/Src/Stage1Untrusted/c0/bwen_l0_card_fast_emit.h"
numopt_c0_untrusted_file!
  "LeanQbe/T/Examples/NumOpt/Src/Stage1Untrusted/c0/bwen_l0_card_fast.h"

public def bwenL0CardFastMod : Module := { fns }

end LeanQbe.T.Examples.NumOpt.Src.L0CardFast
