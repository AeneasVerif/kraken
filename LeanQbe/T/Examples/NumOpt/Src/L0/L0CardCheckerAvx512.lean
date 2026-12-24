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
# `NumOpt.Src.L0CardCheckerAvx512`: Elaborated EVEX-512 C0 IR for `L0C1` Proof-Tree Checker

Elaborates the dual-compiled C0++/C++17 verified Stage-2 EVEX-512 (`v8f64`, 32 doubles/iter)
batched `B_tile = 16` `FIXED0`-skipping `L0C1` proof-tree checker (`bwen_l0_card_checker_avx512.h`,
`41` checker functions on top of `iv64.h`, `59` functions total, including `EL0PS-1/2/4`
`FIX1`/`MP_COMP`/`MP_DOM0`, `OP_RESCREEN_MU`, 1-pass `OP_MULTICUT_{PRUNE,SCREEN}`, nonneg/KKT
`OBBT` `tag 15`, sharded frontier `tag 16`, depth-triggered subspace PSD lifting `tags 18..21`,
and self-certifying unseen-`X` check) directly from disk into
kernel `LeanQbe.T.Fn` definitions, `fns_wf`, and the exit-free module `bwenL0CardCheckerAvx512Mod`
(`<= std3`, zero `*Lemmas*` imports).
Header digests: `iv64.h@4a867aa4ae84`, `bwen_l0_card_kkt_obbt.h@e299b1638fba`,
`bwen_l0_card_depth_psd.h@ac06f8dea4bd`, `bwen_l0_card_checker_avx512.h@4f2259d2af20`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Src.L0CardCheckerAvx512

open LeanQbe.T LeanQbe.T.Examples.NumOpt.Src

numopt_c0_header_file! "iv64.h" "LeanQbe/T/Examples/NumOpt/Interval/iv64.h"
numopt_c0_header_file! "bwen_l0_card_kkt_obbt.h"
  "LeanQbe/T/Examples/NumOpt/Src/c0/bwen_l0_card_kkt_obbt.h"
numopt_c0_header_file! "bwen_l0_card_depth_psd.h"
  "LeanQbe/T/Examples/NumOpt/Src/c0/bwen_l0_card_depth_psd.h"
numopt_c0_file! bwenL0CardCheckerAvx512
  "LeanQbe/T/Examples/NumOpt/Src/c0/bwen_l0_card_checker_avx512.h"

@[expose] public def bwenL0CardCheckerAvx512Mod : Module := { fns }

end LeanQbe.T.Examples.NumOpt.Src.L0CardCheckerAvx512
