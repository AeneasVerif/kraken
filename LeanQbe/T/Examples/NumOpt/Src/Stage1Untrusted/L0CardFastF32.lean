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
# `NumOpt.Src.L0CardFastF32`: Untrusted Stage-1 C0 IR for `f32`-Storage `L0CardFast`

Elaborates the strict-C0 untrusted Stage-1 `f32`-storage (`BWF1`) exact `L0`-Card / Top-`M`
Rashomon / `COMP_DISTINCT` / `MinEffectFeas` Branch-and-Bound solver (`bwen_l0_card_fast_f32.h`,
using verified `c0_v4f64_loadu_f32` → `vcvtps2pd ymm, [mem_128]` + `vfmadd231pd`, `0` scalar
`cvtss2sd`, emitting standard `L0C1` proof trees verified by exact `f64` `bwenL0CardCheckerImg`)
into compact runtime-decoded `TFlat` IR for the opaque module `bwenL0CardFastF32Mod` (`<= std3`,
no `fns_wf` proofs).
Header digests: `iv64.h@4a867aa4ae84`, `bwen_l0_card_fast_f32.h@1ef83883332a`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Src.L0CardFastF32

open LeanQbe.T LeanQbe.T.Examples.NumOpt.Src

numopt_c0_untrusted_header_file! "iv64.h" "LeanQbe/T/Examples/NumOpt/Interval/iv64.h"
numopt_c0_untrusted_file!
  "LeanQbe/T/Examples/NumOpt/Src/Stage1Untrusted/c0/bwen_l0_card_fast_f32.h"

public def bwenL0CardFastF32Mod : Module := { fns }

end LeanQbe.T.Examples.NumOpt.Src.L0CardFastF32
