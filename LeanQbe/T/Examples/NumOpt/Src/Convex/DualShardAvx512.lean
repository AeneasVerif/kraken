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
# `NumOpt.Src.DualShardAvx512`: Elaborated C0 IR for `iv64.h` + `bwen_dual_shard_avx512.h`

Elaborates the dual-compiled C0++/C++17 1-pass fused 4-col EVEX-512 (`v8f64`, 32 doubles/iter)
+ multi-core sharded Stage-2 convex checker (`bwen_dual_shard_avx512.h`, including `iv64.h`)
directly from disk into kernel `LeanQbe.T.Fn` definitions, `fns_wf`, and `bwenDualShardAvx512Mod`
(`<= std3`, zero `*Lemmas*` imports).
Header digests: `iv64.h@4a867aa4ae84`, `bwen_dual_shard_avx512.h@b30d549bc324`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Src.DualShardAvx512

open LeanQbe.T LeanQbe.T.Examples.NumOpt.Src

numopt_c0_header_file! "iv64.h" "LeanQbe/T/Examples/NumOpt/Interval/iv64.h"
numopt_c0_file! bwenDualShardAvx512
  "LeanQbe/T/Examples/NumOpt/Src/c0/bwen_dual_shard_avx512.h"

@[expose] public def bwenDualShardAvx512Mod : Module := { fns }

end LeanQbe.T.Examples.NumOpt.Src.DualShardAvx512
