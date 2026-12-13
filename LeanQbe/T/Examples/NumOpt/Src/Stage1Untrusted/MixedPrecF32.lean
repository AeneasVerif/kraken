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
# `NumOpt.Src.MixedPrecF32`: Elaborated C0 IR for Stage-1 `f32`-Storage Solver (`bwen_solver_f32.h`)

Elaborates the strict-C0 Stage-1 `f32`-storage (`BWF1`) convex solver (`bwen_solver_f32.h`,
using verified `c0_v4f64_loadu_f32` → `vcvtps2pd ymm, [mem_128]` + `vfmadd231pd`, `0` scalar
`cvtss2sd`, plus active-set `f64` polish `bwen_f32_polish_f64_bytes`) into kernel `LeanQbe.T.Fn`
definitions, `fns_wf`, and `bwenMixedPrecF32Mod` (`<= std3`).
Header digest: `iv64.h@4a867aa4ae84`, `bwen_solver_f32.h@a5f960ca5801`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Src.MixedPrecF32

open LeanQbe.T LeanQbe.T.Examples.NumOpt.Src

numopt_c0_header_file! "iv64.h" "LeanQbe/T/Examples/NumOpt/Interval/iv64.h"
numopt_c0_file! bwenMixedPrecF32
  "LeanQbe/T/Examples/NumOpt/Src/Stage1Untrusted/c0/bwen_solver_f32.h"

@[expose] public def bwenMixedPrecF32Mod : Module := { fns }

end LeanQbe.T.Examples.NumOpt.Src.MixedPrecF32
