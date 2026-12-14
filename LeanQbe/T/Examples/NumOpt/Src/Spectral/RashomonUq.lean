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
# `NumOpt.Src.Spectral.RashomonUq`: Elaborated C0 IR for `iv64.h` + `bwen_rashomon_uq_checker.h`

Elaborates the dual-compiled pure-C0/C++17 Stage-2 `RUQ1` certifier (`bwen_rashomon_uq_checker.h`,
`6` functions on top of `18` `iv64.h` functions, `24` functions total, v2 with explicit fail-closed
finiteness/sign guards on `den_lo`, `v_lo`/`v2_hi`, and `z_lo <= z_hi`) directly from disk into
kernel `LeanQbe.T.Fn` definitions, `fns_wf`, and the exit-free module `bwenRashomonUqMod`
(`<= std3`, zero `*Lemmas*` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Src.Spectral.RashomonUq

open LeanQbe.T LeanQbe.T.Examples.NumOpt.Src

numopt_c0_header_file! "iv64.h" "LeanQbe/T/Examples/NumOpt/Interval/iv64.h"
numopt_c0_file! bwenRashomonUq "LeanQbe/T/Examples/NumOpt/Src/c0/bwen_rashomon_uq_checker.h"

@[expose] public def bwenRashomonUqMod : Module := { fns }

end LeanQbe.T.Examples.NumOpt.Src.Spectral.RashomonUq
