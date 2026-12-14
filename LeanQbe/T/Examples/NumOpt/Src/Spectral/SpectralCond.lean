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
# `NumOpt.Src.Spectral.SpectralCond`: Elaborated C0 IR for `iv64.h` + `bwen_spectral_cond.h`

Elaborates the dual-compiled C0/C++17 verified opt-in Spectral Conditioner (`bwen_spectral_cond.h`,
`22` functions on top of `18` `iv64.h` functions, `40` functions total) directly from disk into
kernel `LeanQbe.T.Fn` definitions, `fns_wf`, and the exit-free module `bwenSpectralCondMod`
(`<= std3`, zero `*Lemmas*` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Src.Spectral

open LeanQbe.T LeanQbe.T.Examples.NumOpt.Src

numopt_c0_header_file! "../../Interval/iv64.h" "LeanQbe/T/Examples/NumOpt/Interval/iv64.h"
-- Keep in sync with `bwen_spectral_cond.h` (`mc = min(32, m + 8)`, `n <= 1` identity fallback).
numopt_c0_file! bwenSpectralCond "LeanQbe/T/Examples/NumOpt/Src/c0/bwen_spectral_cond.h"

@[expose] public def bwenSpectralCondMod : Module := { fns }

end LeanQbe.T.Examples.NumOpt.Src.Spectral
