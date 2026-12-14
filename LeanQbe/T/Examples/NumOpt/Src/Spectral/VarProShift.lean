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
# `NumOpt.Src.Spectral.VarProShift`: Elaborated C0 IR for `iv64.h` + `bwen_varpro_shift_apply.h`

Elaborates the dual-compiled pure-C0/C++17 verified opt-in `#6 VarPro` 1D wavelength-shift applier
(`bwen_varpro_shift_apply.h`, `3` functions on top of `18` `iv64.h` functions, `21` functions total)
directly from disk into kernel `LeanQbe.T.Fn` definitions, `fns_wf`, and the exit-free module
`bwenVarProShiftMod` (`<= std3`, zero `*Lemmas*` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Src.Spectral.VarProShift

open LeanQbe.T LeanQbe.T.Examples.NumOpt.Src

numopt_c0_header_file! "iv64.h" "LeanQbe/T/Examples/NumOpt/Interval/iv64.h"
numopt_c0_file! bwenVarProShift "LeanQbe/T/Examples/NumOpt/Src/c0/bwen_varpro_shift_apply.h"

@[expose] public def bwenVarProShiftMod : Module := { fns }

end LeanQbe.T.Examples.NumOpt.Src.Spectral.VarProShift
