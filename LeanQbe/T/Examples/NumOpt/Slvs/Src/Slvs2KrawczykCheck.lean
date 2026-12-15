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
# `NumOpt.Slvs.Src.Slvs2KrawczykCheck`: Elaborated Pure-GPR C0 IR for `slvs2_krawczyk_checker.h`

Elaborates the dual-compiled C0 / C11 `SLVS2` pure-GPR 60-bit shared-exponent dyadic ball
(`BrepFb64`) transcendental (`SIN`/`COS`/`ASIN`/`ACOS`) + algebraic Krawczyk + Neumann rank/DOF
+ `#certifyBox` GD&T checker (`slvs2_krawczyk_checker.h`, 56 functions, 100% backward-compatible
with `SLVS1` v1) directly from disk into kernel `LeanQbe.T.Fn` definitions, `fns_wf`, and the
exit-free module `slvs2KrawczykMod` (`<= std3`, zero `f64`/vector IR ops — dual-arch `Amd64` +
`Arm64` ready!).
Header sha256: `9182fff3e4c94740e7380447f64993f9b29245889f20224788d85e70741f1303`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Slvs.Src.Slvs2KrawczykCheck

open LeanQbe.T LeanQbe.T.Examples.NumOpt.Src

numopt_c0_file! slvs2Krawczyk "LeanQbe/T/Examples/NumOpt/Slvs/Src/c0/slvs2_krawczyk_checker.h"

@[expose] public def slvs2KrawczykMod : Module := { fns }

end LeanQbe.T.Examples.NumOpt.Slvs.Src.Slvs2KrawczykCheck
