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
# `NumOpt.Slvs.Src.KrawczykCheck`: Elaborated Pure-GPR C0 IR for `slvs1_krawczyk_checker.h`

Elaborates the dual-compiled C0 / C11 `SLVS1` pure-GPR 60-bit shared-exponent dyadic ball
(`BrepFb64`) Krawczyk + Neumann rank/DOF + `#certifyBox` GD&T checker (`slvs1_krawczyk_checker.h`)
directly from disk into kernel `LeanQbe.T.Fn` definitions, `fns_wf`, and the exit-free module
`slvs1KrawczykMod` (`<= std3`, zero `f64`/vector IR ops — dual-arch `Amd64` + `Arm64` ready!).
Header sha256: `1697bb58efbb69c3ba3166114c2bad1141a6394e170b492cfc3a4c542b9e3bd2`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Slvs.Src.KrawczykCheck

open LeanQbe.T LeanQbe.T.Examples.NumOpt.Src

numopt_c0_file! slvs1Krawczyk "LeanQbe/T/Examples/NumOpt/Slvs/Src/c0/slvs1_krawczyk_checker.h"

@[expose] public def slvs1KrawczykMod : Module := { fns }

end LeanQbe.T.Examples.NumOpt.Slvs.Src.KrawczykCheck
