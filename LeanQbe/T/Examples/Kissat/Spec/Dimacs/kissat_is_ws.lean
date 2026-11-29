/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.Base

/-!
# Specification of `kissat_is_ws` (`Spec.Dimacs.kissat_is_ws`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Dimacs

open LeanQbe.T

/-- Specification of `kissat_is_ws(b)`. -/
@[expose] def kissatIsWsSpec : Spec [i64] [.bool] := fun (b, ()) m Q _ =>
  Q (isWsWord b, ()) m

theorem kissatIsWsSpec_xfree : Spec.XFree kissatIsWsSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Dimacs
