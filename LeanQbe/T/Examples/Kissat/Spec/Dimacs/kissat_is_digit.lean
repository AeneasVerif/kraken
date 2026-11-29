/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.Base

/-!
# Specification of `kissat_is_digit` (`Spec.Dimacs.kissat_is_digit`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Dimacs

open LeanQbe.T

/-- Specification of `kissat_is_digit(b)`. -/
@[expose] def kissatIsDigitSpec : Spec [i64] [.bool] := fun (b, ()) m Q _ =>
  Q (isDigitWord b, ()) m

theorem kissatIsDigitSpec_xfree : Spec.XFree kissatIsDigitSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Dimacs
