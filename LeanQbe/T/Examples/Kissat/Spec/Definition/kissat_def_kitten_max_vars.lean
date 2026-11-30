/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base

/-!
# Specification of `kissat_def_kitten_max_vars`
(`Spec.Definition.kissat_def_kitten_max_vars`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Definition

open LeanQbe.T

/-- Exact pure specification for `kissat_def_kitten_max_vars`. -/
@[expose] def defKittenMaxVarsSpec : Spec [i64] [i64] :=
  fun (cap, ()) m Q _ =>
    Q (BitVec.ofNat 64 (fidK6MaxV cap.toNat), ()) m

end LeanQbe.T.Examples.Kissat.Spec.Definition
