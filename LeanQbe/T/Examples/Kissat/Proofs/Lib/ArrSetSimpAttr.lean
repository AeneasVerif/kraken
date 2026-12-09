/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean.Meta.Tactic.Simp.RegisterCommand

/-!
# `[arrset_simp]` Attribute for Per-Tag Kissat `ArrSet` Rewriting (`Proofs.Lib.ArrSetSimpAttr`)

Registers `arrset_simp` so concrete per-tag `ArrayFieldTag`, `ArrVals`, `arrAtom`, and
`expectedArrLen` equations can be simplified without realizing 41-arm matcher `congr_eq_*` rules.
-/

set_option autoImplicit false

public meta section

/-- Simp set of per-tag `ArrayFieldTag`, `ArrVals`, `arrAtom`, and `expectedArrLen` equations. -/
register_simp_attr arrset_simp

end
