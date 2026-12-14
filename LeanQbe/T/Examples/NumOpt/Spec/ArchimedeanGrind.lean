/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanField

/-!
# `NumOpt.Spec.ArchimedeanGrind`: Scoped `Lean.Grind` Ordered-Ring Instances for `ArchimedeanField`

Pure Tier-0 (`Init`-only, `0` Mathlib, `<= std3`) facade module re-exporting
`LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanGrind` (defined canonically in `Spec.ArchimedeanField`).
Proof modules working over `[ArchimedeanField R]` open the scoped ordered-ring instances and
`ofRat` rewrite rules with `open scoped ArchimedeanGrind` (zero copy-pasted instance blocks).
-/
