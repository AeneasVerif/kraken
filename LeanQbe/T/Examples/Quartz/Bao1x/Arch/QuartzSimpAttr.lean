/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean.Meta.Tactic.Simp.RegisterCommand

/-!
# `[quartz_simp]` Simp Attribute Leaf (`LeanQbe.T.Examples.Quartz.Bao1x.Arch.QuartzSimpAttr`)

Dedicated `*Attr` leaf registering `@[quartz_simp]` without pulling `Lean.Meta` into
non-meta `public import`s of `Bao1x.Arch.Prelude`.
-/

set_option autoImplicit false

public meta section

/-- Simp attribute for Quartz denotational evaluation and `BitVec 1` normalization. -/
register_simp_attr quartz_simp

end
