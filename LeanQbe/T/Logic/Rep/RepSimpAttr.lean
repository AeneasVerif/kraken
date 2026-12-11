/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean.Meta.Tactic.Simp.RegisterCommand

/-!
# `[rep_simp]` Simp Attribute Registration (`Logic.Rep.RepSimpAttr`)

Registers the `rep_simp` simp attribute in its own upstream leaf module so `Logic.Rep.*` tactic
and simp modules can tag `@[rep_simp]` normalization rules without pulling `Lean.Meta` into
zero-meta representation modules.
-/

set_option autoImplicit false

public section

register_simp_attr rep_simp
