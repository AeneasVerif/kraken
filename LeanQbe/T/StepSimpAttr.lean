module

public meta import Lean.Meta.Tactic.Simp.RegisterCommand

/-!
# `[t_step_simp]` Simp Attribute Registration (`StepSimpAttr`)

Registers the `t_step_simp` simp attribute in its own upstream leaf module so `LeanQbe.T.StepSimp`
and target backend bases can tag `@[t_step_simp]` step-simplification rules directly.
-/

set_option autoImplicit false

public section

register_simp_attr t_step_simp
