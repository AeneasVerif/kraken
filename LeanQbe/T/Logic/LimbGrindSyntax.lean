/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.LimbGrind
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Elab.Tactic.Grind
public meta import LeanQbe.T.Logic.LimbGrindTactics

/-!
# `LimbGrind V2` Tactic & `@[fc_limb]` Attribute Syntax (`Logic.LimbGrindSyntax`)

Syntax declarations and thin attribute/tactic entrypoints delegating to
`LeanQbe.T.Logic.LimbGrindTactics` (imported via `public meta import` so non-`meta` proof closures
do not deserialize IR). Auto-wired into `LeanQbe.T.Logic.C0Grind`.
-/

set_option autoImplicit false

namespace LeanQbe.T.LimbGrind

public section

/-- Register a multi-radix evaluator bridge, unfold target, opaque modulus/radix base, or `grind`
rule for `c0_limb` without dependency inversion (`@[fc_limb]`, `@[fc_limb rw]`, `@[fc_limb unfold]`,
`@[fc_limb base]`, `@[fc_limb grind]`; supports `local` and `scoped`). -/
syntax (name := fcLimbAttr) "fc_limb" (ppSpace (&"rw" <|> &"unfold" <|> &"base" <|> &"grind"))? :
  attr

/-- Auto-wired multi-radix, symbolic-carry, and limb-bound closer (`<= std3`). Prunes spatial/AST
hypotheses, normalizes `2^(w*(a+b))`, concrete radix powers, limb windows (`take`/`drop`/`set`), and
registered `@[fc_limb]` rules, generalizes opaque radices/moduli, and closes via bounded
`grind (hom := true)` (with `Nat`-subtraction / `Int`-ring lift). -/
syntax (name := c0Limb) "c0_limb" Lean.Parser.Tactic.optConfig
  (" [" withoutPosition(Lean.Parser.Tactic.grindParam,*) "]")? : tactic

end

meta section

open Lean Elab Tactic

initialize registerBuiltinAttribute {
  name            := `fcLimbAttr
  descr           := "Register multi-radix evaluator/bridge/base/grind rule for `c0_limb`"
  applicationTime := .afterTypeChecking
  add             := addFcLimbAttrImpl
}

@[tactic c0Limb] public def evalC0Limb : Tactic := fun stx => do
  let `(tactic| c0_limb $configStx:optConfig $[ [ $params?:grindParam,* ] ]?) := stx
    | throwUnsupportedSyntax
  evalC0LimbImpl configStx params?

end

end LeanQbe.T.LimbGrind
