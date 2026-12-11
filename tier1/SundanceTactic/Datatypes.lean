/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Tactic.Datatype
public import SundanceTactic.Derive

/-!
# `SmtDatatype` instances for core inductive types

`Option`, `Prod`, `Sum` and `List` as algebraic datatypes for `by sundance`, by
`deriving SmtDatatype` (`SundanceTactic/Derive.lean`).
-/

set_option autoImplicit false

public section

deriving instance LeanQbe.T.Examples.Sundance.Tactic.SmtDatatype for Option, Prod, Sum, List

end
