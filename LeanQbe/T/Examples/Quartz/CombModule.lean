/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.Wf

/-!
# Lightweight Combinational Quartz Module (`LeanQbe.T.Examples.Quartz.CombModule`)

Defines `QCombModule`, `QCombModule.Wf`, and `QCombModule.eval` inside namespace
`LeanQbe.T.Examples.Quartz.Backend` without pulling in the heavy CEC/AIG/ARiSCA/Bitblast
backend modules (`AriscaBridge`, `QuartzCec`, `QuartzRModule`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Backend

open LeanQbe.T.Examples.Quartz

@[expose] public section

/-- Bundled combinational Quartz module parameterized over `(In Out : QType)`. -/
structure QCombModule (In Out : QType) where
  name : String
  body : ∀ var fn, QFns var fn In Out

namespace QCombModule

/-- Well-formedness of a combinational Quartz module via `QFns.Wf`. -/
def Wf {In Out : QType} (m : QCombModule In Out) : Prop :=
  QFns.Wf m.body

/-- Reference functional evaluation in Lean's denotational Quartz semantics. -/
def eval {In Out : QType} (m : QCombModule In Out) (x : In.interp) : Out.interp :=
  (m.body QType.interp QType.interpFn).interp x

end QCombModule

end

end LeanQbe.T.Examples.Quartz.Backend
