/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Elab
public import LeanQbe.T.Frontend.C0.ProjectElab
public meta import Lean.Elab.Command
public meta import LeanQbe.T.Frontend.C0.Elab
public meta import LeanQbe.T.Frontend.C0.ProjectElab

/-! Thin C0 project elaboration command for `Examples/LeanKernel/Accel/Hook` (`*Elab.lean` per M3).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.Hook

public section

meta section
open Lean Elab Command

scoped elab "lk_hook_c0! " pfx:ident src:str : command =>
  LeanQbe.T.Frontend.C0.elabC0Module (some pfx.getId) src.getString
    (forceExpose := true) (emitWf := true)

end

end

end LeanQbe.T.Examples.LeanKernel.Accel.Hook
