/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Elab
public import LeanQbe.T.Frontend.C0.ProjectElab
public import LeanQbe.T.Frontend.C0.Cpp.Elab
public meta import Lean.Elab.Command
public meta import LeanQbe.T.Frontend.C0.Elab
public meta import LeanQbe.T.Frontend.C0.ProjectElab
public meta import LeanQbe.T.Frontend.C0.Cpp.Elab

/-! Thin C0/C++0 project elaboration commands for `Examples/LeanKernel/Runtime`
(`*Elab.lean` per M3). -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Runtime

public section

meta section
open Lean Elab Command

scoped elab "lk_c0! " pfx:ident src:str : command =>
  LeanQbe.T.Frontend.C0.elabC0Module (some pfx.getId) src.getString
    (forceExpose := true) (emitWf := true)

scoped elab "lk_cpp0! " pfx:ident src:str : command =>
  LeanQbe.T.Frontend.C0.Cpp.elabCpp0Module (some pfx.getId) src.getString
    (forceExpose := true) (emitWf := true) (pruneInline := true)

end

end

end LeanQbe.T.Examples.LeanKernel.Runtime
