/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.ProjectElab
public meta import LeanQbe.T.Frontend.C0.ProjectElab

/-!
# `NumOpt.Src.HeaderElab`: Dual-Compiled C0++ Header Registration & Elaboration

Registers on-disk dual-compiled C0++/C++17 headers (`iv64.h`, `bwen_checker.h`) into `c0HeaderExt`
(leaving host-shim `c0.h` unregistered so C0 uses its built-in types and `f64` intrinsics) and
elaborates `bwen_checker.h` / `bwen_solver.h` via `elabProjectC0` (`pruneInline := true`,
`postlude := true`, `exits := []`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Src

open LeanQbe.T LeanQbe.T.Frontend.C0

public section

theorem numopt_wf_of_reify {as rs : List Ty} {f : Func as rs}
    (h : f = fun V L xs => denote V L (toTFlat (f K KL (Tup.levels as 0)) as.length 0)
      (pushTup xs []) []) : Func.Wf f :=
  c0_wf_of_reify h

meta section
open Lean Elab Command

/-- Register an on-disk C0 header file under `hdrName` in `c0HeaderExt`. -/
scoped elab "numopt_c0_header_file! " hdrName:str path:str : command => do
  let content ← IO.FS.readFile path.getString
  modifyEnv fun env => c0HeaderExt.addEntry env (hdrName.getString, content)

/-- Elaborate an on-disk C0 translation unit into `@[expose] public` functions, `fns`,
`<fn>_wf`, and `fns_wf` (`pruneInline := true`, `postlude := true`). -/
scoped elab "numopt_c0_file! " pfx:ident path:str : command => do
  let content ← IO.FS.readFile path.getString
  elabProjectC0 pfx.getId content (postlude := true) (tag := "numopt_src_postlude!")
    (wfOfReifyName := ``numopt_wf_of_reify) (pruneInline := true)

end

end

end LeanQbe.T.Examples.NumOpt.Src
