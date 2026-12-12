/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.ProjectElab
public meta import LeanQbe.T.Frontend.C0.ProjectElab

/-!
# FLINT C0 Elaboration Shim (`Flint/Src/HeaderElab.lean`)

Thin data-pure wrapper over `LeanQbe.T.Frontend.C0.ProjectElab` for `LeanQbe.T.Examples.Flint.Src`.
Keeps `Src/*.lean` free of `FlatLemmas` and `public meta import` leaks (`[M3]`/`[D1]`-clean).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Src

open LeanQbe.T LeanQbe.T.Frontend.C0

public section

theorem flint_wf_of_reify {as rs : List Ty} {f : Func as rs}
    (h : f = fun V L xs => denote V L (toTFlat (f K KL (Tup.levels as 0)) as.length 0)
      (pushTup xs []) []) : Func.Wf f :=
  c0_wf_of_reify h

meta section
open Lean Elab Command

def elabFlintC0 (pfx : Name) (src : String) : CommandElabM Unit :=
  elabProjectC0 pfx src true

scoped elab "flint_c0! " pfx:ident src:str : command =>
  elabFlintC0 pfx.getId src.getString

scoped elab "flint_kernel_rfl" : tactic =>
  elabKernelRfl "flint_kernel_rfl"

end

scoped macro "flint_wf_reify" : tactic =>
  `(tactic| (refine flint_wf_of_reify ?_; flint_kernel_rfl))

end

end LeanQbe.T.Examples.Flint.Src
