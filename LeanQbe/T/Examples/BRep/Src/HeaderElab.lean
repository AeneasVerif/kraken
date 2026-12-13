/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.ProjectElab
public meta import LeanQbe.T.Frontend.C0.ProjectElab

/-!
# B-Rep C0 Elaboration Shim (`BRep/Src/HeaderElab.lean`)

Thin data-pure wrapper over `LeanQbe.T.Frontend.C0.ProjectElab` for `LeanQbe.T.Examples.BRep.Src`.
Keeps `Src/*.lean` free of `FlatLemmas` and `public meta import` leaks (`[M3]`/`[D1]`-clean).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src

open LeanQbe.T LeanQbe.T.Frontend.C0

public section

theorem brep_wf_of_reify {as rs : List Ty} {f : Func as rs}
    (h : f = fun V L xs => denote V L (toTFlat (f K KL (Tup.levels as 0)) as.length 0)
      (pushTup xs []) []) : Func.Wf f :=
  c0_wf_of_reify h

meta section
open Lean Elab Command

def elabBrepC0 (pfx : Name) (src : String) : CommandElabM Unit :=
  elabProjectC0 pfx src true

scoped elab "brep_c0! " pfx:ident src:str : command =>
  elabBrepC0 pfx.getId src.getString

scoped elab "brep_kernel_rfl" : tactic =>
  elabKernelRfl "brep_kernel_rfl"

end

scoped macro "brep_wf_reify" : tactic =>
  `(tactic| (refine brep_wf_of_reify ?_; brep_kernel_rfl))

end

end LeanQbe.T.Examples.BRep.Src
