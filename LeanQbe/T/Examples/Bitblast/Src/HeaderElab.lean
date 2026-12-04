/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.ProjectElab
public meta import LeanQbe.T.Frontend.C0.ProjectElab

/-! Thin Bitblast shim over `LeanQbe.T.Frontend.C0.ProjectElab`. -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T LeanQbe.T.Frontend.C0

public section
theorem bitblast_wf_of_reify {as rs : List Ty} {f : Func as rs}
    (h : f = fun V L xs => denote V L (toTFlat (f K KL (Tup.levels as 0)) as.length 0)
      (pushTup xs []) []) : Func.Wf f :=
  c0_wf_of_reify h

meta section
open Lean Elab Command
def elabBitblastC0 (pfx : Name) (src : String) : CommandElabM Unit :=
  elabProjectC0 pfx src false
scoped elab "bitblast_c0! " pfx:ident src:str : command => elabBitblastC0 pfx.getId src.getString
scoped elab "bitblast_kernel_rfl" : tactic => elabKernelRfl "bitblast_kernel_rfl"
end

scoped macro "bitblast_wf_reify" : tactic =>
  `(tactic| (refine bitblast_wf_of_reify ?_; bitblast_kernel_rfl))
end

end LeanQbe.T.Examples.Bitblast.Src
