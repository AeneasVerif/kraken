/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.ProjectElab
public meta import LeanQbe.T.Frontend.C0.ProjectElab

/-! Thin `Sundance.Check` shim over `LeanQbe.T.Frontend.C0.ProjectElab`. -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Check

open LeanQbe.T LeanQbe.T.Frontend.C0

public section

theorem sundance_wf_of_reify {as rs : List Ty} {f : Func as rs}
    (h : f = fun V L xs => denote V L (toTFlat (f K KL (Tup.levels as 0)) as.length 0)
      (pushTup xs []) []) : Func.Wf f :=
  c0_wf_of_reify h

meta section
open Lean Elab Command

def elabSundanceSrcPostlude (pfx : Name) : CommandElabM Unit :=
  elabProjectSrcPostlude pfx "sundance_src_postlude!" ``sundance_wf_of_reify

def elabSundanceC0 (pfx : Name) (src : String) (emitPostlude : Bool := true) :
    CommandElabM Unit :=
  elabProjectC0 pfx src emitPostlude "sundance_src_postlude!" ``sundance_wf_of_reify

scoped elab "sundance_c0! " pfx:ident src:str : command =>
  elabSundanceC0 pfx.getId src.getString true

scoped elab "sundance_c0! " "(" &"postlude" " := " &"false" ")" pfx:ident src:str : command =>
  elabSundanceC0 pfx.getId src.getString false

scoped elab "sundance_src_postlude! " pfx:ident : command =>
  elabSundanceSrcPostlude pfx.getId

scoped elab "sundance_kernel_rfl" : tactic =>
  elabKernelRfl "sundance_kernel_rfl"

end

scoped macro "sundance_wf_reify" : tactic =>
  `(tactic| (refine sundance_wf_of_reify ?_; sundance_kernel_rfl))

end

end LeanQbe.T.Examples.Sundance.Check
