/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
import LeanQbe.T.Frontend.C0.ProjectElab
public meta import LeanQbe.T.Frontend.C0.ProjectElab

/-! Thin CEC Front-Door shim over `LeanQbe.T.Frontend.C0.ProjectElab` (zero non-meta `public`
`ProjectElab` import). -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.FrontDoor.Src
open LeanQbe.T LeanQbe.T.Frontend.C0

public section
theorem fd_wf_of_denote {as rs : List Ty} {f : Func as rs} (tf : TFlat rs)
    (h : f = fun V L xs => denote V L tf (pushTup xs []) []) : Func.Wf f :=
  c0_wf_of_denote tf h

theorem fd_wf_of_reify {as rs : List Ty} {f : Func as rs}
    (h : f = fun V L xs => denote V L (toTFlat (f K KL (Tup.levels as 0)) as.length 0)
      (pushTup xs []) []) : Func.Wf f :=
  c0_wf_of_reify h

theorem fd_fns_wf_nil : ∀ f ∈ ([] : List Fn), f.Wf := c0_fns_wf_nil

theorem fd_fns_wf_singleton {fn : Fn} (hfn : Func.Wf fn.body) : ∀ f ∈ [fn], f.Wf :=
  c0_fns_wf_singleton hfn

theorem fd_fns_wf_append {xs ys zs : List Fn} (heq : xs ++ ys = zs)
    (hx : ∀ f ∈ xs, f.Wf) (hy : ∀ f ∈ ys, f.Wf) : ∀ f ∈ zs, f.Wf :=
  c0_fns_wf_append heq hx hy

meta section
open Lean Elab Command
private def fdWfThms : ProjectWfThms := {
  wfOfDenote := ``fd_wf_of_denote
  fnsWfNil   := ``fd_fns_wf_nil
  fnsWfSing  := ``fd_fns_wf_singleton
  fnsWfApp   := ``fd_fns_wf_append
}
def elabFdC0 (pfx : Name) (src : String) (emitPostlude : Bool := true) : CommandElabM Unit :=
  elabProjectC0 pfx src emitPostlude "fd_src_postlude!" ``fd_wf_of_reify (thms := fdWfThms)
scoped elab "fd_c0! " pfx:ident src:str : command => elabFdC0 pfx.getId src.getString true
scoped elab "fd_c0! " "(" &"postlude" " := " &"false" ")" pfx:ident src:str : command =>
  elabFdC0 pfx.getId src.getString false
scoped elab "fd_kernel_rfl" : tactic => elabKernelRfl "fd_kernel_rfl"
end

scoped macro "fd_wf_reify" : tactic =>
  `(tactic| (refine fd_wf_of_reify ?_; fd_kernel_rfl))
end

end LeanQbe.T.Examples.Cec.FrontDoor.Src
