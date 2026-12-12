/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
import LeanQbe.T.Frontend.C0.ProjectElab
public meta import LeanQbe.T.Frontend.C0.ProjectElab

/-! Thin `C0Alloc` shim over `LeanQbe.T.Frontend.C0.ProjectElab` (zero non-meta `public`
`ProjectElab` import). -/

set_option autoImplicit false

namespace LeanQbe.T.Std.Alloc.Src

open LeanQbe.T LeanQbe.T.Frontend.C0

public section

theorem c0_alloc_wf_of_denote {as rs : List Ty} {f : Func as rs} (tf : TFlat rs)
    (h : f = fun V L xs => denote V L tf (pushTup xs []) []) : Func.Wf f :=
  c0_wf_of_denote tf h

theorem c0_alloc_wf_of_reify {as rs : List Ty} {f : Func as rs}
    (h : f = fun V L xs => denote V L (toTFlat (f K KL (Tup.levels as 0)) as.length 0)
      (pushTup xs []) []) : Func.Wf f :=
  c0_wf_of_reify h

theorem c0_alloc_fns_wf_nil : ∀ f ∈ ([] : List Fn), f.Wf := c0_fns_wf_nil

theorem c0_alloc_fns_wf_singleton {fn : Fn} (hfn : Func.Wf fn.body) : ∀ f ∈ [fn], f.Wf :=
  c0_fns_wf_singleton hfn

theorem c0_alloc_fns_wf_append {xs ys zs : List Fn} (heq : xs ++ ys = zs)
    (hx : ∀ f ∈ xs, f.Wf) (hy : ∀ f ∈ ys, f.Wf) : ∀ f ∈ zs, f.Wf :=
  c0_fns_wf_append heq hx hy

meta section
open Lean Elab Command

private def c0AllocWfThms : ProjectWfThms := {
  wfOfDenote := ``c0_alloc_wf_of_denote
  fnsWfNil   := ``c0_alloc_fns_wf_nil
  fnsWfSing  := ``c0_alloc_fns_wf_singleton
  fnsWfApp   := ``c0_alloc_fns_wf_append
}

def elabC0AllocC0 (pfx : Name) (src : String) : CommandElabM Unit :=
  elabProjectC0 pfx src true "c0_alloc_src_postlude!" ``c0_alloc_wf_of_reify
    (thms := c0AllocWfThms)

scoped elab "c0_alloc_c0! " pfx:ident src:str : command =>
  elabC0AllocC0 pfx.getId src.getString

scoped elab "c0_alloc_kernel_rfl" : tactic =>
  elabKernelRfl "c0_alloc_kernel_rfl"

end

scoped macro "c0_alloc_wf_reify" : tactic =>
  `(tactic| (refine c0_alloc_wf_of_reify ?_; c0_alloc_kernel_rfl))

end

end LeanQbe.T.Std.Alloc.Src
