/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
import LeanQbe.T.Frontend.C0.ProjectElab
public meta import LeanQbe.T.Frontend.C0.ProjectElab

/-! Thin Bitblast shim over `LeanQbe.T.Frontend.C0.ProjectElab` (zero non-meta `public`
`ProjectElab` import). -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T LeanQbe.T.Frontend.C0

public section
theorem bitblast_wf_of_denote {as rs : List Ty} {f : Func as rs} (tf : TFlat rs)
    (h : f = fun V L xs => denote V L tf (pushTup xs []) []) : Func.Wf f :=
  c0_wf_of_denote tf h

theorem bitblast_wf_of_reify {as rs : List Ty} {f : Func as rs}
    (h : f = fun V L xs => denote V L (toTFlat (f K KL (Tup.levels as 0)) as.length 0)
      (pushTup xs []) []) : Func.Wf f :=
  c0_wf_of_reify h

theorem bitblast_fns_wf_nil : ∀ f ∈ ([] : List Fn), f.Wf := c0_fns_wf_nil

theorem bitblast_fns_wf_singleton {fn : Fn} (hfn : Func.Wf fn.body) : ∀ f ∈ [fn], f.Wf :=
  c0_fns_wf_singleton hfn

theorem bitblast_fns_wf_append {xs ys zs : List Fn} (heq : xs ++ ys = zs)
    (hx : ∀ f ∈ xs, f.Wf) (hy : ∀ f ∈ ys, f.Wf) : ∀ f ∈ zs, f.Wf :=
  c0_fns_wf_append heq hx hy

meta section
open Lean Elab Command
private def bitblastWfThms : ProjectWfThms := {
  wfOfDenote := ``bitblast_wf_of_denote
  fnsWfNil   := ``bitblast_fns_wf_nil
  fnsWfSing  := ``bitblast_fns_wf_singleton
  fnsWfApp   := ``bitblast_fns_wf_append
}
def elabBitblastSrcPostlude (pfx : Name) : CommandElabM Unit :=
  elabProjectSrcPostlude pfx "bitblast_src_postlude!" ``bitblast_wf_of_reify bitblastWfThms
def elabBitblastC0 (pfx : Name) (src : String) (emitPostlude : Bool := true) :
    CommandElabM Unit :=
  elabProjectC0 pfx src emitPostlude "bitblast_src_postlude!" ``bitblast_wf_of_reify
    (thms := bitblastWfThms)
scoped elab "bitblast_c0! " pfx:ident src:str : command =>
  elabBitblastC0 pfx.getId src.getString true
scoped elab "bitblast_c0! " "(" &"postlude" " := " &"false" ")" pfx:ident src:str : command =>
  elabBitblastC0 pfx.getId src.getString false
scoped elab "bitblast_src_postlude! " pfx:ident : command =>
  elabBitblastSrcPostlude pfx.getId
scoped elab "bitblast_kernel_rfl" : tactic => elabKernelRfl "bitblast_kernel_rfl"
end

scoped macro "bitblast_wf_reify" : tactic =>
  `(tactic| (refine bitblast_wf_of_reify ?_; bitblast_kernel_rfl))
end

end LeanQbe.T.Examples.Bitblast.Src
