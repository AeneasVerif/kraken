/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
import LeanQbe.T.Frontend.C0.ProjectElab
public meta import LeanQbe.T.Frontend.C0.ProjectElab

/-! Thin Kissat shim over `LeanQbe.T.Frontend.C0.ProjectElab` (zero non-meta `public` `ProjectElab`
import). -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T LeanQbe.T.Frontend.C0

public section
theorem kissat_wf_of_denote {as rs : List Ty} {f : Func as rs} (tf : TFlat rs)
    (h : f = fun V L xs => denote V L tf (pushTup xs []) []) : Func.Wf f :=
  c0_wf_of_denote tf h

theorem kissat_wf_of_reify {as rs : List Ty} {f : Func as rs}
    (h : f = fun V L xs => denote V L (toTFlat (f K KL (Tup.levels as 0)) as.length 0)
      (pushTup xs []) []) : Func.Wf f :=
  c0_wf_of_reify h

theorem fns_wf_nil : ∀ f ∈ ([] : List Fn), f.Wf := c0_fns_wf_nil

theorem fns_wf_singleton {fn : Fn} (hfn : Func.Wf fn.body) : ∀ f ∈ [fn], f.Wf :=
  c0_fns_wf_singleton hfn

theorem fns_wf_append {xs ys zs : List Fn} (heq : xs ++ ys = zs)
    (hx : ∀ f ∈ xs, f.Wf) (hy : ∀ f ∈ ys, f.Wf) : ∀ f ∈ zs, f.Wf :=
  c0_fns_wf_append heq hx hy

theorem fns_wf_cons {fn : Fn} {rest : List Fn}
    (hfn : Func.Wf fn.body) (hrest : ∀ f ∈ rest, f.Wf) : ∀ f ∈ fn :: rest, f.Wf :=
  c0_fns_wf_cons hfn hrest

meta section
open Lean Elab Command
scoped elab "kissat_kernel_rfl" : tactic => elabKernelRfl "kissat_kernel_rfl"

private def kissatWfThms : ProjectWfThms := {
  wfOfDenote := ``kissat_wf_of_denote
  fnsWfNil   := ``fns_wf_nil
  fnsWfSing  := ``fns_wf_singleton
  fnsWfApp   := ``fns_wf_append
}

def elabKissatSrcPostlude (pfx : Name) : CommandElabM Unit :=
  elabProjectSrcPostlude pfx "kissat_src_postlude!" ``kissat_wf_of_reify kissatWfThms

def elabKissatC0 (pfx : Name) (src : String) (emitPostlude : Bool := true) :
    CommandElabM Unit :=
  elabProjectC0 pfx src emitPostlude "kissat_src_postlude!" ``kissat_wf_of_reify
    (thms := kissatWfThms)

scoped elab "kissat_c0! " pfx:ident src:str : command =>
  elabKissatC0 pfx.getId src.getString true
scoped elab "kissat_c0! " "(" &"postlude" " := " &"true" ")" pfx:ident src:str : command =>
  elabKissatC0 pfx.getId src.getString true
scoped elab "kissat_c0! " "(" &"postlude" " := " &"false" ")" pfx:ident src:str : command =>
  elabKissatC0 pfx.getId src.getString false
scoped elab "kissat_src_postlude! " pfx:ident : command =>
  elabKissatSrcPostlude pfx.getId
end

scoped macro "kissat_wf_reify" : tactic =>
  `(tactic| (refine kissat_wf_of_reify ?_; kissat_kernel_rfl))
end

end LeanQbe.T.Examples.Kissat.Src
