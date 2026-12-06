/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.InlinePlan
public import LeanQbe.T.OptFlatValue
public import LeanQbe.T.OptFlatMem
public import LeanQbe.T.OptFlatCfg
public import LeanQbe.T.OptFlatBranch
public import LeanQbe.T.OptFlatLoop
public import LeanQbe.T.OptFlatSimplifyGroup

/-!
# Verified Native IR Pre-Pass for FastInterp (`LeanQbe.T.FastInterp.IrPrepass`)

Pure-definition (M1-clean, `0` proof imports) native typed-IR optimization pipeline executed
before `FastInterp.compile`, implementing `PR-A` (`inlplan_fopt_td`) + `divConstFlat`:

* `Module.mapFns`: generic per-function `Module` transformer preserving `externs` and `exits`.
* `fiOptFlat`: direct `TFlat` scalar quartet matching `Func.opt`
  (`fold → copy → gvn → copy → fold → dceP`).
* `fiPrepassFlat`: direct `TFlat` pre-pass
  (`fiOptFlat → divConstFlat → tailDupFlat → foldFlat → dcePFlat`).
* `fiPrepassFn`: reify once, run `fiPrepassFlat`, and wrap back via `denoteFunc` so `compile`
  never re-evaluates nested PHOAS closures.
* `fiPrepassNoInl` / `fiPrepass`: whole-module pre-pass without / with `Module.inlinePlan plan`.
* `findFnOr`: computable entry-function lookup by symbol name for `Verified6.ofPrepass`.
-/

set_option autoImplicit false

namespace LeanQbe.T

/-- Map a function transformation `g` over every function in `M`, preserving `externs` and
`exits`. -/
@[expose] public def Module.mapFns (g : Fn → Fn) (M : Module) : Module :=
  { M with fns := M.fns.map g }

end LeanQbe.T

namespace LeanQbe.T.FastInterp

open LeanQbe.T

/-- Direct `TFlat` scalar optimization quartet matching `Func.opt`
(`fold → copy → gvn → copy → fold → dceP`). -/
@[expose] public def fiOptFlat (as : List Ty) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  OptFlatCfg.dcePFlat as
    (OptFlatValue.foldFlat as
      (OptFlatValue.copyFlat as
        (OptFlatValue.gvnFlat as
          (OptFlatValue.copyFlat as
            (OptFlatValue.foldFlat as tf)))))

/-- Direct `TFlat` FastInterp IR pre-pass (`fiOptFlat → simplifyGroupPlanFlat → divConstFlat →
licmFlat → loopRotateFlat → condThreadPassFlat → foldFlat → tailDupFlat → simplifyGroupPlanFlat →
gvnFlat → foldFlat → dcePFlat`). -/
@[expose] public def fiPrepassFlat (as : List Ty) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  OptFlatCfg.dcePFlat as
    (OptFlatValue.foldFlat as
      (OptFlatValue.gvnFlat as
        (OptFlatSimplifyGroup.simplifyGroupPlanFlat as
          (OptFlatBranch.tailDupFlat as
            (OptFlatValue.foldFlat as
              (OptFlatBranch.condThreadPassFlat as
                (OptFlatLoop.loopRotateFlat as
                  (OptFlatLoop.licmFlat as
                    (OptFlatMem.divConstFlat as
                      (OptFlatSimplifyGroup.simplifyGroupPlanFlat as
                        (fiOptFlat as tf))))))) {}))))

public theorem fiOptFlat_eq (as : List Ty) {rs : List Ty} (tf : TFlat rs) :
    fiOptFlat as tf =
      OptFlatCfg.dcePFlat as
        (OptFlatValue.foldFlat as
          (OptFlatValue.copyFlat as
            (OptFlatValue.gvnFlat as
              (OptFlatValue.copyFlat as
                (OptFlatValue.foldFlat as tf))))) :=
  rfl

public theorem fiPrepassFlat_eq (as : List Ty) {rs : List Ty} (tf : TFlat rs) :
    fiPrepassFlat as tf =
      OptFlatCfg.dcePFlat as
        (OptFlatValue.foldFlat as
          (OptFlatValue.gvnFlat as
            (OptFlatSimplifyGroup.simplifyGroupPlanFlat as
              (OptFlatBranch.tailDupFlat as
                (OptFlatValue.foldFlat as
                  (OptFlatBranch.condThreadPassFlat as
                    (OptFlatLoop.loopRotateFlat as
                      (OptFlatLoop.licmFlat as
                        (OptFlatMem.divConstFlat as
                          (OptFlatSimplifyGroup.simplifyGroupPlanFlat as
                            (fiOptFlat as tf))))))) {})))) :=
  rfl

attribute [irreducible] fiOptFlat fiPrepassFlat

/-- Per-function FastInterp IR pre-pass (`reifyFunc → fiPrepassFlat → denoteFunc`), returning a
materialized flat-backed `Fn` preserving `name`, `as`, and `rs`. -/
@[expose] public def fiPrepassFn (f : Fn) : Fn :=
  let tf := fiPrepassFlat f.as (reifyFunc f.body)
  ⟨f.name, f.as, f.rs, denoteFunc (as := f.as) tf⟩

/-- Computably locate the transformed function matching `fallback.name` in `fns`, falling back
to `fallback` when absent. -/
@[expose] public def findFnOr (fns : List Fn) (fallback : Fn) : Fn :=
  match fns.find? (fun f => f.name == fallback.name) with
  | some f => f
  | none => fallback

/-- Apply `fiPrepassFn` to every function in `M` without inlining. -/
@[expose] public def fiPrepassNoInl (M : Module) : Module :=
  Module.mapFns fiPrepassFn M

/-- Run plan-driven acyclic inlining (`M.inlinePlan plan`) followed by `fiPrepassFn`. -/
@[expose] public def fiPrepass (plan : InlPlan) (M : Module) : Module :=
  Module.mapFns fiPrepassFn (M.inlinePlan plan)

end LeanQbe.T.FastInterp
