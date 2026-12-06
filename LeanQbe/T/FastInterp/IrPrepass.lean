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
before `FastInterp.compile` / `FastInterp.compileFlat`:

* `Module.mapFns`: generic per-function `Module` transformer preserving `externs` and `exits`.
* `stripPrefetchFlat`: strips non-faulting `.prefetch` hints (`[i64] → []`) directly in `TFlat`,
  exposing dead address calculations to subsequent `dcePFlat`.
* `FiPassKind`, `FiPassKind.apply`, `runFiPasses`: declarative, composable `TFlat → TFlat` pass
  pipeline (verified via `TFlatPass` in `IrPrepassLemmas`).
* `fiOptFlat` / `fiPrepassFlat`: deduplicated `TFlat` cleanup and pre-pass pipelines.
* `fiPrepassFnTFlat` / `fiPrepassNoInlTFlat` / `fiPrepassTFlat`: `TFlatFn` entry points that stay
  in `TFlat` (`0` `denoteFunc`/`reifyFunc` round-trips when paired with `compileFlat`).
* `fiPrepassFn` / `fiPrepassNoInl` / `fiPrepass`: `Module`-level entry points and `findFnOr`.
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

mutual
/-- Strip non-faulting `.prefetch` hints (`[i64] → []`) directly in `TFlat`.
Because `.prefetch` produces `0` results (`[]`), removing it shifts `0` variable or label
de Bruijn indices and lets subsequent `dcePFlat` eliminate dead address computations. -/
@[expose] public def stripPrefetchFlat {rs : List Ty} : TFlat rs → TFlat rs
  | .let_ (ts := ts) op k =>
    match ts, op with
    | [], ⟨.prefetch _, _⟩ => stripPrefetchFlat k
    | _, op' => .let_ op' (stripPrefetchFlat k)
  | .load t a k => .load t a (stripPrefetchFlat k)
  | .store v a k => .store v a (stripPrefetchFlat k)
  | .call f bs args k => .call f bs args (stripPrefetchFlat k)
  | .jnz c t e => .jnz c (stripPrefetchFlat t) (stripPrefetchFlat e)
  | .jump j args => .jump j args
  | .ret vs => .ret vs
  | .exit f args => .exit f args
  | .hlt => .hlt
  | .group bodies k => .group (stripPrefetchBFlat bodies) (stripPrefetchFlat k)

/-- Strip non-faulting `.prefetch` hints across all blocks in a `TBlocks`. -/
@[expose] public def stripPrefetchBFlat {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → TBlocks rs sig
  | _, .nil => .nil
  | _, .cons b bs => .cons (stripPrefetchFlat b) (stripPrefetchBFlat bs)
end

/-- Primitive `TFlat → TFlat` pass identifiers composed by `IrPrepass`. -/
public inductive FiPassKind
  | stripPrefetch
  | fold
  | copy
  | gvn
  | dceP
  | simplifyGroupPlan
  | divConst
  | licm
  | loopRotate
  | condThread
  | tailDup
  deriving DecidableEq, Repr

/-- Execute a single `FiPassKind` pass on a `TFlat` body under parameter types `as`. -/
@[expose] public def FiPassKind.apply (as : List Ty) {rs : List Ty} :
    FiPassKind → TFlat rs → TFlat rs
  | .stripPrefetch, tf => stripPrefetchFlat tf
  | .fold, tf => OptFlatValue.foldFlat as tf
  | .copy, tf => OptFlatValue.copyFlat as tf
  | .gvn, tf => OptFlatValue.gvnFlat as tf
  | .dceP, tf => OptFlatCfg.dcePFlat as tf
  | .simplifyGroupPlan, tf => OptFlatSimplifyGroup.simplifyGroupPlanFlat as tf
  | .divConst, tf => OptFlatMem.divConstFlat as tf
  | .licm, tf => OptFlatLoop.licmFlat as tf
  | .loopRotate, tf => OptFlatLoop.loopRotateFlat as tf LoopRotate.defaultRotConfig
  | .condThread, tf => OptFlatBranch.condThreadPassFlat as tf
  | .tailDup, tf => OptFlatBranch.tailDupFlat as tf {}

/-- Sequentially apply a `List FiPassKind` pipeline over `tf`. -/
@[expose] public def runFiPasses (passes : List FiPassKind) (as : List Ty) {rs : List Ty}
    (tf : TFlat rs) : TFlat rs :=
  passes.foldl (fun acc p => p.apply as acc) tf

/-- Deduplicated scalar cleanup pass list (`stripPrefetch → fold → copy → gvn → dceP`). -/
@[expose] public def fiOptPasses : List FiPassKind :=
  [.stripPrefetch, .fold, .copy, .gvn, .dceP]

/-- Deduplicated FastInterp IR pre-pass list: strips `.prefetch` + dead address calculations
first, runs pre-loop `fold → copy → dceP`, CFG/loop passes (`simplifyGroupPlan → divConst →
licm → loopRotate → condThread → tailDup → simplifyGroupPlan`), and single final
`gvn → fold → dceP` (`2x fold`, `1x copy`, `1x gvn`, `2x dceP`). -/
@[expose] public def fiPrepassPasses : List FiPassKind :=
  [ .stripPrefetch, .fold, .copy, .dceP
  , .simplifyGroupPlan, .divConst, .licm, .loopRotate, .condThread
  , .tailDup, .simplifyGroupPlan
  , .gvn, .fold, .dceP
  ]

/-- Direct `TFlat` scalar cleanup pipeline (`runFiPasses fiOptPasses`). -/
@[expose] public def fiOptFlat (as : List Ty) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  runFiPasses fiOptPasses as tf

/-- Direct `TFlat` FastInterp IR pre-pass (`runFiPasses fiPrepassPasses`). -/
@[expose] public def fiPrepassFlat (as : List Ty) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  runFiPasses fiPrepassPasses as tf

public theorem fiOptFlat_eq (as : List Ty) {rs : List Ty} (tf : TFlat rs) :
    fiOptFlat as tf = runFiPasses fiOptPasses as tf :=
  rfl

public theorem fiPrepassFlat_eq (as : List Ty) {rs : List Ty} (tf : TFlat rs) :
    fiPrepassFlat as tf = runFiPasses fiPrepassPasses as tf :=
  rfl

attribute [irreducible] fiOptFlat fiPrepassFlat

/-- Per-function `TFlat` IR pre-pass (`reifyFunc → fiPrepassFlat`), staying in `TFlatFn`
(`Type 0`) so `compileFlat` compiles directly with `0` `denoteFunc`/`reifyFunc` round-trips. -/
@[expose] public def fiPrepassFnTFlat (f : Fn) : TFlatFn :=
  ⟨f.name, f.as, f.rs, fiPrepassFlat f.as (reifyFunc f.body)⟩

/-- Apply `fiPrepassFnTFlat` to every function in `M` without inlining (`0` `denoteFunc`). -/
@[expose] public def fiPrepassNoInlTFlat (M : Module) : List TFlatFn :=
  M.fns.map fiPrepassFnTFlat

/-- Run plan-driven acyclic inlining (`M.inlinePlan plan`) followed by `fiPrepassFnTFlat`. -/
@[expose] public def fiPrepassTFlat (plan : InlPlan) (M : Module) : List TFlatFn :=
  fiPrepassNoInlTFlat (M.inlinePlan plan)

/-- Per-function FastInterp IR pre-pass (`reifyFunc → fiPrepassFlat → denoteFunc`), returning a
materialized flat-backed `Fn` preserving `name`, `as`, and `rs`. -/
@[expose] public def fiPrepassFn (f : Fn) : Fn :=
  (fiPrepassFnTFlat f).toFn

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
