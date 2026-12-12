/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.InlinePlan
public import LeanQbe.T.OptFlatValue
public import LeanQbe.T.OptFlatMem
public import LeanQbe.T.OptFlatLoadGather
public import LeanQbe.T.OptFlatCfg
public import LeanQbe.T.OptFlatBranch
public import LeanQbe.T.OptFlatLoop
public import LeanQbe.T.OptFlatPathCond
public import LeanQbe.T.OptFlatSimplifyGroup

/-!
# Verified Native IR Pre-Pass for FastInterp (`LeanQbe.T.FastInterp.IrPrepass`)

Pure-definition (M1-clean, `0` proof imports) native typed-IR optimization pipeline executed
before `FastInterp.compile` / `FastInterp.compileFlat`:

* `Module.mapFns`: generic per-function `Module` transformer preserving `externs` and `exits`.
* `stripPrefetchFlat`: strips non-faulting `.prefetch` hints (`[i64] → []`) directly in `TFlat`,
  exposing dead address calculations to subsequent `dcePFlat`.
* `fiLoopRotateFlat` / `fiCondThreadFlat`: FastInterp-guarded `loopRotateFlat` (`fiGrpDepth ≤ 14`)
  and `condThreadWithPlanFlat` (`fiDecideBlockAct` jump guard preventing exponential cascades).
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
  | .roAddr sym k => .roAddr sym (stripPrefetchFlat k)
  | .fnAddr sym k => .fnAddr sym (stripPrefetchFlat k)
  | .load t a k => .load t a (stripPrefetchFlat k)
  | .store v a k => .store v a (stripPrefetchFlat k)
  | .call f bs (hint := h) args k => .call f bs (hint := h) args (stripPrefetchFlat k)
  | .callTable tbl bs idx args k => .callTable tbl bs idx args (stripPrefetchFlat k)
  | .callInd fn bs args k => .callInd fn bs args (stripPrefetchFlat k)
  | .stackalloc sz al ts b k => .stackalloc sz al ts (stripPrefetchFlat b) (stripPrefetchFlat k)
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

mutual
/-- Maximum `.group` nesting depth of `TFlat` expression `tf`. -/
@[expose] public def fiGrpDepth {rs : List Ty} : TFlat rs → Nat
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _
  | .callTable _ _ _ _ k | .callInd _ _ _ k => fiGrpDepth k
  | .stackalloc _ _ _ b k => max (fiGrpDepth b) (fiGrpDepth k)
  | .jnz _ t e => max (fiGrpDepth t) (fiGrpDepth e)
  | .group bs k => max (1 + fiGrpDepthB bs) (fiGrpDepth k)
  | _ => 0

/-- Block-list companion of `fiGrpDepth`. -/
@[expose] public def fiGrpDepthB {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Nat
  | _, .nil => 0
  | _, .cons b bs => max (fiGrpDepth b) (fiGrpDepthB bs)
end

/-- Maximum `.group` nesting depth eligible for `OptFlatLoop.loopRotateFlat` without triggering
quadratic/exponential `LoopRotate.analyzeTFlat` join-candidate re-analysis. -/
@[expose] public def fiLoopRotateMaxDepth : Nat := 14

/-- Gated `OptFlatLoop.loopRotateFlat` preserving rotation for loops with `fiGrpDepth ≤ 14`. -/
@[expose] public def fiLoopRotateFlat (as : List Ty) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  if fiGrpDepth tf ≤ fiLoopRotateMaxDepth then OptFlatLoop.loopRotateFlat as tf else tf

/-- PHOAS mirror of `fiLoopRotateFlat` used by `TFlatPass.ofPhoas`. -/
@[expose] public def fiLoopRotatePhoas {as rs : List Ty} (f : Func as rs) : Func as rs :=
  let tf := reifyFunc f
  if fiGrpDepth tf ≤ fiLoopRotateMaxDepth then Func.loopRotate (denoteFunc tf) else denoteFunc tf

mutual
/-- True iff `tf` contains any `.jump` instruction (used to block deletion cascades across
non-emittable labels in `fiDecideBlockAct`). -/
@[expose] public def fiHasAnyJump {rs : List Ty} : TFlat rs → Bool
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _
  | .callTable _ _ _ _ k | .callInd _ _ _ k => fiHasAnyJump k
  | .stackalloc _ _ _ b k => fiHasAnyJump b || fiHasAnyJump k
  | .jnz _ t e => fiHasAnyJump t || fiHasAnyJump e
  | .jump _ _ => true
  | .ret _ | .exit _ _ | .hlt => false
  | .group bs k => fiHasAnyJumpB bs || fiHasAnyJump k

/-- Block-list companion of `fiHasAnyJump`. -/
@[expose] public def fiHasAnyJumpB {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Bool
  | _, .nil => false
  | _, .cons b bs => fiHasAnyJump b || fiHasAnyJumpB bs
end

/-- FastInterp `CondThreadOpt` block action selector preventing exponential `inline?` cascades
across deleted `.keep false true` and un-emittable split targets. -/
@[expose] public def fiDecideBlockAct {rs : List Ty} (selfIdx : Nat) (ts : List Ty)
    (b : TFlat rs) (st : CondThreadOpt.BlkStat)
    (splitOnly : Bool := false) : CondThreadOpt.BlockAct :=
  if st.total == 0 then .keep false false
  else
    let selfRec := CondThreadOpt.tflatJumpsTo selfIdx b
    let isPureRet := match b with | .ret _ => true | _ => false
    if !selfRec && !fiHasAnyJump b &&
        (((!isPureRet || st.total ≤ 1) && (CondThreadOpt.tflatSmallNoGroup? 1 b).isSome) ||
         (!splitOnly && st.total ≤ 1 && (CondThreadOpt.tflatSmallNoGroup? 3 b).isSome)) then
      .keep false true
    else
      match CondThreadOpt.findSplitCandidate? 16 ts st b 0 false with
      | some (p, t, e, wrapped) =>
        let (tJ, fJ) := (st.immBools.drop p).headD (0, 0)
        let dynJ := st.total - tJ - fJ
        let inlT := !wrapped && (CondThreadOpt.tflatSmallNoGroup? 8 t).isSome &&
          !CondThreadOpt.tflatJumpsTo selfIdx t
        let inlF := !wrapped && (CondThreadOpt.tflatSmallNoGroup? 8 e).isSome &&
          !CondThreadOpt.tflatJumpsTo selfIdx e
        let keepT := (tJ > 0 && (!inlT || fiHasAnyJump t)) || dynJ > 0
        let keepF := (fJ > 0 && (!inlF || fiHasAnyJump e)) || dynJ > 0
        let keepDisp := dynJ ≥ 2
        .splitBool p keepT keepF keepDisp inlT inlF
      | none =>
        let hasGroupHead := match b with | .group _ _ => true | _ => false
        .keep true (st.total > 0 && !hasGroupHead && !splitOnly && !(isPureRet && st.total ≥ 2))

/-- Group block-action planner using `fiDecideBlockAct`. -/
@[expose] public def fiDecideGroupActs {rs : List Ty} (len : Nat) :
    Nat → {sig : List (List Ty)} → TBlocks rs sig → List CondThreadOpt.BlkStat → Bool →
    List CondThreadOpt.BlockAct × List (Option (CondThreadOpt.BlockOracleInfo rs))
  | _, _, .nil, _, _ => ([], [])
  | idx, ts :: _, .cons b bs, stats, splitOnly =>
    let st := stats.headD {}
    let selfIdx := len - 1 - idx
    let act := fiDecideBlockAct selfIdx ts b st splitOnly
    let info : Option (CondThreadOpt.BlockOracleInfo rs) :=
      match act with
      | .keep _ false => none
      | _ => some ⟨ts, b, act, selfIdx⟩
    let (acts, infos) := fiDecideGroupActs len (idx + 1) bs stats.tail splitOnly
    (act :: acts, info :: infos)

mutual
/-- Single-pass `CTPlan` builder using `fiDecideGroupActs`. -/
@[expose] public def fiBuildCTPlan {rs : List Ty}
    (env : List (Option (CondThreadOpt.BlockOracleInfo rs))) :
    TFlat rs → CondThreadOpt.StatTree → (splitOnly : Bool := false) → CondThreadOpt.CTPlan
  | .let_ _ k, .node1 sk, s | .load _ _ k, .node1 sk, s | .store _ _ k, .node1 sk, s
  | .call _ _ _ k _, .node1 sk, s => .node1 (fiBuildCTPlan env k sk s)
  | .jnz _ t e, .node2 st se, s =>
    .node2 (fiBuildCTPlan env t st s) (fiBuildCTPlan env e se s)
  | .jump (ts := ts) j args, .leaf, _ =>
    match (env.drop j).headD none with
    | some info =>
      if h : info.ts = ts then
        let args' : Tup (Arg K) info.ts := h ▸ args
        match info.act with
        | .keep _ false => .jump false
        | .keep _ true => .jump (CondThreadOpt.simCanThread info.selfIdx info.ts info.body args')
        | .splitBool p _ _ _ inlT inlF =>
          match CondThreadOpt.splitMember? p info.ts with
          | some m =>
            match CondThreadOpt.getTupMem m args' with
            | .imm true => .jump inlT
            | .imm false => .jump inlF
            | .var _ => .jump false
          | none => .jump false
      else .jump false
    | none => .jump false
  | .group (sig := sig) bs k, .group blkStats sbs sk, splitOnly =>
    let (acts, newInfos) := fiDecideGroupActs sig.length 0 bs blkStats splitOnly
    let env' := newInfos.reverse ++ env
    .group acts (fiBuildCTPlanB env' bs sbs splitOnly) (fiBuildCTPlan env' k sk splitOnly)
  | _, _, _ => .leaf

/-- Block-list companion of `fiBuildCTPlan`. -/
@[expose] public def fiBuildCTPlanB {rs : List Ty}
    (env : List (Option (CondThreadOpt.BlockOracleInfo rs))) :
    {sig : List (List Ty)} → TBlocks rs sig → CondThreadOpt.StatTreeB →
    (splitOnly : Bool := false) → CondThreadOpt.CTPlanB
  | _, .nil, .nil, _ => .nil
  | _, .cons b bs, .cons sb sbs, splitOnly =>
    .cons (fiBuildCTPlan env b sb splitOnly) (fiBuildCTPlanB env bs sbs splitOnly)
  | _, _, _, _ => .nil
end

/-- Single native `TFlat` iteration of `fiCondThreadFlat` using `condThreadWithPlanFlat`. -/
@[expose] public def fiCondThreadOnceFlat (as : List Ty) (splitOnly : Bool := false)
    {rs : List Ty} (tf : TFlat rs) : TFlat rs × Bool :=
  let (st, _) := CondThreadOpt.collectStats 0 tf
  let plan := fiBuildCTPlan [] tf st splitOnly
  if plan.hasChanges then (OptFlatBranch.condThreadWithPlanFlat as plan tf, true)
  else (tf, false)

/-- Bounded two-iteration native `TFlat` branch-threading pass via
`OptFlatBranch.condThreadWithPlanFlat`. -/
@[expose] public def fiCondThreadFlat (as : List Ty) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  let (tf1, ch1) := fiCondThreadOnceFlat as false tf
  if ch1 then (fiCondThreadOnceFlat as true tf1).1 else tf1

/-- PHOAS mirror of `fiCondThreadOnceFlat` used by `TFlatPass.ofPhoas`. -/
@[expose] public def fiCondThreadOncePhoas (splitOnly : Bool := false)
    {as rs : List Ty} (f : Func as rs) : Func as rs × Bool :=
  let tf := reifyFunc f
  let (st, _) := CondThreadOpt.collectStats 0 tf
  let plan := fiBuildCTPlan [] tf st splitOnly
  if plan.hasChanges then (Func.condThreadWithPlan plan (denoteFunc tf), true)
  else (denoteFunc tf, false)

/-- PHOAS mirror of `fiCondThreadFlat` used by `TFlatPass.ofPhoas`. -/
@[expose] public def fiCondThreadPhoas {as rs : List Ty} (f : Func as rs) : Func as rs :=
  let (f1, ch1) := fiCondThreadOncePhoas false f
  if ch1 then (fiCondThreadOncePhoas true f1).1 else f1

/-- Primitive `TFlat → TFlat` pass identifiers composed by `IrPrepass`. -/
public inductive FiPassKind
  | stripPrefetch
  | fold
  | copy
  | gvn
  | dceP
  | simplifyGroupPlan
  | divConst
  | memLoad
  | loadGather
  | deadLoadElim
  | assumeBits
  | licm
  | loopRotate
  | pathCond
  | condThread
  | tailDup
  | ifOpt
  | ifOptBits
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
  | .memLoad, tf => OptFlatMem.memLoadFlat as tf
  | .loadGather, tf => OptFlatLoadGather.loadGatherFlat as tf
  | .deadLoadElim, tf => OptFlatCfg.deadLoadElimFlat as tf
  | .assumeBits, tf => OptFlatMem.assumeBitsFlat as tf
  | .licm, tf => OptFlatLoop.licmFlat as tf
  | .loopRotate, tf => fiLoopRotateFlat as tf
  | .pathCond, tf => OptFlatPathCond.pathCondOptFlat as tf
  | .condThread, tf => fiCondThreadFlat as tf
  | .tailDup, tf => OptFlatBranch.tailDupFlat as tf {}
  | .ifOpt, tf => OptFlatCfg.ifOptFlat false as tf
  | .ifOptBits, tf => OptFlatCfg.ifOptFlat true as tf

/-- Sequentially apply a `List FiPassKind` pipeline over `tf`. -/
@[expose] public def runFiPasses (passes : List FiPassKind) (as : List Ty) {rs : List Ty}
    (tf : TFlat rs) : TFlat rs :=
  passes.foldl (fun acc p => p.apply as acc) tf

/-- Deduplicated scalar cleanup pass list (`stripPrefetch → fold → copy → gvn → dceP`). -/
@[expose] public def fiOptPasses : List FiPassKind :=
  [.stripPrefetch, .fold, .copy, .gvn, .dceP]

/-- Deduplicated FastInterp IR pre-pass list without `ifOpt` (`loadGather + pathCond +
deadLoadElim`): strict dispatch win across all 8 suites even without branchless `CMOV`
handlers. Deliberately omits `canonFlat`, `copyWidenWith`, `addrRangeOptFlat`, and `peelFlat`,
which empirically disrupt pure-bytecode `MemKernel`/EA fusion or inflate code size. -/
@[expose] public def fiPrepassNoIfPasses : List FiPassKind :=
  [ .stripPrefetch, .fold, .copy, .dceP
  , .simplifyGroupPlan, .divConst, .licm, .memLoad, .loadGather, .deadLoadElim
  , .loopRotate, .pathCond, .condThread
  , .tailDup, .simplifyGroupPlan
  , .gvn, .fold, .deadLoadElim, .dceP
  ]

/-- Deduplicated FastInterp IR pre-pass list (`loadGather + pathCond + deadLoadElim + ifOpt`):
strips `.prefetch` + dead address calculations first, runs pre-loop `fold → copy → dceP →
ifOpt → simplifyGroupPlan → divConst → licm → memLoad → loadGather → ifOptBits →
simplifyGroupPlan → deadLoadElim → loopRotate → pathCond → condThread → tailDup →
simplifyGroupPlan`, and final `gvn → fold → deadLoadElim → dceP`. Eliminates ~10.4% of dynamic
Kissat branches into branchless `cmp + select` (paired with V6 12-insn `CMOV` handlers) and
forwards dominating path conditions & byte-gather loads; deliberately omits `assumeBits`,
`canonFlat`, `copyWidenWith`, `addrRangeOptFlat`, and `peelFlat`. -/
@[expose] public def fiPrepassPasses : List FiPassKind :=
  [ .stripPrefetch, .fold, .copy, .dceP
  , .ifOpt, .simplifyGroupPlan, .divConst, .licm, .memLoad, .loadGather
  , .ifOptBits, .simplifyGroupPlan, .deadLoadElim
  , .loopRotate, .pathCond, .condThread
  , .tailDup, .simplifyGroupPlan
  , .gvn, .fold, .deadLoadElim, .dceP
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
