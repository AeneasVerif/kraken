/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanQbe Contributors
-/
module

public import LeanQbe.T.FlatDirect
public import LeanQbe.T.OptFlatPlanKit
public import LeanQbe.T.CondThreadOpt

/-!
# Native `Trie`-Env Dominating Path-Condition Optimization (`OptFlatPathCond`)

Direct `TFlat rs → TFlat rs` implementation of `Func.pathCondOpt` using a de Bruijn level
`Trie` environment, dominating path-fact list `facts : List BoolFact`, and output level counter:

* `OptFlatPathCond.pathCondCoreFlat`: single-sweep intra-block `SweepKL` pass matching
  `Func.pathCondOptCore`.
* `OptFlatPathCond.crossOptOnceFlat`: native `TFlat` cross-block path-fact & guard-head
  threading pass matching `Func.crossOptOnce`.
* `OptFlatPathCond.pathCondOptFlat`: `TFlat` pass matching `reifyFunc (Func.pathCondOpt ...)`.
* `OptFlatPathCond.pathCondOptFlatFn`: `TFlatFn` wrapper.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T
namespace OptFlatPathCond

open OptFlatPlanKit
open CondThreadOpt

/-- `SweepKL` specification for `pathCondCoreFlat`. -/
def pathCondSweep : SweepKL (PVal K) (List BoolFact) where
  argOut := pOut
  termArgs facts {_} args := tupPOut (resolveBoolArgs facts args)
  freshLoad depth t := PVal.fresh t depth depth
  freshTup ts depth := freshPVals ts (Tup.levels ts depth) depth
  onLet facts depth {ts} op :=
    match pcStep op facts depth with
    | .elim res => .elim res facts
    | .emit op' wrap => .emit1 op' (wrap (Tup.levels ts depth)) facts (depth + ts.length)
  onJnz facts c :=
    match resolveBool? facts c with
    | some true => .takeT facts
    | some false => .takeF facts
    | none =>
      let info := pInfo c
      .emit (pOut c) (pushFacts info.tf facts) (pushFacts info.ff facts)

/-- Direct `TFlat` intra-block dominating path-fact optimization matching `Func.pathCondOptCore`. -/
def pathCondCoreFlat (as : List Ty) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  pathCondSweep.run tf as.length
    (initEnv (fun {t} x next => PVal.fresh t x next) as) as.length []

/-- Native `TFlat` rewriter for a validated `.group`-free inlined arm or forwarder body,
matching `CondThreadOpt.rewriteCrossTail`. -/
def rewriteCrossTailFlat {rs : List Ty} (inD : Nat) (inE : Trie ((t : Ty) × PVal (CTOptV K) t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × CrossTargetFlat ts))
    (outD outLD : Nat) (facts : List BoolFact) : TFlat rs → TFlat rs
  | .let_ (ts := ts) op k =>
    let opW : Op (PVal (CTOptV K)) ts :=
      ⟨op.code, resolveEnvArgs inD inE op.args (fun _ => .imm default)⟩
    match pcStep opW facts outD with
    | .elim res =>
      rewriteCrossTailFlat (inD + ts.length) (insertTupEnv inD inE res)
        inLD inLE outD outLD facts k
    | .emit op' wrap =>
      match toRealOp? op' with
      | some rop' =>
        .let_ ⟨rop'.code, idxArgs outD rop'.args⟩
          (rewriteCrossTailFlat (inD + ts.length)
            (insertTupEnv inD inE (wrap (toOptTup (Tup.levels ts outD))))
            inLD inLE (outD + ts.length) outLD facts k)
      | none => .hlt
  | .roAddr sym k =>
    .roAddr sym
      (rewriteCrossTailFlat (inD + 1) (inE.insert inD ⟨i64, PVal.fresh i64 (some outD) outD⟩)
        inLD inLE (outD + 1) outLD facts k)
  | .fnAddr sym k =>
    .fnAddr sym
      (rewriteCrossTailFlat (inD + 1) (inE.insert inD ⟨i64, PVal.fresh i64 (some outD) outD⟩)
        inLD inLE (outD + 1) outLD facts k)
  | .load t a k =>
    match toRealArg? (pOut (resolveEnvArg inD inE a (fun _ => .imm default))) with
    | some ra =>
      .load t (idxArg outD ra)
        (rewriteCrossTailFlat (inD + 1) (inE.insert inD ⟨t, PVal.fresh t (some outD) outD⟩)
          inLD inLE (outD + 1) outLD facts k)
    | none => .hlt
  | .store v a k =>
    match toRealArg? (pOut (resolveEnvArg inD inE v (fun _ => .imm default))),
          toRealArg? (pOut (resolveEnvArg inD inE a (fun _ => .imm default))) with
    | some rv, some ra =>
      .store (idxArg outD rv) (idxArg outD ra)
        (rewriteCrossTailFlat inD inE inLD inLE outD outLD facts k)
    | _, _ => .hlt
  | .call f bs (hint := h) args k =>
    match toRealArgs? (tupPOut (resolveEnvArgs inD inE args (fun _ => .imm default))) with
    | some rargs =>
      .call f bs (hint := h) (idxArgs outD rargs)
        (rewriteCrossTailFlat (inD + bs.length)
          (insertTupEnv inD inE (freshOptPVals bs (Tup.levels bs outD) outD))
          inLD inLE (outD + bs.length) outLD facts k)
    | none => .hlt
  | .callTable tbl bs idx args k =>
    match toRealArg? (pOut (resolveEnvArg inD inE idx (fun _ => .imm default))),
          toRealArgs? (tupPOut (resolveEnvArgs inD inE args (fun _ => .imm default))) with
    | some ridx, some rargs =>
      .callTable tbl bs (idxArg outD ridx) (idxArgs outD rargs)
        (rewriteCrossTailFlat (inD + bs.length)
          (insertTupEnv inD inE (freshOptPVals bs (Tup.levels bs outD) outD))
          inLD inLE (outD + bs.length) outLD facts k)
    | _, _ => .hlt
  | .callInd fn bs args k =>
    match toRealArg? (pOut (resolveEnvArg inD inE fn (fun _ => .imm default))),
          toRealArgs? (tupPOut (resolveEnvArgs inD inE args (fun _ => .imm default))) with
    | some rfn, some rargs =>
      .callInd (idxArg outD rfn) bs (idxArgs outD rargs)
        (rewriteCrossTailFlat (inD + bs.length)
          (insertTupEnv inD inE (freshOptPVals bs (Tup.levels bs outD) outD))
          inLD inLE (outD + bs.length) outLD facts k)
    | _, _ => .hlt
  | .jnz c t e =>
    let cw := resolveEnvArg inD inE c (fun _ => .imm default)
    match resolveBool? facts cw with
    | some true => rewriteCrossTailFlat inD inE inLD inLE outD outLD facts t
    | some false => rewriteCrossTailFlat inD inE inLD inLE outD outLD facts e
    | none =>
      match toRealArg? (pOut cw) with
      | some rc =>
        let info := pInfo cw
        .jnz (idxArg outD rc)
          (rewriteCrossTailFlat inD inE inLD inLE outD outLD (pushFacts info.tf facts) t)
          (rewriteCrossTailFlat inD inE inLD inLE outD outLD (pushFacts info.ff facts) e)
      | none => .hlt
  | .jump (ts := ts) j args =>
    let rargs := resolveBoolArgs facts (resolveEnvArgs inD inE args (fun _ => .imm default))
    match resolveLabel inLD inLE ts j, tupPOutReal? rargs with
    | some tgt, some ra => .jump (idxLabel outLD tgt.outLvl) (idxArgs outD ra)
    | _, _ => .hlt
  | .ret vs =>
    match tupPOutReal?
        (resolveBoolArgs facts (resolveEnvArgs inD inE vs (fun _ => .imm default))) with
    | some rvs => .ret (idxArgs outD rvs)
    | none => .hlt
  | .exit f args =>
    match tupPOutReal?
        (resolveBoolArgs facts (resolveEnvArgs inD inE args (fun _ => .imm default))) with
    | some rargs => .exit f (idxArgs outD rargs)
    | none => .hlt
  | .hlt => .hlt
  | .group _ _ | .stackalloc _ _ _ _ _ => .hlt

/-- Block-list companion of `rewriteCrossTailFlat`. -/
def rewriteCrossTailFlatB {rs : List Ty} (inD : Nat) (inE : Trie ((t : Ty) × PVal (CTOptV K) t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × CrossTargetFlat ts))
    (outD outLD : Nat) (facts : List BoolFact) :
    {sig : List (List Ty)} → TBlocks rs sig → TBlocks rs sig
  | _, .nil => .nil
  | ts :: _, .cons b bs =>
    .cons (rewriteCrossTailFlat (inD + ts.length)
        (insertTupEnv inD inE (freshOptPVals ts (Tup.levels ts outD) outD))
        inLD inLE (outD + ts.length) outLD facts b)
      (rewriteCrossTailFlatB inD inE inLD inLE outD outLD facts bs)

/-- Native `TFlat` guard-head inline emitter matching `CondThreadOpt.rewriteCrossInlineHead`. -/
def rewriteCrossInlineHeadFlat {rs : List Ty} : Nat →
    Nat → Trie ((t : Ty) × PVal (CTOptV K) t) →
    Nat → Trie ((ts : List Ty) × CrossTargetFlat ts) →
    Nat → Nat → List BoolFact → TFlat rs → TFlat rs
  | 0, _, _, _, _, _, _, _, _ => .hlt
  | fuel + 1, inD, inE, inLD, inLE, outD, outLD, facts, .let_ (ts := ts) op k =>
    let opW : Op (PVal (CTOptV K)) ts :=
      ⟨op.code, resolveEnvArgs inD inE op.args (fun _ => .imm default)⟩
    match pcStep opW facts outD with
    | .elim res =>
      rewriteCrossInlineHeadFlat fuel (inD + ts.length) (insertTupEnv inD inE res)
        inLD inLE outD outLD facts k
    | .emit op' wrap =>
      match toRealOp? op' with
      | some rop' =>
        .let_ ⟨rop'.code, idxArgs outD rop'.args⟩
          (rewriteCrossInlineHeadFlat fuel (inD + ts.length)
            (insertTupEnv inD inE (wrap (toOptTup (Tup.levels ts outD))))
            inLD inLE (outD + ts.length) outLD facts k)
      | none => .hlt
  | fuel + 1, inD, inE, inLD, inLE, outD, outLD, facts, .group (sig := innerSig) bs k =>
    let lsIn := plainTargetsFlat outD outLD innerSig
    let inLD' := inLD + innerSig.length
    let inLE' := insertTupEnv inLD inLE lsIn
    let outLD' := outLD + innerSig.length
    .group
      (rewriteCrossTailFlatB inD inE inLD' inLE' outD outLD' facts bs)
      (rewriteCrossInlineHeadFlat fuel inD inE inLD' inLE' outD outLD' facts k)
  | _ + 1, inD, inE, inLD, inLE, outD, outLD, facts, .jnz c t e =>
    let cw := resolveEnvArg inD inE c (fun _ => .imm default)
    match resolveBool? facts cw with
    | some true => rewriteCrossTailFlat inD inE inLD inLE outD outLD facts t
    | some false => rewriteCrossTailFlat inD inE inLD inLE outD outLD facts e
    | none => .hlt
  | _, _, _, _, _, _, _, _, _ => .hlt

/-- Emit guard-head inline snippet for jump label `jl` in `TFlat` when `inlineHeadOkFlat` passes. -/
def inlineHeadEmitFlat {rs ts : List Ty} (jl : CrossLabelFlat K rs ts)
    (facts0 : List BoolFact) (outD outLD : Nat) (args0 : Tup (PVal (CTOptV K)) ts) :
    Option (TFlat rs) :=
  match jl.body? with
  | none => none
  | some info =>
    let facts := facts0.filter (boolFactScoped outD)
    let inD' := info.inD + ts.length
    let inE' := insertTupEnv info.inD info.inE args0
    if validateCrossInlineHeadFlat 16 inD' inE' info.inLD info.inLE outD facts info.body then
      some (rewriteCrossInlineHeadFlat 16 inD' inE' info.inLD info.inLE outD outLD facts info.body)
    else none

/-- Fallback `.hlt` blocks matching `mkCrossHltBlocks`. -/
def mkCrossHltBlocksFlat {rs : List Ty} : (s : List (List Ty)) → TBlocks rs s
  | [] => .nil
  | _ :: s => .cons .hlt (mkCrossHltBlocksFlat s)

mutual
/-- Native `TFlat` rewriter matching `CondThreadOpt.rewriteCrossPlan` bit-for-bit. -/
def rewriteCrossPlanFlat {rs : List Ty} (inD : Nat) (inE : Trie ((t : Ty) × PVal (CTOptV K) t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × CrossLabelFlat K rs ts))
    (inLE_tgt : Trie ((ts : List Ty) × CrossTargetFlat ts))
    (outD outLD : Nat) (facts : List BoolFact) : CrossPlan → TFlat rs → TFlat rs
  | .node1 pk, .let_ (ts := ts) op k =>
    let opW : Op (PVal (CTOptV K)) ts :=
      ⟨op.code, resolveEnvArgs inD inE op.args (fun _ => .imm default)⟩
    match pcStep opW facts outD with
    | .elim res =>
      rewriteCrossPlanFlat (inD + ts.length) (insertTupEnv inD inE res)
        inLD inLE inLE_tgt outD outLD facts pk k
    | .emit op' wrap =>
      match toRealOp? op' with
      | some rop' =>
        .let_ ⟨rop'.code, idxArgs outD rop'.args⟩
          (rewriteCrossPlanFlat (inD + ts.length)
            (insertTupEnv inD inE (wrap (toOptTup (Tup.levels ts outD))))
            inLD inLE inLE_tgt (outD + ts.length) outLD facts pk k)
      | none => .hlt
  | .node1 pk, .roAddr sym k =>
    .roAddr sym
      (rewriteCrossPlanFlat (inD + 1) (inE.insert inD ⟨i64, PVal.fresh i64 (some outD) outD⟩)
        inLD inLE inLE_tgt (outD + 1) outLD facts pk k)
  | .node1 pk, .fnAddr sym k =>
    .fnAddr sym
      (rewriteCrossPlanFlat (inD + 1) (inE.insert inD ⟨i64, PVal.fresh i64 (some outD) outD⟩)
        inLD inLE inLE_tgt (outD + 1) outLD facts pk k)
  | .node1 pk, .load t a k =>
    match toRealArg? (pOut (resolveEnvArg inD inE a (fun _ => .imm default))) with
    | some ra =>
      .load t (idxArg outD ra)
        (rewriteCrossPlanFlat (inD + 1) (inE.insert inD ⟨t, PVal.fresh t (some outD) outD⟩)
          inLD inLE inLE_tgt (outD + 1) outLD facts pk k)
    | none => .hlt
  | .node1 pk, .store v a k =>
    match toRealArg? (pOut (resolveEnvArg inD inE v (fun _ => .imm default))),
          toRealArg? (pOut (resolveEnvArg inD inE a (fun _ => .imm default))) with
    | some rv, some ra =>
      .store (idxArg outD rv) (idxArg outD ra)
        (rewriteCrossPlanFlat inD inE inLD inLE inLE_tgt outD outLD facts pk k)
    | _, _ => .hlt
  | .node1 pk, .call f bs (hint := h) args k =>
    match toRealArgs? (tupPOut (resolveEnvArgs inD inE args (fun _ => .imm default))) with
    | some rargs =>
      .call f bs (hint := h) (idxArgs outD rargs)
        (rewriteCrossPlanFlat (inD + bs.length)
          (insertTupEnv inD inE (freshOptPVals bs (Tup.levels bs outD) outD))
          inLD inLE inLE_tgt (outD + bs.length) outLD facts pk k)
    | none => .hlt
  | .node1 pk, .callTable tbl bs idx args k =>
    match toRealArg? (pOut (resolveEnvArg inD inE idx (fun _ => .imm default))),
          toRealArgs? (tupPOut (resolveEnvArgs inD inE args (fun _ => .imm default))) with
    | some ridx, some rargs =>
      .callTable tbl bs (idxArg outD ridx) (idxArgs outD rargs)
        (rewriteCrossPlanFlat (inD + bs.length)
          (insertTupEnv inD inE (freshOptPVals bs (Tup.levels bs outD) outD))
          inLD inLE inLE_tgt (outD + bs.length) outLD facts pk k)
    | _, _ => .hlt
  | .node1 pk, .callInd fn bs args k =>
    match toRealArg? (pOut (resolveEnvArg inD inE fn (fun _ => .imm default))),
          toRealArgs? (tupPOut (resolveEnvArgs inD inE args (fun _ => .imm default))) with
    | some rfn, some rargs =>
      .callInd (idxArg outD rfn) bs (idxArgs outD rargs)
        (rewriteCrossPlanFlat (inD + bs.length)
          (insertTupEnv inD inE (freshOptPVals bs (Tup.levels bs outD) outD))
          inLD inLE inLE_tgt (outD + bs.length) outLD facts pk k)
    | _, _ => .hlt
  | .node2 pb pk, .stackalloc size align ts body k =>
    .stackalloc size align ts
      (rewriteCrossPlanFlat (inD + 1) (inE.insert inD ⟨i64, PVal.fresh i64 (some outD) outD⟩)
        1 (Trie.empty.insert 0 ⟨ts, ⟨⟨0, outD, []⟩, none⟩⟩)
        (Trie.empty.insert 0 ⟨ts, ⟨0, outD, []⟩⟩) (outD + 1) 1 facts pb body)
      (rewriteCrossPlanFlat (inD + ts.length)
        (insertTupEnv inD inE (freshOptPVals ts (Tup.levels ts outD) outD))
        inLD inLE inLE_tgt (outD + ts.length) outLD facts pk k)
  | .node2 pt pe, .jnz c t e =>
    let cw := resolveEnvArg inD inE c (fun _ => .imm default)
    match resolveBool? facts cw with
    | some true => rewriteCrossPlanFlat inD inE inLD inLE inLE_tgt outD outLD facts pt t
    | some false => rewriteCrossPlanFlat inD inE inLD inLE inLE_tgt outD outLD facts pe e
    | none =>
      match toRealArg? (pOut cw) with
      | some rc =>
        let info := pInfo cw
        .jnz (idxArg outD rc)
          (rewriteCrossPlanFlat inD inE inLD inLE inLE_tgt outD outLD
            (pushFacts info.tf facts) pt t)
          (rewriteCrossPlanFlat inD inE inLD inLE inLE_tgt outD outLD
            (pushFacts info.ff facts) pe e)
      | none => .hlt
  | .jump tryInl, .jump (ts := ts) j args =>
    let rargs := resolveBoolArgs facts (resolveEnvArgs inD inE args (fun _ => .imm default))
    match resolveLabel inLD inLE ts j with
    | none => .hlt
    | some jl =>
      let fallback :=
        match tupPOutReal? rargs with
        | some ra => .jump (idxLabel outLD jl.target.outLvl) (idxArgs outD ra)
        | none => .hlt
      if tryInl then
        match inlineHeadEmitFlat jl facts outD outLD (toPVals rargs) with
        | some e => e
        | none => fallback
      else fallback
  | .leaf, .ret vs =>
    match tupPOutReal?
        (resolveBoolArgs facts (resolveEnvArgs inD inE vs (fun _ => .imm default))) with
    | some rvs => .ret (idxArgs outD rvs)
    | none => .hlt
  | .leaf, .exit f args =>
    match tupPOutReal?
        (resolveBoolArgs facts (resolveEnvArgs inD inE args (fun _ => .imm default))) with
    | some rargs => .exit f (idxArgs outD rargs)
    | none => .hlt
  | .leaf, .hlt => .hlt
  | .group blkFacts blkInl pbs pk, .group (sig := sig) bs k =>
    let lsNoInl := buildCrossTargetsFlat (V := K) (rs := rs) outD blkFacts sig outLD
    let inLD' := inLD + sig.length
    let inLENoInl_tgt := insertTupEnv inLD inLE_tgt (stripCrossTargets lsNoInl)
    let lsBody := attachCrossInlinesFlat inD inE inLD' inLENoInl_tgt blkInl bs lsNoInl
    let inLEBody := insertTupEnv inLD inLE lsBody
    let outLD' := outLD + sig.length
    .group
      (rewriteCrossPlanFlatB inD inE inLD' inLEBody inLENoInl_tgt outD outLD' blkFacts pbs bs)
      (rewriteCrossPlanFlat inD inE inLD' inLEBody inLENoInl_tgt outD outLD' facts pk k)
  | _, _ => .hlt

/-- Block-list companion of `rewriteCrossPlanFlat`. -/
def rewriteCrossPlanFlatB {rs : List Ty} (inD : Nat) (inE : Trie ((t : Ty) × PVal (CTOptV K) t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × CrossLabelFlat K rs ts))
    (inLE_tgt : Trie ((ts : List Ty) × CrossTargetFlat ts))
    (outD outLD : Nat) (bfs : List (List BoolFact)) :
    CrossPlanB → {sig : List (List Ty)} → TBlocks rs sig → TBlocks rs sig
  | .nil, [], .nil => .nil
  | .cons pb pbs, ts :: _, .cons b bs =>
    let fs := bfs.headD []
    .cons (rewriteCrossPlanFlat (inD + ts.length)
        (insertTupEnv inD inE (freshOptPVals ts (Tup.levels ts outD) outD))
        inLD inLE inLE_tgt (outD + ts.length) outLD fs pb b)
      (rewriteCrossPlanFlatB inD inE inLD inLE inLE_tgt outD outLD bfs.tail pbs bs)
  | _, sig, _ => mkCrossHltBlocksFlat sig
end

/-- Apply a precomputed `CrossPlan` directly to `tf` matching `Func.crossWithPlan`. -/
def crossWithPlanFlat (as : List Ty) {rs : List Ty} (plan : CrossPlan) (tf : TFlat rs) :
    TFlat rs :=
  if validateCrossPlanFlat as.length
      (initEnv (fun {t} _ next => PVal.fresh t (some ()) next) as)
      0 .empty .empty as.length [] plan tf then
    rewriteCrossPlanFlat as.length
      (initEnv (fun {t} x next => PVal.fresh t (some x) next) as)
      0 .empty .empty as.length 0 [] plan tf
  else
    tf

/-- Single `O(N)` native `TFlat` pass matching `Func.crossOptOnce`. -/
def crossOptOnceFlat (as : List Ty) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  crossWithPlanFlat as (planCrossOpt as tf) tf

/-- Direct `TFlat` dominating path-fact and known-condition optimization (including two-sweep
cross-block guard CSE & head threading) matching `reifyFunc (Func.pathCondOpt (denoteFunc tf))`. -/
def pathCondOptFlat (as : List Ty) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  if tflatHasGroup tf then
    crossOptOnceFlat as (crossOptOnceFlat as tf)
  else
    pathCondCoreFlat as tf

/-- `pathCondOptFlat` parameterized by optional precomputed `CrossPlan` pair `(p1, p2)`.
Reduces definitionally to `pathCondOptFlat as tf` when `plans? = none`. -/
def pathCondOptFlatWith (plans? : Option (CrossPlan × CrossPlan))
    (as : List Ty) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  match plans? with
  | none => pathCondOptFlat as tf
  | some (p1, p2) =>
    if tflatHasGroup tf then
      crossWithPlanFlat as p2 (crossWithPlanFlat as p1 tf)
    else
      pathCondCoreFlat as tf

/-- `TFlatFn` wrapper for `pathCondOptFlat`. -/
def pathCondOptFlatFn (f : TFlatFn) : TFlatFn :=
  ⟨f.name, f.as, f.rs, pathCondOptFlat f.as f.body⟩

end OptFlatPathCond
end LeanQbe.T
