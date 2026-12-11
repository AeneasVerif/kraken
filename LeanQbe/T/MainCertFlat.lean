/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainFlat
public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.BlockLayout
public import LeanQbe.T.BlockLayoutStaged
import LeanQbe.T.MainFlatLemmas

/-!
# Flat-Path & Staged Per-Pass Certificate Bridges (`MainCertFlat`)

Non-meta bridge module re-exporting `MainCertSegApi` (`map_slice_eq`, `map_drop_eq`, `SegChunks`,
`CheckedSegGroup`) alongside `compileModule_of_flat_eq` and staged per-pass `compileModuleFlat`
kernel decomposition lemmas (`earlyOptFlat_eq`, `midStageFlat_eq*`, `midStageFlatWith_eq*`,
sub-staged `pathCondOptFlat*` / `condThreadPassFlat` / `tailDup` / `mergeRets` bridges,
`compileModuleFlat_single`, `compileModuleFlat_cons`).

Proof terms stay opaque in `.olean.private` (`0` `@[expose]` on theorems) so `MainFlatLemmas`
proof edits do not rebuild downstream certificates.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

/-! ## 1. `compileModuleFlat → compileModule` Soundness Bridge -/

/-- Transport a kernel-checked `compileModuleFlat` equality directly to `compileModule` over
`fs = ffs.map TFlatFn.toFn` without kernel unfolding of PHOAS `compileModule`. -/
theorem compileModule_of_flat_eq {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {ext : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    {fs : List Fn} {ffs : List TFlatFn} {hs : List I.Hints}
    {code : List I.Directive} {bounds : List (Sym × Nat)}
    (hfs : fs = ffs.map TFlatFn.toFn)
    (h : compileModuleFlat I lt raBytes ext exits nX ffs hs = .ok (code, bounds)) :
    compileModule I lt raBytes ext exits nX fs hs = .ok (code, bounds) := by
  rw [hfs]
  exact compileModule_of_compileModuleFlat I lt raBytes ext exits nX ffs hs code bounds h

/-- Per-chunk table-aware flat-to-PHOAS bridge (`compileModuleFlatTablesAux →
compileModuleTablesAux`). -/
theorem compileModuleTablesAux_of_flat_eq {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {ext : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    {tables : List CallTable} {fs : List Fn} {ffs : List TFlatFn} {hs : List I.Hints}
    {code : List I.Directive} {bounds : List (Sym × Nat)}
    (hfs : fs = ffs.map TFlatFn.toFn)
    (h : compileModuleFlatTablesAux I lt raBytes ext exits nX tables ffs hs =
      .ok (code, bounds)) :
    compileModuleTablesAux I lt raBytes ext exits nX tables fs hs = .ok (code, bounds) := by
  rw [hfs]
  exact compileModuleTablesAux_of_compileModuleFlatTablesAux I lt raBytes ext exits nX tables
    ffs hs code bounds h

/-- Whole-module table-aware flat-to-PHOAS bridge (`compileModuleFlatTables →
compileModuleTables`). -/
theorem compileModuleTables_of_flat_eq {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {ext : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    {tables : List CallTable} {fs : List Fn} {ffs : List TFlatFn} {hs : List I.Hints}
    {code : List I.Directive} {bounds : List (Sym × Nat)}
    (hfs : fs = ffs.map TFlatFn.toFn)
    (h : compileModuleFlatTables I lt raBytes ext exits nX tables ffs hs = .ok (code, bounds)) :
    compileModuleTables I lt raBytes ext exits nX tables fs hs = .ok (code, bounds) := by
  rw [hfs]
  exact compileModuleFlatTables_eq I lt raBytes ext exits nX tables ffs hs code bounds h

/-! ## 2. Sub-Staged `earlyOptFlat`, `pathCondOptFlatWith`, & `condThreadPassFlat` Primitives -/

/-- Zero-peel configuration used by `earlyOptFlat` (`peelBudget := 24`). -/
@[expose] def stagedZpCfg24 : ZeroPeelConfig := { peelBudget := 24 }

/-- Post-`earlyCore` tail of `earlyOptFlat` (gating `ifOpt`/`zeroPeel`/extra `dceP` rounds). -/
@[expose] def stagedEarlyTail (as : List Ty) {rs : List Ty} (tf0 : TFlat rs) : TFlat rs :=
  let tf1 := if hasAnyGroup tf0 then OptFlatCfg.ifOptFlat false as tf0 else tf0
  let tf2 := simplifyGroupFastFlat as tf1
  let tf3 := peelFastWithFlat 24 40 as tf2
  let tf4 := if hasAnyGroup tf3 then TFlat.zeroPeelWith stagedZpCfg24 tf3 else tf3
  dcePFlatCfg OptConfig.o2 as (OptFlatValue.foldFlat as (OptFlatValue.copyFlat as tf4))

/-- First sub-stage of `stagedEarlyTail` (`ifOpt → simplifyGroupFast → peelFastWith`). -/
@[expose] def stagedEarlyMid (as : List Ty) {rs : List Ty} (tf0 : TFlat rs) : TFlat rs :=
  let tf1 := if hasAnyGroup tf0 then OptFlatCfg.ifOptFlat false as tf0 else tf0
  peelFastWithFlat 24 40 as (simplifyGroupFastFlat as tf1)

/-- Second sub-stage of `stagedEarlyTail` (`zeroPeelWith → copyFlat → foldFlat`). -/
@[expose] def stagedEarlyZp (as : List Ty) {rs : List Ty} (tf3 : TFlat rs) : TFlat rs :=
  let tf4 := if hasAnyGroup tf3 then TFlat.zeroPeelWith stagedZpCfg24 tf3 else tf3
  OptFlatValue.foldFlat as (OptFlatValue.copyFlat as tf4)

/-- `memLoad → loadGather` stage of `midStageFlat`. -/
@[expose] def stagedMemLoadGather (as : List Ty) {rs : List Ty} (tf1 : TFlat rs) : TFlat rs :=
  OptFlatLoadGather.loadGatherFlat as (OptFlatMem.memLoadFlat as tf1)

/-- Leaf-gated `copyWiden` sub-stage of `midStageFlat`. -/
@[expose] def stagedCopyWiden (lt : LegalTarget) {rs : List Ty} (tf3e : TFlat rs) : TFlat rs :=
  if hasAnyGroup tf3e then
    TFlat.copyWidenWith { useVec16 := lt.keepsPacked v4i32 } tf3e
  else tf3e

/-- Leaf-gated `copyWiden → addrRangeOpt` stage of `midStageFlat`. -/
@[expose] def stagedCopyWidenAddrRange (lt : LegalTarget) (as : List Ty) {rs : List Ty}
    (tf3e : TFlat rs) : TFlat rs :=
  let tf3c :=
    if hasAnyGroup tf3e then
      TFlat.copyWidenWith { useVec16 := lt.keepsPacked v4i32 } tf3e
    else tf3e
  addrRangeOptFlatWith lt.foldAddrDisp as tf3c

/-- Leaf-gated `licm` sub-stage of `midStageFlat`. -/
@[expose] def stagedLicm (as : List Ty) {rs : List Ty} (tf3 : TFlat rs) : TFlat rs :=
  if hasAnyGroup tf3 then licmFlat as tf3 else tf3

/-- Leaf-gated `licm → dceP` stage of `midStageFlat`. -/
@[expose] def stagedLicmDce (as : List Ty) {rs : List Ty} (tf3 : TFlat rs) : TFlat rs :=
  dcePFlatCfg OptConfig.o2 as (if hasAnyGroup tf3 then licmFlat as tf3 else tf3)

/-- Leaf-gated `loopRotate` stage of `midStageFlat`. -/
@[expose] def stagedLoopRot (as : List Ty) {rs : List Ty} (tf4a : TFlat rs) : TFlat rs :=
  if 0 < tflatLoops tf4a then loopRotateFlat as tf4a else tf4a

/-- Initial `PVal` environment constructed by `CondThreadOpt.planCrossOpt` on `as`. -/
@[expose] def stagedInitPValEnv (as : List Ty) :
    Trie ((t : Ty) × CondThreadOpt.PVal K t) :=
  OptFlatPlanKit.initEnv (fun {t} x next => CondThreadOpt.PVal.fresh t x next) as

/-- Block-entry `PVal` environment update used by `CondThreadOpt.buildCrossPlanB`. -/
@[expose] def stagedStepPValBlkEnv (inD : Nat)
    (inE : Trie ((t : Ty) × CondThreadOpt.PVal K t)) (ts : List Ty) (outD : Nat) :
    Trie ((t : Ty) × CondThreadOpt.PVal K t) :=
  OptFlatPlanKit.insertTupEnv inD inE (CondThreadOpt.freshPVals ts (Tup.levels ts outD) outD)

/-- Wrap `n` unary `.node1` constructors around a sub-plan `p`. -/
@[expose] def wrapCrossNode1 : Nat → CondThreadOpt.CrossPlan → CondThreadOpt.CrossPlan
  | 0, p => p
  | n + 1, p => .node1 (wrapCrossNode1 n p)

/-- Advance `n` straight-line `.let_`/`.load`/`.store`/`.call` spine steps of `buildCrossPlan`. -/
@[expose] def stepCrossSpine {rs : List Ty} (facts : List CondThreadOpt.BoolFact) :
    Nat → TFlat rs → Nat → Trie ((t : Ty) × CondThreadOpt.PVal K t) → Nat →
    Option (TFlat rs × Nat × Trie ((t : Ty) × CondThreadOpt.PVal K t) × Nat)
  | 0, tf, inD, inE, outD => some (tf, inD, inE, outD)
  | n + 1, .let_ (ts := ts) op k, inD, inE, outD =>
    let opW : Op (CondThreadOpt.PVal K) ts :=
      ⟨op.code, OptFlatPlanKit.resolveEnvArgs inD inE op.args (fun _ => .imm default)⟩
    match CondThreadOpt.pcStep opW facts outD with
    | .elim res =>
      stepCrossSpine facts n k (inD + ts.length) (OptFlatPlanKit.insertTupEnv inD inE res) outD
    | .emit _ wrap =>
      stepCrossSpine facts n k (inD + ts.length)
        (OptFlatPlanKit.insertTupEnv inD inE (wrap (Tup.levels ts outD))) (outD + ts.length)
  | n + 1, .roAddr _ k, inD, inE, outD =>
    stepCrossSpine facts n k (inD + 1)
      (inE.insert inD ⟨i64, CondThreadOpt.PVal.fresh i64 outD outD⟩) (outD + 1)
  | n + 1, .load t _ k, inD, inE, outD =>
    stepCrossSpine facts n k (inD + 1)
      (inE.insert inD ⟨t, CondThreadOpt.PVal.fresh t outD outD⟩) (outD + 1)
  | n + 1, .store _ _ k, inD, inE, outD =>
    stepCrossSpine facts n k inD inE outD
  | n + 1, .call _ bs _ k _, inD, inE, outD =>
    stepCrossSpine facts n k (inD + bs.length)
      (OptFlatPlanKit.insertTupEnv inD inE
        (CondThreadOpt.freshPVals bs (Tup.levels bs outD) outD))
      (outD + bs.length)
  | _ + 1, _, _, _, _ => none

/-- Reconstruct `OracleBlk` contexts from precomputed `blkInl` flags without `fixBlkFacts`. -/
@[expose] def buildOracleCtxsFromInl {rs : List Ty} (inD : Nat)
    (inE : Trie ((t : Ty) × CondThreadOpt.PVal K t)) :
    List Bool → {s : List (List Ty)} → TBlocks rs s →
    List (Option (CondThreadOpt.OracleBlk rs))
  | _, _, .nil => []
  | canInl :: inls, ts :: _, .cons b bs' =>
    some ⟨ts, b, inD, inE, canInl⟩ :: buildOracleCtxsFromInl inD inE inls bs'
  | [], _, _ => []

/-- Isolated `.group` header fixpoint (`(blkFacts, blkInl)`) of `CondThreadOpt.buildCrossPlan`. -/
@[expose] def stagedCrossGroupHdr {rs : List Ty} (nl : Nat)
    (facts : List CondThreadOpt.BoolFact) (inD : Nat)
    (inE : Trie ((t : Ty) × CondThreadOpt.PVal K t)) (outD : Nat)
    {sig : List (List Ty)} (bs : TBlocks rs sig) (k : TFlat rs) :
    List (List CondThreadOpt.BoolFact) × List Bool :=
  let n := sig.length
  let nl' := nl + n
  let outerScoped := facts.filter (CondThreadOpt.boolFactScoped outD)
  let blkFactsArr := CondThreadOpt.buildCrossPlan.fixBlkFacts nl inD inE outD sig bs k n nl'
    outerScoped (min (n + 4) 12) (List.replicate n none)
  let blkFacts := CondThreadOpt.buildCrossPlan.finalizeBlkFacts outD outerScoped sig blkFactsArr
  (blkFacts, (CondThreadOpt.buildCrossPlan.mkCtxs inD inE outD blkFacts bs).2)

/-- Branch-fact split `(ft, fe)` at `.jnz` inside `CondThreadOpt.buildCrossPlan`. -/
@[expose] def stagedCrossJnzFacts (facts : List CondThreadOpt.BoolFact) (inD : Nat)
    (inE : Trie ((t : Ty) × CondThreadOpt.PVal K t)) (c : Arg K .bool) :
    List CondThreadOpt.BoolFact × List CondThreadOpt.BoolFact :=
  let cw := OptFlatPlanKit.resolveEnvArg inD inE c (fun _ => .imm default)
  let info := CondThreadOpt.pInfo cw
  match CondThreadOpt.resolveBool? facts cw with
  | some true | some false => (facts, facts)
  | none => (CondThreadOpt.pushFacts info.tf facts, CondThreadOpt.pushFacts info.ff facts)

/-- Initial raw `CrossPlan` synthesized by `CondThreadOpt.planCrossOpt`. -/
@[expose] def stagedBuildCrossPlan (as : List Ty) {rs : List Ty} (tf : TFlat rs) :
    CondThreadOpt.CrossPlan :=
  CondThreadOpt.buildCrossPlan 0 [] tf as.length
    (OptFlatPlanKit.initEnv (fun {t} x next => CondThreadOpt.PVal.fresh t x next) as)
    as.length []

/-- Kernel-reducible wrapper for `CondThreadOpt.validateCrossPlanFlat` on `(as, plan, tf)`. -/
@[expose] def stagedValidateCrossPlan (as : List Ty) {rs : List Ty}
    (plan : CondThreadOpt.CrossPlan) (tf : TFlat rs) : Bool :=
  CondThreadOpt.validateCrossPlanFlat as.length
    (OptFlatPlanKit.initEnv (fun {t} _ next => CondThreadOpt.PVal.fresh t (some ()) next) as)
    0 .empty .empty as.length [] plan tf

/-- One failing-jump pruning step inside `CondThreadOpt.refineCrossPlan`. -/
@[expose] def stagedPruneCrossPlan (as : List Ty) {rs : List Ty}
    (plan : CondThreadOpt.CrossPlan) (tf : TFlat rs) : CondThreadOpt.CrossPlan :=
  let inE :=
    OptFlatPlanKit.initEnv (fun {t} _ next => CondThreadOpt.PVal.fresh t (some ()) next) as
  let bad :=
    CondThreadOpt.collectBadJumps as.length inE 0 .empty .empty .empty as.length [] plan tf .empty
  CondThreadOpt.applyPrunes 0 bad plan

/-- Kernel-reducible wrapper for `OptFlatPathCond.rewriteCrossPlanFlat` on `(as, plan, tf)`. -/
@[expose] def stagedRewriteCrossPlan (as : List Ty) {rs : List Ty}
    (plan : CondThreadOpt.CrossPlan) (tf : TFlat rs) : TFlat rs :=
  OptFlatPathCond.rewriteCrossPlanFlat as.length
    (OptFlatPlanKit.initEnv (fun {t} x next => CondThreadOpt.PVal.fresh t (some x) next) as)
    0 .empty .empty as.length 0 [] plan tf

/-- First sweep of `condThreadPassFlat` (`splitOnly := false`). -/
@[expose] def stagedCondThreadOnce1 (as : List Ty) {rs : List Ty} (tf : TFlat rs) :
    TFlat rs × Bool :=
  OptFlatBranch.condThreadPassOnceFlat as false tf

/-- Second sweep of `condThreadPassFlat` (`splitOnly := true`). -/
@[expose] def stagedCondThreadOnce2 (as : List Ty) {rs : List Ty} (tf1 : TFlat rs) : TFlat rs :=
  (OptFlatBranch.condThreadPassOnceFlat as true tf1).1

/-- Leaf-gated `tailDupFlat` sub-stage on an already `dceP`-cleaned `TFlat`. -/
@[expose] def stagedTailDupOnly (as : List Ty) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  if hasAnyGroup tf then tailDupFlat as tf else tf

/-- Post-`condThread` `fold → dceP → tailDup` stage of `midStageFlat`. -/
@[expose] def stagedTailDup (as : List Ty) {rs : List Ty} (tf5b : TFlat rs) : TFlat rs :=
  let tf := dcePFlatCfg OptConfig.o2 as (OptFlatValue.foldFlat as tf5b)
  if hasAnyGroup tf then tailDupFlat as tf else tf

/-- Multi-round `dcePWithFlat` used on the looping `lateTailClean` fast path. -/
@[expose] def stagedDceO2 (as : List Ty) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  OptFlatCfg.dcePWithFlat true false OptConfig.o2.dcePRounds as tf

/-! ## 3. Fine-Grained Sub-Stage Congruence Lemmas (`P1-1` RSS Diet) -/

theorem earlyCore_eq_staged {as rs : List Ty} {body t0a t0 : TFlat rs}
    (h0a : OptFlatValue.gvnFlat as (OptFlatValue.copyFlat as
      (OptFlatValue.canonFlat as (OptFlatValue.foldFlat as body))) = t0a)
    (h0 : OptFlatValue.foldFlat as (OptFlatValue.copyFlat as t0a) = t0) :
    OptFlatValue.foldFlat as (OptFlatValue.copyFlat as
      (OptFlatValue.gvnFlat as (OptFlatValue.copyFlat as
        (OptFlatValue.canonFlat as (OptFlatValue.foldFlat as body))))) = t0 := by
  rw [h0a]; exact h0

theorem stagedEarlyTail_eq {as rs : List Ty} {t0 t1a t1b t1 : TFlat rs}
    (h1a : stagedEarlyMid as t0 = t1a)
    (h1b : stagedEarlyZp as t1a = t1b)
    (h1 : dcePFlatCfg OptConfig.o2 as t1b = t1) :
    stagedEarlyTail as t0 = t1 := by
  dsimp only [stagedEarlyTail, stagedEarlyMid, stagedEarlyZp] at h1a h1b ⊢
  rw [h1a, h1b]; exact h1

theorem midStage_m3a_eq {as rs : List Ty} {t2 t3a0 t3a : TFlat rs}
    (h0 : simplifyGroupFastFlat as (OptFlatCfg.ifOptFlat true as t2) = t3a0)
    (h1 : OptFlatValue.foldFlat as
      (OptFlatCfg.deadLoadElimFlat as (assumeElimFlat t3a0)) = t3a) :
    OptFlatValue.foldFlat as
      (OptFlatCfg.deadLoadElimFlat as
        (assumeElimFlat (simplifyGroupFastFlat as (OptFlatCfg.ifOptFlat true as t2)))) = t3a := by
  rw [h0]; exact h1

theorem stagedCopyWidenAddrRange_eq {lt : LegalTarget} {as rs : List Ty}
    {t3a t3c t3b : TFlat rs}
    (hc : stagedCopyWiden lt t3a = t3c)
    (hb : addrRangeOptFlatWith lt.foldAddrDisp as t3c = t3b) :
    stagedCopyWidenAddrRange lt as t3a = t3b := by
  dsimp only [stagedCopyWidenAddrRange, stagedCopyWiden] at hc ⊢
  rw [hc]; exact hb

theorem stagedLicmDce_eq {as rs : List Ty} {t3 t4a0 t4a : TFlat rs}
    (hl : stagedLicm as t3 = t4a0)
    (hd : dcePFlatCfg OptConfig.o2 as t4a0 = t4a) :
    stagedLicmDce as t3 = t4a := by
  dsimp only [stagedLicmDce, stagedLicm] at hl ⊢
  rw [hl]; exact hd

private theorem mkCtxs_eq_buildOracleCtxs {rs : List Ty} (inD : Nat)
    (inE : Trie ((t : Ty) × CondThreadOpt.PVal K t)) (outD : Nat) :
    ∀ {s : List (List Ty)} (bfs : List (List CondThreadOpt.BoolFact)) (bs : TBlocks rs s),
      (CondThreadOpt.buildCrossPlan.mkCtxs inD inE outD bfs bs).1 =
        buildOracleCtxsFromInl inD inE
          (CondThreadOpt.buildCrossPlan.mkCtxs inD inE outD bfs bs).2 bs
  | _, _, .nil => rfl
  | _ :: _, bfs, .cons _ bs' => by
    unfold CondThreadOpt.buildCrossPlan.mkCtxs
    dsimp only [buildOracleCtxsFromInl]
    exact congrArg (List.cons _) (mkCtxs_eq_buildOracleCtxs inD inE outD bfs.tail bs')

theorem stagedBuildCrossPlan_eq {as rs : List Ty} {tf tfShared : TFlat rs}
    {inE0 : Trie ((t : Ty) × CondThreadOpt.PVal K t)} {p0 pOut : CondThreadOpt.CrossPlan}
    (htf : tf = tfShared)
    (hinE : stagedInitPValEnv as = inE0)
    (hp : CondThreadOpt.buildCrossPlan 0 [] tfShared as.length inE0 as.length [] = p0)
    (hpOut : p0 = pOut) :
    stagedBuildCrossPlan as tf = pOut := by
  dsimp only [stagedBuildCrossPlan, stagedInitPValEnv] at hinE ⊢
  rw [htf, hinE, hp, hpOut]

theorem buildCrossPlan_of_stepCrossSpine {rs : List Ty}
    {nl : Nat} {facts : List CondThreadOpt.BoolFact}
    {env : List (Option (CondThreadOpt.OracleBlk rs))}
    (n : Nat) :
    ∀ {tf tf' : TFlat rs} {inD inD' : Nat}
      {inE inE' : Trie ((t : Ty) × CondThreadOpt.PVal K t)} {outD outD' : Nat}
      {p' : CondThreadOpt.CrossPlan},
      stepCrossSpine facts n tf inD inE outD = some (tf', inD', inE', outD') →
      CondThreadOpt.buildCrossPlan nl facts tf' inD' inE' outD' env = p' →
      CondThreadOpt.buildCrossPlan nl facts tf inD inE outD env = wrapCrossNode1 n p' := by
  induction n with
  | zero =>
    intro tf tf' inD inD' inE inE' outD outD' p' hstep hp'
    cases hstep
    exact hp'
  | succ n ih =>
    intro tf tf' inD inD' inE inE' outD outD' p' hstep hp'
    cases tf with
    | let_ op k =>
      dsimp only [stepCrossSpine] at hstep
      rw [CondThreadOpt.buildCrossPlan.eq_1]
      dsimp only [wrapCrossNode1]
      cases hpc : CondThreadOpt.pcStep
          ⟨op.code, OptFlatPlanKit.resolveEnvArgs inD inE op.args (fun _ => .imm default)⟩
          facts outD with
      | elim res =>
        rw [hpc] at hstep
        exact congrArg CondThreadOpt.CrossPlan.node1 (ih hstep hp')
      | emit _ wrap =>
        rw [hpc] at hstep
        exact congrArg CondThreadOpt.CrossPlan.node1 (ih hstep hp')
    | roAddr _ k =>
      dsimp only [stepCrossSpine] at hstep
      rw [CondThreadOpt.buildCrossPlan.eq_2]
      exact congrArg CondThreadOpt.CrossPlan.node1 (ih hstep hp')
    | load _ _ k =>
      dsimp only [stepCrossSpine] at hstep
      rw [CondThreadOpt.buildCrossPlan.eq_3]
      exact congrArg CondThreadOpt.CrossPlan.node1 (ih hstep hp')
    | store _ _ k =>
      dsimp only [stepCrossSpine] at hstep
      rw [CondThreadOpt.buildCrossPlan.eq_4]
      exact congrArg CondThreadOpt.CrossPlan.node1 (ih hstep hp')
    | call _ _ _ k =>
      dsimp only [stepCrossSpine] at hstep
      rw [CondThreadOpt.buildCrossPlan.eq_5]
      exact congrArg CondThreadOpt.CrossPlan.node1 (ih hstep hp')
    | callTable _ _ _ _ _ | stackalloc _ _ _ _ _ | jnz _ _ _ | jump _ _ | ret _ | exit _ _
    | hlt | group _ _ =>
      nomatch hstep

theorem buildCrossPlan_group_eq {rs : List Ty} {nl : Nat}
    {facts : List CondThreadOpt.BoolFact} {inD : Nat}
    {inE : Trie ((t : Ty) × CondThreadOpt.PVal K t)} {outD : Nat}
    {env env' : List (Option (CondThreadOpt.OracleBlk rs))}
    {sig : List (List Ty)} {bs : TBlocks rs sig} {k : TFlat rs}
    {blkFacts : List (List CondThreadOpt.BoolFact)} {blkInl : List Bool}
    {pbs : CondThreadOpt.CrossPlanB} {pk : CondThreadOpt.CrossPlan}
    (hhdr : stagedCrossGroupHdr nl facts inD inE outD bs k = (blkFacts, blkInl))
    (henv : (buildOracleCtxsFromInl inD inE blkInl bs).reverse ++ env = env')
    (hbs : CondThreadOpt.buildCrossPlanB (nl + sig.length) blkFacts bs inD inE outD env' = pbs)
    (hk : CondThreadOpt.buildCrossPlan (nl + sig.length) facts k inD inE outD env' = pk) :
    CondThreadOpt.buildCrossPlan nl facts (.group bs k) inD inE outD env =
      .group blkFacts blkInl pbs pk := by
  rw [CondThreadOpt.buildCrossPlan.eq_12]
  dsimp only
  dsimp only [stagedCrossGroupHdr] at hhdr
  injection hhdr with hbf hinl
  have hctx := mkCtxs_eq_buildOracleCtxs inD inE outD blkFacts bs
  rw [hbf]
  rcases hmk : CondThreadOpt.buildCrossPlan.mkCtxs inD inE outD blkFacts bs with ⟨newCtxs, inls⟩
  rw [hbf, hmk] at hinl
  rw [hmk] at hctx
  dsimp only at hinl hctx
  subst hinl
  subst hctx
  dsimp only
  rw [henv, hbs, hk]

theorem buildCrossPlan_jnz_eq {rs : List Ty} {nl : Nat}
    {facts ft fe : List CondThreadOpt.BoolFact}
    {c : Arg K .bool} {t e : TFlat rs} {inD : Nat}
    {inE : Trie ((t : Ty) × CondThreadOpt.PVal K t)} {outD : Nat}
    {env : List (Option (CondThreadOpt.OracleBlk rs))}
    {pt pe : CondThreadOpt.CrossPlan}
    (hf : stagedCrossJnzFacts facts inD inE c = (ft, fe))
    (ht : CondThreadOpt.buildCrossPlan nl ft t inD inE outD env = pt)
    (he : CondThreadOpt.buildCrossPlan nl fe e inD inE outD env = pe) :
    CondThreadOpt.buildCrossPlan nl facts (.jnz c t e) inD inE outD env = .node2 pt pe := by
  rw [CondThreadOpt.buildCrossPlan.eq_7]
  change (let p := stagedCrossJnzFacts facts inD inE c;
    CondThreadOpt.CrossPlan.node2 (CondThreadOpt.buildCrossPlan nl p.1 t inD inE outD env)
      (CondThreadOpt.buildCrossPlan nl p.2 e inD inE outD env)) = .node2 pt pe
  rw [hf]
  dsimp only
  rw [ht, he]

theorem buildCrossPlanB_nil_eq {rs : List Ty} {nl : Nat} {inD : Nat}
    {inE : Trie ((t : Ty) × CondThreadOpt.PVal K t)} {outD : Nat}
    {env : List (Option (CondThreadOpt.OracleBlk rs))} :
    CondThreadOpt.buildCrossPlanB nl [] (TBlocks.nil (rs := rs)) inD inE outD env = .nil :=
  CondThreadOpt.buildCrossPlanB.eq_1 nl [] inD inE outD env

theorem buildCrossPlanB_cons_eq {rs : List Ty} {nl : Nat}
    {fs : List CondThreadOpt.BoolFact} {bfs : List (List CondThreadOpt.BoolFact)}
    {ts : List Ty} {sig : List (List Ty)}
    {b : TFlat rs} {bs : TBlocks rs sig} {inD : Nat}
    {inE inE' : Trie ((t : Ty) × CondThreadOpt.PVal K t)} {outD : Nat}
    {env : List (Option (CondThreadOpt.OracleBlk rs))}
    {pb : CondThreadOpt.CrossPlan} {pbs : CondThreadOpt.CrossPlanB}
    (hinE : stagedStepPValBlkEnv inD inE ts outD = inE')
    (hb : CondThreadOpt.buildCrossPlan nl fs b (inD + ts.length) inE'
      (outD + ts.length) env = pb)
    (hbs : CondThreadOpt.buildCrossPlanB nl bfs bs inD inE outD env = pbs) :
    CondThreadOpt.buildCrossPlanB nl (fs :: bfs) (TBlocks.cons (ts := ts) b bs)
      inD inE outD env = .cons pb pbs := by
  rw [CondThreadOpt.buildCrossPlanB.eq_2]
  dsimp only [stagedStepPValBlkEnv] at hinE
  dsimp only [List.headD, List.tail]
  rw [hinE, hb, hbs]

theorem refineCrossPlan_of_valid {as : List Ty} {rs : List Ty} {tf : TFlat rs}
    {r : Nat} {p : CondThreadOpt.CrossPlan}
    (hv : stagedValidateCrossPlan as p tf = true) :
    CondThreadOpt.refineCrossPlan as tf (r + 1) p = p := by
  dsimp only [CondThreadOpt.refineCrossPlan, stagedValidateCrossPlan] at hv ⊢
  rw [hv]; rfl

theorem refineCrossPlan_step {as : List Ty} {rs : List Ty} {tf : TFlat rs}
    {r : Nat} {p p' pOut : CondThreadOpt.CrossPlan}
    (hv : stagedValidateCrossPlan as p tf = false)
    (hp : stagedPruneCrossPlan as p tf = p')
    (hrest : CondThreadOpt.refineCrossPlan as tf r p' = pOut) :
    CondThreadOpt.refineCrossPlan as tf (r + 1) p = pOut := by
  dsimp only [CondThreadOpt.refineCrossPlan, stagedValidateCrossPlan,
    stagedPruneCrossPlan] at hv hp ⊢
  rw [hv, hp]; exact hrest

theorem planCrossOpt_eq {as : List Ty} {rs : List Ty} {tf : TFlat rs}
    {p0 pOut : CondThreadOpt.CrossPlan}
    (hp0 : stagedBuildCrossPlan as tf = p0)
    (href : CondThreadOpt.refineCrossPlan as tf 12 p0 = pOut) :
    CondThreadOpt.planCrossOpt as tf = pOut := by
  dsimp only [CondThreadOpt.planCrossOpt, stagedBuildCrossPlan] at hp0 ⊢
  rw [hp0]; exact href

theorem crossWithPlanFlat_eq_true {as : List Ty} {rs : List Ty}
    {p : CondThreadOpt.CrossPlan} {tf out : TFlat rs}
    (hv : stagedValidateCrossPlan as p tf = true)
    (hrw : stagedRewriteCrossPlan as p tf = out) :
    OptFlatPathCond.crossWithPlanFlat as p tf = out := by
  dsimp only [OptFlatPathCond.crossWithPlanFlat, stagedValidateCrossPlan,
    stagedRewriteCrossPlan] at hv hrw ⊢
  rw [hv]; exact hrw

theorem crossWithPlanFlat_eq_false {as : List Ty} {rs : List Ty}
    {p : CondThreadOpt.CrossPlan} {tf : TFlat rs}
    (hv : stagedValidateCrossPlan as p tf = false) :
    OptFlatPathCond.crossWithPlanFlat as p tf = tf := by
  dsimp only [OptFlatPathCond.crossWithPlanFlat, stagedValidateCrossPlan] at hv ⊢
  rw [hv]; rfl

theorem crossOptOnceFlat_eq {as : List Ty} {rs : List Ty}
    {tf out : TFlat rs} {p : CondThreadOpt.CrossPlan}
    (hp : CondThreadOpt.planCrossOpt as tf = p)
    (hc : OptFlatPathCond.crossWithPlanFlat as p tf = out) :
    OptFlatPathCond.crossOptOnceFlat as tf = out := by
  dsimp only [OptFlatPathCond.crossOptOnceFlat]
  rw [hp]; exact hc

theorem pathCondOptFlat_eq_group {as : List Ty} {rs : List Ty}
    {tf mid out : TFlat rs}
    (hg : CondThreadOpt.tflatHasGroup tf = true)
    (h1 : OptFlatPathCond.crossOptOnceFlat as tf = mid)
    (h2 : OptFlatPathCond.crossOptOnceFlat as mid = out) :
    pathCondOptFlat as tf = out := by
  dsimp only [pathCondOptFlat, OptFlatPathCond.pathCondOptFlat]
  rw [hg, h1]; exact h2

theorem pathCondOptFlat_eq_leaf {as : List Ty} {rs : List Ty}
    {tf out : TFlat rs}
    (hg : CondThreadOpt.tflatHasGroup tf = false)
    (hc : OptFlatPathCond.pathCondCoreFlat as tf = out) :
    pathCondOptFlat as tf = out := by
  dsimp only [pathCondOptFlat, OptFlatPathCond.pathCondOptFlat]
  rw [hg]; exact hc

theorem pathCondOptFlatWith_eq_group {as : List Ty} {rs : List Ty}
    {p1 p2 : CondThreadOpt.CrossPlan} {tf mid out : TFlat rs}
    (hg : CondThreadOpt.tflatHasGroup tf = true)
    (h1 : OptFlatPathCond.crossWithPlanFlat as p1 tf = mid)
    (h2 : OptFlatPathCond.crossWithPlanFlat as p2 mid = out) :
    OptFlatPathCond.pathCondOptFlatWith (some (p1, p2)) as tf = out := by
  dsimp only [OptFlatPathCond.pathCondOptFlatWith]
  rw [hg, h1]; exact h2

theorem pathCondOptFlatWith_eq_leaf {as : List Ty} {rs : List Ty}
    {p1 p2 : CondThreadOpt.CrossPlan} {tf out : TFlat rs}
    (hg : CondThreadOpt.tflatHasGroup tf = false)
    (hc : OptFlatPathCond.pathCondCoreFlat as tf = out) :
    OptFlatPathCond.pathCondOptFlatWith (some (p1, p2)) as tf = out := by
  dsimp only [OptFlatPathCond.pathCondOptFlatWith]
  rw [hg]; exact hc

theorem condThreadPassFlat_eq_true {as : List Ty} {rs : List Ty}
    {tf tf1 out : TFlat rs}
    (h1 : stagedCondThreadOnce1 as tf = (tf1, true))
    (h2 : stagedCondThreadOnce2 as tf1 = out) :
    condThreadPassFlat as tf = out := by
  dsimp only [condThreadPassFlat, OptFlatBranch.condThreadPassFlat,
    stagedCondThreadOnce1, stagedCondThreadOnce2] at h1 h2 ⊢
  rw [h1]; exact h2

theorem condThreadPassFlat_eq_false {as : List Ty} {rs : List Ty}
    {tf tf1 : TFlat rs}
    (h1 : stagedCondThreadOnce1 as tf = (tf1, false)) :
    condThreadPassFlat as tf = tf1 := by
  dsimp only [condThreadPassFlat, OptFlatBranch.condThreadPassFlat,
    stagedCondThreadOnce1] at h1 ⊢
  rw [h1]; rfl

theorem stagedTailDup_eq {as rs : List Ty} {t5b t5c0 t5c : TFlat rs}
    (hc0 : dcePFlatCfg OptConfig.o2 as (OptFlatValue.foldFlat as t5b) = t5c0)
    (hc : stagedTailDupOnly as t5c0 = t5c) :
    stagedTailDup as t5b = t5c := by
  dsimp only [stagedTailDup, stagedTailDupOnly] at hc ⊢
  rw [hc0]; exact hc

theorem midStage_m5d_eq {as rs : List Ty} {t5c t5d0 t5d : TFlat rs}
    (hd0 : OptFlatMem.memLoadFlat as (OptFlatValue.gvnFlat as t5c) = t5d0)
    (hd : OptFlatValue.foldFlat as (OptFlatLoop.licmPureFlat as t5d0) = t5d) :
    OptFlatValue.foldFlat as (OptFlatLoop.licmPureFlat as
      (OptFlatMem.memLoadFlat as (OptFlatValue.gvnFlat as t5c))) = t5d := by
  rw [hd0]; exact hd

theorem midStage_m5_clean_eq {as rs : List Ty} {t5e t5f t5 : TFlat rs}
    (hf : stagedDceO2 as (OptFlatValue.foldFlat as t5e) = t5f)
    (hm : mergeRetsFlat t5f = t5) :
    mergeRetsFlat (stagedDceO2 as (OptFlatValue.foldFlat as t5e)) = t5 := by
  rw [hf]; exact hm

theorem midStage_m5_short_eq {as rs : List Ty} {t5b t5c t5f t5 : TFlat rs}
    (hc : stagedTailDup as t5b = t5c)
    (hf : lateTailCleanFlat as t5c = t5f)
    (hm : mergeRetsFlat t5f = t5) :
    mergeRetsFlat (lateTailCleanFlat as (stagedTailDup as t5b)) = t5 := by
  rw [hc, hf]; exact hm

theorem midStage_m5_short_plans_eq
    {p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan)}
    {as rs : List Ty} {t5b t5c t5f t5 : TFlat rs}
    (hc : stagedTailDup as t5b = t5c)
    (hf : lateTailCleanFlatWith p34? as t5c = t5f)
    (hm : mergeRetsFlat t5f = t5) :
    mergeRetsFlat (lateTailCleanFlatWith p34? as (stagedTailDup as t5b)) = t5 := by
  rw [hc, hf]; exact hm

/-! ## 4. Top-Level Staged `earlyOptFlat`, `midStageFlat`, & `compileModuleFlat` Bridges -/

private theorem hasAnyGroup_of_tflatLoops_pos {rs : List Ty} :
    ∀ (tf : TFlat rs), 0 < tflatLoops tf → hasAnyGroup tf = true
  | .let_ _ k, h | .roAddr _ k, h | .load _ _ k, h | .store _ _ k, h | .call _ _ _ k _, h
  | .callTable _ _ _ _ k, h =>
    hasAnyGroup_of_tflatLoops_pos k h
  | .stackalloc _ _ _ body k, h => by
    dsimp only [tflatLoops] at h
    dsimp only [hasAnyGroup]
    by_cases hb : 0 < tflatLoops body
    · rw [hasAnyGroup_of_tflatLoops_pos body hb]; rfl
    · have hk : 0 < tflatLoops k := by omega
      rw [hasAnyGroup_of_tflatLoops_pos k hk, Bool.or_true]
  | .jnz _ t e, h => by
    dsimp only [tflatLoops] at h
    dsimp only [hasAnyGroup]
    by_cases ht : 0 < tflatLoops t
    · rw [hasAnyGroup_of_tflatLoops_pos t ht]; rfl
    · have he : 0 < tflatLoops e := by omega
      rw [hasAnyGroup_of_tflatLoops_pos e he, Bool.or_true]
  | .group .., _ => rfl
  | .jump _ _, h | .ret _, h | .exit _ _, h | .hlt, h => nomatch h

/-- Decompose `earlyOptFlat f` into two kernel-checkable pass stages (`t0` and `t1`). -/
theorem earlyOptFlat_eq {f : TFlatFn} {t0 t1 : TFlat f.rs}
    (h0 : OptFlatValue.foldFlat f.as (OptFlatValue.copyFlat f.as
      (OptFlatValue.gvnFlat f.as (OptFlatValue.copyFlat f.as
        (OptFlatValue.canonFlat f.as (OptFlatValue.foldFlat f.as f.body))))) = t0)
    (h1 : stagedEarlyTail f.as t0 = t1) :
    earlyOptFlat f = ⟨f.name, f.as, f.rs, t1⟩ := by
  dsimp only [earlyOptFlat, earlyOptFlatWith]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.false_or]
  rw [h0]
  exact congrArg (TFlatFn.mk f.name f.as f.rs) h1

/-- Decompose `midStageFlat lt ef` into staged per-pass equalities when `lateTailCleanFlat`
runs with post-`gvn` `pathCondOptFlat` (`tflatLoops t5c > 0 && tflatSize t5c ≥ 400`). -/
theorem midStageFlat_eq_clean_path {lt : LegalTarget} {ef : TFlatFn}
    {t0 t1 t2a t2b t2 t3a t3b t3 t4a t4 t5a t5b t5c t5d t5e t5 : TFlat (lt.legalSig ef.rs)}
    (h0 : legalFlat lt (as := ef.as) ef.body = t0)
    (h1 : OptFlatValue.copyFlat (lt.legalSig ef.as) (OptFlatMem.divConstFlat (lt.legalSig ef.as)
      (OptFlatValue.canonFlat (lt.legalSig ef.as)
        (OptFlatValue.foldFlat (lt.legalSig ef.as) t0))) = t1)
    (h2a : stagedMemLoadGather (lt.legalSig ef.as) t1 = t2a)
    (h2b : OptFlatValue.gvnFlat (lt.legalSig ef.as) t2a = t2b)
    (h2 : OptFlatValue.foldFlat (lt.legalSig ef.as)
      (OptFlatMem.assumeBitsFlat (lt.legalSig ef.as) t2b) = t2)
    (h3a : OptFlatValue.foldFlat (lt.legalSig ef.as)
      (OptFlatCfg.deadLoadElimFlat (lt.legalSig ef.as)
        (assumeElimFlat (simplifyGroupFastFlat (lt.legalSig ef.as)
          (OptFlatCfg.ifOptFlat true (lt.legalSig ef.as) t2)))) = t3a)
    (h3b : stagedCopyWidenAddrRange lt (lt.legalSig ef.as) t3a = t3b)
    (h3 : OptFlatValue.gvnFlat (lt.legalSig ef.as) t3b = t3)
    (h4a : stagedLicmDce (lt.legalSig ef.as) t3 = t4a)
    (h4 : stagedLoopRot (lt.legalSig ef.as) t4a = t4)
    (h5a : pathCondOptFlat (lt.legalSig ef.as) t4 = t5a)
    (h5b : condThreadPassFlat (lt.legalSig ef.as) t5a = t5b)
    (h5c : stagedTailDup (lt.legalSig ef.as) t5b = t5c)
    (hg : (tflatLoops t5c > 0 || tflatSize t5c ≥ 32) = true)
    (hp : (tflatLoops t5c > 0 && tflatSize t5c ≥ 400) = true)
    (h5d : OptFlatValue.foldFlat (lt.legalSig ef.as) (OptFlatLoop.licmPureFlat (lt.legalSig ef.as)
      (OptFlatMem.memLoadFlat (lt.legalSig ef.as)
        (OptFlatValue.gvnFlat (lt.legalSig ef.as) t5c))) = t5d)
    (h5e : pathCondOptFlat (lt.legalSig ef.as) t5d = t5e)
    (h5 : mergeRetsFlat (stagedDceO2 (lt.legalSig ef.as)
      (OptFlatValue.foldFlat (lt.legalSig ef.as) t5e)) = t5) :
    midStageFlat lt ef = ⟨ef.name, lt.legalSig ef.as, lt.legalSig ef.rs, t5⟩ := by
  have hgrp : hasAnyGroup t5c = true :=
    hasAnyGroup_of_tflatLoops_pos t5c (of_decide_eq_true (Bool.and_eq_true_iff.mp hp).1)
  dsimp only [midStageFlat, midStageFlatCore, condThreadLateOptFlatWith, condThreadLateOptFlat,
    OptFlatPathCond.pathCondOptFlatWith]
  dsimp only [stagedMemLoadGather, stagedCopyWidenAddrRange, stagedLicmDce, stagedLoopRot,
    stagedTailDup, stagedDceO2, OptConfig.o2] at h2a h3b h4a h4 h5c h5
  dsimp only [pathCondOptFlat] at h5a h5e
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.false_or,
    decide_eq_true_eq, h0, h1, h2a, h2b, h2, h3a, h3b, h3, h4a, h4, h5a, h5b]
  have h5c' : (if hasAnyGroup (dcePFlatCfg {} (lt.legalSig ef.as)
      (OptFlatValue.foldFlat (lt.legalSig ef.as) t5b)) = true then
    tailDupFlat (lt.legalSig ef.as) (dcePFlatCfg {} (lt.legalSig ef.as)
      (OptFlatValue.foldFlat (lt.legalSig ef.as) t5b))
    else dcePFlatCfg {} (lt.legalSig ef.as)
      (OptFlatValue.foldFlat (lt.legalSig ef.as) t5b)) = t5c := h5c
  rw [h5c']
  dsimp only [lateTailCleanFlatWithCfg, OptFlatPathCond.pathCondOptFlatWith]
  simp only [hg, hp, hgrp, Bool.not_true, Bool.false_eq_true, Bool.true_and, Bool.and_false,
    Bool.false_or, ↓reduceIte, h5d, h5e]
  exact congrArg (TFlatFn.mk ef.name (lt.legalSig ef.as) (lt.legalSig ef.rs)) h5

/-- Decompose `midStageFlat lt ef` into 13 kernel-checkable per-pass equalities (when post-`gvn`
`pathCondOptFlat` is not triggered). -/
theorem midStageFlat_eq {lt : LegalTarget} {ef : TFlatFn}
    {t0 t1 t2a t2b t2 t3a t3b t3 t4a t4 t5a t5b t5 : TFlat (lt.legalSig ef.rs)}
    (h0 : legalFlat lt (as := ef.as) ef.body = t0)
    (h1 : OptFlatValue.copyFlat (lt.legalSig ef.as) (OptFlatMem.divConstFlat (lt.legalSig ef.as)
      (OptFlatValue.canonFlat (lt.legalSig ef.as)
        (OptFlatValue.foldFlat (lt.legalSig ef.as) t0))) = t1)
    (h2a : stagedMemLoadGather (lt.legalSig ef.as) t1 = t2a)
    (h2b : OptFlatValue.gvnFlat (lt.legalSig ef.as) t2a = t2b)
    (h2 : OptFlatValue.foldFlat (lt.legalSig ef.as)
      (OptFlatMem.assumeBitsFlat (lt.legalSig ef.as) t2b) = t2)
    (h3a : OptFlatValue.foldFlat (lt.legalSig ef.as)
      (OptFlatCfg.deadLoadElimFlat (lt.legalSig ef.as)
        (assumeElimFlat (simplifyGroupFastFlat (lt.legalSig ef.as)
          (OptFlatCfg.ifOptFlat true (lt.legalSig ef.as) t2)))) = t3a)
    (h3b : stagedCopyWidenAddrRange lt (lt.legalSig ef.as) t3a = t3b)
    (h3 : OptFlatValue.gvnFlat (lt.legalSig ef.as) t3b = t3)
    (h4a : stagedLicmDce (lt.legalSig ef.as) t3 = t4a)
    (h4 : stagedLoopRot (lt.legalSig ef.as) t4a = t4)
    (h5a : pathCondOptFlat (lt.legalSig ef.as) t4 = t5a)
    (h5b : condThreadPassFlat (lt.legalSig ef.as) t5a = t5b)
    (h5 : mergeRetsFlat (lateTailCleanFlat (lt.legalSig ef.as)
      (stagedTailDup (lt.legalSig ef.as) t5b)) = t5) :
    midStageFlat lt ef = ⟨ef.name, lt.legalSig ef.as, lt.legalSig ef.rs, t5⟩ := by
  dsimp only [midStageFlat, midStageFlatCore, condThreadLateOptFlatWith, condThreadLateOptFlat,
    OptFlatPathCond.pathCondOptFlatWith]
  dsimp only [stagedMemLoadGather, stagedCopyWidenAddrRange, stagedLicmDce, stagedLoopRot,
    stagedTailDup, lateTailCleanFlat, lateTailCleanFlatWith, OptFlatPathCond.pathCondOptFlatWith,
    OptConfig.o2] at h2a h3b h4a h4 h5
  dsimp only [pathCondOptFlat] at h5a
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.false_or,
    decide_eq_true_eq, h0, h1, h2a, h2b, h2, h3a, h3b, h3, h4a, h4, h5a, h5b]
  exact congrArg (TFlatFn.mk ef.name (lt.legalSig ef.as) (lt.legalSig ef.rs)) h5

/-- Lift `midStageFlat lt ef = mf` to `midStageFlatWith lt crossData ef = mf` when
`decodeCrossPlans` returns `none` (including `crossData = []`). -/
theorem midStageFlatWith_eq_none {lt : LegalTarget} {crossData : List Nat} {ef mf : TFlatFn}
    (hdec : CondThreadOpt.decodeCrossPlans crossData = none)
    (hmf : midStageFlat lt ef = mf) :
    midStageFlatWith lt crossData ef = mf := by
  dsimp only [midStageFlatWith, midStageFlatWithCfg, midStageFlat] at hmf ⊢
  simp only [Bool.not_true, Bool.false_or]
  split
  · exact hmf
  · simp [hdec, hmf]

/-- Decompose `midStageFlatWith lt crossData ef` into staged per-pass equalities using decoded
precomputed `(p1, p2, some (p3, p4))` plans when post-`gvn` `pathCondOptFlatWith` is triggered. -/
theorem midStageFlatWith_eq_plans_clean {lt : LegalTarget} {crossData : List Nat} {ef : TFlatFn}
    {p1 p2 p3 p4 : CondThreadOpt.CrossPlan}
    {t0 t1 t2a t2b t2 t3a t3b t3 t4a t4 t5a t5b t5c t5d t5e t5 : TFlat (lt.legalSig ef.rs)}
    (hdec : CondThreadOpt.decodeCrossPlans crossData = some (p1, p2, some (p3, p4)))
    (h0 : legalFlat lt (as := ef.as) ef.body = t0)
    (h1 : OptFlatValue.copyFlat (lt.legalSig ef.as) (OptFlatMem.divConstFlat (lt.legalSig ef.as)
      (OptFlatValue.canonFlat (lt.legalSig ef.as)
        (OptFlatValue.foldFlat (lt.legalSig ef.as) t0))) = t1)
    (h2a : stagedMemLoadGather (lt.legalSig ef.as) t1 = t2a)
    (h2b : OptFlatValue.gvnFlat (lt.legalSig ef.as) t2a = t2b)
    (h2 : OptFlatValue.foldFlat (lt.legalSig ef.as)
      (OptFlatMem.assumeBitsFlat (lt.legalSig ef.as) t2b) = t2)
    (h3a : OptFlatValue.foldFlat (lt.legalSig ef.as)
      (OptFlatCfg.deadLoadElimFlat (lt.legalSig ef.as)
        (assumeElimFlat (simplifyGroupFastFlat (lt.legalSig ef.as)
          (OptFlatCfg.ifOptFlat true (lt.legalSig ef.as) t2)))) = t3a)
    (h3b : stagedCopyWidenAddrRange lt (lt.legalSig ef.as) t3a = t3b)
    (h3 : OptFlatValue.gvnFlat (lt.legalSig ef.as) t3b = t3)
    (h4a : stagedLicmDce (lt.legalSig ef.as) t3 = t4a)
    (h4 : stagedLoopRot (lt.legalSig ef.as) t4a = t4)
    (h5a : OptFlatPathCond.pathCondOptFlatWith (some (p1, p2)) (lt.legalSig ef.as) t4 = t5a)
    (h5b : condThreadPassFlat (lt.legalSig ef.as) t5a = t5b)
    (h5c : stagedTailDup (lt.legalSig ef.as) t5b = t5c)
    (hg : (tflatLoops t5c > 0 || tflatSize t5c ≥ 32) = true)
    (hp : (tflatLoops t5c > 0 && tflatSize t5c ≥ 400) = true)
    (h5d : OptFlatValue.foldFlat (lt.legalSig ef.as) (OptFlatLoop.licmPureFlat (lt.legalSig ef.as)
      (OptFlatMem.memLoadFlat (lt.legalSig ef.as)
        (OptFlatValue.gvnFlat (lt.legalSig ef.as) t5c))) = t5d)
    (h5e : OptFlatPathCond.pathCondOptFlatWith (some (p3, p4)) (lt.legalSig ef.as) t5d = t5e)
    (h5 : mergeRetsFlat (stagedDceO2 (lt.legalSig ef.as)
      (OptFlatValue.foldFlat (lt.legalSig ef.as) t5e)) = t5) :
    midStageFlatWith lt crossData ef = ⟨ef.name, lt.legalSig ef.as, lt.legalSig ef.rs, t5⟩ := by
  have hgrp : hasAnyGroup t5c = true :=
    hasAnyGroup_of_tflatLoops_pos t5c (of_decide_eq_true (Bool.and_eq_true_iff.mp hp).1)
  dsimp only [midStageFlatWith, midStageFlatWithCfg]
  cases hcdEmpty : crossData.isEmpty
  · simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hdec]
    dsimp only [midStageFlatCore, condThreadLateOptFlatWith]
    dsimp only [stagedMemLoadGather, stagedCopyWidenAddrRange, stagedLicmDce, stagedLoopRot,
      stagedTailDup, stagedDceO2, OptConfig.o2] at h2a h3b h4a h4 h5c h5
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.false_or,
      decide_eq_true_eq, h0, h1, h2a, h2b, h2, h3a, h3b, h3, h4a, h4, h5a, h5b]
    have h5c' : (if hasAnyGroup (dcePFlatCfg {} (lt.legalSig ef.as)
        (OptFlatValue.foldFlat (lt.legalSig ef.as) t5b)) = true then
      tailDupFlat (lt.legalSig ef.as) (dcePFlatCfg {} (lt.legalSig ef.as)
        (OptFlatValue.foldFlat (lt.legalSig ef.as) t5b))
      else dcePFlatCfg {} (lt.legalSig ef.as)
        (OptFlatValue.foldFlat (lt.legalSig ef.as) t5b)) = t5c := h5c
    rw [h5c']
    dsimp only [lateTailCleanFlatWithCfg]
    simp only [hg, hp, hgrp, Bool.not_true, Bool.false_eq_true, Bool.true_and, Bool.and_false,
      Bool.false_or, ↓reduceIte, h5d, h5e]
    exact congrArg (TFlatFn.mk ef.name (lt.legalSig ef.as) (lt.legalSig ef.rs)) h5
  · exfalso
    rw [List.isEmpty_iff] at hcdEmpty
    subst hcdEmpty
    simp [CondThreadOpt.decodeCrossPlans] at hdec

/-- Decompose `midStageFlatWith lt crossData ef` into staged per-pass equalities using decoded
precomputed `(p1, p2, p34?)` plans (when post-`gvn` `pathCondOptFlatWith` is not triggered). -/
theorem midStageFlatWith_eq_plans {lt : LegalTarget} {crossData : List Nat} {ef : TFlatFn}
    {p1 p2 : CondThreadOpt.CrossPlan}
    (p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    {t0 t1 t2a t2b t2 t3a t3b t3 t4a t4 t5a t5b t5 : TFlat (lt.legalSig ef.rs)}
    (hdec : CondThreadOpt.decodeCrossPlans crossData = some (p1, p2, p34?))
    (h0 : legalFlat lt (as := ef.as) ef.body = t0)
    (h1 : OptFlatValue.copyFlat (lt.legalSig ef.as) (OptFlatMem.divConstFlat (lt.legalSig ef.as)
      (OptFlatValue.canonFlat (lt.legalSig ef.as)
        (OptFlatValue.foldFlat (lt.legalSig ef.as) t0))) = t1)
    (h2a : stagedMemLoadGather (lt.legalSig ef.as) t1 = t2a)
    (h2b : OptFlatValue.gvnFlat (lt.legalSig ef.as) t2a = t2b)
    (h2 : OptFlatValue.foldFlat (lt.legalSig ef.as)
      (OptFlatMem.assumeBitsFlat (lt.legalSig ef.as) t2b) = t2)
    (h3a : OptFlatValue.foldFlat (lt.legalSig ef.as)
      (OptFlatCfg.deadLoadElimFlat (lt.legalSig ef.as)
        (assumeElimFlat (simplifyGroupFastFlat (lt.legalSig ef.as)
          (OptFlatCfg.ifOptFlat true (lt.legalSig ef.as) t2)))) = t3a)
    (h3b : stagedCopyWidenAddrRange lt (lt.legalSig ef.as) t3a = t3b)
    (h3 : OptFlatValue.gvnFlat (lt.legalSig ef.as) t3b = t3)
    (h4a : stagedLicmDce (lt.legalSig ef.as) t3 = t4a)
    (h4 : stagedLoopRot (lt.legalSig ef.as) t4a = t4)
    (h5a : OptFlatPathCond.pathCondOptFlatWith (some (p1, p2)) (lt.legalSig ef.as) t4 = t5a)
    (h5b : condThreadPassFlat (lt.legalSig ef.as) t5a = t5b)
    (h5 : mergeRetsFlat (lateTailCleanFlatWith p34? (lt.legalSig ef.as)
      (stagedTailDup (lt.legalSig ef.as) t5b)) = t5) :
    midStageFlatWith lt crossData ef = ⟨ef.name, lt.legalSig ef.as, lt.legalSig ef.rs, t5⟩ := by
  dsimp only [midStageFlatWith, midStageFlatWithCfg]
  cases hcdEmpty : crossData.isEmpty
  · simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hdec]
    dsimp only [midStageFlatCore, condThreadLateOptFlatWith]
    dsimp only [stagedMemLoadGather, stagedCopyWidenAddrRange, stagedLicmDce, stagedLoopRot,
      stagedTailDup, lateTailCleanFlatWith, OptConfig.o2] at h2a h3b h4a h4 h5
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.false_or,
      decide_eq_true_eq, h0, h1, h2a, h2b, h2, h3a, h3b, h3, h4a, h4, h5a, h5b]
    exact congrArg (TFlatFn.mk ef.name (lt.legalSig ef.as) (lt.legalSig ef.rs)) h5
  · exfalso
    rw [List.isEmpty_iff] at hcdEmpty
    subst hcdEmpty
    simp [CondThreadOpt.decodeCrossPlans] at hdec

/-- Sub-stage `lowerFlatFnPost` into `Rega.lowerFlatFn` and `I.postPair` so Arm64 pair-peephole
reduction runs in an isolated kernel WHNF arena after `Rega.lowerFlatFn` finishes. -/
theorem lowerFlatFnPost_eq {I : Isa} {h : I.Hints} {ext : Rega.Ext} {mf : TFlatFn}
    {raw code : List I.Directive}
    (h0 : Rega.lowerFlatFn I h ext mf = .ok raw)
    (hp : I.postPair raw = code) :
    lowerFlatFnPost I h ext mf = .ok code := by
  dsimp only [lowerFlatFnPost]
  rw [h0]
  exact congrArg Except.ok hp

/-! ## 3. Sub-Staged `BlockLayout.layoutDirs` & `planOrderAndFlips` Bridges -/

section BlockLayoutStaged

open BlockLayout

/-- Reconstruct `planOrderAndFlips` from isolated per-stage kernel equalities so dominator, loop,
cold-mask, edge, chain-merge, predecessor, linearization, and flip-mask reductions each run in
their own kernel WHNF arena. -/
theorem planOrderAndFlips_staged {D C : Type} (ops : LayoutOps D C) (bs : Array (RawBlock D C))
    {lmap : List (Sym × Nat)} {cfg : Array (List Nat) × Array (List Nat)} {reach : BlockMask}
    {dom : Array BlockMask} {loops : Array BlockMask × Array Nat × Array Int}
    {cold : BlockMask} {sortedEdges : List WeightedEdge}
    {cm : Array Nat × Array Nat × Array Nat × BlockMask}
    {cp : List Nat × BlockMask × BlockMask × Array BlockMask × Array BlockMask}
    {order : List Nat} {flipMask : BlockMask}
    (h_n : decide (bs.size ≤ 2) = false)
    (h_lmap : buildLabelMap bs = lmap)
    (h_cfg : buildCfg bs lmap = cfg)
    (h_reach : computeReachMask bs.size cfg.1 = reach)
    (h_dom : computeDoms bs.size reach cfg.2 = dom)
    (h_loops : computeLoops bs.size reach cfg.1 cfg.2 dom = loops)
    (h_cold : planOrderCold ops bs cfg.1 loops.2.1 = cold)
    (h_edges :
      planOrderEdges ops bs lmap cfg.1 cfg.2 dom loops.1 loops.2.1 loops.2.2 cold = sortedEdges)
    (h_merge :
      planOrderChainMerge bs cfg.2 dom loops.1 loops.2.1 loops.2.2 cold sortedEdges = cm)
    (h_preds : planOrderChainPreds bs cfg.1 dom cold cm.1 cm.2.2.1 cm.2.2.2 = cp)
    (h_pick : planOrderPick bs cfg.1 loops.1 loops.2.2 cm.1 cm.2.1 cm.2.2.1 cp.1 cp.2.1 cp.2.2.1
      cp.2.2.2.1 cp.2.2.2.2 = order)
    (h_flip :
      computeFlipMask bs lmap dom loops.1 loops.2.1 loops.2.2 cold order 0 = flipMask) :
    planOrderAndFlips ops bs = (order, flipMask) := by
  subst h_flip h_pick h_preds h_merge h_edges h_cold h_loops h_dom h_reach h_cfg h_lmap
  dsimp only [planOrderAndFlips, planOrderCold, planOrderEdges, planOrderChainMerge,
    planOrderChainPreds, planOrderPick]
  have hgt : ¬ bs.size ≤ 2 := of_decide_eq_false h_n
  simp only [hgt, ↓reduceIte]; rfl

/-- Reconstruct `BlockLayout.layoutDirs` from isolated per-pass kernel equalities covering
relocatability, label collection, block parsing, validation, staged `planOrderAndFlips`,
permutation check, and final block emission. -/
theorem layoutDirs_staged {D C : Type} (ops : LayoutOps D C) (dirs : List D)
    {d0 : D} {rest : List D} {fn : Sym} {defined : List Sym}
    {rawBlocks blocksList : List (RawBlock D C)} {bs : Array (RawBlock D C)}
    {order : List Nat} {flipMask : BlockMask} {out : List D}
    (h_len : decide (dirs.length ≥ 2 ^ 30) = false)
    (h_head : dirs = d0 :: rest)
    (h_lbl : ops.labelOf? d0 = some fn)
    (h_rel : dirs.all ops.isRelocatable = true)
    (h_def : collectLabels ops dirs = defined)
    (h_nd : symsNodup defined = true)
    (h_rb : parseBlocksAux ops defined [] [] [] dirs = rawBlocks)
    (h_rblen : decide (rawBlocks.length ≤ 2) = false)
    (h_bl : assignSynLabels fn (freshLabelBase fn defined) 0 rawBlocks = blocksList)
    (h_sf : synLabelsFresh defined blocksList = true)
    (h_bs : blocksList.toArray = bs)
    (h_tv : blocksTermsValid bs = true)
    (h_ord : planOrderAndFlips ops bs = (order, flipMask))
    (h_chk : checkPerm ops bs order = true)
    (h_emit : emitPerm ops bs order flipMask = out) :
    layoutDirs ops dirs = out := by
  have hlt : ¬ dirs.length ≥ 2 ^ 30 := of_decide_eq_false h_len
  have hrbt : ¬ rawBlocks.length ≤ 2 := of_decide_eq_false h_rblen
  subst h_emit h_bs h_bl h_rb h_def h_head
  dsimp only [layoutDirs]
  simp only [hlt, ↓reduceIte, h_lbl, h_rel, Bool.not_true, Bool.false_eq_true, h_nd, hrbt, h_sf,
    h_tv, h_ord, h_chk]

private theorem parseBlocksAux_step_cons {D C : Type} (ops : LayoutOps D C) (defined : List Sym)
    (curLbls : List Sym) (curBody : List D) (acc : List (RawBlock D C))
    (d : D) (rest : List D) :
    parseBlocksAux ops defined curLbls curBody acc (d :: rest) =
      let st := parseBlocksStep ops defined curLbls curBody acc d rest
      parseBlocksAux ops defined st.1 st.2.1 st.2.2.1 st.2.2.2 := by
  dsimp only [parseBlocksStep]
  rw [parseBlocksAux.eq_def ops defined curLbls curBody acc (d :: rest)]
  dsimp only
  cases h1 : ops.labelOf? d with
  | some l =>
    by_cases hcb : curBody.isEmpty <;>
      simp only [hcb, ↓reduceIte, Bool.false_eq_true] <;> rfl
  | none =>
    cases h2 : localJmpOf? ops defined d with
    | some tgt => rfl
    | none =>
      cases h3 : localCondOf? ops defined d with
      | none =>
        by_cases hnf : ops.isNoFall d <;>
          simp only [hnf, ↓reduceIte, Bool.false_eq_true] <;> rfl
      | some p =>
        rcases p with ⟨cc, tgt⟩
        cases rest with
        | nil => rfl
        | cons d2 rest2 =>
          cases h4 : localJmpOf? ops defined d2 <;> simp only [h4] <;> rfl

/-- Bridge one bounded `parseBlocksChunk` equality to `BlockLayout.parseBlocksAux`. -/
theorem parseBlocksAux_of_chunk {D C : Type} (ops : LayoutOps D C) (defined : List Sym)
    (n : Nat) (curLbls : List Sym) (curBody : List D) (acc : List (RawBlock D C)) (dirs : List D)
    (ls' : List Sym) (body' : List D) (acc' : List (RawBlock D C)) (rest' : List D)
    (h : parseBlocksChunk ops defined n curLbls curBody acc dirs = (ls', body', acc', rest')) :
    parseBlocksAux ops defined curLbls curBody acc dirs =
      parseBlocksAux ops defined ls' body' acc' rest' := by
  have hAux :
      parseBlocksAux ops defined curLbls curBody acc dirs =
        let st := parseBlocksChunk ops defined n curLbls curBody acc dirs
        parseBlocksAux ops defined st.1 st.2.1 st.2.2.1 st.2.2.2 := by
    clear h
    induction n generalizing curLbls curBody acc dirs with
    | zero => rfl
    | succ n ih =>
      cases dirs with
      | nil => rfl
      | cons d rest =>
        rw [parseBlocksAux_step_cons]
        exact ih _ _ _ _
  rw [hAux, h]

/-! ### Staged `BlockLayout.emitPerm` / `tryPlanDedup` / `emitPermDedup` Helpers -/

/-- Structural `O(n)` builder avoiding `Array.ofFn`'s `Nat.brecOn` kernel recursion. -/
@[expose] def ofFnFastAux {α : Type} (n : Nat) (f : Fin n → α) :
    (k : Nat) → (hk : k ≤ n) → List α → List α
  | 0, _, acc => acc
  | k + 1, hk, acc => ofFnFastAux n f k (Nat.le_of_succ_le hk) (f ⟨k, hk⟩ :: acc)

/-- Structural `Array.ofFn` equivalent for fast kernel `Eq.refl` staging. -/
@[expose] def ofFnFast {α : Type} {n : Nat} (f : Fin n → α) : Array α :=
  Array.mk (ofFnFastAux n f n (Nat.le_refl n) [])

private theorem ofFnFastAux_length {α : Type} (n : Nat) (f : Fin n → α) :
    ∀ (k : Nat) (hk : k ≤ n) (acc : List α),
      (ofFnFastAux n f k hk acc).length = k + acc.length
  | 0, _, acc => by simp [ofFnFastAux]
  | k + 1, hk, acc => by
    simp only [ofFnFastAux, ofFnFastAux_length n f k (Nat.le_of_succ_le hk), List.length_cons]
    omega

private theorem ofFnFastAux_getElem {α : Type} (n : Nat) (f : Fin n → α) :
    ∀ (k : Nat) (hk : k ≤ n) (acc : List α) (i : Nat) (hi : i < k + acc.length),
      (ofFnFastAux n f k hk acc)[i]'(by rw [ofFnFastAux_length]; exact hi) =
        if hik : i < k then f ⟨i, Nat.lt_of_lt_of_le hik hk⟩
        else acc[i - k]'(by omega)
  | 0, _, acc, i, hi => by simp [ofFnFastAux]
  | k + 1, hk, acc, i, hi => by
    simp only [ofFnFastAux]
    rw [ofFnFastAux_getElem n f k (Nat.le_of_succ_le hk) (f ⟨k, hk⟩ :: acc) i (by simp; omega)]
    by_cases hik : i < k
    · have hik' : i < k + 1 := Nat.lt_succ_of_lt hik
      simp only [hik, hik', ↓reduceDIte]
    · by_cases heq : i = k
      · subst heq
        simp [Nat.lt_irrefl]
      · have hik' : ¬ i < k + 1 := by omega
        have hsub : i - k = (i - (k + 1)) + 1 := by omega
        simp [hik, hik', hsub]

private theorem array_ofFn_eq_fast {α : Type} {n : Nat} (f : Fin n → α) :
    Array.ofFn f = ofFnFast f := by
  apply Array.ext
  · simp [ofFnFast, ofFnFastAux_length]
  · intro i hi1 hi2
    have hi : i < n := by simpa [Array.size_ofFn] using hi1
    rw [Array.getElem_ofFn]
    have h := ofFnFastAux_getElem n f n (Nat.le_refl n) [] i (by simpa using hi)
    simp only [hi, ↓reduceDIte] at h
    exact h.symm

/-- Structural `isCallContArr` builder for staged `tryPlanDedup`. -/
@[expose] def dedupIsCallContFast {D C : Type} (ops : LayoutOps D C) (bs : Array (RawBlock D C)) :
    Array Bool :=
  ofFnFast fun (i : Fin bs.size) =>
    let bid := i.1
    if _ : 0 < bid then
      let prev := bs[bid - 1]'(by omega)
      match prev.term with
      | .fallthrough false => blockEndsInCall ops prev
      | _ => false
    else false

/-- Structural `tgtHint` builder for staged `tryPlanDedup`. -/
@[expose] def dedupTgtHintFast {D C : Type} (ops : LayoutOps D C) (bs : Array (RawBlock D C))
    (lmap : List (Sym × Nat)) : Array Nat :=
  let n := bs.size
  ofFnFast fun (i : Fin n) =>
    let bid := i.1
    let b := bs[bid]
    if bid == 0 || b.body.isEmpty then n + 1
    else
      match b.term with
      | .fallthrough true => n
      | .jmp tgt =>
        match lookupBid lmap tgt with
        | some v => if v < n then v else n + 1
        | none => n + 1
      | .fallthrough false =>
        if bid + 1 < n && !blockEndsInCall ops b then bid + 1 else n + 1
      | _ => n + 1

/-- Target-bucket builder factored out of `dedupRound`. -/
@[expose] def dedupBucketsRev (n : Nat) (tgtHint curRep : Array Nat) (curKept : List Nat) :
    Array (List Nat) :=
  curKept.foldl (fun acc bid =>
    if bid == 0 then acc
    else
      let rt := tgtHint[bid]?.getD (n + 1)
      if rt ≤ n then
        let key := if rt < n then curRep[rt]?.getD rt else n
        if hk : key < acc.size then acc.set key (bid :: acc[key]) else acc
      else acc) (Array.replicate (n + 1) [])

/-- One chunk `[start, start + count)` of `dedupRound`'s bucket-grouping fold. -/
@[expose] def dedupStepBucketsChunk {D C : Type} (ops : LayoutOps D C) (decEq : DecidableEq D)
    (bs : Array (RawBlock D C)) (isCallContArr : Array Bool)
    (nextInKept : Array Nat) (bucketsRev : Array (List Nat))
    (start count : Nat) (init : Array Nat × Bool) : Array Nat × Bool :=
  let n := bs.size
  foldRange start count init fun key (sr, ch) =>
    let bktRev := bucketsRev[key]?.getD []
    match bktRev with
    | [] | [_] => (sr, ch)
    | _ =>
      let bkt := bktRev.reverse
      let classes := groupBucketClasses ops decEq bs bkt.length bkt []
      classes.foldl (fun (sr1, ch1) cls =>
        let canon := pickClassCanon isCallContArr nextInKept n key cls
        cls.foldl (fun (sr2, ch2) b =>
          if b != canon && !(isCallContArr[b]?.getD false) && b < sr2.size then
            (sr2.set! b canon, true)
          else (sr2, ch2)) (sr1, ch1)) (sr, ch)

/-- Structural `newRep` composition factored out of `dedupRound`. -/
@[expose] def dedupNewRepFast (n : Nat) (curRep stepRep : Array Nat) : Array Nat :=
  ofFnFast fun (i : Fin n) =>
    let r1 := curRep[i.1]?.getD i.1
    stepRep[r1]?.getD r1

/-- Filter `curKept` to canonical representatives under `newRep`. -/
@[expose] def dedupFilterKept (curKept : List Nat) (newRep : Array Nat) : List Nat :=
  curKept.filter fun b => newRep[b]?.getD b == b

/-- Named `fixIter` step function used by `tryPlanDedup`. -/
@[expose] def dedupFixStep {D C : Type} (ops : LayoutOps D C) (decEq : DecidableEq D)
    (bs : Array (RawBlock D C)) (isCallContArr : Array Bool) (tgtHint : Array Nat) :
    (Array Nat × List Nat × Bool) → (Array Nat × List Nat × Bool) × Bool :=
  fun (r, k, anyM) =>
    let (r', k', ch) := dedupRound ops decEq bs isCallContArr tgtHint r k
    ((r', k', anyM || ch), ch)

/-- Named block-flattening helper for `emitPermDedup`. -/
@[expose] def emitBlocksDedupFlat {D C : Type} (ops : LayoutOps D C) (bs : Array (RawBlock D C))
    (origArr synArr : Array (List Sym)) (usedRefs : List Sym)
    (terms : List (Nat × List D)) : List D :=
  terms.flatMap fun (c, td) => emitOneBlockDedup ops bs origArr synArr usedRefs c td

/-- Named block-flattening helper for non-dedup `emitPerm`. -/
@[expose] def emitBlocksPlainFlat {D C : Type} (ops : LayoutOps D C) (bs : Array (RawBlock D C))
    (usedRefs : List Sym) (terms : List (Nat × List D)) : List D :=
  terms.flatMap fun (bid, td) => emitOneBlock ops bs usedRefs bid td

/-- Structural `origArr` builder factored out of `buildMergedLabelArrays`. -/
@[expose] def dedupOrigArrFast {D C : Type} (bs : Array (RawBlock D C))
    (extras : Array (List Nat)) : Array (List Sym) :=
  ofFnFast fun (i : Fin bs.size) =>
    let c : Nat := i.1
    let ex := if h : c < extras.size then extras[c] else []
    (c :: ex).flatMap fun m => if hm : m < bs.size then bs[m].lbls else []

/-- Structural `synArr` builder factored out of `buildMergedLabelArrays`. -/
@[expose] def dedupSynArrFast {D C : Type} (bs : Array (RawBlock D C))
    (extras : Array (List Nat)) : Array (List Sym) :=
  ofFnFast fun (i : Fin bs.size) =>
    let c : Nat := i.1
    let ex := if h : c < extras.size then extras[c] else []
    (c :: ex).filterMap fun m => if hm : m < bs.size then bs[m].synLbl? else none

/-- Structural `allArr` builder factored out of `buildMergedLabelArrays`. -/
@[expose] def dedupAllArrFast (n : Nat) (origArr synArr : Array (List Sym)) :
    Array (List Sym) :=
  ofFnFast fun (i : Fin n) =>
    (if h : i.1 < origArr.size then origArr[i.1] else []) ++
    (if h : i.1 < synArr.size then synArr[i.1] else [])

/-- Header-only portion of `checkDedup` (all checks except the per-block `checkOneRep` sweep). -/
@[expose] def checkDedupHdr {D C : Type} (ops : LayoutOps D C) (bs : Array (RawBlock D C))
    (rep tgtHint : Array Nat) (keptOrder : List Nat) : Bool :=
  let n := bs.size
  rep.size == n &&
  tgtHint.size == n &&
  keptOrder.head? == some 0 &&
  keptOrder.length == (canonRepsList n rep).length &&
  isKeptPermAux n rep keptOrder (Array.replicate n false) &&
  checkPermAux ops bs keptOrder

private theorem foldRange_add {α : Type} (f : Nat → α → α) :
    ∀ (c1 c2 start : Nat) (acc : α),
      foldRange start (c1 + c2) acc f =
        foldRange (start + c1) c2 (foldRange start c1 acc f) f
  | 0, _, _, _ => by simp [foldRange]
  | c1 + 1, c2, start, acc => by
    rw [Nat.succ_add]
    dsimp only [foldRange]
    rw [foldRange_add f c1 c2 (start + 1) (f start acc), Nat.add_right_comm, Nat.add_assoc]

/-- Chain two adjacent `dedupStepBucketsChunk` intervals. -/
theorem dedupStepBucketsChunk_append {D C : Type} (ops : LayoutOps D C) (decEq : DecidableEq D)
    (bs : Array (RawBlock D C)) (isCallContArr : Array Bool)
    (nextInKept : Array Nat) (bucketsRev : Array (List Nat))
    (start c1 c2 : Nat) (init mid fin : Array Nat × Bool)
    (h1 : dedupStepBucketsChunk ops decEq bs isCallContArr nextInKept bucketsRev
      start c1 init = mid)
    (h2 : dedupStepBucketsChunk ops decEq bs isCallContArr nextInKept bucketsRev
      (start + c1) c2 mid = fin) :
    dedupStepBucketsChunk ops decEq bs isCallContArr nextInKept bucketsRev
      start (c1 + c2) init = fin := by
  dsimp only [dedupStepBucketsChunk] at h1 h2 ⊢
  rw [foldRange_add, h1, h2]

/-- Staged `dedupRound` theorem for an unchanged round (`changed = false`). -/
theorem dedupRound_staged_unchanged {D C : Type} (ops : LayoutOps D C) (decEq : DecidableEq D)
    (bs : Array (RawBlock D C)) (isCallContArr : Array Bool) (tgtHint : Array Nat)
    (curRep : Array Nat) (curKept : List Nat)
    (nextInKept : Array Nat) (bucketsRev : Array (List Nat)) (stepRep : Array Nat)
    (hNxt : buildNextInOrder bs.size curKept (Array.replicate bs.size bs.size) = nextInKept)
    (hBkts : dedupBucketsRev bs.size tgtHint curRep curKept = bucketsRev)
    (hStep : dedupStepBucketsChunk ops decEq bs isCallContArr nextInKept bucketsRev
      0 (bs.size + 1) ((List.range bs.size).toArray, false) = (stepRep, false)) :
    dedupRound ops decEq bs isCallContArr tgtHint curRep curKept =
      (curRep, curKept, false) := by
  subst hNxt hBkts
  dsimp only [dedupRound]
  change (match dedupStepBucketsChunk ops decEq bs isCallContArr
      (buildNextInOrder bs.size curKept (Array.replicate bs.size bs.size))
      (dedupBucketsRev bs.size tgtHint curRep curKept)
      0 (bs.size + 1) ((List.range bs.size).toArray, false) with
    | (stepRep', changed') =>
      if !changed' then (curRep, curKept, false)
      else
        let newRep := Array.ofFn fun (i : Fin bs.size) =>
          let r1 := curRep[i.1]?.getD i.1; stepRep'[r1]?.getD r1
        let newKept := curKept.filter fun b => newRep[b]?.getD b == b
        (newRep, newKept, true)) = (curRep, curKept, false)
  rw [hStep]
  rfl

/-- Staged `dedupRound` theorem for a changing round (`changed = true`). -/
theorem dedupRound_staged_changed {D C : Type} (ops : LayoutOps D C) (decEq : DecidableEq D)
    (bs : Array (RawBlock D C)) (isCallContArr : Array Bool) (tgtHint : Array Nat)
    (curRep : Array Nat) (curKept : List Nat)
    (nextInKept : Array Nat) (bucketsRev : Array (List Nat)) (stepRep newRep : Array Nat)
    (newKept : List Nat)
    (hNxt : buildNextInOrder bs.size curKept (Array.replicate bs.size bs.size) = nextInKept)
    (hBkts : dedupBucketsRev bs.size tgtHint curRep curKept = bucketsRev)
    (hStep : dedupStepBucketsChunk ops decEq bs isCallContArr nextInKept bucketsRev
      0 (bs.size + 1) ((List.range bs.size).toArray, false) = (stepRep, true))
    (hNrep : dedupNewRepFast bs.size curRep stepRep = newRep)
    (hNkept : dedupFilterKept curKept newRep = newKept) :
    dedupRound ops decEq bs isCallContArr tgtHint curRep curKept =
      (newRep, newKept, true) := by
  subst hNxt hBkts
  dsimp only [dedupRound]
  change (match dedupStepBucketsChunk ops decEq bs isCallContArr
      (buildNextInOrder bs.size curKept (Array.replicate bs.size bs.size))
      (dedupBucketsRev bs.size tgtHint curRep curKept)
      0 (bs.size + 1) ((List.range bs.size).toArray, false) with
    | (stepRep', changed') =>
      if !changed' then (curRep, curKept, false)
      else
        let newRep' := Array.ofFn fun (i : Fin bs.size) =>
          let r1 := curRep[i.1]?.getD i.1; stepRep'[r1]?.getD r1
        let newKept' := curKept.filter fun b => newRep'[b]?.getD b == b
        (newRep', newKept', true)) = (newRep, newKept, true)
  rw [hStep]
  dsimp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [array_ofFn_eq_fast]
  change (dedupNewRepFast bs.size curRep stepRep,
    dedupFilterKept curKept (dedupNewRepFast bs.size curRep stepRep), true) =
    (newRep, newKept, true)
  rw [hNrep, hNkept]

/-- Split `(List.range' s (c1 + c2)).all p = true` into two sub-ranges. -/
theorem range'_all_split {p : Nat → Bool} {s c1 c2 : Nat}
    (h1 : (List.range' s c1).all p = true)
    (h2 : (List.range' (s + c1) c2).all p = true) :
    (List.range' s (c1 + c2)).all p = true := by
  have hr : List.range' s (c1 + c2) = List.range' s c1 ++ List.range' (s + c1) c2 := by
    simp
  rw [hr, List.all_append, h1, h2]
  rfl

/-- Assemble `checkDedup = true` from header check and `List.range' 0 bs.size` sweep. -/
theorem checkDedup_staged {D C : Type} (ops : LayoutOps D C) (decEq : DecidableEq D)
    (bs : Array (RawBlock D C)) (rep tgtHint : Array Nat) (keptOrder : List Nat)
    (hHdr : checkDedupHdr ops bs rep tgtHint keptOrder = true)
    (hReps : (List.range' 0 bs.size).all (checkOneRep ops decEq bs rep tgtHint) = true) :
    checkDedup ops decEq bs rep tgtHint keptOrder = true := by
  dsimp only [checkDedup]
  have hR : (List.range bs.size).all (checkOneRep ops decEq bs rep tgtHint) = true := by
    simpa [List.range_eq_range'] using hReps
  change checkDedupHdr ops bs rep tgtHint keptOrder &&
    (List.range bs.size).all (checkOneRep ops decEq bs rep tgtHint) = true
  rw [hHdr, hR]
  rfl

/-- Assemble `tryPlanDedup = some (finalRep, finalKept)` via staged rounds. -/
theorem tryPlanDedup_staged_some {D C : Type} (ops : LayoutOps D C) (decEq : DecidableEq D)
    (bs : Array (RawBlock D C)) (order : List Nat)
    (lmap : List (Sym × Nat)) (isCallContArr : Array Bool) (tgtHint initRep : Array Nat)
    (finalRep : Array Nat) (finalKept : List Nat)
    (hDec : ops.dirDecEq? = some decEq)
    (hN : decide (bs.size ≤ 2) = false)
    (hLmap : buildLabelMap bs = lmap)
    (hIcca : dedupIsCallContFast ops bs = isCallContArr)
    (hTgt : dedupTgtHintFast ops bs lmap = tgtHint)
    (hInit : (List.range bs.size).toArray = initRep)
    (hIter : fixIter 3 (initRep, order, false)
      (dedupFixStep ops decEq bs isCallContArr tgtHint) = (finalRep, finalKept, true))
    (hChk : checkDedup ops decEq bs finalRep tgtHint finalKept = true) :
    tryPlanDedup ops bs order = some (finalRep, finalKept) := by
  have hgt : ¬ bs.size ≤ 2 := of_decide_eq_false hN
  subst hLmap hIcca hTgt hInit
  dsimp only [tryPlanDedup]
  rw [hDec]
  simp only [hgt, ↓reduceIte, array_ofFn_eq_fast]
  change (match fixIter 3 ((List.range bs.size).toArray, order, false)
      (dedupFixStep ops decEq bs (dedupIsCallContFast ops bs)
        (dedupTgtHintFast ops bs (buildLabelMap bs))) with
    | (fr, fk, anyM) =>
      if !anyM then none
      else if checkDedup ops decEq bs fr
        (dedupTgtHintFast ops bs (buildLabelMap bs)) fk then some (fr, fk) else none) =
    some (finalRep, finalKept)
  rw [hIter]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hChk]

/-- Assemble `tryPlanDedup = none` when round 1 makes no merges (`ch1 = false`). -/
theorem tryPlanDedup_staged_none {D C : Type} (ops : LayoutOps D C) (decEq : DecidableEq D)
    (bs : Array (RawBlock D C)) (order : List Nat)
    (lmap : List (Sym × Nat)) (isCallContArr : Array Bool) (tgtHint initRep : Array Nat)
    (hDec : ops.dirDecEq? = some decEq)
    (hN : decide (bs.size ≤ 2) = false)
    (hLmap : buildLabelMap bs = lmap)
    (hIcca : dedupIsCallContFast ops bs = isCallContArr)
    (hTgt : dedupTgtHintFast ops bs lmap = tgtHint)
    (hInit : (List.range bs.size).toArray = initRep)
    (hR1 : dedupRound ops decEq bs isCallContArr tgtHint initRep order =
      (initRep, order, false)) :
    tryPlanDedup ops bs order = none := by
  have hgt : ¬ bs.size ≤ 2 := of_decide_eq_false hN
  subst hLmap hIcca hTgt hInit
  dsimp only [tryPlanDedup]
  rw [hDec]
  simp only [hgt, ↓reduceIte, array_ofFn_eq_fast]
  change (match fixIter 3 ((List.range bs.size).toArray, order, false) (fun (r, k, am) =>
      let (r', k', ch) := dedupRound ops decEq bs
        (dedupIsCallContFast ops bs) (dedupTgtHintFast ops bs (buildLabelMap bs)) r k
      ((r', k', am || ch), ch)) with
    | (fr, fk, anyM) =>
      if !anyM then none
      else if checkDedup ops decEq bs fr
        (dedupTgtHintFast ops bs (buildLabelMap bs)) fk then some (fr, fk) else none) = none
  dsimp only [fixIter]
  rw [hR1]
  rfl

/-- One changing step of `fixIter` inside `tryPlanDedup`. -/
theorem fixIter_dedup_step_true {D C : Type} (ops : LayoutOps D C) (decEq : DecidableEq D)
    (bs : Array (RawBlock D C)) (isCallContArr : Array Bool) (tgtHint : Array Nat)
    (fuel : Nat) (r r' fr : Array Nat) (k k' fk : List Nat) (anyM : Bool)
    (hRound : dedupRound ops decEq bs isCallContArr tgtHint r k = (r', k', true))
    (hRest : fixIter fuel (r', k', true)
      (dedupFixStep ops decEq bs isCallContArr tgtHint) = (fr, fk, true)) :
    fixIter (fuel + 1) (r, k, anyM)
      (dedupFixStep ops decEq bs isCallContArr tgtHint) = (fr, fk, true) := by
  simp only [fixIter, dedupFixStep, hRound, Bool.or_true, ↓reduceIte, hRest]

/-- One terminating (unchanged) step of `fixIter` inside `tryPlanDedup`. -/
theorem fixIter_dedup_step_false {D C : Type} (ops : LayoutOps D C) (decEq : DecidableEq D)
    (bs : Array (RawBlock D C)) (isCallContArr : Array Bool) (tgtHint : Array Nat)
    (fuel : Nat) (r : Array Nat) (k : List Nat)
    (hRound : dedupRound ops decEq bs isCallContArr tgtHint r k = (r, k, false)) :
    fixIter (fuel + 1) (r, k, true)
      (dedupFixStep ops decEq bs isCallContArr tgtHint) = (r, k, true) := by
  simp only [fixIter, dedupFixStep, hRound, Bool.or_false, Bool.false_eq_true, ↓reduceIte]

/-- Assemble `buildMergedLabelArrays` without nested `Array.ofFn` zeta-expansion. -/
theorem buildMergedLabelArrays_staged {D C : Type} (bs : Array (RawBlock D C)) (rep : Array Nat)
    (extras : Array (List Nat)) (origArr synArr allArr : Array (List Sym))
    (hEx : addExtraBids bs.size rep (Array.replicate bs.size []) = extras)
    (hOrig : dedupOrigArrFast bs extras = origArr)
    (hSyn : dedupSynArrFast bs extras = synArr)
    (hAll : dedupAllArrFast bs.size origArr synArr = allArr) :
    buildMergedLabelArrays bs rep = (origArr, synArr, allArr) := by
  subst hEx hOrig hSyn hAll
  dsimp only [buildMergedLabelArrays]
  have h1 : (Array.ofFn fun (i : Fin bs.size) =>
      let c : Nat := i.1
      let ex := if h : c < (addExtraBids bs.size rep (Array.replicate bs.size [])).size then
        (addExtraBids bs.size rep (Array.replicate bs.size []))[c] else []
      (c :: ex).flatMap fun m => if hm : m < bs.size then bs[m].lbls else []) =
      dedupOrigArrFast bs (addExtraBids bs.size rep (Array.replicate bs.size [])) :=
    array_ofFn_eq_fast _
  have h2 : (Array.ofFn fun (i : Fin bs.size) =>
      let c : Nat := i.1
      let ex := if h : c < (addExtraBids bs.size rep (Array.replicate bs.size [])).size then
        (addExtraBids bs.size rep (Array.replicate bs.size []))[c] else []
      (c :: ex).filterMap fun m => if hm : m < bs.size then bs[m].synLbl? else none) =
      dedupSynArrFast bs (addExtraBids bs.size rep (Array.replicate bs.size [])) :=
    array_ofFn_eq_fast _
  refine Prod.ext h1 (Prod.ext h2 ?_)
  dsimp only
  rw [array_ofFn_eq_fast]
  dsimp only [dedupAllArrFast]
  congr 1
  funext i
  rw [← h1, ← h2]
  simp only [Array.size_ofFn, i.2, ↓reduceDIte, Array.getElem_ofFn]

/-- Assemble `emitPerm` when `tryPlanDedup` succeeds with `(rep, keptOrder)`. -/
theorem emitPerm_staged_dedup {D C : Type} (ops : LayoutOps D C) (bs : Array (RawBlock D C))
    (order : List Nat) (flipMask : BlockMask)
    (rep : Array Nat) (keptOrder : List Nat)
    (origArr synArr allArr : Array (List Sym))
    (terms : List (Nat × List D)) (usedRefs : List Sym) (laid : List D)
    (hDedup : tryPlanDedup ops bs order = some (rep, keptOrder))
    (hMla : buildMergedLabelArrays bs rep = (origArr, synArr, allArr))
    (hCtd : collectTermsDedup ops bs allArr flipMask keptOrder = (terms, usedRefs))
    (hFlat : emitBlocksDedupFlat ops bs origArr synArr usedRefs terms = laid) :
    emitPerm ops bs order flipMask = laid := by
  dsimp only [emitPerm]
  rw [hDedup]
  dsimp only [emitPermDedup]
  rw [hMla, hCtd]
  exact hFlat

/-- Assemble `emitPerm` when `tryPlanDedup` returns `none`. -/
theorem emitPerm_staged_nodedup {D C : Type} (ops : LayoutOps D C) (bs : Array (RawBlock D C))
    (order : List Nat) (flipMask : BlockMask)
    (terms : List (Nat × List D)) (usedRefs : List Sym) (laid : List D)
    (hDedup : tryPlanDedup ops bs order = none)
    (hCt : collectTerms ops bs flipMask order = (terms, usedRefs))
    (hFlat : emitBlocksPlainFlat ops bs usedRefs terms = laid) :
    emitPerm ops bs order flipMask = laid := by
  dsimp only [emitPerm]
  rw [hDedup]
  rw [hCt]
  exact hFlat

/-- Stage 1a of `planOrderCold`: initial static no-fall / cold-call bitmask (`cold0`). -/
@[expose] def planOrderCold0 {D C : Type} (ops : LayoutOps D C) (bs : Array (RawBlock D C)) :
    BlockMask :=
  foldRange 0 bs.size 0 fun i acc =>
    let b := bs[i]!
    if blockIsNoFall b || b.body.any ops.isColdCall then maskSet acc i else acc

/-- Stage 1b of `planOrderCold`: backward cold-mask propagation from concrete `cold0`. -/
@[expose] def planOrderColdFix (n : Nat) (succs : Array (List Nat)) (loopDepth : Array Nat)
    (cold0 : BlockMask) : BlockMask :=
  fixIter (n + 1) cold0 fun c =>
    foldRange 1 (n - 1) (c, false) fun i (c1, ch) =>
      if !inBitMask c1 i && loopDepth[i]! == 0 then
        let ss := succs[i]!
        if !ss.isEmpty && ss.all (fun s => s < n && inBitMask c1 s) then
          (maskSet c1 i, true)
        else (c1, ch)
      else (c1, ch)

/-- Split `planOrderCold` so `cold0` (with `isColdCall` substring checks) is reduced once
before `fixIter` rather than zeta-expanded per block per iteration. -/
theorem planOrderCold_staged {D C : Type} (ops : LayoutOps D C) (bs : Array (RawBlock D C))
    (succs : Array (List Nat)) (loopDepth : Array Nat) (cold0 cold : BlockMask)
    (h0 : planOrderCold0 ops bs = cold0)
    (h1 : planOrderColdFix bs.size succs loopDepth cold0 = cold) :
    planOrderCold ops bs succs loopDepth = cold := by
  dsimp only [planOrderCold]
  change planOrderColdFix bs.size succs loopDepth (planOrderCold0 ops bs) = cold
  rw [h0, h1]

/-- Split `emitBlocksDedupFlat` across two term chunks (`terms₁ ++ terms₂`). -/
theorem emitBlocksDedupFlat_append {D C : Type} (ops : LayoutOps D C)
    (bs : Array (RawBlock D C)) (origArr synArr : Array (List Sym)) (usedRefs : List Sym)
    (ts₁ ts₂ : List (Nat × List D)) (ds₁ ds₂ ds : List D)
    (h1 : emitBlocksDedupFlat ops bs origArr synArr usedRefs ts₁ = ds₁)
    (h2 : emitBlocksDedupFlat ops bs origArr synArr usedRefs ts₂ = ds₂)
    (hApp : ds₁ ++ ds₂ = ds) :
    emitBlocksDedupFlat ops bs origArr synArr usedRefs (ts₁ ++ ts₂) = ds := by
  dsimp only [emitBlocksDedupFlat] at h1 h2 ⊢
  rw [List.flatMap_append, h1, h2, hApp]

/-- One chunk `[start, start + count)` of `planOrderEdges`'s candidate-edge collector. -/
@[expose] def planOrderEdgesRawChunk {D C : Type} (ops : LayoutOps D C)
    (bs : Array (RawBlock D C)) (lmap : List (Sym × Nat)) (succs preds : Array (List Nat))
    (dom hdrMask : Array BlockMask) (loopDepth : Array Nat) (innerHdr : Array Int)
    (isColdAny : BlockMask) (start count : Nat) (acc : List WeightedEdge) :
    List WeightedEdge :=
  let n := bs.size
  let lastMustStayLast : Bool :=
    match bs[n - 1]!.term with | .fallthrough false => true | _ => false
  let isBackEdge (u v : Nat) : Bool := v < n && inBitMask dom[u]! v
  let staysInLoop (u v : Nat) : Bool :=
    let hu := innerHdr[u]!
    if hu ≥ 0 then inBitMask hdrMask[hu.toNat]! v else true
  let leadsToDeeper (u v : Nat) : Bool :=
    if loopDepth[v]! > loopDepth[u]! then true
    else if !inBitMask isColdAny v && loopDepth[v]! == loopDepth[u]! then
      match succs[v]! with
      | [w] => w < n && loopDepth[w]! > loopDepth[u]!
      | _ => false
    else false
  let scoreEdge (u v : Nat) (isUncond isBestArm origFt : Bool) : Int :=
    let cu := inBitMask isColdAny u; let cv := inBitMask isColdAny v
    let tier : Int := if !cu && !cv then 2 else if cu && cv then 1 else 0
    let sameL : Int := if staysInLoop u v then 1 else 0
    let d : Int := if sameL == 1 then Int.ofNat (Nat.min loopDepth[u]! loopDepth[v]!) else 0
    let uncond : Int := if isUncond then 1 else 0
    let deeper : Int := if leadsToDeeper u v then 1 else 0
    let retPen : Int := if blockIsNoFall bs[v]! && preds[v]!.length > 1 then -1 else 0
    let hot : Int := (if isUncond then 1 else if isBestArm then 2 else 0) + retPen
    let oft : Int := if origFt then 1 else 0
    tier * 1000000 + d * 10000 + sameL * 2000 + uncond * 500 + deeper * 200 +
      hot * 40 + oft * 10
  let isLatchOnly (bm : BlockMask) (v : Nat) : Bool :=
    inBitMask bm v &&
      let bv := bs[v]!
      bv.body.length ≤ 2 && !bv.body.any ops.isCall &&
        let ss := succs[v]!
        !ss.isEmpty &&
          ss.any (fun w => isBackEdge v w) &&
          ss.all (fun w => isBackEdge v w || !inBitMask bm w)
  let isContinueHop (bm : BlockMask) (v : Nat) : Bool :=
    inBitMask bm v &&
      let bv := bs[v]!
      bv.body.length ≤ 2 && !bv.body.any ops.hasMem && !bv.body.any ops.isCall &&
        match succs[v]! with
        | [w] => w < n && isLatchOnly bm w
        | _ => false
  let isTinyOuterScanFastLatch (hu : Int) (bm : BlockMask) (u v : Nat) : Bool :=
    hu ≥ 0 && u == hu.toNat && preds[v]!.length == 1 &&
      bs[u]!.body.length + bs[v]!.body.length ≤ 6 &&
      isLatchOnly bm v &&
      (succs[u]!).any fun s =>
        s < n && s != v &&
          (loopDepth[s]! > loopDepth[u]! ||
           (succs[s]!).any (fun s2 => s2 < n && loopDepth[s2]! > loopDepth[u]!))
  let armHotScore (u v : Nat) (origFt : Bool) : Int :=
    let hu := innerHdr[u]!
    let inL : Int := if hu ≥ 0 && inBitMask hdrMask[hu.toNat]! v then 1 else 0
    let notC : Int := if inBitMask isColdAny v then 0 else 1
    let deeper : Int := if leadsToDeeper u v then 1 else 0
    let nonLatch : Int :=
      if hu ≥ 0 then
        let bm := hdrMask[hu.toNat]!
        if isLatchOnly bm v && !isTinyOuterScanFastLatch hu bm u v then 0
        else if isContinueHop bm v then 1
        else 2
      else 2
    let oft : Int := if origFt then 1 else 0
    inL * 1000 + notC * 200 + deeper * 50 + nonLatch * 20 + oft
  foldRange start count acc fun u acc =>
    if lastMustStayLast && u == n - 1 then acc
    else
      let b := bs[u]!
      match b.term with
      | .fallthrough true => acc
      | .fallthrough false =>
        if u + 1 < n then
          let v := u + 1
          if blockEndsInCall ops b then { prio := 1000000000, u, v } :: acc
          else if !isBackEdge u v then { prio := scoreEdge u v true true true, u, v } :: acc
          else acc
        else acc
      | .jmp tgt =>
        match lookupBid lmap tgt with
        | some v =>
          if v != 0 && v != u && !isBackEdge u v then
            { prio := scoreEdge u v true true false, u, v } :: acc
          else acc
        | none => acc
      | .condFall _ tgt =>
        let t? := lookupBid lmap tgt
        let f? : Option Nat := if u + 1 < n then some (u + 1) else none
        let candT := match t? with
          | some v => v != 0 && v != u && !isBackEdge u v
          | none => false
        let candF := match f? with
          | some v => v != 0 && v != u && t? != some v && !isBackEdge u v
          | none => false
        match t?, f? with
        | some tv, some fv =>
          if candT && candF then
            let st := armHotScore u tv false; let sf := armHotScore u fv true
            { prio := scoreEdge u fv false (sf ≥ st) true, u, v := fv } ::
            { prio := scoreEdge u tv false (st > sf) false, u, v := tv } :: acc
          else if candT then { prio := scoreEdge u tv false true false, u, v := tv } :: acc
          else if candF then { prio := scoreEdge u fv false true true, u, v := fv } :: acc
          else acc
        | some tv, none =>
          if candT then { prio := scoreEdge u tv false true false, u, v := tv } :: acc else acc
        | none, some fv =>
          if candF then { prio := scoreEdge u fv false true true, u, v := fv } :: acc else acc
        | none, none => acc
      | .condJmp _ tgt fall =>
        let t? := lookupBid lmap tgt; let f? := lookupBid lmap fall
        let candT := match t? with
          | some v => v != 0 && v != u && !isBackEdge u v
          | none => false
        let candF := match f? with
          | some v => v != 0 && v != u && t? != some v && !isBackEdge u v
          | none => false
        match t?, f? with
        | some tv, some fv =>
          if candT && candF then
            let st := armHotScore u tv false; let sf := armHotScore u fv false
            { prio := scoreEdge u fv false (sf ≥ st) false, u, v := fv } ::
            { prio := scoreEdge u tv false (st > sf) false, u, v := tv } :: acc
          else if candT then { prio := scoreEdge u tv false true false, u, v := tv } :: acc
          else if candF then { prio := scoreEdge u fv false true false, u, v := fv } :: acc
          else acc
        | some tv, none =>
          if candT then { prio := scoreEdge u tv false true false, u, v := tv } :: acc else acc
        | none, some fv =>
          if candF then { prio := scoreEdge u fv false true false, u, v := fv } :: acc else acc
        | none, none => acc

/-- Pure priority sort factored out of `planOrderEdges` (runs on concrete `WeightedEdge`s). -/
@[expose] def planOrderEdgesSort (rawRev : List WeightedEdge) : List WeightedEdge :=
  mergeSort (fun a b =>
    a.prio > b.prio || (a.prio == b.prio && (a.u < b.u || (a.u == b.u && a.v < b.v))))
    rawRev.reverse

/-- Chain two adjacent `planOrderEdgesRawChunk` intervals. -/
theorem planOrderEdgesRawChunk_append {D C : Type} (ops : LayoutOps D C)
    (bs : Array (RawBlock D C)) (lmap : List (Sym × Nat)) (succs preds : Array (List Nat))
    (dom hdrMask : Array BlockMask) (loopDepth : Array Nat) (innerHdr : Array Int)
    (isColdAny : BlockMask) (start c1 c2 : Nat) (init mid fin : List WeightedEdge)
    (h1 : planOrderEdgesRawChunk ops bs lmap succs preds dom hdrMask loopDepth innerHdr
      isColdAny start c1 init = mid)
    (h2 : planOrderEdgesRawChunk ops bs lmap succs preds dom hdrMask loopDepth innerHdr
      isColdAny (start + c1) c2 mid = fin) :
    planOrderEdgesRawChunk ops bs lmap succs preds dom hdrMask loopDepth innerHdr
      isColdAny start (c1 + c2) init = fin := by
  dsimp only [planOrderEdgesRawChunk] at h1 h2 ⊢
  rw [foldRange_add, h1, h2]

/-- Assemble `planOrderEdges` from concrete collected edges + concrete `mergeSort`. -/
theorem planOrderEdges_staged {D C : Type} (ops : LayoutOps D C)
    (bs : Array (RawBlock D C)) (lmap : List (Sym × Nat)) (succs preds : Array (List Nat))
    (dom hdrMask : Array BlockMask) (loopDepth : Array Nat) (innerHdr : Array Int)
    (isColdAny : BlockMask) (rawRev sorted : List WeightedEdge)
    (hRaw : planOrderEdgesRawChunk ops bs lmap succs preds dom hdrMask loopDepth innerHdr
      isColdAny 0 bs.size [] = rawRev)
    (hSort : planOrderEdgesSort rawRev = sorted) :
    planOrderEdges ops bs lmap succs preds dom hdrMask loopDepth innerHdr isColdAny = sorted := by
  dsimp only [planOrderEdges]
  change planOrderEdgesSort
    (planOrderEdgesRawChunk ops bs lmap succs preds dom hdrMask loopDepth innerHdr
      isColdAny 0 bs.size []) = sorted
  rw [hRaw, hSort]

/-- One slice of `planOrderChainMerge`'s `sortedEdges.foldl` starting from explicit state `st`. -/
@[expose] def planOrderChainMergeChunk {D C : Type} (bs : Array (RawBlock D C))
    (preds : Array (List Nat)) (dom hdrMask : Array BlockMask)
    (loopDepth : Array Nat) (innerHdr : Array Int) (isColdAny : BlockMask)
    (st : Array Nat × Array Nat × Array Nat × BlockMask)
    (edges : List WeightedEdge) :
    Array Nat × Array Nat × Array Nat × BlockMask :=
  let n := bs.size
  let lastMustStayLast : Bool :=
    match bs[n - 1]!.term with | .fallthrough false => true | _ => false
  let isBackEdge (u v : Nat) : Bool := v < n && inBitMask dom[u]! v
  let staysInLoop (u v : Nat) : Bool :=
    let hu := innerHdr[u]!
    if hu ≥ 0 then inBitMask hdrMask[hu.toNat]! v else true
  let hasOtherNonDomWarmPred (u v : Nat) : Bool :=
    !inBitMask isColdAny u && !inBitMask isColdAny v &&
      (preds[v]!).any fun p =>
        p < n && p != u && !inBitMask isColdAny p && !isBackEdge p v && !inBitMask dom[u]! p
  edges.foldl (fun (ch, ct, cn, mh) e =>
    let u := e.u; let v := e.v; let cu := ch[u]!; let cv := ch[v]!
    if cu != cv && ct[cu]! == u && v == cv && !inBitMask mh cv then
      let mandatory := e.prio ≥ (1000000000 : Int)
      if (!mandatory && !inBitMask isColdAny u && inBitMask isColdAny v && loopDepth[u]! > 0) ||
         (!mandatory && !staysInLoop u v) || (!mandatory && hasOtherNonDomWarmPred u v) ||
         (lastMustStayLast && ct[cu]! == n - 1) then (ch, ct, cn, mh)
      else
        let cn' := cn.set! u v; let ct' := ct.set! cu ct[cv]!; let mh' := maskSet mh cv
        let ch' := updateChainHeads n cn' cu n cv ch; (ch', ct', cn', mh')
    else (ch, ct, cn, mh)) st

/-- Chain two adjacent `planOrderChainMergeChunk` edge slices (`es₁ ++ es₂`). -/
theorem planOrderChainMergeChunk_append {D C : Type} (bs : Array (RawBlock D C))
    (preds : Array (List Nat)) (dom hdrMask : Array BlockMask)
    (loopDepth : Array Nat) (innerHdr : Array Int) (isColdAny : BlockMask)
    (st0 st1 st2 : Array Nat × Array Nat × Array Nat × BlockMask)
    (es₁ es₂ : List WeightedEdge)
    (h1 : planOrderChainMergeChunk bs preds dom hdrMask loopDepth innerHdr isColdAny st0 es₁ = st1)
    (h2 : planOrderChainMergeChunk bs preds dom hdrMask loopDepth innerHdr
      isColdAny st1 es₂ = st2) :
    planOrderChainMergeChunk bs preds dom hdrMask loopDepth innerHdr isColdAny st0 (es₁ ++ es₂) =
      st2 := by
  dsimp only [planOrderChainMergeChunk] at h1 h2 ⊢
  rw [List.foldl_append, h1, h2]

/-- Assemble `planOrderChainMerge` from chunked edge merges. -/
theorem planOrderChainMerge_staged {D C : Type} (bs : Array (RawBlock D C))
    (preds : Array (List Nat)) (dom hdrMask : Array BlockMask)
    (loopDepth : Array Nat) (innerHdr : Array Int) (isColdAny : BlockMask)
    (sortedEdges : List WeightedEdge)
    (initIds : Array Nat) (fin : Array Nat × Array Nat × Array Nat × BlockMask)
    (hInit : (List.range bs.size).toArray = initIds)
    (hRun : planOrderChainMergeChunk bs preds dom hdrMask loopDepth innerHdr isColdAny
      (initIds, initIds, Array.replicate bs.size bs.size, (0 : BlockMask)) sortedEdges = fin) :
    planOrderChainMerge bs preds dom hdrMask loopDepth innerHdr isColdAny sortedEdges = fin := by
  subst hInit
  exact hRun

/-- Split `symsNodup` across `xs ++ ys` to keep kernel symbol checks chunked. -/
theorem symsNodup_append (xs ys : List Sym)
    (hx : symsNodup xs = true) (hy : symsNodup ys = true)
    (hdisj : xs.all (fun s => !ys.contains s) = true) :
    symsNodup (xs ++ ys) = true := by
  induction xs with
  | nil => exact hy
  | cons x xs ih =>
    simp only [symsNodup, Bool.and_eq_true, Bool.not_eq_true'] at hx
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hdisj
    simp only [List.cons_append, symsNodup, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨?_, ih hx.2 hdisj.2⟩
    simp only [List.contains_append, Bool.or_eq_false_iff]
    exact ⟨hx.1, hdisj.1⟩

/-- Split `symsNodup` at index `k` via `List.take`/`List.drop` without duplicating literals. -/
theorem symsNodup_take_drop (xs : List Sym) (k : Nat)
    (h1 : symsNodup (xs.take k) = true) (h2 : symsNodup (xs.drop k) = true)
    (h3 : (xs.take k).all (fun s => !(xs.drop k).contains s) = true) :
    symsNodup xs = true := by
  rw [← List.take_append_drop k xs]
  exact symsNodup_append (xs.take k) (xs.drop k) h1 h2 h3

/-- Split `synLabelsFresh` across `bs₁ ++ bs₂`. -/
theorem synLabelsFresh_append {D C : Type} (defined : List Sym)
    (bs₁ bs₂ : List (RawBlock D C))
    (h1 : synLabelsFresh defined bs₁ = true) (h2 : synLabelsFresh defined bs₂ = true) :
    synLabelsFresh defined (bs₁ ++ bs₂) = true := by
  dsimp only [synLabelsFresh] at h1 h2 ⊢
  rw [List.all_append, h1, h2]
  rfl

/-- Split `synLabelsFresh` at index `k` via `List.take`/`List.drop` without duplicating blocks. -/
theorem synLabelsFresh_take_drop {D C : Type} (defined : List Sym)
    (bs : List (RawBlock D C)) (k : Nat)
    (h1 : synLabelsFresh defined (bs.take k) = true)
    (h2 : synLabelsFresh defined (bs.drop k) = true) :
    synLabelsFresh defined bs = true := by
  rw [← List.take_append_drop k bs]
  exact synLabelsFresh_append defined (bs.take k) (bs.drop k) h1 h2

/-- One interval `[start, start + count)` of `BlockLayout.buildCfg`. -/
@[expose] def buildCfgChunk {D C : Type} (bs : Array (RawBlock D C)) (lmap : List (Sym × Nat))
    (start count : Nat) (init : Array (List Nat) × Array (List Nat)) :
    Array (List Nat) × Array (List Nat) :=
  let n := bs.size
  foldRange start count init fun i (succs, preds) =>
    let b := bs[i]!
    let ss : List Nat :=
      match b.term with
      | .fallthrough true => []
      | .fallthrough false => if i + 1 < n then [i + 1] else []
      | .jmp tgt => match lookupBid lmap tgt with | some s => [s] | none => []
      | .condFall _ tgt =>
        let s1 := match lookupBid lmap tgt with | some s => [s] | none => []
        let s2 := if i + 1 < n then [i + 1] else []
        s1 ++ s2.filter (fun x => !s1.contains x)
      | .condJmp _ tgt fall =>
        let s1 := match lookupBid lmap tgt with | some s => [s] | none => []
        let s2 := match lookupBid lmap fall with | some s => [s] | none => []
        s1 ++ s2.filter (fun x => !s1.contains x)
    let succs' := succs.set! i ss
    let preds' := ss.foldl (fun ps s => if s < n then ps.set! s (i :: ps[s]!) else ps) preds
    (succs', preds')

/-- Chain two adjacent `buildCfgChunk` intervals. -/
theorem buildCfgChunk_append {D C : Type} (bs : Array (RawBlock D C)) (lmap : List (Sym × Nat))
    (start c1 c2 : Nat) (init mid fin : Array (List Nat) × Array (List Nat))
    (h1 : buildCfgChunk bs lmap start c1 init = mid)
    (h2 : buildCfgChunk bs lmap (start + c1) c2 mid = fin) :
    buildCfgChunk bs lmap start (c1 + c2) init = fin := by
  dsimp only [buildCfgChunk] at h1 h2 ⊢
  rw [foldRange_add, h1, h2]

/-- Assemble `BlockLayout.buildCfg` from chunked `buildCfgChunk` intervals. -/
theorem buildCfg_staged {D C : Type} (bs : Array (RawBlock D C)) (lmap : List (Sym × Nat))
    (fin : Array (List Nat) × Array (List Nat))
    (hRun : buildCfgChunk bs lmap 0 bs.size
      (Array.replicate bs.size [], Array.replicate bs.size []) = fin) :
    buildCfg bs lmap = fin :=
  hRun

/-- One interval `[start, start + count)` of a single `computeDoms` fixed-point round. -/
@[expose] def computeDomsRoundChunk (reach : BlockMask) (preds : Array (List Nat))
    (start count : Nat) (init : Array BlockMask × Bool) : Array BlockMask × Bool :=
  foldRange start count init fun u (d, changed) =>
    if inBitMask reach u then
      let rpreds := (preds[u]!).filter (fun p => inBitMask reach p)
      match rpreds with
      | [] => (d, changed)
      | p0 :: ps =>
        let nd0 := ps.foldl (fun acc p => maskAnd acc d[p]!) d[p0]!
        let nd := maskSet nd0 u
        if !maskEq nd d[u]! then (d.set! u nd, true) else (d, changed)
    else (d, changed)

/-- Chain two adjacent `computeDomsRoundChunk` intervals. -/
theorem computeDomsRoundChunk_append (reach : BlockMask) (preds : Array (List Nat))
    (start c1 c2 : Nat) (init mid fin : Array BlockMask × Bool)
    (h1 : computeDomsRoundChunk reach preds start c1 init = mid)
    (h2 : computeDomsRoundChunk reach preds (start + c1) c2 mid = fin) :
    computeDomsRoundChunk reach preds start (c1 + c2) init = fin := by
  dsimp only [computeDomsRoundChunk] at h1 h2 ⊢
  rw [foldRange_add, h1, h2]

/-- Named fixed-point step body of `BlockLayout.computeDoms`. -/
@[expose] def computeDomsStep (n : Nat) (reach : BlockMask) (preds : Array (List Nat))
    (dom : Array BlockMask) : Array BlockMask × Bool :=
  computeDomsRoundChunk reach preds 1 (n - 1) (dom, false)

/-- Advance `computeDoms`'s `fixIter` by one changed round. -/
theorem fixIter_doms_step_true (n : Nat) (reach : BlockMask) (preds : Array (List Nat))
    (fuel : Nat) (d0 d1 fin : Array BlockMask)
    (hStep : computeDomsRoundChunk reach preds 1 (n - 1) (d0, false) = (d1, true))
    (hRest : fixIter fuel d1 (computeDomsStep n reach preds) = fin) :
    fixIter (fuel + 1) d0 (computeDomsStep n reach preds) = fin := by
  simp only [fixIter, computeDomsStep, hStep, ↓reduceIte]
  exact hRest

/-- Terminate `computeDoms`'s `fixIter` on an unchanged round. -/
theorem fixIter_doms_step_false (n : Nat) (reach : BlockMask) (preds : Array (List Nat))
    (fuel : Nat) (d0 d1 : Array BlockMask)
    (hStep : computeDomsRoundChunk reach preds 1 (n - 1) (d0, false) = (d1, false)) :
    fixIter (fuel + 1) d0 (computeDomsStep n reach preds) = d1 := by
  simp only [fixIter, computeDomsStep, hStep, Bool.false_eq_true, ↓reduceIte]

/-- Assemble `BlockLayout.computeDoms` from staged `dom0` + `fixIter` rounds. -/
theorem computeDoms_staged (n : Nat) (reach : BlockMask) (preds : Array (List Nat))
    (d0 fin : Array BlockMask)
    (h0 : (let base := Array.replicate n reach
      if n > 0 then base.set! 0 (maskSet 0 0) else base) = d0)
    (hIter : fixIter (n + 2) d0 (computeDomsStep n reach preds) = fin) :
    computeDoms n reach preds = fin := by
  dsimp only [computeDoms]
  rw [h0]
  exact hIter

/-- One interval `[start, start + count)` of `computeLoops`'s natural-loop header sweep. -/
@[expose] def computeLoopsHdrChunk (n : Nat) (reach : BlockMask)
    (succs preds : Array (List Nat)) (dom : Array BlockMask)
    (start count : Nat) (init : Array BlockMask × BlockMask) :
    Array BlockMask × BlockMask :=
  foldRange start count init fun u (hm, ih) =>
    if inBitMask reach u then
      succs[u]!.foldl (fun (hm1, ih1) h =>
        if h < n && inBitMask dom[u]! h then
          let ih2 := maskSet ih1 h
          let bm0 := maskSet hm1[h]! h
          let bm1 :=
            if u != h && !inBitMask bm0 u then
              let bmStart := maskSet bm0 u
              foldWork (n * 2 + 2) [u] bmStart fun x rest bm =>
                preds[x]!.foldl (fun (wk, b) p =>
                  if p < n && inBitMask reach p && !inBitMask b p then
                    (p :: wk, maskSet b p)
                  else (wk, b)) (rest, bm)
            else bm0
          (hm1.set! h bm1, ih2)
        else (hm1, ih1)) (hm, ih)
    else (hm, ih)

/-- Chain two adjacent `computeLoopsHdrChunk` intervals. -/
theorem computeLoopsHdrChunk_append (n : Nat) (reach : BlockMask)
    (succs preds : Array (List Nat)) (dom : Array BlockMask)
    (start c1 c2 : Nat) (init mid fin : Array BlockMask × BlockMask)
    (h1 : computeLoopsHdrChunk n reach succs preds dom start c1 init = mid)
    (h2 : computeLoopsHdrChunk n reach succs preds dom (start + c1) c2 mid = fin) :
    computeLoopsHdrChunk n reach succs preds dom start (c1 + c2) init = fin := by
  dsimp only [computeLoopsHdrChunk] at h1 h2 ⊢
  rw [foldRange_add, h1, h2]

/-- Popcount + sort stage of `computeLoops`. -/
@[expose] def computeLoopsSorted (n : Nat) (hdrMask : Array BlockMask) (isHdr : BlockMask) :
    List (Nat × Nat × BlockMask) :=
  let loops : List (Nat × Nat × BlockMask) :=
    foldRange 0 n [] fun h acc =>
      if inBitMask isHdr h then (maskPopcount n hdrMask[h]!, h, hdrMask[h]!) :: acc else acc
  mergeSort (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1 < b.2.1)) loops

/-- One interval `[start, start + count)` of `computeLoops`'s inner depth/header update. -/
@[expose] def computeLoopsDepthChunk (h : Nat) (bmask : BlockMask)
    (start count : Nat) (init : Array Nat × Array Int) : Array Nat × Array Int :=
  foldRange start count init fun b (ld1, ih1) =>
    if inBitMask bmask b then
      let ld2 := ld1.set! b (ld1[b]! + 1)
      let ih2 := if ih1[b]! == -1 then ih1.set! b (Int.ofNat h) else ih1
      (ld2, ih2)
    else (ld1, ih1)

/-- Chain two adjacent `computeLoopsDepthChunk` intervals. -/
theorem computeLoopsDepthChunk_append (h : Nat) (bmask : BlockMask)
    (start c1 c2 : Nat) (init mid fin : Array Nat × Array Int)
    (h1 : computeLoopsDepthChunk h bmask start c1 init = mid)
    (h2 : computeLoopsDepthChunk h bmask (start + c1) c2 mid = fin) :
    computeLoopsDepthChunk h bmask start (c1 + c2) init = fin := by
  dsimp only [computeLoopsDepthChunk] at h1 h2 ⊢
  rw [foldRange_add, h1, h2]

/-- Fold `computeLoopsDepthChunk` across a list of sorted loops. -/
@[expose] def computeLoopsDepthFold (n : Nat) (init : Array Nat × Array Int)
    (loops : List (Nat × Nat × BlockMask)) : Array Nat × Array Int :=
  loops.foldl (fun acc (_, h, bmask) => computeLoopsDepthChunk h bmask 0 n acc) init

/-- Step one loop off `computeLoopsDepthFold`. -/
theorem computeLoopsDepthFold_cons (n : Nat) (sz h : Nat) (bmask : BlockMask)
    (rest : List (Nat × Nat × BlockMask)) (init mid fin : Array Nat × Array Int)
    (h1 : computeLoopsDepthChunk h bmask 0 n init = mid)
    (h2 : computeLoopsDepthFold n mid rest = fin) :
    computeLoopsDepthFold n init ((sz, h, bmask) :: rest) = fin := by
  dsimp only [computeLoopsDepthFold, List.foldl_cons]
  rw [h1]
  exact h2

/-- Assemble `BlockLayout.computeLoops` from staged header, sort, and depth steps. -/
theorem computeLoops_staged (n : Nat) (reach : BlockMask)
    (succs preds : Array (List Nat)) (dom : Array BlockMask)
    (hdrMask : Array BlockMask) (isHdr : BlockMask)
    (sortedLoops : List (Nat × Nat × BlockMask))
    (loopDepth : Array Nat) (innerHdr : Array Int)
    (hHdr : computeLoopsHdrChunk n reach succs preds dom 0 n
      (Array.replicate n (0 : BlockMask), (0 : BlockMask)) = (hdrMask, isHdr))
    (hSort : computeLoopsSorted n hdrMask isHdr = sortedLoops)
    (hDepth : computeLoopsDepthFold n
      (Array.replicate n 0, Array.replicate n (-1)) sortedLoops = (loopDepth, innerHdr)) :
    computeLoops n reach succs preds dom = (hdrMask, loopDepth, innerHdr) := by
  have hEq : computeLoops n reach succs preds dom =
      (let p := computeLoopsHdrChunk n reach succs preds dom 0 n
          (Array.replicate n (0 : BlockMask), (0 : BlockMask))
       let sl := computeLoopsSorted n p.1 p.2
       let d := computeLoopsDepthFold n (Array.replicate n 0, Array.replicate n (-1)) sl
       (p.1, d.1, d.2)) := rfl
  simp only [hEq, hHdr, hSort, hDepth]

/-- Chain-head collection step of `planOrderChainPreds`. -/
@[expose] def planOrderChainPredsHeads (n : Nat) (mergedHeads : BlockMask) : List Nat :=
  (foldRange 0 n [] fun i acc => if !inBitMask mergedHeads i then i :: acc else acc).reverse

/-- One slice of `planOrderChainPreds`'s `chainHeads.foldl`. -/
@[expose] def planOrderChainPredsChunk {D C : Type} (bs : Array (RawBlock D C))
    (succs : Array (List Nat)) (dom : Array BlockMask) (isColdAny : BlockMask)
    (chainHead chainNext : Array Nat)
    (st : BlockMask × BlockMask × Array BlockMask × Array BlockMask)
    (cids : List Nat) : BlockMask × BlockMask × Array BlockMask × Array BlockMask :=
  let n := bs.size
  let isBackEdge (u v : Nat) : Bool := v < n && inBitMask dom[u]! v
  cids.foldl (fun (cc, cr, cp, cwfp) cid =>
    let mems := collectChainMembers n chainNext n cid []
    let isC := mems.all fun b => inBitMask isColdAny b
    let cc' := if isC then maskSet cc cid else cc
    let cr' := if mems.length == 1 && blockIsNoFall bs[cid]! then maskSet cr cid else cr
    let (cp', cwfp') := mems.foldl (fun (cp1, cwfp1) b =>
      succs[b]!.foldl (fun (cp2, cwfp2) w =>
        if w < n then
          let cw := chainHead[w]!
          if cw != cid then
            let cp3 := cp2.set! cw (maskSet cp2[cw]! cid)
            let cwfp3 :=
              if !inBitMask isColdAny b && !isBackEdge b w then
                cwfp2.set! cw (maskSet cwfp2[cw]! cid)
              else cwfp2
            (cp3, cwfp3)
          else (cp2, cwfp2)
        else (cp2, cwfp2)) (cp1, cwfp1)) (cp, cwfp)
    (cc', cr', cp', cwfp')) st

/-- Chain two adjacent `planOrderChainPredsChunk` slices (`cs₁ ++ cs₂`). -/
theorem planOrderChainPredsChunk_append {D C : Type} (bs : Array (RawBlock D C))
    (succs : Array (List Nat)) (dom : Array BlockMask) (isColdAny : BlockMask)
    (chainHead chainNext : Array Nat)
    (st0 st1 st2 : BlockMask × BlockMask × Array BlockMask × Array BlockMask)
    (cs₁ cs₂ : List Nat)
    (h1 : planOrderChainPredsChunk bs succs dom isColdAny chainHead chainNext st0 cs₁ = st1)
    (h2 : planOrderChainPredsChunk bs succs dom isColdAny chainHead chainNext st1 cs₂ = st2) :
    planOrderChainPredsChunk bs succs dom isColdAny chainHead chainNext st0 (cs₁ ++ cs₂) = st2 := by
  dsimp only [planOrderChainPredsChunk] at h1 h2 ⊢
  rw [List.foldl_append, h1, h2]

/-- Assemble `planOrderChainPreds` from concrete `chainHeads` + chunked fold. -/
theorem planOrderChainPreds_staged {D C : Type} (bs : Array (RawBlock D C))
    (succs : Array (List Nat)) (dom : Array BlockMask) (isColdAny : BlockMask)
    (chainHead chainNext : Array Nat) (mergedHeads : BlockMask)
    (chainHeads : List Nat) (cc cr : BlockMask) (cp cwfp : Array BlockMask)
    (hHeads : planOrderChainPredsHeads bs.size mergedHeads = chainHeads)
    (hRun : planOrderChainPredsChunk bs succs dom isColdAny chainHead chainNext
      ((0 : BlockMask), (0 : BlockMask),
       Array.replicate bs.size (0 : BlockMask), Array.replicate bs.size (0 : BlockMask))
      chainHeads = (cc, cr, cp, cwfp)) :
    planOrderChainPreds bs succs dom isColdAny chainHead chainNext mergedHeads =
      (chainHeads, cc, cr, cp, cwfp) := by
  dsimp only [planOrderChainPreds]
  change (let ch := planOrderChainPredsHeads bs.size mergedHeads;
    let r := planOrderChainPredsChunk bs succs dom isColdAny chainHead chainNext
      ((0 : BlockMask), (0 : BlockMask),
       Array.replicate bs.size (0 : BlockMask), Array.replicate bs.size (0 : BlockMask)) ch;
    (ch, r.1, r.2.1, r.2.2.1, r.2.2.2)) = (chainHeads, cc, cr, cp, cwfp)
  rw [hHeads]; dsimp only; rw [hRun]

/-- One interval `[start, start + count)` of `planOrderPick`'s greedy chain linearization loop. -/
@[expose] def planOrderPickChunk {D C : Type} (bs : Array (RawBlock D C)) (succs : Array (List Nat))
    (hdrMask : Array BlockMask) (innerHdr : Array Int)
    (chainHead chainTail : Array Nat) (chainHeads : List Nat)
    (chainIsCold chainIsRet : BlockMask) (chainPreds chainWarmFwdPreds : Array BlockMask)
    (start count : Nat) (init : List Nat × BlockMask) : List Nat × BlockMask :=
  let n := bs.size
  let lastMustStayLast : Bool :=
    match bs[n - 1]!.term with | .fallthrough false => true | _ => false
  let numChains := chainHeads.length
  let lastCid : Nat := cond lastMustStayLast (chainHead[n - 1]!) n
  let pickMin (xs : List Nat) : Option Nat :=
    xs.foldl (fun acc x => match acc with | none => some x | some m => some (Nat.min m x)) none
  foldRange start count init fun _ (ord, placed) =>
    let curC := ord.head!; let curTail := chainTail[curC]!; let hu := innerHdr[curTail]!
    let eligible (cw : Nat) : Bool :=
      !inBitMask placed cw && (cw != lastCid || ord.length + 1 == numChains)
    let hasPlacedPred (cid : Nat) : Bool := (chainPreds[cid]! &&& placed) != 0
    let allWarmFwdPredsPlaced (cid : Nat) : Bool :=
      let req := chainWarmFwdPreds[cid]!; (req &&& placed) == req
    let pickBest (cands : List Nat) : Option Nat :=
      let topo := cands.filter allWarmFwdPredsPlaced
      if !topo.isEmpty then pickMin topo
      else let ready := cands.filter hasPlacedPred
           pickMin (if ready.isEmpty then cands else ready)
    let tailSuccCs : List Nat :=
      (succs[curTail]!).filterMap fun w =>
        if w < n then
          let cw := chainHead[w]!; if cw == w && eligible cw then some cw else none
        else none
    let nxt1? : Option Nat :=
      if hu ≥ 0 then
        let bm := hdrMask[hu.toNat]!
        let sameLTopo := tailSuccCs.filter fun cw =>
          !inBitMask chainIsCold cw && inBitMask bm cw && allWarmFwdPredsPlaced cw
        match pickMin sameLTopo with
        | some c => some c
        | none =>
          pickBest (chainHeads.filter fun cw =>
            eligible cw && !inBitMask chainIsCold cw && inBitMask bm cw)
      else none
    let nxt2? : Option Nat :=
      match nxt1? with
      | some c => some c
      | none =>
        pickMin (tailSuccCs.filter fun cw =>
          !inBitMask chainIsCold cw && allWarmFwdPredsPlaced cw)
    let nxt3? : Option Nat :=
      match nxt2? with
      | some c => some c
      | none =>
        ord.findSome? fun prevC =>
          let hp : Int := innerHdr[prevC]!
          if hp ≥ 0 then
            let bm := hdrMask[hp.toNat]!
            let remL := chainHeads.filter fun cw =>
              eligible cw && !inBitMask chainIsCold cw && inBitMask bm cw
            if !remL.isEmpty then pickBest remL else none
          else none
    let nxt4? : Option Nat :=
      match nxt3? with
      | some c => some c
      | none => pickBest (chainHeads.filter fun cw => eligible cw && !inBitMask chainIsCold cw)
    let nxtC? : Option Nat :=
      match nxt4? with
      | some c => some c
      | none =>
        let remC := chainHeads.filter eligible
        let nonRet := remC.filter fun cw => !inBitMask chainIsRet cw
        if !nonRet.isEmpty then
          let tsNr := tailSuccCs.filter fun cw => nonRet.contains cw
          pickMin (if tsNr.isEmpty then nonRet else tsNr)
        else pickMin remC
    match nxtC? with | some c => (c :: ord, maskSet placed c) | none => (ord, placed)

/-- Chain two adjacent `planOrderPickChunk` intervals. -/
theorem planOrderPickChunk_append {D C : Type} (bs : Array (RawBlock D C))
    (succs : Array (List Nat)) (hdrMask : Array BlockMask) (innerHdr : Array Int)
    (chainHead chainTail : Array Nat) (chainHeads : List Nat)
    (chainIsCold chainIsRet : BlockMask) (chainPreds chainWarmFwdPreds : Array BlockMask)
    (start c1 c2 : Nat) (init mid fin : List Nat × BlockMask)
    (h1 : planOrderPickChunk bs succs hdrMask innerHdr chainHead chainTail chainHeads
      chainIsCold chainIsRet chainPreds chainWarmFwdPreds start c1 init = mid)
    (h2 : planOrderPickChunk bs succs hdrMask innerHdr chainHead chainTail chainHeads
      chainIsCold chainIsRet chainPreds chainWarmFwdPreds (start + c1) c2 mid = fin) :
    planOrderPickChunk bs succs hdrMask innerHdr chainHead chainTail chainHeads
      chainIsCold chainIsRet chainPreds chainWarmFwdPreds start (c1 + c2) init = fin := by
  dsimp only [planOrderPickChunk] at h1 h2 ⊢
  rw [foldRange_add, h1, h2]

/-- Final chain expansion step of `planOrderPick`. -/
@[expose] def planOrderPickFlat (n : Nat) (chainNext : Array Nat) (orderedC : List Nat) :
    List Nat :=
  orderedC.reverse.flatMap fun cid => collectChainMembers n chainNext n cid []

/-- Assemble `planOrderPick` from chunked chain selection + final flattening. -/
theorem planOrderPick_staged {D C : Type} (bs : Array (RawBlock D C)) (succs : Array (List Nat))
    (hdrMask : Array BlockMask) (innerHdr : Array Int)
    (chainHead chainTail chainNext : Array Nat) (chainHeads : List Nat)
    (chainIsCold chainIsRet : BlockMask) (chainPreds chainWarmFwdPreds : Array BlockMask)
    (orderedC : List Nat) (placed : BlockMask) (out : List Nat)
    (hOrd : planOrderPickChunk bs succs hdrMask innerHdr chainHead chainTail chainHeads
      chainIsCold chainIsRet chainPreds chainWarmFwdPreds 1 (chainHeads.length - 1)
      ([0], maskSet 0 0) = (orderedC, placed))
    (hFlat : planOrderPickFlat bs.size chainNext orderedC = out) :
    planOrderPick bs succs hdrMask innerHdr chainHead chainTail chainNext chainHeads
      chainIsCold chainIsRet chainPreds chainWarmFwdPreds = out := by
  dsimp only [planOrderPick]
  change planOrderPickFlat bs.size chainNext
    (planOrderPickChunk bs succs hdrMask innerHdr chainHead chainTail chainHeads
      chainIsCold chainIsRet chainPreds chainWarmFwdPreds 1 (chainHeads.length - 1)
      ([0], maskSet 0 0)).1 = out
  rw [hOrd, hFlat]

end BlockLayoutStaged

/-- Assemble a singleton `compileModuleFlat` certificate from staged per-stage equalities. -/
theorem compileModuleFlat_single
    {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    {f ef mf : TFlatFn} {h : I.Hints} {ext : Rega.Ext}
    {code : List I.Directive} {b : Nat}
    (hwf : f.wfCheck = true)
    (hef : earlyOptFlat f = ef)
    (hsupp : ef.supportsSource lt = true)
    (hmf : midStageFlatWith lt h.crossData ef = mf)
    (hext : TFlat.ext mf.body = ext)
    (hlow : lowerFlatFnPost I h ext mf = .ok code)
    (hbnd : checkAndBoundExt I raBytes exits nX extCallees h ext = some b) :
    compileModuleFlat I lt raBytes extCallees exits nX [f] [h] =
      .ok (code, [(f.name, b)]) := by
  dsimp only [compileModuleFlat]
  rw [hwf, hef, hsupp, hmf, hext]
  dsimp only [lowerFlatFnPost] at hlow
  cases hl : Rega.lowerFlatFn I h ext mf with
  | error e => simp [hl] at hlow
  | ok c0 =>
    simp only [hl, Except.ok.injEq] at hlow
    subst hlow
    rw [hbnd]
    simp

/-- Prepend one staged function equality step onto a `compileModuleFlat` suffix certificate. -/
theorem compileModuleFlat_cons
    {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    {f ef mf : TFlatFn} {fs : List TFlatFn} {h : I.Hints} {hs : List I.Hints}
    {ext : Rega.Ext} {c : List I.Directive} {b : Nat}
    {cs : List I.Directive} {bs : List (Sym × Nat)}
    (hwf : f.wfCheck = true)
    (hef : earlyOptFlat f = ef)
    (hsupp : ef.supportsSource lt = true)
    (hmf : midStageFlatWith lt h.crossData ef = mf)
    (hext : TFlat.ext mf.body = ext)
    (hlow : lowerFlatFnPost I h ext mf = .ok c)
    (hbnd : checkAndBoundExt I raBytes exits nX extCallees h ext = some b)
    (hrest : compileModuleFlat I lt raBytes (((mf.name, mf.as, mf.rs), b) :: extCallees)
      exits nX fs hs = .ok (cs, bs)) :
    compileModuleFlat I lt raBytes extCallees exits nX (f :: fs) (h :: hs) =
      .ok (c ++ cs, (f.name, b) :: bs) := by
  dsimp only [compileModuleFlat]
  rw [hwf, hef, hsupp, hmf, hext]
  dsimp only [lowerFlatFnPost] at hlow
  cases hl : Rega.lowerFlatFn I h ext mf with
  | error e => simp [hl] at hlow
  | ok c0 =>
    simp only [hl, Except.ok.injEq] at hlow
    subst hlow
    rw [hbnd]
    simp [hrest]

end LeanQbe.T
