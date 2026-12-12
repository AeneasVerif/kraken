module

public import LeanQbe.T.FlatDirect
public import LeanQbe.T.LegalFlat
public import LeanQbe.T.RegaFlat
public import LeanQbe.T.Opt
public import LeanQbe.T.OptFlatValue
public import LeanQbe.T.OptFlatMem
public import LeanQbe.T.OptFlatLoadGather
public import LeanQbe.T.OptFlatCfg
public import LeanQbe.T.OptFlatPathCond
public import LeanQbe.T.OptFlatBranch
public import LeanQbe.T.OptFlatLoop
public import LeanQbe.T.SimplifyGroupPlan
public import LeanQbe.T.Peel

/-!
# Staged `TFlat`-Direct Compilation Driver (`MainFlat`)

Implements first-order `TFlat` equivalents of the mid-end and end-to-end compilation pipeline:

* Native `TFlat` structural/gate/value/mem/CFG/address/path passes: `TFlat.assumeElim`,
  `TFlat.mergeRets`, `OptFlatValue.{foldFlat,copyFlat,canonFlat,gvnFlat}`,
  `OptFlatMem.{memLoadFlat,assumeBitsFlat,divConstFlat}`,
  `OptFlatCfg.{dcePFlat,deadLoadElimFlat,ifOptFlat}`,
  `AddrRangeOpt.addrRangeOptFlat`, `OptFlatPathCond.pathCondOptFlat`,
  `OptFlatBranch.{condThreadPassFlat,tailDupFlat}`, `SgpImpl.simplifyGroupPlanFlat`,
  `Peel.peelFlat`, `TFlat.zeroPeelWith`, `licmFlat`, `loopRotateFlat`.
* End-to-end entry points matching `Fn.earlyOpt`, `Fn.midFromEarly`, `compileFn`, and
  `compileModule`: `earlyOptFlat`, `midStageFlat`, `compileFlatFn`, `compileModuleFlat`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T

/-! ## 1. Direct `TFlat` Passes (`assumeElim`, `mergeRets`, `divConst`, CFG/Loop Gates) -/

/-- Direct `TFlat` `assumeElim` entry point. -/
def assumeElimFlat {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  tf.assumeElim

/-- Direct `TFlat` `mergeRets` entry point. -/
def mergeRetsFlat {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  tf.mergeRets

/-- Native `TFlat` `simplifyGroupFast` matching
`reifyFunc (Func.simplifyGroupFast (denoteFunc tf))`. -/
def simplifyGroupFastFlat (as : List Ty) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  if hasSimpGroup tf then
    SgpImpl.simplifyGroupPlanFlat as tf
  else tf

/-- Native `TFlat` `peelFastWith` matching
`reifyFunc (Func.peelFastWith budget maxSize (denoteFunc tf))`. -/
def peelFastWithFlat (budget maxSize : Nat) (as : List Ty) {rs : List Ty} (tf : TFlat rs) :
    TFlat rs :=
  if 0 < tflatLoops tf && tflatLoops tf ≤ 1 && tflatSize tf ≤ maxSize then
    Peel.peelFlat as tf budget
  else tf

/-- Native `TFlat` `peelFast` matching `reifyFunc (Func.peelFast (denoteFunc tf) budget)`. -/
def peelFastFlat (as : List Ty) {rs : List Ty} (tf : TFlat rs) (budget : Nat := 24) :
    TFlat rs :=
  peelFastWithFlat budget 40 as tf

/-- Config-gated multi-round `dcePWithFlat` (skips extra rounds when
`cfg.skipLeafLoopPasses && !hasAnyGroup tf`). -/
def dcePFlatCfg (cfg : OptConfig) (as : List Ty) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  if cfg.dceP then
    let rds := if cfg.skipLeafLoopPasses && !hasAnyGroup tf then 0 else cfg.dcePRounds
    OptFlatCfg.dcePWithFlat true false rds as tf
  else tf

/-- Native `TFlat` `licm` (pure + read-only hoisting) via `OptFlatLoop.licmFlat`. -/
def licmFlat (as : List Ty) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  OptFlatLoop.licmFlat as tf

/-- Native `TFlat` loop rotation via `OptFlatLoop.loopRotateFlat`. -/
def loopRotateFlat (as : List Ty) {rs : List Ty} (tf : TFlat rs)
    (cfg : LoopRotate.RotConfig := LoopRotate.defaultRotConfig) : TFlat rs :=
  OptFlatLoop.loopRotateFlat as tf cfg

/-! ## 2. Native `OptFlat{AddrRange,PathCond}` & Gated Bridges (`condThreadPass`, `tailDup`) -/

/-- Native `TFlat` loop-aware address reassociation and range-check collapse
(`addrRangeOptWith`). -/
def addrRangeOptFlatWith (foldDisp : Bool) (as : List Ty) {rs : List Ty} (tf : TFlat rs) :
    TFlat rs :=
  AddrRangeOpt.addrRangeOptFlatWith foldDisp as tf

/-- Native `TFlat` loop-aware address reassociation and range-check collapse (`addrRangeOpt`). -/
def addrRangeOptFlat (as : List Ty) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  addrRangeOptFlatWith false as tf

/-- Native `TFlat` dominating path-fact and known-condition pass (`pathCondOpt`). -/
def pathCondOptFlat (as : List Ty) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  OptFlatPathCond.pathCondOptFlat as tf

/-- Native `TFlat` `condThreadPass` matching `reifyFunc (Func.condThreadPass (denoteFunc tf))`. -/
def condThreadPassFlat (as : List Ty) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  OptFlatBranch.condThreadPassFlat as tf

/-- `condThreadLateOptFlat` parameterized by optional precomputed `CrossPlan` pair.
Reduces definitionally to `condThreadLateOptFlat as tf` when `plans? = none`. -/
def condThreadLateOptFlatWith
    (plans? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    (as : List Ty) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  condThreadPassFlat as (OptFlatPathCond.pathCondOptFlatWith plans? as tf)

/-- `condThreadLateOpt` (`OptFlatPathCond.pathCondOptFlat` + `TFlat`-gated `condThreadPassFlat`). -/
def condThreadLateOptFlat (as : List Ty) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  condThreadLateOptFlatWith none as tf

/-- Native `TFlat` `tailDup` matching `reifyFunc (Func.tailDup (denoteFunc tf) cfg)`. -/
def tailDupFlat (as : List Ty) {rs : List Ty} (tf : TFlat rs)
    (cfg : TailDup.TailDupConfig := {}) : TFlat rs :=
  OptFlatBranch.tailDupFlat as tf cfg

/-! ## 3. End-to-End `earlyOptFlat`, `midStageFlat`, `compileFlatFn`, `compileModuleFlat` -/

/-- First-order mirror of `Fn.earlyOptWith cfg`. -/
def earlyOptFlatWith (cfg : OptConfig) (f : TFlatFn) : TFlatFn :=
  ⟨f.name, f.as, f.rs,
    if !cfg.enableEarly then f.body
    else
      let tf0 := OptFlatValue.foldFlat f.as (OptFlatValue.copyFlat f.as
        (OptFlatValue.gvnFlat f.as (OptFlatValue.copyFlat f.as
          (OptFlatValue.canonFlat f.as (OptFlatValue.foldFlat f.as f.body)))))
      let tf1 :=
        if cfg.ifOpt && (!cfg.skipLeafLoopPasses || hasAnyGroup tf0) then
          OptFlatCfg.ifOptFlat false f.as tf0
        else tf0
      let tf2 := if cfg.simplifyGroup then simplifyGroupFastFlat f.as tf1 else tf1
      let tf3 :=
        if cfg.peel then peelFastWithFlat cfg.peelBudget cfg.peelMaxSize f.as tf2 else tf2
      let tf4 :=
        if cfg.zeroPeel && (!cfg.skipLeafLoopPasses || hasAnyGroup tf3) then
          TFlat.zeroPeelWith { peelBudget := cfg.zeroPeelBudget } tf3
        else tf3
      let tf5 := OptFlatValue.foldFlat f.as (OptFlatValue.copyFlat f.as tf4)
      dcePFlatCfg cfg f.as tf5⟩

/-- First-order mirror of `Fn.earlyOpt`. -/
def earlyOptFlat (f : TFlatFn) : TFlatFn :=
  earlyOptFlatWith {} f

/-- Config- and plan-parameterized native `TFlat` post-`tailDup` cleanup matching
`reifyFunc (Func.lateTailCleanWithCfg cfg p34? (denoteFunc tf))`. -/
def lateTailCleanFlatWithCfg (cfg : OptConfig)
    (p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    (as : List Ty) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  let loops := tflatLoops tf
  if loops > 0 || tflatSize tf ≥ cfg.lateTailMinSize then
    let tf1 := if cfg.gvn then OptFlatValue.gvnFlat as tf else tf
    let tf2 := if cfg.memLoad then OptFlatMem.memLoadFlat as tf1 else tf1
    let tf3 :=
      if cfg.licm && (!cfg.skipLeafLoopPasses || hasAnyGroup tf) then
        OptFlatLoop.licmPureFlat as tf2
      else tf2
    let tf4 := OptFlatValue.foldFlat as tf3
    let tf5 :=
      if cfg.pathCond && loops > 0 && tflatSize tf ≥ cfg.pathCondMinSize then
        OptFlatValue.foldFlat as (OptFlatPathCond.pathCondOptFlatWith p34? as tf4)
      else tf4
    if cfg.dceP then
      let rds := if cfg.skipLeafLoopPasses && !hasAnyGroup tf then 0 else cfg.dcePRounds
      OptFlatCfg.dcePWithFlat true false rds as tf5
    else tf5
  else tf

/-- `lateTailCleanFlat` parameterized by an optional precomputed `(p3, p4)` `CrossPlan` pair. -/
def lateTailCleanFlatWith
    (p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    (as : List Ty) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  lateTailCleanFlatWithCfg {} p34? as tf

/-- Native `TFlat` post-`tailDup` cleanup matching
`reifyFunc (Func.lateTailClean (denoteFunc tf))`. -/
def lateTailCleanFlat (as : List Ty) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  lateTailCleanFlatWith none as tf

/-- Synthesize `(p1, p2)` `CrossPlan`s alongside `OptFlatPathCond.pathCondOptFlat as tf`. -/
def synthesizePathCondCrossFlat (as : List Ty) {rs : List Ty} (tf : TFlat rs) :
    (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan) × TFlat rs :=
  if CondThreadOpt.tflatHasGroup tf then
    let p1 := CondThreadOpt.planCrossOpt as tf
    let t1 := OptFlatPathCond.crossWithPlanFlat as p1 tf
    let p2 := CondThreadOpt.planCrossOpt as t1
    ((p1, p2), OptFlatPathCond.crossWithPlanFlat as p2 t1)
  else
    ((.leaf, .leaf), OptFlatPathCond.pathCondCoreFlat as tf)

/-- Synthesize optional `(p3, p4)` `CrossPlan`s during `lateTailCleanFlatWithCfg`, returning
`(p34?, tfClean)` matching `lateTailCleanFlatWithCfg cfg none as tf` verbatim. -/
def lateTailCleanSynthesizeCrossFlatWithCfg (cfg : OptConfig)
    (as : List Ty) {rs : List Ty} (tf : TFlat rs) :
    Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan) × TFlat rs :=
  let loops := tflatLoops tf
  if loops > 0 || tflatSize tf ≥ cfg.lateTailMinSize then
    let tf1 := if cfg.gvn then OptFlatValue.gvnFlat as tf else tf
    let tf2 := if cfg.memLoad then OptFlatMem.memLoadFlat as tf1 else tf1
    let tf3 :=
      if cfg.licm && (!cfg.skipLeafLoopPasses || hasAnyGroup tf) then
        OptFlatLoop.licmPureFlat as tf2
      else tf2
    let tf4 := OptFlatValue.foldFlat as tf3
    let pc :=
      if cfg.pathCond && loops > 0 && tflatSize tf ≥ cfg.pathCondMinSize then
        let r := synthesizePathCondCrossFlat as tf4
        (some r.1, OptFlatValue.foldFlat as r.2)
      else
        (none, tf4)
    let tf6 :=
      if cfg.dceP then
        let rds := if cfg.skipLeafLoopPasses && !hasAnyGroup tf then 0 else cfg.dcePRounds
        OptFlatCfg.dcePWithFlat true false rds as pc.2
      else pc.2
    (pc.1, tf6)
  else (none, tf)

/-- Pre-`condThread` prefix (`legalFlat` through `loopRotateFlat`) of `midStageFlatCore cfg lt`,
exported directly for `SegCertOracleCommon.preEvalOneOracleFn` so oracle `CrossPlan` synthesis
never drifts from `midStageFlatCore`. -/
def midStagePreCrossFlat (cfg : OptConfig) (lt : LegalTarget) (ef : TFlatFn) :
    TFlat (lt.legalSig ef.rs) :=
  let as' := lt.legalSig ef.as
  let tf0 := legalFlat lt (as := ef.as) ef.body
  if !cfg.enableLate then tf0
  else
    let tf1a := OptFlatValue.canonFlat as' (OptFlatValue.foldFlat as' tf0)
    let tf1b := if cfg.divConst then OptFlatMem.divConstFlat as' tf1a else tf1a
    let tf1 := OptFlatValue.copyFlat as' tf1b
    let tf2a := if cfg.memLoad then OptFlatMem.memLoadFlat as' tf1 else tf1
    let tf2g := if cfg.loadGather then OptFlatLoadGather.loadGatherFlat as' tf2a else tf2a
    let tf2b := if cfg.gvn then OptFlatValue.gvnFlat as' tf2g else tf2g
    let tf2c := if cfg.assumeBits then OptFlatMem.assumeBitsFlat as' tf2b else tf2b
    let tf2 := OptFlatValue.foldFlat as' tf2c
    let tf3a := if cfg.ifOpt then OptFlatCfg.ifOptFlat true as' tf2 else tf2
    let tf3b := if cfg.simplifyGroup then simplifyGroupFastFlat as' tf3a else tf3a
    let tf3c := if cfg.assumeElim then assumeElimFlat tf3b else tf3b
    let tf3d := if cfg.deadLoadElim then OptFlatCfg.deadLoadElimFlat as' tf3c else tf3c
    let tf3e := OptFlatValue.foldFlat as' tf3d
    let tf3ec :=
      if cfg.copyWiden && (!cfg.skipLeafLoopPasses || hasAnyGroup tf3e) then
        TFlat.copyWidenWith { useVec16 := lt.keepsPacked v4i32 } tf3e
      else tf3e
    let tf3f := if cfg.addrRange then addrRangeOptFlatWith lt.foldAddrDisp as' tf3ec else tf3ec
    let tf3 := if cfg.gvn then OptFlatValue.gvnFlat as' tf3f else tf3f
    let tf4a :=
      if cfg.licm && (!cfg.skipLeafLoopPasses || hasAnyGroup tf3) then licmFlat as' tf3 else tf3
    let tf4b := dcePFlatCfg cfg as' tf4a
    if cfg.loopRotate && (!cfg.skipLeafLoopPasses || 0 < tflatLoops tf4b) then
      loopRotateFlat as' tf4b
    else tf4b

/-- Complete `midStageFlatCore cfg lt` from `tf4 = midStagePreCrossFlat cfg lt ef`, optionally
synthesizing packed `CrossPlan` `crossData` when `emitCross` holds without re-running the
pre-`condThread` pipeline when `emitCross = false`. -/
def midStageSynthesizeCrossFlat (cfg : OptConfig) (lt : LegalTarget) (emitCross : Bool)
    (ef : TFlatFn) (tf4 : TFlat (lt.legalSig ef.rs)) : TFlatFn × List Nat :=
  let as' := lt.legalSig ef.as
  let rs' := lt.legalSig ef.rs
  if !cfg.enableLate then
    (⟨ef.name, as', rs', tf4⟩, [])
  else if emitCross && cfg.condThread && CondThreadOpt.tflatHasGroup tf4 then
    let p1 := CondThreadOpt.planCrossOpt as' tf4
    let t1 := OptFlatPathCond.crossWithPlanFlat as' p1 tf4
    let p2 := CondThreadOpt.planCrossOpt as' t1
    let tf5a := condThreadPassFlat as' (OptFlatPathCond.crossWithPlanFlat as' p2 t1)
    let tf5b := OptFlatValue.foldFlat as' tf5a
    let tf5c := dcePFlatCfg cfg as' tf5b
    let tf5d :=
      if cfg.tailDup && (!cfg.skipLeafLoopPasses || hasAnyGroup tf5c) then
        tailDupFlat as' tf5c
      else tf5c
    let clean := lateTailCleanSynthesizeCrossFlatWithCfg cfg as' tf5d
    let tf5 := if cfg.mergeRets then mergeRetsFlat clean.2 else clean.2
    let packed := 6 :: CondThreadOpt.packCrossBytes (CondThreadOpt.encodeCrossPlans p1 p2 clean.1)
    (⟨ef.name, as', rs', tf5⟩, packed)
  else
    let tf5a := if cfg.condThread then condThreadLateOptFlatWith none as' tf4 else tf4
    let tf5b := OptFlatValue.foldFlat as' tf5a
    let tf5c := dcePFlatCfg cfg as' tf5b
    let tf5d :=
      if cfg.tailDup && (!cfg.skipLeafLoopPasses || hasAnyGroup tf5c) then
        tailDupFlat as' tf5c
      else tf5c
    let tf5e := lateTailCleanFlatWithCfg cfg none as' tf5d
    let tf5 := if cfg.mergeRets then mergeRetsFlat tf5e else tf5e
    (⟨ef.name, as', rs', tf5⟩, [])

/-- Config- and plan-parameterized post-`earlyOpt` first-order mid-end mirror of
`Fn.midStageWithCfg cfg lt p12? p34?`. -/
def midStageFlatCore (cfg : OptConfig) (lt : LegalTarget)
    (p12? p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    (ef : TFlatFn) : TFlatFn :=
  let as' := lt.legalSig ef.as
  let rs' := lt.legalSig ef.rs
  let tf0 := legalFlat lt (as := ef.as) ef.body
  ⟨ef.name, as', rs',
    if !cfg.enableLate then tf0
    else
      let tf1a := OptFlatValue.canonFlat as' (OptFlatValue.foldFlat as' tf0)
      let tf1b := if cfg.divConst then OptFlatMem.divConstFlat as' tf1a else tf1a
      let tf1 := OptFlatValue.copyFlat as' tf1b
      let tf2a := if cfg.memLoad then OptFlatMem.memLoadFlat as' tf1 else tf1
      let tf2g := if cfg.loadGather then OptFlatLoadGather.loadGatherFlat as' tf2a else tf2a
      let tf2b := if cfg.gvn then OptFlatValue.gvnFlat as' tf2g else tf2g
      let tf2c := if cfg.assumeBits then OptFlatMem.assumeBitsFlat as' tf2b else tf2b
      let tf2 := OptFlatValue.foldFlat as' tf2c
      let tf3a := if cfg.ifOpt then OptFlatCfg.ifOptFlat true as' tf2 else tf2
      let tf3b := if cfg.simplifyGroup then simplifyGroupFastFlat as' tf3a else tf3a
      let tf3c := if cfg.assumeElim then assumeElimFlat tf3b else tf3b
      let tf3d := if cfg.deadLoadElim then OptFlatCfg.deadLoadElimFlat as' tf3c else tf3c
      let tf3e := OptFlatValue.foldFlat as' tf3d
      let tf3ec :=
        if cfg.copyWiden && (!cfg.skipLeafLoopPasses || hasAnyGroup tf3e) then
          TFlat.copyWidenWith { useVec16 := lt.keepsPacked v4i32 } tf3e
        else tf3e
      let tf3f := if cfg.addrRange then addrRangeOptFlatWith lt.foldAddrDisp as' tf3ec else tf3ec
      let tf3 := if cfg.gvn then OptFlatValue.gvnFlat as' tf3f else tf3f
      let tf4a :=
        if cfg.licm && (!cfg.skipLeafLoopPasses || hasAnyGroup tf3) then licmFlat as' tf3 else tf3
      let tf4b := dcePFlatCfg cfg as' tf4a
      let tf4 :=
        if cfg.loopRotate && (!cfg.skipLeafLoopPasses || 0 < tflatLoops tf4b) then
          loopRotateFlat as' tf4b
        else tf4b
      let tf5a := if cfg.condThread then condThreadLateOptFlatWith p12? as' tf4 else tf4
      let tf5b := OptFlatValue.foldFlat as' tf5a
      let tf5c := dcePFlatCfg cfg as' tf5b
      let tf5d :=
        if cfg.tailDup && (!cfg.skipLeafLoopPasses || hasAnyGroup tf5c) then
          tailDupFlat as' tf5c
        else tf5c
      let tf5e := lateTailCleanFlatWithCfg cfg p34? as' tf5d
      if cfg.mergeRets then mergeRetsFlat tf5e else tf5e⟩

/-- First-order mirror of `Fn.midFromEarlyWithCfg cfg lt crossData ef`. -/
def midStageFlatWithCfg (cfg : OptConfig) (lt : LegalTarget) (crossData : List Nat)
    (ef : TFlatFn) : TFlatFn :=
  if !cfg.enableLate || crossData.isEmpty then
    midStageFlatCore cfg lt none none ef
  else
    match CondThreadOpt.decodeCrossPlans crossData with
    | none => midStageFlatCore cfg lt none none ef
    | some (p1, p2, p34?) => midStageFlatCore cfg lt (some (p1, p2)) p34? ef

/-- First-order mirror of `Fn.midFromEarly` (matching `Fn.midStage` stages verbatim). -/
def midStageFlat (lt : LegalTarget) (ef : TFlatFn) : TFlatFn :=
  midStageFlatCore {} lt none none ef

/-- First-order mirror of `Fn.midFromEarlyWith`: decodes optional `crossData` hints to bypass
kernel `planCrossOpt` synthesis while staying definitionally equal to `midStageFlat lt ef` when
`crossData = []` or decoding returns `none`. -/
def midStageFlatWith (lt : LegalTarget) (crossData : List Nat) (ef : TFlatFn) : TFlatFn :=
  midStageFlatWithCfg {} lt crossData ef

/-- Run `Rega.lowerFlatFn` followed by the target's optional `postPair` peephole pass. -/
def lowerFlatFnPost (I : Isa) (h : I.Hints) (ext : Rega.Ext) (mf : TFlatFn) :
    Except String (List I.Directive) :=
  match Rega.lowerFlatFn I h ext mf with
  | .ok c => .ok (I.postPair c)
  | .error e => .error e

/-- Config-parameterized single-function compilation (`earlyOptFlatWith cfg →
midStageFlatWithCfg cfg → TFlat.ext → Rega.lowerFlatFn → I.postPair`). -/
def compileFlatFnWithCfg (cfg : OptConfig) (I : Isa) (lt : LegalTarget) (h : I.Hints)
    (f : TFlatFn) : Except String (List I.Directive) :=
  if !f.wfCheck then .error s!"{f.name}: flat wfCheck failed"
  else
    let mf := midStageFlatWithCfg cfg lt h.crossData (earlyOptFlatWith cfg f)
    lowerFlatFnPost I h (TFlat.ext mf.body) mf

/-- Compile a single `TFlatFn` through `earlyOptFlat → midStageFlat → TFlat.ext →
`Rega.lowerFlatFn → I.postPair`. -/
def compileFlatFn (I : Isa) (lt : LegalTarget) (h : I.Hints) (f : TFlatFn) :
    Except String (List I.Directive) :=
  if !f.wfCheck then .error s!"{f.name}: flat wfCheck failed"
  else
    let mf := midStageFlat lt (earlyOptFlat f)
    lowerFlatFnPost I h (TFlat.ext mf.body) mf

/-- Config-parameterized first-order mirror of `compileModuleWithCfg` over `List TFlatFn`. -/
def compileModuleFlatWithCfg (cfg : OptConfig) (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat) :
    List TFlatFn → List I.Hints → Except String (List I.Directive × List (Sym × Nat))
  | [], [] => .ok ([], [])
  | f :: fs, h :: hs =>
    if !f.wfCheck then .error s!"{f.name}: flat wfCheck failed"
    else
      let ef := earlyOptFlatWith cfg f
      if ef.supportsSource lt then
        let mf := midStageFlatWithCfg cfg lt h.crossData ef
        let ext := TFlat.ext mf.body
        match Rega.lowerFlatFn I h ext mf,
              checkAndBoundExt I raBytes exits nX extCallees h ext with
        | .ok c, some b =>
          match compileModuleFlatWithCfg cfg I lt raBytes
              (((mf.name, mf.as, mf.rs), b) :: extCallees) exits nX fs hs with
          | .ok (cs, bs) => .ok (I.postPair c ++ cs, (f.name, b) :: bs)
          | .error e => .error e
        | .error e, _ => .error s!"{f.name}: {e}"
        | _, none => .error s!"{f.name}: unknown callee, undeclared exit, or stack overflow"
      else
        .error s!"{f.name}: unsupported source op for target"
  | _, _ => .error "compileModuleFlatWithCfg: fn/hints length mismatch"

/-- First-order mirror of `compileModule` over `List TFlatFn`. -/
def compileModuleFlat (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat) :
    List TFlatFn → List I.Hints → Except String (List I.Directive × List (Sym × Nat))
  | [], [] => .ok ([], [])
  | f :: fs, h :: hs =>
    if !f.wfCheck then .error s!"{f.name}: flat wfCheck failed"
    else
      let ef := earlyOptFlat f
      if ef.supportsSource lt then
        let mf := midStageFlatWith lt h.crossData ef
        let ext := TFlat.ext mf.body
        match Rega.lowerFlatFn I h ext mf,
              checkAndBoundExt I raBytes exits nX extCallees h ext with
        | .ok c, some b =>
          match compileModuleFlat I lt raBytes (((mf.name, mf.as, mf.rs), b) :: extCallees)
              exits nX fs hs with
          | .ok (cs, bs) => .ok (I.postPair c ++ cs, (f.name, b) :: bs)
          | .error e => .error e
        | .error e, _ => .error s!"{f.name}: {e}"
        | _, none => .error s!"{f.name}: unknown callee, undeclared exit, or stack overflow"
      else
        .error s!"{f.name}: unsupported source op for target"
  | _, _ => .error "compileModuleFlat: fn/hints length mismatch"

/-! ## 4. Table-Aware (`*Tables`) First-Order `TFlat` Driver Siblings (`IC-4a`) -/

/-- Direct table-aware target-support check on a `TFlatFn`, matching
`f.toFn.body.supportsSourceTables lt`. -/
def TFlatFn.supportsSourceTables (lt : LegalTarget) (f : TFlatFn) : Bool :=
  lt.valid && f.as.all lt.supportsTy && f.rs.all lt.supportsTy && f.body.supportsSourceTables lt

mutual
/-- Direct `TFlat` mirror of `Expr.tablesAux`, collecting deduplicated `CallTable`s reachable
during `Rega.lowerFlatExpr` traversal (pruning the dead arm of `.jnz (.imm b)`). -/
def TFlat.tablesAux {rs : List Ty} : TFlat rs → List CallTable → List CallTable
  | .let_ _ k, acc => k.tablesAux acc
  | .roAddr _ k, acc | .fnAddr _ k, acc => k.tablesAux acc
  | .load _ _ k, acc => k.tablesAux acc
  | .store _ _ k, acc => k.tablesAux acc
  | .call _ _ _ k _, acc => k.tablesAux acc
  | .callTable tbl _ _ _ k, acc => k.tablesAux (addCallTable tbl acc)
  | .callInd _ _ _ k, acc => k.tablesAux acc
  | .stackalloc _ _ _ b k, acc => k.tablesAux (b.tablesAux acc)
  | .jnz (.imm b) t e, acc =>
    if b then t.tablesAux acc else e.tablesAux acc
  | .jnz (.var _) t e, acc =>
    t.tablesAux (e.tablesAux acc)
  | .jump _ _, acc | .ret _, acc | .exit _ _, acc | .hlt, acc => acc
  | .group bodies k, acc =>
    bodies.tablesAux (k.tablesAux acc)

/-- Block-list companion of `TFlat.tablesAux`. -/
def TBlocks.tablesAux {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → List CallTable → List CallTable
  | _, .nil, acc => acc
  | _, .cons b bs, acc => bs.tablesAux (b.tablesAux acc)
end

/-- Extract deduplicated `CallTable`s directly from a `TFlat` body. -/
def TFlat.tables {rs : List Ty} (tf : TFlat rs) : List CallTable :=
  (tf.tablesAux []).reverse

/-- Config- and plan-parameterized table-aware post-`earlyOpt` first-order mid-end mirror of
`Fn.midStageWithCfgTables cfg lt p12? p34?`. -/
def midStageFlatCoreTables (cfg : OptConfig) (lt : LegalTarget)
    (p12? p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    (ef : TFlatFn) : TFlatFn :=
  let as' := lt.legalSig ef.as
  let rs' := lt.legalSig ef.rs
  let tf0 := legalFlatTables lt (as := ef.as) ef.body
  ⟨ef.name, as', rs',
    if !cfg.enableLate then tf0
    else
      let tf1a := OptFlatValue.canonFlat as' (OptFlatValue.foldFlat as' tf0)
      let tf1b := if cfg.divConst then OptFlatMem.divConstFlat as' tf1a else tf1a
      let tf1 := OptFlatValue.copyFlat as' tf1b
      let tf2a := if cfg.memLoad then OptFlatMem.memLoadFlat as' tf1 else tf1
      let tf2g := if cfg.loadGather then OptFlatLoadGather.loadGatherFlat as' tf2a else tf2a
      let tf2b := if cfg.gvn then OptFlatValue.gvnFlat as' tf2g else tf2g
      let tf2c := if cfg.assumeBits then OptFlatMem.assumeBitsFlat as' tf2b else tf2b
      let tf2 := OptFlatValue.foldFlat as' tf2c
      let tf3a := if cfg.ifOpt then OptFlatCfg.ifOptFlat true as' tf2 else tf2
      let tf3b := if cfg.simplifyGroup then simplifyGroupFastFlat as' tf3a else tf3a
      let tf3c := if cfg.assumeElim then assumeElimFlat tf3b else tf3b
      let tf3d := if cfg.deadLoadElim then OptFlatCfg.deadLoadElimFlat as' tf3c else tf3c
      let tf3e := OptFlatValue.foldFlat as' tf3d
      let tf3ec :=
        if cfg.copyWiden && (!cfg.skipLeafLoopPasses || hasAnyGroup tf3e) then
          TFlat.copyWidenWith { useVec16 := lt.keepsPacked v4i32 } tf3e
        else tf3e
      let tf3f := if cfg.addrRange then addrRangeOptFlatWith lt.foldAddrDisp as' tf3ec else tf3ec
      let tf3 := if cfg.gvn then OptFlatValue.gvnFlat as' tf3f else tf3f
      let tf4a :=
        if cfg.licm && (!cfg.skipLeafLoopPasses || hasAnyGroup tf3) then licmFlat as' tf3 else tf3
      let tf4b := dcePFlatCfg cfg as' tf4a
      let tf4 :=
        if cfg.loopRotate && (!cfg.skipLeafLoopPasses || 0 < tflatLoops tf4b) then
          loopRotateFlat as' tf4b
        else tf4b
      let tf5a := if cfg.condThread then condThreadLateOptFlatWith p12? as' tf4 else tf4
      let tf5b := OptFlatValue.foldFlat as' tf5a
      let tf5c := dcePFlatCfg cfg as' tf5b
      let tf5d :=
        if cfg.tailDup && (!cfg.skipLeafLoopPasses || hasAnyGroup tf5c) then
          tailDupFlat as' tf5c
        else tf5c
      let tf5e := lateTailCleanFlatWithCfg cfg p34? as' tf5d
      if cfg.mergeRets then mergeRetsFlat tf5e else tf5e⟩

/-- First-order mirror of `Fn.midFromEarlyWithCfgTables cfg lt crossData ef`. -/
def midStageFlatWithCfgTables (cfg : OptConfig) (lt : LegalTarget) (crossData : List Nat)
    (ef : TFlatFn) : TFlatFn :=
  if !cfg.enableLate || crossData.isEmpty then
    midStageFlatCoreTables cfg lt none none ef
  else
    match CondThreadOpt.decodeCrossPlans crossData with
    | none => midStageFlatCoreTables cfg lt none none ef
    | some (p1, p2, p34?) => midStageFlatCoreTables cfg lt (some (p1, p2)) p34? ef

/-- First-order mirror of `Fn.midFromEarlyTables`. -/
def midStageFlatTables (lt : LegalTarget) (ef : TFlatFn) : TFlatFn :=
  midStageFlatCoreTables {} lt none none ef

/-- First-order mirror of `Fn.midFromEarlyWithTables`. -/
def midStageFlatWithTables (lt : LegalTarget) (crossData : List Nat) (ef : TFlatFn) : TFlatFn :=
  midStageFlatWithCfgTables {} lt crossData ef

/-- Run `Rega.lowerFlatFnTables` followed by `I.postPair`. -/
def lowerFlatFnPostTables (I : Isa) (h : I.Hints) (ext : Rega.Ext) (mf : TFlatFn)
    (tables : List CallTable) : Except String (List I.Directive) :=
  match Rega.lowerFlatFnTables I h ext mf tables with
  | .ok c => .ok (I.postPair c)
  | .error e => .error e

/-- Config-parameterized single-function table-aware flat compilation. -/
def compileFlatFnWithCfgTables (cfg : OptConfig) (I : Isa) (lt : LegalTarget) (h : I.Hints)
    (f : TFlatFn) : Except String (List I.Directive) :=
  if !f.wfCheck then .error s!"{f.name}: flat wfCheck failed"
  else
    let mf := midStageFlatWithCfgTables cfg lt h.crossData (earlyOptFlatWith cfg f)
    lowerFlatFnPostTables I h (TFlat.ext mf.body) mf (TFlat.tables mf.body)

/-- Table-aware single-function `TFlatFn` compilation matching `compileFnTables`. -/
def compileFlatFnTables (I : Isa) (lt : LegalTarget) (h : I.Hints) (f : TFlatFn) :
    Except String (List I.Directive) :=
  if !f.wfCheck then .error s!"{f.name}: flat wfCheck failed"
  else
    let mf := midStageFlatTables lt (earlyOptFlat f)
    lowerFlatFnPostTables I h (TFlat.ext mf.body) mf (TFlat.tables mf.body)

/-- Per-chunk first-order mirror of `compileModuleWithCfgTablesAux` over `List TFlatFn`. -/
def compileModuleFlatWithCfgTablesAux (cfg : OptConfig) (I : Isa) (lt : LegalTarget)
    (raBytes : Nat) (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (tables : List CallTable) :
    List TFlatFn → List I.Hints → Except String (List I.Directive × List (Sym × Nat))
  | [], [] => .ok ([], [])
  | f :: fs, h :: hs =>
    if !f.wfCheck then .error s!"{f.name}: flat wfCheck failed"
    else
      let ef := earlyOptFlatWith cfg f
      if ef.supportsSourceTables lt then
        let mf := midStageFlatWithCfgTables cfg lt h.crossData ef
        let ext := TFlat.ext mf.body
        let ftbls := TFlat.tables mf.body
        if checkTablesIn ftbls tables then
          match Rega.lowerFlatFnTables I h ext mf ftbls,
                checkAndBoundExtTables I raBytes exits nX extCallees h ext ftbls with
          | .ok c, some b =>
            match compileModuleFlatWithCfgTablesAux cfg I lt raBytes
                (((mf.name, mf.as, mf.rs), b) :: extCallees) exits nX tables fs hs with
            | .ok (cs, bs) => .ok (I.postPair c ++ cs, (f.name, b) :: bs)
            | .error e => .error e
          | .error e, _ => .error s!"{f.name}: {e}"
          | _, none => .error s!"{f.name}: unknown callee, undeclared exit, or stack overflow"
        else
          .error s!"{f.name}: undeclared call table"
      else
        .error s!"{f.name}: unsupported source op for target"
  | _, _ => .error "compileModuleFlatWithCfgTables: fn/hints length mismatch"

/-- Config-parameterized first-order mirror of `compileModuleWithCfgTables`. -/
def compileModuleFlatWithCfgTables (cfg : OptConfig) (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (tables : List CallTable) (fs : List TFlatFn) (hs : List I.Hints) :
    Except String (List I.Directive × List (Sym × Nat)) :=
  match compileModuleFlatWithCfgTablesAux cfg I lt raBytes extCallees exits nX tables fs hs with
  | .ok (cs, bs) => .ok (cs ++ emitTables I tables, bs)
  | .error e => .error e

/-- Per-chunk first-order mirror of `compileModuleTablesAux` over `List TFlatFn`. -/
def compileModuleFlatTablesAux (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (tables : List CallTable) :
    List TFlatFn → List I.Hints → Except String (List I.Directive × List (Sym × Nat))
  | [], [] => .ok ([], [])
  | f :: fs, h :: hs =>
    if !f.wfCheck then .error s!"{f.name}: flat wfCheck failed"
    else
      let ef := earlyOptFlat f
      if ef.supportsSourceTables lt then
        let mf := midStageFlatWithTables lt h.crossData ef
        let ext := TFlat.ext mf.body
        let ftbls := TFlat.tables mf.body
        if checkTablesIn ftbls tables then
          match Rega.lowerFlatFnTables I h ext mf ftbls,
                checkAndBoundExtTables I raBytes exits nX extCallees h ext ftbls with
          | .ok c, some b =>
            match compileModuleFlatTablesAux I lt raBytes
                (((mf.name, mf.as, mf.rs), b) :: extCallees) exits nX tables fs hs with
            | .ok (cs, bs) => .ok (I.postPair c ++ cs, (f.name, b) :: bs)
            | .error e => .error e
          | .error e, _ => .error s!"{f.name}: {e}"
          | _, none => .error s!"{f.name}: unknown callee, undeclared exit, or stack overflow"
        else
          .error s!"{f.name}: undeclared call table"
      else
        .error s!"{f.name}: unsupported source op for target"
  | _, _ => .error "compileModuleFlatTables: fn/hints length mismatch"

/-- First-order mirror of `compileModuleTables` over `List TFlatFn`. -/
def compileModuleFlatTables (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (tables : List CallTable) (fs : List TFlatFn) (hs : List I.Hints) :
    Except String (List I.Directive × List (Sym × Nat)) :=
  match compileModuleFlatTablesAux I lt raBytes extCallees exits nX tables fs hs with
  | .ok (cs, bs) => .ok (cs ++ emitTables I tables, bs)
  | .error e => .error e

end LeanQbe.T
