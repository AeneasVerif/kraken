/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean
public meta import LeanQbe.T.MainCertMeta
public meta import LeanQbe.T.BlockLayoutStaged

/-!
# Staged `BlockLayout` Kernel Certificate Elaborator (`MainCertLayoutStaged`)

Meta evaluator and kernel equality emitter for `BlockLayout.layoutDirs`, factoring out
chunked `planOrderCold`, `planOrderEdges`, `planOrderChainMerge`, and `emitPerm` /
`tryPlanDedup` / `emitPermDedup` staging so large Kissat functions (`300–500+` blocks) verify
cleanly within default kernel heartbeats and recursion depth without `Array.ofFn` `Nat.brecOn`
or `mergeSort` re-evaluation blowups.
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option genInjectivity false
set_option genSizeOf false

namespace LeanQbe.T

meta section

open Lean Elab Command Meta

/-! ## 1. Shared Compact IR/Expr & Loop Helpers -/

@[noinline] private def mkNamePath (base : Name) (s : String) : Name :=
  (s.splitOn ".").foldl Name.str base

@[noinline] private def tc (s : String) : Lean.Expr :=
  Lean.mkConst (mkNamePath (`LeanQbe ++ `T) s)

@[noinline] private def blc (s : String) : Lean.Expr :=
  Lean.mkConst (mkNamePath (`LeanQbe ++ `T ++ `BlockLayout) s)

@[noinline] private def natTyE : Lean.Expr := Lean.mkConst ``Nat
@[noinline] private def boolTyE : Lean.Expr := Lean.mkConst ``Bool
@[noinline] private def intTyE : Lean.Expr := Lean.mkConst ``Int
@[noinline] private def symTyE : Lean.Expr := tc "Sym"
@[noinline] private def weTyE : Lean.Expr := blc "WeightedEdge"
@[noinline] private def boolE (b : Bool) : Lean.Expr :=
  Lean.mkConst (if b then ``Bool.true else ``Bool.false)
@[noinline] private def listTyE (a : Lean.Expr) : Lean.Expr :=
  mkApp (Lean.mkConst ``List [.zero]) a
@[noinline] private def arrTyE (a : Lean.Expr) : Lean.Expr :=
  mkApp (Lean.mkConst ``Array [.zero]) a
@[noinline] private def optTyE (a : Lean.Expr) : Lean.Expr :=
  mkApp (Lean.mkConst ``Option [.zero]) a
@[noinline] private def prodTyE (a b : Lean.Expr) : Lean.Expr :=
  mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) a b
@[noinline] private def prodMkE (a b x y : Lean.Expr) : Lean.Expr :=
  mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) a b x y
@[noinline] private def fstE (a b p : Lean.Expr) : Lean.Expr :=
  mkApp3 (Lean.mkConst ``Prod.fst [.zero, .zero]) a b p
@[noinline] private def sndE (a b p : Lean.Expr) : Lean.Expr :=
  mkApp3 (Lean.mkConst ``Prod.snd [.zero, .zero]) a b p
@[noinline] private def eqTyE (ty l r : Lean.Expr) : Lean.Expr :=
  mkApp3 (Lean.mkConst ``Eq [.one]) ty l r
@[noinline] private def eqReflE (ty x : Lean.Expr) : Lean.Expr :=
  mkApp2 (Lean.mkConst ``Eq.refl [.one]) ty x
@[noinline] private def eqTransE (ty a b c h1 h2 : Lean.Expr) : Lean.Expr :=
  mkApp6 (Lean.mkConst ``Eq.trans [.one]) ty a b c h1 h2
@[noinline] private def listNilE (a : Lean.Expr) : Lean.Expr :=
  mkApp (Lean.mkConst ``List.nil [.zero]) a
@[noinline] private def listConsE (a h t : Lean.Expr) : Lean.Expr :=
  mkApp3 (Lean.mkConst ``List.cons [.zero]) a h t
@[noinline] private def listAppE (a x y : Lean.Expr) : Lean.Expr :=
  mkApp3 (Lean.mkConst ``List.append [.zero]) a x y
@[noinline] private def arrRepE (a n v : Lean.Expr) : Lean.Expr :=
  mkApp3 (Lean.mkConst ``Array.replicate [.zero]) a n v
@[noinline] private def rangeArrE (n : Lean.Expr) : Lean.Expr :=
  mkApp2 (Lean.mkConst ``List.toArray [.zero]) natTyE (mkApp (Lean.mkConst ``List.range) n)
@[noinline] private def decLeE (a b : Lean.Expr) : Lean.Expr :=
  mkApp2 (Lean.mkConst ``decide)
    (mkApp4 (Lean.mkConst ``LE.le [.zero]) natTyE (Lean.mkConst ``instLENat) a b)
    (mkApp2 (Lean.mkConst ``Nat.decLe) a b)
@[noinline] private def decGeE (a b : Lean.Expr) : Lean.Expr :=
  mkApp2 (Lean.mkConst ``decide)
    (mkApp4 (Lean.mkConst ``GE.ge [.zero]) natTyE (Lean.mkConst ``instLENat) a b)
    (mkApp2 (Lean.mkConst ``Nat.decLe) b a)
@[noinline] private def mask00E : Lean.Expr :=
  mkApp2 (blc "maskSet") (mkNatLit 0) (mkNatLit 0)
@[noinline] private def mkAppsT (s : String) (args : List Lean.Expr) : Lean.Expr :=
  args.foldl mkApp (tc s)
@[noinline] private def mkAppsBL (s : String) (args : List Lean.Expr) : Lean.Expr :=
  args.foldl mkApp (blc s)

@[noinline] private def addLayoutPrivDef (declNm : Name) (ty val : Lean.Expr) : CoreM Name :=
  withCurrHeartbeats do
    let pnm := Lean.mkPrivateName (← getEnv) declNm
    let decl := Declaration.defnDecl {
      name := pnm, levelParams := [], type := ty, value := val,
      hints := .abbrev, safety := .safe }
    addDecl decl
    modifyEnv (Lean.addNoncomputable · pnm)
    return pnm

@[noinline] private def addDefC (ns : Name) (s : String) (ty val : Lean.Expr) : CoreM Lean.Expr :=
  Lean.mkConst <$> addLayoutPrivDef (ns ++ Name.mkSimple s) ty val

@[noinline] private def addLayoutPrivEq (declNm : Name)
    (eqTy lhs rhs : Lean.Expr) : CoreM Name := do
  let pnm := Lean.mkPrivateName (← getEnv) declNm
  addKernelEqThm pnm eqTy lhs rhs .zero
  return pnm

@[noinline] private def addEqC (ns : Name) (s : String) (ty lhs rhs : Lean.Expr) :
    CoreM Lean.Expr :=
  Lean.mkConst <$> addLayoutPrivEq (ns ++ Name.mkSimple s) ty lhs rhs

@[noinline] private def addLayoutPrivThm (declNm : Name) (ty val : Lean.Expr) : CoreM Name := do
  let pnm := Lean.mkPrivateName (← getEnv) declNm
  addCertThm pnm ty val
  return pnm

@[noinline] private def addDefEq (ns : Name) (dn hn : String) (ty lit lhs : Lean.Expr) :
    CoreM (Lean.Expr × Lean.Expr) := do
  let c ← addDefC ns dn ty lit
  let h ← addEqC ns hn ty lhs c
  return (c, h)

@[noinline] private def foldIdxM {α : Type} (n : Nat) (init : α)
    (f : Nat → α → CoreM α) : CoreM α :=
  let rec go : Nat → Nat → α → CoreM α
    | 0, _, acc => pure acc
    | k + 1, i, acc => do
      let acc' ← f i acc
      go k (i + 1) acc'
  go n 0 init

@[noinline] private def chunkRangeStep {α β : Type} (start endIdx step : Nat) (st : α)
    (f : Nat → Nat → α → α × β) : α × Array β :=
  let rec go (fuel cur : Nat) (st : α) (acc : Array β) : α × Array β :=
    match fuel with
    | 0 => (st, acc)
    | fuel + 1 =>
      if cur < endIdx then
        let cnt := min step (endIdx - cur)
        let (st', item) := f cur cnt st
        go fuel (cur + cnt) st' (acc.push item)
      else (st, acc)
  go (endIdx - start + 1) start st #[]

@[noinline] private def chunkListStep {α β γ : Type} (step : Nat) (xs : List γ) (st : α)
    (f : List γ → α → α × β) : α × Array β :=
  let rec go (fuel : Nat) (rem : List γ) (st : α) (acc : Array β) : α × Array β :=
    match fuel with
    | 0 => (st, acc)
    | fuel + 1 =>
      if rem.isEmpty then (st, acc)
      else
        let sl := rem.take step
        let (st', item) := f sl st
        go fuel (rem.drop step) st' (acc.push item)
  go (xs.length + 1) xs st #[]

@[noinline] private def mkRewriteEqMp (listTy resTy accList fullList rhs hListEq accPf : Lean.Expr)
    (lamNm : Name) (mkLhs : Lean.Expr → Lean.Expr) : Lean.Expr :=
  mkApp4 (Lean.mkConst ``Eq.mp [.zero])
    (eqTyE resTy (mkLhs accList) rhs)
    (eqTyE resTy (mkLhs fullList) rhs)
    (mkApp6 (Lean.mkConst ``congrArg [.one, .one]) listTy (Lean.mkSort .zero) accList fullList
      (Lean.mkLambda lamNm .default listTy (eqTyE resTy (mkLhs (Lean.mkBVar 0)) rhs))
      hListEq)
    accPf

/-- Emit a staged range-chunk proof loop (`[start0, ...)` accumulating `accPf` via `appendFn`). -/
@[noinline] private def emitRangeChunks (ns : Name) (hPfx chunkFn appendFn : String)
    (resTy initSt : Lean.Expr) (base : List Lean.Expr) (start0 n : Nat)
    (stepOut : Nat → CoreM (Nat × Nat × Lean.Expr)) : CoreM (Lean.Expr × Lean.Expr) := do
  let (prevSt, accPf, _) ← foldIdxM n (initSt, (default : Lean.Expr), 0)
    fun idx (prevSt, accPf, accCnt) => do
      let (start, cnt, outE) ← stepOut idx
      let lhs := mkAppsT chunkFn (base ++ [mkNatLit start, mkNatLit cnt, prevSt])
      let hC ← addEqC ns s!"{hPfx}{idx}" resTy lhs outE
      if idx == 0 then return (outE, hC, cnt)
      else
        let pf' := mkAppsT appendFn
          (base ++ [mkNatLit start0, mkNatLit accCnt, mkNatLit cnt, initSt, prevSt, outE,
            accPf, hC])
        return (outE, pf', accCnt + cnt)
  return (prevSt, accPf)

@[noinline] private def emitRangeChunksPair (ns : Name) (d1Pfx d2Pfx hPfx chunkFn appendFn : String)
    (ty1 ty2 initSt : Lean.Expr) (base : List Lean.Expr) (start0 : Nat)
    (chunks : Array (Nat × Nat × Lean.Expr × Lean.Expr)) : CoreM (Lean.Expr × Lean.Expr) :=
  emitRangeChunks ns hPfx chunkFn appendFn (prodTyE ty1 ty2) initSt base start0 chunks.size
    fun idx => do
      let (start, cnt, lit1, lit2) := chunks[idx]!
      let c1 ← addDefC ns s!"{d1Pfx}{idx}" ty1 lit1
      let c2 ← addDefC ns s!"{d2Pfx}{idx}" ty2 lit2
      return (start, cnt, prodMkE ty1 ty2 c1 c2)

/-- Emit a staged slice-list proof loop (`accSl` concatenated via `List.append`). -/
@[noinline] private def emitSliceChunks (ns : Name) (slPfx stPfx hPfx chunkFn appendFn : String)
    (elemTy stTy initSt : Lean.Expr) (base : List Lean.Expr)
    (chunks : Array (Lean.Expr × Lean.Expr)) (finalSt? : Option Lean.Expr) :
    CoreM (Lean.Expr × Lean.Expr × Lean.Expr) := do
  let listElemTy := listTyE elemTy
  foldIdxM chunks.size (initSt, (default : Lean.Expr), (default : Lean.Expr))
    fun idx (prevSt, accSl, accPf) => do
      let (slLit, stLit) := chunks[idx]!
      let slC ← addDefC ns s!"{slPfx}{idx}" listElemTy slLit
      let outC ← match finalSt? with
        | some fin =>
          if idx + 1 == chunks.size then pure fin else addDefC ns s!"{stPfx}{idx}" stTy stLit
        | none => addDefC ns s!"{stPfx}{idx}" stTy stLit
      let hC ← addEqC ns s!"{hPfx}{idx}" stTy (mkAppsT chunkFn (base ++ [prevSt, slC])) outC
      if idx == 0 then return (outC, slC, hC)
      else
        let pf' := mkAppsT appendFn (base ++ [initSt, prevSt, outC, accSl, slC, accPf, hC])
        return (outC, listAppE elemTy accSl slC, pf')

/-! ## 2. Private Pre-Evaluation Structures & Evaluators -/

private structure EvalDedupRoundData where
  nextLit : Lean.Expr
  bktsLit : Lean.Expr
  chunkOuts : Array (Nat × Nat × Lean.Expr × Bool)
  stepRepLit : Lean.Expr
  changed : Bool
  newRepLit : Lean.Expr
  newKeptLit : Lean.Expr
  deriving Inhabited

private structure EvalDedupStageData where
  isCallContLit : Lean.Expr
  tgtHintLit : Lean.Expr
  initRepLit : Lean.Expr
  rounds : Array EvalDedupRoundData
  merged? : Option (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr)
  termsLit : Lean.Expr
  refsLit : Lean.Expr
  flatChunks : Array (Lean.Expr × Lean.Expr) := #[]

private structure EvalDomsStageData where
  dom0Lit : Lean.Expr
  rounds : Array (Array (Nat × Nat × Lean.Expr × Bool) × Bool)

private structure EvalLoopsStageData where
  hdrChunks : Array (Nat × Nat × Lean.Expr × Lean.Expr)
  sortedLit : Lean.Expr
  depthLoops : Array (Nat × Nat × Nat × Array (Nat × Nat × Lean.Expr × Lean.Expr))

private structure EvalLayoutStageDataImpl where
  fnSym : Sym
  definedLen : Nat := 0
  definedLit : Lean.Expr
  rawBlocksLen : Nat
  rawBlocksLit : Lean.Expr
  blocksListLit : Lean.Expr
  lmapLit : Lean.Expr
  cfgChunks : Array (Nat × Nat × Lean.Expr) := #[]
  cfgLit : Lean.Expr
  reachLit : Lean.Expr
  domsStage? : Option EvalDomsStageData := none
  domLit : Lean.Expr
  loopsStage? : Option EvalLoopsStageData := none
  loopsLit : Lean.Expr
  cold0Lit : Lean.Expr
  coldLit : Lean.Expr
  edgesChunks : Array (Nat × Nat × Lean.Expr) := #[]
  edgesLit : Lean.Expr
  mergeChunks : Array (Lean.Expr × Lean.Expr) := #[]
  mergeInitLit : Lean.Expr := default
  mergeLit : Lean.Expr
  predsHeadsLit : Lean.Expr := default
  predsChunks : Array (Lean.Expr × Lean.Expr) := #[]
  predsLit : Lean.Expr
  pickChunks : Array (Nat × Nat × Lean.Expr × Lean.Expr) := #[]
  pickOrdLit : Lean.Expr := default
  orderLit : Lean.Expr
  flipMaskLit : Lean.Expr
  laidOutLit : Lean.Expr
  dedup? : Option EvalDedupStageData := none

/-- Opaque pre-evaluated staged `BlockLayout.layoutDirs` handle passed to `emitStagedPostPair`. -/
public structure EvalLayoutStageData where
  emit : Name → CertBaseEnv → Lean.Expr → Lean.Expr → Lean.Expr → CoreM Name

public instance : Inhabited EvalLayoutStageData :=
  ⟨⟨fun _ _ _ _ _ => pure .anonymous⟩⟩

private def weightedEdgeToExpr (e : BlockLayout.WeightedEdge) : Lean.Expr :=
  mkApp3 (blc "WeightedEdge.mk") (Lean.toExpr e.prio) (mkNatLit e.u) (mkNatLit e.v)

private def weightedEdgesToExpr (es : List BlockLayout.WeightedEdge) : Lean.Expr :=
  mkExprList .zero weTyE (es.map weightedEdgeToExpr)

private def origTermToExpr {C : Type} (toExprC : C → Lean.Expr) (cTy : Lean.Expr) :
    BlockLayout.OrigTerm C → Lean.Expr
  | .fallthrough nf => mkApp2 (blc "OrigTerm.fallthrough") cTy (Lean.toExpr nf)
  | .jmp tgt => mkApp2 (blc "OrigTerm.jmp") cTy (Lean.toExpr tgt)
  | .condFall cc tgt => mkApp3 (blc "OrigTerm.condFall") cTy (toExprC cc) (Lean.toExpr tgt)
  | .condJmp cc tgt fall =>
    mkApp4 (blc "OrigTerm.condJmp") cTy (toExprC cc) (Lean.toExpr tgt) (Lean.toExpr fall)

private def rawBlockToExpr {D C : Type} (toExprDir : List D → Lean.Expr) (toExprC : C → Lean.Expr)
    (dirTy cTy : Lean.Expr) (b : BlockLayout.RawBlock D C) : Lean.Expr :=
  mkApp6 (blc "RawBlock.mk") dirTy cTy
    (Lean.toExpr b.lbls) (Lean.toExpr b.synLbl?) (toExprDir b.body)
    (origTermToExpr toExprC cTy b.term)

private def evalDedupStage {D C : Type} (ops : BlockLayout.LayoutOps D C)
    (toExprDir : List D → Lean.Expr) (dirTy : Lean.Expr)
    (bs : Array (BlockLayout.RawBlock D C)) (lmap : List (Sym × Nat))
    (order : List Nat) (flipMask : Nat) : Option EvalDedupStageData := do
  let some decEq := ops.dirDecEq? | none
  let n := bs.size
  let icca : Array Bool := Array.ofFn (BlockLayout.isCallContAt ops bs)
  let tgt : Array Nat := Array.ofFn (BlockLayout.tgtHintAt ops bs lmap)
  let initRep := (List.range n).toArray
  let rec goRounds (fuel : Nat) (curRep : Array Nat) (curKept : List Nat) (anyM : Bool)
      (rounds : Array EvalDedupRoundData) :
      Array Nat × List Nat × Bool × Array EvalDedupRoundData :=
    match fuel with
    | 0 => (curRep, curKept, anyM, rounds)
    | fuel + 1 =>
      let nxt := BlockLayout.buildNextInOrder n curKept (Array.replicate n n)
      let bkts := BlockLayout.dedupBuckets n tgt curRep curKept
      let (st, chunkOuts) := chunkRangeStep 0 (n + 1) 48 ((List.range n).toArray, false)
        fun start cnt st =>
          let st' := BlockLayout.dedupStepRange ops decEq bs icca nxt bkts start cnt st
          (st', (start, cnt, Lean.toExpr st'.1, st'.2))
      if !st.2 then
        let rd : EvalDedupRoundData := {
          nextLit := Lean.toExpr nxt, bktsLit := Lean.toExpr bkts, chunkOuts,
          stepRepLit := Lean.toExpr st.1, changed := false,
          newRepLit := Lean.toExpr curRep, newKeptLit := Lean.toExpr curKept }
        (curRep, curKept, anyM, rounds.push rd)
      else
        let newRep : Array Nat := Array.ofFn fun (i : Fin n) =>
          let r1 := curRep[i.1]?.getD i.1
          st.1[r1]?.getD r1
        let newKept := curKept.filter fun b => newRep[b]?.getD b == b
        let rd : EvalDedupRoundData := {
          nextLit := Lean.toExpr nxt, bktsLit := Lean.toExpr bkts, chunkOuts,
          stepRepLit := Lean.toExpr st.1, changed := true,
          newRepLit := Lean.toExpr newRep, newKeptLit := Lean.toExpr newKept }
        goRounds fuel newRep newKept true (rounds.push rd)
  let (curRep, curKept, anyM, rounds) := goRounds 3 initRep order false #[]
  let listDirTy := listTyE dirTy
  let pairDirTy := prodTyE natTyE listDirTy
  let encTerms (ts : List (Nat × List D)) : Lean.Expr :=
    mkExprList .zero pairDirTy <| ts.map fun (bid, td) =>
      prodMkE natTyE listDirTy (mkNatLit bid) (toExprDir td)
  if anyM then
    if !BlockLayout.checkDedup ops decEq bs curRep tgt curKept then none
    let extras := BlockLayout.addExtraBids n curRep (Array.replicate n [])
    let (orig, syn, all) := BlockLayout.buildMergedLabelArrays bs curRep
    let (terms, refs) := BlockLayout.collectTermsDedup ops bs all flipMask curKept
    let flatChunks :=
      if terms.length > 48 then
        (chunkListStep 48 terms () fun sl _ =>
          let ds := sl.flatMap fun (c, td) =>
            BlockLayout.emitOneBlockDedup ops bs orig syn refs c td
          ((), (encTerms sl, toExprDir ds))).2
      else #[]
    return {
      isCallContLit := Lean.toExpr icca, tgtHintLit := Lean.toExpr tgt,
      initRepLit := Lean.toExpr initRep, rounds,
      merged? := some (Lean.toExpr curRep, Lean.toExpr curKept, Lean.toExpr extras,
        Lean.toExpr orig, Lean.toExpr syn, Lean.toExpr all),
      termsLit := encTerms terms, refsLit := Lean.toExpr refs, flatChunks }
  else
    let (terms, refs) := BlockLayout.collectTerms ops bs flipMask order
    return {
      isCallContLit := Lean.toExpr icca, tgtHintLit := Lean.toExpr tgt,
      initRepLit := Lean.toExpr initRep, rounds, merged? := none,
      termsLit := encTerms terms, refsLit := Lean.toExpr refs }

private def evalDomsStage (n : Nat) (reach : BlockLayout.BlockMask)
    (preds : Array (List Nat)) : Option EvalDomsStageData :=
  let base := Array.replicate n reach
  let dom0 := if n > 0 then base.set! 0 (BlockLayout.maskSet 0 0) else base
  let rec go (fuel : Nat) (cur : Array BlockLayout.BlockMask)
      (rounds : Array (Array (Nat × Nat × Lean.Expr × Bool) × Bool)) :
      Option EvalDomsStageData :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
      let (st, chunks) := chunkRangeStep 1 n 32 (cur, false) fun start cnt st =>
        let st' := BlockLayout.domsRange reach preds start cnt st
        (st', (start, cnt, Lean.toExpr st'.1, st'.2))
      let rounds' := rounds.push (chunks, st.2)
      if !st.2 then some { dom0Lit := Lean.toExpr dom0, rounds := rounds' }
      else go fuel st.1 rounds'
  go (n + 2) dom0 #[]

private def evalLoopsStage (n : Nat) (reach : BlockLayout.BlockMask)
    (succs preds : Array (List Nat)) (dom : Array BlockLayout.BlockMask) :
    EvalLoopsStageData :=
  let (hSt, hdrChunks) := chunkRangeStep 0 n 32
    (Array.replicate n (0 : BlockLayout.BlockMask), (0 : BlockLayout.BlockMask))
    fun start cnt st =>
      let st' := BlockLayout.loopsHdrRange n reach succs preds dom start cnt st
      (st', (start, cnt, Lean.toExpr st'.1, Lean.toExpr st'.2))
  let sortedLoops := BlockLayout.loopsSorted n hSt.1 hSt.2
  let initD : Array Nat × Array Int := (Array.replicate n 0, Array.replicate n (-1))
  let (_, depthLoops) := sortedLoops.foldl (init := (initD, #[])) fun (dSt, acc) (sz, h, bmask) =>
    let (dSt', dChunks) := chunkRangeStep 0 n 32 dSt fun start cnt st =>
      let st' := BlockLayout.loopsDepthRange h bmask start cnt st
      (st', (start, cnt, Lean.toExpr st'.1, Lean.toExpr st'.2))
    (dSt', acc.push (sz, h, bmask, dChunks))
  { hdrChunks, sortedLit := Lean.toExpr sortedLoops, depthLoops }

private structure DetectedLayoutPostPair where
  cTy : Lean.Expr
  opsE : Lean.Expr
  wrapFn? : Option Lean.Expr := none

private partial def unfoldToLayoutDirs (ds : Lean.Expr) :
    Nat → Lean.Expr → MetaM (Option (Lean.Expr × Lean.Expr))
  | 0, _ => return none
  | fuel + 1, e => do
    if e.isAppOfArity ``LeanQbe.T.BlockLayout.layoutDirs 4 && e.appArg! == ds then
      let args := e.getAppArgs
      return some (args[1]!, args[2]!)
    match ← unfoldDefinition? e with
    | some e' => unfoldToLayoutDirs ds fuel e'
    | none => return none

private def detectLayoutPostPair (isaE dirTy : Lean.Expr) :
    MetaM (Option DetectedLayoutPostPair) := do
  withLocalDeclD `ds (listTyE dirTy) fun ds => do
    let postApp := mkApp2 (tc "Isa.postPair") isaE ds
    let w ← withReducible (whnf postApp)
    let checkCand (wrapFn? : Option Lean.Expr) (cand : Lean.Expr) :
        MetaM (Option DetectedLayoutPostPair) := do
      let some (cTy, opsE) ← unfoldToLayoutDirs ds 4 cand | return none
      if cTy.containsFVar ds.fvarId! || opsE.containsFVar ds.fvarId! then return none
      let ldApp := mkApp4 (blc "layoutDirs") dirTy cTy opsE ds
      let rhsBody := match wrapFn? with | none => ldApp | some wf => mkApp wf ldApp
      if ← isDefEq (← mkLambdaFVars #[ds] postApp) (← mkLambdaFVars #[ds] rhsBody) then
        return some { cTy, opsE, wrapFn? }
      return none
    if let some d ← checkCand none w then return some d
    if w.isApp && !w.appFn!.containsFVar ds.fvarId! then
      return ← checkCand (some w.appFn!) w.appArg!
    return none

/-! ## 3. Staged Proof Emitters -/

private def emitStagedEdges (ns : Name) (b : CertBaseEnv)
    (cTy opsE bsC lmapC succsE predsE domC hmE ldE ihE coldC edgesC : Lean.Expr)
    (st : EvalLayoutStageDataImpl) : CoreM Lean.Expr := do
  let listWeTy := listTyE weTyE
  let base := [b.dirTy, cTy, opsE, bsC, lmapC, succsE, predsE, domC, hmE, ldE, ihE, coldC]
  if st.edgesChunks.isEmpty then
    return ← addEqC ns "h_edges" listWeTy (mkAppsT "planOrderEdges" base) edgesC
  let nilWe := listNilE weTyE
  let (prevE, accPf) ← emitRangeChunks ns "h_er" "planOrderEdgesRawChunk"
    "planOrderEdgesRawChunk_append" listWeTy nilWe base 0 st.edgesChunks.size fun idx => do
      let (start, cnt, outLit) := st.edgesChunks[idx]!
      return (start, cnt, ← addDefC ns s!"s_er{idx}" listWeTy outLit)
  let hSort ← addEqC ns "h_esort" listWeTy (mkApp (tc "planOrderEdgesSort") prevE) edgesC
  let pf := mkAppsT "planOrderEdges_staged" (base ++ [prevE, edgesC, accPf, hSort])
  let ty := eqTyE listWeTy (mkAppsT "planOrderEdges" base) edgesC
  Lean.mkConst <$> addLayoutPrivThm (ns ++ `h_edges) ty pf

private def emitStagedMerge (ns : Name) (b : CertBaseEnv)
    (cTy bsC bsSzE predsE domC hmE ldE ihE coldC edgesC cmTy cmC : Lean.Expr)
    (st : EvalLayoutStageDataImpl) : CoreM Lean.Expr := do
  let base := [b.dirTy, cTy, bsC, predsE, domC, hmE, ldE, ihE, coldC]
  if st.mergeChunks.isEmpty then
    return ← addEqC ns "h_merge" cmTy (mkAppsT "planOrderChainMerge" (base ++ [edgesC])) cmC
  let arrNatTy := arrTyE natTyE
  let listWeTy := listTyE weTyE
  let (initC, hInit) ← addDefEq ns "s_minit" "h_minit" arrNatTy st.mergeInitLit (rangeArrE bsSzE)
  let repN := arrRepE natTyE bsSzE bsSzE
  let t2 := prodTyE arrNatTy natTyE
  let t3 := prodTyE arrNatTy t2
  let initSt := prodMkE arrNatTy t3 initC (prodMkE arrNatTy t2 initC
    (prodMkE arrNatTy natTyE repN (mkNatLit 0)))
  let mkChunk (stE esE : Lean.Expr) := mkAppsT "planOrderChainMergeChunk" (base ++ [stE, esE])
  let (_, accEs, accPf) ← emitSliceChunks ns "s_msl" "s_mst" "h_mc"
    "planOrderChainMergeChunk" "planOrderChainMergeChunk_append"
    weTyE cmTy initSt base st.mergeChunks (some cmC)
  let hEsEq ← addEqC ns "h_meseq" listWeTy accEs edgesC
  let runPf := mkRewriteEqMp listWeTy cmTy accEs edgesC cmC hEsEq accPf `es (mkChunk initSt)
  let pf := mkAppsT "planOrderChainMerge_staged" (base ++ [edgesC, initC, cmC, hInit, runPf])
  let ty := eqTyE cmTy (mkAppsT "planOrderChainMerge" (base ++ [edgesC])) cmC
  Lean.mkConst <$> addLayoutPrivThm (ns ++ `h_merge) ty pf

private partial def emitStagedSymsNodupAux (ns : Name) (beqSym xsE : Lean.Expr)
    (len idx : Nat) : CoreM Lean.Expr := do
  if len ≤ 64 then
    return ← addEqC ns s!"h_nd{idx}" boolTyE (mkApp (blc "symsNodup") xsE) (boolE true)
  let kE := mkNatLit 64
  let takeE := mkApp3 (Lean.mkConst ``List.take [.zero]) symTyE kE xsE
  let dropE := mkApp3 (Lean.mkConst ``List.drop [.zero]) symTyE kE xsE
  let h1 ← addEqC ns s!"h_ndt{idx}" boolTyE (mkApp (blc "symsNodup") takeE) (boolE true)
  let predE := Lean.mkLambda `s .default symTyE <|
    mkApp (Lean.mkConst ``Bool.not)
      (mkApp4 (Lean.mkConst ``List.contains [.zero]) symTyE beqSym dropE (Lean.mkBVar 0))
  let h3 ← addEqC ns s!"h_ndd{idx}" boolTyE
    (mkApp3 (Lean.mkConst ``List.all [.zero]) symTyE takeE predE) (boolE true)
  let h2 ← emitStagedSymsNodupAux ns beqSym dropE (len - 64) (idx + 1)
  return mkAppsT "symsNodup_take_drop" [xsE, kE, h1, h2, h3]

private def emitStagedSymsNodup (ns : Name) (defC : Lean.Expr) (defLen : Nat) :
    CoreM Lean.Expr := do
  let lhs := mkApp (blc "symsNodup") defC
  if defLen ≤ 96 then return ← addEqC ns "h_nd" boolTyE lhs (boolE true)
  let beqSym ← withCurrHeartbeats <| Meta.MetaM.run' <|
    synthInstance (mkApp (Lean.mkConst ``BEq [.zero]) symTyE)
  let pf ← emitStagedSymsNodupAux ns beqSym defC defLen 0
  Lean.mkConst <$> addLayoutPrivThm (ns ++ `h_nd) (eqTyE boolTyE lhs (boolE true)) pf

private partial def emitStagedSynFreshAux (ns : Name) (dirTy cTy rawBlkTy defC xsE : Lean.Expr)
    (len idx : Nat) : CoreM Lean.Expr := do
  if len ≤ 64 then
    return ← addEqC ns s!"h_sf{idx}" boolTyE
      (mkApp4 (blc "synLabelsFresh") dirTy cTy defC xsE) (boolE true)
  let kE := mkNatLit 64
  let takeE := mkApp3 (Lean.mkConst ``List.take [.zero]) rawBlkTy kE xsE
  let dropE := mkApp3 (Lean.mkConst ``List.drop [.zero]) rawBlkTy kE xsE
  let h1 ← addEqC ns s!"h_sf{idx}" boolTyE
    (mkApp4 (blc "synLabelsFresh") dirTy cTy defC takeE) (boolE true)
  let h2 ← emitStagedSynFreshAux ns dirTy cTy rawBlkTy defC dropE (len - 64) (idx + 1)
  return mkAppsT "synLabelsFresh_take_drop" [dirTy, cTy, defC, xsE, kE, h1, h2]

private def emitStagedSynFresh (ns : Name) (dirTy cTy rawBlkTy defC blC : Lean.Expr)
    (blLen : Nat) : CoreM Lean.Expr := do
  let lhs := mkApp4 (blc "synLabelsFresh") dirTy cTy defC blC
  if blLen ≤ 64 then return ← addEqC ns "h_sf" boolTyE lhs (boolE true)
  let pf ← emitStagedSynFreshAux ns dirTy cTy rawBlkTy defC blC blLen 0
  Lean.mkConst <$> addLayoutPrivThm (ns ++ `h_sf) (eqTyE boolTyE lhs (boolE true)) pf

private def emitStagedBuildCfg (ns : Name) (b : CertBaseEnv)
    (cTy bsC bsSzE lmapC cfgTy cfgC : Lean.Expr) (st : EvalLayoutStageDataImpl) :
    CoreM Lean.Expr := do
  let lhs := mkApp4 (blc "buildCfg") b.dirTy cTy bsC lmapC
  if st.cfgChunks.isEmpty then return ← addEqC ns "h_cfg" cfgTy lhs cfgC
  let listNatTy := listTyE natTyE
  let arrListNatTy := arrTyE listNatTy
  let repEmpty := arrRepE listNatTy bsSzE (listNilE natTyE)
  let initSt := prodMkE arrListNatTy arrListNatTy repEmpty repEmpty
  let base := [b.dirTy, cTy, bsC, lmapC]
  let (_, accPf) ← emitRangeChunks ns "h_cfgc" "buildCfgChunk" "buildCfgChunk_append"
    cfgTy initSt base 0 st.cfgChunks.size fun idx => do
      let (start, cnt, outLit) := st.cfgChunks[idx]!
      let outC ←
        if idx + 1 == st.cfgChunks.size then pure cfgC
        else addDefC ns s!"s_cfgc{idx}" cfgTy outLit
      return (start, cnt, outC)
  let pf := mkAppsT "buildCfg_staged" (base ++ [cfgC, accPf])
  Lean.mkConst <$> addLayoutPrivThm (ns ++ `h_cfg) (eqTyE cfgTy lhs cfgC) pf

private def emitStagedComputeDoms (ns : Name) (bsSzE reachC predsE domC : Lean.Expr)
    (st : EvalLayoutStageDataImpl) : CoreM Lean.Expr := do
  let arrNatTy := arrTyE natTyE
  let lhs := mkApp3 (blc "computeDoms") bsSzE reachC predsE
  let fallback := fun () => addEqC ns "h_dom" arrNatTy lhs domC
  let some ds := st.domsStage? | return ← fallback ()
  if ds.rounds.isEmpty || ds.rounds.size > st.rawBlocksLen + 2 then return ← fallback ()
  if ds.rounds[ds.rounds.size - 1]!.2 then return ← fallback ()
  let pairTy := prodTyE arrNatTy boolTyE
  let baseE := arrRepE natTyE bsSzE reachC
  let gt0E := mkApp4 (Lean.mkConst ``GT.gt [.zero]) natTyE (Lean.mkConst ``instLTNat)
    bsSzE (mkNatLit 0)
  let set0E := mkApp4 (Lean.mkConst ``Array.set! [.zero]) natTyE baseE (mkNatLit 0) mask00E
  let dom0Lhs := mkApp5 (Lean.mkConst ``ite [.one]) arrNatTy gt0E
    (mkApp2 (Lean.mkConst ``Nat.decLt) (mkNatLit 0) bsSzE) set0E baseE
  let (dom0C, hDom0) ← addDefEq ns "s_dom0" "h_dom0" arrNatTy ds.dom0Lit dom0Lhs
  let initRds : Array (Lean.Expr × Lean.Expr × Bool × Lean.Expr) := #[]
  let (_, rds) ← foldIdxM ds.rounds.size (dom0C, initRds)
    fun rIdx (curDomC, rds) => do
      let (chunks, rChanged) := ds.rounds[rIdx]!
      let initPair := prodMkE arrNatTy boolTyE curDomC (boolE false)
      let (prevOut, accPf) ← emitRangeChunks ns s!"h_dr{rIdx}_" "computeDomsRoundChunk"
        "computeDomsRoundChunk_append" pairTy initPair [reachC, predsE] 1 chunks.size fun cIdx => do
          let (start, cnt, dLit, chB) := chunks[cIdx]!
          let dC ←
            if rIdx + 1 == ds.rounds.size && cIdx + 1 == chunks.size then pure domC
            else addDefC ns s!"s_dr{rIdx}_{cIdx}" arrNatTy dLit
          return (start, cnt, prodMkE arrNatTy boolTyE dC (boolE chB))
      let nextDomC := prevOut.getArg! 2
      let rdTy := eqTyE pairTy
        (mkAppsT "computeDomsRoundChunk"
          [reachC, predsE, mkNatLit 1, mkNatLit (st.rawBlocksLen - 1), initPair])
        (prodMkE arrNatTy boolTyE nextDomC (boolE rChanged))
      let hRd := Lean.mkConst (← addLayoutPrivThm (ns ++ Name.mkSimple s!"h_dr{rIdx}") rdTy accPf)
      return (nextDomC, rds.push (curDomC, nextDomC, rChanged, hRd))
  let iterPf ← foldIdxM rds.size (default : Lean.Expr) fun revI iterPf => do
    let rIdx := rds.size - 1 - revI
    let fuel := (st.rawBlocksLen + 2) - 1 - rIdx
    let (d0C, d1C, chB, hRd) := rds[rIdx]!
    if !chB then
      return mkAppsT "fixIter_doms_step_false" [bsSzE, reachC, predsE, mkNatLit fuel, d0C, d1C, hRd]
    else
      return mkAppsT "fixIter_doms_step_true"
        [bsSzE, reachC, predsE, mkNatLit fuel, d0C, d1C, domC, hRd, iterPf]
  let pf := mkAppsT "computeDoms_staged" [bsSzE, reachC, predsE, dom0C, domC, hDom0, iterPf]
  Lean.mkConst <$> addLayoutPrivThm (ns ++ `h_dom) (eqTyE arrNatTy lhs domC) pf

private def emitStagedComputeLoops (ns : Name) (bsSzE reachC succsE predsE domC loopsTy loopsC :
    Lean.Expr) (st : EvalLayoutStageDataImpl) : CoreM Lean.Expr := do
  let lhs := mkApp5 (blc "computeLoops") bsSzE reachC succsE predsE domC
  let fallback := fun () => addEqC ns "h_loops" loopsTy lhs loopsC
  let some ls := st.loopsStage? | return ← fallback ()
  if ls.hdrChunks.isEmpty then return ← fallback ()
  let arrNatTy := arrTyE natTyE
  let arrIntTy := arrTyE intTyE
  let hdrPairTy := prodTyE arrNatTy natTyE
  let nnTy := prodTyE natTyE natTyE
  let loopItemTy := prodTyE natTyE nnTy
  let listLoopTy := listTyE loopItemTy
  let depthPairTy := prodTyE arrNatTy arrIntTy
  let rep0 := arrRepE natTyE bsSzE (mkNatLit 0)
  let initHdr := prodMkE arrNatTy natTyE rep0 (mkNatLit 0)
  let hBase := [bsSzE, reachC, succsE, predsE, domC]
  let (prevHdr, hdrPf) ← emitRangeChunksPair ns "s_lhm" "s_lih" "h_lh"
    "computeLoopsHdrChunk" "computeLoopsHdrChunk_append" arrNatTy natTyE initHdr hBase 0
    ls.hdrChunks
  let finalHmC := prevHdr.getArg! 2
  let finalIhC := prevHdr.getArg! 3
  let hHdrTy := eqTyE hdrPairTy
    (mkAppsT "computeLoopsHdrChunk" (hBase ++ [mkNatLit 0, bsSzE, initHdr])) prevHdr
  let hHdr := Lean.mkConst (← addLayoutPrivThm (ns ++ `h_lhdr) hHdrTy hdrPf)
  let (slC, hSort) ← addDefEq ns "s_lsl" "h_lsl" listLoopTy ls.sortedLit
    (mkApp3 (tc "computeLoopsSorted") bsSzE finalHmC finalIhC)
  let repNeg1 := arrRepE intTyE bsSzE (Lean.toExpr (-1 : Int))
  let initDepth := prodMkE arrNatTy arrIntTy rep0 repNeg1
  let (curDepth, finalLdC, finalInC, loopPfs) ← foldIdxM ls.depthLoops.size
    (initDepth, rep0, repNeg1, (#[] : Array (Nat × Nat × Nat × Lean.Expr × Lean.Expr × Lean.Expr)))
    fun lIdx (curDepth, _, _, loopPfs) => do
      let (sz, h, bmask, dChunks) := ls.depthLoops[lIdx]!
      let bmE := Lean.toExpr bmask
      let (prevD, dPf) ← emitRangeChunksPair ns s!"s_ld{lIdx}_" s!"s_li{lIdx}_" s!"h_ld{lIdx}_"
        "computeLoopsDepthChunk" "computeLoopsDepthChunk_append" arrNatTy arrIntTy curDepth
        [mkNatLit h, bmE] 0 dChunks
      let loopTy := eqTyE depthPairTy
        (mkAppsT "computeLoopsDepthChunk" [mkNatLit h, bmE, mkNatLit 0, bsSzE, curDepth]) prevD
      let hLoop := Lean.mkConst (← addLayoutPrivThm (ns ++ Name.mkSimple s!"h_ld{lIdx}") loopTy dPf)
      return (prevD, prevD.getArg! 2, prevD.getArg! 3,
        loopPfs.push (sz, h, bmask, curDepth, prevD, hLoop))
  let _ := curDepth
  let finalDepthPair := prodMkE arrNatTy arrIntTy finalLdC finalInC
  let (_, foldPf) ← foldIdxM loopPfs.size (listNilE loopItemTy, eqReflE depthPairTy finalDepthPair)
    fun revI (restListE, foldPf) => do
      let (sz, h, bmask, inD, midD, hLoop) := loopPfs[loopPfs.size - 1 - revI]!
      let bmE := Lean.toExpr bmask
      let pf' := mkAppsT "computeLoopsDepthFold_cons"
        [bsSzE, mkNatLit sz, mkNatLit h, bmE, restListE, inD, midD, finalDepthPair, hLoop, foldPf]
      let itemE := prodMkE natTyE nnTy (mkNatLit sz) (prodMkE natTyE natTyE (mkNatLit h) bmE)
      return (listConsE loopItemTy itemE restListE, pf')
  let depthTy := eqTyE depthPairTy
    (mkApp3 (tc "computeLoopsDepthFold") bsSzE initDepth slC) finalDepthPair
  let hDepth := Lean.mkConst (← addLayoutPrivThm (ns ++ `h_ldepth) depthTy foldPf)
  let stagedOut := prodMkE arrNatTy depthPairTy finalHmC finalDepthPair
  let hOutEq ← addEqC ns "h_lout" loopsTy stagedOut loopsC
  let stagedPf := mkAppsT "computeLoops_staged"
    (hBase ++ [finalHmC, finalIhC, slC, finalLdC, finalInC, hHdr, hSort, hDepth])
  let fullPf := eqTransE loopsTy lhs stagedOut loopsC stagedPf hOutEq
  Lean.mkConst <$> addLayoutPrivThm (ns ++ `h_loops) (eqTyE loopsTy lhs loopsC) fullPf

private def emitStagedPreds (ns : Name) (b : CertBaseEnv)
    (cTy bsC bsSzE succsE domC coldC chE cnE mhE cpTy cpC : Lean.Expr)
    (st : EvalLayoutStageDataImpl) : CoreM Lean.Expr := do
  let base := [b.dirTy, cTy, bsC, succsE, domC, coldC, chE, cnE]
  let lhs := mkAppsT "planOrderChainPreds" (base ++ [mhE])
  if st.predsChunks.size ≤ 1 then return ← addEqC ns "h_preds" cpTy lhs cpC
  let listNatTy := listTyE natTyE
  let arrNatTy := arrTyE natTyE
  let t2 := prodTyE arrNatTy arrNatTy
  let t3 := prodTyE natTyE t2
  let stTy := prodTyE natTyE t3
  let (headsC, hHeads) ← addDefEq ns "s_pheads" "h_pheads" listNatTy st.predsHeadsLit
    (mkApp2 (tc "planOrderChainPredsHeads") bsSzE mhE)
  let rep0 := arrRepE natTyE bsSzE (mkNatLit 0)
  let initSt := prodMkE natTyE t3 (mkNatLit 0)
    (prodMkE natTyE t2 (mkNatLit 0) (prodMkE arrNatTy arrNatTy rep0 rep0))
  let mkChunk (stE csE : Lean.Expr) := mkAppsT "planOrderChainPredsChunk" (base ++ [stE, csE])
  let (finSt, accCs, accPf) ← emitSliceChunks ns "s_psl" "s_pst" "h_pc"
    "planOrderChainPredsChunk" "planOrderChainPredsChunk_append"
    natTyE stTy initSt base st.predsChunks none
  let hCsEq ← addEqC ns "h_pceq" listNatTy accCs headsC
  let runPf := mkRewriteEqMp listNatTy stTy accCs headsC finSt hCsEq accPf `cs (mkChunk initSt)
  let finCc := fstE natTyE t3 finSt
  let finR1 := sndE natTyE t3 finSt
  let finCr := fstE natTyE t2 finR1
  let finR2 := sndE natTyE t2 finR1
  let finCp := fstE arrNatTy arrNatTy finR2
  let finCwfp := sndE arrNatTy arrNatTy finR2
  let stagedOut := prodMkE listNatTy stTy headsC
    (prodMkE natTyE t3 finCc (prodMkE natTyE t2 finCr (prodMkE arrNatTy arrNatTy finCp finCwfp)))
  let hOutEq ← addEqC ns "h_pout" cpTy stagedOut cpC
  let stagedPf := mkAppsT "planOrderChainPreds_staged"
    (base ++ [mhE, headsC, finCc, finCr, finCp, finCwfp, hHeads, runPf])
  let fullPf := eqTransE cpTy lhs stagedOut cpC stagedPf hOutEq
  Lean.mkConst <$> addLayoutPrivThm (ns ++ `h_preds) (eqTyE cpTy lhs cpC) fullPf

private def emitStagedPick (ns : Name) (b : CertBaseEnv)
    (cTy bsC bsSzE succsE hmE ihE chE ctE cnE chsE cicE cirE cprE cwfpE ordC : Lean.Expr)
    (st : EvalLayoutStageDataImpl) : CoreM Lean.Expr := do
  let listNatTy := listTyE natTyE
  let fullBase := [b.dirTy, cTy, bsC, succsE, hmE, ihE, chE, ctE, cnE, chsE, cicE, cirE,
    cprE, cwfpE]
  let lhs := mkAppsT "planOrderPick" fullBase
  if st.pickChunks.isEmpty then return ← addEqC ns "h_pick" listNatTy lhs ordC
  let initOrd := listConsE natTyE (mkNatLit 0) (listNilE natTyE)
  let initSt := prodMkE listNatTy natTyE initOrd mask00E
  let cBase := [b.dirTy, cTy, bsC, succsE, hmE, ihE, chE, ctE, chsE, cicE, cirE, cprE, cwfpE]
  let (prevSt, accPf) ← emitRangeChunksPair ns "s_pko" "s_pkp" "h_pkc"
    "planOrderPickChunk" "planOrderPickChunk_append" listNatTy natTyE initSt cBase 1
    st.pickChunks
  let finOrdC := prevSt.getArg! 2
  let finPlC := prevSt.getArg! 3
  let hFlat ← addEqC ns "h_pkflat" listNatTy
    (mkApp3 (tc "planOrderPickFlat") bsSzE cnE finOrdC) ordC
  let pf := mkAppsT "planOrderPick_staged" (fullBase ++ [finOrdC, finPlC, ordC, accPf, hFlat])
  Lean.mkConst <$> addLayoutPrivThm (ns ++ `h_pick) (eqTyE listNatTy lhs ordC) pf

private structure PlanOrderPart1 where
  bsSzE : Lean.Expr
  hN : Lean.Expr
  lmapC : Lean.Expr
  hLmap : Lean.Expr
  cfgC : Lean.Expr
  hCfg : Lean.Expr
  succsE : Lean.Expr
  predsE : Lean.Expr
  reachC : Lean.Expr
  hReach : Lean.Expr
  domC : Lean.Expr
  hDom : Lean.Expr
  loopsC : Lean.Expr
  hLoops : Lean.Expr
  hmE : Lean.Expr
  ldE : Lean.Expr
  ihE : Lean.Expr
  coldC : Lean.Expr
  hCold : Lean.Expr

private def emitStagedPlanOrderPart1 (ns : Name) (b : CertBaseEnv) (cTy opsE bsC : Lean.Expr)
    (st : EvalLayoutStageDataImpl) : CoreM PlanOrderPart1 := do
  let listNatTy := listTyE natTyE
  let arrNatTy := arrTyE natTyE
  let arrIntTy := arrTyE intTyE
  let arrListNatTy := arrTyE listNatTy
  let lmapTy := listTyE (prodTyE symTyE natTyE)
  let cfgTy := prodTyE arrListNatTy arrListNatTy
  let ldIhTy := prodTyE arrNatTy arrIntTy
  let loopsTy := prodTyE arrNatTy ldIhTy
  let bsSzE := mkApp2 (Lean.mkConst ``Array.size [.zero]) (mkApp2 (blc "RawBlock") b.dirTy cTy) bsC
  let hN ← addEqC ns "h_n" boolTyE (decLeE bsSzE (mkNatLit 2)) (boolE false)
  let (lmapC, hLmap) ← addDefEq ns "s_lmap" "h_lmap" lmapTy st.lmapLit
    (mkApp3 (blc "buildLabelMap") b.dirTy cTy bsC)
  let cfgC ← addDefC ns "s_cfg" cfgTy st.cfgLit
  let hCfg ← emitStagedBuildCfg ns b cTy bsC bsSzE lmapC cfgTy cfgC st
  let succsE := fstE arrListNatTy arrListNatTy cfgC
  let predsE := sndE arrListNatTy arrListNatTy cfgC
  let (reachC, hReach) ← addDefEq ns "s_reach" "h_reach" natTyE st.reachLit
    (mkApp2 (blc "computeReachMask") bsSzE succsE)
  let domC ← addDefC ns "s_dom" arrNatTy st.domLit
  let hDom ← emitStagedComputeDoms ns bsSzE reachC predsE domC st
  let loopsC ← addDefC ns "s_loops" loopsTy st.loopsLit
  let hLoops ← emitStagedComputeLoops ns bsSzE reachC succsE predsE domC loopsTy loopsC st
  let hmE := fstE arrNatTy ldIhTy loopsC
  let ldIhE := sndE arrNatTy ldIhTy loopsC
  let ldE := fstE arrNatTy arrIntTy ldIhE
  let ihE := sndE arrNatTy arrIntTy ldIhE
  let (cold0C, hCold0) ← addDefEq ns "s_cold0" "h_cold0" natTyE st.cold0Lit
    (mkApp4 (tc "planOrderCold0") b.dirTy cTy opsE bsC)
  let (coldC, hCold1) ← addDefEq ns "s_cold" "h_cold1" natTyE st.coldLit
    (mkApp4 (tc "planOrderColdFix") bsSzE succsE ldE cold0C)
  let hColdPf := mkAppsT "planOrderCold_staged"
    [b.dirTy, cTy, opsE, bsC, succsE, ldE, cold0C, coldC, hCold0, hCold1]
  let hColdTy := eqTyE natTyE (mkAppsT "planOrderCold" [b.dirTy, cTy, opsE, bsC, succsE, ldE]) coldC
  let hCold := Lean.mkConst (← addLayoutPrivThm (ns ++ `h_cold) hColdTy hColdPf)
  return {
    bsSzE := bsSzE, hN := hN, lmapC := lmapC, hLmap := hLmap, cfgC := cfgC, hCfg := hCfg,
    succsE := succsE, predsE := predsE, reachC := reachC, hReach := hReach, domC := domC,
    hDom := hDom, loopsC := loopsC, hLoops := hLoops, hmE := hmE, ldE := ldE, ihE := ihE,
    coldC := coldC, hCold := hCold }

private def emitStagedPlanOrder (ns : Name) (b : CertBaseEnv) (cTy opsE bsC : Lean.Expr)
    (st : EvalLayoutStageDataImpl) :
    CoreM (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr) := do
  let p1 ← emitStagedPlanOrderPart1 ns b cTy opsE bsC st
  let listNatTy := listTyE natTyE
  let arrNatTy := arrTyE natTyE
  let listWeTy := listTyE weTyE
  let cm2 := prodTyE arrNatTy natTyE
  let cm3 := prodTyE arrNatTy cm2
  let cmTy := prodTyE arrNatTy cm3
  let cp2 := prodTyE arrNatTy arrNatTy
  let cp3 := prodTyE natTyE cp2
  let cp4 := prodTyE natTyE cp3
  let cpTy := prodTyE listNatTy cp4
  let edgesC ← addDefC ns "s_edges" listWeTy st.edgesLit
  let hEdges ← emitStagedEdges ns b cTy opsE bsC p1.lmapC p1.succsE p1.predsE p1.domC p1.hmE
    p1.ldE p1.ihE p1.coldC edgesC st
  let cmC ← addDefC ns "s_cm" cmTy st.mergeLit
  let hMerge ← emitStagedMerge ns b cTy bsC p1.bsSzE p1.predsE p1.domC p1.hmE p1.ldE p1.ihE
    p1.coldC edgesC cmTy cmC st
  let chE := fstE arrNatTy cm3 cmC
  let ctCnMhE := sndE arrNatTy cm3 cmC
  let ctE := fstE arrNatTy cm2 ctCnMhE
  let cnMhE := sndE arrNatTy cm2 ctCnMhE
  let cnE := fstE arrNatTy natTyE cnMhE
  let mhE := sndE arrNatTy natTyE cnMhE
  let cpC ← addDefC ns "s_cp" cpTy st.predsLit
  let hPreds ← emitStagedPreds ns b cTy bsC p1.bsSzE p1.succsE p1.domC p1.coldC chE cnE mhE
    cpTy cpC st
  let chsE := fstE listNatTy cp4 cpC
  let restCp1 := sndE listNatTy cp4 cpC
  let cicE := fstE natTyE cp3 restCp1
  let restCp2 := sndE natTyE cp3 restCp1
  let cirE := fstE natTyE cp2 restCp2
  let cprCwfpE := sndE natTyE cp2 restCp2
  let cprE := fstE arrNatTy arrNatTy cprCwfpE
  let cwfpE := sndE arrNatTy arrNatTy cprCwfpE
  let ordC ← addDefC ns "s_ord" listNatTy st.orderLit
  let hPick ← emitStagedPick ns b cTy bsC p1.bsSzE p1.succsE p1.hmE p1.ihE chE ctE cnE chsE
    cicE cirE cprE cwfpE ordC st
  let (flipC, hFlip) ← addDefEq ns "s_flip" "h_flip" natTyE st.flipMaskLit
    (mkAppsBL "computeFlipMask"
      [b.dirTy, cTy, bsC, p1.lmapC, p1.domC, p1.hmE, p1.ldE, p1.ihE, p1.coldC, ordC, mkNatLit 0])
  let ordFullPf := mkAppsT "planOrderAndFlips_staged"
    [b.dirTy, cTy, opsE, bsC, p1.lmapC, p1.cfgC, p1.reachC, p1.domC, p1.loopsC, p1.coldC,
      edgesC, cmC, cpC, ordC, flipC, p1.hN, p1.hLmap, p1.hCfg, p1.hReach, p1.hDom, p1.hLoops,
      p1.hCold, hEdges, hMerge, hPreds, hPick, hFlip]
  let ordTy := eqTyE (prodTyE listNatTy natTyE)
    (mkApp4 (blc "planOrderAndFlips") b.dirTy cTy opsE bsC) (prodMkE listNatTy natTyE ordC flipC)
  let hPlan := Lean.mkConst (← addLayoutPrivThm (ns ++ `h_plan) ordTy ordFullPf)
  return (p1.hN, p1.lmapC, p1.hLmap, ordC, flipC, hPlan)

private def emitStagedDedupRound (ns : Name) (b : CertBaseEnv) (cTy opsE decEqE bsC iccaC tgtC :
    Lean.Expr) (curRepC curKeptC : Lean.Expr) (rd : EvalDedupRoundData) :
    CoreM (Lean.Expr × Lean.Expr × Lean.Expr) := do
  let listNatTy := listTyE natTyE
  let arrNatTy := arrTyE natTyE
  let arrListNatTy := arrTyE listNatTy
  let bsSzE := mkApp2 (Lean.mkConst ``Array.size [.zero]) (mkApp2 (blc "RawBlock") b.dirTy cTy) bsC
  let srTy := prodTyE arrNatTy boolTyE
  let repN := arrRepE natTyE bsSzE bsSzE
  let (nxtC, hNxt) ← addDefEq ns "s_nxt" "h_nxt" arrNatTy rd.nextLit
    (mkApp3 (blc "buildNextInOrder") bsSzE curKeptC repN)
  let (bktsC, hBkts) ← addDefEq ns "s_bkts" "h_bkts" arrListNatTy rd.bktsLit
    (mkApp4 (tc "dedupBucketsRev") bsSzE tgtC curRepC curKeptC)
  let initPairE := prodMkE arrNatTy boolTyE (rangeArrE bsSzE) (boolE false)
  let cBase := [b.dirTy, cTy, opsE, decEqE, bsC, iccaC, nxtC, bktsC]
  let (prevOut, accPf) ← emitRangeChunks ns "h_sc" "dedupStepBucketsChunk"
    "dedupStepBucketsChunk_append" srTy initPairE cBase 0 rd.chunkOuts.size fun idx => do
      let (start, cnt, srLit, chB) := rd.chunkOuts[idx]!
      let srC ← addDefC ns s!"s_sr{idx}" arrNatTy srLit
      return (start, cnt, prodMkE arrNatTy boolTyE srC (boolE chB))
  let stepRepC := prevOut.getArg! 2
  let kBTy := prodTyE listNatTy boolTyE
  let roundTy := prodTyE arrNatTy kBTy
  let rBase := [b.dirTy, cTy, opsE, decEqE, bsC, iccaC, tgtC, curRepC, curKeptC]
  let roundLhs := mkAppsBL "dedupRound" rBase
  let mkRTrip (r k : Lean.Expr) (ch : Bool) :=
    prodMkE arrNatTy kBTy r (prodMkE listNatTy boolTyE k (boolE ch))
  if !rd.changed then
    let pf := mkAppsT "dedupRound_staged_unchanged"
      (rBase ++ [nxtC, bktsC, stepRepC, hNxt, hBkts, accPf])
    let ty := eqTyE roundTy roundLhs (mkRTrip curRepC curKeptC false)
    return (curRepC, curKeptC, Lean.mkConst (← addLayoutPrivThm (ns ++ `h_rd) ty pf))
  else
    let (nrepC, hNrep) ← addDefEq ns "s_nrep" "h_nrep" arrNatTy rd.newRepLit
      (mkApp3 (tc "dedupNewRepFast") bsSzE curRepC stepRepC)
    let (nkeptC, hNkept) ← addDefEq ns "s_nkept" "h_nkept" listNatTy rd.newKeptLit
      (mkApp2 (tc "dedupFilterKept") curKeptC nrepC)
    let pf := mkAppsT "dedupRound_staged_changed"
      (rBase ++ [nxtC, bktsC, stepRepC, nrepC, nkeptC, hNxt, hBkts, accPf, hNrep, hNkept])
    let ty := eqTyE roundTy roundLhs (mkRTrip nrepC nkeptC true)
    return (nrepC, nkeptC, Lean.mkConst (← addLayoutPrivThm (ns ++ `h_rd) ty pf))

private def emitStagedFlatDedup (ns : Name) (b : CertBaseEnv)
    (cTy opsE bsC origC synC refsC termsC laidC : Lean.Expr)
    (flatChunks : Array (Lean.Expr × Lean.Expr)) : CoreM Lean.Expr := do
  let base := [b.dirTy, cTy, opsE, bsC, origC, synC, refsC]
  let mkFlat (tsE : Lean.Expr) := mkAppsT "emitBlocksDedupFlat" (base ++ [tsE])
  if flatChunks.size ≤ 1 then return ← addEqC ns "h_flat" b.listDirTy (mkFlat termsC) laidC
  let pairDirTy := prodTyE natTyE b.listDirTy
  let listPairDirTy := listTyE pairDirTy
  let (accTs, _, accPf) ← foldIdxM flatChunks.size
    ((default : Lean.Expr), (default : Lean.Expr), (default : Lean.Expr))
    fun idx (accTs, accDs, accPf) => do
      let (tsLit, dsLit) := flatChunks[idx]!
      let tsC ← addDefC ns s!"s_fts{idx}" listPairDirTy tsLit
      let dsC ← addDefC ns s!"s_fds{idx}" b.listDirTy dsLit
      let hC ← addEqC ns s!"h_fc{idx}" b.listDirTy (mkFlat tsC) dsC
      if idx == 0 then return (tsC, dsC, hC)
      else
        let appDs := listAppE b.dirTy accDs dsC
        let isLast := idx + 1 == flatChunks.size
        let newDs := if isLast then laidC else appDs
        let hApp ←
          if isLast then addEqC ns "h_fapp" b.listDirTy appDs laidC
          else pure (eqReflE b.listDirTy newDs)
        let pf' := mkAppsT "emitBlocksDedupFlat_append"
          (base ++ [accTs, tsC, accDs, dsC, newDs, accPf, hC, hApp])
        return (listAppE pairDirTy accTs tsC, newDs, pf')
  let hTsEq ← addEqC ns "h_ftseq" listPairDirTy accTs termsC
  let pf := mkRewriteEqMp listPairDirTy b.listDirTy accTs termsC laidC hTsEq accPf `ts mkFlat
  Lean.mkConst <$> addLayoutPrivThm (ns ++ `h_flat) (eqTyE b.listDirTy (mkFlat termsC) laidC) pf

private def emitStagedEmitPermMerged (ns : Name) (b : CertBaseEnv)
    (cTy opsE decEqE bsC lmapC ordC flipC laidC bsSzE iccaC tgtC initC : Lean.Expr)
    (hDec hN hLmap hIcca hTgt hInit fRepC fKeptC termsC refsC trPair emitTy : Lean.Expr)
    (rds : Array (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Bool × Lean.Expr))
    (rawBlocksLen : Nat) (exLit origLit synLit allLit : Lean.Expr)
    (flatChunks : Array (Lean.Expr × Lean.Expr)) : CoreM Lean.Expr := do
  let listSymTy := listTyE symTyE
  let arrListSymTy := arrTyE listSymTy
  let listNatTy := listTyE natTyE
  let arrNatTy := arrTyE natTyE
  let arrListNatTy := arrTyE listNatTy
  let ctdTy := prodTyE (listTyE (prodTyE natTyE b.listDirTy)) listSymTy
  let kBTy := prodTyE listNatTy boolTyE
  let fixTripTy := prodTyE arrNatTy kBTy
  let finalTrip := prodMkE arrNatTy kBTy fRepC (prodMkE listNatTy boolTyE fKeptC (boolE true))
  let dBase := [b.dirTy, cTy, opsE, decEqE, bsC, iccaC, tgtC]
  let iterPf ← foldIdxM rds.size (eqReflE fixTripTy finalTrip) fun revI iterPf => do
    let idx := rds.size - 1 - revI
    let fuel := 2 - idx
    let (rC, kC, nrC, nkC, chB, hRd) := rds[idx]!
    if chB then
      return mkAppsT "fixIter_dedup_step_true"
        (dBase ++ [mkNatLit fuel, rC, nrC, fRepC, kC, nkC, fKeptC, boolE (idx != 0), hRd, iterPf])
    else
      return mkAppsT "fixIter_dedup_step_false" (dBase ++ [mkNatLit fuel, rC, kC, hRd])
  let hHdr ← addEqC ns "h_dhdr" boolTyE
    (mkAppsT "checkDedupHdr" [b.dirTy, cTy, opsE, bsC, fRepC, tgtC, fKeptC]) (boolE true)
  let predE := mkAppsBL "checkOneRep" [b.dirTy, cTy, opsE, decEqE, bsC, fRepC, tgtC]
  let nChk := (rawBlocksLen + 47) / 48
  let repsPf ← foldIdxM nChk (default : Lean.Expr) fun cIdx repsPf => do
    let cStart := cIdx * 48
    let cnt := min 48 (rawBlocksLen - cStart)
    let rngE := mkApp3 (Lean.mkConst ``List.range') (mkNatLit cStart) (mkNatLit cnt) (mkNatLit 1)
    let hRc ← addEqC ns s!"h_drep{cIdx}" boolTyE
      (mkApp3 (Lean.mkConst ``List.all [.zero]) natTyE rngE predE) (boolE true)
    if cIdx == 0 then return hRc
    else
      return mkAppsT "range'_all_split"
        [predE, mkNatLit 0, mkNatLit cStart, mkNatLit cnt, repsPf, hRc]
  let hChkPf := mkAppsT "checkDedup_staged"
    [b.dirTy, cTy, opsE, decEqE, bsC, fRepC, tgtC, fKeptC, hHdr, repsPf]
  let hDedupPf := mkAppsT "tryPlanDedup_staged_some"
    [b.dirTy, cTy, opsE, decEqE, bsC, ordC, lmapC, iccaC, tgtC, initC, fRepC, fKeptC,
      hDec, hN, hLmap, hIcca, hTgt, hInit, iterPf, hChkPf]
  let (exC, hEx) ← addDefEq ns "s_ex" "h_ex" arrListNatTy exLit
    (mkApp3 (blc "addExtraBids") bsSzE fRepC (arrRepE listNatTy bsSzE (listNilE natTyE)))
  let (origC, hOrig) ← addDefEq ns "s_orig" "h_orig" arrListSymTy origLit
    (mkApp4 (tc "dedupOrigArrFast") b.dirTy cTy bsC exC)
  let (synC, hSyn) ← addDefEq ns "s_syn" "h_syn" arrListSymTy synLit
    (mkApp4 (tc "dedupSynArrFast") b.dirTy cTy bsC exC)
  let (allC, hAll) ← addDefEq ns "s_all" "h_all" arrListSymTy allLit
    (mkApp3 (tc "dedupAllArrFast") bsSzE origC synC)
  let hMlaPf := mkAppsT "buildMergedLabelArrays_staged"
    [b.dirTy, cTy, bsC, fRepC, exC, origC, synC, allC, hEx, hOrig, hSyn, hAll]
  let hCtd ← addEqC ns "h_ctd" ctdTy
    (mkAppsBL "collectTermsDedup" [b.dirTy, cTy, opsE, bsC, allC, flipC, fKeptC]) trPair
  let hFlat ← emitStagedFlatDedup ns b cTy opsE bsC origC synC refsC termsC laidC flatChunks
  let pf := mkAppsT "emitPerm_staged_dedup"
    [b.dirTy, cTy, opsE, bsC, ordC, flipC, fRepC, fKeptC, origC, synC, allC,
      termsC, refsC, laidC, hDedupPf, hMlaPf, hCtd, hFlat]
  Lean.mkConst <$> addLayoutPrivThm (ns ++ `h_emit) emitTy pf

private def emitStagedEmitPerm (ns : Name) (b : CertBaseEnv) (cTy opsE bsC : Lean.Expr)
    (hN lmapC hLmap ordC flipC laidC : Lean.Expr)
    (st : EvalLayoutStageDataImpl) : CoreM Lean.Expr := do
  let emitLhs := mkApp6 (blc "emitPerm") b.dirTy cTy opsE bsC ordC flipC
  let fallback := fun () => addEqC ns "h_emit" b.listDirTy emitLhs laidC
  let some dd := st.dedup? | return ← fallback ()
  let decApp := mkApp3 (blc "LayoutOps.dirDecEq?") b.dirTy cTy opsE
  let decWhnf ← withCurrHeartbeats <| Meta.MetaM.run' <| Meta.whnf decApp
  let some decEqE :=
    if decWhnf.isAppOfArity ``Option.some 2 then some (decWhnf.getArg! 1) else none
    | return ← fallback ()
  let listSymTy := listTyE symTyE
  let arrNatTy := arrTyE natTyE
  let arrBoolTy := arrTyE boolTyE
  let bsSzE := mkApp2 (Lean.mkConst ``Array.size [.zero]) (mkApp2 (blc "RawBlock") b.dirTy cTy) bsC
  let decTy := mkApp (Lean.mkConst ``DecidableEq [.one]) b.dirTy
  let hDec ← addEqC ns "h_dec" (optTyE decTy) decApp
    (mkApp2 (Lean.mkConst ``Option.some [.zero]) decTy decEqE)
  let (iccaC, hIcca) ← addDefEq ns "s_icca" "h_icca" arrBoolTy dd.isCallContLit
    (mkApp4 (tc "dedupIsCallContFast") b.dirTy cTy opsE bsC)
  let (tgtC, hTgt) ← addDefEq ns "s_tgt" "h_tgt" arrNatTy dd.tgtHintLit
    (mkApp5 (tc "dedupTgtHintFast") b.dirTy cTy opsE bsC lmapC)
  let (initC, hInit) ← addDefEq ns "s_initr" "h_initr" arrNatTy dd.initRepLit (rangeArrE bsSzE)
  let (curRepC, curKeptC, rds) ← foldIdxM dd.rounds.size
    (initC, ordC, (#[] : Array (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Bool × Lean.Expr)))
    fun idx (curRepC, curKeptC, rds) => do
      let rd := dd.rounds[idx]!
      let (nrC, nkC, hRd) ← emitStagedDedupRound (ns ++ Name.mkSimple s!"r{idx}") b cTy opsE decEqE
        bsC iccaC tgtC curRepC curKeptC rd
      return (nrC, nkC, rds.push (curRepC, curKeptC, nrC, nkC, rd.changed, hRd))
  let listPairDirTy := listTyE (prodTyE natTyE b.listDirTy)
  let ctdTy := prodTyE listPairDirTy listSymTy
  let termsC ← addDefC ns "s_terms" listPairDirTy dd.termsLit
  let refsC ← addDefC ns "s_refs" listSymTy dd.refsLit
  let trPair := prodMkE listPairDirTy listSymTy termsC refsC
  let emitTy := eqTyE b.listDirTy emitLhs laidC
  match dd.merged? with
  | none =>
    let (_, _, _, _, _, hR0) := rds[0]!
    let hDedupPf := mkAppsT "tryPlanDedup_staged_none"
      [b.dirTy, cTy, opsE, decEqE, bsC, ordC, lmapC, iccaC, tgtC, initC,
        hDec, hN, hLmap, hIcca, hTgt, hInit, hR0]
    let hCt ← addEqC ns "h_ct" ctdTy
      (mkApp6 (blc "collectTerms") b.dirTy cTy opsE bsC flipC ordC) trPair
    let hFlat ← addEqC ns "h_flat" b.listDirTy
      (mkApp6 (tc "emitBlocksPlainFlat") b.dirTy cTy opsE bsC refsC termsC) laidC
    let pf := mkAppsT "emitPerm_staged_nodedup"
      [b.dirTy, cTy, opsE, bsC, ordC, flipC, termsC, refsC, laidC, hDedupPf, hCt, hFlat]
    Lean.mkConst <$> addLayoutPrivThm (ns ++ `h_emit) emitTy pf
  | some (_, _, exLit, origLit, synLit, allLit) =>
    emitStagedEmitPermMerged ns b cTy opsE decEqE bsC lmapC ordC flipC laidC bsSzE iccaC tgtC initC
      hDec hN hLmap hIcca hTgt hInit curRepC curKeptC termsC refsC trPair emitTy rds
      st.rawBlocksLen exLit origLit synLit allLit dd.flatChunks

private structure PostParseOut where
  fnLit : Lean.Expr
  defC : Lean.Expr
  rbC : Lean.Expr
  blC : Lean.Expr
  bsC : Lean.Expr
  arrBlkTy : Lean.Expr
  hLen : Lean.Expr
  hLbl : Lean.Expr
  hRel : Lean.Expr
  hDef : Lean.Expr
  hNd : Lean.Expr
  hRb : Lean.Expr
  hRbLen : Lean.Expr
  hBl : Lean.Expr
  hSf : Lean.Expr
  hTv : Lean.Expr

private def emitPostParseStage (ns : Name) (b : CertBaseEnv) (cTy opsE rawCodeC d0Lit : Lean.Expr)
    (st : EvalLayoutStageDataImpl) : CoreM PostParseOut := do
  let fnLit := Lean.toExpr st.fnSym
  let listSymTy := listTyE symTyE
  let rawBlkTy := mkApp2 (blc "RawBlock") b.dirTy cTy
  let listBlkTy := listTyE rawBlkTy
  let arrBlkTy := arrTyE rawBlkTy
  let rawLenE := mkApp2 (Lean.mkConst ``List.length [.zero]) b.dirTy rawCodeC
  let bigBoundE ← withCurrHeartbeats <| Meta.MetaM.run' <|
    mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 30]
  let hLen ← addEqC ns "h_len" boolTyE (decGeE rawLenE bigBoundE) (boolE false)
  let hLbl ← addEqC ns "h_lbl" (optTyE symTyE)
    (mkApp2 (mkApp2 (blc "LayoutOps.labelOf?") b.dirTy cTy) opsE d0Lit)
    (mkApp2 (Lean.mkConst ``Option.some [.zero]) symTyE fnLit)
  let hRel ← addEqC ns "h_rel" boolTyE
    (mkApp3 (Lean.mkConst ``List.all [.zero]) b.dirTy rawCodeC
      (mkApp (mkApp2 (blc "LayoutOps.isRelocatable") b.dirTy cTy) opsE)) (boolE true)
  let (defC, hDef) ← addDefEq ns "s_def" "h_def" listSymTy st.definedLit
    (mkApp4 (blc "collectLabels") b.dirTy cTy opsE rawCodeC)
  let hNd ← emitStagedSymsNodup ns defC st.definedLen
  let (rbC, hRb) ← addDefEq ns "s_rb" "h_rb" listBlkTy st.rawBlocksLit
    (mkAppsBL "parseBlocksAux"
      [b.dirTy, cTy, opsE, defC, listNilE symTyE, listNilE b.dirTy, listNilE rawBlkTy, rawCodeC])
  let rbLenE := mkApp2 (Lean.mkConst ``List.length [.zero]) rawBlkTy rbC
  let hRbLen ← addEqC ns "h_rblen" boolTyE (decLeE rbLenE (mkNatLit 2)) (boolE false)
  let baseE := mkApp2 (blc "freshLabelBase") fnLit defC
  let (blC, hBl) ← addDefEq ns "s_bl" "h_bl" listBlkTy st.blocksListLit
    (mkAppsBL "assignSynLabels" [b.dirTy, cTy, fnLit, baseE, mkNatLit 0, rbC])
  let hSf ← emitStagedSynFresh ns b.dirTy cTy rawBlkTy defC blC st.rawBlocksLen
  let bsC ← addDefC ns "s_bs" arrBlkTy (mkApp2 (Lean.mkConst ``Array.mk [.zero]) rawBlkTy blC)
  let hTv ← addEqC ns "h_tv" boolTyE (mkApp3 (blc "blocksTermsValid") b.dirTy cTy bsC) (boolE true)
  return {
    fnLit := fnLit, defC := defC, rbC := rbC, blC := blC, bsC := bsC, arrBlkTy := arrBlkTy,
    hLen := hLen, hLbl := hLbl, hRel := hRel, hDef := hDef, hNd := hNd, hRb := hRb,
    hRbLen := hRbLen, hBl := hBl, hSf := hSf, hTv := hTv }

private def emitStagedPostPairImpl (fnNs : Name) (b : CertBaseEnv)
    (rawCodeC codeE rawCodeLit : Lean.Expr) (st : EvalLayoutStageDataImpl) : CoreM Name := do
  let fallback := fun () => addLayoutPrivEq (fnNs ++ `h_lowp) b.listDirTy
    (mkApp2 (tc "Isa.postPair") b.isaE rawCodeC) codeE
  if !rawCodeLit.isAppOfArity ``List.cons 3 then return ← fallback ()
  let some detected ← withCurrHeartbeats <| Meta.MetaM.run' (detectLayoutPostPair b.isaE b.dirTy)
    | return ← fallback ()
  let cTy := detected.cTy
  let opsE := detected.opsE
  let ns := fnNs ++ `post
  let rawArgs := rawCodeLit.getAppArgs
  let d0Lit := rawArgs[1]!
  let restLit := rawArgs[2]!
  let p ← emitPostParseStage ns b cTy opsE rawCodeC d0Lit st
  let (hN, lmapC, hLmap, ordC, flipC, hOrd) ← emitStagedPlanOrder ns b cTy opsE p.bsC st
  let hChk ← addEqC ns "h_chk" boolTyE
    (mkApp5 (blc "checkPerm") b.dirTy cTy opsE p.bsC ordC) (boolE true)
  let (laidC, wrapPf?) ← match detected.wrapFn? with
    | none => pure (codeE, none)
    | some wrapE =>
      let laidC ← addDefC ns "s_laid" b.listDirTy st.laidOutLit
      let hWrap ← addEqC ns "h_wrap" b.listDirTy (mkApp wrapE laidC) codeE
      pure (laidC, some (wrapE, hWrap))
  let hEmit ← emitStagedEmitPerm ns b cTy opsE p.bsC hN lmapC hLmap ordC flipC laidC st
  let ldE := mkApp4 (blc "layoutDirs") b.dirTy cTy opsE rawCodeC
  let hLayoutPf := mkAppsT "layoutDirs_staged"
    [b.dirTy, cTy, opsE, rawCodeC, d0Lit, restLit, p.fnLit, p.defC, p.rbC, p.blC, p.bsC, ordC,
      flipC, laidC, p.hLen, eqReflE b.listDirTy rawCodeC, p.hLbl, p.hRel, p.hDef, p.hNd, p.hRb,
      p.hRbLen, p.hBl, p.hSf, eqReflE p.arrBlkTy p.bsC, p.hTv, hOrd, hChk, hEmit]
  let hLayout := Lean.mkConst (← addLayoutPrivThm (ns ++ `h_layout)
    (eqTyE b.listDirTy ldE laidC) hLayoutPf)
  let midE := match wrapPf? with | none => ldE | some (wrapE, _) => mkApp wrapE ldE
  let listFnTy := Lean.mkForall `xs .default b.listDirTy b.listDirTy
  let midFnE := Lean.mkLambda `xs .default b.listDirTy <|
    let core := mkApp4 (blc "layoutDirs") b.dirTy cTy opsE (Lean.mkBVar 0)
    match wrapPf? with | none => core | some (wrapE, _) => mkApp wrapE core
  let postFnE := mkApp (tc "Isa.postPair") b.isaE
  let hFnEq ← addEqC ns "h_pfn" listFnTy postFnE midFnE
  let hStep0 := mkApp6 (Lean.mkConst ``congrFun [.one, .one]) b.listDirTy
    (Lean.mkLambda `_ .default b.listDirTy b.listDirTy) postFnE midFnE hFnEq rawCodeC
  let hMidEq := match wrapPf? with
    | none => hLayout
    | some (wrapE, hWrap) =>
      let hCong := mkApp6 (Lean.mkConst ``congrArg [.one, .one]) b.listDirTy b.listDirTy
        ldE laidC wrapE hLayout
      eqTransE b.listDirTy (mkApp wrapE ldE) (mkApp wrapE laidC) codeE hCong hWrap
  let postApp := mkApp2 (tc "Isa.postPair") b.isaE rawCodeC
  let fullPf := eqTransE b.listDirTy postApp midE codeE hStep0 hMidEq
  addLayoutPrivThm (fnNs ++ `h_lowp) (eqTyE b.listDirTy postApp codeE) fullPf

private def evalLayoutStageCore {D C : Type} (ops : BlockLayout.LayoutOps D C)
    (toExprDir : List D → Lean.Expr) (toExprC : C → Lean.Expr) (dirTy cTy : Lean.Expr)
    (raw : List D) : Option EvalLayoutStageData := do
  if raw.length ≥ 2 ^ 30 then none
  let d0 :: _ := raw | none
  let fnSym ← ops.labelOf? d0
  if !raw.all ops.isRelocatable then none
  let defined := BlockLayout.collectLabels ops raw
  if !BlockLayout.symsNodup defined then none
  let rawBlocks := BlockLayout.parseBlocksAux ops defined [] [] [] raw
  if rawBlocks.length ≤ 2 then none
  let base := BlockLayout.freshLabelBase fnSym defined
  let blocksList := BlockLayout.assignSynLabels fnSym base 0 rawBlocks
  if !BlockLayout.synLabelsFresh defined blocksList then none
  let bs := blocksList.toArray
  if !BlockLayout.blocksTermsValid bs then none
  if bs.size ≤ 2 then none
  let lmap := BlockLayout.buildLabelMap bs
  let cfg := BlockLayout.buildCfg bs lmap
  let cfgChunks :=
    if bs.size > 64 then
      (chunkRangeStep 0 bs.size 32
        (Array.replicate bs.size [], Array.replicate bs.size []) fun cStart cnt cSt =>
        let cSt' := BlockLayout.cfgRange bs lmap cStart cnt cSt
        (cSt', (cStart, cnt, Lean.toExpr cSt'))).2
    else #[]
  let reach := BlockLayout.computeReachMask bs.size cfg.1
  let dom := BlockLayout.computeDoms bs.size reach cfg.2
  let domsStage? := if bs.size > 64 then evalDomsStage bs.size reach cfg.2 else none
  let loops := BlockLayout.computeLoops bs.size reach cfg.1 cfg.2 dom
  let loopsStage? :=
    if bs.size > 64 then some (evalLoopsStage bs.size reach cfg.1 cfg.2 dom) else none
  let cold0 : BlockLayout.BlockMask :=
    BlockLayout.foldRange 0 bs.size 0 fun i acc =>
      let b := bs[i]!
      if BlockLayout.blockIsNoFall b || b.body.any ops.isColdCall then
        BlockLayout.maskSet acc i
      else acc
  let cold := planOrderCold ops bs cfg.1 loops.2.1
  let edges := planOrderEdges ops bs lmap cfg.1 cfg.2 dom loops.1 loops.2.1 loops.2.2 cold
  let edgesChunks :=
    if bs.size > 64 then
      (chunkRangeStep 0 bs.size 32 ([] : List BlockLayout.WeightedEdge) fun eStart cnt eAcc =>
        let eAcc' := BlockLayout.planEdgesRange ops bs lmap cfg.1 cfg.2 dom loops.1 loops.2.1
          loops.2.2 cold eStart cnt eAcc
        (eAcc', (eStart, cnt, weightedEdgesToExpr eAcc'))).2
    else #[]
  let merge := planOrderChainMerge bs cfg.2 dom loops.1 loops.2.1 loops.2.2 cold edges
  let initIds := (List.range bs.size).toArray
  let mergeChunks :=
    if edges.length > 48 then
      (chunkListStep 32 edges (initIds, initIds, Array.replicate bs.size bs.size,
        (0 : BlockLayout.BlockMask)) fun sl mSt =>
        let mSt' := BlockLayout.planChainMergeSlice bs cfg.2 dom loops.1 loops.2.1 loops.2.2
          cold mSt sl
        (mSt', (weightedEdgesToExpr sl, Lean.toExpr mSt'))).2
    else #[]
  let preds := planOrderChainPreds bs cfg.1 dom cold merge.1 merge.2.2.1 merge.2.2.2
  let predsChunks :=
    if bs.size > 64 && preds.1.length > 32 then
      (chunkListStep 32 preds.1 ((0 : BlockLayout.BlockMask), (0 : BlockLayout.BlockMask),
        Array.replicate bs.size (0 : BlockLayout.BlockMask),
        Array.replicate bs.size (0 : BlockLayout.BlockMask)) fun sl pSt =>
        let pSt' := BlockLayout.planChainPredsSlice bs cfg.1 dom cold merge.1 merge.2.2.1 pSt sl
        (pSt', (Lean.toExpr sl, Lean.toExpr pSt'))).2
    else #[]
  let order := planOrderPick bs cfg.1 loops.1 loops.2.2 merge.1 merge.2.1 merge.2.2.1
    preds.1 preds.2.1 preds.2.2.1 preds.2.2.2.1 preds.2.2.2.2
  let (pickChunks, pickOrdLit) :=
    if bs.size > 64 && preds.1.length > 33 then
      let (pkSt, chunks) := chunkRangeStep 1 preds.1.length 32
        (([0] : List Nat), BlockLayout.maskSet 0 0) fun pkStart cnt pkSt =>
        let pkSt' := BlockLayout.planPickRange bs cfg.1 loops.1 loops.2.2 merge.1 merge.2.1 preds.1
          preds.2.1 preds.2.2.1 preds.2.2.2.1 preds.2.2.2.2 pkStart cnt pkSt
        (pkSt', (pkStart, cnt, Lean.toExpr pkSt'.1, Lean.toExpr pkSt'.2))
      (chunks, Lean.toExpr pkSt.1)
    else (#[], default)
  let flipMask :=
    BlockLayout.computeFlipMask bs lmap dom loops.1 loops.2.1 loops.2.2 cold order 0
  if !BlockLayout.checkPerm ops bs order then none
  let laidOut := BlockLayout.emitPerm ops bs order flipMask
  let rawBlkTy := mkApp2 (blc "RawBlock") dirTy cTy
  let dedup? :=
    if bs.size > 64 then evalDedupStage ops toExprDir dirTy bs lmap order flipMask else none
  let st : EvalLayoutStageDataImpl := {
    fnSym, definedLen := defined.length, definedLit := Lean.toExpr defined,
    rawBlocksLen := rawBlocks.length,
    rawBlocksLit := mkExprList .zero rawBlkTy
      (rawBlocks.map (rawBlockToExpr toExprDir toExprC dirTy cTy)),
    blocksListLit := mkExprList .zero rawBlkTy
      (blocksList.map (rawBlockToExpr toExprDir toExprC dirTy cTy)),
    lmapLit := Lean.toExpr lmap, cfgChunks, cfgLit := Lean.toExpr cfg,
    reachLit := Lean.toExpr reach, domsStage?, domLit := Lean.toExpr dom,
    loopsStage?, loopsLit := Lean.toExpr loops,
    cold0Lit := Lean.toExpr cold0, coldLit := Lean.toExpr cold,
    edgesChunks, edgesLit := weightedEdgesToExpr edges,
    mergeChunks, mergeInitLit := Lean.toExpr initIds, mergeLit := Lean.toExpr merge,
    predsHeadsLit := Lean.toExpr preds.1, predsChunks, predsLit := Lean.toExpr preds,
    pickChunks, pickOrdLit, orderLit := Lean.toExpr order,
    flipMaskLit := Lean.toExpr flipMask, laidOutLit := toExprDir laidOut, dedup?
  }
  return ⟨fun fnNs b rawCodeC codeE rawCodeLit =>
    emitStagedPostPairImpl fnNs b rawCodeC codeE rawCodeLit st⟩

/-! ## 4. Public Entrypoints -/

/-- Evaluate staged `BlockLayout.layoutDirs` + `planOrder` intermediates when `raw` takes the
nontrivial permutation path (`> 2` blocks). Returns `none` for trivial/fallback inputs. -/
@[nospecialize] public def evalLayoutStage {D C : Type} (ops : BlockLayout.LayoutOps D C)
    [Lean.ToExpr (List D)] [Lean.ToExpr C] (raw : List D) : Option EvalLayoutStageData :=
  evalLayoutStageCore ops (Lean.toExpr (α := List D)) (Lean.toExpr (α := C))
    (Lean.toTypeExpr (List D)).appArg! (Lean.toTypeExpr C) raw

/-- Build the `Option (List I.Directive → Option EvalLayoutStageData)` expression for
staged `BlockLayout` evaluation on targets whose `postPair` routes through `layoutDirs`. -/
public def mkLayoutRunnerExpr (b : CertBaseEnv) : MetaM Lean.Expr := do
  let optEvalTy := optTyE (tc "EvalLayoutStageData")
  let runnerTy := Lean.mkForall `_ .default b.listDirTy optEvalTy
  match ← detectLayoutPostPair b.isaE b.dirTy with
  | none => return mkApp (Lean.mkConst ``Option.none [.zero]) runnerTy
  | some d =>
    let some cToExprInst ← synthInstance? (mkApp (Lean.mkConst ``Lean.ToExpr [.zero]) d.cTy)
      | return mkApp (Lean.mkConst ``Option.none [.zero]) runnerTy
    let runner := mkApp5 (Lean.mkConst ``LeanQbe.T.evalLayoutStage)
      b.dirTy d.cTy d.opsE b.toExprDirInst cToExprInst
    return mkApp2 (Lean.mkConst ``Option.some [.zero]) runnerTy runner

/-- Emit staged `Isa.postPair rawCodeC = codeE` proof via `BlockLayout.layoutDirs` staging. -/
public def emitStagedPostPair (fnNs : Name) (b : CertBaseEnv)
    (rawCodeC codeE rawCodeLit : Lean.Expr) (layout? : Option EvalLayoutStageData) :
    CoreM Name := do
  match layout? with
  | none =>
    addLayoutPrivEq (fnNs ++ `h_lowp) b.listDirTy
      (mkApp2 (tc "Isa.postPair") b.isaE rawCodeC) codeE
  | some st => st.emit fnNs b rawCodeC codeE rawCodeLit

end

end LeanQbe.T
