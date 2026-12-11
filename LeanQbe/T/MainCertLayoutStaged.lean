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

public section

namespace LeanQbe.T

meta section

open Lean Elab Command Meta

private def addLayoutPrivDef (declNm : Name) (ty val : Lean.Expr) : CoreM Name :=
  withCurrHeartbeats do
    let pnm := Lean.mkPrivateName (← getEnv) declNm
    let decl := Declaration.defnDecl {
      name := pnm, levelParams := [], type := ty, value := val,
      hints := .abbrev, safety := .safe }
    addDecl decl
    modifyEnv (Lean.addNoncomputable · pnm)
    return pnm

private def addLayoutPrivEq (declNm : Name) (eqTy lhs rhs : Lean.Expr) : CoreM Name := do
  let pnm := Lean.mkPrivateName (← getEnv) declNm
  addKernelEqThm pnm eqTy lhs rhs .zero
  return pnm

private def addLayoutPrivThm (declNm : Name) (ty val : Lean.Expr) : CoreM Name := do
  let pnm := Lean.mkPrivateName (← getEnv) declNm
  addCertThm pnm ty val
  return pnm

/-- Pre-evaluated intermediates for one staged `BlockLayout.dedupRound`. -/
structure EvalDedupRoundData where
  nextLit : Lean.Expr
  bktsLit : Lean.Expr
  chunkOuts : Array (Nat × Nat × Lean.Expr × Bool)
  stepRepLit : Lean.Expr
  changed : Bool
  newRepLit : Lean.Expr
  newKeptLit : Lean.Expr
  deriving Inhabited

/-- Pre-evaluated intermediates for staged `BlockLayout.emitPerm` (`bs.size > 64`). -/
structure EvalDedupStageData where
  isCallContLit : Lean.Expr
  tgtHintLit : Lean.Expr
  initRepLit : Lean.Expr
  rounds : Array EvalDedupRoundData
  merged? : Option (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr)
  termsLit : Lean.Expr
  refsLit : Lean.Expr
  flatChunks : Array (Lean.Expr × Lean.Expr) := #[]
  deriving Inhabited

/-- Pre-evaluated intermediates for staged `BlockLayout.computeDoms` (`bs.size > 64`). -/
structure EvalDomsStageData where
  dom0Lit : Lean.Expr
  rounds : Array (Array (Nat × Nat × Lean.Expr × Bool) × Bool)
  deriving Inhabited

/-- Pre-evaluated intermediates for staged `BlockLayout.computeLoops` (`bs.size > 64`). -/
structure EvalLoopsStageData where
  hdrChunks : Array (Nat × Nat × Lean.Expr × Lean.Expr)
  sortedLit : Lean.Expr
  depthLoops : Array (Nat × Nat × Nat × Array (Nat × Nat × Lean.Expr × Lean.Expr))
  deriving Inhabited

/-- Pre-evaluated intermediate expressions for one nontrivial `BlockLayout.layoutDirs` pass. -/
structure EvalLayoutStageData where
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
  deriving Inhabited

private def weightedEdgeToExpr (e : BlockLayout.WeightedEdge) : Lean.Expr :=
  mkApp3 (Lean.mkConst ``LeanQbe.T.BlockLayout.WeightedEdge.mk)
    (Lean.toExpr e.prio) (mkNatLit e.u) (mkNatLit e.v)

private def weightedEdgesToExpr (es : List BlockLayout.WeightedEdge) : Lean.Expr :=
  mkExprList .zero (Lean.mkConst ``LeanQbe.T.BlockLayout.WeightedEdge)
    (es.map weightedEdgeToExpr)

private def origTermToExpr {C : Type} [Lean.ToExpr C] (cTy : Lean.Expr) :
    BlockLayout.OrigTerm C → Lean.Expr
  | .fallthrough nf =>
    mkApp2 (Lean.mkConst ``LeanQbe.T.BlockLayout.OrigTerm.fallthrough) cTy (Lean.toExpr nf)
  | .jmp tgt =>
    mkApp2 (Lean.mkConst ``LeanQbe.T.BlockLayout.OrigTerm.jmp) cTy (Lean.toExpr tgt)
  | .condFall cc tgt =>
    mkApp3 (Lean.mkConst ``LeanQbe.T.BlockLayout.OrigTerm.condFall) cTy
      (Lean.toExpr cc) (Lean.toExpr tgt)
  | .condJmp cc tgt fall =>
    mkApp4 (Lean.mkConst ``LeanQbe.T.BlockLayout.OrigTerm.condJmp) cTy
      (Lean.toExpr cc) (Lean.toExpr tgt) (Lean.toExpr fall)

private def rawBlockToExpr {D C : Type} [Lean.ToExpr (List D)] [Lean.ToExpr C]
    (dirTy cTy : Lean.Expr) (b : BlockLayout.RawBlock D C) : Lean.Expr :=
  mkApp6 (Lean.mkConst ``LeanQbe.T.BlockLayout.RawBlock.mk) dirTy cTy
    (Lean.toExpr b.lbls) (Lean.toExpr b.synLbl?) (Lean.toExpr b.body) (origTermToExpr cTy b.term)

/-- Evaluate one chunk `[start, start + count)` of `planOrderEdges`'s candidate-edge collector. -/
private def evalEdgesRawChunk {D C : Type} (ops : BlockLayout.LayoutOps D C)
    (bs : Array (BlockLayout.RawBlock D C)) (lmap : List (Sym × Nat))
    (succs preds : Array (List Nat)) (dom hdrMask : Array BlockLayout.BlockMask)
    (loopDepth : Array Nat) (innerHdr : Array Int) (isColdAny : BlockLayout.BlockMask)
    (start count : Nat) (acc : List BlockLayout.WeightedEdge) :
    List BlockLayout.WeightedEdge :=
  let n := bs.size
  let lastMustStayLast : Bool :=
    match bs[n - 1]!.term with | .fallthrough false => true | _ => false
  let isBackEdge (u v : Nat) : Bool := v < n && BlockLayout.inBitMask dom[u]! v
  let staysInLoop (u v : Nat) : Bool :=
    let hu := innerHdr[u]!
    if hu ≥ 0 then BlockLayout.inBitMask hdrMask[hu.toNat]! v else true
  let leadsToDeeper (u v : Nat) : Bool :=
    if loopDepth[v]! > loopDepth[u]! then true
    else if !BlockLayout.inBitMask isColdAny v && loopDepth[v]! == loopDepth[u]! then
      match succs[v]! with
      | [w] => w < n && loopDepth[w]! > loopDepth[u]!
      | _ => false
    else false
  let scoreEdge (u v : Nat) (isUncond isBestArm origFt : Bool) : Int :=
    let cu := BlockLayout.inBitMask isColdAny u; let cv := BlockLayout.inBitMask isColdAny v
    let tier : Int := if !cu && !cv then 2 else if cu && cv then 1 else 0
    let sameL : Int := if staysInLoop u v then 1 else 0
    let d : Int := if sameL == 1 then Int.ofNat (Nat.min loopDepth[u]! loopDepth[v]!) else 0
    let uncond : Int := if isUncond then 1 else 0
    let deeper : Int := if leadsToDeeper u v then 1 else 0
    let retPen : Int :=
      if BlockLayout.blockIsNoFall bs[v]! && preds[v]!.length > 1 then -1 else 0
    let hot : Int := (if isUncond then 1 else if isBestArm then 2 else 0) + retPen
    let oft : Int := if origFt then 1 else 0
    tier * 1000000 + d * 10000 + sameL * 2000 + uncond * 500 + deeper * 200 +
      hot * 40 + oft * 10
  let isLatchOnly (bm : BlockLayout.BlockMask) (v : Nat) : Bool :=
    BlockLayout.inBitMask bm v &&
      let bv := bs[v]!
      bv.body.length ≤ 2 && !bv.body.any ops.isCall &&
        let ss := succs[v]!
        !ss.isEmpty &&
          ss.any (fun w => isBackEdge v w) &&
          ss.all (fun w => isBackEdge v w || !BlockLayout.inBitMask bm w)
  let isContinueHop (bm : BlockLayout.BlockMask) (v : Nat) : Bool :=
    BlockLayout.inBitMask bm v &&
      let bv := bs[v]!
      bv.body.length ≤ 2 && !bv.body.any ops.hasMem && !bv.body.any ops.isCall &&
        match succs[v]! with
        | [w] => w < n && isLatchOnly bm w
        | _ => false
  let isTinyOuterScanFastLatch (hu : Int) (bm : BlockLayout.BlockMask) (u v : Nat) : Bool :=
    hu ≥ 0 && u == hu.toNat && preds[v]!.length == 1 &&
      bs[u]!.body.length + bs[v]!.body.length ≤ 6 &&
      isLatchOnly bm v &&
      (succs[u]!).any fun s =>
        s < n && s != v &&
          (loopDepth[s]! > loopDepth[u]! ||
           (succs[s]!).any (fun s2 => s2 < n && loopDepth[s2]! > loopDepth[u]!))
  let armHotScore (u v : Nat) (origFt : Bool) : Int :=
    let hu := innerHdr[u]!
    let inL : Int := if hu ≥ 0 && BlockLayout.inBitMask hdrMask[hu.toNat]! v then 1 else 0
    let notC : Int := if BlockLayout.inBitMask isColdAny v then 0 else 1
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
  BlockLayout.foldRange start count acc fun u acc =>
    if lastMustStayLast && u == n - 1 then acc
    else
      let b := bs[u]!
      match b.term with
      | .fallthrough true => acc
      | .fallthrough false =>
        if u + 1 < n then
          let v := u + 1
          if BlockLayout.blockEndsInCall ops b then { prio := 1000000000, u, v } :: acc
          else if !isBackEdge u v then { prio := scoreEdge u v true true true, u, v } :: acc
          else acc
        else acc
      | .jmp tgt =>
        match BlockLayout.lookupBid lmap tgt with
        | some v =>
          if v != 0 && v != u && !isBackEdge u v then
            { prio := scoreEdge u v true true false, u, v } :: acc
          else acc
        | none => acc
      | .condFall _ tgt =>
        let t? := BlockLayout.lookupBid lmap tgt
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
        let t? := BlockLayout.lookupBid lmap tgt; let f? := BlockLayout.lookupBid lmap fall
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

/-- Evaluate one slice of `planOrderChainMerge`'s `sortedEdges.foldl`. -/
private def evalChainMergeChunk {D C : Type} (bs : Array (BlockLayout.RawBlock D C))
    (preds : Array (List Nat)) (dom hdrMask : Array BlockLayout.BlockMask)
    (loopDepth : Array Nat) (innerHdr : Array Int) (isColdAny : BlockLayout.BlockMask)
    (st : Array Nat × Array Nat × Array Nat × BlockLayout.BlockMask)
    (edges : List BlockLayout.WeightedEdge) :
    Array Nat × Array Nat × Array Nat × BlockLayout.BlockMask :=
  let n := bs.size
  let lastMustStayLast : Bool :=
    match bs[n - 1]!.term with | .fallthrough false => true | _ => false
  let isBackEdge (u v : Nat) : Bool := v < n && BlockLayout.inBitMask dom[u]! v
  let staysInLoop (u v : Nat) : Bool :=
    let hu := innerHdr[u]!
    if hu ≥ 0 then BlockLayout.inBitMask hdrMask[hu.toNat]! v else true
  let hasOtherNonDomWarmPred (u v : Nat) : Bool :=
    !BlockLayout.inBitMask isColdAny u && !BlockLayout.inBitMask isColdAny v &&
      (preds[v]!).any fun p =>
        p < n && p != u && !BlockLayout.inBitMask isColdAny p && !isBackEdge p v &&
          !BlockLayout.inBitMask dom[u]! p
  edges.foldl (fun (ch, ct, cn, mh) e =>
    let u := e.u; let v := e.v; let cu := ch[u]!; let cv := ch[v]!
    if cu != cv && ct[cu]! == u && v == cv && !BlockLayout.inBitMask mh cv then
      let mandatory := e.prio ≥ (1000000000 : Int)
      if (!mandatory && !BlockLayout.inBitMask isColdAny u &&
            BlockLayout.inBitMask isColdAny v && loopDepth[u]! > 0) ||
         (!mandatory && !staysInLoop u v) || (!mandatory && hasOtherNonDomWarmPred u v) ||
         (lastMustStayLast && ct[cu]! == n - 1) then (ch, ct, cn, mh)
      else
        let cn' := cn.set! u v; let ct' := ct.set! cu ct[cv]!
        let mh' := BlockLayout.maskSet mh cv
        let ch' := BlockLayout.updateChainHeads n cn' cu n cv ch; (ch', ct', cn', mh')
    else (ch, ct, cn, mh)) st

/-- Pre-evaluate staged `BlockLayout.emitPerm` intermediates for large functions (`bs.size > 64`),
eliminating `Array.ofFn` `Nat.brecOn` kernel blowups and chunking bucket/check/flatMap sweeps. -/
private def evalDedupStage {D C : Type} (ops : BlockLayout.LayoutOps D C)
    [Lean.ToExpr (List D)] (dirTy : Lean.Expr)
    (bs : Array (BlockLayout.RawBlock D C)) (lmap : List (Sym × Nat))
    (order : List Nat) (flipMask : Nat) : Option EvalDedupStageData := do
  let some decEq := ops.dirDecEq? | none
  let n := bs.size
  let icca : Array Bool := Array.ofFn fun (i : Fin n) =>
    let bid := i.1
    if _ : 0 < bid then
      let prev := bs[bid - 1]'(by omega)
      match prev.term with
      | .fallthrough false => BlockLayout.blockEndsInCall ops prev
      | _ => false
    else false
  let tgt : Array Nat := Array.ofFn fun (i : Fin n) =>
    let bid := i.1
    let b := bs[bid]
    if bid == 0 || b.body.isEmpty then n + 1
    else
      match b.term with
      | .fallthrough true => n
      | .jmp t =>
        match BlockLayout.lookupBid lmap t with
        | some v => if v < n then v else n + 1
        | none => n + 1
      | .fallthrough false =>
        if bid + 1 < n && !BlockLayout.blockEndsInCall ops b then bid + 1 else n + 1
      | _ => n + 1
  let initRep := (List.range n).toArray
  let chunkSz : Nat := 48
  let mut curRep := initRep
  let mut curKept := order
  let mut anyM := false
  let mut rounds : Array EvalDedupRoundData := #[]
  for _ in [:3] do
    let nxt := BlockLayout.buildNextInOrder n curKept (Array.replicate n n)
    let bkts : Array (List Nat) := curKept.foldl (fun acc bid =>
      if bid == 0 then acc
      else
        let rt := tgt[bid]?.getD (n + 1)
        if rt ≤ n then
          let key := if rt < n then curRep[rt]?.getD rt else n
          if hk : key < acc.size then acc.set key (bid :: acc[key]) else acc
        else acc) (Array.replicate (n + 1) [])
    let mut st : Array Nat × Bool := ((List.range n).toArray, false)
    let mut start := 0
    let mut chunkOuts : Array (Nat × Nat × Lean.Expr × Bool) := #[]
    while start < n + 1 do
      let cnt := min chunkSz (n + 1 - start)
      st := BlockLayout.foldRange start cnt st fun key (sr, ch) =>
        let bktRev := bkts[key]?.getD []
        match bktRev with
        | [] | [_] => (sr, ch)
        | _ =>
          let bkt := bktRev.reverse
          let classes := BlockLayout.groupBucketClasses ops decEq bs bkt.length bkt []
          classes.foldl (fun (sr1, ch1) cls =>
            let canon := BlockLayout.pickClassCanon icca nxt n key cls
            cls.foldl (fun (sr2, ch2) b =>
              if b != canon && !(icca[b]?.getD false) && b < sr2.size then
                (sr2.set! b canon, true)
              else (sr2, ch2)) (sr1, ch1)) (sr, ch)
      chunkOuts := chunkOuts.push (start, cnt, Lean.toExpr st.1, st.2)
      start := start + cnt
    if !st.2 then
      rounds := rounds.push {
        nextLit := Lean.toExpr nxt, bktsLit := Lean.toExpr bkts, chunkOuts,
        stepRepLit := Lean.toExpr st.1, changed := false,
        newRepLit := Lean.toExpr curRep, newKeptLit := Lean.toExpr curKept }
      break
    else
      let newRep : Array Nat := Array.ofFn fun (i : Fin n) =>
        let r1 := curRep[i.1]?.getD i.1
        st.1[r1]?.getD r1
      let newKept := curKept.filter fun b => newRep[b]?.getD b == b
      rounds := rounds.push {
        nextLit := Lean.toExpr nxt, bktsLit := Lean.toExpr bkts, chunkOuts,
        stepRepLit := Lean.toExpr st.1, changed := true,
        newRepLit := Lean.toExpr newRep, newKeptLit := Lean.toExpr newKept }
      curRep := newRep
      curKept := newKept
      anyM := true
  let listDirTy := mkApp (Lean.mkConst ``List [.zero]) dirTy
  let pairDirTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) (Lean.mkConst ``Nat) listDirTy
  let encTerms (ts : List (Nat × List D)) : Lean.Expr :=
    mkExprList .zero pairDirTy <| ts.map fun (bid, td) =>
      mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) (Lean.mkConst ``Nat) listDirTy
        (mkNatLit bid) (Lean.toExpr td)
  if anyM then
    if !BlockLayout.checkDedup ops decEq bs curRep tgt curKept then none
    let extras := BlockLayout.addExtraBids n curRep (Array.replicate n [])
    let (orig, syn, all) := BlockLayout.buildMergedLabelArrays bs curRep
    let (terms, refs) := BlockLayout.collectTermsDedup ops bs all flipMask curKept
    let mut flatChunks : Array (Lean.Expr × Lean.Expr) := #[]
    if terms.length > 48 then
      let mut rem := terms
      while !rem.isEmpty do
        let sl := rem.take 48
        rem := rem.drop 48
        let ds := sl.flatMap fun (c, td) =>
          BlockLayout.emitOneBlockDedup ops bs orig syn refs c td
        flatChunks := flatChunks.push (encTerms sl, Lean.toExpr ds)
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

private def evalCfgChunk {D C : Type} (bs : Array (BlockLayout.RawBlock D C))
    (lmap : List (Sym × Nat)) (start count : Nat)
    (init : Array (List Nat) × Array (List Nat)) : Array (List Nat) × Array (List Nat) :=
  let n := bs.size
  BlockLayout.foldRange start count init fun i (succs, preds) =>
    let b := bs[i]!
    let ss : List Nat :=
      match b.term with
      | .fallthrough true => []
      | .fallthrough false => if i + 1 < n then [i + 1] else []
      | .jmp tgt => match BlockLayout.lookupBid lmap tgt with | some s => [s] | none => []
      | .condFall _ tgt =>
        let s1 := match BlockLayout.lookupBid lmap tgt with | some s => [s] | none => []
        let s2 := if i + 1 < n then [i + 1] else []
        s1 ++ s2.filter (fun x => !s1.contains x)
      | .condJmp _ tgt fall =>
        let s1 := match BlockLayout.lookupBid lmap tgt with | some s => [s] | none => []
        let s2 := match BlockLayout.lookupBid lmap fall with | some s => [s] | none => []
        s1 ++ s2.filter (fun x => !s1.contains x)
    let succs' := succs.set! i ss
    let preds' := ss.foldl (fun ps s => if s < n then ps.set! s (i :: ps[s]!) else ps) preds
    (succs', preds')

private def evalDomsStage (n : Nat) (reach : BlockLayout.BlockMask)
    (preds : Array (List Nat)) : Option EvalDomsStageData := Id.run do
  let base := Array.replicate n reach
  let dom0 := if n > 0 then base.set! 0 (BlockLayout.maskSet 0 0) else base
  let mut cur := dom0
  let mut rounds : Array (Array (Nat × Nat × Lean.Expr × Bool) × Bool) := #[]
  let mut done := false
  for _ in [:n + 2] do
    let mut st : Array BlockLayout.BlockMask × Bool := (cur, false)
    let mut start := 1
    let mut chunks : Array (Nat × Nat × Lean.Expr × Bool) := #[]
    while start < n do
      let cnt := min 32 (n - start)
      st := BlockLayout.foldRange start cnt st fun u (d, changed) =>
        if BlockLayout.inBitMask reach u then
          let rpreds := (preds[u]!).filter (fun p => BlockLayout.inBitMask reach p)
          match rpreds with
          | [] => (d, changed)
          | p0 :: ps =>
            let nd0 := ps.foldl (fun acc p => BlockLayout.maskAnd acc d[p]!) d[p0]!
            let nd := BlockLayout.maskSet nd0 u
            if !BlockLayout.maskEq nd d[u]! then (d.set! u nd, true) else (d, changed)
        else (d, changed)
      chunks := chunks.push (start, cnt, Lean.toExpr st.1, st.2)
      start := start + cnt
    rounds := rounds.push (chunks, st.2)
    cur := st.1
    if !st.2 then
      done := true
      break
  if done && !rounds.isEmpty then some { dom0Lit := Lean.toExpr dom0, rounds } else none

private def evalLoopsStage (n : Nat) (reach : BlockLayout.BlockMask)
    (succs preds : Array (List Nat)) (dom : Array BlockLayout.BlockMask) :
    EvalLoopsStageData := Id.run do
  let mut hSt : Array BlockLayout.BlockMask × BlockLayout.BlockMask :=
    (Array.replicate n (0 : BlockLayout.BlockMask), (0 : BlockLayout.BlockMask))
  let mut hdrChunks : Array (Nat × Nat × Lean.Expr × Lean.Expr) := #[]
  let mut start := 0
  while start < n do
    let cnt := min 32 (n - start)
    hSt := BlockLayout.foldRange start cnt hSt fun u (hm, ih) =>
      if BlockLayout.inBitMask reach u then
        succs[u]!.foldl (fun (hm1, ih1) h =>
          if h < n && BlockLayout.inBitMask dom[u]! h then
            let ih2 := BlockLayout.maskSet ih1 h
            let bm0 := BlockLayout.maskSet hm1[h]! h
            let bm1 :=
              if u != h && !BlockLayout.inBitMask bm0 u then
                let bmStart := BlockLayout.maskSet bm0 u
                BlockLayout.foldWork (n * 2 + 2) [u] bmStart fun x rest bm =>
                  preds[x]!.foldl (fun (wk, b) p =>
                    if p < n && BlockLayout.inBitMask reach p && !BlockLayout.inBitMask b p then
                      (p :: wk, BlockLayout.maskSet b p)
                    else (wk, b)) (rest, bm)
              else bm0
            (hm1.set! h bm1, ih2)
          else (hm1, ih1)) (hm, ih)
      else (hm, ih)
    hdrChunks := hdrChunks.push (start, cnt, Lean.toExpr hSt.1, Lean.toExpr hSt.2)
    start := start + cnt
  let (hdrMask, isHdr) := hSt
  let loops : List (Nat × Nat × BlockLayout.BlockMask) :=
    BlockLayout.foldRange 0 n [] fun h acc =>
      if BlockLayout.inBitMask isHdr h then
        (BlockLayout.maskPopcount n hdrMask[h]!, h, hdrMask[h]!) :: acc
      else acc
  let sortedLoops :=
    BlockLayout.mergeSort (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1 < b.2.1)) loops
  let mut dSt : Array Nat × Array Int := (Array.replicate n 0, Array.replicate n (-1))
  let mut depthLoops : Array (Nat × Nat × Nat × Array (Nat × Nat × Lean.Expr × Lean.Expr)) := #[]
  for (sz, h, bmask) in sortedLoops do
    let mut cStart := 0
    let mut dChunks : Array (Nat × Nat × Lean.Expr × Lean.Expr) := #[]
    while cStart < n do
      let cnt := min 32 (n - cStart)
      dSt := BlockLayout.foldRange cStart cnt dSt fun b (ld1, ih1) =>
        if BlockLayout.inBitMask bmask b then
          let ld2 := ld1.set! b (ld1[b]! + 1)
          let ih2 := if ih1[b]! == -1 then ih1.set! b (Int.ofNat h) else ih1
          (ld2, ih2)
        else (ld1, ih1)
      dChunks := dChunks.push (cStart, cnt, Lean.toExpr dSt.1, Lean.toExpr dSt.2)
      cStart := cStart + cnt
    depthLoops := depthLoops.push (sz, h, bmask, dChunks)
  return { hdrChunks, sortedLit := Lean.toExpr sortedLoops, depthLoops }

private def evalPredsChunk {D C : Type} (bs : Array (BlockLayout.RawBlock D C))
    (succs : Array (List Nat)) (dom : Array BlockLayout.BlockMask)
    (isColdAny : BlockLayout.BlockMask) (chainHead chainNext : Array Nat)
    (st : BlockLayout.BlockMask × BlockLayout.BlockMask × Array BlockLayout.BlockMask ×
      Array BlockLayout.BlockMask)
    (cids : List Nat) :
    BlockLayout.BlockMask × BlockLayout.BlockMask × Array BlockLayout.BlockMask ×
      Array BlockLayout.BlockMask :=
  let n := bs.size
  let isBackEdge (u v : Nat) : Bool := v < n && BlockLayout.inBitMask dom[u]! v
  cids.foldl (fun (cc, cr, cp, cwfp) cid =>
    let mems := BlockLayout.collectChainMembers n chainNext n cid []
    let isC := mems.all fun b => BlockLayout.inBitMask isColdAny b
    let cc' := if isC then BlockLayout.maskSet cc cid else cc
    let cr' :=
      if mems.length == 1 && BlockLayout.blockIsNoFall bs[cid]! then BlockLayout.maskSet cr cid
      else cr
    let (cp', cwfp') := mems.foldl (fun (cp1, cwfp1) b =>
      succs[b]!.foldl (fun (cp2, cwfp2) w =>
        if w < n then
          let cw := chainHead[w]!
          if cw != cid then
            let cp3 := cp2.set! cw (BlockLayout.maskSet cp2[cw]! cid)
            let cwfp3 :=
              if !BlockLayout.inBitMask isColdAny b && !isBackEdge b w then
                cwfp2.set! cw (BlockLayout.maskSet cwfp2[cw]! cid)
              else cwfp2
            (cp3, cwfp3)
          else (cp2, cwfp2)
        else (cp2, cwfp2)) (cp1, cwfp1)) (cp, cwfp)
    (cc', cr', cp', cwfp')) st

private def evalPickChunk {D C : Type} (bs : Array (BlockLayout.RawBlock D C))
    (succs : Array (List Nat)) (hdrMask : Array BlockLayout.BlockMask) (innerHdr : Array Int)
    (chainHead chainTail : Array Nat) (chainHeads : List Nat)
    (chainIsCold chainIsRet : BlockLayout.BlockMask)
    (chainPreds chainWarmFwdPreds : Array BlockLayout.BlockMask)
    (start count : Nat) (init : List Nat × BlockLayout.BlockMask) :
    List Nat × BlockLayout.BlockMask :=
  let n := bs.size
  let lastMustStayLast : Bool :=
    match bs[n - 1]!.term with | .fallthrough false => true | _ => false
  let numChains := chainHeads.length
  let lastCid : Nat := cond lastMustStayLast (chainHead[n - 1]!) n
  let pickMin (xs : List Nat) : Option Nat :=
    xs.foldl (fun acc x => match acc with | none => some x | some m => some (Nat.min m x)) none
  BlockLayout.foldRange start count init fun _ (ord, placed) =>
    let curC := ord.head!; let curTail := chainTail[curC]!; let hu := innerHdr[curTail]!
    let eligible (cw : Nat) : Bool :=
      !BlockLayout.inBitMask placed cw && (cw != lastCid || ord.length + 1 == numChains)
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
          !BlockLayout.inBitMask chainIsCold cw && BlockLayout.inBitMask bm cw &&
            allWarmFwdPredsPlaced cw
        match pickMin sameLTopo with
        | some c => some c
        | none =>
          pickBest (chainHeads.filter fun cw =>
            eligible cw && !BlockLayout.inBitMask chainIsCold cw && BlockLayout.inBitMask bm cw)
      else none
    let nxt2? : Option Nat :=
      match nxt1? with
      | some c => some c
      | none =>
        pickMin (tailSuccCs.filter fun cw =>
          !BlockLayout.inBitMask chainIsCold cw && allWarmFwdPredsPlaced cw)
    let nxt3? : Option Nat :=
      match nxt2? with
      | some c => some c
      | none =>
        ord.findSome? fun prevC =>
          let hp : Int := innerHdr[prevC]!
          if hp ≥ 0 then
            let bm := hdrMask[hp.toNat]!
            let remL := chainHeads.filter fun cw =>
              eligible cw && !BlockLayout.inBitMask chainIsCold cw && BlockLayout.inBitMask bm cw
            if !remL.isEmpty then pickBest remL else none
          else none
    let nxt4? : Option Nat :=
      match nxt3? with
      | some c => some c
      | none =>
        pickBest (chainHeads.filter fun cw => eligible cw && !BlockLayout.inBitMask chainIsCold cw)
    let nxtC? : Option Nat :=
      match nxt4? with
      | some c => some c
      | none =>
        let remC := chainHeads.filter eligible
        let nonRet := remC.filter fun cw => !BlockLayout.inBitMask chainIsRet cw
        if !nonRet.isEmpty then
          let tsNr := tailSuccCs.filter fun cw => nonRet.contains cw
          pickMin (if tsNr.isEmpty then nonRet else tsNr)
        else pickMin remC
    match nxtC? with | some c => (c :: ord, BlockLayout.maskSet placed c) | none => (ord, placed)

/-- Evaluate staged `BlockLayout.layoutDirs` + `planOrder` intermediates when `raw` takes the
nontrivial permutation path (`> 2` blocks). Returns `none` for trivial/fallback inputs. -/
def evalLayoutStage {D C : Type} (ops : BlockLayout.LayoutOps D C)
    [Lean.ToExpr (List D)] [Lean.ToExpr C] (raw : List D) : Option EvalLayoutStageData := do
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
  let mut cfgChunks : Array (Nat × Nat × Lean.Expr) := #[]
  if bs.size > 64 then
    let mut cSt : Array (List Nat) × Array (List Nat) :=
      (Array.replicate bs.size [], Array.replicate bs.size [])
    let mut cStart := 0
    while cStart < bs.size do
      let cnt := min 32 (bs.size - cStart)
      cSt := evalCfgChunk bs lmap cStart cnt cSt
      cfgChunks := cfgChunks.push (cStart, cnt, Lean.toExpr cSt)
      cStart := cStart + cnt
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
  let mut edgesChunks : Array (Nat × Nat × Lean.Expr) := #[]
  if bs.size > 64 then
    let mut eAcc : List BlockLayout.WeightedEdge := []
    let mut eStart := 0
    while eStart < bs.size do
      let cnt := min 32 (bs.size - eStart)
      eAcc := evalEdgesRawChunk ops bs lmap cfg.1 cfg.2 dom loops.1 loops.2.1 loops.2.2
        cold eStart cnt eAcc
      edgesChunks := edgesChunks.push (eStart, cnt, weightedEdgesToExpr eAcc)
      eStart := eStart + cnt
  let merge := planOrderChainMerge bs cfg.2 dom loops.1 loops.2.1 loops.2.2 cold edges
  let initIds := (List.range bs.size).toArray
  let mut mergeChunks : Array (Lean.Expr × Lean.Expr) := #[]
  if edges.length > 48 then
    let mut mSt : Array Nat × Array Nat × Array Nat × BlockLayout.BlockMask :=
      (initIds, initIds, Array.replicate bs.size bs.size, (0 : BlockLayout.BlockMask))
    let mut rem := edges
    while !rem.isEmpty do
      let sl := rem.take 32
      rem := rem.drop 32
      mSt := evalChainMergeChunk bs cfg.2 dom loops.1 loops.2.1 loops.2.2 cold mSt sl
      mergeChunks := mergeChunks.push (weightedEdgesToExpr sl, Lean.toExpr mSt)
  let preds := planOrderChainPreds bs cfg.1 dom cold merge.1 merge.2.2.1 merge.2.2.2
  let mut predsChunks : Array (Lean.Expr × Lean.Expr) := #[]
  if bs.size > 64 && preds.1.length > 32 then
    let mut pSt : BlockLayout.BlockMask × BlockLayout.BlockMask ×
        Array BlockLayout.BlockMask × Array BlockLayout.BlockMask :=
      ((0 : BlockLayout.BlockMask), (0 : BlockLayout.BlockMask),
       Array.replicate bs.size (0 : BlockLayout.BlockMask),
       Array.replicate bs.size (0 : BlockLayout.BlockMask))
    let mut rem := preds.1
    while !rem.isEmpty do
      let sl := rem.take 32
      rem := rem.drop 32
      pSt := evalPredsChunk bs cfg.1 dom cold merge.1 merge.2.2.1 pSt sl
      predsChunks := predsChunks.push (Lean.toExpr sl, Lean.toExpr pSt)
  let order := planOrderPick bs cfg.1 loops.1 loops.2.2 merge.1 merge.2.1 merge.2.2.1
    preds.1 preds.2.1 preds.2.2.1 preds.2.2.2.1 preds.2.2.2.2
  let mut pickChunks : Array (Nat × Nat × Lean.Expr × Lean.Expr) := #[]
  let mut pickOrdLit : Lean.Expr := default
  if bs.size > 64 && preds.1.length > 33 then
    let totalSteps := preds.1.length - 1
    let mut pkSt : List Nat × BlockLayout.BlockMask := ([0], BlockLayout.maskSet 0 0)
    let mut pkStart := 1
    while pkStart < 1 + totalSteps do
      let cnt := min 32 (1 + totalSteps - pkStart)
      pkSt := evalPickChunk bs cfg.1 loops.1 loops.2.2 merge.1 merge.2.1 preds.1
        preds.2.1 preds.2.2.1 preds.2.2.2.1 preds.2.2.2.2 pkStart cnt pkSt
      pickChunks := pickChunks.push (pkStart, cnt, Lean.toExpr pkSt.1, Lean.toExpr pkSt.2)
      pkStart := pkStart + cnt
    pickOrdLit := Lean.toExpr pkSt.1
  let flipMask :=
    BlockLayout.computeFlipMask bs lmap dom loops.1 loops.2.1 loops.2.2 cold order 0
  if !BlockLayout.checkPerm ops bs order then none
  let laidOut := BlockLayout.emitPerm ops bs order flipMask
  let dirTy := (Lean.toTypeExpr (List D)).appArg!
  let cTy := Lean.toTypeExpr C
  let rawBlkTy := mkApp2 (Lean.mkConst ``LeanQbe.T.BlockLayout.RawBlock) dirTy cTy
  let dedup? :=
    if bs.size > 64 then evalDedupStage ops dirTy bs lmap order flipMask else none
  return {
    fnSym, definedLen := defined.length, definedLit := Lean.toExpr defined,
    rawBlocksLen := rawBlocks.length,
    rawBlocksLit := mkExprList .zero rawBlkTy (rawBlocks.map (rawBlockToExpr dirTy cTy)),
    blocksListLit := mkExprList .zero rawBlkTy (blocksList.map (rawBlockToExpr dirTy cTy)),
    lmapLit := Lean.toExpr lmap, cfgChunks, cfgLit := Lean.toExpr cfg,
    reachLit := Lean.toExpr reach, domsStage?, domLit := Lean.toExpr dom,
    loopsStage?, loopsLit := Lean.toExpr loops,
    cold0Lit := Lean.toExpr cold0, coldLit := Lean.toExpr cold,
    edgesChunks, edgesLit := weightedEdgesToExpr edges,
    mergeChunks, mergeInitLit := Lean.toExpr initIds, mergeLit := Lean.toExpr merge,
    predsHeadsLit := Lean.toExpr preds.1, predsChunks, predsLit := Lean.toExpr preds,
    pickChunks, pickOrdLit, orderLit := Lean.toExpr order,
    flipMaskLit := Lean.toExpr flipMask, laidOutLit := Lean.toExpr laidOut, dedup?
  }

/-- Detected `BlockLayout.layoutDirs` pattern inside `Isa.postPair isaE`. -/
structure DetectedLayoutPostPair where
  cTy : Lean.Expr
  opsE : Lean.Expr
  wrapFn? : Option Lean.Expr := none
  deriving Inhabited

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

/-- Detect whether `Isa.postPair isaE` reduces cleanly to `BlockLayout.layoutDirs ops` or
`wrapFn ∘ BlockLayout.layoutDirs ops` without reducing concrete directive payloads. -/
def detectLayoutPostPair (isaE dirTy : Lean.Expr) :
    MetaM (Option DetectedLayoutPostPair) := do
  let listDirTy := mkApp (Lean.mkConst ``List [.zero]) dirTy
  withLocalDeclD `ds listDirTy fun ds => do
    let postApp := mkApp2 (Lean.mkConst ``LeanQbe.T.Isa.postPair) isaE ds
    let w ← withReducible (whnf postApp)
    if let some (cTy, opsE) ← unfoldToLayoutDirs ds 4 w then
      if !cTy.containsFVar ds.fvarId! && !opsE.containsFVar ds.fvarId! then
        let ldApp := mkApp4 (Lean.mkConst ``LeanQbe.T.BlockLayout.layoutDirs) dirTy cTy opsE ds
        let lhs ← mkLambdaFVars #[ds] postApp
        let rhs ← mkLambdaFVars #[ds] ldApp
        if ← isDefEq lhs rhs then
          return some { cTy, opsE, wrapFn? := none }
    if w.isApp then
      let wrapFn := w.appFn!
      if !wrapFn.containsFVar ds.fvarId! then
        if let some (cTy, opsE) ← unfoldToLayoutDirs ds 4 w.appArg! then
          if !cTy.containsFVar ds.fvarId! && !opsE.containsFVar ds.fvarId! then
            let ldApp :=
              mkApp4 (Lean.mkConst ``LeanQbe.T.BlockLayout.layoutDirs) dirTy cTy opsE ds
            let lhs ← mkLambdaFVars #[ds] postApp
            let rhs ← mkLambdaFVars #[ds] (mkApp wrapFn ldApp)
            if ← isDefEq lhs rhs then
              return some { cTy, opsE, wrapFn? := some wrapFn }
    return none

/-- Build the `Option (List I.Directive → Option EvalLayoutStageData)` expression for
staged `BlockLayout` evaluation on targets whose `postPair` routes through `layoutDirs`. -/
def mkLayoutRunnerExpr (b : CertBaseEnv) : MetaM Lean.Expr := do
  let optEvalTy := mkApp (Lean.mkConst ``Option [.zero])
    (Lean.mkConst ``LeanQbe.T.EvalLayoutStageData)
  let runnerTy := Lean.mkForall `_ .default b.listDirTy optEvalTy
  match ← detectLayoutPostPair b.isaE b.dirTy with
  | none => return mkApp (Lean.mkConst ``Option.none [.zero]) runnerTy
  | some d =>
    let some cToExprInst ← synthInstance? (mkApp (Lean.mkConst ``Lean.ToExpr [.zero]) d.cTy)
      | return mkApp (Lean.mkConst ``Option.none [.zero]) runnerTy
    let runner := mkApp5 (Lean.mkConst ``LeanQbe.T.evalLayoutStage)
      b.dirTy d.cTy d.opsE b.toExprDirInst cToExprInst
    return mkApp2 (Lean.mkConst ``Option.some [.zero]) runnerTy runner

private def emitStagedEdges (ns : Name) (b : CertBaseEnv)
    (cTy opsE bsC lmapC succsE predsE domC hmE ldE ihE coldC edgesC : Lean.Expr)
    (st : EvalLayoutStageData) : CoreM Name := do
  let weTy := Lean.mkConst ``LeanQbe.T.BlockLayout.WeightedEdge
  let listWeTy := mkApp (Lean.mkConst ``List [.zero]) weTy
  if st.edgesChunks.isEmpty then
    return ← addLayoutPrivEq (ns ++ `h_edges) listWeTy
      (mkAppN (Lean.mkConst ``LeanQbe.T.planOrderEdges)
        #[b.dirTy, cTy, opsE, bsC, lmapC, succsE, predsE, domC, hmE, ldE, ihE, coldC]) edgesC
  let nilWe := mkApp (Lean.mkConst ``List.nil [.zero]) weTy
  let mut prevE := nilWe
  let mut accPf : Lean.Expr := default
  let mut accCnt : Nat := 0
  for idx in [:st.edgesChunks.size] do
    let (start, cnt, outLit) := st.edgesChunks[idx]!
    let outC := Lean.mkConst
      (← addLayoutPrivDef (ns ++ Name.mkSimple s!"s_er{idx}") listWeTy outLit)
    let lhs := mkAppN (Lean.mkConst `LeanQbe.T.planOrderEdgesRawChunk)
      #[b.dirTy, cTy, opsE, bsC, lmapC, succsE, predsE, domC, hmE, ldE, ihE, coldC,
        mkNatLit start, mkNatLit cnt, prevE]
    let hC ← addLayoutPrivEq (ns ++ Name.mkSimple s!"h_er{idx}") listWeTy lhs outC
    if idx == 0 then
      accPf := Lean.mkConst hC
      accCnt := cnt
    else
      accPf := mkAppN (Lean.mkConst `LeanQbe.T.planOrderEdgesRawChunk_append)
        #[b.dirTy, cTy, opsE, bsC, lmapC, succsE, predsE, domC, hmE, ldE, ihE, coldC,
          mkNatLit 0, mkNatLit accCnt, mkNatLit cnt, nilWe, prevE, outC, accPf, Lean.mkConst hC]
      accCnt := accCnt + cnt
    prevE := outC
  let hSort ← addLayoutPrivEq (ns ++ `h_esort) listWeTy
    (mkApp (Lean.mkConst `LeanQbe.T.planOrderEdgesSort) prevE) edgesC
  let pf := mkAppN (Lean.mkConst `LeanQbe.T.planOrderEdges_staged)
    #[b.dirTy, cTy, opsE, bsC, lmapC, succsE, predsE, domC, hmE, ldE, ihE, coldC,
      prevE, edgesC, accPf, Lean.mkConst hSort]
  let ty := mkApp3 (Lean.mkConst ``Eq [.one]) listWeTy
    (mkAppN (Lean.mkConst ``LeanQbe.T.planOrderEdges)
      #[b.dirTy, cTy, opsE, bsC, lmapC, succsE, predsE, domC, hmE, ldE, ihE, coldC]) edgesC
  addLayoutPrivThm (ns ++ `h_edges) ty pf

private def emitStagedMerge (ns : Name) (b : CertBaseEnv)
    (cTy bsC bsSzE predsE domC hmE ldE ihE coldC edgesC cmTy cmC : Lean.Expr)
    (st : EvalLayoutStageData) : CoreM Name := do
  if st.mergeChunks.isEmpty then
    return ← addLayoutPrivEq (ns ++ `h_merge) cmTy
      (mkAppN (Lean.mkConst ``LeanQbe.T.planOrderChainMerge)
        #[b.dirTy, cTy, bsC, predsE, domC, hmE, ldE, ihE, coldC, edgesC]) cmC
  let natTy := Lean.mkConst ``Nat
  let arrNatTy := mkApp (Lean.mkConst ``Array [.zero]) natTy
  let weTy := Lean.mkConst ``LeanQbe.T.BlockLayout.WeightedEdge
  let listWeTy := mkApp (Lean.mkConst ``List [.zero]) weTy
  let initC := Lean.mkConst (← addLayoutPrivDef (ns ++ `s_minit) arrNatTy st.mergeInitLit)
  let hInit ← addLayoutPrivEq (ns ++ `h_minit) arrNatTy
    (mkApp2 (Lean.mkConst ``List.toArray [.zero]) natTy (mkApp (Lean.mkConst ``List.range) bsSzE))
    initC
  let repN := mkApp3 (Lean.mkConst ``Array.replicate [.zero]) natTy bsSzE bsSzE
  let initSt := mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) arrNatTy
    (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy
      (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy natTy)) initC
    (mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) arrNatTy
      (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy natTy) initC
      (mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) arrNatTy natTy repN (mkNatLit 0)))
  let mut prevSt := initSt
  let mut accEs : Lean.Expr := default
  let mut accPf : Lean.Expr := default
  for idx in [:st.mergeChunks.size] do
    let (slLit, stLit) := st.mergeChunks[idx]!
    let slC := Lean.mkConst (← addLayoutPrivDef (ns ++ Name.mkSimple s!"s_msl{idx}") listWeTy slLit)
    let outC ←
      if idx + 1 == st.mergeChunks.size then pure cmC
      else Lean.mkConst <$> addLayoutPrivDef (ns ++ Name.mkSimple s!"s_mst{idx}") cmTy stLit
    let hC ← addLayoutPrivEq (ns ++ Name.mkSimple s!"h_mc{idx}") cmTy
      (mkAppN (Lean.mkConst `LeanQbe.T.planOrderChainMergeChunk)
        #[b.dirTy, cTy, bsC, predsE, domC, hmE, ldE, ihE, coldC, prevSt, slC]) outC
    if idx == 0 then
      accEs := slC
      accPf := Lean.mkConst hC
    else
      accPf := mkAppN (Lean.mkConst `LeanQbe.T.planOrderChainMergeChunk_append)
        #[b.dirTy, cTy, bsC, predsE, domC, hmE, ldE, ihE, coldC,
          initSt, prevSt, outC, accEs, slC, accPf, Lean.mkConst hC]
      accEs := mkApp3 (Lean.mkConst ``List.append [.zero]) weTy accEs slC
    prevSt := outC
  let hEsEq ← addLayoutPrivEq (ns ++ `h_meseq) listWeTy accEs edgesC
  let runPf := mkAppN (Lean.mkConst ``Eq.mp [.zero])
    #[mkApp3 (Lean.mkConst ``Eq [.one]) cmTy
        (mkAppN (Lean.mkConst `LeanQbe.T.planOrderChainMergeChunk)
          #[b.dirTy, cTy, bsC, predsE, domC, hmE, ldE, ihE, coldC, initSt, accEs]) cmC,
      mkApp3 (Lean.mkConst ``Eq [.one]) cmTy
        (mkAppN (Lean.mkConst `LeanQbe.T.planOrderChainMergeChunk)
          #[b.dirTy, cTy, bsC, predsE, domC, hmE, ldE, ihE, coldC, initSt, edgesC]) cmC,
      mkApp6 (Lean.mkConst ``congrArg [.one, .one]) listWeTy (Lean.mkSort .zero) accEs edgesC
        (Lean.mkLambda `es .default listWeTy <|
          mkApp3 (Lean.mkConst ``Eq [.one]) cmTy
            (mkAppN (Lean.mkConst `LeanQbe.T.planOrderChainMergeChunk)
              #[b.dirTy, cTy, bsC, predsE, domC, hmE, ldE, ihE, coldC, initSt, Lean.mkBVar 0]) cmC)
        (Lean.mkConst hEsEq),
      accPf]
  let pf := mkAppN (Lean.mkConst `LeanQbe.T.planOrderChainMerge_staged)
    #[b.dirTy, cTy, bsC, predsE, domC, hmE, ldE, ihE, coldC, edgesC,
      initC, cmC, Lean.mkConst hInit, runPf]
  let ty := mkApp3 (Lean.mkConst ``Eq [.one]) cmTy
    (mkAppN (Lean.mkConst ``LeanQbe.T.planOrderChainMerge)
      #[b.dirTy, cTy, bsC, predsE, domC, hmE, ldE, ihE, coldC, edgesC]) cmC
  addLayoutPrivThm (ns ++ `h_merge) ty pf

private partial def emitStagedSymsNodupAux (ns : Name) (beqSym : Lean.Expr)
    (xsE : Lean.Expr) (len idx : Nat) : CoreM Lean.Expr := do
  let boolTy := Lean.mkConst ``Bool
  let symTy := Lean.mkConst ``LeanQbe.T.Sym
  if len ≤ 64 then
    let h ← addLayoutPrivEq (ns ++ Name.mkSimple s!"h_nd{idx}") boolTy
      (mkApp (Lean.mkConst ``LeanQbe.T.BlockLayout.symsNodup) xsE) (Lean.mkConst ``Bool.true)
    return Lean.mkConst h
  let kE := mkNatLit 64
  let takeE := mkApp3 (Lean.mkConst ``List.take [.zero]) symTy kE xsE
  let dropE := mkApp3 (Lean.mkConst ``List.drop [.zero]) symTy kE xsE
  let h1 ← addLayoutPrivEq (ns ++ Name.mkSimple s!"h_ndt{idx}") boolTy
    (mkApp (Lean.mkConst ``LeanQbe.T.BlockLayout.symsNodup) takeE) (Lean.mkConst ``Bool.true)
  let predE := Lean.mkLambda `s .default symTy <|
    mkApp (Lean.mkConst ``Bool.not)
      (mkApp4 (Lean.mkConst ``List.contains [.zero]) symTy beqSym dropE (Lean.mkBVar 0))
  let h3 ← addLayoutPrivEq (ns ++ Name.mkSimple s!"h_ndd{idx}") boolTy
    (mkApp3 (Lean.mkConst ``List.all [.zero]) symTy takeE predE) (Lean.mkConst ``Bool.true)
  let h2 ← emitStagedSymsNodupAux ns beqSym dropE (len - 64) (idx + 1)
  return mkAppN (Lean.mkConst `LeanQbe.T.symsNodup_take_drop)
    #[xsE, kE, Lean.mkConst h1, h2, Lean.mkConst h3]

private def emitStagedSymsNodup (ns : Name) (defC : Lean.Expr) (defLen : Nat) : CoreM Name := do
  let boolTy := Lean.mkConst ``Bool
  let ty := mkApp3 (Lean.mkConst ``Eq [.one]) boolTy
    (mkApp (Lean.mkConst ``LeanQbe.T.BlockLayout.symsNodup) defC) (Lean.mkConst ``Bool.true)
  if defLen ≤ 96 then
    return ← addLayoutPrivEq (ns ++ `h_nd) boolTy
      (mkApp (Lean.mkConst ``LeanQbe.T.BlockLayout.symsNodup) defC) (Lean.mkConst ``Bool.true)
  let symTy := Lean.mkConst ``LeanQbe.T.Sym
  let beqSym ← withCurrHeartbeats <| Meta.MetaM.run' <|
    synthInstance (mkApp (Lean.mkConst ``BEq [.zero]) symTy)
  let pf ← emitStagedSymsNodupAux ns beqSym defC defLen 0
  addLayoutPrivThm (ns ++ `h_nd) ty pf

private partial def emitStagedSynFreshAux (ns : Name) (dirTy cTy rawBlkTy defC xsE : Lean.Expr)
    (len idx : Nat) : CoreM Lean.Expr := do
  let boolTy := Lean.mkConst ``Bool
  if len ≤ 64 then
    let h ← addLayoutPrivEq (ns ++ Name.mkSimple s!"h_sf{idx}") boolTy
      (mkApp4 (Lean.mkConst ``LeanQbe.T.BlockLayout.synLabelsFresh) dirTy cTy defC xsE)
      (Lean.mkConst ``Bool.true)
    return Lean.mkConst h
  let kE := mkNatLit 64
  let takeE := mkApp3 (Lean.mkConst ``List.take [.zero]) rawBlkTy kE xsE
  let dropE := mkApp3 (Lean.mkConst ``List.drop [.zero]) rawBlkTy kE xsE
  let h1 ← addLayoutPrivEq (ns ++ Name.mkSimple s!"h_sf{idx}") boolTy
    (mkApp4 (Lean.mkConst ``LeanQbe.T.BlockLayout.synLabelsFresh) dirTy cTy defC takeE)
    (Lean.mkConst ``Bool.true)
  let h2 ← emitStagedSynFreshAux ns dirTy cTy rawBlkTy defC dropE (len - 64) (idx + 1)
  return mkAppN (Lean.mkConst `LeanQbe.T.synLabelsFresh_take_drop)
    #[dirTy, cTy, defC, xsE, kE, Lean.mkConst h1, h2]

private def emitStagedSynFresh (ns : Name) (dirTy cTy rawBlkTy defC blC : Lean.Expr)
    (blLen : Nat) : CoreM Name := do
  let boolTy := Lean.mkConst ``Bool
  if blLen ≤ 64 then
    return ← addLayoutPrivEq (ns ++ `h_sf) boolTy
      (mkApp4 (Lean.mkConst ``LeanQbe.T.BlockLayout.synLabelsFresh) dirTy cTy defC blC)
      (Lean.mkConst ``Bool.true)
  let pf ← emitStagedSynFreshAux ns dirTy cTy rawBlkTy defC blC blLen 0
  let ty := mkApp3 (Lean.mkConst ``Eq [.one]) boolTy
    (mkApp4 (Lean.mkConst ``LeanQbe.T.BlockLayout.synLabelsFresh) dirTy cTy defC blC)
    (Lean.mkConst ``Bool.true)
  addLayoutPrivThm (ns ++ `h_sf) ty pf

private def emitStagedBuildCfg (ns : Name) (b : CertBaseEnv)
    (cTy bsC bsSzE lmapC cfgTy cfgC : Lean.Expr) (st : EvalLayoutStageData) : CoreM Name := do
  if st.cfgChunks.isEmpty then
    return ← addLayoutPrivEq (ns ++ `h_cfg) cfgTy
      (mkApp4 (Lean.mkConst ``LeanQbe.T.BlockLayout.buildCfg) b.dirTy cTy bsC lmapC) cfgC
  let natTy := Lean.mkConst ``Nat
  let listNatTy := mkApp (Lean.mkConst ``List [.zero]) natTy
  let arrListNatTy := mkApp (Lean.mkConst ``Array [.zero]) listNatTy
  let repEmpty := mkApp3 (Lean.mkConst ``Array.replicate [.zero]) listNatTy bsSzE
    (mkApp (Lean.mkConst ``List.nil [.zero]) natTy)
  let initSt := mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) arrListNatTy arrListNatTy
    repEmpty repEmpty
  let mut prevSt := initSt
  let mut accPf : Lean.Expr := default
  let mut accCnt : Nat := 0
  for idx in [:st.cfgChunks.size] do
    let (start, cnt, outLit) := st.cfgChunks[idx]!
    let outC ←
      if idx + 1 == st.cfgChunks.size then pure cfgC
      else Lean.mkConst <$> addLayoutPrivDef (ns ++ Name.mkSimple s!"s_cfgc{idx}") cfgTy outLit
    let hC ← addLayoutPrivEq (ns ++ Name.mkSimple s!"h_cfgc{idx}") cfgTy
      (mkAppN (Lean.mkConst `LeanQbe.T.buildCfgChunk)
        #[b.dirTy, cTy, bsC, lmapC, mkNatLit start, mkNatLit cnt, prevSt]) outC
    if idx == 0 then
      accPf := Lean.mkConst hC
      accCnt := cnt
    else
      accPf := mkAppN (Lean.mkConst `LeanQbe.T.buildCfgChunk_append)
        #[b.dirTy, cTy, bsC, lmapC, mkNatLit 0, mkNatLit accCnt, mkNatLit cnt,
          initSt, prevSt, outC, accPf, Lean.mkConst hC]
      accCnt := accCnt + cnt
    prevSt := outC
  let pf := mkAppN (Lean.mkConst `LeanQbe.T.buildCfg_staged)
    #[b.dirTy, cTy, bsC, lmapC, cfgC, accPf]
  let ty := mkApp3 (Lean.mkConst ``Eq [.one]) cfgTy
    (mkApp4 (Lean.mkConst ``LeanQbe.T.BlockLayout.buildCfg) b.dirTy cTy bsC lmapC) cfgC
  addLayoutPrivThm (ns ++ `h_cfg) ty pf

private def emitStagedComputeDoms (ns : Name) (bsSzE reachC predsE domC : Lean.Expr)
    (st : EvalLayoutStageData) : CoreM Name := do
  let natTy := Lean.mkConst ``Nat
  let boolTy := Lean.mkConst ``Bool
  let arrNatTy := mkApp (Lean.mkConst ``Array [.zero]) natTy
  let fallback := fun () => addLayoutPrivEq (ns ++ `h_dom) arrNatTy
    (mkApp3 (Lean.mkConst ``LeanQbe.T.BlockLayout.computeDoms) bsSzE reachC predsE) domC
  let some ds := st.domsStage? | return ← fallback ()
  if ds.rounds.isEmpty || ds.rounds.size > st.rawBlocksLen + 2 then return ← fallback ()
  if ds.rounds[ds.rounds.size - 1]!.2 then return ← fallback ()
  let pairTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy boolTy
  let dom0C := Lean.mkConst (← addLayoutPrivDef (ns ++ `s_dom0) arrNatTy ds.dom0Lit)
  let baseE := mkApp3 (Lean.mkConst ``Array.replicate [.zero]) natTy bsSzE reachC
  let gt0E := mkApp4 (Lean.mkConst ``GT.gt [.zero]) natTy (Lean.mkConst ``instLTNat)
    bsSzE (mkNatLit 0)
  let decGt0 := mkApp2 (Lean.mkConst ``Nat.decLt) (mkNatLit 0) bsSzE
  let mask0E := mkApp2 (Lean.mkConst ``LeanQbe.T.BlockLayout.maskSet) (mkNatLit 0) (mkNatLit 0)
  let set0E := mkAppN (Lean.mkConst ``Array.set! [.zero])
    #[natTy, baseE, mkNatLit 0, mask0E]
  let dom0Lhs := mkApp5 (Lean.mkConst ``ite [.one]) arrNatTy gt0E decGt0 set0E baseE
  let hDom0 ← addLayoutPrivEq (ns ++ `h_dom0) arrNatTy dom0Lhs dom0C
  let mut curDomC := dom0C
  let mut rds : Array (Lean.Expr × Lean.Expr × Bool × Name) := #[]
  for rIdx in [:ds.rounds.size] do
    let (chunks, rChanged) := ds.rounds[rIdx]!
    let initPair := mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) arrNatTy boolTy
      curDomC (Lean.mkConst ``Bool.false)
    let mut prevOut := initPair
    let mut accPf : Lean.Expr := default
    let mut accCnt : Nat := 0
    for cIdx in [:chunks.size] do
      let (start, cnt, dLit, chB) := chunks[cIdx]!
      let dC ←
        if rIdx + 1 == ds.rounds.size && cIdx + 1 == chunks.size then pure domC
        else Lean.mkConst <$>
          addLayoutPrivDef (ns ++ Name.mkSimple s!"s_dr{rIdx}_{cIdx}") arrNatTy dLit
      let outE := mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) arrNatTy boolTy
        dC (Lean.mkConst (if chB then ``Bool.true else ``Bool.false))
      let hC ← addLayoutPrivEq (ns ++ Name.mkSimple s!"h_dr{rIdx}_{cIdx}") pairTy
        (mkAppN (Lean.mkConst `LeanQbe.T.computeDomsRoundChunk)
          #[reachC, predsE, mkNatLit start, mkNatLit cnt, prevOut]) outE
      if cIdx == 0 then
        accPf := Lean.mkConst hC
        accCnt := cnt
      else
        accPf := mkAppN (Lean.mkConst `LeanQbe.T.computeDomsRoundChunk_append)
          #[reachC, predsE, mkNatLit 1, mkNatLit accCnt, mkNatLit cnt,
            initPair, prevOut, outE, accPf, Lean.mkConst hC]
        accCnt := accCnt + cnt
      prevOut := outE
    let nextDomC := prevOut.getArg! 2
    let rdTy := mkApp3 (Lean.mkConst ``Eq [.one]) pairTy
      (mkAppN (Lean.mkConst `LeanQbe.T.computeDomsRoundChunk)
        #[reachC, predsE, mkNatLit 1, mkNatLit (st.rawBlocksLen - 1), initPair])
      (mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) arrNatTy boolTy
        nextDomC (Lean.mkConst (if rChanged then ``Bool.true else ``Bool.false)))
    let hRd ← addLayoutPrivThm (ns ++ Name.mkSimple s!"h_dr{rIdx}") rdTy accPf
    rds := rds.push (curDomC, nextDomC, rChanged, hRd)
    curDomC := nextDomC
  let mut iterPf : Lean.Expr := default
  for revI in [:rds.size] do
    let rIdx := rds.size - 1 - revI
    let fuel := (st.rawBlocksLen + 2) - 1 - rIdx
    let (d0C, d1C, chB, hRd) := rds[rIdx]!
    if !chB then
      iterPf := mkAppN (Lean.mkConst `LeanQbe.T.fixIter_doms_step_false)
        #[bsSzE, reachC, predsE, mkNatLit fuel, d0C, d1C, Lean.mkConst hRd]
    else
      iterPf := mkAppN (Lean.mkConst `LeanQbe.T.fixIter_doms_step_true)
        #[bsSzE, reachC, predsE, mkNatLit fuel, d0C, d1C, domC, Lean.mkConst hRd, iterPf]
  let pf := mkAppN (Lean.mkConst `LeanQbe.T.computeDoms_staged)
    #[bsSzE, reachC, predsE, dom0C, domC, Lean.mkConst hDom0, iterPf]
  let ty := mkApp3 (Lean.mkConst ``Eq [.one]) arrNatTy
    (mkApp3 (Lean.mkConst ``LeanQbe.T.BlockLayout.computeDoms) bsSzE reachC predsE) domC
  addLayoutPrivThm (ns ++ `h_dom) ty pf

private def emitStagedComputeLoops (ns : Name) (bsSzE reachC succsE predsE domC loopsTy loopsC :
    Lean.Expr) (st : EvalLayoutStageData) : CoreM Name := do
  let fallback := fun () => addLayoutPrivEq (ns ++ `h_loops) loopsTy
    (mkApp5 (Lean.mkConst ``LeanQbe.T.BlockLayout.computeLoops)
      bsSzE reachC succsE predsE domC) loopsC
  let some ls := st.loopsStage? | return ← fallback ()
  if ls.hdrChunks.isEmpty then return ← fallback ()
  let natTy := Lean.mkConst ``Nat
  let intTy := Lean.mkConst ``Int
  let arrNatTy := mkApp (Lean.mkConst ``Array [.zero]) natTy
  let arrIntTy := mkApp (Lean.mkConst ``Array [.zero]) intTy
  let hdrPairTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy natTy
  let loopItemTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) natTy
    (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) natTy natTy)
  let listLoopTy := mkApp (Lean.mkConst ``List [.zero]) loopItemTy
  let depthPairTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy arrIntTy
  let rep0 := mkApp3 (Lean.mkConst ``Array.replicate [.zero]) natTy bsSzE (mkNatLit 0)
  let initHdr := mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) arrNatTy natTy rep0 (mkNatLit 0)
  let mut prevHdr := initHdr
  let mut hdrPf : Lean.Expr := default
  let mut hdrCnt : Nat := 0
  let mut finalHmC : Lean.Expr := default
  let mut finalIhC : Lean.Expr := default
  for idx in [:ls.hdrChunks.size] do
    let (start, cnt, hmLit, ihLit) := ls.hdrChunks[idx]!
    let hmC := Lean.mkConst (← addLayoutPrivDef (ns ++ Name.mkSimple s!"s_lhm{idx}") arrNatTy hmLit)
    let ihC := Lean.mkConst (← addLayoutPrivDef (ns ++ Name.mkSimple s!"s_lih{idx}") natTy ihLit)
    let outE := mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) arrNatTy natTy hmC ihC
    let hC ← addLayoutPrivEq (ns ++ Name.mkSimple s!"h_lh{idx}") hdrPairTy
      (mkAppN (Lean.mkConst `LeanQbe.T.computeLoopsHdrChunk)
        #[bsSzE, reachC, succsE, predsE, domC, mkNatLit start, mkNatLit cnt, prevHdr]) outE
    if idx == 0 then
      hdrPf := Lean.mkConst hC
      hdrCnt := cnt
    else
      hdrPf := mkAppN (Lean.mkConst `LeanQbe.T.computeLoopsHdrChunk_append)
        #[bsSzE, reachC, succsE, predsE, domC, mkNatLit 0, mkNatLit hdrCnt, mkNatLit cnt,
          initHdr, prevHdr, outE, hdrPf, Lean.mkConst hC]
      hdrCnt := hdrCnt + cnt
    prevHdr := outE
    finalHmC := hmC
    finalIhC := ihC
  let hHdrTy := mkApp3 (Lean.mkConst ``Eq [.one]) hdrPairTy
    (mkAppN (Lean.mkConst `LeanQbe.T.computeLoopsHdrChunk)
      #[bsSzE, reachC, succsE, predsE, domC, mkNatLit 0, bsSzE, initHdr]) prevHdr
  let hHdr ← addLayoutPrivThm (ns ++ `h_lhdr) hHdrTy hdrPf
  let slC := Lean.mkConst (← addLayoutPrivDef (ns ++ `s_lsl) listLoopTy ls.sortedLit)
  let hSort ← addLayoutPrivEq (ns ++ `h_lsl) listLoopTy
    (mkApp3 (Lean.mkConst `LeanQbe.T.computeLoopsSorted) bsSzE finalHmC finalIhC) slC
  let neg1E := Lean.toExpr (-1 : Int)
  let repNeg1 := mkApp3 (Lean.mkConst ``Array.replicate [.zero]) intTy bsSzE neg1E
  let initDepth := mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) arrNatTy arrIntTy rep0 repNeg1
  let mut curDepth := initDepth
  let mut loopPfs : Array (Nat × Nat × Nat × Lean.Expr × Lean.Expr × Name) := #[]
  let mut finalLdC : Lean.Expr := rep0
  let mut finalInC : Lean.Expr := repNeg1
  for lIdx in [:ls.depthLoops.size] do
    let (sz, h, bmask, dChunks) := ls.depthLoops[lIdx]!
    let bmE := Lean.toExpr bmask
    let mut prevD := curDepth
    let mut dPf : Lean.Expr := default
    let mut dCnt : Nat := 0
    for cIdx in [:dChunks.size] do
      let (start, cnt, ldLit, inLit) := dChunks[cIdx]!
      let ldC := Lean.mkConst
        (← addLayoutPrivDef (ns ++ Name.mkSimple s!"s_ld{lIdx}_{cIdx}") arrNatTy ldLit)
      let inC := Lean.mkConst
        (← addLayoutPrivDef (ns ++ Name.mkSimple s!"s_li{lIdx}_{cIdx}") arrIntTy inLit)
      let outD := mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) arrNatTy arrIntTy ldC inC
      let hC ← addLayoutPrivEq (ns ++ Name.mkSimple s!"h_ld{lIdx}_{cIdx}") depthPairTy
        (mkAppN (Lean.mkConst `LeanQbe.T.computeLoopsDepthChunk)
          #[mkNatLit h, bmE, mkNatLit start, mkNatLit cnt, prevD]) outD
      if cIdx == 0 then
        dPf := Lean.mkConst hC
        dCnt := cnt
      else
        dPf := mkAppN (Lean.mkConst `LeanQbe.T.computeLoopsDepthChunk_append)
          #[mkNatLit h, bmE, mkNatLit 0, mkNatLit dCnt, mkNatLit cnt,
            curDepth, prevD, outD, dPf, Lean.mkConst hC]
        dCnt := dCnt + cnt
      prevD := outD
      finalLdC := ldC
      finalInC := inC
    let loopTy := mkApp3 (Lean.mkConst ``Eq [.one]) depthPairTy
      (mkAppN (Lean.mkConst `LeanQbe.T.computeLoopsDepthChunk)
        #[mkNatLit h, bmE, mkNatLit 0, bsSzE, curDepth]) prevD
    let hLoop ← addLayoutPrivThm (ns ++ Name.mkSimple s!"h_ld{lIdx}") loopTy dPf
    loopPfs := loopPfs.push (sz, h, bmask, curDepth, prevD, hLoop)
    curDepth := prevD
  let finalDepthPair :=
    mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) arrNatTy arrIntTy finalLdC finalInC
  let mut restListE := mkApp (Lean.mkConst ``List.nil [.zero]) loopItemTy
  let mut foldPf : Lean.Expr := mkApp2 (Lean.mkConst ``Eq.refl [.one]) depthPairTy finalDepthPair
  for revI in [:loopPfs.size] do
    let lIdx := loopPfs.size - 1 - revI
    let (sz, h, bmask, inD, midD, hLoop) := loopPfs[lIdx]!
    let bmE := Lean.toExpr bmask
    foldPf := mkAppN (Lean.mkConst `LeanQbe.T.computeLoopsDepthFold_cons)
      #[bsSzE, mkNatLit sz, mkNatLit h, bmE, restListE, inD, midD, finalDepthPair,
        Lean.mkConst hLoop, foldPf]
    let itemE := mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) natTy
      (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) natTy natTy) (mkNatLit sz)
      (mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) natTy natTy (mkNatLit h) bmE)
    restListE := mkApp3 (Lean.mkConst ``List.cons [.zero]) loopItemTy itemE restListE
  let depthTy := mkApp3 (Lean.mkConst ``Eq [.one]) depthPairTy
    (mkApp3 (Lean.mkConst `LeanQbe.T.computeLoopsDepthFold) bsSzE initDepth slC) finalDepthPair
  let hDepth ← addLayoutPrivThm (ns ++ `h_ldepth) depthTy foldPf
  let stagedOut := mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) arrNatTy depthPairTy
    finalHmC finalDepthPair
  let hOutEq ← addLayoutPrivEq (ns ++ `h_lout) loopsTy stagedOut loopsC
  let stagedPf := mkAppN (Lean.mkConst `LeanQbe.T.computeLoops_staged)
    #[bsSzE, reachC, succsE, predsE, domC, finalHmC, finalIhC, slC, finalLdC, finalInC,
      Lean.mkConst hHdr, Lean.mkConst hSort, Lean.mkConst hDepth]
  let fullPf := mkApp6 (Lean.mkConst ``Eq.trans [.one]) loopsTy
    (mkApp5 (Lean.mkConst ``LeanQbe.T.BlockLayout.computeLoops)
      bsSzE reachC succsE predsE domC) stagedOut loopsC stagedPf (Lean.mkConst hOutEq)
  let fullTy := mkApp3 (Lean.mkConst ``Eq [.one]) loopsTy
    (mkApp5 (Lean.mkConst ``LeanQbe.T.BlockLayout.computeLoops)
      bsSzE reachC succsE predsE domC) loopsC
  addLayoutPrivThm (ns ++ `h_loops) fullTy fullPf

private def emitStagedPreds (ns : Name) (b : CertBaseEnv)
    (cTy bsC bsSzE succsE domC coldC chE cnE mhE cpTy cpC : Lean.Expr)
    (st : EvalLayoutStageData) : CoreM Name := do
  if st.predsChunks.size ≤ 1 then
    return ← addLayoutPrivEq (ns ++ `h_preds) cpTy
      (mkAppN (Lean.mkConst ``LeanQbe.T.planOrderChainPreds)
        #[b.dirTy, cTy, bsC, succsE, domC, coldC, chE, cnE, mhE]) cpC
  let natTy := Lean.mkConst ``Nat
  let listNatTy := mkApp (Lean.mkConst ``List [.zero]) natTy
  let arrNatTy := mkApp (Lean.mkConst ``Array [.zero]) natTy
  let stTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) natTy
    (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) natTy
      (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy arrNatTy))
  let headsC := Lean.mkConst (← addLayoutPrivDef (ns ++ `s_pheads) listNatTy st.predsHeadsLit)
  let hHeads ← addLayoutPrivEq (ns ++ `h_pheads) listNatTy
    (mkApp2 (Lean.mkConst `LeanQbe.T.planOrderChainPredsHeads) bsSzE mhE) headsC
  let rep0 := mkApp3 (Lean.mkConst ``Array.replicate [.zero]) natTy bsSzE (mkNatLit 0)
  let initSt := mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) natTy
    (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) natTy
      (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy arrNatTy)) (mkNatLit 0)
    (mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) natTy
      (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy arrNatTy) (mkNatLit 0)
      (mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) arrNatTy arrNatTy rep0 rep0))
  let mut prevSt := initSt
  let mut accCs : Lean.Expr := default
  let mut accPf : Lean.Expr := default
  let mut finSt : Lean.Expr := default
  for idx in [:st.predsChunks.size] do
    let (slLit, stLit) := st.predsChunks[idx]!
    let slC := Lean.mkConst
      (← addLayoutPrivDef (ns ++ Name.mkSimple s!"s_psl{idx}") listNatTy slLit)
    let outC := Lean.mkConst (← addLayoutPrivDef (ns ++ Name.mkSimple s!"s_pst{idx}") stTy stLit)
    let hC ← addLayoutPrivEq (ns ++ Name.mkSimple s!"h_pc{idx}") stTy
      (mkAppN (Lean.mkConst `LeanQbe.T.planOrderChainPredsChunk)
        #[b.dirTy, cTy, bsC, succsE, domC, coldC, chE, cnE, prevSt, slC]) outC
    if idx == 0 then
      accCs := slC
      accPf := Lean.mkConst hC
    else
      accPf := mkAppN (Lean.mkConst `LeanQbe.T.planOrderChainPredsChunk_append)
        #[b.dirTy, cTy, bsC, succsE, domC, coldC, chE, cnE,
          initSt, prevSt, outC, accCs, slC, accPf, Lean.mkConst hC]
      accCs := mkApp3 (Lean.mkConst ``List.append [.zero]) natTy accCs slC
    prevSt := outC
    finSt := outC
  let hCsEq ← addLayoutPrivEq (ns ++ `h_pceq) listNatTy accCs headsC
  let runPf := mkAppN (Lean.mkConst ``Eq.mp [.zero])
    #[mkApp3 (Lean.mkConst ``Eq [.one]) stTy
        (mkAppN (Lean.mkConst `LeanQbe.T.planOrderChainPredsChunk)
          #[b.dirTy, cTy, bsC, succsE, domC, coldC, chE, cnE, initSt, accCs]) finSt,
      mkApp3 (Lean.mkConst ``Eq [.one]) stTy
        (mkAppN (Lean.mkConst `LeanQbe.T.planOrderChainPredsChunk)
          #[b.dirTy, cTy, bsC, succsE, domC, coldC, chE, cnE, initSt, headsC]) finSt,
      mkApp6 (Lean.mkConst ``congrArg [.one, .one]) listNatTy (Lean.mkSort .zero) accCs headsC
        (Lean.mkLambda `cs .default listNatTy <|
          mkApp3 (Lean.mkConst ``Eq [.one]) stTy
            (mkAppN (Lean.mkConst `LeanQbe.T.planOrderChainPredsChunk)
              #[b.dirTy, cTy, bsC, succsE, domC, coldC, chE, cnE, initSt, Lean.mkBVar 0]) finSt)
        (Lean.mkConst hCsEq),
      accPf]
  let finCc := mkApp3 (Lean.mkConst ``Prod.fst [.zero, .zero]) natTy
    (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) natTy
      (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy arrNatTy)) finSt
  let finR1 := mkApp3 (Lean.mkConst ``Prod.snd [.zero, .zero]) natTy
    (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) natTy
      (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy arrNatTy)) finSt
  let finCr := mkApp3 (Lean.mkConst ``Prod.fst [.zero, .zero]) natTy
    (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy arrNatTy) finR1
  let finR2 := mkApp3 (Lean.mkConst ``Prod.snd [.zero, .zero]) natTy
    (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy arrNatTy) finR1
  let finCp := mkApp3 (Lean.mkConst ``Prod.fst [.zero, .zero]) arrNatTy arrNatTy finR2
  let finCwfp := mkApp3 (Lean.mkConst ``Prod.snd [.zero, .zero]) arrNatTy arrNatTy finR2
  let stagedOut := mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) listNatTy stTy headsC
    (mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) natTy
      (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) natTy
        (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy arrNatTy)) finCc
      (mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) natTy
        (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy arrNatTy) finCr
        (mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) arrNatTy arrNatTy finCp finCwfp)))
  let hOutEq ← addLayoutPrivEq (ns ++ `h_pout) cpTy stagedOut cpC
  let stagedPf := mkAppN (Lean.mkConst `LeanQbe.T.planOrderChainPreds_staged)
    #[b.dirTy, cTy, bsC, succsE, domC, coldC, chE, cnE, mhE,
      headsC, finCc, finCr, finCp, finCwfp, Lean.mkConst hHeads, runPf]
  let fullPf := mkApp6 (Lean.mkConst ``Eq.trans [.one]) cpTy
    (mkAppN (Lean.mkConst ``LeanQbe.T.planOrderChainPreds)
      #[b.dirTy, cTy, bsC, succsE, domC, coldC, chE, cnE, mhE])
    stagedOut cpC stagedPf (Lean.mkConst hOutEq)
  let ty := mkApp3 (Lean.mkConst ``Eq [.one]) cpTy
    (mkAppN (Lean.mkConst ``LeanQbe.T.planOrderChainPreds)
      #[b.dirTy, cTy, bsC, succsE, domC, coldC, chE, cnE, mhE]) cpC
  addLayoutPrivThm (ns ++ `h_preds) ty fullPf

private def emitStagedPick (ns : Name) (b : CertBaseEnv)
    (cTy bsC bsSzE succsE hmE ihE chE ctE cnE chsE cicE cirE cprE cwfpE ordC : Lean.Expr)
    (st : EvalLayoutStageData) : CoreM Name := do
  let natTy := Lean.mkConst ``Nat
  let listNatTy := mkApp (Lean.mkConst ``List [.zero]) natTy
  if st.pickChunks.isEmpty then
    return ← addLayoutPrivEq (ns ++ `h_pick) listNatTy
      (mkAppN (Lean.mkConst ``LeanQbe.T.planOrderPick)
        #[b.dirTy, cTy, bsC, succsE, hmE, ihE, chE, ctE, cnE, chsE, cicE, cirE, cprE, cwfpE])
      ordC
  let pairTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) listNatTy natTy
  let nilNat := mkApp (Lean.mkConst ``List.nil [.zero]) natTy
  let initOrd := mkApp3 (Lean.mkConst ``List.cons [.zero]) natTy (mkNatLit 0) nilNat
  let initPlaced := mkApp2 (Lean.mkConst ``LeanQbe.T.BlockLayout.maskSet) (mkNatLit 0) (mkNatLit 0)
  let initSt := mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) listNatTy natTy initOrd initPlaced
  let mut prevSt := initSt
  let mut accPf : Lean.Expr := default
  let mut accCnt : Nat := 0
  let mut finOrdC : Lean.Expr := default
  let mut finPlC : Lean.Expr := default
  for idx in [:st.pickChunks.size] do
    let (start, cnt, oLit, pLit) := st.pickChunks[idx]!
    let oC := Lean.mkConst (← addLayoutPrivDef (ns ++ Name.mkSimple s!"s_pko{idx}") listNatTy oLit)
    let pC := Lean.mkConst (← addLayoutPrivDef (ns ++ Name.mkSimple s!"s_pkp{idx}") natTy pLit)
    let outE := mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) listNatTy natTy oC pC
    let hC ← addLayoutPrivEq (ns ++ Name.mkSimple s!"h_pkc{idx}") pairTy
      (mkAppN (Lean.mkConst `LeanQbe.T.planOrderPickChunk)
        #[b.dirTy, cTy, bsC, succsE, hmE, ihE, chE, ctE, chsE, cicE, cirE, cprE, cwfpE,
          mkNatLit start, mkNatLit cnt, prevSt]) outE
    if idx == 0 then
      accPf := Lean.mkConst hC
      accCnt := cnt
    else
      accPf := mkAppN (Lean.mkConst `LeanQbe.T.planOrderPickChunk_append)
        #[b.dirTy, cTy, bsC, succsE, hmE, ihE, chE, ctE, chsE, cicE, cirE, cprE, cwfpE,
          mkNatLit 1, mkNatLit accCnt, mkNatLit cnt, initSt, prevSt, outE, accPf, Lean.mkConst hC]
      accCnt := accCnt + cnt
    prevSt := outE
    finOrdC := oC
    finPlC := pC
  let hFlat ← addLayoutPrivEq (ns ++ `h_pkflat) listNatTy
    (mkApp3 (Lean.mkConst `LeanQbe.T.planOrderPickFlat) bsSzE cnE finOrdC) ordC
  let pf := mkAppN (Lean.mkConst `LeanQbe.T.planOrderPick_staged)
    #[b.dirTy, cTy, bsC, succsE, hmE, ihE, chE, ctE, cnE, chsE, cicE, cirE, cprE, cwfpE,
      finOrdC, finPlC, ordC, accPf, Lean.mkConst hFlat]
  let ty := mkApp3 (Lean.mkConst ``Eq [.one]) listNatTy
    (mkAppN (Lean.mkConst ``LeanQbe.T.planOrderPick)
      #[b.dirTy, cTy, bsC, succsE, hmE, ihE, chE, ctE, cnE, chsE, cicE, cirE, cprE, cwfpE]) ordC
  addLayoutPrivThm (ns ++ `h_pick) ty pf

private def emitStagedPlanOrder (ns : Name) (b : CertBaseEnv) (cTy opsE bsC : Lean.Expr)
    (st : EvalLayoutStageData) :
    CoreM (Name × Lean.Expr × Name × Lean.Expr × Lean.Expr × Name) := do
  let boolTy := Lean.mkConst ``Bool
  let natTy := Lean.mkConst ``Nat
  let intTy := Lean.mkConst ``Int
  let symTy := Lean.mkConst ``LeanQbe.T.Sym
  let listNatTy := mkApp (Lean.mkConst ``List [.zero]) natTy
  let arrNatTy := mkApp (Lean.mkConst ``Array [.zero]) natTy
  let arrIntTy := mkApp (Lean.mkConst ``Array [.zero]) intTy
  let arrListNatTy := mkApp (Lean.mkConst ``Array [.zero]) listNatTy
  let lmapTy := mkApp (Lean.mkConst ``List [.zero])
    (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) symTy natTy)
  let cfgTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrListNatTy arrListNatTy
  let loopsTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy
    (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy arrIntTy)
  let listWeTy := mkApp (Lean.mkConst ``List [.zero])
    (Lean.mkConst ``LeanQbe.T.BlockLayout.WeightedEdge)
  let cmTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy
    (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy
      (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy natTy))
  let cpTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) listNatTy
    (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) natTy
      (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) natTy
        (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy arrNatTy)))
  let bsSzE := mkApp2 (Lean.mkConst ``Array.size [.zero])
    (mkApp2 (Lean.mkConst ``LeanQbe.T.BlockLayout.RawBlock) b.dirTy cTy) bsC
  let le2E := mkApp4 (Lean.mkConst ``LE.le [.zero]) natTy (Lean.mkConst ``instLENat)
    bsSzE (mkNatLit 2)
  let hN ← addLayoutPrivEq (ns ++ `h_n) boolTy
    (mkApp2 (Lean.mkConst ``decide) le2E (mkApp2 (Lean.mkConst ``Nat.decLe) bsSzE (mkNatLit 2)))
    (Lean.mkConst ``Bool.false)
  let lmapC := Lean.mkConst (← addLayoutPrivDef (ns ++ `s_lmap) lmapTy st.lmapLit)
  let hLmap ← addLayoutPrivEq (ns ++ `h_lmap) lmapTy
    (mkApp3 (Lean.mkConst ``LeanQbe.T.BlockLayout.buildLabelMap) b.dirTy cTy bsC) lmapC
  let cfgC := Lean.mkConst (← addLayoutPrivDef (ns ++ `s_cfg) cfgTy st.cfgLit)
  let hCfg ← emitStagedBuildCfg ns b cTy bsC bsSzE lmapC cfgTy cfgC st
  let succsE := mkApp3 (Lean.mkConst ``Prod.fst [.zero, .zero]) arrListNatTy arrListNatTy cfgC
  let predsE := mkApp3 (Lean.mkConst ``Prod.snd [.zero, .zero]) arrListNatTy arrListNatTy cfgC
  let reachC := Lean.mkConst (← addLayoutPrivDef (ns ++ `s_reach) natTy st.reachLit)
  let hReach ← addLayoutPrivEq (ns ++ `h_reach) natTy
    (mkApp2 (Lean.mkConst ``LeanQbe.T.BlockLayout.computeReachMask) bsSzE succsE) reachC
  let domC := Lean.mkConst (← addLayoutPrivDef (ns ++ `s_dom) arrNatTy st.domLit)
  let hDom ← emitStagedComputeDoms ns bsSzE reachC predsE domC st
  let loopsC := Lean.mkConst (← addLayoutPrivDef (ns ++ `s_loops) loopsTy st.loopsLit)
  let hLoops ← emitStagedComputeLoops ns bsSzE reachC succsE predsE domC loopsTy loopsC st
  let hmE := mkApp3 (Lean.mkConst ``Prod.fst [.zero, .zero])
    arrNatTy (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy arrIntTy) loopsC
  let ldIhE := mkApp3 (Lean.mkConst ``Prod.snd [.zero, .zero])
    arrNatTy (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy arrIntTy) loopsC
  let ldE := mkApp3 (Lean.mkConst ``Prod.fst [.zero, .zero]) arrNatTy arrIntTy ldIhE
  let ihE := mkApp3 (Lean.mkConst ``Prod.snd [.zero, .zero]) arrNatTy arrIntTy ldIhE
  let cold0C := Lean.mkConst (← addLayoutPrivDef (ns ++ `s_cold0) natTy st.cold0Lit)
  let hCold0 ← addLayoutPrivEq (ns ++ `h_cold0) natTy
    (mkAppN (Lean.mkConst `LeanQbe.T.planOrderCold0) #[b.dirTy, cTy, opsE, bsC]) cold0C
  let coldC := Lean.mkConst (← addLayoutPrivDef (ns ++ `s_cold) natTy st.coldLit)
  let hCold1 ← addLayoutPrivEq (ns ++ `h_cold1) natTy
    (mkApp4 (Lean.mkConst `LeanQbe.T.planOrderColdFix) bsSzE succsE ldE cold0C) coldC
  let hColdPf := mkAppN (Lean.mkConst `LeanQbe.T.planOrderCold_staged)
    #[b.dirTy, cTy, opsE, bsC, succsE, ldE, cold0C, coldC,
      Lean.mkConst hCold0, Lean.mkConst hCold1]
  let hColdTy := mkApp3 (Lean.mkConst ``Eq [.one]) natTy
    (mkAppN (Lean.mkConst ``LeanQbe.T.planOrderCold) #[b.dirTy, cTy, opsE, bsC, succsE, ldE]) coldC
  let hCold ← addLayoutPrivThm (ns ++ `h_cold) hColdTy hColdPf
  let edgesC := Lean.mkConst (← addLayoutPrivDef (ns ++ `s_edges) listWeTy st.edgesLit)
  let hEdges ← emitStagedEdges ns b cTy opsE bsC lmapC succsE predsE domC hmE ldE ihE coldC
    edgesC st
  let cmC := Lean.mkConst (← addLayoutPrivDef (ns ++ `s_cm) cmTy st.mergeLit)
  let hMerge ← emitStagedMerge ns b cTy bsC bsSzE predsE domC hmE ldE ihE coldC edgesC cmTy cmC st
  let chE := mkApp3 (Lean.mkConst ``Prod.fst [.zero, .zero]) arrNatTy
    (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy
      (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy natTy)) cmC
  let ctCnMhE := mkApp3 (Lean.mkConst ``Prod.snd [.zero, .zero]) arrNatTy
    (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy
      (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy natTy)) cmC
  let ctE := mkApp3 (Lean.mkConst ``Prod.fst [.zero, .zero]) arrNatTy
    (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy natTy) ctCnMhE
  let cnMhE := mkApp3 (Lean.mkConst ``Prod.snd [.zero, .zero]) arrNatTy
    (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy natTy) ctCnMhE
  let cnE := mkApp3 (Lean.mkConst ``Prod.fst [.zero, .zero]) arrNatTy natTy cnMhE
  let mhE := mkApp3 (Lean.mkConst ``Prod.snd [.zero, .zero]) arrNatTy natTy cnMhE
  let cpC := Lean.mkConst (← addLayoutPrivDef (ns ++ `s_cp) cpTy st.predsLit)
  let hPreds ← emitStagedPreds ns b cTy bsC bsSzE succsE domC coldC chE cnE mhE cpTy cpC st
  let chsE := mkApp3 (Lean.mkConst ``Prod.fst [.zero, .zero]) listNatTy
    (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) natTy
      (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) natTy
        (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy arrNatTy))) cpC
  let restCp1 := mkApp3 (Lean.mkConst ``Prod.snd [.zero, .zero]) listNatTy
    (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) natTy
      (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) natTy
        (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy arrNatTy))) cpC
  let cicE := mkApp3 (Lean.mkConst ``Prod.fst [.zero, .zero]) natTy
    (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) natTy
      (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy arrNatTy)) restCp1
  let restCp2 := mkApp3 (Lean.mkConst ``Prod.snd [.zero, .zero]) natTy
    (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) natTy
      (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy arrNatTy)) restCp1
  let cirE := mkApp3 (Lean.mkConst ``Prod.fst [.zero, .zero]) natTy
    (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy arrNatTy) restCp2
  let cprCwfpE := mkApp3 (Lean.mkConst ``Prod.snd [.zero, .zero]) natTy
    (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy arrNatTy) restCp2
  let cprE := mkApp3 (Lean.mkConst ``Prod.fst [.zero, .zero]) arrNatTy arrNatTy cprCwfpE
  let cwfpE := mkApp3 (Lean.mkConst ``Prod.snd [.zero, .zero]) arrNatTy arrNatTy cprCwfpE
  let ordC := Lean.mkConst (← addLayoutPrivDef (ns ++ `s_ord) listNatTy st.orderLit)
  let hPick ← emitStagedPick ns b cTy bsC bsSzE succsE hmE ihE chE ctE cnE chsE cicE cirE
    cprE cwfpE ordC st
  let flipC := Lean.mkConst (← addLayoutPrivDef (ns ++ `s_flip) natTy st.flipMaskLit)
  let hFlip ← addLayoutPrivEq (ns ++ `h_flip) natTy
    (mkAppN (Lean.mkConst ``LeanQbe.T.BlockLayout.computeFlipMask)
      #[b.dirTy, cTy, bsC, lmapC, domC, hmE, ldE, ihE, coldC, ordC, mkNatLit 0])
    flipC
  let ordFullPf := mkAppN (Lean.mkConst `LeanQbe.T.planOrderAndFlips_staged)
    #[b.dirTy, cTy, opsE, bsC, lmapC, cfgC, reachC, domC, loopsC, coldC, edgesC, cmC, cpC,
      ordC, flipC, Lean.mkConst hN, Lean.mkConst hLmap, Lean.mkConst hCfg, Lean.mkConst hReach,
      Lean.mkConst hDom, Lean.mkConst hLoops, Lean.mkConst hCold, Lean.mkConst hEdges,
      Lean.mkConst hMerge, Lean.mkConst hPreds, Lean.mkConst hPick, Lean.mkConst hFlip]
  let planPairTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) listNatTy natTy
  let planPairVal := mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) listNatTy natTy ordC flipC
  let ordTy := mkApp3 (Lean.mkConst ``Eq [.one]) planPairTy
    (mkApp4 (Lean.mkConst ``LeanQbe.T.BlockLayout.planOrderAndFlips) b.dirTy cTy opsE bsC)
    planPairVal
  return (hN, lmapC, hLmap, ordC, flipC, ← addLayoutPrivThm (ns ++ `h_plan) ordTy ordFullPf)

private def emitStagedDedupRound (ns : Name) (b : CertBaseEnv) (cTy opsE decEqE bsC iccaC tgtC :
    Lean.Expr) (curRepC curKeptC : Lean.Expr) (rd : EvalDedupRoundData) :
    CoreM (Lean.Expr × Lean.Expr × Name) := do
  let natTy := Lean.mkConst ``Nat
  let boolTy := Lean.mkConst ``Bool
  let listNatTy := mkApp (Lean.mkConst ``List [.zero]) natTy
  let arrNatTy := mkApp (Lean.mkConst ``Array [.zero]) natTy
  let arrListNatTy := mkApp (Lean.mkConst ``Array [.zero]) listNatTy
  let rawBlkTy := mkApp2 (Lean.mkConst ``LeanQbe.T.BlockLayout.RawBlock) b.dirTy cTy
  let bsSzE := mkApp2 (Lean.mkConst ``Array.size [.zero]) rawBlkTy bsC
  let srTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy boolTy
  let repN := mkApp3 (Lean.mkConst ``Array.replicate [.zero]) natTy bsSzE bsSzE
  let nxtC := Lean.mkConst (← addLayoutPrivDef (ns ++ `s_nxt) arrNatTy rd.nextLit)
  let hNxt ← addLayoutPrivEq (ns ++ `h_nxt) arrNatTy
    (mkApp3 (Lean.mkConst ``LeanQbe.T.BlockLayout.buildNextInOrder) bsSzE curKeptC repN) nxtC
  let bktsC := Lean.mkConst (← addLayoutPrivDef (ns ++ `s_bkts) arrListNatTy rd.bktsLit)
  let hBkts ← addLayoutPrivEq (ns ++ `h_bkts) arrListNatTy
    (mkApp4 (Lean.mkConst `LeanQbe.T.dedupBucketsRev) bsSzE tgtC curRepC curKeptC) bktsC
  let initArrE := mkApp2 (Lean.mkConst ``List.toArray [.zero]) natTy
    (mkApp (Lean.mkConst ``List.range) bsSzE)
  let initPairE := mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) arrNatTy boolTy
    initArrE (Lean.mkConst ``Bool.false)
  let mkChunk (start cnt : Nat) (inp : Lean.Expr) :=
    mkAppN (Lean.mkConst `LeanQbe.T.dedupStepBucketsChunk)
      #[b.dirTy, cTy, opsE, decEqE, bsC, iccaC, nxtC, bktsC, mkNatLit start, mkNatLit cnt, inp]
  let mut prevOut := initPairE
  let mut accPf : Lean.Expr := default
  let mut accCnt : Nat := 0
  for idx in [:rd.chunkOuts.size] do
    let (start, cnt, srLit, chB) := rd.chunkOuts[idx]!
    let srC := Lean.mkConst (← addLayoutPrivDef (ns ++ Name.mkSimple s!"s_sr{idx}") arrNatTy srLit)
    let outE := mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) arrNatTy boolTy srC
      (Lean.mkConst (if chB then ``Bool.true else ``Bool.false))
    let hC ← addLayoutPrivEq (ns ++ Name.mkSimple s!"h_sc{idx}") srTy
      (mkChunk start cnt prevOut) outE
    if idx == 0 then
      accPf := Lean.mkConst hC
      accCnt := cnt
    else
      accPf := mkAppN (Lean.mkConst `LeanQbe.T.dedupStepBucketsChunk_append)
        #[b.dirTy, cTy, opsE, decEqE, bsC, iccaC, nxtC, bktsC,
          mkNatLit 0, mkNatLit accCnt, mkNatLit cnt, initPairE, prevOut, outE,
          accPf, Lean.mkConst hC]
      accCnt := accCnt + cnt
    prevOut := outE
  let stepRepC := prevOut.getArg! 2
  let roundTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy
    (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) listNatTy boolTy)
  let roundLhs := mkAppN (Lean.mkConst ``LeanQbe.T.BlockLayout.dedupRound)
    #[b.dirTy, cTy, opsE, decEqE, bsC, iccaC, tgtC, curRepC, curKeptC]
  let mkRTrip (r k : Lean.Expr) (ch : Bool) :=
    mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) arrNatTy
      (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) listNatTy boolTy) r
      (mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) listNatTy boolTy k
        (Lean.mkConst (if ch then ``Bool.true else ``Bool.false)))
  if !rd.changed then
    let pf := mkAppN (Lean.mkConst `LeanQbe.T.dedupRound_staged_unchanged)
      #[b.dirTy, cTy, opsE, decEqE, bsC, iccaC, tgtC, curRepC, curKeptC,
        nxtC, bktsC, stepRepC, Lean.mkConst hNxt, Lean.mkConst hBkts, accPf]
    let ty := mkApp3 (Lean.mkConst ``Eq [.one]) roundTy roundLhs (mkRTrip curRepC curKeptC false)
    return (curRepC, curKeptC, ← addLayoutPrivThm (ns ++ `h_rd) ty pf)
  else
    let nrepC := Lean.mkConst (← addLayoutPrivDef (ns ++ `s_nrep) arrNatTy rd.newRepLit)
    let hNrep ← addLayoutPrivEq (ns ++ `h_nrep) arrNatTy
      (mkApp3 (Lean.mkConst `LeanQbe.T.dedupNewRepFast) bsSzE curRepC stepRepC) nrepC
    let nkeptC := Lean.mkConst (← addLayoutPrivDef (ns ++ `s_nkept) listNatTy rd.newKeptLit)
    let hNkept ← addLayoutPrivEq (ns ++ `h_nkept) listNatTy
      (mkApp2 (Lean.mkConst `LeanQbe.T.dedupFilterKept) curKeptC nrepC) nkeptC
    let pf := mkAppN (Lean.mkConst `LeanQbe.T.dedupRound_staged_changed)
      #[b.dirTy, cTy, opsE, decEqE, bsC, iccaC, tgtC, curRepC, curKeptC,
        nxtC, bktsC, stepRepC, nrepC, nkeptC,
        Lean.mkConst hNxt, Lean.mkConst hBkts, accPf, Lean.mkConst hNrep, Lean.mkConst hNkept]
    let ty := mkApp3 (Lean.mkConst ``Eq [.one]) roundTy roundLhs (mkRTrip nrepC nkeptC true)
    return (nrepC, nkeptC, ← addLayoutPrivThm (ns ++ `h_rd) ty pf)

private def emitStagedFlatDedup (ns : Name) (b : CertBaseEnv)
    (cTy opsE bsC origC synC refsC termsC laidC : Lean.Expr)
    (flatChunks : Array (Lean.Expr × Lean.Expr)) : CoreM Name := do
  if flatChunks.size ≤ 1 then
    return ← addLayoutPrivEq (ns ++ `h_flat) b.listDirTy
      (mkAppN (Lean.mkConst `LeanQbe.T.emitBlocksDedupFlat)
        #[b.dirTy, cTy, opsE, bsC, origC, synC, refsC, termsC]) laidC
  let natTy := Lean.mkConst ``Nat
  let pairDirTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) natTy b.listDirTy
  let listPairDirTy := mkApp (Lean.mkConst ``List [.zero]) pairDirTy
  let mut accTs : Lean.Expr := default
  let mut accDs : Lean.Expr := default
  let mut accPf : Lean.Expr := default
  for idx in [:flatChunks.size] do
    let (tsLit, dsLit) := flatChunks[idx]!
    let tsC := Lean.mkConst (← addLayoutPrivDef (ns ++ Name.mkSimple s!"s_fts{idx}")
      listPairDirTy tsLit)
    let dsC := Lean.mkConst (← addLayoutPrivDef (ns ++ Name.mkSimple s!"s_fds{idx}")
      b.listDirTy dsLit)
    let hC ← addLayoutPrivEq (ns ++ Name.mkSimple s!"h_fc{idx}") b.listDirTy
      (mkAppN (Lean.mkConst `LeanQbe.T.emitBlocksDedupFlat)
        #[b.dirTy, cTy, opsE, bsC, origC, synC, refsC, tsC]) dsC
    if idx == 0 then
      accTs := tsC; accDs := dsC; accPf := Lean.mkConst hC
    else
      let newDs :=
        if idx + 1 == flatChunks.size then laidC
        else mkApp3 (Lean.mkConst ``List.append [.zero]) b.dirTy accDs dsC
      let hApp ←
        if idx + 1 == flatChunks.size then
          Lean.mkConst <$> addLayoutPrivEq (ns ++ `h_fapp) b.listDirTy
            (mkApp3 (Lean.mkConst ``List.append [.zero]) b.dirTy accDs dsC) laidC
        else
          pure (mkApp2 (Lean.mkConst ``Eq.refl [.one]) b.listDirTy newDs)
      accPf := mkAppN (Lean.mkConst `LeanQbe.T.emitBlocksDedupFlat_append)
        #[b.dirTy, cTy, opsE, bsC, origC, synC, refsC, accTs, tsC, accDs, dsC, newDs,
          accPf, Lean.mkConst hC, hApp]
      accTs := mkApp3 (Lean.mkConst ``List.append [.zero]) pairDirTy accTs tsC
      accDs := newDs
  let hTsEq ← addLayoutPrivEq (ns ++ `h_ftseq) listPairDirTy accTs termsC
  let pf := mkAppN (Lean.mkConst ``Eq.mp [.zero])
    #[mkApp3 (Lean.mkConst ``Eq [.one]) b.listDirTy
        (mkAppN (Lean.mkConst `LeanQbe.T.emitBlocksDedupFlat)
          #[b.dirTy, cTy, opsE, bsC, origC, synC, refsC, accTs]) laidC,
      mkApp3 (Lean.mkConst ``Eq [.one]) b.listDirTy
        (mkAppN (Lean.mkConst `LeanQbe.T.emitBlocksDedupFlat)
          #[b.dirTy, cTy, opsE, bsC, origC, synC, refsC, termsC]) laidC,
      mkApp6 (Lean.mkConst ``congrArg [.one, .one]) listPairDirTy (Lean.mkSort .zero) accTs termsC
        (Lean.mkLambda `ts .default listPairDirTy <|
          mkApp3 (Lean.mkConst ``Eq [.one]) b.listDirTy
            (mkAppN (Lean.mkConst `LeanQbe.T.emitBlocksDedupFlat)
              #[b.dirTy, cTy, opsE, bsC, origC, synC, refsC, Lean.mkBVar 0]) laidC)
        (Lean.mkConst hTsEq),
      accPf]
  let ty := mkApp3 (Lean.mkConst ``Eq [.one]) b.listDirTy
    (mkAppN (Lean.mkConst `LeanQbe.T.emitBlocksDedupFlat)
      #[b.dirTy, cTy, opsE, bsC, origC, synC, refsC, termsC]) laidC
  addLayoutPrivThm (ns ++ `h_flat) ty pf

private def emitStagedEmitPerm (ns : Name) (b : CertBaseEnv) (cTy opsE bsC : Lean.Expr)
    (hN : Name) (lmapC : Lean.Expr) (hLmap : Name) (ordC flipC laidC : Lean.Expr)
    (st : EvalLayoutStageData) : CoreM Name := do
  let fallback := fun () => addLayoutPrivEq (ns ++ `h_emit) b.listDirTy
    (mkApp6 (Lean.mkConst ``LeanQbe.T.BlockLayout.emitPerm) b.dirTy cTy opsE bsC ordC flipC) laidC
  let some dd := st.dedup? | return ← fallback ()
  let decApp := mkApp3 (Lean.mkConst ``LeanQbe.T.BlockLayout.LayoutOps.dirDecEq?) b.dirTy cTy opsE
  let decWhnf ← withCurrHeartbeats <| Meta.MetaM.run' <| Meta.whnf decApp
  let some decEqE :=
    if decWhnf.isAppOfArity ``Option.some 2 then some (decWhnf.getArg! 1) else none
    | return ← fallback ()
  let natTy := Lean.mkConst ``Nat
  let boolTy := Lean.mkConst ``Bool
  let symTy := Lean.mkConst ``LeanQbe.T.Sym
  let listSymTy := mkApp (Lean.mkConst ``List [.zero]) symTy
  let arrListSymTy := mkApp (Lean.mkConst ``Array [.zero]) listSymTy
  let listNatTy := mkApp (Lean.mkConst ``List [.zero]) natTy
  let arrNatTy := mkApp (Lean.mkConst ``Array [.zero]) natTy
  let arrBoolTy := mkApp (Lean.mkConst ``Array [.zero]) boolTy
  let arrListNatTy := mkApp (Lean.mkConst ``Array [.zero]) listNatTy
  let rawBlkTy := mkApp2 (Lean.mkConst ``LeanQbe.T.BlockLayout.RawBlock) b.dirTy cTy
  let bsSzE := mkApp2 (Lean.mkConst ``Array.size [.zero]) rawBlkTy bsC
  let decTy := mkApp (Lean.mkConst ``DecidableEq [.one]) b.dirTy
  let optDecTy := mkApp (Lean.mkConst ``Option [.zero]) decTy
  let hDec ← addLayoutPrivEq (ns ++ `h_dec) optDecTy decApp
    (mkApp2 (Lean.mkConst ``Option.some [.zero]) decTy decEqE)
  let iccaC := Lean.mkConst (← addLayoutPrivDef (ns ++ `s_icca) arrBoolTy dd.isCallContLit)
  let hIcca ← addLayoutPrivEq (ns ++ `h_icca) arrBoolTy
    (mkApp4 (Lean.mkConst `LeanQbe.T.dedupIsCallContFast) b.dirTy cTy opsE bsC) iccaC
  let tgtC := Lean.mkConst (← addLayoutPrivDef (ns ++ `s_tgt) arrNatTy dd.tgtHintLit)
  let hTgt ← addLayoutPrivEq (ns ++ `h_tgt) arrNatTy
    (mkApp5 (Lean.mkConst `LeanQbe.T.dedupTgtHintFast) b.dirTy cTy opsE bsC lmapC) tgtC
  let initC := Lean.mkConst (← addLayoutPrivDef (ns ++ `s_initr) arrNatTy dd.initRepLit)
  let hInit ← addLayoutPrivEq (ns ++ `h_initr) arrNatTy
    (mkApp2 (Lean.mkConst ``List.toArray [.zero]) natTy (mkApp (Lean.mkConst ``List.range) bsSzE))
    initC
  let mut curRepC := initC
  let mut curKeptC := ordC
  let mut rds : Array (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Bool × Name) := #[]
  for idx in [:dd.rounds.size] do
    let rd := dd.rounds[idx]!
    let (nrC, nkC, hRd) ← emitStagedDedupRound (ns ++ Name.mkSimple s!"r{idx}") b cTy opsE decEqE
      bsC iccaC tgtC curRepC curKeptC rd
    rds := rds.push (curRepC, curKeptC, nrC, nkC, rd.changed, hRd)
    curRepC := nrC
    curKeptC := nkC
  let pairDirTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) natTy b.listDirTy
  let listPairDirTy := mkApp (Lean.mkConst ``List [.zero]) pairDirTy
  let ctdTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) listPairDirTy listSymTy
  let termsC := Lean.mkConst (← addLayoutPrivDef (ns ++ `s_terms) listPairDirTy dd.termsLit)
  let refsC := Lean.mkConst (← addLayoutPrivDef (ns ++ `s_refs) listSymTy dd.refsLit)
  let trPair := mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) listPairDirTy listSymTy termsC refsC
  let emitTy := mkApp3 (Lean.mkConst ``Eq [.one]) b.listDirTy
    (mkApp6 (Lean.mkConst ``LeanQbe.T.BlockLayout.emitPerm) b.dirTy cTy opsE bsC ordC flipC) laidC
  match dd.merged? with
  | none =>
    let (_, _, _, _, _, hR0) := rds[0]!
    let hDedupPf := mkAppN (Lean.mkConst `LeanQbe.T.tryPlanDedup_staged_none)
      #[b.dirTy, cTy, opsE, decEqE, bsC, ordC, lmapC, iccaC, tgtC, initC,
        Lean.mkConst hDec, Lean.mkConst hN, Lean.mkConst hLmap,
        Lean.mkConst hIcca, Lean.mkConst hTgt, Lean.mkConst hInit, Lean.mkConst hR0]
    let hCt ← addLayoutPrivEq (ns ++ `h_ct) ctdTy
      (mkApp6 (Lean.mkConst ``LeanQbe.T.BlockLayout.collectTerms)
        b.dirTy cTy opsE bsC flipC ordC) trPair
    let hFlat ← addLayoutPrivEq (ns ++ `h_flat) b.listDirTy
      (mkApp6 (Lean.mkConst `LeanQbe.T.emitBlocksPlainFlat)
        b.dirTy cTy opsE bsC refsC termsC) laidC
    let pf := mkAppN (Lean.mkConst `LeanQbe.T.emitPerm_staged_nodedup)
      #[b.dirTy, cTy, opsE, bsC, ordC, flipC, termsC, refsC, laidC,
        hDedupPf, Lean.mkConst hCt, Lean.mkConst hFlat]
    addLayoutPrivThm (ns ++ `h_emit) emitTy pf
  | some (_, _, exLit, origLit, synLit, allLit) =>
    let fRepC := curRepC
    let fKeptC := curKeptC
    let fixTripTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) arrNatTy
      (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) listNatTy boolTy)
    let finalTrip := mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) arrNatTy
      (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) listNatTy boolTy) fRepC
      (mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) listNatTy boolTy fKeptC
        (Lean.mkConst ``Bool.true))
    let mut iterPf : Lean.Expr := mkApp2 (Lean.mkConst ``Eq.refl [.one]) fixTripTy finalTrip
    for revI in [:rds.size] do
      let idx := rds.size - 1 - revI
      let fuel := 2 - idx
      let (rC, kC, nrC, nkC, chB, hRd) := rds[idx]!
      if chB then
        let amE := Lean.mkConst (if idx == 0 then ``Bool.false else ``Bool.true)
        iterPf := mkAppN (Lean.mkConst `LeanQbe.T.fixIter_dedup_step_true)
          #[b.dirTy, cTy, opsE, decEqE, bsC, iccaC, tgtC, mkNatLit fuel,
            rC, nrC, fRepC, kC, nkC, fKeptC, amE, Lean.mkConst hRd, iterPf]
      else
        iterPf := mkAppN (Lean.mkConst `LeanQbe.T.fixIter_dedup_step_false)
          #[b.dirTy, cTy, opsE, decEqE, bsC, iccaC, tgtC, mkNatLit fuel,
            rC, kC, Lean.mkConst hRd]
    let hHdr ← addLayoutPrivEq (ns ++ `h_dhdr) boolTy
      (mkAppN (Lean.mkConst `LeanQbe.T.checkDedupHdr) #[b.dirTy, cTy, opsE, bsC, fRepC, tgtC,
        fKeptC]) (Lean.mkConst ``Bool.true)
    let predE := mkAppN (Lean.mkConst ``LeanQbe.T.BlockLayout.checkOneRep)
      #[b.dirTy, cTy, opsE, decEqE, bsC, fRepC, tgtC]
    let chkChunkSz : Nat := 48
    let mut cStart := 0
    let mut cIdx := 0
    let mut repsPf : Lean.Expr := default
    while cStart < st.rawBlocksLen do
      let cnt := min chkChunkSz (st.rawBlocksLen - cStart)
      let rngE := mkApp3 (Lean.mkConst ``List.range') (mkNatLit cStart) (mkNatLit cnt) (mkNatLit 1)
      let hRc ← addLayoutPrivEq (ns ++ Name.mkSimple s!"h_drep{cIdx}") boolTy
        (mkApp3 (Lean.mkConst ``List.all [.zero]) natTy rngE predE) (Lean.mkConst ``Bool.true)
      if cIdx == 0 then
        repsPf := Lean.mkConst hRc
      else
        repsPf := mkAppN (Lean.mkConst `LeanQbe.T.range'_all_split)
          #[predE, mkNatLit 0, mkNatLit cStart, mkNatLit cnt, repsPf, Lean.mkConst hRc]
      cStart := cStart + cnt
      cIdx := cIdx + 1
    let hChkPf := mkAppN (Lean.mkConst `LeanQbe.T.checkDedup_staged)
      #[b.dirTy, cTy, opsE, decEqE, bsC, fRepC, tgtC, fKeptC, Lean.mkConst hHdr, repsPf]
    let hDedupPf := mkAppN (Lean.mkConst `LeanQbe.T.tryPlanDedup_staged_some)
      #[b.dirTy, cTy, opsE, decEqE, bsC, ordC, lmapC, iccaC, tgtC, initC, fRepC, fKeptC,
        Lean.mkConst hDec, Lean.mkConst hN, Lean.mkConst hLmap, Lean.mkConst hIcca,
        Lean.mkConst hTgt, Lean.mkConst hInit, iterPf, hChkPf]
    let exC := Lean.mkConst (← addLayoutPrivDef (ns ++ `s_ex) arrListNatTy exLit)
    let hEx ← addLayoutPrivEq (ns ++ `h_ex) arrListNatTy
      (mkApp3 (Lean.mkConst ``LeanQbe.T.BlockLayout.addExtraBids) bsSzE fRepC
        (mkApp3 (Lean.mkConst ``Array.replicate [.zero]) listNatTy bsSzE
          (mkApp (Lean.mkConst ``List.nil [.zero]) natTy))) exC
    let origC := Lean.mkConst (← addLayoutPrivDef (ns ++ `s_orig) arrListSymTy origLit)
    let hOrig ← addLayoutPrivEq (ns ++ `h_orig) arrListSymTy
      (mkApp4 (Lean.mkConst `LeanQbe.T.dedupOrigArrFast) b.dirTy cTy bsC exC) origC
    let synC := Lean.mkConst (← addLayoutPrivDef (ns ++ `s_syn) arrListSymTy synLit)
    let hSyn ← addLayoutPrivEq (ns ++ `h_syn) arrListSymTy
      (mkApp4 (Lean.mkConst `LeanQbe.T.dedupSynArrFast) b.dirTy cTy bsC exC) synC
    let allC := Lean.mkConst (← addLayoutPrivDef (ns ++ `s_all) arrListSymTy allLit)
    let hAll ← addLayoutPrivEq (ns ++ `h_all) arrListSymTy
      (mkApp3 (Lean.mkConst `LeanQbe.T.dedupAllArrFast) bsSzE origC synC) allC
    let hMlaPf := mkAppN (Lean.mkConst `LeanQbe.T.buildMergedLabelArrays_staged)
      #[b.dirTy, cTy, bsC, fRepC, exC, origC, synC, allC,
        Lean.mkConst hEx, Lean.mkConst hOrig, Lean.mkConst hSyn, Lean.mkConst hAll]
    let hCtd ← addLayoutPrivEq (ns ++ `h_ctd) ctdTy
      (mkAppN (Lean.mkConst ``LeanQbe.T.BlockLayout.collectTermsDedup)
        #[b.dirTy, cTy, opsE, bsC, allC, flipC, fKeptC]) trPair
    let hFlat ← emitStagedFlatDedup ns b cTy opsE bsC origC synC refsC termsC laidC dd.flatChunks
    let pf := mkAppN (Lean.mkConst `LeanQbe.T.emitPerm_staged_dedup)
      #[b.dirTy, cTy, opsE, bsC, ordC, flipC, fRepC, fKeptC, origC, synC, allC,
        termsC, refsC, laidC, hDedupPf, hMlaPf, Lean.mkConst hCtd, Lean.mkConst hFlat]
    addLayoutPrivThm (ns ++ `h_emit) emitTy pf

/-- Emit staged `Isa.postPair rawCodeC = codeE` proof via `BlockLayout.layoutDirs` staging. -/
def emitStagedPostPair (fnNs : Name) (b : CertBaseEnv)
    (rawCodeC codeE rawCodeLit : Lean.Expr) (layout? : Option EvalLayoutStageData) :
    CoreM Name := do
  let fallback := fun () => addLayoutPrivEq (fnNs ++ `h_lowp) b.listDirTy
    (mkApp2 (Lean.mkConst ``LeanQbe.T.Isa.postPair) b.isaE rawCodeC) codeE
  let some st := layout? | return ← fallback ()
  if !rawCodeLit.isAppOfArity ``List.cons 3 then return ← fallback ()
  let some detected ← withCurrHeartbeats <| Meta.MetaM.run' (detectLayoutPostPair b.isaE b.dirTy)
    | return ← fallback ()
  let cTy := detected.cTy
  let opsE := detected.opsE
  let ns := fnNs ++ `post
  let rawArgs := rawCodeLit.getAppArgs
  let d0Lit := rawArgs[1]!
  let restLit := rawArgs[2]!
  let fnLit := Lean.toExpr st.fnSym
  let boolTy := Lean.mkConst ``Bool
  let natTy := Lean.mkConst ``Nat
  let symTy := Lean.mkConst ``LeanQbe.T.Sym
  let listSymTy := mkApp (Lean.mkConst ``List [.zero]) symTy
  let rawBlkTy := mkApp2 (Lean.mkConst ``LeanQbe.T.BlockLayout.RawBlock) b.dirTy cTy
  let listBlkTy := mkApp (Lean.mkConst ``List [.zero]) rawBlkTy
  let arrBlkTy := mkApp (Lean.mkConst ``Array [.zero]) rawBlkTy
  let nilSym := mkApp (Lean.mkConst ``List.nil [.zero]) symTy
  let nilDir := mkApp (Lean.mkConst ``List.nil [.zero]) b.dirTy
  let nilBlk := mkApp (Lean.mkConst ``List.nil [.zero]) rawBlkTy
  let rawLenE := mkApp2 (Lean.mkConst ``List.length [.zero]) b.dirTy rawCodeC
  let bigBoundE ← withCurrHeartbeats <| Meta.MetaM.run' <|
    mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 30]
  let ge2_30E := mkApp4 (Lean.mkConst ``GE.ge [.zero]) natTy (Lean.mkConst ``instLENat)
    rawLenE bigBoundE
  let hLen ← addLayoutPrivEq (ns ++ `h_len) boolTy
    (mkApp2 (Lean.mkConst ``decide) ge2_30E (mkApp2 (Lean.mkConst ``Nat.decLe) bigBoundE rawLenE))
    (Lean.mkConst ``Bool.false)
  let hHead := mkApp2 (Lean.mkConst ``Eq.refl [.one]) b.listDirTy rawCodeC
  let optSymTy := mkApp (Lean.mkConst ``Option [.zero]) symTy
  let lblOfE := mkApp2 (Lean.mkConst ``LeanQbe.T.BlockLayout.LayoutOps.labelOf?) b.dirTy cTy
  let hLbl ← addLayoutPrivEq (ns ++ `h_lbl) optSymTy (mkApp2 lblOfE opsE d0Lit)
    (mkApp2 (Lean.mkConst ``Option.some [.zero]) symTy fnLit)
  let isRelE := mkApp2 (Lean.mkConst ``LeanQbe.T.BlockLayout.LayoutOps.isRelocatable) b.dirTy cTy
  let hRel ← addLayoutPrivEq (ns ++ `h_rel) boolTy
    (mkApp3 (Lean.mkConst ``List.all [.zero]) b.dirTy rawCodeC (mkApp isRelE opsE))
    (Lean.mkConst ``Bool.true)
  let defC := Lean.mkConst (← addLayoutPrivDef (ns ++ `s_def) listSymTy st.definedLit)
  let hDef ← addLayoutPrivEq (ns ++ `h_def) listSymTy
    (mkApp4 (Lean.mkConst ``LeanQbe.T.BlockLayout.collectLabels) b.dirTy cTy opsE rawCodeC) defC
  let hNd ← emitStagedSymsNodup ns defC st.definedLen
  let rbC := Lean.mkConst (← addLayoutPrivDef (ns ++ `s_rb) listBlkTy st.rawBlocksLit)
  let hRb ← addLayoutPrivEq (ns ++ `h_rb) listBlkTy
    (mkAppN (Lean.mkConst ``LeanQbe.T.BlockLayout.parseBlocksAux)
      #[b.dirTy, cTy, opsE, defC, nilSym, nilDir, nilBlk, rawCodeC]) rbC
  let rbLenE := mkApp2 (Lean.mkConst ``List.length [.zero]) rawBlkTy rbC
  let rbLe2E := mkApp4 (Lean.mkConst ``LE.le [.zero]) natTy (Lean.mkConst ``instLENat)
    rbLenE (mkNatLit 2)
  let hRbLen ← addLayoutPrivEq (ns ++ `h_rblen) boolTy
    (mkApp2 (Lean.mkConst ``decide) rbLe2E (mkApp2 (Lean.mkConst ``Nat.decLe) rbLenE (mkNatLit 2)))
    (Lean.mkConst ``Bool.false)
  let baseE := mkApp2 (Lean.mkConst ``LeanQbe.T.BlockLayout.freshLabelBase) fnLit defC
  let blVal := mkAppN (Lean.mkConst ``LeanQbe.T.BlockLayout.assignSynLabels)
    #[b.dirTy, cTy, fnLit, baseE, mkNatLit 0, rbC]
  let blC := Lean.mkConst (← addLayoutPrivDef (ns ++ `s_bl) listBlkTy st.blocksListLit)
  let hBl ← addLayoutPrivEq (ns ++ `h_bl) listBlkTy blVal blC
  let hSf ← emitStagedSynFresh ns b.dirTy cTy rawBlkTy defC blC st.rawBlocksLen
  let bsVal := mkApp2 (Lean.mkConst ``Array.mk [.zero]) rawBlkTy blC
  let bsC := Lean.mkConst (← addLayoutPrivDef (ns ++ `s_bs) arrBlkTy bsVal)
  let hTv ← addLayoutPrivEq (ns ++ `h_tv) boolTy
    (mkApp3 (Lean.mkConst ``LeanQbe.T.BlockLayout.blocksTermsValid) b.dirTy cTy bsC)
    (Lean.mkConst ``Bool.true)
  let (hN, lmapC, hLmap, ordC, flipC, hOrd) ← emitStagedPlanOrder ns b cTy opsE bsC st
  let hChk ← addLayoutPrivEq (ns ++ `h_chk) boolTy
    (mkApp5 (Lean.mkConst ``LeanQbe.T.BlockLayout.checkPerm) b.dirTy cTy opsE bsC ordC)
    (Lean.mkConst ``Bool.true)
  let (laidC, wrapPf?) ← match detected.wrapFn? with
    | none => pure (codeE, none)
    | some wrapE =>
      let laidC := Lean.mkConst (← addLayoutPrivDef (ns ++ `s_laid) b.listDirTy st.laidOutLit)
      let hWrap ← addLayoutPrivEq (ns ++ `h_wrap) b.listDirTy (mkApp wrapE laidC) codeE
      pure (laidC, some (wrapE, hWrap))
  let hEmit ← emitStagedEmitPerm ns b cTy opsE bsC hN lmapC hLmap ordC flipC laidC st
  let hLayoutTy := mkApp3 (Lean.mkConst ``Eq [.one]) b.listDirTy
    (mkApp4 (Lean.mkConst ``LeanQbe.T.BlockLayout.layoutDirs) b.dirTy cTy opsE rawCodeC) laidC
  let hLayoutPf := mkAppN (Lean.mkConst `LeanQbe.T.layoutDirs_staged)
    #[b.dirTy, cTy, opsE, rawCodeC, d0Lit, restLit, fnLit, defC, rbC, blC, bsC, ordC, flipC,
      laidC, Lean.mkConst hLen, hHead, Lean.mkConst hLbl, Lean.mkConst hRel, Lean.mkConst hDef,
      Lean.mkConst hNd, Lean.mkConst hRb, Lean.mkConst hRbLen, Lean.mkConst hBl,
      Lean.mkConst hSf, mkApp2 (Lean.mkConst ``Eq.refl [.one]) arrBlkTy bsC,
      Lean.mkConst hTv, Lean.mkConst hOrd, Lean.mkConst hChk, Lean.mkConst hEmit]
  let hLayout ← addLayoutPrivThm (ns ++ `h_layout) hLayoutTy hLayoutPf
  let ldE := mkApp4 (Lean.mkConst ``LeanQbe.T.BlockLayout.layoutDirs) b.dirTy cTy opsE rawCodeC
  let midE := match wrapPf? with
    | none => ldE
    | some (wrapE, _) => mkApp wrapE ldE
  let listFnTy := Lean.mkForall `xs .default b.listDirTy b.listDirTy
  let midFnE := Lean.mkLambda `xs .default b.listDirTy <|
    let core := mkApp4 (Lean.mkConst ``LeanQbe.T.BlockLayout.layoutDirs)
      b.dirTy cTy opsE (Lean.mkBVar 0)
    match wrapPf? with
    | none => core
    | some (wrapE, _) => mkApp wrapE core
  let postFnE := mkApp (Lean.mkConst ``LeanQbe.T.Isa.postPair) b.isaE
  let hFnEq ← addLayoutPrivEq (ns ++ `h_pfn) listFnTy postFnE midFnE
  let hStep0 := mkApp6 (Lean.mkConst ``congrFun [.one, .one]) b.listDirTy
    (Lean.mkLambda `_ .default b.listDirTy b.listDirTy) postFnE midFnE (Lean.mkConst hFnEq) rawCodeC
  let hMidEq := match wrapPf? with
    | none => Lean.mkConst hLayout
    | some (wrapE, hWrap) =>
      let hCong := mkApp6 (Lean.mkConst ``congrArg [.one, .one]) b.listDirTy b.listDirTy
        ldE laidC wrapE (Lean.mkConst hLayout)
      mkApp6 (Lean.mkConst ``Eq.trans [.one]) b.listDirTy
        (mkApp wrapE ldE) (mkApp wrapE laidC) codeE hCong (Lean.mkConst hWrap)
  let fullTy := mkApp3 (Lean.mkConst ``Eq [.one]) b.listDirTy
    (mkApp2 (Lean.mkConst ``LeanQbe.T.Isa.postPair) b.isaE rawCodeC) codeE
  let fullPf := mkApp6 (Lean.mkConst ``Eq.trans [.one]) b.listDirTy
    (mkApp2 (Lean.mkConst ``LeanQbe.T.Isa.postPair) b.isaE rawCodeC) midE codeE hStep0 hMidEq
  addLayoutPrivThm (fnNs ++ `h_lowp) fullTy fullPf

end

end LeanQbe.T
