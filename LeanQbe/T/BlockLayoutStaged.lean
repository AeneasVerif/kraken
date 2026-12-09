/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.BlockLayout

/-!
# Pure Sub-Staged Primitives for `BlockLayout` (`BlockLayoutStaged`)

Pure computable stage projections (`planOrderCold`, `planOrderEdges`, `planOrderChainMerge`,
`planOrderChainPreds`, `planOrderPick`, `parseBlocksStep`, `parseBlocksChunk`) extracted from
`MainCertFlat` so staged certificate elaborators (`MainCertSegStaged`) can `meta import` them
without reaching `MainLemmas` or `MainFlatLemmas` (`M1`).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T

open BlockLayout

/-- Stage 1 of `planOrder`: static non-fallthrough and cold-call fixed-point block mask. -/
def planOrderCold {D C : Type} (ops : LayoutOps D C) (bs : Array (RawBlock D C))
    (succs : Array (List Nat)) (loopDepth : Array Nat) : BlockMask :=
  let n := bs.size
  let cold0 : BlockMask :=
    foldRange 0 n 0 fun i acc =>
      let b := bs[i]!
      if blockIsNoFall b || b.body.any ops.isColdCall then maskSet acc i else acc
  fixIter (n + 1) cold0 fun c =>
    foldRange 1 (n - 1) (c, false) fun i (c1, ch) =>
      if !inBitMask c1 i && loopDepth[i]! == 0 then
        let ss := succs[i]!
        if !ss.isEmpty && ss.all (fun s => s < n && inBitMask c1 s) then
          (maskSet c1 i, true)
        else (c1, ch)
      else (c1, ch)

/-- Stage 2 of `planOrder`: scored CFG candidate edges sorted by Pettis-Hansen priority. -/
def planOrderEdges {D C : Type} (ops : LayoutOps D C) (bs : Array (RawBlock D C))
    (lmap : List (Sym × Nat)) (succs preds : Array (List Nat))
    (dom hdrMask : Array BlockMask) (loopDepth : Array Nat) (innerHdr : Array Int)
    (isColdAny : BlockMask) : List WeightedEdge :=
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
  let edges : List WeightedEdge :=
    foldRange 0 n [] fun u acc =>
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
  mergeSort (fun a b =>
    a.prio > b.prio || (a.prio == b.prio && (a.u < b.u || (a.u == b.u && a.v < b.v))))
    edges.reverse

/-- Stage 3 of `planOrder`: greedy bottom-up chain merging over sorted candidate edges. -/
def planOrderChainMerge {D C : Type} (bs : Array (RawBlock D C))
    (preds : Array (List Nat)) (dom hdrMask : Array BlockMask)
    (loopDepth : Array Nat) (innerHdr : Array Int) (isColdAny : BlockMask)
    (sortedEdges : List WeightedEdge) :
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
  let initIds : Array Nat := (List.range n).toArray
  sortedEdges.foldl (fun (ch, ct, cn, mh) e =>
    let u := e.u; let v := e.v; let cu := ch[u]!; let cv := ch[v]!
    if cu != cv && ct[cu]! == u && v == cv && !inBitMask mh cv then
      let mandatory := e.prio ≥ (1000000000 : Int)
      if (!mandatory && !inBitMask isColdAny u && inBitMask isColdAny v && loopDepth[u]! > 0) ||
         (!mandatory && !staysInLoop u v) || (!mandatory && hasOtherNonDomWarmPred u v) ||
         (lastMustStayLast && ct[cu]! == n - 1) then (ch, ct, cn, mh)
      else
        let cn' := cn.set! u v; let ct' := ct.set! cu ct[cv]!; let mh' := maskSet mh cv
        let ch' := updateChainHeads n cn' cu n cv ch; (ch', ct', cn', mh')
    else (ch, ct, cn, mh)) (initIds, initIds, Array.replicate n n, (0 : BlockMask))

/-- Stage 4 of `planOrder`: chain-level cold/ret masks and predecessor bitmasks. -/
def planOrderChainPreds {D C : Type} (bs : Array (RawBlock D C))
    (succs : Array (List Nat)) (dom : Array BlockMask) (isColdAny : BlockMask)
    (chainHead chainNext : Array Nat) (mergedHeads : BlockMask) :
    List Nat × BlockMask × BlockMask × Array BlockMask × Array BlockMask :=
  let n := bs.size
  let isBackEdge (u v : Nat) : Bool := v < n && inBitMask dom[u]! v
  let chainHeads : List Nat :=
    (foldRange 0 n [] fun i acc => if !inBitMask mergedHeads i then i :: acc else acc).reverse
  let (chainIsCold, chainIsRet, chainPreds, chainWarmFwdPreds) :=
    chainHeads.foldl (fun (cc, cr, cp, cwfp) cid =>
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
      (cc', cr', cp', cwfp'))
      ((0 : BlockMask), (0 : BlockMask),
       Array.replicate n (0 : BlockMask), Array.replicate n (0 : BlockMask))
  (chainHeads, chainIsCold, chainIsRet, chainPreds, chainWarmFwdPreds)

/-- Stage 5 of `planOrder`: loop-contiguous topological chain linearization. -/
def planOrderPick {D C : Type} (bs : Array (RawBlock D C)) (succs : Array (List Nat))
    (hdrMask : Array BlockMask) (innerHdr : Array Int)
    (chainHead chainTail chainNext : Array Nat) (chainHeads : List Nat)
    (chainIsCold chainIsRet : BlockMask) (chainPreds chainWarmFwdPreds : Array BlockMask) :
    List Nat :=
  let n := bs.size
  let lastMustStayLast : Bool :=
    match bs[n - 1]!.term with | .fallthrough false => true | _ => false
  let numChains := chainHeads.length
  let lastCid : Nat := cond lastMustStayLast (chainHead[n - 1]!) n
  let pickMin (xs : List Nat) : Option Nat :=
    xs.foldl (fun acc x => match acc with | none => some x | some m => some (Nat.min m x)) none
  let (orderedC, _) :=
    foldRange 1 (numChains - 1) ([0], maskSet 0 0) fun _ (ord, placed) =>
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
  orderedC.reverse.flatMap fun cid => collectChainMembers n chainNext n cid []

/-- Single directive step of `BlockLayout.parseBlocksAux`, returning updated
`(curLbls, curBody, acc, remainingDirs)`. -/
def parseBlocksStep {D C : Type} (ops : LayoutOps D C) (defined : List Sym)
    (curLbls : List Sym) (curBody : List D) (acc : List (RawBlock D C))
    (d : D) (rest : List D) :
    List Sym × List D × List (RawBlock D C) × List D :=
  match ops.labelOf? d with
  | some l =>
    if curBody.isEmpty then (l :: curLbls, [], acc, rest)
    else
      let blk : RawBlock D C :=
        { lbls := curLbls.reverse, synLbl? := none, body := curBody.reverse,
          term := .fallthrough false }
      ([l], [], blk :: acc, rest)
  | none =>
    match localJmpOf? ops defined d with
    | some tgt =>
      let blk : RawBlock D C :=
        { lbls := curLbls.reverse, synLbl? := none, body := curBody.reverse, term := .jmp tgt }
      ([], [], blk :: acc, rest)
    | none =>
      match localCondOf? ops defined d with
      | some (cc, tgt) =>
        match rest with
        | d2 :: rest2 =>
          match localJmpOf? ops defined d2 with
          | some fall =>
            let blk : RawBlock D C :=
              { lbls := curLbls.reverse, synLbl? := none, body := curBody.reverse,
                term := .condJmp cc tgt fall }
            ([], [], blk :: acc, rest2)
          | none =>
            let blk : RawBlock D C :=
              { lbls := curLbls.reverse, synLbl? := none, body := curBody.reverse,
                term := .condFall cc tgt }
            ([], [], blk :: acc, rest)
        | [] =>
          let blk : RawBlock D C :=
            { lbls := curLbls.reverse, synLbl? := none, body := curBody.reverse,
              term := .condFall cc tgt }
          ([], [], blk :: acc, [])
      | none =>
        if ops.isNoFall d then
          let blk : RawBlock D C :=
            { lbls := curLbls.reverse, synLbl? := none, body := (d :: curBody).reverse,
              term := .fallthrough true }
          ([], [], blk :: acc, rest)
        else (curLbls, d :: curBody, acc, rest)

/-- Run at most `n` steps of `BlockLayout.parseBlocksAux` via structural `Nat` recursion so
staged `Meta.whnf` never exceeds recursion limits on large directive lists. -/
def parseBlocksChunk {D C : Type} (ops : LayoutOps D C) (defined : List Sym) :
    Nat → List Sym → List D → List (RawBlock D C) → List D →
    List Sym × List D × List (RawBlock D C) × List D
  | 0, curLbls, curBody, acc, dirs => (curLbls, curBody, acc, dirs)
  | _ + 1, curLbls, curBody, acc, [] => (curLbls, curBody, acc, [])
  | n + 1, curLbls, curBody, acc, d :: rest =>
    let st := parseBlocksStep ops defined curLbls curBody acc d rest
    parseBlocksChunk ops defined n st.1 st.2.1 st.2.2.1 st.2.2.2

end LeanQbe.T
