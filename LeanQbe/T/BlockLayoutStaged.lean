/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.BlockLayout

/-!
# Pure Sub-Staged Primitives for `BlockLayout` (`BlockLayoutStaged`)

Pure computable stage projections (`planOrderCold`, `planOrderEdges`, `planOrderChainMerge`,
`planOrderChainPreds`, `planOrderPick`, `parseBlocksStep`, `parseBlocksChunk`) re-exported from
`BlockLayout` so staged certificate elaborators (`MainCertSegStaged`, `MainCertLayoutStaged`) can
`meta import` them without reaching `MainLemmas` or `MainFlatLemmas` (`M1`).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T

open BlockLayout

def planOrderCold {D C : Type} (ops : LayoutOps D C) (bs : Array (RawBlock D C))
    (succs : Array (List Nat)) (loopDepth : Array Nat) : BlockMask :=
  planCold ops bs succs loopDepth

def planOrderEdges {D C : Type} (ops : LayoutOps D C) (bs : Array (RawBlock D C))
    (lmap : List (Sym × Nat)) (succs preds : Array (List Nat))
    (dom hdrMask : Array BlockMask) (loopDepth : Array Nat) (innerHdr : Array Int)
    (isColdAny : BlockMask) : List WeightedEdge :=
  planEdges ops bs lmap succs preds dom hdrMask loopDepth innerHdr isColdAny

def planOrderChainMerge {D C : Type} (bs : Array (RawBlock D C))
    (preds : Array (List Nat)) (dom hdrMask : Array BlockMask)
    (loopDepth : Array Nat) (innerHdr : Array Int) (isColdAny : BlockMask)
    (sortedEdges : List WeightedEdge) : Array Nat × Array Nat × Array Nat × BlockMask :=
  planChainMerge bs preds dom hdrMask loopDepth innerHdr isColdAny sortedEdges

def planOrderChainPreds {D C : Type} (bs : Array (RawBlock D C))
    (succs : Array (List Nat)) (dom : Array BlockMask) (isColdAny : BlockMask)
    (chainHead chainNext : Array Nat) (mergedHeads : BlockMask) :
    List Nat × BlockMask × BlockMask × Array BlockMask × Array BlockMask :=
  planChainPreds bs succs dom isColdAny chainHead chainNext mergedHeads

def planOrderPick {D C : Type} (bs : Array (RawBlock D C)) (succs : Array (List Nat))
    (hdrMask : Array BlockMask) (innerHdr : Array Int)
    (chainHead chainTail chainNext : Array Nat) (chainHeads : List Nat)
    (chainIsCold chainIsRet : BlockMask) (chainPreds chainWarmFwdPreds : Array BlockMask) :
    List Nat :=
  planPick bs succs hdrMask innerHdr chainHead chainTail chainNext chainHeads
    chainIsCold chainIsRet chainPreds chainWarmFwdPreds

/-- Single directive step of `BlockLayout.parseBlocksAux`, returning updated
`(curLbls, curBody, acc, remainingDirs)`. -/
def parseBlocksStep {D C : Type} (ops : LayoutOps D C) (defined : List Sym)
    (curLbls : List Sym) (curBody : List D) (acc : List (RawBlock D C))
    (d : D) (rest : List D) : List Sym × List D × List (RawBlock D C) × List D :=
  let flush (body : List D) (term : OrigTerm C) : RawBlock D C :=
    { lbls := curLbls.reverse, synLbl? := none, body := body.reverse, term }
  match ops.labelOf? d with
  | some l =>
    if curBody.isEmpty then (l :: curLbls, [], acc, rest)
    else ([l], [], flush curBody (.fallthrough false) :: acc, rest)
  | none =>
    match localJmpOf? ops defined d with
    | some tgt => ([], [], flush curBody (.jmp tgt) :: acc, rest)
    | none =>
      match localCondOf? ops defined d with
      | some (cc, tgt) =>
        match rest with
        | d2 :: rest2 =>
          match localJmpOf? ops defined d2 with
          | some fall => ([], [], flush curBody (.condJmp cc tgt fall) :: acc, rest2)
          | none => ([], [], flush curBody (.condFall cc tgt) :: acc, rest)
        | [] => ([], [], flush curBody (.condFall cc tgt) :: acc, [])
      | none =>
        if ops.isNoFall d then ([], [], flush (d :: curBody) (.fallthrough true) :: acc, rest)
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
