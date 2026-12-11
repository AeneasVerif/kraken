module

public import LeanQbe.T.RegaDefs

/-!
# Target-Generic Profile-Free Block Placement & Branch-Polarity Layout (`BlockLayout`)

Pure, target-independent post-lowering CFG basic-block layout pass parameterized by
`LayoutOps D Cond`:
1. Splits a function's directive list into basic blocks (`RawBlock D Cond`), synthesizing fresh
   `Rega.lname fn k` labels for unlabeled fallthrough blocks after conditional branches.
2. Runs an untrusted profile-free planner (`planOrder`): iterative dominators, natural loop
   detection, static cold-block / OOB-skip classification, and Pettis-Hansen bottom-up chain
   formation with loop-contiguous warm ordering and cold sinking.
3. Validates the planned permutation (`checkPerm`) and emits the laid-out directive sequence
   (`emitPerm`) with conditional-branch polarity inversion (`negCond`) and redundant `jmp` elision.
   Any malformed input or failed check falls back verbatim to the original directive list.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T
namespace BlockLayout

/-! ## 1. Target-Generic Layout Interface and Basic-Block Representation -/

/-- Pure directive classifier/constructor interface for target-generic block placement. -/
structure LayoutOps (D Cond : Type) where
  labelOf? : D → Option Sym
  mkLabel : Sym → D
  jmpOf? : D → Option Sym
  mkJmp : Sym → D
  condOf? : D → Option (Cond × Sym)
  mkCond : Cond → Sym → D
  negCond : Cond → Cond
  isNoFall : D → Bool
  isCall : D → Bool
  isColdCall : D → Bool
  hasMem : D → Bool
  isRelocatable : D → Bool
  dirDecEq? : Option (DecidableEq D) := by
    first | exact some inferInstance | exact none

/-- Original terminator of a parsed basic block (preserving exact directive reconstruction). -/
inductive OrigTerm (Cond : Type) where
  | fallthrough (nofall : Bool)
  | jmp (tgt : Sym)
  | condFall (cc : Cond) (tgt : Sym)
  | condJmp (cc : Cond) (tgt : Sym) (fall : Sym)
  deriving Repr

/-- Parsed basic block: leading original labels, optional fresh synthetic label `Rega.lname fn k`,
verbatim straightline body, and original terminator. -/
structure RawBlock (D Cond : Type) where
  lbls : List Sym
  synLbl? : Option Sym
  body : List D
  term : OrigTerm Cond
  deriving Repr

instance {D C : Type} : Inhabited (RawBlock D C) where
  default := { lbls := [], synLbl? := none, body := [], term := .fallthrough false }

/-- Canonical identifying label of a block (first original label, or synthetic label). -/
def RawBlock.idLbl {D C : Type} (b : RawBlock D C) : Sym :=
  match b.lbls with
  | l :: _ => l
  | [] => b.synLbl?.getD ""

/-- All labels identifying entry to `b` (original labels plus optional synthetic label). -/
def RawBlock.allLbls {D C : Type} (b : RawBlock D C) : List Sym :=
  match b.synLbl? with
  | some s => b.lbls ++ [s]
  | none => b.lbls

/-- Exact directive sequence of `b` before layout (omitting synthetic labels). -/
def RawBlock.origDirs {D C : Type} (ops : LayoutOps D C) (b : RawBlock D C) : List D :=
  b.lbls.map ops.mkLabel ++ b.body ++
    match b.term with
    | .fallthrough _ => []
    | .jmp tgt => [ops.mkJmp tgt]
    | .condFall cc tgt => [ops.mkCond cc tgt]
    | .condJmp cc tgt fall => [ops.mkCond cc tgt, ops.mkJmp fall]

/-- Local unconditional jump extractor restricted to targets defined in `defined`. -/
def localJmpOf? {D C : Type} (ops : LayoutOps D C) (defined : List Sym) (d : D) : Option Sym :=
  match ops.jmpOf? d with
  | some tgt => if defined.contains tgt then some tgt else none
  | none => none

/-- Local conditional branch extractor restricted to targets defined in `defined`. -/
def localCondOf? {D C : Type} (ops : LayoutOps D C) (defined : List Sym) (d : D) :
    Option (C × Sym) :=
  match ops.condOf? d with
  | some (cc, tgt) => if defined.contains tgt then some (cc, tgt) else none
  | none => none

/-! ## 2. Exact Directive-to-Block Parsing & Synthetic Label Generation -/

/-- Collect all `.label` symbols in `ds` in order of appearance. -/
def collectLabels {D C : Type} (ops : LayoutOps D C) : List D → List Sym
  | [] => []
  | d :: ds =>
    match ops.labelOf? d with
    | some l => l :: collectLabels ops ds
    | none => collectLabels ops ds

/-- Check whether a list of symbols has no duplicates (pure kernel-fast helper). -/
def symsNodup : List Sym → Bool
  | [] => true
  | s :: ss => !ss.contains s && symsNodup ss

/-- Pure kernel-reducible `List Char` prefix stripper. -/
def stripPrefixChars : List Char → List Char → Option (List Char)
  | [], rest => some rest
  | _ :: _, [] => none
  | p :: ps, c :: cs => if p == c then stripPrefixChars ps cs else none

/-- Pure kernel-reducible prefix check on `List Char` (delegates to `stripPrefixChars`). -/
def charsHasPrefix (hay needle : List Char) : Bool :=
  (stripPrefixChars needle hay).isSome

/-- Pure kernel-reducible substring check on `List Char`. -/
def charsHasSubstr : List Char → List Char → Bool
  | _, [] => true
  | [], _ :: _ => false
  | h :: t, needle => if charsHasPrefix (h :: t) needle then true else charsHasSubstr t needle

/-- Heuristic cold-callee recognizer shared across `BlockLayout` backends (`oom`, `abort`,
`fatal`, `error`, `panic`, `die`/`_die`, `_slow`/`slow_`, `realloc`, `enlarge`,
`deactivate_variable`, `tiers_init`, `rescale_scores`, `overflow`, `flush_delayed`,
`defrag_vectors`, `reassign_queue_stamps`, `decision_rate_init`). -/
def isColdCalleeName (sym : Sym) : Bool :=
  let cs := sym.toList
  sym == "die" ||
  charsHasSubstr cs ['o', 'o', 'm'] ||
  charsHasSubstr cs ['a', 'b', 'o', 'r', 't'] ||
  charsHasSubstr cs ['f', 'a', 't', 'a', 'l'] ||
  charsHasSubstr cs ['e', 'r', 'r', 'o', 'r'] ||
  charsHasSubstr cs ['p', 'a', 'n', 'i', 'c'] ||
  charsHasSubstr cs ['_', 'd', 'i', 'e'] ||
  charsHasSubstr cs ['_', 's', 'l', 'o', 'w'] ||
  charsHasSubstr cs ['s', 'l', 'o', 'w', '_'] ||
  charsHasSubstr cs ['r', 'e', 'a', 'l', 'l', 'o', 'c'] ||
  charsHasSubstr cs ['e', 'n', 'l', 'a', 'r', 'g', 'e'] ||
  charsHasSubstr cs ['d', 'e', 'a', 'c', 't', 'i', 'v', 'a', 't', 'e', '_',
    'v', 'a', 'r', 'i', 'a', 'b', 'l', 'e'] ||
  charsHasSubstr cs ['t', 'i', 'e', 'r', 's', '_', 'i', 'n', 'i', 't'] ||
  charsHasSubstr cs ['r', 'e', 's', 'c', 'a', 'l', 'e', '_', 's', 'c', 'o', 'r', 'e', 's'] ||
  charsHasSubstr cs ['o', 'v', 'e', 'r', 'f', 'l', 'o', 'w'] ||
  charsHasSubstr cs ['f', 'l', 'u', 's', 'h', '_', 'd', 'e', 'l', 'a', 'y', 'e', 'd'] ||
  charsHasSubstr cs ['d', 'e', 'f', 'r', 'a', 'g', '_', 'v', 'e', 'c', 't', 'o', 'r', 's'] ||
  charsHasSubstr cs ['r', 'e', 'a', 's', 's', 'i', 'g', 'n', '_', 'q', 'u', 'e', 'u', 'e', '_',
    's', 't', 'a', 'm', 'p', 's'] ||
  charsHasSubstr cs ['d', 'e', 'c', 'i', 's', 'i', 'o', 'n', '_', 'r', 'a', 't', 'e', '_',
    'i', 'n', 'i', 't']

/-- Pure kernel-reducible decimal parser on `List Char`. -/
def parseNatChars (acc : Nat) : List Char → Option Nat
  | [] => some acc
  | c :: cs =>
    let d := c.toNat
    if 48 ≤ d && d ≤ 57 then parseNatChars (acc * 10 + (d - 48)) cs
    else none

/-- Parse trailing decimal digits of `s` after prefix `pfx`, returning `0` if not matching. -/
def parseLnameSuffix (pfx s : Sym) : Nat :=
  match stripPrefixChars pfx.toList s.toList with
  | some (c :: cs) => (parseNatChars 0 (c :: cs)).getD 0
  | _ => 0

/-- Compute `1 + max` numeric suffix of existing `Rega.lname fn k` labels in `defined`. -/
def freshLabelBase (fn : Sym) (defined : List Sym) : Nat :=
  let pfx := ".L" ++ fn ++ "."
  let mx := defined.foldl (fun acc l => Nat.max acc (parseLnameSuffix pfx l)) 0
  mx + 1

/-- Raw block parser (accumulating blocks in reverse, with `curLbls` and `curBody` in reverse). -/
def parseBlocksAux {D C : Type} (ops : LayoutOps D C) (defined : List Sym)
    (curLbls : List Sym) (curBody : List D) (acc : List (RawBlock D C)) :
    (xs : List D) → List (RawBlock D C)
  | [] =>
    if curLbls.isEmpty && curBody.isEmpty then acc.reverse
    else
      let nf := match curBody with | d :: _ => ops.isNoFall d | [] => false
      ({ lbls := curLbls.reverse, synLbl? := none, body := curBody.reverse,
         term := .fallthrough nf } :: acc).reverse
  | d :: rest =>
    match ops.labelOf? d with
    | some l =>
      if curBody.isEmpty then
        parseBlocksAux ops defined (l :: curLbls) [] acc rest
      else
        let blk : RawBlock D C :=
          { lbls := curLbls.reverse, synLbl? := none, body := curBody.reverse,
            term := .fallthrough false }
        parseBlocksAux ops defined [l] [] (blk :: acc) rest
    | none =>
      match localJmpOf? ops defined d with
      | some tgt =>
        let blk : RawBlock D C :=
          { lbls := curLbls.reverse, synLbl? := none, body := curBody.reverse,
            term := .jmp tgt }
        parseBlocksAux ops defined [] [] (blk :: acc) rest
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
              parseBlocksAux ops defined [] [] (blk :: acc) rest2
            | none =>
              let blk : RawBlock D C :=
                { lbls := curLbls.reverse, synLbl? := none, body := curBody.reverse,
                  term := .condFall cc tgt }
              parseBlocksAux ops defined [] [] (blk :: acc) (d2 :: rest2)
          | [] =>
            let blk : RawBlock D C :=
              { lbls := curLbls.reverse, synLbl? := none, body := curBody.reverse,
                term := .condFall cc tgt }
            parseBlocksAux ops defined [] [] (blk :: acc) []
        | none =>
          if ops.isNoFall d then
            let blk : RawBlock D C :=
              { lbls := curLbls.reverse, synLbl? := none, body := (d :: curBody).reverse,
                term := .fallthrough true }
            parseBlocksAux ops defined [] [] (blk :: acc) rest
          else
            parseBlocksAux ops defined curLbls (d :: curBody) acc rest

/-- Attach fresh synthetic labels `Rega.lname fn (base + idx)` to unlabeled blocks. -/
def assignSynLabels {D C : Type} (fn : Sym) (base : Nat) :
    Nat → List (RawBlock D C) → List (RawBlock D C)
  | _, [] => []
  | idx, b :: bs =>
    let b' := if b.lbls.isEmpty then { b with synLbl? := some (Rega.lname fn (base + idx)) } else b
    b' :: assignSynLabels fn base (idx + 1) bs

/-- Check that every synthetic label in `bs` is fresh wrt `defined`. -/
def synLabelsFresh {D C : Type} (defined : List Sym) (bs : List (RawBlock D C)) : Bool :=
  bs.all fun b =>
    match b.synLbl? with
    | some s => !defined.contains s
    | none => true

/-- Check that no `.condFall` appears on the final block (it requires a fallthrough block). -/
def blocksTermsValid {D C : Type} (bs : Array (RawBlock D C)) : Bool :=
  let n := bs.size
  (List.range n).all fun i =>
    if h : i < bs.size then
      match bs[i].term with
      | .condFall _ _ => i + 1 < n
      | _ => true
    else true

/-! ## 3. Untrusted Profile-Free Planner (Dominators, Natural Loops, Pettis-Hansen Chains) -/

/-- Structural range fold (`start, start+1, ..., start+count-1`) that reduces cleanly in the
Lean kernel and compiles to a tight tail loop in native code. -/
def foldRange {α : Type} (start : Nat) : Nat → α → (Nat → α → α) → α
  | 0, acc, _ => acc
  | count + 1, acc, f => foldRange (start + 1) count (f start acc) f

/-- Fuel-bounded worklist loop (structural on `fuel`). -/
def foldWork {α β : Type} : Nat → List α → β → (α → List α → β → List α × β) → β
  | 0, _, acc, _ => acc
  | _, [], acc, _ => acc
  | fuel + 1, u :: rest, acc, step =>
    let (work', acc') := step u rest acc
    foldWork fuel work' acc' step

/-- Structural fixed-point iterator stopping early as soon as `changed = false`. -/
def fixIter {α : Type} : Nat → α → (α → α × Bool) → α
  | 0, acc, _ => acc
  | fuel + 1, acc, step =>
    let (acc', changed) := step acc
    if changed then fixIter fuel acc' step else acc'

/-- Structural merge of two sorted lists (total fuel = `xs.length + ys.length`). -/
def mergeSorted {α : Type} (lt : α → α → Bool) : Nat → List α → List α → List α
  | 0, xs, ys => xs ++ ys
  | _, [], ys => ys
  | _, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if lt x y then x :: mergeSorted lt fuel xs (y :: ys)
    else y :: mergeSorted lt fuel (x :: xs) ys

/-- Bottom-up merge-sort pass combining adjacent sorted runs. -/
def mergeRunsPass {α : Type} (lt : α → α → Bool) : List (List α) → List (List α)
  | [] => []
  | [r] => [r]
  | r1 :: r2 :: rest =>
    mergeSorted lt (r1.length + r2.length) r1 r2 :: mergeRunsPass lt rest

/-- Fuel-bounded bottom-up merge sort (`O(n log n)` native, 100% kernel-reducible). -/
def mergeRunsLoop {α : Type} (lt : α → α → Bool) : Nat → List (List α) → List α
  | _, [] => []
  | _, [r] => r
  | 0, r :: _ => r
  | fuel + 1, rs => mergeRunsLoop lt fuel (mergeRunsPass lt rs)

def mergeSort {α : Type} (lt : α → α → Bool) (xs : List α) : List α :=
  mergeRunsLoop lt (xs.length + 1) (xs.map fun x => [x])

/-- Kernel-reducible block set represented as a `Nat` bitmask (native GMP ops in kernel). -/
abbrev BlockMask := Nat

def inBitMask (bm : BlockMask) (b : Nat) : Bool :=
  ((bm >>> b) &&& 1) == 1

def maskSet (bm : BlockMask) (b : Nat) : BlockMask :=
  bm ||| (1 <<< b)

def maskAnd (a b : BlockMask) : BlockMask :=
  a &&& b

def maskEq (a b : BlockMask) : Bool :=
  a == b

def maskPopcount (n : Nat) (bm : BlockMask) : Nat :=
  foldRange 0 n 0 fun i cnt => if inBitMask bm i then cnt + 1 else cnt

/-- Build label-to-block-ID lookup table. -/
def buildLabelMap {D C : Type} (bs : Array (RawBlock D C)) : List (Sym × Nat) :=
  foldRange 0 bs.size [] fun i pairs =>
    bs[i]!.allLbls.foldl (fun acc l => (l, i) :: acc) pairs

def lookupBid (lmap : List (Sym × Nat)) (l : Sym) : Option Nat :=
  match lmap.find? (fun p => p.1 == l) with
  | some (_, i) => some i
  | none => none

/-- Compute CFG successor and predecessor arrays over block interval `[start, start + count)`. -/
def cfgRange {D C : Type} (bs : Array (RawBlock D C)) (lmap : List (Sym × Nat))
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

/-- Compute CFG successor and predecessor arrays for `bs`. -/
def buildCfg {D C : Type} (bs : Array (RawBlock D C)) (lmap : List (Sym × Nat)) :
    Array (List Nat) × Array (List Nat) :=
  let n := bs.size
  cfgRange bs lmap 0 n (Array.replicate n [], Array.replicate n [])

/-- BFS reachability mask from block `0`. -/
def computeReachMask (n : Nat) (succs : Array (List Nat)) : BlockMask :=
  let init : BlockMask := maskSet 0 0
  foldWork (n * 2 + 2) [0] init fun u rest reach =>
    succs[u]!.foldl (fun (wk, r) v =>
      if v < n && !inBitMask r v then (v :: wk, maskSet r v) else (wk, r)) (rest, reach)

/-- One interval `[start, start + count)` of a single `computeDoms` fixed-point round. -/
def domsRange (reach : BlockMask) (preds : Array (List Nat))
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

/-- Iterative dominators (`inBitMask dom[u]! h = true` iff `h` dominates `u`). -/
def computeDoms (n : Nat) (reach : BlockMask) (preds : Array (List Nat)) : Array BlockMask :=
  let dom0 : Array BlockMask :=
    let base := Array.replicate n reach
    if n > 0 then base.set! 0 (maskSet 0 0) else base
  fixIter (n + 2) dom0 fun dom => domsRange reach preds 1 (n - 1) (dom, false)

/-- One interval `[start, start + count)` of `computeLoops`'s natural-loop header sweep. -/
def loopsHdrRange (n : Nat) (reach : BlockMask) (succs preds : Array (List Nat))
    (dom : Array BlockMask) (start count : Nat) (init : Array BlockMask × BlockMask) :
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
                  if p < n && inBitMask reach p && !inBitMask b p then (p :: wk, maskSet b p)
                  else (wk, b)) (rest, bm)
            else bm0
          (hm1.set! h bm1, ih2)
        else (hm1, ih1)) (hm, ih)
    else (hm, ih)

/-- Popcount + sort stage of `computeLoops`. -/
def loopsSorted (n : Nat) (hdrMask : Array BlockMask) (isHdr : BlockMask) :
    List (Nat × Nat × BlockMask) :=
  let loops : List (Nat × Nat × BlockMask) :=
    foldRange 0 n [] fun h acc =>
      if inBitMask isHdr h then (maskPopcount n hdrMask[h]!, h, hdrMask[h]!) :: acc else acc
  mergeSort (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1 < b.2.1)) loops

/-- One interval `[start, start + count)` of `computeLoops`'s inner depth/header update. -/
def loopsDepthRange (h : Nat) (bmask : BlockMask)
    (start count : Nat) (init : Array Nat × Array Int) : Array Nat × Array Int :=
  foldRange start count init fun b (ld1, ih1) =>
    if inBitMask bmask b then
      let ld2 := ld1.set! b (ld1[b]! + 1)
      let ih2 := if ih1[b]! == -1 then ih1.set! b (Int.ofNat h) else ih1
      (ld2, ih2)
    else (ld1, ih1)

/-- Natural loop bodies (`hdrMask[h]`), per-block `loopDepth`, and `innerHdr` (`-1` if none). -/
def computeLoops (n : Nat) (reach : BlockMask) (succs preds : Array (List Nat))
    (dom : Array BlockMask) : Array BlockMask × Array Nat × Array Int :=
  let (hdrMask, isHdr) :=
    loopsHdrRange n reach succs preds dom 0 n (Array.replicate n (0 : BlockMask), (0 : BlockMask))
  let sortedLoops := loopsSorted n hdrMask isHdr
  let (loopDepth, innerHdr) :=
    sortedLoops.foldl (fun acc (_, h, bmask) => loopsDepthRange h bmask 0 n acc)
      (Array.replicate n 0, Array.replicate n (-1))
  (hdrMask, loopDepth, innerHdr)

/-- Check if block `b` ends in a call instruction. -/
def blockEndsInCall {D C : Type} (ops : LayoutOps D C) (b : RawBlock D C) : Bool :=
  match b.body.getLast? with
  | some d => ops.isCall d
  | none => false

/-- Check if block `b` has a non-fallthrough ending (`ret`/`exitJmp`). -/
def blockIsNoFall {D C : Type} (b : RawBlock D C) : Bool :=
  match b.term with
  | .fallthrough true => true
  | _ => false

/-- Weighted candidate edge for Pettis-Hansen bottom-up chain merging. -/
structure WeightedEdge where
  prio : Int
  u : Nat
  v : Nat

/-- Collect members of chain starting at `cid`. -/
def collectChainMembers (n : Nat) (chainNext : Array Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | fuel + 1, cur, acc =>
    let acc' := cur :: acc
    let nxt := chainNext[cur]!
    if nxt ≥ n then acc'.reverse
    else collectChainMembers n chainNext fuel nxt acc'

/-- Update `chainHead` to `cu` along the chain starting at `cur`. -/
def updateChainHeads (n : Nat) (chainNext : Array Nat) (cu : Nat) :
    Nat → Nat → Array Nat → Array Nat
  | 0, _, ch => ch
  | fuel + 1, cur, ch =>
    let ch' := ch.set! cur cu
    let nxt := chainNext[cur]!
    if nxt ≥ n then ch'
    else updateChainHeads n chainNext cu fuel nxt ch'

/-- Pure first-order arm hotness rank for choosing the 1-branch `jcc` target when neither
successor of a conditional terminator is immediately adjacent in `order`. -/
def brHotRank (n : Nat) (dom hdrMask : Array BlockMask) (loopDepth : Array Nat)
    (innerHdr : Array Int) (isColdAny : BlockMask) (u v : Nat) : Nat :=
  let hu := innerHdr[u]!
  let inL : Nat := if hu ≥ 0 && inBitMask hdrMask[hu.toNat]! v then 1 else 0
  let back : Nat := if v < n && inBitMask dom[u]! v then 1 else 0
  let notC : Nat := if inBitMask isColdAny v then 0 else 1
  inL * 10000 + back * 1000 + notC * 100 + loopDepth[v]!

/-- First-order check whether block `u` (followed in `order` by `nxt?`) should invert its
2-instruction conditional terminator (`jcc cold; jmp hot` -> `jncc hot; jmp cold`). -/
def shouldFlipBlock {D C : Type} (bs : Array (RawBlock D C)) (lmap : List (Sym × Nat))
    (dom hdrMask : Array BlockMask) (loopDepth : Array Nat) (innerHdr : Array Int)
    (isColdAny : BlockMask) (u : Nat) (nxt? : Option Nat) : Bool :=
  let n := bs.size
  match bs[u]!.term with
  | .condFall _ tgt =>
    let fv := u + 1
    if fv < n && nxt? != some fv then
      match lookupBid lmap tgt with
      | some tv =>
        nxt? != some tv &&
          brHotRank n dom hdrMask loopDepth innerHdr isColdAny u fv >
          brHotRank n dom hdrMask loopDepth innerHdr isColdAny u tv
      | none => false
    else false
  | .condJmp _ tgt fall =>
    let adj :=
      match nxt? with
      | some nxt =>
        if h : nxt < bs.size then
          let nl := bs[nxt].allLbls
          nl.contains fall || nl.contains tgt
        else false
      | none => false
    if adj then false
    else
      match lookupBid lmap tgt, lookupBid lmap fall with
      | some tv, some fv =>
        brHotRank n dom hdrMask loopDepth innerHdr isColdAny u fv >
        brHotRank n dom hdrMask loopDepth innerHdr isColdAny u tv
      | _, _ => false
  | _ => false

/-- First-order kernel-fast scan computing the per-block polarity-flip bitmask along `order`. -/
def computeFlipMask {D C : Type} (bs : Array (RawBlock D C)) (lmap : List (Sym × Nat))
    (dom hdrMask : Array BlockMask) (loopDepth : Array Nat) (innerHdr : Array Int)
    (isColdAny : BlockMask) : List Nat → BlockMask → BlockMask
  | [], acc => acc
  | [u], acc =>
    if shouldFlipBlock bs lmap dom hdrMask loopDepth innerHdr isColdAny u none then
      maskSet acc u
    else acc
  | u :: nxt :: rest, acc =>
    let acc' :=
      if shouldFlipBlock bs lmap dom hdrMask loopDepth innerHdr isColdAny u (some nxt) then
        maskSet acc u
      else acc
    computeFlipMask bs lmap dom hdrMask loopDepth innerHdr isColdAny (nxt :: rest) acc'

/-- Stage 1 of `planOrder`: static non-fallthrough and cold-call fixed-point block mask. -/
def planCold {D C : Type} (ops : LayoutOps D C) (bs : Array (RawBlock D C))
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
        if !ss.isEmpty && ss.all (fun s => s < n && inBitMask c1 s) then (maskSet c1 i, true)
        else (c1, ch)
      else (c1, ch)

/-- Collect candidate Pettis-Hansen edges over block interval `[start, start + count)`. -/
def planEdgesRange {D C : Type} (ops : LayoutOps D C) (bs : Array (RawBlock D C))
    (lmap : List (Sym × Nat)) (succs preds : Array (List Nat))
    (dom hdrMask : Array BlockMask) (loopDepth : Array Nat) (innerHdr : Array Int)
    (isColdAny : BlockMask) (start count : Nat) (acc : List WeightedEdge) : List WeightedEdge :=
  let n := bs.size
  let lastMustStayLast : Bool :=
    match bs[n - 1]!.term with | .fallthrough false => true | _ => false
  let isBackEdge (u v : Nat) : Bool := v < n && inBitMask dom[u]! v
  let staysInLoop (u v : Nat) : Bool :=
    let hu := innerHdr[u]!; if hu ≥ 0 then inBitMask hdrMask[hu.toNat]! v else true
  let leadsToDeeper (u v : Nat) : Bool :=
    if loopDepth[v]! > loopDepth[u]! then true
    else if !inBitMask isColdAny v && loopDepth[v]! == loopDepth[u]! then
      match succs[v]! with | [w] => w < n && loopDepth[w]! > loopDepth[u]! | _ => false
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
    tier * 1000000 + d * 10000 + sameL * 2000 + uncond * 500 + deeper * 200 + hot * 40 + oft * 10
  let isLatchOnly (bm : BlockMask) (v : Nat) : Bool :=
    inBitMask bm v &&
      let bv := bs[v]!; bv.body.length ≤ 2 && !bv.body.any ops.isCall &&
        let ss := succs[v]!
        !ss.isEmpty && ss.any (fun w => isBackEdge v w) &&
          ss.all (fun w => isBackEdge v w || !inBitMask bm w)
  let isContinueHop (bm : BlockMask) (v : Nat) : Bool :=
    inBitMask bm v &&
      let bv := bs[v]!; bv.body.length ≤ 2 && !bv.body.any ops.hasMem && !bv.body.any ops.isCall &&
        match succs[v]! with | [w] => w < n && isLatchOnly bm w | _ => false
  let isTinyOuterScanFastLatch (hu : Int) (bm : BlockMask) (u v : Nat) : Bool :=
    hu ≥ 0 && u == hu.toNat && preds[v]!.length == 1 &&
      bs[u]!.body.length + bs[v]!.body.length ≤ 6 && isLatchOnly bm v &&
      (succs[u]!).any fun s => s < n && s != v &&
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
        else if isContinueHop bm v then 1 else 2
      else 2
    inL * 1000 + notC * 200 + deeper * 50 + nonLatch * 20 + (if origFt then 1 else 0)
  let addCond (u : Nat) (t? f? : Option Nat) (ftOrig : Bool) (acc : List WeightedEdge) :=
    let candT := match t? with | some v => v != 0 && v != u && !isBackEdge u v | none => false
    let candF :=
      match f? with | some v => v != 0 && v != u && t? != some v && !isBackEdge u v | none => false
    match t?, f? with
    | some tv, some fv =>
      if candT && candF then
        let st := armHotScore u tv false; let sf := armHotScore u fv ftOrig
        { prio := scoreEdge u fv false (sf ≥ st) ftOrig, u, v := fv } ::
        { prio := scoreEdge u tv false (st > sf) false, u, v := tv } :: acc
      else if candT then { prio := scoreEdge u tv false true false, u, v := tv } :: acc
      else if candF then { prio := scoreEdge u fv false true ftOrig, u, v := fv } :: acc
      else acc
    | some tv, none =>
      if candT then { prio := scoreEdge u tv false true false, u, v := tv } :: acc else acc
    | none, some fv =>
      if candF then { prio := scoreEdge u fv false true ftOrig, u, v := fv } :: acc else acc
    | none, none => acc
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
        addCond u (lookupBid lmap tgt) (if u + 1 < n then some (u + 1) else none) true acc
      | .condJmp _ tgt fall =>
        addCond u (lookupBid lmap tgt) (lookupBid lmap fall) false acc

/-- Stage 2 of `planOrder`: scored CFG candidate edges sorted by Pettis-Hansen priority. -/
def planEdges {D C : Type} (ops : LayoutOps D C) (bs : Array (RawBlock D C))
    (lmap : List (Sym × Nat)) (succs preds : Array (List Nat))
    (dom hdrMask : Array BlockMask) (loopDepth : Array Nat) (innerHdr : Array Int)
    (isColdAny : BlockMask) : List WeightedEdge :=
  let edges := planEdgesRange ops bs lmap succs preds dom hdrMask loopDepth innerHdr isColdAny
    0 bs.size []
  mergeSort (fun a b =>
    a.prio > b.prio || (a.prio == b.prio && (a.u < b.u || (a.u == b.u && a.v < b.v))))
    edges.reverse

/-- Fold a slice of `WeightedEdge`s into the bottom-up chain-merge state `st`. -/
def planChainMergeSlice {D C : Type} (bs : Array (RawBlock D C))
    (preds : Array (List Nat)) (dom hdrMask : Array BlockMask)
    (loopDepth : Array Nat) (innerHdr : Array Int) (isColdAny : BlockMask)
    (st : Array Nat × Array Nat × Array Nat × BlockMask)
    (edges : List WeightedEdge) : Array Nat × Array Nat × Array Nat × BlockMask :=
  let n := bs.size
  let lastMustStayLast : Bool :=
    match bs[n - 1]!.term with | .fallthrough false => true | _ => false
  let isBackEdge (u v : Nat) : Bool := v < n && inBitMask dom[u]! v
  let staysInLoop (u v : Nat) : Bool :=
    let hu := innerHdr[u]!; if hu ≥ 0 then inBitMask hdrMask[hu.toNat]! v else true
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
        (updateChainHeads n cn' cu n cv ch, ct', cn', mh')
    else (ch, ct, cn, mh)) st

/-- Stage 3 of `planOrder`: greedy bottom-up chain merging over sorted candidate edges. -/
def planChainMerge {D C : Type} (bs : Array (RawBlock D C))
    (preds : Array (List Nat)) (dom hdrMask : Array BlockMask)
    (loopDepth : Array Nat) (innerHdr : Array Int) (isColdAny : BlockMask)
    (sortedEdges : List WeightedEdge) : Array Nat × Array Nat × Array Nat × BlockMask :=
  let n := bs.size
  let initIds : Array Nat := (List.range n).toArray
  planChainMergeSlice bs preds dom hdrMask loopDepth innerHdr isColdAny
    (initIds, initIds, Array.replicate n n, (0 : BlockMask)) sortedEdges

/-- Fold a slice of chain heads `cids` into the chain predecessor mask state `st`. -/
def planChainPredsSlice {D C : Type} (bs : Array (RawBlock D C))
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

/-- Stage 4 of `planOrder`: chain-level cold/ret masks and predecessor bitmasks. -/
def planChainPreds {D C : Type} (bs : Array (RawBlock D C))
    (succs : Array (List Nat)) (dom : Array BlockMask) (isColdAny : BlockMask)
    (chainHead chainNext : Array Nat) (mergedHeads : BlockMask) :
    List Nat × BlockMask × BlockMask × Array BlockMask × Array BlockMask :=
  let n := bs.size
  let chainHeads : List Nat :=
    (foldRange 0 n [] fun i acc => if !inBitMask mergedHeads i then i :: acc else acc).reverse
  let (chainIsCold, chainIsRet, chainPreds, chainWarmFwdPreds) :=
    planChainPredsSlice bs succs dom isColdAny chainHead chainNext
      ((0 : BlockMask), (0 : BlockMask),
       Array.replicate n (0 : BlockMask), Array.replicate n (0 : BlockMask)) chainHeads
  (chainHeads, chainIsCold, chainIsRet, chainPreds, chainWarmFwdPreds)

/-- Advance greedy chain linearization by `count` steps starting at `start`. -/
def planPickRange {D C : Type} (bs : Array (RawBlock D C)) (succs : Array (List Nat))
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
        pickMin (tailSuccCs.filter fun cw => !inBitMask chainIsCold cw && allWarmFwdPredsPlaced cw)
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

/-- Stage 5 of `planOrder`: loop-contiguous topological chain linearization. -/
def planPick {D C : Type} (bs : Array (RawBlock D C)) (succs : Array (List Nat))
    (hdrMask : Array BlockMask) (innerHdr : Array Int)
    (chainHead chainTail chainNext : Array Nat) (chainHeads : List Nat)
    (chainIsCold chainIsRet : BlockMask) (chainPreds chainWarmFwdPreds : Array BlockMask) :
    List Nat :=
  let (orderedC, _) := planPickRange bs succs hdrMask innerHdr chainHead chainTail chainHeads
    chainIsCold chainIsRet chainPreds chainWarmFwdPreds 1 (chainHeads.length - 1) ([0], maskSet 0 0)
  orderedC.reverse.flatMap fun cid => collectChainMembers bs.size chainNext bs.size cid []

/-- Untrusted profile-free Pettis-Hansen chain planner producing a permutation of `0..n-1`
together with a per-block bitmask `flipMask` requesting branch-polarity inversion
(`jcc cold_exit; jmp hot_backedge` -> `jncc hot_backedge; jmp cold_exit`) when neither
successor of a conditional terminator is immediately adjacent in the emitted layout. -/
def planOrderAndFlips {D C : Type} (ops : LayoutOps D C) (bs : Array (RawBlock D C)) :
    List Nat × BlockMask :=
  let n := bs.size
  if n ≤ 2 then
    (List.range n, 0)
  else
    let lmap := buildLabelMap bs
    let (succs, preds) := buildCfg bs lmap
    let reach := computeReachMask n succs
    let dom := computeDoms n reach preds
    let (hdrMask, loopDepth, innerHdr) := computeLoops n reach succs preds dom
    let cold := planCold ops bs succs loopDepth
    let sortedEdges := planEdges ops bs lmap succs preds dom hdrMask loopDepth innerHdr cold
    let (chainHead, chainTail, chainNext, mergedHeads) :=
      planChainMerge bs preds dom hdrMask loopDepth innerHdr cold sortedEdges
    let (chainHeads, chainIsCold, chainIsRet, chainPreds, chainWarmFwdPreds) :=
      planChainPreds bs succs dom cold chainHead chainNext mergedHeads
    let order := planPick bs succs hdrMask innerHdr chainHead chainTail chainNext chainHeads
      chainIsCold chainIsRet chainPreds chainWarmFwdPreds
    let flipMask := computeFlipMask bs lmap dom hdrMask loopDepth innerHdr cold order 0
    (order, flipMask)

/-- Untrusted profile-free Pettis-Hansen chain planner producing a permutation of `0..n-1`. -/
def planOrder {D C : Type} (ops : LayoutOps D C) (bs : Array (RawBlock D C)) : List Nat :=
  (planOrderAndFlips ops bs).1

/-! ## 4. Verified Permutation Checker & Emitter -/

/-- Check that `order` is a permutation of `0..n-1` (length `n`, all `< n`, no duplicates). -/
def isPermAux (n : Nat) : List Nat → Array Bool → Bool
  | [], _ => true
  | i :: rest, seen =>
    if h : i < seen.size then
      if seen[i] then false
      else isPermAux n rest (seen.set i true)
    else false

/-- Check `order` is a valid block permutation fixing `0` first and preserving `call`/tail
invariants. -/
def checkPermAux {D C : Type} (ops : LayoutOps D C) (bs : Array (RawBlock D C)) :
    List Nat → Bool
  | [] => true
  | bid :: rest =>
    if h : bid < bs.size then
      let b := bs[bid]
      let okCur :=
        match b.term with
        | .fallthrough false =>
          if bid + 1 < bs.size then
            if blockEndsInCall ops b then rest.head? == some (bid + 1) else true
          else
            rest.isEmpty
        | .fallthrough true => true
        | .jmp _ => true
        | .condFall _ _ => bid + 1 < bs.size
        | .condJmp _ _ _ => true
      okCur && checkPermAux ops bs rest
    else false

def checkPerm {D C : Type} (ops : LayoutOps D C) (bs : Array (RawBlock D C))
    (order : List Nat) : Bool :=
  order.length == bs.size &&
  order.head? == some 0 &&
  isPermAux bs.size order (Array.replicate bs.size false) &&
  checkPermAux ops bs order

/-- Emit the rewritten terminator directives (and any referenced label targets) for block `bid`
given the labels `nextLbls` of the immediately following block in `order`. When neither successor
of a conditional branch is immediately adjacent and `flipMask` has bit `bid` set, invert polarity
(`mkCond (negCond cc) fall; mkJmp tgt`) so hot backedges/warm arms take 1 branch instead of 2. -/
def emitTermWithRefs {D C : Type} (ops : LayoutOps D C) (bs : Array (RawBlock D C))
    (bid : Nat) (nextLbls : List Sym) (flipMask : BlockMask := 0) : List D × List Sym :=
  if h : bid < bs.size then
    let b := bs[bid]
    match b.term with
    | .fallthrough true => ([], [])
    | .fallthrough false =>
      if h2 : bid + 1 < bs.size then
        let fl := bs[bid + 1].idLbl
        if nextLbls.contains fl then ([], [])
        else ([ops.mkJmp fl], [fl])
      else ([], [])
    | .jmp tgt =>
      if nextLbls.contains tgt then ([], [])
      else ([ops.mkJmp tgt], [tgt])
    | .condFall cc tgt =>
      if h2 : bid + 1 < bs.size then
        let fl := bs[bid + 1].idLbl
        if nextLbls.contains fl then ([ops.mkCond cc tgt], [tgt])
        else if nextLbls.contains tgt then ([ops.mkCond (ops.negCond cc) fl], [fl])
        else if flipMask != 0 && inBitMask flipMask bid then
          ([ops.mkCond (ops.negCond cc) fl, ops.mkJmp tgt], [fl, tgt])
        else ([ops.mkCond cc tgt, ops.mkJmp fl], [tgt, fl])
      else ([ops.mkCond cc tgt], [tgt])
    | .condJmp cc tgt fall =>
      if nextLbls.contains fall then ([ops.mkCond cc tgt], [tgt])
      else if nextLbls.contains tgt then ([ops.mkCond (ops.negCond cc) fall], [fall])
      else if flipMask != 0 && inBitMask flipMask bid then
        ([ops.mkCond (ops.negCond cc) fall, ops.mkJmp tgt], [fall, tgt])
      else ([ops.mkCond cc tgt, ops.mkJmp fall], [tgt, fall])
  else ([], [])

/-- Compute `(emittedTerm, referencedLabels)` for every block in `order`. -/
def collectTerms {D C : Type} (ops : LayoutOps D C) (bs : Array (RawBlock D C))
    (flipMask : BlockMask := 0) :
    List Nat → List (Nat × List D) × List Sym
  | [] => ([], [])
  | [bid] =>
    let (td, refs) := emitTermWithRefs ops bs bid [] flipMask
    ([(bid, td)], refs)
  | bid :: nxt :: rest =>
    let nextLbls := if h : nxt < bs.size then bs[nxt].allLbls else []
    let (td, refs) := emitTermWithRefs ops bs bid nextLbls flipMask
    let (tailTerms, tailRefs) := collectTerms ops bs flipMask (nxt :: rest)
    ((bid, td) :: tailTerms, refs ++ tailRefs)

/-- Emit directives for one placed block `(bid, termDirs)` given the set of referenced targets. -/
def emitOneBlock {D C : Type} (ops : LayoutOps D C) (bs : Array (RawBlock D C))
    (usedRefs : List Sym) (bid : Nat) (termDirs : List D) : List D :=
  if h : bid < bs.size then
    let b := bs[bid]
    let synDirs :=
      match b.synLbl? with
      | some s => if usedRefs.contains s then [ops.mkLabel s] else []
      | none => []
    b.lbls.map ops.mkLabel ++ synDirs ++ b.body ++ termDirs
  else []

/-- Structural `Decidable` equality on `List D` given `decEq : DecidableEq D`. -/
def decEqList {D : Type} (decEq : DecidableEq D) : (xs ys : List D) → Decidable (xs = ys)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse fun h => by cases h
  | _ :: _, [] => isFalse fun h => by cases h
  | x :: xs, y :: ys =>
    match decEq x y, decEqList decEq xs ys with
    | isTrue hxy, isTrue hxs => isTrue (by rw [hxy, hxs])
    | isFalse hxy, _ => isFalse fun h => by injection h with h1 _; exact hxy h1
    | _, isFalse hxs => isFalse fun h => by injection h with _ h2; exact hxs h2

/-- Pure `Bool` equality on `List D` backed by `decEqList`. -/
def dirListEq {D : Type} (decEq : DecidableEq D) (xs ys : List D) : Bool :=
  match decEqList decEq xs ys with
  | isTrue _ => true
  | isFalse _ => false

/-- Build `nextArr[u] = v` for adjacent `u :: v :: _` in `ord` (`n` if none). -/
def buildNextInOrder (n : Nat) : List Nat → Array Nat → Array Nat
  | u :: v :: rest, arr =>
    let arr' := if h : u < arr.size then arr.set u v else arr
    buildNextInOrder n (v :: rest) arr'
  | _, arr => arr

/-- Check whether two blocks in the same target bucket have identical straightline bodies
(and identical literal `.jmp` target whenever the body ends in a call). -/
def blocksCanShareRep {D C : Type} (ops : LayoutOps D C) (decEq : DecidableEq D)
    (bs : Array (RawBlock D C)) (b1 b2 : Nat) : Bool :=
  if h : b1 < bs.size ∧ b2 < bs.size then
    let blk1 := bs[b1]
    let blk2 := bs[b2]
    blk1.body.length == blk2.body.length &&
    dirListEq decEq blk1.body blk2.body &&
    if blockEndsInCall ops blk1 then
      match blk1.term, blk2.term with
      | .jmp t1, .jmp t2 => t1 == t2
      | .fallthrough true, .fallthrough true => true
      | _, _ => false
    else true
  else false

/-- Partition a single target bucket (ordered as in `curKept`) into equivalence classes of
size `≥ 2`. -/
def groupBucketClasses {D C : Type} (ops : LayoutOps D C) (decEq : DecidableEq D)
    (bs : Array (RawBlock D C)) :
    Nat → List Nat → List (List Nat) → List (List Nat)
  | 0, _, classes => classes
  | _, [], classes => classes
  | fuel + 1, b :: rest, classes =>
    let (same, diff) := rest.partition (blocksCanShareRep ops decEq bs b)
    let classes' := if same.isEmpty then classes else (b :: same) :: classes
    groupBucketClasses ops decEq bs fuel diff classes'

/-- Select canonical kept representative for equivalence class `cls`:
1. Any call-continuation block (`isCallContArr[b] = true`, which cannot be dropped);
2. Any self-target block (`b == key`);
3. Any block already placed immediately before `key` (`nextInKept[b] == key`, eliding `jmp`);
4. Otherwise the first block in `cls`. -/
def pickClassCanon (isCallContArr : Array Bool) (nextInKept : Array Nat)
    (n key : Nat) (cls : List Nat) : Nat :=
  match cls.find? (fun b => isCallContArr[b]?.getD false) with
  | some c => c
  | none =>
    if key < n then
      match cls.find? (fun b => b == key) with
      | some c => c
      | none =>
        match cls.find? (fun b => nextInKept[b]?.getD n == key) with
        | some c => c
        | none => cls.headD 0
    else cls.headD 0

/-- Group `curKept` blocks by canonical target bucket `0..n` in reverse order. -/
def dedupBuckets (n : Nat) (tgtHint curRep : Array Nat) (curKept : List Nat) : Array (List Nat) :=
  curKept.foldl (fun acc bid =>
    if bid == 0 then acc
    else
      let rt := tgtHint[bid]?.getD (n + 1)
      if rt ≤ n then
        let key := if rt < n then curRep[rt]?.getD rt else n
        if hk : key < acc.size then acc.set key (bid :: acc[key]) else acc
      else acc) (Array.replicate (n + 1) [])

/-- Process target buckets `[start, start + count)` in one deduplication round. -/
def dedupStepRange {D C : Type} (ops : LayoutOps D C) (decEq : DecidableEq D)
    (bs : Array (RawBlock D C)) (isCallContArr : Array Bool) (nextInKept : Array Nat)
    (bucketsRev : Array (List Nat)) (start count : Nat)
    (init : Array Nat × Bool) : Array Nat × Bool :=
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

/-- Execute one target-bucketed tail-block deduplication round over `(curRep, curKept)`. -/
def dedupRound {D C : Type} (ops : LayoutOps D C) (decEq : DecidableEq D)
    (bs : Array (RawBlock D C)) (isCallContArr : Array Bool) (tgtHint : Array Nat)
    (curRep : Array Nat) (curKept : List Nat) : Array Nat × List Nat × Bool :=
  let n := bs.size
  let nextInKept := buildNextInOrder n curKept (Array.replicate n n)
  let bucketsRev := dedupBuckets n tgtHint curRep curKept
  let (stepRep, changed) :=
    dedupStepRange ops decEq bs isCallContArr nextInKept bucketsRev 0 (n + 1)
      ((List.range n).toArray, false)
  if !changed then (curRep, curKept, false)
  else
    let newRep : Array Nat := Array.ofFn fun (i : Fin n) =>
      let r1 := curRep[i.1]?.getD i.1
      stepRep[r1]?.getD r1
    let newKept := curKept.filter fun b => newRep[b]?.getD b == b
    (newRep, newKept, true)

/-- List of canonical representatives (`rep[i] == i`) in `0..n-1`. -/
def canonRepsList (n : Nat) (rep : Array Nat) : List Nat :=
  (List.range n).filter fun i => if hr : i < rep.size then rep[i] == i else false

/-- Check `keptOrder` has no duplicates and every element `< n` satisfies `rep[i] == i`. -/
def isKeptPermAux (n : Nat) (rep : Array Nat) : List Nat → Array Bool → Bool
  | [], _ => true
  | i :: rest, seen =>
    if h : i < seen.size then
      if seen[i] || !(if hr : i < rep.size then rep[i] == i else false) then false
      else isKeptPermAux n rep rest (seen.set i true)
    else false

/-- Verified `O(1)` unconditional target-block resolver using `tgtHint`. -/
def verifiedUncondTarget? {D C : Type} (ops : LayoutOps D C) (bs : Array (RawBlock D C))
    (tgtHint : Array Nat) (bid : Nat) : Option Nat :=
  if h : bid < bs.size then
    let b := bs[bid]
    if blockEndsInCall ops b then none
    else
      match b.term with
      | .jmp tgt =>
        if hh : bid < tgtHint.size then
          let t := tgtHint[bid]
          if ht : t < bs.size then
            if bs[t].allLbls.contains tgt then some t else none
          else none
        else none
      | .fallthrough false =>
        if bid + 1 < bs.size then some (bid + 1) else none
      | _ => none
  else none

/-- Check that `rep[bid]` is a valid canonical representative for `bid`. -/
def checkOneRep {D C : Type} (ops : LayoutOps D C) (decEq : DecidableEq D)
    (bs : Array (RawBlock D C)) (rep tgtHint : Array Nat) (bid : Nat) : Bool :=
  if h : bid < bs.size ∧ bid < rep.size then
    let c := rep[bid]
    if hc : c < bs.size ∧ c < rep.size then
      if rep[c] != c then false
      else if bid == c then true
      else
        0 < bid &&
        0 < c &&
        !bs[bid].body.isEmpty &&
        dirListEq decEq bs[bid].body bs[c].body &&
        match bs[bid].term, bs[c].term with
        | .fallthrough true, .fallthrough true => true
        | .jmp t1, .jmp t2 =>
          if t1 == t2 then true
          else
            match verifiedUncondTarget? ops bs tgtHint bid,
                  verifiedUncondTarget? ops bs tgtHint c with
            | some tb, some tc =>
              if htb : tb < rep.size then
                if htc : tc < rep.size then rep[tb] == rep[tc] else false
              else false
            | _, _ => false
        | _, _ =>
          match verifiedUncondTarget? ops bs tgtHint bid,
                verifiedUncondTarget? ops bs tgtHint c with
          | some tb, some tc =>
            if htb : tb < rep.size then
              if htc : tc < rep.size then rep[tb] == rep[tc] else false
            else false
          | _, _ => false
    else false
  else false

/-- Validate deduplicated `(rep, keptOrder)` against `bs` and `tgtHint` in `O(n)`. -/
def checkDedup {D C : Type} (ops : LayoutOps D C) (decEq : DecidableEq D)
    (bs : Array (RawBlock D C)) (rep tgtHint : Array Nat) (keptOrder : List Nat) : Bool :=
  let n := bs.size
  rep.size == n &&
  tgtHint.size == n &&
  keptOrder.head? == some 0 &&
  keptOrder.length == (canonRepsList n rep).length &&
  isKeptPermAux n rep keptOrder (Array.replicate n false) &&
  checkPermAux ops bs keptOrder &&
  (List.range n).all (checkOneRep ops decEq bs rep tgtHint)

/-- Per-block call-continuation predicate used by `tryPlanDedup`. -/
def isCallContAt {D C : Type} (ops : LayoutOps D C) (bs : Array (RawBlock D C))
    (i : Fin bs.size) : Bool :=
  let bid := i.1
  if _ : 0 < bid then
    let prev := bs[bid - 1]'(by omega)
    match prev.term with
    | .fallthrough false => blockEndsInCall ops prev
    | _ => false
  else false

/-- Per-block unconditional target hint (`0..n`, or `n + 1` if ineligible) for `tryPlanDedup`. -/
def tgtHintAt {D C : Type} (ops : LayoutOps D C) (bs : Array (RawBlock D C))
    (lmap : List (Sym × Nat)) (i : Fin bs.size) : Nat :=
  let n := bs.size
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

/-- Run up to `3` rounds of tail-block & copy-trampoline deduplication and validate via
`checkDedup`. Returns `none` when no duplicate blocks exist or `ops.dirDecEq? = none`. -/
def tryPlanDedup {D C : Type} (ops : LayoutOps D C) (bs : Array (RawBlock D C))
    (order : List Nat) : Option (Array Nat × List Nat) :=
  match ops.dirDecEq? with
  | none => none
  | some decEq =>
    let n := bs.size
    if n ≤ 2 then none
    else
      let lmap := buildLabelMap bs
      let isCallContArr : Array Bool := Array.ofFn (isCallContAt ops bs)
      let tgtHint : Array Nat := Array.ofFn (tgtHintAt ops bs lmap)
      let initRep := (List.range n).toArray
      let (finalRep, finalKept, anyMerged) :=
        fixIter 3 (initRep, order, false) fun (r, k, anyM) =>
          let (r', k', ch) := dedupRound ops decEq bs isCallContArr tgtHint r k
          ((r', k', anyM || ch), ch)
      if !anyMerged then none
      else if checkDedup ops decEq bs finalRep tgtHint finalKept then
        some (finalRep, finalKept)
      else none

/-- Accumulate merged non-self block IDs `i != rep[i]` into `acc[rep[i]]` in ascending order. -/
def addExtraBids : Nat → Array Nat → Array (List Nat) → Array (List Nat)
  | 0, _, acc => acc
  | i + 1, rep, acc =>
    let acc' :=
      if hr : i < rep.size then
        let c := rep[i]
        if hc : i != c ∧ c < acc.size then acc.set c (i :: acc[c])
        else acc
      else acc
    addExtraBids i rep acc'

/-- Build per-canonical-block `(origLblsArr, synLblsArr, allLblsArr)` in `O(n)`. -/
def buildMergedLabelArrays {D C : Type} (bs : Array (RawBlock D C)) (rep : Array Nat) :
    Array (List Sym) × Array (List Sym) × Array (List Sym) :=
  let n := bs.size
  let extras := addExtraBids n rep (Array.replicate n [])
  let origArr : Array (List Sym) := Array.ofFn fun (i : Fin n) =>
    let c : Nat := i.1
    let ex := if h : c < extras.size then extras[c] else []
    (c :: ex).flatMap fun m => if hm : m < bs.size then bs[m].lbls else []
  let synArr : Array (List Sym) := Array.ofFn fun (i : Fin n) =>
    let c : Nat := i.1
    let ex := if h : c < extras.size then extras[c] else []
    (c :: ex).filterMap fun m => if hm : m < bs.size then bs[m].synLbl? else none
  let allArr : Array (List Sym) := Array.ofFn fun (i : Fin n) =>
    origArr[i.1]'(by simp [origArr]) ++ synArr[i.1]'(by simp [synArr])
  (origArr, synArr, allArr)

/-- Compute `(emittedTerm, referencedLabels)` along `keptOrder` using merged `allLblsArr`. -/
def collectTermsDedup {D C : Type} (ops : LayoutOps D C) (bs : Array (RawBlock D C))
    (allLblsArr : Array (List Sym)) (flipMask : BlockMask := 0) :
    List Nat → List (Nat × List D) × List Sym
  | [] => ([], [])
  | [bid] =>
    let (td, refs) := emitTermWithRefs ops bs bid [] flipMask
    ([(bid, td)], refs)
  | bid :: nxt :: rest =>
    let nextLbls := if h : nxt < allLblsArr.size then allLblsArr[nxt] else []
    let (td, refs) := emitTermWithRefs ops bs bid nextLbls flipMask
    let (tailTerms, tailRefs) := collectTermsDedup ops bs allLblsArr flipMask (nxt :: rest)
    ((bid, td) :: tailTerms, refs ++ tailRefs)

/-- Emit directives for one kept canonical block `(c, termDirs)` including labels of all blocks
merged into `c`. -/
def emitOneBlockDedup {D C : Type} (ops : LayoutOps D C) (bs : Array (RawBlock D C))
    (origLblsArr synLblsArr : Array (List Sym))
    (usedRefs : List Sym) (c : Nat) (termDirs : List D) : List D :=
  if h : c < bs.size then
    let origLs := if ho : c < origLblsArr.size then origLblsArr[c] else bs[c].lbls
    let synLs := if hs : c < synLblsArr.size then synLblsArr[c] else []
    let usedSyns := synLs.filter fun s => usedRefs.contains s
    (origLs ++ usedSyns).map ops.mkLabel ++ bs[c].body ++ termDirs
  else []

/-- Emit laid-out directives for a validated deduplicated `(rep, keptOrder)`. -/
def emitPermDedup {D C : Type} (ops : LayoutOps D C) (bs : Array (RawBlock D C))
    (rep : Array Nat) (keptOrder : List Nat) (flipMask : BlockMask := 0) : List D :=
  let (origArr, synArr, allArr) := buildMergedLabelArrays bs rep
  let (terms, usedRefs) := collectTermsDedup ops bs allArr flipMask keptOrder
  terms.flatMap fun (c, td) => emitOneBlockDedup ops bs origArr synArr usedRefs c td

/-- Emit the complete laid-out directive list for a validated `order` and `flipMask`, applying
verified identical tail-block and copy-trampoline deduplication when available. -/
def emitPerm {D C : Type} (ops : LayoutOps D C) (bs : Array (RawBlock D C))
    (order : List Nat) (flipMask : BlockMask := 0) : List D :=
  match tryPlanDedup ops bs order with
  | some (rep, keptOrder) => emitPermDedup ops bs rep keptOrder flipMask
  | none =>
    let (terms, usedRefs) := collectTerms ops bs flipMask order
    terms.flatMap fun (bid, td) => emitOneBlock ops bs usedRefs bid td

/-- Top-level verified block-placement & branch-polarity layout pass.
Falls back to `dirs` unchanged whenever `dirs` is trivial (`≤ 2` blocks), non-relocatable,
missing a leading function label, has duplicate labels, or fails `checkPerm`. -/
def layoutDirs {D C : Type} (ops : LayoutOps D C) (dirs : List D) : List D :=
  if dirs.length ≥ 2 ^ 30 then dirs
  else
    match dirs with
    | [] => []
    | d0 :: _ =>
      match ops.labelOf? d0 with
      | none => dirs
      | some fn =>
        if !dirs.all ops.isRelocatable then dirs
        else
          let defined := collectLabels ops dirs
          if !symsNodup defined then dirs
          else
            let rawBlocks := parseBlocksAux ops defined [] [] [] dirs
            if rawBlocks.length ≤ 2 then dirs
            else
              let base := freshLabelBase fn defined
              let blocksList := assignSynLabels fn base 0 rawBlocks
              if !synLabelsFresh defined blocksList then dirs
              else
                let bs := blocksList.toArray
                if !blocksTermsValid bs then dirs
                else
                  match planOrderAndFlips ops bs with
                  | (order, flipMask) =>
                    if !checkPerm ops bs order then dirs
                    else emitPerm ops bs order flipMask

end BlockLayout
end LeanQbe.T
