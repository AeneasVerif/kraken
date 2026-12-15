module

public import LeanQbe.T.SpillEmit
public import LeanQbe.T.SpillCoalesce
public import LeanQbe.T.SpillFlags
public import LeanQbe.T.SpillRemat

/-!
# Fast Array-Backed Helpers for `Spill.hints` (untrusted)

Eliminates superlinear bottlenecks in `Spill.hints` while preserving hint decisions:
1. `fastAddDeferHints`: linear `O(N)` `Live.Tree` pass replacing PHOAS `Rega.addDeferHints`
   (`O(N^2)` `exprFreeOfVar` re-walks).
2. `aggregateWeightedArr`: merges duplicate weighted adjacency entries (`antiArr`) in `O(E)`.
3. `scanSlotPlocBadFast`, `fitBlockGprsFast`, `slotPlocMapFast`: `O(1)` array/hash-set
   slot-conflict checks for block-parameter direct-slot selection.
4. `emitWithRefineFast` / `emitAllocFast`: `Array`-indexed hint emission with precomputed
   bottom-up `sinkCost` maps and linear-time `jumpSlotMovesFast`.

Untrusted: `Rega.lowerFn` / `Rega.lowerFlatFn` verifies every hint.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T
namespace Spill

open Live Rega SpillFlags

@[noinline] private partial def _root_.List.lfoldl {α β : Type} (f : β → α → β) :
    β → List α → β
  | a, [] => a | a, x :: xs => List.lfoldl f (f a x) xs
@[noinline] private partial def _root_.List.lfoldr {α β : Type} (f : α → β → β) (b : β)
    (xs : List α) : β := xs.reverse.lfoldl (fun a x => f x a) b
@[noinline] private partial def _root_.List.lmap {α β : Type} (f : α → β) (xs : List α) : List β :=
  (xs.lfoldl (fun a x => f x :: a) []).reverse
@[noinline] private partial def _root_.List.lfilter {α : Type} (p : α → Bool) (xs : List α) :
    List α := (xs.lfoldl (fun a x => if p x then x :: a else a) []).reverse
@[noinline] private partial def _root_.List.lfilterMap {α β : Type} (f : α → Option β)
    (xs : List α) : List β :=
  (xs.lfoldl (fun a x => match f x with | some y => y :: a | none => a) []).reverse
@[noinline] private partial def _root_.List.lany {α : Type} (p : α → Bool) : List α → Bool
  | [] => false | x :: xs => if p x then true else List.lany p xs
@[noinline] private partial def _root_.List.lall {α : Type} (p : α → Bool) : List α → Bool
  | [] => true | x :: xs => if p x then List.lall p xs else false
@[noinline] private partial def _root_.List.lfind? {α : Type} (p : α → Bool) : List α → Option α
  | [] => none | x :: xs => if p x then some x else List.lfind? p xs
@[noinline] private partial def _root_.List.lfindSome? {α β : Type} (f : α → Option β) :
    List α → Option β
  | [] => none | x :: xs => match f x with | some y => some y | none => List.lfindSome? f xs
@[noinline] private partial def _root_.List.lpartition {α : Type} (p : α → Bool) (xs : List α) :
    List α × List α :=
  let (t, f) := xs.lfoldl (fun (t, f) x => if p x then (x :: t, f) else (t, x :: f)) ([], [])
  (t.reverse, f.reverse)
@[noinline] private partial def _root_.List.lflatMap {α β : Type} (f : α → List β) (xs : List α) :
    List β := (xs.lfoldl (fun a x => (f x).lfoldl (fun r y => y :: r) a) []).reverse
@[noinline] private partial def _root_.Array.lfoldl {α β : Type} (f : β → α → β) (init : β)
    (a : Array α) : β := go 0 init where
  go i acc := if h : i < a.size then go (i + 1) (f acc a[i]) else acc
@[noinline] private partial def _root_.Array.lany {α : Type} (p : α → Bool) (a : Array α) :
    Bool := go 0 where
  go i := if h : i < a.size then p a[i] || go (i + 1) else false
@[noinline] private partial def _root_.Array.lall {α : Type} (p : α → Bool) (a : Array α) :
    Bool := go 0 where
  go i := if h : i < a.size then p a[i] && go (i + 1) else true
@[noinline] private partial def foldTB {α : Type} (f : α → Nat → List (Nat × Ty) → Tree → α) :
    α → TreeBlocks → α
  | a, .nil => a | a, .cons l ps b bs => foldTB f (f a l ps b) bs

/-! ## 1. Array Utilities -/

/-- Select a zero-extension or lazy-truncation source variable to elide in `gatherAtFast`,
returning `(isLazyTrunc, zextSrc?)`. -/
def gatherZextOrLazyTrunc? (elideZext32 : Bool) (lazyTruncVars isZ32 : Trie Bool)
    (nv0 : Nat) (defs : List Nat) {ts : List Ty} (op : Op VNat ts) : Bool × Option Nat :=
  if !elideZext32 then (false, none)
  else
    let truncSrc? : Option Nat :=
      if lazyTruncVars.getD nv0 false then
        let { sig := _, code, args } := op
        match code, args with
        | .trunc m n, (.var x, ()) =>
          if Nat.ble n 32 && Nat.blt n m && !natMem x defs then some x else none
        | _, _ => none
      else none
    let zextSrc? := match zextVarSrc? op with
      | some (_, n, x) =>
        if Nat.ble n 64 && isZ32.getD x false && !natMem x defs then some x else none
      | none => truncSrc?
    (truncSrc?.isSome, zextSrc?)

/-! ## 3. Fast `slotPlocMap` -/

private partial def scanSlotIdentArr {C : Type} (bparamsArr : Array (List Nat))
    (homeArr : Array (Home C))
    (acc : Array Bool × Array Bool × Std.HashMap Nat Nat) :
    Tree → Array Bool × Array Bool × Std.HashMap Nat Nat
  | .let_ _ _ _ _ _ k | .load _ _ _ _ _ k | .store _ _ _ _ _ k
  | .call _ _ _ _ _ _ _ k | .skip _ _ k => scanSlotIdentArr bparamsArr homeArr acc k
  | .jnz _ _ _ _ t1 t2 =>
    scanSlotIdentArr bparamsArr homeArr (scanSlotIdentArr bparamsArr homeArr acc t1) t2
  | .group _ bs k =>
    foldTB (fun a _ _ b => scanSlotIdentArr bparamsArr homeArr a b)
      (scanSlotIdentArr bparamsArr homeArr acc k) bs
  | .jump _ _ j _ args =>
    let (idA0, niA0, ic0) := acc
    let ic1 := ic0.insert j (ic0.getD j 0 + 1)
    ((tupArgsToList args).zip (bparamsArr.getD j [])).lfoldl (fun (idA, niA, ic) (ao, p) =>
      match ao.map (homeArr.getD · .none), homeArr.getD p .none with
      | some (.slot s' w'), .slot s w =>
        if Nat.beq s s' && slotWidthEq w w' then (setArr idA p true, niA, ic)
        else (idA, setArr niA p true, ic)
      | _, .slot _ _ => (idA, setArr niA p true, ic)
      | _, _ => (idA, niA, ic)) (idA0, niA0, ic1)
  | _ => acc
partial def slotPlocMapArr {I : Isa} (c : Ctx I) (nv : Nat) (banksArr : Array Bank)
    (homeArr : Array (Home I.Cond)) (bkArr : Array (Option (Nat × SlotWidth × Bool)))
    (lTrieArr bparamsArr : Array (List Nat)) (usedCs : List Nat) (defWArr : Array Nat)
    (t : Tree) (tBlocks : List (Nat × List (Nat × Ty) × Tree))
    (brWArr : Array (Option (Nat × Nat × Nat)) := #[]) : Array Bool :=
  let badArr := scanSlotPlocBadFastGo c homeArr bkArr lTrieArr bparamsArr usedCs
    (Array.replicate nv false) t
  let (identArr, nonIdentArr, inCntMap) := if c.cfg.joinGuard then
      scanSlotIdentArr bparamsArr homeArr (Array.replicate nv false, Array.replicate nv false, {}) t
    else (Array.replicate nv false, Array.replicate nv false, {})
  let isWide := Nat.ble 12 c.nGpr
  let cap := c.nGpr + c.csIds.length
  let vCap := c.nVec
  let rec markOk (okArr : Array Bool) : List (Nat × List (Nat × Ty) × Tree) → Array Bool
    | [] => okArr
    | (l, ps, b) :: rest =>
      let evL := c.forceEv.getD l []
      let lv := (lTrieArr.getD l []).lfilter (!natMem · evL)
      let usedG := (dedup (gprHomesArr homeArr (lv ++ ps.lmap Prod.fst))).length
      let fixedNeed := countPlocGprsArr (I := I) banksArr homeArr
        (fun p => !badArr.getD p false) ps
      let usedV := (dedup (vecHomesArr homeArr (lv ++ ps.lmap Prod.fst))).length
      let fixedNeedV := countPlocVecsArr (I := I) banksArr homeArr
        (fun p => !badArr.getD p false) ps
      let (okArr', _, _) := ps.lfoldl (fun (oa, remG, remV) (p, _) =>
        if (banksArr.getD p .gpr).isVec then
          match homeArr.getD p .none with
          | .slot _ w =>
            if !isDirectSlotWidth w || badArr.getD p false then (oa, remG, remV)
            else
              let wB := defWArr.getD p baseMult
              let fu := if c.cfg.joinGuard then firstUseWArr c p brWArr wB b else 0
              let hot := c.cfg.joinGuard &&
                ((!identArr.getD p false && Nat.ble wB (2 * fu)) ||
                 (inCntMap.getD l 0 ≤ 3 && nonIdentArr.getD p false &&
                   Nat.ble 4 remV && Nat.ble wB fu))
              if hot && Nat.ble 1 remV then (oa, remG, remV - 1)
              else (setArr oa p true, remG, remV)
          | _ => (oa, remG, remV)
        else
          match homeArr.getD p .none with
          | .slot _ .w64 =>
            if badArr.getD p false then (oa, remG, remV)
            else
              let wB := defWArr.getD p baseMult
              let fu := if c.cfg.joinGuard then firstUseWArr c p brWArr wB b else 0
              let hot := c.cfg.joinGuard &&
                ((!identArr.getD p false && Nat.ble wB (2 * fu)) ||
                 (isWide && inCntMap.getD l 0 ≤ 3 && nonIdentArr.getD p false &&
                   Nat.ble 4 remG && Nat.ble wB fu))
              if hot && Nat.ble 1 remG then (oa, remG - 1, remV)
              else (setArr oa p true, remG, remV)
          | _ => (oa, remG, remV))
        (okArr, cap - (usedG + fixedNeed), vCap - (usedV + fixedNeedV))
      markOk okArr' rest
  markOk (Array.replicate nv false) tBlocks
def slotPlocMapFast {I : Isa} (c : Ctx I) (nv _nl : Nat) (banksArr : Array Bank)
    (homeArr : Array (Home I.Cond)) (bkArr : Array (Option (Nat × SlotWidth × Bool)))
    (lTrieArr bparamsArr : Array (List Nat)) (usedCs : List Nat) (defWT : Trie Nat) (t : Tree)
    (tBlocks : List (Nat × List (Nat × Ty) × Tree)) : Trie Bool × Array Bool :=
  let defWArr := trieToArrD nv baseMult defWT
  let okArr := slotPlocMapArr c nv banksArr homeArr bkArr lTrieArr bparamsArr usedCs defWArr t
    tBlocks
  (boolArrToTrie okArr, okArr)

/-! ## 4. Fast Array-Backed `emitAllocFast` & Bottom-Up `sinkCost` -/

set_option genSizeOf false in set_option genSizeOfSpec false in
set_option genInjectivity false in
private structure FastEmitCtx (I : Isa) where
  c : Ctx I
  nv : Nat
  nl : Nat
  nip : Nat
  nslots1 : Nat
  spReg : I.Reg
  homeArr : Array (Home I.Cond)
  bkArr : Array (Option (Nat × SlotWidth × Bool))
  banksArr : Array Bank
  hintArr : Array (Option (Nat × Nat))
  slotOkArr : Array Bool
  clrAtArr : Array Bool
  gRegArr : Array I.Reg
  vRegArr : Array (Option I.VReg)
  addrDepsArr : Array (Option (List Nat))
  rmwDepsArr : Array (Option (List Nat))
  zextElideArr : Array (Option Nat)
  regionReusedArr : Array (List Nat)
  ipWArr : Array Nat
  jmpWArr : Array Nat
  brWArr : Array (Option (Nat × Nat × Nat))
  inWArr : Array Nat
  lTrieArr : Array (List Nat)
  lTrieSetArr : Array (Std.HashSet Nat)
  bparamsArr : Array (List Nat)
  latchIpsArr : Array Bool
  armEvAtMap : Std.HashMap Nat (List Nat)
  regInArr : Array (List (Nat × Nat × Bool))
  evInArr : Array (List Nat)
  latchPrefsArr : Array (List (Nat × Nat))
  sinkJnzMap : Std.HashMap Nat (Std.HashMap Nat Nat × Std.HashMap Nat Nat)
  sinkBlkMap : Std.HashMap Nat (Std.HashMap Nat Nat)
  distinctOpsArr : Array (Option (Nat × List Nat)) := #[]
  contClobArr : Array (UInt64 × UInt64) := #[]
  addImmArr : Array (Option (Nat × BitVec 64)) := #[]
  vecRematArr : Array (Option (SlotWidth × BitVec 512)) := #[]
  vecElideIpSet : Std.HashSet Nat := {}
private def isSlot64Arr {C : Type} (homeArr : Array (Home C)) (x : Nat) : Bool :=
  match homeArr.getD x .none with | .slot _ .w64 => true | _ => false
private def isEagerBkArr (bkArr : Array (Option (Nat × SlotWidth × Bool))) (x : Nat) : Bool :=
  match bkArr.getD x none with | some (_, _, e) => e | none => false
private def sinkOkFast {I : Isa} (fc : FastEmitCtx I) (ip : Nat) (t e : Tree) (x : Nat) : Bool :=
  if !isSlotHomeArr fc.homeArr x then
    !natMem x t.lv || !natMem x e.lv
  else
    fc.c.opt || match fc.brWArr.getD ip none, fc.sinkJnzMap.get? ip with
      | some (m, mT, mE), some (tC, eC) =>
        let rawT := tC.getD x 0
        let rawE := eC.getD x 0
        let oneSide := !natMem x t.lv || !natMem x e.lv
        let bothJmp := oneSide && isJumpTerm t && isJumpTerm e
        let cT := if bothJmp then min mT rawT else rawT
        let cE := if bothJmp then min mE rawE else rawE
        let pen :=
          if oneSide && (isJumpTerm t || Nat.blt mE mT) then 0
          else match e with | .jump .. => if Nat.ble 1 cE then mT else 0 | _ => 0
        Nat.blt (cT + cE + pen) m
      | _, _ => false
private def flushDfFast {I : Isa} (fc : FastEmitCtx I) (p : Nat × Nat × Nat → Bool)
    (mvs : List I.Move) (df : List (Nat × Nat × Nat)) :
    List I.Move × List (Nat × Nat × Nat) :=
  match df.lfilter p with
  | [] => (mvs, df)
  | fl =>
    let srEq (a b : Nat × Nat × Nat) := Nat.beq a.2.1 b.2.1 && Nat.beq a.2.2 b.2.2
    let uniq := fl.lfoldl (fun acc e => if acc.lany (srEq e) then acc else e :: acc) []
    ((uniq.reverse.lmap fun (_, s, r) => .st s (fc.gRegArr.getD r fc.spReg)) ++ mvs,
      df.lfilter fun e => !fl.lany (srEq e))
private def flushVDfFast {I : Isa} (fc : FastEmitCtx I)
    (p : Nat × Nat × SlotWidth × Nat → Bool) (mvs : List I.Move)
    (vdf : List (Nat × Nat × SlotWidth × Nat)) :
    List I.Move × List (Nat × Nat × SlotWidth × Nat) :=
  match vdf.lfilter p with
  | [] => (mvs, vdf)
  | fl =>
    let swvEq (a b : Nat × Nat × SlotWidth × Nat) :=
      Nat.beq a.2.1 b.2.1 && slotWidthEq a.2.2.1 b.2.2.1 && Nat.beq a.2.2.2 b.2.2.2
    let uniq := fl.lfoldl (fun acc e => if acc.lany (swvEq e) then acc else e :: acc) []
    ((uniq.reverse.lfilterMap fun (_, s, w, v) =>
        (fc.vRegArr.getD v none).map (.vst w s)) ++ mvs,
      vdf.lfilter fun e => !fl.lany (swvEq e))
private def recordPreFast {I : Isa} (ip : Nat) (clr : Bool) (mvs : List I.Move)
    (preArr : Array (Option (PreStep I.Reg I.VReg I.Cond))) :
    Array (Option (PreStep I.Reg I.VReg I.Cond)) :=
  if !clr && mvs.isEmpty then preArr else setArr preArr ip (some ⟨clr, mvs⟩)
private def splitMovesFast {I : Isa} (fc : FastEmitCtx I) (save : Bool) (xs : List Nat) :
    List I.Move :=
  xs.lfilterMap fun x => (fc.bkArr.getD x none).bind fun (b, w, _) =>
    match fc.homeArr.getD x .none with
    | .gpr r => let g := fc.gRegArr.getD r fc.spReg; some (if save then .st b g else .ld g b)
    | .vec v => (fc.vRegArr.getD v none).map fun vr =>
      if save then .vst w b vr else .vld w vr b
    | _ => none
private def splitReloadRegsFast {C : Type} (homeArr : Array (Home C)) (xs : List Nat) :
    List Nat × List Nat :=
  xs.lfoldl (fun (gs, vs) x =>
    match homeArr.getD x .none with
    | .gpr r => (r :: gs, vs)
    | .vec v => (gs, v :: vs)
    | _ => (gs, vs)) ([], [])
private def buildPreFast {I : Isa} (fc : FastEmitCtx I) (usedCs : List Nat)
    (ipLive : List Nat) (inLa : Nat → Bool) (ops : List Nat) (pd : Pend) (extra : List I.Move)
    (extraWG extraWV : List Nat) (gCache vCache : List (Nat × Nat))
    (noLoadOps : List Nat := []) (evAfter : List Nat := [])
    (checkIpCache : Bool := false) (avoidGMask : UInt64 := 0)
    (midAvoidGMask : UInt64 := 0) (hardAvoidGMask : UInt64 := 0) :
    List I.Move × List (Nat × Nat) × List (Nat × Nat) ×
      List (Nat × Nat × Nat) × List (Nat × Nat × SlotWidth × Nat) :=
  let gOf (r : Nat) := fc.gRegArr.getD r fc.spReg
  let wG := pd.gRg.lmap fun (_, d, _) => d
  let wV := pd.vRg.lmap fun (_, d, _) => d
  let clobG := wG ++ extraWG
  let clobV := wV ++ extraWV
  let hasClobG := !clobG.isEmpty
  let hasClobV := !clobV.isEmpty
  let isSlotHome (x : Nat) : Bool := isSlotHomeArr fc.homeArr x
  let deferEager := fc.c.cfg.sink
  let (candDf, keepGSt) :=
    if pd.gSt.isEmpty && pd.gDf.isEmpty then ([], [])
    else
      let canDeferGSt (e : Nat × Nat × Nat) : Bool :=
        isSlotHome e.1 ||
          (deferEager && match fc.homeArr.getD e.1 .none with
            | .gpr rH => Nat.beq rH e.2.2 | _ => false)
      let cand := if !fc.c.cfg.sink then []
        else pd.gSt.lfilter canDeferGSt ++ pd.gDf
      let pdG := if !fc.c.cfg.sink then pd.gSt
        else pd.gSt.lfilter (!canDeferGSt ·)
      let evFlush (x : Nat) : Bool := !evAfter.isEmpty && !isSlotHome x && natMem x evAfter
      let cdf :=
        if hasClobG then cand.lfilter fun (x, _, r) => !natMem r clobG && !evFlush x && inLa x
        else cand.lfilter fun (x, _, _) => !evFlush x && inLa x
      let kg :=
        (pdG.lfilter fun (x, _, r) => (hasClobG && natMem r clobG) || inLa x) ++
        (if hasClobG then cand.lfilter fun (x, _, r) =>
          natMem r clobG && natMem x ipLive else []) ++
        (if deferEager then
           cand.lfilter fun (x, _, r) =>
             !isSlotHome x && evFlush x && natMem x ipLive &&
               !(hasClobG && natMem r clobG)
         else [])
      (cdf, kg)
  let (candVDf, keepVSt) :=
    if pd.vSt.isEmpty && pd.vDf.isEmpty then ([], [])
    else
      let candV := if !fc.c.cfg.sink then []
        else (pd.vSt.lfilter fun (x, _, _, _) => isSlotHome x) ++ pd.vDf
      let pdV := if !fc.c.cfg.sink then pd.vSt
        else pd.vSt.lfilter fun (x, _, _, _) => !isSlotHome x
      let cvdf :=
        if hasClobV then candV.lfilter fun (x, _, _, v) => !natMem v clobV && inLa x
        else candV.lfilter fun (x, _, _, _) => inLa x
      let kv :=
        (pdV.lfilter fun (x, _, _, v) => (hasClobV && natMem v clobV) || inLa x) ++
        (if hasClobV then
           candV.lfilter fun (x, _, _, v) => natMem v clobV && natMem x ipLive
         else [])
      (cvdf, kv)
  let inCache (gc : List (Nat × Nat)) (e : Nat × Nat × Nat) : Bool :=
    gc.lany fun (y, r') => Nat.beq y e.1 && Nat.beq r' e.2.2
  let inVCache (vc : List (Nat × Nat)) (e : Nat × Nat × SlotWidth × Nat) : Bool :=
    vc.lany fun (y, v') => Nat.beq y e.1 && Nat.beq v' e.2.2.2
  let gStMvs : List I.Move := keepGSt.lmap fun (_, s, r) => .st s (gOf r)
  let vStMvs : List I.Move :=
    keepVSt.lfilterMap fun (_, s, w, v) =>
      (fc.vRegArr.getD v none).map (.vst w s)
  let gRegMvs : List I.Move := emitParMoves Move.mov gOf fc.c.gScr
    (pd.gRg.lmap fun (_, d, s) => (d, s))
  let vW := pd.vRg.lfoldl (fun w (x, _, _) =>
    maxSlotWidth w (fc.banksArr.getD x .gpr).slotWidth) .w64
  let vRegMvs : List I.Move := match fc.vRegArr.getD 0 none with
    | none => []
    | some v0 =>
      emitParMoves (Move.vmov vW) (fun i => (fc.vRegArr.getD i none).getD v0)
        fc.c.vScr (pd.vRg.lmap fun (_, d, s) => (d, s))
  let baseMvs := gStMvs ++ vStMvs ++ gRegMvs ++ vRegMvs ++ extra
  let gCache0 :=
    if !checkIpCache && !hasClobG then gCache
    else gCache.lfilter fun (x, r) =>
      (!checkIpCache || natMem x ipLive) && (!hasClobG || !natMem r clobG)
  let vCache0 :=
    if !checkIpCache && !hasClobV then vCache
    else vCache.lfilter fun (x, v) =>
      (!checkIpCache || natMem x ipLive) && (!hasClobV || !natMem v clobV)
  let gCache1 :=
    if pd.gSt.isEmpty then gCache0
    else pd.gSt.lfoldl (fun gc (x, _, r) =>
      if isSlotHome x && natMem x ipLive && (!hasClobG || !natMem r clobG) then
        (x, r) :: gc.lfilter fun (_, r') => !Nat.beq r' r
      else gc) gCache0
  let vCache1 :=
    if pd.vSt.isEmpty then vCache0
    else pd.vSt.lfoldl (fun vc (x, _, _, v) =>
      if isSlotHome x && natMem x ipLive && (!hasClobV || !natMem v clobV) then
        (x, v) :: vc.lfilter fun (_, v') => !Nat.beq v' v
      else vc) vCache0
  let needOps := if noLoadOps.isEmpty then ops else ops.lfilter (!natMem · noLoadOps)
  if !(needOps.lany isSlotHome) then
    let (mvs1, keptG) := flushDfFast fc (fun d => isSlotHome d.1 && !inCache gCache1 d)
      baseMvs candDf
    let (mvs, keptV) := flushVDfFast fc (fun d => isSlotHome d.1 && !inVCache vCache1 d)
      mvs1 candVDf
    (mvs, gCache1, vCache1, keptG, keptV)
  else
    let (gmIp, vmIp) := homeMasks fc.homeArr ipLive evAfter []
    let initGB := gCache1.lfoldl (fun m (x, r) =>
      if natMem x ops then m ||| regBit r else m) gmIp
    let initVB := vCache1.lfoldl (fun m (x, v) =>
      if natMem x ops then m ||| regBit v else m) vmIp
    let candsG := fc.c.gAlloc ++ usedCs
    let keepGMask := candDf.lfoldl (fun m (_, _, r) => m ||| regBit r) 0
    let keepVMask := candVDf.lfoldl (fun m (_, _, _, v) => m ||| regBit v) 0
    let (_, _, gc', vc', ldRev) := ops.lfoldl (fun (gb, vb, gc, vc, mvs) x =>
      match fc.homeArr.getD x .none with
      | .slot s w =>
        if (fc.banksArr.getD x .gpr).isVec then
          if vc.lany (fun (y, _) => Nat.beq y x) then (gb, vb, gc, vc, mvs)
          else
            let cachedVMask := vc.lfoldl (fun m (_, v) => m ||| regBit v) 0
            match (freshMaskAvoid fc.c.vAlloc vb cachedVMask keepVMask).bind fun v =>
                (fc.vRegArr.getD v none).map (v, ·) with
            | some (v, vr) =>
              let vc1 := (x, v) :: vc.lfilter fun (_, v') => !Nat.beq v' v
              let mv := match fc.vecRematArr.getD x none with
                | some (wr, c512) => .vmovi wr vr c512
                | none => .vld w vr s
              (gb, vb ||| regBit v, gc, vc1, mv :: mvs)
            | none => (gb, vb, gc, vc, mvs)
        else
          if gc.lany (fun (y, _) => Nat.beq y x) then (gb, vb, gc, vc, mvs)
          else if natMem x noLoadOps then (gb, vb, gc, vc, mvs)
          else
            let cachedGMask := gc.lfoldl (fun m (_, r) => m ||| regBit r) 0
            let avOp := if inLa x then avoidGMask else 0
            let midOp := if inLa x then midAvoidGMask else 0
            let hardOp := if inLa x then hardAvoidGMask else 0
            let hReg? := (fc.hintArr.getD x none).bind fun (rh, _) =>
              if (Nat.ble (rh + 1) fc.c.nGpr || natMem rh usedCs) &&
                  !hasBit gb rh && !hasBit cachedGMask rh && !hasBit avOp rh then some rh else none
            let rCand := hReg? <|>
              (candsG.lfind? fun r => !hasBit gb r && !hasBit (cachedGMask ||| avOp) r) <|>
              (if midOp == 0 then none else
                candsG.lfind? fun r => !hasBit gb r && !hasBit (cachedGMask ||| midOp) r) <|>
              (if midOp == 0 then none else
                candsG.lfind? fun r => !hasBit gb r && !hasBit midOp r) <|>
              (if hardOp == 0 then none else
                candsG.lfind? fun r => !hasBit gb r && !hasBit (cachedGMask ||| hardOp) r) <|>
              (if hardOp == 0 then none else
                candsG.lfind? fun r => !hasBit gb r && !hasBit hardOp r) <|>
              freshMaskAvoid candsG gb cachedGMask keepGMask
            match rCand with
            | some r =>
              let gc1 := (x, r) :: gc.lfilter fun (_, r') => !Nat.beq r' r
              (gb ||| regBit r, vb, gc1, vc, .ld (gOf r) s :: mvs)
            | none => (gb, vb, gc, vc, mvs)
      | _ => (gb, vb, gc, vc, mvs)) (initGB, initVB, gCache1, vCache1, [])
    let (mvs1, keptG) := flushDfFast fc (fun d => isSlotHome d.1 && !inCache gc' d)
      (baseMvs ++ ldRev.reverse) candDf
    let (mvs, keptV) := flushVDfFast fc (fun d => isSlotHome d.1 && !inVCache vc' d)
      mvs1 candVDf
    (mvs, gc', vc', keptG, keptV)
private def allocDefsFast {I : Isa} (fc : FastEmitCtx I) (usedCs : List Nat)
    (defs la : List Nat) (prefVar? : Option Nat) (cachedGPairs gC1Live : List (Nat × Nat))
    (cachedV : List Nat) (destArr : Array (Option I.Loc)) (evAfter : List Nat := [])
    (dfRegs : List Nat := []) (ip : Nat := 0) :
    Array (Option I.Loc) × List (Nat × Nat × Nat) × List (Nat × Nat × SlotWidth × Nat) ×
      List Nat × List Nat :=
  let gOf (r : Nat) := fc.gRegArr.getD r fc.spReg
  let anySlot := defs.lany fun x => match fc.homeArr.getD x .none with
    | .slot _ _ | .none => true | _ => false
  let (immClob, fullClob) :=
    if anySlot && fc.c.cfg.sink then fc.contClobArr.getD ip (0, 0) else (0, 0)
  let (initGb, initVb, initSibG, initSibV, cachedGMask, cachedVMask, keepGMask) :
      UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
    if !anySlot then (0, 0, 0, 0, 0, 0, 0)
    else
      let (gmLa, vmLa) := homeMasks fc.homeArr la defs evAfter
      let (sg, sv) := homeMasks fc.homeArr defs [] []
      (gmLa ||| sg, vmLa ||| sv, sg, sv,
        gC1Live.lfoldl (fun m (_, r) => m ||| regBit r) 0,
        cachedV.lfoldl (fun m v => m ||| regBit v) 0,
        if fc.c.cfg.dfKeep then dfRegs.lfoldl (fun m r => m ||| regBit r) 0 else 0)
  let candsG := fc.c.gAlloc ++ usedCs
  let reusedAtIp := fc.regionReusedArr.getD ip []
  let pickG (gb sibG : UInt64) (pref : Option Nat) (deferLive bypassPref : Bool) :=
    if deferLive then
      let pref1 := if bypassPref then pref.filter fun r => !hasBit sibG r && !hasBit immClob r
        else pref.filter (!hasBit sibG ·)
      pref1 <|>
        freshMask candsG (gb ||| cachedGMask ||| fullClob) <|>
        freshMask candsG (gb ||| cachedGMask ||| immClob) <|>
        pref.filter (!hasBit sibG ·) <|>
        freshMaskAvoid candsG gb cachedGMask keepGMask <|>
        fc.c.gAlloc.lfind? (!hasBit sibG ·) <|> fc.c.gAlloc.head?
    else
      pref.filter (!hasBit sibG ·) <|> freshMaskAvoid candsG gb cachedGMask keepGMask <|>
        fc.c.gAlloc.lfind? (!hasBit sibG ·) <|> fc.c.gAlloc.head?
  let pickV (vb sibV : UInt64) (pref : Option Nat) :=
    pref.filter (!hasBit sibV ·) <|> freshMaskAvoid fc.c.vAlloc vb cachedVMask <|>
      fc.c.vAlloc.lfind? (!hasBit sibV ·) <|> fc.c.vAlloc.head?
  let (dest', _, _, _, _, gSt, vSt, wG, wV) := defs.lfoldl
    (fun (dA, gb, vb, sibG, sibV, gS, vS, wg, wv) x => match fc.homeArr.getD x .none with
      | .flag cc => (setArr dA x (some (.flag cc)), gb, vb, sibG, sibV, gS, vS, wg, wv)
      | .gpr r =>
        let gS' := match fc.bkArr.getD x none with
          | some (b, _, true) => (x, b, r) :: gS | _ => gS
        let br := if anySlot then regBit r else 0
        (setArr dA x (some (.gpr (gOf r))), gb ||| br, vb, sibG ||| br, sibV,
          gS', vS, r :: wg, wv)
      | .vec v =>
        match fc.vRegArr.getD v none with
        | some vr =>
          let vS' := match fc.bkArr.getD x none with
            | some (b, w, true) => (x, b, w, v) :: vS | _ => vS
          let bv := if anySlot then regBit v else 0
          (setArr dA x (some (.vec vr)), gb, vb ||| bv, sibG, sibV ||| bv,
            gS, vS', wg, v :: wv)
        | none => (dA, gb, vb, sibG, sibV, gS, vS, wg, wv)
      | h =>
        let spill? := match h with | .slot s w => some (s, w) | _ => none
        if (fc.banksArr.getD x .gpr).isVec then
          let pref :=
            if spill?.isSome then prefVar?.bind fun a => match fc.homeArr.getD a .none with
              | .vec va => if Nat.ble (va + 1) fc.c.nVec && !hasBit vb va then some va else none
              | _ => none
            else none
          match (pickV vb sibV pref).bind fun v =>
              (fc.vRegArr.getD v none).map (v, ·) with
          | some (v, vr) =>
            let vS' := match spill? with | some (s, w) => (x, s, w, v) :: vS | none => vS
            let bv := regBit v
            (setArr dA x (some (.vec vr)), gb, vb ||| bv, sibG, sibV ||| bv,
              gS, vS', wg, v :: wv)
          | none => (dA, gb, vb, sibG, sibV, gS, vS, wg, wv)
        else
          let pref :=
            if spill?.isSome then prefVar?.bind fun a =>
              let ra? : Option Nat := match fc.homeArr.getD a .none with
                | .gpr ra => some ra
                | _ =>
                  if gC1Live.lany fun (y, _) => Nat.beq y a then none
                  else (cachedGPairs.lfind? fun (y, _) => Nat.beq y a).map Prod.snd
              ra?.filter fun ra =>
                (Nat.ble (ra + 1) fc.c.nGpr || natMem ra usedCs) &&
                  !hasBit gb ra && !hasBit cachedGMask ra
            else none
          let hintR :=
            if spill?.isSome then (fc.hintArr.getD x none).bind fun (rh, _) =>
              if (Nat.ble (rh + 1) fc.c.nGpr || natMem rh usedCs) &&
                  !hasBit gb rh && !hasBit cachedGMask rh then some rh
              else none
            else none
          let hasAluMem := I.supportsCmpMem i64 && (fc.addrDepsArr.getD ip none).isSome
          let deferLive := spill?.isSome && fc.c.cfg.sink && natMem x la &&
            !hasAluMem && (fc.distinctOpsArr.getD ip none).isNone
          let bypassPref := deferLive && (Nat.ble 12 fc.c.nGpr || natMem x reusedAtIp)
          match pickG gb sibG (pref <|> hintR) deferLive bypassPref with
          | some r =>
            let gS' := match spill? with | some (s, _) => (x, s, r) :: gS | none => gS
            let br := regBit r
            (setArr dA x (some (.gpr (gOf r))), gb ||| br, vb, sibG ||| br, sibV,
              gS', vS, r :: wg, wv)
          | none => (dA, gb, vb, sibG, sibV, gS, vS, wg, wv))
    (destArr, initGb, initVb, initSibG, initSibV, [], [], [], [])
  (dest', gSt, vSt, wG, wV)
private partial def scanBlkDefMask {C : Type} (homeArr : Array (Home C)) :
    Bool → UInt64 → UInt64 → Tree → UInt64 × UInt64
  | straight, im, um, .let_ _ _ nv0 ts _ k =>
    let dm := gprHomeMask homeArr ((List.range ts.length).lmap (nv0 + ·))
    scanBlkDefMask homeArr straight (if straight then im ||| dm else im) (um ||| dm) k
  | straight, im, um, .load _ _ x _ _ k =>
    let dm := gprHomeMask homeArr [x]
    scanBlkDefMask homeArr straight (if straight then im ||| dm else im) (um ||| dm) k
  | straight, im, um, .store _ _ _ _ _ k | straight, im, um, .skip _ _ k
  | straight, im, um, .group _ _ k =>
    scanBlkDefMask homeArr straight im um k
  | _, im, um, .call .. => (im, um)
  | _, im, um, .jnz _ _ _ _ t e =>
    let (_, umT) := scanBlkDefMask homeArr false 0 um t
    let (_, umE) := scanBlkDefMask homeArr false 0 umT e
    (im, umE)
  | _, im, um, _ => (im, um)
private def pickPlocsFast {I : Isa} (fc : FastEmitCtx I) (liveL ps usedCs : List Nat)
    (inRegs : List Nat := []) (bodyClob : UInt64 := 0) :
    List I.Loc × List (Option (Sum Nat Nat)) × List Nat :=
  let gOf (r : Nat) := fc.gRegArr.getD r fc.spReg
  let (gmL, vmL) := homeMasks fc.homeArr liveL [] []
  let (gmP, vmP) := homeMasks fc.homeArr ps [] []
  let initGb := inRegs.lfoldl (fun m r => m ||| regBit r) (gmL ||| gmP)
  let initVb := vmL ||| vmP
  let initSb := liveL.lfilterMap (varSlotFast fc.homeArr fc.bkArr) ++ ps.lfilterMap fun p =>
    if fc.slotOkArr.getD p false then match fc.homeArr.getD p .none with
      | .slot s w => if isDirectSlotWidth w then some (s, w.slots) else none | _ => none
    else none
  let (locsRev, idsRev, _, _, _, cs') := ps.lfoldl (fun (ls, ids, gb, vb, sb, cs) p =>
    let pickSlot (w : SlotWidth) :=
      let s := firstFreeSlotMin w.slots fc.nslots1 sb
      (.slot s w :: ls, none :: ids, gb, vb, (s, w.slots) :: sb, cs)
    let pickGpr (hr : Option Nat) :=
      let lp := fc.latchPrefsArr.getD p []
      let lr := if lp.isEmpty then none
        else bestRegPref lp [] ((fc.c.gAlloc ++ cs).lfilter (!hasBit gb ·))
      let lrC := if bodyClob == 0 then lr else lr.filter (!hasBit bodyClob ·)
      let hrC := if bodyClob == 0 then hr else hr.filter (!hasBit bodyClob ·)
      let frC := if bodyClob == 0 then none else freshMask (fc.c.gAlloc ++ cs) (gb ||| bodyClob)
      match lrC <|> hrC <|> frC <|> lr <|> hr <|> freshMask (fc.c.gAlloc ++ cs) gb with
      | some r => (.gpr (gOf r) :: ls, some (.inl r) :: ids, gb ||| regBit r, vb, sb, cs)
      | none => match fc.c.csIds.lfind? (fun r => !hasBit gb r && !natMem r cs) with
        | some r =>
          (.gpr (gOf r) :: ls, some (.inl r) :: ids, gb ||| regBit r, vb, sb, cs ++ [r])
        | none => pickSlot .w64
    let pickVec :=
      match (freshMask fc.c.vAlloc vb).bind fun v =>
          (fc.vRegArr.getD v none).map (v, ·) with
      | some (v, vr) => (.vec vr :: ls, some (.inr v) :: ids, gb, vb ||| regBit v, sb, cs)
      | none => pickSlot (fc.banksArr.getD p .gpr).slotWidth
    match fc.homeArr.getD p .none with
    | .flag cc => (.flag cc :: ls, none :: ids, gb, vb, sb, cs)
    | .gpr r => (.gpr (gOf r) :: ls, some (.inl r) :: ids, gb ||| regBit r, vb, sb, cs)
    | .vec v => match fc.vRegArr.getD v none with
      | some vr => (.vec vr :: ls, some (.inr v) :: ids, gb, vb ||| regBit v, sb, cs)
      | none => pickSlot (fc.banksArr.getD p .gpr).slotWidth
    | .slot s w =>
      if (fc.banksArr.getD p .gpr).isVec then
        if isDirectSlotWidth w && fc.slotOkArr.getD p false then
          (.slot s w :: ls, none :: ids, gb, vb, sb, cs)
        else pickVec
      else if slotWidthEq w .w64 && fc.slotOkArr.getD p false then
        (.slot s .w64 :: ls, none :: ids, gb, vb, sb, cs)
      else
        let hr := (fc.hintArr.getD p none).bind fun (rh, _) =>
          if (Nat.ble (rh + 1) fc.c.nGpr || natMem rh cs) && !hasBit gb rh then some rh else none
        pickGpr hr
    | _ =>
      if (fc.banksArr.getD p .gpr).isVec then pickVec else pickGpr none)
    ([], [], initGb, initVb, initSb, usedCs)
  (locsRev.reverse, idsRev.reverse, cs')
private def pendFromArrivalsFast {C : Type} (homeArr : Array (Home C))
    (bkArr : Array (Option (Nat × SlotWidth × Bool)))
    (ps : List Nat) (arr : List (Option (Sum Nat Nat))) : Pend :=
  (ps.zip arr).lfoldl (fun pd (x, ao) =>
    match ao, homeArr.getD x .none with
    | some (.inl rA), .gpr rH =>
      let pd := match bkArr.getD x none with
        | some (b, _, true) => { pd with gSt := (x, b, rA) :: pd.gSt }
        | _ => pd
      if Nat.beq rH rA then pd else { pd with gRg := (x, rH, rA) :: pd.gRg }
    | some (.inl rA), .slot s _ => { pd with gSt := (x, s, rA) :: pd.gSt }
    | some (.inr vA), .vec vH =>
      let pd := match bkArr.getD x none with
        | some (b, w, true) => { pd with vSt := (x, b, w, vA) :: pd.vSt }
        | _ => pd
      if Nat.beq vH vA then pd else { pd with vRg := (x, vH, vA) :: pd.vRg }
    | some (.inr vA), .slot s w => { pd with vSt := (x, s, w, vA) :: pd.vSt }
    | _, _ => pd) {}
private def jumpSlotMovesFast {I : Isa} (fc : FastEmitCtx I) (usedCs : List Nat)
    (lv : List Nat) (lvMask lvVecMask : UInt64) (j : Nat) {ts : List Ty} (args : Tup (Arg VNat) ts)
    (gCache vCache : List (Nat × Nat)) : List I.Move × Option (List (Nat × Nat)) :=
  let ps := fc.bparamsArr.getD j []
  let sas := tupSymArgs I args
  let gOf (r : Nat) := fc.gRegArr.getD r fc.spReg
  let busy := gCache.lfoldl (fun m (_, r) => m ||| regBit r) lvMask
  let vBusy := vCache.lfoldl (fun m (_, v) => m ||| regBit v) lvVecMask
  let cands := fc.c.gAlloc ++ usedCs
  let tmp? := freshMask cands busy
  let vTmp? := (freshMask fc.c.vAlloc vBusy).bind (fc.vRegArr.getD · none)
  -- Cached GPRs already have home slot copies and can be borrowed by `Rega.shuffle`.
  let liveTight := (freshMask cands lvMask).isNone
  let readSlots := (sas.zip ps).lfoldl (fun (acc : Std.HashSet Nat) (sao, p) =>
    match sao with
    | some (.var x) =>
      let isSelfSlot := fc.slotOkArr.getD p false &&
        match fc.homeArr.getD p .none, fc.homeArr.getD x .none with
        | .slot s w, .slot s' w' => isDirectSlotWidth w && Nat.beq s s' && slotWidthEq w w'
        | _, _ => false
      let inRegOrCache :=
        (match fc.homeArr.getD x .none with | .gpr _ | .vec _ => true | _ => false) ||
        gCache.lany (fun (y, _) => Nat.beq y x) || vCache.lany (fun (y, _) => Nat.beq y x)
      if !isSelfSlot && !inRegOrCache && (fc.vecRematArr.getD x none).isNone then
        match varSlotFast fc.homeArr fc.bkArr x with
        | some (sx, kx) =>
          (List.range kx).lfoldl (fun st off => st.insert (sx + off)) acc
        | none => acc
      else acc
    | _ => acc) {}
  let emitImm (mvsRev : List I.Move) (immRegs : List (BitVec 64 × Nat)) (needTmp : Bool)
      (s : Nat) (k64 : BitVec 64) : List I.Move × List (BitVec 64 × Nat) × Bool :=
    if fc.c.cfg.immMoviDedup then
      match immRegs.lfind? fun (k', _) => k' == k64 with
      | some (_, r) => (.st s (gOf r) :: mvsRev, immRegs, needTmp)
      | none =>
        let immMask := immRegs.lfoldl (fun m (_, r) => m ||| regBit r) busy
        let r? := freshMask cands immMask <|> tmp?
        match r? with
        | some tmp =>
          let ir' := (k64, tmp) :: immRegs.lfilter fun (_, r) => !Nat.beq r tmp
          (.st s (gOf tmp) :: .movi (gOf tmp) k64 :: mvsRev, ir', needTmp)
        | none => (mvsRev, immRegs, needTmp || liveTight)
    else
      match tmp? with
      | some tmp => (.st s (gOf tmp) :: .movi (gOf tmp) k64 :: mvsRev, immRegs, needTmp)
      | none => (mvsRev, immRegs, needTmp || liveTight)
  let (mvsRev, _, needTmp) := (sas.zip ps).lfoldl (fun (mvsRev, immRegs, needTmp) (sao, p) =>
    if !fc.slotOkArr.getD p false then (mvsRev, immRegs, needTmp)
    else match fc.homeArr.getD p .none with
      | .slot s w =>
        if (fc.banksArr.getD p .gpr).isVec then
          let blocked := (List.range w.slots).lany fun off => readSlots.contains (s + off)
          if !isDirectSlotWidth w || blocked then (mvsRev, immRegs, needTmp)
          else match sao with
          | some (.var x) =>
            match fc.homeArr.getD x .none with
            | .slot s' w' =>
              if Nat.beq s s' && slotWidthEq w w' && (fc.vecRematArr.getD x none).isNone then
                (mvsRev, immRegs, needTmp)
              else match (vCache.lfind? fun (y, _) => Nat.beq y x).bind
                  (fc.vRegArr.getD ·.2 none) with
                | some vr => (.vst w s vr :: mvsRev, immRegs, needTmp)
                | none => match vTmp?, fc.vecRematArr.getD x none with
                  | some vt, some (wr, c512) =>
                    (.vst w s vt :: .vmovi wr vt c512 :: mvsRev, immRegs, needTmp)
                  | some vt, none =>
                    (.vst w s vt :: .vld w' vt s' :: mvsRev, immRegs, needTmp)
                  | none, _ => (mvsRev, immRegs, needTmp)
            | .vec vx => match fc.vRegArr.getD vx none with
              | some vr => (.vst w s vr :: mvsRev, immRegs, needTmp)
              | none => (mvsRev, immRegs, needTmp)
            | _ => (mvsRev, immRegs, needTmp)
          | some (.immVec _ c512) =>
            match vTmp? with
            | some vt =>
              if (I.vec.vmovi w vt c512).isSome then
                (.vst w s vt :: .vmovi w vt c512 :: mvsRev, immRegs, needTmp)
              else (mvsRev, immRegs, needTmp)
            | none => (mvsRev, immRegs, needTmp)
          | _ => (mvsRev, immRegs, needTmp)
        else if !slotWidthEq w .w64 then (mvsRev, immRegs, needTmp)
        else
          let isSelfSlot := match sao with
            | some (.var x) => match fc.homeArr.getD x .none with
              | .slot s' .w64 => Nat.beq s s'
              | _ => false
            | _ => false
          if readSlots.contains s then
            (mvsRev, immRegs, needTmp || (!isSelfSlot && liveTight))
          else match sao with
          | some (.var x) =>
            match fc.homeArr.getD x .none with
            | .slot s' .w64 =>
              if Nat.beq s s' then (mvsRev, immRegs, needTmp)
              else match gCache.lfind? (fun (y, _) => Nat.beq y x) with
                | some (_, r) => (.st s (gOf r) :: mvsRev, immRegs, needTmp)
                | none => match tmp? with
                  | some tmp =>
                    (.st s (gOf tmp) :: .ld (gOf tmp) s' :: mvsRev,
                      immRegs.lfilter fun (_, r) => !Nat.beq r tmp, needTmp)
                  | none => (mvsRev, immRegs, needTmp || liveTight)
            | .gpr r => (.st s (gOf r) :: mvsRev, immRegs, needTmp)
            | .flag cc =>
              match tmp? with
              | some tmp =>
                (.st s (gOf tmp) :: .setcc (gOf tmp) cc :: mvsRev,
                  immRegs.lfilter fun (_, r) => !Nat.beq r tmp, needTmp)
              | none => (mvsRev, immRegs, needTmp || liveTight)
            | _ => (mvsRev, immRegs, needTmp)
          | some (.immBits _ k) => emitImm mvsRev immRegs needTmp s (k.setWidth 64)
          | some (.immBool b) =>
            emitImm mvsRev immRegs needTmp s (if b then 1#64 else 0#64)
          | _ => (mvsRev, immRegs, needTmp)
      | _ => (mvsRev, immRegs, needTmp)) ([], [], false)
  let forb? :=
    if !needTmp then none
    else some (lv.lfilterMap (varSlotFast fc.homeArr fc.bkArr) ++
      gCache.lfilterMap fun (y, _) => varSlotFast fc.homeArr fc.bkArr y)
  (mvsRev.reverse, forb?)
private def slotOpNoLoadFast {I : Isa} (fc : FastEmitCtx I) (r0? : Option I.Reg)
    (lv : List Nat) (inLa : Nat → Bool) (pd : Pend) (rl : List Nat) (gC : List (Nat × Nat))
    (ip nv0 : Nat) {ts : List Ty} (op : Op VNat ts) (reused : List Nat := []) : List Nat :=
  let hasLiveFlag : Bool := lv.lany fun x =>
    match fc.homeArr.getD x .none with | .flag _ => true | _ => false
  if hasLiveFlag || (fc.addrDepsArr.getD ip none).isSome ||
      (fc.distinctOpsArr.getD ip none).isSome then []
  else
    let (rlWG, _) := splitReloadRegsFast fc.homeArr rl
    let clobG := (pd.gRg.lmap fun (_, d, _) => d) ++ rlWG
    let isSlot (x : Nat) : Bool := match fc.homeArr.getD x .none with
      | .slot _ .w64 => !(fc.banksArr.getD x .gpr).isVec | _ => false
    let inCache (x : Nat) : Bool :=
      gC.lany (fun (y, r) => Nat.beq y x && natMem x lv && !natMem r clobG) ||
      pd.gSt.lany fun (y, _, r) => Nat.beq y x && isSlot y && natMem x lv && !natMem r clobG
    let isUncachedSlot (x : Nat) : Bool := isSlot x && !inCache x
    let canFoldCmp (x : Nat) : Bool := isUncachedSlot x && !natMem x reused
    let hasGprAt (x : Nat) : Bool :=
      (match fc.homeArr.getD x .none with | .gpr _ => true | _ => false) || inCache x
    let tryAlu {n : Nat} (isAddSub : Bool) (code : OpCode [.bits n, .bits n] [.bits n])
        (a b : Arg VNat (.bits n)) : List Nat :=
      let aluOk (memRhs : Bool) : Bool := isStdBitWidth n &&
        (r0?.map fun r => (I.gpr.aluMem n code memRhs (.baseDisp fc.spReg 0) (.gpr r) r).isSome
          ).getD false
      let sameReg (src : Nat) : Bool :=
        match fc.homeArr.getD nv0 .none, fc.homeArr.getD src .none with
        | .gpr rd, .gpr rs => Nat.beq rd rs
        | _, _ => false
      match a, b with
      | .var x, .var y =>
        if isUncachedSlot y && hasGprAt x && aluOk true && (!inLa x || sameReg x) then [y]
        else if isUncachedSlot x && hasGprAt y && aluOk false && (!inLa y || sameReg y)
          then [x]
        else []
      | .var x, .imm _ =>
        if isUncachedSlot x && aluOk false && (!isAddSub || !inLa x) then [x] else []
      | .imm _, .var y =>
        if isUncachedSlot y && aluOk true && (!isAddSub || !inLa y) then [y] else []
      | _, _ => []
    let { sig := _, code, args } := op
    match code, args with
    | .cmp co (.bits n) .bool _, (a, b, ()) =>
      let pdProbe? (r : I.Reg) : PDst I.Reg I.VReg I.Cond .bool :=
        match fc.homeArr.getD nv0 .none with | .flag cc => .flag cc | _ => .gpr r
      let cmpOk (co' : CmpOp) : Bool := I.supportsCmpMem (.bits n) && isStdBitWidth n &&
        (r0?.map fun r => (I.gpr.cmpMem co' n (.baseDisp fc.spReg 0) (.imm 0#n)
          (pdProbe? r)).isSome).getD false
      match a, b with
      | .var x, .var y =>
        if Nat.beq x y then []
        else if canFoldCmp x && cmpOk co && (!inLa x || !canFoldCmp y) then [x]
        else if canFoldCmp y && cmpOk co.swap then [y]
        else []
      | .var x, .imm _ => if canFoldCmp x && cmpOk co then [x] else []
      | .imm _, .var y => if canFoldCmp y && cmpOk co.swap then [y] else []
      | _, _ => []
    | .add (.bits n), (a, b, ()) => tryAlu true (.add (.bits n)) a b
    | .sub (.bits n), (a, b, ()) => tryAlu true (.sub (.bits n)) a b
    | .mul (.bits n), (a, b, ()) => tryAlu false (.mul (.bits n)) a b
    | .and (.bits n), (a, b, ()) => tryAlu false (.and (.bits n)) a b
    | .or  (.bits n), (a, b, ()) => tryAlu false (.or  (.bits n)) a b
    | .xor (.bits n), (a, b, ()) => tryAlu false (.xor (.bits n)) a b
    | _, _ => []
private def emitLetStepFast {I : Isa} (fc : FastEmitCtx I) (r0 r1 : Option I.Reg)
    (ip nv0 : Nat) (defs la : List Nat) {ts : List Ty} (op : Op VNat ts)
    (anySlot : Bool) (noLoad : List Nat) (mvs0 : List I.Move)
    (gC1 vC1 : List (Nat × Nat)) (df1 : List (Nat × Nat × Nat))
    (vDf1 : List (Nat × Nat × SlotWidth × Nat))
    (evAfter sv usedCs : List Nat) (dA : Array (Option I.Loc))
    (pA : Array (Option (PreStep I.Reg I.VReg I.Cond)))
    (vA : Array (Option VariantHint)) :
    Array (Option I.Loc) × Array (Option (PreStep I.Reg I.VReg I.Cond)) ×
      Array (Option VariantHint) × Pend × List Nat × List (Nat × Nat) × List (Nat × Nat) :=
  let gC1Live := if gC1.isEmpty then []
    else gC1.lfilter fun (x, _) => !natMem x defs && natMem x la
  let prefVar? :=
    if anySlot && (fc.distinctOpsArr.getD ip none).isNone then prefOpVarSkip op la noLoad else none
  let (destArr, gSt', vSt', wG, wV) := allocDefsFast fc usedCs defs la
    prefVar? gC1 gC1Live (vC1.lmap Prod.snd) dA evAfter (df1.lmap (·.2.2)) ip
  let (mvs1, df2) := flushDfFast fc (natMem ·.2.2 wG) mvs0 df1
  let (mvs, vDf2) := flushVDfFast fc (natMem ·.2.2.2 wV) mvs1 vDf1
  let var' := match r0, r1, vA.getD ip none, destArr.getD nv0 none with
    | some a0, some a1, none, some (.gpr rd) =>
      let ra? := (opImmSrcVar op).bind fun a =>
        match fc.homeArr.getD a .none with
        | .gpr ra => some (fc.gRegArr.getD ra fc.spReg)
        | _ => (gC1.lfind? (fun (y, _) => Nat.beq y a)).map
            fun (_, ra) => fc.gRegArr.getD ra fc.spReg
      match tryDispHint I a0 a1 op rd ra? with
      | some vh => setArr vA ip (some vh)
      | none => vA
    | _, _, _, _ => vA
  let gC2 := if wG.isEmpty then gC1Live else gC1Live.lfilter fun (_, r) => !natMem r wG
  let vC2 := if vC1.isEmpty then []
    else vC1.lfilter fun (x, v) => natMem x la && !natMem v wV
  let eagerDefs := defs.lfilter (isEagerBkArr fc.bkArr)
  let sv' := if eagerDefs.isEmpty then sv else union sv eagerDefs
  (destArr, recordPreFast ip (fc.clrAtArr.getD ip false) mvs pA, var',
    { gSt := gSt', vSt := vSt', gDf := df2, vDf := vDf2 }, sv', gC2, vC2)
private def filterSlot64Gpr {I : Isa} (fc : FastEmitCtx I) (xs : List Nat) : List Nat :=
  xs.lfilter fun x => !(fc.banksArr.getD x .gpr).isVec && isSlot64Arr fc.homeArr x
private partial def mustReadSlotsBoth {I : Isa} (fc : FastEmitCtx I) : Nat → Nat → Tree → List Nat
  | 0, _, _ => []
  | steps, jd, .skip _ _ k | steps, jd, .group _ _ k => mustReadSlotsBoth fc steps jd k
  | steps + 1, jd, .let_ _ ip _ _ op k =>
    filterSlot64Gpr fc ((fc.addrDepsArr.getD ip none).getD (opVarIds op)) ++
      mustReadSlotsBoth fc steps jd k
  | steps + 1, jd, .load _ ip _ _ a k =>
    filterSlot64Gpr fc ((fc.addrDepsArr.getD ip none).getD (argVarIds a)) ++
      mustReadSlotsBoth fc steps jd k
  | steps + 1, jd, .store _ ip _ v a k =>
    let ops := match fc.rmwDepsArr.getD ip none with
      | some ds => ds
      | none => dedup (argVarIds v ++ (fc.addrDepsArr.getD ip none).getD (argVarIds a))
    filterSlot64Gpr fc ops ++ mustReadSlotsBoth fc steps jd k
  | _, 0, .jnz _ _ cx _ _ _ => filterSlot64Gpr fc [cx]
  | steps + 1, jd + 1, .jnz _ _ cx _ t e =>
    let rt := mustReadSlotsBoth fc steps jd t
    let re := mustReadSlotsBoth fc steps jd e
    filterSlot64Gpr fc [cx] ++ dedup (rt.lfilter (natMem · re))
  | _, _, .call _ _ _ _ _ _ args _ | _, _, .jump _ _ _ _ args | _, _, .ret _ _ _ args
  | _, _, .exit _ _ _ _ args => filterSlot64Gpr fc (tupVarIds args)
  | _, _, .stop _ => []
private partial def mustReadSlotsStraight {I : Isa} (fc : FastEmitCtx I) : Nat → Tree → List Nat
  | 0, _ => []
  | steps, .skip _ _ k | steps, .group _ _ k => mustReadSlotsStraight fc steps k
  | steps + 1, .let_ _ ip _ _ op k =>
    filterSlot64Gpr fc ((fc.addrDepsArr.getD ip none).getD (opVarIds op)) ++
      mustReadSlotsStraight fc steps k
  | steps + 1, .load _ ip _ _ a k =>
    filterSlot64Gpr fc ((fc.addrDepsArr.getD ip none).getD (argVarIds a)) ++
      mustReadSlotsStraight fc steps k
  | steps + 1, .store _ ip _ v a k =>
    let ops := match fc.rmwDepsArr.getD ip none with
      | some ds => ds
      | none => dedup (argVarIds v ++ (fc.addrDepsArr.getD ip none).getD (argVarIds a))
    filterSlot64Gpr fc ops ++ mustReadSlotsStraight fc steps k
  | steps + 1, .jnz lv ip cx i t e =>
    let both := mustReadSlotsBoth fc (steps + 1) 2 (.jnz lv ip cx i t e)
    let hot := match fc.brWArr.getD ip none with
      | some (m, mT, mE) =>
        if Nat.ble (8 * mT) m then mustReadSlotsStraight fc steps e
        else if Nat.ble (8 * mE) m then mustReadSlotsStraight fc steps t
        else []
      | none => []
    both ++ hot
  | _, .call _ _ _ _ _ _ args _ | _, .jump _ _ _ _ args | _, .ret _ _ _ args
  | _, .exit _ _ _ _ args => filterSlot64Gpr fc (tupVarIds args)
  | _, .stop _ => []
private def pickPreloadExtras {I : Isa} (fc : FastEmitCtx I)
    (uCs lv evAfter ops noLoad : List Nat) (pd : Pend) (gC : List (Nat × Nat))
    (clobMask : UInt64) (maxExtra : Nat) (cands : List Nat) : List Nat :=
  if !Nat.ble 12 fc.c.nGpr || !fc.c.cfg.sink || cands.isEmpty then []
  else
    let isCached (x : Nat) : Bool :=
      gC.lany (fun (y, _) => Nat.beq y x) || pd.gSt.lany (fun (y, _, _) => Nat.beq y x)
    let pool := dedup (cands.lfilter fun y =>
      natMem y lv && !natMem y ops && !natMem y noLoad && !isCached y)
    if pool.isEmpty then []
    else
      let (gmIp, _) := homeMasks fc.homeArr lv evAfter []
      let gcMask := gC.lfoldl (fun m (_, r) => m ||| regBit r) 0
      let stMask := pd.gSt.lfoldl (fun m (_, _, r) => m ||| regBit r) 0
      let busy := gmIp ||| gcMask ||| stMask ||| clobMask
      let nFree := (fc.c.gAlloc ++ uCs).lfoldl
        (fun n r => if !hasBit busy r then n + 1 else n) 0
      let nOpsNeed := (dedup ops).lfoldl (fun n x =>
        if !(fc.banksArr.getD x .gpr).isVec && isSlot64Arr fc.homeArr x &&
            !natMem x noLoad && !isCached x then n + 1
        else n) 0
      if nFree ≤ nOpsNeed + 2 then []
      else pool.take (min maxExtra (nFree - nOpsNeed - 2))
private def hasUncachedSlot64 {I : Isa} (fc : FastEmitCtx I) (ops noLoad : List Nat)
    (pd : Pend) (gC : List (Nat × Nat)) : Bool :=
  ops.lany fun x =>
    !(fc.banksArr.getD x .gpr).isVec && isSlot64Arr fc.homeArr x && !natMem x noLoad &&
      !gC.lany (fun (y, _) => Nat.beq y x) && !pd.gSt.lany (fun (y, _, _) => Nat.beq y x)
private instance {I : Isa} : Inhabited (FastEmitSt I) :=
  ⟨⟨#[], #[], #[], #[], [], [], [], [], []⟩⟩

@[noinline] private def emitAllocFastOne {I : Isa} (fc : FastEmitCtx I)
    (go : Tree → Pend → List Nat → List Nat → List (Nat × Nat) → List (Nat × Nat) →
      FastEmitSt I → FastEmitSt I)
    (l : Nat) (ps : List (Nat × Ty)) (b : Tree) : FastEmitSt I → FastEmitSt I
  | ⟨dA, pA, eA, vA, uCs, cin, evA, lA, njt⟩ =>
    let lv := fc.lTrieArr.getD l []
    let lvSet := fc.lTrieSetArr.getD l {}
    let pvars := ps.lmap Prod.fst
    let rin := fc.regInArr.getD l []
    let evL := fc.evInArr.getD l []
    let lvNotEv := if evL.isEmpty then lv else lv.lfilter (!natMem · evL)
    let bClob :=
      if Nat.ble 12 fc.c.nGpr && fc.c.cfg.sink then (scanBlkDefMask fc.homeArr true 0 0 b).2 else 0
    let (plocs, pids, cs') := pickPlocsFast fc lvNotEv pvars uCs (rin.lmap (·.2.1)) bClob
    let liveL : List (SymArg × I.Loc) := lv.lfoldr (fun x acc =>
      match fc.homeArr.getD x .none with
      | .gpr r =>
        if natMem x evL then
          match fc.bkArr.getD x none with
          | some (sb, sw, _) => (.var x, .slot sb sw) :: acc
          | none => (.var x, .gpr (fc.gRegArr.getD r fc.spReg)) :: acc
        else
          let acc := match fc.bkArr.getD x none with
            | some (sb, sw, true) => (.var x, .slot sb sw) :: acc | _ => acc
          (.var x, .gpr (fc.gRegArr.getD r fc.spReg)) :: acc
      | .vec v =>
        match fc.vRegArr.getD v none with
        | some vr =>
          let acc := match fc.bkArr.getD x none with
            | some (sb, sw, true) => (.var x, .slot sb sw) :: acc | _ => acc
          (.var x, .vec vr) :: acc
        | none => acc
      | .flag cc => (.var x, .flag cc) :: acc
      | .slot s w =>
        if (fc.vecRematArr.getD x none).isSome then acc
        else match rin.lfind? fun (y, _, _) => Nat.beq y x with
          | some (_, r, inS) =>
            let acc := if inS then (.var x, .slot s w) :: acc else acc
            (.var x, .gpr (fc.gRegArr.getD r fc.spReg)) :: acc
          | none => (.var x, .slot s w) :: acc
      | .none => acc) []
    let eagerLv := lv.lfilter (isEagerBkArr fc.bkArr)
    let initSv := if eagerLv.isEmpty then evL else union eagerLv evL
    let inDf := rin.lfilterMap fun (x, r, inS) =>
      match inS, fc.homeArr.getD x .none with
      | false, .slot s _ => some (x, s, r)
      | _, _ => none
    let paramCache := (pvars.zip pids).lfilterMap fun (p, ao) =>
      match ao, fc.homeArr.getD p .none with
      | some (.inl r), .slot _ .w64 =>
        if natMem p b.lv then some (p, r) else none
      | _, _ => none
    let rinCache := paramCache ++ rin.lfilterMap fun (x, r, _) =>
      if lvSet.contains x then some (x, r) else none
    go b { pendFromArrivalsFast fc.homeArr fc.bkArr pvars pids with gDf := inDf }
      evL initSv rinCache []
      ⟨dA, pA, setArr eA l (some { live := liveL, ploc := plocs }), vA,
        cs', cin, evA, lA, njt⟩
private partial def emitAllocFast {I : Isa} (fc : FastEmitCtx I) (r0 r1 : Option I.Reg) :
    Tree → Pend → List Nat → List Nat → List (Nat × Nat) → List (Nat × Nat) →
    FastEmitSt I → FastEmitSt I
  | .let_ lv ip nv0 ts op k, pd, ev, sv, gC, vC, ⟨dA, pA, eA, vA, uCs, cin, evA, lA, njt⟩ =>
    if fc.vecElideIpSet.contains ip then
      let defs := match ts with | [_] => [nv0] | _ => (List.range ts.length).lmap (nv0 + ·)
      let inLa (y : Nat) : Bool := !natMem y defs && natMem y k.lv
      let (mvs0, gC1, vC1, df1, vDf1) := buildPreFast fc uCs lv inLa [] pd [] [] [] gC vC [] ev
      let gC2 := if gC1.isEmpty then [] else gC1.lfilter fun (x, _) => inLa x
      let vC2 := if vC1.isEmpty then [] else vC1.lfilter fun (x, _) => inLa x
      emitAllocFast fc r0 r1 k { gDf := df1, vDf := vDf1 } ev sv gC2 vC2
        ⟨dA, recordPreFast ip (fc.clrAtArr.getD ip false) mvs0 pA,
          eA, vA, uCs, cin, evA, lA, njt⟩
    else
    let ops := (fc.addrDepsArr.getD ip none).getD (opVarIds op)
    let rl := if ev.isEmpty then [] else ops.lfilter (natMem · ev)
    let evAfter := if rl.isEmpty then ev else eraseMany rl ev
    let (rlWG, rlWV) := if rl.isEmpty then ([], []) else splitReloadRegsFast fc.homeArr rl
    let defs := match ts with | [_] => [nv0] | _ => (List.range ts.length).lmap (nv0 + ·)
    let inLa (y : Nat) : Bool := !natMem y defs && natMem y k.lv
    let anySlot := defs.lany fun x => match fc.homeArr.getD x .none with
      | .slot _ _ | .none => true | _ => false
    let zextShare? : Option (Nat × Option Nat) :=
      (fc.zextElideArr.getD ip none).bind fun zx =>
        match fc.homeArr.getD zx .none, fc.homeArr.getD nv0 .none with
        | .gpr rx, .gpr ry =>
          if Nat.beq rx ry && (fc.bkArr.getD zx none).isNone &&
              (fc.bkArr.getD nv0 none).isNone then
            some (rx, none)
          else none
        | .slot sx .w64, .slot sy .w64 =>
          if Nat.beq sx sy then some (0, some sy) else none
        | _, _ => none
    let defAvoidG := gprHomeMask fc.homeArr defs
    match zextShare? with
    | some (rx0, slotOpt) =>
      let (mvs0, gC1, vC1, df1, vDf1) := buildPreFast fc uCs lv inLa ops pd
        (splitMovesFast fc false rl) rlWG rlWV gC vC [] evAfter false defAvoidG
      let shareOk? : Option (Nat × Option Nat) := match slotOpt with
        | none => some (rx0, none)
        | some sy =>
          let zx := (fc.zextElideArr.getD ip none).getD 0
          (gC1.lfind? fun (u, _) => Nat.beq u zx).map fun (_, rx) => (rx, some sy)
      match shareOk? with
      | some (rx, slotOpt') =>
        let destArr := setArr dA nv0 (some (.gpr (fc.gRegArr.getD rx fc.spReg)))
        let { sig := _, code, args := _ } := op
        let isTrunc : Bool := match code with | .trunc _ _ => true | _ => false
        let vA' := if isTrunc then setArr vA ip (some .noFlags) else vA
        let (gSt', df2, gC2) :
            List (Nat × Nat × Nat) × List (Nat × Nat × Nat) × List (Nat × Nat) :=
          match slotOpt' with
          | none => ([], df1, gC1.lfilter fun (x, _) => natMem x k.lv)
          | some sy =>
            if fc.c.cfg.sink then
              let df' := if natMem nv0 k.lv then (nv0, sy, rx) :: df1 else df1
              let gc' := (if natMem nv0 k.lv then [(nv0, rx)] else []) ++
                gC1.lfilter fun (x, _) => natMem x k.lv
              ([], df', gc')
            else
              let gS := if natMem nv0 k.lv then [(nv0, sy, rx)] else []
              (gS, df1, gC1.lfilter fun (x, _) => natMem x k.lv)
        let vC2 := vC1.lfilter fun (x, _) => natMem x k.lv
        emitAllocFast fc r0 r1 k { gSt := gSt', gDf := df2, vDf := vDf1 } evAfter sv gC2 vC2
          ⟨destArr, recordPreFast ip (fc.clrAtArr.getD ip false) mvs0 pA,
            eA, vA', uCs, cin, evA, lA, njt⟩
      | none =>
        let reused := fc.regionReusedArr.getD ip []
        let noLoad :=
          if ops.lany (isSlot64Arr fc.homeArr) then
            (slotOpNoLoadFast fc r0 lv inLa pd rl gC ip nv0 op reused).lfilter (!natMem · reused)
          else []
        let (mvs0, gC1, vC1, df1, vDf1) :=
          if noLoad.isEmpty then (mvs0, gC1, vC1, df1, vDf1)
          else buildPreFast fc uCs lv inLa ops pd
            (splitMovesFast fc false rl) rlWG rlWV gC vC noLoad evAfter false defAvoidG
        let (dA1, pA1, vA1, pd1, sv', gC2, vC2) := emitLetStepFast fc r0 r1 ip nv0 defs k.lv
          op anySlot noLoad mvs0 gC1 vC1 df1 vDf1 evAfter sv uCs dA pA vA
        emitAllocFast fc r0 r1 k pd1 evAfter sv' gC2 vC2
          ⟨dA1, pA1, eA, vA1, uCs, cin, evA, lA, njt⟩
    | none =>
      let reused := fc.regionReusedArr.getD ip []
      let noLoad :=
        if ops.lany (isSlot64Arr fc.homeArr) then
          (slotOpNoLoadFast fc r0 lv inLa pd rl gC ip nv0 op reused).lfilter (!natMem · reused)
        else []
      let (imK, umK) := fc.contClobArr.getD ip (0, 0)
      let avPre := defAvoidG ||| imK
      let avLoad := defAvoidG ||| umK
      let hasUnc := hasUncachedSlot64 fc ops noLoad pd gC
      let extras :=
        if hasUnc then
          pickPreloadExtras fc uCs lv evAfter ops noLoad pd gC avPre 4
            (mustReadSlotsStraight fc 14 k)
        else []
      let (mvs0, gC1, vC1, df1, vDf1) := buildPreFast fc uCs lv inLa (ops ++ extras) pd
        (splitMovesFast fc false rl) rlWG rlWV gC vC noLoad evAfter false
        (if (hasUnc || !extras.isEmpty) && Nat.ble 12 fc.c.nGpr then avLoad else defAvoidG)
        avPre defAvoidG
      let (dA1, pA1, vA1, pd1, sv', gC2, vC2) := emitLetStepFast fc r0 r1 ip nv0 defs k.lv
        op anySlot noLoad mvs0 gC1 vC1 df1 vDf1 evAfter sv uCs dA pA vA
      emitAllocFast fc r0 r1 k pd1 evAfter sv' gC2 vC2
        ⟨dA1, pA1, eA, vA1, uCs, cin, evA, lA, njt⟩
  | .load lv ip x ty a k, pd, ev, sv, gC, vC, ⟨dA, pA, eA, vA, uCs, cin, evA, lA, njt⟩ =>
    let ops := (fc.addrDepsArr.getD ip none).getD (argVarIds a)
    let rl := if ev.isEmpty then [] else ops.lfilter (natMem · ev)
    let evAfter := if rl.isEmpty then ev else eraseMany rl ev
    let (rlWG, rlWV) := if rl.isEmpty then ([], []) else splitReloadRegsFast fc.homeArr rl
    let inLa (y : Nat) : Bool := !Nat.beq y x && natMem y k.lv
    let defAvoidG := gprHomeMask fc.homeArr [x]
    let (imK, umK) := fc.contClobArr.getD ip (0, 0)
    let avPre := defAvoidG ||| imK
    let avLoad := defAvoidG ||| umK
    let hasUnc := hasUncachedSlot64 fc ops [] pd gC
    let extras :=
      if hasUnc then
        pickPreloadExtras fc uCs lv evAfter ops [] pd gC avPre 4 (mustReadSlotsStraight fc 14 k)
      else []
    let (mvs0, gC1, vC1, df1, vDf1) := buildPreFast fc uCs lv inLa (ops ++ extras) pd
      (splitMovesFast fc false rl) rlWG rlWV gC vC [] evAfter false
      (if (hasUnc || !extras.isEmpty) && Nat.ble 12 fc.c.nGpr then avLoad else defAvoidG)
      avPre defAvoidG
    let vA1 :=
      let rec nextLd : Tree → Option (Nat × Ty × Arg VNat i64)
        | .skip _ _ k' => nextLd k'
        | .load _ ip2 _ ty2 a2 _ => some (ip2, ty2, a2)
        | _ => none
      match a, nextLd k with
      | .var ax, some (ip2, ty2, .var ax2) =>
        if ty == ty2 && (ty == .bits 32 || ty == .bits 64) then
          let step : BitVec 64 := if ty == .bits 64 then 8#64 else 4#64
          let (b1, d1) := (fc.addImmArr.getD ax none).getD (ax, 0#64)
          let (b2, d2) := (fc.addImmArr.getD ax2 none).getD (ax2, 0#64)
          let baseLive := natMem b1 lv && match fc.homeArr.getD b1 .none with
            | .gpr _ => !natMem b1 evAfter
            | _ => gC1.lany fun (y, _) => Nat.beq y b1
          if Nat.beq b1 b2 && baseLive && (d2 == d1 + step || d1 == d2 + step) then
            let vA' := if !Nat.beq ax b1 && (vA.getD ip none).isNone && I.supportsAddrDisp ty d1
              then setArr vA ip (some (.disp (Int64.ofBitVec d1))) else vA
            if !Nat.beq ax2 b2 && (vA'.getD ip2 none).isNone && I.supportsAddrDisp ty d2
              then setArr vA' ip2 (some (.disp (Int64.ofBitVec d2))) else vA'
          else vA
        else vA
      | _, _ => vA
    let gC1Live := if gC1.isEmpty then []
      else gC1.lfilter fun (y, _) => !Nat.beq y x && natMem y k.lv
    let (destArr, gSt', vSt', wG, wV) := allocDefsFast fc uCs [x] k.lv none
      gC1 gC1Live (vC1.lmap Prod.snd) dA evAfter (df1.lmap (·.2.2)) ip
    let (mvs1, df2) := flushDfFast fc (natMem ·.2.2 wG) mvs0 df1
    let (mvs, vDf2) := flushVDfFast fc (natMem ·.2.2.2 wV) mvs1 vDf1
    let gC2 := if wG.isEmpty then gC1Live else gC1Live.lfilter fun (_, r) => !natMem r wG
    let vC2 := if vC1.isEmpty then []
      else vC1.lfilter fun (y, v) => natMem y k.lv && !natMem v wV
    let sv' := if isEagerBkArr fc.bkArr x then union sv [x] else sv
    emitAllocFast fc r0 r1 k { gSt := gSt', vSt := vSt', gDf := df2, vDf := vDf2 }
      evAfter sv' gC2 vC2
      ⟨destArr, recordPreFast ip (fc.clrAtArr.getD ip false) mvs pA,
        eA, vA1, uCs, cin, evA, lA, njt⟩
  | .store lv ip ty v a k, pd, ev, sv, gC, vC, ⟨dA, pA, eA, vA, uCs, cin, evA, lA, njt⟩ =>
    let ops := match fc.rmwDepsArr.getD ip none with
      | some ds => ds
      | none => dedup (argVarIds v ++ (fc.addrDepsArr.getD ip none).getD (argVarIds a))
    let rl := if ev.isEmpty then [] else ops.lfilter (natMem · ev)
    let evAfter := if rl.isEmpty then ev else eraseMany rl ev
    let (rlWG, rlWV) := if rl.isEmpty then ([], []) else splitReloadRegsFast fc.homeArr rl
    let inLa (y : Nat) : Bool := natMem y k.lv
    let (imK, umK) := fc.contClobArr.getD ip (0, 0)
    let hasUnc := hasUncachedSlot64 fc ops [] pd gC
    let extras :=
      if hasUnc then
        pickPreloadExtras fc uCs lv evAfter ops [] pd gC imK 4 (mustReadSlotsStraight fc 14 k)
      else []
    let (mvs0, gC1, vC10, df1, vDf1) := buildPreFast fc uCs lv inLa (ops ++ extras) pd
      (splitMovesFast fc false rl) rlWG rlWV gC vC [] evAfter false
      (if (hasUnc || !extras.isEmpty) && Nat.ble 12 fc.c.nGpr then umK else 0)
    let (mvs, vC1, vDf2) := match v, vecWidth? I ty with
      | .imm cVal, some w =>
        let (_, vmIp) := homeMasks fc.homeArr lv [] evAfter
        let cachedVMask := vC10.lfoldl (fun m (p : Nat × Nat) => m ||| regBit p.2) 0
        match (freshMaskAvoid fc.c.vAlloc vmIp cachedVMask).bind fun vi =>
            (fc.vRegArr.getD vi none).map (vi, ·) with
        | some (vi, vr) =>
          let (mvsF, vDf2) := flushVDfFast fc (Nat.beq ·.2.2.2 vi) mvs0 vDf1
          (mvsF ++ [Move.vmovi w vr ((toBits ty cVal).setWidth 512)],
            vC10.lfilter fun (p : Nat × Nat) => !Nat.beq p.2 vi, vDf2)
        | none => (mvs0, vC10, vDf1)
      | _, _ => (mvs0, vC10, vDf1)
    let vA1 :=
      let rec nextSt : Tree → Option (Nat × Ty × Arg VNat i64)
        | .skip _ _ k' => nextSt k'
        | .store _ ip2 ty2 _ a2 _ => some (ip2, ty2, a2)
        | _ => none
      match a, nextSt k with
      | .var ax, some (ip2, ty2, .var ax2) =>
        if ty == ty2 && (ty == .bits 32 || ty == .bits 64) then
          let step : BitVec 64 := if ty == .bits 64 then 8#64 else 4#64
          let (b1, d1) := (fc.addImmArr.getD ax none).getD (ax, 0#64)
          let (b2, d2) := (fc.addImmArr.getD ax2 none).getD (ax2, 0#64)
          let baseLive := natMem b1 lv && match fc.homeArr.getD b1 .none with
            | .gpr _ => !natMem b1 evAfter
            | _ => gC1.lany fun (y, _) => Nat.beq y b1
          if Nat.beq b1 b2 && baseLive && (d2 == d1 + step || d1 == d2 + step) then
            let vA' := if !Nat.beq ax b1 && (vA.getD ip none).isNone && I.supportsAddrDisp ty d1
              then setArr vA ip (some (.disp (Int64.ofBitVec d1))) else vA
            if !Nat.beq ax2 b2 && (vA'.getD ip2 none).isNone && I.supportsAddrDisp ty d2
              then setArr vA' ip2 (some (.disp (Int64.ofBitVec d2))) else vA'
          else vA
        else vA
      | _, _ => vA
    let gC2 := if gC1.isEmpty then [] else gC1.lfilter fun (y, _) => natMem y k.lv
    let vC2 := if vC1.isEmpty then [] else vC1.lfilter fun (y, _) => natMem y k.lv
    emitAllocFast fc r0 r1 k { gDf := df1, vDf := vDf2 } evAfter sv gC2 vC2
      ⟨dA, recordPreFast ip (fc.clrAtArr.getD ip false) mvs pA,
        eA, vA1, uCs, cin, evA, lA, njt⟩
  | .call lv ip nv0 _ _ bs _ k, pd, ev, sv, gC, vC,
      ⟨dA, pA, eA, vA, uCs, cin, evA, lA, njt⟩ =>
    let defs := (List.range bs.length).lmap (nv0 + ·)
    let laAfter := eraseMany defs k.lv
    let isCallClob (x : Nat) : Bool :=
      match fc.homeArr.getD x .none with
      | .gpr r => Nat.blt r fc.c.nGpr || !natMem r uCs
      | .vec _ => true
      | _ => false
    let la := laAfter.lfilter fun x => (fc.bkArr.getD x none).isSome && isCallClob x
    let sav := la.lfilter fun x => !natMem x ev && !natMem x sv
    let (mvs0, gC1, _, df1, vDf1) := buildPreFast fc uCs lv (natMem · laAfter) [] pd
      (splitMovesFast fc true sav) [] [] gC vC [] ev
    let (mvs1, _) := flushDfFast fc (fun _ => true) mvs0 df1
    let (mvs, _) := flushVDfFast fc (fun _ => true) mvs1 vDf1
    let arr := match I.assignRets bs with
      | some locs => abiIdList fc.c.allGpr fc.c.allVec locs | none => []
    let sv' := union (union sv sav) (defs.lfilter (isEagerBkArr fc.bkArr))
    let defG := gprHomesArr fc.homeArr defs
    let gC' := gC1.lfilter fun (y, r) =>
      natMem y laAfter && natMem r uCs && !natMem r defG
    emitAllocFast fc r0 r1 k (pendFromArrivalsFast fc.homeArr fc.bkArr defs arr)
      (union ev la) sv' gC' []
      ⟨dA, recordPreFast ip (fc.clrAtArr.getD ip false) mvs pA,
        eA, vA, uCs, cin, evA, lA, njt⟩
  | .jnz lv ip cx _ t e, pd, ev, sv, gC, vC, ⟨dA, pA, eA, vA, uCs, cin, evA, lA, njt⟩ =>
    let rl := if natMem cx ev then [cx] else []
    let ev' := eraseMany rl ev
    let (rlWG, rlWV) := splitReloadRegsFast fc.homeArr rl
    let laAfter := unionFast t.lv e.lv
    let noLoad := match fc.homeArr.getD cx .none with
      | .slot _ .w64 =>
        if (I.gpr.jnzMem (.baseDisp fc.spReg 0) false "").isSome then [cx] else []
      | _ => []
    let umTE := (fc.contClobArr.getD ip (0, 0)).2
    let bothSlots :=
      if Nat.ble 12 fc.c.nGpr && fc.c.cfg.sink then
        let rt := mustReadSlotsBoth fc 16 2 t
        if rt.isEmpty then [] else dedup (rt.lfilter (natMem · (mustReadSlotsBoth fc 16 2 e)))
      else []
    let extras := pickPreloadExtras fc uCs lv ev' [cx] noLoad pd gC umTE 4 bothSlots
    let (mvs0, gC1, vC1, df1, vDf1) := buildPreFast fc uCs lv (natMem · laAfter) (cx :: extras) pd
      (splitMovesFast fc false rl) rlWG rlWV gC vC noLoad ev' false
      (if extras.isEmpty then 0 else umTE)
    let (mvs1, df2) := flushDfFast fc (fun d => !sinkOkFast fc ip t e d.1) mvs0 df1
    let (mvs, vDf2) := flushVDfFast fc (fun d => !sinkOkFast fc ip t e d.1) mvs1 vDf1
    let eSet? := if e.lv.length > 4 then some (hashSetOfList e.lv) else none
    let tSet? := if t.lv.length > 4 then some (hashSetOfList t.lv) else none
    let inArm (s? : Option (Std.HashSet Nat)) (al : List Nat) (x : Nat) : Bool :=
      match s? with | some s => s.contains x | none => natMem x al
    let armEvict (key : Nat) (s? : Option (Std.HashSet Nat)) (al : List Nat) :
        List Nat × List (Nat × Nat × Nat) :=
      let xs := (fc.armEvAtMap.getD key []).lfilter fun x => inArm s? al x && !natMem x ev'
      (xs, xs.lfilterMap fun x =>
        if natMem x sv then none
        else match fc.homeArr.getD x .none, fc.bkArr.getD x none with
          | .gpr r, some (b, _, _) => some (x, b, r)
          | _, _ => none)
    let (xsE, stE) := armEvict (2 * ip) eSet? e.lv
    let (xsT, stT) := armEvict (2 * ip + 1) tSet? t.lv
    let st1 := emitAllocFast fc r0 r1 e
      { gDf := df2.lfilter fun (y, _, _) => inArm eSet? e.lv y,
        vDf := vDf2.lfilter fun (y, _, _, _) => inArm eSet? e.lv y, gSt := stE }
      (union ev' xsE) (union sv xsE)
      (gC1.lfilter fun (y, _) => inArm eSet? e.lv y)
      (vC1.lfilter fun (y, _) => inArm eSet? e.lv y)
      ⟨dA, recordPreFast ip (fc.clrAtArr.getD ip false) mvs pA,
        eA, vA, uCs, cin, evA, lA, njt⟩
    emitAllocFast fc r0 r1 t
      { gDf := df2.lfilter fun (y, _, _) => inArm tSet? t.lv y,
        vDf := vDf2.lfilter fun (y, _, _, _) => inArm tSet? t.lv y, gSt := stT }
      (union ev' xsT) (union sv xsT)
      (gC1.lfilter fun (y, _) => inArm tSet? t.lv y)
      (vC1.lfilter fun (y, _) => inArm tSet? t.lv y) st1
  | .skip lv ip k, pd, ev, sv, gC, vC, ⟨dA, pA, eA, vA, uCs, cin, evA, lA, njt⟩ =>
    let (mvs, gC1, vC1, df1, vDf1) :=
      buildPreFast fc uCs lv (natMem · k.lv) [] pd [] [] [] gC vC [] ev
    let sameLv := Nat.beq lv.length k.lv.length
    let gC2 := if sameLv || gC1.isEmpty then gC1 else gC1.lfilter fun (y, _) => natMem y k.lv
    let vC2 := if sameLv || vC1.isEmpty then vC1 else vC1.lfilter fun (y, _) => natMem y k.lv
    emitAllocFast fc r0 r1 k { gDf := df1, vDf := vDf1 } ev sv gC2 vC2
      ⟨dA, recordPreFast ip (fc.clrAtArr.getD ip false) mvs pA,
        eA, vA, uCs, cin, evA, lA, njt⟩
  | .jump lv ip j _ args, pd, ev, sv, gC, vC, ⟨dA, pA, eA, vA, uCs, cin0, evA0, lA0, njt⟩ =>
    let evJ := fc.evInArr.getD j []
    let lvJ := fc.lTrieArr.getD j []
    let lvJSet := fc.lTrieSetArr.getD j {}
    let argIds := tupVarIds args
    let rl := if ev.isEmpty then [] else lv.lfilter fun x =>
      natMem x ev && (natMem x argIds || !natMem x evJ)
    let evAfter := if rl.isEmpty then ev else eraseMany rl ev
    let (lvNotEvMask, lvNotEvVecMask) := homeMasks fc.homeArr lv evAfter []
    let savJ := lvJ.lfilter fun x =>
      (fc.bkArr.getD x none).isSome && natMem x evJ && !natMem x ev && !natMem x sv
    let (rlWG, rlWV) := splitReloadRegsFast fc.homeArr rl
    let extraMvs := splitMovesFast fc true savJ ++ splitMovesFast fc false rl
    let ps := fc.bparamsArr.getD j []
    let as := tupArgsToList args
    let needSlotSt := (as.zip ps).lfilterMap fun (ao, p) =>
      if !fc.slotOkArr.getD p false then none
      else match ao, fc.homeArr.getD p .none with
        | some x, .slot s w =>
          match fc.homeArr.getD x .none with
          | .slot s' w' =>
            if isDirectSlotWidth w && Nat.beq s s' && slotWidthEq w w' then some x else none
          | _ => none
        | _, _ => none
    let laAfter := if needSlotSt.isEmpty then lvJ else union lvJ needSlotSt
    let (mvs1, gC1, vC1, df1, vDf1) := buildPreFast fc uCs lv (natMem · laAfter) [] pd
      extraMvs rlWG rlWV gC vC [] evAfter
    let gC1Mask := gC1.lfoldl (fun m (_, r) => m ||| regBit r) lvNotEvMask
    let tmpSafe := !(ps.lany (fc.slotOkArr.getD · false)) ||
      (freshMask (fc.c.gAlloc ++ uCs) gC1Mask).isSome
    let rin := fc.regInArr.getD j []
    let keep (d : Nat × Nat × Nat) : Bool :=
      tmpSafe && !natMem d.1 needSlotSt &&
        rin.lany fun (y, _, inS) => Nat.beq y d.1 && !inS
    let (mvs2, _) := flushDfFast fc (fun d => !keep d) mvs1 df1
    let (mvs0, _) := flushVDfFast fc (fun _ => true) mvs2 vDf1
    let (smvs, jForb?) := jumpSlotMovesFast fc uCs lv lvNotEvMask lvNotEvVecMask j args gC1 vC1
    let njt' := match jForb? with | some fb => (j, fb) :: njt | none => njt
    let jw := fc.jmpWArr.getD ip 0
    let cin := if fc.c.opt then gC1.lfoldl (fun a (y, r) =>
        match fc.homeArr.getD y .none with
        | .slot _ .w64 =>
          if !(fc.banksArr.getD y .gpr).isVec && lvJSet.contains y then
            (j, y, r, df1.lany (fun d => Nat.beq d.1 y), jw) :: a
          else a
        | _ => a) cin0 else cin0
    let evArr := if fc.c.opt then lv.lfoldl (fun a x =>
        if (fc.bkArr.getD x none).isSome && lvJSet.contains x then
          (j, x, natMem x ev, !natMem x ev && !natMem x sv, jw) :: a
        else a) evA0 else evA0
    let latchArr := if !fc.c.opt then lA0 else
      let lw := (if fc.latchIpsArr.getD ip false then 8 else 1) * jw
      (as.zip ps).lfoldl (fun a (ao, p) => match ao with
        | some x =>
          if Nat.beq x p then a
          else
            let r? := match fc.homeArr.getD x .none with
              | .gpr r => some r
              | .slot _ _ => (gC1.lfind? fun (y, _) => Nat.beq y x).map Prod.snd
              | _ => none
            match r? with | some r => (p, r, lw) :: a | none => a
        | none => a) lA0
    let jmpMvs := match smvs with
      | [.movi rd k, .st s rs] =>
        if Nat.ble 12 fc.c.nGpr && rd == rs && !mvs0.isEmpty &&
            mvs0.lall (fun | .st _ r0 => r0 != rd | _ => false) then
          .movi rd k :: (mvs0 ++ [.st s rs])
        else mvs0 ++ smvs
      | _ => mvs0 ++ smvs
    ⟨dA, recordPreFast ip (fc.clrAtArr.getD ip false) jmpMvs pA,
      eA, vA, uCs, cin, evArr, latchArr, njt'⟩
  | .ret lv ip _ _, pd, _, _, gC, vC, ⟨dA, pA, eA, vA, uCs, cin, evA, lA, njt⟩
  | .exit lv ip _ _ _, pd, _, _, gC, vC, ⟨dA, pA, eA, vA, uCs, cin, evA, lA, njt⟩ =>
    let (mvs, _, _, _, _) := buildPreFast fc uCs lv (fun _ => false) [] pd [] [] [] gC vC
    ⟨dA, recordPreFast ip (fc.clrAtArr.getD ip false) mvs pA,
      eA, vA, uCs, cin, evA, lA, njt⟩
  | .stop _, _, _, _, _, _, st => st
  | .group _ bs k, pd, ev, sv, gC, vC, st =>
    foldTB (fun s l ps b => emitAllocFastOne fc (emitAllocFast fc r0 r1) l ps b s)
      (emitAllocFast fc r0 r1 k pd ev sv gC vC st) bs
private partial def blkUseWeightFast {I : Isa} (fc : FastEmitCtx I) (x : Nat) : Tree → Nat
  | .let_ _ ip _ _ op k =>
    let w := if natMem x ((fc.addrDepsArr.getD ip none).getD (opVarIds op)) then
      fc.ipWArr.getD ip 0 else 0
    w + blkUseWeightFast fc x k
  | .load _ ip _ _ a k =>
    let w := if natMem x ((fc.addrDepsArr.getD ip none).getD (argVarIds a)) then
      fc.ipWArr.getD ip 0 else 0
    w + blkUseWeightFast fc x k
  | .store _ ip _ v a k =>
    let ops := match fc.rmwDepsArr.getD ip none with
      | some ds => ds
      | none => dedup (argVarIds v ++ (fc.addrDepsArr.getD ip none).getD (argVarIds a))
    let w := if natMem x ops then fc.ipWArr.getD ip 0 else 0
    w + blkUseWeightFast fc x k
  | .call _ ip _ _ _ _ args k =>
    let w := if natMem x (tupVarIds args) then fc.ipWArr.getD ip 0 else 0
    w + blkUseWeightFast fc x k
  | .jnz _ ip cx _ t e =>
    let w := if Nat.beq cx x then match fc.brWArr.getD ip none with
      | some (bw, _, _) => bw | none => 0 else 0
    w + blkUseWeightFast fc x t + blkUseWeightFast fc x e
  | .skip _ _ k | .group _ _ k => blkUseWeightFast fc x k
  | .jump _ ip _ _ args => if natMem x (tupVarIds args) then fc.jmpWArr.getD ip 0 else 0
  | .ret _ ip _ vs => if natMem x (tupVarIds vs) then fc.ipWArr.getD ip 0 else 0
  | .exit _ ip _ _ args => if natMem x (tupVarIds args) then fc.ipWArr.getD ip 0 else 0
  | .stop _ => 0

/-- Mask of GPRs defined along paths inside header `l` that directly self-loop back to `l`.
Any GPR outside this mask is safe for header-scoped self-loop register promotion without
intra-iteration clobbers (side exits handle reloads on their return edge). -/
private partial def backEdgeRegMask {I : Isa} (fc : FastEmitCtx I) (l : Nat) : Tree → UInt64 × Bool
  | .let_ _ _ nv0 ts _ k =>
    let (m, hasSelf) := backEdgeRegMask fc l k
    if !hasSelf then (0, false)
    else
      let ds := (List.range ts.length).lmap (nv0 + ·)
      (gprHomeMask fc.homeArr ds m, true)
  | .load _ _ x _ _ k =>
    let (m, hasSelf) := backEdgeRegMask fc l k
    if !hasSelf then (0, false)
    else (gprHomeMask fc.homeArr [x] m, true)
  | .store _ _ _ _ _ k | .skip _ _ k | .group _ _ k => backEdgeRegMask fc l k
  | .call .. => (0, false)
  | .jnz _ _ _ _ t e =>
    let (mt, ht) := backEdgeRegMask fc l t
    let (me, he) := backEdgeRegMask fc l e
    (mt ||| me, ht || he)
  | .jump _ _ j _ _ => (0, Nat.beq j l)
  | _ => (0, false)

/-- Weighted count of foldable compare uses of variable `x` within block body `t`. -/
private partial def blkCmpUseWeightFast {I : Isa} (fc : FastEmitCtx I) (x : Nat) : Tree → Nat
  | .let_ _ ip _ _ op k =>
    let w :=
      if isFoldCmpCode I op.code && natMem x ((fc.addrDepsArr.getD ip none).getD (opVarIds op))
      then fc.ipWArr.getD ip 0
      else 0
    w + blkCmpUseWeightFast fc x k
  | .load _ _ _ _ _ k | .store _ _ _ _ _ k | .call _ _ _ _ _ _ _ k
  | .skip _ _ k | .group _ _ k => blkCmpUseWeightFast fc x k
  | .jnz _ _ _ _ t e => blkCmpUseWeightFast fc x t + blkCmpUseWeightFast fc x e
  | .jump .. | .ret .. | .exit .. | .stop _ => 0

/-- Header-scoped fallback for deeply nested (`>= 3`) memory-compare loops when whole-loop
GPRs are exhausted: promotes one hot slot compare operand at `l` into a GPR untouched along
direct `l -> l` self-edges, preserving outer-loop register assignments. -/
private def promoteHdrCmpFast {I : Isa} (fc : FastEmitCtx I)
    (blkMap : Std.HashMap Nat (List (Nat × Ty) × Tree)) (isSlot64 isParamInLoop : Nat → Bool)
    (pool : List Nat) (gprBudget : Nat) (needPlocOf entryW : Nat → Nat)
    (busyMaskAt : Array (List (Nat × Nat × Bool)) → Nat → UInt64)
    (canAddReg : Array (List (Nat × Nat × Bool)) → Nat → Nat → Bool)
    (rin1 : Array (List (Nat × Nat × Bool))) (l : Nat) (hasCall useMask : Bool) :
    Array (List (Nat × Nat × Bool)) :=
  if !I.supportsCmpMem i64 || hasCall || !useMask || !fc.c.cfg.backEdgeCoal ||
      !Nat.ble 3 (fc.c.blkLoops.getD l []).length then
    rin1
  else match blkMap.get? l with
    | none => rin1
    | some (_, body) =>
      let (bmSelf, hasSelf) := backEdgeRegMask fc l body
      if !hasSelf then rin1
      else
        let bmHdr := busyMaskAt rin1 l
        let hdrFree := pool.lfilter fun r => r < 64 && !hasBit bmHdr r && !hasBit bmSelf r
        if hdrFree.isEmpty || !Nat.blt (popcount64 bmHdr + needPlocOf l) gprBudget then rin1
        else
          let cands0 := (fc.lTrieArr.getD l []).lfilterMap fun x =>
            if !isSlot64 x || isParamInLoop x || !natMem x (fc.c.blkUses.getD l []) then none
            else if (rin1.getD l []).lany (fun (y, _, _) => Nat.beq y x) then none
            else
              let useW := blkCmpUseWeightFast fc x body
              if Nat.blt (4 * max 1 (entryW x)) useW && !Nat.beq useW 0 then some (useW, x)
              else none
          let cands := cands0.mergeSort fun a b => Nat.ble b.1 a.1
          match cands, hdrFree with
          | (_, x) :: _, r :: _ =>
            if canAddReg rin1 l r then setArr rin1 l ((x, r, true) :: rin1.getD l []) else rin1
          | _, _ => rin1
private partial def addLoopRegInFast {I : Isa} (fc : FastEmitCtx I) (usedCs : List Nat)
    (needPlocOf : Nat → Nat) (blocks : List (Nat × List (Nat × Ty) × Tree))
    (rin0 : Array (List (Nat × Nat × Bool))) : Array (List (Nat × Nat × Bool)) :=
  if !fc.c.cfg.loopRegIn then rin0
  else
    let gprBudget := fc.c.nGpr + usedCs.length
    let blkMap : Std.HashMap Nat (List (Nat × Ty) × Tree) :=
      blocks.lfoldl (fun m (l, ps, body) => m.insert l (ps, body)) {}
    let isSlot64 (x : Nat) : Bool :=
      !(fc.banksArr.getD x .gpr).isVec && isSlot64Arr fc.homeArr x
    let loopHdrs0 := blocks.lfilterMap fun (l, _, _) =>
      if fc.c.loops.getD l false then
        let lbs := union [l] (fc.c.loopReach.getD l [])
        some (lbs.length, l, lbs)
      else none
    let loopHdrs := loopHdrs0.mergeSort fun a b => Nat.ble a.1 b.1
    let baseMaskArr : Array UInt64 := blocks.lfoldl (fun a (l, ps, _) =>
      let m0 := gprHomeMask fc.homeArr (fc.lTrieArr.getD l [])
      let m1 := ps.lfoldl (fun m (p, _) => gprHomeMask fc.homeArr [p] m) m0
      setArr a l m1) (Array.replicate fc.nl 0)
    let useMask := gprBudget ≤ 64
    let busyMaskAt (rT : Array (List (Nat × Nat × Bool))) (b : Nat) : UInt64 :=
      (rT.getD b []).lfoldl (fun m (_, r, _) =>
        if r < 64 then m ||| regBit r else m) (baseMaskArr.getD b 0)
    loopHdrs.lfoldl (fun rin (_, l, loopBlks) =>
      let loopSet := hashSetOfList loopBlks
      let loopEntryEdges := fc.c.blkEdges.lfilter fun (src, dst, _, _) =>
        !loopSet.contains src && loopSet.contains dst
      let entryW (x : Nat) : Nat := loopEntryEdges.lfoldl (fun s (_, dst, w, _) =>
        if (fc.lTrieSetArr.getD dst {}).contains x then s + w else s) 0
      let hasCall := loopBlks.lany fun b =>
        match blkMap.get? b with
        | some (_, body) => blkHasCall body
        | none => false
      let inLoopCallW :=
        if !hasCall then 0
        else loopBlks.lfoldl (fun s b =>
          match blkMap.get? b with
          | some (_, body) => s + blkCallWeightWith (fc.ipWArr.getD · 0) body
          | none => s) 0
      let pool :=
        if !hasCall then fc.c.gAlloc ++ usedCs
        else usedCs ++ fc.c.gAlloc.reverse
      let useWOf (x : Nat) : Nat :=
        loopBlks.lfoldl (fun s b =>
          if natMem x (fc.c.blkUses.getD b []) then
            match blkMap.get? b with
            | some (_, body) => s + blkUseWeightFast fc x body
            | none => s
          else s) 0
      let regProfitOk (r useW ew : Nat) : Bool :=
        if hasCall && Nat.blt r fc.c.nGpr then Nat.blt (4 * inLoopCallW + 2 * ew) useW
        else Nat.blt (ew + ew / 2) useW
      let staticLoopMask : UInt64 := if !useMask then 0 else
        loopBlks.lfoldl (fun m b =>
          gprHomeMask fc.homeArr (fc.c.blkUses.getD b []) (m ||| baseMaskArr.getD b 0)) 0
      let busyAt (rT : Array (List (Nat × Nat × Bool))) (b : Nat) : List Nat :=
        let ps := fc.bparamsArr.getD b []
        dedup (gprHomesArr fc.homeArr (fc.lTrieArr.getD b [] ++ ps) ++
          (rT.getD b []).lmap (·.2.1))
      let usedInLoopMask (rT : Array (List (Nat × Nat × Bool))) : UInt64 :=
        loopBlks.lfoldl (fun m b =>
          (rT.getD b []).lfoldl (fun m (_, r, _) =>
            if r < 64 then m ||| regBit r else m) m) staticLoopMask
      let usedInLoop (rT : Array (List (Nat × Nat × Bool))) : List Nat :=
        dedup (loopBlks.lflatMap fun b =>
          gprHomesArr fc.homeArr
            (fc.lTrieArr.getD b [] ++ fc.bparamsArr.getD b [] ++ fc.c.blkUses.getD b []) ++
            (rT.getD b []).lmap (·.2.1))
      let canAddReg (rT : Array (List (Nat × Nat × Bool))) (b r : Nat) : Bool :=
        if useMask && r < 64 then
          let bm := busyMaskAt rT b
          !hasBit bm r && Nat.blt (popcount64 bm + needPlocOf b) gprBudget
        else
          let bz := busyAt rT b
          !natMem r bz && Nat.blt (bz.length + needPlocOf b) gprBudget
      let isParamInLoop (x : Nat) : Bool :=
        loopBlks.lany fun b => natMem x (fc.bparamsArr.getD b [])
      let liveBlksOf (x : Nat) : List Nat :=
        loopBlks.lfilter fun b => (fc.lTrieSetArr.getD b {}).contains x
      let rin1 := (rin.getD l []).lfoldl (fun rT (x, r, _) =>
        if !isSlot64 x || isParamInLoop x || !natMem r pool then rT
        else if hasCall && Nat.blt r fc.c.nGpr && !regProfitOk r (useWOf x) (entryW x) then rT
        else
          let lbs := liveBlksOf x
          let ok := lbs.lall fun b =>
            (rT.getD b []).lany (fun (y, r', _) => Nat.beq y x && Nat.beq r' r) ||
              canAddReg rT b r
          if !ok then rT
          else lbs.lfoldl (fun t b =>
            if (t.getD b []).lany (fun (y, _, _) => Nat.beq y x) then t
            else setArr t b ((x, r, true) :: t.getD b [])) rT) rin
      let free1 :=
        if useMask then
          let um := usedInLoopMask rin1
          pool.lfilter (fun r => r ≥ 64 || !hasBit um r)
        else pool.lfilter (!natMem · (usedInLoop rin1))
      let rin2 :=
        if free1.isEmpty then
          promoteHdrCmpFast fc blkMap isSlot64 isParamInLoop pool gprBudget needPlocOf entryW
            busyMaskAt canAddReg rin1 l hasCall useMask
        else
          let slotVarsUsed := dedup (loopBlks.lflatMap fun b =>
            (fc.c.blkUses.getD b []).lfilter isSlot64)
          let cands0 := (fc.lTrieArr.getD l []).lfilterMap fun x =>
            if !isSlot64 x || isParamInLoop x then none
            else if loopBlks.lany (fun b => (rin1.getD b []).lany fun (y, _, _) => Nat.beq y x) then
              none
            else
              let useW := useWOf x
              if Nat.beq useW 0 then none
              else
                let ew := entryW x
                if Nat.blt (ew + ew / 2) useW then some (useW, ew, x) else none
          let cands := cands0.mergeSort fun a b => Nat.ble b.1 a.1
          (cands.lfoldl (fun (rT, fr, prom) (useW, ew, x) =>
            match fr with
            | [] => (rT, [], prom)
            | r :: frRest =>
              let hasOtherSlot := slotVarsUsed.lany fun u =>
                !Nat.beq u x && !natMem u prom &&
                  !(rin1.getD l []).lany fun (y, _, _) => Nat.beq y u
              if !regProfitOk r useW ew || (frRest.isEmpty && hasOtherSlot) then (rT, fr, prom)
              else
                let lbs := liveBlksOf x
                let ok := lbs.lall (canAddReg rT · r)
                if !ok then (rT, fr, prom)
                else
                  let rT' := lbs.lfoldl (fun t b =>
                    setArr t b ((x, r, true) :: t.getD b [])) rT
                  (rT', frRest, x :: prom)) (rin1, free1, [])).1
      -- Sub-region loop promotion when inner scan sub-loops saturate GPRs:
      if !useMask || loopBlks.length ≤ 2 then rin2
      else
        let blkAllMask (rT : Array (List (Nat × Nat × Bool))) (b : Nat) : UInt64 :=
          gprHomeMask fc.homeArr (fc.c.blkUses.getD b []) (busyMaskAt rT b)
        let hdrFree := pool.lfilter fun r =>
          r < 64 && canAddReg rin2 l r && !hasBit (blkAllMask rin2 l) r
        let regOrder := hdrFree ++ (pool.lfilter fun r => r < 64 && !natMem r hdrFree)
        if regOrder.isEmpty then rin2
        else
          let predsByDst : Std.HashMap Nat (List Nat) :=
            fc.c.blkEdges.lfoldl (fun m (src, dst, _, _) =>
              if loopSet.contains src && loopSet.contains dst then
                m.insert dst (src :: m.getD dst [])
              else m) {}
          let subCands0 := (fc.lTrieArr.getD l []).lfilterMap fun x =>
            if !isSlot64 x || isParamInLoop x then none
            else if loopBlks.lany (fun b => (rin2.getD b []).lany fun (y, _, _) => Nat.beq y x) then
              none
            else
              let uW := useWOf x
              if Nat.beq uW 0 then none else some (uW, x)
          let subCands := subCands0.mergeSort fun a b => Nat.ble b.1 a.1
          subCands.lfoldl (fun rT (uW, x) =>
            let useBlksX := loopBlks.lfilter fun b => natMem x (fc.c.blkUses.getD b [])
            let lbsX := liveBlksOf x
            let nLoads := useBlksX.lfoldl (fun s b =>
              match blkMap.get? b with
              | some (_, body) =>
                s + blkVarUseSitesWith (fc.addrDepsArr.getD · none) (fc.rmwDepsArr.getD · none)
                  x body
              | none => s) 0
            if nLoads ≤ 1 then rT
            else
              let tryReg (r : Nat) : Option (Nat × List Nat) :=
                if !useBlksX.lall (fun b => canAddReg rT b r && !hasBit (blkAllMask rT b) r) then
                  none
                else
                  let freeSet := hashSetOfList (lbsX.lfilter fun b =>
                    canAddReg rT b r && !hasBit (blkAllMask rT b) r)
                  let rec bwdBfs : Nat → List Nat → Std.HashSet Nat → Std.HashSet Nat
                    | 0, _, s | _, [], s => s
                    | fuel + 1, cur :: q, s =>
                      let (q', s') := (predsByDst.getD cur []).lfoldl (fun (qa, sa) pr =>
                        if freeSet.contains pr && !sa.contains pr then (pr :: qa, sa.insert pr)
                        else (qa, sa)) (q, s)
                      bwdBfs fuel q' s'
                  let actSet := bwdBfs (lbsX.length + 1) useBlksX (hashSetOfList useBlksX)
                  let actBlks := lbsX.lfilter (actSet.contains ·)
                  if actBlks.isEmpty || !(useBlksX.lall (actSet.contains ·)) then none
                  else
                    let (totEnW, nEn) := fc.c.blkEdges.lfoldl (fun (ew, ne) (src, dst, w, _) =>
                      if !actSet.contains src && actSet.contains dst &&
                          (fc.lTrieSetArr.getD dst {}).contains x then
                        (ew + w, ne + 1)
                      else (ew, ne)) (0, 0)
                    let (actCallW, nActCalls) :=
                      if !hasCall || !Nat.blt r fc.c.nGpr then (0, 0)
                      else actBlks.lfoldl (fun (cw, cc) b =>
                        match blkMap.get? b with
                        | some (_, body) =>
                          (cw + blkCallWeightWith (fc.ipWArr.getD · 0) body,
                            cc + blkCallCount body)
                        | none => (cw, cc)) (0, 0)
                    let okW :=
                      if hasCall && Nat.blt r fc.c.nGpr then
                        Nat.blt (4 * actCallW + 2 * totEnW) uW
                      else Nat.blt (totEnW + totEnW / 2) uW
                    if okW && Nat.blt (nEn + nActCalls) nLoads then some (r, actBlks) else none
              match regOrder.lfindSome? tryReg with
              | none => rT
              | some (r, actBlks) =>
                actBlks.lfoldl (fun t b => setArr t b ((x, r, true) :: t.getD b [])) rT) rin2) rin0
private partial def hasDeadExitFor {I : Isa} (fc : FastEmitCtx I) (l x : Nat) : Tree → Bool
  | .let_ _ _ _ _ _ k | .load _ _ _ _ _ k | .store _ _ _ _ _ k
  | .call _ _ _ _ _ _ _ k | .skip _ _ k | .group _ _ k => hasDeadExitFor fc l x k
  | .jnz _ _ _ _ t e => hasDeadExitFor fc l x t || hasDeadExitFor fc l x e
  | .jump _ _ j _ _ => !Nat.beq j l && !(fc.lTrieSetArr.getD j {}).contains x
  | .ret .. | .exit .. | .stop _ => true
private partial def selfLoopExitStats {I : Isa} (fc : FastEmitCtx I) (l : Nat) :
    Tree → Nat × Nat → Nat × Nat
  | .let_ _ _ _ _ _ k, acc | .load _ _ _ _ _ k, acc | .store _ _ _ _ _ k, acc
  | .call _ _ _ _ _ _ _ k, acc | .skip _ _ k, acc | .group _ _ k, acc =>
    selfLoopExitStats fc l k acc
  | .jnz _ _ _ _ t e, acc => selfLoopExitStats fc l e (selfLoopExitStats fc l t acc)
  | .jump _ ip j _ _, (sw, ew) =>
    let w := fc.jmpWArr.getD ip 0
    if Nat.beq j l then (sw + w, ew) else (sw, ew + w)
  | .ret _ ip _ _, (sw, ew) | .exit _ ip _ _ _, (sw, ew) =>
    (sw, ew + fc.ipWArr.getD ip 0)
  | .stop _, acc => acc
private partial def pickRegInFast {I : Isa} (fc : FastEmitCtx I) (usedCs : List Nat)
    (cin : List (Nat × Nat × Nat × Bool × Nat))
    (blocks : List (Nat × List (Nat × Ty) × Tree))
    (sinkBlkMap : Std.HashMap Nat (Std.HashMap Nat Nat))
    (prevRegIn : Array (List (Nat × Nat × Bool)) := #[]) :
    Array (List (Nat × Nat × Bool)) :=
  let gprBudget := fc.c.nGpr + usedCs.length
  let inEdgeCnt : Std.HashMap Nat Nat := fc.c.blkEdges.lfoldl
    (fun m (_, dst, _, _) => m.insert dst (m.getD dst 0 + 1)) {}
  let cinByLbl : Std.HashMap Nat (List (Nat × Nat × Bool × Nat)) :=
    cin.reverse.lfoldl (fun m (l, x, r, d, w) => m.insert l ((x, r, d, w) :: m.getD l [])) {}
  let addHits (w : Nat) (ops : List Nat) (need : List Nat) (acc : Std.HashMap Nat Nat) :
      Std.HashMap Nat Nat × List Nat :=
    need.lfoldl (fun (m, rest) p =>
      if natMem p ops then (m.insert p (m.getD p 0 + w), rest) else (m, p :: rest)) (acc, [])
  let rec firstUseMapGo (w : Nat) (need : List Nat) (acc : Std.HashMap Nat Nat) :
      Tree → Std.HashMap Nat Nat
    | .let_ _ ip _ _ op k =>
      let (acc1, rest) := addHits w ((fc.addrDepsArr.getD ip none).getD (opVarIds op))
        need acc
      if rest.isEmpty then acc1 else firstUseMapGo w rest acc1 k
    | .load _ ip _ _ a k =>
      let (acc1, rest) := addHits w ((fc.addrDepsArr.getD ip none).getD (argVarIds a))
        need acc
      if rest.isEmpty then acc1 else firstUseMapGo w rest acc1 k
    | .store _ ip _ v a k =>
      let ops := argVarIds v ++ (fc.addrDepsArr.getD ip none).getD (argVarIds a)
      let (acc1, rest) := addHits w ops need acc
      if rest.isEmpty then acc1 else firstUseMapGo w rest acc1 k
    | .call _ _ _ _ _ _ args _ =>
      (addHits w (tupVarIds args) need acc).1
    | .jnz _ ip cx _ t e =>
      let (hitCx, rest) := need.lpartition (Nat.beq · cx)
      let acc1 := if hitCx.isEmpty then acc else acc.insert cx (acc.getD cx 0 + w)
      if rest.isEmpty then acc1
      else
        let (_, mT, mE) := (fc.brWArr.getD ip none).getD (w, w, w)
        firstUseMapGo mE rest (firstUseMapGo mT rest acc1 t) e
    | .skip _ _ k | .group _ _ k =>
      if need.isEmpty then acc else firstUseMapGo w need acc k
    | .jump _ _ _ _ args => (addHits w (tupVarIds args) need acc).1
    | .ret _ _ _ vs => (addHits w (tupVarIds vs) need acc).1
    | .exit _ _ _ _ args => (addHits w (tupVarIds args) need acc).1
    | .stop _ => acc
  let rin0 := blocks.lfoldl (fun (acc : Array (List (Nat × Nat × Bool))) (l, ps, body) =>
    let es := cinByLbl.getD l []
    if es.isEmpty then acc
    else
      let wj := fc.inWArr.getD l 0
      let busy0 := dedup (gprHomesArr fc.homeArr (fc.lTrieArr.getD l [] ++ ps.lmap Prod.fst))
      let needPloc := countPlocGprsArr (I := I) fc.banksArr fc.homeArr
        (fun p => fc.slotOkArr.getD p false) ps
      let byVar : Std.HashMap Nat (List (Nat × Bool × Nat)) :=
        es.reverse.lfoldl (fun m (x, r, d, w) => m.insert x ((r, d, w) :: m.getD x [])) {}
      let blkSinks := sinkBlkMap.getD l {}
      let candsList := dedup (es.lmap Prod.fst)
      let fuMap := firstUseMapGo wj candsList {} body
      let isSelfLoop := fc.c.loops.getD l false && (fc.c.loopReach.getD l []).isEmpty &&
        !(ps.lany fun (p, _) => fc.slotOkArr.getD p false)
      let (bmSelf, hasSelf, selfW, totExitW, selfExitSinks) :
          UInt64 × Bool × Nat × Nat × Std.HashMap Nat Nat :=
        if !isSelfLoop then (0, false, 0, 0, {})
        else
          let (bm, hs) := backEdgeRegMask fc l body
          if !hs then (0, false, 0, 0, {})
          else
            let (sw, ew) := selfLoopExitStats fc l body (0, 0)
            let (em, _) := computeSinkTree fc.brWArr fc.homeArr fc.lTrieArr prevRegIn false
              false (some l) body {}
            (bm, true, sw, ew, evalSinkMap em wj)
      let (sel, _) := candsList.lfoldl (fun (sel, busy) x =>
        if !Nat.blt (busy.length + needPloc) gprBudget then (sel, busy)
        else
          let ex := byVar.getD x []
          let (rWeights, wd) := ex.lfoldl (fun (rw, dSum) (r, d, w) =>
            (rw.insert r (rw.getD r 0 + w), if d then dSum + w else dSum))
            (({} : Std.HashMap Nat Nat), 0)
          let regs := (dedup (ex.lmap Prod.fst)).lfilter fun r =>
            !natMem r busy && (Nat.ble (r + 1) fc.c.nGpr || natMem r usedCs)
          let best := regs.lfoldl (fun (b : Option (Nat × Nat)) r =>
            let wr := rWeights.getD r 0
            match b with
            | some (_, bw) => if Nat.blt bw wr then some (r, wr) else b
            | none => some (r, wr)) none
          match best with
          | none => (sel, busy)
          | some (r, wc) =>
            let fuX := fuMap.getD x 0
            let useSelfNorm := hasSelf && r < 64 && !hasBit bmSelf r && Nat.beq fuX 0 &&
              Nat.blt selfW wj && hasDeadExitFor fc l x body
            let prevSelfDf := useSelfNorm &&
              (prevRegIn.getD l []).lany fun (y, r', inS) =>
                Nat.beq y x && Nat.beq r' r && !inS
            let effWj := if useSelfNorm then wj - selfW else wj
            let wcEff := if prevSelfDf then wc - selfW else wc
            let wdEff := if prevSelfDf then wd - selfW else wd
            let miss := effWj - wcEff
            let sinkX :=
              if useSelfNorm then
                let rawEx := selfExitSinks.getD x 0
                if Nat.blt 0 totExitW then (rawEx * effWj + totExitW - 1) / totExitW else 0
              else blkSinks.getD x 0
            let costS := wdEff + fuX
            let costR := sinkX + miss
            let costSR := wdEff + miss
            let sharedSlot := match fc.homeArr.getD x .none with
              | .slot sx _ =>
                (fc.lTrieArr.getD l []).lany fun y =>
                  !Nat.beq y x && match fc.homeArr.getD y .none with
                    | .slot sy _ => Nat.beq sx sy | _ => false
              | _ => false
            let nHits := (ex.lfilter fun (r', _, _) => Nat.beq r' r).length
            let prehdrOnlyLoop :=
              fc.c.loops.getD l false &&
                Nat.blt (2 * nHits) (inEdgeCnt.getD l 0)
            if !sharedSlot && Nat.ble 1 wdEff && Nat.blt costR costS && Nat.ble costR costSR then
              ((x, r, false) :: sel, r :: busy)
            else if !prehdrOnlyLoop && Nat.blt costSR costS then ((x, r, true) :: sel, r :: busy)
            else (sel, busy)) ([], busy0)
      if sel.isEmpty then acc else setArr acc l sel) (Array.replicate fc.nl [])
  let needMap : Std.HashMap Nat Nat := blocks.lfoldl (fun m (l, ps, _) =>
    m.insert l (countPlocGprsArr (I := I) fc.banksArr fc.homeArr
      (fun p => fc.slotOkArr.getD p false) ps)) {}
  addLoopRegInFast fc usedCs (fun b => needMap.getD b 0) blocks rin0

private partial def evBodyCostMapGo {I : Isa} (fc : FastEmitCtx I) (evInArr : Array (List Nat))
    (wj : Nat) : Tree → List Nat → List Nat → Nat → Std.HashMap Nat (Nat × Nat)
  | .let_ _ ip _ _ op k, needC, needCS, w =>
    let ops := (fc.addrDepsArr.getD ip none).getD (opVarIds op)
    let (hc, mc) := needC.lpartition (natMem · ops)
    let (hs, ms) := needCS.lpartition (natMem · ops)
    let res := if mc.isEmpty && ms.isEmpty then {} else evBodyCostMapGo fc evInArr wj k mc ms w
    addHits w hc hs res
  | .load _ ip _ _ a k, needC, needCS, w =>
    let ops := (fc.addrDepsArr.getD ip none).getD (argVarIds a)
    let (hc, mc) := needC.lpartition (natMem · ops)
    let (hs, ms) := needCS.lpartition (natMem · ops)
    let res := if mc.isEmpty && ms.isEmpty then {} else evBodyCostMapGo fc evInArr wj k mc ms w
    addHits w hc hs res
  | .store _ ip _ v a k, needC, needCS, w =>
    let ops := match fc.rmwDepsArr.getD ip none with
      | some ds => ds
      | none => dedup (argVarIds v ++ (fc.addrDepsArr.getD ip none).getD (argVarIds a))
    let (hc, mc) := needC.lpartition (natMem · ops)
    let (hs, ms) := needCS.lpartition (natMem · ops)
    let res := if mc.isEmpty && ms.isEmpty then {} else evBodyCostMapGo fc evInArr wj k mc ms w
    addHits w hc hs res
  | .call _ _ _ _ _ _ args k, needC, needCS, w =>
    let ops := tupVarIds args
    let hc := needC.lfilter (natMem · ops)
    let (hs, ms) := needCS.lpartition (natMem · ops)
    let res := if ms.isEmpty then {} else evBodyCostMapGo fc evInArr wj k [] ms w
    addHits w hc hs res
  | .jnz _ ip cx _ tr fl, needC, needCS, w =>
    let (hc, mc) := needC.lpartition (Nat.beq · cx)
    let (hs, ms) := needCS.lpartition (Nat.beq · cx)
    let base : Std.HashMap Nat (Nat × Nat) :=
      if hc.isEmpty && hs.isEmpty then {}
      else ({} : Std.HashMap Nat (Nat × Nat)).insert cx (w, 1)
    if mc.isEmpty && ms.isEmpty then base
    else
      let (_, wT, wE) := (fc.brWArr.getD ip none).getD (w, w, w)
      let mapT := evBodyCostMapGo fc evInArr wj tr mc ms wT
      let mapE := evBodyCostMapGo fc evInArr wj fl mc ms wE
      let isJmpE := match fl with | .jump .. => true | _ => false
      let addPair (m : Std.HashMap Nat (Nat × Nat)) (x : Nat) :=
        let (cT, lT) := mapT.getD x (0, 0)
        let (cE, lE) := mapE.getD x (0, 0)
        let extra := if isJmpE && Nat.ble 1 cE then wT else 0
        let cSum := cT + cE + extra; let lSum := lT + lE
        if cSum == 0 && lSum == 0 then m else m.insert x (cSum, lSum)
      ms.lfoldl addPair (mc.lfoldl addPair base)
  | .skip _ _ k, needC, needCS, w | .group _ _ k, needC, needCS, w =>
    evBodyCostMapGo fc evInArr wj k needC needCS w
  | .jump _ ip j _ args, needC, needCS, w =>
    let vs := tupVarIds args
    let lvJ := fc.lTrieSetArr.getD j {}
    let evJ := evInArr.getD j []
    let jCost := if fc.latchIpsArr.getD ip false then max w wj else w
    let addJ (m : Std.HashMap Nat (Nat × Nat)) (x : Nat) :=
      if natMem x vs || (lvJ.contains x && !natMem x evJ) then m.insert x (jCost, 1) else m
    needCS.lfoldl addJ (needC.lfoldl addJ ({} : Std.HashMap Nat (Nat × Nat)))
  | .ret _ _ _ args, needC, needCS, w | .exit _ _ _ _ args, needC, needCS, w =>
    let ops := tupVarIds args
    let addOp (m : Std.HashMap Nat (Nat × Nat)) (x : Nat) :=
      if natMem x ops then m.insert x (w, 1) else m
    needCS.lfoldl addOp (needC.lfoldl addOp ({} : Std.HashMap Nat (Nat × Nat)))
  | .stop _, _, _, _ => {}
where
  addHits (w : Nat) (hc hs : List Nat) (res : Std.HashMap Nat (Nat × Nat)) :
      Std.HashMap Nat (Nat × Nat) :=
    hs.lfoldl (fun m x => m.insert x (w, 1)) (hc.lfoldl (fun m x => m.insert x (w, 1)) res)

private def evBodyCostMapFast {I : Isa} (fc : FastEmitCtx I)
    (evInArr : Array (List Nat)) (needC needCS : List Nat) (w : Nat) (t : Tree) :
    Std.HashMap Nat (Nat × Nat) :=
  if needC.isEmpty && needCS.isEmpty then {}
  else evBodyCostMapGo fc evInArr w t needC needCS w

private def pickEvInFast {I : Isa} (fc : FastEmitCtx I)
    (evArr : List (Nat × Nat × Bool × Bool × Nat)) (prevEv : Array (List Nat))
    (blocks : List (Nat × List (Nat × Ty) × Tree)) : Array (List Nat) :=
  let evByLbl : Std.HashMap Nat (List (Nat × Bool × Bool × Nat)) :=
    evArr.reverse.lfoldl (fun m (l, x, isEv, isSav, w) =>
      m.insert l ((x, isEv, isSav, w) :: m.getD l [])) {}
  blocks.lfoldl (fun acc (l, _, body) =>
    let es := evByLbl.getD l []
    let forced := fc.c.forceEv.getD l []
    if es.isEmpty then
      if forced.isEmpty then acc else setArr acc l (dedup forced)
    else
      let wj := fc.inWArr.getD l 0
      let byVar : Std.HashMap Nat (Nat × Nat × Nat × Nat) :=
        es.lfoldl (fun m (x, isEv, isSav, w) =>
          let (wEv, nEv, wSav, nSav) := m.getD x (0, 0, 0, 0)
          let (wEv', nEv') := if isEv then (wEv + w, nEv + 1) else (wEv, nEv)
          let (wSav', nSav') := if isSav then (wSav + w, nSav + 1) else (wSav, nSav)
          m.insert x (wEv', nEv', wSav', nSav')) {}
      let cands := dedup (es.lmap Prod.fst)
      let (needC, needCS) := cands.lfoldl (fun (nc, ncs) x =>
        match fc.homeArr.getD x .none with
        | .gpr r => if Nat.blt r fc.c.nGpr then (x :: nc, ncs) else (nc, x :: ncs)
        | _ => (nc, ncs)) ([], [])
      let evCostMap := evBodyCostMapFast fc prevEv needC needCS wj body
      let sel := cands.lfilter fun x =>
        match fc.homeArr.getD x .none with
        | .gpr _ =>
          let (wEv, nEv, wSav, nSav) := byVar.getD x (0, 0, 0, 0)
          let (cost, leaves) := evCostMap.getD x (0, 0)
          let leafOk := Nat.ble (nSav + leaves) nEv || Nat.ble (2 * (wSav + cost)) wEv
          let coldChainOk := isEagerBkArr fc.bkArr x &&
            Nat.beq nSav 0 && Nat.ble 1 nEv &&
            !natMem x (fc.c.blkUses.getD l []) &&
            (((blkHasCall body || Nat.beq wEv wj) && Nat.ble leaves nEv) || Nat.blt leaves nEv)
          (Nat.ble 1 wEv && ((Nat.blt (wSav + cost) wEv && leafOk) ||
            (Nat.ble (leaves + 1) nEv && Nat.ble (wSav + cost) wEv))) || coldChainOk
        | _ => false
      let sel' := forced.lfoldl (fun s x => if natMem x s then s else x :: s) sel
      if sel'.isEmpty then acc else setArr acc l sel') (Array.replicate fc.nl [])

def usedSlotCountArr {I : Isa} (preArr : Array (Option (PreStep I.Reg I.VReg I.Cond)))
    (entArr : Array (Option (Entry I.Reg I.VReg I.Cond))) : Nat :=
  let m1 := preArr.lfoldl (fun m ps? =>
    match ps? with | some ps => maxSlotInMoves ps.moves m | none => m) 0
  entArr.lfoldl (fun m en? =>
    match en? with
    | some en => maxSlotInLocs (en.live.lmap Prod.snd) (maxSlotInLocs en.ploc m)
    | none => m) m1

private partial def precomputeContClobArr {C : Type} (nip nl : Nat) (homeArr : Array (Home C))
    (t : Tree) (tBlocks : List (Nat × List (Nat × Ty) × Tree)) : Array (UInt64 × UInt64) :=
  let blkClob : Array (UInt64 × UInt64) := tBlocks.lfoldl (fun a (l, ps, body) =>
    let pIds := ps.lmap Prod.fst
    let pm := gprHomeMask homeArr pIds
    let (im, um) := scanBlkDefMask homeArr true pm pm body
    let spm : UInt64 := if pIds.lany (isSlotHomeArr homeArr) then 0xf else 0
    setArr a l (im, um ||| spm)) (Array.replicate nl (0, 0))
  let rec go : Tree → Array (UInt64 × UInt64) → (UInt64 × UInt64) × Array (UInt64 × UInt64)
    | .let_ _ ip nv0 ts _ k, arr =>
      let ((im, um), arr1) := go k arr
      let arr2 := setArr arr1 ip (im, um)
      let dm := gprHomeMask homeArr ((List.range ts.length).lmap (nv0 + ·))
      ((im ||| dm, um ||| dm), arr2)
    | .load _ ip x _ _ k, arr =>
      let ((im, um), arr1) := go k arr
      let arr2 := setArr arr1 ip (im, um)
      let dm := gprHomeMask homeArr [x]
      ((im ||| dm, um ||| dm), arr2)
    | .store _ ip _ _ _ k, arr =>
      let ((im, um), arr1) := go k arr
      ((im, um), setArr arr1 ip (im, um))
    | .skip _ _ k, arr | .group _ _ k, arr => go k arr
    | .call _ _ _ _ _ _ _ k, arr =>
      let (_, arr1) := go k arr
      ((0, 0), arr1)
    | .jnz _ ip _ _ t1 t2, arr =>
      let ((_, umT), arr1) := go t1 arr
      let ((_, umE), arr2) := go t2 arr1
      let um := umT ||| umE
      ((0, um), setArr arr2 ip (0, um))
    | .jump _ _ j _ _, arr =>
      let (_, umJ) := blkClob.getD j (0, 0)
      ((0, umJ), arr)
    | _, arr => ((0, 0), arr)
  let (_, arr0) := go t (Array.replicate nip (0, 0))
  tBlocks.lfoldl (fun arr (_, _, body) => (go body arr).2) arr0

/-- Fast `Array`-only `emitWithRefine` core avoiding `Trie` roundtrips on intermediate passes. -/
partial def emitWithRefineArr {I : Isa} (c0 : Ctx I) (nv nl nip : Nat) (banksArr : Array Bank)
    (lTrieArr bparamsArr : Array (List Nat)) (lTrieSetArr : Array (Std.HashSet Nat))
    (fnParamIds : List Nat) (fnAbi : List (Option (Sum Nat Nat))) (t : Tree)
    (tBlocks : List (Nat × List (Nat × Ty) × Tree))
    (homeArr : Array (Home I.Cond)) (bkArr : Array (Option (Nat × SlotWidth × Bool)))
    (hintArr : Array (Option (Nat × Nat))) (usedCs : List Nat) (nslots1 : Nat)
    (defWArr ipWArr jmpWArr inWArr : Array Nat)
    (brWArr : Array (Option (Nat × Nat × Nat))) (zextElideArr : Array (Option Nat))
    (addrDepsArr rmwDepsArr : Array (Option (List Nat)))
    (regionReusedArr : Array (List Nat)) (clrAtArr latchIpsArr : Array Bool)
    (gRegArr : Array I.Reg) (vRegArr : Array (Option I.VReg))
    (armEvAtMap : Std.HashMap Nat (List Nat)) (evInArr0 : Array (List Nat))
    (varArr0 : Array (Option VariantHint)) (addrDeps : Trie (List Nat)) : FastEmitOut I :=
  let (vecRematArr, vecElideIpSet, vecElideIps) :
      Array (Option (SlotWidth × BitVec 512)) × Std.HashSet Nat × List Nat :=
    match vRegArr.getD 0 none with
    | none => (#[], {}, [])
    | some vr0 =>
      let rec scanNonOp (bad : Array Bool) : Tree → Array Bool
        | .let_ _ _ _ _ _ k | .load _ _ _ _ _ k | .store _ _ _ _ _ k | .skip _ _ k =>
          scanNonOp bad k
        | .call _ _ _ _ _ _ args k =>
          scanNonOp ((tupVarIds args).lfoldl (setArr · · true) bad) k
        | .jnz _ _ cx _ t1 t2 =>
          scanNonOp (scanNonOp (setArr bad cx true) t1) t2
        | .jump _ _ _ _ args | .ret _ _ _ args | .exit _ _ _ _ args =>
          (tupVarIds args).lfoldl (setArr · · true) bad
        | .group _ bs k => foldTB (fun b _ _ bt => scanNonOp b bt) (scanNonOp bad k) bs
        | .stop _ => bad
      let badNonOp := scanNonOp (Array.replicate nv false) t
      let rec scanCands
          (acc : Array (Option (SlotWidth × BitVec 512)) × Std.HashSet Nat × List Nat) :
          Tree → Array (Option (SlotWidth × BitVec 512)) × Std.HashSet Nat × List Nat
        | .let_ _ ip nv0 ts op k =>
          let acc1 := match ts, homeArr.getD nv0 .none with
            | [_], .slot _ w =>
              if !(banksArr.getD nv0 .gpr).isVec || badNonOp.getD nv0 false ||
                  (bkArr.getD nv0 none).isSome then acc
              else match Rega.recordDefVec I op.code op.args with
                | some (wr, c512) =>
                  if slotWidthEq w wr && (I.vec.vmovi wr vr0 c512).isSome then
                    (setArr acc.1 nv0 (some (wr, c512)), acc.2.1.insert ip, ip :: acc.2.2)
                  else acc
                | none => acc
            | _, _ => acc
          scanCands acc1 k
        | .load _ _ _ _ _ k | .store _ _ _ _ _ k | .call _ _ _ _ _ _ _ k | .skip _ _ k =>
          scanCands acc k
        | .jnz _ _ _ _ t1 t2 => scanCands (scanCands acc t1) t2
        | .group _ bs k => foldTB (fun a _ _ bt => scanCands a bt) (scanCands acc k) bs
        | _ => acc
      let res := scanCands (Array.replicate nv none, {}, []) t
      if res.2.2.isEmpty then (#[], {}, []) else res
  let slotOkArr := slotPlocMapArr c0 nv banksArr homeArr bkArr lTrieArr bparamsArr
    usedCs defWArr t tBlocks brWArr
  let r0? := I.frame.allocatable.head?
  let r1? := I.frame.allocatable[1]?
  let initSv := fnParamIds.lfilter (isEagerBkArr bkArr)
  let initPend := pendFromArrivalsFast homeArr bkArr fnParamIds fnAbi
  let contClobArr :=
    if c0.cfg.sink then precomputeContClobArr nip nl homeArr t tBlocks else #[]
  let rec collectAddImm : Tree → Array (Option (Nat × BitVec 64)) →
      Array (Option (Nat × BitVec 64))
    | .let_ _ _ nv0 [.bits 64] op k, a =>
      let a1 :=
        let { sig := _, code, args } := op
        match code, args with
        | .add (.bits 64), (.var b, .imm d, ()) | .add (.bits 64), (.imm d, .var b, ()) =>
          let (b0, d0) := (a.getD b none).getD (b, 0#64)
          setArr a nv0 (some (b0, d0 + d))
        | .sub (.bits 64), (.var b, .imm d, ()) =>
          let (b0, d0) := (a.getD b none).getD (b, 0#64)
          setArr a nv0 (some (b0, d0 - d))
        | _, _ => a
      collectAddImm k a1
    | .let_ _ _ _ _ _ k, a | .load _ _ _ _ _ k, a | .store _ _ _ _ _ k, a
    | .call _ _ _ _ _ _ _ k, a | .skip _ _ k, a | .group _ _ k, a => collectAddImm k a
    | .jnz _ _ _ _ tr fl, a => collectAddImm fl (collectAddImm tr a)
    | _, a => a
  let addImmArr :=
    let a0 := collectAddImm t (Array.replicate nv none)
    tBlocks.lfoldl (fun a (_, _, body) => collectAddImm body a) a0
  let baseFc : FastEmitCtx I := {
    c := { c0 with opt := false, addrDeps }, nv, nl, nip, nslots1, spReg := I.frame.sp,
    homeArr, bkArr, banksArr, hintArr, slotOkArr, clrAtArr, gRegArr, vRegArr,
    addrDepsArr, rmwDepsArr, zextElideArr, regionReusedArr, ipWArr, jmpWArr, brWArr, inWArr,
    lTrieArr, lTrieSetArr, bparamsArr, latchIpsArr, armEvAtMap,
    regInArr := Array.replicate nl [], evInArr := evInArr0,
    latchPrefsArr := Array.replicate nv [], sinkJnzMap := {}, sinkBlkMap := {},
    distinctOpsArr := trieToOptArr nip c0.distinctOps, contClobArr, addImmArr,
    vecRematArr, vecElideIpSet }
  let runEmit (opt : Bool) (regInA : Array (List (Nat × Nat × Bool))) (evInA : Array (List Nat))
      (lpA : Array (List (Nat × Nat)))
      (sinkJ : Std.HashMap Nat (Std.HashMap Nat Nat × Std.HashMap Nat Nat))
      (sinkB : Std.HashMap Nat (Std.HashMap Nat Nat)) : FastEmitSt I :=
    let fc := { baseFc with
      c := { c0 with opt, addrDeps }, regInArr := regInA, evInArr := evInA,
      latchPrefsArr := lpA, sinkJnzMap := sinkJ, sinkBlkMap := sinkB }
    let initSt : FastEmitSt I := {
      destArr := Array.replicate nv none, preArr := Array.replicate nip none,
      entArr := Array.replicate nl none, variantArr := varArr0, usedCs := usedCs }
    emitAllocFast fc r0? r1? t initPend [] initSv [] [] initSt
  let (regInA, evInA, lpA) :=
    if !(c0.cfg.regEntry && c0.cfg.sink) then
      (Array.replicate nl [], evInArr0, Array.replicate nv [])
    else
      let refineOnce (rA : Array (List (Nat × Nat × Bool))) (eA : Array (List Nat))
          (lA : Array (List (Nat × Nat))) :
          Array (List (Nat × Nat × Bool)) × Array (List Nat) × Array (List (Nat × Nat)) :=
        let stO := runEmit true rA eA lA {} {}
        let (_, sinkB0) := precomputeSinkMaps brWArr homeArr lTrieArr rA inWArr t tBlocks false
        let rA' := pickRegInFast baseFc usedCs stO.cin tBlocks sinkB0 rA
        let eA' := pickEvInFast baseFc stO.evArr eA tBlocks
        let lA' := stO.latchArr.lfoldl (fun (a : Array (List (Nat × Nat))) (p, r, w) =>
          if p < a.size then a.modify p ((r, w) :: ·) else a) (Array.replicate nv [])
        (rA', eA', lA')
      let (r1, e1, l1) := refineOnce (Array.replicate nl []) evInArr0 (Array.replicate nv [])
      if r1.lall List.isEmpty && l1.lall List.isEmpty && e1 == evInArr0 then (r1, e1, l1)
      else
        let (r2, e2, l2) := refineOnce r1 e1 l1
        if !Nat.ble 12 c0.nGpr then (r2, e2, l2)
        else
          let (r3, _, l3) := refineOnce r2 e2 l2
          (r3, e2, l3)
  let (sinkJ, sinkB) :=
    if c0.cfg.sink then precomputeSinkMaps brWArr homeArr lTrieArr regInA inWArr t tBlocks
    else ({}, {})
  let stF0 := runEmit false regInA evInA lpA sinkJ sinkB
  let used := usedSlotCountArr stF0.preArr stF0.entArr
  let stF := if Nat.ble 12 c0.nGpr then pairW64SlotsFast used t tBlocks stF0 else stF0
  let nG := c0.nGpr + stF.usedCs.length
  let hasTight := Nat.blt 0 used && stF.entArr.lany fun
    | some en =>
      if Nat.blt (en.live.length + en.ploc.length) (nG + 1) then false
      else Id.run do
        let mut gs : List I.Reg := []
        let mut hasSlot := false
        for (_, loc) in en.live do
          match loc with
          | .gpr r => if !(gs.contains r) then gs := r :: gs
          | .slot _ _ => hasSlot := true
          | _ => pure ()
        for loc in en.ploc do
          match loc with
          | .gpr r => if !(gs.contains r) then gs := r :: gs
          | .slot _ _ => hasSlot := true
          | _ => pure ()
        hasSlot && Nat.ble nG gs.length
    | none => false
  let locsSlots (locs : List I.Loc) : List (Nat × Nat) :=
    locs.lfilterMap fun | .slot s w => some (s, w.slots) | _ => none
  let jumpMinSlots := stF.jumpTempForbs.lfoldl (fun mx (j, lvForb) =>
    let enForb := match stF.entArr.getD j none with
      | some en => locsSlots (en.live.lmap Prod.snd) ++ locsSlots en.ploc
      | none => []
    max mx (firstFreeSlotMin 1 0 (lvForb ++ enForb) + 1)) 0
  let finalSlots :=
    if I.frame.scratch.isEmpty then max nslots1 used
    else if Nat.beq used 0 then 0
    else if hasTight then used + 1
    else max used jumpMinSlots
  { destArr := stF.destArr, entArr := stF.entArr, preArr := stF.preArr,
    variantArr := stF.variantArr, usedCs := stF.usedCs, finalSlots,
    regInA, evInA, lpA, vecElideIps }

/-- Fast `Array`-backed implementation of `emitWithRefine` in `Spill.hints`. -/
def emitWithRefineFast {I : Isa} (c0 : Ctx I) (nv nl nip : Nat) (banksArr : Array Bank)
    (lTrieSetArr : Array (Std.HashSet Nat)) (fnParamIds : List Nat)
    (fnAbi : List (Option (Sum Nat Nat))) (t : Tree)
    (tBlocks : List (Nat × List (Nat × Ty) × Tree))
    (fh : FlagHints I.Cond) (cs : ColorSt I.Cond) (hT : Trie (Home I.Cond))
    (nslots1 : Nat) (defWT : Trie Nat) (jmpW inW : Trie Nat) (addrDeps : Trie (List Nat)) :
    EmitSt I × Nat × Ctx I :=
  let armEvAtMap : Std.HashMap Nat (List Nat) := foldTrie c0.armEvAt 0 1 {} fun m k xs =>
    m.insert k xs
  let out := emitWithRefineArr c0 nv nl nip banksArr
    (trieToArrD nl [] c0.lTrie) (trieToArrD nl [] c0.bparams) lTrieSetArr
    fnParamIds fnAbi t tBlocks
    (trieToArrD nv .none hT) (trieToOptArr nv cs.bk) (trieToOptArr nv cs.hint)
    cs.usedCs nslots1 (trieToArrD nv baseMult defWT) (trieToArrD nip 0 c0.ipW)
    (trieToArrD nip 0 jmpW) (trieToArrD nl 0 inW)
    (trieToOptArr nip c0.brW) (trieToOptArr nip c0.zextElide)
    (trieToOptArr nip addrDeps) (trieToOptArr nip c0.rmwDeps)
    (trieToArrD nip [] c0.regionReused)
    (trieToArrD nip false fh.clearAt) (trieToArrD nip false c0.latchIps)
    (trieToArrD c0.allGpr.length I.frame.sp c0.gReg) (trieToOptArr c0.allVec.length c0.vReg)
    armEvAtMap (trieToArrD nl [] c0.evIn) (trieToOptArr nip fh.variant) addrDeps
  let stOut : EmitSt I := {
    dest := optArrToTrie out.destArr, entry := optArrToTrie out.entArr,
    pre := optArrToTrie out.preArr, variant := optArrToTrie out.variantArr,
    usedCs := out.usedCs }
  let cOut := { c0 with addrDeps, regIn := listArrToTrie out.regInA,
                        evIn := listArrToTrie out.evInA, latchPrefs := listArrToTrie out.lpA }
  (stOut, out.finalSlots, cOut)

end Spill
end LeanQbe.T
