/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanQbe Contributors
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.MemLoad
public import LeanQbe.T.OptFlatPlanKit
public import LeanQbe.T.Dce

/-!
# Little-Endian Multi-Byte Load-Gather Coalescing Core (`OptFlatLoadGatherCore`)

First-order `TFlat → TFlat` core pass (`planLoadGather`, `loadGatherSweepFlat`,
`loadGatherCoreFlat`) and PHOAS wrapper `Func.loadGather`, strictly below `Opt.lean` / `FlatDirect`
so both the PHOAS pipeline (`Opt.lean`) and native `TFlat` pipelines (`OptFlatLoadGather`,
`MainFlat`, `FastInterp.IrPrepass`) share one single verified implementation.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T
namespace OptFlatLoadGather

open OptFlatPlanKit

/-! ## 1. Symbolic Byte-Gather Tracking & Untrusted `GatherPlan` -/

/-- A single byte lane (`pos * 8 .. pos * 8 + 7`) sourced from an `i8` load at `(ak, ptrArg)`. -/
structure ByteTerm : Type where
  pos : Nat
  ak : MemAddrKey
  ptrArg : FKey i64

/-- Tracked byte-gather representation of a `.bits bits` SSA value. -/
structure GatherEntry : Type where
  bits : Nat
  terms : List ByteTerm

mutual
/-- Untrusted per-node rewrite plan guiding maximal gather root selection. -/
inductive GatherPlan : Type
  | leaf
  | node1 (k : GatherPlan)
  | letNode (rewrite : Bool) (k : GatherPlan)
  | node2 (t e : GatherPlan)
  | groupNode (bs : GatherPlanBlocks) (k : GatherPlan)

/-- Block-list companion of `GatherPlan`. -/
inductive GatherPlanBlocks : Type
  | nil
  | cons (b : GatherPlan) (bs : GatherPlanBlocks)
end

/-- Resolve a `.bits n` operand to its tracked `ByteTerm` list (or `[]` for `0#n`). -/
def resolveGatherArg (gatherMap : Trie GatherEntry) (inD n : Nat) :
    Arg K (.bits n) → Option (List ByteTerm)
  | .imm c => if c == 0#n then some [] else none
  | .var idx =>
    match gatherMap.find? (inD - 1 - idx) with
    | some ge => if ge.bits == n then some ge.terms else none
    | none => none

/-- True iff two `ByteTerm` lists occupy strictly disjoint byte lane positions. -/
def disjointBytePos (a b : List ByteTerm) : Bool :=
  a.all fun ta => b.all fun tb => ta.pos != tb.pos

/-- True iff every byte lane occupied by `ts` has all `8` mask bits set in `c`. -/
def allByteMaskFF (n : Nat) (c : BitVec n) (ts : List ByteTerm) : Bool :=
  ts.all fun t => ((c >>> (8 * t.pos)) &&& BitVec.ofNat n 255) == BitVec.ofNat n 255

/-- Compute the `GatherEntry` produced by a pure `.let_` instruction, if expressible. -/
def computeLetGather (gatherMap : Trie GatherEntry) (inD : Nat) :
    {as ts : List Ty} → OpCode as ts → Tup (Arg K) as → Option GatherEntry
  | _, _, .copy t, args =>
    match t, args with
    | .bits n, (a, ()) =>
      match resolveGatherArg gatherMap inD n a with
      | some ts => some ⟨n, ts⟩
      | none => none
    | _, _ => none
  | _, _, .zext m n, (a, ()) =>
    if m ≤ n then
      match resolveGatherArg gatherMap inD m a with
      | some ts => some ⟨n, ts⟩
      | none => none
    else none
  | _, _, .trunc m n, (a, ()) =>
    if n ≤ m && n % 8 == 0 then
      match resolveGatherArg gatherMap inD m a with
      | some ts =>
        let ts' := ts.filter fun t => decide (8 * (t.pos + 1) ≤ n)
        if ts'.isEmpty then none else some ⟨n, ts'⟩
      | none => none
    else none
  | _, _, .shl t, args =>
    match t, args with
    | .bits n, (a, .imm c, ()) =>
      if 0 < n then
        let sh := c.toNat % n
        if sh % 8 == 0 then
          let k := sh / 8
          match resolveGatherArg gatherMap inD n a with
          | some ts =>
            if ts.all fun t => decide (8 * (t.pos + k + 1) ≤ n) then
              some ⟨n, ts.map fun t => { t with pos := t.pos + k }⟩
            else none
          | none => none
        else none
      else none
    | _, _ => none
  | _, _, .and t, args =>
    match t, args with
    | .bits n, (a, .imm c, ()) =>
      match resolveGatherArg gatherMap inD n a with
      | some ts => if allByteMaskFF n c ts then some ⟨n, ts⟩ else none
      | none => none
    | .bits n, (.imm c, b, ()) =>
      match resolveGatherArg gatherMap inD n b with
      | some ts => if allByteMaskFF n c ts then some ⟨n, ts⟩ else none
      | none => none
    | _, _ => none
  | _, _, .or t, args
  | _, _, .add t, args =>
    match t, args with
    | .bits n, (a, b, ()) =>
      match resolveGatherArg gatherMap inD n a, resolveGatherArg gatherMap inD n b with
      | some tsA, some tsB =>
        if disjointBytePos tsA tsB then some ⟨n, tsA ++ tsB⟩ else none
      | _, _ => none
    | _, _ => none
  | _, _, _, _ => none

/-- Match a contiguous little-endian `2`-, `4`-, or `8`-byte gather (`0..k-1`), returning
`(kBytes, ptr0Key)`. -/
def matchGather? (ge : GatherEntry) : Option (Nat × FKey i64) :=
  let k := ge.terms.length
  if (k == 2 || k == 4 || k == 8) && (8 * k ≤ ge.bits) &&
      ge.terms.all (fun t => decide (t.pos < k)) then
    match ge.terms.find? (fun t => t.pos == 0) with
    | none => none
    | some t0 =>
      let ok := (List.range k).all fun j =>
        match ge.terms.find? (fun t => t.pos == j) with
        | some tj => tj.ak.sameBase t0.ak && (tj.ak.off == t0.ak.off + BitVec.ofNat 64 j)
        | none => false
      if ok then some (k, t0.ptrArg) else none
  else none

/-- Only combining `.or`/`.add` nodes are selected as rewrite roots (avoiding redundant rewrites
on trailing `zext`/`copy` consumers). -/
def isCombineOp : {as ts : List Ty} → OpCode as ts → Bool
  | _, _, .or _ | _, _, .add _ => true
  | _, _, _ => false

/-! ## 2. Forward Analysis + Backward Maximal-Root Planner (`planLoadGather`) -/

/-- Insert a used `Arg K t` variable level into `s`. -/
def addUsedArg (inD : Nat) {t : Ty} (a : Arg K t) (s : Trie Unit) : Trie Unit :=
  match a with
  | .var idx => s.insert (inD - 1 - idx) ()
  | .imm _ => s

/-- Insert all used `Arg K` variable levels in a tuple into `s`. -/
def addUsedArgs (inD : Nat) : {ts : List Ty} → Tup (Arg K) ts → Trie Unit → Trie Unit
  | [], (), s => s
  | _ :: _, (a, as), s => addUsedArg inD a (addUsedArgs inD as s)

/-- Insert a used `FKey i64` variable level into `s`. -/
def addUsedFKey (s : Trie Unit) : FKey i64 → Trie Unit
  | .var lvl => s.insert lvl ()
  | .imm _ => s

/-- True iff any variable level in `[b, b + n)` is marked live in `s`. -/
def anyLive (b : Nat) : Nat → Trie Unit → Bool
  | 0, _ => false
  | n + 1, s => (s.find? b).isSome || anyLive (b + 1) n s

mutual
/-- Compute `(liveSet, plan, anyRewrite)` over `TFlat rs`, selecting maximal contiguous gather
roots in the same basic block. -/
def planLoadGather {rs : List Ty} (inD : Nat) (baseOff : BaseOffMap)
    (gatherMap : Trie GatherEntry) : TFlat rs → Trie Unit × GatherPlan × Bool
  | .let_ (ts := ts) op k =>
    let baseOff' := stepBaseOff inD baseOff op.code (levelArgs inD op.args)
    let cand? := computeLetGather gatherMap inD op.code op.args
    let gatherMap' :=
      match ts, cand? with
      | [_], some ge => gatherMap.insert inD ge
      | _, _ => gatherMap
    let (live, kPlan, kAny) := planLoadGather (inD + ts.length) baseOff' gatherMap' k
    if anyLive inD ts.length live then
      match if isCombineOp op.code then cand?.bind matchGather? else none with
      | some (_, ptrKey) =>
        (addUsedFKey live ptrKey, .letNode true kPlan, true)
      | none =>
        (addUsedArgs inD op.args live, .letNode false kPlan, kAny)
    else
      (live, .letNode false kPlan, kAny)
  | .roAddr _ k =>
    let (live, kPlan, kAny) := planLoadGather (inD + 1) baseOff .empty k
    (live, .node1 kPlan, kAny)
  | .fnAddr _ k =>
    let (live, kPlan, kAny) := planLoadGather (inD + 1) baseOff .empty k
    (live, .node1 kPlan, kAny)
  | .load t a k =>
    let gatherMap' :=
      match t with
      | .bits 8 =>
        let aKey := levelArg inD a
        let ak := resolveKey baseOff aKey
        gatherMap.insert inD ⟨8, [⟨0, ak, aKey⟩]⟩
      | _ => gatherMap
    let (live, kPlan, kAny) := planLoadGather (inD + 1) baseOff gatherMap' k
    let live' := if (live.find? inD).isSome then addUsedArg inD a live else live
    (live', .node1 kPlan, kAny)
  | .store v a k =>
    let (live, kPlan, kAny) := planLoadGather inD baseOff .empty k
    (addUsedArg inD v (addUsedArg inD a live), .node1 kPlan, kAny)
  | .call _ bs args k _ =>
    let (live, kPlan, kAny) := planLoadGather (inD + bs.length) baseOff .empty k
    (addUsedArgs inD args live, .node1 kPlan, kAny)
  | .callTable _ bs idx args k =>
    let (live, kPlan, kAny) := planLoadGather (inD + bs.length) baseOff .empty k
    (addUsedArg inD idx (addUsedArgs inD args live), .node1 kPlan, kAny)
  | .callInd fn bs args k =>
    let (live, kPlan, kAny) := planLoadGather (inD + bs.length) baseOff .empty k
    (addUsedArg inD fn (addUsedArgs inD args live), .node1 kPlan, kAny)
  | .jnz c t e =>
    let (lt, pt, at_) := planLoadGather inD baseOff .empty t
    let (le, pe, ae_) := planLoadGather inD baseOff .empty e
    (addUsedArg inD c (trieUnion lt le), .node2 pt pe, at_ || ae_)
  | .jump _ args => (addUsedArgs inD args .empty, .leaf, false)
  | .ret vs => (addUsedArgs inD vs .empty, .leaf, false)
  | .exit _ args => (addUsedArgs inD args .empty, .leaf, false)
  | .hlt => (.empty, .leaf, false)
  | .group bodies k =>
    let (lb, pb, ab) := planLoadGatherB inD baseOff bodies
    let (lk, pk, ak) := planLoadGather inD baseOff .empty k
    (trieUnion lb lk, .groupNode pb pk, ab || ak)
  | .stackalloc _ _ ts body k =>
    let (lb, pb, ab) := planLoadGather (inD + 1) baseOff .empty body
    let (lk, pk, ak) := planLoadGather (inD + ts.length) baseOff .empty k
    (trieUnion lb lk, .node2 pb pk, ab || ak)

/-- Block-list companion of `planLoadGather`. -/
def planLoadGatherB {rs : List Ty} (inD : Nat) (baseOff : BaseOffMap) :
    {sig : List (List Ty)} → TBlocks rs sig → Trie Unit × GatherPlanBlocks × Bool
  | _, .nil => (.empty, .nil, false)
  | _, .cons (ts := ts) b bs =>
    let (lh, ph, ah) := planLoadGather (inD + ts.length) baseOff .empty b
    let (lt, pt, at_) := planLoadGatherB inD baseOff bs
    (trieUnion lh lt, .cons ph pt, ah || at_)
end

/-! ## 3. Verified `Trie`-Env Rewriter (`loadGatherSweepFlat`, `loadGatherFlat`) -/

/-- Remap a level-indexed `FKey i64` through `inEnv` and convert to a de Bruijn index at `outD`. -/
def remapFKey (outD : Nat) (inEnv : Trie ((t : Ty) × K t)) : FKey i64 → Arg K i64
  | .imm c => .imm c
  | .var inLvl =>
    match inEnv.find? inLvl with
    | some ⟨.bits 64, outLvl⟩ => idxArg outD (.var outLvl)
    | _ => .imm 0#64

/-- Remap a de Bruijn index `Arg K t` through `(inD, inEnv)` to an output `Arg K t` at `outD`. -/
def remapArg (inD outD : Nat) (inEnv : Trie ((t : Ty) × K t)) {t : Ty} : Arg K t → Arg K t
  | .imm c => .imm c
  | .var idx =>
    match lookupEnv inD inEnv t idx with
    | some outLvl => idxArg outD (.var outLvl)
    | none => .imm default

/-- Remap a tuple of operands through `(inD, inEnv)` at `outD`. -/
def remapArgs (inD outD : Nat) (inEnv : Trie ((t : Ty) × K t)) :
    {ts : List Ty} → Tup (Arg K) ts → Tup (Arg K) ts
  | [], () => ()
  | _ :: _, (a, as) => (remapArg inD outD inEnv a, remapArgs inD outD inEnv as)

/-- Update `gatherMap` for a `.let_` node given its result types and optional gather entry. -/
def stepGatherMap (inD : Nat) (gatherMap : Trie GatherEntry) (ts : List Ty)
    (cand? : Option GatherEntry) : Trie GatherEntry :=
  match ts, cand? with
  | [_], some ge => gatherMap.insert inD ge
  | _, _ => gatherMap

/-- Update `gatherMap` for a `.load` node (records `loadub`, `.bits 8`, at byte offset 0). -/
def stepGatherLoadMap (inD : Nat) (baseOff : BaseOffMap) (gatherMap : Trie GatherEntry)
    (t : Ty) (a : Arg K i64) : Trie GatherEntry :=
  match t with
  | .bits 8 =>
    let aKey := levelArg inD a
    let ak := resolveKey baseOff aKey
    gatherMap.insert inD ⟨8, [⟨0, ak, aKey⟩]⟩
  | _ => gatherMap

/-- Match a single-bitvec `.let_` output type against a multi-byte coalescing match. -/
def matchGatherRW (ts : List Ty) (r? : Option (Nat × FKey i64)) :
    Option (Nat × Nat × FKey i64) :=
  match ts, r? with
  | [.bits n], some (kBytes, ptrKey) => some (n, kBytes, ptrKey)
  | _, _ => none

mutual
/-- Plan-guided `Trie`-env rewriter replacing valid gather `.let_` nodes with multi-byte loads. -/
def loadGatherSweepFlat {rs : List Ty} (inD outD : Nat) (baseOff : BaseOffMap)
    (gatherMap : Trie GatherEntry) (plan : GatherPlan) :
    TFlat rs → Trie ((t : Ty) × K t) → TFlat rs
  | .let_ (ts := ts) op k, inEnv =>
    let (doRw, kPlan) := match plan with | .letNode b kp => (b, kp) | _ => (false, .leaf)
    let baseOff' := stepBaseOff inD baseOff op.code (levelArgs inD op.args)
    let cand? := computeLetGather gatherMap inD op.code op.args
    let gatherMap' := stepGatherMap inD gatherMap ts cand?
    if doRw then
      match matchGatherRW ts (cand?.bind matchGather?) with
      | some (n, kBytes, ptrKey) =>
        let ptrOut := remapFKey outD inEnv ptrKey
        let wBits := 8 * kBytes
        if wBits == n then
          let inEnv' := inEnv.insert inD ⟨.bits n, outD⟩
          .load (.bits wBits) ptrOut
            (loadGatherSweepFlat (inD + 1) (outD + 1) baseOff' gatherMap' kPlan k inEnv')
        else
          let inEnv' := inEnv.insert inD ⟨.bits n, outD + 1⟩
          .load (.bits wBits) ptrOut
            (.let_ ⟨.zext wBits n, (.var 0, ())⟩
              (loadGatherSweepFlat (inD + 1) (outD + 2) baseOff' gatherMap' kPlan k inEnv'))
      | none =>
        let args' := remapArgs inD outD inEnv op.args
        let inEnv' := insertFreshWith (fun _ _ o => o) inD outD ts inEnv
        let d := inD + ts.length
        let o := outD + ts.length
        .let_ ⟨op.code, args'⟩
          (loadGatherSweepFlat d o baseOff' gatherMap' kPlan k inEnv')
    else
      let args' := remapArgs inD outD inEnv op.args
      let inEnv' := insertFreshWith (fun _ _ o => o) inD outD ts inEnv
      let d := inD + ts.length
      let o := outD + ts.length
      .let_ ⟨op.code, args'⟩
        (loadGatherSweepFlat d o baseOff' gatherMap' kPlan k inEnv')
  | .roAddr sym k, inEnv =>
    let kPlan := match plan with | .node1 kp => kp | _ => .leaf
    let inEnv' := inEnv.insert inD ⟨i64, outD⟩
    .roAddr sym (loadGatherSweepFlat (inD + 1) (outD + 1) baseOff .empty kPlan k inEnv')
  | .fnAddr sym k, inEnv =>
    let kPlan := match plan with | .node1 kp => kp | _ => .leaf
    let inEnv' := inEnv.insert inD ⟨i64, outD⟩
    .fnAddr sym (loadGatherSweepFlat (inD + 1) (outD + 1) baseOff .empty kPlan k inEnv')
  | .load t a k, inEnv =>
    let kPlan := match plan with | .node1 kp => kp | _ => .leaf
    let gatherMap' := stepGatherLoadMap inD baseOff gatherMap t a
    let a' := remapArg inD outD inEnv a
    let inEnv' := inEnv.insert inD ⟨t, outD⟩
    .load t a' (loadGatherSweepFlat (inD + 1) (outD + 1) baseOff gatherMap' kPlan k inEnv')
  | .store v a k, inEnv =>
    let kPlan := match plan with | .node1 kp => kp | _ => .leaf
    let v' := remapArg inD outD inEnv v
    let a' := remapArg inD outD inEnv a
    .store v' a' (loadGatherSweepFlat inD outD baseOff .empty kPlan k inEnv)
  | .call f bs (hint := h) args k, inEnv =>
    let kPlan := match plan with | .node1 kp => kp | _ => .leaf
    let args' := remapArgs inD outD inEnv args
    let inEnv' := insertFreshWith (fun _ _ o => o) inD outD bs inEnv
    .call f bs (hint := h) args'
      (loadGatherSweepFlat (inD + bs.length) (outD + bs.length) baseOff .empty kPlan k inEnv')
  | .callTable tbl bs idx args k, inEnv =>
    let kPlan := match plan with | .node1 kp => kp | _ => .leaf
    let idx' := remapArg inD outD inEnv idx
    let args' := remapArgs inD outD inEnv args
    let inEnv' := insertFreshWith (fun _ _ o => o) inD outD bs inEnv
    .callTable tbl bs idx' args'
      (loadGatherSweepFlat (inD + bs.length) (outD + bs.length) baseOff .empty kPlan k inEnv')
  | .callInd fn bs args k, inEnv =>
    let kPlan := match plan with | .node1 kp => kp | _ => .leaf
    let fn' := remapArg inD outD inEnv fn
    let args' := remapArgs inD outD inEnv args
    let inEnv' := insertFreshWith (fun _ _ o => o) inD outD bs inEnv
    .callInd fn' bs args'
      (loadGatherSweepFlat (inD + bs.length) (outD + bs.length) baseOff .empty kPlan k inEnv')
  | .jnz c t e, inEnv =>
    let (pt, pe) := match plan with | .node2 pt pe => (pt, pe) | _ => (.leaf, .leaf)
    let c' := remapArg inD outD inEnv c
    .jnz c'
      (loadGatherSweepFlat inD outD baseOff .empty pt t inEnv)
      (loadGatherSweepFlat inD outD baseOff .empty pe e inEnv)
  | .jump j args, inEnv => .jump j (remapArgs inD outD inEnv args)
  | .ret vs, inEnv => .ret (remapArgs inD outD inEnv vs)
  | .exit f args, inEnv => .exit f (remapArgs inD outD inEnv args)
  | .hlt, _ => .hlt
  | .group bodies k, inEnv =>
    let (pb, pk) := match plan with | .groupNode pb pk => (pb, pk) | _ => (.nil, .leaf)
    .group
      (loadGatherSweepBFlat inD outD baseOff pb bodies inEnv)
      (loadGatherSweepFlat inD outD baseOff .empty pk k inEnv)
  | .stackalloc size align ts body k, inEnv =>
    let (pb, pk) := match plan with | .node2 pb pk => (pb, pk) | _ => (.leaf, .leaf)
    let inEnvB := inEnv.insert inD ⟨i64, outD⟩
    let inEnvK := insertFreshWith (fun _ _ o => o) inD outD ts inEnv
    .stackalloc size align ts
      (loadGatherSweepFlat (inD + 1) (outD + 1) baseOff .empty pb body inEnvB)
      (loadGatherSweepFlat (inD + ts.length) (outD + ts.length) baseOff .empty pk k inEnvK)

/-- Block-list companion of `loadGatherSweepFlat`. -/
def loadGatherSweepBFlat {rs : List Ty} (inD outD : Nat) (baseOff : BaseOffMap)
    (planB : GatherPlanBlocks) :
    {sig : List (List Ty)} → TBlocks rs sig → Trie ((t : Ty) × K t) → TBlocks rs sig
  | _, .nil, _ => .nil
  | _, .cons (ts := ts) b bs, inEnv =>
    let (ph, pt) := match planB with | .cons ph pt => (ph, pt) | _ => (.leaf, .nil)
    let inEnv' := insertFreshWith (fun _ _ o => o) inD outD ts inEnv
    .cons
      (loadGatherSweepFlat (inD + ts.length) (outD + ts.length) baseOff .empty ph b inEnv')
      (loadGatherSweepBFlat inD outD baseOff pt bs inEnv)
end

/-- Core gather-rewrite stage without trailing dead-load/dead-let cleanup. -/
def loadGatherCoreFlat (as : List Ty) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  let (_, plan, anyRw) := planLoadGather as.length .empty .empty tf
  if anyRw then
    let initEnv := insertFreshWith (fun _ _ o => o) 0 0 as .empty
    loadGatherSweepFlat as.length as.length .empty .empty plan tf initEnv
  else tf

end OptFlatLoadGather

/-- PHOAS wrapper for `OptFlatLoadGather.loadGatherFlat` (`loadGatherCoreFlat` followed by
`Func.dceWith true true`, returning `denoteFunc (reifyFunc f)` when no gather is rewritten). -/
def Func.loadGather {as rs : List Ty} (f : Func as rs) : Func as rs :=
  let tf := reifyFunc f
  if (OptFlatLoadGather.planLoadGather as.length .empty .empty tf).2.2 then
    Func.dceWith true true (denoteFunc (OptFlatLoadGather.loadGatherCoreFlat as tf))
  else denoteFunc tf

end LeanQbe.T
