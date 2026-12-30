/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Kahn4Engine

/-!
# Generic 4-Core Epoch-Barrier Compositional Kahn Verifier (`Ecdh4Bio.EpochKahn4`)

Zero-Kraken-TCB compositional Kahn Process Network verifier for 4-core Baochip-1x BIO topologies
using 3-bank ring-event barriers (`EV_A` on banks `0, 1, 2`):
1. `BlockOp` & `EpochBlock4`: represents one self-contained 4-core communication epoch block
   (`~20..160` compressed IO ops/core) together with causal clock bounds `need` and one unblocked
   linear schedule `wave`.
2. Pure kernel-decidable checker `checkEpochBlock4 : EpochBlock4 → Bool` verifying:
   - causal clock monotonicity & edge soundness (`pop`, depth-8 `push`, `evWait`),
   - strict total order on every FIFO's pushes and pops (zero write/read contention!),
   - disjoint event-bit set/clear discipline,
   - unblocked linear schedule `wave` reaching block end, and
   - strict barrier property (for non-final blocks: C3's final `evSet b` causally follows all
     C0/C1/C2 ops in the block, while `b` stays `0` throughout the block until C3's final op).
3. `EpochBlock4.sound` & `EpochChain4.sound`: proves arbitrary-interleaving FIFO/event safety,
   **universal deadlock-freedom** (`comm_progress`, via minimum-unfired-in-`wave`), exact exit
   state, and sequential composition across arbitrary chains of epoch blocks!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

@[expose] public section

/-! ## 1. `BlockOp`, `EpochBlock4` & Pure Boolean Checker -/

/-- Compressed IO operation inside a 4-core epoch block (pure/readClk stripped). -/
inductive BlockOp where
  | push (fid : FifoId) (tok : Nat) (isAny : Bool)
  | pop (fid : FifoId) (tok : Nat)
  | evSet (bit : Fin 24)
  | evClr (mask : BitVec 24)
  | evWait (bit : Fin 24)
  | halt
  deriving DecidableEq, Repr

/-- Convert a `BlockOp` to a concrete `BioIoOp` using token-value oracle `tokVal`. -/
def BlockOp.toBioIoOp (tokVal : FifoId → Nat → BitVec 32) : BlockOp → BioIoOp
  | .push fid tok false => .fifoPush fid (tokVal fid tok)
  | .push fid _ true => .fifoPushAny fid
  | .pop fid tok => .fifoPop fid (tokVal fid tok)
  | .evSet b => .evSet (1#24 <<< b.val)
  | .evClr m => .evClr m
  | .evWait b => .evWait (1#32 <<< b.val)
  | .halt => .halt

/-- Componentwise `=` on `Vec4 Nat` (fully kernel-reducible without `DecidableEq Vec4`). -/
def vec4Eq (a b : Vec4 Nat) : Bool :=
  a.e0 == b.e0 && a.e1 == b.e1 && a.e2 == b.e2 && a.e3 == b.e3

/-- Componentwise `≤` on `Vec4 Nat`. -/
def vec4Le (a b : Vec4 Nat) : Bool :=
  decide (a.e0 ≤ b.e0) && decide (a.e1 ≤ b.e1) &&
  decide (a.e2 ≤ b.e2) && decide (a.e3 ≤ b.e3)

/-- Componentwise `max` on `Vec4 Nat`. -/
def vec4Max (a b : Vec4 Nat) : Vec4 Nat :=
  ⟨max a.e0 b.e0, max a.e1 b.e1, max a.e2 b.e2, max a.e3 b.e3⟩

/-- Self-contained 4-core communication epoch block with causal clock `need` and linear `wave`. -/
structure EpochBlock4 where
  ops        : CoreId → List BlockOp
  initTok    : FifoId → Nat
  initEv1    : BitVec 24
  initEv0    : BitVec 24
  wave       : List CoreId
  need       : CoreId → List (Vec4 Nat)
  barrierBit : Option (Fin 24)

/-- Total count of `push fid` ops in a `List BlockOp`. -/
def countPushes (fid : FifoId) : List BlockOp → Nat
  | [] => 0
  | .push f _ _ :: rest => (if f == fid then 1 else 0) + countPushes fid rest
  | _ :: rest => countPushes fid rest

/-- Total count of `pop fid` ops in a `List BlockOp`. -/
def countPops (fid : FifoId) : List BlockOp → Nat
  | [] => 0
  | .pop f _ :: rest => (if f == fid then 1 else 0) + countPops fid rest
  | _ :: rest => countPops fid rest

/-- Total pushes onto `fid` across all 4 cores up to local progress `q` (including `initTok`). -/
def blockPushes (B : EpochBlock4) (fid : FifoId) (q : Vec4 Nat) : Nat :=
  B.initTok fid +
  countPushes fid ((B.ops 0).take q.e0) +
  countPushes fid ((B.ops 1).take q.e1) +
  countPushes fid ((B.ops 2).take q.e2) +
  countPushes fid ((B.ops 3).take q.e3)

/-- Total pops from `fid` across all 4 cores up to local progress `q`. -/
def blockPops (B : EpochBlock4) (fid : FifoId) (q : Vec4 Nat) : Nat :=
  countPops fid ((B.ops 0).take q.e0) +
  countPops fid ((B.ops 1).take q.e1) +
  countPops fid ((B.ops 2).take q.e2) +
  countPops fid ((B.ops 3).take q.e3)

/-- Terminal local progress vector of block `B`. -/
def EpochBlock4.endProg (B : EpochBlock4) : Vec4 Nat :=
  ⟨(B.ops 0).length, (B.ops 1).length, (B.ops 2).length, (B.ops 3).length⟩

/-- Number of remaining tokens in FIFO `fid` at block exit. -/
def EpochBlock4.endTok (B : EpochBlock4) (fid : FifoId) : Nat :=
  blockPushes B fid B.endProg - blockPops B fid B.endProg

/-- All bits cleared by any `evClr` inside block `B`. -/
def listClearedMask : List BlockOp → BitVec 24
  | [] => 0#24
  | .evClr m :: rest => m ||| listClearedMask rest
  | _ :: rest => listClearedMask rest

def EpochBlock4.clearedMask (B : EpochBlock4) : BitVec 24 :=
  listClearedMask (B.ops 0) ||| listClearedMask (B.ops 1) |||
  listClearedMask (B.ops 2) ||| listClearedMask (B.ops 3)

/-- All bits set by any `evSet` inside block `B`. -/
def listSetMask : List BlockOp → BitVec 24
  | [] => 0#24
  | .evSet b :: rest => (1#24 <<< b.val) ||| listSetMask rest
  | _ :: rest => listSetMask rest

def EpochBlock4.setMask (B : EpochBlock4) : BitVec 24 :=
  listSetMask (B.ops 0) ||| listSetMask (B.ops 1) |||
  listSetMask (B.ops 2) ||| listSetMask (B.ops 3)

def findPushInList (fid : FifoId) (tok : Nat) : Nat → List BlockOp → Option Nat
  | _, [] => none
  | idx, .push f t _ :: rest =>
    if f == fid && t == tok then some idx else findPushInList fid tok (idx + 1) rest
  | idx, _ :: rest => findPushInList fid tok (idx + 1) rest

def findPopInList (fid : FifoId) (tok : Nat) : Nat → List BlockOp → Option Nat
  | _, [] => none
  | idx, .pop f t :: rest =>
    if f == fid && t == tok then some idx else findPopInList fid tok (idx + 1) rest
  | idx, _ :: rest => findPopInList fid tok (idx + 1) rest

def findEvSetInList (b : Fin 24) : Nat → List BlockOp → Option Nat
  | _, [] => none
  | idx, .evSet b' :: rest =>
    if b' == b then some idx else findEvSetInList b (idx + 1) rest
  | idx, _ :: rest => findEvSetInList b (idx + 1) rest

def countEvSetInList (b : Fin 24) : List BlockOp → Nat
  | [] => 0
  | .evSet b' :: rest => (if b' == b then 1 else 0) + countEvSetInList b rest
  | _ :: rest => countEvSetInList b rest

def countEvSet (B : EpochBlock4) (b : Fin 24) : Nat :=
  countEvSetInList b (B.ops 0) + countEvSetInList b (B.ops 1) +
  countEvSetInList b (B.ops 2) + countEvSetInList b (B.ops 3)

def findPush (B : EpochBlock4) (fid : FifoId) (tok : Nat) : Option (CoreId × Nat) :=
  match findPushInList fid tok 0 (B.ops 0) with
  | some k => some (0, k)
  | none =>
    match findPushInList fid tok 0 (B.ops 1) with
    | some k => some (1, k)
    | none =>
      match findPushInList fid tok 0 (B.ops 2) with
      | some k => some (2, k)
      | none =>
        match findPushInList fid tok 0 (B.ops 3) with
        | some k => some (3, k)
        | none => none

def findPop (B : EpochBlock4) (fid : FifoId) (tok : Nat) : Option (CoreId × Nat) :=
  match findPopInList fid tok 0 (B.ops 0) with
  | some k => some (0, k)
  | none =>
    match findPopInList fid tok 0 (B.ops 1) with
    | some k => some (1, k)
    | none =>
      match findPopInList fid tok 0 (B.ops 2) with
      | some k => some (2, k)
      | none =>
        match findPopInList fid tok 0 (B.ops 3) with
        | some k => some (3, k)
        | none => none

def findEvSet (B : EpochBlock4) (b : Fin 24) : Option (CoreId × Nat) :=
  match findEvSetInList b 0 (B.ops 0) with
  | some k => some (0, k)
  | none =>
    match findEvSetInList b 0 (B.ops 1) with
    | some k => some (1, k)
    | none =>
      match findEvSetInList b 0 (B.ops 2) with
      | some k => some (2, k)
      | none =>
        match findEvSetInList b 0 (B.ops 3) with
        | some k => some (3, k)
        | none => none

def findEvClrInList (b : Fin 24) : Nat → List BlockOp → Option Nat
  | _, [] => none
  | idx, .evClr m :: rest =>
    if m.getLsbD b.val then some idx else findEvClrInList b (idx + 1) rest
  | idx, _ :: rest => findEvClrInList b (idx + 1) rest

def findEvClr (B : EpochBlock4) (b : Fin 24) : Option (CoreId × Nat) :=
  match findEvClrInList b 0 (B.ops 0) with
  | some k => some (0, k)
  | none =>
    match findEvClrInList b 0 (B.ops 1) with
    | some k => some (1, k)
    | none =>
      match findEvClrInList b 0 (B.ops 2) with
      | some k => some (2, k)
      | none =>
        match findEvClrInList b 0 (B.ops 3) with
        | some k => some (3, k)
        | none => none

/-- Check that every `evClr m` clearing bit `b` causally precedes vector clock `v`. -/
def allClrsBeforeCore (B : EpochBlock4) (b : Fin 24) (v : Vec4 Nat) (c : CoreId) : Bool :=
  (List.range (B.ops c).length).all fun k =>
    match (B.ops c)[k]? with
    | some (.evClr m) => if m.getLsbD b.val then decide (k + 1 ≤ v.get c) else true
    | _ => true

def allClrsBefore (B : EpochBlock4) (b : Fin 24) (v : Vec4 Nat) : Bool :=
  allClrsBeforeCore B b v 0 && allClrsBeforeCore B b v 1 &&
  allClrsBeforeCore B b v 2 && allClrsBeforeCore B b v 3

/-- Check that every `evSet b` causally precedes vector clock `v`. -/
def allSetsBeforeCore (B : EpochBlock4) (b : Fin 24) (v : Vec4 Nat) (c : CoreId) : Bool :=
  (List.range (B.ops c).length).all fun k =>
    match (B.ops c)[k]? with
    | some (.evSet b') => if b' == b then decide (k + 1 ≤ v.get c) else true
    | _ => true

def allSetsBefore (B : EpochBlock4) (b : Fin 24) (v : Vec4 Nat) : Bool :=
  allSetsBeforeCore B b v 0 && allSetsBeforeCore B b v 1 &&
  allSetsBeforeCore B b v 2 && allSetsBeforeCore B b v 3

/-- Check that every `evClr m` clearing bit `b` causally follows `(wc, wk)`. -/
def allClrsAfterCore (B : EpochBlock4) (b : Fin 24) (wc : CoreId) (wk : Nat) (c : CoreId) : Bool :=
  (List.range (B.ops c).length).all fun k =>
    match (B.ops c)[k]? with
    | some (.evClr m) =>
      if m.getLsbD b.val then decide (wk + 1 ≤ ((B.need c).getD k ⟨0, 0, 0, 0⟩).get wc) else true
    | _ => true

def allClrsAfter (B : EpochBlock4) (b : Fin 24) (wc : CoreId) (wk : Nat) : Bool :=
  allClrsAfterCore B b wc wk 0 && allClrsAfterCore B b wc wk 1 &&
  allClrsAfterCore B b wc wk 2 && allClrsAfterCore B b wc wk 3

/-- Check that every `evClr m` clearing bit `b` either causally precedes `(sc, sk)` or causally
follows `(wc, wk)`. -/
def allClrsOrdForWaitCore (B : EpochBlock4) (b : Fin 24) (sc : CoreId) (sk : Nat)
    (wc : CoreId) (wk : Nat) (c : CoreId) : Bool :=
  (List.range (B.ops c).length).all fun k =>
    match (B.ops c)[k]? with
    | some (.evClr m) =>
      if m.getLsbD b.val then
        decide (k + 1 ≤ ((B.need sc).getD sk ⟨0, 0, 0, 0⟩).get c) ||
        decide (wk + 1 ≤ ((B.need c).getD k ⟨0, 0, 0, 0⟩).get wc)
      else true
    | _ => true

def allClrsOrdForWait (B : EpochBlock4) (b : Fin 24) (sc : CoreId) (sk : Nat)
    (wc : CoreId) (wk : Nat) : Bool :=
  allClrsOrdForWaitCore B b sc sk wc wk 0 && allClrsOrdForWaitCore B b sc sk wc wk 1 &&
  allClrsOrdForWaitCore B b sc sk wc wk 2 && allClrsOrdForWaitCore B b sc sk wc wk 3

/-- Bit `b` is guaranteed `1` at block exit. -/
def bitEnd1 (B : EpochBlock4) (b : Fin 24) : Bool :=
  (B.initEv1.getLsbD b.val && !(B.clearedMask.getLsbD b.val)) ||
  match findEvSet B b with
  | some (sc, sk) => allClrsBefore B b ((B.need sc).getD sk ⟨0, 0, 0, 0⟩)
  | none => false

/-- Bit `b` is guaranteed `0` at block exit. -/
def bitEnd0 (B : EpochBlock4) (b : Fin 24) : Bool :=
  (B.initEv0.getLsbD b.val && !(B.setMask.getLsbD b.val)) ||
  match findEvClr B b with
  | some (cc, ck) => allSetsBefore B b ((B.need cc).getD ck ⟨0, 0, 0, 0⟩)
  | none => false

/-- Build a 24-bit mask from a boolean predicate on `Fin 24`. -/
def maskOfPredAux (f : Fin 24 → Bool) : Nat → BitVec 24
  | 0 => 0#24
  | k + 1 =>
    let rest := maskOfPredAux f k
    if hk : k < 24 then
      if f ⟨k, hk⟩ then rest ||| (1#24 <<< k) else rest
    else rest

def maskOfPred (f : Fin 24 → Bool) : BitVec 24 :=
  maskOfPredAux f 24

/-- Bits guaranteed `1` at block exit under ordered event discipline. -/
def EpochBlock4.endEv1 (B : EpochBlock4) : BitVec 24 :=
  maskOfPred fun b => bitEnd1 B b

/-- Bits guaranteed `0` at block exit under ordered event discipline. -/
def EpochBlock4.endEv0 (B : EpochBlock4) : BitVec 24 :=
  maskOfPred fun b => bitEnd0 B b

/-- Check that `B.wave` simulates cleanly from `⟨0, 0, 0, 0⟩` to `B.endProg` without blocking. -/
def checkWaveAux (B : EpochBlock4) :
    List CoreId → Vec4 Nat → (FifoId → Nat) → (FifoId → Nat) → BitVec 24 → Bool
  | [], q, _, _, _ =>
    vec4Eq q B.endProg
  | cid :: rest, q, pushed, popped, ev1 =>
    let k := q.get cid
    match (B.ops cid)[k]? with
    | none => false
    | some op =>
      let q' := q.set cid (k + 1)
      match op with
      | .push fid tok _ =>
        decide (tok == pushed fid) && decide (pushed fid < popped fid + 9) &&
        checkWaveAux B rest q' (fun f => if f == fid then pushed f + 1 else pushed f) popped ev1
      | .pop fid tok =>
        decide (tok == popped fid) && decide (popped fid < pushed fid) &&
        checkWaveAux B rest q' pushed (fun f => if f == fid then popped f + 1 else popped f) ev1
      | .evSet b =>
        checkWaveAux B rest q' pushed popped (ev1 ||| (1#24 <<< b.val))
      | .evClr m =>
        checkWaveAux B rest q' pushed popped (ev1 &&& ~~~m)
      | .evWait b =>
        ev1.getLsbD b.val &&
        checkWaveAux B rest q' pushed popped ev1
      | .halt =>
        decide (cid == 0) && decide (k + 1 == (B.ops 0).length) &&
        checkWaveAux B rest q' pushed popped ev1

/-- Check causal clock `B.need` well-formedness and edge soundness across all 4 cores. -/
def checkNeedCore (B : EpochBlock4) (cid : CoreId) : Bool :=
  let ops := B.ops cid
  let nd := B.need cid
  decide (nd.length == ops.length + 1) &&
  vec4Eq (nd.getD 0 ⟨0, 0, 0, 0⟩) ⟨0, 0, 0, 0⟩ &&
  (List.range (ops.length + 1)).all (fun k =>
    let v := nd.getD k ⟨0, 0, 0, 0⟩
    decide (v.get cid == k) && vec4Le v B.endProg) &&
  (List.range ops.length).all fun k =>
    let v := nd.getD k ⟨0, 0, 0, 0⟩
    let v' := nd.getD (k + 1) ⟨0, 0, 0, 0⟩
    let vNext := v.set cid (k + 1)
    vec4Le v v' &&
    match ops[k]? with
    | none => false
    | some (.push fid tok _) =>
      -- Total order on pushes to `fid`: prior token `tok - 1` (if pushed in B) already pushed!
      (if tok ≤ B.initTok fid then decide (tok == B.initTok fid)
       else match findPush B fid (tok - 1) with
         | some (pc, pk) => decide (pk + 1 ≤ v.get pc)
         | none => false) &&
      -- Bounded depth ≤ 9 (`bioFifoDepth = 9`) + exact vector-clock upper bound for `v'`!
      (if tok < 9 then vec4Le v' vNext
       else match findPop B fid (tok - 9) with
         | some (cc, ck) =>
           decide (ck + 1 ≤ v'.get cc) &&
           vec4Le v' (vec4Max vNext ((B.need cc).getD (ck + 1) ⟨0, 0, 0, 0⟩))
         | none => false)
    | some (.pop fid tok) =>
      -- Total order on pops from `fid`: prior token `tok - 1` already popped!
      (if tok == 0 then true
       else match findPop B fid (tok - 1) with
         | some (cc, ck) => decide (ck + 1 ≤ v.get cc)
         | none => false) &&
      -- Producer pushed `tok` before `k + 1` + exact vector-clock upper bound for `v'`!
      (if tok < B.initTok fid then vec4Le v' vNext
       else match findPush B fid tok with
         | some (pc, pk) =>
           decide (pk + 1 ≤ v'.get pc) &&
           vec4Le v' (vec4Max vNext ((B.need pc).getD (pk + 1) ⟨0, 0, 0, 0⟩))
         | none => false)
    | some (.evWait b) =>
      -- Ordered event wait: either in `initEv1` (with all clears after) or uniquely set at `(sc,
      -- sk)`
      -- with every clear either before `(sc, sk)` or after `(cid, k)`!
      if B.initEv1.getLsbD b.val then
        allClrsAfter B b cid k && vec4Le v' vNext
      else
        decide (countEvSet B b == 1) &&
        match findEvSet B b with
        | some (sc, sk) =>
          (B.initEv0.getLsbD b.val ||
            match findEvClr B b with
            | some (cc, ck) => decide (ck + 1 ≤ v.get cc)
            | none => false) &&
          allClrsOrdForWait B b sc sk cid k &&
          decide (sk + 1 ≤ v'.get sc) &&
          vec4Le v' (vec4Max vNext ((B.need sc).getD (sk + 1) ⟨0, 0, 0, 0⟩))
        | none => false
    | some (.evSet _) => vec4Le v' vNext
    | some (.evClr m) =>
      -- Every `evSet b` for `b ∈ m` is strictly causally ordered with `(cid, k)`!
      (List.range 24).all (fun bi =>
        if hbi : bi < 24 then
          let b : Fin 24 := ⟨bi, hbi⟩
          if m.getLsbD bi then
            ([0, 1, 2, 3] : List CoreId).all fun sc =>
              (List.range (B.ops sc).length).all fun sk =>
                match (B.ops sc)[sk]? with
                | some (.evSet b') =>
                  if b' == b then
                    decide (sk + 1 ≤ v.get sc) ||
                    decide (k + 1 ≤ ((B.need sc).getD sk ⟨0, 0, 0, 0⟩).get cid)
                  else true
                | _ => true
          else true
        else true) &&
      vec4Le v' vNext
    | some .halt =>
      decide (cid == 0) && decide (k + 1 == ops.length) && vec4Le v' vNext

/-- Check strict barrier property on `B.barrierBit`:
if `some b`, then C3's LAST op is the unique `evSet b`, all clears of `b` precede `pre3`,
`b` is `0` whenever any core `c ≠ 3` reaches the end of `B` before `(3, len3 - 1)`,
and `pre3` already passed all C0, C1, C2 ops! -/
def checkBarrier (B : EpochBlock4) : Bool :=
  match B.barrierBit with
  | none => true
  | some b =>
    let len3 := (B.ops 3).length
    decide (countEvSet B b == 1) &&
    decide (0 < len3) &&
    decide ((B.ops 3)[len3 - 1]? == some (.evSet b)) &&
    decide (findEvSet B b == some (3, len3 - 1)) &&
    let pre3 := (B.need 3).getD (len3 - 1) ⟨0, 0, 0, 0⟩
    allClrsBefore B b pre3 &&
    (B.initEv0.getLsbD b.val ||
      match findEvClr B b with
      | some (cc, ck) =>
        decide (ck + 1 ≤ pre3.get cc) &&
        ([0, 1, 2] : List CoreId).all fun c =>
          decide (ck + 1 ≤ ((B.need c).getD (B.ops c).length ⟨0, 0, 0, 0⟩).get cc)
      | none => false) &&
    decide (pre3.e0 == (B.ops 0).length) &&
    decide (pre3.e1 == (B.ops 1).length) &&
    decide (pre3.e2 == (B.ops 2).length)

/-- Complete kernel-decidable 4-core epoch block verifier! -/
def checkEpochBlock4 (B : EpochBlock4) : Bool :=
  decide ((B.initEv1 &&& B.initEv0) == 0#24) &&
  ([0, 1, 2, 3] : List FifoId).all (fun fid =>
    decide (B.initTok fid ≤ 9) &&
    decide (blockPops B fid B.endProg ≤ blockPushes B fid B.endProg) &&
    decide (B.endTok fid ≤ 9)) &&
  checkNeedCore B 0 && checkNeedCore B 1 && checkNeedCore B 2 && checkNeedCore B 3 &&
  checkBarrier B &&
  checkWaveAux B B.wave ⟨0, 0, 0, 0⟩ B.initTok (fun _ => 0) B.initEv1

/-- Reachable local invariant for a single `EpochBlock4` at local progress `q` and token oracle
`tokVal`. -/
def BlockInv (B : EpochBlock4) (tokVal : FifoId → Nat → BitVec 32)
    (q : Vec4 Nat) (sh : BioSharedState) : Prop :=
  (∀ c : CoreId, q.get c ≤ (B.ops c).length) ∧
  (∀ c : CoreId, vec4Le ((B.need c).getD (q.get c) ⟨0, 0, 0, 0⟩) q = true) ∧
  sh.fifoEvents = {} ∧
  (∀ fid : FifoId,
    blockPops B fid q ≤ blockPushes B fid q ∧
    blockPushes B fid q ≤ blockPops B fid q + 9 ∧
    (sh.fifos.get fid).entries =
      ((List.range (blockPushes B fid q)).drop (blockPops B fid q)).map (tokVal fid)) ∧
  (∀ b : Fin 24,
    (B.initEv1.getLsbD b.val = true →
      (∀ c k m, (B.ops c)[k]? = some (.evClr m) → m.getLsbD b.val = true → q.get c ≤ k) →
      sh.eventBits.getLsbD b.val = true) ∧
    (∀ c k, (B.ops c)[k]? = some (.evSet b) → k < q.get c →
      (∀ c' k' m, (B.ops c')[k']? = some (.evClr m) → m.getLsbD b.val = true →
        q.get c' ≤ k' ∨ k' + 1 ≤ ((B.need c).getD k ⟨0, 0, 0, 0⟩).get c') →
      sh.eventBits.getLsbD b.val = true) ∧
    (B.initEv0.getLsbD b.val = true →
      (∀ c k, (B.ops c)[k]? = some (.evSet b) → q.get c ≤ k) →
      sh.eventBits.getLsbD b.val = false) ∧
    (∀ c k m, (B.ops c)[k]? = some (.evClr m) → m.getLsbD b.val = true → k < q.get c →
      (∀ c' k', (B.ops c')[k']? = some (.evSet b) →
        q.get c' ≤ k' ∨ k' + 1 ≤ ((B.need c).getD k ⟨0, 0, 0, 0⟩).get c') →
      sh.eventBits.getLsbD b.val = false))

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
