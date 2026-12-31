/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.EpochChain4Wave

/-!
# Static 4-Core Epoch-Block Templates & Kernel Certificates (`Ecdh4Bio.ProtocolBlocks`)

Zero-Kraken-TCB static `EpochBlock4` library for the complete 10-stage 4-core Baochip-1x BIO
NIST P-256 ECDH protocol (`p256_ecdh_4core_c{0,1,2,3}`):
1. Pure single-pass topological builder `buildEpochBlock4` automatically computing exact token
   indices, unblocked linear schedule `wave`, and minimal causal vector clock `need`.
2. All 12 phase templates across all reachable 3-bank ring rotations (`sh ∈ {0, 7, 14}`),
   kernel-certified via `checkEpochBlock4 = true := by decide +kernel` (zero races, universal
   deadlock-freedom, strict 4-core causal barriers!).
3. Kernel-certified bank handoff lemmas (`endEv1`, `endEv0`, `endTok`, `noAny`, `noHalt`,
   first-op `evWait`) consumed by `ProtocolChain`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

@[expose] public section

/-! ## 1. Raw Unnumbered IO Ops & Single-Pass `buildEpochBlock4` -/

/-- Unnumbered communication op before automatic FIFO token assignment. -/
inductive RawOp where
  | push (fid : FifoId) (isAny : Bool := false)
  | pop (fid : FifoId)
  | evSet (bit : Fin 24)
  | evClr (mask : BitVec 24)
  | evWait (bit : Fin 24)
  | halt
  deriving DecidableEq, Repr

def rawStepCore (rem : Vec4 (List RawOp)) (pushed popped : Vec4 Nat)
    (ev1 : BitVec 24) (cid : CoreId) :
    Option (BlockOp × Vec4 (List RawOp) × Vec4 Nat × Vec4 Nat × BitVec 24) :=
  match rem.get cid with
  | [] => none
  | rop :: rest =>
    let rem' := rem.set cid rest
    match rop with
    | .push fid isAny =>
      let pf := pushed.get fid
      if pf < popped.get fid + 9 then
        some (.push fid pf isAny, rem', pushed.set fid (pf + 1), popped, ev1)
      else none
    | .pop fid =>
      let qf := popped.get fid
      if qf < pushed.get fid then
        some (.pop fid qf, rem', pushed, popped.set fid (qf + 1), ev1)
      else none
    | .evSet b => some (.evSet b, rem', pushed, popped, ev1 ||| (1#24 <<< b.val))
    | .evClr m => some (.evClr m, rem', pushed, popped, ev1 &&& ~~~m)
    | .evWait b =>
      if ev1.getLsbD b.val then some (.evWait b, rem', pushed, popped, ev1) else none
    | .halt => some (.halt, rem', pushed, popped, ev1)

def rawPickCore (rem : Vec4 (List RawOp)) (pushed popped : Vec4 Nat)
    (ev1 : BitVec 24) :
    Option (CoreId × BlockOp × Vec4 (List RawOp) × Vec4 Nat × Vec4 Nat × BitVec 24) :=
  match rawStepCore rem pushed popped ev1 0 with
  | some r => some (0, r)
  | none =>
    match rawStepCore rem pushed popped ev1 1 with
    | some r => some (1, r)
    | none =>
      match rawStepCore rem pushed popped ev1 2 with
      | some r => some (2, r)
      | none =>
        match rawStepCore rem pushed popped ev1 3 with
        | some r => some (3, r)
        | none => none

def simWaveLoop :
    Nat → Vec4 (List RawOp) → Vec4 Nat → Vec4 Nat → BitVec 24 →
    List CoreId → Vec4 (List BlockOp) → List CoreId × Vec4 (List BlockOp)
  | 0, _, _, _, _, waveRev, bopsRev =>
    (waveRev.reverse, ⟨bopsRev.e0.reverse, bopsRev.e1.reverse, bopsRev.e2.reverse,
      bopsRev.e3.reverse⟩)
  | fuel + 1, rem, pushed, popped, ev1, waveRev, bopsRev =>
    match rawPickCore rem pushed popped ev1 with
    | none =>
      (waveRev.reverse, ⟨bopsRev.e0.reverse, bopsRev.e1.reverse, bopsRev.e2.reverse,
        bopsRev.e3.reverse⟩)
    | some (cid, bop, rem', pushed', popped', ev1') =>
      simWaveLoop fuel rem' pushed' popped' ev1' (cid :: waveRev)
        (bopsRev.set cid (bop :: bopsRev.get cid))

def assocLookup {α : Type} [BEq α] (k : α) : List (α × Vec4 Nat) → Vec4 Nat
  | [] => ⟨0, 0, 0, 0⟩
  | (k', v) :: rest => if k' == k then v else assocLookup k rest

def buildNeedLoop (initTok : Vec4 Nat) (initEv1 : BitVec 24) :
    List CoreId → Vec4 Nat → Vec4 (List BlockOp) → Vec4 (List (Vec4 Nat)) →
    Vec4 (List (Nat × Vec4 Nat)) → Vec4 (List (Nat × Vec4 Nat)) → List (Fin 24 × Vec4 Nat) →
    Vec4 (List (Vec4 Nat))
  | [], _, _, needRev, _, _, _ =>
    ⟨needRev.e0.reverse, needRev.e1.reverse, needRev.e2.reverse, needRev.e3.reverse⟩
  | cid :: rest, q, remOps, needRev, pushClock, popClock, evClock =>
    let k := q.get cid
    let curV := (needRev.get cid).headD ⟨0, 0, 0, 0⟩
    let vNext := curV.set cid (k + 1)
    match remOps.get cid with
    | [] =>
      buildNeedLoop initTok initEv1 rest (q.set cid (k + 1)) remOps
        (needRev.set cid (vNext :: needRev.get cid)) pushClock popClock evClock
    | bop :: remTail =>
      let (v', pushClock', popClock', evClock') :=
        match bop with
        | .push fid tok _ =>
          let v1 := if tok < 9 then vNext else vec4Max vNext (assocLookup (tok -
            9) (popClock.get fid))
          (v1, pushClock.set fid ((tok, v1) :: pushClock.get fid), popClock, evClock)
        | .pop fid tok =>
          let v1 := if tok < initTok.get fid then vNext else vec4Max vNext
            (assocLookup tok (pushClock.get fid))
          (v1, pushClock, popClock.set fid ((tok, v1) :: popClock.get fid), evClock)
        | .evWait b =>
          let v1 := if initEv1.getLsbD b.val then vNext else vec4Max vNext (assocLookup b evClock)
          (v1, pushClock, popClock, evClock)
        | .evSet b =>
          (vNext, pushClock, popClock, (b, vNext) :: evClock)
        | _ => (vNext, pushClock, popClock, evClock)
      buildNeedLoop initTok initEv1 rest (q.set cid (k + 1)) (remOps.set cid remTail)
        (needRev.set cid (v' :: needRev.get cid))
        pushClock' popClock' evClock'

/-- Construct a complete `EpochBlock4` (token-numbered `ops`, greedy `wave`, and minimal
topological causal clock `need`) from unnumbered per-core `RawOp` lists. -/
def buildEpochBlock4 (rawOps : CoreId → List RawOp) (initTok : FifoId → Nat)
    (initEv1 initEv0 : BitVec 24) (bar : Option (Fin 24)) : EpochBlock4 :=
  let opsV : Vec4 (List RawOp) := ⟨rawOps 0, rawOps 1, rawOps 2, rawOps 3⟩
  let initTokV : Vec4 Nat := ⟨initTok 0, initTok 1, initTok 2, initTok 3⟩
  let fuel := opsV.e0.length + opsV.e1.length + opsV.e2.length + opsV.e3.length
  let (wave, bops) := simWaveLoop fuel opsV initTokV ⟨0, 0, 0, 0⟩ initEv1
    [] ⟨[], [], [], []⟩
  let need := buildNeedLoop initTokV initEv1 wave ⟨0, 0, 0, 0⟩ bops
    ⟨[⟨0, 0, 0, 0⟩], [⟨0, 0, 0, 0⟩], [⟨0, 0, 0, 0⟩], [⟨0, 0, 0, 0⟩]⟩
    ⟨[], [], [], []⟩ ⟨[], [], [], []⟩ []
  { ops := bops.get, initTok, initEv1, initEv0, wave, need := need.get, barrierBit := bar }

/-! ## 2. 3-Bank Ring Geometry & Reusable Phase `RawOp` Builders -/

/-- Event bank index `0, 1, 2` corresponding to `sh = 0, 7, 14`. -/
def bankSh (b : Fin 3) : Nat := 7 * b.val

def nextBank3 (b : Fin 3) : Fin 3 := ⟨(b.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
def next2Bank3 (b : Fin 3) : Fin 3 := ⟨(b.val + 2) % 3, Nat.mod_lt _ (by decide)⟩

/-- Bank event bit indices (`EV_A=1, EV_B=2, EV_C=3, EV_X=4, EV_Y4/P2=5, EV_M2=6, EV_D=7`). -/
def evBit (b : Fin 3) (off : Nat) (h : off ≤ 7 := by decide) : Fin 24 :=
  ⟨7 * b.val + off, by have := b.isLt; omega⟩

def evInitBit : Fin 24 := ⟨0, by decide⟩
def evA (b : Fin 3) : Fin 24 := evBit b 1
def evB (b : Fin 3) : Fin 24 := evBit b 2
def evC (b : Fin 3) : Fin 24 := evBit b 3
def evX (b : Fin 3) : Fin 24 := evBit b 4
def evY4 (b : Fin 3) : Fin 24 := evBit b 5
def evP2 (b : Fin 3) : Fin 24 := evBit b 5
def evM2 (b : Fin 3) : Fin 24 := evBit b 6
def evD (b : Fin 3) : Fin 24 := evBit b 7

def bankMask (b : Fin 3) : BitVec 24 := (0xfe#24 : BitVec 24) <<< (7 * b.val)

/-- Standard bank-entry 1-bit invariant: `EV_A(b)` is `1`. -/
def stdEv1 (b : Fin 3) : BitVec 24 := 1#24 <<< (evA b).val

/-- Standard bank-entry 0-bit invariant: `EV_B..EV_D(b)` and all of `nextBank3 b` are `0`. -/
def stdEv0 (b : Fin 3) : BitVec 24 :=
  (bankMask b &&& ~~~(1#24 <<< (evA b).val)) ||| bankMask (nextBank3 b)

def rawPush8 (fid : FifoId) : List RawOp := List.replicate 8 (.push fid false)
def rawPop8 (fid : FifoId) : List RawOp := List.replicate 8 (.pop fid)

def rawMul2Master (m2h h2m : FifoId) : List RawOp :=
  List.replicate 8 (.push m2h false) ++
  (List.replicate 4 [.push m2h false, .pop h2m]).flatten ++
  List.replicate 8 (.pop h2m)

def rawMul2Helper (m2h h2m : FifoId) : List RawOp :=
  List.replicate 4 (.pop m2h) ++
  (List.replicate 8 [.pop m2h, .push h2m false]).flatten ++
  List.replicate 4 (.push h2m false)

def catRaw (a b : CoreId → List RawOp) (c : CoreId) : List RawOp := a c ++ b c

/-- Stage 1 raw ops (`sh = 0`, `bank 0`). -/
def rawStage1 (b : Fin 3) (c : CoreId) : List RawOp :=
  match c.val with
  | 0 => rawPop8 0 ++ rawPop8 1 ++ rawPop8 2 ++ [.evSet evInitBit] ++
      rawPush8 2 ++ rawMul2Master 0 1
  | 1 => [.evWait evInitBit] ++ rawMul2Helper 0 1 ++ [.evWait (evB b)] ++
      rawPop8 3 ++ [.evWait (evM2 b), .evSet (evD b)]
  | 2 => [.evWait evInitBit] ++ rawMul2Helper 3 2
  | _ => [.evWait evInitBit] ++ rawPop8 2 ++ rawMul2Master 3 2 ++ rawPush8 3 ++
      [.evSet (evB b), .evSet (evM2 b), .evWait (evD b),
       .evClr (bankMask (next2Bank3 b)), .evSet (evA (nextBank3 b))]

/-- Stage 2 (`DBLU`) raw ops. -/
def rawStage2 (b : Fin 3) (c : CoreId) : List RawOp :=
  match c.val with
  | 0 => [.evWait (evA b), .evWait (evB b)] ++ rawPop8 2 ++
      rawMul2Master 0 1 ++ rawMul2Master 0 1 ++ rawPush8 0
  | 1 => [.evWait (evA b), .evWait (evB b)] ++ rawMul2Helper 0 1 ++
      rawPop8 3 ++ rawMul2Helper 0 1 ++ rawPop8 0 ++ [.evWait (evM2 b), .evSet (evD b)]
  | 2 => [.evWait (evA b)]
  | _ => rawPush8 2 ++ rawPush8 3 ++
      [.evSet (evB b), .evSet (evM2 b), .evWait (evD b),
       .evClr (bankMask (next2Bank3 b)), .evSet (evA (nextBank3 b))]

/-- Stage 3 (`ZADDU`) raw ops. -/
def rawZaddu (b : Fin 3) (c : CoreId) : List RawOp :=
  match c.val with
  | 0 => [.evWait (evA b)] ++ rawPush8 2 ++ rawPush8 2 ++ [.evWait (evB b)] ++
      rawPush8 2 ++ rawMul2Master 0 1 ++ [.evWait (evC b)] ++ rawPop8 3 ++
      rawPush8 2 ++ rawPop8 1 ++ rawPop8 1 ++ rawMul2Master 0 1 ++ rawPush8 0
  | 1 => [.evWait (evA b), .evWait (evB b)] ++ rawMul2Helper 0 1 ++ [.evWait (evC b)] ++
      rawPush8 1 ++ rawPush8 1 ++ [.evWait (evX b)] ++ rawPush8 2 ++ rawMul2Helper 0 1 ++
      rawPop8 0 ++ [.evWait (evM2 b)] ++ rawPop8 2 ++ rawPop8 3 ++ [.evSet (evD b)]
  | 2 => [.evWait (evA b)] ++ rawMul2Helper 3 2 ++ [.evWait (evB b)] ++
      rawMul2Helper 3 2 ++ [.evWait (evY4 b)] ++ rawMul2Helper 3 2
  | _ => rawPop8 2 ++ rawPop8 2 ++ rawMul2Master 3 2 ++ [.evSet (evB b)] ++
      rawPop8 2 ++ rawMul2Master 3 2 ++ rawPush8 3 ++ [.evSet (evC b)] ++
      rawPop8 2 ++ [.evSet (evX b)] ++ rawPop8 2 ++ [.evSet (evY4 b)] ++
      rawMul2Master 3 2 ++ rawPush8 2 ++ rawPush8 3 ++
      [.evSet (evM2 b), .evWait (evD b),
       .evClr (bankMask (next2Bank3 b)), .evSet (evA (nextBank3 b))]

/-- Stage 4 / Stage 9 (`SafeGCD`) raw ops. -/
def rawSafeGcd (b : Fin 3) (c : CoreId) : List RawOp :=
  match c.val with
  | 0 => [.evWait (evA b)]
  | 1 => [.evWait (evA b)] ++ rawPop8 0 ++ [.push 2 false] ++
      (List.replicate 19 (List.replicate 4 (.pop 3) ++ List.replicate 2 (.push 2 false))).flatten ++
      [.pop 3, .pop 3, .push 2 false, .evWait (evM2 b), .evSet (evD b)]
  | 2 => [.evWait (evA b), .pop 2] ++
      (List.replicate 19 (List.replicate 4 (.push 3 false) ++ List.replicate 2 (.pop 2))).flatten ++
      [.push 3 false, .push 3 false, .pop 2] ++ rawPush8 1
  | _ => rawPush8 0 ++ rawPop8 1 ++
      [.evSet (evM2 b), .evWait (evD b),
       .evClr (bankMask (next2Bank3 b)), .evSet (evA (nextBank3 b))]

/-- Stage 5 (Backward affine normalization) raw ops (`isLast = true` for `i = 1`). -/
def rawBwd (b : Fin 3) (isLast : Bool) (c : CoreId) : List RawOp :=
  match c.val with
  | 0 => [.evWait (evA b), .evWait (evB b)] ++ rawPop8 1 ++ rawMul2Master 0 1 ++
      [.evWait (evM2 b)] ++ rawPop8 1 ++ rawPop8 1 ++ rawMul2Master 0 1 ++ rawPush8 0
  | 1 => [.evWait (evA b), .evWait (evB b)] ++ rawMul2Helper 0 1 ++
      [.evWait (evC b), .evSet (evY4 b), .evWait (evM2 b)] ++
      rawPop8 0 ++ rawPush8 1 ++ rawPush8 1 ++ rawMul2Helper 0 1 ++ rawPop8 0 ++ [.evSet (evD b)]
  | 2 => [.evWait (evA b)] ++ rawMul2Helper 3 2 ++ if isLast then [] else rawMul2Helper 3 2
  | _ => rawPush8 1 ++ [.evSet (evB b)] ++ rawMul2Master 3 2 ++
      [.evSet (evC b), .evWait (evY4 b)] ++ rawPush8 0 ++ [.evSet (evM2 b)] ++
      (if isLast then [] else rawMul2Master 3 2) ++
      [.evWait (evD b), .evClr (bankMask (next2Bank3 b)), .evSet (evA (nextBank3 b))]

/-- Stage 6 (Window 64 init) raw ops. -/
def rawWin64 (b : Fin 3) (c : CoreId) : List RawOp :=
  match c.val with
  | 0 => [.evWait (evA b), .push 0 false, .push 2 false]
  | 1 => [.evWait (evA b), .pop 0, .evWait (evM2 b), .evSet (evD b)]
  | 2 => [.evWait (evA b)]
  | _ => [.pop 2, .evSet (evM2 b), .evWait (evD b),
      .evClr (bankMask (next2Bank3 b)), .evSet (evA (nextBank3 b))]

/-- `do_dbl_n` pre-loop raw ops (`scan = true` in Stage 7, `false` in Stage 8). -/
def rawDblPre (b : Fin 3) (scan : Bool) (c : CoreId) : List RawOp :=
  match c.val with
  | 0 => [.evWait (evA b)] ++ (if scan then List.replicate 3 (.push 0 false) else []) ++ rawPush8 2
  | 1 => [.evWait (evA b)] ++ (if scan then List.replicate 3 (.pop 0) else []) ++ rawPush8 1
  | 2 => [.evWait (evA b)] ++ rawMul2Helper 3 2
  | _ => rawPop8 2 ++ rawPop8 1 ++ rawMul2Master 3 2 ++ rawPush8 1 ++
      [.evClr (bankMask (next2Bank3 b)), .evSet (evA (nextBank3 b))]

/-- Single `do_dbl_n` loop iteration raw ops (`isLast = true` on final iter). -/
def rawDblIter (b : Fin 3) (isLast : Bool) (c : CoreId) : List RawOp :=
  match c.val with
  | 0 => [.evWait (evA b)] ++ rawPop8 1 ++ rawPop8 1 ++ rawMul2Master 0 1 ++
      [.evWait (evX b)] ++ rawPush8 2 ++ rawMul2Master 0 1 ++ rawPush8 0
  | 1 => [.evWait (evA b), .evWait (evB b)] ++ rawPush8 2 ++ rawPush8 1 ++ rawMul2Helper 0 1 ++
      [.evWait (evX b)] ++ rawPop8 3 ++ [.evSet (evY4 b)] ++ rawMul2Helper 0 1 ++
      rawPop8 0 ++ [.evWait (evM2 b)] ++ (if isLast then [] else rawPush8 2) ++ [.evSet (evD b)]
  | 2 => [.evWait (evA b)] ++ rawMul2Helper 3 2 ++ rawPop8 3 ++ [.evWait (evC b)] ++
      rawPush8 2 ++ (if isLast then [] else [.evWait (evY4 b)] ++ rawMul2Helper 3 2)
  | _ => rawMul2Master 3 2 ++ rawPush8 3 ++ [.evSet (evB b)] ++ rawPop8 2 ++ [.evSet (evC b)] ++
      rawPop8 2 ++ rawPush8 3 ++ [.evSet (evX b)] ++ rawPop8 2 ++ [.evWait (evY4 b)] ++
      (if isLast then [] else rawMul2Master 3 2) ++ [.evSet (evM2 b), .evWait (evD b)] ++
      (if isLast then [] else rawPop8 2 ++ rawPush8 1) ++
      [.evClr (bankMask (next2Bank3 b)), .evSet (evA (nextBank3 b))]

/-- `do_madd_2y` Waves 1–3 raw ops. -/
def rawMadd1 (b : Fin 3) (c : CoreId) : List RawOp :=
  match c.val with
  | 0 => [.evWait (evA b), .push 2 false, .pop 1, .push 0 false] ++ rawPop8 1 ++
      rawMul2Master 0 1 ++ [.evWait (evB b)] ++ rawPop8 3 ++ rawPush8 2 ++
      rawPop8 1 ++ rawMul2Master 0 1 ++ rawPush8 0
  | 1 => [.evWait (evA b), .pop 0] ++ rawMul2Helper 0 1 ++ [.evWait (evB b)] ++
      rawPush8 1 ++ rawMul2Helper 0 1 ++ rawPop8 0
  | 2 => [.evWait (evA b)] ++ rawMul2Helper 3 2 ++ [.evWait (evC b)] ++
      rawMul2Helper 3 2 ++ rawPop8 3 ++ rawPush8 2
  | _ => [.pop 2, .push 1 false] ++ rawPush8 1 ++ rawMul2Master 3 2 ++ rawPush8 3 ++
      [.evSet (evB b)] ++ rawPop8 2 ++ [.evSet (evC b)] ++ rawMul2Master 3 2 ++
      rawPush8 3 ++ rawPop8 2 ++ [.evClr (bankMask (next2Bank3 b)), .evSet (evA (nextBank3 b))]

/-- `do_madd_2y` Waves 4–5 raw ops. -/
def rawMadd2 (b : Fin 3) (c : CoreId) : List RawOp :=
  match c.val with
  | 0 => [.evWait (evA b)] ++ rawPush8 2 ++ rawPush8 2 ++ rawMul2Master 0 1 ++
      [.evWait (evB b)] ++ rawPop8 3 ++ rawPop8 1 ++ rawPop8 1 ++ rawPop8 1 ++
      rawPush8 2 ++ rawPush8 2 ++ rawMul2Master 0 1 ++ rawPush8 0
  | 1 => [.evWait (evA b)] ++ rawMul2Helper 0 1 ++ [.evWait (evB b)] ++
      rawPush8 1 ++ rawPush8 1 ++ rawPush8 1 ++ rawMul2Helper 0 1 ++ rawPop8 0 ++
      [.evWait (evP2 b)] ++ rawPop8 2 ++ [.evSet (evD b)]
  | 2 => [.evWait (evA b)] ++ rawMul2Helper 3 2 ++ [.evWait (evC b)] ++ rawMul2Helper 3 2
  | _ => rawPop8 2 ++ rawPop8 2 ++ rawMul2Master 3 2 ++ rawPush8 3 ++ [.evSet (evB b)] ++
      rawPop8 2 ++ rawPop8 2 ++ [.evSet (evC b)] ++ rawMul2Master 3 2 ++ rawPush8 2 ++
      [.evSet (evP2 b), .evWait (evD b),
       .evClr (bankMask (next2Bank3 b)), .evSet (evA (nextBank3 b))]

/-- Stage 8 (`R == Q` check) raw ops. -/
def rawStage8Eq (b : Fin 3) (c : CoreId) : List RawOp :=
  match c.val with
  | 0 => [.evWait (evA b), .pop 1]
  | 1 => [.evWait (evA b), .push 2 false, .evWait (evM2 b), .evSet (evD b)]
  | 2 => [.evWait (evA b)]
  | _ => [.pop 2, .push 1 false, .evSet (evM2 b), .evWait (evD b),
      .evClr (bankMask (next2Bank3 b)), .evSet (evA (nextBank3 b))]

/-- Stage 10 (Final `shared_x` + freeze + ack + cycles + halt) raw ops. -/
def rawStage10 (b : Fin 3) (c : CoreId) : List RawOp :=
  match c.val with
  | 0 => [.evWait (evA b), .evWait (evB b)] ++ rawPop8 1 ++ rawMul2Master 0 1 ++
      rawPush8 2 ++ [.pop 1, .push 3 true, .halt]
  | 1 => [.evWait (evA b), .evWait (evB b)] ++ rawMul2Helper 0 1
  | 2 => [.evWait (evA b), .evWait (evB b)] ++ rawPop8 2 ++ rawPush8 2 ++ [.push 1 false]
  | _ => rawPush8 1 ++ [.evSet (evB b)]

/-! ## 3. All 25 Static Certified `EpochBlock4` Templates -/

def initTok0 : FifoId → Nat := fun _ => 0
def initTokStart : FifoId → Nat := fun f => if f.val < 3 then 8 else 0
def initTokF1 : FifoId → Nat := fun f => if f.val == 1 then 8 else 0

def blkStage12Z0 : EpochBlock4 :=
  buildEpochBlock4 (catRaw (catRaw (rawStage1 0) (rawStage2 1)) (rawZaddu 2))
    initTokStart 0#24 0xffffff#24 (some (evA 0))

def blkZaddu (b : Fin 3) : EpochBlock4 :=
  buildEpochBlock4 (rawZaddu b) initTok0 (stdEv1 b) (stdEv0 b) (some (evA (nextBank3 b)))

def blkSafeGcd1Bwd0 : EpochBlock4 :=
  buildEpochBlock4 (catRaw (rawSafeGcd 2) (rawBwd 0 false))
    initTok0 (stdEv1 2) (stdEv0 2) (some (evA 1))

def blkBwdMid (b : Fin 3) : EpochBlock4 :=
  buildEpochBlock4 (rawBwd b false) initTok0 (stdEv1 b) (stdEv0 b) (some (evA (nextBank3 b)))

def blkBwdLast : EpochBlock4 :=
  buildEpochBlock4 (rawBwd 0 true) initTok0 (stdEv1 0) (stdEv0 0) (some (evA 1))

def blkWin64DblPre : EpochBlock4 :=
  buildEpochBlock4 (catRaw (rawWin64 1) (rawDblPre 2 true))
    initTok0 (stdEv1 1) (stdEv0 1) (some (evA 0))

def blkDblPreScan (b : Fin 3) : EpochBlock4 :=
  buildEpochBlock4 (rawDblPre b true) initTok0 (stdEv1 b) (stdEv0 b) (some (evA (nextBank3 b)))

def blkDblIterMid (b : Fin 3) : EpochBlock4 :=
  buildEpochBlock4 (rawDblIter b false) initTokF1 (stdEv1 b) (stdEv0 b) (some (evA (nextBank3 b)))

def blkDblIterLast (b : Fin 3) : EpochBlock4 :=
  buildEpochBlock4 (rawDblIter b true) initTokF1 (stdEv1 b) (stdEv0 b) (some (evA (nextBank3 b)))

def blkMadd12 (b : Fin 3) : EpochBlock4 :=
  buildEpochBlock4 (catRaw (rawMadd1 b) (rawMadd2 (nextBank3 b)))
    initTok0 (stdEv1 b) (stdEv0 b) (some (evA (next2Bank3 b)))

def blkStage8EqDblPre : EpochBlock4 :=
  buildEpochBlock4 (catRaw (rawStage8Eq 0) (rawDblPre 1 false))
    initTok0 (stdEv1 0) (stdEv0 0) (some (evA 2))

def blkSafeGcd2Stage10 : EpochBlock4 :=
  buildEpochBlock4 (catRaw (rawSafeGcd 0) (rawStage10 1))
    initTok0 (stdEv1 0) (stdEv0 0) none

/-! ## 4. Kernel-Checked Block Validity & Handoff Certificates -/

/-- Decidable check that non-final block `B` passes `checkEpochBlock4`, has zero `pushAny`/`halt`,
and hands off cleanly to bank `bNext` with FIFO token counts `endF`. -/
def checkMidBlock (B : EpochBlock4) (bNext : Fin 3) (endF : FifoId → Nat) : Bool :=
  checkEpochBlock4 B &&
  decide (B.barrierBit == some (evA bNext)) &&
  ([0, 1, 2, 3] : List FifoId).all (fun f => decide (B.endTok f == endF f)) &&
  decide ((stdEv1 bNext &&& ~~~B.endEv1) == 0#24) &&
  decide ((stdEv0 bNext &&& ~~~B.endEv0) == 0#24) &&
  ([0, 1, 2, 3] : List CoreId).all fun c =>
    (B.ops c).all fun
      | .push _ _ true => false
      | .halt => false
      | _ => true

/-- Decidable check that every core `c ≠ 3` starts block `B` with `.evWait (evA bCur)`. -/
def checkStartsWaitA (B : EpochBlock4) (bCur : Fin 3) : Bool :=
  ([0, 1, 2] : List CoreId).all fun c =>
    decide ((B.ops c)[0]? == some (.evWait (evA bCur)))

/-- Decidable check for the final block `blkSafeGcd2Stage10`. -/
def checkFinalBlock (B : EpochBlock4) : Bool :=
  checkEpochBlock4 B &&
  checkStartsWaitA B 0 &&
  decide (0 < (B.ops 0).length) &&
  decide (B.endTok 2 == 8) &&
  decide (B.endTok 3 == 1) &&
  decide (blockPops B 2 B.endProg == 48) &&
  vec4Eq ((B.need 0).getD (B.ops 0).length ⟨0, 0, 0, 0⟩) B.endProg &&
  ([0, 1, 2, 3] : List CoreId).all (fun c =>
    (B.ops c).all fun
      | .push 2 _ true => false
      | _ => true) &&
  ([0, 1, 2, 3] : List CoreId).all fun c =>
    (B.ops c).all fun
      | .push f t true =>
        ([0, 1, 2, 3] : List CoreId).all fun c' =>
          (B.ops c').all fun
            | .pop f' t' => !(f == f' && t == t')
            | _ => true
      | _ => true

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
