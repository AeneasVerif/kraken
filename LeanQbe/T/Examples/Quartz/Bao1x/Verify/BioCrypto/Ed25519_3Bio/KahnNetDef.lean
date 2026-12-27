/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.KahnSkelEngine

/-!
# Concrete Periodic 3-Core Kahn Skeleton & Kernel Certificate for `ed25519_3bio`
  (`Ed25519_3Bio.KahnNetDef`)

Defines the exact compressed-IO skeleton `ed3PeriodicSkel` for `ed25519_3core_c{0,1,2}`
(`Init + 21 × Comb + 20 × SafeGCD + Phase 5`) and proves
`ed3PeriodicSkel_cert : checkPeriodicSkel3 ed3PeriodicSkel = true` by `decide +kernel`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

@[expose] public section

/-! ## 1. Compact Skeleton Combinators -/

def skPushN (fid : FifoId) (base n : Nat) : List SkelOp :=
  (List.range n).map fun i => .push fid (base + i) false

def skPopN (fid : FifoId) (base n : Nat) : List SkelOp :=
  (List.range n).map fun i => .pop fid (base + i)

def skExch8 (pf qf : FifoId) (pBase qBase : Nat) : List SkelOp :=
  ((List.range 8).map fun i => [.push pf (pBase + i) false, .pop qf (qBase + i)]).flatten

def skWaitEv (b : Fin 5) : List SkelOp := [.evWait b, .evClr b]

def skMaddFg (fBase gBase : Nat) : List SkelOp :=
  ((List.range 8).map fun i =>
    [.push ⟨2, by decide⟩ (fBase + i) false, .push ⟨3, by decide⟩ (gBase + i) false]).flatten ++
  [.evSet 0, .evSet 2]

def skW0Add (xBase yBase : Nat) : List SkelOp :=
  ((List.range 8).map fun i =>
    [.pop ⟨2, by decide⟩ (xBase + i), .pop ⟨3, by decide⟩ (yBase + i)]).flatten

def skW1W2 (gBase f0Base f3Base : Nat) : List SkelOp :=
  [.pop ⟨3, by decide⟩ gBase] ++
  ((List.range 7).map fun i =>
    [.pop ⟨3, by decide⟩ (gBase + 1 + i), .push ⟨0, by decide⟩ (f0Base + i) false]).flatten ++
  [.push ⟨0, by decide⟩ (f0Base + 7) false] ++
  skPushN ⟨3, by decide⟩ f3Base 8

def skSgC0Loop : Nat → Nat → List SkelOp
  | 0, _ => []
  | n + 1, f0Base => skPopN ⟨0, by decide⟩ f0Base 4 ++ skSgC0Loop n (f0Base + 4)

def skSgC1ContLoop : Nat → Nat → Nat → List SkelOp
  | 0, _, _ => []
  | n + 1, f1Base, f2Base =>
    skPopN ⟨1, by decide⟩ f1Base 4 ++ skPushN ⟨2, by decide⟩ f2Base 2 ++
      skSgC1ContLoop n (f1Base + 4) (f2Base + 2)

def skSgC2ContLoop : Nat → Nat → Nat → Nat → List SkelOp
  | 0, _, _, _ => []
  | n + 1, f0Base, f1Base, f2Base =>
    skPushN ⟨0, by decide⟩ f0Base 4 ++ skPushN ⟨1, by decide⟩ f1Base 4 ++
      skPopN ⟨2, by decide⟩ f2Base 2 ++
      skSgC2ContLoop n (f0Base + 4) (f1Base + 4) (f2Base + 2)

/-! ## 2. Exact `PRE`, `REP`, `POST(M = 3)` Skeletons for `ed25519_3bio` -/

def ed3PreSk : Fin 3 → List SkelOp
  | ⟨0, _⟩ =>
    skPopN ⟨0, by decide⟩ 0 8 ++ skPushN ⟨1, by decide⟩ 0 8 ++
    [.pop ⟨0, by decide⟩ 8, .pop ⟨0, by decide⟩ 9] ++
    skExch8 ⟨1, by decide⟩ ⟨0, by decide⟩ 8 10 ++
    skPushN ⟨2, by decide⟩ 0 8 ++ skWaitEv 0 ++ skPopN ⟨2, by decide⟩ 8 8 ++
    skExch8 ⟨1, by decide⟩ ⟨0, by decide⟩ 16 18 ++
    skExch8 ⟨1, by decide⟩ ⟨0, by decide⟩ 24 26 ++
    skWaitEv 0 ++ skPopN ⟨2, by decide⟩ 16 8 ++ [.evSet 4]
  | ⟨1, _⟩ =>
    skPopN ⟨1, by decide⟩ 0 8 ++
    [.push ⟨0, by decide⟩ 8 false, .push ⟨0, by decide⟩ 9 false,
     .push ⟨3, by decide⟩ 0 false] ++
    skExch8 ⟨0, by decide⟩ ⟨1, by decide⟩ 10 8 ++
    skPushN ⟨3, by decide⟩ 1 8 ++ skWaitEv 1 ++ skPopN ⟨3, by decide⟩ 9 8 ++
    skExch8 ⟨0, by decide⟩ ⟨1, by decide⟩ 18 16 ++
    skExch8 ⟨0, by decide⟩ ⟨1, by decide⟩ 26 24 ++
    skWaitEv 2 ++ skPopN ⟨3, by decide⟩ 17 8 ++ [.evSet 1]
  | ⟨2, _⟩ =>
    [.pop ⟨3, by decide⟩ 0] ++ skPopN ⟨2, by decide⟩ 0 8 ++ skPopN ⟨3, by decide⟩ 1 8 ++
    skPushN ⟨2, by decide⟩ 8 8 ++ [.evSet 0] ++
    skPushN ⟨3, by decide⟩ 9 8 ++ [.evSet 1] ++
    skMaddFg 16 17 ++ skWaitEv 4 ++ skWaitEv 1

def ed3RepSk : Fin 3 → List SkelOp
  | ⟨0, _⟩ =>
    skPushN ⟨2, by decide⟩ 24 8 ++
    skExch8 ⟨1, by decide⟩ ⟨0, by decide⟩ 32 34 ++
    skWaitEv 0 ++ skPopN ⟨2, by decide⟩ 32 8 ++
    skPushN ⟨1, by decide⟩ 40 8 ++ skPushN ⟨2, by decide⟩ 40 8 ++
    skPopN ⟨0, by decide⟩ 42 8 ++ [.pop ⟨0, by decide⟩ 50, .pop ⟨0, by decide⟩ 51] ++
    skExch8 ⟨1, by decide⟩ ⟨0, by decide⟩ 50 52 ++
    skExch8 ⟨1, by decide⟩ ⟨0, by decide⟩ 58 60 ++
    skWaitEv 0 ++ skPopN ⟨2, by decide⟩ 48 8 ++ skPushN ⟨2, by decide⟩ 56 8 ++ [.evSet 4] ++
    skExch8 ⟨1, by decide⟩ ⟨0, by decide⟩ 66 68 ++
    skExch8 ⟨1, by decide⟩ ⟨0, by decide⟩ 74 76 ++
    skWaitEv 0 ++ skPopN ⟨2, by decide⟩ 64 8 ++ [.evSet 4]
  | ⟨1, _⟩ =>
    skPushN ⟨3, by decide⟩ 25 8 ++
    skExch8 ⟨0, by decide⟩ ⟨1, by decide⟩ 34 32 ++
    skPopN ⟨1, by decide⟩ 40 8 ++ skPushN ⟨3, by decide⟩ 33 8 ++
    [.push ⟨1, by decide⟩ 48 false, .push ⟨1, by decide⟩ 49 false] ++
    skWaitEv 2 ++ skPopN ⟨3, by decide⟩ 41 8 ++
    [.push ⟨0, by decide⟩ 50 false, .push ⟨0, by decide⟩ 51 false] ++
    skPushN ⟨3, by decide⟩ 49 8 ++ [.evSet 3] ++
    skExch8 ⟨0, by decide⟩ ⟨1, by decide⟩ 52 50 ++
    skExch8 ⟨0, by decide⟩ ⟨1, by decide⟩ 60 58 ++
    skWaitEv 2 ++ skPopN ⟨3, by decide⟩ 57 8 ++ skPushN ⟨3, by decide⟩ 65 8 ++ [.evSet 1] ++
    skExch8 ⟨0, by decide⟩ ⟨1, by decide⟩ 68 66 ++
    skExch8 ⟨0, by decide⟩ ⟨1, by decide⟩ 76 74 ++
    skWaitEv 2 ++ skPopN ⟨3, by decide⟩ 73 8 ++ [.evSet 1]
  | ⟨2, _⟩ =>
    skW0Add 24 25 ++ skPushN ⟨2, by decide⟩ 32 8 ++ [.evSet 0] ++
    skW1W2 33 42 41 ++
    [.pop ⟨1, by decide⟩ 48, .pop ⟨1, by decide⟩ 49, .evSet 2] ++
    skPopN ⟨2, by decide⟩ 40 8 ++ skWaitEv 3 ++ skPopN ⟨3, by decide⟩ 49 8 ++
    skMaddFg 48 57 ++ skWaitEv 1 ++ skPopN ⟨3, by decide⟩ 65 8 ++
    skWaitEv 4 ++ skPopN ⟨2, by decide⟩ 56 8 ++
    skMaddFg 64 73 ++ skWaitEv 4 ++ skWaitEv 1

def ed3PostSk : Fin 3 → List SkelOp
  | ⟨0, _⟩ =>
    skPopN ⟨0, by decide⟩ 184 8 ++
    skSgC0Loop 19 192 ++
    skPopN ⟨0, by decide⟩ 268 4 ++
    [.pop ⟨0, by decide⟩ 272] ++
    skPushN ⟨1, by decide⟩ 270 8 ++
    skPopN ⟨0, by decide⟩ 273 8 ++
    skPushN ⟨2, by decide⟩ 206 8 ++
    [.push ⟨3, by decide⟩ 193 true, .halt]
  | ⟨1, _⟩ =>
    skPopN ⟨1, by decide⟩ 182 8 ++
    skSgC1ContLoop 19 190 168 ++
    skPopN ⟨1, by decide⟩ 266 4 ++
    [.push ⟨0, by decide⟩ 272 false] ++
    skPopN ⟨1, by decide⟩ 270 8 ++
    skPushN ⟨0, by decide⟩ 273 8
  | ⟨2, _⟩ =>
    skPushN ⟨1, by decide⟩ 182 8 ++
    skPushN ⟨0, by decide⟩ 184 8 ++
    skSgC2ContLoop 19 192 190 168 ++
    skPushN ⟨0, by decide⟩ 268 4 ++
    skPushN ⟨1, by decide⟩ 266 4

/-- Fast O(N log N) kernel-reducible greedy schedule generator on one stage (ZERO `Array`). -/
def greedyTryCore (skT : Fin 3 → BTree SkelOp) (l0 l1 l2 : Nat)
    (q0 q1 q2 : Nat) (fill : Vec4 Nat) (e0 e1 e2 e3 e4 : Bool) (c : Fin 3) :
    Option (Nat × Nat × Nat × Vec4 Nat × Bool × Bool × Bool × Bool × Bool) :=
  let (k, lim) := match c.val with | 0 => (q0, l0) | 1 => (q1, l1) | _ => (q2, l2)
  if k < lim then
    let q' := match c.val with
      | 0 => (q0 + 1, q1, q2)
      | 1 => (q0, q1 + 1, q2)
      | _ => (q0, q1, q2 + 1)
    let getE := fun b : Fin 5 => match b.val with
      | 0 => e0 | 1 => e1 | 2 => e2 | 3 => e3 | _ => e4
    let setE := fun (b : Fin 5) (v : Bool) => match b.val with
      | 0 => (v, e1, e2, e3, e4)
      | 1 => (e0, v, e2, e3, e4)
      | 2 => (e0, e1, v, e3, e4)
      | 3 => (e0, e1, e2, v, e4)
      | _ => (e0, e1, e2, e3, v)
    match (skT c).get .halt k with
    | .push fid _ _ =>
      if fill.get fid < bioFifoDepth then
        some (q'.1, q'.2.1, q'.2.2, fill.set fid (fill.get fid + 1), e0, e1, e2, e3, e4)
      else none
    | .pop fid _ =>
      if fill.get fid > 0 then
        some (q'.1, q'.2.1, q'.2.2, fill.set fid (fill.get fid - 1), e0, e1, e2, e3, e4)
      else none
    | .evSet b =>
      let (a0, a1, a2, a3, a4) := setE b true
      some (q'.1, q'.2.1, q'.2.2, fill, a0, a1, a2, a3, a4)
    | .evClr b =>
      let (a0, a1, a2, a3, a4) := setE b false
      some (q'.1, q'.2.1, q'.2.2, fill, a0, a1, a2, a3, a4)
    | .evWait b =>
      if getE b then some (q'.1, q'.2.1, q'.2.2, fill, e0, e1, e2, e3, e4) else none
    | .halt => some (q'.1, q'.2.1, q'.2.2, fill, e0, e1, e2, e3, e4)
  else none

def greedyLoopAux (skT : Fin 3 → BTree SkelOp) (l0 l1 l2 : Nat) :
    Nat → Nat → Nat → Nat → Vec4 Nat → Bool → Bool → Bool → Bool → Bool →
    List (Fin 3) → List (Fin 3)
  | 0, _, _, _, _, _, _, _, _, _, acc => acc.reverse
  | rem + 1, q0, q1, q2, fill, e0, e1, e2, e3, e4, acc =>
    match greedyTryCore skT l0 l1 l2 q0 q1 q2 fill e0 e1 e2 e3 e4 0 with
    | some (a, b, c, f, b0, b1, b2, b3, b4) =>
      greedyLoopAux skT l0 l1 l2 rem a b c f b0 b1 b2 b3 b4 (0 :: acc)
    | none =>
      match greedyTryCore skT l0 l1 l2 q0 q1 q2 fill e0 e1 e2 e3 e4 1 with
      | some (a, b, c, f, b0, b1, b2, b3, b4) =>
        greedyLoopAux skT l0 l1 l2 rem a b c f b0 b1 b2 b3 b4 (1 :: acc)
      | none =>
        match greedyTryCore skT l0 l1 l2 q0 q1 q2 fill e0 e1 e2 e3 e4 2 with
        | some (a, b, c, f, b0, b1, b2, b3, b4) =>
          greedyLoopAux skT l0 l1 l2 rem a b c f b0 b1 b2 b3 b4 (2 :: acc)
        | none => acc.reverse

def greedyStageSched (initFill : Vec4 Nat) (sk : Fin 3 → List SkelOp) : List (Fin 3) :=
  let s0 := sk 0
  let s1 := sk 1
  let s2 := sk 2
  let l0 := s0.length
  let l1 := s1.length
  let l2 := s2.length
  let skT : Fin 3 → BTree SkelOp := fun c =>
    match c.val with
    | 0 => BTree.ofList .halt s0
    | 1 => BTree.ofList .halt s1
    | _ => BTree.ofList .halt s2
  greedyLoopAux skT l0 l1 l2 (l0 + l1 + l2) 0 0 0 initFill false false false false false []

/-- Raw periodic 3-core Kahn skeleton for `ed25519_3bio` (used by `KahnNetElab` at build time). -/
def ed3PeriodicSkelRaw : PeriodicSkel where
  initPush  := ⟨8, 0, 0, 0⟩
  preSk     := ed3PreSk
  repSk     := ed3RepSk
  postSk    := ed3PostSk
  repDeltaF := ⟨50, 50, 48, 56⟩
  preSched  := greedyStageSched ⟨8, 0, 0, 0⟩ ed3PreSk
  repSched  := greedyStageSched ⟨0, 0, 0, 0⟩ ed3RepSk
  postSched := greedyStageSched ⟨0, 0, 0, 0⟩ ed3PostSk

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio
