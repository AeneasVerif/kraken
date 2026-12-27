/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.KahnEngine

/-!
# Happens-Before Vector-Clock Kahn Epoch Verifier (`Ed25519_4Bio.HBEpoch`)

Sound, `O(N log N)` decidable happens-before verifier for 4-core BIO Kahn epochs under full
arbitrary interleaving. Given a data-independent symbolic communication schedule (`SymOp` per
core), a single `by decide` certificate (`hbCheck spec = true`) automatically constructs a full
`KahnEpoch` (exact `FifoWindow` + event-bit invariant, step preservation, barrier blocking,
complete unblocked schedule, and per-core `progress` witness for `CoreFair` liveness) for ANY
concrete secret `BitVec 32` word streams.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

@[expose] public section

/-! ## 1. `O(log N)` Indexed Binary Tree & Symbolic Communication Operations -/

/-- Complete binary tree indexed by `Nat` bits (`O(log N)` kernel reduction). -/
inductive NatTree (α : Type) where
  | leaf
  | node (val : Option α) (l r : NatTree α)
  deriving DecidableEq, Repr

/-- `O(log N)` lookup in `NatTree`. -/
def NatTree.get? {α : Type} : NatTree α → Nat → Option α
  | .leaf, _ => none
  | .node v _ _, 0 => v
  | .node _ l r, n + 1 =>
    if n % 2 = 0 then l.get? (n / 2) else r.get? (n / 2)

/-- `O(log N)` lookup with default value. -/
def NatTree.getD {α : Type} (t : NatTree α) (n : Nat) (d : α) : α :=
  (t.get? n).getD d

/-- Structurally recursive `O(log N)` insertion in `NatTree` (bounded by `fuel` bit depth). -/
def NatTree.setAux {α : Type} : Nat → NatTree α → Nat → α → NatTree α
  | 0, _, _, _ => .leaf
  | _ + 1, .leaf, 0, x => .node (some x) .leaf .leaf
  | f + 1, .leaf, n + 1, x =>
    if n % 2 = 0 then .node none (NatTree.setAux f .leaf (n / 2) x) .leaf
    else .node none .leaf (NatTree.setAux f .leaf (n / 2) x)
  | _ + 1, .node _ l r, 0, x => .node (some x) l r
  | f + 1, .node v l r, n + 1, x =>
    if n % 2 = 0 then .node v (NatTree.setAux f l (n / 2) x) r
    else .node v l (NatTree.setAux f r (n / 2) x)

/-- `O(log N)` insertion in `NatTree` (supports indices `< 2^14 = 16384`). -/
def NatTree.set {α : Type} (t : NatTree α) (n : Nat) (x : α) : NatTree α :=
  NatTree.setAux 14 t n x

/-- Build a `NatTree` from a list indexed `0..xs.length - 1`. -/
def NatTree.ofList {α : Type} (xs : List α) : NatTree α :=
  (xs.foldl (fun (acc : NatTree α × Nat) x => (acc.1.set acc.2 x, acc.2 + 1))
    (.leaf, 0)).1

/-- Data-independent symbolic communication op template for 4-core BIO epochs. -/
inductive SymOp where
  | push (fid : FifoId) (slot : Nat)
  | pushAny (fid : FifoId)
  | pop (fid : FifoId) (slot : Nat)
  | evSet (bits : List (Fin 10))
  | evClr (b : Fin 10)
  | evWait (b : Fin 10) (round : Nat)
  | halt
  deriving DecidableEq, Repr

/-- 24-bit hardware event mask built from a list of event bit indices `< 10`. -/
def bitsMask24 (bits : List (Fin 10)) : BitVec 24 :=
  bits.foldl (fun acc b => acc ||| (1#24 <<< b.val)) 0#24

/-- Concretize a symbolic communication op against concrete word streams. -/
def SymOp.toBioIoOp (streams : FifoId → List (BitVec 32)) : SymOp → BioIoOp
  | .push fid slot => .fifoPush fid ((streams fid).getD slot 0#32)
  | .pushAny fid => .fifoPushAny fid
  | .pop fid slot => .fifoPop fid ((streams fid).getD slot 0#32)
  | .evSet bits => .evSet (bitsMask24 bits)
  | .evClr b => .evClr (1#24 <<< b.val)
  | .evWait b _ => .evWait (1#32 <<< b.val)
  | .halt => .halt

/-- Componentwise `=` check on `Vec4 Nat` (fully reducible across module boundaries). -/
def vec4EqB (a b : Vec4 Nat) : Bool :=
  decide (a.e0 = b.e0) && decide (a.e1 = b.e1) &&
  decide (a.e2 = b.e2) && decide (a.e3 = b.e3)

/-- Componentwise `≤` check on `Vec4 Nat`. -/
def vec4LeB (a b : Vec4 Nat) : Bool :=
  decide (a.e0 ≤ b.e0) && decide (a.e1 ≤ b.e1) &&
  decide (a.e2 ≤ b.e2) && decide (a.e3 ≤ b.e3)

/-- Componentwise `max` on `Vec4 Nat`. -/
def vec4Max (a b : Vec4 Nat) : Vec4 Nat :=
  ⟨max a.e0 b.e0, max a.e1 b.e1, max a.e2 b.e2, max a.e3 b.e3⟩

/-- Barrier classification for a core finishing an `HBSpec` epoch. -/
inductive HBBarrier where
  | none
  | last
  | pop (fid : FifoId)
  | evWait (b : Fin 10)
  deriving DecidableEq, Repr

/-- Full happens-before specification of a 4-core BIO Kahn epoch. -/
structure HBSpec where
  ops : CoreId → List SymOp
  opsTree : CoreId → NatTree SymOp
  initWr : FifoId → Nat
  totalWr : FifoId → Nat
  totalRd : FifoId → Nat
  pushAny3 : Option (CoreId × Nat)
  pushLoc : FifoId → List (CoreId × Nat)
  pushLocTree : FifoId → NatTree (CoreId × Nat)
  popLoc : FifoId → List (CoreId × Nat)
  popLocTree : FifoId → NatTree (CoreId × Nat)
  evSetLoc : Fin 10 → List (CoreId × Nat)
  evClrLoc : Fin 10 → List (CoreId × Nat)
  vc : CoreId → NatTree (Vec4 Nat)
  sched : List CoreId
  barrier : CoreId → HBBarrier

/-- Lookup vector clock at `(c, k)`. -/
def hbVcAt (spec : HBSpec) (c : CoreId) (k : Nat) : Vec4 Nat :=
  (spec.vc c).getD k ⟨0, 0, 0, 0⟩

/-- Happens-before precedence check `a ≺ b`: reaching `b` implies `a` is already retired. -/
def hbPrec (spec : HBSpec) (a b : CoreId × Nat) : Bool :=
  decide (a.2 + 1 ≤ (hbVcAt spec b.1 b.2).get a.1)

/-- Interleave two equal-length lists `[a0, b0, a1, b1, ...]`. -/
def listInterleave {α : Type} : List α → List α → List α
  | [], [] => []
  | a :: as, b :: bs => a :: b :: listInterleave as bs
  | _, _ => []

/-- Check that every entry of `locs` is in bounds and adjacent entries satisfy `hbPrec`. -/
def hbChainOk (spec : HBSpec) : List (CoreId × Nat) → Bool
  | [] => true
  | [(c, i)] => decide (i < (spec.ops c).length)
  | a :: b :: rest =>
    decide (a.2 < (spec.ops a.1).length) &&
    hbPrec spec a b &&
    hbChainOk spec (b :: rest)

/-- Check `opsTree` matches `ops` at every index. -/
def hbCheckOpsTreeAux (t : NatTree SymOp) : Nat → List SymOp → Bool
  | _, [] => true
  | k, op :: rest => decide (t.get? k = some op) && hbCheckOpsTreeAux t (k + 1) rest

/-- Check `locTree` matches `locs` at every index. -/
def hbCheckLocTreeAux (t : NatTree (CoreId × Nat)) : Nat → List (CoreId × Nat) → Bool
  | _, [] => true
  | k, loc :: rest => decide (t.get? k = some loc) && hbCheckLocTreeAux t (k + 1) rest

/-- Per-operation step soundness and coverage check at `(c, k)`. -/
def hbStepCheck (spec : HBSpec) (c : CoreId) (k : Nat) (op : SymOp) : Bool :=
  let vCur := hbVcAt spec c k
  let vNxt := hbVcAt spec c (k + 1)
  let base := vCur.set c (k + 1)
  match op with
  | .push fid slot =>
    decide (spec.initWr fid ≤ slot) &&
    decide (slot < spec.totalWr fid) &&
    decide ((spec.pushLocTree fid).get? (slot - spec.initWr fid) = some (c, k)) &&
    vec4LeB vNxt base
  | .pushAny fid =>
    decide (fid = 3) &&
    decide (spec.pushAny3 = some (c, k)) &&
    vec4LeB vNxt base
  | .pop fid slot =>
    decide (slot < spec.totalRd fid) &&
    decide ((spec.popLocTree fid).get? slot = some (c, k)) &&
    if slot < spec.initWr fid then
      vec4LeB vNxt base
    else
      match (spec.pushLocTree fid).get? (slot - spec.initWr fid) with
      | none => false
      | some (cP, iP) =>
        vec4LeB vNxt ((vec4Max vCur (hbVcAt spec cP (iP + 1))).set c (k + 1))
  | .evSet bits =>
    bits.all (fun b => (spec.evSetLoc b).contains (c, k)) &&
    vec4LeB vNxt base
  | .evClr b =>
    (spec.evClrLoc b).contains (c, k) &&
    vec4LeB vNxt base
  | .evWait b m =>
    match (spec.evSetLoc b)[m]?, (spec.evClrLoc b)[m]? with
    | some (cS, iS), some clrLoc =>
      let prevOk := match m with
        | 0 => true
        | m' + 1 =>
          match (spec.evClrLoc b)[m']? with
          | some prevClr => hbPrec spec prevClr (c, k)
          | none => false
      prevOk &&
      hbPrec spec (c, k) clrLoc &&
      vec4LeB vNxt ((vec4Max vCur (hbVcAt spec cS (iS + 1))).set c (k + 1))
    | _, _ => false
  | .halt =>
    decide (c = 0) &&
    decide (k + 1 = (spec.ops 0).length) &&
    vec4LeB vNxt base

/-- Check `vc` monotonicity, self-bound, and step-soundness across `ops c`. -/
def hbCheckCoreAux (spec : HBSpec) (c : CoreId) : Nat → List SymOp → Bool
  | k, [] => decide ((hbVcAt spec c k).get c ≤ k)
  | k, op :: rest =>
    decide ((hbVcAt spec c k).get c ≤ k) &&
    vec4LeB (hbVcAt spec c k) (hbVcAt spec c (k + 1)) &&
    hbStepCheck spec c k op &&
    hbCheckCoreAux spec c (k + 1) rest

/-- Check FIFO `fid` push/pop chains and exact op correspondence. -/
def hbCheckFifo (spec : HBSpec) (fid : FifoId) : Bool :=
  let pushes := spec.pushLoc fid
  let pops := spec.popLoc fid
  decide (spec.initWr fid + pushes.length = spec.totalWr fid) &&
  decide (pops.length = spec.totalRd fid) &&
  decide (spec.totalRd fid ≤ spec.totalWr fid) &&
  hbChainOk spec pushes &&
  hbChainOk spec pops &&
  hbCheckLocTreeAux (spec.pushLocTree fid) 0 pushes &&
  hbCheckLocTreeAux (spec.popLocTree fid) 0 pops &&
  (pushes.foldl (fun (acc : Bool × Nat) loc =>
    (acc.1 && decide ((spec.opsTree loc.1).get? loc.2 = some (.push fid acc.2)), acc.2 + 1))
    (true, spec.initWr fid)).1 &&
  (pops.foldl (fun (acc : Bool × Nat) loc =>
    (acc.1 && decide ((spec.opsTree loc.1).get? loc.2 = some (.pop fid acc.2)), acc.2 + 1))
    (true, 0)).1

/-- Check optional `pushAny3` occurs strictly after all regular FIFO3 pushes and pops. -/
def hbCheckPushAny3 (spec : HBSpec) : Bool :=
  match spec.pushAny3 with
  | none => true
  | some (cA, iA) =>
    decide (iA < (spec.ops cA).length) &&
    decide ((spec.opsTree cA).get? iA = some (.pushAny 3)) &&
    decide (spec.totalRd 3 = spec.totalWr 3) &&
    (match (spec.pushLoc 3).getLast? with
     | none => true
     | some loc => hbPrec spec loc (cA, iA)) &&
    (match (spec.popLoc 3).getLast? with
     | none => true
     | some loc => hbPrec spec loc (cA, iA))

/-- Check event bit `b : Fin 10` alternating set/clr chain and exact op correspondence. -/
def hbCheckEvent (spec : HBSpec) (b : Fin 10) : Bool :=
  let sets := spec.evSetLoc b
  let clrs := spec.evClrLoc b
  decide (sets.length = clrs.length) &&
  hbChainOk spec (listInterleave sets clrs) &&
  sets.all (fun loc =>
    match (spec.opsTree loc.1).get? loc.2 with
    | some (.evSet bits) => bits.contains b
    | _ => false) &&
  clrs.all (fun loc =>
    decide ((spec.opsTree loc.1).get? loc.2 = some (.evClr b)))

/-- Check barrier condition for core `c`. -/
def hbCheckBarrier (spec : HBSpec) (c : CoreId) : Bool :=
  let endLoc : CoreId × Nat := (c, (spec.ops c).length)
  match spec.barrier c with
  | .none => true
  | .last =>
    vec4EqB (hbVcAt spec c (spec.ops c).length)
      ⟨(spec.ops 0).length, (spec.ops 1).length, (spec.ops 2).length, (spec.ops 3).length⟩
  | .pop fid =>
    decide (spec.totalRd fid = spec.totalWr fid) &&
    (if fid = 3 then decide (spec.pushAny3 = none) else true) &&
    (match (spec.pushLoc fid).getLast? with
     | none => true
     | some loc => hbPrec spec loc endLoc) &&
    (match (spec.popLoc fid).getLast? with
     | none => true
     | some loc => hbPrec spec loc endLoc)
  | .evWait b =>
    match (spec.evClrLoc b).getLast? with
    | none => true
    | some loc => hbPrec spec loc endLoc

/-- Symbolic schedule simulation state for `hbCheckSched`. -/
structure HBSimState where
  q : Vec4 Nat
  rd : Vec4 Nat
  wr : Vec4 Nat
  ev : BitVec 24
  any3 : Bool

/-- Simulate `sched` symbolically, checking every step is unblocked and all 4 cores finish. -/
def hbCheckSchedAux (spec : HBSpec) : List CoreId → HBSimState → Bool
  | [], st =>
    vec4EqB st.q ⟨(spec.ops 0).length, (spec.ops 1).length,
      (spec.ops 2).length, (spec.ops 3).length⟩
  | cid :: rest, st =>
    decide (st.q.get cid < (spec.ops cid).length) &&
    match (spec.opsTree cid).get? (st.q.get cid) with
    | none => false
    | some op =>
      let q' := st.q.set cid (st.q.get cid + 1)
      match op with
      | .push fid _ =>
        decide (st.wr.get fid - st.rd.get fid < bioFifoDepth) &&
        hbCheckSchedAux spec rest { st with q := q', wr := st.wr.set fid (st.wr.get fid + 1) }
      | .pushAny 3 =>
        decide (st.wr.get 3 = st.rd.get 3) && !st.any3 &&
        hbCheckSchedAux spec rest { st with q := q', any3 := true }
      | .pushAny _ => false
      | .pop fid _ =>
        decide (st.rd.get fid < st.wr.get fid) &&
        hbCheckSchedAux spec rest { st with q := q', rd := st.rd.set fid (st.rd.get fid + 1) }
      | .evSet bits =>
        hbCheckSchedAux spec rest { st with q := q', ev := st.ev ||| bitsMask24 bits }
      | .evClr b =>
        hbCheckSchedAux spec rest { st with q := q', ev := st.ev &&& ~~~(1#24 <<< b.val) }
      | .evWait b _ =>
        st.ev.getLsbD b.val &&
        hbCheckSchedAux spec rest { st with q := q' }
      | .halt =>
        hbCheckSchedAux spec rest { st with q := q' }

/-- Complete decidable happens-before epoch verification predicate. -/
def hbCheck (spec : HBSpec) : Bool :=
  ([0, 1, 2, 3] : List CoreId).all (fun c =>
    vec4EqB (hbVcAt spec c 0) ⟨0, 0, 0, 0⟩ &&
    hbCheckOpsTreeAux (spec.opsTree c) 0 (spec.ops c) &&
    hbCheckCoreAux spec c 0 (spec.ops c) &&
    hbCheckBarrier spec c) &&
  ([0, 1, 2, 3] : List FifoId).all (hbCheckFifo spec) &&
  hbCheckPushAny3 spec &&
  (List.finRange 10).all (hbCheckEvent spec) &&
  hbCheckSchedAux spec spec.sched
    ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩,
     ⟨spec.initWr 0, spec.initWr 1, spec.initWr 2, spec.initWr 3⟩,
     0#24, false⟩

/-! ## 2. Automatic `HBSpec` Builder (Greedy Unblocked Simulation + Vector Clocks) -/

/-- One greedy simulation step for `mkHBSpec` (`Vec4`-backed, zero closure nesting). -/
def hbAutoStep (opsT : Vec4 (NatTree SymOp)) (initWr : Vec4 Nat)
    (pushT : Vec4 (NatTree (CoreId × Nat))) (evSetA : List (List (CoreId × Nat)))
    (vc : Vec4 (NatTree (Vec4 Nat))) (st : HBSimState) (cid : CoreId) :
    Option (HBSimState × Vec4 (NatTree (CoreId × Nat)) × List (List (CoreId × Nat)) ×
      Vec4 (NatTree (Vec4 Nat)) ×
      Option (FifoId × CoreId × Nat) × Option (FifoId × CoreId × Nat) ×
      Option (Fin 10 × CoreId × Nat) × Option (CoreId × Nat)) :=
  let k := st.q.get cid
  match (opsT.get cid).get? k with
  | none => none
  | some op =>
    let vCur := (vc.get cid).getD k ⟨0, 0, 0, 0⟩
    let q' := st.q.set cid (k + 1)
    match op with
    | .push fid slot =>
      if st.wr.get fid - st.rd.get fid < bioFifoDepth && slot = st.wr.get fid then
        let vNxt := vCur.set cid (k + 1)
        let idx := slot - initWr.get fid
        let pushT' := pushT.set fid ((pushT.get fid).set idx (cid, k))
        let vc' := vc.set cid ((vc.get cid).set (k + 1) vNxt)
        some ({ st with q := q', wr := st.wr.set fid (st.wr.get fid + 1) },
          pushT', evSetA, vc', some (fid, cid, k), none, none, none)
      else none
    | .pushAny 3 =>
      if st.wr.get 3 = st.rd.get 3 && !st.any3 then
        let vNxt := vCur.set cid (k + 1)
        let vc' := vc.set cid ((vc.get cid).set (k + 1) vNxt)
        some ({ st with q := q', any3 := true },
          pushT, evSetA, vc', none, none, none, some (cid, k))
      else none
    | .pushAny _ => none
    | .pop fid slot =>
      if st.rd.get fid < st.wr.get fid && slot = st.rd.get fid then
        let vNxt :=
          if slot < initWr.get fid then vCur.set cid (k + 1)
          else
            match (pushT.get fid).get? (slot - initWr.get fid) with
            | some (cP, iP) =>
              (vec4Max vCur ((vc.get cP).getD (iP + 1) ⟨0, 0, 0, 0⟩)).set cid (k + 1)
            | none => vCur.set cid (k + 1)
        let vc' := vc.set cid ((vc.get cid).set (k + 1) vNxt)
        some ({ st with q := q', rd := st.rd.set fid (st.rd.get fid + 1) },
          pushT, evSetA, vc', none, some (fid, cid, k), none, none)
      else none
    | .evSet bits =>
      let vNxt := vCur.set cid (k + 1)
      let evSetA' := bits.foldl (fun acc b =>
        acc.set b.val (acc.getD b.val [] ++ [(cid, k)])) evSetA
      let vc' := vc.set cid ((vc.get cid).set (k + 1) vNxt)
      some ({ st with q := q', ev := st.ev ||| bitsMask24 bits },
        pushT, evSetA', vc', none, none, none, none)
    | .evClr b =>
      let vNxt := vCur.set cid (k + 1)
      let vc' := vc.set cid ((vc.get cid).set (k + 1) vNxt)
      some ({ st with q := q', ev := st.ev &&& ~~~(1#24 <<< b.val) },
        pushT, evSetA, vc', none, none, some (b, cid, k), none)
    | .evWait b m =>
      if st.ev.getLsbD b.val then
        let vNxt := match (evSetA.getD b.val [])[m]? with
          | some (cS, iS) =>
            (vec4Max vCur ((vc.get cS).getD (iS + 1) ⟨0, 0, 0, 0⟩)).set cid (k + 1)
          | none => vCur.set cid (k + 1)
        let vc' := vc.set cid ((vc.get cid).set (k + 1) vNxt)
        some ({ st with q := q' }, pushT, evSetA, vc', none, none, none, none)
      else none
    | .halt =>
      let vNxt := vCur.set cid (k + 1)
      let vc' := vc.set cid ((vc.get cid).set (k + 1) vNxt)
      some ({ st with q := q' }, pushT, evSetA, vc', none, none, none, none)

/-- Greedy simulation loop for `mkHBSpec` (`O(N log N)`, `Vec4`-backed). -/
def hbAutoRun (opsT : Vec4 (NatTree SymOp)) (initWr : Vec4 Nat) :
    Nat → HBSimState →
    Vec4 (List (CoreId × Nat)) → Vec4 (NatTree (CoreId × Nat)) →
    Vec4 (List (CoreId × Nat)) →
    List (List (CoreId × Nat)) → List (List (CoreId × Nat)) →
    Vec4 (NatTree (Vec4 Nat)) → Option (CoreId × Nat) → List CoreId →
    Vec4 (List (CoreId × Nat)) × Vec4 (NatTree (CoreId × Nat)) ×
    Vec4 (List (CoreId × Nat)) ×
    List (List (CoreId × Nat)) × List (List (CoreId × Nat)) ×
    Vec4 (NatTree (Vec4 Nat)) × Option (CoreId × Nat) × List CoreId ×
    Vec4 Nat × Vec4 Nat
  | 0, st, pushL, pushT, popL, evS, evC, vc, any3, schedRev =>
    (pushL, pushT, popL, evS, evC, vc, any3, schedRev.reverse, st.wr, st.rd)
  | fuel + 1, st, pushL, pushT, popL, evS, evC, vc, any3, schedRev =>
    let tryCore (c : CoreId) := hbAutoStep opsT initWr pushT evS vc st c
    let picked : Option (CoreId × _) :=
      match tryCore 0 with
      | some r => some (0, r)
      | none => match tryCore 1 with
        | some r => some (1, r)
        | none => match tryCore 2 with
          | some r => some (2, r)
          | none => match tryCore 3 with
            | some r => some (3, r)
            | none => none
    match picked with
    | none => (pushL, pushT, popL, evS, evC, vc, any3, schedRev.reverse, st.wr, st.rd)
    | some (cid, st', pushT', evS', vc', mPush, mPop, mClr, mAny) =>
      let pushL' := match mPush with
        | some (f, c, k) => pushL.set f ((c, k) :: pushL.get f)
        | none => pushL
      let popL' := match mPop with
        | some (f, c, k) => popL.set f ((c, k) :: popL.get f)
        | none => popL
      let evC' := match mClr with
        | some (b, c, k) => evC.set b.val ((c, k) :: evC.getD b.val [])
        | none => evC
      let any3' := match mAny with | some p => some p | none => any3
      hbAutoRun opsT initWr fuel st' pushL' pushT' popL' evS' evC' vc' any3' (cid :: schedRev)

/-- Automatically build a complete `HBSpec` from 4 `SymOp` lists, initial FIFO counts,
and barriers. -/
def mkHBSpec (ops : CoreId → List SymOp) (initWr : FifoId → Nat)
    (barrier : CoreId → HBBarrier) : HBSpec :=
  let opsT : Vec4 (NatTree SymOp) :=
    ⟨NatTree.ofList (ops 0), NatTree.ofList (ops 1),
     NatTree.ofList (ops 2), NatTree.ofList (ops 3)⟩
  let initWrV : Vec4 Nat := ⟨initWr 0, initWr 1, initWr 2, initWr 3⟩
  let fuel := (ops 0).length + (ops 1).length + (ops 2).length + (ops 3).length
  let st0 : HBSimState :=
    ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, initWrV, 0#24, false⟩
  let v0 : NatTree (Vec4 Nat) := (NatTree.leaf).set 0 ⟨0, 0, 0, 0⟩
  let vc0 : Vec4 (NatTree (Vec4 Nat)) := ⟨v0, v0, v0, v0⟩
  let nil10 : List (List (CoreId × Nat)) := List.replicate 10 []
  let (pushLRev, pushT, popLRev, evS, evCRev, vc, any3, sched, wrEnd, rdEnd) :=
    hbAutoRun opsT initWrV fuel st0
      ⟨[], [], [], []⟩ ⟨.leaf, .leaf, .leaf, .leaf⟩ ⟨[], [], [], []⟩
      nil10 nil10 vc0 none []
  let pushL : Vec4 (List (CoreId × Nat)) :=
    ⟨pushLRev.e0.reverse, pushLRev.e1.reverse, pushLRev.e2.reverse, pushLRev.e3.reverse⟩
  let popL : Vec4 (List (CoreId × Nat)) :=
    ⟨popLRev.e0.reverse, popLRev.e1.reverse, popLRev.e2.reverse, popLRev.e3.reverse⟩
  let popT : Vec4 (NatTree (CoreId × Nat)) :=
    ⟨NatTree.ofList popL.e0, NatTree.ofList popL.e1,
     NatTree.ofList popL.e2, NatTree.ofList popL.e3⟩
  let evC : List (List (CoreId × Nat)) := evCRev.map List.reverse
  { ops := ops
    opsTree := opsT.get
    initWr := initWr
    totalWr := wrEnd.get
    totalRd := rdEnd.get
    pushAny3 := any3
    pushLoc := pushL.get
    pushLocTree := pushT.get
    popLoc := popL.get
    popLocTree := popT.get
    evSetLoc := fun b => evS.getD b.val []
    evClrLoc := fun b => evC.getD b.val []
    vc := vc.get
    sched := sched
    barrier := barrier }

/-- Exact epoch precondition for `HBSpec`: FIFO `fid` holds `(streams fid).take (initWr fid)`,
and `ev = 0`. -/
def HBPre (spec : HBSpec) (streams : FifoId → List (BitVec 32)) (sh : BioSharedState) : Prop :=
  (∀ fid : FifoId, (sh.fifos.get fid).entries = (streams fid).take (spec.initWr fid)) ∧
  sh.eventBits = 0#24

/-- Exact epoch postcondition for `HBSpec`: FIFO `0..2` hold remaining unread suffixes, FIFO `3`
holds either remaining suffix or 1 word (if `pushAny3.isSome`), and `eventBits = 0#24`. -/
def HBPost (spec : HBSpec) (streams : FifoId → List (BitVec 32)) (sh : BioSharedState) : Prop :=
  (∀ fid : FifoId, fid ≠ 3 →
    (sh.fifos.get fid).entries = ((streams fid).take (spec.totalWr fid)).drop (spec.totalRd fid)) ∧
  (match spec.pushAny3 with
   | some _ => (sh.fifos.get 3).entries.length = 1
   | none => (sh.fifos.get 3).entries = ((streams 3).take (spec.totalWr 3)).drop (spec.totalRd 3)) ∧
  sh.eventBits = 0#24

/-- Barrier predicate induced by `spec.barrier`. -/
def HBNextBlocked (spec : HBSpec) (cid : CoreId) (op : BioIoOp) : Prop :=
  match spec.barrier cid with
  | .none => False
  | .last => True
  | .pop fid => ∃ v, op = .fifoPop fid v
  | .evWait b => op = .evWait (1#32 <<< b.val)

end

/-! ## 3. Core Chain, Vector-Clock, and Interleave Lemmas -/

private theorem list_getD_eq_getElem {α : Type} (xs : List α) (d : α) {i : Nat}
    (hi : i < xs.length) : xs.getD i d = xs[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

private theorem vec4EqB_iff (a b : Vec4 Nat) : vec4EqB a b = true ↔ a = b := by
  rcases a with ⟨a0, a1, a2, a3⟩
  rcases b with ⟨b0, b1, b2, b3⟩
  simp only [vec4EqB, Bool.and_eq_true, decide_eq_true_eq, Vec4.mk.injEq]
  exact ⟨fun ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ => ⟨h0, h1, h2, h3⟩,
    fun ⟨h0, h1, h2, h3⟩ => ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩⟩

private theorem vec4LeB_iff (a b : Vec4 Nat) : vec4LeB a b = true ↔ Vec4Le a b := by
  rcases a with ⟨a0, a1, a2, a3⟩
  rcases b with ⟨b0, b1, b2, b3⟩
  simp only [vec4LeB, Bool.and_eq_true, decide_eq_true_eq, Vec4Le]
  exact ⟨fun ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ ⟨n, hn⟩ => by
    match n, hn with | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3,
    fun h => ⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩⟩

private theorem vec4Max_get (a b : Vec4 Nat) (c : CoreId) :
    (vec4Max a b).get c = max (a.get c) (b.get c) := by
  rcases c with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem vec4Le_trans {a b c : Vec4 Nat} (h1 : Vec4Le a b) (h2 : Vec4Le b c) :
    Vec4Le a c := fun x => Nat.le_trans (h1 x) (h2 x)

private theorem vec4Le_set_succ (q : Vec4 Nat) (cid : CoreId) :
    Vec4Le q (q.set cid (q.get cid + 1)) := fun c => by
  by_cases hc : c = cid
  · subst hc; rw [Vec4.get_set_same]; omega
  · rw [Vec4.get_set_of_ne _ (Ne.symm hc)]; exact Nat.le_refl _

private theorem all_fin4_iff {P : Fin 4 → Bool} :
    ([0, 1, 2, 3] : List (Fin 4)).all P = true ↔ ∀ c : Fin 4, P c = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨fun ⟨h0, h1, h2, h3⟩ ⟨n, hn⟩ => by
    match n, hn with | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3,
    fun h => ⟨h 0, h 1, h 2, h 3⟩⟩

private theorem all_fin10_iff {P : Fin 10 → Bool} :
    (List.finRange 10).all P = true ↔ ∀ b : Fin 10, P b = true := by
  simp only [List.all_eq_true, List.mem_finRange, true_implies]

private theorem bitsMask24_getLsbD (bits : List (Fin 10)) (i : Nat) :
    (bitsMask24 bits).getLsbD i = decide (∃ b ∈ bits, b.val = i) := by
  have hgo : ∀ (acc : BitVec 24) (bs : List (Fin 10)),
      (bs.foldl (fun a b => a ||| (1#24 <<< b.val)) acc).getLsbD i =
        (acc.getLsbD i || decide (∃ b ∈ bs, b.val = i)) := by
    intro acc bs
    induction bs generalizing acc with
    | nil => simp
    | cons b rest ih =>
      simp only [List.foldl_cons, ih, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
      have hb24 : b.val < 24 := by omega
      have hsh : ((1#24 : BitVec 24) <<< b.val).getLsbD i = decide (b.val = i) := by
        rw [BitVec.getLsbD_shiftLeft]
        by_cases heq : b.val = i
        · subst heq
          have hlt24 : b.val < 24 := hb24
          simp only [hlt24, decide_true, Nat.lt_irrefl, decide_false, Bool.not_false,
            Nat.sub_self, show (1#24 : BitVec 24).getLsbD 0 = true from rfl, Bool.true_and]
        · by_cases hlt : i < b.val
          · simp [hlt, heq]
          · have h1 : (1#24 : BitVec 24).getLsbD (i - b.val) = false := by
              cases hsub : i - b.val with
              | zero => omega
              | succ k =>
                have : (1#24 : BitVec 24).toNat = 1 := rfl
                simp [BitVec.getLsbD, this, Nat.testBit, Nat.shiftRight_eq_div_pow,
                  Nat.div_eq_of_lt (Nat.one_lt_pow (Nat.succ_ne_zero k) (by omega : 1 < 2))]
            simp [hlt, heq, h1]
      rw [← BitVec.getLsbD_shiftLeft, hsh]
      by_cases h1 : b.val = i <;> by_cases h2 : ∃ x ∈ rest, x.val = i <;>
        cases acc.getLsbD i <;> simp [h1, h2]
  simpa [bitsMask24] using hgo 0#24 bits

private def retiredCount (locs : List (CoreId × Nat)) (q : Vec4 Nat) : Nat :=
  (locs.filter fun loc => decide (loc.2 < q.get loc.1)).length

private def CausalSat (spec : HBSpec) (q : Vec4 Nat) : Prop :=
  ∀ c : CoreId, Vec4Le (hbVcAt spec c (q.get c)) q

private def hbRdOf (spec : HBSpec) (fid : FifoId) (q : Vec4 Nat) : Nat :=
  retiredCount (spec.popLoc fid) q

private def hbWrOf (spec : HBSpec) (fid : FifoId) (q : Vec4 Nat) : Nat :=
  spec.initWr fid + retiredCount (spec.pushLoc fid) q

private def hbEvBitOf (spec : HBSpec) (b : Fin 10) (q : Vec4 Nat) : Bool :=
  decide (retiredCount (spec.evClrLoc b) q < retiredCount (spec.evSetLoc b) q)

private def hbAny3Done (spec : HBSpec) (q : Vec4 Nat) : Prop :=
  match spec.pushAny3 with
  | some (cA, iA) => iA < q.get cA
  | none => False

private def HBInv (spec : HBSpec) (streams : FifoId → List (BitVec 32))
    (q : Vec4 Nat) (sh : BioSharedState) : Prop :=
  CausalSat spec q ∧
  (∀ fid : FifoId, fid ≠ 3 →
    FifoWindow (streams fid) (hbRdOf spec fid q) (hbWrOf spec fid q) (sh.fifos.get fid)) ∧
  ((hbAny3Done spec q ∧ hbRdOf spec 3 q = spec.totalRd 3 ∧ hbWrOf spec 3 q = spec.totalWr 3 ∧
      (sh.fifos.get 3).entries.length = 1) ∨
   (¬ hbAny3Done spec q ∧
      FifoWindow (streams 3) (hbRdOf spec 3 q) (hbWrOf spec 3 q) (sh.fifos.get 3))) ∧
  (∀ i, i < 24 → sh.eventBits.getLsbD i =
    if hi : i < 10 then hbEvBitOf spec ⟨i, hi⟩ q else false)

private theorem hbCheckOpsTreeAux_spec (t : NatTree SymOp) (k : Nat) (xs : List SymOp)
    (h : hbCheckOpsTreeAux t k xs = true) :
    ∀ j (hj : j < xs.length), t.get? (k + j) = some (xs[j]'hj) := by
  induction xs generalizing k with
  | nil => intro j hj; cases hj
  | cons op rest ih =>
    simp only [hbCheckOpsTreeAux, Bool.and_eq_true, decide_eq_true_eq] at h
    intro j hj
    cases j with
    | zero => simpa using h.1
    | succ j' =>
      have := ih (k + 1) h.2 j' (by simp at hj; omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

private theorem hbCheckLocTreeAux_spec (t : NatTree (CoreId × Nat)) (k : Nat)
    (xs : List (CoreId × Nat)) (h : hbCheckLocTreeAux t k xs = true) :
    ∀ j (hj : j < xs.length), t.get? (k + j) = some (xs[j]'hj) := by
  induction xs generalizing k with
  | nil => intro j hj; cases hj
  | cons loc rest ih =>
    simp only [hbCheckLocTreeAux, Bool.and_eq_true, decide_eq_true_eq] at h
    intro j hj
    cases j with
    | zero => simpa using h.1
    | succ j' =>
      have := ih (k + 1) h.2 j' (by simp at hj; omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

private theorem hbCheckCoreAux_spec (spec : HBSpec) (c : CoreId) (k : Nat) (xs : List SymOp)
    (h : hbCheckCoreAux spec c k xs = true) :
    (∀ j, j ≤ xs.length → (hbVcAt spec c (k + j)).get c ≤ k + j) ∧
    (∀ j, j < xs.length → Vec4Le (hbVcAt spec c (k + j)) (hbVcAt spec c (k + j + 1))) ∧
    (∀ j (hj : j < xs.length), hbStepCheck spec c (k + j) (xs[j]'hj) = true) := by
  induction xs generalizing k with
  | nil =>
    simp only [hbCheckCoreAux, decide_eq_true_eq] at h
    refine ⟨fun j hj => ?_, fun j hj => by simp at hj, fun j hj => by simp at hj⟩
    simp only [List.length_nil, Nat.le_zero] at hj
    subst hj
    simpa using h
  | cons op rest ih =>
    simp only [hbCheckCoreAux, Bool.and_eq_true, decide_eq_true_eq] at h
    have ⟨h1, h2, h3⟩ := ih (k + 1) h.2
    refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
    · cases j with
      | zero => simpa using h.1.1.1
      | succ j' =>
        have := h1 j' (by simp at hj; omega)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    · cases j with
      | zero => exact (vec4LeB_iff _ _).mp (by simpa using h.1.1.2)
      | succ j' =>
        have := h2 j' (by simp at hj; omega)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    · cases j with
      | zero => simpa using h.1.2
      | succ j' =>
        have := h3 j' (by simp at hj; omega)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

private theorem vc_mono_le {spec : HBSpec} {c : CoreId}
    (hstep : ∀ k, k < (spec.ops c).length → Vec4Le (hbVcAt spec c k) (hbVcAt spec c (k + 1)))
    {k1 k2 : Nat} (hle : k1 ≤ k2) (hbd : k2 ≤ (spec.ops c).length) :
    Vec4Le (hbVcAt spec c k1) (hbVcAt spec c k2) := by
  induction k2 with
  | zero =>
    have : k1 = 0 := by omega
    subst this
    exact fun _ => Nat.le_refl _
  | succ m ih =>
    by_cases heq : k1 = m + 1
    · subst heq
      exact fun _ => Nat.le_refl _
    · exact vec4Le_trans (ih (by omega) (by omega)) (hstep m (by omega))

private theorem hbPrec_implies_retired {spec : HBSpec} {q : Vec4 Nat} {a b : CoreId × Nat}
    (hmono : ∀ c k, k < (spec.ops c).length → Vec4Le (hbVcAt spec c k) (hbVcAt spec c (k + 1)))
    (hleQ : ∀ c, q.get c ≤ (spec.ops c).length)
    (hcs : CausalSat spec q)
    (hp : hbPrec spec a b = true) (hreach : b.2 ≤ q.get b.1) :
    a.2 + 1 ≤ q.get a.1 := by
  simp only [hbPrec, decide_eq_true_eq] at hp
  have h1 := vc_mono_le (hmono b.1) hreach (hleQ b.1) a.1
  have h2 := hcs b.1 a.1
  omega

private theorem hbChainOk_adj {spec : HBSpec} {locs : List (CoreId × Nat)}
    (hok : hbChainOk spec locs = true) :
    (∀ m (hm : m < locs.length), (locs[m]'hm).2 < (spec.ops (locs[m]'hm).1).length) ∧
    (∀ m (hm : m + 1 < locs.length),
      hbPrec spec (locs[m]'(by omega)) (locs[m + 1]'hm) = true) := by
  induction locs with
  | nil => exact ⟨fun _ hm => absurd hm (Nat.not_lt_zero _), fun _ hm => by simp at hm⟩
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [hbChainOk, decide_eq_true_eq] at hok
      exact ⟨fun m hm => by
        cases m with
        | zero => exact hok
        | succ _ => simp at hm,
        fun _ hm => by simp at hm⟩
    | cons b tail =>
      simp only [hbChainOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      have ⟨hbd, hadj⟩ := ih hok.2
      refine ⟨fun m hm => ?_, fun m hm => ?_⟩
      · cases m with
        | zero => exact hok.1.1
        | succ m' =>
          exact hbd m' (by simp only [List.length_cons] at hm ⊢; omega)
      · cases m with
        | zero => exact hok.1.2
        | succ m' =>
          exact hadj m' (by simp only [List.length_cons] at hm ⊢; omega)

private theorem hbChain_retired_down {spec : HBSpec} {locs : List (CoreId × Nat)} {q : Vec4 Nat}
    (hmono : ∀ c k, k < (spec.ops c).length → Vec4Le (hbVcAt spec c k) (hbVcAt spec c (k + 1)))
    (hleQ : ∀ c, q.get c ≤ (spec.ops c).length)
    (hcs : CausalSat spec q)
    (hok : hbChainOk spec locs = true)
    {i j : Nat} (hij : i < j) (hj : j < locs.length)
    (hreach : (locs[j]'hj).2 ≤ q.get (locs[j]'hj).1) :
    (locs[i]'(by omega)).2 + 1 ≤ q.get (locs[i]'(by omega)).1 := by
  have ⟨_, hadj⟩ := hbChainOk_adj hok
  induction j with
  | zero => omega
  | succ m ih =>
    have hstep := hbPrec_implies_retired hmono hleQ hcs (hadj m hj) hreach
    by_cases heq : i = m
    · subst heq
      exact hstep
    · exact ih (by omega) (by omega) (by omega)

private theorem filter_prefix_len {α : Type} (xs : List α) (p : α → Bool) (k : Nat)
    (hk : k ≤ xs.length)
    (hpre : ∀ i (hi : i < xs.length), p (xs[i]'hi) = decide (i < k)) :
    (xs.filter p).length = k := by
  induction xs generalizing k with
  | nil =>
    simp at hk
    subst hk
    rfl
  | cons x rest ih =>
    have h0 := hpre 0 (by simp)
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero, Nat.not_lt_zero, decide_false] at h0
      simp only [List.filter_cons, h0, Bool.false_eq_true, ↓reduceIte]
      exact ih 0 (Nat.zero_le _) fun i hi => by
        have := hpre (i + 1) (by simp; omega)
        simpa using this
    | succ k' =>
      simp only [List.getElem_cons_zero, Nat.zero_lt_succ, decide_true] at h0
      simp only [List.filter_cons, h0, ↓reduceIte, List.length_cons]
      have hrec := ih k' (by simp at hk; omega) fun i hi => by
        have := hpre (i + 1) (by simp; omega)
        simpa using this
      omega

private theorem filter_prefix_iff {α : Type} (xs : List α) (p : α → Bool)
    (hdown : ∀ i j (hj : j < xs.length) (hij : i < j),
      p (xs[j]'hj) = true → p (xs[i]'(Nat.lt_trans hij hj)) = true) :
    ∀ i (hi : i < xs.length), p (xs[i]'hi) = decide (i < (xs.filter p).length) := by
  induction xs with
  | nil => intro _ hi; cases hi
  | cons x rest ih =>
    cases hx : p x with
    | true =>
      have hih := ih (fun i j hj hij hpj =>
        hdown (i + 1) (j + 1) (by simp; omega) (by omega) hpj)
      intro i hi
      cases i with
      | zero => simp [hx]
      | succ i' =>
        simp only [List.getElem_cons_succ, List.filter_cons, hx, ↓reduceIte, List.length_cons]
        simpa using hih i' (by simp at hi; omega)
    | false =>
      have hallF : ∀ j (hj : j < rest.length), p (rest[j]'hj) = false := fun j hj =>
        Bool.eq_false_iff.mpr fun ht => by
          have := hdown 0 (j + 1) (by simp; omega) (Nat.zero_lt_succ j) ht
          simp [hx] at this
      have hflt : rest.filter p = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
        simp [hallF j hj]
      intro i hi
      cases i with
      | zero => simp [hx, hflt]
      | succ i' =>
        simp only [List.getElem_cons_succ, List.filter_cons, hx, Bool.false_eq_true, ↓reduceIte,
          hflt, List.length_nil, Nat.not_lt_zero, decide_false]
        exact hallF i' (by simp at hi; omega)

private theorem hbChain_prefix {spec : HBSpec} {locs : List (CoreId × Nat)} {q : Vec4 Nat}
    (hmono : ∀ c k, k < (spec.ops c).length → Vec4Le (hbVcAt spec c k) (hbVcAt spec c (k + 1)))
    (hleQ : ∀ c, q.get c ≤ (spec.ops c).length)
    (hcs : CausalSat spec q)
    (hok : hbChainOk spec locs = true) :
    ∀ i (hi : i < locs.length),
      decide ((locs[i]'hi).2 < q.get (locs[i]'hi).1) = decide (i < retiredCount locs q) :=
  filter_prefix_iff locs (fun loc => decide (loc.2 < q.get loc.1)) fun i j hj hij hpj => by
    simp only [decide_eq_true_eq] at hpj ⊢
    have := hbChain_retired_down hmono hleQ hcs hok hij hj (by omega)
    omega

private theorem hbChain_count_at {spec : HBSpec} {locs : List (CoreId × Nat)} {q : Vec4 Nat}
    (hmono : ∀ c k, k < (spec.ops c).length → Vec4Le (hbVcAt spec c k) (hbVcAt spec c (k + 1)))
    (hleQ : ∀ c, q.get c ≤ (spec.ops c).length)
    (hcs : CausalSat spec q)
    (hok : hbChainOk spec locs = true)
    {m : Nat} (hm : m < locs.length) (hat : q.get (locs[m]'hm).1 = (locs[m]'hm).2) :
    retiredCount locs q = m := by
  have hpre := hbChain_prefix hmono hleQ hcs hok
  have hnotM : ¬ m < retiredCount locs q := by
    have h1 := hpre m hm
    rw [hat] at h1
    simp only [Nat.lt_irrefl, decide_false] at h1
    exact decide_eq_false_iff_not.mp h1.symm
  cases m with
  | zero => omega
  | succ m' =>
    have hprev := hbChain_retired_down hmono hleQ hcs hok (Nat.lt_succ_self m') hm
      (by rw [hat]; exact Nat.le_refl _)
    have hltM' := hpre m' (by omega)
    have htr : decide ((locs[m']'(by omega)).2 < q.get (locs[m']'(by omega)).1) = true :=
      decide_eq_true (by omega)
    rw [htr, eq_comm, decide_eq_true_eq] at hltM'
    omega

private theorem hbChain_retired_count_set_succ {spec : HBSpec} {locs : List (CoreId × Nat)}
    {q : Vec4 Nat} {cid : CoreId}
    (hmono : ∀ c k, k < (spec.ops c).length → Vec4Le (hbVcAt spec c k) (hbVcAt spec c (k + 1)))
    (hleQ : ∀ c, q.get c ≤ (spec.ops c).length)
    (hcs : CausalSat spec q)
    (hok : hbChainOk spec locs = true) :
    (∀ {m : Nat} (hm : m < locs.length), locs[m]'hm = (cid, q.get cid) →
      retiredCount locs (q.set cid (q.get cid + 1)) = retiredCount locs q + 1) ∧
    ((∀ loc ∈ locs, loc ≠ (cid, q.get cid)) →
      retiredCount locs (q.set cid (q.get cid + 1)) = retiredCount locs q) := by
  constructor
  · intro m hm heq
    have hat : q.get (locs[m]'hm).1 = (locs[m]'hm).2 := by rw [heq]
    have hcnt := hbChain_count_at hmono hleQ hcs hok hm hat
    rw [hcnt]
    refine filter_prefix_len locs _ (m + 1) (by omega) fun i hi => ?_
    have hpreQ := hbChain_prefix hmono hleQ hcs hok i hi
    rw [hcnt] at hpreQ
    by_cases hlt : i < m
    · have h1 : (locs[i]'hi).2 < q.get (locs[i]'hi).1 := by simpa [hlt] using hpreQ
      have hle : q.get (locs[i]'hi).1 ≤ (q.set cid (q.get cid + 1)).get (locs[i]'hi).1 :=
        vec4Le_set_succ q cid _
      simp only [show i < m + 1 by omega, decide_true, decide_eq_true_eq]
      omega
    · by_cases heqi : i = m
      · subst heqi
        rw [heq, Vec4.get_set_same]
        simp
      · have hgt : m < i := by omega
        have hnot : ¬ (locs[i]'hi).2 < (q.set cid (q.get cid + 1)).get (locs[i]'hi).1 := by
          intro hret
          have h1 : (locs[i]'hi).2 < q.get (locs[i]'hi).1 ∨ (locs[i]'hi) = (cid, q.get cid) := by
            by_cases hc : (locs[i]'hi).1 = cid
            · rw [hc, Vec4.get_set_same] at hret
              by_cases he : (locs[i]'hi).2 = q.get cid
              · exact .inr (Prod.ext hc he)
              · exact .inl (by rw [hc]; omega)
            · rw [Vec4.get_set_of_ne _ (Ne.symm hc)] at hret
              exact .inl hret
          rcases h1 with hret0 | heqI
          · have : decide ((locs[i]'hi).2 < q.get (locs[i]'hi).1) = true := decide_eq_true hret0
            rw [this, eq_comm, decide_eq_true_eq] at hpreQ
            omega
          · have hdown := hbChain_retired_down hmono hleQ hcs hok hgt hi
              (by rw [heqI]; exact Nat.le_refl _)
            rw [heq] at hdown
            dsimp only at hdown
            omega
        simp only [show ¬ i < m + 1 by omega, decide_false, decide_eq_false_iff_not]
        exact hnot
  · intro hnotMem
    unfold retiredCount
    congr 1
    apply List.filter_congr
    intro loc hmem
    have hne := hnotMem loc hmem
    by_cases hc : loc.1 = cid
    · rw [hc, Vec4.get_set_same]
      have hne2 : loc.2 ≠ q.get cid := fun h => hne (Prod.ext hc h)
      by_cases hlt : loc.2 < q.get cid
      · simp [hlt, show loc.2 < q.get cid + 1 by omega]
      · simp [hlt, show ¬ loc.2 < q.get cid + 1 by omega]
    · rw [Vec4.get_set_of_ne _ (Ne.symm hc)]

private theorem retiredCount_eq_len_of_last {spec : HBSpec} {locs : List (CoreId × Nat)}
    {q : Vec4 Nat}
    (hmono : ∀ c k, k < (spec.ops c).length → Vec4Le (hbVcAt spec c k) (hbVcAt spec c (k + 1)))
    (hleQ : ∀ c, q.get c ≤ (spec.ops c).length)
    (hcs : CausalSat spec q)
    (hok : hbChainOk spec locs = true)
    (hlast : ∀ loc, locs.getLast? = some loc → loc.2 + 1 ≤ q.get loc.1) :
    retiredCount locs q = locs.length := by
  cases hlen : locs.length with
  | zero =>
    have : locs = [] := List.eq_nil_of_length_eq_zero hlen
    subst this
    rfl
  | succ m =>
    have hne : locs ≠ [] := fun h => by simp [h] at hlen
    have hgl : locs.getLast? = some (locs[m]'(by omega)) := by
      rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
      simp [hlen]
    have hret := hlast _ hgl
    have hpre := hbChain_prefix hmono hleQ hcs hok m (by omega)
    have htr : decide ((locs[m]'(by omega)).2 < q.get (locs[m]'(by omega)).1) = true :=
      decide_eq_true (by omega)
    rw [htr, eq_comm, decide_eq_true_eq] at hpre
    have hle : retiredCount locs q ≤ locs.length := List.length_filter_le _ _
    omega

private theorem retiredCount_mono (locs : List (CoreId × Nat)) {q1 q2 : Vec4 Nat}
    (hle : Vec4Le q1 q2) : retiredCount locs q1 ≤ retiredCount locs q2 := by
  induction locs with
  | nil => exact Nat.le_refl 0
  | cons loc rest ih =>
    unfold retiredCount at ih ⊢
    simp only [List.filter_cons]
    have h1 := hle loc.1
    by_cases hlt1 : loc.2 < q1.get loc.1
    · have hlt2 : loc.2 < q2.get loc.1 := by omega
      simp only [hlt1, hlt2, decide_true, ↓reduceIte, List.length_cons]
      omega
    · by_cases hlt2 : loc.2 < q2.get loc.1
      · simp only [hlt1, decide_false, Bool.false_eq_true, ↓reduceIte, hlt2, decide_true,
          List.length_cons]
        omega
      · simp only [hlt1, hlt2, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ih

private theorem listInterleave_length {α : Type} (xs ys : List α) (h : xs.length = ys.length) :
    (listInterleave xs ys).length = 2 * xs.length := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [listInterleave, List.length_cons] at h ⊢
      have := ih ys (by omega)
      omega

private theorem listInterleave_getElem_even {α : Type} (xs ys : List α) (h : xs.length = ys.length)
    {m : Nat} (hm : m < xs.length) :
    (listInterleave xs ys)[2 * m]'(by rw [listInterleave_length xs ys h]; omega) = xs[m]'hm := by
  induction xs generalizing ys m with
  | nil => cases hm
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      cases m with
      | zero => rfl
      | succ m' =>
        simp only [listInterleave, show 2 * (m' + 1) = 2 * m' + 2 by omega, List.getElem_cons_succ]
        exact ih ys (by simp at h; omega) (by simp at hm; omega)

private theorem listInterleave_getElem_odd {α : Type} (xs ys : List α) (h : xs.length = ys.length)
    {m : Nat} (hm : m < ys.length) :
    (listInterleave xs ys)[2 * m + 1]'(by rw [listInterleave_length xs ys h]; omega) =
      ys[m]'hm := by
  induction xs generalizing ys m with
  | nil => simp at h; omega
  | cons x xs ih =>
    cases ys with
    | nil => cases hm
    | cons y ys =>
      cases m with
      | zero => rfl
      | succ m' =>
        simp only [listInterleave, show 2 * (m' + 1) + 1 = (2 * m' + 1) + 2 by omega,
          List.getElem_cons_succ]
        exact ih ys (by simp at h; omega) (by simp at hm; omega)

private theorem listInterleave_counts {α : Type} (xs ys : List α) (h : xs.length = ys.length)
    (p : α → Bool) :
    (xs.filter p).length + (ys.filter p).length = ((listInterleave xs ys).filter p).length := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [listInterleave, List.filter_cons]
      have := ih ys (by simp at h; omega)
      cases p x <;> cases p y <;> simp <;> omega

private theorem listInterleave_prefix_counts {α : Type} (xs ys : List α) (h : xs.length = ys.length)
    (p : α → Bool)
    (hpre : ∀ i (hi : i < (listInterleave xs ys).length),
      p ((listInterleave xs ys)[i]'hi) = decide (i < ((listInterleave xs ys).filter p).length)) :
    (xs.filter p).length = (((listInterleave xs ys).filter p).length + 1) / 2 ∧
    (ys.filter p).length = ((listInterleave xs ys).filter p).length / 2 := by
  let t := ((listInterleave xs ys).filter p).length
  have htl : t ≤ 2 * xs.length := by
    rw [← listInterleave_length xs ys h]
    exact List.length_filter_le _ _
  have hxs : (xs.filter p).length = (t + 1) / 2 := by
    refine filter_prefix_len xs p ((t + 1) / 2) (by omega) fun i hi => ?_
    have h1 := hpre (2 * i) (by rw [listInterleave_length xs ys h]; omega)
    rw [listInterleave_getElem_even xs ys h hi] at h1
    rw [h1]
    change decide (2 * i < t) = decide (i < (t + 1) / 2)
    by_cases hlt : 2 * i < t
    · simp [hlt, show i < (t + 1) / 2 by omega]
    · simp [hlt, show ¬ i < (t + 1) / 2 by omega]
  have hsum := listInterleave_counts xs ys h p
  exact ⟨hxs, by omega⟩

private theorem listInterleave_getLast? {α : Type} (xs ys : List α) (h : xs.length = ys.length) :
    (listInterleave xs ys).getLast? = ys.getLast? := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      cases xs with
      | nil =>
        cases ys with
        | nil => rfl
        | cons _ _ => simp at h
      | cons x' xs' =>
        cases ys with
        | nil => simp at h
        | cons y' ys' =>
          have ih' := ih (y' :: ys') (by simp only [List.length_cons] at h ⊢; omega)
          simpa [listInterleave] using ih'

private theorem foldl_match_push (spec : HBSpec) (fid : FifoId) (locs : List (CoreId × Nat))
    (s0 : Nat) (b0 : Bool)
    (h : (locs.foldl (fun (acc : Bool × Nat) loc =>
      (acc.1 && decide ((spec.opsTree loc.1).get? loc.2 = some (.push fid acc.2)), acc.2 + 1))
      (b0, s0)).1 = true) :
    b0 = true ∧ ∀ m (hm : m < locs.length),
      (spec.opsTree (locs[m]'hm).1).get? (locs[m]'hm).2 = some (.push fid (s0 + m)) := by
  induction locs generalizing s0 b0 with
  | nil => exact ⟨h, fun _ hm => absurd hm (Nat.not_lt_zero _)⟩
  | cons loc rest ih =>
    simp only [List.foldl_cons] at h
    have ⟨h1, hrest⟩ := ih (s0 + 1) _ h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    refine ⟨h1.1, fun m hm => ?_⟩
    cases m with
    | zero => simpa using h1.2
    | succ m' =>
      have := hrest m' (by simp at hm; omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

private theorem foldl_match_pop (spec : HBSpec) (fid : FifoId) (locs : List (CoreId × Nat))
    (s0 : Nat) (b0 : Bool)
    (h : (locs.foldl (fun (acc : Bool × Nat) loc =>
      (acc.1 && decide ((spec.opsTree loc.1).get? loc.2 = some (.pop fid acc.2)), acc.2 + 1))
      (b0, s0)).1 = true) :
    b0 = true ∧ ∀ m (hm : m < locs.length),
      (spec.opsTree (locs[m]'hm).1).get? (locs[m]'hm).2 = some (.pop fid (s0 + m)) := by
  induction locs generalizing s0 b0 with
  | nil => exact ⟨h, fun _ hm => absurd hm (Nat.not_lt_zero _)⟩
  | cons loc rest ih =>
    simp only [List.foldl_cons] at h
    have ⟨h1, hrest⟩ := ih (s0 + 1) _ h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    refine ⟨h1.1, fun m hm => ?_⟩
    cases m with
    | zero => simpa using h1.2
    | succ m' =>
      have := hrest m' (by simp at hm; omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

/-! ## 4. Unpacked `HBChecks` Bundle & Modular Soundness Lemmas -/

private structure HBChecks (spec : HBSpec) : Prop where
  vcZero : ∀ c, hbVcAt spec c 0 = ⟨0, 0, 0, 0⟩
  opsT : ∀ c k (hk : k < (spec.ops c).length),
    (spec.opsTree c).get? k = some ((spec.ops c)[k]'hk)
  vcMono : ∀ c k, k < (spec.ops c).length → Vec4Le (hbVcAt spec c k) (hbVcAt spec c (k + 1))
  stepChk : ∀ c k (hk : k < (spec.ops c).length), hbStepCheck spec c k ((spec.ops c)[k]'hk) = true
  barChk : ∀ c, hbCheckBarrier spec c = true
  fifoWrLen : ∀ fid, spec.initWr fid + (spec.pushLoc fid).length = spec.totalWr fid
  fifoRdLen : ∀ fid, (spec.popLoc fid).length = spec.totalRd fid
  fifoRdLeWr : ∀ fid, spec.totalRd fid ≤ spec.totalWr fid
  pushCh : ∀ fid, hbChainOk spec (spec.pushLoc fid) = true
  popCh : ∀ fid, hbChainOk spec (spec.popLoc fid) = true
  pushT : ∀ fid m (hm : m < (spec.pushLoc fid).length),
    (spec.pushLocTree fid).get? m = some ((spec.pushLoc fid)[m]'hm)
  popT : ∀ fid m (hm : m < (spec.popLoc fid).length),
    (spec.popLocTree fid).get? m = some ((spec.popLoc fid)[m]'hm)
  pushOp : ∀ fid m (hm : m < (spec.pushLoc fid).length),
    (spec.opsTree ((spec.pushLoc fid)[m]'hm).1).get? ((spec.pushLoc fid)[m]'hm).2 =
      some (.push fid (spec.initWr fid + m))
  popOp : ∀ fid m (hm : m < (spec.popLoc fid).length),
    (spec.opsTree ((spec.popLoc fid)[m]'hm).1).get? ((spec.popLoc fid)[m]'hm).2 =
      some (.pop fid m)
  any3Chk : hbCheckPushAny3 spec = true
  evLen : ∀ b : Fin 10, (spec.evSetLoc b).length = (spec.evClrLoc b).length
  evCh : ∀ b : Fin 10, hbChainOk spec (listInterleave (spec.evSetLoc b) (spec.evClrLoc b)) = true
  evSetOp : ∀ b : Fin 10, ∀ loc ∈ spec.evSetLoc b,
    ∃ bits, (spec.opsTree loc.1).get? loc.2 = some (.evSet bits) ∧ bits.contains b = true
  evClrOp : ∀ b : Fin 10, ∀ loc ∈ spec.evClrLoc b,
    (spec.opsTree loc.1).get? loc.2 = some (.evClr b)
  schedChk : hbCheckSchedAux spec spec.sched
    ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩,
     ⟨spec.initWr 0, spec.initWr 1, spec.initWr 2, spec.initWr 3⟩,
     0#24, false⟩ = true

private theorem hbChecks_of_check {spec : HBSpec} (hChk : hbCheck spec = true) :
    HBChecks spec := by
  simp only [hbCheck, Bool.and_eq_true] at hChk
  have hC : ∀ c, hbVcAt spec c 0 = ⟨0, 0, 0, 0⟩ ∧
      hbCheckOpsTreeAux (spec.opsTree c) 0 (spec.ops c) = true ∧
      hbCheckCoreAux spec c 0 (spec.ops c) = true ∧
      hbCheckBarrier spec c = true := fun c => by
    have hc := (all_fin4_iff.mp hChk.1.1.1.1) c
    simp only [Bool.and_eq_true, vec4EqB_iff] at hc
    exact ⟨hc.1.1.1, hc.1.1.2, hc.1.2, hc.2⟩
  have hF : ∀ fid, hbCheckFifo spec fid = true := all_fin4_iff.mp hChk.1.1.1.2
  have hE : ∀ b, hbCheckEvent spec b = true := all_fin10_iff.mp hChk.1.2
  refine
    { vcZero := fun c => (hC c).1
      opsT := fun c k hk => by simpa using hbCheckOpsTreeAux_spec _ 0 _ (hC c).2.1 k hk
      vcMono := fun c k hk => by simpa using (hbCheckCoreAux_spec spec c 0 _ (hC c).2.2.1).2.1 k hk
      stepChk := fun c k hk => by simpa using (hbCheckCoreAux_spec spec c 0 _ (hC c).2.2.1).2.2 k hk
      barChk := fun c => (hC c).2.2.2
      fifoWrLen := fun fid => by
        have hf := hF fid; simp only [hbCheckFifo, Bool.and_eq_true, decide_eq_true_eq] at hf
        exact hf.1.1.1.1.1.1.1.1
      fifoRdLen := fun fid => by
        have hf := hF fid; simp only [hbCheckFifo, Bool.and_eq_true, decide_eq_true_eq] at hf
        exact hf.1.1.1.1.1.1.1.2
      fifoRdLeWr := fun fid => by
        have hf := hF fid; simp only [hbCheckFifo, Bool.and_eq_true, decide_eq_true_eq] at hf
        exact hf.1.1.1.1.1.1.2
      pushCh := fun fid => by
        have hf := hF fid; simp only [hbCheckFifo, Bool.and_eq_true] at hf
        exact hf.1.1.1.1.1.2
      popCh := fun fid => by
        have hf := hF fid; simp only [hbCheckFifo, Bool.and_eq_true] at hf
        exact hf.1.1.1.1.2
      pushT := fun fid m hm => by
        have hf := hF fid; simp only [hbCheckFifo, Bool.and_eq_true] at hf
        simpa using hbCheckLocTreeAux_spec _ 0 _ hf.1.1.1.2 m hm
      popT := fun fid m hm => by
        have hf := hF fid; simp only [hbCheckFifo, Bool.and_eq_true] at hf
        simpa using hbCheckLocTreeAux_spec _ 0 _ hf.1.1.2 m hm
      pushOp := fun fid m hm => by
        have hf := hF fid; simp only [hbCheckFifo, Bool.and_eq_true] at hf
        exact (foldl_match_push spec fid _ _ _ hf.1.2).2 m hm
      popOp := fun fid m hm => by
        have hf := hF fid; simp only [hbCheckFifo, Bool.and_eq_true] at hf
        simpa using (foldl_match_pop spec fid _ _ _ hf.2).2 m hm
      any3Chk := hChk.1.1.2
      evLen := fun b => by
        have he := hE b; simp only [hbCheckEvent, Bool.and_eq_true, decide_eq_true_eq] at he
        exact he.1.1.1
      evCh := fun b => by
        have he := hE b; simp only [hbCheckEvent, Bool.and_eq_true] at he
        exact he.1.1.2
      evSetOp := fun b loc hmem => by
        have he := hE b; simp only [hbCheckEvent, Bool.and_eq_true, List.all_eq_true] at he
        have h1 := he.1.2 loc hmem
        cases hget : (spec.opsTree loc.1).get? loc.2 with
        | none => rw [hget] at h1; cases h1
        | some op =>
          rw [hget] at h1
          cases op with
          | evSet bits => exact ⟨bits, rfl, h1⟩
          | push _ _ | pushAny _ | pop _ _ | evClr _ | evWait _ _ | halt => cases h1
      evClrOp := fun b loc hmem => by
        have he := hE b
        simp only [hbCheckEvent, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at he
        exact he.2 loc hmem
      schedChk := hChk.2 }

private theorem hb_causal_step {spec : HBSpec} {q : Vec4 Nat} {cid : CoreId}
    (hcs : CausalSat spec q)
    (hnew : Vec4Le (hbVcAt spec cid (q.get cid + 1)) (q.set cid (q.get cid + 1))) :
    CausalSat spec (q.set cid (q.get cid + 1)) := by
  intro c
  by_cases hc : c = cid
  · subst hc; rwa [Vec4.get_set_same]
  · rw [Vec4.get_set_of_ne _ (Ne.symm hc)]
    exact vec4Le_trans (hcs c) (vec4Le_set_succ q cid)

private theorem hb_base_vc_le {spec : HBSpec} {q : Vec4 Nat} {cid : CoreId}
    (hcs : CausalSat spec q)
    (hvb : vec4LeB (hbVcAt spec cid (q.get cid + 1))
      ((hbVcAt spec cid (q.get cid)).set cid (q.get cid + 1)) = true) :
    Vec4Le (hbVcAt spec cid (q.get cid + 1)) (q.set cid (q.get cid + 1)) :=
  vec4Le_trans ((vec4LeB_iff _ _).mp hvb) fun c => by
    by_cases hc : c = cid
    · subst hc; rw [Vec4.get_set_same, Vec4.get_set_same]; exact Nat.le_refl _
    · rw [Vec4.get_set_of_ne _ (Ne.symm hc), Vec4.get_set_of_ne _ (Ne.symm hc)]
      exact hcs cid c

private theorem hb_push_not_mem {spec : HBSpec} (hc : HBChecks spec) (fid : FifoId)
    {c : CoreId} {k : Nat} (hk : k < (spec.ops c).length)
    (hne : ∀ s, (spec.ops c)[k]'hk ≠ .push fid s) :
    ∀ loc ∈ spec.pushLoc fid, loc ≠ (c, k) := by
  intro loc hmem heq
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hmem
  have h1 := hc.pushOp fid m hm
  rw [heq, hc.opsT c k hk] at h1
  exact hne _ (Option.some.inj h1)

private theorem hb_pop_not_mem {spec : HBSpec} (hc : HBChecks spec) (fid : FifoId)
    {c : CoreId} {k : Nat} (hk : k < (spec.ops c).length)
    (hne : ∀ s, (spec.ops c)[k]'hk ≠ .pop fid s) :
    ∀ loc ∈ spec.popLoc fid, loc ≠ (c, k) := by
  intro loc hmem heq
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hmem
  have h1 := hc.popOp fid m hm
  rw [heq, hc.opsT c k hk] at h1
  exact hne _ (Option.some.inj h1)

private theorem hb_evSet_not_mem {spec : HBSpec} (hc : HBChecks spec) (b : Fin 10)
    {c : CoreId} {k : Nat} (hk : k < (spec.ops c).length)
    (hne : ∀ bits, (spec.ops c)[k]'hk = .evSet bits → bits.contains b = false) :
    ∀ loc ∈ spec.evSetLoc b, loc ≠ (c, k) := by
  intro loc hmem heq
  obtain ⟨bits, hget, hcon⟩ := hc.evSetOp b loc hmem
  rw [heq, hc.opsT c k hk] at hget
  have hf := hne bits (Option.some.inj hget)
  rw [hf] at hcon
  cases hcon

private theorem hb_evClr_not_mem {spec : HBSpec} (hc : HBChecks spec) (b : Fin 10)
    {c : CoreId} {k : Nat} (hk : k < (spec.ops c).length)
    (hne : (spec.ops c)[k]'hk ≠ .evClr b) :
    ∀ loc ∈ spec.evClrLoc b, loc ≠ (c, k) := by
  intro loc hmem heq
  have hget := hc.evClrOp b loc hmem
  rw [heq, hc.opsT c k hk] at hget
  exact hne (Option.some.inj hget)

private theorem hb_any3_ne_of_op {spec : HBSpec} (hc : HBChecks spec)
    {c : CoreId} {k : Nat} (hk : k < (spec.ops c).length)
    (hne : (spec.ops c)[k]'hk ≠ .pushAny 3) : spec.pushAny3 ≠ some (c, k) := by
  intro hsome
  have ha := hc.any3Chk
  simp only [hbCheckPushAny3, hsome, Bool.and_eq_true, decide_eq_true_eq] at ha
  have h1 := ha.1.1.1.2
  rw [hc.opsT c k hk] at h1
  exact hne (Option.some.inj h1)

private theorem hb_any3_pres {spec : HBSpec} (q : Vec4 Nat) (cid : CoreId)
    (hne : spec.pushAny3 ≠ some (cid, q.get cid)) :
    hbAny3Done spec (q.set cid (q.get cid + 1)) ↔ hbAny3Done spec q := by
  unfold hbAny3Done
  cases ha : spec.pushAny3 with
  | none => exact Iff.rfl
  | some p =>
    rcases p with ⟨cA, iA⟩
    dsimp only
    by_cases hcc : cA = cid
    · subst hcc
      rw [Vec4.get_set_same]
      have hni : iA ≠ q.get cA := fun h => hne (by rw [ha, h])
      omega
    · rw [Vec4.get_set_of_ne _ (Ne.symm hcc)]

private theorem hb_retired_unch {locs : List (CoreId × Nat)} {q : Vec4 Nat} {cid : CoreId}
    (hne : ∀ loc ∈ locs, loc ≠ (cid, q.get cid)) :
    retiredCount locs (q.set cid (q.get cid + 1)) = retiredCount locs q := by
  unfold retiredCount
  congr 1
  apply List.filter_congr
  intro loc hmem
  have h1 := hne loc hmem
  by_cases hcc : loc.1 = cid
  · rw [hcc, Vec4.get_set_same]
    have h2 : loc.2 ≠ q.get cid := fun h => h1 (Prod.ext hcc h)
    by_cases hlt : loc.2 < q.get cid
    · simp [hlt, show loc.2 < q.get cid + 1 by omega]
    · simp [hlt, show ¬ loc.2 < q.get cid + 1 by omega]
  · rw [Vec4.get_set_of_ne _ (Ne.symm hcc)]

private theorem hb_evBit_flipSet {spec : HBSpec} (hc : HBChecks spec) (b : Fin 10)
    {q : Vec4 Nat} {cid : CoreId}
    (hleQ : ∀ c, q.get c ≤ (spec.ops c).length)
    (hcs : CausalSat spec q)
    (hcs' : CausalSat spec (q.set cid (q.get cid + 1)))
    (hleQ' : ∀ c, (q.set cid (q.get cid + 1)).get c ≤ (spec.ops c).length)
    (hmem : (cid, q.get cid) ∈ spec.evSetLoc b) :
    hbEvBitOf spec b (q.set cid (q.get cid + 1)) = true := by
  obtain ⟨m, hm, hmEq⟩ := List.getElem_of_mem hmem
  let alt := listInterleave (spec.evSetLoc b) (spec.evClrLoc b)
  have h2mLt : 2 * m < alt.length := by rw [listInterleave_length _ _ (hc.evLen b)]; omega
  have h2mEq : alt[2 * m]'h2mLt = (cid, q.get cid) := by
    rw [listInterleave_getElem_even _ _ (hc.evLen b) hm, hmEq]
  have hcnt0 := hbChain_count_at hc.vcMono hleQ hcs (hc.evCh b) h2mLt (by rw [h2mEq])
  have hcnt1 := (hbChain_retired_count_set_succ hc.vcMono hleQ hcs (hc.evCh b)).1 h2mLt h2mEq
  rw [hcnt0] at hcnt1
  change retiredCount alt (q.set cid (q.get cid + 1)) = 2 * m + 1 at hcnt1
  have ⟨hs, hcl⟩ := listInterleave_prefix_counts (spec.evSetLoc b) (spec.evClrLoc b) (hc.evLen b)
    (fun loc => decide (loc.2 < (q.set cid (q.get cid + 1)).get loc.1))
    (hbChain_prefix hc.vcMono hleQ' hcs' (hc.evCh b))
  change retiredCount (spec.evSetLoc b) (q.set cid (q.get cid + 1)) =
    (retiredCount alt (q.set cid (q.get cid + 1)) + 1) / 2 at hs
  change retiredCount (spec.evClrLoc b) (q.set cid (q.get cid + 1)) =
    retiredCount alt (q.set cid (q.get cid + 1)) / 2 at hcl
  simp only [hbEvBitOf, hs, hcl, hcnt1, decide_eq_true_eq]
  omega

private theorem hb_evBit_flipClr {spec : HBSpec} (hc : HBChecks spec) (b : Fin 10)
    {q : Vec4 Nat} {cid : CoreId}
    (hleQ : ∀ c, q.get c ≤ (spec.ops c).length)
    (hcs : CausalSat spec q)
    (hcs' : CausalSat spec (q.set cid (q.get cid + 1)))
    (hleQ' : ∀ c, (q.set cid (q.get cid + 1)).get c ≤ (spec.ops c).length)
    (hmem : (cid, q.get cid) ∈ spec.evClrLoc b) :
    hbEvBitOf spec b (q.set cid (q.get cid + 1)) = false := by
  obtain ⟨m, hm, hmEq⟩ := List.getElem_of_mem hmem
  let alt := listInterleave (spec.evSetLoc b) (spec.evClrLoc b)
  have h2mLt : 2 * m + 1 < alt.length := by
    rw [listInterleave_length _ _ (hc.evLen b), hc.evLen b]; omega
  have h2mEq : alt[2 * m + 1]'h2mLt = (cid, q.get cid) := by
    rw [listInterleave_getElem_odd _ _ (hc.evLen b) hm, hmEq]
  have hcnt0 := hbChain_count_at hc.vcMono hleQ hcs (hc.evCh b) h2mLt (by rw [h2mEq])
  have hcnt1 := (hbChain_retired_count_set_succ hc.vcMono hleQ hcs (hc.evCh b)).1 h2mLt h2mEq
  rw [hcnt0] at hcnt1
  change retiredCount alt (q.set cid (q.get cid + 1)) = 2 * m + 1 + 1 at hcnt1
  have ⟨hs, hcl⟩ := listInterleave_prefix_counts (spec.evSetLoc b) (spec.evClrLoc b) (hc.evLen b)
    (fun loc => decide (loc.2 < (q.set cid (q.get cid + 1)).get loc.1))
    (hbChain_prefix hc.vcMono hleQ' hcs' (hc.evCh b))
  change retiredCount (spec.evSetLoc b) (q.set cid (q.get cid + 1)) =
    (retiredCount alt (q.set cid (q.get cid + 1)) + 1) / 2 at hs
  change retiredCount (spec.evClrLoc b) (q.set cid (q.get cid + 1)) =
    retiredCount alt (q.set cid (q.get cid + 1)) / 2 at hcl
  simp only [hbEvBitOf, hs, hcl, hcnt1, decide_eq_false_iff_not]
  omega

private theorem hb_ev_unch_all {spec : HBSpec} (hc : HBChecks spec)
    {q : Vec4 Nat} {sh : BioSharedState} {cid : CoreId}
    (hkS : q.get cid < (spec.ops cid).length)
    (hev : ∀ i, i < 24 → sh.eventBits.getLsbD i =
      if hi : i < 10 then hbEvBitOf spec ⟨i, hi⟩ q else false)
    (hns : ∀ bits, (spec.ops cid)[q.get cid]'hkS ≠ .evSet bits)
    (hnc : ∀ b, (spec.ops cid)[q.get cid]'hkS ≠ .evClr b) :
    ∀ i, i < 24 → sh.eventBits.getLsbD i =
      if hi : i < 10 then hbEvBitOf spec ⟨i, hi⟩ (q.set cid (q.get cid + 1)) else false := by
  intro i hi
  rw [hev i hi]
  split
  · rename_i hi9
    simp only [hbEvBitOf]
    rw [hb_retired_unch (hb_evSet_not_mem hc _ hkS fun bits h => absurd h (hns bits)),
      hb_retired_unch (hb_evClr_not_mem hc _ hkS (hnc _))]
  · rfl

private theorem hb_fifo_unch_all {spec : HBSpec} (hc : HBChecks spec)
    {streams : FifoId → List (BitVec 32)} {q : Vec4 Nat} {sh : BioSharedState} {cid : CoreId}
    (hkS : q.get cid < (spec.ops cid).length)
    (hwin012 : ∀ fid : FifoId, fid ≠ 3 →
      FifoWindow (streams fid) (hbRdOf spec fid q) (hbWrOf spec fid q) (sh.fifos.get fid))
    (hwin3 : (hbAny3Done spec q ∧ hbRdOf spec 3 q = spec.totalRd 3 ∧
        hbWrOf spec 3 q = spec.totalWr 3 ∧ (sh.fifos.get 3).entries.length = 1) ∨
      (¬ hbAny3Done spec q ∧
        FifoWindow (streams 3) (hbRdOf spec 3 q) (hbWrOf spec 3 q) (sh.fifos.get 3)))
    (hnpu : ∀ f s, (spec.ops cid)[q.get cid]'hkS ≠ .push f s)
    (hnpo : ∀ f s, (spec.ops cid)[q.get cid]'hkS ≠ .pop f s)
    (hna : (spec.ops cid)[q.get cid]'hkS ≠ .pushAny 3) :
    (∀ fid : FifoId, fid ≠ 3 →
      FifoWindow (streams fid) (hbRdOf spec fid (q.set cid (q.get cid + 1)))
        (hbWrOf spec fid (q.set cid (q.get cid + 1))) (sh.fifos.get fid)) ∧
    ((hbAny3Done spec (q.set cid (q.get cid + 1)) ∧
        hbRdOf spec 3 (q.set cid (q.get cid + 1)) = spec.totalRd 3 ∧
        hbWrOf spec 3 (q.set cid (q.get cid + 1)) = spec.totalWr 3 ∧
        (sh.fifos.get 3).entries.length = 1) ∨
     (¬ hbAny3Done spec (q.set cid (q.get cid + 1)) ∧
        FifoWindow (streams 3) (hbRdOf spec 3 (q.set cid (q.get cid + 1)))
          (hbWrOf spec 3 (q.set cid (q.get cid + 1))) (sh.fifos.get 3))) := by
  have hrd : ∀ f, hbRdOf spec f (q.set cid (q.get cid + 1)) = hbRdOf spec f q := fun f =>
    hb_retired_unch (hb_pop_not_mem hc f hkS (hnpo f))
  have hwr : ∀ f, hbWrOf spec f (q.set cid (q.get cid + 1)) = hbWrOf spec f q := fun f => by
    simp only [hbWrOf, hb_retired_unch (hb_push_not_mem hc f hkS (hnpu f))]
  refine ⟨fun fid hf3 => by rw [hrd, hwr]; exact hwin012 fid hf3, ?_⟩
  rw [hb_any3_pres q cid (hb_any3_ne_of_op hc hkS hna), hrd, hwr]
  exact hwin3

private theorem hbEpoch_inv_init {spec : HBSpec} (hc : HBChecks spec)
    (streams : FifoId → List (BitVec 32))
    (hLen : ∀ fid, spec.totalWr fid ≤ (streams fid).length)
    (sh : BioSharedState) (hpre : HBPre spec streams sh) :
    HBInv spec streams ⟨0, 0, 0, 0⟩ sh := by
  have hrc0 : ∀ locs, retiredCount locs ⟨0, 0, 0, 0⟩ = 0 := by
    intro locs
    unfold retiredCount
    have hnil : locs.filter (fun loc => decide (loc.2 < (⟨0, 0, 0, 0⟩ : Vec4 Nat).get loc.1)) =
        [] := by
      rw [List.filter_eq_nil_iff]
      intro loc _
      rcases loc with ⟨⟨n, hn⟩, i⟩
      match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => simp [Vec4.get]
    rw [hnil]
    rfl
  refine ⟨fun c => ?_, fun fid _ => ?_, .inr ⟨?_, ?_⟩, fun i hi => ?_⟩
  · have hz : (⟨0, 0, 0, 0⟩ : Vec4 Nat).get c = 0 := by
      rcases c with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    rw [hz, hc.vcZero c]
    intro x
    rcases x with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => exact Nat.zero_le _
  · refine ⟨by simp [hbRdOf, hbWrOf, hrc0], ?_, ?_⟩
    · have := hc.fifoWrLen fid; have := hLen fid; simp only [hbWrOf, hrc0, Nat.add_zero]; omega
    · simp [hbRdOf, hbWrOf, hrc0, hpre.1 fid]
  · unfold hbAny3Done
    cases spec.pushAny3 with
    | none => exact id
    | some p =>
      rcases p with ⟨⟨n, hn⟩, i⟩
      match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => simp [Vec4.get]
  · refine ⟨by simp [hbRdOf, hbWrOf, hrc0], ?_, ?_⟩
    · have := hc.fifoWrLen 3; have := hLen 3; simp only [hbWrOf, hrc0, Nat.add_zero]; omega
    · simp [hbRdOf, hbWrOf, hrc0, hpre.1 3]
  · rw [hpre.2, BitVec.getLsbD_zero]
    split <;> simp [hbEvBitOf, hrc0]

private theorem hbEpoch_inv_step_push {spec : HBSpec} (hc : HBChecks spec)
    (streams : FifoId → List (BitVec 32))
    (hLen : ∀ fid, spec.totalWr fid ≤ (streams fid).length)
    {q : Vec4 Nat} {sh : BioSharedState} {cid : CoreId} {fid : FifoId} {slot : Nat}
    (hkS : q.get cid < (spec.ops cid).length)
    (hleS : ∀ c, q.get c ≤ (spec.ops c).length)
    (hop : (spec.ops cid)[q.get cid]'hkS = .push fid slot)
    (hinv : HBInv spec streams q sh) :
    CommOpStepOk (SymOp.toBioIoOp streams (.push fid slot)) cid q (spec.ops 0).length sh
      (HBInv spec streams (q.set cid (q.get cid + 1))) := by
  rcases hinv with ⟨hcs, hwin012, hwin3, hev⟩
  have hStep := hc.stepChk cid (q.get cid) hkS
  rw [hop] at hStep
  simp only [hbStepCheck, Bool.and_eq_true, decide_eq_true_eq] at hStep
  let q' := q.set cid (q.get cid + 1)
  have hcs' : CausalSat spec q' := hb_causal_step hcs (hb_base_vc_le hcs hStep.2)
  have hslotGe : spec.initWr fid ≤ slot := hStep.1.1.1
  have hslotLt : slot < spec.totalWr fid := hStep.1.1.2
  have hTw := hc.fifoWrLen fid
  have hmLt : slot - spec.initWr fid < (spec.pushLoc fid).length := by omega
  have hlocAt : (spec.pushLoc fid)[slot - spec.initWr fid]'hmLt = (cid, q.get cid) := by
    have h1 := hc.pushT fid (slot - spec.initWr fid) hmLt
    rw [hStep.1.2] at h1
    exact Option.some.inj h1.symm
  have hwrEq : hbWrOf spec fid q = slot := by
    have hcnt := hbChain_count_at hc.vcMono hleS hcs (hc.pushCh fid) hmLt (by rw [hlocAt])
    simp only [hbWrOf, hcnt]; omega
  have hwrInc : hbWrOf spec fid q' = hbWrOf spec fid q + 1 := by
    have h1 := (hbChain_retired_count_set_succ hc.vcMono hleS hcs (hc.pushCh fid)).1 hmLt hlocAt
    change retiredCount (spec.pushLoc fid) q' = _ at h1
    simp only [hbWrOf, h1]; omega
  have hrdUnch : ∀ f, hbRdOf spec f q' = hbRdOf spec f q := fun f =>
    hb_retired_unch (hb_pop_not_mem hc f hkS fun _ he => by rw [hop] at he; cases he)
  have hwrOther : ∀ f, f ≠ fid → hbWrOf spec f q' = hbWrOf spec f q := fun f hne => by
    simp only [hbWrOf]
    rw [hb_retired_unch (hb_push_not_mem hc f hkS fun _ he => by
      rw [hop] at he; injection he with hfe _; exact hne hfe.symm)]
  have hna := hb_any3_ne_of_op hc hkS (by rw [hop]; intro h; cases h)
  have hSlotStream : slot < (streams fid).length := Nat.lt_of_lt_of_le hslotLt (hLen fid)
  intro hw
  rw [list_getD_eq_getElem _ _ hSlotStream]
  refine ⟨hcs', fun f hf3 => ?_, ?_, hb_ev_unch_all hc hkS hev
    (fun _ he => by rw [hop] at he; cases he) (fun _ he => by rw [hop] at he; cases he)⟩
  · by_cases hff : f = fid
    · subst hff
      rw [Vec4.get_set_same, hrdUnch, hwrInc]
      have hwin := hwin012 f hf3
      rw [hwrEq] at hwin ⊢
      exact fifoWindow_push hwin hSlotStream hw
    · rw [Vec4.get_set_of_ne _ (Ne.symm hff), hrdUnch, hwrOther f hff]
      exact hwin012 f hf3
  · by_cases hf3 : fid = 3
    · subst hf3
      rw [Vec4.get_set_same, hb_any3_pres q cid hna, hrdUnch, hwrInc]
      rcases hwin3 with ⟨_, _, hwr3, _⟩ | ⟨hna3, hwin3⟩
      · exfalso; omega
      · refine .inr ⟨hna3, ?_⟩
        rw [hwrEq] at hwin3 ⊢
        exact fifoWindow_push hwin3 hSlotStream hw
    · rw [Vec4.get_set_of_ne _ hf3, hb_any3_pres q cid hna, hrdUnch,
        hwrOther 3 (Ne.symm hf3)]
      exact hwin3

private theorem hbEpoch_inv_step_pushAny {spec : HBSpec} (hc : HBChecks spec)
    (streams : FifoId → List (BitVec 32))
    {q : Vec4 Nat} {sh : BioSharedState} {cid : CoreId} {fid : FifoId}
    (hkS : q.get cid < (spec.ops cid).length)
    (hleS : ∀ c, q.get c ≤ (spec.ops c).length)
    (hop : (spec.ops cid)[q.get cid]'hkS = .pushAny fid)
    (hinv : HBInv spec streams q sh) :
    CommOpStepOk (SymOp.toBioIoOp streams (.pushAny fid)) cid q (spec.ops 0).length sh
      (HBInv spec streams (q.set cid (q.get cid + 1))) := by
  rcases hinv with ⟨hcs, hwin012, hwin3, hev⟩
  have hStep := hc.stepChk cid (q.get cid) hkS
  rw [hop] at hStep
  simp only [hbStepCheck, Bool.and_eq_true, decide_eq_true_eq] at hStep
  have hfid3 : fid = 3 := hStep.1.1
  subst hfid3
  have hAnyEq : spec.pushAny3 = some (cid, q.get cid) := hStep.1.2
  let q' := q.set cid (q.get cid + 1)
  have hcs' : CausalSat spec q' := hb_causal_step hcs (hb_base_vc_le hcs hStep.2)
  have hrdUnch : ∀ f, hbRdOf spec f q' = hbRdOf spec f q := fun f =>
    hb_retired_unch (hb_pop_not_mem hc f hkS fun _ he => by rw [hop] at he; cases he)
  have hwrUnch : ∀ f, hbWrOf spec f q' = hbWrOf spec f q := fun f =>
    congrArg (spec.initWr f + ·)
      (hb_retired_unch (hb_push_not_mem hc f hkS fun _ he => by rw [hop] at he; cases he))
  have ha := hc.any3Chk
  simp only [hbCheckPushAny3, hAnyEq, Bool.and_eq_true, decide_eq_true_eq] at ha
  have hwr3Full : hbWrOf spec 3 q = spec.totalWr 3 := by
    have hcnt := retiredCount_eq_len_of_last hc.vcMono hleS hcs (hc.pushCh 3) fun loc hgl => by
      have hp := ha.1.2; rw [hgl] at hp
      exact hbPrec_implies_retired hc.vcMono hleS hcs hp (Nat.le_refl _)
    simp only [hbWrOf, hcnt, hc.fifoWrLen 3]
  have hrd3Full : hbRdOf spec 3 q = spec.totalRd 3 := by
    have hcnt := retiredCount_eq_len_of_last hc.vcMono hleS hcs (hc.popCh 3) fun loc hgl => by
      have hp := ha.2; rw [hgl] at hp
      exact hbPrec_implies_retired hc.vcMono hleS hcs hp (Nat.le_refl _)
    simp only [hbRdOf, hcnt, hc.fifoRdLen 3]
  have hNotDone : ¬ hbAny3Done spec q := by simp [hbAny3Done, hAnyEq]
  have hDoneAfter : hbAny3Done spec q' := by simp [hbAny3Done, hAnyEq, q', Vec4.get_set_same]
  have hWin3 := hwin3.elim (fun h => absurd h.1 hNotDone) (fun h => h.2)
  have hEmpty3 : (sh.fifos.get 3).entries = [] :=
    (fifoWindow_empty hWin3 (by have := ha.1.1.2; omega)).1
  intro hw val
  refine ⟨hcs', fun f hf3 => ?_, .inl ⟨hDoneAfter, ?_, ?_, ?_⟩, hb_ev_unch_all hc hkS hev
    (fun _ he => by rw [hop] at he; cases he) (fun _ he => by rw [hop] at he; cases he)⟩
  · rw [Vec4.get_set_of_ne _ (Ne.symm hf3), hrdUnch, hwrUnch]; exact hwin012 f hf3
  · rw [hrdUnch, hrd3Full]
  · rw [hwrUnch, hwr3Full]
  · rw [Vec4.get_set_same]; simp [BioFifo.push, hw, hEmpty3]

private theorem hbEpoch_inv_step_pop {spec : HBSpec} (hc : HBChecks spec)
    (streams : FifoId → List (BitVec 32))
    (hLen : ∀ fid, spec.totalWr fid ≤ (streams fid).length)
    {q : Vec4 Nat} {sh : BioSharedState} {cid : CoreId} {fid : FifoId} {slot : Nat}
    (hkS : q.get cid < (spec.ops cid).length)
    (hleS : ∀ c, q.get c ≤ (spec.ops c).length)
    (hop : (spec.ops cid)[q.get cid]'hkS = .pop fid slot)
    (hinv : HBInv spec streams q sh) :
    CommOpStepOk (SymOp.toBioIoOp streams (.pop fid slot)) cid q (spec.ops 0).length sh
      (HBInv spec streams (q.set cid (q.get cid + 1))) := by
  rcases hinv with ⟨hcs, hwin012, hwin3, hev⟩
  have hStep := hc.stepChk cid (q.get cid) hkS
  rw [hop] at hStep
  simp only [hbStepCheck, Bool.and_eq_true, decide_eq_true_eq] at hStep
  let q' := q.set cid (q.get cid + 1)
  have hslotLt : slot < spec.totalRd fid := hStep.1.1
  have hTr := hc.fifoRdLen fid
  have hmLt : slot < (spec.popLoc fid).length := by omega
  have hlocAt : (spec.popLoc fid)[slot]'hmLt = (cid, q.get cid) := by
    have h1 := hc.popT fid slot hmLt
    rw [hStep.1.2] at h1
    exact Option.some.inj h1.symm
  have hrdEq : hbRdOf spec fid q = slot :=
    hbChain_count_at hc.vcMono hleS hcs (hc.popCh fid) hmLt (by rw [hlocAt])
  have hna := hb_any3_ne_of_op hc hkS (by rw [hop]; intro h; cases h)
  have hWinFid : FifoWindow (streams fid) (hbRdOf spec fid q) (hbWrOf spec fid q)
      (sh.fifos.get fid) := by
    by_cases hf3 : fid = 3
    · subst hf3
      rcases hwin3 with ⟨_, hrd3, _, _⟩ | ⟨_, hw3⟩
      · exfalso; omega
      · exact hw3
    · exact hwin012 fid hf3
  intro hr
  obtain ⟨hrdLt, _, hEnt, hPopWin⟩ := fifoWindow_pop hWinFid hr
  have hBaseLe : Vec4Le (hbVcAt spec cid (q.get cid + 1)) q' := by
    have hstep2 := hStep.2
    by_cases hinit : slot < spec.initWr fid
    · simp only [hinit, ↓reduceIte] at hstep2
      exact hb_base_vc_le hcs hstep2
    · simp only [hinit, ↓reduceIte] at hstep2
      have hTw := hc.fifoWrLen fid
      have hRdLeWr := hc.fifoRdLeWr fid
      have hpLt : slot - spec.initWr fid < (spec.pushLoc fid).length := by omega
      rw [hc.pushT fid (slot - spec.initWr fid) hpLt] at hstep2
      let pLoc := (spec.pushLoc fid)[slot - spec.initWr fid]'hpLt
      have hPre := hbChain_prefix hc.vcMono hleS hcs (hc.pushCh fid) (slot - spec.initWr fid) hpLt
      have hIdxLt : slot - spec.initWr fid < retiredCount (spec.pushLoc fid) q := by
        simp only [hbWrOf] at hrdLt; omega
      have hRetP : pLoc.2 < q.get pLoc.1 := by
        have htr : decide (slot - spec.initWr fid < retiredCount (spec.pushLoc fid) q) = true :=
          decide_eq_true hIdxLt
        rw [htr, decide_eq_true_eq] at hPre
        exact hPre
      have hVcP : Vec4Le (hbVcAt spec pLoc.1 (pLoc.2 + 1)) q :=
        vec4Le_trans (vc_mono_le (hc.vcMono pLoc.1) (by omega) (hleS pLoc.1)) (hcs pLoc.1)
      exact vec4Le_trans ((vec4LeB_iff _ _).mp hstep2) fun c => by
        by_cases hcc : c = cid
        · subst hcc; rw [Vec4.get_set_same, Vec4.get_set_same]; exact Nat.le_refl _
        · rw [Vec4.get_set_of_ne _ (Ne.symm hcc), Vec4.get_set_of_ne _ (Ne.symm hcc), vec4Max_get]
          exact Nat.max_le.mpr ⟨hcs cid c, hVcP c⟩
  have hcs' : CausalSat spec q' := hb_causal_step hcs hBaseLe
  have hrdInc : hbRdOf spec fid q' = hbRdOf spec fid q + 1 :=
    (hbChain_retired_count_set_succ hc.vcMono hleS hcs (hc.popCh fid)).1 hmLt hlocAt
  have hrdOther : ∀ f, f ≠ fid → hbRdOf spec f q' = hbRdOf spec f q := fun f hne =>
    hb_retired_unch (hb_pop_not_mem hc f hkS fun _ he => by
      rw [hop] at he; injection he with hfe _; exact hne hfe.symm)
  have hwrUnch : ∀ f, hbWrOf spec f q' = hbWrOf spec f q := fun f =>
    congrArg (spec.initWr f + ·)
      (hb_retired_unch (hb_push_not_mem hc f hkS fun _ he => by rw [hop] at he; cases he))
  have hSlotStream : slot < (streams fid).length :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hslotLt (hc.fifoRdLeWr fid)) (hLen fid)
  refine ⟨?_, hcs', fun f hf3 => ?_, ?_, hb_ev_unch_all hc hkS hev
    (fun _ he => by rw [hop] at he; cases he) (fun _ he => by rw [hop] at he; cases he)⟩
  · rw [list_getD_eq_getElem _ _ hSlotStream]
    have hElem : (streams fid)[hbRdOf spec fid q]'(by omega) = (streams fid)[slot]'hSlotStream := by
      congr 1
    exact ⟨_, hElem ▸ hEnt⟩
  · by_cases hff : f = fid
    · subst hff; rw [Vec4.get_set_same, hrdInc, hwrUnch]; exact hPopWin
    · rw [Vec4.get_set_of_ne _ (Ne.symm hff), hrdOther f hff, hwrUnch]; exact hwin012 f hf3
  · by_cases hf3 : fid = 3
    · subst hf3
      rw [Vec4.get_set_same, hb_any3_pres q cid hna, hrdInc, hwrUnch]
      rcases hwin3 with ⟨_, hrd3, _, _⟩ | ⟨hna3, _⟩
      · exfalso; omega
      · exact .inr ⟨hna3, hPopWin⟩
    · rw [Vec4.get_set_of_ne _ hf3, hb_any3_pres q cid hna,
        hrdOther 3 (Ne.symm hf3), hwrUnch]
      exact hwin3

private theorem hbEpoch_inv_step_ev {spec : HBSpec} (hc : HBChecks spec)
    (streams : FifoId → List (BitVec 32))
    {q : Vec4 Nat} {sh : BioSharedState} {cid : CoreId}
    (hkS : q.get cid < (spec.ops cid).length)
    (hleS : ∀ c, q.get c ≤ (spec.ops c).length)
    (hinv : HBInv spec streams q sh)
    (hNotFifo : (∀ f s, (spec.ops cid)[q.get cid]'hkS ≠ .push f s) ∧
      (∀ f, (spec.ops cid)[q.get cid]'hkS ≠ .pushAny f) ∧
      (∀ f s, (spec.ops cid)[q.get cid]'hkS ≠ .pop f s)) :
    CommOpStepOk (SymOp.toBioIoOp streams ((spec.ops cid)[q.get cid]'hkS))
      cid q (spec.ops 0).length sh (HBInv spec streams (q.set cid (q.get cid + 1))) := by
  rcases hinv with ⟨hcs, hwin012, hwin3, hev⟩
  have hStep := hc.stepChk cid (q.get cid) hkS
  let q' := q.set cid (q.get cid + 1)
  have hleS' : ∀ c, q'.get c ≤ (spec.ops c).length := by
    intro c
    by_cases hcc : c = cid
    · subst hcc; rw [Vec4.get_set_same]; omega
    · rw [Vec4.get_set_of_ne _ (Ne.symm hcc)]; exact hleS c
  have ⟨hf012, hf3⟩ := hb_fifo_unch_all hc hkS hwin012 hwin3
    hNotFifo.1 hNotFifo.2.2 (hNotFifo.2.1 3)
  cases hop : (spec.ops cid)[q.get cid]'hkS with
  | push _ _ => exact absurd hop (hNotFifo.1 _ _)
  | pushAny _ => exact absurd hop (hNotFifo.2.1 _)
  | pop _ _ => exact absurd hop (hNotFifo.2.2 _ _)
  | evSet bits =>
    rw [hop] at hStep
    simp only [hbStepCheck, Bool.and_eq_true, List.all_eq_true] at hStep
    have hcs' : CausalSat spec q' := hb_causal_step hcs (hb_base_vc_le hcs hStep.2)
    refine ⟨hcs', hf012, hf3, fun i hi => ?_⟩
    dsimp only [SymOp.toBioIoOp]
    rw [evBits_or_getLsbD, hev i hi, bitsMask24_getLsbD]
    by_cases hi9 : i < 10
    · simp only [hi9, ↓reduceDIte]
      let b : Fin 10 := ⟨i, hi9⟩
      by_cases hmem : b ∈ bits
      · have hInSet : (cid, q.get cid) ∈ spec.evSetLoc b := by
          simpa using hStep.1 b hmem
        rw [decide_eq_true ⟨b, hmem, rfl⟩, Bool.or_true,
          hb_evBit_flipSet hc b hleS hcs hcs' hleS' hInSet]
      · have hNoEx : ¬ ∃ x ∈ bits, x.val = i := fun ⟨x, hx, hxv⟩ =>
          hmem (by have : x = b := Fin.ext hxv; rwa [← this])
        rw [decide_eq_false hNoEx, Bool.or_false]
        have hNotCon : bits.contains b = false := by
          simp [hmem]
        simp only [hbEvBitOf]
        rw [hb_retired_unch (hb_evSet_not_mem hc b hkS fun bits' he => by
            rw [hop] at he; injection he with hbe; rwa [← hbe]),
          hb_retired_unch (hb_evClr_not_mem hc b hkS fun he => by rw [hop] at he; cases he)]
    · simp only [hi9, ↓reduceDIte]
      have hNoEx : ¬ ∃ x ∈ bits, x.val = i := fun ⟨x, _, hxv⟩ => by omega
      simp [hNoEx]
  | evClr b =>
    rw [hop] at hStep
    simp only [hbStepCheck, Bool.and_eq_true] at hStep
    have hcs' : CausalSat spec q' := hb_causal_step hcs (hb_base_vc_le hcs hStep.2)
    refine ⟨hcs', hf012, hf3, fun i hi => ?_⟩
    dsimp only [SymOp.toBioIoOp]
    rw [evBits_and_not_getLsbD _ _ hi, hev i hi]
    have hsh : ((1#24 : BitVec 24) <<< b.val).getLsbD i = decide (b.val = i) := by
      have hb1 := bitsMask24_getLsbD [b] i
      have hm1 : bitsMask24 [b] = (1#24 : BitVec 24) <<< b.val := by simp [bitsMask24]
      rw [hm1] at hb1
      simpa using hb1
    rw [hsh]
    by_cases heqi : b.val = i
    · subst heqi
      have hInClr : (cid, q.get cid) ∈ spec.evClrLoc b := by simpa using hStep.1
      simp only [b.isLt, ↓reduceDIte, decide_true, Bool.not_true, Bool.and_false]
      exact (hb_evBit_flipClr hc b hleS hcs hcs' hleS' hInClr).symm
    · simp only [heqi, decide_false, Bool.not_false, Bool.and_true]
      split
      · rename_i hi9
        simp only [hbEvBitOf]
        rw [hb_retired_unch (hb_evSet_not_mem hc _ hkS fun _ he => by rw [hop] at he; cases he),
          hb_retired_unch (hb_evClr_not_mem hc _ hkS fun he => by
            rw [hop] at he; injection he with hbe; exact heqi (congrArg Fin.val hbe))]
      · rfl
  | evWait b m =>
    rw [hop] at hStep
    dsimp only [SymOp.toBioIoOp]
    intro hnz
    have hb24 : b.val < 24 := by omega
    have hbt := (evBit_and_aggregatedEvents_ne_zero sh hb24).mp hnz
    rw [hev b.val hb24] at hbt
    simp only [b.isLt, ↓reduceDIte, hbEvBitOf, decide_eq_true_eq] at hbt
    have hbEta : (⟨b.val, b.isLt⟩ : Fin 10) = b := Fin.eta b b.isLt
    rw [hbEta] at hbt
    unfold hbStepCheck at hStep
    dsimp only at hStep
    cases hSetM : (spec.evSetLoc b)[m]? with
    | none => rw [hSetM] at hStep; cases hStep
    | some setLoc =>
      cases hClrM : (spec.evClrLoc b)[m]? with
      | none => rw [hSetM, hClrM] at hStep; cases hStep
      | some clrLoc =>
        rw [hSetM, hClrM] at hStep
        simp only [Bool.and_eq_true] at hStep
        have hmLtS : m < (spec.evSetLoc b).length := Classical.byContradiction fun hge => by
          rw [List.getElem?_eq_none (by omega)] at hSetM; cases hSetM
        have hSetAt : (spec.evSetLoc b)[m]'hmLtS = setLoc := by
          rw [List.getElem?_eq_getElem hmLtS] at hSetM; exact Option.some.inj hSetM
        let alt := listInterleave (spec.evSetLoc b) (spec.evClrLoc b)
        have ⟨hs, hcl⟩ := listInterleave_prefix_counts (spec.evSetLoc b) (spec.evClrLoc b)
          (hc.evLen b) (fun loc => decide (loc.2 < q.get loc.1))
          (hbChain_prefix hc.vcMono hleS hcs (hc.evCh b))
        change retiredCount (spec.evSetLoc b) q = (retiredCount alt q + 1) / 2 at hs
        change retiredCount (spec.evClrLoc b) q = retiredCount alt q / 2 at hcl
        have hmLeClr : m ≤ retiredCount (spec.evClrLoc b) q := by
          cases m with
          | zero => exact Nat.zero_le _
          | succ m' =>
            have hm'LtC : m' < (spec.evClrLoc b).length := by have := hc.evLen b; omega
            have hprev := hStep.1.1
            dsimp only at hprev
            rw [List.getElem?_eq_getElem hm'LtC] at hprev
            have hRetPrev := hbPrec_implies_retired hc.vcMono hleS hcs hprev (Nat.le_refl _)
            have h2mLt : 2 * m' + 1 < alt.length := by
              rw [listInterleave_length _ _ (hc.evLen b)]; omega
            have hPre := hbChain_prefix hc.vcMono hleS hcs (hc.evCh b) (2 * m' + 1) h2mLt
            change decide ((alt[2 * m' + 1]'h2mLt).2 < q.get (alt[2 * m' + 1]'h2mLt).1) =
              decide (2 * m' + 1 < retiredCount alt q) at hPre
            rw [listInterleave_getElem_odd _ _ (hc.evLen b) hm'LtC,
              decide_eq_true (by omega), eq_comm, decide_eq_true_eq] at hPre
            omega
        have h2mLt : 2 * m < alt.length := by rw [listInterleave_length _ _ (hc.evLen b)]; omega
        have h2mLtCnt : 2 * m < retiredCount alt q := by omega
        have hPreS := hbChain_prefix hc.vcMono hleS hcs (hc.evCh b) (2 * m) h2mLt
        change decide ((alt[2 * m]'h2mLt).2 < q.get (alt[2 * m]'h2mLt).1) =
          decide (2 * m < retiredCount alt q) at hPreS
        rw [listInterleave_getElem_even _ _ (hc.evLen b) hmLtS, hSetAt,
          decide_eq_true h2mLtCnt, decide_eq_true_eq] at hPreS
        have hVcS : Vec4Le (hbVcAt spec setLoc.1 (setLoc.2 + 1)) q :=
          vec4Le_trans (vc_mono_le (hc.vcMono setLoc.1) (by omega) (hleS setLoc.1)) (hcs setLoc.1)
        have hcs' : CausalSat spec q' := hb_causal_step hcs
          (vec4Le_trans ((vec4LeB_iff _ _).mp hStep.2) fun c => by
            by_cases hcc : c = cid
            · subst hcc; rw [Vec4.get_set_same, Vec4.get_set_same]; exact Nat.le_refl _
            · rw [Vec4.get_set_of_ne _ (Ne.symm hcc), Vec4.get_set_of_ne _ (Ne.symm hcc),
                vec4Max_get]
              exact Nat.max_le.mpr ⟨hcs cid c, hVcS c⟩)
        exact ⟨hcs', hf012, hf3, hb_ev_unch_all hc hkS hev
          (fun _ he => by rw [hop] at he; cases he) (fun _ he => by rw [hop] at he; cases he)⟩
  | halt =>
    rw [hop] at hStep
    simp only [hbStepCheck, Bool.and_eq_true, decide_eq_true_eq] at hStep
    have hcs' : CausalSat spec q' := hb_causal_step hcs (hb_base_vc_le hcs hStep.2)
    dsimp only [SymOp.toBioIoOp, CommOpStepOk]
    refine ⟨hStep.1.1, ?_, hcs', hf012, hf3, hb_ev_unch_all hc hkS hev
      (fun _ he => by rw [hop] at he; cases he) (fun _ he => by rw [hop] at he; cases he)⟩
    have hc0 := hStep.1.1
    subst hc0
    exact hStep.1.2

private theorem hbEpoch_inv_step {spec : HBSpec} (hc : HBChecks spec)
    (streams : FifoId → List (BitVec 32))
    (hLen : ∀ fid, spec.totalWr fid ≤ (streams fid).length)
    (q : Vec4 Nat) (sh : BioSharedState) (cid : CoreId)
    (hk : q.get cid < ((spec.ops cid).map (SymOp.toBioIoOp streams)).length)
    (hle : ∀ c, q.get c ≤ ((spec.ops c).map (SymOp.toBioIoOp streams)).length)
    (hinv : HBInv spec streams q sh) :
    CommOpStepOk (((spec.ops cid).map (SymOp.toBioIoOp streams))[q.get cid]'hk)
      cid q ((spec.ops 0).map (SymOp.toBioIoOp streams)).length sh
      (HBInv spec streams (q.set cid (q.get cid + 1))) := by
  have hkS : q.get cid < (spec.ops cid).length := by simpa [List.length_map] using hk
  have hleS : ∀ c, q.get c ≤ (spec.ops c).length := fun c => by simpa [List.length_map] using hle c
  simp only [List.getElem_map, List.length_map]
  cases hop : (spec.ops cid)[q.get cid]'hkS with
  | push fid slot => exact hbEpoch_inv_step_push hc streams hLen hkS hleS hop hinv
  | pushAny fid => exact hbEpoch_inv_step_pushAny hc streams hkS hleS hop hinv
  | pop fid slot => exact hbEpoch_inv_step_pop hc streams hLen hkS hleS hop hinv
  | evSet _ | evClr _ | evWait _ _ | halt =>
    rw [← hop]
    exact hbEpoch_inv_step_ev hc streams hkS hleS hinv
      ⟨fun _ _ h => (by rw [hop] at h; cases h),
       fun _ h => (by rw [hop] at h; cases h),
       fun _ _ h => (by rw [hop] at h; cases h)⟩

private theorem hbEpoch_inv_done {spec : HBSpec} (hc : HBChecks spec)
    (streams : FifoId → List (BitVec 32))
    (sh : BioSharedState)
    (hinv : HBInv spec streams
      ⟨((spec.ops 0).map (SymOp.toBioIoOp streams)).length,
       ((spec.ops 1).map (SymOp.toBioIoOp streams)).length,
       ((spec.ops 2).map (SymOp.toBioIoOp streams)).length,
       ((spec.ops 3).map (SymOp.toBioIoOp streams)).length⟩ sh) :
    HBPost spec streams sh := by
  rcases hinv with ⟨_, hwin012, hwin3, hev⟩
  let qEnd : Vec4 Nat := ⟨((spec.ops 0).map (SymOp.toBioIoOp streams)).length,
    ((spec.ops 1).map (SymOp.toBioIoOp streams)).length,
    ((spec.ops 2).map (SymOp.toBioIoOp streams)).length,
    ((spec.ops 3).map (SymOp.toBioIoOp streams)).length⟩
  have hqEndGet : ∀ c : CoreId, qEnd.get c = (spec.ops c).length := fun c => by
    rcases c with ⟨n, hn⟩
    match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => simp [qEnd, Vec4.get]
  have hRetAll : ∀ locs : List (CoreId × Nat),
      (∀ loc ∈ locs, loc.2 < (spec.ops loc.1).length) →
      retiredCount locs qEnd = locs.length := by
    intro locs hall
    unfold retiredCount
    have hflt : locs.filter (fun loc => decide (loc.2 < qEnd.get loc.1)) = locs := by
      rw [List.filter_eq_self]
      intro loc hmem
      rw [hqEndGet loc.1]
      exact decide_eq_true (hall loc hmem)
    rw [hflt]
  have hPushAll : ∀ fid, hbWrOf spec fid qEnd = spec.totalWr fid := fun fid => by
    have h1 := hRetAll (spec.pushLoc fid) fun loc hmem => by
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hmem
      exact (hbChainOk_adj (hc.pushCh fid)).1 m hm
    simp only [hbWrOf, h1, hc.fifoWrLen fid]
  have hPopAll : ∀ fid, hbRdOf spec fid qEnd = spec.totalRd fid := fun fid => by
    have h1 := hRetAll (spec.popLoc fid) fun loc hmem => by
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hmem
      exact (hbChainOk_adj (hc.popCh fid)).1 m hm
    simp only [hbRdOf, h1, hc.fifoRdLen fid]
  refine ⟨fun fid hf3 => ?_, ?_, ?_⟩
  · have hw := (hwin012 fid hf3).2.2
    rwa [hPushAll fid, hPopAll fid] at hw
  · cases ha : spec.pushAny3 with
    | none =>
      rcases hwin3 with ⟨hd, _⟩ | ⟨_, hw3⟩
      · simp [hbAny3Done, ha] at hd
      · have h1 := hw3.2.2; rwa [hPushAll 3, hPopAll 3] at h1
    | some p =>
      rcases p with ⟨cA, iA⟩
      have hchkA := hc.any3Chk
      simp only [hbCheckPushAny3, ha, Bool.and_eq_true, decide_eq_true_eq] at hchkA
      have hd : hbAny3Done spec qEnd := by
        simp only [hbAny3Done, ha, hqEndGet cA]; exact hchkA.1.1.1.1
      rcases hwin3 with ⟨_, _, _, hlen1⟩ | ⟨hnd, _⟩
      · exact hlen1
      · exact absurd hd hnd
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [hev i hi, BitVec.getLsbD_zero]
    split
    · rename_i hi9
      let b : Fin 10 := ⟨i, hi9⟩
      have hSAll : retiredCount (spec.evSetLoc b) qEnd = (spec.evSetLoc b).length := by
        refine hRetAll _ fun loc hmem => ?_
        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hmem
        have h2mLt : 2 * m < (listInterleave (spec.evSetLoc b) (spec.evClrLoc b)).length := by
          rw [listInterleave_length _ _ (hc.evLen b)]; omega
        have h1 := (hbChainOk_adj (hc.evCh b)).1 (2 * m) h2mLt
        rwa [listInterleave_getElem_even _ _ (hc.evLen b) hm] at h1
      have hCAll : retiredCount (spec.evClrLoc b) qEnd = (spec.evClrLoc b).length := by
        refine hRetAll _ fun loc hmem => ?_
        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hmem
        have h2mLt : 2 * m + 1 < (listInterleave (spec.evSetLoc b) (spec.evClrLoc b)).length := by
          rw [listInterleave_length _ _ (hc.evLen b), hc.evLen b]; omega
        have h1 := (hbChainOk_adj (hc.evCh b)).1 (2 * m + 1) h2mLt
        rwa [listInterleave_getElem_odd _ _ (hc.evLen b) hm] at h1
      change hbEvBitOf spec b qEnd = false
      simp only [hbEvBitOf, hSAll, hCAll, hc.evLen b, Nat.lt_irrefl, decide_false]
    · rfl

private theorem hbEpoch_barrier_blocks {spec : HBSpec} (hc : HBChecks spec)
    (streams : FifoId → List (BitVec 32))
    (q : Vec4 Nat) (sh : BioSharedState) (cid : CoreId) (op : BioIoOp)
    (hle : ∀ c, q.get c ≤ ((spec.ops c).map (SymOp.toBioIoOp streams)).length)
    (heq : q.get cid = ((spec.ops cid).map (SymOp.toBioIoOp streams)).length)
    (hex : ∃ c, q.get c < ((spec.ops c).map (SymOp.toBioIoOp streams)).length)
    (hinv : HBInv spec streams q sh) (hnb : HBNextBlocked spec cid op) :
    CommOpBlocked op sh := by
  rcases hinv with ⟨hcs, hwin012, hwin3, hev⟩
  have hleS : ∀ c, q.get c ≤ (spec.ops c).length := fun c => by simpa [List.length_map] using hle c
  have heqS : q.get cid = (spec.ops cid).length := by simpa [List.length_map] using heq
  have hBar := hc.barChk cid
  unfold HBNextBlocked at hnb
  unfold hbCheckBarrier at hBar
  cases hb : spec.barrier cid with
  | none => rw [hb] at hnb; exact hnb.elim
  | last =>
    rw [hb] at hBar
    simp only [vec4EqB_iff] at hBar
    rcases hex with ⟨c, hlt⟩
    have hltS : q.get c < (spec.ops c).length := by simpa [List.length_map] using hlt
    have hvc := hcs cid c
    rw [heqS, hBar] at hvc
    exfalso
    rcases c with ⟨n, hn⟩
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ => exact Nat.not_lt.mpr hvc hltS
  | pop fid =>
    rw [hb] at hnb hBar
    rcases hnb with ⟨v, rfl⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hBar
    have hwrF : hbWrOf spec fid q = spec.totalWr fid := by
      have hcnt := retiredCount_eq_len_of_last hc.vcMono hleS hcs (hc.pushCh fid)
        fun loc hgl => by
          have hp := hBar.1.2; rw [hgl] at hp
          exact hbPrec_implies_retired hc.vcMono hleS hcs hp (by dsimp only; omega)
      simp only [hbWrOf, hcnt, hc.fifoWrLen fid]
    have hrdF : hbRdOf spec fid q = spec.totalRd fid := by
      have hcnt := retiredCount_eq_len_of_last hc.vcMono hleS hcs (hc.popCh fid)
        fun loc hgl => by
          have hp := hBar.2; rw [hgl] at hp
          exact hbPrec_implies_retired hc.vcMono hleS hcs hp (by dsimp only; omega)
      simp only [hbRdOf, hcnt, hc.fifoRdLen fid]
    have hWin : FifoWindow (streams fid) (hbRdOf spec fid q) (hbWrOf spec fid q)
        (sh.fifos.get fid) := by
      by_cases hf3 : fid = 3
      · subst hf3
        have hna : spec.pushAny3 = none := by simpa using hBar.1.1.2
        rcases hwin3 with ⟨hd, _⟩ | ⟨_, hw3⟩
        · simp [hbAny3Done, hna] at hd
        · exact hw3
      · exact hwin012 fid hf3
    have hEqRW := hBar.1.1.1
    exact (fifoWindow_empty hWin (by omega)).2
  | evWait b =>
    rw [hb] at hnb hBar
    subst hnb
    dsimp only at hBar
    let alt := listInterleave (spec.evSetLoc b) (spec.evClrLoc b)
    have hAltFull : retiredCount alt q = alt.length := by
      refine retiredCount_eq_len_of_last hc.vcMono hleS hcs (hc.evCh b) fun loc hgl => ?_
      rw [listInterleave_getLast? _ _ (hc.evLen b)] at hgl
      rw [hgl] at hBar
      exact hbPrec_implies_retired hc.vcMono hleS hcs hBar (by dsimp only; omega)
    have ⟨hs, hcl⟩ := listInterleave_prefix_counts (spec.evSetLoc b) (spec.evClrLoc b)
      (hc.evLen b) (fun loc => decide (loc.2 < q.get loc.1))
      (hbChain_prefix hc.vcMono hleS hcs (hc.evCh b))
    change retiredCount (spec.evSetLoc b) q = (retiredCount alt q + 1) / 2 at hs
    change retiredCount (spec.evClrLoc b) q = retiredCount alt q / 2 at hcl
    have hAltLen : alt.length = 2 * (spec.evSetLoc b).length :=
      listInterleave_length _ _ (hc.evLen b)
    have hEvFalse : sh.eventBits.getLsbD b.val = false := by
      rw [hev b.val (by omega)]
      simp only [b.isLt, ↓reduceDIte, hbEvBitOf, hs, hcl, hAltFull, hAltLen,
        decide_eq_false_iff_not]
      omega
    dsimp only [CommOpBlocked]
    exact Classical.byContradiction fun hne => by
      have hbt := (evBit_and_aggregatedEvents_ne_zero sh (by omega : b.val < 24)).mp hne
      rw [hEvFalse] at hbt
      cases hbt

private theorem hbEpoch_en_at {spec : HBSpec} (hc : HBChecks spec)
    (streams : FifoId → List (BitVec 32))
    {cid : CoreId} {rest : List CoreId} {st : HBSimState}
    (hchk : hbCheckSchedAux spec (cid :: rest) st = true)
    (hleS : ∀ c, st.q.get c ≤ (spec.ops c).length)
    (hcsSt : CausalSat spec st.q)
    (hrdS : ∀ f, st.rd.get f = hbRdOf spec f st.q)
    (hwrS : ∀ f, st.wr.get f = hbWrOf spec f st.q)
    (hevS : ∀ i, i < 24 → st.ev.getLsbD i =
      if hi : i < 10 then hbEvBitOf spec ⟨i, hi⟩ st.q else false)
    {q : Vec4 Nat} (hleQ : ∀ c, q.get c ≤ (spec.ops c).length)
    (hleStQ : Vec4Le st.q q) (hEqCid : q.get cid = st.q.get cid)
    (hkQ : q.get cid < ((spec.ops cid).map (SymOp.toBioIoOp streams)).length)
    (sh : BioSharedState) (hinv : HBInv spec streams q sh) :
    CommOpEnabled (((spec.ops cid).map (SymOp.toBioIoOp streams))[q.get cid]'hkQ) sh := by
  rcases hinv with ⟨hcsQ, hwin012Q, hwin3Q, hevQ⟩
  simp only [hbCheckSchedAux, Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hkS : st.q.get cid < (spec.ops cid).length := hchk.1
  have hchk2 := hchk.2
  rw [hc.opsT cid (st.q.get cid) hkS] at hchk2
  have hStepC := hc.stepChk cid (st.q.get cid) hkS
  have hOpQ : ((spec.ops cid).map (SymOp.toBioIoOp streams))[q.get cid]'hkQ =
      SymOp.toBioIoOp streams ((spec.ops cid)[st.q.get cid]'hkS) := by
    simp only [List.getElem_map]
    congr 2
  rw [hOpQ]
  cases hop : (spec.ops cid)[st.q.get cid]'hkS with
  | push fid slot =>
    rw [hop] at hchk2 hStepC
    simp only [hbStepCheck, Bool.and_eq_true, decide_eq_true_eq] at hchk2 hStepC
    have hTw := hc.fifoWrLen fid
    have hmLt : slot - spec.initWr fid < (spec.pushLoc fid).length := by omega
    have hlocAt : (spec.pushLoc fid)[slot - spec.initWr fid]'hmLt = (cid, st.q.get cid) := by
      have h1 := hc.pushT fid (slot - spec.initWr fid) hmLt
      rw [hStepC.1.2] at h1; exact Option.some.inj h1.symm
    have hwrQ : hbWrOf spec fid q = slot := by
      have hcnt := hbChain_count_at hc.vcMono hleQ hcsQ (hc.pushCh fid) hmLt
        (by rw [hlocAt, hEqCid])
      simp only [hbWrOf, hcnt]; omega
    have hwrSt : hbWrOf spec fid st.q = slot := by
      have hcnt := hbChain_count_at hc.vcMono hleS hcsSt (hc.pushCh fid) hmLt (by rw [hlocAt])
      simp only [hbWrOf, hcnt]; omega
    have hrdLe : hbRdOf spec fid st.q ≤ hbRdOf spec fid q := retiredCount_mono _ hleStQ
    have hltDepth : hbWrOf spec fid q - hbRdOf spec fid q < bioFifoDepth := by
      have h1 := hchk2.1; rw [hwrS fid, hrdS fid] at h1; omega
    dsimp only [SymOp.toBioIoOp, CommOpEnabled]
    by_cases hf3 : fid = 3
    · subst hf3
      rcases hwin3Q with ⟨_, _, hwr3, _⟩ | ⟨_, hw3⟩
      · exfalso; omega
      · exact fifoWindow_writable_of_lt hw3 hltDepth
    · exact fifoWindow_writable_of_lt (hwin012Q fid hf3) hltDepth
  | pushAny fid =>
    rw [hop] at hStepC
    simp only [hbStepCheck, Bool.and_eq_true, decide_eq_true_eq] at hStepC
    have hfid3 : fid = 3 := hStepC.1.1
    subst hfid3
    have hAnyEq : spec.pushAny3 = some (cid, st.q.get cid) := hStepC.1.2
    have ha := hc.any3Chk
    simp only [hbCheckPushAny3, hAnyEq, Bool.and_eq_true, decide_eq_true_eq] at ha
    have hwr3Full : hbWrOf spec 3 q = spec.totalWr 3 := by
      have hcnt := retiredCount_eq_len_of_last hc.vcMono hleQ hcsQ (hc.pushCh 3) fun loc hgl => by
        have hp := ha.1.2; rw [hgl] at hp
        exact hbPrec_implies_retired hc.vcMono hleQ hcsQ hp (by dsimp only; omega)
      simp only [hbWrOf, hcnt, hc.fifoWrLen 3]
    have hrd3Full : hbRdOf spec 3 q = spec.totalRd 3 := by
      have hcnt := retiredCount_eq_len_of_last hc.vcMono hleQ hcsQ (hc.popCh 3) fun loc hgl => by
        have hp := ha.2; rw [hgl] at hp
        exact hbPrec_implies_retired hc.vcMono hleQ hcsQ hp (by dsimp only; omega)
      simp only [hbRdOf, hcnt, hc.fifoRdLen 3]
    have hNotDone : ¬ hbAny3Done spec q := by simp [hbAny3Done, hAnyEq, hEqCid]
    have hWin3 := hwin3Q.elim (fun h => absurd h.1 hNotDone) (fun h => h.2)
    dsimp only [SymOp.toBioIoOp, CommOpEnabled]
    exact fifoWindow_writable_of_lt hWin3
      (by have := ha.1.1.2; change hbWrOf spec 3 q - hbRdOf spec 3 q < 9; omega)
  | pop fid slot =>
    rw [hop] at hchk2 hStepC
    simp only [hbStepCheck, Bool.and_eq_true, decide_eq_true_eq] at hchk2 hStepC
    have hTr := hc.fifoRdLen fid
    have hmLt : slot < (spec.popLoc fid).length := by omega
    have hlocAt : (spec.popLoc fid)[slot]'hmLt = (cid, st.q.get cid) := by
      have h1 := hc.popT fid slot hmLt
      rw [hStepC.1.2] at h1; exact Option.some.inj h1.symm
    have hrdQ : hbRdOf spec fid q = slot :=
      hbChain_count_at hc.vcMono hleQ hcsQ (hc.popCh fid) hmLt (by rw [hlocAt, hEqCid])
    have hrdSt : hbRdOf spec fid st.q = slot :=
      hbChain_count_at hc.vcMono hleS hcsSt (hc.popCh fid) hmLt (by rw [hlocAt])
    have hwrLe : hbWrOf spec fid st.q ≤ hbWrOf spec fid q := by
      simp only [hbWrOf]; have := retiredCount_mono (spec.pushLoc fid) hleStQ; omega
    have hltRW : hbRdOf spec fid q < hbWrOf spec fid q := by
      have h1 := hchk2.1; rw [hrdS fid, hwrS fid] at h1; omega
    dsimp only [SymOp.toBioIoOp, CommOpEnabled]
    by_cases hf3 : fid = 3
    · subst hf3
      rcases hwin3Q with ⟨_, hrd3, _, _⟩ | ⟨_, hw3⟩
      · exfalso; omega
      · exact fifoWindow_readable_of_lt hw3 hltRW
    · exact fifoWindow_readable_of_lt (hwin012Q fid hf3) hltRW
  | evWait b m =>
    rw [hop] at hchk2 hStepC
    simp only [Bool.and_eq_true] at hchk2
    have hb24 : b.val < 24 := by omega
    have hbtSt := hchk2.1
    rw [hevS b.val hb24] at hbtSt
    simp only [b.isLt, ↓reduceDIte, hbEvBitOf, decide_eq_true_eq] at hbtSt
    have hbEta : (⟨b.val, b.isLt⟩ : Fin 10) = b := Fin.eta b b.isLt
    rw [hbEta] at hbtSt
    unfold hbStepCheck at hStepC
    dsimp only at hStepC
    cases hSetM : (spec.evSetLoc b)[m]? with
    | none => rw [hSetM] at hStepC; cases hStepC
    | some setLoc =>
      cases hClrM : (spec.evClrLoc b)[m]? with
      | none => rw [hSetM, hClrM] at hStepC; cases hStepC
      | some clrLoc =>
        rw [hSetM, hClrM] at hStepC
        simp only [Bool.and_eq_true] at hStepC
        have hmLtC : m < (spec.evClrLoc b).length := Classical.byContradiction fun hge => by
          rw [List.getElem?_eq_none (by omega)] at hClrM; cases hClrM
        have hClrAt : (spec.evClrLoc b)[m]'hmLtC = clrLoc := by
          rw [List.getElem?_eq_getElem hmLtC] at hClrM; exact Option.some.inj hClrM
        let alt := listInterleave (spec.evSetLoc b) (spec.evClrLoc b)
        have hmLeClrSt : m ≤ retiredCount (spec.evClrLoc b) st.q := by
          cases m with
          | zero => exact Nat.zero_le _
          | succ m' =>
            have hm'LtC : m' < (spec.evClrLoc b).length := by omega
            have hprev := hStepC.1.1
            dsimp only at hprev
            rw [List.getElem?_eq_getElem hm'LtC] at hprev
            have hRetPrev := hbPrec_implies_retired hc.vcMono hleS hcsSt hprev (Nat.le_refl _)
            have h2mLt : 2 * m' + 1 < alt.length := by
              rw [listInterleave_length _ _ (hc.evLen b), hc.evLen b]; omega
            have hPre := hbChain_prefix hc.vcMono hleS hcsSt (hc.evCh b) (2 * m' + 1) h2mLt
            change decide ((alt[2 * m' + 1]'h2mLt).2 < st.q.get (alt[2 * m' + 1]'h2mLt).1) =
              decide (2 * m' + 1 < retiredCount alt st.q) at hPre
            rw [listInterleave_getElem_odd _ _ (hc.evLen b) hm'LtC,
              decide_eq_true (by omega), eq_comm, decide_eq_true_eq] at hPre
            have ⟨_, hcl⟩ := listInterleave_prefix_counts (spec.evSetLoc b) (spec.evClrLoc b)
              (hc.evLen b) (fun loc => decide (loc.2 < st.q.get loc.1))
              (hbChain_prefix hc.vcMono hleS hcsSt (hc.evCh b))
            change retiredCount (spec.evClrLoc b) st.q = retiredCount alt st.q / 2 at hcl
            omega
        have hClrQLe : retiredCount (spec.evClrLoc b) q ≤ m := by
          have hNotRetClr : ¬ clrLoc.2 < q.get clrLoc.1 := fun hret => by
            have h1 := hbPrec_implies_retired hc.vcMono hleQ hcsQ hStepC.1.2 (by omega)
            dsimp only at h1
            omega
          have h2mLt : 2 * m + 1 < alt.length := by
            rw [listInterleave_length _ _ (hc.evLen b), hc.evLen b]; omega
          have hPre := hbChain_prefix hc.vcMono hleQ hcsQ (hc.evCh b) (2 * m + 1) h2mLt
          change decide ((alt[2 * m + 1]'h2mLt).2 < q.get (alt[2 * m + 1]'h2mLt).1) =
            decide (2 * m + 1 < retiredCount alt q) at hPre
          rw [listInterleave_getElem_odd _ _ (hc.evLen b) hmLtC, hClrAt,
            decide_eq_false hNotRetClr, eq_comm, decide_eq_false_iff_not] at hPre
          have ⟨_, hcl⟩ := listInterleave_prefix_counts (spec.evSetLoc b) (spec.evClrLoc b)
            (hc.evLen b) (fun loc => decide (loc.2 < q.get loc.1))
            (hbChain_prefix hc.vcMono hleQ hcsQ (hc.evCh b))
          change retiredCount (spec.evClrLoc b) q = retiredCount alt q / 2 at hcl
          omega
        have hSetMono := retiredCount_mono (spec.evSetLoc b) hleStQ
        have hEvTrue : sh.eventBits.getLsbD b.val = true := by
          rw [hevQ b.val hb24]
          simp only [b.isLt, ↓reduceDIte, hbEvBitOf, hbEta, decide_eq_true_eq]
          omega
        dsimp only [SymOp.toBioIoOp, CommOpEnabled]
        exact (evBit_and_aggregatedEvents_ne_zero sh hb24).mpr hEvTrue
  | evSet _ | evClr _ | halt =>
    exact trivial

private theorem hbEpoch_sim_all {spec : HBSpec} (hc : HBChecks spec)
    (streams : FifoId → List (BitVec 32))
    (hLen : ∀ fid, spec.totalWr fid ≤ (streams fid).length)
    (s : List CoreId) (st : HBSimState)
    (hchk : hbCheckSchedAux spec s st = true)
    (hleS : ∀ c, st.q.get c ≤ (spec.ops c).length)
    (hexSh : ∃ sh, HBInv spec streams st.q sh)
    (hrdS : ∀ f, st.rd.get f = hbRdOf spec f st.q)
    (hwrS : ∀ f, st.wr.get f = hbWrOf spec f st.q)
    (hevS : ∀ i, i < 24 → st.ev.getLsbD i =
      if hi : i < 10 then hbEvBitOf spec ⟨i, hi⟩ st.q else false)
    (hanyS : st.any3 = true ↔ hbAny3Done spec st.q) :
    let ops : CoreId → List BioIoOp := fun c => (spec.ops c).map (SymOp.toBioIoOp streams)
    CommSchedUnblocked ops (HBInv spec streams) s st.q ∧
    schedProgress s st.q = epochEndVec ops ∧
    (∀ q, (∀ c, q.get c ≤ (spec.ops c).length) → Vec4Le st.q q →
      (∃ c, q.get c < (spec.ops c).length) →
      ∃ (cid : CoreId) (hk : q.get cid < (ops cid).length),
        ∀ sh, HBInv spec streams q sh → CommOpEnabled ((ops cid)[q.get cid]'hk) sh) := by
  induction s generalizing st with
  | nil =>
    simp only [hbCheckSchedAux, vec4EqB_iff] at hchk
    refine ⟨trivial, ?_, fun q _ hle ⟨c, hlt⟩ => ?_⟩
    · simp only [schedProgress, hchk, epochEndVec, List.length_map]
    · exfalso
      have h1 := hle c
      rw [hchk] at h1
      rcases c with ⟨n, hn⟩
      match n, hn with
      | 0, _ | 1, _ | 2, _ | 3, _ => exact Nat.not_lt.mpr h1 hlt
  | cons cid rest ih =>
    rcases hexSh with ⟨sh0, hinv0⟩
    have hchk0 := hchk
    simp only [hbCheckSchedAux, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hkS : st.q.get cid < (spec.ops cid).length := hchk.1
    have hchk2 := hchk.2
    rw [hc.opsT cid (st.q.get cid) hkS] at hchk2
    have hkOps : st.q.get cid < ((spec.ops cid).map (SymOp.toBioIoOp streams)).length := by
      simpa [List.length_map] using hkS
    have hEnAt := fun (q : Vec4 Nat) hleQ hleStQ hEqCid hkQ sh hinv =>
      hbEpoch_en_at hc streams hchk0 hleS hinv0.1 hrdS hwrS hevS
        (q := q) hleQ hleStQ hEqCid hkQ sh hinv
    have hGuard0 : ∀ sh, HBInv spec streams st.q sh →
        match ((spec.ops cid).map (SymOp.toBioIoOp streams))[st.q.get cid]'hkOps with
        | .fifoPush fid _ | .fifoPushAny fid => (sh.fifos.get fid).writable = true
        | .fifoPop fid _ => (sh.fifos.get fid).readable = true
        | .evWait mask => (mask &&& sh.aggregatedEvents) ≠ 0#32
        | _ => True := fun sh hi => by
      have h1 := hEnAt st.q hleS (fun _ => Nat.le_refl _) rfl hkOps sh hi
      cases h : ((spec.ops cid).map (SymOp.toBioIoOp streams))[st.q.get cid]'hkOps <;>
        simp only [CommOpEnabled, h] at h1 ⊢ <;> exact h1
    have hStep0 := hbEpoch_inv_step hc streams hLen st.q sh0 cid hkOps
      (fun c => by simpa [List.length_map] using hleS c) hinv0
    have hEn0 := hEnAt st.q hleS (fun _ => Nat.le_refl _) rfl hkOps sh0 hinv0
    simp only [List.getElem_map] at hStep0 hEn0
    have hleS' : ∀ c, (st.q.set cid (st.q.get cid + 1)).get c ≤ (spec.ops c).length := by
      intro c
      by_cases hcc : c = cid
      · subst hcc; rw [Vec4.get_set_same]; omega
      · rw [Vec4.get_set_of_ne _ (Ne.symm hcc)]; exact hleS c
    have hEv0Eq : sh0.eventBits = st.ev := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [hinv0.2.2.2 i hi, hevS i hi]
    have hStepC := hc.stepChk cid (st.q.get cid) hkS
    let opsM : CoreId → List BioIoOp := fun c => (spec.ops c).map (SymOp.toBioIoOp streams)
    let qNext := st.q.set cid (st.q.get cid + 1)
    have hrdSame : (∀ f s, (spec.ops cid)[st.q.get cid]'hkS ≠ .pop f s) →
        ∀ f, st.rd.get f = hbRdOf spec f qNext := fun hne f =>
      (hrdS f).trans (hb_retired_unch (hb_pop_not_mem hc f hkS (hne f))).symm
    have hwrSame : (∀ f s, (spec.ops cid)[st.q.get cid]'hkS ≠ .push f s) →
        ∀ f, st.wr.get f = hbWrOf spec f qNext := fun hne f =>
      (hwrS f).trans
        (congrArg (spec.initWr f + ·)
          (hb_retired_unch (hb_push_not_mem hc f hkS (hne f))).symm)
    have hanySame : ((spec.ops cid)[st.q.get cid]'hkS ≠ .pushAny 3) →
        (st.any3 = true ↔ hbAny3Done spec qNext) := fun hne => by
      dsimp only [qNext]
      rw [hb_any3_pres st.q cid (hb_any3_ne_of_op hc hkS hne)]
      exact hanyS
    have hNoFifoStep := fun {sh1 : BioSharedState}
        (hchk' : hbCheckSchedAux spec rest { st with q := qNext, ev := sh1.eventBits } = true)
        (hinv1 : HBInv spec streams qNext sh1)
        (hnpop : ∀ f s, (spec.ops cid)[st.q.get cid]'hkS ≠ .pop f s)
        (hnpush : ∀ f s, (spec.ops cid)[st.q.get cid]'hkS ≠ .push f s)
        (hnany : (spec.ops cid)[st.q.get cid]'hkS ≠ .pushAny 3) =>
      ih _ hchk' hleS' ⟨_, hinv1⟩ (hrdSame hnpop) (hwrSame hnpush)
        (fun i hi => hinv1.2.2.2 i hi) (hanySame hnany)
    have hRec : CommSchedUnblocked opsM (HBInv spec streams) rest qNext ∧
        schedProgress rest qNext = epochEndVec opsM ∧
        (∀ q, (∀ c, q.get c ≤ (spec.ops c).length) → Vec4Le qNext q →
          (∃ c, q.get c < (spec.ops c).length) →
          ∃ (cid' : CoreId) (hk : q.get cid' < (opsM cid').length),
            ∀ sh, HBInv spec streams q sh →
              CommOpEnabled ((opsM cid')[q.get cid']'hk) sh) := by
      cases hop : (spec.ops cid)[st.q.get cid]'hkS with
      | push fid slot =>
        rw [hop] at hchk2 hStep0 hEn0 hStepC
        simp only [hbStepCheck, Bool.and_eq_true, decide_eq_true_eq] at hchk2 hStepC
        have hinv1 := hStep0 hEn0
        have hTw := hc.fifoWrLen fid
        have hmLt : slot - spec.initWr fid < (spec.pushLoc fid).length := by omega
        have hlocAt : (spec.pushLoc fid)[slot - spec.initWr fid]'hmLt = (cid, st.q.get cid) := by
          have h1 := hc.pushT fid (slot - spec.initWr fid) hmLt
          rw [hStepC.1.2] at h1; exact Option.some.inj h1.symm
        exact ih _ hchk2.2 hleS' ⟨_, hinv1⟩
          (hrdSame fun _ _ he => by rw [hop] at he; cases he)
          (fun f => by
            dsimp only
            by_cases hf : f = fid
            · subst hf
              rw [Vec4.get_set_same, hwrS f]
              have hinc := (hbChain_retired_count_set_succ hc.vcMono hleS hinv0.1
                (hc.pushCh f)).1 hmLt hlocAt
              simp only [hbWrOf, hinc]; omega
            · rw [Vec4.get_set_of_ne _ (Ne.symm hf), hwrS f]
              exact congrArg (spec.initWr f + ·)
                (hb_retired_unch (hb_push_not_mem hc f hkS fun _ he => by
                  rw [hop] at he; injection he with hfe _; exact hf hfe.symm)).symm)
          (fun i hi => by dsimp only; rw [← hEv0Eq]; exact hinv1.2.2.2 i hi)
          (hanySame fun he => by rw [hop] at he; cases he)
      | pushAny fid =>
        rw [hop] at hchk2 hStep0 hEn0 hStepC
        simp only [hbStepCheck, Bool.and_eq_true, decide_eq_true_eq] at hStepC
        have hfid3 : fid = 3 := hStepC.1.1
        subst hfid3
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk2
        have hinv1 := hStep0 hEn0 0#32
        exact ih _ hchk2.2 hleS' ⟨_, hinv1⟩
          (hrdSame fun _ _ he => by rw [hop] at he; cases he)
          (hwrSame fun _ _ he => by rw [hop] at he; cases he)
          (fun i hi => by dsimp only; rw [← hEv0Eq]; exact hinv1.2.2.2 i hi)
          (by dsimp only; simp [hbAny3Done, hStepC.1.2, Vec4.get_set_same])
      | pop fid slot =>
        rw [hop] at hchk2 hStep0 hEn0 hStepC
        simp only [hbStepCheck, Bool.and_eq_true, decide_eq_true_eq] at hchk2 hStepC
        have hinv1 := (hStep0 hEn0).2
        have hTr := hc.fifoRdLen fid
        have hmLt : slot < (spec.popLoc fid).length := by omega
        have hlocAt : (spec.popLoc fid)[slot]'hmLt = (cid, st.q.get cid) := by
          have h1 := hc.popT fid slot hmLt
          rw [hStepC.1.2] at h1; exact Option.some.inj h1.symm
        exact ih _ hchk2.2 hleS' ⟨_, hinv1⟩
          (fun f => by
            dsimp only
            by_cases hf : f = fid
            · subst hf
              rw [Vec4.get_set_same, hrdS f]
              exact ((hbChain_retired_count_set_succ hc.vcMono hleS hinv0.1
                (hc.popCh f)).1 hmLt hlocAt).symm
            · rw [Vec4.get_set_of_ne _ (Ne.symm hf), hrdS f]
              exact (hb_retired_unch (hb_pop_not_mem hc f hkS fun _ he => by
                rw [hop] at he; injection he with hfe _; exact hf hfe.symm)).symm)
          (hwrSame fun _ _ he => by rw [hop] at he; cases he)
          (fun i hi => by dsimp only; rw [← hEv0Eq]; exact hinv1.2.2.2 i hi)
          (hanySame fun he => by rw [hop] at he; cases he)
      | evSet bits =>
        rw [hop] at hchk2 hStep0; rw [← hEv0Eq] at hchk2
        exact hNoFifoStep hchk2 (sh1 := { sh0 with eventBits := sh0.eventBits ||| bitsMask24 bits })
          hStep0 (fun _ _ he => by rw [hop] at he; cases he)
          (fun _ _ he => by rw [hop] at he; cases he) (fun he => by rw [hop] at he; cases he)
      | evClr b =>
        rw [hop] at hchk2 hStep0; rw [← hEv0Eq] at hchk2
        exact hNoFifoStep hchk2
          (sh1 := { sh0 with eventBits := sh0.eventBits &&& ~~~(1#24 <<< b.val) })
          hStep0 (fun _ _ he => by rw [hop] at he; cases he)
          (fun _ _ he => by rw [hop] at he; cases he) (fun he => by rw [hop] at he; cases he)
      | evWait b m =>
        rw [hop] at hchk2 hStep0 hEn0; simp only [Bool.and_eq_true] at hchk2; rw [← hEv0Eq] at hchk2
        exact hNoFifoStep hchk2.2 (hStep0 hEn0)
          (fun _ _ he => by rw [hop] at he; cases he)
          (fun _ _ he => by rw [hop] at he; cases he) (fun he => by rw [hop] at he; cases he)
      | halt =>
        rw [hop] at hchk2 hStep0; rw [← hEv0Eq] at hchk2
        exact hNoFifoStep hchk2 hStep0.2.2
          (fun _ _ he => by rw [hop] at he; cases he)
          (fun _ _ he => by rw [hop] at he; cases he) (fun he => by rw [hop] at he; cases he)
    refine ⟨⟨hkOps, hGuard0, hRec.1⟩, hRec.2.1, fun q hleQ hleStQ hexQ => ?_⟩
    by_cases hEq : q.get cid = st.q.get cid
    · have hkQ : q.get cid < ((spec.ops cid).map (SymOp.toBioIoOp streams)).length := by
        rw [hEq]; exact hkOps
      exact ⟨cid, hkQ, hEnAt q hleQ hleStQ hEq hkQ⟩
    · have hleNext : Vec4Le (st.q.set cid (st.q.get cid + 1)) q := by
        intro c
        by_cases hcc : c = cid
        · subst hcc; rw [Vec4.get_set_same]; have := hleStQ c; omega
        · rw [Vec4.get_set_of_ne _ (Ne.symm hcc)]; exact hleStQ c
      exact hRec.2.2 q hleQ hleNext hexQ

public section

/-- **Main Soundness Theorem (`hbEpoch_of_check`):**
From a single decidable check `hbCheck spec = true`, constructs a verified `KahnEpoch` (including
arbitrary-interleaving safety, barrier blocking, complete schedule, and `CoreFair` progress) for
ANY concrete word streams `streams` with `∀ fid, spec.totalWr fid ≤ (streams fid).length`. -/
noncomputable def hbEpoch_of_check (spec : HBSpec)
    (streams : FifoId → List (BitVec 32))
    (hChk : hbCheck spec = true)
    (hLen : ∀ fid : FifoId, spec.totalWr fid ≤ (streams fid).length) : KahnEpoch :=
  have hc := hbChecks_of_check hChk
  have hrc0 : ∀ locs, retiredCount locs ⟨0, 0, 0, 0⟩ = 0 := by
    intro locs
    unfold retiredCount
    have hnil : locs.filter (fun loc => decide (loc.2 < (⟨0, 0, 0, 0⟩ : Vec4 Nat).get loc.1)) =
        [] := by
      rw [List.filter_eq_nil_iff]
      intro loc _
      rcases loc with ⟨⟨n, hn⟩, i⟩
      match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => simp [Vec4.get]
    rw [hnil]
    rfl
  let shInit : BioSharedState :=
    { ({} : BioSharedState) with
      fifos := ⟨{ entries := (streams 0).take (spec.initWr 0) },
        { entries := (streams 1).take (spec.initWr 1) },
        { entries := (streams 2).take (spec.initWr 2) },
        { entries := (streams 3).take (spec.initWr 3) }⟩
      eventBits := 0#24 }
  have hPreInit : HBPre spec streams shInit := by
    refine ⟨fun fid => ?_, rfl⟩
    rcases fid with ⟨n, hn⟩
    match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  have hSim0 := hbEpoch_sim_all hc streams hLen spec.sched
    ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩,
     ⟨spec.initWr 0, spec.initWr 1, spec.initWr 2, spec.initWr 3⟩, 0#24, false⟩
    hc.schedChk
    (fun c => by
      rcases c with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => exact Nat.zero_le _)
    ⟨shInit, hbEpoch_inv_init hc streams hLen shInit hPreInit⟩
    (fun f => by
      rw [show hbRdOf spec f ⟨0, 0, 0, 0⟩ = 0 from hrc0 _]
      rcases f with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl)
    (fun f => by
      simp only [hbWrOf, hrc0, Nat.add_zero]
      rcases f with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl)
    (fun i _ => by rw [BitVec.getLsbD_zero]; split <;> simp [hbEvBitOf, hrc0])
    (by
      simp only [Bool.false_eq_true, false_iff]
      unfold hbAny3Done
      cases spec.pushAny3 with
      | none => exact id
      | some p =>
        rcases p with ⟨⟨n, hn⟩, i⟩
        match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => simp [Vec4.get])
  { ops := fun c => (spec.ops c).map (SymOp.toBioIoOp streams)
    pre := HBPre spec streams
    post := HBPost spec streams
    inv := HBInv spec streams
    inv_eq := fun q sh₁ sh₂ ⟨hf, he⟩ ⟨h1, h2, h3, h4⟩ =>
      ⟨h1, fun fid hne => by simpa [hf] using h2 fid hne, by simpa [hf] using h3,
       fun i hi => by simpa [he] using h4 i hi⟩
    inv_init := hbEpoch_inv_init hc streams hLen
    inv_step := hbEpoch_inv_step hc streams hLen
    inv_done := hbEpoch_inv_done hc streams
    nextBlocked := HBNextBlocked spec
    barrier_blocks := fun q sh cid op hle heq hex hinv hnb =>
      hbEpoch_barrier_blocks hc streams q sh cid op hle heq hex hinv hnb
    sched := spec.sched
    sched_unblocked := hSim0.1
    sched_complete := hSim0.2.1
    progress := fun q hle hex =>
      hSim0.2.2 q (fun c => by simpa [List.length_map] using hle c)
        (fun c => by
          rcases c with ⟨n, hn⟩
          match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => exact Nat.zero_le _)
        (by rcases hex with ⟨c, hlt⟩; exact ⟨c, by simpa [List.length_map] using hlt⟩) }
theorem hbEpoch_ops (spec : HBSpec) (streams : FifoId → List (BitVec 32))
    (hChk : hbCheck spec = true) (hLen : ∀ fid, spec.totalWr fid ≤ (streams fid).length)
    (c : CoreId) :
    (hbEpoch_of_check spec streams hChk hLen).ops c =
      (spec.ops c).map (SymOp.toBioIoOp streams) := by
  unfold hbEpoch_of_check; rfl
theorem hbEpoch_pre (spec : HBSpec) (streams : FifoId → List (BitVec 32))
    (hChk : hbCheck spec = true) (hLen : ∀ fid, spec.totalWr fid ≤ (streams fid).length) :
    (hbEpoch_of_check spec streams hChk hLen).pre = HBPre spec streams := by
  unfold hbEpoch_of_check; rfl
theorem hbEpoch_post (spec : HBSpec) (streams : FifoId → List (BitVec 32))
    (hChk : hbCheck spec = true) (hLen : ∀ fid, spec.totalWr fid ≤ (streams fid).length) :
    (hbEpoch_of_check spec streams hChk hLen).post = HBPost spec streams := by
  unfold hbEpoch_of_check; rfl
theorem hbEpoch_nextBlocked (spec : HBSpec) (streams : FifoId → List (BitVec 32))
    (hChk : hbCheck spec = true) (hLen : ∀ fid, spec.totalWr fid ≤ (streams fid).length) :
    (hbEpoch_of_check spec streams hChk hLen).nextBlocked = HBNextBlocked spec := by
  unfold hbEpoch_of_check; rfl
theorem hbEpoch_post_of_c0_done (spec : HBSpec) (streams : FifoId → List (BitVec 32))
    (hChk : hbCheck spec = true) (hLen : ∀ fid, spec.totalWr fid ≤ (streams fid).length)
    (hDom : ∀ c : CoreId, (hbVcAt spec 0 (spec.ops 0).length).get c = (spec.ops c).length)
    {q : Vec4 Nat} {sh : BioSharedState} (hle : ∀ c, q.get c ≤ (spec.ops c).length)
    (hq0 : q.get 0 = (spec.ops 0).length)
    (hinv : (hbEpoch_of_check spec streams hChk hLen).inv q sh) : HBPost spec streams sh := by
  unfold hbEpoch_of_check at hinv
  have hvc := hinv.1 0
  rw [hq0] at hvc
  have heq : q = ⟨((spec.ops 0).map (SymOp.toBioIoOp streams)).length,
      ((spec.ops 1).map (SymOp.toBioIoOp streams)).length,
      ((spec.ops 2).map (SymOp.toBioIoOp streams)).length,
      ((spec.ops 3).map (SymOp.toBioIoOp streams)).length⟩ := by
    rcases q with ⟨q0, q1, q2, q3⟩
    simp only [List.length_map]
    congr 1
    · exact Nat.le_antisymm (hle 1) (hDom 1 ▸ hvc 1)
    · exact Nat.le_antisymm (hle 2) (hDom 2 ▸ hvc 2)
    · exact Nat.le_antisymm (hle 3) (hDom 3 ▸ hvc 3)
  exact hbEpoch_inv_done (hbChecks_of_check hChk) streams sh (heq ▸ hinv)
end
end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio
