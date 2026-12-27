/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.HBEpoch

/-!
# Concrete Verified 4-Core Ed25519 Phase-A Kahn Epochs (`Ed25519_4Bio.KahnEpochs`)

Defines the 5 symbolic 4-core communication epochs of `ed25519_4bio` Phase A, certifies ALL 5
under full arbitrary interleaving via `HBEpoch.hbCheck` (`by decide`), and provides concrete
`KahnEpoch` constructors and sequential composition helpers:
1. `ep1Spec`: Phase 1 scalar forward + Phase 2a `j = 21` comb init (`InitSh r -> ShQuiet`),
2. `epLoDblSpec`: `madd_lo` + `pt_dbl` (`ShQuiet -> ShQuiet`, reused 21 times),
3. `epHiSpec`: `madd_hi` (`ShQuiet -> ShQuiet`, reused 21 times),
4. `epLoFinalSpec`: final `j = 0 madd_lo` (`ShQuiet -> ShQuiet`),
5. `epPhase45Spec`: Phase 4 setup + 19 SafeGCD rounds + Round 20 + Phase 5 + `halt`
   (`ShQuiet -> FIFO2 = encR ∧ FIFO3.length = 1`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

@[expose] public section

/-! ## 1. Reusable `SymOp` Pattern Combinators & Limb-7-First Rotation -/

/-- Rotate an 8-word field element to limb-7-first order `[w7, w0, w1, w2, w3, w4, w5, w6]`. -/
def rot7 (ws : List (BitVec 32)) : List (BitVec 32) :=
  match ws with
  | [w0, w1, w2, w3, w4, w5, w6, w7] => [w7, w0, w1, w2, w3, w4, w5, w6]
  | _ => []

theorem rot7_length {ws : List (BitVec 32)} (h : ws.length = 8) : (rot7 ws).length = 8 := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ |
    ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> try cases h
  rfl

/-- `n` consecutive symbolic pushes to `fid` starting at stream slot `s`. -/
def symRangePush (fid : FifoId) (s n : Nat) : List SymOp :=
  (List.range n).map fun i => .push fid (s + i)

/-- `n` consecutive symbolic pops from `fid` starting at stream slot `s`. -/
def symRangePop (fid : FifoId) (s n : Nat) : List SymOp :=
  (List.range n).map fun i => .pop fid (s + i)

/-- `n` alternating `(push pushFid, pop popFid)` pairs starting at slots `(ps, rs)`. -/
def symSwap (pushFid popFid : FifoId) (ps rs n : Nat) : List SymOp :=
  ((List.range n).map fun i => [.push pushFid (ps + i), .pop popFid (rs + i)]).flatten

/-- Symbolic wait + clear on event bit `b` at round `m`. -/
def symEvWC (b : Fin 10) (m : Nat) : List SymOp :=
  [.evWait b m, .evClr b]

/-- Quiescent 4-core barrier state: all 4 FIFOs empty and all 24 event bits cleared. -/
def ShQuiet (sh : BioSharedState) : Prop :=
  (∀ fid : FifoId, (sh.fifos.get fid).entries = []) ∧ sh.eventBits = 0#24

/-- Initial 4-core state after host preloads `rWords` into FIFO 0. -/
def ShInitScalar (rWords : List (BitVec 32)) (sh : BioSharedState) : Prop :=
  (sh.fifos.get 0).entries = rWords ∧
  (sh.fifos.get 1).entries = [] ∧
  (sh.fifos.get 2).entries = [] ∧
  (sh.fifos.get 3).entries = [] ∧
  sh.eventBits = 0#24

/-- Final 4-core output state at halt: `FIFO2 = encR`, `FIFO3.length = 1`. -/
def ShDoneOut (encR : List (BitVec 32)) (sh : BioSharedState) : Prop :=
  (sh.fifos.get 2).entries = encR ∧
  (sh.fifos.get 3).entries.length = 1 ∧
  sh.eventBits = 0#24

/-! ## 2. The 5 Symbolic 4-Core Epochs & Decidable Happens-Before Certificates -/

/-- Epoch 1 (`ep1Spec`): Phase 1 scalar forward + Phase 2a `j = 21` init (`Init -> ShQuiet`). -/
def ep1Ops : CoreId → List SymOp
  | ⟨0, _⟩ =>
    symRangePop 0 0 8 ++ symRangePush 2 0 8 ++ symEvWC 6 0 ++ [.pop 0 8] ++
    symSwap 1 0 1 9 8 ++ symRangePush 2 8 8 ++ [.evSet [0]]
  | ⟨1, _⟩ =>
    symEvWC 7 0 ++ [.pop 1 0] ++ symSwap 0 1 9 1 8 ++ symRangePush 3 0 8
  | ⟨2, _⟩ =>
    symRangePop 2 0 8 ++ [.push 0 8, .push 1 0, .evSet [6, 7]] ++ symEvWC 2 0
  | ⟨3, _⟩ =>
    symEvWC 0 0 ++ symRangePop 2 8 8 ++ symRangePop 3 0 8 ++ [.evSet [2]]

def ep1Spec : HBSpec :=
  mkHBSpec ep1Ops
    (fun f => if f = 0 then 8 else 0)
    (fun c => match c.val with
      | 0 => .evWait 6 | 1 => .evWait 7 | 2 => .last | _ => .evWait 9)

/-- Epoch 2 (`epLoDblSpec`): `madd_lo` + `pt_dbl` (`ShQuiet -> ShQuiet`, reused 21×). -/
def epLoDblOps : CoreId → List SymOp
  | ⟨0, _⟩ =>
    symEvWC 6 0 ++ [.pop 0 0] ++ symSwap 1 0 1 1 8 ++ symSwap 1 0 9 9 8 ++
    symEvWC 2 0 ++ symRangePop 2 8 8 ++ [.evSet [4]] ++
    symRangePush 2 16 8 ++ [.evSet [0]] ++ symSwap 1 0 17 17 8 ++
    [.push 2 24] ++ ((List.range 7).map fun i => [.push 1 (25 + i), .push 2 (25 + i)]).flatten ++
    [.push 1 32] ++ symRangePop 0 25 8 ++ symEvWC 2 1 ++ symRangePop 1 33 8 ++ [.evSet [4]]
  | ⟨1, _⟩ =>
    symEvWC 7 0 ++ [.pop 1 0] ++ symSwap 0 1 1 1 8 ++ symSwap 0 1 9 9 8 ++
    symEvWC 8 0 ++ symRangePop 3 1 8 ++ [.evSet [5]] ++
    symRangePush 3 9 8 ++ [.evSet [1]] ++ symSwap 0 1 17 17 8 ++
    symRangePop 1 25 8 ++ [.evSet [2]] ++ symRangePush 3 17 8
  | ⟨2, _⟩ =>
    [.push 0 0, .push 1 0, .push 3 0, .evSet [6, 7, 9]] ++ symRangePop 2 0 8 ++
    symRangePush 2 8 8 ++ [.evSet [2]] ++ symRangePush 3 1 8 ++ [.evSet [8]] ++
    symEvWC 4 0 ++ symEvWC 5 0 ++
    symEvWC 3 0 ++ [.pop 2 24] ++
    ((List.range 7).map fun i => [.pop 2 (25 + i), .push 0 (25 + i)]).flatten ++
    [.push 0 32] ++ symEvWC 4 1
  | ⟨3, _⟩ =>
    symEvWC 9 0 ++ [.pop 3 0] ++ symRangePush 2 0 8 ++
    symEvWC 0 0 ++ symEvWC 1 0 ++
    ((List.range 8).map fun i => [.pop 2 (16 + i), .pop 3 (9 + i)]).flatten ++
    [.evSet [3], .pop 3 17] ++
    ((List.range 7).map fun i => [.pop 3 (18 + i), .push 1 (33 + i)]).flatten ++
    [.push 1 40]

def epLoDblSpec : HBSpec :=
  mkHBSpec epLoDblOps (fun _ => 0)
    (fun c => match c.val with
      | 0 => .evWait 6 | 1 => .evWait 7 | 2 => .last | _ => .evWait 9)

/-- Epoch 3 (`epHiSpec`): `madd_hi` (`h = 1`, `ShQuiet -> ShQuiet`, reused 21×). -/
def epHiOps : CoreId → List SymOp
  | ⟨0, _⟩ =>
    symEvWC 6 0 ++ [.pop 0 0] ++ symSwap 1 0 1 1 8 ++ symSwap 1 0 9 9 8 ++
    symRangePush 0 17 8 ++ [.evSet [0]] ++ symEvWC 2 0 ++ symRangePop 2 8 8 ++ [.evSet [4]]
  | ⟨1, _⟩ =>
    symEvWC 7 0 ++ [.pop 1 0] ++ symSwap 0 1 1 1 8 ++ symSwap 0 1 9 9 8 ++
    symRangePush 1 17 8 ++ [.evSet [1]] ++ symEvWC 8 0 ++ symRangePop 3 1 8 ++ [.evSet [5]]
  | ⟨2, _⟩ =>
    [.push 0 0, .push 1 0, .push 3 0, .evSet [6, 7, 9]] ++ symRangePop 2 0 8 ++
    symRangePush 2 8 8 ++ [.evSet [2]] ++ symRangePush 3 1 8 ++ [.evSet [8]] ++
    symEvWC 4 0 ++ symEvWC 5 0 ++ symEvWC 3 0
  | ⟨3, _⟩ =>
    symEvWC 9 0 ++ [.pop 3 0] ++ symRangePush 2 0 8 ++ symEvWC 0 0 ++ symRangePop 0 17 8 ++
    symEvWC 1 0 ++ symRangePop 1 17 8 ++ [.evSet [3]]

def epHiSpec : HBSpec :=
  mkHBSpec epHiOps (fun _ => 0)
    (fun c => match c.val with
      | 0 => .evWait 6 | 1 => .evWait 7 | 2 => .last | _ => .evWait 9)

/-- Epoch 4 (`epLoFinalSpec`): `j = 0 madd_lo` (`ShQuiet -> ShQuiet`, barriers for Phase 4). -/
def epLoFinalOps : CoreId → List SymOp
  | ⟨0, _⟩ =>
    symEvWC 6 0 ++ [.pop 0 0] ++ symSwap 1 0 1 1 8 ++ symSwap 1 0 9 9 8 ++
    symEvWC 2 0 ++ symRangePop 2 8 8 ++ [.evSet [4]]
  | ⟨1, _⟩ =>
    symEvWC 7 0 ++ [.pop 1 0] ++ symSwap 0 1 1 1 8 ++ symSwap 0 1 9 9 8 ++
    symEvWC 8 0 ++ symRangePop 3 1 8 ++ [.evSet [5]]
  | ⟨2, _⟩ =>
    [.push 0 0, .push 1 0, .push 3 0, .evSet [6, 7, 9]] ++ symRangePop 2 0 8 ++
    symRangePush 2 8 8 ++ [.evSet [2]] ++ symRangePush 3 1 8 ++ [.evSet [8]] ++
    symEvWC 4 0 ++ symEvWC 5 0
  | ⟨3, _⟩ =>
    symEvWC 9 0 ++ [.pop 3 0] ++ symRangePush 2 0 8

def epLoFinalSpec : HBSpec :=
  mkHBSpec epLoFinalOps (fun _ => 0)
    (fun c => match c.val with
      | 0 => .pop 0 | 1 => .pop 1 | 2 => .last | _ => .evWait 3)

/-- Epoch 5 (`epPhase45Spec`): Phase 4 setup + 19 SafeGCD rounds + Round 20 + Phase 5 + `halt`. -/
def epPhase45Ops : CoreId → List SymOp
  | ⟨0, _⟩ =>
    symRangePop 0 0 8 ++
    ((List.range 19).map fun k =>
      [.evSet [4], .pop 0 (8 + 10 * k), .pop 0 (9 + 10 * k)] ++
      symRangePush 1 (10 + 10 * k) 8 ++ symRangePop 0 (10 + 10 * k) 8).flatten ++
    [.evSet [4], .pop 0 198, .pop 0 199] ++ symRangePush 2 38 8 ++
    symRangePop 0 200 8 ++ symRangePush 2 46 8 ++ symEvWC 2 0 ++ [.halt]
  | ⟨1, _⟩ =>
    ((List.range 8).map fun i => [.pop 1 i, .push 0 i]).flatten ++
    ((List.range 19).map fun k =>
      [.pop 1 (8 + 10 * k), .pop 1 (9 + 10 * k)] ++
      symRangePop 1 (10 + 10 * k) 8 ++ symRangePush 0 (10 + 10 * k) 8).flatten ++
    symRangePop 1 198 8 ++ symRangePush 3 87 8
  | ⟨2, _⟩ =>
    symRangePush 3 0 8 ++ [.evSet [3]] ++ symRangePush 1 0 8 ++
    ((List.range 19).map fun k =>
      [.push 3 (8 + 4 * k), .push 3 (9 + 4 * k)] ++ symEvWC 4 k ++
      [.push 3 (10 + 4 * k), .push 3 (11 + 4 * k),
       .push 1 (8 + 10 * k), .push 1 (9 + 10 * k),
       .push 0 (8 + 10 * k), .push 0 (9 + 10 * k),
       .pop 2 (2 * k), .pop 2 (2 * k + 1)]).flatten ++
    [.push 3 84, .push 3 85] ++ symEvWC 4 19 ++ [.push 0 198, .push 0 199] ++
    symEvWC 3 1 ++ [.pop 3 86] ++ symRangePop 2 38 8 ++
    symRangePush 0 200 8 ++ symRangePush 1 198 8 ++
    symRangePop 2 46 8 ++ symRangePop 3 87 8 ++
    symRangePush 2 54 8 ++ [.pushAny 3, .evSet [2]]
  | ⟨3, _⟩ =>
    symEvWC 3 0 ++ symRangePop 3 0 8 ++
    ((List.range 19).map fun k =>
      [.pop 3 (8 + 4 * k), .pop 3 (9 + 4 * k), .push 2 (2 * k),
       .pop 3 (10 + 4 * k), .pop 3 (11 + 4 * k), .push 2 (2 * k + 1)]).flatten ++
    [.pop 3 84, .pop 3 85, .push 3 86, .evSet [3]]

def epPhase45Spec : HBSpec :=
  mkHBSpec epPhase45Ops (fun _ => 0) (fun _ => .none)

end

/-! ## 3. Decidable Happens-Before Certificates for All 5 Epochs -/

public section

theorem mkHBSpec_ops (ops : CoreId → List SymOp) (initWr : FifoId → Nat)
    (barrier : CoreId → HBBarrier) (c : CoreId) :
    (mkHBSpec ops initWr barrier).ops c = ops c := rfl

theorem mkHBSpec_initWr (ops : CoreId → List SymOp) (initWr : FifoId → Nat)
    (barrier : CoreId → HBBarrier) (f : FifoId) :
    (mkHBSpec ops initWr barrier).initWr f = initWr f := rfl

theorem mkHBSpec_barrier (ops : CoreId → List SymOp) (initWr : FifoId → Nat)
    (barrier : CoreId → HBBarrier) (c : CoreId) :
    (mkHBSpec ops initWr barrier).barrier c = barrier c := rfl

theorem ep1Spec_ops (c : CoreId) : ep1Spec.ops c = ep1Ops c := by
  unfold ep1Spec
  exact mkHBSpec_ops ..

theorem epLoDblSpec_ops (c : CoreId) : epLoDblSpec.ops c = epLoDblOps c := by
  unfold epLoDblSpec
  exact mkHBSpec_ops ..

theorem epHiSpec_ops (c : CoreId) : epHiSpec.ops c = epHiOps c := by
  unfold epHiSpec
  exact mkHBSpec_ops ..

theorem epLoFinalSpec_ops (c : CoreId) : epLoFinalSpec.ops c = epLoFinalOps c := by
  unfold epLoFinalSpec
  exact mkHBSpec_ops ..

theorem epPhase45Spec_ops (c : CoreId) : epPhase45Spec.ops c = epPhase45Ops c := by
  unfold epPhase45Spec
  exact mkHBSpec_ops ..

theorem ep1Spec_barrier (c : CoreId) : ep1Spec.barrier c =
    (match c.val with | 0 => .evWait 6 | 1 => .evWait 7 | 2 => .last | _ => .evWait 9) := by
  unfold ep1Spec
  exact mkHBSpec_barrier ..

theorem epLoDblSpec_barrier (c : CoreId) : epLoDblSpec.barrier c =
    (match c.val with | 0 => .evWait 6 | 1 => .evWait 7 | 2 => .last | _ => .evWait 9) := by
  unfold epLoDblSpec
  exact mkHBSpec_barrier ..

theorem epHiSpec_barrier (c : CoreId) : epHiSpec.barrier c =
    (match c.val with | 0 => .evWait 6 | 1 => .evWait 7 | 2 => .last | _ => .evWait 9) := by
  unfold epHiSpec
  exact mkHBSpec_barrier ..

theorem epLoFinalSpec_barrier (c : CoreId) : epLoFinalSpec.barrier c =
    (match c.val with | 0 => .pop 0 | 1 => .pop 1 | 2 => .last | _ => .evWait 3) := by
  unfold epLoFinalSpec
  exact mkHBSpec_barrier ..

theorem ep1Spec_initWr (f : FifoId) : ep1Spec.initWr f = (if f = 0 then 8 else 0) := by
  unfold ep1Spec
  exact mkHBSpec_initWr ..

theorem epLoDblSpec_initWr (f : FifoId) : epLoDblSpec.initWr f = 0 := by
  unfold epLoDblSpec
  exact mkHBSpec_initWr ..

theorem epHiSpec_initWr (f : FifoId) : epHiSpec.initWr f = 0 := by
  unfold epHiSpec
  exact mkHBSpec_initWr ..

theorem epLoFinalSpec_initWr (f : FifoId) : epLoFinalSpec.initWr f = 0 := by
  unfold epLoFinalSpec
  exact mkHBSpec_initWr ..

theorem epPhase45Spec_initWr (f : FifoId) : epPhase45Spec.initWr f = 0 := by
  unfold epPhase45Spec
  exact mkHBSpec_initWr ..

set_option maxRecDepth 8000 in
theorem ep1Spec_hb_ok : hbCheck ep1Spec = true := by decide

set_option maxRecDepth 8000 in
theorem epLoDblSpec_hb_ok : hbCheck epLoDblSpec = true := by decide

set_option maxRecDepth 8000 in
theorem epHiSpec_hb_ok : hbCheck epHiSpec = true := by decide

set_option maxRecDepth 8000 in
theorem epLoFinalSpec_hb_ok : hbCheck epLoFinalSpec = true := by decide

set_option maxRecDepth 16000 in
theorem epPhase45Spec_hb_ok : hbCheck epPhase45Spec = true := by decide

set_option maxRecDepth 8000 in
theorem epPhase45Spec_c0_dom :
    ∀ c : CoreId, (hbVcAt epPhase45Spec 0 (epPhase45Spec.ops 0).length).get c =
      (epPhase45Spec.ops c).length := by decide

set_option maxRecDepth 16000 in
theorem ep1Spec_meta :
    ep1Spec.totalWr 0 = 17 ∧ ep1Spec.totalWr 1 = 9 ∧
    ep1Spec.totalWr 2 = 16 ∧ ep1Spec.totalWr 3 = 8 ∧
    (∀ f, ep1Spec.totalRd f = ep1Spec.totalWr f) ∧
    ep1Spec.pushAny3 = none ∧
    (∀ c : CoreId, (ep1Spec.ops c).all (fun op => op != .halt) = true) := by decide

set_option maxRecDepth 16000 in
theorem epLoDblSpec_meta :
    epLoDblSpec.totalWr 0 = 33 ∧ epLoDblSpec.totalWr 1 = 41 ∧
    epLoDblSpec.totalWr 2 = 32 ∧ epLoDblSpec.totalWr 3 = 25 ∧
    (∀ f, epLoDblSpec.totalRd f = epLoDblSpec.totalWr f) ∧
    epLoDblSpec.pushAny3 = none ∧
    (∀ c : CoreId, (epLoDblSpec.ops c).all (fun op => op != .halt) = true) := by decide

set_option maxRecDepth 16000 in
theorem epHiSpec_meta :
    epHiSpec.totalWr 0 = 25 ∧ epHiSpec.totalWr 1 = 25 ∧
    epHiSpec.totalWr 2 = 16 ∧ epHiSpec.totalWr 3 = 9 ∧
    (∀ f, epHiSpec.totalRd f = epHiSpec.totalWr f) ∧
    epHiSpec.pushAny3 = none ∧
    (∀ c : CoreId, (epHiSpec.ops c).all (fun op => op != .halt) = true) := by decide

set_option maxRecDepth 16000 in
theorem epLoFinalSpec_meta :
    epLoFinalSpec.totalWr 0 = 17 ∧ epLoFinalSpec.totalWr 1 = 17 ∧
    epLoFinalSpec.totalWr 2 = 16 ∧ epLoFinalSpec.totalWr 3 = 9 ∧
    (∀ f, epLoFinalSpec.totalRd f = epLoFinalSpec.totalWr f) ∧
    epLoFinalSpec.pushAny3 = none ∧
    (∀ c : CoreId, (epLoFinalSpec.ops c).all (fun op => op != .halt) = true) := by decide

set_option maxRecDepth 16000 in
theorem epPhase45Spec_meta :
    epPhase45Spec.totalWr 0 = 208 ∧ epPhase45Spec.totalWr 1 = 206 ∧
    epPhase45Spec.totalWr 2 = 62 ∧ epPhase45Spec.totalWr 3 = 95 ∧
    epPhase45Spec.totalRd 2 = 54 ∧
    (∀ c : CoreId, 0 < (epPhase45Spec.ops c).length) := by decide

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio
