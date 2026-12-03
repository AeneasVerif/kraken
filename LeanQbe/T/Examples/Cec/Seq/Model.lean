/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Pure-Lean Sequential Circuit Model & Register Correspondence (`Cec.Seq.Model`)

Arch-free 2-value sequential circuit model (`SeqCircuit`), multi-cycle trace semantics
(`stateAt`, `runTrace`), trace equivalence (`TraceEquiv`), and general bit-level register
correspondence (`RegCorr`) supporting 1-to-1, inverted, duplicated, constant, and unmapped
state bits plus inductive state invariants.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Seq

@[expose] public section

/-! ## 1. Bit-Vector Signal Helpers -/

/-- `n`-bit 2-valued signal vector indexed by `Fin n`. -/
abbrev Bits (n : Nat) : Type := Fin n → Bool

namespace Bits

/-- Reindex an `m`-bit signal vector to an `n`-bit signal vector along `m = n`. -/
def cast {m n : Nat} (h : m = n) (v : Bits m) : Bits n :=
  fun i => v (i.cast h.symm)

@[simp] theorem cast_rfl {n : Nat} (v : Bits n) : cast rfl v = v := rfl

@[simp] theorem cast_apply {m n : Nat} (h : m = n) (v : Bits m) (i : Fin n) :
    cast h v i = v (i.cast h.symm) := rfl

@[simp] theorem cast_cast {m n k : Nat} (h1 : m = n) (h2 : n = k) (v : Bits m) :
    cast h2 (cast h1 v) = cast (h1.trans h2) v := by
  subst h1; subst h2; rfl

theorem cast_eq_iff {m n : Nat} (h : m = n) (u : Bits m) (v : Bits n) :
    cast h u = v ↔ u = cast h.symm v := by
  subst h; rfl

/-- All-false `n`-bit vector. -/
def zero (n : Nat) : Bits n := fun _ => false

/-- Convert a `BitVec w` to `Bits w`. -/
def ofBitVec {w : Nat} (bv : BitVec w) : Bits w :=
  fun i => bv.getLsbD i.val

/-- Convert `Bits w` to `BitVec w` via little-endian bit packing. -/
def toBitVec {w : Nat} (v : Bits w) : BitVec w :=
  BitVec.ofNat w (Fin.foldr w (fun i acc => 2 * acc + if v i then 1 else 0) 0)


end Bits

/-! ## 2. Sequential Circuit Model & Trace Semantics -/

/-- Port interface of an abstract blackbox submodule (`nIn` inputs, `nOut` outputs). -/
structure BlackboxIface where
  nIn : Nat
  nOut : Nat
  deriving DecidableEq, Repr

/-- General 2-value sequential circuit with primary inputs, primary outputs, flip-flops,
initial-state predicate, combinational input/state assumption predicate, next-state and
output combinational functions, and optional blackbox port interfaces. -/
structure SeqCircuit where
  nIn : Nat
  nOut : Nat
  nReg : Nat
  initOk : Bits nReg → Prop := fun _ => True
  assume : Bits nIn → Bits nReg → Prop := fun _ _ => True
  nextState : Bits nIn → Bits nReg → Bits nReg
  outFn : Bits nIn → Bits nReg → Bits nOut
  blackboxes : List BlackboxIface := []

/-- Named input/state assumption predicate on a sequential circuit. -/
def Assume (c : SeqCircuit) (inp : Bits c.nIn) (st : Bits c.nReg) : Prop :=
  c.assume inp st

/-- Register state of `c` at cycle `t` starting from `s0` under input trace `tr`. -/
def stateAt (c : SeqCircuit) (s0 : Bits c.nReg) (tr : Nat → Bits c.nIn) :
    Nat → Bits c.nReg
  | 0 => s0
  | t + 1 => c.nextState (tr t) (stateAt c s0 tr t)

@[simp] theorem stateAt_zero (c : SeqCircuit) (s0 : Bits c.nReg) (tr : Nat → Bits c.nIn) :
    stateAt c s0 tr 0 = s0 := rfl

@[simp] theorem stateAt_succ (c : SeqCircuit) (s0 : Bits c.nReg) (tr : Nat → Bits c.nIn)
    (t : Nat) :
    stateAt c s0 tr (t + 1) = c.nextState (tr t) (stateAt c s0 tr t) := rfl

/-- Multi-cycle trace execution returning `(state, outputs)` at cycle `t`. -/
def runTrace (c : SeqCircuit) (s0 : Bits c.nReg) (tr : Nat → Bits c.nIn) (t : Nat) :
    Bits c.nReg × Bits c.nOut :=
  let st := stateAt c s0 tr t
  (st, c.outFn (tr t) st)

@[simp] theorem runTrace_fst (c : SeqCircuit) (s0 : Bits c.nReg) (tr : Nat → Bits c.nIn)
    (t : Nat) :
    (runTrace c s0 tr t).1 = stateAt c s0 tr t := rfl

@[simp] theorem runTrace_snd (c : SeqCircuit) (s0 : Bits c.nReg) (tr : Nat → Bits c.nIn)
    (t : Nat) :
    (runTrace c s0 tr t).2 = c.outFn (tr t) (stateAt c s0 tr t) := rfl

/-- Trace-level validity: `s0` satisfies `initOk` and `assume` holds at every cycle `t`. -/
def TraceAssumes (c : SeqCircuit) (s0 : Bits c.nReg) (tr : Nat → Bits c.nIn) : Prop :=
  c.initOk s0 ∧ ∀ t : Nat, c.assume (tr t) (stateAt c s0 tr t)

/-- Cycle-for-cycle output equivalence from any corresponding initial states on all
valid infinite input traces. -/
def TraceEquiv (gold impl : SeqCircuit) (hIn : impl.nIn = gold.nIn)
    (hOut : impl.nOut = gold.nOut) (R0 : Bits gold.nReg → Bits impl.nReg → Prop) : Prop :=
  ∀ (sG0 : Bits gold.nReg) (sI0 : Bits impl.nReg),
    gold.initOk sG0 →
    impl.initOk sI0 →
    R0 sG0 sI0 →
    ∀ (tr : Nat → Bits gold.nIn),
      let trI : Nat → Bits impl.nIn := fun t => Bits.cast hIn.symm (tr t)
      (∀ t, gold.assume (tr t) (stateAt gold sG0 tr t)) →
      (∀ t, impl.assume (trI t) (stateAt impl sI0 trI t)) →
      ∀ t : Nat, Bits.cast hOut (runTrace impl sI0 trI t).2 = (runTrace gold sG0 tr t).2

/-! ## 3. Register Correspondence -/

/-- Specification of how one implementation register bit relates to golden state bits.
Supports direct (`inv = false`), inverted (`inv = true`), duplicated (many impl bits to
one gold bit), constant-folded (`constVal`), and unmapped/test-only (`free`) registers. -/
inductive RegBitMap (nRegGold : Nat) where
  | goldBit (idx : Fin nRegGold) (inv : Bool := false)
  | constVal (val : Bool)
  | free
  deriving DecidableEq, Repr

/-- Full register correspondence between `gold` (`nRegGold` flops) and `impl` (`nRegImpl`
flops), combining an explicit bit-level map with an optional state-level invariant. -/
structure RegCorr (nRegGold nRegImpl : Nat) where
  bitMap : Fin nRegImpl → RegBitMap nRegGold
  stateInv : Bits nRegGold → Bits nRegImpl → Prop := fun _ _ => True

namespace RegCorr

/-- Bitwise agreement and state-level invariant induced by `rc : RegCorr`. -/
def Rel {nRegGold nRegImpl : Nat} (rc : RegCorr nRegGold nRegImpl)
    (sG : Bits nRegGold) (sI : Bits nRegImpl) : Prop :=
  (∀ i : Fin nRegImpl,
    match rc.bitMap i with
    | .goldBit idx inv => sI i = (sG idx ^^ inv)
    | .constVal val => sI i = val
    | .free => True) ∧
  rc.stateInv sG sI

/-- Identity 1-to-1 register correspondence on `n` flip-flops. -/
def id (n : Nat) (stateInv : Bits n → Bits n → Prop := fun _ _ => True) : RegCorr n n where
  bitMap := fun i => .goldBit i false
  stateInv := stateInv

theorem id_rel {n : Nat} (sG sI : Bits n) :
    (RegCorr.id n).Rel sG sI ↔ sI = sG := by
  constructor
  · intro h
    funext i
    simpa [RegCorr.Rel, RegCorr.id] using h.1 i
  · intro h
    subst h
    refine ⟨fun i => ?_, trivial⟩
    simp [RegCorr.id]

end RegCorr

end

end LeanQbe.T.Examples.Cec.Seq
