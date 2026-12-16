/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude

/-!
# Formal Minimal-TCB Trace Equivalence Bridge (`LeanQbe.T.Examples.Quartz.Backend.TraceEquiv`)

Zero-custom-axiom (`<= std3`, `0` `sorry`, `0` `native_decide`, `0` warnings) inductive trace
equivalence bridge between any executable Quartz V2 sequential specification
(`m : QSeqModule In State Out`) and a bit-level silicon transition system
(`netStep : BitVec State.size → BitVec In.size → BitVec State.size × BitVec Out.size`):
- `BijectiveRMap`, `checkBijectiveArrayPair`, `applyRMap`, `unapplyRMap`
- `SingleStepEquiv`, `TraceEquiv`, `traceEquiv_of_singleStepEquiv`
- `exists_related_netInit`, `exists_related_quartzInit`
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option compiler.extract_closed false
set_option compiler.reuse false

namespace LeanQbe.T.Examples.Quartz.Backend.TraceEquiv

open LeanQbe.T.Examples.Quartz

@[expose] public section

/-! ## 1. Bijective Register Permutation (`BijectiveRMap`) & Signed State Transport -/

section
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option genCtorIdx false

/-- Witness that `rmap : Fin n → Fin n` is a bijection on `n` flip-flop indices. -/
structure BijectiveRMap (n : Nat) (rmap : Fin n → Fin n) where
  inv       : Fin n → Fin n
  left_inv  : ∀ i : Fin n, inv (rmap i) = i
  right_inv : ∀ j : Fin n, rmap (inv j) = j

end

/-- Identity bijection on `n` flip-flops. -/
def BijectiveRMap.id (n : Nat) : BijectiveRMap n (fun i => i) where
  inv       := fun i => i
  left_inv  := fun _ => rfl
  right_inv := fun _ => rfl

end

public section

/-- Computable checker for forward/inverse `Array Nat` bijection tables on `0 .. n - 1`. -/
def checkBijectiveArrayPair (fwd bwd : Array Nat) (n : Nat) : Bool :=
  fwd.size == n && bwd.size == n &&
  (List.range n).all fun i =>
    let fi := fwd.getD i n
    let bi := bwd.getD i n
    fi < n && bi < n && bwd.getD fi n == i && fwd.getD bi n == i

/-- Extract `Fin n → Fin n` from an `Array Nat` whose entries are bounded by `n`. -/
def rmapOfArray (arr : Array Nat) (n : Nat) (hBound : ∀ i : Fin n, arr.getD i.val n < n)
    (i : Fin n) : Fin n :=
  ⟨arr.getD i.val n, hBound i⟩

private def bvOfFnGo (n : Nat) : (Fin n → Bool) → BitVec n :=
  Nat.casesOn (motive := fun k => (Fin k → Bool) → BitVec k) n
    (fun _ => 0#0)
    (fun m f =>
      BitVec.cons (f ⟨m, Nat.lt_succ_self m⟩)
        (bvOfFnGo m fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
termination_by structural n

/-- Construct a `BitVec n` from its LSB-first bit function `f : Fin n → Bool`. -/
def bvOfFn {n : Nat} (f : Fin n → Bool) : BitVec n := bvOfFnGo n f

private theorem checkedArrayPair_spec {fwd bwd : Array Nat} {n : Nat}
    (h : checkBijectiveArrayPair fwd bwd n = true) (i : Fin n) :
    fwd.getD i.val n < n ∧ bwd.getD i.val n < n ∧
    bwd.getD (fwd.getD i.val n) n = i.val ∧ fwd.getD (bwd.getD i.val n) n = i.val := by
  have h1 := (Bool.and_eq_true _ _).mp
    (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp h).2 i.val (List.mem_range.mpr i.isLt))
  have h2 := (Bool.and_eq_true _ _).mp h1.1
  have h3 := (Bool.and_eq_true _ _).mp h2.1
  exact ⟨of_decide_eq_true h3.1, of_decide_eq_true h3.2,
    beq_iff_eq.mp h2.2, beq_iff_eq.mp h1.2⟩

/-- Construct a `BijectiveRMap` from any `Array Nat` pair verified by `checkBijectiveArrayPair`. -/
def BijectiveRMap.ofCheckedArrays (fwd bwd : Array Nat) (n : Nat)
    (h : checkBijectiveArrayPair fwd bwd n = true) :
    { rmap : Fin n → Fin n // Nonempty (BijectiveRMap n rmap) } :=
  let hs := checkedArrayPair_spec h
  ⟨rmapOfArray fwd n (fun i => (hs i).1), ⟨{
    inv := rmapOfArray bwd n (fun i => (hs i).2.1)
    left_inv := fun i => Fin.ext (hs i).2.2.1
    right_inv := fun j => Fin.ext (hs j).2.2.2
  }⟩⟩

theorem getLsbD_bvOfFn {n : Nat} (f : Fin n → Bool) (i : Nat) (hi : i < n) :
    (bvOfFn f).getLsbD i = f ⟨i, hi⟩ := by
  induction n generalizing i with
  | zero => exact absurd hi (Nat.not_lt_zero _)
  | succ m ih =>
    change (BitVec.cons (f ⟨m, Nat.lt_succ_self m⟩)
      (bvOfFn fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).getLsbD i = f ⟨i, hi⟩
    rw [BitVec.getLsbD_cons]
    by_cases hEq : i = m
    · subst hEq; simp only [↓reduceIte]
    · simp only [hEq, ↓reduceIte]
      exact ih (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) i
        (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) hEq)

end

@[expose] public section

/-- Transport a packed Quartz state bitvector `qBits : BitVec n` into netlist flip-flop order
via permutation `rmap` and optional per-flop polarity inversion `invBit` (default all `false`). -/
def applyRMap {n : Nat} (rmap : Fin n → Fin n)
    (invBit : Fin n → Bool := fun _ => false) (qBits : BitVec n) : BitVec n :=
  bvOfFn fun j => xor (qBits.getLsbD (rmap j).val) (invBit j)

/-- Inverse transport from netlist flip-flop vector `aBits : BitVec n` back to packed Quartz
state order using `bij.inv` and the matching per-flop polarity `invBit`. -/
def unapplyRMap {n : Nat} {rmap : Fin n → Fin n} (bij : BijectiveRMap n rmap)
    (invBit : Fin n → Bool := fun _ => false) (aBits : BitVec n) : BitVec n :=
  bvOfFn fun i => xor (aBits.getLsbD (bij.inv i).val) (invBit (bij.inv i))

/-! ## 2. Reference Netlist Transition System & `SingleStepEquiv` -/

/-- State of a bit-level sequential transition system `netStep` at cycle `t`. -/
def netStateAt {nFF nPI nPO : Nat}
    (netStep : BitVec nFF → BitVec nPI → BitVec nFF × BitVec nPO)
    (a0 : BitVec nFF) (piStream : Nat → BitVec nPI) (t : Nat) : BitVec nFF :=
  Nat.casesOn t a0 fun k => (netStep (netStateAt netStep a0 piStream k) (piStream k)).1
termination_by structural t

/-- Primary output of `netStep` at cycle `t`. -/
def netOutAt {nFF nPI nPO : Nat}
    (netStep : BitVec nFF → BitVec nPI → BitVec nFF × BitVec nPO)
    (a0 : BitVec nFF) (piStream : Nat → BitVec nPI) (t : Nat) : BitVec nPO :=
  (netStep (netStateAt netStep a0 piStream t) (piStream t)).2

/-- `RMap`-relatedness between a Quartz architectural state `qSt` and a netlist state `aSt`. -/
def StatesRelated {State : QType} (rmap : Fin State.size → Fin State.size)
    (invBit : Fin State.size → Bool) (qSt : State.interp) (aSt : BitVec State.size) : Prop :=
  aSt = applyRMap rmap invBit (State.pack qSt)

/-- Single-cycle bit-exact equivalence between a Quartz `QSeqModule In State Out` and a
bit-level sequential transition system `netStep` under bijective signed `RMap`. -/
def SingleStepEquiv {In State Out : QType}
    (m : QSeqModule In State Out)
    (netStep : BitVec State.size → BitVec In.size → BitVec State.size × BitVec Out.size)
    (rmap : Fin State.size → Fin State.size)
    (invBit : Fin State.size → Bool := fun _ => false) : Prop :=
  ∀ (qSt : State.interp) (aSt : BitVec State.size) (inp : In.interp),
    StatesRelated rmap invBit qSt aSt →
    let qRes := m.stepFn qSt inp
    let aRes := netStep aSt (In.pack inp)
    StatesRelated rmap invBit qRes.1 aRes.1 ∧ Out.pack qRes.2 = aRes.2

/-- Multi-cycle trace equivalence between a Quartz `QSeqModule` and `netStep`. -/
def TraceEquiv {In State Out : QType}
    (m : QSeqModule In State Out)
    (netStep : BitVec State.size → BitVec In.size → BitVec State.size × BitVec Out.size)
    (rmap : Fin State.size → Fin State.size)
    (invBit : Fin State.size → Bool := fun _ => false) : Prop :=
  ∀ (q0 : State.interp) (a0 : BitVec State.size),
    StatesRelated rmap invBit q0 a0 →
    ∀ (inputs : Nat → In.interp) (t : Nat),
      StatesRelated rmap invBit
        (m.stateAt q0 inputs t)
        (netStateAt netStep a0 (fun k => In.pack (inputs k)) t) ∧
      Out.pack (m.outAt q0 inputs t) =
        netOutAt netStep a0 (fun k => In.pack (inputs k)) t

end

public section

private theorem xor_cancel_right (a b : Bool) : xor (xor a b) b = a := by
  cases a <;> cases b <;> rfl

theorem unapplyRMap_applyRMap {n : Nat} {rmap : Fin n → Fin n} (bij : BijectiveRMap n rmap)
    (invBit : Fin n → Bool) (qBits : BitVec n) :
    unapplyRMap bij invBit (applyRMap rmap invBit qBits) = qBits := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  dsimp only [unapplyRMap, applyRMap]
  rw [getLsbD_bvOfFn _ _ hi, getLsbD_bvOfFn _ _ (bij.inv ⟨i, hi⟩).isLt,
    bij.right_inv ⟨i, hi⟩, xor_cancel_right]

theorem applyRMap_unapplyRMap {n : Nat} {rmap : Fin n → Fin n} (bij : BijectiveRMap n rmap)
    (invBit : Fin n → Bool) (aBits : BitVec n) :
    applyRMap rmap invBit (unapplyRMap bij invBit aBits) = aBits := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  dsimp only [applyRMap, unapplyRMap]
  rw [getLsbD_bvOfFn _ _ hj, getLsbD_bvOfFn _ _ (rmap ⟨j, hj⟩).isLt,
    bij.left_inv ⟨j, hj⟩, xor_cancel_right]

/-- Inductive trace equivalence theorem (`<= std3`): lifts `SingleStepEquiv` to `TraceEquiv`. -/
theorem traceEquiv_of_singleStepEquiv {In State Out : QType}
    (m : QSeqModule In State Out)
    (netStep : BitVec State.size → BitVec In.size → BitVec State.size × BitVec Out.size)
    (rmap : Fin State.size → Fin State.size)
    (invBit : Fin State.size → Bool := fun _ => false)
    (_hBij : BijectiveRMap State.size rmap)
    (hStep : SingleStepEquiv m netStep rmap invBit) :
    TraceEquiv m netStep rmap invBit := by
  intro q0 a0 hInit inputs
  have hState : ∀ t : Nat,
      StatesRelated rmap invBit
        (m.stateAt q0 inputs t)
        (netStateAt netStep a0 (fun k => In.pack (inputs k)) t) := by
    intro t
    induction t with
    | zero => exact hInit
    | succ k ih => exact (hStep _ _ (inputs k) ih).1
  intro t
  exact ⟨hState t, (hStep _ _ (inputs t) (hState t)).2⟩

/-- For any Quartz initial state `q0`, there exists a unique `RMap`-related netlist state `a0`. -/
theorem exists_related_netInit {State : QType}
    (rmap : Fin State.size → Fin State.size) (invBit : Fin State.size → Bool := fun _ => false)
    (q0 : State.interp) :
    ∃ a0 : BitVec State.size, StatesRelated rmap invBit q0 a0 :=
  ⟨applyRMap rmap invBit (State.pack q0), rfl⟩

/-- When `State.hasNoPadding = true`, any netlist state `a0` has an `RMap`-related Quartz state. -/
theorem exists_related_quartzInit {State : QType}
    (hNoPad : State.hasNoPadding = true)
    {rmap : Fin State.size → Fin State.size} (bij : BijectiveRMap State.size rmap)
    (invBit : Fin State.size → Bool := fun _ => false)
    (a0 : BitVec State.size) :
    ∃ q0 : State.interp, StatesRelated rmap invBit q0 a0 := by
  refine ⟨State.unpack (unapplyRMap bij invBit a0), ?_⟩
  unfold StatesRelated
  rw [QType.pack_unpack_of_valid (QType.packedValid_of_hasNoPadding hNoPad _),
    applyRMap_unapplyRMap]

end

end LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
