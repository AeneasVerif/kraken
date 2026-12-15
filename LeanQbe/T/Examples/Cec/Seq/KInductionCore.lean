/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Cec.Ref.Miter
public import LeanQbe.T.Examples.Cec.Seq.AigGrind
public import LeanQbe.T.Examples.Cec.Seq.Model
public import LeanQbe.T.Examples.Cec.Seq.StepMiter
public import LeanQbe.T.Examples.Cec.Seq.SubAig

/-!
# Core `k`-Induction, General Simulation, Retiming & AIG Step Building Blocks

Foundational definitions and lemmas re-exported by `LeanQbe.T.Examples.Cec.Seq.KInduction`:
- `KIndBase`, `KIndStep`, `kInduction_implies_traceEquiv`, `kInduction_with_inv`.
- `GenSimRel`, `genSim_implies_traceEquiv`.
- `RetimeGateCut`, `retimeBeforeGate`, `retimeAfterGate`, `retimeForward_traceEquiv`,
  `retimeBackward_traceEquiv`, `retimeForward_circuit_traceEquiv`,
  `retimeBackward_circuit_traceEquiv`.
- `CircuitAig`, `StateRelAig`, `kUnrollEnv`, `kUnrollDecode`, `pushXnor`, `pushConjoinEqs`,
  `embedCircStep`, and `embedCircStep_spec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Seq

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref

/-! ## 0. Compact Arithmetic & Push Helpers -/

private theorem two_mul_le_lt {a b c : Nat} (hab : a ≤ b) (hbc : 2 * b < c) : 2 * a < c :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hab) hbc
private theorem sub_one_lt {n a : Nat} (h1 : 1 ≤ n) (h2 : n ≤ a) : n - 1 < a :=
  Nat.sub_lt_left_of_lt_add h1 (Nat.add_comm a 1 ▸ Nat.lt_succ_of_le h2)
private theorem sub_sub_one_lt {n a b : Nat} (h1 : a + 1 ≤ n) (h2 : n ≤ a + b) :
    n - a - 1 < b :=
  (Nat.sub_sub n a 1).symm ▸
    Nat.sub_lt_left_of_lt_add h1 (Nat.add_right_comm a b 1 ▸ Nat.lt_succ_of_le h2)
private theorem mul_add_lt_mul {t m n i : Nat} (ht : t < m) (hi : i < n) : t * n + i < m * n :=
  Nat.lt_of_lt_of_le (Nat.succ_mul t n ▸ Nat.add_lt_add_left hi (t * n)) (Nat.mul_le_mul_right n ht)
private theorem add_one_add_rearr (a b c : Nat) : a + b + 1 + c = a + 1 + (b + c) := by
  rw [Nat.add_right_comm (a + b) 1 c, Nat.add_assoc a b c, Nat.add_right_comm a (b + c) 1]
private theorem add_succ_add_le {a b c : Nat} (h : b < c) : a + 1 + b ≤ a + c :=
  Nat.add_right_comm a 1 b ▸ Nat.add_le_add_left h a
private theorem pushNode_out_lt {g : Aig} {lhs rhs : UInt32}
    (hb : 2 * (g.A + 1 + g.nodes.size) < 4294967296) :
    ((g.pushNode lhs rhs).2 >>> 1).toNat <
      (g.pushNode lhs rhs).1.A + 1 + (g.pushNode lhs rhs).1.nodes.size := by
  rw [AigGrind.aig_pushNode_out_lsr1 _ _ _ hb, AigGrind.aig_pushNode_A,
    AigGrind.aig_pushNode_nodes_size, ← Nat.add_assoc]; exact Nat.lt_succ_self _
private theorem bool_xnor_eq (x y : Bool) : (!(!(x && y) && !(!x && !y))) = (x == y) := by
  cases x <;> cases y <;> rfl

@[expose] public section

/-! ## 1. Finite Input Windows, Trace Shifting & `k`-Induction -/

/-- Extend a finite `m`-cycle input window `inps : Fin m → Bits n` to an infinite trace
by padding steps `t ≥ m` with zeros. -/
def padInputs {n m : Nat} (inps : Fin m → Bits n) (t : Nat) : Bits n :=
  if h : t < m then inps ⟨t, h⟩ else Bits.zero n

@[simp] theorem padInputs_lt {n m : Nat} (inps : Fin m → Bits n) {t : Nat} (ht : t < m) :
    padInputs inps t = inps ⟨t, ht⟩ := by
  unfold padInputs; simp only [ht, ↓reduceDIte]

theorem stateAt_congr_lt (c : SeqCircuit) (s0 : Bits c.nReg)
    {tr1 tr2 : Nat → Bits c.nIn} (t : Nat) (h : ∀ j, j < t → tr1 j = tr2 j) :
    stateAt c s0 tr1 t = stateAt c s0 tr2 t := by
  induction t with
  | zero => rfl
  | succ k ih =>
    simp only [stateAt_succ]
    rw [h k (Nat.lt_succ_self k), ih (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self k)))]

theorem stateAt_shift (c : SeqCircuit) (s0 : Bits c.nReg) (tr : Nat → Bits c.nIn) (m t : Nat) :
    stateAt c s0 tr (m + t) = stateAt c (stateAt c s0 tr m) (fun j => tr (m + j)) t := by
  induction t with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, stateAt_succ, stateAt_succ, ih]

private theorem strong_nat_ind_k (P : Nat → Prop)
    (h : ∀ n, (∀ m, m < n → P m) → P n) (n : Nat) : P n :=
  Nat.strongRecOn (motive := P) n h

/-- `k`-step base condition with optional auxiliary state invariant `Inv`: starting from
valid initial states satisfying `initRel`, for any `k` assumed input cycles `0 .. k - 1`,
primary outputs match and `Inv` holds at every cycle `t < k`. -/
def KIndBase (gold impl : SeqCircuit)
    (hIn : impl.nIn = gold.nIn) (hOut : impl.nOut = gold.nOut)
    (initRel : Bits gold.nReg → Bits impl.nReg → Prop) (k : Nat)
    (Inv : Bits gold.nReg → Bits impl.nReg → Prop := fun _ _ => True) : Prop :=
  ∀ (sG0 : Bits gold.nReg) (sI0 : Bits impl.nReg) (inps : Fin k → Bits gold.nIn),
    gold.initOk sG0 → impl.initOk sI0 → initRel sG0 sI0 →
    (∀ t : Fin k, gold.assume (padInputs inps t.val) (stateAt gold sG0 (padInputs inps) t.val)) →
    (∀ t : Fin k, impl.assume (Bits.cast hIn.symm (padInputs inps t.val))
      (stateAt impl sI0 (fun j => Bits.cast hIn.symm (padInputs inps j)) t.val)) →
    ∀ t : Fin k,
      Bits.cast hOut
        (runTrace impl sI0 (fun j => Bits.cast hIn.symm (padInputs inps j)) t.val).2 =
        (runTrace gold sG0 (padInputs inps) t.val).2 ∧
      Inv (stateAt gold sG0 (padInputs inps) t.val)
        (stateAt impl sI0 (fun j => Bits.cast hIn.symm (padInputs inps j)) t.val)

/-- `k`-step inductive condition with optional state invariant `Inv`: starting from any
arbitrary state pair `(sG, sI)` and any `k + 1` assumed input cycles `0 .. k`, if outputs
match and `Inv` holds across the first `k` cycles `0 .. k - 1`, then output equivalence and
`Inv` hold at cycle `k`. -/
def KIndStep (gold impl : SeqCircuit)
    (hIn : impl.nIn = gold.nIn) (hOut : impl.nOut = gold.nOut) (k : Nat)
    (Inv : Bits gold.nReg → Bits impl.nReg → Prop := fun _ _ => True) : Prop :=
  ∀ (sG : Bits gold.nReg) (sI : Bits impl.nReg) (inps : Fin (k + 1) → Bits gold.nIn),
    (∀ t : Fin (k + 1),
      gold.assume (padInputs inps t.val) (stateAt gold sG (padInputs inps) t.val)) →
    (∀ t : Fin (k + 1), impl.assume (Bits.cast hIn.symm (padInputs inps t.val))
      (stateAt impl sI (fun j => Bits.cast hIn.symm (padInputs inps j)) t.val)) →
    (∀ t : Fin k,
      Bits.cast hOut
        (runTrace impl sI (fun j => Bits.cast hIn.symm (padInputs inps j)) t.val).2 =
        (runTrace gold sG (padInputs inps) t.val).2 ∧
      Inv (stateAt gold sG (padInputs inps) t.val)
        (stateAt impl sI (fun j => Bits.cast hIn.symm (padInputs inps j)) t.val)) →
    Bits.cast hOut
      (runTrace impl sI (fun j => Bits.cast hIn.symm (padInputs inps j)) k).2 =
      (runTrace gold sG (padInputs inps) k).2 ∧
    Inv (stateAt gold sG (padInputs inps) k)
      (stateAt impl sI (fun j => Bits.cast hIn.symm (padInputs inps j)) k)

private theorem runTrace_inv_congr {gold impl : SeqCircuit}
    (hIn : impl.nIn = gold.nIn) (hOut : impl.nOut = gold.nOut)
    (Inv : Bits gold.nReg → Bits impl.nReg → Prop)
    {sG1 sG2 : Bits gold.nReg} {sI1 sI2 : Bits impl.nReg}
    {tr1 tr2 : Nat → Bits gold.nIn} {u v : Nat}
    (hG : stateAt gold sG1 tr1 u = stateAt gold sG2 tr2 v)
    (hI : stateAt impl sI1 (fun j => Bits.cast hIn.symm (tr1 j)) u =
      stateAt impl sI2 (fun j => Bits.cast hIn.symm (tr2 j)) v)
    (hInEq : tr1 u = tr2 v) :
    (Bits.cast hOut (runTrace impl sI1 (fun j => Bits.cast hIn.symm (tr1 j)) u).2 =
        (runTrace gold sG1 tr1 u).2 ∧
      Inv (stateAt gold sG1 tr1 u) (stateAt impl sI1 (fun j => Bits.cast hIn.symm (tr1 j)) u)) ↔
    (Bits.cast hOut (runTrace impl sI2 (fun j => Bits.cast hIn.symm (tr2 j)) v).2 =
        (runTrace gold sG2 tr2 v).2 ∧
      Inv (stateAt gold sG2 tr2 v) (stateAt impl sI2 (fun j => Bits.cast hIn.symm (tr2 j)) v)) := by
  dsimp only [runTrace]; rw [hG, hI, hInEq]

/-- Invariant-strengthened `k`-induction: for any `k ≥ 1`, `KIndBase` and `KIndStep`
with auxiliary invariant `Inv` prove both unbounded cycle-for-cycle output equivalence and
invariance of `Inv` at all `t : Nat`. -/
theorem kInduction_with_inv_all {gold impl : SeqCircuit}
    {hIn : impl.nIn = gold.nIn} {hOut : impl.nOut = gold.nOut}
    {initRel : Bits gold.nReg → Bits impl.nReg → Prop} {k : Nat}
    (Inv : Bits gold.nReg → Bits impl.nReg → Prop) (_hk : 1 ≤ k)
    (hbase : KIndBase gold impl hIn hOut initRel k Inv)
    (hstep : KIndStep gold impl hIn hOut k Inv)
    {sG0 : Bits gold.nReg} {sI0 : Bits impl.nReg}
    (hInitG : gold.initOk sG0) (hInitI : impl.initOk sI0) (hR0 : initRel sG0 sI0)
    (tr : Nat → Bits gold.nIn)
    (hAssG : ∀ t, gold.assume (tr t) (stateAt gold sG0 tr t))
    (hAssI : ∀ t, impl.assume (Bits.cast hIn.symm (tr t))
      (stateAt impl sI0 (fun j => Bits.cast hIn.symm (tr j)) t)) :
    ∀ t : Nat,
      Bits.cast hOut (runTrace impl sI0 (fun j => Bits.cast hIn.symm (tr j)) t).2 =
        (runTrace gold sG0 tr t).2 ∧
      Inv (stateAt gold sG0 tr t)
        (stateAt impl sI0 (fun j => Bits.cast hIn.symm (tr j)) t) := by
  let trI := fun j => Bits.cast hIn.symm (tr j)
  intro t; induction t using strong_nat_ind_k with
  | h t ih =>
    by_cases hlt : t < k
    · let inps : Fin k → Bits gold.nIn := fun j => tr j.val
      have hStG : ∀ j ≤ k, stateAt gold sG0 (padInputs inps) j = stateAt gold sG0 tr j :=
        fun j hj => stateAt_congr_lt _ _ j fun u hu => padInputs_lt inps (Nat.lt_of_lt_of_le hu hj)
      have hStI : ∀ j ≤ k, stateAt impl sI0 (fun u => Bits.cast hIn.symm (padInputs inps u)) j =
          stateAt impl sI0 trI j := fun j hj => stateAt_congr_lt _ _ j fun u hu =>
        congrArg (Bits.cast hIn.symm) (padInputs_lt inps (Nat.lt_of_lt_of_le hu hj))
      have hBase := hbase sG0 sI0 inps hInitG hInitI hR0
        (fun j => by rw [hStG j.val (Nat.le_of_lt j.isLt), padInputs_lt inps j.isLt]; exact hAssG _)
        (fun j => by rw [hStI j.val (Nat.le_of_lt j.isLt), padInputs_lt inps j.isLt]; exact hAssI _)
        ⟨t, hlt⟩
      exact (runTrace_inv_congr hIn hOut Inv (hStG t (Nat.le_of_lt hlt)) (hStI t (Nat.le_of_lt hlt))
        (padInputs_lt inps hlt)).mp hBase
    · let m := t - k; have hmEq : m + k = t := Nat.sub_add_cancel (Nat.le_of_not_lt hlt)
      let inps : Fin (k + 1) → Bits gold.nIn := fun j => tr (m + j.val)
      have hStG : ∀ j ≤ k + 1, stateAt gold (stateAt gold sG0 tr m) (padInputs inps) j =
          stateAt gold sG0 tr (m + j) := fun j hj => by
        rw [stateAt_shift gold sG0 tr m j]
        exact stateAt_congr_lt _ _ j fun u hu => padInputs_lt inps (Nat.lt_of_lt_of_le hu hj)
      have hStI : ∀ j ≤ k + 1,
          stateAt impl (stateAt impl sI0 trI m) (fun u => Bits.cast hIn.symm (padInputs inps u)) j =
          stateAt impl sI0 trI (m + j) := fun j hj => by
        rw [stateAt_shift impl sI0 trI m j]
        exact stateAt_congr_lt _ _ j fun u hu =>
          congrArg (Bits.cast hIn.symm) (padInputs_lt inps (Nat.lt_of_lt_of_le hu hj))
      have hStep := hstep (stateAt gold sG0 tr m) (stateAt impl sI0 trI m) inps
        (fun j => by rw [hStG j.val (Nat.le_of_lt j.isLt), padInputs_lt inps j.isLt]; exact hAssG _)
        (fun j => by rw [hStI j.val (Nat.le_of_lt j.isLt), padInputs_lt inps j.isLt]; exact hAssI _)
        (fun j =>
          have hjLe := Nat.le_trans (Nat.le_of_lt j.isLt) (Nat.le_succ k)
          (runTrace_inv_congr hIn hOut Inv (hStG j.val hjLe) (hStI j.val hjLe)
            (padInputs_lt inps (Nat.lt_succ_of_lt j.isLt))).mpr
            (ih (m + j.val) (hmEq ▸ Nat.add_lt_add_left j.isLt m)))
      exact (runTrace_inv_congr hIn hOut Inv (hmEq ▸ hStG k (Nat.le_succ k))
        (hmEq ▸ hStI k (Nat.le_succ k))
        (by rw [padInputs_lt inps (Nat.lt_succ_self k)]; dsimp only [inps]; rw [hmEq])).mp hStep

/-- Invariant-strengthened `k`-induction implies unbounded `TraceEquiv`. -/
theorem kInduction_with_inv {gold impl : SeqCircuit}
    {hIn : impl.nIn = gold.nIn} {hOut : impl.nOut = gold.nOut}
    {initRel : Bits gold.nReg → Bits impl.nReg → Prop} {k : Nat}
    (Inv : Bits gold.nReg → Bits impl.nReg → Prop) (hk : 1 ≤ k)
    (hbase : KIndBase gold impl hIn hOut initRel k Inv)
    (hstep : KIndStep gold impl hIn hOut k Inv) : TraceEquiv gold impl hIn hOut initRel :=
  fun _ _ hIG hII hR0 tr hAG hAI t =>
    (kInduction_with_inv_all Inv hk hbase hstep hIG hII hR0 tr hAG hAI t).1

/-- Core `k`-induction theorem: for any `k ≥ 1`, `KIndBase` and `KIndStep` imply
unbounded cycle-for-cycle `TraceEquiv`. -/
theorem kInduction_implies_traceEquiv {gold impl : SeqCircuit}
    {hIn : impl.nIn = gold.nIn} {hOut : impl.nOut = gold.nOut}
    {initRel : Bits gold.nReg → Bits impl.nReg → Prop} {k : Nat} (hk : 1 ≤ k)
    (hbase : KIndBase gold impl hIn hOut initRel k)
    (hstep : KIndStep gold impl hIn hOut k) : TraceEquiv gold impl hIn hOut initRel :=
  kInduction_with_inv (fun _ _ => True) hk hbase hstep

/-- 1-step `StepMiterHolds` immediately yields `1`-induction (`KIndBase` + `KIndStep`). -/
theorem stepMiterHolds_implies_kInd1 {gold impl : SeqCircuit}
    {hIn : impl.nIn = gold.nIn} {hOut : impl.nOut = gold.nOut}
    {initRel R Inv : Bits gold.nReg → Bits impl.nReg → Prop}
    (hInit : ∀ sG sI, gold.initOk sG → impl.initOk sI → initRel sG sI → R sG sI ∧ Inv sG sI)
    (hstep : StepMiterHolds gold impl hIn hOut R Inv) :
    KIndBase gold impl hIn hOut initRel 1 (fun sG sI => R sG sI ∧ Inv sG sI) ∧
    KIndStep gold impl hIn hOut 1 (fun sG sI => R sG sI ∧ Inv sG sI) := by
  refine ⟨fun sG0 sI0 inps hIG hII hR0 hAG hAI t => ?_, fun sG sI inps hAG hAI hPrev => ?_⟩
  · obtain rfl : t = 0 := Fin.ext (Nat.lt_one_iff.mp t.isLt)
    have hRI := hInit sG0 sI0 hIG hII hR0; have hAG0 := hAG 0; have hAI0 := hAI 0
    simp only [Fin.val_zero, padInputs_lt inps Nat.zero_lt_one, stateAt_zero] at hAG0 hAI0
    have hs := hstep (inps 0) sG0 sI0 hAG0 hAI0 hRI.1 hRI.2
    refine ⟨?_, hRI⟩
    simp only [Fin.val_zero, runTrace, stateAt_zero, padInputs_lt inps Nat.zero_lt_one]; exact hs.1
  · have hRI := (hPrev 0).2
    have h0lt : (0 : Nat) < 2 := Nat.zero_lt_two; have h1lt : (1 : Nat) < 2 := Nat.one_lt_two
    have hAG0 := hAG 0; have hAI0 := hAI 0; have hAG1 := hAG 1; have hAI1 := hAI 1
    simp only [Fin.val_zero, padInputs_lt inps h0lt, stateAt_zero] at hAG0 hAI0
    simp only [Fin.val_one, stateAt_succ, stateAt_zero, padInputs_lt inps h0lt,
      padInputs_lt inps h1lt] at hAG1 hAI1
    have hs := hstep (inps 0) sG sI hAG0 hAI0 hRI.1 hRI.2
    have hs1 := hstep (inps 1) (gold.nextState (inps 0) sG)
      (impl.nextState (Bits.cast hIn.symm (inps 0)) sI) hAG1 hAI1 hs.2.1 hs.2.2
    simp only [runTrace, stateAt_succ, stateAt_zero, padInputs_lt inps h0lt, padInputs_lt inps h1lt]
    exact ⟨hs1.1, hs.2.1, hs.2.2⟩

/-! ## 2. General Simulation, FSM Re-Encoding & Structural Register Retiming -/

/-- General relational simulation between `gold` and `impl`, supporting arbitrary state
relations (such as binary ↔ one-hot FSM re-encoding and retimed combinational invariants)
plus an optional auxiliary inductive invariant `inv`. -/
structure GenSimRel (gold impl : SeqCircuit)
    (hIn : impl.nIn = gold.nIn) (hOut : impl.nOut = gold.nOut) where
  rel : Bits gold.nReg → Bits impl.nReg → Prop
  inv : Bits gold.nReg → Bits impl.nReg → Prop := fun _ _ => True
  init_ok : ∀ sG sI, gold.initOk sG → impl.initOk sI → rel sG sI → inv sG sI
  step_ok : StepMiterHolds gold impl hIn hOut rel inv

/-- Any `GenSimRel` implies unbounded `TraceEquiv` for `sim.rel`. -/
theorem genSim_implies_traceEquiv {gold impl : SeqCircuit}
    {hIn : impl.nIn = gold.nIn} {hOut : impl.nOut = gold.nOut}
    (sim : GenSimRel gold impl hIn hOut) : TraceEquiv gold impl hIn hOut sim.rel :=
  fun sG0 sI0 hIG hII hR0 tr hAG hAI t =>
    simStep_implies_traceEquiv sim.step_ok sG0 sI0 hIG hII
      ⟨hR0, sim.init_ok sG0 sI0 hIG hII hR0⟩ tr hAG hAI t

/-- Build a `GenSimRel` from a functional state encoder `enc : Bits gold.nReg → Bits impl.nReg`
and an invariant `invG` on golden states. -/
def GenSimRel.ofEnc {gold impl : SeqCircuit}
    {hIn : impl.nIn = gold.nIn} {hOut : impl.nOut = gold.nOut}
    (enc : Bits gold.nReg → Bits impl.nReg) (invG : Bits gold.nReg → Prop := fun _ => True)
    (hInit : ∀ sG sI, gold.initOk sG → impl.initOk sI → sI = enc sG → invG sG)
    (hStep : ∀ (inp : Bits gold.nIn) (sG : Bits gold.nReg),
      let inpI := Bits.cast hIn.symm inp
      gold.assume inp sG → impl.assume inpI (enc sG) → invG sG →
      Bits.cast hOut (impl.outFn inpI (enc sG)) = gold.outFn inp sG ∧
      impl.nextState inpI (enc sG) = enc (gold.nextState inp sG) ∧
      invG (gold.nextState inp sG)) : GenSimRel gold impl hIn hOut where
  rel := fun sG sI => sI = enc sG
  inv := fun sG _ => invG sG
  init_ok := hInit
  step_ok := fun inp sG _ hAG hAI hR hInv => hR ▸ hStep inp sG hAG (hR ▸ hAI) hInv

/-- Build a `GenSimRel` from a functional state decoder `dec : Bits impl.nReg → Bits gold.nReg`
and an invariant `invI` on implementation states (ideal for binary ↔ one-hot FSM
re-encoding). -/
def GenSimRel.ofDec {gold impl : SeqCircuit}
    {hIn : impl.nIn = gold.nIn} {hOut : impl.nOut = gold.nOut}
    (dec : Bits impl.nReg → Bits gold.nReg) (invI : Bits impl.nReg → Prop := fun _ => True)
    (hInit : ∀ sG sI, gold.initOk sG → impl.initOk sI → sG = dec sI → invI sI)
    (hStep : ∀ (inp : Bits gold.nIn) (sI : Bits impl.nReg),
      let inpI := Bits.cast hIn.symm inp
      gold.assume inp (dec sI) → impl.assume inpI sI → invI sI →
      Bits.cast hOut (impl.outFn inpI sI) = gold.outFn inp (dec sI) ∧
      dec (impl.nextState inpI sI) = gold.nextState inp (dec sI) ∧
      invI (impl.nextState inpI sI)) : GenSimRel gold impl hIn hOut where
  rel := fun sG sI => sG = dec sI
  inv := fun _ sI => invI sI
  init_ok := hInit
  step_ok := fun inp _ sI hAG hAI hR hInv =>
    let hs := hStep inp sI (hR ▸ hAG) hAI hInv; hR ▸ ⟨hs.1, hs.2.1.symm, hs.2.2⟩

/-- Embed a `RegCorr` and `StepMiterHolds` into a `GenSimRel`. -/
def GenSimRel.ofRegCorr {gold impl : SeqCircuit}
    {hIn : impl.nIn = gold.nIn} {hOut : impl.nOut = gold.nOut}
    (rc : RegCorr gold.nReg impl.nReg)
    (Inv : Bits gold.nReg → Bits impl.nReg → Prop := fun _ _ => True)
    (hInit : ∀ sG sI, gold.initOk sG → impl.initOk sI → rc.Rel sG sI → Inv sG sI)
    (hStep : StepMiterHolds gold impl hIn hOut rc.Rel Inv) : GenSimRel gold impl hIn hOut where
  rel := rc.Rel; inv := Inv; init_ok := hInit; step_ok := hStep

/-- Split the low `a` bits of an `(a + b)`-bit vector. -/
def splitL {a b : Nat} (v : Bits (a + b)) : Bits a :=
  fun i => v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩
/-- Split the high `b` bits of an `(a + b)`-bit vector. -/
def splitR {a b : Nat} (v : Bits (a + b)) : Bits b :=
  fun i => v ⟨a + i.val, Nat.add_lt_add_left i.isLt a⟩
/-- Concatenate `x : Bits a` (low bits) and `y : Bits b` (high bits). -/
def joinBits {a b : Nat} (x : Bits a) (y : Bits b) : Bits (a + b) :=
  fun i => if h : i.val < a then x ⟨i.val, h⟩
           else y ⟨i.val - a, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) i.isLt⟩

@[simp] theorem splitL_joinBits {a b : Nat} (x : Bits a) (y : Bits b) :
    splitL (joinBits x y) = x :=
  funext fun i => by dsimp only [splitL, joinBits]; simp only [i.isLt, ↓reduceDIte]

@[simp] theorem splitR_joinBits {a b : Nat} (x : Bits a) (y : Bits b) :
    splitR (joinBits x y) = y := funext fun i => by
  dsimp only [splitR, joinBits]
  simp only [Nat.not_lt_of_ge (Nat.le_add_right a i.val), ↓reduceDIte, Nat.add_sub_cancel_left]

/-- Structural specification of a combinational cut `gate : Bits nPre → Bits nGate`
between upstream pre-gate registers (`nPre` flops) and downstream logic (`nRest` preserved
flops, `nOut` primary outputs). -/
structure RetimeGateCut where
  nIn : Nat
  nOut : Nat
  nPre : Nat
  nGate : Nat
  nRest : Nat
  gate : Bits nPre → Bits nGate
  initPreOk : Bits nPre → Prop := fun _ => True
  initGateOk : Bits nGate → Prop := fun _ => True
  initRestOk : Bits nRest → Prop := fun _ => True
  assumeFn : Bits nIn → Bits nGate → Bits nRest → Prop := fun _ _ _ => True
  nextPre : Bits nIn → Bits nGate → Bits nRest → Bits nPre
  nextRest : Bits nIn → Bits nGate → Bits nRest → Bits nRest
  outFn : Bits nIn → Bits nGate → Bits nRest → Bits nOut

/-- Sequential circuit with `nPre` registers placed BEFORE combinational gate `cut.gate`. -/
def retimeBeforeGate (cut : RetimeGateCut) : SeqCircuit where
  nIn := cut.nIn; nOut := cut.nOut; nReg := cut.nPre + cut.nRest
  initOk := fun s => cut.initPreOk (splitL s) ∧ cut.initRestOk (splitR s)
  assume := fun inp s => cut.assumeFn inp (cut.gate (splitL s)) (splitR s)
  nextState := fun inp s =>
    let gVal := cut.gate (splitL s); let rVal := splitR s
    joinBits (cut.nextPre inp gVal rVal) (cut.nextRest inp gVal rVal)
  outFn := fun inp s => cut.outFn inp (cut.gate (splitL s)) (splitR s)

/-- Sequential circuit with `nGate` registers placed AFTER combinational gate `cut.gate`. -/
def retimeAfterGate (cut : RetimeGateCut) : SeqCircuit where
  nIn := cut.nIn; nOut := cut.nOut; nReg := cut.nGate + cut.nRest
  initOk := fun s => cut.initGateOk (splitL s) ∧ cut.initRestOk (splitR s)
  assume := fun inp s => cut.assumeFn inp (splitL s) (splitR s)
  nextState := fun inp s =>
    let gVal := splitL s; let rVal := splitR s
    joinBits (cut.gate (cut.nextPre inp gVal rVal)) (cut.nextRest inp gVal rVal)
  outFn := fun inp s => cut.outFn inp (splitL s) (splitR s)

/-- Forward retiming state correspondence: `after.gateFlops = cut.gate before.preFlops`
and remaining registers match identically. -/
def retimeForwardRel (cut : RetimeGateCut)
    (sG : Bits (retimeBeforeGate cut).nReg) (sI : Bits (retimeAfterGate cut).nReg) : Prop :=
  splitL sI = cut.gate (splitL sG) ∧ splitR sI = splitR sG

/-- Backward retiming state correspondence: `before.gateFlops = cut.gate after.preFlops`
and remaining registers match identically. -/
def retimeBackwardRel (cut : RetimeGateCut)
    (sG : Bits (retimeAfterGate cut).nReg) (sI : Bits (retimeBeforeGate cut).nReg) : Prop :=
  splitL sG = cut.gate (splitL sI) ∧ splitR sG = splitR sI

end

/-- Forward single-gate register retiming simulation (`retimeBeforeGate → retimeAfterGate`). -/
public noncomputable def retimeForwardSim (cut : RetimeGateCut) :
    GenSimRel (retimeBeforeGate cut) (retimeAfterGate cut) rfl rfl where
  rel := retimeForwardRel cut
  init_ok := fun _ _ _ _ _ => trivial
  step_ok := by
    rintro inp sG sI _ _ _ ⟨hG, hRst⟩ _
    dsimp only [retimeBeforeGate, retimeAfterGate, retimeForwardRel] at hG hRst ⊢
    simp only [Bits.cast_rfl, hG, hRst, splitL_joinBits, splitR_joinBits]
    exact ⟨rfl, ⟨rfl, rfl⟩, trivial⟩

/-- Backward single-gate register retiming simulation (`retimeAfterGate → retimeBeforeGate`). -/
public noncomputable def retimeBackwardSim (cut : RetimeGateCut) :
    GenSimRel (retimeAfterGate cut) (retimeBeforeGate cut) rfl rfl where
  rel := retimeBackwardRel cut
  init_ok := fun _ _ _ _ _ => trivial
  step_ok := by
    rintro inp sG sI _ _ _ ⟨hG, hRst⟩ _
    dsimp only [retimeBeforeGate, retimeAfterGate, retimeBackwardRel] at hG hRst ⊢
    simp only [Bits.cast_rfl, hG, hRst, splitL_joinBits, splitR_joinBits]
    exact ⟨rfl, ⟨rfl, rfl⟩, trivial⟩

@[expose] public section

/-- Forward single-gate register retiming soundness: moving registers forward across
any combinational gate `cut.gate` preserves unbounded `TraceEquiv`. -/
theorem retimeForward_traceEquiv (cut : RetimeGateCut) :
    TraceEquiv (retimeBeforeGate cut) (retimeAfterGate cut) rfl rfl (retimeForwardRel cut) :=
  genSim_implies_traceEquiv (retimeForwardSim cut)

/-- Backward single-gate register retiming soundness: moving registers backward across
any combinational gate `cut.gate` preserves unbounded `TraceEquiv`. -/
theorem retimeBackward_traceEquiv (cut : RetimeGateCut) :
    TraceEquiv (retimeAfterGate cut) (retimeBeforeGate cut) rfl rfl (retimeBackwardRel cut) :=
  genSim_implies_traceEquiv (retimeBackwardSim cut)

private theorem bits_cast_inj {m n : Nat} (h : m = n) {u v : Bits m}
    (hc : Bits.cast h u = Bits.cast h v) : u = v := by subst h; exact hc

private theorem liftCast_circuit_traceEquiv {cG cI gold impl : SeqCircuit}
    {nIn nOut : Nat} (rel : Bits cG.nReg → Bits cI.nReg → Prop)
    (hcInG : cG.nIn = nIn) (hcInI : cI.nIn = nIn)
    (hcOutG : cG.nOut = nOut) (hcOutI : cI.nOut = nOut)
    (hRaw : ∀ (inp : Bits nIn) sG sI, rel sG sI →
      Bits.cast hcOutI (cI.outFn (Bits.cast hcInI.symm inp) sI) =
        Bits.cast hcOutG (cG.outFn (Bits.cast hcInG.symm inp) sG) ∧
      rel (cG.nextState (Bits.cast hcInG.symm inp) sG)
        (cI.nextState (Bits.cast hcInI.symm inp) sI))
    (hIn : impl.nIn = gold.nIn) (hOut : impl.nOut = gold.nOut)
    (hInG : gold.nIn = nIn) (hOutG : gold.nOut = nOut)
    (hRegG : gold.nReg = cG.nReg) (hRegI : impl.nReg = cI.nReg)
    (hNextG : ∀ inp sG, gold.assume inp sG →
      Bits.cast hRegG (gold.nextState inp sG) =
        cG.nextState (Bits.cast (hInG.trans hcInG.symm) inp) (Bits.cast hRegG sG))
    (hOutG_eq : ∀ inp sG, gold.assume inp sG →
      Bits.cast hOutG (gold.outFn inp sG) =
        Bits.cast hcOutG (cG.outFn (Bits.cast (hInG.trans hcInG.symm) inp) (Bits.cast hRegG sG)))
    (hNextI : ∀ inp sI, impl.assume inp sI →
      Bits.cast hRegI (impl.nextState inp sI) =
        cI.nextState (Bits.cast ((hIn.trans hInG).trans hcInI.symm) inp) (Bits.cast hRegI sI))
    (hOutI_eq : ∀ inp sI, impl.assume inp sI →
      Bits.cast (hOut.trans hOutG) (impl.outFn inp sI) =
        Bits.cast hcOutI
          (cI.outFn (Bits.cast ((hIn.trans hInG).trans hcInI.symm) inp) (Bits.cast hRegI sI))) :
    TraceEquiv gold impl hIn hOut
      (fun sG sI => rel (Bits.cast hRegG sG) (Bits.cast hRegI sI)) := by
  refine genSim_implies_traceEquiv
    { rel := fun sG sI => rel (Bits.cast hRegG sG) (Bits.cast hRegI sI)
      init_ok := fun _ _ _ _ _ => trivial, step_ok := ?_ }
  intro inp sG sI inpI hAG hAI hR _
  rcases hRaw (Bits.cast hInG inp) (Bits.cast hRegG sG) (Bits.cast hRegI sI) hR with ⟨hO, hN⟩
  rw [show Bits.cast hcInG.symm (Bits.cast hInG inp) = Bits.cast (hInG.trans hcInG.symm) inp from
        funext fun _ => rfl,
      show Bits.cast hcInI.symm (Bits.cast hInG inp) =
        Bits.cast ((hIn.trans hInG).trans hcInI.symm) inpI from funext fun _ => rfl] at hO hN
  refine ⟨bits_cast_inj hOutG ?_, ?_, trivial⟩
  · have h1 := hOutI_eq inpI sI hAI; rw [← Bits.cast_cast hOut hOutG] at h1
    rw [h1, hO, ← hOutG_eq inp sG hAG]
  · dsimp only; rwa [hNextG inp sG hAG, hNextI inpI sI hAI]

/-- Forward retiming theorem lifted to arbitrary concrete `SeqCircuit`s `gold, impl`
whose combinational transitions agree with a `RetimeGateCut`. -/
theorem retimeForward_circuit_traceEquiv (cut : RetimeGateCut)
    {gold impl : SeqCircuit}
    (hIn : impl.nIn = gold.nIn) (hOut : impl.nOut = gold.nOut)
    (hInG : gold.nIn = cut.nIn) (hOutG : gold.nOut = cut.nOut)
    (hRegG : gold.nReg = cut.nPre + cut.nRest) (hRegI : impl.nReg = cut.nGate + cut.nRest)
    (hNextG : ∀ inp sG, gold.assume inp sG →
      Bits.cast hRegG (gold.nextState inp sG) =
        (retimeBeforeGate cut).nextState (Bits.cast hInG inp) (Bits.cast hRegG sG))
    (hOutG_eq : ∀ inp sG, gold.assume inp sG →
      Bits.cast hOutG (gold.outFn inp sG) =
        (retimeBeforeGate cut).outFn (Bits.cast hInG inp) (Bits.cast hRegG sG))
    (hNextI : ∀ inp sI, impl.assume inp sI →
      Bits.cast hRegI (impl.nextState inp sI) =
        (retimeAfterGate cut).nextState (Bits.cast (hIn.trans hInG) inp) (Bits.cast hRegI sI))
    (hOutI_eq : ∀ inp sI, impl.assume inp sI →
      Bits.cast (hOut.trans hOutG) (impl.outFn inp sI) =
        (retimeAfterGate cut).outFn (Bits.cast (hIn.trans hInG) inp) (Bits.cast hRegI sI)) :
    TraceEquiv gold impl hIn hOut
      (fun sG sI => retimeForwardRel cut (Bits.cast hRegG sG) (Bits.cast hRegI sI)) :=
  liftCast_circuit_traceEquiv (retimeForwardRel cut) rfl rfl rfl rfl
    (fun inp sG sI ⟨hG, hRst⟩ => by
      dsimp only [retimeBeforeGate, retimeAfterGate, retimeForwardRel] at hG hRst ⊢
      simp only [Bits.cast_rfl, hG, hRst, splitL_joinBits, splitR_joinBits, and_self])
    hIn hOut hInG hOutG hRegG hRegI hNextG hOutG_eq hNextI hOutI_eq

/-- Backward retiming theorem lifted to arbitrary concrete `SeqCircuit`s `gold, impl`
whose combinational transitions agree with a `RetimeGateCut`. -/
theorem retimeBackward_circuit_traceEquiv (cut : RetimeGateCut)
    {gold impl : SeqCircuit}
    (hIn : impl.nIn = gold.nIn) (hOut : impl.nOut = gold.nOut)
    (hInG : gold.nIn = cut.nIn) (hOutG : gold.nOut = cut.nOut)
    (hRegG : gold.nReg = cut.nGate + cut.nRest) (hRegI : impl.nReg = cut.nPre + cut.nRest)
    (hNextG : ∀ inp sG, gold.assume inp sG →
      Bits.cast hRegG (gold.nextState inp sG) =
        (retimeAfterGate cut).nextState (Bits.cast hInG inp) (Bits.cast hRegG sG))
    (hOutG_eq : ∀ inp sG, gold.assume inp sG →
      Bits.cast hOutG (gold.outFn inp sG) =
        (retimeAfterGate cut).outFn (Bits.cast hInG inp) (Bits.cast hRegG sG))
    (hNextI : ∀ inp sI, impl.assume inp sI →
      Bits.cast hRegI (impl.nextState inp sI) =
        (retimeBeforeGate cut).nextState (Bits.cast (hIn.trans hInG) inp) (Bits.cast hRegI sI))
    (hOutI_eq : ∀ inp sI, impl.assume inp sI →
      Bits.cast (hOut.trans hOutG) (impl.outFn inp sI) =
        (retimeBeforeGate cut).outFn (Bits.cast (hIn.trans hInG) inp) (Bits.cast hRegI sI)) :
    TraceEquiv gold impl hIn hOut
      (fun sG sI => retimeBackwardRel cut (Bits.cast hRegG sG) (Bits.cast hRegI sI)) :=
  liftCast_circuit_traceEquiv (retimeBackwardRel cut) rfl rfl rfl rfl
    (fun inp sG sI ⟨hG, hRst⟩ => by
      dsimp only [retimeBeforeGate, retimeAfterGate, retimeBackwardRel] at hG hRst ⊢
      simp only [Bits.cast_rfl, hG, hRst, splitL_joinBits, splitR_joinBits, and_self])
    hIn hOut hInG hOutG hRegG hRegI hNextG hOutG_eq hNextI hOutI_eq

/-! ## 3. Single-Copy Circuit AIG & Unrolled Atom Encoding/Decoding -/

/-- Canonical atom assignment for a single-copy `CircuitAig`: atoms `1..c.nIn` carry
primary inputs and atoms `c.nIn+1..c.nIn+c.nReg` carry state registers. -/
def circEnv {c : SeqCircuit} (inp : Bits c.nIn) (st : Bits c.nReg) (n : Nat) : Bool :=
  if h1 : 1 ≤ n ∧ n ≤ c.nIn then
    inp ⟨n - 1, Nat.sub_lt_left_of_lt_add h1.1 (Nat.add_comm c.nIn 1 ▸ Nat.lt_succ_of_le h1.2)⟩
  else if h2 : c.nIn + 1 ≤ n ∧ n ≤ c.nIn + c.nReg then
    st ⟨n - c.nIn - 1, (Nat.sub_sub n c.nIn 1).symm ▸
      Nat.sub_lt_left_of_lt_add h2.1 (Nat.add_right_comm c.nIn c.nReg 1 ▸ Nat.lt_succ_of_le h2.2)⟩
  else false

/-- Canonical atom assignment for a 2-circuit state relation `StateRelAig`:
atoms `1..gold.nReg` carry `sG` and `gold.nReg+1..gold.nReg+impl.nReg` carry `sI`. -/
def pairRegEnv {gold impl : SeqCircuit} (sG : Bits gold.nReg) (sI : Bits impl.nReg)
    (n : Nat) : Bool :=
  if h1 : 1 ≤ n ∧ n ≤ gold.nReg then
    sG ⟨n - 1, Nat.sub_lt_left_of_lt_add h1.1 (Nat.add_comm gold.nReg 1 ▸ Nat.lt_succ_of_le h1.2)⟩
  else if h2 : gold.nReg + 1 ≤ n ∧ n ≤ gold.nReg + impl.nReg then
    sI ⟨n - gold.nReg - 1, (Nat.sub_sub n gold.nReg 1).symm ▸
      Nat.sub_lt_left_of_lt_add h2.1
        (Nat.add_right_comm gold.nReg impl.nReg 1 ▸ Nat.lt_succ_of_le h2.2)⟩
  else false

/-- Single-copy AIG realization of a `SeqCircuit`. -/
structure CircuitAig (c : SeqCircuit) where
  aig : Aig
  wf : aig.Wf
  atoms_ok : aig.A = c.nIn + c.nReg
  outLits : Fin c.nOut → UInt32
  nextLits : Fin c.nReg → UInt32
  assumeLit : UInt32 := 1
  outLits_wf : ∀ j, (outLits j >>> 1).toNat < aig.A + 1 + aig.nodes.size
  nextLits_wf : ∀ i, (nextLits i >>> 1).toNat < aig.A + 1 + aig.nodes.size
  assumeLit_wf : (assumeLit >>> 1).toNat < aig.A + 1 + aig.nodes.size
  out_ok : ∀ inp st j,
    c.assume inp st → aig.evalLit (circEnv inp st) (outLits j) = c.outFn inp st j
  next_ok : ∀ inp st i,
    c.assume inp st → aig.evalLit (circEnv inp st) (nextLits i) = c.nextState inp st i
  assume_ok : ∀ inp st,
    aig.evalLit (circEnv inp st) assumeLit = true ↔ c.assume inp st

/-- Pure-AIG representation of a binary state predicate `R : Bits gold.nReg → Bits impl.nReg →
Prop` (used both for initial-state relations and inductive invariants). -/
structure StateRelAig (gold impl : SeqCircuit)
    (R : Bits gold.nReg → Bits impl.nReg → Prop) where
  aig : Aig
  wf : aig.Wf
  atoms_ok : aig.A = gold.nReg + impl.nReg
  relLit : UInt32
  relLit_wf : (relLit >>> 1).toNat < aig.A + 1 + aig.nodes.size
  rel_ok : ∀ sG sI, aig.evalLit (pairRegEnv sG sI) relLit = true ↔ R sG sI

/-- Canonical atom assignment for an `m`-step unrolled AIG miter:
- `1..gold.nReg` ↦ initial `sG`
- `gold.nReg+1..gold.nReg+impl.nReg` ↦ initial `sI`
- `gold.nReg+impl.nReg + t * gold.nIn + 1 + i` (`t < m`, `i < gold.nIn`) ↦ `inps t i`. -/
def kUnrollEnv {gold impl : SeqCircuit} {m : Nat}
    (sG : Bits gold.nReg) (sI : Bits impl.nReg) (inps : Fin m → Bits gold.nIn)
    (n : Nat) : Bool :=
  if h1 : 1 ≤ n ∧ n ≤ gold.nReg then
    sG ⟨n - 1, Nat.sub_lt_left_of_lt_add h1.1 (Nat.add_comm gold.nReg 1 ▸ Nat.lt_succ_of_le h1.2)⟩
  else if h2 : gold.nReg + 1 ≤ n ∧ n ≤ gold.nReg + impl.nReg then
    sI ⟨n - gold.nReg - 1, (Nat.sub_sub n gold.nReg 1).symm ▸
      Nat.sub_lt_left_of_lt_add h2.1
        (Nat.add_right_comm gold.nReg impl.nReg 1 ▸ Nat.lt_succ_of_le h2.2)⟩
  else if _ : gold.nReg + impl.nReg + 1 ≤ n ∧ n ≤ gold.nReg + impl.nReg + m * gold.nIn then
    if hPos : gold.nIn = 0 then false
    else
      let off := n - (gold.nReg + impl.nReg + 1)
      let t := off / gold.nIn
      let i := off % gold.nIn
      if ht : t < m then inps ⟨t, ht⟩ ⟨i, Nat.mod_lt _ (Nat.pos_of_ne_zero hPos)⟩ else false
  else false

/-- Decode an arbitrary AIG atom assignment `ρ : Nat → Bool` into `(sG, sI, inps)`. -/
def kUnrollDecode (gold impl : SeqCircuit) (m : Nat) (ρ : Nat → Bool) :
    Bits gold.nReg × Bits impl.nReg × (Fin m → Bits gold.nIn) :=
  (fun i => ρ (1 + i.val), fun i => ρ (gold.nReg + 1 + i.val),
   fun t i => ρ (gold.nReg + impl.nReg + t.val * gold.nIn + 1 + i.val))

theorem kUnrollDecode_kUnrollEnv {gold impl : SeqCircuit} {m : Nat}
    (sG : Bits gold.nReg) (sI : Bits impl.nReg) (inps : Fin m → Bits gold.nIn) :
    kUnrollDecode gold impl m (kUnrollEnv sG sI inps) = (sG, sI, inps) := by
  dsimp only [kUnrollDecode]
  have hG : (fun i : Fin gold.nReg => kUnrollEnv sG sI inps (1 + i.val)) = sG := funext fun i => by
    dsimp only [kUnrollEnv]
    have h1 : 1 ≤ 1 + i.val ∧ 1 + i.val ≤ gold.nReg :=
      ⟨Nat.le_add_right 1 i.val, Nat.add_comm 1 i.val ▸ i.isLt⟩
    simp only [h1, and_self, ↓reduceDIte, Nat.add_sub_cancel_left]
  have hI : (fun i : Fin impl.nReg => kUnrollEnv sG sI inps (gold.nReg + 1 + i.val)) = sI :=
    funext fun i => by
      dsimp only [kUnrollEnv]
      have hn1 : ¬ (1 ≤ gold.nReg + 1 + i.val ∧ gold.nReg + 1 + i.val ≤ gold.nReg) := fun h =>
        Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)) h.2
      have h2 : gold.nReg + 1 ≤ gold.nReg + 1 + i.val ∧
          gold.nReg + 1 + i.val ≤ gold.nReg + impl.nReg :=
        ⟨Nat.le_add_right _ _, add_succ_add_le i.isLt⟩
      simp only [hn1, h2, and_self, ↓reduceDIte]
      exact congrArg sI (Fin.ext (by dsimp only; rw [Nat.sub_sub, Nat.add_sub_cancel_left]))
  have hIn : (fun (t : Fin m) (i : Fin gold.nIn) =>
      kUnrollEnv sG sI inps (gold.nReg + impl.nReg + t.val * gold.nIn + 1 + i.val)) = inps :=
    funext fun t => funext fun i => by
      have hPos : gold.nIn ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
      let base := gold.nReg + impl.nReg
      have hRearr := add_one_add_rearr base (t.val * gold.nIn) i.val
      have hn1 : ¬ (1 ≤ base + t.val * gold.nIn + 1 + i.val ∧
          base + t.val * gold.nIn + 1 + i.val ≤ gold.nReg) := fun h =>
        Nat.not_le_of_gt (Nat.lt_of_lt_of_le
          (Nat.lt_of_le_of_lt (Nat.le_add_right gold.nReg impl.nReg) (Nat.lt_succ_self _))
          (hRearr ▸ Nat.le_add_right (base + 1) _)) h.2
      have hn2 : ¬ (gold.nReg + 1 ≤ base + t.val * gold.nIn + 1 + i.val ∧
          base + t.val * gold.nIn + 1 + i.val ≤ base) := fun h =>
        Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self base)
          (hRearr ▸ Nat.le_add_right (base + 1) _)) h.2
      have h3 : base + 1 ≤ base + t.val * gold.nIn + 1 + i.val ∧
          base + t.val * gold.nIn + 1 + i.val ≤ base + m * gold.nIn :=
        ⟨hRearr ▸ Nat.le_add_right _ _, hRearr ▸ add_succ_add_le (mul_add_lt_mul t.isLt i.isLt)⟩
      dsimp only [kUnrollEnv]; dsimp only [base] at hn1 hn2 h3 hRearr
      simp only [hn1, hn2, h3, and_self, hPos, ↓reduceDIte]
      have hOff : gold.nReg + impl.nReg + t.val * gold.nIn + 1 + i.val -
          (gold.nReg + impl.nReg + 1) = i.val + gold.nIn * t.val := by
        rw [hRearr, Nat.add_sub_cancel_left, Nat.add_comm, Nat.mul_comm]
      have hDiv : (i.val + gold.nIn * t.val) / gold.nIn = t.val := by
        rw [Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero hPos), Nat.div_eq_of_lt i.isLt,
          Nat.zero_add]
      have hMod : (i.val + gold.nIn * t.val) % gold.nIn = i.val := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
      simp only [hOff, hDiv, hMod, t.isLt, ↓reduceDIte]
  rw [hG, hI, hIn]

/-! ## 4. Constructive AIG Building Blocks (`pushXnor`, `pushConjoinEqs`, `embedCircStep`) -/

/-- Push a 3-gate AIG XNOR `(a == b)` onto `g`, returning `(g', eqLit)`. -/
def pushXnor (g : Aig) (a b : UInt32) : Aig × UInt32 :=
  let p1 := g.pushNode a b
  let p2 := p1.1.pushNode (a ^^^ 1) (b ^^^ 1)
  let p3 := p2.1.pushNode (p1.2 ^^^ 1) (p2.2 ^^^ 1)
  (p3.1, p3.2 ^^^ 1)

theorem pushXnor_A (g : Aig) (a b : UInt32) : (pushXnor g a b).1.A = g.A := rfl
theorem pushXnor_size (g : Aig) (a b : UInt32) :
    (pushXnor g a b).1.nodes.size = g.nodes.size + 3 := by
  dsimp only [pushXnor]
  rw [AigGrind.aig_pushNode_nodes_size, AigGrind.aig_pushNode_nodes_size,
    AigGrind.aig_pushNode_nodes_size]
theorem pushXnor_extends (g : Aig) (a b : UInt32) : g ≤ (pushXnor g a b).1 :=
  Aig.extends_trans (Aig.extends_trans (Aig.pushNode_extends g a b)
    (Aig.pushNode_extends _ _ _)) (Aig.pushNode_extends _ _ _)

private theorem pushXnor_bounds {g : Aig} (a b : UInt32)
    (hb : 2 * (g.A + 1 + g.nodes.size + 3) < 4294967296) :
    let p1 := g.pushNode a b; let p2 := p1.1.pushNode (a ^^^ 1) (b ^^^ 1)
    2 * (g.A + 1 + g.nodes.size) < 4294967296 ∧ 2 * (p1.1.A + 1 + p1.1.nodes.size) < 4294967296 ∧
    2 * (p2.1.A + 1 + p2.1.nodes.size) < 4294967296 := by
  have h1 := AigGrind.aig_pushNode_nodes_size g a b
  have h2 := AigGrind.aig_pushNode_nodes_size (g.pushNode a b).1 (a ^^^ 1) (b ^^^ 1)
  refine ⟨two_mul_le_lt (Nat.le_add_right _ 3) hb, ?_, ?_⟩
  · show 2 * (g.A + 1 + (g.pushNode a b).1.nodes.size) < 4294967296
    rw [h1, ← Nat.add_assoc]; exact two_mul_le_lt (Nat.add_le_add_left (by decide : 1 ≤ 3) _) hb
  · show 2 * (g.A + 1 + ((g.pushNode a b).1.pushNode (a ^^^ 1) (b ^^^ 1)).1.nodes.size) < 4294967296
    rw [h2, h1, ← Nat.add_assoc, ← Nat.add_assoc]
    exact two_mul_le_lt (Nat.add_le_add_left (by decide : 2 ≤ 3) _) hb

theorem pushXnor_wf {g : Aig} (hwf : g.Wf) {a b : UInt32}
    (ha : (a >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hb : (b >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbound : 2 * (g.A + 1 + g.nodes.size + 3) < 4294967296) : (pushXnor g a b).1.Wf := by
  dsimp only [pushXnor]; have ⟨hb0, hb1, _⟩ := pushXnor_bounds a b hbound
  have h01 := Aig.pushNode_extends g a b
  have h12 := Aig.pushNode_extends (g.pushNode a b).1 (a ^^^ 1) (b ^^^ 1)
  have hwf2 := Aig.pushNode_wf (Aig.pushNode_wf hwf ha hb)
    (by rw [AigGrind.u32_xor1_lsr1]; exact AigGrind.aig_extends_lit_lt h01 ha)
    (by rw [AigGrind.u32_xor1_lsr1]; exact AigGrind.aig_extends_lit_lt h01 hb)
  exact Aig.pushNode_wf hwf2
    (by rw [AigGrind.u32_xor1_lsr1]; exact AigGrind.aig_extends_lit_lt h12 (pushNode_out_lt hb0))
    (by rw [AigGrind.u32_xor1_lsr1]; exact pushNode_out_lt hb1)

theorem pushXnor_out_lt {g : Aig} {a b : UInt32}
    (hb : 2 * (g.A + 1 + g.nodes.size + 3) < 4294967296) :
    ((pushXnor g a b).2 >>> 1).toNat <
      (pushXnor g a b).1.A + 1 + (pushXnor g a b).1.nodes.size := by
  dsimp only [pushXnor]; have ⟨_, _, hb2⟩ := pushXnor_bounds a b hb
  rw [AigGrind.u32_xor1_lsr1]; exact pushNode_out_lt hb2

theorem pushXnor_evalLit {g : Aig} (hwf : g.Wf) (ρ : Nat → Bool) {a b : UInt32}
    (ha : (a >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hb : (b >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbound : 2 * (g.A + 1 + g.nodes.size + 3) < 4294967296) :
    (pushXnor g a b).1.evalLit ρ (pushXnor g a b).2 = (g.evalLit ρ a == g.evalLit ρ b) := by
  dsimp only [pushXnor]; have ⟨hb0, hb1, hb2⟩ := pushXnor_bounds a b hbound
  let p1 := g.pushNode a b; let p2 := p1.1.pushNode (a ^^^ 1) (b ^^^ 1)
  have h01 : g ≤ p1.1 := Aig.pushNode_extends g a b
  have h12 : p1.1 ≤ p2.1 := Aig.pushNode_extends p1.1 (a ^^^ 1) (b ^^^ 1)
  have hwf1 : p1.1.Wf := Aig.pushNode_wf hwf ha hb
  have ha1 : ((a ^^^ 1) >>> 1).toNat < p1.1.A + 1 + p1.1.nodes.size := by
    rw [AigGrind.u32_xor1_lsr1]; exact AigGrind.aig_extends_lit_lt h01 ha
  have hb1' : ((b ^^^ 1) >>> 1).toNat < p1.1.A + 1 + p1.1.nodes.size := by
    rw [AigGrind.u32_xor1_lsr1]; exact AigGrind.aig_extends_lit_lt h01 hb
  have hp1Lt : ((p1.2 ^^^ 1) >>> 1).toNat < p2.1.A + 1 + p2.1.nodes.size := by
    rw [AigGrind.u32_xor1_lsr1]; exact AigGrind.aig_extends_lit_lt h12 (pushNode_out_lt hb0)
  have hp2Lt : ((p2.2 ^^^ 1) >>> 1).toNat < p2.1.A + 1 + p2.1.nodes.size := by
    rw [AigGrind.u32_xor1_lsr1]; exact pushNode_out_lt hb1
  rw [Aig.evalLit_xor_one, Aig.pushNode_evalLit (Aig.pushNode_wf hwf1 ha1 hb1') ρ hp1Lt hp2Lt hb2,
    Aig.evalLit_xor_one, Aig.evalLit_xor_one, Aig.evalLit_extend_node h12 (pushNode_out_lt hb0),
    Aig.pushNode_evalLit hwf ρ ha hb hb0, Aig.pushNode_evalLit hwf1 ρ ha1 hb1' hb1,
    Aig.evalLit_xor_one, Aig.evalLit_xor_one,
    Aig.evalLit_extend_node h01 ha, Aig.evalLit_extend_node h01 hb, bool_xnor_eq]

/-- Fold over `j = 0 .. n - 1` conjoining `(lhs j == rhs j)` into `guard`. -/
def pushConjoinEqs (g : Aig) (guard : UInt32) (lhs rhs : Nat → UInt32) : Nat → Aig × UInt32
  | 0 => (g, guard)
  | n + 1 =>
    let (g1, gd1) := pushConjoinEqs g guard lhs rhs n
    let (g2, eqLit) := pushXnor g1 (lhs n) (rhs n)
    g2.pushNode gd1 eqLit

theorem pushConjoinEqs_A (g : Aig) (guard : UInt32) (lhs rhs : Nat → UInt32) (n : Nat) :
    (pushConjoinEqs g guard lhs rhs n).1.A = g.A := by
  induction n with
  | zero => rfl
  | succ _ ih => dsimp only [pushConjoinEqs]; rw [AigGrind.aig_pushNode_A, pushXnor_A, ih]
theorem pushConjoinEqs_size (g : Aig) (guard : UInt32) (lhs rhs : Nat → UInt32) (n : Nat) :
    (pushConjoinEqs g guard lhs rhs n).1.nodes.size = g.nodes.size + 4 * n := by
  induction n with
  | zero => exact (Nat.add_zero _).symm
  | succ k ih =>
    dsimp only [pushConjoinEqs]
    rw [AigGrind.aig_pushNode_nodes_size, pushXnor_size, ih, Nat.mul_succ,
      Nat.add_assoc, Nat.add_assoc]
theorem pushConjoinEqs_extends (g : Aig) (guard : UInt32) (lhs rhs : Nat → UInt32) (n : Nat) :
    g ≤ (pushConjoinEqs g guard lhs rhs n).1 := by
  induction n with
  | zero => exact Aig.extends_rfl g
  | succ _ ih =>
    dsimp only [pushConjoinEqs]
    exact Aig.extends_trans (Aig.extends_trans ih (pushXnor_extends _ _ _))
      (Aig.pushNode_extends _ _ _)

theorem pushConjoinEqs_spec {g : Aig} (hwf : g.Wf) (ρ : Nat → Bool)
    {guard : UInt32} {lhs rhs : Nat → UInt32} (n : Nat)
    (hg : (guard >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hl : ∀ j, j < n → (lhs j >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hr : ∀ j, j < n → (rhs j >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbound : 2 * (g.A + 1 + g.nodes.size + 4 * n) < 4294967296) :
    let res := pushConjoinEqs g guard lhs rhs n
    res.1.Wf ∧ (res.2 >>> 1).toNat < res.1.A + 1 + res.1.nodes.size ∧
    (res.1.evalLit ρ res.2 = true ↔
      (g.evalLit ρ guard = true ∧ ∀ j, j < n → g.evalLit ρ (lhs j) = g.evalLit ρ (rhs j))) := by
  induction n with
  | zero => exact ⟨hwf, hg, ⟨fun h => ⟨h, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩, fun h => h.1⟩⟩
  | succ n ih =>
    rcases ih (fun j hj => hl j (Nat.lt_succ_of_lt hj)) (fun j hj => hr j (Nat.lt_succ_of_lt hj))
      (two_mul_le_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.le_succ n)) _) hbound) with
      ⟨hwf1, hgd1, hev1⟩
    let r1 := pushConjoinEqs g guard lhs rhs n; let r2 := pushXnor r1.1 (lhs n) (rhs n)
    have hExt1 : g ≤ r1.1 := pushConjoinEqs_extends _ _ _ _ _
    have hExt2 : r1.1 ≤ r2.1 := pushXnor_extends _ _ _
    have hln := hl n (Nat.lt_succ_self n); have hrn := hr n (Nat.lt_succ_self n)
    have hln1 := AigGrind.aig_extends_lit_lt hExt1 hln
    have hrn1 := AigGrind.aig_extends_lit_lt hExt1 hrn
    have hbStep : 2 * (r1.1.A + 1 + r1.1.nodes.size + 3) < 4294967296 := by
      rw [pushConjoinEqs_A, pushConjoinEqs_size, ← Nat.add_assoc (g.A + 1),
        Nat.add_assoc (g.A + 1 + g.nodes.size)]
      exact two_mul_le_lt (Nat.add_le_add_left (Nat.add_le_add_left (by decide : 3 ≤ 4) _) _) hbound
    have hwf2 : r2.1.Wf := pushXnor_wf hwf1 hln1 hrn1 hbStep
    have hgd2 := AigGrind.aig_extends_lit_lt hExt2 hgd1
    have heq2 := pushXnor_out_lt (a := lhs n) (b := rhs n) hbStep
    have hbPush : 2 * (r2.1.A + 1 + r2.1.nodes.size) < 4294967296 := by
      rw [pushXnor_A, pushXnor_size, ← Nat.add_assoc]; exact hbStep
    dsimp only [pushConjoinEqs]
    refine ⟨Aig.pushNode_wf hwf2 hgd2 heq2, pushNode_out_lt hbPush, ?_⟩
    rw [Aig.pushNode_evalLit hwf2 ρ hgd2 heq2 hbPush, Aig.evalLit_extend_node hExt2 hgd1,
      pushXnor_evalLit hwf1 ρ hln1 hrn1 hbStep, Aig.evalLit_extend_node hExt1 hln,
      Aig.evalLit_extend_node hExt1 hrn, Bool.and_eq_true, beq_iff_eq, hev1]
    exact ⟨fun ⟨⟨hgOk, hPrev⟩, hEqN⟩ =>
      ⟨hgOk, fun j hj => if hjn : j < n then hPrev j hjn
        else (Nat.le_antisymm (Nat.le_of_lt_succ hj) (Nat.le_of_not_lt hjn)) ▸ hEqN⟩,
      fun ⟨hgOk, hAll⟩ =>
      ⟨⟨hgOk, fun j hj => hAll j (Nat.lt_succ_of_lt hj)⟩, hAll n (Nat.lt_succ_self n)⟩⟩

/-- Atom-literal map for embedding a `CircuitAig` at unrolling step `t` with current
register literals `curSt`. -/
def stepCircAtomLits {c : SeqCircuit} (gold impl : SeqCircuit) (t : Nat)
    (inIdx : Fin c.nIn → Fin gold.nIn) (curSt : Fin c.nReg → UInt32) (n : Nat) : UInt32 :=
  if h1 : 1 ≤ n ∧ n ≤ c.nIn then
    UInt32.ofNat (2 * (gold.nReg + impl.nReg + t * gold.nIn + 1 +
      (inIdx ⟨n - 1, Nat.sub_lt_left_of_lt_add h1.1
        (Nat.add_comm c.nIn 1 ▸ Nat.lt_succ_of_le h1.2)⟩).val))
  else if h2 : c.nIn + 1 ≤ n ∧ n ≤ c.nIn + c.nReg then
    curSt ⟨n - c.nIn - 1, (Nat.sub_sub n c.nIn 1).symm ▸
      Nat.sub_lt_left_of_lt_add h2.1 (Nat.add_right_comm c.nIn c.nReg 1 ▸ Nat.lt_succ_of_le h2.2)⟩
  else 0

/-- Atom-literal map for embedding `StateRelAig` on current register literals `(curG, curI)`. -/
def stepRelAtomLits (gold impl : SeqCircuit)
    (curG : Fin gold.nReg → UInt32) (curI : Fin impl.nReg → UInt32) (n : Nat) : UInt32 :=
  if h1 : 1 ≤ n ∧ n ≤ gold.nReg then
    curG ⟨n - 1, Nat.sub_lt_left_of_lt_add h1.1 (Nat.add_comm gold.nReg 1 ▸ Nat.lt_succ_of_le h1.2)⟩
  else if h2 : gold.nReg + 1 ≤ n ∧ n ≤ gold.nReg + impl.nReg then
    curI ⟨n - gold.nReg - 1, (Nat.sub_sub n gold.nReg 1).symm ▸
      Nat.sub_lt_left_of_lt_add h2.1
        (Nat.add_right_comm gold.nReg impl.nReg 1 ▸ Nat.lt_succ_of_le h2.2)⟩
  else 0

private theorem unroll_atom_le {gold impl : SeqCircuit} {t m : Nat} (ht : t < m)
    (i : Fin gold.nIn) :
    gold.nReg + impl.nReg + t * gold.nIn + 1 + i.val ≤ gold.nReg + impl.nReg + m * gold.nIn := by
  rw [add_one_add_rearr]; exact add_succ_add_le (mul_add_lt_mul ht i.isLt)

theorem stepCircAtomLits_lt {c : SeqCircuit} (gold impl : SeqCircuit)
    (t m : Nat) (ht : t < m) (inIdx : Fin c.nIn → Fin gold.nIn)
    (curSt : Fin c.nReg → UInt32) (A N : Nat) (hA : gold.nReg + impl.nReg + m * gold.nIn ≤ A)
    (hBound : 2 * (A + 1 + N) < 4294967296) (hSt : ∀ i, (curSt i >>> 1).toNat < A + 1 + N)
    (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ c.nIn + c.nReg) :
    (stepCircAtomLits gold impl t inIdx curSt n >>> 1).toNat < A + 1 + N := by
  dsimp only [stepCircAtomLits]; split
  · next hn1 =>
    have hlt : gold.nReg + impl.nReg + t * gold.nIn + 1 +
        (inIdx ⟨n - 1, sub_one_lt hn1.1 hn1.2⟩).val < A + 1 + N :=
      Nat.lt_of_le_of_lt (Nat.le_trans (unroll_atom_le ht _) hA)
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self A) (Nat.le_add_right _ N))
    rw [lsr1_u32_two_mul_lt hlt hBound]; exact hlt
  · next hn1 =>
    have hge : c.nIn + 1 ≤ n := Nat.lt_of_not_ge (fun hle => hn1 ⟨h1, hle⟩)
    simp only [hge, h2, and_self, ↓reduceDIte]; exact hSt _

theorem stepRelAtomLits_lt (gold impl : SeqCircuit)
    (curG : Fin gold.nReg → UInt32) (curI : Fin impl.nReg → UInt32) (bound : Nat)
    (hG : ∀ i, (curG i >>> 1).toNat < bound) (hI : ∀ i, (curI i >>> 1).toNat < bound)
    (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ gold.nReg + impl.nReg) :
    (stepRelAtomLits gold impl curG curI n >>> 1).toNat < bound := by
  dsimp only [stepRelAtomLits]
  by_cases hn1 : 1 ≤ n ∧ n ≤ gold.nReg
  · simp only [hn1]; exact hG ⟨n - 1, sub_one_lt hn1.1 hn1.2⟩
  · have hn2 : gold.nReg + 1 ≤ n ∧ n ≤ gold.nReg + impl.nReg :=
      ⟨Nat.lt_of_not_ge (fun hle => hn1 ⟨h1, hle⟩), h2⟩
    simp only [hn1, hn2, ↓reduceDIte]; exact hI ⟨n - gold.nReg - 1, sub_sub_one_lt hn2.1 hn2.2⟩

/-- Result of embedding one transition step `(gold, impl)` at step `t`. -/
structure StepEmbedRes (gold impl : SeqCircuit) where
  aig : Aig
  guardLit : UInt32
  nextG : Fin gold.nReg → UInt32
  nextI : Fin impl.nReg → UInt32
  outG : Fin gold.nOut → UInt32
  outI : Fin gold.nOut → UInt32

/-- Shared single-step AIG embedding for both `unrollBaseLoop` and `unrollStepLoop`. -/
def embedCircStep {gold impl : SeqCircuit}
    (caG : CircuitAig gold) (caI : CircuitAig impl)
    (hIn : impl.nIn = gold.nIn) (hOut : impl.nOut = gold.nOut)
    (g : Aig) (guard : UInt32) (curG : Fin gold.nReg → UInt32) (curI : Fin impl.nReg → UInt32)
    (t : Nat) : StepEmbedRes gold impl :=
  let resG := appendSubAig g caG.aig (stepCircAtomLits gold impl t (fun i => i) curG)
  let resI := appendSubAig resG.1 caI.aig (stepCircAtomLits gold impl t (fun i => i.cast hIn) curI)
  let pAss := resI.1.pushNode (resG.2 caG.assumeLit) (resI.2 caI.assumeLit)
  let pGd := pAss.1.pushNode guard pAss.2
  { aig := pGd.1, guardLit := pGd.2
    nextG := fun i => resG.2 (caG.nextLits i), nextI := fun i => resI.2 (caI.nextLits i)
    outG := fun j => resG.2 (caG.outLits j)
    outI := fun j => resI.2 (caI.outLits (j.cast hOut.symm)) }

theorem eval_stepCircAtomLits {c : SeqCircuit} {gold impl : SeqCircuit}
    {g : Aig} (ρ : Nat → Bool) (t : Nat)
    (inIdx : Fin c.nIn → Fin gold.nIn) (curSt : Fin c.nReg → UInt32)
    (inpG : Bits gold.nIn) (stC : Bits c.nReg)
    (hInEq : ∀ i : Fin c.nIn,
      g.evalLit ρ (UInt32.ofNat (2 *
        (gold.nReg + impl.nReg + t * gold.nIn + 1 + (inIdx i).val))) = inpG (inIdx i))
    (hStEq : ∀ i : Fin c.nReg, g.evalLit ρ (curSt i) = stC i)
    (n : Nat) (hn1 : 1 ≤ n) (hn2 : n ≤ c.nIn + c.nReg) :
    g.evalLit ρ (stepCircAtomLits gold impl t inIdx curSt n) =
      circEnv (fun i => inpG (inIdx i)) stC n := by
  dsimp only [stepCircAtomLits, circEnv]
  by_cases h1 : 1 ≤ n ∧ n ≤ c.nIn
  · simp only [h1]; exact hInEq ⟨n - 1, sub_one_lt h1.1 h1.2⟩
  · have h2 : c.nIn + 1 ≤ n ∧ n ≤ c.nIn + c.nReg :=
      ⟨Nat.lt_of_not_ge (fun hle => h1 ⟨hn1, hle⟩), hn2⟩
    simp only [h1, h2, ↓reduceDIte]; exact hStEq ⟨n - c.nIn - 1, sub_sub_one_lt h2.1 h2.2⟩

theorem eval_stepRelAtomLits {gold impl : SeqCircuit} {g : Aig} (ρ : Nat → Bool)
    (curG : Fin gold.nReg → UInt32) (curI : Fin impl.nReg → UInt32)
    (sG : Bits gold.nReg) (sI : Bits impl.nReg)
    (hG : ∀ i, g.evalLit ρ (curG i) = sG i) (hI : ∀ i, g.evalLit ρ (curI i) = sI i)
    (n : Nat) (hn1 : 1 ≤ n) (hn2 : n ≤ gold.nReg + impl.nReg) :
    g.evalLit ρ (stepRelAtomLits gold impl curG curI n) = pairRegEnv sG sI n := by
  dsimp only [stepRelAtomLits, pairRegEnv]
  by_cases h1 : 1 ≤ n ∧ n ≤ gold.nReg
  · simp only [h1]; exact hG ⟨n - 1, sub_one_lt h1.1 h1.2⟩
  · have h2 : gold.nReg + 1 ≤ n ∧ n ≤ gold.nReg + impl.nReg :=
      ⟨Nat.lt_of_not_ge (fun hle => h1 ⟨hn1, hle⟩), hn2⟩
    simp only [h1, h2, ↓reduceDIte]; exact hI ⟨n - gold.nReg - 1, sub_sub_one_lt h2.1 h2.2⟩

theorem eval_unroll_in_atom {gold impl : SeqCircuit} {g : Aig}
    (ρ : Nat → Bool) {m : Nat} (hA : g.A = gold.nReg + impl.nReg + m * gold.nIn)
    (hb : 2 * (g.A + 1) < 4294967296) (t : Nat) (ht : t < m) (i : Fin gold.nIn) :
    g.evalLit ρ (UInt32.ofNat (2 * (gold.nReg + impl.nReg + t * gold.nIn + 1 + i.val))) =
      (kUnrollDecode gold impl m ρ).2.2 ⟨t, ht⟩ i := by
  rw [eval_atom_two_mul ρ (Nat.le_trans (Nat.le_add_left 1 _) (Nat.le_add_right _ _))
    (hA ▸ unroll_atom_le ht i) hb]; rfl

private theorem pushAssGuard_spec {g gG gI : Aig} (hextG : g ≤ gG) (hextGI : gG ≤ gI) (hwfI : gI.Wf)
    {guard aG aI : UInt32} (hGd : (guard >>> 1).toNat < g.A + 1 + g.nodes.size)
    (haG : (aG >>> 1).toNat < gG.A + 1 + gG.nodes.size)
    (haI : (aI >>> 1).toNat < gI.A + 1 + gI.nodes.size)
    (hb : 2 * (gI.A + 1 + gI.nodes.size + 1) < 4294967296) :
    let pAss := gI.pushNode aG aI; let pGd := pAss.1.pushNode guard pAss.2
    pGd.1.A = gI.A ∧ pGd.1.nodes.size = gI.nodes.size + 2 ∧
    g ≤ pGd.1 ∧ gG ≤ pGd.1 ∧ gI ≤ pGd.1 ∧ pGd.1.Wf ∧
    (pGd.2 >>> 1).toNat < pGd.1.A + 1 + pGd.1.nodes.size ∧
    ∀ ρ, pGd.1.evalLit ρ pGd.2 = (g.evalLit ρ guard && (gG.evalLit ρ aG && gI.evalLit ρ aI)) := by
  let pAss := gI.pushNode aG aI; have hExtI := Aig.extends_trans hextG hextGI
  have hExtAss : gI ≤ pAss.1 := Aig.pushNode_extends gI aG aI
  have hExtIGd := Aig.extends_trans hExtAss (Aig.pushNode_extends pAss.1 guard pAss.2)
  have haGI := AigGrind.aig_extends_lit_lt hextGI haG
  have hwfAss : pAss.1.Wf := Aig.pushNode_wf hwfI haGI haI
  have hGdAss := AigGrind.aig_extends_lit_lt (Aig.extends_trans hExtI hExtAss) hGd
  have hb0 := two_mul_le_lt (Nat.le_succ _) hb
  have hb1 : 2 * (pAss.1.A + 1 + pAss.1.nodes.size) < 4294967296 := by
    rw [AigGrind.aig_pushNode_A, AigGrind.aig_pushNode_nodes_size, ← Nat.add_assoc]; exact hb
  have hpAssLt := pushNode_out_lt (g := gI) (lhs := aG) (rhs := aI) hb0
  refine ⟨rfl, by rw [AigGrind.aig_pushNode_nodes_size, AigGrind.aig_pushNode_nodes_size],
    Aig.extends_trans hExtI hExtIGd, Aig.extends_trans hextGI hExtIGd, hExtIGd,
    Aig.pushNode_wf hwfAss hGdAss hpAssLt, pushNode_out_lt hb1, fun ρ => ?_⟩
  rw [Aig.pushNode_evalLit hwfAss ρ hGdAss hpAssLt hb1,
    Aig.evalLit_extend_node (Aig.extends_trans hExtI hExtAss) hGd,
    Aig.pushNode_evalLit hwfI ρ haGI haI hb0, Aig.evalLit_extend_node hextGI haG]

theorem embedCircStep_spec {gold impl : SeqCircuit}
    (caG : CircuitAig gold) (caI : CircuitAig impl)
    (hIn : impl.nIn = gold.nIn) (hOut : impl.nOut = gold.nOut)
    {g : Aig} (hwf : g.Wf) (ρ : Nat → Bool) {guard : UInt32}
    {curG : Fin gold.nReg → UInt32} {curI : Fin impl.nReg → UInt32} {t m : Nat} (ht : t < m)
    (hA : g.A = gold.nReg + impl.nReg + m * gold.nIn)
    (hGd : (guard >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hCG : ∀ i, (curG i >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hCI : ∀ i, (curI i >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hBound : 2 * (g.A + 1 + g.nodes.size +
      (caG.aig.nodes.size + caI.aig.nodes.size + 2)) < 4294967296)
    (inp : Bits gold.nIn) (sG : Bits gold.nReg) (sI : Bits impl.nReg)
    (hInEq : ∀ i : Fin gold.nIn,
      g.evalLit ρ (UInt32.ofNat (2 * (gold.nReg + impl.nReg + t * gold.nIn + 1 + i.val))) = inp i)
    (hStG : g.evalLit ρ guard = true → ∀ i, g.evalLit ρ (curG i) = sG i)
    (hStI : g.evalLit ρ guard = true → ∀ i, g.evalLit ρ (curI i) = sI i) :
    let emb := embedCircStep caG caI hIn hOut g guard curG curI t
    let inpI := Bits.cast hIn.symm inp
    emb.aig.A = g.A ∧
    emb.aig.nodes.size = g.nodes.size + caG.aig.nodes.size + caI.aig.nodes.size + 2 ∧
    g ≤ emb.aig ∧ emb.aig.Wf ∧
    (emb.guardLit >>> 1).toNat < emb.aig.A + 1 + emb.aig.nodes.size ∧
    (∀ i, (emb.nextG i >>> 1).toNat < emb.aig.A + 1 + emb.aig.nodes.size) ∧
    (∀ i, (emb.nextI i >>> 1).toNat < emb.aig.A + 1 + emb.aig.nodes.size) ∧
    (∀ j : Fin gold.nOut, (emb.outG j >>> 1).toNat < emb.aig.A + 1 + emb.aig.nodes.size) ∧
    (∀ j : Fin gold.nOut, (emb.outI j >>> 1).toNat < emb.aig.A + 1 + emb.aig.nodes.size) ∧
    (emb.aig.evalLit ρ emb.guardLit = true ↔
      (g.evalLit ρ guard = true ∧ gold.assume inp sG ∧ impl.assume inpI sI)) ∧
    (g.evalLit ρ guard = true → gold.assume inp sG →
      (∀ i, emb.aig.evalLit ρ (emb.nextG i) = gold.nextState inp sG i) ∧
      (∀ j, emb.aig.evalLit ρ (emb.outG j) = gold.outFn inp sG j)) ∧
    (g.evalLit ρ guard = true → impl.assume inpI sI →
      (∀ i, emb.aig.evalLit ρ (emb.nextI i) = impl.nextState inpI sI i) ∧
      (∀ j : Fin gold.nOut,
        emb.aig.evalLit ρ (emb.outI j) = Bits.cast hOut (impl.outFn inpI sI) j)) := by
  let resG := appendSubAig g caG.aig (stepCircAtomLits gold impl t (fun i => i) curG)
  have hbBase := two_mul_le_lt (Nat.le_add_right _ _) hBound
  have hbG : 2 * (g.A + 1 + g.nodes.size + caG.aig.nodes.size) < 4294967296 := two_mul_le_lt
    (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) _) hBound
  have hAtomsG : ∀ n, 1 ≤ n → n ≤ caG.aig.A →
      (stepCircAtomLits gold impl t (fun i => i) curG n >>> 1).toNat < g.A + 1 + g.nodes.size :=
    fun n h1 h2 => stepCircAtomLits_lt gold impl t m ht _ curG g.A g.nodes.size
      (Nat.le_of_eq hA.symm) hbBase hCG n h1 (caG.atoms_ok ▸ h2)
  have hAG := appendSubAig_A g caG.aig (stepCircAtomLits gold impl t (fun i => i) curG)
  have hSzG := appendSubAig_size g caG.aig (stepCircAtomLits gold impl t (fun i => i) curG)
  have hWfG := appendSubAig_wf hwf caG.wf hAtomsG hbG
  have hExtG := appendSubAig_extends g caG.aig (stepCircAtomLits gold impl t (fun i => i) curG)
  let resI := appendSubAig resG.1 caI.aig (stepCircAtomLits gold impl t (fun i => i.cast hIn) curI)
  have hbI0 : 2 * (resG.1.A + 1 + resG.1.nodes.size + caI.aig.nodes.size) < 4294967296 := by
    rw [hAG, hSzG, ← Nat.add_assoc (g.A + 1), Nat.add_assoc (g.A + 1 + g.nodes.size)]
    exact two_mul_le_lt (Nat.add_le_add_left (Nat.le_add_right _ 2) _) hBound
  have hAtomsI : ∀ n, 1 ≤ n → n ≤ caI.aig.A →
      (stepCircAtomLits gold impl t (fun i => i.cast hIn) curI n >>> 1).toNat <
        resG.1.A + 1 + resG.1.nodes.size :=
    fun n h1 h2 => stepCircAtomLits_lt gold impl t m ht (fun i => i.cast hIn) curI
      resG.1.A resG.1.nodes.size (Nat.le_of_eq (hAG.trans hA).symm)
      (by rw [hAG, hSzG, ← Nat.add_assoc]; exact hbG)
      (fun i => AigGrind.aig_extends_lit_lt hExtG (hCI i)) n h1 (caI.atoms_ok ▸ h2)
  have hAI : resI.1.A = g.A := (appendSubAig_A _ _ _).trans hAG
  have hSzI : resI.1.nodes.size = g.nodes.size + caG.aig.nodes.size + caI.aig.nodes.size := by
    rw [appendSubAig_size, hSzG]
  have hWfI := appendSubAig_wf hWfG caI.wf hAtomsI hbI0
  have hEvLitG : g.evalLit ρ guard = true →
      ∀ l : UInt32, (l >>> 1).toNat < caG.aig.A + 1 + caG.aig.nodes.size →
      resG.1.evalLit ρ (resG.2 l) = caG.aig.evalLit (circEnv inp sG) l := fun hGdT l hl => by
    rw [show resG.1.evalLit ρ (resG.2 l) = _ from appendSubAig_evalLit hwf caG.wf ρ hAtomsG hbG hl]
    refine evalLit_congr_atoms (fun n h1 h2 => ?_) l; simp only [h1, h2, and_self, ↓reduceIte]
    exact eval_stepCircAtomLits ρ t (fun i => i) curG inp sG hInEq (hStG hGdT) n h1
      (caG.atoms_ok ▸ h2)
  have hEvLitI : g.evalLit ρ guard = true →
      ∀ l : UInt32, (l >>> 1).toNat < caI.aig.A + 1 + caI.aig.nodes.size →
      resI.1.evalLit ρ (resI.2 l) = caI.aig.evalLit (circEnv (Bits.cast hIn.symm inp) sI) l :=
    fun hGdT l hl => by
      rw [show resI.1.evalLit ρ (resI.2 l) = _ from
        appendSubAig_evalLit hWfG caI.wf ρ hAtomsI hbI0 hl]
      refine evalLit_congr_atoms (fun n h1 h2 => ?_) l; simp only [h1, h2, and_self, ↓reduceIte]
      have hInI : ∀ i : Fin impl.nIn, resG.1.evalLit ρ (UInt32.ofNat
          (2 * (gold.nReg + impl.nReg + t * gold.nIn + 1 + (i.cast hIn).val))) =
          inp (i.cast hIn) := fun i => by
        have hlt : gold.nReg + impl.nReg + t * gold.nIn + 1 + (i.cast hIn).val <
            g.A + 1 + g.nodes.size :=
          Nat.lt_of_le_of_lt (hA ▸ unroll_atom_le ht (i.cast hIn))
            (Nat.lt_of_lt_of_le (Nat.lt_succ_self g.A) (Nat.le_add_right _ _))
        rw [Aig.evalLit_extend_node hExtG (by rw [lsr1_u32_two_mul_lt hlt hbBase]; exact hlt)]
        exact hInEq (i.cast hIn)
      exact eval_stepCircAtomLits ρ t (fun i => i.cast hIn) curI inp sI hInI
        (fun i => (Aig.evalLit_extend_node hExtG (hCI i)).trans (hStI hGdT i)) n h1
        (caI.atoms_ok ▸ h2)
  have hbTail : 2 * (resI.1.A + 1 + resI.1.nodes.size + 1) < 4294967296 := by
    rw [hAI, hSzI, ← Nat.add_assoc (g.A + 1), ← Nat.add_assoc (g.A + 1),
      Nat.add_assoc (g.A + 1 + g.nodes.size), Nat.add_assoc (g.A + 1 + g.nodes.size)]
    exact two_mul_le_lt (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
      (by decide : 1 ≤ 2) _) _) _) hBound
  rcases pushAssGuard_spec hExtG (appendSubAig_extends _ _ _) hWfI hGd
    (appendSubAig_remap_lt hAtomsG hbG caG.assumeLit_wf)
    (appendSubAig_remap_lt hAtomsI hbI0 caI.assumeLit_wf) hbTail with
    ⟨hAGd, hSzGd, hExtgGd, hExtGGd, hExtIGd, hWfGd, hGdOutLt, hGdEv⟩
  have hrG {l : UInt32} (hl : (l >>> 1).toNat < caG.aig.A + 1 + caG.aig.nodes.size) :=
    AigGrind.aig_extends_lit_lt hExtGGd (appendSubAig_remap_lt hAtomsG hbG hl)
  have hrI {l : UInt32} (hl : (l >>> 1).toNat < caI.aig.A + 1 + caI.aig.nodes.size) :=
    AigGrind.aig_extends_lit_lt hExtIGd (appendSubAig_remap_lt hAtomsI hbI0 hl)
  have hevG (hGdT : g.evalLit ρ guard = true) {l : UInt32}
      (hl : (l >>> 1).toNat < caG.aig.A + 1 + caG.aig.nodes.size) :=
    (Aig.evalLit_extend_node hExtGGd (appendSubAig_remap_lt hAtomsG hbG hl)).trans
      (hEvLitG hGdT l hl)
  have hevI (hGdT : g.evalLit ρ guard = true) {l : UInt32}
      (hl : (l >>> 1).toNat < caI.aig.A + 1 + caI.aig.nodes.size) :=
    (Aig.evalLit_extend_node hExtIGd (appendSubAig_remap_lt hAtomsI hbI0 hl)).trans
      (hEvLitI hGdT l hl)
  dsimp only [embedCircStep]
  refine ⟨hAGd.trans hAI, by rw [hSzGd, hSzI], hExtgGd, hWfGd, hGdOutLt,
    fun i => hrG (caG.nextLits_wf i), fun i => hrI (caI.nextLits_wf i),
    fun j => hrG (caG.outLits_wf j), fun j => hrI (caI.outLits_wf _), ?_,
    fun hGdT hAGOk => ⟨fun i => (hevG hGdT (caG.nextLits_wf i)).trans (caG.next_ok _ _ i hAGOk),
                       fun j => (hevG hGdT (caG.outLits_wf j)).trans (caG.out_ok _ _ j hAGOk)⟩,
    fun hGdT hAIOk => ⟨fun i => (hevI hGdT (caI.nextLits_wf i)).trans (caI.next_ok _ _ i hAIOk),
                       fun j => (hevI hGdT (caI.outLits_wf _)).trans (caI.out_ok _ _ _ hAIOk)⟩⟩
  rw [hGdEv ρ, Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨fun ⟨hT, h1, h2⟩ =>
    ⟨hT, (caG.assume_ok _ _).mp ((hEvLitG hT _ caG.assumeLit_wf) ▸ h1),
         (caI.assume_ok _ _).mp ((hEvLitI hT _ caI.assumeLit_wf) ▸ h2)⟩,
    fun ⟨hT, h1, h2⟩ =>
    ⟨hT, (hEvLitG hT _ caG.assumeLit_wf).trans ((caG.assume_ok _ _).mpr h1),
         (hEvLitI hT _ caI.assumeLit_wf).trans ((caI.assume_ok _ _).mpr h2)⟩⟩

end

end LeanQbe.T.Examples.Cec.Seq
