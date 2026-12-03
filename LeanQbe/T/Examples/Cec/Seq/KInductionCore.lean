/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Cec.Ref.Miter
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

@[expose] public section

/-! ## 1. Finite Input Windows, Trace Shifting & `k`-Induction -/

/-- Extend a finite `m`-cycle input window `inps : Fin m → Bits n` to an infinite trace
by padding steps `t ≥ m` with zeros. -/
def padInputs {n m : Nat} (inps : Fin m → Bits n) (t : Nat) : Bits n :=
  if h : t < m then inps ⟨t, h⟩ else Bits.zero n

@[simp] theorem padInputs_lt {n m : Nat} (inps : Fin m → Bits n) {t : Nat} (ht : t < m) :
    padInputs inps t = inps ⟨t, ht⟩ := by
  simp [padInputs, ht]

theorem stateAt_congr_lt (c : SeqCircuit) (s0 : Bits c.nReg)
    {tr1 tr2 : Nat → Bits c.nIn} (t : Nat)
    (h : ∀ j, j < t → tr1 j = tr2 j) :
    stateAt c s0 tr1 t = stateAt c s0 tr2 t := by
  induction t with
  | zero => rfl
  | succ k ih =>
    simp only [stateAt_succ]
    rw [h k (Nat.lt_succ_self k), ih (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self k)))]

theorem stateAt_shift (c : SeqCircuit) (s0 : Bits c.nReg) (tr : Nat → Bits c.nIn)
    (m t : Nat) :
    stateAt c s0 tr (m + t) =
      stateAt c (stateAt c s0 tr m) (fun j => tr (m + j)) t := by
  induction t with
  | zero => rfl
  | succ k ih =>
    rw [show m + (k + 1) = (m + k) + 1 by omega, stateAt_succ, stateAt_succ, ih]

private theorem strong_nat_ind_k (P : Nat → Prop)
    (h : ∀ n, (∀ m, m < n → P m) → P n) (n : Nat) : P n := by
  have hall : ∀ b m, m ≤ b → P m := by
    intro b
    induction b with
    | zero => intro m hm; exact h m (fun _ hlt => by omega)
    | succ b ih => intro m hm; exact h m (fun j hj => ih j (by omega))
  exact hall n n (Nat.le_refl n)

/-- `k`-step base condition with optional auxiliary state invariant `Inv`: starting from
valid initial states satisfying `initRel`, for any `k` assumed input cycles `0 .. k - 1`,
primary outputs match and `Inv` holds at every cycle `t < k`. -/
def KIndBase (gold impl : SeqCircuit)
    (hIn : impl.nIn = gold.nIn) (hOut : impl.nOut = gold.nOut)
    (initRel : Bits gold.nReg → Bits impl.nReg → Prop) (k : Nat)
    (Inv : Bits gold.nReg → Bits impl.nReg → Prop := fun _ _ => True) : Prop :=
  ∀ (sG0 : Bits gold.nReg) (sI0 : Bits impl.nReg) (inps : Fin k → Bits gold.nIn),
    gold.initOk sG0 →
    impl.initOk sI0 →
    initRel sG0 sI0 →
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

/-- Invariant-strengthened `k`-induction: for any `k ≥ 1`, `KIndBase` and `KIndStep`
with auxiliary invariant `Inv` prove both unbounded cycle-for-cycle output equivalence and
invariance of `Inv` at all `t : Nat`. -/
theorem kInduction_with_inv_all {gold impl : SeqCircuit}
    {hIn : impl.nIn = gold.nIn} {hOut : impl.nOut = gold.nOut}
    {initRel : Bits gold.nReg → Bits impl.nReg → Prop} {k : Nat}
    (Inv : Bits gold.nReg → Bits impl.nReg → Prop)
    (_hk : 1 ≤ k)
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
  intro t
  induction t using strong_nat_ind_k with
  | h t ih =>
    by_cases hlt : t < k
    · let inps : Fin k → Bits gold.nIn := fun j => tr j.val
      let padG := padInputs inps
      let padI := fun j => Bits.cast hIn.symm (padG j)
      have hStG : ∀ j : Nat, j ≤ k → stateAt gold sG0 padG j = stateAt gold sG0 tr j := by
        intro j hj
        apply stateAt_congr_lt
        intro u hu
        simp [padG, inps, Nat.lt_of_lt_of_le hu hj]
      have hStI : ∀ j : Nat, j ≤ k → stateAt impl sI0 padI j = stateAt impl sI0 trI j := by
        intro j hj
        apply stateAt_congr_lt
        intro u hu
        simp [padI, padG, inps, trI, Nat.lt_of_lt_of_le hu hj]
      have hBase := hbase sG0 sI0 inps hInitG hInitI hR0
        (fun j => by
          rw [hStG j.val (Nat.le_of_lt j.isLt)]
          simpa [padG, inps] using hAssG j.val)
        (fun j => by
          rw [hStI j.val (Nat.le_of_lt j.isLt)]
          simpa [padI, padG, inps, trI] using hAssI j.val)
        ⟨t, hlt⟩
      have hG := hStG t (Nat.le_of_lt hlt)
      have hI := hStI t (Nat.le_of_lt hlt)
      have hPin : padG t = tr t := padInputs_lt inps hlt
      have hPinI : padI t = trI t := by simp [padI, hPin, trI]
      dsimp only [runTrace] at hBase ⊢
      change Bits.cast hOut (impl.outFn (padI t) (stateAt impl sI0 padI t)) =
          gold.outFn (padG t) (stateAt gold sG0 padG t) ∧
          Inv (stateAt gold sG0 padG t) (stateAt impl sI0 padI t) at hBase
      rw [hG, hI, hPin, hPinI] at hBase
      exact hBase
    · have hkLe : k ≤ t := Nat.le_of_not_lt hlt
      let m := t - k
      have hmEq : m + k = t := Nat.sub_add_cancel hkLe
      let sGm := stateAt gold sG0 tr m
      let sIm := stateAt impl sI0 trI m
      let inps : Fin (k + 1) → Bits gold.nIn := fun j => tr (m + j.val)
      let padG := padInputs inps
      let padI := fun j => Bits.cast hIn.symm (padG j)
      have hStG : ∀ j : Nat, j ≤ k + 1 →
          stateAt gold sGm padG j = stateAt gold sG0 tr (m + j) := by
        intro j hj
        rw [stateAt_shift gold sG0 tr m j]
        apply stateAt_congr_lt
        intro u hu
        simp [padG, inps, Nat.lt_of_lt_of_le hu hj]
      have hStI : ∀ j : Nat, j ≤ k + 1 →
          stateAt impl sIm padI j = stateAt impl sI0 trI (m + j) := by
        intro j hj
        rw [stateAt_shift impl sI0 trI m j]
        apply stateAt_congr_lt
        intro u hu
        simp [padI, padG, inps, trI, Nat.lt_of_lt_of_le hu hj]
      have hStep := hstep sGm sIm inps
        (fun j => by
          rw [hStG j.val (Nat.le_of_lt j.isLt)]
          simpa [padG, inps] using hAssG (m + j.val))
        (fun j => by
          rw [hStI j.val (Nat.le_of_lt j.isLt)]
          simpa [padI, padG, inps, trI] using hAssI (m + j.val))
        (fun j => by
          have hjLt : m + j.val < t := by omega
          have hIH := ih (m + j.val) hjLt
          have hG := hStG j.val (by omega)
          have hI := hStI j.val (by omega)
          have hPj : padG j.val = tr (m + j.val) :=
            padInputs_lt inps (Nat.lt_succ_of_lt j.isLt)
          have hPjI : padI j.val = trI (m + j.val) := by simp [padI, hPj, trI]
          dsimp only [runTrace] at hIH ⊢
          change Bits.cast hOut (impl.outFn (padI j.val) (stateAt impl sIm padI j.val)) =
            gold.outFn (padG j.val) (stateAt gold sGm padG j.val) ∧
            Inv (stateAt gold sGm padG j.val) (stateAt impl sIm padI j.val)
          rw [hG, hI, hPj, hPjI]
          exact hIH)
      have hGk := hStG k (Nat.le_succ k)
      have hIk := hStI k (Nat.le_succ k)
      have hPin : padG k = tr t := by
        have hkLt : k < k + 1 := Nat.lt_succ_self k
        have h1 : padG k = inps ⟨k, hkLt⟩ := padInputs_lt inps hkLt
        simpa [inps, hmEq] using h1
      have hPinI : padI k = trI t := by simp [padI, hPin, trI]
      dsimp only [runTrace] at hStep ⊢
      change Bits.cast hOut (impl.outFn (padI k) (stateAt impl sIm padI k)) =
          gold.outFn (padG k) (stateAt gold sGm padG k) ∧
          Inv (stateAt gold sGm padG k) (stateAt impl sIm padI k) at hStep
      rw [hGk, hIk, hPin, hPinI, hmEq] at hStep
      exact hStep

/-- Invariant-strengthened `k`-induction implies unbounded `TraceEquiv`. -/
theorem kInduction_with_inv {gold impl : SeqCircuit}
    {hIn : impl.nIn = gold.nIn} {hOut : impl.nOut = gold.nOut}
    {initRel : Bits gold.nReg → Bits impl.nReg → Prop} {k : Nat}
    (Inv : Bits gold.nReg → Bits impl.nReg → Prop)
    (hk : 1 ≤ k)
    (hbase : KIndBase gold impl hIn hOut initRel k Inv)
    (hstep : KIndStep gold impl hIn hOut k Inv) :
    TraceEquiv gold impl hIn hOut initRel := by
  intro sG0 sI0 hInitG hInitI hR0 tr _ hAssG hAssI t
  exact (kInduction_with_inv_all Inv hk hbase hstep hInitG hInitI hR0 tr hAssG hAssI t).1

/-- Core `k`-induction theorem: for any `k ≥ 1`, `KIndBase` and `KIndStep` imply
unbounded cycle-for-cycle `TraceEquiv`. -/
theorem kInduction_implies_traceEquiv {gold impl : SeqCircuit}
    {hIn : impl.nIn = gold.nIn} {hOut : impl.nOut = gold.nOut}
    {initRel : Bits gold.nReg → Bits impl.nReg → Prop} {k : Nat}
    (hk : 1 ≤ k)
    (hbase : KIndBase gold impl hIn hOut initRel k)
    (hstep : KIndStep gold impl hIn hOut k) :
    TraceEquiv gold impl hIn hOut initRel :=
  kInduction_with_inv (fun _ _ => True) hk hbase hstep

/-- 1-step `StepMiterHolds` immediately yields `1`-induction (`KIndBase` + `KIndStep`). -/
theorem stepMiterHolds_implies_kInd1 {gold impl : SeqCircuit}
    {hIn : impl.nIn = gold.nIn} {hOut : impl.nOut = gold.nOut}
    {initRel R Inv : Bits gold.nReg → Bits impl.nReg → Prop}
    (hInit : ∀ sG sI, gold.initOk sG → impl.initOk sI → initRel sG sI → R sG sI ∧ Inv sG sI)
    (hstep : StepMiterHolds gold impl hIn hOut R Inv) :
    KIndBase gold impl hIn hOut initRel 1 (fun sG sI => R sG sI ∧ Inv sG sI) ∧
    KIndStep gold impl hIn hOut 1 (fun sG sI => R sG sI ∧ Inv sG sI) := by
  constructor
  · intro sG0 sI0 inps hIG hII hR0 hAG hAI t
    have ht : t = 0 := by
      rcases t with ⟨tv, htv⟩
      have : tv = 0 := by omega
      subst this; rfl
    subst ht
    have hRI := hInit sG0 sI0 hIG hII hR0
    have hs := hstep (inps 0) sG0 sI0
      (by simpa [padInputs] using hAG 0)
      (by simpa [padInputs] using hAI 0)
      hRI.1 hRI.2
    refine ⟨?_, hRI⟩
    simpa [runTrace, padInputs] using hs.1
  · intro sG sI inps hAG hAI hPrev
    have hRI := (hPrev 0).2
    have hs := hstep (inps 0) sG sI
      (by simpa [padInputs] using hAG 0)
      (by simpa [padInputs] using hAI 0)
      hRI.1 hRI.2
    have hs1 := hstep (inps 1) (gold.nextState (inps 0) sG)
      (impl.nextState (Bits.cast hIn.symm (inps 0)) sI)
      (by simpa [padInputs] using hAG 1)
      (by simpa [padInputs] using hAI 1)
      hs.2.1 hs.2.2
    refine ⟨?_, hs.2.1, hs.2.2⟩
    simpa [runTrace, padInputs] using hs1.1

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
    (sim : GenSimRel gold impl hIn hOut) :
    TraceEquiv gold impl hIn hOut sim.rel := by
  intro sG0 sI0 hIG hII hR0 tr _ hAG hAI t
  have hInv0 := sim.init_ok sG0 sI0 hIG hII hR0
  exact simStep_implies_traceEquiv sim.step_ok sG0 sI0 hIG hII ⟨hR0, hInv0⟩ tr hAG hAI t

/-- Build a `GenSimRel` from a functional state encoder `enc : Bits gold.nReg → Bits impl.nReg`
and an invariant `invG` on golden states. -/
def GenSimRel.ofEnc {gold impl : SeqCircuit}
    {hIn : impl.nIn = gold.nIn} {hOut : impl.nOut = gold.nOut}
    (enc : Bits gold.nReg → Bits impl.nReg)
    (invG : Bits gold.nReg → Prop := fun _ => True)
    (hInit : ∀ sG sI, gold.initOk sG → impl.initOk sI → sI = enc sG → invG sG)
    (hStep : ∀ (inp : Bits gold.nIn) (sG : Bits gold.nReg),
      let inpI := Bits.cast hIn.symm inp
      gold.assume inp sG → impl.assume inpI (enc sG) → invG sG →
      Bits.cast hOut (impl.outFn inpI (enc sG)) = gold.outFn inp sG ∧
      impl.nextState inpI (enc sG) = enc (gold.nextState inp sG) ∧
      invG (gold.nextState inp sG)) :
    GenSimRel gold impl hIn hOut where
  rel := fun sG sI => sI = enc sG
  inv := fun sG _ => invG sG
  init_ok := hInit
  step_ok := by
    intro inp sG sI _ hAG hAI hR hInv
    subst hR
    exact hStep inp sG hAG hAI hInv

/-- Build a `GenSimRel` from a functional state decoder `dec : Bits impl.nReg → Bits gold.nReg`
and an invariant `invI` on implementation states (ideal for binary ↔ one-hot FSM
re-encoding). -/
def GenSimRel.ofDec {gold impl : SeqCircuit}
    {hIn : impl.nIn = gold.nIn} {hOut : impl.nOut = gold.nOut}
    (dec : Bits impl.nReg → Bits gold.nReg)
    (invI : Bits impl.nReg → Prop := fun _ => True)
    (hInit : ∀ sG sI, gold.initOk sG → impl.initOk sI → sG = dec sI → invI sI)
    (hStep : ∀ (inp : Bits gold.nIn) (sI : Bits impl.nReg),
      let inpI := Bits.cast hIn.symm inp
      gold.assume inp (dec sI) → impl.assume inpI sI → invI sI →
      Bits.cast hOut (impl.outFn inpI sI) = gold.outFn inp (dec sI) ∧
      dec (impl.nextState inpI sI) = gold.nextState inp (dec sI) ∧
      invI (impl.nextState inpI sI)) :
    GenSimRel gold impl hIn hOut where
  rel := fun sG sI => sG = dec sI
  inv := fun _ sI => invI sI
  init_ok := hInit
  step_ok := by
    intro inp sG sI _ hAG hAI hR hInv
    subst hR
    have hs := hStep inp sI hAG hAI hInv
    exact ⟨hs.1, hs.2.1.symm, hs.2.2⟩

/-- Embed a `RegCorr` and `StepMiterHolds` into a `GenSimRel`. -/
def GenSimRel.ofRegCorr {gold impl : SeqCircuit}
    {hIn : impl.nIn = gold.nIn} {hOut : impl.nOut = gold.nOut}
    (rc : RegCorr gold.nReg impl.nReg)
    (Inv : Bits gold.nReg → Bits impl.nReg → Prop := fun _ _ => True)
    (hInit : ∀ sG sI, gold.initOk sG → impl.initOk sI → rc.Rel sG sI → Inv sG sI)
    (hStep : StepMiterHolds gold impl hIn hOut rc.Rel Inv) :
    GenSimRel gold impl hIn hOut where
  rel := rc.Rel
  inv := Inv
  init_ok := hInit
  step_ok := hStep

/-- Split the low `a` bits of an `(a + b)`-bit vector. -/
def splitL {a b : Nat} (v : Bits (a + b)) : Bits a :=
  fun i => v ⟨i.val, by omega⟩

/-- Split the high `b` bits of an `(a + b)`-bit vector. -/
def splitR {a b : Nat} (v : Bits (a + b)) : Bits b :=
  fun i => v ⟨a + i.val, by omega⟩

/-- Concatenate `x : Bits a` (low bits) and `y : Bits b` (high bits). -/
def joinBits {a b : Nat} (x : Bits a) (y : Bits b) : Bits (a + b) :=
  fun i => if h : i.val < a then x ⟨i.val, h⟩ else y ⟨i.val - a, by omega⟩

@[simp] theorem splitL_joinBits {a b : Nat} (x : Bits a) (y : Bits b) :
    splitL (joinBits x y) = x := by
  funext i
  simp [splitL, joinBits, i.isLt]

@[simp] theorem splitR_joinBits {a b : Nat} (x : Bits a) (y : Bits b) :
    splitR (joinBits x y) = y := by
  funext i
  dsimp only [splitR, joinBits]
  have hge : ¬ (a + i.val < a) := by omega
  simp only [hge, ↓reduceDIte]
  congr 1
  exact Fin.ext (by dsimp; omega)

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
  nIn := cut.nIn
  nOut := cut.nOut
  nReg := cut.nPre + cut.nRest
  initOk := fun s => cut.initPreOk (splitL s) ∧ cut.initRestOk (splitR s)
  assume := fun inp s => cut.assumeFn inp (cut.gate (splitL s)) (splitR s)
  nextState := fun inp s =>
    let gVal := cut.gate (splitL s)
    let rVal := splitR s
    joinBits (cut.nextPre inp gVal rVal) (cut.nextRest inp gVal rVal)
  outFn := fun inp s => cut.outFn inp (cut.gate (splitL s)) (splitR s)

/-- Sequential circuit with `nGate` registers placed AFTER combinational gate `cut.gate`. -/
def retimeAfterGate (cut : RetimeGateCut) : SeqCircuit where
  nIn := cut.nIn
  nOut := cut.nOut
  nReg := cut.nGate + cut.nRest
  initOk := fun s => cut.initGateOk (splitL s) ∧ cut.initRestOk (splitR s)
  assume := fun inp s => cut.assumeFn inp (splitL s) (splitR s)
  nextState := fun inp s =>
    let gVal := splitL s
    let rVal := splitR s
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

/-- Forward single-gate register retiming simulation (`retimeBeforeGate → retimeAfterGate`). -/
def retimeForwardSim (cut : RetimeGateCut) :
    GenSimRel (retimeBeforeGate cut) (retimeAfterGate cut) rfl rfl where
  rel := retimeForwardRel cut
  init_ok := fun _ _ _ _ _ => trivial
  step_ok := by
    intro inp sG sI inpI _ _ hR _
    rcases hR with ⟨hG, hRst⟩
    have hInp : inpI = inp := rfl
    refine ⟨?_, ⟨?_, ?_⟩, trivial⟩
    · dsimp only [retimeBeforeGate, retimeAfterGate, Bits.cast_rfl]
      rw [hInp, hG, hRst]
    · dsimp only [retimeBeforeGate, retimeAfterGate]
      simp only [splitL_joinBits, hInp, hG, hRst]
    · dsimp only [retimeBeforeGate, retimeAfterGate]
      simp only [splitR_joinBits, hInp, hG, hRst]

/-- Backward single-gate register retiming simulation (`retimeAfterGate → retimeBeforeGate`). -/
def retimeBackwardSim (cut : RetimeGateCut) :
    GenSimRel (retimeAfterGate cut) (retimeBeforeGate cut) rfl rfl where
  rel := retimeBackwardRel cut
  init_ok := fun _ _ _ _ _ => trivial
  step_ok := by
    intro inp sG sI inpI _ _ hR _
    rcases hR with ⟨hG, hRst⟩
    have hInp : inpI = inp := rfl
    refine ⟨?_, ⟨?_, ?_⟩, trivial⟩
    · dsimp only [retimeBeforeGate, retimeAfterGate, Bits.cast_rfl]
      rw [hInp, hG, hRst]
    · dsimp only [retimeBeforeGate, retimeAfterGate]
      simp only [splitL_joinBits, hInp, hG, hRst]
    · dsimp only [retimeBeforeGate, retimeAfterGate]
      simp only [splitR_joinBits, hInp, hG, hRst]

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
    (hc : Bits.cast h u = Bits.cast h v) : u = v := by
  subst h
  exact hc

/-- Forward retiming theorem lifted to arbitrary concrete `SeqCircuit`s `gold, impl`
whose combinational transitions agree with a `RetimeGateCut`. -/
theorem retimeForward_circuit_traceEquiv (cut : RetimeGateCut)
    {gold impl : SeqCircuit}
    (hIn : impl.nIn = gold.nIn) (hOut : impl.nOut = gold.nOut)
    (hInG : gold.nIn = cut.nIn) (hOutG : gold.nOut = cut.nOut)
    (hRegG : gold.nReg = cut.nPre + cut.nRest)
    (hRegI : impl.nReg = cut.nGate + cut.nRest)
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
      (fun sG sI => retimeForwardRel cut (Bits.cast hRegG sG) (Bits.cast hRegI sI)) := by
  let sim : GenSimRel gold impl hIn hOut :=
    { rel := fun sG sI => retimeForwardRel cut (Bits.cast hRegG sG) (Bits.cast hRegI sI)
      init_ok := fun _ _ _ _ _ => trivial
      step_ok := by
        intro inp sG sI inpI hAG hAI hR _
        rcases hR with ⟨hG, hRst⟩
        have hCastIn : Bits.cast (hIn.trans hInG) inpI = Bits.cast hInG inp := by
          funext i; rfl
        refine ⟨?_, ⟨?_, ?_⟩, trivial⟩
        · apply bits_cast_inj hOutG
          have h1 := hOutI_eq inpI sI hAI
          have h2 := hOutG_eq inp sG hAG
          dsimp only [retimeAfterGate, retimeBeforeGate] at h1 h2 ⊢
          rw [hCastIn] at h1
          have h1' : Bits.cast hOutG (Bits.cast hOut (impl.outFn inpI sI)) =
              cut.outFn (Bits.cast hInG inp) (splitL (Bits.cast hRegI sI))
                (splitR (Bits.cast hRegI sI)) := by
            simpa [Bits.cast_cast] using h1
          dsimp only [retimeForwardRel, retimeAfterGate, retimeBeforeGate] at hG hRst
          rw [h1', h2, hG, hRst]
        · have hCastG := hNextG inp sG hAG
          have hCastI := hNextI inpI sI hAI
          dsimp only [retimeAfterGate, retimeBeforeGate] at hCastG hCastI
          rw [hCastIn] at hCastI
          have hL := congrArg splitL hCastI
          have hG' := congrArg splitL hCastG
          simp only [splitL_joinBits] at hL hG'
          dsimp only [retimeForwardRel, retimeAfterGate, retimeBeforeGate] at hG hRst ⊢
          rw [hL, hG', hG, hRst]
        · have hCastG := hNextG inp sG hAG
          have hCastI := hNextI inpI sI hAI
          dsimp only [retimeAfterGate, retimeBeforeGate] at hCastG hCastI
          rw [hCastIn] at hCastI
          have hL := congrArg splitR hCastI
          have hG' := congrArg splitR hCastG
          simp only [splitR_joinBits] at hL hG'
          dsimp only [retimeForwardRel, retimeAfterGate, retimeBeforeGate] at hG hRst ⊢
          rw [hL, hG', hG, hRst] }
  exact genSim_implies_traceEquiv sim

/-- Backward retiming theorem lifted to arbitrary concrete `SeqCircuit`s `gold, impl`
whose combinational transitions agree with a `RetimeGateCut`. -/
theorem retimeBackward_circuit_traceEquiv (cut : RetimeGateCut)
    {gold impl : SeqCircuit}
    (hIn : impl.nIn = gold.nIn) (hOut : impl.nOut = gold.nOut)
    (hInG : gold.nIn = cut.nIn) (hOutG : gold.nOut = cut.nOut)
    (hRegG : gold.nReg = cut.nGate + cut.nRest)
    (hRegI : impl.nReg = cut.nPre + cut.nRest)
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
      (fun sG sI => retimeBackwardRel cut (Bits.cast hRegG sG) (Bits.cast hRegI sI)) := by
  let sim : GenSimRel gold impl hIn hOut :=
    { rel := fun sG sI => retimeBackwardRel cut (Bits.cast hRegG sG) (Bits.cast hRegI sI)
      init_ok := fun _ _ _ _ _ => trivial
      step_ok := by
        intro inp sG sI inpI hAG hAI hR _
        rcases hR with ⟨hG, hRst⟩
        have hCastIn : Bits.cast (hIn.trans hInG) inpI = Bits.cast hInG inp := by
          funext i; rfl
        refine ⟨?_, ⟨?_, ?_⟩, trivial⟩
        · apply bits_cast_inj hOutG
          have h1 := hOutI_eq inpI sI hAI
          have h2 := hOutG_eq inp sG hAG
          dsimp only [retimeAfterGate, retimeBeforeGate] at h1 h2 ⊢
          rw [hCastIn] at h1
          have h1' : Bits.cast hOutG (Bits.cast hOut (impl.outFn inpI sI)) =
              cut.outFn (Bits.cast hInG inp) (cut.gate (splitL (Bits.cast hRegI sI)))
                (splitR (Bits.cast hRegI sI)) := by
            simpa [Bits.cast_cast] using h1
          dsimp only [retimeBackwardRel, retimeAfterGate, retimeBeforeGate] at hG hRst
          rw [h1', h2, hG, hRst]
        · have hCastG := hNextG inp sG hAG
          have hCastI := hNextI inpI sI hAI
          dsimp only [retimeAfterGate, retimeBeforeGate] at hCastG hCastI
          rw [hCastIn] at hCastI
          have hL := congrArg splitL hCastI
          have hG' := congrArg splitL hCastG
          simp only [splitL_joinBits] at hL hG'
          dsimp only [retimeBackwardRel, retimeAfterGate, retimeBeforeGate] at hG hRst ⊢
          rw [hL, hG', hG, hRst]
        · have hCastG := hNextG inp sG hAG
          have hCastI := hNextI inpI sI hAI
          dsimp only [retimeAfterGate, retimeBeforeGate] at hCastG hCastI
          rw [hCastIn] at hCastI
          have hL := congrArg splitR hCastI
          have hG' := congrArg splitR hCastG
          simp only [splitR_joinBits] at hL hG'
          dsimp only [retimeBackwardRel, retimeAfterGate, retimeBeforeGate] at hG hRst ⊢
          rw [hL, hG', hG, hRst] }
  exact genSim_implies_traceEquiv sim

/-! ## 3. Single-Copy Circuit AIG & Unrolled Atom Encoding/Decoding -/

/-- Canonical atom assignment for a single-copy `CircuitAig`: atoms `1..c.nIn` carry
primary inputs and atoms `c.nIn+1..c.nIn+c.nReg` carry state registers. -/
def circEnv {c : SeqCircuit} (inp : Bits c.nIn) (st : Bits c.nReg) (n : Nat) : Bool :=
  if _h1 : 1 ≤ n ∧ n ≤ c.nIn then
    inp ⟨n - 1, by omega⟩
  else if _h2 : c.nIn + 1 ≤ n ∧ n ≤ c.nIn + c.nReg then
    st ⟨n - c.nIn - 1, by omega⟩
  else
    false

/-- Canonical atom assignment for a 2-circuit state relation `StateRelAig`:
atoms `1..gold.nReg` carry `sG` and `gold.nReg+1..gold.nReg+impl.nReg` carry `sI`. -/
def pairRegEnv {gold impl : SeqCircuit} (sG : Bits gold.nReg) (sI : Bits impl.nReg)
    (n : Nat) : Bool :=
  if _h1 : 1 ≤ n ∧ n ≤ gold.nReg then
    sG ⟨n - 1, by omega⟩
  else if _h2 : gold.nReg + 1 ≤ n ∧ n ≤ gold.nReg + impl.nReg then
    sI ⟨n - gold.nReg - 1, by omega⟩
  else
    false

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
  rel_ok : ∀ sG sI,
    aig.evalLit (pairRegEnv sG sI) relLit = true ↔ R sG sI

/-- Canonical atom assignment for an `m`-step unrolled AIG miter:
- `1..gold.nReg` ↦ initial `sG`
- `gold.nReg+1..gold.nReg+impl.nReg` ↦ initial `sI`
- `gold.nReg+impl.nReg + t * gold.nIn + 1 + i` (`t < m`, `i < gold.nIn`) ↦ `inps t i`. -/
def kUnrollEnv {gold impl : SeqCircuit} {m : Nat}
    (sG : Bits gold.nReg) (sI : Bits impl.nReg) (inps : Fin m → Bits gold.nIn)
    (n : Nat) : Bool :=
  if _h1 : 1 ≤ n ∧ n ≤ gold.nReg then
    sG ⟨n - 1, by omega⟩
  else if _h2 : gold.nReg + 1 ≤ n ∧ n ≤ gold.nReg + impl.nReg then
    sI ⟨n - gold.nReg - 1, by omega⟩
  else if _h3 : gold.nReg + impl.nReg + 1 ≤ n ∧ n ≤ gold.nReg + impl.nReg + m * gold.nIn then
    if hPos : gold.nIn = 0 then false
    else
      let off := n - (gold.nReg + impl.nReg + 1)
      let t := off / gold.nIn
      let i := off % gold.nIn
      if ht : t < m then
        inps ⟨t, ht⟩ ⟨i, Nat.mod_lt _ (Nat.pos_of_ne_zero hPos)⟩
      else false
  else
    false

/-- Decode an arbitrary AIG atom assignment `ρ : Nat → Bool` into `(sG, sI, inps)`. -/
def kUnrollDecode (gold impl : SeqCircuit) (m : Nat) (ρ : Nat → Bool) :
    Bits gold.nReg × Bits impl.nReg × (Fin m → Bits gold.nIn) :=
  let sG : Bits gold.nReg := fun i => ρ (1 + i.val)
  let sI : Bits impl.nReg := fun i => ρ (gold.nReg + 1 + i.val)
  let inps : Fin m → Bits gold.nIn := fun t i =>
    ρ (gold.nReg + impl.nReg + t.val * gold.nIn + 1 + i.val)
  (sG, sI, inps)

theorem kUnrollDecode_kUnrollEnv {gold impl : SeqCircuit} {m : Nat}
    (sG : Bits gold.nReg) (sI : Bits impl.nReg) (inps : Fin m → Bits gold.nIn) :
    kUnrollDecode gold impl m (kUnrollEnv sG sI inps) = (sG, sI, inps) := by
  dsimp only [kUnrollDecode]
  have hG : (fun i : Fin gold.nReg => kUnrollEnv sG sI inps (1 + i.val)) = sG := by
    funext i
    have h1 : 1 ≤ 1 + i.val ∧ 1 + i.val ≤ gold.nReg := ⟨by omega, by omega⟩
    dsimp only [kUnrollEnv]
    rw [dite_eq_left h1]
    congr 1; exact Fin.ext (by dsimp; omega)
  have hI : (fun i : Fin impl.nReg => kUnrollEnv sG sI inps (gold.nReg + 1 + i.val)) = sI := by
    funext i
    have hn1 : ¬ (1 ≤ gold.nReg + 1 + i.val ∧ gold.nReg + 1 + i.val ≤ gold.nReg) := by omega
    have h2 : gold.nReg + 1 ≤ gold.nReg + 1 + i.val ∧
        gold.nReg + 1 + i.val ≤ gold.nReg + impl.nReg := by omega
    dsimp only [kUnrollEnv]
    rw [dite_eq_right hn1, dite_eq_left h2]
    congr 1; exact Fin.ext (by dsimp; omega)
  have hIn : (fun (t : Fin m) (i : Fin gold.nIn) =>
      kUnrollEnv sG sI inps (gold.nReg + impl.nReg + t.val * gold.nIn + 1 + i.val)) = inps := by
    funext t i
    have hPos : gold.nIn ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
    have hMul : t.val * gold.nIn + i.val < m * gold.nIn := by
      have h1 : t.val * gold.nIn + i.val < (t.val + 1) * gold.nIn := by
        rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left i.isLt _
      have h2 : (t.val + 1) * gold.nIn ≤ m * gold.nIn :=
        Nat.mul_le_mul_right gold.nIn t.isLt
      omega
    have hn1 : ¬ (1 ≤ gold.nReg + impl.nReg + t.val * gold.nIn + 1 + i.val ∧
        gold.nReg + impl.nReg + t.val * gold.nIn + 1 + i.val ≤ gold.nReg) := by omega
    have hn2 : ¬ (gold.nReg + 1 ≤ gold.nReg + impl.nReg + t.val * gold.nIn + 1 + i.val ∧
        gold.nReg + impl.nReg + t.val * gold.nIn + 1 + i.val ≤ gold.nReg + impl.nReg) := by omega
    have h3 : gold.nReg + impl.nReg + 1 ≤
          gold.nReg + impl.nReg + t.val * gold.nIn + 1 + i.val ∧
        gold.nReg + impl.nReg + t.val * gold.nIn + 1 + i.val ≤
          gold.nReg + impl.nReg + m * gold.nIn := ⟨by omega, by omega⟩
    dsimp only [kUnrollEnv]
    rw [dite_eq_right hn1, dite_eq_right hn2, dite_eq_left h3, dite_eq_right hPos]
    have hOff : gold.nReg + impl.nReg + t.val * gold.nIn + 1 + i.val -
        (gold.nReg + impl.nReg + 1) = i.val + gold.nIn * t.val := by
      rw [Nat.mul_comm t.val gold.nIn]; omega
    have hDiv : (i.val + gold.nIn * t.val) / gold.nIn = t.val := by
      rw [Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero hPos),
          Nat.div_eq_of_lt i.isLt, Nat.zero_add]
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

theorem pushXnor_A (g : Aig) (a b : UInt32) :
    (pushXnor g a b).1.A = g.A := rfl

theorem pushXnor_size (g : Aig) (a b : UInt32) :
    (pushXnor g a b).1.nodes.size = g.nodes.size + 3 := by
  simp [pushXnor, Aig.pushNode, Array.size_push]

theorem pushXnor_extends (g : Aig) (a b : UInt32) :
    g ≤ (pushXnor g a b).1 :=
  Aig.extends_trans (Aig.pushNode_extends _ _ _)
    (Aig.extends_trans (Aig.pushNode_extends _ _ _) (Aig.pushNode_extends _ _ _))

theorem pushXnor_wf {g : Aig} (hwf : g.Wf) {a b : UInt32}
    (ha : (a >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hb : (b >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbound : 2 * (g.A + 1 + g.nodes.size + 3) < 4294967296) :
    (pushXnor g a b).1.Wf := by
  dsimp only [pushXnor]
  have hb0 : 2 * (g.A + 1 + g.nodes.size) < 4294967296 := by omega
  have ha' : ((a ^^^ 1) >>> 1).toNat < g.A + 1 + g.nodes.size := by
    rw [lsr1_xor_one_eq]; exact ha
  have hb' : ((b ^^^ 1) >>> 1).toNat < g.A + 1 + g.nodes.size := by
    rw [lsr1_xor_one_eq]; exact hb
  let p1 := g.pushNode a b
  have hwf1 : p1.1.Wf := Aig.pushNode_wf hwf ha hb
  have ha1 : ((a ^^^ 1) >>> 1).toNat < p1.1.A + 1 + p1.1.nodes.size := by
    simp only [p1, Aig.pushNode, Array.size_push]; omega
  have hb1 : ((b ^^^ 1) >>> 1).toNat < p1.1.A + 1 + p1.1.nodes.size := by
    simp only [p1, Aig.pushNode, Array.size_push]; omega
  let p2 := p1.1.pushNode (a ^^^ 1) (b ^^^ 1)
  have hwf2 : p2.1.Wf := Aig.pushNode_wf hwf1 ha1 hb1
  have hb1' : 2 * (p1.1.A + 1 + p1.1.nodes.size) < 4294967296 := by
    simp only [p1, Aig.pushNode, Array.size_push]; omega
  have hp1 : ((p1.2 ^^^ 1) >>> 1).toNat < p2.1.A + 1 + p2.1.nodes.size := by
    rw [lsr1_xor_one_eq, pushNode_out_lsr1 hb0]
    simp only [p2, p1, Aig.pushNode, Array.size_push]; omega
  have hp2 : ((p2.2 ^^^ 1) >>> 1).toNat < p2.1.A + 1 + p2.1.nodes.size := by
    rw [lsr1_xor_one_eq, pushNode_out_lsr1 hb1']
    simp only [p2, p1, Aig.pushNode, Array.size_push]; omega
  exact Aig.pushNode_wf hwf2 hp1 hp2

theorem pushXnor_out_lt {g : Aig} {a b : UInt32}
    (hb : 2 * (g.A + 1 + g.nodes.size + 3) < 4294967296) :
    ((pushXnor g a b).2 >>> 1).toNat <
      (pushXnor g a b).1.A + 1 + (pushXnor g a b).1.nodes.size := by
  dsimp only [pushXnor]
  rw [lsr1_xor_one_eq]
  let p1 := g.pushNode a b
  let p2 := p1.1.pushNode (a ^^^ 1) (b ^^^ 1)
  have hb2 : 2 * (p2.1.A + 1 + p2.1.nodes.size) < 4294967296 := by
    simp only [p2, p1, Aig.pushNode, Array.size_push]; omega
  rw [pushNode_out_lsr1 hb2]
  simp only [p2, p1, Aig.pushNode, Array.size_push]
  omega

theorem pushXnor_evalLit {g : Aig} (hwf : g.Wf) (ρ : Nat → Bool) {a b : UInt32}
    (ha : (a >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hb : (b >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbound : 2 * (g.A + 1 + g.nodes.size + 3) < 4294967296) :
    (pushXnor g a b).1.evalLit ρ (pushXnor g a b).2 =
      (g.evalLit ρ a == g.evalLit ρ b) := by
  dsimp only [pushXnor]
  let p1 := g.pushNode a b
  let p2 := p1.1.pushNode (a ^^^ 1) (b ^^^ 1)
  let p3 := p2.1.pushNode (p1.2 ^^^ 1) (p2.2 ^^^ 1)
  have hb0 : 2 * (g.A + 1 + g.nodes.size) < 4294967296 := by omega
  have hb1 : 2 * (p1.1.A + 1 + p1.1.nodes.size) < 4294967296 := by
    simp only [p1, Aig.pushNode, Array.size_push]; omega
  have hb2 : 2 * (p2.1.A + 1 + p2.1.nodes.size) < 4294967296 := by
    simp only [p2, p1, Aig.pushNode, Array.size_push]; omega
  have hwf1 : p1.1.Wf := Aig.pushNode_wf hwf ha hb
  have ha1 : ((a ^^^ 1) >>> 1).toNat < p1.1.A + 1 + p1.1.nodes.size := by
    rw [lsr1_xor_one_eq]; simp only [p1, Aig.pushNode, Array.size_push]; omega
  have hb1' : ((b ^^^ 1) >>> 1).toNat < p1.1.A + 1 + p1.1.nodes.size := by
    rw [lsr1_xor_one_eq]; simp only [p1, Aig.pushNode, Array.size_push]; omega
  have hwf2 : p2.1.Wf := Aig.pushNode_wf hwf1 ha1 hb1'
  have hp1Lt1 : (p1.2 >>> 1).toNat < p1.1.A + 1 + p1.1.nodes.size := by
    rw [pushNode_out_lsr1 hb0]; simp only [p1, Aig.pushNode, Array.size_push]; omega
  have hp1Lt2 : ((p1.2 ^^^ 1) >>> 1).toNat < p2.1.A + 1 + p2.1.nodes.size := by
    rw [lsr1_xor_one_eq, pushNode_out_lsr1 hb0]
    simp only [p2, p1, Aig.pushNode, Array.size_push]; omega
  have hp2Lt2 : ((p2.2 ^^^ 1) >>> 1).toNat < p2.1.A + 1 + p2.1.nodes.size := by
    rw [lsr1_xor_one_eq, pushNode_out_lsr1 hb1]
    simp only [p2, p1, Aig.pushNode, Array.size_push]; omega
  have hE1 : p1.1.evalLit ρ p1.2 = (g.evalLit ρ a && g.evalLit ρ b) :=
    Aig.pushNode_evalLit hwf ρ ha hb hb0
  have hE2 : p2.1.evalLit ρ p2.2 = (!(g.evalLit ρ a) && !(g.evalLit ρ b)) := by
    have h := Aig.pushNode_evalLit hwf1 ρ ha1 hb1' hb1
    dsimp only at h
    rw [h, Aig.evalLit_extend_node (Aig.pushNode_extends _ _ _)
        (by rw [lsr1_xor_one_eq]; exact ha),
      Aig.evalLit_extend_node (Aig.pushNode_extends _ _ _)
        (by rw [lsr1_xor_one_eq]; exact hb),
      Aig.evalLit_xor_one, Aig.evalLit_xor_one]
  have hE3 : p3.1.evalLit ρ p3.2 =
      (!(g.evalLit ρ a && g.evalLit ρ b) && !(!(g.evalLit ρ a) && !(g.evalLit ρ b))) := by
    have h := Aig.pushNode_evalLit hwf2 ρ hp1Lt2 hp2Lt2 hb2
    dsimp only at h
    rw [h, Aig.evalLit_xor_one, Aig.evalLit_xor_one,
      Aig.evalLit_extend_node (Aig.pushNode_extends _ _ _) hp1Lt1, hE1, hE2]
  rw [Aig.evalLit_xor_one, hE3]
  cases g.evalLit ρ a <;> cases g.evalLit ρ b <;> rfl

/-- Fold over `j = 0 .. n - 1` conjoining `(lhs j == rhs j)` into `guard`. -/
def pushConjoinEqs (g : Aig) (guard : UInt32) (lhs rhs : Nat → UInt32) :
    Nat → Aig × UInt32
  | 0 => (g, guard)
  | n + 1 =>
    let (g1, gd1) := pushConjoinEqs g guard lhs rhs n
    let (g2, eqLit) := pushXnor g1 (lhs n) (rhs n)
    g2.pushNode gd1 eqLit

theorem pushConjoinEqs_A (g : Aig) (guard : UInt32) (lhs rhs : Nat → UInt32) (n : Nat) :
    (pushConjoinEqs g guard lhs rhs n).1.A = g.A := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pushConjoinEqs, pushXnor_A, Aig.pushNode, ih]

theorem pushConjoinEqs_size (g : Aig) (guard : UInt32) (lhs rhs : Nat → UInt32) (n : Nat) :
    (pushConjoinEqs g guard lhs rhs n).1.nodes.size = g.nodes.size + 4 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [pushConjoinEqs]
    rw [show ((pushXnor (pushConjoinEqs g guard lhs rhs n).1 (lhs n) (rhs n)).1.pushNode
        _ _).1.nodes.size =
        (pushXnor (pushConjoinEqs g guard lhs rhs n).1 (lhs n) (rhs n)).1.nodes.size + 1 by
      simp [Aig.pushNode], pushXnor_size, ih]
    omega

theorem pushConjoinEqs_extends (g : Aig) (guard : UInt32) (lhs rhs : Nat → UInt32) (n : Nat) :
    g ≤ (pushConjoinEqs g guard lhs rhs n).1 := by
  induction n with
  | zero => exact Aig.extends_rfl g
  | succ n ih =>
    dsimp only [pushConjoinEqs]
    exact Aig.extends_trans ih
      (Aig.extends_trans (pushXnor_extends _ _ _) (Aig.pushNode_extends _ _ _))

theorem pushConjoinEqs_spec {g : Aig} (hwf : g.Wf) (ρ : Nat → Bool)
    {guard : UInt32} {lhs rhs : Nat → UInt32} (n : Nat)
    (hg : (guard >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hl : ∀ j, j < n → (lhs j >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hr : ∀ j, j < n → (rhs j >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbound : 2 * (g.A + 1 + g.nodes.size + 4 * n) < 4294967296) :
    let res := pushConjoinEqs g guard lhs rhs n
    res.1.Wf ∧
    (res.2 >>> 1).toNat < res.1.A + 1 + res.1.nodes.size ∧
    (res.1.evalLit ρ res.2 = true ↔
      (g.evalLit ρ guard = true ∧ ∀ j, j < n → g.evalLit ρ (lhs j) = g.evalLit ρ (rhs j))) := by
  induction n with
  | zero =>
    exact ⟨hwf, hg, ⟨fun h => ⟨h, fun _ hj => by omega⟩, fun h => h.1⟩⟩
  | succ n ih =>
    have ihN := ih (fun j hj => hl j (Nat.lt_succ_of_lt hj))
      (fun j hj => hr j (Nat.lt_succ_of_lt hj)) (by omega)
    rcases ihN with ⟨hwf1, hgd1, hev1⟩
    let res1 := pushConjoinEqs g guard lhs rhs n
    have hA1 : res1.1.A = g.A := pushConjoinEqs_A g guard lhs rhs n
    have hSz1 : res1.1.nodes.size = g.nodes.size + 4 * n :=
      pushConjoinEqs_size g guard lhs rhs n
    have hExt1 : g ≤ res1.1 := pushConjoinEqs_extends g guard lhs rhs n
    have hln : (lhs n >>> 1).toNat < res1.1.A + 1 + res1.1.nodes.size := by
      rw [hA1, hSz1]; have := hl n (Nat.lt_succ_self n); omega
    have hrn : (rhs n >>> 1).toNat < res1.1.A + 1 + res1.1.nodes.size := by
      rw [hA1, hSz1]; have := hr n (Nat.lt_succ_self n); omega
    have hb1 : 2 * (res1.1.A + 1 + res1.1.nodes.size + 3) < 4294967296 := by
      rw [hA1, hSz1]; omega
    let xRes := pushXnor res1.1 (lhs n) (rhs n)
    have hwf2 : xRes.1.Wf := pushXnor_wf hwf1 hln hrn hb1
    have hxOut : (xRes.2 >>> 1).toNat < xRes.1.A + 1 + xRes.1.nodes.size :=
      pushXnor_out_lt hb1
    have hExt12 : res1.1 ≤ xRes.1 := pushXnor_extends _ _ _
    have hAx : xRes.1.A = res1.1.A := pushXnor_A _ _ _
    have hSx : xRes.1.nodes.size = res1.1.nodes.size + 3 := pushXnor_size _ _ _
    have hgd2 : (res1.2 >>> 1).toNat < xRes.1.A + 1 + xRes.1.nodes.size := by
      change (res1.2 >>> 1).toNat < xRes.1.A + 1 + xRes.1.nodes.size
      have hAx' : xRes.1.A = res1.1.A := pushXnor_A _ _ _
      have hSx' : xRes.1.nodes.size = res1.1.nodes.size + 3 := pushXnor_size _ _ _
      change (res1.2 >>> 1).toNat < res1.1.A + 1 + res1.1.nodes.size at hgd1
      rw [hAx', hSx']; omega
    let res2 := xRes.1.pushNode res1.2 xRes.2
    have hwf3 : res2.1.Wf := Aig.pushNode_wf hwf2 hgd2 hxOut
    have hb2 : 2 * (xRes.1.A + 1 + xRes.1.nodes.size) < 4294967296 := by
      rw [hAx, hSx, hA1, hSz1]; omega
    have hOut3 : (res2.2 >>> 1).toNat < res2.1.A + 1 + res2.1.nodes.size := by
      rw [pushNode_out_lsr1 hb2]
      simp only [res2, Aig.pushNode, Array.size_push]; omega
    refine ⟨hwf3, hOut3, ?_⟩
    have hEvP := Aig.pushNode_evalLit hwf2 ρ hgd2 hxOut hb2
    have hEvX := pushXnor_evalLit hwf1 ρ hln hrn hb1
    dsimp only [pushConjoinEqs]
    change res2.1.evalLit ρ res2.2 = true ↔ _
    rw [hEvP, Aig.evalLit_extend_node hExt12 hgd1, hEvX,
        Aig.evalLit_extend_node hExt1 (hl n (Nat.lt_succ_self n)),
        Aig.evalLit_extend_node hExt1 (hr n (Nat.lt_succ_self n)),
        Bool.and_eq_true, hev1]
    constructor
    · rintro ⟨⟨hgOk, hPrev⟩, hEqN⟩
      refine ⟨hgOk, fun j hj => ?_⟩
      by_cases hjn : j < n
      · exact hPrev j hjn
      · have heq : j = n := by omega
        subst heq
        simpa using hEqN
    · rintro ⟨hgOk, hAll⟩
      refine ⟨⟨hgOk, fun j hj => hAll j (Nat.lt_succ_of_lt hj)⟩, ?_⟩
      simpa using hAll n (Nat.lt_succ_self n)

theorem pushGuardedPairs_outs_lt' {g : Aig} {guardLit : UInt32}
    (hgLit : (guardLit >>> 1).toNat < g.A + 1 + g.nodes.size)
    {pairs : List (UInt32 × UInt32)}
    (hpWf : ∀ p ∈ pairs,
      (p.1 >>> 1).toNat < g.A + 1 + g.nodes.size ∧
      (p.2 >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbound : 2 * (g.A + 1 + g.nodes.size + 2 * pairs.length) < 4294967296) :
    ∀ q ∈ (pushGuardedPairs g guardLit pairs).2,
      (q.1 >>> 1).toNat <
        (pushGuardedPairs g guardLit pairs).1.A + 1 +
          (pushGuardedPairs g guardLit pairs).1.nodes.size ∧
      (q.2 >>> 1).toNat <
        (pushGuardedPairs g guardLit pairs).1.A + 1 +
          (pushGuardedPairs g guardLit pairs).1.nodes.size := by
  induction pairs generalizing g with
  | nil => intro q hq; simp [pushGuardedPairs] at hq
  | cons p rest ih =>
    have hp := hpWf p List.mem_cons_self
    let p1 := g.pushNode guardLit p.1
    let p2 := p1.1.pushNode guardLit p.2
    have hb0 : 2 * (g.A + 1 + g.nodes.size) < 4294967296 := by
      simp only [List.length_cons] at hbound; omega
    have hb1 : 2 * (p1.1.A + 1 + p1.1.nodes.size) < 4294967296 := by
      simp only [p1, Aig.pushNode, Array.size_push, List.length_cons] at hbound ⊢; omega
    have ihRes := ih (g := p2.1)
      (by simp only [p2, p1, Aig.pushNode, Array.size_push]; omega)
      (fun q hq => by
        have hq0 := hpWf q (List.mem_cons_of_mem p hq)
        simp only [p2, p1, Aig.pushNode, Array.size_push]; omega)
      (by
        simp only [p2, p1, Aig.pushNode, Array.size_push, List.length_cons] at hbound ⊢
        omega)
    intro q hq
    dsimp only [pushGuardedPairs] at hq
    rcases List.mem_cons.mp hq with rfl | hqRest
    · have hExt2 : p2.1 ≤ (pushGuardedPairs p2.1 guardLit rest).1 :=
        pushGuardedPairs_extends _ _ _
      have hA : (pushGuardedPairs p2.1 guardLit rest).1.A = p2.1.A :=
        pushGuardedPairs_A _ _ _
      have hSz : p2.1.nodes.size ≤ (pushGuardedPairs p2.1 guardLit rest).1.nodes.size :=
        hExt2.2.1
      have hL1 : (p1.2 >>> 1).toNat < p1.1.A + 1 + p1.1.nodes.size := by
        rw [pushNode_out_lsr1 hb0]; simp only [p1, Aig.pushNode, Array.size_push]; omega
      have hL2 : (p2.2 >>> 1).toNat < p2.1.A + 1 + p2.1.nodes.size := by
        rw [pushNode_out_lsr1 hb1]; simp only [p2, Aig.pushNode, Array.size_push]; omega
      simp only [pushGuardedPairs]
      constructor
      · rw [hA]; change (p1.2 >>> 1).toNat < p2.1.A + 1 + _
        simp only [p2, p1, Aig.pushNode, Array.size_push] at hL1 hSz ⊢; omega
      · rw [hA]; change (p2.2 >>> 1).toNat < p2.1.A + 1 + _
        simp only [p2, p1, Aig.pushNode, Array.size_push] at hL2 hSz ⊢; omega
    · exact ihRes q hqRest

/-- Atom-literal map for embedding a `CircuitAig` at unrolling step `t` with current
register literals `curSt`. -/
def stepCircAtomLits {c : SeqCircuit} (gold impl : SeqCircuit) (t : Nat)
    (inIdx : Fin c.nIn → Fin gold.nIn) (curSt : Fin c.nReg → UInt32) (n : Nat) : UInt32 :=
  if _h1 : 1 ≤ n ∧ n ≤ c.nIn then
    UInt32.ofNat (2 * (gold.nReg + impl.nReg + t * gold.nIn + 1 + (inIdx ⟨n - 1, by omega⟩).val))
  else if _h2 : c.nIn + 1 ≤ n ∧ n ≤ c.nIn + c.nReg then
    curSt ⟨n - c.nIn - 1, by omega⟩
  else
    0

/-- Atom-literal map for embedding `StateRelAig` on current register literals `(curG, curI)`. -/
def stepRelAtomLits (gold impl : SeqCircuit)
    (curG : Fin gold.nReg → UInt32) (curI : Fin impl.nReg → UInt32) (n : Nat) : UInt32 :=
  if _h1 : 1 ≤ n ∧ n ≤ gold.nReg then
    curG ⟨n - 1, by omega⟩
  else if _h2 : gold.nReg + 1 ≤ n ∧ n ≤ gold.nReg + impl.nReg then
    curI ⟨n - gold.nReg - 1, by omega⟩
  else
    0

theorem stepCircAtomLits_lt {c : SeqCircuit} (gold impl : SeqCircuit)
    (t m : Nat) (ht : t < m) (inIdx : Fin c.nIn → Fin gold.nIn)
    (curSt : Fin c.nReg → UInt32) (A N : Nat)
    (hA : gold.nReg + impl.nReg + m * gold.nIn ≤ A)
    (hBound : 2 * (A + 1 + N) < 4294967296)
    (hSt : ∀ i, (curSt i >>> 1).toNat < A + 1 + N)
    (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ c.nIn + c.nReg) :
    (stepCircAtomLits gold impl t inIdx curSt n >>> 1).toNat < A + 1 + N := by
  dsimp only [stepCircAtomLits]
  by_cases hn1 : 1 ≤ n ∧ n ≤ c.nIn
  · rw [dite_eq_left hn1]
    have hInLt := (inIdx ⟨n - 1, by omega⟩).isLt
    have hMul : t * gold.nIn + (inIdx ⟨n - 1, by omega⟩).val < m * gold.nIn := by
      have h1' : t * gold.nIn + (inIdx ⟨n - 1, by omega⟩).val < (t + 1) * gold.nIn := by
        rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left hInLt _
      exact Nat.lt_of_lt_of_le h1' (Nat.mul_le_mul_right gold.nIn ht)
    have hLt : gold.nReg + impl.nReg + t * gold.nIn + 1 +
        (inIdx ⟨n - 1, by omega⟩).val < A + 1 + N := by omega
    exact (lsr1_u32_two_mul_lt hLt hBound).symm ▸ hLt
  · have hn2 : c.nIn + 1 ≤ n ∧ n ≤ c.nIn + c.nReg := by omega
    rw [dite_eq_right hn1, dite_eq_left hn2]
    exact hSt ⟨n - c.nIn - 1, by omega⟩

theorem stepRelAtomLits_lt (gold impl : SeqCircuit)
    (curG : Fin gold.nReg → UInt32) (curI : Fin impl.nReg → UInt32)
    (bound : Nat)
    (hG : ∀ i, (curG i >>> 1).toNat < bound)
    (hI : ∀ i, (curI i >>> 1).toNat < bound)
    (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ gold.nReg + impl.nReg) :
    (stepRelAtomLits gold impl curG curI n >>> 1).toNat < bound := by
  dsimp only [stepRelAtomLits]
  by_cases hn1 : 1 ≤ n ∧ n ≤ gold.nReg
  · rw [dite_eq_left hn1]; exact hG ⟨n - 1, by omega⟩
  · have hn2 : gold.nReg + 1 ≤ n ∧ n ≤ gold.nReg + impl.nReg := by omega
    rw [dite_eq_right hn1, dite_eq_left hn2]; exact hI ⟨n - gold.nReg - 1, by omega⟩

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
    (g : Aig) (guard : UInt32)
    (curG : Fin gold.nReg → UInt32) (curI : Fin impl.nReg → UInt32)
    (t : Nat) : StepEmbedRes gold impl :=
  let resG := appendSubAig g caG.aig
    (stepCircAtomLits gold impl t (fun i => i) curG)
  let resI := appendSubAig resG.1 caI.aig
    (stepCircAtomLits gold impl t (fun i => i.cast hIn) curI)
  let pAss := resI.1.pushNode (resG.2 caG.assumeLit) (resI.2 caI.assumeLit)
  let pGd := pAss.1.pushNode guard pAss.2
  { aig := pGd.1
    guardLit := pGd.2
    nextG := fun i => resG.2 (caG.nextLits i)
    nextI := fun i => resI.2 (caI.nextLits i)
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
  · rw [dite_eq_left h1, dite_eq_left h1]
    exact hInEq ⟨n - 1, by omega⟩
  · have h2 : c.nIn + 1 ≤ n ∧ n ≤ c.nIn + c.nReg := by omega
    rw [dite_eq_right h1, dite_eq_left h2, dite_eq_right h1, dite_eq_left h2]
    exact hStEq ⟨n - c.nIn - 1, by omega⟩

theorem eval_stepRelAtomLits {gold impl : SeqCircuit}
    {g : Aig} (ρ : Nat → Bool)
    (curG : Fin gold.nReg → UInt32) (curI : Fin impl.nReg → UInt32)
    (sG : Bits gold.nReg) (sI : Bits impl.nReg)
    (hG : ∀ i, g.evalLit ρ (curG i) = sG i)
    (hI : ∀ i, g.evalLit ρ (curI i) = sI i)
    (n : Nat) (hn1 : 1 ≤ n) (hn2 : n ≤ gold.nReg + impl.nReg) :
    g.evalLit ρ (stepRelAtomLits gold impl curG curI n) = pairRegEnv sG sI n := by
  dsimp only [stepRelAtomLits, pairRegEnv]
  by_cases h1 : 1 ≤ n ∧ n ≤ gold.nReg
  · rw [dite_eq_left h1, dite_eq_left h1]; exact hG ⟨n - 1, by omega⟩
  · have h2 : gold.nReg + 1 ≤ n ∧ n ≤ gold.nReg + impl.nReg := by omega
    rw [dite_eq_right h1, dite_eq_left h2, dite_eq_right h1, dite_eq_left h2]
    exact hI ⟨n - gold.nReg - 1, by omega⟩

theorem eval_unroll_in_atom {gold impl : SeqCircuit} {g : Aig}
    (ρ : Nat → Bool) {m : Nat} (hA : g.A = gold.nReg + impl.nReg + m * gold.nIn)
    (hb : 2 * (g.A + 1) < 4294967296)
    (t : Nat) (ht : t < m) (i : Fin gold.nIn) :
    g.evalLit ρ (UInt32.ofNat (2 * (gold.nReg + impl.nReg + t * gold.nIn + 1 + i.val))) =
      (kUnrollDecode gold impl m ρ).2.2 ⟨t, ht⟩ i := by
  have hBound : gold.nReg + impl.nReg + t * gold.nIn + 1 + i.val ≤ g.A := by
    have h1 : t * gold.nIn + i.val < (t + 1) * gold.nIn := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left i.isLt _
    have h2 : (t + 1) * gold.nIn ≤ m * gold.nIn := Nat.mul_le_mul_right gold.nIn ht
    omega
  rw [eval_atom_two_mul ρ (by omega) hBound hb]
  rfl

theorem embedCircStep_spec {gold impl : SeqCircuit}
    (caG : CircuitAig gold) (caI : CircuitAig impl)
    (hIn : impl.nIn = gold.nIn) (hOut : impl.nOut = gold.nOut)
    {g : Aig} (hwf : g.Wf) (ρ : Nat → Bool) {guard : UInt32}
    {curG : Fin gold.nReg → UInt32} {curI : Fin impl.nReg → UInt32}
    {t m : Nat} (ht : t < m)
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
    g ≤ emb.aig ∧
    emb.aig.Wf ∧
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
  have hAtomsG : ∀ n, 1 ≤ n → n ≤ caG.aig.A →
      (stepCircAtomLits gold impl t (fun i => i) curG n >>> 1).toNat < g.A + 1 + g.nodes.size := by
    intro n h1 h2; rw [caG.atoms_ok] at h2
    exact stepCircAtomLits_lt gold impl t m ht _ curG g.A g.nodes.size
      (by rw [hA]; exact Nat.le_refl _) (by omega) hCG n h1 h2
  have hAG : resG.1.A = g.A := appendSubAig_A _ _ _
  have hSzG : resG.1.nodes.size = g.nodes.size + caG.aig.nodes.size := appendSubAig_size _ _ _
  have hWfG : resG.1.Wf := appendSubAig_wf hwf caG.wf hAtomsG (by omega)
  have hExtG : g ≤ resG.1 := appendSubAig_extends _ _ _
  let resI := appendSubAig resG.1 caI.aig (stepCircAtomLits gold impl t (fun i => i.cast hIn) curI)
  have hAtomsI : ∀ n, 1 ≤ n → n ≤ caI.aig.A →
      (stepCircAtomLits gold impl t (fun i => i.cast hIn) curI n >>> 1).toNat <
        resG.1.A + 1 + resG.1.nodes.size := by
    intro n h1 h2; rw [caI.atoms_ok] at h2
    exact stepCircAtomLits_lt gold impl t m ht (fun i => i.cast hIn) curI resG.1.A resG.1.nodes.size
      (by rw [hAG, hA]; exact Nat.le_refl _) (by rw [hAG, hSzG]; omega)
      (fun i => by rw [hAG, hSzG]; exact Nat.lt_of_lt_of_le (hCI i) (by omega)) n h1 h2
  have hAI : resI.1.A = g.A := by rw [appendSubAig_A, hAG]
  have hSzI : resI.1.nodes.size = g.nodes.size + caG.aig.nodes.size + caI.aig.nodes.size := by
    rw [appendSubAig_size, hSzG]
  have hWfI : resI.1.Wf := appendSubAig_wf hWfG caI.wf hAtomsI (by rw [hAG, hSzG]; omega)
  have hExtGI : resG.1 ≤ resI.1 := appendSubAig_extends _ _ _
  have hAssGLt : (resG.2 caG.assumeLit >>> 1).toNat < resI.1.A + 1 + resI.1.nodes.size := by
    have h := appendSubAig_remap_lt hAtomsG (by omega) caG.assumeLit_wf
    rw [hAG, hSzG] at h; rw [hAI, hSzI]; exact Nat.lt_of_lt_of_le h (by omega)
  have hAssILt : (resI.2 caI.assumeLit >>> 1).toNat < resI.1.A + 1 + resI.1.nodes.size :=
    appendSubAig_remap_lt hAtomsI (by rw [hAG, hSzG]; omega) caI.assumeLit_wf
  let pAss := resI.1.pushNode (resG.2 caG.assumeLit) (resI.2 caI.assumeLit)
  have hWfAss : pAss.1.Wf := Aig.pushNode_wf hWfI hAssGLt hAssILt
  have hExtIAss : resI.1 ≤ pAss.1 := Aig.pushNode_extends _ _ _
  have hbI : 2 * (resI.1.A + 1 + resI.1.nodes.size) < 4294967296 := by rw [hAI, hSzI]; omega
  have hGdP : (guard >>> 1).toNat < pAss.1.A + 1 + pAss.1.nodes.size := by
    simp only [pAss, Aig.pushNode, Array.size_push, hAI, hSzI]; omega
  have hPAssLt : (pAss.2 >>> 1).toNat < pAss.1.A + 1 + pAss.1.nodes.size := by
    rw [pushNode_out_lsr1 hbI]; simp only [pAss, Aig.pushNode, Array.size_push]; omega
  let pGd := pAss.1.pushNode guard pAss.2
  have hWfGd : pGd.1.Wf := Aig.pushNode_wf hWfAss hGdP hPAssLt
  have hAGd : pGd.1.A = g.A := by simp only [pGd, pAss, Aig.pushNode, hAI]
  have hSzGd : pGd.1.nodes.size = g.nodes.size + caG.aig.nodes.size + caI.aig.nodes.size + 2 := by
    simp only [pGd, pAss, Aig.pushNode, Array.size_push, hSzI]
  have hExtAssGd : pAss.1 ≤ pGd.1 := Aig.pushNode_extends _ _ _
  have hExtIGd : resI.1 ≤ pGd.1 := Aig.extends_trans hExtIAss hExtAssGd
  have hExtGGd : resG.1 ≤ pGd.1 := Aig.extends_trans hExtGI hExtIGd
  have hExtgGd : g ≤ pGd.1 := Aig.extends_trans hExtG hExtGGd
  have hbAss : 2 * (pAss.1.A + 1 + pAss.1.nodes.size) < 4294967296 := by
    simp only [pAss, Aig.pushNode, Array.size_push, hAI, hSzI]; omega
  have hGdOutLt : (pGd.2 >>> 1).toNat < pGd.1.A + 1 + pGd.1.nodes.size := by
    rw [pushNode_out_lsr1 hbAss]; simp only [pGd, Aig.pushNode, Array.size_push]; omega
  have hEvLitG : g.evalLit ρ guard = true →
      ∀ l : UInt32, (l >>> 1).toNat < caG.aig.A + 1 + caG.aig.nodes.size →
      resG.1.evalLit ρ (resG.2 l) = caG.aig.evalLit (circEnv inp sG) l := by
    intro hGdTrue l hl
    have hAp := appendSubAig_evalLit hwf caG.wf ρ hAtomsG (by omega) hl
    dsimp only at hAp
    rw [hAp]
    apply evalLit_congr_atoms
    intro n h1 h2
    simp only [h1, h2, and_self, ↓reduceIte]
    rw [caG.atoms_ok] at h2
    have hEq := eval_stepCircAtomLits ρ t (fun i => i) curG inp sG hInEq (hStG hGdTrue) n h1 h2
    have hInId : (fun i : Fin gold.nIn => inp i) = inp := rfl
    rwa [hInId] at hEq
  have hEvLitI : g.evalLit ρ guard = true →
      ∀ l : UInt32, (l >>> 1).toNat < caI.aig.A + 1 + caI.aig.nodes.size →
      resI.1.evalLit ρ (resI.2 l) = caI.aig.evalLit (circEnv (Bits.cast hIn.symm inp) sI) l := by
    intro hGdTrue l hl
    have hAp := appendSubAig_evalLit hWfG caI.wf ρ hAtomsI (by rw [hAG, hSzG]; omega) hl
    dsimp only at hAp
    rw [hAp]
    apply evalLit_congr_atoms
    intro n h1 h2
    simp only [h1, h2, and_self, ↓reduceIte]
    rw [caI.atoms_ok] at h2
    have hInI : ∀ i : Fin impl.nIn, resG.1.evalLit ρ (UInt32.ofNat
        (2 * (gold.nReg + impl.nReg + t * gold.nIn + 1 + (i.cast hIn).val))) =
        inp (i.cast hIn) := by
      intro i
      have hLt : (UInt32.ofNat (2 * (gold.nReg + impl.nReg + t * gold.nIn + 1 +
          (i.cast hIn).val)) >>> 1).toNat < g.A + 1 + g.nodes.size := by
        have hInLt := (i.cast hIn).isLt
        have hMul : t * gold.nIn + (i.cast hIn).val < m * gold.nIn := by
          have h1' : t * gold.nIn + (i.cast hIn).val < (t + 1) * gold.nIn := by
            rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left hInLt _
          exact Nat.lt_of_lt_of_le h1' (Nat.mul_le_mul_right gold.nIn ht)
        have h2' : gold.nReg + impl.nReg + t * gold.nIn + 1 + (i.cast hIn).val <
            g.A + 1 + g.nodes.size := by omega
        exact (lsr1_u32_two_mul_lt h2' (by omega)).symm ▸ h2'
      rw [Aig.evalLit_extend_node hExtG hLt]
      exact hInEq (i.cast hIn)
    have hStI' : ∀ i, resG.1.evalLit ρ (curI i) = sI i := fun i => by
      rw [Aig.evalLit_extend_node hExtG (hCI i)]; exact hStI hGdTrue i
    have hEq := eval_stepCircAtomLits ρ t (fun i => i.cast hIn) curI inp sI hInI hStI' n h1 h2
    have hCast : (fun i : Fin impl.nIn => inp (i.cast hIn)) = Bits.cast hIn.symm inp := rfl
    rwa [hCast] at hEq
  refine ⟨hAGd, hSzGd, hExtgGd, hWfGd, hGdOutLt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have h := appendSubAig_remap_lt hAtomsG (by omega) (caG.nextLits_wf i)
    rw [hAG, hSzG] at h
    dsimp only [embedCircStep]; rw [hAGd, hSzGd]; exact Nat.lt_of_lt_of_le h (by omega)
  · intro i
    have h := appendSubAig_remap_lt hAtomsI (by rw [hAG, hSzG]; omega) (caI.nextLits_wf i)
    rw [hAI, hSzI] at h
    dsimp only [embedCircStep]; rw [hAGd, hSzGd]; exact Nat.lt_of_lt_of_le h (by omega)
  · intro j
    have h := appendSubAig_remap_lt hAtomsG (by omega) (caG.outLits_wf j)
    rw [hAG, hSzG] at h
    dsimp only [embedCircStep]; rw [hAGd, hSzGd]; exact Nat.lt_of_lt_of_le h (by omega)
  · intro j
    have h := appendSubAig_remap_lt hAtomsI (by rw [hAG, hSzG]; omega)
      (caI.outLits_wf (j.cast hOut.symm))
    rw [hAI, hSzI] at h
    dsimp only [embedCircStep]; rw [hAGd, hSzGd]; exact Nat.lt_of_lt_of_le h (by omega)
  · have hP1 := Aig.pushNode_evalLit hWfI ρ hAssGLt hAssILt hbI
    have hP2 := Aig.pushNode_evalLit hWfAss ρ hGdP hPAssLt hbAss
    dsimp only [embedCircStep]
    change pGd.1.evalLit ρ pGd.2 = true ↔ _
    rw [hP2, Aig.evalLit_extend_node hExtIAss (by rw [hAI, hSzI]; omega),
        Aig.evalLit_extend_node (Aig.extends_trans hExtG hExtGI) hGd, hP1,
        Aig.evalLit_extend_node hExtGI (appendSubAig_remap_lt hAtomsG (by omega) caG.assumeLit_wf),
        Bool.and_eq_true, Bool.and_eq_true]
    constructor
    · rintro ⟨hGdTrue, hAGLit, hAILit⟩
      rw [hEvLitG hGdTrue caG.assumeLit caG.assumeLit_wf, caG.assume_ok] at hAGLit
      rw [hEvLitI hGdTrue caI.assumeLit caI.assumeLit_wf, caI.assume_ok] at hAILit
      exact ⟨hGdTrue, hAGLit, hAILit⟩
    · rintro ⟨hGdTrue, hAGOk, hAIOk⟩
      refine ⟨hGdTrue, ?_, ?_⟩
      · rw [hEvLitG hGdTrue caG.assumeLit caG.assumeLit_wf, caG.assume_ok]; exact hAGOk
      · rw [hEvLitI hGdTrue caI.assumeLit caI.assumeLit_wf, caI.assume_ok]; exact hAIOk
  · intro hGdTrue hAGOk
    refine ⟨fun i => ?_, fun j => ?_⟩
    · have h := appendSubAig_remap_lt hAtomsG (by omega) (caG.nextLits_wf i)
      dsimp only [embedCircStep]
      change pGd.1.evalLit ρ (resG.2 (caG.nextLits i)) = _
      rw [Aig.evalLit_extend_node hExtGGd h, hEvLitG hGdTrue _ (caG.nextLits_wf i),
          caG.next_ok _ _ i hAGOk]
    · have h := appendSubAig_remap_lt hAtomsG (by omega) (caG.outLits_wf j)
      dsimp only [embedCircStep]
      change pGd.1.evalLit ρ (resG.2 (caG.outLits j)) = _
      rw [Aig.evalLit_extend_node hExtGGd h, hEvLitG hGdTrue _ (caG.outLits_wf j),
          caG.out_ok _ _ j hAGOk]
  · intro hGdTrue hAIOk
    refine ⟨fun i => ?_, fun j => ?_⟩
    · have h := appendSubAig_remap_lt hAtomsI (by rw [hAG, hSzG]; omega) (caI.nextLits_wf i)
      dsimp only [embedCircStep]
      change pGd.1.evalLit ρ (resI.2 (caI.nextLits i)) = _
      rw [Aig.evalLit_extend_node hExtIGd h, hEvLitI hGdTrue _ (caI.nextLits_wf i),
          caI.next_ok _ _ i hAIOk]
    · have h := appendSubAig_remap_lt hAtomsI (by rw [hAG, hSzG]; omega)
        (caI.outLits_wf (j.cast hOut.symm))
      dsimp only [embedCircStep]
      change pGd.1.evalLit ρ (resI.2 (caI.outLits (j.cast hOut.symm))) = _
      rw [Aig.evalLit_extend_node hExtIGd h, hEvLitI hGdTrue _ (caI.outLits_wf _),
          caI.out_ok _ _ _ hAIOk]
      rfl

end

end LeanQbe.T.Examples.Cec.Seq
